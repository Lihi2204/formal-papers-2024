module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "The Hecke-Baxter operators via Heisenberg group extensions", arXiv:2412.11604,
   https://arxiv.org/abs/2412.11604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Algebra.Lie.BaseChange
public import Papers.arxiv_2412_11604.SymplecticExtension
import Mathlib.Data.Matrix.Basis

/-!
# Unitary Embedding into `𝔰𝔭_{2n}(ℝ)` and the Spherical Subalgebra Lemma (`SPLEM`)

This file formalizes Lemma 5.2 and the spherical
intersection identity (`main.tex:1532–1596`) of Gerasimov–Lebedev–Oblezin (`arXiv:2412.11604`):

1. Canonical realification embedding `uToSpLieHom : 𝔲_n →ₗ⁅ℝ⁆ 𝔰𝔭_{2n}(ℝ)` from the canonical
   unitary Lie algebra `LieAlgebra.Unitary.u (Fin n)` into `LieAlgebra.Symplectic.sp (Fin n) ℝ`,
   with generator images `uK ↦ a_{ij} - a_{ji}`, `uS ↦ b_{ij} - c_{ij}` and exact range
   characterization `M ∈ range ↔ Mᵀ = -M`.
2. The complex abelian Heisenberg subalgebra `sphericalAbelianIdeal n` spanned by
   `X_{ij} - i Y_{ij}`, together with explicit generator brackets in `HspLeftLieAlgebra ℂ n` and
   `HspRightLieAlgebra ℂ n` (`main.tex` eqs. `(1564)`, `(1568)`, `(1572)`–`(1573)`).
3. The commuting left and right compact unitary derivations `uLeftDerivation`, `uRightDerivation`
   on `MatrixHeisenberg ℂ n` forming the two-sided compact extension
   `HuLieAlgebra n = (𝔲_n ⊕ 𝔲_n) ⋊ ℋ^{(n)}_ℂ`, and the explicit `ℝ`-Lie algebra isomorphism
   `splemSphericalSubalgebraEquiv : 𝔨 ≃ₗ⁅ℝ⁆ (𝔲_n ⊕ 𝔲_n) ⋊ 𝒜` (Lemma `SPLEM`), together with
   single-sided versions in `RestrictScalars ℝ ℂ (HspLeftLieAlgebra ℂ n)` and
   `RestrictScalars ℝ ℂ (HspRightLieAlgebra ℂ n)` and the intersection identity
   `𝔨^L ∩ 𝔥𝔤𝔩^L = 𝔰𝔬_n ⋊ 𝒜` (`main.tex:1593`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.11604`), Section 5:
- Maximal compact unitary subalgebra `𝔲_n ⊂ 𝔰𝔭_{2n}` (`main.tex:1549–1560`): `uToSpLieHom`,
  `uToSpLieHom_injective`, `uToSpLieHom_uK`, `uToSpLieHom_uS`, `mem_range_uToSpLieHom_iff`,
  `mem_range_uToSpLieHom_iff_transpose`.
- Abelian ideal `𝒜` and generator brackets (`main.tex:1561–1574`): `sphericalAbelianIdeal`,
  `sphericalAbelianIdeal_isAbelian`, `heisZ`, `hspL_lie_KL_Z`, `hspR_lie_KR_Z`,
  `hspL_lie_B_sub_C_Z`, `hspR_lie_B_sub_C_Z`.
- Lemma 5.2 (`\label{SPLEM}`, `main.tex:1532–1578`): `uLeftDerivation`,
  `uRightDerivation`, `uLeftDerivation_comm_uRightDerivation`, `uProdDerivation`, `HuLieAlgebra`,
  `sphericalSubalgebraHu`, `splemSphericalSubalgebraEquiv`, `splemLeftSubalgebraEquiv`,
  `splemRightSubalgebraEquiv`.
- Spherical intersection identity (`main.tex:1593`):
  `mem_sphericalSubalgebraHspLeft_inf_hglLeft_iff`.
-/

public section

namespace Papers.arxiv_2412_11604

open Complex Matrix

/-! ### 1. Canonical realification embedding `𝔲_n →ₗ⁅ℝ⁆ 𝔰𝔭_{2n}(ℝ)` -/

section UnitaryToSymplectic

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma map_re_transpose_of_mem_u {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z ∈ LieAlgebra.Unitary.u (Fin n)) :
    (Z.map Complex.re)ᵀ = -(Z.map Complex.re) := by
  ext i j
  have h := (LieAlgebra.Unitary.mem_u_iff_entry.mp hZ) i j
  have hre := congrArg Complex.re h
  simpa using hre

private lemma map_im_transpose_of_mem_u {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℂ}
    (hZ : Z ∈ LieAlgebra.Unitary.u (Fin n)) :
    (Z.map Complex.im)ᵀ = Z.map Complex.im := by
  ext i j
  have h := (LieAlgebra.Unitary.mem_u_iff_entry.mp hZ) i j
  have him := congrArg Complex.im h
  simpa using him

private lemma map_re_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (X * Y).map Complex.re =
      X.map Complex.re * Y.map Complex.re - X.map Complex.im * Y.map Complex.im := by
  ext i j
  simp [Matrix.mul_apply, Complex.mul_re, Finset.sum_sub_distrib]

private lemma map_im_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    (X * Y).map Complex.im =
      X.map Complex.re * Y.map Complex.im + X.map Complex.im * Y.map Complex.re := by
  ext i j
  simp [Matrix.mul_apply, Complex.mul_im, Finset.sum_add_distrib]

private lemma fromBlocks_sub_real {n : ℕ}
    (A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.fromBlocks A₁ B₁ C₁ D₁ - Matrix.fromBlocks A₂ B₂ C₂ D₂ =
      Matrix.fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp [sub_eq_add_neg]

/-- Canonical realification Lie embedding `𝔲_n →ₗ⁅ℝ⁆ 𝔰𝔭_{2n}(ℝ)` sending `Z = A + i S`
(`Aᵀ = -A`, `Sᵀ = S`) to `[[A, S], [-S, A]] ∈ 𝔰𝔭_{2n}(ℝ)` (`main.tex:1554–1560`). -/
def uToSpLieHom (n : ℕ) :
    LieAlgebra.Unitary.u (Fin n) →ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin n) ℝ where
  toFun Z :=
    ⟨Matrix.fromBlocks (Z.1.map Complex.re) (Z.1.map Complex.im)
        (-(Z.1.map Complex.im)) (Z.1.map Complex.re), by
      rw [mem_sp_iff_blocks]
      have hre := map_re_transpose_of_mem_u Z.2
      have him := map_im_transpose_of_mem_u Z.2
      refine ⟨by rw [hre, neg_neg], him, ?_⟩
      rw [Matrix.transpose_neg, him]⟩
  map_add' Z₁ Z₂ := by
    apply Subtype.ext
    have hre : (Z₁.1 + Z₂.1).map Complex.re = Z₁.1.map Complex.re + Z₂.1.map Complex.re := by
      ext i j; simp
    have him : (Z₁.1 + Z₂.1).map Complex.im = Z₁.1.map Complex.im + Z₂.1.map Complex.im := by
      ext i j; simp
    change Matrix.fromBlocks ((Z₁.1 + Z₂.1).map Complex.re) ((Z₁.1 + Z₂.1).map Complex.im)
        (-((Z₁.1 + Z₂.1).map Complex.im)) ((Z₁.1 + Z₂.1).map Complex.re) =
      Matrix.fromBlocks (Z₁.1.map Complex.re) (Z₁.1.map Complex.im)
        (-(Z₁.1.map Complex.im)) (Z₁.1.map Complex.re) +
      Matrix.fromBlocks (Z₂.1.map Complex.re) (Z₂.1.map Complex.im)
        (-(Z₂.1.map Complex.im)) (Z₂.1.map Complex.re)
    rw [Matrix.fromBlocks_add, hre, him, neg_add]
  map_smul' r Z := by
    apply Subtype.ext
    have hre : (r • Z.1).map Complex.re = r • Z.1.map Complex.re := by
      ext i j; simp
    have him : (r • Z.1).map Complex.im = r • Z.1.map Complex.im := by
      ext i j; simp
    change Matrix.fromBlocks ((r • Z.1).map Complex.re) ((r • Z.1).map Complex.im)
        (-((r • Z.1).map Complex.im)) ((r • Z.1).map Complex.re) =
      r • Matrix.fromBlocks (Z.1.map Complex.re) (Z.1.map Complex.im)
        (-(Z.1.map Complex.im)) (Z.1.map Complex.re)
    rw [Matrix.fromBlocks_smul, hre, him, smul_neg]
  map_lie' {Z₁ Z₂} := by
    apply Subtype.ext
    set A₁ := Z₁.1.map Complex.re
    set S₁ := Z₁.1.map Complex.im
    set A₂ := Z₂.1.map Complex.re
    set S₂ := Z₂.1.map Complex.im
    have hre : (Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1).map Complex.re =
        (A₁ * A₂ - S₁ * S₂) - (A₂ * A₁ - S₂ * S₁) := by
      have hsub : (Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1).map Complex.re =
          (Z₁.1 * Z₂.1).map Complex.re - (Z₂.1 * Z₁.1).map Complex.re := by
        ext i j; simp
      rw [hsub, map_re_mul, map_re_mul]
    have him : (Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1).map Complex.im =
        (A₁ * S₂ + S₁ * A₂) - (A₂ * S₁ + S₂ * A₁) := by
      have hsub : (Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1).map Complex.im =
          (Z₁.1 * Z₂.1).map Complex.im - (Z₂.1 * Z₁.1).map Complex.im := by
        ext i j; simp
      rw [hsub, map_im_mul, map_im_mul]
    change Matrix.fromBlocks ((Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1).map Complex.re)
        ((Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1).map Complex.im)
        (-((Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1).map Complex.im))
        ((Z₁.1 * Z₂.1 - Z₂.1 * Z₁.1).map Complex.re) =
      Matrix.fromBlocks A₁ S₁ (-S₁) A₁ * Matrix.fromBlocks A₂ S₂ (-S₂) A₂ -
      Matrix.fromBlocks A₂ S₂ (-S₂) A₂ * Matrix.fromBlocks A₁ S₁ (-S₁) A₁
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, fromBlocks_sub_real, hre, him]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.fromBlocks_inj]
    refine ⟨by ext i j; simp; ring, trivial, by ext i j; simp; ring, by ext i j; simp; ring⟩

@[simp]
theorem uToSpLieHom_val (n : ℕ) (Z : LieAlgebra.Unitary.u (Fin n)) :
    (uToSpLieHom n Z).1 =
      Matrix.fromBlocks (Z.1.map Complex.re) (Z.1.map Complex.im)
        (-(Z.1.map Complex.im)) (Z.1.map Complex.re) := by
  rfl

theorem uToSpLieHom_injective (n : ℕ) : Function.Injective (uToSpLieHom n) := by
  intro Z₁ Z₂ h
  have hv := congrArg Subtype.val h
  simp only [uToSpLieHom_val, Matrix.fromBlocks_inj] at hv
  apply Subtype.ext
  ext i j
  apply Complex.ext
  · exact congrFun (congrFun hv.1 i) j
  · exact congrFun (congrFun hv.2.1 i) j

/-- Skew-symmetric real generator `E_{ij} - E_{ji} ∈ 𝔲_n` (`main.tex` eq. `(1535)`). -/
def uK (n : ℕ) (i j : Fin n) : LieAlgebra.Unitary.u (Fin n) :=
  ⟨Matrix.single i j (1 : ℂ) - Matrix.single j i (1 : ℂ), by
    rw [LieAlgebra.Unitary.mem_u, Matrix.conjTranspose_sub, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, star_one, neg_sub]⟩

/-- Purely imaginary symmetric generator `i (E_{ij} + E_{ji}) ∈ 𝔲_n` (`main.tex` eq. `(1537)`). -/
def uS (n : ℕ) (i j : Fin n) : LieAlgebra.Unitary.u (Fin n) :=
  ⟨Complex.I • (Matrix.single i j (1 : ℂ) + Matrix.single j i (1 : ℂ)), by
    rw [LieAlgebra.Unitary.mem_u, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one,
      Complex.star_def, Complex.conj_I, neg_smul, add_comm]⟩

@[simp]
theorem uK_val (n : ℕ) (i j : Fin n) :
    (uK n i j).1 = Matrix.single i j (1 : ℂ) - Matrix.single j i (1 : ℂ) := by
  rfl

@[simp]
theorem uS_val (n : ℕ) (i j : Fin n) :
    (uS n i j).1 = Complex.I • (Matrix.single i j (1 : ℂ) + Matrix.single j i (1 : ℂ)) := by
  rfl

/-- Under `uToSpLieHom`, `E_{ij} - E_{ji} ∈ 𝔲_n` maps to `a_{ij} - a_{ji} ∈ 𝔰𝔭_{2n}(ℝ)`. -/
theorem uToSpLieHom_uK (n : ℕ) (i j : Fin n) :
    uToSpLieHom n (uK n i j) = spA i j - spA j i := by
  apply Subtype.ext
  have hre : (uK n i j).1.map Complex.re =
      Matrix.single i j (1 : ℝ) - Matrix.single j i (1 : ℝ) := by
    ext a b
    simp only [uK_val, Matrix.map_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply,
      Complex.sub_re]
    split_ifs <;> simp
  have him : (uK n i j).1.map Complex.im = 0 := by
    ext a b
    simp only [uK_val, Matrix.map_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply,
      Complex.sub_im, Matrix.zero_apply]
    split_ifs <;> simp
  change Matrix.fromBlocks ((uK n i j).1.map Complex.re) ((uK n i j).1.map Complex.im)
      (-((uK n i j).1.map Complex.im)) ((uK n i j).1.map Complex.re) =
    (spA i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1 -
      (spA j i : LieAlgebra.Symplectic.sp (Fin n) ℝ).1
  rw [spA_val, spA_val, fromBlocks_sub_real, hre, him]
  simp only [neg_zero, sub_zero, sub_neg_eq_add, Matrix.fromBlocks_inj, true_and]
  abel

/-- Under `uToSpLieHom`, `i (E_{ij} + E_{ji}) ∈ 𝔲_n` maps to `b_{ij} - c_{ij} ∈ 𝔰𝔭_{2n}(ℝ)`. -/
theorem uToSpLieHom_uS (n : ℕ) (i j : Fin n) :
    uToSpLieHom n (uS n i j) = spB i j - spC i j := by
  apply Subtype.ext
  have hre : (uS n i j).1.map Complex.re = 0 := by
    ext a b
    simp only [uS_val, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.single, Matrix.of_apply, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, zero_sub, Complex.add_im, Matrix.zero_apply]
    split_ifs <;> simp
  have him : (uS n i j).1.map Complex.im =
      Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ) := by
    ext a b
    simp only [uS_val, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.single, Matrix.of_apply, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, Complex.add_re]
    split_ifs <;> simp
  change Matrix.fromBlocks ((uS n i j).1.map Complex.re) ((uS n i j).1.map Complex.im)
      (-((uS n i j).1.map Complex.im)) ((uS n i j).1.map Complex.re) =
    (spB i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1 -
      (spC i j : LieAlgebra.Symplectic.sp (Fin n) ℝ).1
  rw [spB_val, spC_val, fromBlocks_sub_real, hre, him]
  simp

/-- Block characterization of the compact unitary subalgebra
`range (uToSpLieHom n) ⊂ 𝔰𝔭_{2n}(ℝ)`. -/
theorem mem_range_uToSpLieHom_iff (n : ℕ) (M : LieAlgebra.Symplectic.sp (Fin n) ℝ) :
    M ∈ (uToSpLieHom n).range ↔
      M.1.toBlocks₁₁ = M.1.toBlocks₂₂ ∧ M.1.toBlocks₂₁ = -M.1.toBlocks₁₂ := by
  constructor
  · rintro ⟨Z, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨h11, h21⟩
    let Zmat : Matrix (Fin n) (Fin n) ℂ :=
      M.1.toBlocks₁₁.map Complex.ofReal + Complex.I • M.1.toBlocks₁₂.map Complex.ofReal
    have hZmem : Zmat ∈ LieAlgebra.Unitary.u (Fin n) := by
      rw [LieAlgebra.Unitary.mem_u_iff_entry]
      intro i j
      have h11t : M.1.toBlocks₁₁ j i = -M.1.toBlocks₁₁ i j := by
        have h := congrFun (congrFun (h11.trans (sp_toBlocks₂₂ M)) i) j
        simpa [Matrix.transpose_apply] using (neg_eq_iff_eq_neg.mp h.symm)
      have h12t : M.1.toBlocks₁₂ j i = M.1.toBlocks₁₂ i j :=
        congrFun (congrFun (sp_toBlocks₁₂_transpose M) i) j
      simp only [Zmat, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, h11t, h12t]
      push_cast
      ring
    refine ⟨⟨Zmat, hZmem⟩, ?_⟩
    apply Subtype.ext
    have hre : Zmat.map Complex.re = M.1.toBlocks₁₁ := by
      ext i j; simp [Zmat]
    have him : Zmat.map Complex.im = M.1.toBlocks₁₂ := by
      ext i j; simp [Zmat]
    change (uToSpLieHom n ⟨Zmat, hZmem⟩).1 = M.1
    rw [uToSpLieHom_val, hre, him, ← h21]
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks M.1]
    rw [h11]

/-- Skew-symmetric characterization of `range (uToSpLieHom n)`: `𝔰𝔭_{2n}(ℝ) ∩ 𝔰𝔬_{2n}(ℝ) = 𝔲_n`. -/
theorem mem_range_uToSpLieHom_iff_transpose (n : ℕ) (M : LieAlgebra.Symplectic.sp (Fin n) ℝ) :
    M ∈ (uToSpLieHom n).range ↔ M.1ᵀ = -M.1 := by
  rw [mem_range_uToSpLieHom_iff]
  have h22 := sp_toBlocks₂₂ M
  have h12 := sp_toBlocks₁₂_transpose M
  have h21 := sp_toBlocks₂₁_transpose M
  constructor
  · rintro ⟨h11, h21eq⟩
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M.1]
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks M.1]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, h12, h21, h21eq]
    have h11t : M.1.toBlocks₁₁ᵀ = -M.1.toBlocks₁₁ := by
      rw [← h11] at h22; exact neg_eq_iff_eq_neg.mp h22.symm
    have h22t : M.1.toBlocks₂₂ᵀ = -M.1.toBlocks₂₂ := by
      rw [← h11, h11t]
    simp [h11t, h22t]
  · intro ht
    have hblk : Matrix.fromBlocks M.1.toBlocks₁₁ᵀ M.1.toBlocks₂₁ᵀ M.1.toBlocks₁₂ᵀ M.1.toBlocks₂₂ᵀ =
        Matrix.fromBlocks (-M.1.toBlocks₁₁) (-M.1.toBlocks₁₂) (-M.1.toBlocks₂₁)
          (-M.1.toBlocks₂₂) := by
      rw [← Matrix.fromBlocks_transpose, ← Matrix.fromBlocks_neg, Matrix.fromBlocks_toBlocks, ht]
    rw [Matrix.fromBlocks_inj] at hblk
    refine ⟨?_, ?_⟩
    · rw [h22, hblk.1, neg_neg]
    · rw [← h21, hblk.2.1]

/-- Lie isomorphism between `𝔲_n` and its compact image inside `𝔰𝔭_{2n}(ℝ)`. -/
noncomputable def uEquivRangeSp (n : ℕ) :
    LieAlgebra.Unitary.u (Fin n) ≃ₗ⁅ℝ⁆ (uToSpLieHom n).range :=
  LieEquiv.ofInjective (uToSpLieHom n) (uToSpLieHom_injective n)

end UnitaryToSymplectic

/-! ### 2. Complex abelian ideal `𝒜 = span{X_{ij} - i Y_{ij}}` and generator brackets -/

section AbelianIdealAndBrackets

/-- Complex abelian Heisenberg subalgebra `𝒜 = {⟨X, -i X, 0⟩}` spanned by `X_{ij} - i Y_{ij}`
(`main.tex` eq. `(1544)`, `(1561)`–`(1564)`). -/
def sphericalAbelianIdeal (n : ℕ) : LieSubalgebra ℂ (MatrixHeisenberg ℂ n) where
  carrier := {u : MatrixHeisenberg ℂ n | u.Y = -Complex.I • u.X ∧ u.C = 0}
  add_mem' {u v} hu hv := by
    refine ⟨?_, ?_⟩
    · simp [hu.1, hv.1, smul_add]
    · simp [hu.2, hv.2]
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    refine ⟨?_, ?_⟩
    · simp only [MatrixHeisenberg.smul_Y, MatrixHeisenberg.smul_X, hu.1, smul_comm c (-Complex.I)]
    · simp [hu.2]
  lie_mem' {u v} hu hv := by
    refine ⟨by simp, ?_⟩
    simp only [MatrixHeisenberg.lie_C, hu.1, hv.1, Matrix.transpose_smul,
      Matrix.mul_smul, ← smul_sub, Matrix.trace_smul, smul_eq_mul]
    have htr : (u.X * v.Xᵀ - v.X * u.Xᵀ).trace = 0 := by
      rw [Matrix.trace_sub, ← Matrix.trace_transpose (v.X * u.Xᵀ),
        Matrix.transpose_mul, Matrix.transpose_transpose, sub_self]
    rw [htr, mul_zero]

@[simp]
theorem mem_sphericalAbelianIdeal_iff {n : ℕ} {u : MatrixHeisenberg ℂ n} :
    u ∈ sphericalAbelianIdeal n ↔ u.Y = -Complex.I • u.X ∧ u.C = 0 :=
  Iff.rfl

/-- `𝒜 = span{X_{ij} - i Y_{ij}}` is abelian (`main.tex` eq. `(1564)`). -/
theorem sphericalAbelianIdeal_isAbelian {n : ℕ} {u v : MatrixHeisenberg ℂ n}
    (hu : u ∈ sphericalAbelianIdeal n) (hv : v ∈ sphericalAbelianIdeal n) :
    ⁅u, v⁆ = 0 := by
  ext
  · simp
  · simp
  · simp only [MatrixHeisenberg.lie_C, MatrixHeisenberg.zero_C, hu.1, hv.1,
      Matrix.transpose_smul, Matrix.mul_smul, ← smul_sub, Matrix.trace_smul, smul_eq_mul]
    have htr : (u.X * v.Xᵀ - v.X * u.Xᵀ).trace = 0 := by
      rw [Matrix.trace_sub, ← Matrix.trace_transpose (v.X * u.Xᵀ),
        Matrix.transpose_mul, Matrix.transpose_transpose, sub_self]
    rw [htr, mul_zero]

instance instIsLieAbelianSphericalAbelianIdeal (n : ℕ) :
    IsLieAbelian (sphericalAbelianIdeal n) where
  trivial u v := Subtype.ext (sphericalAbelianIdeal_isAbelian u.2 v.2)

/-- Generator `Z_{ij} = X_{ij} - i Y_{ij}` of the abelian ideal `𝒜` (`main.tex` eq. `(1538)`). -/
def heisZ {n : ℕ} (i j : Fin n) : MatrixHeisenberg ℂ n :=
  heisX i j - Complex.I • heisY i j

theorem heisZ_def {n : ℕ} (i j : Fin n) :
    heisZ i j = heisX i j - Complex.I • heisY i j := by
  rfl

theorem heisZ_mem_sphericalAbelianIdeal {n : ℕ} (i j : Fin n) :
    heisZ i j ∈ sphericalAbelianIdeal n := by
  rw [mem_sphericalAbelianIdeal_iff]
  simp [heisZ_def, neg_smul]

/-- `[K^L_{ij}, X_{kl} - i Y_{kl}]` lies in `𝒜` (`main.tex` eq. `(1568)`). -/
theorem hspL_lie_KL_Z {n : ℕ} (i j k l : Fin n) :
    ⁅(hspLKL i j : HspLeftLieAlgebra ℂ n),
        (hspLX k l : HspLeftLieAlgebra ℂ n) - Complex.I • hspLY k l⁆ =
      (if j = k then (hspLX i l : HspLeftLieAlgebra ℂ n) - Complex.I • hspLY i l else 0) -
        (if i = k then (hspLX j l : HspLeftLieAlgebra ℂ n) - Complex.I • hspLY j l else 0) := by
  rw [hspLKL_def, sub_lie, lie_sub, lie_sub, lie_smul, lie_smul,
    hspL_lie_A_X, hspL_lie_A_X, hspL_lie_A_Y, hspL_lie_A_Y]
  by_cases hjk : j = k <;> by_cases hik : i = k <;>
    simp only [hjk, hik, ↓reduceIte, one_smul, zero_smul, neg_zero, smul_zero, sub_zero, zero_sub,
      neg_smul] <;> abel

/-- `[K^R_{ij}, X_{kl} - i Y_{kl}]` lies in `𝒜` (`main.tex` eq. `(1568)`). -/
theorem hspR_lie_KR_Z {n : ℕ} (i j k l : Fin n) :
    ⁅(hspRKR i j : HspRightLieAlgebra ℂ n),
        (hspRX k l : HspRightLieAlgebra ℂ n) - Complex.I • hspRY k l⁆ =
      (if j = l then (hspRX k i : HspRightLieAlgebra ℂ n) - Complex.I • hspRY k i else 0) -
        (if i = l then (hspRX k j : HspRightLieAlgebra ℂ n) - Complex.I • hspRY k j else 0) := by
  rw [hspRKR_def, sub_lie, lie_sub, lie_sub, lie_smul, lie_smul,
    hspR_lie_A_X, hspR_lie_A_X, hspR_lie_A_Y, hspR_lie_A_Y]
  by_cases hjl : j = l <;> by_cases hil : i = l <;>
    simp only [hjl, hil, ↓reduceIte, one_smul, zero_smul, neg_zero, smul_zero, sub_zero, zero_sub,
      neg_neg, neg_smul, smul_neg] <;> abel

/-- `[b^L_{ij} - c^L_{ij}, X_{kl} - i Y_{kl}] =
i (δ_{jk}(X_{il} - i Y_{il}) + δ_{ik}(X_{jl} - i Y_{jl}))` (`main.tex` eq. `(1572)`). -/
theorem hspL_lie_B_sub_C_Z {n : ℕ} (i j k l : Fin n) :
    ⁅(hspLB i j : HspLeftLieAlgebra ℂ n) - hspLCGen i j,
        (hspLX k l : HspLeftLieAlgebra ℂ n) - Complex.I • hspLY k l⁆ =
      Complex.I •
        ((if j = k then (hspLX i l : HspLeftLieAlgebra ℂ n) - Complex.I • hspLY i l else 0) +
         (if i = k then (hspLX j l : HspLeftLieAlgebra ℂ n) - Complex.I • hspLY j l else 0)) := by
  rw [sub_lie, lie_sub, lie_sub, lie_smul, lie_smul,
    hspL_lie_B_X, hspL_lie_B_Y, hspL_lie_CGen_X, hspL_lie_CGen_Y]
  by_cases hjk : j = k <;> by_cases hik : i = k <;>
    simp only [hjk, hik, ↓reduceIte, one_smul, zero_smul, smul_zero, sub_zero, zero_sub,
      add_zero, zero_add, smul_add, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add] <;> abel

/-- `[b^R_{ij} - c^R_{ij}, X_{kl} - i Y_{kl}] =
i (δ_{il}(X_{kj} - i Y_{kj}) + δ_{jl}(X_{ki} - i Y_{ki}))` (`main.tex` eq. `(1573)`). -/
theorem hspR_lie_B_sub_C_Z {n : ℕ} (i j k l : Fin n) :
    ⁅(hspRB i j : HspRightLieAlgebra ℂ n) - hspRCGen i j,
        (hspRX k l : HspRightLieAlgebra ℂ n) - Complex.I • hspRY k l⁆ =
      Complex.I •
        ((if i = l then (hspRX k j : HspRightLieAlgebra ℂ n) - Complex.I • hspRY k j else 0) +
         (if j = l then (hspRX k i : HspRightLieAlgebra ℂ n) - Complex.I • hspRY k i else 0)) := by
  rw [sub_lie, lie_sub, lie_sub, lie_smul, lie_smul,
    hspR_lie_B_X, hspR_lie_B_Y, hspR_lie_CGen_X, hspR_lie_CGen_Y]
  by_cases hil : i = l <;> by_cases hjl : j = l <;>
    simp only [hil, hjl, ↓reduceIte, one_smul, zero_smul, smul_zero, sub_zero, zero_sub,
      add_zero, zero_add, neg_zero, neg_smul, smul_neg, smul_add, smul_sub, smul_smul,
      Complex.I_mul_I, sub_neg_eq_add]
  abel

end AbelianIdealAndBrackets

/-! ### 3. Two-sided compact extension `(𝔲_n ⊕ 𝔲_n) ⋊ ℋ^{(n)}_ℂ` and Lemma `SPLEM` -/

section TwoSidedCompactExtension

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable instance instModuleRealMatrixHeisenbergComplex (n : ℕ) :
    Module ℝ (MatrixHeisenberg ℂ n) where
  one_smul u := by ext <;> simp
  mul_smul r s u := by ext <;> simp [mul_smul]
  smul_zero r := by ext <;> simp
  smul_add r u v := by ext <;> simp [smul_add]
  add_smul r s u := by ext <;> simp [add_smul]
  zero_smul u := by ext <;> simp

noncomputable instance instLieAlgebraRealMatrixHeisenbergComplex (n : ℕ) :
    LieAlgebra ℝ (MatrixHeisenberg ℂ n) where
  lie_smul r u v := by
    ext
    · simp
    · simp
    · simp only [MatrixHeisenberg.lie_C, MatrixHeisenberg.smul_X, MatrixHeisenberg.smul_Y,
        MatrixHeisenberg.smul_C, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
        ← smul_sub, Matrix.trace_smul]

/-- Complexification embedding `𝔰𝔭_{2n}(ℝ) →ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ (𝔰𝔭_{2n}(ℂ))`. -/
def spRealToComplex (n : ℕ) :
    LieAlgebra.Symplectic.sp (Fin n) ℝ →ₗ⁅ℝ⁆
      RestrictScalars ℝ ℂ (LieAlgebra.Symplectic.sp (Fin n) ℂ) where
  toFun M :=
    (RestrictScalars.addEquiv ℝ ℂ _).symm ⟨M.1.map Complex.ofReal, by
      have hM := (mem_sp_iff_blocks M.1.toBlocks₁₁ M.1.toBlocks₁₂ M.1.toBlocks₂₁ M.1.toBlocks₂₂).mp
        (by rw [Matrix.fromBlocks_toBlocks]; exact M.2)
      have hmap : M.1.map Complex.ofReal =
          Matrix.fromBlocks (M.1.toBlocks₁₁.map Complex.ofReal)
            (M.1.toBlocks₁₂.map Complex.ofReal)
            (M.1.toBlocks₂₁.map Complex.ofReal)
            (M.1.toBlocks₂₂.map Complex.ofReal) := by
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks M.1]
        ext (i | i) (j | j) <;> rfl
      rw [hmap, mem_sp_iff_blocks]
      refine ⟨?_, ?_, ?_⟩
      · ext i j
        have h := congrFun (congrFun hM.1 i) j
        simpa [Matrix.transpose_apply] using congrArg Complex.ofReal h
      · ext i j
        have h := congrFun (congrFun hM.2.1 i) j
        simpa [Matrix.transpose_apply] using congrArg Complex.ofReal h
      · ext i j
        have h := congrFun (congrFun hM.2.2 i) j
        simpa [Matrix.transpose_apply] using congrArg Complex.ofReal h⟩
  map_add' M₁ M₂ := by
    apply (RestrictScalars.addEquiv ℝ ℂ _).injective
    apply Subtype.ext
    ext i j; simp
  map_smul' r M := by
    apply (RestrictScalars.addEquiv ℝ ℂ _).injective
    apply Subtype.ext
    ext i j; simp [Complex.real_smul]
  map_lie' {M₁ M₂} := by
    apply (RestrictScalars.addEquiv ℝ ℂ _).injective
    apply Subtype.ext
    change (M₁.1 * M₂.1 - M₂.1 * M₁.1).map Complex.ofReal =
      M₁.1.map Complex.ofReal * M₂.1.map Complex.ofReal -
        M₂.1.map Complex.ofReal * M₁.1.map Complex.ofReal
    ext i j
    simp [Matrix.mul_apply]

@[simp]
theorem spRealToComplex_val (n : ℕ) (M : LieAlgebra.Symplectic.sp (Fin n) ℝ) :
    ((RestrictScalars.addEquiv ℝ ℂ _ (spRealToComplex n M)).1) = M.1.map Complex.ofReal := by
  rfl

theorem spRealToComplex_injective (n : ℕ) : Function.Injective (spRealToComplex n) := by
  intro M₁ M₂ h
  have hv := congrArg (fun x ↦ (RestrictScalars.addEquiv ℝ ℂ _ x).1) h
  apply Subtype.ext
  ext i j
  exact Complex.ofReal_injective (congrFun (congrFun hv i) j)

/-- Composite real embedding `𝔲_n →ₗ⁅ℝ⁆ RestrictScalars ℝ ℂ (𝔰𝔭_{2n}(ℂ))`. -/
noncomputable def uToSpComplexLieHom (n : ℕ) :
    LieAlgebra.Unitary.u (Fin n) →ₗ⁅ℝ⁆
      RestrictScalars ℝ ℂ (LieAlgebra.Symplectic.sp (Fin n) ℂ) :=
  (spRealToComplex n).comp (uToSpLieHom n)

theorem uToSpComplexLieHom_injective (n : ℕ) : Function.Injective (uToSpComplexLieHom n) :=
  (spRealToComplex_injective n).comp (uToSpLieHom_injective n)

private noncomputable def uToSpComplexVal (n : ℕ) (Z : LieAlgebra.Unitary.u (Fin n)) :
    LieAlgebra.Symplectic.sp (Fin n) ℂ :=
  RestrictScalars.addEquiv ℝ ℂ _ (uToSpComplexLieHom n Z)

private lemma uToSpComplexVal_add (n : ℕ) (Z₁ Z₂ : LieAlgebra.Unitary.u (Fin n)) :
    uToSpComplexVal n (Z₁ + Z₂) = uToSpComplexVal n Z₁ + uToSpComplexVal n Z₂ := by
  simp [uToSpComplexVal, map_add]

private lemma uToSpComplexVal_smul (n : ℕ) (r : ℝ) (Z : LieAlgebra.Unitary.u (Fin n)) :
    uToSpComplexVal n (r • Z) = (r : ℂ) • uToSpComplexVal n Z := by
  simp only [uToSpComplexVal, map_smul]
  rfl

private lemma uToSpComplexVal_lie (n : ℕ) (Z₁ Z₂ : LieAlgebra.Unitary.u (Fin n)) :
    uToSpComplexVal n ⁅Z₁, Z₂⁆ = ⁅uToSpComplexVal n Z₁, uToSpComplexVal n Z₂⁆ := by
  simp only [uToSpComplexVal, LieHom.map_lie]
  rfl

private lemma uToSpComplexVal_toBlocks₁₁ (n : ℕ) (Z : LieAlgebra.Unitary.u (Fin n)) :
    (uToSpComplexVal n Z).1.toBlocks₁₁ = (Z.1.map Complex.re).map Complex.ofReal := by
  ext i j; rfl

private lemma uToSpComplexVal_toBlocks₁₂ (n : ℕ) (Z : LieAlgebra.Unitary.u (Fin n)) :
    (uToSpComplexVal n Z).1.toBlocks₁₂ = (Z.1.map Complex.im).map Complex.ofReal := by
  ext i j; rfl

private lemma uToSpComplexVal_toBlocks₂₁ (n : ℕ) (Z : LieAlgebra.Unitary.u (Fin n)) :
    (uToSpComplexVal n Z).1.toBlocks₂₁ = -((Z.1.map Complex.im).map Complex.ofReal) := by
  ext i j
  change Complex.ofReal (-(Z.1.map Complex.im) i j) = -Complex.ofReal ((Z.1.map Complex.im) i j)
  simp

private lemma real_smul_eq_complex_smul {n : ℕ} (r : ℝ) (u : MatrixHeisenberg ℂ n) :
    r • u = (r : ℂ) • u := by
  ext <;> simp [Complex.real_smul]

/-- Left compact unitary derivation action `𝔲_n →ₗ⁅ℝ⁆ Der_ℝ(ℋ^{(n)}_ℂ)` obtained by restricting
`spLeftDerivation ℂ n` along `uToSpComplexLieHom n`. -/
noncomputable def uLeftDerivation (n : ℕ) :
    LieAlgebra.Unitary.u (Fin n) →ₗ⁅ℝ⁆
      LieDerivation ℝ (MatrixHeisenberg ℂ n) (MatrixHeisenberg ℂ n) where
  toFun Z :=
    { toFun := fun u ↦ spLeftDerivation ℂ n (uToSpComplexVal n Z) u
      map_add' := fun u v ↦ map_add _ u v
      map_smul' := fun r u ↦ by
        rw [real_smul_eq_complex_smul, map_smul, RingHom.id_apply, ← real_smul_eq_complex_smul]
      leibniz' := fun u v ↦ (spLeftDerivation ℂ n (uToSpComplexVal n Z)).leibniz' u v }
  map_add' Z₁ Z₂ := by
    ext u : 1
    change spLeftDerivation ℂ n (uToSpComplexVal n (Z₁ + Z₂)) u = _
    rw [uToSpComplexVal_add, map_add]; rfl
  map_smul' r Z := by
    ext u : 1
    change spLeftDerivation ℂ n (uToSpComplexVal n (r • Z)) u =
      r • spLeftDerivation ℂ n (uToSpComplexVal n Z) u
    rw [uToSpComplexVal_smul, map_smul, real_smul_eq_complex_smul]; rfl
  map_lie' {Z₁ Z₂} := by
    ext u : 1
    change spLeftDerivation ℂ n (uToSpComplexVal n ⁅Z₁, Z₂⁆) u = _
    rw [uToSpComplexVal_lie, LieHom.map_lie]; rfl

/-- Right compact unitary derivation action `𝔲_n →ₗ⁅ℝ⁆ Der_ℝ(ℋ^{(n)}_ℂ)` obtained by restricting
`spRightDerivation ℂ n` along `uToSpComplexLieHom n`. -/
noncomputable def uRightDerivation (n : ℕ) :
    LieAlgebra.Unitary.u (Fin n) →ₗ⁅ℝ⁆
      LieDerivation ℝ (MatrixHeisenberg ℂ n) (MatrixHeisenberg ℂ n) where
  toFun Z :=
    { toFun := fun u ↦ spRightDerivation ℂ n (uToSpComplexVal n Z) u
      map_add' := fun u v ↦ map_add _ u v
      map_smul' := fun r u ↦ by
        rw [real_smul_eq_complex_smul, map_smul, RingHom.id_apply, ← real_smul_eq_complex_smul]
      leibniz' := fun u v ↦ (spRightDerivation ℂ n (uToSpComplexVal n Z)).leibniz' u v }
  map_add' Z₁ Z₂ := by
    ext u : 1
    change spRightDerivation ℂ n (uToSpComplexVal n (Z₁ + Z₂)) u = _
    rw [uToSpComplexVal_add, map_add]; rfl
  map_smul' r Z := by
    ext u : 1
    change spRightDerivation ℂ n (uToSpComplexVal n (r • Z)) u =
      r • spRightDerivation ℂ n (uToSpComplexVal n Z) u
    rw [uToSpComplexVal_smul, map_smul, real_smul_eq_complex_smul]; rfl
  map_lie' {Z₁ Z₂} := by
    ext u : 1
    change spRightDerivation ℂ n (uToSpComplexVal n ⁅Z₁, Z₂⁆) u = _
    rw [uToSpComplexVal_lie, LieHom.map_lie]; rfl

@[simp]
theorem uLeftDerivation_apply_X (n : ℕ) (Z : LieAlgebra.Unitary.u (Fin n))
    (u : MatrixHeisenberg ℂ n) :
    (uLeftDerivation n Z u).X =
      (Z.1.map Complex.re).map Complex.ofReal * u.X -
        (Z.1.map Complex.im).map Complex.ofReal * u.Y := by
  change (spLeftDerivation ℂ n (uToSpComplexVal n Z) u).X = _
  rw [spLeftDerivation_apply_X, uToSpComplexVal_toBlocks₁₁, uToSpComplexVal_toBlocks₂₁]
  have ht : ((Z.1.map Complex.re).map Complex.ofReal)ᵀ =
      -((Z.1.map Complex.re).map Complex.ofReal) := by
    have hre := map_re_transpose_of_mem_u Z.2
    ext i j
    have h := congrFun (congrFun hre i) j
    simpa [Matrix.transpose_apply] using congrArg Complex.ofReal h
  rw [ht, neg_mul, neg_neg, neg_mul, sub_eq_add_neg]

@[simp]
theorem uLeftDerivation_apply_Y (n : ℕ) (Z : LieAlgebra.Unitary.u (Fin n))
    (u : MatrixHeisenberg ℂ n) :
    (uLeftDerivation n Z u).Y =
      (Z.1.map Complex.im).map Complex.ofReal * u.X +
        (Z.1.map Complex.re).map Complex.ofReal * u.Y := by
  change (spLeftDerivation ℂ n (uToSpComplexVal n Z) u).Y = _
  rw [spLeftDerivation_apply_Y, uToSpComplexVal_toBlocks₁₁, uToSpComplexVal_toBlocks₁₂]

@[simp]
theorem uLeftDerivation_apply_C (n : ℕ) (Z : LieAlgebra.Unitary.u (Fin n))
    (u : MatrixHeisenberg ℂ n) :
    (uLeftDerivation n Z u).C = 0 := by
  exact spLeftDerivation_apply_C (uToSpComplexVal n Z) u

@[simp]
theorem uRightDerivation_apply_X (n : ℕ) (Z : LieAlgebra.Unitary.u (Fin n))
    (u : MatrixHeisenberg ℂ n) :
    (uRightDerivation n Z u).X =
      -(u.X * (Z.1.map Complex.re).map Complex.ofReal) -
        u.Y * (Z.1.map Complex.im).map Complex.ofReal := by
  change (spRightDerivation ℂ n (uToSpComplexVal n Z) u).X = _
  rw [spRightDerivation_apply_X, uToSpComplexVal_toBlocks₁₁, uToSpComplexVal_toBlocks₁₂]
  have ht : ((Z.1.map Complex.re).map Complex.ofReal)ᵀ =
      -((Z.1.map Complex.re).map Complex.ofReal) := by
    have hre := map_re_transpose_of_mem_u Z.2
    ext i j
    have h := congrFun (congrFun hre i) j
    simpa [Matrix.transpose_apply] using congrArg Complex.ofReal h
  rw [ht, mul_neg]

@[simp]
theorem uRightDerivation_apply_Y (n : ℕ) (Z : LieAlgebra.Unitary.u (Fin n))
    (u : MatrixHeisenberg ℂ n) :
    (uRightDerivation n Z u).Y =
      u.X * (Z.1.map Complex.im).map Complex.ofReal -
        u.Y * (Z.1.map Complex.re).map Complex.ofReal := by
  change (spRightDerivation ℂ n (uToSpComplexVal n Z) u).Y = _
  rw [spRightDerivation_apply_Y, uToSpComplexVal_toBlocks₁₁, uToSpComplexVal_toBlocks₂₁,
    mul_neg, neg_neg]

@[simp]
theorem uRightDerivation_apply_C (n : ℕ) (Z : LieAlgebra.Unitary.u (Fin n))
    (u : MatrixHeisenberg ℂ n) :
    (uRightDerivation n Z u).C = 0 := by
  exact spRightDerivation_apply_C (uToSpComplexVal n Z) u

/-- Although left and right `𝔰𝔭_{2n}` actions on `ℋ^{(n)}` do not commute, their maximal compact
unitary subalgebras `𝔲_n^L` and `𝔲_n^R` DO commute as derivations on `MatrixHeisenberg ℂ n`. -/
theorem uLeftDerivation_comm_uRightDerivation (n : ℕ)
    (Z₁ Z₂ : LieAlgebra.Unitary.u (Fin n)) :
    ⁅uLeftDerivation n Z₁, uRightDerivation n Z₂⁆ = 0 := by
  ext u : 1
  ext a b
  · simp only [LieDerivation.commutator_apply, LieDerivation.zero_apply,
      MatrixHeisenberg.sub_X, MatrixHeisenberg.zero_X]
    have hX : (uLeftDerivation n Z₁ (uRightDerivation n Z₂ u)).X -
        (uRightDerivation n Z₂ (uLeftDerivation n Z₁ u)).X = 0 := by
      simp only [uLeftDerivation_apply_X, uRightDerivation_apply_X, uRightDerivation_apply_Y,
        uLeftDerivation_apply_Y, mul_sub, sub_mul, add_mul, mul_neg, Matrix.mul_assoc]
      abel
    exact congrFun (congrFun hX a) b
  · simp only [LieDerivation.commutator_apply, LieDerivation.zero_apply,
      MatrixHeisenberg.sub_Y, MatrixHeisenberg.zero_Y]
    have hY : (uLeftDerivation n Z₁ (uRightDerivation n Z₂ u)).Y -
        (uRightDerivation n Z₂ (uLeftDerivation n Z₁ u)).Y = 0 := by
      simp only [uLeftDerivation_apply_Y, uRightDerivation_apply_X, uRightDerivation_apply_Y,
        uLeftDerivation_apply_X, mul_sub, sub_mul, add_mul, mul_neg, Matrix.mul_assoc]
      abel
    exact congrFun (congrFun hY a) b
  · simp

/-- Combined two-sided compact unitary derivation `(𝔲_n ⊕ 𝔲_n) →ₗ⁅ℝ⁆ Der_ℝ(ℋ^{(n)}_ℂ)`. -/
noncomputable def uProdDerivation (n : ℕ) :
    (LieAlgebra.Unitary.u (Fin n) × LieAlgebra.Unitary.u (Fin n)) →ₗ⁅ℝ⁆
      LieDerivation ℝ (MatrixHeisenberg ℂ n) (MatrixHeisenberg ℂ n) where
  toFun p := uLeftDerivation n p.1 + uRightDerivation n p.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r p := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]
  map_lie' {p q} := by
    have h1 : ⁅uLeftDerivation n p.1, uRightDerivation n q.2⁆ = 0 :=
      uLeftDerivation_comm_uRightDerivation n p.1 q.2
    have h2 : ⁅uRightDerivation n p.2, uLeftDerivation n q.1⁆ = 0 := by
      rw [← lie_skew, uLeftDerivation_comm_uRightDerivation, neg_zero]
    change uLeftDerivation n ⁅p.1, q.1⁆ + uRightDerivation n ⁅p.2, q.2⁆ =
      ⁅uLeftDerivation n p.1 + uRightDerivation n p.2,
        uLeftDerivation n q.1 + uRightDerivation n q.2⁆
    simp only [LieHom.map_lie, add_lie, lie_add, h1, h2, add_zero, zero_add]

/-- Two-sided compact unitary Heisenberg extension `(𝔲_n ⊕ 𝔲_n) ⋊ ℋ^{(n)}_ℂ`. -/
abbrev HuLieAlgebra (n : ℕ) :=
  LieAlgebra.SemiDirectSum (MatrixHeisenberg ℂ n)
    (LieAlgebra.Unitary.u (Fin n) × LieAlgebra.Unitary.u (Fin n))
    (uProdDerivation n)

/-- The abelian ideal `𝒜 = {⟨X, -i X, 0⟩}` viewed as a real Lie subalgebra of `ℋ^{(n)}_ℂ`. -/
noncomputable def sphericalAbelianReal (n : ℕ) : LieSubalgebra ℝ (MatrixHeisenberg ℂ n) where
  carrier := {u : MatrixHeisenberg ℂ n | u.Y = -Complex.I • u.X ∧ u.C = 0}
  add_mem' {u v} hu hv := (sphericalAbelianIdeal n).add_mem hu hv
  zero_mem' := (sphericalAbelianIdeal n).zero_mem
  smul_mem' r {u} hu := by
    rw [real_smul_eq_complex_smul]
    exact (sphericalAbelianIdeal n).smul_mem (r : ℂ) hu
  lie_mem' {u v} hu hv := (sphericalAbelianIdeal n).lie_mem hu hv

@[simp]
theorem mem_sphericalAbelianReal_iff {n : ℕ} {u : MatrixHeisenberg ℂ n} :
    u ∈ sphericalAbelianReal n ↔ u ∈ sphericalAbelianIdeal n :=
  Iff.rfl

instance instIsLieAbelianSphericalAbelianReal (n : ℕ) :
    IsLieAbelian (sphericalAbelianReal n) where
  trivial u v := Subtype.ext (sphericalAbelianIdeal_isAbelian u.2 v.2)

theorem uLeftDerivation_mem_sphericalAbelianIdeal (n : ℕ)
    (Z : LieAlgebra.Unitary.u (Fin n)) {u : MatrixHeisenberg ℂ n}
    (hu : u ∈ sphericalAbelianIdeal n) :
    uLeftDerivation n Z u ∈ sphericalAbelianIdeal n := by
  rw [mem_sphericalAbelianIdeal_iff] at hu ⊢
  refine ⟨?_, uLeftDerivation_apply_C n Z u⟩
  rw [uLeftDerivation_apply_Y, uLeftDerivation_apply_X, hu.1]
  ext a b
  simp only [neg_smul, Matrix.mul_neg, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination ((Z.1.map Complex.im).map Complex.ofReal * u.X) a b * hI

theorem uRightDerivation_mem_sphericalAbelianIdeal (n : ℕ)
    (Z : LieAlgebra.Unitary.u (Fin n)) {u : MatrixHeisenberg ℂ n}
    (hu : u ∈ sphericalAbelianIdeal n) :
    uRightDerivation n Z u ∈ sphericalAbelianIdeal n := by
  rw [mem_sphericalAbelianIdeal_iff] at hu ⊢
  refine ⟨?_, uRightDerivation_apply_C n Z u⟩
  rw [uRightDerivation_apply_Y, uRightDerivation_apply_X, hu.1]
  ext a b
  simp only [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.sub_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (u.X * (Z.1.map Complex.im).map Complex.ofReal) a b * hI

theorem uProdDerivation_mem_sphericalAbelianIdeal (n : ℕ)
    (p : LieAlgebra.Unitary.u (Fin n) × LieAlgebra.Unitary.u (Fin n))
    {u : MatrixHeisenberg ℂ n} (hu : u ∈ sphericalAbelianIdeal n) :
    uProdDerivation n p u ∈ sphericalAbelianIdeal n :=
  (sphericalAbelianIdeal n).add_mem
    (uLeftDerivation_mem_sphericalAbelianIdeal n p.1 hu)
    (uRightDerivation_mem_sphericalAbelianIdeal n p.2 hu)

/-- Induced left `𝔲_n`-derivation action on the abelian ideal `𝒜`. -/
noncomputable def uLeftAbelianDerivation (n : ℕ) :
    LieAlgebra.Unitary.u (Fin n) →ₗ⁅ℝ⁆
      LieDerivation ℝ (sphericalAbelianReal n) (sphericalAbelianReal n) where
  toFun Z :=
    { toFun := fun u ↦ ⟨uLeftDerivation n Z u.1,
        uLeftDerivation_mem_sphericalAbelianIdeal n Z u.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (uLeftDerivation n Z) u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (map_smul (uLeftDerivation n Z) r u.1)
      leibniz' := fun u v ↦ Subtype.ext ((uLeftDerivation n Z).leibniz' u.1 v.1) }
  map_add' Z₁ Z₂ := by ext u : 1; apply Subtype.ext; simp [map_add]
  map_smul' r Z := by ext u : 1; apply Subtype.ext; simp [map_smul]
  map_lie' {Z₁ Z₂} := by
    ext u : 1
    apply Subtype.ext
    change uLeftDerivation n ⁅Z₁, Z₂⁆ u.1 =
      uLeftDerivation n Z₁ (uLeftDerivation n Z₂ u.1) -
        uLeftDerivation n Z₂ (uLeftDerivation n Z₁ u.1)
    rw [LieHom.map_lie]
    rfl

/-- Induced right `𝔲_n`-derivation action on the abelian ideal `𝒜`. -/
noncomputable def uRightAbelianDerivation (n : ℕ) :
    LieAlgebra.Unitary.u (Fin n) →ₗ⁅ℝ⁆
      LieDerivation ℝ (sphericalAbelianReal n) (sphericalAbelianReal n) where
  toFun Z :=
    { toFun := fun u ↦ ⟨uRightDerivation n Z u.1,
        uRightDerivation_mem_sphericalAbelianIdeal n Z u.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (uRightDerivation n Z) u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (map_smul (uRightDerivation n Z) r u.1)
      leibniz' := fun u v ↦ Subtype.ext ((uRightDerivation n Z).leibniz' u.1 v.1) }
  map_add' Z₁ Z₂ := by ext u : 1; apply Subtype.ext; simp [map_add]
  map_smul' r Z := by ext u : 1; apply Subtype.ext; simp [map_smul]
  map_lie' {Z₁ Z₂} := by
    ext u : 1
    apply Subtype.ext
    change uRightDerivation n ⁅Z₁, Z₂⁆ u.1 =
      uRightDerivation n Z₁ (uRightDerivation n Z₂ u.1) -
        uRightDerivation n Z₂ (uRightDerivation n Z₁ u.1)
    rw [LieHom.map_lie]
    rfl

/-- Induced two-sided `(𝔲_n ⊕ 𝔲_n)`-derivation action on the abelian ideal `𝒜`. -/
noncomputable def uProdAbelianDerivation (n : ℕ) :
    (LieAlgebra.Unitary.u (Fin n) × LieAlgebra.Unitary.u (Fin n)) →ₗ⁅ℝ⁆
      LieDerivation ℝ (sphericalAbelianReal n) (sphericalAbelianReal n) where
  toFun p :=
    { toFun := fun u ↦ ⟨uProdDerivation n p u.1,
        uProdDerivation_mem_sphericalAbelianIdeal n p u.2⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (uProdDerivation n p) u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (map_smul (uProdDerivation n p) r u.1)
      leibniz' := fun u v ↦ Subtype.ext ((uProdDerivation n p).leibniz' u.1 v.1) }
  map_add' p q := by ext u : 1; apply Subtype.ext; simp [map_add]
  map_smul' r p := by ext u : 1; apply Subtype.ext; simp [map_smul]
  map_lie' {p q} := by
    ext u : 1
    apply Subtype.ext
    change uProdDerivation n ⁅p, q⁆ u.1 =
      uProdDerivation n p (uProdDerivation n q u.1) -
        uProdDerivation n q (uProdDerivation n p u.1)
    rw [LieHom.map_lie]
    rfl

/-- The spherical subalgebra `𝔨 ⊂ (𝔲_n ⊕ 𝔲_n) ⋊ ℋ^{(n)}_ℂ` (`main.tex` eq. `(1534)`–`(1539)`). -/
noncomputable def sphericalSubalgebraHu (n : ℕ) : LieSubalgebra ℝ (HuLieAlgebra n) where
  carrier := {z : HuLieAlgebra n | z.left ∈ sphericalAbelianIdeal n}
  add_mem' {x y} hx hy := (sphericalAbelianIdeal n).add_mem hx hy
  zero_mem' := (sphericalAbelianIdeal n).zero_mem
  smul_mem' r {x} hx := (sphericalAbelianReal n).smul_mem r hx
  lie_mem' {x y} hx hy := by
    change ⁅x.left, y.left⁆ + uProdDerivation n x.right y.left -
        uProdDerivation n y.right x.left ∈ sphericalAbelianIdeal n
    exact (sphericalAbelianIdeal n).sub_mem
      ((sphericalAbelianIdeal n).add_mem
        ((sphericalAbelianIdeal n).lie_mem hx hy)
        (uProdDerivation_mem_sphericalAbelianIdeal n x.right hy))
      (uProdDerivation_mem_sphericalAbelianIdeal n y.right hx)

@[simp]
theorem mem_sphericalSubalgebraHu_iff {n : ℕ} {z : HuLieAlgebra n} :
    z ∈ sphericalSubalgebraHu n ↔ z.left ∈ sphericalAbelianIdeal n :=
  Iff.rfl

/-- Lemma 5.2 (`\label{SPLEM}`, `main.tex:1532–1578`): the spherical subalgebra `𝔨` is isomorphic
as a real Lie algebra to the semidirect sum `(𝔲_n ⊕ 𝔲_n) ⋊ 𝒜`. -/
noncomputable def splemSphericalSubalgebraEquiv (n : ℕ) :
    sphericalSubalgebraHu n ≃ₗ⁅ℝ⁆
      LieAlgebra.SemiDirectSum (sphericalAbelianReal n)
        (LieAlgebra.Unitary.u (Fin n) × LieAlgebra.Unitary.u (Fin n))
        (uProdAbelianDerivation n) where
  toFun z := ⟨⟨z.1.left, z.2⟩, z.1.right⟩
  invFun w := ⟨⟨w.left.1, w.right⟩, w.left.2⟩
  left_inv z := by apply Subtype.ext; ext <;> rfl
  right_inv w := by ext <;> rfl
  map_add' x y := by ext <;> rfl
  map_smul' r x := by ext <;> rfl
  map_lie' {x y} := by
    apply LieAlgebra.SemiDirectSum.ext
    · apply Subtype.ext; rfl
    · rfl

/-! ### 4. Single-sided `SPLEM` isomorphisms and intersection `𝔨^L ∩ 𝔥𝔤𝔩^L` -/

/-- Single-sided left spherical subalgebra `𝔨^L ⊂ RestrictScalars ℝ ℂ (𝔥𝔰𝔭^L_{2n}(ℂ))`
(`main.tex:1532–1578`). -/
noncomputable def sphericalSubalgebraHspLeft (n : ℕ) :
    LieSubalgebra ℝ (RestrictScalars ℝ ℂ (HspLeftLieAlgebra ℂ n)) where
  carrier := {z |
    (RestrictScalars.addEquiv ℝ ℂ _ z).left ∈ sphericalAbelianIdeal n ∧
      (RestrictScalars.addEquiv ℝ ℂ _).symm (RestrictScalars.addEquiv ℝ ℂ _ z).right ∈
        (uToSpComplexLieHom n).range}
  add_mem' {x y} hx hy :=
    ⟨(sphericalAbelianIdeal n).add_mem hx.1 hy.1,
      (uToSpComplexLieHom n).range.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨(sphericalAbelianIdeal n).zero_mem, (uToSpComplexLieHom n).range.zero_mem⟩
  smul_mem' r {x} hx := by
    refine ⟨?_, ?_⟩
    · exact (sphericalAbelianIdeal n).smul_mem (r : ℂ) hx.1
    · rcases hx.2 with ⟨Z, hZ⟩
      refine ⟨r • Z, ?_⟩
      rw [map_smul, hZ]
      rfl
  lie_mem' {x y} hx hy := by
    rcases hx.2 with ⟨Zx, hZx⟩
    rcases hy.2 with ⟨Zy, hZy⟩
    have hZx' : (RestrictScalars.addEquiv ℝ ℂ _ x).right = uToSpComplexVal n Zx := by
      have := congrArg (RestrictScalars.addEquiv ℝ ℂ _) hZx
      simpa [uToSpComplexVal] using this.symm
    have hZy' : (RestrictScalars.addEquiv ℝ ℂ _ y).right = uToSpComplexVal n Zy := by
      have := congrArg (RestrictScalars.addEquiv ℝ ℂ _) hZy
      simpa [uToSpComplexVal] using this.symm
    refine ⟨?_, ?_⟩
    · change ⁅(RestrictScalars.addEquiv ℝ ℂ _ x).left, (RestrictScalars.addEquiv ℝ ℂ _ y).left⁆ +
        spLeftDerivation ℂ n (RestrictScalars.addEquiv ℝ ℂ _ x).right
          (RestrictScalars.addEquiv ℝ ℂ _ y).left -
        spLeftDerivation ℂ n (RestrictScalars.addEquiv ℝ ℂ _ y).right
          (RestrictScalars.addEquiv ℝ ℂ _ x).left ∈ sphericalAbelianIdeal n
      rw [hZx', hZy']
      exact (sphericalAbelianIdeal n).sub_mem
        ((sphericalAbelianIdeal n).add_mem
          ((sphericalAbelianIdeal n).lie_mem hx.1 hy.1)
          (uLeftDerivation_mem_sphericalAbelianIdeal n Zx hy.1))
        (uLeftDerivation_mem_sphericalAbelianIdeal n Zy hx.1)
    · refine ⟨⁅Zx, Zy⁆, ?_⟩
      apply (RestrictScalars.addEquiv ℝ ℂ _).injective
      change uToSpComplexVal n ⁅Zx, Zy⁆ =
        ⁅(RestrictScalars.addEquiv ℝ ℂ _ x).right, (RestrictScalars.addEquiv ℝ ℂ _ y).right⁆
      rw [uToSpComplexVal_lie, hZx', hZy']

@[simp]
theorem mem_sphericalSubalgebraHspLeft_iff {n : ℕ}
    {z : RestrictScalars ℝ ℂ (HspLeftLieAlgebra ℂ n)} :
    z ∈ sphericalSubalgebraHspLeft n ↔
      (RestrictScalars.addEquiv ℝ ℂ _ z).left ∈ sphericalAbelianIdeal n ∧
        (RestrictScalars.addEquiv ℝ ℂ _).symm (RestrictScalars.addEquiv ℝ ℂ _ z).right ∈
          (uToSpComplexLieHom n).range :=
  Iff.rfl

private noncomputable def splemLeftInvHom (n : ℕ) :
    LieAlgebra.SemiDirectSum (sphericalAbelianReal n)
      (LieAlgebra.Unitary.u (Fin n)) (uLeftAbelianDerivation n) →ₗ⁅ℝ⁆
        sphericalSubalgebraHspLeft n where
  toFun w :=
    ⟨(RestrictScalars.addEquiv ℝ ℂ _).symm ⟨w.left.1, uToSpComplexVal n w.right⟩,
      ⟨w.left.2, ⟨w.right, by simp [uToSpComplexVal]⟩⟩⟩
  map_add' x y := by
    apply Subtype.ext
    apply (RestrictScalars.addEquiv ℝ ℂ _).injective
    apply LieAlgebra.SemiDirectSum.ext
    · rfl
    · exact uToSpComplexVal_add n x.right y.right
  map_smul' r x := by
    apply Subtype.ext
    apply (RestrictScalars.addEquiv ℝ ℂ _).injective
    apply LieAlgebra.SemiDirectSum.ext
    · exact real_smul_eq_complex_smul r x.left.1
    · exact uToSpComplexVal_smul n r x.right
  map_lie' {x y} := by
    apply Subtype.ext
    apply (RestrictScalars.addEquiv ℝ ℂ _).injective
    apply LieAlgebra.SemiDirectSum.ext
    · rfl
    · exact uToSpComplexVal_lie n x.right y.right

/-- Single-sided left Lemma `SPLEM`: `𝔨^L ≃ₗ⁅ℝ⁆ 𝔲_n ⋊ 𝒜`. -/
noncomputable def splemLeftSubalgebraEquiv (n : ℕ) :
    sphericalSubalgebraHspLeft n ≃ₗ⁅ℝ⁆
      LieAlgebra.SemiDirectSum (sphericalAbelianReal n)
        (LieAlgebra.Unitary.u (Fin n)) (uLeftAbelianDerivation n) :=
  (LieEquiv.ofBijective (splemLeftInvHom n)
    ⟨by
      intro x y h
      have hv := congrArg (fun a ↦ RestrictScalars.addEquiv ℝ ℂ _ a.1) h
      have hL : x.left = y.left := Subtype.ext (congrArg LieAlgebra.SemiDirectSum.left hv)
      have hRval : uToSpComplexVal n x.right = uToSpComplexVal n y.right :=
        congrArg LieAlgebra.SemiDirectSum.right hv
      have hR : x.right = y.right :=
        uToSpComplexLieHom_injective n ((RestrictScalars.addEquiv ℝ ℂ _).injective hRval)
      exact LieAlgebra.SemiDirectSum.ext hL hR,
     by
      rintro ⟨z, hu, Z, hZ⟩
      refine ⟨⟨⟨(RestrictScalars.addEquiv ℝ ℂ _ z).left, hu⟩, Z⟩, ?_⟩
      apply Subtype.ext
      apply (RestrictScalars.addEquiv ℝ ℂ _).injective
      apply LieAlgebra.SemiDirectSum.ext
      · rfl
      · have := congrArg (RestrictScalars.addEquiv ℝ ℂ _) hZ
        simpa [splemLeftInvHom, uToSpComplexVal] using this⟩).symm

/-- Single-sided right spherical subalgebra `𝔨^R ⊂ RestrictScalars ℝ ℂ (𝔥𝔰𝔭^R_{2n}(ℂ))`
(`main.tex:1532–1578`). -/
noncomputable def sphericalSubalgebraHspRight (n : ℕ) :
    LieSubalgebra ℝ (RestrictScalars ℝ ℂ (HspRightLieAlgebra ℂ n)) where
  carrier := {z |
    (RestrictScalars.addEquiv ℝ ℂ _ z).left ∈ sphericalAbelianIdeal n ∧
      (RestrictScalars.addEquiv ℝ ℂ _).symm (RestrictScalars.addEquiv ℝ ℂ _ z).right ∈
        (uToSpComplexLieHom n).range}
  add_mem' {x y} hx hy :=
    ⟨(sphericalAbelianIdeal n).add_mem hx.1 hy.1,
      (uToSpComplexLieHom n).range.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨(sphericalAbelianIdeal n).zero_mem, (uToSpComplexLieHom n).range.zero_mem⟩
  smul_mem' r {x} hx := by
    refine ⟨?_, ?_⟩
    · exact (sphericalAbelianIdeal n).smul_mem (r : ℂ) hx.1
    · rcases hx.2 with ⟨Z, hZ⟩
      refine ⟨r • Z, ?_⟩
      rw [map_smul, hZ]
      rfl
  lie_mem' {x y} hx hy := by
    rcases hx.2 with ⟨Zx, hZx⟩
    rcases hy.2 with ⟨Zy, hZy⟩
    have hZx' : (RestrictScalars.addEquiv ℝ ℂ _ x).right = uToSpComplexVal n Zx := by
      have := congrArg (RestrictScalars.addEquiv ℝ ℂ _) hZx
      simpa [uToSpComplexVal] using this.symm
    have hZy' : (RestrictScalars.addEquiv ℝ ℂ _ y).right = uToSpComplexVal n Zy := by
      have := congrArg (RestrictScalars.addEquiv ℝ ℂ _) hZy
      simpa [uToSpComplexVal] using this.symm
    refine ⟨?_, ?_⟩
    · change ⁅(RestrictScalars.addEquiv ℝ ℂ _ x).left, (RestrictScalars.addEquiv ℝ ℂ _ y).left⁆ +
        spRightDerivation ℂ n (RestrictScalars.addEquiv ℝ ℂ _ x).right
          (RestrictScalars.addEquiv ℝ ℂ _ y).left -
        spRightDerivation ℂ n (RestrictScalars.addEquiv ℝ ℂ _ y).right
          (RestrictScalars.addEquiv ℝ ℂ _ x).left ∈ sphericalAbelianIdeal n
      rw [hZx', hZy']
      exact (sphericalAbelianIdeal n).sub_mem
        ((sphericalAbelianIdeal n).add_mem
          ((sphericalAbelianIdeal n).lie_mem hx.1 hy.1)
          (uRightDerivation_mem_sphericalAbelianIdeal n Zx hy.1))
        (uRightDerivation_mem_sphericalAbelianIdeal n Zy hx.1)
    · refine ⟨⁅Zx, Zy⁆, ?_⟩
      apply (RestrictScalars.addEquiv ℝ ℂ _).injective
      change uToSpComplexVal n ⁅Zx, Zy⁆ =
        ⁅(RestrictScalars.addEquiv ℝ ℂ _ x).right, (RestrictScalars.addEquiv ℝ ℂ _ y).right⁆
      rw [uToSpComplexVal_lie, hZx', hZy']

@[simp]
theorem mem_sphericalSubalgebraHspRight_iff {n : ℕ}
    {z : RestrictScalars ℝ ℂ (HspRightLieAlgebra ℂ n)} :
    z ∈ sphericalSubalgebraHspRight n ↔
      (RestrictScalars.addEquiv ℝ ℂ _ z).left ∈ sphericalAbelianIdeal n ∧
        (RestrictScalars.addEquiv ℝ ℂ _).symm (RestrictScalars.addEquiv ℝ ℂ _ z).right ∈
          (uToSpComplexLieHom n).range :=
  Iff.rfl

private noncomputable def splemRightInvHom (n : ℕ) :
    LieAlgebra.SemiDirectSum (sphericalAbelianReal n)
      (LieAlgebra.Unitary.u (Fin n)) (uRightAbelianDerivation n) →ₗ⁅ℝ⁆
        sphericalSubalgebraHspRight n where
  toFun w :=
    ⟨(RestrictScalars.addEquiv ℝ ℂ _).symm ⟨w.left.1, uToSpComplexVal n w.right⟩,
      ⟨w.left.2, ⟨w.right, by simp [uToSpComplexVal]⟩⟩⟩
  map_add' x y := by
    apply Subtype.ext
    apply (RestrictScalars.addEquiv ℝ ℂ _).injective
    apply LieAlgebra.SemiDirectSum.ext
    · rfl
    · exact uToSpComplexVal_add n x.right y.right
  map_smul' r x := by
    apply Subtype.ext
    apply (RestrictScalars.addEquiv ℝ ℂ _).injective
    apply LieAlgebra.SemiDirectSum.ext
    · exact real_smul_eq_complex_smul r x.left.1
    · exact uToSpComplexVal_smul n r x.right
  map_lie' {x y} := by
    apply Subtype.ext
    apply (RestrictScalars.addEquiv ℝ ℂ _).injective
    apply LieAlgebra.SemiDirectSum.ext
    · rfl
    · exact uToSpComplexVal_lie n x.right y.right

/-- Single-sided right Lemma `SPLEM`: `𝔨^R ≃ₗ⁅ℝ⁆ 𝔲_n ⋊ 𝒜`. -/
noncomputable def splemRightSubalgebraEquiv (n : ℕ) :
    sphericalSubalgebraHspRight n ≃ₗ⁅ℝ⁆
      LieAlgebra.SemiDirectSum (sphericalAbelianReal n)
        (LieAlgebra.Unitary.u (Fin n)) (uRightAbelianDerivation n) :=
  (LieEquiv.ofBijective (splemRightInvHom n)
    ⟨by
      intro x y h
      have hv := congrArg (fun a ↦ RestrictScalars.addEquiv ℝ ℂ _ a.1) h
      have hL : x.left = y.left := Subtype.ext (congrArg LieAlgebra.SemiDirectSum.left hv)
      have hRval : uToSpComplexVal n x.right = uToSpComplexVal n y.right :=
        congrArg LieAlgebra.SemiDirectSum.right hv
      have hR : x.right = y.right :=
        uToSpComplexLieHom_injective n ((RestrictScalars.addEquiv ℝ ℂ _).injective hRval)
      exact LieAlgebra.SemiDirectSum.ext hL hR,
     by
      rintro ⟨z, hu, Z, hZ⟩
      refine ⟨⟨⟨(RestrictScalars.addEquiv ℝ ℂ _ z).left, hu⟩, Z⟩, ?_⟩
      apply Subtype.ext
      apply (RestrictScalars.addEquiv ℝ ℂ _).injective
      apply LieAlgebra.SemiDirectSum.ext
      · rfl
      · have := congrArg (RestrictScalars.addEquiv ℝ ℂ _) hZ
        simpa [splemRightInvHom, uToSpComplexVal] using this⟩).symm

/-- The left `𝔥𝔤𝔩^L_n` subalgebra inside `RestrictScalars ℝ ℂ (𝔥𝔰𝔭^L_{2n}(ℂ))`, consisting of
elements whose symplectic part lies in `range (glToSpLieHom ℂ n)`. -/
def hglLeftInHspLeft (n : ℕ) :
    LieSubalgebra ℝ (RestrictScalars ℝ ℂ (HspLeftLieAlgebra ℂ n)) where
  carrier := {z | (RestrictScalars.addEquiv ℝ ℂ _ z).right ∈ (glToSpLieHom ℂ n).range}
  add_mem' hx hy := (glToSpLieHom ℂ n).range.add_mem hx hy
  zero_mem' := (glToSpLieHom ℂ n).range.zero_mem
  smul_mem' r _ hx := (glToSpLieHom ℂ n).range.smul_mem (r : ℂ) hx
  lie_mem' hx hy := (glToSpLieHom ℂ n).range.lie_mem hx hy

@[simp]
theorem mem_hglLeftInHspLeft_iff {n : ℕ}
    {z : RestrictScalars ℝ ℂ (HspLeftLieAlgebra ℂ n)} :
    z ∈ hglLeftInHspLeft n ↔
      (RestrictScalars.addEquiv ℝ ℂ _ z).right ∈ (glToSpLieHom ℂ n).range :=
  Iff.rfl

/-- Intersection identity `𝔨^L ∩ 𝔥𝔤𝔩^L = {z ∈ 𝔥𝔤𝔩^L | z.left ∈ 𝒜 ∧ z.right ∈ 𝔰𝔬_n(ℝ)}`
(`main.tex` eq. `(1593)`). -/
theorem mem_sphericalSubalgebraHspLeft_inf_hglLeft_iff (n : ℕ)
    (z : RestrictScalars ℝ ℂ (HspLeftLieAlgebra ℂ n)) :
    z ∈ sphericalSubalgebraHspLeft n ⊓ hglLeftInHspLeft n ↔
      (RestrictScalars.addEquiv ℝ ℂ _ z).left ∈ sphericalAbelianIdeal n ∧
        ∃ K : LieAlgebra.Orthogonal.so (Fin n) ℝ,
          (RestrictScalars.addEquiv ℝ ℂ _ z).right =
            glToSpLieHom ℂ n (K.1.map Complex.ofReal) := by
  change z ∈ sphericalSubalgebraHspLeft n ∧ z ∈ hglLeftInHspLeft n ↔ _
  rw [mem_sphericalSubalgebraHspLeft_iff, mem_hglLeftInHspLeft_iff]
  constructor
  · rintro ⟨⟨hu, ⟨Z, hZ⟩⟩, ⟨A, hA⟩⟩
    refine ⟨hu, ?_⟩
    have hvZ : (uToSpComplexVal n Z).1 = (RestrictScalars.addEquiv ℝ ℂ _ z).right.1 := by
      have := congrArg (fun a ↦ (RestrictScalars.addEquiv ℝ ℂ _ a).1) hZ
      simpa [uToSpComplexVal] using this
    have hvA : (glToSpLieHom ℂ n A).1 = (RestrictScalars.addEquiv ℝ ℂ _ z).right.1 :=
      congrArg Subtype.val hA
    have h11 : (Z.1.map Complex.re).map Complex.ofReal = A := by
      have h := congrArg Matrix.toBlocks₁₁ (hvZ.trans hvA.symm)
      simpa [uToSpComplexVal_toBlocks₁₁, glToSpLieHom_val] using h
    have hso : Z.1.map Complex.re ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ := by
      rw [LieAlgebra.Orthogonal.so, mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule]
      simpa [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] using
        map_re_transpose_of_mem_u Z.2
    refine ⟨⟨Z.1.map Complex.re, hso⟩, ?_⟩
    rw [h11]
    exact hA.symm
  · rintro ⟨hu, ⟨K, hK⟩⟩
    have hKt : K.1ᵀ = -K.1 := by
      have h : K.1 ∈ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin n) (Fin n) ℝ) := K.2
      rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
      simpa [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.mul_one, Matrix.one_mul] using h
    have hKu : K.1.map Complex.ofReal ∈ LieAlgebra.Unitary.u (Fin n) := by
      rw [LieAlgebra.Unitary.mem_u_iff_entry]
      intro i j
      have h := congrFun (congrFun hKt i) j
      simpa [Matrix.transpose_apply] using congrArg Complex.ofReal h
    refine ⟨⟨hu, ⟨⟨K.1.map Complex.ofReal, hKu⟩, ?_⟩⟩, ⟨K.1.map Complex.ofReal, hK.symm⟩⟩
    apply (RestrictScalars.addEquiv ℝ ℂ _).injective
    apply Subtype.ext
    have hre : (K.1.map Complex.ofReal).map Complex.re = K.1 := by
      ext i j; simp
    have him : (K.1.map Complex.ofReal).map Complex.im = 0 := by
      ext i j; simp
    change (Matrix.fromBlocks ((K.1.map Complex.ofReal).map Complex.re)
        ((K.1.map Complex.ofReal).map Complex.im)
        (-((K.1.map Complex.ofReal).map Complex.im))
        ((K.1.map Complex.ofReal).map Complex.re)).map Complex.ofReal =
      (RestrictScalars.addEquiv ℝ ℂ _ z).right.1
    rw [hre, him, hK, glToSpLieHom_val]
    ext (i | i) (j | j)
    · rfl
    · simp
    · simp
    · have h := congrFun (congrFun hKt i) j
      simpa [Matrix.transpose_apply] using congrArg Complex.ofReal (neg_eq_iff_eq_neg.mp h.symm)

end TwoSidedCompactExtension

end Papers.arxiv_2412_11604
