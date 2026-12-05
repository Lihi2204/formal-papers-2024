module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakuan Frankson, "Finding an Isomorphism
   between the Riordan Group and a Subgroup of the Double Riordan Group", arXiv:2410.10709,
   https://arxiv.org/abs/2410.10709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.MultipleGroup

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Ordinary and Double Riordan Groups: Foundations and Checkerboard Embedding

This module formalizes Section 1 (Definitions 1–4 and Theorems 1–4) and the checkerboard
embedding `ψ : R_C → DR` from Section 2 of Shakuan Frankson, *Finding an Isomorphism between
the Riordan Group and a Subgroup of the Double Riordan Group* (`arXiv:2410.10709v1`), on
canonical `PaperLib` Riordan-group carriers under standard Lean axioms.

## Main declarations and source correspondence

`main.tex` (`arXiv:2410.10709v1`, lines 72–206):
- **Definition 1 (lines 75–80)**: `ogf`, `coeffExtract`, `ogf_injective`, `ogf_coeff`.
- **Definitions 2–3 (lines 83–102)**: `IsRiordanMatrix`, `toMatrix_isRiordanMatrix`,
  `riordan_isLowerTriangular`, `isRiordanMatrix_iff_colGen`, `isRiordanMatrix_field_iff`.
- **Theorem 1 (lines 107–136, FTRA)**: `ftra_ogf`, `ftra_iff`.
- **Theorem 2 (lines 139–151)**: `riordan_mul_eq`, `riordan_toMatrix_mul`, `riordan_inv_eq`,
  `riordan_one_eq`, `riordan_toMatrix_one`, `riordan_toMatrix_mul_inv`,
  `riordan_toMatrix_inv_mul`.
- **Definition 4 & checkerboard remark (lines 154–163)**: `doubleRiordan_col_even`,
  `doubleRiordan_col_odd`, `doubleRiordan_cols_first_five`,
  `doubleRiordan_eq_aerated_checkerboard_of_f_eq`, `doubleRiordan_checkerboard_aerated_rep`.
- **Theorem 3 (lines 167–185, FTDRA)**: `isUnit_coeff_one_of_sq_eq`, `isEven_ltMulVec_of_isEven`,
  `isOdd_ltMulVec_of_isOdd`, `ftdra_even_iff`, `ftdra_odd_cleared_iff`,
  `doubleRiordan_sqrtRatio_sq_mul`, `ftdra_odd_iff`, `doubleRiordan_exists_sqrt_prodF`,
  `doubleRiordan_exists_sqrt_prodF_field`.
- **Theorem 4 (lines 187–198)**: `doubleRiordan_mul_root_eq`, `doubleRiordan_inv_root_eq`,
  `doubleRiordan_one_eq`, `doubleRiordan_toMatrix_one`, `doubleRiordan_toMatrix_mul`.
- **Section 2 intro `ψ : R_C → DR` (lines 201–205)**: `checkerboardPsi`,
  `checkerboardPsi_injective`, `mem_range_checkerboardPsi_iff`, `checkerboardPsi_toMatrix`,
  `checkerboardEquivRange`.
- **Non-vacuity witnesses**: `riordan_pascal_witness_int`, `doubleRiordan_ftdra_witness_int`,
  `doubleRiordan_checkerboard_witness_int`, `doubleRiordan_exists_root_witness_rat`.
-/

public section

namespace Papers.arxiv_2410_10709

open scoped PowerSeries
open Combinatorics
open PowerSeries (coeff constantCoeff shift expand contract subst HasSubst IsEven IsOdd
  isEven_iff isOdd_iff isEven_one isOdd_X isEven_X_pow coeff_mk coeff_X coeff_X_pow coeff_one
  coeff_C coeff_succ_X_mul coeff_zero_eq_constantCoeff_apply isUnit_iff_constantCoeff
  isUnit_shift_iff X_mul_shift_of_constantCoeff_zero shift_X_mul)

/-! ### 1. Ordinary Generating Functions and Coefficient Extraction -/

section OGF

variable {R : Type*}

/-- The ordinary generating function `∑ k ≥ 0, a k * X ^ k` of a sequence `a : ℕ → R`. -/
noncomputable def ogf (a : ℕ → R) : R⟦X⟧ := PowerSeries.mk a

/-- Unfolding formula for `ogf`. -/
theorem ogf_def (a : ℕ → R) : ogf a = PowerSeries.mk a := by rfl

section SemiringOGF

variable [Semiring R]

/-- The `k`-th coefficient of `ogf a` is `a k`. -/
@[simp] theorem coeff_ogf (a : ℕ → R) (k : ℕ) : coeff k (ogf a) = a k := by
  rw [ogf_def, coeff_mk]

/-- Reconstructing a power series `A` as the ordinary generating function of its coefficients. -/
@[simp] theorem ogf_coeff (A : R⟦X⟧) : ogf (fun k ↦ coeff k A) = A := by ext k; simp

/-- The ordinary generating function map `ogf` is injective. -/
theorem ogf_injective : Function.Injective (ogf (R := R)) := fun a b h ↦ by
  ext k; simpa using congrArg (coeff k) h

/-- The coefficient extraction operator `[z^k] A` on formal power series `R⟦X⟧`. -/
noncomputable def coeffExtract (k : ℕ) (A : R⟦X⟧) : R := coeff k A

/-- Unfolding formula for `coeffExtract`. -/
theorem coeffExtract_def (k : ℕ) (A : R⟦X⟧) : coeffExtract k A = coeff k A := by rfl

/-- Extracting the `k`-th coefficient of `ogf a` returns `a k`. -/
@[simp] theorem coeffExtract_ogf (a : ℕ → R) (k : ℕ) : coeffExtract k (ogf a) = a k := by
  rw [coeffExtract_def, coeff_ogf]

end SemiringOGF

end OGF

/-! ### 2. Ordinary Riordan Matrices, FTRA, and Group Structure -/

section OrdinaryRiordan

variable {R : Type*} [CommRing R]

/-- Predicate characterizing `ℕ × ℕ` matrices arising as proper Riordan arrays over `R`. -/
def IsRiordanMatrix (M : Matrix ℕ ℕ R) : Prop := ∃ D : RiordanArray R, M = D.toMatrix

/-- Unfolding formula for `IsRiordanMatrix`. -/
theorem isRiordanMatrix_def (M : Matrix ℕ ℕ R) :
    IsRiordanMatrix M = (∃ D : RiordanArray R, M = D.toMatrix) := by rfl

/-- Characterization of `IsRiordanMatrix`. -/
@[simp] theorem isRiordanMatrix_iff {M : Matrix ℕ ℕ R} :
    IsRiordanMatrix M ↔ ∃ D : RiordanArray R, M = D.toMatrix := by rw [isRiordanMatrix_def]

/-- Every proper Riordan array yields a Riordan matrix via `D.toMatrix`. -/
theorem toMatrix_isRiordanMatrix (D : RiordanArray R) : IsRiordanMatrix D.toMatrix := ⟨D, rfl⟩

/-- Every proper Riordan array has a lower-triangular matrix representation. -/
theorem riordan_isLowerTriangular (D : RiordanArray R) : D.toMatrix.IsLowerTriangular :=
  D.isLowerTriangular_toMatrix

/-- Every matrix satisfying `IsRiordanMatrix` is lower triangular. -/
theorem isLowerTriangular_of_isRiordanMatrix {M : Matrix ℕ ℕ R} (hM : IsRiordanMatrix M) :
    M.IsLowerTriangular := by
  rcases hM with ⟨D, rfl⟩; exact D.isLowerTriangular_toMatrix

/-- The `k`-th column generating function of a Riordan array `D` equals `D.g * D.f ^ k`. -/
theorem colGen_riordan (D : RiordanArray R) (k : ℕ) :
    ogf (fun n ↦ D.toMatrix n k) = D.g * D.f ^ k := by
  ext n; simp [RiordanArray.entry_def]

/-- Column-generating-function characterization of `IsRiordanMatrix` over `R`. -/
theorem isRiordanMatrix_iff_colGen (M : Matrix ℕ ℕ R) :
    IsRiordanMatrix M ↔
      ∃ g f : R⟦X⟧, IsUnit (constantCoeff g) ∧ constantCoeff f = 0 ∧
        IsUnit (coeff 1 f) ∧ ∀ k : ℕ, ogf (fun n ↦ M n k) = g * f ^ k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨D, rfl⟩
    exact ⟨D.g, D.f, D.isUnit_constantCoeff_g, D.constantCoeff_f, D.isUnit_coeff_one_f,
      colGen_riordan D⟩
  · rintro ⟨g, f, hg0, hf0, hf1, hcol⟩
    refine ⟨⟨g, f, hg0, hf0, hf1⟩, ?_⟩
    ext n k; simpa [RiordanArray.entry_def] using congrArg (coeff n) (hcol k)

/-- Column-generating-function characterization of `IsRiordanMatrix` over a field `F`. -/
theorem isRiordanMatrix_field_iff {F : Type*} [Field F] (M : Matrix ℕ ℕ F) :
    IsRiordanMatrix M ↔
      ∃ g f : F⟦X⟧, constantCoeff g ≠ 0 ∧ constantCoeff f = 0 ∧
        coeff 1 f ≠ 0 ∧ ∀ k : ℕ, ogf (fun n ↦ M n k) = g * f ^ k := by
  simp only [isRiordanMatrix_iff_colGen, isUnit_iff_ne_zero]

/-- Generating-function form of the Fundamental Theorem of Riordan Arrays (FTRA). -/
theorem ftra_ogf (D : RiordanArray R) (a : ℕ → R) :
    ogf (D.toMatrix.ltMulVec a) = D.g * (ogf a).subst D.f := by
  have ha : a = fun k ↦ coeff k (ogf a) := (funext (coeff_ogf a)).symm
  conv_lhs => rw [ogf_def, ha, D.mk_ltMulVec_toMatrix (ogf a)]

/-- Fundamental Theorem of Riordan Arrays (FTRA): `(g, f) * a = b ↔ B(z) = g(z) A(f(z))`. -/
theorem ftra_iff (D : RiordanArray R) (a b : ℕ → R) :
    D.toMatrix.ltMulVec a = b ↔ ogf b = D.g * (ogf a).subst D.f := by
  rw [← ftra_ogf D a]; exact ⟨fun h ↦ by rw [h], fun h ↦ ogf_injective h.symm⟩

/-- Multiplication rule for proper Riordan arrays: `(g, f) * (G, F) = (g G(f), F(f))`. -/
theorem riordan_mul_eq (D₁ D₂ : RiordanArray R) :
    (D₁ * D₂).g = D₁.g * D₂.g.subst D₁.f ∧ (D₁ * D₂).f = D₂.f.subst D₁.f :=
  ⟨RiordanArray.mul_g D₁ D₂, RiordanArray.mul_f D₁ D₂⟩

/-- Matrix compatibility of Riordan group multiplication. -/
theorem riordan_toMatrix_mul (D₁ D₂ : RiordanArray R) :
    (D₁ * D₂).toMatrix = D₁.toMatrix.ltMul D₂.toMatrix := RiordanArray.toMatrix_mul D₁ D₂

/-- Inverse formula for `(g, f)`: `(D⁻¹).g * g(f̄) = 1` and `(D⁻¹).f = f̄`. -/
theorem riordan_inv_eq (D : RiordanArray R) :
    (D⁻¹).g * D.g.subst (D⁻¹).f = 1 ∧
      (D⁻¹).f = D.f.substInvOfIsUnit D.isUnit_coeff_one_f :=
  ⟨D.inv_g_mul_subst_inv, D.inv_f⟩

/-- Identity element `(1, z)` of the Riordan group. -/
theorem riordan_one_eq :
    (1 : RiordanArray R).g = 1 ∧ (1 : RiordanArray R).f = PowerSeries.X :=
  ⟨RiordanArray.one_g, RiordanArray.one_f⟩

/-- Matrix representation of the identity Riordan array. -/
theorem riordan_toMatrix_one : (1 : RiordanArray R).toMatrix = 1 := RiordanArray.toMatrix_one

/-- Matrix right inverse identity for Riordan arrays. -/
theorem riordan_toMatrix_mul_inv (D : RiordanArray R) :
    D.toMatrix.ltMul (D⁻¹).toMatrix = 1 := D.toMatrix_mul_inv

/-- Matrix left inverse identity for Riordan arrays. -/
theorem riordan_toMatrix_inv_mul (D : RiordanArray R) :
    (D⁻¹).toMatrix.ltMul D.toMatrix = 1 := D.toMatrix_inv_mul

end OrdinaryRiordan

/-! ### 3. Double Riordan Arrays and Checkerboard Specialization -/

section DoubleRiordanDef

variable {R : Type*} [CommRing R]

/-- Even-index column generating series of a double Riordan array `(g, f₁, f₂)`. -/
theorem doubleRiordan_col_even (D : DoubleRiordanArray R) (q : ℕ) :
    D.colGen (2 * q) = D.g * (D.f 0 * D.f 1) ^ q := D.colGen_double_even q

/-- Odd-index column generating series of a double Riordan array `(g, f₁, f₂)`. -/
theorem doubleRiordan_col_odd (D : DoubleRiordanArray R) (q : ℕ) :
    D.colGen (2 * q + 1) = D.g * D.f 0 * (D.f 0 * D.f 1) ^ q := D.colGen_double_odd q

/-- The first five column generating series of `(g, f₁, f₂)` are
`[g, g f₁, g (f₁ f₂), g f₁ (f₁ f₂), g (f₁ f₂)²]`. -/
theorem doubleRiordan_cols_first_five (D : DoubleRiordanArray R) :
    D.colGen 0 = D.g ∧ D.colGen 1 = D.g * D.f 0 ∧ D.colGen 2 = D.g * (D.f 0 * D.f 1) ∧
      D.colGen 3 = D.g * D.f 0 * (D.f 0 * D.f 1) ∧ D.colGen 4 = D.g * (D.f 0 * D.f 1) ^ 2 := by
  refine ⟨by simp, ?_, ?_, ?_, doubleRiordan_col_even D 2⟩
  · simpa using doubleRiordan_col_odd D 0
  · simpa using doubleRiordan_col_even D 1
  · simpa using doubleRiordan_col_odd D 1

private lemma colGen_eq_mul_pow_of_f_eq (D : DoubleRiordanArray R) (hf : D.f 0 = D.f 1)
    (m : ℕ) : D.colGen m = D.g * D.f 0 ^ m := by
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [← two_mul, doubleRiordan_col_even, ← hf, ← sq, ← pow_mul]
  · rw [doubleRiordan_col_odd, ← hf, ← sq, ← pow_mul, mul_assoc, ← pow_succ']

/-- When `D.f 0 = D.f 1`, `D` arises from a checkerboard Riordan array `C` with matching matrix
and checkerboard sparsity (`n % 2 ≠ m % 2 → D_{n,m} = 0`). -/
theorem doubleRiordan_eq_aerated_checkerboard_of_f_eq (D : DoubleRiordanArray R)
    (hf : D.f 0 = D.f 1) :
    ∃ C : ↥(RiordanArray.checkerboardSubgroup R),
      MultipleRiordanArray.checkerboardEmb R C = D ∧ D.toMatrix = C.1.toMatrix ∧
        (∀ m : ℕ, D.colGen m = D.g * D.f 0 ^ m) ∧
        (∀ n m : ℕ, n % 2 ≠ m % 2 → D.toMatrix n m = 0) := by
  let C : ↥(RiordanArray.checkerboardSubgroup R) :=
    ⟨RiordanArray.checkerboardOf D.g (D.f 0) D.isUnit_constantCoeff_g (D.isUnit_coeff_one_f 0)
      D.isEven_g (D.isOdd_f 0), RiordanArray.checkerboardOf_mem _ _ _ _ _ _⟩
  have hcol : ∀ m : ℕ, D.colGen m = D.g * D.f 0 ^ m := colGen_eq_mul_pow_of_f_eq D hf
  refine ⟨C, DoubleRiordanArray.ext₂ (by rw [MultipleRiordanArray.checkerboardEmb_g]; rfl)
      (by rw [MultipleRiordanArray.checkerboardEmb_f_zero]; rfl)
      (by rw [MultipleRiordanArray.checkerboardEmb_f_one, ← hf]; rfl),
    by ext n m; rw [MultipleRiordanArray.toMatrix_apply, MultipleRiordanArray.entry_def, hcol m,
      RiordanArray.toMatrix_apply, RiordanArray.entry_def]; rfl,
    hcol, fun n m hnm ↦ ?_⟩
  rw [MultipleRiordanArray.toMatrix_apply, MultipleRiordanArray.entry_def, hcol m]
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact isEven_iff.mp (D.isEven_g.mul ((D.isOdd_f 0).pow_of_even ⟨q, rfl⟩)) n
      (Nat.odd_iff.mpr (by omega))
  · exact isOdd_iff.mp (D.isEven_g.mul_isOdd ((D.isOdd_f 0).pow_of_odd ⟨q, rfl⟩)) n
      (Nat.even_iff.mpr (by omega))

/-- When `D.f 0 = D.f 1`, `D` is the `2`-aeration of a classical proper Riordan array `R₀`:
`D.g = R₀.g.expand 2 _` and `D.f 0 = D.f 1 = aeratedShift 2 _ R₀.f`. -/
theorem doubleRiordan_checkerboard_aerated_rep (D : DoubleRiordanArray R)
    (hf : D.f 0 = D.f 1) :
    ∃ R₀ : RiordanArray R, D.g = R₀.g.expand 2 (by decide) ∧
      D.f 0 = PowerSeries.aeratedShift 2 (by decide) R₀.f ∧
      D.f 1 = PowerSeries.aeratedShift 2 (by decide) R₀.f := by
  let R₀ : RiordanArray R :=
    { g := D.contractG, f := PowerSeries.X * D.contractF 0
      isUnit_constantCoeff_g := by rw [D.constantCoeff_contractG]; exact D.isUnit_constantCoeff_g
      constantCoeff_f := by simp
      isUnit_coeff_one_f := by
        rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply, D.constantCoeff_contractF]
        exact D.isUnit_coeff_one_f 0 }
  have hf0 : D.f 0 = PowerSeries.aeratedShift 2 (by decide) R₀.f := by
    rw [PowerSeries.aeratedShift_def, show R₀.f = PowerSeries.X * D.contractF 0 from rfl,
      shift_X_mul, D.X_mul_expand_contractF 0]
  exact ⟨R₀, D.expand_contractG.symm, hf0, hf.symm.trans hf0⟩

end DoubleRiordanDef

/-! ### 4. Fundamental Theorem of Double Riordan Arrays (FTDRA) -/

section FTDRA

variable {R : Type*} [CommRing R]

private lemma coeff_two_mul_of_constantCoeff_zero {u v : R⟦X⟧}
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    coeff 2 (u * v) = coeff 1 u * coeff 1 v := by
  conv_lhs =>
    rw [← X_mul_shift_of_constantCoeff_zero hu, ← X_mul_shift_of_constantCoeff_zero hv,
      show PowerSeries.X * shift u * (PowerSeries.X * shift v) =
        PowerSeries.X ^ 2 * (shift u * shift v) by ring]
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [Nat.le_refl, tsub_self, ↓reduceIte, coeff_zero_eq_constantCoeff_apply, map_mul]
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_shift,
    ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_shift]

/-- Any formal square root `h` of `D.f 0 * D.f 1` with `h(0) = 0` has `[X¹] h ∈ Rˣ`. -/
theorem isUnit_coeff_one_of_sq_eq (D : DoubleRiordanArray R) {h : R⟦X⟧}
    (hh₀ : constantCoeff h = 0) (hh₂ : h ^ 2 = D.f 0 * D.f 1) : IsUnit (coeff 1 h) := by
  have h2 := congrArg (coeff 2) hh₂
  rw [sq, coeff_two_mul_of_constantCoeff_zero hh₀ hh₀,
    coeff_two_mul_of_constantCoeff_zero (D.constantCoeff_f 0) (D.constantCoeff_f 1)] at h2
  exact isUnit_of_mul_isUnit_left (h2 ▸ (D.isUnit_coeff_one_f 0).mul (D.isUnit_coeff_one_f 1))

/-- Acting on an even sequence by a double Riordan array yields an even sequence. -/
theorem isEven_ltMulVec_of_isEven (D : DoubleRiordanArray R) {a : ℕ → R}
    (ha : (ogf a).IsEven) : (ogf (D.toMatrix.ltMulVec a)).IsEven := by
  have hcoeff : a = fun m ↦ coeff m (ogf a) := (funext (coeff_ogf a)).symm
  have hmk := D.mk_ltMulVec_toMatrix_of_isModSupported (by decide : 0 < 2)
    ((PowerSeries.isModSupported_two_zero_iff_isEven _).mpr ha)
  rw [ogf_def, hcoeff, hmk, D.prefixProdF_zero, mul_one]
  exact (PowerSeries.isModSupported_two_zero_iff_isEven _).mp
    ((PowerSeries.isModSupported_zero_mod_iff 2 _).mpr (D.isSupportedOnDvd_g.mul
      (PowerSeries.isSupportedOnDvd_subst_of_isSupportedOnDvd _ D.hasSubst_prodF
        D.isSupportedOnDvd_prodF)))

/-- Acting on an odd sequence by a double Riordan array yields an odd sequence. -/
theorem isOdd_ltMulVec_of_isOdd (D : DoubleRiordanArray R) {a : ℕ → R}
    (ha : (ogf a).IsOdd) : (ogf (D.toMatrix.ltMulVec a)).IsOdd := by
  have hcoeff : a = fun m ↦ coeff m (ogf a) := (funext (coeff_ogf a)).symm
  have hmk := D.mk_ltMulVec_toMatrix_of_isModSupported (by decide : 1 < 2)
    ((PowerSeries.isModSupported_two_one_iff_isOdd _).mpr ha)
  have h1 : D.prefixProdF 1 = D.f 0 := by simpa using D.prefixProdF_succ (by decide : 0 < 2)
  rw [ogf_def, hcoeff, hmk, h1]
  refine (PowerSeries.isModSupported_two_one_iff_isOdd _).mp ?_
  have hg : PowerSeries.IsModSupported 2 0 D.g :=
    (PowerSeries.isModSupported_zero_mod_iff 2 _).mpr D.isSupportedOnDvd_g
  have hf0 : PowerSeries.IsModSupported 2 1 (D.f 0) :=
    (PowerSeries.isModSupported_two_one_iff_isOdd _).mpr (D.isOdd_f 0)
  have hsub : PowerSeries.IsModSupported 2 0 ((PowerSeries.slice 2 1 (ogf a)).subst D.prodF) :=
    (PowerSeries.isModSupported_zero_mod_iff 2 _).mpr
      (PowerSeries.isSupportedOnDvd_subst_of_isSupportedOnDvd _ D.hasSubst_prodF
        D.isSupportedOnDvd_prodF)
  exact (hg.mul hf0).mul hsub

/-- Even FTDRA (Case 1): for even `ogf a` and `h ^ 2 = D.f 0 * D.f 1` with `h(0) = 0`,
`D * a = b ↔ B(z) = g(z) A(h(z))` (in which case `ogf b` is also even). -/
theorem ftdra_even_iff (D : DoubleRiordanArray R) (a b : ℕ → R) (ha : (ogf a).IsEven)
    {h : R⟦X⟧} (hh₀ : constantCoeff h = 0) (hh₂ : h ^ 2 = D.f 0 * D.f 1) :
    D.toMatrix.ltMulVec a = b ↔ ogf b = D.g * (ogf a).subst h := by
  have hogf : ogf (D.toMatrix.ltMulVec a) = D.g * (ogf a).subst h := by
    have hcoeff : a = fun m ↦ coeff m (ogf a) := (funext (coeff_ogf a)).symm
    conv_lhs => rw [ogf_def, hcoeff, D.mk_ltMulVec_toMatrix_even hh₀ hh₂ ha]
  rw [← hogf]; exact ⟨fun heq ↦ by rw [heq], fun heq ↦ ogf_injective heq.symm⟩

/-- Odd FTDRA (Case 2, cleared-denominator form): for odd `ogf a` and `h ^ 2 = D.f 0 * D.f 1`
with `h(0) = 0`, `D * a = b ↔ h * B(z) = g(z) f₁(z) A(h(z))`. -/
theorem ftdra_odd_cleared_iff (D : DoubleRiordanArray R) (a b : ℕ → R) (ha : (ogf a).IsOdd)
    {h : R⟦X⟧} (hh₀ : constantCoeff h = 0) (hh₂ : h ^ 2 = D.f 0 * D.f 1) :
    D.toMatrix.ltMulVec a = b ↔ h * ogf b = D.g * D.f 0 * (ogf a).subst h := by
  have hcoeff : a = fun m ↦ coeff m (ogf a) := (funext (coeff_ogf a)).symm
  have hmul : h * ogf (D.toMatrix.ltMulVec a) = D.g * D.f 0 * (ogf a).subst h := by
    conv_lhs => rw [ogf_def, hcoeff, D.h_mul_mk_ltMulVec_toMatrix_odd hh₀ hh₂ ha]
  refine ⟨fun heq ↦ by rw [← heq, hmul], fun heq ↦ ?_⟩
  have hX : PowerSeries.X * (shift h * ogf (D.toMatrix.ltMulVec a)) =
      PowerSeries.X * (shift h * ogf b) := by
    rw [← mul_assoc, X_mul_shift_of_constantCoeff_zero hh₀, hmul, ← heq, ← mul_assoc,
      X_mul_shift_of_constantCoeff_zero hh₀]
  have hsh := congrArg shift hX
  rw [shift_X_mul, shift_X_mul] at hsh
  exact ogf_injective
    (((isUnit_shift_iff h).mpr (isUnit_coeff_one_of_sq_eq D hh₀ hh₂)).mul_left_cancel hsh)

/-- The formal ratio `D.sqrtRatio h hh₁` squares to `f₁ / f₂` in cleared-denominator form:
`(D.sqrtRatio h hh₁) ^ 2 * D.f 1 = D.f 0`. -/
theorem doubleRiordan_sqrtRatio_sq_mul (D : DoubleRiordanArray R) {h : R⟦X⟧}
    (hh₀ : constantCoeff h = 0) (hh₁ : IsUnit (coeff 1 h)) (hh₂ : h ^ 2 = D.f 0 * D.f 1) :
    D.sqrtRatio h hh₁ ^ 2 * D.f 1 = D.f 0 := D.sqrtRatio_sq_mul hh₀ hh₁ hh₂

/-- Odd FTDRA (Case 2, unit-ratio form): when `h(0) = 0`, `[z¹] h ∈ Rˣ`,
`h ^ 2 = D.f 0 * D.f 1`, and `ogf a` is odd,
`D * a = b ↔ B(z) = g(z) (f₁(z) / h(z)) A(h(z))` (in which case `ogf b` is also odd). -/
theorem ftdra_odd_iff (D : DoubleRiordanArray R) (a b : ℕ → R) (ha : (ogf a).IsOdd)
    {h : R⟦X⟧} (hh₀ : constantCoeff h = 0) (hh₁ : IsUnit (coeff 1 h))
    (hh₂ : h ^ 2 = D.f 0 * D.f 1) :
    D.toMatrix.ltMulVec a = b ↔ ogf b = D.g * D.sqrtRatio h hh₁ * (ogf a).subst h := by
  have hogf : ogf (D.toMatrix.ltMulVec a) = D.g * D.sqrtRatio h hh₁ * (ogf a).subst h := by
    have hcoeff : a = fun m ↦ coeff m (ogf a) := (funext (coeff_ogf a)).symm
    conv_lhs =>
      rw [ogf_def, hcoeff, D.mk_ltMulVec_toMatrix_odd_of_isUnit_coeff_one hh₀ hh₁ hh₂ ha]
  rw [← hogf]; exact ⟨fun heq ↦ by rw [heq], fun heq ↦ ogf_injective heq.symm⟩

/-- Over any commutative ring with `[Invertible (2 : R)]`, any square root `c` of
`[z¹](D.f 0) * [z¹](D.f 1)` lifts to an odd formal square root `h` of `D.f 0 * D.f 1` with
`h(0) = 0` and `[z¹] h = c`. -/
theorem doubleRiordan_exists_sqrt_prodF [Invertible (2 : R)] (D : DoubleRiordanArray R)
    {c : R} (hc : c ^ 2 = coeff 1 (D.f 0) * coeff 1 (D.f 1)) :
    ∃ h : R⟦X⟧, constantCoeff h = 0 ∧ coeff 1 h = c ∧ h.IsOdd ∧ h ^ 2 = D.f 0 * D.f 1 := by
  have hc_unit : IsUnit c := isUnit_of_mul_isUnit_left
    (by rw [← sq, hc]; exact (D.isUnit_coeff_one_f 0).mul (D.isUnit_coeff_one_f 1))
  let uc := hc_unit.unit
  let U : R⟦X⟧ := PowerSeries.contract 2 (shift (D.f 0) * shift (D.f 1))
  let V : R⟦X⟧ := PowerSeries.C ((↑uc⁻¹ : R) ^ 2) * U
  have hV0 : constantCoeff V = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_contract, map_mul,
      ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_shift,
      ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_shift, ← hc,
      ← hc_unit.unit_spec, ← mul_pow, Units.inv_mul, one_pow]
  let h : R⟦X⟧ := PowerSeries.X * (PowerSeries.C c * (PowerSeries.posSqrt V).expand 2 (by decide))
  have hh₀ : constantCoeff h = 0 := by simp [h]
  have hh_odd : h.IsOdd :=
    (PowerSeries.isOdd_iff_constantCoeff_zero_and_isSupportedOnDvd_two_shift h).mpr ⟨hh₀, by
      rw [show shift h = c • (PowerSeries.posSqrt V).expand 2 (by decide) from by
        rw [shift_X_mul, Algebra.smul_def]; rfl]
      exact (PowerSeries.isSupportedOnDvd_expand _ _).smul c⟩
  have hU_exp : U.expand 2 (by decide) = shift (D.f 0) * shift (D.f 1) :=
    PowerSeries.expand_contract_of_isSupportedOnDvd (by decide)
      ((D.isSupportedOnDvd_shift_f 0).mul (D.isSupportedOnDvd_shift_f 1))
  have hc_cancel : PowerSeries.C (c ^ 2) * PowerSeries.C ((↑uc⁻¹ : R) ^ 2) = (1 : R⟦X⟧) := by
    rw [← map_mul, ← hc_unit.unit_spec, ← mul_pow, Units.mul_inv, one_pow, map_one]
  refine ⟨h, hh₀, by simp [h, coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_expand], hh_odd, ?_⟩
  calc h ^ 2
      = PowerSeries.X ^ 2 *
          (PowerSeries.C (c ^ 2) * ((PowerSeries.posSqrt V) ^ 2).expand 2 (by decide)) := by
        dsimp [h]; rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
    _ = PowerSeries.X ^ 2 *
          ((PowerSeries.C (c ^ 2) * PowerSeries.C ((↑uc⁻¹ : R) ^ 2)) *
            U.expand 2 (by decide)) := by
        dsimp [V]; rw [PowerSeries.posSqrt_sq hV0, map_mul, PowerSeries.expand_C]; ring
    _ = (PowerSeries.X * shift (D.f 0)) * (PowerSeries.X * shift (D.f 1)) := by
        rw [hc_cancel, one_mul, hU_exp]; ring
    _ = D.f 0 * D.f 1 := by
        rw [X_mul_shift_of_constantCoeff_zero (D.constantCoeff_f 0),
          X_mul_shift_of_constantCoeff_zero (D.constantCoeff_f 1)]

/-- Field specialization of `doubleRiordan_exists_sqrt_prodF` when `(2 : F) ≠ 0`. -/
theorem doubleRiordan_exists_sqrt_prodF_field {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (D : DoubleRiordanArray F) {c : F} (hc : c ^ 2 = coeff 1 (D.f 0) * coeff 1 (D.f 1)) :
    ∃ h : F⟦X⟧, constantCoeff h = 0 ∧ coeff 1 h = c ∧ h.IsOdd ∧ h ^ 2 = D.f 0 * D.f 1 := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  exact doubleRiordan_exists_sqrt_prodF D hc

end FTDRA

/-! ### 5. Product, Inverse, and Identity of Double Riordan Arrays -/

section DoubleRiordanGroup

variable {R : Type*} [CommRing R]

/-- Product rule for double Riordan arrays with formal square root `h` (`h(0) = 0`,
`[z¹] h ∈ Rˣ`, `h ^ 2 = f₁ f₂`) in cleared-denominator and shift-unit quotient forms. -/
theorem doubleRiordan_mul_root_eq (D₁ D₂ : DoubleRiordanArray R) {h : R⟦X⟧}
    (hh₀ : constantCoeff h = 0) (hh₁ : IsUnit (coeff 1 h)) (hh₂ : h ^ 2 = D₁.f 0 * D₁.f 1) :
    (D₁ * D₂).g = D₁.g * D₂.g.subst h ∧
      h * (D₁ * D₂).f 0 = D₁.f 0 * (D₂.f 0).subst h ∧
      h * (D₁ * D₂).f 1 = D₁.f 1 * (D₂.f 1).subst h ∧
      (D₁ * D₂).f 0 = D₁.sqrtRatio h hh₁ * (D₂.f 0).subst h ∧
      (D₁ * D₂).f 1 =
        shift (D₁.f 1) * ↑((isUnit_shift_iff h).mpr hh₁).unit⁻¹ * (D₂.f 1).subst h := by
  have hprod : h ^ 2 = D₁.prodF := by rwa [D₁.prodF_double_eq]
  have hf_quot : ∀ i : Fin 2, (D₁ * D₂).f i =
      shift (D₁.f i) * ↑((isUnit_shift_iff h).mpr hh₁).unit⁻¹ * (D₂.f i).subst h := fun i ↦ by
    have hX := congrArg (PowerSeries.X * ·) (D₁.mul_f_of_pow_eq_of_isUnit D₂ i hh₀ hh₁ hprod)
    rw [X_mul_shift_of_constantCoeff_zero ((D₁ * D₂).constantCoeff_f i)] at hX
    calc (D₁ * D₂).f i
        = shift (D₁.f i) * ↑((isUnit_shift_iff h).mpr hh₁).unit⁻¹ *
            (PowerSeries.X * shift ((D₂.f i).subst h)) := by rw [hX]; ring
      _ = shift (D₁.f i) * ↑((isUnit_shift_iff h).mpr hh₁).unit⁻¹ * (D₂.f i).subst h := by
          rw [X_mul_shift_of_constantCoeff_zero
            (PowerSeries.constantCoeff_subst_eq_zero hh₀ _ (D₂.constantCoeff_f i))]
  refine ⟨D₁.mul_g_of_pow_eq D₂ hh₀ hprod, D₁.h_mul_mul_f_of_pow_eq D₂ 0 hh₀ hprod,
    D₁.h_mul_mul_f_of_pow_eq D₂ 1 hh₀ hprod, ?_, hf_quot 1⟩
  simpa [DoubleRiordanArray.sqrtRatio_def] using hf_quot 0

/-- Inverse formula for a double Riordan array `D` with formal square root `h` (`h(0) = 0`,
`[z¹] h ∈ Rˣ`, `h ^ 2 = f₁ f₂`) and compositional inverse `hbar := h.substInvOfIsUnit hh₁`. -/
theorem doubleRiordan_inv_root_eq (D : DoubleRiordanArray R) {h : R⟦X⟧}
    (hh₀ : constantCoeff h = 0) (hh₁ : IsUnit (coeff 1 h)) (hh₂ : h ^ 2 = D.f 0 * D.f 1) :
    let hbar := h.substInvOfIsUnit hh₁
    (D⁻¹).g * D.g.subst hbar = 1 ∧ (D⁻¹).f 0 * (D.f 0).subst hbar = PowerSeries.X * hbar ∧
      (D⁻¹).f 1 * (D.f 1).subst hbar = PowerSeries.X * hbar := by
  have hprod : h ^ 2 = D.prodF := by rwa [D.prodF_double_eq]
  exact ⟨(D.inv_g_of_pow_eq hh₀ hh₁ hprod).2,
    D.inv_f_mul_subst_of_pow_eq 0 hh₀ hh₁ hprod, D.inv_f_mul_subst_of_pow_eq 1 hh₀ hh₁ hprod⟩

/-- Identity element `(1, z, z)` of the double Riordan group. -/
theorem doubleRiordan_one_eq :
    (1 : DoubleRiordanArray R).g = 1 ∧ (1 : DoubleRiordanArray R).f 0 = PowerSeries.X ∧
      (1 : DoubleRiordanArray R).f 1 = PowerSeries.X :=
  ⟨MultipleRiordanArray.one_g, MultipleRiordanArray.one_f 0, MultipleRiordanArray.one_f 1⟩

/-- Matrix representation of the identity double Riordan array. -/
theorem doubleRiordan_toMatrix_one : (1 : DoubleRiordanArray R).toMatrix = 1 :=
  MultipleRiordanArray.toMatrix_one

/-- Matrix compatibility of double Riordan group multiplication. -/
theorem doubleRiordan_toMatrix_mul (D₁ D₂ : DoubleRiordanArray R) :
    (D₁ * D₂).toMatrix = D₁.toMatrix.ltMul D₂.toMatrix :=
  MultipleRiordanArray.toMatrix_mul D₁ D₂

end DoubleRiordanGroup

/-! ### 6. Checkerboard Embedding `ψ : R_C → DR` -/

section CheckerboardEmbedding

variable (R : Type*) [CommRing R]

/-- The group monomorphism `ψ : R_C → DR` sending `(g, f)` to `(g, f, f)`. -/
noncomputable def checkerboardPsi :
    ↥(RiordanArray.checkerboardSubgroup R) →* DoubleRiordanArray R :=
  MultipleRiordanArray.checkerboardEmb R

/-- Unfolding formula for `checkerboardPsi`. -/
theorem checkerboardPsi_def :
    checkerboardPsi R = MultipleRiordanArray.checkerboardEmb R := by rfl

/-- Evaluation formula for `checkerboardPsi`. -/
theorem checkerboardPsi_apply (C : ↥(RiordanArray.checkerboardSubgroup R)) :
    checkerboardPsi R C = MultipleRiordanArray.checkerboardEmb R C := by rfl

/-- Leading column series of `checkerboardPsi R C`. -/
@[simp] theorem checkerboardPsi_g (C : ↥(RiordanArray.checkerboardSubgroup R)) :
    (checkerboardPsi R C).g = C.1.g := MultipleRiordanArray.checkerboardEmb_g R C

/-- First multiplier series of `checkerboardPsi R C`. -/
@[simp] theorem checkerboardPsi_f_zero (C : ↥(RiordanArray.checkerboardSubgroup R)) :
    (checkerboardPsi R C).f 0 = C.1.f := MultipleRiordanArray.checkerboardEmb_f_zero R C

/-- Second multiplier series of `checkerboardPsi R C`. -/
@[simp] theorem checkerboardPsi_f_one (C : ↥(RiordanArray.checkerboardSubgroup R)) :
    (checkerboardPsi R C).f 1 = C.1.f := MultipleRiordanArray.checkerboardEmb_f_one R C

/-- `checkerboardPsi R` is an injective group homomorphism. -/
theorem checkerboardPsi_injective : Function.Injective (checkerboardPsi R) :=
  MultipleRiordanArray.checkerboardEmb_injective R

/-- Group isomorphism between `R_C` and the image of `checkerboardPsi R` in `DR`. -/
noncomputable def checkerboardEquivRange :
    ↥(RiordanArray.checkerboardSubgroup R) ≃* (checkerboardPsi R).range :=
  MulEquiv.ofBijective (checkerboardPsi R).rangeRestrict
    ⟨fun _ _ h ↦ checkerboardPsi_injective R (congrArg Subtype.val h),
      fun ⟨_, C, hC⟩ ↦ ⟨C, Subtype.ext hC⟩⟩

/-- Application formula for `checkerboardEquivRange`. -/
theorem checkerboardEquivRange_apply (C : ↥(RiordanArray.checkerboardSubgroup R)) :
    checkerboardEquivRange R C = ⟨checkerboardPsi R C, C, rfl⟩ := by rfl

/-- Underlying element of `checkerboardEquivRange R C` in `DoubleRiordanArray R`. -/
@[simp] theorem checkerboardEquivRange_apply_coe
    (C : ↥(RiordanArray.checkerboardSubgroup R)) :
    ((checkerboardEquivRange R C : ↥(checkerboardPsi R).range) : DoubleRiordanArray R) =
      checkerboardPsi R C := by rfl

/-- Applying `checkerboardPsi R` to the inverse of `checkerboardEquivRange R` recovers `D.1`. -/
@[simp] theorem checkerboardPsi_symm_apply (D : ↥(checkerboardPsi R).range) :
    checkerboardPsi R ((checkerboardEquivRange R).symm D) = D.1 :=
  congrArg Subtype.val ((checkerboardEquivRange R).apply_symm_apply D)

end CheckerboardEmbedding

section CheckerboardProps

variable {R : Type*} [CommRing R]

/-- The image of `checkerboardPsi R` consists of double Riordan arrays with `D.f 0 = D.f 1`. -/
theorem mem_range_checkerboardPsi_iff (D : DoubleRiordanArray R) :
    D ∈ (checkerboardPsi R).range ↔ D.f 0 = D.f 1 := by
  refine ⟨by rintro ⟨C, rfl⟩; simp, fun hf ↦ ?_⟩
  rcases doubleRiordan_eq_aerated_checkerboard_of_f_eq D hf with ⟨C, hC, _⟩
  exact ⟨C, hC⟩

/-- `checkerboardPsi R` preserves the underlying infinite matrix representation. -/
theorem checkerboardPsi_toMatrix (C : ↥(RiordanArray.checkerboardSubgroup R)) :
    (checkerboardPsi R C).toMatrix = C.1.toMatrix := by
  have hf : (checkerboardPsi R C).f 0 = (checkerboardPsi R C).f 1 := by simp
  rcases doubleRiordan_eq_aerated_checkerboard_of_f_eq (checkerboardPsi R C) hf with
    ⟨C', hC', hmat, _⟩
  rw [hmat, checkerboardPsi_injective R hC']

end CheckerboardProps

/-! ### 7. Non-Vacuity Witnesses over `ℤ` and `ℚ` -/

section Witnesses

/-- Non-vacuity witness over `ℤ` for `IsRiordanMatrix` and FTRA on Pascal's triangle. -/
theorem riordan_pascal_witness_int :
    let P := RiordanArray.pascal ℤ
    IsRiordanMatrix P.toMatrix ∧ P.toMatrix.IsLowerTriangular ∧
      P.toMatrix.ltMulVec (fun _ ↦ (1 : ℤ)) = fun n ↦ (2 : ℤ) ^ n := by
  intro P
  refine ⟨toMatrix_isRiordanMatrix P, riordan_isLowerTriangular P, ?_⟩
  rw [ftra_iff P (fun _ ↦ (1 : ℤ)) (fun n ↦ (2 : ℤ) ^ n)]
  have h1sub : (1 - 2 * PowerSeries.X : ℤ⟦X⟧) * ogf (fun n ↦ (2 : ℤ) ^ n) = 1 := by
    ext n; cases n with
    | zero =>
        rw [coeff_zero_eq_constantCoeff_apply, map_mul,
          show constantCoeff (1 - 2 * PowerSeries.X : ℤ⟦X⟧) = 1 by simp, one_mul,
          ← coeff_zero_eq_constantCoeff_apply]; simp
    | succ n => simp [sub_mul, mul_assoc, coeff_succ_X_mul]; ring
  have h2 : (1 - 2 * PowerSeries.X : ℤ⟦X⟧) * P.g = 1 - P.f := by
    rw [RiordanArray.pascal_g, RiordanArray.pascal_f]
    calc (1 - 2 * PowerSeries.X) * invOneSubX ℤ
        = (1 - PowerSeries.X) * invOneSubX ℤ - PowerSeries.X * invOneSubX ℤ := by ring
      _ = 1 - PowerSeries.X * invOneSubX ℤ := by rw [one_sub_X_mul_invOneSubX]
  have hsubst : (1 - 2 * PowerSeries.X : ℤ⟦X⟧) * (P.g * (invOneSubX ℤ).subst P.f) = 1 := by
    have h := congrArg (PowerSeries.subst P.f) (one_sub_X_mul_invOneSubX ℤ)
    rw [PowerSeries.subst_mul P.hasSubst_f, PowerSeries.subst_sub P.hasSubst_f,
      PowerSeries.subst_one, PowerSeries.subst_X P.hasSubst_f] at h
    rw [← mul_assoc, h2, h]
  rw [show ogf (fun _ ↦ (1 : ℤ)) = invOneSubX ℤ by rw [ogf_def, invOneSubX_def]]
  calc ogf (fun n ↦ (2 : ℤ) ^ n)
      = ogf (fun n ↦ (2 : ℤ) ^ n) *
          ((1 - 2 * PowerSeries.X : ℤ⟦X⟧) * (P.g * (invOneSubX ℤ).subst P.f)) := by
        rw [hsubst, mul_one]
    _ = ((1 - 2 * PowerSeries.X : ℤ⟦X⟧) * ogf (fun n ↦ (2 : ℤ) ^ n)) *
          (P.g * (invOneSubX ℤ).subst P.f) := by ring
    _ = P.g * (invOneSubX ℤ).subst P.f := by rw [h1sub, one_mul]

/-- Non-vacuity witness over `ℤ` for non-checkerboard double Riordan arrays, even/odd FTDRA,
product rule, and inverse rule. -/
theorem doubleRiordan_ftdra_witness_int :
    ∃ D : DoubleRiordanArray ℤ,
      D.f 0 ≠ D.f 1 ∧ D ∉ (checkerboardPsi ℤ).range ∧
        D.toMatrix.ltMulVec (fun n ↦ if Even n then (1 : ℤ) else 0) =
          (fun n ↦ coeff n (D.g * (ogf (fun n ↦ if Even n then (1 : ℤ) else 0)).subst
            (PowerSeries.X + PowerSeries.X ^ 3))) ∧
        D.toMatrix.ltMulVec (fun n ↦ if n = 1 then (1 : ℤ) else 0) =
          (fun n ↦ coeff n (D.g * D.sqrtRatio (PowerSeries.X + PowerSeries.X ^ 3)
            (by simp [coeff_X_pow]) *
              (ogf (fun n ↦ if n = 1 then (1 : ℤ) else 0)).subst
                (PowerSeries.X + PowerSeries.X ^ 3))) ∧
        (D * D).g = D.g * D.g.subst (PowerSeries.X + PowerSeries.X ^ 3) ∧
        (D⁻¹).g * D.g.subst ((PowerSeries.X + PowerSeries.X ^ 3 : ℤ⟦X⟧).substInvOfIsUnit
          (by simp [coeff_X_pow])) = 1 := by
  let g : ℤ⟦X⟧ := 1 + PowerSeries.X ^ 2
  let f₀ : ℤ⟦X⟧ := PowerSeries.X
  let f₁ : ℤ⟦X⟧ := PowerSeries.X + 2 * PowerSeries.X ^ 3 + PowerSeries.X ^ 5
  have hf₁o : f₁.IsOdd :=
    (isOdd_X.add (by
      rw [show (2 : ℤ⟦X⟧) * PowerSeries.X ^ 3 = (2 : ℕ) • PowerSeries.X ^ 3 from
        (nsmul_eq_mul 2 _).symm]
      exact (IsOdd.X_pow_of_odd (by decide : Odd 3)).smul 2)).add
      (IsOdd.X_pow_of_odd (by decide : Odd 5))
  let D := DoubleRiordanArray.mk₂ g f₀ f₁ (by simp [g]) (isEven_one.add (isEven_X_pow 1))
    isOdd_X (by simp [f₀]) hf₁o (by simp [f₁, coeff_X_pow])
  have hne : D.f 0 ≠ D.f 1 := fun h ↦ by
    have h3 := congrArg (coeff 3) h; simp [D, f₀, f₁, coeff_X, coeff_X_pow] at h3
  have hh₀ : constantCoeff (PowerSeries.X + PowerSeries.X ^ 3 : ℤ⟦X⟧) = 0 := by simp
  have hh₁ : IsUnit (coeff 1 (PowerSeries.X + PowerSeries.X ^ 3 : ℤ⟦X⟧)) := by
    simp [coeff_X_pow]
  have hh₂ : (PowerSeries.X + PowerSeries.X ^ 3 : ℤ⟦X⟧) ^ 2 = D.f 0 * D.f 1 := by
    simp [D, f₀, f₁]; ring
  let aE : ℕ → ℤ := fun n ↦ if Even n then 1 else 0
  let aO : ℕ → ℤ := fun n ↦ if n = 1 then 1 else 0
  have haE : (ogf aE).IsEven := isEven_iff.mpr fun n hn ↦ by
    simp [aE, Nat.not_even_iff_odd.mpr hn]
  have haO : (ogf aO).IsOdd :=
    (show ogf aO = PowerSeries.X by ext m; simp [aO, coeff_X]) ▸ isOdd_X
  have hE := (ftdra_even_iff D aE _ haE hh₀ hh₂).mp rfl
  have hO := (ftdra_odd_iff D aO _ haO hh₀ hh₁ hh₂).mp rfl
  refine ⟨D, hne, fun hm ↦ hne ((mem_range_checkerboardPsi_iff D).mp hm),
    funext fun n ↦ by simpa [aE] using congrArg (coeff n) hE,
    funext fun n ↦ by simpa [aO] using congrArg (coeff n) hO,
    (doubleRiordan_mul_root_eq D D hh₀ hh₁ hh₂).1,
    (doubleRiordan_inv_root_eq D hh₀ hh₁ hh₂).1⟩

/-- Non-vacuity witness over `ℤ` for `checkerboardPsi` and `checkerboardEquivRange`. -/
theorem doubleRiordan_checkerboard_witness_int :
    ∃ C : ↥(RiordanArray.checkerboardSubgroup ℤ),
      C.1 ≠ 1 ∧ checkerboardPsi ℤ C ≠ 1 ∧ (checkerboardPsi ℤ C).toMatrix = C.1.toMatrix ∧
        (checkerboardEquivRange ℤ C : ↥(checkerboardPsi ℤ).range).1 = checkerboardPsi ℤ C := by
  let g : ℤ⟦X⟧ := 1 + PowerSeries.X ^ 2
  let f : ℤ⟦X⟧ := PowerSeries.X + PowerSeries.X ^ 3
  let C₀ := RiordanArray.checkerboardOf g f (by simp [g]) (by simp [f, coeff_X_pow])
    (isEven_one.add (isEven_X_pow 1)) (isOdd_X.add (IsOdd.X_pow_of_odd (by decide : Odd 3)))
  let C : ↥(RiordanArray.checkerboardSubgroup ℤ) :=
    ⟨C₀, RiordanArray.checkerboardOf_mem _ _ _ _ _ _⟩
  refine ⟨C, fun h ↦ ?_, fun h ↦ ?_, checkerboardPsi_toMatrix C, by simp⟩
  · have h2 := congrArg (fun E : RiordanArray ℤ ↦ coeff 2 E.g) h
    simp [C, C₀, g, coeff_X_pow] at h2
  · have h2 := congrArg (fun E : DoubleRiordanArray ℤ ↦ coeff 2 E.g) h
    simp [C, C₀, g, coeff_X_pow] at h2

/-- Non-vacuity witness over `ℚ` for `doubleRiordan_exists_sqrt_prodF_field` on a
non-checkerboard double Riordan array with `[X¹] f₀ * [X¹] f₁ = 4 = 2 ^ 2`. -/
theorem doubleRiordan_exists_root_witness_rat :
    ∃ D : DoubleRiordanArray ℚ, D.f 0 ≠ D.f 1 ∧ ∃ h : ℚ⟦X⟧,
      constantCoeff h = 0 ∧ coeff 1 h = 2 ∧ h.IsOdd ∧ h ^ 2 = D.f 0 * D.f 1 := by
  let g : ℚ⟦X⟧ := 1 + 2 * PowerSeries.X ^ 2
  let f₀ : ℚ⟦X⟧ := 2 * PowerSeries.X
  let f₁ : ℚ⟦X⟧ := 2 * PowerSeries.X + PowerSeries.X ^ 3
  have hg_e : g.IsEven := isEven_one.add (by
    rw [show (2 : ℚ⟦X⟧) * PowerSeries.X ^ 2 = (2 : ℕ) • PowerSeries.X ^ 2 from
      (nsmul_eq_mul 2 _).symm]
    exact (isEven_X_pow 1).smul 2)
  have hf₀_o : f₀.IsOdd := by
    rw [show f₀ = (2 : ℕ) • PowerSeries.X from (nsmul_eq_mul 2 _).symm]; exact isOdd_X.smul 2
  let D := DoubleRiordanArray.mk₂ g f₀ f₁ (by simp [g]) hg_e hf₀_o (by simp [f₀])
    (hf₀_o.add (IsOdd.X_pow_of_odd (by decide : Odd 3))) (by simp [f₁, coeff_X_pow])
  refine ⟨D, fun h ↦ ?_, doubleRiordan_exists_sqrt_prodF_field (by norm_num) D (c := 2) (by
    simp [D, f₀, f₁, coeff_X_pow]; norm_num)⟩
  have h3 := congrArg (coeff 3) h; simp [D, f₀, f₁, coeff_X, coeff_X_pow] at h3

end Witnesses

end Papers.arxiv_2410_10709
