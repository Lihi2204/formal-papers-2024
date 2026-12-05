module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Rane, "Joint spectrum of matrix and
   operator tuples on spaces over bi complex numbers", arXiv:2409.09038 (v1),
   https://arxiv.org/abs/2409.09038v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Conjugation
public import PaperLib.Algebra.Multicomplex.Defs
public import PaperLib.Algebra.Multicomplex.Idempotent
public import PaperLib.Algebra.Multicomplex.Perplex
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Bicomplex Algebra, Conjugations, Hyperbolic Cone, and Bicomplex Inner Products

Formalization of the algebraic and inner-product foundations from Akshay Rane, *Joint spectrum of
matrix and operator tuples on spaces over bi complex numbers* (`arXiv:2409.09038v1`, Section 1):
bicomplex numbers `BC`, imaginary and hyperbolic units, the three bicomplex conjugations, canonical
idempotent decomposition, the hyperbolic subalgebra and order, Euclidean and hyperbolic norms,
`BicomplexInnerProductModule`, and the canonical Hilbert space structure on `BC` and finite
`Fin d → BC` / `WithLp 2 (Fin d → BC)` modules.

## Main declarations

- `BC`, `iUnit`, `jUnit`, `kUnit`, `bcMk`, `bcRe`, `bcIm`: bicomplex scalars `Multicomplex ℝ 2`,
  imaginary units `i`, `j`, hyperbolic unit `k = i j`, and complex coordinates.
- `barConj`, `daggerConj`, `starConj`: the three bicomplex conjugations.
- `e₁`, `e₂`, `idem₁`, `idem₂`, `bc_idem_decomp`: canonical idempotents `(1 ± k) / 2` and
  idempotent splitting `Z = β₁ e₁ + β₂ e₂`.
- `hypSubalgebra`, `Hyp`, `HypNonneg`, `hypIdem₁`, `hypIdem₂`, `hypNorm`, `bcEuclidNorm`:
  hyperbolic numbers, positive cone, hyperbolic norm, and Euclidean scalar norm on `BC`.
- `BicomplexInnerProductModule`, `bcHypNorm`, `bcModNorm`, `hypNorm_bcInner_le`,
  `bcHypNorm_add_le`: bicomplex inner product modules, Cauchy–Schwarz, and triangle inequalities.
- `BicomplexHilbertSpace`, `idemProj₁`, `idemProj₂`, `idemSubspace₁`, `idemSubspace₂`,
  `idemInner₁`, `idemInner₂`, `idemNorm₁`, `idemNorm₂`, `idemEquivProdL2`,
  `norm_eq_one_div_sqrt_two_mul_sqrt`: bicomplex Hilbert modules, orthogonal idempotent splitting,
  and normalized Hilbert norm identity.

## Source correspondence

- Section 1 (`arXiv:2409.09038v1`): `BC`, `iUnit`, `jUnit`, `kUnit`, `barConj`, `daggerConj`,
  `starConj`, `e₁`, `e₂`, `hypSubalgebra`, `HypNonneg`, `hypNorm`, `bcEuclidNorm`,
  `BicomplexInnerProductModule`, `BicomplexHilbertSpace`.
- Section 3 (`arXiv:2409.09038v1`): `norm_eq_one_div_sqrt_two_mul_sqrt` and `idemEquivProdL2`.

## Formalization Notes

Typographical formula slips in the preprint are handled silently in the formal definitions: right
additivity in Section 1 reads `<x, y + z> = <x, y> + <x, z>` (`bcInner_add_right`), the hyperbolic
triangle inequality uses `≤` (`hypNorm_add_le`), and the Euclidean norm formula in Section 3 carries
the outer square root (`norm_eq_one_div_sqrt_two_mul_sqrt`).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_09038

/-! ### Bicomplex Numbers, Units, and Complex Coordinates -/

/-- The commutative ring of bicomplex numbers `Multicomplex ℝ 2`. -/
abbrev BC : Type := Multicomplex ℝ 2

section BicomplexAlgebra

/-- First principal imaginary unit `i` (`Multicomplex.unit ℝ 2 0`). -/
def iUnit : BC := Multicomplex.unit ℝ 2 0

/-- Second principal imaginary unit `j` (`Multicomplex.unit ℝ 2 1`). -/
def jUnit : BC := Multicomplex.unit ℝ 2 1

/-- Hyperbolic unit `k = i j` with `k ^ 2 = 1`. -/
def kUnit : BC := iUnit * jUnit

/-- Definitional expansion of `iUnit`. -/
theorem iUnit_def : iUnit = Multicomplex.unit ℝ 2 0 := rfl

/-- Definitional expansion of `jUnit`. -/
theorem jUnit_def : jUnit = Multicomplex.unit ℝ 2 1 := rfl

/-- Definitional expansion of `kUnit`. -/
theorem kUnit_def : kUnit = iUnit * jUnit := rfl

@[simp, grind =] theorem iUnit_sq : iUnit ^ 2 = -1 := Multicomplex.unit_sq 2 0
@[simp, grind =] theorem iUnit_mul_self : iUnit * iUnit = -1 := Multicomplex.unit_mul_unit 2 0
@[simp, grind =] theorem jUnit_sq : jUnit ^ 2 = -1 := Multicomplex.unit_sq 2 1
@[simp, grind =] theorem jUnit_mul_self : jUnit * jUnit = -1 := Multicomplex.unit_mul_unit 2 1

/-- Product identity `i j = k`. -/
theorem iUnit_mul_jUnit : iUnit * jUnit = kUnit := rfl

/-- Commuted product identity `j i = k`. -/
theorem jUnit_mul_iUnit : jUnit * iUnit = kUnit := mul_comm jUnit iUnit

@[simp, grind =] theorem kUnit_sq : kUnit ^ 2 = 1 := by
  rw [kUnit_def, mul_pow, iUnit_sq, jUnit_sq]; norm_num
@[simp, grind =] theorem kUnit_mul_self : kUnit * kUnit = 1 := by rw [← sq, kUnit_sq]
@[simp, grind =] theorem iUnit_mul_kUnit : iUnit * kUnit = -jUnit := by
  rw [kUnit_def, ← mul_assoc, iUnit_mul_self, neg_one_mul]
@[simp, grind =] theorem jUnit_mul_kUnit : jUnit * kUnit = -iUnit := by
  rw [kUnit_def, mul_comm iUnit jUnit, ← mul_assoc, jUnit_mul_self, neg_one_mul]

/-- Embedding of `ℂ` into `BC` agrees with `Multicomplex.complexToMulticomplex 1`. -/
@[scoped simp] theorem algebraMap_complex_eq (c : ℂ) :
    algebraMap ℂ BC c = Multicomplex.complexToMulticomplex 1 c := rfl

/-- Scalar action of `ℂ` on `1 : BC` matches `Multicomplex.complexToMulticomplex 1`. -/
theorem complex_smul_one (z : ℂ) : z • (1 : BC) = Multicomplex.complexToMulticomplex 1 z := by
  rw [Algebra.smul_def, mul_one, algebraMap_complex_eq]

/-- Scalar multiplication of `1 : BC` by `Complex.I` yields `iUnit`. -/
theorem I_smul_one : Complex.I • (1 : BC) = iUnit := by
  rw [complex_smul_one, Multicomplex.complexToMulticomplex_I]; rfl

/-- Scalar multiplication by `Complex.I` on `BC` acts as left multiplication by `iUnit`. -/
@[scoped simp] theorem I_smul_eq (Z : BC) : Complex.I • Z = iUnit * Z := by
  rw [Algebra.smul_def, algebraMap_complex_eq, Multicomplex.complexToMulticomplex_I]; rfl

/-- Construct the bicomplex number `z₁ + z₂ j` from `z₁, z₂ ∈ ℂ`. -/
def bcMk (z₁ z₂ : ℂ) : BC := z₁ • (1 : BC) + z₂ • jUnit

/-- Definitional expansion of `bcMk`. -/
theorem bcMk_def (z₁ z₂ : ℂ) : bcMk z₁ z₂ = z₁ • (1 : BC) + z₂ • jUnit := rfl

private lemma stepHom_equivComplex_symm (z : ℂ) :
    Multicomplex.stepHom ℝ 1 (Multicomplex.equivComplex.symm z) = z • (1 : BC) := by
  rw [complex_smul_one, Multicomplex.complexToMulticomplex_succ]; rfl

/-- Express `bcMk z₁ z₂` in terms of `Multicomplex.mkSucc`. -/
theorem bcMk_eq_mkSucc (z₁ z₂ : ℂ) :
    bcMk z₁ z₂ =
      Multicomplex.mkSucc (Multicomplex.equivComplex.symm z₁)
        (Multicomplex.equivComplex.symm z₂) := by
  have hj : Multicomplex.omegaSucc ℝ 1 = jUnit := (Multicomplex.unit_last 1).symm
  rw [bcMk_def, Multicomplex.mkSucc_eq_add, stepHom_equivComplex_symm,
    stepHom_equivComplex_symm, hj, Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm jUnit]
  simp [Algebra.smul_def]

private lemma algebraMap_complex_bcMk (c : ℂ) : algebraMap ℂ BC c = bcMk c 0 := by
  rw [← mul_one (algebraMap ℂ BC c), ← Algebra.smul_def]; simp [bcMk_def]

/-- First complex component `z₁` in `Z = z₁ + z₂ j` as a `ℂ`-linear map. -/
def bcRe : BC →ₗ[ℂ] ℂ where
  toFun Z := Multicomplex.equivComplex Z.reSucc
  map_add' Z W := by simp [Multicomplex.reSucc_add]
  map_smul' c Z := by
    have hZ : Multicomplex.mkSucc Z.reSucc Z.imSucc = Z := Multicomplex.mkSucc_reSucc_imSucc Z
    rw [Algebra.smul_def, ← hZ, algebraMap_complex_bcMk, bcMk_eq_mkSucc]; simp

/-- Second complex component `z₂` in `Z = z₁ + z₂ j` as a `ℂ`-linear map. -/
def bcIm : BC →ₗ[ℂ] ℂ where
  toFun Z := Multicomplex.equivComplex Z.imSucc
  map_add' Z W := by simp [Multicomplex.imSucc_add]
  map_smul' c Z := by
    have hZ : Multicomplex.mkSucc Z.reSucc Z.imSucc = Z := Multicomplex.mkSucc_reSucc_imSucc Z
    rw [Algebra.smul_def, ← hZ, algebraMap_complex_bcMk, bcMk_eq_mkSucc]; simp

@[simp, grind =] theorem bcRe_bcMk (z₁ z₂ : ℂ) : bcRe (bcMk z₁ z₂) = z₁ := by
  change Multicomplex.equivComplex (bcMk z₁ z₂).reSucc = z₁
  rw [bcMk_eq_mkSucc, Multicomplex.reSucc_mkSucc, AlgEquiv.apply_symm_apply]
@[simp, grind =] theorem bcIm_bcMk (z₁ z₂ : ℂ) : bcIm (bcMk z₁ z₂) = z₂ := by
  change Multicomplex.equivComplex (bcMk z₁ z₂).imSucc = z₂
  rw [bcMk_eq_mkSucc, Multicomplex.imSucc_mkSucc, AlgEquiv.apply_symm_apply]
@[simp, grind =] theorem bcMk_bcRe_bcIm (Z : BC) : bcMk (bcRe Z) (bcIm Z) = Z := by
  change bcMk (Multicomplex.equivComplex Z.reSucc) (Multicomplex.equivComplex Z.imSucc) = Z
  rw [bcMk_eq_mkSucc, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
    Multicomplex.mkSucc_reSucc_imSucc]

/-- Extensionality for bicomplex numbers via their two complex components `bcRe` and `bcIm`. -/
@[scoped ext] theorem bc_ext {Z W : BC} (h₁ : bcRe Z = bcRe W) (h₂ : bcIm Z = bcIm W) : Z = W := by
  rw [← bcMk_bcRe_bcIm Z, ← bcMk_bcRe_bcIm W, h₁, h₂]
@[simp, grind =] theorem bcRe_one : bcRe 1 = 1 := by
  change Multicomplex.equivComplex (1 : BC).reSucc = 1; simp
@[simp, grind =] theorem bcIm_one : bcIm 1 = 0 := by
  change Multicomplex.equivComplex (1 : BC).imSucc = 0; simp
@[simp, grind =] theorem bcRe_jUnit : bcRe jUnit = 0 := by
  rw [show jUnit = bcMk 0 1 by simp [bcMk_def], bcRe_bcMk]
@[simp, grind =] theorem bcIm_jUnit : bcIm jUnit = 1 := by
  rw [show jUnit = bcMk 0 1 by simp [bcMk_def], bcIm_bcMk]

end BicomplexAlgebra

/-! ### Bicomplex Conjugations -/

section BicomplexConjugations

/-- Bar-conjugation `\overline{z₁ + z₂ j} = \overline{z₁} + \overline{z₂} j`. -/
def barConj : BC ≃ₐ[ℝ] BC := Multicomplex.conj ℝ 2 0

/-- Dagger-conjugation `(z₁ + z₂ j)† = z₁ - z₂ j`. -/
def daggerConj : BC ≃ₐ[ℝ] BC := Multicomplex.conj ℝ 2 1

/-- Total/star-conjugation `(z₁ + z₂ j)^* = \overline{z₁} - \overline{z₂} j`. -/
def starConj : BC ≃ₐ[ℝ] BC := Multicomplex.totalConj ℝ 2

@[simp, grind =] theorem barConj_iUnit : barConj iUnit = -iUnit := by simp [barConj, iUnit_def]
@[simp, grind =] theorem barConj_jUnit : barConj jUnit = jUnit := by simp [barConj, jUnit_def]
@[simp, grind =] theorem barConj_kUnit : barConj kUnit = -kUnit := by
  rw [kUnit_def, map_mul, barConj_iUnit, barConj_jUnit, neg_mul]
@[simp, grind =] theorem daggerConj_iUnit : daggerConj iUnit = iUnit := by
  simp [daggerConj, iUnit_def]
@[simp, grind =] theorem daggerConj_jUnit : daggerConj jUnit = -jUnit := by
  simp [daggerConj, jUnit_def]
@[simp, grind =] theorem daggerConj_kUnit : daggerConj kUnit = -kUnit := by
  rw [kUnit_def, map_mul, daggerConj_iUnit, daggerConj_jUnit, mul_neg]
@[simp, grind =] theorem starConj_iUnit : starConj iUnit = -iUnit := by
  simp [starConj, iUnit_def]
@[simp, grind =] theorem starConj_jUnit : starConj jUnit = -jUnit := by
  simp [starConj, jUnit_def]
@[simp, grind =] theorem starConj_kUnit : starConj kUnit = kUnit := by
  rw [kUnit_def, map_mul, starConj_iUnit, starConj_jUnit, neg_mul_neg]
@[simp, grind =] theorem barConj_complex_smul (c : ℂ) (Z : BC) :
    barConj (c • Z) = (star c) • barConj Z := Multicomplex.conj_zero_complex_smul 1 c Z
@[simp, grind =] theorem daggerConj_complex_smul (c : ℂ) (Z : BC) :
    daggerConj (c • Z) = c • daggerConj Z := Multicomplex.conj_succ_complex_smul 1 0 c Z
@[simp, grind =] theorem starConj_complex_smul (c : ℂ) (Z : BC) :
    starConj (c • Z) = (star c) • starConj Z := Multicomplex.totalConj_complex_smul 1 c Z
@[simp, grind =] theorem barConj_bcMk (z₁ z₂ : ℂ) :
    barConj (bcMk z₁ z₂) = bcMk (star z₁) (star z₂) := by simp [bcMk_def]
@[simp, grind =] theorem daggerConj_bcMk (z₁ z₂ : ℂ) :
    daggerConj (bcMk z₁ z₂) = bcMk z₁ (-z₂) := by simp [bcMk_def]
@[simp, grind =] theorem starConj_bcMk (z₁ z₂ : ℂ) :
    starConj (bcMk z₁ z₂) = bcMk (star z₁) (-star z₂) := by simp [bcMk_def]
@[simp, grind =] theorem barConj_involutive (Z : BC) : barConj (barConj Z) = Z :=
  Multicomplex.conj_involutive 2 0 Z
@[simp, grind =] theorem daggerConj_involutive (Z : BC) : daggerConj (daggerConj Z) = Z :=
  Multicomplex.conj_involutive 2 1 Z
@[simp, grind =] theorem starConj_involutive (Z : BC) : starConj (starConj Z) = Z :=
  Multicomplex.totalConj_involutive 2 Z

/-- Factorization of total conjugation `starConj` as `barConj` composed with `daggerConj`. -/
theorem starConj_eq_barConj_comp_daggerConj : starConj = barConj * daggerConj := by
  apply AlgEquiv.ext; intro Z
  calc starConj Z = starConj (bcMk (bcRe Z) (bcIm Z)) := by rw [bcMk_bcRe_bcIm]
    _ = barConj (daggerConj (bcMk (bcRe Z) (bcIm Z))) := by
        simp only [starConj_bcMk, daggerConj_bcMk, barConj_bcMk, star_neg]
    _ = (barConj * daggerConj) Z := by rw [bcMk_bcRe_bcIm]; rfl

end BicomplexConjugations

/-! ### Idempotent Splitting -/

section IdempotentSplitting

/-- First canonical bicomplex idempotent `e₁ = (1 + k) / 2`. -/
def e₁ : BC := Multicomplex.canonIdem ℝ 1 0

/-- Second canonical bicomplex idempotent `e₂ = (1 - k) / 2`. -/
def e₂ : BC := Multicomplex.canonIdem ℝ 1 1

/-- First complex algebra projection onto the `e₁`-factor (`idem₁ (z₁ + z₂ j) = z₁ - i z₂`). -/
def idem₁ : BC →ₐ[ℂ] ℂ := Multicomplex.projℂ 1 0

/-- Second complex algebra projection onto the `e₂`-factor (`idem₂ (z₁ + z₂ j) = z₁ + i z₂`). -/
def idem₂ : BC →ₐ[ℂ] ℂ := Multicomplex.projℂ 1 1

/-- Definitional expansion of `idem₁`. -/
theorem idem₁_def : idem₁ = Multicomplex.projℂ 1 0 := rfl

/-- Definitional expansion of `idem₂`. -/
theorem idem₂_def : idem₂ = Multicomplex.projℂ 1 1 := rfl

/-- Explicit formula `e₁ = (1 + k) / 2`. -/
theorem e₁_eq : e₁ = (2 : ℝ)⁻¹ • (1 + kUnit) := by
  have h : (0 : Fin (2 ^ 1)) = Multicomplex.finTwoPowEquiv 0 (Sum.inl 0) := rfl
  rw [e₁, h, Multicomplex.canonIdem_succ_inl, Multicomplex.canonIdem_zero, map_one, one_mul,
    Multicomplex.stdGamma_def]; simp [iUnit_def, jUnit_def, kUnit_def]

/-- Explicit formula `e₂ = (1 - k) / 2`. -/
theorem e₂_eq : e₂ = (2 : ℝ)⁻¹ • (1 - kUnit) := by
  have h : (1 : Fin (2 ^ 1)) = Multicomplex.finTwoPowEquiv 0 (Sum.inr 0) := rfl
  rw [e₂, h, Multicomplex.canonIdem_succ_inr, Multicomplex.canonIdem_zero, map_one, one_mul,
    Multicomplex.stdGammaConj_def]; simp [iUnit_def, jUnit_def, kUnit_def]

@[grind =] theorem e₁_mul_self : e₁ * e₁ = e₁ := Multicomplex.canonIdem_mul_self 1 0
@[grind =] theorem e₂_mul_self : e₂ * e₂ = e₂ := Multicomplex.canonIdem_mul_self 1 1
@[grind =] theorem e₁_mul_e₂ : e₁ * e₂ = 0 := Multicomplex.canonIdem_mul_of_ne 1 (by decide)
@[grind =] theorem e₂_mul_e₁ : e₂ * e₁ = 0 := Multicomplex.canonIdem_mul_of_ne 1 (by decide)
@[simp, grind =] theorem e₁_add_e₂ : e₁ + e₂ = 1 := by
  simpa [e₁, e₂, Fin.sum_univ_two] using Multicomplex.sum_canonIdem (R := ℝ) 1
@[simp, grind =] theorem e₂_add_e₁ : e₂ + e₁ = 1 := by rw [add_comm, e₁_add_e₂]

/-- Nonvanishing of `e₁`. -/
theorem e₁_ne_zero : e₁ ≠ 0 := Multicomplex.canonIdem_ne_zero (R := ℝ) 1 0

/-- Nonvanishing of `e₂`. -/
theorem e₂_ne_zero : e₂ ≠ 0 := Multicomplex.canonIdem_ne_zero (R := ℝ) 1 1

@[simp, grind =] theorem starConj_e₁ : starConj e₁ = e₁ := Multicomplex.totalConj_canonIdem 1 0
@[simp, grind =] theorem starConj_e₂ : starConj e₂ = e₂ := Multicomplex.totalConj_canonIdem 1 1
@[simp, grind =] theorem daggerConj_e₁ : daggerConj e₁ = e₂ := by
  rw [e₁_eq, e₂_eq, map_smul, map_add, map_one, daggerConj_kUnit, sub_eq_add_neg]
@[simp, grind =] theorem daggerConj_e₂ : daggerConj e₂ = e₁ := by
  rw [← daggerConj_e₁, daggerConj_involutive]
@[simp, grind =] theorem barConj_e₁ : barConj e₁ = e₂ := by
  rw [e₁_eq, e₂_eq, map_smul, map_add, map_one, barConj_kUnit, sub_eq_add_neg]
@[simp, grind =] theorem barConj_e₂ : barConj e₂ = e₁ := by rw [← barConj_e₁, barConj_involutive]
@[simp, grind =] theorem idem₁_e₁ : idem₁ e₁ = 1 := by simp [idem₁_def, e₁]
@[simp, grind =] theorem idem₁_e₂ : idem₁ e₂ = 0 := by simp [idem₁_def, e₂]
@[simp, grind =] theorem idem₂_e₁ : idem₂ e₁ = 0 := by simp [idem₂_def, e₁]
@[simp, grind =] theorem idem₂_e₂ : idem₂ e₂ = 1 := by simp [idem₂_def, e₂]
@[simp, grind =] theorem idem₁_real_smul (r : ℝ) (Z : BC) : idem₁ (r • Z) = r * idem₁ Z := by
  rw [← Multicomplex.coe_smul r Z, map_smul, smul_eq_mul]
@[simp, grind =] theorem idem₂_real_smul (r : ℝ) (Z : BC) : idem₂ (r • Z) = r * idem₂ Z := by
  rw [← Multicomplex.coe_smul r Z, map_smul, smul_eq_mul]
@[simp, grind =] theorem idem₁_kUnit : idem₁ kUnit = 1 := by
  have h : idem₁ e₁ = 1 := idem₁_e₁
  rw [e₁_eq, idem₁_real_smul, map_add, map_one] at h; push_cast at h; linear_combination 2 * h
@[simp, grind =] theorem idem₂_kUnit : idem₂ kUnit = -1 := by
  have h : idem₂ e₁ = 0 := idem₂_e₁
  rw [e₁_eq, idem₂_real_smul, map_add, map_one] at h; push_cast at h; linear_combination 2 * h
@[simp, grind =] theorem idem₁_iUnit : idem₁ iUnit = Complex.I := by
  rw [← I_smul_one, map_smul, map_one, smul_eq_mul, mul_one]
@[simp, grind =] theorem idem₂_iUnit : idem₂ iUnit = Complex.I := by
  rw [← I_smul_one, map_smul, map_one, smul_eq_mul, mul_one]
@[simp, grind =] theorem idem₁_jUnit : idem₁ jUnit = -Complex.I := by
  have h : Complex.I * idem₁ jUnit = 1 := by
    rw [← idem₁_iUnit, ← map_mul, iUnit_mul_jUnit, idem₁_kUnit]
  calc idem₁ jUnit = (-Complex.I) * (Complex.I * idem₁ jUnit) := by rw [← mul_assoc]; simp
    _ = -Complex.I := by rw [h, mul_one]
@[simp, grind =] theorem idem₂_jUnit : idem₂ jUnit = Complex.I := by
  have h : Complex.I * idem₂ jUnit = -1 := by
    rw [← idem₂_iUnit, ← map_mul, iUnit_mul_jUnit, idem₂_kUnit]
  calc idem₂ jUnit = (-Complex.I) * (Complex.I * idem₂ jUnit) := by rw [← mul_assoc]; simp
    _ = Complex.I := by rw [h]; ring
@[simp, grind =] theorem idem₁_bcMk (z₁ z₂ : ℂ) : idem₁ (bcMk z₁ z₂) = z₁ - z₂ * Complex.I := by
  rw [bcMk_def, map_add, map_smul, map_smul, map_one, idem₁_jUnit]
  simp only [smul_eq_mul, mul_one, mul_neg, sub_eq_add_neg]
@[simp, grind =] theorem idem₂_bcMk (z₁ z₂ : ℂ) : idem₂ (bcMk z₁ z₂) = z₁ + z₂ * Complex.I := by
  rw [bcMk_def, map_add, map_smul, map_smul, map_one, idem₂_jUnit]
  simp only [smul_eq_mul, mul_one]

/-- Idempotent representation `Z = idem₁ Z • e₁ + idem₂ Z • e₂`. -/
theorem bc_idem_decomp (Z : BC) : Z = idem₁ Z • e₁ + idem₂ Z • e₂ := by
  simpa [idem₁_def, idem₂_def, e₁, e₂, Fin.sum_univ_two] using Multicomplex.canonIdem_repr 1 Z

/-- Uniqueness of idempotent coordinates. -/
theorem bc_idem_unique {β₁ β₂ : ℂ} {Z : BC} :
    β₁ • e₁ + β₂ • e₂ = Z ↔ β₁ = idem₁ Z ∧ β₂ = idem₂ Z :=
  ⟨fun h ↦ by subst h; simp, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂, ← bc_idem_decomp]⟩

/-- Extensionality for bicomplex numbers via their two complex idempotent projections. -/
theorem bc_idem_ext {Z W : BC} (h₁ : idem₁ Z = idem₁ W) (h₂ : idem₂ Z = idem₂ W) : Z = W := by
  rw [bc_idem_decomp Z, bc_idem_decomp W, h₁, h₂]

@[simp, grind =] theorem mul_e₁_eq (Z : BC) : Z * e₁ = idem₁ Z • e₁ :=
  Multicomplex.mul_canonIdem_eq_projℂ_smul 1 0 Z
@[simp, grind =] theorem mul_e₂_eq (Z : BC) : Z * e₂ = idem₂ Z • e₂ :=
  Multicomplex.mul_canonIdem_eq_projℂ_smul 1 1 Z
@[simp, grind =] theorem e₁_mul_eq (Z : BC) : e₁ * Z = idem₁ Z • e₁ := by rw [mul_comm, mul_e₁_eq]
@[simp, grind =] theorem e₂_mul_eq (Z : BC) : e₂ * Z = idem₂ Z • e₂ := by rw [mul_comm, mul_e₂_eq]
@[simp, grind =] theorem idem₁_starConj (Z : BC) : idem₁ (starConj Z) = star (idem₁ Z) :=
  Multicomplex.projℂ_totalConj 1 0 Z
@[simp, grind =] theorem idem₂_starConj (Z : BC) : idem₂ (starConj Z) = star (idem₂ Z) :=
  Multicomplex.projℂ_totalConj 1 1 Z
@[simp, grind =] theorem idem₁_daggerConj (Z : BC) : idem₁ (daggerConj Z) = idem₂ Z := by
  conv_lhs => rw [bc_idem_decomp Z, map_add, daggerConj_complex_smul, daggerConj_complex_smul]
  simp
@[simp, grind =] theorem idem₂_daggerConj (Z : BC) : idem₂ (daggerConj Z) = idem₁ Z := by
  conv_lhs => rw [bc_idem_decomp Z, map_add, daggerConj_complex_smul, daggerConj_complex_smul]
  simp
@[simp, grind =] theorem idem₁_barConj (Z : BC) : idem₁ (barConj Z) = star (idem₂ Z) := by
  conv_lhs => rw [bc_idem_decomp Z, map_add, barConj_complex_smul, barConj_complex_smul]
  simp
@[simp, grind =] theorem idem₂_barConj (Z : BC) : idem₂ (barConj Z) = star (idem₁ Z) := by
  conv_lhs => rw [bc_idem_decomp Z, map_add, barConj_complex_smul, barConj_complex_smul]
  simp

end IdempotentSplitting

/-! ### Hyperbolic Numbers, Positive Cone, Hyperbolic Norm, and Euclidean Norm -/

section HyperbolicAndNorms

/-- Hyperbolic subalgebra `𝔻 = { h₁ + k h₂ | h₁, h₂ ∈ ℝ }` inside `BC`. -/
abbrev hypSubalgebra : Subalgebra ℝ BC := Multicomplex.multiperplex ℝ 2

/-- Carrier type of hyperbolic numbers `𝔻`. -/
abbrev Hyp : Type := hypSubalgebra

/-- Positive cone `𝔻⁺` of hyperbolic numbers with nonnegative idempotent coordinates. -/
def HypNonneg : Set Hyp := Multicomplex.multiperplexNonneg 1

/-- First real idempotent coordinate of a hyperbolic number. -/
def hypIdem₁ : Hyp →ₐ[ℝ] ℝ := Multicomplex.projPerplex ℝ 1 0

/-- Second real idempotent coordinate of a hyperbolic number. -/
def hypIdem₂ : Hyp →ₐ[ℝ] ℝ := Multicomplex.projPerplex ℝ 1 1

/-- Definitional expansion of `hypIdem₁`. -/
theorem hypIdem₁_def : hypIdem₁ = Multicomplex.projPerplex ℝ 1 0 := rfl

/-- Definitional expansion of `hypIdem₂`. -/
theorem hypIdem₂_def : hypIdem₂ = Multicomplex.projPerplex ℝ 1 1 := rfl

/-- Hyperbolic (`𝔻⁺`-valued) norm `|Z|_k = |β₁| e₁ + |β₂| e₂`. -/
def hypNorm (Z : BC) : Hyp := Multicomplex.mplexNorm 1 Z

/-- Euclidean scalar norm `|Z| = √(|z₁|² + |z₂|²) = √((|β₁|² + |β₂|²) / 2)` on `BC`. -/
def bcEuclidNorm (Z : BC) : ℝ := Real.sqrt (‖idem₁ Z‖ ^ 2 / 2 + ‖idem₂ Z‖ ^ 2 / 2)

/-- Definitional expansion of `bcEuclidNorm`. -/
theorem bcEuclidNorm_def (Z : BC) :
    bcEuclidNorm Z = Real.sqrt (‖idem₁ Z‖ ^ 2 / 2 + ‖idem₂ Z‖ ^ 2 / 2) := rfl

/-- Compatibility between `idem₁` and `hypIdem₁` on `Hyp`. -/
theorem idem₁_hyp_coe (h : Hyp) : idem₁ (h : BC) = (hypIdem₁ h : ℂ) :=
  (Multicomplex.projPerplex_real_coe 1 0 h).symm

/-- Compatibility between `idem₂` and `hypIdem₂` on `Hyp`. -/
theorem idem₂_hyp_coe (h : Hyp) : idem₂ (h : BC) = (hypIdem₂ h : ℂ) :=
  (Multicomplex.projPerplex_real_coe 1 1 h).symm

/-- Idempotent representation of a hyperbolic number in `BC`. -/
theorem hyp_idem_decomp (h : Hyp) : (h : BC) = hypIdem₁ h • e₁ + hypIdem₂ h • e₂ := by
  simpa [hypIdem₁_def, hypIdem₂_def, e₁, e₂, Fin.sum_univ_two] using
    Multicomplex.multiperplex_repr 1 h

/-- Characterization of hyperbolic numbers as real linear combinations of `1` and `kUnit`. -/
theorem mem_hyp_iff_kUnit (Z : BC) :
    Z ∈ hypSubalgebra ↔ ∃ h₁ h₂ : ℝ, Z = h₁ • (1 : BC) + h₂ • kUnit := by
  constructor
  · intro hZ; have hd := hyp_idem_decomp ⟨Z, hZ⟩
    change Z = hypIdem₁ ⟨Z, hZ⟩ • e₁ + hypIdem₂ ⟨Z, hZ⟩ • e₂ at hd
    refine ⟨(hypIdem₁ ⟨Z, hZ⟩ + hypIdem₂ ⟨Z, hZ⟩) / 2,
      (hypIdem₁ ⟨Z, hZ⟩ - hypIdem₂ ⟨Z, hZ⟩) / 2, ?_⟩
    rw [e₁_eq, e₂_eq] at hd; conv_lhs => rw [hd]
    apply bc_idem_ext <;> simp <;> ring
  · rintro ⟨h₁, h₂, rfl⟩; rw [Multicomplex.mem_multiperplex_iff]
    change starConj (h₁ • (1 : BC) + h₂ • kUnit) = h₁ • (1 : BC) + h₂ • kUnit; simp

/-- Partial order on `Hyp` agrees with componentwise order in idempotent coordinates. -/
theorem hyp_le_iff (a b : Hyp) :
    a ≤ b ↔ hypIdem₁ a ≤ hypIdem₁ b ∧ hypIdem₂ a ≤ hypIdem₂ b := by
  rw [Multicomplex.le_iff_forall_projPerplex_le, hypIdem₁_def, hypIdem₂_def]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ k ↦ by fin_cases k <;> assumption⟩

/-- Characterization of nonnegativity in `Hyp` in terms of `hypIdem₁` and `hypIdem₂`. -/
theorem hyp_nonneg_iff (h : Hyp) : 0 ≤ h ↔ 0 ≤ hypIdem₁ h ∧ 0 ≤ hypIdem₂ h := by
  rw [hyp_le_iff]; simp

/-- Characterization of `𝔻⁺` inside `BC` via nonnegative real multiples of `e₁` and `e₂`. -/
theorem mem_hypNonneg_iff_idem (Z : BC) :
    (∃ h : Hyp, 0 ≤ h ∧ (h : BC) = Z) ↔
      ∃ a₁ a₂ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ Z = a₁ • e₁ + a₂ • e₂ := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨hypIdem₁ h, hypIdem₂ h, (hyp_nonneg_iff h).mp hh |>.1,
      (hyp_nonneg_iff h).mp hh |>.2, hyp_idem_decomp h⟩
  · rintro ⟨a₁, a₂, ha₁, ha₂, rfl⟩
    have hm : a₁ • e₁ + a₂ • e₂ ∈ hypSubalgebra := by
      rw [Multicomplex.mem_multiperplex_iff]
      change starConj (a₁ • e₁ + a₂ • e₂) = a₁ • e₁ + a₂ • e₂; simp
    refine ⟨⟨a₁ • e₁ + a₂ • e₂, hm⟩, ?_, rfl⟩
    have h1 : hypIdem₁ ⟨a₁ • e₁ + a₂ • e₂, hm⟩ = a₁ := by
      apply Complex.ofReal_injective; rw [← idem₁_hyp_coe]; simp
    have h2 : hypIdem₂ ⟨a₁ • e₁ + a₂ • e₂, hm⟩ = a₂ := by
      apply Complex.ofReal_injective; rw [← idem₂_hyp_coe]; simp
    rw [hyp_nonneg_iff, h1, h2]; exact ⟨ha₁, ha₂⟩

@[simp, grind =] theorem hypIdem₁_hypNorm (Z : BC) : hypIdem₁ (hypNorm Z) = ‖idem₁ Z‖ :=
  Multicomplex.projPerplex_mplexNorm 1 0 Z
@[simp, grind =] theorem hypIdem₂_hypNorm (Z : BC) : hypIdem₂ (hypNorm Z) = ‖idem₂ Z‖ :=
  Multicomplex.projPerplex_mplexNorm 1 1 Z

/-- Idempotent expansion of `hypNorm Z` in `BC`. -/
theorem hypNorm_eq (Z : BC) : (hypNorm Z : BC) = ‖idem₁ Z‖ • e₁ + ‖idem₂ Z‖ • e₂ := by
  rw [hyp_idem_decomp (hypNorm Z), hypIdem₁_hypNorm, hypIdem₂_hypNorm]

/-- Nonnegativity of `hypNorm Z`. -/
theorem hypNorm_nonneg (Z : BC) : 0 ≤ hypNorm Z := Multicomplex.mplexNorm_nonneg 1 Z

@[simp, grind =] theorem hypNorm_eq_zero_iff (Z : BC) : hypNorm Z = 0 ↔ Z = 0 :=
  Multicomplex.mplexNorm_eq_zero_iff 1

/-- Multiplicativity of the hyperbolic norm `|Z W|_k = |Z|_k |W|_k`. -/
theorem hypNorm_mul (Z W : BC) : hypNorm (Z * W) = hypNorm Z * hypNorm W :=
  Multicomplex.mplexNorm_mul 1 Z W

/-- Hyperbolic triangle inequality `|Z + W|_k ≤ |Z|_k + |W|_k`. -/
theorem hypNorm_add_le (Z W : BC) : hypNorm (Z + W) ≤ hypNorm Z + hypNorm W :=
  Multicomplex.mplexNorm_add_le 1 Z W

/-- Formula for `bcEuclidNorm (bcMk z₁ z₂)` as `√(‖z₁‖² + ‖z₂‖²)`. -/
theorem bcEuclidNorm_eq_bcMk (z₁ z₂ : ℂ) :
    bcEuclidNorm (bcMk z₁ z₂) = Real.sqrt (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2) := by
  rw [bcEuclidNorm, idem₁_bcMk, idem₂_bcMk]
  have h := parallelogram_law_with_norm ℂ z₁ (z₂ * Complex.I)
  have hi : ‖z₂ * Complex.I‖ = ‖z₂‖ := by simp
  rw [hi] at h; congr 1; linarith

/-- Coordinate formula `bcEuclidNorm Z = √(‖bcRe Z‖² + ‖bcIm Z‖²)`. -/
theorem bcEuclidNorm_eq_coords (Z : BC) :
    bcEuclidNorm Z = Real.sqrt (‖bcRe Z‖ ^ 2 + ‖bcIm Z‖ ^ 2) := by
  conv_lhs => rw [← bcMk_bcRe_bcIm Z, bcEuclidNorm_eq_bcMk]

/-- Nonnegativity of `bcEuclidNorm Z`. -/
theorem bcEuclidNorm_nonneg (Z : BC) : 0 ≤ bcEuclidNorm Z := Real.sqrt_nonneg _

@[simp, grind =] theorem bcEuclidNorm_eq_zero_iff (Z : BC) : bcEuclidNorm Z = 0 ↔ Z = 0 := by
  rw [bcEuclidNorm_eq_coords, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have h1 : ‖bcRe Z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖bcRe Z‖, sq_nonneg ‖bcIm Z‖]
    have h2 : ‖bcIm Z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖bcRe Z‖, sq_nonneg ‖bcIm Z‖]
    ext
    · simpa using sq_eq_zero_iff.mp h1
    · simpa using sq_eq_zero_iff.mp h2
  · rintro rfl; simp
@[simp, grind =] theorem bcEuclidNorm_zero : bcEuclidNorm 0 = 0 := by simp
@[simp, grind =] theorem bcEuclidNorm_one : bcEuclidNorm 1 = 1 := by
  rw [bcEuclidNorm_eq_coords, bcRe_one, bcIm_one]; simp
@[simp, grind =] theorem bcEuclidNorm_e₁ : bcEuclidNorm e₁ = 1 / Real.sqrt 2 := by
  rw [bcEuclidNorm, idem₁_e₁, idem₂_e₁, norm_one, norm_zero]; simp
@[simp, grind =] theorem bcEuclidNorm_e₂ : bcEuclidNorm e₂ = 1 / Real.sqrt 2 := by
  rw [bcEuclidNorm, idem₁_e₂, idem₂_e₂, norm_one, norm_zero]; simp
@[simp, grind =] theorem bcEuclidNorm_starConj (Z : BC) :
    bcEuclidNorm (starConj Z) = bcEuclidNorm Z := by simp [bcEuclidNorm]
@[simp, grind =] theorem bcEuclidNorm_daggerConj (Z : BC) :
    bcEuclidNorm (daggerConj Z) = bcEuclidNorm Z := by simp [bcEuclidNorm, add_comm]
@[simp, grind =] theorem bcEuclidNorm_barConj (Z : BC) :
    bcEuclidNorm (barConj Z) = bcEuclidNorm Z := by simp [bcEuclidNorm, add_comm]

/-- Submultiplicativity constant `√2` for the Euclidean norm on `BC`. -/
theorem bcEuclidNorm_mul_le (Z W : BC) :
    bcEuclidNorm (Z * W) ≤ Real.sqrt 2 * bcEuclidNorm Z * bcEuclidNorm W := by
  rw [bcEuclidNorm, bcEuclidNorm, bcEuclidNorm, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [map_mul, map_mul, norm_mul, norm_mul, mul_pow, mul_pow]
  nlinarith [sq_nonneg ‖idem₁ Z‖, sq_nonneg ‖idem₂ Z‖, sq_nonneg ‖idem₁ W‖, sq_nonneg ‖idem₂ W‖]

end HyperbolicAndNorms

/-! ### Bicomplex Inner Product Modules -/

section InnerProductModule

/-- A `BC`-module equipped with a positive-definite `starConj`-Hermitian `BC`-valued inner
product. -/
class BicomplexInnerProductModule (X : Type*) [AddCommGroup X] [Module BC X] where
  /-- Bicomplex-valued inner product `⟨x, y⟩ ∈ BC`, `BC`-linear in the first argument. -/
  bcInner : X → X → BC
  /-- Right additivity `⟨x, y + z⟩ = ⟨x, y⟩ + ⟨x, z⟩`. -/
  bcInner_add_right : ∀ x y z : X, bcInner x (y + z) = bcInner x y + bcInner x z
  /-- Left `BC`-homogeneity `⟨α x, y⟩ = α ⟨x, y⟩`. -/
  bcInner_smul_left : ∀ (α : BC) (x y : X), bcInner (α • x) y = α * bcInner x y
  /-- Conjugate symmetry `⟨x, y⟩ = ⟨y, x⟩^*`. -/
  bcInner_symm : ∀ x y : X, bcInner x y = starConj (bcInner y x)
  /-- Positive semidefiniteness `⟨x, x⟩ ∈ 𝔻⁺`. -/
  bcInner_self_nonneg : ∀ x : X, 0 ≤ (⟨bcInner x x, (bcInner_symm x x).symm⟩ : Hyp)
  /-- Definiteness `⟨x, x⟩ = 0 ↔ x = 0`. -/
  bcInner_self_eq_zero_iff : ∀ x : X, bcInner x x = 0 ↔ x = 0

export BicomplexInnerProductModule (bcInner bcInner_add_right bcInner_smul_left bcInner_symm
  bcInner_self_nonneg bcInner_self_eq_zero_iff)

section InnerProductModuleAPI

variable {X : Type*} [AddCommGroup X] [Module BC X] [BicomplexInnerProductModule X]

/-- Self inner product `bcInner x x` belongs to `hypSubalgebra`. -/
theorem bcInner_self_mem_hyp (x : X) : bcInner x x ∈ hypSubalgebra := (bcInner_symm x x).symm

/-- Hyperbolic squared norm `⟨x, x⟩ ∈ Hyp`. -/
def bcHypNormSq (x : X) : Hyp := ⟨bcInner x x, bcInner_self_mem_hyp x⟩

/-- First complex-component squared norm of `x` induced by `idem₁ (bcInner x x)`. -/
def bcNormSq₁ (x : X) : ℝ := hypIdem₁ (bcHypNormSq x)

/-- Second complex-component squared norm of `x` induced by `idem₂ (bcInner x x)`. -/
def bcNormSq₂ (x : X) : ℝ := hypIdem₂ (bcHypNormSq x)

/-- Nonnegativity of `bcNormSq₁ x`. -/
theorem bcNormSq₁_nonneg (x : X) : 0 ≤ bcNormSq₁ x :=
  (hyp_nonneg_iff (bcHypNormSq x)).mp (bcInner_self_nonneg x) |>.1

/-- Nonnegativity of `bcNormSq₂ x`. -/
theorem bcNormSq₂_nonneg (x : X) : 0 ≤ bcNormSq₂ x :=
  (hyp_nonneg_iff (bcHypNormSq x)).mp (bcInner_self_nonneg x) |>.2

@[simp, grind =] theorem idem₁_bcInner_self (x : X) :
    idem₁ (bcInner x x) = (bcNormSq₁ x : ℂ) := idem₁_hyp_coe (bcHypNormSq x)
@[simp, grind =] theorem idem₂_bcInner_self (x : X) :
    idem₂ (bcInner x x) = (bcNormSq₂ x : ℂ) := idem₂_hyp_coe (bcHypNormSq x)

/-- Hyperbolic (`𝔻⁺`-valued) norm generated by `bcInner`. -/
def bcHypNorm (x : X) : Hyp :=
  (Multicomplex.multiperplexEquivPi ℝ 1).symm
    fun k ↦ Fin.cases (Real.sqrt (bcNormSq₁ x)) (fun _ ↦ Real.sqrt (bcNormSq₂ x)) k

/-- Real norm generated by `bcInner`: `‖x‖ = √((bcNormSq₁ x + bcNormSq₂ x) / 2)`. -/
def bcModNorm (x : X) : ℝ := Real.sqrt ((bcNormSq₁ x + bcNormSq₂ x) / 2)

/-- Definitional expansion of `bcModNorm`. -/
theorem bcModNorm_def (x : X) : bcModNorm x = Real.sqrt ((bcNormSq₁ x + bcNormSq₂ x) / 2) := rfl

@[simp, grind =] theorem hypIdem₁_bcHypNorm (x : X) :
    hypIdem₁ (bcHypNorm x) = Real.sqrt (bcNormSq₁ x) := by
  change Multicomplex.multiperplexEquivPi ℝ 1 (bcHypNorm x) 0 = _
  rw [bcHypNorm, AlgEquiv.apply_symm_apply]; rfl
@[simp, grind =] theorem hypIdem₂_bcHypNorm (x : X) :
    hypIdem₂ (bcHypNorm x) = Real.sqrt (bcNormSq₂ x) := by
  change Multicomplex.multiperplexEquivPi ℝ 1 (bcHypNorm x) 1 = _
  rw [bcHypNorm, AlgEquiv.apply_symm_apply]; rfl

/-- Nonnegativity of `bcHypNorm x` in `Hyp`. -/
theorem bcHypNorm_nonneg (x : X) : 0 ≤ bcHypNorm x := by
  rw [hyp_nonneg_iff, hypIdem₁_bcHypNorm, hypIdem₂_bcHypNorm]
  exact ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩

/-- Square identity `(bcHypNorm x) ^ 2 = bcHypNormSq x`. -/
theorem bcHypNorm_sq (x : X) : bcHypNorm x ^ 2 = bcHypNormSq x := by
  apply Subtype.ext
  rw [Subalgebra.coe_pow, hyp_idem_decomp (bcHypNorm x), hyp_idem_decomp (bcHypNormSq x),
    hypIdem₁_bcHypNorm, hypIdem₂_bcHypNorm]
  have hmul : (Real.sqrt (bcNormSq₁ x) • e₁ + Real.sqrt (bcNormSq₂ x) • e₂) ^ 2 =
      (Real.sqrt (bcNormSq₁ x) ^ 2) • e₁ + (Real.sqrt (bcNormSq₂ x) ^ 2) • e₂ := by
    apply bc_idem_ext <;> simp [sq]
  rw [hmul, Real.sq_sqrt (bcNormSq₁_nonneg x), Real.sq_sqrt (bcNormSq₂_nonneg x)]; rfl

/-- Left additivity of `bcInner`. -/
theorem bcInner_add_left (x y z : X) : bcInner (x + y) z = bcInner x z + bcInner y z := by
  rw [bcInner_symm (x + y) z, bcInner_add_right, map_add, ← bcInner_symm, ← bcInner_symm]

/-- Right conjugate `BC`-linearity `bcInner x (α • y) = starConj α * bcInner x y`. -/
theorem bcInner_smul_right (α : BC) (x y : X) : bcInner x (α • y) = starConj α * bcInner x y := by
  rw [bcInner_symm, bcInner_smul_left, map_mul, ← bcInner_symm]

@[simp, grind =] theorem bcInner_zero_left (y : X) : bcInner (0 : X) y = 0 := by
  simpa using bcInner_smul_left (0 : BC) (0 : X) y
@[simp, grind =] theorem bcInner_zero_right (x : X) : bcInner x (0 : X) = 0 := by
  rw [bcInner_symm, bcInner_zero_left, map_zero]
@[simp, grind =] theorem bcInner_neg_left (x y : X) : bcInner (-x) y = -bcInner x y := by
  have h : (-x : X) = (-1 : BC) • x := by simp
  rw [h, bcInner_smul_left, neg_one_mul]
@[simp, grind =] theorem bcInner_neg_right (x y : X) : bcInner x (-y) = -bcInner x y := by
  rw [bcInner_symm, bcInner_neg_left, map_neg, ← bcInner_symm]
@[simp, grind =] theorem bcInner_sub_left (x y z : X) :
    bcInner (x - y) z = bcInner x z - bcInner y z := by
  rw [sub_eq_add_neg, bcInner_add_left, bcInner_neg_left, sub_eq_add_neg]
@[simp, grind =] theorem bcInner_sub_right (x y z : X) :
    bcInner x (y - z) = bcInner x y - bcInner x z := by
  rw [sub_eq_add_neg, bcInner_add_right, bcInner_neg_right, sub_eq_add_neg]
@[simp, grind =] theorem bcInner_e₁_left (x y : X) : bcInner (e₁ • x) y = e₁ * bcInner x y :=
  bcInner_smul_left e₁ x y
@[simp, grind =] theorem bcInner_e₁_right (x y : X) : bcInner x (e₁ • y) = e₁ * bcInner x y := by
  rw [bcInner_smul_right, starConj_e₁]
@[simp, grind =] theorem bcInner_e₂_left (x y : X) : bcInner (e₂ • x) y = e₂ * bcInner x y :=
  bcInner_smul_left e₂ x y
@[simp, grind =] theorem bcInner_e₂_right (x y : X) : bcInner x (e₂ • y) = e₂ * bcInner x y := by
  rw [bcInner_smul_right, starConj_e₂]
@[grind =] theorem bcInner_e₁_e₂ (x y : X) : bcInner (e₁ • x) (e₂ • y) = 0 := by
  rw [bcInner_e₁_left, bcInner_e₂_right, ← mul_assoc, mul_comm e₁ e₂, e₂_mul_e₁, zero_mul]
@[grind =] theorem bcInner_e₂_e₁ (x y : X) : bcInner (e₂ • x) (e₁ • y) = 0 := by
  rw [bcInner_e₂_left, bcInner_e₁_right, ← mul_assoc, mul_comm e₂ e₁, e₁_mul_e₂, zero_mul]

private lemma proj_bcInner_cs (π : BC →ₐ[ℂ] ℂ)
    (hπ_star : ∀ Z, π (starConj Z) = star (π Z))
    (hπ_nn : ∀ u : X, ∃ r : ℝ, 0 ≤ r ∧ π (bcInner u u) = (r : ℂ)) (x y : X) :
    ‖π (bcInner x y)‖ ^ 2 ≤ (π (bcInner x x)).re * (π (bcInner y y)).re := by
  obtain ⟨a, ha, ha_eq⟩ := hπ_nn x; obtain ⟨b, hb, hb_eq⟩ := hπ_nn y
  set z : ℂ := π (bcInner x y)
  have hyx : π (bcInner y x) = star z := by rw [← hπ_star, ← bcInner_symm]
  have hpoly (r : ℝ) : 0 ≤ a - 2 * r * ‖z‖ ^ 2 + r ^ 2 * ‖z‖ ^ 2 * b := by
    obtain ⟨d, hd, hd_eq⟩ := hπ_nn (x - (((r : ℂ) * z) • (1 : BC)) • y)
    have hzz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hzz' : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hzz]
    have hcalc : (d : ℂ) = ((a - 2 * r * ‖z‖ ^ 2 + r ^ 2 * ‖z‖ ^ 2 * b : ℝ) : ℂ) := by
      calc (d : ℂ) = π (bcInner (x - (((r : ℂ) * z) • (1 : BC)) • y)
          (x - (((r : ℂ) * z) • (1 : BC)) • y)) := hd_eq.symm
        _ = (a : ℂ) - ((r : ℂ) * z) * star z - star ((r : ℂ) * z) * z +
              star ((r : ℂ) * z) * ((r : ℂ) * z) * (b : ℂ) := by
            rw [← ha_eq, ← hb_eq, ← hyx]
            simp only [bcInner_sub_left, bcInner_sub_right, bcInner_smul_left, bcInner_smul_right,
              map_sub, map_mul, hπ_star, map_smul, map_one, smul_eq_mul, mul_one]; ring
        _ = _ := by
            have h1 : ((r : ℂ) * z) * star z = (r : ℂ) * (z * star z) := by ring
            have h2 : star ((r : ℂ) * z) * z = (r : ℂ) * (star z * z) := by
              simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
            have h3 : star ((r : ℂ) * z) * ((r : ℂ) * z) = ((r : ℂ) ^ 2) * (star z * z) := by
              simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
            rw [h1, h2, h3, hzz, hzz']; push_cast; ring
    have := Complex.ofReal_injective hcalc; linarith
  rw [ha_eq, hb_eq, Complex.ofReal_re, Complex.ofReal_re]
  by_cases hb0 : b = 0
  · by_contra hlt; push Not at hlt; rw [hb0, mul_zero] at hlt
    have hz : ‖z‖ ≠ 0 := by intro h; rw [h, zero_pow (by norm_num)] at hlt; linarith [sq_nonneg 0]
    have hlin := hpoly ((a + 1) / (2 * ‖z‖ ^ 2))
    rw [hb0, mul_zero, add_zero] at hlin
    have hsimp : 2 * ((a + 1) / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 = a + 1 := by field_simp
    linarith
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have h1 := hpoly b⁻¹
    have hcalc : a - 2 * b⁻¹ * ‖z‖ ^ 2 + b⁻¹ ^ 2 * ‖z‖ ^ 2 * b = a - ‖z‖ ^ 2 / b := by
      field_simp; ring
    rw [hcalc] at h1; exact (div_le_iff₀ hbpos).mp (sub_nonneg.mp h1)

/-- Componentwise Cauchy–Schwarz inequality on the first idempotent factor. -/
theorem norm_idem₁_bcInner_sq_le (x y : X) :
    ‖idem₁ (bcInner x y)‖ ^ 2 ≤ bcNormSq₁ x * bcNormSq₁ y := by
  have h := proj_bcInner_cs idem₁ idem₁_starConj
    (fun u ↦ ⟨bcNormSq₁ u, bcNormSq₁_nonneg u, idem₁_bcInner_self u⟩) x y
  rwa [show (idem₁ (bcInner x x)).re = bcNormSq₁ x by rw [idem₁_bcInner_self]; simp,
    show (idem₁ (bcInner y y)).re = bcNormSq₁ y by rw [idem₁_bcInner_self]; simp] at h

/-- Componentwise Cauchy–Schwarz inequality on the second idempotent factor. -/
theorem norm_idem₂_bcInner_sq_le (x y : X) :
    ‖idem₂ (bcInner x y)‖ ^ 2 ≤ bcNormSq₂ x * bcNormSq₂ y := by
  have h := proj_bcInner_cs idem₂ idem₂_starConj
    (fun u ↦ ⟨bcNormSq₂ u, bcNormSq₂_nonneg u, idem₂_bcInner_self u⟩) x y
  rwa [show (idem₂ (bcInner x x)).re = bcNormSq₂ x by rw [idem₂_bcInner_self]; simp,
    show (idem₂ (bcInner y y)).re = bcNormSq₂ y by rw [idem₂_bcInner_self]; simp] at h

/-- Hyperbolic Cauchy–Schwarz inequality `|⟨x, y⟩|_k ≤ ‖x‖_k ‖y‖_k`. -/
theorem hypNorm_bcInner_le (x y : X) : hypNorm (bcInner x y) ≤ bcHypNorm x * bcHypNorm y := by
  rw [hyp_le_iff, map_mul, map_mul, hypIdem₁_hypNorm, hypIdem₂_hypNorm, hypIdem₁_bcHypNorm,
    hypIdem₂_bcHypNorm, hypIdem₁_bcHypNorm, hypIdem₂_bcHypNorm]
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_mul (bcNormSq₁_nonneg x), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_idem₁_bcInner_sq_le x y)
  · rw [← Real.sqrt_mul (bcNormSq₂_nonneg x), ← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_idem₂_bcInner_sq_le x y)

private lemma bcHypNorm_comp_add_le (π : BC →ₐ[ℂ] ℂ)
    (hπ_star : ∀ Z, π (starConj Z) = star (π Z))
    (hcs : ∀ u v : X, ‖π (bcInner u v)‖ ^ 2 ≤ (π (bcInner u u)).re * (π (bcInner v v)).re)
    (x y : X) (na nb nab : ℝ) (hna : 0 ≤ na) (hnb : 0 ≤ nb)
    (ha : π (bcInner x x) = (na : ℂ)) (hb : π (bcInner y y) = (nb : ℂ))
    (hab : π (bcInner (x + y) (x + y)) = (nab : ℂ)) :
    Real.sqrt nab ≤ Real.sqrt na + Real.sqrt nb := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : (π (bcInner x y)).re ^ 2 ≤ na * nb := by
    have hre : |(π (bcInner x y)).re| ^ 2 ≤ ‖π (bcInner x y)‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    rw [sq_abs] at hre
    have hc := hcs x y; rw [ha, hb, Complex.ofReal_re, Complex.ofReal_re] at hc
    exact hre.trans hc
  have h2 : (π (bcInner x y)).re ≤ Real.sqrt na * Real.sqrt nb :=
    (le_abs_self _).trans (by
      rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_mul hna]
      exact Real.sqrt_le_sqrt h1)
  have hd : nab = na + 2 * (π (bcInner x y)).re + nb := by
    have hsym : π (bcInner y x) = star (π (bcInner x y)) := by rw [← hπ_star, ← bcInner_symm]
    have hre : (π (bcInner (x + y) (x + y))).re =
        (π (bcInner x x)).re + 2 * (π (bcInner x y)).re + (π (bcInner y y)).re := by
      simp only [bcInner_add_left, bcInner_add_right, map_add, hsym, Complex.add_re,
        Complex.star_def, Complex.conj_re]; ring
    rw [hab, ha, hb] at hre; simpa using hre
  rw [hd, add_sq, Real.sq_sqrt hna, Real.sq_sqrt hnb]; linarith

/-- Hyperbolic triangle inequality `‖x + y‖_k ≤ ‖x‖_k + ‖y‖_k`. -/
theorem bcHypNorm_add_le (x y : X) : bcHypNorm (x + y) ≤ bcHypNorm x + bcHypNorm y := by
  rw [hyp_le_iff, map_add, map_add, hypIdem₁_bcHypNorm, hypIdem₂_bcHypNorm, hypIdem₁_bcHypNorm,
    hypIdem₂_bcHypNorm, hypIdem₁_bcHypNorm, hypIdem₂_bcHypNorm]
  refine ⟨bcHypNorm_comp_add_le idem₁ idem₁_starConj (fun u v ↦ ?_) x y _ _ _
      (bcNormSq₁_nonneg x) (bcNormSq₁_nonneg y) (idem₁_bcInner_self x) (idem₁_bcInner_self y)
      (idem₁_bcInner_self (x + y)),
    bcHypNorm_comp_add_le idem₂ idem₂_starConj (fun u v ↦ ?_) x y _ _ _
      (bcNormSq₂_nonneg x) (bcNormSq₂_nonneg y) (idem₂_bcInner_self x) (idem₂_bcInner_self y)
      (idem₂_bcInner_self (x + y))⟩
  · have h := norm_idem₁_bcInner_sq_le u v
    rwa [show bcNormSq₁ u = (idem₁ (bcInner u u)).re by rw [idem₁_bcInner_self]; simp,
      show bcNormSq₁ v = (idem₁ (bcInner v v)).re by rw [idem₁_bcInner_self]; simp] at h
  · have h := norm_idem₂_bcInner_sq_le u v
    rwa [show bcNormSq₂ u = (idem₂ (bcInner u u)).re by rw [idem₂_bcInner_self]; simp,
      show bcNormSq₂ v = (idem₂ (bcInner v v)).re by rw [idem₂_bcInner_self]; simp] at h

@[simp, grind =] theorem bcHypNorm_eq_zero_iff (x : X) : bcHypNorm x = 0 ↔ x = 0 := by
  rw [← bcInner_self_eq_zero_iff (X := X), ← Subtype.coe_inj, ZeroMemClass.coe_zero]
  constructor
  · intro h; have hsq := congrArg (· ^ 2) (Subtype.ext h : bcHypNorm x = 0)
    rw [zero_pow (by norm_num), bcHypNorm_sq] at hsq; exact congrArg Subtype.val hsq
  · intro h; have hsq : bcHypNormSq x = 0 := Subtype.ext h
    have h1 : bcNormSq₁ x = 0 := by simpa [bcNormSq₁] using congrArg hypIdem₁ hsq
    have h2 : bcNormSq₂ x = 0 := by simpa [bcNormSq₂] using congrArg hypIdem₂ hsq
    rw [hyp_idem_decomp, hypIdem₁_bcHypNorm, hypIdem₂_bcHypNorm, h1, h2]; simp

/-- Nonnegativity of `bcModNorm x`. -/
theorem bcModNorm_nonneg (x : X) : 0 ≤ bcModNorm x := Real.sqrt_nonneg _

@[simp, grind =] theorem bcModNorm_eq_zero_iff (x : X) : bcModNorm x = 0 ↔ x = 0 := by
  rw [bcModNorm, Real.sqrt_eq_zero (by linarith [bcNormSq₁_nonneg x, bcNormSq₂_nonneg x]),
    ← bcHypNorm_eq_zero_iff (X := X), ← Subtype.coe_inj, ZeroMemClass.coe_zero,
    hyp_idem_decomp (bcHypNorm x), hypIdem₁_bcHypNorm, hypIdem₂_bcHypNorm]
  constructor
  · intro h; simp [show bcNormSq₁ x = 0 by linarith [bcNormSq₁_nonneg x, bcNormSq₂_nonneg x],
      show bcNormSq₂ x = 0 by linarith [bcNormSq₁_nonneg x, bcNormSq₂_nonneg x]]
  · intro h; have h1 := congrArg idem₁ h; have h2 := congrArg idem₂ h
    simp only [map_add, idem₁_real_smul, idem₁_e₁, mul_one, idem₁_e₂, mul_zero, add_zero,
      map_zero, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (bcNormSq₁_nonneg x)] at h1
    simp only [map_add, idem₂_real_smul, idem₂_e₁, mul_zero, idem₂_e₂, mul_one, zero_add,
      map_zero, Complex.ofReal_eq_zero, Real.sqrt_eq_zero (bcNormSq₂_nonneg x)] at h2
    linarith

/-- Euclidean Cauchy–Schwarz bound `bcEuclidNorm (bcInner x y) ≤ √2 * bcModNorm x * bcModNorm y`. -/
theorem bcEuclidNorm_bcInner_le (x y : X) :
    bcEuclidNorm (bcInner x y) ≤ Real.sqrt 2 * bcModNorm x * bcModNorm y := by
  have hsq2 : (0 : ℝ) ≤ 2 := by norm_num
  have hx : 0 ≤ (bcNormSq₁ x + bcNormSq₂ x) / 2 :=
    div_nonneg (add_nonneg (bcNormSq₁_nonneg x) (bcNormSq₂_nonneg x)) hsq2
  have hy : 0 ≤ (bcNormSq₁ y + bcNormSq₂ y) / 2 :=
    div_nonneg (add_nonneg (bcNormSq₁_nonneg y) (bcNormSq₂_nonneg y)) hsq2
  rw [bcEuclidNorm, bcModNorm, bcModNorm, mul_assoc, ← Real.sqrt_mul hx, ← Real.sqrt_mul hsq2]
  apply Real.sqrt_le_sqrt
  have h1 := norm_idem₁_bcInner_sq_le x y; have h2 := norm_idem₂_bcInner_sq_le x y
  nlinarith [bcNormSq₁_nonneg x, bcNormSq₂_nonneg x, bcNormSq₁_nonneg y, bcNormSq₂_nonneg y]

end InnerProductModuleAPI

end InnerProductModule

/-! ### Bicomplex Hilbert Spaces and Orthogonal Idempotent Splitting -/

section BicomplexHilbert

/-- A bicomplex Hilbert space `H` is a complete complex Hilbert space carrying a compatible
`BC`-module structure and `bcInner` recovering `⟪x, y⟫_ℂ = (idem₁ ⟨y, x⟩ + idem₂ ⟨y, x⟩) / 2`. -/
class BicomplexHilbertSpace (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Module BC H] [IsScalarTower ℂ BC H] extends BicomplexInnerProductModule H where
  /-- Compatibility between the complex Hilbert inner product and the bicomplex inner product. -/
  inner_eq_bcInner : ∀ x y : H,
    ⟪x, y⟫_ℂ = (1 / 2 : ℂ) * (idem₁ (bcInner y x) + idem₂ (bcInner y x))

export BicomplexHilbertSpace (inner_eq_bcInner)

section BicomplexHilbertAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Module BC H] [IsScalarTower ℂ BC H] [BicomplexHilbertSpace H]

/-- Self-adjointness of scalar multiplication by `e₁` in `⟪·, ·⟫_ℂ`. -/
theorem inner_e₁_left (x y : H) : ⟪e₁ • x, y⟫_ℂ = ⟪x, e₁ • y⟫_ℂ := by
  rw [inner_eq_bcInner, inner_eq_bcInner, bcInner_e₁_right, bcInner_e₁_left]

/-- Self-adjointness of scalar multiplication by `e₂` in `⟪·, ·⟫_ℂ`. -/
theorem inner_e₂_left (x y : H) : ⟪e₂ • x, y⟫_ℂ = ⟪x, e₂ • y⟫_ℂ := by
  rw [inner_eq_bcInner, inner_eq_bcInner, bcInner_e₂_right, bcInner_e₂_left]

@[simp, grind =] theorem inner_e₁_e₂ (x y : H) : ⟪e₁ • x, e₂ • y⟫_ℂ = 0 := by
  rw [inner_eq_bcInner, bcInner_e₂_e₁]; simp
@[simp, grind =] theorem inner_e₂_e₁ (x y : H) : ⟪e₂ • x, e₁ • y⟫_ℂ = 0 := by
  rw [inner_eq_bcInner, bcInner_e₁_e₂]; simp

/-- Squared norm identity `‖x‖² = (bcNormSq₁ x + bcNormSq₂ x) / 2`. -/
theorem norm_sq_eq_bcNormSq (x : H) : ‖x‖ ^ 2 = (bcNormSq₁ x + bcNormSq₂ x) / 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_eq_bcInner, idem₁_bcInner_self, idem₂_bcInner_self]
  rw [show (1 / 2 : ℂ) * ((bcNormSq₁ x : ℂ) + (bcNormSq₂ x : ℂ)) =
      (((bcNormSq₁ x + bcNormSq₂ x) / 2 : ℝ) : ℂ) by push_cast; ring]; simp

/-- Equality of the ambient norm and `bcModNorm`. -/
theorem norm_eq_bcModNorm (x : H) : ‖x‖ = bcModNorm x := by
  rw [bcModNorm, ← norm_sq_eq_bcNormSq, Real.sqrt_sq (norm_nonneg x)]

/-- Pythagorean identity `‖x‖² = ‖e₁ • x‖² + ‖e₂ • x‖²`. -/
theorem norm_sq_eq_norm_e₁_sq_add_norm_e₂_sq (x : H) :
    ‖x‖ ^ 2 = ‖e₁ • x‖ ^ 2 + ‖e₂ • x‖ ^ 2 := by
  have hx : e₁ • x + e₂ • x = x := by rw [← add_smul, e₁_add_e₂, one_smul]
  conv_lhs => rw [← hx]
  rw [norm_add_sq (𝕜 := ℂ), inner_e₁_e₂]; simp

@[simp, grind =] theorem norm_e₁_smul_sq (x : H) : ‖e₁ • x‖ ^ 2 = bcNormSq₁ x / 2 := by
  rw [norm_sq_eq_bcNormSq]
  have h1 : bcNormSq₁ (e₁ • x) = bcNormSq₁ x := by
    apply Complex.ofReal_injective; rw [← idem₁_bcInner_self, bcInner_e₁_left, bcInner_e₁_right,
      map_mul, map_mul, idem₁_e₁, one_mul, one_mul, idem₁_bcInner_self]
  have h2 : bcNormSq₂ (e₁ • x) = 0 := by
    apply Complex.ofReal_injective; rw [← idem₂_bcInner_self, bcInner_e₁_left, map_mul, idem₂_e₁,
      zero_mul, Complex.ofReal_zero]
  rw [h1, h2, add_zero]
@[simp, grind =] theorem norm_e₂_smul_sq (x : H) : ‖e₂ • x‖ ^ 2 = bcNormSq₂ x / 2 := by
  rw [norm_sq_eq_bcNormSq]
  have h1 : bcNormSq₁ (e₂ • x) = 0 := by
    apply Complex.ofReal_injective; rw [← idem₁_bcInner_self, bcInner_e₂_left, map_mul, idem₁_e₂,
      zero_mul, Complex.ofReal_zero]
  have h2 : bcNormSq₂ (e₂ • x) = bcNormSq₂ x := by
    apply Complex.ofReal_injective; rw [← idem₂_bcInner_self, bcInner_e₂_left, bcInner_e₂_right,
      map_mul, map_mul, idem₂_e₂, one_mul, one_mul, idem₂_bcInner_self]
  rw [h1, h2, zero_add]

/-- Contraction bound `‖e₁ • x‖ ≤ ‖x‖`. -/
theorem norm_e₁_smul_le (x : H) : ‖e₁ • x‖ ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (e₁ • x)), ← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt
    (by rw [norm_sq_eq_norm_e₁_sq_add_norm_e₂_sq x]; linarith [sq_nonneg ‖e₂ • x‖])

/-- Contraction bound `‖e₂ • x‖ ≤ ‖x‖`. -/
theorem norm_e₂_smul_le (x : H) : ‖e₂ • x‖ ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (e₂ • x)), ← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt
    (by rw [norm_sq_eq_norm_e₁_sq_add_norm_e₂_sq x]; linarith [sq_nonneg ‖e₁ • x‖])

/-- Squared norm of a bicomplex scalar multiple `‖α • x‖²`. -/
theorem norm_smul_bc_sq (α : BC) (x : H) :
    ‖α • x‖ ^ 2 = ‖idem₁ α‖ ^ 2 * ‖e₁ • x‖ ^ 2 + ‖idem₂ α‖ ^ 2 * ‖e₂ • x‖ ^ 2 := by
  have hα : α • x = idem₁ α • (e₁ • x) + idem₂ α • (e₂ • x) := by
    conv_lhs => rw [bc_idem_decomp α, add_smul, smul_assoc, smul_assoc]
  have horth : ⟪idem₁ α • (e₁ • x), idem₂ α • (e₂ • x)⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_e₁_e₂, mul_zero, mul_zero]
  rw [hα, norm_add_sq (𝕜 := ℂ), horth]; simp only [map_zero, mul_zero, add_zero, norm_smul, mul_pow]

/-- Sharp operator-norm bound `‖α • x‖ ≤ max ‖idem₁ α‖ ‖idem₂ α‖ * ‖x‖`. -/
theorem norm_smul_bc_le_max (α : BC) (x : H) : ‖α • x‖ ≤ max ‖idem₁ α‖ ‖idem₂ α‖ * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (α • x)),
    ← Real.sqrt_sq (mul_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) (norm_nonneg x))]
  apply Real.sqrt_le_sqrt; rw [norm_smul_bc_sq, mul_pow, norm_sq_eq_norm_e₁_sq_add_norm_e₂_sq x]
  have hm1 : ‖idem₁ α‖ ^ 2 ≤ max ‖idem₁ α‖ ‖idem₂ α‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have hm2 : ‖idem₂ α‖ ^ 2 ≤ max ‖idem₁ α‖ ‖idem₂ α‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  nlinarith [sq_nonneg ‖e₁ • x‖, sq_nonneg ‖e₂ • x‖]

/-- Euclidean scalar-multiplication bound `‖α • x‖ ≤ √2 * bcEuclidNorm α * ‖x‖`. -/
theorem norm_smul_bc_le_euclid (α : BC) (x : H) :
    ‖α • x‖ ≤ Real.sqrt 2 * bcEuclidNorm α * ‖x‖ := by
  refine (norm_smul_bc_le_max α x).trans ?_; gcongr
  rw [bcEuclidNorm, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_sq (le_trans (norm_nonneg _) (le_max_left _ _))]
  apply Real.sqrt_le_sqrt
  rcases le_total ‖idem₁ α‖ ‖idem₂ α‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg ‖idem₁ α‖]
  · rw [max_eq_left h]; linarith [sq_nonneg ‖idem₂ α‖]

/-- Continuous scalar multiplication by `BC` on a bicomplex Hilbert space `H`. -/
scoped instance (priority := 100) instContinuousConstSMulBC : ContinuousConstSMul BC H where
  continuous_const_smul α := by
    let c : NNReal := ⟨max ‖idem₁ α‖ ‖idem₂ α‖, le_trans (norm_nonneg _) (le_max_left _ _)⟩
    have hL : LipschitzWith c (fun x : H ↦ α • x) := fun x y ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg c)]
      exact ENNReal.ofReal_le_ofReal (norm_smul_bc_le_max α (x - y))
    exact hL.continuous

/-- Adjoint identity `⟪starConj α • x, y⟫_ℂ = ⟪x, α • y⟫_ℂ`. -/
theorem inner_starConj_smul_left (α : BC) (x y : H) :
    ⟪starConj α • x, y⟫_ℂ = ⟪x, α • y⟫_ℂ := by
  rw [inner_eq_bcInner, inner_eq_bcInner, bcInner_smul_right, starConj_involutive,
    bcInner_smul_left]

end BicomplexHilbertAPI

section SMulCommAPI

variable {M : Type*} [AddCommMonoid M] [Module ℂ M] [Module BC M] [IsScalarTower ℂ BC M]

/-- Commutation between `BC` and `ℂ` scalar actions on any `BC`-module compatible with `ℂ`. -/
scoped instance (priority := 100) instSMulCommClassBCComplex : SMulCommClass BC ℂ M where
  smul_comm α c x := by
    rw [← smul_one_smul BC c x, ← smul_assoc, smul_eq_mul, mul_comm, smul_mul_assoc, one_mul,
      smul_assoc]

/-- Commutation between `ℂ` and `BC` scalar actions on any `BC`-module compatible with `ℂ`. -/
scoped instance (priority := 100) instSMulCommClassComplexBC : SMulCommClass ℂ BC M :=
  SMulCommClass.symm BC ℂ M

end SMulCommAPI

section IdemSubspaces

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Module BC H] [IsScalarTower ℂ BC H] [BicomplexHilbertSpace H]

/-- Orthogonal projection `x ↦ e₁ • x` onto `idemSubspace₁ H`. -/
def idemProj₁ : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := fun x ↦ e₁ • x
       map_add' := fun x y ↦ smul_add e₁ x y
       map_smul' := fun c x ↦ (smul_comm c e₁ x).symm } : H →ₗ[ℂ] H)
    1 (fun x ↦ by simpa using norm_e₁_smul_le x)

/-- Orthogonal projection `x ↦ e₂ • x` onto `idemSubspace₂ H`. -/
def idemProj₂ : H →L[ℂ] H :=
  LinearMap.mkContinuous
    ({ toFun := fun x ↦ e₂ • x
       map_add' := fun x y ↦ smul_add e₂ x y
       map_smul' := fun c x ↦ (smul_comm c e₂ x).symm } : H →ₗ[ℂ] H)
    1 (fun x ↦ by simpa using norm_e₂_smul_le x)

/-- First complex Hilbert summand `H₁ = e₁ H`. -/
def idemSubspace₁ : Submodule ℂ H where
  carrier := { x : H | e₁ • x = x }
  add_mem' {x y} hx hy := by dsimp at *; rw [smul_add, hx, hy]
  zero_mem' := smul_zero e₁
  smul_mem' c {x} hx := by dsimp at *; rw [← smul_comm c e₁ x, hx]

/-- Second complex Hilbert summand `H₂ = e₂ H`. -/
def idemSubspace₂ : Submodule ℂ H where
  carrier := { x : H | e₂ • x = x }
  add_mem' {x y} hx hy := by dsimp at *; rw [smul_add, hx, hy]
  zero_mem' := smul_zero e₂
  smul_mem' c {x} hx := by dsimp at *; rw [← smul_comm c e₂ x, hx]

variable {H}

@[simp, grind =] theorem idemProj₁_apply (x : H) : idemProj₁ H x = e₁ • x := rfl
@[simp, grind =] theorem idemProj₂_apply (x : H) : idemProj₂ H x = e₂ • x := rfl
@[simp, grind =] theorem idemProj₁_comp_idemProj₁ : idemProj₁ H ∘L idemProj₁ H = idemProj₁ H := by
  ext x; simp [← smul_assoc]
@[simp, grind =] theorem idemProj₂_comp_idemProj₂ : idemProj₂ H ∘L idemProj₂ H = idemProj₂ H := by
  ext x; simp [← smul_assoc]
@[simp, grind =] theorem idemProj₁_comp_idemProj₂ : idemProj₁ H ∘L idemProj₂ H = 0 := by
  ext x; simp [← smul_assoc]
@[simp, grind =] theorem idemProj₂_comp_idemProj₁ : idemProj₂ H ∘L idemProj₁ H = 0 := by
  ext x; simp [← smul_assoc]
@[simp, grind =] theorem idemProj₁_add_idemProj₂ : idemProj₁ H + idemProj₂ H = 1 := by
  ext x; simp [← add_smul]

/-- Self-adjointness of `idemProj₁ H`. -/
theorem isSelfAdjoint_idemProj₁ : IsSelfAdjoint (idemProj₁ H) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  exact ((ContinuousLinearMap.eq_adjoint_iff (idemProj₁ H) (idemProj₁ H)).mpr
    fun x y ↦ by simpa using inner_e₁_left x y).symm

/-- Self-adjointness of `idemProj₂ H`. -/
theorem isSelfAdjoint_idemProj₂ : IsSelfAdjoint (idemProj₂ H) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  exact ((ContinuousLinearMap.eq_adjoint_iff (idemProj₂ H) (idemProj₂ H)).mpr
    fun x y ↦ by simpa using inner_e₂_left x y).symm

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
@[simp, grind =] theorem mem_idemSubspace₁_iff (x : H) : x ∈ idemSubspace₁ H ↔ e₁ • x = x := Iff.rfl
omit [CompleteSpace H] [BicomplexHilbertSpace H] in
@[simp, grind =] theorem mem_idemSubspace₂_iff (x : H) : x ∈ idemSubspace₂ H ↔ e₂ • x = x := Iff.rfl

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
/-- Membership in `idemSubspace₁ H` is equivalent to annihilation by `e₂`. -/
theorem mem_idemSubspace₁_iff_e₂_eq_zero (x : H) : x ∈ idemSubspace₁ H ↔ e₂ • x = 0 := by
  rw [mem_idemSubspace₁_iff]
  have hx : e₁ • x + e₂ • x = x := by rw [← add_smul, e₁_add_e₂, one_smul]
  exact ⟨fun h ↦ by calc e₂ • x = (e₁ • x + e₂ • x) - e₁ • x := by abel
    _ = 0 := by rw [hx, h, sub_self],
    fun h ↦ by calc e₁ • x = e₁ • x + e₂ • x := by rw [h, add_zero]
    _ = x := hx⟩

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
/-- Membership in `idemSubspace₂ H` is equivalent to annihilation by `e₁`. -/
theorem mem_idemSubspace₂_iff_e₁_eq_zero (x : H) : x ∈ idemSubspace₂ H ↔ e₁ • x = 0 := by
  rw [mem_idemSubspace₂_iff]
  have hx : e₁ • x + e₂ • x = x := by rw [← add_smul, e₁_add_e₂, one_smul]
  exact ⟨fun h ↦ by calc e₁ • x = (e₁ • x + e₂ • x) - e₂ • x := by abel
    _ = 0 := by rw [hx, h, sub_self],
    fun h ↦ by calc e₂ • x = e₁ • x + e₂ • x := by rw [h, zero_add]
    _ = x := hx⟩

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
/-- Every `e₁`-projected vector `e₁ • x` belongs to `idemSubspace₁ H`. -/
theorem e₁_smul_mem_idemSubspace₁ (x : H) : e₁ • x ∈ idemSubspace₁ H := by
  rw [mem_idemSubspace₁_iff, ← smul_assoc, smul_eq_mul, e₁_mul_self]

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
/-- Every `e₂`-projected vector `e₂ • x` belongs to `idemSubspace₂ H`. -/
theorem e₂_smul_mem_idemSubspace₂ (x : H) : e₂ • x ∈ idemSubspace₂ H := by
  rw [mem_idemSubspace₂_iff, ← smul_assoc, smul_eq_mul, e₂_mul_self]

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
/-- Elements of `idemSubspace₁ H` are annihilated by `e₂`. -/
theorem e₂_smul_eq_zero_of_mem_idemSubspace₁ {x : H} (hx : x ∈ idemSubspace₁ H) :
    e₂ • x = 0 := (mem_idemSubspace₁_iff_e₂_eq_zero x).mp hx

omit [CompleteSpace H] [BicomplexHilbertSpace H] in
/-- Elements of `idemSubspace₂ H` are annihilated by `e₁`. -/
theorem e₁_smul_eq_zero_of_mem_idemSubspace₂ {x : H} (hx : x ∈ idemSubspace₂ H) :
    e₁ • x = 0 := (mem_idemSubspace₂_iff_e₁_eq_zero x).mp hx

/-- `idemSubspace₁ H` is closed in `H`. -/
theorem isClosed_idemSubspace₁ : IsClosed (idemSubspace₁ H : Set H) := by
  have heq : (idemSubspace₁ H : Set H) = (idemProj₁ H - ContinuousLinearMap.id ℂ H) ⁻¹' {0} := by
    ext x; simp [sub_eq_zero]
  rw [heq]; exact isClosed_singleton.preimage (idemProj₁ H - ContinuousLinearMap.id ℂ H).continuous

/-- `idemSubspace₂ H` is closed in `H`. -/
theorem isClosed_idemSubspace₂ : IsClosed (idemSubspace₂ H : Set H) := by
  have heq : (idemSubspace₂ H : Set H) = (idemProj₂ H - ContinuousLinearMap.id ℂ H) ⁻¹' {0} := by
    ext x; simp [sub_eq_zero]
  rw [heq]; exact isClosed_singleton.preimage (idemProj₂ H - ContinuousLinearMap.id ℂ H).continuous

/-- Completeness of `idemSubspace₁ H`. -/
instance instCompleteSpaceIdemSubspace₁ : CompleteSpace (idemSubspace₁ H) :=
  isClosed_idemSubspace₁.completeSpace_coe

/-- Completeness of `idemSubspace₂ H`. -/
instance instCompleteSpaceIdemSubspace₂ : CompleteSpace (idemSubspace₂ H) :=
  isClosed_idemSubspace₂.completeSpace_coe

@[simp, grind =] theorem orthogonal_idemSubspace₁ : (idemSubspace₁ H)ᗮ = idemSubspace₂ H := by
  ext y; rw [Submodule.mem_orthogonal, mem_idemSubspace₂_iff]
  constructor
  · intro hy; have h0 : ⟪e₁ • y, y⟫_ℂ = 0 := hy (e₁ • y) (e₁_smul_mem_idemSubspace₁ y)
    have hnorm : ‖e₁ • y‖ ^ 2 = 0 := by
      have hsq : ⟪e₁ • y, e₁ • y⟫_ℂ = ⟪y, e₁ • y⟫_ℂ := by
        rw [inner_e₁_left, ← smul_assoc, smul_eq_mul, e₁_mul_self]
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), hsq, ← inner_conj_symm, h0, map_zero, map_zero]
    exact (mem_idemSubspace₂_iff_e₁_eq_zero y).mpr (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · intro hy u hu; rw [← (mem_idemSubspace₁_iff u).mp hu, ← hy, inner_e₁_e₂]
@[simp, grind =] theorem orthogonal_idemSubspace₂ : (idemSubspace₂ H)ᗮ = idemSubspace₁ H := by
  rw [← orthogonal_idemSubspace₁, Submodule.orthogonal_orthogonal]

@[simp, grind =] theorem starProjection_idemSubspace₁ (x : H) :
    ((idemSubspace₁ H).starProjection x : H) = e₁ • x := by
  symm; refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (e₁_smul_mem_idemSubspace₁ x)
    fun u hu ↦ ?_).symm
  have hx : x - e₁ • x = e₂ • x := by
    have hsum : e₁ • x + e₂ • x = x := by rw [← add_smul, e₁_add_e₂, one_smul]
    calc x - e₁ • x = (e₁ • x + e₂ • x) - e₁ • x := by rw [hsum]
      _ = e₂ • x := by abel
  rw [hx, ← (mem_idemSubspace₁_iff u).mp hu, inner_e₂_e₁]
@[simp, grind =] theorem starProjection_idemSubspace₂ (x : H) :
    ((idemSubspace₂ H).starProjection x : H) = e₂ • x := by
  symm; refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (e₂_smul_mem_idemSubspace₂ x)
    fun u hu ↦ ?_).symm
  have hx : x - e₂ • x = e₁ • x := by
    have hsum : e₁ • x + e₂ • x = x := by rw [← add_smul, e₁_add_e₂, one_smul]
    calc x - e₂ • x = (e₁ • x + e₂ • x) - e₂ • x := by rw [hsum]
      _ = e₁ • x := by abel
  rw [hx, ← (mem_idemSubspace₂_iff u).mp hu, inner_e₁_e₂]

/-- Complex inner product on `H₁ = e₁ H` induced by `idem₁ ∘ bcInner`. -/
def idemInner₁ (u v : idemSubspace₁ H) : ℂ := idem₁ (bcInner v.1 u.1)

/-- Complex inner product on `H₂ = e₂ H` induced by `idem₂ ∘ bcInner`. -/
def idemInner₂ (u v : idemSubspace₂ H) : ℂ := idem₂ (bcInner v.1 u.1)

/-- Complex Hilbert norm on `H₁ = e₁ H` induced by `idemInner₁`. -/
def idemNorm₁ (u : idemSubspace₁ H) : ℝ := Real.sqrt (idemInner₁ u u).re

/-- Complex Hilbert norm on `H₂ = e₂ H` induced by `idemInner₂`. -/
def idemNorm₂ (u : idemSubspace₂ H) : ℝ := Real.sqrt (idemInner₂ u u).re

/-- Definitional expansion of `idemNorm₁`. -/
theorem idemNorm₁_def (u : idemSubspace₁ H) :
    idemNorm₁ u = Real.sqrt (idem₁ (bcInner u.1 u.1)).re := rfl

/-- Definitional expansion of `idemNorm₂`. -/
theorem idemNorm₂_def (u : idemSubspace₂ H) :
    idemNorm₂ u = Real.sqrt (idem₂ (bcInner u.1 u.1)).re := rfl

/-- Scaling relation `idemInner₁ u v = 2 ⟪u, v⟫_ℂ`. -/
theorem idemInner₁_eq_two_mul_inner (u v : idemSubspace₁ H) : idemInner₁ u v = 2 * ⟪u, v⟫_ℂ := by
  change idem₁ (bcInner v.1 u.1) = 2 * ⟪u.1, v.1⟫_ℂ; rw [inner_eq_bcInner]
  have h0 : idem₂ (bcInner v.1 u.1) = 0 := by
    rw [← (mem_idemSubspace₁_iff v.1).mp v.2, bcInner_e₁_left, map_mul, idem₂_e₁, zero_mul]
  rw [h0, add_zero]; ring

/-- Scaling relation `idemInner₂ u v = 2 ⟪u, v⟫_ℂ`. -/
theorem idemInner₂_eq_two_mul_inner (u v : idemSubspace₂ H) : idemInner₂ u v = 2 * ⟪u, v⟫_ℂ := by
  change idem₂ (bcInner v.1 u.1) = 2 * ⟪u.1, v.1⟫_ℂ; rw [inner_eq_bcInner]
  have h0 : idem₁ (bcInner v.1 u.1) = 0 := by
    rw [← (mem_idemSubspace₂_iff v.1).mp v.2, bcInner_e₂_left, map_mul, idem₁_e₂, zero_mul]
  rw [h0, zero_add]; ring

/-- Scaling relation `idemNorm₁ u = √2 ‖u‖`. -/
theorem idemNorm₁_eq_sqrt_two_mul_norm (u : idemSubspace₁ H) :
    idemNorm₁ u = Real.sqrt 2 * ‖u‖ := by
  rw [idemNorm₁, idemInner₁_eq_two_mul_inner]
  have hre : (2 * ⟪u, u⟫_ℂ).re = 2 * ‖u‖ ^ 2 := by
    have h : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) u
    rw [show (2 : ℂ) * ⟪u, u⟫_ℂ = ((2 : ℝ) : ℂ) * ⟪u, u⟫_ℂ by norm_cast, Complex.re_ofReal_mul, ← h]
  rw [hre, Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg u)]

/-- Scaling relation `idemNorm₂ u = √2 ‖u‖`. -/
theorem idemNorm₂_eq_sqrt_two_mul_norm (u : idemSubspace₂ H) :
    idemNorm₂ u = Real.sqrt 2 * ‖u‖ := by
  rw [idemNorm₂, idemInner₂_eq_two_mul_inner]
  have hre : (2 * ⟪u, u⟫_ℂ).re = 2 * ‖u‖ ^ 2 := by
    have h : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) u
    rw [show (2 : ℂ) * ⟪u, u⟫_ℂ = ((2 : ℝ) : ℂ) * ⟪u, u⟫_ℂ by norm_cast, Complex.re_ofReal_mul, ← h]
  rw [hre, Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg u)]

/-- Euclidean norm identity `‖x‖ = (1 / √2) √(‖x₁‖_{H₁}² + ‖x₂‖_{H₂}²)` on a bicomplex Hilbert
space. -/
theorem norm_eq_one_div_sqrt_two_mul_sqrt (x : H) :
    ‖x‖ = (1 / Real.sqrt 2) * Real.sqrt
      (idemNorm₁ ⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ ^ 2 +
        idemNorm₂ ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ ^ 2) := by
  rw [idemNorm₁_eq_sqrt_two_mul_norm, idemNorm₂_eq_sqrt_two_mul_norm]
  have h1 : ‖(⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩ : idemSubspace₁ H)‖ = ‖e₁ • x‖ := rfl
  have h2 : ‖(⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩ : idemSubspace₂ H)‖ = ‖e₂ • x‖ := rfl
  rw [h1, h2, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← mul_add,
    ← norm_sq_eq_norm_e₁_sq_add_norm_e₂_sq x, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg x)]
  field_simp

variable (H) in
/-- Orthogonal `ℂ`-linear isometry splitting `H` as `WithLp 2 (H₁ × H₂)`. -/
def idemEquivProdL2 :
    H ≃ₗᵢ[ℂ] WithLp 2 (↥(idemSubspace₁ H) × ↥(idemSubspace₂ H)) where
  toFun x := WithLp.toLp 2 (⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩,
    ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩)
  invFun p := (p.fst : H) + (p.snd : H)
  left_inv x := by simp [← add_smul]
  right_inv p := by
    apply WithLp.ofLp_injective 2; ext
    · change e₁ • ((p.fst : H) + (p.snd : H)) = p.ofLp.1
      rw [smul_add, (mem_idemSubspace₁_iff p.fst.1).mp p.fst.2,
        e₁_smul_eq_zero_of_mem_idemSubspace₂ p.snd.2, add_zero]; rfl
    · change e₂ • ((p.fst : H) + (p.snd : H)) = p.ofLp.2
      rw [smul_add, e₂_smul_eq_zero_of_mem_idemSubspace₁ p.fst.2,
        (mem_idemSubspace₂_iff p.snd.1).mp p.snd.2, zero_add]; rfl
  map_add' x y := by apply WithLp.ofLp_injective 2; ext <;> simp [WithLp.ofLp_add, smul_add]
  map_smul' c x := by apply WithLp.ofLp_injective 2; ext <;> simp [WithLp.ofLp_smul, smul_comm c]
  norm_map' x := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    exact (norm_sq_eq_norm_e₁_sq_add_norm_e₂_sq x).symm

@[simp, grind =] theorem idemEquivProdL2_apply (x : H) :
    idemEquivProdL2 H x = WithLp.toLp 2 (⟨e₁ • x, e₁_smul_mem_idemSubspace₁ x⟩,
      ⟨e₂ • x, e₂_smul_mem_idemSubspace₂ x⟩) := rfl
@[simp, grind =] theorem idemEquivProdL2_symm_apply
    (p : WithLp 2 (↥(idemSubspace₁ H) × ↥(idemSubspace₂ H))) :
    (idemEquivProdL2 H).symm p = (p.fst : H) + (p.snd : H) := rfl

end IdemSubspaces

end BicomplexHilbert

/-! ### Self and Finite-Dimensional Canonical Models -/

section BaseCanonicalModels

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_norm_sq]

private lemma half_add_norm_sq_coe (a b : ℝ) :
    (1 / 2 : ℂ) * (((a ^ 2 : ℝ) : ℂ) + ((b ^ 2 : ℝ) : ℂ)) = (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) := by
  push_cast; ring

section BicomplexSelf

/-- Complex inner-product core on `BC` generating the Euclidean norm `bcEuclidNorm`. -/
@[instance_reducible]
def bcInnerCore : InnerProductSpace.Core ℂ BC where
  inner Z W := (1 / 2 : ℂ) * (star (idem₁ Z) * idem₁ W + star (idem₂ Z) * idem₂ W)
  conj_inner_symm Z W := by
    simp only [map_mul, map_add, map_div₀, map_one, map_ofNat]
    simp only [starRingEnd_apply, star_star]
    ring
  re_inner_nonneg Z := by
    rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, half_add_norm_sq_coe]
    change 0 ≤ (((‖idem₁ Z‖ ^ 2 + ‖idem₂ Z‖ ^ 2) / 2 : ℝ) : ℂ).re
    rw [Complex.ofReal_re]; positivity
  add_left Z₁ Z₂ W := by simp only [map_add, star_add]; ring
  smul_left Z W c := by simp only [map_smul, smul_eq_mul, star_mul, Complex.star_def]; ring
  definite Z hZ := by
    rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, half_add_norm_sq_coe,
      Complex.ofReal_eq_zero] at hZ
    have h1 : idem₁ Z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖idem₁ Z‖, sq_nonneg ‖idem₂ Z‖]))
    have h2 : idem₂ Z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖idem₁ Z‖, sq_nonneg ‖idem₂ Z‖]))
    apply bc_idem_ext <;> simp [h1, h2]

/-- Normed additive commutative group structure on `BC` from `bcInnerCore`. -/
scoped instance instNormedAddCommGroupBC : NormedAddCommGroup BC := bcInnerCore.toNormedAddCommGroup

/-- Complex inner product space structure on `BC` from `bcInnerCore`. -/
scoped instance instInnerProductSpaceBC : InnerProductSpace ℂ BC :=
  InnerProductSpace.ofCore bcInnerCore.toCore

/-- Real normed space structure on `BC` compatible with `ℂ`-scalar multiplication. -/
scoped instance instNormedSpaceRealBC : NormedSpace ℝ BC where
  norm_smul_le r Z := by rw [← Multicomplex.coe_smul r Z, norm_smul, Complex.norm_real]

/-- Explicit formula for the complex inner product `⟪Z, W⟫_ℂ` on `BC`. -/
@[scoped simp] theorem bc_inner_eq (Z W : BC) :
    ⟪Z, W⟫_ℂ = (1 / 2 : ℂ) * (star (idem₁ Z) * idem₁ W + star (idem₂ Z) * idem₂ W) := rfl

/-- Equality between the induced norm on `BC` and `bcEuclidNorm`. -/
@[scoped simp] theorem bc_norm_eq_bcEuclidNorm (Z : BC) : ‖Z‖ = bcEuclidNorm Z := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), bc_inner_eq, bcEuclidNorm]; congr 1
  rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, half_add_norm_sq_coe]
  change (((‖idem₁ Z‖ ^ 2 + ‖idem₂ Z‖ ^ 2) / 2 : ℝ) : ℂ).re = _
  rw [Complex.ofReal_re]; ring

/-- Completeness of `BC` as a finite-dimensional complex inner product space. -/
scoped instance instCompleteSpaceBC : CompleteSpace BC := by
  have : Module.Finite ℂ BC := Module.Finite.of_basis (Multicomplex.canonBasis 1)
  exact FiniteDimensional.completeSpace ℂ BC

/-- Bicomplex inner product module instance on `BC` via `bcInner Z W = Z * starConj W`. -/
instance instBicomplexInnerProductModuleBC : BicomplexInnerProductModule BC where
  bcInner Z W := Z * starConj W
  bcInner_add_right Z W₁ W₂ := by simp [map_add, mul_add]
  bcInner_smul_left α Z W := by simp [smul_eq_mul, mul_assoc]
  bcInner_symm Z W := by simp [map_mul, mul_comm]
  bcInner_self_nonneg Z := by
    have hm : Z * starConj Z ∈ hypSubalgebra := by
      rw [Multicomplex.mem_multiperplex_iff]
      change starConj (Z * starConj Z) = Z * starConj Z; simp [mul_comm]
    have hp1 : hypIdem₁ ⟨Z * starConj Z, hm⟩ = ‖idem₁ Z‖ ^ 2 := by
      apply Complex.ofReal_injective; rw [← idem₁_hyp_coe]
      change idem₁ (Z * starConj Z) = _; rw [map_mul, idem₁_starConj, mul_star_self_eq_norm_sq]
    have hp2 : hypIdem₂ ⟨Z * starConj Z, hm⟩ = ‖idem₂ Z‖ ^ 2 := by
      apply Complex.ofReal_injective; rw [← idem₂_hyp_coe]
      change idem₂ (Z * starConj Z) = _; rw [map_mul, idem₂_starConj, mul_star_self_eq_norm_sq]
    rw [hyp_nonneg_iff, hp1, hp2]; exact ⟨sq_nonneg _, sq_nonneg _⟩
  bcInner_self_eq_zero_iff Z := by
    constructor
    · intro h
      have h1 : ‖idem₁ Z‖ ^ 2 = 0 := by
        have hz := congrArg (fun W ↦ (idem₁ W).re) h
        rw [map_mul, idem₁_starConj, mul_star_self_eq_norm_sq, Complex.ofReal_re, map_zero,
          Complex.zero_re] at hz; exact hz
      have h2 : ‖idem₂ Z‖ ^ 2 = 0 := by
        have hz := congrArg (fun W ↦ (idem₂ W).re) h
        rw [map_mul, idem₂_starConj, mul_star_self_eq_norm_sq, Complex.ofReal_re, map_zero,
          Complex.zero_re] at hz; exact hz
      apply bc_idem_ext <;> simp [norm_eq_zero.mp (sq_eq_zero_iff.mp h1),
        norm_eq_zero.mp (sq_eq_zero_iff.mp h2)]
    · rintro rfl; simp

/-- Bicomplex Hilbert space instance on `BC`. -/
instance instBicomplexHilbertSpaceBC : BicomplexHilbertSpace BC where
  inner_eq_bcInner Z W := by
    change (1 / 2 : ℂ) * (star (idem₁ Z) * idem₁ W + star (idem₂ Z) * idem₂ W) =
      (1 / 2 : ℂ) * (idem₁ (W * starConj Z) + idem₂ (W * starConj Z))
    simp [mul_comm]

@[simp, grind =] theorem bcInner_BC_apply (Z W : BC) : bcInner Z W = Z * starConj W := rfl

end BicomplexSelf

section FiniteDimensionModels

variable {d : ℕ}

/-- Standard bicomplex inner product module structure on `Fin d → BC`. -/
instance instBicomplexInnerProductModulePi : BicomplexInnerProductModule (Fin d → BC) where
  bcInner x y := ∑ i : Fin d, x i * starConj (y i)
  bcInner_add_right x y z := by simp [map_add, mul_add, Finset.sum_add_distrib]
  bcInner_smul_left α x y := by simp [Finset.mul_sum, mul_assoc]
  bcInner_symm x y := by simp [map_sum, map_mul, mul_comm]
  bcInner_self_nonneg x := by
    have hm : (∑ i : Fin d, x i * starConj (x i)) ∈ hypSubalgebra := by
      rw [Multicomplex.mem_multiperplex_iff]
      change starConj (∑ i : Fin d, x i * starConj (x i)) = _
      simp [map_sum, map_mul, mul_comm]
    have hp1 : hypIdem₁ ⟨∑ i : Fin d, x i * starConj (x i), hm⟩ =
        ∑ i : Fin d, ‖idem₁ (x i)‖ ^ 2 := by
      apply Complex.ofReal_injective; rw [← idem₁_hyp_coe, Complex.ofReal_sum]
      change idem₁ (∑ i : Fin d, x i * starConj (x i)) = _; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, idem₁_starConj, mul_star_self_eq_norm_sq]
    have hp2 : hypIdem₂ ⟨∑ i : Fin d, x i * starConj (x i), hm⟩ =
        ∑ i : Fin d, ‖idem₂ (x i)‖ ^ 2 := by
      apply Complex.ofReal_injective; rw [← idem₂_hyp_coe, Complex.ofReal_sum]
      change idem₂ (∑ i : Fin d, x i * starConj (x i)) = _; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, idem₂_starConj, mul_star_self_eq_norm_sq]
    rw [hyp_nonneg_iff, hp1, hp2]
    exact ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
  bcInner_self_eq_zero_iff x := by
    constructor
    · intro h
      have h1 : (∑ i : Fin d, ‖idem₁ (x i)‖ ^ 2) = 0 := by
        have hz := congrArg (fun W ↦ (idem₁ W).re) h
        change (idem₁ (∑ i : Fin d, x i * starConj (x i))).re = (idem₁ 0).re at hz
        rw [map_sum, show (∑ i : Fin d, idem₁ (x i * starConj (x i))) =
          ∑ i : Fin d, ((‖idem₁ (x i)‖ ^ 2 : ℝ) : ℂ) from Finset.sum_congr rfl fun i _ ↦ by
            rw [map_mul, idem₁_starConj, mul_star_self_eq_norm_sq],
          ← Complex.ofReal_sum, Complex.ofReal_re, map_zero, Complex.zero_re] at hz
        exact hz
      have h2 : (∑ i : Fin d, ‖idem₂ (x i)‖ ^ 2) = 0 := by
        have hz := congrArg (fun W ↦ (idem₂ W).re) h
        change (idem₂ (∑ i : Fin d, x i * starConj (x i))).re = (idem₂ 0).re at hz
        rw [map_sum, show (∑ i : Fin d, idem₂ (x i * starConj (x i))) =
          ∑ i : Fin d, ((‖idem₂ (x i)‖ ^ 2 : ℝ) : ℂ) from Finset.sum_congr rfl fun i _ ↦ by
            rw [map_mul, idem₂_starConj, mul_star_self_eq_norm_sq],
          ← Complex.ofReal_sum, Complex.ofReal_re, map_zero, Complex.zero_re] at hz
        exact hz
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h1 h2
      funext i; apply bc_idem_ext <;> simp [norm_eq_zero.mp (sq_eq_zero_iff.mp
        (h1 i (Finset.mem_univ i))), norm_eq_zero.mp (sq_eq_zero_iff.mp (h2 i (Finset.mem_univ i)))]
    · rintro rfl; simp

/-- Bicomplex Hilbert space structure on finite Euclidean coordinate space `WithLp 2 (Fin d → BC)`.
-/
instance instBicomplexHilbertSpacePiLp : BicomplexHilbertSpace (WithLp 2 (Fin d → BC)) where
  bcInner x y := bcInner (WithLp.ofLp x) (WithLp.ofLp y)
  bcInner_add_right x y z := bcInner_add_right (WithLp.ofLp x) (WithLp.ofLp y) (WithLp.ofLp z)
  bcInner_smul_left α x y := bcInner_smul_left α (WithLp.ofLp x) (WithLp.ofLp y)
  bcInner_symm x y := bcInner_symm (WithLp.ofLp x) (WithLp.ofLp y)
  bcInner_self_nonneg x := bcInner_self_nonneg (WithLp.ofLp x)
  bcInner_self_eq_zero_iff x := by
    rw [bcInner_self_eq_zero_iff (WithLp.ofLp x), ← WithLp.ofLp_zero (p := 2) (V := Fin d → BC)]
    exact (WithLp.ofLp_injective 2).eq_iff
  inner_eq_bcInner x y := by
    rw [PiLp.inner_apply]
    change ∑ i : Fin d, ⟪x.ofLp i, y.ofLp i⟫_ℂ =
      (1 / 2 : ℂ) * (idem₁ (∑ i : Fin d, y.ofLp i * starConj (x.ofLp i)) +
        idem₂ (∑ i : Fin d, y.ofLp i * starConj (x.ofLp i)))
    simp only [bc_inner_eq, map_sum, map_mul, idem₁_starConj, idem₂_starConj,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

@[simp, grind =] theorem bcInner_piLp_apply (x y : WithLp 2 (Fin d → BC)) :
    bcInner x y = ∑ i : Fin d, x i * starConj (y i) := rfl

end FiniteDimensionModels

end BaseCanonicalModels

end Papers.arxiv_2409_09038
