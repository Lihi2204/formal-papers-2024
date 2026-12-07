module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Harrison, Clare Pruss, "Circulant
   graphs as an example of discrete quantum unique ergodicity", arXiv:2411.09028 (v2),
   https://arxiv.org/abs/2411.09028. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09028.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Complex Fourier Eigenbases and Discrete Quantum Unique Ergodicity for Circulant Graphs

This module constructs the normalized complex discrete Fourier orthonormal basis on
`EuclideanSpace ℂ (Fin n)` and proves Proposition 1 of Harrison
and Pruss: every family of circulant graphs `{C_n(a_n)}_{n ∈ 𝒜}` admits a family of complex
orthonormal adjacency eigenbases exhibiting discrete quantum unique ergodicity (DQUE), with exact
vertex probability mass `|S| / n` for every eigenvector and every vertex subset `S`. All results
use only standard Lean axioms.

## Main declarations

- `complexFourierOmega`, `isPrimitiveRoot_complexFourierOmega`: primitive `n`-th root of unity
  `ω = exp (2πi / n)`.
- `complexFourierVec`, `complexFourierBasis`, `norm_complexFourierBasis_entry`: normalized
  complex Fourier orthonormal basis `{v_0, ..., v_{n-1}}` with `‖v_j(r)‖^2 = 1 / n`.
- `circulantComplexEigenvalue`, `adjMatrix_circulantGraphFin_mulVec_complexFourierBasis`,
  `isAdjEigenbasis_complex_circulant`, `lapMatrix_circulantGraphFin_mulVec_complexFourierBasis`:
  complex Fourier eigenvector equations for adjacency and Laplacian matrices of circulant graphs.
- `circulantComplexEigenvalue_eq_sum_omega`, `circulantComplexEigenvalue_eq_sum_cos`,
  `lapMatrix_circulantGraphFin_mulVec_complexFourierBasis_eq_sum_cos`,
  `circulantComplexEigenvalue_im_eq_zero`: explicit root-of-unity and real cosine sum formulas for
  circulant adjacency and Laplacian eigenvalues under `IsRegularCirculantGenerators`.
- `quantumVertexMass_complexFourierBasis`, `quantumMeasure_complexFourierBasis_apply_finset`,
  `basisFamilyExhibitsDQUE_complexFourierBasis`, `prop_circulant_dque`,
  `prop_circulant_dque_laplacian`, `prop_circulant_dque_eigenvalue_witness`: exact
  equidistribution and Proposition 1 (`DQUE`), together with concrete and infinite-family
  non-vacuity witnesses.

## Source correspondence

- `LMPdraft1.tex` (`arXiv:2411.09028v2`):
  - Section 1 (`\label{prop: Circulant DQUE}`, lines 172-180) and Section 4 (lines 372-380):
    `complexFourierVec`, `complexFourierBasis`, `isAdjEigenbasis_complex_circulant`,
    `quantumVertexMass_complexFourierBasis`, `prop_circulant_dque`.
  - Section 2 (line 255) and Section 3 (lines 261-265):
    `lapMatrix_circulantGraphFin_mulVec_complexFourierBasis`,
    `lapMatrix_circulantGraphFin_mulVec_complexFourierBasis_eq_sum_cos`,
    `circulantComplexEigenvalue_eq_sum_omega`, `circulantComplexEigenvalue_eq_sum_cos`.

## Formalization notes

None in this module; see `Papers/arxiv_2411_09028/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2411_09028

open Finset Function MeasureTheory PaperLib
open scoped BigOperators ENNReal InnerProductSpace Matrix

/-! ### 1. Primitive Roots and Normalized Complex Fourier Basis -/

section ComplexFourierBasis

/-- The standard primitive `n`-th root of unity `ω = exp (2πi / n)` in `ℂ`. -/
noncomputable def complexFourierOmega (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

/-- Definitional expansion of `complexFourierOmega`. -/
theorem complexFourierOmega_def (n : ℕ) :
    complexFourierOmega n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := by
  rfl

/-- For `n ≠ 0`, `complexFourierOmega n` is a primitive `n`-th root of unity. -/
theorem isPrimitiveRoot_complexFourierOmega {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (complexFourierOmega n) n :=
  Complex.isPrimitiveRoot_exp n hn

/-- For every `n : ℕ`, `(complexFourierOmega n) ^ n = 1`. -/
theorem complexFourierOmega_pow_eq_one (n : ℕ) : (complexFourierOmega n) ^ n = 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  · exact (isPrimitiveRoot_complexFourierOmega hn).pow_eq_one

/-- `complexFourierOmega n` lies on the unit circle (`‖ω‖ = 1`). -/
@[simp]
theorem norm_complexFourierOmega (n : ℕ) : ‖complexFourierOmega n‖ = 1 := by
  rw [complexFourierOmega_def, show (2 * Real.pi * Complex.I / (n : ℂ)) =
      (((2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi / (n : ℝ))

/-- `complexFourierOmega n` is nonzero. -/
theorem complexFourierOmega_ne_zero (n : ℕ) : complexFourierOmega n ≠ 0 := by
  rw [complexFourierOmega_def]
  exact Complex.exp_ne_zero _

/-- `star (complexFourierOmega n) * complexFourierOmega n = 1`. -/
theorem star_complexFourierOmega_mul_self (n : ℕ) :
    star (complexFourierOmega n) * complexFourierOmega n = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_complexFourierOmega]
  simp

/-- `starRingEnd ℂ (complexFourierOmega n) * complexFourierOmega n = 1`. -/
@[simp]
theorem starRingEnd_complexFourierOmega_mul_self (n : ℕ) :
    starRingEnd ℂ (complexFourierOmega n) * complexFourierOmega n = 1 := by
  rw [← Complex.star_def, star_complexFourierOmega_mul_self]

/-- Integer power identity for `complexFourierOmega n`. -/
theorem complexFourierOmega_zpow (n : ℕ) (k : ℤ) :
    (complexFourierOmega n) ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  rw [complexFourierOmega_def, ← Complex.exp_int_mul]
  congr 1
  ring

/-- The normalized `j`-th complex discrete Fourier vector
`v_j = n⁻¹/² (1, ω^j, ω^{2j}, ..., ω^{(n-1)j})` in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def complexFourierVec (n : ℕ) (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun r : Fin n ↦
    ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * Matrix.fourierMode (complexFourierOmega n) j r

/-- Definitional expansion of `complexFourierVec`. -/
theorem complexFourierVec_def (n : ℕ) (j : Fin n) :
    complexFourierVec n j = WithLp.toLp 2 fun r : Fin n ↦
      ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * Matrix.fourierMode (complexFourierOmega n) j r := by
  rfl

/-- Coordinate evaluation of `complexFourierVec`. -/
@[simp, grind =]
theorem complexFourierVec_apply (n : ℕ) (j r : Fin n) :
    complexFourierVec n j r =
      ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * Matrix.fourierMode (complexFourierOmega n) j r := by
  rfl

/-- Function coercion of `complexFourierVec n j` as scalar multiple of `Matrix.fourierMode`. -/
theorem coe_complexFourierVec (n : ℕ) (j : Fin n) :
    ⇑(complexFourierVec n j) =
      ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) • Matrix.fourierMode (complexFourierOmega n) j := by
  ext r
  simp [complexFourierVec_apply, Pi.smul_apply, smul_eq_mul]

/-- Squared modulus of each entry of `complexFourierVec n j` equals `1 / n`. -/
theorem norm_complexFourierVec_entry (n : ℕ) (j r : Fin n) :
    ‖complexFourierVec n j r‖ ^ 2 = (1 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr j.pos
  rw [complexFourierVec_apply, Matrix.fourierMode_apply, norm_mul, Complex.norm_real, norm_pow,
    norm_complexFourierOmega, one_pow, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), one_div, inv_pow, Real.sq_sqrt hn_pos.le, one_div]

private lemma star_complexFourierOmega_pow_mul_self (n m : ℕ) :
    star ((complexFourierOmega n) ^ m) * (complexFourierOmega n) ^ m = 1 := by
  rw [star_pow, ← mul_pow, star_complexFourierOmega_mul_self, one_pow]

/-- The normalized complex Fourier vectors `complexFourierVec n` form an orthonormal family in
`EuclideanSpace ℂ (Fin n)`. -/
theorem orthonormal_complexFourierVec (n : ℕ) : Orthonormal ℂ (complexFourierVec n) := by
  rw [orthonormal_iff_ite]
  intro j k
  have hn_pos : 0 < n := j.pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hnC_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hω : IsPrimitiveRoot (complexFourierOmega n) n :=
    isPrimitiveRoot_complexFourierOmega hn_pos.ne'
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ r : Fin n, complexFourierVec n k r * star (complexFourierVec n j r)) =
    if j = k then 1 else 0
  have hscale : ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      star ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) = ((1 / (n : ℝ) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [one_div_mul_one_div, Real.mul_self_sqrt hnR_pos.le, one_div]
  have hsummand : ∀ r : Fin n,
      complexFourierVec n k r * star (complexFourierVec n j r) =
        ((1 / (n : ℝ) : ℝ) : ℂ) *
          ((complexFourierOmega n) ^ (k : ℕ) *
            star ((complexFourierOmega n) ^ (j : ℕ))) ^ (r : ℕ) := by
    intro r
    simp only [complexFourierVec_apply, Matrix.fourierMode_apply, star_mul]
    have hpow_k : (complexFourierOmega n) ^ ((r : ℕ) * (k : ℕ)) =
        ((complexFourierOmega n) ^ (k : ℕ)) ^ (r : ℕ) := by
      rw [mul_comm, pow_mul]
    have hpow_j : star ((complexFourierOmega n) ^ ((r : ℕ) * (j : ℕ))) =
        (star ((complexFourierOmega n) ^ (j : ℕ))) ^ (r : ℕ) := by
      rw [mul_comm, pow_mul, star_pow]
    rw [hpow_k, hpow_j]
    calc (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((complexFourierOmega n) ^ (k : ℕ)) ^ (r : ℕ)) *
          ((star ((complexFourierOmega n) ^ (j : ℕ))) ^ (r : ℕ) *
            star ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ))
        = (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * star ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ)) *
            (((complexFourierOmega n) ^ (k : ℕ)) ^ (r : ℕ) *
              (star ((complexFourierOmega n) ^ (j : ℕ))) ^ (r : ℕ)) := by ring
      _ = ((1 / (n : ℝ) : ℝ) : ℂ) *
            ((complexFourierOmega n) ^ (k : ℕ) *
              star ((complexFourierOmega n) ^ (j : ℕ))) ^ (r : ℕ) := by
            rw [hscale, mul_pow]
  simp_rw [hsummand, ← Finset.mul_sum]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hmul1 :
        (complexFourierOmega n) ^ (j : ℕ) * star ((complexFourierOmega n) ^ (j : ℕ)) = 1 := by
      rw [mul_comm, star_complexFourierOmega_pow_mul_self]
    simp only [hmul1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    push_cast
    exact one_div_mul_cancel hnC_ne
  · simp only [ite_eq_right hjk]
    let z : ℂ := (complexFourierOmega n) ^ (k : ℕ) * star ((complexFourierOmega n) ^ (j : ℕ))
    have hstar_pow : (star ((complexFourierOmega n) ^ (j : ℕ))) ^ n = 1 := by
      rw [← star_pow, ← pow_mul, mul_comm (j : ℕ) n, pow_mul, complexFourierOmega_pow_eq_one,
        one_pow, star_one]
    have hz_pow : z ^ n = 1 := by
      dsimp [z]
      rw [mul_pow, ← pow_mul, mul_comm (k : ℕ) n, pow_mul, complexFourierOmega_pow_eq_one,
        one_pow, one_mul, ← Complex.star_def, hstar_pow]
    have hz_ne : z ≠ 1 := by
      intro hz1
      have hmul :
          ((complexFourierOmega n) ^ (k : ℕ) * star ((complexFourierOmega n) ^ (j : ℕ))) *
            (complexFourierOmega n) ^ (j : ℕ) = (complexFourierOmega n) ^ (j : ℕ) := by
        change z * (complexFourierOmega n) ^ (j : ℕ) = (complexFourierOmega n) ^ (j : ℕ)
        rw [hz1, one_mul]
      rw [mul_assoc, star_complexFourierOmega_pow_mul_self, mul_one] at hmul
      exact hjk (Fin.ext (hω.pow_inj k.isLt j.isLt hmul).symm)
    have hsum0 : ∑ r : Fin n, z ^ (r : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ z ^ r), geom_sum_eq hz_ne, hz_pow, sub_self,
        zero_div]
    change ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ r : Fin n, z ^ (r : ℕ) = 0
    rw [hsum0, mul_zero]

/-- The complex discrete Fourier orthonormal basis `{v_0, ..., v_{n-1}}` of
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def complexFourierBasis (n : ℕ) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  OrthonormalBasis.mk (orthonormal_complexFourierVec n)
    ((orthonormal_complexFourierVec n).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp)).ge

/-- Evaluation of `complexFourierBasis n` at index `j : Fin n`. -/
@[simp, grind =]
theorem complexFourierBasis_apply (n : ℕ) (j : Fin n) :
    complexFourierBasis n j = complexFourierVec n j := by
  dsimp [complexFourierBasis]
  rw [OrthonormalBasis.coe_mk]

/-- Function coercion of `complexFourierBasis n j` as scalar multiple of `Matrix.fourierMode`. -/
theorem coe_complexFourierBasis (n : ℕ) (j : Fin n) :
    ⇑(complexFourierBasis n j) =
      ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) • Matrix.fourierMode (complexFourierOmega n) j := by
  rw [complexFourierBasis_apply, coe_complexFourierVec]

/-- Squared modulus of every entry of every basis vector `complexFourierBasis n j` equals
`1 / n`. -/
theorem norm_complexFourierBasis_entry (n : ℕ) (j r : Fin n) :
    ‖complexFourierBasis n j r‖ ^ 2 = (1 : ℝ) / (n : ℝ) := by
  rw [complexFourierBasis_apply, norm_complexFourierVec_entry]

end ComplexFourierBasis

/-! ### 2. Circulant Adjacency and Laplacian Eigenbasis & Eigenvalues -/

section CirculantEigenbasis

/-- The `j`-th complex circulant adjacency eigenvalue of `circulantGraphFin n a`. -/
noncomputable def circulantComplexEigenvalue (n : ℕ) [NeZero n] {m : ℕ} (a : Fin m → ℕ)
    (j : Fin n) : ℂ :=
  Matrix.circulantEigenvalue (circulantAdjGen ℂ n a) (complexFourierOmega n) j

/-- Definitional expansion of `circulantComplexEigenvalue`. -/
theorem circulantComplexEigenvalue_def (n : ℕ) [NeZero n] {m : ℕ} (a : Fin m → ℕ) (j : Fin n) :
    circulantComplexEigenvalue n a j =
      Matrix.circulantEigenvalue (circulantAdjGen ℂ n a) (complexFourierOmega n) j := by
  rfl

/-- Every `circulantComplexEigenvalue n a j` has zero imaginary part (since the adjacency matrix
is real symmetric). -/
theorem circulantComplexEigenvalue_im_eq_zero (n : ℕ) [NeZero n] {m : ℕ} (a : Fin m → ℕ)
    (j : Fin n) : (circulantComplexEigenvalue n a j).im = 0 := by
  have hsymm : (Matrix.circulant (circulantAdjGen ℝ n a)).IsSymm := by
    rw [← adjMatrix_circulantGraphFin_eq_circulant ℝ n a]
    exact isSymm_adjMatrix_circulantGraphFin ℝ n a
  have hcast : circulantAdjGen ℂ n a = fun r ↦ (circulantAdjGen ℝ n a r : ℂ) := by
    ext r
    simp only [circulantAdjGen_def]
    split_ifs <;> simp
  rw [circulantComplexEigenvalue_def, hcast]
  exact Matrix.circulantEigenvalue_im_eq_zero_of_isPrimitiveRoot _ hsymm
    (isPrimitiveRoot_complexFourierOmega (NeZero.ne n)) j

/-- Explicit eigenvector equation for `(circulantGraphFin n a).adjMatrix ℂ` on
`complexFourierBasis n j`. -/
theorem adjMatrix_circulantGraphFin_mulVec_complexFourierBasis (n : ℕ) [NeZero n] {m : ℕ}
    (a : Fin m → ℕ) (j : Fin n) :
    (circulantGraphFin n a).adjMatrix ℂ *ᵥ ⇑(complexFourierBasis n j) =
      circulantComplexEigenvalue n a j • ⇑(complexFourierBasis n j) := by
  rw [adjMatrix_circulantGraphFin_eq_circulant ℂ n a, coe_complexFourierBasis,
    Matrix.mulVec_smul,
    Matrix.circulant_mulVec_fourierMode _ (complexFourierOmega_pow_eq_one n) j,
    smul_comm, ← circulantComplexEigenvalue_def]

/-- `complexFourierBasis n` is a complex orthonormal eigenbasis of
`(circulantGraphFin n a).adjMatrix ℂ` for every circulant graph `circulantGraphFin n a`. -/
theorem isAdjEigenbasis_complex_circulant (n : ℕ) [NeZero n] {m : ℕ} (a : Fin m → ℕ) :
    IsAdjEigenbasis ℂ (circulantGraphFin n a) (complexFourierBasis n) := by
  rw [isAdjEigenbasis_iff]
  exact fun j ↦ ⟨circulantComplexEigenvalue n a j,
    adjMatrix_circulantGraphFin_mulVec_complexFourierBasis n a j⟩

/-- For regular circulant generators `IsRegularCirculantGenerators n a`, `complexFourierBasis n j`
is an eigenvector of the graph Laplacian `L = 2m I - A` with eigenvalue
`2m - circulantComplexEigenvalue n a j`. -/
theorem lapMatrix_circulantGraphFin_mulVec_complexFourierBasis (n : ℕ) [NeZero n] {m : ℕ}
    {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) (j : Fin n) :
    (circulantGraphFin n a).lapMatrix ℂ *ᵥ ⇑(complexFourierBasis n j) =
      (((2 * m : ℕ) : ℂ) - circulantComplexEigenvalue n a j) • ⇑(complexFourierBasis n j) :=
  lapMatrix_mulVec_of_adjMatrix_mulVec (circulantGraphFin n a)
    (circulantGraphFin_isRegularOfDegree ha)
    (adjMatrix_circulantGraphFin_mulVec_complexFourierBasis n a j)

private lemma circulantAdjGen_neg_eq (R : Type*) [Zero R] [One R] (n : ℕ) [NeZero n] {m : ℕ}
    (a : Fin m → ℕ) (r : Fin n) : circulantAdjGen R n a (-r) = circulantAdjGen R n a r := by
  rw [circulantAdjGen_def, circulantAdjGen_def]
  dsimp only
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    apply h2
    rcases h1 with ⟨h0, k, hk | hk⟩
    · exact ⟨neg_ne_zero.mp h0, k, Or.inr hk⟩
    · rw [neg_neg] at hk
      exact ⟨neg_ne_zero.mp h0, k, Or.inl hk⟩
  · exfalso
    apply h1
    rcases h3 with ⟨h0, k, hk | hk⟩
    · exact ⟨neg_ne_zero.mpr h0, k, Or.inr (by rw [neg_neg]; exact hk)⟩
    · exact ⟨neg_ne_zero.mpr h0, k, Or.inl hk⟩
  · rfl

private lemma ofNat_fin_val_eq_of_regular {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (k : Fin m) :
    (Fin.ofNat n (a k) : ℕ) = a k := by
  obtain ⟨_, ha_bnd⟩ := (isRegularCirculantGenerators_iff n a).mp ha
  have hk : a k < n := by have := (ha_bnd k).2; omega
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hk]

private lemma ofNat_fin_inj_of_regular {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) :
    Function.Injective (fun k : Fin m ↦ Fin.ofNat n (a k)) := by
  obtain ⟨ha_mono, _⟩ := (isRegularCirculantGenerators_iff n a).mp ha
  intro i j hij
  have hval := congrArg Fin.val hij
  rw [ofNat_fin_val_eq_of_regular ha i, ofNat_fin_val_eq_of_regular ha j] at hval
  exact ha_mono.injective hval

private lemma neg_ofNat_fin_inj_of_regular {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) :
    Function.Injective (fun k : Fin m ↦ -Fin.ofNat n (a k)) :=
  fun _ _ h ↦ ofNat_fin_inj_of_regular ha (neg_inj.mp h)

private lemma disjoint_ofNat_neg_ofNat_of_regular {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) :
    Disjoint (Finset.univ.image fun k : Fin m ↦ Fin.ofNat n (a k))
      (Finset.univ.image fun k : Fin m ↦ -Fin.ofNat n (a k)) := by
  obtain ⟨_, ha_bnd⟩ := (isRegularCirculantGenerators_iff n a).mp ha
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hr1 hr2
  obtain ⟨i, rfl⟩ := hr1
  obtain ⟨j, hj⟩ := hr2
  have hsum : Fin.ofNat n (a i) + Fin.ofNat n (a j) = 0 := by
    rw [← hj]
    exact neg_add_cancel (Fin.ofNat n (a j))
  have hval := congrArg Fin.val hsum
  rw [Fin.val_add, Fin.val_zero, ofNat_fin_val_eq_of_regular ha i,
    ofNat_fin_val_eq_of_regular ha j] at hval
  have hi1 : 1 ≤ a i := (ha_bnd i).1
  have hi2 : 2 * a i < n := (ha_bnd i).2
  have hj1 : 1 ≤ a j := (ha_bnd j).1
  have hj2 : 2 * a j < n := (ha_bnd j).2
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma ofNat_fin_ne_zero_of_regular {n m : ℕ} [NeZero n] {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (k : Fin m) : Fin.ofNat n (a k) ≠ 0 := by
  obtain ⟨_, ha_bnd⟩ := (isRegularCirculantGenerators_iff n a).mp ha
  intro h0
  have hval := congrArg Fin.val h0
  rw [ofNat_fin_val_eq_of_regular ha k, Fin.val_zero] at hval
  have hk1 : 1 ≤ a k := (ha_bnd k).1
  omega

/-- Root-of-unity sum formula for the eigenvalues of a `2m`-regular circulant graph:
`λ_j = ∑ k, (ω ^ (a_k * j) + ω ^ (-(a_k * j)))`. -/
theorem circulantComplexEigenvalue_eq_sum_omega (n : ℕ) [NeZero n] {m : ℕ} {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (j : Fin n) :
    circulantComplexEigenvalue n a j =
      ∑ k : Fin m,
        ((complexFourierOmega n) ^ ((a k : ℤ) * (j : ℤ)) +
          (complexFourierOmega n) ^ (-((a k : ℤ) * (j : ℤ)))) := by
  classical
  let ω := complexFourierOmega n
  let f₁ : Fin m → Fin n := fun k ↦ Fin.ofNat n (a k)
  let f₂ : Fin m → Fin n := fun k ↦ -Fin.ofNat n (a k)
  let S₁ : Finset (Fin n) := Finset.univ.image f₁
  let S₂ : Finset (Fin n) := Finset.univ.image f₂
  have hmem : ∀ r : Fin n,
      (r ≠ 0 ∧ ∃ k : Fin m, r = Fin.ofNat n (a k) ∨ -r = Fin.ofNat n (a k)) ↔
        r ∈ S₁ ∪ S₂ := by
    intro r
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, f₁, f₂]
    constructor
    · rintro ⟨_, k, rfl | hneg⟩
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨k, (neg_eq_iff_eq_neg.mp hneg).symm⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨ofNat_fin_ne_zero_of_regular ha k, k, Or.inl rfl⟩
      · exact ⟨neg_ne_zero.mpr (ofNat_fin_ne_zero_of_regular ha k), k, Or.inr (neg_neg _)⟩
  rw [circulantComplexEigenvalue_def, Matrix.circulantEigenvalue_def]
  have hterm : ∀ r : Fin n,
      circulantAdjGen ℂ n a (-r) * ω ^ ((r : ℕ) * (j : ℕ)) =
        if r ∈ S₁ ∪ S₂ then ω ^ ((r : ℕ) * (j : ℕ)) else 0 := by
    intro r
    rw [circulantAdjGen_neg_eq, circulantAdjGen_def]
    dsimp only
    split_ifs with h1 h2 h3
    · exact one_mul _
    · exact absurd ((hmem r).mp h1) h2
    · exact absurd ((hmem r).mpr h3) h1
    · exact zero_mul _
  change (∑ r : Fin n, circulantAdjGen ℂ n a (-r) * ω ^ ((r : ℕ) * (j : ℕ))) = _
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_union (disjoint_ofNat_neg_ofNat_of_regular ha),
    Finset.sum_image (fun x _ y _ h ↦ ofNat_fin_inj_of_regular ha h),
    Finset.sum_image (fun x _ y _ h ↦ neg_ofNat_fin_inj_of_regular ha h),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ω ^ ((f₁ k : ℕ) * (j : ℕ)) = ω ^ ((a k : ℤ) * (j : ℤ)) := by
    rw [ofNat_fin_val_eq_of_regular ha k, ← zpow_natCast ω (a k * (j : ℕ)), Int.natCast_mul]
  have h2 : ω ^ ((f₂ k : ℕ) * (j : ℕ)) = ω ^ (-((a k : ℤ) * (j : ℤ))) := by
    have hsum0 : f₂ k + f₁ k = 0 := neg_add_cancel _
    have hval0 : ((f₂ k : ℕ) + (f₁ k : ℕ)) % n = 0 := by
      have := congrArg Fin.val hsum0
      rwa [Fin.val_add, Fin.val_zero] at this
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hval0
    rw [ofNat_fin_val_eq_of_regular ha k] at hq
    have hmul : ω ^ ((f₂ k : ℕ) * (j : ℕ)) * ω ^ ((a k : ℤ) * (j : ℤ)) = 1 := by
      rw [← h1, ofNat_fin_val_eq_of_regular ha k, ← pow_add, ← Nat.add_mul, hq, mul_assoc,
        pow_mul, complexFourierOmega_pow_eq_one, one_pow]
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left hmul
  rw [h1, h2]

/-- Real cosine sum formula for the eigenvalues of a `2m`-regular circulant graph:
`λ_j = ∑ k, 2 cos (2π a_k j / n)`. -/
theorem circulantComplexEigenvalue_eq_sum_cos (n : ℕ) [NeZero n] {m : ℕ} {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) (j : Fin n) :
    circulantComplexEigenvalue n a j =
      ∑ k : Fin m,
        ((2 * Real.cos (2 * Real.pi * (a k : ℝ) * (j.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
  rw [circulantComplexEigenvalue_eq_sum_omega n ha j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set θ : ℝ := 2 * Real.pi * (a k : ℝ) * (j.val : ℝ) / (n : ℝ)
  have hp : (complexFourierOmega n) ^ ((a k : ℤ) * (j : ℤ)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [complexFourierOmega_zpow]
    congr 1
    dsimp [θ]
    push_cast
    ring
  have hm : (complexFourierOmega n) ^ (-((a k : ℤ) * (j : ℤ))) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    rw [complexFourierOmega_zpow]
    congr 1
    dsimp [θ]
    push_cast
    ring
  rw [hp, hm, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
  ring

/-- At `j = 0`, the complex circulant eigenvalue of a `2m`-regular circulant graph equals `2m`. -/
theorem circulantComplexEigenvalue_zero (n : ℕ) [NeZero n] {m : ℕ} {a : Fin m → ℕ}
    (ha : IsRegularCirculantGenerators n a) :
    circulantComplexEigenvalue n a 0 = ((2 * m : ℕ) : ℂ) := by
  rw [circulantComplexEigenvalue_eq_sum_cos n ha 0]
  simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Explicit real cosine sum eigenvector equation for the graph Laplacian `L(C_n(a))` on
`complexFourierBasis n j` under `IsRegularCirculantGenerators`. -/
theorem lapMatrix_circulantGraphFin_mulVec_complexFourierBasis_eq_sum_cos (n : ℕ) [NeZero n]
    {m : ℕ} {a : Fin m → ℕ} (ha : IsRegularCirculantGenerators n a) (j : Fin n) :
    (circulantGraphFin n a).lapMatrix ℂ *ᵥ ⇑(complexFourierBasis n j) =
      (((2 * m : ℝ) -
          ∑ k : Fin m, 2 * Real.cos (2 * Real.pi * (a k : ℝ) * (j.val : ℝ) / (n : ℝ)) : ℝ) :
        ℂ) • ⇑(complexFourierBasis n j) := by
  rw [lapMatrix_circulantGraphFin_mulVec_complexFourierBasis n ha j,
    circulantComplexEigenvalue_eq_sum_cos n ha j]
  congr 1
  push_cast
  simp

end CirculantEigenbasis

/-! ### 3. Exact Equidistribution and Proposition 1 (`prop: Circulant DQUE`) -/

section CirculantDQUE

/-- Every normalized complex Fourier vector `complexFourierVec n j` has exact vertex quantum
mass `|S| / n` on every vertex subset `S ⊆ Fin n`. -/
@[simp]
theorem quantumVertexMass_complexFourierVec (n : ℕ) (j : Fin n) (S : Finset (Fin n)) :
    quantumVertexMass (complexFourierVec n j) S = (S.card : ℝ) / (n : ℝ) := by
  rw [quantumVertexMass_def]
  simp_rw [norm_complexFourierVec_entry]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Every normalized complex Fourier basis vector `complexFourierBasis n j` has exact vertex
quantum mass `|S| / n` on every vertex subset `S ⊆ Fin n`. -/
theorem quantumVertexMass_complexFourierBasis (n : ℕ) (j : Fin n) (S : Finset (Fin n)) :
    quantumVertexMass (complexFourierBasis n j) S = (S.card : ℝ) / (n : ℝ) := by
  rw [complexFourierBasis_apply, quantumVertexMass_complexFourierVec]

/-- In measure notation, `(quantumMeasure (complexFourierBasis n j) S).toReal = |S| / n`. -/
theorem quantumMeasure_complexFourierBasis_apply_finset (n : ℕ) (j : Fin n) (S : Finset (Fin n)) :
    (quantumMeasure (complexFourierBasis n j) (S : Set (Fin n))).toReal =
      (S.card : ℝ) / (n : ℝ) := by
  rw [quantumMeasure_apply_finset_toReal, quantumVertexMass_complexFourierBasis]

/-- The family `complexFourierBasis` exhibits discrete quantum unique ergodicity on every index
set `𝒜 : Set ℕ`. -/
theorem basisFamilyExhibitsDQUE_complexFourierBasis (𝒜 : Set ℕ) :
    BasisFamilyExhibitsDQUE 𝒜 complexFourierBasis := by
  rw [basisFamilyExhibitsDQUE_def]
  intro p S idx hS
  refine Filter.Tendsto.congr' ?_ hS
  refine Filter.Eventually.filter_mono inf_le_left ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
  have hn : 0 < n := hn1
  simp only [hn, ↓reduceDIte, quantumVertexMass_complexFourierBasis]

/-- For any sequence of circulant graphs `{C_n(a_n)}_{n ∈ 𝒜}` (`1 ≤ n` for `n ∈ 𝒜`), there
exists a sequence of complex orthonormal eigenbases of `A(C_n(a_n))` exhibiting discrete quantum
unique ergodicity (`BasisFamilyExhibitsDQUE`). This holds for arbitrary generator tuples
`a : ∀ n, Fin (m n) → ℕ` without restricting to `IsCirculantGenerators`. -/
theorem prop_circulant_dque (𝒜 : Set ℕ) (hn_pos : ∀ n ∈ 𝒜, 1 ≤ n)
    (m : ℕ → ℕ) (a : ∀ n, Fin (m n) → ℕ) :
    ∃ (ι : ℕ → Type) (_ : ∀ n, Fintype (ι n))
      (B : ∀ n, OrthonormalBasis (ι n) ℂ (EuclideanSpace ℂ (Fin n))),
      (∀ (n : ℕ) (hn : n ∈ 𝒜),
        have : NeZero n := ⟨Nat.ne_of_gt (hn_pos n hn)⟩
        IsAdjEigenbasis ℂ (circulantGraphFin n (a n)) (B n)) ∧
      BasisFamilyExhibitsDQUE 𝒜 B := by
  refine ⟨fun n ↦ Fin n, inferInstance, complexFourierBasis, ?_,
    basisFamilyExhibitsDQUE_complexFourierBasis 𝒜⟩
  intro n hn
  have : NeZero n := ⟨Nat.ne_of_gt (hn_pos n hn)⟩
  exact isAdjEigenbasis_complex_circulant n (a n)

/-- Laplacian analogue of `prop_circulant_dque`: for any family of regular circulant graphs
`{C_n(a_n)}_{n ∈ 𝒜}` (`1 ≤ n` for `n ∈ 𝒜`), `complexFourierBasis` is also an orthonormal
eigenbasis of the graph Laplacian `L(C_n(a_n))` exhibiting DQUE. -/
theorem prop_circulant_dque_laplacian (𝒜 : Set ℕ) (hn_pos : ∀ n ∈ 𝒜, 1 ≤ n)
    (m : ℕ → ℕ) (a : ∀ n, Fin (m n) → ℕ)
    (ha : ∀ n ∈ 𝒜, IsRegularCirculantGenerators n (a n)) :
    (∀ (n : ℕ) (hn : n ∈ 𝒜),
      have : NeZero n := ⟨Nat.ne_of_gt (hn_pos n hn)⟩
      ∀ j : Fin n, ∃ μ : ℂ,
        (circulantGraphFin n (a n)).lapMatrix ℂ *ᵥ ⇑(complexFourierBasis n j) =
          μ • ⇑(complexFourierBasis n j)) ∧
    BasisFamilyExhibitsDQUE 𝒜 complexFourierBasis := by
  refine ⟨fun n hn j ↦ ?_, basisFamilyExhibitsDQUE_complexFourierBasis 𝒜⟩
  have : NeZero n := ⟨Nat.ne_of_gt (hn_pos n hn)⟩
  exact ⟨((2 * m n : ℕ) : ℂ) - circulantComplexEigenvalue n (a n) j,
    lapMatrix_circulantGraphFin_mulVec_complexFourierBasis n (ha n hn) j⟩

/-- Concrete and infinite-family non-vacuity witness for `prop_circulant_dque`:
1. On `C_{13}(2, 3)`, the generators are regular (`2 * a_k < 13`), `complexFourierBasis 13` is an
   adjacency eigenbasis, `λ_0 = 4`, the `j = 0` Laplacian eigenvalue is `0`, and `S = {0, 1, 2, 3}`
   has exact quantum mass `4 / 13` for every eigenfunction.
2. On the infinite family `𝒜 = {n | 5 ≤ n}` of `4`-regular circulant graphs `C_n(1, 2)`, the
   standing hypotheses of `prop_circulant_dque` hold and `complexFourierBasis` exhibits DQUE. -/
theorem prop_circulant_dque_eigenvalue_witness :
    let a₁₃ : Fin 2 → ℕ := ![2, 3]
    let S₁₃ : Finset (Fin 13) := {0, 1, 2, 3}
    let 𝒜 : Set ℕ := {n : ℕ | 5 ≤ n}
    let aInf : ∀ _ : ℕ, Fin 2 → ℕ := fun _ ↦ ![1, 2]
    IsRegularCirculantGenerators 13 a₁₃ ∧
      IsAdjEigenbasis ℂ (circulantGraphFin 13 a₁₃) (complexFourierBasis 13) ∧
      circulantComplexEigenvalue 13 a₁₃ 0 = 4 ∧
      (circulantGraphFin 13 a₁₃).lapMatrix ℂ *ᵥ ⇑(complexFourierBasis 13 0) = 0 ∧
      (∀ j : Fin 13, quantumVertexMass (complexFourierBasis 13 j) S₁₃ = (4 : ℝ) / 13) ∧
      (∀ n ∈ 𝒜, 1 ≤ n) ∧
      (∀ n ∈ 𝒜, IsCirculantGenerators n (aInf n)) ∧
      BasisFamilyExhibitsDQUE 𝒜 complexFourierBasis := by
  intro a₁₃ S₁₃ 𝒜 aInf
  have ha₁₃ : IsRegularCirculantGenerators 13 a₁₃ := by
    rw [isRegularCirculantGenerators_iff]
    refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [a₁₃]
    · fin_cases k <;> simp [a₁₃]
  have haInf : ∀ n ∈ 𝒜, IsCirculantGenerators n (aInf n) := by
    intro n hn
    rw [isCirculantGenerators_iff]
    refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [aInf]
    · have h5 : 5 ≤ n := hn
      fin_cases k <;> simp [aInf] <;> omega
  refine ⟨ha₁₃, isAdjEigenbasis_complex_circulant 13 a₁₃, ?_, ?_, ?_, ?_, haInf,
    basisFamilyExhibitsDQUE_complexFourierBasis 𝒜⟩
  · simp [circulantComplexEigenvalue_zero 13 ha₁₃]
  · rw [lapMatrix_circulantGraphFin_mulVec_complexFourierBasis 13 ha₁₃ 0,
      circulantComplexEigenvalue_zero 13 ha₁₃]
    simp
  · intro j
    rw [quantumVertexMass_complexFourierBasis]
    have hcard : S₁₃.card = 4 := by decide
    rw [hcard]
    norm_num
  · intro n hn
    have h5 : 5 ≤ n := hn
    omega

end CirculantDQUE

end Papers.arxiv_2411_09028
