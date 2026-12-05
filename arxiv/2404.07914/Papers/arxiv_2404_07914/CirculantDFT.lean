module

/- Source paper attribution (adapted work):
   Adapted from: Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis,
   "Convergence, divergence, and inherent oscillations in MFS solutions of
   two-dimensional Laplace-Neumann problems", arXiv:2404.07914 (2024-04-11),
   https://arxiv.org/abs/2404.07914. Copyright (c) 2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.Fourier.ZMod

/-!
# Symmetric Circulant DFT Diagonalization and Condition Numbers (`arXiv:2404.07914`)

This module formalizes the paper-normalized discrete Fourier transform (DFT), inverse DFT,
orthogonality sum, reality and cosine-sum reduction for even sequences, symmetric circulant
linear system solvability, and the exact Euclidean (`ℓ₂`) condition number formula for real
symmetric circulant matrices from `ex_article.tex`.

## Main declarations

* `Papers.arxiv_2404_07914.finToZMod`, `Papers.arxiv_2404_07914.finZModAddEquiv`: canonical map
    and
  additive equivalence `Fin N ≃+ ZMod N` for `NeZero N`.
* `Papers.arxiv_2404_07914.circDFT`, `Papers.arxiv_2404_07914.circIDFT`,
  `Papers.arxiv_2404_07914.circDFT_eq_sum_range`,
  `Papers.arxiv_2404_07914.circIDFT_eq_sum_range`,
  `Papers.arxiv_2404_07914.circIDFT_circDFT`, `Papers.arxiv_2404_07914.circDFT_circIDFT`,
  `Papers.arxiv_2404_07914.sum_exp_two_pi_mul_I_div`: paper-normalized DFT/IDFT bridged to
  `ZMod.dft` and exponential orthogonality sum.
* `Papers.arxiv_2404_07914.circDFT_ofReal_im_eq_zero`,
  `Papers.arxiv_2404_07914.circDFT_neg_of_even`,
  `Papers.arxiv_2404_07914.circIDFT_eq_cosine_sum_of_odd`,
  `Papers.arxiv_2404_07914.circIDFT_ofReal_eq_cosine_sum_of_odd`: real, even, and odd-`N` cosine-
  sum
  identities.
* `Papers.arxiv_2404_07914.circDFT_rowCirculant_mulVec`,
  `Papers.arxiv_2404_07914.rowCirculant_mulVec_eq_iff_circDFT`,
  `Papers.arxiv_2404_07914.rowCirculant_mulVec_eq_iff_circDFT_real`,
  `Papers.arxiv_2404_07914.rowCirculant_mulVec_eq_iff_cosine_sum_of_odd`: convolution
  diagonalization
  and unique DFT/cosine solvability of complex and real symmetric circulant systems.
* `Papers.arxiv_2404_07914.circEigenvalue`,
    `Papers.arxiv_2404_07914.isSymm_rowCirculant_of_even`,
  `Papers.arxiv_2404_07914.rowCirculant_mulVec_cos`,
  `Papers.arxiv_2404_07914.rowCirculant_map_ofReal_eq_unitary_diagonal`,
  `Papers.arxiv_2404_07914.l2_opNorm_rowCirculant_eq_sup`,
  `Papers.arxiv_2404_07914.l2_opNorm_inv_rowCirculant_eq_inv_inf`,
  `Papers.arxiv_2404_07914.l2CondNumber_rowCirculant_eq`,
  `Papers.arxiv_2404_07914.l2CondNumber_rowCirculant_finThree_witness`: spectral diagonalization
  by
  `Matrix.unitaryDFT1D`, exact `Matrix.l2CondNumber` ratio formula, and a concrete `Fin 3` witness.

## Source correspondence

`ex_article.tex`:
* Section 2, `\label{eq:DFT-relations}`: `circDFT`, `circIDFT`, `circDFT_eq_sum_range`,
  `circIDFT_eq_sum_range`, `circIDFT_circDFT`, `circDFT_circIDFT`.
* Section 2, `\label{sumexp}`: `sum_exp_two_pi_mul_I_div`.
* Section 2, line 211 & Appendix B:
  `circDFT_rowCirculant_mulVec`, `rowCirculant_mulVec_eq_iff_circDFT`,
  `rowCirculant_mulVec_eq_iff_circDFT_real`.
* Section 4.1, `\label{Iell-cosines}`: `circDFT_ofReal_im_eq_zero`, `circDFT_neg_of_even`,
  `circIDFT_eq_cosine_sum_of_odd`, `circIDFT_ofReal_eq_cosine_sum_of_odd`,
  `rowCirculant_mulVec_eq_iff_cosine_sum_of_odd`.
* Section 4.4 & Section 5: `circEigenvalue`, `isSymm_rowCirculant_of_even`,
  `rowCirculant_mulVec_cos`, `rowCirculant_map_ofReal_eq_unitary_diagonal`,
  `l2_opNorm_rowCirculant_eq_sup`, `l2_opNorm_inv_rowCirculant_eq_inv_inf`,
  `l2CondNumber_rowCirculant_eq`, `l2CondNumber_rowCirculant_finThree_witness`.

## Formalization Notes

* Formalization note (Section 4.4, line 406): With the `1 / N` DFT normalization of
  `\eqref{eq:DFT-relations}`, the eigenvalues of the symmetric circulant matrix with first row
  `α` are `N α^{(m)}` (`circEigenvalue α m`) rather than `α^{(m)}`, and in general the singular
  values are `|N α^{(m)}|`; the factor `N` cancels in the condition-number ratio.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_07914

/-! ### Index bridge between `Fin N` and `ZMod N` -/

section FinZModBridge

/-- Canonical cast from `Fin N` to `ZMod N` sending `p` to `(p.val : ZMod N)`. -/
def finToZMod (N : ℕ) (p : Fin N) : ZMod N := (p : ℕ)

/-- Function-level definitional formula for `finToZMod`. -/
theorem finToZMod_def (N : ℕ) : finToZMod N = fun p : Fin N ↦ ((p : ℕ) : ZMod N) := rfl

/-- Pointwise evaluation formula for `finToZMod`. -/
@[simp, grind =] theorem finToZMod_apply (N : ℕ) (p : Fin N) : finToZMod N p = (p : ℕ) := rfl

/-- Compatibility of `finToZMod` with `ZMod.val`. -/
theorem val_finToZMod {N : ℕ} (p : Fin N) : (finToZMod N p).val = p.val := by
  rw [finToZMod_apply, ZMod.val_natCast_of_lt p.isLt]

/-- Right inverse property of `finToZMod` against `⟨p.val, ZMod.val_lt p⟩`. -/
theorem finToZMod_mk_val {N : ℕ} [NeZero N] (p : ZMod N) :
    finToZMod N ⟨p.val, ZMod.val_lt p⟩ = p := by rw [finToZMod_apply, ZMod.natCast_zmod_val]

/-- Additivity of `finToZMod`. -/
theorem finToZMod_add {N : ℕ} (p q : Fin N) :
    finToZMod N (p + q) = finToZMod N p + finToZMod N q := by
  rw [finToZMod_apply, finToZMod_apply, finToZMod_apply, Fin.val_add, ZMod.natCast_mod,
    Nat.cast_add]

/-- Negation equivariance of `finToZMod` when `NeZero N`. -/
theorem finToZMod_neg {N : ℕ} [NeZero N] (p : Fin N) : finToZMod N (-p) = -finToZMod N p := by
  apply eq_neg_of_add_eq_zero_left
  rw [← finToZMod_add, neg_add_cancel, finToZMod_apply, Fin.val_zero, Nat.cast_zero]

/-- Subtraction equivariance of `finToZMod` when `NeZero N`. -/
theorem finToZMod_sub {N : ℕ} [NeZero N] (p q : Fin N) :
    finToZMod N (p - q) = finToZMod N p - finToZMod N q := by
  rw [sub_eq_add_neg, finToZMod_add, finToZMod_neg, ← sub_eq_add_neg]

/-- Canonical additive equivalence `Fin N ≃+ ZMod N` when `NeZero N`. -/
def finZModAddEquiv (N : ℕ) [NeZero N] : Fin N ≃+ ZMod N where
  toFun := finToZMod N
  invFun p := ⟨p.val, ZMod.val_lt p⟩
  left_inv p := Fin.ext (val_finToZMod p)
  right_inv p := finToZMod_mk_val p
  map_add' := finToZMod_add

/-- Forward evaluation of `finZModAddEquiv`. -/
@[simp, grind =] theorem finZModAddEquiv_apply (N : ℕ) [NeZero N] (p : Fin N) :
    finZModAddEquiv N p = (p : ℕ) := rfl

/-- Inverse evaluation of `finZModAddEquiv`. -/
@[simp, grind =] theorem finZModAddEquiv_symm_apply (N : ℕ) [NeZero N] (p : ZMod N) :
    (finZModAddEquiv N).symm p = ⟨p.val, ZMod.val_lt p⟩ := rfl

private lemma sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) : ∑ p : ZMod N, f p = ∑ p ∈ Finset.range N, f (p : ZMod N) := by
  rw [← (finZModAddEquiv N).toEquiv.sum_comp]
  simpa [finZModAddEquiv_apply] using Fin.sum_univ_eq_sum_range (fun p : ℕ ↦ f (p : ZMod N)) N

end FinZModBridge

/-! ### Paper-normalized DFT, IDFT, and exponential orthogonality -/

section CircDFT

private lemma stdAddChar_intCast_mul_natCast {N : ℕ} [NeZero N] (m : ℤ) (p : ℕ) :
    ZMod.stdAddChar ((m : ZMod N) * (p : ZMod N)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (p : ℂ) / (N : ℂ)) := by
  rw [show (m : ZMod N) * (p : ZMod N) = ((m * (p : ℤ) : ℤ) : ZMod N) by push_cast; rfl,
    ZMod.stdAddChar_coe]; push_cast; ring_nf

private lemma stdAddChar_neg_intCast_mul_natCast {N : ℕ} [NeZero N] (m : ℤ) (p : ℕ) :
    ZMod.stdAddChar (-((p : ZMod N) * (m : ZMod N))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p : ℂ) / (N : ℂ))) := by
  rw [show -((p : ZMod N) * (m : ZMod N)) = ((-(m * (p : ℤ)) : ℤ) : ZMod N) by push_cast; ring,
    ZMod.stdAddChar_coe]; push_cast; ring_nf

private lemma star_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [← ZMod.natCast_zmod_val x]
  have hpos : ZMod.stdAddChar (((x.val : ℤ) : ZMod N)) =
      Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (N : ℂ)) := by
    simpa using ZMod.stdAddChar_coe (N := N) (x.val : ℤ)
  have hneg : ZMod.stdAddChar ((-(x.val : ℤ) : ℤ) : ZMod N) =
      Complex.exp (-(2 * Real.pi * Complex.I * (x.val : ℂ) / (N : ℂ))) := by
    simpa [mul_neg, neg_div] using ZMod.stdAddChar_coe (N := N) (-(x.val : ℤ))
  rw [Int.cast_natCast] at hpos
  rw [show ((-(x.val : ℤ) : ℤ) : ZMod N) = -((x.val : ℕ) : ZMod N) by push_cast; rfl] at hneg
  rw [hpos, hneg, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_natCast]; ring

/-- Paper-normalized discrete Fourier transform of `α : ZMod N → ℂ`, defined by
`(circDFT N α) m = N⁻¹ * ZMod.dft α m`. -/
noncomputable def circDFT (N : ℕ) [NeZero N] (α : ZMod N → ℂ) (m : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft α m

/-- Function-level definitional formula for `circDFT`. -/
theorem circDFT_def (N : ℕ) [NeZero N] (α : ZMod N → ℂ) :
    circDFT N α = fun m ↦ (N : ℂ)⁻¹ * ZMod.dft α m := rfl

/-- Pointwise evaluation formula for `circDFT`. -/
@[simp, grind =] theorem circDFT_apply (N : ℕ) [NeZero N] (α : ZMod N → ℂ) (m : ZMod N) :
    circDFT N α m = (N : ℂ)⁻¹ * ZMod.dft α m := rfl

/-- Paper-normalized inverse discrete Fourier transform of `αhat : ZMod N → ℂ`, defined by
`(circIDFT N αhat) p = N * ZMod.dft.symm αhat p`. -/
noncomputable def circIDFT (N : ℕ) [NeZero N] (αhat : ZMod N → ℂ) (p : ZMod N) : ℂ :=
  (N : ℂ) * ZMod.dft.symm αhat p

/-- Function-level definitional formula for `circIDFT`. -/
theorem circIDFT_def (N : ℕ) [NeZero N] (αhat : ZMod N → ℂ) :
    circIDFT N αhat = fun p ↦ (N : ℂ) * ZMod.dft.symm αhat p := rfl

/-- Pointwise evaluation formula for `circIDFT`. -/
@[simp, grind =] theorem circIDFT_apply (N : ℕ) [NeZero N] (αhat : ZMod N → ℂ) (p : ZMod N) :
    circIDFT N αhat p = (N : ℂ) * ZMod.dft.symm αhat p := rfl

/-- Explicit `Finset.range N` formula for `circDFT` at an integer frequency `m : ℤ`. -/
theorem circDFT_intCast_eq_sum_range (N : ℕ) [NeZero N] (α : ZMod N → ℂ) (m : ℤ) :
    circDFT N α m = (N : ℂ)⁻¹ * ∑ p ∈ Finset.range N,
      α p * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p : ℂ) / (N : ℂ))) := by
  rw [circDFT_apply, ZMod.dft_apply, sum_zmod_eq_sum_range]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by
    rw [smul_eq_mul, stdAddChar_neg_intCast_mul_natCast, mul_comm]

/-- Explicit `Finset.range N` formula for `circDFT` at a natural frequency `m : ℕ`. -/
theorem circDFT_natCast_eq_sum_range (N : ℕ) [NeZero N] (α : ZMod N → ℂ) (m : ℕ) :
    circDFT N α m = (N : ℂ)⁻¹ * ∑ p ∈ Finset.range N,
      α p * Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (p : ℂ) / (N : ℂ))) := by
  simpa using circDFT_intCast_eq_sum_range N α (m : ℤ)

/-- Explicit `Finset.range N` formula for `circDFT`:
`circDFT N α m = N⁻¹ * ∑ p ∈ Finset.range N, α p * exp (-(2πi * m.val * p / N))`. -/
theorem circDFT_eq_sum_range (N : ℕ) [NeZero N] (α : ZMod N → ℂ) (m : ZMod N) :
    circDFT N α m = (N : ℂ)⁻¹ * ∑ p ∈ Finset.range N,
      α p * Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) * (p : ℂ) / (N : ℂ))) := by
  simpa using circDFT_intCast_eq_sum_range N α (m.val : ℤ)

/-- Explicit `Finset.range N` formula for `circIDFT` at an integer index `p : ℤ`. -/
theorem circIDFT_intCast_eq_sum_range (N : ℕ) [NeZero N] (αhat : ZMod N → ℂ) (p : ℤ) :
    circIDFT N αhat p = ∑ m ∈ Finset.range N,
      αhat m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (p : ℂ) / (N : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [circIDFT_apply, ZMod.invDFT_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hN, one_mul,
    sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, mul_comm (m : ZMod N) (p : ZMod N), stdAddChar_intCast_mul_natCast, mul_comm]
  congr 2; ring

/-- Explicit `Finset.range N` formula for `circIDFT`:
`circIDFT N αhat p = ∑ m ∈ Finset.range N, αhat m * exp (2πi * m * p.val / N)`. -/
theorem circIDFT_eq_sum_range (N : ℕ) [NeZero N] (αhat : ZMod N → ℂ) (p : ZMod N) :
    circIDFT N αhat p = ∑ m ∈ Finset.range N,
      αhat m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (p.val : ℂ) / (N : ℂ)) := by
  simpa using circIDFT_intCast_eq_sum_range N αhat (p.val : ℤ)

/-- Left inversion for the paper-normalized DFT pair: `circIDFT N (circDFT N α) = α`. -/
@[simp] theorem circIDFT_circDFT (N : ℕ) [NeZero N] (α : ZMod N → ℂ) :
    circIDFT N (circDFT N α) = α := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext p; rw [circIDFT_apply]
  change (N : ℂ) * ZMod.dft.symm ((N : ℂ)⁻¹ • ZMod.dft α) p = α p
  rw [map_smul, ZMod.dft.symm_apply_apply, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hN]

/-- Right inversion for the paper-normalized DFT pair: `circDFT N (circIDFT N αhat) = αhat`. -/
@[simp] theorem circDFT_circIDFT (N : ℕ) [NeZero N] (αhat : ZMod N → ℂ) :
    circDFT N (circIDFT N αhat) = αhat := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  ext m; rw [circDFT_apply]
  change (N : ℂ)⁻¹ * ZMod.dft ((N : ℂ) • ZMod.dft.symm αhat) m = αhat m
  rw [map_smul, ZMod.dft.apply_symm_apply, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hN]

/-- Discrete exponential orthogonality sum:
`∑ p ∈ Finset.range N, exp (2πi * m * p / N) = if (N : ℤ) ∣ m then N else 0`. -/
theorem sum_exp_two_pi_mul_I_div {N : ℕ} [NeZero N] (m : ℤ) :
    ∑ p ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (p : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hsum : ∑ p ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (p : ℂ) / (N : ℂ)) =
      ∑ p : ZMod N, ZMod.stdAddChar ((m : ZMod N) * p) := by
    rw [sum_zmod_eq_sum_range]
    exact Finset.sum_congr rfl fun p _ ↦ (stdAddChar_intCast_mul_natCast m p).symm
  rw [hsum]
  by_cases hm : (m : ZMod N) = 0
  · have hdvd : (N : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m N).mp hm
    simp [hm, hdvd, ZMod.card]
  · have hndvd : ¬ (N : ℤ) ∣ m := mt (ZMod.intCast_zmod_eq_zero_iff_dvd m N).mpr hm
    simp only [hndvd, ↓reduceIte]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hm)

end CircDFT

/-! ### Real and even symmetry properties and odd-`N` cosine sums -/

section RealEvenSymmetry

/-- Negating the input of `circDFT` negates the frequency argument. -/
theorem circDFT_comp_neg {N : ℕ} [NeZero N] (α : ZMod N → ℂ) (m : ZMod N) :
    circDFT N (fun p ↦ α (-p)) m = circDFT N α (-m) := by
  rw [circDFT_apply, circDFT_apply, congr_fun (ZMod.dft_comp_neg α) m]

/-- The `circDFT` of an even complex sequence is even in the frequency `m`. -/
theorem circDFT_neg_of_even {N : ℕ} [NeZero N] {α : ZMod N → ℂ} (hα : ∀ p, α (-p) = α p)
    (m : ZMod N) : circDFT N α (-m) = circDFT N α m := by
  rw [← circDFT_comp_neg]; congr 1; ext p; exact hα p

/-- Conjugate symmetry of `circDFT` for real-valued sequences:
`star (circDFT N (fun p ↦ (α p : ℂ)) m) = circDFT N (fun p ↦ (α p : ℂ)) (-m)`. -/
theorem circDFT_ofReal_conj {N : ℕ} [NeZero N] (α : ZMod N → ℝ) (m : ZMod N) :
    star (circDFT N (fun p ↦ (α p : ℂ)) m) = circDFT N (fun p ↦ (α p : ℂ)) (-m) := by
  simp only [circDFT_apply, ZMod.dft_apply, smul_eq_mul, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_natCast, star_sum]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Complex.conj_ofReal, ← Complex.star_def, star_stdAddChar, neg_neg, mul_neg, neg_neg]

/-- The `circDFT` of a real even sequence `α : ZMod N → ℝ` has zero imaginary part. -/
theorem circDFT_ofReal_im_eq_zero {N : ℕ} [NeZero N] {α : ZMod N → ℝ}
    (hα : ∀ p : ZMod N, α (-p) = α p) (m : ZMod N) :
    (circDFT N (fun p ↦ (α p : ℂ)) m).im = 0 :=
  Complex.conj_eq_iff_im.mp (by
    rw [← Complex.star_def, circDFT_ofReal_conj]
    exact circDFT_neg_of_even (fun p ↦ by exact_mod_cast hα p) m)

/-- A real even sequence's `circDFT` equals the coercion of its real part. -/
theorem ofReal_re_circDFT_ofReal {N : ℕ} [NeZero N] {α : ZMod N → ℝ}
    (hα : ∀ p : ZMod N, α (-p) = α p) (m : ZMod N) :
    ((circDFT N (fun p ↦ (α p : ℂ)) m).re : ℂ) = circDFT N (fun p ↦ (α p : ℂ)) m :=
  Complex.conj_eq_iff_re.mp (by
    rw [← Complex.star_def, circDFT_ofReal_conj]
    exact circDFT_neg_of_even (fun p ↦ by exact_mod_cast hα p) m)

/-- Real-part cosine formula for `circDFT` of any real sequence `α : ZMod N → ℝ`. -/
theorem circDFT_ofReal_re_eq_cos_sum {N : ℕ} [NeZero N] (α : ZMod N → ℝ) (m : ZMod N) :
    (circDFT N (fun p ↦ (α p : ℂ)) m).re = (N : ℝ)⁻¹ * ∑ p ∈ Finset.range N,
      α p * Real.cos (2 * Real.pi * (m.val : ℝ) * (p : ℝ) / (N : ℝ)) := by
  rw [circDFT_eq_sum_range, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (m.val : ℂ) * (p : ℂ) / (N : ℂ))) =
        Complex.exp (((-(2 * Real.pi * (m.val : ℝ) * (p : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          Complex.I) := by congr 1; push_cast; ring
    rw [Complex.re_ofReal_mul, hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-- The `circIDFT` of any Hermitian-symmetric spectrum (`∀ m, star (αhat m) = αhat (-m)`) has
zero imaginary part. -/
theorem circIDFT_im_eq_zero_of_conj_neg {N : ℕ} [NeZero N] {αhat : ZMod N → ℂ}
    (h_conj : ∀ m : ZMod N, star (αhat m) = αhat (-m)) (p : ZMod N) :
    (circIDFT N αhat p).im = 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← Complex.star_def, circIDFT_apply, ZMod.invDFT_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hN, one_mul, star_sum]
  refine (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun m ↦ ?_).symm
  rw [Equiv.neg_apply, smul_eq_mul, smul_eq_mul, star_mul', star_stdAddChar, neg_mul,
    neg_neg, h_conj (-m), neg_neg]

private lemma sum_exp_add_exp_neg_eq_two_cos (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) =
      (2 * Real.cos θ : ℂ) := by
  rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Cosine-sum representation of `circIDFT` for an even spectrum `αhat : ZMod N → ℂ` when `N` is
odd:
`circIDFT N αhat p = αhat 0 + 2 * ∑ m ∈ Finset.Icc 1 ((N - 1) / 2), αhat m * cos(2π m p / N)`. -/
theorem circIDFT_eq_cosine_sum_of_odd {N : ℕ} [NeZero N] (hN : Odd N) {αhat : ZMod N → ℂ}
    (h_even : ∀ m : ZMod N, αhat (-m) = αhat m) (p : ZMod N) :
    circIDFT N αhat p = αhat 0 + 2 * ∑ m ∈ Finset.Icc 1 ((N - 1) / 2),
      αhat m * (Real.cos (2 * Real.pi * (m : ℝ) * (p.val : ℝ) / (N : ℝ)) : ℂ) := by
  obtain ⟨K, rfl⟩ := hN
  rw [show (2 * K + 1 - 1) / 2 = K by omega, circIDFT_eq_sum_range, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * K + 1)]
  have h0 : αhat (0 : ℕ) * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℕ) : ℂ) *
      (p.val : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) = αhat 0 := by simp
  rw [h0, zero_add,
    ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ K + 1) (by omega : K + 1 ≤ 2 * K + 1)]
  have hrefl : ∑ m ∈ Finset.Ico (K + 1) (2 * K + 1), αhat m *
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (p.val : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) =
      ∑ m ∈ Finset.Ico 1 (K + 1), αhat (2 * K + 1 - m : ℕ) * Complex.exp
        (2 * Real.pi * Complex.I * ((2 * K + 1 - m : ℕ) : ℂ) * (p.val : ℂ) /
          ((2 * K + 1 : ℕ) : ℂ)) := by
    refine Finset.sum_bij (fun m _ ↦ 2 * K + 1 - m)
      (fun m hm ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hm; omega))
      (fun a ha b hb _ ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun b hb ↦ ⟨2 * K + 1 - b, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hb; omega),
        by rw [Finset.mem_Ico] at hb; omega⟩)
      (fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [show 2 * K + 1 - (2 * K + 1 - m) = m by omega])
  have hIco : Finset.Ico 1 (K + 1) = Finset.Icc 1 K := by ext x; simp [Finset.mem_Ico]
  rw [hrefl, ← Finset.sum_add_distrib, hIco, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_Icc] at hm
  have hN_ne : ((2 * K + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_cast : ((2 * K + 1 - m : ℕ) : ZMod (2 * K + 1)) = -(m : ZMod (2 * K + 1)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, show (2 * K + 1 - m) + m = 2 * K + 1 by omega, ZMod.natCast_self]
  have hexp_refl : Complex.exp (2 * Real.pi * Complex.I * ((2 * K + 1 - m : ℕ) : ℂ) *
      (p.val : ℂ) / ((2 * K + 1 : ℕ) : ℂ)) = Complex.exp
        (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.val : ℂ) / ((2 * K + 1 : ℕ) : ℂ))) := by
    have hsplit : 2 * Real.pi * Complex.I * (((2 * K + 1 : ℕ) : ℂ) - (m : ℂ)) * (p.val : ℂ) /
        ((2 * K + 1 : ℕ) : ℂ) = (p.val : ℤ) * (2 * Real.pi * Complex.I) +
          (-(2 * Real.pi * Complex.I * (m : ℂ) * (p.val : ℂ) / ((2 * K + 1 : ℕ) : ℂ))) := by
      field_simp [hN_ne]; push_cast; ring
    rw [Nat.cast_sub (by omega), hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  let θ : ℝ := 2 * Real.pi * (m : ℝ) * (p.val : ℝ) / ((2 * K + 1 : ℕ) : ℝ)
  have hθ1 : 2 * Real.pi * Complex.I * (m : ℂ) * (p.val : ℂ) / ((2 * K + 1 : ℕ) : ℂ) =
      (θ : ℂ) * Complex.I := by dsimp only [θ]; push_cast; ring
  rw [hm_cast, h_even, hexp_refl, hθ1, ← mul_add, sum_exp_add_exp_neg_eq_two_cos θ]
  dsimp only [θ]; ring

/-- Real cosine-sum representation of `circIDFT` for a real even spectrum `β : ZMod N → ℝ` when
`N` is odd. -/
theorem circIDFT_ofReal_eq_cosine_sum_of_odd {N : ℕ} [NeZero N] (hN : Odd N) {β : ZMod N → ℝ}
    (hβ : ∀ m : ZMod N, β (-m) = β m) (p : ZMod N) :
    circIDFT N (fun m ↦ (β m : ℂ)) p = ((β 0 + 2 * ∑ m ∈ Finset.Icc 1 ((N - 1) / 2),
      β m * Real.cos (2 * Real.pi * (m : ℝ) * (p.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  rw [circIDFT_eq_cosine_sum_of_odd hN (fun m ↦ by exact_mod_cast hβ m) p]; push_cast; rfl

/-- Real-part cosine-sum representation of `circIDFT` for a real even spectrum `β : ZMod N → ℝ`
when `N` is odd. -/
theorem circIDFT_ofReal_re_eq_cosine_sum_of_odd {N : ℕ} [NeZero N] (hN : Odd N) {β : ZMod N → ℝ}
    (hβ : ∀ m : ZMod N, β (-m) = β m) (p : ZMod N) :
    (circIDFT N (fun m ↦ (β m : ℂ)) p).re = β 0 + 2 * ∑ m ∈ Finset.Icc 1 ((N - 1) / 2),
      β m * Real.cos (2 * Real.pi * (m : ℝ) * (p.val : ℝ) / (N : ℝ)) := by
  rw [circIDFT_ofReal_eq_cosine_sum_of_odd hN hβ p, Complex.ofReal_re]

end RealEvenSymmetry

/-! ### Symmetric circulant linear systems via `circDFT` -/

section CirculantSystems

private lemma zmod_mk_neg_eq {N : ℕ} [NeZero N] (q : ZMod N) :
    (⟨(-q).val, ZMod.val_lt (-q)⟩ : Fin N) = -⟨q.val, ZMod.val_lt q⟩ := by
  rw [← finZModAddEquiv_symm_apply, ← finZModAddEquiv_symm_apply, map_neg]

private lemma fin_mk_val_finToZMod {N : ℕ} [NeZero N] (ℓ : Fin N) :
    (⟨(finToZMod N ℓ).val, ZMod.val_lt (finToZMod N ℓ)⟩ : Fin N) = ℓ :=
  Fin.ext (val_finToZMod ℓ)

/-- Convolution theorem for symmetric `Matrix.rowCirculant`: if `α : Fin N → ℂ` satisfies
`∀ p, α (-p) = α p`, then the DFT of `(Matrix.rowCirculant α *ᵥ β)` equals
`N * circDFT N α * circDFT N β`. -/
theorem circDFT_rowCirculant_mulVec {N : ℕ} [NeZero N] (α β : Fin N → ℂ)
    (hα : ∀ p : Fin N, α (-p) = α p) (m : ZMod N) :
    circDFT N (fun p ↦ (Matrix.rowCirculant α *ᵥ β) ⟨p.val, ZMod.val_lt p⟩) m =
      (N : ℂ) * circDFT N (fun p ↦ α ⟨p.val, ZMod.val_lt p⟩) m *
        circDFT N (fun p ↦ β ⟨p.val, ZMod.val_lt p⟩) m := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let α' : ZMod N → ℂ := fun p ↦ α ⟨p.val, ZMod.val_lt p⟩
  let β' : ZMod N → ℂ := fun p ↦ β ⟨p.val, ZMod.val_lt p⟩
  have hα' : ∀ q : ZMod N, α' (-q) = α' q := fun q ↦ by dsimp only [α']; rw [zmod_mk_neg_eq, hα]
  have hconv : ∀ p : ZMod N, (Matrix.rowCirculant α *ᵥ β) ⟨p.val, ZMod.val_lt p⟩ =
      ∑ l : ZMod N, α' (l - p) * β' l := fun p ↦ by
    rw [Matrix.mulVec, dotProduct]
    refine (Fintype.sum_equiv (finZModAddEquiv N).symm.toEquiv _ _ fun l ↦ ?_).symm
    rw [Matrix.rowCirculant_apply]
    change α' (l - p) * β' l = α ((finZModAddEquiv N).symm l - (finZModAddEquiv N).symm p) *
      β ((finZModAddEquiv N).symm l)
    rw [← map_sub]; rfl
  simp_rw [hconv]; rw [circDFT_apply, ZMod.dft_apply]
  have hswap : (∑ p : ZMod N, ZMod.stdAddChar (-(p * m)) • ∑ l : ZMod N, α' (l - p) * β' l) =
      ∑ l : ZMod N, β' l * ∑ p : ZMod N, ZMod.stdAddChar (-(p * m)) * α' (l - p) := by
    simp_rw [smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hinner : ∀ l : ZMod N, (∑ p : ZMod N, ZMod.stdAddChar (-(p * m)) * α' (l - p)) =
      ZMod.stdAddChar (-(l * m)) * ∑ q : ZMod N, ZMod.stdAddChar (-(q * m)) * α' q := fun l ↦ by
    have hsub_sum : (∑ p : ZMod N, ZMod.stdAddChar (-(p * m)) * α' (l - p)) =
        ∑ q : ZMod N, ZMod.stdAddChar (-((l - q) * m)) * α' (l - (l - q)) :=
      ((Equiv.subLeft l).sum_comp _).symm
    have hneg : (∑ q : ZMod N, ZMod.stdAddChar (-((l - q) * m)) * α' (l - (l - q))) =
        ∑ q : ZMod N, ZMod.stdAddChar (-(l * m)) * (ZMod.stdAddChar (q * m) * α' q) :=
      Finset.sum_congr rfl fun q _ ↦ by
        rw [sub_sub_cancel, sub_mul, neg_sub, sub_eq_add_neg, add_comm,
          AddChar.map_add_eq_mul, mul_assoc]
    rw [hsub_sum, hneg, ← Finset.mul_sum]; congr 1
    refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun q ↦ ?_
    rw [Equiv.neg_apply, neg_mul, neg_neg (q * m), hα' q]
  rw [hswap]; simp_rw [hinner]
  have hprod : (∑ l : ZMod N, β' l * (ZMod.stdAddChar (-(l * m)) *
      ∑ q : ZMod N, ZMod.stdAddChar (-(q * m)) * α' q)) =
      (∑ q : ZMod N, ZMod.stdAddChar (-(q * m)) * α' q) *
        (∑ l : ZMod N, ZMod.stdAddChar (-(l * m)) * β' l) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hprod, circDFT_apply, circDFT_apply, ZMod.dft_apply, ZMod.dft_apply]
  simp_rw [smul_eq_mul]
  change (N : ℂ)⁻¹ * ((∑ x : ZMod N, ZMod.stdAddChar (-(x * m)) * α' x) *
      ∑ x : ZMod N, ZMod.stdAddChar (-(x * m)) * β' x) =
    (N : ℂ) * ((N : ℂ)⁻¹ * ∑ x : ZMod N, ZMod.stdAddChar (-(x * m)) * α' x) *
      ((N : ℂ)⁻¹ * ∑ x : ZMod N, ZMod.stdAddChar (-(x * m)) * β' x)
  field_simp [hN]

/-- Unique solvability of a symmetric circulant linear system via `circDFT` and `circIDFT`. -/
theorem rowCirculant_mulVec_eq_iff_circDFT {N : ℕ} [NeZero N] {α : Fin N → ℂ}
    (hα : ∀ p : Fin N, α (-p) = α p)
    (hα_ne : ∀ m : ZMod N, circDFT N (fun p ↦ α ⟨p.val, ZMod.val_lt p⟩) m ≠ 0)
    (x d : Fin N → ℂ) :
    Matrix.rowCirculant α *ᵥ x = d ↔
      x = fun ℓ ↦ circIDFT N
        (fun m ↦ circDFT N (fun p ↦ d ⟨p.val, ZMod.val_lt p⟩) m /
          ((N : ℂ) * circDFT N (fun p ↦ α ⟨p.val, ZMod.val_lt p⟩) m))
        (finToZMod N ℓ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let α' : ZMod N → ℂ := fun p ↦ α ⟨p.val, ZMod.val_lt p⟩
  let d' : ZMod N → ℂ := fun p ↦ d ⟨p.val, ZMod.val_lt p⟩
  let xhat : ZMod N → ℂ := fun m ↦ circDFT N d' m / ((N : ℂ) * circDFT N α' m)
  constructor
  · intro hmul
    have hdft : circDFT N (fun p ↦ x ⟨p.val, ZMod.val_lt p⟩) = xhat := by
      ext m
      have hm := congr_arg (fun v ↦ circDFT N (fun p ↦ v ⟨p.val, ZMod.val_lt p⟩) m) hmul
      rw [circDFT_rowCirculant_mulVec α x hα m] at hm
      exact eq_div_of_mul_eq (mul_ne_zero hN (hα_ne m)) (by simpa [mul_comm, α', d'] using hm)
    ext ℓ; have hinv := congr_fun (congr_arg (circIDFT N) hdft) (finToZMod N ℓ)
    rw [circIDFT_circDFT] at hinv; rwa [fin_mk_val_finToZMod ℓ] at hinv
  · rintro rfl
    have hx' : (fun p : ZMod N ↦
        (fun ℓ ↦ circIDFT N xhat (finToZMod N ℓ)) ⟨p.val, ZMod.val_lt p⟩) =
        circIDFT N xhat := funext fun p ↦ by dsimp only; rw [finToZMod_mk_val]
    have hdft : circDFT N (fun p ↦
        (Matrix.rowCirculant α *ᵥ fun ℓ ↦ circIDFT N xhat (finToZMod N ℓ))
          ⟨p.val, ZMod.val_lt p⟩) = circDFT N d' := by
      ext m; rw [circDFT_rowCirculant_mulVec α _ hα m, hx', circDFT_circIDFT]
      exact mul_div_cancel₀ _ (mul_ne_zero hN (hα_ne m))
    have hidft := congr_arg (circIDFT N) hdft
    rw [circIDFT_circDFT, circIDFT_circDFT] at hidft
    ext ℓ; have hℓ := congr_fun hidft (finToZMod N ℓ)
    dsimp only [d'] at hℓ; rwa [fin_mk_val_finToZMod ℓ] at hℓ

/-- The inverse DFT of the Fourier-coefficient ratio `D^{(m)} / (N B^{(m)})` is real-valued
whenever `α` is real and even and `d` is real. -/
theorem circIDFT_ratio_im_eq_zero_of_real {N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∀ p : Fin N, α (-p) = α p)
    (hα_ne : ∀ m : ZMod N, circDFT N (fun q ↦ (α ⟨q.val, ZMod.val_lt q⟩ : ℂ)) m ≠ 0)
    (d : Fin N → ℝ) (p : ZMod N) :
    (circIDFT N
      (fun m ↦ circDFT N (fun q ↦ (d ⟨q.val, ZMod.val_lt q⟩ : ℂ)) m /
        ((N : ℂ) * circDFT N (fun q ↦ (α ⟨q.val, ZMod.val_lt q⟩ : ℂ)) m)) p).im = 0 := by
  let α' : ZMod N → ℝ := fun q ↦ α ⟨q.val, ZMod.val_lt q⟩
  let d' : ZMod N → ℝ := fun q ↦ d ⟨q.val, ZMod.val_lt q⟩
  have hα' : ∀ q : ZMod N, α' (-q) = α' q := fun q ↦ by dsimp only [α']; rw [zmod_mk_neg_eq, hα]
  refine circIDFT_im_eq_zero_of_conj_neg (fun m ↦ ?_) p
  have hne_m : circDFT N (fun q ↦ (α' q : ℂ)) m ≠ 0 := hα_ne m
  have hevenB : circDFT N (fun q ↦ (α' q : ℂ)) (-m) = circDFT N (fun q ↦ (α' q : ℂ)) m :=
    circDFT_neg_of_even (fun q ↦ by exact_mod_cast hα' q) m
  rw [star_div₀, star_mul', Complex.star_def, Complex.conj_natCast, ← Complex.star_def,
    circDFT_ofReal_conj d' m, circDFT_ofReal_conj α' m, hevenB]

/-- Real unique solvability of a symmetric circulant linear system via `circDFT` and `circIDFT`. -/
theorem rowCirculant_mulVec_eq_iff_circDFT_real {N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∀ p : Fin N, α (-p) = α p)
    (hα_ne : ∀ m : ZMod N, circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m ≠ 0)
    (x d : Fin N → ℝ) :
    Matrix.rowCirculant α *ᵥ x = d ↔
      x = fun ℓ ↦ (circIDFT N
        (fun m ↦ circDFT N (fun p ↦ (d ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m /
          ((N : ℂ) * circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m))
        (finToZMod N ℓ)).re := by
  let αℂ : Fin N → ℂ := fun p ↦ (α p : ℂ)
  let xℂ : Fin N → ℂ := fun p ↦ (x p : ℂ)
  let dℂ : Fin N → ℂ := fun p ↦ (d p : ℂ)
  have hαℂ : ∀ p : Fin N, αℂ (-p) = αℂ p := fun p ↦ congrArg Complex.ofReal (hα p)
  have hmul_iff : Matrix.rowCirculant α *ᵥ x = d ↔ Matrix.rowCirculant αℂ *ᵥ xℂ = dℂ := by
    refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
    · simpa [Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, Complex.ofReal_sum, αℂ, xℂ,
        dℂ] using congrArg Complex.ofReal (congr_fun h i)
    · simpa [Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, Complex.re_sum, αℂ, xℂ,
        dℂ] using congrArg Complex.re (congr_fun h i)
  rw [hmul_iff, rowCirculant_mulVec_eq_iff_circDFT hαℂ hα_ne xℂ dℂ]
  refine ⟨fun hx ↦ funext fun ℓ ↦ by simpa [xℂ] using congr_arg Complex.re (congr_fun hx ℓ),
    fun hx ↦ funext fun ℓ ↦ Complex.ext (by simpa [xℂ] using congr_fun hx ℓ) (by
      change (x ℓ : ℂ).im = (circIDFT N _ (finToZMod N ℓ)).im
      rw [Complex.ofReal_im, circIDFT_ratio_im_eq_zero_of_real hα hα_ne d (finToZMod N ℓ)])⟩

/-- Odd-`N` real cosine-sum solvability for a symmetric circulant linear system with real even
right-hand side `d`. -/
theorem rowCirculant_mulVec_eq_iff_cosine_sum_of_odd {N : ℕ} [NeZero N] (hN : Odd N)
    {α : Fin N → ℝ} (hα : ∀ p : Fin N, α (-p) = α p)
    (hα_ne : ∀ m : ZMod N, circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m ≠ 0)
    {d : Fin N → ℝ} (hd : ∀ p : Fin N, d (-p) = d p) (x : Fin N → ℝ) :
    let xhat : ZMod N → ℝ := fun m ↦
      (circDFT N (fun p ↦ (d ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m /
        ((N : ℂ) * circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) m)).re
    Matrix.rowCirculant α *ᵥ x = d ↔
      x = fun ℓ ↦ xhat 0 + 2 * ∑ m ∈ Finset.Icc 1 ((N - 1) / 2),
        xhat m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)) := by
  intro xhat
  let α' : ZMod N → ℝ := fun p ↦ α ⟨p.val, ZMod.val_lt p⟩
  let d' : ZMod N → ℝ := fun p ↦ d ⟨p.val, ZMod.val_lt p⟩
  have hα' : ∀ q : ZMod N, α' (-q) = α' q := fun q ↦ by dsimp only [α']; rw [zmod_mk_neg_eq, hα]
  have hd' : ∀ q : ZMod N, d' (-q) = d' q := fun q ↦ by dsimp only [d']; rw [zmod_mk_neg_eq, hd]
  have hxhat_even : ∀ m : ZMod N, xhat (-m) = xhat m := fun m ↦ by
    dsimp only [xhat]; rw [circDFT_neg_of_even (fun q ↦ by exact_mod_cast hd' q) m,
      circDFT_neg_of_even (fun q ↦ by exact_mod_cast hα' q) m]
  have hxhat_eq : ∀ m : ZMod N, (xhat m : ℂ) =
      circDFT N (fun p ↦ (d' p : ℂ)) m / ((N : ℂ) * circDFT N (fun p ↦ (α' p : ℂ)) m) := by
    intro m; refine Complex.ext rfl ?_
    rw [← ofReal_re_circDFT_ofReal hd' m, ← ofReal_re_circDFT_ofReal hα' m]
    have hdiv : ((circDFT N (fun p ↦ (d' p : ℂ)) m).re : ℂ) /
        ((N : ℂ) * ((circDFT N (fun p ↦ (α' p : ℂ)) m).re : ℂ)) =
        (((circDFT N (fun p ↦ (d' p : ℂ)) m).re /
          ((N : ℝ) * (circDFT N (fun p ↦ (α' p : ℂ)) m).re) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, Complex.ofReal_im, Complex.ofReal_im]
  rw [rowCirculant_mulVec_eq_iff_circDFT_real hα hα_ne]
  have hfun : (fun ℓ ↦ (circIDFT N (fun m ↦ circDFT N (fun p ↦ (d' p : ℂ)) m /
      ((N : ℂ) * circDFT N (fun p ↦ (α' p : ℂ)) m)) (finToZMod N ℓ)).re) =
      fun ℓ ↦ xhat 0 + 2 * ∑ m ∈ Finset.Icc 1 ((N - 1) / 2),
        xhat m * Real.cos (2 * Real.pi * (m : ℝ) * (ℓ.val : ℝ) / (N : ℝ)) := by
    ext ℓ
    rw [show (fun m ↦ circDFT N (fun p ↦ (d' p : ℂ)) m /
        ((N : ℂ) * circDFT N (fun p ↦ (α' p : ℂ)) m)) = fun m ↦ (xhat m : ℂ) from
        funext fun m ↦ (hxhat_eq m).symm,
      circIDFT_ofReal_re_eq_cosine_sum_of_odd hN hxhat_even (finToZMod N ℓ), val_finToZMod]
  rw [hfun]

end CirculantSystems

/-! ### Eigenvalues, unitary diagonalization, and Euclidean condition number -/

section ConditionNumber

/-- The `m`-th real Fourier eigenvalue `N * Re(α^{(m)})` of a symmetric row-circulant matrix with
first row `α : Fin N → ℝ`. -/
noncomputable def circEigenvalue {N : ℕ} [NeZero N] (α : Fin N → ℝ) (m : Fin N) : ℝ :=
  (N : ℝ) * (circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) (m : ℕ)).re

/-- Function-level definitional formula for `circEigenvalue`. -/
theorem circEigenvalue_def {N : ℕ} [NeZero N] (α : Fin N → ℝ) :
    circEigenvalue α = fun m : Fin N ↦
      (N : ℝ) * (circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) (m : ℕ)).re := rfl

/-- Pointwise evaluation formula for `circEigenvalue`. -/
@[simp, grind =] theorem circEigenvalue_apply {N : ℕ} [NeZero N] (α : Fin N → ℝ) (m : Fin N) :
    circEigenvalue α m =
      (N : ℝ) * (circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) (m : ℕ)).re := rfl

/-- Cosine sum formula for `circEigenvalue`. -/
theorem circEigenvalue_eq_sum_cos {N : ℕ} [NeZero N] (α : Fin N → ℝ) (m : Fin N) :
    circEigenvalue α m = ∑ p : Fin N,
      α p * Real.cos (2 * Real.pi * (m.val : ℝ) * (p.val : ℝ) / (N : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [circEigenvalue_apply]
  have hm : ((m : ℕ) : ZMod N) = finToZMod N m := rfl
  rw [hm, circDFT_ofReal_re_eq_cos_sum, ← mul_assoc, mul_inv_cancel₀ hN, one_mul,
    val_finToZMod, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show ⟨(p.val : ZMod N).val, ZMod.val_lt (p.val : ZMod N)⟩ = p from
    Fin.ext (ZMod.val_natCast_of_lt p.isLt)]

/-- Evenness of `circEigenvalue` under index negation `m ↦ -m` in `Fin N`. -/
theorem circEigenvalue_neg {N : ℕ} [NeZero N] (α : Fin N → ℝ) (m : Fin N) :
    circEigenvalue α (-m) = circEigenvalue α m := by
  rw [circEigenvalue_apply, circEigenvalue_apply]
  have hm : (((-m : Fin N) : ℕ) : ZMod N) = -(finToZMod N m) := finToZMod_neg m
  have hconj := circDFT_ofReal_conj (fun p ↦ α ⟨p.val, ZMod.val_lt p⟩) (finToZMod N m)
  have hre := congr_arg Complex.re hconj
  rw [Complex.star_def, Complex.conj_re] at hre
  change (N : ℝ) * (circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) (((-m : Fin N) : ℕ))).re =
    (N : ℝ) * (circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) (finToZMod N m)).re
  rw [hm, hre]

/-- For an even real sequence `α`, `(circEigenvalue α m : ℂ)` equals the exact scaled DFT
`N * circDFT N α_ℂ m`. -/
theorem ofReal_circEigenvalue_of_even {N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∀ p : Fin N, α (-p) = α p) (m : Fin N) :
    (circEigenvalue α m : ℂ) =
      (N : ℂ) * circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ)) (m : ℕ) := by
  have hα_z : ∀ p : ZMod N, α ⟨(-p).val, ZMod.val_lt (-p)⟩ = α ⟨p.val, ZMod.val_lt p⟩ :=
    fun p ↦ by rw [zmod_mk_neg_eq, hα]
  rw [circEigenvalue_apply, Complex.ofReal_mul, Complex.ofReal_natCast,
    ofReal_re_circDFT_ofReal hα_z]

private lemma eval_circulantPoly_exp_of_even {N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∀ p : Fin N, α (-p) = α p) (m : Fin N) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    let r : ℂ := Complex.exp ((s : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ)))
    r ^ N = 1 ∧
      (Matrix.circulantPoly (fun p : Fin N ↦ (α p : ℂ))).eval r = (circEigenvalue α m : ℂ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  intro r
  have hr_pow : r ^ N = 1 := by
    dsimp only [r]; rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * ((s : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))) =
        ((s * (m.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hN]; push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨hr_pow, ?_⟩
  have hα_z : ∀ p : ZMod N, (α ⟨(-p).val, ZMod.val_lt (-p)⟩ : ℂ) =
      (α ⟨p.val, ZMod.val_lt p⟩ : ℂ) := fun p ↦ by rw [zmod_mk_neg_eq, hα]
  have hdft_eq : (N : ℂ) * circDFT N (fun p ↦ (α ⟨p.val, ZMod.val_lt p⟩ : ℂ))
      (((-s * (m.val : ℤ)) : ℤ) : ZMod N) = (circEigenvalue α m : ℂ) := by
    rw [ofReal_circEigenvalue_of_even hα m]
    rcases hs with rfl | rfl
    · rw [show (((-(1 : ℤ) * (m.val : ℤ)) : ℤ) : ZMod N) = -((m : ℕ) : ZMod N) by push_cast; ring,
        circDFT_neg_of_even hα_z]
    · rw [show (((-(-1 : ℤ) * (m.val : ℤ)) : ℤ) : ZMod N) = ((m : ℕ) : ZMod N) by push_cast; ring]
  rw [← hdft_eq, circDFT_intCast_eq_sum_range, ← mul_assoc, mul_inv_cancel₀ hN, one_mul,
    Matrix.eval_circulantPoly, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show (⟨((p : ℕ) : ZMod N).val, ZMod.val_lt ((p : ℕ) : ZMod N)⟩ : Fin N) = p from
    Fin.ext (ZMod.val_natCast_of_lt p.isLt)]
  congr 1; dsimp only [r]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Every even sequence `α : Fin N → R` defines a symmetric row-circulant matrix. -/
theorem isSymm_rowCirculant_of_even {R : Type*} {N : ℕ} (α : Fin N → R)
    (hα : ∀ p : Fin N, α (-p) = α p) : (Matrix.rowCirculant α).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_rowCirculant, Matrix.rowCirculant_eq_circulant_neg]
  congr 1; ext p; exact (hα p).symm

/-- Real cosine eigenvector identity for symmetric real row-circulant matrices. -/
theorem rowCirculant_mulVec_cos {N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∀ p : Fin N, α (-p) = α p) (m : Fin N) :
    Matrix.rowCirculant α *ᵥ
        (fun k : Fin N ↦ Real.cos (2 * Real.pi * (m.val : ℝ) * (k.val : ℝ) / (N : ℝ))) =
      circEigenvalue α m •
        (fun k : Fin N ↦ Real.cos (2 * Real.pi * (m.val : ℝ) * (k.val : ℝ) / (N : ℝ))) := by
  let r : ℂ := Complex.exp (((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ)))
  obtain ⟨hr_pow, heval⟩ := eval_circulantPoly_exp_of_even hα m (-1) (Or.inr rfl)
  have hpow_re : ∀ k : Fin N, (r ^ (k : ℕ)).re =
      Real.cos (2 * Real.pi * (m.val : ℝ) * (k.val : ℝ) / (N : ℝ)) := fun k ↦ by
    dsimp only [r]; rw [← Complex.exp_nat_mul]
    have harg : (k : ℕ) * (((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ))) =
        ((-(2 * Real.pi * (m.val : ℝ) * (k.val : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hvec := Matrix.rowCirculant_mulVec_pow hr_pow (fun p ↦ (α p : ℂ))
  rw [heval] at hvec; ext k
  have hk := congr_arg Complex.re (congr_fun hvec k)
  simp only [Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, Complex.re_sum,
    Complex.re_ofReal_mul, Pi.smul_apply, smul_eq_mul] at hk
  simp only [r, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hpow_re
  simpa [Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, hpow_re, Pi.smul_apply,
    smul_eq_mul] using hk

/-- Unitary Fourier diagonalization of the complexification of a real symmetric row-circulant
matrix by `Matrix.unitaryDFT1D N`. -/
theorem rowCirculant_map_ofReal_eq_unitary_diagonal {N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∀ p : Fin N, α (-p) = α p) :
    (Matrix.rowCirculant α).map Complex.ofReal = (Matrix.unitaryDFT1D N)ᴴ *
      Matrix.diagonal (fun m : Fin N ↦ (circEigenvalue α m : ℂ)) * Matrix.unitaryDFT1D N := by
  have hcol : (Matrix.rowCirculant α).map Complex.ofReal * (Matrix.unitaryDFT1D N)ᴴ =
      (Matrix.unitaryDFT1D N)ᴴ * Matrix.diagonal (fun m : Fin N ↦ (circEigenvalue α m : ℂ)) := by
    ext i m
    let r : ℂ := Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I * (m.val : ℂ) / (N : ℂ)))
    obtain ⟨hr_pow, heval⟩ := eval_circulantPoly_exp_of_even hα m 1 (Or.inl rfl)
    have hF_col : (fun k : Fin N ↦ (Matrix.unitaryDFT1D N)ᴴ k m) =
        (Real.sqrt N : ℂ)⁻¹ • (fun k : Fin N ↦ r ^ (k : ℕ)) := by
      ext k; rw [Matrix.conjTranspose_apply, Matrix.unitaryDFT1D_apply, Pi.smul_apply, smul_eq_mul,
        star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        Complex.star_def, ← Complex.exp_conj]
      congr 2; simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, map_natCast]
      dsimp only [r]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hmulVec := Matrix.rowCirculant_mulVec_pow hr_pow (fun p ↦ (α p : ℂ))
    rw [heval] at hmulVec
    have hcol_m : ((Matrix.rowCirculant α).map Complex.ofReal * (Matrix.unitaryDFT1D N)ᴴ) i m =
        (Matrix.rowCirculant (fun p ↦ (α p : ℂ)) *ᵥ
          fun k : Fin N ↦ (Matrix.unitaryDFT1D N)ᴴ k m) i := by
      rw [Matrix.map_rowCirculant, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol_m, hF_col, Matrix.mulVec_smul, hmulVec, smul_comm, ← hF_col, Matrix.mul_diagonal]
    simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  calc
    (Matrix.rowCirculant α).map Complex.ofReal
        = (Matrix.rowCirculant α).map Complex.ofReal *
            ((Matrix.unitaryDFT1D N)ᴴ * Matrix.unitaryDFT1D N) := by
          rw [Matrix.conjTranspose_mul_unitaryDFT1D, Matrix.mul_one]
    _ = ((Matrix.rowCirculant α).map Complex.ofReal * (Matrix.unitaryDFT1D N)ᴴ) *
          Matrix.unitaryDFT1D N := (Matrix.mul_assoc _ _ _).symm
    _ = (Matrix.unitaryDFT1D N)ᴴ *
          Matrix.diagonal (fun m : Fin N ↦ (circEigenvalue α m : ℂ)) *
          Matrix.unitaryDFT1D N := by rw [hcol]

private lemma l2_opNorm_map_ofReal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  let Tℝ := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) A
  let Tℂ := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (A.map Complex.ofReal)
  refine le_antisymm ?_ ?_
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z ↦ ?_
    let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ (z i).re
    let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ (z i).im
    have hnorm_z : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [x, y, sq]
    have hnorm_Az : ‖Tℂ z‖ ^ 2 = ‖Tℝ x‖ ^ 2 + ‖Tℝ y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : (Tℂ z i).re = Tℝ x i := by
        simp [Tℂ, Tℝ, Matrix.mulVec, dotProduct, Complex.re_sum, x]
      have him : (Tℂ z i).im = Tℝ y i := by
        simp [Tℂ, Tℝ, Matrix.mulVec, dotProduct, Complex.im_sum, y]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; simp [sq]
    have hAx : ‖Tℝ x‖ ≤ ‖A‖ * ‖x‖ := by simpa [Matrix.cstar_norm_def] using Tℝ.le_opNorm x
    have hAy : ‖Tℝ y‖ ≤ ‖A‖ * ‖y‖ := by simpa [Matrix.cstar_norm_def] using Tℝ.le_opNorm y
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    calc
      ‖Tℂ z‖ ^ 2 = ‖Tℝ x‖ ^ 2 + ‖Tℝ y‖ ^ 2 := hnorm_Az
      _ ≤ (‖A‖ * ‖x‖) ^ 2 + (‖A‖ * ‖y‖) ^ 2 := add_le_add
          (pow_le_pow_left₀ (norm_nonneg _) hAx 2) (pow_le_pow_left₀ (norm_nonneg _) hAy 2)
      _ = ‖A‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
      _ = (‖A‖ * ‖z‖) ^ 2 := by rw [← hnorm_z]; ring
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A.map Complex.ofReal)) fun x ↦ ?_
    let xℂ : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 fun i ↦ (x i : ℂ)
    have hnorm_x : ‖xℂ‖ = ‖x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [EuclideanSpace.norm_sq_eq, xℂ])
    have hnorm_Ax : ‖Tℝ x‖ = ‖Tℂ xℂ‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : Tℂ xℂ i = ((Tℝ x i : ℝ) : ℂ) := by
        simp [Tℂ, Tℝ, Matrix.mulVec, dotProduct, Complex.ofReal_sum, xℂ]
      rw [hi, Complex.norm_real]
    rw [hnorm_Ax, ← hnorm_x]
    simpa [Matrix.cstar_norm_def] using Tℂ.le_opNorm xℂ

private lemma l2_opNorm_conjTranspose_unitaryDFT1D_diagonal {N : ℕ} [NeZero N] (d : Fin N → ℂ) :
    ‖(Matrix.unitaryDFT1D N)ᴴ * Matrix.diagonal d * Matrix.unitaryDFT1D N‖ = ‖d‖ := by
  have hU : Matrix.unitaryDFT1D N ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (Matrix.conjTranspose_mul_unitaryDFT1D N)
  have hUs : (Matrix.unitaryDFT1D N)ᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ := Unitary.star_mem hU
  change ‖((⟨(Matrix.unitaryDFT1D N)ᴴ, hUs⟩ : unitary (Matrix (Fin N) (Fin N) ℂ)) :
      Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal d *
      ((⟨Matrix.unitaryDFT1D N, hU⟩ : unitary (Matrix (Fin N) (Fin N) ℂ)) :
        Matrix (Fin N) (Fin N) ℂ)‖ = ‖d‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]

private lemma pi_norm_ofReal_eq_sup' {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    ‖(fun m : Fin N ↦ (f m : ℂ))‖ =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun m : Fin N ↦ |f m|) := by
  have hnonneg : 0 ≤ Finset.sup' Finset.univ Finset.univ_nonempty (fun m : Fin N ↦ |f m|) :=
    (abs_nonneg (f 0)).trans (Finset.le_sup' (fun m : Fin N ↦ |f m|) (Finset.mem_univ 0))
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hnonneg).mpr fun m ↦ ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ ?_)
  · rw [Complex.norm_real]; exact Finset.le_sup' (fun k : Fin N ↦ |f k|) (Finset.mem_univ m)
  · rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact norm_le_pi_norm (fun k : Fin N ↦ (f k : ℂ)) m

private lemma unitary_diagonal_mul_inv {N : ℕ} [NeZero N] (d dInv : Fin N → ℂ)
    (h1 : ∀ m : Fin N, d m * dInv m = 1) :
    ((Matrix.unitaryDFT1D N)ᴴ * Matrix.diagonal d * Matrix.unitaryDFT1D N) *
        ((Matrix.unitaryDFT1D N)ᴴ * Matrix.diagonal dInv * Matrix.unitaryDFT1D N) = 1 := by
  let F := Matrix.unitaryDFT1D N
  have hdiag : Matrix.diagonal d * Matrix.diagonal dInv = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Matrix.diagonal_mul_diagonal, show (fun i : Fin N ↦ d i * dInv i) = fun _ ↦ 1 from
      funext h1, Matrix.diagonal_one]
  calc
    (Fᴴ * Matrix.diagonal d * F) * (Fᴴ * Matrix.diagonal dInv * F)
        = Fᴴ * (Matrix.diagonal d * ((F * Fᴴ) * (Matrix.diagonal dInv * F))) := by
          simp only [Matrix.mul_assoc]
    _ = Fᴴ * ((Matrix.diagonal d * Matrix.diagonal dInv) * F) := by
          rw [show F * Fᴴ = 1 from Matrix.unitaryDFT1D_mul_conjTranspose N,
            Matrix.one_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hdiag, Matrix.one_mul, Matrix.conjTranspose_mul_unitaryDFT1D N]

/-- Exact `ℓ₂` operator norm of a real symmetric row-circulant matrix in terms of its Fourier
eigenvalues. -/
theorem l2_opNorm_rowCirculant_eq_sup {N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∀ p : Fin N, α (-p) = α p) :
    ‖Matrix.rowCirculant α‖ =
      Finset.sup' Finset.univ Finset.univ_nonempty (fun m : Fin N ↦ |circEigenvalue α m|) := by
  rw [← l2_opNorm_map_ofReal, rowCirculant_map_ofReal_eq_unitary_diagonal hα,
    l2_opNorm_conjTranspose_unitaryDFT1D_diagonal, pi_norm_ofReal_eq_sup']

/-- A real symmetric row-circulant matrix with all Fourier eigenvalues nonzero is invertible. -/
theorem isUnit_rowCirculant_of_circEigenvalue_ne_zero {N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∀ p : Fin N, α (-p) = α p) (h_ne : ∀ m : Fin N, circEigenvalue α m ≠ 0) :
    IsUnit (Matrix.rowCirculant α) := by
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.rowCirculant α
  have hmulℂ : A.map Complex.ofReal * ((Matrix.unitaryDFT1D N)ᴴ *
      Matrix.diagonal (fun m ↦ (circEigenvalue α m : ℂ)⁻¹) * Matrix.unitaryDFT1D N) = 1 := by
    rw [rowCirculant_map_ofReal_eq_unitary_diagonal hα]
    exact unitary_diagonal_mul_inv _ _ fun m ↦
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (h_ne m))
  have hdetℂ : (A.map Complex.ofReal).det ≠ 0 := fun h0 ↦ by
    have hdet := congrArg Matrix.det hmulℂ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet; exact zero_ne_one hdet
  have hdetℝ : A.det ≠ 0 := fun h0 ↦ hdetℂ (by
    have hmap : A.map Complex.ofReal = (RingHom.mapMatrix Complex.ofRealHom) A := rfl
    rw [hmap, ← RingHom.map_det, h0, map_zero])
  exact A.isUnit_iff_isUnit_det.mpr hdetℝ.isUnit

/-- Exact `ℓ₂` operator norm of the inverse of a nonsingular real symmetric row-circulant
matrix. -/
theorem l2_opNorm_inv_rowCirculant_eq_inv_inf {N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∀ p : Fin N, α (-p) = α p) (h_ne : ∀ m : Fin N, circEigenvalue α m ≠ 0) :
    ‖(Matrix.rowCirculant α)⁻¹‖ =
      (Finset.inf' Finset.univ Finset.univ_nonempty (fun m : Fin N ↦ |circEigenvalue α m|))⁻¹ := by
  let A : Matrix (Fin N) (Fin N) ℝ := Matrix.rowCirculant α
  let dInv : Fin N → ℂ := fun m ↦ (circEigenvalue α m : ℂ)⁻¹
  let Bℂ : Matrix (Fin N) (Fin N) ℂ :=
    (Matrix.unitaryDFT1D N)ᴴ * Matrix.diagonal dInv * Matrix.unitaryDFT1D N
  have hdetA : IsUnit A.det :=
    A.isUnit_iff_isUnit_det.mp (isUnit_rowCirculant_of_circEigenvalue_ne_zero hα h_ne)
  have hmap_mul : A.map Complex.ofReal * A⁻¹.map Complex.ofReal = 1 := by
    have h1 := congrArg (RingHom.mapMatrix Complex.ofRealHom) (Matrix.mul_nonsing_inv A hdetA)
    rw [map_mul, map_one] at h1
    change A.map ⇑Complex.ofRealHom * A⁻¹.map ⇑Complex.ofRealHom = 1 at h1; exact h1
  have hBA : Bℂ * A.map Complex.ofReal = 1 := by
    rw [rowCirculant_map_ofReal_eq_unitary_diagonal hα]
    exact unitary_diagonal_mul_inv dInv _ fun m ↦
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (h_ne m))
  have hAinv_map : A⁻¹.map Complex.ofReal = Bℂ := by
    calc A⁻¹.map Complex.ofReal = (Bℂ * A.map Complex.ofReal) * A⁻¹.map Complex.ofReal := by
          rw [hBA, Matrix.one_mul]
      _ = Bℂ * (A.map Complex.ofReal * A⁻¹.map Complex.ofReal) := Matrix.mul_assoc _ _ _
      _ = Bℂ := by rw [hmap_mul, Matrix.mul_one]
  have hnorm_inv : ‖A⁻¹‖ = Finset.sup' Finset.univ Finset.univ_nonempty
      (fun m : Fin N ↦ |(circEigenvalue α m)⁻¹|) := by
    rw [← l2_opNorm_map_ofReal A⁻¹, hAinv_map]
    dsimp only [Bℂ, dInv]; rw [l2_opNorm_conjTranspose_unitaryDFT1D_diagonal]
    rw [show (fun m : Fin N ↦ (circEigenvalue α m : ℂ)⁻¹) =
      fun m : Fin N ↦ (((circEigenvalue α m)⁻¹ : ℝ) : ℂ) from
        funext fun m ↦ (Complex.ofReal_inv _).symm, pi_norm_ofReal_eq_sup']
  rw [hnorm_inv]
  let I : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty (fun m : Fin N ↦ |circEigenvalue α m|)
  let S : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty
    (fun m : Fin N ↦ |(circEigenvalue α m)⁻¹|)
  have hI_pos : 0 < I :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦ abs_pos.mpr (h_ne m)
  have hS_pos : 0 < S := (abs_pos.mpr (inv_ne_zero (h_ne 0))).trans_le
    (Finset.le_sup' (fun m : Fin N ↦ |(circEigenvalue α m)⁻¹|) (Finset.mem_univ 0))
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ ?_)
    ((inv_le_comm₀ hI_pos hS_pos).mpr (Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_))
  · rw [abs_inv]
    exact inv_anti₀ hI_pos (Finset.inf'_le (fun k : Fin N ↦ |circEigenvalue α k|)
      (Finset.mem_univ m))
  · refine (inv_le_comm₀ hS_pos (abs_pos.mpr (h_ne m))).mpr ?_
    rw [← abs_inv]
    exact Finset.le_sup' (fun k : Fin N ↦ |(circEigenvalue α k)⁻¹|) (Finset.mem_univ m)

/-- Exact Euclidean (`ℓ₂`) condition number formula for a nonsingular real symmetric
row-circulant matrix:
`(Matrix.rowCirculant α).l2CondNumber = (sup_m |λ_m|) / (inf_m |λ_m|)`. -/
theorem l2CondNumber_rowCirculant_eq {N : ℕ} [NeZero N] {α : Fin N → ℝ}
    (hα : ∀ p : Fin N, α (-p) = α p) (h_ne : ∀ m : Fin N, circEigenvalue α m ≠ 0) :
    (Matrix.rowCirculant α).l2CondNumber =
      (Finset.sup' Finset.univ Finset.univ_nonempty (fun m : Fin N ↦ |circEigenvalue α m|)) /
        (Finset.inf' Finset.univ Finset.univ_nonempty (fun m : Fin N ↦ |circEigenvalue α m|)) := by
  rw [Matrix.l2CondNumber_def, l2_opNorm_rowCirculant_eq_sup hα,
    l2_opNorm_inv_rowCirculant_eq_inv_inf hα h_ne, div_eq_mul_inv]

/-- Concrete `Fin 3` witness verifying `l2CondNumber_rowCirculant_eq` on the symmetric circulant
matrix with first row `![2, 1, 1]` (eigenvalues `4, 1, 1`, Euclidean condition number `4`). -/
theorem l2CondNumber_rowCirculant_finThree_witness :
    let α : Fin 3 → ℝ := ![2, 1, 1]
    (∀ p : Fin 3, α (-p) = α p) ∧ (Matrix.rowCirculant α).IsSymm ∧
      circEigenvalue α 0 = 4 ∧ circEigenvalue α 1 = 1 ∧ circEigenvalue α 2 = 1 ∧
      (Matrix.rowCirculant α).l2CondNumber = 4 := by
  intro α
  have hα : ∀ p : Fin 3, α (-p) = α p := fun p ↦ by fin_cases p <;> rfl
  have hsymm : (Matrix.rowCirculant α).IsSymm := isSymm_rowCirculant_of_even α hα
  have heig0 : circEigenvalue α 0 = 4 := by
    rw [circEigenvalue_eq_sum_cos, Fin.sum_univ_three]; simp [α]; norm_num
  have heig1 : circEigenvalue α 1 = 1 := by
    let ω : ℂ := Complex.exp (((-1 : ℤ) : ℂ) *
      (2 * Real.pi * Complex.I * ((1 : Fin 3).val : ℂ) / (3 : ℂ)))
    obtain ⟨hω3, heval⟩ := eval_circulantPoly_exp_of_even hα 1 (-1) (Or.inr rfl)
    change ω ^ 3 = 1 at hω3
    change (Matrix.circulantPoly (fun p : Fin 3 ↦ (α p : ℂ))).eval ω =
      (circEigenvalue α 1 : ℂ) at heval
    have hω_ne : ω ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
      have hk_eq : -(2 * Real.pi * Complex.I / 3) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        simpa [ω] using hk
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hk_real : (k : ℝ) = -1 / 3 := by
        have hk_rat : (k : ℂ) = (-1 / 3 : ℂ) :=
          mul_right_cancel₀ h2piI (by linear_combination -hk_eq)
        simpa using congrArg Complex.re hk_rat
      have hmul3 : (3 * k : ℤ) = -1 := by
        exact_mod_cast (show ((3 * k : ℤ) : ℝ) = (-1 : ℝ) by push_cast; linarith)
      omega
    have hgeom : 1 + ω + ω ^ 2 = 0 := by
      have hfac : (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
      rw [hω3, sub_self] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
    have heval_sum : (Matrix.circulantPoly (fun p : Fin 3 ↦ (α p : ℂ))).eval ω =
        2 + ω + ω ^ 2 := by rw [Matrix.eval_circulantPoly, Fin.sum_univ_three]; simp [α]
    exact_mod_cast (show (circEigenvalue α 1 : ℂ) = 1 by
      rw [← heval, heval_sum]; linear_combination hgeom)
  have heig2 : circEigenvalue α 2 = 1 := by
    rw [← show (-1 : Fin 3) = 2 by decide, circEigenvalue_neg, heig1]
  have heig : ∀ m : Fin 3, circEigenvalue α m = if m = 0 then 4 else 1 := fun m ↦ by
    fin_cases m
    · change circEigenvalue α 0 = _; rw [heig0]; norm_num
    · change circEigenvalue α 1 = _; rw [heig1]; norm_num
    · change circEigenvalue α 2 = _; rw [heig2]; norm_num
  have hne : ∀ m : Fin 3, circEigenvalue α m ≠ 0 := fun m ↦ by
    rw [heig m]; split_ifs <;> norm_num
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty
      (fun m : Fin 3 ↦ |circEigenvalue α m|) = 4 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun m _ ↦ by
      rw [heig m]; split_ifs <;> norm_num) ?_
    have h0 := Finset.le_sup' (fun m : Fin 3 ↦ |circEigenvalue α m|) (Finset.mem_univ 0)
    rw [heig0] at h0; exact (by norm_num : (4 : ℝ) ≤ |4|).trans h0
  have hinf : Finset.inf' Finset.univ Finset.univ_nonempty
      (fun m : Fin 3 ↦ |circEigenvalue α m|) = 1 := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ by
      rw [heig m]; split_ifs <;> norm_num)
    have h1 := Finset.inf'_le (fun m : Fin 3 ↦ |circEigenvalue α m|) (Finset.mem_univ 1)
    rw [heig1] at h1; exact h1.trans (by norm_num : |(1 : ℝ)| ≤ 1)
  exact ⟨hα, hsymm, heig0, heig1, heig2, by
    rw [l2CondNumber_rowCirculant_eq hα hne, hsup, hinf]; norm_num⟩

end ConditionNumber

end Papers.arxiv_2404_07914
