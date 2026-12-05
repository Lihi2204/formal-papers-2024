module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark K. Transtrum, Gus L. W. Hart, Tyler J.
   Jarvis, Jared P. Whitehead, "eGAD! double descent is explained by Generalized Aliasing
   Decomposition", arXiv:2408.08294, https://arxiv.org/abs/2408.08294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2408_08294.InterlacingAndMain

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Applications: Vandermonde, Discrete Fourier Aliasing, and Cluster Expansion

Formalizes the polynomial Vandermonde, unit-circle conditioning, discrete Fourier series aliasing
(finite-block and bi-infinite), and materials cluster-expansion basis applications of
`arXiv:2408.08294` (Sections 2.1, 3.2, 3.4, and 4.1.3):

- **Vandermonde (`sec:aliasing`, `sec:conditioning`)**: `monomialDesignMatrix`,
  `monomialDesignMatrix_eq_vandermonde`, `monomialDesignMatrix_eq_rectVandermonde`,
  `isUnit_monomialDesignMatrix_iff_injective`, `dataInsufficiencyOp_monomialDesignMatrix_eq_zero`.
- **Discrete Fourier (`sec:Fourier`, `sec:conditioning`)**: `fourierRoot`, `fourierDesignMatrix`,
  `fourierInvMatrix`, `fourierTailBlockMatrix`, `fourierModeCol`, `fourier_mode_periodic`,
  `fourier_mode_periodic_int`, `fourierDesignMatrix_pinv_mulVec_fourierModeCol`,
  `hasSum_fourierAliasing_biinfinite`, `fourierDesignMatrix_pinv_mul_self`,
  `fourierDesignMatrix_conjTranspose_mul_self`, `fourierDesignMatrix_cond_eq_one`,
  `fourierAliasingMatrix_apply`, `fourierAliasingMatrix_mulVec`,
  `l2_opNorm_fourierAliasingMatrix`, `aliasingOp_fourier_apply`,
  and `erratum_fourier_biinfinite_norm_gt_one`.
- **Cluster expansion (`sec:realworld`, `\label{eq:CE}`)**: `clusterBasis`, `clusterExpansion`,
  `sum_star_clusterBasis_mul`.
- **Witness**: `fourier_aliasing_modeFolding_witness_two_two`.

## Source correspondence

- Section `\ref{sec:aliasing}` (`\label{eq:Vandermonde}`): `monomialDesignMatrix`,
  `monomialDesignMatrix_eq_vandermonde`, `monomialDesignMatrix_eq_rectVandermonde`,
  `det_monomialDesignMatrix_ne_zero_iff_injective`, `isUnit_monomialDesignMatrix_iff_injective`,
  `mulVec_injective_monomialDesignMatrix`, `toEuclideanLin_injective_monomialDesignMatrix`,
  `dataInsufficiencyOp_monomialDesignMatrix_eq_zero`.
- Section `\ref{sec:Fourier}` (`main.tex:804–829`): `fourierRoot`, `fourierDesignMatrix`,
  `fourierInvMatrix`, `fourierTailBlockMatrix`, `fourierModeCol`, `fourierDesignMatrix_pinv`,
  `fourierDesignMatrix_pinv_mul_self`, `fourier_mode_periodic`, `fourier_mode_periodic_int`,
  `fourierModeCol_add_int_mul`, `fourierDesignMatrix_pinv_mulVec_fourierModeCol`,
  `hasSum_fourierAliasing_biinfinite`, `fourierTailBlockMatrix_eq_fourierDesignMatrix`,
  `fourierAliasingMatrix_apply`, `fourierAliasingMatrix_mulVec`, `l2_opNorm_fourierAliasingMatrix`,
  `l2_opNorm_fourierAliasingMatrix_one`, `aliasingOp_fourier_apply`.
- Section `\ref{sec:conditioning}` (unit-circle conditioning, footnote 4):
  `fourierDesignMatrix_conjTranspose_mul_self`, `l2_opNorm_fourierDesignMatrix`,
  `l2_opNorm_fourierInvMatrix`, `fourierDesignMatrix_cond_eq_one`.
- Section `\ref{sec:realworld}` (`\label{eq:CE}`, `main.tex:946–955`): `clusterBasis`,
  `clusterExpansion`, `sum_star_clusterBasis_mul`.

## Formalization notes

- Sections `\ref{sec:Fourier}` (`main.tex:820–827`) and `\ref{sec:discussion}` (`main.tex:1010`)
  state that the aliasing operator `A = (⋯ I_n  I_n  I_n ⋯)` for the discrete Fourier series
  has induced `ℓ²` operator norm `‖A‖ = 1`. In the `ℓ²` operator norm, `K` copies of `I_n` have
  exact norm `√K`, which equals `1` for `K = 1` block (`l2_opNorm_fourierAliasingMatrix_one`) but
  satisfies `‖A‖ = √K > 1` for every `K ≥ 2` (`erratum_fourier_biinfinite_norm_gt_one`) and
  diverges as `K → ∞`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2408_08294

private lemma l2_opNorm_one_eq_one {𝕜 α : Type*} [RCLike 𝕜] [Fintype α] [DecidableEq α]
    [Nonempty α] : ‖(1 : Matrix α α 𝕜)‖ = 1 := by
  refine le_antisymm Matrix.l2_opNorm_one_le ?_
  obtain ⟨i₀⟩ := ‹Nonempty α›
  let e : EuclideanSpace 𝕜 α := WithLp.toLp 2 (Pi.single i₀ (1 : 𝕜))
  have he : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by simp [e]
    exact (sq_eq_one_iff.mp hsq).resolve_right fun h ↦ by linarith [norm_nonneg e]
  have hle := (1 : Matrix α α 𝕜).l2_opNorm_mulVec e
  rw [Matrix.one_mulVec] at hle
  change ‖e‖ ≤ ‖(1 : Matrix α α 𝕜)‖ * ‖e‖ at hle
  rwa [he, mul_one] at hle

/-! ### 1. Vandermonde Monomial Design Matrix -/

section VandermondeDesign

/-- Rectangular monomial design matrix `(M_TM)_{i,j} = t_i ^ j` for polynomial regression. -/
def monomialDesignMatrix {R : Type*} [Semiring R] {n m : ℕ} (t : Fin n → R) :
    Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j ↦ t i ^ j.1

/-- Defining equation for `monomialDesignMatrix`. -/
theorem monomialDesignMatrix_def {R : Type*} [Semiring R] {n m : ℕ} (t : Fin n → R) :
    monomialDesignMatrix (m := m) t = Matrix.of fun i j ↦ t i ^ j.1 := by rfl

@[simp, grind =]
theorem monomialDesignMatrix_apply {R : Type*} [Semiring R] {n m : ℕ} (t : Fin n → R)
    (i : Fin n) (j : Fin m) : monomialDesignMatrix (m := m) t i j = t i ^ j.1 := by rfl

/-- When `m = n`, `monomialDesignMatrix t` coincides with `Matrix.vandermonde t`. -/
theorem monomialDesignMatrix_eq_vandermonde {R : Type*} [CommRing R] {n : ℕ} (t : Fin n → R) :
    monomialDesignMatrix (m := n) t = Matrix.vandermonde t := by
  ext i j; simp [Matrix.vandermonde_apply]

/-- Over a commutative ring, `monomialDesignMatrix (m := m) t` coincides with Mathlib's
`Matrix.rectVandermonde t 1 m`. -/
theorem monomialDesignMatrix_eq_rectVandermonde {R : Type*} [CommRing R] {n m : ℕ}
    (t : Fin n → R) :
    monomialDesignMatrix (m := m) t = Matrix.rectVandermonde t 1 m := by
  ext i j
  simp [Matrix.rectVandermonde_apply]

/-- Square monomial design matrix has nonzero determinant iff `t` is injective. -/
theorem det_monomialDesignMatrix_ne_zero_iff_injective {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (t : Fin n → R) :
    (monomialDesignMatrix (m := n) t).det ≠ 0 ↔ Function.Injective t := by
  rw [monomialDesignMatrix_eq_vandermonde, Matrix.det_vandermonde_ne_zero_iff]

/-- Over a field, the square monomial design matrix is invertible iff `t` is injective. -/
theorem isUnit_monomialDesignMatrix_iff_injective {K : Type*} [Field K] {n : ℕ}
    (t : Fin n → K) : IsUnit (monomialDesignMatrix (m := n) t) ↔ Function.Injective t := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_monomialDesignMatrix_ne_zero_iff_injective]

/-- For `m ≤ n` distinct nodes, the `n × m` monomial design matrix has injective `mulVec`. -/
theorem mulVec_injective_monomialDesignMatrix {K : Type*} [Field K] {n m : ℕ} (hm : m ≤ n)
    {t : Fin n → K} (ht : Function.Injective t) :
    Function.Injective (monomialDesignMatrix (m := m) t).mulVec := by
  intro x y hxy
  suffices hzero : x - y = 0 from sub_eq_zero.mp hzero
  have hv : monomialDesignMatrix (m := m) t *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let t' : Fin m → K := fun i ↦ t ⟨i.1, by omega⟩
  have ht' : Function.Injective t' := fun a b hab ↦
    Fin.ext (by simpa [t'] using congrArg Fin.val (ht hab))
  refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero ht' fun i ↦ ?_
  simpa [t', Matrix.mulVec, dotProduct] using congrFun hv ⟨i.1, by omega⟩

/-- Distinct real training nodes with `m ≤ n` induce an injective Euclidean design map. -/
theorem toEuclideanLin_injective_monomialDesignMatrix {n m : ℕ} (hm : m ≤ n)
    {t : Fin n → ℝ} (ht : Function.Injective t) :
    Function.Injective (monomialDesignMatrix (m := m) t).toEuclideanLin := by
  intro x y hxy
  apply WithLp.ofLp_injective 2
  refine mulVec_injective_monomialDesignMatrix hm ht ?_
  simpa [Matrix.toEuclideanLin] using congrArg WithLp.ofLp hxy

/-- For `m ≤ n` distinct training nodes, GAD data insufficiency vanishes (`P_N = 0`). -/
theorem dataInsufficiencyOp_monomialDesignMatrix_eq_zero
    {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n m : ℕ}
    (L : WithLp 2 (EuclideanSpace ℝ (Fin m) × U) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × V))
    {LTM_plus : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hm : m ≤ n) {t : Fin n → ℝ} (ht : Function.Injective t)
    (hL : blockTM L = (monomialDesignMatrix (m := m) t).toEuclideanLin.toContinuousLinearMap)
    (hmp : LinearMap.IsMoorePenroseInverse
      (blockTM L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      (LTM_plus : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))) :
    dataInsufficiencyOp L LTM_plus = 0 ∧ ‖dataInsufficiencyOp L LTM_plus‖ = 0 :=
  norm_dataInsufficiencyOp_eq_zero_of_injective L hmp
    (hL ▸ toEuclideanLin_injective_monomialDesignMatrix hm ht)

end VandermondeDesign

/-! ### 2. Discrete Fourier Series Aliasing and Unit-Circle Conditioning -/

section FourierAliasing

/-- Primitive `n`-th root of unity `ω_n = exp(2πi / n)`. -/
noncomputable def fourierRoot (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

/-- Defining equation for `fourierRoot`. -/
theorem fourierRoot_def :
    fourierRoot = fun n : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I / n) := by rfl

@[simp, grind =]
theorem fourierRoot_apply (n : ℕ) :
    fourierRoot n = Complex.exp (2 * Real.pi * Complex.I / n) := by rfl

/-- Standard additive character `ZMod.stdAddChar 1` coincides with `fourierRoot n`. -/
theorem stdAddChar_one_eq_fourierRoot (n : ℕ) [NeZero n] :
    ZMod.stdAddChar (1 : ZMod n) = fourierRoot n := by
  rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) by simp, ZMod.stdAddChar_coe]
  simp [fourierRoot_apply]

/-- Square discrete Fourier design matrix `(M_TM)_{j,k} = n⁻¹ ω_n^{-jk}`. -/
noncomputable def fourierDesignMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun j k ↦ (n : ℂ)⁻¹ * ZMod.stdAddChar (-(j * k))

/-- Defining equation for `fourierDesignMatrix`. -/
theorem fourierDesignMatrix_def (n : ℕ) [NeZero n] :
    fourierDesignMatrix n =
      Matrix.of fun j k ↦ (n : ℂ)⁻¹ * ZMod.stdAddChar (-(j * k)) := by rfl

@[simp, grind =]
theorem fourierDesignMatrix_apply (n : ℕ) [NeZero n] (j k : ZMod n) :
    fourierDesignMatrix n j k = (n : ℂ)⁻¹ * ZMod.stdAddChar (-(j * k)) := by rfl

/-- Explicit inverse of `fourierDesignMatrix n`: `(M_TM⁻¹)_{k,j} = ω_n^{kj}`. -/
noncomputable def fourierInvMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun k j ↦ ZMod.stdAddChar (k * j)

/-- Defining equation for `fourierInvMatrix`. -/
theorem fourierInvMatrix_def (n : ℕ) [NeZero n] :
    fourierInvMatrix n = Matrix.of fun k j ↦ ZMod.stdAddChar (k * j) := by rfl

@[simp, grind =]
theorem fourierInvMatrix_apply (n : ℕ) [NeZero n] (k j : ZMod n) :
    fourierInvMatrix n k j = ZMod.stdAddChar (k * j) := by rfl

/-- `K`-block unmodeled Fourier design matrix sampling modes `ℓ * n + k` on the `n`-grid. -/
noncomputable def fourierTailBlockMatrix (n K : ℕ) :
    Matrix (ZMod n) (Fin K × ZMod n) ℂ :=
  Matrix.of fun j p ↦ (n : ℂ)⁻¹ * Complex.exp
    (-2 * Real.pi * Complex.I * (j.val : ℂ) * ((p.1.1 : ℂ) * n + p.2.val) / n)

/-- Defining equation for `fourierTailBlockMatrix`. -/
theorem fourierTailBlockMatrix_def (n K : ℕ) :
    fourierTailBlockMatrix n K = Matrix.of fun j p ↦ (n : ℂ)⁻¹ * Complex.exp
      (-2 * Real.pi * Complex.I * (j.val : ℂ) * ((p.1.1 : ℂ) * n + p.2.val) / n) := by rfl

@[simp, grind =]
theorem fourierTailBlockMatrix_apply (n K : ℕ) (j : ZMod n) (p : Fin K × ZMod n) :
    fourierTailBlockMatrix n K j p = (n : ℂ)⁻¹ * Complex.exp
      (-2 * Real.pi * Complex.I * (j.val : ℂ) * ((p.1.1 : ℂ) * n + p.2.val) / n) := by rfl

/-- Action of `fourierDesignMatrix n` is the scaled discrete Fourier transform `n⁻¹ ZMod.dft`. -/
theorem fourierDesignMatrix_mulVec_eq_dft (n : ℕ) [NeZero n] (Φ : ZMod n → ℂ) (j : ZMod n) :
    (fourierDesignMatrix n *ᵥ Φ) j = (n : ℂ)⁻¹ * ZMod.dft Φ j := by
  simp only [Matrix.mulVec, dotProduct, fourierDesignMatrix_apply, ZMod.dft_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm k j, mul_assoc]

/-- Action of `fourierInvMatrix n` is the scaled inverse DFT `n ZMod.dft.symm`. -/
theorem fourierInvMatrix_mulVec_eq_invDFT (n : ℕ) [NeZero n] (Ψ : ZMod n → ℂ) (k : ZMod n) :
    (fourierInvMatrix n *ᵥ Ψ) k = (n : ℂ) * (ZMod.dft).symm Ψ k := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne (n : ℂ)
  rw [ZMod.invDFT_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  simp only [Matrix.mulVec, dotProduct, fourierInvMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm k j, smul_eq_mul]

/-- `fourierInvMatrix n` is a left inverse of `fourierDesignMatrix n`. -/
theorem fourierInvMatrix_mul_fourierDesignMatrix (n : ℕ) [NeZero n] :
    fourierInvMatrix n * fourierDesignMatrix n = 1 := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne (n : ℂ)
  ext i k
  let e : ZMod n → ℂ := Pi.single k 1
  have hcol : (fourierInvMatrix n * fourierDesignMatrix n) i k =
      ((fourierInvMatrix n * fourierDesignMatrix n) *ᵥ e) i := by simp [e, Matrix.mulVec_single]
  rw [hcol, ← Matrix.mulVec_mulVec, fourierInvMatrix_mulVec_eq_invDFT]
  have hfun : fourierDesignMatrix n *ᵥ e = (n : ℂ)⁻¹ • ZMod.dft e := by
    ext j; rw [fourierDesignMatrix_mulVec_eq_dft, Pi.smul_apply, smul_eq_mul]
  rw [hfun, map_smul, Pi.smul_apply, (ZMod.dft).symm_apply_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  simp [e, Pi.single_apply, Matrix.one_apply]

/-- `fourierInvMatrix n` is a right inverse of `fourierDesignMatrix n`. -/
theorem fourierDesignMatrix_mul_fourierInvMatrix (n : ℕ) [NeZero n] :
    fourierDesignMatrix n * fourierInvMatrix n = 1 := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne (n : ℂ)
  ext i k
  let e : ZMod n → ℂ := Pi.single k 1
  have hcol : (fourierDesignMatrix n * fourierInvMatrix n) i k =
      ((fourierDesignMatrix n * fourierInvMatrix n) *ᵥ e) i := by simp [e, Matrix.mulVec_single]
  rw [hcol, ← Matrix.mulVec_mulVec, fourierDesignMatrix_mulVec_eq_dft]
  have hfun : fourierInvMatrix n *ᵥ e = (n : ℂ) • (ZMod.dft).symm e := by
    ext j; rw [fourierInvMatrix_mulVec_eq_invDFT, Pi.smul_apply, smul_eq_mul]
  rw [hfun, map_smul, Pi.smul_apply, (ZMod.dft).apply_symm_apply, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  simp [e, Pi.single_apply, Matrix.one_apply]

/-- `fourierDesignMatrix n` is invertible for every `n ≥ 1`. -/
theorem isUnit_fourierDesignMatrix (n : ℕ) [NeZero n] : IsUnit (fourierDesignMatrix n) :=
  ⟨⟨fourierDesignMatrix n, fourierInvMatrix n,
    fourierDesignMatrix_mul_fourierInvMatrix n,
    fourierInvMatrix_mul_fourierDesignMatrix n⟩, rfl⟩

/-- The Moore–Penrose pseudoinverse of `fourierDesignMatrix n` equals `fourierInvMatrix n`. -/
theorem fourierDesignMatrix_pinv (n : ℕ) [NeZero n] :
    (fourierDesignMatrix n).pinv = fourierInvMatrix n := by
  rw [Matrix.IsUnit.pinv_eq_inv (isUnit_fourierDesignMatrix n)]
  exact Matrix.inv_eq_left_inv (fourierInvMatrix_mul_fourierDesignMatrix n)

/-- Model recovery operator `B = M_TM⁺ M_TM = I_n` for square discrete Fourier design. -/
theorem fourierDesignMatrix_pinv_mul_self (n : ℕ) [NeZero n] :
    (fourierDesignMatrix n).pinv * fourierDesignMatrix n = 1 := by
  rw [fourierDesignMatrix_pinv, fourierInvMatrix_mul_fourierDesignMatrix]

private lemma star_stdAddChar (n : ℕ) [NeZero n] (x : ZMod n) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hx : x = ((x.val : ℤ) : ZMod n) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hnx : -x = ((-(x.val : ℤ) : ℤ) : ZMod n) := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hnx]
  conv_lhs => rw [hx]
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]
  push_cast
  ring

/-- Unitary scaling identity on the unit circle: `(M_TM)ᴴ * M_TM = n⁻¹ • I_n`. -/
theorem fourierDesignMatrix_conjTranspose_mul_self (n : ℕ) [NeZero n] :
    (fourierDesignMatrix n)ᴴ * fourierDesignMatrix n =
      (n : ℂ)⁻¹ • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
  have hconj : (fourierDesignMatrix n)ᴴ = (n : ℂ)⁻¹ • fourierInvMatrix n := by
    ext i j
    simp only [Matrix.conjTranspose_apply, fourierDesignMatrix_apply, Matrix.smul_apply,
      smul_eq_mul, fourierInvMatrix_apply, star_mul']
    have hinv : star ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by simp
    rw [hinv, star_stdAddChar, neg_neg, mul_comm j i]
  rw [hconj, Matrix.smul_mul, fourierInvMatrix_mul_fourierDesignMatrix]

/-- Spectral norm `‖fourierDesignMatrix n‖ = (√n)⁻¹`. -/
theorem l2_opNorm_fourierDesignMatrix (n : ℕ) [NeZero n] :
    ‖fourierDesignMatrix n‖ = (Real.sqrt n)⁻¹ := by
  have hsq : ‖fourierDesignMatrix n‖ * ‖fourierDesignMatrix n‖ =
      ‖(n : ℂ)⁻¹ • (1 : Matrix (ZMod n) (ZMod n) ℂ)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, fourierDesignMatrix_conjTranspose_mul_self]
  rw [norm_smul, l2_opNorm_one_eq_one, mul_one, norm_inv, Complex.norm_natCast] at hsq
  have hsq' : ‖fourierDesignMatrix n‖ ^ 2 = ((Real.sqrt n)⁻¹) ^ 2 := by
    rw [sq, hsq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg n))).mp hsq'

/-- Spectral norm `‖fourierInvMatrix n‖ = √n`. -/
theorem l2_opNorm_fourierInvMatrix (n : ℕ) [NeZero n] :
    ‖fourierInvMatrix n‖ = Real.sqrt n := by
  have hconj : fourierInvMatrix n = (n : ℂ) • (fourierDesignMatrix n)ᴴ := by
    ext i j
    have hn : (n : ℂ) ≠ 0 := NeZero.ne (n : ℂ)
    simp only [fourierInvMatrix_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      fourierDesignMatrix_apply, smul_eq_mul, star_mul']
    have hinv : star ((n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by simp
    rw [hinv, ← mul_assoc, mul_inv_cancel₀ hn, one_mul, star_stdAddChar, neg_neg, mul_comm j i]
  rw [hconj, norm_smul, Complex.norm_natCast, Matrix.l2_opNorm_conjTranspose,
    l2_opNorm_fourierDesignMatrix]
  have hpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  calc (n : ℝ) * (Real.sqrt n)⁻¹ = (Real.sqrt n ^ 2) * (Real.sqrt n)⁻¹ := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    _ = Real.sqrt n := by field_simp [hpos.ne']

/-- Exact spectral condition number `κ₂(M_TM) = ‖M_TM‖ * ‖M_TM⁻¹‖ = 1` on the unit circle. -/
theorem fourierDesignMatrix_cond_eq_one (n : ℕ) [NeZero n] :
    ‖fourierDesignMatrix n‖ * ‖(fourierDesignMatrix n).pinv‖ = 1 := by
  rw [fourierDesignMatrix_pinv, l2_opNorm_fourierDesignMatrix, l2_opNorm_fourierInvMatrix]
  have hpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  exact inv_mul_cancel₀ hpos.ne'

/-- Periodicity of sampled Fourier modes: mode `ℓ * n + k` equals mode `k` on the grid. -/
theorem fourier_mode_periodic (n : ℕ) [NeZero n] (j ℓ k : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((ℓ : ℂ) * n + k) / n) =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * k / n) := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne (n : ℂ)
  have hexp : -2 * Real.pi * Complex.I * (j : ℂ) * ((ℓ : ℂ) * n + k) / n =
      (-2 * Real.pi * Complex.I * (j : ℂ) * k / n) +
        ((-(j * ℓ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hn]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Bi-infinite integer-harmonic periodicity: for any `ℓ : ℤ`, mode `ℓ * n + k` coincides with
mode `k` on the uniform `n`-point grid. -/
theorem fourier_mode_periodic_int (n : ℕ) [NeZero n] (j : ℕ) (ℓ : ℤ) (k : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * ((ℓ : ℂ) * n + k) / n) =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * k / n) := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne (n : ℂ)
  have hexp : -2 * Real.pi * Complex.I * (j : ℂ) * ((ℓ : ℂ) * n + k) / n =
      (-2 * Real.pi * Complex.I * (j : ℂ) * k / n) +
        ((-(j : ℤ) * ℓ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hn]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Sampled Fourier column vector for any integer frequency `m : ℤ` on the `n`-point grid. -/
noncomputable def fourierModeCol (n : ℕ) (m : ℤ) : ZMod n → ℂ :=
  fun j ↦ (n : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * m / n)

/-- Defining equation for `fourierModeCol`. -/
theorem fourierModeCol_def (n : ℕ) (m : ℤ) :
    fourierModeCol n m =
      fun j ↦ (n : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * m / n) := by rfl

@[simp, grind =]
theorem fourierModeCol_apply (n : ℕ) (m : ℤ) (j : ZMod n) :
    fourierModeCol n m j =
      (n : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) * m / n) := by rfl

/-- Integer-shifted mode `ℓ * n + k` (`ℓ : ℤ`) equals column `k` of `fourierDesignMatrix n`. -/
theorem fourierModeCol_add_int_mul (n : ℕ) [NeZero n] (ℓ : ℤ) (k : ZMod n) :
    fourierModeCol n (ℓ * n + k.val) = fun j ↦ fourierDesignMatrix n j k := by
  ext j
  rw [fourierModeCol_apply, fourierDesignMatrix_apply]
  have hcast_m : ((ℓ * n + k.val : ℤ) : ℂ) = (ℓ : ℂ) * n + k.val := by push_cast; ring
  rw [hcast_m, fourier_mode_periodic_int]
  congr 1
  have hcast : (-(j * k) : ZMod n) = ((-(j.val * k.val : ℤ) : ℤ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]; push_cast; congr 1; ring

/-- Applying `M_TM⁺` to any integer-aliased harmonic `ℓ * n + k` (`ℓ : ℤ`) produces the `k`-th
standard basis vector `Pi.single k 1`. -/
theorem fourierDesignMatrix_pinv_mulVec_fourierModeCol (n : ℕ) [NeZero n] (ℓ : ℤ) (k : ZMod n) :
    (fourierDesignMatrix n).pinv *ᵥ fourierModeCol n (ℓ * n + k.val) = Pi.single k 1 := by
  have hcol : fourierModeCol n (ℓ * n + k.val) = fourierDesignMatrix n *ᵥ Pi.single k 1 := by
    ext j; rw [fourierModeCol_add_int_mul]; simp [Matrix.mulVec_single]
  rw [hcol, Matrix.mulVec_mulVec, fourierDesignMatrix_pinv_mul_self, Matrix.one_mulVec]

/-- **Bi-infinite Fourier mode-folding**: for any summable sequence of unmodeled harmonics
`θU : {ℓ : ℤ // ℓ ≠ 0} → ZMod n → ℂ` at mode `k`, the bi-infinite aliased contributions across
all nonzero blocks `ℓ ∈ ℤ \ {0}` sum to `∑' ℓ, θU ℓ k`. -/
theorem hasSum_fourierAliasing_biinfinite (n : ℕ) [NeZero n]
    (θU : {ℓ : ℤ // ℓ ≠ 0} → ZMod n → ℂ) (k : ZMod n)
    (hs : Summable fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦ θU ℓ k) :
    HasSum (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} ↦
      ∑ r : ZMod n, θU ℓ r *
        ((fourierDesignMatrix n).pinv *ᵥ fourierModeCol n (ℓ.1 * n + r.val)) k)
      (∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, θU ℓ k) := by
  refine hs.hasSum.congr_fun fun ℓ ↦ ?_
  simp_rw [fourierDesignMatrix_pinv_mulVec_fourierModeCol, Pi.single_apply]
  simp

/-- Every `ℓ`-th column block of `fourierTailBlockMatrix n K` equals `fourierDesignMatrix n`. -/
theorem fourierTailBlockMatrix_eq_fourierDesignMatrix (n K : ℕ) [NeZero n] (j : ZMod n)
    (ℓ : Fin K) (k : ZMod n) :
    fourierTailBlockMatrix n K j (ℓ, k) = fourierDesignMatrix n j k := by
  rw [fourierTailBlockMatrix_apply, fourierDesignMatrix_apply, fourier_mode_periodic]
  congr 1
  have hcast : (-(j * k) : ZMod n) = ((-(j.val * k.val : ℤ) : ℤ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.stdAddChar_coe]; push_cast; congr 1; ring

/-- **Closed-form Fourier aliasing identity**:
`(fourierDesignMatrix n).pinv * fourierTailBlockMatrix n K` consists of `K` copies of `I_n`. -/
theorem fourierAliasingMatrix_apply (n K : ℕ) [NeZero n] (i : ZMod n) (ℓ : Fin K)
    (k : ZMod n) :
    ((fourierDesignMatrix n).pinv * fourierTailBlockMatrix n K) i (ℓ, k) =
      if i = k then 1 else 0 := by
  rw [fourierDesignMatrix_pinv, Matrix.mul_apply]
  have hsum : ∑ j : ZMod n, fourierInvMatrix n i j * fourierTailBlockMatrix n K j (ℓ, k) =
      (fourierInvMatrix n * fourierDesignMatrix n) i k := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fourierTailBlockMatrix_eq_fourierDesignMatrix]
  rw [hsum, fourierInvMatrix_mul_fourierDesignMatrix, Matrix.one_apply]

/-- **Mode-folding formula**: multiplying the Fourier aliasing matrix by unmodeled parameters `θ_U`
folds all aliased harmonics `(ℓ, k)` into mode `k`. -/
theorem fourierAliasingMatrix_mulVec (n K : ℕ) [NeZero n] (θU : Fin K × ZMod n → ℂ)
    (k : ZMod n) :
    (((fourierDesignMatrix n).pinv * fourierTailBlockMatrix n K) *ᵥ θU) k =
      ∑ ℓ : Fin K, θU (ℓ, k) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hblock : ∑ j : ZMod n,
      ((fourierDesignMatrix n).pinv * fourierTailBlockMatrix n K) k (ℓ, j) * θU (ℓ, j) =
      ∑ j : ZMod n, (if k = j then (1 : ℂ) else 0) * θU (ℓ, j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [fourierAliasingMatrix_apply]
  rw [hblock]; simp

/-- Exact `ℓ²` operator norm of the `K`-block Fourier aliasing matrix: `‖A‖ = √K`. -/
theorem l2_opNorm_fourierAliasingMatrix (n K : ℕ) [NeZero n] :
    ‖(fourierDesignMatrix n).pinv * fourierTailBlockMatrix n K‖ = Real.sqrt K := by
  set A := (fourierDesignMatrix n).pinv * fourierTailBlockMatrix n K
  have hAAH : A * Aᴴ = (K : ℂ) • (1 : Matrix (ZMod n) (ZMod n) ℂ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type]
    have hsum : ∑ x : Fin K, ∑ y : ZMod n, A i (x, y) * star (A j (x, y)) =
        ∑ _x : Fin K, (if i = j then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hy : ∑ y : ZMod n, A i (x, y) * star (A j (x, y)) =
          ∑ y : ZMod n,
            (if i = y then (1 : ℂ) else 0) * star (if j = y then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun y _ ↦ by
          dsimp only [A]; rw [fourierAliasingMatrix_apply, fourierAliasingMatrix_apply]
      rw [hy]
      by_cases hij : i = j <;> simp [hij]
    rw [hsum]; split_ifs <;> simp [Finset.sum_const]
  have hsq : ‖A‖ * ‖A‖ = ‖A * Aᴴ‖ := by
    calc ‖A‖ * ‖A‖ = ‖Aᴴ‖ * ‖Aᴴ‖ := by rw [Matrix.l2_opNorm_conjTranspose]
      _ = ‖(Aᴴ)ᴴ * Aᴴ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ).symm
      _ = ‖A * Aᴴ‖ := by rw [Matrix.conjTranspose_conjTranspose]
  rw [hAAH, norm_smul, l2_opNorm_one_eq_one, mul_one, Complex.norm_natCast] at hsq
  have hsq' : ‖A‖ ^ 2 = (K : ℝ) := by linarith [sq ‖A‖]
  rw [← hsq', Real.sqrt_sq (norm_nonneg A)]

/-- For a single unmodeled block (`K = 1`), the Fourier aliasing matrix has `‖A‖ = 1`. -/
theorem l2_opNorm_fourierAliasingMatrix_one (n : ℕ) [NeZero n] :
    ‖(fourierDesignMatrix n).pinv * fourierTailBlockMatrix n 1‖ = 1 := by
  simpa using l2_opNorm_fourierAliasingMatrix n 1

/-- Connects `fourierDesignMatrix` and `fourierTailBlockMatrix` to `aliasingOp`. -/
theorem aliasingOp_fourier_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (n K : ℕ) [NeZero n]
    (LVM : EuclideanSpace ℂ (ZMod n) →L[ℂ] V)
    (LVU : EuclideanSpace ℂ (Fin K × ZMod n) →L[ℂ] V)
    (θU : Fin K × ZMod n → ℂ) (k : ZMod n) :
    let LTM := (fourierDesignMatrix n).toEuclideanLin.toContinuousLinearMap
    let LTU := (fourierTailBlockMatrix n K).toEuclideanLin.toContinuousLinearMap
    let L := ofBlocks LTM LTU LVM LVU
    let LTM_plus := (fourierDesignMatrix n).pinv.toEuclideanLin.toContinuousLinearMap
    aliasingOp L LTM_plus (WithLp.toLp 2 θU) k = ∑ ℓ : Fin K, θU (ℓ, k) := by
  intro LTM LTU L LTM_plus
  rw [aliasingOp_apply, blockTU_ofBlocks]
  have heq : LTM_plus (LTU (WithLp.toLp 2 θU)) =
      WithLp.toLp 2 (((fourierDesignMatrix n).pinv * fourierTailBlockMatrix n K) *ᵥ θU) := by
    apply WithLp.ofLp_injective 2
    ext i; simp [LTM_plus, LTU, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  rw [heq]; exact fourierAliasingMatrix_mulVec n K θU k

/-- **Erratum counterexample (multi-block Fourier aliasing norm)**: for `K ≥ 2` unmodeled Fourier
blocks, `‖A‖ = √K > 1` in the `ℓ²` operator norm, strictly exceeding `1` and diverging as `K → ∞`.
-/
theorem erratum_fourier_biinfinite_norm_gt_one (n K : ℕ) [NeZero n] (hK : 2 ≤ K) :
    1 < ‖(fourierDesignMatrix n).pinv * fourierTailBlockMatrix n K‖ := by
  rw [l2_opNorm_fourierAliasingMatrix n K, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hK)

end FourierAliasing

/-! ### 3. Materials Cluster Expansion Product Basis -/

section ClusterExpansion

/-- Product cluster basis function `Φ_α(σ) = ∏_{i ∈ Λ} ξ_{α(i)}(σ(i))` over crystal lattice sites
`Λ` and atomic species `S`. -/
def clusterBasis {Λ Mode S R : Type*} [Fintype Λ] [CommSemiring R]
    (ξ : Mode → S → R) (α : Λ → Mode) (σ : Λ → S) : R :=
  ∏ i : Λ, ξ (α i) (σ i)

/-- Defining equation for `clusterBasis`. -/
theorem clusterBasis_def {Λ Mode S R : Type*} [Fintype Λ] [CommSemiring R]
    (ξ : Mode → S → R) (α : Λ → Mode) (σ : Λ → S) :
    clusterBasis ξ α σ = ∏ i : Λ, ξ (α i) (σ i) := by rfl

@[simp, grind =]
theorem clusterBasis_apply {Λ Mode S R : Type*} [Fintype Λ] [CommSemiring R]
    (ξ : Mode → S → R) (α : Λ → Mode) (σ : Λ → S) :
    clusterBasis ξ α σ = ∏ i : Λ, ξ (α i) (σ i) := by rfl

/-- Cluster expansion Hamiltonian `E(σ) = ∑_α J_α Φ_α(σ)` over multi-site cluster labels `α`. -/
def clusterExpansion {Λ Mode S R : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype Mode]
    [CommSemiring R] (J : (Λ → Mode) → R) (ξ : Mode → S → R) (σ : Λ → S) : R :=
  ∑ α : Λ → Mode, J α * clusterBasis ξ α σ

/-- Defining equation for `clusterExpansion`. -/
theorem clusterExpansion_def {Λ Mode S R : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype Mode]
    [CommSemiring R] (J : (Λ → Mode) → R) (ξ : Mode → S → R) (σ : Λ → S) :
    clusterExpansion J ξ σ = ∑ α : Λ → Mode, J α * clusterBasis ξ α σ := by rfl

@[simp, grind =]
theorem clusterExpansion_apply {Λ Mode S R : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype Mode]
    [CommSemiring R] (J : (Λ → Mode) → R) (ξ : Mode → S → R) (σ : Λ → S) :
    clusterExpansion J ξ σ = ∑ α : Λ → Mode, J α * clusterBasis ξ α σ := by rfl

/-- **Orthonormality of the cluster-expansion product basis**: if the single-site functions `ξ`
form an orthonormal family over atomic species `S`, then the multi-site product functions `Φ_α`
form an orthonormal family over all lattice configurations `Λ → S`. -/
theorem sum_star_clusterBasis_mul {Λ Mode S : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype S]
    [DecidableEq Mode] (ξ : Mode → S → ℂ)
    (horth : ∀ a b : Mode, ∑ s : S, star (ξ a s) * ξ b s = if a = b then 1 else 0)
    (α β : Λ → Mode) :
    ∑ σ : Λ → S, star (clusterBasis ξ α σ) * clusterBasis ξ β σ =
      if α = β then 1 else 0 := by
  have hprod : ∀ σ : Λ → S, star (clusterBasis ξ α σ) * clusterBasis ξ β σ =
      ∏ i : Λ, (star (ξ (α i) (σ i)) * ξ (β i) (σ i)) := fun σ ↦ by
    simp only [clusterBasis_apply, star_prod, Finset.prod_mul_distrib]
  simp_rw [hprod, ← Fintype.prod_sum (fun (i : Λ) (s : S) ↦ star (ξ (α i) s) * ξ (β i) s), horth]
  by_cases hab : α = β
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end ClusterExpansion

/-! ### 4. Non-Vacuity Witness -/

section FourierWitness

/-- Non-vacuity witness for discrete Fourier mode-folding (`n = 2, K = 2`). -/
theorem fourier_aliasing_modeFolding_witness_two_two :
    let θU : Fin 2 × ZMod 2 → ℂ := fun p ↦
      if p.1 = 0 then (if p.2 = 0 then 1 else 2) else (if p.2 = 0 then 3 else -5)
    let A := (fourierDesignMatrix 2).pinv * fourierTailBlockMatrix 2 2
    IsUnit (fourierDesignMatrix 2) ∧ (A *ᵥ θU) 0 = 4 ∧ (A *ᵥ θU) 1 = -3 ∧ ‖A‖ = Real.sqrt 2 := by
  intro θU A
  refine ⟨isUnit_fourierDesignMatrix 2, ?_, ?_, ?_⟩
  · rw [fourierAliasingMatrix_mulVec 2 2 θU 0, Fin.sum_univ_two]; norm_num [θU]
  · rw [fourierAliasingMatrix_mulVec 2 2 θU 1, Fin.sum_univ_two]; norm_num [θU]
  · simpa using l2_opNorm_fourierAliasingMatrix 2 2

end FourierWitness

end Papers.arxiv_2408_08294
