module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred S. Carasso, "Data assimilation in 2D
   incompressible Navier-Stokes equations, using a stabilized explicit $O(\Delta t)^2$ leapfrog
   finite difference scheme run backward in time", arXiv:2411.14617,
   https://arxiv.org/abs/2411.14617, DOI: https://doi.org/10.6028/NIST.TN.2299. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.TorusMultiplier
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Fourier Multiplier Operators and Linearized Leapfrog Setup

This module develops the periodic $L^2$ Fourier multiplier operators, two-component Hilbert-space
amplification operators, and exact constant-coefficient advection-diffusion solutions underlying
the stabilized leapfrog finite-difference analysis on the two-dimensional unit torus.

## Main declarations

* `Papers.arxiv_2411_14617.TorusL2`, `Papers.arxiv_2411_14617.Vec2L2`: the scalar and
  two-component complex $L^2$ spaces on `UnitAddTorus (Fin 2)`.
* `Papers.arxiv_2411_14617.freqNormSq`, `Papers.arxiv_2411_14617.eigenval`,
  `Papers.arxiv_2411_14617.smoothSymbol`, `Papers.arxiv_2411_14617.powerSymbol`,
  `Papers.arxiv_2411_14617.linOpSymbol`: Fourier symbols $\lambda_{j,k}$, $\sigma_{j,k}$,
  $\lambda_{j,k}^p$, and $g_{j,k}$.
* `Papers.arxiv_2411_14617.smoothOp`: bounded smoothing multiplier $S$ on `TorusL2`.
* `Papers.arxiv_2411_14617.InSymbolDomain`, `Papers.arxiv_2411_14617.fourierMul`,
  `Papers.arxiv_2411_14617.powerOp`, `Papers.arxiv_2411_14617.linOp`: unbounded $\ell^2$-domain
  Fourier multipliers $P$ and $L$, their regularity on smooth torus functions, and agreement of $L$
  with the differential operator $\nu \Delta f - a f_x - b f_y$.
* `Papers.arxiv_2411_14617.lambdaOp`, `Papers.arxiv_2411_14617.lambdaGOp`,
  `Papers.arxiv_2411_14617.gVecApply`: two-component operators $\Lambda$, $\Lambda G$, and $G$.
* `Papers.arxiv_2411_14617.supL2Norm`, `Papers.arxiv_2411_14617.ExactLinSol`,
  `Papers.arxiv_2411_14617.exactLeapfrogVec`, `Papers.arxiv_2411_14617.truncErrorZero`,
  `Papers.arxiv_2411_14617.truncError`, `Papers.arxiv_2411_14617.stabilizedLeapfrogVec`,
  `Papers.arxiv_2411_14617.exactLeapfrogVec_succ`: space-time supremum $L^2$ norm, exact
  time-smooth linear advection-diffusion solutions, leapfrog state vectors, truncation errors, and
  the one-step exact leapfrog identity.

## Source correspondence

* `\label{eq:1.002A}`, `\label{eq:1.004}`:
  `TorusL2`, `freqNormSq`, `eigenval`, `smoothSymbol`, `powerSymbol`, `smoothOp`, `powerOp`
* `\label{eq:3.001}`–`\label{eq:3.004}`, `\label{eq:1.007}`:
  `Vec2L2`, `linOpSymbol`, `linOp`, `lambdaOp`, `lambdaGOp`, `gVecApply`, `supL2Norm`,
  `ExactLinSol`, `exactLeapfrogVec`, `truncErrorZero`, `truncError`, `stabilizedLeapfrogVec`,
  `exactLeapfrogVec_succ`

## Formalization notes

None in this setup module.
-/

public section

noncomputable section

open MeasureTheory Complex Filter UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace ContDiff

namespace Papers.arxiv_2411_14617

/-! ### 1. Carrier Spaces and Product Norm -/

/-- Complex $L^2$ space on the two-dimensional unit torus $(\mathbb{R}/\mathbb{Z})^2$ equipped with
normalized Haar probability measure `volume`. -/
abbrev TorusL2 := Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2)))

/-- Two-component Hilbert space $L^2(\mathbb{T}^2; \mathbb{C}) \oplus_2
L^2(\mathbb{T}^2; \mathbb{C})$ equipped with the $\ell^2$ product norm. -/
abbrev Vec2L2 := WithLp 2 (TorusL2 × TorusL2)

/-- Squared norm identity $\|W\|_2^2 = \|W_1\|_2^2 + \|W_2\|_2^2$ on `Vec2L2`. -/
theorem vec2L2_norm_sq (W : Vec2L2) : ‖W‖ ^ 2 = ‖W.fst‖ ^ 2 + ‖W.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 W

private def lpCastVol {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastVol {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (n : d → ℤ) :
    mFourierCoeff (lpCastVol h f) n = mFourierCoeff f n := by subst h; rfl

private def torusFourierRepr : TorusL2 ≃ₗᵢ[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  (lpCastVol (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 2))).trans
    mFourierBasis.repr

private theorem torusFourierRepr_apply (f : TorusL2) (k : Fin 2 → ℤ) :
    torusFourierRepr f k = mFourierCoeff f k :=
  (mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastVol _ f k)

private theorem hasSum_sq_mFourierCoeff_torusL2 (f : TorusL2) :
    HasSum (fun k : Fin 2 → ℤ ↦ ‖mFourierCoeff f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (torusFourierRepr f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  exact h.congr_fun fun k ↦ by rw [torusFourierRepr_apply]

private theorem mFourierCoeff_add_torusL2 (f g : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (f + g) k = mFourierCoeff f k + mFourierCoeff g k := by
  rw [← torusFourierRepr_apply, map_add, lp.coeFn_add, Pi.add_apply, torusFourierRepr_apply,
    torusFourierRepr_apply]

private theorem mFourierCoeff_sub_torusL2 (f g : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (f - g) k = mFourierCoeff f k - mFourierCoeff g k := by
  rw [← torusFourierRepr_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, torusFourierRepr_apply,
    torusFourierRepr_apply]

private theorem mFourierCoeff_smul_torusL2 (c : ℂ) (f : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (c • f) k = c * mFourierCoeff f k := by
  rw [← torusFourierRepr_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    torusFourierRepr_apply]

private theorem mFourierCoeff_zero_torusL2 (k : Fin 2 → ℤ) :
    mFourierCoeff (0 : TorusL2) k = 0 := by
  rw [← torusFourierRepr_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]

/-! ### 2. Fourier Symbols -/

/-- Squared Euclidean frequency norm $j^2 + k^2$ for $k = (j, k) \in \mathbb{Z}^2$. -/
def freqNormSq (k : Fin 2 → ℤ) : ℝ :=
  (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2

theorem freqNormSq_def (k : Fin 2 → ℤ) :
    freqNormSq k = (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by rfl

@[simp]
theorem freqNormSq_zero : freqNormSq 0 = 0 := by
  simp [freqNormSq]

theorem freqNormSq_nonneg (k : Fin 2 → ℤ) : 0 ≤ freqNormSq k :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem freqNormSq_eq_zero_iff {k : Fin 2 → ℤ} : freqNormSq k = 0 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ freqNormSq_zero⟩
  rw [freqNormSq_def] at h
  have h0 : (k 0 : ℝ) = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
  have h1 : (k 1 : ℝ) = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
  ext i; fin_cases i <;> [exact Int.cast_eq_zero.mp h0; exact Int.cast_eq_zero.mp h1]

theorem one_le_freqNormSq_of_ne_zero {k : Fin 2 → ℤ} (hk : k ≠ 0) : 1 ≤ freqNormSq k := by
  have hne : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
    by_contra h; push Not at h; apply hk; ext i; fin_cases i <;> [exact h.1; exact h.2]
  have h_int : (1 : ℤ) ≤ k 0 ^ 2 + k 1 ^ 2 := by
    rcases hne with h0 | h1
    · nlinarith [Int.one_le_abs h0, sq_abs (k 0), sq_nonneg (k 1)]
    · nlinarith [Int.one_le_abs h1, sq_abs (k 1), sq_nonneg (k 0)]
  simpa [freqNormSq] using (Int.cast_le (R := ℝ)).mpr h_int

/-- Viscous Laplacian eigenvalue $\lambda_{j,k} = 4 \pi^2 \nu (j^2 + k^2)$. -/
def eigenval (ν : ℝ) (k : Fin 2 → ℤ) : ℝ :=
  4 * Real.pi ^ 2 * ν * freqNormSq k

theorem eigenval_def (ν : ℝ) (k : Fin 2 → ℤ) :
    eigenval ν k = 4 * Real.pi ^ 2 * ν * freqNormSq k := by rfl

@[simp]
theorem eigenval_zero (ν : ℝ) : eigenval ν 0 = 0 := by simp [eigenval]

theorem eigenval_nonneg {ν : ℝ} (hν : 0 ≤ ν) (k : Fin 2 → ℤ) : 0 ≤ eigenval ν k := by
  rw [eigenval_def]; have := freqNormSq_nonneg k; positivity

theorem eigenval_pos_of_ne_zero {ν : ℝ} (hν : 0 < ν) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    0 < eigenval ν k := by
  rw [eigenval_def]
  have : 0 < freqNormSq k := lt_of_lt_of_le zero_lt_one (one_le_freqNormSq_of_ne_zero hk)
  have := Real.pi_pos
  positivity

/-- Stabilizing Gaussian-type smoothing symbol $\sigma_{j,k} = \exp(-\gamma |\Delta t|
\lambda_{j,k}^p)$. -/
def smoothSymbol (ν γ dt p : ℝ) (k : Fin 2 → ℤ) : ℝ :=
  Real.exp (-γ * |dt| * (eigenval ν k) ^ p)

theorem smoothSymbol_def (ν γ dt p : ℝ) (k : Fin 2 → ℤ) :
    smoothSymbol ν γ dt p k = Real.exp (-γ * |dt| * (eigenval ν k) ^ p) := by rfl

theorem smoothSymbol_pos (ν γ dt p : ℝ) (k : Fin 2 → ℤ) : 0 < smoothSymbol ν γ dt p k :=
  Real.exp_pos _

theorem smoothSymbol_nonneg (ν γ dt p : ℝ) (k : Fin 2 → ℤ) : 0 ≤ smoothSymbol ν γ dt p k :=
  (smoothSymbol_pos ν γ dt p k).le

theorem smoothSymbol_le_one {ν γ : ℝ} (dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (k : Fin 2 → ℤ) :
    smoothSymbol ν γ dt p k ≤ 1 := by
  rw [smoothSymbol, Real.exp_le_one_iff]
  have : 0 ≤ γ * |dt| * (eigenval ν k) ^ p :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (eigenval_nonneg hν k) p)
  linarith

@[simp]
theorem smoothSymbol_zero_of_pos (ν γ dt : ℝ) {p : ℝ} (hp : 0 < p) :
    smoothSymbol ν γ dt p 0 = 1 := by simp [smoothSymbol, Real.zero_rpow hp.ne']

/-- Fractional Laplacian power symbol $\lambda_{j,k}^p$. -/
def powerSymbol (ν p : ℝ) (k : Fin 2 → ℤ) : ℝ :=
  (eigenval ν k) ^ p

theorem powerSymbol_def (ν p : ℝ) (k : Fin 2 → ℤ) :
    powerSymbol ν p k = (eigenval ν k) ^ p := by rfl

theorem powerSymbol_nonneg {ν : ℝ} (p : ℝ) (hν : 0 ≤ ν) (k : Fin 2 → ℤ) :
    0 ≤ powerSymbol ν p k :=
  Real.rpow_nonneg (eigenval_nonneg hν k) p

@[simp]
theorem powerSymbol_zero_of_pos (ν : ℝ) {p : ℝ} (hp : 0 < p) :
    powerSymbol ν p 0 = 0 := by simp [powerSymbol, Real.zero_rpow hp.ne']

/-- Constant-coefficient advection-diffusion Fourier symbol
$g_{j,k} = -\lambda_{j,k} - 2\pi i (a j + b k)$. -/
def linOpSymbol (ν a b : ℝ) (k : Fin 2 → ℤ) : ℂ :=
  -(eigenval ν k : ℂ) - 2 * Real.pi * Complex.I * ((a : ℂ) * k 0 + (b : ℂ) * k 1)

theorem linOpSymbol_def (ν a b : ℝ) (k : Fin 2 → ℤ) :
    linOpSymbol ν a b k =
      -(eigenval ν k : ℂ) - 2 * Real.pi * Complex.I * ((a : ℂ) * k 0 + (b : ℂ) * k 1) := by rfl

@[simp]
theorem linOpSymbol_zero (ν a b : ℝ) : linOpSymbol ν a b 0 = 0 := by simp [linOpSymbol]

@[simp]
theorem re_linOpSymbol (ν a b : ℝ) (k : Fin 2 → ℤ) :
    (linOpSymbol ν a b k).re = -eigenval ν k := by
  have h1 : (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * k 0 + (b : ℂ) * k 1)).re =
      (((2 * Real.pi * (a * k 0 + b * k 1) : ℝ) : ℂ) * Complex.I).re := by
    congr 1; push_cast; ring
  rw [linOpSymbol, sub_re, neg_re, ofReal_re, h1, mul_I_re, ofReal_im, neg_zero, sub_zero]

@[simp]
theorem im_linOpSymbol (ν a b : ℝ) (k : Fin 2 → ℤ) :
    (linOpSymbol ν a b k).im = -2 * Real.pi * (a * k 0 + b * k 1) := by
  have h1 : (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * k 0 + (b : ℂ) * k 1)).im =
      (((2 * Real.pi * (a * k 0 + b * k 1) : ℝ) : ℂ) * Complex.I).im := by
    congr 1; push_cast; ring
  rw [linOpSymbol, sub_im, neg_im, ofReal_im, neg_zero, zero_sub, h1, mul_I_im, ofReal_re]; ring

theorem norm_sq_linOpSymbol (ν a b : ℝ) (k : Fin 2 → ℤ) :
    ‖linOpSymbol ν a b k‖ ^ 2 =
      eigenval ν k ^ 2 + 4 * Real.pi ^ 2 * (a * k 0 + b * k 1) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_linOpSymbol, im_linOpSymbol]; ring

theorem norm_linOpSymbol_le (ν a b : ℝ) (hν : 0 ≤ ν) (k : Fin 2 → ℤ) :
    ‖linOpSymbol ν a b k‖ ≤
      eigenval ν k + 2 * Real.pi * (|a| + |b|) * (1 + freqNormSq k) := by
  have hk0 : |(k 0 : ℝ)| ≤ 1 + freqNormSq k := by
    nlinarith [sq_abs (k 0 : ℝ), sq_nonneg (|(k 0 : ℝ)| - 1), sq_nonneg (k 1 : ℝ), freqNormSq_def k]
  have hk1 : |(k 1 : ℝ)| ≤ 1 + freqNormSq k := by
    nlinarith [sq_abs (k 1 : ℝ), sq_nonneg (|(k 1 : ℝ)| - 1), sq_nonneg (k 0 : ℝ), freqNormSq_def k]
  have hadv : |a * (k 0 : ℝ) + b * (k 1 : ℝ)| ≤ (|a| + |b|) * (1 + freqNormSq k) :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b])
  have h1 : ‖-(eigenval ν k : ℂ)‖ = eigenval ν k := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (eigenval_nonneg hν k)]
  have hcast : ((a : ℂ) * k 0 + (b : ℂ) * k 1) = ((a * k 0 + b * k 1 : ℝ) : ℂ) := by push_cast; rfl
  have h2 : ‖2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * k 0 + (b : ℂ) * k 1)‖ ≤
      2 * Real.pi * (|a| + |b|) * (1 + freqNormSq k) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, norm_I, mul_one, hcast, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [Real.pi_pos]
  exact (norm_sub_le _ _).trans (by linarith)

/-! ### 3. Bounded Smoothing Operator $S$ -/

/-- Uniform unit bound on the complex smoothing symbol $\sigma_{j,k}$ when $\nu, \gamma \ge 0$. -/
theorem norm_smoothSymbol_le_one {ν γ : ℝ} (dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (k : Fin 2 → ℤ) : ‖(smoothSymbol ν γ dt p k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (smoothSymbol_nonneg ν γ dt p k)]
  exact smoothSymbol_le_one dt p hν hγ k

/-- Uniform boundedness witness for the smoothing symbol $\sigma_{j,k}$. -/
theorem exists_norm_smoothSymbol_le {ν γ : ℝ} (dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    ∃ C, ∀ k : Fin 2 → ℤ, ‖(smoothSymbol ν γ dt p k : ℂ)‖ ≤ C :=
  ⟨1, norm_smoothSymbol_le_one dt p hν hγ⟩

/-- Stabilizing Fourier smoothing multiplier $S : L^2(\mathbb{T}^2) \to L^2(\mathbb{T}^2)$ with
symbol $\sigma_{j,k} = \exp(-\gamma |\Delta t| \lambda_{j,k}^p)$. -/
def smoothOp (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) : TorusL2 →L[ℂ] TorusL2 :=
  UnitAddTorus.scalarMultiplierCLM (fun k ↦ (smoothSymbol ν γ dt p k : ℂ))
    (exists_norm_smoothSymbol_le dt p hν hγ)

theorem smoothOp_def (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    smoothOp ν γ dt p hν hγ =
      UnitAddTorus.scalarMultiplierCLM (fun k ↦ (smoothSymbol ν γ dt p k : ℂ))
        (exists_norm_smoothSymbol_le dt p hν hγ) := by rfl

@[simp]
theorem mFourierCoeff_smoothOp (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (f : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (smoothOp ν γ dt p hν hγ f) k =
      (smoothSymbol ν γ dt p k : ℂ) * mFourierCoeff f k :=
  UnitAddTorus.mFourierCoeff_scalarMultiplierCLM _ _ f k

/-- The smoothing operator $S$ is a contraction on $L^2(\mathbb{T}^2)$: $\|S\| \le 1$. -/
theorem norm_smoothOp_le_one (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    ‖smoothOp ν γ dt p hν hγ‖ ≤ 1 :=
  UnitAddTorus.norm_scalarMultiplierCLM_le _ _ zero_le_one (norm_smoothSymbol_le_one dt p hν hγ)

/-- Pointwise contraction bound $\|S f\|_2 \le \|f\|_2$. -/
theorem norm_smoothOp_apply_le (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (f : TorusL2) :
    ‖smoothOp ν γ dt p hν hγ f‖ ≤ ‖f‖ :=
  ((smoothOp ν γ dt p hν hγ).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right (norm_smoothOp_le_one ν γ dt p hν hγ) (norm_nonneg f)).trans_eq
      (one_mul _))

/-- Self-adjointness of the smoothing operator $S$ on $L^2(\mathbb{T}^2)$. -/
theorem inner_smoothOp_self_adjoint (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (f g : TorusL2) :
    ⟪smoothOp ν γ dt p hν hγ f, g⟫_ℂ = ⟪f, smoothOp ν γ dt p hν hγ g⟫_ℂ := by
  have h := UnitAddTorus.inner_scalarMultiplierCLM (m := fun k ↦ (smoothSymbol ν γ dt p k : ℂ))
    (exists_norm_smoothSymbol_le dt p hν hγ)
    ⟨1, fun k ↦ by rw [norm_conj]; exact norm_smoothSymbol_le_one dt p hν hγ k⟩ f g
  rw [smoothOp_def, h]; congr 1
  exact UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ by simp

/-- Positive semidefiniteness of the smoothing operator $S$: $\mathrm{Re}\,\langle S f, f \rangle
\ge 0$. -/
theorem inner_smoothOp_re_nonneg (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (f : TorusL2) :
    0 ≤ (⟪smoothOp ν γ dt p hν hγ f, f⟫_ℂ).re := by
  have hγ2 : 0 ≤ γ / 2 := by linarith
  let Shalf := smoothOp ν (γ / 2) dt p hν hγ2
  have hsym : ∀ k : Fin 2 → ℤ, (smoothSymbol ν γ dt p k : ℂ) =
      (smoothSymbol ν (γ / 2) dt p k : ℂ) * (smoothSymbol ν (γ / 2) dt p k : ℂ) := fun k ↦ by
    rw [← ofReal_mul, smoothSymbol_def, smoothSymbol_def, ← Real.exp_add]; congr 2; ring
  have hcomp : smoothOp ν γ dt p hν hγ f = Shalf (Shalf f) :=
    UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ by simp [Shalf, ← mul_assoc, ← hsym k]
  rw [hcomp, inner_smoothOp_self_adjoint ν (γ / 2) dt p hν hγ2 (Shalf f) f,
    ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  exact sq_nonneg _

/-! ### 4. Unbounded $\ell^2$-Domain Fourier Multipliers $P$ and $L$ -/

/-- Membership in the $\ell^2$ Fourier multiplier domain of a symbol $m : \mathbb{Z}^2 \to
\mathbb{C}$. -/
def InSymbolDomain (m : (Fin 2 → ℤ) → ℂ) (f : TorusL2) : Prop :=
  Memℓp (fun k ↦ m k * mFourierCoeff f k) 2

theorem inSymbolDomain_def (m : (Fin 2 → ℤ) → ℂ) (f : TorusL2) :
    InSymbolDomain m f ↔ Memℓp (fun k ↦ m k * mFourierCoeff f k) 2 := Iff.rfl

theorem inSymbolDomain_iff_summable (m : (Fin 2 → ℤ) → ℂ) (f : TorusL2) :
    InSymbolDomain m f ↔ Summable (fun k : Fin 2 → ℤ ↦ ‖m k * mFourierCoeff f k‖ ^ 2) := by
  rw [inSymbolDomain_def, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

@[simp]
theorem inSymbolDomain_zero (m : (Fin 2 → ℤ) → ℂ) : InSymbolDomain m 0 := by
  rw [inSymbolDomain_iff_summable]
  have h0 : (fun k : Fin 2 → ℤ ↦ ‖m k * mFourierCoeff (0 : TorusL2) k‖ ^ 2) = fun _ ↦ 0 :=
    funext fun k ↦ by rw [mFourierCoeff_zero_torusL2, mul_zero, norm_zero, sq, mul_zero]
  rw [h0]
  exact summable_zero

theorem inSymbolDomain_add {m : (Fin 2 → ℤ) → ℂ} {f g : TorusL2}
    (hf : InSymbolDomain m f) (hg : InSymbolDomain m g) : InSymbolDomain m (f + g) := by
  have hsum : (fun k : Fin 2 → ℤ ↦ m k * mFourierCoeff (f + g) k) =
      (fun k ↦ m k * mFourierCoeff f k) + (fun k ↦ m k * mFourierCoeff g k) :=
    funext fun k ↦ by rw [mFourierCoeff_add_torusL2, Pi.add_apply, mul_add]
  rw [InSymbolDomain, hsum]
  exact hf.add hg

theorem inSymbolDomain_sub {m : (Fin 2 → ℤ) → ℂ} {f g : TorusL2}
    (hf : InSymbolDomain m f) (hg : InSymbolDomain m g) : InSymbolDomain m (f - g) := by
  have hsub : (fun k : Fin 2 → ℤ ↦ m k * mFourierCoeff (f - g) k) =
      (fun k ↦ m k * mFourierCoeff f k) - (fun k ↦ m k * mFourierCoeff g k) :=
    funext fun k ↦ by rw [mFourierCoeff_sub_torusL2, Pi.sub_apply, mul_sub]
  rw [InSymbolDomain, hsub]
  exact hf.sub hg

theorem inSymbolDomain_smul {m : (Fin 2 → ℤ) → ℂ} (c : ℂ) {f : TorusL2}
    (hf : InSymbolDomain m f) : InSymbolDomain m (c • f) := by
  have hsmul : (fun k : Fin 2 → ℤ ↦ m k * mFourierCoeff (c • f) k) =
      c • (fun k ↦ m k * mFourierCoeff f k) :=
    funext fun k ↦ by rw [mFourierCoeff_smul_torusL2, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [InSymbolDomain, hsmul]
  exact hf.const_smul c

theorem inSymbolDomain_of_bounded {m : (Fin 2 → ℤ) → ℂ} (hm : ∃ C, ∀ k, ‖m k‖ ≤ C)
    (f : TorusL2) : InSymbolDomain m f := by
  obtain ⟨C, hC⟩ := hm
  rw [inSymbolDomain_iff_summable]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
    ((hasSum_sq_mFourierCoeff_torusL2 f).summable.mul_left (C ^ 2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC k) 2) (sq_nonneg _)

/-- General $\ell^2$-domain Fourier multiplier on `TorusL2`, returning $0$ outside
`InSymbolDomain m`. -/
def fourierMul (m : (Fin 2 → ℤ) → ℂ) (f : TorusL2) : TorusL2 := by
  classical
  exact if hf : InSymbolDomain m f then
    torusFourierRepr.symm ⟨fun k ↦ m k * mFourierCoeff f k, hf⟩
  else 0

/-- Fourier coefficient formula for `fourierMul` on its domain `InSymbolDomain m f`. -/
theorem mFourierCoeff_fourierMul {m : (Fin 2 → ℤ) → ℂ} {f : TorusL2}
    (hf : InSymbolDomain m f) (k : Fin 2 → ℤ) :
    mFourierCoeff (fourierMul m f) k = m k * mFourierCoeff f k := by
  have hEq : fourierMul m f = torusFourierRepr.symm ⟨fun j ↦ m j * mFourierCoeff f j, hf⟩ := by
    unfold fourierMul
    split_ifs
    rfl
  rw [hEq, ← torusFourierRepr_apply, LinearIsometryEquiv.apply_symm_apply]

theorem fourierMul_of_not_inSymbolDomain {m : (Fin 2 → ℤ) → ℂ} {f : TorusL2}
    (hf : ¬InSymbolDomain m f) : fourierMul m f = 0 := by
  unfold fourierMul
  split_ifs
  rfl

@[simp]
theorem fourierMul_zero (m : (Fin 2 → ℤ) → ℂ) : fourierMul m 0 = 0 := by
  refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_fourierMul (inSymbolDomain_zero m) k, mFourierCoeff_zero_torusL2, mul_zero]

theorem hasSum_sq_fourierMul {m : (Fin 2 → ℤ) → ℂ} {f : TorusL2} (hf : InSymbolDomain m f) :
    HasSum (fun k : Fin 2 → ℤ ↦ ‖m k * mFourierCoeff f k‖ ^ 2) (‖fourierMul m f‖ ^ 2) :=
  (hasSum_sq_mFourierCoeff_torusL2 (fourierMul m f)).congr_fun fun k ↦ by
    rw [mFourierCoeff_fourierMul hf k]

theorem fourierMul_add {m : (Fin 2 → ℤ) → ℂ} {f g : TorusL2}
    (hf : InSymbolDomain m f) (hg : InSymbolDomain m g) :
    fourierMul m (f + g) = fourierMul m f + fourierMul m g := by
  refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_fourierMul (inSymbolDomain_add hf hg) k, mFourierCoeff_add_torusL2,
    mFourierCoeff_add_torusL2, mFourierCoeff_fourierMul hf k, mFourierCoeff_fourierMul hg k,
    mul_add]

theorem fourierMul_sub {m : (Fin 2 → ℤ) → ℂ} {f g : TorusL2}
    (hf : InSymbolDomain m f) (hg : InSymbolDomain m g) :
    fourierMul m (f - g) = fourierMul m f - fourierMul m g := by
  refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_fourierMul (inSymbolDomain_sub hf hg) k, mFourierCoeff_sub_torusL2,
    mFourierCoeff_sub_torusL2, mFourierCoeff_fourierMul hf k, mFourierCoeff_fourierMul hg k,
    mul_sub]

theorem fourierMul_smul {m : (Fin 2 → ℤ) → ℂ} (c : ℂ) {f : TorusL2}
    (hf : InSymbolDomain m f) :
    fourierMul m (c • f) = c • fourierMul m f := by
  refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_fourierMul (inSymbolDomain_smul c hf) k, mFourierCoeff_smul_torusL2,
    mFourierCoeff_smul_torusL2, mFourierCoeff_fourierMul hf k, mul_left_comm]

/-- Fractional Laplacian power multiplier $P f$ with symbol $\lambda_{j,k}^p$. -/
def powerOp (ν p : ℝ) (f : TorusL2) : TorusL2 :=
  fourierMul (fun k ↦ (powerSymbol ν p k : ℂ)) f

theorem powerOp_def (ν p : ℝ) (f : TorusL2) :
    powerOp ν p f = fourierMul (fun k ↦ (powerSymbol ν p k : ℂ)) f := by rfl

theorem mFourierCoeff_powerOp {ν p : ℝ} {f : TorusL2}
    (hf : InSymbolDomain (fun k ↦ (powerSymbol ν p k : ℂ)) f) (k : Fin 2 → ℤ) :
    mFourierCoeff (powerOp ν p f) k = (powerSymbol ν p k : ℂ) * mFourierCoeff f k :=
  mFourierCoeff_fourierMul hf k

/-- Constant-coefficient advection-diffusion Fourier multiplier $L f$ with symbol $g_{j,k}$. -/
def linOp (ν a b : ℝ) (f : TorusL2) : TorusL2 :=
  fourierMul (linOpSymbol ν a b) f

theorem linOp_def (ν a b : ℝ) (f : TorusL2) :
    linOp ν a b f = fourierMul (linOpSymbol ν a b) f := by rfl

theorem mFourierCoeff_linOp {ν a b : ℝ} {f : TorusL2}
    (hf : InSymbolDomain (linOpSymbol ν a b) f) (k : Fin 2 → ℤ) :
    mFourierCoeff (linOp ν a b f) k = linOpSymbol ν a b k * mFourierCoeff f k :=
  mFourierCoeff_fourierMul hf k

/-- Embedding of a smooth periodic function $f \in C^\infty(\mathbb{T}^2; \mathbb{C})$ into
`TorusL2`. -/
def smoothToL2 (f : UnitAddTorus (Fin 2) → ℂ)
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) : TorusL2 :=
  ContinuousMap.toLp (E := ℂ) 2 volume ℂ
    ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩

@[simp]
theorem mFourierCoeff_smoothToL2 {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) (k : Fin 2 → ℤ) :
    mFourierCoeff (smoothToL2 f hf) k = mFourierCoeff f k := by
  let fc : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨f, TauCeti.UnitAddTorus.continuous_of_mem_smoothFunctions hf⟩
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume fc] with z hz
  change mFourier (-k) z • (smoothToL2 f hf : UnitAddTorus (Fin 2) → ℂ) z = mFourier (-k) z • f z
  exact congrArg (mFourier (-k) z • ·) hz

/-- First unit coordinate vector $e_1 = (1, 0) \in \mathbb{R}^2$. -/
def dirX : Fin 2 → ℝ := ![1, 0]

/-- Second unit coordinate vector $e_2 = (0, 1) \in \mathbb{R}^2$. -/
def dirY : Fin 2 → ℝ := ![0, 1]

/-- Pointwise differential operator $\nu \Delta f - a f_x - b f_y$ on the two-dimensional torus,
expressed via iterated directional derivatives along `dirX` and `dirY`. -/
def pdeLinOp (ν a b : ℝ) (f : UnitAddTorus (Fin 2) → ℂ) : UnitAddTorus (Fin 2) → ℂ :=
  (ν : ℂ) • (UnitAddTorus.lineDeriv (UnitAddTorus.lineDeriv f dirX) dirX +
      UnitAddTorus.lineDeriv (UnitAddTorus.lineDeriv f dirY) dirY) -
    (a : ℂ) • UnitAddTorus.lineDeriv f dirX -
    (b : ℂ) • UnitAddTorus.lineDeriv f dirY

theorem pdeLinOp_mem_smoothFunctions (ν a b : ℝ) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    pdeLinOp ν a b f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) := by
  have hfx := UnitAddTorus.lineDeriv_mem_smoothFunctions hf dirX
  have hfy := UnitAddTorus.lineDeriv_mem_smoothFunctions hf dirY
  have hfxx := UnitAddTorus.lineDeriv_mem_smoothFunctions hfx dirX
  have hfyy := UnitAddTorus.lineDeriv_mem_smoothFunctions hfy dirY
  exact Submodule.sub_mem _
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _ hfxx hfyy))
      (Submodule.smul_mem _ _ hfx))
    (Submodule.smul_mem _ _ hfy)

/-- The Fourier coefficients of $\nu \Delta f - a f_x - b f_y$ equal $g_{j,k} \hat{f}_{j,k}$ for
every smooth function $f \in C^\infty(\mathbb{T}^2; \mathbb{C})$. -/
theorem mFourierCoeff_pdeLinOp (ν a b : ℝ) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) (k : Fin 2 → ℤ) :
    mFourierCoeff (pdeLinOp ν a b f) k = linOpSymbol ν a b k * mFourierCoeff f k := by
  have hfx := UnitAddTorus.lineDeriv_mem_smoothFunctions hf dirX
  have hfy := UnitAddTorus.lineDeriv_mem_smoothFunctions hf dirY
  have hfxx := UnitAddTorus.lineDeriv_mem_smoothFunctions hfx dirX
  have hfyy := UnitAddTorus.lineDeriv_mem_smoothFunctions hfy dirY
  have i_fx := TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hfx
  have i_fy := TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hfy
  have i_fxx := TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hfxx
  have i_fyy := TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions hfyy
  have hsub {u v : UnitAddTorus (Fin 2) → ℂ} (hu : Integrable u) (hv : Integrable v) :
      mFourierCoeff (u - v) k = mFourierCoeff u k - mFourierCoeff v k := by
    have hneg : u - v = u + (-1 : ℂ) • v := by ext z; simp [sub_eq_add_neg]
    rw [hneg, UnitAddTorus.mFourierCoeff_add hu (hv.smul (-1 : ℂ)) k,
      UnitAddTorus.mFourierCoeff_smul]
    ring
  have hd1 : mFourierCoeff (pdeLinOp ν a b f) k =
      (ν : ℂ) * (mFourierCoeff (UnitAddTorus.lineDeriv (UnitAddTorus.lineDeriv f dirX) dirX) k +
        mFourierCoeff (UnitAddTorus.lineDeriv (UnitAddTorus.lineDeriv f dirY) dirY) k) -
      (a : ℂ) * mFourierCoeff (UnitAddTorus.lineDeriv f dirX) k -
      (b : ℂ) * mFourierCoeff (UnitAddTorus.lineDeriv f dirY) k := by
    unfold pdeLinOp
    rw [hsub ((i_fxx.add i_fyy).smul (ν : ℂ) |>.sub (i_fx.smul (a : ℂ))) (i_fy.smul (b : ℂ)),
      hsub ((i_fxx.add i_fyy).smul (ν : ℂ)) (i_fx.smul (a : ℂ)),
      UnitAddTorus.mFourierCoeff_smul, UnitAddTorus.mFourierCoeff_smul,
      UnitAddTorus.mFourierCoeff_smul, UnitAddTorus.mFourierCoeff_add i_fxx i_fyy]
    simp only [smul_eq_mul]
  rw [hd1,
    UnitAddTorus.mFourierCoeff_lineDeriv hfx dirX k,
    UnitAddTorus.mFourierCoeff_lineDeriv hf dirX k,
    UnitAddTorus.mFourierCoeff_lineDeriv hfy dirY k,
    UnitAddTorus.mFourierCoeff_lineDeriv hf dirY k]
  simp only [Fin.sum_univ_two, dirX, dirY, Matrix.cons_val_zero, Matrix.cons_val_one,
    ofReal_one, ofReal_zero, mul_one, mul_zero, add_zero, zero_add]
  rw [linOpSymbol_def, eigenval_def, freqNormSq_def]
  push_cast
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination (4 * (Real.pi : ℂ) ^ 2 * ν * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) *
    mFourierCoeff f k) * hI2

private lemma freqNormSq_le_two_mul_norm_sq (k : Fin 2 → ℤ) :
    freqNormSq k ≤ 2 * ‖k‖ ^ 2 := by
  have h0 : |(k 0 : ℝ)| ≤ ‖k‖ := by
    simpa [Int.norm_eq_abs] using norm_le_pi_norm k (0 : Fin 2)
  have h1 : |(k 1 : ℝ)| ≤ ‖k‖ := by
    simpa [Int.norm_eq_abs] using norm_le_pi_norm k (1 : Fin 2)
  have h0sq : (k 0 : ℝ) ^ 2 ≤ ‖k‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h1sq : (k 1 : ℝ) ^ 2 ≤ ‖k‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [freqNormSq_def]
  linarith

private lemma inSymbolDomain_of_poly_growth {m : (Fin 2 → ℤ) → ℂ}
    {C : ℝ} {N : ℕ} (hm : ∀ k, ‖m k‖ ≤ C * (1 + ‖k‖) ^ N)
    {f : UnitAddTorus (Fin 2) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    InSymbolDomain m (smoothToL2 f hf) := by
  rw [inSymbolDomain_iff_summable]
  have hsum1 := TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hf zero_le_one N
  let M : ℝ := ∑' k : Fin 2 → ℤ, ‖mFourierCoeff f k‖ * (1 + 1 * ‖k‖) ^ N
  have hnonneg : ∀ k : Fin 2 → ℤ, 0 ≤ ‖mFourierCoeff f k‖ * (1 + 1 * ‖k‖) ^ N := fun k ↦
    mul_nonneg (norm_nonneg _) (pow_nonneg (by positivity) _)
  have hbound : ∀ k : Fin 2 → ℤ, ‖mFourierCoeff f k‖ * (1 + 1 * ‖k‖) ^ N ≤ M := fun k ↦
    hsum1.le_tsum k fun j _ ↦ hnonneg j
  have hsum2 : Summable (fun k : Fin 2 → ℤ ↦ (‖mFourierCoeff f k‖ * (1 + 1 * ‖k‖) ^ N) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hsum1.mul_left M)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hbound k) (hnonneg k)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hsum2.mul_left (C ^ 2))
  rw [mFourierCoeff_smoothToL2, norm_mul, mul_pow]
  have hmk : ‖m k‖ ^ 2 ≤ (C * (1 + ‖k‖) ^ N) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hm k) 2
  calc
    ‖m k‖ ^ 2 * ‖mFourierCoeff f k‖ ^ 2
        ≤ (C * (1 + ‖k‖) ^ N) ^ 2 * ‖mFourierCoeff f k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmk (sq_nonneg _)
    _ = C ^ 2 * (‖mFourierCoeff f k‖ * (1 + 1 * ‖k‖) ^ N) ^ 2 := by ring

private lemma poly_bound_powerSymbol (ν p : ℝ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ k : Fin 2 → ℤ, ‖(powerSymbol ν p k : ℂ)‖ ≤ C * (1 + ‖k‖) ^ N := by
  obtain ⟨m, hm⟩ := exists_nat_ge |p|
  let A : ℝ := 1 + 8 * Real.pi ^ 2 * |ν|
  have hA_term : 0 ≤ 8 * Real.pi ^ 2 * |ν| := by positivity
  have hA1 : 1 ≤ A := by dsimp [A]; linarith
  have hrp0 : 0 ≤ (4 * Real.pi ^ 2 * |ν|) ^ p := Real.rpow_nonneg (by positivity) p
  let B : ℝ := 1 + (4 * Real.pi ^ 2 * |ν|) ^ p
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hBA0 : 0 ≤ B * A ^ m := mul_nonneg (by linarith) (pow_nonneg (by linarith) m)
  refine ⟨B * A ^ m, 2 * m, hBA0, fun k ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, powerSymbol_def]
  have habs : |(eigenval ν k) ^ p| ≤ |eigenval ν k| ^ p := Real.abs_rpow_le_abs_rpow _ _
  have he_abs : |eigenval ν k| = 4 * Real.pi ^ 2 * |ν| * freqNormSq k := by
    rw [eigenval_def, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2),
      abs_of_nonneg (freqNormSq_nonneg k)]
  refine habs.trans ?_
  have h1k : (1 : ℝ) ≤ (1 + ‖k‖) ^ (2 * m) := one_le_pow₀ (by linarith [norm_nonneg k])
  have h1Am : (1 : ℝ) ≤ A ^ m := one_le_pow₀ hA1
  have h1All : (1 : ℝ) ≤ B * A ^ m * (1 + ‖k‖) ^ (2 * m) := by
    calc
      (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ B * A ^ m * (1 + ‖k‖) ^ (2 * m) := by gcongr
  by_cases he : |eigenval ν k| = 0
  · rw [he]
    by_cases hp0 : p = 0
    · subst hp0
      rw [Real.rpow_zero]
      exact h1All
    · rw [Real.zero_rpow hp0]
      positivity
  · rcases le_or_gt 1 |eigenval ν k| with hge1 | hlt1
    · have hp_le : p ≤ (m : ℝ) := (le_abs_self p).trans hm
      have hrp : |eigenval ν k| ^ p ≤ |eigenval ν k| ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hge1 hp_le
      rw [Real.rpow_natCast] at hrp
      have he_le : |eigenval ν k| ≤ A * (1 + ‖k‖) ^ 2 := by
        have hfn := freqNormSq_le_two_mul_norm_sq k
        have hsq : ‖k‖ ^ 2 ≤ (1 + ‖k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg k) (by linarith [norm_nonneg k]) 2
        rw [he_abs]
        calc
          4 * Real.pi ^ 2 * |ν| * freqNormSq k ≤ 4 * Real.pi ^ 2 * |ν| * (2 * ‖k‖ ^ 2) := by gcongr
          _ = 8 * Real.pi ^ 2 * |ν| * ‖k‖ ^ 2 := by ring
          _ ≤ 8 * Real.pi ^ 2 * |ν| * (1 + ‖k‖) ^ 2 := by gcongr
          _ ≤ A * (1 + ‖k‖) ^ 2 := by dsimp [A]; nlinarith [sq_nonneg (1 + ‖k‖)]
      calc
        |eigenval ν k| ^ p ≤ |eigenval ν k| ^ m := hrp
        _ ≤ (A * (1 + ‖k‖) ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg _) he_le m
        _ = 1 * (A ^ m * (1 + ‖k‖) ^ (2 * m)) := by rw [one_mul, mul_pow, ← pow_mul]
        _ ≤ B * A ^ m * (1 + ‖k‖) ^ (2 * m) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right hB1 (by positivity)
    · rcases le_or_gt 0 p with hp0 | hpneg
      · exact (Real.rpow_le_one (abs_nonneg _) hlt1.le hp0).trans h1All
      · have hk_ne : k ≠ 0 := by
          rintro rfl
          simp [eigenval] at he
        have hν_pos : 0 < |ν| := by
          by_contra hν0
          have hν_eq : |ν| = 0 := le_antisymm (not_lt.mp hν0) (abs_nonneg ν)
          rw [he_abs, hν_eq] at he
          simp at he
        have he_ge : 4 * Real.pi ^ 2 * |ν| ≤ |eigenval ν k| := by
          rw [he_abs]
          exact le_mul_of_one_le_right (by positivity) (one_le_freqNormSq_of_ne_zero hk_ne)
        have hc_pos : 0 < 4 * Real.pi ^ 2 * |ν| := by positivity
        have hrp : |eigenval ν k| ^ p ≤ (4 * Real.pi ^ 2 * |ν|) ^ p :=
          Real.rpow_le_rpow_of_nonpos hc_pos he_ge hpneg.le
        have hleB : (4 * Real.pi ^ 2 * |ν|) ^ p ≤ B := by dsimp [B]; linarith
        have hBA : B ≤ B * A ^ m * (1 + ‖k‖) ^ (2 * m) := by
          calc
            B = B * 1 * 1 := by ring
            _ ≤ B * A ^ m * (1 + ‖k‖) ^ (2 * m) := by
              have hB0 : 0 ≤ B := by linarith
              gcongr
        linarith

private lemma poly_bound_linOpSymbol (ν a b : ℝ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
      ∀ k : Fin 2 → ℤ, ‖linOpSymbol ν a b k‖ ≤ C * (1 + ‖k‖) ^ N := by
  let C : ℝ := 8 * Real.pi ^ 2 * |ν| + 4 * Real.pi * (|a| + |b|)
  refine ⟨C, 2, by positivity, fun k ↦ ?_⟩
  have hfn := freqNormSq_le_two_mul_norm_sq k
  have hk0 : |(k 0 : ℝ)| ≤ ‖k‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm k (0 : Fin 2)
  have hk1 : |(k 1 : ℝ)| ≤ ‖k‖ := by simpa [Int.norm_eq_abs] using norm_le_pi_norm k (1 : Fin 2)
  have hsq1 : ‖k‖ ^ 2 ≤ (1 + ‖k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg k) (by linarith [norm_nonneg k]) 2
  have hk_le : ‖k‖ ≤ (1 + ‖k‖) ^ 2 := by nlinarith [norm_nonneg k]
  have h1 : ‖-(eigenval ν k : ℂ)‖ ≤ 8 * Real.pi ^ 2 * |ν| * (1 + ‖k‖) ^ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, eigenval_def, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2), abs_of_nonneg (freqNormSq_nonneg k)]
    calc
      4 * Real.pi ^ 2 * |ν| * freqNormSq k ≤ 4 * Real.pi ^ 2 * |ν| * (2 * ‖k‖ ^ 2) := by gcongr
      _ = 8 * Real.pi ^ 2 * |ν| * ‖k‖ ^ 2 := by ring
      _ ≤ 8 * Real.pi ^ 2 * |ν| * (1 + ‖k‖) ^ 2 := by gcongr
  have h2 : ‖2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * k 0 + (b : ℂ) * k 1)‖ ≤
      4 * Real.pi * (|a| + |b|) * (1 + ‖k‖) ^ 2 := by
    have hcast : ((a : ℂ) * k 0 + (b : ℂ) * k 1) = ((a * k 0 + b * k 1 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, norm_I, mul_one, hcast, Complex.norm_real, Real.norm_eq_abs]
    have hadv : |a * (k 0 : ℝ) + b * (k 1 : ℝ)| ≤ (|a| + |b|) * (1 + ‖k‖) ^ 2 := by
      calc
        |a * (k 0 : ℝ) + b * (k 1 : ℝ)| ≤ |a| * |(k 0 : ℝ)| + |b| * |(k 1 : ℝ)| := by
          simpa only [abs_mul] using abs_add_le (a * (k 0 : ℝ)) (b * (k 1 : ℝ))
        _ ≤ |a| * ‖k‖ + |b| * ‖k‖ := by gcongr
        _ = (|a| + |b|) * ‖k‖ := by ring
        _ ≤ (|a| + |b|) * (1 + ‖k‖) ^ 2 := by gcongr
    calc
      2 * Real.pi * |a * (k 0 : ℝ) + b * (k 1 : ℝ)|
          ≤ 2 * Real.pi * ((|a| + |b|) * (1 + ‖k‖) ^ 2) := by gcongr
      _ ≤ 4 * Real.pi * (|a| + |b|) * (1 + ‖k‖) ^ 2 := by
          have : 0 ≤ Real.pi * (|a| + |b|) * (1 + ‖k‖) ^ 2 := by positivity
          linarith
  calc
    ‖linOpSymbol ν a b k‖ ≤
        ‖-(eigenval ν k : ℂ)‖ +
          ‖2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * k 0 + (b : ℂ) * k 1)‖ :=
      norm_sub_le _ _
    _ ≤ 8 * Real.pi ^ 2 * |ν| * (1 + ‖k‖) ^ 2 + 4 * Real.pi * (|a| + |b|) * (1 + ‖k‖) ^ 2 :=
      add_le_add h1 h2
    _ = C * (1 + ‖k‖) ^ 2 := by dsimp [C]; ring

/-- Every smooth function on $\mathbb{T}^2$ lies in the $\ell^2$ domain of $P$. -/
theorem smoothToL2_in_powerOp_domain (ν p : ℝ) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    InSymbolDomain (fun k ↦ (powerSymbol ν p k : ℂ)) (smoothToL2 f hf) := by
  obtain ⟨C, N, _, hm⟩ := poly_bound_powerSymbol ν p
  exact inSymbolDomain_of_poly_growth hm hf

/-- Every smooth function on $\mathbb{T}^2$ lies in the $\ell^2$ domain of $L$. -/
theorem smoothToL2_in_linOp_domain (ν a b : ℝ) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    InSymbolDomain (linOpSymbol ν a b) (smoothToL2 f hf) := by
  obtain ⟨C, N, _, hm⟩ := poly_bound_linOpSymbol ν a b
  exact inSymbolDomain_of_poly_growth hm hf

/-- On $C^\infty(\mathbb{T}^2; \mathbb{C})$, the Fourier multiplier `linOp` agrees with the
pointwise differential operator $\nu \Delta f - a f_x - b f_y$. -/
theorem linOp_smoothToL2_eq_pdeLinOp (ν a b : ℝ) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    linOp ν a b (smoothToL2 f hf) =
      smoothToL2 (pdeLinOp ν a b f) (pdeLinOp_mem_smoothFunctions ν a b hf) := by
  refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
  rw [mFourierCoeff_linOp (smoothToL2_in_linOp_domain ν a b hf) k,
    mFourierCoeff_smoothToL2, mFourierCoeff_smoothToL2, mFourierCoeff_pdeLinOp ν a b hf k]

/-- For every smooth function $f \in C^\infty(\mathbb{T}^2; \mathbb{C})$, $L f$ lies in the
$\ell^2$ domain of $P$, and $P(Lf)$ has Fourier coefficients $\lambda_{j,k}^p g_{j,k}
\hat{f}_{j,k}$. -/
theorem linOp_smoothToL2_in_powerOp_domain (ν p a b : ℝ) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    InSymbolDomain (fun k ↦ (powerSymbol ν p k : ℂ)) (linOp ν a b (smoothToL2 f hf)) := by
  rw [linOp_smoothToL2_eq_pdeLinOp ν a b hf]
  exact smoothToL2_in_powerOp_domain ν p (pdeLinOp_mem_smoothFunctions ν a b hf)

theorem mFourierCoeff_powerOp_linOp_smoothToL2 (ν p a b : ℝ) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) (k : Fin 2 → ℤ) :
    mFourierCoeff (powerOp ν p (linOp ν a b (smoothToL2 f hf))) k =
      (powerSymbol ν p k : ℂ) * (linOpSymbol ν a b k * mFourierCoeff f k) := by
  rw [mFourierCoeff_powerOp (linOp_smoothToL2_in_powerOp_domain ν p a b hf) k,
    mFourierCoeff_linOp (smoothToL2_in_linOp_domain ν a b hf) k, mFourierCoeff_smoothToL2]

/-! ### 5. Two-Component Operators $\Lambda$, $\Lambda G$, and $G$ -/

/-- Diagonal two-component smoothing operator $\Lambda = \mathrm{diag}(S, S)$ on `Vec2L2`. -/
def lambdaOp (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) : Vec2L2 →L[ℂ] Vec2L2 :=
  let S := smoothOp ν γ dt p hν hγ
  (WithLp.prodContinuousLinearEquiv 2 ℂ TorusL2 TorusL2).symm.toContinuousLinearMap.comp
    ((S.prodMap S).comp
      (WithLp.prodContinuousLinearEquiv 2 ℂ TorusL2 TorusL2).toContinuousLinearMap)

@[simp]
theorem lambdaOp_fst (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (V : Vec2L2) :
    (lambdaOp ν γ dt p hν hγ V).fst = smoothOp ν γ dt p hν hγ V.fst := by rfl

@[simp]
theorem lambdaOp_snd (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (V : Vec2L2) :
    (lambdaOp ν γ dt p hν hγ V).snd = smoothOp ν γ dt p hν hγ V.snd := by rfl

/-- Contraction bound $\|\Lambda\| \le 1$ on `Vec2L2`. -/
theorem norm_lambdaOp_le_one (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    ‖lambdaOp ν γ dt p hν hγ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun V ↦ ?_
  have hsq : ‖lambdaOp ν γ dt p hν hγ V‖ ^ 2 ≤ (1 * ‖V‖) ^ 2 := by
    rw [one_mul, vec2L2_norm_sq, vec2L2_norm_sq, lambdaOp_fst, lambdaOp_snd]
    exact add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (norm_smoothOp_apply_le ν γ dt p hν hγ V.fst) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_smoothOp_apply_le ν γ dt p hν hγ V.snd) 2)
  nlinarith [norm_nonneg (lambdaOp ν γ dt p hν hγ V), norm_nonneg V]

/-- Uniform boundedness of $\sigma_{j,k} |g_{j,k}|$ over all frequencies $k \in \mathbb{Z}^2$
whenever $\nu > 0$, $\gamma > 0$, $\Delta t \ne 0$, and $p > 1$. -/
theorem exists_bound_smoothSymbol_mul_linOpSymbol {ν γ dt p : ℝ} (a b : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : Fin 2 → ℤ, smoothSymbol ν γ dt p k * ‖linOpSymbol ν a b k‖ ≤ C := by
  have hc : 0 < γ * |dt| := mul_pos hγ (abs_pos.mpr hdt)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpi : 0 < 4 * Real.pi ^ 2 * ν := by positivity
  let K : ℝ := 1 + 4 * Real.pi * (|a| + |b|) / (4 * Real.pi ^ 2 * ν)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K / (γ * |dt|) ^ (1 / p), by positivity, fun k ↦ ?_⟩
  by_cases hk : k = 0
  · subst hk
    simp only [linOpSymbol_zero, norm_zero, mul_zero]
    positivity
  · have hfn1 : 1 ≤ freqNormSq k := one_le_freqNormSq_of_ne_zero hk
    have he_pos : 0 < eigenval ν k := eigenval_pos_of_ne_zero hν hk
    have h1_le : 1 ≤ eigenval ν k / (4 * Real.pi ^ 2 * ν) := by
      rw [eigenval_def, mul_div_cancel_left₀ _ hpi.ne']
      exact hfn1
    have hfn_eq : freqNormSq k = eigenval ν k / (4 * Real.pi ^ 2 * ν) := by
      rw [eigenval_def, mul_div_cancel_left₀ _ hpi.ne']
    have hlin : ‖linOpSymbol ν a b k‖ ≤ K * eigenval ν k := by
      calc
        ‖linOpSymbol ν a b k‖
            ≤ eigenval ν k + 2 * Real.pi * (|a| + |b|) * (1 + freqNormSq k) :=
              norm_linOpSymbol_le ν a b hν.le k
        _ ≤ eigenval ν k + 2 * Real.pi * (|a| + |b|) *
              (eigenval ν k / (4 * Real.pi ^ 2 * ν) + eigenval ν k / (4 * Real.pi ^ 2 * ν)) := by
              rw [hfn_eq]
              gcongr
        _ = K * eigenval ν k := by
              dsimp [K]
              ring
    let u : ℝ := (γ * |dt|) ^ (1 / p) * eigenval ν k
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hup : u ^ p = γ * |dt| * (eigenval ν k) ^ p := by
      dsimp [u]
      rw [Real.mul_rpow (by positivity) he_pos.le, ← Real.rpow_mul hc.le,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hu_le : u ≤ 1 + u ^ p := by
      rcases le_or_gt u 1 with hu1 | hu1
      · linarith [Real.rpow_nonneg hu_pos.le p]
      · have h2 : u ≤ u ^ p := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1.le hp.le
        linarith
    have hexp_le : Real.exp (-(u ^ p)) * u ≤ 1 := by
      have h3 : 1 + u ^ p ≤ Real.exp (u ^ p) := by linarith [Real.add_one_le_exp (u ^ p)]
      calc
        Real.exp (-(u ^ p)) * u ≤ Real.exp (-(u ^ p)) * Real.exp (u ^ p) :=
          mul_le_mul_of_nonneg_left (hu_le.trans h3) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h_eig : eigenval ν k = u / (γ * |dt|) ^ (1 / p) := by
      dsimp [u]
      rw [mul_div_cancel_left₀ _ (by positivity)]
    calc
      smoothSymbol ν γ dt p k * ‖linOpSymbol ν a b k‖
          ≤ smoothSymbol ν γ dt p k * (K * eigenval ν k) :=
            mul_le_mul_of_nonneg_left hlin (smoothSymbol_nonneg ν γ dt p k)
      _ = (K / (γ * |dt|) ^ (1 / p)) * (Real.exp (-(u ^ p)) * u) := by
            rw [smoothSymbol_def, show -γ * |dt| * eigenval ν k ^ p = -(u ^ p) by linarith [hup],
              h_eig]
            ring
      _ ≤ K / (γ * |dt|) ^ (1 / p) :=
            mul_le_of_le_one_right (by positivity) hexp_le

private def smoothLinOpCLM (ν γ dt p a b : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) : TorusL2 →L[ℂ] TorusL2 :=
  UnitAddTorus.scalarMultiplierCLM
    (fun k ↦ (smoothSymbol ν γ dt p k : ℂ) * linOpSymbol ν a b k)
    (by
      obtain ⟨C, _, hC⟩ := exists_bound_smoothSymbol_mul_linOpSymbol a b hν hγ hdt hp
      refine ⟨C, fun k ↦ ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (smoothSymbol_nonneg ν γ dt p k)]
      exact hC k)

/-- Stabilized two-component amplification operator $\Lambda G : \mathrm{Vec2L2} \to
\mathrm{Vec2L2}$, bounded on the entire Hilbert space `Vec2L2` for $\nu > 0$, $\gamma > 0$,
$\Delta t \ne 0$, and $p > 1$. -/
def lambdaGOp (ν γ dt p a b : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) : Vec2L2 →L[ℂ] Vec2L2 :=
  let S := smoothOp ν γ dt p hν.le hγ.le
  let SL := smoothLinOpCLM ν γ dt p a b hν hγ hdt hp
  let fstMap : Vec2L2 →L[ℂ] TorusL2 := S.comp (WithLp.sndL 2 ℂ TorusL2 TorusL2)
  let sndMap : Vec2L2 →L[ℂ] TorusL2 :=
    S.comp (WithLp.fstL 2 ℂ TorusL2 TorusL2) +
      ((2 * dt : ℝ) : ℂ) • SL.comp (WithLp.sndL 2 ℂ TorusL2 TorusL2)
  (WithLp.prodContinuousLinearEquiv 2 ℂ TorusL2 TorusL2).symm.toContinuousLinearMap.comp
    (fstMap.prod sndMap)

/-- Modewise Fourier formula for the stabilized amplification operator $\Lambda G$:
$(\widehat{(\Lambda G V)_1}_k, \widehat{(\Lambda G V)_2}_k) =
(\sigma_k \widehat{V_2}_k, \sigma_k (\widehat{V_1}_k + 2 \Delta t \, g_k \widehat{V_2}_k))$. -/
theorem mFourierCoeff_lambdaGOp (ν γ dt p a b : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (V : Vec2L2) (k : Fin 2 → ℤ) :
    (mFourierCoeff (lambdaGOp ν γ dt p a b hν hγ hdt hp V).fst k,
      mFourierCoeff (lambdaGOp ν γ dt p a b hν hγ hdt hp V).snd k) =
      ((smoothSymbol ν γ dt p k : ℂ) * mFourierCoeff V.snd k,
        (smoothSymbol ν γ dt p k : ℂ) *
          (mFourierCoeff V.fst k +
            2 * (dt : ℂ) * linOpSymbol ν a b k * mFourierCoeff V.snd k)) := by
  ext
  · change mFourierCoeff (smoothOp ν γ dt p hν.le hγ.le V.snd) k = _
    rw [mFourierCoeff_smoothOp]
  · change mFourierCoeff (smoothOp ν γ dt p hν.le hγ.le V.fst +
        ((2 * dt : ℝ) : ℂ) • smoothLinOpCLM ν γ dt p a b hν hγ hdt hp V.snd) k = _
    rw [mFourierCoeff_add_torusL2, mFourierCoeff_smoothOp, mFourierCoeff_smul_torusL2]
    dsimp [smoothLinOpCLM]
    rw [UnitAddTorus.mFourierCoeff_scalarMultiplierCLM]
    push_cast
    ring

@[simp]
theorem mFourierCoeff_lambdaGOp_fst (ν γ dt p a b : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (V : Vec2L2) (k : Fin 2 → ℤ) :
    mFourierCoeff (lambdaGOp ν γ dt p a b hν hγ hdt hp V).fst k =
      (smoothSymbol ν γ dt p k : ℂ) * mFourierCoeff V.snd k :=
  congrArg Prod.fst (mFourierCoeff_lambdaGOp ν γ dt p a b hν hγ hdt hp V k)

@[simp]
theorem mFourierCoeff_lambdaGOp_snd (ν γ dt p a b : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (V : Vec2L2) (k : Fin 2 → ℤ) :
    mFourierCoeff (lambdaGOp ν γ dt p a b hν hγ hdt hp V).snd k =
      (smoothSymbol ν γ dt p k : ℂ) *
        (mFourierCoeff V.fst k + 2 * (dt : ℂ) * linOpSymbol ν a b k * mFourierCoeff V.snd k) :=
  congrArg Prod.snd (mFourierCoeff_lambdaGOp ν γ dt p a b hν hγ hdt hp V k)

/-- Unstabilized leapfrog step operator $G V = [V_2, V_1 + 2 \Delta t \, L V_2]^T$ on `Vec2L2`. -/
def gVecApply (ν dt a b : ℝ) (V : Vec2L2) : Vec2L2 :=
  WithLp.toLp 2 (V.snd, V.fst + (2 * (dt : ℂ)) • linOp ν a b V.snd)

@[simp]
theorem gVecApply_fst (ν dt a b : ℝ) (V : Vec2L2) :
    (gVecApply ν dt a b V).fst = V.snd := by rfl

@[simp]
theorem gVecApply_snd (ν dt a b : ℝ) (V : Vec2L2) :
    (gVecApply ν dt a b V).snd = V.fst + (2 * (dt : ℂ)) • linOp ν a b V.snd := by rfl

/-- On the domain `InSymbolDomain (linOpSymbol ν a b) V.snd`, applying $\Lambda$ after $G$ agrees
with the bounded operator $\Lambda G$. -/
theorem lambdaOp_gVecApply_eq_lambdaGOp (ν γ dt p a b : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (V : Vec2L2)
    (hV : InSymbolDomain (linOpSymbol ν a b) V.snd) :
    lambdaOp ν γ dt p hν.le hγ.le (gVecApply ν dt a b V) =
      lambdaGOp ν γ dt p a b hν hγ hdt hp V := by
  apply WithLp.ofLp_injective
  ext1
  · refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
    simp
  · refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
    rw [WithLp.ofLp_snd, WithLp.ofLp_snd, lambdaOp_snd, gVecApply_snd,
      mFourierCoeff_smoothOp, mFourierCoeff_add_torusL2, mFourierCoeff_smul_torusL2,
      mFourierCoeff_linOp hV k, mFourierCoeff_lambdaGOp_snd]
    ring

/-! ### 6. Exact Time-Continuous Linear PDE Solutions and Leapfrog Discretization -/

/-- Space-time $L^\infty([0, T]; L^2(\mathbb{T}^2))$ norm $|||h|||_{2,\infty} =
\sup_{0 \le t \le T} \|h(t)\|_2$. -/
def supL2Norm (T : ℝ) (h : ℝ → TorusL2) : ℝ :=
  sSup ((fun t ↦ ‖h t‖) '' Set.Icc 0 T)

theorem supL2Norm_def (T : ℝ) (h : ℝ → TorusL2) :
    supL2Norm T h = sSup ((fun t ↦ ‖h t‖) '' Set.Icc 0 T) := by rfl

theorem supL2Norm_nonneg (T : ℝ) (h : ℝ → TorusL2) : 0 ≤ supL2Norm T h := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨t, _, rfl⟩
  exact norm_nonneg (h t)

theorem norm_le_supL2Norm {T : ℝ} {h : ℝ → TorusL2}
    (hbdd : BddAbove ((fun t ↦ ‖h t‖) '' Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖h t‖ ≤ supL2Norm T h :=
  le_csSup hbdd ⟨t, ht, rfl⟩

theorem norm_le_supL2Norm_of_continuousOn {T : ℝ} {h : ℝ → TorusL2}
    (hcont : ContinuousOn h (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖h t‖ ≤ supL2Norm T h :=
  norm_le_supL2Norm (isCompact_Icc.image_of_continuousOn hcont.norm).bddAbove ht

/-- Exact time-smooth periodic solution $\omega : \mathbb{R} \to L^2(\mathbb{T}^2)$ of the
constant-coefficient advection-diffusion initial value problem $\omega_t = L \omega$ on $[0, T]$
with initial datum $\omega_0$, modal representation $\widehat{\omega(t)}_k = e^{g_k t}
\widehat{\omega_0}_k$, and spatial regularity ensuring bounded $|||P\omega|||_{2,\infty}$,
$|||P L \omega|||_{2,\infty}$, and $|||\omega_{ttt}|||_{2,\infty}$ norms. -/
structure ExactLinSol (ν a b p T : ℝ) where
  /-- Time-indexed $L^2(\mathbb{T}^2)$ trajectory $\omega(t)$. -/
  traj : ℝ → TorusL2
  /-- Initial datum $\omega_0 \in L^2(\mathbb{T}^2)$ at $t = 0$. -/
  initVal : TorusL2
  /-- Initial value condition $\omega(0) = \omega_0$. -/
  init_eq : traj 0 = initVal
  /-- Exact Fourier modal evolution $\widehat{\omega(t)}_k = e^{g_k t} \widehat{\omega_0}_k$ on
  $[0, T]$. -/
  modal_eq : ∀ t ∈ Set.Icc 0 T, ∀ k : Fin 2 → ℤ,
    mFourierCoeff (traj t) k = Complex.exp (linOpSymbol ν a b k * (t : ℂ)) * mFourierCoeff initVal k
  /-- Membership of $\omega(t)$ in the $\ell^2$ domain of $L$ on $[0, T]$. -/
  in_linOp : ∀ t ∈ Set.Icc 0 T, InSymbolDomain (linOpSymbol ν a b) (traj t)
  /-- Membership of $\omega(t)$ in the $\ell^2$ domain of $P$ on $[0, T]$. -/
  in_powerOp : ∀ t ∈ Set.Icc 0 T, InSymbolDomain (fun k ↦ (powerSymbol ν p k : ℂ)) (traj t)
  /-- Membership of $L(\omega(t))$ in the $\ell^2$ domain of $P$ on $[0, T]$. -/
  in_powerLinOp : ∀ t ∈ Set.Icc 0 T,
    InSymbolDomain (fun k ↦ (powerSymbol ν p k : ℂ)) (linOp ν a b (traj t))
  /-- Smooth ($C^\infty$) time regularity of $\omega$ on $[0, T]$. -/
  contDiffOn_traj : ContDiffOn ℝ (⊤ : ℕ∞) traj (Set.Icc 0 T)
  /-- Time-evolution PDE $\partial_t \omega(t) = L(\omega(t))$ on $[0, T]$. -/
  deriv_eq_linOp : ∀ t ∈ Set.Icc 0 T, derivWithin traj (Set.Icc 0 T) t = linOp ν a b (traj t)
  /-- Boundedness of $t \mapsto \|P \omega(t)\|_2$ on $[0, T]$. -/
  bdd_powerOp : BddAbove ((fun t ↦ ‖powerOp ν p (traj t)‖) '' Set.Icc 0 T)
  /-- Boundedness of $t \mapsto \|P L \omega(t)\|_2$ on $[0, T]$. -/
  bdd_powerLinOp : BddAbove ((fun t ↦ ‖powerOp ν p (linOp ν a b (traj t))‖) '' Set.Icc 0 T)
  /-- Boundedness of $t \mapsto \|\partial_t^3 \omega(t)\|_2$ on $[0, T]$. -/
  bdd_thirdDeriv : BddAbove ((fun t ↦ ‖iteratedDerivWithin 3 traj (Set.Icc 0 T) t‖) '' Set.Icc 0 T)

namespace ExactLinSol

/-- Third time derivative $\omega_{ttt}(t)$ within $[0, T]$. -/
def thirdDeriv {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (t : ℝ) : TorusL2 :=
  iteratedDerivWithin 3 S.traj (Set.Icc 0 T) t
theorem thirdDeriv_def {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (t : ℝ) :
    S.thirdDeriv t = iteratedDerivWithin 3 S.traj (Set.Icc 0 T) t := by rfl

/-- Second time derivative $\omega_{tt}(t)$ within $[0, T]$. -/
def secondDeriv {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (t : ℝ) : TorusL2 :=
  iteratedDerivWithin 2 S.traj (Set.Icc 0 T) t
theorem secondDeriv_def {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (t : ℝ) :
    S.secondDeriv t = iteratedDerivWithin 2 S.traj (Set.Icc 0 T) t := by rfl

theorem norm_powerOp_le_supL2Norm {ν a b p T : ℝ} (S : ExactLinSol ν a b p T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖powerOp ν p (S.traj t)‖ ≤ supL2Norm T (fun s ↦ powerOp ν p (S.traj s)) :=
  norm_le_supL2Norm S.bdd_powerOp ht

theorem norm_powerLinOp_le_supL2Norm {ν a b p T : ℝ} (S : ExactLinSol ν a b p T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖powerOp ν p (linOp ν a b (S.traj t))‖ ≤
      supL2Norm T (fun s ↦ powerOp ν p (linOp ν a b (S.traj s))) :=
  norm_le_supL2Norm S.bdd_powerLinOp ht

theorem norm_thirdDeriv_le_supL2Norm {ν a b p T : ℝ} (S : ExactLinSol ν a b p T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖S.thirdDeriv t‖ ≤ supL2Norm T S.thirdDeriv :=
  norm_le_supL2Norm S.bdd_thirdDeriv ht

theorem hasDerivWithinAt_traj {ν a b p T : ℝ} (S : ExactLinSol ν a b p T)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt S.traj (linOp ν a b (S.traj t)) (Set.Icc 0 T) t :=
  S.deriv_eq_linOp t ht ▸
    ((S.contDiffOn_traj t ht).differentiableWithinAt (by simp)).hasDerivWithinAt

end ExactLinSol

/-- Grid time $t_n$ at leapfrog step $n$: for $\Delta t \ge 0$, $t_n = n \Delta t$ marching forward
from $0$; for $\Delta t < 0$, $t_n = T + n \Delta t = T - n |\Delta t|$ marching backward from $T$.
Thus $t_{n+1} - t_n = \Delta t$ holds identically in both directions. -/
def leapfrogTime (T dt : ℝ) (n : ℕ) : ℝ :=
  if 0 ≤ dt then (n : ℝ) * dt else T + (n : ℝ) * dt

theorem leapfrogTime_of_nonneg (T : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (n : ℕ) :
    leapfrogTime T dt n = (n : ℝ) * dt := by simp [leapfrogTime, hdt]

theorem leapfrogTime_of_neg (T : ℝ) {dt : ℝ} (hdt : dt < 0) (n : ℕ) :
    leapfrogTime T dt n = T - (n : ℝ) * |dt| := by
  have h1 : leapfrogTime T dt n = T + (n : ℝ) * dt := by
    unfold leapfrogTime; split_ifs with h <;> [linarith; rfl]
  rw [h1, abs_of_neg hdt]; ring

@[simp]
theorem leapfrogTime_zero_of_nonneg (T : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    leapfrogTime T dt 0 = 0 := by simp [leapfrogTime, hdt]

@[simp]
theorem leapfrogTime_zero_of_neg (T : ℝ) {dt : ℝ} (hdt : dt < 0) :
    leapfrogTime T dt 0 = T := by simp [leapfrogTime, not_le.mpr hdt]

theorem leapfrogTime_succ (T dt : ℝ) (n : ℕ) :
    leapfrogTime T dt (n + 1) = leapfrogTime T dt n + dt := by
  by_cases hdt : 0 ≤ dt
  · simp [leapfrogTime, hdt, add_mul]
  · simp [leapfrogTime, hdt, add_mul]; ring

/-- Exact two-component leapfrog state vector $V^n = [\theta^n, \omega^n]^T =
[\omega(t_{n-1}), \omega(t_n)]^T$ for $n \ge 1$. -/
def exactLeapfrogVec {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (dt : ℝ) (n : ℕ) : Vec2L2 :=
  WithLp.toLp 2 (S.traj (leapfrogTime T dt (n - 1)), S.traj (leapfrogTime T dt n))

@[simp]
theorem exactLeapfrogVec_fst {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (dt : ℝ) (n : ℕ) :
    (exactLeapfrogVec S dt n).fst = S.traj (leapfrogTime T dt (n - 1)) := by rfl

@[simp]
theorem exactLeapfrogVec_snd {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (dt : ℝ) (n : ℕ) :
    (exactLeapfrogVec S dt n).snd = S.traj (leapfrogTime T dt n) := by rfl

/-- Initial-step Taylor truncation error $\tau^0 = \omega(t_1) - (\omega(t_0) + \Delta t \, L
\omega(t_0))$. -/
def truncErrorZero {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (dt : ℝ) : TorusL2 :=
  S.traj (leapfrogTime T dt 1) -
    (S.traj (leapfrogTime T dt 0) + (dt : ℂ) • linOp ν a b (S.traj (leapfrogTime T dt 0)))

theorem truncErrorZero_def {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (dt : ℝ) :
    truncErrorZero S dt = S.traj (leapfrogTime T dt 1) -
      (S.traj (leapfrogTime T dt 0) + (dt : ℂ) • linOp ν a b (S.traj (leapfrogTime T dt 0))) := by
  rfl

/-- Centered leapfrog truncation error $\tau^n = \omega(t_{n+1}) - (\omega(t_{n-1}) + 2 \Delta t \,
L \omega(t_n))$ for $n \ge 1$. -/
def truncError {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (dt : ℝ) (n : ℕ) : TorusL2 :=
  S.traj (leapfrogTime T dt (n + 1)) -
    (S.traj (leapfrogTime T dt (n - 1)) +
      (2 * (dt : ℂ)) • linOp ν a b (S.traj (leapfrogTime T dt n)))

theorem truncError_def {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (dt : ℝ) (n : ℕ) :
    truncError S dt n = S.traj (leapfrogTime T dt (n + 1)) -
      (S.traj (leapfrogTime T dt (n - 1)) +
        (2 * (dt : ℂ)) • linOp ν a b (S.traj (leapfrogTime T dt n))) := by rfl

/-- Two-component truncation error vector $\Phi_\tau^n = [0, \tau^n]^T$. -/
def truncErrorVec {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (dt : ℝ) (n : ℕ) : Vec2L2 :=
  WithLp.toLp 2 (0, truncError S dt n)

@[simp]
theorem norm_truncErrorVec {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (dt : ℝ) (n : ℕ) :
    ‖truncErrorVec S dt n‖ = ‖truncError S dt n‖ :=
  WithLp.norm_toLp_snd 2 TorusL2 TorusL2 (truncError S dt n)

/-- Stabilized leapfrog iterate $\tilde{V}^{n+1} = (\Lambda G)^n \tilde{V}^1$ starting from initial
two-component vector $\tilde{V}^1$ (indexed so `stabilizedLeapfrogVec ... V1 1 = V1` and
`stabilizedLeapfrogVec ... V1 (n + 1) = (lambdaGOp ...)^[n] V1`). -/
def stabilizedLeapfrogVec (ν γ dt p a b : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (V1 : Vec2L2) (n : ℕ) : Vec2L2 :=
  (lambdaGOp ν γ dt p a b hν hγ hdt hp)^[n - 1] V1

@[simp]
theorem stabilizedLeapfrogVec_one (ν γ dt p a b : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (V1 : Vec2L2) :
    stabilizedLeapfrogVec ν γ dt p a b hν hγ hdt hp V1 1 = V1 := by rfl

theorem stabilizedLeapfrogVec_succ_eq_iterate (ν γ dt p a b : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (V1 : Vec2L2) (n : ℕ) :
    stabilizedLeapfrogVec ν γ dt p a b hν hγ hdt hp V1 (n + 1) =
      (lambdaGOp ν γ dt p a b hν hγ hdt hp)^[n] V1 := by simp [stabilizedLeapfrogVec]

theorem stabilizedLeapfrogVec_step (ν γ dt p a b : ℝ)
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (V1 : Vec2L2) {n : ℕ} (hn : 1 ≤ n) :
    stabilizedLeapfrogVec ν γ dt p a b hν hγ hdt hp V1 (n + 1) =
      lambdaGOp ν γ dt p a b hν hγ hdt hp
        (stabilizedLeapfrogVec ν γ dt p a b hν hγ hdt hp V1 n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [stabilizedLeapfrogVec, Function.iterate_succ_apply']

/-- Initial-step discrepancy identity $\|V^1 - \tilde{V}^1\|_2 = \|\tau^0\|_2$ when
$\tilde{V}^1 = [\omega(t_0), \omega(t_0) + \Delta t \, L \omega(t_0)]^T$. -/
theorem norm_exactLeapfrogVec_one_sub_init {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (dt : ℝ) :
    ‖exactLeapfrogVec S dt 1 -
      WithLp.toLp 2 (S.traj (leapfrogTime T dt 0),
        S.traj (leapfrogTime T dt 0) + (dt : ℂ) • linOp ν a b (S.traj (leapfrogTime T dt 0)))‖ =
      ‖truncErrorZero S dt‖ := by
  have hEq : exactLeapfrogVec S dt 1 -
      WithLp.toLp 2 (S.traj (leapfrogTime T dt 0),
        S.traj (leapfrogTime T dt 0) + (dt : ℂ) • linOp ν a b (S.traj (leapfrogTime T dt 0))) =
      WithLp.toLp 2 (0, truncErrorZero S dt) := by
    apply WithLp.ofLp_injective; ext1 <;> simp [exactLeapfrogVec, truncErrorZero]
  rw [hEq]
  exact WithLp.norm_toLp_snd 2 TorusL2 TorusL2 (truncErrorZero S dt)

/-- Exact one-step leapfrog recurrence $V^{n+1} = G V^n + [0, \tau^n]^T$ for all $n \ge 1$. -/
theorem exactLeapfrogVec_succ {ν a b p T : ℝ} (S : ExactLinSol ν a b p T) (dt : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    exactLeapfrogVec S dt (n + 1) = gVecApply ν dt a b (exactLeapfrogVec S dt n) +
      truncErrorVec S dt n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  apply WithLp.ofLp_injective
  ext1
  · simp [exactLeapfrogVec, gVecApply, truncErrorVec]
  · simp only [WithLp.ofLp_snd, WithLp.add_snd, exactLeapfrogVec_snd, gVecApply_snd,
      exactLeapfrogVec_fst, truncErrorVec, WithLp.toLp_snd, truncError]
    abel

/-! ### 7. Concrete Smooth-Initial-Data `ExactLinSol` Instance -/

private def mFourierLpVol (k : Fin 2 → ℤ) : TorusL2 :=
  smoothToL2 (mFourier k) (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k)

private lemma mFourierCoeff_mFourierLpVol (k j : Fin 2 → ℤ) :
    mFourierCoeff (mFourierLpVol k) j = if j = k then 1 else 0 := by
  dsimp [mFourierLpVol]
  rw [mFourierCoeff_smoothToL2, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  by_cases hjk : j = k <;> simp [hjk]

private lemma norm_mFourierLpVol_le_one (k : Fin 2 → ℤ) : ‖mFourierLpVol k‖ ≤ 1 := by
  have hs := hasSum_sq_mFourierCoeff_torusL2 (mFourierLpVol k)
  have hsingle : (fun j : Fin 2 → ℤ ↦ ‖mFourierCoeff (mFourierLpVol k) j‖ ^ 2) =
      fun j ↦ if j = k then 1 else 0 := by
    ext j; rw [mFourierCoeff_mFourierLpVol]; split_ifs <;> simp
  rw [hsingle] at hs
  nlinarith [hs.unique (hasSum_ite_eq k (1 : ℝ)), norm_nonneg (mFourierLpVol k)]

private lemma hasDerivAt_cexp_mul_t (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)))
      (z * Complex.exp (z * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) (z * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
  rw [mul_one] at h1
  simpa only [mul_comm (Complex.exp _)] using h1.cexp

private lemma mvt_norm_sub_le_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g' : ℝ → E} {C : ℝ} (hg : ∀ r : ℝ, 0 ≤ r → HasDerivAt g (g' r) r)
    (hbound : ∀ r : ℝ, 0 ≤ r → ‖g' r‖ ≤ C) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖g y - g x‖ ≤ C * ‖y - x‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (fun r hr ↦ (hg r hr).hasDerivWithinAt) (fun r hr ↦ hbound r hr) (convex_Ici 0) hx hy

private lemma hasDerivWithinAt_Ici_tsum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : (Fin 2 → ℤ) → ℝ → E}
    {u : (Fin 2 → ℤ) → ℝ} (hu : Summable u)
    (hf : ∀ k t, 0 ≤ t → HasDerivAt (f k) (f' k t) t)
    (hf' : ∀ k t, 0 ≤ t → ‖f' k t‖ ≤ u k)
    (hf0_norm : Summable fun k ↦ ‖f k 0‖)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ ∑' k, f k s) (∑' k, f' k t) (Set.Ici 0) t := by
  have hsum_f : ∀ s : ℝ, 0 ≤ s → Summable fun k ↦ f k s := fun s hs ↦ by
    refine Summable.of_norm_bounded (hf0_norm.add (hu.mul_right s)) fun k ↦ ?_
    have hmvt := mvt_norm_sub_le_Ici (hf k) (hf' k) le_rfl hs
    rw [sub_zero, Real.norm_of_nonneg hs] at hmvt
    linarith [norm_sub_norm_le (f k s) (f k 0)]
  have hsum_f' : ∀ s : ℝ, 0 ≤ s → Summable fun k ↦ f' k s :=
    fun s hs ↦ Summable.of_norm_bounded hu fun k ↦ hf' k s hs
  rw [hasDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 2 → ℤ), ∑' k : {k // k ∉ S}, u k < ε / 3 :=
    ((tendsto_order.mp (tendsto_tsum_compl_atTop_zero u)).2 (ε / 3) hε3).exists
  have hfin_deriv : HasDerivAt (fun s ↦ ∑ k ∈ S, f k s) (∑ k ∈ S, f' k t) t :=
    HasDerivAt.fun_sum fun k (_ : k ∈ S) ↦ hf k t ht
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds] at hfin_deriv
  obtain ⟨δ, hδ, hfin_δ⟩ := Metric.eventually_nhds_iff.mp (hfin_deriv (ε / 3) hε3)
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  rw [dist_zero_right]
  by_cases h_eq : s = t
  · subst h_eq; simp [hε]
  · have hnorm_pos : 0 < ‖s - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h_eq)
    let rem : ℝ → E := fun r ↦ ∑' k : {k // k ∉ S}, f k r
    let rem' : ℝ → E := fun r ↦ ∑' k : {k // k ∉ S}, f' k r
    have hrem_diff : ‖rem s - rem t‖ ≤ (∑' k : {k // k ∉ S}, u k) * ‖s - t‖ := by
      have h_sub_sum : rem s - rem t = ∑' k : {k // k ∉ S}, (f k s - f k t) :=
        (((hsum_f s hs).subtype _).tsum_sub ((hsum_f t ht).subtype _)).symm
      rw [h_sub_sum]
      exact tsum_of_norm_bounded ((hu.subtype _).hasSum.mul_right ‖s - t‖) fun k ↦
        mvt_norm_sub_le_Ici (hf k) (hf' k) ht hs
    have hrem'_norm : ‖rem' t‖ ≤ ∑' k : {k // k ∉ S}, u k :=
      tsum_of_norm_bounded (hu.subtype _).hasSum fun k ↦ hf' k t ht
    have h_alg : (∑' k, f k s) - (∑' k, f k t) - (s - t) • (∑' k, f' k t) =
        ((∑ k ∈ S, f k s) - (∑ k ∈ S, f k t) - (s - t) • (∑ k ∈ S, f' k t)) +
          (rem s - rem t) - (s - t) • rem' t := by
      rw [((hsum_f s hs).sum_add_tsum_subtype_compl S).symm,
        ((hsum_f t ht).sum_add_tsum_subtype_compl S).symm,
        ((hsum_f' t ht).sum_add_tsum_subtype_compl S).symm, smul_add]
      abel
    have hfin_lt : ‖s - t‖⁻¹ *
        ‖(∑ k ∈ S, f k s) - (∑ k ∈ S, f k t) - (s - t) • (∑ k ∈ S, f' k t)‖ < ε / 3 := by
      have hd := hfin_δ hst; rw [dist_zero_right] at hd; exact (Real.le_norm_self _).trans_lt hd
    have h1_le : ‖s - t‖⁻¹ * ‖rem s - rem t‖ ≤ ∑' k : {k // k ∉ S}, u k := by
      rw [inv_mul_le_iff₀ hnorm_pos, mul_comm]; exact hrem_diff
    have h2_le : ‖s - t‖⁻¹ * ‖(s - t) • rem' t‖ ≤ ∑' k : {k // k ∉ S}, u k := by
      rw [norm_smul, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]; exact hrem'_norm
    rw [Real.norm_of_nonneg (by positivity), h_alg]
    have htri : ‖((∑ k ∈ S, f k s) - (∑ k ∈ S, f k t) - (s - t) • (∑ k ∈ S, f' k t)) +
          (rem s - rem t) - (s - t) • rem' t‖ ≤
        ‖(∑ k ∈ S, f k s) - (∑ k ∈ S, f k t) - (s - t) • (∑ k ∈ S, f' k t)‖ +
          ‖rem s - rem t‖ + ‖(s - t) • rem' t‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr (norm_nonneg (s - t)))
    rw [mul_add, mul_add] at hmul; linarith

private lemma norm_cexp_linOpSymbol_le_one {ν : ℝ} (a b : ℝ) (hν : 0 ≤ ν)
    (k : Fin 2 → ℤ) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (linOpSymbol ν a b k * (t : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re, ofReal_re, ofReal_im,
    re_linOpSymbol, mul_zero, sub_zero]
  nlinarith [eigenval_nonneg hν k]

private lemma summable_mode_pow (ν a b : ℝ) (hν : 0 ≤ ν)
    {f : UnitAddTorus (Fin 2) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2))
    (q : ℕ) : ∃ u : (Fin 2 → ℤ) → ℝ, Summable u ∧ ∀ (k : Fin 2 → ℤ) (s : ℝ), 0 ≤ s →
      ‖(linOpSymbol ν a b k ^ q * Complex.exp (linOpSymbol ν a b k * (s : ℂ)) *
        mFourierCoeff f k) • mFourierLpVol k‖ ≤ u k := by
  obtain ⟨C, N, _, hm_sym⟩ := poly_bound_linOpSymbol ν a b
  let u : (Fin 2 → ℤ) → ℝ := fun k ↦ C ^ q * (‖mFourierCoeff f k‖ * (1 + 1 * ‖k‖) ^ (N * q))
  refine ⟨u, (TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hf zero_le_one
    (N * q)).mul_left (C ^ q), fun k s hs ↦ ?_⟩
  rw [norm_smul, norm_mul, norm_mul, norm_pow]
  calc ‖linOpSymbol ν a b k‖ ^ q * ‖Complex.exp (linOpSymbol ν a b k * (s : ℂ))‖ *
        ‖mFourierCoeff f k‖ * ‖mFourierLpVol k‖
      ≤ (C * (1 + ‖k‖) ^ N) ^ q * 1 * ‖mFourierCoeff f k‖ * 1 := by
        gcongr
        exacts [hm_sym k, norm_cexp_linOpSymbol_le_one a b hν k hs, norm_mFourierLpVol_le_one k]
    _ = u k := by dsimp [u]; rw [mul_pow, ← pow_mul]; ring

private lemma mFourierCoeff_tsum_mFourierLpVol (c : (Fin 2 → ℤ) → ℂ)
    (hsum : Summable fun j : Fin 2 → ℤ ↦ c j • mFourierLpVol j) (k : Fin 2 → ℤ) :
    mFourierCoeff (∑' j : Fin 2 → ℤ, c j • mFourierLpVol j : TorusL2) k = c k := by
  let hclm : TorusL2 →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : Fin 2 → ℤ ↦ ℂ) 2 k).comp
      torusFourierRepr.toLinearIsometry.toContinuousLinearMap
  have hmap := hclm.map_tsum hsum
  have h_eval : ∀ g : TorusL2, hclm g = mFourierCoeff g k := fun g ↦ torusFourierRepr_apply g k
  rw [h_eval] at hmap
  simp_rw [h_eval, mFourierCoeff_smul_torusL2, mFourierCoeff_mFourierLpVol] at hmap
  rw [hmap, tsum_eq_single k]
  · simp
  · intro j hjk; rw [ite_eq_right_iff.mpr fun hkj ↦ False.elim (hjk hkj.symm), mul_zero]

private lemma hasDerivAt_single_mode (ν a b : ℝ) (f : UnitAddTorus (Fin 2) → ℂ)
    (m : ℕ) (k : Fin 2 → ℤ) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ (linOpSymbol ν a b k ^ m * Complex.exp (linOpSymbol ν a b k * (r : ℂ)) *
        mFourierCoeff f k) • mFourierLpVol k)
      ((linOpSymbol ν a b k ^ (m + 1) * Complex.exp (linOpSymbol ν a b k * (s : ℂ)) *
        mFourierCoeff f k) • mFourierLpVol k) s := by
  have hd := ((hasDerivAt_cexp_mul_t (linOpSymbol ν a b k) s).const_mul
    (linOpSymbol ν a b k ^ m)).mul_const (mFourierCoeff f k)
  rw [show linOpSymbol ν a b k ^ m *
      (linOpSymbol ν a b k * Complex.exp (linOpSymbol ν a b k * (s : ℂ))) *
      mFourierCoeff f k = linOpSymbol ν a b k ^ (m + 1) *
        Complex.exp (linOpSymbol ν a b k * (s : ℂ)) * mFourierCoeff f k by
    rw [pow_succ']; ring] at hd
  exact hd.smul_const (mFourierLpVol k)

private lemma hasDerivWithinAt_mode_series (ν a b : ℝ) (hν : 0 ≤ ν)
    {f : UnitAddTorus (Fin 2) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2))
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ ∑' k : Fin 2 → ℤ,
        (linOpSymbol ν a b k ^ m * Complex.exp (linOpSymbol ν a b k * (s : ℂ)) *
          mFourierCoeff f k) • mFourierLpVol k)
      (∑' k : Fin 2 → ℤ,
        (linOpSymbol ν a b k ^ (m + 1) * Complex.exp (linOpSymbol ν a b k * (t : ℂ)) *
          mFourierCoeff f k) • mFourierLpVol k)
      (Set.Ici 0) t := by
  obtain ⟨u, hu, hub⟩ := summable_mode_pow ν a b hν hf (m + 1)
  obtain ⟨u0, hu0, hub0⟩ := summable_mode_pow ν a b hν hf m
  have hf0_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hub0 k 0 le_rfl) hu0
  exact hasDerivWithinAt_Ici_tsum (E := TorusL2) hu
    (fun k s _ ↦ hasDerivAt_single_mode ν a b f m k s) hub hf0_norm ht

private lemma iteratedDerivWithin_Ici_mode (ν a b : ℝ) (hν : 0 ≤ ν)
    {f : UnitAddTorus (Fin 2) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    ∀ (m : ℕ) (t : ℝ), 0 ≤ t →
      iteratedDerivWithin m (fun s : ℝ ↦ ∑' k : Fin 2 → ℤ,
        (Complex.exp (linOpSymbol ν a b k * (s : ℂ)) * mFourierCoeff f k) • mFourierLpVol k)
        (Set.Ici 0) t =
      ∑' k : Fin 2 → ℤ,
        (linOpSymbol ν a b k ^ m * Complex.exp (linOpSymbol ν a b k * (t : ℂ)) *
          mFourierCoeff f k) • mFourierLpVol k
  | 0, _, _ => by simp [iteratedDerivWithin_zero]
  | m + 1, t, ht => by
      rw [iteratedDerivWithin_succ]
      exact ((hasDerivWithinAt_mode_series ν a b hν hf m ht).congr
        (fun s hs ↦ iteratedDerivWithin_Ici_mode ν a b hν hf m s hs)
        (iteratedDerivWithin_Ici_mode ν a b hν hf m t ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Smooth initial data $f \in C^\infty(\mathbb{T}^2; \mathbb{C})$ generate a concrete, globally
well-defined `ExactLinSol` on $[0, T]$ for every $\nu \ge 0$, $T > 0$, and real parameters
$a, b, p$. -/
def smoothExactLinSol {ν : ℝ} (a b p : ℝ) {T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (f : UnitAddTorus (Fin 2) → ℂ)
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    ExactLinSol ν a b p T := by
  let traj : ℝ → TorusL2 := fun t ↦ ∑' k : Fin 2 → ℤ,
    (Complex.exp (linOpSymbol ν a b k * (t : ℂ)) * mFourierCoeff f k) • mFourierLpVol k
  let initVal : TorusL2 := smoothToL2 f hf
  have h_modal : ∀ {t : ℝ}, 0 ≤ t → ∀ k : Fin 2 → ℤ,
      mFourierCoeff (traj t) k =
        Complex.exp (linOpSymbol ν a b k * (t : ℂ)) * mFourierCoeff initVal k := by
    intro t ht k
    obtain ⟨u0, hu0, hub0⟩ := summable_mode_pow ν a b hν hf 0
    have hsum := Summable.of_norm_bounded hu0 fun j ↦ by simpa using hub0 j t ht
    rw [mFourierCoeff_tsum_mFourierLpVol _ hsum k, mFourierCoeff_smoothToL2 hf k]
  have h_init : traj 0 = initVal :=
    UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ by simp [h_modal le_rfl k]
  have h_mul_exp_le : ∀ (A B : ℝ) (k : Fin 2 → ℤ) {t : ℝ}, 0 ≤ t → 0 ≤ A → 0 ≤ B →
      A * (‖Complex.exp (linOpSymbol ν a b k * (t : ℂ))‖ ^ 2 * B) ≤ A * B := by
    intro A B k t ht hA hB
    have h1 : ‖Complex.exp (linOpSymbol ν a b k * (t : ℂ))‖ ^ 2 ≤ 1 := by
      have := norm_cexp_linOpSymbol_le_one a b hν k ht
      nlinarith [norm_nonneg (Complex.exp (linOpSymbol ν a b k * (t : ℂ)))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hB h1) hA
  have h_dom_of_init : ∀ {m : (Fin 2 → ℤ) → ℂ}, InSymbolDomain m initVal →
      ∀ {t : ℝ}, 0 ≤ t → InSymbolDomain m (traj t) := by
    intro m hm t ht
    rw [inSymbolDomain_iff_summable] at hm ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hm
    rw [h_modal ht k]; simp only [norm_mul, mul_pow]
    exact h_mul_exp_le _ _ k ht (sq_nonneg _) (sq_nonneg _)
  have h_inL : ∀ {t : ℝ}, 0 ≤ t → InSymbolDomain (linOpSymbol ν a b) (traj t) :=
    fun ht ↦ h_dom_of_init (smoothToL2_in_linOp_domain ν a b hf) ht
  have h_inP : ∀ {t : ℝ}, 0 ≤ t → InSymbolDomain (fun k ↦ (powerSymbol ν p k : ℂ)) (traj t) :=
    fun ht ↦ h_dom_of_init (smoothToL2_in_powerOp_domain ν p hf) ht
  have h_inPL : ∀ {t : ℝ}, 0 ≤ t →
      InSymbolDomain (fun k ↦ (powerSymbol ν p k : ℂ)) (linOp ν a b (traj t)) := by
    intro t ht
    have hm0 := linOp_smoothToL2_in_powerOp_domain ν p a b hf
    rw [inSymbolDomain_iff_summable] at hm0 ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hm0
    rw [mFourierCoeff_linOp (h_inL ht) k, h_modal ht k,
      mFourierCoeff_linOp (smoothToL2_in_linOp_domain ν a b hf) k]
    simp only [norm_mul, mul_pow, ← mul_assoc]
    linarith [h_mul_exp_le (‖(powerSymbol ν p k : ℂ)‖ ^ 2 * ‖linOpSymbol ν a b k‖ ^ 2)
      (‖mFourierCoeff initVal k‖ ^ 2) k ht (by positivity) (sq_nonneg _)]
  have h_cd_Ici : ContDiffOn ℝ (⊤ : ℕ∞) traj (Set.Ici 0) := by
    rw [contDiffOn_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Ici 0)]
    have h_diff : ∀ m : ℕ,
        DifferentiableOn ℝ (iteratedDerivWithin m traj (Set.Ici 0)) (Set.Ici 0) := fun m t ht ↦
      ((hasDerivWithinAt_mode_series ν a b hν hf m ht).congr
        (fun s hs ↦ iteratedDerivWithin_Ici_mode ν a b hν hf m s hs)
        (iteratedDerivWithin_Ici_mode ν a b hν hf m t ht)).differentiableWithinAt
    exact ⟨fun m _ ↦ (h_diff m).continuousOn, fun m _ ↦ h_diff m⟩
  have h_cd_on : ContDiffOn ℝ (⊤ : ℕ∞) traj (Set.Icc 0 T) := h_cd_Ici.mono fun _ ht ↦ ht.1
  have h_deriv_eq : ∀ t ∈ Set.Icc 0 T, derivWithin traj (Set.Icc 0 T) t = linOp ν a b (traj t) := by
    intro t ht
    have h1 := iteratedFDerivWithin_subset (𝕜 := ℝ) (n := 1) (s := Set.Icc 0 T) (t := Set.Ici 0)
      (fun _ hs ↦ hs.1) (uniqueDiffOn_Icc hT) (uniqueDiffOn_Ici 0) (h_cd_Ici.of_le (by simp)) ht
    have h_sub : derivWithin traj (Set.Icc 0 T) t = iteratedDerivWithin 1 traj (Set.Ici 0) t := by
      rw [← iteratedDerivWithin_one]; simp only [iteratedDerivWithin, h1]
    rw [h_sub, iteratedDerivWithin_Ici_mode ν a b hν hf 1 t ht.1]
    obtain ⟨u1, hu1, hub1⟩ := summable_mode_pow ν a b hν hf 1
    have hsum1 := Summable.of_norm_bounded hu1 fun j ↦ hub1 j t ht.1
    refine UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ ?_
    rw [mFourierCoeff_tsum_mFourierLpVol _ hsum1 k, mFourierCoeff_linOp (h_inL ht.1) k,
      h_modal ht.1 k, mFourierCoeff_smoothToL2 hf k, pow_one, mul_assoc]
  have h_bdd_P : BddAbove ((fun t ↦ ‖powerOp ν p (traj t)‖) '' Set.Icc 0 T) := by
    refine ⟨‖powerOp ν p initVal‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hsq : ‖powerOp ν p (traj t)‖ ^ 2 ≤ ‖powerOp ν p initVal‖ ^ 2 := by
      refine hasSum_le (fun k ↦ ?_) (hasSum_sq_fourierMul (h_inP ht.1))
        (hasSum_sq_fourierMul (smoothToL2_in_powerOp_domain ν p hf))
      rw [h_modal ht.1 k]; simp only [norm_mul, mul_pow]
      exact h_mul_exp_le _ _ k ht.1 (sq_nonneg _) (sq_nonneg _)
    nlinarith [norm_nonneg (powerOp ν p (traj t)), norm_nonneg (powerOp ν p initVal)]
  have h_bdd_PL : BddAbove ((fun t ↦ ‖powerOp ν p (linOp ν a b (traj t))‖) '' Set.Icc 0 T) := by
    refine ⟨‖powerOp ν p (linOp ν a b initVal)‖, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hsq : ‖powerOp ν p (linOp ν a b (traj t))‖ ^ 2 ≤
        ‖powerOp ν p (linOp ν a b initVal)‖ ^ 2 := by
      refine hasSum_le (fun k ↦ ?_) (hasSum_sq_fourierMul (h_inPL ht.1))
        (hasSum_sq_fourierMul (linOp_smoothToL2_in_powerOp_domain ν p a b hf))
      rw [mFourierCoeff_linOp (h_inL ht.1) k, h_modal ht.1 k,
        mFourierCoeff_linOp (smoothToL2_in_linOp_domain ν a b hf) k]
      simp only [norm_mul, mul_pow, ← mul_assoc]
      linarith [h_mul_exp_le (‖(powerSymbol ν p k : ℂ)‖ ^ 2 * ‖linOpSymbol ν a b k‖ ^ 2)
        (‖mFourierCoeff initVal k‖ ^ 2) k ht.1 (by positivity) (sq_nonneg _)]
    nlinarith [norm_nonneg (powerOp ν p (linOp ν a b (traj t))),
      norm_nonneg (powerOp ν p (linOp ν a b initVal))]
  exact ⟨traj, initVal, h_init, fun t ht k ↦ h_modal ht.1 k, fun t ht ↦ h_inL ht.1,
    fun t ht ↦ h_inP ht.1, fun t ht ↦ h_inPL ht.1, h_cd_on, h_deriv_eq, h_bdd_P, h_bdd_PL,
    (isCompact_Icc.image_of_continuousOn
      ((h_cd_on.continuousOn_iteratedDerivWithin (by simp) (uniqueDiffOn_Icc hT)).norm)).bddAbove⟩

@[simp]
theorem smoothExactLinSol_initVal {ν : ℝ} (a b p : ℝ) {T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    (f : UnitAddTorus (Fin 2) → ℂ) (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    (smoothExactLinSol a b p hν hT f hf).initVal = smoothToL2 f hf := by rfl

end Papers.arxiv_2411_14617
