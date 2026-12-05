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

public import Papers.arxiv_2411_14617.FourierOperators

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stabilized Nonlinear 2D Navier–Stokes Leapfrog Scheme and RAW Filter

Formalizes the semi-discrete nonlinear streamfunction–vorticity stabilized leapfrog scheme of
Section 4 and the Robert–Asselin–Williams (RAW)
filtered nonlinear leapfrog scheme of Section 6 (`\label{eq:1.000041222}`, Remark 3) in
`arXiv:2411.14617`, using standard Lean axioms.

## Main declarations

* `invNegLaplacianSymbol`, `torusPoissonInv`: $L^2(\mathbb{T}^2)$ Poisson inverse
  $H = (-\Delta)^{-1}$.
* `SmoothTorus`, `smoothTorusPoissonInv`, `smoothSmoothOp`: smooth periodic carrier
  $C^\infty(\mathbb{T}^2; \mathbb{C})$, smooth Poisson inverse $H$ (solving
  $-\Delta(H\omega) = \omega$ for mean-zero $\omega$), and smoother $S$, commuting with
  `smoothToL2`.
* `nonlinearVorticityOp`, `nsVorticityOp`: concrete nonlinear vorticity operator
  $L^\dagger(\omega) = \nu \Delta \omega - (H\omega)_y \omega_x + (H\omega)_x \omega_y$ on
  `SmoothTorus`, with single-mode advection vanishing.
* `nsLeapfrogStep`, `nsLeapfrogSeq`, `nsLeapfrogStep_single_mode_eq_lambdaGOp`: concrete
  stabilized nonlinear leapfrog scheme wired to `nsVorticityOp` and `smoothSmoothOp`.
* `rawSecondDiff`, `rawFilterStep`, `rawSmoothFilterStep`, `rawNSLeapfrogStep`, `rawNSLeapfrogSeq`:
  RAW filter and filtered nonlinear leapfrog scheme, displacement identities, $\eta = 0$ reduction,
  Taylor-proved $O(|\Delta t|^2)$ accuracy (`norm_rawSecondDiff_le_of_contDiffOn`,
  `rawFilterStep_second_order_accuracy_of_contDiffOn`,
  `rawFilterStep_second_order_accuracy_exactLinSol`), and Remark 3 witness
  (`remark3_and_raw_parameter_window_witness`).
-/

public section

noncomputable section

open MeasureTheory Complex Filter UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace ContDiff Interval

namespace Papers.arxiv_2411_14617

/-! ### 1. Private Torus $L^2$ and Smooth Fourier Helpers -/

section PrivateHelpers

private def lpCastVolNL {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)
private theorem mFourierCoeff_lpCastVolNL {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (n : d → ℤ) :
    mFourierCoeff (lpCastVolNL h f) n = mFourierCoeff f n := by subst h; rfl
private def torusFourierReprNL : TorusL2 ≃ₗᵢ[ℂ] lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
  (lpCastVolNL (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 2))).trans
    mFourierBasis.repr
private theorem torusFourierReprNL_apply (f : TorusL2) (k : Fin 2 → ℤ) :
    torusFourierReprNL f k = mFourierCoeff f k :=
  (mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastVolNL _ f k)
private theorem mFourierCoeff_add_nl (f g : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (f + g) k = mFourierCoeff f k + mFourierCoeff g k := by
  rw [← torusFourierReprNL_apply, map_add, lp.coeFn_add, Pi.add_apply, torusFourierReprNL_apply,
    torusFourierReprNL_apply]
private theorem mFourierCoeff_sub_nl (f g : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (f - g) k = mFourierCoeff f k - mFourierCoeff g k := by
  rw [← torusFourierReprNL_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, torusFourierReprNL_apply,
    torusFourierReprNL_apply]
private theorem mFourierCoeff_smul_nl (c : ℂ) (f : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (c • f) k = c * mFourierCoeff f k := by
  rw [← torusFourierReprNL_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    torusFourierReprNL_apply]
private lemma summable_bounded_mul_mFourierCoeff_mul_pow
    {m : (Fin 2 → ℤ) → ℂ} (hm : ∃ C, ∀ k, ‖m k‖ ≤ C)
    {f : UnitAddTorus (Fin 2) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2))
    (j : ℕ) : Summable fun k : Fin 2 → ℤ ↦ ‖m k * mFourierCoeff f k‖ * ‖k‖ ^ j := by
  obtain ⟨C, hC⟩ := hm
  have hC0 : 0 ≤ C := (norm_nonneg (m 0)).trans (hC 0)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hf zero_le_one j).mul_left C)
  rw [norm_mul, one_mul]
  have hk : ‖k‖ ^ j ≤ (1 + ‖k‖) ^ j :=
    pow_le_pow_left₀ (norm_nonneg k) (by linarith [norm_nonneg k]) j
  calc ‖m k‖ * ‖mFourierCoeff f k‖ * ‖k‖ ^ j
      ≤ C * ‖mFourierCoeff f k‖ * (1 + ‖k‖) ^ j := by gcongr; exact hC k
    _ = C * (‖mFourierCoeff f k‖ * (1 + ‖k‖) ^ j) := by ring
private lemma bounded_mul_tsum_mem_smoothFunctions
    {m : (Fin 2 → ℤ) → ℂ} (hm : ∃ C, ∀ k, ‖m k‖ ≤ C)
    {f : UnitAddTorus (Fin 2) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    (fun x ↦ ∑' k : Fin 2 → ℤ, m k * mFourierCoeff f k * mFourier k x) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin 2) := by
  simpa only [smul_eq_mul] using TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions
    (c := fun k ↦ m k * mFourierCoeff f k) (summable_bounded_mul_mFourierCoeff_mul_pow hm hf)
private lemma mFourierCoeff_bounded_mul_tsum
    {m : (Fin 2 → ℤ) → ℂ} (hm : ∃ C, ∀ k, ‖m k‖ ≤ C)
    {f : UnitAddTorus (Fin 2) → ℂ} (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2))
    (k : Fin 2 → ℤ) :
    mFourierCoeff (fun x ↦ ∑' n : Fin 2 → ℤ, m n * mFourierCoeff f n * mFourier n x) k =
      m k * mFourierCoeff f k := by
  have hsum0 : Summable fun n : Fin 2 → ℤ ↦ ‖m n * mFourierCoeff f n‖ := by
    simpa only [pow_zero, mul_one] using summable_bounded_mul_mFourierCoeff_mul_pow hm hf 0
  simpa only [smul_eq_mul] using TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hsum0 k
private lemma mFourierCoeff_zero_fun (k : Fin 2 → ℤ) :
    mFourierCoeff (0 : UnitAddTorus (Fin 2) → ℂ) k = 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]; simp
private lemma mFourierCoeff_laplacian {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) (k : Fin 2 → ℤ) :
    mFourierCoeff (lineDeriv (lineDeriv f ![1, 0]) ![1, 0] +
        lineDeriv (lineDeriv f ![0, 1]) ![0, 1]) k =
      -((4 * Real.pi ^ 2 * freqNormSq k : ℝ) : ℂ) * mFourierCoeff f k := by
  have hfx := lineDeriv_mem_smoothFunctions hf ![1, 0]
  have hfy := lineDeriv_mem_smoothFunctions hf ![0, 1]
  rw [mFourierCoeff_add (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
        (lineDeriv_mem_smoothFunctions hfx ![1, 0]))
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions
        (lineDeriv_mem_smoothFunctions hfy ![0, 1])) k,
    mFourierCoeff_lineDeriv hfx ![1, 0] k, mFourierCoeff_lineDeriv hf ![1, 0] k,
    mFourierCoeff_lineDeriv hfy ![0, 1] k, mFourierCoeff_lineDeriv hf ![0, 1] k]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_one, ofReal_zero,
    mul_one, mul_zero, add_zero, zero_add]
  rw [freqNormSq_def]; push_cast
  linear_combination (4 * (Real.pi : ℂ) ^ 2 * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) *
    mFourierCoeff f k) * Complex.I_sq

end PrivateHelpers

/-! ### 2. Periodic Poisson Inverse, Smooth Carrier, and Nonlinear Vorticity Operator -/

section NonlinearOperators

/-- Fourier multiplier symbol $(4\pi^2(j^2 + k^2))^{-1}$ for $(j, k) \ne (0, 0)$ (and $0$ at
$(0, 0)$) inverting $-\Delta$ on zero-mean periodic functions on $\mathbb{T}^2$. -/
def invNegLaplacianSymbol (k : Fin 2 → ℤ) : ℝ :=
  if k = 0 then 0 else (4 * Real.pi ^ 2 * freqNormSq k)⁻¹
theorem invNegLaplacianSymbol_def (k : Fin 2 → ℤ) :
    invNegLaplacianSymbol k = if k = 0 then 0 else (4 * Real.pi ^ 2 * freqNormSq k)⁻¹ := by rfl
@[simp] theorem invNegLaplacianSymbol_zero : invNegLaplacianSymbol 0 = 0 := by
  simp [invNegLaplacianSymbol]
theorem invNegLaplacianSymbol_of_ne_zero {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    invNegLaplacianSymbol k = (4 * Real.pi ^ 2 * freqNormSq k)⁻¹ := by
  simp [invNegLaplacianSymbol, hk]
theorem invNegLaplacianSymbol_nonneg (k : Fin 2 → ℤ) : 0 ≤ invNegLaplacianSymbol k := by
  rw [invNegLaplacianSymbol_def]; split_ifs
  · exact le_rfl
  · have := Real.pi_pos; have := freqNormSq_nonneg k; positivity
theorem invNegLaplacianSymbol_le (k : Fin 2 → ℤ) :
    invNegLaplacianSymbol k ≤ (4 * Real.pi ^ 2)⁻¹ := by
  rw [invNegLaplacianSymbol_def]; split_ifs with hk
  · have := Real.pi_pos; positivity
  · have h1 := one_le_freqNormSq_of_ne_zero hk
    have hpi : 0 < 4 * Real.pi ^ 2 := by have := Real.pi_pos; positivity
    exact inv_anti₀ hpi (by nlinarith)
theorem exists_norm_invNegLaplacianSymbol_le :
    ∃ C, ∀ k : Fin 2 → ℤ, ‖(invNegLaplacianSymbol k : ℂ)‖ ≤ C := by
  refine ⟨(4 * Real.pi ^ 2)⁻¹, fun k ↦ ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (invNegLaplacianSymbol_nonneg k)]
  exact invNegLaplacianSymbol_le k

/-- Bounded periodic Poisson inverse $H = (-\Delta)^{-1} : L^2(\mathbb{T}^2) \to
L^2(\mathbb{T}^2)$ solving $-\Delta (H \omega) = \omega$ on mean-zero periodic vorticity fields. -/
def torusPoissonInv : TorusL2 →L[ℂ] TorusL2 :=
  UnitAddTorus.scalarMultiplierCLM (fun k ↦ (invNegLaplacianSymbol k : ℂ))
    exists_norm_invNegLaplacianSymbol_le
theorem torusPoissonInv_def :
    torusPoissonInv = UnitAddTorus.scalarMultiplierCLM (fun k ↦ (invNegLaplacianSymbol k : ℂ))
      exists_norm_invNegLaplacianSymbol_le := by rfl
@[simp] theorem mFourierCoeff_torusPoissonInv (vort : TorusL2) (k : Fin 2 → ℤ) :
    mFourierCoeff (torusPoissonInv vort) k =
      (invNegLaplacianSymbol k : ℂ) * mFourierCoeff vort k :=
  UnitAddTorus.mFourierCoeff_scalarMultiplierCLM _ _ vort k

/-- Spectral Poisson identity: for every nonzero Fourier mode $k \ne 0$,
$4\pi^2 (k_0^2 + k_1^2) \widehat{H \omega}_k = \widehat{\omega}_k$. -/
theorem laplacian_symbol_mul_mFourierCoeff_torusPoissonInv (vort : TorusL2) {k : Fin 2 → ℤ}
    (hk : k ≠ 0) :
    ((4 * Real.pi ^ 2 * freqNormSq k : ℝ) : ℂ) * mFourierCoeff (torusPoissonInv vort) k =
      mFourierCoeff vort k := by
  rw [mFourierCoeff_torusPoissonInv, invNegLaplacianSymbol_of_ne_zero hk, ← mul_assoc,
    ← Complex.ofReal_mul]
  have hne : 4 * Real.pi ^ 2 * freqNormSq k ≠ 0 := by
    have h1 := one_le_freqNormSq_of_ne_zero hk; have := Real.pi_pos; positivity
  rw [mul_inv_cancel₀ hne, Complex.ofReal_one, one_mul]

/-- Smooth ($C^\infty$) complex-valued periodic functions on $\mathbb{T}^2$, carrying the complex
vector space structure of `TauCeti.UnitAddTorus.smoothFunctions (Fin 2)`. -/
abbrev SmoothTorus := ↥(TauCeti.UnitAddTorus.smoothFunctions (Fin 2))

private lemma smoothToL2_add_st (u v : SmoothTorus) :
    smoothToL2 (u + v).1 (u + v).2 = smoothToL2 u.1 u.2 + smoothToL2 v.1 v.2 :=
  UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ by
    rw [mFourierCoeff_smoothToL2, mFourierCoeff_add_nl, mFourierCoeff_smoothToL2,
      mFourierCoeff_smoothToL2]
    exact mFourierCoeff_add (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions u.2)
      (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions v.2) k
private lemma smoothToL2_sub_st (u v : SmoothTorus) :
    smoothToL2 (u - v).1 (u - v).2 = smoothToL2 u.1 u.2 - smoothToL2 v.1 v.2 :=
  UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ by
    rw [mFourierCoeff_smoothToL2, mFourierCoeff_sub_nl, mFourierCoeff_smoothToL2,
      mFourierCoeff_smoothToL2, show (u - v).1 =
        u.1 + (-1 : ℂ) • v.1 by ext z; simp [sub_eq_add_neg],
      mFourierCoeff_add (TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions u.2)
        ((TauCeti.UnitAddTorus.integrable_of_mem_smoothFunctions v.2).smul (-1 : ℂ)) k,
      mFourierCoeff_smul]
    simp [sub_eq_add_neg]
private lemma smoothToL2_smul_st (c : ℂ) (u : SmoothTorus) :
    smoothToL2 (c • u).1 (c • u).2 = c • smoothToL2 u.1 u.2 :=
  UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ by
    rw [mFourierCoeff_smoothToL2, mFourierCoeff_smul_nl, mFourierCoeff_smoothToL2]
    exact mFourierCoeff_smul c u.1 k

/-- Smooth periodic Poisson inverse $H = (-\Delta)^{-1} : C^\infty(\mathbb{T}^2) \to
C^\infty(\mathbb{T}^2)$ defined by its rapidly decaying Fourier series. -/
def smoothTorusPoissonInv (vort : SmoothTorus) : SmoothTorus :=
  ⟨fun x ↦ ∑' k : Fin 2 → ℤ,
      (invNegLaplacianSymbol k : ℂ) * mFourierCoeff vort.1 k * mFourier k x,
    bounded_mul_tsum_mem_smoothFunctions exists_norm_invNegLaplacianSymbol_le vort.2⟩
theorem smoothTorusPoissonInv_val_def (vort : SmoothTorus) :
    (smoothTorusPoissonInv vort).1 = fun x ↦ ∑' k : Fin 2 → ℤ,
      (invNegLaplacianSymbol k : ℂ) * mFourierCoeff vort.1 k * mFourier k x := by rfl
@[simp] theorem mFourierCoeff_smoothTorusPoissonInv (vort : SmoothTorus) (k : Fin 2 → ℤ) :
    mFourierCoeff (smoothTorusPoissonInv vort).1 k =
      (invNegLaplacianSymbol k : ℂ) * mFourierCoeff vort.1 k :=
  mFourierCoeff_bounded_mul_tsum exists_norm_invNegLaplacianSymbol_le vort.2 k

/-- Compatibility of `smoothTorusPoissonInv` with `torusPoissonInv` under `smoothToL2`. -/
theorem smoothToL2_smoothTorusPoissonInv (vort : SmoothTorus) :
    smoothToL2 (smoothTorusPoissonInv vort).1 (smoothTorusPoissonInv vort).2 =
      torusPoissonInv (smoothToL2 vort.1 vort.2) :=
  UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ by
    rw [mFourierCoeff_smoothToL2, mFourierCoeff_smoothTorusPoissonInv,
      mFourierCoeff_torusPoissonInv, mFourierCoeff_smoothToL2]

/-- Pointwise periodic Poisson PDE identity: for mean-zero smooth $\omega$, $\psi = H\omega$
solves $-\Delta \psi = \omega$ everywhere on $\mathbb{T}^2$. -/
theorem neg_laplacian_smoothTorusPoissonInv {vort : SmoothTorus}
    (hmean : mFourierCoeff vort.1 0 = 0) :
    -(lineDeriv (lineDeriv (smoothTorusPoissonInv vort).1 ![1, 0]) ![1, 0] +
        lineDeriv (lineDeriv (smoothTorusPoissonInv vort).1 ![0, 1]) ![0, 1]) = vort.1 := by
  set ψ := smoothTorusPoissonInv vort
  have hmem := Submodule.neg_mem (TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) (Submodule.add_mem _
    (lineDeriv_mem_smoothFunctions (lineDeriv_mem_smoothFunctions ψ.2 ![1, 0]) ![1, 0])
    (lineDeriv_mem_smoothFunctions (lineDeriv_mem_smoothFunctions ψ.2 ![0, 1]) ![0, 1]))
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq hmem vort.2 fun k ↦ ?_
  rw [show -(lineDeriv (lineDeriv ψ.1 ![1, 0]) ![1, 0] +
    lineDeriv (lineDeriv ψ.1 ![0, 1]) ![0, 1]) =
      (-1 : ℂ) • (lineDeriv (lineDeriv ψ.1 ![1, 0]) ![1, 0] +
        lineDeriv (lineDeriv ψ.1 ![0, 1]) ![0, 1]) by ext z; simp,
    mFourierCoeff_smul, smul_eq_mul, mFourierCoeff_laplacian ψ.2 k,
    mFourierCoeff_smoothTorusPoissonInv]
  by_cases hk : k = 0
  · subst hk; simp [hmean]
  · rw [invNegLaplacianSymbol_of_ne_zero hk]
    have hne : 4 * Real.pi ^ 2 * freqNormSq k ≠ 0 := by
      have h1 := one_le_freqNormSq_of_ne_zero hk; have := Real.pi_pos; positivity
    rw [show (-1 : ℂ) * (-((4 * Real.pi ^ 2 * freqNormSq k : ℝ) : ℂ) *
          ((((4 * Real.pi ^ 2 * freqNormSq k)⁻¹ : ℝ) : ℂ) * mFourierCoeff vort.1 k)) =
        (((4 * Real.pi ^ 2 * freqNormSq k : ℝ) : ℂ) *
          (((4 * Real.pi ^ 2 * freqNormSq k)⁻¹ : ℝ) : ℂ)) * mFourierCoeff vort.1 k by ring,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one, one_mul]

/-- Smooth periodic stabilizing smoothing operator $S : C^\infty(\mathbb{T}^2) \to
C^\infty(\mathbb{T}^2)$ with symbol $\sigma_{j,k} = \exp(-\gamma |\Delta t| \lambda_{j,k}^p)$. -/
def smoothSmoothOp (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (vort : SmoothTorus) : SmoothTorus :=
  ⟨fun x ↦ ∑' k : Fin 2 → ℤ,
      (smoothSymbol ν γ dt p k : ℂ) * mFourierCoeff vort.1 k * mFourier k x,
    bounded_mul_tsum_mem_smoothFunctions (exists_norm_smoothSymbol_le dt p hν hγ) vort.2⟩
theorem smoothSmoothOp_val_def (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (vort : SmoothTorus) :
    (smoothSmoothOp ν γ dt p hν hγ vort).1 = fun x ↦ ∑' k : Fin 2 → ℤ,
      (smoothSymbol ν γ dt p k : ℂ) * mFourierCoeff vort.1 k * mFourier k x := by rfl
@[simp] theorem mFourierCoeff_smoothSmoothOp (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (vort : SmoothTorus) (k : Fin 2 → ℤ) :
    mFourierCoeff (smoothSmoothOp ν γ dt p hν hγ vort).1 k =
      (smoothSymbol ν γ dt p k : ℂ) * mFourierCoeff vort.1 k :=
  mFourierCoeff_bounded_mul_tsum (exists_norm_smoothSymbol_le dt p hν hγ) vort.2 k

/-- Compatibility of `smoothSmoothOp` with `smoothOp` under `smoothToL2`. -/
theorem smoothToL2_smoothSmoothOp (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (vort : SmoothTorus) :
    smoothToL2 (smoothSmoothOp ν γ dt p hν hγ vort).1 (smoothSmoothOp ν γ dt p hν hγ vort).2 =
      smoothOp ν γ dt p hν hγ (smoothToL2 vort.1 vort.2) :=
  UnitAddTorus.eq_of_mFourierCoeff_eq fun k ↦ by
    rw [mFourierCoeff_smoothToL2, mFourierCoeff_smoothSmoothOp, mFourierCoeff_smoothOp,
      mFourierCoeff_smoothToL2]

/-- Pointwise nonlinear streamfunction–vorticity operator
$L^\dagger(\psi, \omega) = \nu \Delta \omega - \psi_y \omega_x + \psi_x \omega_y$ on
$C^\infty(\mathbb{T}^2; \mathbb{C})$. -/
def nonlinearVorticityOp (ν : ℝ) (ψ vort : UnitAddTorus (Fin 2) → ℂ) : UnitAddTorus (Fin 2) → ℂ :=
  let u := lineDeriv ψ ![0, 1]; let v := -lineDeriv ψ ![1, 0]
  (ν : ℂ) • (lineDeriv (lineDeriv vort ![1, 0]) ![1, 0] +
      lineDeriv (lineDeriv vort ![0, 1]) ![0, 1]) -
    u * lineDeriv vort ![1, 0] - v * lineDeriv vort ![0, 1]
theorem nonlinearVorticityOp_def (ν : ℝ) (ψ vort : UnitAddTorus (Fin 2) → ℂ) :
    nonlinearVorticityOp ν ψ vort =
      (ν : ℂ) • (lineDeriv (lineDeriv vort ![1, 0]) ![1, 0] +
          lineDeriv (lineDeriv vort ![0, 1]) ![0, 1]) -
        lineDeriv ψ ![0, 1] * lineDeriv vort ![1, 0] -
        (-lineDeriv ψ ![1, 0]) * lineDeriv vort ![0, 1] := by rfl

private lemma mul_mem_smoothFunctions {f g : UnitAddTorus (Fin 2) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2))
    (hg : g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    f * g ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) :=
  TauCeti.UnitAddTorus.mem_smoothFunctions.mpr
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.mp hf).mul
      (TauCeti.UnitAddTorus.mem_smoothFunctions.mp hg))
theorem nonlinearVorticityOp_mem_smoothFunctions (ν : ℝ) {ψ vort : UnitAddTorus (Fin 2) → ℂ}
    (hψ : ψ ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2))
    (hvort : vort ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) :
    nonlinearVorticityOp ν ψ vort ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2) := by
  have hvx := lineDeriv_mem_smoothFunctions hvort ![1, 0]
  have hvy := lineDeriv_mem_smoothFunctions hvort ![0, 1]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
    (lineDeriv_mem_smoothFunctions hvx ![1, 0]) (lineDeriv_mem_smoothFunctions hvy ![0, 1])))
    (mul_mem_smoothFunctions (lineDeriv_mem_smoothFunctions hψ ![0, 1]) hvx))
    (mul_mem_smoothFunctions (Submodule.neg_mem _ (lineDeriv_mem_smoothFunctions hψ ![1, 0])) hvy)
private lemma lineDeriv_smul_smooth (c : ℂ) {f : UnitAddTorus (Fin 2) → ℂ}
    (hf : f ∈ TauCeti.UnitAddTorus.smoothFunctions (Fin 2)) (w : Fin 2 → ℝ) :
    lineDeriv (c • f) w = c • lineDeriv f w := by
  have hcf := Submodule.smul_mem _ c hf
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq (lineDeriv_mem_smoothFunctions hcf w)
    (Submodule.smul_mem _ c (lineDeriv_mem_smoothFunctions hf w)) fun n ↦ ?_
  rw [mFourierCoeff_lineDeriv hcf w n, mFourierCoeff_smul, mFourierCoeff_smul,
    mFourierCoeff_lineDeriv hf w n]
  simp only [smul_eq_mul]; ring

/-- On any single Fourier mode $\omega = c_1 e_k$ with proportional streamfunction $\psi = c_2 e_k$,
the nonlinear Jacobian vanishes identically: $L^\dagger(\psi, \omega) = L^\dagger(0, \omega)$. -/
theorem nonlinearVorticityOp_single_mode_eq_zero_advection (ν : ℝ) (c₁ c₂ : ℂ) (k : Fin 2 → ℤ) :
    nonlinearVorticityOp ν (c₂ • (mFourier k : UnitAddTorus (Fin 2) → ℂ))
        (c₁ • (mFourier k : UnitAddTorus (Fin 2) → ℂ)) =
      nonlinearVorticityOp ν 0 (c₁ • (mFourier k : UnitAddTorus (Fin 2) → ℂ)) := by
  have hk := TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k
  rw [nonlinearVorticityOp_def, nonlinearVorticityOp_def, lineDeriv_smul_smooth c₂ hk ![0, 1],
    lineDeriv_smul_smooth c₂ hk ![1, 0], lineDeriv_smul_smooth c₁ hk ![1, 0],
    lineDeriv_smul_smooth c₁ hk ![0, 1] ]
  have h0x : lineDeriv (0 : UnitAddTorus (Fin 2) → ℂ) ![1, 0] = 0 := lineDeriv_const 0 ![1, 0]
  have h0y : lineDeriv (0 : UnitAddTorus (Fin 2) → ℂ) ![0, 1] = 0 := lineDeriv_const 0 ![0, 1]
  rw [h0y, h0x]; ext z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.neg_apply,
    Pi.zero_apply, zero_mul, neg_zero, sub_zero, smul_eq_mul]; ring

/-- Concrete nonlinear 2D Navier–Stokes vorticity operator
$L^\dagger(\omega) = \nu \Delta \omega - (H\omega)_y \omega_x + (H\omega)_x \omega_y$
acting directly on `SmoothTorus`, with $\psi = H\omega$ computed by `smoothTorusPoissonInv`. -/
def nsVorticityOp (ν : ℝ) (vort : SmoothTorus) : SmoothTorus :=
  ⟨nonlinearVorticityOp ν (smoothTorusPoissonInv vort).1 vort.1,
    nonlinearVorticityOp_mem_smoothFunctions ν (smoothTorusPoissonInv vort).2 vort.2⟩
theorem nsVorticityOp_val_def (ν : ℝ) (vort : SmoothTorus) :
    (nsVorticityOp ν vort).1 = nonlinearVorticityOp ν (smoothTorusPoissonInv vort).1 vort.1 := by
  rfl

/-- Action of `smoothTorusPoissonInv` on a single Fourier mode $c e_k$. -/
theorem smoothTorusPoissonInv_smul_mFourierSmooth (c : ℂ) (k : Fin 2 → ℤ) :
    smoothTorusPoissonInv (c • TauCeti.UnitAddTorus.mFourierSmooth k) =
      ((invNegLaplacianSymbol k : ℂ) * c) • TauCeti.UnitAddTorus.mFourierSmooth k := by
  apply Subtype.ext
  refine TauCeti.UnitAddTorus.eq_of_mFourierCoeff_eq (smoothTorusPoissonInv _).2
    (((invNegLaplacianSymbol k : ℂ) * c) • TauCeti.UnitAddTorus.mFourierSmooth k).2 fun n ↦ ?_
  rw [mFourierCoeff_smoothTorusPoissonInv, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, TauCeti.UnitAddTorus.coe_mFourierSmooth,
    mFourierCoeff_smul, mFourierCoeff_smul, TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  by_cases hnk : n = k
  · subst hnk; simp
  · simp [Pi.single_eq_of_ne hnk]

/-- On any single Fourier mode $c e_k$, `nsVorticityOp ν` has pure viscous Fourier multiplier
`linOpSymbol ν 0 0`. -/
theorem mFourierCoeff_nsVorticityOp_single_mode (ν : ℝ) (c : ℂ) (k n : Fin 2 → ℤ) :
    mFourierCoeff (nsVorticityOp ν (c • TauCeti.UnitAddTorus.mFourierSmooth k)).1 n =
      linOpSymbol ν 0 0 n * mFourierCoeff (c • TauCeti.UnitAddTorus.mFourierSmooth k).1 n := by
  have hzero : (nsVorticityOp ν (c • TauCeti.UnitAddTorus.mFourierSmooth k)).1 =
      (ν : ℂ) • (lineDeriv (lineDeriv (c • (mFourier k : UnitAddTorus (Fin 2) → ℂ)) ![1, 0])
          ![1, 0] +
        lineDeriv (lineDeriv (c • (mFourier k : UnitAddTorus (Fin 2) → ℂ)) ![0, 1]) ![0, 1]) := by
    rw [nsVorticityOp_val_def, smoothTorusPoissonInv_smul_mFourierSmooth,
      Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      TauCeti.UnitAddTorus.coe_mFourierSmooth, nonlinearVorticityOp_single_mode_eq_zero_advection,
      nonlinearVorticityOp_def]
    have h0x : lineDeriv (0 : UnitAddTorus (Fin 2) → ℂ) ![1, 0] = 0 := lineDeriv_const 0 ![1, 0]
    have h0y : lineDeriv (0 : UnitAddTorus (Fin 2) → ℂ) ![0, 1] = 0 := lineDeriv_const 0 ![0, 1]
    rw [h0y, h0x]; ext z; simp; ring
  rw [hzero, mFourierCoeff_smul, smul_eq_mul,
    mFourierCoeff_laplacian
      (Submodule.smul_mem _ c (TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions k)) n,
    Submodule.coe_smul_of_tower, TauCeti.UnitAddTorus.coe_mFourierSmooth,
    linOpSymbol_def, eigenval_def]
  push_cast; ring

end NonlinearOperators

/-! ### 3. Concrete Stabilized Nonlinear Leapfrog Scheme and RAW Filter (Sections 4 and 6) -/

section StabilizedNonlinearLeapfrogAndRAW

/-- One step of the concrete semi-discrete stabilized nonlinear 2D Navier–Stokes leapfrog scheme
on `SmoothTorus × SmoothTorus`:
$(\tilde{\theta}^{n+1}, \tilde{\omega}^{n+1}) =
(S\tilde{\omega}^n,\; S\tilde{\theta}^n + 2\Delta t S L^\dagger \tilde{\omega}^n)$. -/
def nsLeapfrogStep (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (V : SmoothTorus × SmoothTorus) : SmoothTorus × SmoothTorus :=
  let S := smoothSmoothOp ν γ dt p hν hγ
  (S V.2, S V.1 + ((2 * dt : ℝ) : ℂ) • S (nsVorticityOp ν V.2))
theorem nsLeapfrogStep_def (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (V : SmoothTorus × SmoothTorus) :
    nsLeapfrogStep ν γ dt p hν hγ V =
      (smoothSmoothOp ν γ dt p hν hγ V.2,
        smoothSmoothOp ν γ dt p hν hγ V.1 +
          ((2 * dt : ℝ) : ℂ) • smoothSmoothOp ν γ dt p hν hγ (nsVorticityOp ν V.2)) := by rfl
@[simp] theorem nsLeapfrogStep_fst (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (V : SmoothTorus × SmoothTorus) :
    (nsLeapfrogStep ν γ dt p hν hγ V).1 = smoothSmoothOp ν γ dt p hν hγ V.2 := by rfl
@[simp] theorem nsLeapfrogStep_snd (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (V : SmoothTorus × SmoothTorus) :
    (nsLeapfrogStep ν γ dt p hν hγ V).2 =
      smoothSmoothOp ν γ dt p hν hγ V.1 +
        ((2 * dt : ℝ) : ℂ) • smoothSmoothOp ν γ dt p hν hγ (nsVorticityOp ν V.2) := by rfl

/-- Multi-step concrete semi-discrete stabilized nonlinear 2D Navier–Stokes leapfrog sequence
(`\label{eq:1.000041}`–`\label{eq:1.0041}`) starting from
$(\tilde{\theta}^1, \tilde{\omega}^1) = (\omega_0, \omega_0 + \Delta t L^\dagger \omega_0)$. -/
def nsLeapfrogSeq (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (vort₀ : SmoothTorus) :
    ℕ → SmoothTorus × SmoothTorus
  | 0 => (vort₀, vort₀ + (dt : ℂ) • nsVorticityOp ν vort₀)
  | 1 => (vort₀, vort₀ + (dt : ℂ) • nsVorticityOp ν vort₀)
  | n + 2 => nsLeapfrogStep ν γ dt p hν hγ (nsLeapfrogSeq ν γ dt p hν hγ vort₀ (n + 1))
@[simp] theorem nsLeapfrogSeq_zero (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (vort₀ : SmoothTorus) :
    nsLeapfrogSeq ν γ dt p hν hγ vort₀ 0 =
      (vort₀, vort₀ + (dt : ℂ) • nsVorticityOp ν vort₀) := by rfl
@[simp] theorem nsLeapfrogSeq_one (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (vort₀ : SmoothTorus) :
    nsLeapfrogSeq ν γ dt p hν hγ vort₀ 1 =
      (vort₀, vort₀ + (dt : ℂ) • nsVorticityOp ν vort₀) := by rfl
@[simp] theorem nsLeapfrogSeq_succ_succ (ν γ dt p : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (vort₀ : SmoothTorus) (n : ℕ) :
    nsLeapfrogSeq ν γ dt p hν hγ vort₀ (n + 2) =
      nsLeapfrogStep ν γ dt p hν hγ (nsLeapfrogSeq ν γ dt p hν hγ vort₀ (n + 1)) := by rfl

/-- On any single-mode pair $(c_1 e_k, c_2 e_k) \in C^\infty(\mathbb{T}^2)^2$, the $L^2$ embedding
of `nsLeapfrogStep` agrees exactly with `lambdaGOp ν γ dt p 0 0`. -/
theorem nsLeapfrogStep_single_mode_eq_lambdaGOp {ν γ dt p : ℝ}
    (hν : 0 < ν) (hγ : 0 < γ) (hdt : dt ≠ 0) (hp : 1 < p) (c₁ c₂ : ℂ) (k : Fin 2 → ℤ) :
    let V : SmoothTorus × SmoothTorus :=
      (c₁ • TauCeti.UnitAddTorus.mFourierSmooth k, c₂ • TauCeti.UnitAddTorus.mFourierSmooth k)
    let Vnext := nsLeapfrogStep ν γ dt p hν.le hγ.le V
    WithLp.toLp 2 (smoothToL2 Vnext.1.1 Vnext.1.2, smoothToL2 Vnext.2.1 Vnext.2.2) =
      lambdaGOp ν γ dt p 0 0 hν hγ hdt hp
        (WithLp.toLp 2 (smoothToL2 V.1.1 V.1.2, smoothToL2 V.2.1 V.2.2)) := by
  dsimp only
  set u₁ : SmoothTorus := c₁ • TauCeti.UnitAddTorus.mFourierSmooth k
  set u₂ : SmoothTorus := c₂ • TauCeti.UnitAddTorus.mFourierSmooth k
  apply WithLp.ofLp_injective; ext1
  · refine UnitAddTorus.eq_of_mFourierCoeff_eq fun n ↦ ?_
    rw [WithLp.ofLp_fst, WithLp.toLp_fst, mFourierCoeff_smoothToL2, nsLeapfrogStep_fst,
      mFourierCoeff_smoothSmoothOp, WithLp.ofLp_fst, mFourierCoeff_lambdaGOp_fst,
      WithLp.toLp_snd, mFourierCoeff_smoothToL2]
  · refine UnitAddTorus.eq_of_mFourierCoeff_eq fun n ↦ ?_
    rw [WithLp.ofLp_snd, WithLp.toLp_snd, mFourierCoeff_smoothToL2, nsLeapfrogStep_snd]
    dsimp only
    change _ = mFourierCoeff (lambdaGOp ν γ dt p 0 0 hν hγ hdt hp
      (WithLp.toLp 2 (smoothToL2 u₁.1 u₁.2, smoothToL2 u₂.1 u₂.2))).snd n
    rw [mFourierCoeff_lambdaGOp_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      mFourierCoeff_smoothToL2, mFourierCoeff_smoothToL2]
    have hadd := congrArg (fun g : TorusL2 ↦ mFourierCoeff g n)
      (smoothToL2_add_st (smoothSmoothOp ν γ dt p hν.le hγ.le u₁)
        (((2 * dt : ℝ) : ℂ) • smoothSmoothOp ν γ dt p hν.le hγ.le (nsVorticityOp ν u₂)))
    rw [mFourierCoeff_smoothToL2, mFourierCoeff_add_nl, mFourierCoeff_smoothToL2,
      smoothToL2_smul_st,
      mFourierCoeff_smul_nl, mFourierCoeff_smoothToL2, mFourierCoeff_smoothSmoothOp,
      mFourierCoeff_smoothSmoothOp, mFourierCoeff_nsVorticityOp_single_mode] at hadd
    rw [hadd, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

/-- Discrete second time difference $d^n = \omega^{n+1} - 2 \theta^{n+1} + \overline{\theta}^n$
entering the RAW time-domain filter. -/
def rawSecondDiff (θBarPrev θRaw vortRaw : TorusL2) : TorusL2 :=
  vortRaw - (2 : ℂ) • θRaw + θBarPrev
theorem rawSecondDiff_def (θBarPrev θRaw vortRaw : TorusL2) :
    rawSecondDiff θBarPrev θRaw vortRaw = vortRaw - (2 : ℂ) • θRaw + θBarPrev := by rfl

/-- Robert–Asselin–Williams (RAW) time-domain filter step. -/
def rawFilterStep (ξ η : ℝ) (θBarPrev θRaw vortRaw : TorusL2) : Vec2L2 :=
  let θBarNext := θRaw + ((0.5 * ξ * η : ℝ) : ℂ) • (vortRaw - (2 : ℂ) • θRaw + θBarPrev)
  let vortBarNext :=
    vortRaw - ((0.5 * η * (1 - ξ) : ℝ) : ℂ) • (vortRaw - (2 : ℂ) • θBarNext + θBarPrev)
  WithLp.toLp 2 (θBarNext, vortBarNext)
theorem rawFilterStep_def (ξ η : ℝ) (θBarPrev θRaw vortRaw : TorusL2) :
    rawFilterStep ξ η θBarPrev θRaw vortRaw =
      let θBarNext := θRaw + ((0.5 * ξ * η : ℝ) : ℂ) • (vortRaw - (2 : ℂ) • θRaw + θBarPrev)
      WithLp.toLp 2 (θBarNext, vortRaw - ((0.5 * η * (1 - ξ) : ℝ) : ℂ) •
        (vortRaw - (2 : ℂ) • θBarNext + θBarPrev)) := by rfl
/-- First RAW displacement: $\overline{\theta}^{n+1} - \theta^{n+1} = \frac{1}{2}\xi\eta d^n$. -/
theorem rawFilterStep_fst_sub (ξ η : ℝ) (θBarPrev θRaw vortRaw : TorusL2) :
    (rawFilterStep ξ η θBarPrev θRaw vortRaw).fst - θRaw =
      ((1 / 2 * ξ * η : ℝ) : ℂ) • rawSecondDiff θBarPrev θRaw vortRaw := by
  rw [rawFilterStep_def, rawSecondDiff_def]
  change θRaw + ((0.5 * ξ * η : ℝ) : ℂ) • (vortRaw - (2 : ℂ) • θRaw + θBarPrev) - θRaw = _
  rw [show (0.5 : ℝ) * ξ * η = 1 / 2 * ξ * η by ring]; abel
/-- Second-component displacement
$\overline{\omega}^{n+1} - \omega^{n+1} = -\frac{1}{2}\eta(1-\xi)(1-\xi\eta) d^n$. -/
theorem rawFilterStep_snd_sub (ξ η : ℝ) (θBarPrev θRaw vortRaw : TorusL2) :
    (rawFilterStep ξ η θBarPrev θRaw vortRaw).snd - vortRaw =
      ((-(1 / 2 * η * (1 - ξ) * (1 - ξ * η)) : ℝ) : ℂ) •
        rawSecondDiff θBarPrev θRaw vortRaw := by
  rw [rawFilterStep_def, rawSecondDiff_def]
  set d := vortRaw - (2 : ℂ) • θRaw + θBarPrev
  change vortRaw - ((0.5 * η * (1 - ξ) : ℝ) : ℂ) •
      (vortRaw - (2 : ℂ) • (θRaw + ((0.5 * ξ * η : ℝ) : ℂ) • d) + θBarPrev) - vortRaw = _
  have hinner : vortRaw - (2 : ℂ) • (θRaw + ((0.5 * ξ * η : ℝ) : ℂ) • d) + θBarPrev =
      ((1 - ξ * η : ℝ) : ℂ) • d := by
    rw [smul_add, smul_smul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      show (2 : ℝ) * (0.5 * ξ * η) = ξ * η by ring,
      show ((1 - ξ * η : ℝ) : ℂ) = (1 : ℂ) - ((ξ * η : ℝ) : ℂ) by push_cast; ring,
      sub_smul, one_smul]
    dsimp [d]; abel
  rw [hinner, smul_smul, ← Complex.ofReal_mul,
    show (-(1 / 2 * η * (1 - ξ) * (1 - ξ * η)) : ℝ) =
      -(0.5 * η * (1 - ξ) * (1 - ξ * η)) by ring, Complex.ofReal_neg, neg_smul]; abel
/-- Two-step sum displacement:
$(\overline{\theta}^{n+1} + \overline{\omega}^{n+1}) - (\theta^{n+1} + \omega^{n+1}) =
\frac{1}{2}\eta((2\xi - 1) + \xi(1-\xi)\eta)\, d^n$. -/
theorem rawFilterStep_sum_sub (ξ η : ℝ) (θBarPrev θRaw vortRaw : TorusL2) :
    ((rawFilterStep ξ η θBarPrev θRaw vortRaw).fst +
          (rawFilterStep ξ η θBarPrev θRaw vortRaw).snd) - (θRaw + vortRaw) =
      ((1 / 2 * η * ((2 * ξ - 1) + ξ * (1 - ξ) * η) : ℝ) : ℂ) •
        rawSecondDiff θBarPrev θRaw vortRaw := by
  have halg : ((rawFilterStep ξ η θBarPrev θRaw vortRaw).fst +
        (rawFilterStep ξ η θBarPrev θRaw vortRaw).snd) - (θRaw + vortRaw) =
      ((rawFilterStep ξ η θBarPrev θRaw vortRaw).fst - θRaw) +
        ((rawFilterStep ξ η θBarPrev θRaw vortRaw).snd - vortRaw) := by abel
  rw [halg, rawFilterStep_fst_sub, rawFilterStep_snd_sub, ← add_smul, ← Complex.ofReal_add]
  congr 2; ring
/-- At $\xi = 1/2$, the $O(\eta)$ displacement in the two-step sum cancels, leaving
$\frac{1}{8}\eta^2 d^n$. -/
theorem rawFilterStep_half_first_order_cancellation (η : ℝ) (θBarPrev θRaw vortRaw : TorusL2) :
    ((rawFilterStep (1 / 2) η θBarPrev θRaw vortRaw).fst +
        (rawFilterStep (1 / 2) η θBarPrev θRaw vortRaw).snd) - (θRaw + vortRaw) =
      ((1 / 8 * η ^ 2 : ℝ) : ℂ) • rawSecondDiff θBarPrev θRaw vortRaw := by
  rw [rawFilterStep_sum_sub]; congr 2; ring
/-- Vanishing filter strength $\eta = 0$ reduces `rawFilterStep` to the identity map. -/
@[simp] theorem rawFilterStep_zero_eta (ξ : ℝ) (θBarPrev θRaw vortRaw : TorusL2) :
    rawFilterStep ξ 0 θBarPrev θRaw vortRaw = WithLp.toLp 2 (θRaw, vortRaw) := by
  apply WithLp.ofLp_injective; ext1 <;> simp [rawFilterStep_def]

/-- Smooth-torus RAW time-domain filter step on `SmoothTorus`. -/
def rawSmoothFilterStep (ξ η : ℝ) (θBarPrev θRaw vortRaw : SmoothTorus) :
    SmoothTorus × SmoothTorus :=
  let θBarNext := θRaw + ((0.5 * ξ * η : ℝ) : ℂ) • (vortRaw - (2 : ℂ) • θRaw + θBarPrev)
  let vortBarNext :=
    vortRaw - ((0.5 * η * (1 - ξ) : ℝ) : ℂ) • (vortRaw - (2 : ℂ) • θBarNext + θBarPrev)
  (θBarNext, vortBarNext)
theorem rawSmoothFilterStep_def (ξ η : ℝ) (θBarPrev θRaw vortRaw : SmoothTorus) :
    rawSmoothFilterStep ξ η θBarPrev θRaw vortRaw =
      let θBarNext := θRaw + ((0.5 * ξ * η : ℝ) : ℂ) • (vortRaw - (2 : ℂ) • θRaw + θBarPrev)
      (θBarNext, vortRaw - ((0.5 * η * (1 - ξ) : ℝ) : ℂ) •
        (vortRaw - (2 : ℂ) • θBarNext + θBarPrev)) := by rfl
@[simp] theorem rawSmoothFilterStep_zero_eta (ξ : ℝ) (θBarPrev θRaw vortRaw : SmoothTorus) :
    rawSmoothFilterStep ξ 0 θBarPrev θRaw vortRaw = (θRaw, vortRaw) := by
  simp [rawSmoothFilterStep_def]
/-- Commutation of `rawSmoothFilterStep` with `rawFilterStep` under `smoothToL2`. -/
theorem smoothToL2_rawSmoothFilterStep (ξ η : ℝ) (θBarPrev θRaw vortRaw : SmoothTorus) :
    WithLp.toLp 2
        (smoothToL2 (rawSmoothFilterStep ξ η θBarPrev θRaw vortRaw).1.1
          (rawSmoothFilterStep ξ η θBarPrev θRaw vortRaw).1.2,
        smoothToL2 (rawSmoothFilterStep ξ η θBarPrev θRaw vortRaw).2.1
          (rawSmoothFilterStep ξ η θBarPrev θRaw vortRaw).2.2) =
      rawFilterStep ξ η (smoothToL2 θBarPrev.1 θBarPrev.2)
        (smoothToL2 θRaw.1 θRaw.2) (smoothToL2 vortRaw.1 vortRaw.2) := by
  let θBarNext : SmoothTorus :=
    θRaw + ((0.5 * ξ * η : ℝ) : ℂ) • (vortRaw - (2 : ℂ) • θRaw + θBarPrev)
  have hθ : smoothToL2 θBarNext.1 θBarNext.2 = smoothToL2 θRaw.1 θRaw.2 +
      ((0.5 * ξ * η : ℝ) : ℂ) • (smoothToL2 vortRaw.1 vortRaw.2 -
        (2 : ℂ) • smoothToL2 θRaw.1 θRaw.2 + smoothToL2 θBarPrev.1 θBarPrev.2) := by
    rw [smoothToL2_add_st θRaw, smoothToL2_smul_st, smoothToL2_add_st _ θBarPrev,
      smoothToL2_sub_st vortRaw, smoothToL2_smul_st]
  apply WithLp.ofLp_injective; ext1
  · exact hθ
  · change smoothToL2 (vortRaw - ((0.5 * η * (1 - ξ) : ℝ) : ℂ) •
        (vortRaw - (2 : ℂ) • θBarNext + θBarPrev)).1 _ = _
    rw [smoothToL2_sub_st vortRaw, smoothToL2_smul_st, smoothToL2_add_st _ θBarPrev,
      smoothToL2_sub_st vortRaw, smoothToL2_smul_st, hθ]; rfl

/-- One step of the concrete RAW-filtered stabilized nonlinear leapfrog scheme: `nsLeapfrogStep`
followed by `rawSmoothFilterStep ξ η`. -/
def rawNSLeapfrogStep (ν γ dt p ξ η : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (VBar : SmoothTorus × SmoothTorus) : SmoothTorus × SmoothTorus :=
  let VPred := nsLeapfrogStep ν γ dt p hν hγ VBar
  rawSmoothFilterStep ξ η VBar.1 VPred.1 VPred.2
theorem rawNSLeapfrogStep_def (ν γ dt p ξ η : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (VBar : SmoothTorus × SmoothTorus) :
    rawNSLeapfrogStep ν γ dt p ξ η hν hγ VBar =
      rawSmoothFilterStep ξ η VBar.1 (nsLeapfrogStep ν γ dt p hν hγ VBar).1
        (nsLeapfrogStep ν γ dt p hν hγ VBar).2 := by rfl
@[simp] theorem rawNSLeapfrogStep_zero_eta (ν γ dt p ξ : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (VBar : SmoothTorus × SmoothTorus) :
    rawNSLeapfrogStep ν γ dt p ξ 0 hν hγ VBar = nsLeapfrogStep ν γ dt p hν hγ VBar := by
  rw [rawNSLeapfrogStep_def, rawSmoothFilterStep_zero_eta]

/-- Multi-step concrete RAW-filtered stabilized nonlinear leapfrog sequence starting from
$(\omega_0, \omega_0 + \Delta t L^\dagger \omega_0)$. -/
def rawNSLeapfrogSeq (ν γ dt p ξ η : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (vort₀ : SmoothTorus) :
    ℕ → SmoothTorus × SmoothTorus
  | 0 => (vort₀, vort₀ + (dt : ℂ) • nsVorticityOp ν vort₀)
  | 1 => (vort₀, vort₀ + (dt : ℂ) • nsVorticityOp ν vort₀)
  | n + 2 =>
      rawNSLeapfrogStep ν γ dt p ξ η hν hγ (rawNSLeapfrogSeq ν γ dt p ξ η hν hγ vort₀ (n + 1))
@[simp] theorem rawNSLeapfrogSeq_zero (ν γ dt p ξ η : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (vort₀ : SmoothTorus) :
    rawNSLeapfrogSeq ν γ dt p ξ η hν hγ vort₀ 0 =
      (vort₀, vort₀ + (dt : ℂ) • nsVorticityOp ν vort₀) := by rfl
@[simp] theorem rawNSLeapfrogSeq_one (ν γ dt p ξ η : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (vort₀ : SmoothTorus) :
    rawNSLeapfrogSeq ν γ dt p ξ η hν hγ vort₀ 1 =
      (vort₀, vort₀ + (dt : ℂ) • nsVorticityOp ν vort₀) := by rfl
@[simp] theorem rawNSLeapfrogSeq_succ_succ (ν γ dt p ξ η : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (vort₀ : SmoothTorus) (n : ℕ) :
    rawNSLeapfrogSeq ν γ dt p ξ η hν hγ vort₀ (n + 2) =
      rawNSLeapfrogStep ν γ dt p ξ η hν hγ
        (rawNSLeapfrogSeq ν γ dt p ξ η hν hγ vort₀ (n + 1)) := by rfl
/-- At $\eta = 0$, the RAW-filtered trajectory matches the unfiltered trajectory at every step. -/
theorem rawNSLeapfrogSeq_zero_eta (ν γ dt p ξ : ℝ) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (vort₀ : SmoothTorus) :
    ∀ n : ℕ, rawNSLeapfrogSeq ν γ dt p ξ 0 hν hγ vort₀ n = nsLeapfrogSeq ν γ dt p hν hγ vort₀ n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      rw [rawNSLeapfrogSeq_succ_succ, rawNSLeapfrogStep_zero_eta,
        rawNSLeapfrogSeq_zero_eta ν γ dt p ξ hν hγ vort₀ (n + 1), nsLeapfrogSeq_succ_succ]

/-- $L^2$ norm bound on the first-component RAW filter perturbation. -/
theorem rawFilterStep_norm_fst_sub_le {ξ η : ℝ} (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    (θBarPrev θRaw vortRaw : TorusL2) :
    ‖(rawFilterStep ξ η θBarPrev θRaw vortRaw).fst - θRaw‖ ≤
      1 / 2 * ξ * η * ‖rawSecondDiff θBarPrev θRaw vortRaw‖ := by
  rw [rawFilterStep_fst_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
/-- $L^2$ norm bound on the second-component RAW filter perturbation for $0 \le \xi \le 1$,
$0 \le \eta$, and $\xi\eta \le 1$. -/
theorem rawFilterStep_norm_snd_sub_le {ξ η : ℝ} (hξ1 : ξ ≤ 1) (hη : 0 ≤ η) (hξη : ξ * η ≤ 1)
    (θBarPrev θRaw vortRaw : TorusL2) :
    ‖(rawFilterStep ξ η θBarPrev θRaw vortRaw).snd - vortRaw‖ ≤
      1 / 2 * η * (1 - ξ) * (1 - ξ * η) * ‖rawSecondDiff θBarPrev θRaw vortRaw‖ := by
  have h1ξ : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ1
  have h1ξη : 0 ≤ 1 - ξ * η := sub_nonneg.mpr hξη
  rw [rawFilterStep_snd_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity)]

private lemma iteratedDerivWithin_uIcc_eq_nl {f : ℝ → TorusL2} {T a b y : ℝ} {k : ℕ}
    (hab : a ≠ b) (hsub : [[a, b]] ⊆ Set.Icc 0 T) (hT : 0 < T)
    (hf : ContDiffOn ℝ k f (Set.Icc 0 T)) (hy : y ∈ [[a, b]]) :
    iteratedDerivWithin k f [[a, b]] y = iteratedDerivWithin k f (Set.Icc 0 T) y := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
  exact congrArg (fun L ↦ L (fun _ ↦ 1)) (iteratedFDerivWithin_subset (𝕜 := ℝ) (n := k) hsub
    (uniqueDiffOn_uIcc hab) (uniqueDiffOn_Icc hT) hf hy)

private lemma norm_integral_sub_smul_le {x₀ x : ℝ} (h : ℝ → TorusL2) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ s ∈ [[x₀, x]], ‖h s‖ ≤ M) :
    ‖∫ s in x₀..x, (x - s) • h s‖ ≤ |x - x₀| ^ 2 / 2 * M := by
  rcases le_total x₀ x with hle | hle
  · have hnorm : ∀ᵐ s ∂volume.restrict (Ι x₀ x), ‖(x - s) • h s‖ ≤ (x - s) * M :=
      ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
        have hsm : s ∈ Set.Icc x₀ x := Set.uIcc_of_le hle ▸ Set.uIoc_subset_uIcc hs
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hsm.2)]
        exact mul_le_mul_of_nonneg_left (hbound s (Set.uIoc_subset_uIcc hs)) (sub_nonneg.mpr hsm.2)
    have hint : IntervalIntegrable (fun s ↦ (x - s) * M) volume x₀ x :=
      Continuous.intervalIntegrable (by fun_prop) x₀ x
    have hle_int := intervalIntegral.norm_integral_le_abs_of_norm_le hnorm hint
    have hderiv : ∀ s ∈ [[x₀, x]],
        HasDerivAt (fun r ↦ (-((x - r) * (x - r)) / 2) * M) ((x - s) * M) s := fun s _ ↦
      (((((hasDerivAt_id s).const_sub x).mul ((hasDerivAt_id s).const_sub x)).neg).div_const
        2).mul_const M |>.congr_deriv (by dsimp only [id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      show ((-((x - x) * (x - x)) / 2) * M) - ((-((x - x₀) * (x - x₀)) / 2) * M) =
        (x - x₀) ^ 2 / 2 * M by ring,
      abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hM] at hle_int
    exact hle_int
  · have hnorm : ∀ᵐ s ∂volume.restrict (Ι x₀ x), ‖(x - s) • h s‖ ≤ (s - x) * M :=
      ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
        have hsm : s ∈ Set.Icc x x₀ := Set.uIcc_of_ge hle ▸ Set.uIoc_subset_uIcc hs
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsm.1)]
        exact mul_le_mul_of_nonneg_left (hbound s (Set.uIoc_subset_uIcc hs)) (sub_nonneg.mpr hsm.1)
    have hint : IntervalIntegrable (fun s ↦ (s - x) * M) volume x₀ x :=
      Continuous.intervalIntegrable (by fun_prop) x₀ x
    have hle_int := intervalIntegral.norm_integral_le_abs_of_norm_le hnorm hint
    have hderiv : ∀ s ∈ [[x₀, x]],
        HasDerivAt (fun r ↦ (((r - x) * (r - x)) / 2) * M) ((s - x) * M) s := fun s _ ↦
      ((((hasDerivAt_id s).sub_const x).mul ((hasDerivAt_id s).sub_const x)).div_const
        2).mul_const M |>.congr_deriv (by dsimp only [id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      show (((x - x) * (x - x) / 2) * M) - (((x₀ - x) * (x₀ - x) / 2) * M) =
        -((x - x₀) ^ 2 / 2 * M) by ring, abs_neg, abs_mul, abs_div, abs_pow,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hM] at hle_int
    exact hle_int

private lemma taylorWithinEval_first_eq {T t t_end : ℝ} {f : ℝ → TorusL2}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) (ht_end : t_end ∈ Set.Icc 0 T)
    (hne : t ≠ t_end) (hT : 0 < T) :
    taylorWithinEval f 1 [[t, t_end]] t t_end =
      f t + (t_end - t) • iteratedDerivWithin 1 f (Set.Icc 0 T) t := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    iteratedDerivWithin_zero, one_smul, Nat.factorial_one, pow_one, one_mul]
  rw [iteratedDerivWithin_uIcc_eq_nl hne (Set.uIcc_subset_Icc ht ht_end) hT
    (hf.of_le (by simp)) Set.left_mem_uIcc]

/-- Second-order Taylor bound on `rawSecondDiff`: for any $C^2$ trajectory
$f : [0, T] \to L^2(\mathbb{T}^2)$ with $t - \Delta t, t + \Delta t \in [0, T]$,
$\|f(t + \Delta t) - 2 f(t) + f(t - \Delta t)\|_2 \le |\Delta t|^2 |||f''|||_{2,\infty}$. -/
theorem norm_rawSecondDiff_le_of_contDiffOn {T t dt : ℝ} {f : ℝ → TorusL2}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    (ht_prev : t - dt ∈ Set.Icc 0 T) (ht_next : t + dt ∈ Set.Icc 0 T) :
    ‖rawSecondDiff (f (t - dt)) (f t) (f (t + dt))‖ ≤
      |dt| ^ 2 * supL2Norm T (iteratedDerivWithin 2 f (Set.Icc 0 T)) := by
  have htwo : (2 : ℂ) • f t = f t + f t := two_smul ℂ (f t)
  by_cases hdt : dt = 0
  · subst hdt; rw [rawSecondDiff_def, add_zero, sub_zero, htwo,
      show f t - (f t + f t) + f t = 0 by abel]; simp
  · have ht_mem : t ∈ Set.Icc 0 T := by
      rw [show t = ((t - dt) + (t + dt)) / 2 by ring]
      exact ⟨by linarith [ht_prev.1, ht_next.1], by linarith [ht_prev.2, ht_next.2]⟩
    have hT_pos : 0 < T := by
      rcases lt_or_gt_of_ne (fun h ↦ hdt (by linarith) : t - dt ≠ t + dt) with h | h <;>
        linarith [ht_prev.1, ht_prev.2, ht_next.1, ht_next.2]
    have hsub_p := Set.uIcc_subset_Icc ht_mem ht_next
    have hsub_m := Set.uIcc_subset_Icc ht_mem ht_prev
    have hne_p : t ≠ t + dt := fun h ↦ hdt (by linarith)
    have hne_m : t ≠ t - dt := fun h ↦ hdt (by linarith)
    have hdiff_eq : rawSecondDiff (f (t - dt)) (f t) (f (t + dt)) =
        (f (t + dt) - taylorWithinEval f 1 [[t, t + dt]] t (t + dt)) +
          (f (t - dt) - taylorWithinEval f 1 [[t, t - dt]] t (t - dt)) := by
      rw [rawSecondDiff_def, taylorWithinEval_first_eq hf ht_mem ht_next hne_p hT_pos,
        taylorWithinEval_first_eq hf ht_mem ht_prev hne_m hT_pos,
        show t + dt - t = dt by ring, show t - dt - t = -dt by ring, neg_smul, htwo]; abel
    have hcongr (t_e : ℝ) (hne : t ≠ t_e) (hsub : [[t, t_e]] ⊆ Set.Icc 0 T) :
        ∫ s in t..t_e, ((t_e - s) ^ 1 / (Nat.factorial 1 : ℝ)) •
            iteratedDerivWithin 2 f [[t, t_e]] s =
          ∫ s in t..t_e, (t_e - s) • iteratedDerivWithin 2 f (Set.Icc 0 T) s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [iteratedDerivWithin_uIcc_eq_nl hne hsub hT_pos hf hs]; simp
    have hcont2 := hf.continuousOn_iteratedDerivWithin (m := 2) (by norm_cast)
      (uniqueDiffOn_Icc hT_pos)
    set M₂ := supL2Norm T (iteratedDerivWithin 2 f (Set.Icc 0 T))
    rw [hdiff_eq, taylor_integral_remainder (F := TorusL2) (n := 1) (hf.mono hsub_p),
      taylor_integral_remainder (F := TorusL2) (n := 1) (hf.mono hsub_m),
      hcongr (t + dt) hne_p hsub_p, hcongr (t - dt) hne_m hsub_m]
    have hbp := norm_integral_sub_smul_le (iteratedDerivWithin 2 f (Set.Icc 0 T)) M₂
      (supL2Norm_nonneg T _) fun s hs ↦ norm_le_supL2Norm_of_continuousOn hcont2 (hsub_p hs)
    have hbm := norm_integral_sub_smul_le (iteratedDerivWithin 2 f (Set.Icc 0 T)) M₂
      (supL2Norm_nonneg T _) fun s hs ↦ norm_le_supL2Norm_of_continuousOn hcont2 (hsub_m hs)
    rw [show t + dt - t = dt by ring] at hbp
    rw [show t - dt - t = -dt by ring, abs_neg] at hbm
    exact (norm_add_le _ _).trans ((add_le_add hbp hbm).trans_eq (by ring))

/-- Genuine $O(|\Delta t|^2)$ temporal consistency of the RAW filter for any $C^2$ trajectory
$f : [0, T] \to L^2(\mathbb{T}^2)$ with $t - \Delta t, t + \Delta t \in [0, T]$. -/
theorem rawFilterStep_second_order_accuracy_of_contDiffOn {ξ η T t dt : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη : 0 ≤ η) (hξη : ξ * η ≤ 1)
    {f : ℝ → TorusL2} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    (ht_prev : t - dt ∈ Set.Icc 0 T) (ht_next : t + dt ∈ Set.Icc 0 T) :
    let M₂ := supL2Norm T (iteratedDerivWithin 2 f (Set.Icc 0 T))
    ‖(rawFilterStep ξ η (f (t - dt)) (f t) (f (t + dt))).fst - f t‖ ≤
        (1 / 2 * ξ * η * M₂) * |dt| ^ 2 ∧
      ‖(rawFilterStep ξ η (f (t - dt)) (f t) (f (t + dt))).snd - f (t + dt)‖ ≤
        (1 / 2 * η * (1 - ξ) * (1 - ξ * η) * M₂) * |dt| ^ 2 := by
  dsimp only
  have hd := norm_rawSecondDiff_le_of_contDiffOn hf ht_prev ht_next
  have h1ξ : 0 ≤ 1 - ξ := sub_nonneg.mpr hξ1
  have h1ξη : 0 ≤ 1 - ξ * η := sub_nonneg.mpr hξη
  exact ⟨((rawFilterStep_norm_fst_sub_le hξ0 hη _ _ _).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))).trans_eq (by ring),
    ((rawFilterStep_norm_snd_sub_le hξ1 hη hξη _ _ _).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))).trans_eq (by ring)⟩

/-- Corollary for any exact smooth linear solution `S : ExactLinSol ν a b p T`: at every interior
leapfrog step $n \ge 1$ with $t_{n-1}, t_{n+1} \in [0, T]$, both RAW filter displacements are
$O(\eta |\Delta t|^2 |||\omega_{tt}|||_{2,\infty})$. -/
theorem rawFilterStep_second_order_accuracy_exactLinSol {ν a b p T ξ η dt : ℝ}
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hη : 0 ≤ η) (hξη : ξ * η ≤ 1)
    (S : ExactLinSol ν a b p T) {n : ℕ} (hn : 1 ≤ n)
    (ht_prev : leapfrogTime T dt (n - 1) ∈ Set.Icc 0 T)
    (ht_next : leapfrogTime T dt (n + 1) ∈ Set.Icc 0 T) :
    let θPrev := S.traj (leapfrogTime T dt (n - 1))
    let θCurr := S.traj (leapfrogTime T dt n)
    let vortNext := S.traj (leapfrogTime T dt (n + 1))
    ‖(rawFilterStep ξ η θPrev θCurr vortNext).fst - θCurr‖ ≤
        (1 / 2 * ξ * η * supL2Norm T S.secondDeriv) * |dt| ^ 2 ∧
      ‖(rawFilterStep ξ η θPrev θCurr vortNext).snd - vortNext‖ ≤
        (1 / 2 * η * (1 - ξ) * (1 - ξ * η) * supL2Norm T S.secondDeriv) * |dt| ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hprev_eq : leapfrogTime T dt (m + 1 - 1) = leapfrogTime T dt (m + 1) - dt := by
    simp only [Nat.add_sub_cancel, leapfrogTime_succ]; ring
  have hnext_eq : leapfrogTime T dt (m + 1 + 1) = leapfrogTime T dt (m + 1) + dt :=
    leapfrogTime_succ T dt (m + 1)
  have h2_eq : iteratedDerivWithin 2 S.traj (Set.Icc 0 T) = S.secondDeriv :=
    funext fun s ↦ (S.secondDeriv_def s).symm
  simpa only [hprev_eq, hnext_eq, h2_eq] using
    rawFilterStep_second_order_accuracy_of_contDiffOn hξ0 hξ1 hη hξη
      (S.contDiffOn_traj.of_le (by simp)) (hprev_eq ▸ ht_prev) (hnext_eq ▸ ht_next)

/-- Verification of Remark 3's smoothing parameter window ($10^{-14} \le \gamma \le 10^{-7}$,
$2.5 \le p \le 3.5$), Williams's RAW parameters ($\xi = 0.53$, $0.01 \le \eta \le 0.2$), and
non-degenerate action of `nsLeapfrogStep`, `rawNSLeapfrogStep`, and `rawFilterStep` on a nonzero
single-mode smooth state. -/
theorem remark3_and_raw_parameter_window_witness :
    let ν : ℝ := 1e-3; let γ : ℝ := 1e-10; let dt : ℝ := 1e-2; let p : ℝ := 3
    let ξ : ℝ := 0.53; let η : ℝ := 0.1
    let hν : 0 ≤ ν := by norm_num
    let hγ : 0 ≤ γ := by norm_num
    (1e-14 ≤ γ ∧ γ ≤ 1e-7) ∧ (2.5 ≤ p ∧ p ≤ 3.5) ∧
      (0 ≤ ξ ∧ ξ ≤ 1 ∧ 0.01 ≤ η ∧ η ≤ 0.2 ∧ ξ * η ≤ 1) ∧
      let k₁ : Fin 2 → ℤ := ![1, -1]
      let vort₀ : SmoothTorus := TauCeti.UnitAddTorus.mFourierSmooth k₁
      let vort₀L2 : TorusL2 := smoothToL2 vort₀.1 vort₀.2
      vort₀ ≠ 0 ∧ (nsLeapfrogStep ν γ dt p hν hγ (vort₀, vort₀)).1 ≠ 0 ∧
        (rawNSLeapfrogStep ν γ dt p ξ η hν hγ (vort₀, vort₀)).1 ≠ 0 ∧
        (rawFilterStep ξ η vort₀L2 0 vort₀L2).fst - 0 =
          ((0.0265 : ℝ) : ℂ) • (vort₀L2 + vort₀L2) := by
  dsimp only
  set ν : ℝ := 1e-3; set γ : ℝ := 1e-10; set dt : ℝ := 1e-2; set p : ℝ := 3
  set ξ : ℝ := 0.53; set η : ℝ := 0.1
  have hνp : 0 < ν := by norm_num [ν]
  have hγp : 0 < γ := by norm_num [γ]
  have hdt : dt ≠ 0 := by norm_num [dt]
  have hp : 1 < p := by norm_num [p]
  set k₁ : Fin 2 → ℤ := ![1, -1]
  set vort₀ : SmoothTorus := TauCeti.UnitAddTorus.mFourierSmooth k₁
  have hne_of_coeff : ∀ u : SmoothTorus, mFourierCoeff u.1 k₁ ≠ 0 → u ≠ 0 := fun u hu h0 ↦
    hu (by rw [h0]; exact mFourierCoeff_zero_fun k₁)
  have hcoeff_vort₀ : mFourierCoeff vort₀.1 k₁ = 1 := by
    rw [show vort₀.1 = mFourier k₁ from TauCeti.UnitAddTorus.coe_mFourierSmooth k₁]
    simp [TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
  set σ := smoothSymbol ν γ dt p k₁
  have hσ_pos : 0 < σ := smoothSymbol_pos ν γ dt p k₁
  have hstep1_coeff : mFourierCoeff (nsLeapfrogStep ν γ dt p hνp.le hγp.le (vort₀, vort₀)).1.1 k₁ =
      (σ : ℂ) := by
    rw [nsLeapfrogStep_fst, mFourierCoeff_smoothSmoothOp, hcoeff_vort₀, mul_one]
  have hstep2_coeff : mFourierCoeff (nsLeapfrogStep ν γ dt p hνp.le hγp.le (vort₀, vort₀)).2.1 k₁ =
      (σ : ℂ) * (1 + ((2 * dt : ℝ) : ℂ) * linOpSymbol ν 0 0 k₁) := by
    have hsm := nsLeapfrogStep_single_mode_eq_lambdaGOp hνp hγp hdt hp 1 1 k₁
    simp only [one_smul] at hsm
    have hsnd := congrArg (fun V : Vec2L2 ↦ mFourierCoeff V.snd k₁) hsm
    rw [WithLp.toLp_snd, mFourierCoeff_smoothToL2, mFourierCoeff_lambdaGOp_snd, WithLp.toLp_fst,
      WithLp.toLp_snd, mFourierCoeff_smoothToL2] at hsnd
    rw [hsnd, show mFourierCoeff (TauCeti.UnitAddTorus.mFourierSmooth k₁).1 k₁ =
      1 from hcoeff_vort₀]
    push_cast; ring
  have hraw1_ne : (rawNSLeapfrogStep ν γ dt p ξ η hνp.le hγp.le (vort₀, vort₀)).1 ≠ 0 := by
    refine hne_of_coeff _ fun hc0 ↦ ?_
    have hcomm := congrArg (fun V : Vec2L2 ↦ mFourierCoeff V.fst k₁)
      (smoothToL2_rawSmoothFilterStep ξ η vort₀
        (nsLeapfrogStep ν γ dt p hνp.le hγp.le (vort₀, vort₀)).1
        (nsLeapfrogStep ν γ dt p hνp.le hγp.le (vort₀, vort₀)).2)
    rw [WithLp.toLp_fst, mFourierCoeff_smoothToL2, rawFilterStep_def, WithLp.toLp_fst,
      mFourierCoeff_add_nl, mFourierCoeff_smul_nl, mFourierCoeff_add_nl, mFourierCoeff_sub_nl,
      mFourierCoeff_smul_nl, mFourierCoeff_smoothToL2, mFourierCoeff_smoothToL2,
      mFourierCoeff_smoothToL2] at hcomm
    rw [rawNSLeapfrogStep_def, hcomm, hstep1_coeff, hstep2_coeff, hcoeff_vort₀] at hc0
    have hre := congrArg Complex.re hc0
    have hlin_re : (linOpSymbol ν 0 0 k₁).re = -(8 * Real.pi ^ 2 * ν) := by
      rw [re_linOpSymbol, eigenval_def, freqNormSq_def]
      simp only [k₁, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg]; ring
    have heig_lt : 8 * Real.pi ^ 2 * ν < 1 := by
      have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_le_four]
      rw [show ν = 1 / 1000 by norm_num [ν] ]; linarith
    have hpos_re : 0 < ((σ : ℂ) + ((0.5 * ξ * η : ℝ) : ℂ) *
        ((σ : ℂ) * (1 + ((2 * dt : ℝ) : ℂ) * linOpSymbol ν 0 0 k₁) - 2 * (σ : ℂ) + 1)).re := by
      simp only [add_re, mul_re, sub_re, ofReal_re, ofReal_im, one_re, mul_zero, sub_zero, zero_mul,
        Complex.re_ofNat, Complex.im_ofNat, hlin_re]
      rw [show (0.5 : ℝ) = 1 / 2 by norm_num, show dt = 1 / 100 by norm_num [dt],
        show ξ = 53 / 100 by norm_num [ξ], show η = 1 / 10 by norm_num [η] ]
      have hmul : 53 / 100000 * (σ * (8 * Real.pi ^ 2 * ν)) < 53 / 100000 * σ :=
        mul_lt_mul_of_pos_left (by nlinarith [hσ_pos, heig_lt]) (by norm_num)
      rw [show σ + 1 / 2 * (53 / 100) * (1 / 10) *
            (σ * (1 + 2 * (1 / 100) * -(8 * Real.pi ^ 2 * ν)) - 2 * σ + 1) =
          1947 / 2000 * σ - 53 / 100000 * (σ * (8 * Real.pi ^ 2 * ν)) + 53 / 2000 by ring]
      linarith [hσ_pos, hmul]
    rw [Complex.zero_re] at hre; linarith
  refine ⟨⟨by norm_num [γ], by norm_num [γ]⟩, ⟨by norm_num [p], by norm_num [p]⟩,
    ⟨by norm_num [ξ], by norm_num [ξ], by norm_num [η], by norm_num [η], by norm_num [ξ, η]⟩,
    hne_of_coeff _ (by rw [hcoeff_vort₀]; exact one_ne_zero),
    hne_of_coeff _ (by rw [hstep1_coeff]; exact Complex.ofReal_ne_zero.mpr hσ_pos.ne'), hraw1_ne,
      ?_⟩
  rw [rawFilterStep_fst_sub, rawSecondDiff_def]
  simp only [smul_zero, sub_zero]; congr 1; norm_num [ξ, η]

end StabilizedNonlinearLeapfrogAndRAW

end Papers.arxiv_2411_14617

end
