module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.CircleReal.Basic
public import PaperLib.Analysis.Sobolev.CircleReal.Operators
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Periodic Sobolev Pair Spaces for Dimer FPUT Traveling Waves

This module defines the `2π`-periodic `ℝ²`-valued Sobolev Hilbert spaces `H^s_per(ℝ²)`
(`SobolevPair s`), together with Fourier coefficient projections, continuous embeddings,
componentwise differentiation, reflection, shift operators, `C¹` parameter derivatives of the
shift family, trigonometric pair modes, and `L²` Fourier-Plancherel inner-product formulas.

## Main declarations

* `Papers.arxiv_2412_17733.SobolevPair`, `coeffPair`, `ofPairCoeffOfSummable`: product Hilbert
  space `H^s × H^s`, `ℂ²` Fourier coefficients, and spectral reconstruction.
* `Papers.arxiv_2412_17733.pairDiagCLM`, `diagLiftCLM`, `pairOffDiagCLM`: lifting
  single-component operators to `SobolevPair`.
* `Papers.arxiv_2412_17733.pairInclusion`, `pairDeriv`, `pairSecondDeriv`, `pairReflect`,
  `pairShift`, `pairShiftInclusionCLM`, `pairShiftDerivCLM`: Sobolev embeddings, differentiation,
  reflection, shifts, and `C¹` shift-parameter differentiability.
* `Papers.arxiv_2412_17733.pairConstMode`, `pairCosMode`, `pairSinMode`, `pairRealMode`:
  trigonometric pair profiles and `L²` inner-product identities.
-/

@[expose] public section

noncomputable section

open Complex Filter Real Sobolev Topology TauCeti
open scoped InnerProductSpace Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Periodic Sobolev pair carriers and lifted operators -/

/-- The real Hilbert space `H^s(AddCircle (2 * π), ℝ) × H^s(AddCircle (2 * π), ℝ)` equipped with
the `L²` product norm and inner product. -/
abbrev SobolevPair (s : ℝ) :=
  WithLp 2 (Sobolev.CircleRealSobolev s × Sobolev.CircleRealSobolev s)

section SobolevPairAPI

variable {r s t : ℝ}

/-- The `n`-th vector-valued Fourier coefficient of `φ : SobolevPair s` in `ℂ²`. -/
def coeffPair (φ : SobolevPair s) (n : ℤ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![φ.fst.coeff n, φ.snd.coeff n]

@[simp]
theorem coeffPair_zero_coord (φ : SobolevPair s) (n : ℤ) :
    coeffPair φ n 0 = φ.fst.coeff n :=
  rfl

@[simp]
theorem coeffPair_one_coord (φ : SobolevPair s) (n : ℤ) :
    coeffPair φ n 1 = φ.snd.coeff n :=
  rfl

theorem coeffPair_neg_coord (φ : SobolevPair s) (n : ℤ) (i : Fin 2) :
    coeffPair φ (-n) i = star (coeffPair φ n i) := by
  fin_cases i
  · exact φ.fst.coeff_neg_eq n
  · exact φ.snd.coeff_neg_eq n

theorem im_coeffPair_zero (φ : SobolevPair s) (i : Fin 2) :
    (coeffPair φ 0 i).im = 0 := by
  fin_cases i
  · exact φ.fst.im_coeff_zero
  · exact φ.snd.im_coeff_zero

theorem ext_coeffPair {φ ψ : SobolevPair s} (h : ∀ n : ℤ, coeffPair φ n = coeffPair ψ n) :
    φ = ψ := by
  refine WithLp.ofLp_injective 2 ?_
  ext1
  · exact CircleRealSobolev.ext_coeff fun n ↦ congrArg (fun v ↦ v 0) (h n)
  · exact CircleRealSobolev.ext_coeff fun n ↦ congrArg (fun v ↦ v 1) (h n)

@[simp]
theorem coeffPair_zero (n : ℤ) : coeffPair (0 : SobolevPair s) n = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem coeffPair_add (φ ψ : SobolevPair s) (n : ℤ) :
    coeffPair (φ + ψ) n = coeffPair φ n + coeffPair ψ n := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem coeffPair_neg_apply (φ : SobolevPair s) (n : ℤ) :
    coeffPair (-φ) n = -coeffPair φ n := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem coeffPair_sub (φ ψ : SobolevPair s) (n : ℤ) :
    coeffPair (φ - ψ) n = coeffPair φ n - coeffPair ψ n := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem coeffPair_smul (a : ℝ) (φ : SobolevPair s) (n : ℤ) :
    coeffPair (a • φ) n = a • coeffPair φ n := by
  ext i
  fin_cases i <;> simp [Complex.real_smul]

theorem norm_sq_coeffPair (φ : SobolevPair s) (n : ℤ) :
    ‖coeffPair φ n‖ ^ 2 = ‖φ.fst.coeff n‖ ^ 2 + ‖φ.snd.coeff n‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

theorem inner_coeffPair_re (φ ψ : SobolevPair s) (n : ℤ) :
    (inner ℂ (coeffPair φ n) (coeffPair ψ n)).re =
      inner ℝ (φ.fst.coeff n) (ψ.fst.coeff n) +
        inner ℝ (φ.snd.coeff n) (ψ.snd.coeff n) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Complex.add_re]
  simp [Complex.inner, RCLike.inner_apply]

/-- Parseval's identity for the real inner product on `SobolevPair s`. -/
theorem hasSum_inner (φ ψ : SobolevPair s) :
    HasSum (fun n : ℤ ↦
        CircleSobolev.weight (2 * s) n * (inner ℂ (coeffPair φ n) (coeffPair ψ n)).re)
      (inner ℝ φ ψ) := by
  rw [WithLp.prod_inner_apply]
  refine ((CircleRealSobolev.hasSum_inner φ.fst ψ.fst).add
    (CircleRealSobolev.hasSum_inner φ.snd ψ.snd)).congr_fun fun n ↦ ?_
  rw [inner_coeffPair_re]
  ring

theorem inner_eq_tsum (φ ψ : SobolevPair s) :
    inner ℝ φ ψ =
      ∑' n : ℤ, CircleSobolev.weight (2 * s) n * (inner ℂ (coeffPair φ n) (coeffPair ψ n)).re :=
  (hasSum_inner φ ψ).tsum_eq.symm

/-- Parseval's identity for the squared norm on `SobolevPair s`. -/
theorem hasSum_norm_sq (φ : SobolevPair s) :
    HasSum (fun n : ℤ ↦ CircleSobolev.weight (2 * s) n * ‖coeffPair φ n‖ ^ 2) (‖φ‖ ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  refine ((CircleRealSobolev.hasSum_norm_sq φ.fst).add
    (CircleRealSobolev.hasSum_norm_sq φ.snd)).congr_fun fun n ↦ ?_
  rw [norm_sq_coeffPair]
  ring

theorem norm_sq_eq_tsum (φ : SobolevPair s) :
    ‖φ‖ ^ 2 = ∑' n : ℤ, CircleSobolev.weight (2 * s) n * ‖coeffPair φ n‖ ^ 2 :=
  (hasSum_norm_sq φ).tsum_eq.symm

/-- Coefficientwise weighted norm bounds yield Sobolev pair norm bounds across orders. -/
theorem norm_le_of_forall_le {φ : SobolevPair s} {ψ : SobolevPair t} {C : ℝ}
    (h : ∀ n : ℤ, CircleSobolev.weight t n * ‖coeffPair ψ n‖ ≤
      C * (CircleSobolev.weight s n * ‖coeffPair φ n‖)) :
    ‖ψ‖ ≤ C * ‖φ‖ := by
  rcases lt_or_ge C 0 with hC | hC
  · have hx (n : ℤ) : CircleSobolev.weight s n * ‖coeffPair φ n‖ = 0 := by
      have h0 := (mul_nonneg (CircleSobolev.weight_nonneg t n) (norm_nonneg (coeffPair ψ n))).trans
        (h n)
      nlinarith [mul_nonneg (CircleSobolev.weight_nonneg s n) (norm_nonneg (coeffPair φ n))]
    have hy (n : ℤ) : CircleSobolev.weight t n * ‖coeffPair ψ n‖ = 0 :=
      le_antisymm (by simpa [hx n] using h n)
        (mul_nonneg (CircleSobolev.weight_nonneg t n) (norm_nonneg _))
    have hz {u : ℝ} {c : ℤ → EuclideanSpace ℂ (Fin 2)} {w : ℤ → ℝ}
        (hc : ∀ n, w n * ‖c n‖ = 0)
        (hs : HasSum (fun n ↦ (w n ^ 2) * ‖c n‖ ^ 2) (u ^ 2)) : u = 0 := by
      have h0 : HasSum (fun n ↦ (w n ^ 2) * ‖c n‖ ^ 2) 0 := by
        refine hasSum_zero.congr_fun fun n ↦ ?_
        have := congrArg (· ^ 2) (hc n)
        simpa [mul_pow] using this.symm
      exact pow_eq_zero_iff two_ne_zero |>.1 (hs.unique h0)
    have hφ0 : ‖φ‖ = 0 := hz hx (by
      refine (hasSum_norm_sq φ).congr_fun fun n ↦ ?_
      rw [two_mul, CircleSobolev.weight_add, sq])
    have hψ0 : ‖ψ‖ = 0 := hz hy (by
      refine (hasSum_norm_sq ψ).congr_fun fun n ↦ ?_
      rw [two_mul, CircleSobolev.weight_add, sq])
    simp [hφ0, hψ0]
  have hsq : ‖ψ‖ ^ 2 ≤ (C * ‖φ‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun n ↦ ?_) (hasSum_norm_sq ψ) ((hasSum_norm_sq φ).mul_left (C ^ 2))
    have hw : ∀ r : ℝ, CircleSobolev.weight (2 * r) n = CircleSobolev.weight r n ^ 2 := fun r ↦ by
      rw [two_mul, CircleSobolev.weight_add, sq]
    rw [hw t, hw s]
    have hpt := pow_le_pow_left₀
      (mul_nonneg (CircleSobolev.weight_nonneg t n) (norm_nonneg _)) (h n) 2
    linarith [hpt]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) two_ne_zero).1 hsq

/-- Construct a `SobolevPair s` from conjugate-symmetric `ℂ²`-valued Fourier coefficients with
summable weighted `ℓ²` energy. -/
def ofPairCoeffOfSummable (c : ℤ → EuclideanSpace ℂ (Fin 2))
    (hc_neg : ∀ n : ℤ, ∀ i : Fin 2, c (-n) i = star (c n i))
    (hc_sum : Summable fun n : ℤ ↦ (CircleSobolev.weight s n * ‖c n‖) ^ 2) :
    SobolevPair s :=
  have hcoord (i : Fin 2) :
      Summable fun n : ℤ ↦ (CircleSobolev.weight s n * ‖c n i‖) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hc_sum
    have hsum : ‖c n‖ ^ 2 = ‖c n 0‖ ^ 2 + ‖c n 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hci : ‖c n i‖ ^ 2 ≤ ‖c n‖ ^ 2 := by fin_cases i <;> simp [hsum]
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left hci (sq_nonneg _)
  WithLp.toLp 2
    (CircleRealSobolev.ofRealCoeffOfSummable (fun n ↦ c n 0) (fun n ↦ hc_neg n 0) (hcoord 0),
     CircleRealSobolev.ofRealCoeffOfSummable (fun n ↦ c n 1) (fun n ↦ hc_neg n 1) (hcoord 1))

@[simp]
theorem coeffPair_ofPairCoeffOfSummable (c : ℤ → EuclideanSpace ℂ (Fin 2))
    (hc_neg : ∀ n : ℤ, ∀ i : Fin 2, c (-n) i = star (c n i))
    (hc_sum : Summable fun n : ℤ ↦ (CircleSobolev.weight s n * ‖c n‖) ^ 2) (n : ℤ) :
    coeffPair (ofPairCoeffOfSummable c hc_neg hc_sum) n = c n := by
  ext i; fin_cases i <;> rfl

/-- Lift a pair of bounded linear operators on `CircleRealSobolev` to `SobolevPair`. -/
def pairDiagCLM (T₁ T₂ : CircleRealSobolev s →L[ℝ] CircleRealSobolev t) :
    SobolevPair s →L[ℝ] SobolevPair t :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((T₁.prodMap T₂).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)

theorem pairDiagCLM_apply (T₁ T₂ : CircleRealSobolev s →L[ℝ] CircleRealSobolev t)
    (φ : SobolevPair s) :
    pairDiagCLM T₁ T₂ φ = WithLp.toLp 2 (T₁ φ.fst, T₂ φ.snd) :=
  rfl

@[simp]
theorem coeffPair_pairDiagCLM (T₁ T₂ : CircleRealSobolev s →L[ℝ] CircleRealSobolev t)
    (φ : SobolevPair s) (n : ℤ) :
    coeffPair (pairDiagCLM T₁ T₂ φ) n = WithLp.toLp 2 ![(T₁ φ.fst).coeff n, (T₂ φ.snd).coeff n] :=
  rfl

theorem norm_pairDiagCLM_apply_le (T₁ T₂ : CircleRealSobolev s →L[ℝ] CircleRealSobolev t)
    (φ : SobolevPair s) :
    ‖pairDiagCLM T₁ T₂ φ‖ ≤ max ‖T₁‖ ‖T₂‖ * ‖φ‖ := by
  have hm : 0 ≤ max ‖T₁‖ ‖T₂‖ := le_max_of_le_left (norm_nonneg T₁)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hm (norm_nonneg φ)) two_ne_zero).1 ?_
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [pairDiagCLM_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  have h1 : ‖T₁ φ.fst‖ ^ 2 ≤ max ‖T₁‖ ‖T₂‖ ^ 2 * ‖φ.fst‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((T₁.le_opNorm φ.fst).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) 2
  have h2 : ‖T₂ φ.snd‖ ^ 2 ≤ max ‖T₁‖ ‖T₂‖ ^ 2 * ‖φ.snd‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((T₂.le_opNorm φ.snd).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2
  linarith

theorem opNorm_pairDiagCLM_le (T₁ T₂ : CircleRealSobolev s →L[ℝ] CircleRealSobolev t) :
    ‖pairDiagCLM T₁ T₂‖ ≤ max ‖T₁‖ ‖T₂‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg T₁))
    (norm_pairDiagCLM_apply_le T₁ T₂)

/-- Continuous real-linear map sending `T : H^s →L[ℝ] H^t` to `(φ₁, φ₂) ↦ (T φ₁, T φ₂)`. -/
def diagLiftCLM :
    (CircleRealSobolev s →L[ℝ] CircleRealSobolev t) →L[ℝ] (SobolevPair s →L[ℝ] SobolevPair t) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ pairDiagCLM T T
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [pairDiagCLM_apply, ← WithLp.toLp_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [pairDiagCLM_apply, ← WithLp.toLp_smul] }
    1 fun T ↦ by rw [one_mul]; exact (opNorm_pairDiagCLM_le T T).trans_eq (max_self ‖T‖)

theorem diagLiftCLM_apply (T : CircleRealSobolev s →L[ℝ] CircleRealSobolev t) (φ : SobolevPair s) :
    diagLiftCLM T φ = WithLp.toLp 2 (T φ.fst, T φ.snd) :=
  rfl

private theorem opNorm_diagLiftCLM_le :
    ‖(diagLiftCLM : (CircleRealSobolev s →L[ℝ] CircleRealSobolev t) →L[ℝ] _)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Lift an off-diagonal pair `(φ₁, φ₂) ↦ (T₁ φ₂, T₂ φ₁)` to `SobolevPair`. -/
def pairOffDiagCLM (T₁ T₂ : CircleRealSobolev s →L[ℝ] CircleRealSobolev t) :
    SobolevPair s →L[ℝ] SobolevPair t :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((T₁.comp (ContinuousLinearMap.snd ℝ _ _)).prod
      (T₂.comp (ContinuousLinearMap.fst ℝ _ _))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)

theorem pairOffDiagCLM_apply (T₁ T₂ : CircleRealSobolev s →L[ℝ] CircleRealSobolev t)
    (φ : SobolevPair s) :
    pairOffDiagCLM T₁ T₂ φ = WithLp.toLp 2 (T₁ φ.snd, T₂ φ.fst) :=
  rfl

@[simp]
theorem coeffPair_pairOffDiagCLM (T₁ T₂ : CircleRealSobolev s →L[ℝ] CircleRealSobolev t)
    (φ : SobolevPair s) (n : ℤ) :
    coeffPair (pairOffDiagCLM T₁ T₂ φ) n =
      WithLp.toLp 2 ![(T₁ φ.snd).coeff n, (T₂ φ.fst).coeff n] :=
  rfl

/-- Continuous inclusion `SobolevPair s →L[ℝ] SobolevPair t` for `t ≤ s`. -/
def pairInclusion (h : t ≤ s) : SobolevPair s →L[ℝ] SobolevPair t :=
  diagLiftCLM (CircleRealSobolev.inclusion h)

theorem pairInclusion_apply (h : t ≤ s) (φ : SobolevPair s) :
    pairInclusion h φ =
      WithLp.toLp 2 (CircleRealSobolev.inclusion h φ.fst, CircleRealSobolev.inclusion h φ.snd) :=
  rfl

@[simp]
theorem coeffPair_pairInclusion (h : t ≤ s) (φ : SobolevPair s) (n : ℤ) :
    coeffPair (pairInclusion h φ) n = coeffPair φ n := by
  ext i; fin_cases i <;> simp [pairInclusion_apply]

theorem norm_pairInclusion_le (h : t ≤ s) (φ : SobolevPair s) :
    ‖pairInclusion h φ‖ ≤ ‖φ‖ :=
  (one_mul ‖φ‖) ▸ norm_le_of_forall_le fun n ↦ by
    rw [one_mul, coeffPair_pairInclusion]
    exact mul_le_mul_of_nonneg_right (CircleSobolev.weight_le_weight h n) (norm_nonneg _)

@[simp]
theorem pairInclusion_refl (φ : SobolevPair s) : pairInclusion le_rfl φ = φ :=
  ext_coeffPair fun n ↦ coeffPair_pairInclusion le_rfl φ n

@[simp]
theorem pairInclusion_pairInclusion (h₁ : r ≤ t) (h₂ : t ≤ s) (φ : SobolevPair s) :
    pairInclusion h₁ (pairInclusion h₂ φ) = pairInclusion (h₁.trans h₂) φ :=
  ext_coeffPair fun n ↦ by simp

theorem pairInclusion_injective (h : t ≤ s) :
    Function.Injective (pairInclusion h : SobolevPair s → SobolevPair t) :=
  fun _ _ huv ↦ ext_coeffPair fun n ↦ by
    have h' := congrArg (fun ψ : SobolevPair t ↦ coeffPair ψ n) huv
    simpa only [coeffPair_pairInclusion] using h'

/-- Componentwise differentiation `SobolevPair t →L[ℝ] SobolevPair s` for `s + 1 ≤ t`. -/
def pairDeriv (h : s + 1 ≤ t) : SobolevPair t →L[ℝ] SobolevPair s :=
  diagLiftCLM (CircleRealSobolev.derivative h)

theorem pairDeriv_apply (h : s + 1 ≤ t) (φ : SobolevPair t) :
    pairDeriv h φ =
      WithLp.toLp 2 (CircleRealSobolev.derivative h φ.fst,
        CircleRealSobolev.derivative h φ.snd) :=
  rfl

@[simp]
theorem coeffPair_pairDeriv (h : s + 1 ≤ t) (φ : SobolevPair t) (n : ℤ) :
    coeffPair (pairDeriv h φ) n = (I * n : ℂ) • coeffPair φ n := by
  ext i; fin_cases i
  · exact CircleRealSobolev.coeff_derivative h φ.fst n
  · exact CircleRealSobolev.coeff_derivative h φ.snd n

theorem norm_pairDeriv_le (h : s + 1 ≤ t) (φ : SobolevPair t) : ‖pairDeriv h φ‖ ≤ ‖φ‖ := by
  refine (norm_pairDiagCLM_apply_le _ _ φ).trans ?_
  have h1 : ‖(CircleRealSobolev.derivative h : CircleRealSobolev t →L[ℝ] _)‖ ≤ 1 :=
    CircleRealSobolev.opNorm_derivative_le h
  simpa using mul_le_mul_of_nonneg_right (max_le h1 h1) (norm_nonneg φ)

theorem inner_pairDeriv_eq_neg (h : s + 1 ≤ t) (h' : s ≤ t) (φ ψ : SobolevPair t) :
    inner ℝ (pairDeriv h φ) (pairInclusion h' ψ) =
      -inner ℝ (pairInclusion h' φ) (pairDeriv h ψ) := by
  simp only [WithLp.prod_inner_apply, pairDeriv_apply, pairInclusion_apply,
    CircleRealSobolev.inner_derivative_eq_neg h h']
  ring

theorem inner_pairDeriv_self_eq_zero (h : s + 1 ≤ t) (h' : s ≤ t) (φ : SobolevPair t) :
    inner ℝ (pairDeriv h φ) (pairInclusion h' φ) = 0 := by
  have h1 := inner_pairDeriv_eq_neg h h' φ φ
  rw [real_inner_comm (pairDeriv h φ) (pairInclusion h' φ)] at h1
  linarith

@[simp]
theorem pairDeriv_pairInclusion {u : ℝ} (h : s + 1 ≤ t) (htu : t ≤ u) (φ : SobolevPair u) :
    pairDeriv h (pairInclusion htu φ) = pairDeriv (h.trans htu) φ :=
  ext_coeffPair fun n ↦ by simp

@[simp]
theorem pairInclusion_pairDeriv (hrs : r ≤ s) (h : s + 1 ≤ t) (φ : SobolevPair t) :
    pairInclusion hrs (pairDeriv h φ) = pairDeriv (by linarith) φ :=
  ext_coeffPair fun n ↦ by simp

/-- Second-order componentwise differentiation `SobolevPair t →L[ℝ] SobolevPair s` for
`s + 2 ≤ t`. -/
def pairSecondDeriv (h : s + 2 ≤ t) : SobolevPair t →L[ℝ] SobolevPair s :=
  (pairDeriv (show s + 1 ≤ s + 1 by linarith)).comp
    (pairDeriv (show (s + 1) + 1 ≤ t by linarith))

theorem pairSecondDeriv_def (h : s + 2 ≤ t) :
    pairSecondDeriv h =
      (pairDeriv (show s + 1 ≤ s + 1 by linarith)).comp
        (pairDeriv (show (s + 1) + 1 ≤ t by linarith)) :=
  rfl

@[simp]
theorem pairSecondDeriv_fst (h : s + 2 ≤ t) (φ : SobolevPair t) :
    (pairSecondDeriv h φ).fst =
      CircleRealSobolev.derivative (show s + 1 ≤ s + 1 by linarith)
        (CircleRealSobolev.derivative (show (s + 1) + 1 ≤ t by linarith) φ.fst) :=
  rfl

@[simp]
theorem pairSecondDeriv_snd (h : s + 2 ≤ t) (φ : SobolevPair t) :
    (pairSecondDeriv h φ).snd =
      CircleRealSobolev.derivative (show s + 1 ≤ s + 1 by linarith)
        (CircleRealSobolev.derivative (show (s + 1) + 1 ≤ t by linarith) φ.snd) :=
  rfl

@[simp]
theorem coeffPair_pairSecondDeriv (h : s + 2 ≤ t) (φ : SobolevPair t) (n : ℤ) :
    coeffPair (pairSecondDeriv h φ) n = -((n : ℂ) ^ 2) • coeffPair φ n := by
  ext i
  rw [pairSecondDeriv, ContinuousLinearMap.comp_apply, coeffPair_pairDeriv, coeffPair_pairDeriv]
  simp only [PiLp.smul_apply, smul_eq_mul]
  linear_combination (n : ℂ) ^ 2 * coeffPair φ n i * Complex.I_sq

/-- Componentwise reflection `φ(x) ↦ φ(-x)` as a linear isometric equivalence on `SobolevPair s`. -/
def pairReflect : SobolevPair s ≃ₗᵢ[ℝ] SobolevPair s :=
  LinearIsometryEquiv.withLpProdCongr 2 CircleRealSobolev.reflect CircleRealSobolev.reflect

theorem pairReflect_apply (φ : SobolevPair s) :
    pairReflect φ =
      WithLp.toLp 2 (CircleRealSobolev.reflect φ.fst, CircleRealSobolev.reflect φ.snd) :=
  rfl

@[simp]
theorem coeffPair_pairReflect (φ : SobolevPair s) (n : ℤ) :
    coeffPair (pairReflect φ) n = coeffPair φ (-n) := by
  ext i; fin_cases i
  · exact CircleRealSobolev.coeff_reflect φ.fst n
  · exact CircleRealSobolev.coeff_reflect φ.snd n

@[simp]
theorem pairReflect_pairReflect (φ : SobolevPair s) : pairReflect (pairReflect φ) = φ :=
  ext_coeffPair fun n ↦ by simp

theorem inner_pairReflect (φ ψ : SobolevPair s) :
    inner ℝ (pairReflect φ) (pairReflect ψ) = inner ℝ φ ψ :=
  pairReflect.inner_map_map φ ψ

theorem inner_pairReflect_left (φ ψ : SobolevPair s) :
    inner ℝ (pairReflect φ) ψ = inner ℝ φ (pairReflect ψ) := by
  calc
    inner ℝ (pairReflect φ) ψ = inner ℝ (pairReflect (pairReflect φ)) (pairReflect ψ) :=
      (inner_pairReflect (pairReflect φ) ψ).symm
    _ = inner ℝ φ (pairReflect ψ) := by rw [pairReflect_pairReflect]

/-- Componentwise shift `φ(x) ↦ φ(x + θ)` as a linear isometric equivalence on `SobolevPair s`. -/
def pairShift (θ : ℝ) : SobolevPair s ≃ₗᵢ[ℝ] SobolevPair s :=
  LinearIsometryEquiv.withLpProdCongr 2 (CircleRealSobolev.shift θ) (CircleRealSobolev.shift θ)

theorem pairShift_apply (θ : ℝ) (φ : SobolevPair s) :
    pairShift θ φ =
      WithLp.toLp 2 (CircleRealSobolev.shift θ φ.fst, CircleRealSobolev.shift θ φ.snd) :=
  rfl

@[simp]
theorem coeffPair_pairShift (θ : ℝ) (φ : SobolevPair s) (n : ℤ) :
    coeffPair (pairShift θ φ) n = Complex.exp (I * n * θ) • coeffPair φ n := by
  ext i; fin_cases i
  · exact CircleRealSobolev.coeff_shift θ φ.fst n
  · exact CircleRealSobolev.coeff_shift θ φ.snd n

@[simp]
theorem pairShift_zero (φ : SobolevPair s) : pairShift 0 φ = φ :=
  ext_coeffPair fun n ↦ by simp

theorem pairShift_add (θ₁ θ₂ : ℝ) (φ : SobolevPair s) :
    pairShift (θ₁ + θ₂) φ = pairShift θ₁ (pairShift θ₂ φ) :=
  ext_coeffPair fun n ↦ by
    simp [Complex.ofReal_add, mul_add, Complex.exp_add, smul_smul]

@[simp]
theorem pairShift_symm (θ : ℝ) : (pairShift (s := s) θ).symm = pairShift (-θ) :=
  LinearIsometryEquiv.ext fun φ ↦ ext_coeffPair fun n ↦ by
    change coeffPair (pairShift (-θ) φ) n = coeffPair (pairShift (-θ) φ) n; rfl

theorem inner_pairShift (θ : ℝ) (φ ψ : SobolevPair s) :
    inner ℝ (pairShift θ φ) ψ = inner ℝ φ (pairShift (-θ) ψ) := by
  calc
    inner ℝ (pairShift θ φ) ψ = inner ℝ (pairShift θ φ) (pairShift θ (pairShift (-θ) ψ)) := by
      rw [← pairShift_add, add_neg_cancel, pairShift_zero]
    _ = inner ℝ φ (pairShift (-θ) ψ) := (pairShift θ).inner_map_map φ (pairShift (-θ) ψ)

theorem inner_pairShift_pairShift (θ : ℝ) (φ ψ : SobolevPair s) :
    inner ℝ (pairShift θ φ) (pairShift θ ψ) = inner ℝ φ ψ :=
  (pairShift θ).inner_map_map φ ψ

@[simp]
theorem pairInclusion_pairShift (h : t ≤ s) (θ : ℝ) (φ : SobolevPair s) :
    pairInclusion h (pairShift θ φ) = pairShift θ (pairInclusion h φ) :=
  ext_coeffPair fun n ↦ by simp

@[simp]
theorem pairDeriv_pairShift (h : s + 1 ≤ t) (θ : ℝ) (φ : SobolevPair t) :
    pairDeriv h (pairShift θ φ) = pairShift θ (pairDeriv h φ) :=
  ext_coeffPair fun n ↦ by
    simp only [coeffPair_pairDeriv, coeffPair_pairShift, smul_smul]; congr 1; ring

theorem pairShift_pairReflect (θ : ℝ) (φ : SobolevPair s) :
    pairShift θ (pairReflect φ) = pairReflect (pairShift (-θ) φ) :=
  ext_coeffPair fun n ↦ by
    simp only [coeffPair_pairShift, coeffPair_pairReflect, Int.cast_neg, Complex.ofReal_neg]
    congr 2; ring

/-- The shifted Sobolev pair inclusion `S^θ ∘ ι : SobolevPair s →L[ℝ] SobolevPair r`. -/
def pairShiftInclusionCLM (h : r ≤ s) (θ : ℝ) : SobolevPair s →L[ℝ] SobolevPair r :=
  diagLiftCLM (CircleRealSobolev.shiftInclusionCLM h θ)

theorem pairShiftInclusionCLM_apply (h : r ≤ s) (θ : ℝ) (φ : SobolevPair s) :
    pairShiftInclusionCLM h θ φ = pairShift θ (pairInclusion h φ) :=
  rfl

@[simp]
theorem coeffPair_pairShiftInclusionCLM (h : r ≤ s) (θ : ℝ) (φ : SobolevPair s) (n : ℤ) :
    coeffPair (pairShiftInclusionCLM h θ φ) n = Complex.exp (I * n * θ) • coeffPair φ n := by
  change coeffPair (pairShift θ (pairInclusion h φ)) n = _
  simp

theorem opNorm_pairShiftInclusionCLM_le (h : r ≤ s) (θ : ℝ) :
    ‖pairShiftInclusionCLM h θ‖ ≤ 1 :=
  (diagLiftCLM.le_opNorm _).trans
    ((mul_le_mul opNorm_diagLiftCLM_le (CircleRealSobolev.opNorm_shiftInclusionCLM_le h θ)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem norm_pairShiftInclusionCLM_sub_le (h : r + 1 ≤ s) (θ₁ θ₂ : ℝ) :
    ‖pairShiftInclusionCLM (by linarith : r ≤ s) θ₁ -
        pairShiftInclusionCLM (by linarith) θ₂‖ ≤ |θ₁ - θ₂| := by
  have heq :
      pairShiftInclusionCLM (by linarith : r ≤ s) θ₁ -
          pairShiftInclusionCLM (by linarith : r ≤ s) θ₂ =
        diagLiftCLM (CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ s) θ₁ -
          CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ s) θ₂) :=
    (map_sub diagLiftCLM _ _).symm
  rw [heq]
  exact (diagLiftCLM.le_opNorm _).trans
    ((mul_le_mul opNorm_diagLiftCLM_le (CircleRealSobolev.norm_shiftInclusionCLM_sub_le h θ₁ θ₂)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- The shifted Sobolev pair derivative `S^θ ∘ ∂ : SobolevPair s →L[ℝ] SobolevPair r`. -/
def pairShiftDerivCLM (h : r + 1 ≤ s) (θ : ℝ) : SobolevPair s →L[ℝ] SobolevPair r :=
  diagLiftCLM (CircleRealSobolev.shiftDerivCLM h θ)

theorem pairShiftDerivCLM_apply (h : r + 1 ≤ s) (θ : ℝ) (φ : SobolevPair s) :
    pairShiftDerivCLM h θ φ = pairShift θ (pairDeriv h φ) :=
  rfl

@[simp]
theorem coeffPair_pairShiftDerivCLM (h : r + 1 ≤ s) (θ : ℝ) (φ : SobolevPair s) (n : ℤ) :
    coeffPair (pairShiftDerivCLM h θ φ) n =
      (Complex.exp (I * n * θ) * (I * n)) • coeffPair φ n := by
  change coeffPair (pairShift θ (pairDeriv h φ)) n = _
  simp [smul_smul]

theorem hasDerivAt_pairShiftInclusionCLM (h : r + 2 ≤ s) (θ : ℝ) :
    HasDerivAt (fun ω ↦ pairShiftInclusionCLM (by linarith : r ≤ s) ω)
      (pairShiftDerivCLM (by linarith : r + 1 ≤ s) θ) θ :=
  diagLiftCLM.hasFDerivAt.comp_hasDerivAt θ (CircleRealSobolev.hasDerivAt_shiftInclusionCLM h θ)

theorem hasDerivAt_pairShiftInclusionCLM_apply (h : r + 1 ≤ s) (θ : ℝ) (φ : SobolevPair s) :
    HasDerivAt (fun ω ↦ pairShiftInclusionCLM (by linarith : r ≤ s) ω φ)
      (pairShiftDerivCLM h θ φ) θ := by
  let E := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (CircleRealSobolev r) (CircleRealSobolev r)).symm.toContinuousLinearMap
  have h1 := CircleRealSobolev.hasDerivAt_shiftInclusionCLM_apply h θ φ.fst
  have h2 := CircleRealSobolev.hasDerivAt_shiftInclusionCLM_apply h θ φ.snd
  exact (E.hasFDerivAt.comp_hasDerivAt θ (h1.prodMk h2)).congr_deriv rfl

theorem opNorm_pairShiftDerivCLM_le (h : r + 1 ≤ s) (θ : ℝ) : ‖pairShiftDerivCLM h θ‖ ≤ 1 :=
  (diagLiftCLM.le_opNorm _).trans
    ((mul_le_mul opNorm_diagLiftCLM_le (CircleRealSobolev.opNorm_shiftDerivCLM_le h θ)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem norm_pairShiftDerivCLM_sub_le (h : r + 2 ≤ s) (θ₁ θ₂ : ℝ) :
    ‖pairShiftDerivCLM (by linarith : r + 1 ≤ s) θ₁ -
        pairShiftDerivCLM (by linarith) θ₂‖ ≤ |θ₁ - θ₂| := by
  have heq :
      pairShiftDerivCLM (by linarith : r + 1 ≤ s) θ₁ -
          pairShiftDerivCLM (by linarith : r + 1 ≤ s) θ₂ =
        diagLiftCLM (CircleRealSobolev.shiftDerivCLM (by linarith : r + 1 ≤ s) θ₁ -
          CircleRealSobolev.shiftDerivCLM (by linarith : r + 1 ≤ s) θ₂) :=
    (map_sub diagLiftCLM _ _).symm
  rw [heq]
  exact (diagLiftCLM.le_opNorm _).trans
    ((mul_le_mul opNorm_diagLiftCLM_le (CircleRealSobolev.norm_shiftDerivCLM_sub_le h θ₁ θ₂)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem contDiff_pairShiftInclusionCLM (h : r + 2 ≤ s) :
    ContDiff ℝ 1 (fun ω ↦ pairShiftInclusionCLM (by linarith : r ≤ s) ω) :=
  diagLiftCLM.contDiff.comp (CircleRealSobolev.contDiff_shiftInclusionCLM h)

/-- Constant pair `(v₁, v₂)` in `SobolevPair s`. -/
def pairConstMode (v₁ v₂ : ℝ) : SobolevPair s :=
  WithLp.toLp 2 (CircleRealSobolev.constMode v₁, CircleRealSobolev.constMode v₂)

theorem pairConstMode_def (v₁ v₂ : ℝ) :
    pairConstMode (s := s) v₁ v₂ =
      WithLp.toLp 2 (CircleRealSobolev.constMode v₁, CircleRealSobolev.constMode v₂) :=
  rfl

@[simp]
theorem pairConstMode_fst (v₁ v₂ : ℝ) :
    (pairConstMode (s := s) v₁ v₂).fst = CircleRealSobolev.constMode v₁ :=
  rfl

@[simp]
theorem pairConstMode_snd (v₁ v₂ : ℝ) :
    (pairConstMode (s := s) v₁ v₂).snd = CircleRealSobolev.constMode v₂ :=
  rfl

@[simp]
theorem pairConstMode_zero : pairConstMode (s := s) 0 0 = 0 := by
  refine WithLp.ofLp_injective 2 ?_
  ext1 <;> simp [pairConstMode_def]

/-- Cosine pair `(v₁ cos (k x), v₂ cos (k x))` in `SobolevPair s`. -/
def pairCosMode (k : ℤ) (v₁ v₂ : ℝ) : SobolevPair s :=
  WithLp.toLp 2 (CircleRealSobolev.cosMode k v₁, CircleRealSobolev.cosMode k v₂)

theorem pairCosMode_def (k : ℤ) (v₁ v₂ : ℝ) :
    pairCosMode (s := s) k v₁ v₂ =
      WithLp.toLp 2 (CircleRealSobolev.cosMode k v₁, CircleRealSobolev.cosMode k v₂) :=
  rfl

/-- Sine pair `(v₁ sin (k x), v₂ sin (k x))` in `SobolevPair s`. -/
def pairSinMode (k : ℤ) (v₁ v₂ : ℝ) : SobolevPair s :=
  WithLp.toLp 2 (CircleRealSobolev.sinMode k v₁, CircleRealSobolev.sinMode k v₂)

theorem pairSinMode_def (k : ℤ) (v₁ v₂ : ℝ) :
    pairSinMode (s := s) k v₁ v₂ =
      WithLp.toLp 2 (CircleRealSobolev.sinMode k v₁, CircleRealSobolev.sinMode k v₂) :=
  rfl

/-- Real trigonometric pair mode `2 Re(e^{i k x} (z₁, z₂))` in `SobolevPair s`. -/
def pairRealMode (k : ℤ) (z₁ z₂ : ℂ) : SobolevPair s :=
  pairCosMode k (2 * z₁.re) (2 * z₂.re) - pairSinMode k (2 * z₁.im) (2 * z₂.im)

theorem pairRealMode_def (k : ℤ) (z₁ z₂ : ℂ) :
    pairRealMode (s := s) k z₁ z₂ =
      pairCosMode k (2 * z₁.re) (2 * z₂.re) - pairSinMode k (2 * z₁.im) (2 * z₂.im) :=
  rfl

@[simp]
theorem coeffPair_pairConstMode (v₁ v₂ : ℝ) (n : ℤ) :
    coeffPair (pairConstMode (s := s) v₁ v₂) n =
      (WithLp.toLp 2 ![(Pi.single 0 (v₁ : ℂ) : ℤ → ℂ) n,
        (Pi.single 0 (v₂ : ℂ) : ℤ → ℂ) n] : EuclideanSpace ℂ (Fin 2)) := by
  ext i; fin_cases i <;> simp [pairConstMode]

@[simp]
theorem coeffPair_pairRealMode_self {k : ℤ} (hk : k ≠ 0) (z₁ z₂ : ℂ) :
    coeffPair (pairRealMode (s := s) k z₁ z₂) k = WithLp.toLp 2 ![z₁, z₂] := by
  have hne : k ≠ -k := fun h ↦ hk (by omega)
  ext i; fin_cases i
  · suffices (coeffPair (pairRealMode (s := s) k z₁ z₂) k) 0 = z₁ by simpa using this
    apply Complex.ext
    · simp [pairRealMode, pairCosMode, pairSinMode, hne]
    · simp [pairRealMode, pairCosMode, pairSinMode, hne]; ring
  · suffices (coeffPair (pairRealMode (s := s) k z₁ z₂) k) 1 = z₂ by simpa using this
    apply Complex.ext
    · simp [pairRealMode, pairCosMode, pairSinMode, hne]
    · simp [pairRealMode, pairCosMode, pairSinMode, hne]; ring

@[simp]
theorem coeffPair_pairRealMode_neg {k : ℤ} (hk : k ≠ 0) (z₁ z₂ : ℂ) :
    coeffPair (pairRealMode (s := s) k z₁ z₂) (-k) = WithLp.toLp 2 ![star z₁, star z₂] := by
  ext i; rw [coeffPair_neg_coord, coeffPair_pairRealMode_self hk z₁ z₂]; fin_cases i <;> simp

@[simp]
theorem coeffPair_pairRealMode_of_ne {k n : ℤ} (h1 : n ≠ k) (h2 : n ≠ -k) (z₁ z₂ : ℂ) :
    coeffPair (pairRealMode (s := s) k z₁ z₂) n = 0 := by
  ext i; fin_cases i <;> simp [pairRealMode, pairCosMode, pairSinMode, h1, h2]

@[simp]
theorem pairInclusion_pairConstMode (h : t ≤ s) (v₁ v₂ : ℝ) :
    pairInclusion h (pairConstMode v₁ v₂) = pairConstMode v₁ v₂ :=
  ext_coeffPair fun n ↦ by simp only [coeffPair_pairInclusion, coeffPair_pairConstMode]

@[simp]
theorem pairInclusion_pairRealMode (h : t ≤ s) (k : ℤ) (z₁ z₂ : ℂ) :
    pairInclusion h (pairRealMode k z₁ z₂) = pairRealMode k z₁ z₂ :=
  ext_coeffPair fun n ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · ext i; fin_cases i <;> simp [pairRealMode, pairCosMode, pairSinMode]
    · by_cases h1 : n = k
      · subst h1; simp [hk]
      · by_cases h2 : n = -k
        · subst h2; simp [hk]
        · simp [h1, h2]

theorem inner_pairConstMode_right (φ : SobolevPair 0) (v₁ v₂ : ℝ) :
    inner ℝ φ (pairConstMode v₁ v₂) =
      (coeffPair φ 0 0).re * v₁ + (coeffPair φ 0 1).re * v₂ := by
  rw [inner_eq_tsum, tsum_eq_single (0 : ℤ)]
  · simp [mul_zero, CircleSobolev.weight_zero_left, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, Complex.mul_re]
    ring
  · intro n hn
    simp [PiLp.inner_apply, Fin.sum_univ_two, coeffPair_pairConstMode, hn]

theorem inner_pairRealMode_right (φ : SobolevPair 0) {k : ℤ} (hk : k ≠ 0) (z₁ z₂ : ℂ) :
    inner ℝ φ (pairRealMode k z₁ z₂) =
      2 * (coeffPair φ k 0 * star z₁ + coeffPair φ k 1 * star z₂).re := by
  have hne : k ≠ -k := fun h ↦ hk (by omega)
  rw [inner_eq_tsum, tsum_eq_sum (s := ({k, -k} : Finset ℤ))]
  · rw [Finset.sum_pair hne]
    simp only [mul_zero, CircleSobolev.weight_zero_left, one_mul, PiLp.inner_apply,
      Fin.sum_univ_two, coeffPair_pairRealMode_self hk, coeffPair_pairRealMode_neg hk,
      Matrix.cons_val_zero, Matrix.cons_val_one, coeffPair_neg_coord]
    simp only [RCLike.inner_apply, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [coeffPair_pairRealMode_of_ne hn.1 hn.2]

theorem inner_pairConstMode_pairConstMode (v₁ v₂ w₁ w₂ : ℝ) :
    inner ℝ (pairConstMode (s := 0) v₁ v₂) (pairConstMode w₁ w₂) = v₁ * w₁ + v₂ * w₂ := by
  rw [inner_pairConstMode_right]
  simp

theorem inner_pairConstMode_pairRealMode (v₁ v₂ : ℝ) {k : ℤ} (hk : k ≠ 0) (z₁ z₂ : ℂ) :
    inner ℝ (pairConstMode (s := 0) v₁ v₂) (pairRealMode k z₁ z₂) = 0 := by
  rw [inner_pairRealMode_right _ hk]
  simp [hk]

theorem inner_pairRealMode_pairRealMode {k : ℤ} (hk : k ≠ 0) (z₁ z₂ w₁ w₂ : ℂ) :
    inner ℝ (pairRealMode (s := 0) k z₁ z₂) (pairRealMode k w₁ w₂) =
      2 * (z₁ * star w₁ + z₂ * star w₂).re := by
  rw [inner_pairRealMode_right _ hk]
  simp [hk]

theorem inner_pairRealMode_pairRealMode_of_ne {k l : ℤ} (hk : k ≠ 0)
    (h1 : k ≠ l) (h2 : k ≠ -l) (z₁ z₂ w₁ w₂ : ℂ) :
    inner ℝ (pairRealMode (s := 0) k z₁ z₂) (pairRealMode l w₁ w₂) = 0 := by
  rcases eq_or_ne l 0 with rfl | hl
  · have h := inner_pairRealMode_right (pairRealMode (s := 0) 0 w₁ w₂) hk z₁ z₂
    rw [real_inner_comm]
    simpa [pairRealMode, pairCosMode, pairSinMode, hk, Ne.symm hk] using h
  · rw [inner_pairRealMode_right _ hl]
    simp [coeffPair_pairRealMode_of_ne (Ne.symm h1) (fun heq ↦ h2 (by linarith))]

end SobolevPairAPI

end Papers.arxiv_2412_17733
