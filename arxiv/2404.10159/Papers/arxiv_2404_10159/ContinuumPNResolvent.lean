module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.SphericalHarmonics
public import PaperLib.Analysis.NonlinearKineticDecoupling.VlasovGevrey
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Continuum $P_N$ Fourier Calculus and Shift Resolvent on $\mathbb{T}^3$

Formalizes the toroidal $L^2$ Fourier calculus and shifted hyperbolic resolvent
$(\mathbf{A} \cdot \nabla + \mu \mathbf{I})^{-1}$ on $\mathbb{T}^3$ needed for Theorem 2.1
(`th:Pn_wellposed`, `prelim.tex:336-338`) of `arXiv:2404.10159v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Toroidal $C^1$ Tests, $P_N$ $L^2$ Space, and Real/Complex Bridge**: `IsPeriodicC1`,
   `isPeriodicC1_re_mFourier`, `isPeriodicC1_im_mFourier`, `pnModeVec`, `PNL2`,
   `IsWeakPeriodicFluxDiv`, and the $L^2$ bridge `ofRealLp`, `reLp`, `mFourierCoeff_real`.
2. **Fourier Symbol Matrix & Weak Flux-Divergence Equivalence**: `fluxSymbolMat`, its
   Hermitian and conjugation symmetry, `mFourierCoeff_ofReal_torusFDeriv`,
   `isWeakPeriodicFluxDiv_iff_mFourierCoeff`, and `isWeakPeriodicFluxDiv_unique`.
3. **Mode-by-Mode Resolvent**: coercivity and invertibility of `shiftedHermitian μ H`,
   operator norm bounds for `(μ I + i H)⁻¹` and `(i H) (μ I + i H)⁻¹`, the linear resolvent
   `fluxResolvent` with contraction bound `‖fluxResolvent N hμ h‖ ≤ μ⁻¹ * ‖h‖`, and
   `fluxResolvent_unique`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped Real ComplexConjugate Matrix

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 1: Toroidal $C^1$ Tests, $P_N$ $L^2$ Space, and Real/Complex Bridge -/

/-- A scalar periodic function $\varphi : \mathbb{T}^3 \to \mathbb{R}$ is $C^1$ on the
3-torus if it is continuous, its local Euclidean lift at every point is differentiable at `0`,
and each directional derivative $\partial_{x_i} \varphi$ is continuous. -/
def IsPeriodicC1 (φ : T3 → ℝ) : Prop :=
  Continuous φ ∧
  (∀ x : T3, DifferentiableAt ℝ (fun h : E3 ↦ φ (x + toUnitAddTorus h)) 0) ∧
  ∀ i : Fin 3, Continuous (fun x : T3 ↦ torusFDeriv φ x (EuclideanSpace.single i 1))

lemma isPeriodicC1_def (φ : T3 → ℝ) :
    IsPeriodicC1 φ =
      (Continuous φ ∧
      (∀ x : T3, DifferentiableAt ℝ (fun h : E3 ↦ φ (x + toUnitAddTorus h)) 0) ∧
      ∀ i : Fin 3, Continuous (fun x : T3 ↦ torusFDeriv φ x (EuclideanSpace.single i 1))) := by
  rfl

lemma isPeriodicC1_iff {φ : T3 → ℝ} :
    IsPeriodicC1 φ ↔
      Continuous φ ∧
      (∀ x : T3, DifferentiableAt ℝ (fun h : E3 ↦ φ (x + toUnitAddTorus h)) 0) ∧
      ∀ i : Fin 3, Continuous (fun x : T3 ↦ torusFDeriv φ x (EuclideanSpace.single i 1)) := by
  rfl

/-- The identically zero function on $\mathbb{T}^3$ satisfies `IsPeriodicC1`. -/
theorem isPeriodicC1_zero : IsPeriodicC1 (fun _ : T3 ↦ (0 : ℝ)) := by
  refine ⟨continuous_const, fun _ ↦ differentiableAt_const _, fun i ↦ ?_⟩
  simp_rw [show ∀ x : T3, torusFDeriv (fun _ : T3 ↦ (0 : ℝ)) x (EuclideanSpace.single i 1) = 0
    from fun x ↦ by simp [torusFDeriv_def]]
  exact continuous_const

private lemma mFourier_add_toUnitAddTorus (k : Fin 3 → ℤ) (x : T3) (h : E3) :
    UnitAddTorus.mFourier k (x + toUnitAddTorus h) = UnitAddTorus.mFourier k x *
      Complex.exp (((2 * Real.pi * inner ℝ (intModeToEuclid k) h : ℝ) : ℂ) * Complex.I) := by
  have hmF : UnitAddTorus.mFourier k (x + toUnitAddTorus h) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier k (toUnitAddTorus h) := by
    simp [UnitAddTorus.mFourier, AddCircle.toCircle_add, Finset.prod_mul_distrib]
  have hneg := MeasureTheory.mFourier_neg_toUnitAddTorus (-k) h
  have heq : intModeToEuclid (-k) = -intModeToEuclid k := by ext i; simp [intModeToEuclid_apply]
  rw [neg_neg, heq, inner_neg_left] at hneg
  rw [hmF, hneg]; congr 2; push_cast; ring

private lemma hasFDerivAt_mFourier_lift (k : Fin 3 → ℤ) (x : T3) :
    HasFDerivAt (fun h : E3 ↦ UnitAddTorus.mFourier k (x + toUnitAddTorus h))
      ((((2 * Real.pi : ℝ) : ℂ) * Complex.I * UnitAddTorus.mFourier k x) •
        Complex.ofRealCLM.comp (innerSL ℝ (intModeToEuclid k))) 0 := by
  let θ : E3 →L[ℝ] ℝ := (2 * Real.pi) • innerSL ℝ (intModeToEuclid k)
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have hmul : HasDerivAt (fun t : ℝ ↦
      UnitAddTorus.mFourier k x * Complex.exp ((t : ℂ) * Complex.I))
      (UnitAddTorus.mFourier k x * Complex.I) (θ 0) := by
    simpa [θ] using hexp.const_mul (UnitAddTorus.mFourier k x)
  have hcomp := hmul.hasFDerivAt.comp (0 : E3) (θ.hasFDerivAt (x := (0 : E3)))
  have hfun : (fun h : E3 ↦ UnitAddTorus.mFourier k (x + toUnitAddTorus h)) =
      (fun t : ℝ ↦ UnitAddTorus.mFourier k x * Complex.exp ((t : ℂ) * Complex.I)) ∘ θ := by
    ext h; simp [mFourier_add_toUnitAddTorus, θ, FunLike.coe_smul]
  rw [hfun]; refine hcomp.congr_fderiv ?_
  ext h; simp [θ, Complex.real_smul]; ring

/-- Partial derivative of `x ↦ (UnitAddTorus.mFourier k x).re` along the $i$-th coordinate
direction on $\mathbb{T}^3$. -/
theorem torusFDeriv_re_mFourier (k : Fin 3 → ℤ) (x : T3) (i : Fin 3) :
    torusFDeriv (fun y : T3 ↦ (UnitAddTorus.mFourier k y).re) x (EuclideanSpace.single i 1) =
      -(2 * Real.pi * (k i : ℝ)) * (UnitAddTorus.mFourier k x).im := by
  have hfd : fderiv ℝ (fun h : E3 ↦ (UnitAddTorus.mFourier k (x + toUnitAddTorus h)).re) 0 =
      _ := (Complex.reCLM.hasFDerivAt.comp (0 : E3) (hasFDerivAt_mFourier_lift k x)).fderiv
  rw [torusFDeriv_def, hfd]
  simp [Complex.reCLM_apply, Complex.ofRealCLM_apply, EuclideanSpace.inner_single_right,
    intModeToEuclid_apply]; ring

/-- Partial derivative of `x ↦ (UnitAddTorus.mFourier k x).im` along the $i$-th coordinate
direction on $\mathbb{T}^3$. -/
theorem torusFDeriv_im_mFourier (k : Fin 3 → ℤ) (x : T3) (i : Fin 3) :
    torusFDeriv (fun y : T3 ↦ (UnitAddTorus.mFourier k y).im) x (EuclideanSpace.single i 1) =
      (2 * Real.pi * (k i : ℝ)) * (UnitAddTorus.mFourier k x).re := by
  have hfd : fderiv ℝ (fun h : E3 ↦ (UnitAddTorus.mFourier k (x + toUnitAddTorus h)).im) 0 =
      _ := (Complex.imCLM.hasFDerivAt.comp (0 : E3) (hasFDerivAt_mFourier_lift k x)).fderiv
  rw [torusFDeriv_def, hfd]
  simp [Complex.imCLM_apply, Complex.ofRealCLM_apply, EuclideanSpace.inner_single_right,
    intModeToEuclid_apply]; ring

/-- Every real part `x ↦ (UnitAddTorus.mFourier k x).re` satisfies `IsPeriodicC1`. -/
theorem isPeriodicC1_re_mFourier (k : Fin 3 → ℤ) :
    IsPeriodicC1 (fun x : T3 ↦ (UnitAddTorus.mFourier k x).re) :=
  ⟨Complex.continuous_re.comp (UnitAddTorus.mFourier k).continuous,
    fun x ↦ (Complex.reCLM.hasFDerivAt.comp (0 : E3)
      (hasFDerivAt_mFourier_lift k x)).differentiableAt,
    fun i ↦ by simp_rw [torusFDeriv_re_mFourier]
               exact continuous_const.mul
                 (Complex.continuous_im.comp (UnitAddTorus.mFourier k).continuous)⟩

/-- Every imaginary part `x ↦ (UnitAddTorus.mFourier k x).im` satisfies `IsPeriodicC1`. -/
theorem isPeriodicC1_im_mFourier (k : Fin 3 → ℤ) :
    IsPeriodicC1 (fun x : T3 ↦ (UnitAddTorus.mFourier k x).im) :=
  ⟨Complex.continuous_im.comp (UnitAddTorus.mFourier k).continuous,
    fun x ↦ (Complex.imCLM.hasFDerivAt.comp (0 : E3)
      (hasFDerivAt_mFourier_lift k x)).differentiableAt,
    fun i ↦ by simp_rw [torusFDeriv_im_mFourier]
               exact continuous_const.mul
                 (Complex.continuous_re.comp (UnitAddTorus.mFourier k).continuous)⟩

/-- Real $P_N$ coefficient vector type $\mathbb{R}^{L}$ with $L = (N + 1)^2$. -/
abbrev pnModeVec (N : ℕ) : Type := Fin (pnDim N) → ℝ

/-- Hilbert space $\left[L^2(\mathbb{T}^3)\right]^L$ of periodic $P_N$ moment fields with
squared norm $\|\mathbf{u}\|^2 = \sum_a \|u_a\|_{L^2(\mathbb{T}^3)}^2$. -/
abbrev PNL2 (N : ℕ) : Type :=
  WithLp 2 (Fin (pnDim N) → Lp ℝ 2 (volume : Measure T3))

/-- Squared norm identity $\|\mathbf{u}\|^2 = \sum_a \|u_a\|_{L^2(\mathbb{T}^3)}^2$ on
`PNL2 N`. -/
theorem PNL2.norm_sq_eq {N : ℕ} (u : PNL2 N) :
    ‖u‖ ^ 2 = ∑ a : Fin (pnDim N), ‖u a‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ u

/-- Inner product identity on `PNL2 N`. -/
theorem PNL2.inner_eq {N : ℕ} (u v : PNL2 N) :
    inner ℝ u v = ∑ a : Fin (pnDim N), ∫ x : T3, u a x * v a x := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [RCLike.inner_apply, mul_comm])

/-- Weak periodic flux-divergence relation `g = A · ∇ u` in `[L²(𝕋³)]^L`, tested against
$C^1$ periodic vector fields using the symmetry of each `fluxMat N i`. -/
def IsWeakPeriodicFluxDiv {N : ℕ} (u g : PNL2 N) : Prop :=
  ∀ φ : Fin (pnDim N) → T3 → ℝ, (∀ a, IsPeriodicC1 (φ a)) →
    ∑ a : Fin (pnDim N), ∫ x : T3, g a x * φ a x =
      - ∑ a : Fin (pnDim N), ∫ x : T3, u a x *
        ∑ i : Fin 3, ∑ b : Fin (pnDim N),
          fluxMat N i a b * torusFDeriv (φ b) x (EuclideanSpace.single i 1)

lemma isWeakPeriodicFluxDiv_def {N : ℕ} (u g : PNL2 N) :
    IsWeakPeriodicFluxDiv u g =
      (∀ φ : Fin (pnDim N) → T3 → ℝ, (∀ a, IsPeriodicC1 (φ a)) →
        ∑ a : Fin (pnDim N), ∫ x : T3, g a x * φ a x =
          - ∑ a : Fin (pnDim N), ∫ x : T3, u a x *
            ∑ i : Fin 3, ∑ b : Fin (pnDim N),
              fluxMat N i a b * torusFDeriv (φ b) x (EuclideanSpace.single i 1)) := by rfl

lemma isWeakPeriodicFluxDiv_iff {N : ℕ} {u g : PNL2 N} :
    IsWeakPeriodicFluxDiv u g ↔
      ∀ φ : Fin (pnDim N) → T3 → ℝ, (∀ a, IsPeriodicC1 (φ a)) →
        ∑ a : Fin (pnDim N), ∫ x : T3, g a x * φ a x =
          - ∑ a : Fin (pnDim N), ∫ x : T3, u a x *
            ∑ i : Fin 3, ∑ b : Fin (pnDim N),
              fluxMat N i a b * torusFDeriv (φ b) x (EuclideanSpace.single i 1) := by rfl

/-- Isometric embedding `Lp ℝ 2 (volume : Measure T3) →L[ℝ] Lp ℂ 2 (volume : Measure T3)`. -/
def ofRealLp : Lp ℝ 2 (volume : Measure T3) →L[ℝ] Lp ℂ 2 (volume : Measure T3) :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure T3)

lemma ofRealLp_def : ofRealLp = Complex.ofRealCLM.compLpL 2 (volume : Measure T3) := by rfl

theorem coeFn_ofRealLp (f : Lp ℝ 2 (volume : Measure T3)) :
    ofRealLp f =ᵐ[volume] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

/-- Real-part projection `Lp ℂ 2 (volume : Measure T3) →L[ℝ] Lp ℝ 2 (volume : Measure T3)`. -/
def reLp : Lp ℂ 2 (volume : Measure T3) →L[ℝ] Lp ℝ 2 (volume : Measure T3) :=
  Complex.reCLM.compLpL 2 (volume : Measure T3)

lemma reLp_def : reLp = Complex.reCLM.compLpL 2 (volume : Measure T3) := by rfl

theorem coeFn_reLp (w : Lp ℂ 2 (volume : Measure T3)) :
    reLp w =ᵐ[volume] fun x ↦ (w x).re :=
  Complex.reCLM.coeFn_compLpL w

/-- Left inverse property `reLp (ofRealLp f) = f`. -/
@[simp]
theorem reLp_ofRealLp (f : Lp ℝ 2 (volume : Measure T3)) : reLp (ofRealLp f) = f := by
  ext1; filter_upwards [coeFn_reLp (ofRealLp f), coeFn_ofRealLp f] with x h1 h2; simp [h1, h2]

/-- Injectivity of `ofRealLp`. -/
theorem ofRealLp_injective : Function.Injective ofRealLp :=
  Function.LeftInverse.injective reLp_ofRealLp

/-- Norm preservation `‖ofRealLp f‖ = ‖f‖`. -/
@[simp]
theorem norm_ofRealLp (f : Lp ℝ 2 (volume : Measure T3)) : ‖ofRealLp f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℝ),
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  simp only [RCLike.re_to_complex, RCLike.re_to_real]
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
    (MeasureTheory.L2.integrable_inner (ofRealLp f) (ofRealLp f))]
  refine integral_congr_ae ?_; filter_upwards [coeFn_ofRealLp f] with x hx
  simp [hx, ← Complex.ofReal_pow, sq_abs]

private def lpCastVol {μ₁ μ₂ : Measure T3} (h : μ₁ = μ₂) : Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastVol {μ₁ μ₂ : Measure T3} (h : μ₁ = μ₂)
    (f : Lp ℂ 2 μ₁) (k : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastVol h f) k = UnitAddTorus.mFourierCoeff f k := by
  subst h; rfl

private def mFourierReprVol : Lp ℂ 2 (volume : Measure T3) ≃ₗᵢ[ℂ] lp (fun _ : Fin 3 → ℤ ↦ ℂ) 2 :=
  (lpCastVol (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin 3))).trans
    UnitAddTorus.mFourierBasis.repr

private theorem mFourierReprVol_apply (f : Lp ℂ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) :
    mFourierReprVol f k = UnitAddTorus.mFourierCoeff f k :=
  (UnitAddTorus.mFourierBasis_repr _ k).trans (mFourierCoeff_lpCastVol _ f k)

private lemma hasSum_prod_mFourierCoeff_vol (f g : Lp ℂ 2 (volume : Measure T3)) :
    HasSum (fun k : Fin 3 → ℤ ↦
        conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff g k)
      (∫ x : T3, conj (f x) * g x) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (mFourierReprVol f) (mFourierReprVol g)
  have hint : (∫ x : T3, inner ℂ (f x) (g x)) = ∫ x : T3, conj (f x) * g x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])
  rw [mFourierReprVol.inner_map_map f g, MeasureTheory.L2.inner_def, hint] at h
  exact h.congr_fun fun k ↦ by simp [mFourierReprVol_apply, RCLike.inner_apply, mul_comm]

private lemma integrable_mFourier_smul_lp (w : Lp ℂ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) :
    Integrable (fun x : T3 ↦ UnitAddTorus.mFourier k x • w x) (volume : Measure T3) :=
  ((Lp.memLp w).integrable (by norm_num)).bdd_smul 1
    (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦
      ((UnitAddTorus.mFourier k).norm_coe_le_norm z).trans_eq UnitAddTorus.mFourier_norm)

/-- Fourier coefficients of `reLp w` in terms of `w`. -/
theorem mFourierCoeff_reLp (w : Lp ℂ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (ofRealLp (reLp w)) k =
      (UnitAddTorus.mFourierCoeff w k + star (UnitAddTorus.mFourierCoeff w (-k))) / 2 := by
  simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hae : (fun x : T3 ↦ UnitAddTorus.mFourier (-k) x • (ofRealLp (reLp w)) x) =ᵐ[volume]
      fun x : T3 ↦ (2 : ℂ)⁻¹ *
        (UnitAddTorus.mFourier (-k) x • w x + star (UnitAddTorus.mFourier k x • w x)) := by
    filter_upwards [coeFn_ofRealLp (reLp w), coeFn_reLp w] with x h1 h2
    rw [h1, h2, smul_eq_mul, Complex.re_eq_add_conj, starRingEnd_apply, UnitAddTorus.mFourier_neg]
    simp only [smul_eq_mul, star_mul', starRingEnd_apply]; ring
  have h2 : Integrable (fun x : T3 ↦ star (UnitAddTorus.mFourier k x • w x)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_mFourier_smul_lp w k)
  have hstar : (∫ x : T3, star (UnitAddTorus.mFourier k x • w x)) =
      star (∫ x : T3, UnitAddTorus.mFourier k x • w x) := by
    simpa only [starRingEnd_apply] using (integral_conj (μ := (volume : Measure T3))
      (f := fun x : T3 ↦ UnitAddTorus.mFourier k x • w x))
  rw [integral_congr_ae hae, integral_const_mul,
    integral_add (integrable_mFourier_smul_lp w (-k)) h2, hstar, neg_neg]
  ring

/-- Real reconstruction from conjugate-symmetric Fourier coefficients on `Lp ℂ 2 T3`. -/
theorem ofRealLp_reLp_eq_of_conj_symm {w : Lp ℂ 2 (volume : Measure T3)}
    (hw : ∀ k : Fin 3 → ℤ,
      star (UnitAddTorus.mFourierCoeff w (-k)) = UnitAddTorus.mFourierCoeff w k) :
    ofRealLp (reLp w) = w := by
  apply mFourierReprVol.injective; ext k
  rw [mFourierReprVol_apply, mFourierReprVol_apply, mFourierCoeff_reLp, hw k]; ring

/-- Toroidal Fourier coefficient of a real $L^2(\mathbb{T}^3)$ function via `ofRealLp`. -/
def mFourierCoeff_real (f : Lp ℝ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x : T3 ↦ ((ofRealLp f : T3 → ℂ) x)) k

lemma mFourierCoeff_real_def (f : Lp ℝ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) :
    mFourierCoeff_real f k =
      UnitAddTorus.mFourierCoeff (fun x : T3 ↦ ((ofRealLp f : T3 → ℂ) x)) k := by rfl

@[simp]
theorem mFourierCoeff_real_apply (f : Lp ℝ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) :
    mFourierCoeff_real f k = UnitAddTorus.mFourierCoeff (ofRealLp f) k := by rfl

theorem mFourierCoeff_real_eq_integral (f : Lp ℝ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) :
    mFourierCoeff_real f k = ∫ x : T3, UnitAddTorus.mFourier (-k) x * (f x : ℂ) := by
  rw [mFourierCoeff_real_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae ?_; filter_upwards [coeFn_ofRealLp f] with x hx; rw [hx, smul_eq_mul]

/-- Conjugate symmetry `star (mFourierCoeff_real f k) = mFourierCoeff_real f (-k)` for real
$L^2$ functions. -/
theorem star_mFourierCoeff_real (f : Lp ℝ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) :
    star (mFourierCoeff_real f k) = mFourierCoeff_real f (-k) := by
  have h1 := mFourierCoeff_reLp (ofRealLp f) k
  rw [reLp_ofRealLp] at h1
  have h2 : UnitAddTorus.mFourierCoeff (ofRealLp f) k =
      star (UnitAddTorus.mFourierCoeff (ofRealLp f) (-k)) := by
    have h1' := congrArg (· * (2 : ℂ)) h1
    simp only [div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at h1'
    linear_combination h1'
  simpa using congrArg star h2

theorem mFourierCoeff_real_add (f₁ f₂ : Lp ℝ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) :
    mFourierCoeff_real (f₁ + f₂) k = mFourierCoeff_real f₁ k + mFourierCoeff_real f₂ k := by
  simp only [mFourierCoeff_real_apply, ← mFourierReprVol_apply, map_add, lp.coeFn_add,
    Pi.add_apply]

theorem mFourierCoeff_real_smul (c : ℝ) (f : Lp ℝ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) :
    mFourierCoeff_real (c • f) k = (c : ℂ) * mFourierCoeff_real f k := by
  rw [mFourierCoeff_real_eq_integral, mFourierCoeff_real_eq_integral, ← integral_const_mul]
  refine integral_congr_ae ?_; filter_upwards [Lp.coeFn_smul c f] with x hx
  simp only [hx, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

/-- Parseval identity for `mFourierCoeff_real` on `Lp ℝ 2 (volume : Measure T3)`. -/
theorem hasSum_sq_mFourierCoeff_real (f : Lp ℝ 2 (volume : Measure T3)) :
    HasSum (fun k : Fin 3 → ℤ ↦ ‖mFourierCoeff_real f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (mFourierReprVol (ofRealLp f))
  simpa [Real.rpow_two, mFourierReprVol_apply, mFourierCoeff_real_apply, norm_ofRealLp] using h1

/-- Uniqueness in `Lp ℝ 2 (volume : Measure T3)` by equality of Fourier coefficients. -/
theorem lp_real_eq_of_mFourierCoeff_eq {f₁ f₂ : Lp ℝ 2 (volume : Measure T3)}
    (h : ∀ k : Fin 3 → ℤ, mFourierCoeff_real f₁ k = mFourierCoeff_real f₂ k) :
    f₁ = f₂ := by
  apply ofRealLp_injective; apply mFourierReprVol.injective; ext k
  simpa [mFourierReprVol_apply, mFourierCoeff_real_apply] using h k

/-! ### Section 2: Fourier Symbol Matrix & Weak Flux-Divergence Equivalence -/

/-- Complex Fourier symbol matrix
$\mathbf{H}(k) = \sum_{i=1}^3 (2\pi k_i) \mathbf{A}^{(i)}$ of $\mathbf{A} \cdot \nabla$
at mode $k \in \mathbb{Z}^3$. -/
def fluxSymbolMat (N : ℕ) (k : Fin 3 → ℤ) :
    Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℂ :=
  ∑ i : Fin 3, ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) • (fluxMat N i).map Complex.ofReal

lemma fluxSymbolMat_def (N : ℕ) (k : Fin 3 → ℤ) :
    fluxSymbolMat N k =
      ∑ i : Fin 3, ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) • (fluxMat N i).map Complex.ofReal := by
  rfl

@[simp]
theorem fluxSymbolMat_apply (N : ℕ) (k : Fin 3 → ℤ) (a b : Fin (pnDim N)) :
    fluxSymbolMat N k a b =
      ∑ i : Fin 3, ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * (fluxMat N i a b : ℂ) := by
  simp only [fluxSymbolMat_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul]

/-- Every Fourier symbol matrix `fluxSymbolMat N k` is real symmetric (`Aᵀ = A`). -/
theorem fluxSymbolMat_transpose (N : ℕ) (k : Fin 3 → ℤ) :
    (fluxSymbolMat N k)ᵀ = fluxSymbolMat N k := by
  ext a b; simp only [Matrix.transpose_apply, fluxSymbolMat_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs := congrArg (fun M ↦ M a b) (isSymm_fluxMat N i).eq
  simp only [Matrix.transpose_apply] at hs; rw [hs]

/-- Entrywise complex conjugation leaves `fluxSymbolMat N k` invariant. -/
theorem fluxSymbolMat_map_conj (N : ℕ) (k : Fin 3 → ℤ) :
    (fluxSymbolMat N k).map (starRingEnd ℂ) = fluxSymbolMat N k := by
  ext a b
  simp only [Matrix.map_apply, fluxSymbolMat_apply, map_sum, map_mul, Complex.conj_ofReal]

/-- Every Fourier symbol matrix `fluxSymbolMat N k` is Hermitian. -/
theorem isHermitian_fluxSymbolMat (N : ℕ) (k : Fin 3 → ℤ) :
    (fluxSymbolMat N k).IsHermitian := by
  ext a b
  have hconj : star (fluxSymbolMat N k b a) = fluxSymbolMat N k b a :=
    congrArg (fun M ↦ M b a) (fluxSymbolMat_map_conj N k)
  have htr : fluxSymbolMat N k b a = fluxSymbolMat N k a b :=
    (congrArg (fun M ↦ M b a) (fluxSymbolMat_transpose N k)).symm
  rw [Matrix.conjTranspose_apply, hconj, htr]

/-- Antisymmetry `fluxSymbolMat N (-k) = -fluxSymbolMat N k`. -/
theorem fluxSymbolMat_neg (N : ℕ) (k : Fin 3 → ℤ) :
    fluxSymbolMat N (-k) = -fluxSymbolMat N k := by
  ext a b; simp only [fluxSymbolMat_apply, Matrix.neg_apply, Pi.neg_apply, Int.cast_neg, mul_neg,
    Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]

/-- Toroidal differentiation identity in Fourier space: for any `IsPeriodicC1 φ`,
$\widehat{\partial_{x_i} \varphi}(k) = 2\pi \mathrm{i} k_i\, \widehat{\varphi}(k)$. -/
theorem mFourierCoeff_ofReal_torusFDeriv {φ : T3 → ℝ} (hφ : IsPeriodicC1 φ)
    (i : Fin 3) (k : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff
        (fun x : T3 ↦ (torusFDeriv φ x (EuclideanSpace.single i 1) : ℂ)) k =
      (2 * Real.pi * Complex.I * (k i : ℂ)) *
        UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (φ x : ℂ)) k := by
  let w : Fin 3 → ℝ := Pi.single i (1 : ℝ)
  have hfg : ∀ z : T3, HasDerivAt
      (fun t : ℝ ↦ (φ (z + fun j ↦ ((t * w j : ℝ) : UnitAddCircle)) : ℂ))
      (torusFDeriv φ z (EuclideanSpace.single i 1) : ℂ) 0 := fun z ↦ by
    have hline : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    have hfz : HasFDerivAt (fun h : E3 ↦ φ (z + toUnitAddTorus h)) (torusFDeriv φ z)
        ((0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      rw [zero_smul, torusFDeriv_def]; exact (hφ.2.1 z).hasFDerivAt
    have hpath (t : ℝ) : toUnitAddTorus (t • EuclideanSpace.single i (1 : ℝ)) =
        fun j ↦ ((t * w j : ℝ) : UnitAddCircle) := by
      ext j; simp [toUnitAddTorus_apply, w, Pi.single_apply]
    exact (hfz.comp_hasDerivAt 0 hline).ofReal_comp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp only [Function.comp_apply]; rw [hpath t])
  have hsum : (∑ j : Fin 3, (k j : ℂ) * (w j : ℂ)) = (k i : ℂ) := by
    simp [w, Pi.single_apply, apply_ite]
  simpa only [Function.comp_def, smul_eq_mul, hsum] using
    TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt
      (Complex.continuous_ofReal.comp hφ.1) (Complex.continuous_ofReal.comp (hφ.2.2 i)) hfg k

private lemma complex_mFourierCoeff_ofRealLp (f : Lp ℝ 2 (volume : Measure T3)) (k : Fin 3 → ℤ) :
    (mFourierCoeff_real f k).re = ∫ x : T3, f x * (UnitAddTorus.mFourier (-k) x).re ∧
    (mFourierCoeff_real f k).im = ∫ x : T3, f x * (UnitAddTorus.mFourier (-k) x).im := by
  have hint : Integrable (fun x : T3 ↦ UnitAddTorus.mFourier (-k) x * (f x : ℂ)) volume :=
    (integrable_mFourier_smul_lp (ofRealLp f) (-k)).congr
      (by filter_upwards [coeFn_ofRealLp f] with x hx; rw [smul_eq_mul, hx])
  refine ⟨?_, ?_⟩
  · rw [mFourierCoeff_real_eq_integral, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])
  · rw [mFourierCoeff_real_eq_integral, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm
      hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [mul_comm])

private lemma integrable_lp_mul_continuous (f : Lp ℝ 2 (volume : Measure T3)) {φ : T3 → ℝ}
    (hφ : Continuous φ) : Integrable (fun x : T3 ↦ f x * φ x) (volume : Measure T3) := by
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set T3)).exists_bound_of_continuousOn
    hφ.continuousOn
  exact (((Lp.memLp f).integrable (by norm_num)).bdd_mul hφ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by simpa using hC x (Set.mem_univ x))).congr
    (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

private lemma isWeakPeriodicFluxDiv_test_coord {N : ℕ} {u g : PNL2 N}
    (hdiv : IsWeakPeriodicFluxDiv u g) (a₀ : Fin (pnDim N)) {ψ : T3 → ℝ}
    (hψ : IsPeriodicC1 ψ) :
    ∫ x : T3, g a₀ x * ψ x = - ∑ a : Fin (pnDim N), ∑ i : Fin 3,
      fluxMat N i a a₀ * ∫ x : T3, u a x * torusFDeriv ψ x (EuclideanSpace.single i 1) := by
  let φ : Fin (pnDim N) → T3 → ℝ := fun a x ↦ if a = a₀ then ψ x else 0
  have hφ : ∀ a, IsPeriodicC1 (φ a) := fun a ↦ by
    by_cases ha : a = a₀ <;> [subst ha; skip] <;> simp [φ, *, isPeriodicC1_zero]
  have htest := hdiv φ hφ
  have hLHS : (∑ a : Fin (pnDim N), ∫ x : T3, g a x * φ a x) = ∫ x : T3, g a₀ x * ψ x :=
    (Finset.sum_eq_single a₀ (fun a _ ha ↦ by simp [φ, ha])
      (fun ha ↦ absurd (Finset.mem_univ a₀) ha)).trans (by simp [φ])
  have hderiv (b : Fin (pnDim N)) (x : T3) (i : Fin 3) :
      torusFDeriv (φ b) x (EuclideanSpace.single i 1) =
        if b = a₀ then torusFDeriv ψ x (EuclideanSpace.single i 1) else 0 := by
    by_cases hb : b = a₀
    · subst hb; rw [show φ b = ψ from funext fun y ↦ by simp [φ]]; simp
    · rw [show φ b = fun _ ↦ (0 : ℝ) from funext fun y ↦ by simp [φ, hb], torusFDeriv_def]
      simp [hb]
  rw [hLHS] at htest; rw [htest]; congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsum : (fun x : T3 ↦ u a x * ∑ i : Fin 3, ∑ b : Fin (pnDim N),
      fluxMat N i a b * torusFDeriv (φ b) x (EuclideanSpace.single i 1)) =
      fun x : T3 ↦ ∑ i : Fin 3,
        u a x * (fluxMat N i a a₀ * torusFDeriv ψ x (EuclideanSpace.single i 1)) := by
    ext x; simp_rw [hderiv]; simp [Finset.mul_sum]
  have hint (i : Fin 3) : Integrable (fun x : T3 ↦
      u a x * (fluxMat N i a a₀ * torusFDeriv ψ x (EuclideanSpace.single i 1))) volume :=
    integrable_lp_mul_continuous (u a) (continuous_const.mul (hψ.2.2 i))
  rw [hsum, integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun x : T3 ↦
        u a x * (fluxMat N i a a₀ * torusFDeriv ψ x (EuclideanSpace.single i 1))) =
      fun x : T3 ↦ fluxMat N i a a₀ * (u a x * torusFDeriv ψ x (EuclideanSpace.single i 1))
      from funext fun x ↦ by ring, integral_const_mul]

private lemma hasSum_mFourierCoeff_real_mul_continuous (f : Lp ℝ 2 (volume : Measure T3))
    {ψ : T3 → ℝ} (hψ : Continuous ψ) :
    HasSum (fun k : Fin 3 → ℤ ↦ conj (UnitAddTorus.mFourierCoeff (ofRealLp f) k) *
        UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (ψ x : ℂ)) k)
      ((∫ x : T3, f x * ψ x : ℝ) : ℂ) := by
  let Ψ : Lp ℂ 2 (volume : Measure T3) := ContinuousMap.toLp 2 (volume : Measure T3) ℂ
    ⟨fun x : T3 ↦ (ψ x : ℂ), Complex.continuous_ofReal.comp hψ⟩
  have hΨ_ae : (Ψ : T3 → ℂ) =ᵐ[volume] fun x ↦ (ψ x : ℂ) :=
    ContinuousMap.coeFn_toLp (volume : Measure T3) _
  have hs := hasSum_prod_mFourierCoeff_vol (ofRealLp f) Ψ
  have hcoeff (k : Fin 3 → ℤ) :
      UnitAddTorus.mFourierCoeff Ψ k = UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (ψ x : ℂ)) k := by
    simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_; filter_upwards [hΨ_ae] with x hx; rw [hx]
  have hint : (∫ t : T3, conj ((ofRealLp f) t) * Ψ t) = ((∫ x : T3, f x * ψ x : ℝ) : ℂ) := by
    rw [← Complex.ofRealCLM_apply,
      ← Complex.ofRealCLM.integral_comp_comm (integrable_lp_mul_continuous f hψ)]
    refine integral_congr_ae ?_; filter_upwards [coeFn_ofRealLp f, hΨ_ae] with x h1 h2
    simp [h1, h2]
  simp_rw [hcoeff] at hs; rwa [hint] at hs

/-- Fourier characterization of `IsWeakPeriodicFluxDiv`: a pair `(u, g)` in `PNL2 N` satisfies
`g = A · ∇ u` weakly on $\mathbb{T}^3$ if and only if for every $k \in \mathbb{Z}^3$,
$\widehat{\mathbf{g}}(k) = \mathrm{i}\mathbf{H}(k)\,\widehat{\mathbf{u}}(k)$. -/
theorem isWeakPeriodicFluxDiv_iff_mFourierCoeff {N : ℕ} (u g : PNL2 N) :
    IsWeakPeriodicFluxDiv u g ↔
      ∀ k : Fin 3 → ℤ,
        (fun a ↦ UnitAddTorus.mFourierCoeff (ofRealLp (g a)) k) =
          (Complex.I • fluxSymbolMat N k).mulVec
            (fun a ↦ UnitAddTorus.mFourierCoeff (ofRealLp (u a)) k) := by
  constructor
  · intro hdiv k; ext a₀
    let S : Fin (pnDim N) → ℝ := fun a ↦ ∑ i : Fin 3, (2 * Real.pi * (k i : ℝ)) * fluxMat N i a a₀
    have hS_eq (a : Fin (pnDim N)) : (S a : ℂ) = fluxSymbolMat N k a₀ a := by
      simp only [S, fluxSymbolMat_apply]; push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs := congrArg (fun M ↦ M a a₀) (isSymm_fluxMat N i).eq
      simp only [Matrix.transpose_apply] at hs; rw [hs]
    have hmul : ((Complex.I • fluxSymbolMat N k).mulVec
          (fun a ↦ UnitAddTorus.mFourierCoeff (ofRealLp (u a)) k) a₀) =
        ∑ a : Fin (pnDim N), Complex.I * (S a : ℂ) * mFourierCoeff_real (u a) k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← hS_eq a, mFourierCoeff_real_apply, mul_assoc]
    apply Complex.ext
    · have htest := isWeakPeriodicFluxDiv_test_coord hdiv a₀ (isPeriodicC1_re_mFourier (-k))
      rw [← (complex_mFourierCoeff_ofRealLp (g a₀) k).1] at htest
      simp_rw [torusFDeriv_re_mFourier, Pi.neg_apply, Int.cast_neg, mul_neg, neg_neg,
        show ∀ (a : Fin (pnDim N)) (i : Fin 3) (x : T3),
          u a x * ((2 * Real.pi * (k i : ℝ)) * (UnitAddTorus.mFourier (-k) x).im) =
          (2 * Real.pi * (k i : ℝ)) * (u a x * (UnitAddTorus.mFourier (-k) x).im)
          from fun a i x ↦ by ring,
        integral_const_mul, ← (complex_mFourierCoeff_ofRealLp (u _) k).2] at htest
      rw [← mFourierCoeff_real_apply, htest, hmul, Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [S, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, zero_sub,
        mFourierCoeff_real_apply]
      rw [Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · have htest := isWeakPeriodicFluxDiv_test_coord hdiv a₀ (isPeriodicC1_im_mFourier (-k))
      rw [← (complex_mFourierCoeff_ofRealLp (g a₀) k).2] at htest
      simp_rw [torusFDeriv_im_mFourier, Pi.neg_apply, Int.cast_neg, mul_neg,
        show ∀ (a : Fin (pnDim N)) (i : Fin 3) (x : T3),
          u a x * (-(2 * Real.pi * (k i : ℝ)) * (UnitAddTorus.mFourier (-k) x).re) =
          -(2 * Real.pi * (k i : ℝ)) * (u a x * (UnitAddTorus.mFourier (-k) x).re)
          from fun a i x ↦ by ring,
        integral_const_mul, ← (complex_mFourierCoeff_ofRealLp (u _) k).1] at htest
      rw [← mFourierCoeff_real_apply, htest, hmul, Complex.im_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [S, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add,
        mFourierCoeff_real_apply]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  · intro hk φ hφ
    have hsL : HasSum (fun k : Fin 3 → ℤ ↦ ∑ a : Fin (pnDim N),
          conj (UnitAddTorus.mFourierCoeff (ofRealLp (g a)) k) *
            UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (φ a x : ℂ)) k)
        ((∑ a : Fin (pnDim N), ∫ x : T3, g a x * φ a x : ℝ) : ℂ) := by
      push_cast
      exact hasSum_sum fun a _ ↦ hasSum_mFourierCoeff_real_mul_continuous (g a) (hφ a).1
    have hsR_sum : HasSum (fun k : Fin 3 → ℤ ↦
          ∑ a : Fin (pnDim N), ∑ i : Fin 3, ∑ b : Fin (pnDim N), -(fluxMat N i a b : ℂ) *
            (conj (UnitAddTorus.mFourierCoeff (ofRealLp (u a)) k) *
              ((2 * Real.pi * Complex.I * (k i : ℂ)) *
                UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (φ b x : ℂ)) k)))
        (∑ a : Fin (pnDim N), ∑ i : Fin 3, ∑ b : Fin (pnDim N), -(fluxMat N i a b : ℂ) *
          ((∫ x : T3, u a x * torusFDeriv (φ b) x (EuclideanSpace.single i 1) : ℝ) : ℂ)) :=
      hasSum_sum fun a _ ↦ hasSum_sum fun i _ ↦ hasSum_sum fun b _ ↦ by
        have hs := hasSum_mFourierCoeff_real_mul_continuous (u a) ((hφ b).2.2 i)
        simp_rw [mFourierCoeff_ofReal_torusFDeriv (hφ b) i] at hs
        exact hs.mul_left (-(fluxMat N i a b : ℂ))
    have hRHS_lim :
        (∑ a : Fin (pnDim N), ∑ i : Fin 3, ∑ b : Fin (pnDim N), -(fluxMat N i a b : ℂ) *
            ((∫ x : T3, u a x * torusFDeriv (φ b) x (EuclideanSpace.single i 1) : ℝ) : ℂ)) =
          ((- ∑ a : Fin (pnDim N), ∫ x : T3, u a x * ∑ i : Fin 3, ∑ b : Fin (pnDim N),
              fluxMat N i a b * torusFDeriv (φ b) x (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
      push_cast; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hint_ib (i : Fin 3) (b : Fin (pnDim N)) : Integrable (fun x : T3 ↦
          u a x * (fluxMat N i a b * torusFDeriv (φ b) x (EuclideanSpace.single i 1))) volume :=
        integrable_lp_mul_continuous (u a) (continuous_const.mul ((hφ b).2.2 i))
      have hsum_int : (∫ x : T3, u a x * ∑ i : Fin 3, ∑ b : Fin (pnDim N),
            fluxMat N i a b * torusFDeriv (φ b) x (EuclideanSpace.single i 1)) =
          ∑ i : Fin 3, ∑ b : Fin (pnDim N), fluxMat N i a b *
            ∫ x : T3, u a x * torusFDeriv (φ b) x (EuclideanSpace.single i 1) := by
        simp_rw [Finset.mul_sum]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ib i b]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun b _ ↦ hint_ib i b]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [show (fun x : T3 ↦ u a x * (fluxMat N i a b *
              torusFDeriv (φ b) x (EuclideanSpace.single i 1))) =
            fun x : T3 ↦ fluxMat N i a b *
              (u a x * torusFDeriv (φ b) x (EuclideanSpace.single i 1)) from
            funext fun x ↦ by ring, integral_const_mul]
      rw [hsum_int]; push_cast
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hRHS_lim] at hsR_sum
    refine Complex.ofReal_injective (hsL.unique (hsR_sum.congr_fun fun k ↦ ?_))
    have hL : (∑ a : Fin (pnDim N), conj (UnitAddTorus.mFourierCoeff (ofRealLp (g a)) k) *
            UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (φ a x : ℂ)) k) =
        ∑ a : Fin (pnDim N), ∑ b : Fin (pnDim N), (-Complex.I * fluxSymbolMat N k a b) *
            conj (UnitAddTorus.mFourierCoeff (ofRealLp (u b)) k) *
            UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (φ a x : ℂ)) k := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hga := congrFun (hk k) a
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul] at hga
      rw [hga, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hrc : conj (fluxSymbolMat N k a b) = fluxSymbolMat N k a b := by
        simpa using congrArg (fun M ↦ M a b) (fluxSymbolMat_map_conj N k)
      rw [map_mul, map_mul, Complex.conj_I, hrc]
    rw [hL, show (∑ a : Fin (pnDim N), ∑ i : Fin 3, ∑ b : Fin (pnDim N), -(fluxMat N i a b : ℂ) *
          (conj (UnitAddTorus.mFourierCoeff (ofRealLp (u a)) k) *
            ((2 * Real.pi * Complex.I * (k i : ℂ)) *
              UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (φ b x : ℂ)) k))) =
        ∑ b : Fin (pnDim N), ∑ a : Fin (pnDim N), ∑ i : Fin 3, -(fluxMat N i a b : ℂ) *
          (conj (UnitAddTorus.mFourierCoeff (ofRealLp (u a)) k) *
            ((2 * Real.pi * Complex.I * (k i : ℂ)) *
              UnitAddTorus.mFourierCoeff (fun x : T3 ↦ (φ b x : ℂ)) k)) from
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fluxSymbolMat_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : fluxMat N i a b = fluxMat N i b a := by
      simpa using (congrArg (fun M ↦ M a b) (isSymm_fluxMat N i).eq).symm
    rw [hsym]; push_cast; ring

/-- Uniqueness of the weak periodic flux divergence `g = A · ∇ u` in `PNL2 N`. -/
theorem isWeakPeriodicFluxDiv_unique {N : ℕ} {u g₁ g₂ : PNL2 N}
    (h₁ : IsWeakPeriodicFluxDiv u g₁) (h₂ : IsWeakPeriodicFluxDiv u g₂) :
    g₁ = g₂ := by
  have hk₁ := (isWeakPeriodicFluxDiv_iff_mFourierCoeff u g₁).mp h₁
  have hk₂ := (isWeakPeriodicFluxDiv_iff_mFourierCoeff u g₂).mp h₂
  apply PiLp.ext; intro a; refine lp_real_eq_of_mFourierCoeff_eq fun k ↦ ?_
  simpa [mFourierCoeff_real_apply] using congrFun ((hk₁ k).trans (hk₂ k).symm) a

/-! ### Section 3: Mode-by-Mode Resolvent `(μ I + i H(k))⁻¹` and `fluxResolvent` -/

/-- Complex shifted Hermitian matrix `μ I + i H`. -/
def shiftedHermitian {L : ℕ} (μ : ℝ) (H : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin L) (Fin L) ℂ :=
  (μ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) + Complex.I • H

lemma shiftedHermitian_def {L : ℕ} (μ : ℝ) (H : Matrix (Fin L) (Fin L) ℂ) :
    shiftedHermitian μ H = (μ : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) + Complex.I • H := by rfl

@[simp]
theorem shiftedHermitian_apply {L : ℕ} (μ : ℝ) (H : Matrix (Fin L) (Fin L) ℂ) (a b : Fin L) :
    shiftedHermitian μ H a b = (μ : ℂ) * (if a = b then 1 else 0) + Complex.I * H a b := by
  simp [shiftedHermitian_def, Matrix.one_apply]

/-- Exact real-part identity
$\mathrm{Re}\langle w, (\mu I + \mathrm{i} H) w\rangle = \mu \|w\|_2^2$ for Hermitian $H$. -/
theorem re_inner_shiftedHermitian_eq {L : ℕ} (μ : ℝ) {H : Matrix (Fin L) (Fin L) ℂ}
    (hH : H.IsHermitian) (w : EuclideanSpace ℂ (Fin L)) :
    (inner ℂ w ((shiftedHermitian μ H).toEuclideanLin w)).re = μ * ‖w‖ ^ 2 := by
  have hlin : (shiftedHermitian μ H).toEuclideanLin w =
      (μ : ℂ) • w + Complex.I • H.toEuclideanLin w := by
    rw [shiftedHermitian_def, map_add, map_smul, map_smul]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
  have him : (inner ℂ w (H.toEuclideanLin w)).im = 0 := by
    have hdot : inner ℂ w (H.toEuclideanLin w) =
        star (WithLp.ofLp w) ⬝ᵥ (H *ᵥ WithLp.ofLp w) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    simpa [hdot] using hH.im_star_dotProduct_mulVec_self (WithLp.ofLp w)
  have hre_self : (inner ℂ w w).re = ‖w‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm
  have him_self : (inner ℂ w w).im = 0 := by
    simpa only [RCLike.im_to_complex] using inner_self_im (𝕜 := ℂ) w
  rw [hlin, inner_add_right, inner_smul_right, inner_smul_right]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, sub_zero, him_self, hre_self, one_mul, him, sub_self, add_zero]

/-- Coercive lower bound
$\mu \|w\|_2^2 \le \mathrm{Re}\langle w, (\mu I + \mathrm{i} H) w\rangle$. -/
theorem le_re_inner_shiftedHermitian {L : ℕ} (μ : ℝ) {H : Matrix (Fin L) (Fin L) ℂ}
    (hH : H.IsHermitian) (w : EuclideanSpace ℂ (Fin L)) :
    μ * ‖w‖ ^ 2 ≤ (inner ℂ w ((shiftedHermitian μ H).toEuclideanLin w)).re :=
  (re_inner_shiftedHermitian_eq μ hH w).ge

/-- Coercive norm bound $\mu \|w\|_2 \le \|(\mu I + \mathrm{i} H) w\|_2$ for Hermitian $H$. -/
theorem mul_norm_le_norm_shiftedHermitian {L : ℕ} (μ : ℝ)
    {H : Matrix (Fin L) (Fin L) ℂ} (hH : H.IsHermitian) (w : EuclideanSpace ℂ (Fin L)) :
    μ * ‖w‖ ≤ ‖(shiftedHermitian μ H).toEuclideanLin w‖ := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hcs : μ * ‖w‖ ^ 2 ≤ ‖w‖ * ‖(shiftedHermitian μ H).toEuclideanLin w‖ := calc
      μ * ‖w‖ ^ 2 = (inner ℂ w ((shiftedHermitian μ H).toEuclideanLin w)).re :=
        (re_inner_shiftedHermitian_eq μ hH w).symm
      _ ≤ ‖inner ℂ w ((shiftedHermitian μ H).toEuclideanLin w)‖ := Complex.re_le_norm _
      _ ≤ ‖w‖ * ‖(shiftedHermitian μ H).toEuclideanLin w‖ := norm_inner_le_norm _ _
    exact le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.mpr hw)

/-- For $\mu > 0$ and Hermitian $H$, `shiftedHermitian μ H` is invertible (`IsUnit`). -/
theorem isUnit_shiftedHermitian {L : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {H : Matrix (Fin L) (Fin L) ℂ} (hH : H.IsHermitian) :
    IsUnit (shiftedHermitian μ H) := by
  have hinj : Function.Injective (shiftedHermitian μ H).toEuclideanLin :=
    (injective_iff_map_eq_zero _).mpr fun w hw ↦ norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by simpa [hw] using mul_norm_le_norm_shiftedHermitian μ hH w)
        hμ) (norm_nonneg w))
  let e := LinearEquiv.ofBijective (shiftedHermitian μ H).toEuclideanLin
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let B : Matrix (Fin L) (Fin L) ℂ := (Matrix.toLpLin 2 2).symm e.symm.toLinearMap
  have hMB : shiftedHermitian μ H * B = 1 := (Matrix.toLpLin 2 2).injective <| by
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]; exact LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, B, LinearEquiv.apply_symm_apply, LinearMap.id_apply]
      exact e.apply_symm_apply w
  have hBM : B * shiftedHermitian μ H = 1 := (Matrix.toLpLin 2 2).injective <| by
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]; exact LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, B, LinearEquiv.apply_symm_apply, LinearMap.id_apply]
      exact e.symm_apply_apply w
  exact ⟨⟨shiftedHermitian μ H, B, hMB, hBM⟩, rfl⟩

private lemma shiftedHermitian_mul_inv {L : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {H : Matrix (Fin L) (Fin L) ℂ} (hH : H.IsHermitian) :
    shiftedHermitian μ H * (shiftedHermitian μ H)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shiftedHermitian hμ hH))

private lemma inv_mul_shiftedHermitian {L : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {H : Matrix (Fin L) (Fin L) ℂ} (hH : H.IsHermitian) :
    (shiftedHermitian μ H)⁻¹ * shiftedHermitian μ H = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_shiftedHermitian hμ hH))

/-- Operator norm bound $\|(μ I + \mathrm{i} H)^{-1} w\|_2 \le \mu^{-1} \|w\|_2$. -/
theorem norm_inv_shiftedHermitian_le {L : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {H : Matrix (Fin L) (Fin L) ℂ} (hH : H.IsHermitian) (w : EuclideanSpace ℂ (Fin L)) :
    ‖(shiftedHermitian μ H)⁻¹.toEuclideanLin w‖ ≤ μ⁻¹ * ‖w‖ := by
  let u : EuclideanSpace ℂ (Fin L) := (shiftedHermitian μ H)⁻¹.toEuclideanLin w
  have hu : (shiftedHermitian μ H).toEuclideanLin u = w := by
    change ((shiftedHermitian μ H).toLpLin 2 2 ∘ₗ (shiftedHermitian μ H)⁻¹.toLpLin 2 2) w = w
    rw [← Matrix.toLpLin_mul_same, shiftedHermitian_mul_inv hμ hH, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have hle := mul_norm_le_norm_shiftedHermitian μ hH u
  rw [hu] at hle
  calc ‖u‖ = μ⁻¹ * (μ * ‖u‖) := by field_simp [hμ.ne']
    _ ≤ μ⁻¹ * ‖w‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hμ.le)

/-- Operator norm bound $\|(\mathrm{i} H)(μ I + \mathrm{i} H)^{-1} w\|_2 \le 2 \|w\|_2$. -/
theorem norm_i_mul_inv_shiftedHermitian_le {L : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {H : Matrix (Fin L) (Fin L) ℂ} (hH : H.IsHermitian) (w : EuclideanSpace ℂ (Fin L)) :
    ‖((Complex.I • H) * (shiftedHermitian μ H)⁻¹).toEuclideanLin w‖ ≤ 2 * ‖w‖ := by
  have hmat : (Complex.I • H) * (shiftedHermitian μ H)⁻¹ =
      1 - (μ : ℂ) • (shiftedHermitian μ H)⁻¹ := by
    have h1 : Complex.I • H = shiftedHermitian μ H - (μ : ℂ) • 1 := by
      rw [shiftedHermitian_def]; abel
    rw [h1, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, shiftedHermitian_mul_inv hμ hH]
  have hlin : ((Complex.I • H) * (shiftedHermitian μ H)⁻¹).toEuclideanLin w =
      w - (μ : ℂ) • (shiftedHermitian μ H)⁻¹.toEuclideanLin w := by
    rw [hmat, map_sub, map_smul]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smul_apply]
  rw [hlin]
  calc ‖w - (μ : ℂ) • (shiftedHermitian μ H)⁻¹.toEuclideanLin w‖
      ≤ ‖w‖ + ‖(μ : ℂ) • (shiftedHermitian μ H)⁻¹.toEuclideanLin w‖ := norm_sub_le _ _
    _ = ‖w‖ + μ * ‖(shiftedHermitian μ H)⁻¹.toEuclideanLin w‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hμ.le]
    _ ≤ ‖w‖ + μ * (μ⁻¹ * ‖w‖) := add_le_add_right
        (mul_le_mul_of_nonneg_left (norm_inv_shiftedHermitian_le hμ hH w) hμ.le) _
    _ = 2 * ‖w‖ := by rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]; ring

private lemma inv_shiftedHermitian_fluxSymbolMat_neg (N : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (k : Fin 3 → ℤ) :
    ((shiftedHermitian μ (fluxSymbolMat N (-k)))⁻¹).map (starRingEnd ℂ) =
      (shiftedHermitian μ (fluxSymbolMat N k))⁻¹ := by
  have hM : (shiftedHermitian μ (fluxSymbolMat N (-k))).map (starRingEnd ℂ) =
      shiftedHermitian μ (fluxSymbolMat N k) := by
    ext a b
    have hc : starRingEnd ℂ (fluxSymbolMat N k a b) = fluxSymbolMat N k a b := by
      simpa using congrArg (fun M ↦ M a b) (fluxSymbolMat_map_conj N k)
    simp only [Matrix.map_apply, shiftedHermitian_apply, fluxSymbolMat_neg, Matrix.neg_apply,
      map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, hc]
    split_ifs <;> simp
  have hprod : ((shiftedHermitian μ (fluxSymbolMat N (-k)))⁻¹).map (starRingEnd ℂ) *
      shiftedHermitian μ (fluxSymbolMat N k) = 1 := by
    rw [← hM, ← Matrix.map_mul, inv_mul_shiftedHermitian hμ (isHermitian_fluxSymbolMat N (-k))]
    ext a b; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  calc ((shiftedHermitian μ (fluxSymbolMat N (-k)))⁻¹).map (starRingEnd ℂ)
      = ((shiftedHermitian μ (fluxSymbolMat N (-k)))⁻¹).map (starRingEnd ℂ) *
          (shiftedHermitian μ (fluxSymbolMat N k) * (shiftedHermitian μ (fluxSymbolMat N k))⁻¹) :=
        by rw [shiftedHermitian_mul_inv hμ (isHermitian_fluxSymbolMat N k), Matrix.mul_one]
    _ = (shiftedHermitian μ (fluxSymbolMat N k))⁻¹ := by
        rw [← Matrix.mul_assoc, hprod, Matrix.one_mul]

private def fourierVec {N : ℕ} (h : PNL2 N) (k : Fin 3 → ℤ) : EuclideanSpace ℂ (Fin (pnDim N)) :=
  WithLp.toLp 2 fun b ↦ mFourierCoeff_real (h b) k

private lemma summable_norm_sq_fourierVec {N : ℕ} (h : PNL2 N) :
    Summable fun k : Fin 3 → ℤ ↦ ‖fourierVec h k‖ ^ 2 :=
  (summable_sum fun b _ ↦ (hasSum_sq_mFourierCoeff_real (h b)).summable).congr fun k ↦
    (EuclideanSpace.norm_sq_eq (fourierVec h k)).symm

private lemma norm_sq_pnl2_eq_tsum {N : ℕ} (h : PNL2 N) :
    ‖h‖ ^ 2 = ∑' k : Fin 3 → ℤ, ‖fourierVec h k‖ ^ 2 := by
  rw [PNL2.norm_sq_eq]
  simp_rw [fun a ↦ (hasSum_sq_mFourierCoeff_real (h a)).tsum_eq.symm]
  rw [← Summable.tsum_finsetSum fun a _ ↦ (hasSum_sq_mFourierCoeff_real (h a)).summable]
  exact tsum_congr fun k ↦ (EuclideanSpace.norm_sq_eq (fourierVec h k)).symm

private lemma summable_fourierOpVec {N : ℕ}
    (M : (Fin 3 → ℤ) → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℂ) (C : ℝ)
    (hbound : ∀ k w, ‖(M k).toEuclideanLin w‖ ≤ C * ‖w‖)
    (h : PNL2 N) (a : Fin (pnDim N)) :
    Summable fun k : Fin 3 → ℤ ↦ ‖((M k).toEuclideanLin (fourierVec h k)) a‖ ^ 2 := by
  refine ((summable_norm_sq_fourierVec h).mul_left (C ^ 2)).of_nonneg_of_le
    (fun k ↦ sq_nonneg _) fun k ↦ ?_
  calc ‖((M k).toEuclideanLin (fourierVec h k)) a‖ ^ 2
      ≤ (C * ‖fourierVec h k‖) ^ 2 := by
        gcongr; exact (PiLp.norm_apply_le _ a).trans (hbound k (fourierVec h k))
    _ = C ^ 2 * ‖fourierVec h k‖ ^ 2 := by ring

private def fourierOpComplexLp {N : ℕ}
    (M : (Fin 3 → ℤ) → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℂ) (C : ℝ)
    (hbound : ∀ k w, ‖(M k).toEuclideanLin w‖ ≤ C * ‖w‖)
    (h : PNL2 N) (a : Fin (pnDim N)) : Lp ℂ 2 (volume : Measure T3) :=
  mFourierReprVol.symm ⟨fun k ↦ ((M k).toEuclideanLin (fourierVec h k)) a,
    memℓp_gen (by simpa [Real.rpow_two] using summable_fourierOpVec M C hbound h a)⟩

private lemma mFourierCoeff_reLp_fourierOpComplexLp {N : ℕ}
    (M : (Fin 3 → ℤ) → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℂ) (C : ℝ)
    (hbound : ∀ k w, ‖(M k).toEuclideanLin w‖ ≤ C * ‖w‖)
    (hconj : ∀ k, (M (-k)).map (starRingEnd ℂ) = M k)
    (h : PNL2 N) (k : Fin 3 → ℤ) (a : Fin (pnDim N)) :
    mFourierCoeff_real (reLp (fourierOpComplexLp M C hbound h a)) k =
      ((M k).toEuclideanLin (fourierVec h k)) a := by
  have hc (j : Fin 3 → ℤ) : UnitAddTorus.mFourierCoeff (fourierOpComplexLp M C hbound h a) j =
      ((M j).toEuclideanLin (fourierVec h j)) a := by
    rw [← mFourierReprVol_apply, fourierOpComplexLp, LinearIsometryEquiv.apply_symm_apply]
  have hw := ofRealLp_reLp_eq_of_conj_symm (w := fourierOpComplexLp M C hbound h a) fun j ↦ by
    rw [hc (-j), hc j]
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, fourierVec,
      star_sum, star_mul']
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hm := congrArg (fun X ↦ X a b) (hconj j)
    simp only [Matrix.map_apply, starRingEnd_apply] at hm
    rw [hm, star_mFourierCoeff_real, neg_neg]
  rw [mFourierCoeff_real_apply, hw, hc k]

private def fourierOp {N : ℕ}
    (M : (Fin 3 → ℤ) → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℂ) (C : ℝ)
    (hbound : ∀ k w, ‖(M k).toEuclideanLin w‖ ≤ C * ‖w‖)
    (hconj : ∀ k, (M (-k)).map (starRingEnd ℂ) = M k) : PNL2 N →ₗ[ℝ] PNL2 N where
  toFun h := WithLp.toLp 2 fun a ↦ reLp (fourierOpComplexLp M C hbound h a)
  map_add' h₁ h₂ := by
    apply PiLp.ext; intro a; refine lp_real_eq_of_mFourierCoeff_eq fun k ↦ ?_
    rw [PiLp.add_apply, mFourierCoeff_real_add,
      mFourierCoeff_reLp_fourierOpComplexLp M C hbound hconj (h₁ + h₂),
      mFourierCoeff_reLp_fourierOpComplexLp M C hbound hconj h₁,
      mFourierCoeff_reLp_fourierOpComplexLp M C hbound hconj h₂]
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, fourierVec,
      PiLp.add_apply, mFourierCoeff_real_add, mul_add, Finset.sum_add_distrib]
  map_smul' c h := by
    apply PiLp.ext; intro a; refine lp_real_eq_of_mFourierCoeff_eq fun k ↦ ?_
    rw [RingHom.id_apply, PiLp.smul_apply, mFourierCoeff_real_smul,
      mFourierCoeff_reLp_fourierOpComplexLp M C hbound hconj (c • h),
      mFourierCoeff_reLp_fourierOpComplexLp M C hbound hconj h]
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, fourierVec,
      PiLp.smul_apply, mFourierCoeff_real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring

private lemma norm_fourierOp_le {N : ℕ}
    (M : (Fin 3 → ℤ) → Matrix (Fin (pnDim N)) (Fin (pnDim N)) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k w, ‖(M k).toEuclideanLin w‖ ≤ C * ‖w‖)
    (hconj : ∀ k, (M (-k)).map (starRingEnd ℂ) = M k) (h : PNL2 N) :
    ‖fourierOp M C hbound hconj h‖ ≤ C * ‖h‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg h))).mp ?_
  have hf_eq (k : Fin 3 → ℤ) :
      fourierVec (fourierOp M C hbound hconj h) k = (M k).toEuclideanLin (fourierVec h k) := by
    ext a; exact mFourierCoeff_reLp_fourierOpComplexLp M C hbound hconj h k a
  have hsu : Summable fun k : Fin 3 → ℤ ↦ ‖(M k).toEuclideanLin (fourierVec h k)‖ ^ 2 :=
    (summable_sum fun a _ ↦ summable_fourierOpVec M C hbound h a).congr fun k ↦
      (EuclideanSpace.norm_sq_eq _).symm
  have hle (k : Fin 3 → ℤ) :
      ‖(M k).toEuclideanLin (fourierVec h k)‖ ^ 2 ≤ C ^ 2 * ‖fourierVec h k‖ ^ 2 := by
    calc ‖(M k).toEuclideanLin (fourierVec h k)‖ ^ 2
        ≤ (C * ‖fourierVec h k‖) ^ 2 := by gcongr; exact hbound k (fourierVec h k)
      _ = C ^ 2 * ‖fourierVec h k‖ ^ 2 := by ring
  rw [norm_sq_pnl2_eq_tsum (fourierOp M C hbound hconj h), mul_pow, norm_sq_pnl2_eq_tsum h,
    ← tsum_mul_left]
  simp_rw [hf_eq]
  exact Summable.tsum_le_tsum hle hsu ((summable_norm_sq_fourierVec h).mul_left (C ^ 2))

private lemma conj_i_mul_inv_shiftedHermitian_fluxSymbolMat_neg (N : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (k : Fin 3 → ℤ) :
    ((Complex.I • fluxSymbolMat N (-k)) *
        (shiftedHermitian μ (fluxSymbolMat N (-k)))⁻¹).map (starRingEnd ℂ) =
      (Complex.I • fluxSymbolMat N k) * (shiftedHermitian μ (fluxSymbolMat N k))⁻¹ := by
  rw [Matrix.map_mul, inv_shiftedHermitian_fluxSymbolMat_neg N hμ k]; congr 1; ext i j
  have hc : starRingEnd ℂ (fluxSymbolMat N k i j) = fluxSymbolMat N k i j := by
    simpa using congrArg (fun M ↦ M i j) (fluxSymbolMat_map_conj N k)
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_I,
    fluxSymbolMat_neg, Matrix.neg_apply, map_neg, hc]; ring

/-- Mode-by-mode Fourier resolvent $(\mathbf{A} \cdot \nabla + \mu \mathbf{I})^{-1} :
\mathbf{P}_N L^2 \to \mathbf{P}_N L^2$ for $\mu > 0$. -/
def fluxResolvent (N : ℕ) {μ : ℝ} (hμ : 0 < μ) : PNL2 N →ₗ[ℝ] PNL2 N :=
  fourierOp (fun k ↦ (shiftedHermitian μ (fluxSymbolMat N k))⁻¹) μ⁻¹
    (fun k w ↦ norm_inv_shiftedHermitian_le hμ (isHermitian_fluxSymbolMat N k) w)
    (inv_shiftedHermitian_fluxSymbolMat_neg N hμ)

/-- Associated flux divergence $\mathbf{A} \cdot \nabla (\mathbf{A} \cdot \nabla +
\mu \mathbf{I})^{-1}$ on `PNL2 N` for $\mu > 0$. -/
def fluxResolventDiv (N : ℕ) {μ : ℝ} (hμ : 0 < μ) : PNL2 N →ₗ[ℝ] PNL2 N :=
  fourierOp
    (fun k ↦ (Complex.I • fluxSymbolMat N k) * (shiftedHermitian μ (fluxSymbolMat N k))⁻¹) 2
    (fun k w ↦ norm_i_mul_inv_shiftedHermitian_le hμ (isHermitian_fluxSymbolMat N k) w)
    (conj_i_mul_inv_shiftedHermitian_fluxSymbolMat_neg N hμ)

/-- Fourier coefficients of `fluxResolvent N hμ h`. -/
theorem mFourierCoeff_fluxResolvent (N : ℕ) {μ : ℝ} (hμ : 0 < μ) (h : PNL2 N)
    (k : Fin 3 → ℤ) (a : Fin (pnDim N)) :
    mFourierCoeff_real (fluxResolvent N hμ h a) k =
      ((shiftedHermitian μ (fluxSymbolMat N k))⁻¹.mulVec
        (fun b ↦ mFourierCoeff_real (h b) k)) a :=
  mFourierCoeff_reLp_fourierOpComplexLp _ _ _ (inv_shiftedHermitian_fluxSymbolMat_neg N hμ) h k a

/-- Fourier coefficients of `fluxResolventDiv N hμ h`. -/
theorem mFourierCoeff_fluxResolventDiv (N : ℕ) {μ : ℝ} (hμ : 0 < μ) (h : PNL2 N)
    (k : Fin 3 → ℤ) (a : Fin (pnDim N)) :
    mFourierCoeff_real (fluxResolventDiv N hμ h a) k =
      (((Complex.I • fluxSymbolMat N k) * (shiftedHermitian μ (fluxSymbolMat N k))⁻¹).mulVec
        (fun b ↦ mFourierCoeff_real (h b) k)) a :=
  mFourierCoeff_reLp_fourierOpComplexLp _ _ _
    (conj_i_mul_inv_shiftedHermitian_fluxSymbolMat_neg N hμ) h k a

/-- `fluxResolventDiv N hμ h` is the weak periodic flux divergence of `fluxResolvent N hμ h`. -/
theorem isWeakPeriodicFluxDiv_fluxResolvent (N : ℕ) {μ : ℝ} (hμ : 0 < μ) (h : PNL2 N) :
    IsWeakPeriodicFluxDiv (fluxResolvent N hμ h) (fluxResolventDiv N hμ h) := by
  rw [isWeakPeriodicFluxDiv_iff_mFourierCoeff]; intro k; ext a
  simp only [← mFourierCoeff_real_apply, mFourierCoeff_fluxResolventDiv,
    mFourierCoeff_fluxResolvent, Matrix.mulVec_mulVec]

/-- Resolvent identity $\mathbf{A} \cdot \nabla u + \mu u = h$ for $u =
\mathrm{fluxResolvent}\ N\ h\mu\ h$. -/
theorem fluxResolventDiv_add_smul_fluxResolvent (N : ℕ) {μ : ℝ} (hμ : 0 < μ) (h : PNL2 N) :
    fluxResolventDiv N hμ h + μ • fluxResolvent N hμ h = h := by
  apply PiLp.ext; intro a; refine lp_real_eq_of_mFourierCoeff_eq fun k ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, mFourierCoeff_real_add, mFourierCoeff_real_smul,
    mFourierCoeff_fluxResolventDiv, mFourierCoeff_fluxResolvent]
  have hmat : (Complex.I • fluxSymbolMat N k) * (shiftedHermitian μ (fluxSymbolMat N k))⁻¹ +
      (μ : ℂ) • (shiftedHermitian μ (fluxSymbolMat N k))⁻¹ = 1 := by
    calc _
        = (Complex.I • fluxSymbolMat N k + (μ : ℂ) • 1) *
            (shiftedHermitian μ (fluxSymbolMat N k))⁻¹ := by
          rw [Matrix.add_mul, Matrix.smul_mul (μ : ℂ) 1, Matrix.one_mul]
      _ = 1 := by
          rw [add_comm, ← shiftedHermitian_def]
          exact shiftedHermitian_mul_inv hμ (isHermitian_fluxSymbolMat N k)
  simpa [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using
    congrArg (fun M ↦ (M.mulVec (fun b ↦ mFourierCoeff_real (h b) k)) a) hmat

/-- Existence of weak flux divergence $g$ solving $g + \mu u = h$ for $u =
\mathrm{fluxResolvent}\ N\ h\mu\ h$. -/
theorem exists_isWeakPeriodicFluxDiv_fluxResolvent (N : ℕ) {μ : ℝ} (hμ : 0 < μ) (h : PNL2 N) :
    ∃ g : PNL2 N, IsWeakPeriodicFluxDiv (fluxResolvent N hμ h) g ∧
      g + μ • fluxResolvent N hμ h = h :=
  ⟨fluxResolventDiv N hμ h, isWeakPeriodicFluxDiv_fluxResolvent N hμ h,
    fluxResolventDiv_add_smul_fluxResolvent N hμ h⟩

/-- Resolvent $L^2$ contraction bound `‖fluxResolvent N hμ h‖ ≤ μ⁻¹ * ‖h‖`. -/
theorem norm_fluxResolvent_le (N : ℕ) {μ : ℝ} (hμ : 0 < μ) (h : PNL2 N) :
    ‖fluxResolvent N hμ h‖ ≤ μ⁻¹ * ‖h‖ :=
  norm_fourierOp_le _ (inv_nonneg.mpr hμ.le) _ _ h

/-- Resolvent flux-divergence norm bound `‖fluxResolventDiv N hμ h‖ ≤ 2 * ‖h‖`. -/
theorem norm_fluxResolventDiv_le (N : ℕ) {μ : ℝ} (hμ : 0 < μ) (h : PNL2 N) :
    ‖fluxResolventDiv N hμ h‖ ≤ 2 * ‖h‖ :=
  norm_fourierOp_le _ (by norm_num) _ _ h

/-- Uniqueness for the shifted flux-divergence equation $\mathbf{A} \cdot \nabla u + \mu u = h$
in `PNL2 N`. -/
theorem fluxResolvent_unique {N : ℕ} {μ : ℝ} (hμ : 0 < μ) {u g h : PNL2 N}
    (hdiv : IsWeakPeriodicFluxDiv u g) (heq : g + μ • u = h) :
    u = fluxResolvent N hμ h := by
  have hk := (isWeakPeriodicFluxDiv_iff_mFourierCoeff u g).mp hdiv
  apply PiLp.ext; intro a; refine lp_real_eq_of_mFourierCoeff_eq fun k ↦ ?_
  have hk_eq : (shiftedHermitian μ (fluxSymbolMat N k)).mulVec
      (fun b ↦ mFourierCoeff_real (u b) k) = fun b ↦ mFourierCoeff_real (h b) k := by
    ext b
    have hb := congrArg (fun v : PNL2 N ↦ mFourierCoeff_real (v b) k) heq
    have hgb := congrFun (hk k) b
    simp only [PiLp.add_apply, PiLp.smul_apply, mFourierCoeff_real_add, mFourierCoeff_real_smul,
      ← mFourierCoeff_real_apply] at hb hgb
    rw [hgb] at hb
    rw [show shiftedHermitian μ (fluxSymbolMat N k) =
        Complex.I • fluxSymbolMat N k + (μ : ℂ) • (1 : Matrix _ _ ℂ) by
      rw [shiftedHermitian_def, add_comm], Matrix.add_mulVec]
    simp_rw [Matrix.smul_mulVec]; rw [Matrix.one_mulVec]
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_mulVec] using hb
  have hinv := congrArg (fun v ↦ ((shiftedHermitian μ (fluxSymbolMat N k))⁻¹.mulVec v) a) hk_eq
  rw [Matrix.mulVec_mulVec, inv_mul_shiftedHermitian hμ (isHermitian_fluxSymbolMat N k),
    Matrix.one_mulVec] at hinv
  rw [mFourierCoeff_fluxResolvent, hinv]

end Papers.arxiv_2404_10159
