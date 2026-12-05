module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.Defs
public import Papers.arxiv_2409_16207.GeneralBvM

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2409_16207.DesignSpectral
import Papers.arxiv_2409_16207.GaussianKLBounds
import Papers.arxiv_2409_16207.SpectralSpace
import Papers.arxiv_2409_16207.UniformGaussianSup
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Local Asymptotic Normality (LAN) for the Whittle Linear-Model Pseudo-Likelihood

Establishes positive definiteness and minimum-eigenvalue divergence of `S_n(f₀)`, defines the
standardized LAN score `G_n` and remainder `R_n = R_{n,1} - (1 / 2) R_{n,2}`, proves the
centering identity `θ₀ + S_n^{-1/2} G_n = \hat\theta_n(f₀)` and exact law `G_n ~ N_r(0, I_r)`,
and proves Theorem 4 (`\label{lemma:LANresult}`) of Kirch, Meier, Meyer, and Tang
(`arXiv:2409.16207v1`) under standard Lean axioms.

## Source correspondence (`BvM.tex`, `arXiv:2409.16207v1`)

- `\label{eq_lambda_mintoinfty}` (L690–692): `le_minEigenvalue_whittlePrecision`,
  `tendsto_minEigenvalue_whittlePrecision`.
- L705–707: `whittlePMLE_eq_add_sqrt_inv_whittleLANScore`.
- `\label{lemma:LANresult}` & `\label{eq:logLikRat0}` (L712–764): `whittleLANScore`,
  `whittleLANRem1`, `whittleLANRem2`, `whittleLANRem`, `log_div_whittleLinearPDFReal_eq`,
  `log_div_whittleLinearPDFReal_eq_lan`, `hasLaw_whittleLANScore`,
  `isTight_whittleLANScore_shift`, `bddAbove_whittleLANRem_ratio`, `whittle_lan_theorem`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Matrix Helpers and Whittle Precision Spectrum -/

private theorem toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private theorem toEuclideanLin_add_apply {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x :=
  WithLp.ofLp_injective 2 (Matrix.add_mulVec A B x.ofLp)

private theorem toEuclideanLin_zero_apply {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (0 : Matrix (Fin m) (Fin n) ℝ).toEuclideanLin x = 0 := by
  simp only [Matrix.toEuclideanLin, map_zero, LinearMap.zero_apply]

private theorem toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private theorem inner_toEuclideanLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin u, v⟫ = ⟪u, Aᵀ.toEuclideanLin v⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private theorem inner_toEuclideanLin_diagonal_self {n : ℕ} (d : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (Matrix.diagonal d).toEuclideanLin v⟫ = ∑ k : Fin n, (v k) ^ 2 * d k := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : ((Matrix.diagonal d).toEuclideanLin v) k = d k * v k := by
    change ((Matrix.diagonal d) *ᵥ v.ofLp) k = d k * v k; rw [Matrix.mulVec_diagonal]
  simp only [RCLike.inner_apply, conj_trivial, hk]; ring

private theorem sqrt_det_isUnit_of_posDef {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} (hS : S.PosDef) :
    IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr fun h ↦ by
  have hp := hS.det_pos
  rw [← CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, Matrix.det_mul, h, mul_zero] at hp
  exact lt_irrefl 0 hp

private theorem sqrt_mul_inv_self_of_posDef {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) : CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (CFC.sqrt S) (sqrt_det_isUnit_of_posDef hS)

private theorem inv_mul_sqrt_self_of_posDef {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hS : S.PosDef) : (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
  Matrix.nonsing_inv_mul (CFC.sqrt S) (sqrt_det_isUnit_of_posDef hS)

private theorem transpose_inv_sqrt_of_posSemidef {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} :
    ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial (CFC.sqrt S),
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq]

/-- Symmetry (`IsHermitian`) of the Whittle precision matrix
`S_n(f) = \tilde X_nᵀ D_n(f)⁻¹ \tilde X_n`. -/
theorem isHermitian_whittlePrecision {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (f : SpecFun) :
    (whittlePrecision X f).IsHermitian := by
  rw [whittlePrecision_def]
  exact isHermitian_transpose_mul_mul (freqDesign X)
    ((Matrix.conjTranspose_nonsing_inv (whittleDiag n f)).trans
      (congrArg (·⁻¹) (isHermitian_whittleDiag n f).eq))

/-- Positive definiteness of `whittlePrecision X f` when `(Xᵀ * X).PosDef` and `f > 0` on
`[0, π]`. -/
theorem whittlePrecision_posDef {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ} {f : SpecFun}
    (hgram : (Xᵀ * X).PosDef) (hf : ∀ ω : SpecDom, 0 < f ω) :
    (whittlePrecision X f).PosDef := by
  have hinj : Function.Injective (freqDesign X).mulVec := fun x y hxy ↦ by
    have h0 : (freqDesign X) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    have hdot : (x - y) ⬝ᵥ (Xᵀ * X) *ᵥ (x - y) = 0 := by
      rw [← freqDesign_transpose_mul_self X, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h0, dotProduct_zero]
    by_contra hne
    exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hgram).2 (sub_ne_zero.mpr hne)).ne' hdot
  rw [whittlePrecision_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (whittleDiag_posDef n hf).inv.conjTranspose_mul_mul_same hinj

/-- Positive definiteness of `whittlePrecision X f` when `X` has full column rank `X.rank = r`
and `f > 0` on `[0, π]`. -/
theorem whittlePrecision_posDef_of_rank_eq {n r : ℕ} {X : Matrix (Fin n) (Fin r) ℝ}
    {f : SpecFun} (hrank : X.rank = r) (hf : ∀ ω : SpecDom, 0 < f ω) :
    (whittlePrecision X f).PosDef :=
  whittlePrecision_posDef (by simpa only [Matrix.mul_one] using
    posDef_transpose_mul_mul_of_rank_eq X Matrix.PosDef.one hrank) hf

/-- Spectral lower bound `(2π M)⁻¹ λ_min(Xᵀ X) ≤ λ_min(S_n(f))` when `0 < f ≤ M` on
`[0, π]` (`\label{eq_lambda_mintoinfty}`). -/
theorem le_minEigenvalue_whittlePrecision {n r : ℕ} [NeZero n] [NeZero r]
    (X : Matrix (Fin n) (Fin r) ℝ) {f : SpecFun} {M : ℝ}
    (hf : ∀ ω : SpecDom, 0 < f ω) (hM : ∀ ω : SpecDom, f ω ≤ M) :
    (2 * Real.pi * M)⁻¹ * (isHermitian_gram X).minEigenvalue ≤
      (isHermitian_whittlePrecision X f).minEigenvalue := by
  have hD_pd := whittleDiag_posDef n hf; have hDinv_pd := hD_pd.inv
  have hcf := cfLike_minEigenvalue_ge (freqDesign X) hDinv_pd.posSemidef
  rw [← (isHermitian_whittlePrecision X f).minEigenvalue_congr (whittlePrecision_def X f)
    (isHermitian_transpose_mul_mul (freqDesign X) hDinv_pd.isHermitian)] at hcf
  have hgram_eq := (isHermitian_gram (freqDesign X)).minEigenvalue_congr
    (freqDesign_transpose_mul_self X) (isHermitian_gram X)
  have hDinv_ge : (2 * Real.pi * M)⁻¹ ≤ hDinv_pd.isHermitian.minEigenvalue := by
    rw [hD_pd.minEigenvalue_inv]
    exact inv_anti₀ (hD_pd.minEigenvalue_pos.trans_le
      hD_pd.isHermitian.minEigenvalue_le_maxEigenvalue) (maxEigenvalue_whittleDiag_le hM)
  have hgram_nn : 0 ≤ (isHermitian_gram X).minEigenvalue :=
    (isHermitian_gram X).posSemidef_iff_minEigenvalue_nonneg.mp
      (Matrix.posSemidef_transpose_mul_self X)
  exact ((mul_le_mul_of_nonneg_right hDinv_ge hgram_nn).trans_eq
    (by rw [hgram_eq, mul_comm])).trans hcf

/-- Under `IsDesignMatrixAssump X` and `IsSpectralModelAssump f₀ a`, `whittlePrecision (X n) f₀`
is eventually positive definite and `λ_min(S_n(f₀)) → ∞` (`\label{eq_lambda_mintoinfty}`). -/
theorem tendsto_minEigenvalue_whittlePrecision {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} {f₀ : SpecFun} {a : ℝ}
    (hX : IsDesignMatrixAssump X) (hf₀ : IsSpectralModelAssump f₀ a) :
    (∀ᶠ n in atTop, (whittlePrecision (X n) f₀).PosDef) ∧
      Tendsto (fun n ↦ (isHermitian_whittlePrecision (X n) f₀).minEigenvalue) atTop atTop := by
  obtain ⟨⟨m, M, hm, hfM⟩, _, _, _⟩ := isSpectralModelAssump_iff.mp hf₀
  have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦ hm.trans_le (hfM ω).1
  have hM_pos : 0 < M := hm.trans_le ((hfM zeroSpecDom).1.trans (hfM zeroSpecDom).2)
  obtain ⟨_, _, _, _, hX_ev⟩ := isDesignMatrixAssump_iff_eventually_bounds.mp hX
  refine ⟨hX_ev.mono fun n hn ↦ whittlePrecision_posDef hn.2.2.1 hf₀_pos, ?_⟩
  refine tendsto_atTop_mono' atTop ?_ (Filter.Tendsto.const_mul_atTop
    (inv_pos.mpr (by positivity) : 0 < (2 * Real.pi * M)⁻¹) (tendsto_minEigenvalue_gram_atTop hX))
  filter_upwards [hX_ev] with n hn
  exact @le_minEigenvalue_whittlePrecision _ _ ⟨hn.1.ne'⟩ _ (X n) _ _ hf₀_pos fun ω ↦ (hfM ω).2

/-! ### 2. LAN Score, Remainder, Centering Identity, and Log-Likelihood Expansion -/

/-- Standardized LAN score
`G_n = S_n(f₀)^{-1/2} \tilde X_nᵀ D_n(f₀)⁻¹ (\tilde Z_n - \tilde X_n θ₀)`. -/
def whittleLANScore {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin r) :=
  ((CFC.sqrt (whittlePrecision X f₀))⁻¹ * (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹).toEuclideanLin
    (freqObs z - (freqDesign X).toEuclideanLin θ₀)

/-- Unfolding equation for `whittleLANScore`. -/
theorem whittleLANScore_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun) :
    whittleLANScore X θ₀ f₀ = fun z ↦
      ((CFC.sqrt (whittlePrecision X f₀))⁻¹ * (freqDesign X)ᵀ *
        (whittleDiag n f₀)⁻¹).toEuclideanLin (freqObs z - (freqDesign X).toEuclideanLin θ₀) := by
  rfl

@[simp, grind =]
theorem whittleLANScore_apply {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun) (z : EuclideanSpace ℝ (Fin n)) :
    whittleLANScore X θ₀ f₀ z =
      ((CFC.sqrt (whittlePrecision X f₀))⁻¹ * (freqDesign X)ᵀ *
        (whittleDiag n f₀)⁻¹).toEuclideanLin (freqObs z - (freqDesign X).toEuclideanLin θ₀) := by
  rfl

/-- Measurability of `whittleLANScore X θ₀ f₀`. -/
@[fun_prop]
theorem measurable_whittleLANScore {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun) :
    Measurable (whittleLANScore X θ₀ f₀) := by
  rw [whittleLANScore_def]
  exact ((LinearMap.continuous_of_finiteDimensional _).comp <| by
    rw [freqObs_def]; exact (LinearMap.continuous_of_finiteDimensional _).sub
      continuous_const).measurable

/-- Linear LAN remainder
`R_{n,1}(z, θ, f) = ⟨θ - θ₀, \tilde X_nᵀ (D_n(f)⁻¹ - D_n(f₀)⁻¹) (\tilde Z_n - \tilde X_n θ₀)⟩`. -/
def whittleLANRem1 {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun)
    (z : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) : ℝ :=
  ⟪θ - θ₀, ((freqDesign X)ᵀ * ((whittleDiag n f)⁻¹ - (whittleDiag n f₀)⁻¹)).toEuclideanLin
    (freqObs z - (freqDesign X).toEuclideanLin θ₀)⟫

/-- Unfolding equation for `whittleLANRem1`. -/
theorem whittleLANRem1_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun) :
    whittleLANRem1 X θ₀ f₀ = fun z θ f ↦
      ⟪θ - θ₀, ((freqDesign X)ᵀ * ((whittleDiag n f)⁻¹ - (whittleDiag n f₀)⁻¹)).toEuclideanLin
        (freqObs z - (freqDesign X).toEuclideanLin θ₀)⟫ := by rfl

@[simp, grind =]
theorem whittleLANRem1_apply {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun)
    (z : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) :
    whittleLANRem1 X θ₀ f₀ z θ f =
      ⟪θ - θ₀, ((freqDesign X)ᵀ * ((whittleDiag n f)⁻¹ - (whittleDiag n f₀)⁻¹)).toEuclideanLin
        (freqObs z - (freqDesign X).toEuclideanLin θ₀)⟫ := by rfl

/-- Quadratic LAN remainder
`R_{n,2}(θ, f) = ⟨θ - θ₀, \tilde X_nᵀ (D_n(f)⁻¹ - D_n(f₀)⁻¹) \tilde X_n (θ - θ₀)⟩`. -/
def whittleLANRem2 {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) : ℝ :=
  ⟪θ - θ₀, ((freqDesign X)ᵀ * ((whittleDiag n f)⁻¹ - (whittleDiag n f₀)⁻¹) *
    freqDesign X).toEuclideanLin (θ - θ₀)⟫

/-- Unfolding equation for `whittleLANRem2`. -/
theorem whittleLANRem2_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun) :
    whittleLANRem2 X θ₀ f₀ = fun θ f ↦
      ⟪θ - θ₀, ((freqDesign X)ᵀ * ((whittleDiag n f)⁻¹ - (whittleDiag n f₀)⁻¹) *
        freqDesign X).toEuclideanLin (θ - θ₀)⟫ := by rfl

@[simp, grind =]
theorem whittleLANRem2_apply {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun)
    (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) :
    whittleLANRem2 X θ₀ f₀ θ f =
      ⟪θ - θ₀, ((freqDesign X)ᵀ * ((whittleDiag n f)⁻¹ - (whittleDiag n f₀)⁻¹) *
        freqDesign X).toEuclideanLin (θ - θ₀)⟫ := by rfl

/-- Total LAN remainder `R_n(z, θ, f) = R_{n,1}(z, θ, f) - (1 / 2) R_{n,2}(θ, f)`. -/
def whittleLANRem {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun)
    (z : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) : ℝ :=
  whittleLANRem1 X θ₀ f₀ z θ f - (1 / 2 : ℝ) * whittleLANRem2 X θ₀ f₀ θ f

/-- Unfolding equation for `whittleLANRem`. -/
theorem whittleLANRem_def {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun) :
    whittleLANRem X θ₀ f₀ = fun z θ f ↦
      whittleLANRem1 X θ₀ f₀ z θ f - (1 / 2 : ℝ) * whittleLANRem2 X θ₀ f₀ θ f := by rfl

@[simp, grind =]
theorem whittleLANRem_apply {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun)
    (z : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun) :
    whittleLANRem X θ₀ f₀ z θ f =
      whittleLANRem1 X θ₀ f₀ z θ f - (1 / 2 : ℝ) * whittleLANRem2 X θ₀ f₀ θ f := by rfl

/-- Exact center identity `θ₀ + S_n(f₀)^{-1/2} G_n = \hat\theta_n(f₀)` (`BvM.tex` L706). -/
theorem whittlePMLE_eq_add_sqrt_inv_whittleLANScore {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun} (hS : (whittlePrecision X f₀).PosDef)
    (z : EuclideanSpace ℝ (Fin n)) :
    θ₀ + ((CFC.sqrt (whittlePrecision X f₀))⁻¹).toEuclideanLin (whittleLANScore X θ₀ f₀ z) =
      whittlePMLE X f₀ z := by
  set S := whittlePrecision X f₀
  have hinv_sq : (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
    simpa only [sub_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one] using
      (hS.inv_sub_eq_conjugate 0).symm
  have hS_inv : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [whittleLANScore_apply, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hinv_sq, ← whittleAsympCov_def, map_sub,
    ← toEuclideanLin_mul_apply, Matrix.mul_assoc (whittleAsympCov X f₀ * (freqDesign X)ᵀ)
      (whittleDiag n f₀)⁻¹ (freqDesign X),
    Matrix.mul_assoc (whittleAsympCov X f₀) (freqDesign X)ᵀ ((whittleDiag n f₀)⁻¹ * freqDesign X),
    ← Matrix.mul_assoc (freqDesign X)ᵀ, ← whittlePrecision_def, whittleAsympCov_def, hS_inv,
    toEuclideanLin_one_apply, whittlePMLE_apply, whittleAsympCov_def]
  abel

/-- Intermediate Whittle log-likelihood ratio formula (`\label{eq:logLikRat0}`):
`log (p_W^n(z | θ, f) / p_W^n(z | θ₀, f))` as a linear-plus-quadratic form at fixed `f > 0`. -/
theorem log_div_whittleLinearPDFReal_eq {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ θ : EuclideanSpace ℝ (Fin r)) {f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω)
    (z : EuclideanSpace ℝ (Fin n)) :
    Real.log (whittleLinearPDFReal X θ f z / whittleLinearPDFReal X θ₀ f z) =
      ⟪θ - θ₀, ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin
        (freqObs z - (freqDesign X).toEuclideanLin θ₀)⟫ -
      (1 / 2 : ℝ) * ⟪θ - θ₀, ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹ *
        freqDesign X).toEuclideanLin (θ - θ₀)⟫ := by
  have hD : (whittleDiag n f).PosDef := whittleDiag_posDef n hf
  set μ₀ := (freqDesign X).toEuclideanLin θ₀; set μ₁ := (freqDesign X).toEuclideanLin θ
  have h2 := two_mul_log_div_multivariateGaussianPDFReal μ₀ μ₁ hD hD (freqObs z)
  simp only [sub_self, toEuclideanLin_zero_apply, inner_zero_right, zero_add] at h2
  have hμ : μ₀ - μ₁ = -((freqDesign X).toEuclideanLin (θ - θ₀)) := by rw [map_sub]; abel
  have h1 : ⟪μ₀ - μ₁, (whittleDiag n f)⁻¹.toEuclideanLin (freqObs z - μ₀)⟫ =
      -⟪θ - θ₀, ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin
        (freqObs z - (freqDesign X).toEuclideanLin θ₀)⟫ := by
    rw [hμ, inner_neg_left, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply]
  have hq : ⟪μ₀ - μ₁, (whittleDiag n f)⁻¹.toEuclideanLin (μ₀ - μ₁)⟫ =
      ⟪θ - θ₀, ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹ * freqDesign X).toEuclideanLin
        (θ - θ₀)⟫ := by
    rw [hμ, map_neg, inner_neg_left, inner_neg_right, neg_neg, inner_toEuclideanLin_left,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  rw [← inv_div (whittleLinearPDFReal X θ₀ f z), Real.log_inv, whittleLinearPDFReal_apply,
    whittleLinearPDFReal_apply]
  rw [h1, hq] at h2; linarith

/-- Exact LAN log-likelihood ratio expansion (`\label{lemma:LANresult}`, `BvM.tex` L715–718)
around `(θ₀, f₀)` with score `whittleLANScore` and remainder `whittleLANRem`. -/
theorem log_div_whittleLinearPDFReal_eq_lan {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ θ : EuclideanSpace ℝ (Fin r)) {f₀ f : SpecFun} (hf : ∀ ω : SpecDom, 0 < f ω)
    (hS : (whittlePrecision X f₀).PosDef) (z : EuclideanSpace ℝ (Fin n)) :
    Real.log (whittleLinearPDFReal X θ f z / whittleLinearPDFReal X θ₀ f z) =
      ⟪θ - θ₀, (CFC.sqrt (whittlePrecision X f₀)).toEuclideanLin
        (whittleLANScore X θ₀ f₀ z)⟫ -
      (1 / 2 : ℝ) * ⟪θ - θ₀, (whittlePrecision X f₀).toEuclideanLin (θ - θ₀)⟫ +
      whittleLANRem X θ₀ f₀ z θ f := by
  rw [log_div_whittleLinearPDFReal_eq X θ₀ θ hf z, whittleLANRem_apply, whittleLANRem1_apply,
    whittleLANRem2_apply]
  set S := whittlePrecision X f₀; set ξ₀ := freqObs z - (freqDesign X).toEuclideanLin θ₀
  have hscore : (CFC.sqrt S).toEuclideanLin (whittleLANScore X θ₀ f₀ z) =
      ((freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹).toEuclideanLin ξ₀ := by
    rw [whittleLANScore_apply, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, sqrt_mul_inv_self_of_posDef hS, Matrix.one_mul]
  have hl : ⟪θ - θ₀, ((freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹).toEuclideanLin ξ₀⟫ +
      ⟪θ - θ₀, ((freqDesign X)ᵀ * ((whittleDiag n f)⁻¹ - (whittleDiag n f₀)⁻¹)).toEuclideanLin
        ξ₀⟫ = ⟪θ - θ₀, ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin ξ₀⟫ := by
    rw [← inner_add_right, ← toEuclideanLin_add_apply, ← Matrix.mul_add, add_sub_cancel]
  have hq : ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫ + ⟪θ - θ₀, ((freqDesign X)ᵀ *
      ((whittleDiag n f)⁻¹ - (whittleDiag n f₀)⁻¹) * freqDesign X).toEuclideanLin (θ - θ₀)⟫ =
      ⟪θ - θ₀, ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹ * freqDesign X).toEuclideanLin
        (θ - θ₀)⟫ := by
    rw [← inner_add_right, show S = (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ * freqDesign X from
      whittlePrecision_def X f₀, ← toEuclideanLin_add_apply, ← Matrix.add_mul, ← Matrix.mul_add,
      add_sub_cancel]
  rw [hscore]; linarith

/-! ### 3. Exact Standard-Normal Law and Tightness of the LAN Score -/

/-- Under `P_W^n(· | θ₀, f₀)` with `f₀ > 0` and `S_n(f₀).PosDef`, `whittleLANScore X θ₀ f₀` is
exact standard multivariate Gaussian `N_r(0, I_r)`. -/
theorem hasLaw_whittleLANScore {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun} (hS : (whittlePrecision X f₀).PosDef)
    (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω) :
    HasLaw (whittleLANScore X θ₀ f₀) (ProbabilityTheory.multivariateGaussian 0 1)
      (whittleLinearLaw X θ₀ f₀) := by
  refine ⟨(measurable_whittleLANScore X θ₀ f₀).aemeasurable, ?_⟩
  set S := whittlePrecision X f₀
  set L : Matrix (Fin r) (Fin n) ℝ := (CFC.sqrt S)⁻¹ * (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹
  set c : EuclideanSpace ℝ (Fin r) := -(L.toEuclideanLin ((freqDesign X).toEuclideanLin θ₀))
  have hcomp : whittleLANScore X θ₀ f₀ = (fun y ↦ L.toEuclideanLin y + c) ∘ freqObs := by
    ext z; simp only [Function.comp_apply, whittleLANScore_apply, c, L, S]
    rw [map_sub, sub_eq_add_neg]
  have hmeas_aff : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ L.toEuclideanLin y + c) :=
    ((LinearMap.continuous_of_finiteDimensional L.toEuclideanLin).add continuous_const).measurable
  have hD₀_pd : (whittleDiag n f₀).PosDef := whittleDiag_posDef n hf₀
  have hD₀_inv_mul : (whittleDiag n f₀)⁻¹ * whittleDiag n f₀ = 1 :=
    Matrix.nonsing_inv_mul (whittleDiag n f₀) (isUnit_iff_ne_zero.mpr hD₀_pd.det_pos.ne')
  have hD₀_inv_tr : ((whittleDiag n f₀)⁻¹)ᵀ = (whittleDiag n f₀)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      (isHermitian_whittleDiag n f₀).eq]
  have hcov : L * whittleDiag n f₀ * Lᵀ = 1 := by
    have hLT : Lᵀ = (whittleDiag n f₀)⁻¹ * freqDesign X * (CFC.sqrt S)⁻¹ := by
      simp only [L, Matrix.transpose_mul, Matrix.transpose_transpose, hD₀_inv_tr,
        transpose_inv_sqrt_of_posSemidef, Matrix.mul_assoc]
    have hS_sq : (freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ * freqDesign X =
        CFC.sqrt S * CFC.sqrt S :=
      (whittlePrecision_def X f₀).symm.trans (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg).symm
    rw [hLT, show L * whittleDiag n f₀ * ((whittleDiag n f₀)⁻¹ * freqDesign X * (CFC.sqrt S)⁻¹) =
        (CFC.sqrt S)⁻¹ * (freqDesign X)ᵀ * ((whittleDiag n f₀)⁻¹ * whittleDiag n f₀) *
          ((whittleDiag n f₀)⁻¹ * freqDesign X * (CFC.sqrt S)⁻¹) by
        simp only [L, Matrix.mul_assoc], hD₀_inv_mul, Matrix.mul_one,
      show (CFC.sqrt S)⁻¹ * (freqDesign X)ᵀ *
          ((whittleDiag n f₀)⁻¹ * freqDesign X * (CFC.sqrt S)⁻¹) = (CFC.sqrt S)⁻¹ *
          ((freqDesign X)ᵀ * (whittleDiag n f₀)⁻¹ * freqDesign X) * (CFC.sqrt S)⁻¹ by
        simp only [Matrix.mul_assoc], hS_sq,
      ← Matrix.mul_assoc (CFC.sqrt S)⁻¹ (CFC.sqrt S) (CFC.sqrt S),
      inv_mul_sqrt_self_of_posDef hS, Matrix.one_mul, sqrt_mul_inv_self_of_posDef hS]
  rw [hcomp, ← Measure.map_map hmeas_aff (by rw [freqObs_def]; exact
      (LinearMap.continuous_of_finiteDimensional _).measurable),
    map_freqObs_whittleLinearLaw, whittleFreqLaw_def,
    TauCeti.Probability.map_affine_multivariateGaussian _ hD₀_pd.posSemidef L c,
    add_neg_cancel, hcov]

/-- Shifted tightness of `(G_n)_{n ≥ N₀}` under `P_W^n(· | θ₀, f₀)`: its range is the singleton
`{N_r(0, I_r)}`. -/
theorem isTight_whittleLANScore_shift {r : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun} (hf₀ : ∀ ω : SpecDom, 0 < f₀ ω)
    (N₀ : ℕ) (hS : ∀ n ≥ N₀, (whittlePrecision (X n) f₀).PosDef) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      (whittleLinearLaw (X (n + N₀)) θ₀ f₀).map (whittleLANScore (X (n + N₀)) θ₀ f₀)) := by
  refine (isTightMeasureSet_singleton
    (μ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) 1)).subset ?_
  rintro _ ⟨n, rfl⟩; rw [Set.mem_singleton_iff]
  exact (hasLaw_whittleLANScore (X (n + N₀)) θ₀ (hS (n + N₀) (Nat.le_add_left N₀ n)) hf₀).map_eq

/-! ### 4. Uniform Remainder Bounds and Theorem 4 (`\label{lemma:LANresult}`) -/

section UniformRemainder

open scoped Matrix.Norms.Frobenius

private theorem abs_whittleLANRem2_le {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ f : SpecFun} {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hf₀ : ∀ ω : SpecDom, τ₀ ≤ f₀ ω) (hf : ∀ ω : SpecDom, τ₀ ≤ f ω)
    (θ : EuclideanSpace ℝ (Fin r)) :
    |whittleLANRem2 X θ₀ f₀ θ f| ≤
      (‖f - f₀‖ / τ₀) * ⟪θ - θ₀, (whittlePrecision X f₀).toEuclideanLin (θ - θ₀)⟫ := by
  have hf_pos := fun ω ↦ hτ₀.trans_le (hf ω); have hf₀_pos := fun ω ↦ hτ₀.trans_le (hf₀ ω)
  set v : EuclideanSpace ℝ (Fin n) := (freqDesign X).toEuclideanLin (θ - θ₀)
  have hdiag_diff : (whittleDiag n f)⁻¹ - (whittleDiag n f₀)⁻¹ = Matrix.diagonal fun k : Fin n ↦
      (2 * Real.pi * f (whittleFreq n k))⁻¹ - (2 * Real.pi * f₀ (whittleFreq n k))⁻¹ := by
    rw [whittleDiag_inv n hf_pos, whittleDiag_inv n hf₀_pos]
    ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring
  have hrem2_eq : whittleLANRem2 X θ₀ f₀ θ f = ∑ k : Fin n, (v k) ^ 2 *
      ((2 * Real.pi * f (whittleFreq n k))⁻¹ - (2 * Real.pi * f₀ (whittleFreq n k))⁻¹) := by
    rw [whittleLANRem2_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      ← inner_toEuclideanLin_left, hdiag_diff, inner_toEuclideanLin_diagonal_self]
  have hprec_eq : ⟪θ - θ₀, (whittlePrecision X f₀).toEuclideanLin (θ - θ₀)⟫ =
      ∑ k : Fin n, (v k) ^ 2 * (2 * Real.pi * f₀ (whittleFreq n k))⁻¹ := by
    rw [whittlePrecision_def, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      ← inner_toEuclideanLin_left, whittleDiag_inv n hf₀_pos, inner_toEuclideanLin_diagonal_self]
  rw [hrem2_eq, hprec_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  set a := f (whittleFreq n k); set b := f₀ (whittleFreq n k)
  have ha_pos : 0 < a := hf_pos _; have hb_pos : 0 < b := hf₀_pos _
  have hsub_inv : |(2 * Real.pi * a)⁻¹ - (2 * Real.pi * b)⁻¹| ≤
      (‖f - f₀‖ / τ₀) * (2 * Real.pi * b)⁻¹ := by
    have hdiff : (2 * Real.pi * a)⁻¹ - (2 * Real.pi * b)⁻¹ =
        (b - a) / a * (2 * Real.pi * b)⁻¹ := by have hpi := Real.pi_ne_zero; field_simp
    rw [hdiff, abs_mul, abs_div, abs_sub_comm b a, abs_of_pos ha_pos,
      abs_of_pos (by positivity : 0 < (2 * Real.pi * b)⁻¹)]
    have hab_le : |a - b| ≤ ‖f - f₀‖ :=
      Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (f - f₀) (whittleFreq n k)
    exact mul_le_mul_of_nonneg_right ((div_le_div_iff₀ ha_pos hτ₀).mpr
      (mul_le_mul hab_le (hf (whittleFreq n k)) hτ₀.le (norm_nonneg _))) (by positivity)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (v k))]
  exact (mul_le_mul_of_nonneg_left hsub_inv (sq_nonneg _)).trans_eq (by ring)

private noncomputable def whittleWeight {r : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ)
    (f₀ : SpecFun) (n : ℕ) (g : SpecFun) : Matrix (Fin r) (Fin n) ℝ := by
  classical
  exact if (whittlePrecision (X n) f₀).PosDef then
    (CFC.sqrt (whittlePrecision (X n) f₀))⁻¹ * (freqDesign (X n))ᵀ * (whittleDiag n g)⁻¹
  else 0

private theorem whittleWeight_frobenius_lipschitz {r : ℕ}
    (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ) {f₀ : SpecFun} {τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁) (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁)
    (n : ℕ) {f g : SpecFun} (hf : f ∈ specTruncSet τ₀ τ₁) (hg : g ∈ specTruncSet τ₀ τ₁) :
    ‖whittleWeight X f₀ n f - whittleWeight X f₀ n g‖ ≤
      Real.sqrt ((r : ℝ) * τ₁ / (2 * Real.pi * τ₀ ^ 4)) * ‖f - g‖ := by
  classical
  have hC_nn : 0 ≤ (r : ℝ) * τ₁ / (2 * Real.pi * τ₀ ^ 4) := by
    have hτ₁ : 0 < τ₁ := hτ₀.trans_le hτ₀₁; positivity
  by_cases hS : (whittlePrecision (X n) f₀).PosDef
  · have hf₀_mem := mem_specTruncSet_iff.mp hf₀; have hf_mem := mem_specTruncSet_iff.mp hf
    have hg_mem := mem_specTruncSet_iff.mp hg
    have hf_pos := fun ω ↦ hτ₀.trans_le (hf_mem.2.1 ω)
    have hg_pos := fun ω ↦ hτ₀.trans_le (hg_mem.2.1 ω)
    have hf₀_pos := fun ω ↦ hτ₀.trans_le (hf₀_mem.2.1 ω)
    set S := whittlePrecision (X n) f₀
    set B : Matrix (Fin r) (Fin n) ℝ := (CFC.sqrt S)⁻¹ * (freqDesign (X n))ᵀ
    set d : Fin n → ℝ := fun k ↦
      (2 * Real.pi * f (whittleFreq n k))⁻¹ - (2 * Real.pi * g (whittleFreq n k))⁻¹
    have hW_if : ∀ h : SpecFun, whittleWeight X f₀ n h = B * (whittleDiag n h)⁻¹ := fun h ↦ by
      dsimp only [whittleWeight]; rw [ite_eq_left_iff.mpr fun h' ↦ absurd hS h']
    have hW_diff : whittleWeight X f₀ n f - whittleWeight X f₀ n g = B * Matrix.diagonal d := by
      rw [hW_if f, hW_if g, whittleDiag_inv n hf_pos, whittleDiag_inv n hg_pos, ← Matrix.mul_sub]
      congr 1; ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring
    have hB_gram : B * (whittleDiag n f₀)⁻¹ * Bᵀ = 1 := by
      have hBT : Bᵀ = freqDesign (X n) * (CFC.sqrt S)⁻¹ := by
        simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose,
          transpose_inv_sqrt_of_posSemidef]
      have hS_sq : (freqDesign (X n))ᵀ * (whittleDiag n f₀)⁻¹ * freqDesign (X n) =
          CFC.sqrt S * CFC.sqrt S :=
        (whittlePrecision_def (X n) f₀).symm.trans
          (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg).symm
      rw [hBT, show B * (whittleDiag n f₀)⁻¹ * (freqDesign (X n) * (CFC.sqrt S)⁻¹) =
          (CFC.sqrt S)⁻¹ * ((freqDesign (X n))ᵀ * (whittleDiag n f₀)⁻¹ * freqDesign (X n)) *
            (CFC.sqrt S)⁻¹ by simp only [B, Matrix.mul_assoc], hS_sq,
        ← Matrix.mul_assoc (CFC.sqrt S)⁻¹ (CFC.sqrt S) (CFC.sqrt S),
        inv_mul_sqrt_self_of_posDef hS, Matrix.one_mul, sqrt_mul_inv_self_of_posDef hS]
    have hnorm_sq : ‖whittleWeight X f₀ n f - whittleWeight X f₀ n g‖ ^ 2 =
        ∑ i : Fin r, ∑ k : Fin n, (B i k) ^ 2 * (d k) ^ 2 := by
      rw [hW_diff, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_diagonal, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow]
    have hd_sq : ∀ k : Fin n, (d k) ^ 2 ≤
        (τ₁ / (2 * Real.pi * τ₀ ^ 4) * ‖f - g‖ ^ 2) *
          (2 * Real.pi * f₀ (whittleFreq n k))⁻¹ := fun k ↦ by
      set a := f (whittleFreq n k); set b := g (whittleFreq n k); set c := f₀ (whittleFreq n k)
      have ha_pos : 0 < a := hf_pos _; have hb_pos : 0 < b := hg_pos _
      have hc_pos : 0 < c := hf₀_pos _
      have hc_le : c ≤ τ₁ := (le_abs_self c).trans <| (Real.norm_eq_abs c ▸
        f₀.norm_coe_le_norm (whittleFreq n k)).trans ((norm_le_specLipNorm f₀).trans hf₀_mem.2.2)
      have hab_diff : |d k| ≤ ‖f - g‖ / (2 * Real.pi * τ₀ ^ 2) := by
        have hdiff : d k = (b - a) / (2 * Real.pi * a * b) := by
          dsimp only [d]; change (2 * Real.pi * a)⁻¹ - (2 * Real.pi * b)⁻¹ = _
          have hpi := Real.pi_ne_zero; have ha_ne := ha_pos.ne'; have hb_ne := hb_pos.ne'
          field_simp
        rw [hdiff, abs_div, abs_sub_comm b a, abs_of_pos (by positivity : 0 < 2 * Real.pi * a * b)]
        have hden : 2 * Real.pi * τ₀ ^ 2 ≤ 2 * Real.pi * a * b := by
          have : τ₀ ^ 2 ≤ a * b :=
            sq τ₀ ▸ mul_le_mul (hf_mem.2.1 _) (hg_mem.2.1 _) hτ₀.le ha_pos.le
          nlinarith [Real.pi_pos]
        exact div_le_div₀ (norm_nonneg _) (Real.norm_eq_abs _ ▸
          ContinuousMap.norm_coe_le_norm (f - g) (whittleFreq n k)) (by positivity) hden
      have hsq1 : (d k) ^ 2 ≤ ‖f - g‖ ^ 2 / ((2 * Real.pi) ^ 2 * τ₀ ^ 4) := by
        rw [← sq_abs (d k)]; exact (pow_le_pow_left₀ (abs_nonneg _) hab_diff 2).trans_eq (by ring)
      have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      exact hsq1.trans <| (by field_simp : ‖f - g‖ ^ 2 / ((2 * Real.pi) ^ 2 * τ₀ ^ 4) =
        (c / (2 * Real.pi * τ₀ ^ 4) * ‖f - g‖ ^ 2) * (2 * Real.pi * c)⁻¹).trans_le (by gcongr)
    have hdiag_sum : ∀ i : Fin r,
        ∑ k : Fin n, (B i k) ^ 2 * (2 * Real.pi * f₀ (whittleFreq n k))⁻¹ = 1 := fun i ↦ by
      have h1 := congrFun (congrFun hB_gram i) i
      rw [Matrix.one_apply_eq, Matrix.mul_apply] at h1; rw [← h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [whittleDiag_inv n hf₀_pos, Matrix.mul_diagonal, Matrix.transpose_apply]; ring
    have hsq_le : ‖whittleWeight X f₀ n f - whittleWeight X f₀ n g‖ ^ 2 ≤
        ((r : ℝ) * τ₁ / (2 * Real.pi * τ₀ ^ 4)) * ‖f - g‖ ^ 2 :=
      calc ‖whittleWeight X f₀ n f - whittleWeight X f₀ n g‖ ^ 2
          = ∑ i : Fin r, ∑ k : Fin n, (B i k) ^ 2 * (d k) ^ 2 := hnorm_sq
        _ ≤ ∑ i : Fin r, ∑ k : Fin n, (B i k) ^ 2 * ((τ₁ / (2 * Real.pi * τ₀ ^ 4) *
              ‖f - g‖ ^ 2) * (2 * Real.pi * f₀ (whittleFreq n k))⁻¹) := Finset.sum_le_sum
            fun i _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hd_sq k) (sq_nonneg _)
        _ = (τ₁ / (2 * Real.pi * τ₀ ^ 4) * ‖f - g‖ ^ 2) * ∑ i : Fin r, ∑ k : Fin n,
              (B i k) ^ 2 * (2 * Real.pi * f₀ (whittleFreq n k))⁻¹ := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ((r : ℝ) * τ₁ / (2 * Real.pi * τ₀ ^ 4)) * ‖f - g‖ ^ 2 := by
            simp_rw [hdiag_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]; ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) <| by
      rw [mul_pow, Real.sq_sqrt hC_nn]; exact hsq_le
  · have hW0 : ∀ h : SpecFun, whittleWeight X f₀ n h = 0 := fun h ↦ by
      dsimp only [whittleWeight]; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hS]
    rw [hW0 f, hW0 g, sub_self, norm_zero]; exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

private theorem whittleLANRem_ratio_le {r : ℕ} (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun} {τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁) (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁) (n : ℕ)
    (hS : (whittlePrecision (X n) f₀).PosDef) (z : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin r)) {f : SpecFun} (hf : f ∈ nuisanceConcSet τ₀ τ₁ f₀ n) :
    |whittleLANRem (X n) θ₀ f₀ z θ f| /
        (1 + ⟪θ - θ₀, (whittlePrecision (X n) f₀).toEuclideanLin (θ - θ₀)⟫) ≤
      (1 / 2 : ℝ) * nuisanceLinSup τ₀ τ₁ f₀ (whittleWeight X f₀ n)
          (fun w ↦ freqObs w - (freqDesign (X n)).toEuclideanLin θ₀) z +
        (1 / 2 : ℝ) * ((1 / Real.log (n : ℝ)) / τ₀) := by
  classical
  set S := whittlePrecision (X n) f₀; set R := CFC.sqrt S
  set ξ₀ := freqObs z - (freqDesign (X n)).toEuclideanLin θ₀
  set q := ⟪θ - θ₀, S.toEuclideanLin (θ - θ₀)⟫
  have hf₀_mem := mem_specTruncSet_iff.mp hf₀; have hf_mem := mem_nuisanceConcSet_iff.mp hf
  have hR_tr : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  have hq_eq : q = ‖R.toEuclideanLin (θ - θ₀)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, hR_tr,
      ← toEuclideanLin_mul_apply, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  have hq_nn : 0 ≤ q := hq_eq ▸ sq_nonneg _
  have hR1_eq : whittleLANRem1 (X n) θ₀ f₀ z θ f = ⟪R.toEuclideanLin (θ - θ₀),
      (whittleWeight X f₀ n f - whittleWeight X f₀ n f₀).toEuclideanLin ξ₀⟫ := by
    have hW_if : ∀ g : SpecFun, whittleWeight X f₀ n g = R⁻¹ * (freqDesign (X n))ᵀ *
        (whittleDiag n g)⁻¹ := fun g ↦ by
      dsimp only [whittleWeight]; rw [ite_eq_left_iff.mpr fun h' ↦ absurd hS h']
    have hfac : R * (whittleWeight X f₀ n f - whittleWeight X f₀ n f₀) =
        (freqDesign (X n))ᵀ * ((whittleDiag n f)⁻¹ - (whittleDiag n f₀)⁻¹) := by
      rw [hW_if f, hW_if f₀, ← Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        sqrt_mul_inv_self_of_posDef hS, Matrix.one_mul]
    rw [whittleLANRem1_apply, ← hfac, toEuclideanLin_mul_apply]; symm
    rw [inner_toEuclideanLin_left, hR_tr]
  have hR1_abs : |whittleLANRem1 (X n) θ₀ f₀ z θ f| ≤ Real.sqrt q *
      ‖(whittleWeight X f₀ n f - whittleWeight X f₀ n f₀).toEuclideanLin ξ₀‖ := by
    rw [hR1_eq, ← show ‖R.toEuclideanLin (θ - θ₀)‖ = Real.sqrt q by
      rw [hq_eq, Real.sqrt_sq (norm_nonneg _)]]; exact abs_real_inner_le_norm _ _
  have hsup_ge : ‖(whittleWeight X f₀ n f - whittleWeight X f₀ n f₀).toEuclideanLin ξ₀‖ ≤
      nuisanceLinSup τ₀ τ₁ f₀ (whittleWeight X f₀ n)
        (fun w ↦ freqObs w - (freqDesign (X n)).toEuclideanLin θ₀) z := by
    rw [nuisanceLinSup_apply]
    exact le_csSup (bddAbove_nuisanceLinSet
      (fun w ↦ freqObs w - (freqDesign (X n)).toEuclideanLin θ₀) hf₀ (Real.sqrt_nonneg _)
      (fun g₁ hg₁ g₂ hg₂ ↦ whittleWeight_frobenius_lipschitz X hτ₀ hτ₀₁ hf₀ n hg₁ hg₂) z)
      ⟨f, hf, rfl⟩
  have hR2_abs : |whittleLANRem2 (X n) θ₀ f₀ θ f| ≤ ((1 / Real.log (n : ℝ)) / τ₀) * q :=
    (abs_whittleLANRem2_le (X n) θ₀ hτ₀ hf₀_mem.2.1 (mem_specTruncSet_iff.mp hf_mem.1).2.1 θ).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hf_mem.2 hτ₀.le) hq_nn)
  have hsqrt_div : Real.sqrt q / (1 + q) ≤ 1 / 2 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith [sq_nonneg (1 - Real.sqrt q), Real.sq_sqrt hq_nn])
  have hlog_nn : 0 ≤ (1 / Real.log (n : ℝ)) / τ₀ := div_nonneg (one_div_nonneg.mpr (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hn))) hτ₀.le
  have htri : |whittleLANRem (X n) θ₀ f₀ z θ f| ≤ |whittleLANRem1 (X n) θ₀ f₀ z θ f| +
      (1 / 2 : ℝ) * |whittleLANRem2 (X n) θ₀ f₀ θ f| := (whittleLANRem_apply _ _ _ _ _ _ ▸
    abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
  calc |whittleLANRem (X n) θ₀ f₀ z θ f| / (1 + q)
      ≤ |whittleLANRem1 (X n) θ₀ f₀ z θ f| / (1 + q) +
          (1 / 2 : ℝ) * (|whittleLANRem2 (X n) θ₀ f₀ θ f| / (1 + q)) :=
        (div_le_div_of_nonneg_right htri (by linarith)).trans_eq (by ring)
    _ ≤ (Real.sqrt q / (1 + q)) *
          ‖(whittleWeight X f₀ n f - whittleWeight X f₀ n f₀).toEuclideanLin ξ₀‖ +
          (1 / 2 : ℝ) * (((1 / Real.log (n : ℝ)) / τ₀) * (q / (1 + q))) :=
        add_le_add ((div_le_div_of_nonneg_right hR1_abs (by linarith)).trans_eq (by ring))
          (mul_le_mul_of_nonneg_left
            ((div_le_div_of_nonneg_right hR2_abs (by linarith)).trans_eq (by ring)) (by norm_num))
    _ ≤ (1 / 2 : ℝ) * nuisanceLinSup τ₀ τ₁ f₀ (whittleWeight X f₀ n)
            (fun w ↦ freqObs w - (freqDesign (X n)).toEuclideanLin θ₀) z +
          (1 / 2 : ℝ) * ((1 / Real.log (n : ℝ)) / τ₀) :=
        add_le_add (mul_le_mul hsqrt_div hsup_ge (norm_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right hlog_nn ((div_le_one (by linarith)).mpr (by linarith)))
            (by norm_num))

/-- Pointwise boundedness (`BddAbove`) of the scaled LAN remainder ratio over
`thetaConcSet Set.univ θ₀ (whittlePrecision X f₀) _ ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n`. -/
theorem bddAbove_whittleLANRem_ratio {n r : ℕ} [NeZero r]
    (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r))
    {f₀ : SpecFun} {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁)
    (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁) (hS : (whittlePrecision X f₀).PosDef)
    (z : EuclideanSpace ℝ (Fin n)) :
    BddAbove ((fun q : EuclideanSpace ℝ (Fin r) × SpecFun ↦
      |whittleLANRem X θ₀ f₀ z q.1 q.2| /
        (1 + ⟪q.1 - θ₀, (whittlePrecision X f₀).toEuclideanLin (q.1 - θ₀)⟫)) ''
      (thetaConcSet Set.univ θ₀ (whittlePrecision X f₀) (isHermitian_whittlePrecision X f₀) ×ˢ
        nuisanceConcSet τ₀ τ₁ f₀ n)) := by
  let Xseq : (k : ℕ) → Matrix (Fin k) (Fin r) ℝ := fun k ↦ if hk : k = n then hk ▸ X else 0
  have hS' : (whittlePrecision (Xseq n) f₀).PosDef := by simpa [Xseq] using hS
  refine ⟨(1 / 2 : ℝ) * nuisanceLinSup τ₀ τ₁ f₀ (whittleWeight Xseq f₀ n)
      (fun w ↦ freqObs w - (freqDesign X).toEuclideanLin θ₀) z +
    (1 / 2 : ℝ) * ((1 / Real.log (n : ℝ)) / τ₀), ?_⟩
  rintro _ ⟨⟨θ, f⟩, ⟨_, hf⟩, rfl⟩
  simpa [Xseq] using whittleLANRem_ratio_le Xseq θ₀ hτ₀ hτ₀₁ hf₀ n hS' z θ hf

/-- **Theorem 4 (`\label{lemma:LANresult}`)**: Under the standing model assumptions
`HasBvMLinearModelSetup`, `whittlePrecision (X n) f₀` is eventually positive definite, the exact
LAN log-likelihood ratio identity holds uniformly for `f ∈ specTruncSet τ₀ τ₁`, the score
`whittleLANScore (X n) θ₀ f₀` is eventually `N_r(0, I_r)` (hence shifted-tight), and `lanRemSup`
converges to `0` in `whittleLinearLaw (X n) θ₀ f₀`-probability. -/
theorem whittle_lan_theorem {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))}
    {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (h_setup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁) :
    (∃ N₀ : ℕ, (∀ n ≥ N₀, (whittlePrecision (X n) f₀).PosDef) ∧
      IsTightMeasureSet (Set.range fun n : ℕ ↦
        (whittleLinearLaw (X (n + N₀)) θ₀ f₀).map (whittleLANScore (X (n + N₀)) θ₀ f₀))) ∧
      (∀ᶠ n in atTop,
        (whittlePrecision (X n) f₀).PosDef ∧
        HasLaw (whittleLANScore (X n) θ₀ f₀) (ProbabilityTheory.multivariateGaussian 0 1)
          (whittleLinearLaw (X n) θ₀ f₀) ∧
        (∀ z (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun), f ∈ specTruncSet τ₀ τ₁ →
          Real.log (whittleLinearPDFReal (X n) θ f z / whittleLinearPDFReal (X n) θ₀ f z) =
            ⟪θ - θ₀, (CFC.sqrt (whittlePrecision (X n) f₀)).toEuclideanLin
              (whittleLANScore (X n) θ₀ f₀ z)⟫ -
              (1 / 2 : ℝ) * ⟪θ - θ₀, (whittlePrecision (X n) f₀).toEuclideanLin (θ - θ₀)⟫ +
              whittleLANRem (X n) θ₀ f₀ z θ f)) ∧
      (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
        {z | δ ≤ lanRemSup Set.univ θ₀ (whittlePrecision (X n) f₀)
          (isHermitian_whittlePrecision (X n) f₀) (nuisanceConcSet τ₀ τ₁ f₀ n)
          (whittleLANRem (X n) θ₀ f₀) z}) atTop (𝓝 0)) := by
  have hτ₀ : 0 < τ₀ := h_setup.tau_zero_pos
  have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦ hτ₀.trans (h_setup.tau_zero_lt_f ω)
  have hf₀_spec : f₀ ∈ specTruncSet τ₀ τ₁ := mem_specTruncSet_iff.mpr
    ⟨h_setup.spectral.isSpecC1, fun ω ↦ (h_setup.tau_zero_lt_f ω).le,
      h_setup.lipNorm_lt_tau_one.le⟩
  have hτ₀₁ : τ₀ ≤ τ₁ :=
    (h_setup.tau_zero_lt_f zeroSpecDom).le.trans <| (le_abs_self (f₀ zeroSpecDom)).trans <|
      (Real.norm_eq_abs _ ▸ f₀.norm_coe_le_norm zeroSpecDom).trans <|
        (norm_le_specLipNorm f₀).trans h_setup.lipNorm_lt_tau_one.le
  have hS_ev : ∀ᶠ n in atTop, (whittlePrecision (X n) f₀).PosDef :=
    (tendsto_minEigenvalue_whittlePrecision h_setup.design h_setup.spectral).1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hS_ev
  refine ⟨⟨N₀, hN₀, isTight_whittleLANScore_shift X θ₀ hf₀_pos N₀ hN₀⟩, ?_, ?_⟩
  · filter_upwards [hS_ev] with n hnS
    refine ⟨hnS, hasLaw_whittleLANScore (X n) θ₀ hnS hf₀_pos, fun z θ f hf ↦ ?_⟩
    exact log_div_whittleLinearPDFReal_eq_lan (X n) θ₀ θ
      (fun ω ↦ hτ₀.trans_le ((mem_specTruncSet_iff.mp hf).2.1 ω)) hnS z
  · intro δ hδ
    let Ω := (n : ℕ) → EuclideanSpace ℝ (Fin n)
    have hprob : ∀ n, IsProbabilityMeasure (whittleLinearLaw (X n) θ₀ f₀) := fun n ↦ by
      rw [whittleLinearLaw_def]; infer_instance
    let P : Measure Ω := Measure.infinitePi (fun n ↦ whittleLinearLaw (X n) θ₀ f₀)
    let ξloc : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun n w ↦ freqObs w - (freqDesign (X n)).toEuclideanLin θ₀
    let ξ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n) := fun n ω ↦ ξloc n (ω n)
    let σSq : (n : ℕ) → Fin n → ℝ≥0 := fun n j ↦
      ⟨2 * Real.pi * f₀ (whittleFreq n j), mul_nonneg (by positivity) (hf₀_pos _).le⟩
    let A : ℕ → ℝ := fun _ ↦ Real.sqrt ((r : ℝ) * τ₁ / (2 * Real.pi * τ₀ ^ 4))
    have hM : 0 ≤ 2 * Real.pi * τ₁ := by have := hτ₀.trans_le hτ₀₁; positivity
    have hσ : ∀ n j, (σSq n j : ℝ) ≤ 2 * Real.pi * τ₁ := fun n j ↦ mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans <| (Real.norm_eq_abs _ ▸ f₀.norm_coe_le_norm _).trans <|
        (norm_le_specLipNorm f₀).trans h_setup.lipNorm_lt_tau_one.le) (by positivity)
    have hξloc_meas : ∀ n, Measurable (ξloc n) := fun n ↦ by
      dsimp only [ξloc]; rw [freqObs_def]
      exact ((LinearMap.continuous_of_finiteDimensional _).sub continuous_const).measurable
    have hξ_law : ∀ n, HasLaw (ξ n)
        (ProbabilityTheory.multivariateGaussian 0 (Matrix.diagonal fun j ↦ (σSq n j : ℝ))) P :=
      fun n ↦ ⟨((hξloc_meas n).comp (measurable_pi_apply n)).aemeasurable, by
        have h_aff : ξloc n = (fun y : EuclideanSpace ℝ (Fin n) ↦
            (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y +
              (-(freqDesign (X n)).toEuclideanLin θ₀)) ∘ freqObs := by
          ext w; simp only [Function.comp_apply, ξloc, toEuclideanLin_one_apply, sub_eq_add_neg]
        have hmeas_aff : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
            (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin y +
              (-(freqDesign (X n)).toEuclideanLin θ₀)) :=
          ((LinearMap.continuous_of_finiteDimensional _).add continuous_const).measurable
        rw [show ξ n = ξloc n ∘ (fun ω : Ω ↦ ω n) from rfl,
          ← Measure.map_map (hξloc_meas n) (measurable_pi_apply n), Measure.infinitePi_map_eval,
          h_aff, ← Measure.map_map hmeas_aff (by rw [freqObs_def]; exact
            (LinearMap.continuous_of_finiteDimensional _).measurable),
          map_freqObs_whittleLinearLaw, whittleFreqLaw_def,
          TauCeti.Probability.map_affine_multivariateGaussian _
            (whittleDiag_posDef n hf₀_pos).posSemidef 1 _,
          toEuclideanLin_one_apply, add_neg_cancel, Matrix.one_mul, Matrix.transpose_one,
          Matrix.mul_one, whittleDiag_def]
        rfl⟩
    have hW : ∀ n, ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁,
        ‖whittleWeight X f₀ n f - whittleWeight X f₀ n g‖ ≤ A n * ‖f - g‖ :=
      fun n _ hf _ hg ↦ whittleWeight_frobenius_lipschitz X hτ₀ hτ₀₁ hf₀_spec n hf hg
    have hA_lim : Tendsto (fun n : ℕ ↦ A n / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_)
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (max b 0 ^ 2))
      exact ⟨N, fun n hn ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (hN n hn))⟩
    have hsup_conv := tendsto_measureReal_nuisanceLinSup_ge (whittleWeight X f₀) ξ σSq A
      hτ₀ hτ₀₁ hM hf₀_spec hσ (fun _ ↦ Real.sqrt_nonneg _) hξ_law hW hA_lim hδ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsup_conv
    have hrem_small : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * ((1 / Real.log (n : ℝ)) / τ₀) ≤ δ / 2 := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 / Real.log (n : ℝ)) / τ₀)) atTop (𝓝 0) := by
        simpa using (h1.div_const τ₀).const_mul (1 / 2 : ℝ)
      exact h2.eventually_le_const (half_pos hδ)
    filter_upwards [eventually_ge_atTop 2, hS_ev, hrem_small] with n hn2 hnS hnrem
    have hmeas_sup : Measurable (nuisanceLinSup τ₀ τ₁ f₀ (whittleWeight X f₀ n) (ξloc n)) :=
      measurable_nuisanceLinSup hn2 hτ₀ hτ₀₁ hf₀_spec (Real.sqrt_nonneg _) (hW n) (hξloc_meas n)
    have hsub : {z | δ ≤ lanRemSup Set.univ θ₀ (whittlePrecision (X n) f₀)
        (isHermitian_whittlePrecision (X n) f₀) (nuisanceConcSet τ₀ τ₁ f₀ n)
        (whittleLANRem (X n) θ₀ f₀) z} ⊆
        {z | δ ≤ nuisanceLinSup τ₀ τ₁ f₀ (whittleWeight X f₀ n) (ξloc n) z} := by
      intro z hz
      rw [Set.mem_ofPred_eq, lanRemSup_apply] at hz
      have hle_sup : sSup ((fun q : EuclideanSpace ℝ (Fin r) × SpecFun ↦
          |whittleLANRem (X n) θ₀ f₀ z q.1 q.2| /
            (1 + ⟪q.1 - θ₀, (whittlePrecision (X n) f₀).toEuclideanLin (q.1 - θ₀)⟫)) ''
          (thetaConcSet Set.univ θ₀ (whittlePrecision (X n) f₀)
            (isHermitian_whittlePrecision (X n) f₀) ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)) ≤
          (1 / 2 : ℝ) * nuisanceLinSup τ₀ τ₁ f₀ (whittleWeight X f₀ n) (ξloc n) z +
            (1 / 2 : ℝ) * ((1 / Real.log (n : ℝ)) / τ₀) := by
        refine csSup_le ⟨_, (θ₀, f₀), ⟨mem_thetaConcSet_iff.mpr ⟨Set.mem_univ _, by
          rw [sub_self, map_zero, inner_zero_left]; exact Real.sqrt_nonneg _⟩,
          mem_nuisanceConcSet_iff.mpr ⟨hf₀_spec, by
            rw [sub_self, norm_zero]
            exact one_div_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))⟩⟩,
          rfl⟩ ?_
        rintro _ ⟨⟨θ, f⟩, ⟨_, hf⟩, rfl⟩
        exact whittleLANRem_ratio_le X θ₀ hτ₀ hτ₀₁ hf₀_spec n hnS z θ hf
      change δ ≤ _; linarith [hz, hle_sup, hnrem]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans_eq ?_
    have hlaw_eval : HasLaw (fun ω : Ω ↦ ω n) (whittleLinearLaw (X n) θ₀ f₀) P :=
      ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
    rw [show {ω : Ω | δ ≤ nuisanceLinSup τ₀ τ₁ f₀ (whittleWeight X f₀ n) (ξ n) ω} =
        {ω : Ω | δ ≤ nuisanceLinSup τ₀ τ₁ f₀ (whittleWeight X f₀ n) (ξloc n) (ω n)} by
      ext ω; simp only [Set.mem_ofPred_eq, nuisanceLinSup_apply, ξ]]
    simpa only [Set.mem_Ici] using
      (hlaw_eval.measureReal_eq (hmeas_sup (measurableSet_Ici : MeasurableSet (Set.Ici δ)))).symm

end UniformRemainder

end Papers.arxiv_2409_16207
