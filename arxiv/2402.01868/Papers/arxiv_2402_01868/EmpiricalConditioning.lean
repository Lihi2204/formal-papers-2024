module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Rathore, Weimu Lei, Zachary
   Frangella, Lu Lu, Madeleine Udell, "Challenges in Training PINNs: A Loss Landscape
   Perspective", arXiv:2402.01868 (v2), https://arxiv.org/abs/2402.01868. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2402_01868.PopulationOperator
public import Papers.arxiv_2402_01868.GlobalGradientDescent
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import PaperLib.Probability.RandomMatrix.Hermitization
public import PaperLib.Analysis.Matrix.FractionalPower
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.CourantFischer
/-!
# Empirical Gauss-Newton Concentration and Ill-Conditioning of PINN Objectives

Section 7.2 and Appendices F.3-F.4 of `arXiv:2402.01868v2`, plus
errata counterexamples for unlogged sample complexity and fixed-target PL*.
-/
public section
noncomputable section
namespace Papers.arxiv_2402_01868

open Finset MeasureTheory Matrix Metric ProbabilityTheory Set Real
open scoped Gradient InnerProductSpace MatrixOrder Matrix.Norms.L2Operator Topology

private abbrev SqMat (p : ℕ) := Matrix (Fin p) (Fin p) ℝ
private abbrev Euc (p : ℕ) := EuclideanSpace ℝ (Fin p)

/-! ### 1. Intrinsic-Dimension Matrix Bernstein for Rectangular Matrices -/
/-- Block-diagonal variance matrix $\mathcal{V} = \mathrm{diag}(V_1, V_2)$ on `d₁ ⊕ d₂`. -/
def rectVarianceBlock {d₁ d₂ : Type*} (V₁ : Matrix d₁ d₁ ℝ) (V₂ : Matrix d₂ d₂ ℝ) :
    Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ := fromBlocks V₁ 0 0 V₂
theorem rectVarianceBlock_def {d₁ d₂ : Type*} (V₁ : Matrix d₁ d₁ ℝ) (V₂ : Matrix d₂ d₂ ℝ) :
    rectVarianceBlock V₁ V₂ = Matrix.fromBlocks V₁ 0 0 V₂ := by rfl
/-- `rectVarianceBlock V₁ V₂` is positive semidefinite when `V₁` and `V₂` are. -/
theorem rectVarianceBlock_posSemidef {d₁ d₂ : Type*} [Finite d₁] [Finite d₂]
    {V₁ : Matrix d₁ d₁ ℝ} {V₂ : Matrix d₂ d₂ ℝ} (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef) :
    (rectVarianceBlock V₁ V₂).PosSemidef := by
  cases nonempty_fintype d₁; cases nonempty_fintype d₂
  rw [rectVarianceBlock_def, posSemidef_iff_dotProduct_mulVec]
  refine ⟨IsHermitian.fromBlocks hV₁.isHermitian (by simp) hV₂.isHermitian, fun x ↦ ?_⟩
  rw [star_trivial, ← Sum.elim_comp_inl_inr x, fromBlocks_mulVec]
  simpa [Fintype.sum_sum_type, dotProduct] using add_nonneg
    (hV₁.dotProduct_mulVec_nonneg (x ∘ Sum.inl)) (hV₂.dotProduct_mulVec_nonneg (x ∘ Sum.inr))
section FintypeRect
open PaperLib.Matrix (hermitize hermitize_add hermitize_real_smul hermitize_sq
  isHermitian_hermitize l2_opNorm_hermitize)
variable {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
/-- Rectangular variance parameter $\varsigma^2 = \max\{\|V_1\|, \|V_2\|\}$. -/
def rectVarianceParam (V₁ : Matrix d₁ d₁ ℝ) (V₂ : Matrix d₂ d₂ ℝ) : ℝ := max ‖V₁‖ ‖V₂‖
theorem rectVarianceParam_def (V₁ : Matrix d₁ d₁ ℝ) (V₂ : Matrix d₂ d₂ ℝ) :
    rectVarianceParam V₁ V₂ = max ‖V₁‖ ‖V₂‖ := by rfl
/-- Rectangular intrinsic dimension `d_int = tr(V) / ‖V‖`. -/
def rectIntrinsicDim (V₁ : Matrix d₁ d₁ ℝ) (V₂ : Matrix d₂ d₂ ℝ) : ℝ :=
  (rectVarianceBlock V₁ V₂).intrinsicDim
theorem rectIntrinsicDim_def (V₁ : Matrix d₁ d₁ ℝ) (V₂ : Matrix d₂ d₂ ℝ) :
    rectIntrinsicDim V₁ V₂ = (rectVarianceBlock V₁ V₂).intrinsicDim := by rfl
private lemma opNorm_le_of_sq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (T : E →L[ℝ] F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖T x‖ ^ 2 ≤ (r * ‖x‖) ^ 2) : ‖T‖ ≤ r :=
  T.opNorm_le_bound hr fun x ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h x)
/-- Operator norm of `rectVarianceBlock V₁ V₂` equals `rectVarianceParam V₁ V₂`. -/
theorem l2_opNorm_rectVarianceBlock (V₁ : Matrix d₁ d₁ ℝ) (V₂ : Matrix d₂ d₂ ℝ) :
    ‖rectVarianceBlock V₁ V₂‖ = rectVarianceParam V₁ V₂ := by
  simp only [rectVarianceBlock_def, rectVarianceParam_def, ← l2_opNorm_toEuclideanCLM]
  set L := toEuclideanCLM (𝕜 := ℝ) (fromBlocks V₁ 0 0 V₂)
  set C1 := toEuclideanCLM (𝕜 := ℝ) V₁; set C2 := toEuclideanCLM (𝕜 := ℝ) V₂
  have hsq (a : d₁ → ℝ) (b : d₂ → ℝ) : ‖WithLp.toLp 2 (Sum.elim a b)‖ ^ 2 =
      ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 b‖ ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  have hLsq (a : d₁ → ℝ) (b : d₂ → ℝ) : ‖L (WithLp.toLp 2 (Sum.elim a b))‖ ^ 2 =
      ‖C1 (WithLp.toLp 2 a)‖ ^ 2 + ‖C2 (WithLp.toLp 2 b)‖ ^ 2 := by
    simp [L, C1, C2, toEuclideanCLM_apply, toLpLin_apply, fromBlocks_mulVec,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  have h1 : ‖C1‖ ≤ ‖L‖ := opNorm_le_of_sq C1 (norm_nonneg _) fun u ↦ by
    have ha := hsq u.ofLp 0; have hb := hLsq u.ofLp 0
    simp only [show (WithLp.toLp 2 (0 : d₂ → ℝ) : EuclideanSpace ℝ d₂) = 0 from rfl, map_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at ha hb
    rw [← hb, mul_pow, ← ha, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2
  have h2 : ‖C2‖ ≤ ‖L‖ := opNorm_le_of_sq C2 (norm_nonneg _) fun v ↦ by
    have ha := hsq 0 v.ofLp; have hb := hLsq 0 v.ofLp
    simp only [show (WithLp.toLp 2 (0 : d₁ → ℝ) : EuclideanSpace ℝ d₁) = 0 from rfl, map_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at ha hb
    rw [← hb, mul_pow, ← ha, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2
  refine le_antisymm (opNorm_le_of_sq L (le_max_of_le_left (norm_nonneg V₁)) fun w ↦ ?_)
    (max_le h1 h2)
  have hw : w = WithLp.toLp 2 (Sum.elim (w.ofLp ∘ Sum.inl) (w.ofLp ∘ Sum.inr)) := by
    ext (_ | _) <;> rfl
  rw [hw, mul_pow, hsq, mul_add, hLsq]
  have hc1 := (C1.le_opNorm (WithLp.toLp 2 (w.ofLp ∘ Sum.inl))).trans
    (mul_le_mul_of_nonneg_right (le_max_left ‖C1‖ ‖C2‖) (norm_nonneg _))
  have hc2 := (C2.le_opNorm (WithLp.toLp 2 (w.ofLp ∘ Sum.inr))).trans
    (mul_le_mul_of_nonneg_right (le_max_right ‖C1‖ ‖C2‖) (norm_nonneg _))
  nlinarith [norm_nonneg (C1 (WithLp.toLp 2 (w.ofLp ∘ Sum.inl))),
    norm_nonneg (C2 (WithLp.toLp 2 (w.ofLp ∘ Sum.inr)))]
private lemma integrable_mul_t {m k Ω : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → Matrix m k ℝ} (hYm : AEMeasurable Y P) {B : ℝ} (hYb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ B) :
    Integrable (fun ω ↦ Y ω * (Y ω)ᵀ) P := by
  have hc : Continuous (fun A : Matrix m k ℝ ↦ A * Aᵀ) := continuous_pi fun _ ↦
    continuous_pi fun _ ↦ by simp only [Matrix.mul_apply, transpose_apply]; fun_prop
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hYm).aestronglyMeasurable (B ^ 2) ?_
  filter_upwards [hYb] with ω hω
  have hn : ‖(Y ω)ᵀ‖ = ‖Y ω‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose (Y ω)
  exact ((Y ω).l2_opNorm_mul (Y ω)ᵀ).trans (by rw [hn, ← sq]; gcongr)
/-- Intrinsic Matrix Bernstein inequality for mean-zero rectangular matrices (`0 ≤ t`). -/
theorem intrinsic_matrix_bernstein_rect_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → Matrix d₁ d₂ ℝ} (hX_ind : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0) {B : ℝ} (hB : 0 < B)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ B) {V₁ : Matrix d₁ d₁ ℝ} {V₂ : Matrix d₂ d₂ ℝ}
    (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef) (hσ : 0 < rectVarianceParam V₁ V₂)
    (hV₁_le : (∑ i : Fin n, ∫ ω, X i ω * (X i ω)ᵀ ∂P) ≤ V₁)
    (hV₂_le : (∑ i : Fin n, ∫ ω, (X i ω)ᵀ * X i ω ∂P) ≤ V₂) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i : Fin n, X i ω‖} ≤ 4 * rectIntrinsicDim V₁ V₂ *
      Real.exp (-(3 / 8 : ℝ) * min (t ^ 2 / rectVarianceParam V₁ V₂) (t / B)) := by
  let H : Matrix d₁ d₂ ℝ →L[ℝ] Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ :=
    LinearMap.toContinuousLinearMap ⟨⟨hermitize, hermitize_add⟩, hermitize_real_smul⟩
  let V := rectVarianceBlock V₁ V₂; have hV_psd := rectVarianceBlock_posSemidef hV₁ hV₂
  have hV_norm : ‖V‖ = rectVarianceParam V₁ V₂ := l2_opNorm_rectVarianceBlock V₁ V₂
  have hZ_var : ∑ i ∈ (univ : Finset (Fin n)), ∫ ω, (H (X i ω)) ^ 2 ∂P ≤ V := by
    let inlB : Matrix d₁ d₁ ℝ →L[ℝ] Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ :=
      LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ fromBlocks M 0 0 0,
        fun _ _ ↦ by simp [fromBlocks_add]⟩, fun _ _ ↦ by simp [fromBlocks_smul]⟩
    let inrB : Matrix d₂ d₂ ℝ →L[ℝ] Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℝ :=
      LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ fromBlocks 0 0 0 M,
        fun _ _ ↦ by simp [fromBlocks_add]⟩, fun _ _ ↦ by simp [fromBlocks_smul]⟩
    have hterm (i : Fin n) : ∫ ω, (H (X i ω)) ^ 2 ∂P =
        fromBlocks (∫ ω, X i ω * (X i ω)ᵀ ∂P) 0 0 (∫ ω, (X i ω)ᵀ * X i ω ∂P) := by
      let Tmap := (transposeLinearEquiv d₁ d₂ ℝ ℝ).toLinearMap.toContinuousLinearMap
      have hi₁ := integrable_mul_t (hX_meas i) (hX_bdd i)
      have hi₂ : Integrable (fun ω ↦ (X i ω)ᵀ * X i ω) P := integrable_mul_t
        (Tmap.measurable.comp_aemeasurable (hX_meas i)) ((hX_bdd i).mono fun ω hω ↦ by
          have hn : ‖(X i ω)ᵀ‖ = ‖X i ω‖ := by
            simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose (X i ω)
          change ‖(X i ω)ᵀ‖ ≤ B; rwa [hn])
      rw [show (fun ω ↦ (H (X i ω)) ^ 2) = fun ω ↦ inlB (X i ω * (X i ω)ᵀ) +
          inrB ((X i ω)ᵀ * X i ω) by ext ω (r | r) (s | s) <;> simp [H, inlB, inrB, hermitize_sq],
        integral_add (inlB.integrable_comp hi₁) (inrB.integrable_comp hi₂),
        inlB.integral_comp_comm hi₁, inrB.integral_comp_comm hi₂]
      ext (r | r) (s | s) <;> simp [inlB, inrB]
    simp_rw [hterm]; rw [Matrix.le_iff]
    exact (show V - ∑ i : Fin n, fromBlocks (∫ ω, X i ω * (X i ω)ᵀ ∂P) 0 0
        (∫ ω, (X i ω)ᵀ * X i ω ∂P) = rectVarianceBlock (V₁ - ∑ i : Fin n, ∫ ω, X i ω *
        (X i ω)ᵀ ∂P) (V₂ - ∑ i : Fin n, ∫ ω, (X i ω)ᵀ * X i ω ∂P) by
      ext (r | r) (s | s) <;> simp [V, rectVarianceBlock_def, Matrix.sum_apply]) ▸
      rectVarianceBlock_posSemidef (Matrix.le_iff.mp hV₁_le) (Matrix.le_iff.mp hV₂_le)
  have hbern := intrinsic_matrix_bernstein_norm (hX_ind.comp (fun _ ↦ H) (fun _ ↦ H.measurable))
    (fun i ↦ H.measurable.comp_aemeasurable (hX_meas i)) hB.le
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ (isHermitian_hermitize _).isSymm)
    (fun i _ ↦ by change ∫ ω, H (X i ω) ∂P = 0; rw [H.integral_comp_comm
      (Integrable.of_bound (hX_meas i).aestronglyMeasurable B (hX_bdd i)), hX_mean i, map_zero])
    (fun i _ ↦ (hX_bdd i).mono fun _ hω ↦ by simpa [H, l2_opNorm_hermitize] using hω)
    hV_psd hZ_var ht (Or.inr (norm_pos_iff.mp (hV_norm ▸ hσ)))
  simp only [Function.comp_apply, show ∀ ω, ‖∑ i : Fin n, H (X i ω)‖ = ‖∑ i : Fin n, X i ω‖ from
    fun _ ↦ (map_sum H _ _).symm ▸ l2_opNorm_hermitize _] at hbern
  refine hbern.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by
    exact mul_nonneg (by norm_num) hV_psd.intrinsicDim_nonneg))
  rw [hV_norm, neg_div, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  have h1 := (mul_le_mul_of_nonneg_right (min_le_left (t ^ 2 / rectVarianceParam V₁ V₂) (t / B))
    hσ.le).trans_eq (div_mul_cancel₀ _ hσ.ne')
  have h2 := (mul_le_mul_of_nonneg_right (min_le_right (t ^ 2 / rectVarianceParam V₁ V₂) (t / B))
    (by positivity : 0 ≤ B * t / 3)).trans_eq
    (show (t / B) * (B * t / 3) = t ^ 2 / 3 by field_simp [hB.ne'])
  nlinarith
/-- Intrinsic Matrix Bernstein inequality in the regime `√(rectVarianceParam V₁ V₂) + B/3 ≤ t`. -/
theorem intrinsic_matrix_bernstein_rect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → Matrix d₁ d₂ ℝ} (hX_ind : iIndepFun X P)
    (hX_meas : ∀ i, AEMeasurable (X i) P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0) {B : ℝ} (hB : 0 < B)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ B) {V₁ : Matrix d₁ d₁ ℝ} {V₂ : Matrix d₂ d₂ ℝ}
    (hV₁ : V₁.PosSemidef) (hV₂ : V₂.PosSemidef) (hσ : 0 < rectVarianceParam V₁ V₂)
    (hV₁_le : (∑ i : Fin n, ∫ ω, X i ω * (X i ω)ᵀ ∂P) ≤ V₁)
    (hV₂_le : (∑ i : Fin n, ∫ ω, (X i ω)ᵀ * X i ω ∂P) ≤ V₂)
    {t : ℝ} (ht : Real.sqrt (rectVarianceParam V₁ V₂) + B / 3 ≤ t) :
    P.real {ω | t ≤ ‖∑ i : Fin n, X i ω‖} ≤ 4 * rectIntrinsicDim V₁ V₂ *
      Real.exp (-(3 / 8 : ℝ) * min (t ^ 2 / rectVarianceParam V₁ V₂) (t / B)) :=
  intrinsic_matrix_bernstein_rect_of_nonneg hX_ind hX_meas hX_mean hB hX_bdd hV₁ hV₂ hσ
    hV₁_le hV₂_le ((by positivity : 0 ≤ sqrt (rectVarianceParam V₁ V₂) + B / 3).trans ht)
end FintypeRect

/-! ### 2. $\gamma$-Effective Dimension and $\gamma$-Ridge Leverage Coherence -/
/-- $\gamma$-effective dimension
$d_{\mathrm{eff}}^\gamma(G_\infty) = \mathrm{tr}(G_\infty (G_\infty+\gamma I)^{-1})$. -/
def gammaEffectiveDim {p : ℕ} (Ginf : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) : ℝ :=
  (Ginf * (Ginf + γ • 1)⁻¹).trace
theorem gammaEffectiveDim_def {p : ℕ} (Ginf : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) :
    gammaEffectiveDim Ginf γ = (Ginf * (Ginf + γ • 1)⁻¹).trace := by rfl
/-- Whitened ridge leverage vector $(G_\infty + \gamma I)^{-1/2} v \in \mathbb{R}^p$. -/
def ridgeLeverageVec {p : ℕ} (Ginf : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) (v : Fin p → ℝ) :
    EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (posSemidefRpow (-1 / 2) (Ginf + γ • 1) *ᵥ v)
theorem ridgeLeverageVec_def {p : ℕ} (Ginf : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) (v : Fin p → ℝ) :
    ridgeLeverageVec Ginf γ v =
      WithLp.toLp 2 (Matrix.posSemidefRpow (-1 / 2) (Ginf + γ • 1) *ᵥ v) := by rfl
/-- $\gamma$-ridge leverage coherence. -/
def gammaRidgeCoherence {p : ℕ} {D : Type*} (Ginf : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ)
    (Ω_dom : Set D) (dGradU : D → Fin p → ℝ) : ℝ :=
  sSup ((fun x ↦ ‖ridgeLeverageVec Ginf γ (dGradU x)‖ ^ 2) '' Ω_dom) / gammaEffectiveDim Ginf γ
theorem gammaRidgeCoherence_def {p : ℕ} {D : Type*} (Ginf : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ)
    (Ω_dom : Set D) (dGradU : D → Fin p → ℝ) : gammaRidgeCoherence Ginf γ Ω_dom dGradU =
      sSup ((fun x ↦ ‖ridgeLeverageVec Ginf γ (dGradU x)‖ ^ 2) '' Ω_dom) /
        gammaEffectiveDim Ginf γ := by rfl
/-- `populationResGN μ dGradU` is always symmetric/Hermitian. -/
theorem populationResGN_isHermitian {p : ℕ} {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (dGradU : D → Fin p → ℝ) : (populationResGN μ dGradU).IsHermitian := by ext i j; simp [mul_comm]
private lemma vecMulVec_psd {p : ℕ} (v : Fin p → ℝ) : (vecMulVec v v).PosSemidef :=
  (by ext i j; simp [Matrix.mul_apply, vecMulVec_apply] : replicateCol Unit v *
    (replicateCol Unit v)ᴴ = vecMulVec v v) ▸ posSemidef_self_mul_conjTranspose _
/-- `empiricalResGN dGradU` is always positive semidefinite. -/
theorem empiricalResGN_posSemidef {p nres : ℕ} (dGradU : Fin nres → Fin p → ℝ) :
    (empiricalResGN dGradU).PosSemidef :=
  empiricalResGN_def dGradU ▸ (sum_induction _ (fun M : SqMat p ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) PosSemidef.zero fun i _ ↦ vecMulVec_psd _).smul (by positivity)
/-- `empiricalResGN dGradU` is always symmetric/Hermitian. -/
theorem empiricalResGN_isHermitian {p nres : ℕ} (dGradU : Fin nres → Fin p → ℝ) :
    (empiricalResGN dGradU).IsHermitian := (empiricalResGN_posSemidef dGradU).isHermitian
/-- For `0 ≤ lam`, `empiricalBcGN lam gradUBc` is positive semidefinite. -/
theorem empiricalBcGN_posSemidef {p nbc : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (gradUBc : Fin nbc → Fin p → ℝ) : (empiricalBcGN lam gradUBc).PosSemidef :=
  empiricalBcGN_def lam gradUBc ▸ (sum_induction _ (fun M : SqMat p ↦ M.PosSemidef)
    (fun _ _ hA hB ↦ hA.add hB) PosSemidef.zero fun j _ ↦ vecMulVec_psd _).smul (by positivity)
/-- `empiricalBcGN lam gradUBc` is always symmetric/Hermitian. -/
theorem empiricalBcGN_isHermitian {p nbc : ℕ} (lam : ℝ) (gradUBc : Fin nbc → Fin p → ℝ) :
    (empiricalBcGN lam gradUBc).IsHermitian := by
  ext k l; simp [empiricalBcGN_def, Matrix.sum_apply, vecMulVec_apply, mul_comm]
private lemma dampedOp_spec {p : ℕ} {Ginf : SqMat p} (hG : Ginf.PosSemidef) {γ : ℝ} (hγ : 0 < γ) :
    Ginf * (Ginf + γ • 1)⁻¹ = (hG.isHermitian.eigenvectorUnitary : SqMat p) *
      diagonal (fun i ↦ hG.isHermitian.eigenvalues i / (hG.isHermitian.eigenvalues i + γ)) *
      star (hG.isHermitian.eigenvectorUnitary : SqMat p) := by
  let U : SqMat p := ↑hG.isHermitian.eigenvectorUnitary; let lam := hG.isHermitian.eigenvalues
  have hU := Unitary.mul_star_self_of_mem hG.isHermitian.eigenvectorUnitary.prop
  have hUs := Unitary.star_mul_self_of_mem hG.isHermitian.eigenvectorUnitary.prop
  have hspec : Ginf = U * diagonal lam * star U := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply] using hG.isHermitian.spectral_theorem
  have hcm (A B : SqMat p) : (U * A * star U) * (U * B * star U) = U * (A * B) * star U := by
    calc U * A * star U * (U * B * star U)
        = U * (A * ((star U * U) * B)) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (A * B) * star U := by rw [hUs, Matrix.one_mul]
  have hshift : Ginf + γ • 1 = U * diagonal (fun i ↦ lam i + γ) * star U := by
    rw [hspec, show γ • (1 : SqMat p) = U * diagonal (fun _ ↦ γ) * star U by
      rw [← smul_one_eq_diagonal, Matrix.mul_smul, smul_mul, Matrix.mul_one, hU],
      ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  have hinv : (Ginf + γ • 1)⁻¹ = U * diagonal (fun i ↦ (lam i + γ)⁻¹) * star U := inv_eq_right_inv
    (by rw [hshift, hcm, diagonal_mul_diagonal, show (fun i ↦ (lam i + γ) * (lam i + γ)⁻¹) =
      fun _ ↦ 1 from funext fun i ↦ mul_inv_cancel₀ (by linarith [hG.eigenvalues_nonneg i]),
      diagonal_one, Matrix.mul_one, hU])
  nth_rw 1 [hspec]; rw [hinv, hcm, diagonal_mul_diagonal]; simp only [div_eq_mul_inv]; rfl
/-- Spectral formula $d_{\mathrm{eff}}^\gamma(G_\infty) = \sum_j \lambda_j/(\lambda_j + \gamma)$. -/
theorem gammaEffectiveDim_eq_sum_eigenvalues₀ {p : ℕ} {Ginf : Matrix (Fin p) (Fin p) ℝ}
    (hG : Ginf.PosSemidef) {γ : ℝ} (hγ : 0 < γ) : gammaEffectiveDim Ginf γ =
      ∑ j : Fin (Fintype.card (Fin p)),
        hG.isHermitian.eigenvalues₀ j / (hG.isHermitian.eigenvalues₀ j + γ) := by
  rw [gammaEffectiveDim_def, dampedOp_spec hG hγ, trace_mul_comm, ← Matrix.mul_assoc,
    Unitary.star_mul_self_of_mem hG.isHermitian.eigenvectorUnitary.prop, Matrix.one_mul,
    trace_diagonal, ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _))]
  exact sum_congr rfl fun j _ ↦ by rw [hG.isHermitian.eigenvalues_apply_equivOfCardEq]
/-- For positive semidefinite `Ginf` and `0 < γ`, `gammaEffectiveDim Ginf γ` is nonnegative. -/
theorem gammaEffectiveDim_nonneg {p : ℕ} {Ginf : Matrix (Fin p) (Fin p) ℝ}
    (hG : Ginf.PosSemidef) {γ : ℝ} (hγ : 0 < γ) : 0 ≤ gammaEffectiveDim Ginf γ :=
  (gammaEffectiveDim_eq_sum_eigenvalues₀ hG hγ).symm ▸ sum_nonneg fun j _ ↦
    div_nonneg (hG.eigenvalues₀_nonneg j) (by linarith [hG.eigenvalues₀_nonneg j])
private lemma dampedOp_psd_le_one {p : ℕ} {Ginf : SqMat p} (hG : Ginf.PosSemidef) {γ : ℝ}
    (hγ : 0 < γ) : (Ginf * (Ginf + γ • 1)⁻¹).PosSemidef ∧ ‖Ginf * (Ginf + γ • 1)⁻¹‖ ≤ 1 := by
  let U : SqMat p := ↑hG.isHermitian.eigenvectorUnitary
  have hpsd : (Ginf * (Ginf + γ • 1)⁻¹).PosSemidef := by
    rw [dampedOp_spec hG hγ, IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe]
    exact PosSemidef.diagonal fun i ↦
      div_nonneg (hG.eigenvalues_nonneg i) (by linarith [hG.eigenvalues_nonneg i])
  refine ⟨hpsd, ?_⟩; by_cases hp : Nonempty (Fin p)
  · rw [← hpsd.lambdaMax_eq_norm, hpsd.isHermitian.lambdaMax_le_iff_le_smul_one, one_smul,
      Matrix.le_iff, dampedOp_spec hG hγ, show (1 : SqMat p) = U * diagonal 1 * star U by
        simp [U, Unitary.mul_star_self_of_mem hG.isHermitian.eigenvectorUnitary.prop],
      ← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub,
      IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe]
    exact PosSemidef.diagonal fun i ↦
      sub_nonneg.mpr ((div_le_one (by linarith [hG.eigenvalues_nonneg i])).mpr (by linarith))
  · have := not_nonempty_iff.mp hp
    rw [Subsingleton.elim (Ginf * (Ginf + γ • 1)⁻¹) 0, norm_zero]; exact zero_le_one
/-- When `0 < p` and `0 < γ < λ₁(Ginf)`, `1/2 < gammaEffectiveDim Ginf γ` and `1/2 < ‖D_γ‖ ≤ 1`. -/
theorem half_lt_gammaEffectiveDim_and_norm {p : ℕ} (hp : 0 < p) {Ginf : Matrix (Fin p) (Fin p) ℝ}
    (hG : Ginf.PosSemidef) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : γ < hG.isHermitian.eigenvalues₀ ⟨0, by simp; omega⟩) :
    1 / 2 < gammaEffectiveDim Ginf γ ∧
      1 / 2 < ‖Ginf * (Ginf + γ • 1)⁻¹‖ ∧ ‖Ginf * (Ginf + γ • 1)⁻¹‖ ≤ 1 := by
  let idx0 : Fin (Fintype.card (Fin p)) := ⟨0, by simp; omega⟩
  have hfrac : 1 / 2 < hG.isHermitian.eigenvalues₀ idx0 / (hG.isHermitian.eigenvalues₀ idx0 + γ) :=
    by rw [div_lt_div_iff₀ zero_lt_two (by linarith)]; linarith
  have hdeff : 1 / 2 < gammaEffectiveDim Ginf γ :=
    (gammaEffectiveDim_eq_sum_eigenvalues₀ hG hγ_pos).symm ▸ hfrac.trans_le
      (single_le_sum (f := fun j ↦ hG.isHermitian.eigenvalues₀ j /
        (hG.isHermitian.eigenvalues₀ j + γ)) (fun j _ ↦ div_nonneg (hG.eigenvalues₀_nonneg j)
        (by linarith [hG.eigenvalues₀_nonneg j])) (mem_univ idx0))
  let i0 : Fin p := Fintype.equivOfCardEq (Fintype.card_fin _) idx0
  let u := hG.isHermitian.eigenvectorBasis i0
  have h1 := (Ginf * (Ginf + γ • 1)⁻¹).l2_opNorm_mulVec u
  have hDu : (Ginf * (Ginf + γ • 1)⁻¹) *ᵥ u.ofLp =
      (hG.isHermitian.eigenvalues₀ idx0 / (hG.isHermitian.eigenvalues₀ idx0 + γ)) • u.ofLp := by
    rw [dampedOp_spec hG hγ_pos, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      hG.isHermitian.star_eigenvectorUnitary_mulVec i0, diagonal_mulVec_single, mul_one,
      mulVec_single, hG.isHermitian.eigenvectorUnitary_col_eq i0,
      hG.isHermitian.eigenvalues_apply_equivOfCardEq idx0]
    ext k; simp [u, i0, div_eq_mul_inv, mul_comm]
  rw [hDu, show (EuclideanSpace.equiv (Fin p) ℝ).symm ((hG.isHermitian.eigenvalues₀ idx0 /
      (hG.isHermitian.eigenvalues₀ idx0 + γ)) • u.ofLp) =
      (hG.isHermitian.eigenvalues₀ idx0 / (hG.isHermitian.eigenvalues₀ idx0 + γ)) • u from rfl,
    norm_smul, hG.isHermitian.eigenvectorBasis.norm_eq_one i0, mul_one, mul_one,
    Real.norm_of_nonneg (by linarith)] at h1
  exact ⟨hdeff, hfrac.trans_le h1, (dampedOp_psd_le_one hG hγ_pos).2⟩
private lemma rpow_half_id {p : ℕ} {Ginf : SqMat p} (hG : Ginf.PosSemidef) {γ : ℝ} (hγ : 0 < γ) :
    let R := Ginf + γ • (1 : SqMat p); let S := posSemidefRpow (1 / 2) R
    let Sinv := posSemidefRpow (-1 / 2) R
    S * S = R ∧ S * Sinv = 1 ∧ Sinv * Ginf * Sinv = Ginf * R⁻¹ ∧ S * (Ginf * R⁻¹) * S = Ginf := by
  dsimp only; set R := Ginf + γ • (1 : SqMat p)
  have hR : R.PosDef := PosDef.posSemidef_add hG (PosDef.one.smul hγ)
  set S := posSemidefRpow (1 / 2) R; set Sinv := posSemidefRpow (-1 / 2) R
  have hm {a b c : ℝ} (h : a + b = c) :
      posSemidefRpow a R * posSemidefRpow b R = posSemidefRpow c R :=
    h ▸ posSemidefRpow_mul_posSemidefRpow hR.posSemidef a b
  have hSS : S * S = R := (hm (by ring)).trans (posSemidefRpow_one hR.isHermitian)
  have hSinvS : Sinv * S = 1 := (hm (by ring)).trans (posSemidefRpow_zero_of_posDef hR)
  have hSSinv : S * Sinv = 1 := (hm (by ring)).trans (posSemidefRpow_zero_of_posDef hR)
  have hRinv : Sinv * Sinv = R⁻¹ := (inv_eq_right_inv <| by
    rw [← hSS, Matrix.mul_assoc, ← Matrix.mul_assoc S Sinv, hSSinv, Matrix.one_mul, hSSinv]).symm
  have hSR : Sinv * R = R * Sinv := by
    rw [← hSS, ← Matrix.mul_assoc, hSinvS, Matrix.one_mul, Matrix.mul_assoc, hSSinv, Matrix.mul_one]
  have hD : Sinv * Ginf * Sinv = Ginf * R⁻¹ := by
    rw [show Sinv * Ginf = Ginf * Sinv by
      rw [show Ginf = R - γ • 1 by simp [R], Matrix.mul_sub, Matrix.sub_mul, hSR]; simp,
      Matrix.mul_assoc, hRinv]
  exact ⟨hSS, hSSinv, hD, by
    rw [← hD]; simp only [Matrix.mul_assoc, hSinvS, Matrix.mul_one]
    rw [← Matrix.mul_assoc S Sinv, hSSinv, Matrix.one_mul]⟩
private lemma vecMulVec_le_sq {p : ℕ} (u : Euc p) : vecMulVec u.ofLp u.ofLp ≤ (‖u‖ ^ 2) • 1 := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨(PosDef.one.posSemidef.smul (sq_nonneg ‖u‖)).isHermitian.sub
    (vecMulVec_psd u.ofLp).isHermitian, fun v ↦ ?_⟩
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    show v ⬝ᵥ u.ofLp = ⟪u, WithLp.toLp 2 v⟫_ℝ by simp [EuclideanSpace.inner_eq_star_dotProduct],
    show u.ofLp ⬝ᵥ v = ⟪u, WithLp.toLp 2 v⟫_ℝ by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm],
    show v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
    ← sq, sub_nonneg, ← mul_pow]
  exact (sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u (WithLp.toLp 2 v)) 2)
private lemma norm_vecMulVec_le {p : ℕ} (u : Euc p) : ‖vecMulVec u.ofLp u.ofLp‖ ≤ ‖u‖ ^ 2 := by
  by_cases hp : Nonempty (Fin p)
  · rw [← (vecMulVec_psd u.ofLp).lambdaMax_eq_norm,
      (vecMulVec_psd u.ofLp).isHermitian.lambdaMax_le_iff_le_smul_one]; exact vecMulVec_le_sq u
  · have := not_nonempty_iff.mp hp
    rw [Subsingleton.elim (vecMulVec u.ofLp u.ofLp) 0, norm_zero]; exact sq_nonneg ‖u‖
private lemma integral_mono_loewner {p : ℕ} {D : Type*} [MeasurableSpace D] {ν : Measure D}
    {f g : D → SqMat p} (hf : Integrable f ν) (hg : Integrable g ν) (hfg : ∀ᵐ x ∂ν, f x ≤ g x) :
    ∫ x, f x ∂ν ≤ ∫ x, g x ∂ν := by
  rw [Matrix.le_iff, ← integral_sub hg hf]; have hdiff := hg.sub hf
  have hpsd : ∀ᵐ x ∂ν, (g x - f x).PosSemidef := hfg.mono fun _ hx ↦ Matrix.le_iff.mp hx
  let T := (transposeLinearEquiv (Fin p) (Fin p) ℝ ℝ).toLinearMap.toContinuousLinearMap
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr ((T.integral_comp_comm hdiff).symm.trans
    (integral_congr_ae (hpsd.mono fun _ hx ↦ hx.isHermitian.isSymm))), fun v ↦ ?_⟩
  let L : SqMat p →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ⟨⟨fun M ↦ star v ⬝ᵥ (M *ᵥ v), fun _ _ ↦ by simp [add_mulVec, dotProduct_add]⟩,
      fun _ _ ↦ by simp [smul_mulVec, dotProduct_smul]⟩
  exact (L.integral_comp_comm hdiff).symm.trans_ge
    (integral_nonneg_of_ae (hpsd.mono fun _ hx ↦ hx.dotProduct_mulVec_nonneg v))
private lemma int_vecMulVec_rlv {p : ℕ} {D : Type*} [MeasurableSpace D] {ν : Measure D}
    [IsProbabilityMeasure ν] {Ω_dom : Set D} (hsupp : ν Ω_domᶜ = 0) {dGradU : D → Fin p → ℝ}
    (hmeas : Measurable dGradU) (hbdd : ∃ M_u : ℝ, ∀ x ∈ Ω_dom, ‖WithLp.toLp 2 (dGradU x)‖ ≤ M_u)
    {γ : ℝ} (hγ : 0 < γ) : let Ginf := populationResGN ν dGradU
    Integrable (fun x ↦ vecMulVec (ridgeLeverageVec Ginf γ (dGradU x)).ofLp
        (ridgeLeverageVec Ginf γ (dGradU x)).ofLp) ν ∧
      (∫ x, vecMulVec (ridgeLeverageVec Ginf γ (dGradU x)).ofLp
          (ridgeLeverageVec Ginf γ (dGradU x)).ofLp ∂ν) = Ginf * (Ginf + γ • 1)⁻¹ ∧
      (populationResGN ν dGradU).PosSemidef := by
  dsimp only; obtain ⟨M_u, hM_u⟩ := hbdd; have hae : ∀ᵐ x ∂ν, x ∈ Ω_dom := ae_iff.mpr hsupp
  have hc : Continuous (fun v : Fin p → ℝ ↦ vecMulVec v v) :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ by simp only [vecMulVec_apply]; fun_prop
  have hv_int : Integrable (fun x ↦ vecMulVec (dGradU x) (dGradU x)) ν :=
    Integrable.of_bound (hc.measurable.comp hmeas).aestronglyMeasurable (max M_u 0 ^ 2) <|
      hae.mono fun x hx ↦ (norm_vecMulVec_le (WithLp.toLp 2 (dGradU x))).trans
        (pow_le_pow_left₀ (norm_nonneg _) ((hM_u x hx).trans (le_max_left _ _)) 2)
  have hv_eq : (∫ x, vecMulVec (dGradU x) (dGradU x) ∂ν) = populationResGN ν dGradU := by
    ext i j; let evalIJ : SqMat p →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    change evalIJ (∫ x, vecMulVec (dGradU x) (dGradU x) ∂ν) = populationResGN ν dGradU i j
    rw [← evalIJ.integral_comp_comm hv_int, populationResGN_apply]; rfl
  have hG : (populationResGN ν dGradU).PosSemidef := by
    simpa [Matrix.le_iff] using ((show (0 : SqMat p) ≤ populationResGN ν dGradU by
      rw [← hv_eq, ← integral_zero D (SqMat p)]
      exact integral_mono_loewner (integrable_zero _ _ _) hv_int <|
        Filter.Eventually.of_forall fun _ ↦ by rw [Matrix.le_iff, sub_zero]; exact vecMulVec_psd _))
  let Sinv := posSemidefRpow (-1 / 2) (populationResGN ν dGradU + γ • 1)
  let conjCLM := (LinearMap.mulLeftRight ℝ (Sinv, Sinv)).toContinuousLinearMap
  have hfun : (fun x ↦ vecMulVec (ridgeLeverageVec (populationResGN ν dGradU) γ (dGradU x)).ofLp
        (ridgeLeverageVec (populationResGN ν dGradU) γ (dGradU x)).ofLp) =
      fun x ↦ conjCLM (vecMulVec (dGradU x) (dGradU x)) := by
    ext x i j; have hS : Sinv * vecMulVec (dGradU x) (dGradU x) * Sinv =
        vecMulVec (Sinv *ᵥ dGradU x) (Sinv *ᵥ dGradU x) := by
      rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, (isSymm_posSemidefRpow (-1 / 2) _).eq]
    exact (congrFun (congrFun hS i) j).symm
  refine ⟨hfun ▸ conjCLM.integrable_comp hv_int, ?_, hG⟩
  rw [hfun, conjCLM.integral_comp_comm hv_int, hv_eq]; exact (rpow_half_id hG hγ).2.2.1
/-- When `dGradU` is measurable and bounded a.e. on `Ω_dom`, `populationResGN ν dGradU` is PSD. -/
theorem populationResGN_posSemidef_of_bdd {p : ℕ} {D : Type*} [MeasurableSpace D] {ν : Measure D}
    [IsProbabilityMeasure ν] {Ω_dom : Set D} (hsupp : ν Ω_domᶜ = 0) {dGradU : D → Fin p → ℝ}
    (hmeas : Measurable dGradU) (hbdd : ∃ M_u : ℝ, ∀ x ∈ Ω_dom, ‖WithLp.toLp 2 (dGradU x)‖ ≤ M_u) :
    (populationResGN ν dGradU).PosSemidef := (int_vecMulVec_rlv hsupp hmeas hbdd zero_lt_one).2.2
/-- Expectation identity for squared norm of `ridgeLeverageVec`. -/
theorem integral_norm_ridgeLeverageVec_sq {p : ℕ} {D : Type*} [MeasurableSpace D] {ν : Measure D}
    [IsProbabilityMeasure ν] {Ω_dom : Set D} (hsupp : ν Ω_domᶜ = 0) {dGradU : D → Fin p → ℝ}
    (hmeas : Measurable dGradU) (hbdd : ∃ M_u : ℝ, ∀ x ∈ Ω_dom, ‖WithLp.toLp 2 (dGradU x)‖ ≤ M_u)
    {γ : ℝ} (hγ : 0 < γ) : let Ginf := populationResGN ν dGradU
    (∫ x, ‖ridgeLeverageVec Ginf γ (dGradU x)‖ ^ 2 ∂ν) = gammaEffectiveDim Ginf γ := by
  dsimp only; obtain ⟨hint, heq, _⟩ := int_vecMulVec_rlv hsupp hmeas hbdd hγ
  let trCLM := (traceLinearMap (Fin p) ℝ ℝ).toContinuousLinearMap
  have htr (x : D) : ‖ridgeLeverageVec (populationResGN ν dGradU) γ (dGradU x)‖ ^ 2 =
      trCLM (vecMulVec (ridgeLeverageVec (populationResGN ν dGradU) γ (dGradU x)).ofLp
        (ridgeLeverageVec (populationResGN ν dGradU) γ (dGradU x)).ofLp) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [trCLM, trace, vecMulVec_apply, sq]
  simp_rw [htr]; rw [trCLM.integral_comp_comm hint, heq]; rfl
/-- Equivalence of the two defining expressions for $\gamma$-ridge leverage coherence. -/
theorem gammaRidgeCoherence_eq_sSup_div_integral {p : ℕ} {D : Type*} [MeasurableSpace D]
    {ν : Measure D} [IsProbabilityMeasure ν] {Ω_dom : Set D} (hsupp : ν Ω_domᶜ = 0)
    {dGradU : D → Fin p → ℝ} (hmeas : Measurable dGradU)
    (hbdd : ∃ M_u : ℝ, ∀ x ∈ Ω_dom, ‖WithLp.toLp 2 (dGradU x)‖ ≤ M_u) {γ : ℝ} (hγ : 0 < γ) :
    let Ginf := populationResGN ν dGradU
    sSup ((fun x ↦ ‖ridgeLeverageVec Ginf γ (dGradU x)‖ ^ 2) '' Ω_dom) /
        (∫ x, ‖ridgeLeverageVec Ginf γ (dGradU x)‖ ^ 2 ∂ν) =
      gammaRidgeCoherence Ginf γ Ω_dom dGradU := by
  dsimp only; rw [integral_norm_ridgeLeverageVec_sq hsupp hmeas hbdd hγ, gammaRidgeCoherence_def]
private lemma bddAbove_rlv_sq {p : ℕ} {D : Type*} (Ginf : SqMat p) (γ : ℝ) {Ω_dom : Set D}
    {dGradU : D → Fin p → ℝ} (hbdd : ∃ M_u : ℝ, ∀ x ∈ Ω_dom, ‖WithLp.toLp 2 (dGradU x)‖ ≤ M_u) :
    BddAbove ((fun x ↦ ‖ridgeLeverageVec Ginf γ (dGradU x)‖ ^ 2) '' Ω_dom) := by
  obtain ⟨M_u, hM_u⟩ := hbdd; let Sinv := posSemidefRpow (-1 / 2) (Ginf + γ • 1)
  refine ⟨(‖Sinv‖ * max M_u 0) ^ 2, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2; rw [ridgeLeverageVec_def]
  exact (Sinv.l2_opNorm_mulVec _).trans
    (mul_le_mul_of_nonneg_left ((hM_u x hx).trans (le_max_left _ _)) (norm_nonneg _))
/-- When `0 < gammaEffectiveDim Ginf γ`, the $\gamma$-ridge leverage coherence is at least `1`. -/
theorem one_le_gammaRidgeCoherence {p : ℕ} {D : Type*} [MeasurableSpace D] {ν : Measure D}
    [IsProbabilityMeasure ν] {Ω_dom : Set D} (hsupp : ν Ω_domᶜ = 0) {dGradU : D → Fin p → ℝ}
    (hmeas : Measurable dGradU) (hbdd : ∃ M_u : ℝ, ∀ x ∈ Ω_dom, ‖WithLp.toLp 2 (dGradU x)‖ ≤ M_u)
    {γ : ℝ} (hγ : 0 < γ) (hdeff : 0 < gammaEffectiveDim (populationResGN ν dGradU) γ) :
    1 ≤ gammaRidgeCoherence (populationResGN ν dGradU) γ Ω_dom dGradU := by
  rw [gammaRidgeCoherence_def, one_le_div hdeff,
    ← integral_norm_ridgeLeverageVec_sq hsupp hmeas hbdd hγ]
  obtain ⟨hint, _, _⟩ := int_vecMulVec_rlv hsupp hmeas hbdd hγ
  let trCLM := (traceLinearMap (Fin p) ℝ ℝ).toContinuousLinearMap
  have hf_int :
      Integrable (fun x ↦ ‖ridgeLeverageVec (populationResGN ν dGradU) γ (dGradU x)‖ ^ 2) ν :=
    (trCLM.integrable_comp hint).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [PiLp.norm_sq_eq_of_L2]; simp [trCLM, trace, vecMulVec_apply, sq])
  exact (integral_mono_ae hf_int (integrable_const _) ((ae_iff.mpr hsupp).mono fun _ hx ↦
    le_csSup (bddAbove_rlv_sq _ γ hbdd) (mem_image_of_mem _ hx))).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-! ### 3. Finite-Sample Gauss-Newton Concentration -/
/-- Finite-sample Loewner concentration of `empiricalResGN` around `populationResGN`. -/
theorem finite_sample_gn_concentration {p nres : ℕ} (hp : 0 < p) (hnres : 0 < nres)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {D : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν] {Ω_dom : Set D}
    (hsupp : ν Ω_domᶜ = 0) {dGradU : D → Fin p → ℝ} (hmeas : Measurable dGradU)
    (hbdd : ∃ M_u : ℝ, ∀ x ∈ Ω_dom, ‖WithLp.toLp 2 (dGradU x)‖ ≤ M_u) {γ : ℝ} (hγ_pos : 0 < γ)
    (hγ_lt : γ < (populationResGN_isHermitian ν dGradU).eigenvalues₀ ⟨0, by simp; omega⟩)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) {xr : Fin nres → Ω_prob → D} (hxr_ind : iIndepFun xr P)
    (hxr_meas : ∀ i, AEMeasurable (xr i) P) (hxr_law : ∀ i, Measure.map (xr i) P = ν)
    (hnres_ge : let Ginf := populationResGN ν dGradU
      40 * gammaRidgeCoherence Ginf γ Ω_dom dGradU * gammaEffectiveDim Ginf γ *
        Real.log (8 * gammaEffectiveDim Ginf γ / δ) ≤ (nres : ℝ)) :
    let Ginf := populationResGN ν dGradU
    1 - δ ≤ P.real {ω | (1 / 2 : ℝ) • (Ginf - γ • 1) ≤ empiricalResGN (fun i ↦ dGradU (xr i ω)) ∧
      empiricalResGN (fun i ↦ dGradU (xr i ω)) ≤ (1 / 2 : ℝ) • (3 • Ginf + γ • 1)} := by
  dsimp only at hnres_ge ⊢; have _ : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
  have hn_pos : (0 : ℝ) < (nres : ℝ) := Nat.cast_pos.mpr hnres
  set Ginf := populationResGN ν dGradU; set Dγ := Ginf * (Ginf + γ • 1)⁻¹
  set deff := gammaEffectiveDim Ginf γ
  have hG := populationResGN_posSemidef_of_bdd hsupp hmeas hbdd
  set c := sSup ((fun x ↦ ‖ridgeLeverageVec Ginf γ (dGradU x)‖ ^ 2) '' Ω_dom)
  obtain ⟨hdeff_gt, hD_gt, hD_norm⟩ := half_lt_gammaEffectiveDim_and_norm hp hG hγ_pos hγ_lt
  have hdeff_pos : 0 < deff := by linarith
  obtain ⟨hD_psd, _⟩ := dampedOp_psd_le_one hG hγ_pos
  have hcmul : gammaRidgeCoherence Ginf γ Ω_dom dGradU * deff = c := div_mul_cancel₀ c hdeff_pos.ne'
  have hc_ge : deff ≤ c := by
    nlinarith [one_le_gammaRidgeCoherence hsupp hmeas hbdd hγ_pos hdeff_pos]
  have hc_pos : 0 < c := by linarith
  have hBdd := bddAbove_rlv_sq Ginf γ hbdd; let v (x : D) := ridgeLeverageVec Ginf γ (dGradU x)
  let A (x : D) : SqMat p := vecMulVec (v x).ofLp (v x).ofLp; let r := (1 : ℝ) / (nres : ℝ)
  let g (x : D) : SqMat p := r • (A x - Dγ); let X (i : Fin nres) (ω : Ω_prob) := g (xr i ω)
  have hAm : Measurable A := (continuous_pi (fun _ ↦ continuous_pi fun _ ↦ by
    simp only [ridgeLeverageVec_def, WithLp.ofLp_toLp, vecMulVec_apply, mulVec, dotProduct]
    fun_prop) : Continuous fun u : Fin p → ℝ ↦
    vecMulVec (ridgeLeverageVec Ginf γ u).ofLp (ridgeLeverageVec Ginf γ u).ofLp).measurable.comp
    hmeas
  have hgm : Measurable g := (hAm.sub measurable_const).const_smul r
  have hxr_dom (i : Fin nres) : ∀ᵐ ω ∂P, xr i ω ∈ Ω_dom := by
    obtain ⟨U, hUs, hUm, hUn⟩ := exists_measurable_superset_of_null hsupp; rw [ae_iff]
    exact measure_mono_null (fun _ h ↦ hUs h)
      (by rw [← Measure.map_apply_of_aemeasurable (hxr_meas i) hUm, hxr_law i]; exact hUn)
  have hgs (x : D) : (g x).IsSymm :=
    ((vecMulVec_psd _).isHermitian.isSymm.sub hD_psd.isHermitian.isSymm).smul _
  have hDc : Dγ ≤ c • 1 := by
    rw [← hD_psd.isHermitian.lambdaMax_le_iff_le_smul_one, hD_psd.lambdaMax_eq_norm]
    have h1 : Dγ.intrinsicDim * ‖Dγ‖ = deff :=
      by rw [intrinsicDim_def]; exact div_mul_cancel₀ _ (by linarith : ‖Dγ‖ ≠ 0)
    nlinarith [hD_psd.one_le_intrinsicDim_of_ne_zero (norm_pos_iff.mp (by linarith))]
  have hgn {x : D} (hx : x ∈ Ω_dom) : ‖g x‖ ≤ c / (nres : ℝ) := by
    have hA_le : A x ≤ c • 1 := (vecMulVec_le_sq (v x)).trans <| by
      rw [Matrix.le_iff, ← sub_smul]
      exact PosDef.one.posSemidef.smul (sub_nonneg.mpr (le_csSup hBdd ⟨_, hx, rfl⟩))
    have hsym := (vecMulVec_psd (v x).ofLp).isHermitian.isSymm.sub hD_psd.isHermitian.isSymm
    have hnd : ‖A x - Dγ‖ ≤ c := (hsym.norm_le_iff_lambdaMax_le c).mpr
      ⟨(hsym.lambdaMax_le_iff_le_smul_one c).mpr
        (sub_le_iff_le_add.mpr (hA_le.trans (le_add_of_nonneg_right hD_psd.nonneg))),
       (hsym.neg.lambdaMax_le_iff_le_smul_one c).mpr <| by
         rw [neg_sub]; exact sub_le_iff_le_add.mpr
           (hDc.trans (le_add_of_nonneg_right (vecMulVec_psd _).nonneg))⟩
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hnd hn_pos.le
  obtain ⟨hAi, hAmn, _⟩ := int_vecMulVec_rlv hsupp hmeas hbdd hγ_pos
  change Integrable A ν at hAi; change ∫ x, A x ∂ν = Dγ at hAmn
  have hgi : Integrable g ν := (hAi.sub (integrable_const Dγ)).smul r
  have hXm : ∀ i ∈ (univ : Finset (Fin nres)), ∫ ω, X i ω ∂P = 0 := fun i _ ↦ by
    rw [show ∫ ω, g (xr i ω) ∂P = ∫ x, g x ∂ν by rw [← hxr_law i,
      integral_map (hxr_meas i) (hxr_law i ▸ hgi.aestronglyMeasurable)], integral_smul,
      integral_sub hAi (integrable_const Dγ), hAmn, integral_const, probReal_univ, one_smul,
      sub_self, smul_zero]
  let b := c / (nres : ℝ); let V := b • Dγ
  have hVne : V ≠ 0 := norm_pos_iff.mp <| by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; exact mul_pos (by positivity) (by linarith)
  have hXvar : ∑ i ∈ (univ : Finset (Fin nres)), ∫ ω, (X i ω) ^ 2 ∂P ≤ V := by
    have hae : ∀ᵐ x ∂ν, x ∈ Ω_dom := ae_iff.mpr hsupp
    have hIP {f : D → SqMat p} (hm : Measurable f) (R : ℝ) (hb : ∀ x ∈ Ω_dom, ‖f x‖ ≤ R) :
        Integrable (fun x ↦ (f x) ^ 2) ν := Integrable.of_bound
      (hm.pow_const 2).aestronglyMeasurable (R ^ 2) <| hae.mono fun x hx ↦
      (norm_pow_le' _ (by omega)).trans (pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2)
    have hgsi := hIP hgm b fun _ hx ↦ hgn hx
    have hAsi := hIP hAm c fun _ hx ↦ (norm_vecMulVec_le _).trans (le_csSup hBdd ⟨_, hx, rfl⟩)
    have hAsq : (∫ x, (A x) ^ 2 ∂ν) ≤ c • Dγ := by
      refine (integral_mono_loewner hAsi (hAi.smul c) ?_).trans_eq
        (by rw [← hAmn]; exact integral_smul c A)
      filter_upwards [hae] with x hx
      have hs : (A x) ^ 2 = (‖v x‖ ^ 2) • A x := by
        rw [sq]; dsimp only [A]; rw [vecMulVec_mul_vecMulVec, vecMulVec_smul,
          ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (A x) ^ 2 ≤ c • A x; rw [hs, Matrix.le_iff, ← sub_smul]
      exact (vecMulVec_psd _).smul (sub_nonneg.mpr (le_csSup hBdd ⟨_, hx, rfl⟩))
    have hdsq : (∫ x, (A x - Dγ) ^ 2 ∂ν) ≤ c • Dγ := by
      let mR := (LinearMap.mulRight ℝ Dγ).toContinuousLinearMap
      let mL := (LinearMap.mulLeft ℝ Dγ).toContinuousLinearMap
      have h1 := hAsi.sub (mR.integrable_comp hAi); have h2 := h1.sub (mL.integrable_comp hAi)
      have heq_int : ∫ x, (A x - Dγ) ^ 2 ∂ν = (∫ x, (A x) ^ 2 ∂ν) - Dγ ^ 2 := by
        rw [show (fun x ↦ (A x - Dγ) ^ 2) = fun x ↦ A x ^ 2 - mR (A x) - mL (A x) + Dγ ^ 2 by
            funext x; dsimp only [mR, mL]; simp [sq, Matrix.sub_mul, Matrix.mul_sub]; abel,
          integral_add (by exact h2) (integrable_const _),
          integral_sub (by exact h1) (mL.integrable_comp hAi),
          integral_sub hAsi (mR.integrable_comp hAi), mR.integral_comp_comm hAi,
          mL.integral_comp_comm hAi, hAmn, integral_const, probReal_univ, one_smul]
        simp [mR, mL, sq]
      have hDsq : 0 ≤ Dγ ^ 2 := by
        have hDh : Dγᴴ = Dγ := hD_psd.isHermitian.eq
        rw [sq]; nth_rw 1 [← hDh]; exact (posSemidef_conjTranspose_mul_self Dγ).nonneg
      exact heq_int.trans_le ((sub_le_self _ hDsq).trans hAsq)
    have htm (i : Fin nres) : ∫ ω, (X i ω) ^ 2 ∂P ≤ (r ^ 2 * c) • Dγ := by
      have hmap : ∫ ω, (g (xr i ω)) ^ 2 ∂P = ∫ x, (g x) ^ 2 ∂ν := by
        rw [← hxr_law i, integral_map (hxr_meas i) (hxr_law i ▸ hgsi.aestronglyMeasurable)]
      change ∫ ω, (g (xr i ω)) ^ 2 ∂P ≤ _
      rw [hmap, show (fun x ↦ (g x) ^ 2) = fun x ↦ (r ^ 2) • (A x - Dγ) ^ 2 by
          funext x; simp [g, sq, smul_smul], integral_smul, ← smul_smul, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hdsq).smul (sq_nonneg _)
    refine (sum_le_sum fun i _ ↦ htm i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1; simp only [b, r]; field_simp [hn_pos.ne']
  have hbern := intrinsic_matrix_bernstein_norm (hxr_ind.comp (fun _ ↦ g) (fun _ ↦ hgm))
    (fun i ↦ hgm.comp_aemeasurable (hxr_meas i)) (div_nonneg hc_pos.le hn_pos.le)
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ hgs _) hXm
    (fun i _ ↦ (hxr_dom i).mono fun _ hω ↦ hgn hω) (hD_psd.smul (by positivity)) hXvar
    (s := (1 / 2 : ℝ)) (by norm_num) (Or.inr hVne)
  have htail : P.real {ω | (1 / 2 : ℝ) ≤ ‖∑ i : Fin nres, X i ω‖} ≤ δ := by
    let den := ‖V‖ + b * (1 / 2 : ℝ) / 3
    have hid : 4 * V.intrinsicDim ≤ 8 * deff := by
      rw [intrinsicDim_smul_of_pos Dγ (div_pos hc_pos hn_pos), intrinsicDim_def]
      have : Dγ.trace / ‖Dγ‖ ≤ 2 * deff :=
        (div_le_iff₀ (by linarith)).mpr (by change deff ≤ _; nlinarith)
      linarith
    have hVn : ‖V‖ ≤ b := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) hD_norm
    have hlp : 0 < log (8 * deff / δ) := log_pos (by rw [lt_div_iff₀ hδ_pos]; nlinarith [hδ_le])
    have hu : log (8 * deff / δ) ≤ ((1 / 2 : ℝ) ^ 2 / 2) / den := by
      have h40 : 40 * c * log (8 * deff / δ) ≤ (nres : ℝ) := by rw [← hcmul]; linarith
      refine (show log (8 * deff / δ) ≤ (3 / 28 : ℝ) * ((nres : ℝ) / c) by
        rw [mul_div_assoc', le_div_iff₀ hc_pos]; nlinarith).trans <|
        (show (3 / 28 : ℝ) * ((nres : ℝ) / c) = ((1 / 2 : ℝ) ^ 2 / 2) / ((7 / 6 : ℝ) * b) by
          simp only [b]; field_simp [hc_pos.ne', hn_pos.ne']; ring).trans_le <|
        div_le_div_of_nonneg_left (by norm_num)
          (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hVne) (by positivity))
          (by dsimp [den]; linarith)
    have he : exp (-((1 / 2 : ℝ) ^ 2 / 2) / den) ≤ δ / (8 * deff) := by
      rw [neg_div, exp_neg, show δ / (8 * deff) = (exp (log (8 * deff / δ)))⁻¹ by
        rw [exp_log (by positivity), inv_div]]
      exact inv_anti₀ (exp_pos _) (exp_le_exp.mpr hu)
    exact (hbern.trans (mul_le_mul hid he (exp_nonneg _) (by positivity))).trans_eq
      (mul_div_cancel₀ δ (by positivity))
  have huniv : (univ : Set Ω_prob) ⊆ {ω | (1 / 2 : ℝ) ≤ ‖∑ i : Fin nres, X i ω‖} ∪
      {ω | (1 / 2 : ℝ) • (Ginf - γ • 1) ≤ empiricalResGN (fun i ↦ dGradU (xr i ω)) ∧
        empiricalResGN (fun i ↦ dGradU (xr i ω)) ≤ (1 / 2 : ℝ) • (3 • Ginf + γ • 1)} := by
    intro ω _; by_cases hge : (1 / 2 : ℝ) ≤ ‖∑ i : Fin nres, X i ω‖; · exact Or.inl hge
    refine Or.inr ?_; let Y := ∑ i : Fin nres, X i ω
    let Gemp := empiricalResGN (fun i ↦ dGradU (xr i ω))
    have hYs : Y.IsSymm := sum_induction _ (fun M : SqMat p ↦ M.IsSymm)
      (fun _ _ hA hB ↦ hA.add hB) (by simp [IsSymm]) fun i _ ↦ hgs (xr i ω)
    obtain ⟨hY1, hY2⟩ := (hYs.norm_le_iff_lambdaMax_le (1 / 2)).mp (le_of_not_ge hge)
    obtain ⟨hSS, hSSinv, _, hSD⟩ := rpow_half_id hG hγ_pos
    let S := posSemidefRpow (1 / 2) (Ginf + γ • 1); have hSs : S.IsSymm := isSymm_posSemidefRpow _ _
    have hSY : S * Y * S = Gemp - Ginf := by
      have hYs1 : Y = r • ((∑ i : Fin nres, A (xr i ω)) - (nres : ℝ) • Dγ) := by
        simp only [Y, X, g, ← smul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
          Nat.cast_smul_eq_nsmul]
      have hsc : S * (∑ i : Fin nres, A (xr i ω)) * S =
          ∑ i : Fin nres, vecMulVec (dGradU (xr i ω)) (dGradU (xr i ω)) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]; refine sum_congr rfl fun i _ ↦ ?_; dsimp only [A, v]
        rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, hSs.eq, ridgeLeverageVec_def,
          WithLp.ofLp_toLp, mulVec_mulVec, hSSinv, one_mulVec]
      rw [hYs1, Matrix.mul_smul, smul_mul, Matrix.mul_sub, Matrix.sub_mul, hsc, Matrix.mul_smul,
        smul_mul, hSD, smul_sub, smul_smul, one_div_mul_cancel hn_pos.ne', one_smul,
        ← empiricalResGN_def]
    have hS1 : S * ((1 / 2 : ℝ) • 1) * S = (1 / 2 : ℝ) • (Ginf + γ • 1) := by
      rw [Matrix.mul_smul, smul_mul, Matrix.mul_one, hSS]
    have hcg {M₁ M₂ : SqMat p} (hle : M₁ ≤ M₂) : S * M₁ * S ≤ S * M₂ * S := by
      rw [Matrix.le_iff] at hle ⊢; rw [show S * M₂ * S - S * M₁ * S = Sᴴ * (M₂ - M₁) * S by
        rw [conjTranspose_eq_transpose_of_trivial, hSs.eq, ← Matrix.sub_mul, ← Matrix.mul_sub]]
      exact hle.conjTranspose_mul_mul_same S
    have hcu := hcg ((hYs.lambdaMax_le_iff_le_smul_one _).mp hY1)
    have hcl := hcg ((hYs.neg.lambdaMax_le_iff_le_smul_one _).mp hY2)
    rw [hSY, hS1] at hcu; rw [Matrix.mul_neg, Matrix.neg_mul, hSY, hS1] at hcl
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff] at hcl ⊢
      rwa [show Gemp - (1 / 2 : ℝ) • (Ginf - γ • 1) = (1 / 2 : ℝ) • (Ginf + γ • 1) -
        -(Gemp - Ginf) by simp only [sub_eq_add_neg, neg_neg, smul_add, smul_neg]; module]
    · rw [Matrix.le_iff] at hcu ⊢
      rwa [show (1 / 2 : ℝ) • (3 • Ginf + γ • 1) - Gemp = (1 / 2 : ℝ) • (Ginf + γ • 1) -
        (Gemp - Ginf) by
        simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, sub_eq_add_neg, smul_add]; module]
  linarith [probReal_univ.symm.trans_le
    ((measureReal_mono huniv (measure_ne_top P _)).trans (measureReal_union_le _ _))]
/-! ### 4. Fast Empirical Gauss-Newton Spectral Decay and Counterexample -/
private lemma eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ :=
  LinearMap.IsSymmetric.eigenvalues_congr (congrArg toEuclideanLin h)
    (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB)
    finrank_euclideanSpace
private lemma eigenvalues₀_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hle : A ≤ B) (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  refine LinearMap.IsSymmetric.eigenvalue_mono (isSymmetric_toEuclideanLin_iff.mpr hA)
    (isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace (fun x ↦ ?_) k
  have hnn := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  simpa [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct_comm] using hnn
private lemma eigenvalues₀_affine {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (hAB : (a • A + b • (1 : Matrix ι ι ℝ)).IsHermitian) (k : Fin (Fintype.card ι)) :
    hAB.eigenvalues₀ k = a * hA.eigenvalues₀ k + b := by
  let hSA := isSymmetric_toEuclideanLin_iff.mpr hA
  let hSAB := isSymmetric_toEuclideanLin_iff.mpr hAB
  let hn : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  let w := hSA.eigenvectorBasis hn
  have hanti : Antitone (fun i : Fin (Fintype.card ι) ↦ a * hA.eigenvalues₀ i + b) :=
    fun _ _ hij ↦ by
      dsimp only; linarith [mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) ha]
  refine congrFun (hSAB.eigenvalues_eq_of_eigenbasis hn w hanti fun i ↦ ?_) k
  have hlin : (a • A + b • (1 : Matrix ι ι ℝ)).toEuclideanLin (w i) =
      a • A.toEuclideanLin (w i) + b • w i := by ext r; simp [toLpLin_apply]
  rw [hlin, hSA.apply_eigenvectorBasis hn i, smul_smul, ← add_smul]; rfl
private lemma eigenvalues₀_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ)
    (hc : (c • (1 : Matrix ι ι ℝ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])
    (k : Fin (Fintype.card ι)) : hc.eigenvalues₀ k = c := by
  have heq : (0 : ℝ) • (0 : Matrix ι ι ℝ) + c • 1 = c • (1 : Matrix ι ι ℝ) := by simp
  have hAB : ((0 : ℝ) • (0 : Matrix ι ι ℝ) + c • 1).IsHermitian := heq.symm ▸ hc
  rw [← congrFun (eigenvalues₀_congr heq hAB hc) k,
    eigenvalues₀_affine isHermitian_zero le_rfl c hAB k, zero_mul, zero_add]
/-- Polynomial-decay effective-dimension prefactor `C₁ = ((4α-1)/(2α-1)) C^{1/(2α)}`. -/
def polyDecayConst (C α : ℝ) : ℝ := ((4 * α - 1) / (2 * α - 1)) * C ^ (1 / (2 * α))
theorem polyDecayConst_def (C α : ℝ) :
    polyDecayConst C α = ((4 * α - 1) / (2 * α - 1)) * C ^ (1 / (2 * α)) := by rfl
/-- `polyDecayConst C α` is strictly positive whenever `1 / 2 < α` and `0 < C`. -/
theorem polyDecayConst_pos {C α : ℝ} (hα : 1 / 2 < α) (hC : 0 < C) : 0 < polyDecayConst C α :=
  mul_pos (div_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hC _)
/-- Polynomial decay $\lambda_j(G_\infty) \le C(j+1)^{-2\alpha}$ ($\alpha>1/2$) gives
$d_{\mathrm{eff}}^\gamma \le C_1\gamma^{-1/(2\alpha)}$. -/
theorem gammaEffectiveDim_le_of_poly_decay {p : ℕ} {Ginf : Matrix (Fin p) (Fin p) ℝ}
    (hG : Ginf.PosSemidef) {C α γ : ℝ} (hα : 1 / 2 < α) (hC : 0 < C) (hγ : 0 < γ)
    (hdecay : ∀ j : Fin (Fintype.card (Fin p)),
      hG.isHermitian.eigenvalues₀ j ≤ C * ((j.val + 1 : ℝ) ^ (-2 * α))) :
    gammaEffectiveDim Ginf γ ≤ polyDecayConst C α * γ ^ (-1 / (2 * α)) := by
  have h2a : 0 < 2 * α - 1 := by linarith
  let term : ℕ → ℝ := fun k ↦ min 1 ((C / γ) * (k : ℝ) ^ (-2 * α))
  let N : ℝ := (C / γ) ^ (1 / (2 * α)); have hNp : 0 < N := Real.rpow_pos_of_pos (div_pos hC hγ) _
  have hNpow : N ^ (2 * α) = C / γ := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
  let m : ℕ := if N < 1 then 2 else ⌊N⌋₊ + 2; let K := max (p + 1) m
  have hsum : gammaEffectiveDim Ginf γ ≤ ∑ k ∈ Finset.Ico 1 K, term k := by
    rw [gammaEffectiveDim_eq_sum_eigenvalues₀ hG hγ]
    refine (sum_le_sum (g := fun j ↦ term (j.val + 1)) fun j _ ↦ le_min
      ((div_le_one (by linarith [hG.eigenvalues₀_nonneg j])).mpr (by linarith))
      (((div_le_div_of_nonneg_left (hG.eigenvalues₀_nonneg j) hγ
        (by linarith [hG.eigenvalues₀_nonneg j])).trans
        (div_le_div_of_nonneg_right (hdecay j) hγ.le)).trans_eq (by push_cast; ring))).trans ?_
    have he : ∑ j : Fin (Fintype.card (Fin p)), term (j.val + 1) = ∑ i : Fin p, term (i.val + 1) :=
      (Equiv.sum_comp (finCongr (Fintype.card_fin p).symm) fun j ↦ term (j.val + 1)).symm
    rw [he, Fin.sum_univ_eq_sum_range (fun k ↦ term (k + 1)) p, range_eq_Ico,
      sum_Ico_add' term 0 p 1, zero_add]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (le_max_left _ _)) fun _ _ _ ↦
      le_min zero_le_one (by positivity)
  have hhead : ∑ k ∈ Finset.Ico 1 m, term k ≤ 2 * N := by
    by_cases hN1 : N < 1
    · rw [show m = 2 by simp [m, hN1], show Finset.Ico 1 2 = {1} by decide, sum_singleton]
      have ht1 : term 1 ≤ N := (min_le_right _ _).trans <| by
        simpa [term, hNpow] using
          Real.rpow_le_rpow_of_exponent_ge hNp hN1.le (by linarith : 1 ≤ 2 * α)
      linarith
    · rw [show m = ⌊N⌋₊ + 2 by simp [m, hN1]]; exact (sum_le_sum fun _ _ ↦ min_le_left _ _).trans
        (by simp [Nat.cast_add_one]; linarith [Nat.floor_le hNp.le])
  have htail_r : ∑ k ∈ Finset.Ico m K, (k : ℝ) ^ (-2 * α) ≤
      (((m - 1 : ℕ) : ℝ) ^ (1 - 2 * α)) / (2 * α - 1) := by
    let u : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 - 2 * α) / (2 * α - 1)
    have htel (n : ℕ) :
        ∑ k ∈ Finset.Ico m (m + n), (u (k - 1) - u k) = u (m - 1) - u (m + n - 1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.add_succ, sum_Ico_succ_top (Nat.le_add_right m n), ih,
          show m + n + 1 - 1 = m + n by omega]; ring
    have hterm : ∀ k ∈ Finset.Ico m K, (k : ℝ) ^ (-2 * α) ≤ u (k - 1) - u k := fun k hk ↦ by
      have hm2 : 2 ≤ m := by dsimp only [m]; split_ifs <;> omega
      have hk2 : 2 ≤ k := hm2.trans (Finset.mem_Ico.mp hk).1
      have hke : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
      have hpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      let g : ℝ → ℝ := fun x ↦ x ^ (1 - 2 * α); let a : ℝ := ((k - 1 : ℕ) : ℝ)
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g _ (by linarith : a < a + 1)
        (fun x hx ↦ (Real.hasDerivAt_rpow_const (p := 1 - 2 * α)
          (Or.inl (lt_of_lt_of_le hpos hx.1).ne')).continuousAt.continuousWithinAt)
        (fun x hx ↦ Real.hasDerivAt_rpow_const (p := 1 - 2 * α) (Or.inl (hpos.trans hx.1).ne'))
      have hceq : (a ^ (1 - 2 * α) - (a + 1) ^ (1 - 2 * α)) / (2 * α - 1) = c ^ (-2 * α) := by
        have hs : g (a + 1) - g a = (1 - 2 * α) * c ^ (-2 * α) := by
          rw [show (a + 1) - a = 1 by ring, div_one] at hsl
          rw [← hsl, show 1 - 2 * α - 1 = -2 * α by ring]
        rw [show a ^ (1 - 2 * α) - (a + 1) ^ (1 - 2 * α) = -(g (a + 1) - g a) by
          dsimp [g]; ring, hs]; field_simp [h2a.ne']; ring
      have hlec := Real.rpow_le_rpow_of_nonpos (hpos.trans hc.1) hc.2.le (by linarith : -2 * α ≤ 0)
      rw [← hceq, sub_div] at hlec; simpa only [u, a, hke] using hlec
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (le_max_right (p + 1) m : m ≤ K)
    change ∑ k ∈ Finset.Ico m K, _ ≤ _; rw [show K = m + n from hn]
    exact (sum_le_sum fun k hk ↦ hterm k (show k ∈ Finset.Ico m K by
      rwa [show K = m + n from hn])).trans ((htel n).trans_le
        (sub_le_self _ (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) h2a.le)))
  have htail : ∑ k ∈ Finset.Ico m K, term k ≤ N / (2 * α - 1) := by
    have hpl : N ^ (2 * α) * (((m - 1 : ℕ) : ℝ) ^ (1 - 2 * α)) ≤ N := by
      by_cases hN1 : N < 1
      · rw [show m = 2 by simp [m, hN1]]
        simpa using Real.rpow_le_rpow_of_exponent_ge hNp hN1.le (by linarith : 1 ≤ 2 * α)
      · have hNlt : N ≤ ((m - 1 : ℕ) : ℝ) := by
          rw [show m = ⌊N⌋₊ + 2 by simp [m, hN1], show ⌊N⌋₊ + 2 - 1 = ⌊N⌋₊ + 1 by omega]
          exact_mod_cast (Nat.lt_floor_add_one N).le
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hNp hNlt (by linarith))
          (by positivity)).trans_eq (by rw [← Real.rpow_add hNp,
            show 2 * α + (1 - 2 * α) = 1 by ring, Real.rpow_one])
    refine ((sum_le_sum fun _ _ ↦ min_le_right _ _).trans_eq (by
      rw [← hNpow, Finset.mul_sum])).trans
        ((mul_le_mul_of_nonneg_left htail_r (by positivity)).trans ?_)
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hpl h2a.le
  rw [polyDecayConst_def, mul_assoc, show C ^ (1 / (2 * α)) * γ ^ (-1 / (2 * α)) = N by
    rw [show -1 / (2 * α) = -(1 / (2 * α)) by ring, Real.rpow_neg hγ.le, ← Real.inv_rpow hγ.le,
      ← Real.mul_rpow hC.le (inv_nonneg.mpr hγ.le), ← div_eq_mul_inv]]
  have hm1 : 1 ≤ m := by dsimp only [m]; split_ifs <;> omega
  rw [← sum_Ico_consecutive term hm1 (le_max_right _ _)] at hsum
  have hcomb : 2 * N + N / (2 * α - 1) = ((4 * α - 1) / (2 * α - 1)) * N := by
    field_simp [h2a.ne']; ring
  linarith [hsum, hhead, htail]
/-- If `4 * gammaEffectiveDim Ginf γ ≤ r` (`1 ≤ r ≤ p`), the `r`-th eigenvalue is `≤ γ / 3`. -/
theorem eigenvalues₀_le_div_three_of_four_mul_effectiveDim {p r : ℕ}
    {Ginf : Matrix (Fin p) (Fin p) ℝ} (hG : Ginf.PosSemidef) {γ : ℝ} (hγ : 0 < γ)
    (hr : 1 ≤ r) (hrp : r ≤ p) (hdeff : 4 * gammaEffectiveDim Ginf γ ≤ (r : ℝ)) :
    hG.isHermitian.eigenvalues₀ ⟨r - 1, by simp; omega⟩ ≤ γ / 3 := by
  let idx : Fin (Fintype.card (Fin p)) := ⟨r - 1, by simp; omega⟩
  let lam_r := hG.isHermitian.eigenvalues₀ idx; have hlam_nn := hG.eigenvalues₀_nonneg idx
  let emb : Fin r ↪ Fin (Fintype.card (Fin p)) :=
    ⟨fun k ↦ ⟨k.val, by simp; omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hsub : (r : ℝ) * (lam_r / (lam_r + γ)) ≤ gammaEffectiveDim Ginf γ := by
    rw [gammaEffectiveDim_eq_sum_eigenvalues₀ hG hγ]
    refine le_trans (b := ∑ k : Fin r, hG.isHermitian.eigenvalues₀ (emb k) /
        (hG.isHermitian.eigenvalues₀ (emb k) + γ)) ?_ ?_
    · rw [show (r : ℝ) * (lam_r / (lam_r + γ)) = ∑ _k : Fin r, lam_r / (lam_r + γ) by
        simp [sum_const, nsmul_eq_mul]]
      exact sum_le_sum fun k _ ↦ by
        have hnn := hG.eigenvalues₀_nonneg (emb k)
        have hle : lam_r ≤ hG.isHermitian.eigenvalues₀ (emb k) :=
          hG.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · let f : Fin (Fintype.card (Fin p)) → ℝ := fun j ↦
        hG.isHermitian.eigenvalues₀ j / (hG.isHermitian.eigenvalues₀ j + γ)
      change ∑ k : Fin r, f (emb k) ≤ ∑ j, f j; rw [← sum_map univ emb]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦
        div_nonneg (hG.eigenvalues₀_nonneg j) (by linarith [hG.eigenvalues₀_nonneg j])
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfrac_le : 4 * (lam_r / (lam_r + γ)) ≤ 1 := by nlinarith
  rw [mul_div_assoc', div_le_one (by linarith)] at hfrac_le; linarith
private lemma emp_gn_event {p nres : ℕ} (hnres : 1 ≤ nres) (hnres_le_p : nres ≤ p)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {D : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
    {Ω_dom : Set D} (hsupp : ν Ω_domᶜ = 0) {D_op : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν}
    {φ : Fin p → Lp ℝ 2 ν} (hA : IsUnit (featureGramMatrix φ)) {dGradU : D → Fin p → ℝ}
    (hmeas : Measurable dGradU) (hbdd : ∃ M_u : ℝ, ∀ x ∈ Ω_dom, ‖WithLp.toLp 2 (dGradU x)‖ ≤ M_u)
    (hd_ae : ∀ k : Fin p, ∀ᵐ x ∂ν, (D_op (φ k) : D → ℝ) x = dGradU x k)
    {C α : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hdecay : ∀ j : Fin (Fintype.card (Fin p)),
      finiteRankTopEigenvalues p (hermitianSquareOp D_op ∘L kernelIntegralOp φ) j ≤
        C * ((j.val + 1 : ℝ) ^ (-2 * α)))
    (hγ_lt : (nres : ℝ) ^ (-α) <
      (populationResGN_isHermitian ν dGradU).eigenvalues₀ ⟨0, by simp; omega⟩)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) {xr : Fin nres → Ω_prob → D} (hxr_ind : iIndepFun xr P)
    (hxr_meas : ∀ i, AEMeasurable (xr i) P) (hxr_law : ∀ i, Measure.map (xr i) P = ν)
    (hnres_ge : let Ginf := populationResGN ν dGradU
      40 * polyDecayConst C α * gammaRidgeCoherence Ginf ((nres : ℝ) ^ (-α)) Ω_dom dGradU *
        log (8 * polyDecayConst C α * sqrt (nres : ℝ) / δ) ≤ sqrt (nres : ℝ)) :
    let Ginf := populationResGN ν dGradU; let γ := (nres : ℝ) ^ (-α)
    1 - δ ≤ P.real {ω | (1 / 2 : ℝ) • (Ginf - γ • 1) ≤ empiricalResGN (fun i ↦ dGradU (xr i ω)) ∧
      (empiricalResGN_isHermitian (fun i ↦ dGradU (xr i ω))).eigenvalues₀
        ⟨nres - 1, by simp; omega⟩ ≤ γ} := by
  dsimp only at hnres_ge ⊢; have hp : 0 < p := by omega
  have hn_pos : (0 : ℝ) < (nres : ℝ) := Nat.cast_pos.mpr hnres
  set Ginf := populationResGN ν dGradU; set γ := (nres : ℝ) ^ (-α); set sqN := sqrt (nres : ℝ)
  set C₁ := polyDecayConst C α; have hC1 : 0 < C₁ := polyDecayConst_pos hα hC
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hn_pos _
  have hG : Ginf.PosSemidef := populationResGN_posSemidef_of_bdd hsupp hmeas hbdd
  have hγr : γ ^ (-1 / (2 * α)) = sqN := by
    dsimp only [sqN]; rw [sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1
    field_simp [show α ≠ 0 by linarith]
  have hdeff_le : gammaEffectiveDim Ginf γ ≤ C₁ * sqN :=
    hγr ▸ gammaEffectiveDim_le_of_poly_decay hG hα hC hγ_pos fun j ↦ by
      rw [congrFun (eigenvalues₀_congr (populationResGN_eq_opPopGN_of_ae_eq ν D_op φ dGradU hd_ae)
        hG.isHermitian (opPopGN_isHermitian D_op φ)) j,
        (opPopGN_spectrum_of_isUnit_featureGramMatrix D_op φ hA).2.2.2.2 j]; exact hdecay j
  obtain ⟨hdeff_gt, _, _⟩ := half_lt_gammaEffectiveDim_and_norm hp hG hγ_pos hγ_lt
  have hcoh : 1 ≤ gammaRidgeCoherence Ginf γ Ω_dom dGradU :=
    one_le_gammaRidgeCoherence hsupp hmeas hbdd hγ_pos (by linarith)
  have h8gt : 4 < 8 * gammaEffectiveDim Ginf γ / δ := (by linarith :
    (4 : ℝ) < 8 * gammaEffectiveDim Ginf γ).trans_le (by rw [le_div_iff₀ hδ_pos]; nlinarith)
  have hlp : 0 < log (8 * gammaEffectiveDim Ginf γ / δ) := log_pos (by linarith)
  have hl_m : log (8 * gammaEffectiveDim Ginf γ / δ) ≤ log (8 * C₁ * sqN / δ) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ_pos.le)
  have hsamp : 40 * gammaRidgeCoherence Ginf γ Ω_dom dGradU * gammaEffectiveDim Ginf γ *
      log (8 * gammaEffectiveDim Ginf γ / δ) ≤ (nres : ℝ) :=
    ((mul_le_mul (mul_le_mul_of_nonneg_left hdeff_le
      (by positivity : 0 ≤ 40 * gammaRidgeCoherence Ginf γ Ω_dom dGradU)) hl_m hlp.le
      (by positivity)).trans (by linarith)).trans <|
      (mul_le_mul_of_nonneg_right hnres_ge (sqrt_nonneg _)).trans_eq (mul_self_sqrt hn_pos.le)
  have h4d : 4 * gammaEffectiveDim Ginf γ ≤ (nres : ℝ) := by
    have he34 : exp (3 / 4 : ℝ) ≤ 4 := by
      have h1 : (1 / 4 : ℝ) ≤ (exp (3 / 4 : ℝ))⁻¹ := by
        rw [← exp_neg]; linarith [Real.add_one_le_exp (-(3 / 4 : ℝ))]
      rw [le_inv_comm₀ (by norm_num) (exp_pos _)] at h1; norm_num at h1; exact h1
    have hlg : (3 / 4 : ℝ) ≤ log (8 * C₁ * sqN / δ) := (log_exp (3 / 4 : ℝ)).symm.trans_le
      (log_le_log (exp_pos _) <| he34.trans
        (h8gt.le.trans (div_le_div_of_nonneg_right (by linarith) hδ_pos.le)))
    have h30 : 30 * C₁ ≤ sqN := (show (30 : ℝ) * C₁ = 40 * C₁ * 1 * (3 / 4 : ℝ) by ring).trans_le
      ((mul_le_mul (mul_le_mul_of_nonneg_left hcoh (by positivity)) hlg (by norm_num)
        (by positivity)).trans hnres_ge)
    exact (by linarith : 4 * gammaEffectiveDim Ginf γ ≤ (4 * C₁) * sqN).trans <|
      (mul_le_mul_of_nonneg_right (by linarith : 4 * C₁ ≤ sqN) (sqrt_nonneg _)).trans_eq
        (mul_self_sqrt hn_pos.le)
  have hlam_r := eigenvalues₀_le_div_three_of_four_mul_effectiveDim hG hγ_pos hnres hnres_le_p h4d
  refine (finite_sample_gn_concentration hp hnres hsupp hmeas hbdd hγ_pos hγ_lt hδ_pos hδ_le
    hxr_ind hxr_meas hxr_law hsamp).trans (measureReal_mono fun ω hω ↦ ⟨hω.1, ?_⟩)
  let idx : Fin (Fintype.card (Fin p)) := ⟨nres - 1, by simp; omega⟩
  have hah : ((3 / 2 : ℝ) • Ginf + (γ / 2) • (1 : SqMat p)).IsHermitian :=
    (hG.smul (by norm_num)).isHermitian.add
      (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])
  have hev := (eigenvalues₀_mono (empiricalResGN_isHermitian _) hah
    ((by simp only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_add]; module :
      (1 / 2 : ℝ) • (3 • Ginf + γ • 1) = (3 / 2 : ℝ) • Ginf + (γ / 2) • (1 : SqMat p)) ▸ hω.2)
    idx).trans_eq (eigenvalues₀_affine hG.isHermitian (by norm_num) (γ / 2) hah idx)
  linarith
/-- Fast empirical Gauss-Newton eigenvalue decay under polynomial decay of
$\mathcal{A}\circ\mathcal{K}_\infty(w)$. -/
theorem emp_gn_spectrum_decay {p nres : ℕ} (hnres : 1 ≤ nres) (hnres_le_p : nres ≤ p)
    {Ω_prob : Type*} [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P]
    {D : Type*} [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν]
    {Ω_dom : Set D} (hsupp : ν Ω_domᶜ = 0)
    {D_op : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {φ : Fin p → Lp ℝ 2 ν} (hA : IsUnit (featureGramMatrix φ))
    {dGradU : D → Fin p → ℝ} (hmeas : Measurable dGradU)
    (hbdd : ∃ M_u : ℝ, ∀ x ∈ Ω_dom, ‖WithLp.toLp 2 (dGradU x)‖ ≤ M_u)
    (hd_ae : ∀ k : Fin p, ∀ᵐ x ∂ν, (D_op (φ k) : D → ℝ) x = dGradU x k)
    {C α : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hdecay : ∀ j : Fin (Fintype.card (Fin p)),
      finiteRankTopEigenvalues p (hermitianSquareOp D_op ∘L kernelIntegralOp φ) j ≤
        C * ((j.val + 1 : ℝ) ^ (-2 * α)))
    (hγ_lt : (nres : ℝ) ^ (-α) <
      (populationResGN_isHermitian ν dGradU).eigenvalues₀ ⟨0, by simp; omega⟩)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {xr : Fin nres → Ω_prob → D} (hxr_ind : iIndepFun xr P)
    (hxr_meas : ∀ i, AEMeasurable (xr i) P) (hxr_law : ∀ i, Measure.map (xr i) P = ν)
    (hnres_ge :
      let Ginf := populationResGN ν dGradU
      40 * polyDecayConst C α * gammaRidgeCoherence Ginf ((nres : ℝ) ^ (-α)) Ω_dom dGradU *
          Real.log (8 * polyDecayConst C α * Real.sqrt (nres : ℝ) / δ) ≤ Real.sqrt (nres : ℝ)) :
    1 - δ ≤ P.real {ω |
      (empiricalResGN_isHermitian (fun i ↦ dGradU (xr i ω))).eigenvalues₀
        ⟨nres - 1, by simp; omega⟩ ≤ (nres : ℝ) ^ (-α)} :=
  (emp_gn_event hnres hnres_le_p hsupp hA hmeas hbdd hd_ae hα hC hdecay hγ_lt hδ_pos hδ_le
    hxr_ind hxr_meas hxr_law hnres_ge).trans (measureReal_mono fun _ hω ↦ hω.2)
/-- Counterexample showing unlogged sample condition `40 C₁ χ^γ log(1/δ) ≤ √nres` fails. -/
theorem exists_counterexample_emp_gn_spectrum_unlogged :
    let ν : Measure Unit := Measure.dirac ()
    let P : Measure Unit := Measure.dirac ()
    let D_op : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := (10 : ℝ) • ContinuousLinearMap.id ℝ (Lp ℝ 2 ν)
    let φ : Fin 1 → Lp ℝ 2 ν := fun _ ↦ (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    let dGradU : Unit → Fin 1 → ℝ := fun _ _ ↦ 10
    let xr : Fin 1 → Unit → Unit := fun _ _ ↦ ()
    let Ginf := populationResGN ν dGradU
    IsUnit (featureGramMatrix φ) ∧ (∀ i : Fin 1, ∀ᵐ x ∂ν, (D_op (φ i) : Unit → ℝ) x = dGradU x i) ∧
      (∀ j : Fin (Fintype.card (Fin 1)),
        finiteRankTopEigenvalues 1 (hermitianSquareOp D_op ∘L kernelIntegralOp φ) j ≤
          (1000 : ℝ) * ((j.val + 1 : ℝ) ^ (-2 * (1 : ℝ)))) ∧
      (1 : ℝ) ^ (-(1 : ℝ)) < (populationResGN_isHermitian ν dGradU).eigenvalues₀ ⟨0, by simp⟩ ∧
      iIndepFun xr P ∧ (∀ i, Measure.map (xr i) P = ν) ∧
      ∀ C₁ : ℝ, 0 < C₁ → ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
        40 * C₁ * gammaRidgeCoherence Ginf 1 Set.univ dGradU * Real.log (1 / δ) ≤
          Real.sqrt (1 : ℝ) ∧
        P.real {ω | (empiricalResGN_isHermitian (fun i ↦ dGradU (xr i ω))).eigenvalues₀
          ⟨0, by simp⟩ ≤ (1 : ℝ) ^ (-(1 : ℝ))} = 0 ∧
        P.real {ω | (empiricalResGN_isHermitian (fun i ↦ dGradU (xr i ω))).eigenvalues₀
          ⟨0, by simp⟩ ≤ (1 : ℝ) ^ (-(1 : ℝ))} < 1 - δ := by
  dsimp only
  let ν : Measure Unit := Measure.dirac (); let P : Measure Unit := Measure.dirac ()
  let D_op : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := (10 : ℝ) • ContinuousLinearMap.id ℝ (Lp ℝ 2 ν)
  let φ : Fin 1 → Lp ℝ 2 ν := fun _ ↦ (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  let dGradU : Unit → Fin 1 → ℝ := fun _ _ ↦ 10; let xr : Fin 1 → Unit → Unit := fun _ _ ↦ ()
  let Ginf := populationResGN ν dGradU
  have hφ_ae : ∀ᵐ x ∂ν, (φ 0 : Unit → ℝ) x = 1 := (memLp_const (1 : ℝ)).coeFn_toLp
  have hd_ae : ∀ i : Fin 1, ∀ᵐ x ∂ν, (D_op (φ i) : Unit → ℝ) x = dGradU x i := fun i ↦ by
    rw [Subsingleton.elim i 0]; filter_upwards [Lp.coeFn_smul (10 : ℝ) (φ 0), hφ_ae] with x h1 h2
    simp [D_op, dGradU, h1, h2]
  have hgram : featureGramMatrix φ = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, featureGramMatrix_apply,
      L2.inner_def, integral_dirac, show (φ 0 : Unit → ℝ) () = 1 by simpa [ν] using hφ_ae]; simp
  have hGinf_eq : Ginf = (100 : ℝ) • (1 : SqMat 1) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Ginf, populationResGN_apply, ν, dGradU]; norm_num
  have hGinf_ev (j : Fin (Fintype.card (Fin 1))) :
      (populationResGN_isHermitian ν dGradU).eigenvalues₀ j = 100 := by
    rw [congrFun (eigenvalues₀_congr hGinf_eq (populationResGN_isHermitian ν dGradU)
      (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])) j,
      eigenvalues₀_smul_one]
  have hdecay : ∀ j : Fin (Fintype.card (Fin 1)),
      finiteRankTopEigenvalues 1 (hermitianSquareOp D_op ∘L kernelIntegralOp φ) j ≤
        (1000 : ℝ) * ((j.val + 1 : ℝ) ^ (-2 * (1 : ℝ))) := fun j ↦ by
    rw [← populationResGN_eigenvalues₀_eq_of_ae_eq ν D_op φ dGradU hd_ae
      (populationResGN_isHermitian ν dGradU) j, hGinf_ev j,
      show j.val = 0 from Nat.lt_one_iff.mp (by simpa using j.isLt)]; norm_num
  have hindep : iIndepFun xr P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S _ _
    rcases eq_empty_or_nonempty S with rfl | ⟨i₀, hi₀⟩
    · simp [P]
    · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun j _ ↦ Subsingleton.elim j i₀⟩]; simp
  have hbdd_d : ∃ M_u : ℝ, ∀ x ∈ (univ : Set Unit), ‖WithLp.toLp 2 (dGradU x)‖ ≤ M_u :=
    ⟨‖WithLp.toLp 2 (dGradU ())‖, fun _ _ ↦ le_rfl⟩
  have hcoh1 : gammaRidgeCoherence Ginf 1 univ dGradU = 1 := by
    have hG := populationResGN_posSemidef_of_bdd (by simp : ν (univ : Set Unit)ᶜ = 0)
      measurable_const hbdd_d
    obtain ⟨hdeff_gt, _, _⟩ := half_lt_gammaEffectiveDim_and_norm (by decide) hG zero_lt_one
      (by rw [hGinf_ev ⟨0, by simp⟩]; norm_num)
    have hint := integral_norm_ridgeLeverageVec_sq (by simp : ν (univ : Set Unit)ᶜ = 0)
      measurable_const hbdd_d zero_lt_one
    dsimp only at hint; rw [integral_dirac] at hint
    have himg : ((fun x : Unit ↦ ‖ridgeLeverageVec Ginf 1 (dGradU x)‖ ^ 2) '' univ) =
        {‖ridgeLeverageVec Ginf 1 (dGradU ())‖ ^ 2} := by
      ext y; simp only [Set.mem_image, Set.mem_univ, true_and, mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨(), h.symm⟩⟩
    rw [gammaRidgeCoherence_def, himg, csSup_singleton, ← hint, div_self (by linarith)]
  refine ⟨hgram ▸ isUnit_one, hd_ae, hdecay, by rw [hGinf_ev]; norm_num, hindep, fun _ ↦ by simp,
    fun C₁ hC₁ ↦ ?_⟩
  let δ := exp (-min (1 / 2 : ℝ) (1 / (40 * C₁)))
  have hδm : δ ∈ Ioo (0 : ℝ) 1 := ⟨exp_pos _, exp_lt_one_iff.mpr <|
    neg_lt_zero.mpr (lt_min (by norm_num) (by positivity))⟩
  have hemp0 : {ω : Unit | (empiricalResGN_isHermitian (fun i ↦ dGradU (xr i ω))).eigenvalues₀
      ⟨0, by simp⟩ ≤ (1 : ℝ) ^ (-(1 : ℝ))} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    have hemp : empiricalResGN (fun i ↦ dGradU (xr i ω)) = (100 : ℝ) • (1 : SqMat 1) := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [empiricalResGN_def, vecMulVec_apply, dGradU]; norm_num
    rw [congrFun (eigenvalues₀_congr hemp (empiricalResGN_isHermitian _)
      (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])) ⟨0, by simp⟩,
      eigenvalues₀_smul_one]; norm_num
  refine ⟨δ, hδm, ?_, by rw [hemp0, measureReal_empty],
    by rw [hemp0, measureReal_empty]; linarith [hδm.2]⟩
  rw [hcoh1, mul_one, show log (1 / δ) = min (1 / 2 : ℝ) (1 / (40 * C₁)) by
    rw [one_div, ← exp_neg, neg_neg, log_exp], sqrt_one]
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
    (mul_one_div_cancel (by positivity))

/-! ### 5. Ill-Conditioned Differential Operators Induce Hard PINN Optimization -/
private lemma diff_toLp_const_mul_sub {p m : ℕ} (c : ℝ) {r : Fin m → Euc p → ℝ}
    (y : Fin m → ℝ) {w : Euc p} (hr : ∀ i, DifferentiableAt ℝ (r i) w) :
    DifferentiableAt ℝ (fun z ↦ WithLp.toLp 2 fun i ↦ c * (r i z - y i)) w := by
  have hsum : (fun z ↦ WithLp.toLp 2 fun i ↦ c * (r i z - y i)) =
      fun z ↦ ∑ i : Fin m, (c * (r i z - y i)) • EuclideanSpace.single i (1 : ℝ) := by
    ext z i; change c * (r i z - y i) =
      (∑ j : Fin m, (c * (r j z - y j)) • EuclideanSpace.single j (1 : ℝ)).ofLp i
    simp [Pi.single_apply]
  rw [hsum]; exact DifferentiableAt.fun_sum fun i _ ↦
    (((hr i).sub_const (y i)).const_mul c).smul_const (EuclideanSpace.single i (1 : ℝ))
/-- Ill-conditioned linear PDE operator forces
$\kappa_L(\mathcal{S}) \ge \frac{1}{4}\lambda_1(G_\infty)n_{\mathrm{res}}^\alpha$ w.h.p. -/
theorem ill_conditioned_operator_hard_optimization {p nres nbc : ℕ} (hnres : 1 ≤ nres)
    (hnres_le_p : nres ≤ p) (hnbc : 0 < nbc) {lam : ℝ} (hlam : 0 < lam) {Ω_prob : Type*}
    [MeasurableSpace Ω_prob] {P : Measure Ω_prob} [IsProbabilityMeasure P] {D : Type*}
    [MeasurableSpace D] {ν : Measure D} [IsProbabilityMeasure ν] {Ω_dom : Set D}
    (hsupp : ν Ω_domᶜ = 0) {D_op : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν} {φ : Fin p → Lp ℝ 2 ν}
    (hA : IsUnit (featureGramMatrix φ)) {du : D → EuclideanSpace ℝ (Fin p) → ℝ} (f : D → ℝ)
    {uBcVal : Fin nbc → EuclideanSpace ℝ (Fin p) → ℝ} (gVal : Fin nbc → ℝ)
    {w_star : EuclideanSpace ℝ (Fin p)} (hdu_cd : ∀ x, ContDiffAt ℝ 2 (du x) w_star)
    (hubc_cd : ∀ j, ContDiffAt ℝ 2 (uBcVal j) w_star)
    (hd_meas : Measurable (fun x k ↦ (∇ (du x) w_star).ofLp k))
    (hd_bdd : ∃ M_u : ℝ, ∀ x ∈ Ω_dom, ‖∇ (du x) w_star‖ ≤ M_u)
    (hd_ae : ∀ k : Fin p, ∀ᵐ x ∂ν, (D_op (φ k) : D → ℝ) x = (∇ (du x) w_star).ofLp k)
    {C α : ℝ} (hα : 1 / 2 < α) (hC : 0 < C)
    (hdecay : ∀ j : Fin (Fintype.card (Fin p)),
      finiteRankTopEigenvalues p (hermitianSquareOp D_op ∘L kernelIntegralOp φ) j ≤
        C * ((j.val + 1 : ℝ) ^ (-2 * α)))
    (hγ_le : (nres : ℝ) ^ (-α) ≤ (1 / 2 : ℝ) * (populationResGN_isHermitian ν
      (fun x k ↦ (∇ (du x) w_star).ofLp k)).eigenvalues₀ ⟨0, by simp; omega⟩)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) {xr : Fin nres → Ω_prob → D} (hxr_ind : iIndepFun xr P)
    (hxr_meas : ∀ i, AEMeasurable (xr i) P) (hxr_law : ∀ i, Measure.map (xr i) P = ν)
    (hnres_ge : let Ginf := populationResGN ν (fun x k ↦ (∇ (du x) w_star).ofLp k)
      40 * polyDecayConst C α * gammaRidgeCoherence Ginf ((nres : ℝ) ^ (-α)) Ω_dom
          (fun x k ↦ (∇ (du x) w_star).ofLp k) *
        Real.log (8 * polyDecayConst C α * Real.sqrt (nres : ℝ) / δ) ≤ Real.sqrt (nres : ℝ))
    {μ : Ω_prob → ℝ} {S : Ω_prob → Set (EuclideanSpace ℝ (Fin p))}
    (hw_min : ∀ᵐ ω ∂P, w_star ∈ minimizerSet
      (pinnWeightedEmpiricalLoss lam (fun i w ↦ du (xr i ω) w) (fun i ↦ f (xr i ω)) uBcVal gVal))
    (hinterp : ∀ᵐ ω ∂P, SatisfiesInterpolation
      (pinnWeightedEmpiricalLoss lam (fun i w ↦ du (xr i ω) w) (fun i ↦ f (xr i ω)) uBcVal gVal))
    (hw_S : ∀ᵐ ω ∂P, w_star ∈ S ω)
    (hNTK : ∀ᵐ ω ∂P, IsNTKPLStarOn (stackResidualBc
      (scaledEmpiricalResMap (fun i w ↦ du (xr i ω) w) (fun i ↦ f (xr i ω)))
      (scaledEmpiricalBcMap lam uBcVal gVal)) (μ ω) (S ω))
    (hHess_bdd : ∀ᵐ ω ∂P, BddAbove ((fun w ↦ ‖hessianMatrix
      (pinnWeightedEmpiricalLoss lam (fun i w ↦ du (xr i ω) w) (fun i ↦ f (xr i ω)) uBcVal gVal)
        w‖) '' S ω)) :
    1 - δ ≤ P.real {ω | ((1 / 4 : ℝ) * (populationResGN_isHermitian ν
          (fun x k ↦ (∇ (du x) w_star).ofLp k)).eigenvalues₀ ⟨0, by simp; omega⟩) * (nres : ℝ) ^ α ≤
      plConditionNumber (pinnWeightedEmpiricalLoss lam (fun i w ↦ du (xr i ω) w)
        (fun i ↦ f (xr i ω)) uBcVal gVal) (μ ω) (S ω)} := by
  have hp : 0 < p := by omega
  have hn_pos : (0 : ℝ) < (nres : ℝ) := Nat.cast_pos.mpr hnres
  let dGradU : D → Fin p → ℝ := fun x k ↦ (∇ (du x) w_star).ofLp k
  set Ginf := populationResGN ν dGradU; set γ := (nres : ℝ) ^ (-α)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos hn_pos _
  let idx0 : Fin (Fintype.card (Fin p)) := ⟨0, by simp; omega⟩
  let lam1 := (populationResGN_isHermitian ν dGradU).eigenvalues₀ idx0
  have hev_prob := emp_gn_event hnres hnres_le_p hsupp hA hd_meas hd_bdd hd_ae hα hC
    hdecay (by linarith : γ < lam1) hδ_pos hδ_le hxr_ind hxr_meas hxr_law hnres_ge
  let loss (ω : Ω_prob) :=
    pinnWeightedEmpiricalLoss lam (fun i w ↦ du (xr i ω) w) (fun i ↦ f (xr i ω)) uBcVal gVal
  let good (ω : Ω_prob) : Prop :=
    w_star ∈ minimizerSet (loss ω) ∧ SatisfiesInterpolation (loss ω) ∧ w_star ∈ S ω ∧
      IsNTKPLStarOn (stackResidualBc (scaledEmpiricalResMap (fun i w ↦ du (xr i ω) w)
        (fun i ↦ f (xr i ω))) (scaledEmpiricalBcMap lam uBcVal gVal)) (μ ω) (S ω) ∧
      BddAbove ((fun w ↦ ‖hessianMatrix (loss ω) w‖) '' S ω)
  have hAc : P.real {ω | good ω}ᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top P _)).mpr
    (ae_iff.mp (hw_min.and (hinterp.and (hw_S.and (hNTK.and hHess_bdd)))))
  have hsub : {ω | (1 / 2 : ℝ) • (Ginf - γ • 1) ≤ empiricalResGN (fun i ↦ dGradU (xr i ω)) ∧
      (empiricalResGN_isHermitian (fun i ↦ dGradU (xr i ω))).eigenvalues₀
        ⟨nres - 1, by simp; omega⟩ ≤ γ} ⊆
      {ω | ((1 / 4 : ℝ) * lam1) * (nres : ℝ) ^ α ≤ plConditionNumber (loss ω) (μ ω) (S ω)} ∪
      {ω | good ω}ᶜ := by
    intro ω hωE; by_cases hωA : good ω
    · refine Or.inl ?_; rcases hωA with ⟨hmin, hint, hwS, hntk, hbddS⟩
      let Fres := scaledEmpiricalResMap (fun i w ↦ du (xr i ω) w) (fun i ↦ f (xr i ω))
      let Fbc := scaledEmpiricalBcMap lam uBcVal gVal
      have hdud (i : Fin nres) : DifferentiableAt ℝ (fun w ↦ du (xr i ω) w) w_star :=
        (hdu_cd (xr i ω)).differentiableAt (by simp)
      have hFrd : DifferentiableAt ℝ Fres w_star := (funext (scaledEmpiricalResMap_def _ _) :
        Fres = _) ▸ diff_toLp_const_mul_sub _ _ hdud
      have hFbd : DifferentiableAt ℝ Fbc w_star := (funext (scaledEmpiricalBcMap_def _ _ _) :
        Fbc = _) ▸ diff_toLp_const_mul_sub _ _ fun j ↦ (hubc_cd j).differentiableAt (by simp)
      obtain ⟨hμ_pos, hntk_psd⟩ := isNTKPLStarOn_iff.mp hntk
      let idxRes : Fin (Fintype.card (Fin nres)) := ⟨Fintype.card (Fin nres) - 1, by simp; omega⟩
      have hμ_le : μ ω ≤ γ := by
        have h1 := eigenvalues₀_mono (by ext i j; simp [Matrix.one_apply, eq_comm])
          (ntkMatrix_isHermitian _ w_star) (Matrix.le_iff.mpr (hntk_psd w_star hwS))
          ⟨Fintype.card (Fin nres ⊕ Fin nbc) - 1, by simp; omega⟩
        rw [eigenvalues₀_smul_one] at h1
        have hidx_eq : (⟨idxRes.val, by have hk := idxRes.isLt; simp at hk ⊢; omega⟩ :
            Fin (Fintype.card (Fin p))) = ⟨nres - 1, by simp; omega⟩ := by ext; simp [idxRes]
        have h4 : (gaussNewtonMatrix_isHermitian Fres w_star).eigenvalues₀
              ⟨idxRes.val, by have hk := idxRes.isLt; simp at hk ⊢; omega⟩ =
            (empiricalResGN_isHermitian (fun i ↦ dGradU (xr i ω))).eigenvalues₀
              ⟨nres - 1, by simp; omega⟩ := hidx_eq ▸ congrFun (eigenvalues₀_congr
          (gaussNewtonMatrix_scaledEmpiricalResMap (fun i ↦ f (xr i ω)) hnres hdud)
          (gaussNewtonMatrix_isHermitian Fres w_star) (empiricalResGN_isHermitian _)) _
        exact h1.trans ((ntkMatrix_stackResidualBc_min_eigenvalue_le hFrd hFbd hnres).trans
          (((ntkMatrix_eigenvalues₀_eq_gaussNewtonMatrix Fres w_star hnres_le_p idxRes).trans
            h4).trans_le hωE.2))
      have hG := populationResGN_posSemidef_of_bdd hsupp hd_meas hd_bdd
      have hlo : (1 / 2 : ℝ) • (Ginf - γ • 1) =
          (1 / 2 : ℝ) • Ginf + (-(γ / 2)) • (1 : SqMat p) := by
        simp only [sub_eq_add_neg, smul_add, smul_neg]; module
      have hloh : ((1 / 2 : ℝ) • Ginf + (-(γ / 2)) • (1 : SqMat p)).IsHermitian :=
        (hG.smul (by norm_num)).isHermitian.add
          (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])
      have hlam1 : (1 / 4 : ℝ) * lam1 ≤
          (empiricalResGN_isHermitian (fun i ↦ dGradU (xr i ω))).eigenvalues₀ idx0 := by
        have hm := eigenvalues₀_mono hloh (empiricalResGN_isHermitian _) (hlo ▸ hωE.1) idx0
        rw [eigenvalues₀_affine hG.isHermitian (by norm_num) (-(γ / 2)) hloh idx0] at hm
        have hl : hG.isHermitian.eigenvalues₀ idx0 = lam1 := congrFun
          (eigenvalues₀_congr rfl hG.isHermitian (populationResGN_isHermitian ν dGradU)) idx0
        linarith
      let G_r := empiricalResGN (fun i ↦ dGradU (xr i ω))
      let G_b := empiricalBcGN lam (fun j k ↦ (∇ (uBcVal j) w_star).ofLp k)
      have hGb : (G_r + G_b).PosSemidef :=
        (empiricalResGN_posSemidef _).add (empiricalBcGN_posSemidef hlam.le _)
      have hGr : G_r ≤ G_r + G_b := by
        rw [Matrix.le_iff, add_sub_cancel_left]; exact empiricalBcGN_posSemidef hlam.le _
      have hng : (1 / 4 : ℝ) * lam1 ≤ ‖hessianMatrix (loss ω) w_star‖ := by
        have _ : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp hp
        refine hlam1.trans ((eigenvalues₀_mono (empiricalResGN_isHermitian _)
          hGb.isHermitian hGr idx0).trans_eq ?_)
        rw [hessianMatrix_pinnWeightedEmpiricalLoss_of_mem_minimizerSet hlam hnres hnbc
          (fun i ↦ hdu_cd (xr i ω)) hubc_cd hmin hint]
        exact (hGb.l2_opNorm_eq_eigenvalues₀_zero).symm
      change ((1 / 4 : ℝ) * lam1) * (nres : ℝ) ^ α ≤ plConditionNumber (loss ω) (μ ω) (S ω)
      rw [plConditionNumber_def, show (nres : ℝ) ^ α = 1 / γ by
        rw [one_div, ← Real.rpow_neg hn_pos.le, neg_neg], mul_one_div]
      exact (div_le_div_of_nonneg_left (by linarith) hμ_pos hμ_le).trans
        (div_le_div_of_nonneg_right (hng.trans (le_csSup hbddS (mem_image_of_mem _ hwS))) hμ_pos.le)
    · exact Or.inr hωA
  exact hev_prob.trans (by
    linarith [measureReal_mono hsub (measure_ne_top P _),
      @measureReal_union_le _ _ P {ω | ((1 / 4 : ℝ) * lam1) * (nres : ℝ) ^ α ≤
        plConditionNumber (loss ω) (μ ω) (S ω)} {ω | good ω}ᶜ, hAc])
/-- Counterexample showing fixed-target `IsPLStarOn` invalidates any `plConditionNumber` bound. -/
theorem exists_counterexample_ill_cond_pointwise_plStar :
    ∀ c : ℝ, 0 < c →
      let duVal : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ w ↦ c * w.ofLp 0
      let uBcVal : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
      let L := pinnWeightedEmpiricalLoss 1 duVal 0 uBcVal 0
      let F := stackResidualBc (scaledEmpiricalResMap duVal 0) (scaledEmpiricalBcMap 1 uBcVal 0)
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ minimizerSet L ∧ SatisfiesInterpolation L ∧
        (∀ μ : ℝ, ¬ IsNTKPLStarOn F μ {0}) ∧ (∀ μ : ℝ, ¬ IsNTKPLStarOn F μ Set.univ) ∧
        (∀ B : ℝ, 0 < B → ∃ μ : ℝ, IsPLStarOn L μ {0} ∧
          BddAbove ((fun w ↦ ‖hessianMatrix L w‖) '' {0}) ∧ plConditionNumber L μ {0} < B) ∧
        (IsPLStarOn L (c ^ 2) Set.univ ∧ BddAbove ((fun w ↦ ‖hessianMatrix L w‖) '' Set.univ) ∧
          plConditionNumber L (c ^ 2) Set.univ = 1) := by
  intro c hc; dsimp only
  let duVal : Fin 1 → Euc 2 → ℝ := fun _ w ↦ c * w.ofLp 0
  let uBcVal : Fin 1 → Euc 2 → ℝ := fun _ _ ↦ 0
  let L := pinnWeightedEmpiricalLoss 1 duVal 0 uBcVal 0
  let Fres := scaledEmpiricalResMap duVal 0; let Fbc := scaledEmpiricalBcMap 1 uBcVal 0
  have hLeq (w : Euc 2) : L w = (c ^ 2 / 2) * (w.ofLp 0) ^ 2 := by
    simp only [L, pinnWeightedEmpiricalLoss_def, duVal, uBcVal, Pi.zero_apply, sub_zero,
      Fin.sum_univ_one]; ring
  have hL0 : L 0 = 0 := by simp [hLeq]
  let e0 : Euc 2 := EuclideanSpace.single 0 1; let proj0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let T : Euc 2 →L[ℝ] Euc 2 := (c ^ 2) • proj0.smulRight e0
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hgr : ∇ L = T := funext fun w ↦ HasGradientAt.gradient <| by
    rw [hasGradientAt_iff_hasFDerivAt,
      show L = fun z ↦ (c ^ 2 / 2) * (proj0 z) ^ 2 from funext hLeq]
    convert ((proj0.hasFDerivAt (x := w)).pow 2).const_mul (c ^ 2 / 2) using 1
    ext v; simp [T, e0, proj0, EuclideanSpace.inner_single_left]; ring
  have hHn (w : Euc 2) : ‖hessianMatrix L w‖ = c ^ 2 := by
    rw [norm_hessianMatrix_eq, ← TauCeti.fderiv_gradient, hgr, T.fderiv]
    refine le_antisymm (T.opNorm_le_bound (by positivity) fun v ↦ ?_) ?_
    · rw [show T v = (c ^ 2 * v.ofLp 0) • e0 by ext k; simp [T, e0, proj0, smul_smul], norm_smul,
        he0, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hc)]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v 0) (by positivity)
    · have h1 := T.le_opNorm e0
      rwa [show T e0 = (c ^ 2) • e0 by ext k; simp [T, e0, proj0], norm_smul, he0, mul_one, mul_one,
        Real.norm_of_nonneg (by positivity)] at h1
  have hno {S : Set (Euc 2)} (h0S : (0 : Euc 2) ∈ S) (μ : ℝ) :
      ¬ IsNTKPLStarOn (stackResidualBc Fres Fbc) μ S := by
    intro hNTK; obtain ⟨_, hpsd⟩ := isNTKPLStarOn_iff.mp hNTK
    have hFr : DifferentiableAt ℝ Fres 0 := (funext (scaledEmpiricalResMap_def duVal 0) :
      Fres = _) ▸ diff_toLp_const_mul_sub _ _ fun _ ↦ proj0.differentiableAt.const_mul c
    have hFb : DifferentiableAt ℝ Fbc 0 := (funext (scaledEmpiricalBcMap_def 1 uBcVal 0) :
      Fbc = _) ▸ diff_toLp_const_mul_sub _ _ fun _ ↦ differentiableAt_const 0
    have hJ : jacobianMatrix Fbc 0 = 0 := by
      ext j k; rw [jacobianMatrix_apply_eq_gradient hFb j k,
        show (fun z ↦ (Fbc z).ofLp j) = fun _ ↦ 0 by ext z; simp [Fbc, uBcVal]]; simp
    let v : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim 0 (fun _ ↦ 1)
    have hnn := (hpsd 0 h0S).dotProduct_mulVec_nonneg v
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ntkMatrix_stackResidualBc hFr hFb, hJ,
      show ntkMatrix Fbc 0 = 0 by rw [ntkMatrix_def, hJ]; simp] at hnn
    have hv0 : v ⬝ᵥ (fromBlocks (ntkMatrix Fres 0) (jacobianMatrix Fres 0 * (0 : Matrix _ _ ℝ)ᵀ)
        ((0 : Matrix _ _ ℝ) * (jacobianMatrix Fres 0)ᵀ) 0 *ᵥ v) = 0 := by
      simp [v, fromBlocks_mulVec, dotProduct]
    rw [hv0, show v ⬝ᵥ v = 1 by simp [v, dotProduct, Fintype.sum_sum_type]] at hnn; linarith
  have hi0 : ((fun w ↦ ‖hessianMatrix L w‖) '' {(0 : Euc 2)}) = {c ^ 2} := by simp [hHn]
  have hiU : ((fun w ↦ ‖hessianMatrix L w‖) '' (univ : Set (Euc 2))) = {c ^ 2} := by
    ext y; simp [hHn]
  have h0m : (0 : Euc 2) ∈ minimizerSet L :=
    mem_minimizerSet_iff.mpr fun w ↦ by change L 0 ≤ L w; rw [hL0, hLeq]; positivity
  refine ⟨h0m, satisfiesInterpolation_iff.mpr fun w hw ↦ le_antisymm
      (by have h := mem_minimizerSet_iff.mp hw 0; change L w ≤ L 0 at h; rw [hL0] at h; exact h)
      (by change 0 ≤ L w; rw [hLeq]; positivity),
    hno (mem_singleton 0), hno (mem_univ 0), fun B hB ↦ ?_, ?_⟩
  · refine ⟨2 * c ^ 2 / B, isPLStarOn_iff.mpr ⟨by positivity, fun w hw ↦ ?_⟩,
      hi0 ▸ bddAbove_singleton, ?_⟩
    · change L w ≤ ‖∇ L w‖ ^ 2 / (2 * (2 * c ^ 2 / B))
      rw [mem_singleton_iff.mp hw, hL0]; positivity
    · rw [plConditionNumber_def, hi0, csSup_singleton]
      linarith [show c ^ 2 / (2 * c ^ 2 / B) = B / 2 by field_simp [hc.ne', hB.ne']]
  · refine ⟨isPLStarOn_iff.mpr ⟨by positivity, fun w _ ↦ ?_⟩, hiU ▸ bddAbove_singleton, ?_⟩
    · have hTw : T w = (c ^ 2 * w.ofLp 0) • e0 := by ext k; simp [T, e0, proj0, smul_smul]
      have hgn : ‖∇ L w‖ ^ 2 = 2 * c ^ 2 * L w := by
        rw [hgr, hLeq, hTw, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he0]; ring
      rw [hgn, mul_div_cancel_left₀ _ (by positivity)]
    · rw [plConditionNumber_def, hiU, csSup_singleton, div_self (by positivity)]
end Papers.arxiv_2402_01868
