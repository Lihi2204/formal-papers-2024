module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Zhong, Per Johansson, Junni L. Zhang,
   "A Two-stage Inference Procedure for Sample Local Average Treatment Effects in Randomized
   Experiments", arXiv:2409.13300 (v1), https://arxiv.org/abs/2409.13300. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13300.Defs
public import PaperLib.Probability.Distributions.TruncatedGaussianMixture
public import PaperLib.Probability.Distributions.TruncatedGaussianQuantiles

import Papers.arxiv_2409_13300.FiellerEfficiency
import Papers.arxiv_2409_13300.Lemmas
import PaperLib.Probability.CentralLimitTheorem.FinitePopulationCLT
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Sample LATE Inference under Mahalanobis Rerandomization without Regression Adjustment

Formalizes Section 5 of Zhong, Johansson, and Zhang (`arXiv:2409.13300v1`) under standard Lean
axioms:
* Finite-population projection identities, limiting parameters, spectral whitening, and the joint
  conditional multivariate CLT for `(τ̂_A / √𝕍_A, M √(n₁ n₀ / n) τ̂_x)`.
* Asymptotic distribution and consistency of `tauHatWald`.
* Variance/`R²` consistencies and conservative Wald interval.
* ReM FAR confidence sets and two-stage procedure.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Finite-Population Projection Identity and Limiting Parameters -/

section ProjectionIdentitiesAndLimits

private lemma covMatrixX_isSymm {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) : (covMatrixX x).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, covMatrixX_apply, fpCov_comm]

private lemma quadForm_symm_sub {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q.IsSymm)
    (u v : Fin K → ℝ) :
    (u - v) ⬝ᵥ (Q *ᵥ (u - v)) = u ⬝ᵥ (Q *ᵥ u) - 2 * (u ⬝ᵥ (Q *ᵥ v)) + v ⬝ᵥ (Q *ᵥ v) := by
  have hsym : v ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Q *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]; ring

private lemma quadForm_symm_smul_add {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q.IsSymm)
    (a b : ℝ) (u v : Fin K → ℝ) : (a • u + b • v) ⬝ᵥ (Q *ᵥ (a • u + b • v)) =
      a ^ 2 * (u ⬝ᵥ (Q *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (Q *ᵥ v)) + b ^ 2 * (v ⬝ᵥ (Q *ᵥ v)) := by
  have hsym : v ⬝ᵥ (Q *ᵥ u) = u ⬝ᵥ (Q *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add]; simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]; ring

private lemma fpCov_sub_left' {ι : Type*} [Fintype ι] (q₁ q₂ r : ι → ℝ) :
    fpCov (fun i ↦ q₁ i - q₂ i) r = fpCov q₁ r - fpCov q₂ r := by
  rw [fpCov_def, fpCov_def, fpCov_def, ← sub_div]; congr 1; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [fpMean_sub]; ring

private lemma fpCovQX_sub {ι : Type*} [Fintype ι] {K : ℕ} (q₁ q₀ : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) :
    fpCovQX (fun i ↦ q₁ i - q₀ i) x = fpCovQX q₁ x - fpCovQX q₀ x := by
  ext k; simp only [fpCovQX_apply, Pi.sub_apply, fpCov_sub_left']

/-- Exact finite-population quadratic-form representation of `popVarAx` via `(covMatrixX x)⁻¹`.
-/
theorem popVarAx_eq_covMatrixX_inv {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hn₀ : n₁ < Fintype.card ι) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) :
    let τ := complierLATE Y₁ Y₀ W₁ W₀; let A₁ := adjPot Y₁ W₁ τ; let A₀ := adjPot Y₀ W₀ τ
    let n := (Fintype.card ι : ℝ); let n₀ := ((Fintype.card ι - n₁ : ℕ) : ℝ)
    let b := (n₀ / n) • fpCovQX A₁ x + (n₁ / n) • fpCovQX A₀ x
    ((n₁ : ℝ) * n₀ / n) * popVarAx n₁ x Y₁ Y₀ W₁ W₀ = b ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ b) := by
  intro τ A₁ A₀ n n₀ b
  have h1_ne : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
  have h0_ne : ((Fintype.card ι - n₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadd : (Fintype.card ι : ℝ) = (n₁ : ℝ) + ((Fintype.card ι - n₁ : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hn₀.le).symm
  have hsum_ne : (n₁ : ℝ) + ((Fintype.card ι - n₁ : ℕ) : ℝ) ≠ 0 := by
    rw [← hadd]; exact Nat.cast_ne_zero.mpr (by omega)
  have hQ := (covMatrixX_isSymm x).inv
  rw [popVarAx_def, fpVarProj_def, fpVarProj_def, fpVarProj_def, fpCovQX_sub]
  dsimp only [b, n₀, n, A₁, A₀, τ]
  rw [quadForm_symm_sub hQ, quadForm_symm_smul_add hQ, hadd]; field_simp [h1_ne, h0_ne, hsum_ne]
  ring

/-- Unconditional projection-variance bound `fpVarProj q x ≤ fpVar q`. -/
theorem fpVarProj_le_fpVar {ι : Type*} [Fintype ι] {K : ℕ} (q : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin K)) : fpVarProj q x ≤ fpVar q := by
  by_cases hdet : IsUnit (covMatrixX x).det
  · let β : Fin K → ℝ := (covMatrixX x)⁻¹ *ᵥ fpCovQX q x
    let p : ι → ℝ := fun i ↦ ∑ k : Fin K, β k * x i k
    have hmean : fpMean p = ∑ k : Fin K, β k * fpMean (fun i ↦ x i k) := by
      simp only [p, fpMean_def, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
      exact Finset.sum_comm
    have hcov_qp : fpCov q p = fpVarProj q x := by
      have hsub (i : ι) : (q i - fpMean q) * (p i - fpMean p) =
          ∑ k : Fin K, β k * ((q i - fpMean q) * (x i k - fpMean (fun j ↦ x j k))) := by
        dsimp only [p]; rw [hmean, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [fpCov_def]; simp_rw [hsub]
      rw [Finset.sum_comm, Finset.sum_div, fpVarProj_def, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← Finset.mul_sum, mul_div_assoc, ← fpCov_def, ← fpCovQX_apply, mul_comm]
    have hp_var : fpVar p = fpVarProj q x := by
      rw [← dotProduct_covMatrixX_mulVec x β]; dsimp only [β]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, fpVarProj_def,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (covMatrixX_isSymm x).inv.eq,
        dotProduct_comm]
    have hexp : fpVar (fun i ↦ q i - p i) = fpVar q - 2 * fpCov q p + fpVar p := by
      simp only [fpVar_eq_sum_sq, fpCov_def, fpMean_sub]
      simp_rw [show ∀ i : ι, ((q i - p i) - (fpMean q - fpMean p)) ^ 2 = (q i - fpMean q) ^ 2 -
        2 * ((q i - fpMean q) * (p i - fpMean p)) + (p i - fpMean p) ^ 2 from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    linarith [fpVar_nonneg (fun i ↦ q i - p i)]
  · rw [fpVarProj_def, Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.zero_mulVec,
      dotProduct_zero]; exact fpVar_nonneg q

/-- `popVarA ≤ popVarAReMPlus` whenever `0 < n₁ < Fintype.card ι`. -/
theorem popVarA_le_popVarAReMPlus {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ} (_hn₁ : 0 < n₁)
    (_hn₀ : n₁ < Fintype.card ι) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) : popVarA n₁ Y₁ Y₀ W₁ W₀ ≤ popVarAReMPlus n₁ x Y₁ Y₀ W₁ W₀ := by
  rw [popVarA_def, neymanVar_def, popVarAReMPlus_def]
  have hle := fpVarProj_le_fpVar (fun i ↦ adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀) i -
    adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀) i) x
  linarith [div_le_div_of_nonneg_right hle (Nat.cast_nonneg (Fintype.card ι))]

/-- `popR2AMinus ≤ popR2A` and `popR2AMinus ∈ [0, 1]` whenever `0 < n₁ < Fintype.card ι`. -/
theorem popR2AMinus_mem_Icc {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hn₀ : n₁ < Fintype.card ι) (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ)
    (W₁ W₀ : ι → Bool) : popR2AMinus n₁ x Y₁ Y₀ W₁ W₀ ∈ Icc (0 : ℝ) 1 ∧
      popR2AMinus n₁ x Y₁ Y₀ W₁ W₀ ≤ popR2A n₁ x Y₁ Y₀ W₁ W₀ := by
  have hA0 := popVarA_nonneg hn₁ hn₀ Y₁ Y₀ W₁ W₀; have hAx0 := popVarAx_nonneg hn₁ hn₀ x Y₁ Y₀ W₁ W₀
  have hAx_le := popVarAx_le_popVarA hn₁ hn₀ x Y₁ Y₀ W₁ W₀
  have hA_le := popVarA_le_popVarAReMPlus hn₁ hn₀ x Y₁ Y₀ W₁ W₀
  have hR0 : 0 ≤ popVarAReMPlus n₁ x Y₁ Y₀ W₁ W₀ := hA0.trans hA_le
  rw [popR2AMinus_def, popR2A_def]; rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · rcases eq_or_lt_of_le hR0 with hReq | hRpos
    · simp [← hAeq, ← hReq]
    · simp [le_antisymm (hAx_le.trans hAeq.symm.le) hAx0, ← hAeq]
  · have hRpos : 0 < popVarAReMPlus n₁ x Y₁ Y₀ W₁ W₀ := hApos.trans_le hA_le
    exact ⟨⟨div_nonneg hAx0 hRpos.le, (div_le_one hRpos).mpr (hAx_le.trans hA_le)⟩,
      div_le_div_of_nonneg_left hAx0 hApos hA_le⟩

/-- Limiting scaled Neyman variance `lim_{n → ∞} n 𝕍_A = p₁⁻¹ s₁ + (1 - p₁)⁻¹ s₀ - sd`. -/
def limPopVarA (p₁ s₁ s₀ sd : ℝ) : ℝ := p₁⁻¹ * s₁ + (1 - p₁)⁻¹ * s₀ - sd
lemma limPopVarA_def (p₁ s₁ s₀ sd : ℝ) :
    limPopVarA p₁ s₁ s₀ sd = p₁⁻¹ * s₁ + (1 - p₁)⁻¹ * s₀ - sd := by rfl

/-- Limiting scaled covariate-explained variance `(p₁(1 - p₁))⁻¹ b₀ᵀ Sxx⁻¹ b₀`. -/
def limPopVarAx {K : ℕ} (p₁ : ℝ) (Sxx : Matrix (Fin K) (Fin K) ℝ) (sx₁ sx₀ : Fin K → ℝ) : ℝ :=
  let b₀ := (1 - p₁) • sx₁ + p₁ • sx₀; (p₁ * (1 - p₁))⁻¹ * (b₀ ⬝ᵥ (Sxx⁻¹ *ᵥ b₀))
lemma limPopVarAx_def {K : ℕ} (p₁ : ℝ) (Sxx : Matrix (Fin K) (Fin K) ℝ) (sx₁ sx₀ : Fin K → ℝ) :
    limPopVarAx p₁ Sxx sx₁ sx₀ = (p₁ * (1 - p₁))⁻¹ * (((1 - p₁) • sx₁ + p₁ • sx₀) ⬝ᵥ
      (Sxx⁻¹ *ᵥ ((1 - p₁) • sx₁ + p₁ • sx₀))) := by rfl

/-- Equivalent decomposition of `limPopVarAx` matching `popVarAx` when `Sxx` is positive definite.
-/
theorem limPopVarAx_eq_alt {K : ℕ} {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    {Sxx : Matrix (Fin K) (Fin K) ℝ} (hSxx : Sxx.PosDef) (sx₁ sx₀ : Fin K → ℝ) :
    limPopVarAx p₁ Sxx sx₁ sx₀ = p₁⁻¹ * (sx₁ ⬝ᵥ (Sxx⁻¹ *ᵥ sx₁)) +
      (1 - p₁)⁻¹ * (sx₀ ⬝ᵥ (Sxx⁻¹ *ᵥ sx₀)) - (sx₁ - sx₀) ⬝ᵥ (Sxx⁻¹ *ᵥ (sx₁ - sx₀)) := by
  have hQ : Sxx⁻¹.IsSymm := (Matrix.isHermitian_iff_isSymm.mp hSxx.isHermitian).inv
  rw [limPopVarAx_def, quadForm_symm_smul_add hQ, quadForm_symm_sub hQ]
  field_simp [hp₁.1.ne', (sub_pos.mpr hp₁.2).ne']; ring

/-- Limiting squared multiple correlation `lim_{n → ∞} ℝ_A^2 = limPopVarAx / limPopVarA`. -/
def limPopR2A {K : ℕ} (p₁ s₁ s₀ sd : ℝ) (Sxx : Matrix (Fin K) (Fin K) ℝ)
    (sx₁ sx₀ : Fin K → ℝ) : ℝ := limPopVarAx p₁ Sxx sx₁ sx₀ / limPopVarA p₁ s₁ s₀ sd
lemma limPopR2A_def {K : ℕ} (p₁ s₁ s₀ sd : ℝ) (Sxx : Matrix (Fin K) (Fin K) ℝ)
    (sx₁ sx₀ : Fin K → ℝ) : limPopR2A p₁ s₁ s₀ sd Sxx sx₁ sx₀ =
      limPopVarAx p₁ Sxx sx₁ sx₀ / limPopVarA p₁ s₁ s₀ sd := by rfl

/-- Limiting scaled upper-bound ReM variance `p₁⁻¹ s₁ + (1 - p₁)⁻¹ s₀ - (sx₁ - sx₀)ᵀ Sxx⁻¹ ...`.
-/
def limPopVarAReMPlus {K : ℕ} (p₁ s₁ s₀ : ℝ) (Sxx : Matrix (Fin K) (Fin K) ℝ)
    (sx₁ sx₀ : Fin K → ℝ) : ℝ :=
  p₁⁻¹ * s₁ + (1 - p₁)⁻¹ * s₀ - ((sx₁ - sx₀) ⬝ᵥ (Sxx⁻¹ *ᵥ (sx₁ - sx₀)))
lemma limPopVarAReMPlus_def {K : ℕ} (p₁ s₁ s₀ : ℝ) (Sxx : Matrix (Fin K) (Fin K) ℝ)
    (sx₁ sx₀ : Fin K → ℝ) : limPopVarAReMPlus p₁ s₁ s₀ Sxx sx₁ sx₀ =
      p₁⁻¹ * s₁ + (1 - p₁)⁻¹ * s₀ - ((sx₁ - sx₀) ⬝ᵥ (Sxx⁻¹ *ᵥ (sx₁ - sx₀))) := by rfl

/-- Limiting lower-bound squared correlation `limPopVarAx / limPopVarAReMPlus`. -/
def limPopR2AMinus {K : ℕ} (p₁ s₁ s₀ : ℝ) (Sxx : Matrix (Fin K) (Fin K) ℝ)
    (sx₁ sx₀ : Fin K → ℝ) : ℝ :=
  limPopVarAx p₁ Sxx sx₁ sx₀ / limPopVarAReMPlus p₁ s₁ s₀ Sxx sx₁ sx₀
lemma limPopR2AMinus_def {K : ℕ} (p₁ s₁ s₀ : ℝ) (Sxx : Matrix (Fin K) (Fin K) ℝ)
    (sx₁ sx₀ : Fin K → ℝ) : limPopR2AMinus p₁ s₁ s₀ Sxx sx₁ sx₀ =
      limPopVarAx p₁ Sxx sx₁ sx₀ / limPopVarAReMPlus p₁ s₁ s₀ Sxx sx₁ sx₀ := by rfl

private lemma tendsto_prop_compl {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ}
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 (1 - p₁)) :=
  (tendsto_const_nhds.sub hprop).congr' ((hnN.eventually (eventually_ge_atTop 1)).mono fun n hN ↦
    by dsimp only; rw [Nat.cast_sub (hle n), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))])

private lemma tendsto_armCard_atTop {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (m : ℕ → ℕ)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) {p : ℝ} (hp : 0 < p)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p)) :
    Tendsto m atTop atTop :=
  tendsto_natCast_atTop_iff.mp ((hm.pos_mul_atTop hp
    (tendsto_natCast_atTop_atTop.comp hnN)).congr'
    ((hnN.eventually (eventually_ge_atTop 1)).mono fun n hN ↦ by
      rw [Function.comp_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]))

private lemma tendsto_armCards_eventually {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto n₁ atTop atTop ∧ Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop :=
  ⟨tendsto_armCard_atTop n₁ hnN hp₁.1 hprop,
    tendsto_armCard_atTop _ hnN (sub_pos.mpr hp₁.2) (tendsto_prop_compl hnN hle hprop)⟩

open scoped Matrix.Norms.Elementwise in
private lemma tendsto_matrix_inv_of_posDef {K : ℕ} {Sxx : Matrix (Fin K) (Fin K) ℝ}
    (hSxx : Sxx.PosDef) {A : ℕ → Matrix (Fin K) (Fin K) ℝ} (hA : Tendsto A atTop (𝓝 Sxx)) :
    Tendsto (fun n ↦ (A n)⁻¹) atTop (𝓝 Sxx⁻¹) :=
  (continuousAt_matrix_inv Sxx (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hSxx.det_pos.ne')).tendsto.comp hA

private lemma continuous_quadForm {K : ℕ} :
    Continuous (fun p : (Fin K → ℝ) × Matrix (Fin K) (Fin K) ℝ ↦ p.1 ⬝ᵥ (p.2 *ᵥ p.1)) := by
  simp only [dotProduct, Matrix.mulVec]; fun_prop

private lemma tendsto_card_mul_armVarSum {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ)
    (a₁ a₀ : ℕ → ℝ) {p₁ s₁ s₀ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hs₁ : Tendsto a₁ atTop (𝓝 s₁)) (hs₀ : Tendsto a₀ atTop (𝓝 s₀))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
        (a₁ n / (n₁ n : ℝ) + a₀ n / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)))
      atTop (𝓝 (p₁⁻¹ * s₁ + (1 - p₁)⁻¹ * s₀)) := by
  refine (((((hprop.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _).mul hs₁).add
    ((((tendsto_prop_compl hnN hle hprop).inv₀ (sub_pos.mpr hp₁.2).ne').congr fun _ ↦
      inv_div _ _).mul hs₀))).congr'
    ((hnN.eventually (eventually_ge_atTop 1)).mono fun n hNn ↦ ?_)
  dsimp only; field_simp [(Nat.cast_pos.mpr hNn).ne']

/-- Convergence of `(card ι) * popVarA` to `limPopVarA` and positivity of `limPopVarA`. -/
theorem tendsto_card_mul_popVarA {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ)
    (Y₁ Y₀ : ∀ n, ι n → ℝ) (W₁ W₀ : ∀ n, ι n → Bool) {p₁ s₁ s₀ sd : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hs₁ : Tendsto (fun n ↦ fpVar (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₁))
    (hs₀ : Tendsto (fun n ↦ fpVar (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₀))
    (hsd : Tendsto (fun n ↦ let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      fpVar (fun i ↦ adjPot (Y₁ n) (W₁ n) τ i - adjPot (Y₀ n) (W₀ n) τ i)) atTop (𝓝 sd))
    (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
        atTop (𝓝 (limPopVarA p₁ s₁ s₀ sd)) ∧ 0 < limPopVarA p₁ s₁ s₀ sd := by
  have hlim : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
      popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) atTop (𝓝 (limPopVarA p₁ s₁ s₀ sd)) :=
    ((tendsto_card_mul_armVarSum n₁ _ _ hp₁ hprop hs₁ hs₀ hnN hle).sub hsd).congr'
      ((hnN.eventually (eventually_ge_atTop 1)).mono fun n hNn ↦ by
        dsimp only; rw [popVarA_def, neymanVar_def]; field_simp [(Nat.cast_pos.mpr hNn).ne'])
  obtain ⟨δ, hδ, hev⟩ := (NonDegenerateVarA_def n₁ Y₁ Y₀ W₁ W₀).mp hnd
  exact ⟨hlim, hδ.trans_le (ge_of_tendsto hlim hev)⟩

/-- Convergence of `(card ι) * popVarAx` to `limPopVarAx` and nonnegativity `0 ≤ limPopVarAx`. -/
theorem tendsto_card_mul_popVarAx {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} (n₁ : ℕ → ℕ)
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ∀ n, ι n → ℝ) (W₁ W₀ : ∀ n, ι n → Bool)
    {p₁ : ℝ} {Sxx : Matrix (Fin K) (Fin K) ℝ} {sx₁ sx₀ : Fin K → ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx_pd : Sxx.PosDef) (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hsx₁ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₁))
    (hsx₀ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₀))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
        popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
        atTop (𝓝 (limPopVarAx p₁ Sxx sx₁ sx₀)) ∧ 0 ≤ limPopVarAx p₁ Sxx sx₁ sx₀ := by
  have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually hnN hle hp₁ hprop
  have hp₀ := tendsto_prop_compl hnN hle hprop
  have hquad := (continuous_quadForm (K := K)).continuousAt.tendsto.comp
    (((hp₀.smul hsx₁).add (hprop.smul hsx₀)).prodMk_nhds
      (tendsto_matrix_inv_of_posDef hSxx_pd hSxx_lim))
  have hev := (hn₁.eventually (eventually_ge_atTop 1)).and (hn₀.eventually (eventually_ge_atTop 1))
  have hlim : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
      popVarAx (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      atTop (𝓝 (limPopVarAx p₁ Sxx sx₁ sx₀)) :=
    (((hprop.mul hp₀).inv₀ (mul_pos hp₁.1 (sub_pos.mpr hp₁.2)).ne').mul hquad).congr'
      (hev.mono fun n ⟨h1n, h0n⟩ ↦ by
        dsimp only [Function.comp_apply]
        rw [← popVarAx_eq_covMatrixX_inv h1n (by have := hle n; omega)]
        field_simp [(Nat.cast_pos.mpr (by omega : 0 < Fintype.card (ι n))).ne',
          (Nat.cast_pos.mpr h1n).ne', (Nat.cast_pos.mpr h0n).ne'])
  exact ⟨hlim, ge_of_tendsto hlim (hev.mono fun n ⟨h1n, h0n⟩ ↦ mul_nonneg (Nat.cast_nonneg _)
    (popVarAx_nonneg h1n (by have := hle n; omega) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))⟩

/-- Convergence of `popR2A` to `limPopR2A` and `limPopR2A ∈ [0, 1]`. -/
theorem tendsto_popR2A {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} (n₁ : ℕ → ℕ)
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ∀ n, ι n → ℝ) (W₁ W₀ : ∀ n, ι n → Bool)
    {p₁ s₁ s₀ sd : ℝ} {Sxx : Matrix (Fin K) (Fin K) ℝ} {sx₁ sx₀ : Fin K → ℝ}
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hs₁ : Tendsto (fun n ↦ fpVar (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₁))
    (hs₀ : Tendsto (fun n ↦ fpVar (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₀))
    (hsd : Tendsto (fun n ↦ let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      fpVar (fun i ↦ adjPot (Y₁ n) (W₁ n) τ i - adjPot (Y₀ n) (W₀ n) τ i)) atTop (𝓝 sd))
    (hSxx_pd : Sxx.PosDef) (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hsx₁ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₁))
    (hsx₀ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₀))
    (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ popR2A (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
        atTop (𝓝 (limPopR2A p₁ s₁ s₀ sd Sxx sx₁ sx₀)) ∧
      limPopR2A p₁ s₁ s₀ sd Sxx sx₁ sx₀ ∈ Icc (0 : ℝ) 1 := by
  have ⟨hA_lim, hA_pos⟩ := tendsto_card_mul_popVarA n₁ Y₁ Y₀ W₁ W₀ hp₁ hprop hs₁ hs₀ hsd hnd hnN hle
  have ⟨hAx_lim, _⟩ := tendsto_card_mul_popVarAx n₁ x Y₁ Y₀ W₁ W₀ hp₁ hprop hSxx_pd hSxx_lim
    hsx₁ hsx₀ hnN hle
  have hlim : Tendsto (fun n ↦ popR2A (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      atTop (𝓝 (limPopR2A p₁ s₁ s₀ sd Sxx sx₁ sx₀)) :=
    (hAx_lim.div hA_lim hA_pos.ne').congr' ((hnN.eventually (eventually_ge_atTop 1)).mono
      fun n hNn ↦ by dsimp only [Pi.div_apply]; rw [popR2A_def, mul_div_mul_left _ _
        (Nat.cast_pos.mpr hNn).ne'])
  have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually hnN hle hp₁ hprop
  have hev := (hn₁.eventually (eventually_ge_atTop 1)).and (hn₀.eventually (eventually_ge_atTop 1))
  exact ⟨hlim, ge_of_tendsto hlim (hev.mono fun n ⟨h1n, h0n⟩ ↦
      (popR2A_mem_Icc h1n (by have := hle n; omega) _ _ _ _ _).1),
    le_of_tendsto hlim (hev.mono fun n ⟨h1n, h0n⟩ ↦
      (popR2A_mem_Icc h1n (by have := hle n; omega) _ _ _ _ _).2)⟩

/-- Ordering `limPopVarA ≤ limPopVarAReMPlus` and convergence of `(card ι) * popVarAReMPlus`. -/
theorem tendsto_card_mul_popVarAReMPlus {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} (n₁ : ℕ → ℕ)
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ∀ n, ι n → ℝ) (W₁ W₀ : ∀ n, ι n → Bool)
    {p₁ s₁ s₀ sd : ℝ} {Sxx : Matrix (Fin K) (Fin K) ℝ} {sx₁ sx₀ : Fin K → ℝ}
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hs₁ : Tendsto (fun n ↦ fpVar (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₁))
    (hs₀ : Tendsto (fun n ↦ fpVar (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₀))
    (hsd : Tendsto (fun n ↦ let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      fpVar (fun i ↦ adjPot (Y₁ n) (W₁ n) τ i - adjPot (Y₀ n) (W₀ n) τ i)) atTop (𝓝 sd))
    (hSxx_pd : Sxx.PosDef) (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hsx₁ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₁))
    (hsx₀ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₀))
    (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
        popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
        atTop (𝓝 (limPopVarAReMPlus p₁ s₁ s₀ Sxx sx₁ sx₀)) ∧
      limPopVarA p₁ s₁ s₀ sd ≤ limPopVarAReMPlus p₁ s₁ s₀ Sxx sx₁ sx₀ ∧
      0 < limPopVarAReMPlus p₁ s₁ s₀ Sxx sx₁ sx₀ := by
  have ⟨hA_lim, hA_pos⟩ := tendsto_card_mul_popVarA n₁ Y₁ Y₀ W₁ W₀ hp₁ hprop hs₁ hs₀ hsd hnd hnN hle
  have hquad := (continuous_quadForm (K := K)).continuousAt.tendsto.comp
    ((hsx₁.sub hsx₀).prodMk_nhds (tendsto_matrix_inv_of_posDef hSxx_pd hSxx_lim))
  have hlim : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
      popVarAReMPlus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      atTop (𝓝 (limPopVarAReMPlus p₁ s₁ s₀ Sxx sx₁ sx₀)) :=
    ((tendsto_card_mul_armVarSum n₁ _ _ hp₁ hprop hs₁ hs₀ hnN hle).sub hquad).congr'
      ((hnN.eventually (eventually_ge_atTop 1)).mono fun n hNn ↦ by
        dsimp only [Function.comp_apply]; rw [popVarAReMPlus_def, fpVarProj_def, fpCovQX_sub]
        field_simp [(Nat.cast_pos.mpr hNn).ne'])
  have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually hnN hle hp₁ hprop
  have hle_lim := le_of_tendsto_of_tendsto hA_lim hlim <|
    ((hn₁.eventually (eventually_ge_atTop 1)).and
      (hn₀.eventually (eventually_ge_atTop 1))).mono fun n ⟨h1n, h0n⟩ ↦ mul_le_mul_of_nonneg_left
      (popVarA_le_popVarAReMPlus h1n (by have := hle n; omega) _ _ _ _ _) (Nat.cast_nonneg _)
  exact ⟨hlim, hle_lim, hA_pos.trans_le hle_lim⟩

/-- Convergence of `popR2AMinus` to `limPopR2AMinus` and `limPopR2AMinus ≤ limPopR2A`. -/
theorem tendsto_popR2AMinus {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} (n₁ : ℕ → ℕ)
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ∀ n, ι n → ℝ) (W₁ W₀ : ∀ n, ι n → Bool)
    {p₁ s₁ s₀ sd : ℝ} {Sxx : Matrix (Fin K) (Fin K) ℝ} {sx₁ sx₀ : Fin K → ℝ}
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hs₁ : Tendsto (fun n ↦ fpVar (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₁))
    (hs₀ : Tendsto (fun n ↦ fpVar (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₀))
    (hsd : Tendsto (fun n ↦ let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      fpVar (fun i ↦ adjPot (Y₁ n) (W₁ n) τ i - adjPot (Y₀ n) (W₀ n) τ i)) atTop (𝓝 sd))
    (hSxx_pd : Sxx.PosDef) (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hsx₁ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₁))
    (hsx₀ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₀))
    (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ popR2AMinus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
        atTop (𝓝 (limPopR2AMinus p₁ s₁ s₀ Sxx sx₁ sx₀)) ∧
      limPopR2AMinus p₁ s₁ s₀ Sxx sx₁ sx₀ ∈ Icc (0 : ℝ) 1 ∧
      limPopR2AMinus p₁ s₁ s₀ Sxx sx₁ sx₀ ≤ limPopR2A p₁ s₁ s₀ sd Sxx sx₁ sx₀ := by
  have ⟨hAx_lim, _⟩ := tendsto_card_mul_popVarAx n₁ x Y₁ Y₀ W₁ W₀ hp₁ hprop hSxx_pd hSxx_lim
    hsx₁ hsx₀ hnN hle
  have ⟨hR_lim, _, hR_pos⟩ := tendsto_card_mul_popVarAReMPlus n₁ x Y₁ Y₀ W₁ W₀ hp₁ hprop hs₁ hs₀
    hsd hSxx_pd hSxx_lim hsx₁ hsx₀ hnd hnN hle
  have ⟨hR2A_lim, _⟩ := tendsto_popR2A n₁ x Y₁ Y₀ W₁ W₀ hp₁ hprop hs₁ hs₀ hsd hSxx_pd hSxx_lim
    hsx₁ hsx₀ hnd hnN hle
  have hlim : Tendsto (fun n ↦ popR2AMinus (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      atTop (𝓝 (limPopR2AMinus p₁ s₁ s₀ Sxx sx₁ sx₀)) :=
    (hAx_lim.div hR_lim hR_pos.ne').congr' ((hnN.eventually (eventually_ge_atTop 1)).mono
      fun n hNn ↦ by dsimp only [Pi.div_apply]; rw [popR2AMinus_def, mul_div_mul_left _ _
        (Nat.cast_pos.mpr hNn).ne'])
  have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually hnN hle hp₁ hprop
  have hev := (hn₁.eventually (eventually_ge_atTop 1)).and (hn₀.eventually (eventually_ge_atTop 1))
  exact ⟨hlim, ⟨ge_of_tendsto hlim (hev.mono fun n ⟨h1n, h0n⟩ ↦
      (popR2AMinus_mem_Icc h1n (by have := hle n; omega) _ _ _ _ _).1.1),
    le_of_tendsto hlim (hev.mono fun n ⟨h1n, h0n⟩ ↦
      (popR2AMinus_mem_Icc h1n (by have := hle n; omega) _ _ _ _ _).1.2)⟩,
    le_of_tendsto_of_tendsto hlim hR2A_lim (hev.mono fun n ⟨h1n, h0n⟩ ↦
      (popR2AMinus_mem_Icc h1n (by have := hle n; omega) _ _ _ _ _).2)⟩

end ProjectionIdentitiesAndLimits

/-! ### 2. Spectral Whitening Matrix and Joint Conditional Multivariate CLT -/

section WhiteningAndJointCLT

/-- Symmetric-factor whitening matrix `M = diag(λ_i⁻¹/²) Uᵀ` for a positive definite matrix `Sxx`,
satisfying `M * Sxx * Mᵀ = 1` and `Mᵀ * M = Sxx⁻¹`. -/
def invSqrtMatrix {K : ℕ} {Sxx : Matrix (Fin K) (Fin K) ℝ} (hSxx : Sxx.PosDef) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (fun i ↦ (√(hSxx.1.eigenvalues i))⁻¹) *
    (hSxx.1.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)ᵀ

lemma invSqrtMatrix_def {K : ℕ} {Sxx : Matrix (Fin K) (Fin K) ℝ} (hSxx : Sxx.PosDef) :
    invSqrtMatrix hSxx = Matrix.diagonal (fun i ↦ (√(hSxx.1.eigenvalues i))⁻¹) *
      (hSxx.1.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)ᵀ := by rfl

private lemma spectral_decomp_real {K : ℕ} {Sxx : Matrix (Fin K) (Fin K) ℝ} (hSxx : Sxx.PosDef) :
    let U := (hSxx.1.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)
    let Dinv := Matrix.diagonal (fun i ↦ (√(hSxx.1.eigenvalues i))⁻¹)
    let D := Matrix.diagonal hSxx.1.eigenvalues
    Sxx = U * D * Uᵀ ∧ Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Dinv * D * Dinv = 1 ∧ Dinv * Dinv * D = 1 := by
  intro U Dinv D; have hspec := hSxx.1.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstar : (star hSxx.1.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ) = Uᵀ := by
    simp [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hstar, show Matrix.diagonal (RCLike.ofReal ∘ hSxx.1.eigenvalues) = D by
    ext; simp [D]] at hspec
  have hdiag : Dinv * Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; have hp := hSxx.eigenvalues_pos i
    field_simp [(Real.sqrt_pos.mpr hp).ne']; rw [Real.sq_sqrt hp.le]
  have hdiag2 : Dinv * D * Dinv = 1 := by
    rw [← hdiag]; simp only [Dinv, D, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
  exact ⟨hspec, by simpa [hstar] using Unitary.coe_star_mul_self hSxx.1.eigenvectorUnitary,
    by simpa [hstar] using Unitary.coe_mul_star_self hSxx.1.eigenvectorUnitary, hdiag2, hdiag⟩

/-- `invSqrtMatrix hSxx` whitens `Sxx`: `M * Sxx * Mᵀ = 1`. -/
theorem invSqrtMatrix_mul_self {K : ℕ} {Sxx : Matrix (Fin K) (Fin K) ℝ} (hSxx : Sxx.PosDef) :
    invSqrtMatrix hSxx * Sxx * (invSqrtMatrix hSxx)ᵀ = 1 := by
  obtain ⟨hspec, hl, _, hD, _⟩ := spectral_decomp_real hSxx
  set U := (hSxx.1.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)
  set Dinv := Matrix.diagonal (fun i ↦ (√(hSxx.1.eigenvalues i))⁻¹)
  rw [invSqrtMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  calc (Dinv * Uᵀ) * Sxx * (U * Dinv)
      = (Dinv * Uᵀ) * (U * Matrix.diagonal hSxx.1.eigenvalues * Uᵀ) * (U * Dinv) := by
        nth_rw 1 [hspec]
    _ = Dinv * ((Uᵀ * U) * Matrix.diagonal hSxx.1.eigenvalues) * (Uᵀ * U) * Dinv := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hl, Matrix.one_mul, Matrix.mul_one, hD]

/-- `invSqrtMatrix hSxx` factors `Sxx⁻¹`: `Mᵀ * M = Sxx⁻¹`. -/
theorem invSqrtMatrix_transpose_mul {K : ℕ} {Sxx : Matrix (Fin K) (Fin K) ℝ} (hSxx : Sxx.PosDef) :
    (invSqrtMatrix hSxx)ᵀ * invSqrtMatrix hSxx = Sxx⁻¹ := by
  obtain ⟨hspec, hl, hr, _, hD⟩ := spectral_decomp_real hSxx
  set U := (hSxx.1.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)
  set Dinv := Matrix.diagonal (fun i ↦ (√(hSxx.1.eigenvalues i))⁻¹)
  rw [invSqrtMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]
  refine (Matrix.inv_eq_left_inv ?_).symm
  calc ((U * Dinv) * (Dinv * Uᵀ)) * Sxx
      = U * (Dinv * Dinv * ((Uᵀ * U) * Matrix.diagonal hSxx.1.eigenvalues)) * Uᵀ := by
        conv_lhs => rhs; rw [hspec]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hl, Matrix.one_mul, hD, Matrix.mul_one, hr]

/-- `invSqrtMatrix hSxx` has invertible determinant. -/
theorem isUnit_det_invSqrtMatrix {K : ℕ} {Sxx : Matrix (Fin K) (Fin K) ℝ} (hSxx : Sxx.PosDef) :
    IsUnit (invSqrtMatrix hSxx).det := by
  have h := congrArg Matrix.det (invSqrtMatrix_mul_self hSxx)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact isUnit_iff_ne_zero.mpr fun hd ↦ by simp [hd] at h

/-- Joint scaled difference-in-means vector `(τ̂_A / √𝕍_A, M √(n₁ n₀ / n) τ̂_x)` in
`EuclideanSpace ℝ (Option (Fin K))`. -/
def remJointVec {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (M : Matrix (Fin K) (Fin K) ℝ) (Z : ι → Bool) : EuclideanSpace ℝ (Option (Fin K)) :=
  WithLp.toLp 2 fun k : Option (Fin K) ↦ match k with
    | none => fpDiffInMeans Z (adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀))
        (adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀)) / √(popVarA n₁ Y₁ Y₀ W₁ W₀)
    | some j => (M *ᵥ ((√((n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) /
        (Fintype.card ι : ℝ))) • diffInMeansX Z x)) j

lemma remJointVec_none {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (M : Matrix (Fin K) (Fin K) ℝ) (Z : ι → Bool) :
    remJointVec n₁ x Y₁ Y₀ W₁ W₀ M Z none =
      fpDiffInMeans Z (adjPot Y₁ W₁ (complierLATE Y₁ Y₀ W₁ W₀))
        (adjPot Y₀ W₀ (complierLATE Y₁ Y₀ W₁ W₀)) / √(popVarA n₁ Y₁ Y₀ W₁ W₀) := by rfl

lemma remJointVec_some {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ι → ℝ) (W₁ W₀ : ι → Bool)
    (M : Matrix (Fin K) (Fin K) ℝ) (Z : ι → Bool) (j : Fin K) :
    remJointVec n₁ x Y₁ Y₀ W₁ W₀ M Z (some j) =
      (M *ᵥ ((√((n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ))) •
        diffInMeansX Z x)) j := by rfl

/-- Limiting cross-correlation vector `r₀ = (p₁(1 - p₁) 𝕍_A^∞)⁻¹/² M ((1 - p₁) sx₁ + p₁ sx₀)`. -/
def remCrossCorrVec {K : ℕ} (p₁ s₁ s₀ sd : ℝ) (M : Matrix (Fin K) (Fin K) ℝ)
    (sx₁ sx₀ : Fin K → ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 ((√(p₁ * (1 - p₁) * limPopVarA p₁ s₁ s₀ sd))⁻¹ •
    (M *ᵥ ((1 - p₁) • sx₁ + p₁ • sx₀)))

lemma remCrossCorrVec_def {K : ℕ} (p₁ s₁ s₀ sd : ℝ) (M : Matrix (Fin K) (Fin K) ℝ)
    (sx₁ sx₀ : Fin K → ℝ) : remCrossCorrVec p₁ s₁ s₀ sd M sx₁ sx₀ =
      WithLp.toLp 2 ((√(p₁ * (1 - p₁) * limPopVarA p₁ s₁ s₀ sd))⁻¹ •
        (M *ᵥ ((1 - p₁) • sx₁ + p₁ • sx₀))) := by rfl

/-- Exact squared norm `‖r₀‖ ^ 2 = limPopR2A` when `p₁ ∈ (0, 1)`, `0 < limPopVarA`, and
`Mᵀ * M = Sxx⁻¹`. -/
theorem norm_sq_remCrossCorrVec {K : ℕ} {p₁ s₁ s₀ sd : ℝ} {Sxx : Matrix (Fin K) (Fin K) ℝ}
    {M : Matrix (Fin K) (Fin K) ℝ} {sx₁ sx₀ : Fin K → ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hA_pos : 0 < limPopVarA p₁ s₁ s₀ sd) (hM_inv : Mᵀ * M = Sxx⁻¹) :
    ‖remCrossCorrVec p₁ s₁ s₀ sd M sx₁ sx₀‖ ^ 2 = limPopR2A p₁ s₁ s₀ sd Sxx sx₁ sx₀ := by
  set b₀ := (1 - p₁) • sx₁ + p₁ • sx₀
  set c := (√(p₁ * (1 - p₁) * limPopVarA p₁ s₁ s₀ sd))⁻¹
  rw [remCrossCorrVec_def, EuclideanSpace.real_norm_sq_eq]
  have hdot : (∑ j : Fin K, (c • (M *ᵥ b₀)) j ^ 2) = c ^ 2 * ((M *ᵥ b₀) ⬝ᵥ (M *ᵥ b₀)) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, sq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hM_inv,
    dotProduct_comm, show c ^ 2 = (p₁ * (1 - p₁) * limPopVarA p₁ s₁ s₀ sd)⁻¹ by
      dsimp only [c]; rw [inv_pow, Real.sq_sqrt (mul_pos (mul_pos hp₁.1 (sub_pos.mpr hp₁.2))
        hA_pos).le], limPopR2A_def, limPopVarAx_def]
  dsimp only [b₀]; field_simp [hp₁.1.ne', (sub_pos.mpr hp₁.2).ne', hA_pos.ne']

private lemma tendsto_measureReal_dist_const_eq_zero {E : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [PseudoMetricSpace E] {P : ∀ n, Measure (Ω n)}
    {f : ℕ → E} {c : E} (hf : Tendsto f atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {_ω : Ω n | ε ≤ dist (f n) c}) atTop (𝓝 0) :=
  tendsto_const_nhds.congr' ((Metric.tendsto_nhds.mp hf ε hε).mono fun n hn ↦ by
    dsimp only; rw [Set.eq_empty_of_forall_notMem (s := {_ω : Ω n | ε ≤ dist (f n) c})
      fun _ h ↦ not_lt_of_ge h hn, measureReal_empty])

private lemma diffInMeans_smul {ι : Type*} [Fintype ι] (Z : ι → Bool) (c : ℝ) (q₁ q₀ : ι → ℝ) :
    fpDiffInMeans Z (c • q₁) (c • q₀) = c * fpDiffInMeans Z q₁ q₀ := by
  rw [fpDiffInMeans_def, armMean_smul, armMean_smul, fpDiffInMeans_def]; ring

private lemma fpMaxSq_sub_fpMean_le_four_norm {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) (a : Fin K) :
    fpMaxSq (fun i ↦ x i a - fpMean (fun j ↦ x j a)) ≤ 4 * fpMaxSq (fun i ↦ ‖x i‖) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0; simp [fpMaxSq_def]
  · set M := fpMaxSq (fun i ↦ ‖x i‖)
    have hx_sq (i : ι) : (x i a) ^ 2 ≤ M := by
      have hle := PiLp.norm_apply_le (x i) a; rw [Real.norm_eq_abs] at hle
      exact (sq_abs (x i a) ▸ pow_le_pow_left₀ (abs_nonneg _) hle 2).trans
        (sq_le_fpMaxSq (fun j ↦ ‖x j‖) i)
    have hmean_sq : (fpMean (fun j ↦ x j a)) ^ 2 ≤ M := by
      have hma : |fpMean (fun j ↦ x j a)| ≤ √M := by
        rw [fpMean_def, abs_div, abs_of_pos (a := (Fintype.card ι : ℝ)) (Nat.cast_pos.mpr hpos),
          div_le_iff₀ (Nat.cast_pos.mpr hpos)]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
          Real.abs_le_sqrt (hx_sq i)).trans_eq (by simp [nsmul_eq_mul, mul_comm]))
      exact (sq_abs (fpMean (fun j ↦ x j a)) ▸ pow_le_pow_left₀ (abs_nonneg _) hma 2).trans_eq
        (Real.sq_sqrt (fpMaxSq_nonneg _))
    exact (fpMaxSq_le_iff (mul_nonneg (by norm_num) (fpMaxSq_nonneg _))).mpr fun i ↦ by
      nlinarith [sq_nonneg (x i a + fpMean (fun j ↦ x j a)), hx_sq i, hmean_sq]

private lemma fpCov_sum_left' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : κ → ℝ) (q : κ → ι → ℝ) (r : ι → ℝ) :
    fpCov (fun i ↦ ∑ k : κ, u k * q k i) r = ∑ k : κ, u k * fpCov (q k) r := by
  have hm : fpMean (fun i ↦ ∑ k : κ, u k * q k i) = ∑ k : κ, u k * fpMean (q k) := by
    simp only [fpMean_def, Finset.sum_div, Finset.mul_sum, mul_div_assoc]; exact Finset.sum_comm
  simp only [fpCov_def, hm, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div,
    Finset.mul_sum, ← mul_div_assoc]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma fpCov_sum_right' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → ℝ) (v : κ → ℝ) (r : κ → ι → ℝ) :
    fpCov q (fun i ↦ ∑ k : κ, v k * r k i) = ∑ k : κ, v k * fpCov q (r k) := by
  rw [fpCov_comm, fpCov_sum_left']; exact Finset.sum_congr rfl fun k _ ↦ by rw [fpCov_comm]

private lemma tendsto_card_div_min {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (n₁ : ℕ → ℕ)
    {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) /
      ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ)) atTop (𝓝 (min p₁ (1 - p₁))⁻¹) := by
  have hmin : Tendsto (fun n ↦ ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) /
      (Fintype.card (ι n) : ℝ)) atTop (𝓝 (min p₁ (1 - p₁))) :=
    (hprop.min (tendsto_prop_compl hnN hle hprop)).congr'
      ((hnN.eventually (eventually_ge_atTop 1)).mono fun n _ ↦ by
        dsimp only; rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)])
  exact (hmin.inv₀ (lt_min hp₁.1 (sub_pos.mpr hp₁.2)).ne').congr fun _ ↦ inv_div _ _

private lemma fpCov_mul_left_right {ι : Type*} [Fintype ι] (a b : ℝ) (q r : ι → ℝ) :
    fpCov (fun i ↦ a * q i) (fun i ↦ b * r i) = a * b * fpCov q r := by
  change fpCov (a • q) (b • r) = _; rw [fpCov_smul_left, fpCov_smul_right]; ring

private lemma fpMaxSq_mul {ι : Type*} [Fintype ι] (c : ℝ) (q : ι → ℝ) :
    fpMaxSq (fun i ↦ c * q i) = c ^ 2 * fpMaxSq q := by
  refine le_antisymm ((fpMaxSq_le_iff (mul_nonneg (sq_nonneg _) (fpMaxSq_nonneg _))).mpr
    fun i ↦ by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (sq_le_fpMaxSq q i) (sq_nonneg _)) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [fpMaxSq_def]
  · refine (le_div_iff₀' (sq_pos_iff.mpr hc)).mp ((fpMaxSq_le_iff
      (div_nonneg (fpMaxSq_nonneg _) (sq_pos_iff.mpr hc).le)).mpr fun i ↦ ?_)
    rw [le_div_iff₀ (sq_pos_iff.mpr hc), mul_comm, ← mul_pow]
    exact sq_le_fpMaxSq (fun j ↦ c * q j) i

private lemma diffInMeans_M_x {ι : Type*} [Fintype ι] {K : ℕ} (Z : ι → Bool) (c : ℝ)
    (M : Matrix (Fin K) (Fin K) ℝ) (x : ι → EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    fpDiffInMeans Z (fun i ↦ c * (M *ᵥ (x i).ofLp) j) (fun i ↦ c * (M *ᵥ (x i).ofLp) j) =
      c * (M *ᵥ diffInMeansX Z x) j := by
  change fpDiffInMeans Z (c • fun i ↦ (M *ᵥ (x i).ofLp) j)
    (c • fun i ↦ (M *ᵥ (x i).ofLp) j) = _; rw [diffInMeans_smul]; congr 1
  simp only [Matrix.mulVec, dotProduct, diffInMeansX_apply, fpDiffInMeans_def]
  have harm (z : Bool) : armMean Z (fun i ↦ ∑ k : Fin K, M j k * x i k) z =
      ∑ k : Fin K, M j k * armMean Z (fun i ↦ x i k) z := by
    simp only [armMean_def, Finset.sum_div, Finset.mul_sum, mul_div_assoc]; exact Finset.sum_comm
  rw [harm true, harm false, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sqrt_card_mul_prop {N n₁ : ℕ} (hN : 0 < N) :
    √(N : ℝ) * √(((n₁ : ℝ) / (N : ℝ)) * (((N - n₁ : ℕ) : ℝ) / (N : ℝ))) =
      √((n₁ : ℝ) * ((N - n₁ : ℕ) : ℝ) / (N : ℝ)) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]; congr 1; field_simp [(Nat.cast_pos.mpr hN).ne']

private lemma tendsto_whitened_inv {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) {Sxx : Matrix (Fin K) (Fin K) ℝ}
    (M : Matrix (Fin K) (Fin K) ℝ) (hSxx_pd : Sxx.PosDef)
    (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hM_det : IsUnit M.det) (hM_inv : Mᵀ * M = Sxx⁻¹) :
    Tendsto (fun n (p : Fin K × Fin K) ↦ ((M⁻¹)ᵀ * (covMatrixX (x n))⁻¹ * M⁻¹) p.1 p.2)
      atTop (𝓝 (fun p : Fin K × Fin K ↦ (1 : Matrix (Fin K) (Fin K) ℝ) p.1 p.2)) := by
  refine tendsto_pi_nhds.mpr fun p ↦ ?_
  have hconj : (M⁻¹)ᵀ * Sxx⁻¹ * M⁻¹ = 1 := by
    have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_det
    have hMT : (M⁻¹)ᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
    calc (M⁻¹)ᵀ * Sxx⁻¹ * M⁻¹ = (M⁻¹)ᵀ * (Mᵀ * (M * M⁻¹)) := by
          rw [← hM_inv]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMM, Matrix.mul_one, hMT]
  have hcont : Continuous fun S : Matrix (Fin K) (Fin K) ℝ ↦ ((M⁻¹)ᵀ * S * M⁻¹) p.1 p.2 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  have hlim := hcont.continuousAt.tendsto.comp (tendsto_matrix_inv_of_posDef hSxx_pd hSxx_lim)
  rwa [Function.comp_def, hconj] at hlim

private lemma mahaDist_eq_whitened {ι : Type*} [Fintype ι] {K : ℕ} (n₁ : ℕ)
    (x : ι → EuclideanSpace ℝ (Fin K)) (M : Matrix (Fin K) (Fin K) ℝ) (hM_det : IsUnit M.det)
    (Z : ι → Bool) :
    let v := (√((n₁ : ℝ) * ((Fintype.card ι - n₁ : ℕ) : ℝ) / (Fintype.card ι : ℝ))) •
      diffInMeansX Z x
    (M *ᵥ v) ⬝ᵥ (((M⁻¹)ᵀ * (covMatrixX x)⁻¹ * M⁻¹) *ᵥ (M *ᵥ v)) = mahaDist n₁ x Z := by
  intro v
  calc (M *ᵥ v) ⬝ᵥ (((M⁻¹)ᵀ * (covMatrixX x)⁻¹ * M⁻¹) *ᵥ (M *ᵥ v))
      = (M *ᵥ v) ⬝ᵥ ((M⁻¹)ᵀ *ᵥ ((covMatrixX x)⁻¹ *ᵥ (M⁻¹ *ᵥ (M *ᵥ v)))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = (M⁻¹ *ᵥ (M *ᵥ v)) ⬝ᵥ ((covMatrixX x)⁻¹ *ᵥ (M⁻¹ *ᵥ (M *ᵥ v))) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = mahaDist n₁ x Z := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM_det, Matrix.one_mulVec, mahaDist_def]
        dsimp only [v]; rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, ← sq, Real.sq_sqrt (by positivity)]

private lemma map_some_truncBlock {K : ℕ} {r : EuclideanSpace ℝ (Fin K)} (hr : ‖r‖ ^ 2 ≤ 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Option (Fin K))) (truncBlockCovMatrix r)).map
        (fun w ↦ WithLp.toLp 2 (fun j : Fin K ↦ w (some j))) =
      stdGaussian (EuclideanSpace ℝ (Fin K)) := by
  have hm := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Option (Fin K))) ((posSemidef_truncBlockCovMatrix_iff r).mpr hr)
    (some : Fin K → Option (Fin K))
  have hsub : (truncBlockCovMatrix r).submatrix some some = 1 := by
    ext i j; simp [truncBlockCovMatrix_some_some, Matrix.one_apply]
  rw [hm, show (WithLp.toLp 2 fun k : Fin K ↦
    (0 : EuclideanSpace ℝ (Option (Fin K))) (some k)) = 0 from rfl, hsub,
    multivariateGaussian_zero_one]

private lemma tendsto_neymanCov_M_x {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (M : Matrix (Fin K) (Fin K) ℝ)
    {p₁ : ℝ} {Sxx : Matrix (Fin K) (Fin K) ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (j l : Fin K) :
    let cX : ℕ → ℝ := fun n ↦ √(((n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) *
      (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ)))
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
      neymanCov (n₁ n) (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) j)
        (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) j) (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) l)
        (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) l)) atTop (𝓝 ((M * Sxx * Mᵀ) j l)) := by
  intro cX; have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually hnN hle hp₁ hprop
  have hcont : Continuous fun S : Matrix (Fin K) (Fin K) ℝ ↦ (M * S * Mᵀ) j l := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  refine (hcont.continuousAt.tendsto.comp hSxx_lim).congr' ?_
  filter_upwards [hnN.eventually (eventually_ge_atTop 1), hn₁.eventually (eventually_ge_atTop 1),
    hn₀.eventually (eventually_ge_atTop 1)] with n hNn h1n h0n
  have hadd : (n₁ n : ℝ) + ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) = Fintype.card (ι n) := by
    exact_mod_cast Nat.add_sub_of_le (hle n)
  have hcov_M : fpCov (fun i ↦ (M *ᵥ (x n i).ofLp) j) (fun i ↦ (M *ᵥ (x n i).ofLp) l) =
      (M * covMatrixX (x n) * Mᵀ) j l := by
    simp only [Matrix.mulVec, dotProduct]; rw [fpCov_sum_left' (M j) (fun a i ↦ x n i a)]
    simp_rw [fpCov_sum_right' _ (M l) (fun b i ↦ x n i b), Matrix.mul_apply,
      Matrix.transpose_apply, covMatrixX_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [Function.comp_apply]; rw [neymanCov_def]; simp_rw [sub_self]
  rw [show fpCov (fun _ ↦ (0 : ℝ)) _ = 0 by simp [fpCov_def, fpMean_def], zero_div, sub_zero,
    fpCov_mul_left_right, hcov_M]; dsimp only [cX]; rw [Real.mul_self_sqrt (by positivity)]
  field_simp [(Nat.cast_pos.mpr hNn).ne', (Nat.cast_pos.mpr h1n).ne', (Nat.cast_pos.mpr h0n).ne']
  rw [← hadd]; ring

private lemma tendsto_maxSq_M_x {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (M : Matrix (Fin K) (Fin K) ℝ)
    {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (j : Fin K) :
    let cX : ℕ → ℝ := fun n ↦ √(((n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) *
      (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ)))
    Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) *
      fpMaxSq (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) j -
        fpMean (fun l ↦ cX n * (M *ᵥ (x n l).ofLp) j)) /
      ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
  intro cX; have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually hnN hle hp₁ hprop
  let C : ℝ := 4 * (K : ℝ) * (∑ l : Fin K, (M j l) ^ 2)
  refine squeeze_zero' (.of_forall fun _ ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (fpMaxSq_nonneg _)) (sq_nonneg _)) ?_ (by simpa [mul_zero] using
      (((tendsto_card_div_min n₁ hp₁ hprop hnN hle).pow 2).const_mul C).mul hmaxX)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1), hn₁.eventually (eventually_ge_atTop 1),
    hn₀.eventually (eventually_ge_atTop 1)] with n hNn h1n h0n
  have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
  have hm_pos : (0 : ℝ) < ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min h1n h0n)
  have hcX_sq : (cX n) ^ 2 ≤ 1 := by
    dsimp only [cX]; rw [Real.sq_sqrt (by positivity)]
    exact (mul_le_of_le_one_left (by positivity)
      ((div_le_one hNr).mpr (by exact_mod_cast hle n))).trans
      ((div_le_one hNr).mpr (by exact_mod_cast Nat.sub_le _ _))
  have hfp_le : fpMaxSq (fun i ↦ cX n * (M *ᵥ (x n i).ofLp) j -
      fpMean (fun l ↦ cX n * (M *ᵥ (x n l).ofLp) j)) ≤ C * fpMaxSq (fun i ↦ ‖x n i‖) := by
    refine (fpMaxSq_le_iff (mul_nonneg (by positivity) (fpMaxSq_nonneg _))).mpr fun i ↦ ?_
    have hm : fpMean (fun m ↦ cX n * (M *ᵥ (x n m).ofLp) j) =
        cX n * ∑ l : Fin K, M j l * fpMean (fun m ↦ x n m l) := by
      change fpMean (cX n • fun m ↦ ∑ l : Fin K, M j l * x n m l) = _
      rw [fpMean_smul]; congr 1
      simp only [fpMean_def, Finset.sum_div, Finset.mul_sum, mul_div_assoc]; exact Finset.sum_comm
    have hdiff : cX n * (M *ᵥ (x n i).ofLp) j - fpMean (fun m ↦ cX n * (M *ᵥ (x n m).ofLp) j) =
        cX n * ∑ l : Fin K, M j l * (x n i l - fpMean (fun m ↦ x n m l)) := by
      rw [hm]; simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_bd : ∑ l : Fin K, (x n i l - fpMean (fun m ↦ x n m l)) ^ 2 ≤
        4 * (K : ℝ) * fpMaxSq (fun m ↦ ‖x n m‖) :=
      (Finset.sum_le_sum fun l _ ↦ (sq_le_fpMaxSq _ i).trans
        (fpMaxSq_sub_fpMean_le_four_norm (x n) l)).trans_eq (by simp; ring)
    rw [hdiff, mul_pow]
    exact (mul_le_mul hcX_sq (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M j) _) (sq_nonneg _)
      zero_le_one).trans (by rw [one_mul]; exact (mul_le_mul_of_nonneg_left hsum_bd
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (by dsimp only [C]; ring))
  calc _ ≤ (Fintype.card (ι n) : ℝ) * (C * fpMaxSq (fun i ↦ ‖x n i‖)) /
      ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfp_le (Nat.cast_nonneg _))
          (sq_nonneg _)
    _ = _ := by rw [Nat.cast_min]; field_simp [hNr.ne', hm_pos.ne']

/-- Joint finite-population CLT for `remJointVec` under `creSubsetMeasure`. -/
theorem tendstoInDistribution_creSubsetMeasure_remJointVec
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ} (n₁ : ℕ → ℕ)
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ∀ n, ι n → ℝ) (W₁ W₀ : ∀ n, ι n → Bool)
    {p₁ s₁ s₀ sd : ℝ} {Sxx : Matrix (Fin K) (Fin K) ℝ} {sx₁ sx₀ : Fin K → ℝ}
    (M : Matrix (Fin K) (Fin K) ℝ) (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hs₁ : Tendsto (fun n ↦ fpVar (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₁))
    (hs₀ : Tendsto (fun n ↦ fpVar (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₀))
    (hsd : Tendsto (fun n ↦ let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      fpVar (fun i ↦ adjPot (Y₁ n) (W₁ n) τ i - adjPot (Y₀ n) (W₀ n) τ i)) atTop (𝓝 sd))
    (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hsx₁ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₁))
    (hsx₀ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₀))
    (hmax₁ : Tendsto (fun n ↦
      let A₁ := adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      fpMaxSq (fun i ↦ A₁ i - fpMean A₁) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0))
    (hmax₀ : Tendsto (fun n ↦
      let A₀ := adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      fpMaxSq (fun i ↦ A₀ i - fpMean A₀) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hM_mul : M * Sxx * Mᵀ = 1) :
    have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
      fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
    TendstoInDistribution
      (fun n Z ↦ remJointVec (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) M Z)
      atTop (id : EuclideanSpace ℝ (Option (Fin K)) → EuclideanSpace ℝ (Option (Fin K)))
      (fun n ↦ creSubsetMeasure (ι n) (n₁ n))
      (multivariateGaussian 0 (truncBlockCovMatrix (remCrossCorrVec p₁ s₁ s₀ sd M sx₁ sx₀))) := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  let r₀ := remCrossCorrVec p₁ s₁ s₀ sd M sx₁ sx₀
  let A₁ : ∀ n, ι n → ℝ := fun n ↦
    adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  let A₀ : ∀ n, ι n → ℝ := fun n ↦
    adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
  let cX : ℕ → ℝ := fun n ↦ √(((n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) *
    (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ)))
  let sA : ℕ → ℝ := fun n ↦
    (√((Fintype.card (ι n) : ℝ) * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))⁻¹
  let q₁ : ∀ n, Option (Fin K) → ι n → ℝ := fun n k i ↦ match k with
    | none => sA n * A₁ n i | some j => cX n * (M *ᵥ (x n i).ofLp) j
  let q₀ : ∀ n, Option (Fin K) → ι n → ℝ := fun n k i ↦ match k with
    | none => sA n * A₀ n i | some j => cX n * (M *ᵥ (x n i).ofLp) j
  let r : ℕ → ℝ := fun n ↦ √(Fintype.card (ι n) : ℝ)
  have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually hnN hle hp₁ hprop
  have hp₀ := tendsto_prop_compl hnN hle hprop
  have ⟨hVA_lim, hVA_pos⟩ := tendsto_card_mul_popVarA n₁ Y₁ Y₀ W₁ W₀ hp₁ hprop hs₁ hs₀ hsd hnd
    hnN hle
  have hN_pos := hnN.eventually (eventually_ge_atTop 1)
  have h1_pos := hn₁.eventually (eventually_ge_atTop 1)
  have h0_pos := hn₀.eventually (eventually_ge_atTop 1)
  have hVA_ev := (tendsto_order.1 hVA_lim).1 0 hVA_pos
  have hnone_some (j : Fin K) :
      Tendsto (fun n ↦ ((r n) ^ 2 • neymanCovMatrix (n₁ n) (q₁ n) (q₀ n)) none (some j))
        atTop (𝓝 (truncBlockCovMatrix r₀ none (some j))) := by
    have hscale := ((Real.continuous_sqrt.tendsto _).comp ((hprop.mul hp₀).mul hVA_lim)).inv₀
      (Real.sqrt_pos.mpr (mul_pos (mul_pos hp₁.1 (sub_pos.mpr hp₁.2)) hVA_pos)).ne'
    have hMcont : Continuous fun v : Fin K → ℝ ↦ (M *ᵥ v) j := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    refine ((hscale.mul (hMcont.continuousAt.tendsto.comp ((hp₀.smul hsx₁).add
      (hprop.smul hsx₀)))).congr' ?_).trans_eq (by rw [truncBlockCovMatrix_none_some]; rfl)
    filter_upwards [hN_pos, h1_pos, h0_pos, hVA_ev] with n hNn h1n h0n hVAn
    have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
    have h1r : (0 : ℝ) < n₁ n := Nat.cast_pos.mpr h1n
    have h0r : (0 : ℝ) < (Fintype.card (ι n) - n₁ n : ℕ) := Nat.cast_pos.mpr h0n
    have hMA (q : ι n → ℝ) : fpCov q (fun i ↦ (M *ᵥ (x n i).ofLp) j) =
        ∑ l : Fin K, M j l * fpCovQX q (x n) l := by
      simp only [Matrix.mulVec, dotProduct, fpCovQX_apply]
      exact fpCov_sum_right' q (M j) (fun l i ↦ x n i l)
    have hadd : (n₁ n : ℝ) + ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) = Fintype.card (ι n) := by
      exact_mod_cast Nat.add_sub_of_le (hle n)
    dsimp only [Function.comp_apply, q₁, q₀, r]
    rw [Matrix.smul_apply, smul_eq_mul, neymanCovMatrix_apply, neymanCov_def]; simp_rw [sub_self]
    rw [Real.sq_sqrt hNr.le, show fpCov _ (fun _ ↦ (0 : ℝ)) = 0 by simp [fpCov_def, fpMean_def],
      zero_div, sub_zero, fpCov_mul_left_right, fpCov_mul_left_right, hMA (A₁ n), hMA (A₀ n)]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_left_comm (M j _), ← Finset.mul_sum]
    have hvn : √((Fintype.card (ι n) : ℝ) * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)) ≠ 0 :=
      (Real.sqrt_pos.mpr hVAn).ne'
    dsimp only [sA, cX, A₁, A₀]
    rw [Real.sqrt_mul (mul_nonneg (div_nonneg h1r.le hNr.le) (div_nonneg h0r.le hNr.le))]
    set s : ℝ := √((n₁ n : ℝ) / (Fintype.card (ι n) : ℝ) *
      (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ)))
    have hs2 : s ^ 2 = (n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
        (Fintype.card (ι n) : ℝ) ^ 2 := by dsimp only [s]; rw [Real.sq_sqrt (by positivity)]; ring
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    field_simp [hNr.ne', h1r.ne', h0r.ne', hs_pos.ne', hvn]
    rw [hs2, div_mul_cancel₀ _ (pow_ne_zero 2 hNr.ne')]; ring
  have hcov_entry : ∀ a b : Option (Fin K),
      Tendsto (fun n ↦ ((r n) ^ 2 • neymanCovMatrix (n₁ n) (q₁ n) (q₀ n)) a b)
        atTop (𝓝 (truncBlockCovMatrix r₀ a b)) := by
    rintro (_ | j) (_ | l)
    · rw [truncBlockCovMatrix_none_none]
      refine tendsto_const_nhds.congr' ((hN_pos.and hVA_ev).mono fun n ⟨hNn, hVAn⟩ ↦ ?_)
      have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
      dsimp only [r, q₁, q₀]; rw [Matrix.smul_apply, smul_eq_mul, neymanCovMatrix_apply,
        neymanCov_def]; simp_rw [← mul_sub, fpCov_mul_left_right, ← fpVar_def]
      rw [Real.sq_sqrt hNr.le, show sA n * sA n * fpVar (A₁ n) / (n₁ n : ℝ) +
          sA n * sA n * fpVar (A₀ n) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) -
          sA n * sA n * fpVar (fun i ↦ A₁ n i - A₀ n i) / (Fintype.card (ι n) : ℝ) =
          (sA n) ^ 2 * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) by
        rw [popVarA_def, neymanVar_def]; ring]
      dsimp only [sA]; rw [inv_pow, Real.sq_sqrt hVAn.le]
      field_simp [hNr.ne', (pos_of_mul_pos_right hVAn hNr.le).ne']
    · exact hnone_some l
    · rw [truncBlockCovMatrix_some_none, ← truncBlockCovMatrix_none_some r₀ j]
      exact (hnone_some j).congr fun n ↦ congrArg ((r n) ^ 2 * ·)
        (congrFun (congrFun (neymanCovMatrix_isSymm (n₁ n) (q₁ n) (q₀ n)) (some j)) none)
    · rw [truncBlockCovMatrix_some_some]
      have hsub := tendsto_neymanCov_M_x n₁ x M hp₁ hprop hSxx_lim hnN hle j l
      rw [hM_mul, Matrix.one_apply] at hsub; refine hsub.congr' (hN_pos.mono fun n _ ↦ ?_)
      dsimp only [r, q₁, q₀, cX]
      rw [Matrix.smul_apply, smul_eq_mul, neymanCovMatrix_apply, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hratm := tendsto_card_div_min n₁ hp₁ hprop hnN hle
  have hmax_none (A : ∀ n, ι n → ℝ) (hmaxA : Tendsto (fun n ↦ fpMaxSq (fun i ↦ A n i - fpMean (A n))
      / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ (r n) ^ 2 * fpMaxSq (fun i ↦ sA n * A n i - fpMean (fun j ↦ sA n * A n j)) /
        ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun n ↦ ((Fintype.card (ι n) : ℝ) /
        ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ)) ^ 2 *
        (fpMaxSq (fun i ↦ A n i - fpMean (A n)) / (Fintype.card (ι n) : ℝ)) /
        ((Fintype.card (ι n) : ℝ) * popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
        atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, div_eq_mul_inv] using
        ((hratm.pow 2).mul hmaxA).mul (hVA_lim.inv₀ hVA_pos.ne')
    refine hlim0.congr' ?_
    filter_upwards [hN_pos, h1_pos, h0_pos, hVA_ev] with n hNn h1n h0n hVAn
    rw [show (fun i ↦ sA n * A n i - fpMean (fun j ↦ sA n * A n j)) =
        fun i ↦ sA n * (A n i - fpMean (A n)) from funext fun i ↦ by
      change sA n * A n i - fpMean (sA n • A n) = _; rw [fpMean_smul]; ring, fpMaxSq_mul]
    dsimp only [r, sA]; rw [Real.sq_sqrt (Nat.cast_nonneg _), inv_pow, Real.sq_sqrt hVAn.le]
    field_simp [(Nat.cast_pos.mpr hNn).ne', (Nat.cast_pos.mpr (lt_min h1n h0n)).ne', hVAn.ne']
  have hmax_k : ∀ q, (q = q₁ ∨ q = q₀) → ∀ k, Tendsto (fun n ↦ (r n) ^ 2 *
      fpMaxSq (fun i ↦ q n k i - fpMean (q n k)) /
      ((min (n₁ n) (Fintype.card (ι n) - n₁ n) : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
    rintro q (rfl | rfl) (_ | j)
    · exact hmax_none A₁ hmax₁
    · simpa only [r, Real.sq_sqrt (Nat.cast_nonneg _)] using
        tendsto_maxSq_M_x n₁ x M hp₁ hprop hmaxX hnN hle j
    · exact hmax_none A₀ hmax₀
    · simpa only [r, Real.sq_sqrt (Nat.cast_nonneg _)] using
        tendsto_maxSq_M_x n₁ x M hp₁ hprop hmaxX hnN hle j
  have hclt := tendstoInDistribution_multivariate_diffInMeans_creSubsetMeasure n₁ q₁ q₀ r
    (truncBlockCovMatrix r₀) hn₁ hn₀ hle (hN_pos.mono fun _ _ ↦ Real.sqrt_pos.mpr (by positivity))
    (tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ hcov_entry a b)
    (hmax_k q₁ (Or.inl rfl)) (hmax_k q₀ (Or.inr rfl))
  refine ⟨fun _ ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id,
    hclt.tendsto.congr' (hN_pos.mono fun n hNn ↦ Subtype.ext ?_)⟩
  have hm0 := fpMean_adjPot_sub_eq_zero (Y₁ := Y₁ n) (Y₀ := Y₀ n)
    (tauW_pos_of_assumption1 (hA n)).ne'
  refine congrArg ((creSubsetMeasure (ι n) (n₁ n)).map ·) ?_
  ext Z (_ | j)
  · dsimp only [Function.comp_apply, q₁, q₀]
    change r n * (fpDiffInMeans Z (sA n • A₁ n) (sA n • A₀ n) -
        (fpMean (sA n • A₁ n) - fpMean (sA n • A₀ n))) = remJointVec _ _ _ _ _ _ _ _ none
    rw [fpMean_smul, fpMean_smul, diffInMeans_smul, ← mul_sub, ← mul_sub, hm0, sub_zero,
      remJointVec_none]; dsimp only [r, sA, A₁, A₀]
    rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, div_eq_mul_inv]
    field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNn)).ne']
  · simp only [remJointVec_some, q₁, q₀]; rw [sub_self, sub_zero, diffInMeans_M_x, ← mul_assoc,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; congr 1; exact sqrt_card_mul_prop hNn

/-- Convergence of the Mahalanobis rerandomization acceptance probability
`(creSubsetMeasure ...).real (remEvent ...)` to `cdf (chiSquaredMeasure K) a > 0`. -/
theorem tendsto_creSubsetMeasure_remEvent {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) {p₁ a : ℝ}
    {Sxx : Matrix (Fin K) (Fin K) ℝ} (hK : 0 < K) (ha : 0 < a) (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx_pd : Sxx.PosDef) (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real (remEvent (n₁ n) (x n) a))
      atTop (𝓝 (cdf (chiSquaredMeasure K) a)) ∧ 0 < cdf (chiSquaredMeasure K) a := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  let M := invSqrtMatrix hSxx_pd
  have hM_mul := invSqrtMatrix_mul_self hSxx_pd; have hM_inv := invSqrtMatrix_transpose_mul hSxx_pd
  have hM_det := isUnit_det_invSqrtMatrix hSxx_pd
  have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually hnN hle hp₁ hprop
  have hN_pos := hnN.eventually (eventually_ge_atTop 1)
  let cX : ℕ → ℝ := fun n ↦ √(((n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) *
    (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ)))
  let q : ∀ n, Fin K → ι n → ℝ := fun n j i ↦ cX n * (M *ᵥ (x n i).ofLp) j
  let r : ℕ → ℝ := fun n ↦ √(Fintype.card (ι n) : ℝ)
  have hclt := tendstoInDistribution_multivariate_diffInMeans_creSubsetMeasure n₁ q q r
    (1 : Matrix (Fin K) (Fin K) ℝ) hn₁ hn₀ hle
    (hN_pos.mono fun _ _ ↦ Real.sqrt_pos.mpr (by positivity))
    (tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mpr fun l ↦ by
      have hsub := tendsto_neymanCov_M_x n₁ x M hp₁ hprop hSxx_lim hnN hle j l
      rw [hM_mul] at hsub; refine hsub.congr' (hN_pos.mono fun n _ ↦ ?_)
      dsimp only [r, q, cX]
      rw [Matrix.smul_apply, smul_eq_mul, neymanCovMatrix_apply, Real.sq_sqrt (Nat.cast_nonneg _)])
    (fun j ↦ by simpa only [r, Real.sq_sqrt (Nat.cast_nonneg _)] using
      tendsto_maxSq_M_x n₁ x M hp₁ hprop hmaxX hnN hle j)
    (fun j ↦ by simpa only [r, Real.sq_sqrt (Nat.cast_nonneg _)] using
      tendsto_maxSq_M_x n₁ x M hp₁ hprop hmaxX hnN hle j)
  let W : ∀ n, (ι n → Bool) → EuclideanSpace ℝ (Fin K) := fun n Z ↦
    WithLp.toLp 2 (M *ᵥ (√((n₁ n : ℝ) * ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) /
      (Fintype.card (ι n) : ℝ)) • diffInMeansX Z (x n)))
  have hW : TendstoInDistribution W atTop (id : EuclideanSpace ℝ (Fin K) → _)
      (fun n ↦ creSubsetMeasure (ι n) (n₁ n)) (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
    refine ⟨fun _ ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
    have hprob_eq : (⟨(multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) 1).map id,
          (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) =
        ⟨(stdGaussian (EuclideanSpace ℝ (Fin K))).map id,
          (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩ :=
      Subtype.ext (by simp [multivariateGaussian_zero_one])
    rw [← hprob_eq]; refine hclt.tendsto.congr' (hN_pos.mono fun n hNn ↦ Subtype.ext ?_)
    refine congrArg ((creSubsetMeasure (ι n) (n₁ n)).map ·) ?_
    ext Z j; dsimp only [Function.comp_apply, W, q]
    rw [sub_self, sub_zero, diffInMeans_M_x, ← mul_assoc, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul]; congr 1; exact sqrt_card_mul_prop hNn
  let A_fn : ℕ → (Fin K × Fin K → ℝ) := fun n p ↦ ((M⁻¹)ᵀ * (covMatrixX (x n))⁻¹ * M⁻¹) p.1 p.2
  let one_fn : Fin K × Fin K → ℝ := fun p ↦ (1 : Matrix (Fin K) (Fin K) ℝ) p.1 p.2
  let g_maha : EuclideanSpace ℝ (Fin K) × (Fin K × Fin K → ℝ) → ℝ := fun p ↦
    p.1.ofLp ⬝ᵥ (Matrix.of (Function.curry p.2) *ᵥ p.1.ofLp)
  have hmaha_norm : TendstoInDistribution (fun n Z ↦ mahaDist (n₁ n) (x n) Z) atTop
      (fun w : EuclideanSpace ℝ (Fin K) ↦ ‖w‖ ^ 2) (fun n ↦ creSubsetMeasure (ι n) (n₁ n))
      (stdGaussian (EuclideanSpace ℝ (Fin K))) := by
    rw [show (fun n Z ↦ mahaDist (n₁ n) (x n) Z) = fun n Z ↦ g_maha (W n Z, A_fn n) from
        funext fun n ↦ funext fun Z ↦ (mahaDist_eq_whitened (n₁ n) (x n) M hM_det Z).symm,
      show (fun w : EuclideanSpace ℝ (Fin K) ↦ ‖w‖ ^ 2) = fun w ↦ g_maha (w, one_fn) from
        funext fun w ↦ by rw [EuclideanSpace.real_norm_sq_eq]
                          simp [g_maha, one_fn, dotProduct, Matrix.mulVec, Matrix.one_apply, sq]]
    exact hW.continuous_comp_prodMk_of_tendsto_measure_dist_ge (W := fun n _ ↦ A_fn n) (c := one_fn)
      (by simp only [g_maha, dotProduct, Matrix.mulVec, Matrix.of_apply, Function.curry_apply]
          fun_prop)
      (fun _ ↦ aemeasurable_const) fun _ hε ↦ tendsto_measureReal_dist_const_eq_zero
      (tendsto_whitened_inv x M hSxx_pd hSxx_lim hM_det hM_inv) hε
  have hnull :
      NullSingletonClass ((stdGaussian (EuclideanSpace ℝ (Fin K))).map fun w ↦ ‖w‖ ^ 2) := by
    have heq := TauCeti.Probability.stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin K))
    rw [finrank_euclideanSpace_fin] at heq; rw [heq]
    exact nullSingletonClass_chiSquaredMeasure (Nat.cast_pos.mpr hK)
  have hsup := (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    (fun _ ↦ (measurable_of_countable _).aemeasurable) (by fun_prop)).mp hmaha_norm
  have hpt : Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real (remEvent (n₁ n) (x n) a))
      atTop (𝓝 ((stdGaussian (EuclideanSpace ℝ (Fin K))).real (truncNormBall K a))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsup
    rw [Real.norm_eq_abs, remEvent_def, truncNormBall_def]
    exact le_csSup (bddAbove_range_abs_measureReal_le_sub _ _ _ _) ⟨a, rfl⟩
  have hpos : 0 < cdf (chiSquaredMeasure K) a := by
    have he := stdGaussian_truncNormBall_pos hK ha
    rwa [stdGaussian_truncNormBall, ENNReal.ofReal_pos] at he
  exact ⟨by simpa only [stdGaussian_real_truncNormBall] using hpt, hpos⟩

/-- The conditional limit law of `remJointVec` given `∑ j, (w (some j)) ^ 2 ≤ a` is a Borel
probability measure whenever `0 < K` and `0 < a`. -/
theorem isProbabilityMeasure_cond_truncBlockCovMatrix {K : ℕ} {a : ℝ} (hK : 0 < K) (ha : 0 < a)
    {r : EuclideanSpace ℝ (Fin K)} :
    IsProbabilityMeasure ((multivariateGaussian 0 (truncBlockCovMatrix r))[|
      {w | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a}]) := by
  refine cond_isProbabilityMeasure ?_
  by_cases hr : ‖r‖ ^ 2 ≤ 1
  · let π_some : EuclideanSpace ℝ (Option (Fin K)) → EuclideanSpace ℝ (Fin K) :=
      fun w ↦ WithLp.toLp 2 (fun j ↦ w (some j))
    have hpre : {w : EuclideanSpace ℝ (Option (Fin K)) | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a} =
        π_some ⁻¹' truncNormBall K a := by
      ext w; simp [π_some, mem_truncNormBall, EuclideanSpace.real_norm_sq_eq]
    rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_truncNormBall K a),
      map_some_truncBlock hr]; exact (stdGaussian_truncNormBall_pos hK ha).ne'
  · rw [multivariateGaussian_of_not_posSemidef _ fun h ↦
        hr ((posSemidef_truncBlockCovMatrix_iff r).mp h),
      Measure.dirac_apply' _ (isClosed_le (by fun_prop) continuous_const).measurableSet]
    simp [ha.le]

/-- Joint conditional CLT for `remJointVec` under Mahalanobis rerandomization `remMeasure`. -/
theorem tendstoInDistribution_remMeasure_remJointVec {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ∀ n, ι n → ℝ)
    (W₁ W₀ : ∀ n, ι n → Bool) {p₁ s₁ s₀ sd a : ℝ} {Sxx : Matrix (Fin K) (Fin K) ℝ}
    {sx₁ sx₀ : Fin K → ℝ} (M : Matrix (Fin K) (Fin K) ℝ) (hA : ∀ n, Assumption1 (W₁ n) (W₀ n))
    (hK : 0 < K) (ha : 0 < a) (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hs₁ : Tendsto (fun n ↦ fpVar (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₁))
    (hs₀ : Tendsto (fun n ↦ fpVar (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₀))
    (hsd : Tendsto (fun n ↦ let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      fpVar (fun i ↦ adjPot (Y₁ n) (W₁ n) τ i - adjPot (Y₀ n) (W₀ n) τ i)) atTop (𝓝 sd))
    (hSxx_pd : Sxx.PosDef) (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hsx₁ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₁))
    (hsx₀ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₀))
    (hmax₁ : Tendsto (fun n ↦
      let A₁ := adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      fpMaxSq (fun i ↦ A₁ i - fpMean A₁) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0))
    (hmax₀ : Tendsto (fun n ↦
      let A₀ := adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      fpMaxSq (fun i ↦ A₀ i - fpMean A₀) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (hM_mul : M * Sxx * Mᵀ = 1) (hM_inv : Mᵀ * M = Sxx⁻¹)
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ᶠ n in atTop, μ n = remMeasure (n₁ n) (x n) a) :
    have : IsProbabilityMeasure ((multivariateGaussian 0
        (truncBlockCovMatrix (remCrossCorrVec p₁ s₁ s₀ sd M sx₁ sx₀)))[|
        {w | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a}]) :=
      isProbabilityMeasure_cond_truncBlockCovMatrix hK ha
    TendstoInDistribution
      (fun n Z ↦ remJointVec (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) M Z)
      atTop (id : EuclideanSpace ℝ (Option (Fin K)) → EuclideanSpace ℝ (Option (Fin K)))
      μ ((multivariateGaussian 0
        (truncBlockCovMatrix (remCrossCorrVec p₁ s₁ s₀ sd M sx₁ sx₀)))[|
        {w | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a}]) := by
  have : ∀ n, IsProbabilityMeasure (creSubsetMeasure (ι n) (n₁ n)) :=
    fun n ↦ isProbabilityMeasure_creSubsetMeasure (hle n)
  let r₀ := remCrossCorrVec p₁ s₁ s₀ sd M sx₁ sx₀
  have : IsProbabilityMeasure ((multivariateGaussian 0 (truncBlockCovMatrix r₀))[|
      {w | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a}]) :=
    isProbabilityMeasure_cond_truncBlockCovMatrix hK ha
  have hVA_pos := (tendsto_card_mul_popVarA n₁ Y₁ Y₀ W₁ W₀ hp₁ hprop hs₁ hs₀ hsd hnd hnN hle).2
  have hr₀_sq : ‖r₀‖ ^ 2 ≤ 1 := by
    rw [norm_sq_remCrossCorrVec (Sxx := Sxx) (sx₁ := sx₁) (sx₀ := sx₀) hp₁ hVA_pos hM_inv]
    exact (tendsto_popR2A n₁ x Y₁ Y₀ W₁ W₀ hp₁ hprop hs₁ hs₀ hsd hSxx_pd hSxx_lim hsx₁ hsx₀
      hnd hnN hle).2.2
  have hM_det : IsUnit M.det := by
    have h := congrArg Matrix.det hM_mul
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact isUnit_iff_ne_zero.mpr fun hd ↦ by simp [hd] at h
  have hcre_joint := tendstoInDistribution_creSubsetMeasure_remJointVec n₁ x Y₁ Y₀ W₁ W₀ M hA hp₁
    hprop hs₁ hs₀ hsd hSxx_lim hsx₁ hsx₀ hmax₁ hmax₀ hmaxX hnd hnN hle hM_mul
  let A_fn : ℕ → (Fin K × Fin K → ℝ) := fun n p ↦ ((M⁻¹)ᵀ * (covMatrixX (x n))⁻¹ * M⁻¹) p.1 p.2
  let one_fn : Fin K × Fin K → ℝ := fun p ↦ (1 : Matrix (Fin K) (Fin K) ℝ) p.1 p.2
  let Φ : EuclideanSpace ℝ (Option (Fin K)) × (Fin K × Fin K → ℝ) →
      EuclideanSpace ℝ (Option (Fin K)) × ℝ := fun p ↦
    (p.1, (fun j ↦ p.1 (some j)) ⬝ᵥ (Matrix.of (Function.curry p.2) *ᵥ fun j ↦ p.1 (some j)))
  have hΦ_cont : Continuous Φ := by
    simp only [Φ, dotProduct, Matrix.mulVec, Matrix.of_apply, Function.curry_apply]
    fun_prop
  have hprod_clt := hcre_joint.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun n _ ↦ A_fn n) (c := one_fn) hΦ_cont
    (fun _ ↦ aemeasurable_const) fun _ hε ↦ tendsto_measureReal_dist_const_eq_zero
      (tendsto_whitened_inv x M hSxx_pd hSxx_lim hM_det hM_inv) hε
  rw [show (fun n Z ↦ Φ (remJointVec (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) M Z, A_fn n)) =
        fun n Z ↦ (remJointVec (n₁ n) (x n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n) M Z,
          mahaDist (n₁ n) (x n) Z) from funext fun n ↦ funext fun Z ↦
        Prod.ext rfl (mahaDist_eq_whitened (n₁ n) (x n) M hM_det Z),
      show (fun ω' : EuclideanSpace ℝ (Option (Fin K)) ↦ Φ (id ω', one_fn)) =
        fun w ↦ (w, ∑ j : Fin K, (w (some j)) ^ 2) from funext fun w ↦ Prod.ext rfl
          (by simp [Φ, one_fn, dotProduct, Matrix.mulVec, Matrix.one_apply, sq])] at hprod_clt
  let π_some : EuclideanSpace ℝ (Option (Fin K)) → EuclideanSpace ℝ (Fin K) :=
    fun w ↦ WithLp.toLp 2 (fun j ↦ w (some j))
  have hA_pos : 0 < (multivariateGaussian 0 (truncBlockCovMatrix r₀)).real
      ((fun w ↦ ∑ j : Fin K, (w (some j)) ^ 2) ⁻¹' Iic a) := by
    have hpre : (fun w : EuclideanSpace ℝ (Option (Fin K)) ↦ ∑ j : Fin K, (w (some j)) ^ 2) ⁻¹'
        Iic a = π_some ⁻¹' truncNormBall K a := by
      ext w; simp [π_some, mem_truncNormBall, EuclideanSpace.real_norm_sq_eq]
    rw [hpre, Measure.real_def, ← Measure.map_apply (by fun_prop) (measurableSet_truncNormBall K a),
      map_some_truncBlock hr₀_sq, ← Measure.real_def, stdGaussian_real_truncNormBall]
    have he := stdGaussian_truncNormBall_pos hK ha
    rwa [stdGaussian_truncNormBall, ENNReal.ofReal_pos] at he
  have hA_front : (multivariateGaussian 0 (truncBlockCovMatrix r₀))
      ((fun w ↦ ∑ j : Fin K, (w (some j)) ^ 2) ⁻¹' frontier (Iic a)) = 0 := by
    have hpre : (fun w : EuclideanSpace ℝ (Option (Fin K)) ↦ ∑ j : Fin K, (w (some j)) ^ 2) ⁻¹'
        frontier (Iic a) = π_some ⁻¹' ((fun z : EuclideanSpace ℝ (Fin K) ↦ ‖z‖ ^ 2) ⁻¹' {a}) := by
      ext w; simp [π_some, EuclideanSpace.real_norm_sq_eq]
    rw [hpre,
      ← Measure.map_apply (by fun_prop) ((measurableSet_singleton a).preimage (by fun_prop)),
      map_some_truncBlock hr₀_sq, ← Measure.map_apply (by fun_prop) (measurableSet_singleton a),
      show (stdGaussian (EuclideanSpace ℝ (Fin K))).map (fun z ↦ ‖z‖ ^ 2) =
        chiSquaredMeasure K by simp]
    exact chiSquaredMeasure_singleton (Nat.cast_pos.mpr hK) a
  exact tendstoInDistribution_cond_of_tendstoInDistribution_prod_eventually hprod_clt
    measurableSet_Iic hA_pos hA_front (fun _ ↦ (measurable_of_countable _).aemeasurable)
    (hμ.mono fun n hn ↦ by rw [hn, remMeasure_def, remEvent_def]; rfl)

/-- Asymptotic truncated-Gaussian-mixture distribution of `τ̂_A / √𝕍_A` under ReM (Li, Ding,
and Rubin 2018). -/
theorem tendstoInDistribution_remMeasure_tauHatA {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (Y₁ Y₀ : ∀ n, ι n → ℝ)
    (W₁ W₀ : ∀ n, ι n → Bool) {p₁ s₁ s₀ sd a : ℝ} {Sxx : Matrix (Fin K) (Fin K) ℝ}
    {sx₁ sx₀ : Fin K → ℝ} (hA : ∀ n, Assumption1 (W₁ n) (W₀ n)) (hK : 0 < K) (ha : 0 < a)
    (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hs₁ : Tendsto (fun n ↦ fpVar (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₁))
    (hs₀ : Tendsto (fun n ↦ fpVar (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))) atTop (𝓝 s₀))
    (hsd : Tendsto (fun n ↦ let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
      fpVar (fun i ↦ adjPot (Y₁ n) (W₁ n) τ i - adjPot (Y₀ n) (W₀ n) τ i)) atTop (𝓝 sd))
    (hSxx_pd : Sxx.PosDef) (hSxx_lim : Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hsx₁ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₁ n) (W₁ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₁))
    (hsx₀ : Tendsto (fun n ↦ fpCovQX (adjPot (Y₀ n) (W₀ n)
      (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))) (x n)) atTop (𝓝 sx₀))
    (hmax₁ : Tendsto (fun n ↦
      let A₁ := adjPot (Y₁ n) (W₁ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      fpMaxSq (fun i ↦ A₁ i - fpMean A₁) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0))
    (hmax₀ : Tendsto (fun n ↦
      let A₀ := adjPot (Y₀ n) (W₀ n) (complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n))
      fpMaxSq (fun i ↦ A₀ i - fpMean A₀) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 0))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) (hnd : NonDegenerateVarA n₁ Y₁ Y₀ W₁ W₀)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n))
    (μ : ∀ n, Measure (ι n → Bool)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ᶠ n in atTop, μ n = remMeasure (n₁ n) (x n) a) :
    have : IsProbabilityMeasure
        (truncGaussianMixLaw K a (limPopR2A p₁ s₁ s₀ sd Sxx sx₁ sx₀)) :=
      isProbabilityMeasure_truncGaussianMixLaw hK ha _
    TendstoInDistribution (fun n Z ↦
        let τ := complierLATE (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)
        fpDiffInMeans Z (adjPot (Y₁ n) (W₁ n) τ) (adjPot (Y₀ n) (W₀ n) τ) /
          √(popVarA (n₁ n) (Y₁ n) (Y₀ n) (W₁ n) (W₀ n)))
      atTop (id : ℝ → ℝ) μ (truncGaussianMixLaw K a (limPopR2A p₁ s₁ s₀ sd Sxx sx₁ sx₀)) := by
  have : IsProbabilityMeasure (truncGaussianMixLaw K a (limPopR2A p₁ s₁ s₀ sd Sxx sx₁ sx₀)) :=
    isProbabilityMeasure_truncGaussianMixLaw hK ha _
  let M := invSqrtMatrix hSxx_pd
  have : IsProbabilityMeasure ((multivariateGaussian 0
      (truncBlockCovMatrix (remCrossCorrVec p₁ s₁ s₀ sd M sx₁ sx₀)))[|
      {w | ∑ j : Fin K, (w (some j)) ^ 2 ≤ a}]) :=
    isProbabilityMeasure_cond_truncBlockCovMatrix hK ha
  have hVA_pos := (tendsto_card_mul_popVarA n₁ Y₁ Y₀ W₁ W₀ hp₁ hprop hs₁ hs₀ hsd hnd hnN hle).2
  have hR2_mem := (tendsto_popR2A n₁ x Y₁ Y₀ W₁ W₀ hp₁ hprop hs₁ hs₀ hsd hSxx_pd hSxx_lim hsx₁ hsx₀
    hnd hnN hle).2
  have hnorm := norm_sq_remCrossCorrVec (Sxx := Sxx) (sx₁ := sx₁) (sx₀ := sx₀) hp₁ hVA_pos
    (invSqrtMatrix_transpose_mul hSxx_pd)
  have hjoint := (tendstoInDistribution_remMeasure_remJointVec n₁ x Y₁ Y₀ W₁ W₀ M hA hK ha hp₁
    hprop hs₁ hs₀ hsd hSxx_pd hSxx_lim hsx₁ hsx₀ hmax₁ hmax₀ hmaxX hnd hnN hle
    (invSqrtMatrix_mul_self hSxx_pd) (invSqrtMatrix_transpose_mul hSxx_pd) μ hμ).continuous_comp
    (g := fun w : EuclideanSpace ℝ (Option (Fin K)) ↦ w none) (by fun_prop)
  have hlaw := hnorm ▸ map_eval_none_cond_multivariateGaussian_eq_truncGaussianMixLaw hK ha
    (hnorm.symm ▸ hR2_mem.2) (r := remCrossCorrVec p₁ s₁ s₀ sd M sx₁ sx₀)
  refine ⟨hjoint.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hprob_eq : (⟨_, (Measure.isProbabilityMeasure_map_iff hjoint.aemeasurable_limit).mpr
        inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(truncGaussianMixLaw K a (limPopR2A p₁ s₁ s₀ sd Sxx sx₁ sx₀)).map id,
        (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩ :=
    Subtype.ext (hlaw.trans Measure.map_id.symm)
  exact hprob_eq ▸ hjoint.tendsto

end WhiteningAndJointCLT

end Papers.arxiv_2409_13300

end

end
