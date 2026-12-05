module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario V. Wüthrich, "Auto-Calibration Tests
   for Discrete Finite Regression Functions", arXiv:2408.05993 (v1),
   https://arxiv.org/abs/2408.05993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05993.AutoCalibration
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Asymptotic Normality of Partition and Random-Walk Auto-Calibration Statistics

Formalizes Section 2 and the Supplementary Proofs/Example of Mario V. Wüthrich, *Auto-Calibration
Tests for Discrete Finite Regression Functions* (`arXiv:2408.05993v1`):
1. **Proposition 2.1 (`Manuscript.tex`, Proposition `\ref{lemma 1}`)**: Under auto-calibration of
   `π` for `(Y, X)` and i.i.d. sampling,
   `√n (S_n^{(1)}, …, S_n^{(K)})^⊤ ⇒ 𝒩(0, diag(p_1 τ_1^2, …, p_K τ_K^2))` as `n → ∞`.
2. **Characteristic-function convergence (`Manuscript.tex`, lines 530–548)**:
   `𝔼[exp(i √n ⟨r, 𝐒_n⟩)] → ∏_{k=1}^K exp(-r_k^2 p_k τ_k^2 / 2)` as `n → ∞`.
3. **Test 1a & Test 1b (`Manuscript.tex`, eqs. (2.3) and (A.2))**: Weak convergence and exact
   product-Gaussian CDF limits `∏_{k=1}^K (2 Φ(s / (√p_k τ_k)) - 1)` and `(2 Φ(s) - 1)^K` for
   `max_k √n |S_n^{(k)}|` and `max_k √n |S_n^{(k)} / (√p_k τ_k)|`.
4. **Corollary 2.2 (`Manuscript.tex`, Corollary `\ref{corollary 2}`)**: Under auto-calibration,
   `√n (T_n^{(1)}, …, T_n^{(K)})^⊤ ⇒ 𝒩(0, (∑_{j ≤ min(k, m)} p_j τ_j^2)_{1 ≤ k, m ≤ K})`.
5. **Gaussian random-walk representation (`Manuscript.tex`, eq. (2.5)), Test 2a (`eq. (2.6)`),
   and mirrored Test 2b (`eq. (A.3)`)**: `Z_k = ∑_{j ≤ k} √p_j τ_j ε_j` and
   `Z̃_k = ∑_{j ≥ k} √p_j τ_j ε_j`, together with supremum weak convergence and sublevel limits.

## Main declarations
- `Papers.arxiv_2408_05993.tendstoInDistribution_sqrt_mul_empScoreVec`
- `Papers.arxiv_2408_05993.tendsto_charFun_sqrt_mul_empScoreVec`
- `Papers.arxiv_2408_05993.tendstoInDistribution_sup_sqrt_mul_empScore`
- `Papers.arxiv_2408_05993.tendsto_measureReal_sup_sqrt_mul_empScore_le`
- `Papers.arxiv_2408_05993.tendstoInDistribution_sup_normalized_empScore`
- `Papers.arxiv_2408_05993.tendsto_measureReal_sup_normalized_empScore_le`
- `Papers.arxiv_2408_05993.ae_forall_mem_range_of_identDistrib`
- `Papers.arxiv_2408_05993.empAggScoreVec_eq_cumSumMatrix_mulVec`,
  `Papers.arxiv_2408_05993.empMirrorScoreVec_eq_mirrorSumMatrix_mulVec`
- `Papers.arxiv_2408_05993.cumSumMatrix_mul_scoreCovMatrix_mul_transpose`,
  `Papers.arxiv_2408_05993.mirrorSumMatrix_mul_scoreCovMatrix_mul_transpose`
- `Papers.arxiv_2408_05993.posSemidef_aggCovMatrix`,
  `Papers.arxiv_2408_05993.posSemidef_mirrorCovMatrix`
- `Papers.arxiv_2408_05993.tendstoInDistribution_sqrt_mul_empAggScoreVec`,
  `Papers.arxiv_2408_05993.tendstoInDistribution_sqrt_mul_empMirrorScoreVec`
- `Papers.arxiv_2408_05993.hasLaw_gaussianRandomWalk`,
  `Papers.arxiv_2408_05993.hasLaw_mirroredGaussianRandomWalk`
- `Papers.arxiv_2408_05993.tendstoInDistribution_sup_sqrt_mul_empAggScore`,
  `Papers.arxiv_2408_05993.tendsto_measureReal_sup_sqrt_mul_empAggScore_le`
- `Papers.arxiv_2408_05993.tendstoInDistribution_sup_sqrt_mul_empMirrorScore`,
  `Papers.arxiv_2408_05993.tendsto_measureReal_sup_sqrt_mul_empMirrorScore_le`

## Source correspondence
- `Manuscript.tex` (`arXiv:2408.05993v1`), Section 2 (lines
  233–325), Supplementary Proofs (lines 527–551), and Supplementary Example (lines 699–740).

## Formalization Notes
- None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_05993

public section

section ScoreCLT

private lemma sqrt_mul_empScoreVec_eq_inv_sqrt_smul_sum {Ω 𝒳 : Type*} {K : ℕ}
    (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ) (levels : Fin K → ℝ) (n : ℕ)
    (ω : Ω) :
    √(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω =
      (√(n : ℝ))⁻¹ •
        ∑ i ∈ Finset.range n, singleScoreVec (Y_seq i) (X_seq i) π levels ω := by
  ext k
  simp only [PiLp.smul_apply, empScoreVec_apply, empScore_def, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, singleScoreVec_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsq : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
      calc
        √(n : ℝ) * (n : ℝ)⁻¹
            = √(n : ℝ) * (√(n : ℝ) * √(n : ℝ))⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = √(n : ℝ) * (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ := by rw [mul_inv, ← mul_assoc]
        _ = (√(n : ℝ))⁻¹ := by
            rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hn_pos), one_mul]
    rw [← mul_assoc, hsq]

/-- **Standard Gaussian product scaling to `𝒩(0, scoreCovMatrix)`**:
if `η ~ ⨂_{k=1}^K 𝒩(0, 1)`, then `(√(p_k τ_k^2) η_k)_{k=1}^K` has law
`multivariateGaussian 0 (scoreCovMatrix P Y X π levels)`. -/
theorem hasLaw_stdGaussian_mul_score {Ω 𝒳 : Type*} [MeasurableSpace Ω] {K : ℕ} {P : Measure Ω}
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (levels : Fin K → ℝ) :
    HasLaw
      (fun η : Fin K → ℝ ↦ WithLp.toLp 2 (fun k ↦
        √(levelProb P X π levels k * condVarLevel P Y X π levels k) * η k))
      (multivariateGaussian 0 (scoreCovMatrix P Y X π levels))
      (Measure.pi (fun _ : Fin K ↦ gaussianReal 0 1)) := by
  let σ : Fin K → ℝ := fun k ↦ √(levelProb P X π levels k * condVarLevel P Y X π levels k)
  let P_std : Measure (Fin K → ℝ) := Measure.pi (fun _ : Fin K ↦ gaussianReal 0 1)
  have : IsProbabilityMeasure P_std := Measure.pi.instIsProbabilityMeasure _
  let Z_std : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K) :=
    fun η ↦ WithLp.toLp 2 (fun k ↦ σ k * η k)
  have hZ_std_meas : Measurable Z_std :=
    (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp
      (Measurable.of_eval fun k ↦ measurable_const.mul (measurable_pi_apply k))
  refine ⟨hZ_std_meas.aemeasurable, ?_⟩
  apply Measure.ext_of_charFun
  ext r
  rw [charFun_multivariateGaussian (posSemidef_scoreCovMatrix P Y X π levels) r,
    charFun_apply, integral_map hZ_std_meas.aemeasurable (by fun_prop)]
  have hprod : (∫ η : Fin K → ℝ,
      Complex.exp ((inner ℝ (Z_std η) r : ℂ) * Complex.I) ∂P_std) =
      ∏ k : Fin K, charFun (gaussianReal 0 1) (r k * σ k) := by
    have h1 : (fun η : Fin K → ℝ ↦ Complex.exp ((inner ℝ (Z_std η) r : ℂ) * Complex.I)) =
        fun η ↦ ∏ k : Fin K, Complex.exp (((r k * σ k) * η k : ℝ) * Complex.I) := by
      ext η
      rw [← Complex.exp_sum, PiLp.inner_apply]
      congr 1
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Z_std, RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    rw [h1]
    dsimp only [P_std]
    rw [integral_fintype_prod_eq_prod
      (fun k (x : ℝ) ↦ Complex.exp (((r k * σ k) * x : ℝ) * Complex.I))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [charFun_apply_real]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    push_cast
    ring_nf
  rw [hprod]
  simp_rw [charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    NNReal.coe_one, Complex.ofReal_one, one_mul, ← Complex.exp_sum]
  congr 1
  rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, scoreCovMatrix_def]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  push_cast
  rw [← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div]
  simp_rw [neg_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hσ_sq : σ k ^ 2 = levelProb P X π levels k * condVarLevel P Y X π levels k :=
    Real.sq_sqrt (mul_nonneg (levelProb_nonneg P X π levels k)
      (condVarLevel_nonneg P Y X π levels k))
  have hσ_sq_c : ((σ k : ℂ)) ^ 2 =
      ((levelProb P X π levels k * condVarLevel P Y X π levels k : ℝ) : ℂ) := by
    exact_mod_cast hσ_sq
  simp only [mul_pow]
  rw [hσ_sq_c]
  push_cast
  ring

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- **Proposition 2.1 (`Manuscript.tex`, Proposition `\ref{lemma 1}`)**:
Under auto-calibration of `π` for `(Y, X)` in the discrete finite partition case with
`Y ∈ L²(P)`, `p_k > 0`, and i.i.d. observations `(Y_i, X_i)` with law `(Y, X)`,
`√n 𝐒_n = √n (S_n^{(1)}, …, S_n^{(K)})^⊤` converges in distribution as `n → ∞` to any Gaussian
random vector `Z` with law `𝒩(0, diag(p_1 τ_1^2, …, p_K τ_K^2))`. -/
theorem tendstoInDistribution_sqrt_mul_empScoreVec {K : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 (scoreCovMatrix P Y X π levels)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω)
      Filter.atTop Z (fun _ ↦ P) P' := by
  let g : ℝ × 𝒳 → EuclideanSpace ℝ (Fin K) :=
    fun p ↦ WithLp.toLp 2 (fun k ↦ if π p.2 = levels k then p.1 - π p.2 else 0)
  have hg_meas : Measurable g := by
    refine (WithLp.measurable_toLp 2 (Fin K → ℝ)).comp (Measurable.of_eval fun k ↦ ?_)
    exact Measurable.ite ((hπ.comp measurable_snd) (measurableSet_singleton _))
      (measurable_fst.sub (hπ.comp measurable_snd)) measurable_const
  let W_seq : ℕ → Ω → EuclideanSpace ℝ (Fin K) :=
    fun i ω ↦ singleScoreVec (Y_seq i) (X_seq i) π levels ω
  have hW_eq_g (i : ℕ) : W_seq i = g ∘ fun ω ↦ (Y_seq i ω, X_seq i ω) := by
    ext ω k
    by_cases h : π (X_seq i ω) = levels k
    · simp [W_seq, g, singleScoreVec_apply, singleScore_def, h]
    · simp [W_seq, g, singleScoreVec_apply, singleScore_def, h]
  have hW0_eq_g : singleScoreVec Y X π levels = g ∘ fun ω ↦ (Y ω, X ω) := by
    ext ω k
    by_cases h : π (X ω) = levels k
    · simp [g, singleScoreVec_apply, singleScore_def, h]
    · simp [g, singleScoreVec_apply, singleScore_def, h]
  have hW0_ident : IdentDistrib (W_seq 0) (singleScoreVec Y X π levels) P P := by
    have h0 := (hident 0).comp hg_meas
    rwa [← hW_eq_g 0, ← hW0_eq_g] at h0
  have hW_indep : iIndepFun W_seq P := by
    have hcomp := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hfun : (fun i ↦ g ∘ fun ω ↦ (Y_seq i ω, X_seq i ω)) = W_seq :=
      funext fun i ↦ (hW_eq_g i).symm
    rwa [hfun] at hcomp
  have hW_ident : ∀ i, IdentDistrib (W_seq i) (W_seq 0) P P := by
    intro i
    have hi : IdentDistrib (W_seq i) (singleScoreVec Y X π levels) P P := by
      have h0 := (hident i).comp hg_meas
      rwa [← hW_eq_g i, ← hW0_eq_g] at h0
    exact hi.trans hW0_ident.symm
  have hW0_Lp : MemLp (W_seq 0) 2 P :=
    hW0_ident.memLp_iff.mpr (memLp_singleScoreVec hY hπ hX levels)
  have hW0_mean : ∫ ω, W_seq 0 ω ∂P = 0 := by
    rw [hW0_ident.integral_eq]
    exact integral_singleScoreVec_eq_zero hY hπ hX hcal levels
  have hW0_cov : TauCeti.covMatrix (P.map (W_seq 0)) = scoreCovMatrix P Y X π levels := by
    rw [hW0_ident.map_eq]
    exact covMatrix_singleScoreVec_eq hY hπ hX hcal hMono hRange hp
  have hZ' : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map (W_seq 0)))) P' := by
    rwa [hW0_cov]
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hW_indep hW_ident hW0_Lp hZ'
  have hpt (n : ℕ) (ω : Ω) :
      √(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω =
        (√(n : ℝ))⁻¹ • (∑ i ∈ Finset.range n, W_seq i ω - (n : ℝ) • ∫ ω', W_seq 0 ω' ∂P) := by
    rw [hW0_mean, smul_zero, sub_zero]
    exact sqrt_mul_empScoreVec_eq_inv_sqrt_smul_sum Y_seq X_seq π levels n ω
  simpa only [hpt] using hclt

/-- **Characteristic-function limit of `√n 𝐒_n`** (`Manuscript.tex`, lines 530–548):
under auto-calibration,
`𝔼[exp(i √n ⟨r, 𝐒_n⟩)] → ∏_{k=1}^K exp(-r_k^2 p_k τ_k^2 / 2)` as `n → ∞`. -/
theorem tendsto_charFun_sqrt_mul_empScoreVec {K : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    (r : EuclideanSpace ℝ (Fin K)) :
    Filter.Tendsto
      (fun n : ℕ ↦ charFun (P.map (fun ω ↦ √(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω)) r)
      Filter.atTop
      (nhds (∏ k : Fin K, Complex.exp (-(r k : ℂ) ^ 2 *
        ((levelProb P X π levels k * condVarLevel P Y X π levels k : ℝ) : ℂ) / 2))) := by
  let μ_lim := multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (scoreCovMatrix P Y X π levels)
  have hclt := tendstoInDistribution_sqrt_mul_empScoreVec (P' := μ_lim) (Z := id)
    hY hπ hX hcal hMono hRange hp hindep hident HasLaw.id
  have hcf := hclt.tendsto_charFun r
  rw [Measure.map_id,
    charFun_multivariateGaussian (posSemidef_scoreCovMatrix P Y X π levels) r] at hcf
  have hlim_eq : Complex.exp ((inner ℝ r (0 : EuclideanSpace ℝ (Fin K)) : ℂ) * Complex.I -
      ((r.ofLp ⬝ᵥ (scoreCovMatrix P Y X π levels).mulVec r.ofLp : ℝ) : ℂ) / 2) =
      ∏ k : Fin K, Complex.exp (-(r k : ℂ) ^ 2 *
        ((levelProb P X π levels k * condVarLevel P Y X π levels k : ℝ) : ℂ) / 2) := by
    rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_sum]
    congr 1
    simp only [scoreCovMatrix_def, Matrix.mulVec_diagonal, dotProduct]
    push_cast
    rw [← neg_div]
    rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rwa [hlim_eq] at hcf

end ScoreCLT

section SupremumHelpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tendstoInDistribution_sup_abs_comp {K : ℕ} [Nonempty (Fin K)]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin K)} {v : ℕ → Fin K → Ω → ℝ}
    (hv : ∀ k n ω, V n ω k = v n k ω) {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hclt : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • V n ω)
      Filter.atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ √(n : ℝ) * |v n k ω|))
      Filter.atTop
      (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ |Z ω' k|))
      (fun _ ↦ P) P' := by
  let g : EuclideanSpace ℝ (Fin K) → ℝ :=
    fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ |z k|)
  have hg_cont : Continuous g :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k).abs
  have hcomp := hclt.continuous_comp hg_cont
  have hpt (n : ℕ) :
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ √(n : ℝ) * |v n k ω|)) =
      g ∘ fun ω ↦ √(n : ℝ) • V n ω := by
    ext ω
    simp only [Function.comp_apply, g, PiLp.smul_apply, smul_eq_mul, abs_mul, hv]
    congr 1; ext k; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpt_lim :
      (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ |Z ω' k|)) = g ∘ Z := rfl
  simpa only [← hpt, ← hpt_lim] using hcomp

private lemma nullSingletonClass_sup_abs_of_hasLaw_multivariateGaussian {K : ℕ}
    [Nonempty (Fin K)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {S : Matrix (Fin K) (Fin K) ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ k : Fin K, 0 < S k k) {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 S) P') :
    NullSingletonClass
      (P'.map (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ |Z ω' k|))) := by
  let M : Ω' → ℝ := fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ |Z ω' k|)
  have hM_meas : AEMeasurable M P' :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k).abs).measurable.comp_aemeasurable
      hZ.aemeasurable
  have hcoord_null (k : Fin K) : NullSingletonClass (P'.map (fun ω' ↦ Z ω' k)) := by
    have hlaw := hasLaw_inner_right_multivariateGaussian hS hZ (EuclideanSpace.single k 1)
    have hcoord_eq :
        (fun ω' ↦ inner ℝ (Z ω') (EuclideanSpace.single k (1 : ℝ))) = fun ω' ↦ Z ω' k := by
      ext ω'; simp [EuclideanSpace.inner_single_right]
    have hquad : (EuclideanSpace.single k (1 : ℝ)).ofLp ⬝ᵥ
        S.mulVec (EuclideanSpace.single k (1 : ℝ)).ofLp = S k k := by
      change (Pi.single k (1 : ℝ)) ⬝ᵥ S.mulVec (Pi.single k (1 : ℝ)) = S k k
      rw [dotProduct_comm, Matrix.mulVec_single_one, dotProduct_single_one, Matrix.col_apply]
    have hnonneg :
        0 ≤ (EuclideanSpace.single k (1 : ℝ)).ofLp ⬝ᵥ
          S.mulVec (EuclideanSpace.single k (1 : ℝ)).ofLp := by
      rw [hquad]; exact (hdiag k).le
    have hv_ne :
        (⟨(EuclideanSpace.single k (1 : ℝ)).ofLp ⬝ᵥ
          S.mulVec (EuclideanSpace.single k (1 : ℝ)).ofLp, hnonneg⟩ : ℝ≥0) ≠ 0 := by
      intro h0
      have hval : (EuclideanSpace.single k (1 : ℝ)).ofLp ⬝ᵥ
          S.mulVec (EuclideanSpace.single k (1 : ℝ)).ofLp = 0 := congrArg Subtype.val h0
      linarith [hquad, hdiag k]
    have hns :
        NullSingletonClass
          (P'.map (fun ω' ↦ inner ℝ (Z ω') (EuclideanSpace.single k (1 : ℝ)))) := by
      rw [hlaw.map_eq]
      exact ProbabilityTheory.nullSingletonClass_gaussianReal hv_ne
    rwa [hcoord_eq] at hns
  refine ⟨fun x ↦ ?_⟩
  rw [Measure.map_apply₀ hM_meas (measurableSet_singleton x).nullMeasurableSet]
  have hsub : M ⁻¹' {x} ⊆ ⋃ k : Fin K, (fun ω' ↦ Z ω' k) ⁻¹' {x, -x} := by
    intro ω' hω'
    change M ω' = x at hω'
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin K ↦ |Z ω' j|)
    rw [Set.mem_iUnion]
    refine ⟨k, ?_⟩
    have habs : |Z ω' k| = x := hk.symm.trans hω'
    rcases (abs_eq (by rw [← habs]; exact abs_nonneg _)).mp habs with hpos | hneg
    · simp [hpos]
    · simp [hneg]
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  have hmeas_k : AEMeasurable (fun ω' ↦ Z ω' k) P' :=
    (PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k).measurable.comp_aemeasurable hZ.aemeasurable
  have : NullSingletonClass (P'.map (fun ω' ↦ Z ω' k)) := hcoord_null k
  have hfin : P'.map (fun ω' ↦ Z ω' k) {x, -x} = 0 :=
    (Set.Finite.insert x (Set.finite_singleton (-x))).measure_zero _
  rw [← Measure.map_apply₀ hmeas_k ((measurableSet_singleton (-x)).insert x).nullMeasurableSet]
  exact hfin

private lemma tendsto_measureReal_le_of_nullSingletonClass {Ω' : Type*} [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {F : ℕ → Ω → ℝ} {L : Ω' → ℝ}
    (hclt : TendstoInDistribution F Filter.atTop L (fun _ ↦ P) P')
    (hnull : NullSingletonClass (P'.map L)) (s : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ P.real {ω | F n ω ≤ s}) Filter.atTop
      (nhds (P'.real {ω' | L ω' ≤ s})) := by
  have hpolya := (MeasureTheory.tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    hclt.forall_aemeasurable hclt.aemeasurable_limit).mp hclt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpolya
  rw [Real.norm_eq_abs]
  exact le_csSup (bddAbove_range_abs_measureReal_le_sub P P' (F n) L) ⟨s, rfl⟩

end SupremumHelpers

section TestOne

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- **Test 1a weak convergence** (`Manuscript.tex`, eq. (2.3)):
`sup_{k} √n |S_n^{(k)}|` converges in distribution to `sup_{k} |Z_k|`. -/
theorem tendstoInDistribution_sup_sqrt_mul_empScore {K : ℕ} [Nonempty (Fin K)] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 (scoreCovMatrix P Y X π levels)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ √(n : ℝ) * |empScore Y_seq X_seq π levels k n ω|))
      Filter.atTop
      (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ |Z ω' k|))
      (fun _ ↦ P) P' :=
  tendstoInDistribution_sup_abs_comp (fun _ _ _ ↦ rfl)
    (tendstoInDistribution_sqrt_mul_empScoreVec hY hπ hX hcal hMono hRange hp hindep hident hZ)

private lemma measureReal_pi_sup_mul_abs_le {K : ℕ} [Nonempty (Fin K)]
    {c : Fin K → ℝ} (hc : ∀ k, 0 < c k) {s : ℝ} (hs : 0 ≤ s) :
    (Measure.pi (fun _ : Fin K ↦ gaussianReal 0 1)).real
      {η : Fin K → ℝ | Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ c k * |η k|) ≤ s} =
      ∏ k : Fin K, (2 * cdf (gaussianReal 0 1) (s / c k) - 1) := by
  have hset :
      {η : Fin K → ℝ | Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ c k * |η k|) ≤ s} =
      Set.univ.pi (fun k : Fin K ↦ Set.Icc (-(s / c k)) (s / c k)) := by
    ext η
    simp only [Set.mem_ofPred_eq, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left,
      Set.mem_univ_pi, Set.mem_Icc]
    refine forall_congr' fun k ↦ ?_
    rw [← abs_le, mul_comm, ← le_div_iff₀ (hc k)]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← measureReal_def, TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
    (l := -(s / c k)) (r := s / c k) (by linarith [div_nonneg hs (hc k).le])
    Set.Ioo_subset_Icc_self le_rfl,
    sub_zero, sub_zero, (by norm_num : √((1 : ℝ≥0) : ℝ) = 1), div_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- **Test 1a asymptotic CDF formula** (`Manuscript.tex`, eq. (2.3)):
under auto-calibration with `p_k > 0` and `τ_k^2 > 0`, for every `s ≥ 0`,
`ℙ[max_{1 ≤ k ≤ K} √n |S_n^{(k)}| ≤ s] → ∏_{k=1}^K (2 Φ(s / (√p_k τ_k)) - 1)`. -/
theorem tendsto_measureReal_sup_sqrt_mul_empScore_le {K : ℕ} [Nonempty (Fin K)]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    (hτ : ∀ k : Fin K, 0 < condVarLevel P Y X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {s : ℝ} (hs : 0 ≤ s) :
    Filter.Tendsto
      (fun n : ℕ ↦ P.real {ω | Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ √(n : ℝ) * |empScore Y_seq X_seq π levels k n ω|) ≤ s})
      Filter.atTop
      (nhds (∏ k : Fin K, (2 * cdf (gaussianReal 0 1)
        (s / (√(levelProb P X π levels k) * √(condVarLevel P Y X π levels k))) - 1))) := by
  let c : Fin K → ℝ := fun k ↦ √(levelProb P X π levels k) * √(condVarLevel P Y X π levels k)
  have hc : ∀ k, 0 < c k := fun k ↦ mul_pos (Real.sqrt_pos.mpr (hp k)) (Real.sqrt_pos.mpr (hτ k))
  let P_std : Measure (Fin K → ℝ) := Measure.pi (fun _ : Fin K ↦ gaussianReal 0 1)
  have hP_std : IsProbabilityMeasure P_std := Measure.pi.instIsProbabilityMeasure _
  let Z_std : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K) := fun η ↦
    WithLp.toLp 2 (fun k ↦ √(levelProb P X π levels k * condVarLevel P Y X π levels k) * η k)
  have hclt := tendstoInDistribution_sup_sqrt_mul_empScore hY hπ hX hcal hMono hRange hp
    hindep hident (hasLaw_stdGaussian_mul_score levels)
  let M : (Fin K → ℝ) → ℝ :=
    fun η ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ c k * |η k|)
  have hM_eq : (fun η : Fin K → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin K ↦ |Z_std η k|)) = M := by
    ext η
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun k ↦ ?_)
    have hσ_eq : √(levelProb P X π levels k * condVarLevel P Y X π levels k) = c k :=
      Real.sqrt_mul (hp k).le _
    simp only [Z_std, hσ_eq, abs_mul, abs_of_pos (hc k)]
  have hnull : NullSingletonClass (P_std.map M) := by
    rw [← hM_eq]
    refine nullSingletonClass_sup_abs_of_hasLaw_multivariateGaussian
      (posSemidef_scoreCovMatrix P Y X π levels) (fun k ↦ ?_)
      (hasLaw_stdGaussian_mul_score levels)
    rw [scoreCovMatrix_def, Matrix.diagonal_apply_eq]
    exact mul_pos (hp k) (hτ k)
  rw [hM_eq] at hclt
  have hle_tend := tendsto_measureReal_le_of_nullSingletonClass hclt hnull s
  rwa [measureReal_pi_sup_mul_abs_le hc hs] at hle_tend

/-- **Test 1b weak convergence** (`Manuscript.tex`, eq. (A.2)):
under auto-calibration, `sup_{k} √n |S_n^{(k)} / (√p_k τ_k)|` converges in distribution to
`sup_{k} |Z_k / (√p_k τ_k)|` (for the limiting CDF formula under `τ_k^2 > 0`, see
`tendsto_measureReal_sup_normalized_empScore_le`). -/
theorem tendstoInDistribution_sup_normalized_empScore {K : ℕ} [Nonempty (Fin K)] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {Z : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 (scoreCovMatrix P Y X π levels)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ √(n : ℝ) *
          |empScore Y_seq X_seq π levels k n ω /
            (√(levelProb P X π levels k) * √(condVarLevel P Y X π levels k))|))
      Filter.atTop
      (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦
          |Z ω' k / (√(levelProb P X π levels k) * √(condVarLevel P Y X π levels k))|))
      (fun _ ↦ P) P' := by
  let g : EuclideanSpace ℝ (Fin K) → ℝ :=
    fun z ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin K ↦ |z k / (√(levelProb P X π levels k) * √(condVarLevel P Y X π levels k))|)
  have hg_cont : Continuous g :=
    Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k).div_const _).abs
  have hclt := (tendstoInDistribution_sqrt_mul_empScoreVec hY hπ hX hcal hMono hRange hp
    hindep hident hZ).continuous_comp hg_cont
  have hpt (n : ℕ) :
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ √(n : ℝ) *
          |empScore Y_seq X_seq π levels k n ω /
            (√(levelProb P X π levels k) * √(condVarLevel P Y X π levels k))|)) =
      g ∘ fun ω ↦ √(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω := by
    ext ω
    simp only [Function.comp_apply, g, PiLp.smul_apply, empScoreVec_apply, smul_eq_mul]
    congr 1; ext k; rw [mul_div_assoc, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hpt_lim :
      (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦
          |Z ω' k / (√(levelProb P X π levels k) * √(condVarLevel P Y X π levels k))|)) =
      g ∘ Z := rfl
  simpa only [← hpt, ← hpt_lim] using hclt

/-- **Test 1b asymptotic CDF formula** (`Manuscript.tex`, eq. (A.2)):
under auto-calibration with `p_k > 0` and `τ_k^2 > 0`, for every `s ≥ 0`,
`ℙ[max_{1 ≤ k ≤ K} √n |S_n^{(k)} / (√p_k τ_k)| ≤ s] → (2 Φ(s) - 1)^K`. -/
theorem tendsto_measureReal_sup_normalized_empScore_le {K : ℕ} [Nonempty (Fin K)]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    (hτ : ∀ k : Fin K, 0 < condVarLevel P Y X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {s : ℝ} (hs : 0 ≤ s) :
    Filter.Tendsto
      (fun n : ℕ ↦ P.real {ω | Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ √(n : ℝ) *
          |empScore Y_seq X_seq π levels k n ω /
            (√(levelProb P X π levels k) * √(condVarLevel P Y X π levels k))|) ≤ s})
      Filter.atTop
      (nhds ((2 * cdf (gaussianReal 0 1) s - 1) ^ K)) := by
  let c : Fin K → ℝ := fun _ ↦ 1
  have hc : ∀ k, 0 < c k := fun _ ↦ zero_lt_one
  let P_std : Measure (Fin K → ℝ) := Measure.pi (fun _ : Fin K ↦ gaussianReal 0 1)
  have hP_std : IsProbabilityMeasure P_std := Measure.pi.instIsProbabilityMeasure _
  let Z_std : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K) := fun η ↦
    WithLp.toLp 2 (fun k ↦ √(levelProb P X π levels k * condVarLevel P Y X π levels k) * η k)
  have hclt := tendstoInDistribution_sup_normalized_empScore hY hπ hX hcal hMono hRange hp
    hindep hident (hasLaw_stdGaussian_mul_score levels)
  let M : (Fin K → ℝ) → ℝ :=
    fun η ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ c k * |η k|)
  have hM_eq : (fun η : Fin K → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦
      |Z_std η k / (√(levelProb P X π levels k) * √(condVarLevel P Y X π levels k))|)) = M := by
    ext η
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun k ↦ ?_)
    have hpos : 0 < √(levelProb P X π levels k) * √(condVarLevel P Y X π levels k) :=
      mul_pos (Real.sqrt_pos.mpr (hp k)) (Real.sqrt_pos.mpr (hτ k))
    have hσ_eq : √(levelProb P X π levels k * condVarLevel P Y X π levels k) =
        √(levelProb P X π levels k) * √(condVarLevel P Y X π levels k) :=
      Real.sqrt_mul (hp k).le _
    simp only [Z_std, c, hσ_eq, mul_div_cancel_left₀ _ hpos.ne', one_mul]
  have hlaw_id : HasLaw (WithLp.toLp 2 : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K))
      (multivariateGaussian 0 (1 : Matrix (Fin K) (Fin K) ℝ)) P_std :=
    ⟨(WithLp.measurable_toLp 2 (Fin K → ℝ)).aemeasurable,
      by rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]⟩
  have hnull : NullSingletonClass (P_std.map M) := by
    have hM1 : (fun η : Fin K → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ |(WithLp.toLp 2 η) k|)) = M := by
      ext η; simp [M, c]
    rw [← hM1]
    exact nullSingletonClass_sup_abs_of_hasLaw_multivariateGaussian Matrix.PosSemidef.one
      (fun k ↦ by simp) hlaw_id
  rw [hM_eq] at hclt
  have hle_tend := tendsto_measureReal_le_of_nullSingletonClass hclt hnull s
  rw [measureReal_pi_sup_mul_abs_le hc hs] at hle_tend
  simpa [c] using hle_tend

end TestOne

section CorollaryTwoAndRandomWalk

variable {Ω 𝒳 : Type*}

/-- If `(Y_i, X_i)` is identically distributed with `(Y, X)` and `π(X) ∈ range levels`
`ℙ`-almost surely, then `∀ i, π(X_i) ∈ range levels` `ℙ`-almost surely. -/
theorem ae_forall_mem_range_of_identDistrib {K : ℕ} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π)
    {levels : Fin K → ℝ} (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, π (X_seq i ω) ∈ Set.range levels := by
  rw [ae_all_iff]
  intro i
  have hid : IdentDistrib (fun ω ↦ π (X_seq i ω)) (fun ω ↦ π (X ω)) P P :=
    (hident i).comp (hπ.comp measurable_snd)
  have hm : MeasurableSet (Set.range levels)ᶜ := (Set.finite_range levels).measurableSet.compl
  rw [ae_iff] at hRange ⊢
  exact (hid.measure_mem_eq hm).trans hRange

private lemma singleScore_sum_filter {K : ℕ} (y x : ℝ) (levels : Fin K → ℝ)
    (hMono : StrictMono levels) (hx : x ∈ Set.range levels) (p : Fin K → Prop)
    [DecidablePred p] (q : ℝ → Prop) [DecidablePred q] (hq : ∀ j : Fin K, p j ↔ q (levels j)) :
    (∑ j ∈ Finset.univ.filter p, if x = levels j then y - x else 0) =
      if q x then y - x else 0 := by
  by_cases hqx : q x
  · simp only [hqx, ↓reduceIte]
    rcases hx with ⟨j₀, hj₀⟩
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hjj₀
      have hne : x ≠ levels j := by
        rw [← hj₀]
        exact fun heq ↦ hjj₀ (hMono.injective heq.symm)
      simp [hne]
    · intro hj₀_mem
      exfalso
      apply hj₀_mem
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j₀, (hq j₀).mpr ?_⟩
      rwa [hj₀]
  · simp only [hqx, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro j hj
    rw [Finset.mem_filter] at hj
    have hne : x ≠ levels j := by
      intro heq
      apply hqx
      rw [heq]
      exact (hq j).mp hj.2
    simp [hne]

/-- Algebraic identity `𝐓_n = L 𝐒_n` relating aggregated and partition score vectors. -/
theorem empAggScoreVec_eq_cumSumMatrix_mulVec {K : ℕ} (Y_seq : ℕ → Ω → ℝ)
    (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ) (levels : Fin K → ℝ) (hMono : StrictMono levels)
    (n : ℕ) (ω : Ω) (hRange : ∀ i, π (X_seq i ω) ∈ Set.range levels) :
    empAggScoreVec Y_seq X_seq π levels n ω =
      (cumSumMatrix K).toEuclideanLin (empScoreVec Y_seq X_seq π levels n ω) := by
  ext k
  simp only [empAggScoreVec_apply, empAggScore_def, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, cumSumMatrix_apply, empScoreVec_apply, empScore_def, ite_mul, one_mul,
    zero_mul, ← Finset.sum_filter]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  classical
  have hsub := singleScore_sum_filter (Y_seq i ω) (π (X_seq i ω)) levels hMono (hRange i)
    (fun j ↦ j ≤ k) (fun x ↦ x ≤ levels k) (fun _ ↦ hMono.le_iff_le.symm)
  simp only [singleScore_def, Set.indicator_apply, mem_subLevelEvent, mem_levelEvent]
  exact hsub.symm

/-- Algebraic identity `T̃_n = U 𝐒_n` relating mirrored aggregated and partition score vectors
(`Manuscript.tex`, eq. (A.3)). -/
theorem empMirrorScoreVec_eq_mirrorSumMatrix_mulVec {K : ℕ} (Y_seq : ℕ → Ω → ℝ)
    (X_seq : ℕ → Ω → 𝒳) (π : 𝒳 → ℝ) (levels : Fin K → ℝ) (hMono : StrictMono levels)
    (n : ℕ) (ω : Ω) (hRange : ∀ i, π (X_seq i ω) ∈ Set.range levels) :
    empMirrorScoreVec Y_seq X_seq π levels n ω =
      (mirrorSumMatrix K).toEuclideanLin (empScoreVec Y_seq X_seq π levels n ω) := by
  ext k
  simp only [empMirrorScoreVec_apply, empMirrorScore_def, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, mirrorSumMatrix_apply, empScoreVec_apply, empScore_def, ite_mul, one_mul,
    zero_mul, ← Finset.sum_filter]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  classical
  have hsup := singleScore_sum_filter (Y_seq i ω) (π (X_seq i ω)) levels hMono (hRange i)
    (fun j ↦ k ≤ j) (fun x ↦ levels k ≤ x) (fun _ ↦ hMono.le_iff_le.symm)
  simp only [singleScore_def, Set.indicator_apply, mem_superLevelEvent, mem_levelEvent]
  exact hsup.symm

private lemma indMatrix_mul_scoreCovMatrix_mul_transpose {K : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) (levels : Fin K → ℝ)
    (M : Matrix (Fin K) (Fin K) ℝ) (p : Fin K → Fin K → Prop) [DecidableRel p]
    (hM : ∀ k j, M k j = if p k j then 1 else 0) (k m : Fin K) :
    (M * scoreCovMatrix P Y X π levels * M.transpose) k m =
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ p k j ∧ p m j),
        levelProb P X π levels j * condVarLevel P Y X π levels j := by
  rw [scoreCovMatrix_def, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, hM, Matrix.transpose_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-- Exact covariance matrix identity `L diag(p_1 τ_1^2, …, p_K τ_K^2) L^⊤ =
(∑_{j ≤ min(k, m)} p_j τ_j^2)_{k, m}` (`Manuscript.tex`, Corollary 2.2). -/
theorem cumSumMatrix_mul_scoreCovMatrix_mul_transpose {K : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) (levels : Fin K → ℝ) :
    cumSumMatrix K * scoreCovMatrix P Y X π levels * (cumSumMatrix K).transpose =
      aggCovMatrix P Y X π levels := by
  ext k m
  rw [aggCovMatrix_apply, indMatrix_mul_scoreCovMatrix_mul_transpose P Y X π levels
    (cumSumMatrix K) (fun k j ↦ j ≤ k) (cumSumMatrix_apply K) k m]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j
  simp [le_min_iff]

/-- Exact mirrored covariance matrix identity `U diag(p_1 τ_1^2, …, p_K τ_K^2) U^⊤ =
(∑_{max(k, m) ≤ j} p_j τ_j^2)_{k, m}` (`Manuscript.tex`, eq. (A.3)). -/
theorem mirrorSumMatrix_mul_scoreCovMatrix_mul_transpose {K : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) (levels : Fin K → ℝ) :
    mirrorSumMatrix K * scoreCovMatrix P Y X π levels * (mirrorSumMatrix K).transpose =
      mirrorCovMatrix P Y X π levels := by
  ext k m
  rw [mirrorCovMatrix_apply, indMatrix_mul_scoreCovMatrix_mul_transpose P Y X π levels
    (mirrorSumMatrix K) (fun k j ↦ k ≤ j) (mirrorSumMatrix_apply K) k m]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j
  simp [max_le_iff]

theorem posSemidef_aggCovMatrix {K : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) (levels : Fin K → ℝ) :
    (aggCovMatrix P Y X π levels).PosSemidef := by
  rw [← cumSumMatrix_mul_scoreCovMatrix_mul_transpose P Y X π levels]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_scoreCovMatrix P Y X π levels).mul_mul_conjTranspose_same (cumSumMatrix K)

theorem posSemidef_mirrorCovMatrix {K : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) (levels : Fin K → ℝ) :
    (mirrorCovMatrix P Y X π levels).PosSemidef := by
  rw [← mirrorSumMatrix_mul_scoreCovMatrix_mul_transpose P Y X π levels]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_scoreCovMatrix P Y X π levels).mul_mul_conjTranspose_same (mirrorSumMatrix K)

private lemma tendstoInDistribution_sqrt_mul_linear_empScoreVec {K : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : MemLp Y 2 P) (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ}
    (hMono : StrictMono levels) (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k) {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    (M S_out : Matrix (Fin K) (Fin K) ℝ)
    (hS : M * scoreCovMatrix P Y X π levels * M.transpose = S_out)
    (V_seq : ℕ → Ω → EuclideanSpace ℝ (Fin K))
    (hV_ae : ∀ n : ℕ, (fun ω ↦ √(n : ℝ) • V_seq n ω) =ᵐ[P]
      (⇑(LinearMap.toContinuousLinearMap M.toEuclideanLin) ∘
        fun ω ↦ √(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω))
    {Z_out : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ_out : HasLaw Z_out (multivariateGaussian 0 S_out) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • V_seq n ω)
      Filter.atTop Z_out (fun _ ↦ P) P' := by
  let μ_S := multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) (scoreCovMatrix P Y X π levels)
  have hclt_S := tendstoInDistribution_sqrt_mul_empScoreVec (P' := μ_S) (Z := id)
    hY hπ hX hcal hMono hRange hp hindep hident HasLaw.id
  let L_clm : EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
    LinearMap.toContinuousLinearMap M.toEuclideanLin
  have hcont := hclt_S.continuous_comp L_clm.continuous
  have hpush_law : μ_S.map (fun z ↦ L_clm z) = multivariateGaussian 0 S_out := by
    have hcomp : (fun z : EuclideanSpace ℝ (Fin K) ↦ L_clm z) =
        fun z ↦ M.toEuclideanLin z + 0 := by ext z k; simp [L_clm]
    rw [hcomp, TauCeti.Probability.map_affine_multivariateGaussian 0
      (posSemidef_scoreCovMatrix P Y X π levels) M 0, map_zero, add_zero, hS]
  refine TendstoInDistribution.of_tendsto_charFun ?_ hZ_out.aemeasurable fun r ↦ ?_
  · intro n
    exact (hcont.forall_aemeasurable n).congr (hV_ae n).symm
  · have hcf := hcont.tendsto_charFun r
    have hseq (n : ℕ) :
        P.map (fun ω ↦ √(n : ℝ) • V_seq n ω) =
          P.map (⇑L_clm ∘ fun ω ↦ √(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω) :=
      Measure.map_congr (hV_ae n)
    simp_rw [hseq]
    rw [hZ_out.map_eq, ← hpush_law]
    simpa only [Function.comp_id] using hcf

/-- **Corollary 2.2 (`Manuscript.tex`, Corollary `\ref{corollary 2}`)**:
Under auto-calibration of `π` for `(Y, X)`,
`√n (T_n^{(1)}, …, T_n^{(K)})^⊤ ⇒ 𝒩(0, (∑_{j ≤ min(k, m)} p_j τ_j^2)_{1 ≤ k, m ≤ K})`
as `n → ∞`. -/
theorem tendstoInDistribution_sqrt_mul_empAggScoreVec {K : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {Z_agg : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ_agg : HasLaw Z_agg (multivariateGaussian 0 (aggCovMatrix P Y X π levels)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • empAggScoreVec Y_seq X_seq π levels n ω)
      Filter.atTop Z_agg (fun _ ↦ P) P' := by
  have h_ae := ae_forall_mem_range_of_identDistrib hπ hRange hident
  refine tendstoInDistribution_sqrt_mul_linear_empScoreVec hY hπ hX hcal hMono hRange hp
    hindep hident (cumSumMatrix K) (aggCovMatrix P Y X π levels)
    (cumSumMatrix_mul_scoreCovMatrix_mul_transpose P Y X π levels)
    (empAggScoreVec Y_seq X_seq π levels) (fun n ↦ ?_) hZ_agg
  filter_upwards [h_ae] with ω hω
  rw [empAggScoreVec_eq_cumSumMatrix_mulVec Y_seq X_seq π levels hMono n ω hω]
  change √(n : ℝ) • LinearMap.toContinuousLinearMap (cumSumMatrix K).toEuclideanLin
      (empScoreVec Y_seq X_seq π levels n ω) =
    LinearMap.toContinuousLinearMap (cumSumMatrix K).toEuclideanLin
      (√(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω)
  exact (map_smul _ _ _).symm

/-- **Mirrored random-walk central limit theorem** (`Manuscript.tex`, eq. (A.3)):
Under auto-calibration of `π` for `(Y, X)`,
`√n (T̃_n^{(1)}, …, T̃_n^{(K)})^⊤ ⇒ 𝒩(0, (∑_{max(k, m) ≤ j} p_j τ_j^2)_{1 ≤ k, m ≤ K})`
as `n → ∞`. -/
theorem tendstoInDistribution_sqrt_mul_empMirrorScoreVec {K : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {Z_mir : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ_mir : HasLaw Z_mir (multivariateGaussian 0 (mirrorCovMatrix P Y X π levels)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • empMirrorScoreVec Y_seq X_seq π levels n ω)
      Filter.atTop Z_mir (fun _ ↦ P) P' := by
  have h_ae := ae_forall_mem_range_of_identDistrib hπ hRange hident
  refine tendstoInDistribution_sqrt_mul_linear_empScoreVec hY hπ hX hcal hMono hRange hp
    hindep hident (mirrorSumMatrix K) (mirrorCovMatrix P Y X π levels)
    (mirrorSumMatrix_mul_scoreCovMatrix_mul_transpose P Y X π levels)
    (empMirrorScoreVec Y_seq X_seq π levels) (fun n ↦ ?_) hZ_mir
  filter_upwards [h_ae] with ω hω
  rw [empMirrorScoreVec_eq_mirrorSumMatrix_mulVec Y_seq X_seq π levels hMono n ω hω]
  change √(n : ℝ) • LinearMap.toContinuousLinearMap (mirrorSumMatrix K).toEuclideanLin
      (empScoreVec Y_seq X_seq π levels n ω) =
    LinearMap.toContinuousLinearMap (mirrorSumMatrix K).toEuclideanLin
      (√(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω)
  exact (map_smul _ _ _).symm

private lemma hasLaw_indMatrix_randomWalk {K : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ) (levels : Fin K → ℝ)
    (M S_out : Matrix (Fin K) (Fin K) ℝ) (p : Fin K → Fin K → Prop) [DecidableRel p]
    (hM : ∀ k j, M k j = if p k j then 1 else 0)
    (hS : M * scoreCovMatrix P Y X π levels * M.transpose = S_out)
    {ε : Fin K → Ω' → ℝ} (hε_indep : iIndepFun ε P')
    (hε_law : ∀ k : Fin K, HasLaw (ε k) (gaussianReal 0 1) P') :
    HasLaw
      (fun ω' ↦ WithLp.toLp 2 (fun k : Fin K ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ p k j),
          √(levelProb P X π levels j * condVarLevel P Y X π levels j) * ε j ω'))
      (multivariateGaussian 0 S_out) P' := by
  let D : Matrix (Fin K) (Fin K) ℝ :=
    M * Matrix.diagonal (fun j ↦ √(levelProb P X π levels j * condVarLevel P Y X π levels j))
  let ε_vec : Ω' → EuclideanSpace ℝ (Fin K) := fun ω' ↦ WithLp.toLp 2 (fun j ↦ ε j ω')
  have hε_aemeas : AEMeasurable (fun ω' j ↦ ε j ω') P' :=
    AEMeasurable.of_eval fun j ↦ (hε_law j).aemeasurable
  have hε_vec_law : HasLaw ε_vec (multivariateGaussian 0 (1 : Matrix (Fin K) (Fin K) ℝ)) P' := by
    have hcomp : ε_vec = (WithLp.toLp 2) ∘ (fun ω' j ↦ ε j ω') := rfl
    refine ⟨(WithLp.measurable_toLp 2 (Fin K → ℝ)).comp_aemeasurable hε_aemeas, ?_⟩
    rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian, hcomp,
      ← AEMeasurable.map_map_of_aemeasurable
        (WithLp.measurable_toLp 2 (Fin K → ℝ)).aemeasurable hε_aemeas]
    congr 1
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hε_law j).aemeasurable)).mp hε_indep]
    have hpi_eq : (fun j ↦ P'.map (ε j)) = fun _ : Fin K ↦ gaussianReal 0 1 :=
      funext fun j ↦ (hε_law j).map_eq
    rw [hpi_eq]
  have hwalk_eq :
      (fun ω' ↦ WithLp.toLp 2 (fun k : Fin K ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ p k j),
          √(levelProb P X π levels j * condVarLevel P Y X π levels j) * ε j ω')) =
      (fun z ↦ D.toEuclideanLin z + 0) ∘ ε_vec := by
    ext ω' k
    simp only [Function.comp_apply, add_zero, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, D,
      Matrix.mul_diagonal, hM, ε_vec, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  rw [hwalk_eq]
  have hcov : D * (1 : Matrix (Fin K) (Fin K) ℝ) * D.transpose = S_out := by
    rw [Matrix.mul_one, ← hS]
    simp only [D, scoreCovMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hdiag :
        (Matrix.diagonal fun j ↦
          √(levelProb P X π levels j * condVarLevel P Y X π levels j) *
            √(levelProb P X π levels j * condVarLevel P Y X π levels j)) =
        Matrix.diagonal fun k ↦ levelProb P X π levels k * condVarLevel P Y X π levels k := by
      congr 1; ext j
      exact Real.mul_self_sqrt (mul_nonneg (levelProb_nonneg P X π levels j)
        (condVarLevel_nonneg P Y X π levels j))
    exact congrArg (fun N ↦ M * (N * M.transpose)) hdiag
  refine ⟨(by fun_prop : Measurable fun z ↦ D.toEuclideanLin z + 0).comp_aemeasurable
      hε_vec_law.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable
      (by fun_prop : Measurable fun z ↦ D.toEuclideanLin z + 0).aemeasurable
      hε_vec_law.aemeasurable,
    hε_vec_law.map_eq,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one D 0,
    map_zero, add_zero, hcov]

/-- **Gaussian random-walk representation** (`Manuscript.tex`, eq. (2.5)):
if `ε_1, …, ε_K` are i.i.d. `𝒩(0, 1)`, then `Z_k = ∑_{j ≤ k} √(p_j τ_j^2) ε_j` has law
`𝒩(0, aggCovMatrix)`. -/
theorem hasLaw_gaussianRandomWalk {K : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) {ε : Fin K → Ω' → ℝ} (hε_indep : iIndepFun ε P')
    (hε_law : ∀ k : Fin K, HasLaw (ε k) (gaussianReal 0 1) P') :
    HasLaw
      (fun ω' ↦ WithLp.toLp 2 (fun k : Fin K ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k),
          √(levelProb P X π levels j * condVarLevel P Y X π levels j) * ε j ω'))
      (multivariateGaussian 0 (aggCovMatrix P Y X π levels)) P' :=
  hasLaw_indMatrix_randomWalk Y X π levels (cumSumMatrix K) (aggCovMatrix P Y X π levels)
    (fun k j ↦ j ≤ k) (cumSumMatrix_apply K)
    (cumSumMatrix_mul_scoreCovMatrix_mul_transpose P Y X π levels) hε_indep hε_law

/-- **Mirrored Gaussian random-walk representation** (`Manuscript.tex`, eq. (A.3)):
if `ε_1, …, ε_K` are i.i.d. `𝒩(0, 1)`, then `Z̃_k = ∑_{j ≥ k} √(p_j τ_j^2) ε_j` has law
`𝒩(0, mirrorCovMatrix)`. -/
theorem hasLaw_mirroredGaussianRandomWalk {K : ℕ} [MeasurableSpace Ω]
    {P : Measure Ω} {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (Y : Ω → ℝ) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) {ε : Fin K → Ω' → ℝ} (hε_indep : iIndepFun ε P')
    (hε_law : ∀ k : Fin K, HasLaw (ε k) (gaussianReal 0 1) P') :
    HasLaw
      (fun ω' ↦ WithLp.toLp 2 (fun k : Fin K ↦
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j),
          √(levelProb P X π levels j * condVarLevel P Y X π levels j) * ε j ω'))
      (multivariateGaussian 0 (mirrorCovMatrix P Y X π levels)) P' :=
  hasLaw_indMatrix_randomWalk Y X π levels (mirrorSumMatrix K) (mirrorCovMatrix P Y X π levels)
    (fun k j ↦ k ≤ j) (mirrorSumMatrix_apply K)
    (mirrorSumMatrix_mul_scoreCovMatrix_mul_transpose P Y X π levels) hε_indep hε_law

/-- **Test 2a weak convergence** (`Manuscript.tex`, eq. (2.6)):
`max_{1 ≤ k ≤ K} √n |T_n^{(k)}|` converges in distribution to `max_{1 ≤ k ≤ K} |Z_k|`,
where `Z` has law `𝒩(0, aggCovMatrix)`. -/
theorem tendstoInDistribution_sup_sqrt_mul_empAggScore {K : ℕ} [Nonempty (Fin K)]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {Z_agg : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ_agg : HasLaw Z_agg (multivariateGaussian 0 (aggCovMatrix P Y X π levels)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ √(n : ℝ) * |empAggScore Y_seq X_seq π levels k n ω|))
      Filter.atTop
      (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ |Z_agg ω' k|))
      (fun _ ↦ P) P' :=
  tendstoInDistribution_sup_abs_comp (fun _ _ _ ↦ rfl)
    (tendstoInDistribution_sqrt_mul_empAggScoreVec hY hπ hX hcal hMono hRange hp
      hindep hident hZ_agg)

/-- **Test 2a sublevel probability convergence** (`Manuscript.tex`, eq. (2.6)):
under auto-calibration with `p_k > 0` and `τ_k^2 > 0`, for every `s : ℝ`,
`ℙ[max_{1 ≤ k ≤ K} √n |T_n^{(k)}| ≤ s] → ℙ'[max_{1 ≤ k ≤ K} |Z_k| ≤ s]`. -/
theorem tendsto_measureReal_sup_sqrt_mul_empAggScore_le {K : ℕ} [Nonempty (Fin K)]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    (hτ : ∀ k : Fin K, 0 < condVarLevel P Y X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {Z_agg : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ_agg : HasLaw Z_agg (multivariateGaussian 0 (aggCovMatrix P Y X π levels)) P')
    (s : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ P.real {ω | Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ √(n : ℝ) * |empAggScore Y_seq X_seq π levels k n ω|) ≤ s})
      Filter.atTop
      (nhds (P'.real {ω' | Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ |Z_agg ω' k|) ≤ s})) := by
  have hclt := tendstoInDistribution_sup_sqrt_mul_empAggScore hY hπ hX hcal hMono hRange hp
    hindep hident hZ_agg
  have hdiag (k : Fin K) : 0 < aggCovMatrix P Y X π levels k k := by
    rw [aggCovMatrix_apply]
    refine lt_of_lt_of_le (mul_pos (hp k) (hτ k)) (Finset.single_le_sum (fun j _ ↦
      mul_nonneg (levelProb_nonneg P X π levels j) (condVarLevel_nonneg P Y X π levels j)) ?_)
    simp
  exact tendsto_measureReal_le_of_nullSingletonClass hclt
    (nullSingletonClass_sup_abs_of_hasLaw_multivariateGaussian
      (posSemidef_aggCovMatrix P Y X π levels) hdiag hZ_agg) s

/-- **Test 2b weak convergence** (`Manuscript.tex`, eq. (A.3)):
`max_{1 ≤ k ≤ K} √n |T̃_n^{(k)}|` converges in distribution to `max_{1 ≤ k ≤ K} |Z̃_k|`,
where `Z̃` has law `𝒩(0, mirrorCovMatrix)`. -/
theorem tendstoInDistribution_sup_sqrt_mul_empMirrorScore {K : ℕ} [Nonempty (Fin K)]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {Z_mir : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ_mir : HasLaw Z_mir (multivariateGaussian 0 (mirrorCovMatrix P Y X π levels)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ √(n : ℝ) * |empMirrorScore Y_seq X_seq π levels k n ω|))
      Filter.atTop
      (fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin K ↦ |Z_mir ω' k|))
      (fun _ ↦ P) P' :=
  tendstoInDistribution_sup_abs_comp (fun _ _ _ ↦ rfl)
    (tendstoInDistribution_sqrt_mul_empMirrorScoreVec hY hπ hX hcal hMono hRange hp
      hindep hident hZ_mir)

/-- **Test 2b sublevel probability convergence** (`Manuscript.tex`, eq. (A.3)):
under auto-calibration with `p_k > 0` and `τ_k^2 > 0`, for every `s : ℝ`,
`ℙ[max_{1 ≤ k ≤ K} √n |T̃_n^{(k)}| ≤ s] → ℙ'[max_{1 ≤ k ≤ K} |Z̃_k| ≤ s]`. -/
theorem tendsto_measureReal_sup_sqrt_mul_empMirrorScore_le {K : ℕ} [Nonempty (Fin K)]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    (hτ : ∀ k : Fin K, 0 < condVarLevel P Y X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {Z_mir : Ω' → EuclideanSpace ℝ (Fin K)}
    (hZ_mir : HasLaw Z_mir (multivariateGaussian 0 (mirrorCovMatrix P Y X π levels)) P')
    (s : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ P.real {ω | Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ √(n : ℝ) * |empMirrorScore Y_seq X_seq π levels k n ω|) ≤ s})
      Filter.atTop
      (nhds (P'.real {ω' | Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ |Z_mir ω' k|) ≤ s})) := by
  have hclt := tendstoInDistribution_sup_sqrt_mul_empMirrorScore hY hπ hX hcal hMono hRange hp
    hindep hident hZ_mir
  have hdiag (k : Fin K) : 0 < mirrorCovMatrix P Y X π levels k k := by
    rw [mirrorCovMatrix_apply]
    refine lt_of_lt_of_le (mul_pos (hp k) (hτ k)) (Finset.single_le_sum (fun j _ ↦
      mul_nonneg (levelProb_nonneg P X π levels j) (condVarLevel_nonneg P Y X π levels j)) ?_)
    simp
  exact tendsto_measureReal_le_of_nullSingletonClass hclt
    (nullSingletonClass_sup_abs_of_hasLaw_multivariateGaussian
      (posSemidef_mirrorCovMatrix P Y X π levels) hdiag hZ_mir) s

end CorollaryTwoAndRandomWalk

end

end Papers.arxiv_2408_05993
