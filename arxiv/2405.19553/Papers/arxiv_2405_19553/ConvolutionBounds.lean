module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.Probability.LogSobolev.Gaussian
public import Papers.arxiv_2405_19553.GaussianConvolution
public import Papers.arxiv_2405_19553.MainResults
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Convolution Log-Sobolev Subadditivity, TRE TV Bounds, and Initialization Bounds

This module formalizes Sections 3.2.2–3.3 (`main.tex:873–952`) of Holden Lee & Matheau
Santana-Gijzen (`arXiv:2405.19553v1`), establishing subadditivity of log-Sobolev constants under
convolution, total variation convergence bounds for Telescoping Ratio Estimation (TRE), and
warm Gaussian initialization and discretization bounds:

1. **Subadditivity of Log-Sobolev Constants under Convolution (`Lemma \ref{lem:PI}`,
   `main.tex:873–876`)**:
   - `logSobolevInequality_conv`: if Borel probability measures `π₁, π₂` on
     `EuclideanSpace ℝ (Fin d)` satisfy `π₁.LogSobolevInequality C₁` and
     `π₂.LogSobolevInequality C₂` (`0 ≤ C₁, C₂`), then `(π₁ ∗ π₂).LogSobolevInequality (C₁ + C₂)`.
   - `logSobolevInequality_isotropicGaussian_conv`: `C_LSI(ν ∗ N(0, (σ² / β) • 1)) ≤ C + σ² / β`.
2. **Total Variation Bounds for TRE (`Proposition \ref{t:main_example}` & `Remark \ref{r:mu1}`,
   `main.tex:883–922`)**:
   - `probTvDist_tre_gaussian_conv_le`: combines `Proposition \ref{ratio_example}`,
     `mixture_conv_eq_mixtureMeasure`, `Lemma \ref{lem:PI}`, and `Corollary \ref{t:main}` with the
     repaired particle-count constants `32 γ M / (w* ε²)` and `128 γ^{21/4} M^{7/4} / (w*)²`
     (vs `main.tex:889`'s `16`, `35/8`, `15/8`; see `Papers/arxiv_2405_19553/README.md`).
   - `probTvDist_tre_error_separation`: decomposes total TRE TV error into idealized SMC sampling
     error plus learned-ratio approximation error (`\eqref{eq:error_separation_tv}`).
3. **Gaussian Initialization & Discretization (`Section 3.3`, `main.tex:933–946`)**:
   - `klDiv_gaussian_conv_le_second_moment`, `probTvDist_gaussian_conv_init_le`,
     `wassersteinEDist_two_dirac_zero_eq_sqrt_second_moment`: proves
     `KL(N(0, (σ²/β₁) I) ‖ μ_n ∗ N(0, (σ²/β₁) I)) ≤ 𝔼_{μ_n}[‖X‖²] / (2 σ² / β₁)` via Markov-kernel
     convexity of `klDiv` (`klDiv_comp_same_le_lintegral`) and closed-form Gaussian KL, and deduces
     the Pinsker initialization bound
     `probTvDist (N(0, (σ²/β₁) I)) (μ_n ∗ N(0, (σ²/β₁) I)) ≤ √(𝔼_{μ_n}[‖X‖²]) / (σ / √β₁)` where
     `W₂(δ_0, μ_n) = √(𝔼_{μ_n}[‖X‖²])` (noting the omitted square root in the last equality at
     `main.tex:938`; see `Papers/arxiv_2405_19553/Counterexamples.lean`).
   - `probTvDist_lmc_discretization_le`: triangle-inequality split between LMC discretization error
     and continuous Langevin mixing error (`main.tex:944`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set Finset Matrix
open PaperLib.ProbabilityTheory (additiveGaussianKernel additiveGaussianKernel_apply
  bind_additiveGaussianKernel_eq_map_conv)
open scoped ENNReal NNReal BigOperators RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
  Topology

namespace Papers.arxiv_2405_19553

/-! ### 1. Subadditivity of Log-Sobolev Constants under Convolution (`Lemma \ref{lem:PI}`) -/

section ConvolutionLSI

/-- Weighted sum continuous linear map `T_{a, b}(z) = a • z 0 + b • z 1` on the binary Hilbert
product `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d))`. -/
private def weightedSumCLM {d : ℕ} (a b : ℝ) :
    PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  a • (PiLp.proj 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) 0) +
    b • (PiLp.proj 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) 1)

private lemma weightedSumCLM_apply {d : ℕ} (a b : ℝ)
    (z : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d))) :
    weightedSumCLM a b z = a • z 0 + b • z 1 := rfl

private lemma norm_weightedSumCLM_sq_le {d : ℕ} (a b : ℝ) :
    ‖weightedSumCLM (d := d) a b‖ ^ 2 ≤ a ^ 2 + b ^ 2 := by
  have hbound : ‖weightedSumCLM (d := d) a b‖ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z ↦ ?_
    have htri : ‖weightedSumCLM a b z‖ ≤ |a| * ‖z 0‖ + |b| * ‖z 1‖ := by
      rw [weightedSumCLM_apply]
      exact (norm_add_le _ _).trans (by simp [norm_smul])
    have hcs : (|a| * ‖z 0‖ + |b| * ‖z 1‖) ^ 2 ≤
        (a ^ 2 + b ^ 2) * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) := by
      have hdiff : 0 ≤ (|a| * ‖z 1‖ - |b| * ‖z 0‖) ^ 2 := sq_nonneg _
      have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
      have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
      nlinarith
    have hz_norm : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) z, Fin.sum_univ_two]
    rw [hz_norm] at hcs
    have h1 : |a| * ‖z 0‖ + |b| * ‖z 1‖ ≤ Real.sqrt (a ^ 2 + b ^ 2) * ‖z‖ := by
      have hsqrt := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (norm_nonneg z)] at hsqrt
    exact htri.trans h1
  calc ‖weightedSumCLM (d := d) a b‖ ^ 2
      ≤ (Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)

private lemma logSobolevInequality_conv_pos {d : ℕ}
    {π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (h₁ : π₁.LogSobolevInequality C₁) (h₂ : π₂.LogSobolevInequality C₂) :
    (π₁ ∗ π₂).LogSobolevInequality (C₁ + C₂) := by
  let a₁ : ℝ := (Real.sqrt C₁)⁻¹
  let a₂ : ℝ := (Real.sqrt C₂)⁻¹
  let μ₁ : Measure (EuclideanSpace ℝ (Fin d)) := π₁.map (fun x ↦ a₁ • x)
  let μ₂ : Measure (EuclideanSpace ℝ (Fin d)) := π₂.map (fun x ↦ a₂ • x)
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply (measurable_const_smul a₁) MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  have hμ₂_prob : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply (measurable_const_smul a₂) MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
  have hμ₁_lsi : μ₁.LogSobolevInequality (1 : ℝ≥0) := by
    have hs := h₁.map_smul (a := a₁)
    have hc : a₁ ^ 2 * C₁ = 1 := by
      dsimp only [a₁]; rw [inv_pow, Real.sq_sqrt hC₁.le, inv_mul_cancel₀ hC₁.ne']
    rw [hc] at hs; exact hs
  have hμ₂_lsi : μ₂.LogSobolevInequality (1 : ℝ≥0) := by
    have hs := h₂.map_smul (a := a₂)
    have hc : a₂ ^ 2 * C₂ = 1 := by
      dsimp only [a₂]; rw [inv_pow, Real.sq_sqrt hC₂.le, inv_mul_cancel₀ hC₂.ne']
    rw [hc] at hs; exact hs
  let fam : Fin 2 → Measure (EuclideanSpace ℝ (Fin d)) := ![μ₁, μ₂]
  have hfam_prob : ∀ i, IsProbabilityMeasure (fam i) := fun i ↦ by fin_cases i <;> assumption
  have hfam_lsi : ∀ i, (fam i).LogSobolevInequality (1 : ℝ≥0) := fun i ↦ by
    fin_cases i <;> assumption
  let ρ := (Measure.pi fam).map (WithLp.toLp 2)
  have hρ_lsi : ρ.LogSobolevInequality (1 : ℝ≥0) :=
    Measure.LogSobolevInequality.piLp fam 1 hfam_lsi
  let T := weightedSumCLM (d := d) (Real.sqrt C₁) (Real.sqrt C₂)
  have hT_lsi : (ρ.map T).LogSobolevInequality (C₁ + C₂) := by
    have hpush := hρ_lsi.map_continuousLinearMap zero_le_one T
    refine hpush.mono ?_
    have hsq := norm_weightedSumCLM_sq_le (d := d) (Real.sqrt C₁) (Real.sqrt C₂)
    rw [Real.sq_sqrt hC₁.le, Real.sq_sqrt hC₂.le] at hsq
    simpa using hsq
  -- Identify `ρ.map T = π₁ ∗ π₂` via binary product pushforward.
  have hmap_eq : ρ.map T = π₁ ∗ π₂ := by
    have hequiv : (Measure.pi fam).map
        (MeasurableEquiv.piFinTwo (fun _ ↦ EuclideanSpace ℝ (Fin d))) = μ₁.prod μ₂ := by
      simpa [fam] using (measurePreserving_piFinTwo fam).map_eq
    have hρ_prod : ρ.map T =
        (μ₁.prod μ₂).map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.sqrt C₁ • p.1 + Real.sqrt C₂ • p.2) := by
      dsimp only [ρ]
      rw [Measure.map_map T.continuous.measurable (WithLp.measurable_toLp 2 _), ← hequiv,
        Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
      congr 1
    have hμ₁_back : μ₁.map (fun x ↦ Real.sqrt C₁ • x) = π₁ := by
      dsimp only [μ₁]
      rw [Measure.map_map (measurable_const_smul _) (measurable_const_smul _)]
      have hid : ((fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt C₁ • x) ∘
          fun x ↦ a₁ • x) = id := by
        ext x i; simp [a₁, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hC₁).ne']
      rw [hid, Measure.map_id]
    have hμ₂_back : μ₂.map (fun x ↦ Real.sqrt C₂ • x) = π₂ := by
      dsimp only [μ₂]
      rw [Measure.map_map (measurable_const_smul _) (measurable_const_smul _)]
      have hid : ((fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt C₂ • x) ∘
          fun x ↦ a₂ • x) = id := by
        ext x i; simp [a₂, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hC₂).ne']
      rw [hid, Measure.map_id]
    have hprod_eq : (μ₁.prod μ₂).map
        (Prod.map (fun x ↦ Real.sqrt C₁ • x) (fun x ↦ Real.sqrt C₂ • x)) = π₁.prod π₂ := by
      rw [← hμ₁_back, ← hμ₂_back]
      exact (Measure.map_prod_map μ₁ μ₂ (measurable_const_smul _) (measurable_const_smul _)).symm
    have hcomp_add : ((μ₁.prod μ₂).map
        (Prod.map (fun x ↦ Real.sqrt C₁ • x) (fun x ↦ Real.sqrt C₂ • x))).map
          (fun p ↦ p.1 + p.2) =
        (μ₁.prod μ₂).map (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Real.sqrt C₁ • p.1 + Real.sqrt C₂ • p.2) := by
      have hadd_m : Measurable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2) := by fun_prop
      rw [Measure.map_map hadd_m
        ((measurable_const_smul _).prodMap (measurable_const_smul _))]
      rfl
    rw [hρ_prod, ← hcomp_add, hprod_eq, Measure.conv]
  rwa [hmap_eq] at hT_lsi

/-- **Subadditivity of Log-Sobolev Constants under Convolution (`Lemma \ref{lem:PI}`,
`main.tex:873–876`; Chafaï 2004, Chewi 2023 Proposition 2.3.7)**:
if Borel probability measures `π₁, π₂` on `EuclideanSpace ℝ (Fin d)` satisfy
`π₁.LogSobolevInequality C₁` and `π₂.LogSobolevInequality C₂` with `0 ≤ C₁` and `0 ≤ C₂`, then
`(π₁ ∗ π₂).LogSobolevInequality (C₁ + C₂)`. -/
theorem logSobolevInequality_conv {d : ℕ}
    {π₁ π₂ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : π₁.LogSobolevInequality C₁) (h₂ : π₂.LogSobolevInequality C₂) :
    (π₁ ∗ π₂).LogSobolevInequality (C₁ + C₂) := by
  rw [Measure.LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  -- Apply the positive-constant theorem to `C₁ + δ > 0` and `C₂ + δ > 0` for arbitrary `δ > 0`,
  -- then let `δ → 0+`.
  have h_eps : ∀ δ > (0 : ℝ),
      (π₁ ∗ π₂).entropy (fun x ↦ f x ^ 2) ≤
        2 * (C₁ + C₂ + 2 * δ) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(π₁ ∗ π₂) := by
    intro δ hδ
    have hpos := logSobolevInequality_conv_pos
      (add_pos_of_nonneg_of_pos hC₁ hδ) (add_pos_of_nonneg_of_pos hC₂ hδ)
      (h₁.mono (by linarith)) (h₂.mono (by linarith))
    have happ := hpos.apply f hf hdf hf2 hf2log
    have hring : C₁ + δ + (C₂ + δ) = C₁ + C₂ + 2 * δ := by ring
    rwa [hring] at happ
  set E : ℝ := ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(π₁ ∗ π₂)
  have hE_nn : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  by_contra hlt
  have hgt : 2 * (C₁ + C₂) * E < (π₁ ∗ π₂).entropy (fun x ↦ f x ^ 2) := lt_of_not_ge hlt
  set gap : ℝ := (π₁ ∗ π₂).entropy (fun x ↦ f x ^ 2) - 2 * (C₁ + C₂) * E
  have hgap : 0 < gap := sub_pos.mpr hgt
  let δ : ℝ := gap / (4 * (E + 1))
  have hδ : 0 < δ := div_pos hgap (by positivity)
  have hle := h_eps δ hδ
  have h4δE : 4 * δ * E < gap := by
    dsimp only [δ]
    have hE1 : 0 < E + 1 := by linarith
    calc 4 * (gap / (4 * (E + 1))) * E
        = gap * (E / (E + 1)) := by field_simp [hE1.ne']
      _ < gap * 1 := mul_lt_mul_of_pos_left ((div_lt_one hE1).mpr (by linarith)) hgap
      _ = gap := mul_one gap
  linarith

/-- Log-Sobolev constant of `ν ∗ N(0, (σ² / β) • 1)` is bounded by `C + σ² / β` whenever `ν`
satisfies `LogSobolevInequality C` (`0 ≤ C`, `0 < β`) (`main.tex:905–910`). -/
theorem logSobolevInequality_isotropicGaussian_conv {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {C β : ℝ} (hC : 0 ≤ C) (σ : ℝ) (hβ : 0 < β)
    (hν : ν.LogSobolevInequality C) :
    (ν ∗ multivariateGaussian 0 ((σ ^ 2 / β) • (1 : Matrix (Fin d) (Fin d) ℝ))).LogSobolevInequality
      (C + σ ^ 2 / β) := by
  have hv_nn : 0 ≤ σ ^ 2 / β := div_nonneg (sq_nonneg σ) hβ.le
  have hpsd : ((σ ^ 2 / β) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hv_nn
  have hgauss := logSobolevInequality_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) hpsd
  have hone_le : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have hid : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
      ext i; simp [Matrix.toEuclideanCLM]
    rw [hid, one_mul]
  have hnorm_le : ‖(σ ^ 2 / β) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ σ ^ 2 / β := by
    rw [norm_smul, Real.norm_of_nonneg hv_nn]
    exact (mul_le_mul_of_nonneg_left hone_le hv_nn).trans_eq (mul_one _)
  exact logSobolevInequality_conv hC hv_nn hν (hgauss.mono hnorm_le)

end ConvolutionLSI

/-! ### 2. Total Variation Bounds for TRE (`Proposition \ref{t:main_example}`, `Remark \ref{r:mu1}`)
-/

section TREBounds

/-- **Total Variation Bound for Telescoping Ratio Estimation (`Proposition \ref{t:main_example}`,
`main.tex:883–912`)**:
for a target mixture `μ_n = mixtureMeasure w ν` on `EuclideanSpace ℝ (Fin d)` (`w_i ≥ wStar > 0`,
`∑ w_i = 1`, each `ν_i` satisfying `LogSobolevInequality Cstar` with `Cstar ≥ 0`), inverse
temperatures `0 < β_0 ≤ ⋯ ≤ β_{steps}` with consecutive ratio bounded by `βRatio ≥ 1`, and noise
scale `σ > 0`:
1. Every convolved component `(ν i) ∗ N(0, (σ² / β k) • 1)` satisfies `LogSobolevInequality` with
   constant `Cstar + σ² / β k`, and
2. Under Langevin / reversible Markov semigroups satisfying the generator soft decomposition and
   Dirichlet-energy comparison `-⟨g, L_{k,i} g⟩ = ∫ ‖fderiv g‖²` (or the resulting entropy-Dirichlet
   LSI bound with constant `Cstar + σ² / β k`), choosing `t_k ≥ 2 * (Cstar + σ² / β k) * γ ^ 7`
   (`γ = βRatio^{d/2}`) and
   `N ≥ (steps + 1) * max (32 γ M / (wStar ε²)) (128 γ^{21/4} M^{7/4} / wStar²)` yields
   `probTvDist μhat_n (μ_n ∗ N(0, (σ² / β_{steps}) • 1)) ≤ ε`. -/
theorem probTvDist_tre_gaussian_conv_le {d M steps N : ℕ} [NeZero N]
    {w : Fin M → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i : Fin M, w i = 1)
    {wStar : ℝ} (hwStar_pos : 0 < wStar) (hw_ge : ∀ i, wStar ≤ w i)
    (ν : Fin M → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (ν i)]
    {Cstar : ℝ} (hCstar_nn : 0 ≤ Cstar) (hν_lsi : ∀ i, (ν i).LogSobolevInequality Cstar)
    {σ : ℝ} (hσ : 0 < σ)
    (β : Fin (steps + 1) → ℝ) (hβ_pos : ∀ k, 0 < β k)
    (hβ_mono : ∀ j : Fin steps, β j.castSucc ≤ β j.succ)
    {βRatio : ℝ} (hβRatio_ge : 1 ≤ βRatio)
    (hβRatio : ∀ j : Fin steps, β j.succ / β j.castSucc ≤ βRatio)
    (S : (k : Fin (steps + 1)) → ReversibleMarkovSemigroup
      (mixtureMeasure w (fun i ↦ (ν i) ∗
        multivariateGaussian 0 ((σ ^ 2 / β k) • (1 : Matrix (Fin d) (Fin d) ℝ)))))
    (Scomp : (k : Fin (steps + 1)) → (i : Fin M) → ReversibleMarkovSemigroup
      ((ν i) ∗ multivariateGaussian 0 ((σ ^ 2 / β k) • (1 : Matrix (Fin d) (Fin d) ℝ))))
    (hsoft : ∀ (k : Fin (steps + 1)) {g : EuclideanSpace ℝ (Fin d) → ℝ}, (S k).InCore g →
      ∫ x, g x * (S k).L g x ∂(mixtureMeasure w (fun i ↦ (ν i) ∗
        multivariateGaussian 0 ((σ ^ 2 / β k) • (1 : Matrix (Fin d) (Fin d) ℝ)))) ≤
        ∑ i : Fin M, w i * ∫ x, g x * (Scomp k i).L g x
          ∂((ν i) ∗ multivariateGaussian 0 ((σ ^ 2 / β k) • (1 : Matrix (Fin d) (Fin d) ℝ))))
    (hcore_le : ∀ (k : Fin (steps + 1)) (i : Fin M) {g : EuclideanSpace ℝ (Fin d) → ℝ},
      (S k).InCore g → (Scomp k i).InCore g)
    (hibp_comp : ∀ (k : Fin (steps + 1)) (i : Fin M) {g : EuclideanSpace ℝ (Fin d) → ℝ},
      ((ν i) ∗ multivariateGaussian 0 ((σ ^ 2 / β k) •
        (1 : Matrix (Fin d) (Fin d) ℝ))).LogSobolevInequality (Cstar + σ ^ 2 / β k) →
      (Scomp k i).InCore g → (∀ x, 0 ≤ g x) →
      ((ν i) ∗ multivariateGaussian 0 ((σ ^ 2 / β k) • (1 : Matrix (Fin d) (Fin d) ℝ))).entropy
        (fun x ↦ g x ^ 2) ≤
        2 * (Cstar + σ ^ 2 / β k) *
          (-∫ x, g x * (Scomp k i).L g x
            ∂((ν i) ∗ multivariateGaussian 0 ((σ ^ 2 / β k) • (1 : Matrix (Fin d) (Fin d) ℝ)))))
    {ε : ℝ} (hε : 0 < ε)
    (t : Fin (steps + 1) → ℝ)
    (ht : ∀ k, 2 * (Cstar + σ ^ 2 / β k) * (βRatio ^ ((d : ℝ) / 2)) ^ 7 ≤ t k)
    (hN_tv : ((steps : ℝ) + 1) *
        (32 * βRatio ^ ((d : ℝ) / 2) * (M : ℝ) / (wStar * ε ^ 2)) ≤ (N : ℝ))
    (hN_stab : ((steps : ℝ) + 1) *
        (128 * (βRatio ^ ((d : ℝ) / 2)) ^ (21 / 4 : ℝ) * (M : ℝ) ^ (7 / 4 : ℝ) /
          wStar ^ 2) ≤ (N : ℝ)) :
    let μ_n := mixtureMeasure w ν
    let gBar : Fin steps → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
      gaussianConvPDF μ_n (σ ^ 2 / β j.succ) x /
        gaussianConvPDF μ_n (σ ^ 2 / β j.castSucc) x
    let P : Fin (steps + 1) → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
      fun k ↦ (S k).P (t k)
    have hμ_prob : IsProbabilityMeasure μ_n :=
      isProbabilityMeasure_mixtureMeasure (fun i ↦ (hw_pos i).le) hw_sum _
    have hnn_gBar : ∀ j x, 0 ≤ gBar j x := fun j x ↦
      div_nonneg (gaussianConvPDF_nonneg μ_n _ x) (gaussianConvPDF_nonneg μ_n _ x)
    have hmeas_gBar : ∀ j, Measurable (gBar j) := fun j ↦
      (measurable_gaussianConvPDF μ_n _).div (measurable_gaussianConvPDF μ_n _)
    have : ∀ k, IsMarkovKernel (P k) := fun k ↦ (S k).isMarkovKernel
      (le_trans (mul_nonneg (mul_nonneg zero_le_two
        (add_nonneg hCstar_nn (div_nonneg (sq_nonneg σ) (hβ_pos k).le)))
        (pow_nonneg (by positivity) 7)) (ht k))
    (∀ k i, ((ν i) ∗ multivariateGaussian 0 ((σ ^ 2 / β k) •
        (1 : Matrix (Fin d) (Fin d) ℝ))).LogSobolevInequality (Cstar + σ ^ 2 / β k)) ∧
      probTvDist
        (smcMarginal (N := N)
          (μ_n ∗ multivariateGaussian 0 ((σ ^ 2 / β 0) • (1 : Matrix (Fin d) (Fin d) ℝ)))
          P hnn_gBar hmeas_gBar)
        (μ_n ∗ multivariateGaussian 0
          ((σ ^ 2 / β ⟨steps, Nat.lt_succ_self steps⟩) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤ ε := by
  dsimp only
  have hconv_lsi : ∀ k i, ((ν i) ∗ multivariateGaussian 0 ((σ ^ 2 / β k) •
      (1 : Matrix (Fin d) (Fin d) ℝ))).LogSobolevInequality (Cstar + σ ^ 2 / β k) :=
    fun k i ↦ logSobolevInequality_isotropicGaussian_conv hCstar_nn σ (hβ_pos k) (hν_lsi i)
  refine ⟨hconv_lsi, ?_⟩
  let μ_n := mixtureMeasure w ν
  have hμ_prob : IsProbabilityMeasure μ_n :=
    isProbabilityMeasure_mixtureMeasure (fun i ↦ (hw_pos i).le) hw_sum _
  let γ : ℝ := βRatio ^ ((d : ℝ) / 2)
  have hγ_ge_one : 1 ≤ γ := Real.one_le_rpow hβRatio_ge (by positivity)
  let gBar : Fin steps → EuclideanSpace ℝ (Fin d) → ℝ := fun j x ↦
    gaussianConvPDF μ_n (σ ^ 2 / β j.succ) x /
      gaussianConvPDF μ_n (σ ^ 2 / β j.castSucc) x
  have hgBar_nn : ∀ j x, 0 ≤ gBar j x := fun j x ↦
    div_nonneg (gaussianConvPDF_nonneg μ_n _ x) (gaussianConvPDF_nonneg μ_n _ x)
  have hgBar_meas : ∀ j, Measurable (gBar j) := fun j ↦
    (measurable_gaussianConvPDF μ_n _).div (measurable_gaussianConvPDF μ_n _)
  have hgBar_le : ∀ j x, gBar j x ≤ γ := fun j x ↦ by
    have hv_prev : 0 < σ ^ 2 / β j.castSucc := div_pos (sq_pos_of_pos hσ) (hβ_pos j.castSucc)
    have hden_pos : 0 < gaussianConvPDF μ_n (σ ^ 2 / β j.castSucc) x :=
      gaussianConvPDF_pos μ_n hv_prev x
    have hrat := gaussianConvPDF_ratio_le μ_n (hβ_pos j.castSucc) (hβ_mono j) hσ x
    have hdiv : gaussianConvPDF μ_n (σ ^ 2 / β j.succ) x /
        gaussianConvPDF μ_n (σ ^ 2 / β j.castSucc) x ≤
        (β j.succ / β j.castSucc) ^ ((d : ℝ) / 2) :=
      (div_le_iff₀ hden_pos).mpr hrat
    exact hdiv.trans (Real.rpow_le_rpow
      (div_pos (hβ_pos j.succ) (hβ_pos j.castSucc)).le (hβRatio j) (by positivity))
  have hgBar_bm : ∀ j, IsBoundedMeasurable (gBar j) := fun j ↦
    ⟨hgBar_meas j, γ, fun x ↦ by
      rw [abs_of_nonneg (hgBar_nn j x)]; exact hgBar_le j x⟩
  have hC_pos : ∀ k, 0 < Cstar + σ ^ 2 / β k := fun k ↦
    add_pos_of_nonneg_of_pos hCstar_nn (div_pos (sq_pos_of_pos hσ) (hβ_pos k))
  let A : SoftMixtureSMCAssumptions (E := EuclideanSpace ℝ (Fin d)) steps :=
    { numComp := fun _ ↦ M
      w := fun _ ↦ w
      w_pos := fun _ i ↦ hw_pos i
      w_sum_one := fun _ ↦ hw_sum
      ν := fun k i ↦ (ν i) ∗
        multivariateGaussian 0 ((σ ^ 2 / β k) • (1 : Matrix (Fin d) (Fin d) ℝ))
      ν_prob := fun _ _ ↦ inferInstance
      gBar := gBar
      gBar_bm := hgBar_bm
      gBar_nn := hgBar_nn
      γ := γ
      γ_ge_one := hγ_ge_one
      gBar_le := hgBar_le
      gBar_rn := fun j h _hh ↦ by
        rw [← mixture_conv_eq_mixtureMeasure, ← mixture_conv_eq_mixtureMeasure]
        exact gaussianConv_rn_eq μ_n
          (div_pos (sq_pos_of_pos hσ) (hβ_pos j.castSucc))
          (div_pos (sq_pos_of_pos hσ) (hβ_pos j.succ)) h
      S := S
      Scomp := Scomp
      core_le := fun k i {g} hg ↦ hcore_le k i hg
      soft_decomp := fun k {g} hg ↦ hsoft k hg
      Cstar := fun k ↦ Cstar + σ ^ 2 / β k
      Cstar_pos := hC_pos
      comp_lsi := fun k i {g} hg hgnn ↦ hibp_comp k i (hconv_lsi k i) hg hgnn }
  have hmain := probTvDist_smcMarginal_le A (fun _ ↦ le_rfl) hwStar_pos hε
    (fun _ i ↦ hw_ge i) t ht hN_tv hN_stab
  have hμ0 : A.μ 0 =
      μ_n ∗ multivariateGaussian 0 ((σ ^ 2 / β 0) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [SoftMixtureSMCAssumptions.μ_def]
    exact (mixture_conv_eq_mixtureMeasure ν _).symm
  have hμ_last : A.μ ⟨steps, Nat.lt_succ_self steps⟩ =
      μ_n ∗ multivariateGaussian 0
        ((σ ^ 2 / β ⟨steps, Nat.lt_succ_self steps⟩) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [SoftMixtureSMCAssumptions.μ_def]
    exact (mixture_conv_eq_mixtureMeasure ν _).symm
  have hP : A.kernelAt t = fun k ↦ (S k).P (t k) := A.kernelAt_def t
  have ht_nn : ∀ k, 0 ≤ t k := fun k ↦
    le_trans (mul_nonneg (mul_nonneg zero_le_two (hC_pos k).le)
      (pow_nonneg (by positivity) 7)) (ht k)
  have hmkA : ∀ k, IsMarkovKernel (A.kernelAt t k) := A.isMarkovKernel_kernelAt ht_nn
  have hmkS : ∀ k, IsMarkovKernel ((S k).P (t k)) := fun k ↦ (S k).isMarkovKernel (ht_nn k)
  have hmarg : @smcMarginal _ _ steps N _ (A.μ 0) (A.kernelAt t) hmkA gBar
      A.gBar_nn (fun j ↦ (A.gBar_bm j).measurable) =
      @smcMarginal _ _ steps N _
        (μ_n ∗ multivariateGaussian 0 ((σ ^ 2 / β 0) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (fun k ↦ (S k).P (t k)) hmkS gBar hgBar_nn hgBar_meas :=
    @smcMarginal_congr _ _ steps N _ _ _ hμ0 _ _ hmkA hmkS hP gBar _ _ _ _
  dsimp only at hmain
  rwa [hmarg, hμ_last] at hmain

/-- **TRE Sampling vs. Learned-Ratio Error Decomposition (`Remark \ref{r:mu1}`,
`\eqref{eq:error_separation_tv}`, `main.tex:914–922`)**:
for any approximate SMC marginal `μhat_approx` (run with NCE-learned ratios `\hat g_{k, k+1}`),
idealized SMC marginal `μhat` (run with exact ratios `\bar g_{k, k+1}`), and target `μ_n`,
`probTvDist μhat_approx μ_n ≤ probTvDist μhat μ_n + probTvDist μhat_approx μhat`. -/
theorem probTvDist_tre_error_separation {E : Type*} [MeasurableSpace E]
    (μhat_approx μhat μ_n : Measure E) [IsFiniteMeasure μhat] :
    probTvDist μhat_approx μ_n ≤ probTvDist μhat μ_n + probTvDist μhat_approx μhat := by
  linarith [probTvDist_triangle μhat_approx μhat μ_n]

end TREBounds

/-! ### 3. Initialization & Discretization Bounds (`Section 3.3`, `main.tex:933–946`) -/

section InitializationAndDiscretization

/-- Exact `2`-Wasserstein distance from the origin Dirac `δ_0` to any Borel probability measure `μ`
on `EuclideanSpace ℝ (Fin d)` with integrable second moment `Integrable (fun x ↦ ‖x‖ ^ 2) μ`:
`(TauCeti.wassersteinEDist 2 (Measure.dirac 0) μ).toReal = √(∫ x, ‖x‖ ^ 2 ∂μ)` (`main.tex:937–940`,
showing that `W₂(δ_0, μ_n) = √(𝔼_{μ_n}[‖X‖²])` rather than `𝔼_{μ_n}[‖X‖²]`). -/
theorem wassersteinEDist_two_dirac_zero_eq_sqrt_second_moment {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x ↦ ‖x‖ ^ 2) μ) :
    (TauCeti.wassersteinEDist 2 (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) μ).toReal =
      Real.sqrt (∫ x, ‖x‖ ^ 2 ∂μ) := by
  have haesm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ edist 0 y) μ :=
    (measurable_edist.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 2 0 μ,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm]
  simp only [ENNReal.toReal_ofNat]
  have hcongr : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖edist 0 y‖ₑ ^ (2 : ℝ)) =
      fun y ↦ ENNReal.ofReal (‖y‖ ^ 2) := by
    ext y
    rw [eNorm_eq_self, edist_dist, dist_zero_left, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg y)]
  have hmom_nn : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hμ (.of_forall fun _ ↦ sq_nonneg _),
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hmom_nn, Real.sqrt_eq_rpow]

/-- **Gaussian Convolution KL Regularization Bound (`Section 3.3 (1b)`, `main.tex:934–941`;
Bobkov–Götze–Tikhonov 2001 Lemma 4.2)**:
for any Borel probability measure `μ_n` on `EuclideanSpace ℝ (Fin d)` with integrable second moment
`Integrable (fun x ↦ ‖x‖ ^ 2) μ_n` and variance `v > 0`,
`klDiv (N(0, v I_d)) (μ_n ∗ N(0, v I_d)) ≤ ENNReal.ofReal ((∫ y, ‖y‖ ^ 2 ∂μ_n) / (2 * v))`. -/
theorem klDiv_gaussian_conv_le_second_moment {d : ℕ}
    (μ_n : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ_n]
    (hμ_int : Integrable (fun x ↦ ‖x‖ ^ 2) μ_n) {v : ℝ} (hv : 0 < v) :
    klDiv (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (μ_n ∗ multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
      ENNReal.ofReal ((∫ y, ‖y‖ ^ 2 ∂μ_n) / (2 * v)) := by
  let Q : Matrix (Fin d) (Fin d) ℝ := v • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hQ : Q.PosDef := Matrix.PosDef.one.smul hv
  let κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    Kernel.const _ (multivariateGaussian 0 Q)
  let η : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    additiveGaussianKernel id measurable_id Q
  have hκ_bind : κ ∘ₘ μ_n = multivariateGaussian 0 Q := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp [κ]
  have hη_bind : η ∘ₘ μ_n = μ_n ∗ multivariateGaussian 0 Q := by
    dsimp only [η]
    rw [bind_additiveGaussianKernel_eq_map_conv, Measure.map_id]
  have hconv_kl := klDiv_comp_same_le_lintegral (μ := μ_n) (κ := κ) (η := η)
  rw [hκ_bind, hη_bind] at hconv_kl
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      klDiv (κ y) (η y) = ENNReal.ofReal (‖y‖ ^ 2 / (2 * v)) := by
    intro y
    dsimp only [κ, η]
    rw [Kernel.const_apply, additiveGaussianKernel_apply, id_eq,
      klDiv_multivariateGaussian_same_cov 0 y hQ, sub_zero]
    dsimp only [Q]
    rw [inv_smul_one_quad hv y]
    congr 1; ring
  simp_rw [hpt] at hconv_kl
  have hint_div : Integrable (fun y ↦ ‖y‖ ^ 2 / (2 * v)) μ_n := hμ_int.div_const (2 * v)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_div
    (.of_forall fun y ↦ div_nonneg (sq_nonneg _) (by positivity)),
    integral_div] at hconv_kl
  exact hconv_kl

/-- **Warm Gaussian Initialization Total Variation Bound (`Section 3.3 (1b)`, `main.tex:935–941`)**:
for any Borel probability measure `μ_n` on `EuclideanSpace ℝ (Fin d)` with integrable second moment,
noise scale `σ > 0`, and initial inverse temperature `β₁ > 0`,
`probTvDist (N(0, (σ² / β₁) I_d)) (μ_n ∗ N(0, (σ² / β₁) I_d)) ≤`
`√(∫ y, ‖y‖ ^ 2 ∂μ_n) / (σ / √β₁)`. -/
theorem probTvDist_gaussian_conv_init_le {d : ℕ}
    (μ_n : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ_n]
    (hμ_int : Integrable (fun x ↦ ‖x‖ ^ 2) μ_n)
    {σ β₁ : ℝ} (hσ : 0 < σ) (hβ₁ : 0 < β₁) :
    probTvDist
        (multivariateGaussian 0 ((σ ^ 2 / β₁) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (μ_n ∗ multivariateGaussian 0 ((σ ^ 2 / β₁) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
      Real.sqrt (∫ y, ‖y‖ ^ 2 ∂μ_n) / (σ / Real.sqrt β₁) := by
  let v : ℝ := σ ^ 2 / β₁
  have hv : 0 < v := div_pos (sq_pos_of_pos hσ) hβ₁
  let γ_v := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (v • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hkl_le := klDiv_gaussian_conv_le_second_moment μ_n hμ_int hv
  have hkl_fin : klDiv γ_v (μ_n ∗ γ_v) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hpinsker := probTvDist_le_sqrt_half_klDiv (μ := γ_v) (ν := μ_n ∗ γ_v) hkl_fin
  have hmom_nn : 0 ≤ ∫ y, ‖y‖ ^ 2 ∂μ_n := integral_nonneg fun _ ↦ sq_nonneg _
  have htoReal : (klDiv γ_v (μ_n ∗ γ_v)).toReal / 2 ≤ (∫ y, ‖y‖ ^ 2 ∂μ_n) / (4 * v) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le
    rw [ENNReal.toReal_ofReal (div_nonneg hmom_nn (by positivity))] at h1
    linarith [div_le_div_of_nonneg_right h1 zero_le_two,
      show ((∫ y, ‖y‖ ^ 2 ∂μ_n) / (2 * v)) / 2 = (∫ y, ‖y‖ ^ 2 ∂μ_n) / (4 * v) by ring]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt_eq : Real.sqrt ((∫ y, ‖y‖ ^ 2 ∂μ_n) / (4 * v)) =
      Real.sqrt (∫ y, ‖y‖ ^ 2 ∂μ_n) / (2 * Real.sqrt v) := by
    rw [Real.sqrt_div hmom_nn, Real.sqrt_mul zero_le_four, hsqrt4]
  have hv_sqrt : Real.sqrt v = σ / Real.sqrt β₁ := by
    dsimp only [v]
    rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hden_pos : 0 < σ / Real.sqrt β₁ := div_pos hσ (Real.sqrt_pos.mpr hβ₁)
  calc probTvDist γ_v (μ_n ∗ γ_v)
      ≤ Real.sqrt ((klDiv γ_v (μ_n ∗ γ_v)).toReal / 2) := hpinsker
    _ ≤ Real.sqrt ((∫ y, ‖y‖ ^ 2 ∂μ_n) / (4 * v)) := Real.sqrt_le_sqrt htoReal
    _ = Real.sqrt (∫ y, ‖y‖ ^ 2 ∂μ_n) / (2 * (σ / Real.sqrt β₁)) := by rw [hsqrt_eq, hv_sqrt]
    _ ≤ Real.sqrt (∫ y, ‖y‖ ^ 2 ∂μ_n) / (σ / Real.sqrt β₁) :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hden_pos (by linarith)

/-- **LMC Discretization vs. Continuous Mixing TV Bound (`Section 3.3 (2)`, `main.tex:943–946`)**:
for any discretized Langevin Monte Carlo law `μLaw`, continuous Langevin law `πLaw`, and stationary
target `πTarget`, `probTvDist μLaw πTarget ≤ probTvDist μLaw πLaw + probTvDist πLaw πTarget`. -/
theorem probTvDist_lmc_discretization_le {E : Type*} [MeasurableSpace E]
    (μLaw πLaw πTarget : Measure E) [IsFiniteMeasure πLaw] :
    probTvDist μLaw πTarget ≤ probTvDist μLaw πLaw + probTvDist πLaw πTarget :=
  probTvDist_triangle μLaw πLaw πTarget

end InitializationAndDiscretization

end Papers.arxiv_2405_19553
