module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Harsha, Jithin Ravi, Tobias Koch, "On
   the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests",
   arXiv:2403.03537, https://arxiv.org/abs/2403.03537, DOI:
   https://doi.org/10.1109/tit.2025.3588194. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.ChiSquared.Quantile
import TauCeti.Probability.Distributions.ChiSquared.Support
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Generalized Chi-Square Distributions, Survival Functions, and Inversion

Defines $\chi^2_{\mathbf{w}, \mathbf{k}}$ and its unit-degree specialization
$\chi^2_{\mathbf{w}, m}$, establishes Gaussian quadratic-form law bridges, atomlessness, strict
monotonicity, and exact two-sided quantile inversion.

## Main declarations

* `Papers.«arxiv-2403.03537».genChiSquaredMeasure`,
  `Papers.«arxiv-2403.03537».genChiSquaredUnitMeasure` (`Definition \ref{genchisrv}`,
  `results.tex:8-14`).
* `Papers.«arxiv-2403.03537».map_sum_mul_sq_pi_gaussianReal`,
  `Papers.«arxiv-2403.03537».map_inner_toEuclideanLin_stdGaussian`,
  `Papers.«arxiv-2403.03537».map_inner_toEuclideanLin_multivariateGaussian_zero`,
  `Papers.«arxiv-2403.03537».map_inner_toEuclideanLin_multivariateGaussian_zero_of_eq`
  (`apdxA_divcon.tex:65-80`).
* `Papers.«arxiv-2403.03537».tailProb`, `Papers.«arxiv-2403.03537».invTailProb`,
  `Papers.«arxiv-2403.03537».genChiSqTail`, `Papers.«arxiv-2403.03537».genChiSqInvTail`,
  `Papers.«arxiv-2403.03537».chiSqTail`, `Papers.«arxiv-2403.03537».chiSqInvTail`,
  `Papers.«arxiv-2403.03537».stdNormalTail`, `Papers.«arxiv-2403.03537».stdNormalInvTail`.
* `Papers.«arxiv-2403.03537».nullSingletonClass_genChiSquaredUnitMeasure`,
  `Papers.«arxiv-2403.03537».genChiSqTail_genChiSqInvTail`,
  `Papers.«arxiv-2403.03537».genChiSqInvTail_genChiSqTail`,
  `Papers.«arxiv-2403.03537».genChiSqTail_const`, `Papers.«arxiv-2403.03537».genChiSqInvTail_const`
  (`results.tex:85, 87`), `Papers.«arxiv-2403.03537».measureReal_sq_ge_sq_gaussianReal`
  (`results.tex:149, 153`, `\eqref{eq:qcomp1}`, `apdx_compchino.tex:3-9`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2403_03537

local instance : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal one_ne_zero
local instance : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
local instance : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure 1) :=
  TauCeti.Probability.nullSingletonClass_chiSquaredMeasure one_pos
local instance (d : ℕ) : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)

@[fun_prop] private lemma measurable_finset_weightedSum {m : ℕ} (s : Finset (Fin m))
    (w : Fin m → ℝ) : Measurable fun u : Fin m → ℝ ↦ ∑ i ∈ s, w i * u i :=
  Finset.measurable_sum s fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
@[fun_prop] private lemma measurable_weightedSum {m : ℕ} (w : Fin m → ℝ) :
    Measurable fun u : Fin m → ℝ ↦ ∑ i : Fin m, w i * u i :=
  measurable_finset_weightedSum Finset.univ w
@[fun_prop] private lemma measurable_weightedSqSum {m : ℕ} (w : Fin m → ℝ) :
    Measurable fun y : Fin m → ℝ ↦ ∑ i : Fin m, w i * (y i) ^ 2 :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul ((measurable_pi_apply i).pow_const 2)

/-! ### Section 1: Generalized chi-square distribution and Gaussian representations -/

/-- The generalized chi-square distribution $\chi^2_{\mathbf{w}, \mathbf{k}}$ on $\mathbb{R}$,
defined as the law of $\sum_{i=1}^m w_i \Upsilon_i$ for independent
$\Upsilon_i \sim \chi^2_{k_i}$. -/
def genChiSquaredMeasure {m : ℕ} (w k : Fin m → ℝ) : Measure ℝ :=
  (Measure.pi fun i : Fin m ↦ TauCeti.Probability.chiSquaredMeasure (k i)).map
    (fun u : Fin m → ℝ ↦ ∑ i : Fin m, w i * u i)
theorem genChiSquaredMeasure_def {m : ℕ} (w k : Fin m → ℝ) :
    genChiSquaredMeasure w k =
      (Measure.pi fun i : Fin m ↦ TauCeti.Probability.chiSquaredMeasure (k i)).map
        (fun u : Fin m → ℝ ↦ ∑ i : Fin m, w i * u i) := by rfl

/-- The unit-degree generalized chi-square distribution $\chi^2_{\mathbf{w}, m}$ on $\mathbb{R}$,
defined as the law of $\sum_{i=1}^m w_i \Upsilon_i$ for independent $\Upsilon_i \sim \chi^2_1$. -/
def genChiSquaredUnitMeasure {m : ℕ} (w : Fin m → ℝ) : Measure ℝ :=
  genChiSquaredMeasure w (fun _ ↦ 1)
theorem genChiSquaredUnitMeasure_def {m : ℕ} (w : Fin m → ℝ) :
    genChiSquaredUnitMeasure w = genChiSquaredMeasure w (fun _ ↦ 1) := by rfl
theorem genChiSquaredUnitMeasure_eq_map {m : ℕ} (w : Fin m → ℝ) :
    genChiSquaredUnitMeasure w =
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1).map
        (fun u : Fin m → ℝ ↦ ∑ i : Fin m, w i * u i) := by rfl

theorem isProbabilityMeasure_genChiSquaredMeasure {m : ℕ} (w : Fin m → ℝ) {k : Fin m → ℝ}
    (hk : ∀ i : Fin m, 0 ≤ k i) : IsProbabilityMeasure (genChiSquaredMeasure w k) := by
  let _ (i : Fin m) : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (k i)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (hk i)
  rw [genChiSquaredMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_weightedSum w).aemeasurable).mpr
    inferInstance
instance instIsProbabilityMeasureGenChiSquaredUnitMeasure {m : ℕ} (w : Fin m → ℝ) :
    IsProbabilityMeasure (genChiSquaredUnitMeasure w) :=
  isProbabilityMeasure_genChiSquaredMeasure w (fun _ ↦ zero_le_one)
theorem isProbabilityMeasure_genChiSquaredUnitMeasure {m : ℕ} (w : Fin m → ℝ) :
    IsProbabilityMeasure (genChiSquaredUnitMeasure w) := inferInstance

@[simp, grind =] theorem genChiSquaredMeasure_zero (w k : Fin 0 → ℝ) :
    genChiSquaredMeasure w k = Measure.dirac 0 := by
  let _ (i : Fin 0) : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (k i)) :=
    Fin.elim0 i
  rw [genChiSquaredMeasure_def]
  have hfun : (fun u : Fin 0 → ℝ ↦ ∑ i : Fin 0, w i * u i) = fun _ ↦ 0 := by funext _; simp
  rw [hfun, Measure.map_const, measure_univ, one_smul]
@[simp, grind =] theorem genChiSquaredUnitMeasure_zero (w : Fin 0 → ℝ) :
    genChiSquaredUnitMeasure w = Measure.dirac 0 :=
  genChiSquaredMeasure_zero w (fun _ ↦ 1)

/-- Weighted sum of squares of $m$ independent standard Gaussian variables has law
`genChiSquaredUnitMeasure w`. -/
theorem map_sum_mul_sq_pi_gaussianReal {m : ℕ} (w : Fin m → ℝ) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map
        (fun y : Fin m → ℝ ↦ ∑ i : Fin m, w i * (y i) ^ 2) =
      genChiSquaredUnitMeasure w := by
  have hpi : (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1) =
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map (fun (y : Fin m → ℝ) i ↦ (y i) ^ 2) := by
    have _ : ∀ _ : Fin m, SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2)) := fun _ ↦ by
      rw [TauCeti.Probability.gaussianReal_map_sq]; infer_instance
    simp only [← TauCeti.Probability.gaussianReal_map_sq]
    exact (Measure.pi_map_pi (μ := fun _ : Fin m ↦ gaussianReal 0 1)
      (f := fun _ (x : ℝ) ↦ x ^ 2) (fun _ ↦ by fun_prop)).symm
  have hmeas_sq : Measurable (fun (y : Fin m → ℝ) i ↦ (y i) ^ 2) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).pow_const 2
  rw [genChiSquaredUnitMeasure_eq_map, hpi, Measure.map_map (measurable_weightedSum w) hmeas_sq]
  rfl

theorem genChiSquaredMeasure_comp_perm {m : ℕ} (w : Fin m → ℝ) {k : Fin m → ℝ}
    (hk : ∀ i : Fin m, 0 ≤ k i) (σ : Equiv.Perm (Fin m)) :
    genChiSquaredMeasure (w ∘ σ) (k ∘ σ) = genChiSquaredMeasure w k := by
  let _ (i : Fin m) : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (k i)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (hk i)
  have hmap := Measure.pi_map_piCongrLeft σ (β := fun _ : Fin m ↦ ℝ)
    (fun i : Fin m ↦ TauCeti.Probability.chiSquaredMeasure (k i))
  rw [genChiSquaredMeasure_def, genChiSquaredMeasure_def, ← hmap,
    Measure.map_map (measurable_weightedSum w) (MeasurableEquiv.measurable _)]
  congr 1; funext u; simp only [Function.comp_apply]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m ↦ ℝ) σ u i]
@[simp, grind =] theorem genChiSquaredUnitMeasure_comp_perm {m : ℕ} (w : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) : genChiSquaredUnitMeasure (w ∘ σ) = genChiSquaredUnitMeasure w :=
  genChiSquaredMeasure_comp_perm w (fun _ ↦ zero_le_one) σ

/-- Equal weights yield $\chi^2_m$ scaled by $\eta$. -/
theorem genChiSquaredUnitMeasure_const {m : ℕ} (η : ℝ) :
    genChiSquaredUnitMeasure (fun _ : Fin m ↦ η) =
      (TauCeti.Probability.chiSquaredMeasure (m : ℝ)).map (η * ·) := by
  rw [← map_sum_mul_sq_pi_gaussianReal]
  have hstd := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin m) 1
  simp only [Fintype.card_fin, NNReal.coe_one, one_mul, Measure.map_id'] at hstd
  have hmeas_sq : Measurable (fun y : Fin m → ℝ ↦ ∑ i : Fin m, (y i) ^ 2) := by
    simpa using measurable_weightedSqSum (fun _ : Fin m ↦ (1 : ℝ))
  rw [← hstd, Measure.map_map (measurable_const_mul η) hmeas_sq]
  congr 1; funext y; simp [Finset.mul_sum]

/-- Quadratic form $x \mapsto \langle x, B x \rangle$ under standard Gaussian on $\mathbb{R}^m$. -/
theorem map_inner_toEuclideanLin_stdGaussian {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).map
        (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪x, B.toEuclideanLin x⟫) =
      genChiSquaredUnitMeasure hB.eigenvalues := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
    Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def]
  simp only [hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
    Real.norm_eq_abs, sq_abs]
  exact map_sum_mul_sq_pi_gaussianReal hB.eigenvalues

/-- Quadratic form $x \mapsto \langle x, \Theta x \rangle$ under $\mathcal{N}(0, S)$ via
$B' = S^{1/2} \Theta S^{1/2}$. -/
theorem map_inner_toEuclideanLin_multivariateGaussian_zero_of_eq {m : ℕ}
    (S Θ : Matrix (Fin m) (Fin m) ℝ) {B' : Matrix (Fin m) (Fin m) ℝ}
    (hB' : B'.IsHermitian) (hB'_eq : B' = CFC.sqrt S * Θ * CFC.sqrt S) :
    (multivariateGaussian 0 S).map
        (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪x, Θ.toEuclideanLin x⟫) =
      genChiSquaredUnitMeasure hB'.eigenvalues := by
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
    Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def]
  simp only [Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin]
  rw [← hB'_eq]
  exact map_inner_toEuclideanLin_stdGaussian hB'

/-- Quadratic form $x \mapsto \langle x, \Theta x \rangle$ under $\mathcal{N}(0, S)$ on
$\mathbb{R}^m$. -/
theorem map_inner_toEuclideanLin_multivariateGaussian_zero {m : ℕ}
    (S : Matrix (Fin m) (Fin m) ℝ) {Θ : Matrix (Fin m) (Fin m) ℝ} (hΘ : Θ.IsHermitian) :
    (multivariateGaussian 0 S).map
        (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪x, Θ.toEuclideanLin x⟫) =
      genChiSquaredUnitMeasure (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ).eigenvalues :=
  map_inner_toEuclideanLin_multivariateGaussian_zero_of_eq S Θ
    (Matrix.isHermitian_sqrt_mul_mul_sqrt S hΘ) rfl

/-! ### Section 2: General survival and inverse survival functions -/

/-- Upper tail (survival) probability $\mu([c, \infty))$ of a measure $\mu$ on $\mathbb{R}$. -/
def tailProb (μ : Measure ℝ) (c : ℝ) : ℝ := μ.real (Ici c)
theorem tailProb_def (μ : Measure ℝ) (c : ℝ) : tailProb μ c = μ.real (Ici c) := by rfl

/-- Inverse upper tail function $\mu.\mathrm{quantile}(1 - \varepsilon)$ on $\mathbb{R}$. -/
def invTailProb (μ : Measure ℝ) (ε : ℝ) : ℝ := μ.quantile (1 - ε)
theorem invTailProb_def (μ : Measure ℝ) (ε : ℝ) : invTailProb μ ε = μ.quantile (1 - ε) := by rfl

@[simp, grind =] theorem tailProb_zero_measure (c : ℝ) : tailProb 0 c = 0 := by simp [tailProb_def]
@[simp, grind =] theorem invTailProb_zero_measure (ε : ℝ) : invTailProb 0 ε = 0 := by
  simp [invTailProb_def]
@[simp, grind =] theorem invTailProb_of_one_le (μ : Measure ℝ) {ε : ℝ} (hε : 1 ≤ ε) :
    invTailProb μ ε = 0 := by rw [invTailProb_def, Measure.quantile_of_nonpos μ (by linarith)]
@[simp, grind =] theorem invTailProb_of_neg (μ : Measure ℝ) {ε : ℝ} (hε : ε < 0) :
    invTailProb μ ε = 0 := by rw [invTailProb_def, Measure.quantile_of_one_lt μ (by linarith)]
theorem tailProb_nonneg (μ : Measure ℝ) (c : ℝ) : 0 ≤ tailProb μ c := measureReal_nonneg
theorem tailProb_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) : tailProb μ c ≤ 1 :=
  measureReal_le_one
theorem antitone_tailProb (μ : Measure ℝ) [IsFiniteMeasure μ] : Antitone (tailProb μ) :=
  fun _ _ hab ↦ measureReal_mono (Ici_subset_Ici.mpr hab)
theorem antitoneOn_invTailProb (μ : Measure ℝ) : AntitoneOn (invTailProb μ) (Ioo 0 1) :=
  fun _ ⟨h₁0, h₁1⟩ _ ⟨h₂0, h₂1⟩ hle ↦ Measure.monotoneOn_quantile μ
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
theorem tailProb_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (c : ℝ) : tailProb μ c = 1 - cdf μ c := by
  rw [tailProb_def, ← measureReal_congr Ioi_ae_eq_Ici, Measure.measureReal_Ioi_eq_one_sub_cdf]
theorem continuous_tailProb_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : Continuous (tailProb μ) := by
  rw [funext (tailProb_eq_one_sub_cdf μ)]
  exact continuous_const.sub (Measure.continuous_cdf_of_noAtoms μ)
theorem invTailProb_le_iff_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {ε c : ℝ} (hε : ε ∈ Ioo 0 1) :
    invTailProb μ ε ≤ c ↔ tailProb μ c ≤ ε := by
  rw [invTailProb_def, Measure.quantile_le_iff μ (by linarith [hε.2]) (by linarith [hε.1]),
    tailProb_eq_one_sub_cdf]
  constructor <;> intro h <;> linarith
theorem lt_invTailProb_iff_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {ε c : ℝ} (hε : ε ∈ Ioo 0 1) :
    c < invTailProb μ ε ↔ ε < tailProb μ c := by
  simpa only [not_le] using (invTailProb_le_iff_of_noAtoms (c := c) μ hε).not
@[simp, grind =] theorem tailProb_invTailProb_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    tailProb μ (invTailProb μ ε) = ε := by
  rw [tailProb_eq_one_sub_cdf, invTailProb_def,
    Measure.cdf_quantile_of_noAtoms μ (by linarith [hε.2]) (by linarith [hε.1]), sub_sub_cancel]
theorem strictAntiOn_invTailProb_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : StrictAntiOn (invTailProb μ) (Ioo 0 1) :=
  fun _ ⟨h₁0, h₁1⟩ _ ⟨h₂0, h₂1⟩ hlt ↦ Measure.strictMonoOn_quantile_of_noAtoms μ
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
theorem invTailProb_lt_invTailProb_iff_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {ε₁ ε₂ : ℝ} (h₁ : ε₁ ∈ Ioo 0 1) (h₂ : ε₂ ∈ Ioo 0 1) :
    invTailProb μ ε₂ < invTailProb μ ε₁ ↔ ε₁ < ε₂ :=
  ⟨fun h ↦ not_le.mp fun hle ↦ h.not_ge (antitoneOn_invTailProb μ h₂ h₁ hle),
    fun h ↦ strictAntiOn_invTailProb_of_noAtoms μ h₁ h₂ h⟩
theorem invTailProb_tailProb (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {c : ℝ}
    (hc : tailProb μ c ∈ Ioo 0 1) : invTailProb μ (tailProb μ c) = c := by
  have hcdf : cdf μ c ∈ Ioo 0 1 := by
    rw [tailProb_eq_one_sub_cdf] at hc; exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
  rw [invTailProb_def, tailProb_eq_one_sub_cdf, sub_sub_cancel]
  exact Measure.quantile_cdf μ hmono hcdf
theorem invTailProb_lt_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) {ε c : ℝ} (hε : ε ∈ Ioo 0 1) :
    invTailProb μ ε < c ↔ tailProb μ c < ε := by
  rw [invTailProb_def, Measure.quantile_lt_iff μ (Measure.continuous_cdf_of_noAtoms μ) hmono
    (by linarith [hε.2]) (by linarith [hε.1]), tailProb_eq_one_sub_cdf]
  constructor <;> intro h <;> linarith
theorem continuousOn_invTailProb (μ : Measure ℝ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) :
    ContinuousOn (invTailProb μ) (Ioo 0 1) :=
  (Measure.continuousOn_quantile μ hmono).comp (by fun_prop : ContinuousOn (fun ε : ℝ ↦ 1 - ε) _)
    fun _ hε ↦ ⟨by linarith [hε.2], by linarith [hε.1]⟩
theorem invTailProb_lt_invTailProb_of_tailProb_lt {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {ε : ℝ} (hε : ε ∈ Ioo 0 1)
    (hlt : tailProb μ (invTailProb μ ε) < tailProb ν (invTailProb μ ε)) :
    invTailProb μ ε < invTailProb ν ε := by
  rw [tailProb_invTailProb_of_noAtoms μ hε] at hlt
  exact (lt_invTailProb_iff_of_noAtoms ν hε).2 hlt

/-! ### Concrete survival and inverse survival specializations -/

/-- Upper tail probability $\mathsf{Q}_{\chi^2_{\mathbf{w}, m}}(c)$ of
`genChiSquaredUnitMeasure w`. -/
def genChiSqTail {m : ℕ} (w : Fin m → ℝ) (c : ℝ) : ℝ := tailProb (genChiSquaredUnitMeasure w) c
theorem genChiSqTail_def {m : ℕ} (w : Fin m → ℝ) (c : ℝ) :
    genChiSqTail w c = tailProb (genChiSquaredUnitMeasure w) c := by rfl

/-- Inverse upper tail function $\mathsf{Q}^{-1}_{\chi^2_{\mathbf{w}, m}}(\varepsilon)$ of
`genChiSquaredUnitMeasure w`. -/
def genChiSqInvTail {m : ℕ} (w : Fin m → ℝ) (ε : ℝ) : ℝ :=
  invTailProb (genChiSquaredUnitMeasure w) ε
theorem genChiSqInvTail_def {m : ℕ} (w : Fin m → ℝ) (ε : ℝ) :
    genChiSqInvTail w ε = invTailProb (genChiSquaredUnitMeasure w) ε := by rfl

/-- Upper tail probability $\mathsf{Q}_{\chi^2_d}(c)$ of the $\chi^2_d$ distribution. -/
def chiSqTail (d : ℕ) (c : ℝ) : ℝ :=
  tailProb (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) c
theorem chiSqTail_def (d : ℕ) (c : ℝ) :
    chiSqTail d c = tailProb (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) c := by rfl

/-- Inverse upper tail function $\mathsf{Q}^{-1}_{\chi^2_d}(\varepsilon)$ of $\chi^2_d$. -/
def chiSqInvTail (d : ℕ) (ε : ℝ) : ℝ :=
  invTailProb (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) ε
theorem chiSqInvTail_def (d : ℕ) (ε : ℝ) :
    chiSqInvTail d ε = invTailProb (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) ε := by rfl

/-- Upper tail probability $\mathsf{Q}_{\mathcal{N}}(c)$ of $\mathcal{N}(0, 1)$. -/
def stdNormalTail (c : ℝ) : ℝ := tailProb (gaussianReal 0 1) c
theorem stdNormalTail_def (c : ℝ) : stdNormalTail c = tailProb (gaussianReal 0 1) c := by rfl

/-- Inverse upper tail function $\mathsf{Q}^{-1}_{\mathcal{N}}(\varepsilon)$ of
$\mathcal{N}(0, 1)$. -/
def stdNormalInvTail (ε : ℝ) : ℝ := invTailProb (gaussianReal 0 1) ε
theorem stdNormalInvTail_def (ε : ℝ) :
    stdNormalInvTail ε = invTailProb (gaussianReal 0 1) ε := by rfl

@[simp, grind =] theorem genChiSqTail_comp_perm {m : ℕ} (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (c : ℝ) : genChiSqTail (w ∘ σ) c = genChiSqTail w c := by
  rw [genChiSqTail_def, genChiSqTail_def, genChiSquaredUnitMeasure_comp_perm]
@[simp, grind =] theorem genChiSqInvTail_comp_perm {m : ℕ} (w : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (ε : ℝ) : genChiSqInvTail (w ∘ σ) ε = genChiSqInvTail w ε := by
  rw [genChiSqInvTail_def, genChiSqInvTail_def, genChiSquaredUnitMeasure_comp_perm]

/-! ### Standard normal tail and inverse tail properties -/

theorem stdNormalTail_eq_one_sub_cdf (c : ℝ) : stdNormalTail c = 1 - cdf (gaussianReal 0 1) c :=
  tailProb_eq_one_sub_cdf (gaussianReal 0 1) c
theorem continuous_stdNormalTail : Continuous stdNormalTail :=
  continuous_tailProb_of_noAtoms (gaussianReal 0 1)
theorem stdNormalTail_neg (c : ℝ) : stdNormalTail (-c) = 1 - stdNormalTail c := by
  rw [stdNormalTail_eq_one_sub_cdf, stdNormalTail_eq_one_sub_cdf,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel]
@[simp, grind =] theorem stdNormalTail_zero : stdNormalTail 0 = 1 / 2 := by
  rw [stdNormalTail_eq_one_sub_cdf, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num
theorem stdNormalTail_pos (c : ℝ) : 0 < stdNormalTail c := by
  rw [stdNormalTail_eq_one_sub_cdf]
  linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero c]
theorem stdNormalTail_lt_one (c : ℝ) : stdNormalTail c < 1 := by
  rw [stdNormalTail_eq_one_sub_cdf]
  linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero c]
theorem stdNormalTail_mem_Ioo (c : ℝ) : stdNormalTail c ∈ Ioo 0 1 :=
  ⟨stdNormalTail_pos c, stdNormalTail_lt_one c⟩
theorem strictAnti_stdNormalTail : StrictAnti stdNormalTail := fun a b hab ↦ by
  rw [stdNormalTail_eq_one_sub_cdf, stdNormalTail_eq_one_sub_cdf]
  linarith [TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hab]

private lemma strictMonoOn_cdf_stdNormal :
    StrictMonoOn (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1) ⁻¹' Ioo 0 1) :=
  (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _

@[simp, grind =] theorem stdNormalTail_stdNormalInvTail {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    stdNormalTail (stdNormalInvTail ε) = ε := tailProb_invTailProb_of_noAtoms (gaussianReal 0 1) hε
@[simp, grind =] theorem stdNormalInvTail_stdNormalTail (c : ℝ) :
    stdNormalInvTail (stdNormalTail c) = c :=
  invTailProb_tailProb (gaussianReal 0 1) strictMonoOn_cdf_stdNormal (stdNormalTail_mem_Ioo c)
@[simp, grind =] theorem stdNormalInvTail_one_half : stdNormalInvTail 2⁻¹ = 0 := by
  simpa only [stdNormalTail_zero, one_div] using stdNormalInvTail_stdNormalTail 0
theorem strictAntiOn_stdNormalInvTail : StrictAntiOn stdNormalInvTail (Ioo 0 1) :=
  strictAntiOn_invTailProb_of_noAtoms (gaussianReal 0 1)
theorem stdNormalInvTail_lt_stdNormalInvTail_iff {ε₁ ε₂ : ℝ}
    (h₁ : ε₁ ∈ Ioo 0 1) (h₂ : ε₂ ∈ Ioo 0 1) :
    stdNormalInvTail ε₂ < stdNormalInvTail ε₁ ↔ ε₁ < ε₂ :=
  invTailProb_lt_invTailProb_iff_of_noAtoms (gaussianReal 0 1) h₁ h₂
theorem continuousOn_stdNormalInvTail : ContinuousOn stdNormalInvTail (Ioo 0 1) :=
  continuousOn_invTailProb (gaussianReal 0 1) strictMonoOn_cdf_stdNormal
theorem stdNormalInvTail_le_iff {ε c : ℝ} (hε : ε ∈ Ioo 0 1) :
    stdNormalInvTail ε ≤ c ↔ stdNormalTail c ≤ ε :=
  invTailProb_le_iff_of_noAtoms (gaussianReal 0 1) hε
theorem stdNormalInvTail_lt_iff {ε c : ℝ} (hε : ε ∈ Ioo 0 1) :
    stdNormalInvTail ε < c ↔ stdNormalTail c < ε :=
  invTailProb_lt_iff (gaussianReal 0 1) strictMonoOn_cdf_stdNormal hε
theorem lt_stdNormalInvTail_iff {ε c : ℝ} (hε : ε ∈ Ioo 0 1) :
    c < stdNormalInvTail ε ↔ ε < stdNormalTail c :=
  lt_invTailProb_iff_of_noAtoms (gaussianReal 0 1) hε

/-- For $d \ge 0$ and $Y \sim \mathcal{N}(0, 1)$,
$\mathbb{P}(Y^2 \ge d^2) = 2\,\mathsf{Q}_{\mathcal{N}}(d)$. -/
theorem measureReal_sq_ge_sq_gaussianReal {d : ℝ} (hd : 0 ≤ d) :
    (gaussianReal 0 1).real {y : ℝ | y ^ 2 ≥ d ^ 2} = 2 * stdNormalTail d := by
  rcases hd.eq_or_lt' with rfl | hd_pos
  · have huniv : {y : ℝ | y ^ 2 ≥ (0 : ℝ) ^ 2} = univ :=
      eq_univ_of_forall fun y ↦ by simpa using sq_nonneg y
    rw [huniv, probReal_univ, stdNormalTail_zero]; norm_num
  have hset : {y : ℝ | y ^ 2 ≥ d ^ 2} = Iic (-d) ∪ Ici d := by
    ext y; simp only [ge_iff_le, mem_ofPred_eq, mem_union, mem_Iic, mem_Ici]
    rw [sq_le_sq, abs_of_pos hd_pos, le_abs]
    exact ⟨fun h ↦ h.elim Or.inr fun h' ↦ Or.inl (by linarith),
      fun h ↦ h.elim (fun h' ↦ Or.inr (by linarith)) Or.inl⟩
  have hdisj : Disjoint (Iic (-d)) (Ici d) :=
    Set.disjoint_left.mpr fun _ hy1 hy2 ↦ by linarith [mem_Iic.mp hy1, mem_Ici.mp hy2]
  rw [hset, measureReal_union hdisj measurableSet_Ici, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← tailProb_def, ← stdNormalTail_def,
    stdNormalTail_eq_one_sub_cdf]
  ring

/-! ### Standard chi-square tail and inverse tail properties -/

private lemma chiSquaredMeasure_Ioo_pos {k l r : ℝ} (hk : 0 < k) (hl : 0 ≤ l) (hlr : l < r) :
    0 < TauCeti.Probability.chiSquaredMeasure k (Ioo l r) := by
  have hmid : (l + r) / 2 ∈ (TauCeti.Probability.chiSquaredMeasure k).support := by
    rw [TauCeti.Probability.support_chiSquaredMeasure, ite_eq_right hk.ne', ite_eq_left hk]
    exact mem_Ici.mpr (by linarith)
  exact (Measure.mem_support_iff_forall _).mp hmid (Ioo l r)
    (Ioo_mem_nhds (by linarith) (by linarith))

@[simp, grind =]
theorem chiSqTail_of_nonpos (d : ℕ) {c : ℝ} (hc : c ≤ 0) : chiSqTail d c = 1 := by
  rw [chiSqTail_def, tailProb_def]
  have hae : (Ici c : Set ℝ) =ᵐ[TauCeti.Probability.chiSquaredMeasure (d : ℝ)] univ :=
    Filter.eventuallyEqSet_univ.mpr
      ((TauCeti.Probability.ae_nonneg_chiSquaredMeasure (d : ℝ)).mono fun _ hx ↦ hc.trans hx)
  rw [measureReal_congr hae, probReal_univ]

private lemma nullSingletonClass_chiSqNat {d : ℕ} (hd : 0 < d) :
    NullSingletonClass (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
  TauCeti.Probability.nullSingletonClass_chiSquaredMeasure (Nat.cast_pos.mpr hd)

section ChiSqProps

variable {d : ℕ}

theorem chiSqTail_eq_one_sub_cdf (hd : 0 < d) (c : ℝ) :
    chiSqTail d c = 1 - cdf (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) c :=
  @tailProb_eq_one_sub_cdf _ _ (nullSingletonClass_chiSqNat hd) c
theorem continuous_chiSqTail (hd : 0 < d) : Continuous (chiSqTail d) :=
  @continuous_tailProb_of_noAtoms _ _ (nullSingletonClass_chiSqNat hd)

private lemma strictMonoOn_cdf_chiSqReal {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (cdf (TauCeti.Probability.chiSquaredMeasure k)) (Ici 0) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  refine Measure.strictMonoOn_cdf_of_subset_support _ ordConnected_Ici ?_
  rw [TauCeti.Probability.support_chiSquaredMeasure, ite_eq_right hk.ne', ite_eq_left hk]

private lemma strictMonoOn_cdf_chiSq_preimage (hd : 0 < d) :
    StrictMonoOn (cdf (TauCeti.Probability.chiSquaredMeasure (d : ℝ)))
      (cdf (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) ⁻¹' Ioo 0 1) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine (strictMonoOn_cdf_chiSqReal hd').mono fun x hx ↦ not_lt.mp fun hx0 ↦ hx.1.ne' ?_
  rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq hd',
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (by linarith)]

theorem chiSqTail_pos (hd : 0 < d) (c : ℝ) : 0 < chiSqTail d c := by
  rw [chiSqTail_eq_one_sub_cdf hd,
    TauCeti.Probability.cdf_chiSquaredMeasure_eq (Nat.cast_pos.mpr hd)]
  linarith [TauCeti.regularizedGamma_lt_one ((d : ℝ) / 2) (c / 2)]
theorem chiSqTail_lt_one (hd : 0 < d) {c : ℝ} (hc : 0 < c) : chiSqTail d c < 1 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [chiSqTail_eq_one_sub_cdf hd, TauCeti.Probability.cdf_chiSquaredMeasure_eq hd']
  linarith [TauCeti.regularizedGamma_pos (half_pos hd') (half_pos hc)]
theorem chiSqTail_mem_Ioo (hd : 0 < d) {c : ℝ} (hc : 0 < c) : chiSqTail d c ∈ Ioo 0 1 :=
  ⟨chiSqTail_pos hd c, chiSqTail_lt_one hd hc⟩
theorem strictAntiOn_chiSqTail (hd : 0 < d) : StrictAntiOn (chiSqTail d) (Ici 0) :=
  fun a ha b hb hab ↦ by
    rw [chiSqTail_eq_one_sub_cdf hd, chiSqTail_eq_one_sub_cdf hd]
    linarith [strictMonoOn_cdf_chiSqReal (Nat.cast_pos.mpr hd) ha hb hab]
@[simp, grind =] theorem chiSqTail_chiSqInvTail (hd : 0 < d) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    chiSqTail d (chiSqInvTail d ε) = ε :=
  @tailProb_invTailProb_of_noAtoms _ _ (nullSingletonClass_chiSqNat hd) ε hε
@[simp, grind =] theorem chiSqInvTail_chiSqTail (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    chiSqInvTail d (chiSqTail d c) = c :=
  @invTailProb_tailProb _ _ (nullSingletonClass_chiSqNat hd)
    (strictMonoOn_cdf_chiSq_preimage hd) c (chiSqTail_mem_Ioo hd hc)
theorem chiSqInvTail_pos (hd : 0 < d) {ε : ℝ} (hε : ε ∈ Ioo 0 1) : 0 < chiSqInvTail d ε := by
  rw [chiSqInvTail_def, @lt_invTailProb_iff_of_noAtoms _ _ (nullSingletonClass_chiSqNat hd) _ _ hε,
    ← chiSqTail_def, chiSqTail_of_nonpos d le_rfl]; exact hε.2
theorem strictAntiOn_chiSqInvTail (hd : 0 < d) : StrictAntiOn (chiSqInvTail d) (Ioo 0 1) :=
  @strictAntiOn_invTailProb_of_noAtoms _ _ (nullSingletonClass_chiSqNat hd)
theorem chiSqInvTail_lt_chiSqInvTail_iff (hd : 0 < d) {ε₁ ε₂ : ℝ}
    (h₁ : ε₁ ∈ Ioo 0 1) (h₂ : ε₂ ∈ Ioo 0 1) :
    chiSqInvTail d ε₂ < chiSqInvTail d ε₁ ↔ ε₁ < ε₂ :=
  @invTailProb_lt_invTailProb_iff_of_noAtoms _ _ (nullSingletonClass_chiSqNat hd) ε₁ ε₂ h₁ h₂
theorem chiSqInvTail_le_iff (hd : 0 < d) {ε c : ℝ} (hε : ε ∈ Ioo 0 1) :
    chiSqInvTail d ε ≤ c ↔ chiSqTail d c ≤ ε :=
  @invTailProb_le_iff_of_noAtoms _ _ (nullSingletonClass_chiSqNat hd) ε c hε
theorem chiSqInvTail_lt_iff (hd : 0 < d) {ε c : ℝ} (hε : ε ∈ Ioo 0 1) :
    chiSqInvTail d ε < c ↔ chiSqTail d c < ε :=
  @invTailProb_lt_iff _ _ (nullSingletonClass_chiSqNat hd)
    (strictMonoOn_cdf_chiSq_preimage hd) ε c hε
theorem lt_chiSqInvTail_iff (hd : 0 < d) {ε c : ℝ} (hε : ε ∈ Ioo 0 1) :
    c < chiSqInvTail d ε ↔ ε < chiSqTail d c :=
  @lt_invTailProb_iff_of_noAtoms _ _ (nullSingletonClass_chiSqNat hd) ε c hε
theorem continuousOn_chiSqInvTail (hd : 0 < d) : ContinuousOn (chiSqInvTail d) (Ioo 0 1) :=
  continuousOn_invTailProb _ (strictMonoOn_cdf_chiSq_preimage hd)

end ChiSqProps

/-! ### Convolution decomposition, atomlessness, and inversion for `genChiSquaredUnitMeasure` -/

private lemma ae_nonneg_pi_chiSquared_one (m : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1),
      ∀ i : Fin m, 0 ≤ u i :=
  Filter.eventually_all.mpr fun _ ↦
    Measure.tendsto_eval_ae_ae.eventually (TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1)

theorem ae_nonneg_genChiSquaredUnitMeasure {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ᵐ x ∂genChiSquaredUnitMeasure w, 0 ≤ x := by
  rw [genChiSquaredUnitMeasure_eq_map,
    ae_map_iff (measurable_weightedSum w).aemeasurable measurableSet_Ici]
  exact (ae_nonneg_pi_chiSquared_one m).mono fun u hu ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hu i)

theorem genChiSqTail_of_nonpos {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) {c : ℝ}
    (hc : c ≤ 0) : genChiSqTail w c = 1 := by
  rw [genChiSqTail_def, tailProb_def]
  have hae : (Ici c : Set ℝ) =ᵐ[genChiSquaredUnitMeasure w] univ :=
    Filter.eventuallyEqSet_univ.mpr
      ((ae_nonneg_genChiSquaredUnitMeasure hw).mono fun _ hx ↦ hc.trans hx)
  rw [measureReal_congr hae, probReal_univ]

/-- Equal-weight scaling of `genChiSqTail`: for $\eta > 0$,
$\mathsf{Q}_{\chi^2_{(\eta,\dots,\eta), m}}(c) = \mathsf{Q}_{\chi^2_m}(c / \eta)$. -/
theorem genChiSqTail_const {m : ℕ} {η : ℝ} (hη : 0 < η) (c : ℝ) :
    genChiSqTail (fun _ : Fin m ↦ η) c = chiSqTail m (c / η) := by
  rw [genChiSqTail_def, tailProb_def, genChiSquaredUnitMeasure_const η,
    map_measureReal_apply (measurable_const_mul η) measurableSet_Ici, chiSqTail_def, tailProb_def]
  congr 1; ext u; simp only [mem_preimage, mem_Ici]; exact (div_le_iff₀' hη).symm

/-- Equal-weight scaling of `genChiSqInvTail`: for $\eta \ge 0$ and $\varepsilon \in (0, 1)$,
$\mathsf{Q}^{-1}_{\chi^2_{(\eta,\dots,\eta), m}}(\varepsilon) =
\eta\,\mathsf{Q}^{-1}_{\chi^2_m}(\varepsilon)$. -/
theorem genChiSqInvTail_const {m : ℕ} {η : ℝ} (hη : 0 ≤ η) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    genChiSqInvTail (fun _ : Fin m ↦ η) ε = η * chiSqInvTail m ε := by
  rw [genChiSqInvTail_def, invTailProb_def, genChiSquaredUnitMeasure_const η,
    Measure.quantile_map_const_mul hη (by linarith [hε.2]) (by linarith [hε.1]),
    chiSqInvTail_def, invTailProb_def]

private def genChiSqRestMeasure {m : ℕ} (w : Fin m → ℝ) (i₀ : Fin m) : Measure ℝ :=
  (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1).map
    (fun u : Fin m → ℝ ↦ ∑ i ∈ Finset.univ.erase i₀, w i * u i)

private instance instIsProbabilityMeasureGenChiSqRestMeasure {m : ℕ} (w : Fin m → ℝ)
    (i₀ : Fin m) : IsProbabilityMeasure (genChiSqRestMeasure w i₀) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_finset_weightedSum (Finset.univ.erase i₀) w).aemeasurable).mpr inferInstance

private lemma genChiSquaredUnitMeasure_eq_conv {m : ℕ} (w : Fin m → ℝ) (i₀ : Fin m) :
    genChiSquaredUnitMeasure w =
      genChiSqRestMeasure w i₀ ∗
        ((TauCeti.Probability.chiSquaredMeasure 1).map (w i₀ * ·)) := by
  let P : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1
  let Y : Fin m → (Fin m → ℝ) → ℝ := fun i u ↦ w i * u i
  have hindep : iIndepFun Y P := by
    simpa [Y, Function.comp_def] using
      (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).comp
        (fun (i : Fin m) (x : ℝ) ↦ w i * x) (fun _ ↦ by fun_prop)
  have hindep_split : IndepFun (∑ i ∈ Finset.univ.erase i₀, Y i) (Y i₀) P :=
    hindep.indepFun_finsetSum_of_notMem₀
      (fun i ↦ (measurable_const.mul (measurable_pi_apply i)).aemeasurable)
      (Finset.notMem_erase i₀ Finset.univ)
  have hlaw_rest : HasLaw (∑ i ∈ Finset.univ.erase i₀, Y i) (genChiSqRestMeasure w i₀) P := by
    have hfn : (∑ i ∈ Finset.univ.erase i₀, Y i) =
        fun u : Fin m → ℝ ↦ ∑ i ∈ Finset.univ.erase i₀, w i * u i := by funext u; simp [Y]
    rw [hfn]; exact ⟨(measurable_finset_weightedSum _ w).aemeasurable, rfl⟩
  have hlaw_i₀ : HasLaw (Y i₀) ((TauCeti.Probability.chiSquaredMeasure 1).map (w i₀ * ·)) P := by
    refine ⟨(measurable_const.mul (measurable_pi_apply i₀)).aemeasurable, ?_⟩
    have heval : P.map (fun u : Fin m → ℝ ↦ u i₀) = TauCeti.Probability.chiSquaredMeasure 1 :=
      (measurePreserving_eval
        (fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1) i₀).map_eq
    rw [← heval,
      Measure.map_map (measurable_const_mul _) (measurable_pi_apply (X := fun _ : Fin m ↦ ℝ) i₀)]
    rfl
  rw [← (hindep_split.hasLaw_add hlaw_rest hlaw_i₀).map_eq, genChiSquaredUnitMeasure_eq_map]
  congr 1; funext u; simp only [Pi.add_apply, Finset.sum_apply, Y]; rw [add_comm]
  exact (Finset.add_sum_erase Finset.univ (fun i ↦ w i * u i) (Finset.mem_univ i₀)).symm

private lemma cdf_genChiSquaredUnitMeasure_eq_integral {m : ℕ} {w : Fin m → ℝ} (i₀ : Fin m)
    (hwi₀ : 0 < w i₀) (x : ℝ) :
    cdf (genChiSquaredUnitMeasure w) x =
      ∫ s, cdf (TauCeti.Probability.chiSquaredMeasure 1) ((x - s) / w i₀)
        ∂genChiSqRestMeasure w i₀ := by
  have _ : IsProbabilityMeasure ((TauCeti.Probability.chiSquaredMeasure 1).map (w i₀ * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const_mul _).aemeasurable).mpr inferInstance
  rw [genChiSquaredUnitMeasure_eq_conv w i₀, Measure.cdf_conv]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only; rw [Measure.cdf_map _ _ (measurable_const_mul _).aemeasurable, cdf_eq_real]
  congr 1; ext u; simp only [mem_preimage, mem_Iic]; exact (le_div_iff₀' hwi₀).symm

private lemma measureReal_Icc_genChiSqRestMeasure_pos {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) (i₀ : Fin m) {δ : ℝ} (hδ : 0 < δ) :
    0 < (genChiSqRestMeasure w i₀).real (Icc 0 δ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let box : Set (Fin m → ℝ) := univ.pi fun i ↦ Icc 0 (δ / ((m : ℝ) * w i))
  have hsub : box ⊆ (fun u : Fin m → ℝ ↦ ∑ i ∈ Finset.univ.erase i₀, w i * u i) ⁻¹' Icc 0 δ := by
    intro u hu
    have hu' : ∀ i : Fin m, u i ∈ Icc 0 (δ / ((m : ℝ) * w i)) := fun i ↦ hu i (mem_univ i)
    refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (hu' i).1, ?_⟩
    calc ∑ i ∈ Finset.univ.erase i₀, w i * u i
        ≤ ∑ i : Fin m, w i * u i :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hw i).le (hu' i).1
      _ ≤ ∑ i : Fin m, w i * (δ / ((m : ℝ) * w i)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu' i).2 (hw i).le
      _ = ∑ _ : Fin m, (δ / (m : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ by have hne := (hw i).ne'; field_simp [hne]
      _ = δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_div_cancel₀ δ hm_pos.ne'
  have hbox_pos : 0 < (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1) box := by
    rw [Measure.pi_pi]
    refine CanonicallyOrderedAdd.prod_pos.mpr fun i _ ↦ ?_
    exact (chiSquaredMeasure_Ioo_pos one_pos le_rfl
      (div_pos hδ (mul_pos hm_pos (hw i)))).trans_le (measure_mono Ioo_subset_Icc_self)
  rw [measureReal_def, genChiSqRestMeasure,
    Measure.map_apply (measurable_finset_weightedSum _ w) measurableSet_Icc]
  exact ENNReal.toReal_pos (hbox_pos.trans_le (measure_mono hsub)).ne' (measure_ne_top _ _)

theorem continuous_cdf_genChiSquaredUnitMeasure {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) :
    Continuous (cdf (genChiSquaredUnitMeasure w)) := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hcdf_cont : Continuous (cdf (TauCeti.Probability.chiSquaredMeasure 1)) :=
    Measure.continuous_cdf_of_noAtoms _
  rw [funext (cdf_genChiSquaredUnitMeasure_eq_integral i₀ (hw i₀))]
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun x ↦ (hcdf_cont.comp (by fun_prop)).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
    (integrable_const 1)
    (ae_of_all _ fun _ ↦ hcdf_cont.comp ((continuous_id.sub continuous_const).div_const (w i₀)))

/-- For $m > 0$ and strictly positive weights $w_i > 0$, `genChiSquaredUnitMeasure w` is atomless
(`NullSingletonClass`). -/
theorem nullSingletonClass_genChiSquaredUnitMeasure {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) :
    NullSingletonClass (genChiSquaredUnitMeasure w) :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff (genChiSquaredUnitMeasure w) x).mp
    (continuous_cdf_genChiSquaredUnitMeasure hm hw).continuousAt⟩

@[simp, grind =] theorem genChiSquaredUnitMeasure_singleton {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) (x : ℝ) : genChiSquaredUnitMeasure w {x} = 0 :=
  @(nullSingletonClass_genChiSquaredUnitMeasure hm hw).measure_singleton x
theorem genChiSqTail_eq_one_sub_cdf {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) (c : ℝ) :
    genChiSqTail w c = 1 - cdf (genChiSquaredUnitMeasure w) c :=
  @tailProb_eq_one_sub_cdf _ _ (nullSingletonClass_genChiSquaredUnitMeasure hm hw) c
theorem continuous_genChiSqTail {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) : Continuous (genChiSqTail w) :=
  @continuous_tailProb_of_noAtoms _ _ (nullSingletonClass_genChiSquaredUnitMeasure hm hw)
theorem cdf_genChiSquaredUnitMeasure_of_nonpos {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) {c : ℝ} (hc : c ≤ 0) :
    cdf (genChiSquaredUnitMeasure w) c = 0 := by
  have htail := genChiSqTail_of_nonpos (fun i ↦ (hw i).le) hc
  rw [genChiSqTail_eq_one_sub_cdf hm hw c] at htail; linarith

/-- Uniform convolution-integral lower bound on CDF increments of `genChiSquaredUnitMeasure w`. -/
theorem exists_pos_cdf_genChiSquaredUnitMeasure_sub_ge {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p₀ > 0, ∀ a b g : ℝ, a ≤ b →
      (∀ s ∈ Icc 0 δ,
        g ≤ cdf (TauCeti.Probability.chiSquaredMeasure 1) ((b - s) / w ⟨0, hm⟩) -
          cdf (TauCeti.Probability.chiSquaredMeasure 1) ((a - s) / w ⟨0, hm⟩)) →
      g * p₀ ≤ cdf (genChiSquaredUnitMeasure w) b - cdf (genChiSquaredUnitMeasure w) a := by
  let i₀ : Fin m := ⟨0, hm⟩
  let ν := genChiSqRestMeasure w i₀
  let F₁ := cdf (TauCeti.Probability.chiSquaredMeasure 1)
  refine ⟨ν.real (Icc 0 δ), measureReal_Icc_genChiSqRestMeasure_pos hm hw i₀ hδ,
    fun a b g hab hg ↦ ?_⟩
  rw [cdf_genChiSquaredUnitMeasure_eq_integral i₀ (hw i₀) b,
    cdf_genChiSquaredUnitMeasure_eq_integral i₀ (hw i₀) a]
  have hint_a : Integrable (fun s ↦ F₁ ((a - s) / w i₀)) ν :=
    MemLp.integrable one_le_two (Measure.memLp_cdf_comp _ (by fun_prop) 2)
  have hint_b : Integrable (fun s ↦ F₁ ((b - s) / w i₀)) ν :=
    MemLp.integrable one_le_two (Measure.memLp_cdf_comp _ (by fun_prop) 2)
  rw [← integral_sub hint_b hint_a]
  have hnn : ∀ s : ℝ, 0 ≤ F₁ ((b - s) / w i₀) - F₁ ((a - s) / w i₀) := fun s ↦
    sub_nonneg.mpr (monotone_cdf _ (div_le_div_of_nonneg_right (by linarith) (hw i₀).le))
  exact (setIntegral_ge_of_const_le_real measurableSet_Icc (measure_ne_top _ _) hg
    (hint_b.sub hint_a).integrableOn).trans (setIntegral_le_integral (hint_b.sub hint_a)
      (ae_of_all _ hnn))

/-- For $m > 0$ and $w_i > 0$, `cdf (genChiSquaredUnitMeasure w)` is strictly increasing on
$[0, \infty)$. -/
theorem strictMonoOn_cdf_genChiSquaredUnitMeasure {m : ℕ} {w : Fin m → ℝ}
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) :
    StrictMonoOn (cdf (genChiSquaredUnitMeasure w)) (Ici 0) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let F₁ := cdf (TauCeti.Probability.chiSquaredMeasure 1)
  intro a ha b hb hab
  rw [mem_Ici] at ha hb; rw [← sub_pos]
  set δ := (b - a) / 2 with hδ_def
  set gap := F₁ (((a + b) / 2) / w i₀) - F₁ (a / w i₀) with hgap_def
  have hgap_pos : 0 < gap := sub_pos.mpr (strictMonoOn_cdf_chiSqReal one_pos
    (div_nonneg ha (hw i₀).le) (div_nonneg (by linarith) (hw i₀).le)
    (div_lt_div_of_pos_right (by linarith) (hw i₀)))
  obtain ⟨p₀, hp₀, hp₀_bound⟩ :=
    exists_pos_cdf_genChiSquaredUnitMeasure_sub_ge hm hw (δ := δ) (by linarith)
  refine (mul_pos hgap_pos hp₀).trans_le (hp₀_bound a b gap hab.le fun s hs ↦ ?_)
  have h1 : F₁ (((a + b) / 2) / w i₀) ≤ F₁ ((b - s) / w i₀) :=
    monotone_cdf _ (div_le_div_of_nonneg_right (by linarith [hs.2, hδ_def]) (hw i₀).le)
  have h2 : F₁ ((a - s) / w i₀) ≤ F₁ (a / w i₀) :=
    monotone_cdf _ (div_le_div_of_nonneg_right (by linarith [hs.1]) (hw i₀).le)
  linarith [hgap_def]

section PosWeights

variable {m : ℕ} {w : Fin m → ℝ}

private lemma strictMonoOn_cdf_genChiSquaredUnitMeasure_preimage
    (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) :
    StrictMonoOn (cdf (genChiSquaredUnitMeasure w))
      (cdf (genChiSquaredUnitMeasure w) ⁻¹' Ioo 0 1) := by
  refine (strictMonoOn_cdf_genChiSquaredUnitMeasure hm hw).mono fun x hx ↦ ?_
  by_contra hx0
  exact hx.1.ne' (cdf_genChiSquaredUnitMeasure_of_nonpos hm hw (not_le.mp hx0).le)

theorem genChiSqTail_pos (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) (c : ℝ) :
    0 < genChiSqTail w c := by
  rw [genChiSqTail_eq_one_sub_cdf hm hw c, sub_pos]
  exact Measure.cdf_lt_one_of_strictMonoOn_Ici (genChiSquaredUnitMeasure w)
    (strictMonoOn_cdf_genChiSquaredUnitMeasure hm hw) c
theorem genChiSqTail_lt_one (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) {c : ℝ} (hc : 0 < c) :
    genChiSqTail w c < 1 := by
  have h0 := strictMonoOn_cdf_genChiSquaredUnitMeasure hm hw (le_refl 0) hc.le hc
  rw [cdf_genChiSquaredUnitMeasure_of_nonpos hm hw le_rfl] at h0
  rw [genChiSqTail_eq_one_sub_cdf hm hw c]; linarith
theorem genChiSqTail_mem_Ioo (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) {c : ℝ} (hc : 0 < c) :
    genChiSqTail w c ∈ Ioo 0 1 := ⟨genChiSqTail_pos hm hw c, genChiSqTail_lt_one hm hw hc⟩
theorem strictAntiOn_genChiSqTail (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) :
    StrictAntiOn (genChiSqTail w) (Ici 0) := fun a ha b hb hab ↦ by
  rw [genChiSqTail_eq_one_sub_cdf hm hw a, genChiSqTail_eq_one_sub_cdf hm hw b]
  linarith [strictMonoOn_cdf_genChiSquaredUnitMeasure hm hw ha hb hab]
theorem genChiSqTail_lt_genChiSqTail (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : genChiSqTail w b < genChiSqTail w a :=
  strictAntiOn_genChiSqTail hm hw ha (ha.trans hab.le) hab
@[simp, grind =] theorem genChiSqTail_genChiSqInvTail (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) : genChiSqTail w (genChiSqInvTail w ε) = ε :=
  @tailProb_invTailProb_of_noAtoms _ _ (nullSingletonClass_genChiSquaredUnitMeasure hm hw) ε hε
@[simp, grind =] theorem genChiSqInvTail_genChiSqTail (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i)
    {c : ℝ} (hc : 0 < c) : genChiSqInvTail w (genChiSqTail w c) = c :=
  @invTailProb_tailProb _ _ (nullSingletonClass_genChiSquaredUnitMeasure hm hw)
    (strictMonoOn_cdf_genChiSquaredUnitMeasure_preimage hm hw) c (genChiSqTail_mem_Ioo hm hw hc)
theorem genChiSqInvTail_pos (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    0 < genChiSqInvTail w ε := by
  rw [genChiSqInvTail_def,
    @lt_invTailProb_iff_of_noAtoms _ _ (nullSingletonClass_genChiSquaredUnitMeasure hm hw) _ _ hε,
    ← genChiSqTail_def, genChiSqTail_of_nonpos (fun i ↦ (hw i).le) le_rfl]; exact hε.2

theorem genChiSqInvTail_nonneg (hw : ∀ i : Fin m, 0 ≤ w i) (ε : ℝ) : 0 ≤ genChiSqInvTail w ε := by
  rcases le_or_gt 1 ε with h1 | h1
  · simp [genChiSqInvTail_def, invTailProb_of_one_le _ h1]
  rcases lt_or_ge ε 0 with h0 | h0
  · simp [genChiSqInvTail_def, invTailProb_of_neg _ h0]
  rcases h0.eq_or_lt' with rfl | h0_pos
  · rw [genChiSqInvTail_def, invTailProb_def, sub_zero, Measure.quantile_def]
    by_cases hex : {x : ℝ | 1 ≤ cdf (genChiSquaredUnitMeasure w) x}.Nonempty
    · refine le_csInf hex fun x hx ↦ not_lt.mp fun hx0 ↦ ?_
      have hzero := Measure.cdf_eq_zero_of_ae_lt _
        ((ae_nonneg_genChiSquaredUnitMeasure hw).mono fun _ hy ↦ hx0.trans_le hy)
      linarith [mem_ofPred_eq.mp hx]
    · rw [not_nonempty_iff_eq_empty.mp hex, Real.sInf_empty]
  · rw [genChiSqInvTail_def, invTailProb_def]
    exact ordConnected_Ici.quantile_mem (ae_nonneg_genChiSquaredUnitMeasure hw)
      (by linarith) (by linarith)

theorem strictAntiOn_genChiSqInvTail (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) :
    StrictAntiOn (genChiSqInvTail w) (Ioo 0 1) :=
  @strictAntiOn_invTailProb_of_noAtoms _ _ (nullSingletonClass_genChiSquaredUnitMeasure hm hw)
theorem genChiSqInvTail_lt_genChiSqInvTail_iff (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i)
    {ε₁ ε₂ : ℝ} (h₁ : ε₁ ∈ Ioo 0 1) (h₂ : ε₂ ∈ Ioo 0 1) :
    genChiSqInvTail w ε₂ < genChiSqInvTail w ε₁ ↔ ε₁ < ε₂ :=
  @invTailProb_lt_invTailProb_iff_of_noAtoms _ _
    (nullSingletonClass_genChiSquaredUnitMeasure hm hw) ε₁ ε₂ h₁ h₂
theorem genChiSqInvTail_le_iff (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i)
    {ε c : ℝ} (hε : ε ∈ Ioo 0 1) : genChiSqInvTail w ε ≤ c ↔ genChiSqTail w c ≤ ε :=
  @invTailProb_le_iff_of_noAtoms _ _ (nullSingletonClass_genChiSquaredUnitMeasure hm hw) ε c hε
theorem genChiSqInvTail_lt_iff (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i)
    {ε c : ℝ} (hε : ε ∈ Ioo 0 1) : genChiSqInvTail w ε < c ↔ genChiSqTail w c < ε :=
  @invTailProb_lt_iff _ _ (nullSingletonClass_genChiSquaredUnitMeasure hm hw)
    (strictMonoOn_cdf_genChiSquaredUnitMeasure_preimage hm hw) ε c hε
theorem lt_genChiSqInvTail_iff (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i)
    {ε c : ℝ} (hε : ε ∈ Ioo 0 1) : c < genChiSqInvTail w ε ↔ ε < genChiSqTail w c :=
  @lt_invTailProb_iff_of_noAtoms _ _ (nullSingletonClass_genChiSquaredUnitMeasure hm hw) ε c hε
theorem continuousOn_genChiSqInvTail (hm : 0 < m) (hw : ∀ i : Fin m, 0 < w i) :
    ContinuousOn (genChiSqInvTail w) (Ioo 0 1) :=
  continuousOn_invTailProb _ (strictMonoOn_cdf_genChiSquaredUnitMeasure_preimage hm hw)

end PosWeights

end Papers.arxiv_2403_03537
