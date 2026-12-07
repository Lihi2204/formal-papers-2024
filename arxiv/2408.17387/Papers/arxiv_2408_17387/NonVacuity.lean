module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Ivo Couckuyt, Juergen
   Branke, "Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems",
   arXiv:2408.17387 (v2), https://arxiv.org/abs/2408.17387. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2408_17387.Consistency

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Joint Intended-Domain Non-Vacuity and Appendix A.4 Proof-Step Witnesses

Constructs a concrete, non-degenerate witness on `[0, 1] × [0, 1] × [0, 1]` satisfying every
hypothesis of the main theorems of `arXiv:2408.17387v2` simultaneously: Theorem 3.2 / A.17
(`jointKG_consistency_optRecommendation`), Theorem A.10 (`thm:app-joint-kg-to-zero`,
`tendsto_ae_iSup_jointKG_zero`), Proposition A.14 (`thm:app-kbar-constant`,
`exists_limitCov_const`), Proposition A.16 (`thm:app-fbar-minus-mubar-const-simultaneous`,
`exists_limitMean_offset_simultaneous`), and Proposition 3.1 / A.4 (`thm:joint-kg-nonnegative` /
`thm:app-jointkg-nonneg`, `condExp_jointKG_nonneg_ae`). Also provides formal witnesses for the
Appendix A.4 (L1387–1400) proof-step notes on uncountability of rational-valued Borel simple
policies on `[0, 1]` and compact nonempty subsets of `ℝ` disjoint from `ℚ`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_17387

open MeasureTheory ProbabilityTheory TopologicalSpace Filter
open scoped ENNReal NNReal Real Topology ProbabilityTheory Cardinal unitInterval

/-! ### Intended-Domain Witness: Domains, Probability Space, Noise, and Gaussian Process -/

/-- Upper corner $(1, 1, 1)$ of $[0, 1]^3$, where `nonVacFeature` attains its maximum $4$. -/
def nonVacTop : I × I × I := (1, 1, 1)

theorem nonVacTop_def : nonVacTop = ((1 : I), (1 : I), (1 : I)) := by rfl

/-- Uniform Lebesgue probability measure on the compact unit interval $[0, 1]$. -/
noncomputable def nonVacEnvMeasure : Measure I :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (Set.projIcc (0 : ℝ) 1 zero_le_one)

theorem nonVacEnvMeasure_def : nonVacEnvMeasure =
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (Set.projIcc (0 : ℝ) 1 zero_le_one) := by rfl

instance isProbabilityMeasure_nonVacEnvMeasure : IsProbabilityMeasure nonVacEnvMeasure := ⟨by
  rw [nonVacEnvMeasure_def, Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Product probability measure of independent standard normal latent and noise variables. -/
noncomputable def nonVacProb : Measure (ℝ × (ℕ → ℝ)) :=
  (gaussianReal 0 1).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)

theorem nonVacProb_def : nonVacProb =
    (gaussianReal 0 1).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by rfl

instance isProbabilityMeasure_nonVacProb : IsProbabilityMeasure nonVacProb := by
  rw [nonVacProb_def]; infer_instance

private lemma map_fst_nonVacProb : nonVacProb.map Prod.fst = gaussianReal 0 1 := by
  rw [nonVacProb_def, Measure.map_fst_prod]; simp

private lemma map_snd_nonVacProb :
    nonVacProb.map Prod.snd = Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1 := by
  rw [nonVacProb_def, Measure.map_snd_prod]; simp

/-- Coordinate observation noise $\varepsilon_k(\omega) = \omega_2(k)$ on the product space. -/
def nonVacNoise (k : ℕ) (ω : ℝ × (ℕ → ℝ)) : ℝ := ω.2 k

@[simp] theorem nonVacNoise_apply (k : ℕ) (ω : ℝ × (ℕ → ℝ)) : nonVacNoise k ω = ω.2 k := by rfl

/-- Each observation noise variable `nonVacNoise k` is Borel measurable. -/
theorem measurable_nonVacNoise (k : ℕ) : Measurable (nonVacNoise k) :=
  (measurable_pi_apply k).comp measurable_snd

/-- Each `nonVacNoise k` has standard normal law $\mathcal{N}(0, 1^2)$ under `nonVacProb`. -/
theorem hasLaw_nonVacNoise (k : ℕ) :
    HasLaw (nonVacNoise k) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) nonVacProb := by
  refine ⟨(measurable_nonVacNoise k).aemeasurable, ?_⟩
  have h1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
  rw [h1, show nonVacNoise k = (fun x : ℕ → ℝ ↦ x k) ∘ Prod.snd by ext ω; rfl,
    ← Measure.map_map (measurable_pi_apply k) measurable_snd, map_snd_nonVacProb,
    Measure.infinitePi_map_eval]; rfl

/-- The observation noise sequence `nonVacNoise` is mutually independent under `nonVacProb`. -/
theorem iIndepFun_nonVacNoise : iIndepFun nonVacNoise nonVacProb := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map measurable_nonVacNoise]
  have hmap : ∀ k, nonVacProb.map (nonVacNoise k) = gaussianReal 0 1 := fun k ↦ by
    have h1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
    have hlaw := (hasLaw_nonVacNoise k).map_eq; rwa [h1] at hlaw
  rw [show (fun ω k ↦ nonVacNoise k ω) = Prod.snd by ext ω k; rfl]
  simpa only [hmap] using map_snd_nonVacProb

/-- Non-constant continuous prior mean $(x, y, u) \mapsto -(x - y)^2$ on $[0, 1]^3$. -/
def nonVacMean : C(I × I × I, ℝ) := ⟨fun p ↦ -((p.1 : ℝ) - (p.2.1 : ℝ)) ^ 2, by fun_prop⟩

@[simp] theorem nonVacMean_apply (p : I × I × I) :
    nonVacMean p = -((p.1 : ℝ) - (p.2.1 : ℝ)) ^ 2 := by rfl

/-- Strictly positive continuous feature map $(x, y, u) \mapsto 1 + x + y + u$ on $[0, 1]^3$. -/
def nonVacFeature : C(I × I × I, ℝ) :=
  ⟨fun p ↦ 1 + (p.1 : ℝ) + (p.2.1 : ℝ) + (p.2.2 : ℝ), by fun_prop⟩

@[simp] theorem nonVacFeature_apply (p : I × I × I) :
    nonVacFeature p = 1 + (p.1 : ℝ) + (p.2.1 : ℝ) + (p.2.2 : ℝ) := by rfl

private lemma one_le_nonVacFeature (p : I × I × I) : 1 ≤ nonVacFeature p := by
  rw [nonVacFeature_apply]; linarith [p.1.2.1, p.2.1.2.1, p.2.2.2.1]

private lemma nonVacFeature_le_four (p : I × I × I) : nonVacFeature p ≤ 4 := by
  rw [nonVacFeature_apply]; linarith [p.1.2.2, p.2.1.2.2, p.2.2.2.2]

private lemma nonVacFeature_nonVacTop : nonVacFeature nonVacTop = 4 := by
  rw [nonVacTop_def, nonVacFeature_apply]; norm_num

/-- Continuous-path rank-1 Gaussian process $f(\omega)(p) = \mu_0(p) + \omega_1 \varphi(p)$. -/
def nonVacGP (ω : ℝ × (ℕ → ℝ)) : C(I × I × I, ℝ) := nonVacMean + ω.1 • nonVacFeature

theorem nonVacGP_def (ω : ℝ × (ℕ → ℝ)) : nonVacGP ω = nonVacMean + ω.1 • nonVacFeature := by rfl

@[simp] theorem nonVacGP_apply (ω : ℝ × (ℕ → ℝ)) (p : I × I × I) :
    nonVacGP ω p = nonVacMean p + ω.1 * nonVacFeature p := by rfl

/-- The path-valued map `nonVacGP` is Borel measurable into $C([0, 1]^3, \mathbb{R})$. -/
theorem measurable_nonVacGP : Measurable nonVacGP :=
  (continuous_const.add (continuous_id.smul continuous_const) :
    Continuous (fun z : ℝ ↦ nonVacMean + z • nonVacFeature)).measurable.comp measurable_fst

/-- The coordinate process `(t, ω) ↦ nonVacGP ω t` is a Gaussian process under `nonVacProb`. -/
theorem isGaussianProcess_nonVacGP : IsGaussianProcess (fun t ω ↦ nonVacGP ω t) nonVacProb := by
  refine ⟨fun J ↦ ?_⟩
  let c : J → ℝ := fun i ↦ nonVacMean i.1
  let L : ℝ →L[ℝ] (J → ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (fun i : J ↦ nonVacFeature i.1)
  have hadd : Continuous (fun v : J → ℝ ↦ c + v) := continuous_const.add continuous_id
  have heq : (fun ω : ℝ × (ℕ → ℝ) ↦ J.restrict (fun t ↦ nonVacGP ω t)) =
      (fun v : J → ℝ ↦ c + v) ∘ (L ∘ Prod.fst) := by ext ω i; simp [c, L]
  have hmap : nonVacProb.map (fun ω ↦ J.restrict (fun t ↦ nonVacGP ω t)) =
      ((gaussianReal 0 1).map L).map (fun v ↦ c + v) := by
    rw [heq, ← Measure.map_map hadd.measurable (L.continuous.measurable.comp measurable_fst),
      ← Measure.map_map L.continuous.measurable measurable_fst, map_fst_nonVacProb]
  have : IsGaussian (nonVacProb.map (fun ω ↦ J.restrict (fun t ↦ nonVacGP ω t))) := by
    rw [hmap]; infer_instance
  exact IsGaussian.hasGaussianLaw (heq ▸
    (hadd.measurable.comp (L.continuous.measurable.comp measurable_fst)).aemeasurable)

/-- The continuous mean function of `nonVacGP` is `nonVacMean`. -/
theorem nonVacGP_meanContinuousMap : isGaussianProcess_nonVacGP.meanContinuousMap = nonVacMean := by
  ext p; rw [IsGaussianProcess.meanContinuousMap_apply]
  have hf : Continuous (fun z : ℝ ↦ nonVacMean p + z * nonVacFeature p) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hint : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  rw [show (fun ω : ℝ × (ℕ → ℝ) ↦ nonVacGP ω p) =
      fun ω ↦ (fun z : ℝ ↦ nonVacMean p + z * nonVacFeature p) (Prod.fst ω) from rfl,
    ← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable, map_fst_nonVacProb,
    integral_add (integrable_const _) (hint.mul_const _), integral_mul_const,
    integral_id_gaussianReal]; simp

/-- The continuous covariance kernel of `nonVacGP` is `nonVacFeature.prodMul nonVacFeature`. -/
theorem nonVacGP_covarianceContinuousMap :
    isGaussianProcess_nonVacGP.covarianceContinuousMap = nonVacFeature.prodMul nonVacFeature := by
  ext ⟨s, t⟩; rw [IsGaussianProcess.covarianceContinuousMap_apply, ContinuousMap.prodMul_apply]
  simp_rw [nonVacGP_apply]
  have hfst_int : Integrable (fun ω : ℝ × (ℕ → ℝ) ↦ ω.1) nonVacProb := by
    rw [show (fun ω : ℝ × (ℕ → ℝ) ↦ ω.1) = id ∘ Prod.fst from rfl,
      ← integrable_map_measure aestronglyMeasurable_id measurable_fst.aemeasurable,
      map_fst_nonVacProb]
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hvar : Var[fun ω : ℝ × (ℕ → ℝ) ↦ ω.1; nonVacProb] = 1 := by
    rw [show (fun ω : ℝ × (ℕ → ℝ) ↦ ω.1) = id ∘ Prod.fst from rfl,
      ← variance_map aemeasurable_id measurable_fst.aemeasurable,
      map_fst_nonVacProb, variance_id_gaussianReal]; norm_num
  rw [covariance_const_add_left (hfst_int.mul_const _) _,
    covariance_const_add_right (hfst_int.mul_const _) _, covariance_mul_const_left,
    covariance_mul_const_right, covariance_self measurable_fst.aemeasurable, hvar]; ring

/-- The prior variance of `nonVacGP` is at least $1$ everywhere on $[0, 1]^3$. -/
theorem nonVac_variance_pos (p : I × I × I) :
    1 ≤ isGaussianProcess_nonVacGP.covarianceContinuousMap (p, p) := by
  rw [nonVacGP_covarianceContinuousMap, ContinuousMap.prodMul_apply]
  nlinarith [one_le_nonVacFeature p]

/-- The Gaussian process `nonVacGP` is independent of the entire noise sequence `nonVacNoise`. -/
theorem indepFun_nonVacGP_noise : IndepFun nonVacGP (fun ω k ↦ nonVacNoise k ω) nonVacProb := by
  rw [nonVacProb_def]
  exact indepFun_prod (continuous_const.add (continuous_id.smul continuous_const) :
    Continuous (fun z : ℝ ↦ nonVacMean + z • nonVacFeature)).measurable measurable_id

/-! ### Exact Rank-1 Kriging Recursion and Exact Joint KG Maximization -/

/-- Constant adaptive design sequence sampling the upper corner `nonVacTop` at every step. -/
def nonVacDesign (_ : ℕ) (_ : ℝ × (ℕ → ℝ)) : I × I × I := nonVacTop

@[simp] theorem nonVacDesign_apply (k : ℕ) (ω : ℝ × (ℕ → ℝ)) : nonVacDesign k ω = nonVacTop := by
  rfl

/-- Each design variable `nonVacDesign k` is measurable. -/
theorem measurable_nonVacDesign (k : ℕ) : Measurable (nonVacDesign k) := measurable_const

/-- Closed-form rank-1 kriging covariance recursion scaling the prior kernel by $(1 + 16n)^{-1}$. -/
theorem krigingCov_nonVacDesign (n : ℕ) (ω : ℝ × (ℕ → ℝ)) :
    krigingCov (nonVacFeature.prodMul nonVacFeature) 1 nonVacDesign n ω =
      (1 / (1 + 16 * (n : ℝ))) • (nonVacFeature.prodMul nonVacFeature) := by
  induction n with
  | zero => rw [krigingCov_zero]; ext p; simp
  | succ n ih =>
    rw [krigingCov_succ, ih, nonVacDesign_apply]; ext ⟨s, t⟩
    simp only [krigingCovStep_apply, krigingWeight_apply, ContinuousMap.smul_apply,
      ContinuousMap.prodMul_apply, smul_eq_mul, nonVacFeature_nonVacTop]
    have h1 : (0 : ℝ) < 1 + 16 * (n : ℝ) := by positivity
    have h2 : (0 : ℝ) < 1 + 16 * ((n + 1 : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) < 1 / (1 + 16 * (n : ℝ)) * (4 * 4) + 1 ^ 2 := by positivity
    field_simp [h1.ne', h2.ne', h3.ne']; push_cast; ring

private lemma twoStageMax_add_mul_smul_le (ν : Measure I) [IsProbabilityMeasure ν]
    (μ φ : C(I × I × I, ℝ)) (t : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    twoStageMax ν (μ + (θ * t) • φ) ≤
      θ * twoStageMax ν (μ + t • φ) + (1 - θ) * twoStageMax ν μ := by
  set h := μ + (θ * t) • φ; set x := optDesign ν h; set g : I → I := fun u ↦ optPolicy ν (h, u)
  have hg : Measurable g := measurable_optPolicy_right ν h
  have hlin : h = θ • (μ + t • φ) + (1 - θ) • μ := by
    ext p; simp only [h, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]; ring
  rw [← twoStageObj_optDesign_optPolicy ν h]; change twoStageObj ν h x g ≤ _
  rw [hlin, twoStageObj_add ν _ _ x hg, twoStageObj_smul, twoStageObj_smul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (twoStageObj_le_twoStageMax ν (μ + t • φ) x g hg) hθ0)
    (mul_le_mul_of_nonneg_left (twoStageObj_le_twoStageMax ν μ x g hg) (sub_nonneg.mpr hθ1))

private lemma mul_div_sqrt_mono {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a / Real.sqrt (c * a ^ 2 + 1) ≤ c * b / Real.sqrt (c * b ^ 2 + 1) := by
  have hb : 0 ≤ b := ha.trans hab
  have hda : 0 < c * a ^ 2 + 1 := by positivity
  have hdb : 0 < c * b ^ 2 + 1 := by positivity
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hda) (Real.sqrt_pos.mpr hdb)]
  have hsq : (c * a * Real.sqrt (c * b ^ 2 + 1)) ^ 2 ≤
      (c * b * Real.sqrt (c * a ^ 2 + 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hdb.le, mul_pow, mul_pow, Real.sq_sqrt hda.le]
    nlinarith [mul_nonneg (sq_nonneg c) (mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hb ha))]
  have hrhs : 0 ≤ c * b * Real.sqrt (c * a ^ 2 + 1) := by positivity
  nlinarith [sq_nonneg (c * a * Real.sqrt (c * b ^ 2 + 1) - c * b * Real.sqrt (c * a ^ 2 + 1))]

private lemma isSymmetricPSD_smul_prodMul {c : ℝ} (hc : 0 ≤ c) (φ : C(I × I × I, ℝ)) :
    IsSymmetricPSD (c • (φ.prodMul φ)) := by
  rw [isSymmetricPSD_iff]
  refine ⟨fun s t ↦ by
      simp only [ContinuousMap.smul_apply, ContinuousMap.prodMul_apply, smul_eq_mul]; ring,
    fun J ξ ↦ ?_⟩
  have heq : ∑ s : J, ∑ t : J, ξ s * ξ t * (c • (φ.prodMul φ)) (s.1, t.1) =
      c * (∑ s : J, ξ s * φ s.1) ^ 2 := by
    simp only [ContinuousMap.smul_apply, ContinuousMap.prodMul_apply, smul_eq_mul]
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [heq]; positivity

private lemma jointKGDet_smul_prodMul_le (ν : Measure I) [IsProbabilityMeasure ν]
    (μ φ : C(I × I × I, ℝ)) {c : ℝ} (hc : 0 < c) {p q : I × I × I}
    (hp0 : 0 ≤ φ p) (hpq : φ p ≤ φ q) (hq0 : 0 < φ q) :
    jointKGDet ν μ (c • (φ.prodMul φ)) 1 p ≤ jointKGDet ν μ (c • (φ.prodMul φ)) 1 q := by
  set k := c • (φ.prodMul φ); have hk : IsSymmetricPSD k := isSymmetricPSD_smul_prodMul hc.le φ
  set αp : ℝ := c * φ p / Real.sqrt (c * φ p ^ 2 + 1)
  set αq : ℝ := c * φ q / Real.sqrt (c * φ q ^ 2 + 1)
  have hαq_pos : 0 < αq := div_pos (mul_pos hc hq0) (Real.sqrt_pos.mpr (by positivity))
  set θ : ℝ := αp / αq
  have hθ0 : 0 ≤ θ :=
    div_nonneg (div_nonneg (mul_nonneg hc.le hp0) (Real.sqrt_nonneg _)) hαq_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hαq_pos).mpr (mul_div_sqrt_mono hp0 hpq hc.le)
  have hrep : ∀ r z, krigingMeanReparam μ k 1 r z =
      μ + ((c * φ r / Real.sqrt (c * φ r ^ 2 + 1)) * z) • φ := fun r z ↦ by
    ext w; simp only [k, krigingMeanReparam_apply, krigingStdWeight_apply, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.prodMul_apply, smul_eq_mul, sq]; ring
  have hint_p := integrable_twoStageMax_krigingMeanReparam ν μ hk zero_le_one p
  have hint_q := integrable_twoStageMax_krigingMeanReparam ν μ hk zero_le_one q
  have hint_le : ∫ z, twoStageMax ν (krigingMeanReparam μ k 1 p z) ∂(gaussianReal 0 1) ≤
      ∫ z, (θ * twoStageMax ν (krigingMeanReparam μ k 1 q z) +
        (1 - θ) * twoStageMax ν μ) ∂(gaussianReal 0 1) :=
    integral_mono hint_p ((hint_q.const_mul θ).add (integrable_const _)) fun z ↦ by
      have hαeq : αp * z = θ * (αq * z) := by dsimp only [θ]; field_simp [hαq_pos.ne']
      rw [hrep p z, hrep q z, hαeq]; exact twoStageMax_add_mul_smul_le ν μ φ (αq * z) hθ0 hθ1
  rw [integral_add (hint_q.const_mul θ) (integrable_const _), integral_const_mul] at hint_le
  simp only [integral_const, probReal_univ, one_smul] at hint_le
  have hkg_le : jointKGDet ν μ k 1 p ≤ θ * jointKGDet ν μ k 1 q := by
    rw [jointKGDet_def, jointKGDet_def]; linarith
  nlinarith [jointKGDet_nonneg ν μ hk zero_le_one q]

/-- The design sequence `nonVacDesign` exactly maximizes the joint knowledge gradient everywhere. -/
theorem iSup_jointKG_nonVacDesign (n : ℕ) (ω : ℝ × (ℕ → ℝ)) :
    (⨆ xCand : I × I × I, jointKG nonVacEnvMeasure isGaussianProcess_nonVacGP.meanContinuousMap
        isGaussianProcess_nonVacGP.covarianceContinuousMap 1 nonVacGP nonVacDesign nonVacNoise n
        xCand ω) =
      jointKG nonVacEnvMeasure isGaussianProcess_nonVacGP.meanContinuousMap
        isGaussianProcess_nonVacGP.covarianceContinuousMap 1 nonVacGP nonVacDesign nonVacNoise n
        (nonVacDesign n ω) ω := by
  refine le_antisymm (ciSup_le fun xCand ↦ ?_)
    (le_ciSup (bddAbove_range_jointKG nonVacEnvMeasure isGaussianProcess_nonVacGP.meanContinuousMap
      (isSymmetricPSD_covarianceContinuousMap isGaussianProcess_nonVacGP) 1 nonVacGP nonVacDesign
      nonVacNoise n ω) (nonVacDesign n ω))
  rw [jointKG_def, jointKG_def, nonVacGP_covarianceContinuousMap, krigingCov_nonVacDesign,
    one_pow, nonVacDesign_apply]
  exact jointKGDet_smul_prodMul_le nonVacEnvMeasure _ nonVacFeature (by positivity)
    (by linarith [one_le_nonVacFeature xCand])
    (by linarith [nonVacFeature_le_four xCand, nonVacFeature_nonVacTop])
    (by linarith [nonVacFeature_nonVacTop])

/-- With vanishing tolerance $\eta_n = (n + 1)^{-1}$, `nonVacDesign` strictly approximates the
supremum of the joint knowledge gradient everywhere on the sample space. -/
theorem nonVac_jointKG_approx_max (n : ℕ) (ω : ℝ × (ℕ → ℝ)) :
    (⨆ xCand : I × I × I, jointKG nonVacEnvMeasure isGaussianProcess_nonVacGP.meanContinuousMap
        isGaussianProcess_nonVacGP.covarianceContinuousMap 1 nonVacGP nonVacDesign nonVacNoise n
        xCand ω) - 1 / ((n : ℝ) + 1) <
      jointKG nonVacEnvMeasure isGaussianProcess_nonVacGP.meanContinuousMap
        isGaussianProcess_nonVacGP.covarianceContinuousMap 1 nonVacGP nonVacDesign nonVacNoise n
        (nonVacDesign n ω) ω := by
  rw [iSup_jointKG_nonVacDesign]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]

/-! ### Direct Instantiation of Main Theorems (Joint Non-Vacuity) -/

/-- Joint non-vacuity of almost-sure and $L^1$ consistency for canonical optimal recommendations. -/
theorem nonVac_jointKG_consistency :
    let μn : ℕ → ℝ × (ℕ → ℝ) → C(I × I × I, ℝ) :=
      krigingMean isGaussianProcess_nonVacGP.meanContinuousMap
        isGaussianProcess_nonVacGP.covarianceContinuousMap 1 nonVacGP nonVacDesign nonVacNoise
    (∀ᵐ ω ∂nonVacProb, Tendsto
      (fun n ↦ twoStageObj nonVacEnvMeasure (nonVacGP ω) (optDesign nonVacEnvMeasure (μn n ω))
        (fun u ↦ optPolicy nonVacEnvMeasure (μn n ω, u)))
      atTop (𝓝 (⨆ x : I, ⨆ g : {g : I → I // Measurable g},
        twoStageObj nonVacEnvMeasure (nonVacGP ω) x g.1))) ∧
    Tendsto (fun n ↦ ∫ ω,
      |twoStageObj nonVacEnvMeasure (nonVacGP ω) (optDesign nonVacEnvMeasure (μn n ω))
          (fun u ↦ optPolicy nonVacEnvMeasure (μn n ω, u)) -
        (⨆ x : I, ⨆ g : {g : I → I // Measurable g},
          twoStageObj nonVacEnvMeasure (nonVacGP ω) x g.1)| ∂nonVacProb)
      atTop (𝓝 0) :=
  jointKG_consistency_optRecommendation (ℱ₀ := ⊥) bot_le measurable_nonVacGP
    isGaussianProcess_nonVacGP measurable_nonVacDesign measurable_nonVacNoise hasLaw_nonVacNoise
    (indep_bot_right _) indepFun_nonVacGP_noise iIndepFun_nonVacNoise nonVacEnvMeasure
    (fun _ ↦ measurable_const) (n₀ := 0) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n _ ↦ Filter.Eventually.of_forall fun ω ↦ (nonVac_jointKG_approx_max n ω).le)

/-- Joint non-vacuity of almost-sure uniform convergence of `jointKG` to zero on $[0, 1]^3$. -/
theorem nonVac_tendsto_ae_iSup_jointKG_zero :
    ∀ᵐ ω ∂nonVacProb, Tendsto (fun n ↦ ⨆ xCand : I × I × I,
      jointKG nonVacEnvMeasure isGaussianProcess_nonVacGP.meanContinuousMap
        isGaussianProcess_nonVacGP.covarianceContinuousMap 1 nonVacGP nonVacDesign nonVacNoise n
        xCand ω) atTop (𝓝 0) :=
  tendsto_ae_iSup_jointKG_zero (ℱ₀ := ⊥) bot_le measurable_nonVacGP isGaussianProcess_nonVacGP
    measurable_nonVacDesign measurable_nonVacNoise hasLaw_nonVacNoise (indep_bot_right _)
    indepFun_nonVacGP_noise iIndepFun_nonVacNoise nonVacEnvMeasure (fun _ ↦ measurable_const)
    (n₀ := 0) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n _ ↦ Filter.Eventually.of_forall fun ω ↦ (nonVac_jointKG_approx_max n ω).le)

/-- Joint non-vacuity of almost-sure constancy of the limiting two-stage covariance. -/
theorem nonVac_exists_limitCov_const :
    ∃ c₁ : ℝ × (ℕ → ℝ) → ℝ, Measurable c₁ ∧
      ∀ (x x' : I) (g g' : I → I), Measurable g → Measurable g' →
        nonVacProb {ω | twoStageCov nonVacEnvMeasure
          (limitCov nonVacProb (seqFiltration ⊥ bot_le nonVacGP measurable_nonVacGP nonVacDesign
            measurable_nonVacDesign nonVacNoise measurable_nonVacNoise) nonVacGP ω)
          x x' g g' = c₁ ω} = 1 :=
  exists_limitCov_const (ℱ₀ := ⊥) bot_le measurable_nonVacGP isGaussianProcess_nonVacGP
    measurable_nonVacDesign measurable_nonVacNoise hasLaw_nonVacNoise (indep_bot_right _)
    indepFun_nonVacGP_noise iIndepFun_nonVacNoise nonVacEnvMeasure (fun _ ↦ measurable_const)
    (n₀ := 0) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n _ ↦ Filter.Eventually.of_forall fun ω ↦ (nonVac_jointKG_approx_max n ω).le)

/-- Joint non-vacuity of simultaneous almost-sure equality of true and limiting objectives. -/
theorem nonVac_exists_limitMean_offset_simultaneous :
    ∃ c₂ : ℝ × (ℕ → ℝ) → ℝ, Measurable c₂ ∧
      nonVacProb {ω | ∀ (x : I) (g : I → I), Measurable g →
        twoStageObj nonVacEnvMeasure (nonVacGP ω) x g =
          twoStageObj nonVacEnvMeasure (limitMean nonVacProb (seqFiltration ⊥ bot_le nonVacGP
            measurable_nonVacGP nonVacDesign measurable_nonVacDesign nonVacNoise
            measurable_nonVacNoise) nonVacGP ω) x g + c₂ ω} = 1 :=
  exists_limitMean_offset_simultaneous (ℱ₀ := ⊥) bot_le measurable_nonVacGP
    isGaussianProcess_nonVacGP measurable_nonVacDesign measurable_nonVacNoise hasLaw_nonVacNoise
    (indep_bot_right _) indepFun_nonVacGP_noise iIndepFun_nonVacNoise nonVacEnvMeasure
    (fun _ ↦ measurable_const) (n₀ := 0) tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n _ ↦ Filter.Eventually.of_forall fun ω ↦ (nonVac_jointKG_approx_max n ω).le)

/-- Joint non-vacuity of almost-sure non-negativity of conditional-expectation `jointKG`. -/
theorem nonVac_condExp_jointKG_nonneg_ae (n : ℕ) (xCand : I × I × I) :
    let ℱ := seqFiltration ⊥ bot_le nonVacGP measurable_nonVacGP nonVacDesign
      measurable_nonVacDesign nonVacNoise measurable_nonVacNoise
    0 ≤ᵐ[nonVacProb] fun ω ↦
      nonVacProb[fun ω' ↦ twoStageMax nonVacEnvMeasure (nonVacProb[nonVacGP |
            ℱ n ⊔ MeasurableSpace.comap (hypObs nonVacGP nonVacNoise n xCand) inferInstance] ω') |
          ℱ n] ω -
        twoStageMax nonVacEnvMeasure (nonVacProb[nonVacGP | ℱ n] ω) :=
  condExp_jointKG_nonneg_ae (ℱ₀ := ⊥) bot_le measurable_nonVacGP isGaussianProcess_nonVacGP
    measurable_nonVacDesign measurable_nonVacNoise hasLaw_nonVacNoise (indep_bot_right _)
    indepFun_nonVacGP_noise iIndepFun_nonVacNoise nonVacEnvMeasure n
    (fun _ _ ↦ measurable_const) xCand

/-! ### Proof-Step Witnesses for Countable Policy Approximation -/

/-- Borel-measurable simple policies $g : [0, 1] \to [0, 1]$ taking finitely many rational values
form an uncountable set via threshold indicators $u \mapsto \mathbf{1}_{u \le t}$. -/
theorem uncountable_simple_borel_policies_unitInterval :
    ¬ Countable {g : I → I //
      Measurable g ∧ (Set.range g).Finite ∧ ∀ u, (g u : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} := by
  intro hcount
  let Φ : I → {g : I → I //
      Measurable g ∧ (Set.range g).Finite ∧ ∀ u, (g u : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} :=
    fun t ↦ ⟨fun u ↦ if u ≤ t then (1 : I) else 0,
      Measurable.ite measurableSet_Iic measurable_const measurable_const,
      ((Set.finite_singleton (0 : I)).insert (1 : I)).subset (by
        rintro _ ⟨u, rfl⟩; dsimp only; split_ifs <;> simp),
      fun u ↦ by dsimp only; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]⟩
  have hdir : ∀ a b : I, (∀ u : I, (if u ≤ a then (1 : I) else 0) = if u ≤ b then 1 else 0) →
      a ≤ b := fun a b hfun ↦ by
    have ha := hfun a; simp only [le_rfl, ↓reduceIte] at ha
    by_contra h; simp only [h, ↓reduceIte] at ha
    exact one_ne_zero (congrArg Subtype.val ha)
  have hΦ_inj : Function.Injective Φ := fun s t hst ↦
    le_antisymm (hdir s t (congrFun (congrArg Subtype.val hst)))
      (hdir t s fun u ↦ (congrFun (congrArg Subtype.val hst) u).symm)
  have hle_aleph0 : #(Set.Icc (0 : ℝ) 1) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hΦ_inj.countable
  rw [Cardinal.mk_Icc_real (zero_lt_one : (0 : ℝ) < 1)] at hle_aleph0
  exact not_lt_of_ge hle_aleph0 Cardinal.aleph0_lt_continuum

/-- There exists a nonempty compact subset of $\mathbb{R}$ disjoint from the rationals. -/
theorem exists_compact_nonempty_disjoint_rat :
    ∃ X : Set ℝ, IsCompact X ∧ X.Nonempty ∧ X ∩ Set.range ((↑) : ℚ → ℝ) = ∅ :=
  ⟨{Real.sqrt 2}, isCompact_singleton, Set.singleton_nonempty _,
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hx, q, hq⟩ ↦ irrational_sqrt_two ⟨q, hq.trans hx⟩⟩

end Papers.arxiv_2408_17387
