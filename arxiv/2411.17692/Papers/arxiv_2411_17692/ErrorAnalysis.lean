module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinhao Fan, Shreesh P Mysore, "Quantifying
   information stored in synaptic connections rather than in firing activities of neural
   networks", arXiv:2411.17692 (v2), https://arxiv.org/abs/2411.17692v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17692.Defs
public import Papers.arxiv_2411_17692.PerturbationEntropy
public import Papers.arxiv_2411_17692.SingleConnection

import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Fenton–Wilkinson Approximation Error Analysis (Propositions S1 and S4)

Formalizes Propositions S1, S4, and Section 3 of the Supplementary Material of Xinhao Fan and
Shreesh P Mysore (`arXiv:2411.17692v2`, `manuscript.tex:536–548` and `supplementary.pdf` pp. 1–3,
7–9, included via `\includepdf` at `manuscript.tex:941`) under standard Lean axioms.

Source discrepancies: None.
-/

@[expose] public section
namespace Papers.arxiv_2411_17692
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
  PaperLib PaperLib.ProbabilityTheory PaperLib.InformationTheory
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology
local notation "Euc" => EuclideanSpace ℝ
/-! ### 1. Logarithmic pattern-pair vectors and residual quantities -/
section Defs
variable {κ ι η Ω : Type*}
/-- Logarithmic pattern-pair vector `Q^k_h = ln(x^k_{i(h)} x^k_{j(h)})` across an ensemble. -/
noncomputable def logPatternPair (X : κ → Ω → Euc ι) (conn : η → ι × ι) (k : κ) (ω : Ω) :
    Euc η := WithLp.toLp 2 fun h ↦ Real.log (X k ω (conn h).1 * X k ω (conn h).2)
/-- Definitional unfolding of `logPatternPair`. -/
theorem logPatternPair_def (X : κ → Ω → Euc ι) (conn : η → ι × ι) (k : κ) (ω : Ω) :
    logPatternPair X conn k ω = WithLp.toLp 2 fun h ↦ Real.log (X k ω (conn h).1 *
      X k ω (conn h).2) := rfl
@[simp, grind =] theorem logPatternPair_apply (X : κ → Ω → Euc ι) (conn : η → ι × ι) (k : κ)
    (ω : Ω) (h : η) : logPatternPair X conn k ω h =
      Real.log (X k ω (conn h).1 * X k ω (conn h).2) := rfl
/-- Empirical average `\bar{Q} = N⁻¹ ∑_k Q^k` of `Q^k` across patterns. -/
noncomputable def meanLogPatternPair [Fintype κ] (X : κ → Ω → Euc ι) (conn : η → ι × ι)
    (ω : Ω) : Euc η := (Fintype.card κ : ℝ)⁻¹ • ∑ k : κ, logPatternPair X conn k ω
/-- Definitional unfolding of `meanLogPatternPair`. -/
theorem meanLogPatternPair_def [Fintype κ] (X : κ → Ω → Euc ι) (conn : η → ι × ι) (ω : Ω) :
    meanLogPatternPair X conn ω =
      (Fintype.card κ : ℝ)⁻¹ • ∑ k : κ, logPatternPair X conn k ω := rfl
@[grind =] theorem meanLogPatternPair_apply [Fintype κ] (X : κ → Ω → Euc ι) (conn : η → ι × ι)
    (ω : Ω) (h : η) : meanLogPatternPair X conn ω h =
      (Fintype.card κ : ℝ)⁻¹ * ∑ k : κ, logPatternPair X conn k ω h := by
  rw [meanLogPatternPair_def, PiLp.smul_apply, smul_eq_mul]
  exact congrArg _ (map_sum (EuclideanSpace.proj (𝕜 := ℝ) h) _ _)
/-- Coordinatewise logarithm `T = ln W` of `hebbianEnsemble`. -/
noncomputable def logWeightEnsemble [Fintype κ] (X : κ → Ω → Euc ι) (conn : η → ι × ι)
    (ω : Ω) : Euc η := EuclideanSpace.coordLog (hebbianEnsemble X conn ω)
/-- Definitional unfolding of `logWeightEnsemble`. -/
theorem logWeightEnsemble_def [Fintype κ] (X : κ → Ω → Euc ι) (conn : η → ι × ι) (ω : Ω) :
    logWeightEnsemble X conn ω = EuclideanSpace.coordLog (hebbianEnsemble X conn ω) := rfl
@[simp, grind =] theorem logWeightEnsemble_apply [Fintype κ] (X : κ → Ω → Euc ι)
    (conn : η → ι × ι) (ω : Ω) (h : η) : logWeightEnsemble X conn ω h =
      Real.log (∑ k : κ, X k ω (conn h).1 * X k ω (conn h).2) := by simp [logWeightEnsemble_def]
/-- Deterministic expectation vector `∑_k E[exp(Q^k - \bar{Q})]`. -/
noncomputable def centeredExpSumExpectation [Fintype κ] [MeasurableSpace Ω] (P : Measure Ω)
    (X : κ → Ω → Euc ι) (conn : η → ι × ι) : Euc η := WithLp.toLp 2 fun h ↦
  ∑ k : κ, ∫ ω, Real.exp (logPatternPair X conn k ω h - meanLogPatternPair X conn ω h) ∂P
/-- Definitional unfolding of `centeredExpSumExpectation`. -/
theorem centeredExpSumExpectation_def [Fintype κ] [MeasurableSpace Ω] (P : Measure Ω)
    (X : κ → Ω → Euc ι) (conn : η → ι × ι) : centeredExpSumExpectation P X conn =
      WithLp.toLp 2 fun h ↦ ∑ k : κ, ∫ ω, Real.exp (logPatternPair X conn k ω h -
        meanLogPatternPair X conn ω h) ∂P := rfl
@[grind =] theorem centeredExpSumExpectation_apply [Fintype κ] [MeasurableSpace Ω]
    (P : Measure Ω) (X : κ → Ω → Euc ι) (conn : η → ι × ι) (h : η) :
    centeredExpSumExpectation P X conn h = ∑ k : κ, ∫ ω, Real.exp (logPatternPair X conn k ω h -
      meanLogPatternPair X conn ω h) ∂P := rfl
/-- Centered relative exponential fluctuation vector `ϵ`. -/
noncomputable def fwResidualEps [Fintype κ] [MeasurableSpace Ω] (P : Measure Ω)
    (X : κ → Ω → Euc ι) (conn : η → ι × ι) (ω : Ω) : Euc η := WithLp.toLp 2 fun h ↦
  ((∑ k : κ, Real.exp (logPatternPair X conn k ω h - meanLogPatternPair X conn ω h)) -
    centeredExpSumExpectation P X conn h) / centeredExpSumExpectation P X conn h
/-- Definitional unfolding of `fwResidualEps`. -/
theorem fwResidualEps_def [Fintype κ] [MeasurableSpace Ω] (P : Measure Ω) (X : κ → Ω → Euc ι)
    (conn : η → ι × ι) (ω : Ω) : fwResidualEps P X conn ω = WithLp.toLp 2 fun h ↦
      ((∑ k : κ, Real.exp (logPatternPair X conn k ω h - meanLogPatternPair X conn ω h)) -
        centeredExpSumExpectation P X conn h) / centeredExpSumExpectation P X conn h := rfl
@[grind =] theorem fwResidualEps_apply [Fintype κ] [MeasurableSpace Ω] (P : Measure Ω)
    (X : κ → Ω → Euc ι) (conn : η → ι × ι) (ω : Ω) (h : η) : fwResidualEps P X conn ω h =
      ((∑ k : κ, Real.exp (logPatternPair X conn k ω h - meanLogPatternPair X conn ω h)) -
        centeredExpSumExpectation P X conn h) / centeredExpSumExpectation P X conn h := rfl
/-- Exact mean vector `(m_{i(r)} + m_{j(r)})_{r ∈ η}` of `Q^k` under `ln x^k ~ N(m, M)`. -/
noncomputable def patternPairMean (m : Euc ι) (conn : η → ι × ι) : Euc η :=
  WithLp.toLp 2 fun h ↦ m (conn h).1 + m (conn h).2
/-- Definitional unfolding of `patternPairMean`. -/
theorem patternPairMean_def (m : Euc ι) (conn : η → ι × ι) : patternPairMean m conn =
    WithLp.toLp 2 fun h ↦ m (conn h).1 + m (conn h).2 := rfl
@[simp, grind =] theorem patternPairMean_apply (m : Euc ι) (conn : η → ι × ι) (h : η) :
    patternPairMean m conn h = m (conn h).1 + m (conn h).2 := rfl
/-- Exact covariance matrix of `Q^k` under `ln x^k ~ N(m, M)`. -/
noncomputable def patternPairCov (M : Matrix ι ι ℝ) (conn : η → ι × ι) : Matrix η η ℝ :=
  Matrix.of fun r s ↦ M (conn r).1 (conn s).1 + M (conn r).1 (conn s).2 +
    M (conn r).2 (conn s).1 + M (conn r).2 (conn s).2
/-- Definitional unfolding of `patternPairCov`. -/
theorem patternPairCov_def (M : Matrix ι ι ℝ) (conn : η → ι × ι) : patternPairCov M conn =
    Matrix.of fun r s ↦ M (conn r).1 (conn s).1 + M (conn r).1 (conn s).2 +
      M (conn r).2 (conn s).1 + M (conn r).2 (conn s).2 := rfl
@[simp, grind =] theorem patternPairCov_apply (M : Matrix ι ι ℝ) (conn : η → ι × ι) (r s : η) :
    patternPairCov M conn r s = M (conn r).1 (conn s).1 + M (conn r).1 (conn s).2 +
      M (conn r).2 (conn s).1 + M (conn r).2 (conn s).2 := rfl
private noncomputable def pairLinMat [DecidableEq ι] (conn : η → ι × ι) : Matrix η ι ℝ :=
  Matrix.of fun r i ↦ (if i = (conn r).1 then (1 : ℝ) else 0) + if i = (conn r).2 then 1 else 0
private lemma pairLinMat_spec [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (conn : η → ι × ι)
    (x : Euc ι) : (pairLinMat conn).toEuclideanLin x = patternPairMean x conn ∧
      pairLinMat conn * M * (pairLinMat conn).transpose = patternPairCov M conn :=
  ⟨by ext r; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, pairLinMat, add_mul, ite_mul,
      Finset.sum_add_distrib],
   by ext r s; simp [Matrix.mul_apply, pairLinMat, add_mul, ite_mul, Finset.sum_add_distrib,
      mul_add, mul_ite]; ring⟩
/-- `patternPairCov M conn` is positive semidefinite whenever `M` is positive semidefinite. -/
theorem patternPairCov_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (conn : η → ι × ι) :
    (patternPairCov M conn).PosSemidef := by
  classical
  let y : (η →₀ ℝ) → (ι →₀ ℝ) := fun x ↦
    x.mapDomain (fun r ↦ (conn r).1) + x.mapDomain fun r ↦ (conn r).2
  have hsp (f : ι → ℝ → ℝ) (h0 : ∀ i, f i 0 = 0) (ha : ∀ i a b, f i (a + b) = f i a + f i b)
      (x : η →₀ ℝ) : (y x).sum f =
        (x.sum fun r xr ↦ f (conn r).1 xr) + x.sum fun r xr ↦ f (conn r).2 xr := by
    rw [Finsupp.sum_add_index (fun _ _ ↦ h0 _) (fun _ _ ↦ ha _),
      Finsupp.sum_mapDomain_index h0 ha, Finsupp.sum_mapDomain_index h0 ha]
  refine ⟨by
      ext r s; have hs := fun a b ↦ hM.isHermitian.apply a b
      simp only [patternPairCov_apply, Matrix.conjTranspose_apply, star_trivial] at hs ⊢
      rw [hs (conn r).1 _, hs (conn r).2 _, hs (conn r).1 _, hs (conn r).2 _]; ring,
    fun x ↦ (hM.2 (y x)).trans_eq ?_⟩
  simp_rw [fun i (yi : ℝ) ↦ show ((y x).sum fun j yj ↦ star yi * M i j * yj) = x.sum fun s xs ↦
      star yi * (M i (conn s).1 + M i (conn s).2) * xs by
    rw [hsp _ (fun _ ↦ by ring) (fun _ _ _ ↦ by ring), ← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ ↦ by simp only [star_trivial]; ring]
  rw [hsp _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul, Finsupp.sum_add]), ← Finsupp.sum_add]
  exact Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_add.symm.trans
    (Finsupp.sum_congr fun _ _ ↦ by simp only [star_trivial, patternPairCov_apply]; ring)
end Defs
/-! ### 2. Proposition S1: Gaussian laws, integrability, decomposition, and `O(ϵ)` bound -/
section PropS1
variable {κ ι η Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : κ → Ω → Euc ι} {μ : κ → Euc ι} {S : κ → Matrix ι ι ℝ}
/-- Each `Q^k` follows `N(patternPairMean (μ k) conn, patternPairCov (S k) conn)`. -/
theorem hasLaw_logPatternPair [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) (k : κ) :
    HasLaw (logPatternPair X conn k) (multivariateGaussian
      (patternPairMean (μ k) conn) (patternPairCov (S k) conn)) P := by
  obtain ⟨hlin, hconj⟩ := pairLinMat_spec (S k) conn (μ k)
  have hlaw := (⟨(by fun_prop : Measurable _).aemeasurable, map_affine_multivariateGaussian
    (μ k) (hEns.posSemidef k) (pairLinMat conn) 0⟩ : HasLaw (fun x ↦
      (pairLinMat conn).toEuclideanLin x + 0) _ _).comp (hEns.hasLaw_coordLog k)
  rw [add_zero, hlin, hconj] at hlaw
  refine hlaw.congr (by filter_upwards [hEns.ae_pos k] with ω hω; ext r; simp [Real.log_mul
    (hω _).ne' (hω _).ne', (pairLinMat_spec (S k) conn _).1])
/-- The empirical average `\bar{Q}` follows a multivariate Gaussian law. -/
theorem hasLaw_meanLogPatternPair [Fintype κ] [Fintype ι] [DecidableEq ι] [Fintype η]
    [DecidableEq η] (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) :
    HasLaw (meanLogPatternPair X conn) (multivariateGaussian
      ((Fintype.card κ : ℝ)⁻¹ • ∑ k : κ, patternPairMean (μ k) conn)
      (((Fintype.card κ : ℝ)⁻¹) ^ 2 • ∑ k : κ, patternPairCov (S k) conn)) P := by
  let g : Euc ι → Euc η := fun x ↦ WithLp.toLp 2 fun h ↦ Real.log (x (conn h).1 * x (conn h).2)
  have hsc : HasLaw (fun z : Euc η ↦ 0 + (Fintype.card κ : ℝ)⁻¹ • z) _ _ := ⟨by fun_prop,
    map_add_smul_multivariateGaussian (∑ k : κ, patternPairMean (μ k) conn) (Matrix.posSemidef_sum
      Finset.univ fun k _ ↦ patternPairCov_posSemidef (hEns.posSemidef k) conn) 0 _⟩
  rw [zero_add] at hsc; exact (hsc.fun_comp ((hEns.iIndepFun.comp (fun _ ↦ g) fun _ ↦
    by fun_prop).hasLaw_sum_multivariateGaussian (hasLaw_logPatternPair hEns conn) fun k ↦
      patternPairCov_posSemidef (hEns.posSemidef k) conn)).congr (Filter.Eventually.of_forall
        fun _ ↦ by simp [meanLogPatternPair_def, Finset.sum_apply, g, logPatternPair_def])
private noncomputable def pairDiffMean [Fintype κ] [DecidableEq κ] (μ : κ → Euc ι)
    (conn : η → ι × ι) (k : κ) (h : η) : ℝ := ∑ m : κ,
  ((if m = k then (1 : ℝ) else 0) - (Fintype.card κ : ℝ)⁻¹) * (μ m (conn h).1 + μ m (conn h).2)
private noncomputable def pairDiffVar [Fintype κ] [DecidableEq κ] (S : κ → Matrix ι ι ℝ)
    (conn : η → ι × ι) (k : κ) (h : η) : ℝ := ∑ m : κ,
  ((if m = k then (1 : ℝ) else 0) - (Fintype.card κ : ℝ)⁻¹) ^ 2 *
    pairLogVar (S m) (conn h).1 (conn h).2
private lemma pairDiffVar_nonneg [Fintype κ] [DecidableEq κ] (hS : ∀ k, (S k).PosSemidef)
    (conn : η → ι × ι) (k : κ) (h : η) : 0 ≤ pairDiffVar S conn k h :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (sq_nonneg _) (pairLogVar_nonneg (hS m) _ _)
private lemma hasLaw_sum_const_mul_gaussianReal {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hindep : iIndepFun X P) (c : ι → ℝ)
    (hX : ∀ i, HasLaw (X i) (gaussianReal (m i) (v i)) P) :
    HasLaw (fun ω ↦ ∑ i, c i * X i ω)
      (gaussianReal (∑ i, c i * m i) (∑ i, NNReal.mk (c i ^ 2) (sq_nonneg _) * v i)) P := by
  classical
  have _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ c i * X i ω
  have hindepY : iIndepFun Y P :=
    hindep.comp (fun i x ↦ c i * x) (fun i ↦ measurable_const.mul measurable_id)
  have hY : ∀ i, HasLaw (Y i) (gaussianReal (c i * m i)
      (NNReal.mk (c i ^ 2) (sq_nonneg _) * v i)) P :=
    fun i ↦ gaussianReal_const_mul (hX i) (c i)
  have key : ∀ s : Finset ι,
      HasLaw (∑ i ∈ s, Y i) (gaussianReal (∑ i ∈ s, c i * m i)
        (∑ i ∈ s, NNReal.mk (c i ^ 2) (sq_nonneg _) * v i)) P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, gaussianReal_zero_var]
        exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert i s hi ih =>
        have hind : IndepFun (∑ j ∈ s, Y j) (Y i) P :=
          hindepY.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hY j).aemeasurable) hi
        have hadd := hind.symm.hasLaw_add (hY i) ih
        rw [gaussianReal_conv_gaussianReal] at hadd
        simpa only [Finset.sum_insert hi] using hadd
  exact (key Finset.univ).congr (Filter.Eventually.of_forall fun ω ↦ by simp [Y])
private lemma hasLaw_logPatternPair_sub_mean_coord [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) (k : κ)
    (h : η) : HasLaw (fun ω ↦ logPatternPair X conn k ω h - meanLogPatternPair X conn ω h)
      (gaussianReal (pairDiffMean μ conn k h) (pairDiffVar S conn k h).toNNReal) P := by
  let c : κ → ℝ := fun m ↦ (if m = k then 1 else 0) - (Fintype.card κ : ℝ)⁻¹
  have hsum := hasLaw_sum_const_mul_gaussianReal (hEns.iIndepFun.comp (fun _ (x : Euc ι) ↦
    Real.log (x (conn h).1 * x (conn h).2)) fun _ ↦ by fun_prop)
      c fun m ↦ hasLaw_log_mul_coord (hEns.posSemidef m) (hEns.hasLaw m) (conn h).1 (conn h).2
  rw [show (∑ i : κ, NNReal.mk (c i ^ 2) (sq_nonneg _) * (pairLogVar (S i) (conn h).1
      (conn h).2).toNNReal) = (pairDiffVar S conn k h).toNNReal from NNReal.coe_injective
    (by rw [NNReal.coe_sum, Real.coe_toNNReal _ (pairDiffVar_nonneg hEns.posSemidef conn k h)]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [NNReal.coe_mul, NNReal.coe_mk,
          Real.coe_toNNReal _ (pairLogVar_nonneg (hEns.posSemidef m) _ _)])] at hsum
  exact hsum.congr (Filter.Eventually.of_forall fun ω ↦ by simp [logPatternPair_apply,
    meanLogPatternPair_apply, c, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum])
private lemma hasLaw_exp_logPatternPair_sub_mean_coord [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) (k : κ)
    (h : η) : HasLaw (fun ω ↦ Real.exp (logPatternPair X conn k ω h -
      meanLogPatternPair X conn ω h)) (logNormalMeasure (pairDiffMean μ conn k h)
        (pairDiffVar S conn k h).toNNReal) P :=
  (⟨measurable_exp.aemeasurable, (logNormalMeasure_map_exp _ _).symm⟩ :
    HasLaw Real.exp _ _).fun_comp (hasLaw_logPatternPair_sub_mean_coord hEns conn k h)
/-- Integrability of `exp (Q^k_h - \bar{Q}_h)` under `IsLogNormalPatternEnsemble`. -/
theorem integrable_exp_logPatternPair_sub_mean [Fintype κ] [Fintype ι] [DecidableEq ι]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) (k : κ) (h : η) :
    Integrable (fun ω ↦ Real.exp (logPatternPair X conn k ω h -
      meanLogPatternPair X conn ω h)) P :=
  let _ := Classical.decEq κ
  (hasLaw_exp_logPatternPair_sub_mean_coord hEns conn k h).integrable
    ((integrable_pow_logNormalMeasure _ _ 1).congr (by filter_upwards; simp))
/-- Square-integrability of `exp (Q^k_h - \bar{Q}_h)` under `IsLogNormalPatternEnsemble`. -/
theorem memLp_two_exp_logPatternPair_sub_mean [Fintype κ] [Fintype ι] [DecidableEq ι]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) (k : κ) (h : η) : MemLp
      (fun ω ↦ Real.exp (logPatternPair X conn k ω h - meanLogPatternPair X conn ω h)) 2 P :=
  let _ := Classical.decEq κ
  (hasLaw_exp_logPatternPair_sub_mean_coord hEns conn k h).memLp
    ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (integrable_pow_logNormalMeasure _ _ 2))
/-- Strict coordinatewise positivity of `centeredExpSumExpectation` when `[Nonempty κ]`. -/
theorem centeredExpSumExpectation_pos [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) (h : η) :
    0 < centeredExpSumExpectation P X conn h := by
  classical
  rw [centeredExpSumExpectation_apply]; refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
  rw [(hasLaw_exp_logPatternPair_sub_mean_coord hEns conn k h).integral_eq,
    integral_id_logNormalMeasure]; exact Real.exp_pos _
private lemma one_add_fwResidualEps_pos [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) (ω : Ω) (h : η) :
    0 < 1 + fwResidualEps P X conn ω h := by
  have hE := centeredExpSumExpectation_pos hEns conn h
  rw [fwResidualEps_apply, one_add_div hE.ne', add_sub_cancel]
  exact div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) hE
/-- Almost-everywhere strict positivity of `1 + fwResidualEps P X conn ω h`. -/
theorem ae_one_add_fwResidualEps_pos [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) :
    ∀ᵐ ω ∂P, ∀ h : η, 0 < 1 + fwResidualEps P X conn ω h :=
  Filter.Eventually.of_forall (one_add_fwResidualEps_pos hEns conn)
/-- The relative residual `fwResidualEps P X conn · h` has expectation `0` in every coordinate. -/
theorem integral_fwResidualEps [Fintype κ] [Fintype ι] [DecidableEq ι]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) (h : η) :
    ∫ ω, fwResidualEps P X conn ω h ∂P = 0 := by
  have _ := hEns.isProbabilityMeasure; set E := centeredExpSumExpectation P X conn h
  have hi k := integrable_exp_logPatternPair_sub_mean hEns conn k h; simp_rw [fwResidualEps_apply]
  rw [integral_div, integral_sub (integrable_finsetSum _ fun k _ ↦ hi k) (integrable_const E),
    integral_finsetSum _ fun k _ ↦ hi k, ← centeredExpSumExpectation_apply, integral_const,
    probReal_univ, one_smul, sub_self, zero_div]
/-- **Proposition S1**: `ln W = \bar{Q} + ln(∑_k E[e^{Q^k - \bar{Q}}]) + ln(1 + ϵ)` a.s. -/
theorem prop_S1_decomposition [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) :
    ∀ᵐ ω ∂P, logWeightEnsemble X conn ω = meanLogPatternPair X conn ω +
      EuclideanSpace.coordLog (centeredExpSumExpectation P X conn) +
      WithLp.toLp 2 fun h ↦ Real.log (1 + fwResidualEps P X conn ω h) := by
  filter_upwards [ae_all_iff.mpr hEns.ae_pos] with ω hω; ext h
  set Qbar := meanLogPatternPair X conn ω h; set E := centeredExpSumExpectation P X conn h
  have hE := centeredExpSumExpectation_pos hEns conn h
  have h1pos := one_add_fwResidualEps_pos hEns conn ω h
  have hs : ∑ k : κ, X k ω (conn h).1 * X k ω (conn h).2 =
      Real.exp Qbar * (E * (1 + fwResidualEps P X conn ω h)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ show X k ω (conn h).1 * X k ω (conn h).2 = Real.exp Qbar *
        Real.exp (logPatternPair X conn k ω h - Qbar) by rw [← Real.exp_add, add_sub_cancel,
        logPatternPair_apply, Real.exp_log (mul_pos (hω _ _) (hω _ _))], ← Finset.mul_sum,
      fwResidualEps_apply, one_add_div hE.ne', add_sub_cancel, mul_div_cancel₀ _ hE.ne']
  simp only [PiLp.add_apply, logWeightEnsemble_apply, EuclideanSpace.coordLog_apply]
  rw [hs, Real.log_mul (Real.exp_pos Qbar).ne' (mul_pos hE h1pos).ne', Real.log_exp,
    Real.log_mul hE.ne' h1pos.ne', ← add_assoc]
private lemma abs_log_one_add_le_inv_one_sub {r u : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hu : |u| ≤ r) : |Real.log (1 + u)| ≤ (1 - r)⁻¹ * |u| := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2; have h1u : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hu0]
    exact (by linarith [Real.log_le_sub_one_of_pos h1u] : Real.log (1 + u) ≤ u).trans
      (le_mul_of_one_le_left hu0 ((one_le_inv₀ h1r).mpr (sub_le_self 1 hr.1)))
  · rw [abs_of_neg (Real.log_neg h1u (by linarith)), abs_of_neg hu0]
    exact ((Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)).trans_eq' (by rw [Real.log_inv])).trans
      ((by field_simp [h1u.ne']; ring : (1 + u)⁻¹ - 1 = (1 + u)⁻¹ * (-u)).trans_le
        (mul_le_mul_of_nonneg_right (by gcongr; linarith [(abs_le.mp hu).1]) (by linarith)))
/-- **Proposition S1 `O(ϵ)` Bound**: coordinatewise & Euclidean bounds on `ln(1 + ϵ)`. -/
theorem prop_S1_residual_bound [Fintype η] {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    {ε : Euc η} (hε : ∀ h : η, |ε h| ≤ r) :
    (∀ h : η, |Real.log (1 + ε h)| ≤ (1 - r)⁻¹ * |ε h|) ∧
      ‖(WithLp.toLp 2 fun h ↦ Real.log (1 + ε h) : Euc η)‖ ≤ (1 - r)⁻¹ * ‖ε‖ := by
  have hc := fun h ↦ abs_log_one_add_le_inv_one_sub hr (hε h)
  refine ⟨hc, le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hr.2).le)
    (norm_nonneg _))⟩
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ ↦ ?_; simp only [Real.norm_eq_abs, sq_abs]
  rw [← sq_abs (Real.log (1 + ε h)), ← sq_abs (ε h), ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hc h) 2
/-- Quantitative `L²` bound combining `prop_S1_decomposition` and `prop_S1_residual_bound`. -/
theorem prop_S1_error_norm_le [Fintype κ] [Nonempty κ] [Fintype ι] [DecidableEq ι] [Fintype η]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) {r : ℝ}
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : ∀ᵐ ω ∂P, (∀ h : η, |fwResidualEps P X conn ω h| ≤ r) →
      ‖logWeightEnsemble X conn ω - (meanLogPatternPair X conn ω +
        EuclideanSpace.coordLog (centeredExpSumExpectation P X conn))‖ ≤
          (1 - r)⁻¹ * ‖fwResidualEps P X conn ω‖ := by
  filter_upwards [prop_S1_decomposition hEns conn] with ω hdec hε
  simpa [hdec] using (prop_S1_residual_bound hr hε).2
end PropS1
/-! ### 3. Proposition S4: Log-transform differential entropy & MI convergence -/
section PropS4
variable {η : Type*} [Fintype η]
local notation "gPDF" => multivariateGaussianPDFReal
private lemma norm_sq_le_one_add_rpow {z : Euc η} {β : ℝ} (hβ : 0 < β) :
    ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ (2 + β) := by
  by_cases hz : ‖z‖ ≤ 1
  · linarith [show ‖z‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg z], rpow_nonneg (norm_nonneg z) (2 + β)]
  · linarith [rpow_two ‖z‖ ▸ rpow_le_rpow_of_exponent_le (not_le.mp hz).le
      (by linarith : (2 : ℝ) ≤ 2 + β), rpow_nonneg (norm_nonneg z) (2 + β)]
/-- Any density with finite `(2 + β)`-th moment (`β > 0`) has integrable first moments. -/
theorem integrable_coord_mul_of_rpow_moment {p : Euc η → ℝ} {β : ℝ} (hp : IsProbabilityDensity p)
    (hβ : 0 < β) (hmom : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p z) volume) (i : η) :
    Integrable (fun z ↦ z i * p z) volume := by
  refine (hp.integrable.add hmom).mono' (((continuous_apply i).comp
    (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable.mul hp.integrable.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  have hi : |z i| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
  have h1 : ‖z‖ ≤ 1 + ‖z‖ ^ (2 + β) := by
    nlinarith [sq_nonneg (‖z‖ - 1), norm_sq_le_one_add_rpow (z := z) hβ,
      rpow_nonneg (norm_nonneg z) (2 + β)]
  rw [norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg z), Pi.add_apply]; nlinarith [hp.nonneg z]
/-- Jacobian entropy formula `h(e^T) = h(T) + ∑_i E[T_i]` under bounded `(2 + β)`-th moment. -/
theorem diffEntropy_exp_transformation {p : Euc η → ℝ} {M₀ β : ℝ} (hp : IsProbabilityDensity p)
    (hM : ∀ z, p z ≤ M₀) (hβ : 0 < β) (hmom : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p z) volume) :
    multivariateDiffEntropy ((volume.withDensity fun z ↦ ENNReal.ofReal (p z)).map
      EuclideanSpace.coordExp) =
      ((shannonDiffEntropy p + ∑ i : η, ∫ z, z i * p z : ℝ) : EReal) := by
  rw [multivariateDiffEntropy_map_coordExp hp (integrable_coord_mul_of_rpow_moment hp hβ hmom)
      (integrable_mul_log_of_bounded_moment hp hM hβ hmom),
    multivariateDiffEntropy_withDensity_of_bounded_moment hp hM hβ hmom, EReal.coe_add]
private lemma gauss_pdf_props [DecidableEq η] (m : Euc η) {S : Matrix η η ℝ} (hS : S.PosDef) :
    IsProbabilityDensity (gPDF m S) ∧ (∀ {β : ℝ}, 0 < β →
      Integrable (fun z ↦ ‖z‖ ^ (2 + β) * gPDF m S z) volume) ∧ (shannonDiffEntropy (gPDF m S) =
      2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card η * S.det)) ∧
      (∀ i : η, ∫ z, z i * gPDF m S z = m i) := by
  let p := gPDF m S
  have hwd : (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) = multivariateGaussian m S := by
    rw [multivariateGaussian_eq_withDensity hS m, multivariateGaussianPDF_def]
  have hp_rn : (fun z ↦ ((multivariateGaussian m S).rnDeriv volume z).toReal) =ᵐ[volume] p :=
    (rnDeriv_multivariateGaussian hS m).mono fun _ hz ↦ by
      simp [p, hz, toReal_multivariateGaussianPDF]
  have hp : IsProbabilityDensity p := ⟨multivariateGaussianPDFReal_nonneg m S,
    (Measure.integrable_toReal_rnDeriv (μ := multivariateGaussian m S)).congr hp_rn,
    (integral_congr_ae hp_rn.symm).trans ((Measure.integral_toReal_rnDeriv
      (multivariateGaussian_absolutelyContinuous_volume m hS)).trans probReal_univ)⟩
  have hm {β : ℝ} (hβ : 0 < β) : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p z) volume := by
    have hint := (IsGaussian.memLp_id (multivariateGaussian m S) (ENNReal.ofReal (2 + β))
      (by simp)).integrable_norm_rpow (by positivity) (by simp)
    rw [ENNReal.toReal_ofReal (by positivity), ← hwd, integrable_withDensity_iff_integrable_smul'
      (measurable_multivariateGaussianPDFReal m S).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
    exact hint.congr (ae_of_all _ fun z ↦ by simp [p, ENNReal.toReal_ofReal
      (multivariateGaussianPDFReal_nonneg m S z), smul_eq_mul, mul_comm])
  have hbd : ∀ z, p z ≤ p m := fun z ↦ by
    have _ := hS.det_pos
    have hq : 0 ≤ ⟪z - m, S⁻¹.toEuclideanLin (z - m)⟫ := by
      have hm' : (S⁻¹.toEuclideanLin (z - m)).ofLp = S⁻¹.mulVec (z - m).ofLp := by
        simpa [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ (z - m)
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hm']
      simpa only [dotProduct, star_trivial, mul_comm] using
        hS.inv.posSemidef.dotProduct_mulVec_nonneg (z - m).ofLp
    simp only [p, multivariateGaussianPDFReal_def, sub_self, map_zero, inner_zero_right,
      neg_zero, zero_div, exp_zero, mul_one]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by linarith))
  refine ⟨hp, @hm, EReal.coe_eq_coe_iff.mp (by rw [
    ← multivariateDiffEntropy_withDensity_of_bounded_moment hp hbd zero_lt_one (hm zero_lt_one),
    hwd, multivariateDiffEntropy_multivariateGaussian_eq_half_log m hS]), fun i ↦ ?_⟩
  rw [← integral_eval_multivariateGaussian m S i, ← hwd,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDFReal m S
      ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [ENNReal.toReal_ofReal
    (multivariateGaussianPDFReal_nonneg m S z), smul_eq_mul, mul_comm])
/-- **Prop. S4**: `h(e^T) - h(e^{T_FW}) = (h(T) - h(T_FW)) + δ ∑_i μ_{F,i}`. -/
theorem prop_S4_error_decomposition [DecidableEq η] (m : Euc η) {S : Matrix η η ℝ}
    (hS : S.PosDef) {p : Euc η → ℝ} (μF : Euc η) {δ M₀ β : ℝ} (hp : IsProbabilityDensity p)
    (hM : ∀ z, p z ≤ M₀) (hβ : 0 < β) (hmom : Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p z) volume)
    (hmean : ∀ i : η, ∫ z, z i * p z = m i + δ * μF i) : multivariateDiffEntropy
      ((volume.withDensity fun z ↦ ENNReal.ofReal (p z)).map EuclideanSpace.coordExp) -
      multivariateDiffEntropy (TauCeti.Probability.multivariateLogNormalMeasure m S) =
      ((shannonDiffEntropy p - shannonDiffEntropy (gPDF m S) +
        δ * ∑ i : η, μF i : ℝ) : EReal) := by
  rw [diffEntropy_exp_transformation hp hM hβ hmom,
    multivariateDiffEntropy_multivariateLogNormalMeasure m hS, ← (gauss_pdf_props m hS).2.2.1,
    ← EReal.coe_sub]; congr 1; simp_rw [hmean, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
/-- First-moment convergence `∫ z, z i * p δ z → m i` under `L¹` and `(2 + β)`-th bounds. -/
theorem tendsto_coord_first_moment_of_L1_perturbation [DecidableEq η] (m : Euc η)
    {S : Matrix η η ℝ} (hS : S.PosDef) {l : Filter ℝ} (hl : l ≤ 𝓝 0) {p r : ℝ → Euc η → ℝ}
    {β K L : ℝ} (hβ : 0 < β) (hp : ∀ᶠ δ in l, IsProbabilityDensity (p δ)) (hmom : ∀ᶠ δ in l,
      Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p δ z) volume ∧ ∫ z, ‖z‖ ^ (2 + β) * p δ z ≤ K)
    (hpert : ∀ᶠ δ in l, (∀ z, p δ z = gPDF m S z + δ * r δ z) ∧ Integrable (r δ) volume ∧
      ∫ z, |r δ z| ≤ L) (i : η) : Tendsto (fun δ ↦ ∫ z, z i * p δ z) l (𝓝 (m i)) := by
  obtain ⟨hpFW, hmFW_fn, _, hmeanFW⟩ := gauss_pdf_props m hS; have hmFW := hmFW_fn hβ
  set pFW := gPDF m S; set M := ∫ z, ‖z‖ ^ (2 + β) * pFW z; set L' := max 0 L; set K' := max 0 K
  have h0 : Tendsto (fun δ : ℝ ↦ |δ| * L') l (𝓝 0) := by
    simpa using ((continuous_abs.tendsto 0).mono_left hl).mul_const L'
  have h_up : Tendsto (fun δ : ℝ ↦ |δ| * L' + (|δ| * L') ^ (β / (2 + β)) *
      (K' + M) ^ (2 / (2 + β))) l (𝓝 0) := by
    simpa [zero_rpow (by positivity : β / (2 + β) ≠ 0)] using h0.add (((continuousAt_rpow_const
      0 (β / (2 + β)) (Or.inr (by positivity))).tendsto.comp h0).mul_const _)
  suffices hsub : Tendsto (fun δ ↦ (∫ z, z i * p δ z) - m i) l (𝓝 0) by
    simpa using hsub.add_const (m i)
  refine squeeze_zero_norm' ?_ h_up
  filter_upwards [hp, hmom, hpert] with δ hpδ ⟨hm₁, hm₂⟩ ⟨hp_eq, hr_int, hr_le⟩
  have hiδ := integrable_coord_mul_of_rpow_moment hpδ hβ hm₁ i
  have hiFW := integrable_coord_mul_of_rpow_moment hpFW hβ hmFW i
  have hd_int : Integrable (fun z ↦ |δ * r δ z|) volume := (hr_int.const_mul δ).abs
  have hsq_int : Integrable (fun z ↦ |δ * r δ z| * ‖z‖ ^ 2) volume := by
    refine (hd_int.add (hm₁.add hmFW)).mono' (hd_int.aestronglyMeasurable.mul
      (continuous_norm.pow 2).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    have habs : |δ * r δ z| ≤ p δ z + pFW z :=
      (show δ * r δ z = p δ z - pFW z by linarith [hp_eq z]) ▸ (abs_sub _ _).trans
        (by rw [abs_of_nonneg (hpδ.nonneg z), abs_of_nonneg (hpFW.nonneg z)])
    rw [norm_of_nonneg (by positivity), Pi.add_apply, Pi.add_apply]
    nlinarith [norm_sq_le_one_add_rpow (z := z) hβ, rpow_nonneg (norm_nonneg z) (2 + β),
      abs_nonneg (δ * r δ z)]
  rw [Real.norm_eq_abs, ← hmeanFW i, ← integral_sub hiδ hiFW]
  have h_le1 : |∫ z, (z i * p δ z - z i * pFW z)| ≤
      |δ| * (∫ z, |r δ z|) + ∫ z, |δ * r δ z| * ‖z‖ ^ 2 := by
    rw [← show ∫ z, |δ * r δ z| = |δ| * ∫ z, |r δ z| by simp_rw [abs_mul, integral_const_mul]]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hiδ.sub hiFW).abs
      (hd_int.add hsq_int) fun z ↦ ?_).trans_eq (integral_add hd_int hsq_int))
    rw [Pi.sub_apply, Pi.add_apply, ← mul_sub, abs_mul,
      show p δ z - pFW z = δ * r δ z by linarith [hp_eq z]]
    nlinarith [show |z i| ≤ ‖z‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i,
      sq_nonneg (‖z‖ - 1), norm_nonneg z, abs_nonneg (δ * r δ z)]
  have hm_nn : 0 ≤ (∫ z, ‖z‖ ^ (2 + β) * p δ z) + M := add_nonneg (integral_nonneg fun z ↦
    mul_nonneg (by positivity) (hpδ.nonneg z)) (integral_nonneg fun z ↦ mul_nonneg (by positivity)
      (hpFW.nonneg z))
  exact h_le1.trans (add_le_add (by gcongr; exact hr_le.trans (le_max_right 0 L))
    ((integral_abs_sub_mul_norm_sq_le_moments m hS hpδ.nonneg hβ hm₁ hr_int hp_eq).trans
      (by gcongr; exacts [hr_le.trans (le_max_right 0 L), hm₂.trans (le_max_right 0 K)])))
private lemma tendsto_shannon_add_sum_first_moment [DecidableEq η] (m : Euc η) {S : Matrix η η ℝ}
    (hS : S.PosDef) {l : Filter ℝ} (hl : l ≤ 𝓝 0) {p r : ℝ → Euc η → ℝ} {M₀ β K L : ℝ}
    (hβ : 0 < β) (hp : ∀ᶠ δ in l, IsProbabilityDensity (p δ)) (hM : ∀ᶠ δ in l, ∀ z, p δ z ≤ M₀)
    (hmom : ∀ᶠ δ in l, Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p δ z) volume ∧
      ∫ z, ‖z‖ ^ (2 + β) * p δ z ≤ K) (hpert : ∀ᶠ δ in l, (∀ z, p δ z = gPDF m S z + δ * r δ z) ∧
      Integrable (r δ) volume ∧ ∫ z, |r δ z| ≤ L) :
    Tendsto (fun δ ↦ shannonDiffEntropy (p δ) + ∑ i : η, ∫ z, z i * p δ z) l
      (𝓝 (shannonDiffEntropy (gPDF m S) + ∑ i : η, m i)) :=
  (tendsto_shannonDiffEntropy_of_L1_perturbation m hS hl hβ hp hM hmom hpert).add
    (tendsto_finsetSum _ fun i _ ↦
      tendsto_coord_first_moment_of_L1_perturbation m hS hl hβ hp hmom hpert i)
/-- **Proposition S4 Limit**: under Prop. S3 hypotheses, `h(e^{T_δ}) → h(W_FW)` as `δ → 0`. -/
theorem prop_S4_tendsto_multivariateDiffEntropy_exp [DecidableEq η] (m : Euc η) {S : Matrix η η ℝ}
    (hS : S.PosDef) {l : Filter ℝ} (hl : l ≤ 𝓝 0) {p r : ℝ → Euc η → ℝ} {M₀ β K L : ℝ}
    (hβ : 0 < β) (hp : ∀ᶠ δ in l, IsProbabilityDensity (p δ)) (hM : ∀ᶠ δ in l, ∀ z, p δ z ≤ M₀)
    (hmom : ∀ᶠ δ in l, Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p δ z) volume ∧
      ∫ z, ‖z‖ ^ (2 + β) * p δ z ≤ K) (hpert : ∀ᶠ δ in l, (∀ z, p δ z = gPDF m S z + δ * r δ z) ∧
      Integrable (r δ) volume ∧ ∫ z, |r δ z| ≤ L) : Tendsto (fun δ ↦ multivariateDiffEntropy
      ((volume.withDensity fun z ↦ ENNReal.ofReal (p δ z)).map EuclideanSpace.coordExp))
      l (𝓝 (multivariateDiffEntropy (TauCeti.Probability.multivariateLogNormalMeasure m S))) := by
  rw [multivariateDiffEntropy_multivariateLogNormalMeasure m hS, ← (gauss_pdf_props m hS).2.2.1]
  refine ((continuous_coe_real_ereal.tendsto _).comp (tendsto_shannon_add_sum_first_moment
    m hS hl hβ hp hM hmom hpert)).congr' ?_
  filter_upwards [hp, hM, hmom] with δ hpδ hMδ ⟨hm₁, _⟩
  exact (diffEntropy_exp_transformation hpδ hMδ hβ hm₁).symm
/-- **Mutual Information Error Vanishing**: `h(e^{T_δ}) - h(e^{T_{/l, δ}}) → fwMutualInfoEnsemble`
under Proposition S3 hypotheses around positive-definite Fenton–Wilkinson covariances. -/
theorem tendsto_approx_mutualInfo_error {κ ι : Type*} [Fintype κ] [DecidableEq η]
    (μ : κ → Euc ι) (S : κ → Matrix ι ι ℝ) (l : κ) (conn : η → ι × ι)
    (hPos : (fwEnsembleCov μ S conn).PosDef) (hPosEx : (fwEnsembleCovExcept μ S l conn).PosDef)
    {lf : Filter ℝ} (hlf : lf ≤ 𝓝 0) {p r pExcept rExcept : ℝ → Euc η → ℝ}
    {M₀ β K L M₀Ex βEx KEx LEx : ℝ} (hβ : 0 < β) (hβEx : 0 < βEx)
    (hp : ∀ᶠ δ in lf, IsProbabilityDensity (p δ)) (hM : ∀ᶠ δ in lf, ∀ z, p δ z ≤ M₀)
    (hmom : ∀ᶠ δ in lf, Integrable (fun z ↦ ‖z‖ ^ (2 + β) * p δ z) volume ∧
      ∫ z, ‖z‖ ^ (2 + β) * p δ z ≤ K) (hpert : ∀ᶠ δ in lf, (∀ z, p δ z =
      gPDF (fwEnsembleMean μ S conn) (fwEnsembleCov μ S conn) z + δ * r δ z) ∧
      Integrable (r δ) volume ∧ ∫ z, |r δ z| ≤ L)
    (hpEx : ∀ᶠ δ in lf, IsProbabilityDensity (pExcept δ)) (hMEx : ∀ᶠ δ in lf, ∀ z,
      pExcept δ z ≤ M₀Ex) (hmomEx : ∀ᶠ δ in lf, Integrable (fun z ↦ ‖z‖ ^ (2 + βEx) *
      pExcept δ z) volume ∧ ∫ z, ‖z‖ ^ (2 + βEx) * pExcept δ z ≤ KEx)
    (hpertEx : ∀ᶠ δ in lf, (∀ z, pExcept δ z = gPDF (fwEnsembleMeanExcept μ S l conn)
      (fwEnsembleCovExcept μ S l conn) z + δ * rExcept δ z) ∧ Integrable (rExcept δ) volume ∧
      ∫ z, |rExcept δ z| ≤ LEx) : Tendsto (fun δ ↦ multivariateDiffEntropy
        ((volume.withDensity fun z ↦ ENNReal.ofReal (p δ z)).map EuclideanSpace.coordExp) -
        multivariateDiffEntropy ((volume.withDensity fun z ↦
          ENNReal.ofReal (pExcept δ z)).map EuclideanSpace.coordExp))
      lf (𝓝 ((fwMutualInfoEnsemble μ S l conn : ℝ) : EReal)) := by
  set m := fwEnsembleMean μ S conn; set Sfw := fwEnsembleCov μ S conn
  set mEx := fwEnsembleMeanExcept μ S l conn; set SfwEx := fwEnsembleCovExcept μ S l conn
  have hlim_eq : (shannonDiffEntropy (gPDF m Sfw) + ∑ i : η, m i) -
      (shannonDiffEntropy (gPDF mEx SfwEx) + ∑ i : η, mEx i) =
      fwMutualInfoEnsemble μ S l conn := by
    have hc : 0 < (2 * Real.pi * Real.exp 1) ^ Fintype.card η := by positivity
    rw [(gauss_pdf_props m hPos).2.2.1, (gauss_pdf_props mEx hPosEx).2.2.1, Real.log_mul hc.ne'
      hPos.det_pos.ne', Real.log_mul hc.ne' hPosEx.det_pos.ne', fwMutualInfoEnsemble_def]
    simp only [m, mEx, fwEnsembleMean_apply, fwEnsembleMeanExcept_apply]
    rw [Finset.sum_sub_distrib]; ring
  refine ((continuous_coe_real_ereal.tendsto _).comp (hlim_eq ▸
    (tendsto_shannon_add_sum_first_moment m hPos hlf hβ hp hM hmom hpert).sub
      (tendsto_shannon_add_sum_first_moment mEx hPosEx hlf hβEx hpEx hMEx hmomEx
        hpertEx))).congr' ?_
  filter_upwards [hp, hM, hmom, hpEx, hMEx, hmomEx] with δ hpδ hMδ ⟨hm₁, _⟩ hpExδ hMExδ ⟨hmEx₁, _⟩
  simp only [Function.comp_apply]; rw [diffEntropy_exp_transformation hpδ hMδ hβ hm₁,
    diffEntropy_exp_transformation hpExδ hMExδ hβEx hmEx₁, ← EReal.coe_sub]
end PropS4
/-! ### 4. Section 3: Principal-variance bounds on individual-pattern fluctuations -/
section PrincipalVariance
variable {κ ι η Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
  {X : κ → Ω → Euc ι} {μ : κ → Euc ι} {S : κ → Matrix ι ι ℝ}
private lemma pairLogVar_le_four_mul_of_principalBound {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {lam : ℝ} (hlam : ∀ v : Euc ι, ⟪v, M.toEuclideanLin v⟫ ≤ lam * ‖v‖ ^ 2) (i j : ι) :
    pairLogVar M i j ≤ 4 * lam := by
  let q : Euc ι := EuclideanSpace.single i 1 + EuclideanSpace.single j 1
  have hentry (a b : ι) : (M.toEuclideanLin (EuclideanSpace.single b (1 : ℝ))) a = M a b := by
    simp [Matrix.toLpLin_apply]
  have hsymm : M j i = M i j := by simpa using hM.isHermitian.apply i j
  have hlam0 : 0 ≤ lam := by
    have hnn : 0 ≤ ⟪EuclideanSpace.single i (1 : ℝ),
        M.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))⟫ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        dotProduct_comm] using hM.dotProduct_mulVec_nonneg (EuclideanSpace.single i (1 : ℝ)).ofLp
    simpa [PiLp.norm_single] using hnn.trans (hlam (EuclideanSpace.single i (1 : ℝ)))
  rw [← show ⟪q, M.toEuclideanLin q⟫ = pairLogVar M i j by
    simp only [q, inner_add_left, inner_add_right, map_add, EuclideanSpace.inner_single_left,
      one_mul, conj_trivial, hentry, hsymm, pairLogVar_def]; ring]
  have hq : ‖q‖ ≤ 2 := (norm_add_le _ _).trans_eq (by simp [PiLp.norm_single]; norm_num)
  exact (hlam q).trans ((mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg q] : ‖q‖ ^ 2 ≤ 4)
    hlam0).trans_eq (mul_comm lam 4))
/-- Under `Var[⟨v, ln x^k⟩] ≤ lam * ‖v‖²`, every `Q^k_h` has variance at most `4 * lam`. -/
theorem variance_logPatternPair_le (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι)
    {lam : ℝ} (hlam : ∀ k : κ, ∀ v : Euc ι, ⟪v, (S k).toEuclideanLin v⟫ ≤ lam * ‖v‖ ^ 2)
    (k : κ) (h : η) : Var[fun ω ↦ logPatternPair X conn k ω h; P] ≤ 4 * lam := by
  rw [show (fun ω ↦ logPatternPair X conn k ω h) = fun ω ↦ Real.log (X k ω (conn h).1 *
      X k ω (conn h).2) from rfl, (hasLaw_log_mul_coord (hEns.posSemidef k) (hEns.hasLaw k)
      (conn h).1 (conn h).2).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _
      (pairLogVar_nonneg (hEns.posSemidef k) _ _)]
  exact pairLogVar_le_four_mul_of_principalBound (hEns.posSemidef k) (hlam k) _ _
/-- **Section 3 Principal-Variance Bound**: `Var[Q^k_h - \bar{Q}_h] ≤ 4 * lam`. -/
theorem variance_logPatternPair_sub_mean_le [Fintype κ]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) {lam : ℝ}
    (hlam : ∀ k : κ, ∀ v : Euc ι, ⟪v, (S k).toEuclideanLin v⟫ ≤ lam * ‖v‖ ^ 2) (k : κ) (h : η) :
    Var[fun ω ↦ logPatternPair X conn k ω h - meanLogPatternPair X conn ω h; P] ≤ 4 * lam := by
  classical
  have hN : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨k⟩)
  have h1 : ∑ m : κ, ((if m = k then (1 : ℝ) else 0) - (Fintype.card κ : ℝ)⁻¹) ^ 2 ≤ 1 := by
    simp_rw [show ∀ m : κ, ((if m = k then (1 : ℝ) else 0) - (Fintype.card κ : ℝ)⁻¹) ^ 2 =
        (if m = k then (1 : ℝ) else 0) - 2 * (Fintype.card κ : ℝ)⁻¹ * (if m = k then (1 : ℝ)
          else 0) + ((Fintype.card κ : ℝ)⁻¹) ^ 2 from fun _ ↦ by split_ifs <;> ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      show (Fintype.card κ : ℝ) * ((Fintype.card κ : ℝ)⁻¹) ^ 2 = (Fintype.card κ : ℝ)⁻¹ by
        rw [sq, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]]; linarith [inv_pos.mpr hN]
  rw [(hasLaw_logPatternPair_sub_mean_coord hEns conn k h).variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ (pairDiffVar_nonneg hEns.posSemidef conn k h), pairDiffVar]
  refine ((Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
    (pairLogVar_le_four_mul_of_principalBound (hEns.posSemidef m) (hlam m) _ _) (sq_nonneg _))
    |>.trans_eq (Finset.sum_mul _ _ _).symm).trans ?_
  rw [mul_comm]; exact mul_le_of_le_one_right ((pairLogVar_nonneg (hEns.posSemidef k) (conn h).1
    (conn h).2).trans (pairLogVar_le_four_mul_of_principalBound (hEns.posSemidef k) (hlam k) _ _))
    h1
/-- **Section 3 Residual Norm Bound**: expected squared `L²` residual is `≤ |η| (e^{4 λ} - 1)`. -/
theorem integral_sq_norm_patternResidual_le [Fintype κ] [Fintype η]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) {lam : ℝ}
    (hlam : ∀ k : κ, ∀ v : Euc ι, ⟪v, (S k).toEuclideanLin v⟫ ≤ lam * ‖v‖ ^ 2) (k : κ) :
    ∫ ω, ∑ h : η, ((Real.exp (logPatternPair X conn k ω h - meanLogPatternPair X conn ω h) -
      ∫ ω', Real.exp (logPatternPair X conn k ω' h - meanLogPatternPair X conn ω' h) ∂P) /
      ∫ ω', Real.exp (logPatternPair X conn k ω' h - meanLogPatternPair X conn ω' h) ∂P) ^ 2 ∂P ≤
      (Fintype.card η : ℝ) * (Real.exp (4 * lam) - 1) := by
  classical
  have _ := hEns.isProbabilityMeasure; let U : η → Ω → ℝ := fun h ω ↦
    Real.exp (logPatternPair X conn k ω h - meanLogPatternPair X conn ω h)
  rw [integral_finsetSum Finset.univ fun h _ ↦ by
    have hm := memLp_two_exp_logPatternPair_sub_mean hEns conn k h
    simpa only [div_pow, Pi.sub_apply, U] using ((memLp_two_iff_integrable_sq
      (hm.aestronglyMeasurable.sub aestronglyMeasurable_const)).mp
        (hm.sub (memLp_const _))).div_const _]
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp (4 * lam) - 1) fun h _ ↦ ?_).trans_eq
    (by simp [mul_sub])
  have hlaw := hasLaw_exp_logPatternPair_sub_mean_coord hEns conn k h
  have hmem := memLp_two_exp_logPatternPair_sub_mean hEns conn k h; set E := ∫ ω', U h ω' ∂P
  have hE_eq : E = Real.exp (pairDiffMean μ conn k h + (pairDiffVar S conn k h).toNNReal / 2) :=
    hlaw.integral_eq.trans (integral_id_logNormalMeasure _ _)
  have hvar : ∫ ω, (U h ω - E) ^ 2 ∂P =
      (Real.exp (pairDiffVar S conn k h).toNNReal - 1) * E ^ 2 := by
    rw [(variance_eq_integral hmem.aestronglyMeasurable.aemeasurable).symm, hlaw.variance_eq,
      variance_id_logNormalMeasure, hE_eq, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [show (fun ω ↦ ((U h ω - E) / E) ^ 2) = fun ω ↦ (U h ω - E) ^ 2 * (E ^ 2)⁻¹ from
    funext fun _ ↦ by rw [div_pow, div_eq_mul_inv], integral_mul_const, hvar, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (hE_eq ▸ Real.exp_pos _).ne'), mul_one]
  have hv := variance_logPatternPair_sub_mean_le hEns conn hlam k h
  rw [(hasLaw_logPatternPair_sub_mean_coord hEns conn k h).variance_eq,
    variance_id_gaussianReal] at hv; exact sub_le_sub_right (Real.exp_le_exp.mpr hv) 1
end PrincipalVariance
/-- Joint non-vacuity witness on `N = 2, d = 2, η = Fin 2` (`μ k = 0`, `S k = 1`, `lam = 1`). -/
theorem errorAnalysis_intendedDomain_witness :
    let μ : Fin 2 → Euc (Fin 2) := 0; let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let conn : Fin 2 → Fin 2 × Fin 2 := ![(0, 1), (1, 0)]
    let P : Measure (Fin 2 → Euc (Fin 2)) := Measure.pi fun k ↦
      TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)
    let X : Fin 2 → (Fin 2 → Euc (Fin 2)) → Euc (Fin 2) := fun k ω ↦ ω k
    IsLogNormalPatternEnsemble P X μ S ∧ (∀ h : Fin 2, 0 < centeredExpSumExpectation P X conn h) ∧
      (∀ h : Fin 2, ∫ ω, fwResidualEps P X conn ω h ∂P = 0) ∧
      (∀ k : Fin 2, ∀ v : Euc (Fin 2), ⟪v, (S k).toEuclideanLin v⟫ ≤ (1 : ℝ) * ‖v‖ ^ 2) ∧
      (∀ k h : Fin 2, Var[fun ω ↦ logPatternPair X conn k ω h -
        meanLogPatternPair X conn ω h; P] ≤ 4) ∧
      (∫ ω, ∑ h : Fin 2, ((Real.exp (logPatternPair X conn 0 ω h - meanLogPatternPair X conn ω h)
        - ∫ ω', Real.exp (logPatternPair X conn 0 ω' h - meanLogPatternPair X conn ω' h) ∂P) /
        ∫ ω', Real.exp (logPatternPair X conn 0 ω' h - meanLogPatternPair X conn ω' h) ∂P) ^ 2
        ∂P ≤ (2 : ℝ) * (Real.exp 4 - 1)) := by
  intro μ S conn P X; have hEns := isLogNormalPatternEnsemble_pi μ fun _ : Fin 2 ↦ .one
  have hlam : ∀ k : Fin 2, ∀ v : Euc (Fin 2), ⟪v, (S k).toEuclideanLin v⟫ ≤ (1 : ℝ) * ‖v‖ ^ 2 :=
    fun _ v ↦ by simp [S]
  refine ⟨hEns, fun h ↦ centeredExpSumExpectation_pos hEns conn h,
    fun h ↦ integral_fwResidualEps hEns conn h, hlam, fun k h ↦
      (variance_logPatternPair_sub_mean_le hEns conn hlam k h).trans_eq (by norm_num),
    by simpa using integral_sq_norm_patternResidual_le (η := Fin 2) hEns conn hlam 0⟩
end Papers.arxiv_2411_17692
