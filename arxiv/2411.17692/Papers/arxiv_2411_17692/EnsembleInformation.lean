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

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2411_17692.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2411_17692.SingleConnection
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.MultivariateLogNormal.Moments

/-!
# Pairwise and Multi-Synapse Ensemble Information (Propositions 2.1, 2.2, and 3)

Pairwise and multi-synapse Fenton–Wilkinson moment matching, exact conditional-shift mutual
information, analytical ensemble mutual-information formulas, context invariance, and bijective
stimulus invariance under standard Lean axioms (`arXiv:2411.17692v2`, Sections 2.2–2.3, 4.5, 5.2).

Source discrepancies: `errata_fwEnsembleCov_not_posSemidef` witnesses non-PSD `fwEnsembleCov`
(`manuscript.tex:208–236`); `prop_2_1_fwEnsembleCov`, `prop_2_2_fwMutualInfoPair`, and
`prop_3_fwMutualInfoEnsemble` carry explicit positivity hypotheses.
-/

@[expose] public section

namespace Papers.arxiv_2411_17692

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix RealInnerProductSpace
/-! ### 1. Exact quadruple expectations and synaptic weight covariances -/
private lemma measurable_mul_coord {ι : Type*} (i j : ι) :
    Measurable fun x : EuclideanSpace ℝ ι ↦ x i * x j :=
  ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)).mul
    ((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 _))
private lemma continuous_mul_coord {ι : Type*} (i j : ι) :
    Continuous fun x : EuclideanSpace ℝ ι ↦ x i * x j :=
  ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
section SinglePattern
variable {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
  {X : κ → Ω → EuclideanSpace ℝ ι} {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ} {k : κ}
/-- Square-integrability of `ω ↦ X k ω i * X k ω j` for a multivariate log-normal pattern. -/
theorem memLp_two_mul_coord
    (hX : HasLaw (X k) (TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)) P)
    (i j : ι) : MemLp (fun ω ↦ X k ω i * X k ω j) 2 P := by
  let q : EuclideanSpace ℝ ι := EuclideanSpace.single i 1 + EuclideanSpace.single i 1 +
    EuclideanSpace.single j 1 + EuclideanSpace.single j 1
  have hmem : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i * x j) 2
      (TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)) := by
    rw [memLp_two_iff_integrable_sq (continuous_mul_coord i j).aestronglyMeasurable]
    refine (TauCeti.Probability.integrable_prod_rpow_multivariateLogNormalMeasure (μ k) q
      (S k)).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_multivariateLogNormalMeasure (μ k) (S k)] with x hx
    simp only [q, PiLp.add_apply]; simp_rw [Real.rpow_add (hx _)]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp [PiLp.single_apply]; ring
  exact (memLp_map_measure_iff (continuous_mul_coord i j).aestronglyMeasurable hX.aemeasurable).mp
    (hX.map_eq.symm ▸ hmem)
/-- Exact fourth-order mixed coordinate expectation `E[X_i X_j X_m X_n]`. -/
theorem integral_quad_coord (hS : (S k).PosSemidef)
    (hX : HasLaw (X k) (TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)) P)
    (i j m n : ι) : ∫ ω, X k ω i * X k ω j * X k ω m * X k ω n ∂P =
      Real.exp ((μ k i + μ k j + μ k m + μ k n) + ((S k) i i + (S k) j j + (S k) m m +
        (S k) n n) / 2 + ((S k) i j + (S k) m n) + crossLogCov (S k) i j m n) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦ x i * x j * x m * x n :=
    ((continuous_mul_coord i j).mul ((continuous_apply m).comp (PiLp.continuous_ofLp 2 _))).mul
      ((continuous_apply n).comp (PiLp.continuous_ofLp 2 _))
  have hmap := integral_map hX.aemeasurable hcont.aestronglyMeasurable
  dsimp only at hmap; rw [← hmap, hX.map_eq]
  let q : EuclideanSpace ℝ ι := EuclideanSpace.single i 1 + EuclideanSpace.single j 1 +
    EuclideanSpace.single m 1 + EuclideanSpace.single n 1
  have h := TauCeti.Probability.integral_prod_rpow_multivariateLogNormalMeasure (μ k) q hS
  have hprod : (fun x : EuclideanSpace ℝ ι ↦ ∏ a, (x a) ^ (q a)) =ᵐ[
      TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)]
      fun x ↦ x i * x j * x m * x n := by
    filter_upwards [TauCeti.Probability.ae_pos_multivariateLogNormalMeasure (μ k) (S k)] with x hx
    simp only [q, PiLp.add_apply]; simp_rw [Real.rpow_add (hx _)]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp [PiLp.single_apply]
  rw [integral_congr_ae hprod] at h; rw [h, crossLogCov_def]; dsimp only [q]
  simp only [inner_add_left, inner_add_right, map_add, EuclideanSpace.inner_single_left, one_mul,
    conj_trivial]
  have hentry (a b : ι) : ((S k).toEuclideanLin (EuclideanSpace.single b 1)) a = (S k) a b := by
    simp [Matrix.toLpLin_apply]
  have hsymm (a b : ι) : (S k) a b = (S k) b a := by simpa using hS.isHermitian.apply b a
  simp only [hentry]; congr 1; linarith [hsymm j i, hsymm m i, hsymm m j, hsymm n i, hsymm n j,
    hsymm n m]
/-- Product of two pairwise coordinate expectations `(E[X_i X_j]) (E[X_m X_n])`. -/
theorem integral_mul_coord_mul_integral_mul_coord (hS : (S k).PosSemidef)
    (hX : HasLaw (X k) (TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)) P)
    (i j m n : ι) : (∫ ω, X k ω i * X k ω j ∂P) * (∫ ω, X k ω m * X k ω n ∂P) =
      Real.exp ((μ k i + μ k j + μ k m + μ k n) +
        ((S k) i i + (S k) j j + (S k) m m + (S k) n n) / 2 + ((S k) i j + (S k) m n)) := by
  rw [integral_mul_coord hS hX i j, integral_mul_coord hS hX m n, ← Real.exp_add, pairLogVar_def,
    pairLogVar_def]; congr 1; ring
/-- Exact single-pattern covariance between `X k ω i * X k ω j` and `X k ω m * X k ω n`. -/
theorem covariance_mul_coord [IsProbabilityMeasure P] (hS : (S k).PosSemidef)
    (hX : HasLaw (X k) (TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)) P)
    (i j m n : ι) : cov[fun ω ↦ X k ω i * X k ω j, fun ω ↦ X k ω m * X k ω n; P] =
      Real.exp ((μ k i + μ k j + μ k m + μ k n) +
        ((S k) i i + (S k) j j + (S k) m m + (S k) n n) / 2 + ((S k) i j + (S k) m n)) *
        (Real.exp (crossLogCov (S k) i j m n) - 1) := by
  rw [covariance_eq_sub (memLp_two_mul_coord hX i j) (memLp_two_mul_coord hX m n)]
  change ∫ ω, (X k ω i * X k ω j) * (X k ω m * X k ω n) ∂P - _ = _
  rw [show (fun ω ↦ (X k ω i * X k ω j) * (X k ω m * X k ω n)) =
      fun ω ↦ X k ω i * X k ω j * X k ω m * X k ω n from funext fun _ ↦ by ring,
    integral_quad_coord hS hX i j m n, integral_mul_coord_mul_integral_mul_coord hS hX i j m n,
    Real.exp_add]; ring
end SinglePattern
private lemma cov_sum_over {κ ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ} {s : Finset κ}
    (hEns : IsLogNormalPatternEnsemble P X μ S) (i j m n : ι) :
    cov[∑ k ∈ s, fun ω ↦ X k ω i * X k ω j, ∑ g ∈ s, fun ω ↦ X g ω m * X g ω n; P] =
      ∑ k ∈ s, Real.exp ((μ k i + μ k j + μ k m + μ k n) +
          ((S k) i i + (S k) j j + (S k) m m + (S k) n n) / 2 + ((S k) i j + (S k) m n)) *
        (Real.exp (crossLogCov (S k) i j m n) - 1) := by
  rw [covariance_sum_sum' (fun k _ ↦ memLp_two_mul_coord (hEns.hasLaw k) i j)
    (fun g _ ↦ memLp_two_mul_coord (hEns.hasLaw g) m n)]
  refine Finset.sum_congr rfl fun k hk ↦ (Finset.sum_eq_single k (fun g _ hgk ↦ ?_)
    (fun hk' ↦ absurd hk hk')).trans (covariance_mul_coord (hEns.posSemidef k) (hEns.hasLaw k)
    _ _ _ _)
  exact ((hEns.iIndepFun.indepFun hgk.symm).comp (measurable_mul_coord i j)
    (measurable_mul_coord m n)).covariance_eq_zero (memLp_two_mul_coord (hEns.hasLaw k) i j)
    (memLp_two_mul_coord (hEns.hasLaw g) m n)
section SingleMomentMatching
variable {κ ι η Ω : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι} {μ : κ → EuclideanSpace ℝ ι}
  {S : κ → Matrix ι ι ℝ}
/-- Square-integrability of `hebbianWeight X i j` under `IsLogNormalPatternEnsemble`. -/
theorem memLp_two_hebbianWeight (hEns : IsLogNormalPatternEnsemble P X μ S) (i j : ι) :
    MemLp (hebbianWeight X i j) 2 P :=
  hebbianWeight_def X i j ▸ memLp_finsetSum _ fun k _ ↦ memLp_two_mul_coord (hEns.hasLaw k) i j
/-- Square-integrability of `hebbianWeightExcept X l i j` under `IsLogNormalPatternEnsemble`. -/
theorem memLp_two_hebbianWeightExcept (hEns : IsLogNormalPatternEnsemble P X μ S) (l : κ)
    (i j : ι) : MemLp (hebbianWeightExcept X l i j) 2 P := by
  classical exact hebbianWeightExcept_def X l i j ▸
    memLp_finsetSum _ fun k _ ↦ memLp_two_mul_coord (hEns.hasLaw k) i j
/-- Exact covariance `Cov[w_{ij}, w_{mn}] = weightCovParam μ S i j m n` of Hebbian weights. -/
theorem covariance_hebbianWeight [IsProbabilityMeasure P]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (i j m n : ι) :
    cov[hebbianWeight X i j, hebbianWeight X m n; P] = weightCovParam μ S i j m n := by
  rw [show hebbianWeight X i j = ∑ k ∈ Finset.univ, fun ω ↦ X k ω i * X k ω j by ext ω; simp,
    show hebbianWeight X m n = ∑ g ∈ Finset.univ, fun ω ↦ X g ω m * X g ω n by ext ω; simp,
    cov_sum_over hEns i j m n, weightCovParam_def]
/-- Exact leave-one-out covariance `Cov[w_{ij/l}, w_{mn/l}] = weightCovParamExcept`. -/
theorem covariance_hebbianWeightExcept [IsProbabilityMeasure P]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (l : κ) (i j m n : ι) :
    cov[hebbianWeightExcept X l i j, hebbianWeightExcept X l m n; P] =
      weightCovParamExcept μ S l i j m n := by
  classical rw [show hebbianWeightExcept X l i j = ∑ k ∈ Finset.univ.erase l,
      fun ω ↦ X k ω i * X k ω j by ext ω; simp,
    show hebbianWeightExcept X l m n = ∑ g ∈ Finset.univ.erase l,
      fun ω ↦ X g ω m * X g ω n by ext ω; simp,
    cov_sum_over hEns i j m n, weightCovParamExcept_eq_sum_erase]
end SingleMomentMatching
/-- Strict positivity of `1 + weightCovParam / (weightM1 * weightM1)` for nonempty `κ`. -/
theorem one_add_weightCovParam_div_pos {κ ι : Type*} [Fintype κ] [Nonempty κ]
    (μ : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i j m n : ι) :
    0 < 1 + weightCovParam μ S i j m n / (weightM1 μ S i j * weightM1 μ S m n) := by
  classical
  have hprod := mul_pos (weightM1_pos μ S i j) (weightM1_pos μ S m n)
  rw [one_add_div hprod.ne']; refine div_pos ?_ hprod
  have hexp : weightM1 μ S i j * weightM1 μ S m n + weightCovParam μ S i j m n =
      (∑ k : κ, ∑ g ∈ Finset.univ.erase k, Real.exp ((μ k i + μ k j + pairLogVar (S k) i j / 2) +
        (μ g m + μ g n + pairLogVar (S g) m n / 2))) +
      ∑ k : κ, Real.exp ((μ k i + μ k j + μ k m + μ k n) + ((S k) i i + (S k) j j + (S k) m m +
        (S k) n n) / 2 + ((S k) i j + (S k) m n) + crossLogCov (S k) i j m n) := by
    rw [weightM1_def, weightM1_def, Finset.sum_mul_sum, weightCovParam_def]
    simp_rw [← Real.exp_add]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), show (μ k i + μ k j +
        pairLogVar (S k) i j / 2) + (μ k m + μ k n + pairLogVar (S k) m n / 2) =
        (μ k i + μ k j + μ k m + μ k n) + ((S k) i i + (S k) j j + (S k) m m + (S k) n n) / 2 +
        ((S k) i j + (S k) m n) by rw [pairLogVar_def, pairLogVar_def]; ring]
    set A := (μ k i + μ k j + μ k m + μ k n) +
      ((S k) i i + (S k) j j + (S k) m m + (S k) n n) / 2 + ((S k) i j + (S k) m n)
    rw [Real.exp_add A (crossLogCov (S k) i j m n)]; ring
  rw [hexp]; exact add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
/-! ### 2. Moment-matching theorems and non-PSD counterexample -/
section EnsembleMomentsAndMatching
variable {κ ι η Ω : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
  {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι} {μ : κ → EuclideanSpace ℝ ι}
  {S : κ → Matrix ι ι ℝ}
/-- Square-integrability of `hebbianEnsemble X conn` under `IsLogNormalPatternEnsemble`. -/
theorem memLp_two_hebbianEnsemble [Fintype η] (hEns : IsLogNormalPatternEnsemble P X μ S)
    (conn : η → ι × ι) : MemLp (hebbianEnsemble X conn) 2 P :=
  memLp_piLp_iff.mpr fun r ↦ memLp_two_hebbianWeight hEns (conn r).1 (conn r).2
/-- Square-integrability of `hebbianEnsembleExcept X l conn`. -/
theorem memLp_two_hebbianEnsembleExcept [Fintype η] (hEns : IsLogNormalPatternEnsemble P X μ S)
    (l : κ) (conn : η → ι × ι) : MemLp (hebbianEnsembleExcept X l conn) 2 P :=
  memLp_piLp_iff.mpr fun r ↦ memLp_two_hebbianWeightExcept hEns l (conn r).1 (conn r).2
/-- Exact Bochner mean vector of `hebbianEnsemble X conn` under `IsLogNormalPatternEnsemble`. -/
theorem integral_hebbianEnsemble [Fintype η] [IsProbabilityMeasure P]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) :
    ∫ ω, hebbianEnsemble X conn ω ∂P =
      WithLp.toLp 2 fun r ↦ weightM1 μ S (conn r).1 (conn r).2 := by
  ext r; rw [eval_integral_piLp fun s ↦ (memLp_two_hebbianWeight hEns _ _).integrable one_le_two]
  exact integral_hebbianWeight hEns (conn r).1 (conn r).2
/-- Exact covariance matrix of `P.map (hebbianEnsemble X conn)`. -/
theorem covMatrix_map_hebbianEnsemble [Finite η] [IsProbabilityMeasure P]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (conn : η → ι × ι) :
    TauCeti.covMatrix (P.map (hebbianEnsemble X conn)) =
      Matrix.of fun r s ↦ weightCovParam μ S (conn r).1 (conn r).2 (conn s).1 (conn s).2 := by
  let _ : Fintype η := Fintype.ofFinite η
  have hW := (memLp_two_hebbianEnsemble hEns conn).aestronglyMeasurable.aemeasurable
  have hc (t : η) : AEStronglyMeasurable (fun z : EuclideanSpace ℝ η ↦ z t)
      (P.map (hebbianEnsemble X conn)) :=
    ((measurable_pi_apply t).comp (WithLp.measurable_ofLp 2 _)).aestronglyMeasurable
  ext r s; rw [TauCeti.covMatrix_apply, Matrix.of_apply, covariance_map (hc r) (hc s) hW]
  exact covariance_hebbianWeight hEns (conn r).1 (conn r).2 (conn s).1 (conn s).2

/-- Forward Fenton–Wilkinson moment matching for `(fwEnsembleMean, fwEnsembleCov)`. -/
theorem prop_2_1_fwEnsembleCov [Nonempty κ] [Fintype η] [DecidableEq η] [IsProbabilityMeasure P]
    (hEns : IsLogNormalPatternEnsemble P X μ S) {conn : η → ι × ι}
    (hPSD : (fwEnsembleCov μ S conn).PosSemidef) :
    let ν := TauCeti.Probability.multivariateLogNormalMeasure
      (fwEnsembleMean μ S conn) (fwEnsembleCov μ S conn)
    (∫ x, x ∂ν = ∫ ω, hebbianEnsemble X conn ω ∂P) ∧
      (TauCeti.covMatrix ν = TauCeti.covMatrix (P.map (hebbianEnsemble X conn))) := by
  have hSymm (k : κ) : (S k).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hEns.posSemidef k).isHermitian
  have hms (a b : ι) : fwLogMean μ S a b + fwLogVar μ S a b / 2 = Real.log (weightM1 μ S a b) :=
    by rw [fwLogMean_def, fwLogVar_def]; ring
  refine ⟨by rw [TauCeti.Probability.integral_id_multivariateLogNormalMeasure _ hPSD,
    integral_hebbianEnsemble hEns conn]; ext r; simp [fwLogCov_self μ hSymm, hms,
    Real.exp_log (weightM1_pos μ S _ _)], ?_⟩
  rw [TauCeti.Probability.covMatrix_multivariateLogNormalMeasure _ hPSD,
    covMatrix_map_hebbianEnsemble hEns conn]; ext r s
  simp only [Matrix.of_apply, fwEnsembleMean_apply, fwEnsembleCov_apply, fwLogCov_self μ hSymm]
  have hM1_r := weightM1_pos μ S (conn r).1 (conn r).2
  have hM1_s := weightM1_pos μ S (conn s).1 (conn s).2
  rw [show fwLogMean μ S (conn r).1 (conn r).2 + fwLogMean μ S (conn s).1 (conn s).2 +
      (fwLogVar μ S (conn r).1 (conn r).2 + fwLogVar μ S (conn s).1 (conn s).2) / 2 =
      Real.log (weightM1 μ S (conn r).1 (conn r).2) +
        Real.log (weightM1 μ S (conn s).1 (conn s).2)
      by linarith [hms (conn r).1 (conn r).2, hms (conn s).1 (conn s).2],
    Real.exp_add, Real.exp_log hM1_r, Real.exp_log hM1_s, fwLogCov_eq_log_one_add_div,
    Real.exp_log (one_add_weightCovParam_div_pos μ S _ _ _ _)]
  field_simp [hM1_r.ne', hM1_s.ne']; ring

/-- Converse Fenton–Wilkinson pairwise parameter identification from marginal moments. -/
theorem prop_2_1_cov_matching [Nonempty κ] [IsProbabilityMeasure P]
    (hEns : IsLogNormalPatternEnsemble P X μ S) (i j m n : ι) {m₀ : EuclideanSpace ℝ (Fin 2)}
    {S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₀ : S₀.PosSemidef)
    (hmean0 : ∫ x, x 0 ∂TauCeti.Probability.multivariateLogNormalMeasure m₀ S₀ =
      ∫ ω, hebbianWeight X i j ω ∂P)
    (hmean1 : ∫ x, x 1 ∂TauCeti.Probability.multivariateLogNormalMeasure m₀ S₀ =
      ∫ ω, hebbianWeight X m n ω ∂P)
    (hvar0 : Var[fun x ↦ x 0; TauCeti.Probability.multivariateLogNormalMeasure m₀ S₀] =
      Var[hebbianWeight X i j; P])
    (hvar1 : Var[fun x ↦ x 1; TauCeti.Probability.multivariateLogNormalMeasure m₀ S₀] =
      Var[hebbianWeight X m n; P])
    (hcov01 : cov[fun x ↦ x 0, fun x ↦ x 1;
        TauCeti.Probability.multivariateLogNormalMeasure m₀ S₀] =
      cov[hebbianWeight X i j, hebbianWeight X m n; P]) :
    m₀ 0 = fwLogMean μ S i j ∧ m₀ 1 = fwLogMean μ S m n ∧ S₀ 0 0 = fwLogVar μ S i j ∧
      S₀ 1 1 = fwLogVar μ S m n ∧ S₀ 0 1 = fwLogCov μ S i j m n := by
  have hM1_ij := weightM1_pos μ S i j; have hM1_mn := weightM1_pos μ S m n
  rw [TauCeti.Probability.integral_eval_multivariateLogNormalMeasure m₀ hS₀ 0,
    integral_hebbianWeight hEns i j] at hmean0
  rw [TauCeti.Probability.integral_eval_multivariateLogNormalMeasure m₀ hS₀ 1,
    integral_hebbianWeight hEns m n] at hmean1
  have hlog0 := congrArg Real.log hmean0; rw [Real.log_exp] at hlog0
  have hlog1 := congrArg Real.log hmean1; rw [Real.log_exp] at hlog1
  have hmem (a : Fin 2) :=
    (TauCeti.Probability.memLp_two_eval_multivariateLogNormalMeasure m₀ S₀ a).aemeasurable
  have hh (a b : Fin 2) :
      m₀ a + m₀ b + (S₀ a a + S₀ b b) / 2 = (m₀ a + S₀ a a / 2) + (m₀ b + S₀ b b / 2) := by ring
  rw [← covariance_self (hmem 0), TauCeti.Probability.covariance_eval_multivariateLogNormalMeasure
    m₀ hS₀ 0 0, variance_hebbianWeight hEns i j, hh 0 0, Real.exp_add, hmean0, ← sq] at hvar0
  rw [← covariance_self (hmem 1), TauCeti.Probability.covariance_eval_multivariateLogNormalMeasure
    m₀ hS₀ 1 1, variance_hebbianWeight hEns m n, hh 1 1, Real.exp_add, hmean1, ← sq] at hvar1
  rw [TauCeti.Probability.covariance_eval_multivariateLogNormalMeasure m₀ hS₀ 0 1,
    covariance_hebbianWeight hEns i j m n, hh 0 1, Real.exp_add, hmean0, hmean1] at hcov01
  have hsol {A B x : ℝ} (hA : 0 < A) (heq : A * (Real.exp x - 1) = B) :
      x = Real.log (1 + B / A) := by
    simpa using congrArg Real.log (show Real.exp x = 1 + B / A by field_simp [hA.ne']; linarith)
  have hS00 := hsol (sq_pos_of_pos hM1_ij) hvar0; have hS11 := hsol (sq_pos_of_pos hM1_mn) hvar1
  have hm0_eq : fwLogMean μ S i j = Real.log (weightM1 μ S i j) - S₀ 0 0 / 2 := by
    rw [fwLogMean_def, hS00]; ring
  have hm1_eq : fwLogMean μ S m n = Real.log (weightM1 μ S m n) - S₀ 1 1 / 2 := by
    rw [fwLogMean_def, hS11]; ring
  exact ⟨by linarith, by linarith, hS00, hS11,
    (hsol (mul_pos hM1_ij hM1_mn) hcov01).trans (fwLogCov_eq_log_one_add_div μ S i j m n).symm⟩
end EnsembleMomentsAndMatching
/-- Explicit non-PSD counterexample for `fwEnsembleCov` on `conn = ![(0, 1), (0, 2)]`. -/
theorem errata_fwEnsembleCov_not_posSemidef :
    let s : Fin 2 → Fin 3 → ℝ := ![![8, 21 / 20, 21 / 20], ![21 / 20, 8, 21 / 20]]
    let mVal : Fin 2 → Fin 3 → ℝ := ![![1, 4, 1], ![1, 1, 64]]
    let μ : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun k ↦ WithLp.toLp 2 fun i ↦ Real.log (mVal k i)
    let S : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun k ↦ Matrix.diagonal fun i ↦ 2 * Real.log (s k i)
    let conn : Fin 2 → Fin 3 × Fin 3 := ![(0, 1), (0, 2)]
    let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 3)) :=
      Measure.pi fun k ↦ TauCeti.Probability.multivariateLogNormalMeasure (μ k) (S k)
    IsProbabilityMeasure P ∧ (∀ k, (S k).PosDef) ∧ conn 0 ≠ conn 1 ∧
      IsLogNormalPatternEnsemble P (fun k ω ↦ ω k) μ S ∧ (fwEnsembleCov μ S conn).det < 0 ∧
      ¬ (fwEnsembleCov μ S conn).PosSemidef ∧ ¬ (fwEnsembleCov μ S conn).PosDef := by
  intro s mVal μ S conn P
  have hs1 (k : Fin 2) (i : Fin 3) : 1 < s k i := by
    fin_cases k <;> fin_cases i <;> simp [s] <;> norm_num
  have hm0 (k : Fin 2) (i : Fin 3) : 0 < mVal k i := by
    fin_cases k <;> fin_cases i <;> simp [mVal]
  have hSPD (k : Fin 2) : (S k).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ mul_pos zero_lt_two (Real.log_pos (hs1 k i))
  have hSymm (k : Fin 2) : (S k).IsSymm := Matrix.isHermitian_iff_isSymm.mp (hSPD k).isHermitian
  have hexp_μ (k : Fin 2) (i : Fin 3) : Real.exp (μ k i) = mVal k i := Real.exp_log (hm0 k i)
  have hexp_S (k : Fin 2) (i : Fin 3) : Real.exp ((S k) i i / 2) = s k i := by
    dsimp only [S]; rw [Matrix.diagonal_apply_eq, mul_div_cancel_left₀ _ two_ne_zero,
      Real.exp_log (zero_lt_one.trans (hs1 k i))]
  have hoff (k : Fin 2) {a b : Fin 3} (h : a ≠ b) : (S k) a b = 0 := Matrix.diagonal_apply_ne _ h
  have hp (k : Fin 2) {a b : Fin 3} (h : a ≠ b) :
      Real.exp (pairLogVar (S k) a b / 2) = s k a * s k b := by
    rw [pairLogVar_def, hoff k h, mul_zero, add_zero, add_div, Real.exp_add, hexp_S, hexp_S]
  have ht1 (k : Fin 2) {a b : Fin 3} (hab : a ≠ b) :
      Real.exp (μ k a + μ k b + pairLogVar (S k) a b / 2) = mVal k a * mVal k b * s k a * s k b :=
    by rw [Real.exp_add, Real.exp_add, hexp_μ, hexp_μ, hp k hab]; ring
  have hM1 {b : Fin 3} (hb : (0 : Fin 3) ≠ b) : weightM1 μ S 0 b =
      mVal 0 0 * mVal 0 b * s 0 0 * s 0 b + mVal 1 0 * mVal 1 b * s 1 0 * s 1 b := by
    rw [weightM1_def, Fin.sum_univ_two, ht1 0 hb, ht1 1 hb]
  have hM2 {b : Fin 3} (hb : (0 : Fin 3) ≠ b) : weightM2 μ S 0 b =
      ((s 0 0 * s 0 b) ^ 2 - 1) * (mVal 0 0 * mVal 0 b * s 0 0 * s 0 b) ^ 2 +
        ((s 1 0 * s 1 b) ^ 2 - 1) * (mVal 1 0 * mVal 1 b * s 1 0 * s 1 b) ^ 2 := by
    have hp2 (k : Fin 2) : Real.exp (pairLogVar (S k) 0 b) = (s k 0 * s k b) ^ 2 := by
      rw [show pairLogVar (S k) 0 b = (2 : ℕ) * (pairLogVar (S k) 0 b / 2) by push_cast; ring,
        Real.exp_nat_mul, hp k hb]
    have ht2 (k : Fin 2) : Real.exp (2 * (μ k 0 + μ k b) + pairLogVar (S k) 0 b) =
        (mVal k 0 * mVal k b * s k 0 * s k b) ^ 2 := by
      rw [show 2 * (μ k 0 + μ k b) + pairLogVar (S k) 0 b = (2 : ℕ) * (μ k 0 + μ k b +
        pairLogVar (S k) 0 b / 2) by push_cast; ring, Real.exp_nat_mul, ht1 k hb]
    rw [weightM2_def, Fin.sum_univ_two, hp2 0, hp2 1, ht2 0, ht2 1]
  have hr00 : 1 + weightM2 μ S 0 1 / (weightM1 μ S 0 1) ^ 2 = 30188 / 625 := by
    rw [hM1 (by decide), hM2 (by decide)]; simp [mVal, s]; norm_num
  have hr11 : 1 + weightM2 μ S 0 2 / (weightM1 μ S 0 2) ^ 2 = 173126121 / 88360000 := by
    rw [hM1 (by decide), hM2 (by decide)]; simp [mVal, s]; norm_num
  have hr01 : 1 + weightCovParam μ S 0 1 0 2 / (weightM1 μ S 0 1 * weightM1 μ S 0 2) =
      299861 / 47000 := by
    have hcr (k : Fin 2) : Real.exp (crossLogCov (S k) 0 1 0 2) = (s k 0) ^ 2 := by
      rw [crossLogCov_def, hoff k (by decide : (0 : Fin 3) ≠ 2), hoff k (by decide : (1 : Fin 3) ≠
        0), hoff k (by decide : (1 : Fin 3) ≠ 2), add_zero, add_zero, add_zero,
        show (S k) 0 0 = (2 : ℕ) * ((S k) 0 0 / 2) by push_cast; ring, Real.exp_nat_mul, hexp_S]
    have hq (k : Fin 2) : Real.exp ((μ k 0 + μ k 1 + μ k 0 + μ k 2) + ((S k) 0 0 + (S k) 1 1 +
          (S k) 0 0 + (S k) 2 2) / 2 + ((S k) 0 1 + (S k) 0 2)) =
        (mVal k 0 * mVal k 1 * s k 0 * s k 1) * (mVal k 0 * mVal k 2 * s k 0 * s k 2) := by
      rw [hoff k (by decide : (0 : Fin 3) ≠ 1), hoff k (by decide : (0 : Fin 3) ≠ 2), add_zero,
        add_zero, show (μ k 0 + μ k 1 + μ k 0 + μ k 2) + ((S k) 0 0 + (S k) 1 1 + (S k) 0 0 +
          (S k) 2 2) / 2 = (μ k 0 + μ k 1 + pairLogVar (S k) 0 1 / 2) + (μ k 0 + μ k 2 +
          pairLogVar (S k) 0 2 / 2) by rw [pairLogVar_def, pairLogVar_def, hoff k (by decide :
          (0 : Fin 3) ≠ 1), hoff k (by decide : (0 : Fin 3) ≠ 2)]; ring,
        Real.exp_add, ht1 k (by decide), ht1 k (by decide)]
    rw [hM1 (by decide), hM1 (by decide), weightCovParam_def, Fin.sum_univ_two, hq 0, hq 1, hcr 0,
      hcr 1]; simp [mVal, s]; norm_num
  have hdet_lt : (fwEnsembleCov μ S conn).det < 0 := by
    have hl00 : Real.log (30188 / 625 : ℝ) < 6 * Real.log 2 := by
      have h := Real.log_lt_log (by norm_num) (show (30188 / 625 : ℝ) < (2 : ℝ) ^ (6 : ℕ) by
        norm_num)
      rw [Real.log_pow] at h; push_cast at h; exact h
    have hl11 : Real.log (173126121 / 88360000 : ℝ) < Real.log 2 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have hl01 : 5 / 2 * Real.log 2 < Real.log (299861 / 47000 : ℝ) := by
      have h := Real.log_lt_log (by norm_num)
        (show (2 : ℝ) ^ (5 : ℕ) < (299861 / 47000 : ℝ) ^ (2 : ℕ) by norm_num)
      rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
    rw [Matrix.det_fin_two]; simp only [fwEnsembleCov_apply, conn, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, fwLogCov_self μ hSymm,
      fwLogCov_symm μ hSymm 0 2 0 1, fwLogVar_def, fwLogCov_eq_log_one_add_div, hr00, hr11, hr01]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 30188 / 625); have := Real.log_pos one_lt_two
    have := Real.log_pos (by norm_num : (1 : ℝ) < 173126121 / 88360000)
    have := sq_pos_of_pos (Real.log_pos one_lt_two)
    nlinarith [show Real.log (30188 / 625 : ℝ) * Real.log (173126121 / 88360000 : ℝ) <
      6 * (Real.log 2) ^ 2 by nlinarith,
      show (25 / 4 : ℝ) * (Real.log 2) ^ 2 < (Real.log (299861 / 47000 : ℝ)) ^ 2 by nlinarith]
  exact ⟨inferInstance, hSPD, by decide, isLogNormalPatternEnsemble_pi μ fun k ↦
    (hSPD k).posSemidef, hdet_lt, fun h ↦ hdet_lt.not_ge h.det_nonneg,
    fun h ↦ hdet_lt.not_ge h.posSemidef.det_nonneg⟩
/-! ### 3. Conditional-shift mutual information and analytical ensemble formulas -/
/-- Measurability of `x ↦ patternPairVec x conn`. -/
theorem measurable_patternPairVec {ι η : Type*} (conn : η → ι × ι) :
    Measurable fun x : EuclideanSpace ℝ ι ↦ patternPairVec x conn :=
  (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun r ↦ measurable_mul_coord (conn r).1 (conn r).2)
/-- Stochastic independence between `hebbianEnsembleExcept X l conn` and `X l`. -/
theorem indepFun_hebbianEnsembleExcept_pattern {κ ι η Ω : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} {X : κ → Ω → EuclideanSpace ℝ ι}
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
    (hEns : IsLogNormalPatternEnsemble P X μ S) (l : κ) (conn : η → ι × ι) :
    IndepFun (hebbianEnsembleExcept X l conn) (X l) P := by
  classical
  let A : Finset κ := Finset.univ.erase l; let B : Finset κ := {l}
  have hind := hEns.iIndepFun.indepFun_finset₀ A B
    (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase l _)) hEns.aemeasurable
  let g₁ : (Π k : A, EuclideanSpace ℝ ι) → EuclideanSpace ℝ η :=
    fun y ↦ WithLp.toLp 2 fun r ↦ ∑ k : A, y k (conn r).1 * y k (conn r).2
  have hg₁ : Measurable g₁ := (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun r ↦
    Finset.measurable_sum _ fun k _ ↦ (measurable_mul_coord _ _).comp (measurable_pi_apply k))
  have hcomp := hind.comp hg₁ (measurable_pi_apply ⟨l, Finset.mem_singleton_self l⟩)
  have heq₁ : g₁ ∘ (fun ω (k : A) ↦ X k.1 ω) = hebbianEnsembleExcept X l conn := by
    ext ω r; simp only [Function.comp_apply, g₁, WithLp.ofLp_toLp, hebbianEnsembleExcept_apply,
      hebbianWeightExcept_apply, A]
    exact Finset.sum_attach (Finset.univ.erase l) fun k ↦ X k ω _ * X k ω _
  rwa [heq₁, show (fun y : Π k : B, EuclideanSpace ℝ ι ↦ y ⟨l, Finset.mem_singleton_self l⟩) ∘
    (fun ω (k : B) ↦ X k.1 ω) = X l from rfl] at hcomp

private lemma klDiv_unitGaussian_shift {η : Type*} [Fintype η] [DecidableEq η]
    {ν : Measure (EuclideanSpace ℝ η)} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (m : EuclideanSpace ℝ η) :
    (klDiv ν (multivariateGaussian m (1 : Matrix η η ℝ)) : EReal) = -multivariateDiffEntropy ν +
      ((2⁻¹ * ∫ y, ‖y - m‖ ^ 2 ∂ν +
        (Fintype.card η : ℝ) / 2 * Real.log (2 * Real.pi) : ℝ) : EReal) := by
  have hb := klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add hν m .one
  have hquad : ((1 : Matrix η η ℝ)⁻¹ * TauCeti.covMatrix ν).trace +
      ⟪(∫ y, y ∂ν) - m, (1 : Matrix η η ℝ)⁻¹.toEuclideanLin ((∫ y, y ∂ν) - m)⟫ =
      ∫ y, ‖y - m‖ ^ 2 ∂ν := by
    rw [inv_one, one_mul, Matrix.toLpLin_one 2, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix ν hν m, add_comm]
  rwa [hquad, Matrix.det_one, Real.log_one, mul_zero, add_zero] at hb

/-- Exact multivariate conditional-shift mutual-information theorem for `W ω = U ω + φ (Z ω)`. -/
theorem mutualInfoRV_add_eq_sub_multivariateDiffEntropy {η α Ω : Type*} [Fintype η]
    [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → EuclideanSpace ℝ η} {Z : Ω → α} {φ : α → EuclideanSpace ℝ η}
    (hU : AEMeasurable U P) (hZ : AEMeasurable Z P) (hind : IndepFun U Z P) (hφ : Measurable φ)
    (hU2 : MemLp U 2 P) (hW2 : MemLp (fun ω ↦ U ω + φ (Z ω)) 2 P)
    (hU_bot : InformationTheory.multivariateDiffEntropy (P.map U) ≠ ⊥) :
    (InformationTheory.mutualInfoRV (fun ω ↦ U ω + φ (Z ω)) Z P : EReal) =
      InformationTheory.multivariateDiffEntropy (P.map fun ω ↦ U ω + φ (Z ω)) -
        InformationTheory.multivariateDiffEntropy (P.map U) := by
  classical
  let W : Ω → EuclideanSpace ℝ η := fun ω ↦ U ω + φ (Z ω)
  have hW_meas : AEMeasurable W P := hU.add (hφ.comp_aemeasurable hZ)
  let μU := P.map U; let μW := P.map W; let μZ := P.map Z; let ρZW := P.map fun ω ↦ (Z ω, W ω)
  have := (Measure.isProbabilityMeasure_map_iff hU).mpr ‹_›
  have := (Measure.isProbabilityMeasure_map_iff hW_meas).mpr ‹_›
  have := (Measure.isProbabilityMeasure_map_iff hZ).mpr ‹_›
  have := (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hW_meas)).mpr ‹_›
  have hμU2 : MemLp id 2 μU := (memLp_map_measure_iff aestronglyMeasurable_id hU).mpr hU2
  have hμW2 : MemLp id 2 μW := (memLp_map_measure_iff aestronglyMeasurable_id hW_meas).mpr hW2
  set hU_val : ℝ := (multivariateDiffEntropy μU).toReal
  let G : Measure (EuclideanSpace ℝ η) := multivariateGaussian 0 (1 : Matrix η η ℝ)
  have hhU := (EReal.coe_toReal (multivariateDiffEntropy_ne_top_of_memLp_two hμU2) hU_bot).symm
  let e : α × EuclideanSpace ℝ η ≃ᵐ α × EuclideanSpace ℝ η :=
    { toFun := fun p ↦ (p.1, p.2 - φ p.1), invFun := fun p ↦ (p.1, p.2 + φ p.1)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (sub_add_cancel _ _)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (add_sub_cancel_right _ _)
      measurable_toFun := measurable_fst.prodMk (measurable_snd.sub (hφ.comp measurable_fst))
      measurable_invFun := measurable_fst.prodMk (measurable_snd.add (hφ.comp measurable_fst)) }
  have hgolden : klDiv ρZW (μZ.prod G) = mutualInfoRV W Z P + klDiv μW G := by
    have h := klDiv_fst_prod_eq_mutualInfo_add ρZW G; rwa [Measure.fst_map_prodMk₀ hZ hW_meas,
      Measure.snd_map_prodMk₀ hZ hW_meas, ← mutualInfoRV_def, mutualInfoRV_comm hZ hW_meas] at h
  have hZU_prod := (indepFun_iff_map_prod_eq_prod_map_map hZ hU).mp hind.symm
  have hρ_map : ρZW.map e = μZ ⊗ₘ Kernel.const α μU := by
    rw [Measure.compProd_const, ← hZU_prod, AEMeasurable.map_map_of_aemeasurable
      e.measurable.aemeasurable (hZ.prodMk hW_meas)]
    congr 1; funext ω; exact Prod.ext rfl (add_sub_cancel_right _ _)
  let ηG : Kernel α (EuclideanSpace ℝ η) := ⟨fun z ↦ multivariateGaussian (-φ z) 1,
    measurable_multivariateGaussian.comp ((measurable_neg.comp hφ).prodMk measurable_const)⟩
  have : IsMarkovKernel ηG :=
    ⟨fun z ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (-φ z) 1))⟩
  have hG_map : (μZ.prod G).map e = μZ ⊗ₘ ηG := by
    ext E hE; rw [Measure.map_apply e.measurable hE, Measure.prod_apply
      (hE.preimage e.measurable), Measure.compProd_apply hE]; refine lintegral_congr fun z ↦ ?_
    have hs := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ η) Matrix.PosSemidef.one (1 : Matrix η η ℝ) (-φ z)
    rw [Matrix.toLpLin_one 2, LinearMap.id_apply, zero_add, Matrix.transpose_one, mul_one,
      mul_one] at hs
    have hsh := (congrArg (G.map ·) (funext fun w ↦ sub_eq_add_neg w (φ z))).trans hs
    have hm : Measurable fun w : EuclideanSpace ℝ η ↦ w - φ z :=
      measurable_id.sub measurable_const
    change G (Prod.mk z ⁻¹' ⇑e ⁻¹' E) = (multivariateGaussian (-φ z) 1) (Prod.mk z ⁻¹' E)
    rw [← hsh, Measure.map_apply hm (hE.preimage measurable_prodMk_left)]; rfl
  have hcomp_kl : klDiv ρZW (μZ.prod G) = ∫⁻ z, klDiv μU (ηG z) ∂μZ := by
    have hkl_eq := le_antisymm (klDiv_map_le ρZW (μZ.prod G) e.measurable) (by
      simpa only [MeasurableEquiv.map_symm_map] using
        klDiv_map_le (ρZW.map e) ((μZ.prod G).map e) e.symm.measurable)
    rw [← hkl_eq, hρ_map, hG_map, TauCeti.klDiv_compProd_right]; rfl
  set c : ℝ := (Fintype.card η : ℝ) / 2 * Real.log (2 * Real.pi)
  have hbridge_U (z : α) : (klDiv μU (ηG z) : EReal) =
      ((-hU_val + (2⁻¹ * ∫ u, ‖u + φ z‖ ^ 2 ∂μU + c) : ℝ) : EReal) := by
    have hb := klDiv_unitGaussian_shift hμU2 (-φ z); rw [hhU] at hb
    simp_rw [sub_neg_eq_add] at hb; rwa [← EReal.coe_neg, ← EReal.coe_add] at hb
  have hnonneg_z (z : α) := EReal.coe_nonneg.mp (hbridge_U z ▸ EReal.coe_ennreal_nonneg _)
  have hkl_z (z : α) : klDiv μU (ηG z) =
      ENNReal.ofReal (-hU_val + (2⁻¹ * ∫ u, ‖u + φ z‖ ^ 2 ∂μU + c)) := by
    have hb := hbridge_U z; have hfin : klDiv μU (ηG z) ≠ ∞ := fun htop ↦
      EReal.coe_ne_top _ ((htop ▸ hb).symm.trans EReal.coe_ennreal_top)
    rw [← EReal.coe_ennreal_toReal hfin] at hb
    rw [← ENNReal.ofReal_toReal hfin, EReal.coe_eq_coe_iff.mp hb]
  have hmeas_sq : Measurable fun p : α × EuclideanSpace ℝ η ↦ ‖p.2 + φ p.1‖ ^ 2 :=
    (measurable_norm.comp (measurable_snd.add (hφ.comp measurable_fst))).pow_const 2
  have hnorm_W : Integrable (fun p : α × _ ↦ ‖p.2 + φ p.1‖ ^ 2) (μZ.prod μU) := by
    rw [← hZU_prod, integrable_map_measure hmeas_sq.aestronglyMeasurable (hZ.prodMk hU)]
    exact (memLp_two_iff_integrable_sq_norm hW_meas.aestronglyMeasurable).mp hW2
  have hfub : Integrable (fun z ↦ ∫ u, ‖u + φ z‖ ^ 2 ∂μU) μZ := hnorm_W.integral_prod_left
  have hint_z : Integrable (fun z ↦ -hU_val + (2⁻¹ * ∫ u, ‖u + φ z‖ ^ 2 ∂μU + c)) μZ :=
    (integrable_const (-hU_val)).add ((hfub.const_mul 2⁻¹).add (integrable_const c))
  have hfub_eq : ∫ z, (∫ u, ‖u + φ z‖ ^ 2 ∂μU) ∂μZ = ∫ w, ‖w‖ ^ 2 ∂μW := by
    have h1 := (integral_prod (fun p : α × EuclideanSpace ℝ η ↦ ‖p.2 + φ p.1‖ ^ 2) hnorm_W).symm
    have h2 := integral_map (hZ.prodMk hU) hmeas_sq.aestronglyMeasurable
    have h3 := integral_map hW_meas (measurable_norm.pow_const 2).aestronglyMeasurable
    dsimp only at h1 h2 h3; rw [h1, ← hZU_prod, h2, h3]
  have hint_val : ∫ z, (-hU_val + (2⁻¹ * ∫ u, ‖u + φ z‖ ^ 2 ∂μU + c)) ∂μZ =
      -hU_val + (2⁻¹ * ∫ w, ‖w‖ ^ 2 ∂μW + c) := by
    have ha := integral_add (integrable_const (-hU_val))
      ((hfub.const_mul 2⁻¹).add (integrable_const c))
    have hb := integral_add (hfub.const_mul 2⁻¹) (integrable_const c)
    simp only [Pi.add_apply] at ha hb; rw [ha, hb, integral_const_mul, hfub_eq, integral_const,
      integral_const, probReal_univ, one_smul, one_smul]
  have htot : mutualInfoRV W Z P + klDiv μW G =
      ENNReal.ofReal (-hU_val + (2⁻¹ * ∫ w, ‖w‖ ^ 2 ∂μW + c)) := by
    rw [← hgolden, hcomp_kl]; simp_rw [hkl_z]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_z (.of_forall hnonneg_z), hint_val]
  have htot_lt : mutualInfoRV W Z P + klDiv μW G < ∞ := htot ▸ ENNReal.ofReal_lt_top
  have hmi_fin : mutualInfoRV W Z P ≠ ∞ := (lt_of_le_of_lt le_self_add htot_lt).ne
  have hklW_fin : klDiv μW G ≠ ∞ := (lt_of_le_of_lt le_add_self htot_lt).ne
  have hbW := klDiv_unitGaussian_shift hμW2 0; simp_rw [sub_zero] at hbW
  have hW_bot : multivariateDiffEntropy μW ≠ ⊥ := fun hbot ↦ by
    rw [hbot, EReal.neg_bot, EReal.top_add_coe] at hbW
    exact hklW_fin (EReal.coe_ennreal_eq_top_iff.mp hbW)
  set hW_val : ℝ := (multivariateDiffEntropy μW).toReal
  have hhW := (EReal.coe_toReal (multivariateDiffEntropy_ne_top_of_memLp_two hμW2) hW_bot).symm
  rw [hhW, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_ennreal_toReal hklW_fin] at hbW
  have hsum_real : (mutualInfoRV W Z P).toReal + (klDiv μW G).toReal =
      -hU_val + (2⁻¹ * ∫ w, ‖w‖ ^ 2 ∂μW + c) := by
    rw [← ENNReal.toReal_add hmi_fin hklW_fin, htot,
      ENNReal.toReal_ofReal (hint_val ▸ integral_nonneg hnonneg_z)]
  have hbW' : (klDiv μW G).toReal = -hW_val + (2⁻¹ * ∫ y, ‖y‖ ^ 2 ∂μW + c) := by
    exact EReal.coe_eq_coe_iff.mp hbW
  rw [hhW, hhU, ← EReal.coe_sub, ← EReal.coe_ennreal_toReal hmi_fin,
    show (mutualInfoRV W Z P).toReal = hW_val - hU_val by
      dsimp only [hW_val, c] at hbW' hsum_real ⊢; linarith [hsum_real, hbW']]
/-- Exact conditional-shift mutual-information identity for a Hebbian synaptic ensemble. -/
theorem mutualInfoRV_hebbianEnsemble_eq_sub_multivariateDiffEntropy {κ ι η Ω : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι] [Fintype η] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : κ → Ω → EuclideanSpace ℝ ι} {μ : κ → EuclideanSpace ℝ ι}
    {S : κ → Matrix ι ι ℝ} (hEns : IsLogNormalPatternEnsemble P X μ S) (l : κ) (conn : η → ι × ι)
    (hbot : InformationTheory.multivariateDiffEntropy
      (P.map (hebbianEnsembleExcept X l conn)) ≠ ⊥) :
    (InformationTheory.mutualInfoRV (hebbianEnsemble X conn) (X l) P : EReal) =
      InformationTheory.multivariateDiffEntropy (P.map (hebbianEnsemble X conn)) -
        InformationTheory.multivariateDiffEntropy (P.map (hebbianEnsembleExcept X l conn)) := by
  have hdecomp := funext (hebbianEnsemble_eq_except_add X l conn)
  have hU := memLp_two_hebbianEnsembleExcept hEns l conn
  rw [hdecomp]; exact mutualInfoRV_add_eq_sub_multivariateDiffEntropy
    hU.aestronglyMeasurable.aemeasurable (hEns.aemeasurable l)
    (indepFun_hebbianEnsembleExcept_pattern hEns l conn) (measurable_patternPairVec conn) hU
    (hdecomp ▸ memLp_two_hebbianEnsemble hEns conn) hbot
/-- Analytical ensemble differential-entropy difference for positive-definite `fwEnsembleCov`. -/
theorem prop_3_fwMutualInfoEnsemble {κ ι η : Type*} [Fintype κ] [Fintype η] [DecidableEq η]
    {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ} {l : κ} {conn : η → ι × ι}
    (hPos : (fwEnsembleCov μ S conn).PosDef)
    (hPosExcept : (fwEnsembleCovExcept μ S l conn).PosDef) :
    InformationTheory.multivariateDiffEntropy (TauCeti.Probability.multivariateLogNormalMeasure
        (fwEnsembleMean μ S conn) (fwEnsembleCov μ S conn)) -
      InformationTheory.multivariateDiffEntropy (TauCeti.Probability.multivariateLogNormalMeasure
        (fwEnsembleMeanExcept μ S l conn) (fwEnsembleCovExcept μ S l conn)) =
      ((fwMutualInfoEnsemble μ S l conn : ℝ) : EReal) := by
  have hc_pos : 0 < (2 * Real.pi * Real.exp 1) ^ Fintype.card η :=
    pow_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) (Real.exp_pos 1)) _
  rw [PaperLib.InformationTheory.multivariateDiffEntropy_multivariateLogNormalMeasure _ hPos,
    PaperLib.InformationTheory.multivariateDiffEntropy_multivariateLogNormalMeasure _ hPosExcept,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff, Real.log_mul hc_pos.ne' hPos.det_pos.ne',
    Real.log_mul hc_pos.ne' hPosExcept.det_pos.ne', fwMutualInfoEnsemble_def]
  simp only [fwEnsembleMean_apply, fwEnsembleMeanExcept_apply]; rw [Finset.sum_sub_distrib]; ring
/-- Analytical pairwise differential-entropy difference on `conn = ![(i, j), (m, n)]`. -/
theorem prop_2_2_fwMutualInfoPair {κ ι : Type*} [Fintype κ] {μ : κ → EuclideanSpace ℝ ι}
    {S : κ → Matrix ι ι ℝ} {l : κ} {i j m n : ι}
    (hPos : (fwEnsembleCov μ S ![(i, j), (m, n)]).PosDef)
    (hPosExcept : (fwEnsembleCovExcept μ S l ![(i, j), (m, n)]).PosDef) :
    InformationTheory.multivariateDiffEntropy (TauCeti.Probability.multivariateLogNormalMeasure
        (fwEnsembleMean μ S ![(i, j), (m, n)]) (fwEnsembleCov μ S ![(i, j), (m, n)])) -
      InformationTheory.multivariateDiffEntropy (TauCeti.Probability.multivariateLogNormalMeasure
        (fwEnsembleMeanExcept μ S l ![(i, j), (m, n)])
        (fwEnsembleCovExcept μ S l ![(i, j), (m, n)])) =
      ((fwMutualInfoPair μ S l i j m n : ℝ) : EReal) := by
  rw [prop_3_fwMutualInfoEnsemble hPos hPosExcept, fwMutualInfoEnsemble_fin2_eq_pair]
/-! ### 4. Context invariance and bijective raw-stimulus invariance -/
section ContextInvariance
variable {κ ι ι' η V : Type*} [Fintype κ] {μ : κ → EuclideanSpace ℝ ι} {S : κ → Matrix ι ι ℝ}
  {μ' : κ → EuclideanSpace ℝ ι'} {S' : κ → Matrix ι' ι' ℝ} {emb : V → ι} {emb' : V → ι'}
private lemma fwLogMean_context_eq (hμ : ∀ k a, μ k (emb a) = μ' k (emb' a))
    (hS : ∀ k a b, S k (emb a) (emb b) = S' k (emb' a) (emb' b)) (a b : V) :
    fwLogMean μ S (emb a) (emb b) = fwLogMean μ' S' (emb' a) (emb' b) := by
  simp only [fwLogMean_def, weightM1_def, weightM2_def, pairLogVar_def, hμ, hS]
private lemma fwLogMeanExcept_context_eq (hμ : ∀ k a, μ k (emb a) = μ' k (emb' a))
    (hS : ∀ k a b, S k (emb a) (emb b) = S' k (emb' a) (emb' b)) (l : κ) (a b : V) :
    fwLogMeanExcept μ S l (emb a) (emb b) = fwLogMeanExcept μ' S' l (emb' a) (emb' b) := by
  classical simp only [fwLogMeanExcept_def, weightM1Except_eq_sum_erase,
    weightM2Except_eq_sum_erase, pairLogVar_def, hμ, hS]
/-- Context invariance of `fwEnsembleMean` across ambient network sizes. -/
theorem fwEnsembleMean_context_invariant (conn₀ : η → V × V)
    (hμ : ∀ k a, μ k (emb a) = μ' k (emb' a))
    (hS : ∀ k a b, S k (emb a) (emb b) = S' k (emb' a) (emb' b)) :
    fwEnsembleMean μ S (Prod.map emb emb ∘ conn₀) =
      fwEnsembleMean μ' S' (Prod.map emb' emb' ∘ conn₀) := by
  ext r; exact fwLogMean_context_eq hμ hS (conn₀ r).1 (conn₀ r).2
/-- Context invariance of `fwEnsembleCov` across ambient network sizes. -/
theorem fwEnsembleCov_context_invariant (conn₀ : η → V × V)
    (hμ : ∀ k a, μ k (emb a) = μ' k (emb' a))
    (hS : ∀ k a b, S k (emb a) (emb b) = S' k (emb' a) (emb' b)) :
    fwEnsembleCov μ S (Prod.map emb emb ∘ conn₀) =
      fwEnsembleCov μ' S' (Prod.map emb' emb' ∘ conn₀) := by
  ext r s; simp only [fwEnsembleCov_apply, Function.comp_apply, Prod.map_fst, Prod.map_snd,
    fwLogCov_def, weightCovParam_def, crossLogCov_def, hμ, hS]
/-- Context invariance of `fwEnsembleMeanExcept` across ambient network sizes. -/
theorem fwEnsembleMeanExcept_context_invariant (l : κ) (conn₀ : η → V × V)
    (hμ : ∀ k a, μ k (emb a) = μ' k (emb' a))
    (hS : ∀ k a b, S k (emb a) (emb b) = S' k (emb' a) (emb' b)) :
    fwEnsembleMeanExcept μ S l (Prod.map emb emb ∘ conn₀) =
      fwEnsembleMeanExcept μ' S' l (Prod.map emb' emb' ∘ conn₀) := by
  ext r; exact fwLogMeanExcept_context_eq hμ hS l (conn₀ r).1 (conn₀ r).2
/-- Context invariance of `fwEnsembleCovExcept` across ambient network sizes. -/
theorem fwEnsembleCovExcept_context_invariant (l : κ) (conn₀ : η → V × V)
    (hμ : ∀ k a, μ k (emb a) = μ' k (emb' a))
    (hS : ∀ k a b, S k (emb a) (emb b) = S' k (emb' a) (emb' b)) :
    fwEnsembleCovExcept μ S l (Prod.map emb emb ∘ conn₀) =
      fwEnsembleCovExcept μ' S' l (Prod.map emb' emb' ∘ conn₀) := by
  classical ext r s; simp only [fwEnsembleCovExcept_apply, Function.comp_apply, Prod.map_fst,
    Prod.map_snd, fwLogCovExcept_eq_log_one_add_div, weightCovParamExcept_eq_sum_erase,
    weightM1Except_eq_sum_erase, crossLogCov_def, pairLogVar_def, hμ, hS]
/-- Context invariance of `fwMutualInfoEnsemble` across ambient network sizes. -/
theorem fwMutualInfoEnsemble_context_invariant [Fintype η] [DecidableEq η] (l : κ)
    (conn₀ : η → V × V) (hμ : ∀ k a, μ k (emb a) = μ' k (emb' a))
    (hS : ∀ k a b, S k (emb a) (emb b) = S' k (emb' a) (emb' b)) :
    fwMutualInfoEnsemble μ S l (Prod.map emb emb ∘ conn₀) =
      fwMutualInfoEnsemble μ' S' l (Prod.map emb' emb' ∘ conn₀) := by
  rw [fwMutualInfoEnsemble_def, fwMutualInfoEnsemble_def, fwEnsembleCov_context_invariant conn₀
    hμ hS, fwEnsembleCovExcept_context_invariant l conn₀ hμ hS]; congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_; simp only [Function.comp_apply, Prod.map_fst,
    Prod.map_snd]; rw [fwLogMean_context_eq hμ hS, fwLogMeanExcept_context_eq hμ hS]
end ContextInvariance
/-- Invariance of Shannon mutual information between a Hebbian synaptic ensemble and a raw
stimulus `X_raw` related to `X l` by `e : α ≃ᵐ EuclideanSpace ℝ ι` (`X l = e ∘ X_raw`). -/
theorem mutualInfoRV_hebbianEnsemble_comp_measurableEquiv {κ ι η α Ω : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq ι] [Finite η] [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : κ → Ω → EuclideanSpace ℝ ι} {μ : κ → EuclideanSpace ℝ ι}
    {S : κ → Matrix ι ι ℝ} (hEns : IsLogNormalPatternEnsemble P X μ S) (l : κ) (conn : η → ι × ι)
    {X_raw : Ω → α} (e : α ≃ᵐ EuclideanSpace ℝ ι) (hXl : X l = e ∘ X_raw) :
    InformationTheory.mutualInfoRV (hebbianEnsemble X conn) X_raw P =
      InformationTheory.mutualInfoRV (hebbianEnsemble X conn) (X l) P := by
  let _ : Fintype η := Fintype.ofFinite η
  have hW := (memLp_two_hebbianEnsemble hEns conn).aestronglyMeasurable.aemeasurable
  have hX_raw_eq : X_raw = e.symm ∘ X l := by funext ω; simp [hXl]
  have h1 := InformationTheory.mutualInfoRV_comp_le hW (hEns.aemeasurable l)
    (measurable_id : Measurable (id : EuclideanSpace ℝ η → EuclideanSpace ℝ η)) e.symm.measurable
  have h2 := InformationTheory.mutualInfoRV_comp_le hW
    (hX_raw_eq ▸ e.symm.measurable.comp_aemeasurable (hEns.aemeasurable l))
    (measurable_id : Measurable (id : EuclideanSpace ℝ η → EuclideanSpace ℝ η)) e.measurable
  simp only [Function.id_comp, ← hX_raw_eq, ← hXl] at h1 h2; exact le_antisymm h1 h2
end Papers.arxiv_2411_17692
