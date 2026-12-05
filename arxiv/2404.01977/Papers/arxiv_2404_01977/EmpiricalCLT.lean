module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01977.Assumptions
public import Papers.arxiv_2404_01977.OlsEstimationRate
public import Papers.arxiv_2404_01977.PopulationCLT
public import Papers.arxiv_2404_01977.SandwichConsistency
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Papers.arxiv_2404_01977.MatrixSquareRootSlutsky
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Empirical Studentized OLS Central Limit Theorem (`\label{CLTmixing-reg}` part (b))

Formalization of the empirical studentized ordinary least squares pivot `empOlsPivot` and
Theorem 2.1(b) (`\label{CLTmixing-reg}` part (b)) from Jing Lei, Kehui Chen, and Haeun Moon,
"Least Squares Inference for Data with Network Dependency" (`arXiv:2404.01977v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_01977.empOlsPivot`,
  `Papers.arxiv_2404_01977.measurable_empOlsPivot`: empirical studentized OLS pivot
  $(\widehat{X^{\mathsf{T}} \Sigma X})^{-1/2} (X^{\mathsf{T}} X) (\hat{\beta} - \beta)$ and its
  measurability.
- `Papers.arxiv_2404_01977.tendstoInDistribution_empOlsPivot_at_truncRadiusConst`,
  `Papers.arxiv_2404_01977.tendstoInDistribution_empOlsPivot`,
  `Papers.arxiv_2404_01977.tendstoInDistribution_empOlsPivot_graph`: empirical studentized OLS
  central limit theorem (`\label{CLTmixing-reg}` part (b)) on general network distances and
  shortest-path graph distances.

## Source correspondence

From `OLSnetwork.tex` (`arXiv:2404.01977v1`), Section 2 and
Appendix A.2:

- `\label{CLTmixing-reg}` part (b): `empOlsPivot`,
  `tendstoInDistribution_empOlsPivot_at_truncRadiusConst`, `tendstoInDistribution_empOlsPivot`,
  `tendstoInDistribution_empOlsPivot_graph`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2404_01977

/-- Empirical studentized OLS pivot
$(\widehat{X^{\mathsf{T}} \Sigma X})^{-1/2} (X^{\mathsf{T}} X) (\hat{\beta} - \beta)$
constructed from `sandwichMatrix` at truncation radius `m`. -/
noncomputable def empOlsPivot {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (β : Fin p → ℝ) (ω : Ω n) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2
    (((CFC.sqrt (sandwichMatrix d X Y n m ω))⁻¹ *
      ProbabilityTheory.gramMatrix (X n)) *ᵥ
      (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β))

lemma empOlsPivot_def {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (β : Fin p → ℝ) (ω : Ω n) :
    empOlsPivot d X Y m β ω =
      WithLp.toLp 2
        (((CFC.sqrt (sandwichMatrix d X Y n m ω))⁻¹ *
          ProbabilityTheory.gramMatrix (X n)) *ᵥ
          (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)) := rfl

@[simp, grind =]
theorem empOlsPivot_apply {p n : ℕ} {Ω : ℕ → Type*}
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    (Y : ∀ k, Ω k → Fin k → ℝ) (m : ℝ≥0∞) (β : Fin p → ℝ) (ω : Ω n) (j : Fin p) :
    (empOlsPivot d X Y m β ω) j =
      (((CFC.sqrt (sandwichMatrix d X Y n m ω))⁻¹ *
        ProbabilityTheory.gramMatrix (X n)) *ᵥ
        (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)) j := rfl

/-- Measurability of `empOlsPivot` whenever coordinates of `Y n` are measurable. -/
theorem measurable_empOlsPivot {p : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (d : ∀ k, Fin k → Fin k → ℝ≥0∞) (X : ∀ k, Matrix (Fin k) (Fin p) ℝ)
    {Y : ∀ k, Ω k → Fin k → ℝ} (n : ℕ) (hY : ∀ i, Measurable (fun ω ↦ Y n ω i))
    (m : ℝ≥0∞) (β : Fin p → ℝ) :
    Measurable (empOlsPivot (n := n) d X Y m β) := by
  have hSMeas : Measurable (sandwichMatrix d X Y n m) :=
    measurable_sandwichMatrix d X n hY m
  have hSqrtMeas : Measurable (CFC.sqrt : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin p) ℝ) :=
    CFC.measurable_sqrt
  have hInvMeas : Measurable (fun ω ↦
      (CFC.sqrt (sandwichMatrix d X Y n m ω))⁻¹ * ProbabilityTheory.gramMatrix (X n)) :=
    (continuous_id.matrix_mul continuous_const).measurable.comp
      ((TauCeti.measurable_matrix_inv.comp hSqrtMeas).comp hSMeas)
  have hEstCont : Continuous (fun y : Fin n → ℝ ↦
      ((ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ ((X n)ᵀ *ᵥ y)) - β) := by
    refine Continuous.sub (continuous_pi fun j ↦ ?_) continuous_const
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  have hEstMeas : Measurable (fun ω ↦ ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β) := by
    have hEq : (fun ω ↦ ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β) =
        (fun y : Fin n → ℝ ↦
          ((ProbabilityTheory.gramMatrix (X n))⁻¹ *ᵥ ((X n)ᵀ *ᵥ y)) - β) ∘ Y n := by
      ext ω j; simp [ProbabilityTheory.multipleOlsEstimate_def]
    rw [hEq]
    exact hEstCont.measurable.comp (measurable_pi_iff.mpr hY)
  have hActCont : Continuous
      (fun q : Matrix (Fin p) (Fin p) ℝ × (Fin p → ℝ) ↦ WithLp.toLp 2 (q.1 *ᵥ q.2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp
      (continuous_fst.matrix_mulVec continuous_snd)
  exact hActCont.measurable.comp (hInvMeas.prodMk hEstMeas)

private lemma tendstoInDistribution_empOlsPivot_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin 0) ℝ}
    {Y : ∀ n, Ω n → Fin n → ℝ} {m : ℕ → ℝ≥0∞} {β : Fin 0 → ℝ} :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ empOlsPivot (n := n) d X Y (m n) β ω) Filter.atTop
      (id : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) P
      (ProbabilityTheory.multivariateGaussian 0 1) := by
  have hConst : ∀ n, (fun ω ↦ empOlsPivot (n := n) d X Y (m n) β ω) = fun _ ↦ (0 : _) :=
    fun n ↦ funext fun _ ↦ Subsingleton.elim _ _
  refine ⟨fun n ↦ (hConst n ▸ measurable_const).aemeasurable, aemeasurable_id, ?_⟩
  have hMap : ∀ n, ((P n).map (fun ω ↦ empOlsPivot (n := n) d X Y (m n) β ω)) =
      Measure.dirac 0 := fun n ↦ by
    rw [hConst n, Measure.map_const, measure_univ, one_smul]
  have hLim : (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) 1).map id =
      Measure.dirac 0 := by
    rw [Measure.map_id]
    ext s _
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ s
    · have hsUniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x 0 ▸ h0
      simp [hsUniv]
    · have hsEmp : s = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ h0 (Subsingleton.elim 0 x ▸ hx)
      simp [hsEmp]
  simp_rw [hMap, hLim]
  exact tendsto_const_nhds

/-- Empirical studentized OLS central limit theorem at the explicit logarithmic truncation slope
`truncRadiusConst ρ c₁`: under bounded design and error moments, exponential correlation decay,
sub-exponential neighborhood growth, and $2 c_1 < \log(\rho^{-1})$, for $m_n = C \log n$ with
$C = 2 / (2 c_1 + \log(\rho^{-1}))$, the studentized pivot
$(\widehat{X_n^{\mathsf{T}} \Sigma_n X_n})^{-1/2} (X_n^{\mathsf{T}} X_n) (\hat{\beta}_n - \beta)$
converges in distribution to $\mathcal{N}(0, I_p)$. -/
theorem tendstoInDistribution_empOlsPivot_at_truncRadiusConst
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {Y : ∀ n, Ω n → Fin n → ℝ}
    {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ empOlsPivot (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) β ω)
      Filter.atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      P
      (ProbabilityTheory.multivariateGaussian 0 1) := by
  by_cases hp : p = 0
  · subst hp; exact tendstoInDistribution_empOlsPivot_zero
  let M : ℕ → Matrix (Fin p) (Fin p) ℝ := fun n ↦ (n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)
  let Mhat : ∀ n, Ω n → Matrix (Fin p) (Fin p) ℝ :=
    fun n ω ↦ (n : ℝ)⁻¹ • sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω
  have hM_loewner : ∀ n, 0 < n → M n ∈ loewnerInterval p c := fun n hn ↦
    ⟨hB.cov_loewner_lower hn, hB.cov_loewner_upper hn⟩
  have hMhat_symm : ∀ n ω, (Mhat n ω).IsSymm := fun n ω ↦ by
    have hS := sandwichMatrix_isSymm d X Y n (fun i j ↦ (hd n).symm i j)
      (truncRadius ρ c₁ n : ℝ≥0∞) ω
    simp [Mhat, Matrix.IsSymm, hS.eq]
  have hMhat_meas : ∀ n r s, Measurable (fun ω ↦ Mhat n ω r s) := fun n r s ↦
    measurable_const.mul (measurable_sandwichMatrix_apply d X n
      (measurable_linearModelY X β hB.measurable hY n) (truncRadius ρ c₁ n : ℝ≥0∞) r s)
  have hMhat_prob := tendstoInMeasure_inv_nat_smul_sandwichMatrix_sub
    hc hc₁ hρ hRate hd hB hD hN hY
  have hZ := tendstoInDistribution_popOlsPivot hc hc₁ hρ hRate hd hB hD hN hY
  have hZ_meas : ∀ n, Measurable (popOlsPivot (n := n) P X ε Y β) := fun n ↦
    measurable_popOlsPivot P X ε n (measurable_linearModelY X β hB.measurable hY n) β
  have hSlutsky := tendstoInDistribution_inv_cfc_sqrt_mul_of_loewner hc hM_loewner hMhat_symm
    hMhat_meas hMhat_prob hZ_meas hZ
  have hEmpMeas : ∀ n, AEMeasurable (empOlsPivot (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) β)
      (P n) := fun n ↦
    (measurable_empOlsPivot d X n (measurable_linearModelY X β hB.measurable hY n)
      (truncRadius ρ c₁ n : ℝ≥0∞) β).aemeasurable
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hSlutsky hEmpMeas
    fun δ hδ ↦ ?_
  have hPdLim := tendsto_measureReal_not_posDef_sandwichMatrix hc hc₁ hρ hRate hd hB hD hN hY
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hPdLim
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hPd
  have hRaw_psd : (sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω).PosSemidef :=
    hPd.posSemidef
  have hMhat_psd : (Mhat n ω).PosSemidef := hRaw_psd.smul (inv_nonneg.mpr hnPos.le)
  have hM_pd : (M n).PosDef := scaledCovGram_posDef hn hc hB
  have hScaleHat : (CFC.sqrt (sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω))⁻¹ =
      (Real.sqrt n)⁻¹ • (CFC.sqrt (Mhat n ω))⁻¹ := by
    have hEq : sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω = (n : ℝ) • Mhat n ω :=
      (smul_inv_smul₀ hnPos.ne' _).symm
    conv_lhs => rw [hEq]
    exact inv_cfc_sqrt_smul_pos hnPos hMhat_psd
  have hScalePop : CFC.sqrt ((X n)ᵀ * covMatrix P ε n * X n) =
      Real.sqrt n • CFC.sqrt (M n) := by
    have hEq : (X n)ᵀ * covMatrix P ε n * X n = (n : ℝ) • M n :=
      (smul_inv_smul₀ hnPos.ne' _).symm
    conv_lhs => rw [hEq]
    exact cfc_sqrt_smul_pos hnPos hM_pd.posSemidef
  have hM_raw_pd : ((X n)ᵀ * covMatrix P ε n * X n).PosDef := by
    have hEq : (X n)ᵀ * covMatrix P ε n * X n = (n : ℝ) • M n :=
      (smul_inv_smul₀ hnPos.ne' _).symm
    rw [hEq]; exact hM_pd.smul hnPos
  have hM_raw_unit : IsUnit (CFC.sqrt ((X n)ᵀ * covMatrix P ε n * X n)).det :=
    isUnit_iff_ne_zero.mpr hM_raw_pd.posDef_cfc_sqrt.det_pos.ne'
  have hEqVec : empOlsPivot (n := n) d X Y (truncRadius ρ c₁ n : ℝ≥0∞) β ω =
      WithLp.toLp 2 (((CFC.sqrt (Mhat n ω))⁻¹ * CFC.sqrt (M n)) *ᵥ
        (popOlsPivot (n := n) P X ε Y β ω).ofLp) := by
    ext j
    simp only [empOlsPivot_def, popOlsPivot_def]
    have hMat : ((CFC.sqrt (Mhat n ω))⁻¹ * CFC.sqrt (M n)) *
          ((CFC.sqrt ((X n)ᵀ * covMatrix P ε n * X n))⁻¹ *
            ProbabilityTheory.gramMatrix (X n)) =
        (CFC.sqrt (sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω))⁻¹ *
          ProbabilityTheory.gramMatrix (X n) := by
      have hMul : ((CFC.sqrt (Mhat n ω))⁻¹ * CFC.sqrt (M n)) =
          (CFC.sqrt (sandwichMatrix d X Y n (truncRadius ρ c₁ n : ℝ≥0∞) ω))⁻¹ *
            CFC.sqrt ((X n)ᵀ * covMatrix P ε n * X n) := by
        rw [hScaleHat, hScalePop, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr hnPos).ne', one_smul]
      rw [hMul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt _),
        Matrix.mul_nonsing_inv _ hM_raw_unit, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hMat]
  rw [hEqVec, dist_self] at hω
  exact not_le_of_gt hδ hω

/-- Empirical studentized OLS central limit theorem: under bounded design and error moments,
exponential correlation decay, sub-exponential neighborhood growth, and $2 c_1 < \log(\rho^{-1})$,
there exists a positive constant $C$ such that for $m_n = C \log n$,
$(\widehat{X_n^{\mathsf{T}} \Sigma_n X_n})^{-1/2} (X_n^{\mathsf{T}} X_n) (\hat{\beta}_n - \beta)$
converges in distribution to $\mathcal{N}(0, I_p)$. -/
theorem tendstoInDistribution_empOlsPivot
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {Y : ∀ n, Ω n → Fin n → ℝ}
    {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) :
    ∃ C > 0, MeasureTheory.TendstoInDistribution
      (fun n ω ↦ empOlsPivot (n := n) d X Y (Real.toNNReal (C * Real.log n) : ℝ≥0∞) β ω)
      Filter.atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      P
      (ProbabilityTheory.multivariateGaussian 0 1) :=
  ⟨truncRadiusConst ρ c₁, truncRadiusConst_pos hc₁ hRate,
    tendstoInDistribution_empOlsPivot_at_truncRadiusConst hc hc₁ hρ hRate hd hB hD hN hY⟩

/-- Specialization of `tendstoInDistribution_empOlsPivot` to shortest-path extended distance
`graphEdist (G n)` on a sequence of simple graphs `G : ∀ n, SimpleGraph (Fin n)`. -/
theorem tendstoInDistribution_empOlsPivot_graph
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, SimpleGraph (Fin n)} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {Y : ∀ n, Ω n → Fin n → ℝ}
    {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P (fun n ↦ graphEdist (G n)) ε ρ c)
    (hN : IsSubExpNeighborGrowth (fun n ↦ graphEdist (G n)) c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) :
    ∃ C > 0, MeasureTheory.TendstoInDistribution
      (fun n ω ↦ empOlsPivot (n := n) (fun n ↦ graphEdist (G n)) X Y
        (Real.toNNReal (C * Real.log n) : ℝ≥0∞) β ω)
      Filter.atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      P
      (ProbabilityTheory.multivariateGaussian 0 1) :=
  tendstoInDistribution_empOlsPivot hc hc₁ hρ hRate
    (fun n ↦ isNetworkDistance_graphEdist (G n)) hB hD hN hY

end Papers.arxiv_2404_01977
