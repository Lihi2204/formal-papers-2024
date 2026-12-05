module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Calos García-Marino, Carmen
   Calvo-Jurado, Enrique García-Macías, "Sparse Polynomial Chaos Expansion for Universal
   Stochastic Kriging", arXiv:2402.10936 (v1), https://arxiv.org/abs/2402.10936, DOI:
   https://doi.org/10.1016/j.cam.2024.115794. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Probability.Moments.StudentStatistic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2402_10936.GaussianCorrelation

/-!
# Stochastic Kriging Core Theory (`arXiv:2402.10936v1`)

Formalizes replication statistics, intrinsic noise covariance matrices, the Stochastic Kriging
(SK) Gaussian likelihood and log-likelihood, generalized least-squares trend estimation, Universal
SK / LAR-PCE SK prediction and MSE, and the deterministic zero-noise limit from Section 2
(lines 162–194) and Section 3.3 (`\label{sec_LAR-PCE SK}`, lines 317–338) of
J. C. García-Merino, C. Calvo-Jurado, and E. García-Macías, *Sparse Polynomial Chaos Expansion
for Universal Stochastic Kriging* (`arXiv:2402.10936v1`,
`aa_R_manuscript_clean.tex`). Formalized under standard Lean
axioms.

## Main declarations (`namespace Papers.arxiv_2402_10936`)

* **Replication statistics & intrinsic noise covariance**: `skReplicationMean`,
  `skReplicationMean_def`, `skReplicationMean_apply`, `skSiteSampleVar`, `skSiteSampleVar_def`,
  `skSiteSampleVar_apply`, `skReplicationMean_congr`, `skReplicationMean_const_mul`,
  `skReplicationMean_add_const`, `skSiteSampleVar_congr`, `skSiteSampleVar_const_mul`,
  `skSiteSampleVar_add_const`, `variance_skReplicationMean_eq`, `integral_skSiteSampleVar_eq`,
  `skIntrinsicCov`, `skIntrinsicCov_def`, `skIntrinsicCov_apply`, `posSemidef_skIntrinsicCov`,
  `skDiagNoiseCov`, `skDiagNoiseCov_def`, `skDiagNoiseCov_apply`, `posSemidef_skDiagNoiseCov`,
  `posDef_skDiagNoiseCov`.
* **SK likelihood, log-likelihood, GLS trend estimator, predictor & MSE**: `skTotalCov`,
  `skTotalCov_def`, `skTotalCov_apply`, `isSymm_skTotalCov`, `posSemidef_skTotalCov`,
  `posDef_skTotalCov_of_posDef_left`, `posDef_skTotalCov_of_posDef_right`, `skLikelihood`,
  `skLikelihood_def`, `skLikelihood_pos`, `log_skLikelihood`, `skLikelihood_le_iff_log_le`,
  `skBetaHat`, `skBetaHat_def`, `skLikelihood_le_glsEstimator`,
  `skLikelihood_eq_glsEstimator_iff`, `skDiscrepancy`, `skDiscrepancy_def`,
  `skDiscrepancy_apply`, `skPred`, `skPred_def`, `skMSE`, `skMSE_def`, `skPred_eq_krigingMean`,
  `skMSE_eq_krigingVariance`, `skMSE_nonneg`.
* **Deterministic Kriging reduction & continuous limit**: `skPred_zero_noise`, `skMSE_zero_noise`,
  `tendsto_skPred_zero_noise`, `tendsto_skMSE_zero_noise`.

## Source correspondence

`aa_R_manuscript_clean.tex` (`arXiv:2402.10936v1`):
* `\label{sk}`, `\label{Sigma_eps_defi}` (lines 163–169): `skReplicationMean`,
  `variance_skReplicationMean_eq`, `skIntrinsicCov`, `posSemidef_skIntrinsicCov`, `skDiagNoiseCov`.
* `\label{l-SK}` (lines 171–177) & `\label{opt}` (line 323): `skTotalCov`,
  `posSemidef_skTotalCov`, `skLikelihood`, `skLikelihood_pos`, `log_skLikelihood`,
  `skLikelihood_le_iff_log_le`, `skLikelihood_le_glsEstimator`, `skLikelihood_eq_glsEstimator_iff`.
* `\label{sk-pred}` & deterministic limit (lines 180–194): `skDiscrepancy`, `skPred`, `skMSE`,
  `skPred_eq_krigingMean`, `skMSE_eq_krigingVariance`, `skMSE_nonneg`, `skPred_zero_noise`,
  `skMSE_zero_noise`, `tendsto_skPred_zero_noise`, `tendsto_skMSE_zero_noise`.
* `\label{esti_vi}` (lines 317–320): `skSiteSampleVar`, `integral_skSiteSampleVar_eq`,
  `posSemidef_skDiagNoiseCov`, `posDef_skDiagNoiseCov`.
* `\label{opt_betahat}`, `\label{larpce_mse_pred}` (lines 326–338):
  `skBetaHat`, `skPred`, `skMSE`.

## Formalization notes

* Minor subscript/summation typos in `\label{sk}` (line 164: $\mathcal{M}_l(\bs{x}^{(i)})$ and
  $\bs{f}(\bs{x}^{(i)})^\top \bs{\beta}$) and `\label{esti_vi}` (line 318:
  $\overline{\mathcal{M}}(\bs{x}^{(i)})$) are written in their standard indexed forms.
* Known-trend BLP optimality, Universal Gauss–Markov BLUP optimality, joint multivariate Gaussian
  conditioning, and compiled-source discrepancy counterexamples for Section 3.3 live in
  `Papers.arxiv_2402_10936.StochasticKrigingOptimality`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2402_10936

/-! ### 1. Replication Means, Sample Variances, and Intrinsic Noise Covariance -/

section ReplicationStatistics

/-- Replication mean $\overline{\mathcal{M}}(x^{(i)}) = \frac{1}{n} \sum_{l=1}^n \mathcal{M}_l$
at a design site with $n$ replications. -/
noncomputable def skReplicationMean {n : ℕ} (M_rep : Fin n → ℝ) : ℝ :=
  finsetSampleMean Finset.univ M_rep

lemma skReplicationMean_def {n : ℕ} (M_rep : Fin n → ℝ) :
    skReplicationMean M_rep = finsetSampleMean Finset.univ M_rep := by
  delta skReplicationMean; rfl

@[simp, grind =]
lemma skReplicationMean_apply {n : ℕ} (M_rep : Fin n → ℝ) :
    skReplicationMean M_rep = (∑ l : Fin n, M_rep l) / (n : ℝ) := by
  simp [skReplicationMean_def, finsetSampleMean_apply]

/-- Unbiased site sample variance $V_i = \frac{1}{n - 1} \sum_{l=1}^n
(\mathcal{M}_l - \overline{\mathcal{M}})^2$, defined via
`ProbabilityTheory.besselSampleVariance`. -/
noncomputable def skSiteSampleVar {n : ℕ} (M_rep : Fin n → ℝ) : ℝ :=
  besselSampleVariance Finset.univ M_rep

lemma skSiteSampleVar_def {n : ℕ} (M_rep : Fin n → ℝ) :
    skSiteSampleVar M_rep = besselSampleVariance Finset.univ M_rep := by
  delta skSiteSampleVar; rfl

@[simp, grind =]
lemma skSiteSampleVar_apply {n : ℕ} (M_rep : Fin n → ℝ) :
    skSiteSampleVar M_rep =
      (∑ l : Fin n, (M_rep l - (∑ j : Fin n, M_rep j) / (n : ℝ)) ^ 2) / ((n : ℝ) - 1) := by
  simp [skSiteSampleVar_def, besselSampleVariance_def, finsetSampleMean_apply]

/-- Congruence of `skReplicationMean`. -/
theorem skReplicationMean_congr {n : ℕ} {M₁ M₂ : Fin n → ℝ} (h : ∀ l, M₁ l = M₂ l) :
    skReplicationMean M₁ = skReplicationMean M₂ := finsetSampleMean_congr fun l _ ↦ h l

/-- Linear scaling equivariance of `skReplicationMean`. -/
theorem skReplicationMean_const_mul {n : ℕ} (c : ℝ) (M_rep : Fin n → ℝ) :
    skReplicationMean (fun l ↦ c * M_rep l) = c * skReplicationMean M_rep :=
  finsetSampleMean_const_mul Finset.univ c M_rep

/-- Translation equivariance of `skReplicationMean` for $n > 0$. -/
theorem skReplicationMean_add_const {n : ℕ} (hn : 0 < n) (M_rep : Fin n → ℝ) (c : ℝ) :
    skReplicationMean (fun l ↦ M_rep l + c) = skReplicationMean M_rep + c :=
  finsetSampleMean_add_const ⟨⟨0, hn⟩, Finset.mem_univ _⟩ M_rep c

/-- Congruence of `skSiteSampleVar`. -/
theorem skSiteSampleVar_congr {n : ℕ} {M₁ M₂ : Fin n → ℝ} (h : ∀ l, M₁ l = M₂ l) :
    skSiteSampleVar M₁ = skSiteSampleVar M₂ := besselSampleVariance_congr fun l _ ↦ h l

/-- Quadratic scaling homogeneity of `skSiteSampleVar`. -/
theorem skSiteSampleVar_const_mul {n : ℕ} (c : ℝ) (M_rep : Fin n → ℝ) :
    skSiteSampleVar (fun l ↦ c * M_rep l) = c ^ 2 * skSiteSampleVar M_rep :=
  besselSampleVariance_const_mul Finset.univ c M_rep

/-- Translation invariance of `skSiteSampleVar` for $n > 0$. -/
theorem skSiteSampleVar_add_const {n : ℕ} (hn : 0 < n) (M_rep : Fin n → ℝ) (c : ℝ) :
    skSiteSampleVar (fun l ↦ M_rep l + c) = skSiteSampleVar M_rep :=
  besselSampleVariance_add_const ⟨⟨0, hn⟩, Finset.mem_univ _⟩ M_rep c

/-- Exact variance $\mathrm{Var}(\bar{\varepsilon}_i) = V / n$ of the replication mean for $n > 0$
pairwise uncorrelated replications with common variance $V$. -/
theorem variance_skReplicationMean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} (hn : 0 < n) {ε : Fin n → Ω → ℝ}
    (hLp : ∀ l, MemLp (ε l) 2 P) (huncorr : ∀ i j, i ≠ j → cov[ε i, ε j; P] = 0)
    {V : ℝ} (hvar : ∀ l, Var[ε l; P] = V) :
    Var[fun ω ↦ skReplicationMean (fun l ↦ ε l ω); P] = V / (n : ℝ) := by
  have hfun : (fun ω ↦ skReplicationMean (fun l ↦ ε l ω)) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ l : Fin n, ε l ω := by
    ext ω; simp [skReplicationMean_apply, div_eq_inv_mul]
  rw [hfun, variance_const_mul, variance_fun_sum hLp]
  have hdiag : ∀ i : Fin n, ∑ j : Fin n, cov[ε i, ε j; P] = V := fun i ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ huncorr i j hji.symm)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim), covariance_self (hLp i).aemeasurable, hvar i]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Unbiasedness of the Bessel-corrected sample variance estimator:
for $n \ge 2$ square-integrable pairwise uncorrelated replications with common mean $\mu$ and
common variance $V$, $\mathbb{E}[V_i] = V$. -/
theorem integral_skSiteSampleVar_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {M_rep : Fin n → Ω → ℝ}
    (hLp : ∀ l, MemLp (M_rep l) 2 P) {μ : ℝ} (hmean : ∀ l, ∫ ω, M_rep l ω ∂P = μ)
    (huncorr : ∀ i j, i ≠ j → cov[M_rep i, M_rep j; P] = 0)
    {V : ℝ} (hvar : ∀ l, Var[M_rep l; P] = V) :
    ∫ ω, skSiteSampleVar (fun l ↦ M_rep l ω) ∂P = V := by
  let X : Fin n → Ω → ℝ := fun l ω ↦ M_rep l ω - μ
  have hXLp : ∀ l, MemLp (X l) 2 P := fun l ↦ (hLp l).sub (memLp_const μ)
  have hXmean : ∀ l, ∫ ω, X l ω ∂P = 0 := fun l ↦ by
    simp [X, integral_sub ((hLp l).integrable one_le_two) (integrable_const μ), hmean l]
  have hXvar : ∀ l, ∫ ω, X l ω ^ 2 ∂P = V := fun l ↦ by
    rw [← variance_of_integral_eq_zero (hXLp l).aemeasurable (hXmean l)]
    simpa [X] using (variance_sub_const (hLp l).aestronglyMeasurable μ).trans (hvar l)
  have hXcov : ∀ i j, i ≠ j → ∫ ω, X i ω * X j ω ∂P = 0 := fun i j hij ↦ by
    have hsub := covariance_eq_sub (hXLp i) (hXLp j)
    rw [hXmean i, hXmean j, mul_zero, sub_zero] at hsub
    have hcov_eq : cov[X i, X j; P] = cov[M_rep i, M_rep j; P] := by
      simp [X, covariance_sub_const_left ((hLp i).integrable one_le_two),
        covariance_sub_const_right ((hLp j).integrable one_le_two)]
    exact hsub.symm.trans (hcov_eq.trans (huncorr i j hij))
  have h_id : ∀ ω, skSiteSampleVar (fun l ↦ M_rep l ω) =
      ((∑ l : Fin n, X l ω ^ 2) - (∑ l : Fin n, X l ω) ^ 2 / (n : ℝ)) / ((n : ℝ) - 1) := by
    intro ω
    have htrans := skSiteSampleVar_add_const (by omega : 0 < n) (fun l ↦ M_rep l ω) (-μ)
    simp only [skSiteSampleVar_def, besselSampleVariance_def, Finset.card_univ,
      Fintype.card_fin] at htrans ⊢
    rw [← htrans]; congr 1
    simpa [X, sub_eq_add_neg] using sum_sq_sub_finsetSampleMean Finset.univ (fun l ↦ X l ω)
  have hsum_sq : ∫ ω, ∑ l : Fin n, X l ω ^ 2 ∂P = (n : ℝ) * V := by
    rw [integral_finsetSum _ fun l _ ↦ (hXLp l).integrable_sq]; simp [hXvar]
  have hsq_sum : ∫ ω, (∑ l : Fin n, X l ω) ^ 2 ∂P = (n : ℝ) * V := by
    have hexp : ∀ ω, (∑ l : Fin n, X l ω) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, X i ω * X j ω := by
      intro ω; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexp]
    have hrow : ∀ i : Fin n, ∫ ω, ∑ j : Fin n, X i ω * X j ω ∂P = V := fun i ↦ by
      rw [integral_finsetSum (f := fun j ω ↦ X i ω * X j ω) Finset.univ
        fun j _ ↦ (hXLp i).integrable_mul (hXLp j), Finset.sum_eq_single i]
      · simpa [sq] using hXvar i
      · exact fun j _ hji ↦ hXcov i j hji.symm
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    have houter := integral_finsetSum (μ := P) (f := fun i ω ↦ ∑ j : Fin n, X i ω * X j ω)
      Finset.univ fun i _ ↦ integrable_finsetSum (f := fun j ω ↦ X i ω * X j ω) Finset.univ
        fun j _ ↦ (hXLp i).integrable_mul (hXLp j)
    rw [houter]; simp [hrow]
  have h1 : Integrable (fun ω ↦ ∑ l : Fin n, X l ω ^ 2) P :=
    integrable_finsetSum _ fun l _ ↦ (hXLp l).integrable_sq
  have h2 : Integrable (fun ω ↦ (∑ l : Fin n, X l ω) ^ 2 / (n : ℝ)) P :=
    ((memLp_finsetSum Finset.univ fun l _ ↦ hXLp l).integrable_sq).div_const _
  simp_rw [h_id]
  rw [integral_div, integral_sub h1 h2, integral_div, hsum_sq, hsq_sum]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  field_simp

/-- Empirical intrinsic noise covariance matrix
$\Sigma_\varepsilon = \{\mathrm{Cov}(\bar{\varepsilon}(x^{(i)}),
\bar{\varepsilon}(x^{(j)}))\}_{i,j}$. -/
noncomputable def skIntrinsicCov {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (epsBar : Fin k → Ω → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ cov[epsBar i, epsBar j; P]

lemma skIntrinsicCov_def {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (epsBar : Fin k → Ω → ℝ) :
    skIntrinsicCov P epsBar = Matrix.of fun i j ↦ cov[epsBar i, epsBar j; P] := by
  delta skIntrinsicCov; rfl

@[simp, grind =]
lemma skIntrinsicCov_apply {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (epsBar : Fin k → Ω → ℝ) (i j : Fin k) :
    skIntrinsicCov P epsBar i j = cov[epsBar i, epsBar j; P] := by
  simp [skIntrinsicCov_def]

/-- Positive semidefiniteness of `skIntrinsicCov` for $L^2(P)$ site error averages. -/
theorem posSemidef_skIntrinsicCov {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {epsBar : Fin k → Ω → ℝ} (hLp : ∀ i, MemLp (epsBar i) 2 P) :
    (skIntrinsicCov P epsBar).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j; simp only [skIntrinsicCov_apply, covariance_comm]
  · rw [star_trivial]
    let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin k, x i * epsBar i ω
    have hYLp : MemLp Y 2 P := memLp_finsetSum Finset.univ fun i _ ↦ (hLp i).const_mul (x i)
    have hcov : x ⬝ᵥ (skIntrinsicCov P epsBar *ᵥ x) = Var[Y; P] := by
      rw [← covariance_self hYLp.aemeasurable]
      simp only [Y, covariance_fun_sum_left (fun i ↦ (hLp i).const_mul (x i)) hYLp]
      have hterm : ∀ i : Fin k,
          cov[fun ω ↦ x i * epsBar i ω, fun ω ↦ ∑ j : Fin k, x j * epsBar j ω; P] =
            x i * ∑ j : Fin k, cov[epsBar i, epsBar j; P] * x j := fun i ↦ by
        rw [covariance_fun_sum_right (fun j ↦ (hLp j).const_mul (x j)) ((hLp i).const_mul (x i))]
        simp_rw [covariance_const_mul_left, covariance_const_mul_right]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp only [hterm, dotProduct, Matrix.mulVec, skIntrinsicCov_apply]
    rw [hcov]; exact variance_nonneg Y P

/-- Diagonal independent-site intrinsic noise covariance matrix
$\Sigma_\varepsilon = \mathrm{diag}(V_i / n_i)$. -/
noncomputable def skDiagNoiseCov {k : ℕ} (V : Fin k → ℝ) (n : Fin k → ℕ) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i ↦ V i / (n i : ℝ)

lemma skDiagNoiseCov_def {k : ℕ} (V : Fin k → ℝ) (n : Fin k → ℕ) :
    skDiagNoiseCov V n = Matrix.diagonal fun i ↦ V i / (n i : ℝ) := by
  delta skDiagNoiseCov; rfl

@[simp, grind =]
lemma skDiagNoiseCov_apply {k : ℕ} (V : Fin k → ℝ) (n : Fin k → ℕ) (i j : Fin k) :
    skDiagNoiseCov V n i j = if i = j then V i / (n i : ℝ) else 0 := by
  simp [skDiagNoiseCov_def, Matrix.diagonal_apply]

/-- Positive semidefiniteness of `skDiagNoiseCov` when $V_i \ge 0$. -/
theorem posSemidef_skDiagNoiseCov {k : ℕ} {V : Fin k → ℝ} (hV : ∀ i, 0 ≤ V i) (n : Fin k → ℕ) :
    (skDiagNoiseCov V n).PosSemidef :=
  skDiagNoiseCov_def V n ▸ Matrix.PosSemidef.diagonal fun i ↦ div_nonneg (hV i) (Nat.cast_nonneg _)

/-- Positive definiteness of `skDiagNoiseCov` when $V_i > 0$ and $n_i > 0$ for every site. -/
theorem posDef_skDiagNoiseCov {k : ℕ} {V : Fin k → ℝ} (hV : ∀ i, 0 < V i) {n : Fin k → ℕ}
    (hn : ∀ i, 0 < n i) : (skDiagNoiseCov V n).PosDef :=
  skDiagNoiseCov_def V n ▸ Matrix.PosDef.diagonal fun i ↦ div_pos (hV i) (Nat.cast_pos.mpr (hn i))

end ReplicationStatistics

/-! ### 2. Stochastic Kriging Likelihood, Predictor, MSE, and Deterministic Limit -/

section StochasticKrigingCore

variable {k s : ℕ}

/-- Total stochastic Kriging covariance matrix $\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon$. -/
def skTotalCov (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Sigma_Z + Sigma_eps

lemma skTotalCov_def (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ) :
    skTotalCov Sigma_Z Sigma_eps = Sigma_Z + Sigma_eps := by
  delta skTotalCov; rfl

@[simp, grind =]
lemma skTotalCov_apply (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    skTotalCov Sigma_Z Sigma_eps i j = Sigma_Z i j + Sigma_eps i j := by
  simp [skTotalCov_def]

/-- Symmetry of `skTotalCov`. -/
theorem isSymm_skTotalCov {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hZ : Sigma_Z.IsSymm) (heps : Sigma_eps.IsSymm) : (skTotalCov Sigma_Z Sigma_eps).IsSymm :=
  skTotalCov_def Sigma_Z Sigma_eps ▸ hZ.add heps

/-- Positive semidefiniteness of $\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon$ when both
$\Sigma_{\mathcal{Z}}$ and $\Sigma_\varepsilon$ are positive semidefinite. -/
theorem posSemidef_skTotalCov {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hZ : Sigma_Z.PosSemidef) (heps : Sigma_eps.PosSemidef) :
    (skTotalCov Sigma_Z Sigma_eps).PosSemidef :=
  skTotalCov_def Sigma_Z Sigma_eps ▸ hZ.add heps

/-- Positive definiteness of $\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon$ when
$\Sigma_{\mathcal{Z}}$ is positive definite and $\Sigma_\varepsilon$ is positive semidefinite. -/
theorem posDef_skTotalCov_of_posDef_left {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hZ : Sigma_Z.PosDef) (heps : Sigma_eps.PosSemidef) : (skTotalCov Sigma_Z Sigma_eps).PosDef :=
  skTotalCov_def Sigma_Z Sigma_eps ▸ hZ.add_posSemidef heps

/-- Positive definiteness of $\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon$ when
$\Sigma_{\mathcal{Z}}$ is positive semidefinite and $\Sigma_\varepsilon$ is positive definite. -/
theorem posDef_skTotalCov_of_posDef_right {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hZ : Sigma_Z.PosSemidef) (heps : Sigma_eps.PosDef) : (skTotalCov Sigma_Z Sigma_eps).PosDef :=
  skTotalCov_def Sigma_Z Sigma_eps ▸ Matrix.PosDef.posSemidef_add hZ heps

/-- Stochastic Kriging Gaussian likelihood function. -/
noncomputable def skLikelihood (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (Mbar : Fin k → ℝ) (beta : Fin s → ℝ) : ℝ :=
  (Real.sqrt ((2 * Real.pi) ^ k * (skTotalCov Sigma_Z Sigma_eps).det))⁻¹ *
    Real.exp (-glsResidualSq (skTotalCov Sigma_Z Sigma_eps) Psi Mbar beta / 2)

lemma skLikelihood_def (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (Mbar : Fin k → ℝ) (beta : Fin s → ℝ) :
    skLikelihood Sigma_Z Sigma_eps Psi Mbar beta =
      (Real.sqrt ((2 * Real.pi) ^ k * (skTotalCov Sigma_Z Sigma_eps).det))⁻¹ *
        Real.exp (-glsResidualSq (skTotalCov Sigma_Z Sigma_eps) Psi Mbar beta / 2) := by
  delta skLikelihood; rfl

/-- Strict positivity of `skLikelihood` whenever $(\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon)$ is
positive definite. -/
theorem skLikelihood_pos {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef) (Psi : Matrix (Fin k) (Fin s) ℝ)
    (Mbar : Fin k → ℝ) (beta : Fin s → ℝ) : 0 < skLikelihood Sigma_Z Sigma_eps Psi Mbar beta := by
  rw [skLikelihood_def]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (pow_pos (by positivity) k)
    hSigma.det_pos))) (Real.exp_pos _)

/-- Exact Stochastic Kriging log-likelihood identity:
for positive-definite total covariance $\Sigma = \Sigma_{\mathcal{Z}} + \Sigma_\varepsilon$,
$\log \mathcal{L}(\beta, \sigma^2, \theta) = -\frac{1}{2}(k \log(2\pi) + \log|\Sigma| +
(\overline{\mathcal{M}} - \Psi\beta)^\top \Sigma^{-1} (\overline{\mathcal{M}} - \Psi\beta))$. -/
theorem log_skLikelihood {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef) (Psi : Matrix (Fin k) (Fin s) ℝ)
    (Mbar : Fin k → ℝ) (beta : Fin s → ℝ) :
    Real.log (skLikelihood Sigma_Z Sigma_eps Psi Mbar beta) =
      -(((k : ℝ) * Real.log (2 * Real.pi) + Real.log (skTotalCov Sigma_Z Sigma_eps).det +
        glsResidualSq (skTotalCov Sigma_Z Sigma_eps) Psi Mbar beta) / 2) := by
  have hdet := hSigma.det_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpow : 0 < (2 * Real.pi) ^ k := pow_pos h2pi k
  have hsqrt := Real.sqrt_pos.mpr (mul_pos hpow hdet)
  rw [skLikelihood_def, Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (mul_pos hpow hdet).le,
    Real.log_mul hpow.ne' hdet.ne', Real.log_pow, Real.log_exp]
  ring

/-- Equivalence between maximizing the Stochastic Kriging likelihood and
maximizing its log-likelihood over hyperparameters $(\theta, \sigma^2)$ and trend
coefficients $\beta$. -/
theorem skLikelihood_le_iff_log_le {Sigma_Z₁ Sigma_Z₂ Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hSigma₁ : (skTotalCov Sigma_Z₁ Sigma_eps).PosDef)
    (hSigma₂ : (skTotalCov Sigma_Z₂ Sigma_eps).PosDef)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (Mbar : Fin k → ℝ) (beta₁ beta₂ : Fin s → ℝ) :
    skLikelihood Sigma_Z₁ Sigma_eps Psi Mbar beta₁ ≤
        skLikelihood Sigma_Z₂ Sigma_eps Psi Mbar beta₂ ↔
      Real.log (skLikelihood Sigma_Z₁ Sigma_eps Psi Mbar beta₁) ≤
        Real.log (skLikelihood Sigma_Z₂ Sigma_eps Psi Mbar beta₂) :=
  (Real.log_le_log_iff (skLikelihood_pos hSigma₁ Psi Mbar beta₁)
    (skLikelihood_pos hSigma₂ Psi Mbar beta₂)).symm

/-- GLS trend coefficient estimate $\hat{\beta} = (\Psi^\top (\Sigma_{\mathcal{Z}} +
\Sigma_\varepsilon)^{-1} \Psi)^{-1} \Psi^\top (\Sigma_{\mathcal{Z}} +
\Sigma_\varepsilon)^{-1} \overline{\mathcal{M}}$. -/
noncomputable def skBetaHat (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (Mbar : Fin k → ℝ) : Fin s → ℝ :=
  glsEstimator (skTotalCov Sigma_Z Sigma_eps) Psi Mbar

lemma skBetaHat_def (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (Mbar : Fin k → ℝ) :
    skBetaHat Sigma_Z Sigma_eps Psi Mbar =
      glsEstimator (skTotalCov Sigma_Z Sigma_eps) Psi Mbar := by
  delta skBetaHat; rfl

/-- Likelihood maximization in $\beta$ at `skBetaHat`. -/
theorem skLikelihood_le_glsEstimator {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef) {Psi : Matrix (Fin k) (Fin s) ℝ}
    (hPsi : Function.Injective Psi.mulVec) (Mbar : Fin k → ℝ) (beta : Fin s → ℝ) :
    skLikelihood Sigma_Z Sigma_eps Psi Mbar beta ≤
      skLikelihood Sigma_Z Sigma_eps Psi Mbar (skBetaHat Sigma_Z Sigma_eps Psi Mbar) := by
  rw [skLikelihood_def, skLikelihood_def, skBetaHat_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  exact div_le_div_of_nonneg_right
    (neg_le_neg (glsResidualSq_glsEstimator_le hSigma hPsi Mbar beta)) two_pos.le

/-- Unique maximization of `skLikelihood` in $\beta$: equality holds iff
$\beta = \hat{\beta}$. -/
theorem skLikelihood_eq_glsEstimator_iff {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef) {Psi : Matrix (Fin k) (Fin s) ℝ}
    (hPsi : Function.Injective Psi.mulVec) (Mbar : Fin k → ℝ) (beta : Fin s → ℝ) :
    skLikelihood Sigma_Z Sigma_eps Psi Mbar beta =
        skLikelihood Sigma_Z Sigma_eps Psi Mbar (skBetaHat Sigma_Z Sigma_eps Psi Mbar) ↔
      beta = skBetaHat Sigma_Z Sigma_eps Psi Mbar := by
  have hpre : (Real.sqrt ((2 * Real.pi) ^ k * (skTotalCov Sigma_Z Sigma_eps).det))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (mul_pos (pow_pos (by positivity) k) hSigma.det_pos)).ne'
  rw [skLikelihood_def, skLikelihood_def, skBetaHat_def, mul_right_inj' hpre, Real.exp_eq_exp,
    div_left_inj₀ two_ne_zero, neg_inj, glsResidualSq_eq_glsEstimator_iff hSigma hPsi Mbar beta]

/-- Repaired Universal SK discrepancy vector $\zeta(x) = \psi - \Psi^\top
(\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon)^{-1} c$. -/
noncomputable def skDiscrepancy (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (psi : Fin s → ℝ) (c : Fin k → ℝ) : Fin s → ℝ :=
  psi - Psiᵀ *ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c)

lemma skDiscrepancy_def (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (psi : Fin s → ℝ) (c : Fin k → ℝ) :
    skDiscrepancy Sigma_Z Sigma_eps Psi psi c =
      psi - Psiᵀ *ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c) := by
  delta skDiscrepancy; rfl

@[simp, grind =]
lemma skDiscrepancy_apply (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (psi : Fin s → ℝ) (c : Fin k → ℝ) (j : Fin s) :
    skDiscrepancy Sigma_Z Sigma_eps Psi psi c j =
      psi j - (Psiᵀ *ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c)) j := by
  simp [skDiscrepancy_def]

/-- Universal Stochastic Kriging / LAR-PCE SK predictor. -/
noncomputable def skPred (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (Mbar : Fin k → ℝ) (psi : Fin s → ℝ) (c : Fin k → ℝ) : ℝ :=
  psi ⬝ᵥ skBetaHat Sigma_Z Sigma_eps Psi Mbar +
    c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ
      (Mbar - Psi *ᵥ skBetaHat Sigma_Z Sigma_eps Psi Mbar))

lemma skPred_def (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ) (Psi : Matrix (Fin k) (Fin s) ℝ)
    (Mbar : Fin k → ℝ) (psi : Fin s → ℝ) (c : Fin k → ℝ) :
    skPred Sigma_Z Sigma_eps Psi Mbar psi c =
      psi ⬝ᵥ skBetaHat Sigma_Z Sigma_eps Psi Mbar +
        c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ
          (Mbar - Psi *ᵥ skBetaHat Sigma_Z Sigma_eps Psi Mbar)) := by
  delta skPred; rfl

/-- Repaired Universal Stochastic Kriging / LAR-PCE SK MSE. -/
noncomputable def skMSE (sigmaXSq : ℝ) (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (psi : Fin s → ℝ) (c : Fin k → ℝ) : ℝ :=
  sigmaXSq - c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c) +
    skDiscrepancy Sigma_Z Sigma_eps Psi psi c ⬝ᵥ
      ((Psiᵀ * (skTotalCov Sigma_Z Sigma_eps)⁻¹ * Psi)⁻¹ *ᵥ
        skDiscrepancy Sigma_Z Sigma_eps Psi psi c)

lemma skMSE_def (sigmaXSq : ℝ) (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (psi : Fin s → ℝ) (c : Fin k → ℝ) :
    skMSE sigmaXSq Sigma_Z Sigma_eps Psi psi c =
      sigmaXSq - c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c) +
        skDiscrepancy Sigma_Z Sigma_eps Psi psi c ⬝ᵥ
          ((Psiᵀ * (skTotalCov Sigma_Z Sigma_eps)⁻¹ * Psi)⁻¹ *ᵥ
            skDiscrepancy Sigma_Z Sigma_eps Psi psi c) := by
  delta skMSE; rfl

/-- Exact identification of `skPred` with `ProbabilityTheory.krigingMean`. -/
theorem skPred_eq_krigingMean (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (Mbar : Fin k → ℝ) (psi : Fin s → ℝ) (c : Fin k → ℝ) :
    skPred Sigma_Z Sigma_eps Psi Mbar psi c =
      krigingMean (skTotalCov Sigma_Z Sigma_eps) Psi Mbar psi c := by
  rw [skPred_def, skBetaHat_def, krigingMean_def, krigingDualWeights_def,
    dotProduct_comm psi (glsEstimator (skTotalCov Sigma_Z Sigma_eps) Psi Mbar),
    dotProduct_comm c ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ
      (Mbar - Psi *ᵥ glsEstimator (skTotalCov Sigma_Z Sigma_eps) Psi Mbar))]

/-- Exact identification of `skMSE` with `ProbabilityTheory.krigingVariance` at unit scale
factor `1`. -/
theorem skMSE_eq_krigingVariance (sigmaXSq : ℝ) (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (psi : Fin s → ℝ) (c : Fin k → ℝ) :
    skMSE sigmaXSq Sigma_Z Sigma_eps Psi psi c =
      krigingVariance (skTotalCov Sigma_Z Sigma_eps) Psi 1 sigmaXSq psi c := by
  have hdisc : skDiscrepancy Sigma_Z Sigma_eps Psi psi c =
      krigingDiscrepancy (skTotalCov Sigma_Z Sigma_eps) Psi psi c := by
    rw [skDiscrepancy_def, krigingDiscrepancy_def]
  rw [skMSE_def, krigingVariance_def, one_mul, hdisc, glsDispersionMatrix_def, glsGramMatrix_def]

/-- Nonnegativity of `skMSE` from positive definiteness of $\Sigma_{\mathcal{Z}} +
\Sigma_\varepsilon$, injectivity of $\Psi$, and positive semidefiniteness of the $(k + 1) \times
(k + 1)$ augmented covariance block matrix. -/
theorem skMSE_nonneg {sigmaXSq : ℝ} {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef) {Psi : Matrix (Fin k) (Fin s) ℝ}
    (hPsi : Function.Injective Psi.mulVec) {c : Fin k → ℝ}
    (hblock : (Matrix.fromBlocks (skTotalCov Sigma_Z Sigma_eps)
      (Matrix.of fun i (_ : Fin 1) ↦ c i) (Matrix.of fun (_ : Fin 1) j ↦ c j)
      (Matrix.of fun (_ _ : Fin 1) ↦ sigmaXSq)).PosSemidef) (psi : Fin s → ℝ) :
    0 ≤ skMSE sigmaXSq Sigma_Z Sigma_eps Psi psi c := by
  rw [skMSE_eq_krigingVariance]
  exact krigingVariance_nonneg_of_fromBlocks_posSemidef hSigma hPsi zero_le_one hblock psi

private lemma inv_smul_and_gram {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef)
    {Psi : Matrix (Fin k) (Fin s) ℝ} (hPsi : Function.Injective Psi.mulVec) {sigmaSq : ℝ}
    (hsigma : sigmaSq ≠ 0) :
    (sigmaSq • R)⁻¹ = sigmaSq⁻¹ • R⁻¹ ∧
      glsDispersionMatrix (sigmaSq • R) Psi = sigmaSq • glsDispersionMatrix R Psi := by
  let _ : Invertible sigmaSq := invertibleOfNonzero hsigma
  let _ : Invertible sigmaSq⁻¹ := invertibleOfNonzero (inv_ne_zero hsigma)
  have hinv : (sigmaSq • R)⁻¹ = sigmaSq⁻¹ • R⁻¹ := by
    simpa [invOf_eq_inv] using Matrix.inv_smul (A := R) sigmaSq hR.det_pos.ne'.isUnit
  have hG_unit := (posDef_glsGramMatrix hR hPsi).det_pos.ne'.isUnit
  have hG_smul : glsGramMatrix (sigmaSq • R) Psi = sigmaSq⁻¹ • glsGramMatrix R Psi := by
    rw [glsGramMatrix_def, hinv, Matrix.mul_smul, Matrix.smul_mul, glsGramMatrix_def]
  refine ⟨hinv, ?_⟩
  rw [glsDispersionMatrix_def, hG_smul, Matrix.inv_smul (A := glsGramMatrix R Psi) sigmaSq⁻¹
    hG_unit, invOf_eq_inv, inv_inv, glsDispersionMatrix_def]

/-- Exact deterministic Kriging reduction of `skPred` when $\Sigma_\varepsilon = 0$,
$\Sigma_{\mathcal{Z}} = \sigma^2 R$, and $c = \sigma^2 r$ with $\sigma^2 \ne 0$: the variance
parameter $\sigma^2$ cancels. -/
theorem skPred_zero_noise {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef)
    {Psi : Matrix (Fin k) (Fin s) ℝ} (hPsi : Function.Injective Psi.mulVec) {sigmaSq : ℝ}
    (hsigma : sigmaSq ≠ 0) (Mbar : Fin k → ℝ) (psi : Fin s → ℝ) (r : Fin k → ℝ) :
    skPred (sigmaSq • R) 0 Psi Mbar psi (sigmaSq • r) = detKrigingPred R Psi Mbar psi r := by
  obtain ⟨hinv_smul, hD_smul⟩ := inv_smul_and_gram hR hPsi hsigma
  have hbeta : skBetaHat (sigmaSq • R) 0 Psi Mbar = glsEstimator R Psi Mbar := by
    rw [skBetaHat_def, skTotalCov_def, add_zero, glsEstimator_def, hD_smul, hinv_smul,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul,
      mul_inv_cancel₀ hsigma, one_smul, ← glsEstimator_def]
  rw [skPred_def, hbeta, detKrigingPred_def, skTotalCov_def, add_zero, hinv_smul,
    Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  congr 1; field_simp

/-- Exact deterministic Kriging reduction of `skMSE` when $\Sigma_\varepsilon = 0$,
$\Sigma_{\mathcal{Z}} = \sigma^2 R$, and $c = \sigma^2 r$ with $\sigma^2 \ne 0$. -/
theorem skMSE_zero_noise {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosDef)
    {Psi : Matrix (Fin k) (Fin s) ℝ} (hPsi : Function.Injective Psi.mulVec) {sigmaSq : ℝ}
    (hsigma : sigmaSq ≠ 0) (psi : Fin s → ℝ) (r : Fin k → ℝ) :
    skMSE sigmaSq (sigmaSq • R) 0 Psi psi (sigmaSq • r) = detKrigingMSE R Psi sigmaSq psi r := by
  obtain ⟨hinv_smul, hD_smul'⟩ := inv_smul_and_gram hR hPsi hsigma
  have hD_smul : (Psiᵀ * (sigmaSq • R)⁻¹ * Psi)⁻¹ = sigmaSq • (Psiᵀ * R⁻¹ * Psi)⁻¹ := by
    simpa [glsDispersionMatrix_def, glsGramMatrix_def] using hD_smul'
  have hdisc : skDiscrepancy (sigmaSq • R) 0 Psi psi (sigmaSq • r) = -detKrigingU R Psi psi r := by
    rw [skDiscrepancy_def, skTotalCov_def, add_zero, hinv_smul, Matrix.mulVec_smul,
      Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul,
      mul_inv_cancel₀ hsigma, one_smul, detKrigingU_def, neg_sub]
  rw [skMSE_def, skTotalCov_def, add_zero, hD_smul, hdisc, hinv_smul, Matrix.mulVec_smul,
    Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hsigma, one_smul, smul_dotProduct, smul_eq_mul,
    Matrix.smul_mulVec, Matrix.mulVec_neg, smul_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    dotProduct_smul, smul_eq_mul, detKrigingMSE_def]
  ring

private lemma continuousAt_gram_inv {R : Matrix (Fin k) (Fin k) ℝ} {sigmaSq : ℝ}
    (hZ : (sigmaSq • R).PosDef) {Psi : Matrix (Fin k) (Fin s) ℝ}
    (hPsi : Function.Injective Psi.mulVec) :
    ContinuousAt (fun Sigma_eps : Matrix (Fin k) (Fin k) ℝ ↦
        (skTotalCov (sigmaSq • R) Sigma_eps)⁻¹) 0 ∧
      ContinuousAt (fun Sigma_eps : Matrix (Fin k) (Fin k) ℝ ↦
        (Psiᵀ * (skTotalCov (sigmaSq • R) Sigma_eps)⁻¹ * Psi)⁻¹) 0 := by
  have hpos_inv : ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.PosDef → ContinuousAt Inv.inv A :=
    fun {n A} hA ↦ continuousAt_matrix_inv A
      ((Ring.inverse_eq_inv' (G₀ := ℝ)) ▸ continuousAt_inv₀ hA.det_pos.ne')
  have hadd : ContinuousAt (fun Sigma_eps : Matrix (Fin k) (Fin k) ℝ ↦
      skTotalCov (sigmaSq • R) Sigma_eps) 0 :=
    (show Continuous (fun Sigma_eps : Matrix (Fin k) (Fin k) ℝ ↦ sigmaSq • R + Sigma_eps) from
      continuous_const.add continuous_id).continuousAt
  have hinv := (hpos_inv (by simpa [skTotalCov_def] using hZ)).comp hadd
  have hG : (glsGramMatrix (sigmaSq • R) Psi).PosDef := posDef_glsGramMatrix hZ hPsi
  have hG_cont : Continuous (fun A : Matrix (Fin k) (Fin k) ℝ ↦ Psiᵀ * A * Psi) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact ⟨hinv, (hpos_inv (by simpa [skTotalCov_def, glsGramMatrix_def] using hG)).comp
    (hG_cont.continuousAt.comp hinv)⟩

/-- Continuity of `skPred` in the noise covariance matrix as $\Sigma_\varepsilon \to 0$ when
$(\sigma^2 R)$ is positive definite and $\Psi$ has full column rank. -/
theorem tendsto_skPred_zero_noise {R : Matrix (Fin k) (Fin k) ℝ} {sigmaSq : ℝ}
    (hZ : (sigmaSq • R).PosDef) {Psi : Matrix (Fin k) (Fin s) ℝ}
    (hPsi : Function.Injective Psi.mulVec) (Mbar : Fin k → ℝ) (psi : Fin s → ℝ) (c : Fin k → ℝ) :
    Tendsto (fun Sigma_eps : Matrix (Fin k) (Fin k) ℝ ↦
        skPred (sigmaSq • R) Sigma_eps Psi Mbar psi c) (𝓝 0)
      (𝓝 (skPred (sigmaSq • R) 0 Psi Mbar psi c)) := by
  obtain ⟨hinv, hD⟩ := continuousAt_gram_inv hZ hPsi
  let F : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin s) (Fin s) ℝ → ℝ := fun p ↦
    let b := p.2 *ᵥ (Psiᵀ *ᵥ (p.1 *ᵥ Mbar))
    psi ⬝ᵥ b + c ⬝ᵥ (p.1 *ᵥ (Mbar - Psi *ᵥ b))
  have hb : Continuous (fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin s) (Fin s) ℝ ↦
      p.2 *ᵥ (Psiᵀ *ᵥ (p.1 *ᵥ Mbar))) :=
    continuous_snd.matrix_mulVec
      (continuous_const.matrix_mulVec (continuous_fst.matrix_mulVec continuous_const))
  have hF : Continuous F := (continuous_const.dotProduct hb).add
    (continuous_const.dotProduct (continuous_fst.matrix_mulVec
      (continuous_const.sub (continuous_const.matrix_mulVec hb))))
  have heq : (fun Sigma_eps : Matrix (Fin k) (Fin k) ℝ ↦
      skPred (sigmaSq • R) Sigma_eps Psi Mbar psi c) =
      fun Sigma_eps ↦ F ((skTotalCov (sigmaSq • R) Sigma_eps)⁻¹,
        (Psiᵀ * (skTotalCov (sigmaSq • R) Sigma_eps)⁻¹ * Psi)⁻¹) := by
    ext Sigma_eps; simp [F, skPred_def, skBetaHat_def, glsEstimator_def, glsDispersionMatrix_def,
      glsGramMatrix_def]
  exact heq ▸ (hF.continuousAt.comp (hinv.prodMk hD)).tendsto

/-- Continuity of `skMSE` in the noise covariance matrix as $\Sigma_\varepsilon \to 0$ when
$(\sigma^2 R)$ is positive definite and $\Psi$ has full column rank. -/
theorem tendsto_skMSE_zero_noise (sigmaXSq : ℝ) {R : Matrix (Fin k) (Fin k) ℝ} {sigmaSq : ℝ}
    (hZ : (sigmaSq • R).PosDef) {Psi : Matrix (Fin k) (Fin s) ℝ}
    (hPsi : Function.Injective Psi.mulVec) (psi : Fin s → ℝ) (c : Fin k → ℝ) :
    Tendsto (fun Sigma_eps : Matrix (Fin k) (Fin k) ℝ ↦
        skMSE sigmaXSq (sigmaSq • R) Sigma_eps Psi psi c) (𝓝 0)
      (𝓝 (skMSE sigmaXSq (sigmaSq • R) 0 Psi psi c)) := by
  obtain ⟨hinv, hD⟩ := continuousAt_gram_inv hZ hPsi
  let G : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin s) (Fin s) ℝ → ℝ := fun p ↦
    let u := psi - Psiᵀ *ᵥ (p.1 *ᵥ c)
    sigmaXSq - c ⬝ᵥ (p.1 *ᵥ c) + u ⬝ᵥ (p.2 *ᵥ u)
  have hu : Continuous (fun p : Matrix (Fin k) (Fin k) ℝ × Matrix (Fin s) (Fin s) ℝ ↦
      psi - Psiᵀ *ᵥ (p.1 *ᵥ c)) :=
    continuous_const.sub
      (continuous_const.matrix_mulVec (continuous_fst.matrix_mulVec continuous_const))
  have hG : Continuous G := (continuous_const.sub
    (continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_const))).add
    (hu.dotProduct (continuous_snd.matrix_mulVec hu))
  have heq : (fun Sigma_eps : Matrix (Fin k) (Fin k) ℝ ↦
      skMSE sigmaXSq (sigmaSq • R) Sigma_eps Psi psi c) =
      fun Sigma_eps ↦ G ((skTotalCov (sigmaSq • R) Sigma_eps)⁻¹,
        (Psiᵀ * (skTotalCov (sigmaSq • R) Sigma_eps)⁻¹ * Psi)⁻¹) := by
    ext Sigma_eps; simp [G, skMSE_def, skDiscrepancy_def]
  exact heq ▸ (hG.continuousAt.comp (hinv.prodMk hD)).tendsto

end StochasticKrigingCore

end Papers.arxiv_2402_10936
