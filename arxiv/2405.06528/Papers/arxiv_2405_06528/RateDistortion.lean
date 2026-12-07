module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikrant Malik, Taylan Kargin, Victoria
   Kostina, Babak Hassibi, "A Distributionally Robust Approach to Shannon Limits using the
   Wasserstein Distance", arXiv:2405.06528 (v2), https://arxiv.org/abs/2405.06528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06528.GaussianChannel

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.MeasureTheory.OptimalTransport.Disintegration

/-!
# Distributionally Robust Rate-Distortion Theory Under the 2-Wasserstein Ambiguity Set

This module formalizes the rate-distortion theory results from Section II.A, Section III, and
Appendix A of `arXiv:2405.06528v2` (with exact compiled IEEEtran equation numbers `(1)–(54)`):

1. **Sakrison compactness and rate-distortion formulations** (`\eqref{eq:wcrdf}`, Eq. `(3)`,
   `\eqref{eq:RDg}`, `\eqref{eq:gaussian_rdf}`, `\eqref{eq:RDFP0}`):
   - `IsSakrisonCompact`, `isSakrisonCompact_def`, `isSakrisonCompact_of_bdd_moment` (Eq. `(3)`).
   - `sourceRDF` (`\eqref{eq:RDFP0}`, Eq. `(24)`), `sourceRDF_eq_sInf_measure`,
     `linearGaussianRDF` (`\eqref{eq:rdf_ineq_app_a}`, Eq. `(37)`),
     `gaussianRDF` (`\eqref{eq:gaussian_rdf}`, Eq. `(6)`),
     `primalCompoundRDF` (`\eqref{eq:wcrdf}`, `\eqref{eq:RDg}`, Eqs. `(2)`, `(4)`),
     `dualCompoundRDF` (`\eqref{eq:rdfduala}`, Eq. `(27)`),
     `markovDualCompoundRDF` (`\eqref{eq:rdfdual}`, Eq. `(8)`), `compoundLinearGaussianRDF`.
2. **Lemma III.1 and Appendix A proof** (`\label{th:worst_case_rdf_vector}`, Eq. `(25)`,
   `\eqref{eq:rdf_ineq_app_a}`–`\eqref{eq:gworst_1}`, Eqs. `(37)–(44)`):
   - `sourceRDF_le_linearGaussianRDF` (`\eqref{eq:rdf_ineq_app_a}`, Eq. `(37)`),
     `linearGaussianRDF_le_gaussianRDF` (`\eqref{eq:rdf_ineq_app_b}`, Eq. `(38)`),
     `linearGaussianRDF_multivariateGaussian` (`\eqref{eq:rdf_ineq_app_b_last}`, Eq. `(39)`).
   - `sourceRDF_le_gaussianRDF` (`\label{th:worst_case_rdf_vector}`, Eq. `(25)`),
     `gaussianRDF_le_of_posDef_sub`, `gaussianRDF_le_of_posSemidef_sub`,
     `gaussianRDF_le_mutualInfo_of_posSemidef_cov_sub`
     (`\eqref{eq:gworst_0}`–`\eqref{eq:gworst_1}`, Eqs. `(43)–(44)`).
3. **Lemma II.2 and Theorem II.1** (`\label{lem:rdfdual}`, `\label{th:main}`, `\eqref{eq:main}`,
   `\eqref{eq:rdfdual}`, `\eqref{eq:rdfduala}`, `\eqref{eq:rdf_ineqa_new}`, `\eqref{eq:rdf_ineqa}`,
   Eqs. `(7)–(8)`, `(26)–(31)`):
   - `memLp_two_of_wassersteinEDist_le` (`\cite[Lem. 1]{yue2022linear}`),
     `wassersteinEDist_le_iff_exists_markovKernel` (repaired Eq. `(26)`),
     `wasserstein_sq_literal_typo_counterexample`.
   - `markovDualCompoundRDF_eq_dualCompoundRDF` (`\label{lem:rdfdual}`, Eq. `(8)` = Eq. `(27)`),
     `dualCompoundRDF_le_primalCompoundRDF`, `dualCompoundRDF_zero`, `primalCompoundRDF_zero`.
   - `dualCompoundRDF_le_iSup_buresWasserstein` (`\eqref{eq:rdf_ineqa_new}`, Eq. `(30)`),
     `dualCompoundRDF_le_iSup_gaussianRDF` (`\eqref{eq:rdf_ineqa}`, Eq. `(31)`),
     `compoundLinearGaussianRDF_multivariateGaussian_eq` (`\label{th:main}`, `\eqref{eq:main}`,
     Eq. `(7)`), `theorem_II_1_literal_subscript_typo_counterexample`.
4. **Section II.A Scalar Case** (`\label{sec:scalar_rdf}`, Eqs. `(9)–(13)`):
   - `scalarGaussianRDF` (`\eqref{eq:scalar_rdf_tc}`, Eq. `(9)`), `gaussianRDF_fin_one`,
     `scalarCompoundRDF_sup_eq` (`\eqref{eq:rdfscalar_sup0}`–`\eqref{eq:rdfscalar}`,
     Eqs. `(11)–(13)`), `compoundLinearGaussianRDF_fin_one_eq`, `dualCompoundRDF_fin_one_le`,
     `scalarCompoundRDF_zero`, `compoundLinearGaussianRDF_fin_one_zero`,
     `scalarCompoundRDF_mono_radius`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2405_06528

variable {ι : Type*} [Fintype ι]

/-! ### 1. Single-source and compound rate-distortion definitions -/

/-- The **single-source rate-distortion function** $R_P(D)$ (`\eqref{eq:RDFP0}`, Eq. `(24)`):
$$R_P(D) = \inf_{\substack{\kappa \colon \mathbb{R}^d \leadsto \mathbb{R}^d \\
  \mathbb{E}_{P \otimes_m \kappa}[\|X - \widehat{X}\|^2] \le D}} I(P, \kappa).$$ -/
def sourceRDF (P_X : Measure (EuclideanSpace ℝ ι)) (D : ℝ) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    (_ : IsMarkovKernel κ),
    Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) (P_X ⊗ₘ κ) ∧
    (∫ z, ‖z.1 - z.2‖ ^ 2 ∂(P_X ⊗ₘ κ)) ≤ D ∧
    channelMutualInfo P_X κ = v}

/-- Definitional unfolding of `sourceRDF`. -/
theorem sourceRDF_def (P_X : Measure (EuclideanSpace ℝ ι)) (D : ℝ) :
    sourceRDF P_X D =
      sInf {v : ℝ≥0∞ | ∃ (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
        (_ : IsMarkovKernel κ),
        Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) (P_X ⊗ₘ κ) ∧
        (∫ z, ‖z.1 - z.2‖ ^ 2 ∂(P_X ⊗ₘ κ)) ≤ D ∧
        channelMutualInfo P_X κ = v} := rfl

/-- Any feasible Markov test channel $\kappa$ with mean-squared distortion at most $D$ gives an
upper bound on `sourceRDF P_X D`. -/
theorem sourceRDF_le {P_X : Measure (EuclideanSpace ℝ ι)} {D : ℝ}
    (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) [IsMarkovKernel κ]
    (hint : Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) (P_X ⊗ₘ κ))
    (hdist : (∫ z, ‖z.1 - z.2‖ ^ 2 ∂(P_X ⊗ₘ κ)) ≤ D) :
    sourceRDF P_X D ≤ channelMutualInfo P_X κ :=
  sInf_le ⟨κ, inferInstance, hint, hdist, rfl⟩

/-- Equivalence of `sourceRDF` with the joint-measure formulation over all probability measures
$\rho$ on $\mathbb{R}^d \times \mathbb{R}^d$ having first marginal $\rho.\mathrm{fst} = P_X$ and
expected squared distortion $\int \|z.1 - z.2\|^2\,d\rho \le D$. -/
theorem sourceRDF_eq_sInf_measure (P_X : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P_X]
    (D : ℝ) :
    sourceRDF P_X D =
      sInf {v : ℝ≥0∞ | ∃ (ρ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
        (_ : IsProbabilityMeasure ρ),
        ρ.fst = P_X ∧
        Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) ρ ∧
        (∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ) ≤ D ∧
        mutualInfo ρ = v} := by
  rw [sourceRDF_def]
  congr 1; ext v; constructor
  · rintro ⟨κ, hκ, hint, hdist, rfl⟩
    exact ⟨P_X ⊗ₘ κ, inferInstance, Measure.fst_compProd P_X κ, hint, hdist,
      (channelMutualInfo_def P_X κ).symm⟩
  · rintro ⟨ρ, hρ, hfst, hint, hdist, rfl⟩
    have hπ : TauCeti.IsCoupling ρ P_X ρ.snd := ⟨hfst, rfl⟩
    have hdis := hπ.compProd_condKernel
    refine ⟨ρ.condKernel, inferInstance, ?_, ?_, ?_⟩
    · rwa [hdis]
    · rwa [hdis]
    · rw [channelMutualInfo_def, hdis]

/-- The **linear-Gaussian test-channel rate-distortion upper bound** (`\eqref{eq:rdf_ineq_app_a}`
RHS, Eq. `(37)`): the infimum of $I(X; A X + Z_g)$ over all matrices $A \in \mathbb{R}^{d \times d}$
and Gaussian noises $Z_g \sim \mathcal{N}(0, S_Z)$ ($S_Z \succ 0$) satisfying the mean-squared
distortion constraint $\mathrm{tr}((A - I) \mathrm{Cov}(P_X) (A - I)^T + S_Z) \le D$. -/
def linearGaussianRDF [DecidableEq ι] (P_X : Measure (EuclideanSpace ℝ ι)) (D : ℝ) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ (A : Matrix ι ι ℝ) (SZ : Matrix ι ι ℝ),
    SZ.PosDef ∧
    ((A - 1) * TauCeti.covMatrix P_X * (A - 1)ᵀ + SZ).trace ≤ D ∧
    additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) = v}

/-- Definitional unfolding of `linearGaussianRDF`. -/
theorem linearGaussianRDF_def [DecidableEq ι] (P_X : Measure (EuclideanSpace ℝ ι)) (D : ℝ) :
    linearGaussianRDF P_X D =
      sInf {v : ℝ≥0∞ | ∃ (A : Matrix ι ι ℝ) (SZ : Matrix ι ι ℝ),
        SZ.PosDef ∧
        ((A - 1) * TauCeti.covMatrix P_X * (A - 1)ᵀ + SZ).trace ≤ D ∧
        additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) = v} := rfl

/-- The **Gaussian rate-distortion function** $R_{\mathcal{N}(0, S)}(D)$ (`\eqref{eq:gaussian_rdf}`,
Eq. `(6)`):
$$R_{\mathcal{N}(0, S)}(D) = \inf_{\substack{A \in \mathbb{R}^{d \times d},\, S_Z \succ 0 \colon \\
  \mathrm{tr}((A - I) S (A - I)^T + S_Z) \le D}}
  \frac{1}{2} \log \frac{\det(A S A^T + S_Z)}{\det S_Z}.$$ -/
def gaussianRDF [DecidableEq ι] (S : Matrix ι ι ℝ) (D : ℝ) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ (A : Matrix ι ι ℝ) (SZ : Matrix ι ι ℝ),
    SZ.PosDef ∧
    ((A - 1) * S * (A - 1)ᵀ + SZ).trace ≤ D ∧
    ENNReal.ofReal (2⁻¹ * Real.log ((A * S * Aᵀ + SZ).det / SZ.det)) = v}

/-- Definitional unfolding of `gaussianRDF`. -/
theorem gaussianRDF_def [DecidableEq ι] (S : Matrix ι ι ℝ) (D : ℝ) :
    gaussianRDF S D =
      sInf {v : ℝ≥0∞ | ∃ (A : Matrix ι ι ℝ) (SZ : Matrix ι ι ℝ),
        SZ.PosDef ∧
        ((A - 1) * S * (A - 1)ᵀ + SZ).trace ≤ D ∧
        ENNReal.ofReal (2⁻¹ * Real.log ((A * S * Aᵀ + SZ).det / SZ.det)) = v} := rfl

/-- Any feasible pair $(A, S_Z)$ with $S_Z \succ 0$ and
$\mathrm{tr}((A - I) S (A - I)^T + S_Z) \le D$ bounds `gaussianRDF S D` from above. -/
theorem gaussianRDF_le [DecidableEq ι] {S : Matrix ι ι ℝ} {D : ℝ} (A : Matrix ι ι ℝ)
    {SZ : Matrix ι ι ℝ} (hSZ : SZ.PosDef)
    (htr : ((A - 1) * S * (A - 1)ᵀ + SZ).trace ≤ D) :
    gaussianRDF S D ≤ ENNReal.ofReal (2⁻¹ * Real.log ((A * S * Aᵀ + SZ).det / SZ.det)) :=
  sInf_le ⟨A, SZ, hSZ, htr, rfl⟩

/-- **Sakrison's compactness condition** on a class of probability distributions $\mathcal{S}$ on
$\mathbb{R}^d$ (`preliminaries.tex:16-20`, Eq. `(3)`): for every $\delta > 0$, there exists a
totally bounded set $K \subset \mathbb{R}^d$ and a measurable map $f \colon \mathbb{R}^d \to
\mathbb{R}^d$ taking values in $K$ such that $\sup_{P \in \mathcal{S}} \mathbb{E}_P[\|X -
f(X)\|^2] \le \delta$. -/
def IsSakrisonCompact (𝒮 : Set (Measure (EuclideanSpace ℝ ι))) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (K : Set (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
    TotallyBounded K ∧ Measurable f ∧ (∀ x, f x ∈ K) ∧
      ∀ P ∈ 𝒮, IsProbabilityMeasure P ∧
        Integrable (fun x ↦ ‖x - f x‖ ^ 2) P ∧
        (∫ x, ‖x - f x‖ ^ 2 ∂P) ≤ δ

/-- Definitional unfolding of `IsSakrisonCompact`. -/
theorem isSakrisonCompact_def (𝒮 : Set (Measure (EuclideanSpace ℝ ι))) :
    IsSakrisonCompact 𝒮 ↔
      ∀ δ : ℝ, 0 < δ → ∃ (K : Set (EuclideanSpace ℝ ι))
        (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
        TotallyBounded K ∧ Measurable f ∧ (∀ x, f x ∈ K) ∧
          ∀ P ∈ 𝒮, IsProbabilityMeasure P ∧
            Integrable (fun x ↦ ‖x - f x‖ ^ 2) P ∧
            (∫ x, ‖x - f x‖ ^ 2 ∂P) ≤ δ := Iff.rfl

private lemma memLp_two_of_memLp_two_add {P : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) (hP : MemLp id (ENNReal.ofReal (2 + ε)) P) :
    MemLp id 2 P :=
  hP.mono_exponent <|
    (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2) ▸ ENNReal.ofReal_le_ofReal (by linarith)

/-- **Bounded $(2 + \varepsilon)$-th moment implies Sakrison compactness** (`preliminaries.tex:21`):
if $\varepsilon > 0$ and every distribution $P \in \mathcal{S}$ is a probability measure in
$\mathcal{P}_{2+\varepsilon}(\mathbb{R}^d)$ with $\mathbb{E}_P[\|X\|^{2+\varepsilon}] \le M$,
then $\mathcal{S}$ is Sakrison-compact. -/
theorem isSakrisonCompact_of_bdd_moment {ε : ℝ} (hε : 0 < ε)
    {𝒮 : Set (Measure (EuclideanSpace ℝ ι))}
    (hbdd : ∃ M : ℝ, ∀ P ∈ 𝒮, IsProbabilityMeasure P ∧
      MemLp id (ENNReal.ofReal (2 + ε)) P ∧ (∫ x, ‖x‖ ^ (2 + ε) ∂P) ≤ M) :
    IsSakrisonCompact 𝒮 := by
  obtain ⟨M, hM⟩ := hbdd
  intro δ hδ
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  have hM_le : M ≤ M' := (le_max_left M 0).trans (by linarith)
  let R : ℝ := max 1 ((M' / δ) ^ (1 / ε))
  have hR_ge_one : 1 ≤ R := le_max_left 1 _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  let K : Set (EuclideanSpace ℝ ι) := Metric.closedBall 0 R
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ if ‖x‖ ≤ R then x else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_le measurable_norm measurable_const)
      measurable_id measurable_const
  refine ⟨K, f, (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).totallyBounded, hf_meas,
    fun x ↦ ?_, fun P hP_mem ↦ ?_⟩
  · dsimp [K, f]
    by_cases hx : ‖x‖ ≤ R
    · simp [hx, Metric.mem_closedBall, dist_zero_right]
    · simpa [hx, Metric.mem_closedBall, dist_self] using hR_pos.le
  · obtain ⟨hP, hmem, hint_le⟩ := hM P hP_mem
    have hmem2 : MemLp id 2 P := memLp_two_of_memLp_two_add hε.le hmem
    have hint2 : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) P := hmem2.norm.integrable_sq
    have hint_sub : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x - f x‖ ^ 2) P := by
      refine hint2.mono' ((measurable_id.sub hf_meas).norm.pow_const 2).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp [f]; by_cases hx : ‖x‖ ≤ R <;> simp [hx]
    refine ⟨hP, hint_sub, ?_⟩
    have hint_pow : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ (2 + ε)) P := by
      have h0 := hmem.integrable_norm_rpow'
      rwa [ENNReal.toReal_ofReal (by linarith)] at h0
    have hpt : ∀ x : EuclideanSpace ℝ ι, ‖x - f x‖ ^ 2 ≤ R ^ (-ε) * ‖x‖ ^ (2 + ε) := by
      intro x; dsimp [f]
      by_cases hx : ‖x‖ ≤ R
      · simp only [hx, ↓reduceIte, sub_self, norm_zero, zero_pow two_ne_zero]; positivity
      · simp only [hx, ↓reduceIte, sub_zero]
        have hx_gt : R < ‖x‖ := lt_of_not_ge hx
        have hx_pos : 0 < ‖x‖ := hR_pos.trans hx_gt
        have hpow_le : R ^ ε ≤ ‖x‖ ^ ε := Real.rpow_le_rpow hR_pos.le hx_gt.le hε.le
        have hR_eps_pos : 0 < R ^ ε := Real.rpow_pos_of_pos hR_pos ε
        have h1 : 1 ≤ R ^ (-ε) * ‖x‖ ^ ε := by
          rw [Real.rpow_neg hR_pos.le, inv_mul_eq_div, one_le_div hR_eps_pos]
          exact hpow_le
        calc ‖x‖ ^ (2 : ℕ)
            = ‖x‖ ^ (2 : ℝ) := (Real.rpow_natCast ‖x‖ 2).symm
          _ = 1 * ‖x‖ ^ (2 : ℝ) := (one_mul _).symm
          _ ≤ (R ^ (-ε) * ‖x‖ ^ ε) * ‖x‖ ^ (2 : ℝ) := by gcongr
          _ = R ^ (-ε) * (‖x‖ ^ (2 : ℝ) * ‖x‖ ^ ε) := by ring
          _ = R ^ (-ε) * ‖x‖ ^ (2 + ε) := by rw [← Real.rpow_add hx_pos]
    have hint_mono : (∫ x, ‖x - f x‖ ^ 2 ∂P) ≤ ∫ x, R ^ (-ε) * ‖x‖ ^ (2 + ε) ∂P :=
      integral_mono hint_sub (hint_pow.const_mul _) hpt
    rw [integral_const_mul] at hint_mono
    have hR_eps_ge : M' / δ ≤ R ^ ε := by
      calc M' / δ
          = ((M' / δ) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ ≤ R ^ ε := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hε.le
    have hR_neg_le : R ^ (-ε) * M' ≤ δ := by
      rw [Real.rpow_neg hR_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hR_pos ε)]
      exact (div_le_iff₀ hδ).mp hR_eps_ge
    calc (∫ x, ‖x - f x‖ ^ 2 ∂P)
        ≤ R ^ (-ε) * ∫ x, ‖x‖ ^ (2 + ε) ∂P := hint_mono
      _ ≤ R ^ (-ε) * M' := by gcongr; exact hint_le.trans hM_le
      _ ≤ δ := hR_neg_le

/-- The **primal (Sakrison) compound rate-distortion function** $R_{P_\circ}(D, r)$ for the
2-Wasserstein ambiguity ball intersected with $\mathcal{P}_{2+\varepsilon}(\mathbb{R}^d)$ around
$P_\circ$ (`\eqref{eq:wcrdf}`, `\eqref{eq:RDg}`, Eqs. `(2)` and `(4)`,
`preliminaries.tex:7, 21, 40`):
$$R_{P_\circ}^{\mathrm{primal}}(D, r) =
  \inf_{\substack{\kappa \colon \mathbb{R}^d \leadsto \mathbb{R}^d \\
    \forall P_X \in \mathcal{W}_r(P_\circ) \cap \mathcal{P}_{2+\varepsilon},\,
    \mathbb{E}_{P_X \otimes_m \kappa}[\|X - \widehat{X}\|^2] \le D}}
  \sup_{P_X \in \mathcal{W}_r(P_\circ) \cap \mathcal{P}_{2+\varepsilon}} I(P_X, \kappa).$$ -/
def primalCompoundRDF (P₀ : Measure (EuclideanSpace ℝ ι)) (ε r D : ℝ) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ (κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι))
    (_ : IsMarkovKernel κ),
    (∀ (P_X : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P_X],
      MemLp id (ENNReal.ofReal (2 + ε)) P_X →
      TauCeti.wassersteinEDist 2 P_X P₀ ≤ ENNReal.ofReal r →
      Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) (P_X ⊗ₘ κ) ∧
      (∫ z, ‖z.1 - z.2‖ ^ 2 ∂(P_X ⊗ₘ κ)) ≤ D) ∧
    (⨆ (P_X : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P_X)
      (_ : MemLp id (ENNReal.ofReal (2 + ε)) P_X)
      (_ : TauCeti.wassersteinEDist 2 P_X P₀ ≤ ENNReal.ofReal r),
      channelMutualInfo P_X κ) = v}

/-- The **dual compound rate-distortion function** $R_{P_\circ}(D, r)$ over the 2-Wasserstein
ambiguity ball in $\mathcal{P}_{2+\varepsilon}(\mathbb{R}^d)$ (`\eqref{eq:rdfduala}`, Eq. `(27)`,
`proof.tex:31`):
$$R_{P_\circ}(D, r) = \sup_{P \in \mathcal{P}_{2+\varepsilon}(\mathbb{R}^d) \colon
  \mathrm{W}_2(P, P_\circ) \le r} R_P(D).$$ -/
def dualCompoundRDF (P₀ : Measure (EuclideanSpace ℝ ι)) (ε r D : ℝ) : ℝ≥0∞ :=
  ⨆ (P_X : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P_X)
    (_ : MemLp id (ENNReal.ofReal (2 + ε)) P_X)
    (_ : TauCeti.wassersteinEDist 2 P_X P₀ ≤ ENNReal.ofReal r),
    sourceRDF P_X D

/-- The **Markov-kernel transport dual compound rate-distortion function** from Lemma II.2
(`\eqref{eq:rdfdual}`, Eq. `(8)`, `preliminaries.tex:85`):
$$\sup_{\substack{\kappa_\circ \colon \mathbb{R}^d \leadsto \mathbb{R}^d \\
  \kappa_\circ \circ_m P_\circ \in \mathcal{P}_{2+\varepsilon}(\mathbb{R}^d) \\
  \mathbb{E}_{P_\circ \otimes_m \kappa_\circ}[\|X - X_\circ\|^2] \le r^2}}
  R_{\kappa_\circ \circ_m P_\circ}(D).$$ -/
def markovDualCompoundRDF (P₀ : Measure (EuclideanSpace ℝ ι)) (ε r D : ℝ) : ℝ≥0∞ :=
  ⨆ (κ₀ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) (_ : IsMarkovKernel κ₀)
    (_ : MemLp id (ENNReal.ofReal (2 + ε)) (κ₀ ∘ₘ P₀))
    (_ : Integrable (fun z ↦ ‖z.2 - z.1‖ ^ 2) (P₀ ⊗ₘ κ₀) ∧
      (∫ z, ‖z.2 - z.1‖ ^ 2 ∂(P₀ ⊗ₘ κ₀)) ≤ r ^ 2),
    sourceRDF (κ₀ ∘ₘ P₀) D

/-- The **compound linear-Gaussian rate-distortion function** over the 2-Wasserstein ball in
$\mathcal{P}_{2+\varepsilon}(\mathbb{R}^d)$ centered at $P_\circ$:
$\sup_{P \in \mathcal{W}_r(P_\circ) \cap \mathcal{P}_{2+\varepsilon}} R_P^{\mathrm{LG}}(D)$. -/
def compoundLinearGaussianRDF [DecidableEq ι] (P₀ : Measure (EuclideanSpace ℝ ι)) (ε r D : ℝ) :
    ℝ≥0∞ :=
  ⨆ (P_X : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P_X)
    (_ : MemLp id (ENNReal.ofReal (2 + ε)) P_X)
    (_ : TauCeti.wassersteinEDist 2 P_X P₀ ≤ ENNReal.ofReal r),
    linearGaussianRDF P_X D

/-! ### 2. Lemma III.1 and Appendix A proof (`\label{th:worst_case_rdf_vector}`) -/

section Decidable

variable [DecidableEq ι]

/-- **Appendix A Eq. `(37)` (`\eqref{eq:rdf_ineq_app_a}`, `appendix.tex:40`)**: for any
square-integrable source distribution $P_X$ on $\mathbb{R}^d$, restricting the rate-distortion
infimization to mean-shifted linear-Gaussian test channels bounds $R_{P_X}(D)$ from above by
`linearGaussianRDF P_X D`. -/
theorem sourceRDF_le_linearGaussianRDF
    {P_X : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) (D : ℝ) :
    sourceRDF P_X D ≤ linearGaussianRDF P_X D := by
  refine le_sInf ?_
  rintro v ⟨A, SZ, hSZ, htr, rfl⟩
  have h := additiveChannelKernel_shifted_distortion_and_info hX A hSZ.posSemidef
  dsimp only at h
  obtain ⟨hint, hdist, hinfo⟩ := h
  exact (sourceRDF_le _ hint (hdist.trans_le htr)).trans hinfo

/-- **Appendix A Eq. `(38)` (`\eqref{eq:rdf_ineq_app_b}`, `appendix.tex:41`)**: for any
square-integrable source distribution $P_X$ on $\mathbb{R}^d$ with covariance
$S = \mathrm{Cov}(P_X)$, Lemma A.1 (`\label{lem:gwc}`, Eq. `(32)`) implies
$\mathrm{linearGaussianRDF}\ P_X\ D \le R_{\mathcal{N}(0, S)}(D)$. -/
theorem linearGaussianRDF_le_gaussianRDF
    {P_X : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) (D : ℝ) :
    linearGaussianRDF P_X D ≤ gaussianRDF (TauCeti.covMatrix P_X) D := by
  refine le_sInf ?_
  rintro v ⟨A, SZ, hSZ, htr, rfl⟩
  have hS : (TauCeti.covMatrix P_X).PosSemidef := TauCeti.posSemidef_covMatrix P_X hX
  have hle : additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) ≤
      ENNReal.ofReal (2⁻¹ * Real.log ((A * TauCeti.covMatrix P_X * Aᵀ + SZ).det / SZ.det)) := by
    rw [← additiveChannelMutualInfo_multivariateGaussian A 0 hS hSZ]
    exact additiveChannelMutualInfo_le_multivariateGaussian A hX hSZ
  rw [linearGaussianRDF_def]
  exact le_trans (sInf_le ⟨A, SZ, hSZ, htr, rfl⟩) hle

/-- **Appendix A Eq. `(39)` (`\eqref{eq:rdf_ineq_app_b_last}`, `appendix.tex:42`)**: for a centered
Gaussian source $P_X = \mathcal{N}(0, S)$ with $S \succeq 0$, the linear-Gaussian test-channel
rate-distortion function coincides with `gaussianRDF S D`. -/
theorem linearGaussianRDF_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (D : ℝ) :
    linearGaussianRDF (multivariateGaussian 0 S) D = gaussianRDF S D := by
  rw [linearGaussianRDF_def, gaussianRDF_def]
  congr 1; ext v; constructor
  · rintro ⟨A, SZ, hSZ, htr, rfl⟩
    rw [covMatrix_multivariateGaussian 0 hS] at htr
    refine ⟨A, SZ, hSZ, htr, ?_⟩
    rw [additiveChannelMutualInfo_multivariateGaussian A 0 hS hSZ]
  · rintro ⟨A, SZ, hSZ, htr, rfl⟩
    refine ⟨A, SZ, hSZ, ?_, ?_⟩
    · rwa [covMatrix_multivariateGaussian 0 hS]
    · rw [additiveChannelMutualInfo_multivariateGaussian A 0 hS hSZ]

/-- **Lemma III.1 (`\label{th:worst_case_rdf_vector}`, Eq. `(25)`, `proof.tex:14-21`)**: among all
square-integrable source distributions $P_\circ$ on $\mathbb{R}^d$ with covariance
$S_\circ = \mathrm{Cov}(P_\circ)$, the rate-distortion function satisfies
$R_{P_\circ}(D) \le R_{\mathcal{N}(0, S_\circ)}(D)$, and the linear-Gaussian test-channel bound is
attained at $P_\circ = \mathcal{N}(0, S_\circ)$. -/
theorem sourceRDF_le_gaussianRDF
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] (hP₀ : MemLp id 2 P₀) (D : ℝ) :
    sourceRDF P₀ D ≤ gaussianRDF (TauCeti.covMatrix P₀) D :=
  (sourceRDF_le_linearGaussianRDF hP₀ D).trans (linearGaussianRDF_le_gaussianRDF hP₀ D)

/-- **Reverse-waterfilling test-channel realization for `gaussianRDF` when $0 \prec S_E \prec S$**:
for any positive-definite source covariance $S \succ 0$ and error covariance $S_E \succ 0$ such
that $S - S_E \succ 0$ and $\mathrm{tr}(S_E) \le D$, the linear-Gaussian test channel with
$A = I - S_E S^{-1}$ and $S_Z = S_E - S_E S^{-1} S_E \succ 0$ achieves distortion
$\mathrm{tr}((A - I) S (A - I)^T + S_Z) = \mathrm{tr}(S_E) \le D$ and rate
$\frac{1}{2} \log \frac{\det(A S A^T + S_Z)}{\det S_Z} = \frac{1}{2} \log \frac{\det S}{\det S_E}$,
so `gaussianRDF S D ≤ ENNReal.ofReal (2⁻¹ * Real.log (S.det / S_E.det))`. -/
theorem gaussianRDF_le_of_posDef_sub {S SE : Matrix ι ι ℝ} (hS : S.PosDef) (hSE : SE.PosDef)
    (hdiff : (S - SE).PosDef) {D : ℝ} (htr : SE.trace ≤ D) :
    gaussianRDF S D ≤ ENNReal.ofReal (2⁻¹ * Real.log (S.det / SE.det)) := by
  set A : Matrix ι ι ℝ := 1 - SE * S⁻¹
  set SZ : Matrix ι ι ℝ := SE - SE * S⁻¹ * SE
  have hS_t : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have hS_inv_t : (S⁻¹)ᵀ = S⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hSE_t : SEᵀ = SE := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSE.isHermitian.eq
  have hS_mul_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hS_inv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hSZ_decomp : SZ = A * SE * Aᵀ + (SE * S⁻¹) * (S - SE) * (SE * S⁻¹)ᵀ := by
    dsimp [SZ, A]
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hS_inv_t, hSE_t]
    have h1 : SE * S⁻¹ * S * (S⁻¹ * SE) = SE * S⁻¹ * SE := by
      calc SE * S⁻¹ * S * (S⁻¹ * SE)
          = SE * (S⁻¹ * S) * (S⁻¹ * SE) := by noncomm_ring
        _ = SE * S⁻¹ * SE := by rw [hS_inv_mul, Matrix.mul_one]; noncomm_ring
    calc SE - SE * S⁻¹ * SE
        = (1 - SE * S⁻¹) * SE * (1 - S⁻¹ * SE) +
            (SE * S⁻¹ * S * (S⁻¹ * SE) - SE * S⁻¹ * SE * (S⁻¹ * SE)) := by
          rw [h1]
          noncomm_ring
      _ = (1 - SE * S⁻¹) * SE * (1 - S⁻¹ * SE) +
            SE * S⁻¹ * (S - SE) * (S⁻¹ * SE) := by
          noncomm_ring
  have hSZ_fac : SZ = SE * S⁻¹ * (S - SE) := by
    dsimp [SZ]
    have h1 : SE * S⁻¹ * S = SE := by
      rw [Matrix.mul_assoc, hS_inv_mul, Matrix.mul_one]
    calc SE - SE * S⁻¹ * SE
        = SE * S⁻¹ * S - SE * S⁻¹ * SE := by rw [h1]
      _ = SE * S⁻¹ * (S - SE) := by noncomm_ring
  have hSZ_pd : SZ.PosDef := by
    have h1 : (A * SE * Aᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hSE.posSemidef.mul_mul_conjTranspose_same A
    have h2 : ((SE * S⁻¹) * (S - SE) * (SE * S⁻¹)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hdiff.posSemidef.mul_mul_conjTranspose_same (SE * S⁻¹)
    have hpsd : SZ.PosSemidef := by
      rw [hSZ_decomp]; exact h1.add h2
    have hdet_pos : 0 < SZ.det := by
      rw [hSZ_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_pos (mul_pos hSE.det_pos (inv_pos.mpr hS.det_pos)) hdiff.det_pos
    exact hpsd.posDef_iff_det_ne_zero.mpr hdet_pos.ne'
  have hdist_eq : (A - 1) * S * (A - 1)ᵀ + SZ = SE := by
    dsimp [A, SZ]
    rw [sub_sub_cancel_left, Matrix.transpose_neg, Matrix.transpose_mul, hS_inv_t, hSE_t]
    have h1 : (- (SE * S⁻¹)) * S * (- (S⁻¹ * SE)) = SE * (S⁻¹ * S) * (S⁻¹ * SE) := by
      noncomm_ring
    rw [h1, hS_inv_mul, Matrix.mul_one]
    noncomm_ring
  have hASA_eq : A * S * Aᵀ + SZ = S - SE := by
    have h2 : A * S * Aᵀ = (A - 1) * S * (A - 1)ᵀ + A * S + S * Aᵀ - S := by
      rw [Matrix.transpose_sub A 1, Matrix.transpose_one]
      noncomm_ring
    have hAS : A * S = S - SE := by
      dsimp [A]
      calc (1 - SE * S⁻¹) * S = S - SE * (S⁻¹ * S) := by noncomm_ring
        _ = S - SE := by rw [hS_inv_mul, Matrix.mul_one]
    have hSAt : S * Aᵀ = S - SE := by
      rw [← hS_t, ← Matrix.transpose_mul, hAS, Matrix.transpose_sub, hS_t, hSE_t]
    calc A * S * Aᵀ + SZ
        = ((A - 1) * S * (A - 1)ᵀ + SZ) + A * S + S * Aᵀ - S := by
          rw [h2]; noncomm_ring
      _ = SE + (S - SE) + (S - SE) - S := by rw [hdist_eq, hAS, hSAt]
      _ = S - SE := by noncomm_ring
  have hdet_ratio : (A * S * Aᵀ + SZ).det / SZ.det = S.det / SE.det := by
    rw [hASA_eq, hSZ_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv']
    have hSE_ne : SE.det ≠ 0 := hSE.det_pos.ne'
    have hS_ne : S.det ≠ 0 := hS.det_pos.ne'
    have hdiff_ne : (S - SE).det ≠ 0 := hdiff.det_pos.ne'
    field_simp
  rw [← hdet_ratio]
  refine gaussianRDF_le A hSZ_pd ?_
  rw [hdist_eq]
  exact htr

/-- **Extension of `gaussianRDF_le_of_posDef_sub` to $0 \prec S_E \preceq S$**: for any
$S \succ 0$ and $S_E \succ 0$ with $S - S_E \succeq 0$ and $\mathrm{tr}(S_E) \le D$,
`gaussianRDF S D ≤ ENNReal.ofReal (2⁻¹ * Real.log (S.det / S_E.det))`. -/
theorem gaussianRDF_le_of_posSemidef_sub {S SE : Matrix ι ι ℝ} (hS : S.PosDef) (hSE : SE.PosDef)
    (hdiff : (S - SE).PosSemidef) {D : ℝ} (htr : SE.trace ≤ D) :
    gaussianRDF S D ≤ ENNReal.ofReal (2⁻¹ * Real.log (S.det / SE.det)) := by
  have hscale : ∀ t : ℝ, 0 < t → t < 1 →
      gaussianRDF S D ≤
        ENNReal.ofReal (2⁻¹ * Real.log (S.det / SE.det) -
          2⁻¹ * (Fintype.card ι : ℝ) * Real.log t) := by
    intro t ht0 ht1
    let SE_t := t • SE
    have hSE_t : SE_t.PosDef := hSE.smul ht0
    have hdiff_t : (S - SE_t).PosDef := by
      have heq : S - SE_t = (1 : Matrix ι ι ℝ) * (S - SE) * (1 : Matrix ι ι ℝ)ᵀ +
          (1 - t) • SE := by
        dsimp [SE_t]; ext i j; simp; ring
      rw [heq]
      exact posDef_mul_posSemidef_mul_transpose_add 1 hdiff (hSE.smul (sub_pos.mpr ht1))
    have htr_t : SE_t.trace ≤ D := by
      dsimp [SE_t]
      rw [Matrix.trace_smul, smul_eq_mul]
      have hSE_tr_pos : 0 ≤ SE.trace := hSE.posSemidef.trace_nonneg
      nlinarith
    have hbound := gaussianRDF_le_of_posDef_sub hS hSE_t hdiff_t htr_t
    have hdet_t : SE_t.det = SE.det * t ^ Fintype.card ι := by
      dsimp [SE_t]; rw [Matrix.det_smul, mul_comm]
    have hlog_t : 2⁻¹ * Real.log (S.det / SE_t.det) =
        2⁻¹ * Real.log (S.det / SE.det) - 2⁻¹ * (Fintype.card ι : ℝ) * Real.log t := by
      rw [hdet_t, div_mul_eq_div_div,
        Real.log_div (div_pos hS.det_pos hSE.det_pos).ne' (pow_pos ht0 _).ne',
        Real.log_pow]
      ring
    rwa [hlog_t] at hbound
  by_cases hx0 : gaussianRDF S D = 0
  · rw [hx0]; exact zero_le
  have hfin : gaussianRDF S D ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hscale (2⁻¹ : ℝ) (by norm_num) (by norm_num))
  have hx_pos : 0 < (gaussianRDF S D).toReal := ENNReal.toReal_pos hx0 hfin
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  by_contra! hlt
  set x := (gaussianRDF S D).toReal
  set y := 2⁻¹ * Real.log (S.det / SE.det)
  have hδ : 0 < x - y := sub_pos.mpr hlt
  let d : ℝ := Fintype.card ι
  have hd_nonneg : 0 ≤ d := Nat.cast_nonneg _
  let t : ℝ := Real.exp (-(x - y) / (d + 1))
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := by
    dsimp [t]
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hδ) (by linarith)
  have hle := hscale t ht0 ht1
  have hlog_t : Real.log t = -(x - y) / (d + 1) := Real.log_exp _
  rw [hlog_t] at hle
  have hstrict : y - 2⁻¹ * d * (-(x - y) / (d + 1)) < x := by
    have hdiff_pos : 0 < x - (y - 2⁻¹ * d * (-(x - y) / (d + 1))) := by
      have heq : x - (y - 2⁻¹ * d * (-(x - y) / (d + 1))) =
          (x - y) * (2⁻¹ * d + 1) / (d + 1) := by
        field_simp
        ring
      rw [heq]
      positivity
    linarith
  have hlt_enn : ENNReal.ofReal (y - 2⁻¹ * d * (-(x - y) / (d + 1))) < gaussianRDF S D := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).mpr hstrict
  exact not_lt_of_ge hle hlt_enn

/-- **Appendix A Eqs. `(43)–(44)` (`\eqref{eq:gworst_0}`–`\eqref{eq:gworst_1}`,
`appendix.tex:51-58`)**: for any joint probability distribution $\rho$ of $(X_g, \widehat{X})$ with
Gaussian source marginal $X_g \sim \mathcal{N}(0, S)$ ($S \succ 0$), expected squared distortion
$\int \|z.1 - z.2\|^2\,d\rho \le D$, and error covariance $S_E = \mathrm{Cov}(X_g - \widehat{X})$
satisfying $0 \prec S_E \preceq S$,
$$R_{\mathcal{N}(0, S)}(D) \le
  \mathrm{ENNReal.ofReal}\left(\frac{1}{2} \log \frac{\det S}{\det S_E}\right)
  \le I(X_g; \widehat{X}).$$ -/
theorem gaussianRDF_le_mutualInfo_of_posSemidef_cov_sub
    {ρ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ]
    (hρ₁ : MemLp Prod.fst 2 ρ) (hρ₂ : MemLp Prod.snd 2 ρ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (hfst : ρ.fst = multivariateGaussian 0 S)
    {D : ℝ} (hdist : (∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ) ≤ D)
    (hSE : (TauCeti.covMatrix (ρ.map fun z ↦ z.1 - z.2)).PosDef)
    (hdiff : (S - TauCeti.covMatrix (ρ.map fun z ↦ z.1 - z.2)).PosSemidef) :
    let SE := TauCeti.covMatrix (ρ.map fun z ↦ z.1 - z.2)
    gaussianRDF S D ≤ ENNReal.ofReal (2⁻¹ * Real.log (S.det / SE.det)) ∧
      ENNReal.ofReal (2⁻¹ * Real.log (S.det / SE.det)) ≤ mutualInfo ρ := by
  dsimp only
  let ρ_E := ρ.map (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - z.2)
  have _ : IsProbabilityMeasure ρ_E := by dsimp [ρ_E]; infer_instance
  have hE_mem : MemLp id 2 ρ_E :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr (hρ₁.sub hρ₂)
  have htr : (TauCeti.covMatrix ρ_E).trace ≤ D := by
    have hle := trace_covMatrix_le_integral_norm_sq hE_mem
    have hmap : ∫ e, ‖e‖ ^ 2 ∂ρ_E = ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ :=
      integral_map (by fun_prop) (by fun_prop)
    linarith
  exact ⟨gaussianRDF_le_of_posSemidef_sub hS hSE hdiff htr,
    ofReal_half_log_det_div_cov_sub_le_mutualInfo hρ₁ hρ₂ hS hfst hSE⟩

/-- When the source covariance trace satisfies $\mathrm{tr}(S) \le D$ ($S \succ 0$), the Gaussian
rate-distortion function vanishes: $R_{\mathcal{N}(0, S)}(D) = 0$. -/
theorem gaussianRDF_eq_zero_of_trace_le {S : Matrix ι ι ℝ} (hS : S.PosDef) {D : ℝ}
    (htr : S.trace ≤ D) :
    gaussianRDF S D = 0 := by
  have hscale : ∀ ε : ℝ, 0 < ε → ε < 1 →
      gaussianRDF S D ≤
        ENNReal.ofReal (2⁻¹ * (Fintype.card ι : ℝ) * Real.log (2 / (2 - ε))) := by
    intro ε hε0 hε1
    let A : Matrix ι ι ℝ := ε • (1 : Matrix ι ι ℝ)
    let SZ : Matrix ι ι ℝ := (ε * (2 - ε)) • S
    have h2ε : 0 < 2 - ε := by linarith
    have hSZ : SZ.PosDef := hS.smul (mul_pos hε0 h2ε)
    have hA_sub : A - 1 = (ε - 1) • (1 : Matrix ι ι ℝ) := by
      dsimp [A]; rw [sub_smul, one_smul]
    have hdist_eq : (A - 1) * S * (A - 1)ᵀ + SZ = S := by
      dsimp [SZ]
      rw [hA_sub, Matrix.transpose_smul, Matrix.transpose_one,
        smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul, ← add_smul]
      have hcoef : (ε - 1) * (ε - 1) + ε * (2 - ε) = 1 := by ring
      rw [hcoef, one_smul]
    have hASA_eq : A * S * Aᵀ + SZ = (2 * ε) • S := by
      dsimp [A, SZ]
      rw [Matrix.transpose_one,
        smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul, ← add_smul]
      have hcoef : ε * ε + ε * (2 - ε) = 2 * ε := by ring
      rw [hcoef]
    have hdet_div : (A * S * Aᵀ + SZ).det / SZ.det = (2 / (2 - ε)) ^ Fintype.card ι := by
      rw [hASA_eq]
      dsimp [SZ]
      rw [Matrix.det_smul, Matrix.det_smul, mul_div_mul_right _ _ hS.det_pos.ne',
        ← div_pow]
      congr 1
      field_simp
    have hbound := gaussianRDF_le A hSZ (hdist_eq.symm ▸ htr)
    rw [hdet_div, Real.log_pow] at hbound
    simpa only [mul_assoc] using hbound
  by_contra hx0
  have hfin : gaussianRDF S D ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hscale (2⁻¹ : ℝ) (by norm_num) (by norm_num))
  have hx_pos : 0 < (gaussianRDF S D).toReal := ENNReal.toReal_pos hx0 hfin
  set x := (gaussianRDF S D).toReal
  let d : ℝ := Fintype.card ι
  have hd_nonneg : 0 ≤ d := Nat.cast_nonneg _
  let c : ℝ := min (3 / 2) (Real.exp (x / (d + 1)))
  have hc_gt : 1 < c := lt_min (by norm_num) (by rw [Real.one_lt_exp_iff]; positivity)
  have hc_lt_two : c < 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  let ε : ℝ := 2 - 2 / c
  have hε0 : 0 < ε := by
    dsimp [ε]
    have : 2 / c < 2 := div_lt_self zero_lt_two hc_gt
    linarith
  have hε1 : ε < 1 := by
    dsimp [ε]
    have : 1 < 2 / c := (one_lt_div hc_pos).mpr hc_lt_two
    linarith
  have h2_div : 2 / (2 - ε) = c := by
    dsimp [ε]
    rw [sub_sub_cancel, div_div_cancel₀ two_ne_zero]
  have hlog_le : Real.log (2 / (2 - ε)) ≤ x / (d + 1) := by
    rw [h2_div, ← Real.log_exp (x / (d + 1))]
    exact Real.log_le_log hc_pos (min_le_right _ _)
  have hle : gaussianRDF S D ≤ ENNReal.ofReal (2⁻¹ * d * (x / (d + 1))) :=
    (hscale ε hε0 hε1).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hlog_le (by positivity)))
  have hstrict : 2⁻¹ * d * (x / (d + 1)) < x := by
    have hdiff : x - 2⁻¹ * d * (x / (d + 1)) = x * (2⁻¹ * d + 1) / (d + 1) := by
      field_simp; ring
    have : 0 < x - 2⁻¹ * d * (x / (d + 1)) := by rw [hdiff]; positivity
    linarith
  have hlt_enn : ENNReal.ofReal (2⁻¹ * d * (x / (d + 1))) < gaussianRDF S D := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hx_pos).mpr hstrict
  exact not_lt_of_ge hle hlt_enn

end Decidable

/-! ### 3. Lemma II.2 (`\label{lem:rdfdual}`) and Theorem II.1 (`\label{th:main}`) -/

/-- Any probability measure $P$ on $\mathbb{R}^d$ at finite 2-Wasserstein distance from a
square-integrable nominal measure $P_\circ$ is itself square-integrable
(`preliminaries.tex:151, 187`, `\cite[Lem. 1]{yue2022linear}`). -/
theorem memLp_two_of_wassersteinEDist_le
    {P₀ P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P]
    (hP₀ : MemLp id 2 P₀) {r : ℝ}
    (hW : TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r) :
    MemLp id 2 P := by
  have hmom₀ : TauCeti.HasFiniteMoment 2 P₀ := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).mp hP₀
  have hne : TauCeti.wassersteinEDist 2 P₀ P ≠ ∞ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  have hmom : TauCeti.HasFiniteMoment 2 P :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hmom₀).mpr hne
  exact hmom.memLp_id

/-- **Repaired Eq. `(26)` (`proof.tex:27`)**: for any square-integrable nominal distribution
$P_\circ$ on $\mathbb{R}^d$, any probability measure $P$, and any radius $r \ge 0$,
$\mathrm{W}_2(P, P_\circ) \le r$ (equivalently $\mathrm{W}_2(P, P_\circ)^2 \le r^2$) if and only
if there exists a Markov kernel $\kappa_\circ \colon \mathbb{R}^d \leadsto \mathbb{R}^d$ with
$\kappa_\circ \circ_m P_\circ = P$ and
$\int \|z.2 - z.1\|^2\,d(P_\circ \otimes_m \kappa_\circ) \le r^2$. -/
theorem wassersteinEDist_le_iff_exists_markovKernel
    {P₀ P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P]
    (hP₀ : MemLp id 2 P₀) {r : ℝ} (hr : 0 ≤ r) :
    TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r ↔
      ∃ (κ₀ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)) (_ : IsMarkovKernel κ₀),
        κ₀ ∘ₘ P₀ = P ∧
        Integrable (fun z ↦ ‖z.2 - z.1‖ ^ 2) (P₀ ⊗ₘ κ₀) ∧
        (∫ z, ‖z.2 - z.1‖ ^ 2 ∂(P₀ ⊗ₘ κ₀)) ≤ r ^ 2 := by
  have hmom₀ : TauCeti.HasFiniteMoment 2 P₀ := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).mp hP₀
  constructor
  · intro hW
    have hP : MemLp id 2 P := memLp_two_of_wassersteinEDist_le hP₀ hW
    have hmomP : TauCeti.HasFiniteMoment 2 P := by
      rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
        measurable_edist_right.aestronglyMeasurable]
      exact (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
        (.of_forall fun x ↦ by simp [eDist_eq_eNorm_sub])).mp hP
    obtain ⟨γ, hγ, hval⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
      (p := 2) two_ne_zero ENNReal.ofNat_ne_top P₀ P ⟨P₀.prod P, TauCeti.isCoupling_prod P₀ P⟩
    let _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    have hdis := hγ.compProd_condKernel
    have hcomp := hγ.condKernel_comp
    have hint_sub : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2)
        γ := by
      rw [← hγ.fst_eq] at hmom₀
      rw [← hγ.snd_eq] at hmomP
      exact TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment hmom₀ hmomP
    have hint_rev : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.2 - z.1‖ ^ 2)
        γ := by
      simpa only [norm_sub_rev] using hint_sub
    have hlint : ∫⁻ z, edist z.1 z.2 ^ 2 ∂γ =
        ENNReal.ofReal (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) := by
      simpa only [norm_sub_rev] using TauCeti.lintegral_edist_sq_eq_ofReal_integral hint_sub
    have heLp : ∫⁻ z, edist z.1 z.2 ^ 2 ∂γ = TauCeti.wassersteinEDist 2 P P₀ ^ (2 : ℝ) := by
      have hopt : TauCeti.IsOptimalCoupling
          (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal)
          γ P₀ P :=
        (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
          ENNReal.ofNat_ne_top).2 ⟨hγ, hval⟩
      have h1 := hopt.lintegral_edist_rpow_eq measurable_edist two_ne_zero ENNReal.ofNat_ne_top
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h1 ⊢
      rw [h1, TauCeti.wassersteinEDist_comm measurable_edist]
    have hle_r2 : ENNReal.ofReal (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) ≤ ENNReal.ofReal (r ^ 2) := by
      rw [← hlint, heLp, ENNReal.ofReal_pow hr, ← ENNReal.rpow_ofNat]
      exact ENNReal.rpow_le_rpow hW zero_le_two
    have hreal_le : (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ) ≤ r ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (sq_nonneg r)).mp hle_r2
    refine ⟨γ.condKernel, inferInstance, hcomp, ?_, ?_⟩
    · rwa [hdis]
    · rwa [hdis]
  · rintro ⟨κ₀, hκ₀, rfl, hint, hdist⟩
    have hγ : TauCeti.IsCoupling (P₀ ⊗ₘ κ₀) P₀ (κ₀ ∘ₘ P₀) :=
      TauCeti.isCoupling_compProd P₀ κ₀
    have hint_sub : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2)
        (P₀ ⊗ₘ κ₀) := by
      simpa only [norm_sub_rev] using hint
    have hbound := TauCeti.wassersteinEDist_rpow_le_lintegral (p := 2)
      measurable_edist two_ne_zero ENNReal.ofNat_ne_top hγ
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at hbound
    rw [TauCeti.lintegral_edist_sq_eq_ofReal_integral hint_sub] at hbound
    have hrev : (∫ z, ‖z.1 - z.2‖ ^ 2 ∂(P₀ ⊗ₘ κ₀)) = ∫ z, ‖z.2 - z.1‖ ^ 2 ∂(P₀ ⊗ₘ κ₀) := by
      refine integral_congr_ae (.of_forall fun z ↦ by simp [norm_sub_rev])
    rw [hrev, TauCeti.wassersteinEDist_comm measurable_edist] at hbound
    have hle_sq : TauCeti.wassersteinEDist 2 (κ₀ ∘ₘ P₀) P₀ ^ (2 : ℝ) ≤
        (ENNReal.ofReal r) ^ (2 : ℝ) := by
      simp only [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow hr]
      exact hbound.trans (ENNReal.ofReal_le_ofReal hdist)
    have hhalf := ENNReal.rpow_le_rpow hle_sq (by positivity : (0 : ℝ) ≤ 2⁻¹)
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero,
      ENNReal.rpow_one, ENNReal.rpow_one] at hhalf

/-- **Counterexample to the literal un-squared $r$ in compiled Eq. `(26)` (`proof.tex:27`)**:
for $P_\circ = \mathcal{N}(0, I_1)$, $P = \mathcal{N}(0, 9 I_1)$, and $r = 2$, we have
$\mathrm{W}_2(P, P_\circ) = |3 - 1| = 2 \le r$ (so $\mathrm{W}_2(P, P_\circ)^2 = 4 \le r^2$),
whereas the literal un-squared inequality $\mathrm{W}_2(P, P_\circ)^2 \le r$ is $4 \le 2$, which
is false. -/
theorem wasserstein_sq_literal_typo_counterexample :
    let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian 0 (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
      multivariateGaussian 0 (((3 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let r : ℝ := 2
    TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r ∧
      ¬ (TauCeti.wassersteinEDist 2 P P₀ ^ 2 ≤ ENNReal.ofReal r) := by
  dsimp only
  have hW : TauCeti.wassersteinEDist 2
      (multivariateGaussian 0 (((3 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (multivariateGaussian 0 (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
      ENNReal.ofReal 2 := by
    rw [wassersteinEDist_multivariateGaussian_zero_eq_buresWasserstein (ι := Fin 1)
        (Matrix.PosSemidef.one.smul (by positivity))
        (Matrix.PosSemidef.one.smul (by positivity)),
      buresWasserstein_fin_one (by norm_num) (by norm_num)]
    norm_num
  rw [hW]
  refine ⟨le_rfl, ?_⟩
  rw [← ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_le_ofReal_iff (by norm_num)]
  norm_num

/-- **Lemma II.2 Equivalence (`\label{lem:rdfdual}`, Eq. `(8)` `\eqref{eq:rdfdual}` =
Eq. `(27)` `\eqref{eq:rdfduala}`, `preliminaries.tex:82-90`, `proof.tex:29-33`)**: for any
square-integrable nominal source distribution $P_\circ$ on $\mathbb{R}^d$ and any $r \ge 0$, the
Markov-kernel transport dual compound RDF `\eqref{eq:rdfdual}` equals the Wasserstein-ball dual
compound RDF `\eqref{eq:rdfduala}`. -/
theorem markovDualCompoundRDF_eq_dualCompoundRDF
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] (hP₀ : MemLp id 2 P₀)
    (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) (D : ℝ) :
    markovDualCompoundRDF P₀ ε r D = dualCompoundRDF P₀ ε r D := by
  apply le_antisymm
  · refine iSup₂_le fun κ₀ hκ₀ ↦ iSup₂_le fun hmem ⟨hint, hdist⟩ ↦ ?_
    have hW : TauCeti.wassersteinEDist 2 (κ₀ ∘ₘ P₀) P₀ ≤ ENNReal.ofReal r :=
      (wassersteinEDist_le_iff_exists_markovKernel hP₀ hr).mpr
        ⟨κ₀, hκ₀, rfl, hint, hdist⟩
    exact le_iSup₂_of_le (κ₀ ∘ₘ P₀) inferInstance (le_iSup₂_of_le hmem hW le_rfl)
  · refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun hmem hW ↦ ?_
    obtain ⟨κ₀, hκ₀, rfl, hint, hdist⟩ :=
      (wassersteinEDist_le_iff_exists_markovKernel hP₀ hr).mp hW
    exact le_iSup₂_of_le κ₀ hκ₀ (le_iSup₂_of_le hmem ⟨hint, hdist⟩ le_rfl)

/-- **Weak minimax duality for compound rate-distortion**
(`\eqref{eq:wcrdf}` Eq. `(2)` vs `\eqref{eq:rdfduala}` Eq. `(27)`): the dual compound RDF
$\sup_{P_X} \inf_\kappa$ is bounded above by the primal compound RDF
$\inf_\kappa \sup_{P_X}$. -/
theorem dualCompoundRDF_le_primalCompoundRDF
    (P₀ : Measure (EuclideanSpace ℝ ι)) (ε r D : ℝ) :
    dualCompoundRDF P₀ ε r D ≤ primalCompoundRDF P₀ ε r D := by
  refine le_sInf ?_
  rintro v ⟨κ, hκ, hfeas, rfl⟩
  refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun hmem hW ↦ ?_
  obtain ⟨hint, hdist⟩ := hfeas P_X hmem hW
  exact (sourceRDF_le κ hint hdist).trans
    (le_iSup₂_of_le P_X hPX (le_iSup₂_of_le hmem hW le_rfl))

/-- **Zero-radius reduction (`\eqref{eq:RDFP0}`, Eq. `(24)`, `proof.tex:3-7`)**: when $r = 0$ and
$P_\circ \in \mathcal{P}_{2+\varepsilon}(\mathbb{R}^d)$, the dual compound RDF reduces to the
single-source rate-distortion function $R_{P_\circ}(D)$. -/
@[simp]
theorem dualCompoundRDF_zero (P₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P₀]
    {ε : ℝ} (hP₀ : MemLp id (ENNReal.ofReal (2 + ε)) P₀) (D : ℝ) :
    dualCompoundRDF P₀ ε 0 D = sourceRDF P₀ D := by
  apply le_antisymm
  · refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun _ hW ↦ ?_
    simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hW
    have heq : P_X = P₀ := TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero P_X P₀ hW
    rw [heq]
  · have hW : TauCeti.wassersteinEDist 2 P₀ P₀ ≤ ENNReal.ofReal 0 := by
      simp [TauCeti.wassersteinEDist_self]
    exact le_iSup₂_of_le P₀ inferInstance (le_iSup₂_of_le hP₀ hW le_rfl)

/-- **Zero-radius reduction for primal compound RDF (`\eqref{eq:RDFP0}`, Eq. `(24)`,
`proof.tex:3-7`)**: when $r = 0$ and $P_\circ \in \mathcal{P}_{2+\varepsilon}(\mathbb{R}^d)$,
the primal compound RDF also reduces to $R_{P_\circ}(D)$. -/
@[simp]
theorem primalCompoundRDF_zero (P₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P₀]
    {ε : ℝ} (hP₀ : MemLp id (ENNReal.ofReal (2 + ε)) P₀) (D : ℝ) :
    primalCompoundRDF P₀ ε 0 D = sourceRDF P₀ D := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro v ⟨κ, hκ, hint, hdist, rfl⟩
    refine sInf_le ⟨κ, hκ, ?_, ?_⟩
    · intro P_X hPX _ hW
      simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hW
      have heq : P_X = P₀ := TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero P_X P₀ hW
      subst heq
      exact ⟨hint, hdist⟩
    · apply le_antisymm
      · refine iSup₂_le fun P_X hPX ↦ iSup₂_le fun _ hW ↦ ?_
        simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hW
        have heq : P_X = P₀ := TauCeti.eq_of_wassersteinEDist_eq_zero two_ne_zero P_X P₀ hW
        rw [heq]
      · have hW : TauCeti.wassersteinEDist 2 P₀ P₀ ≤ ENNReal.ofReal 0 := by
          simp [TauCeti.wassersteinEDist_self]
        exact le_iSup₂_of_le P₀ inferInstance (le_iSup₂_of_le hP₀ hW le_rfl)
  · simpa only [dualCompoundRDF_zero P₀ hP₀] using dualCompoundRDF_le_primalCompoundRDF P₀ ε 0 D

section MainTheorem

variable [DecidableEq ι]

/-- **Section III.B Eq. `(30)` (`\eqref{eq:rdf_ineqa_new}`, `proof.tex:53`)**: by the Gelbrich
bound `\eqref{eq:w2bwineq}` (Eq. `(29)`), the dual compound RDF for any square-integrable nominal
source $P_\circ$ with covariance $S_\circ = \mathrm{Cov}(P_\circ)$ is upper-bounded by the
supremum of $R_P(D)$ over all $P \in \mathcal{P}_{2+\varepsilon}(\mathbb{R}^d)$ whose covariance
$S = \mathrm{Cov}(P)$ satisfies $\mathrm{BW}(S, S_\circ) \le r$. -/
theorem dualCompoundRDF_le_iSup_buresWasserstein
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] (hP₀ : MemLp id 2 P₀)
    (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) (D : ℝ) :
    dualCompoundRDF P₀ ε r D ≤
      ⨆ (P : Measure (EuclideanSpace ℝ ι)) (_ : IsProbabilityMeasure P)
        (_ : MemLp id (ENNReal.ofReal (2 + ε)) P)
        (_ : buresWasserstein (TauCeti.covMatrix P) (TauCeti.covMatrix P₀) ≤ r),
        sourceRDF P D := by
  refine iSup₂_le fun P hP ↦ iSup₂_le fun hP_2eps hW ↦ ?_
  have hP_mem : MemLp id 2 P := memLp_two_of_wassersteinEDist_le hP₀ hW
  have hbw_enn : ENNReal.ofReal
      (buresWasserstein (TauCeti.covMatrix P) (TauCeti.covMatrix P₀)) ≤ ENNReal.ofReal r :=
    (buresWasserstein_covMatrix_le_wassersteinEDist hP_mem hP₀).trans hW
  have hbw : buresWasserstein (TauCeti.covMatrix P) (TauCeti.covMatrix P₀) ≤ r :=
    (ENNReal.ofReal_le_ofReal_iff hr).mp hbw_enn
  exact le_iSup₂_of_le P hP (le_iSup₂_of_le hP_2eps hbw le_rfl)

/-- **Theorem II.1 Upper Bound (`\eqref{eq:rdf_ineqa}`, Eq. `(31)`, `proof.tex:54`)**: for any
square-integrable nominal source $P_\circ$ with covariance $S_\circ = \mathrm{Cov}(P_\circ)$,
$\varepsilon > 0$, and $r \ge 0$, combining Gelbrich's bound `\eqref{eq:w2bwineq}` (Eq. `(29)`) and
Lemma III.1 (`\label{th:worst_case_rdf_vector}`, Eq. `(25)`) gives
$$R_{P_\circ}(D, r) \le \sup_{\substack{S \succeq 0 \colon \\ \mathrm{BW}(S, S_\circ) \le r}}
  R_{\mathcal{N}(0, S)}(D).$$ -/
theorem dualCompoundRDF_le_iSup_gaussianRDF
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀] (hP₀ : MemLp id 2 P₀)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) (D : ℝ) :
    dualCompoundRDF P₀ ε r D ≤
      ⨆ (S : Matrix ι ι ℝ) (_ : S.PosSemidef)
        (_ : buresWasserstein S (TauCeti.covMatrix P₀) ≤ r),
        gaussianRDF S D := by
  refine (dualCompoundRDF_le_iSup_buresWasserstein hP₀ ε hr D).trans ?_
  refine iSup₂_le fun P hP ↦ iSup₂_le fun hP_2eps hbw ↦ ?_
  have hP_mem : MemLp id 2 P := memLp_two_of_memLp_two_add hε.le hP_2eps
  have hS : (TauCeti.covMatrix P).PosSemidef := TauCeti.posSemidef_covMatrix P hP_mem
  exact (sourceRDF_le_gaussianRDF hP_mem D).trans
    (le_iSup₂_of_le (TauCeti.covMatrix P) hS (le_iSup_of_le hbw le_rfl))

/-- **Theorem II.1 Lower Bound / Achievability by Gaussian Sources (`\label{sec:rdflower}`,
`proof.tex:60-63`)**: for a Gaussian nominal center $P_\circ = \mathcal{N}(0, S_\circ)$
($S_\circ \succeq 0$), every covariance matrix $S \succeq 0$ in the Bures–Wasserstein ball
$\mathrm{BW}(S, S_\circ) \le r$ defines a Gaussian distribution $P = \mathcal{N}(0, S)$ in the
2-Wasserstein ball $\mathrm{W}_2(P, P_\circ) \le r$ achieving
$\mathrm{linearGaussianRDF}\ P\ D = R_{\mathcal{N}(0, S)}(D)$. -/
theorem gaussian_mem_wassersteinBall_of_buresWasserstein_le
    {S S₀ : Matrix ι ι ℝ} (hS : S.PosSemidef) (hS₀ : S₀.PosSemidef) {r : ℝ}
    (hbw : buresWasserstein S S₀ ≤ r) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian 0 S) (multivariateGaussian 0 S₀) ≤
      ENNReal.ofReal r := by
  rw [wassersteinEDist_multivariateGaussian_zero_eq_buresWasserstein hS hS₀]
  exact ENNReal.ofReal_le_ofReal hbw

/-- **Theorem II.1 (`\label{th:main}`, `\eqref{eq:main}`, Eq. `(7)`, repaired with variable $S$
in the supremand as in `\eqref{eq:rdf_ineqa}` Eq. `(31)`)**: for a Gaussian nominal distribution
$P_\circ = \mathcal{N}(0, S_\circ)$ ($S_\circ \succeq 0$) and $r \ge 0$, the compound
linear-Gaussian rate-distortion function over the 2-Wasserstein ball in
$\mathcal{P}_{2+\varepsilon}(\mathbb{R}^d)$ equals the Bures–Wasserstein supremum of Gaussian
rate-distortion functions:
$$\sup_{P \in \mathcal{W}_r(\mathcal{N}(0, S_\circ)) \cap \mathcal{P}_{2+\varepsilon}}
  R_P^{\mathrm{LG}}(D) =
  \sup_{\substack{S \succeq 0 \colon \\ \mathrm{BW}(S, S_\circ) \le r}}
  R_{\mathcal{N}(0, S)}(D).$$ -/
theorem compoundLinearGaussianRDF_multivariateGaussian_eq
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) (D : ℝ) :
    compoundLinearGaussianRDF (multivariateGaussian 0 S₀) ε r D =
      ⨆ (S : Matrix ι ι ℝ) (_ : S.PosSemidef) (_ : buresWasserstein S S₀ ≤ r),
        gaussianRDF S D := by
  have hP₀ : MemLp id 2 (multivariateGaussian 0 S₀) := IsGaussian.memLp_two_id
  have hcov₀ : TauCeti.covMatrix (multivariateGaussian 0 S₀) = S₀ :=
    covMatrix_multivariateGaussian 0 hS₀
  apply le_antisymm
  · refine iSup₂_le fun P hP ↦ iSup₂_le fun _ hW ↦ ?_
    have hP_mem : MemLp id 2 P := memLp_two_of_wassersteinEDist_le hP₀ hW
    have hS : (TauCeti.covMatrix P).PosSemidef := TauCeti.posSemidef_covMatrix P hP_mem
    have hbw_enn : ENNReal.ofReal (buresWasserstein (TauCeti.covMatrix P) S₀) ≤
        ENNReal.ofReal r := by
      rw [← hcov₀]
      exact (buresWasserstein_covMatrix_le_wassersteinEDist hP_mem hP₀).trans hW
    have hbw : buresWasserstein (TauCeti.covMatrix P) S₀ ≤ r :=
      (ENNReal.ofReal_le_ofReal_iff hr).mp hbw_enn
    exact (linearGaussianRDF_le_gaussianRDF hP_mem D).trans
      (le_iSup₂_of_le (TauCeti.covMatrix P) hS (le_iSup_of_le hbw le_rfl))
  · refine iSup₂_le fun S hS ↦ iSup_le fun hbw ↦ ?_
    have hW := gaussian_mem_wassersteinBall_of_buresWasserstein_le hS hS₀ hbw
    have hmem : MemLp id (ENNReal.ofReal (2 + ε)) (multivariateGaussian 0 S) :=
      IsGaussian.memLp_id _ (ENNReal.ofReal (2 + ε)) ENNReal.ofReal_ne_top
    rw [← linearGaussianRDF_multivariateGaussian hS D]
    exact le_iSup₂_of_le (multivariateGaussian 0 S) inferInstance
      (le_iSup₂_of_le hmem hW le_rfl)

/-- **Theorem II.1 Upper Bound for Gaussian Center (`\label{th:main}`, `\eqref{eq:main}`,
Eq. `(7)`)**: for $P_\circ = \mathcal{N}(0, S_\circ)$ ($S_\circ \succeq 0$), $\varepsilon > 0$,
and $r \ge 0$,
$$R_{\mathcal{N}(0, S_\circ)}(D, r) \le
  \sup_{\substack{S \succeq 0 \colon \\ \mathrm{BW}(S, S_\circ) \le r}}
  R_{\mathcal{N}(0, S)}(D).$$ -/
theorem dualCompoundRDF_multivariateGaussian_le
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (D : ℝ) :
    dualCompoundRDF (multivariateGaussian 0 S₀) ε r D ≤
      ⨆ (S : Matrix ι ι ℝ) (_ : S.PosSemidef) (_ : buresWasserstein S S₀ ≤ r),
        gaussianRDF S D := by
  have h := dualCompoundRDF_le_iSup_gaussianRDF (P₀ := multivariateGaussian 0 S₀)
    IsGaussian.memLp_two_id hε hr D
  rwa [covMatrix_multivariateGaussian 0 hS₀] at h

end MainTheorem

/-! ### 4. Section II.A Scalar Case (`\label{sec:scalar_rdf}`, Eqs. `(9)–(13)`) -/

/-- The **scalar Gaussian rate-distortion function** (`\eqref{eq:scalar_rdf_tc}`, Eq. `(9)`):
$$R_{\mathcal{N}(0, \sigma^2)}(D) = \frac{1}{2} \log^+ \frac{\sigma^2}{D} =
  \frac{1}{2} \max\!\left(0, \log \frac{\sigma^2}{D}\right).$$ -/
def scalarGaussianRDF (σsq D : ℝ) : ℝ :=
  2⁻¹ * max 0 (Real.log (σsq / D))

/-- Definitional unfolding of `scalarGaussianRDF`. -/
theorem scalarGaussianRDF_def (σsq D : ℝ) :
    scalarGaussianRDF σsq D = 2⁻¹ * max 0 (Real.log (σsq / D)) := rfl

/-- `scalarGaussianRDF` is always nonnegative. -/
theorem scalarGaussianRDF_nonneg (σsq D : ℝ) :
    0 ≤ scalarGaussianRDF σsq D := by
  rw [scalarGaussianRDF_def]
  positivity [le_max_left (0 : ℝ) (Real.log (σsq / D))]

/-- When $\sigma^2 \le D$ and $0 < \sigma^2$, `scalarGaussianRDF σsq D = 0`. -/
theorem scalarGaussianRDF_eq_zero_of_le {σsq D : ℝ} (hσ : 0 < σsq) (hle : σsq ≤ D) :
    scalarGaussianRDF σsq D = 0 := by
  have hD : 0 < D := hσ.trans_le hle
  have hlog : Real.log (σsq / D) ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hD).mpr hle)
  rw [scalarGaussianRDF_def, max_eq_left hlog, mul_zero]

/-- When $0 < D \le \sigma^2$, `scalarGaussianRDF σsq D = 2⁻¹ * Real.log (σsq / D)`. -/
theorem scalarGaussianRDF_eq_of_le {σsq D : ℝ} (hD : 0 < D) (hle : D ≤ σsq) :
    scalarGaussianRDF σsq D = 2⁻¹ * Real.log (σsq / D) := by
  rw [scalarGaussianRDF_def, max_eq_right (Real.log_nonneg ((one_le_div hD).mpr hle))]

/-- `scalarGaussianRDF` is monotone in $\sigma^2$ on $(0, \infty)$ for $D > 0$. -/
theorem scalarGaussianRDF_mono_left {σ₁sq σ₂sq D : ℝ} (hσ₁ : 0 < σ₁sq) (hD : 0 < D)
    (hle : σ₁sq ≤ σ₂sq) :
    scalarGaussianRDF σ₁sq D ≤ scalarGaussianRDF σ₂sq D := by
  rw [scalarGaussianRDF_def, scalarGaussianRDF_def]
  refine mul_le_mul_of_nonneg_left (max_le_max_left 0 ?_) (by positivity)
  exact Real.log_le_log (div_pos hσ₁ hD) (div_le_div_of_nonneg_right hle hD.le)

/-- **Dimension-$1$ consistency of `gaussianRDF` and `scalarGaussianRDF`**
(`preliminaries.tex:64`, connecting `\eqref{eq:gaussian_rdf}` Eq. `(6)` and
`\eqref{eq:scalar_rdf_tc}` Eq. `(9)`): on `Fin 1`, for any $\sigma > 0$ and $D > 0$,
$$R_{\mathcal{N}(0, \sigma^2 I_1)}(D) =
  \mathrm{ENNReal.ofReal}\left(\frac{1}{2} \log^+ \frac{\sigma^2}{D}\right).$$ -/
theorem gaussianRDF_fin_one {σ D : ℝ} (hσ : 0 < σ) (hD : 0 < D) :
    gaussianRDF ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) D =
      ENNReal.ofReal (scalarGaussianRDF (σ ^ 2) D) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hS : ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hσ2
  apply le_antisymm
  · by_cases hcase : D < σ ^ 2
    · let SE : Matrix (Fin 1) (Fin 1) ℝ := D • 1
      have hSE : SE.PosDef := Matrix.PosDef.one.smul hD
      have hdiff : ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - SE).PosDef := by
        have heq : (σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - SE = (σ ^ 2 - D) • 1 := by
          dsimp [SE]; rw [← sub_smul]
        rw [heq]
        exact Matrix.PosDef.one.smul (sub_pos.mpr hcase)
      have htr : SE.trace ≤ D := by
        dsimp [SE]; simp
      have hbound := gaussianRDF_le_of_posDef_sub hS hSE hdiff htr
      have hdet_S : ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = σ ^ 2 := by simp
      have hdet_SE : SE.det = D := by dsimp [SE]; simp
      rw [hdet_S, hdet_SE, ← scalarGaussianRDF_eq_of_le hD hcase.le] at hbound
      exact hbound
    · have hle : σ ^ 2 ≤ D := not_lt.mp hcase
      have htr : ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace ≤ D := by
        simpa using hle
      rw [gaussianRDF_eq_zero_of_trace_le hS htr,
        scalarGaussianRDF_eq_zero_of_le hσ2 hle, ENNReal.ofReal_zero]
  · refine le_sInf ?_
    rintro v ⟨A, SZ, hSZ, htr, rfl⟩
    by_cases hcase : σ ^ 2 ≤ D
    · rw [scalarGaussianRDF_eq_zero_of_le hσ2 hcase, ENNReal.ofReal_zero]
      exact zero_le
    · have hgt : D < σ ^ 2 := not_le.mp hcase
      rw [scalarGaussianRDF_eq_of_le hD hgt.le]
      refine ENNReal.ofReal_le_ofReal ?_
      let a : ℝ := A 0 0
      let z : ℝ := SZ 0 0
      have hz_pos : 0 < z := by
        have hdet := hSZ.det_pos
        simpa [Matrix.det_fin_one, z] using hdet
      have htr_val :
          ((A - 1) * ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (A - 1)ᵀ + SZ).trace =
          (a - 1) ^ 2 * σ ^ 2 + z := by
        simp [Matrix.trace, Matrix.mul_apply, a, z]
        ring
      have hdet_num : (A * ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * Aᵀ + SZ).det =
          a ^ 2 * σ ^ 2 + z := by
        simp [Matrix.mul_apply, a, z]
        ring
      have hdet_den : SZ.det = z := by
        simp [z]
      rw [hdet_num, hdet_den]
      rw [htr_val] at htr
      have hz_le : z ≤ D - (a - 1) ^ 2 * σ ^ 2 := by linarith
      have hD_sub_pos : 0 < D - (a - 1) ^ 2 * σ ^ 2 := hz_pos.trans_le hz_le
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hσ2 hD) ?_) (by positivity)
      have h1 : σ ^ 2 / D ≤
          (a ^ 2 * σ ^ 2 + (D - (a - 1) ^ 2 * σ ^ 2)) / (D - (a - 1) ^ 2 * σ ^ 2) := by
        rw [div_le_div_iff₀ hD hD_sub_pos]
        have hsq : 0 ≤ (a * σ ^ 2 - (σ ^ 2 - D)) ^ 2 := sq_nonneg _
        nlinarith
      have h2 : (a ^ 2 * σ ^ 2 + (D - (a - 1) ^ 2 * σ ^ 2)) / (D - (a - 1) ^ 2 * σ ^ 2) ≤
          (a ^ 2 * σ ^ 2 + z) / z := by
        rw [add_div, div_self hD_sub_pos.ne', add_div, div_self hz_pos.ne']
        gcongr
      exact h1.trans h2

/-- **Scalar Compound RDF Supremum Formula (`\eqref{eq:rdfscalar_sup0}`–`\eqref{eq:rdfscalar}`,
Eqs. `(11)–(13)`, `preliminaries.tex:116-121`)**: for any $\sigma_\circ > 0$, $r \ge 0$, and
$D > 0$,
$$\sup_{\substack{\sigma > 0 \colon \\ |\sigma - \sigma_\circ| \le r}}
  \frac{1}{2} \log^+ \frac{\sigma^2}{D} =
  \frac{1}{2} \log^+ \frac{(\sigma_\circ + r)^2}{D}.$$ -/
theorem scalarCompoundRDF_sup_eq {σ₀ r D : ℝ} (hσ₀ : 0 < σ₀) (hr : 0 ≤ r) (hD : 0 < D) :
    (⨆ (σ : ℝ) (_ : 0 < σ) (_ : |σ - σ₀| ≤ r),
      ENNReal.ofReal (scalarGaussianRDF (σ ^ 2) D)) =
      ENNReal.ofReal (scalarGaussianRDF ((σ₀ + r) ^ 2) D) := by
  apply le_antisymm
  · refine iSup₂_le fun σ hσ ↦ iSup_le fun habs ↦ ENNReal.ofReal_le_ofReal ?_
    have hle : σ ≤ σ₀ + r := by linarith [(abs_le.mp habs).2]
    have hsq : σ ^ 2 ≤ (σ₀ + r) ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hσ, abs_of_pos (by linarith)]
      exact hle)
    exact scalarGaussianRDF_mono_left (sq_pos_of_pos hσ) hD hsq
  · have hσ_pos : 0 < σ₀ + r := by linarith
    have habs : |(σ₀ + r) - σ₀| ≤ r := by
      rw [add_sub_cancel_left, abs_of_nonneg hr]
    exact le_iSup₂_of_le (σ₀ + r) hσ_pos (le_iSup_of_le habs le_rfl)

/-- **Scalar Compound Linear-Gaussian RDF Closed Form
(`\eqref{eq:rdfscalar_sup0}`–`\eqref{eq:rdfscalar}`, Eqs. `(11)–(13)`)**: on `Fin 1`, for the
Gaussian nominal distribution $P_\circ = \mathcal{N}(0, \sigma_\circ^2 I_1)$ with
$\sigma_\circ > 0$, $r \ge 0$, and $D > 0$,
$$\sup_{P \in \mathcal{W}_r(\mathcal{N}(0, \sigma_\circ^2 I_1)) \cap \mathcal{P}_{2+\varepsilon}}
  R_P^{\mathrm{LG}}(D) =
  \mathrm{ENNReal.ofReal}\left(\frac{1}{2} \log^+ \frac{(\sigma_\circ + r)^2}{D}\right).$$ -/
theorem compoundLinearGaussianRDF_fin_one_eq {σ₀ r D : ℝ} (hσ₀ : 0 < σ₀) (ε : ℝ) (hr : 0 ≤ r)
    (hD : 0 < D) :
    compoundLinearGaussianRDF
        (multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ε r D =
      ENNReal.ofReal (scalarGaussianRDF ((σ₀ + r) ^ 2) D) := by
  have hS₀ : ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ₀)
  rw [compoundLinearGaussianRDF_multivariateGaussian_eq hS₀ ε hr D]
  apply le_antisymm
  · refine iSup₂_le fun S hS ↦ iSup_le fun hbw ↦ ?_
    let s : ℝ := S 0 0
    have hs_nonneg : 0 ≤ s := hS.diag_nonneg (i := 0)
    let σ : ℝ := Real.sqrt s
    have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg s
    have hS_eq : S = (σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [σ, s, Real.sq_sqrt hs_nonneg]
    rw [hS_eq] at hbw ⊢
    rw [buresWasserstein_fin_one hσ_nonneg hσ₀.le] at hbw
    have hσ_le : σ ≤ σ₀ + r := by linarith [(abs_le.mp hbw).2]
    by_cases hσ_pos : 0 < σ
    · rw [gaussianRDF_fin_one hσ_pos hD]
      refine ENNReal.ofReal_le_ofReal (scalarGaussianRDF_mono_left (sq_pos_of_pos hσ_pos) hD ?_)
      exact sq_le_sq.mpr (by
        rw [abs_of_pos hσ_pos, abs_of_pos (by linarith)]
        exact hσ_le)
    · have hσ_zero : σ = 0 := le_antisymm (not_lt.mp hσ_pos) hσ_nonneg
      have hzero_le : gaussianRDF ((σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) D = 0 := by
        rw [hσ_zero, sq, mul_zero, zero_smul]
        apply le_antisymm _ zero_le
        have htr_D : (((0 : Matrix (Fin 1) (Fin 1) ℝ) - 1) * (0 : Matrix (Fin 1) (Fin 1) ℝ) *
            ((0 : Matrix (Fin 1) (Fin 1) ℝ) - 1)ᵀ +
            D • (1 : Matrix (Fin 1) (Fin 1) ℝ)).trace ≤ D := by
          simp
        have h1 := gaussianRDF_le (S := (0 : Matrix (Fin 1) (Fin 1) ℝ))
          (0 : Matrix (Fin 1) (Fin 1) ℝ)
          (SZ := D • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (Matrix.PosDef.one.smul hD) htr_D
        simpa using h1
      rw [hzero_le]
      exact zero_le
  · have hσ_pos : 0 < σ₀ + r := by linarith
    let S : Matrix (Fin 1) (Fin 1) ℝ := ((σ₀ + r) ^ 2) • 1
    have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg _)
    have hbw : buresWasserstein S ((σ₀ ^ 2) • 1) ≤ r := by
      dsimp [S]
      rw [buresWasserstein_fin_one hσ_pos.le hσ₀.le, add_sub_cancel_left, abs_of_nonneg hr]
    rw [← gaussianRDF_fin_one hσ_pos hD]
    exact le_iSup₂_of_le S hS (le_iSup_of_le hbw le_rfl)

/-- **Scalar Dual Compound RDF Upper Bound (`\eqref{eq:rdfscalar}`, Eq. `(13)`)**: on `Fin 1`, for
$P_\circ = \mathcal{N}(0, \sigma_\circ^2 I_1)$ ($\sigma_\circ > 0, r \ge 0, D > 0$),
$$R_{\mathcal{N}(0, \sigma_\circ^2 I_1)}(D, r) \le
  \mathrm{ENNReal.ofReal}\left(\frac{1}{2} \log^+ \frac{(\sigma_\circ + r)^2}{D}\right).$$ -/
theorem dualCompoundRDF_fin_one_le {σ₀ r D : ℝ} (hσ₀ : 0 < σ₀) (ε : ℝ) (hr : 0 ≤ r) (hD : 0 < D) :
    dualCompoundRDF
        (multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ε r D ≤
      ENNReal.ofReal (scalarGaussianRDF ((σ₀ + r) ^ 2) D) := by
  rw [← compoundLinearGaussianRDF_fin_one_eq hσ₀ ε hr hD]
  refine iSup₂_le fun P hP ↦ iSup₂_le fun hP_2eps hW ↦ ?_
  have hP_mem : MemLp id 2 P :=
    memLp_two_of_wassersteinEDist_le IsGaussian.memLp_two_id hW
  exact (sourceRDF_le_linearGaussianRDF hP_mem D).trans
    (le_iSup₂_of_le P hP (le_iSup₂_of_le hP_2eps hW le_rfl))

/-- **Zero-radius scalar reduction (`preliminaries.tex:123`)**: at $r = 0$, the scalar compound RDF
formula reduces to the classical Shannon rate-distortion function
$\frac{1}{2} \log^+ \frac{\sigma_\circ^2}{D}$ of $\mathcal{N}(0, \sigma_\circ^2)$. -/
theorem scalarCompoundRDF_zero (σ₀ D : ℝ) :
    scalarGaussianRDF ((σ₀ + 0) ^ 2) D = scalarGaussianRDF (σ₀ ^ 2) D := by
  rw [add_zero]

/-- At $r = 0$, the scalar compound linear-Gaussian RDF on `Fin 1` equals the Shannon
rate-distortion function $\mathrm{ENNReal.ofReal}(\frac{1}{2} \log^+ \frac{\sigma_\circ^2}{D})$ of
$P_\circ = \mathcal{N}(0, \sigma_\circ^2 I_1)$ (`preliminaries.tex:123`). -/
theorem compoundLinearGaussianRDF_fin_one_zero {σ₀ D : ℝ} (hσ₀ : 0 < σ₀) (ε : ℝ) (hD : 0 < D) :
    compoundLinearGaussianRDF
        (multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ε 0 D =
      ENNReal.ofReal (scalarGaussianRDF (σ₀ ^ 2) D) := by
  rw [compoundLinearGaussianRDF_fin_one_eq hσ₀ ε le_rfl hD, add_zero]

/-- **Monotonicity of the scalar compound RDF in the ambiguity radius $r$
(`preliminaries.tex:123`)**: as the radius $r \ge 0$ of the 2-Wasserstein ambiguity ball
increases, the required compression rate $\frac{1}{2} \log^+ \frac{(\sigma_\circ + r)^2}{D}$ is
nondecreasing. -/
theorem scalarCompoundRDF_mono_radius {σ₀ r₁ r₂ D : ℝ} (hσ₀ : 0 < σ₀) (hr₁ : 0 ≤ r₁)
    (hD : 0 < D) (hle : r₁ ≤ r₂) :
    scalarGaussianRDF ((σ₀ + r₁) ^ 2) D ≤ scalarGaussianRDF ((σ₀ + r₂) ^ 2) D := by
  have h1 : 0 < σ₀ + r₁ := by linarith
  have hsq : (σ₀ + r₁) ^ 2 ≤ (σ₀ + r₂) ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_pos h1, abs_of_pos (by linarith)]
    linarith)
  exact scalarGaussianRDF_mono_left (sq_pos_of_pos h1) hD hsq

/-- **Counterexample to the literal subscript $\Sigma_\circ$ in compiled Theorem II.1 Eq. `(7)`
(`\eqref{eq:main}`, `preliminaries.tex:72`)**: in compiled Eq. `(7)`, the supremand is printed as
$R_{\mathcal{N}(0, \Sigma_\circ)}(D)$ (with fixed center covariance $\Sigma_\circ$) instead of
$R_{\mathcal{N}(0, \Sigma)}(D)$ (with the optimization variable $\Sigma$, as written in the proof
Eq. `(31)` `\eqref{eq:rdf_ineqa}` and scalar specialization Eq. `(11)` `\eqref{eq:rdfscalar_sup0}`).
For $\sigma_\circ = 1$, $r = 1$, and $D = 1$ on `Fin 1`, the literal constant-supremand formula
gives $R_{\mathcal{N}(0, 1)}(1) = 0$, whereas the true compound RDF is
$R_{\mathcal{N}(0, (1 + 1)^2)}(1) = \frac{1}{2} \log 4 = \log 2 > 0$. -/
theorem theorem_II_1_literal_subscript_typo_counterexample :
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := ((1 : ℝ) ^ 2) • 1
    let ε : ℝ := 1
    let r : ℝ := 1
    let D : ℝ := 1
    (⨆ (S : Matrix (Fin 1) (Fin 1) ℝ) (_ : S.PosSemidef) (_ : buresWasserstein S S₀ ≤ r),
      gaussianRDF S₀ D) = 0 ∧
    compoundLinearGaussianRDF (multivariateGaussian 0 S₀) ε r D =
      ENNReal.ofReal (2⁻¹ * Real.log 4) ∧
    (⨆ (S : Matrix (Fin 1) (Fin 1) ℝ) (_ : S.PosSemidef) (_ : buresWasserstein S S₀ ≤ r),
      gaussianRDF S₀ D) ≠
      compoundLinearGaussianRDF (multivariateGaussian 0 S₀) ε r D := by
  dsimp only
  have h1 : gaussianRDF (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 = 0 := by
    rw [gaussianRDF_fin_one zero_lt_one zero_lt_one,
      scalarGaussianRDF_eq_zero_of_le (by norm_num) (by norm_num), ENNReal.ofReal_zero]
  have hsup0 : (⨆ (S : Matrix (Fin 1) (Fin 1) ℝ) (_ : S.PosSemidef)
      (_ : buresWasserstein S (((1 : ℝ) ^ 2) • 1) ≤ 1),
      gaussianRDF (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1) = 0 := by
    rw [h1]
    simp
  have hcomp : compoundLinearGaussianRDF
      (multivariateGaussian 0 (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 1 1 1 =
      ENNReal.ofReal (2⁻¹ * Real.log 4) := by
    rw [compoundLinearGaussianRDF_fin_one_eq zero_lt_one 1 zero_le_one zero_lt_one,
      scalarGaussianRDF_eq_of_le zero_lt_one (by norm_num)]
    norm_num
  have hpos : 0 < 2⁻¹ * Real.log 4 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  refine ⟨hsup0, hcomp, ?_⟩
  rw [hsup0, hcomp]
  exact (ENNReal.ofReal_pos.mpr hpos).ne

/-! ### 5. Non-Sakrison-compactness of the 2-Wasserstein ball -/

private noncomputable def truncBall (R₀ : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if ‖x‖ ≤ R₀ then x else 0

private lemma measurable_truncBall (R₀ : ℝ) : Measurable (truncBall (ι := ι) R₀) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

private lemma exists_trunc_wasserstein_le
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀]
    (hP₀ : MemLp id 2 P₀) {r : ℝ} (hr : 0 < r) :
    ∃ (R₀ : ℝ) (Q₀ : Measure (EuclideanSpace ℝ ι)),
      1 ≤ R₀ ∧ IsProbabilityMeasure Q₀ ∧ (∀ᵐ y ∂Q₀, ‖y‖ ≤ R₀) ∧
        TauCeti.wassersteinEDist 2 Q₀ P₀ ≤ ENNReal.ofReal (r / 2) := by
  let F : ℕ → EuclideanSpace ℝ ι → ℝ := fun n x ↦ ‖x - truncBall ((n : ℝ) + 1) x‖ ^ 2
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) P₀ := fun n ↦
    ((measurable_id.sub (measurable_truncBall _)).norm.pow_const 2).aestronglyMeasurable
  have hbound_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) P₀ := hP₀.norm.integrable_sq
  have hbound : ∀ n : ℕ, ∀ᵐ x ∂P₀, ‖F n x‖ ≤ ‖x‖ ^ 2 := fun n ↦ .of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [F, truncBall]; split_ifs <;> simp
  have hlim : ∀ᵐ x ∂P₀, Filter.Tendsto (fun n ↦ F n x) Filter.atTop (nhds 0) :=
    .of_forall fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hx : ‖x‖ ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast (by omega : N ≤ n + 1))
      dsimp [F, truncBall]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx)), sub_self, norm_zero,
        zero_pow two_ne_zero]
  have htend := tendsto_integral_of_dominated_convergence (fun x ↦ ‖x‖ ^ 2) hF_meas
    hbound_int hbound hlim
  rw [integral_zero] at htend
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend ((r / 2) ^ 2) (by positivity)
  have hle_n : (∫ x, F n x ∂P₀) ≤ (r / 2) ^ 2 := by
    have h := (abs_lt.mp (by simpa [Real.dist_eq] using hn n le_rfl)).2; linarith
  let R₀ : ℝ := (n : ℝ) + 1
  have hR₀_one : 1 ≤ R₀ := by dsimp [R₀]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  let Q₀ : Measure (EuclideanSpace ℝ ι) := P₀.map (truncBall R₀)
  have hQ₀_prob : IsProbabilityMeasure Q₀ :=
    ⟨by rw [Measure.map_apply (measurable_truncBall R₀) .univ, Set.preimage_univ, measure_univ]⟩
  have hQ₀_ae : ∀ᵐ y ∂Q₀, ‖y‖ ≤ R₀ := by
    rw [ae_map_iff (measurable_truncBall R₀).aemeasurable
      (measurableSet_le measurable_norm measurable_const)]
    refine .of_forall fun x ↦ ?_
    dsimp [truncBall]; split_ifs with hx
    · exact hx
    · simpa only [norm_zero] using zero_le_one.trans hR₀_one
  refine ⟨R₀, Q₀, hR₀_one, hQ₀_prob, hQ₀_ae, ?_⟩
  let γ := P₀.map (fun x ↦ (x, truncBall R₀ x))
  have hγ_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ (x, truncBall R₀ x)) :=
    measurable_id.prodMk (measurable_truncBall R₀)
  have hγ : TauCeti.IsCoupling γ P₀ Q₀ :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable measurable_id.aemeasurable
      (measurable_truncBall R₀).aemeasurable Measure.map_id rfl
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hint_P₀ : Integrable (F n) P₀ :=
    hbound_int.mono' (hF_meas n) (by simpa only [F, R₀] using hbound n)
  have hint_γ : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    (integrable_map_measure ((measurable_fst.sub measurable_snd).norm.pow_const
      2).aestronglyMeasurable hγ_meas.aemeasurable).mpr hint_P₀
  have hbound_W := TauCeti.wassersteinEDist_rpow_le_lintegral (p := 2) measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top hγ
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at hbound_W
  rw [TauCeti.lintegral_edist_sq_eq_ofReal_integral hint_γ] at hbound_W
  have hint_eq : (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) = ∫ x, F n x ∂P₀ := by
    dsimp [γ]; rw [integral_map hγ_meas.aemeasurable (by fun_prop)]
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at hbound_W
  have hle_sq : TauCeti.wassersteinEDist 2 Q₀ P₀ ^ (2 : ℝ) ≤
      (ENNReal.ofReal (r / 2)) ^ (2 : ℝ) := by
    simp only [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (by positivity : 0 ≤ r / 2)]
    exact hbound_W.trans (ENNReal.ofReal_le_ofReal (hint_eq ▸ hle_n))
  have hhalf := ENNReal.rpow_le_rpow hle_sq (by positivity : (0 : ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero,
    ENNReal.rpow_one, ENNReal.rpow_one] at hhalf

private lemma mixture_dirac_mem_ball
    {Q₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure Q₀]
    {R₀ : ℝ} (hQ₀ : ∀ᵐ x ∂Q₀, ‖x‖ ≤ R₀) (y : EuclideanSpace ℝ ι)
    {p r t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 ≤ r) (hy : ‖y‖ = t)
    (hprod : p * (t + R₀) ^ 2 ≤ (r / 2) ^ 2) (ε : ℝ) :
    let P : Measure (EuclideanSpace ℝ ι) :=
      ENNReal.ofReal (1 - p) • Q₀ + ENNReal.ofReal p • Measure.dirac y
    IsProbabilityMeasure P ∧ MemLp id (ENNReal.ofReal (2 + ε)) P ∧
      TauCeti.wassersteinEDist 2 P Q₀ ≤ ENNReal.ofReal (r / 2) := by
  intro P
  have hsum : ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by simpa only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] using hsum⟩
  have hP_ae : ∀ᵐ x ∂P, ‖x‖ ≤ max R₀ t := by
    rw [ae_iff]
    have h1 : Q₀ {x | ¬ ‖x‖ ≤ max R₀ t} = 0 :=
      ae_iff.mp (hQ₀.mono fun x hx ↦ hx.trans (le_max_left _ _))
    have h2 : (Measure.dirac y) {x | ¬ ‖x‖ ≤ max R₀ t} = 0 := by
      rw [← ae_iff, ae_dirac_iff (measurableSet_le measurable_norm measurable_const)]
      exact hy.symm ▸ le_max_right R₀ t
    simp only [P, add_apply, smul_apply, smul_eq_mul, h1, h2, mul_zero, add_zero]
  refine ⟨hP_prob, MemLp.of_bound aestronglyMeasurable_id (max R₀ t) hP_ae, ?_⟩
  let γ := ENNReal.ofReal (1 - p) • Q₀.diagonalCoupling + ENNReal.ofReal p • Q₀.map (Prod.mk y)
  have hQ_mix : ENNReal.ofReal (1 - p) • Q₀ + ENNReal.ofReal p • Q₀ = Q₀ := by
    rw [← add_smul, hsum, one_smul]
  have hγ : TauCeti.IsCoupling γ P Q₀ := by
    simpa only [hQ_mix] using
      (Q₀.isCoupling_diagonalCoupling.smul (ENNReal.ofReal (1 - p))).add
        ((TauCeti.isCoupling_map_prodMk y Q₀).smul (ENNReal.ofReal p))
  have hdiag : ∫⁻ z, edist z.1 z.2 ^ 2 ∂Q₀.diagonalCoupling = 0 := by
    rw [← Q₀.measurePreserving_diagonal.lintegral_comp (measurable_edist.pow_const 2)]; simp
  have hdir : ∫⁻ z, edist z.1 z.2 ^ 2 ∂(Q₀.map (Prod.mk y)) ≤ ENNReal.ofReal ((t + R₀) ^ 2) := by
    rw [lintegral_map (measurable_edist.pow_const 2) measurable_prodMk_left]
    refine (lintegral_mono_ae (hQ₀.mono fun x hx ↦ ?_)).trans
      (by rw [lintegral_const, measure_univ, mul_one])
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg ?_ 2)
    calc dist y x ≤ ‖y‖ + ‖x‖ := dist_le_norm_add_norm y x
      _ ≤ t + R₀ := by linarith [hy]
  have hbound := TauCeti.wassersteinEDist_rpow_le_lintegral (p := 2) measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top hγ
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at hbound
  have hlint_le : ∫⁻ z, edist z.1 z.2 ^ 2 ∂γ ≤ (ENNReal.ofReal (r / 2)) ^ 2 := by
    dsimp [γ]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, hdiag,
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
    calc ENNReal.ofReal p * ∫⁻ z, edist z.1 z.2 ^ 2 ∂Measure.map (Prod.mk y) Q₀
        ≤ ENNReal.ofReal p * ENNReal.ofReal ((t + R₀) ^ 2) := by gcongr
      _ = ENNReal.ofReal (p * (t + R₀) ^ 2) := (ENNReal.ofReal_mul hp0).symm
      _ ≤ (ENNReal.ofReal (r / 2)) ^ 2 := by
        rw [← ENNReal.ofReal_pow (by positivity)]
        exact ENNReal.ofReal_le_ofReal hprod
  have hle_sq : TauCeti.wassersteinEDist 2 P Q₀ ^ (2 : ℝ) ≤ (ENNReal.ofReal (r / 2)) ^ (2 : ℝ) := by
    simpa only [ENNReal.rpow_ofNat] using hbound.trans hlint_le
  have hhalf := ENNReal.rpow_le_rpow hle_sq (by positivity : (0 : ℝ) ≤ 2⁻¹)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero,
    ENNReal.rpow_one, ENNReal.rpow_one] at hhalf

/-- **Non-Sakrison-compactness of the 2-Wasserstein ball** (`preliminaries.tex:21`,
`README.md`): for any nonempty finite dimension, any nominal source
$P_\circ \in \mathcal{P}_2(\mathbb{R}^d)$, any $\varepsilon \in \mathbb{R}$, and any radius
$r > 0$, the intersection of the closed 2-Wasserstein ball $\{P : W_2(P, P_\circ) \le r\}$ with
$\mathcal{P}_{2+\varepsilon}(\mathbb{R}^d)$ is **not** Sakrison-compact. -/
theorem not_isSakrisonCompact_wassersteinBall [Nonempty ι]
    {P₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P₀]
    (hP₀ : MemLp id 2 P₀) {ε r : ℝ} (hr : 0 < r) :
    ¬ IsSakrisonCompact {P : Measure (EuclideanSpace ℝ ι) |
      IsProbabilityMeasure P ∧ MemLp id (ENNReal.ofReal (2 + ε)) P ∧
      TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r} := by
  intro hSakr
  obtain ⟨R₀, Q₀, hR₀_one, hQ₀_prob, hQ₀_ae, hQ₀_W⟩ := exists_trunc_wasserstein_le hP₀ hr
  let δ : ℝ := r ^ 2 / 64
  obtain ⟨K, f, hK_tb, hf_meas, hf_mem, hK_bound⟩ := hSakr δ (by positivity)
  obtain ⟨M₀, hKM⟩ := hK_tb.isBounded.subset_closedBall (0 : EuclideanSpace ℝ ι)
  let M : ℝ := max M₀ 0
  have hf_norm : ∀ x, ‖f x‖ ≤ M := fun x ↦ by
    have hmem := hKM (hf_mem x); rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  classical
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single (Classical.arbitrary ι) (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  let t : ℝ := max (R₀ + 1) (max (2 * M + 1) r)
  have ht_R₀ : R₀ + 1 ≤ t := le_max_left _ _
  have ht_M : 2 * M + 1 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht_r : r ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have ht_pos : 0 < t := hr.trans_le ht_r
  let y : EuclideanSpace ℝ ι := t • e
  have hy_norm : ‖y‖ = t := by simp [y, norm_smul, he_norm, abs_of_pos ht_pos]
  let p : ℝ := r ^ 2 / (8 * (R₀ ^ 2 + t ^ 2 + 1))
  have hden_pos : 0 < 8 * (R₀ ^ 2 + t ^ 2 + 1) := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one hden_pos]; nlinarith [sq_nonneg R₀]
  have hprod : p * (t + R₀) ^ 2 ≤ (r / 2) ^ 2 := by
    have hsum_sq : (t + R₀) ^ 2 ≤ 2 * (R₀ ^ 2 + t ^ 2 + 1) := by nlinarith [sq_nonneg (t - R₀)]
    calc p * (t + R₀) ^ 2 ≤ p * (2 * (R₀ ^ 2 + t ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hsum_sq hp0
      _ = (r / 2) ^ 2 := by dsimp [p]; field_simp; ring
  let P : Measure (EuclideanSpace ℝ ι) :=
    ENNReal.ofReal (1 - p) • Q₀ + ENNReal.ofReal p • Measure.dirac y
  obtain ⟨hP_prob, hP_memLp, hP_WQ₀⟩ :=
    mixture_dirac_mem_ball hQ₀_ae y hp0 hp1 hr.le hy_norm hprod ε
  have hP_W : TauCeti.wassersteinEDist 2 P P₀ ≤ ENNReal.ofReal r := by
    refine (TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num) P Q₀ P₀).trans ?_
    calc TauCeti.wassersteinEDist 2 P Q₀ + TauCeti.wassersteinEDist 2 Q₀ P₀
        ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := add_le_add hP_WQ₀ hQ₀_W
      _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hP_int_le : (∫ x, ‖x - f x‖ ^ 2 ∂P) ≤ δ := (hK_bound P ⟨hP_prob, hP_memLp, hP_W⟩).2.2
  have hint_Q₀ : Integrable (fun x ↦ ‖x - f x‖ ^ 2) Q₀ := by
    refine Integrable.of_bound
      ((measurable_id.sub hf_meas).norm.pow_const 2).aestronglyMeasurable ((R₀ + M) ^ 2) ?_
    refine hQ₀_ae.mono fun x hx ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le x (f x)).trans (add_le_add hx (hf_norm x))) 2
  have hP_int_eq : (∫ x, ‖x - f x‖ ^ 2 ∂P) =
      (1 - p) * (∫ x, ‖x - f x‖ ^ 2 ∂Q₀) + p * ‖y - f y‖ ^ 2 := by
    dsimp [P]
    rw [integral_add_measure (hint_Q₀.smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0, integral_dirac]
  have hQ₀_nonneg : 0 ≤ (1 - p) * (∫ x, ‖x - f x‖ ^ 2 ∂Q₀) :=
    mul_nonneg (sub_nonneg.mpr hp1) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hy_sub_gt : t / 2 < ‖y - f y‖ := by
    have := norm_sub_norm_le y (f y); linarith [hy_norm, hf_norm y]
  have hy_sq_gt : (t / 2) ^ 2 < ‖y - f y‖ ^ 2 := by nlinarith
  have ht_sq_gt : R₀ ^ 2 + 1 < t ^ 2 := by nlinarith
  have hp_pos : 0 < p := div_pos (sq_pos_of_pos hr) hden_pos
  have hP_int_gt : δ < ∫ x, ‖x - f x‖ ^ 2 ∂P := by
    have h2 : p * (t / 2) ^ 2 < p * ‖y - f y‖ ^ 2 := mul_lt_mul_of_pos_left hy_sq_gt hp_pos
    have h3 : δ < p * (t / 2) ^ 2 := by
      have heq : p * (t / 2) ^ 2 = (r ^ 2 * t ^ 2) / (32 * (R₀ ^ 2 + t ^ 2 + 1)) := by
        dsimp [p]; field_simp; ring
      dsimp [δ]; rw [heq, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hr]
    linarith [h3.trans h2]
  linarith

end Papers.arxiv_2405_06528
