module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Shen, Matthew A. Psioda, Luiz M.
   Carvalho, Joseph G. Ibrahim, "ANPP: the Adapted Normalized Power Prior for Borrowing
   Information from Multiple Historical Datasets in Clinical Trials", arXiv:2404.02453 (v2),
   https://arxiv.org/abs/2404.02453. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02453.Defs
import Papers.arxiv_2404_02453.SingleDataset
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multiple-Historical-Dataset BHM, iNPP, and BNPP Foundations (Section 2.2)

Formalization of Section 2.2 and Appendix A.2 of `arXiv:2404.02453v2` (*ANPP: the Adapted
Normalized Power Prior for Borrowing Information from Multiple Historical Datasets in Clinical
Trials*, `paper2_JBS.tex`). We define the multiple-historical-dataset Bayesian hierarchical model
(BHM), the independent normalized power prior (iNPP), and the adapted normalized power prior (ANPP;
denoted `bnpp*` in Lean identifiers) for $K$ historical normal datasets with known variances,
identify the exact admissible ANPP discounting range `bnppAdmissibleDomain K` $= (\frac{1}{K+1},
1)$,
bridge the $K = 1$ iNPP directly to `singleNPPMarginalPosterior`, define the Appendix A.2
intermediate quantities, and prove conditional posterior variance and mean matching.

## Main declarations

- `Papers.«arxiv-2404.02453».bnppAdmissibleDomain`: exact admissible discounting interval
  $(\frac{1}{K+1}, 1) \subseteq (0, 1)$ formed by $f((0, \infty))$.
- `Papers.«arxiv-2404.02453».multiHistDiscountedLikelihood`,
  `Papers.«arxiv-2404.02453».multiNPPNormalizingConst`,
  `Papers.«arxiv-2404.02453».iNPPJointPosteriorKernel`,
  `Papers.«arxiv-2404.02453».iNPPMarginalPosteriorKernel`,
  `Papers.«arxiv-2404.02453».iNPPMarginalPosterior`,
  `Papers.«arxiv-2404.02453».iNPPMarginalPosterior_fin_one_eq_single`,
  `Papers.«arxiv-2404.02453».bnppJointPosteriorKernel`,
  `Papers.«arxiv-2404.02453».bnppMarginalPosteriorKernel`,
  `Papers.«arxiv-2404.02453».bnppMarginalPosterior`: multiple-dataset historical discounted
  likelihood, normalizing constant $c(a_0)$, iNPP joint/marginal posteriors, $K = 1$ iNPP reduction,
  and ANPP joint/marginal posteriors (Equation (4)) over `bnppAdmissibleDomain K`.
- `Papers.«arxiv-2404.02453».multiBHMJointKernel`,
  `Papers.«arxiv-2404.02453».multiBHMThetaMuVKernel`,
  `Papers.«arxiv-2404.02453».multiBHMThetaVKernel`,
  `Papers.«arxiv-2404.02453».multiBHMMarginalPosteriorKernel`,
  `Papers.«arxiv-2404.02453».multiBHMMarginalPosterior`: multiple-dataset BHM joint and marginal
  posterior kernels (Equation (3)).
- `Papers.«arxiv-2404.02453».multiBHMPostVar_eq_multiNPPPostVar`,
  `Papers.«arxiv-2404.02453».multiBHMPostMean_eq_multiNPPPostMean`,
  `Papers.«arxiv-2404.02453».multiBHMCondPosterior_eq_multiNPPCondPosterior`,
  `Papers.«arxiv-2404.02453».multiBHMCondPosteriorFactor_eq_multiNPPCondPosteriorFactor`:
  conditional posterior variance, mean, density, and completed-square factor matching
  (Theorem 2.2).
-/

public section

namespace Papers.arxiv_2404_02453

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 2.2 Multiple-Dataset Carriers and Posterior Kernels -/

/-- Exact admissible global-discounting domain $(\frac{1}{K+1}, 1) \subseteq (0, 1)$ formed by
the image of $v \in (0, \infty)$ under `multiDiscountMap` for $K$ historical datasets. -/
noncomputable def bnppAdmissibleDomain (K : ℕ) : Set ℝ :=
  Ioo (1 / ((K : ℝ) + 1)) 1

lemma bnppAdmissibleDomain_def (K : ℕ) :
    bnppAdmissibleDomain K = Ioo (1 / ((K : ℝ) + 1)) 1 := by rfl

lemma measurableSet_bnppAdmissibleDomain (K : ℕ) :
    MeasurableSet (bnppAdmissibleDomain K) := by
  rw [bnppAdmissibleDomain_def]
  exact measurableSet_Ioo

lemma bnppAdmissibleDomain_subset_Ioo (K : ℕ) :
    bnppAdmissibleDomain K ⊆ Ioo (0 : ℝ) 1 := by
  intro a₀ ha₀
  rw [bnppAdmissibleDomain_def, mem_Ioo] at ha₀
  have hpos : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
  exact ⟨hpos.trans ha₀.1, ha₀.2⟩

/-- Product historical discounted likelihood across $K$ historical datasets. -/
noncomputable def multiHistDiscountedLikelihood {K : ℕ} {n₀ : Fin K → ℕ}
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ a₀k : Fin K → ℝ) (θ : ℝ) : ℝ :=
  ∏ k : Fin K, singleHistDiscountedLikelihood (y₀ k) (σ₀ k) (a₀k k) θ

lemma multiHistDiscountedLikelihood_def {K : ℕ} {n₀ : Fin K → ℕ}
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ a₀k : Fin K → ℝ) (θ : ℝ) :
    multiHistDiscountedLikelihood y₀ σ₀ a₀k θ =
      ∏ k : Fin K, singleHistDiscountedLikelihood (y₀ k) (σ₀ k) (a₀k k) θ := by rfl

lemma multiHistDiscountedLikelihood_fin_one {n₀ : Fin 1 → ℕ}
    (y₀ : (k : Fin 1) → Fin (n₀ k) → ℝ) (σ₀ a₀k : Fin 1 → ℝ) (θ : ℝ) :
    multiHistDiscountedLikelihood y₀ σ₀ a₀k θ =
      singleHistDiscountedLikelihood (y₀ 0) (σ₀ 0) (a₀k 0) θ := by
  rw [multiHistDiscountedLikelihood_def, Fin.prod_univ_one]

/-- Normalizing constant $c(a_0) = \int_{\mathbb{R}} \prod_{k=1}^K L(\theta \mid y_{0k})^{a_{0k}}
\,d\theta$ for the multiple-dataset normalized power prior. -/
noncomputable def multiNPPNormalizingConst {K : ℕ} {n₀ : Fin K → ℕ}
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ a₀k : Fin K → ℝ) : ℝ :=
  ∫ θ : ℝ, multiHistDiscountedLikelihood y₀ σ₀ a₀k θ

lemma multiNPPNormalizingConst_def {K : ℕ} {n₀ : Fin K → ℕ}
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ a₀k : Fin K → ℝ) :
    multiNPPNormalizingConst y₀ σ₀ a₀k =
      ∫ θ : ℝ, multiHistDiscountedLikelihood y₀ σ₀ a₀k θ := by rfl

lemma multiNPPNormalizingConst_fin_one {n₀ : Fin 1 → ℕ}
    (y₀ : (k : Fin 1) → Fin (n₀ k) → ℝ) (σ₀ a₀k : Fin 1 → ℝ) :
    multiNPPNormalizingConst y₀ σ₀ a₀k =
      singleNPPNormalizingConst (y₀ 0) (σ₀ 0) (a₀k 0) := by
  rw [multiNPPNormalizingConst_def, singleNPPNormalizingConst_def]
  simp_rw [multiHistDiscountedLikelihood_fin_one]

/-- Independent normalized power prior (iNPP) joint posterior kernel
$\pi_{\mathrm{iNPP}}(\theta, a_0 \mid y, y_0)$ with product prior $\prod_{k=1}^K \pi_k(a_{0k})$. -/
noncomputable def iNPPJointPosteriorKernel {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (π_k : Fin K → ℝ → ℝ) (θ : ℝ) (a₀k : Fin K → ℝ) : ℝ :=
  currentNormalLikelihood y σsq θ *
    (multiHistDiscountedLikelihood y₀ σ₀ a₀k θ / multiNPPNormalizingConst y₀ σ₀ a₀k) *
    ∏ k : Fin K, π_k k (a₀k k)

lemma iNPPJointPosteriorKernel_def {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (π_k : Fin K → ℝ → ℝ) (θ : ℝ) (a₀k : Fin K → ℝ) :
    iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ a₀k =
      currentNormalLikelihood y σsq θ *
        (multiHistDiscountedLikelihood y₀ σ₀ a₀k θ / multiNPPNormalizingConst y₀ σ₀ a₀k) *
        ∏ k : Fin K, π_k k (a₀k k) := by rfl

lemma iNPPJointPosteriorKernel_fin_one_eq_single {n : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin 1 → ℕ} (y₀ : (k : Fin 1) → Fin (n₀ k) → ℝ) (σ₀ : Fin 1 → ℝ)
    (π_k : Fin 1 → ℝ → ℝ) (θ : ℝ) (a₀k : Fin 1 → ℝ) :
    iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ a₀k =
      singleNPPJointPosteriorKernel y σsq (y₀ 0) (σ₀ 0) (π_k 0) θ (a₀k 0) := by
  rw [iNPPJointPosteriorKernel_def, multiHistDiscountedLikelihood_fin_one,
    multiNPPNormalizingConst_fin_one, Fin.prod_univ_one, singleNPPJointPosteriorKernel_def,
    singleNPPJointPriorKernel_def, mul_assoc]

/-- Unnormalized marginal posterior kernel for $\theta$ under the iNPP, integrating
$a_0 = (a_{01}, \dots, a_{0K})$ over $(0, 1)^K$ (`\label{mul_npp}`). -/
noncomputable def iNPPMarginalPosteriorKernel {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (π_k : Fin K → ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ a₀k in Set.pi Set.univ fun _ : Fin K ↦ Ioo (0 : ℝ) 1,
    iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ a₀k

lemma iNPPMarginalPosteriorKernel_def {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (π_k : Fin K → ℝ → ℝ) (θ : ℝ) :
    iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k θ =
      ∫ a₀k in Set.pi Set.univ fun _ : Fin K ↦ Ioo (0 : ℝ) 1,
        iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ a₀k := by rfl

/-- Normalized marginal posterior density $\pi_{\mathrm{iNPP}}(\theta \mid y, y_0)$ under the
independent normalized power prior. -/
noncomputable def iNPPMarginalPosterior {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (π_k : Fin K → ℝ → ℝ) (θ : ℝ) : ℝ :=
  iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k θ /
    ∫ θ' : ℝ, iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k θ'

lemma iNPPMarginalPosterior_def {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (π_k : Fin K → ℝ → ℝ) (θ : ℝ) :
    iNPPMarginalPosterior y σsq y₀ σ₀ π_k θ =
      iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k θ /
        ∫ θ' : ℝ, iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k θ' := by rfl

/-- When $K = 1$, the iNPP marginal posterior kernel equals `singleNPPMarginalPosteriorKernel`. -/
theorem iNPPMarginalPosteriorKernel_fin_one_eq_single {n : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin 1 → ℕ} (y₀ : (k : Fin 1) → Fin (n₀ k) → ℝ) (σ₀ : Fin 1 → ℝ)
    (π_k : Fin 1 → ℝ → ℝ) (θ : ℝ) :
    iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k θ =
      singleNPPMarginalPosteriorKernel y σsq (y₀ 0) (σ₀ 0) (π_k 0) θ := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hpre : e ⁻¹' Ioo (0 : ℝ) 1 = Set.pi Set.univ fun _ : Fin 1 ↦ Ioo (0 : ℝ) 1 := by
    ext x
    simp [e, Set.mem_pi, Fin.forall_fin_one]
  rw [iNPPMarginalPosteriorKernel_def, singleNPPMarginalPosteriorKernel_def, ← hpre]
  have hcongr : ∫ a₀k in e ⁻¹' Ioo (0 : ℝ) 1, iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ a₀k =
      ∫ a₀k in e ⁻¹' Ioo (0 : ℝ) 1,
        singleNPPJointPosteriorKernel y σsq (y₀ 0) (σ₀ 0) (π_k 0) θ (e a₀k) := by
    refine setIntegral_congr_fun (measurableSet_Ioo.preimage e.measurable) fun a₀k _ ↦ ?_
    exact iNPPJointPosteriorKernel_fin_one_eq_single y σsq y₀ σ₀ π_k θ a₀k
  rw [hcongr]
  exact (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    e.measurableEmbedding _ (Ioo (0 : ℝ) 1)

/-- When $K = 1$, the normalized iNPP marginal posterior equals `singleNPPMarginalPosterior`, and
both integrate to $1$ over $\theta \in \mathbb{R}$. -/
theorem iNPPMarginalPosterior_fin_one_eq_single {n : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ)
    {σsq : ℝ} (hσsq : 0 < σsq) {n₀ : Fin 1 → ℕ} (hn₀ : n₀ 0 ≠ 0)
    (y₀ : (k : Fin 1) → Fin (n₀ k) → ℝ) {σ₀ : Fin 1 → ℝ} (hσ₀ : 0 < σ₀ 0)
    (π_k : Fin 1 → ℝ → ℝ) (hπ_int : IntegrableOn (π_k 0) (Ioo (0 : ℝ) 1))
    (hπ_nn : ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_k 0 a₀)
    (hπ_pos : 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_k 0 a₀) :
    (∀ θ : ℝ, iNPPMarginalPosterior y σsq y₀ σ₀ π_k θ =
      singleNPPMarginalPosterior y σsq (y₀ 0) (σ₀ 0) (π_k 0) θ) ∧
    (∫ θ : ℝ, iNPPMarginalPosterior y σsq y₀ σ₀ π_k θ = 1) ∧
    (∫ θ : ℝ, singleNPPMarginalPosterior y σsq (y₀ 0) (σ₀ 0) (π_k 0) θ = 1) := by
  have heq : ∀ θ : ℝ, iNPPMarginalPosterior y σsq y₀ σ₀ π_k θ =
      singleNPPMarginalPosterior y σsq (y₀ 0) (σ₀ 0) (π_k 0) θ := fun θ ↦ by
    simp_rw [iNPPMarginalPosterior_def, iNPPMarginalPosteriorKernel_fin_one_eq_single,
      singleNPPMarginalPosterior_def]
  have hsingle := integral_singleNPPMarginalPosterior_eq_one hn hn₀ y hσsq (y₀ 0) hσ₀
    hπ_int hπ_nn hπ_pos
  have hiNPP : ∫ θ : ℝ, iNPPMarginalPosterior y σsq y₀ σ₀ π_k θ = 1 := by
    have hfun : iNPPMarginalPosterior y σsq y₀ σ₀ π_k =
        singleNPPMarginalPosterior y σsq (y₀ 0) (σ₀ 0) (π_k 0) := funext heq
    rw [hfun, hsingle]
  exact ⟨heq, hiNPP, hsingle⟩

/-- BHM-matching normalized power prior (BNPP) joint posterior kernel
$\pi_{\mathrm{BNPP}}(\theta, a_0 \mid y, y_0)$ with dataset discounting transformations $h_k(a_0)$
and global prior $\pi(a_0)$. -/
noncomputable def bnppJointPosteriorKernel {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (h : Fin K → ℝ → ℝ) (π_a₀ : ℝ → ℝ) (θ a₀ : ℝ) : ℝ :=
  currentNormalLikelihood y σsq θ *
    (multiHistDiscountedLikelihood y₀ σ₀ (fun k ↦ h k a₀) θ /
      multiNPPNormalizingConst y₀ σ₀ (fun k ↦ h k a₀)) * π_a₀ a₀

lemma bnppJointPosteriorKernel_def {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (h : Fin K → ℝ → ℝ) (π_a₀ : ℝ → ℝ) (θ a₀ : ℝ) :
    bnppJointPosteriorKernel y σsq y₀ σ₀ h π_a₀ θ a₀ =
      currentNormalLikelihood y σsq θ *
        (multiHistDiscountedLikelihood y₀ σ₀ (fun k ↦ h k a₀) θ /
          multiNPPNormalizingConst y₀ σ₀ (fun k ↦ h k a₀)) * π_a₀ a₀ := by rfl

/-- Unnormalized marginal posterior kernel for $\theta$ under the BNPP (`\label{mul_npp}`),
integrating over the admissible BNPP discounting domain `bnppAdmissibleDomain K`
$= (\frac{1}{K+1}, 1)$. -/
noncomputable def bnppMarginalPosteriorKernel {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (h : Fin K → ℝ → ℝ) (π_a₀ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ a₀ in bnppAdmissibleDomain K, bnppJointPosteriorKernel y σsq y₀ σ₀ h π_a₀ θ a₀

lemma bnppMarginalPosteriorKernel_def {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (h : Fin K → ℝ → ℝ) (π_a₀ : ℝ → ℝ) (θ : ℝ) :
    bnppMarginalPosteriorKernel y σsq y₀ σ₀ h π_a₀ θ =
      ∫ a₀ in bnppAdmissibleDomain K,
        bnppJointPosteriorKernel y σsq y₀ σ₀ h π_a₀ θ a₀ := by rfl

/-- Normalized marginal posterior density $\pi_{\mathrm{BNPP}}(\theta \mid y, y_0)$. -/
noncomputable def bnppMarginalPosterior {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (h : Fin K → ℝ → ℝ) (π_a₀ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  bnppMarginalPosteriorKernel y σsq y₀ σ₀ h π_a₀ θ /
    ∫ θ' : ℝ, bnppMarginalPosteriorKernel y σsq y₀ σ₀ h π_a₀ θ'

lemma bnppMarginalPosterior_def {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (h : Fin K → ℝ → ℝ) (π_a₀ : ℝ → ℝ) (θ : ℝ) :
    bnppMarginalPosterior y σsq y₀ σ₀ h π_a₀ θ =
      bnppMarginalPosteriorKernel y σsq y₀ σ₀ h π_a₀ θ /
        ∫ θ' : ℝ, bnppMarginalPosteriorKernel y σsq y₀ σ₀ h π_a₀ θ' := by rfl

/-- Multiple-dataset BHM joint posterior kernel $\pi(\theta, \theta_0, \mu, v \mid y, y_0)$
(`\label{mul_bhm}`). -/
noncomputable def multiBHMJointKernel {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (π_v : ℝ → ℝ)
    (θ : ℝ) (θ₀ : Fin K → ℝ) (μ v : ℝ) : ℝ :=
  π_v v * v ^ (-((K : ℝ) + 1) / 2) *
    rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
      (1 / 2) * (∑ k : Fin K, (n₀ k : ℝ) * (y₀Bar k - θ₀ k) ^ 2 / σ₀sq k) -
      (θ - μ) ^ 2 / (2 * v) - (1 / (2 * v)) * ∑ k : Fin K, (θ₀ k - μ) ^ 2)

lemma multiBHMJointKernel_def {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (π_v : ℝ → ℝ)
    (θ : ℝ) (θ₀ : Fin K → ℝ) (μ v : ℝ) :
    multiBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v =
      π_v v * v ^ (-((K : ℝ) + 1) / 2) *
        rexp (-(n : ℝ) * (yBar - θ) ^ 2 / (2 * σsq) -
          (1 / 2) * (∑ k : Fin K, (n₀ k : ℝ) * (y₀Bar k - θ₀ k) ^ 2 / σ₀sq k) -
          (θ - μ) ^ 2 / (2 * v) - (1 / (2 * v)) * ∑ k : Fin K, (θ₀ k - μ) ^ 2) := by rfl

/-- Intermediate multiple-dataset BHM $(\theta, \mu, v)$ kernel after integrating out $\theta_0$. -/
noncomputable def multiBHMThetaMuVKernel {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (π_v : ℝ → ℝ) (θ μ v : ℝ) : ℝ :=
  ∫ θ₀ : Fin K → ℝ, multiBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v

lemma multiBHMThetaMuVKernel_def {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (π_v : ℝ → ℝ) (θ μ v : ℝ) :
    multiBHMThetaMuVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ μ v =
      ∫ θ₀ : Fin K → ℝ, multiBHMJointKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ θ₀ μ v := by rfl

/-- Multiple-dataset BHM $(\theta, v)$ kernel after integrating out $\theta_0$ and $\mu$. -/
noncomputable def multiBHMThetaVKernel {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (π_v : ℝ → ℝ) (θ v : ℝ) : ℝ :=
  ∫ μ : ℝ, multiBHMThetaMuVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ μ v

lemma multiBHMThetaVKernel_def {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (π_v : ℝ → ℝ) (θ v : ℝ) :
    multiBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v =
      ∫ μ : ℝ, multiBHMThetaMuVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ μ v := by rfl

/-- Multiple-dataset BHM unnormalized marginal posterior kernel for $\theta$ (`\label{mul_bhm}`). -/
noncomputable def multiBHMMarginalPosteriorKernel {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (π_v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), multiBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v

lemma multiBHMMarginalPosteriorKernel_def {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (π_v : ℝ → ℝ) (θ : ℝ) :
    multiBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ =
      ∫ v in Ioi (0 : ℝ), multiBHMThetaVKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ v := by rfl

/-- Multiple-dataset normalized BHM marginal posterior density $\pi_{\mathrm{BHM}}(\theta \mid y,
y_0)$. -/
noncomputable def multiBHMMarginalPosterior {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (π_v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  multiBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ /
    ∫ θ' : ℝ, multiBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ'

lemma multiBHMMarginalPosterior_def {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (π_v : ℝ → ℝ) (θ : ℝ) :
    multiBHMMarginalPosterior n σsq yBar n₀ σ₀sq y₀Bar π_v θ =
      multiBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ /
        ∫ θ' : ℝ, multiBHMMarginalPosteriorKernel n σsq yBar n₀ σ₀sq y₀Bar π_v θ' := by rfl

/-! ### Theorem 2.2 and Appendix A.2 Quantities -/

/-- Precision-inverse quantity $N_k = (\frac{n_{0k}}{\sigma_{0k}^2} + \frac{1}{v})^{-1}$. -/
noncomputable def multiN {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) (k : Fin K) : ℝ :=
  ((n₀ k : ℝ) / σ₀sq k + 1 / v)⁻¹

lemma multiN_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) (k : Fin K) :
    multiN n₀ σ₀sq v k = ((n₀ k : ℝ) / σ₀sq k + 1 / v)⁻¹ := by rfl

/-- Dataset-specific relative discounting weight
$c_k = (1 + \frac{n_{0k} v}{\sigma_{0k}^2})^{-1}$. -/
noncomputable def multiCWeight {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ)
    (k : Fin K) : ℝ :=
  (1 + (n₀ k : ℝ) * v / σ₀sq k)⁻¹

lemma multiCWeight_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) (k : Fin K) :
    multiCWeight n₀ σ₀sq v k = (1 + (n₀ k : ℝ) * v / σ₀sq k)⁻¹ := by rfl

/-- Aggregate historical precision weight $C = \sum_{k=1}^K \frac{n_{0k} N_k}{v \sigma_{0k}^2}$. -/
noncomputable def multiC {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) : ℝ :=
  ∑ k : Fin K, (n₀ k : ℝ) * multiN n₀ σ₀sq v k / (v * σ₀sq k)

lemma multiC_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) :
    multiC n₀ σ₀sq v = ∑ k : Fin K, (n₀ k : ℝ) * multiN n₀ σ₀sq v k / (v * σ₀sq k) := by rfl

/-- Precision-weighted historical sample mean $Y_k = \frac{n_{0k} \bar{y}_{0k}}{\sigma_{0k}^2}$. -/
noncomputable def multiY {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (k : Fin K) : ℝ :=
  (n₀ k : ℝ) * y₀Bar k / σ₀sq k

lemma multiY_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (k : Fin K) :
    multiY n₀ σ₀sq y₀Bar k = (n₀ k : ℝ) * y₀Bar k / σ₀sq k := by rfl

/-- Quadratic precision coefficient $A = \frac{1 + K}{v} - \frac{\sum_{k=1}^K N_k}{v^2}$. -/
noncomputable def multiA {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) : ℝ :=
  (1 + (K : ℝ)) / v - (∑ k : Fin K, multiN n₀ σ₀sq v k) / v ^ 2

lemma multiA_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) :
    multiA n₀ σ₀sq v = (1 + (K : ℝ)) / v - (∑ k : Fin K, multiN n₀ σ₀sq v k) / v ^ 2 := by rfl

/-- Linear coefficient $B = \frac{\theta}{v} + \sum_{k=1}^K \frac{N_k Y_k}{v}$ (Appendix A.2). -/
noncomputable def multiB {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (v θ : ℝ) : ℝ :=
  θ / v + ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k / v

lemma multiB_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (v θ : ℝ) :
    multiB n₀ σ₀sq y₀Bar v θ =
      θ / v + ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k / v := by rfl

/-- Global variance-to-discounting transformation
$f(v) = [1 + \sum_{k=1}^K \frac{n_{0k} / \sigma_{0k}^2}{n_{0k} / \sigma_{0k}^2 + 1 / v}]^{-1}$. -/
noncomputable def multiDiscountMap {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) : ℝ :=
  (1 + ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v))⁻¹

lemma multiDiscountMap_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) :
    multiDiscountMap n₀ σ₀sq v =
      (1 + ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v))⁻¹ := by rfl

/-- Dataset-specific discounting transformation
$h_k(a_0) = (1 + \frac{n_{0k} v}{\sigma_{0k}^2})^{-1} a_0 = c_k(v) a_0$. -/
noncomputable def multiDatasetDiscount {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ)
    (k : Fin K) (a₀ : ℝ) : ℝ :=
  multiCWeight n₀ σ₀sq v k * a₀

lemma multiDatasetDiscount_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ)
    (k : Fin K) (a₀ : ℝ) :
    multiDatasetDiscount n₀ σ₀sq v k a₀ = multiCWeight n₀ σ₀sq v k * a₀ := by rfl

/-- Effective dataset discounting weight $a_{0k}(v) = c_k(v) f(v)$ in the BNPP. -/
noncomputable def multiEffectiveDiscount {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ)
    (k : Fin K) : ℝ :=
  multiCWeight n₀ σ₀sq v k * multiDiscountMap n₀ σ₀sq v

lemma multiEffectiveDiscount_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) (k : Fin K) :
    multiEffectiveDiscount n₀ σ₀sq v k =
      multiCWeight n₀ σ₀sq v k * multiDiscountMap n₀ σ₀sq v := by rfl

/-- Precision-weighted historical pooled mean $M$ in the multiple-dataset NPP normalizing
constant (Appendix A.2). -/
noncomputable def multiHistWeightedMean {K : ℕ} (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar a₀k : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, (n₀ k : ℝ) * a₀k k * y₀Bar k / σ₀sq k) /
    (∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀sq k)

lemma multiHistWeightedMean_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq y₀Bar a₀k : Fin K → ℝ) :
    multiHistWeightedMean n₀ σ₀sq y₀Bar a₀k =
      (∑ k : Fin K, (n₀ k : ℝ) * a₀k k * y₀Bar k / σ₀sq k) /
        (∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀sq k) := by rfl

/-- Conditional posterior variance $\sigma_p^2$ under the multiple-dataset NPP. -/
noncomputable def multiNPPPostVar {K : ℕ} (n : ℕ) (σsq : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq a₀k : Fin K → ℝ) : ℝ :=
  ((n : ℝ) / σsq + ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀sq k)⁻¹

lemma multiNPPPostVar_def {K : ℕ} (n : ℕ) (σsq : ℝ) (n₀ : Fin K → ℕ) (σ₀sq a₀k : Fin K → ℝ) :
    multiNPPPostVar n σsq n₀ σ₀sq a₀k =
      ((n : ℝ) / σsq + ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀sq k)⁻¹ := by rfl

/-- Conditional posterior standard deviation $\sigma_p = \sqrt{\sigma_p^2}$ under the NPP. -/
noncomputable def multiNPPPostStd {K : ℕ} (n : ℕ) (σsq : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq a₀k : Fin K → ℝ) : ℝ :=
  √(multiNPPPostVar n σsq n₀ σ₀sq a₀k)

lemma multiNPPPostStd_def {K : ℕ} (n : ℕ) (σsq : ℝ) (n₀ : Fin K → ℕ) (σ₀sq a₀k : Fin K → ℝ) :
    multiNPPPostStd n σsq n₀ σ₀sq a₀k = √(multiNPPPostVar n σsq n₀ σ₀sq a₀k) := by rfl

/-- Conditional posterior mean $\mu_p$ under the multiple-dataset NPP. -/
noncomputable def multiNPPPostMean {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar a₀k : Fin K → ℝ) : ℝ :=
  multiNPPPostVar n σsq n₀ σ₀sq a₀k *
    ((n : ℝ) * yBar / σsq + ∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k * a₀k k / σ₀sq k)

lemma multiNPPPostMean_def {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar a₀k : Fin K → ℝ) :
    multiNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar a₀k =
      multiNPPPostVar n σsq n₀ σ₀sq a₀k *
        ((n : ℝ) * yBar / σsq + ∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k * a₀k k / σ₀sq k) := by rfl

/-- Conditional posterior density $\pi_{\mathrm{BNPP}}(\theta \mid a_0) = N(\theta \mid \mu_p,
\sigma_p^2)$. -/
noncomputable def multiNPPCondPosterior {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar a₀k : Fin K → ℝ) (θ : ℝ) : ℝ :=
  normalDensity (multiNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar a₀k)
    (multiNPPPostVar n σsq n₀ σ₀sq a₀k) θ

lemma multiNPPCondPosterior_def {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar a₀k : Fin K → ℝ) (θ : ℝ) :
    multiNPPCondPosterior n σsq yBar n₀ σ₀sq y₀Bar a₀k θ =
      normalDensity (multiNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar a₀k)
        (multiNPPPostVar n σsq n₀ σ₀sq a₀k) θ := by rfl

/-- Completed-square conditional Gaussian factor
$N(\theta \mid \mu_p, \sigma_p^2) \sigma_p \exp(\frac{\mu_p^2}{2\sigma_p^2})$. -/
noncomputable def multiNPPCondPosteriorFactor {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar a₀k : Fin K → ℝ) (θ : ℝ) : ℝ :=
  multiNPPCondPosterior n σsq yBar n₀ σ₀sq y₀Bar a₀k θ * multiNPPPostStd n σsq n₀ σ₀sq a₀k *
    rexp (multiNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar a₀k ^ 2 /
      (2 * multiNPPPostVar n σsq n₀ σ₀sq a₀k))

lemma multiNPPCondPosteriorFactor_def {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar a₀k : Fin K → ℝ) (θ : ℝ) :
    multiNPPCondPosteriorFactor n σsq yBar n₀ σ₀sq y₀Bar a₀k θ =
      multiNPPCondPosterior n σsq yBar n₀ σ₀sq y₀Bar a₀k θ * multiNPPPostStd n σsq n₀ σ₀sq a₀k *
        rexp (multiNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar a₀k ^ 2 /
          (2 * multiNPPPostVar n σsq n₀ σ₀sq a₀k)) := by rfl

/-- Conditional posterior variance $\sigma_b^2 = (\frac{n}{\sigma^2} + \frac{1}{v} -
\frac{1}{v^2 A})^{-1}$ under the multiple-dataset BHM. -/
noncomputable def multiBHMPostVar {K : ℕ} (n : ℕ) (σsq : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq : Fin K → ℝ) (v : ℝ) : ℝ :=
  ((n : ℝ) / σsq + 1 / v - 1 / (v ^ 2 * multiA n₀ σ₀sq v))⁻¹

lemma multiBHMPostVar_def {K : ℕ} (n : ℕ) (σsq : ℝ) (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) :
    multiBHMPostVar n σsq n₀ σ₀sq v =
      ((n : ℝ) / σsq + 1 / v - 1 / (v ^ 2 * multiA n₀ σ₀sq v))⁻¹ := by rfl

/-- Conditional posterior standard deviation $\sigma_b = \sqrt{\sigma_b^2}$ under the BHM. -/
noncomputable def multiBHMPostStd {K : ℕ} (n : ℕ) (σsq : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq : Fin K → ℝ) (v : ℝ) : ℝ :=
  √(multiBHMPostVar n σsq n₀ σ₀sq v)

lemma multiBHMPostStd_def {K : ℕ} (n : ℕ) (σsq : ℝ) (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) :
    multiBHMPostStd n σsq n₀ σ₀sq v = √(multiBHMPostVar n σsq n₀ σ₀sq v) := by rfl

/-- Conditional posterior mean $\mu_b$ under the multiple-dataset BHM. -/
noncomputable def multiBHMPostMean {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar : Fin K → ℝ) (v : ℝ) : ℝ :=
  ((n : ℝ) * yBar / σsq +
      ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k / (v ^ 2 * multiA n₀ σ₀sq v)) *
    multiBHMPostVar n σsq n₀ σ₀sq v

lemma multiBHMPostMean_def {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar : Fin K → ℝ) (v : ℝ) :
    multiBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v =
      ((n : ℝ) * yBar / σsq +
          ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k / (v ^ 2 * multiA n₀ σ₀sq v)) *
        multiBHMPostVar n σsq n₀ σ₀sq v := by rfl

/-- Conditional posterior density $\pi_{\mathrm{BHM}}(\theta \mid v) = N(\theta \mid \mu_b,
\sigma_b^2)$. -/
noncomputable def multiBHMCondPosterior {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar : Fin K → ℝ) (v θ : ℝ) : ℝ :=
  normalDensity (multiBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v)
    (multiBHMPostVar n σsq n₀ σ₀sq v) θ

lemma multiBHMCondPosterior_def {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar : Fin K → ℝ) (v θ : ℝ) :
    multiBHMCondPosterior n σsq yBar n₀ σ₀sq y₀Bar v θ =
      normalDensity (multiBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v)
        (multiBHMPostVar n σsq n₀ σ₀sq v) θ := by rfl

/-- Completed-square conditional Gaussian factor
$N(\theta \mid \mu_b, \sigma_b^2) \sigma_b \exp(\frac{\mu_b^2}{2\sigma_b^2})$. -/
noncomputable def multiBHMCondPosteriorFactor {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar : Fin K → ℝ) (v θ : ℝ) : ℝ :=
  multiBHMCondPosterior n σsq yBar n₀ σ₀sq y₀Bar v θ * multiBHMPostStd n σsq n₀ σ₀sq v *
    rexp (multiBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v ^ 2 /
      (2 * multiBHMPostVar n σsq n₀ σ₀sq v))

lemma multiBHMCondPosteriorFactor_def {K : ℕ} (n : ℕ) (σsq yBar : ℝ) (n₀ : Fin K → ℕ)
    (σ₀sq y₀Bar : Fin K → ℝ) (v θ : ℝ) :
    multiBHMCondPosteriorFactor n σsq yBar n₀ σ₀sq y₀Bar v θ =
      multiBHMCondPosterior n σsq yBar n₀ σ₀sq y₀Bar v θ * multiBHMPostStd n σsq n₀ σ₀sq v *
        rexp (multiBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v ^ 2 /
          (2 * multiBHMPostVar n σsq n₀ σ₀sq v)) := by rfl

/-- Auxiliary BNPP weight factor $Q(a_0)$ (`Theorem 2.2`, `\label{multiple}`). -/
noncomputable def multiQ {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (v a₀ : ℝ) : ℝ :=
  rexp (-a₀ / (2 * multiC n₀ σ₀sq v) *
    ((1 / v) * ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k) ^ 2) *
  √(a₀ * multiC n₀ σ₀sq v)

lemma multiQ_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (v a₀ : ℝ) :
    multiQ n₀ σ₀sq y₀Bar v a₀ =
      rexp (-a₀ / (2 * multiC n₀ σ₀sq v) *
        ((1 / v) * ∑ k : Fin K, multiN n₀ σ₀sq v k * multiY n₀ σ₀sq y₀Bar k) ^ 2) *
      √(a₀ * multiC n₀ σ₀sq v) := by rfl

/-- Auxiliary BHM weight factor $R(v)$ (`Theorem 2.2`, `\label{multiple}`). -/
noncomputable def multiR {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (v : ℝ) : ℝ :=
  v ^ (-((K : ℝ) + 1) / 2) * (∏ k : Fin K, √(multiN n₀ σ₀sq v k)) * (√(multiA n₀ σ₀sq v))⁻¹ *
    rexp ((∑ k : Fin K, multiY n₀ σ₀sq y₀Bar k * multiN n₀ σ₀sq v k) ^ 2 /
      (2 * v ^ 2 * multiA n₀ σ₀sq v)) *
    rexp ((1 / 2) * ∑ k : Fin K, multiY n₀ σ₀sq y₀Bar k ^ 2 * multiN n₀ σ₀sq v k)

lemma multiR_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ) (v : ℝ) :
    multiR n₀ σ₀sq y₀Bar v =
      v ^ (-((K : ℝ) + 1) / 2) * (∏ k : Fin K, √(multiN n₀ σ₀sq v k)) * (√(multiA n₀ σ₀sq v))⁻¹ *
        rexp ((∑ k : Fin K, multiY n₀ σ₀sq y₀Bar k * multiN n₀ σ₀sq v k) ^ 2 /
          (2 * v ^ 2 * multiA n₀ σ₀sq v)) *
        rexp ((1 / 2) * ∑ k : Fin K, multiY n₀ σ₀sq y₀Bar k ^ 2 * multiN n₀ σ₀sq v k) := by rfl

/-- Exact absolute derivative $\lvert \frac{df(v)}{dv}\rvert$ of `multiDiscountMap`. -/
noncomputable def multiDiscountAbsDeriv {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) : ℝ :=
  (1 + ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v)) ^ (-2 : ℤ) *
    ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) * ((n₀ k : ℝ) / σ₀sq k + 1 / v) ^ (-2 : ℤ) * v ^ (-2 : ℤ)

lemma multiDiscountAbsDeriv_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ) :
    multiDiscountAbsDeriv n₀ σ₀sq v =
      (1 + ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v)) ^ (-2 : ℤ) *
        ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) *
          ((n₀ k : ℝ) / σ₀sq k + 1 / v) ^ (-2 : ℤ) * v ^ (-2 : ℤ) := by rfl

/-! ### Structural and Positivity Lemmas for Appendix A.2 Quantities -/

lemma multiN_pos {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) (k : Fin K) : 0 < multiN n₀ σ₀sq v k := by
  rw [multiN, inv_pos]
  exact add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (hσ₀ k).le) (one_div_pos.mpr hv)

lemma multiN_lt_v {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) (k : Fin K) :
    multiN n₀ σ₀sq v k < v := by
  rw [multiN]
  have h1 : 0 < (n₀ k : ℝ) / σ₀sq k :=
    div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k))) (hσ₀ k)
  have h2 : 0 < 1 / v := one_div_pos.mpr hv
  rw [inv_lt_comm₀ (by linarith) hv, ← one_div]
  linarith

lemma multiCWeight_eq_multiN_div_v {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ)
    {v : ℝ} (hv : v ≠ 0) (k : Fin K) :
    multiCWeight n₀ σ₀sq v k = multiN n₀ σ₀sq v k / v := by
  rw [multiCWeight, multiN]
  have h : 1 + (n₀ k : ℝ) * v / σ₀sq k = v * ((n₀ k : ℝ) / σ₀sq k + 1 / v) := by
    field_simp; ring
  rw [h, mul_inv]; ring

lemma multiCWeight_pos {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) (k : Fin K) : 0 < multiCWeight n₀ σ₀sq v k := by
  rw [multiCWeight_eq_multiN_div_v n₀ σ₀sq hv.ne' k]
  exact div_pos (multiN_pos hv hσ₀ k) hv

lemma multiCWeight_lt_one {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) (k : Fin K) :
    multiCWeight n₀ σ₀sq v k < 1 := by
  rw [multiCWeight_eq_multiN_div_v n₀ σ₀sq hv.ne' k, div_lt_one hv]
  exact multiN_lt_v hv hn₀ hσ₀ k

lemma one_sub_multiCWeight_eq {K : ℕ} (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) (k : Fin K) :
    1 - multiCWeight n₀ σ₀sq v k =
      ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v) := by
  let r := (n₀ k : ℝ) / σ₀sq k
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (hσ₀ k).le
  have h2 : 0 < 1 / v := one_div_pos.mpr hv
  have hne : r + 1 / v ≠ 0 := (by linarith : 0 < r + 1 / v).ne'
  have hvne : v ≠ 0 := hv.ne'
  rw [multiCWeight_eq_multiN_div_v n₀ σ₀sq hvne k, multiN]
  change 1 - (r + 1 / v)⁻¹ / v = r / (r + 1 / v)
  rw [← one_div (r + 1 / v)]
  field_simp [hne, hvne]; ring

lemma sum_multiN_le {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    (∑ k : Fin K, multiN n₀ σ₀sq v k) ≤ (K : ℝ) * v := by
  calc
    (∑ k : Fin K, multiN n₀ σ₀sq v k) ≤ ∑ _k : Fin K, v := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [multiN]
      have h1 : 0 ≤ (n₀ k : ℝ) / σ₀sq k := div_nonneg (Nat.cast_nonneg _) (hσ₀ k).le
      have h2 : 0 < 1 / v := one_div_pos.mpr hv
      simpa [one_div] using inv_anti₀ h2 (by linarith : 1 / v ≤ (n₀ k : ℝ) / σ₀sq k + 1 / v)
    _ = (K : ℝ) * v := by simp

lemma multiA_pos {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) : 0 < multiA n₀ σ₀sq v := by
  rw [multiA]
  have hsum := sum_multiN_le (n₀ := n₀) hv hσ₀
  have hrew : (1 + (K : ℝ)) / v - (∑ k : Fin K, multiN n₀ σ₀sq v k) / v ^ 2 =
      (v * (1 + (K : ℝ)) - ∑ k : Fin K, multiN n₀ σ₀sq v k) / v ^ 2 := by
    have hvne : v ≠ 0 := hv.ne'; field_simp
  rw [hrew]
  exact div_pos (by linarith) (sq_pos_of_pos hv)

lemma multiC_eq_sum_cWeight {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) {v : ℝ} (hv : v ≠ 0) :
    multiC n₀ σ₀sq v = ∑ k : Fin K, (n₀ k : ℝ) * multiCWeight n₀ σ₀sq v k / σ₀sq k := by
  rw [multiC]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [multiCWeight_eq_multiN_div_v n₀ σ₀sq hv k]; ring

lemma multiC_nonneg {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) : 0 ≤ multiC n₀ σ₀sq v := by
  rw [multiC]
  exact Finset.sum_nonneg fun k _ ↦
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (multiN_pos hv hσ₀ k).le) (mul_pos hv (hσ₀ k)).le

lemma multiC_pos {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hK : 0 < K) (hv : 0 < v) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    0 < multiC n₀ σ₀sq v := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  rw [multiC]
  refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
  exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k))) (multiN_pos hv hσ₀ k))
    (mul_pos hv (hσ₀ k))

/-- Algebraic identity $K - \sum_{k=1}^K N_k / v = v C$ (Appendix A.2, line 638). -/
lemma sub_sum_multiN_div_v_eq_mul_multiC {K : ℕ} (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    (K : ℝ) - (∑ k : Fin K, multiN n₀ σ₀sq v k / v) = v * multiC n₀ σ₀sq v := by
  have h1 : (K : ℝ) - (∑ k : Fin K, multiN n₀ σ₀sq v k / v) =
      ∑ k : Fin K, (1 - multiCWeight n₀ σ₀sq v k) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
       mul_one]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (multiCWeight_eq_multiN_div_v n₀ σ₀sq hv.ne' k).symm
  rw [h1, multiC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_sub_multiCWeight_eq n₀ hv hσ₀ k, multiN]
  have hvne : v ≠ 0 := hv.ne'
  have hσne : σ₀sq k ≠ 0 := (hσ₀ k).ne'
  field_simp

/-- Equivalent expressions for $f(v)$ from Appendix A.2 (lines 641–645). -/
theorem multiDiscountMap_eq_inv_sub {K : ℕ} (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    multiDiscountMap n₀ σ₀sq v =
        1 / ((1 + (K : ℝ)) - ∑ k : Fin K, multiCWeight n₀ σ₀sq v k) ∧
      multiDiscountMap n₀ σ₀sq v =
        v / (v * (1 + (K : ℝ)) - ∑ k : Fin K, multiN n₀ σ₀sq v k) := by
  have hsum : (∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v)) =
      (K : ℝ) - ∑ k : Fin K, multiCWeight n₀ σ₀sq v k := by
    calc
      (∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v)) =
          ∑ k : Fin K, (1 - multiCWeight n₀ σ₀sq v k) :=
        Finset.sum_congr rfl fun k _ ↦ (one_sub_multiCWeight_eq n₀ hv hσ₀ k).symm
      _ = (K : ℝ) - ∑ k : Fin K, multiCWeight n₀ σ₀sq v k := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
  have hfirst : multiDiscountMap n₀ σ₀sq v =
      1 / ((1 + (K : ℝ)) - ∑ k : Fin K, multiCWeight n₀ σ₀sq v k) := by
    rw [multiDiscountMap, hsum, one_div]; ring_nf
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hsumN : (∑ k : Fin K, multiCWeight n₀ σ₀sq v k) =
      (∑ k : Fin K, multiN n₀ σ₀sq v k) / v := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ multiCWeight_eq_multiN_div_v n₀ σ₀sq hv.ne' k
  rw [hsumN]
  have hvne : v ≠ 0 := hv.ne'; field_simp

/-- Expanded reciprocal formula for $c_k(v) f(v)$ from Appendix A.2 (lines 648–650). -/
theorem multiEffectiveDiscount_eq {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (v : ℝ)
    (k : Fin K) :
    multiEffectiveDiscount n₀ σ₀sq v k =
      (1 + (n₀ k : ℝ) * v / σ₀sq k +
        (1 + (n₀ k : ℝ) * v / σ₀sq k) *
          ∑ j : Fin K, ((n₀ j : ℝ) / σ₀sq j) / ((n₀ j : ℝ) / σ₀sq j + 1 / v))⁻¹ := by
  rw [multiEffectiveDiscount, multiCWeight, multiDiscountMap, ← mul_inv]
  congr 1; ring

lemma multiDiscountMap_pos {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) : 0 < multiDiscountMap n₀ σ₀sq v := by
  rw [multiDiscountMap, inv_pos]
  have hsum : 0 ≤ ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have h1 : 0 ≤ (n₀ k : ℝ) / σ₀sq k := div_nonneg (Nat.cast_nonneg _) (hσ₀ k).le
    have h2 : 0 < 1 / v := one_div_pos.mpr hv
    exact div_nonneg h1 (by linarith)
  linarith

lemma multiDiscountMap_mem_Ioo {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hK : 0 < K) (hv : 0 < v) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    multiDiscountMap n₀ σ₀sq v ∈ Ioo (0 : ℝ) 1 := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  rw [multiDiscountMap, mem_Ioo]
  have hsum_pos : 0 < ∑ k : Fin K, ((n₀ k : ℝ) / σ₀sq k) / ((n₀ k : ℝ) / σ₀sq k + 1 / v) := by
    refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
    have h1 : 0 < (n₀ k : ℝ) / σ₀sq k :=
      div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k))) (hσ₀ k)
    exact div_pos h1 (add_pos h1 (one_div_pos.mpr hv))
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

lemma multiEffectiveDiscount_mem_Ioo {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hK : 0 < K) (hv : 0 < v) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) (k : Fin K) :
    multiEffectiveDiscount n₀ σ₀sq v k ∈ Ioo (0 : ℝ) 1 := by
  rw [multiEffectiveDiscount, mem_Ioo]
  have hc_pos := multiCWeight_pos (n₀ := n₀) hv hσ₀ k
  have hc_lt := multiCWeight_lt_one hv hn₀ hσ₀ k
  have hf := multiDiscountMap_mem_Ioo hK hv hn₀ hσ₀
  exact ⟨mul_pos hc_pos hf.1, by nlinarith [hf.1, hf.2, hc_pos, hc_lt]⟩

/-! ### Conditional Posterior Variance and Mean Matching (Appendix A.2, lines 627–645) -/

/-- Precision difference identity
$\frac{1}{v} - \frac{1}{v^2 A} = \frac{v K - \sum_{k=1}^K N_k}{v (v (1 + K) - \sum_{k=1}^K N_k)}
= f(v) C$ (Appendix A.2, line 634). -/
theorem inv_v_sub_inv_v_sq_multiA {K : ℕ} (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    1 / v - 1 / (v ^ 2 * multiA n₀ σ₀sq v) =
        (v * (K : ℝ) - ∑ k : Fin K, multiN n₀ σ₀sq v k) /
          (v * (v * (1 + (K : ℝ)) - ∑ k : Fin K, multiN n₀ σ₀sq v k)) ∧
      1 / v - 1 / (v ^ 2 * multiA n₀ σ₀sq v) =
        multiDiscountMap n₀ σ₀sq v * multiC n₀ σ₀sq v := by
  have hsum := sum_multiN_le (n₀ := n₀) hv hσ₀
  have hden_ne : v * (1 + (K : ℝ)) - ∑ k : Fin K, multiN n₀ σ₀sq v k ≠ 0 := by linarith
  have hvne : v ≠ 0 := hv.ne'
  have hvsqA : v ^ 2 * multiA n₀ σ₀sq v =
      v * (1 + (K : ℝ)) - ∑ k : Fin K, multiN n₀ σ₀sq v k := by
    rw [multiA]; field_simp
  have hfirst : 1 / v - 1 / (v ^ 2 * multiA n₀ σ₀sq v) =
      (v * (K : ℝ) - ∑ k : Fin K, multiN n₀ σ₀sq v k) /
        (v * (v * (1 + (K : ℝ)) - ∑ k : Fin K, multiN n₀ σ₀sq v k)) := by
    rw [hvsqA]; field_simp; ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst, (multiDiscountMap_eq_inv_sub n₀ hv hσ₀).2]
  have hnum : v * (K : ℝ) - ∑ k : Fin K, multiN n₀ σ₀sq v k = v ^ 2 * multiC n₀ σ₀sq v := by
    calc
      v * (K : ℝ) - ∑ k : Fin K, multiN n₀ σ₀sq v k =
          v * ((K : ℝ) - ∑ k : Fin K, multiN n₀ σ₀sq v k / v) := by
        rw [mul_sub, ← Finset.sum_div, mul_div_cancel₀ _ hvne]
      _ = v * (v * multiC n₀ σ₀sq v) := by rw [sub_sum_multiN_div_v_eq_mul_multiC n₀ hv hσ₀]
      _ = v ^ 2 * multiC n₀ σ₀sq v := by ring
  rw [hnum]; field_simp

/-- Equality of BHM and BNPP conditional posterior variances $\sigma_b^2(v) =
\sigma_p^2(c_k(v) f(v))$ (Appendix A.2, line 629). -/
theorem multiBHMPostVar_eq_multiNPPPostVar {K : ℕ} (n : ℕ) (σsq : ℝ)
    (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ} {v : ℝ} (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    multiBHMPostVar n σsq n₀ σ₀sq v =
      multiNPPPostVar n σsq n₀ σ₀sq (multiEffectiveDiscount n₀ σ₀sq v) := by
  rw [multiBHMPostVar, multiNPPPostVar]
  congr 1
  have hsum : (∑ k : Fin K, (n₀ k : ℝ) * multiEffectiveDiscount n₀ σ₀sq v k / σ₀sq k) =
      multiDiscountMap n₀ σ₀sq v * multiC n₀ σ₀sq v := by
    rw [multiC_eq_sum_cWeight n₀ σ₀sq hv.ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [multiEffectiveDiscount]; ring
  rw [hsum, ← (inv_v_sub_inv_v_sq_multiA n₀ hv hσ₀).2]; ring

/-- Equality of BHM and BNPP conditional posterior means $\mu_b(v) = \mu_p(c_k(v) f(v))$
(Appendix A.2, lines 632–638). -/
theorem multiBHMPostMean_eq_multiNPPPostMean {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ} (y₀Bar : Fin K → ℝ) {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    multiBHMPostMean n σsq yBar n₀ σ₀sq y₀Bar v =
      multiNPPPostMean n σsq yBar n₀ σ₀sq y₀Bar (multiEffectiveDiscount n₀ σ₀sq v) := by
  rw [multiBHMPostMean, multiNPPPostMean, multiBHMPostVar_eq_multiNPPPostVar n σsq n₀ hv hσ₀,
    mul_comm]
  congr 2
  have hvne : v ≠ 0 := hv.ne'
  have hvsqA : v ^ 2 * multiA n₀ σ₀sq v =
      v * (1 + (K : ℝ)) - ∑ j : Fin K, multiN n₀ σ₀sq v j := by
    rw [multiA]; field_simp
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hvsqA, multiEffectiveDiscount, (multiDiscountMap_eq_inv_sub n₀ hv hσ₀).2,
    multiCWeight_eq_multiN_div_v n₀ σ₀sq hvne k, multiY]
  have hsum := sum_multiN_le (n₀ := n₀) hv hσ₀
  have hden_ne : v * (1 + (K : ℝ)) - ∑ j : Fin K, multiN n₀ σ₀sq v j ≠ 0 := by linarith
  field_simp

/-- Equality of BHM and BNPP conditional posterior Gaussian densities
$\pi_{\mathrm{BHM}}(\theta \mid v) = \pi_{\mathrm{BNPP}}(\theta \mid f(v))$. -/
theorem multiBHMCondPosterior_eq_multiNPPCondPosterior {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ} (y₀Bar : Fin K → ℝ) {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) (θ : ℝ) :
    multiBHMCondPosterior n σsq yBar n₀ σ₀sq y₀Bar v θ =
      multiNPPCondPosterior n σsq yBar n₀ σ₀sq y₀Bar (multiEffectiveDiscount n₀ σ₀sq v) θ := by
  rw [multiBHMCondPosterior, multiNPPCondPosterior,
    multiBHMPostMean_eq_multiNPPPostMean n σsq yBar n₀ y₀Bar hv hσ₀,
    multiBHMPostVar_eq_multiNPPPostVar n σsq n₀ hv hσ₀]

/-- Equality of the completed-square conditional posterior factors in Appendix A.2 (lines 569,
624, 660, 668, 676): $\sigma_b N(\mu_b, \sigma_b^2) \exp(\mu_b^2 / (2\sigma_b^2)) =
\sigma_p N(\mu_p, \sigma_p^2) \exp(\mu_p^2 / (2\sigma_p^2))$ at $a_{0k} = c_k(v) f(v)$. -/
theorem multiBHMCondPosteriorFactor_eq_multiNPPCondPosteriorFactor {K : ℕ} (n : ℕ) (σsq yBar : ℝ)
    (n₀ : Fin K → ℕ) {σ₀sq : Fin K → ℝ} (y₀Bar : Fin K → ℝ) {v : ℝ}
    (hv : 0 < v) (hσ₀ : ∀ k, 0 < σ₀sq k) (θ : ℝ) :
    multiBHMCondPosteriorFactor n σsq yBar n₀ σ₀sq y₀Bar v θ =
      multiNPPCondPosteriorFactor n σsq yBar n₀ σ₀sq y₀Bar
        (multiEffectiveDiscount n₀ σ₀sq v) θ := by
  rw [multiBHMCondPosteriorFactor, multiNPPCondPosteriorFactor,
    multiBHMCondPosterior_eq_multiNPPCondPosterior n σsq yBar n₀ y₀Bar hv hσ₀ θ,
    multiBHMPostStd, multiNPPPostStd,
    multiBHMPostVar_eq_multiNPPPostVar n σsq n₀ hv hσ₀,
    multiBHMPostMean_eq_multiNPPPostMean n σsq yBar n₀ y₀Bar hv hσ₀]

end Papers.arxiv_2404_02453
