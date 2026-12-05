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

public import Papers.arxiv_2404_02453.MultiMarginalization
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Theorem 2.2: Multiple-Dataset BNPP/BHM Posterior Equivalence and Integrability

Formalization of the inverse variance-to-discounting map $f^{-1}$, dataset discounting transform
$h_k(a_0)$, induced BHM variance prior $\pi(v) = \frac{Q(f(v)) \lvert f'(v)\rvert}{R(v)} \pi(f(v))$,
kernel/posterior probability integrability ($\int = 1$) for both the iNPP and ANPP models, and
**Theorem 2.2** equating `bnppMarginalPosterior` directly with `multiBHMMarginalPosterior`
(`arXiv:2404.02453v2`, `paper2_JBS.tex`, Section 2.2 and Appendix A.2).

## Main declarations

- `Papers.«arxiv-2404.02453».multiDiscountMapInv`: inverse $f^{-1}$ of `multiDiscountMap` mapping
  `bnppAdmissibleDomain K` $= (\frac{1}{K+1}, 1)$ onto $(0, \infty)$.
- `Papers.«arxiv-2404.02453».multiDiscountMap_not_mem_Ioc`: proof that $(0, \frac{1}{K+1}]$ lies
  strictly outside $f((0, \infty))$.
- `Papers.«arxiv-2404.02453».multiBNPPDiscountTransform`,
  `Papers.«arxiv-2404.02453».multiBNPPDiscountTransform_mem_Ioo`: ANPP discounting function
  $h_k(a_0) = (1 + \frac{n_{0k} f^{-1}(a_0)}{\sigma_{0k}^2})^{-1} a_0 \in (0, 1)$.
- `Papers.«arxiv-2404.02453».multiQ_pos`, `Papers.«arxiv-2404.02453».multiR_pos`,
  `Papers.«arxiv-2404.02453».multiInducedPriorV`,
  `Papers.«arxiv-2404.02453».multiInducedPriorV_spec`,
  `Papers.«arxiv-2404.02453».multiInducedPriorV_pos`: positivity of $Q, R$ and the explicit
  induced BHM variance prior solving Theorem 2.2.
- `Papers.«arxiv-2404.02453».integrable_iNPPMarginalPosteriorKernel`,
  `Papers.«arxiv-2404.02453».integral_iNPPMarginalPosterior_eq_one`,
  `Papers.«arxiv-2404.02453».integrable_bnppMarginalPosteriorKernel`,
  `Papers.«arxiv-2404.02453».integral_bnppMarginalPosterior_eq_one`,
  `Papers.«arxiv-2404.02453».integrable_multiBHMMarginalPosteriorKernel`,
  `Papers.«arxiv-2404.02453».integral_multiBHMMarginalPosterior_eq_one`: continuity, $L^1$
  integrability, strict positivity, and $\int_{\mathbb{R}} = 1$ probability normalization for the
  iNPP, ANPP, and multiple-dataset BHM marginal posteriors.
- `Papers.«arxiv-2404.02453».multiBNPPBHMPropConst`,
  `Papers.«arxiv-2404.02453».multiBNPP_BHM_thetaV_kernel_eq`,
  `Papers.«arxiv-2404.02453».multiBNPP_BHM_marginalPosterior_eq`,
  `Papers.«arxiv-2404.02453».bnppMarginalPosterior_eq_multiBHMMarginalPosterior`: **Theorem 2.2**
  equating `bnppMarginalPosterior` and `multiBHMMarginalPosterior`.
-/

public section

namespace Papers.arxiv_2404_02453

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Inverse Discounting Transformation and Admissible Domain Properties -/

/-- Inverse $f^{-1}(a_0)$ of the multiple-dataset variance-to-discounting transformation
`multiDiscountMap n₀ σ₀sq` on $v \in (0, \infty)$. -/
noncomputable def multiDiscountMapInv {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (a₀ : ℝ) :
    ℝ :=
  Function.invFunOn (multiDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) a₀

lemma multiDiscountMapInv_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ) (a₀ : ℝ) :
    multiDiscountMapInv n₀ σ₀sq a₀ =
      Function.invFunOn (multiDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) a₀ := by rfl

/-- Left-inverse identity $f^{-1}(f(v)) = v$ for all $v > 0$. -/
theorem multiDiscountMapInv_multiDiscountMap {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) {v : ℝ} (hv : 0 < v) :
    multiDiscountMapInv n₀ σ₀sq (multiDiscountMap n₀ σ₀sq v) = v :=
  (strictAntiOn_multiDiscountMap hK hn₀ hσ₀).injOn.leftInvOn_invFunOn hv

/-- Right-inverse identity $f(f^{-1}(a_0)) = a_0$ on `bnppAdmissibleDomain K`. -/
theorem multiDiscountMap_multiDiscountMapInv {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) {a₀ : ℝ}
    (ha₀ : a₀ ∈ bnppAdmissibleDomain K) :
    multiDiscountMap n₀ σ₀sq (multiDiscountMapInv n₀ σ₀sq a₀) = a₀ := by
  have himg : a₀ ∈ multiDiscountMap n₀ σ₀sq '' Ioi (0 : ℝ) :=
    (image_multiDiscountMap_Ioi hK hn₀ hσ₀).symm ▸ ha₀
  rw [multiDiscountMapInv_def]
  exact Function.invFunOn_eq himg

/-- Positivity $f^{-1}(a_0) > 0$ on `bnppAdmissibleDomain K`. -/
theorem multiDiscountMapInv_pos {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) {a₀ : ℝ}
    (ha₀ : a₀ ∈ bnppAdmissibleDomain K) :
    0 < multiDiscountMapInv n₀ σ₀sq a₀ := by
  have himg : a₀ ∈ multiDiscountMap n₀ σ₀sq '' Ioi (0 : ℝ) :=
    (image_multiDiscountMap_Ioi hK hn₀ hσ₀).symm ▸ ha₀
  obtain ⟨v, hv, rfl⟩ := himg
  rwa [multiDiscountMapInv_multiDiscountMap hK hn₀ hσ₀ hv]

/-- Bijection between `bnppAdmissibleDomain K` $= (\frac{1}{K+1}, 1)$ and $(0, \infty)$ under
`multiDiscountMapInv n₀ σ₀sq`. -/
theorem multiDiscountMapInv_bijOn {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    BijOn (multiDiscountMapInv n₀ σ₀sq) (bnppAdmissibleDomain K) (Ioi (0 : ℝ)) := by
  refine ⟨fun _ ha₀ ↦ multiDiscountMapInv_pos hK hn₀ hσ₀ ha₀, ?_, ?_⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have h := congrArg (multiDiscountMap n₀ σ₀sq) heq
    rwa [multiDiscountMap_multiDiscountMapInv hK hn₀ hσ₀ ha₁,
      multiDiscountMap_multiDiscountMapInv hK hn₀ hσ₀ ha₂] at h
  · intro v hv
    exact ⟨multiDiscountMap n₀ σ₀sq v, multiDiscountMap_mem_bnppAdmissibleDomain hK hv hn₀ hσ₀,
      multiDiscountMapInv_multiDiscountMap hK hn₀ hσ₀ hv⟩

/-- Strict antitonicity of $f^{-1}$ on `bnppAdmissibleDomain K`. -/
theorem strictAntiOn_multiDiscountMapInv {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    StrictAntiOn (multiDiscountMapInv n₀ σ₀sq) (bnppAdmissibleDomain K) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have hv₁ : 0 < multiDiscountMapInv n₀ σ₀sq a₁ := multiDiscountMapInv_pos hK hn₀ hσ₀ ha₁
  have hv₂ : 0 < multiDiscountMapInv n₀ σ₀sq a₂ := multiDiscountMapInv_pos hK hn₀ hσ₀ ha₂
  by_contra hle
  have hle' : multiDiscountMapInv n₀ σ₀sq a₁ ≤ multiDiscountMapInv n₀ σ₀sq a₂ :=
    le_of_not_gt hle
  have hanti := (strictAntiOn_multiDiscountMap hK hn₀ hσ₀).antitoneOn hv₁ hv₂ hle'
  rw [multiDiscountMap_multiDiscountMapInv hK hn₀ hσ₀ ha₁,
    multiDiscountMap_multiDiscountMapInv hK hn₀ hσ₀ ha₂] at hanti
  exact not_lt_of_ge hanti hlt

/-- For $K > 0$, $(0, \frac{1}{K+1}]$ lies strictly outside the range $f((0, \infty))$. -/
theorem multiDiscountMap_not_mem_Ioc {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} {v : ℝ}
    (hK : 0 < K) (hv : 0 < v) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) :
    multiDiscountMap n₀ σ₀sq v ∉ Ioc (0 : ℝ) (1 / ((K : ℝ) + 1)) := by
  have hm := multiDiscountMap_mem_bnppAdmissibleDomain hK hv hn₀ hσ₀
  rw [bnppAdmissibleDomain_def, mem_Ioo] at hm
  intro hmem
  exact absurd hmem.2 (not_le_of_gt hm.1)

/-- Dataset-specific BNPP discounting transformation
$h_k(a_0) = (1 + \frac{n_{0k} f^{-1}(a_0)}{\sigma_{0k}^2})^{-1} a_0$ expressed directly as a
function of $a_0$ (Theorem 2.2, line 207). -/
noncomputable def multiBNPPDiscountTransform {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ)
    (k : Fin K) (a₀ : ℝ) : ℝ :=
  multiCWeight n₀ σ₀sq (multiDiscountMapInv n₀ σ₀sq a₀) k * a₀

lemma multiBNPPDiscountTransform_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq : Fin K → ℝ)
    (k : Fin K) (a₀ : ℝ) :
    multiBNPPDiscountTransform n₀ σ₀sq k a₀ =
      multiCWeight n₀ σ₀sq (multiDiscountMapInv n₀ σ₀sq a₀) k * a₀ := by rfl

/-- Evaluating `multiBNPPDiscountTransform` at $a_0 = f(v)$ recovers `multiEffectiveDiscount`. -/
@[simp]
theorem multiBNPPDiscountTransform_multiDiscountMap {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) {v : ℝ} (hv : 0 < v)
    (k : Fin K) :
    multiBNPPDiscountTransform n₀ σ₀sq k (multiDiscountMap n₀ σ₀sq v) =
      multiEffectiveDiscount n₀ σ₀sq v k := by
  rw [multiBNPPDiscountTransform_def, multiDiscountMapInv_multiDiscountMap hK hn₀ hσ₀ hv,
    multiEffectiveDiscount_def]

/-- For every $a_0 \in \mathrm{bnppAdmissibleDomain}\ K$, the dataset-specific BNPP weight
$h_k(a_0)$ lies strictly in $(0, 1)$. -/
theorem multiBNPPDiscountTransform_mem_Ioo {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) {a₀ : ℝ}
    (ha₀ : a₀ ∈ bnppAdmissibleDomain K) (k : Fin K) :
    multiBNPPDiscountTransform n₀ σ₀sq k a₀ ∈ Ioo (0 : ℝ) 1 := by
  have himg : a₀ ∈ multiDiscountMap n₀ σ₀sq '' Ioi (0 : ℝ) :=
    (image_multiDiscountMap_Ioi hK hn₀ hσ₀).symm ▸ ha₀
  obtain ⟨v, hv, rfl⟩ := himg
  rw [multiBNPPDiscountTransform_multiDiscountMap hK hn₀ hσ₀ hv k]
  exact multiEffectiveDiscount_mem_Ioo hK hv hn₀ hσ₀ k

/-! ### Positivity of $Q, R$ and Explicit Induced BHM Variance Prior $\pi(v)$ -/

/-- Strict positivity of $Q(a_0)$ for $v > 0, a_0 > 0, K > 0, n_{0k} \ne 0, \sigma_{0k}^2 > 0$. -/
theorem multiQ_pos {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} (y₀Bar : Fin K → ℝ)
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) {v a₀ : ℝ}
    (hv : 0 < v) (ha₀ : 0 < a₀) :
    0 < multiQ n₀ σ₀sq y₀Bar v a₀ := by
  have hC : 0 < multiC n₀ σ₀sq v := multiC_pos hK hv hn₀ hσ₀
  rw [multiQ_def]
  exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (mul_pos ha₀ hC))

/-- Strict positivity of $R(v)$ for $v > 0, \sigma_{0k}^2 > 0$. -/
theorem multiR_pos {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ} (y₀Bar : Fin K → ℝ)
    (hσ₀ : ∀ k, 0 < σ₀sq k) {v : ℝ} (hv : 0 < v) :
    0 < multiR n₀ σ₀sq y₀Bar v := by
  have hA : 0 < multiA n₀ σ₀sq v := multiA_pos hv hσ₀
  have hprod : 0 < ∏ k : Fin K, √(multiN n₀ σ₀sq v k) :=
    Finset.prod_pos fun k _ ↦ Real.sqrt_pos.mpr (multiN_pos hv hσ₀ k)
  rw [multiR_def]
  exact mul_pos
    (mul_pos
      (mul_pos (mul_pos (Real.rpow_pos_of_pos hv _) hprod) (inv_pos.mpr (Real.sqrt_pos.mpr hA)))
      (Real.exp_pos _))
    (Real.exp_pos _)

/-- Explicit induced BHM variance prior
$\pi(v) = \frac{Q(f(v)) \lvert f'(v)\rvert}{R(v)} \pi(f(v))$ solving the prior-matching equation
$Q(f(v)) \lvert f'(v)\rvert \pi(f(v)) = R(v) \pi(v)$ of Theorem 2.2 (`\label{multiple}`). -/
noncomputable def multiInducedPriorV {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ)
    (π_a₀ : ℝ → ℝ) (v : ℝ) : ℝ :=
  multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
    multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) /
    multiR n₀ σ₀sq y₀Bar v

lemma multiInducedPriorV_def {K : ℕ} (n₀ : Fin K → ℕ) (σ₀sq y₀Bar : Fin K → ℝ)
    (π_a₀ : ℝ → ℝ) (v : ℝ) :
    multiInducedPriorV n₀ σ₀sq y₀Bar π_a₀ v =
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) /
        multiR n₀ σ₀sq y₀Bar v := by rfl

/-- `multiInducedPriorV` satisfies the Theorem 2.2 prior-matching relation
$Q(f(v)) \lvert f'(v)\rvert \pi(f(v)) = R(v) \pi(v)$ for all $v > 0$. -/
theorem multiInducedPriorV_spec {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (y₀Bar : Fin K → ℝ) (hσ₀ : ∀ k, 0 < σ₀sq k) (π_a₀ : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
      multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
    multiR n₀ σ₀sq y₀Bar v * multiInducedPriorV n₀ σ₀sq y₀Bar π_a₀ v := by
  rw [multiInducedPriorV_def, mul_div_cancel₀ _ (multiR_pos y₀Bar hσ₀ hv).ne']

/-- Strict positivity of `multiInducedPriorV` for $v > 0$ whenever $\pi(f(v)) > 0$. -/
theorem multiInducedPriorV_pos {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (y₀Bar : Fin K → ℝ) (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k)
    {π_a₀ : ℝ → ℝ} {v : ℝ} (hv : 0 < v) (hπ : 0 < π_a₀ (multiDiscountMap n₀ σ₀sq v)) :
    0 < multiInducedPriorV n₀ σ₀sq y₀Bar π_a₀ v := by
  have hf : 0 < multiDiscountMap n₀ σ₀sq v := multiDiscountMap_pos hv hσ₀
  exact div_pos
    (mul_pos (mul_pos (multiQ_pos y₀Bar hK hn₀ hσ₀ hv hf)
      (multiDiscountAbsDeriv_pos hK hv hn₀ hσ₀)) hπ)
    (multiR_pos y₀Bar hσ₀ hv)

/-! ### Integrability and Unit Normalization of the iNPP Marginal Posterior -/

private lemma restrict_univ_pi_Ioo {K : ℕ} :
    (volume : Measure (Fin K → ℝ)).restrict (Set.pi Set.univ fun _ : Fin K ↦ Ioo (0 : ℝ) 1) =
      Measure.pi (fun _ : Fin K ↦ (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) := by
  change (Measure.pi (fun _ : Fin K ↦ (volume : Measure ℝ))).restrict
      (Set.pi Set.univ fun _ : Fin K ↦ Ioo (0 : ℝ) 1) = _
  exact Measure.restrict_pi_pi (μ := fun _ : Fin K ↦ (volume : Measure ℝ))
    (fun _ : Fin K ↦ Ioo (0 : ℝ) 1)

private lemma aestronglyMeasurable_iNPPJointPosteriorKernel {n K : ℕ} (hK : 0 < K)
    (y : Fin n → ℝ) (σsq : ℝ) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    {π_k : Fin K → ℝ → ℝ} (hπ_int : ∀ k, IntegrableOn (π_k k) (Ioo (0 : ℝ) 1)) (θ : ℝ) :
    AEStronglyMeasurable (iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ)
      ((volume : Measure (Fin K → ℝ)).restrict
        (Set.pi Set.univ fun _ : Fin K ↦ Ioo (0 : ℝ) 1)) := by
  let S : Set (Fin K → ℝ) := Set.pi Set.univ fun _ : Fin K ↦ Ioo (0 : ℝ) 1
  let Afun : (Fin K → ℝ) → ℝ := fun a₀k ↦ ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2
  let Mfun : (Fin K → ℝ) → ℝ := fun a₀k ↦
    multiHistWeightedMean n₀ (fun k ↦ σ₀ k ^ 2) (fun k ↦ sampleMean (y₀ k)) a₀k
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hA_cont : Continuous Afun := by
    dsimp [Afun]; fun_prop
  have hA_pos : ∀ a₀k ∈ S, 0 < Afun a₀k := fun a₀k ha₀k ↦ by
    let k₀ : Fin K := ⟨0, hK⟩
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha₀k k trivial).1.le) (sq_nonneg _)
    · exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k₀)))
        (ha₀k k₀ trivial).1) (sq_pos_of_pos (hσ₀ k₀))
  have hM_cont : ContinuousOn Mfun S := by
    have hrew : Mfun = fun a₀k ↦
        (∑ k : Fin K, (n₀ k : ℝ) * a₀k k * sampleMean (y₀ k) / σ₀ k ^ 2) / Afun a₀k := by
      ext a₀k; dsimp [Mfun, Afun]; rw [multiHistWeightedMean_def]
    rw [hrew]
    exact ContinuousOn.div (Continuous.continuousOn (by fun_prop)) hA_cont.continuousOn
      fun a₀k ha₀k ↦ (hA_pos a₀k ha₀k).ne'
  have hlik_cont : ContinuousOn (fun a₀k : Fin K → ℝ ↦
      currentNormalLikelihood y σsq θ *
        ((√(2 * π * (Afun a₀k)⁻¹))⁻¹ * rexp (-(θ - Mfun a₀k) ^ 2 / (2 * (Afun a₀k)⁻¹)))) S := by
    have hAinv_cont : ContinuousOn (fun a₀k ↦ (Afun a₀k)⁻¹) S :=
      hA_cont.continuousOn.inv₀ fun a₀k ha₀k ↦ (hA_pos a₀k ha₀k).ne'
    have hAinv_pos : ∀ a₀k ∈ S, 0 < (Afun a₀k)⁻¹ := fun a₀k ha₀k ↦ inv_pos.mpr (hA_pos a₀k ha₀k)
    have hsqrt_ne : ∀ a₀k ∈ S, √(2 * π * (Afun a₀k)⁻¹) ≠ 0 := fun a₀k ha₀k ↦
      (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAinv_pos a₀k ha₀k))).ne'
    have hden_ne : ∀ a₀k ∈ S, (2 : ℝ) * (Afun a₀k)⁻¹ ≠ 0 := fun a₀k ha₀k ↦
      (mul_pos two_pos (hAinv_pos a₀k ha₀k)).ne'
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact ((continuousOn_const.mul hAinv_cont).sqrt).inv₀ hsqrt_ne
    · refine ContinuousOn.rexp (ContinuousOn.div ?_ (continuousOn_const.mul hAinv_cont) hden_ne)
      exact ((continuousOn_const.sub hM_cont).pow 2).neg
  have hprod_int : Integrable (fun a₀k : Fin K → ℝ ↦ ∏ k : Fin K, π_k k (a₀k k))
      ((volume : Measure (Fin K → ℝ)).restrict S) := by
    dsimp [S]
    rw [restrict_univ_pi_Ioo]
    exact Integrable.fintype_prod fun k ↦ hπ_int k
  have hm : AEStronglyMeasurable (fun a₀k : Fin K → ℝ ↦
      currentNormalLikelihood y σsq θ *
        ((√(2 * π * (Afun a₀k)⁻¹))⁻¹ * rexp (-(θ - Mfun a₀k) ^ 2 / (2 * (Afun a₀k)⁻¹))) *
        ∏ k : Fin K, π_k k (a₀k k))
      ((volume : Measure (Fin K → ℝ)).restrict S) :=
    (hlik_cont.aestronglyMeasurable hS_meas).mul hprod_int.aestronglyMeasurable
  refine hm.congr (ae_restrict_of_forall_mem hS_meas fun a₀k ha₀k ↦ ?_)
  rw [iNPPJointPosteriorKernel_def,
    multiHistNormalizedLikelihood_eq_normalDensity hn₀ y₀ hσ₀ (hA_pos a₀k ha₀k) θ,
    normalDensity_of_nonneg (inv_nonneg.mpr (hA_pos a₀k ha₀k).le)]

private lemma iNPPJointPosteriorKernel_norm_le {n K : ℕ} (hK : 0 < K) (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ)
    {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k) (π_k : Fin K → ℝ → ℝ) (θ : ℝ) :
    ∀ᵐ a₀k ∂(volume : Measure (Fin K → ℝ)).restrict
        (Set.pi Set.univ fun _ : Fin K ↦ Ioo (0 : ℝ) 1),
      ‖iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ a₀k‖ ≤
        (√((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π)) *
          currentNormalLikelihood y σsq θ) * ∏ k : Fin K, |π_k k (a₀k k)| := by
  let S : Set (Fin K → ℝ) := Set.pi Set.univ fun _ : Fin K ↦ Ioo (0 : ℝ) 1
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  refine ae_restrict_of_forall_mem hS_meas fun a₀k ha₀k ↦ ?_
  have hA₀ : 0 < ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2 := by
    let k₀ : Fin K := ⟨0, hK⟩
    refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha₀k k trivial).1.le) (sq_nonneg _)
    · exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k₀)))
        (ha₀k k₀ trivial).1) (sq_pos_of_pos (hσ₀ k₀))
  have hnn : 0 ≤ multiHistDiscountedLikelihood y₀ σ₀ a₀k θ /
      multiNPPNormalizingConst y₀ σ₀ a₀k :=
    multiHistNormalizedLikelihood_nonneg hn₀ y₀ hσ₀ hA₀ θ
  have hle : multiHistDiscountedLikelihood y₀ σ₀ a₀k θ /
      multiNPPNormalizingConst y₀ σ₀ a₀k ≤
      √((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π)) :=
    multiHistNormalizedLikelihood_le hn₀ y₀ hσ₀ (fun k ↦ (ha₀k k trivial).2.le) hA₀ θ
  rw [iNPPJointPosteriorKernel_def, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (currentNormalLikelihood_pos y σsq θ), abs_of_nonneg hnn, Finset.abs_prod]
  have hL_nn : 0 ≤ currentNormalLikelihood y σsq θ := (currentNormalLikelihood_pos y σsq θ).le
  have hP_nn : 0 ≤ ∏ k : Fin K, |π_k k (a₀k k)| := Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
  calc currentNormalLikelihood y σsq θ *
        (multiHistDiscountedLikelihood y₀ σ₀ a₀k θ / multiNPPNormalizingConst y₀ σ₀ a₀k) *
        ∏ k : Fin K, |π_k k (a₀k k)|
      ≤ currentNormalLikelihood y σsq θ *
          √((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π)) *
          ∏ k : Fin K, |π_k k (a₀k k)| := by gcongr
    _ = (√((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π)) *
          currentNormalLikelihood y σsq θ) * ∏ k : Fin K, |π_k k (a₀k k)| := by ring

lemma continuous_iNPPMarginalPosteriorKernel {n K : ℕ} (hK : 0 < K) (y : Fin n → ℝ)
    {σsq : ℝ} (hσsq : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    {π_k : Fin K → ℝ → ℝ} (hπ_int : ∀ k, IntegrableOn (π_k k) (Ioo (0 : ℝ) 1)) :
    Continuous (iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k) := by
  let S : Set (Fin K → ℝ) := Set.pi Set.univ fun _ : Fin K ↦ Ioo (0 : ℝ) 1
  let C : ℝ := √((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π))
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [show iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k = fun θ ↦
      ∫ a₀k in S, iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ a₀k from
    funext (iNPPMarginalPosteriorKernel_def y σsq y₀ σ₀ π_k)]
  have hbound_int : IntegrableOn (fun a₀k : Fin K → ℝ ↦ C * ∏ k : Fin K, |π_k k (a₀k k)|) S := by
    dsimp [S]
    rw [IntegrableOn, restrict_univ_pi_Ioo]
    exact (Integrable.fintype_prod fun k ↦ (hπ_int k).abs).const_mul C
  refine continuous_of_dominated (bound := fun a₀k ↦ C * ∏ k : Fin K, |π_k k (a₀k k)|)
    (aestronglyMeasurable_iNPPJointPosteriorKernel hK y σsq hn₀ y₀ hσ₀ hπ_int) ?_ hbound_int ?_
  · intro θ
    filter_upwards [iNPPJointPosteriorKernel_norm_le hK y σsq hn₀ y₀ hσ₀ π_k θ] with a₀k ha₀k
    have hL : currentNormalLikelihood y σsq θ ≤ 1 := currentNormalLikelihood_le_one y hσsq.le θ
    have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
    have hP_nn : 0 ≤ ∏ k : Fin K, |π_k k (a₀k k)| := Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
    calc ‖iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ a₀k‖
        ≤ (C * currentNormalLikelihood y σsq θ) * ∏ k : Fin K, |π_k k (a₀k k)| := ha₀k
      _ ≤ (C * 1) * ∏ k : Fin K, |π_k k (a₀k k)| := by gcongr
      _ = C * ∏ k : Fin K, |π_k k (a₀k k)| := by ring
  · refine ae_restrict_of_forall_mem hS_meas fun a₀k _ ↦ ?_
    rw [show (fun θ : ℝ ↦ iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ a₀k) =
        fun θ : ℝ ↦ currentNormalLikelihood y σsq θ *
          (multiHistDiscountedLikelihood y₀ σ₀ a₀k θ /
            multiNPPNormalizingConst y₀ σ₀ a₀k) * ∏ k : Fin K, π_k k (a₀k k) from
      funext fun θ ↦ iNPPJointPosteriorKernel_def y σsq y₀ σ₀ π_k θ a₀k]
    have hcont_L : Continuous fun θ : ℝ ↦ multiHistDiscountedLikelihood y₀ σ₀ a₀k θ := by
      simp_rw [multiHistDiscountedLikelihood_def, singleHistDiscountedLikelihood_def, sumSqSub_def]
      refine continuous_finsetProd _ fun k _ ↦ Continuous.rpow_const (by fun_prop) fun θ ↦ ?_
      exact Or.inl (mul_pos (Real.rpow_pos_of_pos (hσ₀ k) _) (Real.exp_pos _)).ne'
    exact ((continuous_currentNormalLikelihood y σsq).mul (hcont_L.div_const _)).mul_const _

/-- $L^1$ integrability of `iNPPMarginalPosteriorKernel` over $\theta \in \mathbb{R}$. -/
theorem integrable_iNPPMarginalPosteriorKernel {n K : ℕ} (hn : n ≠ 0) (hK : 0 < K)
    (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    {π_k : Fin K → ℝ → ℝ} (hπ_int : ∀ k, IntegrableOn (π_k k) (Ioo (0 : ℝ) 1)) :
    Integrable (iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k) := by
  let S : Set (Fin K → ℝ) := Set.pi Set.univ fun _ : Fin K ↦ Ioo (0 : ℝ) 1
  let C : ℝ := √((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π))
  have hcont := continuous_iNPPMarginalPosteriorKernel hK y hσsq hn₀ y₀ hσ₀ hπ_int
  have hdom : Integrable (fun θ : ℝ ↦
      (C * ∫ a₀k in S, ∏ k : Fin K, |π_k k (a₀k k)|) * currentNormalLikelihood y σsq θ) :=
    (integrable_currentNormalLikelihood hn y hσsq).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun θ ↦ ?_)
  rw [iNPPMarginalPosteriorKernel_def]
  have hint_g : IntegrableOn (fun a₀k : Fin K → ℝ ↦
      (C * currentNormalLikelihood y σsq θ) * ∏ k : Fin K, |π_k k (a₀k k)|) S := by
    dsimp [S]
    rw [IntegrableOn, restrict_univ_pi_Ioo]
    exact (Integrable.fintype_prod fun k ↦ (hπ_int k).abs).const_mul _
  have hint : IntegrableOn (iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ) S :=
    hint_g.mono' (aestronglyMeasurable_iNPPJointPosteriorKernel hK y σsq hn₀ y₀ hσ₀ hπ_int θ)
      (iNPPJointPosteriorKernel_norm_le hK y σsq hn₀ y₀ hσ₀ π_k θ)
  have hmono := (MeasureTheory.norm_integral_le_integral_norm
    (iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ : (Fin K → ℝ) → ℝ)).trans
    (integral_mono_ae hint.norm hint_g
      (iNPPJointPosteriorKernel_norm_le hK y σsq hn₀ y₀ hσ₀ π_k θ))
  calc ‖∫ a₀k in S, iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ a₀k‖
      ≤ ∫ a₀k in S, (C * currentNormalLikelihood y σsq θ) * ∏ k : Fin K, |π_k k (a₀k k)| := hmono
    _ = (C * ∫ a₀k in S, ∏ k : Fin K, |π_k k (a₀k k)|) * currentNormalLikelihood y σsq θ := by
        rw [integral_const_mul]; ring

lemma iNPPMarginalPosteriorKernel_pos {n K : ℕ} (hK : 0 < K) (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ)
    {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k) {π_k : Fin K → ℝ → ℝ}
    (hπ_int : ∀ k, IntegrableOn (π_k k) (Ioo (0 : ℝ) 1))
    (hπ_nn : ∀ k, ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_k k a₀)
    (hπ_pos : ∀ k, 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_k k a₀) (θ : ℝ) :
    0 < iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k θ := by
  let S : Set (Fin K → ℝ) := Set.pi Set.univ fun _ : Fin K ↦ Ioo (0 : ℝ) 1
  let C : ℝ := √((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π))
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hnn : 0 ≤ iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k θ := by
    rw [iNPPMarginalPosteriorKernel_def]
    refine setIntegral_nonneg hS_meas fun a₀k ha₀k ↦ ?_
    have hA₀ : 0 < ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2 := by
      let k₀ : Fin K := ⟨0, hK⟩
      refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha₀k k trivial).1.le) (sq_nonneg _)
      · exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k₀)))
          (ha₀k k₀ trivial).1) (sq_pos_of_pos (hσ₀ k₀))
    rw [iNPPJointPosteriorKernel_def]
    exact mul_nonneg
      (mul_nonneg (currentNormalLikelihood_pos y σsq θ).le
        (multiHistNormalizedLikelihood_nonneg hn₀ y₀ hσ₀ hA₀ θ))
      (Finset.prod_nonneg fun k _ ↦ hπ_nn k (a₀k k) (ha₀k k trivial))
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  rw [iNPPMarginalPosteriorKernel_def] at hzero
  have hint_g : IntegrableOn (fun a₀k : Fin K → ℝ ↦
      (C * currentNormalLikelihood y σsq θ) * ∏ k : Fin K, |π_k k (a₀k k)|) S := by
    dsimp [S]; rw [IntegrableOn, restrict_univ_pi_Ioo]
    exact (Integrable.fintype_prod fun k ↦ (hπ_int k).abs).const_mul _
  have hint : IntegrableOn (iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ) S :=
    hint_g.mono' (aestronglyMeasurable_iNPPJointPosteriorKernel hK y σsq hn₀ y₀ hσ₀ hπ_int θ)
      (iNPPJointPosteriorKernel_norm_le hK y σsq hn₀ y₀ hσ₀ π_k θ)
  have hae_nn : 0 ≤ᵐ[(volume : Measure (Fin K → ℝ)).restrict S]
      iNPPJointPosteriorKernel y σsq y₀ σ₀ π_k θ :=
    ae_restrict_of_forall_mem hS_meas fun a₀k ha₀k ↦ by
      have hA₀ : 0 < ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2 := by
        let k₀ : Fin K := ⟨0, hK⟩
        refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
        · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha₀k k trivial).1.le) (sq_nonneg _)
        · exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k₀)))
            (ha₀k k₀ trivial).1) (sq_pos_of_pos (hσ₀ k₀))
      rw [iNPPJointPosteriorKernel_def]
      exact mul_nonneg
        (mul_nonneg (currentNormalLikelihood_pos y σsq θ).le
          (multiHistNormalizedLikelihood_nonneg hn₀ y₀ hσ₀ hA₀ θ))
        (Finset.prod_nonneg fun k _ ↦ hπ_nn k (a₀k k) (ha₀k k trivial))
  have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp hzero.symm
  have hae_prod : ∀ᵐ a₀k ∂(volume : Measure (Fin K → ℝ)).restrict S,
      ∏ k : Fin K, π_k k (a₀k k) = 0 := by
    filter_upwards [hae_zero, ae_restrict_mem hS_meas] with a₀k ha₀k_eq ha₀k_mem
    have hA₀ : 0 < ∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2 := by
      let k₀ : Fin K := ⟨0, hK⟩
      refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ha₀k_mem k trivial).1.le) (sq_nonneg _)
      · exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k₀)))
          (ha₀k_mem k₀ trivial).1) (sq_pos_of_pos (hσ₀ k₀))
    rw [Pi.zero_apply, iNPPJointPosteriorKernel_def,
      multiHistNormalizedLikelihood_eq_normalDensity hn₀ y₀ hσ₀ hA₀ θ] at ha₀k_eq
    have hfac : currentNormalLikelihood y σsq θ *
        normalDensity (multiHistWeightedMean n₀ (fun k ↦ σ₀ k ^ 2)
          (fun k ↦ sampleMean (y₀ k)) a₀k)
          (∑ k : Fin K, (n₀ k : ℝ) * a₀k k / σ₀ k ^ 2)⁻¹ θ ≠ 0 :=
      (mul_pos (currentNormalLikelihood_pos y σsq θ)
        (normalDensity_pos (inv_pos.mpr hA₀) θ)).ne'
    exact (mul_eq_zero.mp ha₀k_eq).resolve_left hfac
  have hint_prod_zero : ∫ a₀k in S, ∏ k : Fin K, π_k k (a₀k k) = 0 :=
    integral_eq_zero_of_ae hae_prod
  have hint_prod_pos : 0 < ∫ a₀k in S, ∏ k : Fin K, π_k k (a₀k k) := by
    dsimp [S]
    rw [restrict_univ_pi_Ioo,
      integral_fintype_prod_eq_prod (fun k x ↦ π_k k x)]
    exact Finset.prod_pos fun k _ ↦ hπ_pos k
  linarith

/-- Probability density normalization $\int_{\mathbb{R}} \pi_{\mathrm{iNPP}}(\theta \mid y, y_0)
\,d\theta = 1$. -/
theorem integral_iNPPMarginalPosterior_eq_one {n K : ℕ} (hn : n ≠ 0) (hK : 0 < K)
    (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    {π_k : Fin K → ℝ → ℝ} (hπ_int : ∀ k, IntegrableOn (π_k k) (Ioo (0 : ℝ) 1))
    (hπ_nn : ∀ k, ∀ a₀ ∈ Ioo (0 : ℝ) 1, 0 ≤ π_k k a₀)
    (hπ_pos : ∀ k, 0 < ∫ a₀ in Ioo (0 : ℝ) 1, π_k k a₀) :
    ∫ θ : ℝ, iNPPMarginalPosterior y σsq y₀ σ₀ π_k θ = 1 := by
  have hZ_pos : 0 < ∫ θ : ℝ, iNPPMarginalPosteriorKernel y σsq y₀ σ₀ π_k θ :=
    integral_pos_of_integrable_nonneg_ne_zero
      (continuous_iNPPMarginalPosteriorKernel hK y hσsq hn₀ y₀ hσ₀ hπ_int)
      (integrable_iNPPMarginalPosteriorKernel hn hK y hσsq hn₀ y₀ hσ₀ hπ_int)
      (fun θ ↦ (iNPPMarginalPosteriorKernel_pos hK y σsq hn₀ y₀ hσ₀ hπ_int hπ_nn hπ_pos θ).le)
      (iNPPMarginalPosteriorKernel_pos hK y σsq hn₀ y₀ hσ₀ hπ_int hπ_nn hπ_pos 0).ne'
  simp_rw [iNPPMarginalPosterior_def, integral_div, div_self hZ_pos.ne']

/-! ### Integrability and Unit Normalization of the BNPP Marginal Posterior -/

private lemma continuousOn_multiEffectiveDiscount {K : ℕ} (n₀ : Fin K → ℕ)
    {σ₀sq : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀sq k) (k : Fin K) :
    ContinuousOn (fun v ↦ multiEffectiveDiscount n₀ σ₀sq v k) (Ioi (0 : ℝ)) := by
  have hc : ContinuousOn (fun v ↦ multiCWeight n₀ σ₀sq v k) (Ioi (0 : ℝ)) := by
    rw [show (fun v ↦ multiCWeight n₀ σ₀sq v k) = fun v ↦ (1 + (n₀ k : ℝ) * v / σ₀sq k)⁻¹ from
      funext fun v ↦ multiCWeight_def n₀ σ₀sq v k]
    refine ContinuousOn.inv₀ (by fun_prop) fun v hv ↦ ?_
    have hv_pos : 0 < v := hv
    exact (add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hv_pos.le) (hσ₀ k).le)).ne'
  have hf : ContinuousOn (multiDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) := by
    rw [show multiDiscountMap n₀ σ₀sq =
        fun v ↦ (1 + ∑ j : Fin K, ((n₀ j : ℝ) / σ₀sq j) / ((n₀ j : ℝ) / σ₀sq j + 1 / v))⁻¹ from
      funext (multiDiscountMap_def n₀ σ₀sq)]
    have hden_ne : ∀ j : Fin K, ∀ v ∈ Ioi (0 : ℝ), (n₀ j : ℝ) / σ₀sq j + 1 / v ≠ 0 :=
      fun j v hv ↦ (add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (hσ₀ j).le)
        (one_div_pos.mpr hv)).ne'
    have hsum : ContinuousOn (fun v : ℝ ↦
        1 + ∑ j : Fin K, ((n₀ j : ℝ) / σ₀sq j) / ((n₀ j : ℝ) / σ₀sq j + 1 / v)) (Ioi (0 : ℝ)) :=
      continuousOn_const.add (continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.div (continuousOn_const.add (continuousOn_const.div continuousOn_id
          fun v hv ↦ (mem_Ioi.mp hv).ne')) (hden_ne j))
    refine hsum.inv₀ fun v hv ↦ ?_
    have hnn : 0 ≤ ∑ j : Fin K, ((n₀ j : ℝ) / σ₀sq j) / ((n₀ j : ℝ) / σ₀sq j + 1 / v) :=
      Finset.sum_nonneg fun j _ ↦ div_nonneg (div_nonneg (Nat.cast_nonneg _) (hσ₀ j).le)
        (add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg _) (hσ₀ j).le)
          (one_div_pos.mpr hv)).le
    linarith
  have hfun : (fun v ↦ multiEffectiveDiscount n₀ σ₀sq v k) =
      fun v ↦ multiCWeight n₀ σ₀sq v k * multiDiscountMap n₀ σ₀sq v :=
    funext fun v ↦ multiEffectiveDiscount_def n₀ σ₀sq v k
  rw [hfun]
  exact hc.mul hf

private lemma integrableOn_absDeriv_mul_prior {K : ℕ} {n₀ : Fin K → ℕ} {σ₀sq : Fin K → ℝ}
    (hK : 0 < K) (hn₀ : ∀ k, n₀ k ≠ 0) (hσ₀ : ∀ k, 0 < σ₀sq k) {π_a₀ : ℝ → ℝ}
    (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K)) :
    IntegrableOn (fun v ↦ multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v))
      (Ioi (0 : ℝ)) := by
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (multiDiscountMap n₀ σ₀sq) (-multiDiscountAbsDeriv n₀ σ₀sq v)
        (Ioi (0 : ℝ)) v :=
    fun v hv ↦ (hasDerivAt_multiDiscountMap n₀ hσ₀ hv).hasDerivWithinAt
  have hinj : InjOn (multiDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) :=
    (strictAntiOn_multiDiscountMap hK hn₀ hσ₀).injOn
  have hback := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
    π_a₀).mp (by rwa [image_multiDiscountMap_Ioi hK hn₀ hσ₀])
  refine hback.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, abs_neg, abs_of_nonneg (multiDiscountAbsDeriv_pos hK hv hn₀ hσ₀).le]

private lemma multiEffectiveDiscount_sum_pos {K : ℕ} (hK : 0 < K) {n₀ : Fin K → ℕ}
    (hn₀ : ∀ k, n₀ k ≠ 0) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k) {v : ℝ} (hv : 0 < v) :
    0 < ∑ k : Fin K,
      (n₀ k : ℝ) * multiEffectiveDiscount n₀ (fun j ↦ σ₀ j ^ 2) v k / σ₀ k ^ 2 := by
  have hσ₀sq : ∀ k, 0 < σ₀ k ^ 2 := fun k ↦ sq_pos_of_pos (hσ₀ k)
  let k₀ : Fin K := ⟨0, hK⟩
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (multiEffectiveDiscount_mem_Ioo hK hv hn₀ hσ₀sq k).1.le) (sq_nonneg _)
  · exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k₀)))
      (multiEffectiveDiscount_mem_Ioo hK hv hn₀ hσ₀sq k₀).1) (sq_pos_of_pos (hσ₀ k₀))

private lemma norm_bnppPullbackKernel_le {n K : ℕ} (hK : 0 < K) (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ)
    {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k) (π_a₀ : ℝ → ℝ) (θ : ℝ) {v : ℝ} (hv : 0 < v) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    ‖multiDiscountAbsDeriv n₀ σ₀sq v *
        bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
          (multiDiscountMap n₀ σ₀sq v)‖ ≤
      (√((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π)) *
          currentNormalLikelihood y σsq θ) *
        |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)| := by
  intro σ₀sq
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  let C : ℝ := √((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π))
  have hfun : (fun k ↦ multiBNPPDiscountTransform n₀ σ₀sq k (multiDiscountMap n₀ σ₀sq v)) =
      multiEffectiveDiscount n₀ σ₀sq v := by
    ext k; exact multiBNPPDiscountTransform_multiDiscountMap hK hn₀ hσ₀sq hv k
  have hA₀ := multiEffectiveDiscount_sum_pos hK hn₀ hσ₀ hv
  have hnn : 0 ≤ multiHistDiscountedLikelihood y₀ σ₀ (multiEffectiveDiscount n₀ σ₀sq v) θ /
      multiNPPNormalizingConst y₀ σ₀ (multiEffectiveDiscount n₀ σ₀sq v) :=
    multiHistNormalizedLikelihood_nonneg hn₀ y₀ hσ₀ hA₀ θ
  have hle : multiHistDiscountedLikelihood y₀ σ₀ (multiEffectiveDiscount n₀ σ₀sq v) θ /
      multiNPPNormalizingConst y₀ σ₀ (multiEffectiveDiscount n₀ σ₀sq v) ≤ C :=
    multiHistNormalizedLikelihood_le hn₀ y₀ hσ₀
      (fun k ↦ (multiEffectiveDiscount_mem_Ioo hK hv hn₀ hσ₀sq k).2.le) hA₀ θ
  rw [bnppJointPosteriorKernel_def, hfun, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_pos (currentNormalLikelihood_pos y σsq θ), abs_of_nonneg hnn,
    abs_of_pos (multiDiscountAbsDeriv_pos hK hv hn₀ hσ₀sq)]
  have hL_nn : 0 ≤ currentNormalLikelihood y σsq θ := (currentNormalLikelihood_pos y σsq θ).le
  have hD_nn : 0 ≤ multiDiscountAbsDeriv n₀ σ₀sq v :=
    (multiDiscountAbsDeriv_pos hK hv hn₀ hσ₀sq).le
  have hpi_nn : 0 ≤ |π_a₀ (multiDiscountMap n₀ σ₀sq v)| := abs_nonneg _
  calc multiDiscountAbsDeriv n₀ σ₀sq v *
        (currentNormalLikelihood y σsq θ *
          (multiHistDiscountedLikelihood y₀ σ₀ (multiEffectiveDiscount n₀ σ₀sq v) θ /
            multiNPPNormalizingConst y₀ σ₀ (multiEffectiveDiscount n₀ σ₀sq v)) *
          |π_a₀ (multiDiscountMap n₀ σ₀sq v)|)
      ≤ multiDiscountAbsDeriv n₀ σ₀sq v *
          (currentNormalLikelihood y σsq θ * C * |π_a₀ (multiDiscountMap n₀ σ₀sq v)|) := by gcongr
    _ = (C * currentNormalLikelihood y σsq θ) *
          |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)| := by
        rw [abs_mul, abs_of_nonneg hD_nn]; ring

private lemma bnppPullbackKernel_nonneg {n K : ℕ} (hK : 0 < K) (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ)
    {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k) {π_a₀ : ℝ → ℝ}
    (hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain K, 0 ≤ π_a₀ a₀) (θ : ℝ) {v : ℝ} (hv : 0 < v) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    0 ≤ multiDiscountAbsDeriv n₀ σ₀sq v *
      bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
        (multiDiscountMap n₀ σ₀sq v) := by
  intro σ₀sq
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  have hfun : (fun k ↦ multiBNPPDiscountTransform n₀ σ₀sq k (multiDiscountMap n₀ σ₀sq v)) =
      multiEffectiveDiscount n₀ σ₀sq v := by
    ext k; exact multiBNPPDiscountTransform_multiDiscountMap hK hn₀ hσ₀sq hv k
  have hA₀ := multiEffectiveDiscount_sum_pos hK hn₀ hσ₀ hv
  rw [bnppJointPosteriorKernel_def, hfun]
  exact mul_nonneg (multiDiscountAbsDeriv_pos hK hv hn₀ hσ₀sq).le
    (mul_nonneg (mul_nonneg (currentNormalLikelihood_pos y σsq θ).le
      (multiHistNormalizedLikelihood_nonneg hn₀ y₀ hσ₀ hA₀ θ))
      (hπ_nn _ (multiDiscountMap_mem_bnppAdmissibleDomain hK hv hn₀ hσ₀sq)))

private lemma integrableOn_bnppPullbackKernel {n K : ℕ} (hK : 0 < K) (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ)
    {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k) {π_a₀ : ℝ → ℝ}
    (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K)) (θ : ℝ) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    IntegrableOn (fun v ↦
      multiDiscountAbsDeriv n₀ σ₀sq v *
        bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
          (multiDiscountMap n₀ σ₀sq v)) (Ioi (0 : ℝ)) := by
  intro σ₀sq
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  let Afun : ℝ → ℝ := fun v ↦
    ∑ k : Fin K, (n₀ k : ℝ) * multiEffectiveDiscount n₀ σ₀sq v k / σ₀ k ^ 2
  let Mfun : ℝ → ℝ := fun v ↦
    multiHistWeightedMean n₀ σ₀sq (fun k ↦ sampleMean (y₀ k))
      (multiEffectiveDiscount n₀ σ₀sq v)
  have hA_pos : ∀ v ∈ Ioi (0 : ℝ), 0 < Afun v := fun v hv ↦
    multiEffectiveDiscount_sum_pos hK hn₀ hσ₀ hv
  have hA_cont : ContinuousOn Afun (Ioi (0 : ℝ)) := by
    dsimp [Afun]
    exact continuousOn_finsetSum _ fun k _ ↦
      (continuousOn_const.mul (continuousOn_multiEffectiveDiscount n₀ hσ₀sq k)).div_const _
  have hM_cont : ContinuousOn Mfun (Ioi (0 : ℝ)) := by
    have hrew : Mfun = fun v ↦
        (∑ k : Fin K, (n₀ k : ℝ) * multiEffectiveDiscount n₀ σ₀sq v k *
          sampleMean (y₀ k) / σ₀ k ^ 2) / Afun v := by
      ext v; dsimp [Mfun, Afun, σ₀sq]; rw [multiHistWeightedMean_def]
    rw [hrew]
    refine ContinuousOn.div (continuousOn_finsetSum _ fun k _ ↦ ?_) hA_cont
      fun v hv ↦ (hA_pos v hv).ne'
    exact (((continuousOn_const.mul (continuousOn_multiEffectiveDiscount n₀ hσ₀sq k)).mul
      continuousOn_const).div_const _)
  have hlik_cont : ContinuousOn (fun v : ℝ ↦
      currentNormalLikelihood y σsq θ *
        ((√(2 * π * (Afun v)⁻¹))⁻¹ * rexp (-(θ - Mfun v) ^ 2 / (2 * (Afun v)⁻¹))))
      (Ioi (0 : ℝ)) := by
    have hAinv_cont : ContinuousOn (fun v ↦ (Afun v)⁻¹) (Ioi (0 : ℝ)) :=
      hA_cont.inv₀ fun v hv ↦ (hA_pos v hv).ne'
    have hAinv_pos : ∀ v ∈ Ioi (0 : ℝ), 0 < (Afun v)⁻¹ := fun v hv ↦ inv_pos.mpr (hA_pos v hv)
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact ((continuousOn_const.mul hAinv_cont).sqrt).inv₀ fun v hv ↦
        (Real.sqrt_pos.mpr (mul_pos (by positivity) (hAinv_pos v hv))).ne'
    · refine ContinuousOn.rexp (ContinuousOn.div ?_ (continuousOn_const.mul hAinv_cont)
        fun v hv ↦ (mul_pos two_pos (hAinv_pos v hv)).ne')
      exact ((continuousOn_const.sub hM_cont).pow 2).neg
  have hprior_int := integrableOn_absDeriv_mul_prior hK hn₀ hσ₀sq hπ_int
  have hae_meas : AEStronglyMeasurable (fun v ↦
      multiDiscountAbsDeriv n₀ σ₀sq v *
        bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
          (multiDiscountMap n₀ σ₀sq v)) (volume.restrict (Ioi (0 : ℝ))) := by
    have hm : AEStronglyMeasurable (fun v ↦
        currentNormalLikelihood y σsq θ *
          ((√(2 * π * (Afun v)⁻¹))⁻¹ * rexp (-(θ - Mfun v) ^ 2 / (2 * (Afun v)⁻¹))) *
          (multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (hlik_cont.aestronglyMeasurable measurableSet_Ioi).mul hprior_int.aestronglyMeasurable
    refine hm.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
    have hfun : (fun k ↦ multiBNPPDiscountTransform n₀ σ₀sq k (multiDiscountMap n₀ σ₀sq v)) =
        multiEffectiveDiscount n₀ σ₀sq v := by
      ext k; exact multiBNPPDiscountTransform_multiDiscountMap hK hn₀ hσ₀sq hv k
    dsimp only
    rw [bnppJointPosteriorKernel_def, hfun,
      multiHistNormalizedLikelihood_eq_normalDensity hn₀ y₀ hσ₀ (hA_pos v hv) θ,
      normalDensity_of_nonneg (inv_nonneg.mpr (hA_pos v hv).le)]
    ring
  let C : ℝ := √((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π))
  have hbound : IntegrableOn (fun v ↦ (C * currentNormalLikelihood y σsq θ) *
      |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)|) (Ioi (0 : ℝ)) :=
    hprior_int.abs.const_mul _
  refine hbound.mono' hae_meas (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  exact norm_bnppPullbackKernel_le hK y σsq hn₀ y₀ hσ₀ π_a₀ θ hv

/-- $L^1$ integrability of `bnppJointPosteriorKernel` over `bnppAdmissibleDomain K`. -/
theorem integrableOn_bnppJointPosteriorKernel {n K : ℕ} (hK : 0 < K) (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ)
    {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k) {π_a₀ : ℝ → ℝ}
    (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K)) (θ : ℝ) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    IntegrableOn
      (bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ)
      (bnppAdmissibleDomain K) := by
  intro σ₀sq
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (multiDiscountMap n₀ σ₀sq) (-multiDiscountAbsDeriv n₀ σ₀sq v)
        (Ioi (0 : ℝ)) v :=
    fun v hv ↦ (hasDerivAt_multiDiscountMap n₀ hσ₀sq hv).hasDerivWithinAt
  have hinj : InjOn (multiDiscountMap n₀ σ₀sq) (Ioi (0 : ℝ)) :=
    (strictAntiOn_multiDiscountMap hK hn₀ hσ₀sq).injOn
  rw [← image_multiDiscountMap_Ioi hK hn₀ hσ₀sq]
  refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ)).mpr ?_
  refine (integrableOn_bnppPullbackKernel hK y σsq hn₀ y₀ hσ₀ hπ_int θ).congr_fun
    (fun v hv ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, abs_neg, abs_of_nonneg (multiDiscountAbsDeriv_pos hK hv hn₀ hσ₀sq).le]

lemma continuous_bnppMarginalPosteriorKernel {n K : ℕ} (hK : 0 < K) (y : Fin n → ℝ)
    {σsq : ℝ} (hσsq : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    {π_a₀ : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K)) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    Continuous
      (bnppMarginalPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀) := by
  intro σ₀sq
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  have hrew : bnppMarginalPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ =
      fun θ ↦ ∫ v in Ioi (0 : ℝ), multiDiscountAbsDeriv n₀ σ₀sq v *
        bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
          (multiDiscountMap n₀ σ₀sq v) := by
    ext θ
    rw [bnppMarginalPosteriorKernel_def, ← image_multiDiscountMap_Ioi hK hn₀ hσ₀sq,
      integral_image_multiDiscountMap_eq hK hn₀ hσ₀sq]
  rw [hrew]
  let C : ℝ := √((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π))
  have hprior_int := integrableOn_absDeriv_mul_prior hK hn₀ hσ₀sq hπ_int
  refine continuous_of_dominated
    (bound := fun v ↦ C * |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)|)
    (fun θ ↦ (integrableOn_bnppPullbackKernel hK y σsq hn₀ y₀ hσ₀ hπ_int θ).aestronglyMeasurable)
    ?_ (hprior_int.abs.const_mul C) ?_
  · intro θ
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
    have hL : currentNormalLikelihood y σsq θ ≤ 1 := currentNormalLikelihood_le_one y hσsq.le θ
    have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
    have hpi_nn : 0 ≤ |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)| :=
      abs_nonneg _
    calc ‖multiDiscountAbsDeriv n₀ σ₀sq v *
          bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
            (multiDiscountMap n₀ σ₀sq v)‖
        ≤ (C * currentNormalLikelihood y σsq θ) *
            |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)| :=
          norm_bnppPullbackKernel_le hK y σsq hn₀ y₀ hσ₀ π_a₀ θ hv
      _ ≤ (C * 1) * |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)| := by
          gcongr
      _ = C * |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)| := by ring
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
    have hfun : (fun k ↦ multiBNPPDiscountTransform n₀ σ₀sq k (multiDiscountMap n₀ σ₀sq v)) =
        multiEffectiveDiscount n₀ σ₀sq v := by
      ext k; exact multiBNPPDiscountTransform_multiDiscountMap hK hn₀ hσ₀sq hv k
    rw [show (fun θ : ℝ ↦ multiDiscountAbsDeriv n₀ σ₀sq v *
        bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
          (multiDiscountMap n₀ σ₀sq v)) =
        fun θ : ℝ ↦ multiDiscountAbsDeriv n₀ σ₀sq v * (currentNormalLikelihood y σsq θ *
          (multiHistDiscountedLikelihood y₀ σ₀ (multiEffectiveDiscount n₀ σ₀sq v) θ /
            multiNPPNormalizingConst y₀ σ₀ (multiEffectiveDiscount n₀ σ₀sq v)) *
          π_a₀ (multiDiscountMap n₀ σ₀sq v)) from funext fun θ ↦ by
      rw [bnppJointPosteriorKernel_def, hfun]]
    have hcont_L : Continuous fun θ : ℝ ↦
        multiHistDiscountedLikelihood y₀ σ₀ (multiEffectiveDiscount n₀ σ₀sq v) θ := by
      simp_rw [multiHistDiscountedLikelihood_def, singleHistDiscountedLikelihood_def, sumSqSub_def]
      refine continuous_finsetProd _ fun k _ ↦ Continuous.rpow_const (by fun_prop) fun θ ↦ ?_
      exact Or.inl (mul_pos (Real.rpow_pos_of_pos (hσ₀ k) _) (Real.exp_pos _)).ne'
    exact continuous_const.mul
      (((continuous_currentNormalLikelihood y σsq).mul (hcont_L.div_const _)).mul_const _)

/-- $L^1$ integrability of `bnppMarginalPosteriorKernel` over $\theta \in \mathbb{R}$. -/
theorem integrable_bnppMarginalPosteriorKernel {n K : ℕ} (hn : n ≠ 0) (hK : 0 < K)
    (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    {π_a₀ : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K)) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    Integrable
      (bnppMarginalPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀) := by
  intro σ₀sq
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  let C : ℝ := √((∑ k : Fin K, (n₀ k : ℝ) / σ₀ k ^ 2) / (2 * π))
  have hcont := continuous_bnppMarginalPosteriorKernel hK y hσsq hn₀ y₀ hσ₀ hπ_int
  have hprior_int := integrableOn_absDeriv_mul_prior hK hn₀ hσ₀sq hπ_int
  have hdom : Integrable (fun θ : ℝ ↦
      (C * ∫ v in Ioi (0 : ℝ),
        |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)|) *
        currentNormalLikelihood y σsq θ) :=
    (integrable_currentNormalLikelihood hn y hσsq).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun θ ↦ ?_)
  rw [bnppMarginalPosteriorKernel_def, ← image_multiDiscountMap_Ioi hK hn₀ hσ₀sq,
    integral_image_multiDiscountMap_eq hK hn₀ hσ₀sq]
  have hint := integrableOn_bnppPullbackKernel hK y σsq hn₀ y₀ hσ₀ hπ_int θ
  have hint_g : IntegrableOn (fun v ↦ (C * currentNormalLikelihood y σsq θ) *
      |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)|) (Ioi (0 : ℝ)) :=
    hprior_int.abs.const_mul _
  have hle_ae : ∀ᵐ v ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ)),
      ‖multiDiscountAbsDeriv n₀ σ₀sq v *
        bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
          (multiDiscountMap n₀ σ₀sq v)‖ ≤
      (C * currentNormalLikelihood y σsq θ) *
        |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)| :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ hv ↦
      norm_bnppPullbackKernel_le hK y σsq hn₀ y₀ hσ₀ π_a₀ θ hv
  have hmono := (MeasureTheory.norm_integral_le_integral_norm
    (fun v ↦ multiDiscountAbsDeriv n₀ σ₀sq v *
      bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
        (multiDiscountMap n₀ σ₀sq v))).trans
    (integral_mono_ae hint.norm hint_g hle_ae)
  calc ‖∫ v in Ioi (0 : ℝ), multiDiscountAbsDeriv n₀ σ₀sq v *
        bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
          (multiDiscountMap n₀ σ₀sq v)‖
      ≤ ∫ v in Ioi (0 : ℝ), (C * currentNormalLikelihood y σsq θ) *
          |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)| := hmono
    _ = (C * ∫ v in Ioi (0 : ℝ),
          |multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)|) *
          currentNormalLikelihood y σsq θ := by
        rw [integral_const_mul]; ring

lemma bnppMarginalPosteriorKernel_pos {n K : ℕ} (hK : 0 < K) (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ)
    {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k) {π_a₀ : ℝ → ℝ}
    (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K))
    (hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain K, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in bnppAdmissibleDomain K, π_a₀ a₀) (θ : ℝ) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    0 < bnppMarginalPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ := by
  intro σ₀sq
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  rw [bnppMarginalPosteriorKernel_def, ← image_multiDiscountMap_Ioi hK hn₀ hσ₀sq,
    integral_image_multiDiscountMap_eq hK hn₀ hσ₀sq]
  have hnn : 0 ≤ ∫ v in Ioi (0 : ℝ), multiDiscountAbsDeriv n₀ σ₀sq v *
      bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
        (multiDiscountMap n₀ σ₀sq v) :=
    setIntegral_nonneg measurableSet_Ioi fun _ hv ↦
      bnppPullbackKernel_nonneg hK y σsq hn₀ y₀ hσ₀ hπ_nn θ hv
  refine lt_of_le_of_ne hnn ?_
  intro hzero
  have hint := integrableOn_bnppPullbackKernel hK y σsq hn₀ y₀ hσ₀ hπ_int θ
  have hae_nn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi (0 : ℝ))]
      (fun v ↦ multiDiscountAbsDeriv n₀ σ₀sq v *
        bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
          (multiDiscountMap n₀ σ₀sq v)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ hv ↦
      bnppPullbackKernel_nonneg hK y σsq hn₀ y₀ hσ₀ hπ_nn θ hv
  have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp hzero.symm
  have hae_prior : ∀ᵐ v ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ)),
      multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) = 0 := by
    filter_upwards [hae_zero, ae_restrict_mem measurableSet_Ioi] with v hv_eq hv_mem
    have hfun : (fun k ↦ multiBNPPDiscountTransform n₀ σ₀sq k (multiDiscountMap n₀ σ₀sq v)) =
        multiEffectiveDiscount n₀ σ₀sq v := by
      ext k; exact multiBNPPDiscountTransform_multiDiscountMap hK hn₀ hσ₀sq hv_mem k
    have hA₀ : 0 < ∑ k : Fin K,
        (n₀ k : ℝ) * multiEffectiveDiscount n₀ σ₀sq v k / σ₀ k ^ 2 := by
      let k₀ : Fin K := ⟨0, hK⟩
      refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (multiEffectiveDiscount_mem_Ioo hK hv_mem hn₀ hσ₀sq k).1.le) (sq_nonneg _)
      · exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hn₀ k₀)))
          (multiEffectiveDiscount_mem_Ioo hK hv_mem hn₀ hσ₀sq k₀).1) (sq_pos_of_pos (hσ₀ k₀))
    rw [Pi.zero_apply, bnppJointPosteriorKernel_def, hfun,
      multiHistNormalizedLikelihood_eq_normalDensity hn₀ y₀ hσ₀ hA₀ θ] at hv_eq
    have hfac : currentNormalLikelihood y σsq θ *
        normalDensity (multiHistWeightedMean n₀ σ₀sq (fun k ↦ sampleMean (y₀ k))
          (multiEffectiveDiscount n₀ σ₀sq v))
          (∑ k : Fin K, (n₀ k : ℝ) * multiEffectiveDiscount n₀ σ₀sq v k / σ₀ k ^ 2)⁻¹ θ ≠ 0 :=
      (mul_pos (currentNormalLikelihood_pos y σsq θ)
        (normalDensity_pos (inv_pos.mpr hA₀) θ)).ne'
    have hrew : multiDiscountAbsDeriv n₀ σ₀sq v *
        (currentNormalLikelihood y σsq θ *
          normalDensity (multiHistWeightedMean n₀ σ₀sq (fun k ↦ sampleMean (y₀ k))
            (multiEffectiveDiscount n₀ σ₀sq v))
            (∑ k : Fin K, (n₀ k : ℝ) * multiEffectiveDiscount n₀ σ₀sq v k / σ₀ k ^ 2)⁻¹ θ *
          π_a₀ (multiDiscountMap n₀ σ₀sq v)) =
        (currentNormalLikelihood y σsq θ *
          normalDensity (multiHistWeightedMean n₀ σ₀sq (fun k ↦ sampleMean (y₀ k))
            (multiEffectiveDiscount n₀ σ₀sq v))
            (∑ k : Fin K, (n₀ k : ℝ) * multiEffectiveDiscount n₀ σ₀sq v k / σ₀ k ^ 2)⁻¹ θ) *
          (multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)) := by ring
    rw [hrew] at hv_eq
    exact (mul_eq_zero.mp hv_eq).resolve_left hfac
  have hint_prior_zero : ∫ v in Ioi (0 : ℝ),
      multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) = 0 :=
    integral_eq_zero_of_ae hae_prior
  rw [← integral_image_multiDiscountMap_eq hK hn₀ hσ₀sq, image_multiDiscountMap_Ioi hK hn₀ hσ₀sq]
    at hint_prior_zero
  linarith

/-- Probability density normalization $\int_{\mathbb{R}} \pi_{\mathrm{BNPP}}(\theta \mid y, y_0)
\,d\theta = 1$. -/
theorem integral_bnppMarginalPosterior_eq_one {n K : ℕ} (hn : n ≠ 0) (hK : 0 < K)
    (y : Fin n → ℝ) {σsq : ℝ} (hσsq : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    {π_a₀ : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K))
    (hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain K, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in bnppAdmissibleDomain K, π_a₀ a₀) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    ∫ θ : ℝ, bnppMarginalPosterior y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ = 1 := by
  intro σ₀sq
  have hZ_pos : 0 < ∫ θ : ℝ,
      bnppMarginalPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ :=
    integral_pos_of_integrable_nonneg_ne_zero
      (continuous_bnppMarginalPosteriorKernel hK y hσsq hn₀ y₀ hσ₀ hπ_int)
      (integrable_bnppMarginalPosteriorKernel hn hK y hσsq hn₀ y₀ hσ₀ hπ_int)
      (fun θ ↦ (bnppMarginalPosteriorKernel_pos hK y σsq hn₀ y₀ hσ₀ hπ_int hπ_nn hπ_pos θ).le)
      (bnppMarginalPosteriorKernel_pos hK y σsq hn₀ y₀ hσ₀ hπ_int hπ_nn hπ_pos 0).ne'
  simp_rw [bnppMarginalPosterior_def, integral_div, div_self hZ_pos.ne']

/-- When `π_a₀` vanishes on $(0, 1) \setminus \mathrm{bnppAdmissibleDomain}\ K$, integrating
`bnppJointPosteriorKernel` over `bnppAdmissibleDomain K` equals integrating over $(0, 1)$. -/
theorem bnppMarginalPosteriorKernel_eq_Ioo_of_support {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ)
    (h : Fin K → ℝ → ℝ) {π_a₀ : ℝ → ℝ}
    (hsupp : ∀ a₀ ∈ Ioo (0 : ℝ) 1 \ bnppAdmissibleDomain K, π_a₀ a₀ = 0) (θ : ℝ) :
    bnppMarginalPosteriorKernel y σsq y₀ σ₀ h π_a₀ θ =
      ∫ a₀ in Ioo (0 : ℝ) 1, bnppJointPosteriorKernel y σsq y₀ σ₀ h π_a₀ θ a₀ := by
  rw [bnppMarginalPosteriorKernel_def,
    ← integral_indicator (measurableSet_bnppAdmissibleDomain K),
    ← integral_indicator measurableSet_Ioo]
  congr 1
  ext a₀
  by_cases hm : a₀ ∈ bnppAdmissibleDomain K
  · have hm_Ioo : a₀ ∈ Ioo (0 : ℝ) 1 := bnppAdmissibleDomain_subset_Ioo K hm
    simp [hm, hm_Ioo]
  · by_cases hm_Ioo : a₀ ∈ Ioo (0 : ℝ) 1
    · have hzero : π_a₀ a₀ = 0 := hsupp a₀ ⟨hm_Ioo, hm⟩
      simp [hm, hm_Ioo, bnppJointPosteriorKernel_def, hzero]
    · simp [hm, hm_Ioo]

/-! ### Theorem 2.2: Exact BNPP / BHM Posterior Equivalence (`\label{multiple}`) -/

/-- Exact positive proportionality constant between `bnppMarginalPosteriorKernel` and
`multiBHMMarginalPosteriorKernel` in Theorem 2.2 (`\label{multiple}`). -/
noncomputable def multiBNPPBHMPropConst {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ) : ℝ :=
  rexp (-sumSq y / (2 * σsq)) /
    ((√(2 * π)) ^ (K + 2) *
      rexp (-(n : ℝ) * sampleMean y ^ 2 / (2 * σsq) -
        ∑ k : Fin K, (n₀ k : ℝ) * sampleMean (y₀ k) ^ 2 / (2 * σ₀ k ^ 2)))

lemma multiBNPPBHMPropConst_def {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ) :
    multiBNPPBHMPropConst y σsq y₀ σ₀ =
      rexp (-sumSq y / (2 * σsq)) /
        ((√(2 * π)) ^ (K + 2) *
          rexp (-(n : ℝ) * sampleMean y ^ 2 / (2 * σsq) -
            ∑ k : Fin K, (n₀ k : ℝ) * sampleMean (y₀ k) ^ 2 / (2 * σ₀ k ^ 2))) := by rfl

theorem multiBNPPBHMPropConst_pos {n K : ℕ} (y : Fin n → ℝ) (σsq : ℝ)
    {n₀ : Fin K → ℕ} (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) (σ₀ : Fin K → ℝ) :
    0 < multiBNPPBHMPropConst y σsq y₀ σ₀ := by
  rw [multiBNPPBHMPropConst_def]
  positivity

/-- Kernel-level equality at every $v > 0$ under the Theorem 2.2 prior-matching equation
$Q(f(v)) \lvert f'(v)\rvert \pi(f(v)) = c \cdot R(v) \pi(v)$ (`\label{multiple}`). -/
theorem multiBNPP_BHM_thetaV_kernel_eq_of_const {n K : ℕ} (hn : n ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσ : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (hK : 0 < K) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    (π_a₀ π_v : ℝ → ℝ) (c : ℝ) {v : ℝ} (hv : 0 < v)
    (hprior_v :
      let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
      let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      c * multiR n₀ σ₀sq y₀Bar v * π_v v) (θ : ℝ) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
    bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
        (multiDiscountMap n₀ σ₀sq v) * |deriv (multiDiscountMap n₀ σ₀sq) v| =
      (multiBNPPBHMPropConst y σsq y₀ σ₀ * c) *
        multiBHMThetaVKernel n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ v := by
  intro σ₀sq y₀Bar
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  have hfun : (fun k ↦ multiBNPPDiscountTransform n₀ σ₀sq k (multiDiscountMap n₀ σ₀sq v)) =
      (fun k ↦ multiDatasetDiscount n₀ σ₀sq v k (multiDiscountMap n₀ σ₀sq v)) := by
    ext k
    rw [multiBNPPDiscountTransform_multiDiscountMap hK hn₀ hσ₀sq hv k,
      multiEffectiveDiscount_def, multiDatasetDiscount_def]
  rw [bnppJointPosteriorKernel_def, hfun, ← bnppJointPosteriorKernel_def,
    bnppJointPosteriorKernel_at_multiEffectiveDiscount_eq hn y hσ hn₀ hK y₀ hσ₀ π_a₀ hv θ,
    abs_deriv_multiDiscountMap n₀ hσ₀sq hv,
    multiBHMThetaVKernel_eq hn hσ (sampleMean y) n₀ hσ₀sq y₀Bar π_v θ hv,
    ← multiBHMCondPosteriorFactor_eq_multiNPPCondPosteriorFactor n σsq (sampleMean y) n₀ y₀Bar hv
      hσ₀sq θ]
  have hconst_eq : multiBNPPBHMPropConst y σsq y₀ σ₀ *
      ((√(2 * π)) ^ (K + 2) *
        rexp (-(n : ℝ) * sampleMean y ^ 2 / (2 * σsq) -
          ∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k ^ 2 / (2 * σ₀sq k))) =
      rexp (-sumSq y / (2 * σsq)) := by
    rw [multiBNPPBHMPropConst_def]
    have hden_ne : (√(2 * π)) ^ (K + 2) *
        rexp (-(n : ℝ) * sampleMean y ^ 2 / (2 * σsq) -
          ∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k ^ 2 / (2 * σ₀sq k)) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ hden_ne
  have hprior_v' :
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      c * multiR n₀ σ₀sq y₀Bar v * π_v v := hprior_v
  calc rexp (-sumSq y / (2 * σsq)) *
        multiBHMCondPosteriorFactor n σsq (sampleMean y) n₀ σ₀sq y₀Bar v θ *
        multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        π_a₀ (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v
      = (multiBNPPBHMPropConst y σsq y₀ σ₀ *
          ((√(2 * π)) ^ (K + 2) *
            rexp (-(n : ℝ) * sampleMean y ^ 2 / (2 * σsq) -
              ∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k ^ 2 / (2 * σ₀sq k)))) *
          multiBHMCondPosteriorFactor n σsq (sampleMean y) n₀ σ₀sq y₀Bar v θ *
          (multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
            multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v)) := by
        rw [hconst_eq]; ring
    _ = (multiBNPPBHMPropConst y σsq y₀ σ₀ * c) *
          (((√(2 * π)) ^ (K + 2) *
            rexp (-(n : ℝ) * sampleMean y ^ 2 / (2 * σsq) -
              ∑ k : Fin K, (n₀ k : ℝ) * y₀Bar k ^ 2 / (2 * σ₀sq k))) *
            multiBHMCondPosteriorFactor n σsq (sampleMean y) n₀ σ₀sq y₀Bar v θ *
            multiR n₀ σ₀sq y₀Bar v * π_v v) := by
        rw [hprior_v']; ring

/-- Kernel-level equality of Theorem 2.2 (`\label{multiple}`) with unit scaling $c = 1$. -/
theorem multiBNPP_BHM_thetaV_kernel_eq {n K : ℕ} (hn : n ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσ : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (hK : 0 < K) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    (π_a₀ π_v : ℝ → ℝ) {v : ℝ} (hv : 0 < v)
    (hprior_v :
      let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
      let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      multiR n₀ σ₀sq y₀Bar v * π_v v) (θ : ℝ) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
    bnppJointPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ
        (multiDiscountMap n₀ σ₀sq v) * |deriv (multiDiscountMap n₀ σ₀sq) v| =
      multiBNPPBHMPropConst y σsq y₀ σ₀ *
        multiBHMThetaVKernel n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ v := by
  intro σ₀sq y₀Bar
  have h' : multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
      multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      1 * multiR n₀ σ₀sq y₀Bar v * π_v v := by
    dsimp only at hprior_v ⊢
    rw [one_mul]
    exact hprior_v
  have heq := multiBNPP_BHM_thetaV_kernel_eq_of_const hn y hσ hn₀ hK y₀ hσ₀ π_a₀ π_v 1 hv h' θ
  dsimp only at heq ⊢
  rwa [mul_one] at heq

/-- Kernel-level proportionality of **Theorem 2.2** (`\label{multiple}`) under scaling $c > 0$
(requiring no positivity or integrability assumptions on $\pi_{a_0}$). -/
theorem bnppMarginalPosteriorKernel_eq_mul_multiBHMMarginalPosteriorKernel_of_const
    {n K : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσ : 0 < σsq) {n₀ : Fin K → ℕ}
    (hn₀ : ∀ k, n₀ k ≠ 0) (hK : 0 < K) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ}
    (hσ₀ : ∀ k, 0 < σ₀ k) (π_a₀ π_v : ℝ → ℝ) (c : ℝ)
    (hprior : ∀ v ∈ Ioi (0 : ℝ),
      let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
      let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      c * multiR n₀ σ₀sq y₀Bar v * π_v v) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
    ∀ θ : ℝ,
      bnppMarginalPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ =
        (multiBNPPBHMPropConst y σsq y₀ σ₀ * c) *
          multiBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ := by
  intro σ₀sq y₀Bar θ
  have hσ₀sq : ∀ k, 0 < σ₀sq k := fun k ↦ sq_pos_of_pos (hσ₀ k)
  rw [bnppMarginalPosteriorKernel_def, ← image_multiDiscountMap_Ioi hK hn₀ hσ₀sq,
    integral_image_multiDiscountMap_eq hK hn₀ hσ₀sq,
    multiBHMMarginalPosteriorKernel_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hv_pos : 0 < v := hv
  rw [mul_comm (multiDiscountAbsDeriv n₀ σ₀sq v), ← abs_deriv_multiDiscountMap n₀ hσ₀sq hv_pos]
  exact multiBNPP_BHM_thetaV_kernel_eq_of_const hn y hσ hn₀ hK y₀ hσ₀ π_a₀ π_v c hv_pos
    (hprior v hv) θ

/-- Kernel-level proportionality of **Theorem 2.2** (`\label{multiple}`) with unit scaling
$c = 1$. -/
theorem bnppMarginalPosteriorKernel_eq_mul_multiBHMMarginalPosteriorKernel
    {n K : ℕ} (hn : n ≠ 0) (y : Fin n → ℝ) {σsq : ℝ} (hσ : 0 < σsq) {n₀ : Fin K → ℕ}
    (hn₀ : ∀ k, n₀ k ≠ 0) (hK : 0 < K) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ}
    (hσ₀ : ∀ k, 0 < σ₀ k) (π_a₀ π_v : ℝ → ℝ)
    (hprior : ∀ v ∈ Ioi (0 : ℝ),
      let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
      let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      multiR n₀ σ₀sq y₀Bar v * π_v v) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
    ∀ θ : ℝ,
      bnppMarginalPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ =
        multiBNPPBHMPropConst y σsq y₀ σ₀ *
          multiBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ := by
  intro σ₀sq y₀Bar θ
  have h := bnppMarginalPosteriorKernel_eq_mul_multiBHMMarginalPosteriorKernel_of_const hn y hσ
    hn₀ hK y₀ hσ₀ π_a₀ π_v 1
    (fun v hv ↦ by dsimp only; rw [one_mul]; exact hprior v hv) θ
  rwa [mul_one] at h

/-- Unnormalized and normalized marginal posterior equivalence of **Theorem 2.2**
(`\label{multiple}`) under scaling $c > 0$, together with unit probability normalization
($\int_{\mathbb{R}} = 1$) of both marginal posteriors. -/
theorem bnppMarginalPosterior_eq_multiBHMMarginalPosterior_of_const {n K : ℕ} (hn : n ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσ : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (hK : 0 < K) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    (π_a₀ π_v : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K))
    (hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain K, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in bnppAdmissibleDomain K, π_a₀ a₀)
    (hprior : ∀ v ∈ Ioi (0 : ℝ),
      let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
      let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      c * multiR n₀ σ₀sq y₀Bar v * π_v v) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
    (∀ θ : ℝ,
      bnppMarginalPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ =
        (multiBNPPBHMPropConst y σsq y₀ σ₀ * c) *
          multiBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ) ∧
    (∀ θ : ℝ, bnppMarginalPosterior y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ =
      multiBHMMarginalPosterior n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ) ∧
    (∫ θ : ℝ, bnppMarginalPosterior y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ = 1) ∧
    (∫ θ : ℝ, multiBHMMarginalPosterior n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ = 1) := by
  intro σ₀sq y₀Bar
  have hkern := bnppMarginalPosteriorKernel_eq_mul_multiBHMMarginalPosteriorKernel_of_const
    hn y hσ hn₀ hK y₀ hσ₀ π_a₀ π_v c hprior
  have hkern_fn :
      (fun θ' : ℝ ↦
        bnppMarginalPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ') =
      fun θ' : ℝ ↦ (multiBNPPBHMPropConst y σsq y₀ σ₀ * c) *
        multiBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ' :=
    funext hkern
  have heq : ∀ θ : ℝ,
      bnppMarginalPosterior y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ =
        multiBHMMarginalPosterior n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ := fun θ ↦ by
    rw [bnppMarginalPosterior_def, multiBHMMarginalPosterior_def, hkern θ, hkern_fn]
    have hC_ne : multiBNPPBHMPropConst y σsq y₀ σ₀ * c ≠ 0 :=
      (mul_pos (multiBNPPBHMPropConst_pos y σsq y₀ σ₀) hc).ne'
    rw [integral_const_mul, mul_div_mul_left _ _ hC_ne]
  have hint_bnpp : ∫ θ : ℝ,
      bnppMarginalPosterior y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ = 1 :=
    integral_bnppMarginalPosterior_eq_one hn hK y hσ hn₀ y₀ hσ₀ hπ_int hπ_nn hπ_pos
  have hint_bhm : ∫ θ : ℝ,
      multiBHMMarginalPosterior n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ = 1 := by
    have hfun : multiBHMMarginalPosterior n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v =
        bnppMarginalPosterior y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ :=
      funext fun θ ↦ (heq θ).symm
    rw [hfun]
    exact hint_bnpp
  exact ⟨hkern, heq, hint_bnpp, hint_bhm⟩

/-- **Theorem 2.2** (`\label{multiple}`): direct equality of the genuine normalized marginal
posterior densities `bnppMarginalPosterior` and `multiBHMMarginalPosterior` under the
prior-matching relation $Q(f(v)) \lvert f'(v)\rvert \pi(f(v)) = R(v) \pi(v)$, together with unit
probability normalization ($\int_{\mathbb{R}} = 1$) of both marginal posteriors. -/
theorem bnppMarginalPosterior_eq_multiBHMMarginalPosterior {n K : ℕ} (hn : n ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσ : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (hK : 0 < K) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    (π_a₀ π_v : ℝ → ℝ)
    (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K))
    (hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain K, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in bnppAdmissibleDomain K, π_a₀ a₀)
    (hprior : ∀ v ∈ Ioi (0 : ℝ),
      let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
      let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      multiR n₀ σ₀sq y₀Bar v * π_v v) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
    (∀ θ : ℝ, bnppMarginalPosterior y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ =
      multiBHMMarginalPosterior n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ) ∧
    (∫ θ : ℝ, bnppMarginalPosterior y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ = 1) ∧
    (∫ θ : ℝ, multiBHMMarginalPosterior n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ = 1) := by
  dsimp only
  exact (bnppMarginalPosterior_eq_multiBHMMarginalPosterior_of_const hn y hσ hn₀ hK y₀ hσ₀
    π_a₀ π_v one_pos hπ_int hπ_nn hπ_pos
    (fun v hv ↦ by dsimp only; rw [one_mul]; exact hprior v hv)).2

/-- Kernel and normalized marginal posterior equivalence of **Theorem 2.2** (`\label{multiple}`),
together with unit probability normalization ($\int_{\mathbb{R}} = 1$) of both marginal
posteriors. -/
theorem multiBNPP_BHM_marginalPosterior_eq {n K : ℕ} (hn : n ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσ : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (hK : 0 < K) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    (π_a₀ π_v : ℝ → ℝ)
    (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K))
    (hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain K, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in bnppAdmissibleDomain K, π_a₀ a₀)
    (hprior : ∀ v ∈ Ioi (0 : ℝ),
      let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
      let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      multiR n₀ σ₀sq y₀Bar v * π_v v) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
    (∀ θ : ℝ,
      bnppMarginalPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ =
        multiBNPPBHMPropConst y σsq y₀ σ₀ *
          multiBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ) ∧
    (∀ θ : ℝ, bnppMarginalPosterior y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ =
      multiBHMMarginalPosterior n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ) ∧
    (∫ θ : ℝ, bnppMarginalPosterior y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ = 1) ∧
    (∫ θ : ℝ, multiBHMMarginalPosterior n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ = 1) := by
  intro σ₀sq y₀Bar
  have heq := bnppMarginalPosterior_eq_multiBHMMarginalPosterior_of_const hn y hσ hn₀ hK y₀ hσ₀
    π_a₀ π_v one_pos hπ_int hπ_nn hπ_pos
    (fun v hv ↦ by dsimp only; rw [one_mul]; exact hprior v hv)
  dsimp only at heq ⊢
  refine ⟨fun θ ↦ ?_, heq.2⟩
  have h1 := heq.1 θ
  rwa [mul_one] at h1

/-- $L^1$ integrability of `multiBHMMarginalPosteriorKernel` over $\theta \in \mathbb{R}$ when
$\pi_v$ corresponds to an integrable prior $\pi_{a_0}$ on `bnppAdmissibleDomain K`. -/
theorem integrable_multiBHMMarginalPosteriorKernel {n K : ℕ} (hn : n ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσ : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (hK : 0 < K) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    {π_a₀ π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K))
    (hprior : ∀ v ∈ Ioi (0 : ℝ),
      let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
      let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      multiR n₀ σ₀sq y₀Bar v * π_v v) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
    Integrable (multiBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v) := by
  intro σ₀sq y₀Bar
  have hkern := bnppMarginalPosteriorKernel_eq_mul_multiBHMMarginalPosteriorKernel hn y hσ hn₀
    hK y₀ hσ₀ π_a₀ π_v hprior
  have hfun : multiBHMMarginalPosteriorKernel n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v =
      fun θ ↦ (multiBNPPBHMPropConst y σsq y₀ σ₀)⁻¹ *
        bnppMarginalPosteriorKernel y σsq y₀ σ₀ (multiBNPPDiscountTransform n₀ σ₀sq) π_a₀ θ := by
    ext θ
    rw [hkern θ, inv_mul_cancel_left₀ (multiBNPPBHMPropConst_pos y σsq y₀ σ₀).ne']
  rw [hfun]
  exact (integrable_bnppMarginalPosteriorKernel hn hK y hσ hn₀ y₀ hσ₀ hπ_int).const_mul _

/-- Unit probability density normalization $\int_{\mathbb{R}} \pi_{\mathrm{BHM}}(\theta \mid y, y_0)
\,d\theta = 1$ for `multiBHMMarginalPosterior` under Theorem 2.2 prior matching. -/
theorem integral_multiBHMMarginalPosterior_eq_one {n K : ℕ} (hn : n ≠ 0)
    (y : Fin n → ℝ) {σsq : ℝ} (hσ : 0 < σsq) {n₀ : Fin K → ℕ} (hn₀ : ∀ k, n₀ k ≠ 0)
    (hK : 0 < K) (y₀ : (k : Fin K) → Fin (n₀ k) → ℝ) {σ₀ : Fin K → ℝ} (hσ₀ : ∀ k, 0 < σ₀ k)
    {π_a₀ π_v : ℝ → ℝ} (hπ_int : IntegrableOn π_a₀ (bnppAdmissibleDomain K))
    (hπ_nn : ∀ a₀ ∈ bnppAdmissibleDomain K, 0 ≤ π_a₀ a₀)
    (hπ_pos : 0 < ∫ a₀ in bnppAdmissibleDomain K, π_a₀ a₀)
    (hprior : ∀ v ∈ Ioi (0 : ℝ),
      let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
      let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
      multiQ n₀ σ₀sq y₀Bar v (multiDiscountMap n₀ σ₀sq v) *
        multiDiscountAbsDeriv n₀ σ₀sq v * π_a₀ (multiDiscountMap n₀ σ₀sq v) =
      multiR n₀ σ₀sq y₀Bar v * π_v v) :
    let σ₀sq : Fin K → ℝ := fun k ↦ σ₀ k ^ 2
    let y₀Bar : Fin K → ℝ := fun k ↦ sampleMean (y₀ k)
    ∫ θ : ℝ, multiBHMMarginalPosterior n σsq (sampleMean y) n₀ σ₀sq y₀Bar π_v θ = 1 := by
  intro σ₀sq y₀Bar
  exact (bnppMarginalPosterior_eq_multiBHMMarginalPosterior hn y hσ hn₀ hK y₀ hσ₀
    π_a₀ π_v hπ_int hπ_nn hπ_pos hprior).2.2

end Papers.arxiv_2404_02453
