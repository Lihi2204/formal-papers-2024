module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2405_15992.Defs
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Probability.Independence.InfinitePi

/-!
# Infinite-Dimensional Gaussian Measure on $\ell^2(\mathbb{N}, \mathbb{R})$ (`arXiv:2405.15992v1`)

This module constructs a genuine non-degenerate centered Gaussian probability measure on the
infinite-dimensional separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ with algebraic
eigenvalue decay $\lambda_m = (m + 1)^{-2\alpha}$ ($\alpha > 1/2$), together with its
finite-dimensional whitening maps and the Erratum 4 counterexample for uncoupled biorthogonal
systems in Appendix D (`lemma:embed_ck_gaussian`, `paper.tex` lines 1446–1480):

* **Infinite-dimensional Gaussian measure** `lp2GaussianMeasure`: constructed as the pushforward of
  the countable product `Measure.infinitePi` of centered 1D Gaussians
  $\mathcal{N}(0, (m + 1)^{-2\alpha})$ onto $\ell^2(\mathbb{N}, \mathbb{R})$, proved to be a
  centered Gaussian measure (`instIsGaussianLp2GaussianMeasure`) with full topological support
  (`instIsOpenPosMeasureLp2GaussianMeasure`) and explicit pushforward law for every continuous
  linear functional (`lp2GaussianMeasure_map_continuousLinearMap`).
* **Covariance-whitening maps**: `lp2WhiteningCLM` pushing `lp2GaussianMeasure` forward to
  `stdGaussian (EuclideanSpace ℝ (Fin d))` with coordinate functional norms at most $d^\alpha$.
* **Erratum 4 counterexample** (`erratum3_uncoupled_biorthogonal_gaussian`): on
  $\mathcal{X} = \ell^2(\mathbb{N}, \mathbb{R})$ with `lp2GaussianMeasure 2`, the lacunary
  $1$-bounded biorthogonal system $(\phi_j, \phi_j^*) = (e_{2^{j+1}-1}, \langle \cdot,
  e_{2^{j+1}-1}\rangle)$ satisfies `IsBoundedBiorthogonalSystem 1`, yet every linear whitening
  $A \circ \Phi_d^*$ pushing `lp2GaussianMeasure 2` to `stdGaussian (EuclideanSpace ℝ (Fin d))`
  has $\|A\| \ge 2^{2d}$ and $\|A \circ \Phi_d^*\| \ge 2^{2d}$, violating any polynomial bound in
  $d$.

## Main declarations

* `Papers.«arxiv-2405.15992».lp2Eigenval`,
  `Papers.«arxiv-2405.15992».lp2GaussianProduct`,
  `Papers.«arxiv-2405.15992».ae_memℓp_lp2GaussianProduct`,
  `Papers.«arxiv-2405.15992».toLp2OrZero`,
  `Papers.«arxiv-2405.15992».lp2GaussianMeasure`
* `Papers.«arxiv-2405.15992».instIsProbabilityMeasureLp2GaussianMeasure`,
  `Papers.«arxiv-2405.15992».lp2GaussianMeasure_map_continuousLinearMap`,
  `Papers.«arxiv-2405.15992».instIsGaussianLp2GaussianMeasure`,
  `Papers.«arxiv-2405.15992».instIsOpenPosMeasureLp2GaussianMeasure`
* `Papers.«arxiv-2405.15992».lp2WhiteningCoordCLM`,
  `Papers.«arxiv-2405.15992».lp2WhiteningCLM`,
  `Papers.«arxiv-2405.15992».lp2GaussianMeasure_map_lp2WhiteningCLM`,
  `Papers.«arxiv-2405.15992».norm_lp2WhiteningCoordCLM_le`
* `Papers.«arxiv-2405.15992».erratum3_uncoupled_biorthogonal_gaussian`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`):
  - Section 2.3.2 (lines 400–425): Theorem 2.12 (`thm:ol-gaussian`).
  - Appendix D (lines 1446–1505): Lemma D.1 (`lemma:embed_ck_gaussian`) and Theorem D.2
    (`thm:lp-gauss`).

## Formalization notes

* In `paper.tex` lines 1446–1480 (`lemma:embed_ck_gaussian`), assuming only an arbitrary bounded
  biorthogonal system $(\phi_j, \phi_j^*)$ uncoupled from the covariance eigenstructure of $\mu$
  does not yield polynomial whitening bounds on $\Gamma_d^{-1/2} \Phi_d^*$
  (`erratum3_uncoupled_biorthogonal_gaussian`); coupling $(\phi_j, \phi_j^*)$ to the covariance
  eigenbasis (as in `lp2WhiteningCLM`) or assuming covariance-whitened dual functionals directly
  repairs Lemma D.1, Theorem 2.12, and Theorem D.2. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal Topology lp RealInnerProductSpace

/-- Borel measurable space on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
scoped instance instMeasurableSpaceLp2 : MeasurableSpace ℓ²(ℕ, ℝ) := borel ℓ²(ℕ, ℝ)

/-- Borel space instance matching `instMeasurableSpaceLp2`. -/
scoped instance instBorelSpaceLp2 : BorelSpace ℓ²(ℕ, ℝ) := ⟨rfl⟩

/-! ### Countable Product Gaussian Measure and Almost-Everywhere $\ell^2$ Convergence -/

/-- Diagonal covariance eigenvalue $\lambda_m = (m + 1)^{-2\alpha} \in \mathbb{R}_{\ge 0}$ for the
model Gaussian measure on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
def lp2Eigenval (α : ℝ) (m : ℕ) : ℝ≥0 :=
  ⟨((m : ℝ) + 1) ^ (-2 * α), by positivity⟩

theorem lp2Eigenval_coe (α : ℝ) (m : ℕ) :
    (lp2Eigenval α m : ℝ) = ((m : ℝ) + 1) ^ (-2 * α) := by rfl

theorem lp2Eigenval_ne_zero (α : ℝ) (m : ℕ) : lp2Eigenval α m ≠ 0 := by
  rw [← NNReal.coe_ne_zero, lp2Eigenval_coe]
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- Countable product of centered 1D Gaussian measures $\bigotimes_{m \in \mathbb{N}}
\mathcal{N}(0, (m + 1)^{-2\alpha})$ on $\mathbb{N} \to \mathbb{R}$. -/
def lp2GaussianProduct (α : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun m ↦ ProbabilityTheory.gaussianReal 0 (lp2Eigenval α m)

theorem summable_lp2Eigenval {α : ℝ} (hα : 1 / 2 < α) :
    Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-2 * α) := by
  have h1 : 1 < 2 * α := by linarith
  have hs : Summable fun k : ℕ ↦ ((k : ℝ) ^ (2 * α))⁻¹ :=
    Real.summable_nat_rpow_inv.mpr h1
  have hs_shift : Summable fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ (2 * α))⁻¹ :=
    (summable_nat_add_iff 1).mpr hs
  refine hs_shift.congr fun m ↦ ?_
  rw [show (-2 * α) = -(2 * α) by ring, Real.rpow_neg (by positivity)]
  push_cast
  rfl

private lemma lintegral_sq_gaussianReal (v : ℝ≥0) :
    ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂(ProbabilityTheory.gaussianReal 0 v) = ENNReal.ofReal v := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)
  have hint : Integrable (fun t : ℝ ↦ t ^ 2) (ProbabilityTheory.gaussianReal 0 v) :=
    hmem.integrable_sq
  have hsub := ProbabilityTheory.variance_eq_sub hmem
  rw [ProbabilityTheory.variance_id_gaussianReal] at hsub
  simp [Pi.pow_apply, ProbabilityTheory.integral_id_gaussianReal] at hsub
  have hsq_int : ∫ t : ℝ, t ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) = v := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _), hsq_int]

private lemma lintegral_tsum_sq_lp2GaussianProduct {α : ℝ} (hα : 1 / 2 < α) :
    ∫⁻ ω : ℕ → ℝ, (∑' m : ℕ, ENNReal.ofReal ((ω m) ^ 2)) ∂(lp2GaussianProduct α) =
      ENNReal.ofReal (∑' m : ℕ, ((m : ℝ) + 1) ^ (-2 * α)) := by
  have hmeas : ∀ m : ℕ, Measurable fun ω : ℕ → ℝ ↦ ENNReal.ofReal ((ω m) ^ 2) := fun m ↦
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply m).pow_const 2)
  rw [lintegral_tsum fun m ↦ (hmeas m).aemeasurable]
  have hterm : ∀ m : ℕ,
      ∫⁻ ω : ℕ → ℝ, ENNReal.ofReal ((ω m) ^ 2) ∂(lp2GaussianProduct α) =
        ENNReal.ofReal (((m : ℝ) + 1) ^ (-2 * α)) := fun m ↦ by
    have hmap : ∫⁻ ω : ℕ → ℝ, ENNReal.ofReal ((ω m) ^ 2) ∂(lp2GaussianProduct α) =
        ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2)
          ∂((lp2GaussianProduct α).map (fun ω : ℕ → ℝ ↦ ω m)) :=
      (lintegral_map (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
        (measurable_pi_apply m)).symm
    rw [hmap, lp2GaussianProduct, Measure.infinitePi_map_eval, lintegral_sq_gaussianReal,
      lp2Eigenval_coe]
  simp_rw [hterm]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) (summable_lp2Eigenval hα)]

/-- Almost every sample $\omega \in \mathbb{R}^\mathbb{N}$ under `lp2GaussianProduct α`
($\alpha > 1/2$) is square-summable (`Memℓp ω 2`). -/
theorem ae_memℓp_lp2GaussianProduct {α : ℝ} (hα : 1 / 2 < α) :
    ∀ᵐ ω ∂(lp2GaussianProduct α), Memℓp ω 2 := by
  have hmeas_sum : Measurable fun ω : ℕ → ℝ ↦ ∑' m : ℕ, ENNReal.ofReal ((ω m) ^ 2) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun m _ ↦
      ENNReal.measurable_ofReal.comp ((measurable_pi_apply m).pow_const 2)
  have hlt_top : ∀ᵐ ω ∂(lp2GaussianProduct α),
      ∑' m : ℕ, ENNReal.ofReal ((ω m) ^ 2) < ⊤ := by
    refine ae_lt_top hmeas_sum ?_
    rw [lintegral_tsum_sq_lp2GaussianProduct hα]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hlt_top] with ω hω
  refine memℓp_gen' (C := (∑' m : ℕ, ENNReal.ofReal ((ω m) ^ 2)).toReal) fun s ↦ ?_
  have heq : ∑ m ∈ s, ‖ω m‖ ^ (2 : ℝ≥0∞).toReal = ∑ m ∈ s, (ω m) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Real.norm_eq_abs]
  have hsum_le : ENNReal.ofReal (∑ m ∈ s, (ω m) ^ 2) ≤
      ∑' m : ℕ, ENNReal.ofReal ((ω m) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    exact sum_le_tsum s
  rw [heq]
  have hmono := ENNReal.toReal_mono hω.ne hsum_le
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hmono

/-- Measurable embedding sending square-summable sequences
$\omega \in \ell^2(\mathbb{N}, \mathbb{R})$ to themselves and others to `0`. -/
def toLp2OrZero (ω : ℕ → ℝ) : ℓ²(ℕ, ℝ) :=
  by classical exact if h : Memℓp ω 2 then ⟨ω, h⟩ else 0

theorem toLp2OrZero_apply_of_mem {ω : ℕ → ℝ} (h : Memℓp ω 2) (m : ℕ) :
    toLp2OrZero ω m = ω m := by
  classical
  change (if h' : Memℓp ω 2 then (⟨ω, h'⟩ : ℓ²(ℕ, ℝ)) else 0) m = ω m
  rw [dite_eq_left_of_eq_true (eq_true h)]

private lemma measurableSet_memℓp_two : MeasurableSet {ω : ℕ → ℝ | Memℓp ω 2} := by
  have heq : {ω : ℕ → ℝ | Memℓp ω 2} =
      ⋃ M : ℕ, ⋂ N : ℕ, {ω : ℕ → ℝ | ∑ m ∈ Finset.range N, (ω m) ^ 2 ≤ (M : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hmem
      obtain ⟨C, _, hC⟩ := (memℓp_gen_iff'' (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp hmem
      obtain ⟨M, hCM⟩ := exists_nat_ge C
      refine ⟨M, fun N ↦ ?_⟩
      have hfin := hC (Finset.range N)
      have hsq : ∑ m ∈ Finset.range N, ‖ω m‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ m ∈ Finset.range N, (ω m) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [Real.norm_eq_abs]
      linarith
    · rintro ⟨M, hM⟩
      refine memℓp_gen' (C := (M : ℝ)) fun s ↦ ?_
      let N : ℕ := s.sup id + 1
      have hsN : s ⊆ Finset.range N := fun m hm ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
      have hle : ∑ m ∈ s, (ω m) ^ 2 ≤ ∑ m ∈ Finset.range N, (ω m) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsN fun _ _ _ ↦ sq_nonneg _
      have hsq : ∑ m ∈ s, ‖ω m‖ ^ (2 : ℝ≥0∞).toReal = ∑ m ∈ s, (ω m) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [Real.norm_eq_abs]
      rw [hsq]
      exact hle.trans (hM N)
  rw [heq]
  refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦ ?_
  have hcont : Continuous fun ω : ℕ → ℝ ↦ ∑ m ∈ Finset.range N, (ω m) ^ 2 :=
    continuous_finsetSum _ fun m _ ↦ (continuous_apply m).pow 2
  exact (isClosed_Iic.preimage hcont).measurableSet

theorem measurable_toLp2OrZero : Measurable toLp2OrZero := by
  classical
  let S : Set (ℕ → ℝ) := {ω | Memℓp ω 2}
  let approx : ℕ → (ℕ → ℝ) → ℓ²(ℕ, ℝ) := fun N ω ↦
    if ω ∈ S then ∑ m ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (ω m) else 0
  have happrox_meas : ∀ N : ℕ, Measurable (approx N) := fun N ↦ by
    refine Measurable.piecewise measurableSet_memℓp_two ?_ measurable_const
    refine Continuous.measurable ?_
    exact continuous_finsetSum (Finset.range N) fun m _ ↦
      (lp.isometry_single (E := fun _ : ℕ ↦ ℝ) (p := (2 : ℝ≥0∞)) m).continuous.comp
        (continuous_apply m)
  have hlim : Tendsto approx atTop (𝓝 toLp2OrZero) := by
    rw [tendsto_pi_nhds]
    intro ω
    by_cases h : Memℓp ω 2
    · have h_eq : (fun N ↦ approx N ω) =
          fun N ↦ ∑ m ∈ Finset.range N,
            lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m ((⟨ω, h⟩ : ℓ²(ℕ, ℝ)) m) := by
        ext N
        simp only [approx, S, Set.mem_ofPred_eq, h, ↓reduceIte]
      have h_rhs : toLp2OrZero ω = (⟨ω, h⟩ : ℓ²(ℕ, ℝ)) := by
        change (if h' : Memℓp ω 2 then (⟨ω, h'⟩ : ℓ²(ℕ, ℝ)) else 0) = _
        rw [dite_eq_left_of_eq_true (eq_true h)]
      rw [h_eq, h_rhs]
      exact (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ⟨ω, h⟩).tendsto_sum_nat
    · have h_eq : (fun N ↦ approx N ω) = fun _ ↦ (0 : ℓ²(ℕ, ℝ)) := by
        ext N
        simp only [approx, S, Set.mem_ofPred_eq, h, ↓reduceIte]
      have h_rhs : toLp2OrZero ω = 0 := by
        change (if h' : Memℓp ω 2 then (⟨ω, h'⟩ : ℓ²(ℕ, ℝ)) else 0) = 0
        rw [dite_eq_right h]
      rw [h_eq, h_rhs]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable happrox_meas hlim

/-! ### Centered Gaussian Measure on $\ell^2(\mathbb{N}, \mathbb{R})$ and Properties -/

instance instIsProbabilityMeasureLp2GaussianProduct (α : ℝ) :
    IsProbabilityMeasure (lp2GaussianProduct α) := by
  unfold lp2GaussianProduct
  infer_instance

/-- Centered Gaussian Borel probability measure on $\ell^2(\mathbb{N}, \mathbb{R})$ with
covariance eigenvalues $\lambda_m = (m + 1)^{-2\alpha}$ ($\alpha > 1/2$). -/
def lp2GaussianMeasure (α : ℝ) (_hα : 1 / 2 < α) : Measure ℓ²(ℕ, ℝ) :=
  (lp2GaussianProduct α).map toLp2OrZero

instance instIsProbabilityMeasureLp2GaussianMeasure (α : ℝ) (hα : 1 / 2 < α) :
    IsProbabilityMeasure (lp2GaussianMeasure α hα) :=
  (Measure.isProbabilityMeasure_map_iff measurable_toLp2OrZero.aemeasurable).mpr inferInstance

private lemma lp_single_real_eq_smul (m : ℕ) (a : ℝ) :
    lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m a =
      a • lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ) := by
  ext k
  by_cases hk : k = m
  · subst hk; simp [lp.single_apply]
  · simp [lp.single_apply, hk]

private lemma summable_dual_sq_mul_lp2Eigenval {α : ℝ} (hα : 1 / 2 < α)
    (L : StrongDual ℝ ℓ²(ℕ, ℝ)) :
    Summable fun m : ℕ ↦
      (L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))) ^ 2 *
        ((m : ℝ) + 1) ^ (-2 * α) := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    ((summable_lp2Eigenval hα).mul_left (‖L‖ ^ 2))
  have h1 : |L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))| ≤ ‖L‖ := by
    have hn : ‖lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ)‖ = 1 := by
      rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2) m (1 : ℝ),
        norm_one]
    simpa [Real.norm_eq_abs, hn, mul_one] using
      L.le_opNorm (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))
  have hsq : (L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))) ^ 2 ≤ ‖L‖ ^ 2 := by
    nlinarith [abs_nonneg (L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))),
      sq_abs (L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ)))]
  exact mul_le_mul_of_nonneg_right hsq (by positivity)

/-- Pushforward of `lp2GaussianMeasure α hα` along any continuous linear functional
`L : StrongDual ℝ ℓ²(ℕ, ℝ)` is the exact centered 1D Gaussian law with variance
$\sum_{m=0}^\infty L(e_m)^2 (m + 1)^{-2\alpha}$. -/
theorem lp2GaussianMeasure_map_continuousLinearMap {α : ℝ} (hα : 1 / 2 < α)
    (L : StrongDual ℝ ℓ²(ℕ, ℝ)) :
    (lp2GaussianMeasure α hα).map L =
      ProbabilityTheory.gaussianReal 0
        (Real.toNNReal (∑' m : ℕ,
          (L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))) ^ 2 *
            ((m : ℝ) + 1) ^ (-2 * α))) := by
  classical
  refine Measure.ext_of_charFun ?_
  ext t
  let c : ℕ → ℝ := fun m ↦ L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))
  let v : ℝ≥0 := Real.toNNReal (∑' m : ℕ, (c m) ^ 2 * ((m : ℝ) + 1) ^ (-2 * α))
  let L_N : ℕ → (ℕ → ℝ) → ℝ := fun N ω ↦ ∑ m ∈ Finset.range N, c m * ω m
  have hL_N_meas : ∀ N : ℕ, Measurable (L_N N) := fun N ↦
    Finset.measurable_sum (Finset.range N) fun m _ ↦
      measurable_const.mul (measurable_pi_apply m)
  have hchar_lhs : charFun ((lp2GaussianMeasure α hα).map L) t =
      ∫ ω : ℕ → ℝ, Complex.exp ((t * L (toLp2OrZero ω) : ℝ) * Complex.I)
        ∂(lp2GaussianProduct α) := by
    have hm1 : AEMeasurable (fun ω : ℕ → ℝ ↦ L (toLp2OrZero ω)) (lp2GaussianProduct α) :=
      (L.continuous.measurable.comp measurable_toLp2OrZero).aemeasurable
    rw [charFun_apply_real, lp2GaussianMeasure, Measure.map_map L.continuous.measurable
      measurable_toLp2OrZero]
    change ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
      ∂((lp2GaussianProduct α).map (fun ω : ℕ → ℝ ↦ L (toLp2OrZero ω))) = _
    rw [integral_map hm1 (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have hchar_N : ∀ N : ℕ,
      ∫ ω : ℕ → ℝ, Complex.exp ((t * L_N N ω : ℝ) * Complex.I) ∂(lp2GaussianProduct α) =
        Complex.exp (-(((∑ m ∈ Finset.range N, (c m) ^ 2 * ((m : ℝ) + 1) ^ (-2 * α)) : ℝ) : ℂ) *
          (t : ℂ) ^ 2 / 2) := by
    intro N
    have hLHS : ∫ ω : ℕ → ℝ, Complex.exp ((t * L_N N ω : ℝ) * Complex.I)
        ∂(lp2GaussianProduct α) =
        charFun ((lp2GaussianProduct α).map (L_N N)) t := by
      rw [charFun_apply_real, integral_map (hL_N_meas N).aemeasurable (by fun_prop)]
      simp only [Complex.ofReal_mul]
    let Y : ℕ → (ℕ → ℝ) → ℝ := fun m ω ↦ c m * ω m
    have hY_indep : iIndepFun (fun m : Finset.range N ↦ Y m.1) (lp2GaussianProduct α) := by
      have hi : iIndepFun (fun m : ℕ ↦ fun ω : ℕ → ℝ ↦ ω m) (lp2GaussianProduct α) :=
        iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) fun _ ↦ measurable_id
      exact (hi.precomp Subtype.coe_injective).comp (fun m x ↦ c m.1 * x)
        fun _ ↦ measurable_const_mul _
    have hY_meas : ∀ m ∈ Finset.range N, AEMeasurable (Y m) (lp2GaussianProduct α) :=
      fun m _ ↦ (measurable_const.mul (measurable_pi_apply m)).aemeasurable
    have hLN_eq : L_N N = ∑ m ∈ Finset.range N, Y m := by
      ext ω
      simp [L_N, Y, Finset.sum_apply]
    have hprod := iIndepFun.charFun_map_finsetSum_eq_prod (s := Finset.range N) hY_meas hY_indep
    rw [hLHS, hLN_eq]
    have hprod_t := congrArg (fun f : ℝ → ℂ ↦ f t) hprod
    simp only [Finset.prod_apply] at hprod_t
    rw [hprod_t]
    have hfac : ∀ m : ℕ, charFun ((lp2GaussianProduct α).map (Y m)) t =
        Complex.exp (-(((c m) ^ 2 * ((m : ℝ) + 1) ^ (-2 * α) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
      intro m
      have hmap_m : (lp2GaussianProduct α).map (Y m) =
          ProbabilityTheory.gaussianReal 0
            (Real.toNNReal ((c m) ^ 2) * lp2Eigenval α m) := by
        have hcomp : Y m = (fun x : ℝ ↦ c m * x) ∘ (fun ω : ℕ → ℝ ↦ ω m) := rfl
        rw [hcomp, ← Measure.map_map (measurable_const_mul (c m)) (measurable_pi_apply m),
          lp2GaussianProduct, Measure.infinitePi_map_eval,
          ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
        congr 2
        exact Subtype.ext (Real.coe_toNNReal _ (sq_nonneg _)).symm
      rw [hmap_m, ProbabilityTheory.charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_mul,
        Real.coe_toNNReal _ (sq_nonneg _), lp2Eigenval_coe, Complex.ofReal_mul]
      ring_nf
    calc
      ∏ m ∈ Finset.range N, charFun ((lp2GaussianProduct α).map (Y m)) t
        = ∏ m ∈ Finset.range N,
            Complex.exp (-(((c m) ^ 2 * ((m : ℝ) + 1) ^ (-2 * α) : ℝ) : ℂ) *
              (t : ℂ) ^ 2 / 2) := Finset.prod_congr rfl fun m _ ↦ hfac m
      _ = Complex.exp (∑ m ∈ Finset.range N,
            (-(((c m) ^ 2 * ((m : ℝ) + 1) ^ (-2 * α) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) :=
          (Complex.exp_sum (Finset.range N) _).symm
      _ = Complex.exp (-(((∑ m ∈ Finset.range N, (c m) ^ 2 * ((m : ℝ) + 1) ^ (-2 * α)) : ℝ) : ℂ) *
            (t : ℂ) ^ 2 / 2) := by
          congr 1
          rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_neg_distrib]
          push_cast
          ring
  have hae_tendsto : ∀ᵐ ω ∂(lp2GaussianProduct α),
      Tendsto (fun N ↦ Complex.exp ((t * L_N N ω : ℝ) * Complex.I)) atTop
        (𝓝 (Complex.exp ((t * L (toLp2OrZero ω) : ℝ) * Complex.I))) := by
    filter_upwards [ae_memℓp_lp2GaussianProduct hα] with ω hω
    let u : ℓ²(ℕ, ℝ) := ⟨ω, hω⟩
    have hu_eq : toLp2OrZero ω = u := by
      change (if h' : Memℓp ω 2 then (⟨ω, h'⟩ : ℓ²(ℕ, ℝ)) else 0) = u
      rw [dite_eq_left_of_eq_true (eq_true hω)]
    have hsum : HasSum (fun m : ℕ ↦ c m * ω m) (L u) := by
      have hs := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u).map L L.continuous
      refine hs.congr_fun fun m ↦ ?_
      rw [Function.comp_apply, lp_single_real_eq_smul, map_smul, smul_eq_mul, mul_comm]
    have hL_tend : Tendsto (fun N ↦ L_N N ω) atTop (𝓝 (L (toLp2OrZero ω))) := by
      rw [hu_eq]
      exact hsum.tendsto_sum_nat
    have hcont : Continuous fun r : ℝ ↦ Complex.exp ((t * r : ℝ) * Complex.I) := by fun_prop
    exact (hcont.continuousAt.tendsto.comp hL_tend)
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := lp2GaussianProduct α)
    (F := fun N ω ↦ Complex.exp ((t * L_N N ω : ℝ) * Complex.I))
    (f := fun ω ↦ Complex.exp ((t * L (toLp2OrZero ω) : ℝ) * Complex.I))
    (fun _ ↦ (1 : ℝ))
    (fun N ↦ by
      have hcont : Continuous fun r : ℝ ↦ Complex.exp ((t * r : ℝ) * Complex.I) := by fun_prop
      exact (hcont.measurable.comp (hL_N_meas N)).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun N ↦ .of_forall fun ω ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
    hae_tendsto
  have hv_coe : (v : ℝ) = ∑' m : ℕ, (c m) ^ 2 * ((m : ℝ) + 1) ^ (-2 * α) :=
    Real.coe_toNNReal _ (tsum_nonneg fun _ ↦ by positivity)
  have hsum_tend : Tendsto
      (fun N ↦
        Complex.exp (-(((∑ m ∈ Finset.range N, (c m) ^ 2 * ((m : ℝ) + 1) ^ (-2 * α)) : ℝ) : ℂ) *
          (t : ℂ) ^ 2 / 2))
      atTop
      (𝓝 (Complex.exp (-((v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    have h_real : Tendsto
        (fun N ↦ ∑ m ∈ Finset.range N, (c m) ^ 2 * ((m : ℝ) + 1) ^ (-2 * α))
        atTop (𝓝 (v : ℝ)) := by
      rw [hv_coe]
      exact (summable_dual_sq_mul_lp2Eigenval hα L).hasSum.tendsto_sum_nat
    have hcont : Continuous fun r : ℝ ↦ Complex.exp (-(r : ℂ) * (t : ℂ) ^ 2 / 2) := by
      fun_prop
    exact hcont.continuousAt.tendsto.comp h_real
  have hdom' : Tendsto
      (fun N ↦
        Complex.exp (-(((∑ m ∈ Finset.range N, (c m) ^ 2 * ((m : ℝ) + 1) ^ (-2 * α)) : ℝ) : ℂ) *
          (t : ℂ) ^ 2 / 2))
      atTop
      (𝓝 (charFun ((lp2GaussianMeasure α hα).map L) t)) := by
    rw [hchar_lhs]
    simpa only [hchar_N] using hdom
  rw [tendsto_nhds_unique hdom' hsum_tend, ProbabilityTheory.charFun_gaussianReal]
  dsimp only [v, c]
  simp only [Complex.ofReal_zero, mul_zero]
  ring_nf

/-- `lp2GaussianMeasure α hα` is a centered Gaussian measure on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
instance instIsGaussianLp2GaussianMeasure (α : ℝ) (hα : 1 / 2 < α) :
    ProbabilityTheory.IsGaussian (lp2GaussianMeasure α hα) := by
  refine ProbabilityTheory.isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  exact ⟨0, _, lp2GaussianMeasure_map_continuousLinearMap hα L⟩

/-- `lp2GaussianMeasure α hα` assigns strictly positive probability to every nonempty open subset
of $\ell^2(\mathbb{N}, \mathbb{R})$. -/
instance instIsOpenPosMeasureLp2GaussianMeasure (α : ℝ) (hα : 1 / 2 < α) :
    (lp2GaussianMeasure α hα).IsOpenPosMeasure := by
  refine ⟨fun U hUo ⟨u₀, hu₀⟩ ↦ ?_⟩
  rw [lp2GaussianMeasure, Measure.map_apply measurable_toLp2OrZero hUo.measurableSet]
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hUo u₀ hu₀
  let ε3 : ℝ := ε / 3
  have hε3_pos : 0 < ε3 := by positivity
  have htend_u₀ : Tendsto
      (fun N ↦ ∑ m ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (u₀ m))
      atTop (𝓝 u₀) :=
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u₀).tendsto_sum_nat
  have htend_tail : Tendsto (fun N ↦ ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) ^ (-2 * α))
      atTop (𝓝 0) :=
    tendsto_sum_nat_add fun m ↦ ((m : ℝ) + 1) ^ (-2 * α)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htend_u₀) ε3 hε3_pos)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htend_tail) (ε3 ^ 2 / 2) (by positivity))
  let N : ℕ := max N₁ N₂
  have hhead_u₀ :
      ‖u₀ - ∑ m ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (u₀ m)‖ < ε3 := by
    simpa [dist_eq_norm, norm_sub_rev] using hN₁ N (le_max_left _ _)
  have htail_sum : ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) ^ (-2 * α) < ε3 ^ 2 / 2 := by
    have h2 := hN₂ N (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at h2
    exact h2
  let δ : ℝ := ε3 / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  let S_idx : Set ℕ := {m | m < N}
  let T_idx : Set ℕ := {m | N ≤ m}
  have hST : Disjoint S_idx T_idx := Set.disjoint_left.mpr fun m hm1 hm2 ↦ by
    change m < N at hm1
    change N ≤ m at hm2
    omega
  let A_box : Set (S_idx → ℝ) := Set.univ.pi fun m ↦ Set.Ioo (u₀ m.1 - δ) (u₀ m.1 + δ)
  let tailFn : (T_idx → ℝ) → ℝ≥0∞ := fun y ↦
    ∑' k : ℕ, ENNReal.ofReal ((y ⟨k + N, by change N ≤ k + N; omega⟩) ^ 2)
  let B_tail : Set (T_idx → ℝ) := {y | tailFn y < ENNReal.ofReal (ε3 ^ 2)}
  let A_full : Set (ℕ → ℝ) := S_idx.domRestrict ⁻¹' A_box
  let B_full : Set (ℕ → ℝ) := T_idx.domRestrict ⁻¹' B_tail
  have hA_box_meas : MeasurableSet A_box :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have htail_meas : Measurable tailFn := by
    simp_rw [tailFn, ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun M ↦ Finset.measurable_sum _ fun k _ ↦
      ENNReal.measurable_ofReal.comp ((measurable_pi_apply _).pow_const 2)
  have hB_tail_meas : MeasurableSet B_tail :=
    htail_meas measurableSet_Iio
  have hA_meas : MeasurableSet A_full :=
    hA_box_meas.preimage (Set.measurable_restrict S_idx)
  have hB_meas : MeasurableSet B_full :=
    hB_tail_meas.preimage (Set.measurable_restrict T_idx)
  let μ_S : Measure (S_idx → ℝ) := Measure.infinitePi fun m : S_idx ↦
    ProbabilityTheory.gaussianReal 0 (lp2Eigenval α m.1)
  let μ_T : Measure (T_idx → ℝ) := Measure.infinitePi fun m : T_idx ↦
    ProbabilityTheory.gaussianReal 0 (lp2Eigenval α m.1)
  have h_prod_meas :
      (lp2GaussianProduct α) (A_full ∩ B_full) = μ_S A_box * μ_T B_tail := by
    have hpre : A_full ∩ B_full =
        (fun ω : ℕ → ℝ ↦ (S_idx.domRestrict ω, T_idx.domRestrict ω)) ⁻¹' (A_box ×ˢ B_tail) := rfl
    have hm_pair : Measurable fun ω : ℕ → ℝ ↦ (S_idx.domRestrict ω, T_idx.domRestrict ω) :=
      (Set.measurable_restrict S_idx).prodMk (Set.measurable_restrict T_idx)
    rw [hpre, ← Measure.map_apply hm_pair (hA_box_meas.prod hB_tail_meas), lp2GaussianProduct,
      TauCeti.Probability.infinitePi_map_pair_domRestrict _ hST,
      Measure.prod_prod]
  have hA_pos : 0 < μ_S A_box := by
    have _hS_cnt : Countable S_idx := inferInstance
    rw [show μ_S A_box = ∏' m : S_idx,
        ProbabilityTheory.gaussianReal 0 (lp2Eigenval α m.1)
          (Set.Ioo (u₀ m.1 - δ) (u₀ m.1 + δ)) from
      Measure.infinitePi_pi_univ
        (fun m : S_idx ↦ ProbabilityTheory.gaussianReal 0 (lp2Eigenval α m.1))
        (fun _ ↦ measurableSet_Ioo)]
    have hfin_S : Finite S_idx := by
      change Finite {m : ℕ | m < N}
      exact Set.finite_lt_nat N
    let _fintypeS : Fintype S_idx := Fintype.ofFinite S_idx
    rw [tprod_fintype]
    simp_rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 (lp2Eigenval_ne_zero α _)]
    rw [← ENNReal.ofReal_prod_of_nonneg fun m _ ↦
      integral_nonneg fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _, ENNReal.ofReal_pos]
    refine Finset.prod_pos fun m _ ↦ ?_
    have hpdf_pos : ∀ x ∈ Set.Ioo (u₀ m.1 - δ) (u₀ m.1 + δ),
        0 < ProbabilityTheory.gaussianPDFReal 0 (lp2Eigenval α m.1) x := fun x _ ↦
      ProbabilityTheory.gaussianPDFReal_pos 0 (lp2Eigenval α m.1) x (lp2Eigenval_ne_zero α m.1)
    have hint_g : IntegrableOn (ProbabilityTheory.gaussianPDFReal 0 (lp2Eigenval α m.1))
        (Set.Ioo (u₀ m.1 - δ) (u₀ m.1 + δ)) :=
      (ProbabilityTheory.integrable_gaussianPDFReal 0 (lp2Eigenval α m.1)).integrableOn
    have hvol_pos : (volume : Measure ℝ) (Set.Ioo (u₀ m.1 - δ) (u₀ m.1 + δ)) ≠ 0 := by
      rw [Real.volume_Ioo, ENNReal.ofReal_ne_zero_iff]
      linarith
    exact setIntegral_pos_iff_support_of_nonneg_ae
      (.of_forall fun x ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) hint_g |>.mpr
      (by
        have hsub : Set.Ioo (u₀ m.1 - δ) (u₀ m.1 + δ) ⊆
            Function.support (ProbabilityTheory.gaussianPDFReal 0 (lp2Eigenval α m.1)) ∩
              Set.Ioo (u₀ m.1 - δ) (u₀ m.1 + δ) := fun x hx ↦ ⟨(hpdf_pos x hx).ne', hx⟩
        exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hvol_pos) (measure_mono hsub))
  have hB_pos : 0 < μ_T B_tail := by
    have hlint_tail : ∫⁻ y : T_idx → ℝ, tailFn y ∂μ_T =
        ENNReal.ofReal (∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) ^ (-2 * α)) := by
      have hmeas_k : ∀ k : ℕ, AEMeasurable
          (fun y : T_idx → ℝ ↦ ENNReal.ofReal ((y ⟨k + N, by change N ≤ k + N; omega⟩) ^ 2))
          μ_T := fun k ↦
        (ENNReal.measurable_ofReal.comp ((measurable_pi_apply _).pow_const 2)).aemeasurable
      rw [show tailFn = fun y : T_idx → ℝ ↦
          ∑' k : ℕ, ENNReal.ofReal ((y ⟨k + N, by change N ≤ k + N; omega⟩) ^ 2) from rfl,
        lintegral_tsum hmeas_k]
      have hterm_k : ∀ k : ℕ,
          ∫⁻ y : T_idx → ℝ,
            ENNReal.ofReal ((y ⟨k + N, by change N ≤ k + N; omega⟩) ^ 2) ∂μ_T =
            ENNReal.ofReal ((((k + N : ℕ) : ℝ) + 1) ^ (-2 * α)) := fun k ↦ by
        have hmap : ∫⁻ y : T_idx → ℝ,
            ENNReal.ofReal ((y ⟨k + N, by change N ≤ k + N; omega⟩) ^ 2) ∂μ_T =
            ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2)
              ∂(μ_T.map (fun y : T_idx → ℝ ↦ y ⟨k + N, by change N ≤ k + N; omega⟩)) :=
          (lintegral_map (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
            (measurable_pi_apply _)).symm
        rw [hmap, Measure.infinitePi_map_eval, lintegral_sq_gaussianReal, lp2Eigenval_coe]
      simp_rw [hterm_k]
      have hs_k : Summable fun k : ℕ ↦ (((k + N : ℕ) : ℝ) + 1) ^ (-2 * α) := by
        simpa [add_comm N] using (summable_nat_add_iff N).mpr (summable_lp2Eigenval hα)
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs_k]
    have hmarkov := mul_meas_ge_le_lintegral (μ := μ_T) htail_meas (ENNReal.ofReal (ε3 ^ 2))
    rw [hlint_tail] at hmarkov
    have hcomp_lt : μ_T {y : T_idx → ℝ | ENNReal.ofReal (ε3 ^ 2) ≤ tailFn y} < 1 := by
      have hpos_eps : (0 : ℝ≥0∞) < ENNReal.ofReal (ε3 ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
      have hdiv_lt : ENNReal.ofReal (∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) ^ (-2 * α)) <
          ENNReal.ofReal (ε3 ^ 2) := by
        refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
        have hsq_pos : 0 < ε3 ^ 2 := by positivity
        linarith
      by_contra! hge1
      have hcontr : ENNReal.ofReal (ε3 ^ 2) ≤
          ENNReal.ofReal (ε3 ^ 2) * μ_T {y : T_idx → ℝ | ENNReal.ofReal (ε3 ^ 2) ≤ tailFn y} :=
        le_mul_of_one_le_right hpos_eps.le hge1
      exact not_lt_of_ge (hcontr.trans hmarkov) hdiv_lt
    have hcompl : B_tail = ({y : T_idx → ℝ | ENNReal.ofReal (ε3 ^ 2) ≤ tailFn y})ᶜ := by
      ext y; simp [B_tail]
    have hge_meas : MeasurableSet {y : T_idx → ℝ | ENNReal.ofReal (ε3 ^ 2) ≤ tailFn y} :=
      htail_meas measurableSet_Ici
    rw [hcompl, prob_compl_eq_one_sub hge_meas]
    exact tsub_pos_of_lt hcomp_lt
  have hsub : A_full ∩ B_full ⊆ toLp2OrZero ⁻¹' U := by
    rintro ω ⟨hA, hB⟩
    change S_idx.domRestrict ω ∈ A_box at hA
    change tailFn (T_idx.domRestrict ω) < ENNReal.ofReal (ε3 ^ 2) at hB
    have hmem_ω : Memℓp ω 2 := by
      have hsum_tail_le : ∀ s : Finset ℕ,
          ∑ k ∈ s, (ω (k + N)) ^ 2 ≤ (tailFn (T_idx.domRestrict ω)).toReal := fun s ↦ by
        have h1 : ENNReal.ofReal (∑ k ∈ s, (ω (k + N)) ^ 2) ≤ tailFn (T_idx.domRestrict ω) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
          exact sum_le_tsum s
        have hmono := ENNReal.toReal_mono hB.ne_top h1
        rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hmono
      have hsum_tail : Summable fun k : ℕ ↦ (ω (k + N)) ^ 2 :=
        summable_of_sum_le (fun _ ↦ sq_nonneg _) hsum_tail_le
      have hsum_all : Summable fun m : ℕ ↦ (ω m) ^ 2 :=
        (summable_nat_add_iff N).mp hsum_tail
      exact memℓp_gen (hsum_all.congr fun m ↦ by simp [Real.norm_eq_abs])
    let u : ℓ²(ℕ, ℝ) := toLp2OrZero ω
    have hu_coord : ∀ m : ℕ, u m = ω m := toLp2OrZero_apply_of_mem hmem_ω
    let u_head : ℓ²(ℕ, ℝ) :=
      ∑ m ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (u m)
    let u₀_head : ℓ²(ℕ, ℝ) :=
      ∑ m ∈ Finset.range N, lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (u₀ m)
    have hhead_norm : ‖u_head - u₀_head‖ < ε3 := by
      dsimp [u_head, u₀_head]
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ m ∈ Finset.range N,
          ‖lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (u m) -
            lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (u₀ m)‖ < δ := by
        intro m hm
        have hmN : m < N := Finset.mem_range.mp hm
        have hm_mem := hA ⟨m, hmN⟩ (Set.mem_univ _)
        rw [Set.domRestrict_apply, Set.mem_Ioo] at hm_mem
        rw [← lp.single_sub, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), hu_coord m,
          Real.norm_eq_abs]
        exact abs_lt.mpr ⟨by linarith [hm_mem.1], by linarith [hm_mem.2]⟩
      have hsum_lt : ∑ m ∈ Finset.range N,
          ‖lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (u m) -
            lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (u₀ m)‖ ≤
          (N : ℝ) * δ := by
        calc
          ∑ m ∈ Finset.range N,
              ‖lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (u m) -
                lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (u₀ m)‖
            ≤ ∑ _m ∈ Finset.range N, δ := Finset.sum_le_sum fun m hm ↦ (hterm m hm).le
          _ = (N : ℝ) * δ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      refine (norm_sum_le _ _).trans_lt (hsum_lt.trans_lt ?_)
      dsimp [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      nlinarith
    have htail_norm : ‖u - u_head‖ < ε3 := by
      have hp2_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hp2_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hcomp := lp.norm_compl_sum_single hp2_pos u (Finset.range N)
      have htsum_eq : ∑' m : ℕ, ‖u m‖ ^ (2 : ℝ≥0∞).toReal = ‖u‖ ^ (2 : ℝ≥0∞).toReal :=
        (lp.hasSum_norm hp2_pos u).tsum_eq
      have hsplit : ∑' m : ℕ, ‖u m‖ ^ (2 : ℝ≥0∞).toReal -
          ∑ m ∈ Finset.range N, ‖u m‖ ^ (2 : ℝ≥0∞).toReal =
          ∑' k : ℕ, (ω (k + N)) ^ 2 := by
        have hs_all : Summable fun m : ℕ ↦ ‖u m‖ ^ (2 : ℝ≥0∞).toReal :=
          (lp.hasSum_norm hp2_pos u).summable
        have hadd := hs_all.sum_add_tsum_nat_add N
        have heq_sub : ∑ m ∈ Finset.range N, ‖u m‖ ^ (2 : ℝ≥0∞).toReal +
            ∑' k : ℕ, ‖u (k + N)‖ ^ (2 : ℝ≥0∞).toReal -
            ∑ m ∈ Finset.range N, ‖u m‖ ^ (2 : ℝ≥0∞).toReal =
            ∑' k : ℕ, ‖u (k + N)‖ ^ (2 : ℝ≥0∞).toReal := add_tsub_cancel_left _ _
        rw [hadd] at heq_sub
        refine heq_sub.trans (tsum_congr fun k ↦ ?_)
        rw [hu_coord (k + N), hp2_eq, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      rw [← htsum_eq, hsplit] at hcomp
      have hsum_lt_eps : ∑' k : ℕ, (ω (k + N)) ^ 2 < ε3 ^ 2 := by
        have hs_all_sq : Summable fun m : ℕ ↦ (ω m) ^ 2 := by
          have hs_mem := (memℓp_gen_iff hp2_pos).mp hmem_ω
          refine hs_mem.congr fun m ↦ ?_
          rw [hp2_eq, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        have hs_tail : Summable fun k : ℕ ↦ (ω (k + N)) ^ 2 :=
          (summable_nat_add_iff N).mpr hs_all_sq
        have hof : ENNReal.ofReal (∑' k : ℕ, (ω (k + N)) ^ 2) = tailFn (T_idx.domRestrict ω) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hs_tail]
          rfl
        rw [← hof] at hB
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hB
      have hnorm_sq : ‖u - u_head‖ ^ 2 < ε3 ^ 2 := by
        have hcomp2 : ‖u - u_head‖ ^ 2 = ∑' k : ℕ, (ω (k + N)) ^ 2 := by
          simpa [u_head, hp2_eq, Real.rpow_two] using hcomp
        rw [hcomp2]
        exact hsum_lt_eps
      exact lt_of_pow_lt_pow_left₀ 2 hε3_pos.le hnorm_sq
    have hdist : dist u u₀ < ε := by
      rw [dist_eq_norm]
      have hdecomp : u - u₀ = (u - u_head) + (u_head - u₀_head) - (u₀ - u₀_head) := by abel
      rw [hdecomp]
      have htri : ‖(u - u_head) + (u_head - u₀_head) - (u₀ - u₀_head)‖ ≤
          ‖u - u_head‖ + ‖u_head - u₀_head‖ + ‖u₀ - u₀_head‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hu0_lt : ‖u₀ - u₀_head‖ < ε3 := hhead_u₀
      have hsum_eps : ‖u - u_head‖ + ‖u_head - u₀_head‖ + ‖u₀ - u₀_head‖ < ε := by
        have : ε = ε3 + ε3 + ε3 := by dsimp [ε3]; ring
        linarith
      exact htri.trans_lt hsum_eps
    exact hball hdist
  have hAB_pos : 0 < (lp2GaussianProduct α) (A_full ∩ B_full) := by
    rw [h_prod_meas]
    exact ENNReal.mul_pos hA_pos.ne' hB_pos.ne'
  exact (lt_of_lt_of_le hAB_pos (measure_mono hsub)).ne'

/-! ### Covariance-Whitening Maps and Erratum 4 Counterexample -/

/-- $j$-th whitened coordinate functional $\psi_j^*(u) = (j + 1)^\alpha u_j$ on
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
def lp2WhiteningCoordCLM (d : ℕ) (α : ℝ) (j : Fin d) : StrongDual ℝ ℓ²(ℕ, ℝ) :=
  ((j.1 : ℝ) + 1) ^ α • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 j.1

@[simp]
theorem lp2WhiteningCoordCLM_apply (d : ℕ) (α : ℝ) (j : Fin d) (u : ℓ²(ℕ, ℝ)) :
    lp2WhiteningCoordCLM d α j u = ((j.1 : ℝ) + 1) ^ α * u j.1 := by rfl

/-- Bounded operator norm estimate `‖lp2WhiteningCoordCLM d α j‖ ≤ (d : ℝ) ^ α` for `0 ≤ α`. -/
theorem norm_lp2WhiteningCoordCLM_le {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (j : Fin d) :
    ‖lp2WhiteningCoordCLM d α j‖ ≤ (d : ℝ) ^ α := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [lp2WhiteningCoordCLM_apply, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have h1 : ((j.1 : ℝ) + 1) ^ α ≤ (d : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast j.2) hα
  have h2 : |u j.1| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u j.1
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

/-- Covariance-whitening linear map $\Psi_d^* : \ell^2(\mathbb{N}, \mathbb{R}) \to \mathbb{R}^d$
with $\Psi_d^*(u)_j = (j + 1)^\alpha u_j$. -/
def lp2WhiteningCLM (d : ℕ) (α : ℝ) : ℓ²(ℕ, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin d ↦ lp2WhiteningCoordCLM d α j)

@[simp]
theorem lp2WhiteningCLM_apply (d : ℕ) (α : ℝ) (u : ℓ²(ℕ, ℝ)) (j : Fin d) :
    lp2WhiteningCLM d α u j = ((j.1 : ℝ) + 1) ^ α * u j.1 := by rfl

/-- Pushing `lp2GaussianMeasure α hα` forward along `lp2WhiteningCLM d α` yields
`stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem lp2GaussianMeasure_map_lp2WhiteningCLM (d : ℕ) {α : ℝ} (hα : 1 / 2 < α) :
    (lp2GaussianMeasure α hα).map (lp2WhiteningCLM d α) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [ProbabilityTheory.charFun_stdGaussian]
  let L : StrongDual ℝ ℓ²(ℕ, ℝ) := (innerSL ℝ t).comp (lp2WhiteningCLM d α)
  have hL_char : charFun ((lp2GaussianMeasure α hα).map (lp2WhiteningCLM d α)) t =
      charFun ((lp2GaussianMeasure α hα).map L) 1 := by
    rw [charFun_apply, charFun_apply_real,
      integral_map (lp2WhiteningCLM d α).continuous.measurable.aemeasurable (by fun_prop),
      integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    simp [L, real_inner_comm]
  have hL_single : ∀ m : ℕ, L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ)) =
      if hm : m < d then t ⟨m, hm⟩ * ((m : ℝ) + 1) ^ α else 0 := fun m ↦ by
    change ⟪t, lp2WhiteningCLM d α (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))⟫ = _
    rw [PiLp.inner_apply]
    have hterm : ∀ j : Fin d,
        ⟪t j, lp2WhiteningCLM d α (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ)) j⟫ =
          if j.1 = m then t j * ((j.1 : ℝ) + 1) ^ α else 0 := fun j ↦ by
      rw [lp2WhiteningCLM_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      by_cases hj : j.1 = m
      · have hs : (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ)) j.1 = 1 := by
          simp [hj, lp.single_apply]
        simp [hj, mul_comm]
      · have hs : (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ)) j.1 = 0 := by
          simp [Ne.symm hj, lp.single_apply]
        simp [hj]
    simp_rw [hterm]
    by_cases hm : m < d
    · simp only [hm, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨m, hm⟩ (fun j _ hj ↦ ite_eq_right (fun h ↦ hj (Fin.ext h)))
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte]
    · simp only [hm, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun (hj : j.1 = m) ↦ (hm (hj ▸ j.2)).elim
  have hvar :
      (∑' m : ℕ,
        (L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))) ^ 2 *
          ((m : ℝ) + 1) ^ (-2 * α)) = ‖t‖ ^ 2 := by
    have heq :
        (fun m : ℕ ↦
          (L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))) ^ 2 *
            ((m : ℝ) + 1) ^ (-2 * α)) =
        fun m : ℕ ↦ if hm : m < d then (t ⟨m, hm⟩) ^ 2 else 0 := by
      ext m
      rw [hL_single m]
      by_cases hm : m < d
      · simp only [hm, ↓reduceDIte, mul_pow]
        have hpow : (((m : ℝ) + 1) ^ α) ^ 2 * ((m : ℝ) + 1) ^ (-2 * α) = 1 := by
          rw [← Real.rpow_natCast (((m : ℝ) + 1) ^ α) 2,
            ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity),
            show α * (2 : ℕ) + -2 * α = 0 by push_cast; ring, Real.rpow_zero]
        rw [mul_assoc, hpow, mul_one]
      · simp [hm]
    rw [heq, tsum_eq_sum (s := Finset.range d) (fun m hm ↦ by simp [Finset.mem_range.not.mp hm])]
    have hsum_eq : (∑ m ∈ Finset.range d, if hm : m < d then (t ⟨m, hm⟩) ^ 2 else 0) =
        ∑ j : Fin d, ‖t j‖ ^ 2 := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.2, Real.norm_eq_abs]
    rw [hsum_eq, ← EuclideanSpace.norm_sq_eq]
  rw [hL_char, lp2GaussianMeasure_map_continuousLinearMap hα L,
    ProbabilityTheory.charFun_gaussianReal, hvar, Real.coe_toNNReal _ (sq_nonneg _)]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_pow, mul_zero, one_pow,
    mul_one]
  ring_nf

/-- Counterexample showing uncoupled biorthogonal systems can yield exponentially ill-conditioned
projected Gaussian covariances: on the Hilbert space
$\mathcal{X} = \ell^2(\mathbb{N}, \mathbb{R})$ with centered Gaussian measure
`lp2GaussianMeasure 2` ($\lambda_m = (m + 1)^{-4}$, $\alpha = 2$), the lacunary $1$-bounded
biorthogonal system $\phi_j = e_{2^{j+1}-1}$, $\phi_j^*(u) = u_{2^{j+1}-1}$ satisfies
`IsBoundedBiorthogonalSystem 1 φ φStar`, yet for every $d \ge 1$ and every linear whitening map
`A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)` pushing `lp2GaussianMeasure 2`
along `A ∘ Φ^*_d` to `stdGaussian (EuclideanSpace ℝ (Fin d))`, both `‖A‖` and `‖A ∘ Φ^*_d‖`
are at least $2^{2d}$, so no polynomial bound $C d^K$ holds uniformly in $d$. -/
theorem erratum3_uncoupled_biorthogonal_gaussian :
    let α : ℝ := 2
    let hα : 1 / 2 < α := by norm_num
    let μ := lp2GaussianMeasure α hα
    (∀ d : ℕ,
      let φ : Fin d → ℓ²(ℕ, ℝ) :=
        fun j ↦ lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) (2 ^ (j.1 + 1) - 1) (1 : ℝ)
      let φStar : Fin d → StrongDual ℝ ℓ²(ℕ, ℝ) :=
        fun j ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (2 ^ (j.1 + 1) - 1)
      let ΦStar : ℓ²(ℕ, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi φStar)
      IsBoundedBiorthogonalSystem 1 φ φStar ∧
      (1 ≤ d → ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        μ.map (A.comp ΦStar) = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) →
          (2 : ℝ) ^ (2 * d) ≤ ‖A‖ ∧ (2 : ℝ) ^ (2 * d) ≤ ‖A.comp ΦStar‖)) ∧
    ¬ ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (d : ℕ) (hd : 1 ≤ d),
      let φStar : Fin d → StrongDual ℝ ℓ²(ℕ, ℝ) :=
        fun j ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (2 ^ (j.1 + 1) - 1)
      let ΦStar : ℓ²(ℕ, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi φStar)
      ∃ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        μ.map (A.comp ΦStar) = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
          ‖A.comp ΦStar‖ ≤ C * (d : ℝ) ^ K := by
  intro α hα μ
  have hidx_inj : Function.Injective fun n : ℕ ↦ 2 ^ (n + 1) - 1 := by
    intro a b hab
    have ha1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hb1 : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (a + 1) = 2 ^ (b + 1) := by
      have h1 := congrArg (· + 1) hab
      rwa [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hb1] at h1
    have hpow' : a + 1 = b + 1 := Nat.pow_right_injective (by norm_num) hpow
    omega
  have hmain : ∀ d : ℕ,
      let φ : Fin d → ℓ²(ℕ, ℝ) :=
        fun j ↦ lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) (2 ^ (j.1 + 1) - 1) (1 : ℝ)
      let φStar : Fin d → StrongDual ℝ ℓ²(ℕ, ℝ) :=
        fun j ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (2 ^ (j.1 + 1) - 1)
      let ΦStar : ℓ²(ℕ, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi φStar)
      IsBoundedBiorthogonalSystem 1 φ φStar ∧
      (1 ≤ d → ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        μ.map (A.comp ΦStar) = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) →
          (2 : ℝ) ^ (2 * d) ≤ ‖A‖ ∧ (2 : ℝ) ^ (2 * d) ≤ ‖A.comp ΦStar‖) := by
    intro d φ φStar ΦStar
    refine ⟨?_, fun hd A hpush ↦ ?_⟩
    · rw [isBoundedBiorthogonalSystem_iff]
      refine ⟨fun j ↦ ?_, fun j k ↦ ?_, fun j ↦ ?_⟩
      · rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
      · simp only [φStar, φ, lp.evalCLM_apply]
        by_cases hkj : k = j
        · subst hkj; simp [lp.single_apply]
        · have hne : 2 ^ (j.1 + 1) - 1 ≠ 2 ^ (k.1 + 1) - 1 :=
            fun h ↦ hkj (Fin.ext (hidx_inj h).symm)
          simp [lp.single_apply, hne, hkj]
      · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
        rw [one_mul]
        simpa [φStar, lp.evalCLM_apply] using
          lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u (2 ^ (j.1 + 1) - 1)
    · have hvar_eq : ∀ y : EuclideanSpace ℝ (Fin d),
          ‖y‖ ^ 2 =
            ∑ j : Fin d, ((ContinuousLinearMap.adjoint A y) j) ^ 2 *
              ((2 : ℝ) ^ (j.1 + 1)) ^ (-4 : ℝ) := by
        intro y
        let L : StrongDual ℝ ℓ²(ℕ, ℝ) := (innerSL ℝ y).comp (A.comp ΦStar)
        have hmap_L :
            μ.map L = ProbabilityTheory.gaussianReal 0 (Real.toNNReal (‖y‖ ^ 2)) := by
          have h1 : μ.map L = (μ.map (A.comp ΦStar)).map (innerSL ℝ y) :=
            (Measure.map_map (innerSL ℝ y).continuous.measurable
              (A.comp ΦStar).continuous.measurable).symm
          rw [h1, hpush, ProbabilityTheory.IsGaussian.map_eq_gaussianReal,
            ProbabilityTheory.integral_strongDual_stdGaussian,
            ProbabilityTheory.variance_dual_stdGaussian, innerSL_apply_norm]
        have hmap_L2 := lp2GaussianMeasure_map_continuousLinearMap hα L
        have hv_eq : ‖y‖ ^ 2 =
            ∑' m : ℕ,
              (L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))) ^ 2 *
                ((m : ℝ) + 1) ^ (-2 * α) := by
          have he := ProbabilityTheory.gaussianReal_ext_iff.mp (hmap_L.symm.trans hmap_L2)
          have he2 := congrArg NNReal.toReal he.2
          rwa [Real.coe_toNNReal _ (sq_nonneg _),
            Real.coe_toNNReal _ (tsum_nonneg fun _ ↦ by positivity)] at he2
        have hL_eval :
            ∀ m : ℕ, L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ)) =
            ∑ j : Fin d, if 2 ^ (j.1 + 1) - 1 = m then
              (ContinuousLinearMap.adjoint A y) j else 0 := by
          intro m
          have h1 : L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ)) =
              ⟪ContinuousLinearMap.adjoint A y,
                ΦStar (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))⟫ := by
            change
              ⟪y, A (ΦStar (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ)))⟫ = _
            exact (ContinuousLinearMap.adjoint_inner_left A _ _).symm
          rw [h1, PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
          change (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ) (2 ^ (j.1 + 1) - 1)) *
              (ContinuousLinearMap.adjoint A y) j = _
          by_cases hm : 2 ^ (j.1 + 1) - 1 = m
          · subst hm; simp [lp.single_apply]
          · simp [lp.single_apply, hm]
        let idx : Fin d → ℕ := fun j ↦ 2 ^ (j.1 + 1) - 1
        have hidx_fin_inj : Function.Injective idx := fun j₁ j₂ h ↦ Fin.ext (hidx_inj h)
        have hzero : ∀ m ∉ (Finset.univ.image idx),
            (L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) m (1 : ℝ))) ^ 2 *
              ((m : ℝ) + 1) ^ (-2 * α) = 0 := by
          intro m hm
          rw [hL_eval m]
          have h0 : ∀ j : Fin d, 2 ^ (j.1 + 1) - 1 ≠ m := fun j hj ↦
            hm (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
          simp [h0]
        rw [hv_eq, tsum_eq_sum hzero,
          Finset.sum_image (fun j₁ _ j₂ _ h ↦ hidx_fin_inj h)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hL_j : L (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) (idx j) (1 : ℝ)) =
            (ContinuousLinearMap.adjoint A y) j := by
          rw [hL_eval (idx j)]
          rw [Finset.sum_eq_single j (fun k _ hkj ↦ ite_eq_right fun h ↦ hkj (Fin.ext (hidx_inj h)))
            (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
          simp
        have hbase : ((idx j : ℝ) + 1) = (2 : ℝ) ^ (j.1 + 1) := by
          have h1 : 1 ≤ 2 ^ (j.1 + 1) := Nat.one_le_pow _ _ (by norm_num)
          have h2 : idx j + 1 = 2 ^ (j.1 + 1) := Nat.sub_add_cancel h1
          have h3 : ((idx j + 1 : ℕ) : ℝ) = ((2 ^ (j.1 + 1) : ℕ) : ℝ) := congrArg Nat.cast h2
          simpa using h3
        rw [hL_j, hbase]
        norm_num [α]
      have hadj_inj : Function.Injective (ContinuousLinearMap.adjoint A).toLinearMap := by
        rw [injective_iff_map_eq_zero]
        intro y hy
        have hy_norm : ‖y‖ ^ 2 = 0 := by
          rw [hvar_eq y]
          exact Finset.sum_eq_zero fun j _ ↦ by
            have hj : (ContinuousLinearMap.adjoint A y) j = 0 := congrArg (fun v ↦ v j) hy
            simp [hj]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy_norm)
      have hadj_surj : Function.Surjective (ContinuousLinearMap.adjoint A).toLinearMap :=
        LinearMap.surjective_of_injective hadj_inj
      let j₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
      obtain ⟨y₀, hy₀⟩ := hadj_surj (EuclideanSpace.single j₀ (1 : ℝ))
      have hy₀_norm_sq : ‖y₀‖ ^ 2 = ((2 : ℝ) ^ (2 * d))⁻¹ ^ 2 := by
        rw [hvar_eq y₀]
        have hterm : ∀ j : Fin d,
            ((ContinuousLinearMap.adjoint A y₀) j) ^ 2 * ((2 : ℝ) ^ (j.1 + 1)) ^ (-4 : ℝ) =
              if j = j₀ then ((2 : ℝ) ^ (j.1 + 1)) ^ (-4 : ℝ) else 0 := fun j ↦ by
          have hc : ContinuousLinearMap.adjoint A y₀ j = if j = j₀ then 1 else 0 := by
            have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hy₀
            simpa [PiLp.single_apply, eq_comm] using this
          rw [hc]
          split_ifs <;> simp
        simp_rw [hterm]
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j₀)]
        have hj₀_eq : j₀.1 + 1 = d := Nat.sub_add_cancel hd
        rw [hj₀_eq, show (-4 : ℝ) = -2 * 2 by norm_num, Real.rpow_mul (by positivity),
          Real.rpow_neg (by positivity)]
        simp_rw [Real.rpow_two]
        congr 2
        rw [← pow_mul, mul_comm]
      have hy₀_norm : ‖y₀‖ = ((2 : ℝ) ^ (2 * d))⁻¹ := by
        have h1 : ‖y₀‖ ^ 2 = (((2 : ℝ) ^ (2 * d))⁻¹) ^ 2 := hy₀_norm_sq
        nlinarith [norm_nonneg y₀, show (0 : ℝ) ≤ ((2 : ℝ) ^ (2 * d))⁻¹ by positivity]
      have h_single_norm : ‖EuclideanSpace.single j₀ (1 : ℝ)‖ = 1 := by
        simp [PiLp.norm_single]
      have h_norm_A : (2 : ℝ) ^ (2 * d) ≤ ‖A‖ := by
        have h1 : 1 ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖y₀‖ := by
          calc
            (1 : ℝ) = ‖EuclideanSpace.single j₀ (1 : ℝ)‖ := h_single_norm.symm
            _ = ‖ContinuousLinearMap.adjoint A y₀‖ := by rw [← hy₀]; rfl
            _ ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖y₀‖ :=
                (ContinuousLinearMap.adjoint A).le_opNorm y₀
        rw [ContinuousLinearMap.adjoint.norm_map, hy₀_norm] at h1
        have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := by positivity
        calc
          (2 : ℝ) ^ (2 * d) = 1 * (2 : ℝ) ^ (2 * d) := (one_mul _).symm
          _ ≤ (‖A‖ * ((2 : ℝ) ^ (2 * d))⁻¹) * (2 : ℝ) ^ (2 * d) :=
              mul_le_mul_of_nonneg_right h1 h2d_pos.le
          _ = ‖A‖ := by field_simp [h2d_pos.ne']
      have h_norm_comp : (2 : ℝ) ^ (2 * d) ≤ ‖A.comp ΦStar‖ := by
        have hφ_norm : ‖φ j₀‖ = 1 := by
          rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
        have hΦ_φ : ΦStar (φ j₀) = EuclideanSpace.single j₀ (1 : ℝ) := by
          ext j
          change (lp.single (E := fun _ : ℕ ↦ ℝ) (2 : ℝ≥0∞) (2 ^ (j₀.1 + 1) - 1) (1 : ℝ))
              (2 ^ (j.1 + 1) - 1) =
            EuclideanSpace.single j₀ (1 : ℝ) j
          by_cases hj : j = j₀
          · subst hj; simp [lp.single_apply]
          · have hne : 2 ^ (j.1 + 1) - 1 ≠ 2 ^ (j₀.1 + 1) - 1 :=
              fun h ↦ hj (Fin.ext (hidx_inj h))
            simp [lp.single_apply, hne, hj]
        have h1 : 1 = ⟪y₀, (A.comp ΦStar) (φ j₀)⟫ := by
          rw [ContinuousLinearMap.comp_apply, hΦ_φ, ← ContinuousLinearMap.adjoint_inner_left,
            show ContinuousLinearMap.adjoint A y₀ = EuclideanSpace.single j₀ (1 : ℝ) from hy₀,
            PiLp.inner_apply, Finset.sum_eq_single j₀
              (fun j _ hj ↦ by simp [hj])
              (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
          simp
        have hcs : 1 ≤ ‖y₀‖ * ‖A.comp ΦStar‖ := by
          calc
            (1 : ℝ) = |⟪y₀, (A.comp ΦStar) (φ j₀)⟫| := by rw [← h1, abs_one]
            _ ≤ ‖y₀‖ * ‖(A.comp ΦStar) (φ j₀)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖y₀‖ * (‖A.comp ΦStar‖ * ‖φ j₀‖) :=
                mul_le_mul_of_nonneg_left ((A.comp ΦStar).le_opNorm _) (norm_nonneg _)
            _ = ‖y₀‖ * ‖A.comp ΦStar‖ := by rw [hφ_norm, mul_one]
        rw [hy₀_norm] at hcs
        have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := by positivity
        calc
          (2 : ℝ) ^ (2 * d) = 1 * (2 : ℝ) ^ (2 * d) := (one_mul _).symm
          _ ≤ (((2 : ℝ) ^ (2 * d))⁻¹ * ‖A.comp ΦStar‖) * (2 : ℝ) ^ (2 * d) :=
              mul_le_mul_of_nonneg_right hcs h2d_pos.le
          _ = ‖A.comp ΦStar‖ := by field_simp [h2d_pos.ne']
      exact ⟨h_norm_A, h_norm_comp⟩
  refine ⟨hmain, ?_⟩
  rintro ⟨C, K, hC_pos, hbd⟩
  have htend : Tendsto (fun d : ℕ ↦ ((d : ℝ) ^ K : ℝ) / (2 : ℝ) ^ (2 * d)) atTop (𝓝 0) := by
    have heq : (fun d : ℕ ↦ ((d : ℝ) ^ K : ℝ) / (2 : ℝ) ^ (2 * d)) =
        fun d : ℕ ↦ (d : ℝ) ^ K * ((1 / 4 : ℝ)) ^ d := by
      ext d
      rw [pow_mul, show ((2 : ℝ) ^ 2) = 4 by norm_num, div_eq_mul_inv, ← inv_pow, one_div]
    rw [heq]
    exact tendsto_pow_const_mul_const_pow_of_abs_lt_one K (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htend) (C⁻¹ / 2) (by positivity))
  let d : ℕ := max 1 N
  have hd1 : 1 ≤ d := le_max_left _ _
  obtain ⟨A, hpush, hle⟩ := hbd d hd1
  have hge := (hmain d).2 hd1 A hpush |>.2
  have hlt := hN d (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := by positivity
  have hC_lt : C * (d : ℝ) ^ K < (2 : ℝ) ^ (2 * d) := by
    have h1 := (div_lt_iff₀ h2d_pos).mp hlt
    nlinarith [mul_inv_cancel₀ hC_pos.ne']
  linarith [hge.trans hle]

end Papers.arxiv_2405_15992

end
