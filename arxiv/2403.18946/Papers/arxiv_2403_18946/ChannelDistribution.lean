module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunmei Xu, Shengheng Liu, Yongming Huang,
   Bjorn Ottersten, Dusit Niyato, "Random Aggregate Beamforming for Over-the-Air Federated
   Learning in Large-Scale Networks", arXiv:2403.18946 (v1), https://arxiv.org/abs/2403.18946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2403_18946.SystemModel
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Complex Gaussian Channels, Uniform Sphere Beamforming, Rayleigh and Inverse-Gain Laws

Probabilistic channel model and scalar distribution derivations for `arXiv:2403.18946v1`
(Sections II, IV.A, IV.B, and IV.C), proved under standard Lean axioms.

## Main declarations

- **Real-complex Euclidean bridge and complex Gaussian channels**:
  `complexRealIsometry`, `complexGaussianEuclideanMeasure`, `whiteNoise_covariance_and_memLp`,
  `aircomp_mse_decomposition_complexGaussian`.
- **Uniform complex-sphere measure and Gaussian direction sampling (§IV.A)**:
  `uniformComplexSphereMeasure`, `support_uniformComplexSphereMeasure`, `normalizeToSphere`,
  `hasLaw_normalizeToSphere_complexGaussian`.
- **Matched-filtered channel, Rayleigh, and inverse-gain distributions (§IV.B–C)**:
  `hasLaw_inner_stdComplexGaussian`, `hasLaw_pi_inner_of_indepFun`,
  `iIndepFun_and_hasLaw_inner_of_indepFun`, `iIndepFun_and_hasLaw_inner_fixed`,
  `rayleighChannelLaw`, `rayleighChannelPdf`, `rayleighChannelCdf`,
  `cdf_rayleighChannelLaw_eq`, `hasLaw_norm_stdComplexGaussian_rayleigh`,
  `invChannelLaw`, `invChannelCdf`, `invChannelPdf`, `invChannelQuantile`,
  `cdf_invChannelLaw_eq`, `invChannelLaw_eq_withDensity`, `hasDerivAt_invChannelCdf`,
  `quantile_invChannelLaw_eq`, `invChannelPdf_quantile`, `iIndepFun_and_hasLaw_invChannelPower`,
  `iIndepFun_and_hasLaw_invChannelPower_fixed`.

## Source correspondence

- **Section II (Noise Model)**: additive white complex Gaussian noise
  $\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ linked to
  `aircomp_mse_decomposition_whiteNoise`.
- **Section IV.A (Random Aggregate Beamforming)**: complex unit sphere
  $\mathcal{M} = \{\mathbf{m} \in \mathbb{C}^N : \|\mathbf{m}\| = 1\}$ and uniform generation
  $\mathbf{m} = \mathbf{m}_1 / \|\mathbf{m}_1\|$ from $\mathbf{m}_1 \sim \mathcal{CN}(\mathbf{0},
  \mathbf{I})$.
- **Section IV.B (Distribution of $\|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|$)**: i.i.d.
  $\mathbf{m}^{\mathrm{H}} \mathbf{h}_k \sim \mathcal{CN}(0, 1)$, Rayleigh modulus $Z_k$ with PDF
  $f(z) = 2 z e^{-z^2}$ and CDF $1 - e^{-z^2}$, and exponential power gain $Z_k^2 \sim
  \mathrm{Exp}(1)$.
- **Section IV.C (Inverse Gain $Y_k$)**: CDF $F(y) = e^{-(P y)^{-1}}$, PDF
  $f(y) = (P y^2)^{-1} e^{-(P y)^{-1}}$, quantile $F^{-1}(q) = -(P \ln q)^{-1}$, and
  $f(F^{-1}(q)) = P q (\ln q)^2$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal ComplexOrder InnerProductSpace Matrix MatrixOrder

noncomputable section

namespace Papers.arxiv_2403_18946

/-! ### 1. Real-Complex Euclidean Isometry and Complex Gaussian Channel Vectors -/

/-- Canonical real linear isometry identifying $\mathbb{C}^N$ (equipped with the $\ell^2$ norm)
with $\mathbb{R}^{N + N}$ via real and imaginary coordinate blocks. -/
@[expose]
def complexRealIsometry (N : ℕ) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N ⊕ Fin N) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℂ)).trans
      (complexToRealEuclidean (Fin N)).toLinearEquiv
  norm_map' m := by
    change ‖complexToRealEuclidean (Fin N) m.ofLp‖ = ‖m‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp only [Real.norm_eq_abs, sq_abs, complexToRealEuclidean_apply, Sum.elim_inl,
      Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← pow_two, ← pow_two]

@[simp]
theorem complexRealIsometry_apply (N : ℕ) (m : EuclideanSpace ℂ (Fin N)) (k : Fin N ⊕ Fin N) :
    complexRealIsometry N m k = Sum.elim (fun i ↦ (m i).re) (fun i ↦ (m i).im) k := by
  change complexToRealEuclidean (Fin N) m.ofLp k = _
  rw [complexToRealEuclidean_apply]

@[simp]
theorem complexRealIsometry_symm_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin N ⊕ Fin N))
    (i : Fin N) :
    (complexRealIsometry N).symm x i =
      (x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I := by
  change ((complexToRealEuclidean (Fin N)).symm x) i = _
  exact complexToRealEuclidean_symm_apply (Fin N) x i

theorem continuous_complexRealIsometry (N : ℕ) : Continuous (complexRealIsometry N) :=
  (complexRealIsometry N).continuous

theorem continuous_complexRealIsometry_symm (N : ℕ) :
    Continuous (complexRealIsometry N).symm :=
  (complexRealIsometry N).symm.continuous

/-- Circularly symmetric complex Gaussian law $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ on
`EuclideanSpace ℂ (Fin N)`. -/
@[expose]
def complexGaussianEuclideanMeasure (N : ℕ) (σSq : ℝ) : Measure (EuclideanSpace ℂ (Fin N)) :=
  (properComplexGaussianMeasure (0 : Fin N → ℂ)
    ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).map (WithLp.toLp 2)

theorem complexGaussianEuclideanMeasure_def (N : ℕ) (σSq : ℝ) :
    complexGaussianEuclideanMeasure N σSq =
      (properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).map (WithLp.toLp 2) :=
  rfl

instance isProbabilityMeasure_complexGaussianEuclideanMeasure (N : ℕ) (σSq : ℝ) :
    IsProbabilityMeasure (complexGaussianEuclideanMeasure N σSq) := by
  rw [complexGaussianEuclideanMeasure_def]
  have : AEMeasurable (WithLp.toLp 2 : (Fin N → ℂ) → EuclideanSpace ℂ (Fin N))
      (properComplexGaussianMeasure 0 ((σSq : ℂ) • 1)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℂ)).measurable.aemeasurable
  infer_instance

theorem map_ofLp_complexGaussianEuclideanMeasure (N : ℕ) (σSq : ℝ) :
    (complexGaussianEuclideanMeasure N σSq).map (fun v ↦ v.ofLp) =
      properComplexGaussianMeasure (0 : Fin N → ℂ)
        ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  rw [complexGaussianEuclideanMeasure_def, Measure.map_map]
  · simp [Function.comp_def]
  · exact (PiLp.continuous_ofLp 2 (fun _ : Fin N ↦ ℂ)).measurable
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℂ)).measurable

theorem map_complexRealIsometry_complexGaussianEuclideanMeasure (N : ℕ) (σSq : ℝ) :
    (complexGaussianEuclideanMeasure N σSq).map (complexRealIsometry N) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N))
        ((σSq / 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) := by
  have hcomp : (complexRealIsometry N : EuclideanSpace ℂ (Fin N) → _) =
      (complexToRealEuclidean (Fin N)) ∘ (fun v ↦ v.ofLp) := by
    ext m k; cases k <;> simp
  have hcov : complexGaussianRealCovariance ((σSq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      (σSq / 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.one_apply, eq_comm, div_eq_mul_inv] <;>
      split_ifs <;> simp
  have hzero : complexToRealEuclidean (Fin N) (0 : Fin N → ℂ) = 0 := map_zero _
  rw [hcomp, ← Measure.map_map (complexToRealEuclidean (Fin N)).continuous.measurable
    (PiLp.continuous_ofLp 2 (fun _ : Fin N ↦ ℂ)).measurable,
    map_ofLp_complexGaussianEuclideanMeasure,
    map_complexToRealEuclidean_properComplexGaussianMeasure, hzero, hcov]

/-- Every white complex Gaussian vector `n ~ complexGaussianEuclideanMeasure N σSq` (`0 ≤ σSq`)
has square-integrable zero-mean coordinates satisfying
$\mathbb{E}[\overline{n_i} n_j] = \sigma^2 \delta_{ij}$. -/
theorem whiteNoise_covariance_and_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    {n : Ω → EuclideanSpace ℂ (Fin N)} (hn : HasLaw n (complexGaussianEuclideanMeasure N σSq) P) :
    (∀ i : Fin N, MemLp (fun ω ↦ n ω i) 2 P) ∧
    (∀ i : Fin N, ∫ ω, n ω i ∂P = 0) ∧
    (∀ i j : Fin N,
      ∫ ω, star (n ω i) * n ω j ∂P = if i = j then (σSq : ℂ) else 0) := by
  let X : Ω → EuclideanSpace ℝ (Fin N ⊕ Fin N) := fun ω ↦ complexRealIsometry N (n ω)
  have hX : HasLaw X (multivariateGaussian 0
      ((σSq / 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ))) P := by
    rw [← map_complexRealIsometry_complexGaussianEuclideanMeasure]
    exact (HasLaw.mk (continuous_complexRealIsometry N).measurable.aemeasurable rfl).comp hn
  have hS : ((σSq / 2) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by linarith)
  have hX_gauss : HasGaussianLaw X P := hX.hasGaussianLaw
  have hX_mem : MemLp X 2 P := hX_gauss.memLp_two
  have hcoord_mem (a : Fin N ⊕ Fin N) : MemLp (fun ω ↦ X ω a) 2 P :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp_memLp' hX_mem
  have hcoord_mean (a : Fin N ⊕ Fin N) : ∫ ω, X ω a ∂P = 0 := by
    have heq : (fun ω ↦ X ω a) = (fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦ x a) ∘ X := rfl
    rw [heq, hX.integral_comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) a).aestronglyMeasurable,
      integral_eval_multivariateGaussian]
    rfl
  have hcoord_cov (a b : Fin N ⊕ Fin N) :
      ∫ ω, X ω a * X ω b ∂P = if a = b then σSq / 2 else 0 := by
    have hcov_eq : cov[fun ω ↦ X ω a, fun ω ↦ X ω b; P] =
        ∫ ω, X ω a * X ω b ∂P := by
      rw [covariance_eq_sub (hcoord_mem a) (hcoord_mem b)]
      simp [hcoord_mean]
    rw [← hcov_eq]
    have ha_m : AEMeasurable (fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦ x a)
        (multivariateGaussian 0 ((σSq / 2) • 1)) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) a).measurable.aemeasurable
    have hb_m : AEMeasurable (fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦ x b)
        (multivariateGaussian 0 ((σSq / 2) • 1)) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) b).measurable.aemeasurable
    have hc := hX.covariance_comp ha_m hb_m
    change cov[(fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦ x a) ∘ X,
      (fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦ x b) ∘ X; P] = _
    rw [hc]
    simpa [Matrix.one_apply] using covariance_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N))) hS a b
  have hdecomp (ω : Ω) (i : Fin N) :
      n ω i = ((X ω (Sum.inl i) : ℝ) : ℂ) + ((X ω (Sum.inr i) : ℝ) : ℂ) * Complex.I := by
    have hsymm := congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ v i)
      ((complexRealIsometry N).symm_apply_apply (n ω))
    rw [complexRealIsometry_symm_apply] at hsymm
    exact hsymm.symm
  have hn_mem : ∀ i : Fin N, MemLp (fun ω ↦ n ω i) 2 P := by
    intro i
    have hre : MemLp (fun ω ↦ ((X ω (Sum.inl i) : ℝ) : ℂ)) 2 P :=
      Complex.ofRealCLM.comp_memLp' (hcoord_mem (Sum.inl i))
    have him : MemLp (fun ω ↦ ((X ω (Sum.inr i) : ℝ) : ℂ) * Complex.I) 2 P :=
      (Complex.ofRealCLM.comp_memLp' (hcoord_mem (Sum.inr i))).mul_const Complex.I
    have heq : (fun ω ↦ n ω i) =
        fun ω ↦ ((X ω (Sum.inl i) : ℝ) : ℂ) + ((X ω (Sum.inr i) : ℝ) : ℂ) * Complex.I :=
      funext fun ω ↦ hdecomp ω i
    rw [heq]
    exact hre.add him
  have hn_mean : ∀ i : Fin N, ∫ ω, n ω i ∂P = 0 := by
    intro i
    have hi1 : Integrable (fun ω ↦ ((X ω (Sum.inl i) : ℝ) : ℂ)) P :=
      (Complex.ofRealCLM.comp_memLp' (hcoord_mem (Sum.inl i))).integrable one_le_two
    have hi2 : Integrable (fun ω ↦ ((X ω (Sum.inr i) : ℝ) : ℂ) * Complex.I) P :=
      ((Complex.ofRealCLM.comp_memLp' (hcoord_mem (Sum.inr i))).mul_const Complex.I).integrable
        one_le_two
    have hc1 : ∫ ω, ((X ω (Sum.inl i) : ℝ) : ℂ) ∂P = 0 := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        ((hcoord_mem (Sum.inl i)).integrable one_le_two)
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcomm, hcoord_mean, Complex.ofReal_zero]
    have hc2 : ∫ ω, ((X ω (Sum.inr i) : ℝ) : ℂ) ∂P = 0 := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        ((hcoord_mem (Sum.inr i)).integrable one_le_two)
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcomm, hcoord_mean, Complex.ofReal_zero]
    have heq : (fun ω ↦ n ω i) =
        fun ω ↦ ((X ω (Sum.inl i) : ℝ) : ℂ) + ((X ω (Sum.inr i) : ℝ) : ℂ) * Complex.I :=
      funext fun ω ↦ hdecomp ω i
    rw [heq, integral_add hi1 hi2, integral_mul_const, hc1, hc2, zero_mul, add_zero]
  refine ⟨hn_mem, hn_mean, fun i j ↦ ?_⟩
  have hprod_eq : (fun ω ↦ star (n ω i) * n ω j) = fun ω ↦
      ((X ω (Sum.inl i) * X ω (Sum.inl j) + X ω (Sum.inr i) * X ω (Sum.inr j) : ℝ) : ℂ) +
      ((X ω (Sum.inl i) * X ω (Sum.inr j) - X ω (Sum.inr i) * X ω (Sum.inl j) : ℝ) : ℂ) *
        Complex.I := by
    ext ω
    apply Complex.ext
    · simp [X, Complex.mul_re]
    · simp [X, Complex.mul_im]; ring
  have hint_prod (a b : Fin N ⊕ Fin N) : Integrable (fun ω ↦ X ω a * X ω b) P :=
    (hcoord_mem a).integrable_mul (hcoord_mem b)
  have hint_re0 : Integrable (fun ω ↦
      X ω (Sum.inl i) * X ω (Sum.inl j) + X ω (Sum.inr i) * X ω (Sum.inr j)) P :=
    (hint_prod _ _).add (hint_prod _ _)
  have hint_im0 : Integrable (fun ω ↦
      X ω (Sum.inl i) * X ω (Sum.inr j) - X ω (Sum.inr i) * X ω (Sum.inl j)) P :=
    (hint_prod _ _).sub (hint_prod _ _)
  have hint_re : Integrable (fun ω ↦ ((X ω (Sum.inl i) * X ω (Sum.inl j) +
      X ω (Sum.inr i) * X ω (Sum.inr j) : ℝ) : ℂ)) P :=
    Complex.ofRealCLM.integrable_comp hint_re0
  have hint_im : Integrable (fun ω ↦ ((X ω (Sum.inl i) * X ω (Sum.inr j) -
      X ω (Sum.inr i) * X ω (Sum.inl j) : ℝ) : ℂ) * Complex.I) P :=
    (Complex.ofRealCLM.integrable_comp hint_im0).mul_const Complex.I
  have hcomm_re := Complex.ofRealCLM.integral_comp_comm hint_re0
  have hcomm_im := Complex.ofRealCLM.integral_comp_comm hint_im0
  simp only [Complex.ofRealCLM_apply] at hcomm_re hcomm_im
  change ∫ ω, star (n ω i) * n ω j ∂P = _
  rw [hprod_eq, integral_add hint_re hint_im, integral_mul_const, hcomm_re, hcomm_im,
    integral_add (hint_prod _ _) (hint_prod _ _), integral_sub (hint_prod _ _) (hint_prod _ _),
    hcoord_cov (Sum.inl i) (Sum.inl j), hcoord_cov (Sum.inr i) (Sum.inr j),
    hcoord_cov (Sum.inl i) (Sum.inr j), hcoord_cov (Sum.inr i) (Sum.inl j)]
  simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, sub_zero, Complex.ofReal_zero,
    zero_mul, add_zero]
  split_ifs with hij
  · simp [add_halves]
  · simp

/-- MSE decomposition for `aircompError` with complex Gaussian white noise
$\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$ independent of the transmit
symbols `s k`. -/
theorem aircomp_mse_decomposition_complexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η σSq : ℝ)
    (b : Fin K → ℂ) (sel : Finset (Fin K)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → Ω → ℂ) (n : Ω → EuclideanSpace ℂ (Fin N)) (hη : 0 ≤ η) (hσ : 0 ≤ σSq)
    (hn : HasLaw n (complexGaussianEuclideanMeasure N σSq) P)
    (hs_mem : ∀ k ∈ sel, MemLp (s k) 2 P)
    (hs_var : ∀ k ∈ sel, ∫ ω, ‖s k ω‖ ^ 2 ∂P = 1)
    (hs_uncorr : ∀ j ∈ sel, ∀ k ∈ sel, j ≠ k → ∫ ω, star (s j ω) * s k ω ∂P = 0)
    (hsn_indep : ∀ k ∈ sel, IndepFun (s k) n P) :
    ∫ ω, ‖aircompError m η b sel h (fun k ↦ s k ω) (n ω)‖ ^ 2 ∂P =
      (∑ k ∈ sel, ‖aircompFadingResidual m η b h k‖ ^ 2) + η * ‖m‖ ^ 2 * σSq := by
  obtain ⟨hn_mem, hn_mean, hn_cov⟩ := whiteNoise_covariance_and_memLp hσ hn
  refine aircomp_mse_decomposition_whiteNoise m η σSq b sel h s n hη hs_mem hn_mem
    hs_var hs_uncorr (fun k hk i ↦ ?_) hn_cov
  have hind_coord : IndepFun (fun ω ↦ star (s k ω)) (fun ω ↦ n ω i) P :=
    (hsn_indep k hk).comp continuous_star.measurable
      (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.measurable
  have h1 : Integrable (fun ω ↦ star (s k ω)) P :=
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hs_mem k hk)).integrable one_le_two
  have h2 : Integrable (fun ω ↦ n ω i) P := (hn_mem i).integrable one_le_two
  rw [hind_coord.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable,
    hn_mean i, mul_zero]

/-! ### 2. Uniform Complex-Sphere Measure and Normalized Gaussian Sampling -/

/-- Homeomorphism identifying the real unit sphere in $\mathbb{R}^{N + N}$ with the complex unit
sphere in $\mathbb{C}^N$. -/
@[expose]
def sphereRealComplexEquiv (N : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N)) 1 ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 where
  toFun x := ⟨(complexRealIsometry N).symm x.1, by simp⟩
  invFun y := ⟨complexRealIsometry N y.1, by simp⟩
  left_inv x := Subtype.ext ((complexRealIsometry N).apply_symm_apply x.1)
  right_inv y := Subtype.ext ((complexRealIsometry N).symm_apply_apply y.1)
  continuous_toFun :=
    ((complexRealIsometry N).symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((complexRealIsometry N).continuous.comp continuous_subtype_val).subtype_mk _

/-- Uniform probability measure on the complex unit sphere
$\mathcal{M} = \{\mathbf{m} \in \mathbb{C}^N : \|\mathbf{m}\| = 1\}$, defined as the pushforward of
`uniformSphereMeasure (EuclideanSpace ℝ (Fin N ⊕ Fin N))` under `sphereRealComplexEquiv`. -/
@[expose]
def uniformComplexSphereMeasure (N : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin N ⊕ Fin N))).map (sphereRealComplexEquiv N)

theorem uniformComplexSphereMeasure_def (N : ℕ) :
    uniformComplexSphereMeasure N =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin N ⊕ Fin N))).map (sphereRealComplexEquiv N) :=
  rfl

instance isProbabilityMeasure_uniformComplexSphereMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (uniformComplexSphereMeasure N) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N ⊕ Fin N)) :=
    inferInstance
  rw [uniformComplexSphereMeasure_def]
  have : AEMeasurable (sphereRealComplexEquiv N)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin N ⊕ Fin N))) :=
    (sphereRealComplexEquiv N).continuous.measurable.aemeasurable
  infer_instance

@[simp]
theorem support_uniformComplexSphereMeasure (N : ℕ) :
    (uniformComplexSphereMeasure N).support = Set.univ := by
  have hsupp : (uniformSphereMeasure (EuclideanSpace ℝ (Fin N ⊕ Fin N))).support = Set.univ :=
    support_uniformSphereMeasure
  rw [uniformComplexSphereMeasure_def,
    Measure.support_map_homeomorph (uniformSphereMeasure _) (sphereRealComplexEquiv N),
    hsupp]
  exact Set.image_univ.trans (sphereRealComplexEquiv N).surjective.range_eq

/-- Normalization of $\mathbf{m}_1 \in \mathbb{C}^N$ to the complex unit sphere, mapping `0` to
the fallback unit vector `e`. -/
@[expose]
def normalizeToSphere (N : ℕ) (e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
    (m₁ : EuclideanSpace ℂ (Fin N)) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 :=
  if h : m₁ = 0 then e
  else ⟨((‖m₁‖⁻¹ : ℝ) : ℂ) • m₁, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m₁)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem normalizeToSphere_def (N : ℕ) (e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
    (m₁ : EuclideanSpace ℂ (Fin N)) :
    (normalizeToSphere N e m₁ : EuclideanSpace ℂ (Fin N)) =
      if m₁ = 0 then e.1 else ((‖m₁‖⁻¹ : ℝ) : ℂ) • m₁ := by
  rw [normalizeToSphere]
  split_ifs <;> rfl

theorem normalizeToSphere_of_ne_zero (N : ℕ)
    (e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) {m₁ : EuclideanSpace ℂ (Fin N)}
    (hm₁ : m₁ ≠ 0) :
    (normalizeToSphere N e m₁ : EuclideanSpace ℂ (Fin N)) = ((‖m₁‖⁻¹ : ℝ) : ℂ) • m₁ := by
  rw [normalizeToSphere_def, ite_eq_right hm₁]

private lemma normalizeToSphere_eq_sphereDirection (N : ℕ)
    (e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    normalizeToSphere N e =
      sphereRealComplexEquiv N ∘
        sphereDirection ((sphereRealComplexEquiv N).symm e) ∘ complexRealIsometry N := by
  ext1 m₁
  apply Subtype.ext
  by_cases hm : m₁ = 0
  · have h0 : complexRealIsometry N m₁ = 0 := by rw [hm]; exact map_zero _
    simp [normalizeToSphere_def, hm, sphereRealComplexEquiv, sphereDirection_zero]
  · have h0 : complexRealIsometry N m₁ ≠ 0 :=
      fun hz ↦ hm ((complexRealIsometry N).injective (hz.trans (map_zero _).symm))
    rw [normalizeToSphere_of_ne_zero N e hm, Function.comp_apply, Function.comp_apply]
    change _ = (complexRealIsometry N).symm
      ((sphereDirection ((sphereRealComplexEquiv N).symm e) (complexRealIsometry N m₁) :
        EuclideanSpace ℝ (Fin N ⊕ Fin N)))
    rw [coe_sphereDirection_of_ne_zero (e := (sphereRealComplexEquiv N).symm e) h0,
      NormedSpace.normalize, LinearIsometryEquiv.norm_map,
      show ((‖m₁‖⁻¹ : ℝ) : ℂ) • m₁ = (‖m₁‖⁻¹ : ℝ) • m₁ from Complex.coe_smul _ _,
      ← (complexRealIsometry N).symm_apply_apply m₁,
      ← map_smul (complexRealIsometry N).symm]
    simp

@[fun_prop]
theorem measurable_normalizeToSphere (N : ℕ)
    (e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    Measurable (normalizeToSphere N e) := by
  rw [normalizeToSphere_eq_sphereDirection]
  exact (sphereRealComplexEquiv N).continuous.measurable.comp
    ((measurable_sphereDirection ((sphereRealComplexEquiv N).symm e)).comp
      (continuous_complexRealIsometry N).measurable)

private lemma map_inv_sqrt_two_stdGaussian (N : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin N))).map (fun x ↦ (Real.sqrt 2)⁻¹ • x) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N))
        ((1 / 2 : ℝ) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) := by
  have hmap := map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N)) Matrix.PosSemidef.one 0 (Real.sqrt 2)⁻¹
  have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  rw [multivariateGaussian_zero_one] at hmap
  simpa [hsq] using hmap

/-- Normalizing a complex Gaussian vector $\mathbf{m}_1 \sim \mathcal{CN}(\mathbf{0}, \mathbf{I})$
produces a uniformly distributed unit vector on the complex unit sphere $\mathcal{M}$. -/
theorem hasLaw_normalizeToSphere_complexGaussian {N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m₁ : Ω → EuclideanSpace ℂ (Fin N)}
    (hm₁ : HasLaw m₁ (complexGaussianEuclideanMeasure N 1) P)
    (e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    HasLaw (fun ω ↦ normalizeToSphere N e (m₁ ω)) (uniformComplexSphereMeasure N) P := by
  have hX : HasLaw (fun ω ↦ complexRealIsometry N (m₁ ω))
      (multivariateGaussian 0 ((1 / 2 : ℝ) • 1)) P := by
    rw [← map_complexRealIsometry_complexGaussianEuclideanMeasure N 1]
    exact (HasLaw.mk (continuous_complexRealIsometry N).measurable.aemeasurable rfl).comp hm₁
  have hscale_law : HasLaw (fun ω ↦ Real.sqrt 2 • complexRealIsometry N (m₁ ω))
      (stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin N))) P := by
    have hsm : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N))
        ((1 / 2 : ℝ) • 1)).map (fun x ↦ Real.sqrt 2 • x) =
        stdGaussian (EuclideanSpace ℝ (Fin N ⊕ Fin N)) := by
      rw [← map_inv_sqrt_two_stdGaussian N, Measure.map_map (by fun_prop) (by fun_prop)]
      have hid : ((fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦ Real.sqrt 2 • x) ∘
          fun x ↦ (Real.sqrt 2)⁻¹ • x) = id := by
        ext x i
        simp [smul_smul, Real.sqrt_ne_zero'.mpr zero_lt_two]
      rw [hid, Measure.map_id]
    rw [← hsm]
    exact (HasLaw.mk (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin N ⊕ Fin N) ↦
      Real.sqrt 2 • x).aemeasurable rfl).comp hX
  have hdir_eq : (fun ω ↦ sphereDirection ((sphereRealComplexEquiv N).symm e)
      (complexRealIsometry N (m₁ ω))) =
      fun ω ↦ sphereDirection ((sphereRealComplexEquiv N).symm e)
        (Real.sqrt 2 • complexRealIsometry N (m₁ ω)) := by
    ext1 ω
    apply Subtype.ext
    by_cases h0 : complexRealIsometry N (m₁ ω) = 0
    · simp [h0, smul_zero, sphereDirection_zero]
    · have h0' : Real.sqrt 2 • complexRealIsometry N (m₁ ω) ≠ 0 :=
        smul_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two) h0
      rw [coe_sphereDirection_of_ne_zero (e := (sphereRealComplexEquiv N).symm e) h0,
        coe_sphereDirection_of_ne_zero (e := (sphereRealComplexEquiv N).symm e) h0',
        NormedSpace.normalize_smul, sign_pos (Real.sqrt_pos.mpr zero_lt_two)]
      simp
  have hdir : HasLaw (fun ω ↦ sphereDirection ((sphereRealComplexEquiv N).symm e)
      (complexRealIsometry N (m₁ ω)))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin N ⊕ Fin N))) P := by
    rw [hdir_eq]
    exact hscale_law.sphereDirection_stdGaussian ((sphereRealComplexEquiv N).symm e)
  have hmap_eq : (fun ω ↦ normalizeToSphere N e (m₁ ω)) =
      (sphereRealComplexEquiv N) ∘
        (fun ω ↦ sphereDirection ((sphereRealComplexEquiv N).symm e)
          (complexRealIsometry N (m₁ ω))) := by
    ext1 ω; exact congrArg (· (m₁ ω)) (normalizeToSphere_eq_sphereDirection N e)
  rw [hmap_eq, uniformComplexSphereMeasure_def]
  exact (HasLaw.mk (sphereRealComplexEquiv N).continuous.measurable.aemeasurable rfl).comp hdir

/-- Under `complexGaussianEuclideanMeasure N 1` (`1 ≤ N`), `m₁ = 0` has probability zero. -/
theorem ae_ne_zero_complexGaussianEuclideanMeasure {N : ℕ} [NeZero N] :
    ∀ᵐ m₁ ∂complexGaussianEuclideanMeasure N 1, m₁ ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin N ⊕ Fin N)
  have hpre : ((complexRealIsometry N) ⁻¹' {(0 : E)}) = {(0 : EuclideanSpace ℂ (Fin N))} := by
    ext m; simp [Set.mem_preimage, Set.mem_singleton_iff]
  have hstd_null : stdGaussian E {0} = 0 := by
    have hproj : (id : E → E) ⁻¹' {(0 : E)} ⊆
        (fun x : E ↦ x (Sum.inl (0 : Fin N))) ⁻¹' {0} := fun x hx ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, id_eq] at hx ⊢
      rw [hx]; rfl
    refine measure_mono_null hproj ?_
    have hm_proj : Measurable (fun x : E ↦ x (Sum.inl (0 : Fin N))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 0)).continuous.measurable
    rw [← Measure.map_apply hm_proj (measurableSet_singleton 0)]
    have hcoord : (stdGaussian E).map (fun x : E ↦ x (Sum.inl (0 : Fin N))) =
        gaussianReal 0 1 := by
      rw [← multivariateGaussian_zero_one]
      simpa [Matrix.one_apply] using
        (measurePreserving_eval_multivariateGaussian (μ := (0 : E)) Matrix.PosSemidef.one
          (i := Sum.inl (0 : Fin N))).map_eq
    rw [hcoord]
    simp [gaussianReal_apply]
  have hmult : complexGaussianEuclideanMeasure N 1 {0} = 0 := by
    rw [← hpre, ← Measure.map_apply (continuous_complexRealIsometry N).measurable
      (measurableSet_singleton 0), map_complexRealIsometry_complexGaussianEuclideanMeasure,
      ← map_inv_sqrt_two_stdGaussian N,
      Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    have hpre0 : (fun x : E ↦ (Real.sqrt 2)⁻¹ • x) ⁻¹' {0} = {0} := by
      ext x; simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
    rw [hpre0]
    exact hstd_null
  exact ae_iff.mpr (by simpa [Set.compl_def] using hmult)

/-! ### 3. Distribution of Matched-Filtered Channel, Rayleigh Modulus, and Inverse Gain -/

/-- For a fixed unit-norm beamforming vector `m` and $\mathbf{h} \sim \mathcal{CN}(\mathbf{0},
\mathbf{I})$, the complex inner product $\mathbf{m}^{\mathrm{H}} \mathbf{h}$ is distributed as
$\mathcal{CN}(0, 1)$. -/
theorem hasLaw_inner_stdComplexGaussian {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Ω → EuclideanSpace ℂ (Fin N)} (hh : HasLaw h (complexGaussianEuclideanMeasure N 1) P) :
    HasLaw (fun ω ↦ inner ℂ m (h ω)) stdComplexGaussianMeasure P := by
  have hh_ofLp : HasLaw (fun ω ↦ (h ω).ofLp)
      (properComplexGaussianMeasure (0 : Fin N → ℂ) 1) P := by
    have h1 : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by simp
    rw [← h1, ← map_ofLp_complexGaussianEuclideanMeasure N 1]
    exact (HasLaw.mk (PiLp.continuous_ofLp 2 (fun _ : Fin N ↦ ℂ)).measurable.aemeasurable rfl).comp
      hh
  let L : Matrix (Fin 1) (Fin N) ℂ := Matrix.of fun _ i ↦ star (m i)
  have hL_apply : ∀ ω, (L *ᵥ (h ω).ofLp) 0 = inner ℂ m (h ω) := by
    intro ω
    rw [← channelInner_def, channelInner_eq_sum]
    simp [L, Matrix.mulVec, dotProduct]
  have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp only [Matrix.mul_one, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      L, Matrix.of_apply, Complex.star_def, starRingEnd_self_apply]
    have hsum : (∑ i : Fin N, (starRingEnd ℂ) (m i) * m i) =
        ((∑ i : Fin N, ‖m i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.conj_mul']
      norm_cast
    rw [hsum, ← EuclideanSpace.norm_sq_eq, hm, one_pow, Complex.ofReal_one]
  have haff := hh_ofLp.affine_properComplexGaussianMeasure Matrix.PosSemidef.one L 0
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  have heq : (fun ω ↦ inner ℂ m (h ω)) =
      (fun w : Fin 1 → ℂ ↦ w 0) ∘ fun ω ↦ L *ᵥ (h ω).ofLp + 0 :=
    funext fun ω ↦ by simpa using (hL_apply ω).symm
  rw [heq, stdComplexGaussianMeasure_def]
  exact (HasLaw.mk (measurable_pi_apply 0).aemeasurable rfl).comp haff

/-- If `m` is an independent random unit vector (`‖m ω‖ = 1` a.e.) and the channels
`h 0, …, h (K-1)` are i.i.d. $\mathcal{CN}(\mathbf{0}, \mathbf{I})$, then the matched-filtered
scalars $\mathbf{m}^{\mathrm{H}} \mathbf{h}_k$ have joint law `Measure.pi (fun _ ↦ CN(0, 1))`. -/
theorem hasLaw_pi_inner_of_indepFun {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {m : Ω → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    HasLaw (fun ω (k : Fin K) ↦ inner ℂ (m ω) (h k ω))
      (Measure.pi fun _ : Fin K ↦ stdComplexGaussianMeasure) P := by
  have hh_pi : HasLaw (fun ω k ↦ h k ω)
      (Measure.pi fun _ : Fin K ↦ complexGaussianEuclideanMeasure N 1) P :=
    hindep_h.hasLaw_pi hlaw_h
  have hae_meas : AEMeasurable (fun ω k ↦ inner ℂ (m ω) (h k ω)) P := by
    refine aemeasurable_pi_iff.mpr fun k ↦ ?_
    exact continuous_inner.measurable.comp_aemeasurable (hm_meas.prodMk (hlaw_h k).aemeasurable)
  refine ⟨hae_meas, ?_⟩
  let φ : EuclideanSpace ℂ (Fin N) × (Fin K → EuclideanSpace ℂ (Fin N)) → (Fin K → ℂ) :=
    fun p k ↦ inner ℂ p.1 (p.2 k)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun k ↦
      (continuous_inner : Continuous fun q : EuclideanSpace ℂ (Fin N) ×
        EuclideanSpace ℂ (Fin N) ↦ inner ℂ q.1 q.2).measurable.comp
        (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hprod : HasLaw (fun ω ↦ (m ω, fun k ↦ h k ω))
      ((P.map m).prod (P.map fun ω k ↦ h k ω)) P :=
    ⟨hm_meas.prodMk hh_pi.aemeasurable,
      (indepFun_iff_map_prod_eq_prod_map_map hm_meas hh_pi.aemeasurable).mp hindep_mh⟩
  have hcomp_eq : (fun ω (k : Fin K) ↦ inner ℂ (m ω) (h k ω)) =
      φ ∘ fun ω ↦ (m ω, fun k ↦ h k ω) := rfl
  rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hprod.aemeasurable,
    hprod.map_eq, hh_pi.map_eq]
  ext s hs
  rw [Measure.map_apply hφ_meas hs, Measure.prod_apply (hs.preimage hφ_meas)]
  have hm_norm_map : ∀ᵐ x ∂P.map m, ‖x‖ = 1 :=
    (ae_map_iff hm_meas (measurableSet_eq_fun continuous_norm.measurable measurable_const)).2
      hm_norm
  have hconst : ∀ᵐ x ∂P.map m,
      (Measure.pi fun _ : Fin K ↦ complexGaussianEuclideanMeasure N 1)
        (Prod.mk x ⁻¹' (φ ⁻¹' s)) =
      (Measure.pi fun _ : Fin K ↦ stdComplexGaussianMeasure) s := by
    filter_upwards [hm_norm_map] with x hx
    have hfx : Measurable (fun y : Fin K → EuclideanSpace ℂ (Fin N) ↦ fun k ↦ inner ℂ x (y k)) :=
      measurable_pi_iff.mpr fun k ↦
        (continuous_const.inner continuous_id).measurable.comp (measurable_pi_apply k)
    have hlaw_x : HasLaw (fun (y : Fin K → EuclideanSpace ℂ (Fin N)) k ↦ inner ℂ x (y k))
        (Measure.pi fun _ : Fin K ↦ stdComplexGaussianMeasure)
        (Measure.pi fun _ : Fin K ↦ complexGaussianEuclideanMeasure N 1) := by
      have hind_y : iIndepFun (fun k (y : Fin K → EuclideanSpace ℂ (Fin N)) ↦ y k)
          (Measure.pi fun _ : Fin K ↦ complexGaussianEuclideanMeasure N 1) :=
        iIndepFun_pi fun _ ↦ aemeasurable_id
      have hlaw_y (k : Fin K) : HasLaw (fun y : Fin K → EuclideanSpace ℂ (Fin N) ↦ y k)
          (complexGaussianEuclideanMeasure N 1)
          (Measure.pi fun _ : Fin K ↦ complexGaussianEuclideanMeasure N 1) :=
        (measurePreserving_eval (fun _ : Fin K ↦ complexGaussianEuclideanMeasure N 1) k).hasLaw
      have hind_in : iIndepFun (fun k (y : Fin K → EuclideanSpace ℂ (Fin N)) ↦ inner ℂ x (y k))
          (Measure.pi fun _ : Fin K ↦ complexGaussianEuclideanMeasure N 1) :=
        hind_y.comp (fun _ v ↦ inner ℂ x v)
          fun _ ↦ (continuous_const.inner continuous_id).measurable
      exact hind_in.hasLaw_pi fun k ↦ hasLaw_inner_stdComplexGaussian hx (hlaw_y k)
    change (Measure.pi fun _ : Fin K ↦ complexGaussianEuclideanMeasure N 1)
        ((fun y k ↦ inner ℂ x (y k)) ⁻¹' s) = _
    rw [← Measure.map_apply hfx hs, hlaw_x.map_eq]
  rw [lintegral_congr_ae hconst, lintegral_const]
  have : IsProbabilityMeasure (P.map m) :=
    (Measure.isProbabilityMeasure_map_iff hm_meas).2 inferInstance
  simp

/-- From `HasLaw` on the product law `Measure.pi`, every coordinate inner product is distributed
as `stdComplexGaussianMeasure` and coordinates are jointly independent. -/
theorem iIndepFun_and_hasLaw_inner_of_indepFun {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {m : Ω → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1) (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    iIndepFun (fun k ω ↦ inner ℂ (m ω) (h k ω)) P ∧
      ∀ k : Fin K, HasLaw (fun ω ↦ inner ℂ (m ω) (h k ω)) stdComplexGaussianMeasure P := by
  have hpi := hasLaw_pi_inner_of_indepFun hm_norm hm_meas hindep_h hlaw_h hindep_mh
  have hmarg : ∀ k : Fin K, HasLaw (fun ω ↦ inner ℂ (m ω) (h k ω)) stdComplexGaussianMeasure P :=
    fun k ↦ (HasLaw.mk (measurable_pi_apply k).aemeasurable
      (measurePreserving_eval (fun _ : Fin K ↦ stdComplexGaussianMeasure) k).map_eq).comp hpi
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hpi, hmarg⟩

/-- Fixed unit-beamformer specialization of `iIndepFun_and_hasLaw_inner_of_indepFun`:
for `‖m‖ = 1` and i.i.d. channels $\mathbf{h}_k \sim \mathcal{CN}(\mathbf{0}, \mathbf{I})$,
$\mathbf{m}^{\mathrm{H}} \mathbf{h}_k$ are i.i.d. $\mathcal{CN}(0, 1)$. -/
theorem iIndepFun_and_hasLaw_inner_fixed {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) :
    iIndepFun (fun k ω ↦ inner ℂ m (h k ω)) P ∧
      ∀ k : Fin K, HasLaw (fun ω ↦ inner ℂ m (h k ω)) stdComplexGaussianMeasure P :=
  ⟨hindep_h.comp (fun _ v ↦ inner ℂ m v) fun _ ↦ (continuous_const.inner continuous_id).measurable,
    fun k ↦ hasLaw_inner_stdComplexGaussian hm (hlaw_h k)⟩

/-! ### 4. Rayleigh Channel Modulus $Z_k = \|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|$ -/

/-- Rayleigh law of $Z_k = \|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|$ for
$\mathbf{m}^{\mathrm{H}} \mathbf{h}_k \sim \mathcal{CN}(0, 1)$, realized as
`chiMeasure 2 (Real.sqrt (1 / 2))`. -/
@[expose]
def rayleighChannelLaw : Measure ℝ := chiMeasure 2 (Real.sqrt (1 / 2))

theorem rayleighChannelLaw_def :
    rayleighChannelLaw = chiMeasure 2 (Real.sqrt (1 / 2)) := rfl

instance isProbabilityMeasure_rayleighChannelLaw : IsProbabilityMeasure rayleighChannelLaw := by
  rw [rayleighChannelLaw_def]
  exact isProbabilityMeasure_chiMeasure zero_le_two (Real.sqrt_pos.mpr one_half_pos)

/-- Explicit Rayleigh probability density function $f(z) = 2 z e^{-z^2}$ on $[0, \infty)$. -/
@[expose]
def rayleighChannelPdf (z : ℝ) : ℝ := if 0 ≤ z then 2 * z * Real.exp (-z ^ 2) else 0

@[simp]
theorem rayleighChannelPdf_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    rayleighChannelPdf z = 2 * z * Real.exp (-z ^ 2) := ite_eq_left hz

@[simp]
theorem rayleighChannelPdf_of_neg {z : ℝ} (hz : z < 0) : rayleighChannelPdf z = 0 :=
  ite_eq_right (not_le_of_gt hz)

/-- Explicit Rayleigh cumulative distribution function $F(z) = 1 - e^{-z^2}$ on $[0, \infty)$. -/
@[expose]
def rayleighChannelCdf (z : ℝ) : ℝ := if 0 ≤ z then 1 - Real.exp (-z ^ 2) else 0

@[simp]
theorem rayleighChannelCdf_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    rayleighChannelCdf z = 1 - Real.exp (-z ^ 2) := ite_eq_left hz

@[simp]
theorem rayleighChannelCdf_of_neg {z : ℝ} (hz : z < 0) : rayleighChannelCdf z = 0 :=
  ite_eq_right (not_le_of_gt hz)

private lemma rayleigh_density_eq (z : ℝ) :
    chiPDF 2 (Real.sqrt (1 / 2)) z = ENNReal.ofReal (rayleighChannelPdf z) := by
  by_cases hz : 0 < z
  · have hs : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr one_half_pos
    rw [chiPDF_of_pos two_pos hs hz, rayleighChannelPdf_of_nonneg hz.le]
    have hpow2 : (2 : ℝ) ^ (1 - (2 : ℝ) / 2) = 1 := by norm_num
    have hpow1 : (z / Real.sqrt (1 / 2)) ^ ((2 : ℝ) - 1) = z / Real.sqrt (1 / 2) := by norm_num
    have hsq : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt one_half_pos.le
    have harg : -((z / Real.sqrt (1 / 2)) ^ 2) / 2 = -z ^ 2 := by
      rw [div_pow, hsq]; ring
    have hcoeff : 1 / Real.Gamma ((2 : ℝ) / 2) * (z / Real.sqrt (1 / 2)) / Real.sqrt (1 / 2) =
        2 * z := by
      have hg : Real.Gamma ((2 : ℝ) / 2) = 1 := by norm_num
      rw [hg, one_div_one, one_mul, div_div, ← pow_two, hsq]
      ring
    have hcalc : (2 : ℝ) ^ (1 - (2 : ℝ) / 2) / Real.Gamma ((2 : ℝ) / 2) *
        (z / Real.sqrt (1 / 2)) ^ ((2 : ℝ) - 1) *
        Real.exp (-((z / Real.sqrt (1 / 2)) ^ 2) / 2) / Real.sqrt (1 / 2) =
        2 * z * Real.exp (-z ^ 2) := by
      rw [hpow2, hpow1, harg]
      calc (1 / Real.Gamma (2 / 2) * (z / Real.sqrt (1 / 2)) * Real.exp (-z ^ 2)) /
            Real.sqrt (1 / 2)
          = (1 / Real.Gamma (2 / 2) * (z / Real.sqrt (1 / 2)) / Real.sqrt (1 / 2)) *
            Real.exp (-z ^ 2) := by ring
        _ = 2 * z * Real.exp (-z ^ 2) := by rw [hcoeff]
    rw [hcalc]
  · have hnot : ¬ (0 < (2 : ℝ) ∧ 0 < Real.sqrt (1 / 2) ∧ 0 < z) := fun ⟨_, _, h⟩ ↦ hz h
    rw [chiPDF_of_not_pos hnot]
    rcases eq_or_lt_of_le (not_lt.mp hz) with rfl | hz_neg
    · simp [rayleighChannelPdf]
    · simp [rayleighChannelPdf_of_neg hz_neg]

/-- `rayleighChannelLaw` has Lebesgue density `rayleighChannelPdf z = 2 z e^{-z^2}`. -/
theorem rayleighChannelLaw_eq_withDensity :
    rayleighChannelLaw = volume.withDensity (fun z ↦ ENNReal.ofReal (rayleighChannelPdf z)) := by
  rw [rayleighChannelLaw_def, chiMeasure_eq_withDensity two_pos]
  congr 1; exact funext rayleigh_density_eq

instance nullSingletonClass_rayleighChannelLaw : NullSingletonClass rayleighChannelLaw := by
  rw [rayleighChannelLaw_eq_withDensity]
  have hm : Measurable (fun z : ℝ ↦ ENNReal.ofReal (rayleighChannelPdf z)) :=
    ((measurable_const.mul measurable_id |>.mul (measurable_id.pow_const 2 |>.neg.exp)).ite
      measurableSet_Ici measurable_const).ennreal_ofReal
  exact ⟨fun x ↦ (withDensity_apply_eq_zero' hm.aemeasurable).mpr
    (measure_mono_null Set.inter_subset_right (measure_singleton x))⟩

/-- Cumulative distribution function of `rayleighChannelLaw`:
$F_Z(z) = 1 - e^{-z^2}$ for $z \ge 0$. -/
theorem cdf_rayleighChannelLaw_eq (z : ℝ) : cdf rayleighChannelLaw z = rayleighChannelCdf z := by
  have hs : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr one_half_pos
  rw [rayleighChannelLaw_def, cdf_chiMeasure_eq two_pos hs]
  have h1 : (2 : ℝ) / 2 = 1 := by norm_num
  by_cases hz : z < 0
  · rw [ite_eq_left hz, rayleighChannelCdf_of_neg hz]
  · have hz_ge : 0 ≤ z := not_lt.mp hz
    have hsq : (z / Real.sqrt (1 / 2)) ^ 2 / 2 = z ^ 2 := by
      rw [div_pow, Real.sq_sqrt one_half_pos.le]; ring
    rw [ite_eq_right hz, h1, hsq, regularizedGamma_one (sq_nonneg z),
      rayleighChannelCdf_of_nonneg hz_ge]

/-- If $W \sim \mathcal{CN}(0, 1)$, then $|W|$ has law `rayleighChannelLaw`, $\|W\|^2 \sim
\mathrm{Exp}(1)$, and $\mathbb{P}(|W| < z) = \mathbb{P}(|W| \le z) = 1 - e^{-z^2}$ for $z \ge 0$. -/
theorem hasLaw_norm_stdComplexGaussian_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℂ} (hW : HasLaw W stdComplexGaussianMeasure P) :
    HasLaw (fun ω ↦ ‖W ω‖) rayleighChannelLaw P ∧
    HasLaw (fun ω ↦ ‖W ω‖ ^ 2) (expMeasure 1) P ∧
    (∀ z : ℝ, 0 ≤ z → P.real {ω | ‖W ω‖ < z} = 1 - Real.exp (-z ^ 2)) ∧
    (∀ z : ℝ, 0 ≤ z → P.real {ω | ‖W ω‖ ≤ z} = 1 - Real.exp (-z ^ 2)) := by
  have hstd_map : stdComplexGaussianMeasure.map norm = rayleighChannelLaw := by
    have heq : (norm ∘ fun w : Fin 1 → ℂ ↦ w 0) =
        fun z : Fin 1 → ℂ ↦ ‖z 0 - (0 : Fin 1 → ℂ) 0‖ := by ext z; simp
    calc stdComplexGaussianMeasure.map norm
        = ((properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (fun w ↦ w 0)).map norm := by
          rw [stdComplexGaussianMeasure_def]
      _ = (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map (norm ∘ fun w ↦ w 0) :=
          Measure.map_map (continuous_norm (E := ℂ)).measurable (measurable_pi_apply (0 : Fin 1))
      _ = (properComplexGaussianMeasure (0 : Fin 1 → ℂ) 1).map
            (fun z : Fin 1 → ℂ ↦ ‖z 0 - (0 : Fin 1 → ℂ) 0‖) := by rw [heq]
      _ = rayleighChannelLaw := by
          simpa [rayleighChannelLaw_def] using
            map_norm_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
              (C := (1 : Matrix (Fin 1) (Fin 1) ℂ)) Matrix.PosSemidef.one (0 : Fin 1)
  have hray : HasLaw (fun ω ↦ ‖W ω‖) rayleighChannelLaw P :=
    (HasLaw.mk continuous_norm.measurable.aemeasurable hstd_map).comp hW
  have hsq : HasLaw (fun ω ↦ ‖W ω‖ ^ 2) (expMeasure 1) P :=
    (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
      map_norm_sq_stdComplexGaussianMeasure).comp hW
  have hcdf_eq (z : ℝ) (hz : 0 ≤ z) :
      P.real {ω | ‖W ω‖ ≤ z} = 1 - Real.exp (-z ^ 2) := by
    rw [hray.measureReal_eq measurableSet_Iic]
    change rayleighChannelLaw.real (Iic z) = _
    rw [← cdf_eq_real, cdf_rayleighChannelLaw_eq, rayleighChannelCdf_of_nonneg hz]
  refine ⟨hray, hsq, fun z hz ↦ ?_, hcdf_eq⟩
  rw [hray.measureReal_eq measurableSet_Iio]
  change rayleighChannelLaw.real (Iio z) = _
  rw [measureReal_congr (Iio_ae_eq_Iic (μ := rayleighChannelLaw) (a := z)),
    ← cdf_eq_real, cdf_rayleighChannelLaw_eq, rayleighChannelCdf_of_nonneg hz]

/-! ### 5. Inverse Weighted Channel Power
$Y_k = (P \|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|^2)^{-1}$ -/

/-- Inverse weighted channel power law $Y_k \sim (P \cdot \mathrm{Exp}(1))^{-1}$ on
$(0, \infty)$. -/
@[expose]
def invChannelLaw (Ptx : ℝ) : Measure ℝ :=
  (expMeasure 1).map (fun u ↦ (Ptx * u)⁻¹)

theorem invChannelLaw_def (Ptx : ℝ) :
    invChannelLaw Ptx = (expMeasure 1).map (fun u ↦ (Ptx * u)⁻¹) := rfl

instance isProbabilityMeasure_invChannelLaw (Ptx : ℝ) :
    IsProbabilityMeasure (invChannelLaw Ptx) := by
  rw [invChannelLaw_def]
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : AEMeasurable (fun u : ℝ ↦ (Ptx * u)⁻¹) (expMeasure 1) :=
    (by fun_prop : Measurable fun u : ℝ ↦ (Ptx * u)⁻¹).aemeasurable
  infer_instance

/-- Cumulative distribution function $F(y) = e^{-(P y)^{-1}}$ for $y > 0$ and $0$ for $y \le 0$. -/
@[expose]
def invChannelCdf (Ptx y : ℝ) : ℝ :=
  if 0 < y then Real.exp (-(Ptx * y)⁻¹) else 0

@[simp]
theorem invChannelCdf_of_pos {Ptx y : ℝ} (hy : 0 < y) :
    invChannelCdf Ptx y = Real.exp (-(Ptx * y)⁻¹) := ite_eq_left hy

@[simp]
theorem invChannelCdf_of_nonpos {Ptx y : ℝ} (hy : y ≤ 0) :
    invChannelCdf Ptx y = 0 := ite_eq_right (not_lt_of_ge hy)

/-- Probability density function $f(y) = (P y^2)^{-1} e^{-(P y)^{-1}}$ for $y > 0$. -/
@[expose]
def invChannelPdf (Ptx y : ℝ) : ℝ :=
  if 0 < y then (Ptx * y ^ 2)⁻¹ * Real.exp (-(Ptx * y)⁻¹) else 0

@[simp]
theorem invChannelPdf_of_pos {Ptx y : ℝ} (hy : 0 < y) :
    invChannelPdf Ptx y = (Ptx * y ^ 2)⁻¹ * Real.exp (-(Ptx * y)⁻¹) := ite_eq_left hy

@[simp]
theorem invChannelPdf_of_nonpos {Ptx y : ℝ} (hy : y ≤ 0) :
    invChannelPdf Ptx y = 0 := ite_eq_right (not_lt_of_ge hy)

/-- Quantile function $F^{-1}(q) = -(P \ln q)^{-1}$ for $q \in (0, 1)$. -/
@[expose]
def invChannelQuantile (Ptx q : ℝ) : ℝ := -(Ptx * Real.log q)⁻¹

theorem invChannelQuantile_def (Ptx q : ℝ) :
    invChannelQuantile Ptx q = -(Ptx * Real.log q)⁻¹ := rfl

/-- Exact CDF of `invChannelLaw Ptx`. -/
theorem cdf_invChannelLaw_eq {Ptx : ℝ} (hPtx : 0 < Ptx) (y : ℝ) :
    cdf (invChannelLaw Ptx) y = invChannelCdf Ptx y := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  rw [invChannelLaw_def, cdf_map_of_strictAntiOn_Ioi_eq (h := fun t ↦ (Ptx * t)⁻¹)
    (ae_pos_expMeasure 1) (by fun_prop)
    (fun a ha b _ hab ↦ inv_strictAnti₀ (mul_pos hPtx ha) (mul_lt_mul_of_pos_left hab hPtx))
    (fun t ht ↦ ⟨inv_pos.mpr (mul_pos hPtx ht), by field_simp [hPtx.ne', ht.ne']⟩)
    (fun x hx ↦ inv_pos.mpr (mul_pos hPtx hx))]
  by_cases hy : 0 < y
  · rw [ite_eq_left hy, invChannelCdf_of_pos hy, cdf_expMeasure_eq one_pos,
      ite_eq_left (inv_pos.mpr (mul_pos hPtx hy)).le, one_mul]
    ring
  · rw [ite_eq_right hy, invChannelCdf_of_nonpos (not_lt.mp hy)]

/-- Exact Lebesgue density of `invChannelLaw Ptx`. -/
theorem invChannelLaw_eq_withDensity {Ptx : ℝ} (hPtx : 0 < Ptx) :
    invChannelLaw Ptx = volume.withDensity (fun y ↦ ENNReal.ofReal (invChannelPdf Ptx y)) := by
  let g : ℝ → ℝ := fun u ↦ (Ptx * u)⁻¹
  let h : ℝ → ℝ := fun t ↦ (Ptx * t)⁻¹
  let h' : ℝ → ℝ := fun t ↦ -(Ptx * t ^ 2)⁻¹
  have hg_inv : ∀ x > (0 : ℝ), 0 < g x ∧ h (g x) = x := fun x hx ↦
    ⟨inv_pos.mpr (mul_pos hPtx hx), by dsimp [g, h]; field_simp [hPtx.ne', hx.ne']⟩
  have hh_inv : ∀ t > (0 : ℝ), 0 < h t ∧ g (h t) = t := fun t ht ↦
    ⟨inv_pos.mpr (mul_pos hPtx ht), by dsimp [g, h]; field_simp [hPtx.ne', ht.ne']⟩
  have hh_deriv : ∀ t > (0 : ℝ), HasDerivAt h (h' t) t := by
    intro t ht
    have hmul : HasDerivAt (fun s : ℝ ↦ Ptx * s) Ptx t := by
      simpa using (hasDerivAt_id' t).const_mul Ptx
    have hinv := hmul.inv (mul_pos hPtx ht).ne'
    convert hinv using 1
    dsimp [h']; field_simp [hPtx.ne', ht.ne']
  have hmap := map_gammaMeasure_eq_withDensity_of_hasDerivAt_nonpos_Ioi (a := 1) (r := 1)
    (g := g) (h := h) (h' := h') (by fun_prop) hg_inv hh_inv hh_deriv
    (fun t ht ↦ by dsimp [h']; exact neg_nonpos.mpr (by positivity))
  have hexp_eq : expMeasure 1 = gammaMeasure 1 1 := rfl
  rw [invChannelLaw_def, hexp_eq, hmap]
  congr 1; funext y
  by_cases hy : 0 < y
  · rw [ite_eq_left hy, invChannelPdf_of_pos hy, gammaPDFReal_of_nonneg (hh_inv y hy).1.le]
    simp only [h, h', neg_neg, Real.Gamma_one, div_one, sub_self, rpow_zero, mul_one, one_mul]
    ring_nf
  · simp [hy, invChannelPdf_of_nonpos (not_lt.mp hy)]

theorem nullSingletonClass_invChannelLaw {Ptx : ℝ} (hPtx : 0 < Ptx) :
    NullSingletonClass (invChannelLaw Ptx) := by
  rw [invChannelLaw_eq_withDensity hPtx]
  have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (invChannelPdf Ptx t)) := by
    have hpos_m : Measurable (fun t : ℝ ↦ (Ptx * t ^ 2)⁻¹ * Real.exp (-(Ptx * t)⁻¹)) := by
      fun_prop
    exact (hpos_m.ite measurableSet_Ioi measurable_const).ennreal_ofReal
  exact ⟨fun y ↦ (withDensity_apply_eq_zero' hm.aemeasurable).mpr
    (measure_mono_null Set.inter_subset_right (measure_singleton y))⟩

theorem invChannelPdf_pos {Ptx : ℝ} (hPtx : 0 < Ptx) {y : ℝ} (hy : 0 < y) :
    0 < invChannelPdf Ptx y := by
  rw [invChannelPdf_of_pos hy]
  exact mul_pos (inv_pos.mpr (mul_pos hPtx (sq_pos_of_pos hy))) (Real.exp_pos _)

theorem cdf_invChannelLaw_pos_of_pos {Ptx : ℝ} (hPtx : 0 < Ptx) {y : ℝ} (hy : 0 < y) :
    0 < cdf (invChannelLaw Ptx) y := by
  rw [cdf_invChannelLaw_eq hPtx y, invChannelCdf_of_pos hy]
  exact Real.exp_pos _

theorem cdf_invChannelLaw_lt_one_of_pos {Ptx : ℝ} (hPtx : 0 < Ptx) {y : ℝ} (hy : 0 < y) :
    cdf (invChannelLaw Ptx) y < 1 := by
  rw [cdf_invChannelLaw_eq hPtx y, invChannelCdf_of_pos hy, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (inv_pos.mpr (mul_pos hPtx hy))

/-- Differentiability of the inverse channel CDF at any `y > 0` with derivative equal to
`invChannelPdf Ptx y`. -/
theorem hasDerivAt_invChannelCdf {Ptx : ℝ} (hPtx : 0 < Ptx) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (cdf (invChannelLaw Ptx)) (invChannelPdf Ptx y) y := by
  have hexp_deriv : HasDerivAt (fun t : ℝ ↦ Real.exp (-(Ptx * t)⁻¹))
      (invChannelPdf Ptx y) y := by
    have hmul : HasDerivAt (fun t : ℝ ↦ Ptx * t) Ptx y := by
      simpa using (hasDerivAt_id' y).const_mul Ptx
    have hinv : HasDerivAt (fun t : ℝ ↦ -(Ptx * t)⁻¹) ((Ptx * y ^ 2)⁻¹) y := by
      convert (hmul.inv (mul_pos hPtx hy).ne').neg using 1
      field_simp [hPtx.ne', hy.ne']
    convert hinv.exp using 1
    rw [invChannelPdf_of_pos hy]; ring
  have hev : (fun t : ℝ ↦ Real.exp (-(Ptx * t)⁻¹)) =ᶠ[𝓝 y] cdf (invChannelLaw Ptx) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    rw [cdf_invChannelLaw_eq hPtx t, invChannelCdf_of_pos ht]
  exact hexp_deriv.congr_of_eventuallyEq hev.symm

theorem invChannelQuantile_pos {Ptx : ℝ} (hPtx : 0 < Ptx) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < invChannelQuantile Ptx q := by
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  rw [invChannelQuantile_def, neg_pos, inv_lt_zero]
  exact mul_neg_of_pos_of_neg hPtx hlog

theorem cdf_invChannelLaw_quantile {Ptx : ℝ} (hPtx : 0 < Ptx) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    cdf (invChannelLaw Ptx) (invChannelQuantile Ptx q) = q := by
  have hq_pos := invChannelQuantile_pos hPtx hq0 hq1
  rw [cdf_invChannelLaw_eq hPtx, invChannelCdf_of_pos hq_pos, invChannelQuantile_def]
  have hlog_ne : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  have heq : -(Ptx * -(Ptx * Real.log q)⁻¹)⁻¹ = Real.log q := by
    field_simp [hPtx.ne', hlog_ne]
  rw [heq, Real.exp_log hq0]

/-- Explicit quantile formula $F^{-1}(q) = -(P \ln q)^{-1}$ for `0 < q < 1`. -/
theorem quantile_invChannelLaw_eq {Ptx : ℝ} (hPtx : 0 < Ptx) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (invChannelLaw Ptx).quantile q = invChannelQuantile Ptx q := by
  set xq := invChannelQuantile Ptx q
  have hcdf_eq : cdf (invChannelLaw Ptx) xq = q := cdf_invChannelLaw_quantile hPtx hq0 hq1
  have hx_pos := invChannelQuantile_pos hPtx hq0 hq1
  have hmono : StrictMonoOn (cdf (invChannelLaw Ptx)) (Set.Ioi 0) := by
    intro a ha b hb hab
    rw [cdf_invChannelLaw_eq hPtx a, cdf_invChannelLaw_eq hPtx b,
      invChannelCdf_of_pos ha, invChannelCdf_of_pos hb, Real.exp_lt_exp, neg_lt_neg_iff]
    exact inv_strictAnti₀ (mul_pos hPtx ha) (mul_lt_mul_of_pos_left hab hPtx)
  refine le_antisymm ?_ ?_
  · rw [(invChannelLaw Ptx).quantile_le_iff hq0 hq1, hcdf_eq]
  · by_contra! hlt
    let y := max ((invChannelLaw Ptx).quantile q) (xq / 2)
    have hy_pos : 0 < y := lt_of_lt_of_le (half_pos hx_pos) (le_max_right _ _)
    have hy_lt : y < xq := max_lt hlt (half_lt_self hx_pos)
    have hcdf_lt : cdf (invChannelLaw Ptx) y < q := by
      rw [← hcdf_eq]; exact hmono hy_pos hx_pos hy_lt
    have hle_cdf : q ≤ cdf (invChannelLaw Ptx) y :=
      ((invChannelLaw Ptx).le_cdf_quantile hq1).trans
        (monotone_cdf (invChannelLaw Ptx) (le_max_left _ _))
    exact not_lt_of_ge hle_cdf hcdf_lt

/-- Density evaluation $f(F^{-1}(q)) = P q (\ln q)^2$ for $q \in (0, 1)$. -/
theorem invChannelPdf_quantile {Ptx : ℝ} (hPtx : 0 < Ptx) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    invChannelPdf Ptx (invChannelQuantile Ptx q) = Ptx * q * (Real.log q) ^ 2 := by
  have hx_pos := invChannelQuantile_pos hPtx hq0 hq1
  have hlog_ne : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  rw [invChannelPdf_of_pos hx_pos, invChannelQuantile_def]
  have harg : -(Ptx * -(Ptx * Real.log q)⁻¹)⁻¹ = Real.log q := by
    field_simp [hPtx.ne', hlog_ne]
  have hcoeff : (Ptx * (-(Ptx * Real.log q)⁻¹) ^ 2)⁻¹ = Ptx * (Real.log q) ^ 2 := by
    field_simp [hPtx.ne', hlog_ne]
  rw [harg, hcoeff, Real.exp_log hq0]
  ring

private lemma ae_inner_ne_zero_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℂ} (hW : HasLaw W stdComplexGaussianMeasure P) :
    ∀ᵐ ω ∂P, W ω ≠ 0 := by
  have hsq : HasLaw (fun ω ↦ ‖W ω‖ ^ 2) (expMeasure 1) P :=
    (HasLaw.mk (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2).aemeasurable
      map_norm_sq_stdComplexGaussianMeasure).comp hW
  have hpos : ∀ᵐ ω ∂P, 0 < ‖W ω‖ ^ 2 :=
    ae_of_ae_map hsq.aemeasurable (by simpa [hsq.map_eq] using ae_pos_expMeasure 1)
  exact hpos.mono fun ω hω hz ↦ by simp [hz] at hω

/-- For an independent unit-norm random vector `m` (`‖m ω‖ = 1` a.e.) and i.i.d. channels
$\mathbf{h}_k \sim \mathcal{CN}(\mathbf{0}, \mathbf{I})$, the inverse gains
$Y_k = (P \|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|^2)^{-1}$ are i.i.d. with law
`invChannelLaw Ptx`, and almost surely all inner products are nonzero. -/
theorem iIndepFun_and_hasLaw_invChannelPower {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Ptx : ℝ)
    {m : Ω → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1) (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    iIndepFun (fun k ω ↦ invChannelPower Ptx (m ω) (h k ω)) P ∧
    (∀ k : Fin K, HasLaw (fun ω ↦ invChannelPower Ptx (m ω) (h k ω)) (invChannelLaw Ptx) P) ∧
    (∀ᵐ ω ∂P, ∀ k : Fin K, inner ℂ (m ω) (h k ω) ≠ 0) := by
  obtain ⟨hind_w, hlaw_w⟩ :=
    iIndepFun_and_hasLaw_inner_of_indepFun hm_norm hm_meas hindep_h hlaw_h hindep_mh
  let φ : ℂ → ℝ := fun z ↦ (Ptx * ‖z‖ ^ 2)⁻¹
  have hφ_meas : Measurable φ := by fun_prop
  have hinv_eq : ∀ k : Fin K,
      (fun ω ↦ invChannelPower Ptx (m ω) (h k ω)) = fun ω ↦ φ (inner ℂ (m ω) (h k ω)) := by
    intro k; ext ω; rfl
  have hind_y : iIndepFun (fun k ω ↦ invChannelPower Ptx (m ω) (h k ω)) P := by
    have hc := hind_w.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
    simpa only [Function.comp_def, ← hinv_eq] using hc
  have hmap_y : stdComplexGaussianMeasure.map φ = invChannelLaw Ptx := by
    have hcomp : φ = (fun u : ℝ ↦ (Ptx * u)⁻¹) ∘ (fun z : ℂ ↦ ‖z‖ ^ 2) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      map_norm_sq_stdComplexGaussianMeasure, invChannelLaw_def]
  have hlaw_y : ∀ k : Fin K,
      HasLaw (fun ω ↦ invChannelPower Ptx (m ω) (h k ω)) (invChannelLaw Ptx) P := by
    intro k
    rw [hinv_eq k]
    exact (HasLaw.mk hφ_meas.aemeasurable hmap_y).comp (hlaw_w k)
  have hae_ne : ∀ᵐ ω ∂P, ∀ k : Fin K, inner ℂ (m ω) (h k ω) ≠ 0 :=
    ae_all_iff.mpr fun k ↦ ae_inner_ne_zero_of_hasLaw (hlaw_w k)
  exact ⟨hind_y, hlaw_y, hae_ne⟩

/-- Fixed unit-beamformer specialization of `iIndepFun_and_hasLaw_invChannelPower`. -/
theorem iIndepFun_and_hasLaw_invChannelPower_fixed {K N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Ptx : ℝ)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)}
    (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) :
    iIndepFun (fun k ω ↦ invChannelPower Ptx m (h k ω)) P ∧
    (∀ k : Fin K, HasLaw (fun ω ↦ invChannelPower Ptx m (h k ω)) (invChannelLaw Ptx) P) ∧
    (∀ᵐ ω ∂P, ∀ k : Fin K, inner ℂ m (h k ω) ≠ 0) :=
  iIndepFun_and_hasLaw_invChannelPower Ptx (Eventually.of_forall fun _ ↦ hm) aemeasurable_const
    hindep_h hlaw_h (indepFun_const_left _ _)

end Papers.arxiv_2403_18946

end
