module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lamperski, Siddharth Salapaka,
   "Function Gradient Approximation with Random Shallow ReLU Networks with Control
   Applications", arXiv:2410.05071 (v1), https://arxiv.org/abs/2410.05071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Shared Definitions and Notation for Random Shallow ReLU Network Approximation

Foundational definitions, canonical carriers, assumptions, constants, and network evaluation maps
for `arXiv:2410.05071v1` (*Function Gradient Approximation with Random Shallow ReLU Networks with
Control Applications*, Section II-A and Section II-B):

- Unit sphere `UnitSphere n` ($\mathbb{S}^{n-1}$), surface measure `sphereSurfaceMeasure n`
  ($\mu_{n-1}$), and surface area `sphereArea n` ($A_{n-1} = 2\pi^{n/2}/\Gamma(n/2)$).
- Closed Euclidean ball `closedBallR n R`
  ($\mathcal{B} = \{x \in \mathbb{R}^n \mid \|x\|_2 \le R\}$) and essential-supremum norms
  `lInfNormOnBall` ($\|\cdot\|_{L_\infty(\mathcal{B})}$), `vecL2LInfNormOnBall`
  ($\|\cdot\|_{2, L_\infty(\mathcal{B})}$), and `vecLInfLInfNormOnBall`
  ($\|\cdot\|_{\infty, L_\infty(\mathcal{B})}$).
- Scalar ReLU activation `Real.relu` ($\sigma(t) = \max\{t, 0\}$) and step derivative `reluStep`
  ($\sigma'(t) = \mathbf{1}(t \ge 0)$).
- Fourier transform `fourierTransform` ($\hat{f}$, Equation (1a)), inverse Fourier transform
  `invFourierTransform` (Equation (1b)), and smoothness condition `SatisfiesSmoothnessAssumption`
  (Assumption 1).
- Sampling parameter space `SampleParam n` ($\mathbb{S}^{n-1} \times \mathbb{R}$), density-weighted
  sampling measure `sampleMeasure R P`, positive density lower-bound hypothesis
  `SatisfiesPositiveDensityAssumption` (Assumption 2), and uniform sampling
  density `uniformSampleDensity`.
- Paper constants `lipConst` ($L$), `betaConst` ($\beta$), `kappa1Const` ($\kappa_1$),
  `kappa2Const` ($\kappa_2$), `zeta0Const` ($\zeta_0$), and `zeta1Const` ($\zeta_1$).
- Shallow ReLU network `shallowReluNet` ($\mathbf{f}_N$), importance sampling estimator
  `importanceSamplingNet` ($\mathbf{f}_I$, Equation (4)), formal gradients `shallowReluGrad` and
  `importanceSamplingGrad`, and integral representation specification `IsIntegralRepresentation`
  (Lemma 1).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Real
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Gradient

namespace Papers.arxiv_2410_05071

/-! ### 1. Unit Sphere, Surface Measure, and Surface Area ($A_{n-1}$) -/

/-- The $(n-1)$-dimensional unit sphere $\mathbb{S}^{n-1} = \{x \in \mathbb{R}^n \mid \|x\|_2 = 1\}$
in `EuclideanSpace ℝ (Fin n)`. -/
abbrev UnitSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- The surface measure $\mu_{n-1}$ on the unit sphere $\mathbb{S}^{n-1}$, given by Mathlib's
polar surface measure `(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere` (identified with
normalized $(n-1)$-dimensional Hausdorff measure in `TauCeti.Geometry.Euclidean.Volume.Sphere`). -/
def sphereSurfaceMeasure (n : ℕ) : Measure (UnitSphere n) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

lemma sphereSurfaceMeasure_def (n : ℕ) :
    sphereSurfaceMeasure n = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

instance instIsFiniteMeasureSphereSurfaceMeasure (n : ℕ) :
    IsFiniteMeasure (sphereSurfaceMeasure n) := by
  rw [sphereSurfaceMeasure_def]
  infer_instance

/-- The surface area $A_{n-1} = \frac{2\pi^{n/2}}{\Gamma(n/2)}$ of the unit sphere
$\mathbb{S}^{n-1} \subset \mathbb{R}^n$. -/
def sphereArea (n : ℕ) : ℝ :=
  2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)

lemma sphereArea_def (n : ℕ) :
    sphereArea n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := rfl

/-- For every positive dimension $n \ge 1$, the surface area $A_{n-1}$ is strictly positive. -/
theorem sphereArea_pos {n : ℕ} (hn : 0 < n) : 0 < sphereArea n := by
  rw [sphereArea_def]
  have hn' : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  exact div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos hn')

/-- For every dimension $n \in \mathbb{N}$, the surface area $A_{n-1}$ is nonnegative. -/
theorem sphereArea_nonneg (n : ℕ) : 0 ≤ sphereArea n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sphereArea_def, Real.Gamma_zero]
  · exact (sphereArea_pos hn).le

/-- The total mass of `sphereSurfaceMeasure n` on `UnitSphere n` equals
`ENNReal.ofReal (sphereArea n)`. -/
@[simp]
theorem sphereSurfaceMeasure_univ (n : ℕ) :
    sphereSurfaceMeasure n Set.univ = ENNReal.ofReal (sphereArea n) := by
  rw [sphereSurfaceMeasure_def, TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace_fin, sphereArea_def]

/-- The real-valued total mass `(sphereSurfaceMeasure n).real Set.univ` equals `sphereArea n`. -/
@[simp]
theorem sphereSurfaceMeasure_real_univ (n : ℕ) :
    (sphereSurfaceMeasure n).real Set.univ = sphereArea n := by
  rw [Measure.real, sphereSurfaceMeasure_univ, ENNReal.toReal_ofReal (sphereArea_nonneg n)]

/-- Every point $\alpha \in \mathbb{S}^{n-1}$ has Euclidean norm $\|\alpha\|_2 = 1$. -/
theorem norm_coe_unitSphere {n : ℕ} (α : UnitSphere n) :
    ‖(α : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp

/-- Cauchy–Schwarz bound $|\langle \alpha, x \rangle| \le \|x\|_2$ for $\alpha \in \mathbb{S}^{n-1}$
and $x \in \mathbb{R}^n$. -/
theorem abs_inner_unitSphere_le {n : ℕ} (α : UnitSphere n) (x : EuclideanSpace ℝ (Fin n)) :
    |⟪(α : EuclideanSpace ℝ (Fin n)), x⟫| ≤ ‖x‖ := by
  simpa [norm_coe_unitSphere] using abs_real_inner_le_norm (α : EuclideanSpace ℝ (Fin n)) x

/-! ### 2. Closed Ball $\mathcal{B}$, ReLU Step Derivative $\sigma'$, and $L_\infty$ Norms -/

/-- The closed Euclidean ball $\mathcal{B} = \{x \in \mathbb{R}^n \mid \|x\|_2 \le R\}$. -/
def closedBallR (n : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R

lemma closedBallR_def (n : ℕ) (R : ℝ) :
    closedBallR n R = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := rfl

@[simp]
theorem mem_closedBallR_iff {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ closedBallR n R ↔ ‖x‖ ≤ R := by
  rw [closedBallR_def, mem_closedBall_zero_iff]

/-- The unit step function $\sigma'(t) = \mathbf{1}(t \ge 0)$, taking value $1$ for $t \ge 0$ and
$0$ for $t < 0$ (Section II-A, lines 239–243). -/
def reluStep (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else 0

lemma reluStep_def (t : ℝ) : reluStep t = if 0 ≤ t then 1 else 0 := rfl

@[simp]
theorem reluStep_of_nonneg {t : ℝ} (ht : 0 ≤ t) : reluStep t = 1 := by
  simp [reluStep_def, ht]

@[simp]
theorem reluStep_of_neg {t : ℝ} (ht : t < 0) : reluStep t = 0 := by
  simp [reluStep_def, not_le.mpr ht]

theorem reluStep_nonneg (t : ℝ) : 0 ≤ reluStep t := by
  rw [reluStep_def]; split_ifs <;> norm_num

theorem reluStep_le_one (t : ℝ) : reluStep t ≤ 1 := by
  rw [reluStep_def]; split_ifs <;> norm_num

theorem abs_reluStep_le_one (t : ℝ) : |reluStep t| ≤ 1 := by
  rw [abs_of_nonneg (reluStep_nonneg t)]
  exact reluStep_le_one t

theorem measurable_reluStep : Measurable reluStep := by
  unfold reluStep
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- Scalar essential-supremum norm
$\|h\|_{L_\infty(\mathcal{B})} = \mathrm{ess\,sup}_{x \in \mathcal{B}} |h(x)|$ with respect to
Lebesgue measure restricted to $\mathcal{B} = \mathrm{closedBallR}\,n\,R$
(Section II-A, line 173). -/
def lInfNormOnBall {n : ℕ} (R : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (MeasureTheory.eLpNormEssSup h (volume.restrict (closedBallR n R))).toReal

lemma lInfNormOnBall_def {n : ℕ} (R : ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    lInfNormOnBall R h =
      (MeasureTheory.eLpNormEssSup h (volume.restrict (closedBallR n R))).toReal := rfl

/-- Vector $(2, L_\infty(\mathcal{B}))$-norm
$\|G\|_{2, L_\infty(\mathcal{B})} = \mathrm{ess\,sup}_{x \in \mathcal{B}} \|G(x)\|_2$
(Section II-A, line 175). -/
def vecL2LInfNormOnBall {n : ℕ} (R : ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (MeasureTheory.eLpNormEssSup (fun x ↦ ‖G x‖) (volume.restrict (closedBallR n R))).toReal

lemma vecL2LInfNormOnBall_def {n : ℕ} (R : ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    vecL2LInfNormOnBall R G =
      (MeasureTheory.eLpNormEssSup (fun x ↦ ‖G x‖) (volume.restrict (closedBallR n R))).toReal :=
  rfl

/-- Vector $(\infty, L_\infty(\mathcal{B}))$-norm
$\|G\|_{\infty, L_\infty(\mathcal{B})} = \mathrm{ess\,sup}_{x \in \mathcal{B}} \|G(x)\|_\infty$
(Section II-A, line 175). -/
def vecLInfLInfNormOnBall {n : ℕ} (R : ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (MeasureTheory.eLpNormEssSup (fun x ↦ ‖WithLp.ofLp (G x)‖)
    (volume.restrict (closedBallR n R))).toReal

lemma vecLInfLInfNormOnBall_def {n : ℕ} (R : ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    vecLInfLInfNormOnBall R G =
      (MeasureTheory.eLpNormEssSup (fun x ↦ ‖WithLp.ofLp (G x)‖)
        (volume.restrict (closedBallR n R))).toReal := rfl

/-- Pointwise bound on $\mathcal{B}$ implies the corresponding `lInfNormOnBall` bound. -/
theorem lInfNormOnBall_le_of_forall {n : ℕ} {R M : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hM : 0 ≤ M) (hbd : ∀ x ∈ closedBallR n R, |h x| ≤ M) :
    lInfNormOnBall R h ≤ M := by
  rw [lInfNormOnBall_def]
  have hae : ∀ᵐ x ∂volume.restrict (closedBallR n R), ‖h x‖ ≤ M := by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
    simpa [Real.norm_eq_abs] using hbd x hx
  have hle : eLpNormEssSup h (volume.restrict (closedBallR n R)) ≤ ENNReal.ofReal M :=
    eLpNormEssSup_le_of_ae_bound hae
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)

/-- A.e. bound on $\mathcal{B}$ implies the corresponding `vecLInfLInfNormOnBall` bound. -/
theorem vecLInfLInfNormOnBall_le_of_ae {n : ℕ} {R M : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hM : 0 ≤ M)
    (hbd : ∀ᵐ x ∂volume.restrict (closedBallR n R), ‖WithLp.ofLp (G x)‖ ≤ M) :
    vecLInfLInfNormOnBall R G ≤ M := by
  rw [vecLInfLInfNormOnBall_def]
  have hae : ∀ᵐ x ∂volume.restrict (closedBallR n R), ‖‖WithLp.ofLp (G x)‖‖ ≤ M := by
    filter_upwards [hbd] with x hx
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hle := eLpNormEssSup_le_of_ae_bound hae
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)

/-- A.e. bound on $\mathcal{B}$ implies the corresponding `vecL2LInfNormOnBall` bound. -/
theorem vecL2LInfNormOnBall_le_of_ae {n : ℕ} {R M : ℝ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hM : 0 ≤ M)
    (hbd : ∀ᵐ x ∂volume.restrict (closedBallR n R), ‖G x‖ ≤ M) :
    vecL2LInfNormOnBall R G ≤ M := by
  rw [vecL2LInfNormOnBall_def]
  have hae : ∀ᵐ x ∂volume.restrict (closedBallR n R), ‖‖G x‖‖ ≤ M := by
    filter_upwards [hbd] with x hx
    rwa [Real.norm_of_nonneg (norm_nonneg _)]
  have hle := eLpNormEssSup_le_of_ae_bound hae
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hM)

/-- For any vector $w \in \mathbb{R}^n$, $\|w\|_2 \le \sqrt{n}\,\|w\|_\infty$ (Section II-C,
line 623). -/
theorem euclidean_norm_le_sqrt_mul_pi_norm {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖w‖ ≤ Real.sqrt (n : ℝ) * ‖WithLp.ofLp w‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin n, ‖w i‖ ^ 2) ≤ (n : ℝ) * ‖WithLp.ofLp w‖ ^ 2 := by
    calc ∑ i : Fin n, ‖w i‖ ^ 2
      _ ≤ ∑ _i : Fin n, ‖WithLp.ofLp w‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (WithLp.ofLp w) i) 2
      _ = (n : ℝ) * ‖WithLp.ofLp w‖ ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)])

/-! ### 3. Fourier Transform and Smoothness Condition (Assumption 1) -/

/-- The Fourier transform $\hat{f}(\omega) = \int_{\mathbb{R}^n} e^{-j 2\pi \omega^\top x} f(x)\,dx$
of a real-valued function $f : \mathbb{R}^n \to \mathbb{R}$ (`\label{eq:ft}`, Equation (1a)). -/
def fourierTransform {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  𝓕 (fun x ↦ (f x : ℂ))

lemma fourierTransform_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    fourierTransform f = 𝓕 (fun x ↦ (f x : ℂ)) := rfl

/-- Explicit integral formula for `fourierTransform f ω` matching Equation (1a). -/
theorem fourierTransform_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin n)) :
    fourierTransform f ω =
      ∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (↑(-2 * Real.pi * ⟪x, ω⟫) * Complex.I) • (f x : ℂ) :=
  Real.fourier_eq' (fun x ↦ (f x : ℂ)) ω

/-- The inverse Fourier transform
$\int_{\mathbb{R}^n} e^{j 2\pi \omega^\top x} \hat{f}(\omega)\,d\omega$ (`\label{eq:ift}`,
Equation (1b)). -/
def invFourierTransform {n : ℕ} (fHat : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ :=
  𝓕⁻ fHat

lemma invFourierTransform_def {n : ℕ} (fHat : EuclideanSpace ℝ (Fin n) → ℂ) :
    invFourierTransform fHat = 𝓕⁻ fHat := rfl

/-- Explicit integral formula for `invFourierTransform fHat x` matching Equation (1b). -/
theorem invFourierTransform_apply {n : ℕ} (fHat : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    invFourierTransform fHat x =
      ∫ ω : EuclideanSpace ℝ (Fin n),
        Complex.exp (↑(2 * Real.pi * ⟪ω, x⟫) * Complex.I) • fHat ω :=
  Real.fourierInv_eq' fHat x

/-- **Assumption 1**: $f : \mathbb{R}^n \to \mathbb{R}$ is continuous and
integrable (so the Fourier transform (1a) and inverse Fourier transform (1b) hold on
$\mathbb{R}^n$), and there exist an integer $k \ge n + 3$ and a constant $\rho > 0$ such that
$\sup_{\omega \in \mathbb{R}^n} |\hat{f}(\omega)|(1 + \|\omega\|_2^k) \le \rho$. -/
def SatisfiesSmoothnessAssumption {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (k : ℕ) (ρ : ℝ) : Prop :=
  n + 3 ≤ k ∧ 0 < ρ ∧ Continuous f ∧ Integrable f volume ∧
    ∀ ω : EuclideanSpace ℝ (Fin n), ‖fourierTransform f ω‖ * (1 + ‖ω‖ ^ k) ≤ ρ

@[simp]
theorem satisfiesSmoothnessAssumption_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {k : ℕ} {ρ : ℝ} :
    SatisfiesSmoothnessAssumption f k ρ ↔
      n + 3 ≤ k ∧ 0 < ρ ∧ Continuous f ∧ Integrable f volume ∧
        ∀ ω : EuclideanSpace ℝ (Fin n), ‖fourierTransform f ω‖ * (1 + ‖ω‖ ^ k) ≤ ρ :=
  Iff.rfl

/-! ### 4. Sampling Space, Density $P$, and Positive Lower Bound -/

/-- Parameter pair $(\alpha, t) \in \mathbb{S}^{n-1} \times \mathbb{R}$ for a single ReLU ridge
neuron $\sigma(\alpha^\top x - t)$. -/
abbrev SampleParam (n : ℕ) : Type :=
  UnitSphere n × ℝ

/-- Reference product measure $\mu_{n-1} \otimes \mathrm{Lebesgue}|_{[-R, R]}$ on
$\mathbb{S}^{n-1} \times \mathbb{R}$. -/
def sampleBaseMeasure (n : ℕ) (R : ℝ) : Measure (SampleParam n) :=
  (sphereSurfaceMeasure n).prod (volume.restrict (Set.Icc (-R) R))

lemma sampleBaseMeasure_def (n : ℕ) (R : ℝ) :
    sampleBaseMeasure n R =
      (sphereSurfaceMeasure n).prod (volume.restrict (Set.Icc (-R) R)) := rfl

instance instIsFiniteMeasureSampleBaseMeasure (n : ℕ) (R : ℝ) :
    IsFiniteMeasure (sampleBaseMeasure n R) := by
  rw [sampleBaseMeasure_def]
  have : Fact (volume (Set.Icc (-R) R) < ⊤) := ⟨by simp⟩
  infer_instance

/-- The sampling measure on $\mathbb{S}^{n-1} \times \mathbb{R}$ with probability density $P$
with respect to $\mu_{n-1} \otimes \mathrm{Lebesgue}|_{[-R, R]}$. -/
def sampleMeasure {n : ℕ} (R : ℝ) (P : SampleParam n → ℝ) : Measure (SampleParam n) :=
  (sampleBaseMeasure n R).withDensity (fun p ↦ ENNReal.ofReal (P p))

lemma sampleMeasure_def {n : ℕ} (R : ℝ) (P : SampleParam n → ℝ) :
    sampleMeasure R P =
      (sampleBaseMeasure n R).withDensity (fun p ↦ ENNReal.ofReal (P p)) := rfl

/-- **Assumption 2**:
$P : \mathbb{S}^{n-1} \times \mathbb{R} \to \mathbb{R}$ is a measurable probability density
function on $\mathbb{S}^{n-1} \times [-R, R]$ with positive lower bound $P_{\min} > 0$ such that
$P(\alpha, t) \ge P_{\min}$ for all $(\alpha, t) \in \mathbb{S}^{n-1} \times [-R, R]$. -/
def SatisfiesPositiveDensityAssumption {n : ℕ} (R : ℝ) (P : SampleParam n → ℝ)
    (Pmin : ℝ) : Prop :=
  0 < R ∧ 0 < Pmin ∧ Measurable P ∧
    (∀ p : SampleParam n, p.2 ∈ Set.Icc (-R) R → Pmin ≤ P p) ∧
    IsProbabilityMeasure (sampleMeasure R P)

@[simp]
theorem satisfiesPositiveDensityAssumption_iff {n : ℕ} {R : ℝ} {P : SampleParam n → ℝ}
    {Pmin : ℝ} :
    SatisfiesPositiveDensityAssumption R P Pmin ↔
      0 < R ∧ 0 < Pmin ∧ Measurable P ∧
        (∀ p : SampleParam n, p.2 ∈ Set.Icc (-R) R → Pmin ≤ P p) ∧
        IsProbabilityMeasure (sampleMeasure R P) :=
  Iff.rfl

/-- The uniform probability density $P(\alpha, t) = \frac{1}{2 R A_{n-1}}$ on
$\mathbb{S}^{n-1} \times [-R, R]$ (Section II-B, line 260). -/
def uniformSampleDensity (n : ℕ) (R : ℝ) : SampleParam n → ℝ :=
  fun _ ↦ 1 / (2 * R * sphereArea n)

lemma uniformSampleDensity_def (n : ℕ) (R : ℝ) (p : SampleParam n) :
    uniformSampleDensity n R p = 1 / (2 * R * sphereArea n) := rfl

/-- For $n \ge 1$ and $R > 0$, `uniformSampleDensity n R` satisfies Assumption 2
(`SatisfiesPositiveDensityAssumption`) with $P_{\min} = \frac{1}{2 R A_{n-1}} > 0$
(Section II-B, line 260). -/
theorem satisfiesPositiveDensityAssumption_uniformSampleDensity {n : ℕ} (hn : 0 < n)
    {R : ℝ} (hR : 0 < R) :
    SatisfiesPositiveDensityAssumption R (uniformSampleDensity n R)
      (1 / (2 * R * sphereArea n)) := by
  have hA : 0 < sphereArea n := sphereArea_pos hn
  have hPmin : 0 < 1 / (2 * R * sphereArea n) := by positivity
  refine ⟨hR, hPmin, measurable_const, fun _ _ ↦ le_rfl, ⟨?_⟩⟩
  rw [sampleMeasure_def, withDensity_apply _ MeasurableSet.univ]
  simp only [uniformSampleDensity_def, lintegral_const, Measure.restrict_univ,
    sampleBaseMeasure_def]
  rw [← Set.univ_prod_univ, Measure.prod_prod, sphereSurfaceMeasure_univ,
    Measure.restrict_apply_univ, Real.volume_Icc]
  have h2R : R - -R = 2 * R := by ring
  rw [h2R, ← ENNReal.ofReal_mul (sphereArea_nonneg n),
    ← ENNReal.ofReal_mul hPmin.le, ← ENNReal.ofReal_one]
  congr 1
  have hne : 2 * R * sphereArea n ≠ 0 := by positivity
  field_simp [hne]

/-! ### 5. Approximation Constants ($L, \beta, \kappa_1, \kappa_2, \zeta_0, \zeta_1$) -/

/-- Lipschitz constant $L = \frac{8\pi^2 \rho}{P_{\min}} + 8\pi A_{n-1}\rho$
(Theorem 1 & Lemma 2). -/
def lipConst (n : ℕ) (ρ Pmin : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * ρ / Pmin + 8 * Real.pi * sphereArea n * ρ

lemma lipConst_def (n : ℕ) (ρ Pmin : ℝ) :
    lipConst n ρ Pmin = 8 * Real.pi ^ 2 * ρ / Pmin + 8 * Real.pi * sphereArea n * ρ := rfl

/-- Uniform magnitude bound $\beta = \frac{16\pi^2 \rho R}{P_{\min}} + (4 + 8\pi R) A_{n-1}\rho$
(Theorem 1 & Lemma 2). -/
def betaConst (n : ℕ) (R ρ Pmin : ℝ) : ℝ :=
  16 * Real.pi ^ 2 * ρ * R / Pmin + (4 + 8 * Real.pi * R) * sphereArea n * ρ

lemma betaConst_def (n : ℕ) (R ρ Pmin : ℝ) :
    betaConst n R ρ Pmin =
      16 * Real.pi ^ 2 * ρ * R / Pmin + (4 + 8 * Real.pi * R) * sphereArea n * ρ := rfl

/-- Function approximation confidence constant $\kappa_1 = 4\beta$ (Theorem 1 & Lemma 2). -/
def kappa1Const (n : ℕ) (R ρ Pmin : ℝ) : ℝ :=
  4 * betaConst n R ρ Pmin

lemma kappa1Const_def (n : ℕ) (R ρ Pmin : ℝ) :
    kappa1Const n R ρ Pmin = 4 * betaConst n R ρ Pmin := rfl

/-- Function approximation metric-entropy constant $\kappa_2 = \beta\sqrt{2n}$
(Theorem 1 & Lemma 2). -/
def kappa2Const (n : ℕ) (R ρ Pmin : ℝ) : ℝ :=
  betaConst n R ρ Pmin * Real.sqrt (2 * (n : ℝ))

lemma kappa2Const_def (n : ℕ) (R ρ Pmin : ℝ) :
    kappa2Const n R ρ Pmin = betaConst n R ρ Pmin * Real.sqrt (2 * (n : ℝ)) := rfl

/-- Gradient approximation complexity constant $\zeta_0 = \frac{64\pi^2(n+1)\rho}{P_{\min}}$
(Theorem 1). -/
def zeta0Const (n : ℕ) (ρ Pmin : ℝ) : ℝ :=
  64 * Real.pi ^ 2 * ((n : ℝ) + 1) * ρ / Pmin

lemma zeta0Const_def (n : ℕ) (ρ Pmin : ℝ) :
    zeta0Const n ρ Pmin = 64 * Real.pi ^ 2 * ((n : ℝ) + 1) * ρ / Pmin := rfl

/-- Gradient approximation confidence constant $\zeta_1 = \frac{8\sqrt{2n}\pi^2\rho}{P_{\min}}$
(Theorem 1). -/
def zeta1Const (n : ℕ) (ρ Pmin : ℝ) : ℝ :=
  8 * Real.sqrt (2 * (n : ℝ)) * Real.pi ^ 2 * ρ / Pmin

lemma zeta1Const_def (n : ℕ) (ρ Pmin : ℝ) :
    zeta1Const n ρ Pmin = 8 * Real.sqrt (2 * (n : ℝ)) * Real.pi ^ 2 * ρ / Pmin := rfl

theorem lipConst_nonneg (n : ℕ) {ρ Pmin : ℝ} (hρ : 0 ≤ ρ) (hPmin : 0 < Pmin) :
    0 ≤ lipConst n ρ Pmin := by
  rw [lipConst_def]
  have hA := sphereArea_nonneg n
  positivity

theorem lipConst_pos {n : ℕ} (hn : 0 < n) {ρ Pmin : ℝ} (hρ : 0 < ρ) (hPmin : 0 < Pmin) :
    0 < lipConst n ρ Pmin := by
  rw [lipConst_def]
  have hA := sphereArea_pos hn
  positivity

theorem betaConst_nonneg (n : ℕ) {R ρ Pmin : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hPmin : 0 < Pmin) :
    0 ≤ betaConst n R ρ Pmin := by
  rw [betaConst_def]
  have hA := sphereArea_nonneg n
  positivity

theorem betaConst_pos {n : ℕ} (hn : 0 < n) {R ρ Pmin : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hPmin : 0 < Pmin) : 0 < betaConst n R ρ Pmin := by
  rw [betaConst_def]
  have hA := sphereArea_pos hn
  positivity

/-! ### 6. Shallow ReLU Networks ($\mathbf{f}_N, \mathbf{f}_I$) and Integral Representation Spec -/

/-- Shallow ReLU neural network with affine term (Theorem 1, line 277):
$\mathbf{f}_N(x) = a^\top x + b + \sum_{i=1}^m c_i \sigma(\alpha_i^\top x - t_i)$. -/
def shallowReluNet {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (c : Fin m → ℝ)
    (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪a, x⟫ + b +
    ∑ i : Fin m, c i * Real.relu (⟪((θ i).1 : EuclideanSpace ℝ (Fin n)), x⟫ - (θ i).2)

lemma shallowReluNet_def {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (c : Fin m → ℝ)
    (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    shallowReluNet a b c θ x =
      ⟪a, x⟫ + b +
        ∑ i : Fin m, c i * Real.relu (⟪((θ i).1 : EuclideanSpace ℝ (Fin n)), x⟫ - (θ i).2) := rfl

/-- Formal gradient of `shallowReluNet` defined everywhere via $\sigma'(t) = \mathbf{1}(t \ge 0)$:
$\nabla \mathbf{f}_N(x) = a + \sum_{i=1}^m c_i \mathbf{1}(\alpha_i^\top x \ge t_i)\alpha_i$. -/
def shallowReluGrad {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ)
    (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  a + ∑ i : Fin m,
    (c i * reluStep (⟪((θ i).1 : EuclideanSpace ℝ (Fin n)), x⟫ - (θ i).2)) •
      ((θ i).1 : EuclideanSpace ℝ (Fin n))

lemma shallowReluGrad_def {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ)
    (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    shallowReluGrad a c θ x =
      a + ∑ i : Fin m,
        (c i * reluStep (⟪((θ i).1 : EuclideanSpace ℝ (Fin n)), x⟫ - (θ i).2)) •
          ((θ i).1 : EuclideanSpace ℝ (Fin n)) := rfl

/-- Output coefficients $c_i = \frac{g(\alpha_i, t_i)}{m P(\alpha_i, t_i)}$ of the importance
sampling estimator (Subsection II-D, line 629). -/
def importanceCoeffs {n m : ℕ} (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n) :
    Fin m → ℝ :=
  fun i ↦ g (θ i) / ((m : ℝ) * P (θ i))

lemma importanceCoeffs_apply {n m : ℕ} (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n)
    (i : Fin m) :
    importanceCoeffs g P θ i = g (θ i) / ((m : ℝ) * P (θ i)) := rfl

/-- Importance sampling shallow ReLU network estimator (Equation (4)):
$\mathbf{f}_I(x) = a^\top x + b +
\frac{1}{m}\sum_{i=1}^m \frac{g(\alpha_i, t_i)}{P(\alpha_i, t_i)} \sigma(\alpha_i^\top x - t_i)$. -/
def importanceSamplingNet {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪a, x⟫ + b +
    (m : ℝ)⁻¹ * ∑ i : Fin m,
      (g (θ i) / P (θ i)) * Real.relu (⟪((θ i).1 : EuclideanSpace ℝ (Fin n)), x⟫ - (θ i).2)

lemma importanceSamplingNet_def {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    importanceSamplingNet a b g P θ x =
      ⟪a, x⟫ + b +
        (m : ℝ)⁻¹ * ∑ i : Fin m,
          (g (θ i) / P (θ i)) *
            Real.relu (⟪((θ i).1 : EuclideanSpace ℝ (Fin n)), x⟫ - (θ i).2) :=
  rfl

/-- Formal gradient of `importanceSamplingNet` defined everywhere via
$\sigma'(t) = \mathbf{1}(t \ge 0)$ (Section II-C, lines 448–451):
$\nabla \mathbf{f}_I(x) = a + \frac{1}{m}\sum_{i=1}^m
\frac{g(\alpha_i, t_i)}{P(\alpha_i, t_i)} \mathbf{1}(\alpha_i^\top x \ge t_i)\alpha_i$. -/
def importanceSamplingGrad {n m : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  a + (m : ℝ)⁻¹ • ∑ i : Fin m,
    ((g (θ i) / P (θ i)) * reluStep (⟪((θ i).1 : EuclideanSpace ℝ (Fin n)), x⟫ - (θ i).2)) •
      ((θ i).1 : EuclideanSpace ℝ (Fin n))

lemma importanceSamplingGrad_def {n m : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n)
    (x : EuclideanSpace ℝ (Fin n)) :
    importanceSamplingGrad a g P θ x =
      a + (m : ℝ)⁻¹ • ∑ i : Fin m,
        ((g (θ i) / P (θ i)) * reluStep (⟪((θ i).1 : EuclideanSpace ℝ (Fin n)), x⟫ - (θ i).2)) •
          ((θ i).1 : EuclideanSpace ℝ (Fin n)) := rfl

/-- Choosing $c_i = \frac{g(\alpha_i, t_i)}{m P(\alpha_i, t_i)}$ identifies `shallowReluNet` with
`importanceSamplingNet` ($\mathbf{f}_N = \mathbf{f}_I$, Subsection II-D, line 629). -/
theorem shallowReluNet_importanceCoeffs {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    shallowReluNet a b (importanceCoeffs g P θ) θ x = importanceSamplingNet a b g P θ x := by
  rw [shallowReluNet_def, importanceSamplingNet_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [importanceCoeffs_apply]
  ring

/-- Choosing $c_i = \frac{g(\alpha_i, t_i)}{m P(\alpha_i, t_i)}$ identifies `shallowReluGrad` with
`importanceSamplingGrad` ($\nabla \mathbf{f}_N = \nabla \mathbf{f}_I$, Subsection II-D,
line 629). -/
theorem shallowReluGrad_importanceCoeffs {n m : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    shallowReluGrad a (importanceCoeffs g P θ) θ x = importanceSamplingGrad a g P θ x := by
  rw [shallowReluGrad_def, importanceSamplingGrad_def, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [importanceCoeffs_apply, smul_smul]
  congr 1
  ring

/-- Specification of the integral representation $(g, a, b)$ of $f$ and $\nabla f$ on
$\mathcal{B} = \{x \in \mathbb{R}^n \mid \|x\|_2 \le R\}$ from Lemma 1 (`\label{lem:integral}`,
Equations (3a)–(3b) and parameter bounds), bundled with the uniform and Lipschitz bounds on $f$
from Equation (6a) of Lamperski–Lekang (2024) used in Lemma 2 and Lemma 3. -/
structure IsIntegralRepresentation {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R ρ : ℝ) (g : SampleParam n → ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) : Prop where
  measurable_g : Measurable g
  norm_g_le : ∀ p : SampleParam n, |g p| ≤ 8 * Real.pi ^ 2 * ρ
  norm_a_le : ‖a‖ ≤ 4 * Real.pi * ρ * sphereArea n
  abs_b_le : |b| ≤ 2 * ρ * sphereArea n * (1 + 2 * Real.pi * R)
  abs_f_le : ∀ x ∈ closedBallR n R, |f x| ≤ 2 * ρ * sphereArea n
  lipschitz_f : ∀ x ∈ closedBallR n R, ∀ y ∈ closedBallR n R,
    |f x - f y| ≤ 4 * Real.pi * sphereArea n * ρ * ‖x - y‖
  continuous_grad_f : Continuous (∇ f)
  f_eq_integral : ∀ x ∈ closedBallR n R,
    f x = (∫ p : SampleParam n,
      g p * Real.relu (⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫ - p.2)
      ∂sampleBaseMeasure n R) + ⟪a, x⟫ + b
  grad_f_eq_integral : ∀ x ∈ closedBallR n R,
    ∇ f x = (∫ p : SampleParam n,
      (g p * reluStep (⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫ - p.2)) •
        (p.1 : EuclideanSpace ℝ (Fin n))
      ∂sampleBaseMeasure n R) + a

end Papers.arxiv_2410_05071
