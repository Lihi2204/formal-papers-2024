module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, Dimitra I. Kaklamani, Iakovos S. Venieris, "Achievable Rate
   Optimization for Large Stacked Intelligent Metasurfaces Based on Statistical CSI",
   arXiv:2405.18920 (v1), https://arxiv.org/abs/2405.18920v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2405_18920.SpatialCorrelation

import Mathlib.Probability.Independence.Integration

/-!
# Downlink Data Transmission and Achievable SINR (Section III, Proposition 1)

Formalizes Section III (`\label{PerformanceAnalysis}`, Eqs. (5)–(11) & Prop. 1) of
`arXiv:2405.18920v1`:
1. Effective channel `effectiveChannel`, outer matrix `beamOuterMatrix`, trace identities, and PSD
   trace reality/non-negativity (`trace_beamOuterMatrix_mul_posSemidef_*`).
2. Received signal `downlinkReceivedSignal` (Eq. (5)), `sumSpectralEfficiency` (Eq. (6)), UatF
   splitting (`uatfDesiredSignal`, `uatfEffectiveNoise`), uncorrelatedness, and Eq. (7)
   (`uatfSINR_eq_desired_div_effectiveNoiseVar` and `IndepFun` corollary).
3. Closed-form SINR (`sinrNumerator`, `sinrDenominator`, `closedFormSINR`), power constraints
   (`IsFeasiblePowerEq`, `IsFeasiblePowerLe`), and Prop. 1 (`proposition_DLSINR` from
   `HasLaw h_NLoS (properComplexGaussianMeasure 0 R) μ` + `R.PosSemidef`, plus `_of_moments`).
4. Non-degenerate intended-domain witness `intendedDomain_proposition_DLSINR_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2405_18920

open Matrix Complex MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators ComplexOrder

/-! ### 1. Effective Channel, Rank-One Beam Matrix, and PSD Trace Positivity -/

/-- Effective downlink channel $\mathbf{h}_k^{\mathsf{H}} \mathbf{G} \mathbf{w}_i^1 \in
\mathbb{C}$ (`LargeSIMRateDouble.tex:157,170`). -/
def effectiveChannel {N : ℕ} (h_k : Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (w_i : Fin N → ℂ) : ℂ := star h_k ⬝ᵥ (G *ᵥ w_i)

theorem effectiveChannel_def {N : ℕ} (h_k : Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (w_i : Fin N → ℂ) : effectiveChannel h_k G w_i = star h_k ⬝ᵥ (G *ᵥ w_i) := rfl

private lemma continuous_effectiveChannel {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ)
    (w_i : Fin N → ℂ) : Continuous fun h : Fin N → ℂ ↦ effectiveChannel h G w_i := by
  simp only [effectiveChannel_def, dotProduct]; fun_prop

/-- Rank-one outer product $\mathbf{G} \mathbf{w}_i^1 (\mathbf{w}_i^1)^{\mathsf{H}}
\mathbf{G}^{\mathsf{H}} \in \mathbb{C}^{N \times N}$ (`LargeSIMRateDouble.tex:178,190`). -/
def beamOuterMatrix {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ := Matrix.vecMulVec (G *ᵥ w_i) (star (G *ᵥ w_i))

@[simp] theorem beamOuterMatrix_apply {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ)
    (m n : Fin N) : beamOuterMatrix G w_i m n = (G *ᵥ w_i) m * star ((G *ᵥ w_i) n) := rfl

@[simp] theorem beamOuterMatrix_conjTranspose {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ)
    (w_i : Fin N → ℂ) : (beamOuterMatrix G w_i)ᴴ = beamOuterMatrix G w_i := by
  ext m n; simp [Matrix.conjTranspose_apply, mul_comm]

/-- Vector-trace identity $\mathbf{x}^{\mathsf{H}} \mathbf{y} =
\mathrm{tr}(\mathbf{y} \mathbf{x}^{\mathsf{H}})$ (`LargeSIMRateDouble.tex:194`). -/
theorem conjTranspose_dotProduct_eq_trace_vecMulVec {N : ℕ} (x y : Fin N → ℂ) :
    star x ⬝ᵥ y = (Matrix.vecMulVec y (star x)).trace := by
  simp only [dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma conjTranspose_dotProduct_vecMulVec_self {N : ℕ} (h_k u : Fin N → ℂ) :
    star h_k ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ h_k) =
      (star h_k ⬝ᵥ u) * star (star h_k ⬝ᵥ u) := by
  simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul,
    star_star]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_self_mul_vecMulVec_self {N : ℕ} (h_k u : Fin N → ℂ) :
    Matrix.vecMulVec (Matrix.vecMulVec u (star u) *ᵥ h_k) (star h_k) =
      Matrix.vecMulVec u (star u) * Matrix.vecMulVec h_k (star h_k) := by
  ext m n; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, mulVec, dotProduct,
    Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Quadratic form $\mathbf{h}_k^{\mathsf{H}} \mathbf{G} \mathbf{w}_i^1 (\mathbf{w}_i^1)^
{\mathsf{H}} \mathbf{G}^{\mathsf{H}} \mathbf{h}_k = |\mathbf{h}_k^{\mathsf{H}} \mathbf{G}
\mathbf{w}_i^1|^2$ (`LargeSIMRateDouble.tex:178,192`). -/
theorem quadraticForm_beamOuterMatrix_eq_normSq {N : ℕ} (h_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    star h_k ⬝ᵥ (beamOuterMatrix G w_i *ᵥ h_k) =
      (Complex.normSq (effectiveChannel h_k G w_i) : ℂ) := by
  unfold beamOuterMatrix effectiveChannel
  rw [conjTranspose_dotProduct_vecMulVec_self, RCLike.star_def, Complex.mul_conj]

@[simp] theorem quadraticForm_beamOuterMatrix_re {N : ℕ} (h_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    (star h_k ⬝ᵥ (beamOuterMatrix G w_i *ᵥ h_k)).re =
      Complex.normSq (effectiveChannel h_k G w_i) := by
  rw [quadraticForm_beamOuterMatrix_eq_normSq, Complex.ofReal_re]

/-- Trace rewrite of $|\mathbf{h}_k^{\mathsf{H}} \mathbf{G} \mathbf{w}_i^1|^2$ in Eq. (10)
(`LargeSIMRateDouble.tex:190`). -/
theorem normSq_effectiveChannel_eq_trace {N : ℕ} (h_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    (Complex.normSq (effectiveChannel h_k G w_i) : ℂ) =
      (beamOuterMatrix G w_i * Matrix.vecMulVec h_k (star h_k)).trace := by
  rw [← quadraticForm_beamOuterMatrix_eq_normSq, conjTranspose_dotProduct_eq_trace_vecMulVec]
  unfold beamOuterMatrix; rw [vecMulVec_self_mul_vecMulVec_self]

/-- Trace-to-quadratic-form identity $\mathrm{tr}(\mathbf{G}\mathbf{w}_i^1(\mathbf{w}_i^1)^
{\mathsf{H}}\mathbf{G}^{\mathsf{H}}\mathbf{R}) = (\mathbf{G}\mathbf{w}_i^1)^{\mathsf{H}}
\mathbf{R} (\mathbf{G}\mathbf{w}_i^1)$. -/
theorem trace_beamOuterMatrix_mul_eq_dotProduct_mulVec {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ)
    (w_i : Fin N → ℂ) (R : Matrix (Fin N) (Fin N) ℂ) :
    (beamOuterMatrix G w_i * R).trace = star (G *ᵥ w_i) ⬝ᵥ (R *ᵥ (G *ᵥ w_i)) := by
  let u := G *ᵥ w_i
  change (Matrix.vecMulVec u (star u) * R).trace = star u ⬝ᵥ (R *ᵥ u)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Imaginary part of $\mathrm{tr}(\mathbf{G}\mathbf{w}_i^1(\mathbf{w}_i^1)^{\mathsf{H}}
\mathbf{G}^{\mathsf{H}} \mathbf{R})$ vanishes for $\mathbf{R} \succeq \mathbf{0}$. -/
theorem trace_beamOuterMatrix_mul_posSemidef_im_zero {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ)
    (w_i : Fin N → ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) :
    ((beamOuterMatrix G w_i * R).trace).im = 0 := by
  rw [trace_beamOuterMatrix_mul_eq_dotProduct_mulVec]
  exact (Complex.nonneg_iff.mp (hR.dotProduct_mulVec_nonneg (G *ᵥ w_i))).2.symm

/-- Non-negativity of $\mathrm{Re}\,\mathrm{tr}(\mathbf{G}\mathbf{w}_i^1
(\mathbf{w}_i^1)^{\mathsf{H}} \mathbf{G}^{\mathsf{H}} \mathbf{R})$ for
$\mathbf{R} \succeq \mathbf{0}$. -/
theorem trace_beamOuterMatrix_mul_posSemidef_nonneg {N : ℕ} (G : Matrix (Fin N) (Fin N) ℂ)
    (w_i : Fin N → ℂ) {R : Matrix (Fin N) (Fin N) ℂ} (hR : R.PosSemidef) :
    0 ≤ ((beamOuterMatrix G w_i * R).trace).re := by
  rw [trace_beamOuterMatrix_mul_eq_dotProduct_mulVec]
  exact (Complex.nonneg_iff.mp (hR.dotProduct_mulVec_nonneg (G *ᵥ w_i))).1

/-! ### 2. Downlink Received Signal (Eq. (5)), UatF Decomposition, and Eq. (7) -/

private lemma integrable_star {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f μ) : Integrable (fun ω ↦ star (f ω)) μ :=
  (Complex.conjCLE.toContinuousLinearMap).integrable_comp hf

/-- Downlink received signal $y_k = \mathbf{h}_k^{\mathsf{H}} \mathbf{G} \sum_{i=1}^K
\mathbf{w}_i^1 \sqrt{p_i} x_i + n_k$ (`LargeSIMRateDouble.tex:157`, Eq. (5)). -/
noncomputable def downlinkReceivedSignal {K N : ℕ} (h_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (p : Fin K → ℝ)
    (x : Fin K → ℂ) (n_k : ℂ) : ℂ :=
  star h_k ⬝ᵥ (G *ᵥ ∑ i : Fin K, ((Real.sqrt (p i) : ℝ) : ℂ) • (x i • w i)) + n_k

theorem downlinkReceivedSignal_def {K N : ℕ} (h_k : Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (p : Fin K → ℝ) (x : Fin K → ℂ) (n_k : ℂ) :
    downlinkReceivedSignal h_k G w p x n_k =
      star h_k ⬝ᵥ (G *ᵥ ∑ i : Fin K, ((Real.sqrt (p i) : ℝ) : ℂ) • (x i • w i)) + n_k := rfl

private lemma downlinkReceivedSignal_eq_sum {K N : ℕ} (h_k : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (p : Fin K → ℝ)
    (x : Fin K → ℂ) (n_k : ℂ) : downlinkReceivedSignal h_k G w p x n_k =
      (∑ i : Fin K, ((Real.sqrt (p i) : ℝ) : ℂ) * effectiveChannel h_k G (w i) * x i) + n_k := by
  simp only [downlinkReceivedSignal_def, effectiveChannel_def, Matrix.mulVec_sum,
    dotProduct_sum, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Decomposition of $y_k$ into desired term, inter-user interference ($i \ne k$), and $n_k$. -/
theorem downlinkReceivedSignal_decomp {K N : ℕ} (h_k : Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (p : Fin K → ℝ) (x : Fin K → ℂ) (n_k : ℂ) (k : Fin K) :
    downlinkReceivedSignal h_k G w p x n_k =
      ((Real.sqrt (p k) : ℝ) : ℂ) * x k * effectiveChannel h_k G (w k) +
      (∑ i ∈ Finset.univ.erase k,
        ((Real.sqrt (p i) : ℝ) : ℂ) * x i * effectiveChannel h_k G (w i)) + n_k := by
  rw [downlinkReceivedSignal_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have he : (∑ i ∈ Finset.univ.erase k, ((Real.sqrt (p i) : ℝ) : ℂ) *
      effectiveChannel h_k G (w i) * x i) = ∑ i ∈ Finset.univ.erase k,
      ((Real.sqrt (p i) : ℝ) : ℂ) * x i * effectiveChannel h_k G (w i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [he]; ring

/-- Downlink achievable sum spectral efficiency $\mathrm{SE} = \sum_{k=1}^K \log_2(1 + \gamma_k)$
(`LargeSIMRateDouble.tex:166`, Eq. (6)). -/
noncomputable def sumSpectralEfficiency {K : ℕ} (γ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.logb 2 (1 + γ k)

theorem sumSpectralEfficiency_def {K : ℕ} (γ : Fin K → ℝ) :
    sumSpectralEfficiency γ = ∑ k : Fin K, Real.logb 2 (1 + γ k) := rfl

theorem sumSpectralEfficiency_nonneg {K : ℕ} {γ : Fin K → ℝ} (hγ : ∀ k : Fin K, 0 ≤ γ k) :
    0 ≤ sumSpectralEfficiency γ :=
  Finset.sum_nonneg fun k _ ↦ Real.logb_nonneg (by norm_num) (by linarith [hγ k])

/-- Use-and-then-Forget (UatF) downlink SINR $\gamma_k$ (`LargeSIMRateDouble.tex:170`, Eq. (7)). -/
noncomputable def uatfSINR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K N : ℕ}
    (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (p : Fin K → ℝ) (σ_k : ℝ) (k : Fin K) : ℝ :=
  let meanSq := Complex.normSq (∫ ω, effectiveChannel (h_k ω) G (w k) ∂μ)
  let secondMom (i : Fin K) := ∫ ω, Complex.normSq (effectiveChannel (h_k ω) G (w i)) ∂μ
  (p k * meanSq) / ((∑ i : Fin K, p i * secondMom i) - p k * meanSq + σ_k ^ 2)

/-- Average effective channel $\mathbb{E}\{\mathbf{h}_k^{\mathsf{H}} \mathbf{G} \mathbf{w}_k^1\}$
assumed known at UE $k$ (`LargeSIMRateDouble.tex:170-172`). -/
noncomputable def uatfMeanGain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w_k : Fin N → ℂ) : ℂ :=
  ∫ ω, effectiveChannel (h_k ω) G w_k ∂μ

/-- UatF desired signal $\sqrt{p_k}\, \mathbb{E}\{\mathbf{h}_k^{\mathsf{H}} \mathbf{G}
\mathbf{w}_k^1\} x_k$ (`LargeSIMRateDouble.tex:157,168-172`). -/
noncomputable def uatfDesiredSignal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K N : ℕ}
    (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (p : Fin K → ℝ) (x : Fin K → Ω → ℂ) (k : Fin K) (ω : Ω) : ℂ :=
  ((Real.sqrt (p k) : ℝ) : ℂ) * uatfMeanGain μ h_k G (w k) * x k ω

/-- UatF effective noise $v_k = y_k - \mathrm{DS}_k$ (`LargeSIMRateDouble.tex:157,170`). -/
noncomputable def uatfEffectiveNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K N : ℕ}
    (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (p : Fin K → ℝ) (x : Fin K → Ω → ℂ) (n_k : Ω → ℂ) (k : Fin K) (ω : Ω) : ℂ :=
  downlinkReceivedSignal (h_k ω) G w p (fun i ↦ x i ω) (n_k ω) -
    uatfDesiredSignal μ h_k G w p x k ω

/-- Exact UatF splitting of Eq. (5): $y_k(\omega) = \mathrm{DS}_k(\omega) + v_k(\omega)$. -/
theorem downlinkReceivedSignal_eq_uatfDesired_add_effectiveNoise {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {K N : ℕ} (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (p : Fin K → ℝ) (x : Fin K → Ω → ℂ) (n_k : Ω → ℂ) (k : Fin K)
    (ω : Ω) : downlinkReceivedSignal (h_k ω) G w p (fun i ↦ x i ω) (n_k ω) =
      uatfDesiredSignal μ h_k G w p x k ω + uatfEffectiveNoise μ h_k G w p x n_k k ω := by
  unfold uatfEffectiveNoise; ring

/-- Three-part UatF effective noise decomposition: channel uncertainty, interference, and $n_k$. -/
theorem uatfEffectiveNoise_decomp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K N : ℕ}
    (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (p : Fin K → ℝ) (x : Fin K → Ω → ℂ) (n_k : Ω → ℂ) (k : Fin K) (ω : Ω) :
    uatfEffectiveNoise μ h_k G w p x n_k k ω =
      ((Real.sqrt (p k) : ℝ) : ℂ) *
          (effectiveChannel (h_k ω) G (w k) - uatfMeanGain μ h_k G (w k)) * x k ω +
        (∑ i ∈ Finset.univ.erase k,
          ((Real.sqrt (p i) : ℝ) : ℂ) * effectiveChannel (h_k ω) G (w i) * x i ω) + n_k ω := by
  unfold uatfEffectiveNoise uatfDesiredSignal
  rw [downlinkReceivedSignal_decomp (h_k ω) G w p (fun i ↦ x i ω) (n_k ω) k]
  have he : (∑ i ∈ Finset.univ.erase k, ((Real.sqrt (p i) : ℝ) : ℂ) * x i ω *
      effectiveChannel (h_k ω) G (w i)) = ∑ i ∈ Finset.univ.erase k,
      ((Real.sqrt (p i) : ℝ) : ℂ) * effectiveChannel (h_k ω) G (w i) * x i ω :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [he]; ring

private lemma uatfEffectiveNoise_mul_star_decomp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K N : ℕ} (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (p : Fin K → ℝ) (x : Fin K → Ω → ℂ) (n_k : Ω → ℂ) (k : Fin K) :
    (fun ω ↦ uatfEffectiveNoise μ h_k G w p x n_k k ω * star (x k ω)) =
      fun ω ↦ ((∑ i : Fin K, ((Real.sqrt (p i) : ℝ) : ℂ) *
          (effectiveChannel (h_k ω) G (w i) * (x i ω * star (x k ω)))) -
        ((Real.sqrt (p k) : ℝ) : ℂ) * uatfMeanGain μ h_k G (w k) * (x k ω * star (x k ω))) +
        n_k ω * star (x k ω) := funext fun ω ↦ by
  simp only [uatfEffectiveNoise, uatfDesiredSignal, downlinkReceivedSignal_eq_sum]
  rw [sub_mul, add_mul, add_sub_right_comm, Finset.sum_mul]; congr 2
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

private lemma integrable_uatfEffectiveNoise_mul_star {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {K N : ℕ} (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (p : Fin K → ℝ) (x : Fin K → Ω → ℂ) (n_k : Ω → ℂ) (k : Fin K)
    (hint_hx : ∀ i, Integrable (fun ω ↦ effectiveChannel (h_k ω) G (w i) *
      (x i ω * star (x k ω))) μ) (hint_xk : Integrable (fun ω ↦ x k ω * star (x k ω)) μ)
    (hint_nx : Integrable (fun ω ↦ n_k ω * star (x k ω)) μ) :
    Integrable (fun ω ↦ uatfEffectiveNoise μ h_k G w p x n_k k ω * star (x k ω)) μ := by
  rw [uatfEffectiveNoise_mul_star_decomp]
  exact ((integrable_finsetSum _ fun i _ ↦ (hint_hx i).const_mul _).sub
    (hint_xk.const_mul _)).add hint_nx

/-- Uncorrelatedness of UatF effective noise $v_k$ with $x_k$:
$\mathbb{E}\{v_k \overline{x_k}\} = 0$. -/
theorem uatfEffectiveNoise_uncorrelated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K N : ℕ} (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    (p : Fin K → ℝ) (x : Fin K → Ω → ℂ) (n_k : Ω → ℂ) (k : Fin K)
    (hint_hx : ∀ i, Integrable (fun ω ↦ effectiveChannel (h_k ω) G (w i) *
      (x i ω * star (x k ω))) μ) (hint_xk : Integrable (fun ω ↦ x k ω * star (x k ω)) μ)
    (hint_nx : Integrable (fun ω ↦ n_k ω * star (x k ω)) μ)
    (h_hx_factor : ∀ i, ∫ ω, effectiveChannel (h_k ω) G (w i) * (x i ω * star (x k ω)) ∂μ =
      (∫ ω, effectiveChannel (h_k ω) G (w i) ∂μ) * ∫ ω, x i ω * star (x k ω) ∂μ)
    (h_x_cov : ∀ i, ∫ ω, x i ω * star (x k ω) ∂μ = if i = k then 1 else 0)
    (h_nx_zero : ∫ ω, n_k ω * star (x k ω) ∂μ = 0) :
    ∫ ω, uatfEffectiveNoise μ h_k G w p x n_k k ω * star (x k ω) ∂μ = 0 := by
  let f1 (ω : Ω) := ∑ i : Fin K, ((Real.sqrt (p i) : ℝ) : ℂ) *
    (effectiveChannel (h_k ω) G (w i) * (x i ω * star (x k ω)))
  let f2 (ω : Ω) := ((Real.sqrt (p k) : ℝ) : ℂ) * uatfMeanGain μ h_k G (w k) *
    (x k ω * star (x k ω))
  have hint1 : Integrable f1 μ := integrable_finsetSum _ fun i _ ↦ (hint_hx i).const_mul _
  have hint2 : Integrable f2 μ := hint_xk.const_mul _
  have hint12 : Integrable (fun ω ↦ f1 ω - f2 ω) μ := hint1.sub hint2
  have hterm (i : Fin K) : ∫ ω, ((Real.sqrt (p i) : ℝ) : ℂ) *
      (effectiveChannel (h_k ω) G (w i) * (x i ω * star (x k ω))) ∂μ =
      if i = k then ((Real.sqrt (p k) : ℝ) : ℂ) * uatfMeanGain μ h_k G (w k) else 0 := by
    rw [integral_const_mul, h_hx_factor i, h_x_cov i]
    split_ifs with hik <;> simp [uatfMeanGain, hik]
  have hxk1 : ∫ ω, x k ω * star (x k ω) ∂μ = 1 := by rw [h_x_cov k]; simp
  rw [uatfEffectiveNoise_mul_star_decomp]
  change ∫ ω, (f1 ω - f2 ω) + n_k ω * star (x k ω) ∂μ = 0
  rw [integral_add hint12 hint_nx, integral_sub hint1 hint2,
    integral_finsetSum _ fun i _ ↦ (hint_hx i).const_mul _, integral_const_mul, h_nx_zero,
    add_zero, Finset.sum_congr rfl fun i _ ↦ hterm i, hxk1, mul_one]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]

/-- Desired signal variance $\mathbb{E}\{|\mathrm{DS}_k|^2\} =
p_k |\mathbb{E}\{\mathbf{h}_k^{\mathsf{H}} \mathbf{G} \mathbf{w}_k^1\}|^2$. -/
theorem integral_normSq_uatfDesiredSignal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K N : ℕ} (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    {p : Fin K → ℝ} {k : Fin K} (hp : 0 ≤ p k) (x : Fin K → Ω → ℂ)
    (hx_var : ∫ ω, Complex.normSq (x k ω) ∂μ = 1) :
    ∫ ω, Complex.normSq (uatfDesiredSignal μ h_k G w p x k ω) ∂μ =
      p k * Complex.normSq (uatfMeanGain μ h_k G (w k)) := by
  have hfun : (fun ω ↦ Complex.normSq (uatfDesiredSignal μ h_k G w p x k ω)) =
      fun ω ↦ (p k * Complex.normSq (uatfMeanGain μ h_k G (w k))) * Complex.normSq (x k ω) :=
    funext fun _ ↦ by
      simp only [uatfDesiredSignal, map_mul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt hp]
  rw [hfun, integral_const_mul, hx_var, mul_one]

/-- Exact variance of the UatF effective noise $v_k$ (`LargeSIMRateDouble.tex:170`). -/
theorem integral_normSq_uatfEffectiveNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K N : ℕ} (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i) (x : Fin K → Ω → ℂ) (n_k : Ω → ℂ) (σ_k : ℝ) (k : Fin K)
    (hint_hhxx : ∀ i j, Integrable (fun ω ↦ effectiveChannel (h_k ω) G (w i) *
      star (effectiveChannel (h_k ω) G (w j)) * (x i ω * star (x j ω))) μ)
    (h_hhxx_factor : ∀ i j, ∫ ω, effectiveChannel (h_k ω) G (w i) *
        star (effectiveChannel (h_k ω) G (w j)) * (x i ω * star (x j ω)) ∂μ =
      (∫ ω, effectiveChannel (h_k ω) G (w i) *
        star (effectiveChannel (h_k ω) G (w j)) ∂μ) * ∫ ω, x i ω * star (x j ω) ∂μ)
    (hint_hx : ∀ i, Integrable (fun ω ↦ effectiveChannel (h_k ω) G (w i) *
      (x i ω * star (x k ω))) μ)
    (h_hx_factor : ∀ i, ∫ ω, effectiveChannel (h_k ω) G (w i) * (x i ω * star (x k ω)) ∂μ =
      (∫ ω, effectiveChannel (h_k ω) G (w i) ∂μ) * ∫ ω, x i ω * star (x k ω) ∂μ)
    (hint_xk : Integrable (fun ω ↦ x k ω * star (x k ω)) μ)
    (h_x_cov : ∀ i j, ∫ ω, x i ω * star (x j ω) ∂μ = if i = j then 1 else 0)
    (hint_n_sq : Integrable (fun ω ↦ Complex.normSq (n_k ω)) μ)
    (h_n_var : ∫ ω, Complex.normSq (n_k ω) ∂μ = σ_k ^ 2)
    (hint_sig_n : ∀ i, Integrable (fun ω ↦ effectiveChannel (h_k ω) G (w i) *
      x i ω * star (n_k ω)) μ)
    (h_sig_n_zero : ∀ i, ∫ ω, effectiveChannel (h_k ω) G (w i) * x i ω * star (n_k ω) ∂μ = 0)
    (hint_nx : Integrable (fun ω ↦ n_k ω * star (x k ω)) μ)
    (h_nx_zero : ∫ ω, n_k ω * star (x k ω) ∂μ = 0) :
    ∫ ω, Complex.normSq (uatfEffectiveNoise μ h_k G w p x n_k k ω) ∂μ =
      (∑ i : Fin K, p i * ∫ ω, Complex.normSq (effectiveChannel (h_k ω) G (w i)) ∂μ) -
        p k * Complex.normSq (uatfMeanGain μ h_k G (w k)) + σ_k ^ 2 := by
  let m_k := uatfMeanGain μ h_k G (w k)
  let S (ω : Ω) := ∑ i : Fin K,
    ((Real.sqrt (p i) : ℝ) : ℂ) * effectiveChannel (h_k ω) G (w i) * x i ω
  let D (ω : Ω) := uatfDesiredSignal μ h_k G w p x k ω
  let v (ω : Ω) := uatfEffectiveNoise μ h_k G w p x n_k k ω
  let T_SS (ω : Ω) := ∑ i : Fin K, ∑ j : Fin K, ((Real.sqrt (p i) * Real.sqrt (p j) : ℝ) : ℂ) *
    (effectiveChannel (h_k ω) G (w i) * star (effectiveChannel (h_k ω) G (w j)) *
      (x i ω * star (x j ω)))
  let T_Sn (ω : Ω) := ∑ i : Fin K, ((Real.sqrt (p i) : ℝ) : ℂ) *
    (effectiveChannel (h_k ω) G (w i) * x i ω * star (n_k ω))
  let T_DD (ω : Ω) := ((p k * Complex.normSq m_k : ℝ) : ℂ) * (x k ω * star (x k ω))
  let T_vD (ω : Ω) := (((Real.sqrt (p k) : ℝ) : ℂ) * star m_k) * (v ω * star (x k ω))
  let Y1 (ω : Ω) := T_SS ω + (T_Sn ω + star (T_Sn ω))
  let Y (ω : Ω) := Y1 ω + (Complex.normSq (n_k ω) : ℂ)
  have hexp : (fun ω ↦ (Complex.normSq (v ω) : ℂ)) =
      fun ω ↦ (Y ω - T_vD ω - star (T_vD ω)) - T_DD ω := funext fun ω ↦ by
    have hv : v ω = (S ω + n_k ω) - D ω := by
      simp [v, D, uatfEffectiveNoise, S, downlinkReceivedSignal_eq_sum]
    have hSS : S ω * star (S ω) = T_SS ω := by
      simp only [S, T_SS, star_sum, star_mul, RCLike.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul]
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hSn : S ω * star (n_k ω) = T_Sn ω := by
      simp only [S, T_Sn, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hy : (S ω + n_k ω) * star (S ω + n_k ω) = Y ω := by
      have hSn' : n_k ω * star (S ω) = star (T_Sn ω) := by
        rw [← hSn, star_mul, star_star, mul_comm]
      have hnn : n_k ω * star (n_k ω) = (Complex.normSq (n_k ω) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj]
      calc (S ω + n_k ω) * star (S ω + n_k ω)
          = S ω * star (S ω) + (S ω * star (n_k ω) + n_k ω * star (S ω)) +
              n_k ω * star (n_k ω) := by simp only [star_add]; ring
        _ = Y ω := by simp only [Y, Y1]; rw [hSS, hSn, hSn', hnn]
    have hDD : D ω * star (D ω) = T_DD ω := by
      have hsq : ((Real.sqrt (p k) : ℝ) : ℂ) * ((Real.sqrt (p k) : ℝ) : ℂ) = (p k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp k)]
      have hm : m_k * star m_k = (Complex.normSq m_k : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj]
      calc D ω * star (D ω)
          = (((Real.sqrt (p k) : ℝ) : ℂ) * ((Real.sqrt (p k) : ℝ) : ℂ)) * (m_k * star m_k) *
              (x k ω * star (x k ω)) := by
            simp only [D, uatfDesiredSignal, star_mul, RCLike.star_def, Complex.conj_ofReal]; ring
        _ = T_DD ω := by simp only [T_DD, Complex.ofReal_mul, hsq, hm]
    have hvD : v ω * star (D ω) = T_vD ω := by
      simp only [T_vD, D, uatfDesiredSignal, star_mul, RCLike.star_def, Complex.conj_ofReal]; ring
    rw [← Complex.mul_conj, ← RCLike.star_def, ← hy, ← hvD, ← hDD, hv]
    simp only [star_mul, star_star, star_sub]; ring
  have hint_SS : Integrable T_SS μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint_hhxx i j).const_mul _
  have hint_Sn : Integrable T_Sn μ := integrable_finsetSum _ fun i _ ↦ (hint_sig_n i).const_mul _
  have hint_Sn2 : Integrable (fun ω ↦ T_Sn ω + star (T_Sn ω)) μ :=
    hint_Sn.add (integrable_star hint_Sn)
  have hint_n_c : Integrable (fun ω ↦ (Complex.normSq (n_k ω) : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp hint_n_sq
  have hint_y1 : Integrable Y1 μ := hint_SS.add hint_Sn2
  have hint_y : Integrable Y μ := hint_y1.add hint_n_c
  have hint_vD : Integrable T_vD μ :=
    (integrable_uatfEffectiveNoise_mul_star μ h_k G w p x n_k k hint_hx hint_xk hint_nx).const_mul _
  have hint_yvD : Integrable (fun ω ↦ Y ω - T_vD ω) μ := hint_y.sub hint_vD
  have hint_yvDD : Integrable (fun ω ↦ Y ω - T_vD ω - star (T_vD ω)) μ :=
    hint_yvD.sub (integrable_star hint_vD)
  have hint_DD : Integrable T_DD μ := hint_xk.const_mul _
  have hI_SS : ∫ ω, T_SS ω ∂μ = ∑ i : Fin K,
      (p i : ℂ) * ∫ ω, (Complex.normSq (effectiveChannel (h_k ω) G (w i)) : ℂ) ∂μ := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint_hhxx i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint_hhxx i j).const_mul _]
    have hinner (j : Fin K) : ∫ ω, ((Real.sqrt (p i) * Real.sqrt (p j) : ℝ) : ℂ) *
        (effectiveChannel (h_k ω) G (w i) * star (effectiveChannel (h_k ω) G (w j)) *
          (x i ω * star (x j ω))) ∂μ = if i = j then (p i : ℂ) *
        ∫ ω, (Complex.normSq (effectiveChannel (h_k ω) G (w i)) : ℂ) ∂μ else 0 := by
      rw [integral_const_mul, h_hhxx_factor i j, h_x_cov i j]
      split_ifs with hij
      · subst hij; rw [Real.mul_self_sqrt (hp i), mul_one]; congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only; rw [RCLike.star_def, Complex.mul_conj])
      · simp
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hI_Sn : ∫ ω, T_Sn ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ (hint_sig_n i).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, h_sig_n_zero i, mul_zero]
  have hI_Sn2 : ∫ ω, (T_Sn ω + star (T_Sn ω)) ∂μ = 0 := by
    rw [integral_add hint_Sn (integrable_star hint_Sn), hI_Sn, RCLike.star_def, integral_conj,
      hI_Sn, map_zero, add_zero]
  have hI_vD : ∫ ω, T_vD ω ∂μ = 0 := by
    rw [integral_const_mul, uatfEffectiveNoise_uncorrelated μ h_k G w p x n_k k hint_hx hint_xk
      hint_nx h_hx_factor (fun i ↦ h_x_cov i k) h_nx_zero, mul_zero]
  have hI_DD : ∫ ω, T_DD ω ∂μ = (p k * Complex.normSq m_k : ℂ) := by
    rw [integral_const_mul, show ∫ ω, x k ω * star (x k ω) ∂μ = 1 by rw [h_x_cov k k]; simp,
      mul_one, Complex.ofReal_mul]
  have hcomb : ∫ ω, (Complex.normSq (v ω) : ℂ) ∂μ =
      (((∑ i : Fin K, p i * ∫ ω, Complex.normSq (effectiveChannel (h_k ω) G (w i)) ∂μ) -
        p k * Complex.normSq m_k + σ_k ^ 2 : ℝ) : ℂ) := by
    rw [hexp, integral_sub hint_yvDD hint_DD, integral_sub hint_yvD (integrable_star hint_vD),
      integral_sub hint_y hint_vD, integral_add hint_y1 hint_n_c, integral_add hint_SS hint_Sn2,
      hI_SS, hI_Sn2, hI_vD, RCLike.star_def, integral_conj, hI_vD, map_zero, hI_DD,
      integral_complex_ofReal, h_n_var]
    simp_rw [integral_complex_ofReal]; push_cast; ring
  have hre := congrArg Complex.re hcomb
  rwa [integral_complex_ofReal, Complex.ofReal_re, Complex.ofReal_re] at hre

/-- Derivation of UatF SINR Eq. (7) from Eq. (5):
$\gamma_k = \mathbb{E}\{|\mathrm{DS}_k|^2\} / \mathbb{E}\{|v_k|^2\}$. -/
theorem uatfSINR_eq_desired_div_effectiveNoiseVar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K N : ℕ} (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i) (x : Fin K → Ω → ℂ) (n_k : Ω → ℂ) (σ_k : ℝ) (k : Fin K)
    (hint_hhxx : ∀ i j, Integrable (fun ω ↦ effectiveChannel (h_k ω) G (w i) *
      star (effectiveChannel (h_k ω) G (w j)) * (x i ω * star (x j ω))) μ)
    (h_hhxx_factor : ∀ i j, ∫ ω, effectiveChannel (h_k ω) G (w i) *
        star (effectiveChannel (h_k ω) G (w j)) * (x i ω * star (x j ω)) ∂μ =
      (∫ ω, effectiveChannel (h_k ω) G (w i) *
        star (effectiveChannel (h_k ω) G (w j)) ∂μ) * ∫ ω, x i ω * star (x j ω) ∂μ)
    (hint_hx : ∀ i, Integrable (fun ω ↦ effectiveChannel (h_k ω) G (w i) *
      (x i ω * star (x k ω))) μ)
    (h_hx_factor : ∀ i, ∫ ω, effectiveChannel (h_k ω) G (w i) * (x i ω * star (x k ω)) ∂μ =
      (∫ ω, effectiveChannel (h_k ω) G (w i) ∂μ) * ∫ ω, x i ω * star (x k ω) ∂μ)
    (hint_xk : Integrable (fun ω ↦ x k ω * star (x k ω)) μ)
    (h_x_cov : ∀ i j, ∫ ω, x i ω * star (x j ω) ∂μ = if i = j then 1 else 0)
    (hint_n_sq : Integrable (fun ω ↦ Complex.normSq (n_k ω)) μ)
    (h_n_var : ∫ ω, Complex.normSq (n_k ω) ∂μ = σ_k ^ 2)
    (hint_sig_n : ∀ i, Integrable (fun ω ↦ effectiveChannel (h_k ω) G (w i) *
      x i ω * star (n_k ω)) μ)
    (h_sig_n_zero : ∀ i, ∫ ω, effectiveChannel (h_k ω) G (w i) * x i ω * star (n_k ω) ∂μ = 0)
    (hint_nx : Integrable (fun ω ↦ n_k ω * star (x k ω)) μ)
    (h_nx_zero : ∫ ω, n_k ω * star (x k ω) ∂μ = 0) :
    uatfSINR μ h_k G w p σ_k k =
      (∫ ω, Complex.normSq (uatfDesiredSignal μ h_k G w p x k ω) ∂μ) /
        (∫ ω, Complex.normSq (uatfEffectiveNoise μ h_k G w p x n_k k ω) ∂μ) := by
  have hxk_var : ∫ ω, Complex.normSq (x k ω) ∂μ = 1 := by
    have h : (fun ω ↦ (Complex.normSq (x k ω) : ℂ)) = fun ω ↦ x k ω * star (x k ω) :=
      funext fun ω ↦ by rw [RCLike.star_def, Complex.mul_conj]
    have hre := congrArg Complex.re (show ∫ ω, (Complex.normSq (x k ω) : ℂ) ∂μ = 1 by
      rw [h, h_x_cov k k]; simp)
    rwa [integral_complex_ofReal, Complex.ofReal_re, Complex.one_re] at hre
  rw [integral_normSq_uatfDesiredSignal μ h_k G w (hp k) x hxk_var,
    integral_normSq_uatfEffectiveNoise μ h_k G w hp x n_k σ_k k hint_hhxx h_hhxx_factor
      hint_hx h_hx_factor hint_xk h_x_cov hint_n_sq h_n_var hint_sig_n h_sig_n_zero hint_nx
      h_nx_zero]
  rfl

private lemma memLp_effectiveChannel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {h_k : Ω → Fin N → ℂ} (h_mem : ∀ n, MemLp (fun ω ↦ h_k ω n) 2 μ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    MemLp (fun ω ↦ effectiveChannel (h_k ω) G w_i) 2 μ := by
  have hsum := memLp_finsetSum' Finset.univ fun n _ ↦ ((h_mem n).star).const_mul ((G *ᵥ w_i) n)
  convert hsum using 1; ext ω; simp only [effectiveChannel_def, dotProduct, Finset.sum_apply,
    Pi.star_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_scalar_matrix (v : ℝ) (hv : 0 ≤ v) :
    (((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.conjTranspose_apply]
  · have hnorm : star z ⬝ᵥ (((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ z) =
        ((v * Complex.normSq (z 0) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, Pi.star_apply, mul_one]
      rw [mul_left_comm, mul_comm (star (z 0)), RCLike.star_def, Complex.mul_conj,
        ← Complex.ofReal_mul]
    rw [hnorm]; exact Complex.zero_le_real.mpr (mul_nonneg hv (Complex.normSq_nonneg _))

/-- Independence + proper complex Gaussian AWGN corollary deriving both uncorrelatedness of
$v_k$ with $x_k$ and Eq. (7) from Eq. (5). -/
theorem uatfSINR_eq_desired_div_effectiveNoiseVar_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K N : ℕ} (h_k : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ)
    {p : Fin K → ℝ} (hp : ∀ i, 0 ≤ p i) (x : Fin K → Ω → ℂ) (n_k : Ω → ℂ) (σ_k : ℝ) (k : Fin K)
    (h_mem : ∀ n, MemLp (fun ω ↦ h_k ω n) 2 μ) (hx_mem : ∀ i, MemLp (x i) 2 μ)
    (hx_mean : ∀ i, ∫ ω, x i ω ∂μ = 0) (hx_var : ∀ i, ∫ ω, Complex.normSq (x i ω) ∂μ = 1)
    (hx_indep : Pairwise fun i j ↦ x i ⟂ᵢ[μ] x j) (h_hx_indep : h_k ⟂ᵢ[μ] (fun ω i ↦ x i ω))
    (hn_law : HasLaw (fun ω (_ : Fin 1) ↦ n_k ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((σ_k ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) μ)
    (h_n_indep : (fun ω ↦ (h_k ω, fun i ↦ x i ω)) ⟂ᵢ[μ] n_k) :
    ∫ ω, uatfEffectiveNoise μ h_k G w p x n_k k ω * star (x k ω) ∂μ = 0 ∧
      uatfSINR μ h_k G w p σ_k k =
        (∫ ω, Complex.normSq (uatfDesiredSignal μ h_k G w p x k ω) ∂μ) /
          (∫ ω, Complex.normSq (uatfEffectiveNoise μ h_k G w p x n_k k ω) ∂μ) := by
  have heff_mem (i : Fin K) := memLp_effectiveChannel h_mem G (w i)
  have heff_int (i : Fin K) := (heff_mem i).integrable one_le_two
  have hx_int (i : Fin K) := (hx_mem i).integrable one_le_two
  have hint_xx (i j : Fin K) := (hx_mem i).integrable_mul (hx_mem j).star
  have hint_hh (i j : Fin K) := (heff_mem i).integrable_mul (heff_mem j).star
  have hCn := posSemidef_scalar_matrix (σ_k ^ 2) (sq_nonneg σ_k)
  have hn_int := integrable_eval_of_hasLaw_properComplexGaussian hn_law 0
  have hn_mean := integral_eval_of_hasLaw_properComplexGaussian hn_law 0
  have hnc : (fun ω ↦ (Complex.normSq (n_k ω) : ℂ)) = fun ω ↦ n_k ω * star (n_k ω) :=
    funext fun ω ↦ by rw [RCLike.star_def, Complex.mul_conj]
  have hint_n_sq : Integrable (fun ω ↦ Complex.normSq (n_k ω)) μ :=
    Complex.reCLM.integrable_comp (hnc ▸ integrable_mul_conj_of_hasLaw_properComplexGaussian hn_law
      0 0)
  have h_n_var : ∫ ω, Complex.normSq (n_k ω) ∂μ = σ_k ^ 2 := by
    have hre := congrArg Complex.re
      (hnc ▸ integral_mul_conj_of_hasLaw_properComplexGaussian hn_law hCn 0 0)
    simp only [integral_complex_ofReal, Complex.ofReal_re, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hre; exact hre
  have h_hhxx_indep (i j : Fin K) :
      (fun ω ↦ effectiveChannel (h_k ω) G (w i) * star (effectiveChannel (h_k ω) G (w j))) ⟂ᵢ[μ]
        (fun ω ↦ x i ω * star (x j ω)) :=
    h_hx_indep.comp ((continuous_effectiveChannel G (w i)).mul
      (continuous_effectiveChannel G (w j)).star).measurable
      (by fun_prop : Continuous fun y : Fin K → ℂ ↦ y i * star (y j)).measurable
  have h_hx_comp (i : Fin K) :
      (fun ω ↦ effectiveChannel (h_k ω) G (w i)) ⟂ᵢ[μ] (fun ω ↦ x i ω * star (x k ω)) :=
    h_hx_indep.comp (continuous_effectiveChannel G (w i)).measurable
      (by fun_prop : Continuous fun y : Fin K → ℂ ↦ y i * star (y k)).measurable
  have h_x_cov (i j : Fin K) : ∫ ω, x i ω * star (x j ω) ∂μ = if i = j then 1 else 0 := by
    split_ifs with hij
    · subst hij
      have hfun : (fun ω ↦ x i ω * star (x i ω)) = fun ω ↦ (Complex.normSq (x i ω) : ℂ) :=
        funext fun ω ↦ by rw [RCLike.star_def, Complex.mul_conj]
      rw [hfun, integral_complex_ofReal, hx_var i, Complex.ofReal_one]
    · have hind : x i ⟂ᵢ[μ] (fun ω ↦ star (x j ω)) :=
        (hx_indep hij).comp measurable_id (by fun_prop : Continuous (star : ℂ → ℂ)).measurable
      rw [hind.integral_fun_mul_eq_mul_integral (hx_int i).aestronglyMeasurable
        (integrable_star (hx_int j)).aestronglyMeasurable, hx_mean i, zero_mul]
  have h_sig_int (i : Fin K) : Integrable (fun ω ↦ effectiveChannel (h_k ω) G (w i) * x i ω) μ :=
    (h_hx_indep.comp (continuous_effectiveChannel G (w i)).measurable
      (continuous_apply i).measurable).integrable_mul (heff_int i) (hx_int i)
  have h_sig_n_indep (i : Fin K) :
      (fun ω ↦ effectiveChannel (h_k ω) G (w i) * x i ω) ⟂ᵢ[μ] (fun ω ↦ star (n_k ω)) := by
    have hc : Continuous fun q : (Fin N → ℂ) × (Fin K → ℂ) ↦
        effectiveChannel q.1 G (w i) * q.2 i := (continuous_effectiveChannel G (w i)).comp
      continuous_fst |>.mul ((continuous_apply i).comp continuous_snd)
    exact h_n_indep.comp hc.measurable (by fun_prop : Continuous (star : ℂ → ℂ)).measurable
  have h_nx_indep : n_k ⟂ᵢ[μ] (fun ω ↦ star (x k ω)) :=
    (h_n_indep.comp (by fun_prop : Continuous fun q : (Fin N → ℂ) × (Fin K → ℂ) ↦
      star (q.2 k)).measurable measurable_id).symm
  have hint_hx := fun i ↦ (h_hx_comp i).integrable_mul (heff_int i) (hint_xx i k)
  have h_hx_fac := fun i ↦ (h_hx_comp i).integral_fun_mul_eq_mul_integral
    (heff_int i).aestronglyMeasurable (hint_xx i k).aestronglyMeasurable
  have hint_nx := h_nx_indep.integrable_mul hn_int (integrable_star (hx_int k))
  have h_nx_zero : ∫ ω, n_k ω * star (x k ω) ∂μ = 0 := by
    rw [h_nx_indep.integral_fun_mul_eq_mul_integral hn_int.aestronglyMeasurable
      (integrable_star (hx_int k)).aestronglyMeasurable, hn_mean, zero_mul]
  refine ⟨uatfEffectiveNoise_uncorrelated μ h_k G w p x n_k k hint_hx (hint_xx k k) hint_nx
      h_hx_fac (fun i ↦ h_x_cov i k) h_nx_zero, ?_⟩
  exact uatfSINR_eq_desired_div_effectiveNoiseVar μ h_k G w hp x n_k σ_k k
    (fun i j ↦ (h_hhxx_indep i j).integrable_mul (hint_hh i j) (hint_xx i j))
    (fun i j ↦ (h_hhxx_indep i j).integral_fun_mul_eq_mul_integral
      (hint_hh i j).aestronglyMeasurable (hint_xx i j).aestronglyMeasurable)
    hint_hx h_hx_fac (hint_xx k k) h_x_cov hint_n_sq h_n_var
    (fun i ↦ (h_sig_n_indep i).integrable_mul (h_sig_int i) (integrable_star hn_int))
    (fun i ↦ by rw [(h_sig_n_indep i).integral_fun_mul_eq_mul_integral
        (h_sig_int i).aestronglyMeasurable (integrable_star hn_int).aestronglyMeasurable,
      RCLike.star_def, integral_conj, hn_mean, map_zero, mul_zero])
    hint_nx h_nx_zero

/-! ### 3. Closed-Form Statistical-CSI SINR and Power Feasibility Constraints -/

/-- Numerator $D_k = p_k \kappa_k |\mathbf{h}_{k,\mathrm{LoS}}^{\mathsf{H}} \mathbf{G}
\mathbf{w}_k^1|^2$ of Proposition 1 (`LargeSIMRateDouble.tex:178,205`). -/
noncomputable def sinrNumerator {K N : ℕ} (p κ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) : ℝ :=
  p k * κ k * Complex.normSq (effectiveChannel (h_LoS k) G (w k))

theorem sinrNumerator_def {K N : ℕ} (p κ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) :
    sinrNumerator p κ h_LoS G w k =
      p k * κ k * Complex.normSq (effectiveChannel (h_LoS k) G (w k)) := rfl

/-- Denominator $I_k$ of Proposition 1 (`LargeSIMRateDouble.tex:178,205`). -/
noncomputable def sinrDenominator {K N : ℕ} (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) : ℝ :=
  (∑ i : Fin K, p i * ((beamOuterMatrix G (w i) * R).trace).re) +
    (∑ i ∈ Finset.univ.erase k,
      p i * κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re) +
    (σ k ^ 2 * (1 + κ k)) / β k

theorem sinrDenominator_def {K N : ℕ} (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) :
    sinrDenominator p β κ σ h_LoS R G w k =
      (∑ i : Fin K, p i * ((beamOuterMatrix G (w i) * R).trace).re) +
        (∑ i ∈ Finset.univ.erase k,
          p i * κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re) +
        (σ k ^ 2 * (1 + κ k)) / β k := rfl

/-- Closed-form achievable downlink SINR $\gamma_k = D_k / I_k$
(`LargeSIMRateDouble.tex:178`, Eq. (8)). -/
noncomputable def closedFormSINR {K N : ℕ} (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) : ℝ :=
  sinrNumerator p κ h_LoS G w k / sinrDenominator p β κ σ h_LoS R G w k

theorem closedFormSINR_def {K N : ℕ} (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (R G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) :
    closedFormSINR p β κ σ h_LoS R G w k =
      sinrNumerator p κ h_LoS G w k / sinrDenominator p β κ σ h_LoS R G w k := rfl

/-- Power equality budget constraint $\sum_{i=1}^K p_i = P_{\mathrm{T}}$, $p_k \ge 0$
(`LargeSIMRateDouble.tex:211-212,294`, Eqs. (12e)–(12f)). -/
def IsFeasiblePowerEq {K : ℕ} (p : Fin K → ℝ) (P_T : ℝ) : Prop :=
  (∑ i : Fin K, p i = P_T) ∧ ∀ k : Fin K, 0 ≤ p k

@[simp] theorem isFeasiblePowerEq_iff {K : ℕ} (p : Fin K → ℝ) (P_T : ℝ) :
    IsFeasiblePowerEq p P_T ↔ (∑ i : Fin K, p i = P_T) ∧ ∀ k : Fin K, 0 ≤ p k := Iff.rfl

/-- Relaxed power budget constraint $\sum_{i=1}^K p_i \le P_{\mathrm{T}}$, $p_k \ge 0$
(`LargeSIMRateDouble.tex:161,328`, Eq. (27)). -/
def IsFeasiblePowerLe {K : ℕ} (p : Fin K → ℝ) (P_T : ℝ) : Prop :=
  (∑ i : Fin K, p i ≤ P_T) ∧ ∀ k : Fin K, 0 ≤ p k

@[simp] theorem isFeasiblePowerLe_iff {K : ℕ} (p : Fin K → ℝ) (P_T : ℝ) :
    IsFeasiblePowerLe p P_T ↔ (∑ i : Fin K, p i ≤ P_T) ∧ ∀ k : Fin K, 0 ≤ p k := Iff.rfl

theorem IsFeasiblePowerEq.to_le {K : ℕ} {p : Fin K → ℝ} {P_T : ℝ}
    (hp : IsFeasiblePowerEq p P_T) : IsFeasiblePowerLe p P_T := ⟨hp.1.le, hp.2⟩

theorem IsFeasiblePowerEq.total_nonneg {K : ℕ} {p : Fin K → ℝ} {P_T : ℝ}
    (hp : IsFeasiblePowerEq p P_T) : 0 ≤ P_T := by
  rw [← hp.1]; exact Finset.sum_nonneg fun i _ ↦ hp.2 i

/-! ### 4. Rician Moments and Proposition 1 -/

/-- First moment $\mathbb{E}\{\mathbf{h}_k^{\mathsf{H}} \mathbf{G} \mathbf{w}_i^1\}$ from raw
integrability and zero-mean hypotheses (`LargeSIMRateDouble.tex:185-186`). -/
theorem expectation_effectiveChannel_of_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} {h_NLoS : Ω → Fin N → ℂ}
    (hint : ∀ n, Integrable (fun ω ↦ h_NLoS ω n) μ) (hmean : ∀ n, ∫ ω, h_NLoS ω n ∂μ = 0)
    (β_k κ_k : ℝ) (h_LoS : Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    ∫ ω, effectiveChannel (ricianChannel β_k κ_k h_LoS (h_NLoS ω)) G w_i ∂μ =
      ((Real.sqrt β_k : ℝ) : ℂ) * ((Real.sqrt (κ_k / (1 + κ_k)) : ℝ) : ℂ) *
        effectiveChannel h_LoS G w_i := by
  let a : ℂ := ((Real.sqrt β_k : ℝ) : ℂ) * ((Real.sqrt (κ_k / (1 + κ_k)) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt β_k : ℝ) : ℂ) * ((Real.sqrt (1 / (1 + κ_k)) : ℝ) : ℂ)
  have hfun : (fun ω ↦ effectiveChannel (ricianChannel β_k κ_k h_LoS (h_NLoS ω)) G w_i) =
      fun ω ↦ a * effectiveChannel h_LoS G w_i +
        ∑ n : Fin N, (b * (G *ᵥ w_i) n) * star (h_NLoS ω n) := funext fun ω ↦ by
    simp only [effectiveChannel, ricianChannel_apply, dotProduct, Pi.star_apply, a, b]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      simp only [RCLike.star_def, map_mul, map_add, Complex.conj_ofReal]; ring
  rw [hfun, integral_add (integrable_const _) (integrable_finsetSum Finset.univ fun n _ ↦
      (integrable_star (hint n)).const_mul _),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun n _ ↦ (integrable_star (hint n)).const_mul _,
    Finset.sum_eq_zero fun n _ ↦ by
      rw [integral_const_mul, RCLike.star_def, integral_conj, hmean n, map_zero, mul_zero],
    add_zero]

/-- **Equation (9)** from raw integrability and zero-mean hypotheses. -/
theorem normSq_expectation_effectiveChannel_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} {h_NLoS : Ω → Fin N → ℂ}
    (hint : ∀ n, Integrable (fun ω ↦ h_NLoS ω n) μ) (hmean : ∀ n, ∫ ω, h_NLoS ω n ∂μ = 0)
    {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k) (h_LoS : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w_k : Fin N → ℂ) :
    Complex.normSq (∫ ω, effectiveChannel (ricianChannel β_k κ_k h_LoS (h_NLoS ω)) G w_k ∂μ) =
      β_k * (κ_k / (1 + κ_k)) * Complex.normSq (effectiveChannel h_LoS G w_k) := by
  rw [expectation_effectiveChannel_of_moments μ hint hmean β_k κ_k h_LoS G w_k]
  simp only [map_mul, Complex.normSq_ofReal]
  rw [← sq, ← sq, Real.sq_sqrt hβ, Real.sq_sqrt (div_nonneg hκ (by linarith))]

private lemma ricianChannel_mul_star_expand {N : ℕ} {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k)
    (h_LoS h_NLoS : Fin N → ℂ) (n m : Fin N) :
    let c := Real.sqrt β_k * Real.sqrt (κ_k / (1 + κ_k)) *
      (Real.sqrt β_k * Real.sqrt (1 / (1 + κ_k)))
    ricianChannel β_k κ_k h_LoS h_NLoS n * star (ricianChannel β_k κ_k h_LoS h_NLoS m) =
      (((β_k * (1 / (1 + κ_k)) : ℝ) : ℂ) * (h_NLoS n * star (h_NLoS m)) +
          ((β_k * (κ_k / (1 + κ_k)) : ℝ) : ℂ) * (h_LoS n * star (h_LoS m))) +
        (((c : ℂ) * h_LoS n) * star (h_NLoS m) + ((c : ℂ) * star (h_LoS m)) * h_NLoS n) := by
  have ha2 : Real.sqrt β_k * Real.sqrt (κ_k / (1 + κ_k)) *
      (Real.sqrt β_k * Real.sqrt (κ_k / (1 + κ_k))) = β_k * (κ_k / (1 + κ_k)) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hβ, Real.mul_self_sqrt (div_nonneg hκ (by linarith))]
  have hb2 : Real.sqrt β_k * Real.sqrt (1 / (1 + κ_k)) *
      (Real.sqrt β_k * Real.sqrt (1 / (1 + κ_k))) = β_k * (1 / (1 + κ_k)) := by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hβ,
      Real.mul_self_sqrt (div_nonneg zero_le_one (by linarith))]
  dsimp only; rw [← ha2, ← hb2]
  simp only [ricianChannel_apply, RCLike.star_def, map_mul, map_add, Complex.conj_ofReal,
    Complex.ofReal_mul]; ring

private lemma integrable_ricianChannel_mul_star_of_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {h_NLoS : Ω → Fin N → ℂ}
    (hint : ∀ n, Integrable (fun ω ↦ h_NLoS ω n) μ)
    (hint2 : ∀ n m, Integrable (fun ω ↦ h_NLoS ω n * star (h_NLoS ω m)) μ)
    {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k) (h_LoS : Fin N → ℂ) (n m : Fin N) :
    Integrable (fun ω ↦ ricianChannel β_k κ_k h_LoS (h_NLoS ω) n *
      star (ricianChannel β_k κ_k h_LoS (h_NLoS ω) m)) μ := by
  simp_rw [ricianChannel_mul_star_expand hβ hκ]
  exact (((hint2 n m).const_mul _).add (integrable_const _)).add
    (((integrable_star (hint m)).const_mul _).add ((hint n).const_mul _))

/-- Entrywise second moment $\mathbb{E}[h_{k,n} \overline{h_{k,m}}]$ from raw moments. -/
theorem expectation_ricianChannel_outer_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} {h_NLoS : Ω → Fin N → ℂ}
    {R : Matrix (Fin N) (Fin N) ℂ} (hint : ∀ n, Integrable (fun ω ↦ h_NLoS ω n) μ)
    (hint2 : ∀ n m, Integrable (fun ω ↦ h_NLoS ω n * star (h_NLoS ω m)) μ)
    (hmean : ∀ n, ∫ ω, h_NLoS ω n ∂μ = 0)
    (hcov : ∀ n m, ∫ ω, h_NLoS ω n * star (h_NLoS ω m) ∂μ = R n m)
    {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k) (h_LoS : Fin N → ℂ) (n m : Fin N) :
    ∫ ω, ricianChannel β_k κ_k h_LoS (h_NLoS ω) n *
        star (ricianChannel β_k κ_k h_LoS (h_NLoS ω) m) ∂μ =
      ((β_k * (1 / (1 + κ_k)) : ℝ) : ℂ) * R n m +
        ((β_k * (κ_k / (1 + κ_k)) : ℝ) : ℂ) * (h_LoS n * star (h_LoS m)) := by
  let c := Real.sqrt β_k * Real.sqrt (κ_k / (1 + κ_k)) *
    (Real.sqrt β_k * Real.sqrt (1 / (1 + κ_k)))
  have h1 : Integrable (fun ω ↦ ((β_k * (1 / (1 + κ_k)) : ℝ) : ℂ) *
      (h_NLoS ω n * star (h_NLoS ω m)) +
      ((β_k * (κ_k / (1 + κ_k)) : ℝ) : ℂ) * (h_LoS n * star (h_LoS m))) μ :=
    ((hint2 n m).const_mul _).add (integrable_const _)
  have h2 : Integrable (fun ω ↦ ((c : ℂ) * h_LoS n) * star (h_NLoS ω m) +
      ((c : ℂ) * star (h_LoS m)) * h_NLoS ω n) μ :=
    ((integrable_star (hint m)).const_mul _).add ((hint n).const_mul _)
  simp_rw [ricianChannel_mul_star_expand hβ hκ]
  rw [integral_add h1 h2, integral_add ((hint2 n m).const_mul _) (integrable_const _),
    integral_add ((integrable_star (hint m)).const_mul _) ((hint n).const_mul _),
    integral_const_mul, hcov n m, integral_const, probReal_univ, one_smul, integral_const_mul,
    RCLike.star_def, integral_conj, hmean m, map_zero, mul_zero, integral_const_mul, hmean n,
    mul_zero, add_zero, add_zero]

/-- Complex second moment **Equations (10)–(11)** from raw moment hypotheses. -/
theorem expectation_normSq_effectiveChannel_complex_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} {h_NLoS : Ω → Fin N → ℂ}
    {R : Matrix (Fin N) (Fin N) ℂ} (hint : ∀ n, Integrable (fun ω ↦ h_NLoS ω n) μ)
    (hint2 : ∀ n m, Integrable (fun ω ↦ h_NLoS ω n * star (h_NLoS ω m)) μ)
    (hmean : ∀ n, ∫ ω, h_NLoS ω n ∂μ = 0)
    (hcov : ∀ n m, ∫ ω, h_NLoS ω n * star (h_NLoS ω m) ∂μ = R n m)
    {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k) (h_LoS : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    ∫ ω, (Complex.normSq
        (effectiveChannel (ricianChannel β_k κ_k h_LoS (h_NLoS ω)) G w_i) : ℂ) ∂μ =
      ((β_k * (1 / (1 + κ_k)) : ℝ) : ℂ) * (beamOuterMatrix G w_i * R).trace +
        ((β_k * (κ_k / (1 + κ_k)) : ℝ) : ℂ) *
          (star h_LoS ⬝ᵥ (beamOuterMatrix G w_i *ᵥ h_LoS)) := by
  let B : Fin N → Fin N → ℂ := fun m n ↦ (G *ᵥ w_i) m * star ((G *ᵥ w_i) n)
  have hfun : (fun ω ↦ (Complex.normSq
        (effectiveChannel (ricianChannel β_k κ_k h_LoS (h_NLoS ω)) G w_i) : ℂ)) =
      fun ω ↦ ∑ m : Fin N, ∑ n : Fin N, B m n *
        (ricianChannel β_k κ_k h_LoS (h_NLoS ω) n *
          star (ricianChannel β_k κ_k h_LoS (h_NLoS ω) m)) := funext fun ω ↦ by
    rw [normSq_effectiveChannel_eq_trace]
    simp [B, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [hfun, integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun n _ ↦
    (integrable_ricianChannel_mul_star_of_moments hint hint2 hβ hκ h_LoS n m).const_mul _]
  have hinner (m : Fin N) :
      ∫ ω, ∑ n : Fin N, B m n * (ricianChannel β_k κ_k h_LoS (h_NLoS ω) n *
          star (ricianChannel β_k κ_k h_LoS (h_NLoS ω) m)) ∂μ =
        ∑ n : Fin N, B m n * (((β_k * (1 / (1 + κ_k)) : ℝ) : ℂ) * R n m +
          ((β_k * (κ_k / (1 + κ_k)) : ℝ) : ℂ) * (h_LoS n * star (h_LoS m))) := by
    rw [integral_finsetSum _ fun n _ ↦
      (integrable_ricianChannel_mul_star_of_moments hint hint2 hβ hκ h_LoS n m).const_mul _]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [integral_const_mul,
        expectation_ricianChannel_outer_of_moments μ hint hint2 hmean hcov hβ hκ h_LoS]
  have htrace_LoS : star h_LoS ⬝ᵥ (beamOuterMatrix G w_i *ᵥ h_LoS) =
      ∑ m : Fin N, ∑ n : Fin N, B m n * (h_LoS n * star (h_LoS m)) := by
    rw [quadraticForm_beamOuterMatrix_eq_normSq, normSq_effectiveChannel_eq_trace]
    simp [B, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply]
  simp_rw [hinner]; rw [htrace_LoS]
  simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, beamOuterMatrix_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Real-valued **Equations (10)–(11)** from raw moment hypotheses. -/
theorem expectation_normSq_effectiveChannel_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} {h_NLoS : Ω → Fin N → ℂ}
    {R : Matrix (Fin N) (Fin N) ℂ} (hint : ∀ n, Integrable (fun ω ↦ h_NLoS ω n) μ)
    (hint2 : ∀ n m, Integrable (fun ω ↦ h_NLoS ω n * star (h_NLoS ω m)) μ)
    (hmean : ∀ n, ∫ ω, h_NLoS ω n ∂μ = 0)
    (hcov : ∀ n m, ∫ ω, h_NLoS ω n * star (h_NLoS ω m) ∂μ = R n m)
    {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k) (h_LoS : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    ∫ ω, Complex.normSq
        (effectiveChannel (ricianChannel β_k κ_k h_LoS (h_NLoS ω)) G w_i) ∂μ =
      β_k * (1 / (1 + κ_k)) * ((beamOuterMatrix G w_i * R).trace).re +
        β_k * (κ_k / (1 + κ_k)) * (star h_LoS ⬝ᵥ (beamOuterMatrix G w_i *ᵥ h_LoS)).re := by
  have hre := congrArg Complex.re (expectation_normSq_effectiveChannel_complex_of_moments μ hint
    hint2 hmean hcov hβ hκ h_LoS G w_i)
  rwa [integral_complex_ofReal, Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at hre

/-- **Proposition 1** from raw moments (`Eq. (7) = Eq. (8)`). -/
theorem proposition_DLSINR_of_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K N : ℕ} {h_NLoS : Ω → Fin N → ℂ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hint : ∀ n, Integrable (fun ω ↦ h_NLoS ω n) μ)
    (hint2 : ∀ n m, Integrable (fun ω ↦ h_NLoS ω n * star (h_NLoS ω m)) μ)
    (hmean : ∀ n, ∫ ω, h_NLoS ω n ∂μ = 0)
    (hcov : ∀ n m, ∫ ω, h_NLoS ω n * star (h_NLoS ω m) ∂μ = R n m)
    (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ)
    (w : Fin K → Fin N → ℂ) (k : Fin K) (hβ : 0 < β k) (hκ : 0 ≤ κ k) :
    uatfSINR μ (fun ω ↦ ricianChannel (β k) (κ k) (h_LoS k) (h_NLoS ω)) G w p (σ k) k =
      closedFormSINR p β κ σ h_LoS R G w k := by
  unfold uatfSINR closedFormSINR sinrNumerator sinrDenominator
  simp only [
    normSq_expectation_effectiveChannel_of_moments μ hint hmean hβ.le hκ (h_LoS k) G (w k),
    expectation_normSq_effectiveChannel_of_moments μ hint hint2 hmean hcov hβ.le hκ (h_LoS k) G]
  have hsplit : (∑ i : Fin K, p i * κ k *
        (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re) =
      p k * κ k * Complex.normSq (effectiveChannel (h_LoS k) G (w k)) +
        ∑ i ∈ Finset.univ.erase k,
          p i * κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), quadraticForm_beamOuterMatrix_re]
  have hsum : (∑ i : Fin K, p i * (β k * (1 / (1 + κ k)) *
        ((beamOuterMatrix G (w i) * R).trace).re + β k * (κ k / (1 + κ k)) *
          (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re)) =
      (β k / (1 + κ k)) * ((∑ i : Fin K, p i * ((beamOuterMatrix G (w i) * R).trace).re) +
        ∑ i : Fin K,
          p i * κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1k : 1 + κ k ≠ 0 := by linarith
  have hscale : β k / (1 + κ k) ≠ 0 := div_ne_zero hβ.ne' h1k
  have hnum : p k * (β k * (κ k / (1 + κ k)) *
      Complex.normSq (effectiveChannel (h_LoS k) G (w k))) =
      (β k / (1 + κ k)) * (p k * κ k * Complex.normSq (effectiveChannel (h_LoS k) G (w k))) := by
    ring
  have hden : (∑ i : Fin K, p i * (β k * (1 / (1 + κ k)) *
        ((beamOuterMatrix G (w i) * R).trace).re + β k * (κ k / (1 + κ k)) *
          (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re)) -
        p k * (β k * (κ k / (1 + κ k)) * Complex.normSq (effectiveChannel (h_LoS k) G (w k))) +
        σ k ^ 2 =
      (β k / (1 + κ k)) * ((∑ i : Fin K, p i * ((beamOuterMatrix G (w i) * R).trace).re) +
        (∑ i ∈ Finset.univ.erase k,
          p i * κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re) +
        (σ k ^ 2 * (1 + κ k)) / β k) := by
    rw [hsum, hsplit]; have hβ_ne : β k ≠ 0 := hβ.ne'; field_simp; ring
  rw [hden, hnum, mul_div_mul_left _ _ hscale]

/-- First moment under $\mathbf{h}_{k,\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$. -/
theorem expectation_effectiveChannel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} {h_NLoS : Ω → Fin N → ℂ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hLaw : HasLaw h_NLoS (TauCeti.Probability.properComplexGaussianMeasure 0 R) μ)
    (β_k κ_k : ℝ) (h_LoS : Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    ∫ ω, effectiveChannel (ricianChannel β_k κ_k h_LoS (h_NLoS ω)) G w_i ∂μ =
      ((Real.sqrt β_k : ℝ) : ℂ) * ((Real.sqrt (κ_k / (1 + κ_k)) : ℝ) : ℂ) *
        effectiveChannel h_LoS G w_i :=
  expectation_effectiveChannel_of_moments μ (integrable_eval_of_hasLaw_properComplexGaussian hLaw)
    (integral_eval_of_hasLaw_properComplexGaussian hLaw) β_k κ_k h_LoS G w_i

/-- **Equation (9)** under $\mathbf{h}_{k,\mathrm{NLoS}} \sim
\mathcal{CN}(\mathbf{0}, \mathbf{R})$ (`LargeSIMRateDouble.tex:186`). -/
theorem normSq_expectation_effectiveChannel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} {h_NLoS : Ω → Fin N → ℂ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hLaw : HasLaw h_NLoS (TauCeti.Probability.properComplexGaussianMeasure 0 R) μ)
    {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k) (h_LoS : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w_k : Fin N → ℂ) :
    Complex.normSq (∫ ω, effectiveChannel (ricianChannel β_k κ_k h_LoS (h_NLoS ω)) G w_k ∂μ) =
      β_k * (κ_k / (1 + κ_k)) * Complex.normSq (effectiveChannel h_LoS G w_k) :=
  normSq_expectation_effectiveChannel_of_moments μ
    (integrable_eval_of_hasLaw_properComplexGaussian hLaw)
    (integral_eval_of_hasLaw_properComplexGaussian hLaw) hβ hκ h_LoS G w_k

/-- Entrywise second moment under $\mathbf{h}_{k,\mathrm{NLoS}} \sim
\mathcal{CN}(\mathbf{0}, \mathbf{R})$, $\mathbf{R} \succeq \mathbf{0}$. -/
theorem expectation_ricianChannel_outer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} {h_NLoS : Ω → Fin N → ℂ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hLaw : HasLaw h_NLoS (TauCeti.Probability.properComplexGaussianMeasure 0 R) μ)
    (hR : R.PosSemidef) {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k) (h_LoS : Fin N → ℂ)
    (n m : Fin N) : ∫ ω, ricianChannel β_k κ_k h_LoS (h_NLoS ω) n *
        star (ricianChannel β_k κ_k h_LoS (h_NLoS ω) m) ∂μ =
      ((β_k * (1 / (1 + κ_k)) : ℝ) : ℂ) * R n m +
        ((β_k * (κ_k / (1 + κ_k)) : ℝ) : ℂ) * (h_LoS n * star (h_LoS m)) :=
  expectation_ricianChannel_outer_of_moments μ
    (integrable_eval_of_hasLaw_properComplexGaussian hLaw)
    (integrable_mul_conj_of_hasLaw_properComplexGaussian hLaw)
    (integral_eval_of_hasLaw_properComplexGaussian hLaw)
    (integral_mul_conj_of_hasLaw_properComplexGaussian hLaw hR) hβ hκ h_LoS n m

/-- Complex **Equations (10)–(11)** under $\mathbf{h}_{k,\mathrm{NLoS}} \sim
\mathcal{CN}(\mathbf{0}, \mathbf{R})$, $\mathbf{R} \succeq \mathbf{0}$. -/
theorem expectation_normSq_effectiveChannel_complex {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : ℕ} {h_NLoS : Ω → Fin N → ℂ}
    {R : Matrix (Fin N) (Fin N) ℂ}
    (hLaw : HasLaw h_NLoS (TauCeti.Probability.properComplexGaussianMeasure 0 R) μ)
    (hR : R.PosSemidef) {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k) (h_LoS : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    ∫ ω, (Complex.normSq
        (effectiveChannel (ricianChannel β_k κ_k h_LoS (h_NLoS ω)) G w_i) : ℂ) ∂μ =
      ((β_k * (1 / (1 + κ_k)) : ℝ) : ℂ) * (beamOuterMatrix G w_i * R).trace +
        ((β_k * (κ_k / (1 + κ_k)) : ℝ) : ℂ) *
          (star h_LoS ⬝ᵥ (beamOuterMatrix G w_i *ᵥ h_LoS)) :=
  expectation_normSq_effectiveChannel_complex_of_moments μ
    (integrable_eval_of_hasLaw_properComplexGaussian hLaw)
    (integrable_mul_conj_of_hasLaw_properComplexGaussian hLaw)
    (integral_eval_of_hasLaw_properComplexGaussian hLaw)
    (integral_mul_conj_of_hasLaw_properComplexGaussian hLaw hR) hβ hκ h_LoS G w_i

/-- Real-valued **Equations (10)–(11)** under
$\mathbf{h}_{k,\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$,
$\mathbf{R} \succeq \mathbf{0}$ (`LargeSIMRateDouble.tex:190-192`). -/
theorem expectation_normSq_effectiveChannel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {N : ℕ} {h_NLoS : Ω → Fin N → ℂ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hLaw : HasLaw h_NLoS (TauCeti.Probability.properComplexGaussianMeasure 0 R) μ)
    (hR : R.PosSemidef) {β_k κ_k : ℝ} (hβ : 0 ≤ β_k) (hκ : 0 ≤ κ_k) (h_LoS : Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w_i : Fin N → ℂ) :
    ∫ ω, Complex.normSq
        (effectiveChannel (ricianChannel β_k κ_k h_LoS (h_NLoS ω)) G w_i) ∂μ =
      β_k * (1 / (1 + κ_k)) * ((beamOuterMatrix G w_i * R).trace).re +
        β_k * (κ_k / (1 + κ_k)) * (star h_LoS ⬝ᵥ (beamOuterMatrix G w_i *ᵥ h_LoS)).re :=
  expectation_normSq_effectiveChannel_of_moments μ
    (integrable_eval_of_hasLaw_properComplexGaussian hLaw)
    (integrable_mul_conj_of_hasLaw_properComplexGaussian hLaw)
    (integral_eval_of_hasLaw_properComplexGaussian hLaw)
    (integral_mul_conj_of_hasLaw_properComplexGaussian hLaw hR) hβ hκ h_LoS G w_i

/-- **Proposition 1** (`LargeSIMRateDouble.tex:174-196`):
Under $\mathbf{h}_{k,\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R})$ with
$\mathbf{R} \succeq \mathbf{0}$, the UatF SINR Eq. (7) equals Eq. (8). -/
theorem proposition_DLSINR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {K N : ℕ} {h_NLoS : Ω → Fin N → ℂ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hLaw : HasLaw h_NLoS (TauCeti.Probability.properComplexGaussianMeasure 0 R) μ)
    (hR : R.PosSemidef) (p β κ σ : Fin K → ℝ) (h_LoS : Fin K → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → Fin N → ℂ) (k : Fin K) (hβ : 0 < β k)
    (hκ : 0 ≤ κ k) :
    uatfSINR μ (fun ω ↦ ricianChannel (β k) (κ k) (h_LoS k) (h_NLoS ω)) G w p (σ k) k =
      closedFormSINR p β κ σ h_LoS R G w k :=
  proposition_DLSINR_of_moments μ (integrable_eval_of_hasLaw_properComplexGaussian hLaw)
    (integrable_mul_conj_of_hasLaw_properComplexGaussian hLaw)
    (integral_eval_of_hasLaw_properComplexGaussian hLaw)
    (integral_mul_conj_of_hasLaw_properComplexGaussian hLaw hR) p β κ σ h_LoS G w k hβ hκ

/-! ### 5. Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate intended-domain witness for Proposition 1 ($K = 2, L = 2, N = 4, N_x = 2$,
$d_{\mathrm{H}} = d_{\mathrm{V}} = 1/4, \lambda = 1$) on $\mathbf{R}_{\mathrm{SIM}}$ and
$\mathcal{CN}(\mathbf{0}, \mathbf{R}_{\mathrm{SIM}})$. -/
theorem intendedDomain_proposition_DLSINR_witness :
    let R := simCorrelationMatrixC 4 2 (1 / 4) (1 / 4) 1
    let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 4 → ℂ) R
    let h_NLoS : (Fin 4 → ℂ) → Fin 4 → ℂ := id
    let r : Fin 4 → Fin 4 → ℝ := interLayerMetaAtomDist 1 1 2
    let x_ang : Fin 4 → Fin 4 → ℝ := fun n n_tilde ↦
      Real.arccos (interLayerCosAngle 1 1 2 n n_tilde)
    let W : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := fun _ ↦ interLayerMatrix 1 1 x_ang r
    let ϕ : Fin 2 → Fin 4 → ℂ := fun l n ↦
      phaseCoeff (((l.val + n.val : ℕ) : ℝ) * (Real.pi / 4))
    let G : Matrix (Fin 4) (Fin 4) ℂ := simMatrix ϕ W
    let w : Fin 2 → Fin 4 → ℂ := fun k ↦ Pi.single (Fin.castLE (by decide) k) 1
    let h_LoS : Fin 2 → Fin 4 → ℂ := fun k ↦ Pi.single (Fin.castLE (by decide) k) 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let κ : Fin 2 → ℝ := fun _ ↦ 1
    let σ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    R.PosSemidef ∧ R 0 1 ≠ 0 ∧ IsUnitModulusSIM ϕ ∧ IsFeasiblePowerEq p 1 ∧
      ∀ k : Fin 2,
        uatfSINR μ (fun ω ↦ ricianChannel (β k) (κ k) (h_LoS k) (h_NLoS ω)) G w p (σ k) k =
          closedFormSINR p β κ σ h_LoS R G w k ∧
        0 < sinrNumerator p κ h_LoS G w k ∧ 0 < sinrDenominator p β κ σ h_LoS R G w k := by
  dsimp only
  set R := simCorrelationMatrixC 4 2 (1 / 4) (1 / 4) 1
  set μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 4 → ℂ) R
  set r := interLayerMetaAtomDist (N := 4) 1 1 2
  set x_ang : Fin 4 → Fin 4 → ℝ := fun n n_tilde ↦
    Real.arccos (interLayerCosAngle 1 1 2 n n_tilde)
  set W : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := fun _ ↦ interLayerMatrix 1 1 x_ang r
  set ϕ : Fin 2 → Fin 4 → ℂ := fun l n ↦
    phaseCoeff (((l.val + n.val : ℕ) : ℝ) * (Real.pi / 4))
  set G := simMatrix ϕ W
  set w : Fin 2 → Fin 4 → ℂ := fun k ↦ Pi.single (Fin.castLE (by decide) k) 1
  set h_LoS : Fin 2 → Fin 4 → ℂ := fun k ↦ Pi.single (Fin.castLE (by decide) k) 1
  set β : Fin 2 → ℝ := fun _ ↦ 1; set κ : Fin 2 → ℝ := fun _ ↦ 1
  set σ : Fin 2 → ℝ := fun _ ↦ 1 / 2; set p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hR := posSemidef_simCorrelationMatrixC 4 2 (1 / 4) (1 / 4) 1
  have hR01 : R 0 1 ≠ 0 := by
    change simCorrelationMatrixC 4 2 (1 / 4) (1 / 4) 1 0 1 ≠ 0
    rw [simCorrelationMatrixC_apply]
    exact Complex.ofReal_ne_zero.mpr (simCorrelationMatrix_quarter_wavelength_offdiag_ne_zero).1.ne'
  have hp : IsFeasiblePowerEq p 1 := ⟨by simp [p], fun _ ↦ by norm_num [p]⟩
  refine ⟨hR, hR01, fun l n ↦ norm_phaseCoeff _, hp, fun k ↦ ⟨?_, ?_, ?_⟩⟩
  · exact proposition_DLSINR μ (hasLaw_canonicalNLoS_simCorrelationMatrixC 4 2 (1 / 4) (1 / 4) 1)
      hR p β κ σ h_LoS G w k (by norm_num [β]) (by norm_num [κ])
  · let j : Fin 4 := Fin.castLE (by decide) k
    have heff : effectiveChannel (h_LoS k) G (w k) = ϕ 1 j * W 1 j j * ϕ 0 j := by
      dsimp only [G]; rw [simMatrix_fin_two ϕ W]
      simp [effectiveChannel_def, h_LoS, w, j, dotProduct, Matrix.mulVec, Matrix.mul_apply,
        layerPhaseMatrix_def, Matrix.diagonal_apply, Pi.single_apply, mul_assoc]
    have hr_pos : 0 < r j j := interLayerMetaAtomDist_pos (by norm_num) 1 2 j j
    have hcos_pos : 0 < interLayerCosAngle 1 1 2 j j :=
      interLayerCosAngle_pos (by norm_num) 1 2 j j
    have hcos : Real.cos (x_ang j j) = interLayerCosAngle 1 1 2 j j :=
      Real.cos_arccos (by linarith) (interLayerCosAngle_le_one (by norm_num) 1 2 j j)
    have hWnorm : 0 < Complex.normSq (W 1 j j) := by
      dsimp only [W]; rw [interLayerMatrix_apply, normSq_interLayerCoeff, hcos]; positivity
    have hnormSq : Complex.normSq (effectiveChannel (h_LoS k) G (w k)) =
        Complex.normSq (W 1 j j) := by
      rw [heff, map_mul, map_mul, Complex.normSq_eq_norm_sq (ϕ 1 j),
        Complex.normSq_eq_norm_sq (ϕ 0 j), norm_phaseCoeff, norm_phaseCoeff]; ring
    rw [sinrNumerator_def, hnormSq]
    exact mul_pos (mul_pos (by norm_num [p]) (by norm_num [κ])) hWnorm
  · have htr := fun i ↦ trace_beamOuterMatrix_mul_posSemidef_nonneg G (w i) hR
    have h1 : 0 ≤ ∑ i : Fin 2, p i * ((beamOuterMatrix G (w i) * R).trace).re :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num [p]) (htr i)
    have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase k,
        p i * κ k * (star (h_LoS k) ⬝ᵥ (beamOuterMatrix G (w i) *ᵥ h_LoS k)).re :=
      Finset.sum_nonneg fun i _ ↦ by
        rw [quadraticForm_beamOuterMatrix_re]
        exact mul_nonneg (mul_nonneg (by norm_num [p]) (by norm_num [κ])) (Complex.normSq_nonneg _)
    rw [sinrDenominator_def]
    exact add_pos_of_nonneg_of_pos (add_nonneg h1 h2) (by norm_num [σ, κ, β])

end Papers.arxiv_2405_18920

namespace Optimization

namespace InterferenceFunction

/-- SINR $\gamma_i(\mathbf{p}) = p_i / I_i(\mathbf{p})$ induced by an interference function `I`. -/
noncomputable def sinr {ι : Type*} (I : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  p i / I p i

theorem sinr_apply {ι : Type*} (I : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) (i : ι) :
    sinr I p i = p i / I p i := rfl

/-- Yates standard interference function predicate: positivity, monotonicity, and strict
scalability on the nonnegative orthant. -/
structure IsStandardInterference {ι : Type*} (I : (ι → ℝ) → ι → ℝ) : Prop where
  pos : ∀ p, (∀ i, 0 ≤ p i) → ∀ i, 0 < I p i
  mono : ∀ p p', (∀ i, 0 ≤ p i) → (∀ i, p i ≤ p' i) → ∀ i, I p i ≤ I p' i
  strictScalable : ∀ p, (∀ i, 0 ≤ p i) → ∀ α : ℝ, 1 < α → ∀ i, I (α • p) i < α * I p i

/-- Yates strict standard interference function predicate with strict coordinate monotonicity. -/
structure IsStrictStandardInterference {ι : Type*} (I : (ι → ℝ) → ι → ℝ) : Prop where
  pos : ∀ p, (∀ i, 0 ≤ p i) → ∀ i, 0 < I p i
  strictMono : ∀ p p', (∀ i, 0 ≤ p i) → (∀ i, p i ≤ p' i) →
    ∀ j, p j < p' j → ∀ i, I p i < I p' i
  strictScalable : ∀ p, (∀ i, 0 ≤ p i) → ∀ α : ℝ, 1 < α → ∀ i, I (α • p) i < α * I p i

end InterferenceFunction

/-- Affine-receiver MSE quadratic $e(v) = \|v\|^2 T - 2 \operatorname{Re}(v h) + 1$. -/
noncomputable def mmseAffine {𝕜 : Type*} [RCLike 𝕜] (T : ℝ) (h v : 𝕜) : ℝ :=
  ‖v‖ ^ 2 * T - 2 * RCLike.re (v * h) + 1

theorem mmseAffine_def {𝕜 : Type*} [RCLike 𝕜] (T : ℝ) (h v : 𝕜) :
    mmseAffine T h v = ‖v‖ ^ 2 * T - 2 * RCLike.re (v * h) + 1 := rfl

/-- Optimal MMSE scalar equalizer $v^\star = h^* / T$. -/
noncomputable def mmseOptEqualizer {𝕜 : Type*} [RCLike 𝕜] (T : ℝ) (h : 𝕜) : 𝕜 :=
  star h / (T : 𝕜)

theorem mmseOptEqualizer_def {𝕜 : Type*} [RCLike 𝕜] (T : ℝ) (h : 𝕜) :
    mmseOptEqualizer T h = star h / (T : 𝕜) := rfl

/-- Minimum achievable MSE $e(v^\star) = (T - \|h\|^2) / T$. -/
noncomputable def mmseMin {𝕜 : Type*} [RCLike 𝕜] (T : ℝ) (h : 𝕜) : ℝ :=
  (T - ‖h‖ ^ 2) / T

theorem mmseMin_def {𝕜 : Type*} [RCLike 𝕜] (T : ℝ) (h : 𝕜) :
    mmseMin T h = (T - ‖h‖ ^ 2) / T := rfl

theorem mmseAffine_eq_mmseMin_add {𝕜 : Type*} [RCLike 𝕜] {T : ℝ} (hT : T ≠ 0) (h v : 𝕜) :
    mmseAffine T h v = mmseMin T h + T * ‖v - mmseOptEqualizer T h‖ ^ 2 := by
  rw [mmseAffine_def, mmseMin_def, mmseOptEqualizer_def]
  have hsq : ‖v - star h / (T : 𝕜)‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * (RCLike.re (v * h) / T) + ‖h‖ ^ 2 / T ^ 2 := by
    have hnorm : ‖v - star h / (T : 𝕜)‖ ^ 2 =
        ‖v‖ ^ 2 - 2 * RCLike.re (inner 𝕜 v (star h / (T : 𝕜))) + ‖star h / (T : 𝕜)‖ ^ 2 := by
      simpa [inner_sub_right] using
        @norm_sub_sq 𝕜 _ _ _ _ v (star h / (T : 𝕜))
    have hinner : RCLike.re (inner 𝕜 v (star h / (T : 𝕜))) = RCLike.re (v * h) / T := by
      rw [RCLike.inner_apply, RCLike.star_def, div_eq_mul_inv, mul_assoc,
        mul_comm ((T : 𝕜)⁻¹), ← mul_assoc, ← map_mul, ← RCLike.ofReal_inv,
        mul_comm _ (RCLike.ofReal T⁻¹), RCLike.re_ofReal_mul, RCLike.conj_re,
        mul_comm h v, div_eq_inv_mul]
    have hdiv : ‖star h / (T : 𝕜)‖ ^ 2 = ‖h‖ ^ 2 / T ^ 2 := by
      rw [norm_div, norm_star, RCLike.norm_ofReal, div_pow, sq_abs]
    rw [hnorm, hinner, hdiv]
  rw [hsq]
  field_simp [hT]
  ring

theorem mmseAffine_mmseOptEqualizer {𝕜 : Type*} [RCLike 𝕜] {T : ℝ} (hT : T ≠ 0) (h : 𝕜) :
    mmseAffine T h (mmseOptEqualizer T h) = mmseMin T h := by
  rw [mmseAffine_eq_mmseMin_add hT]
  simp

theorem mmseMin_le_mmseAffine {𝕜 : Type*} [RCLike 𝕜] {T : ℝ} (hT : 0 < T) (h v : 𝕜) :
    mmseMin T h ≤ mmseAffine T h v := by
  rw [mmseAffine_eq_mmseMin_add hT.ne']
  linarith [mul_nonneg hT.le (sq_nonneg ‖v - mmseOptEqualizer T h‖)]

/-- Natural-logarithm weighted MSE objective $d \cdot e - \ln(d)$. -/
noncomputable def wmseNat (d e : ℝ) : ℝ :=
  d * e - Real.log d

theorem wmseNat_def (d e : ℝ) : wmseNat d e = d * e - Real.log d := rfl

theorem one_add_log_le_wmseNat {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    1 + Real.log e ≤ wmseNat d e := by
  rw [wmseNat_def]
  have hlog : Real.log (d * e) ≤ d * e - 1 := Real.log_le_sub_one_of_pos (mul_pos hd he)
  rw [Real.log_mul hd.ne' he.ne'] at hlog
  linarith

end Optimization
