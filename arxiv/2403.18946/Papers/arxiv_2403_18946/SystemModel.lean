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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# System Model, Problem Formulations, Phase Invariance, and Fixed-Beamformer Selection

Formalization of the system model, combinatorial optimization formulations, phase-invariance
symmetry, and fixed-beamformer device subset selection from Chunmei Xu, Shengheng Liu, Yongming
Huang, Björn Ottersten, and Dusit Niyato, *"Random Aggregate Beamforming for Over-the-Air
Federated Learning in Large-Scale Networks"* (`arXiv:2403.18946v1`), proved under standard Lean
axioms.

## Main declarations

- **Federated Learning & AirComp System Model**:
  `flLocalLoss`, `flLocalUpdate`, `flGlobalAggregate`, `flGlobalAggregate_localUpdate`,
  `channelInner`, `channelPower`, `channelInner_eq_sum`, `channelPower_eq_normSq`,
  `aircompDesiredSignal`, `aircompReceivedSignal`, `aircompError`, `aircompFadingResidual`,
  `aircompError_eq_fading_sub_noise`, `aircomp_mse_decomposition`,
  `aircomp_mse_decomposition_whiteNoise`, `aircomp_mse_zero_fading`.
- **MSE Minimization & Reformulations**:
  `IsMseMinFeasible`, `mseMinObjective`, `optimalTransmitCoeff`, `optimalScalingFactor`,
  `mseMinReducedObj`, `maxMinGainObj`, `mseMin_eliminates_precoder_and_scaling`,
  `not_isMseMinFeasible_of_inner_eq_zero`, `mseMin_unitSphere_and_maxMin_equiv`.
- **Device Maximization Formulation**:
  `deviceMseENNReal`, `deviceMse`, `deviceMseENNReal_le_iff`,
  `deviceMseENNReal_le_iff_channelPower`, `deviceMseENNReal_lt_iff`,
  `deviceMseENNReal_lt_iff_channelPower`, `IsDeviceMaxFeasible`,
  `isDeviceMaxFeasible_iff_sup'`.
- **Phase Invariance**:
  `phaseRotate`, `phaseRotate_norm`, `phaseRotate_mem_sphere`, `phaseRotate_channelPower`,
  `phaseRotate_deviceMseENNReal`, `phaseRotate_deviceMse`, `IsMseMinOptimal`,
  `IsDeviceMaxOptimal`, `phaseInvariance_problems`, `phaseRotate_set_infinite`,
  `infinite_optimal_solutions_of_exists`.
- **Fixed-Beamformer Optimal Subset Selection**:
  `invChannelPowerENNReal`, `invChannelPower`, `beamformingMaxMinGain`,
  `continuous_beamformingMaxMinGain`, `topGainSubset`, `topGainSubset_card`,
  `topGainSubset_inf_eq`, `inf_le_beamformingMaxMinGain`, `beamformingMaxMinGain_eq_sup_inf`,
  `beamformingMseENNReal`, `beamformingMseReal`, `beamformingMseENNReal_eq_inv_gain`,
  `beamformingMseReal_eq_inv_gain`, `selectedDeviceFinset`, `selectedDeviceCount`,
  `selectedDeviceFinset_isDeviceMaxFeasible`, `card_le_selectedDeviceCount`,
  `selectedDeviceFinset_eq_filter_channelPower`, `le_selectedDeviceCount_iff_beamformingMse`.

## Source correspondence

- **Section II (System Model)**: FL local/global updates (`flLocalUpdate`, `flGlobalAggregate`),
  complex inner-product channel gains (`channelInner`, `channelPower`), over-the-air aggregation
  (`aircompDesiredSignal`, `aircompReceivedSignal`, `aircompError`, `aircompFadingResidual`),
  fading-plus-noise MSE decomposition (`aircomp_mse_decomposition`), and zero-fading MSE
  (`aircomp_mse_zero_fading`).
- **Section III.A (MSE Minimization)**: `IsMseMinFeasible`, `mseMinObjective`, closed-form
  precoder `optimalTransmitCoeff` and scaling factor `optimalScalingFactor`, elimination theorem
  `mseMin_eliminates_precoder_and_scaling`, and unit-sphere max-min equivalence
  `mseMin_unitSphere_and_maxMin_equiv`.
- **Section III.B (Maximizing the Number of Selected Devices)**: `deviceMseENNReal`, `deviceMse`,
  threshold characterizations (`deviceMseENNReal_le_iff`, `deviceMseENNReal_lt_iff`), and
  feasibility predicate `IsDeviceMaxFeasible`.
- **Section IV (Phase Invariance Lemma & Uncountably Many Optima Remark)**: `phaseRotate`,
  `phaseInvariance_problems`, and `infinite_optimal_solutions_of_exists`.
- **Section IV.A (Fixed-Beamformer Subset Selection)**: `beamformingMaxMinGain`, continuity
  `continuous_beamformingMaxMinGain`, order-statistic / top-`S` optimality
  `beamformingMaxMinGain_eq_sup_inf`, inverse-gain order statistics (`beamformingMseENNReal`,
  `beamformingMseReal`), and threshold device selection (`selectedDeviceFinset`,
  `selectedDeviceCount`, `card_le_selectedDeviceCount`).
-/

@[expose] public section

open scoped ENNReal Finset ComplexConjugate

noncomputable section

namespace Papers.arxiv_2403_18946

open MeasureTheory Filter

/-! ### Section 1: Federated Learning and AirComp System Model -/

/-- Empirical local loss function on a device with `n` data samples. -/
def flLocalLoss {D n : ℕ} (Q : EuclideanSpace ℝ (Fin D) → Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, Q w j

@[simp]
theorem flLocalLoss_def {D n : ℕ} (Q : EuclideanSpace ℝ (Fin D) → Fin n → ℝ)
    (w : EuclideanSpace ℝ (Fin D)) :
    flLocalLoss Q w = (n : ℝ)⁻¹ * ∑ j : Fin n, Q w j := rfl

/-- Local gradient-descent model update on a device with learning rate `μ` and gradient `g`. -/
def flLocalUpdate {D : ℕ} (w : EuclideanSpace ℝ (Fin D)) (μ : ℝ)
    (g : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  w - μ • g

@[simp]
theorem flLocalUpdate_def {D : ℕ} (w : EuclideanSpace ℝ (Fin D)) (μ : ℝ)
    (g : EuclideanSpace ℝ (Fin D)) :
    flLocalUpdate w μ g = w - μ • g := rfl

/-- Global model aggregation by averaging local models across all `K` devices. -/
def flGlobalAggregate {K D : ℕ} (wLocal : Fin K → EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, wLocal k

@[simp]
theorem flGlobalAggregate_def {K D : ℕ} (wLocal : Fin K → EuclideanSpace ℝ (Fin D)) :
    flGlobalAggregate wLocal = (K : ℝ)⁻¹ • ∑ k : Fin K, wLocal k := rfl

/-- Global aggregation of local gradient updates equals subtracting the scaled average gradient. -/
theorem flGlobalAggregate_localUpdate {K D : ℕ} (hK : K ≠ 0)
    (w : EuclideanSpace ℝ (Fin D)) (μ : ℝ) (g : Fin K → EuclideanSpace ℝ (Fin D)) :
    flGlobalAggregate (fun k ↦ flLocalUpdate w μ (g k)) =
      w - (μ / K) • ∑ k : Fin K, g k := by
  have hK_real : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  simp only [flGlobalAggregate_def, flLocalUpdate_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.smul_sum, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ K w, smul_smul, inv_mul_cancel₀ hK_real, one_smul, smul_smul,
    div_eq_inv_mul]

/-- Hermitian inner product $\mathbf{m}^{\mathrm{H}} \mathbf{h}$ between beamforming vector `m`
and channel vector `h` on $\mathbb{C}^N$. -/
def channelInner {N : ℕ} (m h : EuclideanSpace ℂ (Fin N)) : ℂ := inner ℂ m h

theorem channelInner_def {N : ℕ} (m h : EuclideanSpace ℂ (Fin N)) :
    channelInner m h = inner ℂ m h := rfl

/-- Coordinate expansion of `channelInner m h` as $\sum_{i=1}^N \overline{m_i} h_i$. -/
theorem channelInner_eq_sum {N : ℕ} (m h : EuclideanSpace ℂ (Fin N)) :
    channelInner m h = ∑ i : Fin N, star (m i) * h i := by
  rw [channelInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, mul_comm, RCLike.star_def]

@[simp]
theorem channelInner_smul_left {N : ℕ} (c : ℂ) (m h : EuclideanSpace ℂ (Fin N)) :
    channelInner (c • m) h = star c * channelInner m h := by
  simp only [channelInner_def, inner_smul_left, RCLike.star_def]

/-- Equivalent scalar channel power gain $\|\mathbf{m}^{\mathrm{H}} \mathbf{h}\|^2$. -/
def channelPower {N : ℕ} (m h : EuclideanSpace ℂ (Fin N)) : ℝ := ‖inner ℂ m h‖ ^ 2

theorem channelPower_def {N : ℕ} (m h : EuclideanSpace ℂ (Fin N)) :
    channelPower m h = ‖inner ℂ m h‖ ^ 2 := rfl

theorem channelPower_eq_normSq {N : ℕ} (m h : EuclideanSpace ℂ (Fin N)) :
    channelPower m h = Complex.normSq (inner ℂ m h) := by
  rw [channelPower_def, Complex.normSq_eq_norm_sq]

@[simp]
theorem channelPower_nonneg {N : ℕ} (m h : EuclideanSpace ℂ (Fin N)) : 0 ≤ channelPower m h :=
  sq_nonneg _

@[simp]
theorem channelPower_pos_iff {N : ℕ} (m h : EuclideanSpace ℂ (Fin N)) :
    0 < channelPower m h ↔ inner ℂ m h ≠ 0 := by
  rw [channelPower_def, sq_pos_iff, norm_ne_zero_iff]

@[simp]
theorem channelPower_smul {N : ℕ} (c : ℂ) (m h : EuclideanSpace ℂ (Fin N)) :
    channelPower (c • m) h = ‖c‖ ^ 2 * channelPower m h := by
  rw [channelPower_def, inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, channelPower_def]

@[simp]
theorem channelPower_smul_right {N : ℕ} (c : ℂ) (m h : EuclideanSpace ℂ (Fin N)) :
    channelPower m (c • h) = ‖c‖ ^ 2 * channelPower m h := by
  rw [channelPower_def, inner_smul_right, norm_mul, mul_pow, channelPower_def]

/-- Desired noiseless aggregate symbol $\sum_{k \in \mathcal{S}} s_k$ over selected devices. -/
def aircompDesiredSignal {K : ℕ} (sel : Finset (Fin K)) (s : Fin K → ℂ) : ℂ := ∑ k ∈ sel, s k

@[simp]
theorem aircompDesiredSignal_def {K : ℕ} (sel : Finset (Fin K)) (s : Fin K → ℂ) :
    aircompDesiredSignal sel s = ∑ k ∈ sel, s k := rfl

/-- Over-the-air superposed signal at the aggregator after beamforming `m` and scaling `η`. -/
def aircompReceivedSignal {K N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η : ℝ)
    (b : Fin K → ℂ) (sel : Finset (Fin K)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → ℂ) (n : EuclideanSpace ℂ (Fin N)) : ℂ :=
  (√η : ℂ) * ((∑ k ∈ sel, inner ℂ m (h k) * b k * s k) + inner ℂ m n)

@[simp]
theorem aircompReceivedSignal_def {K N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η : ℝ)
    (b : Fin K → ℂ) (sel : Finset (Fin K)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → ℂ) (n : EuclideanSpace ℂ (Fin N)) :
    aircompReceivedSignal m η b sel h s n =
      (√η : ℂ) * ((∑ k ∈ sel, inner ℂ m (h k) * b k * s k) + inner ℂ m n) := rfl

/-- Aggregate computation error $e = y_{\mathrm{des}} - y$ in over-the-air aggregation. -/
def aircompError {K N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η : ℝ)
    (b : Fin K → ℂ) (sel : Finset (Fin K)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → ℂ) (n : EuclideanSpace ℂ (Fin N)) : ℂ :=
  aircompDesiredSignal sel s - aircompReceivedSignal m η b sel h s n

@[simp]
theorem aircompError_def {K N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η : ℝ)
    (b : Fin K → ℂ) (sel : Finset (Fin K)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → ℂ) (n : EuclideanSpace ℂ (Fin N)) :
    aircompError m η b sel h s n =
      aircompDesiredSignal sel s - aircompReceivedSignal m η b sel h s n := rfl

/-- Per-device fading misalignment coefficient $a_k = 1 - \sqrt{\eta}\,\mathbf{m}^{\mathrm{H}}
\mathbf{h}_k b_k$. -/
def aircompFadingResidual {K N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η : ℝ)
    (b : Fin K → ℂ) (h : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) : ℂ :=
  1 - (√η : ℂ) * inner ℂ m (h k) * b k

@[simp]
theorem aircompFadingResidual_def {K N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η : ℝ)
    (b : Fin K → ℂ) (h : Fin K → EuclideanSpace ℂ (Fin N)) (k : Fin K) :
    aircompFadingResidual m η b h k = 1 - (√η : ℂ) * inner ℂ m (h k) * b k := rfl

/-- Algebraic decomposition of `aircompError` into fading-misalignment and noise terms. -/
theorem aircompError_eq_fading_sub_noise {K N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η : ℝ)
    (b : Fin K → ℂ) (sel : Finset (Fin K)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → ℂ) (n : EuclideanSpace ℂ (Fin N)) :
    aircompError m η b sel h s n =
      (∑ k ∈ sel, aircompFadingResidual m η b h k * s k) - (√η : ℂ) * inner ℂ m n := by
  simp only [aircompError_def, aircompDesiredSignal_def, aircompReceivedSignal_def,
    aircompFadingResidual_def, sub_mul, one_mul, Finset.sum_sub_distrib]
  rw [mul_add, Finset.mul_sum]
  have hsum : (∑ x ∈ sel, (√η : ℂ) * (inner ℂ m (h x) * b x * s x)) =
      ∑ x ∈ sel, (√η : ℂ) * inner ℂ m (h x) * b x * s x :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum]
  ring

private lemma complex_star_mul_self (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma complex_mul_star_self (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [mul_comm, complex_star_mul_self]

private lemma integral_complex_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, (f ω : ℂ) ∂P = ((∫ ω, f ω ∂P : ℝ) : ℂ) := by
  have h := Complex.ofRealCLM.integral_comp_comm hf
  simp only [Complex.ofRealCLM_apply] at h
  exact h

private lemma integral_complex_re {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f P) :
    ∫ ω, (f ω).re ∂P = (∫ ω, f ω ∂P).re := by
  have h := Complex.reCLM.integral_comp_comm hf
  simp only [Complex.reCLM_apply] at h
  exact h

private lemma memLp_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_complex s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_star_mul_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ star (f ω) * g ω) P := by
  have hdom : Integrable (fun ω ↦ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).add
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  refine hdom.mono' (hf.aestronglyMeasurable.star.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), norm_nonneg (f ω), norm_nonneg (g ω)]

private lemma integral_star_mul_self_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : MemLp f 2 P) :
    ∫ ω, star (f ω) * f ω ∂P = ((∫ ω, ‖f ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
  have hpoint : (fun ω ↦ star (f ω) * f ω) = fun ω ↦ ((‖f ω‖ ^ 2 : ℝ) : ℂ) := by
    ext ω; rw [complex_star_mul_self, Complex.ofReal_pow]
  rw [hpoint]
  exact integral_complex_ofReal ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)

/-- Mean-square error decomposition into fading-related error and noise-related error for
uncorrelated unit-variance transmit symbols and orthogonal beamformed noise. -/
theorem aircomp_mse_decomposition
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η σSq : ℝ)
    (b : Fin K → ℂ) (sel : Finset (Fin K)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → Ω → ℂ) (n : Ω → EuclideanSpace ℂ (Fin N)) (hη : 0 ≤ η)
    (hs_mem : ∀ k ∈ sel, MemLp (s k) 2 P)
    (hn_mem : MemLp (fun ω ↦ inner ℂ m (n ω)) 2 P)
    (hs_var : ∀ k ∈ sel, ∫ ω, ‖s k ω‖ ^ 2 ∂P = 1)
    (hs_uncorr : ∀ j ∈ sel, ∀ k ∈ sel, j ≠ k → ∫ ω, star (s j ω) * s k ω ∂P = 0)
    (hsn_uncorr : ∀ k ∈ sel, ∫ ω, star (s k ω) * inner ℂ m (n ω) ∂P = 0)
    (hn_pow : ∫ ω, ‖inner ℂ m (n ω)‖ ^ 2 ∂P = ‖m‖ ^ 2 * σSq) :
    ∫ ω, ‖aircompError m η b sel h (fun k ↦ s k ω) (n ω)‖ ^ 2 ∂P =
      (∑ k ∈ sel, ‖aircompFadingResidual m η b h k‖ ^ 2) + η * ‖m‖ ^ 2 * σSq := by
  let a : Fin K → ℂ := aircompFadingResidual m η b h
  let nProj : Ω → ℂ := fun ω ↦ inner ℂ m (n ω)
  let e : Ω → ℂ := fun ω ↦ aircompError m η b sel h (fun k ↦ s k ω) (n ω)
  have he_mem : MemLp e 2 P := by
    have hsum : MemLp (fun ω ↦ ∑ k ∈ sel, a k * s k ω) 2 P :=
      memLp_finset_sum_complex sel (fun k ω ↦ a k * s k ω)
        fun k hk ↦ (hs_mem k hk).const_mul (a k)
    have hnoise : MemLp (fun ω ↦ (√η : ℂ) * nProj ω) 2 P := hn_mem.const_mul (√η : ℂ)
    have he_eq : e = fun ω ↦ (∑ k ∈ sel, a k * s k ω) - (√η : ℂ) * nProj ω := by
      ext ω; exact aircompError_eq_fading_sub_noise m η b sel h (fun k ↦ s k ω) (n ω)
    rw [he_eq]
    exact hsum.sub hnoise
  have hint_ss : ∀ j ∈ sel, ∀ k ∈ sel,
      Integrable (fun ω ↦ (star (a j) * a k) * (star (s j ω) * s k ω)) P :=
    fun j hj k hk ↦ (integrable_star_mul_of_memLp (hs_mem j hj) (hs_mem k hk)).const_mul _
  have hint_sn : ∀ k ∈ sel,
      Integrable (fun ω ↦ ((√η : ℂ) * star (a k)) * (star (s k ω) * nProj ω)) P :=
    fun k hk ↦ (integrable_star_mul_of_memLp (hs_mem k hk) hn_mem).const_mul _
  have hint_ns : ∀ k ∈ sel,
      Integrable (fun ω ↦ ((√η : ℂ) * a k) * (star (nProj ω) * s k ω)) P :=
    fun k hk ↦ (integrable_star_mul_of_memLp hn_mem (hs_mem k hk)).const_mul _
  have hint_nn : Integrable (fun ω ↦ (η : ℂ) * (star (nProj ω) * nProj ω)) P :=
    (integrable_star_mul_of_memLp hn_mem hn_mem).const_mul _
  let t1 : Ω → ℂ := fun ω ↦ ∑ j ∈ sel, ∑ k ∈ sel, (star (a j) * a k) * (star (s j ω) * s k ω)
  let t2 : Ω → ℂ := fun ω ↦ ∑ k ∈ sel, ((√η : ℂ) * star (a k)) * (star (s k ω) * nProj ω)
  let t3 : Ω → ℂ := fun ω ↦ ∑ k ∈ sel, ((√η : ℂ) * a k) * (star (nProj ω) * s k ω)
  let t4 : Ω → ℂ := fun ω ↦ (η : ℂ) * (star (nProj ω) * nProj ω)
  have hexpand : (fun ω ↦ star (e ω) * e ω) = fun ω ↦ ((t1 ω - t2 ω) - t3 ω) + t4 ω := by
    ext ω
    have heω : e ω = (∑ k ∈ sel, a k * s k ω) - (√η : ℂ) * nProj ω :=
      aircompError_eq_fading_sub_noise m η b sel h (fun k ↦ s k ω) (n ω)
    have hstar : star (e ω) =
        (∑ j ∈ sel, star (a j) * star (s j ω)) - (√η : ℂ) * star (nProj ω) := by
      rw [heω, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
        mul_comm (starRingEnd ℂ _)]
      congr 1
      rw [← Complex.star_def, star_sum]
      exact Finset.sum_congr rfl fun j _ ↦ map_mul (starRingEnd ℂ) (a j) (s j ω)
    have hsqrt : (√η : ℂ) * (√η : ℂ) = (η : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hη]
    have hcross : (∑ j ∈ sel, star (a j) * star (s j ω)) * (∑ k ∈ sel, a k * s k ω) = t1 ω := by
      dsimp only [t1]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsn_sum : (∑ j ∈ sel, star (a j) * star (s j ω)) * ((√η : ℂ) * nProj ω) = t2 ω := by
      dsimp only [t2]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hns_sum : ((√η : ℂ) * star (nProj ω)) * (∑ k ∈ sel, a k * s k ω) = t3 ω := by
      dsimp only [t3]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hnn_term : ((√η : ℂ) * star (nProj ω)) * ((√η : ℂ) * nProj ω) = t4 ω := by
      dsimp only [t4]
      calc ((√η : ℂ) * star (nProj ω)) * ((√η : ℂ) * nProj ω)
          = ((√η : ℂ) * (√η : ℂ)) * (star (nProj ω) * nProj ω) := by ring
        _ = (η : ℂ) * (star (nProj ω) * nProj ω) := by rw [hsqrt]
    rw [hstar, heω, sub_mul, mul_sub, mul_sub, hcross, hsn_sum, hns_sum, hnn_term]
    ring
  have hint_t1 : Integrable t1 P :=
    integrable_finset_sum_complex sel _ fun j hj ↦
      integrable_finset_sum_complex sel _ fun k hk ↦ hint_ss j hj k hk
  have hint_t2 : Integrable t2 P :=
    integrable_finset_sum_complex sel _ fun k hk ↦ hint_sn k hk
  have hint_t3 : Integrable t3 P :=
    integrable_finset_sum_complex sel _ fun k hk ↦ hint_ns k hk
  have hint_12 : Integrable (fun ω ↦ t1 ω - t2 ω) P := hint_t1.sub hint_t2
  have hint_123 : Integrable (fun ω ↦ (t1 ω - t2 ω) - t3 ω) P := hint_12.sub hint_t3
  have hval : ∫ ω, star (e ω) * e ω ∂P =
      (((∑ k ∈ sel, ‖a k‖ ^ 2) + η * ‖m‖ ^ 2 * σSq : ℝ) : ℂ) := by
    rw [hexpand, integral_add hint_123 hint_nn, integral_sub hint_12 hint_t3,
      integral_sub hint_t1 hint_t2]
    have h1 : ∫ ω, t1 ω ∂P = ((∑ k ∈ sel, ‖a k‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [t1]
      rw [integral_finset_sum_complex sel _ fun j hj ↦
        integrable_finset_sum_complex sel _ fun k hk ↦ hint_ss j hj k hk]
      have hinner : ∀ j ∈ sel,
          (∫ ω, (∑ k ∈ sel, (star (a j) * a k) * (star (s j ω) * s k ω)) ∂P) =
            ((‖a j‖ ^ 2 : ℝ) : ℂ) := by
        intro j hj
        rw [integral_finset_sum_complex sel _ fun k hk ↦ hint_ss j hj k hk, Finset.sum_eq_single j]
        · rw [integral_const_mul, integral_star_mul_self_eq (hs_mem j hj), hs_var j hj,
            Complex.ofReal_one, mul_one, complex_star_mul_self, Complex.ofReal_pow]
        · intro k hk hkj; rw [integral_const_mul, hs_uncorr j hj k hk hkj.symm, mul_zero]
        · intro hjn; exact False.elim (hjn hj)
      rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
    have h2 : ∫ ω, t2 ω ∂P = 0 := by
      dsimp only [t2]
      rw [integral_finset_sum_complex sel _ fun k hk ↦ hint_sn k hk]
      exact Finset.sum_eq_zero fun k hk ↦ by rw [integral_const_mul, hsn_uncorr k hk, mul_zero]
    have h3 : ∫ ω, t3 ω ∂P = 0 := by
      dsimp only [t3]
      rw [integral_finset_sum_complex sel _ fun k hk ↦ hint_ns k hk]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [integral_const_mul]
      have hconj : ∫ ω, star (nProj ω) * s k ω ∂P = 0 := by
        have hswap : (fun ω ↦ star (nProj ω) * s k ω) =
            fun ω ↦ star (star (s k ω) * nProj ω) := by ext ω; simp [mul_comm]
        rw [hswap]; simp_rw [Complex.star_def]
        rw [integral_conj, ← Complex.star_def, hsn_uncorr k hk, star_zero]
      rw [hconj, mul_zero]
    have h4 : ∫ ω, t4 ω ∂P = ((η * ‖m‖ ^ 2 * σSq : ℝ) : ℂ) := by
      dsimp only [t4]
      rw [integral_const_mul, integral_star_mul_self_eq hn_mem, hn_pow,
        ← Complex.ofReal_mul, mul_assoc]
    rw [h1, h2, h3, h4, sub_zero, sub_zero, Complex.ofReal_add]
  have hre : (fun ω ↦ ‖e ω‖ ^ 2) = fun ω ↦ (star (e ω) * e ω).re := by
    ext ω; rw [complex_star_mul_self, ← Complex.ofReal_pow, Complex.ofReal_re]
  change (∫ ω, ‖e ω‖ ^ 2 ∂P) = _
  rw [hre, integral_complex_re (integrable_star_mul_of_memLp he_mem he_mem), hval,
    Complex.ofReal_re]

/-- MSE decomposition when the additive noise vector has uncorrelated zero-mean coordinates
of variance `σSq`. -/
theorem aircomp_mse_decomposition_whiteNoise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η σSq : ℝ)
    (b : Fin K → ℂ) (sel : Finset (Fin K)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → Ω → ℂ) (n : Ω → EuclideanSpace ℂ (Fin N)) (hη : 0 ≤ η)
    (hs_mem : ∀ k ∈ sel, MemLp (s k) 2 P)
    (hn_mem : ∀ i : Fin N, MemLp (fun ω ↦ n ω i) 2 P)
    (hs_var : ∀ k ∈ sel, ∫ ω, ‖s k ω‖ ^ 2 ∂P = 1)
    (hs_uncorr : ∀ j ∈ sel, ∀ k ∈ sel, j ≠ k → ∫ ω, star (s j ω) * s k ω ∂P = 0)
    (hsn_uncorr : ∀ k ∈ sel, ∀ i : Fin N, ∫ ω, star (s k ω) * n ω i ∂P = 0)
    (hn_cov : ∀ i j : Fin N,
      ∫ ω, star (n ω i) * n ω j ∂P = if i = j then (σSq : ℂ) else 0) :
    ∫ ω, ‖aircompError m η b sel h (fun k ↦ s k ω) (n ω)‖ ^ 2 ∂P =
      (∑ k ∈ sel, ‖aircompFadingResidual m η b h k‖ ^ 2) + η * ‖m‖ ^ 2 * σSq := by
  have hn_proj_eq : (fun ω ↦ inner ℂ m (n ω)) = fun ω ↦ ∑ i : Fin N, star (m i) * n ω i := by
    ext ω; exact channelInner_eq_sum m (n ω)
  have hn_proj_mem : MemLp (fun ω ↦ inner ℂ m (n ω)) 2 P := by
    rw [hn_proj_eq]
    exact memLp_finset_sum_complex Finset.univ (fun i ω ↦ star (m i) * n ω i)
      fun i _ ↦ (hn_mem i).const_mul (star (m i))
  have hsn_proj : ∀ k ∈ sel, ∫ ω, star (s k ω) * inner ℂ m (n ω) ∂P = 0 := by
    intro k hk
    have hmul : (fun ω ↦ star (s k ω) * inner ℂ m (n ω)) =
        fun ω ↦ ∑ i : Fin N, star (m i) * (star (s k ω) * n ω i) := by
      ext ω; rw [← channelInner_def, channelInner_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, integral_finset_sum_complex Finset.univ _ fun i _ ↦
      (integrable_star_mul_of_memLp (hs_mem k hk) (hn_mem i)).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hsn_uncorr k hk i, mul_zero]
  have hn_pow : ∫ ω, ‖inner ℂ m (n ω)‖ ^ 2 ∂P = ‖m‖ ^ 2 * σSq := by
    have hint_ij : ∀ i j : Fin N,
        Integrable (fun ω ↦ (m i * star (m j)) * (star (n ω i) * n ω j)) P :=
      fun i j ↦ (integrable_star_mul_of_memLp (hn_mem i) (hn_mem j)).const_mul _
    have hprod : (fun ω ↦ star (inner ℂ m (n ω)) * inner ℂ m (n ω)) =
        fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, (m i * star (m j)) * (star (n ω i) * n ω j) := by
      ext ω; rw [← channelInner_def, channelInner_eq_sum, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_mul, star_star]; ring
    have hint_complex : ∫ ω, star (inner ℂ m (n ω)) * inner ℂ m (n ω) ∂P =
        ((‖m‖ ^ 2 * σSq : ℝ) : ℂ) := by
      rw [hprod, integral_finset_sum_complex Finset.univ _ fun i _ ↦
        integrable_finset_sum_complex Finset.univ _ fun j _ ↦ hint_ij i j]
      have hinner : ∀ i : Fin N,
          (∫ ω, (∑ j : Fin N, (m i * star (m j)) * (star (n ω i) * n ω j)) ∂P) =
            ((‖m i‖ ^ 2 * σSq : ℝ) : ℂ) := by
        intro i
        rw [integral_finset_sum_complex Finset.univ _ fun j _ ↦ hint_ij i j, Finset.sum_eq_single i]
        · rw [integral_const_mul, hn_cov i i]
          split_ifs with hii
          · rw [complex_mul_star_self, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
          · exact False.elim (hii rfl)
        · intro j _ hji
          rw [integral_const_mul, hn_cov i j]
          split_ifs with hij
          · exact False.elim (hji hij.symm)
          · simp
        · intro hin; exact False.elim (hin (Finset.mem_univ i))
      rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Complex.ofReal_sum, ← Finset.sum_mul,
        EuclideanSpace.norm_sq_eq]
    have hre : (fun ω ↦ ‖inner ℂ m (n ω)‖ ^ 2) =
        fun ω ↦ (star (inner ℂ m (n ω)) * inner ℂ m (n ω)).re := by
      ext ω; rw [complex_star_mul_self, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre, integral_complex_re (integrable_star_mul_of_memLp hn_proj_mem hn_proj_mem),
      hint_complex, Complex.ofReal_re]
  exact aircomp_mse_decomposition m η σSq b sel h s n hη hs_mem hn_proj_mem
    hs_var hs_uncorr hsn_proj hn_pow

/-- Under zero-forcing fading elimination ($a_k = 0$ for all $k \in \mathcal{S}$), the MSE
reduces to $\eta \|\mathbf{m}\|^2 \sigma^2$. -/
theorem aircomp_mse_zero_fading
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η σSq : ℝ)
    (b : Fin K → ℂ) (sel : Finset (Fin K)) (h : Fin K → EuclideanSpace ℂ (Fin N))
    (s : Fin K → Ω → ℂ) (n : Ω → EuclideanSpace ℂ (Fin N)) (hη : 0 ≤ η)
    (hzero : ∀ k ∈ sel, aircompFadingResidual m η b h k = 0)
    (hn_pow : ∫ ω, ‖inner ℂ m (n ω)‖ ^ 2 ∂P = ‖m‖ ^ 2 * σSq) :
    ∫ ω, ‖aircompError m η b sel h (fun k ↦ s k ω) (n ω)‖ ^ 2 ∂P = η * ‖m‖ ^ 2 * σSq := by
  have herr : (fun ω ↦ ‖aircompError m η b sel h (fun k ↦ s k ω) (n ω)‖ ^ 2) =
      fun ω ↦ η * ‖inner ℂ m (n ω)‖ ^ 2 := by
    ext ω
    rw [aircompError_eq_fading_sub_noise]
    have hsum0 : (∑ k ∈ sel, aircompFadingResidual m η b h k * s k ω) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, zero_mul]
    rw [hsum0, zero_sub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg η), mul_pow, Real.sq_sqrt hη]
  rw [herr, integral_const_mul, hn_pow, mul_assoc]

/-! ### Section 2: MSE Minimization Problem and Reformulations -/

/-- Feasibility predicate for the joint beamforming, scaling, transmit-precoding, and device
selection MSE minimization problem. -/
def IsMseMinFeasible {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N)) (S : ℕ) (Ptx : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) (η : ℝ) (b : Fin K → ℂ) (sel : Finset (Fin K)) : Prop :=
  sel.card = S ∧ 0 < η ∧ (∀ k ∈ sel, (√η : ℂ) * inner ℂ m (h k) * b k = 1) ∧
    (∀ k ∈ sel, ‖b k‖ ^ 2 ≤ Ptx)

@[simp]
theorem isMseMinFeasible_def {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N)) (S : ℕ) (Ptx : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) (η : ℝ) (b : Fin K → ℂ) (sel : Finset (Fin K)) :
    IsMseMinFeasible h S Ptx m η b sel ↔
      sel.card = S ∧ 0 < η ∧ (∀ k ∈ sel, (√η : ℂ) * inner ℂ m (h k) * b k = 1) ∧
        (∀ k ∈ sel, ‖b k‖ ^ 2 ≤ Ptx) := Iff.rfl

/-- Normalized MSE objective $\|\mathbf{m}\|^2 \eta$ (up to noise variance $\sigma^2$). -/
def mseMinObjective {N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η : ℝ) : ℝ := ‖m‖ ^ 2 * η

@[simp]
theorem mseMinObjective_def {N : ℕ} (m : EuclideanSpace ℂ (Fin N)) (η : ℝ) :
    mseMinObjective m η = ‖m‖ ^ 2 * η := rfl

/-- Optimal zero-forcing transmit coefficient
$b_k = \frac{\mathbf{h}_k^{\mathrm{H}} \mathbf{m}}{\sqrt{\eta}\,\|\mathbf{m}^{\mathrm{H}}
\mathbf{h}_k\|^2}$. -/
def optimalTransmitCoeff {N : ℕ} (m h : EuclideanSpace ℂ (Fin N)) (η : ℝ) : ℂ :=
  star (inner ℂ m h) / ((√η : ℂ) * ((‖inner ℂ m h‖ ^ 2 : ℝ) : ℂ))

theorem optimalTransmitCoeff_def {N : ℕ} (m h : EuclideanSpace ℂ (Fin N)) (η : ℝ) :
    optimalTransmitCoeff m h η =
      star (inner ℂ m h) / ((√η : ℂ) * ((‖inner ℂ m h‖ ^ 2 : ℝ) : ℂ)) := rfl

/-- Optimal scaling factor $\eta = \max_{k \in \mathcal{S}} (P \|\mathbf{m}^{\mathrm{H}}
\mathbf{h}_k\|^2)^{-1}$ for a nonempty selected device subset. -/
def optimalScalingFactor {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K)) (hne : sel.Nonempty) : ℝ :=
  sel.sup' hne (fun k ↦ (Ptx * channelPower m (h k))⁻¹)

theorem optimalScalingFactor_def {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K)) (hne : sel.Nonempty) :
    optimalScalingFactor h Ptx m sel hne =
      sel.sup' hne (fun k ↦ (Ptx * channelPower m (h k))⁻¹) := rfl

/-- Reduced MSE objective $\max_{k \in \mathcal{S}} \frac{\|\mathbf{m}\|^2}{P
\|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|^2}$ after eliminating $b_k$ and $\eta$. -/
def mseMinReducedObj {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K)) (hne : sel.Nonempty) : ℝ :=
  sel.sup' hne (fun k ↦ ‖m‖ ^ 2 / (Ptx * channelPower m (h k)))

/-- Max-min weighted channel gain objective $\min_{k \in \mathcal{S}} P \|\mathbf{m}^{\mathrm{H}}
\mathbf{h}_k\|^2$. -/
def maxMinGainObj {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K)) (hne : sel.Nonempty) : ℝ :=
  sel.inf' hne (fun k ↦ Ptx * channelPower m (h k))

/-- If some selected device has zero inner product $\mathbf{m}^{\mathrm{H}} \mathbf{h}_k = 0$,
no scaling factor and transmit precoder can satisfy the zero-forcing alignment constraint. -/
theorem not_isMseMinFeasible_of_inner_eq_zero {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (S : ℕ) (Ptx : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) (η : ℝ) (b : Fin K → ℂ) (sel : Finset (Fin K))
    (hk : ∃ k ∈ sel, inner ℂ m (h k) = 0) :
    ¬ IsMseMinFeasible h S Ptx m η b sel := by
  rintro ⟨_, _, halign, _⟩
  obtain ⟨k, hmem, hzero⟩ := hk
  have h1 := halign k hmem
  rw [hzero, mul_zero, zero_mul] at h1
  exact zero_ne_one h1

private lemma mul_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    c * s.sup' hs f = s.sup' hs (fun i ↦ c * f i) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · refine le_antisymm ?_ (Finset.sup'_le hs _ fun i hi ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc)
    rw [← le_div_iff₀' hc_pos]
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    rw [le_div_iff₀' hc_pos]
    exact Finset.le_sup' (fun j ↦ c * f j) hi

/-- Eliminating the transmit precoder `b` and scaling factor `η` reduces the MSE minimization
problem to `mseMinReducedObj` for fixed `(m, sel)`. -/
theorem mseMin_eliminates_precoder_and_scaling {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (S : ℕ) {Ptx : ℝ} (hPtx : 0 < Ptx)
    (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K)) (hne : sel.Nonempty)
    (hcard : sel.card = S) (hm : ∀ k ∈ sel, inner ℂ m (h k) ≠ 0) :
    let ηStar := optimalScalingFactor h Ptx m sel hne
    let bStar := fun k ↦ optimalTransmitCoeff m (h k) ηStar
    IsMseMinFeasible h S Ptx m ηStar bStar sel ∧
      mseMinObjective m ηStar = mseMinReducedObj h Ptx m sel hne ∧
      ∀ η b, IsMseMinFeasible h S Ptx m η b sel →
        mseMinObjective m ηStar ≤ mseMinObjective m η := by
  intro ηStar bStar
  have hgain_pos : ∀ k ∈ sel, 0 < Ptx * channelPower m (h k) := fun k hk ↦
    mul_pos hPtx ((channelPower_pos_iff m (h k)).mpr (hm k hk))
  have hη_pos : 0 < ηStar := by
    obtain ⟨k₀, hk₀⟩ := hne
    exact lt_of_lt_of_le (inv_pos.mpr (hgain_pos k₀ hk₀))
      (Finset.le_sup' (fun k ↦ (Ptx * channelPower m (h k))⁻¹) hk₀)
  have halign : ∀ k ∈ sel, (√ηStar : ℂ) * inner ℂ m (h k) * bStar k = 1 := by
    intro k hk
    have hsqrt_ne : (√ηStar : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hη_pos))
    have hcp_pos : 0 < ‖inner ℂ m (h k)‖ ^ 2 := (channelPower_pos_iff m (h k)).mpr (hm k hk)
    have hnorm_ne : ((‖inner ℂ m (h k)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt hcp_pos)
    have hprod : inner ℂ m (h k) * star (inner ℂ m (h k)) =
        ((‖inner ℂ m (h k)‖ ^ 2 : ℝ) : ℂ) := by
      rw [complex_mul_star_self, Complex.ofReal_pow]
    dsimp only [bStar, optimalTransmitCoeff]
    calc (√ηStar : ℂ) * inner ℂ m (h k) *
          (star (inner ℂ m (h k)) / ((√ηStar : ℂ) * ((‖inner ℂ m (h k)‖ ^ 2 : ℝ) : ℂ)))
        = ((√ηStar : ℂ) * (inner ℂ m (h k) * star (inner ℂ m (h k)))) /
            ((√ηStar : ℂ) * ((‖inner ℂ m (h k)‖ ^ 2 : ℝ) : ℂ)) := by ring
      _ = ((√ηStar : ℂ) * ((‖inner ℂ m (h k)‖ ^ 2 : ℝ) : ℂ)) /
            ((√ηStar : ℂ) * ((‖inner ℂ m (h k)‖ ^ 2 : ℝ) : ℂ)) := by rw [hprod]
      _ = 1 := div_self (mul_ne_zero hsqrt_ne hnorm_ne)
  have hpow : ∀ k ∈ sel, ‖bStar k‖ ^ 2 ≤ Ptx := by
    intro k hk
    have hcp_pos : 0 < channelPower m (h k) := (channelPower_pos_iff m (h k)).mpr (hm k hk)
    have hle : (Ptx * channelPower m (h k))⁻¹ ≤ ηStar :=
      Finset.le_sup' (fun j ↦ (Ptx * channelPower m (h j))⁻¹) hk
    have h1 : 1 ≤ ηStar * (Ptx * channelPower m (h k)) :=
      (inv_le_iff_one_le_mul₀ (hgain_pos k hk)).mp hle
    have h2 : (ηStar * channelPower m (h k))⁻¹ ≤ Ptx := by
      rw [inv_le_iff_one_le_mul₀ (mul_pos hη_pos hcp_pos)]
      linarith
    have hb_norm : ‖bStar k‖ ^ 2 = (ηStar * channelPower m (h k))⁻¹ := by
      dsimp only [bStar, optimalTransmitCoeff]
      rw [norm_div, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg ηStar),
        Real.norm_of_nonneg (sq_nonneg _), div_pow, mul_pow, Real.sq_sqrt (le_of_lt hη_pos),
        ← channelPower_def]
      have hcp_ne : channelPower m (h k) ≠ 0 := ne_of_gt hcp_pos
      have hη_ne : ηStar ≠ 0 := ne_of_gt hη_pos
      field_simp [hcp_ne, hη_ne]
    rw [hb_norm]
    exact h2
  refine ⟨⟨hcard, hη_pos, halign, hpow⟩, ?_, ?_⟩
  · dsimp only [ηStar, mseMinReducedObj]
    rw [mseMinObjective_def, optimalScalingFactor_def, mul_finset_sup' sel hne (sq_nonneg _)]
    exact Finset.sup'_congr hne rfl fun k _ ↦ (div_eq_mul_inv _ _).symm
  · rintro η b ⟨_, hη, halign_b, hpow_b⟩
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine Finset.sup'_le hne _ fun k hk ↦ ?_
    have hcp_pos : 0 < channelPower m (h k) := (channelPower_pos_iff m (h k)).mpr (hm k hk)
    have h1_norm : (1 : ℝ) = η * channelPower m (h k) * ‖b k‖ ^ 2 := by
      have h1 := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (halign_b k hk)
      simp only [norm_one, one_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg η), mul_pow, Real.sq_sqrt (le_of_lt hη),
        ← channelPower_def] at h1
      exact h1.symm
    have hprod_ge : 1 ≤ η * (Ptx * channelPower m (h k)) := by
      have hle_b : η * channelPower m (h k) * ‖b k‖ ^ 2 ≤ η * channelPower m (h k) * Ptx :=
        mul_le_mul_of_nonneg_left (hpow_b k hk) (mul_nonneg (le_of_lt hη) (le_of_lt hcp_pos))
      linarith
    exact (inv_le_iff_one_le_mul₀ (hgain_pos k hk)).mpr hprod_ge

/-- Scale invariance of the reduced MSE objective under nonzero complex scalar multiplication
`m ↦ c • m`, and unit-sphere equivalence with max-min weighted channel gain maximization. -/
theorem mseMin_unitSphere_and_maxMin_equiv {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 < Ptx) :
    (∀ (c : ℂ) (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K)) (hne : sel.Nonempty),
      c ≠ 0 → mseMinReducedObj h Ptx (c • m) sel hne = mseMinReducedObj h Ptx m sel hne) ∧
    (∀ m : EuclideanSpace ℂ (Fin N), m ≠ 0 →
      let u : EuclideanSpace ℂ (Fin N) := ((‖m‖⁻¹ : ℝ) : ℂ) • m
      u ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ∧
        ∀ (sel : Finset (Fin K)) (hne : sel.Nonempty),
          mseMinReducedObj h Ptx u sel hne = mseMinReducedObj h Ptx m sel hne) ∧
    (∀ (m₁ m₂ : EuclideanSpace ℂ (Fin N)) (sel₁ sel₂ : Finset (Fin K))
      (hne₁ : sel₁.Nonempty) (hne₂ : sel₂.Nonempty),
      ‖m₁‖ = 1 → ‖m₂‖ = 1 →
      (∀ k ∈ sel₁, inner ℂ m₁ (h k) ≠ 0) →
      (∀ k ∈ sel₂, inner ℂ m₂ (h k) ≠ 0) →
      (mseMinReducedObj h Ptx m₁ sel₁ hne₁ ≤ mseMinReducedObj h Ptx m₂ sel₂ hne₂ ↔
        maxMinGainObj h Ptx m₂ sel₂ hne₂ ≤ maxMinGainObj h Ptx m₁ sel₁ hne₁)) := by
  have hscale : ∀ (c : ℂ) (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K))
      (hne : sel.Nonempty), c ≠ 0 →
      mseMinReducedObj h Ptx (c • m) sel hne = mseMinReducedObj h Ptx m sel hne := by
    intro c m sel hne hc
    refine Finset.sup'_congr hne rfl fun k _ ↦ ?_
    rw [norm_smul, mul_pow, channelPower_smul]
    have hc2 : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
    rw [mul_left_comm Ptx, mul_div_mul_left _ _ hc2]
  refine ⟨hscale, ?_, ?_⟩
  · intro m hm
    have hc : ((‖m‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hm))
    have hu_norm : ‖((‖m‖⁻¹ : ℝ) : ℂ) • m‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm)]
    refine ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hu_norm, ?_⟩
    intro sel hne
    exact hscale ((‖m‖⁻¹ : ℝ) : ℂ) m sel hne hc
  · intro m₁ m₂ sel₁ sel₂ hne₁ hne₂ hm₁ hm₂ hk₁ hk₂
    have hinv_eq : ∀ (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K)) (hne : sel.Nonempty),
        ‖m‖ = 1 → (∀ k ∈ sel, inner ℂ m (h k) ≠ 0) →
        mseMinReducedObj h Ptx m sel hne = (maxMinGainObj h Ptx m sel hne)⁻¹ := by
      intro m sel hne hm hk
      have hpos_inf : 0 < maxMinGainObj h Ptx m sel hne :=
        (Finset.lt_inf'_iff hne).mpr fun k hmem ↦
          mul_pos hPtx ((channelPower_pos_iff m (h k)).mpr (hk k hmem))
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne _ fun k hmem ↦ ?_
        rw [hm, one_pow, one_div]
        exact inv_anti₀ hpos_inf (Finset.inf'_le _ hmem)
      · rw [inv_le_iff_one_le_mul₀ hpos_inf]
        obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ Ptx * channelPower m (h k))
        change maxMinGainObj h Ptx m sel hne = Ptx * channelPower m (h k₀) at hmin
        rw [hmin]
        have hsup := Finset.le_sup' (fun k ↦ ‖m‖ ^ 2 / (Ptx * channelPower m (h k))) hk₀
        rw [hm, one_pow, one_div] at hsup
        have hsup' : (Ptx * channelPower m (h k₀))⁻¹ ≤ mseMinReducedObj h Ptx m sel hne :=
          hsup.trans_eq (Finset.sup'_congr hne rfl fun k _ ↦ by rw [hm, one_pow])
        have hg_pos : 0 < Ptx * channelPower m (h k₀) :=
          mul_pos hPtx ((channelPower_pos_iff m (h k₀)).mpr (hk k₀ hk₀))
        exact (inv_le_iff_one_le_mul₀ hg_pos).mp hsup'
    have hpos₁ : 0 < maxMinGainObj h Ptx m₁ sel₁ hne₁ :=
      (Finset.lt_inf'_iff hne₁).mpr fun k hmem ↦
        mul_pos hPtx ((channelPower_pos_iff m₁ (h k)).mpr (hk₁ k hmem))
    have hpos₂ : 0 < maxMinGainObj h Ptx m₂ sel₂ hne₂ :=
      (Finset.lt_inf'_iff hne₂).mpr fun k hmem ↦
        mul_pos hPtx ((channelPower_pos_iff m₂ (h k)).mpr (hk₂ k hmem))
    rw [hinv_eq m₁ sel₁ hne₁ hm₁ hk₁, hinv_eq m₂ sel₂ hne₂ hm₂ hk₂]
    exact inv_le_inv₀ hpos₁ hpos₂

/-! ### Section 3: Maximizing the Number of Selected Devices -/

/-- Extended-nonnegative per-device MSE $\mathrm{MSE}_k \in [0, \infty]$, safely mapping zero
channel gain to $\top$ when $\sigma^2 > 0$. -/
def deviceMseENNReal {N : ℕ} (Ptx σSq : ℝ) (m h : EuclideanSpace ℂ (Fin N)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖m‖ ^ 2 * σSq) / ENNReal.ofReal (Ptx * channelPower m h)

/-- Real-valued per-device MSE $\mathrm{MSE}_k = \frac{\|\mathbf{m}\|^2 \sigma^2}
{P \|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|^2}$. -/
def deviceMse {N : ℕ} (Ptx σSq : ℝ) (m h : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (‖m‖ ^ 2 * σSq) / (Ptx * channelPower m h)

theorem deviceMseENNReal_eq_ofReal {N : ℕ} {Ptx : ℝ} (hPtx : 0 < Ptx) (σSq : ℝ)
    {m h : EuclideanSpace ℂ (Fin N)} (hmh : inner ℂ m h ≠ 0) :
    deviceMseENNReal Ptx σSq m h = ENNReal.ofReal (deviceMse Ptx σSq m h) := by
  have hden : 0 < Ptx * channelPower m h := mul_pos hPtx ((channelPower_pos_iff m h).mpr hmh)
  rw [deviceMseENNReal, deviceMse, ENNReal.ofReal_div_of_pos hden]

private lemma deviceMseENNReal_eq_top_of_inner_eq_zero {N : ℕ} {Ptx σSq : ℝ}
    {m h : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1) (hσ : 0 < σSq) (hmh : inner ℂ m h = 0) :
    deviceMseENNReal Ptx σSq m h = ⊤ := by
  have hcp0 : channelPower m h = 0 := by
    rw [channelPower_def, hmh, norm_zero, zero_pow two_ne_zero]
  have hnum_ne : ENNReal.ofReal (‖m‖ ^ 2 * σSq) ≠ 0 := by
    rw [hm, one_pow, one_mul]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr hσ)
  rw [deviceMseENNReal, hcp0, mul_zero, ENNReal.ofReal_zero, ENNReal.div_zero hnum_ne]

/-- Characterization of `deviceMseENNReal Ptx σSq m h ≤ ENNReal.ofReal mseBar` on the unit sphere
in terms of nonzero inner product and real `deviceMse`. -/
theorem deviceMseENNReal_le_iff {N : ℕ} {Ptx σSq mseBar : ℝ} {m : EuclideanSpace ℂ (Fin N)}
    (hm : ‖m‖ = 1) (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    (h : EuclideanSpace ℂ (Fin N)) :
    deviceMseENNReal Ptx σSq m h ≤ ENNReal.ofReal mseBar ↔
      inner ℂ m h ≠ 0 ∧ deviceMse Ptx σSq m h ≤ mseBar := by
  by_cases hmh : inner ℂ m h = 0
  · simp [hmh, deviceMseENNReal_eq_top_of_inner_eq_zero hm hσ hmh]
  · rw [deviceMseENNReal_eq_ofReal hPtx σSq hmh, ENNReal.ofReal_le_ofReal_iff (le_of_lt hmse)]
    exact ⟨fun hle ↦ ⟨hmh, hle⟩, fun ⟨_, hle⟩ ↦ hle⟩

/-- Channel-gain threshold characterization of
`deviceMseENNReal Ptx σSq m h ≤ ENNReal.ofReal mseBar`:
$\mathrm{MSE}_k \le \overline{\mathrm{MSE}} \iff \frac{\sigma^2}{P\,\overline{\mathrm{MSE}}} \le
\|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|^2$. -/
theorem deviceMseENNReal_le_iff_channelPower {N : ℕ} {Ptx σSq mseBar : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1) (hPtx : 0 < Ptx) (hσ : 0 < σSq)
    (hmse : 0 < mseBar) (h : EuclideanSpace ℂ (Fin N)) :
    deviceMseENNReal Ptx σSq m h ≤ ENNReal.ofReal mseBar ↔
      σSq / (Ptx * mseBar) ≤ channelPower m h := by
  rw [deviceMseENNReal_le_iff hm hPtx hσ hmse h]
  have hthresh : 0 < σSq / (Ptx * mseBar) := div_pos hσ (mul_pos hPtx hmse)
  constructor
  · rintro ⟨hmh, hle⟩
    have hcp : 0 < channelPower m h := (channelPower_pos_iff m h).mpr hmh
    rw [deviceMse, hm, one_pow, one_mul, div_le_iff₀ (mul_pos hPtx hcp)] at hle
    rw [div_le_iff₀ (mul_pos hPtx hmse)]; linarith
  · intro hle
    have hcp : 0 < channelPower m h := lt_of_lt_of_le hthresh hle
    refine ⟨(channelPower_pos_iff m h).mp hcp, ?_⟩
    rw [deviceMse, hm, one_pow, one_mul, div_le_iff₀ (mul_pos hPtx hcp)]
    rw [div_le_iff₀ (mul_pos hPtx hmse)] at hle; linarith

/-- Strict inequality characterization of `deviceMseENNReal Ptx σSq m h < ENNReal.ofReal mseBar`. -/
theorem deviceMseENNReal_lt_iff {N : ℕ} {Ptx σSq mseBar : ℝ} {m : EuclideanSpace ℂ (Fin N)}
    (hm : ‖m‖ = 1) (hPtx : 0 < Ptx) (hσ : 0 < σSq) (hmse : 0 < mseBar)
    (h : EuclideanSpace ℂ (Fin N)) :
    deviceMseENNReal Ptx σSq m h < ENNReal.ofReal mseBar ↔
      inner ℂ m h ≠ 0 ∧ deviceMse Ptx σSq m h < mseBar := by
  by_cases hmh : inner ℂ m h = 0
  · simp [hmh, deviceMseENNReal_eq_top_of_inner_eq_zero hm hσ hmh]
  · rw [deviceMseENNReal_eq_ofReal hPtx σSq hmh, ENNReal.ofReal_lt_ofReal_iff hmse]
    exact ⟨fun hlt ↦ ⟨hmh, hlt⟩, fun ⟨_, hlt⟩ ↦ hlt⟩

/-- Channel-gain strict threshold characterization of
`deviceMseENNReal Ptx σSq m h < ENNReal.ofReal mseBar`. -/
theorem deviceMseENNReal_lt_iff_channelPower {N : ℕ} {Ptx σSq mseBar : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1) (hPtx : 0 < Ptx) (hσ : 0 < σSq)
    (hmse : 0 < mseBar) (h : EuclideanSpace ℂ (Fin N)) :
    deviceMseENNReal Ptx σSq m h < ENNReal.ofReal mseBar ↔
      σSq / (Ptx * mseBar) < channelPower m h := by
  rw [deviceMseENNReal_lt_iff hm hPtx hσ hmse h]
  have hthresh : 0 < σSq / (Ptx * mseBar) := div_pos hσ (mul_pos hPtx hmse)
  constructor
  · rintro ⟨hmh, hlt⟩
    have hcp : 0 < channelPower m h := (channelPower_pos_iff m h).mpr hmh
    rw [deviceMse, hm, one_pow, one_mul, div_lt_iff₀ (mul_pos hPtx hcp)] at hlt
    rw [div_lt_iff₀ (mul_pos hPtx hmse)]; linarith
  · intro hlt
    have hcp : 0 < channelPower m h := lt_trans hthresh hlt
    refine ⟨(channelPower_pos_iff m h).mp hcp, ?_⟩
    rw [deviceMse, hm, one_pow, one_mul, div_lt_iff₀ (mul_pos hPtx hcp)]
    rw [div_lt_iff₀ (mul_pos hPtx hmse)] at hlt; linarith

/-- Feasibility predicate for maximizing the number of selected devices under the per-device
MSE tolerance $\overline{\mathrm{MSE}}$. -/
def IsDeviceMaxFeasible {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K)) : Prop :=
  ‖m‖ = 1 ∧ ∀ k ∈ sel, deviceMseENNReal Ptx σSq m (h k) ≤ ENNReal.ofReal mseBar

theorem isDeviceMaxFeasible_def {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K)) :
    IsDeviceMaxFeasible h Ptx σSq mseBar m sel ↔
      ‖m‖ = 1 ∧ ∀ k ∈ sel, deviceMseENNReal Ptx σSq m (h k) ≤ ENNReal.ofReal mseBar := Iff.rfl

/-- For a nonempty subset `sel`, `IsDeviceMaxFeasible` holds if and only if `‖m‖ = 1` and the
worst-case MSE $\max_{k \in \mathcal{S}} \mathrm{MSE}_k$ is at most $\overline{\mathrm{MSE}}$. -/
theorem isDeviceMaxFeasible_iff_sup' {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N))
    (sel : Finset (Fin K)) (hne : sel.Nonempty) :
    IsDeviceMaxFeasible h Ptx σSq mseBar m sel ↔
      ‖m‖ = 1 ∧
        sel.sup' hne (fun k ↦ deviceMseENNReal Ptx σSq m (h k)) ≤ ENNReal.ofReal mseBar := by
  rw [isDeviceMaxFeasible_def, Finset.sup'_le_iff]

/-! ### Section 4: Phase Invariance and Infinite Optimal Solutions -/

/-- Phase rotation $\mathbf{m} \mapsto e^{j \theta} \mathbf{m}$ of a complex beamforming vector. -/
def phaseRotate {N : ℕ} (θ : ℝ) (m : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  Complex.exp ((θ : ℂ) * Complex.I) • m

@[simp]
theorem phaseRotate_norm {N : ℕ} (θ : ℝ) (m : EuclideanSpace ℂ (Fin N)) :
    ‖phaseRotate θ m‖ = ‖m‖ := by
  rw [phaseRotate, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem phaseRotate_mem_sphere {N : ℕ} (θ : ℝ) {m : EuclideanSpace ℂ (Fin N)}
    (hm : m ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :
    phaseRotate θ m ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using
    (phaseRotate_norm θ m).trans (by simpa [Metric.mem_sphere, dist_zero_right] using hm)

@[simp]
theorem phaseRotate_channelPower {N : ℕ} (θ : ℝ) (m h : EuclideanSpace ℂ (Fin N)) :
    channelPower (phaseRotate θ m) h = channelPower m h := by
  rw [phaseRotate, channelPower_smul, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]

@[simp]
theorem phaseRotate_deviceMseENNReal {N : ℕ} (θ Ptx σSq : ℝ) (m h : EuclideanSpace ℂ (Fin N)) :
    deviceMseENNReal Ptx σSq (phaseRotate θ m) h = deviceMseENNReal Ptx σSq m h := by
  simp only [deviceMseENNReal, phaseRotate_norm, phaseRotate_channelPower]

@[simp]
theorem phaseRotate_deviceMse {N : ℕ} (θ Ptx σSq : ℝ) (m h : EuclideanSpace ℂ (Fin N)) :
    deviceMse Ptx σSq (phaseRotate θ m) h = deviceMse Ptx σSq m h := by
  simp only [deviceMse, phaseRotate_norm, phaseRotate_channelPower]

/-- Global optimality predicate for the unit-sphere max-min weighted channel gain problem. -/
def IsMseMinOptimal {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N)) (S : ℕ) (Ptx : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K)) : Prop :=
  (‖m‖ = 1 ∧ sel.card = S) ∧
    ∀ (m' : EuclideanSpace ℂ (Fin N)) (sel' : Finset (Fin K)),
      ‖m'‖ = 1 → sel'.card = S → ∀ (hne : sel.Nonempty) (hne' : sel'.Nonempty),
        maxMinGainObj h Ptx m' sel' hne' ≤ maxMinGainObj h Ptx m sel hne

/-- Global optimality predicate for maximizing the number of selected devices under the
per-device MSE constraint. -/
def IsDeviceMaxOptimal {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx σSq mseBar : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K)) : Prop :=
  IsDeviceMaxFeasible h Ptx σSq mseBar m sel ∧
    ∀ (m' : EuclideanSpace ℂ (Fin N)) (sel' : Finset (Fin K)),
      IsDeviceMaxFeasible h Ptx σSq mseBar m' sel' → sel'.card ≤ sel.card

/-- Phase invariance of constraints and objectives for both the MSE minimization problem and the
selected-device maximization problem under $\mathbf{m} \mapsto e^{j\theta}\mathbf{m}$. -/
theorem phaseInvariance_problems {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (S : ℕ) (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N))
    (sel : Finset (Fin K)) (θ : ℝ) :
    ((‖phaseRotate θ m‖ = 1 ∧ sel.card = S) ↔ (‖m‖ = 1 ∧ sel.card = S)) ∧
    (∀ hne : sel.Nonempty,
      maxMinGainObj h Ptx (phaseRotate θ m) sel hne = maxMinGainObj h Ptx m sel hne) ∧
    (∀ hne : sel.Nonempty,
      mseMinReducedObj h Ptx (phaseRotate θ m) sel hne = mseMinReducedObj h Ptx m sel hne) ∧
    (IsDeviceMaxFeasible h Ptx σSq mseBar (phaseRotate θ m) sel ↔
      IsDeviceMaxFeasible h Ptx σSq mseBar m sel) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [phaseRotate_norm]
  · intro hne; exact Finset.inf'_congr hne rfl fun k _ ↦ by rw [phaseRotate_channelPower]
  · intro hne
    exact Finset.sup'_congr hne rfl fun k _ ↦ by rw [phaseRotate_norm, phaseRotate_channelPower]
  · simp only [IsDeviceMaxFeasible, phaseRotate_norm, phaseRotate_deviceMseENNReal]

/-- The phase-rotation orbit $\{e^{j\theta} \mathbf{m} \mid \theta \in \mathbb{R}\}$ of any
unit-norm vector $\mathbf{m}$ is infinite. -/
theorem phaseRotate_set_infinite {N : ℕ} {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1) :
    {w : EuclideanSpace ℂ (Fin N) | ∃ θ : ℝ, w = phaseRotate θ m}.Infinite := by
  have hm_ne : m ≠ 0 := by intro h0; rw [h0, norm_zero] at hm; exact zero_ne_one hm
  have hinj : Set.InjOn (fun θ : ℝ ↦ phaseRotate θ m) (Set.Ico 0 (2 * Real.pi)) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
      smul_left_injective ℂ hm_ne heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk_real : θ₁ = θ₂ + 2 * (k : ℝ) * Real.pi := by
      have hk1 : (θ₁ : ℂ) = (θ₂ : ℂ) + 2 * (k : ℂ) * Real.pi := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        calc (θ₁ : ℂ) * Complex.I
            = (θ₂ : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = ((θ₂ : ℂ) + 2 * (k : ℂ) * Real.pi) * Complex.I := by ring
      exact_mod_cast hk1
    have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hk_lt : (k : ℝ) < 1 := by nlinarith [h₁.2, h₂.1]
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith [h₁.1, h₂.2]
    have hk_le : k ≤ 0 := by
      by_contra! hgt; have h1_le : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      linarith
    have hk_ge : 0 ≤ k := by
      by_contra! hlt; have hk_m1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, mul_zero, zero_mul, add_zero] at hk_real
    exact hk_real
  have himg : ((fun θ : ℝ ↦ phaseRotate θ m) '' Set.Ico 0 (2 * Real.pi)).Infinite :=
    (Set.Ico_infinite (mul_pos two_pos Real.pi_pos)).image hinj
  refine himg.mono ?_
  rintro w ⟨θ, _, rfl⟩
  exact ⟨θ, rfl⟩

/-- If an optimal beamforming vector exists for either optimization problem, then every phase
rotation `phaseRotate θ mStar` is also optimal with identical objective value, yielding infinitely
many optimal beamforming vectors. -/
theorem infinite_optimal_solutions_of_exists {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (S : ℕ) (Ptx σSq mseBar : ℝ) :
    (∀ (mStar : EuclideanSpace ℂ (Fin N)) (selStar : Finset (Fin K)),
      IsMseMinOptimal h S Ptx mStar selStar →
      (∀ θ : ℝ, IsMseMinOptimal h S Ptx (phaseRotate θ mStar) selStar ∧
        ∀ hne : selStar.Nonempty,
          maxMinGainObj h Ptx (phaseRotate θ mStar) selStar hne =
            maxMinGainObj h Ptx mStar selStar hne) ∧
      {w : EuclideanSpace ℂ (Fin N) | ∃ θ : ℝ, w = phaseRotate θ mStar}.Infinite) ∧
    (∀ (mStar : EuclideanSpace ℂ (Fin N)) (selStar : Finset (Fin K)),
      IsDeviceMaxOptimal h Ptx σSq mseBar mStar selStar →
      (∀ θ : ℝ, IsDeviceMaxOptimal h Ptx σSq mseBar (phaseRotate θ mStar) selStar) ∧
      {w : EuclideanSpace ℂ (Fin N) | ∃ θ : ℝ, w = phaseRotate θ mStar}.Infinite) := by
  refine ⟨?_, ?_⟩
  · rintro mStar selStar ⟨⟨hm, hcard⟩, hopt⟩
    refine ⟨fun θ ↦ ⟨⟨⟨by rw [phaseRotate_norm, hm], hcard⟩,
      fun m' sel' hm' hcard' hne hne' ↦ ?_⟩,
      fun hne ↦ (phaseInvariance_problems h S Ptx σSq mseBar mStar selStar θ).2.1 hne⟩,
      phaseRotate_set_infinite hm⟩
    rw [(phaseInvariance_problems h S Ptx σSq mseBar mStar selStar θ).2.1 hne]
    exact hopt m' sel' hm' hcard' hne hne'
  · rintro mStar selStar ⟨hfeas, hopt⟩
    refine ⟨fun θ ↦ ⟨(phaseInvariance_problems h S Ptx σSq mseBar mStar selStar θ).2.2.2.mpr hfeas,
      hopt⟩, phaseRotate_set_infinite hfeas.1⟩

/-! ### Section 5: Fixed-Beamformer Optimal Device Subset Selection -/

/-- Extended-nonnegative inverse weighted channel power $(P \|\mathbf{m}^{\mathrm{H}}
\mathbf{h}_k\|^2)^{-1} \in [0, \infty]$. -/
def invChannelPowerENNReal {N : ℕ} (Ptx : ℝ) (m h : EuclideanSpace ℂ (Fin N)) : ℝ≥0∞ :=
  (ENNReal.ofReal (Ptx * channelPower m h))⁻¹

/-- Real-valued inverse weighted channel power $(P \|\mathbf{m}^{\mathrm{H}}
\mathbf{h}_k\|^2)^{-1}$. -/
def invChannelPower {N : ℕ} (Ptx : ℝ) (m h : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (Ptx * channelPower m h)⁻¹

theorem invChannelPowerENNReal_eq_top_iff {N : ℕ} {Ptx : ℝ} (hPtx : 0 < Ptx)
    (m h : EuclideanSpace ℂ (Fin N)) :
    invChannelPowerENNReal Ptx m h = ⊤ ↔ inner ℂ m h = 0 := by
  rw [invChannelPowerENNReal, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero]
  constructor
  · intro hle
    have hnonneg : 0 ≤ Ptx * channelPower m h :=
      mul_nonneg (le_of_lt hPtx) (channelPower_nonneg m h)
    have hzero : Ptx * channelPower m h = 0 := le_antisymm hle hnonneg
    rcases mul_eq_zero.mp hzero with hP0 | hcp0
    · exact False.elim (ne_of_gt hPtx hP0)
    · rw [channelPower_def, sq_eq_zero_iff, norm_eq_zero] at hcp0; exact hcp0
  · intro h0
    have hcp0 : channelPower m h = 0 := by
      rw [channelPower_def, h0, norm_zero, zero_pow two_ne_zero]
    rw [hcp0, mul_zero]

theorem invChannelPowerENNReal_eq_ofReal {N : ℕ} {Ptx : ℝ} (hPtx : 0 < Ptx)
    {m h : EuclideanSpace ℂ (Fin N)} (hmh : inner ℂ m h ≠ 0) :
    invChannelPowerENNReal Ptx m h = ENNReal.ofReal (invChannelPower Ptx m h) := by
  have hpos : 0 < Ptx * channelPower m h := mul_pos hPtx ((channelPower_pos_iff m h).mpr hmh)
  rw [invChannelPowerENNReal, invChannelPower, ENNReal.ofReal_inv_of_pos hpos]

private lemma orderStatistic_comp_of_antitoneOn {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n : ℕ} {s : Set α} (f : α → β) (hf : AntitoneOn f s) {x : Fin n → α}
    (hx : ∀ i, x i ∈ s) (k : Fin n) :
    TauCeti.orderStatistic k (f ∘ x) =
      f (TauCeti.orderStatistic ⟨n - 1 - k.1, by omega⟩ x) := by
  have hrev_inv : ∀ i : Fin n, n - 1 - (n - 1 - i.1) = i.1 := by
    intro i; have hi : i.1 < n := i.2; omega
  let rev : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
      invFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
      left_inv := fun i ↦ Fin.ext (hrev_inv i)
      right_inv := fun i ↦ Fin.ext (hrev_inv i) }
  have hmono : Monotone ((f ∘ x) ∘ (Tuple.sort x * rev)) := by
    intro i j hij
    have hrev : rev j ≤ rev i := Fin.le_def.mpr (by dsimp [rev]; omega)
    exact hf (hx _) (hx _) (Tuple.monotone_sort x hrev)
  have huniq := congrFun (Tuple.unique_monotone (Tuple.monotone_sort (f ∘ x)) hmono) k
  rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
  exact huniq

private lemma orderStatistic_comp_antitone_S {α β : Type*} [LinearOrder α] [LinearOrder β]
    {K S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) {s : Set α} (f : α → β) (hf : AntitoneOn f s)
    {x : Fin K → α} (hx : ∀ i, x i ∈ s) :
    TauCeti.orderStatistic ⟨S - 1, by omega⟩ (f ∘ x) =
      f (TauCeti.orderStatistic ⟨K - S, by omega⟩ x) := by
  have hcomp := orderStatistic_comp_of_antitoneOn f hf hx ⟨S - 1, by omega⟩
  have hidx_val : K - 1 - (S - 1) = K - S := by omega
  have hidx : (⟨K - 1 - (S - 1), by omega⟩ : Fin K) = ⟨K - S, by omega⟩ := Fin.ext hidx_val
  rwa [hidx] at hcomp

/-- For fixed beamforming vector `m` and subset size `1 ≤ S ≤ K`, the $S$-th largest weighted
channel gain $\min_{k \in \mathcal{S}^*(m)} P \|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|^2$. -/
def beamformingMaxMinGain {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N)) (S : ℕ) : ℝ :=
  if hS : 1 ≤ S ∧ S ≤ K then
    TauCeti.orderStatistic ⟨K - S, by omega⟩ (fun k ↦ Ptx * channelPower m (h k))
  else 0

theorem beamformingMaxMinGain_eq_orderStatistic {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N))
    {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    beamformingMaxMinGain h Ptx m S =
      TauCeti.orderStatistic ⟨K - S, by omega⟩ (fun k ↦ Ptx * channelPower m (h k)) := by
  rw [beamformingMaxMinGain]
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond ⟨hS1, hSK⟩)

/-- Equivalent expression for `beamformingMaxMinGain` via the $(S - 1)$-th order statistic of
negated weighted channel gains. -/
theorem beamformingMaxMinGain_eq_neg_orderStatistic {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N))
    {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    beamformingMaxMinGain h Ptx m S =
      - TauCeti.orderStatistic ⟨S - 1, by omega⟩ (fun k ↦ -(Ptx * channelPower m (h k))) := by
  rw [beamformingMaxMinGain_eq_orderStatistic h Ptx m hS1 hSK]
  have hanti : AntitoneOn (fun t : ℝ ↦ -t) Set.univ := fun _ _ _ _ hle ↦ neg_le_neg hle
  have hcomp := orderStatistic_comp_antitone_S hS1 hSK (fun t : ℝ ↦ -t) hanti
    (x := fun k ↦ Ptx * channelPower m (h k)) (fun _ ↦ Set.mem_univ _)
  change TauCeti.orderStatistic ⟨K - S, by omega⟩ (fun k ↦ Ptx * channelPower m (h k)) =
    - TauCeti.orderStatistic ⟨S - 1, by omega⟩
        ((fun t : ℝ ↦ -t) ∘ (fun k ↦ Ptx * channelPower m (h k)))
  rw [hcomp, neg_neg]

private lemma continuous_inf_fun {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (f ⊓ g) := hf.inf hg

private lemma continuous_sup_fun {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (f ⊔ g) := hf.sup hg

private lemma continuous_orderStatistic_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    (idx : Fin n) (f : Fin n → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ TauCeti.orderStatistic idx (fun i ↦ f i x)) := by
  let p : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard ((idx : ℕ) + 1)
  have hcard_le : (idx : ℕ) + 1 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact idx.2
  have hp : p.Nonempty := Finset.powersetCard_nonempty.mpr hcard_le
  have hpa : p.attach.Nonempty := Finset.attach_nonempty_iff.mpr hp
  have hs : ∀ s : p, s.1.Nonempty := fun s ↦ Finset.card_pos.mp (by
    rw [(Finset.mem_powersetCard.mp s.2).2]; omega)
  have hrepr : (fun x ↦ TauCeti.orderStatistic idx (fun i ↦ f i x)) =
      p.attach.inf' hpa fun s ↦ s.1.sup' (hs s) f := by
    ext x
    simp only [Finset.inf'_apply, Finset.sup'_apply]
    refine eq_of_forall_ge_iff fun t ↦ ?_
    rw [TauCeti.orderStatistic_le_iff, Nat.lt_iff_add_one_le]
    simp only [Finset.inf'_le_iff, Finset.sup'_le_iff]
    constructor
    · intro h
      obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq h
      have hsp : s ∈ p := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      exact ⟨⟨s, hsp⟩, Finset.mem_attach p ⟨s, hsp⟩, fun i hi ↦ (Finset.mem_filter.mp (hsub hi)).2⟩
    · rintro ⟨s, -, hsle⟩
      rw [← (Finset.mem_powersetCard.mp s.2).2]
      exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsle i hi⟩
  rw [hrepr]
  refine Finset.inf'_induction hpa (fun s ↦ s.1.sup' (hs s) f) (p := Continuous)
    (fun _ hf₁ _ hf₂ ↦ continuous_inf_fun hf₁ hf₂) ?_
  intro s _
  exact Finset.sup'_induction (hs s) f (p := Continuous)
    (fun _ hf₁ _ hf₂ ↦ continuous_sup_fun hf₁ hf₂) fun i _ ↦ hf i

/-- Continuity of the fixed-beamformer max-min weighted channel gain with respect to `m`. -/
theorem continuous_beamformingMaxMinGain {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ) (S : ℕ) :
    Continuous (fun m ↦ beamformingMaxMinGain h Ptx m S) := by
  by_cases hS : 1 ≤ S ∧ S ≤ K
  · simp_rw [beamformingMaxMinGain_eq_orderStatistic h Ptx _ hS.1 hS.2]
    refine continuous_orderStatistic_comp ⟨K - S, by omega⟩ _ fun k ↦ ?_
    exact continuous_const.mul
      (((continuous_id (X := EuclideanSpace ℂ (Fin N))).inner continuous_const).norm.pow 2)
  · have hzero : (fun m ↦ beamformingMaxMinGain h Ptx m S) = fun _ ↦ 0 := by
      ext m; rw [beamformingMaxMinGain]; split_ifs; rfl
    rw [hzero]; exact continuous_const

/-- Top-`S` device subset for a fixed beamforming vector `m`, formed by taking the `S` largest
sorted positions of $P \|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|^2$. -/
def topGainSubset {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N)) (S : ℕ) : Finset (Fin K) :=
  let g : Fin K → ℝ := fun k ↦ Ptx * channelPower m (h k)
  (Finset.univ.filter (fun i : Fin K ↦ K - S ≤ i.1)).image (Tuple.sort g)

theorem topGainSubset_card {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N)) {S : ℕ} (hSK : S ≤ K) :
    (topGainSubset h Ptx m S).card = S := by
  dsimp only [topGainSubset]
  rw [Finset.card_image_of_injective _ (Tuple.sort _).injective]
  have hbij : (Finset.univ.filter (fun i : Fin K ↦ K - S ≤ i.1)).card =
      (Finset.Ico (K - S) K).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_Ico.mpr ⟨hi.2, i.2⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro a ha; rw [Finset.mem_Ico] at ha
      exact ⟨⟨a, ha.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1⟩, rfl⟩
  rw [hbij, Nat.card_Ico]
  omega

theorem topGainSubset_nonempty {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N)) {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    (topGainSubset h Ptx m S).Nonempty :=
  Finset.card_pos.mp (by rw [topGainSubset_card h Ptx m hSK]; omega)

/-- The top-`S` channel-gain subset achieves the worst-case gain `beamformingMaxMinGain`. -/
theorem topGainSubset_inf_eq {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N)) {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    (topGainSubset h Ptx m S).inf' (topGainSubset_nonempty h Ptx m hS1 hSK)
        (fun k ↦ Ptx * channelPower m (h k)) =
      beamformingMaxMinGain h Ptx m S := by
  let g : Fin K → ℝ := fun k ↦ Ptx * channelPower m (h k)
  let idx₀ : Fin K := ⟨K - S, by omega⟩
  have hidx_mem : Tuple.sort g idx₀ ∈ topGainSubset h Ptx m S :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
  rw [beamformingMaxMinGain_eq_orderStatistic h Ptx m hS1 hSK, TauCeti.orderStatistic_def]
  refine le_antisymm (Finset.inf'_le g hidx_mem) ?_
  refine Finset.le_inf' (topGainSubset_nonempty h Ptx m hS1 hSK) g fun k hk ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
  exact Tuple.monotone_sort g (Fin.le_def.mpr (Finset.mem_filter.mp hi).2)

/-- Every device outside `topGainSubset` has weighted channel gain at most
`beamformingMaxMinGain`. -/
theorem not_mem_topGainSubset_le {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N)) {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {k : Fin K} (hk : k ∉ topGainSubset h Ptx m S) :
    Ptx * channelPower m (h k) ≤ beamformingMaxMinGain h Ptx m S := by
  let g : Fin K → ℝ := fun j ↦ Ptx * channelPower m (h j)
  let idx₀ : Fin K := ⟨K - S, by omega⟩
  obtain ⟨i, rfl⟩ := (Tuple.sort g).surjective k
  have hi_not : ¬ (K - S ≤ i.1) := fun hle ↦
    hk (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
  have hi_le : i ≤ idx₀ := Fin.le_def.mpr (by dsimp [idx₀]; omega)
  rw [beamformingMaxMinGain_eq_orderStatistic h Ptx m hS1 hSK, TauCeti.orderStatistic_def]
  exact Tuple.monotone_sort g hi_le

/-- For any `S`-element device subset `sel`, its minimum weighted channel gain is at most
`beamformingMaxMinGain`. -/
theorem inf_le_beamformingMaxMinGain {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N)) {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K)
    (sel : Finset (Fin K)) (hne : sel.Nonempty) (hcard : sel.card = S) :
    sel.inf' hne (fun k ↦ Ptx * channelPower m (h k)) ≤ beamformingMaxMinGain h Ptx m S := by
  let g : Fin K → ℝ := fun k ↦ Ptx * channelPower m (h k)
  let t : ℝ := sel.inf' hne g
  rw [beamformingMaxMinGain_eq_orderStatistic h Ptx m hS1 hSK]
  by_contra! hlt
  rw [TauCeti.orderStatistic_lt_iff] at hlt
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin K ↦ g k < t)) sel := by
    rw [Finset.disjoint_left]
    intro k hk_filt hk_sel
    have hk_lt : g k < t := (Finset.mem_filter.mp hk_filt).2
    have hk_le : t ≤ g k := Finset.inf'_le g hk_sel
    linarith
  have hunion : (Finset.univ.filter (fun k : Fin K ↦ g k < t) ∪ sel).card ≤ K := by
    simpa [Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter (fun k : Fin K ↦ g k < t) ∪ sel)
  rw [Finset.card_union_of_disjoint hdisj, hcard] at hunion
  change K - S < (Finset.univ.filter (fun k : Fin K ↦ g k < t)).card at hlt
  omega

/-- For fixed `m`, `beamformingMaxMinGain` equals the maximum over all `S`-element subsets of
the minimum weighted channel gain, achieved by `topGainSubset`. -/
theorem beamformingMaxMinGain_eq_sup_inf {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N)) {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    let cand : Finset (Finset (Fin K)) := (Finset.univ : Finset (Fin K)).powersetCard S
    have hcand : cand.attach.Nonempty :=
      Finset.attach_nonempty_iff.mpr
        (Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ, Fintype.card_fin]; exact hSK))
    beamformingMaxMinGain h Ptx m S =
      cand.attach.sup' hcand (fun s ↦
        s.1.inf' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp s.2).2]; omega))
          (fun k ↦ Ptx * channelPower m (h k))) := by
  intro cand hcand
  let obj : cand → ℝ := fun s ↦
    s.1.inf' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp s.2).2]; omega))
      (fun k ↦ Ptx * channelPower m (h k))
  change beamformingMaxMinGain h Ptx m S = cand.attach.sup' hcand obj
  refine le_antisymm ?_ ?_
  · have hmem : topGainSubset h Ptx m S ∈ cand :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, topGainSubset_card h Ptx m hSK⟩
    have hle := Finset.le_sup' obj (Finset.mem_attach cand ⟨topGainSubset h Ptx m S, hmem⟩)
    dsimp only [obj] at hle
    rw [← topGainSubset_inf_eq h Ptx m hS1 hSK]
    exact hle
  · refine Finset.sup'_le hcand obj fun s _ ↦ ?_
    exact inf_le_beamformingMaxMinGain h Ptx m hS1 hSK s.1
      (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp s.2).2]; omega))
      (Finset.mem_powersetCard.mp s.2).2

/-- Extended-nonnegative $S$-th smallest inverse weighted channel power $Y_{S:K}$ for fixed `m`. -/
def beamformingMseENNReal {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N)) (S : ℕ) : ℝ≥0∞ :=
  if hS : 1 ≤ S ∧ S ≤ K then
    TauCeti.orderStatistic ⟨S - 1, by omega⟩ (fun k ↦ invChannelPowerENNReal Ptx m (h k))
  else 0

/-- Real-valued $S$-th smallest inverse weighted channel power $Y_{S:K}$ for fixed `m`. -/
def beamformingMseReal {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N)) (S : ℕ) : ℝ :=
  if hS : 1 ≤ S ∧ S ≤ K then
    TauCeti.orderStatistic ⟨S - 1, by omega⟩ (fun k ↦ invChannelPower Ptx m (h k))
  else 0

theorem beamformingMseENNReal_eq_orderStatistic {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N))
    {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    beamformingMseENNReal h Ptx m S =
      TauCeti.orderStatistic ⟨S - 1, by omega⟩ (fun k ↦ invChannelPowerENNReal Ptx m (h k)) := by
  rw [beamformingMseENNReal]
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond ⟨hS1, hSK⟩)

theorem beamformingMseReal_eq_orderStatistic {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ) (m : EuclideanSpace ℂ (Fin N))
    {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    beamformingMseReal h Ptx m S =
      TauCeti.orderStatistic ⟨S - 1, by omega⟩ (fun k ↦ invChannelPower Ptx m (h k)) := by
  rw [beamformingMseReal]
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond ⟨hS1, hSK⟩)

/-- Unconditional extended-nonnegative duality $Y_{S:K} = (\mathrm{beamformingMaxMinGain})^{-1}$
in $\mathbb{R}_{\ge 0}^\infty$ for `0 ≤ Ptx`. -/
theorem beamformingMseENNReal_eq_inv_gain {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    (m : EuclideanSpace ℂ (Fin N)) {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    beamformingMseENNReal h Ptx m S = (ENNReal.ofReal (beamformingMaxMinGain h Ptx m S))⁻¹ := by
  rw [beamformingMseENNReal_eq_orderStatistic h Ptx m hS1 hSK,
    beamformingMaxMinGain_eq_orderStatistic h Ptx m hS1 hSK]
  let φ : ℝ → ℝ≥0∞ := fun t ↦ (ENNReal.ofReal t)⁻¹
  have hanti : AntitoneOn φ (Set.Ici 0) :=
    fun _ _ _ _ hxy ↦ ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hxy)
  have hnonneg : ∀ k : Fin K, Ptx * channelPower m (h k) ∈ Set.Ici 0 := fun k ↦
    mul_nonneg hPtx (channelPower_nonneg m (h k))
  exact orderStatistic_comp_antitone_S hS1 hSK φ hanti hnonneg

/-- Real-valued duality $Y_{S:K} = (\mathrm{beamformingMaxMinGain})^{-1}$ whenever `0 < Ptx` and
all devices have nonzero inner product $\mathbf{m}^{\mathrm{H}} \mathbf{h}_k \ne 0$. -/
theorem beamformingMseReal_eq_inv_gain {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 < Ptx)
    (m : EuclideanSpace ℂ (Fin N)) {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K)
    (hm : ∀ k : Fin K, inner ℂ m (h k) ≠ 0) :
    beamformingMseReal h Ptx m S = (beamformingMaxMinGain h Ptx m S)⁻¹ := by
  rw [beamformingMseReal_eq_orderStatistic h Ptx m hS1 hSK,
    beamformingMaxMinGain_eq_orderStatistic h Ptx m hS1 hSK]
  have hanti : AntitoneOn Inv.inv (Set.Ioi (0 : ℝ)) := fun _ hx _ _ hxy ↦ inv_anti₀ hx hxy
  have hpos : ∀ k : Fin K, Ptx * channelPower m (h k) ∈ Set.Ioi 0 := fun k ↦
    mul_pos hPtx ((channelPower_pos_iff m (h k)).mpr (hm k))
  exact orderStatistic_comp_antitone_S hS1 hSK Inv.inv hanti hpos

/-- Consistency between `beamformingMseENNReal` and `beamformingMseReal` when all channel inner
products are nonzero. -/
theorem beamformingMseENNReal_eq_ofReal {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 < Ptx)
    (m : EuclideanSpace ℂ (Fin N)) {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K)
    (hm : ∀ k : Fin K, inner ℂ m (h k) ≠ 0) :
    beamformingMseENNReal h Ptx m S = ENNReal.ofReal (beamformingMseReal h Ptx m S) := by
  rw [beamformingMseENNReal_eq_inv_gain h (le_of_lt hPtx) m hS1 hSK,
    beamformingMseReal_eq_inv_gain h hPtx m hS1 hSK hm]
  have hgain_pos : 0 < beamformingMaxMinGain h Ptx m S := by
    rw [← topGainSubset_inf_eq h Ptx m hS1 hSK, Finset.lt_inf'_iff]
    intro k _
    exact mul_pos hPtx ((channelPower_pos_iff m (h k)).mpr (hm k))
  rw [ENNReal.ofReal_inv_of_pos hgain_pos]

/-- Optimal device subset for fixed `m` under per-device MSE threshold $\overline{\mathrm{MSE}}$:
$\mathcal{S}(m) = \{k \in \mathcal{K} \mid \mathrm{MSE}_k(m) \le \overline{\mathrm{MSE}}\}$. -/
def selectedDeviceFinset {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N)) : Finset (Fin K) :=
  Finset.univ.filter (fun k ↦ deviceMseENNReal Ptx σSq m (h k) ≤ ENNReal.ofReal mseBar)

/-- Number of selected devices $\Lambda(m) = |\mathcal{S}(m)|$ for fixed `m`. -/
def selectedDeviceCount {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx σSq mseBar : ℝ) (m : EuclideanSpace ℂ (Fin N)) : ℕ :=
  (selectedDeviceFinset h Ptx σSq mseBar m).card

/-- For any unit-norm beamformer `m`, `selectedDeviceFinset` satisfies the MSE constraint. -/
theorem selectedDeviceFinset_isDeviceMaxFeasible {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx σSq mseBar : ℝ)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1) :
    IsDeviceMaxFeasible h Ptx σSq mseBar m (selectedDeviceFinset h Ptx σSq mseBar m) :=
  ⟨hm, fun _ hk ↦ (Finset.mem_filter.mp hk).2⟩

/-- Every feasible subset `sel` for `m` is contained in `selectedDeviceFinset`. -/
theorem subset_selectedDeviceFinset_of_isDeviceMaxFeasible {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx σSq mseBar : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K))
    (hfeas : IsDeviceMaxFeasible h Ptx σSq mseBar m sel) :
    sel ⊆ selectedDeviceFinset h Ptx σSq mseBar m :=
  fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfeas.2 k hk⟩

/-- For fixed unit-norm `m`, `selectedDeviceFinset` maximizes cardinality among all feasible
subsets for `m`. -/
theorem card_le_selectedDeviceCount {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx σSq mseBar : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) (sel : Finset (Fin K))
    (hfeas : IsDeviceMaxFeasible h Ptx σSq mseBar m sel) :
    sel.card ≤ selectedDeviceCount h Ptx σSq mseBar m :=
  Finset.card_le_card
    (subset_selectedDeviceFinset_of_isDeviceMaxFeasible h Ptx σSq mseBar m sel hfeas)

/-- Equivalent threshold characterization of `selectedDeviceFinset` via weighted channel gain:
$\mathcal{S}(m) = \{k \mid \frac{\sigma^2}{P\,\overline{\mathrm{MSE}}} \le
\|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|^2\}$. -/
theorem selectedDeviceFinset_eq_filter_channelPower {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx σSq mseBar : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1) (hPtx : 0 < Ptx) (hσ : 0 < σSq)
    (hmse : 0 < mseBar) :
    selectedDeviceFinset h Ptx σSq mseBar m =
      Finset.univ.filter (fun k ↦ σSq / (Ptx * mseBar) ≤ channelPower m (h k)) := by
  ext k
  simp only [selectedDeviceFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact deviceMseENNReal_le_iff_channelPower hm hPtx hσ hmse (h k)

@[simp]
theorem selectedDeviceCount_phaseRotate {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx σSq mseBar θ : ℝ)
    (m : EuclideanSpace ℂ (Fin N)) :
    selectedDeviceCount h Ptx σSq mseBar (phaseRotate θ m) =
      selectedDeviceCount h Ptx σSq mseBar m := by
  simp only [selectedDeviceCount, selectedDeviceFinset, phaseRotate_deviceMseENNReal]

/-- Duality between the two fixed-beamformer selection rules: at least `S` devices satisfy the MSE
threshold $\overline{\mathrm{MSE}}$ if and only if the $S$-th smallest inverse channel power
$Y_{S:K}$ is at most $\overline{\mathrm{MSE}} / \sigma^2$. -/
theorem le_selectedDeviceCount_iff_beamformingMse {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx σSq mseBar : ℝ}
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1) (hPtx : 0 < Ptx) (hσ : 0 < σSq)
    (hmse : 0 < mseBar) {S : ℕ} (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    S ≤ selectedDeviceCount h Ptx σSq mseBar m ↔
      beamformingMseENNReal h Ptx m S ≤ ENNReal.ofReal (mseBar / σSq) := by
  have hfilter : selectedDeviceFinset h Ptx σSq mseBar m =
      Finset.univ.filter (fun k ↦ invChannelPowerENNReal Ptx m (h k) ≤
        ENNReal.ofReal (mseBar / σSq)) := by
    rw [selectedDeviceFinset_eq_filter_channelPower h hm hPtx hσ hmse]
    refine Finset.filter_congr fun k _ ↦ ?_
    rw [invChannelPowerENNReal]
    have hthresh : 0 < mseBar / σSq := div_pos hmse hσ
    by_cases hmh : inner ℂ m (h k) = 0
    · have hcp0 : channelPower m (h k) = 0 := by
        rw [channelPower_def, hmh, norm_zero, zero_pow two_ne_zero]
      have hpos_left : 0 < σSq / (Ptx * mseBar) := div_pos hσ (mul_pos hPtx hmse)
      rw [hcp0, mul_zero, ENNReal.ofReal_zero, ENNReal.inv_zero]
      simp [not_le_of_gt hpos_left]
    · have hcp_pos : 0 < channelPower m (h k) := (channelPower_pos_iff m (h k)).mpr hmh
      have hgain_pos : 0 < Ptx * channelPower m (h k) := mul_pos hPtx hcp_pos
      rw [← ENNReal.ofReal_inv_of_pos hgain_pos,
        ENNReal.ofReal_le_ofReal_iff (le_of_lt hthresh),
        inv_le_iff_one_le_mul₀ hgain_pos]
      constructor
      · intro hle
        rw [div_le_iff₀ (mul_pos hPtx hmse)] at hle
        rw [div_mul_eq_mul_div, one_le_div hσ]; linarith
      · intro hle
        rw [div_mul_eq_mul_div, one_le_div hσ] at hle
        rw [div_le_iff₀ (mul_pos hPtx hmse)]; linarith
  rw [beamformingMseENNReal_eq_orderStatistic h Ptx m hS1 hSK, TauCeti.orderStatistic_le_iff]
  dsimp only
  rw [selectedDeviceCount, hfilter]
  omega

end Papers.arxiv_2403_18946

end
