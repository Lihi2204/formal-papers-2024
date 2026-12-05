module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Leandros
   Tassiulas, "Over-the-Air Federated Learning via Weighted Aggregation", arXiv:2409.07822 (v1),
   https://arxiv.org/abs/2409.07822. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_07822/README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2409_07822.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Basic.Real.Star
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-!
# Equalization MSE, Optimal Equalizer, and Woodbury Reduction

Formalization of Section III of *Over-the-Air Federated Learning via Weighted Aggregation*
(`arXiv:2409.07822v1`): unbiasedness (`serverEstimate_error_integral_eq_zero`), stochastic MSE
derivation (`mse_eq_mseQuadForm`, `mse_eq_mseQuadForm_of_jointIndep`,
`mse_eq_mseQuadForm_of_localModels`), Theorem 1 (`optEqualizer_isMin`, `optEqualizer_unique`),
Woodbury equivalence (`woodbury_channelMatrix_inv`, `mseQuadForm_optEqualizer_eq_optMSE`),
positivity of `mseMatrix`, and a `16`-point joint non-vacuity witness (`witness_mse_eq_optMSE`).

## Source correspondence

`arXiv_WAFeL.tex` (`arXiv:2409.07822v1`), Section III.B:
eqs. `\eqref{mse}`, Theorem 1, and eqs. `\eqref{mse_final}` (plus `mseMatrix` positivity).
This module uses only standard Lean axioms; see `Papers/arxiv_2409_07822/README.md`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix RealInnerProductSpace
namespace Papers.arxiv_2409_07822
public section

/-! ### Measurability of normalization maps and stochastic MSE derivation -/
section StochasticMSE

private theorem measurable_euclideanCoord {s : ℕ} (i : Fin s) :
    Measurable (fun x : EuclideanSpace ℝ (Fin s) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin s) i).continuous.measurable

/-- Measurability of `sampleMean` on `EuclideanSpace ℝ (Fin s)`. -/
theorem measurable_sampleMean {s : ℕ} :
    Measurable (sampleMean : EuclideanSpace ℝ (Fin s) → ℝ) := by
  rw [funext (sampleMean_def (s := s))]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_euclideanCoord i)

/-- Measurability of `sampleVar` on `EuclideanSpace ℝ (Fin s)`. -/
theorem measurable_sampleVar {s : ℕ} :
    Measurable (sampleVar : EuclideanSpace ℝ (Fin s) → ℝ) := by
  rw [funext (sampleVar_def (s := s))]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    ((measurable_euclideanCoord i).sub measurable_sampleMean).pow_const 2)

/-- Measurability of `sampleStd` on `EuclideanSpace ℝ (Fin s)`. -/
theorem measurable_sampleStd {s : ℕ} :
    Measurable (sampleStd : EuclideanSpace ℝ (Fin s) → ℝ) := by
  rw [funext (sampleStd_def (s := s))]; exact measurable_sampleVar.sqrt

/-- Measurability of `normalizeVec` on `EuclideanSpace ℝ (Fin s)`. -/
theorem measurable_normalizeVec {s : ℕ} :
    Measurable (normalizeVec : EuclideanSpace ℝ (Fin s) → EuclideanSpace ℝ (Fin s)) := by
  rw [funext (normalizeVec_def (s := s))]
  exact measurable_sampleStd.inv.smul
    (measurable_id.sub (measurable_sampleMean.smul measurable_const))

private theorem coord_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : ℕ}
    {f : Ω → EuclideanSpace ℝ (Fin s)} (hf : MemLp f 2 μ) (i : Fin s) :
    MemLp (fun ω ↦ f ω i) 2 μ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin s) i).comp_memLp' hf

private theorem coord_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s : ℕ} {f : Ω → EuclideanSpace ℝ (Fin s)} (hf : MemLp f 2 μ)
    (hmean : ∫ ω, f ω ∂μ = 0) (i : Fin s) : ∫ ω, f ω i ∂μ = 0 := by
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin s) i).integral_comp_comm
    (hf.integrable one_le_two)
  simp only [EuclideanSpace.coe_proj] at hc; rw [hc, hmean]; rfl

private theorem integral_eq_zero_of_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : ℕ}
    {f : Ω → EuclideanSpace ℝ (Fin s)} (hf : Integrable f μ)
    (hc : ∀ i : Fin s, ∫ ω, f ω i ∂μ = 0) : ∫ ω, f ω ∂μ = 0 := by
  ext i; have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin s) i).integral_comp_comm hf
  simp only [EuclideanSpace.coe_proj] at h; rw [← h, hc i]; rfl

private theorem inner_eq_sum_mul {s : ℕ} (x y : EuclideanSpace ℝ (Fin s)) :
    ⟪x, y⟫ = ∑ i : Fin s, x i * y i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem integrable_inner_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : ℕ}
    {f g : Ω → EuclideanSpace ℝ (Fin s)} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ := by
  simp_rw [inner_eq_sum_mul]
  exact integrable_finsetSum _ fun i _ ↦ (coord_memLp hf i).integrable_mul (coord_memLp hg i)

private theorem integral_inner_eq_zero_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s : ℕ} {f g : Ω → EuclideanSpace ℝ (Fin s)} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hmean_f : ∫ ω, f ω ∂μ = 0) (hmean_g : ∫ ω, g ω ∂μ = 0)
    (hindep : IndepFun f g μ) : ∫ ω, ⟪f ω, g ω⟫ ∂μ = 0 := by
  simp_rw [inner_eq_sum_mul]
  rw [integral_finsetSum Finset.univ (f := fun i ω ↦ f ω i * g ω i) fun i _ ↦
    (coord_memLp hf i).integrable_mul (coord_memLp hg i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : IndepFun (fun ω ↦ f ω i) (fun ω ↦ g ω i) μ :=
    hindep.comp (measurable_euclideanCoord i) (measurable_euclideanCoord i)
  rw [hi.integral_fun_mul_eq_mul_integral (coord_memLp hf i).aestronglyMeasurable
      (coord_memLp hg i).aestronglyMeasurable,
    coord_integral_eq_zero hf hmean_f i, coord_integral_eq_zero hg hmean_g i, mul_zero]

private theorem complexPart_measurable {s : ℕ} (v : (Fin s → ℂ) → EuclideanSpace ℝ (Fin s))
    (p : ℂ → ℝ) (hv : ∀ w, v w = WithLp.toLp 2 (fun i ↦ p (w i))) (hp : Continuous p) :
    Measurable v := by
  rw [funext hv]
  exact (WithLp.measurable_toLp (p := 2) (X := Fin s → ℝ)).comp
    (measurable_pi_iff.mpr fun i ↦ hp.measurable.comp (measurable_pi_apply i))

private theorem complexPart_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : ℕ}
    (v : (Fin s → ℂ) → EuclideanSpace ℝ (Fin s)) (p : ℂ → ℝ)
    (hv : ∀ w, v w = WithLp.toLp 2 (fun i ↦ p (w i))) {z : Ω → Fin s → ℂ}
    (hz : ∀ i, MemLp (fun ω ↦ p (z ω i)) 2 μ) : MemLp (fun ω ↦ v (z ω)) 2 μ := by
  simp_rw [hv]
  refine (memLp_two_iff_integrable_sq_norm ((WithLp.measurable_toLp (p := 2)
    (X := Fin s → ℝ)).comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦
      (hz i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable).mpr ?_
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact integrable_finsetSum _ fun i _ ↦ (hz i).integrable_sq

private theorem noise_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s : ℕ} (P : ℝ) (b : Fin 2 → ℝ) {z : Ω → Fin s → ℂ}
    (hz_re_mem : ∀ i, MemLp (fun ω ↦ (z ω i).re) 2 μ)
    (hz_im_mem : ∀ i, MemLp (fun ω ↦ (z ω i).im) 2 μ)
    (hz_re_mean : ∀ i, ∫ ω, (z ω i).re ∂μ = 0) (hz_im_mean : ∀ i, ∫ ω, (z ω i).im ∂μ = 0) :
    ∫ ω, (Real.sqrt P)⁻¹ • (b 0 • complexReVec (z ω) + b 1 • complexImVec (z ω)) ∂μ = 0 := by
  have hre := (complexPart_memLp _ _ complexReVec_def hz_re_mem).integrable one_le_two
  have him := (complexPart_memLp _ _ complexImVec_def hz_im_mem).integrable one_le_two
  have hre0 : ∫ ω, complexReVec (z ω) ∂μ = 0 :=
    integral_eq_zero_of_coord hre fun i ↦ by simp_rw [complexReVec_apply]; exact hz_re_mean i
  have him0 : ∫ ω, complexImVec (z ω) ∂μ = 0 :=
    integral_eq_zero_of_coord him fun i ↦ by simp_rw [complexImVec_apply]; exact hz_im_mean i
  rw [integral_smul, integral_add (f := fun ω ↦ b 0 • complexReVec (z ω))
      (g := fun ω ↦ b 1 • complexImVec (z ω)) (hre.smul (b 0)) (him.smul (b 1)),
    integral_smul, integral_smul, hre0, him0, smul_zero, smul_zero, add_zero, smul_zero]

private theorem norm_sq_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : ℕ}
    {v : Ω → EuclideanSpace ℝ (Fin s)} {f : Ω → Fin s → ℝ} {c : ℝ}
    (hv : ∀ ω i, v ω i = f ω i) (hf : ∀ i, MemLp (fun ω ↦ f ω i) 2 μ)
    (hsq : ∀ i, ∫ ω, f ω i ^ 2 ∂μ = c) : ∫ ω, ‖v ω‖ ^ 2 ∂μ = (s : ℝ) * c := by
  simp_rw [EuclideanSpace.real_norm_sq_eq, hv]
  rw [integral_finsetSum Finset.univ (f := fun i ω ↦ f ω i ^ 2) fun i _ ↦ (hf i).integrable_sq]
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem estimation_error_eq {K s : ℕ} {P : ℝ} (hP : 0 < P) (h : Fin K → ℂ)
    (α : Fin K → ℝ) (b : Fin 2 → ℝ) (σ μVec : Fin K → ℝ)
    (wBar : Fin K → EuclideanSpace ℝ (Fin s)) (z : Fin s → ℂ) :
    serverEstimate P b α μVec (rxComplexSignal P h wBar z) -
        ∑ k : Fin K, α k • (μVec k • onesVec s + σ k • wBar k) =
      (∑ k : Fin K, (((channelMatrix h)ᵀ *ᵥ b) k - α k * σ k) • wBar k) +
        (Real.sqrt P)⁻¹ • (b 0 • complexReVec z + b 1 • complexImVec z) := by
  rw [serverEstimate_rxComplexSignal hP, show ∑ k : Fin K, α k • (μVec k • onesVec s +
      σ k • wBar k) = (α ⬝ᵥ μVec) • onesVec s + ∑ k : Fin K, (α k * σ k) • wBar k by
    simp only [smul_add, smul_smul, Finset.sum_add_distrib]
    congr 1; rw [dotProduct, Finset.sum_smul]]
  simp only [sub_smul, Finset.sum_sub_distrib]; abel

/-- Unbiasedness of the mean-corrected server estimator when the normalized transmit vectors and
AWGN entries have zero expectation. -/
theorem serverEstimate_error_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K s : ℕ} {P : ℝ} (hP : 0 < P) (h : Fin K → ℂ) (α : Fin K → ℝ)
    (b : Fin 2 → ℝ) (σ : Fin K → ℝ) (μVec : Fin K → Ω → ℝ)
    (wBar : Fin K → Ω → EuclideanSpace ℝ (Fin s)) (z : Ω → Fin s → ℂ)
    (hwBar_mem : ∀ k, MemLp (wBar k) 2 μ) (hwBar_mean : ∀ k, ∫ ω, wBar k ω ∂μ = 0)
    (hz_re_mem : ∀ i, MemLp (fun ω ↦ (z ω i).re) 2 μ)
    (hz_im_mem : ∀ i, MemLp (fun ω ↦ (z ω i).im) 2 μ)
    (hz_re_mean : ∀ i, ∫ ω, (z ω i).re ∂μ = 0) (hz_im_mean : ∀ i, ∫ ω, (z ω i).im ∂μ = 0) :
    ∫ ω, (serverEstimate P b α (fun k ↦ μVec k ω)
        (rxComplexSignal P h (fun k ↦ wBar k ω) (z ω)) -
        ∑ k : Fin K, α k • (μVec k ω • onesVec s + σ k • wBar k ω)) ∂μ = 0 := by
  let v : Fin K → ℝ := fun k ↦ ((channelMatrix h)ᵀ *ᵥ b) k - α k * σ k
  let S : Ω → EuclideanSpace ℝ (Fin s) := fun ω ↦ ∑ k : Fin K, v k • wBar k ω
  let N : Ω → EuclideanSpace ℝ (Fin s) := fun ω ↦
    (Real.sqrt P)⁻¹ • (b 0 • complexReVec (z ω) + b 1 • complexImVec (z ω))
  have herr : ∀ ω, _ = S ω + N ω :=
    fun ω ↦ estimation_error_eq hP h α b σ (fun k ↦ μVec k ω) (fun k ↦ wBar k ω) (z ω)
  have hS_int : Integrable S μ := integrable_finsetSum _ fun k _ ↦
    ((hwBar_mem k).const_smul (v k)).integrable one_le_two
  have hN_int : Integrable N μ :=
    ((((complexPart_memLp _ _ complexReVec_def hz_re_mem).const_smul (b 0)).add
      ((complexPart_memLp _ _ complexImVec_def hz_im_mem).const_smul (b 1))).const_smul
        (Real.sqrt P)⁻¹).integrable one_le_two
  simp_rw [herr]; rw [integral_add (f := S) (g := N) hS_int hN_int,
    show ∫ ω, S ω ∂μ = 0 by
      rw [integral_finsetSum Finset.univ (f := fun k ω ↦ v k • wBar k ω) fun k _ ↦
        ((hwBar_mem k).const_smul (v k)).integrable one_le_two]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_smul, hwBar_mean k, smul_zero],
    noise_integral_eq_zero P b hz_re_mem hz_im_mem hz_re_mean hz_im_mean, zero_add]

/-- Stochastic MSE derivation: under pairwise independence of normalized device vectors `wBar k`,
independence of each `wBar k` from the AWGN `z`, zero means, squared norm `s`, and AWGN entry
variance `σz ^ 2`, the expected squared estimation error equals `mseQuadForm s (P / σz ^ 2)`. -/
theorem mse_eq_mseQuadForm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K s : ℕ} {P σz : ℝ} (hP : 0 < P) (hσz : 0 < σz) (h : Fin K → ℂ)
    (α : Fin K → ℝ) (b : Fin 2 → ℝ) (σ : Fin K → ℝ) (μVec : Fin K → Ω → ℝ)
    (wBar : Fin K → Ω → EuclideanSpace ℝ (Fin s)) (z : Ω → Fin s → ℂ)
    (hwBar_mem : ∀ k, MemLp (wBar k) 2 μ) (hwBar_norm : ∀ k ω, ‖wBar k ω‖ ^ 2 = (s : ℝ))
    (hwBar_mean : ∀ k, ∫ ω, wBar k ω ∂μ = 0)
    (hwBar_indep : Pairwise (fun j k ↦ IndepFun (wBar j) (wBar k) μ))
    (hz_indep : ∀ k, IndepFun (wBar k) z μ) (hz_re_mem : ∀ i, MemLp (fun ω ↦ (z ω i).re) 2 μ)
    (hz_im_mem : ∀ i, MemLp (fun ω ↦ (z ω i).im) 2 μ)
    (hz_re_mean : ∀ i, ∫ ω, (z ω i).re ∂μ = 0) (hz_im_mean : ∀ i, ∫ ω, (z ω i).im ∂μ = 0)
    (hz_re_sq : ∀ i, ∫ ω, (z ω i).re ^ 2 ∂μ = σz ^ 2)
    (hz_im_sq : ∀ i, ∫ ω, (z ω i).im ^ 2 ∂μ = σz ^ 2)
    (hz_re_im : ∀ i, ∫ ω, (z ω i).re * (z ω i).im ∂μ = 0) :
    ∫ ω, ‖serverEstimate P b α (fun k ↦ μVec k ω)
        (rxComplexSignal P h (fun k ↦ wBar k ω) (z ω)) -
        ∑ k : Fin K, α k • (μVec k ω • onesVec s + σ k • wBar k ω)‖ ^ 2 ∂μ =
      mseQuadForm s (P / σz ^ 2) h σ α b := by
  let v : Fin K → ℝ := fun k ↦ ((channelMatrix h)ᵀ *ᵥ b) k - α k * σ k
  let S : Ω → EuclideanSpace ℝ (Fin s) := fun ω ↦ ∑ k : Fin K, v k • wBar k ω
  let N : Ω → EuclideanSpace ℝ (Fin s) := fun ω ↦
    (Real.sqrt P)⁻¹ • (b 0 • complexReVec (z ω) + b 1 • complexImVec (z ω))
  have herr : ∀ ω, _ = S ω + N ω :=
    fun ω ↦ estimation_error_eq hP h α b σ (fun k ↦ μVec k ω) (fun k ↦ wBar k ω) (z ω)
  simp_rw [herr, norm_add_sq_real]
  have hS_mem : MemLp S 2 μ := memLp_finsetSum _ fun k _ ↦ (hwBar_mem k).const_smul (v k)
  have hre_mem := complexPart_memLp complexReVec Complex.re complexReVec_def hz_re_mem
  have him_mem := complexPart_memLp complexImVec Complex.im complexImVec_def hz_im_mem
  have hN_mem : MemLp N 2 μ :=
    ((hre_mem.const_smul (b 0)).add (him_mem.const_smul (b 1))).const_smul (Real.sqrt P)⁻¹
  have hS_sq := (memLp_two_iff_integrable_sq_norm hS_mem.aestronglyMeasurable).mp hS_mem
  have hN_sq := (memLp_two_iff_integrable_sq_norm hN_mem.aestronglyMeasurable).mp hN_mem
  have hSN_int := (integrable_inner_of_memLp hS_mem hN_mem).const_mul 2
  rw [integral_add (f := fun ω ↦ ‖S ω‖ ^ 2 + 2 * ⟪S ω, N ω⟫) (g := fun ω ↦ ‖N ω‖ ^ 2)
      (hS_sq.add hSN_int) hN_sq,
    integral_add (f := fun ω ↦ ‖S ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪S ω, N ω⟫) hS_sq hSN_int]
  have hw_inner : ∀ j k : Fin K,
      ∫ ω, ⟪wBar j ω, wBar k ω⟫ ∂μ = if j = k then (s : ℝ) else 0 := fun j k ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [hwBar_norm]
    · simp only [hjk, ↓reduceIte]; exact integral_inner_eq_zero_of_indep
        (hwBar_mem j) (hwBar_mem k) (hwBar_mean j) (hwBar_mean k) (hwBar_indep hjk)
  have hS_int_val : ∫ ω, ‖S ω‖ ^ 2 ∂μ = (s : ℝ) * ∑ k : Fin K, v k ^ 2 := by
    have hint : ∀ j k, Integrable (fun ω ↦ v j * v k * ⟪wBar j ω, wBar k ω⟫) μ :=
      fun j k ↦ (integrable_inner_of_memLp (hwBar_mem j) (hwBar_mem k)).const_mul _
    simp_rw [← real_inner_self_eq_norm_sq, S, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, ← mul_assoc]
    rw [integral_finsetSum Finset.univ (f := fun j ω ↦ ∑ k, v j * v k * ⟪wBar j ω, wBar k ω⟫)
      fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint j k]
    trans ∑ j : Fin K, ∑ k : Fin K, v j * v k * ∫ ω, ⟪wBar j ω, wBar k ω⟫ ∂μ
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ (f := fun k ω ↦ v j * v k * ⟪wBar j ω, wBar k ω⟫)
        fun k _ ↦ hint j k]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    · simp only [hw_inner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← sq]; rw [← Finset.sum_mul, mul_comm]
  have hSN_val : ∫ ω, 2 * ⟪S ω, N ω⟫ ∂μ = 0 := by
    have hN0 := noise_integral_eq_zero P b hz_re_mem hz_im_mem hz_re_mean hz_im_mean
    have hN_meas : Measurable fun z' : Fin s → ℂ ↦
        (Real.sqrt P)⁻¹ • (b 0 • complexReVec z' + b 1 • complexImVec z') :=
      (((complexPart_measurable _ _ complexReVec_def Complex.continuous_re).const_smul
          (b 0)).add ((complexPart_measurable _ _ complexImVec_def
            Complex.continuous_im).const_smul (b 1))).const_smul (Real.sqrt P)⁻¹
    simp_rw [S, sum_inner, inner_smul_left, RCLike.conj_to_real]
    rw [integral_const_mul, integral_finsetSum Finset.univ (f := fun k ω ↦ v k * ⟪wBar k ω, N ω⟫)
        fun k _ ↦ (integrable_inner_of_memLp (hwBar_mem k) hN_mem).const_mul _,
      Finset.sum_eq_zero fun k _ ↦ by
        rw [integral_const_mul, integral_inner_eq_zero_of_indep (hwBar_mem k) hN_mem
          (hwBar_mean k) hN0 ((hz_indep k).comp measurable_id hN_meas), mul_zero],
      mul_zero]
  have hN_int_val : ∫ ω, ‖N ω‖ ^ 2 ∂μ = (s : ℝ) * ((P / σz ^ 2)⁻¹ * (b 0 ^ 2 + b 1 ^ 2)) := by
    let A := fun ω ↦ b 0 ^ 2 * ‖complexReVec (z ω)‖ ^ 2
    let B := fun ω ↦ 2 * b 0 * b 1 * ⟪complexReVec (z ω), complexImVec (z ω)⟫
    let C := fun ω ↦ b 1 ^ 2 * ‖complexImVec (z ω)‖ ^ 2
    have hA := ((memLp_two_iff_integrable_sq_norm hre_mem.aestronglyMeasurable).mp
      hre_mem).const_mul (b 0 ^ 2)
    have hB := (integrable_inner_of_memLp hre_mem him_mem).const_mul (2 * b 0 * b 1)
    have hC := ((memLp_two_iff_integrable_sq_norm him_mem.aestronglyMeasurable).mp
      him_mem).const_mul (b 1 ^ 2)
    have hcross : ∫ ω, ⟪complexReVec (z ω), complexImVec (z ω)⟫ ∂μ = 0 := by
      simp_rw [inner_eq_sum_mul, complexReVec_apply, complexImVec_apply]
      rw [integral_finsetSum Finset.univ (f := fun i ω ↦ (z ω i).re * (z ω i).im) fun i _ ↦
        (hz_re_mem i).integrable_mul (hz_im_mem i)]
      simp_rw [hz_re_im, Finset.sum_const_zero]
    simp_rw [show ∀ ω, ‖N ω‖ ^ 2 = P⁻¹ * (A ω + B ω + C ω) from fun ω ↦ by
      simp only [N, A, B, C, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        Real.sq_sqrt hP.le, norm_add_sq_real, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]; ring]
    rw [integral_const_mul, integral_add (f := fun ω ↦ A ω + B ω) (g := C) (hA.add hB) hC,
      integral_add (f := A) (g := B) hA hB, integral_const_mul, integral_const_mul,
      integral_const_mul, norm_sq_integral_eq (fun ω i ↦ complexReVec_apply (z ω) i) hz_re_mem
        hz_re_sq,
      norm_sq_integral_eq (fun ω i ↦ complexImVec_apply (z ω) i) hz_im_mem hz_im_sq, hcross]
    have hP0 := hP.ne'; have hσ0 := hσz.ne'; field_simp; ring
  rw [hS_int_val, hSN_val, hN_int_val, mseQuadForm_def]; simp only [v]; ring

/-- Stochastic MSE derivation under joint independence `IndepFun (fun ω k ↦ wBar k ω) z μ`. -/
theorem mse_eq_mseQuadForm_of_jointIndep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K s : ℕ} {P σz : ℝ} (hP : 0 < P) (hσz : 0 < σz) (h : Fin K → ℂ)
    (α : Fin K → ℝ) (b : Fin 2 → ℝ) (σ : Fin K → ℝ) (μVec : Fin K → Ω → ℝ)
    (wBar : Fin K → Ω → EuclideanSpace ℝ (Fin s)) (z : Ω → Fin s → ℂ)
    (hwBar_mem : ∀ k, MemLp (wBar k) 2 μ) (hwBar_norm : ∀ k ω, ‖wBar k ω‖ ^ 2 = (s : ℝ))
    (hwBar_mean : ∀ k, ∫ ω, wBar k ω ∂μ = 0)
    (hwBar_indep : Pairwise (fun j k ↦ IndepFun (wBar j) (wBar k) μ))
    (hz_indep : IndepFun (fun ω k ↦ wBar k ω) z μ)
    (hz_re_mem : ∀ i, MemLp (fun ω ↦ (z ω i).re) 2 μ)
    (hz_im_mem : ∀ i, MemLp (fun ω ↦ (z ω i).im) 2 μ)
    (hz_re_mean : ∀ i, ∫ ω, (z ω i).re ∂μ = 0) (hz_im_mean : ∀ i, ∫ ω, (z ω i).im ∂μ = 0)
    (hz_re_sq : ∀ i, ∫ ω, (z ω i).re ^ 2 ∂μ = σz ^ 2)
    (hz_im_sq : ∀ i, ∫ ω, (z ω i).im ^ 2 ∂μ = σz ^ 2)
    (hz_re_im : ∀ i, ∫ ω, (z ω i).re * (z ω i).im ∂μ = 0) :
    ∫ ω, ‖serverEstimate P b α (fun k ↦ μVec k ω)
        (rxComplexSignal P h (fun k ↦ wBar k ω) (z ω)) -
        ∑ k : Fin K, α k • (μVec k ω • onesVec s + σ k • wBar k ω)‖ ^ 2 ∂μ =
      mseQuadForm s (P / σz ^ 2) h σ α b :=
  mse_eq_mseQuadForm hP hσz h α b σ μVec wBar z hwBar_mem hwBar_norm hwBar_mean hwBar_indep
    (fun k ↦ hz_indep.comp (measurable_pi_apply k) measurable_id)
    hz_re_mem hz_im_mem hz_re_mean hz_im_mean hz_re_sq hz_im_sq hz_re_im

/-- Stochastic MSE derivation on local model vectors `w` normalized via `normalizeVec`. -/
theorem mse_eq_mseQuadForm_of_localModels {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K s : ℕ} {P σz : ℝ} (hP : 0 < P) (hσz : 0 < σz) (h : Fin K → ℂ)
    (α : Fin K → ℝ) (b : Fin 2 → ℝ) (σ : Fin K → ℝ)
    (w : Fin K → Ω → EuclideanSpace ℝ (Fin s)) (z : Ω → Fin s → ℂ)
    (hw_meas : ∀ k, AEMeasurable (w k) μ) (hw_var : ∀ k ω, 0 < sampleVar (w k ω))
    (hw_std : ∀ k ω, sampleStd (w k ω) = σ k)
    (hw_mean : ∀ k, ∫ ω, normalizeVec (w k ω) ∂μ = 0)
    (hw_indep : Pairwise (fun j k ↦
      IndepFun (fun ω ↦ normalizeVec (w j ω)) (fun ω ↦ normalizeVec (w k ω)) μ))
    (hz_indep : ∀ k, IndepFun (fun ω ↦ normalizeVec (w k ω)) z μ)
    (hz_re_mem : ∀ i, MemLp (fun ω ↦ (z ω i).re) 2 μ)
    (hz_im_mem : ∀ i, MemLp (fun ω ↦ (z ω i).im) 2 μ)
    (hz_re_mean : ∀ i, ∫ ω, (z ω i).re ∂μ = 0) (hz_im_mean : ∀ i, ∫ ω, (z ω i).im ∂μ = 0)
    (hz_re_sq : ∀ i, ∫ ω, (z ω i).re ^ 2 ∂μ = σz ^ 2)
    (hz_im_sq : ∀ i, ∫ ω, (z ω i).im ^ 2 ∂μ = σz ^ 2)
    (hz_re_im : ∀ i, ∫ ω, (z ω i).re * (z ω i).im ∂μ = 0) :
    ∫ ω, ‖serverEstimate P b α (fun k ↦ sampleMean (w k ω))
        (rxComplexSignal P h (fun k ↦ normalizeVec (w k ω)) (z ω)) -
        ∑ k : Fin K, α k • w k ω‖ ^ 2 ∂μ = mseQuadForm s (P / σz ^ 2) h σ α b := by
  let wBar : Fin K → Ω → EuclideanSpace ℝ (Fin s) := fun k ω ↦ normalizeVec (w k ω)
  have hwBar_mem : ∀ k, MemLp (wBar k) 2 μ := fun k ↦ (memLp_two_iff_integrable_sq_norm
    (measurable_normalizeVec.comp_aemeasurable (hw_meas k)).aestronglyMeasurable).mpr <| by
    simp_rw [show ∀ ω, ‖(normalizeVec ∘ w k) ω‖ ^ 2 = (s : ℝ) from
      fun ω ↦ norm_sq_normalizeVec_eq (hw_var k ω)]
    exact integrable_const (s : ℝ)
  have herr : ∀ ω, _ = serverEstimate P b α (fun k ↦ sampleMean (w k ω))
        (rxComplexSignal P h (fun k ↦ wBar k ω) (z ω)) -
        ∑ k : Fin K, α k • (sampleMean (w k ω) • onesVec s + σ k • wBar k ω) := fun ω ↦ by
    refine (serverEstimate_sub_weighted_sum hP h α b (fun k ↦ w k ω) (z ω)
      (fun k ↦ hw_var k ω)).trans ?_
    dsimp only; simp_rw [hw_std]
    exact (estimation_error_eq hP h α b σ (fun k ↦ sampleMean (w k ω))
      (fun k ↦ wBar k ω) (z ω)).symm
  simp_rw [herr]
  exact mse_eq_mseQuadForm hP hσz h α b σ (fun k ω ↦ sampleMean (w k ω)) wBar z
    hwBar_mem (fun k ω ↦ norm_sq_normalizeVec_eq (hw_var k ω)) hw_mean hw_indep hz_indep
    hz_re_mem hz_im_mem hz_re_mean hz_im_mean hz_re_sq hz_im_sq hz_re_im

end StochasticMSE

/-! ### Optimal equalization vector, Woodbury equivalence, and `mseMatrix` positivity -/

section OptimalEqualizer

/-- Positive definiteness of `SNR⁻¹ I_2 + H Hᵀ` whenever `0 < snr`. -/
theorem channelMatrix_gram_add_posDef {K : ℕ} {snr : ℝ} (hsnr : 0 < snr) (h : Fin K → ℂ) :
    (snr⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + channelMatrix h * (channelMatrix h)ᵀ).PosDef :=
  ((Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul (inv_pos.mpr hsnr)).add_posSemidef <| by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_self_mul_conjTranspose (channelMatrix h)

/-- Invertibility of `SNR⁻¹ I_2 + H Hᵀ` whenever `0 < snr`. -/
theorem channelMatrix_gram_add_isUnit {K : ℕ} {snr : ℝ} (hsnr : 0 < snr) (h : Fin K → ℂ) :
    IsUnit (snr⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + channelMatrix h * (channelMatrix h)ᵀ) :=
  (channelMatrix_gram_add_posDef hsnr h).isUnit

private theorem transpose_mulVec_dotProduct {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) : (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

private theorem mseQuadForm_eq_quadratic {K : ℕ} (s : ℕ) (snr : ℝ) (h : Fin K → ℂ)
    (σ α : Fin K → ℝ) (b : Fin 2 → ℝ) :
    mseQuadForm s snr h σ α b = (s : ℝ) * (b ⬝ᵥ ((snr⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        channelMatrix h * (channelMatrix h)ᵀ) *ᵥ b) -
      2 * (b ⬝ᵥ (channelMatrix h *ᵥ (fun k ↦ α k * σ k))) +
      (fun k ↦ α k * σ k) ⬝ᵥ (fun k ↦ α k * σ k)) := by
  let H := channelMatrix h; let u : Fin K → ℝ := fun k ↦ α k * σ k
  have h1 : (Hᵀ *ᵥ b) ⬝ᵥ (Hᵀ *ᵥ b) = b ⬝ᵥ ((H * Hᵀ) *ᵥ b) := by
    rw [transpose_mulVec_dotProduct, Matrix.mulVec_mulVec]
  have hnorm_u : ∑ k : Fin K, ((Hᵀ *ᵥ b) k - u k) ^ 2 =
      b ⬝ᵥ ((H * Hᵀ) *ᵥ b) - 2 * (b ⬝ᵥ (H *ᵥ u)) + u ⬝ᵥ u := by
    rw [show ∑ k : Fin K, ((Hᵀ *ᵥ b) k - u k) ^ 2 = (Hᵀ *ᵥ b - u) ⬝ᵥ (Hᵀ *ᵥ b - u) by
      simp [dotProduct, sq]]
    simp only [dotProduct_sub, sub_dotProduct, h1, transpose_mulVec_dotProduct,
      dotProduct_comm u (Hᵀ *ᵥ b)]; ring
  rw [mseQuadForm_def]; change (s : ℝ) * (_ + snr⁻¹ * (b 0 ^ 2 + b 1 ^ 2)) = _
  rw [hnorm_u, show b 0 ^ 2 + b 1 ^ 2 = b ⬝ᵥ b by simp [dotProduct, Fin.sum_univ_two, sq]]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]; congr 1; ring

private theorem gram_mulVec_optEqualizer {K : ℕ} {snr : ℝ} (hsnr : 0 < snr) (h : Fin K → ℂ)
    (σ α : Fin K → ℝ) :
    (snr⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + channelMatrix h * (channelMatrix h)ᵀ) *ᵥ
        optEqualizer snr h σ α = channelMatrix h *ᵥ (fun k ↦ α k * σ k) := by
  let _ := (channelMatrix_gram_add_isUnit hsnr h).invertible
  rw [optEqualizer_def, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

/-- Completing-the-square identity for `mseQuadForm` around `optEqualizer`. -/
theorem mseQuadForm_completing_square {K : ℕ} (s : ℕ) {snr : ℝ} (hsnr : 0 < snr)
    (h : Fin K → ℂ) (σ α : Fin K → ℝ) (b : Fin 2 → ℝ) :
    mseQuadForm s snr h σ α b = mseQuadForm s snr h σ α (optEqualizer snr h σ α) +
      (s : ℝ) * ((b - optEqualizer snr h σ α) ⬝ᵥ ((snr⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        channelMatrix h * (channelMatrix h)ᵀ) *ᵥ (b - optEqualizer snr h σ α))) := by
  let A := snr⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + channelMatrix h * (channelMatrix h)ᵀ
  let b₀ := optEqualizer snr h σ α; let u : Fin K → ℝ := fun k ↦ α k * σ k
  have hAsym : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (channelMatrix_gram_add_posDef hsnr h).isHermitian.eq
  have hAb₀ : A *ᵥ b₀ = channelMatrix h *ᵥ u := gram_mulVec_optEqualizer hsnr h σ α
  have hquad : (b - b₀) ⬝ᵥ (A *ᵥ (b - b₀)) =
      b ⬝ᵥ (A *ᵥ b) - 2 * (b ⬝ᵥ (channelMatrix h *ᵥ u)) + b₀ ⬝ᵥ (channelMatrix h *ᵥ u) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hAb₀]
    rw [show b₀ ⬝ᵥ (A *ᵥ b) = b ⬝ᵥ (channelMatrix h *ᵥ u) by
      rw [← transpose_mulVec_dotProduct, hAsym, hAb₀, dotProduct_comm]]; ring
  rw [mseQuadForm_eq_quadratic s snr h σ α b, mseQuadForm_eq_quadratic s snr h σ α b₀]
  change (s : ℝ) * (b ⬝ᵥ (A *ᵥ b) - 2 * _ + u ⬝ᵥ u) =
    (s : ℝ) * (b₀ ⬝ᵥ (A *ᵥ b₀) - 2 * _ + u ⬝ᵥ u) + (s : ℝ) * ((b - b₀) ⬝ᵥ (A *ᵥ (b - b₀)))
  rw [hAb₀, hquad]; ring

/-- **Theorem 1 (Global Optimality)**: `optEqualizer snr h σ α` globally minimizes
`mseQuadForm s snr h σ α` whenever `0 < snr`. -/
theorem optEqualizer_isMin {K : ℕ} (s : ℕ) {snr : ℝ} (hsnr : 0 < snr) (h : Fin K → ℂ)
    (σ α : Fin K → ℝ) (b : Fin 2 → ℝ) :
    mseQuadForm s snr h σ α (optEqualizer snr h σ α) ≤ mseQuadForm s snr h σ α b := by
  rw [mseQuadForm_completing_square s hsnr h σ α b]
  exact le_add_of_nonneg_right <| mul_nonneg (Nat.cast_nonneg s) <| by
    simpa using (channelMatrix_gram_add_posDef hsnr h).posSemidef.dotProduct_mulVec_nonneg
      (b - optEqualizer snr h σ α)

/-- **Theorem 1 (Uniqueness)**: when `0 < s` and `0 < snr`, `optEqualizer snr h σ α` is the
unique minimizer of `mseQuadForm s snr h σ α`. -/
theorem optEqualizer_unique {K s : ℕ} (hs : 0 < s) {snr : ℝ} (hsnr : 0 < snr)
    (h : Fin K → ℂ) (σ α : Fin K → ℝ) (b : Fin 2 → ℝ) :
    mseQuadForm s snr h σ α b = mseQuadForm s snr h σ α (optEqualizer snr h σ α) ↔
      b = optEqualizer snr h σ α := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  rw [mseQuadForm_completing_square s hsnr h σ α b] at heq
  have hq0 := (mul_eq_zero.mp (by linarith : (s : ℝ) * ((b - optEqualizer snr h σ α) ⬝ᵥ
      ((snr⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + channelMatrix h * (channelMatrix h)ᵀ) *ᵥ
        (b - optEqualizer snr h σ α))) = 0)).resolve_left (Nat.cast_ne_zero.mpr hs.ne')
  by_contra hne
  have hpos := (channelMatrix_gram_add_posDef hsnr h).dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  simp only [star_trivial] at hpos; linarith

/-- Reduced MSE at `optEqualizer` written in subtraction form. -/
theorem mseQuadForm_optEqualizer_eq_sub {K : ℕ} (s : ℕ) {snr : ℝ} (hsnr : 0 < snr)
    (h : Fin K → ℂ) (σ α : Fin K → ℝ) :
    mseQuadForm s snr h σ α (optEqualizer snr h σ α) =
      (s : ℝ) * ((fun k ↦ α k * σ k) ⬝ᵥ (((1 : Matrix (Fin K) (Fin K) ℝ) -
        (channelMatrix h)ᵀ * (snr⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          channelMatrix h * (channelMatrix h)ᵀ)⁻¹ * channelMatrix h) *ᵥ
        (fun k ↦ α k * σ k))) := by
  let A := snr⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + channelMatrix h * (channelMatrix h)ᵀ
  let b₀ := optEqualizer snr h σ α; let u : Fin K → ℝ := fun k ↦ α k * σ k
  have hAb₀ : A *ᵥ b₀ = channelMatrix h *ᵥ u := gram_mulVec_optEqualizer hsnr h σ α
  have hsub : b₀ ⬝ᵥ (channelMatrix h *ᵥ u) =
      u ⬝ᵥ (((channelMatrix h)ᵀ * A⁻¹ * channelMatrix h) *ᵥ u) := by
    rw [show b₀ = A⁻¹ *ᵥ (channelMatrix h *ᵥ u) from optEqualizer_def snr h σ α, dotProduct_comm]
    conv_lhs => lhs; rw [← Matrix.transpose_transpose (channelMatrix h)]
    rw [transpose_mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [mseQuadForm_eq_quadratic s snr h σ α b₀]
  change (s : ℝ) * (b₀ ⬝ᵥ (A *ᵥ b₀) - 2 * _ + u ⬝ᵥ u) = _
  rw [hAb₀, ← show u ⬝ᵥ u - b₀ ⬝ᵥ (channelMatrix h *ᵥ u) = u ⬝ᵥ (((1 : Matrix (Fin K) (Fin K) ℝ) -
      (channelMatrix h)ᵀ * A⁻¹ * channelMatrix h) *ᵥ u) by
    rw [hsub, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]]; ring

/-- Woodbury matrix inversion lemma for the channel Gram matrix:
`(I_K + SNR * Hᵀ H)⁻¹ = I_K - Hᵀ (SNR⁻¹ I_2 + H Hᵀ)⁻¹ H`. -/
theorem woodbury_channelMatrix_inv {K : ℕ} {snr : ℝ} (hsnr : 0 < snr) (h : Fin K → ℂ) :
    ((1 : Matrix (Fin K) (Fin K) ℝ) + snr • ((channelMatrix h)ᵀ * channelMatrix h))⁻¹ =
      (1 : Matrix (Fin K) (Fin K) ℝ) - (channelMatrix h)ᵀ * (snr⁻¹ •
        (1 : Matrix (Fin 2) (Fin 2) ℝ) + channelMatrix h * (channelMatrix h)ᵀ)⁻¹ *
        channelMatrix h := by
  have hW := (Matrix.PosDef.one (n := Fin K)
    (R := ℝ)).woodbury_inv_add_div_smul_conjTranspose_mul_self
    (inv_pos.mpr hsnr) zero_le_one (channelMatrix h)
  simpa only [RCLike.ofReal_real_eq_id, id_eq, show (1 : ℝ) / snr⁻¹ = snr by simp,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.inv_eq_left_inv (Matrix.mul_one (1 : Matrix (Fin K) (Fin K) ℝ)),
    one_smul, Matrix.one_mul, Matrix.mul_one] using hW

/-- Equivalence of the minimized MSE quadratic form with `optMSE`. -/
theorem mseQuadForm_optEqualizer_eq_optMSE {K : ℕ} (s : ℕ) {snr : ℝ} (hsnr : 0 < snr)
    (h : Fin K → ℂ) (σ α : Fin K → ℝ) :
    mseQuadForm s snr h σ α (optEqualizer snr h σ α) = optMSE s snr h σ α := by
  rw [mseQuadForm_optEqualizer_eq_sub s hsnr h σ α, ← woodbury_channelMatrix_inv hsnr h,
    optMSE_def, mseMatrix_def]
  congr 1
  rw [show (fun k ↦ α k * σ k) = Matrix.diagonal σ *ᵥ α by
    ext k; simp [Matrix.mulVec_diagonal, mul_comm]]
  conv_lhs => lhs; rw [← Matrix.diagonal_transpose σ]
  rw [transpose_mulVec_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Positive definiteness of `I_K + SNR * Hᵀ H` whenever `0 ≤ snr`. -/
theorem one_add_snr_channelMatrix_posDef {K : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr) (h : Fin K → ℂ) :
    ((1 : Matrix (Fin K) (Fin K) ℝ) + snr • ((channelMatrix h)ᵀ * channelMatrix h)).PosDef :=
  (Matrix.PosDef.one (n := Fin K) (R := ℝ)).add_posSemidef <| by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posSemidef_conjTranspose_mul_self (channelMatrix h)).smul hsnr

/-- Positive semidefiniteness of `mseMatrix h snr σ` whenever `0 ≤ snr`. -/
theorem mseMatrix_posSemidef_of_nonneg {K : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr) (h : Fin K → ℂ)
    (σ : Fin K → ℝ) : (mseMatrix h snr σ).PosSemidef := by
  rw [mseMatrix_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose] using
    (one_add_snr_channelMatrix_posDef hsnr h).inv.posSemidef.mul_mul_conjTranspose_same
      (Matrix.diagonal σ)

/-- Positive definiteness of `mseMatrix h snr σ` whenever `0 ≤ snr` and `∀ k, σ k ≠ 0`. -/
theorem mseMatrix_posDef_of_nonneg {K : ℕ} {snr : ℝ} (hsnr : 0 ≤ snr) (h : Fin K → ℂ)
    {σ : Fin K → ℝ} (hσ : ∀ k : Fin K, σ k ≠ 0) : (mseMatrix h snr σ).PosDef := by
  rw [mseMatrix_def]
  have hinj : Function.Injective (Matrix.diagonal σ).vecMul := fun x y hxy ↦ by
    ext k; exact mul_right_cancel₀ (hσ k) (by simpa [Matrix.vecMul_diagonal] using congrFun hxy k)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose] using
    (one_add_snr_channelMatrix_posDef hsnr h).inv.mul_mul_conjTranspose_same hinj

end OptimalEqualizer

/-! ### Concrete Joint Non-Vacuity Witness -/

section Witness

/-- Finite sample space `(Fin 2 × Fin 2) × (Fin 2 × Fin 2)` for the MSE witness (`16` atoms). -/
abbrev WitnessSpace : Type := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)

/-- Uniform probability measure on `WitnessSpace`. -/
def witnessMeasure : Measure WitnessSpace := (16 : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional equation for `witnessMeasure`. -/
theorem witnessMeasure_def : witnessMeasure = (16 : ℝ≥0∞)⁻¹ • Measure.count := by rfl

/-- `witnessMeasure` is a probability measure. -/
theorem isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  refine ⟨?_⟩
  rw [witnessMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    show (ENat.card WitnessSpace : ℝ≥0∞) = 16 by simp [WitnessSpace]]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Explicit local model vectors `w 0 ω` and `w 1 ω` in `EuclideanSpace ℝ (Fin 2)` with positive
sample variance and constant unit sample standard deviation. -/
def witnessW (k : Fin 2) (ω : WitnessSpace) : EuclideanSpace ℝ (Fin 2) :=
  if k = 0 then (if ω.1.1 = 0 then WithLp.toLp 2 ![2, 0] else WithLp.toLp 2 ![0, 2])
  else (if ω.1.2 = 0 then WithLp.toLp 2 ![3, 1] else WithLp.toLp 2 ![1, 3])

/-- Definitional equation for `witnessW`. -/
theorem witnessW_def (k : Fin 2) (ω : WitnessSpace) :
    witnessW k ω =
      if k = 0 then (if ω.1.1 = 0 then WithLp.toLp 2 ![2, 0] else WithLp.toLp 2 ![0, 2])
      else (if ω.1.2 = 0 then WithLp.toLp 2 ![3, 1] else WithLp.toLp 2 ![1, 3]) := by rfl

/-- Explicit AWGN random vector `z ω : Fin 2 → ℂ` with zero mean, unit real/imaginary variance,
and uncorrelated real and imaginary parts. -/
def witnessZ (ω : WitnessSpace) : Fin 2 → ℂ :=
  fun _ ↦ ⟨if ω.2.1 = 0 then 1 else -1, if ω.2.2 = 0 then 1 else -1⟩

/-- Definitional equation for `witnessZ`. -/
theorem witnessZ_def (ω : WitnessSpace) :
    witnessZ ω = fun _ ↦ ⟨if ω.2.1 = 0 then 1 else -1, if ω.2.2 = 0 then 1 else -1⟩ := by rfl

private theorem witness_integral_eq (f : WitnessSpace → ℝ) :
    ∫ ω, f ω ∂witnessMeasure = (16 : ℝ)⁻¹ * ∑ ω : WitnessSpace, f ω := by
  rw [witnessMeasure_def, integral_smul_measure, integral_count, smul_eq_mul]; norm_num

private theorem witness_sampleVar_eq_one (k : Fin 2) (ω : WitnessSpace) :
    sampleVar (witnessW k ω) = 1 := by
  rw [witnessW_def, sampleVar_def, sampleMean_def]
  fin_cases k <;> simp only [Fin.sum_univ_two, Fin.isValue] <;> split_ifs <;> norm_num

private theorem witness_sampleStd_eq_one (k : Fin 2) (ω : WitnessSpace) :
    sampleStd (witnessW k ω) = 1 := by
  rw [sampleStd_def, witness_sampleVar_eq_one, Real.sqrt_one]

private theorem witness_normalizeVec_eq (k : Fin 2) (ω : WitnessSpace) :
    normalizeVec (witnessW k ω) =
      if k = 0 then (if ω.1.1 = 0 then WithLp.toLp 2 ![1, -1] else WithLp.toLp 2 ![-1, 1])
      else (if ω.1.2 = 0 then WithLp.toLp 2 ![1, -1] else WithLp.toLp 2 ![-1, 1]) := by
  ext i
  rw [normalizeVec_apply, witness_sampleStd_eq_one, inv_one, one_mul, witnessW_def,
    sampleMean_def]
  fin_cases k <;> fin_cases i <;> simp only [Fin.sum_univ_two, Fin.isValue] <;>
    split_ifs <;> norm_num

private theorem witness_equiv_indep {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace A] [MeasurableSpace B] (e : WitnessSpace ≃ (A × B) × C)
    (hcard : Fintype.card A * Fintype.card B * Fintype.card C = 16) :
    IndepFun (fun ω ↦ (e ω).1.1) (fun ω ↦ (e ω).1.2) witnessMeasure := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  let sF := s.toFinite.toFinset; let tF := t.toFinite.toFinset
  have hpre : ∀ U : Finset ((A × B) × C),
      Measure.count (e ⁻¹' (U : Set ((A × B) × C))) = U.card := fun U ↦ by
    rw [show e ⁻¹' (U : Set ((A × B) × C)) = ↑(U.map e.symm.toEmbedding) by ext x; simp,
      Measure.count_apply_finset, Finset.card_map]
  rw [witnessMeasure_def, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul,
    show (fun ω ↦ (e ω).1.1) ⁻¹' s ∩ (fun ω ↦ (e ω).1.2) ⁻¹' t =
        e ⁻¹' ↑((sF ×ˢ tF) ×ˢ (Finset.univ : Finset C)) by ext x; simp [sF, tF],
    show (fun ω ↦ (e ω).1.1) ⁻¹' s =
        e ⁻¹' ↑((sF ×ˢ (Finset.univ : Finset B)) ×ˢ (Finset.univ : Finset C)) by ext x; simp [sF],
    show (fun ω ↦ (e ω).1.2) ⁻¹' t =
        e ⁻¹' ↑(((Finset.univ : Finset A) ×ˢ tF) ×ˢ (Finset.univ : Finset C)) by ext x; simp [tF],
    hpre, hpre, hpre]
  simp only [Finset.card_product, Finset.card_univ, Nat.cast_mul]
  have h16 : (16 : ℝ≥0∞) = (Fintype.card A : ℝ≥0∞) * Fintype.card B * Fintype.card C := by
    exact_mod_cast hcard.symm
  rw [show (16 : ℝ≥0∞)⁻¹ * ((sF.card : ℝ≥0∞) * tF.card * Fintype.card C) =
      (16 : ℝ≥0∞)⁻¹ * (16 : ℝ≥0∞)⁻¹ * (16 * ((sF.card : ℝ≥0∞) * tF.card * Fintype.card C)) by
    rw [mul_assoc (16 : ℝ≥0∞)⁻¹ _ _, ← mul_assoc (16 : ℝ≥0∞)⁻¹ 16 _,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul], h16]; ring

/-- Joint non-vacuity witness theorem: on `WitnessSpace` (`16` points, uniform counting measure),
with `K = 2, s = 2, P = 1, σz = 1`, `witnessW` and `witnessZ` satisfy every hypothesis of
`mse_eq_mseQuadForm_of_localModels` and achieve `optMSE` at `optEqualizer`. -/
theorem witness_mse_eq_optMSE (h : Fin 2 → ℂ) (α : Fin 2 → ℝ) :
    (∀ k : Fin 2, ∀ ω : WitnessSpace, 0 < sampleVar (witnessW k ω)) ∧
    (∀ k : Fin 2, ∀ ω : WitnessSpace, sampleStd (witnessW k ω) = 1) ∧
    (∀ k : Fin 2, ∫ ω, normalizeVec (witnessW k ω) ∂witnessMeasure = 0) ∧
    Pairwise (fun j k : Fin 2 ↦
      IndepFun (fun ω ↦ normalizeVec (witnessW j ω))
        (fun ω ↦ normalizeVec (witnessW k ω)) witnessMeasure) ∧
    IndepFun (fun ω k ↦ normalizeVec (witnessW k ω)) witnessZ witnessMeasure ∧
    (∫ ω, ‖serverEstimate 1 (optEqualizer 1 h (fun _ ↦ 1) α) α (fun k ↦ sampleMean (witnessW k ω))
        (rxComplexSignal 1 h (fun k ↦ normalizeVec (witnessW k ω)) (witnessZ ω)) -
        ∑ k : Fin 2, α k • witnessW k ω‖ ^ 2 ∂witnessMeasure = optMSE 2 1 h (fun _ ↦ 1) α) := by
  have hprob : IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have hw_var : ∀ k ω, 0 < sampleVar (witnessW k ω) := fun k ω ↦ by
    rw [witness_sampleVar_eq_one]; norm_num
  have hw_mean : ∀ k, ∫ ω, normalizeVec (witnessW k ω) ∂witnessMeasure = 0 := fun k ↦
    integral_eq_zero_of_coord Integrable.of_finite fun i ↦ by
      rw [witness_integral_eq]; simp_rw [witness_normalizeVec_eq]
      fin_cases k <;> fin_cases i <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
  let vec : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun a ↦ if a = 0 then WithLp.toLp 2 ![1, -1] else WithLp.toLp 2 ![-1, 1]
  have hwn : ∀ k ω, normalizeVec (witnessW k ω) = vec (if k = 0 then ω.1.1 else ω.1.2) :=
    fun k ω ↦ by fin_cases k <;> ext i <;> simp [vec, witness_normalizeVec_eq]
  have h01 : IndepFun (fun ω ↦ normalizeVec (witnessW 0 ω))
      (fun ω ↦ normalizeVec (witnessW 1 ω)) witnessMeasure := by
    simp_rw [hwn]; exact (witness_equiv_indep (Equiv.refl WitnessSpace) (by decide)).comp
      (measurable_of_countable vec) (measurable_of_countable vec)
  have hw_indep : Pairwise (fun j k ↦ IndepFun (fun ω ↦ normalizeVec (witnessW j ω))
      (fun ω ↦ normalizeVec (witnessW k ω)) witnessMeasure) := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | exact h01 | exact h01.symm
  have hz_joint : IndepFun (fun ω k ↦ normalizeVec (witnessW k ω)) witnessZ witnessMeasure := by
    let F : Fin 2 × Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun p k ↦ if k = 0 then vec p.1 else vec p.2
    let G : Fin 2 × Fin 2 → Fin 2 → ℂ :=
      fun q _ ↦ ⟨if q.1 = 0 then 1 else -1, if q.2 = 0 then 1 else -1⟩
    rw [show (fun ω k ↦ normalizeVec (witnessW k ω)) = fun ω ↦ F ω.1 from
        funext fun ω ↦ funext fun k ↦ by fin_cases k <;> simp [F, hwn],
      show witnessZ = fun ω ↦ G ω.2 from funext fun ω ↦ witnessZ_def ω]
    exact (witness_equiv_indep ⟨fun ω ↦ (ω, ()), fun p ↦ p.1, fun _ ↦ rfl,
      fun ⟨_, ()⟩ ↦ rfl⟩ (by decide)).comp (measurable_of_countable F) (measurable_of_countable G)
  have hz_mem : ∀ f : WitnessSpace → ℝ, (∀ ω, ‖f ω‖ ≤ 1) → MemLp f 2 witnessMeasure :=
    fun f hf ↦ MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall hf)
  refine ⟨hw_var, witness_sampleStd_eq_one, hw_mean, hw_indep, hz_joint, ?_⟩
  have hmse := mse_eq_mseQuadForm_of_localModels one_pos one_pos h α
    (optEqualizer 1 h (fun _ ↦ 1) α) (fun _ ↦ 1) witnessW witnessZ
    (fun k ↦ (measurable_of_countable _).aemeasurable) hw_var witness_sampleStd_eq_one
    hw_mean hw_indep (fun k ↦ hz_joint.comp (measurable_pi_apply k) measurable_id)
    (fun _ ↦ hz_mem _ fun ω ↦ by simp [witnessZ_def]; split_ifs <;> norm_num)
    (fun _ ↦ hz_mem _ fun ω ↦ by simp [witnessZ_def]; split_ifs <;> norm_num)
    (fun _ ↦ by
      rw [witness_integral_eq]; simp [witnessZ_def, Fintype.sum_prod_type, Fin.sum_univ_two])
    (fun _ ↦ by
      rw [witness_integral_eq]; simp [witnessZ_def, Fintype.sum_prod_type, Fin.sum_univ_two])
    (fun _ ↦ by rw [witness_integral_eq]; simp [witnessZ_def])
    (fun _ ↦ by rw [witness_integral_eq]; simp [witnessZ_def])
    (fun _ ↦ by
      rw [witness_integral_eq]; simp [witnessZ_def, Fintype.sum_prod_type, Fin.sum_univ_two])
  rw [hmse, show (1 : ℝ) / (1 : ℝ) ^ 2 = 1 by norm_num]
  exact mseQuadForm_optEqualizer_eq_optMSE 2 one_pos h (fun _ ↦ 1) α

end Witness

end

end Papers.arxiv_2409_07822
