module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Insha Ullah, A. H. Welsh, "On the effect of
   noise on fitting linear regression models", arXiv:2408.07914 (v1),
   https://arxiv.org/abs/2408.07914. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Statistics.Asymptotic.UStatisticConcentration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2408_07914.Estimators

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Canonical Gaussian Training, Test, Stream, and Stochastic-Order Models

This module constructs in Lean under standard Lean axioms the canonical Gaussian probability
measures, conditional and unconditional test-error functionals, infinite-horizon noise streams, and
stochastic boundedness bridge (`isBigOInProbabilityAt_norm_iff`) underlying Sections 1.1 and 3.1–3.6
of Insha Ullah and A. H. Welsh, *On the effect of noise on fitting linear regression models*
(`arXiv:2408.07914v1`, `JASA-v3.tex`):

1. **Isotropic Gaussian noise vector law (`noiseVecMeasure`)**: `multivariateGaussian 0 (σ² I_{n₀})`
   on `EuclideanSpace ℝ (Fin n₀)`, together with pushforward from `stdGaussian` and exact first and
   quadratic-form expectation identities.
2. **Training and test data laws (`trainMeasureSeq1`, `trainMeasureSeq2`, `testMeasureSeq1`,
   `testMeasureSeq2`)**: product Gaussian measures matching Section 1.1 (line 220) and Section 3.2
   (lines 449–455), plus measure-preserving block equivalences showing that
   `(designSeq1 X Z, designOmittedSeq1 X d)` has law
   `(stdGaussianMatrix n₀ d).prod (stdGaussianMatrix n₀ (d₀ - d))` and `designSeq2 X W` has law
   `stdGaussianMatrix n d₀`.
3. **Conditional and unconditional test errors**: `condTestErrorSeq1` and `condTestErrorSeq2`
   defined as genuine integrals of squared prediction error over the test Gaussian law and proved
   equal to `σ² + ‖betaOmitted β₀ d‖² + ‖betaPad β₀ d - β_hat‖²` and `σ² + ‖β₀ - β_hat‖²`, together
   with `ℝ≥0∞`- and `ℝ`-valued unconditional test errors `testErrorENNRealSeq1`, `testErrorSeq1`,
   `testErrorENNRealSeq2`, `testErrorSeq2`, and `ridgeTestError`.
4. **Infinite-horizon Gaussian streams (`seq1StreamMeasure`, `seq2StreamMeasure`)** for almost-sure
   asymptotics as $d \to \infty$ or $n \to \infty$, together with the normed-space bridge
   `isBigOInProbabilityAt_norm_iff` for `ProbabilityTheory.IsBigOInProbabilityAt`.

## Main declarations

* `Papers.«arxiv-2408.07914».noiseVecMeasure`, `trainMeasureSeq1`, `trainMeasureSeq2`,
  `testMeasureSeq1`, `testMeasureSeq2`.
* `Papers.«arxiv-2408.07914».measurePreserving_designSeq1`,
  `Papers.«arxiv-2408.07914».measurePreserving_designSeq2`.
* `Papers.«arxiv-2408.07914».testPredSeq1`, `condTestErrorSeq1`, `condTestErrorSeq2`,
  `condTestErrorSeq1_eq`, `condTestErrorSeq2_eq`.
* `Papers.«arxiv-2408.07914».testErrorENNRealSeq1`, `testErrorSeq1`, `testErrorENNRealSeq2`,
  `testErrorSeq2`, `ridgeTestError`.
* `Papers.«arxiv-2408.07914».seq1StreamMeasure`, `seq2StreamMeasure`, `seq1StreamZ`, `seq2StreamW`,
  `isBigOInProbabilityAt_norm_iff`.

## Source correspondence

* `JASA-v3.tex` (`arXiv:2408.07914v1`), Section 1.1 (line 220),
  Section 3.1 (line 445), Section 3.2 (lines 449–455), and Sections 3.5–3.6 (lines 654–694).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2408_07914

/-! ### 1. Isotropic Gaussian noise vector law and quadratic moments -/

private lemma integrable_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ :=
  hf.add hg

private lemma integral_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add hf hg

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact integrable_fun_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_fun_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Canonical isotropic Gaussian observation-noise law $N_{n_0}(\mathbf{0}, \sigma^2 \mathbf{I})$
on `EuclideanSpace ℝ (Fin n₀)`. -/
def noiseVecMeasure (n₀ : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin n₀)) :=
  multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n₀) (Fin n₀) ℝ))

/-- Definitional unfolding of `noiseVecMeasure`. -/
theorem noiseVecMeasure_def (n₀ : ℕ) (σ : ℝ) :
    noiseVecMeasure n₀ σ =
      multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin n₀) (Fin n₀) ℝ)) := by rfl

/-- `noiseVecMeasure n₀ σ` is a probability measure. -/
instance isProbabilityMeasure_noiseVecMeasure (n₀ : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (noiseVecMeasure n₀ σ) := by
  rw [noiseVecMeasure_def]
  infer_instance

/-- `noiseVecMeasure n₀ σ` is the pushforward of `stdGaussian` under scalar multiplication by
`σ`. -/
theorem map_smul_stdGaussian_eq_noiseVecMeasure (n₀ : ℕ) (σ : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n₀))).map (fun z ↦ σ • z) = noiseVecMeasure n₀ σ := by
  rw [← multivariateGaussian_zero_one, noiseVecMeasure_def]
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n₀)) Matrix.PosSemidef.one 0 σ
  simpa using h

private lemma integral_inner_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪v, x⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  simpa using integral_strongDual_stdGaussian (innerSL ℝ v)

/-- Integrability of linear functionals under `stdGaussian`. -/
theorem integrable_inner_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ⟪v, x⟫_ℝ) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ v
  have hmem : MemLp L 1 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← multivariateGaussian_zero_one]
    exact IsGaussian.memLp_dual _ L 1 (by simp)
  simpa [L] using memLp_one_iff_integrable.mp hmem

/-- Integrability of squared linear functionals under `stdGaussian`. -/
theorem integrable_inner_sq_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ⟪v, x⟫_ℝ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ v
  have hmem : MemLp L 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← multivariateGaussian_zero_one]
    exact IsGaussian.memLp_dual _ L 2 (by simp)
  simpa [L] using hmem.integrable_sq

/-- For any vector `v : EuclideanSpace ℝ (Fin d)`, `∫ x, ⟪v, x⟫_ℝ ^ 2 ∂stdGaussian = ‖v‖ ^ 2`. -/
theorem integral_inner_sq_stdGaussian {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ⟪v, x⟫_ℝ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = ‖v‖ ^ 2 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ v
  have hvar := variance_dual_stdGaussian L
  have hmean : ∫ x, L x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 :=
    integral_strongDual_stdGaussian L
  have hmem : MemLp L 2 (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← multivariateGaussian_zero_one]
    exact IsGaussian.memLp_dual _ L 2 (by simp)
  rw [variance_eq_integral hmem.aemeasurable] at hvar
  simp only [hmean, sub_zero] at hvar
  simpa [L, innerSL_apply_norm] using hvar

/-- Integrability of `‖M.toEuclideanLin z‖ ^ 2` under `stdGaussian`. -/
theorem integrable_norm_toEuclideanLin_sq_stdGaussian {p n₀ : ℕ} (M : Matrix (Fin p) (Fin n₀) ℝ) :
    Integrable (fun z ↦ ‖M.toEuclideanLin z‖ ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n₀))) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n₀) ↦ ‖M.toEuclideanLin z‖ ^ 2) =
      fun z ↦ ∑ i : Fin p, ⟪WithLp.toLp 2 (M i), z⟫_ℝ ^ 2 := by
    funext z
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    change (M *ᵥ z.ofLp) i = ∑ j : Fin n₀, z j * M i j
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [heq]
  exact integrable_sum_finset _ fun i _ ↦
    integrable_inner_sq_stdGaussian (WithLp.toLp 2 (M i))

/-- Quadratic trace expectation under `stdGaussian`:
`∫ z, ‖M.toEuclideanLin z‖ ^ 2 ∂stdGaussian = (Mᵀ * M).trace`. -/
theorem integral_norm_toEuclideanLin_sq_stdGaussian {p n₀ : ℕ} (M : Matrix (Fin p) (Fin n₀) ℝ) :
    ∫ z, ‖M.toEuclideanLin z‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n₀)) = (Mᵀ * M).trace := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n₀) ↦ ‖M.toEuclideanLin z‖ ^ 2) =
      fun z ↦ ∑ i : Fin p, ⟪WithLp.toLp 2 (M i), z⟫_ℝ ^ 2 := by
    funext z
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    change (M *ᵥ z.ofLp) i = ∑ j : Fin n₀, z j * M i j
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [heq, integral_sum_finset _ fun i _ ↦ integrable_inner_sq_stdGaussian _]
  simp only [integral_inner_sq_stdGaussian, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.diag, Matrix.mul_apply, sq]

/-- Zero-mean property of linear functionals under `noiseVecMeasure n₀ σ`. -/
theorem integral_inner_noiseVecMeasure {n₀ : ℕ} (σ : ℝ) (v : EuclideanSpace ℝ (Fin n₀)) :
    ∫ e, ⟪v, e⟫_ℝ ∂noiseVecMeasure n₀ σ = 0 := by
  have hg : AEStronglyMeasurable (fun e : EuclideanSpace ℝ (Fin n₀) ↦ ⟪v, e⟫_ℝ)
      ((stdGaussian (EuclideanSpace ℝ (Fin n₀))).map (fun z ↦ σ • z)) :=
    (innerSL ℝ v).continuous.aestronglyMeasurable
  rw [← map_smul_stdGaussian_eq_noiseVecMeasure,
    integral_map (continuous_const_smul σ).aemeasurable hg]
  simp only [real_inner_smul_right, integral_const_mul, integral_inner_stdGaussian, mul_zero]

/-- Integrability of linear functionals under `noiseVecMeasure n₀ σ`. -/
theorem integrable_inner_noiseVecMeasure {n₀ : ℕ} (σ : ℝ) (v : EuclideanSpace ℝ (Fin n₀)) :
    Integrable (fun e ↦ ⟪v, e⟫_ℝ) (noiseVecMeasure n₀ σ) := by
  have hg : AEStronglyMeasurable (fun e : EuclideanSpace ℝ (Fin n₀) ↦ ⟪v, e⟫_ℝ)
      ((stdGaussian (EuclideanSpace ℝ (Fin n₀))).map (fun z ↦ σ • z)) :=
    (innerSL ℝ v).continuous.aestronglyMeasurable
  rw [← map_smul_stdGaussian_eq_noiseVecMeasure,
    integrable_map_measure hg (continuous_const_smul σ).aemeasurable]
  simpa [Function.comp_def, real_inner_smul_right] using
    (integrable_inner_stdGaussian v).const_mul σ

/-- Integrability of `‖M.toEuclideanLin e‖ ^ 2` under `noiseVecMeasure n₀ σ`. -/
theorem integrable_norm_toEuclideanLin_sq_noiseVecMeasure {p n₀ : ℕ} (σ : ℝ)
    (M : Matrix (Fin p) (Fin n₀) ℝ) :
    Integrable (fun e ↦ ‖M.toEuclideanLin e‖ ^ 2) (noiseVecMeasure n₀ σ) := by
  have hg : AEStronglyMeasurable (fun e : EuclideanSpace ℝ (Fin n₀) ↦ ‖M.toEuclideanLin e‖ ^ 2)
      ((stdGaussian (EuclideanSpace ℝ (Fin n₀))).map (fun z ↦ σ • z)) :=
    ((continuous_norm.comp M.toEuclideanLin.toContinuousLinearMap.continuous).pow 2
      |>.aestronglyMeasurable)
  rw [← map_smul_stdGaussian_eq_noiseVecMeasure,
    integrable_map_measure hg (continuous_const_smul σ).aemeasurable]
  have heq : ((fun e ↦ ‖M.toEuclideanLin e‖ ^ 2) ∘ fun z : EuclideanSpace ℝ (Fin n₀) ↦ σ • z) =
      fun z ↦ σ ^ 2 * ‖M.toEuclideanLin z‖ ^ 2 := by
    funext z; simp [map_smul, norm_smul, mul_pow]
  rw [heq]
  exact (integrable_norm_toEuclideanLin_sq_stdGaussian M).const_mul (σ ^ 2)

/-- Quadratic trace expectation under `noiseVecMeasure n₀ σ`:
`∫ e, ‖M.toEuclideanLin e‖ ^ 2 ∂noiseVecMeasure n₀ σ = σ ^ 2 * (Mᵀ * M).trace`. -/
theorem integral_norm_toEuclideanLin_sq_noiseVecMeasure {p n₀ : ℕ} (σ : ℝ)
    (M : Matrix (Fin p) (Fin n₀) ℝ) :
    ∫ e, ‖M.toEuclideanLin e‖ ^ 2 ∂noiseVecMeasure n₀ σ = σ ^ 2 * (Mᵀ * M).trace := by
  have hg : AEStronglyMeasurable (fun e : EuclideanSpace ℝ (Fin n₀) ↦ ‖M.toEuclideanLin e‖ ^ 2)
      ((stdGaussian (EuclideanSpace ℝ (Fin n₀))).map (fun z ↦ σ • z)) :=
    ((continuous_norm.comp M.toEuclideanLin.toContinuousLinearMap.continuous).pow 2
      |>.aestronglyMeasurable)
  rw [← map_smul_stdGaussian_eq_noiseVecMeasure,
    integral_map (continuous_const_smul σ).aemeasurable hg]
  have heq : (fun z : EuclideanSpace ℝ (Fin n₀) ↦ ‖M.toEuclideanLin (σ • z)‖ ^ 2) =
      fun z ↦ σ ^ 2 * ‖M.toEuclideanLin z‖ ^ 2 := by
    funext z; simp [map_smul, norm_smul, mul_pow]
  rw [heq, integral_const_mul, integral_norm_toEuclideanLin_sq_stdGaussian]

/-- Pushforward law of `Q ↦ Q.toEuclideanLin u` under `stdGaussianMatrix n₀ m` is
`noiseVecMeasure n₀ ‖u‖`. -/
theorem map_toEuclideanLin_stdGaussianMatrix (n₀ m : ℕ) (u : EuclideanSpace ℝ (Fin m)) :
    (TauCeti.Probability.stdGaussianMatrix n₀ m).map (fun Q ↦ Q.toEuclideanLin u) =
      noiseVecMeasure n₀ ‖u‖ := by
  by_cases hu : u = 0
  · subst hu
    have hdirac : noiseVecMeasure n₀ 0 = Measure.dirac 0 := by
      rw [← map_smul_stdGaussian_eq_noiseVecMeasure]
      simp
    simp [hdirac]
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let R : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun j _ ↦ u j / ‖u‖
    have hR : Rᵀ * R = 1 := by
      ext i k
      fin_cases i; fin_cases k
      simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq]
      have hsum : ∑ j : Fin m, (u j / ‖u‖) * (u j / ‖u‖) = (∑ j : Fin m, (u j) ^ 2) / ‖u‖ ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum, show (∑ j : Fin m, (u j) ^ 2) = ‖u‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs],
        div_self (pow_ne_zero 2 hnorm_pos.ne')]
    have hmpR := TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix (m := n₀) hR
    let col0 : Matrix (Fin n₀) (Fin 1) ℝ → EuclideanSpace ℝ (Fin n₀) :=
      fun G ↦ WithLp.toLp 2 fun i ↦ G i 0
    have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin n₀ → ℝ) → EuclideanSpace ℝ (Fin n₀)) := by
      fun_prop
    have hcol0_meas : Measurable col0 :=
      htoLp_meas.comp (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply)
    have hcol0_law : (TauCeti.Probability.stdGaussianMatrix n₀ 1).map col0 =
        stdGaussian (EuclideanSpace ℝ (Fin n₀)) := by
      let e : Fin n₀ ≃ Fin n₀ × Fin 1 := (Equiv.prodUnique (Fin n₀) (Fin 1)).symm
      have hmp1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n₀ 1
      have hmp2 := (measurePreserving_piCongrLeft
        (fun _ : Fin n₀ × Fin 1 ↦ gaussianReal 0 1) e).symm
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
      have hmp3 : MeasurePreserving (WithLp.toLp 2 : (Fin n₀ → ℝ) → EuclideanSpace ℝ (Fin n₀))
          (Measure.pi fun _ : Fin n₀ ↦ gaussianReal 0 1)
          (stdGaussian (EuclideanSpace ℝ (Fin n₀))) :=
        ⟨htoLp_meas, map_pi_eq_stdGaussian⟩
      have hcomp := (hmp3.comp hmp2).comp hmp1
      convert hcomp.map_eq using 2
      funext G; ext i
      simp [col0, e, MeasurableEquiv.piCongrLeft]
    have hdecomp : (fun Q : Matrix (Fin n₀) (Fin m) ℝ ↦ Q.toEuclideanLin u) =
        (fun z : EuclideanSpace ℝ (Fin n₀) ↦ ‖u‖ • z) ∘ col0 ∘ fun Q ↦ Q * R := by
      funext Q; ext i
      simp only [Function.comp_apply, PiLp.smul_apply, smul_eq_mul, col0,
        Matrix.mul_apply, R, Matrix.of_apply]
      change (Q *ᵥ u.ofLp) i = ‖u‖ * ∑ j : Fin m, Q i j * (u j / ‖u‖)
      rw [Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hnorm_pos.ne']
    rw [hdecomp, ← Measure.map_map (continuous_const_smul ‖u‖).measurable
      (hcol0_meas.comp hmpR.measurable),
      ← Measure.map_map hcol0_meas hmpR.measurable, hmpR.map_eq, hcol0_law,
      map_smul_stdGaussian_eq_noiseVecMeasure]

/-! ### 2. Training laws and measure-preserving block equivalences -/

/-- Sequence I finite-$d$ training law on `(X, Z, e)`. -/
def trainMeasureSeq1 (n₀ d₀ d : ℕ) (σ : ℝ) :
    Measure (Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ×
      EuclideanSpace ℝ (Fin n₀)) :=
  (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
    ((TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀)).prod (noiseVecMeasure n₀ σ))

/-- Definitional unfolding of `trainMeasureSeq1`. -/
theorem trainMeasureSeq1_def (n₀ d₀ d : ℕ) (σ : ℝ) :
    trainMeasureSeq1 n₀ d₀ d σ =
      (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        ((TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀)).prod (noiseVecMeasure n₀ σ)) := by rfl

/-- `trainMeasureSeq1` is a probability measure. -/
instance isProbabilityMeasure_trainMeasureSeq1 (n₀ d₀ d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (trainMeasureSeq1 n₀ d₀ d σ) := by
  rw [trainMeasureSeq1_def]
  infer_instance

/-- Sequence II finite-$n$ training law on `(X, W, e)`. -/
def trainMeasureSeq2 (n₀ d₀ n : ℕ) (σ : ℝ) :
    Measure (Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ ×
      EuclideanSpace ℝ (Fin n₀)) :=
  (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
    ((TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀).prod (noiseVecMeasure n₀ σ))

/-- Definitional unfolding of `trainMeasureSeq2`. -/
theorem trainMeasureSeq2_def (n₀ d₀ n : ℕ) (σ : ℝ) :
    trainMeasureSeq2 n₀ d₀ n σ =
      (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        ((TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀).prod (noiseVecMeasure n₀ σ)) := by rfl

/-- `trainMeasureSeq2` is a probability measure. -/
instance isProbabilityMeasure_trainMeasureSeq2 (n₀ d₀ n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (trainMeasureSeq2 n₀ d₀ n σ) := by
  rw [trainMeasureSeq2_def]
  infer_instance

private def seq1ColEquiv (n₀ d₀ d : ℕ) :
    (Fin n₀ × Fin d) ⊕ (Fin n₀ × Fin (d₀ - d)) ≃
      (Fin n₀ × Fin d₀) ⊕ (Fin n₀ × Fin (d - d₀)) where
  toFun
    | Sum.inl (i, j) =>
      if h : j.1 < d₀ then Sum.inl (i, ⟨j.1, h⟩) else Sum.inr (i, ⟨j.1 - d₀, by omega⟩)
    | Sum.inr (i, k) => Sum.inl (i, ⟨d + k.1, by omega⟩)
  invFun
    | Sum.inl (i, j) =>
      if h : j.1 < d then Sum.inl (i, ⟨j.1, h⟩) else Sum.inr (i, ⟨j.1 - d, by omega⟩)
    | Sum.inr (i, k) => Sum.inl (i, ⟨d₀ + k.1, by omega⟩)
  left_inv x := by
    rcases x with ⟨i, j⟩ | ⟨i, k⟩
    · by_cases h : j.1 < d₀
      · simp [h, j.2]
      · simp only [h, ↓reduceDIte]
        congr 1; ext <;> dsimp; omega
    · have hnot : ¬ (d + k.1 < d) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext <;> dsimp; omega
  right_inv y := by
    rcases y with ⟨i, j⟩ | ⟨i, k⟩
    · by_cases h : j.1 < d
      · simp [h, j.2]
      · simp only [h, ↓reduceDIte]
        congr 1; ext <;> dsimp; omega
    · have hnot : ¬ (d₀ + k.1 < d₀) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext <;> dsimp; omega

/-- **Sequence I block equivalence**: for every `n₀, d₀, d : ℕ`, mapping `(X, Z)` to the active
design matrix `designSeq1 X Z` and omitted predictor matrix `designOmittedSeq1 X d` preserves the
product standard Gaussian matrix law. -/
theorem measurePreserving_designSeq1 (n₀ d₀ d : ℕ) :
    MeasurePreserving
      (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin n₀) (Fin (d - d₀)) ℝ ↦
        (designSeq1 p.1 p.2, designOmittedSeq1 p.1 d))
      ((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        (TauCeti.Probability.stdGaussianMatrix n₀ (d - d₀)))
      ((TauCeti.Probability.stdGaussianMatrix n₀ d).prod
        (TauCeti.Probability.stdGaussianMatrix n₀ (d₀ - d))) := by
  let e := seq1ColEquiv n₀ d₀ d
  have h1 := (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n₀ d₀).prod
    (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n₀ (d - d₀))
  have h2 := (measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin n₀ × Fin d₀) ⊕ (Fin n₀ × Fin (d - d₀)) ↦ gaussianReal 0 1)).symm
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : (Fin n₀ × Fin d₀) ⊕ (Fin n₀ × Fin (d - d₀)) ↦ ℝ))
  have h3 := measurePreserving_piCongrLeft
    (fun _ : (Fin n₀ × Fin d₀) ⊕ (Fin n₀ × Fin (d - d₀)) ↦ gaussianReal 0 1) e
  have h4 := measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin n₀ × Fin d) ⊕ (Fin n₀ × Fin (d₀ - d)) ↦ gaussianReal 0 1)
  have h5 := (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix n₀ d).prod
    (TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix n₀ (d₀ - d))
  have hcomp := h5.comp (h4.comp ((h3.symm (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)).comp
    (h2.comp h1)))
  convert hcomp using 1
  funext ⟨X, Z⟩
  refine Prod.ext ?_ ?_
  · ext i j
    simp only [designSeq1_apply, Function.comp_apply, Prod.map_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    change (if h : j.1 < d₀ then X i ⟨j.1, h⟩ else Z i ⟨j.1 - d₀, by omega⟩) =
      (Equiv.sumPiEquivProdPi (fun _ : (Fin n₀ × Fin d₀) ⊕ (Fin n₀ × Fin (d - d₀)) ↦ ℝ)).symm
        (fun p ↦ X p.1 p.2, fun p ↦ Z p.1 p.2) (e (Sum.inl (i, j)))
    by_cases hj : j.1 < d₀
    · have he : e (Sum.inl (i, j)) = Sum.inl (i, ⟨j.1, hj⟩) := by simp [e, seq1ColEquiv, hj]
      rw [he]; simp [hj, Equiv.sumPiEquivProdPi]
    · have he : e (Sum.inl (i, j)) = Sum.inr (i, ⟨j.1 - d₀, by omega⟩) := by
        simp [e, seq1ColEquiv, hj]
      rw [he]; simp [hj, Equiv.sumPiEquivProdPi]
  · ext i j
    simp only [designOmittedSeq1_apply, Function.comp_apply, Prod.map_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    change X i ⟨d + j.1, by omega⟩ =
      (Equiv.sumPiEquivProdPi (fun _ : (Fin n₀ × Fin d₀) ⊕ (Fin n₀ × Fin (d - d₀)) ↦ ℝ)).symm
        (fun p ↦ X p.1 p.2, fun p ↦ Z p.1 p.2) (e (Sum.inr (i, j)))
    have he : e (Sum.inr (i, j)) = Sum.inl (i, ⟨d + j.1, by omega⟩) := rfl
    rw [he]; simp [Equiv.sumPiEquivProdPi]

private def seq2RowEquiv {n₀ d₀ n : ℕ} (hn : n₀ < n) :
    Fin n × Fin d₀ ≃ (Fin n₀ × Fin d₀) ⊕ (Fin (n - n₀) × Fin d₀) where
  toFun p :=
    if h : p.1.1 < n₀ then Sum.inl (⟨p.1.1, h⟩, p.2) else Sum.inr (⟨p.1.1 - n₀, by omega⟩, p.2)
  invFun
    | Sum.inl (i, j) => (⟨i.1, lt_trans i.2 hn⟩, j)
    | Sum.inr (k, j) => (⟨n₀ + k.1, by omega⟩, j)
  left_inv := fun ⟨i, j⟩ ↦ by
    by_cases h : i.1 < n₀
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext <;> dsimp; omega
  right_inv y := by
    rcases y with ⟨i, j⟩ | ⟨k, j⟩
    · simp [i.2]
    · have hnot : ¬ (n₀ + k.1 < n₀) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; ext <;> dsimp; omega

/-- **Sequence II design law**: for every `n₀, d₀, n : ℕ`, `designSeq2 X W` under
`(stdGaussianMatrix n₀ d₀).prod (stdGaussianMatrix (n - n₀) d₀)` has law
`stdGaussianMatrix n d₀`. -/
theorem measurePreserving_designSeq2 (n₀ d₀ n : ℕ) :
    MeasurePreserving
      (fun p : Matrix (Fin n₀) (Fin d₀) ℝ × Matrix (Fin (n - n₀)) (Fin d₀) ℝ ↦
        designSeq2 p.1 p.2)
      ((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        (TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀))
      (TauCeti.Probability.stdGaussianMatrix n d₀) := by
  rcases le_or_gt n n₀ with hn | hn
  · let Q : Matrix (Fin n₀) (Fin n) ℝ := (rowProjectSeq2 n₀ n)ᵀ
    have hQ : Qᵀ * Q = 1 := by
      ext i k
      simp only [Q, Matrix.transpose_transpose, Matrix.mul_apply, Matrix.transpose_apply,
        rowProjectSeq2_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩]
      · by_cases hik : i = k
        · subst hik; simp
        · have hne : k.1 ≠ i.1 := fun h ↦ hik (Fin.ext h.symm)
          simp [hik, hne]
      · intro r _ hr
        have hne : i.1 ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
        simp [hne]
      · simp
    have hmp := (TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix
      (n := d₀) hQ).comp
      (MeasureTheory.measurePreserving_fst
        (μ := TauCeti.Probability.stdGaussianMatrix n₀ d₀)
        (ν := TauCeti.Probability.stdGaussianMatrix (n - n₀) d₀))
    convert hmp using 1
    funext ⟨X, W⟩; ext i j
    simp only [Function.comp_apply, Q, Matrix.transpose_transpose, Matrix.mul_apply,
      rowProjectSeq2_apply, designSeq2_apply, Nat.lt_of_lt_of_le i.2 hn, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩]
    · simp
    · intro r _ hr
      have hne : i.1 ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
      simp [hne]
    · simp
  · let e := seq2RowEquiv (d₀ := d₀) hn
    have h1 := (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix n₀ d₀).prod
      (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix (n - n₀) d₀)
    have h2 := (measurePreserving_sumPiEquivProdPi
      (fun _ : (Fin n₀ × Fin d₀) ⊕ (Fin (n - n₀) × Fin d₀) ↦ gaussianReal 0 1)).symm
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (Fin n₀ × Fin d₀) ⊕ (Fin (n - n₀) × Fin d₀) ↦ ℝ))
    have h3 := measurePreserving_piCongrLeft
      (fun _ : (Fin n₀ × Fin d₀) ⊕ (Fin (n - n₀) × Fin d₀) ↦ gaussianReal 0 1) e
    have h4 := TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix n d₀
    have hcomp := h4.comp ((h3.symm (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)).comp
      (h2.comp h1))
    convert hcomp using 1
    funext ⟨X, W⟩; ext i j
    simp only [designSeq2_apply, Function.comp_apply, Prod.map_apply,
      MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
    change (if h : i.1 < n₀ then X ⟨i.1, h⟩ j else W ⟨i.1 - n₀, by omega⟩ j) =
      (Equiv.sumPiEquivProdPi (fun _ : (Fin n₀ × Fin d₀) ⊕ (Fin (n - n₀) × Fin d₀) ↦ ℝ)).symm
        (fun p ↦ X p.1 p.2, fun p ↦ W p.1 p.2) (e (i, j))
    by_cases hi : i.1 < n₀
    · have he : e (i, j) = Sum.inl (⟨i.1, hi⟩, j) := by simp [e, seq2RowEquiv, hi]
      rw [he]; simp [hi, Equiv.sumPiEquivProdPi]
    · have he : e (i, j) = Sum.inr (⟨i.1 - n₀, by omega⟩, j) := by simp [e, seq2RowEquiv, hi]
      rw [he]; simp [hi, Equiv.sumPiEquivProdPi]

/-! ### 3. Test data laws, conditional test errors, and unconditional test errors -/

/-- Sequence I test-point law on `(x', z', e')`. -/
def testMeasureSeq1 (d₀ d : ℕ) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d₀) × EuclideanSpace ℝ (Fin (d - d₀)) × ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d₀))).prod
    ((stdGaussian (EuclideanSpace ℝ (Fin (d - d₀)))).prod
      (gaussianReal 0 (σ ^ 2).toNNReal))

/-- `testMeasureSeq1` is a probability measure. -/
instance isProbabilityMeasure_testMeasureSeq1 (d₀ d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (testMeasureSeq1 d₀ d σ) := by
  unfold testMeasureSeq1
  infer_instance

/-- Sequence II test-point law on `(x', e')`. -/
def testMeasureSeq2 (d₀ : ℕ) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d₀) × ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d₀))).prod (gaussianReal 0 (σ ^ 2).toNNReal)

/-- `testMeasureSeq2` is a probability measure. -/
instance isProbabilityMeasure_testMeasureSeq2 (d₀ : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (testMeasureSeq2 d₀ σ) := by
  unfold testMeasureSeq2
  infer_instance

/-- Working-model linear prediction at a test predictor `(x', z')` in Sequence I (`x'^{(d)ᵀ} β_hat`
for `d ≤ d₀`, and `[x'ᵀ, z'ᵀ] β_hat` for `d > d₀`). -/
def testPredSeq1 {d₀ d : ℕ} (x' : EuclideanSpace ℝ (Fin d₀))
    (z' : EuclideanSpace ℝ (Fin (d - d₀))) (β_hat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d, (if h : j.1 < d₀ then x' ⟨j.1, h⟩ else z' ⟨j.1 - d₀, by omega⟩) * β_hat j

/-- Definitional unfolding of `testPredSeq1`. -/
theorem testPredSeq1_def {d₀ d : ℕ} (x' : EuclideanSpace ℝ (Fin d₀))
    (z' : EuclideanSpace ℝ (Fin (d - d₀))) (β_hat : EuclideanSpace ℝ (Fin d)) :
    testPredSeq1 x' z' β_hat =
      ∑ j : Fin d,
        (if h : j.1 < d₀ then x' ⟨j.1, h⟩ else z' ⟨j.1 - d₀, by omega⟩) * β_hat j := by rfl

/-- Sequence I conditional test error $R^{(d)}(\mathcal{D}^{(d)}) =
\mathbb{E}_{y', \mathbf{x}'}[(y' - \mathbf{x}'^{(d)T} \hat{\boldsymbol{\beta}}^{(d)})^2]$
(`JASA-v3.tex`, line 451). -/
def condTestErrorSeq1 {d₀ d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (β_hat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ p, ((⟪β₀, p.1⟫_ℝ + p.2.2) - testPredSeq1 p.1 p.2.1 β_hat) ^ 2 ∂testMeasureSeq1 d₀ d σ

/-- Definitional unfolding of `condTestErrorSeq1`. -/
theorem condTestErrorSeq1_def {d₀ d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (β_hat : EuclideanSpace ℝ (Fin d)) :
    condTestErrorSeq1 β₀ σ β_hat =
      ∫ p, ((⟪β₀, p.1⟫_ℝ + p.2.2) - testPredSeq1 p.1 p.2.1 β_hat) ^ 2
        ∂testMeasureSeq1 d₀ d σ := by rfl

/-- Sequence II conditional test error $R_{(n)}(\mathcal{D}_{(n)}) =
\mathbb{E}_{y', \mathbf{x}'}[(y' - \mathbf{x}'^T \hat{\boldsymbol{\beta}}_{(n)})^2]$
(`JASA-v3.tex`, line 451). -/
def condTestErrorSeq2 {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (β_hat : EuclideanSpace ℝ (Fin d₀)) : ℝ :=
  ∫ p, ((⟪β₀, p.1⟫_ℝ + p.2) - ⟪β_hat, p.1⟫_ℝ) ^ 2 ∂testMeasureSeq2 d₀ σ

/-- Definitional unfolding of `condTestErrorSeq2`. -/
theorem condTestErrorSeq2_def {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (β_hat : EuclideanSpace ℝ (Fin d₀)) :
    condTestErrorSeq2 β₀ σ β_hat =
      ∫ p, ((⟪β₀, p.1⟫_ℝ + p.2) - ⟪β_hat, p.1⟫_ℝ) ^ 2 ∂testMeasureSeq2 d₀ σ := by rfl

private lemma integral_add_e_sq_gaussianReal (c σ : ℝ) :
    ∫ e' : ℝ, (c + e') ^ 2 ∂gaussianReal 0 (σ ^ 2).toNNReal = c ^ 2 + σ ^ 2 := by
  have heq : (fun e' : ℝ ↦ (c + e') ^ 2) = fun e' ↦ (c ^ 2 + (2 * c) * e') + e' ^ 2 := by
    funext e'; ring
  have hint1 : Integrable (fun e' : ℝ ↦ e') (gaussianReal 0 (σ ^ 2).toNNReal) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hint2 : Integrable (fun e' : ℝ ↦ e' ^ 2) (gaussianReal 0 (σ ^ 2).toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [heq, integral_fun_add (integrable_fun_add (integrable_const _) (hint1.const_mul _)) hint2,
    integral_fun_add (integrable_const _) (hint1.const_mul _), integral_const,
    integral_const_mul, show (∫ x : ℝ, x ∂gaussianReal 0 (σ ^ 2).toNNReal) = 0 from
      integral_id_gaussianReal,
    TauCeti.Probability.integral_sq_gaussianReal]
  simp [Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)]

/-- Exact quadratic evaluation of `condTestErrorSeq2`:
`R_{(n)}(D_{(n)}) = σ² + ‖β₀ - β_hat‖²`. -/
theorem condTestErrorSeq2_eq {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (β_hat : EuclideanSpace ℝ (Fin d₀)) :
    condTestErrorSeq2 β₀ σ β_hat = σ ^ 2 + ‖β₀ - β_hat‖ ^ 2 := by
  rw [condTestErrorSeq2_def]
  unfold testMeasureSeq2
  let μX := stdGaussian (EuclideanSpace ℝ (Fin d₀))
  let μE := gaussianReal 0 (σ ^ 2).toNNReal
  have hprod : Integrable (fun p : EuclideanSpace ℝ (Fin d₀) × ℝ ↦
      ((⟪β₀, p.1⟫_ℝ + p.2) - ⟪β_hat, p.1⟫_ℝ) ^ 2) (μX.prod μE) := by
    have hbound : (fun p : EuclideanSpace ℝ (Fin d₀) × ℝ ↦
        ((⟪β₀, p.1⟫_ℝ + p.2) - ⟪β_hat, p.1⟫_ℝ) ^ 2) =
        fun p ↦ (⟪β₀ - β_hat, p.1⟫_ℝ ^ 2 + 2 * ⟪β₀ - β_hat, p.1⟫_ℝ * p.2) + p.2 ^ 2 := by
      funext p; rw [inner_sub_left]; ring
    rw [hbound]
    have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d₀) × ℝ ↦ ⟪β₀ - β_hat, p.1⟫_ℝ ^ 2)
        (μX.prod μE) := (integrable_inner_sq_stdGaussian (β₀ - β_hat)).comp_fst μE
    have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d₀) × ℝ ↦ p.2 ^ 2) (μX.prod μE) :=
      (memLp_id_gaussianReal 2).integrable_sq.comp_snd μX
    have h12 : Integrable (fun p : EuclideanSpace ℝ (Fin d₀) × ℝ ↦
        2 * ⟪β₀ - β_hat, p.1⟫_ℝ * p.2) (μX.prod μE) := by
      have hm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d₀) × ℝ ↦
          2 * ⟪β₀ - β_hat, p.1⟫_ℝ * p.2) (μX.prod μE) :=
        (((continuous_const.mul ((innerSL ℝ (β₀ - β_hat)).continuous.comp continuous_fst)).mul
          continuous_snd).aestronglyMeasurable)
      refine Integrable.mono' (integrable_fun_add h1 h2) hm (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
      nlinarith [sq_nonneg (|⟪β₀ - β_hat, p.1⟫_ℝ| - |p.2|), sq_abs (⟪β₀ - β_hat, p.1⟫_ℝ),
        sq_abs p.2]
    exact integrable_fun_add (integrable_fun_add h1 h12) h2
  rw [integral_prod _ hprod]
  have Dinner : ∀ x' : EuclideanSpace ℝ (Fin d₀),
      ∫ e' : ℝ, ((⟪β₀, x'⟫_ℝ + e') - ⟪β_hat, x'⟫_ℝ) ^ 2 ∂μE =
        ⟪β₀ - β_hat, x'⟫_ℝ ^ 2 + σ ^ 2 := fun x' ↦ by
    have hsub : ∀ e' : ℝ, (⟪β₀, x'⟫_ℝ + e') - ⟪β_hat, x'⟫_ℝ = ⟪β₀ - β_hat, x'⟫_ℝ + e' := fun e' ↦ by
      rw [inner_sub_left]; ring
    simp_rw [hsub]
    exact integral_add_e_sq_gaussianReal _ σ
  simp_rw [Dinner]
  rw [integral_fun_add (integrable_inner_sq_stdGaussian _) (integrable_const _),
    integral_inner_sq_stdGaussian, integral_const]
  simp [add_comm]

private lemma sub_testPredSeq1_eq {d₀ d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀))
    (x' : EuclideanSpace ℝ (Fin d₀)) (z' : EuclideanSpace ℝ (Fin (d - d₀)))
    (β_hat : EuclideanSpace ℝ (Fin d)) :
    let u : EuclideanSpace ℝ (Fin d₀) :=
      WithLp.toLp 2 fun j : Fin d₀ ↦ β₀ j - if h : j.1 < d then β_hat ⟨j.1, h⟩ else 0
    let w : EuclideanSpace ℝ (Fin (d - d₀)) :=
      WithLp.toLp 2 fun k : Fin (d - d₀) ↦
        if h : d₀ + k.1 < d then -β_hat ⟨d₀ + k.1, h⟩ else 0
    ⟪β₀, x'⟫_ℝ - testPredSeq1 x' z' β_hat = ⟪u, x'⟫_ℝ + ⟪w, z'⟫_ℝ ∧
      ‖u‖ ^ 2 + ‖w‖ ^ 2 = ‖betaOmitted β₀ d‖ ^ 2 + ‖betaPad β₀ d - β_hat‖ ^ 2 := by
  intro u w
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, testPredSeq1_def]
    simp only [star_trivial, dotProduct, mul_comm (x'.ofLp _), mul_comm (z'.ofLp _)]
    change (∑ j : Fin d₀, β₀ j * x' j) -
        (∑ j : Fin d, (if h : j.1 < d₀ then x' ⟨j.1, h⟩ else z' ⟨j.1 - d₀, by omega⟩) * β_hat j) =
      (∑ j : Fin d₀, (β₀ j - if h : j.1 < d then β_hat ⟨j.1, h⟩ else 0) * x' j) +
      (∑ k : Fin (d - d₀), (if h : d₀ + k.1 < d then -β_hat ⟨d₀ + k.1, h⟩ else 0) * z' k)
    rcases le_or_gt d d₀ with hd | hd
    · have hw : ∑ k : Fin (d - d₀), (if h : d₀ + k.1 < d then -β_hat ⟨d₀ + k.1, h⟩ else 0) *
          z' k = 0 := Finset.sum_eq_zero fun k _ ↦ by have := k.2; omega
      rw [hw, add_zero]
      have hd0 : d₀ = d + (d₀ - d) := by omega
      have hsplit : ∀ f : Fin d₀ → ℝ, ∑ j : Fin d₀, f j =
          (∑ j : Fin d, f ⟨j.1, lt_of_lt_of_le j.2 hd⟩) +
            ∑ k : Fin (d₀ - d), f ⟨d + k.1, by omega⟩ := fun f ↦ by
        rw [Fintype.sum_equiv (finCongr hd0) f (fun j ↦ f ⟨j.1, by omega⟩) (fun j ↦ by simp),
          Fin.sum_univ_add]
        rfl
      rw [hsplit (fun j ↦ β₀ j * x' j),
        hsplit (fun j ↦ (β₀ j - if h : j.1 < d then β_hat ⟨j.1, h⟩ else 0) * x' j)]
      have h1 : ∑ j : Fin d,
          (if h : j.1 < d₀ then x' ⟨j.1, h⟩ else z' ⟨j.1 - d₀, by omega⟩) * β_hat j =
          ∑ j : Fin d, β_hat j * x' ⟨j.1, lt_of_lt_of_le j.2 hd⟩ :=
        Finset.sum_congr rfl fun j _ ↦ by simp [lt_of_lt_of_le j.2 hd, mul_comm]
      rw [h1]
      have hdiff :
          (∑ j : Fin d, β₀ ⟨j.1, lt_of_lt_of_le j.2 hd⟩ * x' ⟨j.1, lt_of_lt_of_le j.2 hd⟩) -
          (∑ j : Fin d, β_hat j * x' ⟨j.1, lt_of_lt_of_le j.2 hd⟩) =
          ∑ j : Fin d, (β₀ ⟨j.1, lt_of_lt_of_le j.2 hd⟩ -
            if h : j.1 < d then β_hat ⟨j.1, h⟩ else 0) * x' ⟨j.1, lt_of_lt_of_le j.2 hd⟩ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [j.2, ↓reduceDIte]
        ring
      have htail : ∑ k : Fin (d₀ - d), β₀ ⟨d + k.1, by omega⟩ * x' ⟨d + k.1, by omega⟩ =
          ∑ k : Fin (d₀ - d), (β₀ ⟨d + k.1, by omega⟩ -
            if h : d + k.1 < d then β_hat ⟨d + k.1, h⟩ else 0) * x' ⟨d + k.1, by omega⟩ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnot : ¬ (d + k.1 < d) := by omega
        simp [hnot]
      linarith
    · have hdd0 : d = d₀ + (d - d₀) := by omega
      have hpred : (∑ j : Fin d,
          (if h : j.1 < d₀ then x' ⟨j.1, h⟩ else z' ⟨j.1 - d₀, by omega⟩) * β_hat j) =
          (∑ j : Fin d₀, β_hat ⟨j.1, lt_trans j.2 hd⟩ * x' j) +
            ∑ k : Fin (d - d₀), β_hat ⟨d₀ + k.1, by omega⟩ * z' k := by
        let g : Fin d → ℝ := fun j ↦
          (if h : j.1 < d₀ then x' ⟨j.1, h⟩ else z' ⟨j.1 - d₀, by omega⟩) * β_hat j
        change ∑ j : Fin d, g j = _
        rw [Fintype.sum_equiv (finCongr hdd0) g (fun j ↦ g (Fin.cast hdd0.symm j))
          (fun j ↦ by simp [g]), Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hidx : Fin.cast hdd0.symm (Fin.castAdd (d - d₀) j) = ⟨j.1, lt_trans j.2 hd⟩ :=
            Fin.ext rfl
          rw [hidx]
          simp [g, j.2, mul_comm]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hnot : ¬ (d₀ + k.1 < d₀) := by omega
          have hidx2 : Fin.cast hdd0.symm (Fin.natAdd d₀ k) = ⟨d₀ + k.1, by omega⟩ := Fin.ext rfl
          rw [hidx2]
          simp only [g, hnot, ↓reduceDIte]
          have hidx1 : (⟨d₀ + k.1 - d₀, by omega⟩ : Fin (d - d₀)) = k := Fin.ext (by dsimp; omega)
          rw [hidx1, mul_comm]
      rw [hpred]
      have hu_eq : (∑ j : Fin d₀,
          (β₀ j - if h : j.1 < d then β_hat ⟨j.1, h⟩ else 0) * x' j) =
          (∑ j : Fin d₀, β₀ j * x' j) - ∑ j : Fin d₀, β_hat ⟨j.1, lt_trans j.2 hd⟩ * x' j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [lt_trans j.2 hd, sub_mul]
      have hw_eq : (∑ k : Fin (d - d₀),
          (if h : d₀ + k.1 < d then -β_hat ⟨d₀ + k.1, h⟩ else 0) * z' k) =
          -∑ k : Fin (d - d₀), β_hat ⟨d₀ + k.1, by omega⟩ * z' k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : d₀ + k.1 < d := by omega
        simp [hk]
      rw [hu_eq, hw_eq]; ring
  · rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [u, w, Real.norm_eq_abs, sq_abs, betaOmitted_apply, PiLp.sub_apply, betaPad_apply]
    change (∑ j : Fin d₀, (β₀ j - if h : j.1 < d then β_hat ⟨j.1, h⟩ else 0) ^ 2) +
        (∑ k : Fin (d - d₀), (if h : d₀ + k.1 < d then -β_hat ⟨d₀ + k.1, h⟩ else 0) ^ 2) =
      (∑ k : Fin (d₀ - d), (β₀ ⟨d + k.1, by omega⟩) ^ 2) +
        (∑ j : Fin d, ((if h : j.1 < d₀ then β₀ ⟨j.1, h⟩ else 0) - β_hat j) ^ 2)
    rcases le_or_gt d d₀ with hd | hd
    · have hw0 : ∑ k : Fin (d - d₀),
          (if h : d₀ + k.1 < d then -β_hat ⟨d₀ + k.1, h⟩ else 0) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by have := k.2; omega
      rw [hw0, add_zero]
      have hd0 : d₀ = d + (d₀ - d) := by omega
      let f : Fin d₀ → ℝ := fun j ↦ (β₀ j - if h : j.1 < d then β_hat ⟨j.1, h⟩ else 0) ^ 2
      change ∑ j : Fin d₀, f j = _
      rw [Fintype.sum_equiv (finCongr hd0) f (fun j ↦ f ⟨j.1, by omega⟩) (fun j ↦ by simp [f]),
        Fin.sum_univ_add, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnot : ¬ (d + k.1 < d) := by omega
        simp [f, hnot]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [f, j.2, lt_of_lt_of_le j.2 hd]
    · have hom0 : ∑ k : Fin (d₀ - d), (β₀ ⟨d + k.1, by omega⟩) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by have := k.2; omega
      rw [hom0, zero_add]
      have hdd0 : d = d₀ + (d - d₀) := by omega
      let g : Fin d → ℝ := fun j ↦ ((if h : j.1 < d₀ then β₀ ⟨j.1, h⟩ else 0) - β_hat j) ^ 2
      change _ = ∑ j : Fin d, g j
      rw [Fintype.sum_equiv (finCongr hdd0) g (fun j ↦ g (Fin.cast hdd0.symm j))
        (fun j ↦ by simp [g]), Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : Fin.cast hdd0.symm (Fin.castAdd (d - d₀) j) = ⟨j.1, lt_trans j.2 hd⟩ :=
          Fin.ext rfl
        rw [hidx]
        simp [g, j.2, lt_trans j.2 hd]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hnot : ¬ (d₀ + k.1 < d₀) := by omega
        have hk : d₀ + k.1 < d := by omega
        have hidx : Fin.cast hdd0.symm (Fin.natAdd d₀ k) = ⟨d₀ + k.1, hk⟩ := Fin.ext rfl
        rw [hidx]
        simp [g, hnot, hk]

/-- Exact quadratic evaluation of `condTestErrorSeq1`:
`R^{(d)}(D^{(d)}) = σ² + ‖betaOmitted β₀ d‖² + ‖betaPad β₀ d - β_hat‖²`. -/
theorem condTestErrorSeq1_eq {d₀ d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (β_hat : EuclideanSpace ℝ (Fin d)) :
    condTestErrorSeq1 β₀ σ β_hat =
      σ ^ 2 + ‖betaOmitted β₀ d‖ ^ 2 + ‖betaPad β₀ d - β_hat‖ ^ 2 := by
  rw [condTestErrorSeq1_def]
  unfold testMeasureSeq1
  let μX := stdGaussian (EuclideanSpace ℝ (Fin d₀))
  let μZ := stdGaussian (EuclideanSpace ℝ (Fin (d - d₀)))
  let μE := gaussianReal 0 (σ ^ 2).toNNReal
  let u : EuclideanSpace ℝ (Fin d₀) :=
    WithLp.toLp 2 fun j : Fin d₀ ↦ β₀ j - if h : j.1 < d then β_hat ⟨j.1, h⟩ else 0
  let w : EuclideanSpace ℝ (Fin (d - d₀)) :=
    WithLp.toLp 2 fun k : Fin (d - d₀) ↦
      if h : d₀ + k.1 < d then -β_hat ⟨d₀ + k.1, h⟩ else 0
  have hnorm : ‖u‖ ^ 2 + ‖w‖ ^ 2 = ‖betaOmitted β₀ d‖ ^ 2 + ‖betaPad β₀ d - β_hat‖ ^ 2 :=
    (sub_testPredSeq1_eq β₀ 0 0 β_hat).2
  have hfun : (fun p : EuclideanSpace ℝ (Fin d₀) × EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦
      ((⟪β₀, p.1⟫_ℝ + p.2.2) - testPredSeq1 p.1 p.2.1 β_hat) ^ 2) =
      fun p ↦ (⟪u, p.1⟫_ℝ + ⟪w, p.2.1⟫_ℝ + p.2.2) ^ 2 := by
    funext p
    have h1 := (sub_testPredSeq1_eq β₀ p.1 p.2.1 β_hat).1
    have h2 : (⟪β₀, p.1⟫_ℝ + p.2.2) - testPredSeq1 p.1 p.2.1 β_hat =
        (⟪β₀, p.1⟫_ℝ - testPredSeq1 p.1 p.2.1 β_hat) + p.2.2 := by ring
    rw [h2, h1, add_assoc]
  rw [hfun]
  have hint_z_e : ∀ x' : EuclideanSpace ℝ (Fin d₀),
      Integrable (fun q : EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦
        (⟪u, x'⟫_ℝ + ⟪w, q.1⟫_ℝ + q.2) ^ 2) (μZ.prod μE) := fun x' ↦ by
    let c := ⟪u, x'⟫_ℝ
    have hexp : (fun q : EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦ (c + ⟪w, q.1⟫_ℝ + q.2) ^ 2) =
        fun q ↦ ((c + ⟪w, q.1⟫_ℝ) ^ 2 + 2 * (c + ⟪w, q.1⟫_ℝ) * q.2) + q.2 ^ 2 := by
      funext q; ring
    rw [hexp]
    have hA0 : Integrable (fun z : EuclideanSpace ℝ (Fin (d - d₀)) ↦ (c + ⟪w, z⟫_ℝ) ^ 2) μZ := by
      have ha : (fun z : EuclideanSpace ℝ (Fin (d - d₀)) ↦ (c + ⟪w, z⟫_ℝ) ^ 2) =
          fun z ↦ (c ^ 2 + (2 * c) * ⟪w, z⟫_ℝ) + ⟪w, z⟫_ℝ ^ 2 := by funext z; ring
      rw [ha]
      exact integrable_fun_add
        (integrable_fun_add (integrable_const _) ((integrable_inner_stdGaussian w).const_mul _))
        (integrable_inner_sq_stdGaussian w)
    have hA : Integrable (fun q : EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦ (c + ⟪w, q.1⟫_ℝ) ^ 2)
        (μZ.prod μE) := hA0.comp_fst μE
    have hB : Integrable (fun q : EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦ q.2 ^ 2) (μZ.prod μE) :=
      (memLp_id_gaussianReal 2).integrable_sq.comp_snd μZ
    have hAB : Integrable (fun q : EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦
        2 * (c + ⟪w, q.1⟫_ℝ) * q.2) (μZ.prod μE) := by
      have hm : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦
          2 * (c + ⟪w, q.1⟫_ℝ) * q.2) (μZ.prod μE) :=
        (((continuous_const.mul (continuous_const.add
          ((innerSL ℝ w).continuous.comp continuous_fst))).mul continuous_snd).aestronglyMeasurable)
      refine Integrable.mono' (integrable_fun_add hA hB) hm (ae_of_all _ fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
      nlinarith [sq_nonneg (|c + ⟪w, q.1⟫_ℝ| - |q.2|), sq_abs (c + ⟪w, q.1⟫_ℝ), sq_abs q.2]
    exact integrable_fun_add (integrable_fun_add hA hAB) hB
  have hprod_outer : Integrable
      (fun p : EuclideanSpace ℝ (Fin d₀) × EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦
        (⟪u, p.1⟫_ℝ + ⟪w, p.2.1⟫_ℝ + p.2.2) ^ 2) (μX.prod (μZ.prod μE)) := by
    have hm : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d₀) × EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦
          (⟪u, p.1⟫_ℝ + ⟪w, p.2.1⟫_ℝ + p.2.2) ^ 2) (μX.prod (μZ.prod μE)) :=
      ((((innerSL ℝ u).continuous.comp continuous_fst).add
        ((innerSL ℝ w).continuous.comp (continuous_fst.comp continuous_snd))).add
        (continuous_snd.comp continuous_snd)).pow 2 |>.aestronglyMeasurable
    have hZ0 : Integrable (fun q : EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦ 3 * ⟪w, q.1⟫_ℝ ^ 2)
        (μZ.prod μE) := ((integrable_inner_sq_stdGaussian w).const_mul 3).comp_fst μE
    have hE0 : Integrable (fun q : EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦ 3 * q.2 ^ 2)
        (μZ.prod μE) := ((memLp_id_gaussianReal 2).integrable_sq.const_mul 3).comp_snd μZ
    have hdom : Integrable
        (fun p : EuclideanSpace ℝ (Fin d₀) × EuclideanSpace ℝ (Fin (d - d₀)) × ℝ ↦
          3 * ⟪u, p.1⟫_ℝ ^ 2 + (3 * ⟪w, p.2.1⟫_ℝ ^ 2 + 3 * p.2.2 ^ 2))
        (μX.prod (μZ.prod μE)) :=
      integrable_fun_add (((integrable_inner_sq_stdGaussian u).const_mul 3).comp_fst (μZ.prod μE))
        ((integrable_fun_add hZ0 hE0).comp_snd μX)
    refine Integrable.mono' hdom hm (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (⟪u, p.1⟫_ℝ - ⟪w, p.2.1⟫_ℝ),
      sq_nonneg (⟪u, p.1⟫_ℝ - p.2.2), sq_nonneg (⟪w, p.2.1⟫_ℝ - p.2.2)]
  rw [integral_prod _ hprod_outer]
  have hinner_ze : ∀ x' : EuclideanSpace ℝ (Fin d₀),
      ∫ q : EuclideanSpace ℝ (Fin (d - d₀)) × ℝ,
        (⟪u, x'⟫_ℝ + ⟪w, q.1⟫_ℝ + q.2) ^ 2 ∂(μZ.prod μE) =
        (⟪u, x'⟫_ℝ ^ 2 + ‖w‖ ^ 2) + σ ^ 2 := fun x' ↦ by
    rw [integral_prod _ (hint_z_e x')]
    simp_rw [μE, integral_add_e_sq_gaussianReal]
    have hexp : (fun z' : EuclideanSpace ℝ (Fin (d - d₀)) ↦
        (⟪u, x'⟫_ℝ + ⟪w, z'⟫_ℝ) ^ 2 + σ ^ 2) =
        fun z' ↦ ((⟪u, x'⟫_ℝ ^ 2 + σ ^ 2) + (2 * ⟪u, x'⟫_ℝ) * ⟪w, z'⟫_ℝ) + ⟪w, z'⟫_ℝ ^ 2 := by
      funext z'; ring
    rw [hexp, integral_fun_add
      (integrable_fun_add (integrable_const _) ((integrable_inner_stdGaussian w).const_mul _))
      (integrable_inner_sq_stdGaussian w),
      integral_fun_add (integrable_const _) ((integrable_inner_stdGaussian w).const_mul _),
      integral_const, integral_const_mul, integral_inner_stdGaussian,
      integral_inner_sq_stdGaussian]
    simp; ring
  simp_rw [hinner_ze]
  rw [integral_fun_add (integrable_fun_add (integrable_inner_sq_stdGaussian u) (integrable_const _))
    (integrable_const _),
    integral_fun_add (integrable_inner_sq_stdGaussian u) (integrable_const _),
    integral_inner_sq_stdGaussian, integral_const, integral_const]
  simp
  linarith

/-- Nonnegativity of `condTestErrorSeq1`. -/
theorem condTestErrorSeq1_nonneg {d₀ d : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (β_hat : EuclideanSpace ℝ (Fin d)) :
    0 ≤ condTestErrorSeq1 β₀ σ β_hat := by
  rw [condTestErrorSeq1_eq]
  positivity

/-- Nonnegativity of `condTestErrorSeq2`. -/
theorem condTestErrorSeq2_nonneg {d₀ : ℕ} (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ)
    (β_hat : EuclideanSpace ℝ (Fin d₀)) :
    0 ≤ condTestErrorSeq2 β₀ σ β_hat := by
  rw [condTestErrorSeq2_eq]
  positivity

/-- Extended-nonnegative unconditional test error $R^{(d)} \in [0, \infty]$ under Sequence I. -/
def testErrorENNRealSeq1 (n₀ d₀ d : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal
    (condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
    ∂trainMeasureSeq1 n₀ d₀ d σ

/-- Definitional unfolding of `testErrorENNRealSeq1`. -/
theorem testErrorENNRealSeq1_def (n₀ d₀ d : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorENNRealSeq1 n₀ d₀ d β₀ σ =
      ∫⁻ ω, ENNReal.ofReal
        (condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
        ∂trainMeasureSeq1 n₀ d₀ d σ := by rfl

/-- Real-valued unconditional test error $R^{(d)}$ under Sequence I (Bochner integral). -/
def testErrorSeq1 (n₀ d₀ d : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) : ℝ :=
  ∫ ω, condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2))
    ∂trainMeasureSeq1 n₀ d₀ d σ

/-- Definitional unfolding of `testErrorSeq1`. -/
theorem testErrorSeq1_def (n₀ d₀ d : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorSeq1 n₀ d₀ d β₀ σ =
      ∫ ω, condTestErrorSeq1 β₀ σ (estimatorSeq1 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2))
        ∂trainMeasureSeq1 n₀ d₀ d σ := by rfl

/-- Extended-nonnegative unconditional test error $R_{(n)} \in [0, \infty]$ under Sequence II. -/
def testErrorENNRealSeq2 (n₀ d₀ n : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal
    (condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
    ∂trainMeasureSeq2 n₀ d₀ n σ

/-- Definitional unfolding of `testErrorENNRealSeq2`. -/
theorem testErrorENNRealSeq2_def (n₀ d₀ n : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorENNRealSeq2 n₀ d₀ n β₀ σ =
      ∫⁻ ω, ENNReal.ofReal
        (condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2)))
        ∂trainMeasureSeq2 n₀ d₀ n σ := by rfl

/-- Real-valued unconditional test error $R_{(n)}$ under Sequence II (Bochner integral). -/
def testErrorSeq2 (n₀ d₀ n : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) : ℝ :=
  ∫ ω, condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2))
    ∂trainMeasureSeq2 n₀ d₀ n σ

/-- Definitional unfolding of `testErrorSeq2`. -/
theorem testErrorSeq2_def (n₀ d₀ n : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ : ℝ) :
    testErrorSeq2 n₀ d₀ n β₀ σ =
      ∫ ω, condTestErrorSeq2 β₀ σ (estimatorSeq2 ω.1 ω.2.1 (responseVec ω.1 β₀ ω.2.2))
        ∂trainMeasureSeq2 n₀ d₀ n σ := by rfl

/-- Unconditional test error of the ridge regression estimator `ridgeEstimator X (X β₀ + e) lam`
applied to `(y, X)` under `(stdGaussianMatrix n₀ d₀).prod (noiseVecMeasure n₀ σ)`. -/
def ridgeTestError (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ lam : ℝ) : ℝ :=
  ∫ ω : Matrix (Fin n₀) (Fin d₀) ℝ × EuclideanSpace ℝ (Fin n₀),
    condTestErrorSeq2 β₀ σ (ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2) lam)
    ∂((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod (noiseVecMeasure n₀ σ))

/-- Definitional unfolding of `ridgeTestError`. -/
theorem ridgeTestError_def (n₀ d₀ : ℕ) (β₀ : EuclideanSpace ℝ (Fin d₀)) (σ lam : ℝ) :
    ridgeTestError n₀ d₀ β₀ σ lam =
      ∫ ω : Matrix (Fin n₀) (Fin d₀) ℝ × EuclideanSpace ℝ (Fin n₀),
        condTestErrorSeq2 β₀ σ (ridgeEstimator ω.1 (responseVec ω.1 β₀ ω.2) lam)
        ∂((TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod (noiseVecMeasure n₀ σ)) := by rfl

/-- For any a.e.-strongly-measurable nonnegative real function `f`, `¬ Integrable f μ` implies
`∫⁻ x, ENNReal.ofReal (f x) ∂μ = ⊤`. -/
theorem lintegral_ofReal_eq_top_of_not_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ) (hf_nn : 0 ≤ᵐ[μ] f)
    (hnot : ¬ Integrable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ⊤ := by
  by_contra hlt_top
  apply hnot
  refine ⟨hf_meas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hf_nn]
  exact lt_top_iff_ne_top.mpr hlt_top

/-! ### 4. Infinite-horizon Gaussian streams and stochastic boundedness $O_p(r_k)$ -/

/-- Sample space for Sequence I almost-sure limits: `(X, e, Z_stream)` where `Z_stream : ℕ → ℝ^{n₀}`
supplies an infinite sequence of independent $N_{n_0}(\mathbf{0}, \mathbf{I}_{n_0})$
noise-predictor columns. -/
abbrev Seq1StreamSpace (n₀ d₀ : ℕ) : Type :=
  Matrix (Fin n₀) (Fin d₀) ℝ × EuclideanSpace ℝ (Fin n₀) × (ℕ → EuclideanSpace ℝ (Fin n₀))

/-- Canonical product probability measure on `Seq1StreamSpace n₀ d₀`. -/
def seq1StreamMeasure (n₀ d₀ : ℕ) (σ : ℝ) : Measure (Seq1StreamSpace n₀ d₀) :=
  (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
    ((noiseVecMeasure n₀ σ).prod
      (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin n₀))))

/-- Definitional unfolding of `seq1StreamMeasure`. -/
theorem seq1StreamMeasure_def (n₀ d₀ : ℕ) (σ : ℝ) :
    seq1StreamMeasure n₀ d₀ σ =
      (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        ((noiseVecMeasure n₀ σ).prod
          (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin n₀)))) := by rfl

/-- `seq1StreamMeasure` is a probability measure. -/
instance isProbabilityMeasure_seq1StreamMeasure (n₀ d₀ : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (seq1StreamMeasure n₀ d₀ σ) := by
  rw [seq1StreamMeasure_def]
  infer_instance

/-- First `d - d₀` noise-predictor columns extracted from `Seq1StreamSpace`. -/
def seq1StreamZ {n₀ d₀ : ℕ} (ω : Seq1StreamSpace n₀ d₀) (d : ℕ) :
    Matrix (Fin n₀) (Fin (d - d₀)) ℝ :=
  Matrix.of fun i j ↦ ω.2.2 j.1 i

/-- Definitional unfolding of `seq1StreamZ`. -/
theorem seq1StreamZ_def {n₀ d₀ : ℕ} (ω : Seq1StreamSpace n₀ d₀) (d : ℕ) :
    seq1StreamZ ω d = Matrix.of fun i j ↦ ω.2.2 j.1 i := by rfl

/-- Entrywise evaluation of `seq1StreamZ`. -/
@[simp, grind =] theorem seq1StreamZ_apply {n₀ d₀ : ℕ} (ω : Seq1StreamSpace n₀ d₀) (d : ℕ)
    (i : Fin n₀) (j : Fin (d - d₀)) :
    seq1StreamZ ω d i j = ω.2.2 j.1 i := by rfl

/-- Sample space for Sequence II almost-sure limits: `(X, e, W_stream)` where
`W_stream : ℕ → ℝ^{d₀}` supplies an infinite sequence of independent
$N_{d_0}(\mathbf{0}, \mathbf{I}_{d_0})$ noise-observation rows. -/
abbrev Seq2StreamSpace (n₀ d₀ : ℕ) : Type :=
  Matrix (Fin n₀) (Fin d₀) ℝ × EuclideanSpace ℝ (Fin n₀) × (ℕ → EuclideanSpace ℝ (Fin d₀))

/-- Canonical product probability measure on `Seq2StreamSpace n₀ d₀`. -/
def seq2StreamMeasure (n₀ d₀ : ℕ) (σ : ℝ) : Measure (Seq2StreamSpace n₀ d₀) :=
  (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
    ((noiseVecMeasure n₀ σ).prod
      (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d₀))))

/-- Definitional unfolding of `seq2StreamMeasure`. -/
theorem seq2StreamMeasure_def (n₀ d₀ : ℕ) (σ : ℝ) :
    seq2StreamMeasure n₀ d₀ σ =
      (TauCeti.Probability.stdGaussianMatrix n₀ d₀).prod
        ((noiseVecMeasure n₀ σ).prod
          (Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin d₀)))) := by rfl

/-- `seq2StreamMeasure` is a probability measure. -/
instance isProbabilityMeasure_seq2StreamMeasure (n₀ d₀ : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (seq2StreamMeasure n₀ d₀ σ) := by
  rw [seq2StreamMeasure_def]
  infer_instance

/-- First `n - n₀` noise-observation rows extracted from `Seq2StreamSpace`. -/
def seq2StreamW {n₀ d₀ : ℕ} (ω : Seq2StreamSpace n₀ d₀) (n : ℕ) :
    Matrix (Fin (n - n₀)) (Fin d₀) ℝ :=
  Matrix.of fun i j ↦ ω.2.2 i.1 j

/-- Definitional unfolding of `seq2StreamW`. -/
theorem seq2StreamW_def {n₀ d₀ : ℕ} (ω : Seq2StreamSpace n₀ d₀) (n : ℕ) :
    seq2StreamW ω n = Matrix.of fun i j ↦ ω.2.2 i.1 j := by rfl

/-- Entrywise evaluation of `seq2StreamW`. -/
@[simp, grind =] theorem seq2StreamW_apply {n₀ d₀ : ℕ} (ω : Seq2StreamSpace n₀ d₀) (n : ℕ)
    (i : Fin (n - n₀)) (j : Fin d₀) :
    seq2StreamW ω n i j = ω.2.2 i.1 j := by rfl

/-- Characterization of `ProbabilityTheory.IsBigOInProbabilityAt` for normed-space-valued random
variables `X k : Ω k → E` in terms of `‖X k ω‖`. -/
theorem isBigOInProbabilityAt_norm_iff {ι E : Type*} [SeminormedAddCommGroup E] {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {l : Filter ι} {P : ∀ k, Measure (Ω k)}
    {X : ∀ k, Ω k → E} {r : ι → ℝ} :
    IsBigOInProbabilityAt l P (fun k ω ↦ ‖X k ω‖) r ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ k in l, (P k).real {ω | C * |r k| < ‖X k ω‖} < ε := by
  rw [isBigOInProbabilityAt_iff]
  simp only [abs_norm]
  constructor
  · intro h ε hε
    rcases h (ε / 2) (half_pos hε) with ⟨M, hM, hev⟩
    exact ⟨M, hM, hev.mono fun k hk ↦ hk.trans_lt (half_lt_self hε)⟩
  · intro h ε hε
    rcases h ε hε with ⟨C, hC, hev⟩
    exact ⟨C, hC, hev.mono fun k hk ↦ hk.le⟩

end Papers.arxiv_2408_07914
