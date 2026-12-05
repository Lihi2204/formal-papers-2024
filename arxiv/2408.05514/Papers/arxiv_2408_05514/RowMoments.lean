module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.Moments
public import Papers.arxiv_2408_05514.WickFourMoments

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance


/-!
# Auxiliary Row Sums and Elliptical Four-Coordinate Moment Reduction

Formalizes the auxiliary coordinate variables `coordY` and normalized row sums `rowW`, their
mean-zero property, exact variance formula, asymptotic variance equivalence to `σ_{n,1}²`, and the
elliptical four-coordinate mixed-moment reduction to `gaussCoordSum`.

## Main declarations

* `coordY`, `rowW`, `rowW_eq_sum_coordY`, `integral_rowW_eq_zero`, `variance_rowW_eq`,
  `tendsto_var_rowW_div_sigmaSq1`: auxiliary variables `y_{i,j}` and `w_i`, exact variance
  formula (`eqn:correction_motivation`), and asymptotic equivalence (`eqn:sig1equiv`).
* `integrable_obsVec_four_coord_prod`, `integral_obsVec_four_coord_prod`,
  `sum_integral_obsVec_four_coord_prod`: polar reduction for four-coordinate mixed elliptical
  moments (`eqn:applyIsserlis`).

## Source correspondence

Formalizes `eqn:correction_motivation`, `eqn:sig1equiv`, `eqn:yjdef`, and `eqn:applyIsserlis`
in `JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. Auxiliary Variables `coordY` and `rowW`, Mean Zero, Variance, and Equivalence -/

section CoordYAndRowW

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*}

/-- Auxiliary coordinate variable `y_{i,j} = (1 / 3) * x_{i,j}^4 - 2 * x_{i,j}^2`. -/
def coordY (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
    (ξ : ∀ k, Fin (n k) → Ω k → ℝ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) (ω : Ω k) : ℝ :=
  (1 / 3 : ℝ) * obsVec S u ξ k i ω j ^ 4 - 2 * obsVec S u ξ k i ω j ^ 2

theorem coordY_def (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
    (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) :
    coordY S u ξ k i j =
      fun ω ↦ (1 / 3 : ℝ) * obsVec S u ξ k i ω j ^ 4 - 2 * obsVec S u ξ k i ω j ^ 2 := by
  rfl

@[simp, grind =]
theorem coordY_apply (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
    (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) (ω : Ω k) :
    coordY S u ξ k i j ω =
      (1 / 3 : ℝ) * obsVec S u ξ k i ω j ^ 4 - 2 * obsVec S u ξ k i ω j ^ 2 := by
  rfl

/-- Centered normalized row sum
`w_i = (√p)⁻¹ * ∑ j, ((1 / 3) * (x_{i,j}^4 - E[x_{i,j}^4]) - 2 * (x_{i,j}^2 - 1))`. -/
def rowW [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
    (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (k : ℕ) (i : Fin (n k)) (ω : Ω k) : ℝ :=
  (√(p k : ℝ))⁻¹ * ∑ j : Fin (p k),
    ((1 / 3 : ℝ) * (obsVec S u ξ k i ω j ^ 4 - ∫ ω', obsVec S u ξ k i ω' j ^ 4 ∂P k) -
      2 * (obsVec S u ξ k i ω j ^ 2 - 1))

theorem rowW_def [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
    (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (k : ℕ) (i : Fin (n k)) :
    rowW P S u ξ k i = fun ω ↦ (√(p k : ℝ))⁻¹ * ∑ j : Fin (p k),
      ((1 / 3 : ℝ) * (obsVec S u ξ k i ω j ^ 4 - ∫ ω', obsVec S u ξ k i ω' j ^ 4 ∂P k) -
        2 * (obsVec S u ξ k i ω j ^ 2 - 1)) := by
  rfl

@[simp, grind =]
theorem rowW_apply [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    (S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ)
    (u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1)
    (ξ : ∀ k, Fin (n k) → Ω k → ℝ) (k : ℕ) (i : Fin (n k)) (ω : Ω k) :
    rowW P S u ξ k i ω = (√(p k : ℝ))⁻¹ * ∑ j : Fin (p k),
      ((1 / 3 : ℝ) * (obsVec S u ξ k i ω j ^ 4 - ∫ ω', obsVec S u ξ k i ω' j ^ 4 ∂P k) -
        2 * (obsVec S u ξ k i ω j ^ 2 - 1)) := by
  rfl

section NullArrayRowW

variable [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma memLp_of_integrable_abs_pow_hm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {k : ℕ} (hk : 0 < k) (hf_meas : AEStronglyMeasurable f μ)
    (hf_int : Integrable (fun ω ↦ |f ω| ^ k) μ) : MemLp f (k : ℝ≥0∞) μ := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hk0 hktop hf_meas, ENNReal.toReal_natCast]
  have hlt : ∫⁻ ω, ‖f ω‖ₑ ^ (k : ℝ) ∂μ < ⊤ := by
    have heq : (fun ω ↦ ‖f ω‖ₑ ^ (k : ℝ)) = fun ω ↦ ENNReal.ofReal (|f ω| ^ k) := funext fun ω ↦ by
      rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_pow (abs_nonneg _)]
    rw [heq]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦
      pow_nonneg (abs_nonneg _) k)).mp hf_int.hasFiniteIntegral
  exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).mpr hlt

theorem tendsto_sum_zero_hm {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s')).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma aemeasurable_xi_zero_hm (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    AEMeasurable (ξ k ⟨0, h.n_pos k⟩) (P k) :=
  (h.xi_memLp k).aestronglyMeasurable.aemeasurable

private lemma integrable_xi_zero_pow_two_mul_hm (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {m : ℕ} (hm : m ≤ 8) :
    Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ (2 * m)) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have h2m : ((2 * m : ℕ) : ℝ≥0∞) ≤ 16 := by exact_mod_cast (by omega : 2 * m ≤ 16)
    refine ((h.xi_memLp k).mono_exponent h2m |>.integrable_norm_pow (by omega)).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (h.xi_nonneg k _ ω)]

theorem ellipticalRatio_one_eq_hm (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 1 = 1 := by
  rw [ellipticalRatio_def, mul_one, h.xi_sq_integral k,
    integral_norm_pow_two_mul_stdGaussian (h.p_pos k) 1]
  simp [(Nat.cast_pos.mpr (h.p_pos k)).ne']

private lemma aemeasurable_obsVec_coord (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) :
    AEMeasurable (fun ω ↦ obsVec S u ξ k i ω j) (P k) :=
  (EuclideanSpace.proj j).continuous.measurable.comp_aemeasurable (h.aemeasurable_obsVec k i)

private lemma memLp_obsVec_coord_pow (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) {d m : ℕ} (hm : 0 < m) (hdm : d * m ≤ 16) :
    MemLp (fun ω ↦ obsVec S u ξ k i ω j ^ d) (m : ℝ≥0∞) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hmeas : AEStronglyMeasurable (fun ω ↦ obsVec S u ξ k i ω j ^ d) (P k) :=
    ((aemeasurable_obsVec_coord h k i j).pow_const d).aestronglyMeasurable
  by_cases hd : d = 0
  · subst hd
    simpa only [pow_zero] using memLp_const (1 : ℝ)
  · have hdm_pos : 0 < d * m := Nat.mul_pos (Nat.pos_of_ne_zero hd) hm
    have hle : ((d * m : ℕ) : ℝ≥0∞) ≤ 16 := by exact_mod_cast hdm
    have hnorm_int : Integrable (fun ω ↦ ‖obsVec S u ξ k i ω‖ ^ (d * m)) (P k) :=
      ((h.memLp_obsVec k i).mono_exponent hle).integrable_norm_pow hdm_pos.ne'
    have hint : Integrable (fun ω ↦ |obsVec S u ξ k i ω j ^ d| ^ m) (P k) :=
      hnorm_int.mono' ((continuous_abs.pow m).comp_aestronglyMeasurable hmeas)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_abs, abs_pow, ← pow_mul]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (PiLp.norm_apply_le (obsVec S u ξ k i ω) j) (d * m))
    exact memLp_of_integrable_abs_pow_hm hm hmeas hint

private lemma integrable_obsVec_coord_pow (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) {d : ℕ} (hd : d ≤ 16) :
    Integrable (fun ω ↦ obsVec S u ξ k i ω j ^ d) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hm := memLp_obsVec_coord_pow h k i j (d := d) (m := 1) (by decide) (by omega)
  exact (by simpa only [Nat.cast_one] using hm :
    MemLp (fun ω ↦ obsVec S u ξ k i ω j ^ d) 1 (P k)).integrable le_rfl

private lemma memLp_finset_sum_hm {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {p : ℝ≥0∞} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_memLp_pow_hm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {m : ℕ} (hm : 0 < m) (hf : MemLp f (m : ℝ≥0∞) μ) :
    Integrable (fun ω ↦ f ω ^ m) μ :=
  (hf.integrable_norm_pow hm.ne').mono' (hf.aestronglyMeasurable.pow m)
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])

/-- `coordY S u ξ k i j` is `AE` measurable under `P k`. -/
theorem aemeasurable_coordY (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) :
    AEMeasurable (coordY S u ξ k i j) (P k) := by
  rw [coordY_def]
  exact (((aemeasurable_obsVec_coord h k i j).pow_const 4).const_mul _).sub
    (((aemeasurable_obsVec_coord h k i j).pow_const 2).const_mul _)

/-- `coordY S u ξ k i j` belongs to `L⁴(P k)`. -/
theorem memLp_coordY_four (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) :
    MemLp (coordY S u ξ k i j) 4 (P k) := by
  rw [coordY_def]
  have h4 : MemLp (fun ω ↦ obsVec S u ξ k i ω j ^ 4) 4 (P k) :=
    memLp_obsVec_coord_pow h k i j (by decide) (by decide)
  have h2 : MemLp (fun ω ↦ obsVec S u ξ k i ω j ^ 2) 4 (P k) :=
    memLp_obsVec_coord_pow h k i j (by decide) (by decide)
  exact (h4.const_mul (1 / 3 : ℝ)).sub (h2.const_mul 2)

/-- `coordY S u ξ k i j` belongs to `L²(P k)`. -/
theorem memLp_coordY_two (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) :
    MemLp (coordY S u ξ k i j) 2 (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  exact (memLp_coordY_four h k i j).mono_exponent (by norm_num)

/-- When `S k j j = 1`, `E[y_{i,j}] = r_2 - 2`. -/
theorem integral_coordY (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) (hjj : S k j j = 1) :
    ∫ ω, coordY S u ξ k i j ω ∂P k =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 2 := by
  have h4 := integrable_obsVec_coord_pow h k i j (d := 4) (by decide)
  have h2 := integrable_obsVec_coord_pow h k i j (d := 2) (by decide)
  simp_rw [coordY_apply]
  rw [integral_sub (h4.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
    integral_obsVec_coord_pow_four h k i j, integral_obsVec_coord_sq h k i j, hjj]
  ring

/-- Pointwise identity
`y_{i,j} + 2 - r_2 = (1 / 3) * (x_{i,j}^4 - E[x_{i,j}^4]) - 2 * (x_{i,j}^2 - 1)`
when `S k j j = 1`. -/
theorem coordY_add_two_sub_eq (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j : Fin (p k)) (hjj : S k j j = 1) (ω : Ω k) :
    coordY S u ξ k i j ω + 2 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 =
      (1 / 3 : ℝ) * (obsVec S u ξ k i ω j ^ 4 - ∫ ω', obsVec S u ξ k i ω' j ^ 4 ∂P k) -
        2 * (obsVec S u ξ k i ω j ^ 2 - 1) := by
  rw [coordY_apply, integral_obsVec_coord_pow_four h k i j, hjj]
  ring

/-- Expression of `rowW` in terms of `coordY` when `S k` has unit diagonal entries. -/
theorem rowW_eq_sum_coordY (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (hdiag : ∀ j, S k j j = 1) (i : Fin (n k)) (ω : Ω k) :
    rowW P S u ξ k i ω = (√(p k : ℝ))⁻¹ * ∑ j : Fin (p k),
      (coordY S u ξ k i j ω + 2 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) := by
  rw [rowW_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (coordY_add_two_sub_eq h k i j (hdiag j) ω).symm

/-- `rowW P S u ξ k i` belongs to `L⁴(P k)`. -/
theorem memLp_rowW_four (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) : MemLp (rowW P S u ξ k i) 4 (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  rw [rowW_def]
  refine MemLp.const_mul ?_ _
  refine memLp_finset_sum_hm Finset.univ fun j _ ↦ ?_
  exact (((memLp_obsVec_coord_pow h k i j (d := 4) (m := 4) (by decide) (by decide)).sub
    (memLp_const _)).const_mul _).sub
    (((memLp_obsVec_coord_pow h k i j (d := 2) (m := 4) (by decide) (by decide)).sub
      (memLp_const _)).const_mul _)

/-- `rowW P S u ξ k i` belongs to `L²(P k)`. -/
theorem memLp_rowW_two (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) : MemLp (rowW P S u ξ k i) 2 (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  exact (memLp_rowW_four h k i).mono_exponent (by norm_num)

/-- `rowW P S u ξ k i` is `AE` measurable under `P k`. -/
theorem aemeasurable_rowW (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) : AEMeasurable (rowW P S u ξ k i) (P k) :=
  (memLp_rowW_two h k i).aestronglyMeasurable.aemeasurable

/-- The row sums `rowW P S u ξ k i` are mutually independent across `i : Fin (n k)`. -/
theorem iIndepFun_rowW (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    iIndepFun (rowW P S u ξ k) (P k) := by
  let g : Fin (n k) → EuclideanSpace ℝ (Fin (p k)) → ℝ := fun i x ↦
    (√(p k : ℝ))⁻¹ * ∑ j : Fin (p k),
      ((1 / 3 : ℝ) * (x j ^ 4 - ∫ ω', obsVec S u ξ k i ω' j ^ 4 ∂P k) - 2 * (x j ^ 2 - 1))
  have hg : ∀ i, Measurable (g i) := fun i ↦
    measurable_const.mul <| Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_const.mul (((EuclideanSpace.proj j).continuous.pow 4).measurable.sub
        measurable_const)).sub
        (measurable_const.mul (((EuclideanSpace.proj j).continuous.pow 2).measurable.sub
          measurable_const)))
  exact (h.iIndepFun_obsVec k).comp g hg

/-- Each `rowW P S u ξ k i` is identically distributed with `rowW P S u ξ k ⟨0, h.n_pos k⟩`. -/
theorem identDistrib_rowW (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) :
    IdentDistrib (rowW P S u ξ k i) (rowW P S u ξ k ⟨0, h.n_pos k⟩) (P k) (P k) := by
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  let g : EuclideanSpace ℝ (Fin (p k)) → ℝ := fun x ↦
    (√(p k : ℝ))⁻¹ * ∑ j : Fin (p k),
      ((1 / 3 : ℝ) * (x j ^ 4 - ∫ ω', obsVec S u ξ k i₀ ω' j ^ 4 ∂P k) - 2 * (x j ^ 2 - 1))
  have hg : Measurable g :=
    measurable_const.mul <| Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_const.mul (((EuclideanSpace.proj j).continuous.pow 4).measurable.sub
        measurable_const)).sub
        (measurable_const.mul (((EuclideanSpace.proj j).continuous.pow 2).measurable.sub
          measurable_const)))
  have hmean (j : Fin (p k)) :
      ∫ ω', obsVec S u ξ k i ω' j ^ 4 ∂P k = ∫ ω', obsVec S u ξ k i₀ ω' j ^ 4 ∂P k :=
    ((h.identDistrib_obsVec k i).comp
      ((EuclideanSpace.proj j).continuous.pow 4).measurable).integral_eq
  have hi : rowW P S u ξ k i = g ∘ obsVec S u ξ k i := funext fun ω ↦ by
    simp only [Function.comp_apply, rowW_apply, g, hmean]
  have hi₀ : rowW P S u ξ k i₀ = g ∘ obsVec S u ξ k i₀ := funext fun ω ↦ by
    simp only [Function.comp_apply, rowW_apply, g]
  rw [hi, hi₀]
  exact (h.identDistrib_obsVec k i).comp hg

/-- When `S k` has unit diagonal entries, `E[rowW P S u ξ k i] = 0`. -/
theorem integral_rowW_eq_zero (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (hdiag : ∀ j, S k j j = 1) (i : Fin (n k)) :
    ∫ ω, rowW P S u ξ k i ω ∂P k = 0 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (p k))),
      Integrable (fun ω ↦ coordY S u ξ k i j ω + 2 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) (P k) := fun j _ ↦
    ((memLp_coordY_two h k i j).integrable one_le_two).add (integrable_const _) |>.sub
      (integrable_const _)
  have hrow_eq : rowW P S u ξ k i = fun ω ↦ (√(p k : ℝ))⁻¹ * ∑ j : Fin (p k),
      (coordY S u ξ k i j ω + 2 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) :=
    funext fun ω ↦ rowW_eq_sum_coordY h k hdiag i ω
  rw [hrow_eq, integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ hint]
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin (p k))),
      ∫ ω, (coordY S u ξ k i j ω + 2 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) ∂P k = 0 := fun j _ ↦ by
    have hj : Integrable (coordY S u ξ k i j) (P k) :=
      (memLp_coordY_two h k i j).integrable one_le_two
    have hc2 : Integrable (fun _ : Ω k ↦ (2 : ℝ)) (P k) := integrable_const _
    have hcr : Integrable (fun _ : Ω k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2)
        (P k) := integrable_const _
    have hjc : Integrable (fun ω ↦ coordY S u ξ k i j ω + 2) (P k) := hj.add hc2
    rw [show (∫ ω, (coordY S u ξ k i j ω + 2 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) ∂P k) =
        (∫ ω, (coordY S u ξ k i j ω + 2) ∂P k) -
          ∫ ω, ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ∂P k from integral_sub hjc hcr,
      show (∫ ω, (coordY S u ξ k i j ω + 2) ∂P k) =
        (∫ ω, coordY S u ξ k i j ω ∂P k) + ∫ ω, (2 : ℝ) ∂P k from integral_add hj hc2,
      integral_coordY h k i j (hdiag j), integral_const, integral_const, probReal_univ, one_smul]
    ring
  rw [Finset.sum_eq_zero hzero, mul_zero]

theorem cov_coordY_hm (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (hdiag : ∀ j, S k j j = 1) (i : Fin (n k)) (j l : Fin (p k)) :
    cov[coordY S u ξ k i j, coordY S u ξ k i l; P k] =
      (8 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 / 3) *
          corrMatrix (S k) j l ^ 4 +
        8 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 +
          ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
          2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3) *
          corrMatrix (S k) j l ^ 2 +
        (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 -
          4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
          ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 +
          8 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 4) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hR_eq : corrMatrix (S k) = S k := corrMatrix_eq_self_of_diag_eq_one hdiag
  have hS_symm : (S k).IsSymm := (h.sigma_posSemidef k).isHermitian.isSymm
  let r := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩)
  let F : Fin (p k) → Ω k → ℝ := fun m ω ↦ obsVec S u ξ k i ω m ^ 4
  let G : Fin (p k) → Ω k → ℝ := fun m ω ↦ obsVec S u ξ k i ω m ^ 2
  have hF (m : Fin (p k)) : MemLp (F m) 2 (P k) :=
    memLp_obsVec_coord_pow h k i m (d := 4) (m := 2) (by decide) (by decide)
  have hG (m : Fin (p k)) : MemLp (G m) 2 (P k) :=
    memLp_obsVec_coord_pow h k i m (d := 2) (m := 2) (by decide) (by decide)
  have hcy (m : Fin (p k)) :
      coordY S u ξ k i m = fun ω ↦ (1 / 3 : ℝ) * F m ω - 2 * G m ω :=
    funext fun _ ↦ rfl
  have hf1 (m : Fin (p k)) : MemLp (fun ω ↦ (1 / 3 : ℝ) * F m ω) 2 (P k) := (hF m).const_mul _
  have hg2 (m : Fin (p k)) : MemLp (fun ω ↦ (2 : ℝ) * G m ω) 2 (P k) := (hG m).const_mul _
  have hsub_l : MemLp (fun ω ↦ (1 / 3 : ℝ) * F l ω - 2 * G l ω) 2 (P k) := (hf1 l).sub (hg2 l)
  have hL : ∀ (a b c : Ω k → ℝ), MemLp a 2 (P k) → MemLp b 2 (P k) → MemLp c 2 (P k) →
      cov[fun ω ↦ a ω - b ω, c; P k] = cov[a, c; P k] - cov[b, c; P k] := fun a b c ha hb hc ↦
    covariance_sub_left ha hb hc
  have hR : ∀ (a b c : Ω k → ℝ), MemLp a 2 (P k) → MemLp b 2 (P k) → MemLp c 2 (P k) →
      cov[a, fun ω ↦ b ω - c ω; P k] = cov[a, b; P k] - cov[a, c; P k] := fun a b c ha hb hc ↦
    covariance_sub_right ha hb hc
  rw [hcy j, hcy l, hL _ _ _ (hf1 j) (hg2 j) hsub_l, hR _ _ _ (hf1 j) (hf1 l) (hg2 l),
    hR _ _ _ (hg2 j) (hf1 l) (hg2 l),
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right]
  have hFF : cov[F j, F l; P k] =
      r 4 * (72 * S k j l ^ 2 + 24 * S k j l ^ 4) + 9 * (r 4 - r 2 ^ 2) := by
    simpa only [F, r, hdiag j, hdiag l, mul_one, one_pow] using
      cov_obsVec_pow_four_pow_four h k i j l
  have hGG : cov[G j, G l; P k] = 2 * r 2 * S k j l ^ 2 + (r 2 - 1) := by
    simpa only [G, r, hdiag j, hdiag l, mul_one] using cov_obsVec_sq_sq h k i j l
  have hGF : cov[G j, F l; P k] = 12 * r 3 * S k l j ^ 2 + 3 * (r 3 - r 2) := by
    simpa only [F, G, r, hdiag j, hdiag l, mul_one, one_pow] using
      cov_obsVec_sq_pow_four h k i l j
  have hFG : cov[F j, G l; P k] = 12 * r 3 * S k j l ^ 2 + 3 * (r 3 - r 2) := by
    rw [covariance_comm]
    simpa only [F, G, r, hdiag j, hdiag l, mul_one, one_pow] using
      cov_obsVec_sq_pow_four h k i j l
  have hsjl : S k l j = S k j l := hS_symm.apply j l
  rw [hFF, hGG, hGF, hFG, hsjl, hR_eq]
  dsimp only [r]; ring

/-- Exact variance of `rowW` under unit-diagonal scatter (`eqn:correction_motivation`). -/
theorem variance_rowW_eq (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (hdiag : ∀ j, S k j j = 1) (i : Fin (n k)) :
    Var[rowW P S u ξ k i; P k] =
      (p k : ℝ)⁻¹ *
        ((8 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 / 3) *
            matEntryL4Pow (corrMatrix (S k)) +
          8 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 +
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
            2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3) *
            matEntryL2Sq (corrMatrix (S k))) +
      (p k : ℝ) *
        (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 -
          4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
          ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 +
          8 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 4) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  let r := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩)
  let R := corrMatrix (S k)
  let c : ℝ := ∑ j : Fin (p k),
    ((1 / 3 : ℝ) * ∫ ω', obsVec S u ξ k i ω' j ^ 4 ∂P k - 2)
  have hrow_eq : rowW P S u ξ k i =
      fun ω ↦ (√(p k : ℝ))⁻¹ * ((∑ j : Fin (p k), coordY S u ξ k i j ω) - c) := by
    ext ω
    rw [rowW_apply]
    congr 1
    simp only [coordY_apply, c, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_mem : MemLp (fun ω ↦ ∑ j : Fin (p k), coordY S u ξ k i j ω) 2 (P k) :=
    memLp_finset_sum_hm Finset.univ fun j _ ↦ memLp_coordY_two h k i j
  rw [hrow_eq, variance_const_mul, inv_pow, Real.sq_sqrt hp_pos.le,
    variance_sub_const hsum_mem.aestronglyMeasurable,
    variance_fun_sum (fun j ↦ memLp_coordY_two h k i j)]
  simp_rw [cov_coordY_hm h k hdiag i, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← matEntryL4Pow_def, ← matEntryL2Sq_def]
  change (p k : ℝ)⁻¹ *
      ((8 * r 4 / 3) * matEntryL4Pow R + 8 * (r 4 + r 2 - 2 * r 3) * matEntryL2Sq R +
        (p k : ℝ) * ((p k : ℝ) * (r 4 - 4 * r 3 - r 2 ^ 2 + 8 * r 2 - 4))) = _
  field_simp [hp_pos.ne']
  ring

/-- Asymptotic variance equivalence `Var[rowW] / σ_{n,1}² → 1` under unit-diagonal scatter
(`eqn:sig1equiv`). -/
theorem tendsto_var_rowW_div_sigmaSq1 (h : IsEllipticalNullArray n p P S u ξ τ)
    (hdiag : ∀ k j, S k j j = 1) :
    Tendsto (fun k ↦ Var[rowW P S u ξ k ⟨0, h.n_pos k⟩; P k] / sigmaSq1 (S k)) atTop (𝓝 1) := by
  have hr4 := tendsto_ellipticalRatio_one h 4 (by decide)
  have hmid : Tendsto (fun k ↦ 3 *
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 +
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
        2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3) *
      (matEntryL2Sq (corrMatrix (S k)) / matEntryL4Pow (corrMatrix (S k)))) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k ↦ 3 *
        (p k : ℝ) ^ (3 / 4 : ℝ) *
          ((ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 - 1) +
            (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) -
            2 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 - 1))) atTop (𝓝 0) := by
      have hsub := ((tendsto_ellipticalRatio_sub_one h 4 (by decide)).add
        (tendsto_ellipticalRatio_sub_one h 2 (by decide))).sub
        ((tendsto_ellipticalRatio_sub_one h 3 (by decide)).const_mul 2)
      have hsub' := hsub.const_mul 3
      norm_num at hsub'
      refine hsub'.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only; ring
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [norm_zero] using hdiff.norm)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hp1 : (1 : ℝ) ≤ p k := Nat.one_le_cast.mpr (h.p_pos k)
    have hL4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) :=
      lt_of_lt_of_le hp_pos (card_le_matEntryL4Pow_corrMatrix (S k))
    have hl2_ratio : matEntryL2Sq (corrMatrix (S k)) / matEntryL4Pow (corrMatrix (S k)) ≤
        (p k : ℝ) ^ (3 / 4 : ℝ) := by
      have h1 : matEntryL2Sq (corrMatrix (S k)) / matEntryL4Pow (corrMatrix (S k)) ≤
          √(p k : ℝ) :=
        (div_le_iff₀ hL4_pos).mpr (matEntryL2Sq_corrMatrix_le_sqrt_mul_l4Pow (S k))
      have h2 : √(p k : ℝ) ≤ (p k : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      exact h1.trans h2
    have hcomb_eq : ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 +
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
        2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 =
        (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 - 1) +
          (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) -
          2 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 - 1) := by
      ring
    rw [hcomb_eq, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (div_nonneg (matEntryL2Sq_nonneg _) hL4_pos.le),
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (Real.rpow_pos_of_pos hp_pos _)]
    calc 3 * |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 - 1 +
          (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) -
          2 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 - 1)| *
          (matEntryL2Sq (corrMatrix (S k)) / matEntryL4Pow (corrMatrix (S k)))
        ≤ 3 * |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 - 1 +
            (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) -
            2 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 - 1)| *
            (p k : ℝ) ^ (3 / 4 : ℝ) := by gcongr
      _ = 3 * (p k : ℝ) ^ (3 / 4 : ℝ) *
            |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 - 1 +
              (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) -
              2 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 - 1)| := by ring
  have htail : Tendsto (fun k ↦ (p k : ℝ) *
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 -
        4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 ^ 2 +
        8 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 4) / sigmaSq1 (S k))
      atTop (𝓝 0) := by
    have hnorm := ((tendsto_ellipticalRatio_four_comb_zero h).const_mul (3 / 8 : ℝ)).norm
    rw [mul_zero, norm_zero] at hnorm
    refine squeeze_zero_norm (fun k ↦ ?_) hnorm
    have hsig : (8 / 3 : ℝ) ≤ sigmaSq1 (S k) := eight_div_three_le_sigmaSq1 (h.p_pos k) (S k)
    have hsig_pos : 0 < sigmaSq1 (S k) := by linarith
    have hinv_le : (sigmaSq1 (S k))⁻¹ ≤ (3 / 8 : ℝ) :=
      ((inv_le_inv₀ hsig_pos (by norm_num)).mpr hsig).trans_eq (by norm_num)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hsig_pos, div_eq_mul_inv, mul_comm,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]
    exact mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have htot := (hr4.add hmid).add htail
  rw [add_zero, add_zero] at htot
  refine htot.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [variance_rowW_eq h k (hdiag k) ⟨0, h.n_pos k⟩, sigmaSq1_def]
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hL4_pos : 0 < matEntryL4Pow (corrMatrix (S k)) :=
    lt_of_lt_of_le hp_pos (card_le_matEntryL4Pow_corrMatrix (S k))
  field_simp [hp_pos.ne', hL4_pos.ne']

end NullArrayRowW

end CoordYAndRowW

/-! ### 2. Elliptical 4-Coordinate Mixed-Moment Reduction (`eqn:applyIsserlis`) -/

section EllipticalFourCoordBridge

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

/-- Any four-coordinate product `x_{i,j₁}^{k₁} * x_{i,j₂}^{k₂} * x_{i,j₃}^{k₃} * x_{i,j₄}^{k₄}`
of total degree `k₁ + k₂ + k₃ + k₄ ≤ 16` is integrable under `P k`. -/
theorem integrable_obsVec_four_coord_prod (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j₁ j₂ j₃ j₄ : Fin (p k)) {k₁ k₂ k₃ k₄ : ℕ}
    (hk_le : k₁ + k₂ + k₃ + k₄ ≤ 16) :
    Integrable (fun ω ↦
      obsVec S u ξ k i ω j₁ ^ k₁ * obsVec S u ξ k i ω j₂ ^ k₂ *
        obsVec S u ξ k i ω j₃ ^ k₃ * obsVec S u ξ k i ω j₄ ^ k₄) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let D : ℕ := k₁ + k₂ + k₃ + k₄
  have hmeas : AEStronglyMeasurable (fun ω ↦
      obsVec S u ξ k i ω j₁ ^ k₁ * obsVec S u ξ k i ω j₂ ^ k₂ *
        obsVec S u ξ k i ω j₃ ^ k₃ * obsVec S u ξ k i ω j₄ ^ k₄) (P k) :=
    ((((aemeasurable_obsVec_coord h k i j₁).pow_const k₁).mul
      ((aemeasurable_obsVec_coord h k i j₂).pow_const k₂)).mul
      ((aemeasurable_obsVec_coord h k i j₃).pow_const k₃)).mul
      ((aemeasurable_obsVec_coord h k i j₄).pow_const k₄) |>.aestronglyMeasurable
  have hnorm_int : Integrable (fun ω ↦ ‖obsVec S u ξ k i ω‖ ^ D) (P k) := by
    by_cases hD : D = 0
    · simp [hD]
    · have hD_le : (D : ℝ≥0∞) ≤ 16 := by exact_mod_cast hk_le
      exact ((h.memLp_obsVec k i).mono_exponent hD_le).integrable_norm_pow hD
  refine hnorm_int.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (obsVec S u ξ k i ω) j₁) k₁
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (obsVec S u ξ k i ω) j₂) k₂
  have h3 := pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (obsVec S u ξ k i ω) j₃) k₃
  have h4 := pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (obsVec S u ξ k i ω) j₄) k₄
  have hp12 := mul_le_mul h1 h2 (by positivity) (by positivity)
  have hp123 := mul_le_mul hp12 h3 (by positivity) (by positivity)
  refine (mul_le_mul hp123 h4 (by positivity) (by positivity)).trans_eq ?_
  simp only [D, pow_add]

/-- Single-tuple polar reduction of a four-coordinate mixed moment (`eqn:applyIsserlis`). -/
theorem integral_obsVec_four_coord_prod (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) (j₁ j₂ j₃ j₄ : Fin (p k)) {k₁ k₂ k₃ k₄ : ℕ}
    (heven : Even (k₁ + k₂ + k₃ + k₄)) (hle : k₁ + k₂ + k₃ + k₄ ≤ 16) :
    ∫ ω, obsVec S u ξ k i ω j₁ ^ k₁ * obsVec S u ξ k i ω j₂ ^ k₂ *
        obsVec S u ξ k i ω j₃ ^ k₃ * obsVec S u ξ k i ω j₄ ^ k₄ ∂P k =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) ((k₁ + k₂ + k₃ + k₄) / 2) *
        ∫ z : EuclideanSpace ℝ (Fin (p k)),
          ((CFC.sqrt (S k)).toEuclideanLin z j₁) ^ k₁ *
            ((CFC.sqrt (S k)).toEuclideanLin z j₂) ^ k₂ *
            ((CFC.sqrt (S k)).toEuclideanLin z j₃) ^ k₃ *
            ((CFC.sqrt (S k)).toEuclideanLin z j₄) ^ k₄
          ∂stdGaussian (EuclideanSpace ℝ (Fin (p k))) := by
  let f : EuclideanSpace ℝ (Fin (p k)) → ℝ :=
    fun x ↦ x j₁ ^ k₁ * x j₂ ^ k₂ * x j₃ ^ k₃ * x j₄ ^ k₄
  have hf_meas : Measurable f :=
    ((((EuclideanSpace.proj j₁).continuous.pow k₁).mul
      ((EuclideanSpace.proj j₂).continuous.pow k₂)).mul
      ((EuclideanSpace.proj j₃).continuous.pow k₃)).mul
      ((EuclideanSpace.proj j₄).continuous.pow k₄) |>.measurable
  have hid := ((h.identDistrib_obsVec k i).comp hf_meas).integral_eq
  dsimp only [Function.comp_def] at hid
  change ∫ ω, f (obsVec S u ξ k i ω) ∂P k = _
  rw [hid]
  simp_rw [obsVec_apply]
  obtain ⟨m, hm⟩ := heven
  have h2m : k₁ + k₂ + k₃ + k₄ = 2 * m := by omega
  have hm_div : (k₁ + k₂ + k₃ + k₄) / 2 = m := by omega
  have hf_hom : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin (p k))), 0 ≤ c →
      f (c • v) = c ^ (2 * m) * f v := fun c v _ ↦ by
    simp only [f, PiLp.smul_apply, smul_eq_mul, mul_pow, ← h2m, pow_add]
    ring
  rw [hm_div]
  exact (integral_ellipticalObs_homogeneous (h.p_pos k) (S k) (h.u_hasLaw k)
    (aemeasurable_xi_zero_hm h k) (h.xi_nonneg k _) (h.u_indep_xi k) m
    (integrable_xi_zero_pow_two_mul_hm h k (by omega)) hf_meas hf_hom
    (integrable_gaussCoordProd_stdGaussian (S k) j₁ j₂ j₃ j₄ k₁ k₂ k₃ k₄)).2

/-- Four-fold sum of elliptical mixed coordinate moments expressed via `gaussCoordSum`
(`eqn:applyIsserlis`). -/
theorem sum_integral_obsVec_four_coord_prod (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) {k₁ k₂ k₃ k₄ : ℕ}
    (heven : Even (k₁ + k₂ + k₃ + k₄)) (hle : k₁ + k₂ + k₃ + k₄ ≤ 16) :
    (∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k), ∑ j₄ : Fin (p k),
      ∫ ω, obsVec S u ξ k i ω j₁ ^ k₁ * obsVec S u ξ k i ω j₂ ^ k₂ *
        obsVec S u ξ k i ω j₃ ^ k₃ * obsVec S u ξ k i ω j₄ ^ k₄ ∂P k) =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) ((k₁ + k₂ + k₃ + k₄) / 2) *
        gaussCoordSum (S k) k₁ k₂ k₃ k₄ := by
  simp_rw [integral_obsVec_four_coord_prod h k i _ _ _ _ heven hle, ← Finset.mul_sum,
    gaussCoordSum_def]

end EllipticalFourCoordBridge

end Papers.arxiv_2408_05514
