module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Javad Lavaei, "Prevailing
   against Adversarial Noncentral Disturbances: Exact Recovery of Linear Systems with the
   $l_1$-norm Estimator", arXiv:2410.03218 (v1), https://arxiv.org/abs/2410.03218, DOI:
   https://doi.org/10.23919/ACC63710.2025.11107807. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Sub-Gaussian Scalar and Vector Random Variables

This module formalizes the scalar and vector Orlicz $\psi_2$-norms, the moment-generating
function characterization for centered sub-Gaussian variables, Hoeffding's tail bounds, and the
operator-norm bound for linear images of sub-Gaussian random vectors.

## Main declarations

* `Papers.arxiv_2410_03218.SubgaussianSet`: the set of positive Orlicz parameters $c > 0$
  satisfying $\mathbb{E}[\exp(w^2 / c^2)] \le 2$.
* `Papers.arxiv_2410_03218.IsSubgaussian`: predicate asserting a scalar random variable has
  finite Orlicz $\psi_2$-norm.
* `Papers.arxiv_2410_03218.psi2Norm`: the scalar Orlicz $\psi_2$-norm $\|w\|_{\psi_2}$.
* `Papers.arxiv_2410_03218.HasSubgaussianMGFParam`: MGF sub-Gaussian condition
  $\mathbb{E}[\exp(\theta w)] \le \exp(\theta^2 \eta_w^2)$ for centered random variables.
* `Papers.arxiv_2410_03218.hoeffding_abs_ge`, `Papers.arxiv_2410_03218.hoeffding_ge`,
  `Papers.arxiv_2410_03218.hoeffding_le`: Hoeffding tail bounds under both Orlicz and MGF
  definitions.
* `Papers.arxiv_2410_03218.IsSubgaussianVec` and `Papers.arxiv_2410_03218.vecPsi2Norm`:
  vector sub-Gaussianity and $\psi_2$-norm on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2410_03218.vecPsi2Norm_toEuclideanLin_le`: operator-norm inequality
  $\|Ax\|_{\psi_2} \le \|A\|_2 \|x\|_{\psi_2}$.

## Source correspondence

* Definition 1 (`subgdef1`, `subG`, `norm`), moment bound (`moment`), Definition 2 (`mgfdef`,
  `mgf`), Lemma 1 (`hoeffding`, `ghoeff`, `plus`, `minus`), Definition 3 (`subgvec`, `normdef`),
  and Lemma 2 (`uppsi`) in `ACC.tex` (arXiv:2410.03218v1).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator Pointwise

namespace Papers.arxiv_2410_03218

section ScalarSubGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The set of positive Orlicz parameters `c > 0` for which `w` is a.e.-strongly measurable and
`𝔼[exp((w / c)^2)] ≤ 2`. -/
def SubgaussianSet (w : Ω → ℝ) (μ : Measure Ω) : Set ℝ :=
  {c : ℝ | 0 < c ∧ AEStronglyMeasurable w μ ∧
    Integrable (fun ω ↦ Real.exp ((w ω / c) ^ 2)) μ ∧
    ∫ ω, Real.exp ((w ω / c) ^ 2) ∂μ ≤ 2}

/-- Unfolding lemma for `SubgaussianSet`. -/
lemma mem_subgaussianSet_iff {w : Ω → ℝ} {μ : Measure Ω} {c : ℝ} :
    c ∈ SubgaussianSet w μ ↔ 0 < c ∧ AEStronglyMeasurable w μ ∧
      Integrable (fun ω ↦ Real.exp ((w ω / c) ^ 2)) μ ∧
      ∫ ω, Real.exp ((w ω / c) ^ 2) ∂μ ≤ 2 :=
  Iff.rfl

/-- A scalar real-valued random variable `w` is sub-Gaussian with respect to `μ` if there exists
`c > 0` with `𝔼[exp((w / c)^2)] ≤ 2`. -/
def IsSubgaussian (w : Ω → ℝ) (μ : Measure Ω) : Prop :=
  (SubgaussianSet w μ).Nonempty

/-- Unfolding lemma for `IsSubgaussian`. -/
lemma isSubgaussian_iff {w : Ω → ℝ} {μ : Measure Ω} :
    IsSubgaussian w μ ↔ (SubgaussianSet w μ).Nonempty :=
  Iff.rfl

/-- Measurability extracted from `IsSubgaussian`. -/
lemma IsSubgaussian.aestronglyMeasurable {w : Ω → ℝ} {μ : Measure Ω} (hw : IsSubgaussian w μ) :
    AEStronglyMeasurable w μ :=
  let ⟨_, hc⟩ := hw
  hc.2.1

/-- The scalar Orlicz `ψ₂`-norm `‖w‖_{ψ₂} = inf {c > 0 : 𝔼[exp((w / c)^2)] ≤ 2}`. -/
noncomputable def psi2Norm (w : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  sInf (SubgaussianSet w μ)

/-- Unfolding lemma for `psi2Norm`. -/
lemma psi2Norm_def (w : Ω → ℝ) (μ : Measure Ω) :
    psi2Norm w μ = sInf (SubgaussianSet w μ) :=
  rfl

/-- The `ψ₂`-norm is always nonnegative. -/
lemma psi2Norm_nonneg (w : Ω → ℝ) (μ : Measure Ω) : 0 ≤ psi2Norm w μ :=
  Real.sInf_nonneg fun _ hc ↦ hc.1.le

/-- Any valid Orlicz parameter `c ∈ SubgaussianSet w μ` upper-bounds `psi2Norm w μ`. -/
lemma psi2Norm_le_of_mem {w : Ω → ℝ} {μ : Measure Ω} {c : ℝ} (hc : c ∈ SubgaussianSet w μ) :
    psi2Norm w μ ≤ c :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ hc

/-- Upward closure of `SubgaussianSet`: if `c₁ ∈ SubgaussianSet w μ` and `c₁ ≤ c₂`, then
`c₂ ∈ SubgaussianSet w μ`. -/
lemma mem_subgaussianSet_of_le {w : Ω → ℝ} {μ : Measure Ω} {c₁ c₂ : ℝ}
    (hc₁ : c₁ ∈ SubgaussianSet w μ) (hle : c₁ ≤ c₂) : c₂ ∈ SubgaussianSet w μ := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁.1 hle
  have hpoint : ∀ ω, Real.exp ((w ω / c₂) ^ 2) ≤ Real.exp ((w ω / c₁) ^ 2) := by
    intro ω
    apply Real.exp_le_exp.mpr
    have hdiv : |w ω| / c₂ ≤ |w ω| / c₁ :=
      div_le_div_of_nonneg_left (abs_nonneg _) hc₁.1 hle
    calc
      (w ω / c₂) ^ 2 = |w ω / c₂| ^ 2 := (sq_abs _).symm
      _ = (|w ω| / c₂) ^ 2 := by rw [abs_div, abs_of_pos hc₂]
      _ ≤ (|w ω| / c₁) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hc₂.le),
          abs_of_nonneg (div_nonneg (abs_nonneg _) hc₁.1.le)]
        exact hdiv)
      _ = |w ω / c₁| ^ 2 := by rw [abs_div, abs_of_pos hc₁.1]
      _ = (w ω / c₁) ^ 2 := sq_abs _
  have hint₂ : Integrable (fun ω ↦ Real.exp ((w ω / c₂) ^ 2)) μ := by
    refine hc₁.2.2.1.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact ((hc₁.2.1.aemeasurable.div_const c₂).pow_const 2).exp.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hpoint ω
  refine ⟨hc₂, hc₁.2.1, hint₂, ?_⟩
  exact (integral_mono hint₂ hc₁.2.2.1 hpoint).trans hc₁.2.2.2

/-- Every `c > psi2Norm w μ` belongs to `SubgaussianSet w μ` whenever `IsSubgaussian w μ`. -/
lemma mem_subgaussianSet_of_gt {w : Ω → ℝ} {μ : Measure Ω} (hw : IsSubgaussian w μ) {c : ℝ}
    (hc : psi2Norm w μ < c) : c ∈ SubgaussianSet w μ := by
  obtain ⟨c₁, hc₁, hc₁_lt⟩ := exists_lt_of_csInf_lt hw hc
  exact mem_subgaussianSet_of_le hc₁ hc₁_lt.le

/-- The zero random variable is sub-Gaussian on a probability space. -/
@[simp]
lemma isSubgaussian_zero [IsProbabilityMeasure μ] : IsSubgaussian (0 : Ω → ℝ) μ := by
  refine ⟨1, zero_lt_one, aestronglyMeasurable_const, ?_, ?_⟩
  · simp
  · simp

/-- The `ψ₂`-norm of `0` is `0` on a probability space. -/
@[simp]
lemma psi2Norm_zero [IsProbabilityMeasure μ] : psi2Norm (0 : Ω → ℝ) μ = 0 := by
  refine le_antisymm ?_ (psi2Norm_nonneg _ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  refine psi2Norm_le_of_mem ⟨hε, aestronglyMeasurable_const, ?_, ?_⟩
  · simp
  · simp

/-- Negating a random variable preserves its `ψ₂`-norm. -/
@[simp]
lemma psi2Norm_neg (w : Ω → ℝ) (μ : Measure Ω) : psi2Norm (-w) μ = psi2Norm w μ := by
  have hset : SubgaussianSet (-w) μ = SubgaussianSet w μ := by
    ext c
    simp only [mem_subgaussianSet_iff, Pi.neg_apply, neg_div, even_two, Even.neg_pow]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, by simpa using h2.neg, h3, h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2.neg, h3, h4⟩⟩
  simp [psi2Norm, hset]

/-- Negating a sub-Gaussian random variable preserves `IsSubgaussian`. -/
lemma isSubgaussian_neg {w : Ω → ℝ} {μ : Measure Ω} (hw : IsSubgaussian w μ) :
    IsSubgaussian (-w) μ := by
  rcases hw with ⟨c, hc⟩
  refine ⟨c, hc.1, hc.2.1.neg, ?_, ?_⟩
  · simpa [neg_div] using hc.2.2.1
  · simpa [neg_div] using hc.2.2.2

/-- Multiplying a sub-Gaussian random variable by a nonzero scalar scales its `ψ₂`-norm by `|a|`. -/
lemma psi2Norm_const_mul {a : ℝ} (ha : a ≠ 0) (w : Ω → ℝ) :
    psi2Norm (fun ω ↦ a * w ω) μ = |a| * psi2Norm w μ := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hset : SubgaussianSet (fun ω ↦ a * w ω) μ = |a| • SubgaussianSet w μ := by
    ext c
    simp only [mem_subgaussianSet_iff, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨hc, hm, hint, hle⟩
      have hm' : AEStronglyMeasurable w μ := by
        simpa [ha] using hm.const_mul a⁻¹
      refine ⟨c / |a|, ⟨div_pos hc ha_pos, hm', ?_, ?_⟩, mul_div_cancel₀ c ha_pos.ne'⟩
      · convert hint using 2 with ω
        have h1 : (w ω / (c / |a|)) ^ 2 = (a * w ω / c) ^ 2 := by
          rw [div_div_eq_mul_div, div_pow, div_pow, mul_pow, mul_pow, sq_abs]
          ring
        rw [h1]
      · convert hle using 2
        ext ω
        have h1 : (w ω / (c / |a|)) ^ 2 = (a * w ω / c) ^ 2 := by
          rw [div_div_eq_mul_div, div_pow, div_pow, mul_pow, mul_pow, sq_abs]
          ring
        rw [h1]
    · rintro ⟨d, ⟨hd, hm, hint, hle⟩, rfl⟩
      refine ⟨mul_pos ha_pos hd, hm.const_mul a, ?_, ?_⟩
      · convert hint using 2 with ω
        have h1 : (a * w ω / (|a| * d)) ^ 2 = (w ω / d) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
          field_simp [ha_pos.ne']
        rw [h1]
      · convert hle using 2
        ext ω
        have h1 : (a * w ω / (|a| * d)) ^ 2 = (w ω / d) ^ 2 := by
          rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
          field_simp [ha_pos.ne']
        rw [h1]
  rw [psi2Norm_def, hset, Real.sInf_smul_of_nonneg ha_pos.le, smul_eq_mul]
  rfl

/-- Homogeneity of the `ψ₂`-norm for arbitrary scalar multipliers `a : ℝ`. -/
lemma psi2Norm_smul [IsProbabilityMeasure μ] (a : ℝ) (w : Ω → ℝ) :
    psi2Norm (fun ω ↦ a * w ω) μ = |a| * psi2Norm w μ := by
  by_cases ha : a = 0
  · subst ha
    have hfun : (fun ω : Ω ↦ (0 : ℝ) * w ω) = (0 : Ω → ℝ) := by ext; simp
    rw [hfun, psi2Norm_zero, abs_zero, zero_mul]
  · exact psi2Norm_const_mul ha w

/-- Scaling a sub-Gaussian random variable preserves `IsSubgaussian`. -/
lemma isSubgaussian_const_mul [IsProbabilityMeasure μ] (a : ℝ) {w : Ω → ℝ}
    (hw : IsSubgaussian w μ) :
    IsSubgaussian (fun ω ↦ a * w ω) μ := by
  by_cases ha : a = 0
  · subst ha
    have hfun : (fun ω : Ω ↦ (0 : ℝ) * w ω) = (0 : Ω → ℝ) := by ext; simp
    rw [hfun]
    exact isSubgaussian_zero
  · obtain ⟨c, hc⟩ := hw
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    refine ⟨|a| * c, mul_pos ha_pos hc.1, hc.2.1.const_mul a, ?_, ?_⟩
    · convert hc.2.2.1 using 2 with ω
      have h1 : (a * w ω / (|a| * c)) ^ 2 = (w ω / c) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
        field_simp [ha_pos.ne']
      rw [h1]
    · convert hc.2.2.2 using 2
      ext ω
      have h1 : (a * w ω / (|a| * c)) ^ 2 = (w ω / c) ^ 2 := by
        rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
        field_simp [ha_pos.ne']
      rw [h1]

/-- Pointwise convexity inequality used for the Orlicz `ψ₂` triangle inequality. -/
private lemma exp_sq_add_div_le {x y c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Real.exp (((x + y) / (c₁ + c₂)) ^ 2) ≤
      (c₁ / (c₁ + c₂)) * Real.exp ((x / c₁) ^ 2) +
        (c₂ / (c₁ + c₂)) * Real.exp ((y / c₂) ^ 2) := by
  have hc : 0 < c₁ + c₂ := add_pos hc₁ hc₂
  have hw₁ : 0 ≤ c₁ / (c₁ + c₂) := div_nonneg hc₁.le hc.le
  have hw₂ : 0 ≤ c₂ / (c₁ + c₂) := div_nonneg hc₂.le hc.le
  have hwsum : c₁ / (c₁ + c₂) + c₂ / (c₁ + c₂) = 1 := by field_simp
  have hlin : (x + y) / (c₁ + c₂) =
      (c₁ / (c₁ + c₂)) * (x / c₁) + (c₂ / (c₁ + c₂)) * (y / c₂) := by
    field_simp
  have hsq : ((x + y) / (c₁ + c₂)) ^ 2 ≤
      (c₁ / (c₁ + c₂)) * (x / c₁) ^ 2 + (c₂ / (c₁ + c₂)) * (y / c₂) ^ 2 := by
    rw [hlin]
    exact (Even.convexOn_pow even_two).2 (Set.mem_univ _) (Set.mem_univ _) hw₁ hw₂ hwsum
  calc
    Real.exp (((x + y) / (c₁ + c₂)) ^ 2)
      ≤ Real.exp ((c₁ / (c₁ + c₂)) * (x / c₁) ^ 2 + (c₂ / (c₁ + c₂)) * (y / c₂) ^ 2) :=
        Real.exp_le_exp.mpr hsq
    _ ≤ (c₁ / (c₁ + c₂)) * Real.exp ((x / c₁) ^ 2) +
          (c₂ / (c₁ + c₂)) * Real.exp ((y / c₂) ^ 2) :=
        convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hw₁ hw₂ hwsum

/-- Sum of two sub-Gaussian scalar variables is sub-Gaussian. -/
lemma isSubgaussian_add {w₁ w₂ : Ω → ℝ} {μ : Measure Ω}
    (hw₁ : IsSubgaussian w₁ μ) (hw₂ : IsSubgaussian w₂ μ) :
    IsSubgaussian (w₁ + w₂) μ := by
  obtain ⟨c₁, hc₁⟩ := hw₁
  obtain ⟨c₂, hc₂⟩ := hw₂
  have hc : 0 < c₁ + c₂ := add_pos hc₁.1 hc₂.1
  have hm : AEStronglyMeasurable (w₁ + w₂) μ := hc₁.2.1.add hc₂.2.1
  have hdom : Integrable (fun ω ↦ (c₁ / (c₁ + c₂)) * Real.exp ((w₁ ω / c₁) ^ 2) +
      (c₂ / (c₁ + c₂)) * Real.exp ((w₂ ω / c₂) ^ 2)) μ :=
    (hc₁.2.2.1.const_mul _).add (hc₂.2.2.1.const_mul _)
  have hint : Integrable (fun ω ↦ Real.exp (((w₁ + w₂) ω / (c₁ + c₂)) ^ 2)) μ := by
    refine hdom.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact ((hm.aemeasurable.div_const (c₁ + c₂)).pow_const 2).exp.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact exp_sq_add_div_le hc₁.1 hc₂.1
  refine ⟨c₁ + c₂, hc, hm, hint, ?_⟩
  calc
    ∫ ω, Real.exp (((w₁ + w₂) ω / (c₁ + c₂)) ^ 2) ∂μ
      ≤ ∫ ω, ((c₁ / (c₁ + c₂)) * Real.exp ((w₁ ω / c₁) ^ 2) +
          (c₂ / (c₁ + c₂)) * Real.exp ((w₂ ω / c₂) ^ 2)) ∂μ :=
        integral_mono hint hdom (fun ω ↦ exp_sq_add_div_le hc₁.1 hc₂.1)
    _ = (c₁ / (c₁ + c₂)) * ∫ ω, Real.exp ((w₁ ω / c₁) ^ 2) ∂μ +
          (c₂ / (c₁ + c₂)) * ∫ ω, Real.exp ((w₂ ω / c₂) ^ 2) ∂μ := by
        rw [integral_add (hc₁.2.2.1.const_mul _) (hc₂.2.2.1.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (c₁ / (c₁ + c₂)) * 2 + (c₂ / (c₁ + c₂)) * 2 := by
        gcongr
        · exact div_nonneg hc₁.1.le hc.le
        · exact hc₁.2.2.2
        · exact div_nonneg hc₂.1.le hc.le
        · exact hc₂.2.2.2
    _ = 2 := by field_simp

/-- Triangle inequality for the scalar Orlicz `ψ₂`-norm. -/
lemma psi2Norm_add {w₁ w₂ : Ω → ℝ} {μ : Measure Ω}
    (hw₁ : IsSubgaussian w₁ μ) (hw₂ : IsSubgaussian w₂ μ) :
    psi2Norm (w₁ + w₂) μ ≤ psi2Norm w₁ μ + psi2Norm w₂ μ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hc₁ := mem_subgaussianSet_of_gt hw₁ (lt_add_of_pos_right _ (half_pos hε))
  have hc₂ := mem_subgaussianSet_of_gt hw₂ (lt_add_of_pos_right _ (half_pos hε))
  set d₁ := psi2Norm w₁ μ + ε / 2
  set d₂ := psi2Norm w₂ μ + ε / 2
  have hd : 0 < d₁ + d₂ := add_pos hc₁.1 hc₂.1
  have hm : AEStronglyMeasurable (w₁ + w₂) μ := hc₁.2.1.add hc₂.2.1
  have hdom : Integrable (fun ω ↦ (d₁ / (d₁ + d₂)) * Real.exp ((w₁ ω / d₁) ^ 2) +
      (d₂ / (d₁ + d₂)) * Real.exp ((w₂ ω / d₂) ^ 2)) μ :=
    (hc₁.2.2.1.const_mul _).add (hc₂.2.2.1.const_mul _)
  have hint : Integrable (fun ω ↦ Real.exp (((w₁ + w₂) ω / (d₁ + d₂)) ^ 2)) μ := by
    refine hdom.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact ((hm.aemeasurable.div_const (d₁ + d₂)).pow_const 2).exp.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact exp_sq_add_div_le hc₁.1 hc₂.1
  have hsum : d₁ + d₂ ∈ SubgaussianSet (w₁ + w₂) μ := by
    refine ⟨hd, hm, hint, ?_⟩
    calc
      ∫ ω, Real.exp (((w₁ + w₂) ω / (d₁ + d₂)) ^ 2) ∂μ
        ≤ ∫ ω, ((d₁ / (d₁ + d₂)) * Real.exp ((w₁ ω / d₁) ^ 2) +
            (d₂ / (d₁ + d₂)) * Real.exp ((w₂ ω / d₂) ^ 2)) ∂μ :=
          integral_mono hint hdom (fun ω ↦ exp_sq_add_div_le hc₁.1 hc₂.1)
      _ ≤ 2 := by
          rw [integral_add (hc₁.2.2.1.const_mul _) (hc₂.2.2.1.const_mul _),
            integral_const_mul, integral_const_mul]
          have h1 := hc₁.2.2.2
          have h2 := hc₂.2.2.2
          have hp1 : 0 ≤ d₁ / (d₁ + d₂) := div_nonneg hc₁.1.le hd.le
          have hp2 : 0 ≤ d₂ / (d₁ + d₂) := div_nonneg hc₂.1.le hd.le
          calc
            _ ≤ (d₁ / (d₁ + d₂)) * 2 + (d₂ / (d₁ + d₂)) * 2 := by gcongr
            _ = 2 := by field_simp
  calc
    psi2Norm (w₁ + w₂) μ ≤ d₁ + d₂ := psi2Norm_le_of_mem hsum
    _ = psi2Norm w₁ μ + psi2Norm w₂ μ + ε := by simp only [d₁, d₂]; ring

/-- **Hoeffding's inequality** (`Lemma 1`, eq. `ghoeff`): two-sided tail bound in terms of the
Orlicz `ψ₂`-norm. -/
theorem hoeffding_abs_ge [IsProbabilityMeasure μ] {w : Ω → ℝ} (hw : IsSubgaussian w μ)
    {s : ℝ} (hs : 0 < s) :
    μ.real {ω | s ≤ |w ω|} ≤ 2 * Real.exp (-s ^ 2 / (psi2Norm w μ) ^ 2) := by
  by_cases hnorm : psi2Norm w μ = 0
  · rw [hnorm]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, Real.exp_zero,
      mul_one]
    exact measureReal_le_one.trans one_le_two
  · have hpos : 0 < psi2Norm w μ := lt_of_le_of_ne (psi2Norm_nonneg w μ) (Ne.symm hnorm)
    suffices h : ∀ c > psi2Norm w μ, μ.real {ω | s ≤ |w ω|} ≤ 2 * Real.exp (-s ^ 2 / c ^ 2) by
      have hcont : ContinuousAt (fun c : ℝ ↦ 2 * Real.exp (-s ^ 2 / c ^ 2)) (psi2Norm w μ) := by
        refine ContinuousAt.mul continuousAt_const (Real.continuous_exp.continuousAt.comp ?_)
        exact ContinuousAt.div continuousAt_const (continuousAt_id.pow 2) (sq_pos_of_pos hpos).ne'
      have hnhds : Filter.Tendsto (fun c : ℝ ↦ 2 * Real.exp (-s ^ 2 / c ^ 2))
          (nhdsWithin (psi2Norm w μ) (Set.Ioi (psi2Norm w μ)))
          (nhds (2 * Real.exp (-s ^ 2 / (psi2Norm w μ) ^ 2))) :=
        hcont.continuousWithinAt
      have hev : ∀ᶠ c in nhdsWithin (psi2Norm w μ) (Set.Ioi (psi2Norm w μ)),
          μ.real {ω | s ≤ |w ω|} ≤ 2 * Real.exp (-s ^ 2 / c ^ 2) :=
        Filter.eventually_iff_exists_mem.mpr ⟨Set.Ioi (psi2Norm w μ), self_mem_nhdsWithin,
          fun c hc ↦ h c hc⟩
      exact le_of_tendsto_of_tendsto (f := fun _ : ℝ ↦ μ.real {ω | s ≤ |w ω|})
        tendsto_const_nhds hnhds hev
    intro c hc_gt
    have hc := mem_subgaussianSet_of_gt hw hc_gt
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      hc.2.2.1 (Real.exp ((s / c) ^ 2))
    have hsub : {ω | s ≤ |w ω|} ⊆ {ω | Real.exp ((s / c) ^ 2) ≤ Real.exp ((w ω / c) ^ 2)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      apply Real.exp_le_exp.mpr
      have hsq1 : (s / c) ^ 2 = s ^ 2 / c ^ 2 := div_pow s c 2
      have hsq2 : (w ω / c) ^ 2 = |w ω| ^ 2 / c ^ 2 := by rw [div_pow, sq_abs]
      rw [hsq1, hsq2]
      exact div_le_div_of_nonneg_right (sq_le_sq.mpr (by rw [abs_of_pos hs, abs_abs]; exact hω))
        (sq_nonneg c)
    have hmeas_le : μ.real {ω | s ≤ |w ω|} ≤
        μ.real {ω | Real.exp ((s / c) ^ 2) ≤ Real.exp ((w ω / c) ^ 2)} :=
      measureReal_mono hsub
    have hprod : Real.exp ((s / c) ^ 2) * μ.real {ω | s ≤ |w ω|} ≤ 2 := by
      calc
        Real.exp ((s / c) ^ 2) * μ.real {ω | s ≤ |w ω|}
          ≤ Real.exp ((s / c) ^ 2) *
              μ.real {ω | Real.exp ((s / c) ^ 2) ≤ Real.exp ((w ω / c) ^ 2)} := by
            gcongr
        _ ≤ ∫ ω, Real.exp ((w ω / c) ^ 2) ∂μ := hmarkov
        _ ≤ 2 := hc.2.2.2
    calc
      μ.real {ω | s ≤ |w ω|}
        = Real.exp (-(s / c) ^ 2) * (Real.exp ((s / c) ^ 2) * μ.real {ω | s ≤ |w ω|}) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(s / c) ^ 2) * 2 := by gcongr
      _ = 2 * Real.exp (-s ^ 2 / c ^ 2) := by
          rw [mul_comm]; congr 1; rw [div_pow, neg_div]

/-- Moment bound (`eq. moment`): for every integer `p ≥ 1`,
`𝔼[|w|^p] ≤ (3 √p ‖w‖_{ψ₂})^p`. -/
theorem integral_abs_pow_le {w : Ω → ℝ} (hw : IsSubgaussian w μ)
    {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |w ω| ^ p) μ ∧
      ∫ ω, |w ω| ^ p ∂μ ≤ (3 * Real.sqrt p * psi2Norm w μ) ^ p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hp)
  have hbound_of_mem : ∀ {c : ℝ}, c ∈ SubgaussianSet w μ →
      Integrable (fun ω ↦ |w ω| ^ p) μ ∧
        ∫ ω, |w ω| ^ p ∂μ ≤ (3 * Real.sqrt p * c) ^ p := by
    intro c hc
    have hpt : ∀ ω, |w ω| ^ p ≤ (c ^ p * (p : ℝ) ^ ((p : ℝ) / 2)) * Real.exp ((w ω / c) ^ 2) := by
      intro ω
      set u := |w ω| / c
      have hu_nonneg : 0 ≤ u := div_nonneg (abs_nonneg _) hc.1.le
      have hu_pow : u ^ p ≤ (p : ℝ) ^ ((p : ℝ) / 2) * Real.exp (u ^ 2) := by
        by_cases hu0 : u = 0
        · simp only [hu0, zero_pow (Nat.ne_of_gt (Nat.succ_le_iff.mp hp))]
          positivity
        · have hu_pos : 0 < u := lt_of_le_of_ne hu_nonneg (Ne.symm hu0)
          have hlog : Real.log (u ^ 2 / p) ≤ u ^ 2 / p - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hu_pos) hp_pos)
          have hmul : ((p : ℝ) / 2) * Real.log (u ^ 2 / p) ≤ u ^ 2 := by
            have : ((p : ℝ) / 2) * (u ^ 2 / p - 1) ≤ u ^ 2 := by
              have h1 : ((p : ℝ) / 2) * (u ^ 2 / p - 1) = u ^ 2 / 2 - (p : ℝ) / 2 := by field_simp
              linarith [sq_nonneg u]
            exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans this
          have hexp := Real.exp_le_exp.mpr hmul
          rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos (sq_pos_of_pos hu_pos) hp_pos),
            Real.div_rpow (sq_nonneg u) hp_pos.le, ← Real.rpow_natCast u 2,
            ← Real.rpow_mul hu_nonneg, Nat.cast_ofNat] at hexp
          have hpow_eq : (2 : ℝ) * ((p : ℝ) / 2) = (p : ℝ) := by ring
          rw [hpow_eq, Real.rpow_natCast] at hexp
          norm_cast at hexp
          exact ((div_le_iff₀ (Real.rpow_pos_of_pos hp_pos _)).mp hexp).trans_eq
            (mul_comm (Real.exp (u ^ 2)) ((p : ℝ) ^ ((p : ℝ) / 2)))
      have hw_eq : |w ω| ^ p = c ^ p * u ^ p := by
        simp only [u, div_pow]
        field_simp [hc.1.ne']
      calc
        |w ω| ^ p = c ^ p * u ^ p := hw_eq
        _ ≤ c ^ p * ((p : ℝ) ^ ((p : ℝ) / 2) * Real.exp (u ^ 2)) :=
            mul_le_mul_of_nonneg_left hu_pow (pow_nonneg hc.1.le p)
        _ = (c ^ p * (p : ℝ) ^ ((p : ℝ) / 2)) * Real.exp ((w ω / c) ^ 2) := by
            simp only [u, div_pow, sq_abs]
            ring
    have hint : Integrable (fun ω ↦ |w ω| ^ p) μ := by
      refine (hc.2.2.1.const_mul (c ^ p * (p : ℝ) ^ ((p : ℝ) / 2))).mono' ?_
        (ae_of_all _ fun ω ↦ ?_)
      · exact (hc.2.1.aemeasurable.norm.pow_const p).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
        exact hpt ω
    refine ⟨hint, ?_⟩
    have hsqrt_pow : (Real.sqrt p) ^ p = (p : ℝ) ^ ((p : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ p, ← Real.rpow_mul hp_pos.le]
      ring_nf
    have h2_le_3p : (2 : ℝ) ≤ (3 : ℝ) ^ p := by
      calc
        (2 : ℝ) ≤ (3 : ℝ) ^ 1 := by norm_num
        _ ≤ (3 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num) hp
    have hcoeff_nonneg : 0 ≤ c ^ p * (p : ℝ) ^ ((p : ℝ) / 2) :=
      mul_nonneg (pow_nonneg hc.1.le p) (Real.rpow_nonneg hp_pos.le _)
    calc
      ∫ ω, |w ω| ^ p ∂μ
        ≤ ∫ ω, (c ^ p * (p : ℝ) ^ ((p : ℝ) / 2)) * Real.exp ((w ω / c) ^ 2) ∂μ :=
          integral_mono hint (hc.2.2.1.const_mul _) hpt
      _ = (c ^ p * (p : ℝ) ^ ((p : ℝ) / 2)) * ∫ ω, Real.exp ((w ω / c) ^ 2) ∂μ :=
          integral_const_mul _ _
      _ ≤ (c ^ p * (p : ℝ) ^ ((p : ℝ) / 2)) * 2 :=
          mul_le_mul_of_nonneg_left hc.2.2.2 hcoeff_nonneg
      _ ≤ (c ^ p * (Real.sqrt p) ^ p) * (3 : ℝ) ^ p := by
          rw [hsqrt_pow]
          gcongr
      _ = (3 * Real.sqrt p * c) ^ p := by
          rw [mul_pow, mul_pow]
          ring
  have ⟨c₀, hc₀⟩ := hw
  refine ⟨(hbound_of_mem hc₀).1, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcont : ContinuousAt (fun c : ℝ ↦ (3 * Real.sqrt p * c) ^ p) (psi2Norm w μ) :=
    (continuous_const.mul continuous_id).pow p |>.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  set c := psi2Norm w μ + δ / 2
  have hc_mem := mem_subgaussianSet_of_gt hw (lt_add_of_pos_right _ (half_pos hδ_pos))
  have hdist : dist c (psi2Norm w μ) < δ := by
    simp only [c, add_sub_cancel_left, Real.dist_eq, abs_of_pos (half_pos hδ_pos)]
    linarith
  have habs_lt := hδ hdist
  rw [Real.dist_eq] at habs_lt
  linarith [(hbound_of_mem hc_mem).2, (abs_lt.mp habs_lt).2]

/-- **Definition 2** (`mgfdef`, eq. `mgf`): a random variable `w` has sub-Gaussian moment
generating function with parameter `η_w > 0` if `𝔼[exp(θ w)] ≤ exp(θ^2 η_w^2)` for all `θ ∈ ℝ`. -/
def HasSubgaussianMGFParam (w : Ω → ℝ) (η : ℝ) (μ : Measure Ω) : Prop :=
  0 < η ∧ (∀ θ : ℝ, Integrable (fun ω ↦ Real.exp (θ * w ω)) μ) ∧
    ∀ θ : ℝ, ∫ ω, Real.exp (θ * w ω) ∂μ ≤ Real.exp (θ ^ 2 * η ^ 2)

/-- Bridge from `HasSubgaussianMGFParam` to Mathlib's `ProbabilityTheory.HasSubgaussianMGF`. -/
lemma hasSubgaussianMGF_of_param {w : Ω → ℝ} {η : ℝ} {μ : Measure Ω}
    (h : HasSubgaussianMGFParam w η μ) :
    ProbabilityTheory.HasSubgaussianMGF w ⟨2 * η ^ 2, by positivity⟩ μ where
  integrable_exp_mul := h.2.1
  mgf_le θ := by
    rw [mgf]
    refine (h.2.2 θ).trans_eq ?_
    congr 1
    change θ ^ 2 * η ^ 2 = (2 * η ^ 2) * θ ^ 2 / 2
    ring

/-- **Lemma 1** (`hoeffding`, eq. `plus`): upper tail bound for centered MGF sub-Gaussian
variables, `ℙ(w ≥ s) ≤ exp(-s^2 / (2 η_w)^2)`. -/
theorem hoeffding_ge {w : Ω → ℝ} {η : ℝ}
    (h : HasSubgaussianMGFParam w η μ) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | s ≤ w ω} ≤ Real.exp (-s ^ 2 / (2 * η) ^ 2) := by
  refine ((hasSubgaussianMGF_of_param h).measure_ge_le hs).trans_eq ?_
  congr 1
  change -s ^ 2 / (2 * (2 * η ^ 2)) = -s ^ 2 / (2 * η) ^ 2
  ring

/-- **Lemma 1** (`hoeffding`, eq. `minus`): lower tail bound for centered MGF sub-Gaussian
variables, `ℙ(w ≤ -s) ≤ exp(-s^2 / (2 η_w)^2)`. -/
theorem hoeffding_le {w : Ω → ℝ} {η : ℝ}
    (h : HasSubgaussianMGFParam w η μ) {s : ℝ} (hs : 0 ≤ s) :
    μ.real {ω | w ω ≤ -s} ≤ Real.exp (-s ^ 2 / (2 * η) ^ 2) := by
  have hneg : HasSubgaussianMGFParam (-w) η μ := by
    refine ⟨h.1, fun θ ↦ ?_, fun θ ↦ ?_⟩
    · convert h.2.1 (-θ) using 2 with ω
      simp [neg_mul, mul_neg]
    · convert h.2.2 (-θ) using 2
      · ext ω; simp [neg_mul, mul_neg]
      · ring
  have hge := hoeffding_ge hneg hs
  have hset : {ω | w ω ≤ -s} = {ω | s ≤ (-w) ω} := by
    ext ω
    simp [le_neg]
  rwa [hset]

/-- Elementary exponential upper bound `exp x ≤ 1 + x + x^2 * exp(x^2)` for all `x : ℝ`. -/
private lemma exp_le_one_add_add_sq_exp_sq (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp (x ^ 2) := by
  by_cases hx0 : x ≤ 0
  · have h1 := Real.add_one_le_exp (-x)
    have hpos : 0 < 1 - x := by linarith
    have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [Real.exp_neg] at h1
      have := inv_anti₀ hpos (by linarith : 1 - x ≤ (Real.exp x)⁻¹)
      rwa [inv_inv] at this
    have hpoly : (1 - x)⁻¹ ≤ 1 + x + x ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [sq_nonneg x]
    have hsq_le : x ^ 2 ≤ x ^ 2 * Real.exp (x ^ 2) :=
      le_mul_of_one_le_right (sq_nonneg x) (Real.one_le_exp (sq_nonneg x))
    linarith
  · push Not at hx0
    by_cases hx1 : x ≤ 1
    · have hsixth : 0 < 1 - x / 6 := by linarith
      have hexp_sixth : Real.exp (x / 6) ≤ (1 - x / 6)⁻¹ := by
        have h1 := Real.add_one_le_exp (-(x / 6))
        rw [Real.exp_neg] at h1
        have := inv_anti₀ hsixth (by linarith : 1 - x / 6 ≤ (Real.exp (x / 6))⁻¹)
        rwa [inv_inv] at this
      have hexp_pow : Real.exp x ≤ ((1 - x / 6)⁻¹) ^ 6 := by
        have : Real.exp x = (Real.exp (x / 6)) ^ 6 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [this]
        exact pow_le_pow_left₀ (Real.exp_nonneg _) hexp_sixth 6
      have hpoly : ((1 - x / 6)⁻¹) ^ 6 ≤ 1 + x + x ^ 2 := by
        rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hsixth 6)]
        nlinarith [sq_nonneg x, sq_nonneg (x - 1), sq_nonneg (x ^ 2), sq_nonneg (x ^ 3)]
      have hsq_le : x ^ 2 ≤ x ^ 2 * Real.exp (x ^ 2) :=
        le_mul_of_one_le_right (sq_nonneg x) (Real.one_le_exp (sq_nonneg x))
      linarith
    · push Not at hx1
      have hx_le_sq : x ≤ x ^ 2 := by nlinarith
      have hexp_le : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr hx_le_sq
      have hexp_x2 : Real.exp (x ^ 2) ≤ x ^ 2 * Real.exp (x ^ 2) :=
        le_mul_of_one_le_left (Real.exp_nonneg _) (by nlinarith)
      linarith

/-- Equivalence of Definition 1 (`subG`) and Definition 2 (`mgf`) for centered sub-Gaussian
variables (`ACC.tex` line 164: any `c ∈ SubgaussianSet w μ` yields MGF parameter `2 * c`, and in
particular `η_w ≤ 6 √e ‖w‖_{ψ₂}` whenever `‖w‖_{ψ₂} > 0`). -/
theorem hasSubgaussianMGFParam_of_mem_subgaussianSet [IsProbabilityMeasure μ] {w : Ω → ℝ} {c : ℝ}
    (hc : c ∈ SubgaussianSet w μ) (hmean : ∫ ω, w ω ∂μ = 0) :
    HasSubgaussianMGFParam w (2 * c) μ := by
  have h2c_pos : 0 < 2 * c := mul_pos two_pos hc.1
  have hint_w : Integrable w μ := by
    have h1 := (integral_abs_pow_le ⟨c, hc⟩ (p := 1) le_rfl).1
    simp only [pow_one, ← Real.norm_eq_abs] at h1
    exact ⟨hc.2.1, by simpa [HasFiniteIntegral] using h1.2⟩
  have hint_exp : ∀ θ : ℝ, Integrable (fun ω ↦ Real.exp (θ * w ω)) μ := by
    intro θ
    refine (hc.2.2.1.const_mul (Real.exp (θ ^ 2 * c ^ 2 / 4))).mono'
      ((hc.2.1.aemeasurable.const_mul θ).exp.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (w ω / c - θ * c / 2) ^ 2 := sq_nonneg _
    have hid : θ * w ω = (w ω / c) ^ 2 + θ ^ 2 * c ^ 2 / 4 - (w ω / c - θ * c / 2) ^ 2 := by
      field_simp [hc.1.ne']; ring
    linarith
  refine ⟨h2c_pos, hint_exp, fun θ ↦ ?_⟩
  by_cases hsmall : θ ^ 2 * c ^ 2 ≤ 1 / 2
  · have hquad_int : Integrable (fun ω ↦ 1 + θ * w ω +
        2 * θ ^ 2 * c ^ 2 * Real.exp ((w ω / c) ^ 2)) μ :=
      ((integrable_const 1).add (hint_w.const_mul θ)).add (hc.2.2.1.const_mul _)
    have hpt : ∀ ω, Real.exp (θ * w ω) ≤
        1 + θ * w ω + 2 * θ ^ 2 * c ^ 2 * Real.exp ((w ω / c) ^ 2) := by
      intro ω
      have h1 := exp_le_one_add_add_sq_exp_sq (θ * w ω)
      set u := (w ω / c) ^ 2
      have hu_nonneg : 0 ≤ u := sq_nonneg _
      have hθw_sq : (θ * w ω) ^ 2 = (θ ^ 2 * c ^ 2) * u := by
        simp only [u]; field_simp [hc.1.ne']
      have hexp_u : (θ ^ 2 * c ^ 2) * u * Real.exp ((θ ^ 2 * c ^ 2) * u) ≤
          2 * θ ^ 2 * c ^ 2 * Real.exp u := by
        have hhalf_u : (θ ^ 2 * c ^ 2) * u ≤ u / 2 := by
          have := mul_le_mul_of_nonneg_right hsmall hu_nonneg
          linarith
        have hstep1 : Real.exp ((θ ^ 2 * c ^ 2) * u) ≤ Real.exp (u / 2) :=
          Real.exp_le_exp.mpr hhalf_u
        have hstep2 : (u / 2) * Real.exp (u / 2) ≤ Real.exp u := by
          have hlin : u / 2 ≤ Real.exp (u / 2) := by
            have := Real.add_one_le_exp (u / 2)
            linarith
          calc
            (u / 2) * Real.exp (u / 2) ≤ Real.exp (u / 2) * Real.exp (u / 2) :=
              mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
            _ = Real.exp u := by rw [← Real.exp_add]; congr 1; ring
        have hstep3 : (θ ^ 2 * c ^ 2) * u * Real.exp ((θ ^ 2 * c ^ 2) * u) ≤
            (2 * θ ^ 2 * c ^ 2) * ((u / 2) * Real.exp (u / 2)) := by
          have hnonneg1 : 0 ≤ (θ ^ 2 * c ^ 2) * u := mul_nonneg (by positivity) hu_nonneg
          have heq : (θ ^ 2 * c ^ 2) * u = (2 * θ ^ 2 * c ^ 2) * (u / 2) := by ring
          calc
            (θ ^ 2 * c ^ 2) * u * Real.exp ((θ ^ 2 * c ^ 2) * u)
              ≤ (θ ^ 2 * c ^ 2) * u * Real.exp (u / 2) :=
                mul_le_mul_of_nonneg_left hstep1 hnonneg1
            _ = (2 * θ ^ 2 * c ^ 2) * ((u / 2) * Real.exp (u / 2)) := by
                rw [heq]; ring
        exact hstep3.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
      rw [hθw_sq] at h1
      linarith
    have hint_lin : Integrable (fun ω ↦ 1 + θ * w ω) μ :=
      (integrable_const 1).add (hint_w.const_mul θ)
    calc
      ∫ ω, Real.exp (θ * w ω) ∂μ
        ≤ ∫ ω, ((1 + θ * w ω) + 2 * θ ^ 2 * c ^ 2 * Real.exp ((w ω / c) ^ 2)) ∂μ :=
          integral_mono (hint_exp θ) hquad_int hpt
      _ = ∫ ω, (1 + θ * w ω) ∂μ + ∫ ω, (2 * θ ^ 2 * c ^ 2 * Real.exp ((w ω / c) ^ 2)) ∂μ :=
          integral_add hint_lin (hc.2.2.1.const_mul _)
      _ = (∫ _ : Ω, (1 : ℝ) ∂μ + ∫ ω, θ * w ω ∂μ) +
            2 * θ ^ 2 * c ^ 2 * ∫ ω, Real.exp ((w ω / c) ^ 2) ∂μ := by
          rw [integral_add (integrable_const 1) (hint_w.const_mul θ), integral_const_mul,
            integral_const_mul]
      _ = 1 + θ * ∫ ω, w ω ∂μ + 2 * θ ^ 2 * c ^ 2 * ∫ ω, Real.exp ((w ω / c) ^ 2) ∂μ := by
          rw [integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ 1 + 0 + 2 * θ ^ 2 * c ^ 2 * 2 := by
          rw [hmean, mul_zero]
          gcongr
          exact hc.2.2.2
      _ = 1 + θ ^ 2 * (2 * c) ^ 2 := by ring
      _ ≤ Real.exp (θ ^ 2 * (2 * c) ^ 2) := by
          have := Real.add_one_le_exp (θ ^ 2 * (2 * c) ^ 2)
          linarith
  · push Not at hsmall
    have hpt : ∀ ω, Real.exp (θ * w ω) ≤
        Real.exp (θ ^ 2 * c ^ 2 / 4) * Real.exp ((w ω / c) ^ 2) := by
      intro ω
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ (w ω / c - θ * c / 2) ^ 2 := sq_nonneg _
      have hid : θ * w ω = θ ^ 2 * c ^ 2 / 4 + (w ω / c) ^ 2 - (w ω / c - θ * c / 2) ^ 2 := by
        field_simp [hc.1.ne']; ring
      linarith
    calc
      ∫ ω, Real.exp (θ * w ω) ∂μ
        ≤ ∫ ω, Real.exp (θ ^ 2 * c ^ 2 / 4) * Real.exp ((w ω / c) ^ 2) ∂μ :=
          integral_mono (hint_exp θ) (hc.2.2.1.const_mul _) hpt
      _ = Real.exp (θ ^ 2 * c ^ 2 / 4) * ∫ ω, Real.exp ((w ω / c) ^ 2) ∂μ :=
          integral_const_mul _ _
      _ ≤ Real.exp (θ ^ 2 * c ^ 2 / 4) * 2 := by
          gcongr
          exact hc.2.2.2
      _ ≤ Real.exp (θ ^ 2 * c ^ 2 / 4) * Real.exp 1 := by
          gcongr
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
      _ = Real.exp (θ ^ 2 * c ^ 2 / 4 + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (θ ^ 2 * (2 * c) ^ 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith

/-- Corollary with the paper's explicit constant `η_w = 6 √e ‖w‖_{ψ₂}` whenever `‖w‖_{ψ₂} > 0`. -/
theorem hasSubgaussianMGFParam_six_sqrt_e [IsProbabilityMeasure μ] {w : Ω → ℝ}
    (hw : IsSubgaussian w μ) (hpos : 0 < psi2Norm w μ) (hmean : ∫ ω, w ω ∂μ = 0) :
    HasSubgaussianMGFParam w (6 * Real.sqrt (Real.exp 1) * psi2Norm w μ) μ := by
  have h1_le_sqrt_e : 1 ≤ Real.sqrt (Real.exp 1) :=
    Real.one_le_sqrt.mpr (Real.one_le_exp zero_le_one)
  have hlt : psi2Norm w μ < 3 * Real.sqrt (Real.exp 1) * psi2Norm w μ := by
    nlinarith
  have hc := mem_subgaussianSet_of_gt hw hlt
  have hbase := hasSubgaussianMGFParam_of_mem_subgaussianSet hc hmean
  have heq : 6 * Real.sqrt (Real.exp 1) * psi2Norm w μ =
      2 * (3 * Real.sqrt (Real.exp 1) * psi2Norm w μ) := by ring
  rwa [heq]

end ScalarSubGaussian

section VectorSubGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Definition 3** (`subgvec`): a random vector `w : Ω → EuclideanSpace ℝ (Fin d)` is
sub-Gaussian if every linear projection `ω ↦ ⟪w ω, x⟫` is a scalar sub-Gaussian variable. -/
def IsSubgaussianVec {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), IsSubgaussian (fun ω ↦ inner ℝ (w ω) x) μ

/-- **Definition 3** (`normdef`): the vector Orlicz `ψ₂`-norm
`‖w‖_{ψ₂} = sup_{‖x‖₂ ≤ 1} ‖⟪w, x⟫‖_{ψ₂}`. -/
noncomputable def vecPsi2Norm {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) : ℝ :=
  sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 ∧
    r = psi2Norm (fun ω ↦ inner ℝ (w ω) x) μ}

/-- Unfolding lemma for `vecPsi2Norm`. -/
lemma vecPsi2Norm_def {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) :
    vecPsi2Norm w μ = sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 ∧
      r = psi2Norm (fun ω ↦ inner ℝ (w ω) x) μ} :=
  rfl

/-- The vector `ψ₂`-norm is always nonnegative. -/
lemma vecPsi2Norm_nonneg {d : ℕ} (w : Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) :
    0 ≤ vecPsi2Norm w μ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, _, rfl⟩
  exact psi2Norm_nonneg _ _

/-- Upper bound on the set defining `vecPsi2Norm` for a sub-Gaussian vector. -/
lemma bddAbove_vecPsi2Norm_set [IsProbabilityMeasure μ] {d : ℕ}
    {w : Ω → EuclideanSpace ℝ (Fin d)} (hw : IsSubgaussianVec w μ) :
    BddAbove {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 ∧
      r = psi2Norm (fun ω ↦ inner ℝ (w ω) x) μ} := by
  refine ⟨∑ i : Fin d, psi2Norm (fun ω ↦ inner ℝ (w ω) (EuclideanSpace.single i 1)) μ, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  have hdecomp : (fun ω ↦ inner ℝ (w ω) x) =
      ∑ i : Fin d, fun ω ↦ x i * inner ℝ (w ω) (EuclideanSpace.single i 1) := by
    ext ω
    simp only [Finset.sum_apply]
    have hx_sum : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [EuclideanSpace.single, Pi.single_apply]
    conv_lhs => rw [hx_sum]
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, mul_comm]
  have hsub_term : ∀ i : Fin d,
      IsSubgaussian (fun ω ↦ x i * inner ℝ (w ω) (EuclideanSpace.single i 1)) μ :=
    fun i ↦ isSubgaussian_const_mul (x i) (hw _)
  have hsum_le : ∀ s : Finset (Fin d),
      psi2Norm (∑ i ∈ s, fun ω ↦ x i * inner ℝ (w ω) (EuclideanSpace.single i 1)) μ ≤
        ∑ i ∈ s, psi2Norm (fun ω ↦ x i * inner ℝ (w ω) (EuclideanSpace.single i 1)) μ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [psi2Norm_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hs_sub : IsSubgaussian
          (∑ i ∈ s, fun ω ↦ x i * inner ℝ (w ω) (EuclideanSpace.single i 1)) μ := by
        clear ih ha
        induction s using Finset.induction_on with
        | empty => simp [isSubgaussian_zero]
        | insert b s' hb ih' =>
          rw [Finset.sum_insert hb]
          exact isSubgaussian_add (hsub_term b) ih'
      exact (psi2Norm_add (hsub_term a) hs_sub).trans
        (add_le_add_right ih _)
  rw [hdecomp]
  refine (hsum_le Finset.univ).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [psi2Norm_smul (x i)]
  have hxi : |x i| ≤ 1 := by
    have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans hx
  exact mul_le_of_le_one_left (psi2Norm_nonneg _ _) hxi

/-- For any unit or sub-unit vector `x`, `‖⟪w, x⟫‖_{ψ₂} ≤ ‖w‖_{ψ₂}`. -/
lemma psi2Norm_inner_le_vecPsi2Norm [IsProbabilityMeasure μ] {d : ℕ}
    {w : Ω → EuclideanSpace ℝ (Fin d)} (hw : IsSubgaussianVec w μ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    psi2Norm (fun ω ↦ inner ℝ (w ω) x) μ ≤ vecPsi2Norm w μ :=
  le_csSup (bddAbove_vecPsi2Norm_set hw) ⟨x, hx, rfl⟩

/-- Scaling bound for arbitrary vectors `x : EuclideanSpace ℝ (Fin d)`:
`‖⟪w, x⟫‖_{ψ₂} ≤ ‖x‖ * ‖w‖_{ψ₂}`. -/
lemma psi2Norm_inner_le_norm_mul_vecPsi2Norm [IsProbabilityMeasure μ] {d : ℕ}
    {w : Ω → EuclideanSpace ℝ (Fin d)} (hw : IsSubgaussianVec w μ)
    (x : EuclideanSpace ℝ (Fin d)) :
    psi2Norm (fun ω ↦ inner ℝ (w ω) x) μ ≤ ‖x‖ * vecPsi2Norm w μ := by
  by_cases hx : x = 0
  · subst hx
    have hfun : (fun ω ↦ inner ℝ (w ω) (0 : EuclideanSpace ℝ (Fin d))) = (0 : Ω → ℝ) := by
      ext ω; simp
    rw [hfun, psi2Norm_zero, norm_zero, zero_mul]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
        inv_mul_cancel₀ hx_pos.ne']
    have hlin : (fun ω ↦ inner ℝ (w ω) x) = fun ω ↦ ‖x‖ * inner ℝ (w ω) u := by
      ext ω
      simp only [u, inner_smul_right]
      rw [mul_inv_cancel_left₀ hx_pos.ne']
    rw [hlin, psi2Norm_smul ‖x‖, abs_of_pos hx_pos]
    exact mul_le_mul_of_nonneg_left (psi2Norm_inner_le_vecPsi2Norm hw hu_norm) hx_pos.le

/-- **Lemma 2** (`uppsi`): for any matrix `A : Matrix (Fin d₁) (Fin d₂) ℝ` and any sub-Gaussian
random vector `x : Ω → EuclideanSpace ℝ (Fin d₂)`, `‖A x‖_{ψ₂} ≤ ‖A‖₂ ‖x‖_{ψ₂}`. -/
theorem vecPsi2Norm_toEuclideanLin_le [IsProbabilityMeasure μ] {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₂) ℝ) {x : Ω → EuclideanSpace ℝ (Fin d₂)}
    (hx : IsSubgaussianVec x μ) :
    IsSubgaussianVec (fun ω ↦ Matrix.toEuclideanLin A (x ω)) μ ∧
      vecPsi2Norm (fun ω ↦ Matrix.toEuclideanLin A (x ω)) μ ≤ ‖A‖ * vecPsi2Norm x μ := by
  let L : EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hL_norm : ‖L‖ = ‖A‖ := rfl
  have hadj : ∀ (y : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)),
      inner ℝ (Matrix.toEuclideanLin A v) y = inner ℝ v (L.adjoint y) := by
    intro y v
    exact (ContinuousLinearMap.adjoint_inner_right L v y).symm
  have hsub : IsSubgaussianVec (fun ω ↦ Matrix.toEuclideanLin A (x ω)) μ := by
    intro y
    have heq : (fun ω ↦ inner ℝ (Matrix.toEuclideanLin A (x ω)) y) =
        fun ω ↦ inner ℝ (x ω) (L.adjoint y) := by
      ext ω; exact hadj y (x ω)
    rw [heq]
    exact hx (L.adjoint y)
  refine ⟨hsub, ?_⟩
  refine Real.sSup_le ?_ (mul_nonneg (norm_nonneg A) (vecPsi2Norm_nonneg x μ))
  rintro r ⟨y, hy, rfl⟩
  have heq : (fun ω ↦ inner ℝ (Matrix.toEuclideanLin A (x ω)) y) =
      fun ω ↦ inner ℝ (x ω) (L.adjoint y) := by
    ext ω; exact hadj y (x ω)
  rw [heq]
  have hadj_norm : ‖L.adjoint y‖ ≤ ‖A‖ := by
    calc
      ‖L.adjoint y‖ ≤ ‖L.adjoint‖ * ‖y‖ := L.adjoint.le_opNorm y
      _ = ‖L‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖A‖ * 1 := by
          rw [hL_norm]
          exact mul_le_mul_of_nonneg_left hy (norm_nonneg A)
      _ = ‖A‖ := mul_one _
  calc
    psi2Norm (fun ω ↦ inner ℝ (x ω) (L.adjoint y)) μ
      ≤ ‖L.adjoint y‖ * vecPsi2Norm x μ := psi2Norm_inner_le_norm_mul_vecPsi2Norm hx _
    _ ≤ ‖A‖ * vecPsi2Norm x μ :=
        mul_le_mul_of_nonneg_right hadj_norm (vecPsi2Norm_nonneg x μ)

end VectorSubGaussian

end Papers.arxiv_2410_03218
