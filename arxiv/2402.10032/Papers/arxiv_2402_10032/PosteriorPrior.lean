module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Puchkin, Maxim Rakhuba, "Dimension-free Structured Covariance Estimation",
arXiv:2402.10032, https://arxiv.org/abs/2402.10032.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_10032.KroneckerRearrangement
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.ConditionalProbability
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Gaussian Matrix Prior, Support Set, Shifted Posterior, and Normalizing Constant

Formalizes Section 4 (Step 2) and Appendix F of Nikita Puchkin and Maxim Rakhuba,
*Dimension-free Structured Covariance Estimation* (`arXiv:2402.10032v1`):

- **Gaussian matrix priors, support set, and truncated shifted posterior** (`priorLeft`,
  `priorRight`, `priorMeasure`, `priorAlpha`, `priorBeta`, `posteriorSupport`, `shiftedPrior`,
  `truncatedPosterior`): entrywise Gaussian prior `μ(X, Y) ∝ exp(-(α/2)‖X‖_F² - (β/2)‖Y‖_F²)`,
  truncation set `Υ(U, V)`, and normalized shifted posterior `ρ_{U,V}`.
- **Normalizing constant lower bound (Lemma 4.3, Appendix F)**
  (`one_fourth_le_priorMeasure_real_posteriorSupport_zero`,
  `isProbabilityMeasure_truncatedPosterior`, `truncatedPosterior_le_four_smul_shiftedPrior`):
  second moments under `μ` and `Z = μ(Υ(0,0)) ≥ 1/4`.

## Source correspondence & errata

Corresponds to `main_colt.tex` (`arXiv:2402.10032v1`):
`\eqref{eq:prior_density}`–`\eqref{eq:posterior_density}` (lines 475–508) and Lemma 4.3
(`\label{lem:z}`, lines 510–513; Appendix F, lines 1046–1177).

- **Erratum (Appendix F, `\eqref{eq:fr_norm_3_bound}`, line 1069)**: prints `\leq` inside the
  probability event as a typographical slip for `\geq`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_2402_10032

/-! ### 1. Gaussian Matrix Priors, Support Set, and Truncated Shifted Posterior -/

section Definitions

/-- Left Gaussian matrix prior on `Matrix p p ℝ` with entrywise variance `α⁻¹` (`0 < α`). -/
@[expose] noncomputable def priorLeft {p : Type*} [Fintype p] (α : ℝ) : Measure (Matrix p p ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (p × p))).map
    (fun x ↦ (Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i))

/-- Definitional formula for `priorLeft`. -/
theorem priorLeft_def {p : Type*} [Fintype p] (α : ℝ) : priorLeft (p := p) α =
    (stdGaussian (EuclideanSpace ℝ (p × p))).map
      (fun x ↦ (Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i)) := rfl

/-- Right Gaussian matrix prior on `Matrix q q ℝ` with entrywise variance `β⁻¹` (`0 < β`). -/
@[expose] noncomputable def priorRight {q : Type*} [Fintype q] (β : ℝ) : Measure (Matrix q q ℝ) :=
  (stdGaussian (EuclideanSpace ℝ (q × q))).map
    (fun y ↦ (Real.sqrt β)⁻¹ • Matrix.of fun k l ↦ y.ofLp (l, k))

/-- Definitional formula for `priorRight`. -/
theorem priorRight_def {q : Type*} [Fintype q] (β : ℝ) : priorRight (q := q) β =
    (stdGaussian (EuclideanSpace ℝ (q × q))).map
      (fun y ↦ (Real.sqrt β)⁻¹ • Matrix.of fun k l ↦ y.ofLp (l, k)) := rfl

/-- Joint Gaussian matrix prior `μ` on `Matrix p p ℝ × Matrix q q ℝ`
(`\eqref{eq:prior_density}`). -/
@[expose] noncomputable def priorMeasure {p q : Type*} [Fintype p] [Fintype q] (α β : ℝ) :
    Measure (Matrix p p ℝ × Matrix q q ℝ) := (priorLeft α).prod (priorRight β)

/-- Definitional formula for `priorMeasure`. -/
theorem priorMeasure_def {p q : Type*} [Fintype p] [Fintype q] (α β : ℝ) :
    priorMeasure (p := p) (q := q) α β = (priorLeft α).prod (priorRight β) := rfl

/-- Prior inverse-variance parameter `α = max_j r(Φ_j)²` (`\eqref{eq:alpha_beta}`),
padded with `0`. -/
@[expose] noncomputable def priorAlpha {K p : Type*} [Fintype K] [Fintype p] [DecidableEq p]
    (Φ : K → Matrix p p ℝ) : ℝ :=
  (insert 0 (Finset.univ.image fun j ↦ opEffectiveRank (Φ j) ^ 2)).max'
    (Finset.insert_nonempty _ _)

/-- Definitional formula for `priorAlpha`. -/
theorem priorAlpha_def {K p : Type*} [Fintype K] [Fintype p] [DecidableEq p]
    (Φ : K → Matrix p p ℝ) : priorAlpha Φ = (insert 0 (Finset.univ.image fun j ↦
      opEffectiveRank (Φ j) ^ 2)).max' (Finset.insert_nonempty _ _) := rfl

/-- Prior inverse-variance parameter `β = max_j r(Ψ_j)²` (`\eqref{eq:alpha_beta}`),
padded with `0`. -/
@[expose] noncomputable def priorBeta {K q : Type*} [Fintype K] [Fintype q] [DecidableEq q]
    (Ψ : K → Matrix q q ℝ) : ℝ :=
  (insert 0 (Finset.univ.image fun j ↦ opEffectiveRank (Ψ j) ^ 2)).max'
    (Finset.insert_nonempty _ _)

/-- Definitional formula for `priorBeta`. -/
theorem priorBeta_def {K q : Type*} [Fintype K] [Fintype q] [DecidableEq q]
    (Ψ : K → Matrix q q ℝ) : priorBeta Ψ = (insert 0 (Finset.univ.image fun j ↦
      opEffectiveRank (Ψ j) ^ 2)).max' (Finset.insert_nonempty _ _) := rfl

/-- Truncation support set `Υ(U, V)` (`\eqref{eq:support}`) for the PAC-Bayesian posterior. -/
@[expose] noncomputable def posteriorSupport {K p q : Type*}
    [Fintype K] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ)
    (U : Matrix p p ℝ) (V : Matrix q q ℝ) : Set (Matrix p p ℝ × Matrix q q ℝ) :=
  let Sigma := ∑ j : K, Φ j ⊗ₖ Ψ j
  let A_Φ := ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) • Φ j
  let A_Ψ := ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) • Ψ j
  open scoped Matrix.Norms.Frobenius in
  { pq | ‖CFC.sqrt Sigma * ((pq.1 - U) ⊗ₖ (pq.2 - V)) * CFC.sqrt Sigma‖ ^ 2 ≤
      4 * Sigma.trace ^ 2 / (α * β) ∧ ‖CFC.sqrt A_Φ * (pq.1 - U) * CFC.sqrt A_Φ‖ ^ 2 ≤
      (4 / α) * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) * (Φ j).trace) ^ 2 ∧
    ‖CFC.sqrt A_Ψ * (pq.2 - V) * CFC.sqrt A_Ψ‖ ^ 2 ≤
      (4 / β) * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) * (Ψ j).trace) ^ 2 }

/-- Membership characterization for `posteriorSupport`. -/
theorem mem_posteriorSupport_iff {K p q : Type*}
    [Fintype K] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ)
    (U : Matrix p p ℝ) (V : Matrix q q ℝ) (pq : Matrix p p ℝ × Matrix q q ℝ) :
    pq ∈ posteriorSupport Φ Ψ α β U V ↔
      let Sigma := ∑ j : K, Φ j ⊗ₖ Ψ j
      let A_Φ := ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) • Φ j
      let A_Ψ := ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) • Ψ j
      open scoped Matrix.Norms.Frobenius in
      ‖CFC.sqrt Sigma * ((pq.1 - U) ⊗ₖ (pq.2 - V)) * CFC.sqrt Sigma‖ ^ 2 ≤
        4 * Sigma.trace ^ 2 / (α * β) ∧ ‖CFC.sqrt A_Φ * (pq.1 - U) * CFC.sqrt A_Φ‖ ^ 2 ≤
        (4 / α) * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) * (Φ j).trace) ^ 2 ∧
      ‖CFC.sqrt A_Ψ * (pq.2 - V) * CFC.sqrt A_Ψ‖ ^ 2 ≤
        (4 / β) * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) * (Ψ j).trace) ^ 2 :=
  Iff.rfl

/-- Shifted Gaussian prior obtained by translating `(X, Y) ~ priorMeasure α β` by `(U, V)`. -/
@[expose] noncomputable def shiftedPrior {p q : Type*} [Fintype p] [Fintype q]
    (α β : ℝ) (U : Matrix p p ℝ) (V : Matrix q q ℝ) : Measure (Matrix p p ℝ × Matrix q q ℝ) :=
  (priorMeasure α β).map (fun pq ↦ (pq.1 + U, pq.2 + V))

/-- Definitional formula for `shiftedPrior`. -/
theorem shiftedPrior_def {p q : Type*} [Fintype p] [Fintype q] (α β : ℝ)
    (U : Matrix p p ℝ) (V : Matrix q q ℝ) : shiftedPrior α β U V =
    (priorMeasure α β).map (fun pq ↦ (pq.1 + U, pq.2 + V)) := rfl

/-- Truncated shifted posterior `ρ_{U,V}` (`\eqref{eq:posterior_density}`), defined by conditioning
`shiftedPrior α β U V` on `posteriorSupport Φ Ψ α β U V`. -/
@[expose] noncomputable def truncatedPosterior {K p q : Type*}
    [Fintype K] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ)
    (U : Matrix p p ℝ) (V : Matrix q q ℝ) : Measure (Matrix p p ℝ × Matrix q q ℝ) :=
  (shiftedPrior α β U V)[|posteriorSupport Φ Ψ α β U V]

/-- Definitional formula for `truncatedPosterior`. -/
theorem truncatedPosterior_def {K p q : Type*}
    [Fintype K] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ)
    (U : Matrix p p ℝ) (V : Matrix q q ℝ) : truncatedPosterior Φ Ψ α β U V =
    (shiftedPrior α β U V)[|posteriorSupport Φ Ψ α β U V] := rfl

end Definitions

/-! ### 2. Basic Measurability, Probability Instances, and Symmetry Properties -/

section BasicProperties

private noncomputable def opNorm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖M‖

private lemma opNorm_nonneg {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    0 ≤ opNorm M := by open scoped Matrix.Norms.L2Operator in exact norm_nonneg M

private lemma measurable_matrix {α m n : Type*} [MeasurableSpace α] {f : α → Matrix m n ℝ}
    (hf : ∀ i j, Measurable (fun a ↦ f a i j)) : Measurable f := by
  change Measurable (fun a (i : m) (j : n) ↦ f a i j)
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j; exact hf i j

private lemma measurable_priorLeftMap {p : Type*} (α : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (p × p) ↦
      (Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i)) := measurable_matrix fun i j ↦
    measurable_const.mul ((measurable_pi_apply (j, i)).comp (WithLp.measurable_ofLp 2 _))

private lemma measurable_trace_mul_left {p : Type*} [Fintype p] (U : Matrix p p ℝ) :
    Measurable (fun X : Matrix p p ℝ ↦ (U * X).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (Matrix.measurable_apply (i := j) (j := i))

private lemma measurable_frobenius_norm_sq {m n α : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace α] {f : α → Matrix m n ℝ} (hf : ∀ i j, Measurable (fun a ↦ f a i j)) :
    Measurable (fun a ↦ (open scoped Matrix.Norms.Frobenius in ‖f a‖ ^ 2)) := by
  have heq : (fun a ↦ (open scoped Matrix.Norms.Frobenius in ‖f a‖ ^ 2)) =
      fun a ↦ ∑ i : m, ∑ j : n, f a i j ^ 2 := by ext a; open scoped Matrix.Norms.Frobenius in
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]; simp
  rw [heq]; exact Finset.measurable_sum _ fun i _ ↦
    Finset.measurable_sum _ fun j _ ↦ (hf i j).pow_const 2

private lemma measurable_shiftPair {p q : Type*} (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1 + U, pq.2 + V)) :=
  (measurable_matrix fun i j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).add measurable_const).prodMk
    (measurable_matrix fun i j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd).add measurable_const)

private lemma isProbabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

instance isProbabilityMeasure_priorLeft {p : Type*} [Fintype p] (α : ℝ) :
    IsProbabilityMeasure (priorLeft (p := p) α) :=
  isProbabilityMeasure_map (measurable_priorLeftMap α)

instance isProbabilityMeasure_priorRight {q : Type*} [Fintype q] (β : ℝ) :
    IsProbabilityMeasure (priorRight (q := q) β) :=
  isProbabilityMeasure_map (measurable_priorLeftMap β)

instance isProbabilityMeasure_priorMeasure {p q : Type*} [Fintype p] [Fintype q] (α β : ℝ) :
    IsProbabilityMeasure (priorMeasure (p := p) (q := q) α β) :=
  Measure.prod.instIsProbabilityMeasure (priorLeft α) (priorRight β)

instance isProbabilityMeasure_shiftedPrior {p q : Type*} [Fintype p] [Fintype q]
    (α β : ℝ) (U : Matrix p p ℝ) (V : Matrix q q ℝ) : IsProbabilityMeasure (shiftedPrior α β U V) :=
  isProbabilityMeasure_map (measurable_shiftPair U V)

/-- Every `opEffectiveRank (Φ j) ^ 2` is bounded above by `priorAlpha Φ`. -/
theorem le_priorAlpha {K p : Type*} [Fintype K] [Fintype p] [DecidableEq p]
    (Φ : K → Matrix p p ℝ) (j : K) : opEffectiveRank (Φ j) ^ 2 ≤ priorAlpha Φ := by
  rw [priorAlpha_def]
  exact Finset.le_max' (insert 0 (Finset.univ.image fun j ↦ opEffectiveRank (Φ j) ^ 2)) _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- `priorAlpha Φ` is always nonnegative. -/
theorem priorAlpha_nonneg {K p : Type*} [Fintype K] [Fintype p] [DecidableEq p]
    (Φ : K → Matrix p p ℝ) : 0 ≤ priorAlpha Φ := Finset.le_max' _ _ (Finset.mem_insert_self 0 _)

/-- Whenever some `Φ j` is nonzero positive semidefinite, `1 ≤ priorAlpha Φ`. -/
theorem one_le_priorAlpha {K p : Type*} [Fintype K] [Fintype p] [DecidableEq p]
    {Φ : K → Matrix p p ℝ} {j : K} (hΦ : (Φ j).PosSemidef) (hΦ0 : Φ j ≠ 0) : 1 ≤ priorAlpha Φ :=
  (by nlinarith [one_le_opEffectiveRank hΦ hΦ0] : 1 ≤ opEffectiveRank (Φ j) ^ 2).trans
    (le_priorAlpha Φ j)

/-- Whenever some `Φ j` is nonzero positive semidefinite, `0 < priorAlpha Φ`. -/
theorem priorAlpha_pos {K p : Type*} [Fintype K] [Fintype p] [DecidableEq p]
    {Φ : K → Matrix p p ℝ} {j : K} (hΦ : (Φ j).PosSemidef) (hΦ0 : Φ j ≠ 0) : 0 < priorAlpha Φ :=
  zero_lt_one.trans_le (one_le_priorAlpha hΦ hΦ0)

/-- Every `opEffectiveRank (Ψ j) ^ 2` is bounded above by `priorBeta Ψ`. -/
theorem le_priorBeta {K q : Type*} [Fintype K] [Fintype q] [DecidableEq q]
    (Ψ : K → Matrix q q ℝ) (j : K) : opEffectiveRank (Ψ j) ^ 2 ≤ priorBeta Ψ := by
  rw [priorBeta_def]
  exact Finset.le_max' (insert 0 (Finset.univ.image fun j ↦ opEffectiveRank (Ψ j) ^ 2)) _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- `priorBeta Ψ` is always nonnegative. -/
theorem priorBeta_nonneg {K q : Type*} [Fintype K] [Fintype q] [DecidableEq q]
    (Ψ : K → Matrix q q ℝ) : 0 ≤ priorBeta Ψ := Finset.le_max' _ _ (Finset.mem_insert_self 0 _)

/-- Whenever some `Ψ j` is nonzero positive semidefinite, `1 ≤ priorBeta Ψ`. -/
theorem one_le_priorBeta {K q : Type*} [Fintype K] [Fintype q] [DecidableEq q]
    {Ψ : K → Matrix q q ℝ} {j : K} (hΨ : (Ψ j).PosSemidef) (hΨ0 : Ψ j ≠ 0) : 1 ≤ priorBeta Ψ :=
  (by nlinarith [one_le_opEffectiveRank hΨ hΨ0] : 1 ≤ opEffectiveRank (Ψ j) ^ 2).trans
    (le_priorBeta Ψ j)

/-- Whenever some `Ψ j` is nonzero positive semidefinite, `0 < priorBeta Ψ`. -/
theorem priorBeta_pos {K q : Type*} [Fintype K] [Fintype q] [DecidableEq q]
    {Ψ : K → Matrix q q ℝ} {j : K} (hΨ : (Ψ j).PosSemidef) (hΨ0 : Ψ j ≠ 0) : 0 < priorBeta Ψ :=
  zero_lt_one.trans_le (one_le_priorBeta hΨ hΨ0)

private lemma measurable_conj_frobenius_norm_sq {n α : Type*} [Fintype n] [MeasurableSpace α]
    (S : Matrix n n ℝ) {f : α → Matrix n n ℝ} (hf : ∀ i j, Measurable (fun a ↦ f a i j)) :
    Measurable (fun a ↦ (open scoped Matrix.Norms.Frobenius in ‖S * f a * S‖ ^ 2)) := by
  refine measurable_frobenius_norm_sq fun i j ↦ ?_; simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun c _ ↦
    (Finset.measurable_sum _ fun d _ ↦ measurable_const.mul (hf d c)).mul measurable_const

/-- The support set `posteriorSupport Φ Ψ α β U V` is measurable. -/
theorem measurableSet_posteriorSupport {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ)
    (U : Matrix p p ℝ) (V : Matrix q q ℝ) : MeasurableSet (posteriorSupport Φ Ψ α β U V) := by
  let Sigma := ∑ j : K, Φ j ⊗ₖ Ψ j
  let A_Φ := ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) • Φ j
  let A_Ψ := ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) • Ψ j
  have hm1 := measurable_conj_frobenius_norm_sq (CFC.sqrt Sigma)
    (f := fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1 - U) ⊗ₖ (pq.2 - V)) fun ⟨i, k⟩ ⟨j, l⟩ ↦ by
      simp only [kroneckerMap_apply, Matrix.sub_apply]
      exact (((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).sub
        measurable_const).mul
        (((Matrix.measurable_apply (i := k) (j := l)).comp measurable_snd).sub measurable_const)
  have hm2 := measurable_conj_frobenius_norm_sq (CFC.sqrt A_Φ)
    (f := fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ pq.1 - U) fun i j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).sub measurable_const
  have hm3 := measurable_conj_frobenius_norm_sq (CFC.sqrt A_Ψ)
    (f := fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ pq.2 - V) fun i j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd).sub measurable_const
  have h1 := measurableSet_le hm1 (measurable_const :
    Measurable fun _ : Matrix p p ℝ × Matrix q q ℝ ↦ 4 * Sigma.trace ^ 2 / (α * β))
  have h2 := measurableSet_le hm2 (measurable_const :
    Measurable fun _ : Matrix p p ℝ × Matrix q q ℝ ↦
      (4 / α) * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) * (Φ j).trace) ^ 2)
  have h3 := measurableSet_le hm3 (measurable_const :
    Measurable fun _ : Matrix p p ℝ × Matrix q q ℝ ↦
      (4 / β) * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) * (Ψ j).trace) ^ 2)
  convert (h1.inter (h2.inter h3)) using 1
  ext pq; simp [posteriorSupport, Sigma, A_Φ, A_Ψ, Set.mem_inter_iff]

/-- Translation invariance of `posteriorSupport`: `(X + U, Y + V) ∈ Υ(U, V) ↔ (X, Y) ∈ Υ(0, 0)`. -/
theorem add_mem_posteriorSupport_iff {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ)
    (U : Matrix p p ℝ) (V : Matrix q q ℝ) (pq : Matrix p p ℝ × Matrix q q ℝ) :
    (pq.1 + U, pq.2 + V) ∈ posteriorSupport Φ Ψ α β U V ↔ pq ∈ posteriorSupport Φ Ψ α β 0 0 := by
  simp [mem_posteriorSupport_iff]

/-- Central symmetry of `posteriorSupport Φ Ψ α β 0 0` under `(X, Y) ↦ (-X, -Y)`. -/
theorem neg_mem_posteriorSupport_zero_iff {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ) (pq : Matrix p p ℝ × Matrix q q ℝ) :
    (-pq.1, -pq.2) ∈ posteriorSupport Φ Ψ α β 0 0 ↔ pq ∈ posteriorSupport Φ Ψ α β 0 0 := by
  simp only [mem_posteriorSupport_iff, sub_zero]
  have hk : (-pq.1) ⊗ₖ (-pq.2) = pq.1 ⊗ₖ pq.2 := by ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]
  have hl (A B : Matrix p p ℝ) : (open scoped Matrix.Norms.Frobenius in ‖A * (-B) * A‖ ^ 2) =
      (open scoped Matrix.Norms.Frobenius in ‖A * B * A‖ ^ 2) := by
    open scoped Matrix.Norms.Frobenius in rw [Matrix.mul_neg, Matrix.neg_mul, norm_neg]
  have hr (A B : Matrix q q ℝ) : (open scoped Matrix.Norms.Frobenius in ‖A * (-B) * A‖ ^ 2) =
      (open scoped Matrix.Norms.Frobenius in ‖A * B * A‖ ^ 2) := by
    open scoped Matrix.Norms.Frobenius in rw [Matrix.mul_neg, Matrix.neg_mul, norm_neg]
  rw [hk, hl _ pq.1, hr _ pq.2]

private noncomputable def shiftEquiv {p q : Type*} (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    (Matrix p p ℝ × Matrix q q ℝ) ≃ᵐ (Matrix p p ℝ × Matrix q q ℝ) where
  toFun pq := (pq.1 + U, pq.2 + V); invFun pq := (pq.1 - U, pq.2 - V)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp
  measurable_toFun := measurable_shiftPair U V
  measurable_invFun := by simpa [sub_eq_add_neg] using measurable_shiftPair (-U) (-V)

/-- The shifted prior mass of `posteriorSupport Φ Ψ α β U V` equals the prior mass of
`posteriorSupport Φ Ψ α β 0 0`. -/
theorem shiftedPrior_posteriorSupport {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    shiftedPrior α β U V (posteriorSupport Φ Ψ α β U V) =
      priorMeasure α β (posteriorSupport Φ Ψ α β 0 0) := by
  rw [shiftedPrior_def, Measure.map_apply (measurable_shiftPair U V)
    (measurableSet_posteriorSupport _ _ _ _ _ _)]
  exact congrArg (priorMeasure α β) (Set.ext fun pq ↦ add_mem_posteriorSupport_iff Φ Ψ α β U V pq)

/-- The shifted prior real probability of `posteriorSupport Φ Ψ α β U V` equals the prior real
probability of `posteriorSupport Φ Ψ α β 0 0`. -/
theorem shiftedPrior_real_posteriorSupport {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    (shiftedPrior α β U V).real (posteriorSupport Φ Ψ α β U V) =
      (priorMeasure α β).real (posteriorSupport Φ Ψ α β 0 0) := by
  simp only [Measure.real, shiftedPrior_posteriorSupport]

/-- `truncatedPosterior Φ Ψ α β U V` is the pushforward of `truncatedPosterior Φ Ψ α β 0 0` under
`(X, Y) ↦ (X + U, Y + V)`. -/
theorem truncatedPosterior_eq_map_add {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (α β : ℝ) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    truncatedPosterior Φ Ψ α β U V =
      (truncatedPosterior Φ Ψ α β 0 0).map (fun pq ↦ (pq.1 + U, pq.2 + V)) := by
  rw [truncatedPosterior_def, truncatedPosterior_def]
  simp only [ProbabilityTheory.cond, shiftedPrior_def]
  have h0 : (priorMeasure α β).map (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1 + 0, pq.2 + 0)) =
      priorMeasure α β := by simp
  have hpre : (shiftEquiv U V) ⁻¹' posteriorSupport Φ Ψ α β U V =
      posteriorSupport Φ Ψ α β 0 0 := Set.ext fun pq ↦ add_mem_posteriorSupport_iff Φ Ψ α β U V pq
  rw [h0]; change ((priorMeasure α β).map (shiftEquiv U V) (posteriorSupport Φ Ψ α β U V))⁻¹ •
    ((priorMeasure α β).map (shiftEquiv U V)).restrict (posteriorSupport Φ Ψ α β U V) =
    Measure.map (shiftEquiv U V) ((priorMeasure α β (posteriorSupport Φ Ψ α β 0 0))⁻¹ •
      (priorMeasure α β).restrict (posteriorSupport Φ Ψ α β 0 0))
  rw [Measure.map_smul _ (shiftEquiv U V).measurable.aemeasurable, MeasurableEquiv.restrict_map,
    Measure.map_apply (shiftEquiv U V).measurable (measurableSet_posteriorSupport _ _ _ _ _ _),
    hpre]

end BasicProperties

/-! ### 3. Second-Moment Expectations and Lemma 4.3 (`\label{lem:z}`, Appendix F) -/

section LemmaZ

private lemma integrable_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [show (fun a ↦ ∑ i ∈ insert x t, f i a) = fun a ↦ f x a + ∑ i ∈ t, f i a by
      ext a; exact Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_eval_stdGaussian {ι : Type*} [Fintype ι] (c : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x.ofLp c) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa using IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ ι))
    (EuclideanSpace.proj (𝕜 := ℝ) c) 2 (by simp)

private lemma integral_eval_mul_eval_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) : ∫ x : EuclideanSpace ℝ ι, x.ofLp a * x.ofLp b ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      if a = b then 1 else 0 := by
  have hcov := covariance_eval_multivariateGaussian (ι := ι) (μ := 0) Matrix.PosSemidef.one a b
  rw [multivariateGaussian_zero_one] at hcov
  have hm (c : ι) : ∫ x : EuclideanSpace ℝ ι, x.ofLp c ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
    rw [show (fun x : EuclideanSpace ℝ ι ↦ x.ofLp c) = EuclideanSpace.proj (𝕜 := ℝ) c by ext; rfl]
    exact integral_strongDual_stdGaussian _
  rw [covariance_eq_sub (memLp_eval_stdGaussian a) (memLp_eval_stdGaussian b),
    hm a, hm b, mul_zero, sub_zero] at hcov
  simpa [Matrix.one_apply] using hcov

private lemma integrable_eval_mul_eval_stdGaussian {ι : Type*} [Fintype ι] (a b : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x.ofLp a * x.ofLp b)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
  (memLp_eval_stdGaussian a).integrable_mul (memLp_eval_stdGaussian b)

private noncomputable def quadEntry {p : Type*} (α : ℝ) (A B : Matrix p p ℝ)
    (ij kl : p × p) (x : EuclideanSpace ℝ (p × p)) : ℝ := A ij.1 ij.2 * B kl.1 kl.2 *
    (((Real.sqrt α)⁻¹ * x.ofLp (ij.2, kl.1)) * ((Real.sqrt α)⁻¹ * x.ofLp (ij.1, kl.2)))

private lemma integrable_quadEntry {p : Type*} [Fintype p] (α : ℝ) (A B : Matrix p p ℝ)
    (ij kl : p × p) :
    Integrable (quadEntry α A B ij kl) (stdGaussian (EuclideanSpace ℝ (p × p))) := by
  rw [show quadEntry α A B ij kl = fun x ↦
      (A ij.1 ij.2 * B kl.1 kl.2 * ((Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹)) *
        (x.ofLp (ij.2, kl.1) * x.ofLp (ij.1, kl.2)) by ext x; dsimp [quadEntry]; ring]
  exact (integrable_eval_mul_eval_stdGaussian (ij.2, kl.1) (ij.1, kl.2)).const_mul _

private lemma trace_mul_transpose_mul_mul_unvec {p : Type*} [Fintype p]
    {α : ℝ} (A B : Matrix p p ℝ) (x : EuclideanSpace ℝ (p × p)) :
    (A * ((Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i))ᵀ * B *
      ((Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i))).trace =
      ∑ ij : p × p, ∑ kl : p × p, quadEntry α A B ij kl x := by
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    quadEntry, Finset.sum_mul]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  conv_rhs => enter [2, i, 2, k]; rw [Finset.sum_comm]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma measurable_trace_mul_transpose_mul_mul {p : Type*} [Fintype p] (A B : Matrix p p ℝ) :
    Measurable (fun X : Matrix p p ℝ ↦ (A * Xᵀ * B * X).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun l _ ↦
    (Finset.measurable_sum _ fun j _ ↦ (Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (Matrix.measurable_apply (i := j) (j := k))).mul
      measurable_const).mul (Matrix.measurable_apply (i := l) (j := i))

private lemma integrable_trace_mul_transpose_mul_mul_priorLeft {p : Type*} [Fintype p]
    {α : ℝ} (A B : Matrix p p ℝ) :
    Integrable (fun X : Matrix p p ℝ ↦ (A * Xᵀ * B * X).trace) (priorLeft α) := by
  rw [priorLeft_def, integrable_map_measure
    (measurable_trace_mul_transpose_mul_mul A B).aestronglyMeasurable
    (measurable_priorLeftMap α).aemeasurable,
    show ((fun X : Matrix p p ℝ ↦ (A * Xᵀ * B * X).trace) ∘
      fun x : EuclideanSpace ℝ (p × p) ↦ (Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i)) =
      fun x ↦ ∑ ij : p × p, ∑ kl : p × p, quadEntry α A B ij kl x by
      ext x; exact trace_mul_transpose_mul_mul_unvec A B x]
  exact integrable_sum _ fun ij _ ↦ integrable_sum _ fun kl _ ↦ integrable_quadEntry α A B ij kl

/-- Bilinear second moment of a Gaussian random matrix `X ~ priorLeft α`:
`𝔼[(A Xᵀ B X).trace] = α⁻¹ * A.trace * B.trace`. -/
theorem integral_trace_mul_transpose_mul_mul_priorLeft {p : Type*} [Fintype p]
    {α : ℝ} (hα : 0 < α) (A B : Matrix p p ℝ) :
    ∫ X : Matrix p p ℝ, (A * Xᵀ * B * X).trace ∂(priorLeft α) = α⁻¹ * (A.trace * B.trace) := by
  classical
  rw [priorLeft_def, integral_map (measurable_priorLeftMap α).aemeasurable
    (measurable_trace_mul_transpose_mul_mul A B).aestronglyMeasurable]
  simp_rw [show ∀ x : EuclideanSpace ℝ (p × p),
      (A * ((Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i))ᵀ * B *
        ((Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i))).trace =
      ∑ ij : p × p, ∑ kl : p × p, quadEntry α A B ij kl x from
    trace_mul_transpose_mul_mul_unvec A B]
  have hsq : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hα.le]
  rw [integral_finsetSum _ fun ij _ ↦ integrable_sum _ fun kl _ ↦ integrable_quadEntry α A B ij kl]
  calc ∑ ij : p × p, ∫ x, ∑ kl : p × p, quadEntry α A B ij kl x
        ∂(stdGaussian (EuclideanSpace ℝ (p × p)))
      = ∑ ij : p × p, ∑ kl : p × p, (A ij.1 ij.2 * B kl.1 kl.2 * α⁻¹) *
          (if (ij.2, kl.1) = (ij.1, kl.2) then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [integral_finsetSum _ fun kl _ ↦ integrable_quadEntry α A B ij kl]
        refine Finset.sum_congr rfl fun kl _ ↦ ?_
        rw [show quadEntry α A B ij kl = fun x ↦ (A ij.1 ij.2 * B kl.1 kl.2 * α⁻¹) *
            (x.ofLp (ij.2, kl.1) * x.ofLp (ij.1, kl.2)) by
            ext x; dsimp [quadEntry]; rw [← hsq]; ring,
          integral_const_mul, integral_eval_mul_eval_stdGaussian]
    _ = ∑ i : p, ∑ k : p, A i i * B k k * α⁻¹ := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hlk; simp [Ne.symm hlk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · intro j _ hji
          exact Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = α⁻¹ * (A.trace * B.trace) := by
        simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma posSemidef_sum_smul {K n : Type*} [Fintype K]
    {w : K → ℝ} (hw : ∀ j, 0 ≤ w j) {M : K → Matrix n n ℝ} (hM : ∀ j, (M j).PosSemidef) :
    (∑ j : K, w j • M j).PosSemidef :=
  Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦
    (hM j).smul (hw j)

private lemma posSemidef_sum_kronecker {K p q : Type*} [Fintype K] [Finite p] [Finite q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef) :
    (∑ j : K, Φ j ⊗ₖ Ψ j).PosSemidef :=
  Finset.sum_induction _ _ (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦
    (hΦ j).kronecker (hΨ j)

private lemma trace_sum_kronecker_quadratic {K p q : Type*} [Fintype K] [Fintype p] [Fintype q]
    (Φ : K → Matrix p p ℝ) (Ψ : K → Matrix q q ℝ) (X : Matrix p p ℝ) (Y : Matrix q q ℝ) :
    ((∑ j : K, Φ j ⊗ₖ Ψ j) * (X ⊗ₖ Y)ᵀ * (∑ k : K, Φ k ⊗ₖ Ψ k) * (X ⊗ₖ Y)).trace =
      ∑ j : K, ∑ k : K, (Φ j * Xᵀ * Φ k * X).trace * (Ψ j * Yᵀ * Ψ k * Y).trace := by
  simp only [Finset.sum_mul, Finset.mul_sum, trace_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    trace_kronecker]

/-- First second-moment identity in Appendix F (`\eqref{eq:fr_norm_1_bound}`):
`𝔼_{(X,Y)~μ}[‖Σ^{1/2}(X ⊗ Y)Σ^{1/2}‖_F²] = Tr(Σ)² / (α β)`. -/
theorem integral_frobenius_norm_sq_sqrt_kronecker_sqrt_priorMeasure {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : open scoped Matrix.Norms.Frobenius in
    let Sigma := ∑ j : K, Φ j ⊗ₖ Ψ j
    ∫ pq : Matrix p p ℝ × Matrix q q ℝ,
        ‖CFC.sqrt Sigma * (pq.1 ⊗ₖ pq.2) * CFC.sqrt Sigma‖ ^ 2 ∂(priorMeasure α β) =
      Sigma.trace ^ 2 / (α * β) := by
  open scoped Matrix.Norms.Frobenius in
  intro Sigma
  have hSigma : Sigma.PosSemidef := posSemidef_sum_kronecker hΦ hΨ
  have hintegrand : (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
      ‖CFC.sqrt Sigma * (pq.1 ⊗ₖ pq.2) * CFC.sqrt Sigma‖ ^ 2) =
      fun pq ↦ ∑ j : K, ∑ k : K, (Φ j * pq.1ᵀ * Φ k * pq.1).trace *
        (Ψ j * pq.2ᵀ * Ψ k * pq.2).trace := by
    ext pq; rw [frobenius_norm_sq_sqrt_mul_mul_sqrt hSigma, trace_sum_kronecker_quadratic]
  have hint_jk (j k : K) : Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
      (Φ j * pq.1ᵀ * Φ k * pq.1).trace * (Ψ j * pq.2ᵀ * Ψ k * pq.2).trace)
      ((priorLeft α).prod (priorRight β)) :=
    (integrable_trace_mul_transpose_mul_mul_priorLeft (Φ j) (Φ k)).mul_prod
      (integrable_trace_mul_transpose_mul_mul_priorLeft (Ψ j) (Ψ k))
  rw [hintegrand, priorMeasure_def, integral_finsetSum (Finset.univ : Finset K) fun j _ ↦
    integrable_sum _ fun k _ ↦ hint_jk j k]
  have htr : Sigma.trace = ∑ j : K, (Φ j).trace * (Ψ j).trace := by
    simp [Sigma, trace_sum, trace_kronecker]
  calc ∑ j : K, ∫ pq, ∑ k : K,
        (Φ j * pq.1ᵀ * Φ k * pq.1).trace * (Ψ j * pq.2ᵀ * Ψ k * pq.2).trace
        ∂((priorLeft α).prod (priorRight β))
      = ∑ j : K, ∑ k : K, (∫ X, (Φ j * Xᵀ * Φ k * X).trace ∂(priorLeft α)) *
          (∫ Y, (Ψ j * Yᵀ * Ψ k * Y).trace ∂(priorRight β)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum (Finset.univ : Finset K) fun k _ ↦ hint_jk j k]
        exact Finset.sum_congr rfl fun k _ ↦
          integral_prod_mul (μ := priorLeft α) (ν := priorRight β)
            (fun X ↦ (Φ j * Xᵀ * Φ k * X).trace) (fun Y ↦ (Ψ j * Yᵀ * Ψ k * Y).trace)
    _ = ∑ j : K, ∑ k : K, (α⁻¹ * ((Φ j).trace * (Φ k).trace)) *
          (β⁻¹ * ((Ψ j).trace * (Ψ k).trace)) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_trace_mul_transpose_mul_mul_priorLeft hα,
          show priorRight β = priorLeft β from rfl,
          integral_trace_mul_transpose_mul_mul_priorLeft hβ]
    _ = (∑ j : K, (Φ j).trace * (Ψ j).trace) ^ 2 / (α * β) := by
        rw [sq, div_eq_mul_inv, mul_inv, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = Sigma.trace ^ 2 / (α * β) := by rw [htr]

/-- Second second-moment identity in Appendix F (`\eqref{eq:fr_norm_2_bound}`):
`𝔼_{X~priorLeft α}[‖(∑_j ‖Ψ_j‖ Φ_j)^{1/2} X (∑_j ‖Ψ_j‖ Φ_j)^{1/2}‖_F²]`
`= α⁻¹ (∑_j ‖Ψ_j‖ Tr(Φ_j))²`. -/
theorem integral_frobenius_norm_sq_sqrt_left_priorLeft {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} (Ψ : K → Matrix q q ℝ)
    (hΦ : ∀ j, (Φ j).PosSemidef) {α : ℝ} (hα : 0 < α) : open scoped Matrix.Norms.Frobenius in
    let A_Φ := ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) • Φ j
    ∫ X : Matrix p p ℝ, ‖CFC.sqrt A_Φ * X * CFC.sqrt A_Φ‖ ^ 2 ∂(priorLeft α) =
      α⁻¹ * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) * (Φ j).trace) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  intro A_Φ
  have hA : A_Φ.PosSemidef := posSemidef_sum_smul (fun j ↦ opNorm_nonneg (Ψ j)) hΦ
  rw [show (fun X : Matrix p p ℝ ↦ ‖CFC.sqrt A_Φ * X * CFC.sqrt A_Φ‖ ^ 2) =
      fun X ↦ (A_Φ * Xᵀ * A_Φ * X).trace by ext X; exact frobenius_norm_sq_sqrt_mul_mul_sqrt hA X,
    integral_trace_mul_transpose_mul_mul_priorLeft hα A_Φ A_Φ,
    show A_Φ.trace = ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) * (Φ j).trace by
      simp [A_Φ, trace_sum, trace_smul, smul_eq_mul], sq]

/-- Third second-moment identity in Appendix F (`\eqref{eq:fr_norm_3_bound}`):
`𝔼_{Y~priorRight β}[‖(∑_j ‖Φ_j‖ Ψ_j)^{1/2} Y (∑_j ‖Φ_j‖ Ψ_j)^{1/2}‖_F²]`
`= β⁻¹ (∑_j ‖Φ_j‖ Tr(Ψ_j))²`. -/
theorem integral_frobenius_norm_sq_sqrt_right_priorRight {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (Φ : K → Matrix p p ℝ) {Ψ : K → Matrix q q ℝ}
    (hΨ : ∀ j, (Ψ j).PosSemidef) {β : ℝ} (hβ : 0 < β) : open scoped Matrix.Norms.Frobenius in
    let A_Ψ := ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) • Ψ j
    ∫ Y : Matrix q q ℝ, ‖CFC.sqrt A_Ψ * Y * CFC.sqrt A_Ψ‖ ^ 2 ∂(priorRight β) =
      β⁻¹ * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) * (Ψ j).trace) ^ 2 :=
  integral_frobenius_norm_sq_sqrt_left_priorLeft Φ hΨ hβ

private lemma markov_fourth_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_int : Integrable f μ)
    (hf_nn : ∀ ω, 0 ≤ f ω) {m : ℝ} (hm_nn : 0 ≤ m) (hint_eq : ∫ ω, f ω ∂μ = m) :
    μ.real {ω | 4 * m < f ω} ≤ 1 / 4 := by
  rcases eq_or_lt_of_le hm_nn with rfl | hm_pos
  · rw [mul_zero] at *
    have hae : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hint_eq
    have hnull : μ {ω | 0 < f ω} = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae; exact measure_mono_null (fun _ hω ↦ ne_of_gt hω) hae
    simp [Measure.real, hnull]
  · have hc_pos : 0 < 4 * m := by positivity
    have hmono : (4 * m) * μ.real {ω | 4 * m < f ω} ≤ (4 * m) * μ.real {ω | 4 * m ≤ f ω} :=
      mul_le_mul_of_nonneg_left (measureReal_mono fun _ (hω : 4 * m < f _) ↦ le_of_lt hω) hc_pos.le
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf_nn) hf_int (4 * m)
    rw [hint_eq] at hmarkov; exact le_of_mul_le_mul_left (by linarith [hmono.trans hmarkov]) hc_pos

/-- **Lemma 4.3 (`\label{lem:z}`, Appendix F)**: the normalizing constant `Z = μ(Υ(0, 0))` is at
least `1 / 4` whenever `0 < α`, `0 < β`, and all `Φ j`, `Ψ j` are positive semidefinite. -/
theorem one_fourth_le_priorMeasure_real_posteriorSupport_zero {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    1 / 4 ≤ (priorMeasure α β).real (posteriorSupport Φ Ψ α β 0 0) := by
  open scoped Matrix.Norms.Frobenius in
  let Sigma := ∑ j : K, Φ j ⊗ₖ Ψ j
  let A_Φ := ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) • Φ j
  let A_Ψ := ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) • Ψ j
  have hSigma : Sigma.PosSemidef := posSemidef_sum_kronecker hΦ hΨ
  have hA_Φ : A_Φ.PosSemidef := posSemidef_sum_smul (fun j ↦ opNorm_nonneg (Ψ j)) hΦ
  have hA_Ψ : A_Ψ.PosSemidef := posSemidef_sum_smul (fun j ↦ opNorm_nonneg (Φ j)) hΨ
  let f₁ : Matrix p p ℝ × Matrix q q ℝ → ℝ :=
    fun pq ↦ ‖CFC.sqrt Sigma * (pq.1 ⊗ₖ pq.2) * CFC.sqrt Sigma‖ ^ 2
  let f₂ : Matrix p p ℝ → ℝ := fun X ↦ ‖CFC.sqrt A_Φ * X * CFC.sqrt A_Φ‖ ^ 2
  let f₃ : Matrix q q ℝ → ℝ := fun Y ↦ ‖CFC.sqrt A_Ψ * Y * CFC.sqrt A_Ψ‖ ^ 2
  let m₁ : ℝ := Sigma.trace ^ 2 / (α * β)
  let m₂ : ℝ := α⁻¹ * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) * (Φ j).trace) ^ 2
  let m₃ : ℝ := β⁻¹ * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) * (Ψ j).trace) ^ 2
  have hf₁_int : Integrable f₁ (priorMeasure α β) := by
    rw [show f₁ = fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ ∑ j : K, ∑ k : K,
        (Φ j * pq.1ᵀ * Φ k * pq.1).trace * (Ψ j * pq.2ᵀ * Ψ k * pq.2).trace by
      ext pq; simp only [f₁, frobenius_norm_sq_sqrt_mul_mul_sqrt hSigma]
      rw [trace_sum_kronecker_quadratic], priorMeasure_def]
    exact integrable_sum _ fun j _ ↦ integrable_sum _ fun k _ ↦
      (integrable_trace_mul_transpose_mul_mul_priorLeft (Φ j) (Φ k)).mul_prod
        (integrable_trace_mul_transpose_mul_mul_priorLeft (Ψ j) (Ψ k))
  have hf₂_int : Integrable f₂ (priorLeft α) := by
    rw [show f₂ = fun X ↦ (A_Φ * Xᵀ * A_Φ * X).trace by
      ext X; exact frobenius_norm_sq_sqrt_mul_mul_sqrt hA_Φ X]
    exact integrable_trace_mul_transpose_mul_mul_priorLeft A_Φ A_Φ
  have hf₃_int : Integrable f₃ (priorRight β) := by
    rw [show f₃ = fun Y ↦ (A_Ψ * Yᵀ * A_Ψ * Y).trace by
      ext Y; exact frobenius_norm_sq_sqrt_mul_mul_sqrt hA_Ψ Y]
    exact integrable_trace_mul_transpose_mul_mul_priorLeft A_Ψ A_Ψ
  have hb₁ : (priorMeasure α β).real {pq | 4 * m₁ < f₁ pq} ≤ 1 / 4 :=
    markov_fourth_bound hf₁_int (fun _ ↦ sq_nonneg _) (by positivity)
      (integral_frobenius_norm_sq_sqrt_kronecker_sqrt_priorMeasure hΦ hΨ hα hβ)
  have hb₂ : (priorMeasure α β).real {pq : Matrix p p ℝ × Matrix q q ℝ | 4 * m₂ < f₂ pq.1} ≤
      1 / 4 := by
    rw [show {pq : Matrix p p ℝ × Matrix q q ℝ | 4 * m₂ < f₂ pq.1} = {X | 4 * m₂ < f₂ X} ×ˢ Set.univ
      by ext; simp, priorMeasure_def, Measure.real, Measure.prod_prod, measure_univ, mul_one]
    exact markov_fourth_bound hf₂_int (fun _ ↦ sq_nonneg _) (by positivity)
      (integral_frobenius_norm_sq_sqrt_left_priorLeft Ψ hΦ hα)
  have hb₃ : (priorMeasure α β).real {pq : Matrix p p ℝ × Matrix q q ℝ | 4 * m₃ < f₃ pq.2} ≤
      1 / 4 := by
    rw [show {pq : Matrix p p ℝ × Matrix q q ℝ | 4 * m₃ < f₃ pq.2} = Set.univ ×ˢ {Y | 4 * m₃ < f₃ Y}
      by ext; simp, priorMeasure_def, Measure.real, Measure.prod_prod, measure_univ, one_mul]
    exact markov_fourth_bound hf₃_int (fun _ ↦ sq_nonneg _) (by positivity)
      (integral_frobenius_norm_sq_sqrt_right_priorRight Φ hΨ hβ)
  let E₁ := {pq : Matrix p p ℝ × Matrix q q ℝ | 4 * m₁ < f₁ pq}
  let E₂ := {pq : Matrix p p ℝ × Matrix q q ℝ | 4 * m₂ < f₂ pq.1}
  let E₃ := {pq : Matrix p p ℝ × Matrix q q ℝ | 4 * m₃ < f₃ pq.2}
  have hunion : (priorMeasure α β).real (E₁ ∪ E₂ ∪ E₃) ≤ 3 / 4 := by
    linarith [hb₁, hb₂, hb₃, measureReal_union_le (μ := priorMeasure α β) E₁ E₂,
      measureReal_union_le (μ := priorMeasure α β) (E₁ ∪ E₂) E₃]
  have hcompl : (E₁ ∪ E₂ ∪ E₃)ᶜ = posteriorSupport Φ Ψ α β 0 0 := by
    ext pq; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt,
      mem_posteriorSupport_iff, sub_zero, E₁, E₂, E₃, f₁, f₂, f₃, m₁, m₂, m₃, Sigma, A_Φ, A_Ψ]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1.trans_eq (by ring), h2.trans_eq (by ring),
      h3.trans_eq (by ring)⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1.trans_eq (by ring), h2.trans_eq (by ring)⟩, h3.trans_eq (by ring)⟩⟩
  have hmeas_u : MeasurableSet (E₁ ∪ E₂ ∪ E₃) := by
    rw [← compl_compl (E₁ ∪ E₂ ∪ E₃), hcompl]
    exact (measurableSet_posteriorSupport _ _ _ _ _ _).compl
  rw [← hcompl, measureReal_compl hmeas_u, probReal_univ]; linarith

/-- Positivity of the normalizing constant
`shiftedPrior α β U V (posteriorSupport Φ Ψ α β U V) ≠ 0`. -/
theorem shiftedPrior_posteriorSupport_ne_zero {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    shiftedPrior α β U V (posteriorSupport Φ Ψ α β U V) ≠ 0 := by
  rw [shiftedPrior_posteriorSupport]; intro h0
  have hreal : (priorMeasure α β).real (posteriorSupport Φ Ψ α β 0 0) = 0 := by
    simp [Measure.real, h0]
  linarith [one_fourth_le_priorMeasure_real_posteriorSupport_zero hΦ hΨ hα hβ]

/-- `truncatedPosterior Φ Ψ α β U V` is a probability measure whenever `0 < α`, `0 < β`, and all
`Φ j`, `Ψ j` are positive semidefinite. -/
theorem isProbabilityMeasure_truncatedPosterior {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    IsProbabilityMeasure (truncatedPosterior Φ Ψ α β U V) := by
  rw [truncatedPosterior_def]
  exact cond_isProbabilityMeasure (shiftedPrior_posteriorSupport_ne_zero hΦ hΨ hα hβ U V)

/-- Upper domination `truncatedPosterior Φ Ψ α β U V ≤ 4 • shiftedPrior α β U V`
(from `Z ≥ 1/4`). -/
theorem truncatedPosterior_le_four_smul_shiftedPrior {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    truncatedPosterior Φ Ψ α β U V ≤ (4 : ℝ≥0∞) • shiftedPrior α β U V := by
  have hge : ENNReal.ofReal (1 / 4) ≤ shiftedPrior α β U V (posteriorSupport Φ Ψ α β U V) := by
    rw [shiftedPrior_posteriorSupport, ← ENNReal.ofReal_toReal
      (measure_ne_top (priorMeasure α β) (posteriorSupport Φ Ψ α β 0 0))]
    exact ENNReal.ofReal_le_ofReal
      (one_fourth_le_priorMeasure_real_posteriorSupport_zero hΦ hΨ hα hβ)
  rw [show ENNReal.ofReal (1 / 4) = (4 : ℝ≥0∞)⁻¹ by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num] at hge
  rw [truncatedPosterior_def, ProbabilityTheory.cond]; intro s
  simp only [smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_posteriorSupport _ _ _ _ _ _)]
  exact mul_le_mul' (ENNReal.inv_le_iff_inv_le.mpr hge) (measure_mono Set.inter_subset_left)

end LemmaZ

end Papers.arxiv_2402_10032
