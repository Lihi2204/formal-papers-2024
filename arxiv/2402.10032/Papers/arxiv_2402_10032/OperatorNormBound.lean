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
public import Papers.arxiv_2402_10032.OrliczSubgaussian
public import Papers.arxiv_2402_10032.PosteriorConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2402_10032.PacBayes
import Papers.arxiv_2402_10032.PosteriorMoments
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Dimension-Free Operator-Norm Bound for Rearranged Covariance Error

Formalizes Lemma 3.2 and Section 4 (Step 4 PAC-Bayes assembly) of
Nikita Puchkin and Maxim Rakhuba, *Dimension-free Structured Covariance Estimation*
(`arXiv:2402.10032v1`):

1. **Dimension-free operator-norm bound (Lemma 3.2)**
   (`measureReal_l2_opNorm_rearrangement_sampleCov_sub_le`,
   `measureReal_l2_opNorm_rearrangement_sampleCov_sub_le_four_mul`,
   `measureReal_l2_opNorm_rearrangement_sampleCov_sub_le_of_standardized`):
   under `HasQuadFormExpMoment` (`Assumption 2.3`) and the sample-size condition
   `(1/(2n)) (max r(Φ_j)² + max r(Ψ_j)²) + log(4/δ)/n ≤ 1`, proves the high-probability bound
   with repaired sharp PAC-Bayes factor `(5/2) * ω * S * √(13/(2n) (α+β) + 13 log(4/δ)/n)` (and
   its `4 * ...` corollary) under standard Lean axioms.
2. **Counterexample for Step 3 (`\eqref{eq:exp_moment_bound}`)**:
   `exists_counterexample_step3_exp_moment_bound` demonstrates that on the support set
   `Υ([1], [1])`, the pointwise bound `log E exp(ν Xᵀ(P⊗Q)X - ν E[Xᵀ(P⊗Q)X]) ≤ 13 ω² ν² S²`
   under `13 ω² ν² S² ≤ 1` can fail when `K = p = q = 1`, `(P, Q) = ([3], [2])`, and
   `P(X = 0) = 1/2`, `P(X = ±√2) = 1/4` (`ω = 1`).

## Source correspondence & errata

Corresponds to `main_colt.tex` (`arXiv:2402.10032v1`): Lemma 3.2
(`\label{lem:op_norm_bound}`, `\eqref{eq:delta_condition}`, lines 398–414) and Section 4 (lines
514–645).

- **Erratum 1 (Step 3 `\eqref{eq:exp_moment_bound}`, lines 555–571)**: relies on Lemma 4.4 with
  constant `13` (counterexample in `PosteriorConcentration.lean`). Using the sharp support bound
  `52 S^2` makes `52 ω² ν² S² ≤ 1` valid `ρ_{U,V}`-a.e., while marginal sign-flip symmetry
  (`PosteriorMoments.lean`) recovers `13 S^2` in expectation under `ρ_{U,V}`.
- **Erratum 2 (Step 4 final optimization, lines 627–645)**: from `ν R ≤ A ν² + B` with
  `ν = √(B / A)`, dividing `2 B` by `ν` yields `R ≤ 2 √(AB)`, whereas lines 640–644 omit the
  factor `2`. Combining the sharp support scale (`52 = 4 * 13`), marginal-symmetry expectation
  (`13 S^2`), and exact Step 4 algebra yields factor `5/2` (and `4` without expectation symmetry).
-/

public section

open Matrix MeasureTheory ProbabilityTheory InformationTheory Real
open scoped BigOperators ENNReal NNReal Kronecker MatrixOrder InnerProductSpace

namespace Papers.arxiv_2402_10032

/-! ### 1. Dimension-Free Operator-Norm Bound (Lemma 3.2) -/

section OpNormBound

private noncomputable def opNorm {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖M‖

private lemma integrable_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [show (fun a ↦ ∑ i ∈ insert x t, f i a) = fun a ↦ f x a + ∑ i ∈ t, f i a by
      ext a; exact Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_matrix {α m n : Type*} [MeasurableSpace α] {f : α → Matrix m n ℝ}
    (hf : ∀ i j, Measurable (fun a ↦ f a i j)) : Measurable f := by
  change Measurable (fun a (i : m) (j : n) ↦ f a i j)
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j; exact hf i j

private lemma measurable_priorLeftMap {p : Type*} (α : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (p × p) ↦
      (Real.sqrt α)⁻¹ • Matrix.of fun i j ↦ x.ofLp (j, i)) := measurable_matrix fun i j ↦
    measurable_const.mul ((measurable_pi_apply (j, i)).comp (WithLp.measurable_ofLp 2 _))

private lemma measurable_shiftPair {p q : Type*} (U : Matrix p p ℝ) (V : Matrix q q ℝ) :
    Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ (pq.1 + U, pq.2 + V)) :=
  (measurable_matrix fun i j ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst).add measurable_const).prodMk
    (measurable_matrix fun i j ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_snd).add measurable_const)

private lemma memLp_eval_stdGaussian {ι : Type*} [Fintype ι] (c : ι) :
    MemLp (fun x : EuclideanSpace ℝ ι ↦ x.ofLp c) 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa using IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ ι))
    (EuclideanSpace.proj (𝕜 := ℝ) c) 2 (by simp)

private lemma integrable_entry_priorLeft {p : Type*} [Fintype p] (α : ℝ) (i j : p) :
    Integrable (fun X : Matrix p p ℝ ↦ X i j) (priorLeft α) := by
  rw [priorLeft_def, integrable_map_measure
    (Matrix.measurable_apply (i := i) (j := j)).aestronglyMeasurable
    (measurable_priorLeftMap α).aemeasurable]
  simp only [Function.comp_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact ((memLp_eval_stdGaussian (j, i)).integrable one_le_two).const_mul _

private lemma integrable_entry_mul_entry_priorMeasure {p q : Type*} [Fintype p] [Fintype q]
    (α β : ℝ) (i j : p) (k l : q) :
    Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ pq.1 i j * pq.2 k l)
      (priorMeasure α β) := by
  rw [priorMeasure_def]
  exact (integrable_entry_priorLeft α i j).mul_prod (integrable_entry_priorLeft β k l)

private lemma integrable_bilin_shiftedPrior {p q : Type*} [Fintype p] [Fintype q]
    (α β : ℝ) (U₀ : Matrix p p ℝ) (V₀ : Matrix q q ℝ)
    (g : Matrix p p ℝ → Matrix q q ℝ → ℝ)
    (hg : ∃ (c : p × p → q × q → ℝ) (d₁ : p × p → ℝ) (d₂ : q × q → ℝ) (d₀ : ℝ),
      ∀ P Q, g P Q = (∑ a : p × p, ∑ b : q × q, c a b * (P a.1 a.2 * Q b.1 b.2)) +
        (∑ a : p × p, d₁ a * P a.1 a.2) + (∑ b : q × q, d₂ b * Q b.1 b.2) + d₀) :
    Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ g pq.1 pq.2)
      (shiftedPrior α β U₀ V₀) := by
  rcases hg with ⟨c, d₁, d₂, d₀, hrep⟩
  rw [shiftedPrior_def]
  have hm : Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ g pq.1 pq.2) := by
    simp_rw [hrep]
    exact (((Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      measurable_const.mul (((Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)))).add
      (Finset.measurable_sum _ fun a _ ↦
        measurable_const.mul (Matrix.measurable_apply.comp measurable_fst))).add
      (Finset.measurable_sum _ fun b _ ↦
        measurable_const.mul (Matrix.measurable_apply.comp measurable_snd))).add measurable_const
  rw [integrable_map_measure hm.aestronglyMeasurable (measurable_shiftPair U₀ V₀).aemeasurable]
  have heq : (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ g (pq.1 + U₀) (pq.2 + V₀)) =
      fun pq ↦ (∑ a : p × p, ∑ b : q × q, c a b * (pq.1 a.1 a.2 * pq.2 b.1 b.2)) +
        (∑ a : p × p, (d₁ a + ∑ b : q × q, c a b * V₀ b.1 b.2) * pq.1 a.1 a.2) +
        (∑ b : q × q, (d₂ b + ∑ a : p × p, c a b * U₀ a.1 a.2) * pq.2 b.1 b.2) +
        ((∑ a : p × p, ∑ b : q × q, c a b * (U₀ a.1 a.2 * V₀ b.1 b.2)) +
          (∑ a : p × p, d₁ a * U₀ a.1 a.2) + (∑ b : q × q, d₂ b * V₀ b.1 b.2) + d₀) := by
    ext pq
    simp only [hrep, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
      mul_assoc]
    have hcomm : (∑ a : p × p, ∑ b : q × q, c a b * (U₀ a.1 a.2 * pq.2 b.1 b.2)) =
        ∑ b : q × q, ∑ a : p × p, c a b * (U₀ a.1 a.2 * pq.2 b.1 b.2) := Finset.sum_comm
    have hcomm2 : (∑ a : p × p, ∑ b : q × q, c a b * (pq.1 a.1 a.2 * V₀ b.1 b.2)) =
        ∑ a : p × p, ∑ b : q × q, c a b * (V₀ b.1 b.2 * pq.1 a.1 a.2) :=
      Finset.sum_congr (ι := p × p) (M := ℝ) rfl fun a _ ↦
        Finset.sum_congr (ι := q × q) (M := ℝ) rfl fun b _ ↦ by ring
    rw [hcomm, hcomm2]; ring
  rw [Function.comp_def, heq]
  refine (((integrable_sum _ fun a _ ↦ integrable_sum _ fun b _ ↦
    (integrable_entry_mul_entry_priorMeasure α β a.1 a.2 b.1 b.2).const_mul _).add
    (integrable_sum _ fun a _ ↦ ?_)).add
    (integrable_sum _ fun b _ ↦ ?_)).add (integrable_const _)
  · rw [priorMeasure_def]
    exact ((integrable_entry_priorLeft α a.1 a.2).comp_fst (ν := priorRight β)).const_mul _
  · rw [priorMeasure_def]
    exact ((integrable_entry_priorLeft β b.1 b.2).comp_snd (μ := priorLeft α)).const_mul _

private lemma integrable_bilin_truncatedPosterior {K p q : Type*} [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (U₀ : Matrix p p ℝ) (V₀ : Matrix q q ℝ)
    (g : Matrix p p ℝ → Matrix q q ℝ → ℝ)
    (hg : ∃ (c : p × p → q × q → ℝ) (d₁ : p × p → ℝ) (d₂ : q × q → ℝ) (d₀ : ℝ),
      ∀ P Q, g P Q = (∑ a : p × p, ∑ b : q × q, c a b * (P a.1 a.2 * Q b.1 b.2)) +
        (∑ a : p × p, d₁ a * P a.1 a.2) + (∑ b : q × q, d₂ b * Q b.1 b.2) + d₀) :
    Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ g pq.1 pq.2)
      (truncatedPosterior Φ Ψ α β U₀ V₀) :=
  Integrable.mono_measure ((integrable_bilin_shiftedPrior α β U₀ V₀ g hg).smul_measure
    (by norm_num)) (truncatedPosterior_le_four_smul_shiftedPrior hΦ hΨ hα hβ U₀ V₀)

private lemma trace_mul_transpose_mul_mul_bilin {p q : Type*} [Fintype p] [Fintype q]
    (Z : Matrix q p ℝ) (P : Matrix p p ℝ) (Q : Matrix q q ℝ) :
    (Zᵀ * Qᵀ * Z * P).trace = ∑ a : p × p, ∑ b : q × q,
      (Z b.2 a.2 * Z b.1 a.1) * (P a.1 a.2 * Q b.1 b.2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset p) = _) fun i _ ↦
    Finset.sum_congr (rfl : (Finset.univ : Finset p) = _) fun j _ ↦
    Finset.sum_congr (rfl : (Finset.univ : Finset q) = _) fun k _ ↦
    Finset.sum_congr (rfl : (Finset.univ : Finset q) = _) fun l _ ↦ by ring

private lemma trace_kronecker_mul_bilin {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix (p × q) (p × q) ℝ) (P : Matrix p p ℝ) (Q : Matrix q q ℝ) :
    ((P ⊗ₖ Q) * M).trace = ∑ a : p × p, ∑ b : q × q,
      (M (a.2, b.2) (a.1, b.1)) * (P a.1 a.2 * Q b.1 b.2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun y _ ↦ by ring

private lemma measurable_conj_frobenius_norm_sq {n α : Type*} [Fintype n] [MeasurableSpace α]
    (A : Matrix n n ℝ) {f : α → Matrix n n ℝ} (hf : ∀ i j, Measurable (fun a ↦ f a i j)) :
    Measurable (fun a ↦ (open scoped Matrix.Norms.Frobenius in ‖A * f a * A‖ ^ 2)) := by
  have heq : (fun a ↦ (open scoped Matrix.Norms.Frobenius in ‖A * f a * A‖ ^ 2)) =
      fun a ↦ ∑ i : n, ∑ j : n, (∑ k : n, ∑ l : n, A i k * f a k l * A l j) ^ 2 := by
    ext a; open scoped Matrix.Norms.Frobenius in
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  rw [heq]; refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
    (measurable_const.mul (hf k l)).mul measurable_const).pow_const 2

private lemma measurable_kronQuadTrace {p q : Type*} [Fintype p] [Fintype q] :
    Measurable (Function.uncurry
      (fun (Z : Matrix q p ℝ) (pq : Matrix p p ℝ × Matrix q q ℝ) ↦
        (Zᵀ * pq.2ᵀ * Z * pq.1).trace)) := by
  have heq : Function.uncurry
      (fun (Z : Matrix q p ℝ) (pq : Matrix p p ℝ × Matrix q q ℝ) ↦
        (Zᵀ * pq.2ᵀ * Z * pq.1).trace) =
      fun x : Matrix q p ℝ × (Matrix p p ℝ × Matrix q q ℝ) ↦
        ∑ i : p, ∑ k : p, ∑ l : q, ∑ j : q,
          x.1 j i * x.2.2 l j * x.1 l k * x.2.1 k i := by
    ext ⟨Z, P, Q⟩
    simp only [Function.uncurry_apply_pair, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.sum_mul]
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
    Finset.measurable_sum _ fun l _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hZ1 : Measurable (fun x : Matrix q p ℝ × (Matrix p p ℝ × Matrix q q ℝ) ↦ x.1 j i) :=
    (Matrix.measurable_apply (i := j) (j := i)).comp measurable_fst
  have hQ : Measurable (fun x : Matrix q p ℝ × (Matrix p p ℝ × Matrix q q ℝ) ↦ x.2.2 l j) :=
    (Matrix.measurable_apply (i := l) (j := j)).comp (measurable_snd.comp measurable_snd)
  have hZ2 : Measurable (fun x : Matrix q p ℝ × (Matrix p p ℝ × Matrix q q ℝ) ↦ x.1 l k) :=
    (Matrix.measurable_apply (i := l) (j := k)).comp measurable_fst
  have hP : Measurable (fun x : Matrix q p ℝ × (Matrix p p ℝ × Matrix q q ℝ) ↦ x.2.1 k i) :=
    (Matrix.measurable_apply (i := k) (j := i)).comp (measurable_fst.comp measurable_snd)
  exact ((hZ1.mul hQ).mul hZ2).mul hP

private lemma measurable_kronMatrixTrace {p q : Type*} [Fintype p] [Fintype q]
    (Sigma : Matrix (p × q) (p × q) ℝ) :
    Measurable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦ ((pq.1 ⊗ₖ pq.2) * Sigma).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
    Fintype.sum_prod_type]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    Finset.measurable_sum _ fun x _ ↦ Finset.measurable_sum _ fun y _ ↦ ?_
  exact (((Matrix.measurable_apply (i := i) (j := x)).comp measurable_fst).mul
    ((Matrix.measurable_apply (i := j) (j := y)).comp measurable_snd)).mul measurable_const

private lemma log_integral_exp_nonneg_of_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg_int : Integrable g P) (hexp_int : Integrable (fun ω ↦ Real.exp (g ω)) P)
    (hg_zero : ∫ ω, g ω ∂P = 0) :
    0 ≤ Real.log (∫ ω, Real.exp (g ω) ∂P) := by
  have hpt : ∀ ω, g ω + 1 ≤ Real.exp (g ω) := fun ω ↦ Real.add_one_le_exp (g ω)
  have hlin : ∫ ω, (g ω + 1) ∂P ≤ ∫ ω, Real.exp (g ω) ∂P :=
    integral_mono (hg_int.add (integrable_const 1)) hexp_int hpt
  rw [integral_add hg_int (integrable_const 1), hg_zero, zero_add, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hlin
  exact Real.log_nonneg hlin

/-- **Lemma 3.2**: dimension-free high-probability upper bound on
`‖rearrangement (sampleCov (fun i ↦ (X i).vec) - Sigma)‖` for i.i.d. centered matrix-valued
samples with `Sigma = ∑ j, Φ j ⊗ₖ Ψ j` satisfying `HasQuadFormExpMoment` (`Assumption 2.3`).
Under `(1/(2n)) (max r(Φ_j)² + max r(Ψ_j)²) + log(4/δ)/n ≤ 1`, the rearranged empirical error
is bounded by `(5/2) * ω * (∑ j, ‖Φ j‖ * ‖Ψ j‖) * √(13/(2n) (α + β) + 13 log(4/δ)/n)` with
probability at least `1 - δ` (see `README.md` / `README.md#formalization-notes` for the exact
constant derivation). -/
theorem measureReal_l2_opNorm_rearrangement_sampleCov_sub_le
    {Ω K p q : Type*} [MeasurableSpace Ω] [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → Matrix q p ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_int : ∀ a b : p × q, Integrable (fun ω ↦ (X₀ ω).vec a * (X₀ ω).vec b) P)
    {X : Fin n → Ω → Matrix q p ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ i, IdentDistrib (X i) X₀ P P)
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    (hSigma : ∀ a b : p × q, (∑ j : K, Φ j ⊗ₖ Ψ j) a b = ∫ ω, (X₀ ω).vec a * (X₀ ω).vec b ∂P)
    {ω : ℝ} (hX₀_orlicz : HasQuadFormExpMoment (fun ω' ↦ (X₀ ω').vec) (∑ j : K, Φ j ⊗ₖ Ψ j) ω P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hdelta_cond : (1 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
      Real.log (4 / δ) / (n : ℝ) ≤ 1) :
    1 - δ ≤ P.real {ω' |
      (open scoped Matrix.Norms.L2Operator in
        ‖rearrangement (sampleCov (fun i ↦ (X i ω').vec) - ∑ j : K, Φ j ⊗ₖ Ψ j)‖) ≤
      (5 / 2 : ℝ) * ω * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) *
        Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
          13 * Real.log (4 / δ) / (n : ℝ))} := by
  let Sigma : Matrix (p × q) (p × q) ℝ := ∑ j : K, Φ j ⊗ₖ Ψ j
  let α : ℝ := priorAlpha Φ
  let β : ℝ := priorBeta Ψ
  let S : ℝ := ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
    (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)
  let B : ℝ := (1 / (2 * (n : ℝ))) * (α + β) + Real.log (4 / δ) / (n : ℝ)
  have hω_pos : 0 < ω := hX₀_orlicz.pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_nn : 0 ≤ α := priorAlpha_nonneg Φ
  have hβ_nn : 0 ≤ β := priorBeta_nonneg Ψ
  have hlog4δ_pos : 0 < Real.log (4 / δ) :=
    Real.log_pos ((one_lt_div hδ_pos).mpr (by linarith))
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by
    open scoped Matrix.Norms.L2Operator in exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsqrt_eq : Real.sqrt ((13 / (2 * (n : ℝ))) * (α + β) + 13 * Real.log (4 / δ) / (n : ℝ)) =
      Real.sqrt 13 * Real.sqrt B := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 13)]
    congr 1; dsimp only [B]; ring
  rcases isEmpty_or_nonempty p with hp | hp
  · have : IsEmpty (p × p) := inferInstance
    have hzero : ∀ ω', (open scoped Matrix.Norms.L2Operator in
        ‖rearrangement (sampleCov (fun i ↦ (X i ω').vec) - Sigma)‖) = 0 := fun ω' ↦ by
      rw [Subsingleton.elim (rearrangement (sampleCov (fun i ↦ (X i ω').vec) - Sigma)) 0]
      open scoped Matrix.Norms.L2Operator in exact norm_zero
    have hsub : Set.univ ⊆ {ω' | (open scoped Matrix.Norms.L2Operator in
        ‖rearrangement (sampleCov (fun i ↦ (X i ω').vec) - Sigma)‖) ≤
        (5 / 2 : ℝ) * ω * S * Real.sqrt (13 * B)} := fun ω' _ ↦ by
      rw [Set.mem_ofPred_eq, hzero]; positivity
    have huniv : 1 - δ ≤ P.real Set.univ := by rw [probReal_univ]; linarith
    refine huniv.trans ((measureReal_mono hsub (measure_ne_top P _)).trans_eq ?_)
    congr 1 with ω'; simp [Sigma, S, B, α, β, hsqrt_eq, Real.sqrt_mul]
  rcases isEmpty_or_nonempty q with hq | hq
  · have : IsEmpty (q × q) := inferInstance
    have hzero : ∀ ω', (open scoped Matrix.Norms.L2Operator in
        ‖rearrangement (sampleCov (fun i ↦ (X i ω').vec) - Sigma)‖) = 0 := fun ω' ↦ by
      rw [Subsingleton.elim (rearrangement (sampleCov (fun i ↦ (X i ω').vec) - Sigma)) 0]
      open scoped Matrix.Norms.L2Operator in exact norm_zero
    have hsub : Set.univ ⊆ {ω' | (open scoped Matrix.Norms.L2Operator in
        ‖rearrangement (sampleCov (fun i ↦ (X i ω').vec) - Sigma)‖) ≤
        (5 / 2 : ℝ) * ω * S * Real.sqrt (13 * B)} := fun ω' _ ↦ by
      rw [Set.mem_ofPred_eq, hzero]; positivity
    have huniv : 1 - δ ≤ P.real Set.univ := by rw [probReal_univ]; linarith
    refine huniv.trans ((measureReal_mono hsub (measure_ne_top P _)).trans_eq ?_)
    congr 1 with ω'; simp [Sigma, S, B, α, β, hsqrt_eq, Real.sqrt_mul]
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hSigma0 : Sigma = 0 := by
      have hterm0 : ∀ j ∈ (Finset.univ : Finset K),
          (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
            (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
          open scoped Matrix.Norms.L2Operator in
          exact mul_nonneg (norm_nonneg _) (norm_nonneg _)).mp hS0.symm
      dsimp only [Sigma]; refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj0 := hterm0 j hj
      rcases mul_eq_zero.mp hj0 with h1 | h2
      · open scoped Matrix.Norms.L2Operator in
        rw [norm_eq_zero.mp h1, zero_kronecker]
      · open scoped Matrix.Norms.L2Operator in
        rw [norm_eq_zero.mp h2, kronecker_zero]
    have hX0_ae : ∀ᵐ ω' ∂P, X₀ ω' = 0 := by
      have hcomp : ∀ a : p × q, ∀ᵐ ω' ∂P, (X₀ ω').vec a = 0 := by
        intro a
        have hint0 : ∫ ω', (X₀ ω').vec a * (X₀ ω').vec a ∂P = 0 := by
          have haa : (∑ j : K, Φ j ⊗ₖ Ψ j) a a = 0 := by
            change Sigma a a = 0; rw [hSigma0, Matrix.zero_apply]
          rw [← hSigma a a, haa]
        have hae := (integral_eq_zero_iff_of_nonneg (fun ω' ↦ mul_self_nonneg _)
          (hX₀_int a a)).mp hint0
        exact hae.mono fun ω' hω' ↦ mul_self_eq_zero.mp hω'
      rw [← Filter.eventually_all] at hcomp
      filter_upwards [hcomp] with ω' hω'
      ext j i; exact hω' (i, j)
    have hXi_ae : ∀ i : Fin n, ∀ᵐ ω' ∂P, X i ω' = 0 := by
      intro i
      have hmeas_ne : MeasurableSet ({M : Matrix q p ℝ | M ≠ 0}) :=
        (measurableSet_singleton 0).compl
      have heq := (hX_ident i).measure_mem_eq hmeas_ne
      rw [ae_iff] at hX0_ae ⊢
      exact heq.trans hX0_ae
    rw [← Filter.eventually_all] at hXi_ae
    let E₀ : Set Ω := {ω' | ∀ i : Fin n, X i ω' = 0}
    have hE₀_meas : MeasurableSet E₀ := by
      have heq : E₀ = ⋂ i : Fin n, X i ⁻¹' {0} := by ext ω'; simp [E₀]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ (hX_meas i) (measurableSet_singleton 0)
    have hE₀_compl : P E₀ᶜ = 0 := ae_iff.mp hXi_ae
    have hE₀_real : P.real E₀ = 1 := by
      have hc := measureReal_compl hE₀_meas (μ := P)
      rw [probReal_univ, measureReal_def, hE₀_compl, ENNReal.toReal_zero] at hc
      linarith
    have hsub0 : E₀ ⊆ {ω' | (open scoped Matrix.Norms.L2Operator in
        ‖rearrangement (sampleCov (fun i ↦ (X i ω').vec) - ∑ j : K, Φ j ⊗ₖ Ψ j)‖) ≤
        (5 / 2 : ℝ) * ω * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
          (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) *
          Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
            13 * Real.log (4 / δ) / (n : ℝ))} := by
      intro ω' hω'
      have hω'' : ∀ i : Fin n, X i ω' = 0 := hω'
      rw [Set.mem_ofPred_eq]
      have hsc0 : sampleCov (fun i ↦ (X i ω').vec) = 0 := by
        ext a b; simp [sampleCov_apply, hω'']
      change (open scoped Matrix.Norms.L2Operator in
        ‖rearrangement (sampleCov (fun i ↦ (X i ω').vec) - Sigma)‖) ≤
        (5 / 2 : ℝ) * ω * S * Real.sqrt ((13 / (2 * (n : ℝ))) * (α + β) +
          13 * Real.log (4 / δ) / (n : ℝ))
      rw [hsc0, hSigma0, sub_zero, rearrangement_zero]
      open scoped Matrix.Norms.L2Operator in rw [norm_zero]
      positivity
    have h1 : 1 ≤ P.real {ω' | (open scoped Matrix.Norms.L2Operator in
        ‖rearrangement (sampleCov (fun i ↦ (X i ω').vec) - ∑ j : K, Φ j ⊗ₖ Ψ j)‖) ≤
        (5 / 2 : ℝ) * ω * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
          (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) *
          Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
            13 * Real.log (4 / δ) / (n : ℝ))} :=
      hE₀_real ▸ measureReal_mono hsub0 (measure_ne_top P _)
    linarith
  · have hex_j : ∃ j ∈ (Finset.univ : Finset K),
        (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
          (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hS_pos.ne' (Finset.sum_eq_zero hall)
    obtain ⟨j₀, -, hj₀⟩ := hex_j
    have hΦj₀ : Φ j₀ ≠ 0 := fun hz ↦ hj₀ (by open scoped Matrix.Norms.L2Operator in simp [hz])
    have hΨj₀ : Ψ j₀ ≠ 0 := fun hz ↦ hj₀ (by open scoped Matrix.Norms.L2Operator in simp [hz])
    have hα_pos : 0 < α := priorAlpha_pos (hΦ j₀) hΦj₀
    have hβ_pos : 0 < β := priorBeta_pos (hΨ j₀) hΨj₀
    let ν : ℝ := Real.sqrt B / (2 * ω * Real.sqrt 13 * S)
    have hν_pos : 0 < ν := by dsimp only [ν]; positivity
    have h52_cond : 52 * ω ^ 2 * ν ^ 2 * S ^ 2 ≤ 1 := by
      have heq : 52 * ω ^ 2 * ν ^ 2 * S ^ 2 = B := by
        dsimp only [ν]
        rw [div_pow, Real.sq_sqrt hB_pos.le, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
        field_simp [hω_pos.ne', hS_pos.ne']
        ring
      rw [heq]; exact hdelta_cond
    let f : Matrix q p ℝ → Matrix p p ℝ × Matrix q q ℝ → ℝ := fun Z pq ↦
      ν * (Zᵀ * pq.2ᵀ * Z * pq.1).trace - ν * ((pq.1 ⊗ₖ pq.2) * Sigma).trace
    have hf_meas : Measurable (Function.uncurry f) :=
      (measurable_const.mul measurable_kronQuadTrace).sub
        (measurable_const.mul ((measurable_kronMatrixTrace Sigma).comp measurable_snd))
    obtain ⟨E, hEm, hEP, hE⟩ := pacBayes_event_exists (μ := priorMeasure α β) hn hX₀_meas hX_meas
      hX_indep hX_ident hf_meas hδ_pos
    have hE_sub : E ⊆ {ω' | (open scoped Matrix.Norms.L2Operator in
        ‖rearrangement (sampleCov (fun i ↦ (X i ω').vec) - Sigma)‖) ≤
        (5 / 2 : ℝ) * ω * S * Real.sqrt ((13 / (2 * (n : ℝ))) * (α + β) +
          13 * Real.log (4 / δ) / (n : ℝ))} := by
      intro ω' hω'
      have hsup_eq := l2_opNorm_rearrangement_sampleCov_sub_eq_sSup hX₀_int hSigma (fun i ↦ X i ω')
      have hne_set : {r : ℝ | ∃ (U : Matrix p p ℝ) (V : Matrix q q ℝ),
          (open scoped Matrix.Norms.Frobenius in ‖U‖ = 1) ∧
          (open scoped Matrix.Norms.Frobenius in ‖V‖ = 1) ∧
          r = ((n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω')ᵀ * Vᵀ * X i ω' * U).trace) -
            ∫ ω'', ((X₀ ω'')ᵀ * Vᵀ * X₀ ω'' * U).trace ∂P}.Nonempty := by
        obtain ⟨p₀⟩ := hp; obtain ⟨q₀⟩ := hq
        let U₀ : Matrix p p ℝ := Matrix.single p₀ p₀ 1
        let V₀ : Matrix q q ℝ := Matrix.single q₀ q₀ 1
        have hU₀ : open scoped Matrix.Norms.Frobenius in ‖U₀‖ = 1 := by
          open scoped Matrix.Norms.Frobenius in
          rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
          have hs : ∑ i : p, ∑ j : p, ‖U₀ i j‖ ^ (2 : ℝ) = 1 := by
            rw [Finset.sum_eq_single p₀]
            · simp [U₀, Matrix.single_apply]
            · intro b _ hb; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [U₀, hb.symm]
            · intro h; exact absurd (Finset.mem_univ p₀) h
          rw [hs, Real.sqrt_one]
        have hV₀ : open scoped Matrix.Norms.Frobenius in ‖V₀‖ = 1 := by
          open scoped Matrix.Norms.Frobenius in
          rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
          have hs : ∑ i : q, ∑ j : q, ‖V₀ i j‖ ^ (2 : ℝ) = 1 := by
            rw [Finset.sum_eq_single q₀]
            · simp [V₀, Matrix.single_apply]
            · intro b _ hb; refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [V₀, hb.symm]
            · intro h; exact absurd (Finset.mem_univ q₀) h
          rw [hs, Real.sqrt_one]
        exact ⟨_, U₀, V₀, hU₀, hV₀, rfl⟩
      dsimp only [Sigma]
      rw [Set.mem_ofPred_eq, hsup_eq]
      refine csSup_le hne_set ?_
      rintro r ⟨U, V, hU, hV, rfl⟩
      let ρ := truncatedPosterior Φ Ψ α β U V
      have := isProbabilityMeasure_truncatedPosterior hΦ hΨ hα_pos hβ_pos U V
      have hkl := toReal_klDiv_truncatedPosterior_eq hΦ hΨ hα_pos hβ_pos U V
      have hkl_le := toReal_klDiv_truncatedPosterior_le hΦ hΨ hα_pos hβ_pos hU hV
      have hquad_id : ∀ (Z : Matrix q p ℝ) (pq : Matrix p p ℝ × Matrix q q ℝ),
          f Z pq = (Z.vec ⬝ᵥ (ν • (pq.1 ⊗ₖ pq.2)) *ᵥ Z.vec) -
            ((ν • (pq.1 ⊗ₖ pq.2)) * Sigma).trace := fun Z pq ↦ by
        dsimp only [f]
        have h1 : (Zᵀ * pq.2ᵀ * Z * pq.1).trace = Z.vec ⬝ᵥ (pq.1 ⊗ₖ pq.2) *ᵥ Z.vec := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
            dotProduct, mulVec, kroneckerMap_apply, Matrix.vec, Finset.mul_sum, Finset.sum_mul,
            Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul]
      have hnorm_ae : ∀ᵐ pq ∂ρ, (open scoped Matrix.Norms.Frobenius in
          ‖CFC.sqrt Sigma * (ν • (pq.1 ⊗ₖ pq.2 : Matrix (p × q) (p × q) ℝ)) * CFC.sqrt Sigma‖ ≤
            1 / ω) := by
        filter_upwards [ae_frobenius_norm_sq_sqrt_kronecker_sqrt_le hΦ hΨ hα_pos hβ_pos
          (le_priorAlpha Φ) (le_priorBeta Ψ) hU hV] with pq hpq
        open scoped Matrix.Norms.Frobenius in
        rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, Real.norm_of_nonneg hν_pos.le]
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, one_div, inv_pow]
        have hmul : ν ^ 2 * ‖CFC.sqrt Sigma * (pq.1 ⊗ₖ pq.2) * CFC.sqrt Sigma‖ ^ 2 ≤
            ν ^ 2 * (52 * S ^ 2) := mul_le_mul_of_nonneg_left hpq (sq_nonneg ν)
        have h52' : ν ^ 2 * (52 * S ^ 2) ≤ (ω ^ 2)⁻¹ := by
          rw [← one_div, le_div_iff₀ (by positivity)]
          linarith [show ν ^ 2 * (52 * S ^ 2) * ω ^ 2 = 52 * ω ^ 2 * ν ^ 2 * S ^ 2 by ring,
            h52_cond]
        exact hmul.trans h52'
      have hS_int : ∀ᵐ pq ∂ρ, Integrable (fun ω'' ↦ Real.exp (f (X₀ ω'') pq)) P := by
        filter_upwards [hnorm_ae] with pq hM
        simp_rw [hquad_id]
        exact hX₀_orlicz.integrable_exp hM
      have hcgf_ae : ∀ᵐ pq ∂ρ, 0 ≤ Real.log (∫ ω'', Real.exp (f (X₀ ω'') pq) ∂P) ∧
          Real.log (∫ ω'', Real.exp (f (X₀ ω'') pq) ∂P) ≤
            ω ^ 2 * ν ^ 2 * (open scoped Matrix.Norms.Frobenius in
              ‖CFC.sqrt Sigma * (pq.1 ⊗ₖ pq.2 : Matrix (p × q) (p × q) ℝ) * CFC.sqrt Sigma‖ ^
                2) := by
        filter_upwards [hnorm_ae] with pq hM
        have hf_pq_int : Integrable (fun ω'' ↦ f (X₀ ω'') pq) P := by
          have h1 : Integrable (fun ω'' ↦
              ν * ((X₀ ω'')ᵀ * pq.2ᵀ * X₀ ω'' * pq.1).trace) P := by
            simp_rw [trace_mul_transpose_mul_mul_bilin]
            exact (integrable_sum _ fun a _ ↦ integrable_sum _ fun b _ ↦
              (hX₀_int (a.2, b.2) (a.1, b.1)).mul_const _).const_mul _
          exact h1.sub (integrable_const _)
        have hf_pq_zero : ∫ ω'', f (X₀ ω'') pq ∂P = 0 := by
          dsimp only [f]
          rw [integral_sub _ (integrable_const _), integral_const_mul, integral_const,
            probReal_univ, smul_eq_mul, one_mul, sub_eq_zero]
          · congr 1
            simp_rw [trace_mul_transpose_mul_mul_bilin]
            rw [integral_finsetSum _ fun a _ ↦ integrable_sum _ fun b _ ↦
              (hX₀_int (a.2, b.2) (a.1, b.1)).mul_const _]
            rw [trace_kronecker_mul_bilin]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [integral_finsetSum _ fun b _ ↦ (hX₀_int (a.2, b.2) (a.1, b.1)).mul_const _]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            dsimp only [Sigma]
            rw [integral_mul_const, hSigma (a.2, b.2) (a.1, b.1)]
            rfl
          · simp_rw [trace_mul_transpose_mul_mul_bilin]
            exact (integrable_sum _ fun a _ ↦ integrable_sum _ fun b _ ↦
              (hX₀_int (a.2, b.2) (a.1, b.1)).mul_const _).const_mul _
        have hupper := hX₀_orlicz.log_integral_exp_le hM
        have hint_rew : (∫ ω'', Real.exp ((X₀ ω'').vec ⬝ᵥ (ν • (pq.1 ⊗ₖ pq.2)) *ᵥ (X₀ ω'').vec -
            ((ν • (pq.1 ⊗ₖ pq.2)) * Sigma).trace) ∂P) =
            ∫ ω'', Real.exp (f (X₀ ω'') pq) ∂P := by
          congr 1 with ω''; exact congrArg Real.exp (hquad_id (X₀ ω'') pq).symm
        rw [hint_rew] at hupper
        open scoped Matrix.Norms.Frobenius in
        rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, Real.norm_of_nonneg hν_pos.le,
          mul_pow] at hupper
        refine ⟨log_integral_exp_nonneg_of_integral_eq_zero hf_pq_int
          (by simp_rw [hquad_id]; exact hX₀_orlicz.integrable_exp hM) hf_pq_zero,
          hupper.trans_eq (by ring)⟩
      have hcgf_le1_ae : ∀ᵐ pq ∂ρ, Real.log (∫ ω'', Real.exp (f (X₀ ω'') pq) ∂P) ≤ 1 := by
        filter_upwards [hcgf_ae, ae_frobenius_norm_sq_sqrt_kronecker_sqrt_le hΦ hΨ hα_pos hβ_pos
          (le_priorAlpha Φ) (le_priorBeta Ψ) hU hV] with pq h1 h2
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ω ^ 2 * ν ^ 2)
        linarith [h1.2, h52_cond]
      have hint_cgf : Integrable (fun pq ↦ Real.log (∫ ω'', Real.exp (f (X₀ ω'') pq) ∂P)) ρ := by
        have hm_mgf : Measurable (fun pq ↦ ∫ ω'', Real.exp (f (X₀ ω'') pq) ∂P) :=
          (Real.measurable_exp.comp (hf_meas.comp
            ((hX₀_meas.comp measurable_snd).prodMk
              measurable_fst))).stronglyMeasurable.integral_prod_right'.measurable
        refine Integrable.mono' (integrable_const (1 : ℝ)) hm_mgf.log.aestronglyMeasurable ?_
        filter_upwards [hcgf_ae, hcgf_le1_ae] with pq h0 h1
        rw [Real.norm_of_nonneg h0.1]; exact h1
      have hint_emp_i : ∀ i : Fin n, Integrable (fun pq ↦ f (X i ω') pq) ρ := fun i ↦ by
        have hrep : ∃ (c : p × p → q × q → ℝ) (d₁ : p × p → ℝ) (d₂ : q × q → ℝ) (d₀ : ℝ),
            ∀ P Q, f (X i ω') (P, Q) = (∑ a : p × p, ∑ b : q × q, c a b * (P a.1 a.2 * Q b.1 b.2)) +
              (∑ a : p × p, d₁ a * P a.1 a.2) + (∑ b : q × q, d₂ b * Q b.1 b.2) + d₀ :=
          ⟨fun a b ↦ ν * ((X i ω') b.2 a.2 * (X i ω') b.1 a.1 - Sigma (a.2, b.2) (a.1, b.1)),
            fun _ ↦ 0, fun _ ↦ 0, 0, fun P Q ↦ by
              simp only [f, trace_mul_transpose_mul_mul_bilin, trace_kronecker_mul_bilin,
                zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring⟩
        exact integrable_bilin_truncatedPosterior hΦ hΨ hα_pos hβ_pos U V
          (fun P Q ↦ f (X i ω') (P, Q)) hrep
      have hint_emp : Integrable (fun pq ↦ ∑ i : Fin n, f (X i ω') pq) ρ :=
        integrable_sum _ fun i _ ↦ hint_emp_i i
      have hpb := hE ω' hω' ρ hkl.1 hS_int hint_emp hint_cgf
      have hlhs : ∫ pq, ((n : ℝ)⁻¹ * ∑ i : Fin n, f (X i ω') pq) ∂ρ =
          ν * (((n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω')ᵀ * Vᵀ * X i ω' * U).trace) -
            ∫ ω'', ((X₀ ω'')ᵀ * Vᵀ * X₀ ω'' * U).trace ∂P) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_emp_i i]
        have hterm_i : ∀ i : Fin n, ∫ pq, f (X i ω') pq ∂ρ =
            ν * (((X i ω')ᵀ * Vᵀ * X i ω' * U).trace - ((U ⊗ₖ V) * Sigma).trace) := fun i ↦ by
          have hi_a : Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
              ν * ((X i ω')ᵀ * pq.2ᵀ * X i ω' * pq.1).trace) ρ :=
            (integrable_bilin_truncatedPosterior hΦ hΨ hα_pos hβ_pos U V
              (fun P Q ↦ ((X i ω')ᵀ * Qᵀ * X i ω' * P).trace)
              ⟨fun a b ↦ (X i ω') b.2 a.2 * (X i ω') b.1 a.1, fun _ ↦ 0, fun _ ↦ 0, 0,
                fun P Q ↦ by simp [trace_mul_transpose_mul_mul_bilin]⟩).const_mul ν
          have hi_b : Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
              ν * ((pq.1 ⊗ₖ pq.2) * Sigma).trace) ρ :=
            (integrable_bilin_truncatedPosterior hΦ hΨ hα_pos hβ_pos U V
              (fun P Q ↦ ((P ⊗ₖ Q) * Sigma).trace)
              ⟨fun a b ↦ Sigma (a.2, b.2) (a.1, b.1), fun _ ↦ 0, fun _ ↦ 0, 0,
                fun P Q ↦ by simp [trace_kronecker_mul_bilin]⟩).const_mul ν
          rw [show (fun pq ↦ f (X i ω') pq) = fun pq ↦
              ν * ((X i ω')ᵀ * pq.2ᵀ * X i ω' * pq.1).trace -
              ν * ((pq.1 ⊗ₖ pq.2) * Sigma).trace by ext; rfl,
            integral_sub hi_a hi_b, integral_const_mul, integral_const_mul,
            integral_trace_mul_transpose_mul_truncatedPosterior hΦ hΨ hα_pos hβ_pos (X i ω') U V,
            integral_trace_kronecker_mul_truncatedPosterior hΦ hΨ hα_pos hβ_pos Sigma U V]
          ring
        have hpop : ∫ ω'', ((X₀ ω'')ᵀ * Vᵀ * X₀ ω'' * U).trace ∂P = ((U ⊗ₖ V) * Sigma).trace := by
          simp_rw [trace_mul_transpose_mul_mul_bilin]
          rw [integral_finsetSum _ fun a _ ↦ integrable_sum _ fun b _ ↦
            (hX₀_int (a.2, b.2) (a.1, b.1)).mul_const _]
          rw [trace_kronecker_mul_bilin]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_finsetSum _ fun b _ ↦ (hX₀_int (a.2, b.2) (a.1, b.1)).mul_const _]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp only [Sigma]
          rw [integral_mul_const, hSigma (a.2, b.2) (a.1, b.1)]
          rfl
        simp_rw [hterm_i, hpop, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        calc (n : ℝ)⁻¹ * (ν * ((∑ i : Fin n, ((X i ω')ᵀ * Vᵀ * X i ω' * U).trace) -
              (n : ℝ) * ((U ⊗ₖ V) * Sigma).trace))
            = ν * ((n : ℝ)⁻¹ * (∑ i : Fin n, ((X i ω')ᵀ * Vᵀ * X i ω' * U).trace) -
                ((n : ℝ)⁻¹ * (n : ℝ)) * ((U ⊗ₖ V) * Sigma).trace) := by ring
          _ = ν * (((n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω')ᵀ * Vᵀ * X i ω' * U).trace) -
                ((U ⊗ₖ V) * Sigma).trace) := by rw [inv_mul_cancel₀ hn_pos.ne', one_mul]
      have hi_quad : Integrable (fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
          ω ^ 2 * ν ^ 2 * (open scoped Matrix.Norms.Frobenius in
            ‖CFC.sqrt Sigma * (pq.1 ⊗ₖ pq.2 : Matrix (p × q) (p × q) ℝ) * CFC.sqrt Sigma‖ ^
              2)) ρ := by
        have hm := measurable_conj_frobenius_norm_sq (CFC.sqrt Sigma)
          (f := fun pq : Matrix p p ℝ × Matrix q q ℝ ↦
            (pq.1 ⊗ₖ pq.2 : Matrix (p × q) (p × q) ℝ))
          fun a b ↦ (((Matrix.measurable_apply (i := a.1) (j := b.1)).comp measurable_fst).mul
            ((Matrix.measurable_apply (i := a.2) (j := b.2)).comp measurable_snd))
        refine Integrable.of_bound (hm.aestronglyMeasurable.const_mul _)
          (ω ^ 2 * ν ^ 2 * (52 * S ^ 2)) ?_
        filter_upwards [ae_frobenius_norm_sq_sqrt_kronecker_sqrt_le hΦ hΨ hα_pos hβ_pos
          (le_priorAlpha Φ) (le_priorBeta Ψ) hU hV] with pq hpq
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hpq (by positivity)
      have hcgf_int_le : ∫ pq, Real.log (∫ ω'', Real.exp (f (X₀ ω'') pq) ∂P) ∂ρ ≤
          13 * ω ^ 2 * ν ^ 2 * S ^ 2 := by
        calc ∫ pq, Real.log (∫ ω'', Real.exp (f (X₀ ω'') pq) ∂P) ∂ρ
            ≤ ∫ pq, ω ^ 2 * ν ^ 2 * (open scoped Matrix.Norms.Frobenius in
                ‖CFC.sqrt Sigma * (pq.1 ⊗ₖ pq.2) * CFC.sqrt Sigma‖ ^ 2) ∂ρ :=
              integral_mono_ae hint_cgf hi_quad (hcgf_ae.mono fun _ h ↦ h.2)
          _ = ω ^ 2 * ν ^ 2 * ∫ pq, (open scoped Matrix.Norms.Frobenius in
                ‖CFC.sqrt Sigma * (pq.1 ⊗ₖ pq.2) * CFC.sqrt Sigma‖ ^ 2) ∂ρ :=
              integral_const_mul _ _
          _ ≤ ω ^ 2 * ν ^ 2 * (13 * S ^ 2) :=
              mul_le_mul_of_nonneg_left
                (integral_frobenius_norm_sq_sqrt_kronecker_sqrt_truncatedPosterior_le hΦ hΨ
                  hα_pos hβ_pos (le_priorAlpha Φ) (le_priorBeta Ψ) hU hV) (by positivity)
          _ = 13 * ω ^ 2 * ν ^ 2 * S ^ 2 := by ring
      have hkl_term_le :
          ((klDiv ρ (priorMeasure α β)).toReal + Real.log (1 / δ)) / (n : ℝ) ≤ B := by
        have hlog_split : 2 * Real.log 2 + Real.log (1 / δ) = Real.log (4 / δ) := by
          rw [show (4 / δ : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (1 / δ) by ring,
            Real.log_mul (by norm_num) (one_div_ne_zero hδ_pos.ne'), Real.log_pow]
          ring
        calc ((klDiv ρ (priorMeasure α β)).toReal + Real.log (1 / δ)) / (n : ℝ)
            ≤ ((2 * Real.log 2 + (α + β) / 2) + Real.log (1 / δ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right (add_le_add_left hkl_le _) hn_pos.le
          _ = (1 / (2 * (n : ℝ))) * (α + β) +
                (2 * Real.log 2 + Real.log (1 / δ)) / (n : ℝ) := by ring
          _ = B := by rw [hlog_split]
      have h13_term : 13 * ω ^ 2 * ν ^ 2 * S ^ 2 = B / 4 := by
        dsimp only [ν]
        rw [div_pow, Real.sq_sqrt hB_pos.le, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
        field_simp [hω_pos.ne', hS_pos.ne']
        ring
      have hcombined : ν * (((n : ℝ)⁻¹ * ∑ i : Fin n, ((X i ω')ᵀ * Vᵀ * X i ω' * U).trace) -
          ∫ ω'', ((X₀ ω'')ᵀ * Vᵀ * X₀ ω'' * U).trace ∂P) ≤ (5 / 4 : ℝ) * B := by
        linarith [hpb, hlhs, hcgf_int_le, hkl_term_le, h13_term]
      have hdiv := (le_div_iff₀' hν_pos).mpr hcombined
      refine hdiv.trans_eq ?_
      dsimp only [ν]
      have hB_eq : B = Real.sqrt B * Real.sqrt B := (Real.mul_self_sqrt hB_pos.le).symm
      rw [hsqrt_eq]
      calc (5 / 4 : ℝ) * B / (Real.sqrt B / (2 * ω * Real.sqrt 13 * S))
          = (5 / 2 : ℝ) * ω * S * Real.sqrt 13 * (B / Real.sqrt B) := by
            field_simp [hω_pos.ne', hS_pos.ne', (Real.sqrt_pos.mpr hB_pos).ne']
            ring
        _ = (5 / 2 : ℝ) * ω * S * Real.sqrt 13 * ((Real.sqrt B * Real.sqrt B) / Real.sqrt B) := by
            conv_lhs => enter [2, 1]; rw [hB_eq]
        _ = (5 / 2 : ℝ) * ω * S * (Real.sqrt 13 * Real.sqrt B) := by
            rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hB_pos).ne']; ring
    exact hEP.trans (measureReal_mono hE_sub (measure_ne_top P _))

/-- Coarse-constant corollary of `measureReal_l2_opNorm_rearrangement_sampleCov_sub_le` replacing
the sharp PAC-Bayes factor `5 / 2` by `4` (matching the pointwise support constant
`52 = 4 * 13`). -/
theorem measureReal_l2_opNorm_rearrangement_sampleCov_sub_le_four_mul
    {Ω K p q : Type*} [MeasurableSpace Ω] [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → Matrix q p ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_int : ∀ a b : p × q, Integrable (fun ω ↦ (X₀ ω).vec a * (X₀ ω).vec b) P)
    {X : Fin n → Ω → Matrix q p ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ i, IdentDistrib (X i) X₀ P P)
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    (hSigma : ∀ a b : p × q, (∑ j : K, Φ j ⊗ₖ Ψ j) a b = ∫ ω, (X₀ ω).vec a * (X₀ ω).vec b ∂P)
    {ω : ℝ} (hX₀_orlicz : HasQuadFormExpMoment (fun ω' ↦ (X₀ ω').vec) (∑ j : K, Φ j ⊗ₖ Ψ j) ω P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hdelta_cond : (1 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
      Real.log (4 / δ) / (n : ℝ) ≤ 1) :
    1 - δ ≤ P.real {ω' |
      (open scoped Matrix.Norms.L2Operator in
        ‖rearrangement (sampleCov (fun i ↦ (X i ω').vec) - ∑ j : K, Φ j ⊗ₖ Ψ j)‖) ≤
      4 * ω * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) *
        Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
          13 * Real.log (4 / δ) / (n : ℝ))} := by
  refine (measureReal_l2_opNorm_rearrangement_sampleCov_sub_le hn hX₀_meas hX₀_int hX_meas
    hX_indep hX_ident hΦ hΨ hSigma hX₀_orlicz hδ_pos hδ_lt hdelta_cond).trans
    (measureReal_mono (fun ω' hω' ↦ ?_) (measure_ne_top P _))
  rw [Set.mem_ofPred_eq] at hω' ⊢
  refine hω'.trans ?_
  have hω_pos := hX₀_orlicz.pos
  have hS_nn : 0 ≤ ∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
      (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖) :=
    Finset.sum_nonneg fun _ _ ↦ by
      open scoped Matrix.Norms.L2Operator in exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsq_nn : 0 ≤ Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
      13 * Real.log (4 / δ) / (n : ℝ)) := Real.sqrt_nonneg _
  gcongr
  norm_num

/-- Standardized-vector formulation of **Lemma 3.2**: when
`Sigma = ∑ j, Φ j ⊗ₖ Ψ j` is positive definite and the whitened vector
`Σ^{-1/2} vec(X₀)` satisfies `HasQuadFormExpMoment · 1 ω P` (`Assumption 2.3`), the operator-norm
bound holds with factor `5 / 2`. -/
theorem measureReal_l2_opNorm_rearrangement_sampleCov_sub_le_of_standardized
    {Ω K p q : Type*} [MeasurableSpace Ω] [Fintype K]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n)
    {X₀ : Ω → Matrix q p ℝ} (hX₀_meas : Measurable X₀)
    (hX₀_int : ∀ a b : p × q, Integrable (fun ω ↦ (X₀ ω).vec a * (X₀ ω).vec b) P)
    {X : Fin n → Ω → Matrix q p ℝ} (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X P) (hX_ident : ∀ i, IdentDistrib (X i) X₀ P P)
    {Φ : K → Matrix p p ℝ} {Ψ : K → Matrix q q ℝ}
    (hΦ : ∀ j, (Φ j).PosSemidef) (hΨ : ∀ j, (Ψ j).PosSemidef)
    (hSigma_pd : (∑ j : K, Φ j ⊗ₖ Ψ j).PosDef)
    (hSigma : ∀ a b : p × q, (∑ j : K, Φ j ⊗ₖ Ψ j) a b = ∫ ω, (X₀ ω).vec a * (X₀ ω).vec b ∂P)
    {ω : ℝ}
    (hZ_orlicz : HasQuadFormExpMoment
      (fun ω' ↦ (CFC.sqrt (∑ j : K, Φ j ⊗ₖ Ψ j))⁻¹ *ᵥ (X₀ ω').vec) 1 ω P)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hdelta_cond : (1 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
      Real.log (4 / δ) / (n : ℝ) ≤ 1) :
    1 - δ ≤ P.real {ω' |
      (open scoped Matrix.Norms.L2Operator in
        ‖rearrangement (sampleCov (fun i ↦ (X i ω').vec) - ∑ j : K, Φ j ⊗ₖ Ψ j)‖) ≤
      (5 / 2 : ℝ) * ω * (∑ j : K, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) *
        Real.sqrt ((13 / (2 * (n : ℝ))) * (priorAlpha Φ + priorBeta Ψ) +
          13 * Real.log (4 / δ) / (n : ℝ))} :=
  measureReal_l2_opNorm_rearrangement_sampleCov_sub_le hn hX₀_meas hX₀_int hX_meas hX_indep
    hX_ident hΦ hΨ hSigma ((hasQuadFormExpMoment_iff_standardized hSigma_pd).mpr hZ_orlicz)
    hδ_pos hδ_lt hdelta_cond

end OpNormBound

/-! ### 2. Counterexample for Step 3 (`\eqref{eq:exp_moment_bound}`) -/

section StepThreeCounterexample

private lemma cosh_le_exp_sq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Real.cosh x ≤ Real.exp (x ^ 2) := by
  have hb1 := Real.exp_bound hx (n := 3) (by norm_num)
  have hb2 := Real.exp_bound (by simpa [abs_neg] using hx : |-x| ≤ 1) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hb1 hb2
  have h1 := (abs_sub_le_iff.mp hb1).1
  have h2 := (abs_sub_le_iff.mp hb2).1
  have habs3 : |x| ^ 3 ≤ x ^ 2 := by
    calc |x| ^ 3 = |x| ^ 2 * |x| := by ring
      _ ≤ |x| ^ 2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = x ^ 2 := by rw [mul_one, sq_abs]
  have habs3' : |-x| ^ 3 ≤ x ^ 2 := by simpa [abs_neg] using habs3
  have hcosh : Real.cosh x ≤ 1 + x ^ 2 := by
    rw [Real.cosh_eq]
    nlinarith [sq_nonneg x]
  exact hcosh.trans (by linarith [Real.add_one_le_exp (x ^ 2)])

private lemma cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  have hb : 0 ≤ b := ha.trans hab
  have hdiff : Real.cosh b - Real.cosh a =
      ((Real.exp b - Real.exp a) * (1 - (Real.exp a * Real.exp b)⁻¹)) / 2 := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
    have hea : Real.exp a ≠ 0 := Real.exp_ne_zero a
    have heb : Real.exp b ≠ 0 := Real.exp_ne_zero b
    field_simp [hea, heb]
    ring
  have h1 : 0 ≤ Real.exp b - Real.exp a := sub_nonneg.mpr (Real.exp_le_exp.mpr hab)
  have h2 : 1 ≤ Real.exp a * Real.exp b :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp ha) (Real.one_le_exp hb)
  have h3 : 0 ≤ 1 - (Real.exp a * Real.exp b)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ h2)
  linarith [div_nonneg (mul_nonneg h1 h3) (by norm_num : (0 : ℝ) ≤ 2)]

private lemma exp_one_lt_cosh_six_div_sqrt_thirteen :
    Real.exp 1 < Real.cosh (6 / Real.sqrt 13) := by
  have hsqrt_lt : Real.sqrt 13 < 361 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have harg : (166 / 100 : ℝ) ≤ 6 / Real.sqrt 13 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 13)]
  have hpos := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 166 / 100) 9
  have hneg_hb := Real.exp_bound (by norm_num : |-(83 / 100 : ℝ)| ≤ 1) (n := 5) (by norm_num)
  have hneg_lo : (434 / 1000 : ℝ) ≤ Real.exp (-(83 / 100)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hneg_hb
    have h1 := (abs_sub_le_iff.mp hneg_hb).2
    norm_num at h1 ⊢
    linarith
  have hneg_sq : Real.exp (-(166 / 100)) = Real.exp (-(83 / 100)) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  have hneg_val : (188356 / 1000000 : ℝ) ≤ Real.exp (-(166 / 100)) := by
    rw [hneg_sq]; nlinarith
  have hpos_val : (5258 / 1000 : ℝ) ≤ Real.exp (166 / 100) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hpos
    norm_num at hpos ⊢
    linarith
  have he := Real.exp_one_lt_d9
  have hcosh_166 : Real.exp 1 < Real.cosh (166 / 100) := by
    rw [Real.cosh_eq]
    linarith
  exact hcosh_166.trans_le (cosh_mono_nonneg (by norm_num) harg)

/-- **Counterexample for Step 3 (`\eqref{eq:exp_moment_bound}`, lines 555–571)**:
for `K = p = q = 1`, `Φ₁ = Ψ₁ = U = V = [1]`, `(P, Q) = ([3], [2]) ∈ Υ(U, V)`, `ω = 1`,
`ν = 1 / √13` (satisfying `13 ω² ν² S² = 1`), and `X` taking values `0`, `√2`, `-√2` with
probabilities `1/2`, `1/4`, `1/4` (which has mean `0`, variance `1`, and satisfies
`HasQuadFormExpMoment` with `ω = 1`), the cumulant generating function satisfies
`1 = 13 ω² ν² S² < log E[exp(ν Xᵀ (P ⊗ Q) X - ν E[Xᵀ (P ⊗ Q) X])]`, refuting the claimed
pointwise bound `\eqref{eq:exp_moment_bound}` on `Υ(U, V)`. -/
theorem exists_counterexample_step3_exp_moment_bound :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X₀ : Ω → Matrix (Fin 1) (Fin 1) ℝ)
      (Φ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (Ψ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (U : Matrix (Fin 1) (Fin 1) ℝ) (V : Matrix (Fin 1) (Fin 1) ℝ)
      (pq : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ)
      (ω ν : ℝ),
      Measurable X₀ ∧
      (∀ a b, (∑ j : Fin 1, Φ j ⊗ₖ Ψ j) a b = ∫ ω', (X₀ ω').vec a * (X₀ ω').vec b ∂P) ∧
      HasQuadFormExpMoment (fun ω' ↦ (X₀ ω').vec) (∑ j : Fin 1, Φ j ⊗ₖ Ψ j) ω P ∧
      (open scoped Matrix.Norms.Frobenius in ‖U‖ = 1) ∧
      (open scoped Matrix.Norms.Frobenius in ‖V‖ = 1) ∧
      pq ∈ posteriorSupport Φ Ψ (priorAlpha Φ) (priorBeta Ψ) U V ∧
      0 < ν ∧
      13 * ω ^ 2 * ν ^ 2 * (∑ j : Fin 1, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) ^ 2 ≤ 1 ∧
      13 * ω ^ 2 * ν ^ 2 * (∑ j : Fin 1, (open scoped Matrix.Norms.L2Operator in ‖Φ j‖) *
        (open scoped Matrix.Norms.L2Operator in ‖Ψ j‖)) ^ 2 <
        Real.log (∫ ω', Real.exp (ν * ((X₀ ω').vec ⬝ᵥ (pq.1 ⊗ₖ pq.2) *ᵥ (X₀ ω').vec) -
          ν * ((pq.1 ⊗ₖ pq.2) * ∑ j : Fin 1, Φ j ⊗ₖ Ψ j).trace) ∂P) := by
  let Ω := Fin 4
  let P : Measure Ω := (1 / 4 : ℝ≥0∞) • Measure.count
  have hP_univ : P Set.univ = 1 := by
    dsimp only [Ω, P]
    simp only [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      Nat.cast_ofNat, one_div, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (a := (4 : ℝ≥0∞)) (by norm_num) (by norm_num)
  let instP : IsProbabilityMeasure P := ⟨hP_univ⟩
  let val : Fin 4 → ℝ := ![0, 0, Real.sqrt 2, -Real.sqrt 2]
  let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  let I11 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
  let X₀ : Ω → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ val k • I1
  let Φ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ I1
  let pq : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ := ((3 : ℝ) • I1, (2 : ℝ) • I1)
  let ν : ℝ := 1 / Real.sqrt 13
  have h1_op : opNorm I1 = 1 := by open scoped Matrix.Norms.L2Operator in simp [opNorm, I1]
  have h1_tr : I1.trace = 1 := by simp [I1]
  have h11_tr : I11.trace = 1 := by simp [I11]
  have h1_frob : open scoped Matrix.Norms.Frobenius in ‖I1‖ = 1 := by
    open scoped Matrix.Norms.Frobenius in rw [frobenius_norm_def]; simp [I1]
  have h11_frob : open scoped Matrix.Norms.Frobenius in ‖I11‖ = 1 := by
    open scoped Matrix.Norms.Frobenius in rw [frobenius_norm_def]; simp [I11, Fintype.sum_prod_type]
  have h1_rank : opEffectiveRank I1 = 1 := by
    rw [opEffectiveRank_def]; change I1.trace / opNorm I1 = 1; simp [h1_tr, h1_op]
  have hα_eq : priorAlpha Φ = 1 := by rw [priorAlpha_def]; simp [Φ, h1_rank]
  have hSigma_eq : (∑ j : Fin 1, Φ j ⊗ₖ Φ j) = I11 := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; exact one_kronecker_one
  have hkr (a b c : ℝ) (hc : a * b = c) : (a • I1) ⊗ₖ (b • I1) = c • I11 := by
    ext ⟨i, k⟩ ⟨j, l⟩; fin_cases i; fin_cases k; fin_cases j; fin_cases l
    simp [I1, I11, kroneckerMap_apply, hc]
  have hint_P (g : Ω → ℝ) : ∫ k, g k ∂P = (1 / 4 : ℝ) * ∑ k : Fin 4, g k := by
    rw [integral_smul_measure, integral_count g]
    dsimp only [Ω]
    simp
  have hquad_eval (M : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) (k : Fin 4) :
      (X₀ k).vec ⬝ᵥ M *ᵥ (X₀ k).vec - (M * I11).trace =
        (val k ^ 2 - 1) * M (0, 0) (0, 0) := by
    have htr : (M * I11).trace = M (0, 0) (0, 0) := by
      simp [I11, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    have hdp : (X₀ k).vec ⬝ᵥ M *ᵥ (X₀ k).vec = val k ^ 2 * M (0, 0) (0, 0) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, X₀, Matrix.vec, Matrix.smul_apply, I1,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
      ring
    rw [hdp, htr]; ring
  refine ⟨Ω, inferInstance, P, instP, X₀, Φ, Φ, I1, I1, pq, 1, ν, measurable_of_finite X₀,
    ?_, ?_, h1_frob, h1_frob, ?_, by dsimp [ν]; positivity, ?_, ?_⟩
  · intro a b
    rcases a with ⟨i, j⟩; rcases b with ⟨k, l⟩
    fin_cases i; fin_cases j; fin_cases k; fin_cases l
    rw [hSigma_eq, hint_P]
    simp [I11, X₀, Matrix.vec, I1, Fin.sum_univ_four, val]
    norm_num
  · rw [hSigma_eq]
    refine ⟨zero_lt_one, fun M hM ↦ ⟨Integrable.of_finite, ?_⟩⟩
    have hM00 : |M (0, 0) (0, 0)| ≤ 1 := by
      open scoped Matrix.Norms.Frobenius in
      have h1 : |M (0, 0) (0, 0)| ≤ ‖CFC.sqrt I11 * M * CFC.sqrt I11‖ := by
        rw [CFC.sqrt_one, one_mul, mul_one, frobenius_norm_def, ← Real.sqrt_eq_rpow]
        have hs : ∑ x : Fin 1 × Fin 1, ∑ y : Fin 1 × Fin 1, ‖M x y‖ ^ (2 : ℝ) =
            M (0, 0) (0, 0) ^ 2 := by
          simp [Fintype.sum_prod_type, Real.norm_eq_abs]
        rw [hs, Real.sqrt_sq_eq_abs]
      exact h1.trans (by simpa using hM)
    have hint_eq : ∫ k, Real.exp ((X₀ k).vec ⬝ᵥ M *ᵥ (X₀ k).vec - (M * I11).trace) ∂P =
        Real.cosh (M (0, 0) (0, 0)) := by
      simp_rw [hquad_eval]
      rw [hint_P, Fin.sum_univ_four]
      dsimp only [val]
      change (1 / 4 : ℝ) * (Real.exp ((0 ^ 2 - 1) * M (0, 0) (0, 0)) +
        Real.exp ((0 ^ 2 - 1) * M (0, 0) (0, 0)) +
        Real.exp (((Real.sqrt 2) ^ 2 - 1) * M (0, 0) (0, 0)) +
        Real.exp (((-Real.sqrt 2) ^ 2 - 1) * M (0, 0) (0, 0))) = Real.cosh (M (0, 0) (0, 0))
      rw [neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.cosh_eq]
      ring_nf
    rw [hint_eq]
    have hcosh_le : Real.cosh (M (0, 0) (0, 0)) ≤ Real.exp (M (0, 0) (0, 0) ^ 2) :=
      cosh_le_exp_sq_of_abs_le_one hM00
    have hlog : Real.log (Real.cosh (M (0, 0) (0, 0))) ≤ M (0, 0) (0, 0) ^ 2 :=
      (Real.log_le_log (Real.cosh_pos _) hcosh_le).trans_eq (Real.log_exp _)
    have hnorm_sq : (open scoped Matrix.Norms.Frobenius in
        ‖CFC.sqrt I11 * M * CFC.sqrt I11‖ ^ 2) = M (0, 0) (0, 0) ^ 2 := by
      open scoped Matrix.Norms.Frobenius in
      rw [CFC.sqrt_one, one_mul, mul_one, frobenius_norm_def, ← Real.sqrt_eq_rpow]
      have hs : ∑ x : Fin 1 × Fin 1, ∑ y : Fin 1 × Fin 1, ‖M x y‖ ^ (2 : ℝ) =
          M (0, 0) (0, 0) ^ 2 := by
        simp [Fintype.sum_prod_type, Real.norm_eq_abs]
      rw [hs, Real.sq_sqrt (sq_nonneg _)]
    rw [hnorm_sq, one_pow, one_mul]
    exact hlog
  · rw [mem_posteriorSupport_iff]
    have hp_sub : (3 : ℝ) • I1 - I1 = (2 : ℝ) • I1 := by
      ext i j; fin_cases i; fin_cases j; simp [I1]; norm_num
    have hq_sub : (2 : ℝ) • I1 - I1 = (1 : ℝ) • I1 := by
      ext i j; fin_cases i; fin_cases j; simp [I1]; norm_num
    dsimp only [Φ, pq]
    open scoped Matrix.Norms.Frobenius in
    change ‖CFC.sqrt (∑ j, Φ j ⊗ₖ Φ j) * ((3 : ℝ) • I1 - I1) ⊗ₖ ((2 : ℝ) • I1 - I1) *
        CFC.sqrt (∑ j, Φ j ⊗ₖ Φ j)‖ ^ 2 ≤ 4 * (∑ j, Φ j ⊗ₖ Φ j).trace ^ 2 / (priorAlpha Φ *
        priorAlpha Φ) ∧
      ‖CFC.sqrt (∑ j, opNorm (Φ j) • Φ j) * ((3 : ℝ) • I1 - I1) *
        CFC.sqrt (∑ j, opNorm (Φ j) • Φ j)‖ ^ 2 ≤ 4 / priorAlpha Φ *
        (∑ j, opNorm (Φ j) * (Φ j).trace) ^ 2 ∧
      ‖CFC.sqrt (∑ j, opNorm (Φ j) • Φ j) * ((2 : ℝ) • I1 - I1) *
        CFC.sqrt (∑ j, opNorm (Φ j) • Φ j)‖ ^ 2 ≤ 4 / priorAlpha Φ *
        (∑ j, opNorm (Φ j) * (Φ j).trace) ^ 2
    open scoped Matrix.Norms.Frobenius in
    rw [hSigma_eq, CFC.sqrt_one, one_mul, mul_one, hα_eq,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton]
    dsimp only [Φ]
    open scoped Matrix.Norms.Frobenius in
    rw [h1_op, one_smul, CFC.sqrt_one, one_mul, mul_one, hp_sub, hq_sub, hkr 2 1 2 (mul_one 2),
      one_smul, one_mul, mul_one, norm_smul, Real.norm_ofNat, h11_frob, mul_one, h11_tr, h1_tr]
    have h2I1 : open scoped Matrix.Norms.Frobenius in ‖(2 : ℝ) • I1‖ = 2 := by
      open scoped Matrix.Norms.Frobenius in rw [norm_smul, Real.norm_ofNat, h1_frob, mul_one]
    have h1I1 :
        open scoped Matrix.Norms.Frobenius in ‖(1 : Matrix (Fin 1) (Fin 1) ℝ) * I1‖ = 1 := by
      open scoped Matrix.Norms.Frobenius in rw [one_mul, h1_frob]
    rw [h2I1, h1I1]; norm_num
  · dsimp only [Φ, ν]
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change 13 * (1 : ℝ) ^ 2 * (1 / Real.sqrt 13) ^ 2 * (opNorm I1 * opNorm I1) ^ 2 ≤ 1
    rw [h1_op, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  · dsimp only [Φ, pq, ν]
    rw [hSigma_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change 13 * (1 : ℝ) ^ 2 * (1 / Real.sqrt 13) ^ 2 * (opNorm I1 * opNorm I1) ^ 2 < _
    have hlhs_one :
        13 * (1 : ℝ) ^ 2 * (1 / Real.sqrt 13) ^ 2 * (opNorm I1 * opNorm I1) ^ 2 = 1 := by
      rw [h1_op, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
      norm_num
    rw [hlhs_one, hkr 3 2 6 (by norm_num)]
    have hfn_eq : (fun k : Ω ↦ Real.exp ((1 / Real.sqrt 13) *
          ((X₀ k).vec ⬝ᵥ ((6 : ℝ) • I11) *ᵥ (X₀ k).vec) -
          (1 / Real.sqrt 13) * (((6 : ℝ) • I11) * I11).trace)) =
        fun k : Ω ↦ Real.exp ((X₀ k).vec ⬝ᵥ ((6 / Real.sqrt 13) • I11) *ᵥ (X₀ k).vec -
          (((6 / Real.sqrt 13) • I11) * I11).trace) := by
      ext k
      simp only [Matrix.smul_mulVec, dotProduct_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]
      congr 1; ring
    rw [hfn_eq]
    have hint_6 : ∫ k : Ω, Real.exp ((X₀ k).vec ⬝ᵥ ((6 / Real.sqrt 13) • I11) *ᵥ (X₀ k).vec -
          (((6 / Real.sqrt 13) • I11) * I11).trace) ∂P = Real.cosh (6 / Real.sqrt 13) := by
      simp_rw [hquad_eval]
      rw [hint_P, Fin.sum_univ_four]
      dsimp only [val]
      change (1 / 4 : ℝ) * (Real.exp ((0 ^ 2 - 1) * (((6 / Real.sqrt 13) • I11) (0, 0) (0, 0))) +
        Real.exp ((0 ^ 2 - 1) * (((6 / Real.sqrt 13) • I11) (0, 0) (0, 0))) +
        Real.exp (((Real.sqrt 2) ^ 2 - 1) * (((6 / Real.sqrt 13) • I11) (0, 0) (0, 0))) +
        Real.exp (((-Real.sqrt 2) ^ 2 - 1) * (((6 / Real.sqrt 13) • I11) (0, 0) (0, 0)))) =
          Real.cosh (6 / Real.sqrt 13)
      rw [neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.cosh_eq]
      simp only [Matrix.smul_apply, I11, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      ring_nf
    rw [hint_6]
    exact (Real.lt_log_iff_exp_lt (Real.cosh_pos _)).mpr exp_one_lt_cosh_six_div_sqrt_thirteen

end StepThreeCounterexample

end Papers.arxiv_2402_10032
