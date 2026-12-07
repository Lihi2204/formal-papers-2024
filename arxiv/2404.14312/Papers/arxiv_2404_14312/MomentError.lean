module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, M. Paul Laiu, Martin
   Frank, Cory D. Hauck, "Structure-preserving neural networks for the regularized entropy-based
   closure of the Boltzmann moment system", arXiv:2404.14312 (v3),
   https://arxiv.org/abs/2404.14312v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14312.HessianRescaling
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Optimization.InputConvexNetwork.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Moment Reconstruction Error Bounds, Spherical Harmonics, and ICNN Extensions

This module formalizes the moment reconstruction error analysis for the partially regularized
entropy-based closure, its specialization to orthonormal spherical harmonic bases on the 2-sphere,
and the neural network entropy extension and formal moment reconstruction properties under
standard Lean axioms:

- Gradient-based exponential ansatz `gradAnsatz`, primal and gradient reconstructed moments
  `primalReconstructedMoment` and `gradReconstructedMoment`, positivity, admissibility, and the
  exact exponential scaling identity relating `gradAnsatz` to `primalAnsatz` (restoring the factor
  `m₀` inside the exponential).
- Exact regularization discrepancy `ũ^γ - u = -(u₀ γ) [0, (β^γ_{ū_#})ᵀ]ᵀ`, norm identity
  `‖ũ^γ - u‖ = u₀ γ ‖β^γ_{ū_#}‖ ≤ u₀ γ M`, middle and outer moment reconstruction error bounds
  for general sup-bounded moment bases (restoring both `m₀` inside `exp` and `1 / m₀` in the
  moment norm bound).
- Spherical harmonic dimension `dim H_d(Fin 3, ℝ) = 2 d + 1`, exact `L^∞`-to-`L²(𝕊²)` Nikolskii
  bound from `PaperLib.Analysis.MvPolynomial.SphericalHarmonic`, exact sum-of-squares identity
  for `L²(𝕊²)`-orthonormal spherical harmonic bases, sharp spherical harmonic moment error bound,
  and the exact printed bound for `4 ≤ n + 1`.
- Strictly convex regularized ICNN surrogate `ficnnRegularizedEntropy` built on
  `Optimization.Ficnn`, strict convexity of its perspective extension `perspectiveEntropy`, exact
  head and fruncated gradient components of `perspectiveEntropy` (without the extraneous `u₀`
  factor), `ψ^γ` perturbation bound `‖ψ(β) - ψ^γ(β)‖ ≤ γ M`, surrogate reconstruction triangle
  inequality, and global finiteness and explicit quantitative boundedness of `reducedEntropy` on
  all of `ℝⁿ` and on `frontier (reducedRealizableSet μ m)`.

## Source correspondence

Corresponds to Section 3.2 (`eq_ansatzes`, `eq_rel_f_f_tilde`), Section 3.3.1 (Theorem
`theo_reg_ansatz_error`, Eqs. `eq_regularization_error` and `eq:ugamma-diffs`, Appendix B.7), and
Sections 4.1–4.2 (ICNN extension `eq_extend_approximation`, repaired `eq_alpha_0_approx` matching
Algorithm 2, `eq_u_from_alpha`, `eq_psi`, triangle inequality, and boundary finiteness of
`\hat{h}^\gamma`) of `arXiv:2404.14312v3`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14312

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

section Helpers

private theorem nonempty_of_neZero_measure {V : Type*} [MeasurableSpace V]
    (μ : Measure V) [NeZero μ] : Nonempty V := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact NeZero.ne μ (Subsingleton.elim _ _)

private theorem isBounded_range_of_norm_le {V : Type*} {n : ℕ}
    {m : V → EuclideanSpace ℝ (Fin (n + 1))} {C : ℝ} (hC : ∀ v, ‖m v‖ ≤ C) :
    Bornology.IsBounded (Set.range m) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))]
  refine ⟨C, ?_⟩
  rintro _ ⟨v, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hC v

private theorem norm_le_sqrt_mul_of_abs_coord_le {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} {C : ℝ} (hC : 0 ≤ C) (hx : ∀ i, |x i| ≤ C) :
    ‖x‖ ≤ Real.sqrt (n + 1 : ℝ) * C := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (n + 1 : ℝ) * C) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)]
    calc ∑ i : Fin (n + 1), (x i) ^ 2
        ≤ ∑ _i : Fin (n + 1), C ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : |x i| ≤ C := hx i
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (x i)]) hi
      _ = (n + 1 : ℝ) * C ^ 2 := by simp
  have hprod : 0 ≤ Real.sqrt (n + 1 : ℝ) * C := mul_nonneg (Real.sqrt_nonneg _) hC
  nlinarith [norm_nonneg x]

private theorem neg_half_mul_sq_mul_nonpos {γ M m₀ : ℝ} (hγ : 0 < γ) (hm₀ : 0 < m₀) :
    -(γ / 2) * M ^ 2 * m₀ ≤ 0 := by
  have h : 0 ≤ (γ / 2) * M ^ 2 * m₀ := by positivity
  linarith

private theorem measure_real_univ_pos_aux {V : Type*} [MeasurableSpace V]
    (μ : Measure V) [IsFiniteMeasure μ] [NeZero μ] : 0 < μ.real Set.univ := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)) (measure_ne_top μ _)

private theorem strictConvexOn_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    StrictConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
      inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    have hb1 : b = 1 - a := by linarith
    rw [hb1]
    ring
  have hxy : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 := mul_pos (mul_pos ha hb) hxy
  linarith

private theorem multichoose_three_add_two_sub (e : ℕ) :
    (3 : ℕ).multichoose (e + 2) - (3 : ℕ).multichoose e = 2 * e + 5 := by
  have h2 : ∀ k : ℕ, (2 : ℕ).multichoose k = k + 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.multichoose_succ_succ, Nat.multichoose_one, ih]
      omega
  have hstep : ∀ k : ℕ, (3 : ℕ).multichoose (k + 1) = (3 : ℕ).multichoose k + (k + 2) := by
    intro k
    have hrec :
        (3 : ℕ).multichoose (k + 1) = (2 : ℕ).multichoose (k + 1) + (3 : ℕ).multichoose k :=
      Nat.multichoose_succ_succ 2 k
    rw [hrec, h2 (k + 1)]
    omega
  rw [hstep (e + 1), hstep e]
  omega

private theorem sum_odd_fin (N : ℕ) :
    ∑ d : Fin (N + 1), (2 * d.1 + 1) = (N + 1) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private theorem sum_sq_norm_eq_of_equiv {n : ℕ} {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖x‖ ^ 2 = ∑ k : ι, (x (e k)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact (Fintype.sum_equiv e (fun k ↦ (x (e k)) ^ 2) (fun i ↦ (x i) ^ 2) (fun _ ↦ rfl)).symm

end Helpers

variable {V : Type*} [MeasurableSpace V] {n : ℕ}

/-! ### Gradient Ansatz and Reconstructed Moments -/

section GradientAnsatz

/-- Gradient-based exponential ansatz `v ↦ exp ⟪g_u^γ, m v⟫`. -/
noncomputable def gradAnsatz (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) (v : V) : ℝ :=
  Real.exp ⟪entropyGrad μ m γ u, m v⟫

/-- Primal reconstructed moment vector `ũ^γ = ∫ f̃_u^γ(v) m(v) dμ(v)`. -/
noncomputable def primalReconstructedMoment (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  momentVec μ m (primalAnsatz μ m γ u)

/-- Gradient reconstructed moment vector `u^γ = ∫ f_u^γ(v) m(v) dμ(v)`. -/
noncomputable def gradReconstructedMoment (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  momentVec μ m (gradAnsatz μ m γ u)

theorem gradAnsatz_def (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    gradAnsatz μ m γ u v = Real.exp ⟪entropyGrad μ m γ u, m v⟫ := rfl

theorem primalReconstructedMoment_def (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    primalReconstructedMoment μ m γ u = momentVec μ m (primalAnsatz μ m γ u) := rfl

theorem gradReconstructedMoment_def (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    gradReconstructedMoment μ m γ u = momentVec μ m (gradAnsatz μ m γ u) := rfl

/-- The gradient-based exponential ansatz is strictly positive everywhere. -/
theorem gradAnsatz_pos (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    0 < gradAnsatz μ m γ u v :=
  Real.exp_pos _

/-- Exact scaling relation `f_u^γ(v) = exp(-(γ / 2) ‖(α_u^γ)_#‖² m₀) f̃_u^γ(v)`. -/
theorem gradAnsatz_eq_exp_mul_primalAnsatz (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) {m₀ : ℝ} (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    gradAnsatz μ m γ u v =
      Real.exp (-(γ / 2) * ‖frunc (dualMin μ m γ u)‖ ^ 2 * m₀) *
        primalAnsatz μ m γ u v := by
  rw [gradAnsatz_def, primalAnsatz_def, entropyGrad_def, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, inner_eq_head_add_frunc (consVec _ _), consVec_zero, frunc_consVec,
    inner_zero_left, add_zero, hm₀_eq v, ← Real.exp_add]
  congr 1
  ring

/-- The gradient-based exponential ansatz is an admissible kinetic density. -/
theorem gradAnsatz_admissible {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    IsAdmissibleDensity μ m (gradAnsatz μ m γ u) := by
  have hfun : gradAnsatz μ m γ u =
      fun v ↦ Real.exp (-(γ / 2) * ‖frunc (dualMin μ m γ u)‖ ^ 2 * m₀) *
        primalAnsatz μ m γ u v :=
    funext fun v ↦ gradAnsatz_eq_exp_mul_primalAnsatz μ m hm₀_eq γ u v
  rw [hfun]
  exact (primalAnsatz_admissible (μ := μ) hm_meas hm_bdd γ u).smul_pos hm₀ hm₀_eq (Real.exp_pos _)

/-- Exact scaling relation `u^γ = exp(-(γ / 2) ‖β_{ū_#}^γ‖² m₀) ũ^γ` between the gradient and
primal reconstructed moments. -/
theorem gradReconstructedMoment_eq_exp_smul {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    gradReconstructedMoment μ m γ u =
      Real.exp (-(γ / 2) * ‖reducedDualMin μ m m₀ γ (frunc (normalizeVec u))‖ ^ 2 * m₀) •
        primalReconstructedMoment μ m γ u := by
  rw [gradReconstructedMoment_def, primalReconstructedMoment_def]
  have hfun : gradAnsatz μ m γ u =
      fun v ↦ Real.exp (-(γ / 2) * ‖frunc (dualMin μ m γ u)‖ ^ 2 * m₀) *
        primalAnsatz μ m γ u v :=
    funext fun v ↦ gradAnsatz_eq_exp_mul_primalAnsatz μ m hm₀_eq γ u v
  rw [hfun, momentVec_smul,
    frunc_dualMin_eq_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu]

end GradientAnsatz

/-! ### Moment Reconstruction Error Bounds -/

section MomentErrorBounds

/-- Exact discrepancy `ũ^γ = u - (u₀ γ) [0, (β_{ū_#}^γ)ᵀ]ᵀ` for the primal reconstructed
moment. -/
theorem primalReconstructedMoment_eq_sub {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    primalReconstructedMoment μ m γ u =
      u - (u 0 * γ) • consVec 0 (reducedDualMin μ m m₀ γ (frunc (normalizeVec u))) := by
  have hfooc := momentVec_exp_dualMin_add (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu
  rw [frunc_dualMin_eq_reducedDualMin (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu] at hfooc
  exact eq_sub_of_add_eq hfooc

/-- Exact Euclidean norm identity `‖ũ^γ - u‖ = u₀ γ ‖β_{ū_#}^γ‖`. -/
theorem norm_primalReconstructedMoment_sub_eq {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    ‖primalReconstructedMoment μ m γ u - u‖ =
      u 0 * γ * ‖reducedDualMin μ m m₀ γ (frunc (normalizeVec u))‖ := by
  rw [primalReconstructedMoment_eq_sub (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu,
    sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (mul_pos hu hγ).le,
    norm_consVec_zero_left]

/-- Regularization error bound `‖ũ^γ - u‖ ≤ u₀ γ M` whenever `β_{ū_#}^γ ∈ B_M`. -/
theorem norm_primalReconstructedMoment_sub_le {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    {M : ℝ} (hM : reducedDualMin μ m m₀ γ (frunc (normalizeVec u)) ∈ multiplierBall n M) :
    ‖primalReconstructedMoment μ m γ u - u‖ ≤ u 0 * γ * M := by
  rw [norm_primalReconstructedMoment_sub_eq (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu]
  exact mul_le_mul_of_nonneg_left (mem_multiplierBall_iff.mp hM).le (mul_pos hu hγ).le

/-- Gradient-vs-primal discrepancy bound
`‖u^γ - ũ^γ‖ ≤ (1 - exp(-(γ / 2) M² m₀)) ‖ũ^γ‖` whenever `β_{ū_#}^γ ∈ B_M`. -/
theorem norm_gradReconstructedMoment_sub_primal_le {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    {M : ℝ} (hM : reducedDualMin μ m m₀ γ (frunc (normalizeVec u)) ∈ multiplierBall n M) :
    ‖gradReconstructedMoment μ m γ u - primalReconstructedMoment μ m γ u‖ ≤
      (1 - Real.exp (-(γ / 2) * M ^ 2 * m₀)) * ‖primalReconstructedMoment μ m γ u‖ := by
  set β := reducedDualMin μ m m₀ γ (frunc (normalizeVec u))
  set c := Real.exp (-(γ / 2) * ‖β‖ ^ 2 * m₀)
  have hdiff : gradReconstructedMoment μ m γ u - primalReconstructedMoment μ m γ u =
      -((1 - c) • primalReconstructedMoment μ m γ u) := by
    rw [gradReconstructedMoment_eq_exp_smul (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu,
      sub_smul, one_smul, neg_sub]
  have hc_le : c ≤ 1 := Real.exp_le_one_iff.mpr (neg_half_mul_sq_mul_nonpos hγ hm₀)
  have hnorm_eq :
      ‖gradReconstructedMoment μ m γ u - primalReconstructedMoment μ m γ u‖ =
        (1 - c) * ‖primalReconstructedMoment μ m γ u‖ := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc_le)]
  have hβM : ‖β‖ ≤ M := (mem_multiplierBall_iff.mp hM).le
  have hsq : ‖β‖ ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg β]) hβM
  have hexp : Real.exp (-(γ / 2) * M ^ 2 * m₀) ≤ c := by
    apply Real.exp_le_exp.mpr
    have hmul : (γ / 2) * ‖β‖ ^ 2 * m₀ ≤ (γ / 2) * M ^ 2 * m₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hm₀.le
    linarith
  rw [hnorm_eq]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Intermediate moment reconstruction error bound
`‖u^γ - u‖ ≤ u₀ γ M + (1 - exp(-(γ / 2) M² m₀)) ‖ũ^γ‖` whenever `β_{ū_#}^γ ∈ B_M`. -/
theorem norm_gradReconstructedMoment_sub_le_middle {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    {M : ℝ} (hM : reducedDualMin μ m m₀ γ (frunc (normalizeVec u)) ∈ multiplierBall n M) :
    ‖gradReconstructedMoment μ m γ u - u‖ ≤
      u 0 * γ * M +
        (1 - Real.exp (-(γ / 2) * M ^ 2 * m₀)) * ‖primalReconstructedMoment μ m γ u‖ := by
  calc ‖gradReconstructedMoment μ m γ u - u‖
      ≤ ‖gradReconstructedMoment μ m γ u - primalReconstructedMoment μ m γ u‖ +
          ‖primalReconstructedMoment μ m γ u - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 - Real.exp (-(γ / 2) * M ^ 2 * m₀)) * ‖primalReconstructedMoment μ m γ u‖ +
          u 0 * γ * M :=
        add_le_add
          (norm_gradReconstructedMoment_sub_primal_le (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu hM)
          (norm_primalReconstructedMoment_sub_le (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu hM)
    _ = u 0 * γ * M +
          (1 - Real.exp (-(γ / 2) * M ^ 2 * m₀)) * ‖primalReconstructedMoment μ m γ u‖ :=
        add_comm _ _

/-- Total mass identity `∫ f̃_u^γ(v) dμ(v) = u₀ / m₀` for the primal optimal ansatz. -/
theorem integral_primalAnsatz_eq {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    ∫ v, primalAnsatz μ m γ u v ∂μ = u 0 / m₀ := by
  have h0 := momentVec_primalAnsatz_zero (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu
  have hadm := primalAnsatz_admissible (μ := μ) hm_meas hm_bdd γ u
  rw [momentVec_apply hadm.2.1 0] at h0
  simp_rw [hm₀_eq] at h0
  rw [integral_mul_const] at h0
  exact eq_div_of_mul_eq hm₀.ne' h0

/-- Norm bound `‖ũ^γ‖ ≤ (u₀ / m₀) C` from a uniform Euclidean norm bound `∀ v, ‖m v‖ ≤ C`. -/
theorem norm_primalReconstructedMoment_le_of_norm_bound {μ : Measure V} [IsFiniteMeasure μ]
    [NeZero μ] {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {C : ℝ} (hC : ∀ v, ‖m v‖ ≤ C)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    ‖primalReconstructedMoment μ m γ u‖ ≤ (u 0 / m₀) * C := by
  have hm_bdd : Bornology.IsBounded (Set.range m) := isBounded_range_of_norm_le hC
  have hadm := primalAnsatz_admissible (μ := μ) hm_meas hm_bdd γ u
  have hint_f : Integrable (primalAnsatz μ m γ u) μ :=
    integrable_exp_inner (μ := μ) hm_meas hm_bdd (dualMin μ m γ u)
  calc ‖primalReconstructedMoment μ m γ u‖
      = ‖∫ v, primalAnsatz μ m γ u v • m v ∂μ‖ := rfl
    _ ≤ ∫ v, ‖primalAnsatz μ m γ u v • m v‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, primalAnsatz μ m γ u v * C ∂μ := by
        refine integral_mono hadm.2.1.norm (hint_f.mul_const C) fun v ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hadm.1 v)]
        exact mul_le_mul_of_nonneg_left (hC v) (hadm.1 v)
    _ = (∫ v, primalAnsatz μ m γ u v ∂μ) * C := integral_mul_const _ _
    _ = (u 0 / m₀) * C := by
        rw [integral_primalAnsatz_eq (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu]

/-- Norm bound `‖ũ^γ‖ ≤ (u₀ / m₀) √(n + 1) C` from a uniform entrywise bound
`∀ v i, |m v i| ≤ C`. -/
theorem norm_primalReconstructedMoment_le_of_entry_bound {μ : Measure V} [IsFiniteMeasure μ]
    [NeZero μ] {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {C : ℝ} (hC : ∀ v i, |m v i| ≤ C)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    ‖primalReconstructedMoment μ m γ u‖ ≤ (u 0 / m₀) * Real.sqrt (n + 1 : ℝ) * C := by
  obtain ⟨v₀⟩ := nonempty_of_neZero_measure μ
  have hC_nn : 0 ≤ C := (abs_nonneg (m v₀ 0)).trans (hC v₀ 0)
  have hnorm : ∀ v, ‖m v‖ ≤ Real.sqrt (n + 1 : ℝ) * C :=
    fun v ↦ norm_le_sqrt_mul_of_abs_coord_le hC_nn (hC v)
  have hle := norm_primalReconstructedMoment_le_of_norm_bound
    (μ := μ) hm_meas hm₀ hm₀_eq hnorm hγ hu
  linarith

/-- Linear-factor norm bound `‖ũ^γ‖ ≤ (u₀ / m₀) (n + 1) C` from a uniform entrywise bound
`∀ v i, |m v i| ≤ C`. -/
theorem norm_primalReconstructedMoment_le_of_entry_bound_linear {μ : Measure V}
    [IsFiniteMeasure μ] [NeZero μ] {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {C : ℝ} (hC : ∀ v i, |m v i| ≤ C)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    ‖primalReconstructedMoment μ m γ u‖ ≤ (u 0 / m₀) * (n + 1 : ℝ) * C := by
  obtain ⟨v₀⟩ := nonempty_of_neZero_measure μ
  have hC_nn : 0 ≤ C := (abs_nonneg (m v₀ 0)).trans (hC v₀ 0)
  have hsqrt_le : Real.sqrt (n + 1 : ℝ) ≤ (n + 1 : ℝ) := by
    have h1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1), Real.sqrt_nonneg (n + 1 : ℝ)]
  calc ‖primalReconstructedMoment μ m γ u‖
      ≤ (u 0 / m₀) * Real.sqrt (n + 1 : ℝ) * C :=
        norm_primalReconstructedMoment_le_of_entry_bound (μ := μ) hm_meas hm₀ hm₀_eq hC hγ hu
    _ ≤ (u 0 / m₀) * (n + 1 : ℝ) * C := by
        have hpos : 0 ≤ u 0 / m₀ := div_nonneg hu.le hm₀.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le hpos) hC_nn

/-- Outer moment reconstruction error bound from a uniform Euclidean norm bound
`∀ v, ‖m v‖ ≤ C`. -/
theorem norm_gradReconstructedMoment_sub_le_of_norm_bound {μ : Measure V} [IsFiniteMeasure μ]
    [NeZero μ] {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {C : ℝ} (hC : ∀ v, ‖m v‖ ≤ C)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    {M : ℝ} (hM : reducedDualMin μ m m₀ γ (frunc (normalizeVec u)) ∈ multiplierBall n M) :
    ‖gradReconstructedMoment μ m γ u - u‖ ≤
      u 0 * (γ * M + (C / m₀) * (1 - Real.exp (-(γ / 2) * M ^ 2 * m₀))) := by
  have hm_bdd : Bornology.IsBounded (Set.range m) := isBounded_range_of_norm_le hC
  have hmid :=
    norm_gradReconstructedMoment_sub_le_middle (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu hM
  have hpr :=
    norm_primalReconstructedMoment_le_of_norm_bound (μ := μ) hm_meas hm₀ hm₀_eq hC hγ hu
  have h1e : 0 ≤ 1 - Real.exp (-(γ / 2) * M ^ 2 * m₀) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_half_mul_sq_mul_nonpos hγ hm₀))
  have hmul := mul_le_mul_of_nonneg_left hpr h1e
  calc ‖gradReconstructedMoment μ m γ u - u‖
      ≤ u 0 * γ * M +
          (1 - Real.exp (-(γ / 2) * M ^ 2 * m₀)) * ‖primalReconstructedMoment μ m γ u‖ := hmid
    _ ≤ u 0 * γ * M +
          (1 - Real.exp (-(γ / 2) * M ^ 2 * m₀)) * ((u 0 / m₀) * C) := by linarith
    _ = u 0 * (γ * M + (C / m₀) * (1 - Real.exp (-(γ / 2) * M ^ 2 * m₀))) := by ring

/-- Sharper entrywise moment reconstruction error bound with factor `√(n + 1) / m₀`. -/
theorem norm_gradReconstructedMoment_sub_le_repaired_sqrt {μ : Measure V} [IsFiniteMeasure μ]
    [NeZero μ] {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {C : ℝ} (hC : ∀ v i, |m v i| ≤ C)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    {M : ℝ} (hM : reducedDualMin μ m m₀ γ (frunc (normalizeVec u)) ∈ multiplierBall n M) :
    ‖gradReconstructedMoment μ m γ u - u‖ ≤
      u 0 * (γ * M + (Real.sqrt (n + 1 : ℝ) / m₀) * C *
        (1 - Real.exp (-(γ / 2) * M ^ 2 * m₀))) := by
  obtain ⟨v₀⟩ := nonempty_of_neZero_measure μ
  have hC_nn : 0 ≤ C := (abs_nonneg (m v₀ 0)).trans (hC v₀ 0)
  have hnorm : ∀ v, ‖m v‖ ≤ Real.sqrt (n + 1 : ℝ) * C :=
    fun v ↦ norm_le_sqrt_mul_of_abs_coord_le hC_nn (hC v)
  have hle := norm_gradReconstructedMoment_sub_le_of_norm_bound
    (μ := μ) hm_meas hm₀ hm₀_eq hnorm hγ hu hM
  refine hle.trans_eq ?_
  ring

/-- Repaired outer moment reconstruction error bound with factor `(n + 1) / m₀` and `m₀` inside
the exponential. -/
theorem norm_gradReconstructedMoment_sub_le_repaired {μ : Measure V} [IsFiniteMeasure μ]
    [NeZero μ] {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {C : ℝ} (hC : ∀ v i, |m v i| ≤ C)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    {M : ℝ} (hM : reducedDualMin μ m m₀ γ (frunc (normalizeVec u)) ∈ multiplierBall n M) :
    ‖gradReconstructedMoment μ m γ u - u‖ ≤
      u 0 * (γ * M + ((n + 1 : ℝ) / m₀) * C *
        (1 - Real.exp (-(γ / 2) * M ^ 2 * m₀))) := by
  obtain ⟨v₀⟩ := nonempty_of_neZero_measure μ
  have hC_nn : 0 ≤ C := (abs_nonneg (m v₀ 0)).trans (hC v₀ 0)
  have hsqrt_le : Real.sqrt (n + 1 : ℝ) ≤ (n + 1 : ℝ) := by
    have h1 : (1 : ℝ) ≤ n + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1), Real.sqrt_nonneg (n + 1 : ℝ)]
  have h1e : 0 ≤ 1 - Real.exp (-(γ / 2) * M ^ 2 * m₀) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_half_mul_sq_mul_nonpos hγ hm₀))
  have hle := norm_gradReconstructedMoment_sub_le_repaired_sqrt
    (μ := μ) hm_meas hm₀ hm₀_eq hC hγ hu hM
  refine hle.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hu.le
  refine add_le_add le_rfl ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsqrt_le hm₀.le) hC_nn) h1e

end MomentErrorBounds

/-! ### Spherical Harmonic Sup-Norm Bounds and Specialization on `𝕊²` -/

section SphericalHarmonicBounds

/-- Dimension of the space of homogeneous harmonic polynomials of degree `d` in three
variables. -/
theorem finrank_harmonicSubmodule_fin_three (d : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ d) = 2 * d + 1 := by
  match d with
  | 0 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by decide : 0 ≤ 1)]
    simp
  | 1 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by decide : 1 ≤ 1)]
    simp
  | e + 2 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin]
    have h := multichoose_three_add_two_sub e
    omega

/-- Exact `L²` norm relation between `uniformSphereMeasure` and `sphereMeasure3` for continuous
functions on the unit 2-sphere. -/
theorem norm_toLp_uniformSphereMeasure_eq (f : C(unitSphere3, ℝ)) :
    ‖ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))
        ℝ f‖ =
      (Real.sqrt (sphereMeasure3.real Set.univ))⁻¹ *
        Real.sqrt (∫ x, (f x) ^ 2 ∂sphereMeasure3) := by
  have hsq :
      ‖ContinuousMap.toLp 2
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ f‖ ^ 2 =
        (sphereMeasure3.real Set.univ)⁻¹ * ∫ x, (f x) ^ 2 ∂sphereMeasure3 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr :
        ∫ x, ⟪(ContinuousMap.toLp 2
            (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ f) x,
          (ContinuousMap.toLp 2
            (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ f) x⟫
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
        ∫ x, (f x) ^ 2 ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
      refine integral_congr_ae ?_
      filter_upwards [f.coeFn_toAEEqFun
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))] with x hx
      simp [hx, sq]
    rw [hcongr, TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure]
    change ((sphereMeasure3 Set.univ)⁻¹).toReal • ∫ x, (f x) ^ 2 ∂sphereMeasure3 = _
    rw [ENNReal.toReal_inv, smul_eq_mul, Measure.real_def]
  have hrhs_nn :
      0 ≤ (Real.sqrt (sphereMeasure3.real Set.univ))⁻¹ *
        Real.sqrt (∫ x, (f x) ^ 2 ∂sphereMeasure3) := by positivity
  have hint_nn : 0 ≤ ∫ x, (f x) ^ 2 ∂sphereMeasure3 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_eq :
      ‖ContinuousMap.toLp 2
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ f‖ ^ 2 =
        ((Real.sqrt (sphereMeasure3.real Set.univ))⁻¹ *
          Real.sqrt (∫ x, (f x) ^ 2 ∂sphereMeasure3)) ^ 2 := by
    rw [hsq, mul_pow, inv_pow, Real.sq_sqrt sphereMeasure3_real_univ_pos.le,
      Real.sq_sqrt hint_nn]
  nlinarith [norm_nonneg (ContinuousMap.toLp 2
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ f)]

/-- Pointwise Nikolskii `L^∞`-to-`L²(𝕊²)` bound for degree-`d` spherical harmonics on the
2-sphere. -/
theorem abs_sphericalHarmonic_le_sqrt_div_sphereMeasure3 (d : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d) (v : unitSphere3) :
    |(Y : C(unitSphere3, ℝ)) v| ≤
      Real.sqrt ((2 * d + 1 : ℝ) / sphereMeasure3.real Set.univ) *
        Real.sqrt (∫ x, ((Y : C(unitSphere3, ℝ)) x) ^ 2 ∂sphereMeasure3) := by
  have hnik := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp (σ := Fin 3) d Y
  have hpt : |(Y : C(unitSphere3, ℝ)) v| ≤ ‖(Y : C(unitSphere3, ℝ))‖ := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (Y : C(unitSphere3, ℝ)) v
  calc |(Y : C(unitSphere3, ℝ)) v|
      ≤ ‖(Y : C(unitSphere3, ℝ))‖ := hpt
    _ ≤ Real.sqrt (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ d)) *
          ‖ContinuousMap.toLp 2
            (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ℝ
            (Y : C(unitSphere3, ℝ))‖ := hnik
    _ = Real.sqrt (2 * d + 1 : ℝ) *
          ((Real.sqrt (sphereMeasure3.real Set.univ))⁻¹ *
            Real.sqrt (∫ x, ((Y : C(unitSphere3, ℝ)) x) ^ 2 ∂sphereMeasure3)) := by
        rw [finrank_harmonicSubmodule_fin_three, norm_toLp_uniformSphereMeasure_eq]
        push_cast
        rfl
    _ = Real.sqrt ((2 * d + 1 : ℝ) / sphereMeasure3.real Set.univ) *
          Real.sqrt (∫ x, ((Y : C(unitSphere3, ℝ)) x) ^ 2 ∂sphereMeasure3) := by
        rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * d + 1), div_eq_mul_inv, mul_assoc]

/-- Pointwise bound `|Y(v)| ≤ √((2 d + 1) / |𝕊²|)` for an `L²(𝕊²)`-unit spherical harmonic of
degree `d`. -/
theorem abs_sphericalHarmonic_le_of_l2_eq_one (d : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d)
    (hY : ∫ x, ((Y : C(unitSphere3, ℝ)) x) ^ 2 ∂sphereMeasure3 = 1) (v : unitSphere3) :
    |(Y : C(unitSphere3, ℝ)) v| ≤
      Real.sqrt ((2 * d + 1 : ℝ) / sphereMeasure3.real Set.univ) := by
  have h := abs_sphericalHarmonic_le_sqrt_div_sphereMeasure3 d Y v
  rw [hY, Real.sqrt_one, mul_one] at h
  exact h

/-- Exact sum-of-squares identity `∑ j, (b j v)² = (2 d + 1) / |𝕊²|` for any
`L²(𝕊²)`-orthonormal basis of degree-`d` spherical harmonics. -/
theorem sum_sq_sphericalHarmonic_orthonormal_eq (d : ℕ)
    (b : Fin (2 * d + 1) → MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d)
    (hb : ∀ i j,
      ∫ x, (b i : C(unitSphere3, ℝ)) x * (b j : C(unitSphere3, ℝ)) x ∂sphereMeasure3 =
        if i = j then 1 else 0)
    (v : unitSphere3) :
    ∑ j : Fin (2 * d + 1), ((b j : C(unitSphere3, ℝ)) v) ^ 2 =
      (2 * d + 1 : ℝ) / sphereMeasure3.real Set.univ := by
  classical
  set c : ℝ := Real.sqrt (sphereMeasure3.real Set.univ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr sphereMeasure3_real_univ_pos
  have hc_sq : c ^ 2 = sphereMeasure3.real Set.univ :=
    Real.sq_sqrt sphereMeasure3_real_univ_pos.le
  let f : Fin (2 * d + 1) → MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) d :=
    fun j ↦ c • MvPolynomial.sphericalHarmonicEquivLp d (b j)
  have hinner : ∀ i j : Fin (2 * d + 1), ⟪f i, f j⟫ = if i = j then 1 else 0 := fun i j ↦ by
    dsimp only [f]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      MvPolynomial.inner_sphericalHarmonicEquivLp_eq_integral,
      TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure]
    change c * (c * (((sphereMeasure3 Set.univ)⁻¹).toReal •
      ∫ x, (b i : C(unitSphere3, ℝ)) x * (b j : C(unitSphere3, ℝ)) x ∂sphereMeasure3)) = _
    rw [ENNReal.toReal_inv, smul_eq_mul, ← Measure.real_def, hb i j]
    have hmul : c * (c * (sphereMeasure3.real Set.univ)⁻¹) = 1 := by
      calc c * (c * (sphereMeasure3.real Set.univ)⁻¹)
          = c ^ 2 * (sphereMeasure3.real Set.univ)⁻¹ := by ring
        _ = sphereMeasure3.real Set.univ * (sphereMeasure3.real Set.univ)⁻¹ := by rw [hc_sq]
        _ = 1 := mul_inv_cancel₀ sphereMeasure3_real_univ_pos.ne'
    split_ifs <;> nlinarith
  have horth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    exact hinner
  have hcard : Fintype.card (Fin (2 * d + 1)) =
      Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) d) := by
    rw [Fintype.card_fin, MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
      finrank_harmonicSubmodule_fin_three]
  let B : OrthonormalBasis (Fin (2 * d + 1)) ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) d) :=
    (basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent hcard).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using horth)
  have hB_apply : ∀ j, B j = f j := fun j ↦ by
    simp [B, Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hdiag := MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis d B v v
  rw [MvPolynomial.zonalHarmonic_apply_self, finrank_harmonicSubmodule_fin_three] at hdiag
  have hsum :
      ∑ j : Fin (2 * d + 1),
        ((MvPolynomial.sphericalHarmonicEquivLp d).symm (B j) : C(unitSphere3, ℝ)) v *
          ((MvPolynomial.sphericalHarmonicEquivLp d).symm (B j) : C(unitSphere3, ℝ)) v =
      sphereMeasure3.real Set.univ *
        ∑ j : Fin (2 * d + 1), ((b j : C(unitSphere3, ℝ)) v) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB_apply j]
    dsimp only [f]
    rw [map_smul, LinearEquiv.symm_apply_apply]
    change (c * (b j : C(unitSphere3, ℝ)) v) * (c * (b j : C(unitSphere3, ℝ)) v) = _
    rw [← hc_sq]
    ring
  rw [hsum] at hdiag
  have hcast : ((2 * d + 1 : ℕ) : ℝ) = (2 * d + 1 : ℝ) := by push_cast; rfl
  rw [hcast] at hdiag
  exact eq_div_of_mul_eq sphereMeasure3_real_univ_pos.ne' (by linarith)

/-- Exact Euclidean norm `‖m v‖ = √((n + 1) / |𝕊²|)` for any full `L²(𝕊²)`-orthonormal spherical
harmonic basis up to degree `N`. -/
theorem norm_sphericalHarmonicBasis_eq {N : ℕ}
    (e : (Σ d : Fin (N + 1), Fin (2 * d.1 + 1)) ≃ Fin (n + 1))
    (b : (d : Fin (N + 1)) → Fin (2 * d.1 + 1) →
      MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d.1)
    (hb : ∀ (d : Fin (N + 1)) (i j : Fin (2 * d.1 + 1)),
      ∫ x, (b d i : C(unitSphere3, ℝ)) x * (b d j : C(unitSphere3, ℝ)) x ∂sphereMeasure3 =
        if i = j then 1 else 0)
    (m : unitSphere3 → EuclideanSpace ℝ (Fin (n + 1)))
    (hm : ∀ v d j, m v (e ⟨d, j⟩) = (b d j : C(unitSphere3, ℝ)) v) (v : unitSphere3) :
    ‖m v‖ = Real.sqrt ((n + 1 : ℝ) / sphereMeasure3.real Set.univ) := by
  have hn_eq : n + 1 = (N + 1) ^ 2 := by
    have hcard := Fintype.card_congr e
    rw [Fintype.card_sigma, Fintype.card_fin] at hcard
    simp only [Fintype.card_fin] at hcard
    rw [sum_odd_fin] at hcard
    exact hcard.symm
  have hsq : ‖m v‖ ^ 2 = (n + 1 : ℝ) / sphereMeasure3.real Set.univ := by
    rw [sum_sq_norm_eq_of_equiv e (m v), Fintype.sum_sigma]
    have hinner : ∀ d : Fin (N + 1),
        ∑ j : Fin (2 * d.1 + 1), (m v (e ⟨d, j⟩)) ^ 2 =
          (2 * d.1 + 1 : ℝ) / sphereMeasure3.real Set.univ := fun d ↦ by
      simp_rw [hm v d]
      exact sum_sq_sphericalHarmonic_orthonormal_eq d.1 (b d) (hb d) v
    simp_rw [hinner, ← Finset.sum_div]
    congr 1
    have hsum : ∑ d : Fin (N + 1), (2 * (d.1 : ℝ) + 1) = ((N + 1) ^ 2 : ℕ) := by
      rw [← sum_odd_fin N]
      push_cast
      rfl
    rw [hsum, ← hn_eq]
    push_cast
    rfl
  rw [← Real.sqrt_sq (norm_nonneg (m v)), hsq]

/-- Sharp moment reconstruction error bound on `𝕊²` for spherical harmonic bases satisfying
`m v 0 = |𝕊²|⁻¹/²` and `‖m v‖ ≤ √((n + 1) / |𝕊²|)`. -/
theorem norm_gradReconstructedMoment_sub_le_sphericalHarmonic
    {m : unitSphere3 → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m)
    (hm₀_eq : ∀ v, m v 0 = 1 / Real.sqrt (sphereMeasure3.real Set.univ))
    (hm_norm : ∀ v, ‖m v‖ ≤ Real.sqrt ((n + 1 : ℝ) / sphereMeasure3.real Set.univ))
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    {M : ℝ}
    (hM : reducedDualMin sphereMeasure3 m (1 / Real.sqrt (sphereMeasure3.real Set.univ)) γ
      (frunc (normalizeVec u)) ∈ multiplierBall n M) :
    ‖gradReconstructedMoment sphereMeasure3 m γ u - u‖ ≤
      u 0 * (γ * M +
        Real.sqrt (n + 1 : ℝ) *
          (1 - Real.exp (-(γ / 2) * M ^ 2 *
            (1 / Real.sqrt (sphereMeasure3.real Set.univ))))) := by
  have : IsFiniteMeasure sphereMeasure3 := isFiniteMeasure_sphereMeasure3
  have : NeZero sphereMeasure3 := neZero_sphereMeasure3
  have hm₀_pos : 0 < 1 / Real.sqrt (sphereMeasure3.real Set.univ) :=
    div_pos one_pos (Real.sqrt_pos.mpr sphereMeasure3_real_univ_pos)
  have hle := norm_gradReconstructedMoment_sub_le_of_norm_bound
    (μ := sphereMeasure3) hm_meas hm₀_pos hm₀_eq hm_norm hγ hu hM
  refine hle.trans_eq ?_
  have hratio :
      Real.sqrt ((n + 1 : ℝ) / sphereMeasure3.real Set.univ) /
        (1 / Real.sqrt (sphereMeasure3.real Set.univ)) = Real.sqrt (n + 1 : ℝ) := by
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ n + 1)]
    have hsqrt_ne : Real.sqrt (sphereMeasure3.real Set.univ) ≠ 0 :=
      (Real.sqrt_pos.mpr sphereMeasure3_real_univ_pos).ne'
    field_simp [hsqrt_ne]
  rw [hratio]

/-- Exact printed spherical harmonic moment reconstruction error bound for `4 ≤ n + 1`. -/
theorem norm_gradReconstructedMoment_sub_le_sphericalHarmonic_printed
    {m : unitSphere3 → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m)
    (hm₀_eq : ∀ v, m v 0 = 1 / Real.sqrt (sphereMeasure3.real Set.univ))
    (hm_norm : ∀ v, ‖m v‖ ≤ Real.sqrt ((n + 1 : ℝ) / sphereMeasure3.real Set.univ))
    (hn : 4 ≤ n + 1)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    {M : ℝ}
    (hM : reducedDualMin sphereMeasure3 m (1 / Real.sqrt (sphereMeasure3.real Set.univ)) γ
      (frunc (normalizeVec u)) ∈ multiplierBall n M) :
    ‖gradReconstructedMoment sphereMeasure3 m γ u - u‖ ≤
      u 0 * (γ * M +
        (n + 1 : ℝ) * Real.sqrt ((n + 1 : ℝ) / sphereMeasure3.real Set.univ) *
          (1 - Real.exp (-(γ / 2) * M ^ 2))) := by
  have hsharp := norm_gradReconstructedMoment_sub_le_sphericalHarmonic
    hm_meas hm₀_eq hm_norm hγ hu hM
  have harea : sphereMeasure3.real Set.univ = 4 * Real.pi := sphereMeasure3_real_univ
  have hsqrt_gt_one : 1 < Real.sqrt (sphereMeasure3.real Set.univ) := by
    rw [harea]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h12 : (1 : ℝ) < 4 * Real.pi := by linarith
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h12
  have hm₀_lt_one : 1 / Real.sqrt (sphereMeasure3.real Set.univ) < 1 := by
    rw [div_lt_one (zero_lt_one.trans hsqrt_gt_one)]
    exact hsqrt_gt_one
  have hexp_le :
      1 - Real.exp (-(γ / 2) * M ^ 2 * (1 / Real.sqrt (sphereMeasure3.real Set.univ))) ≤
        1 - Real.exp (-(γ / 2) * M ^ 2) := by
    have harg : -(γ / 2) * M ^ 2 ≤
        -(γ / 2) * M ^ 2 * (1 / Real.sqrt (sphereMeasure3.real Set.univ)) := by
      have hnonneg : 0 ≤ (γ / 2) * M ^ 2 := by positivity
      nlinarith
    linarith [Real.exp_le_exp.mpr harg]
  have h1e_nn :
      0 ≤ 1 - Real.exp (-(γ / 2) * M ^ 2 * (1 / Real.sqrt (sphereMeasure3.real Set.univ))) := by
    have hm₀_pos : 0 < 1 / Real.sqrt (sphereMeasure3.real Set.univ) :=
      div_pos one_pos (zero_lt_one.trans hsqrt_gt_one)
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_half_mul_sq_mul_nonpos hγ hm₀_pos))
  have hsqrt_lt_four : Real.sqrt (sphereMeasure3.real Set.univ) < 4 := by
    rw [harea]
    calc Real.sqrt (4 * Real.pi)
        < Real.sqrt ((4 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith [Real.pi_lt_four])
      _ = 4 := Real.sqrt_sq (by norm_num)
  have hfactor :
      Real.sqrt (n + 1 : ℝ) ≤
        (n + 1 : ℝ) * Real.sqrt ((n + 1 : ℝ) / sphereMeasure3.real Set.univ) := by
    have hnR : (4 : ℝ) ≤ n + 1 := by exact_mod_cast hn
    have hdiv_ge_one : 1 ≤ (n + 1 : ℝ) / Real.sqrt (sphereMeasure3.real Set.univ) := by
      rw [one_le_div (zero_lt_one.trans hsqrt_gt_one)]
      linarith
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ n + 1)]
    have hmul := mul_le_mul_of_nonneg_right hdiv_ge_one (Real.sqrt_nonneg (n + 1 : ℝ))
    calc Real.sqrt (n + 1 : ℝ)
        = 1 * Real.sqrt (n + 1 : ℝ) := (one_mul _).symm
      _ ≤ (n + 1 : ℝ) / Real.sqrt (sphereMeasure3.real Set.univ) * Real.sqrt (n + 1 : ℝ) := hmul
      _ = (n + 1 : ℝ) * (Real.sqrt (n + 1 : ℝ) / Real.sqrt (sphereMeasure3.real Set.univ)) := by
          ring
  refine hsharp.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hu.le
  refine add_le_add le_rfl ?_
  exact mul_le_mul hfactor hexp_le h1e_nn (by positivity)

end SphericalHarmonicBounds

/-! ### ICNN Strict Convexity, Perspective Gradient, and `ψ^γ` Properties -/

section NeuralNetworkClosure

/-- Strictly convex regularized ICNN surrogate `w ↦ net.evalScalar σ w + (ε / 2) ‖w‖²` for the
reduced entropy function. -/
noncomputable def ficnnRegularizedEntropy {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn n 1 width) (σ : ℝ → ℝ) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  net.evalScalar σ w.ofLp + (ε / 2) * ‖w‖ ^ 2

theorem ficnnRegularizedEntropy_def {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn n 1 width) (σ : ℝ → ℝ) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ficnnRegularizedEntropy net σ ε w = net.evalScalar σ w.ofLp + (ε / 2) * ‖w‖ ^ 2 := rfl

/-- Strict convexity of the regularized ICNN surrogate on `ℝⁿ` under nonnegative hidden weights,
convex monotone activation, and `ε > 0`. -/
theorem strictConvexOn_ficnnRegularizedEntropy {k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn n 1 width) {σ : ℝ → ℝ} {ε : ℝ}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ)
    (hε : 0 < ε) :
    StrictConvexOn ℝ Set.univ (ficnnRegularizedEntropy net σ ε) := by
  have hnet_conv :
      ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin n) ↦ net.evalScalar σ w.ofLp) := by
    have hbase := net.convexOn_evalScalar hW hσ_conv hσ_mono
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    exact hbase.2 (mem_univ x.ofLp) (mem_univ y.ofLp) ha hb hab
  have hquad_strict :
      StrictConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin n) ↦ (ε / 2) * ‖w‖ ^ 2) := by
    have hsc := strictConvexOn_norm_sq (E := EuclideanSpace ℝ (Fin n))
    refine ⟨convex_univ, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
    have hlt := hsc.2 hx hy hne ha hb hab
    simp only [smul_eq_mul] at hlt ⊢
    nlinarith
  refine ⟨convex_univ, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have h1 := hnet_conv.2 hx hy ha.le hb.le hab
  have h2 := hquad_strict.2 hx hy hne ha hb hab
  simp only [ficnnRegularizedEntropy_def, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Strict convexity of the perspective extension of a regularized ICNN surrogate on
`{u : u₀ > 0}`. -/
theorem strictConvexOn_perspectiveEntropy_ficnn {k : ℕ} {width : Fin (k + 1) → ℕ}
    {m₀ : ℝ} (hm₀ : 0 < m₀) (net : Optimization.Ficnn n 1 width) {σ : ℝ → ℝ} {ε : ℝ}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ)
    (hε : 0 < ε) :
    StrictConvexOn ℝ {u : EuclideanSpace ℝ (Fin (n + 1)) | 0 < u 0}
      (perspectiveEntropy m₀ (ficnnRegularizedEntropy net σ ε)) :=
  strictConvexOn_perspectiveEntropy hm₀
    (strictConvexOn_ficnnRegularizedEntropy net hW hσ_conv hσ_mono hε)

/-- Full gradient of the perspective extension `perspectiveEntropy m₀ hHat` at `u` (`u₀ > 0`). -/
theorem gradient_perspectiveEntropy (m₀ : ℝ)
    {hHat : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    {gHat : EuclideanSpace ℝ (Fin n)} (hu : 0 < u 0)
    (hh : HasGradientAt hHat gHat (frunc (normalizeVec u))) :
    gradient (perspectiveEntropy m₀ hHat) u =
      consVec (hHat (frunc (normalizeVec u)) - ⟪frunc (normalizeVec u), gHat⟫ +
        (Real.log (u 0) + 1) / m₀) gHat :=
  (hasGradientAt_perspectiveEntropy m₀ hu hh).gradient

/-- Zeroth partial derivative of `perspectiveEntropy m₀ hHat` at `u` (`u₀ > 0`). -/
theorem deriv_head_perspectiveEntropy (m₀ : ℝ)
    {hHat : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    {gHat : EuclideanSpace ℝ (Fin n)} (hu : 0 < u 0)
    (hh : HasGradientAt hHat gHat (frunc (normalizeVec u))) :
    gradient (perspectiveEntropy m₀ hHat) u 0 =
      hHat (frunc (normalizeVec u)) - ⟪frunc (normalizeVec u), gHat⟫ +
        (Real.log (u 0) + 1) / m₀ := by
  rw [gradient_perspectiveEntropy m₀ hu hh, consVec_zero]

/-- Fruncated gradient of `perspectiveEntropy m₀ hHat` at `u` (`u₀ > 0`) equals `gHat`. -/
theorem frunc_gradient_perspectiveEntropy (m₀ : ℝ)
    {hHat : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    {gHat : EuclideanSpace ℝ (Fin n)} (hu : 0 < u 0)
    (hh : HasGradientAt hHat gHat (frunc (normalizeVec u))) :
    frunc (gradient (perspectiveEntropy m₀ hHat) u) = gHat := by
  rw [gradient_perspectiveEntropy m₀ hu hh, frunc_consVec]

omit [MeasurableSpace V] in
/-- Surrogate gradient-based exponential ansatz `v ↦ exp ⟪∇ h^p(u), m v⟫`. -/
noncomputable def approxGradAnsatz (hApprox : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1))) (v : V) : ℝ :=
  Real.exp ⟪gradient hApprox u, m v⟫

/-- Moment vector reconstructed from the surrogate gradient ansatz. -/
noncomputable def approxReconstructedMoment (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (hApprox : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  momentVec μ m (approxGradAnsatz hApprox m u)

omit [MeasurableSpace V] in
theorem approxGradAnsatz_def (hApprox : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    approxGradAnsatz hApprox m u v = Real.exp ⟪gradient hApprox u, m v⟫ := rfl

theorem approxReconstructedMoment_def (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (hApprox : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    approxReconstructedMoment μ m hApprox u = momentVec μ m (approxGradAnsatz hApprox m u) := rfl

omit [MeasurableSpace V] in
/-- The surrogate gradient-based exponential ansatz is strictly positive everywhere. -/
theorem approxGradAnsatz_pos (hApprox : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    0 < approxGradAnsatz hApprox m u v :=
  Real.exp_pos _

/-- Difference identity `ψ^γ(β) - ψ^0(β) = γ β` for the formal moment reconstruction map. -/
theorem psiMap_sub_zero (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (m₀ γ : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    psiMap μ m m₀ γ β - psiMap μ m m₀ 0 β = γ • β := by
  simp [psiMap_def]

/-- Exact distance `‖ψ^0(β) - ψ^γ(β)‖ = γ ‖β‖` for `γ ≥ 0`. -/
theorem norm_psiMap_zero_sub_eq (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (m₀ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : EuclideanSpace ℝ (Fin n)) :
    ‖psiMap μ m m₀ 0 β - psiMap μ m m₀ γ β‖ = γ * ‖β‖ := by
  have hsub : psiMap μ m m₀ 0 β - psiMap μ m m₀ γ β = -(γ • β) := by
    rw [← neg_sub, psiMap_sub_zero]
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ]

/-- Perturbation bound `‖ψ^0(β) - ψ^γ(β)‖ ≤ γ M` for `γ ≥ 0` and `β ∈ B_M`. -/
theorem norm_psiMap_zero_sub_le (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (m₀ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {M : ℝ} {β : EuclideanSpace ℝ (Fin n)}
    (hM : β ∈ multiplierBall n M) :
    ‖psiMap μ m m₀ 0 β - psiMap μ m m₀ γ β‖ ≤ γ * M := by
  rw [norm_psiMap_zero_sub_eq μ m m₀ hγ β]
  exact mul_le_mul_of_nonneg_left (mem_multiplierBall_iff.mp hM).le hγ

/-- Triangle inequality decomposing surrogate moment reconstruction error into neural network
approximation error and partial regularization error. -/
theorem moment_approx_triangle_ineq (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (hApprox : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖approxReconstructedMoment μ m hApprox u - u‖ ≤
      ‖approxReconstructedMoment μ m hApprox u - gradReconstructedMoment μ m γ u‖ +
        ‖gradReconstructedMoment μ m γ u - u‖ :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Explicit quantitative two-sided bounds on `reducedEntropy` valid for every `w ∈ ℝⁿ` and
`γ > 0`. -/
theorem reducedEntropy_bounds {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {C : ℝ} (hC : ∀ v, ‖m v‖ ≤ C)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    -(1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (μ.real Set.univ))) ≤
        reducedEntropy μ m m₀ γ w ∧
      reducedEntropy μ m m₀ γ w ≤
        -(1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (μ.real Set.univ))) +
          (C / m₀ + ‖w‖) ^ 2 / (2 * γ) := by
  have hm_bdd : Bornology.IsBounded (Set.range m) := isBounded_range_of_norm_le hC
  have hμ_pos : 0 < μ.real Set.univ := measure_real_univ_pos_aux μ
  set β := reducedDualMin μ m m₀ γ w
  have hmin0 : reducedDualObj μ m m₀ γ w β ≤ reducedDualObj μ m m₀ γ w 0 :=
    reducedDualMin_spec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w (mem_univ 0)
  have h0_val : reducedDualObj μ m m₀ γ w 0 =
      1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (μ.real Set.univ)) := by
    rw [reducedDualObj_eq (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w 0]
    simp [integral_const, smul_eq_mul]
  constructor
  · rw [reducedEntropy_def]
    linarith
  · have hint_lb := exp_neg_mul_le_integral_exp_inner_frunc (μ := μ) hm_meas hm_bdd hC β
    have hlog_lb : -(‖β‖ * C) + Real.log (μ.real Set.univ) ≤
        Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ) := by
      have hpos : 0 < Real.exp (-(‖β‖ * C)) * μ.real Set.univ :=
        mul_pos (Real.exp_pos _) hμ_pos
      have hle := Real.log_le_log hpos hint_lb
      rw [Real.log_mul (Real.exp_pos _).ne' hμ_pos.ne', Real.log_exp] at hle
      exact hle
    have hinner_le : ⟪β, w⟫ ≤ ‖β‖ * ‖w‖ := real_inner_le_norm β w
    have hobj_eq := reducedDualObj_eq (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w β
    have hobj_lb :
        1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (μ.real Set.univ)) -
          (C / m₀ + ‖w‖) * ‖β‖ + (γ / 2) * ‖β‖ ^ 2 ≤
          reducedDualObj μ m m₀ γ w β := by
      have hinv_pos : 0 < 1 / m₀ := div_pos one_pos hm₀
      have hmul_log : (1 / m₀) * (-(‖β‖ * C) + Real.log (μ.real Set.univ)) ≤
          (1 / m₀) * Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ) :=
        mul_le_mul_of_nonneg_left hlog_lb hinv_pos.le
      have hring :
          (1 / m₀) * (Real.log m₀ + (-(‖β‖ * C) + Real.log (μ.real Set.univ))) =
            (1 / m₀) * (Real.log m₀ + Real.log (μ.real Set.univ)) - (C / m₀) * ‖β‖ := by ring
      rw [hobj_eq]
      nlinarith
    have hsq_complete :
        -((C / m₀ + ‖w‖) ^ 2 / (2 * γ)) ≤
          -((C / m₀ + ‖w‖) * ‖β‖) + (γ / 2) * ‖β‖ ^ 2 := by
      have hnonneg : 0 ≤ (γ / 2) * (‖β‖ - (C / m₀ + ‖w‖) / γ) ^ 2 := by positivity
      have hid :
          (γ / 2) * (‖β‖ - (C / m₀ + ‖w‖) / γ) ^ 2 =
            -((C / m₀ + ‖w‖) * ‖β‖) + (γ / 2) * ‖β‖ ^ 2 + (C / m₀ + ‖w‖) ^ 2 / (2 * γ) := by
        field_simp [hγ.ne']
        ring
      linarith
    rw [reducedEntropy_def]
    linarith

/-- Global finiteness of `reducedEntropy` at every point `w ∈ ℝⁿ` (including every boundary point
of the unregularized realizable set) for `γ > 0`. -/
theorem reducedEntropy_finite_everywhere {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (reducedDualObj μ m m₀ γ w) Set.univ (reducedDualMin μ m m₀ γ w) ∧
      reducedEntropy μ m m₀ γ w = -reducedDualObj μ m m₀ γ w (reducedDualMin μ m m₀ γ w) ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun β ↦ (reducedDualPotential μ m m₀ γ β : EReal)) w ≠ ⊤ ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun β ↦ (reducedDualPotential μ m m₀ γ β : EReal)) w ≠ ⊥ := by
  have hfc := reducedEntropy_eq_fenchelConjugate (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w
  refine ⟨reducedDualMin_spec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w, rfl, ?_, ?_⟩
  · rw [← hfc]; exact EReal.coe_ne_top _
  · rw [← hfc]; exact EReal.coe_ne_bot _

/-- The reduced realizable set is bounded whenever the moment vector `m` is bounded. -/
theorem isBounded_reducedRealizableSet {μ : Measure V}
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀) :
    Bornology.IsBounded (reducedRealizableSet μ m) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
  obtain ⟨C, hC_ball⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))).mp hm_bdd
  have hC : ∀ v, ‖m v‖ ≤ C := fun v ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC_ball ⟨v, rfl⟩
  refine ⟨max C 0 / m₀, ?_⟩
  intro w hw
  rcases hw with ⟨⟨g, ⟨hg_nn, hg_int, _⟩, hmg⟩, _⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hg_real_int : Integrable g μ := by
    have h0 : Integrable (fun v ↦ g v * m v 0) μ := by
      have hc0 := (headCoordCLM (n := n)).integrable_comp hg_int
      simpa [headCoordCLM_apply] using hc0
    have heq : (fun v ↦ m₀⁻¹ * (g v * m v 0)) = g := by
      ext v; rw [hm₀_eq v]; field_simp [hm₀.ne']
    rw [← heq]
    exact h0.const_mul m₀⁻¹
  have hg_mass : ∫ v, g v ∂μ = 1 / m₀ := by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) hmg
    rw [consVec_zero, momentVec_apply hg_int 0] at h0
    simp_rw [hm₀_eq] at h0
    rw [integral_mul_const] at h0
    exact eq_div_of_mul_eq hm₀.ne' h0
  have hw_eq : w = ∫ v, g v • frunc (m v) ∂μ := by
    have hfr := congrArg frunc hmg
    rw [frunc_consVec, frunc_momentVec hg_int] at hfr
    exact hfr.symm
  have hfr_int : Integrable (fun v ↦ g v • frunc (m v)) μ :=
    (fruncCLM (n := n)).integrable_comp hg_int
  calc ‖w‖
      = ‖∫ v, g v • frunc (m v) ∂μ‖ := by rw [hw_eq]
    _ ≤ ∫ v, ‖g v • frunc (m v)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ v, g v * max C 0 ∂μ := by
        refine integral_mono hfr_int.norm (hg_real_int.mul_const (max C 0)) fun v ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hg_nn v)]
        exact mul_le_mul_of_nonneg_left
          ((norm_frunc_le (m v)).trans ((hC v).trans (le_max_left C 0))) (hg_nn v)
    _ = (∫ v, g v ∂μ) * max C 0 := integral_mul_const _ _
    _ = max C 0 / m₀ := by rw [hg_mass]; ring

/-- For `γ > 0`, `reducedEntropy` maps every bounded subset of `ℝⁿ` to a bounded set of reals. -/
theorem isBounded_image_reducedEntropy {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (reducedEntropy μ m m₀ γ '' s) := by
  obtain ⟨C, hC_ball⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))).mp hm_bdd
  have hC : ∀ v, ‖m v‖ ≤ max C 0 := fun v ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hC_ball ⟨v, rfl⟩ : ‖m v‖ ≤ C).trans
      (le_max_left C 0)
  obtain ⟨R, hR_ball⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mp hs
  set h₀ := -(1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (μ.real Set.univ)))
  set B := |h₀| + (max C 0 / m₀ + max R 0) ^ 2 / (2 * γ)
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  refine ⟨B, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have hwR : ‖w‖ ≤ max R 0 :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR_ball hw : ‖w‖ ≤ R).trans
      (le_max_left R 0)
  have ⟨hlb, hub⟩ := reducedEntropy_bounds (μ := μ) hm_meas hm₀ hm₀_eq hC hγ w
  have hquad_le : (max C 0 / m₀ + ‖w‖) ^ 2 / (2 * γ) ≤
      (max C 0 / m₀ + max R 0) ^ 2 / (2 * γ) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : 0 ≤ max C 0 / m₀ + ‖w‖ := by positivity
    have h2 : max C 0 / m₀ + ‖w‖ ≤ max C 0 / m₀ + max R 0 := by linarith
    exact sq_le_sq' (by linarith) h2
  rw [abs_le]
  have hneg : -|h₀| ≤ h₀ := neg_abs_le h₀
  have hpos : h₀ ≤ |h₀| := le_abs_self h₀
  have hq_nn : 0 ≤ (max C 0 / m₀ + max R 0) ^ 2 / (2 * γ) := by positivity
  constructor <;> linarith

/-- For `γ > 0`, `reducedEntropy` remains uniformly bounded on the boundary
`frontier (reducedRealizableSet μ m)` of the unregularized realizable set. -/
theorem isBounded_image_reducedEntropy_frontier {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) :
    Bornology.IsBounded (reducedEntropy μ m m₀ γ '' frontier (reducedRealizableSet μ m)) := by
  have hbdd_cl : Bornology.IsBounded (closure (reducedRealizableSet μ m)) :=
    (isBounded_reducedRealizableSet hm_bdd hm₀ hm₀_eq).closure
  exact isBounded_image_reducedEntropy (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ
    (hbdd_cl.subset frontier_subset_closure)

end NeuralNetworkClosure

end Papers.arxiv_2404_14312
