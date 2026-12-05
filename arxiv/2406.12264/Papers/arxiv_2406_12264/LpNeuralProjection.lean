module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Zappala, "Projection Methods for
   Operator Learning and Universal Approximation", arXiv:2406.12264 (v5),
   https://arxiv.org/abs/2406.12264. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12264.LpProjection

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Neural Projection Operators and Universal Approximation in `Lᵖ` Spaces

This module completes Section 3 of `arXiv:2406.12264v5` on top of
`Papers.arxiv_2406_12264.LpProjection` and `Papers.arxiv_2406_12264.LeraySchauder`:

1. **Orthogonal polynomial sequences (`lines 337–357`)**:
   defines `IsOrthogonalPolySeq` (with respect to a linear functional `L_fun`) and
   `IsOrthogonalPolySeqWithWeight` (with respect to an `L^q_μ(S)` weight density `ρ`), together
   with their Riesz-representation equivalence `isOrthogonalPolySeq_iff_withWeight_of_riesz`.
2. **Exact & learned polynomial projections and neural projection operators (`Definition 3.1`)**:
   defines `polySpanSubmodule`, the exact finite-rank projection `polyProj` (`polyProjCLM`), the
   sigmoid-weight learned projection `learnedPolyProj` (`learnedPolyProjCLM`), and the structure
   `NeuralProjectionOperator` with evaluation `NeuralProjectionOperator.eval`.
3. **Uniform boundedness criterion (`lines 401–408`)**:
   proves `norm_polyProj_le` and `uniformlyBounded_polyProj_of_summable` bounding `‖P_n(g)‖_p` in
   terms of `∑_{k=0}^n ‖p_k‖_∞ ‖p_k‖_p / |ℒ(p_k²)|`.
4. **Universal approximation theorem (`Theorem 3.2`)**:
   proves `lpNeuralProjectionUniversal_of_uniformContinuousOn` and `lpNeuralProjectionUniversal`
   showing that single-hidden-layer sigmoid `NeuralProjectionOperator`s uniformly approximate any
   continuous (possibly nonlinear) operator `T : L^{p₁}_μ(S) → L^{p₂}_μ(S)` on compact sets.
5. **Hilbert-space `L²([-1, 1]^n)` specialization & concrete witness**:
   specialized to `p₁ = p₂ = 2` on `[-1, 1]^n` via Kowalski's orthogonal polynomial criterion in
   `HilbertProjection`.

## Main declarations

- `Papers.arxiv_2406_12264.IsOrthogonalPolySeq`,
  `Papers.arxiv_2406_12264.IsOrthogonalPolySeqWithWeight`,
  `Papers.arxiv_2406_12264.isOrthogonalPolySeq_iff_withWeight_of_riesz`.
- `Papers.arxiv_2406_12264.polySpanSubmodule`,
  `Papers.arxiv_2406_12264.finiteDimensional_polySpanSubmodule`,
  `Papers.arxiv_2406_12264.polyProj`,
  `Papers.arxiv_2406_12264.polyProjCLM`,
  `Papers.arxiv_2406_12264.polyProj_polyToLp_of_le`,
  `Papers.arxiv_2406_12264.polyProj_eq_self_of_mem_polySpanSubmodule`,
  `Papers.arxiv_2406_12264.learnedPolyProj`,
  `Papers.arxiv_2406_12264.learnedPolyProjCLM`,
  `Papers.arxiv_2406_12264.NeuralProjectionOperator`,
  `Papers.arxiv_2406_12264.NeuralProjectionOperator.eval`.
- `Papers.arxiv_2406_12264.norm_polyProj_le`,
  `Papers.arxiv_2406_12264.uniformlyBounded_polyProj_of_summable`.
- `Papers.arxiv_2406_12264.lpNeuralProjectionUniversal_of_uniformContinuousOn`,
  `Papers.arxiv_2406_12264.lpNeuralProjectionUniversal`.

## Source correspondence

From `Projection_operator_arXiv_v5.tex`
(`arXiv:2406.12264v5`):

- Orthogonal polynomial sequences with respect to `ρ ∈ L^q_μ(S)` and `ℒ` (Section 3, lines
  337–357): `IsOrthogonalPolySeq`, `IsOrthogonalPolySeqWithWeight`,
  `isOrthogonalPolySeq_iff_withWeight_of_riesz`.
- Exact projection `P_n`, learned projection `\hat{P}_n`, and `\label{def:neural_proj}` (Section 3,
  lines 345–365): `polySpanSubmodule`, `polyProj`, `polyProj_polyToLp_of_le`, `learnedPolyProj`,
  `NeuralProjectionOperator`, `NeuralProjectionOperator.eval`.
- `Theorem 3.2` (`\label{thm:linear_universal}`, Section 3,
  lines 370–399): `lpNeuralProjectionUniversal_of_uniformContinuousOn`,
  `lpNeuralProjectionUniversal`.
- Uniform boundedness criterion (Section 3, lines 401–408): `norm_polyProj_le`,
  `uniformlyBounded_polyProj_of_summable`.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory NeuralNetwork

namespace Papers.arxiv_2406_12264

/-! ### 1. Orthogonal Polynomial Sequences -/

section OrthogonalPolynomials

/-- A sequence `pSeq : ℕ → MvPolynomial (Fin d) ℝ` is orthogonal with respect to a linear
functional `L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ` if `L_fun (pSeq i * pSeq j) = 0` for `i ≠ j`
and `L_fun (pSeq k ^ 2) ≠ 0` for all `k` (Section 3, lines 351–357). -/
def IsOrthogonalPolySeq {d : ℕ} (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) : Prop :=
  (∀ i j : ℕ, i ≠ j → L_fun (pSeq i * pSeq j) = 0) ∧ (∀ k : ℕ, L_fun (pSeq k ^ 2) ≠ 0)

theorem isOrthogonalPolySeq_def {d : ℕ} (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) :
    IsOrthogonalPolySeq L_fun pSeq =
      ((∀ i j : ℕ, i ≠ j → L_fun (pSeq i * pSeq j) = 0) ∧ (∀ k : ℕ, L_fun (pSeq k ^ 2) ≠ 0)) := by
  simp [IsOrthogonalPolySeq]

theorem isOrthogonalPolySeq_iff {d : ℕ} (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) :
    IsOrthogonalPolySeq L_fun pSeq ↔
      (∀ i j : ℕ, i ≠ j → L_fun (pSeq i * pSeq j) = 0) ∧ (∀ k : ℕ, L_fun (pSeq k ^ 2) ≠ 0) := by
  simp [IsOrthogonalPolySeq]

/-- A sequence `pSeq : ℕ → MvPolynomial (Fin d) ℝ` is orthogonal with respect to a weight density
`ρ : Lp ℝ q μ` if `∫ x, pSeq i (x) * pSeq j (x) * ρ x ∂μ = 0` for `i ≠ j` and
`∫ x, (pSeq k (x)) ^ 2 * ρ x ∂μ ≠ 0` for all `k` (Section 3, lines 337–343). -/
def IsOrthogonalPolySeqWithWeight {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ≥0∞} {μ : Measure S} (ρ : Lp ℝ q μ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) : Prop :=
  (∀ i j : ℕ, i ≠ j →
      ∫ x : S, MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq i) *
        MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq j) * ρ x ∂μ = 0) ∧
    (∀ k : ℕ,
      ∫ x : S, (MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq k)) ^ 2 * ρ x ∂μ ≠ 0)

theorem isOrthogonalPolySeqWithWeight_def {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ≥0∞} {μ : Measure S} (ρ : Lp ℝ q μ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) :
    IsOrthogonalPolySeqWithWeight ρ pSeq =
      ((∀ i j : ℕ, i ≠ j →
          ∫ x : S, MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq i) *
            MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq j) * ρ x ∂μ = 0) ∧
        (∀ k : ℕ,
          ∫ x : S, (MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq k)) ^ 2 * ρ x ∂μ ≠ 0)) := by
  simp [IsOrthogonalPolySeqWithWeight]

theorem isOrthogonalPolySeqWithWeight_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {q : ℝ≥0∞} {μ : Measure S} (ρ : Lp ℝ q μ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) :
    IsOrthogonalPolySeqWithWeight ρ pSeq ↔
      (∀ i j : ℕ, i ≠ j →
          ∫ x : S, MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq i) *
            MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq j) * ρ x ∂μ = 0) ∧
        (∀ k : ℕ,
          ∫ x : S, (MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq k)) ^ 2 * ρ x ∂μ ≠ 0) := by
  simp [IsOrthogonalPolySeqWithWeight]

/-- When `ρ : Lp ℝ q μ` represents `L_fun` via `L_fun P = ∫ x, ρ x * (polyToLp p μ P) x ∂μ`,
orthogonality with respect to `L_fun` coincides with weighted orthogonality with respect to `ρ`. -/
theorem isOrthogonalPolySeq_iff_withWeight_of_riesz {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace S] {p q : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure S} [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) (ρ : Lp ℝ q μ)
    (hL : ∀ P : MvPolynomial (Fin d) ℝ, L_fun P = ∫ x : S, ρ x * (polyToLp p μ P) x ∂μ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) :
    IsOrthogonalPolySeq L_fun pSeq ↔ IsOrthogonalPolySeqWithWeight ρ pSeq := by
  have heval : ∀ P : MvPolynomial (Fin d) ℝ,
      L_fun P = ∫ x : S, MvPolynomial.eval (fun a ↦ x.1.ofLp a) P * ρ x ∂μ := fun P ↦ by
    rw [hL P]
    refine integral_congr_ae ?_
    filter_upwards [polyToLp_coeFn p μ P] with x hx
    rw [hx, mul_comm]
  simp only [isOrthogonalPolySeq_iff, isOrthogonalPolySeqWithWeight_iff, heval, map_mul, map_pow]

end OrthogonalPolynomials

/-! ### 2. Exact & Learned Polynomial Projections and Neural Projection Operators -/

section PolynomialProjections

variable {d : ℕ}

/-- Finite-dimensional subspace `E_n ≤ Lp ℝ p μ` spanned by `pSeq 0, ..., pSeq n`. -/
noncomputable def polySpanSubmodule {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ]
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) : Submodule ℝ (Lp ℝ p μ) :=
  Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ polyToLp p μ (pSeq k))

theorem polySpanSubmodule_def {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ]
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) :
    polySpanSubmodule p μ pSeq n =
      Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ polyToLp p μ (pSeq k)) := by
  simp [polySpanSubmodule]

theorem polySpanSubmodule_mono {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ]
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) {n m : ℕ} (hnm : n ≤ m) :
    polySpanSubmodule p μ pSeq n ≤ polySpanSubmodule p μ pSeq m := by
  rw [polySpanSubmodule_def, polySpanSubmodule_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨Fin.castLE (Nat.succ_le_succ hnm) k, rfl⟩

theorem finiteDimensional_polySpanSubmodule {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ]
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) :
    FiniteDimensional ℝ (polySpanSubmodule p μ pSeq n) := by
  rw [polySpanSubmodule_def]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem dense_iUnion_polySpanSubmodule_of_span_eq_top {S : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace S] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ)
    (hspan : Submodule.span ℝ (Set.range pSeq) = ⊤) :
    Dense (⋃ n : ℕ, (polySpanSubmodule p μ pSeq n : Set (Lp ℝ p μ))) := by
  have hmem_all : ∀ P : MvPolynomial (Fin d) ℝ,
      ∃ n : ℕ, polyToLp p μ P ∈ polySpanSubmodule p μ pSeq n := by
    intro P
    have hP : P ∈ Submodule.span ℝ (Set.range pSeq) := by rw [hspan]; trivial
    induction hP using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨k, rfl⟩
      exact ⟨k, by rw [polySpanSubmodule_def]; exact Submodule.subset_span ⟨Fin.last k, rfl⟩⟩
    | zero => rw [map_zero]; exact ⟨0, zero_mem _⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨n₁, hn₁⟩; rcases ih₂ with ⟨n₂, hn₂⟩; rw [map_add]
      exact ⟨max n₁ n₂, add_mem
        (polySpanSubmodule_mono p μ pSeq (le_max_left n₁ n₂) hn₁)
        (polySpanSubmodule_mono p μ pSeq (le_max_right n₁ n₂) hn₂)⟩
    | smul c _ _ ih =>
      rcases ih with ⟨n, hn⟩; rw [map_smul]; exact ⟨n, Submodule.smul_mem _ c hn⟩
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨P, hP⟩ := exists_poly_lp_approx hp_top f hε
  obtain ⟨n, hn⟩ := hmem_all P
  refine ⟨polyToLp p μ P, ?_, Set.mem_iUnion.mpr ⟨n, hn⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  exact hP

/-- Exact orthogonal polynomial projection `P_n(f) = ∑_{k=0}^n (ℒ(f p_k) / ℒ(p_k²)) p_k` on
`Lp ℝ p μ` (Section 3, lines 350–357). -/
noncomputable def polyProj {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) (f : Lp ℝ p μ) : Lp ℝ p μ :=
  ∑ k : Fin (n + 1),
    (extendPolyFunctional hp_top μ L_fun hL_bound
        (mulContinuousLp (polyEvalCMap S (pSeq k)) f) /
      L_fun (pSeq k ^ 2)) • polyToLp p μ (pSeq k)

theorem polyProj_def {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) (f : Lp ℝ p μ) :
    polyProj hp_top μ L_fun hL_bound pSeq n f =
      ∑ k : Fin (n + 1),
        (extendPolyFunctional hp_top μ L_fun hL_bound
            (mulContinuousLp (polyEvalCMap S (pSeq k)) f) /
          L_fun (pSeq k ^ 2)) • polyToLp p μ (pSeq k) := by
  simp [polyProj]

theorem polyProj_mem {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) (f : Lp ℝ p μ) :
    polyProj hp_top μ L_fun hL_bound pSeq n f ∈ polySpanSubmodule p μ pSeq n := by
  rw [polyProj_def, polySpanSubmodule_def]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Continuous linear operator realization `P_n : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` of `polyProj`. -/
noncomputable def polyProjCLM {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) : Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  ∑ k : Fin (n + 1),
    ((L_fun (pSeq k ^ 2))⁻¹ •
      ((extendPolyFunctional hp_top μ L_fun hL_bound).comp
        (mulContinuousLpCLM (polyEvalCMap S (pSeq k))))).smulRight (polyToLp p μ (pSeq k))

@[simp, grind =]
theorem polyProjCLM_apply {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) (f : Lp ℝ p μ) :
    polyProjCLM hp_top μ L_fun hL_bound pSeq n f =
      polyProj hp_top μ L_fun hL_bound pSeq n f := by
  simp only [polyProjCLM, polyProj_def, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, mulContinuousLpCLM_apply, smul_eq_mul, inv_mul_eq_div]

theorem polyProj_polyToLp_of_le {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖)
    {pSeq : ℕ → MvPolynomial (Fin d) ℝ} (horth : IsOrthogonalPolySeq L_fun pSeq)
    {n j : ℕ} (hj : j ≤ n) :
    polyProj hp_top μ L_fun hL_bound pSeq n (polyToLp p μ (pSeq j)) = polyToLp p μ (pSeq j) := by
  rw [polyProj_def]
  have hterm : ∀ k : Fin (n + 1),
      extendPolyFunctional hp_top μ L_fun hL_bound
          (mulContinuousLp (polyEvalCMap S (pSeq k)) (polyToLp p μ (pSeq j))) =
        L_fun (pSeq k * pSeq j) := fun k ↦ by
    have hmul : mulContinuousLp (polyEvalCMap S (pSeq k)) (polyToLp p μ (pSeq j)) =
        polyToLp p μ (pSeq k * pSeq j) := by
      rw [polyToLp_apply, mulContinuousLp_toLp, ← map_mul, polyToLp_apply]
    rw [hmul, extendPolyFunctional_polyToLp]
  let j₀ : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  rw [Finset.sum_eq_single j₀]
  · rw [hterm j₀]; dsimp only [j₀]; rw [← sq, div_self (horth.2 j), one_smul]
  · intro k _ hkj
    rw [hterm k]
    simp only [horth.1 k j (fun h ↦ hkj (Fin.ext h)), zero_div, zero_smul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j₀))

theorem polyProj_eq_self_of_mem_polySpanSubmodule {S : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace S] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖)
    {pSeq : ℕ → MvPolynomial (Fin d) ℝ} (horth : IsOrthogonalPolySeq L_fun pSeq)
    (n : ℕ) {g : Lp ℝ p μ} (hg : g ∈ polySpanSubmodule p μ pSeq n) :
    polyProj hp_top μ L_fun hL_bound pSeq n g = g := by
  rw [polySpanSubmodule_def] at hg
  induction hg using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨k, rfl⟩
    exact polyProj_polyToLp_of_le hp_top μ L_fun hL_bound horth (Nat.le_of_lt_succ k.2)
  | zero => rw [← polyProjCLM_apply, map_zero]
  | add u v _ _ ihu ihv =>
    rw [← polyProjCLM_apply, map_add, polyProjCLM_apply, polyProjCLM_apply, ihu, ihv]
  | smul c u _ ihu => rw [← polyProjCLM_apply, map_smul, polyProjCLM_apply, ihu]

/-- Learned linear polynomial projection
`\hat{P}_n(f) = ∑_{k=0}^n (∫ f p_k \hat{ρ} dμ / ℒ(p_k²)) p_k` parameterized by a scalar neural
network weight `ρ_net` (Section 3, line 384). -/
noncomputable def learnedPolyProj {S : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace S] (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ)
    (ρ_net : ANN) (hin : ρ_net.inDim = d) (hout : ρ_net.outDim = 1)
    (f : Lp ℝ p μ) : Lp ℝ p μ :=
  ∑ k : Fin (n + 1),
    ((∫ x : S, (f : S → ℝ) x * MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq k) *
        ρ_net.realizeEuclidScalar Real.sigmoid hin hout x.1 ∂μ) /
      L_fun (pSeq k ^ 2)) • polyToLp p μ (pSeq k)

theorem learnedPolyProj_def {S : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace S] (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ)
    (ρ_net : ANN) (hin : ρ_net.inDim = d) (hout : ρ_net.outDim = 1)
    (f : Lp ℝ p μ) :
    learnedPolyProj p μ L_fun pSeq n ρ_net hin hout f =
      ∑ k : Fin (n + 1),
        ((∫ x : S, (f : S → ℝ) x * MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq k) *
            ρ_net.realizeEuclidScalar Real.sigmoid hin hout x.1 ∂μ) /
          L_fun (pSeq k ^ 2)) • polyToLp p μ (pSeq k) := by
  simp [learnedPolyProj]

theorem learnedPolyProj_mem {S : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace S] (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ)
    (ρ_net : ANN) (hin : ρ_net.inDim = d) (hout : ρ_net.outDim = 1)
    (f : Lp ℝ p μ) :
    learnedPolyProj p μ L_fun pSeq n ρ_net hin hout f ∈ polySpanSubmodule p μ pSeq n := by
  rw [learnedPolyProj_def, polySpanSubmodule_def]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private noncomputable def annScalarCMap {S : Set (EuclideanSpace ℝ (Fin d))}
    (ρ_net : ANN) (hin : ρ_net.inDim = d) (hout : ρ_net.outDim = 1) : C(S, ℝ) :=
  ⟨fun x : S ↦ ρ_net.realizeEuclidScalar Real.sigmoid hin hout x.1,
    ((ρ_net.contDiff_realizeEuclidScalar_sigmoid (k := 0) hin hout).continuous).comp
      continuous_subtype_val⟩

/-- Continuous linear operator realization `\hat{P}_n : Lp ℝ p μ →L[ℝ] Lp ℝ p μ` of
`learnedPolyProj`. -/
noncomputable def learnedPolyProjCLM {S : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace S] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ)
    (ρ_net : ANN) (hin : ρ_net.inDim = d) (hout : ρ_net.outDim = 1) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p μ :=
  let _ := hpq
  let h : Lp ℝ q μ := ContinuousMap.toLp q μ ℝ (annScalarCMap ρ_net hin hout)
  ∑ k : Fin (n + 1),
    ((L_fun (pSeq k ^ 2))⁻¹ •
      ((Lp.toDual ℝ μ q p h).comp
        (mulContinuousLpCLM (polyEvalCMap S (pSeq k))))).smulRight (polyToLp p μ (pSeq k))

@[simp, grind =]
theorem learnedPolyProjCLM_apply {S : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace S] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ)
    (ρ_net : ANN) (hin : ρ_net.inDim = d) (hout : ρ_net.outDim = 1)
    (f : Lp ℝ p μ) :
    learnedPolyProjCLM hpq μ L_fun pSeq n ρ_net hin hout f =
      learnedPolyProj p μ L_fun pSeq n ρ_net hin hout f := by
  let h : Lp ℝ q μ := ContinuousMap.toLp q μ ℝ (annScalarCMap ρ_net hin hout)
  simp only [learnedPolyProjCLM, learnedPolyProj_def, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.comp_apply, mulContinuousLpCLM_apply, smul_eq_mul, inv_mul_eq_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  rw [← integral_mul_continuous_eq_toDual (hpq := hpq) f (polyEvalCMap S (pSeq k)) h]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := q) (μ := μ) (𝕜 := ℝ)
    (annScalarCMap ρ_net hin hout)] with x hx
  rw [hx, polyEvalCMap_apply]
  rfl

/-- **Neural Projection Operator (`Definition 3.1`)**: bundles the
finite-dimensional projected operator network `fNet : ℝ^n → ℝ^m`, the learnable weight networks
`ρNet₁ : ℝ^{d₁} → ℝ` and `ρNet₂ : ℝ^{d₂} → ℝ`, and the orthogonal polynomial families
`{pSeq₁ k}_{k=0}^{r₁}` and `{pSeq₂ k}_{k=0}^{r₂}` with respect to `L₁` and `L₂`. -/
structure NeuralProjectionOperator (d₁ d₂ : ℕ) where
  /-- Dimension of the projected source subspace `span{pSeq₁ 0, ..., pSeq₁ r₁}`. -/
  n : ℕ
  /-- Dimension of the projected target subspace `span{pSeq₂ 0, ..., pSeq₂ r₂}`. -/
  m : ℕ
  /-- Source polynomial truncation degree `r₁`. -/
  r₁ : ℕ
  /-- Target polynomial truncation degree `r₂`. -/
  r₂ : ℕ
  /-- Finite-dimensional neural network `fNet : ℝ^n → ℝ^m`. -/
  fNet : ANN
  /-- Input dimension compatibility `fNet.inDim = n`. -/
  fNet_inDim : fNet.inDim = n
  /-- Output dimension compatibility `fNet.outDim = m`. -/
  fNet_outDim : fNet.outDim = m
  /-- Learned source weight neural network `ρNet₁ : ℝ^{d₁} → ℝ`. -/
  ρNet₁ : ANN
  /-- Input dimension compatibility `ρNet₁.inDim = d₁`. -/
  ρNet₁_inDim : ρNet₁.inDim = d₁
  /-- Scalar output dimension `ρNet₁.outDim = 1`. -/
  ρNet₁_outDim : ρNet₁.outDim = 1
  /-- Learned target weight neural network `ρNet₂ : ℝ^{d₂} → ℝ`. -/
  ρNet₂ : ANN
  /-- Input dimension compatibility `ρNet₂.inDim = d₂`. -/
  ρNet₂_inDim : ρNet₂.inDim = d₂
  /-- Scalar output dimension `ρNet₂.outDim = 1`. -/
  ρNet₂_outDim : ρNet₂.outDim = 1
  /-- Source orthogonal polynomial sequence `{pSeq₁ k}`. -/
  pSeq₁ : ℕ → MvPolynomial (Fin d₁) ℝ
  /-- Target orthogonal polynomial sequence `{pSeq₂ k}`. -/
  pSeq₂ : ℕ → MvPolynomial (Fin d₂) ℝ
  /-- Source polynomial linear functional `L₁`. -/
  L₁ : MvPolynomial (Fin d₁) ℝ →ₗ[ℝ] ℝ
  /-- Target polynomial linear functional `L₂`. -/
  L₂ : MvPolynomial (Fin d₂) ℝ →ₗ[ℝ] ℝ

/-- Operator evaluation `φ₂⁻¹ ∘ fNet ∘ φ₁ ∘ \hat{P}_{r₁}` of a `NeuralProjectionOperator`
(`Theorem 3.2`). -/
noncomputable def NeuralProjectionOperator.eval {d₁ d₂ : ℕ}
    (op : NeuralProjectionOperator d₁ d₂)
    {S₁ : Set (EuclideanSpace ℝ (Fin d₁))} [CompactSpace S₁]
    {p₁ : ℝ≥0∞} [Fact (1 ≤ p₁)] {μ₁ : Measure S₁} [IsFiniteMeasure μ₁]
    {S₂ : Set (EuclideanSpace ℝ (Fin d₂))} [CompactSpace S₂]
    {p₂ : ℝ≥0∞} [Fact (1 ≤ p₂)] {μ₂ : Measure S₂} [IsFiniteMeasure μ₂]
    (φ₁ : polySpanSubmodule p₁ μ₁ op.pSeq₁ op.r₁ ≃L[ℝ] EuclideanSpace ℝ (Fin op.n))
    (φ₂ : polySpanSubmodule p₂ μ₂ op.pSeq₂ op.r₂ ≃L[ℝ] EuclideanSpace ℝ (Fin op.m))
    (f : Lp ℝ p₁ μ₁) : Lp ℝ p₂ μ₂ :=
  (φ₂.symm
    (realizeEuclid op.fNet Real.sigmoid op.fNet_inDim op.fNet_outDim
      (φ₁ ⟨learnedPolyProj p₁ μ₁ op.L₁ op.pSeq₁ op.r₁ op.ρNet₁ op.ρNet₁_inDim op.ρNet₁_outDim f,
        learnedPolyProj_mem p₁ μ₁ op.L₁ op.pSeq₁ op.r₁
          op.ρNet₁ op.ρNet₁_inDim op.ρNet₁_outDim f⟩)) :
    Lp ℝ p₂ μ₂)

/-- Learned codomain projection `\hat{P}_{r₂}` associated with `op.ρNet₂`, `op.pSeq₂`,
`op.L₂`. -/
noncomputable def NeuralProjectionOperator.codomainProj {d₁ d₂ : ℕ}
    (op : NeuralProjectionOperator d₁ d₂)
    {S₂ : Set (EuclideanSpace ℝ (Fin d₂))} [CompactSpace S₂]
    (p₂ : ℝ≥0∞) [Fact (1 ≤ p₂)] (μ₂ : Measure S₂) [IsFiniteMeasure μ₂]
    (y : Lp ℝ p₂ μ₂) : Lp ℝ p₂ μ₂ :=
  learnedPolyProj p₂ μ₂ op.L₂ op.pSeq₂ op.r₂ op.ρNet₂ op.ρNet₂_inDim op.ρNet₂_outDim y

end PolynomialProjections

/-! ### 3. Uniform Boundedness Criterion -/

section UniformBoundedness

variable {d : ℕ}

/-- Explicit operator bound on `‖P_n(g)‖_p` in terms of the Riesz weight density `ρ : Lp ℝ q μ` and
the polynomial norms `‖p_k‖_∞`, `‖p_k‖_p` (Section 3, lines 401–407). -/
theorem norm_polyProj_le {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ)
    (ρ : Lp ℝ q μ)
    (hρ : ∀ f : Lp ℝ p μ,
      extendPolyFunctional hp_top μ L_fun hL_bound f = ∫ x : S, ρ x * f x ∂μ)
    (g : Lp ℝ p μ) :
    ‖polyProj hp_top μ L_fun hL_bound pSeq n g‖ ≤
      ‖g‖ * ‖ρ‖ *
        ∑ k : Fin (n + 1),
          ‖polyEvalCMap S (pSeq k)‖ * ‖polyToLp p μ (pSeq k)‖ / |L_fun (pSeq k ^ 2)| := by
  rw [polyProj_def]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div]
  have hint :
      extendPolyFunctional hp_top μ L_fun hL_bound
          (mulContinuousLp (polyEvalCMap S (pSeq k)) g) =
        ∫ x : S, (g : S → ℝ) x * polyEvalCMap S (pSeq k) x * ρ x ∂μ := by
    rw [hρ]
    refine integral_congr_ae ?_
    filter_upwards [mulContinuousLp_coeFn (polyEvalCMap S (pSeq k)) g] with x hx
    rw [hx]; ring
  rw [hint]
  have habs := abs_integral_mul_continuous_le (hpq := hpq) g (polyEvalCMap S (pSeq k)) ρ
  calc
    |∫ x : S, (g : S → ℝ) x * polyEvalCMap S (pSeq k) x * ρ x ∂μ| / |L_fun (pSeq k ^ 2)| *
        ‖polyToLp p μ (pSeq k)‖
      ≤ (‖g‖ * ‖ρ‖ * ‖polyEvalCMap S (pSeq k)‖) / |L_fun (pSeq k ^ 2)| *
          ‖polyToLp p μ (pSeq k)‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs (abs_nonneg _)) (norm_nonneg _)
    _ = ‖g‖ * ‖ρ‖ *
          (‖polyEvalCMap S (pSeq k)‖ * ‖polyToLp p μ (pSeq k)‖ / |L_fun (pSeq k ^ 2)|) := by
        ring

/-- Summability of `‖p_k‖_∞ ‖p_k‖_p / |ℒ(p_k²)|` implies uniform boundedness of `P_n` in `n`
(Section 3, lines 401–408). -/
theorem uniformlyBounded_polyProj_of_summable {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ)
    (hsum : Summable fun k : ℕ ↦
      ‖polyEvalCMap S (pSeq k)‖ * ‖polyToLp p μ (pSeq k)‖ / |L_fun (pSeq k ^ 2)|) :
    ∃ C > 0, ∀ n : ℕ, ‖polyProjCLM hp_top μ L_fun hL_bound pSeq n‖ ≤ C := by
  have hpq : p.HolderConjugate (ENNReal.conjExponent p) :=
    ENNReal.HolderConjugate.conjExponent hp.1
  have : Fact (1 ≤ ENNReal.conjExponent p) := ⟨hpq.symm.one_le⟩
  obtain ⟨ρ, hρ, _⟩ := exists_riesz_density_of_polyFunctional (hpq := hpq) hp_top μ L_fun hL_bound
  let a : ℕ → ℝ := fun k ↦
    ‖polyEvalCMap S (pSeq k)‖ * ‖polyToLp p μ (pSeq k)‖ / |L_fun (pSeq k ^ 2)|
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ by dsimp [a]; positivity
  let B : ℝ := ∑' k : ℕ, a k
  let C : ℝ := ‖ρ‖ * B + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n ↦ ContinuousLinearMap.opNorm_le_bound _ hC_pos.le fun g ↦ ?_⟩
  rw [polyProjCLM_apply]
  have hsum_le : (∑ k : Fin (n + 1), a k) ≤ B := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hsum.sum_le_tsum (Finset.range (n + 1)) fun k _ ↦ ha_nonneg k
  calc
    ‖polyProj hp_top μ L_fun hL_bound pSeq n g‖
      ≤ ‖g‖ * ‖ρ‖ * ∑ k : Fin (n + 1), a k :=
        norm_polyProj_le hpq hp_top μ L_fun hL_bound pSeq n ρ hρ g
    _ ≤ ‖g‖ * ‖ρ‖ * B :=
        mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (norm_nonneg g) (norm_nonneg ρ))
    _ ≤ (‖ρ‖ * B + 1) * ‖g‖ := by nlinarith [norm_nonneg g]

end UniformBoundedness

/-! ### 4. Universal Approximation Theorem (`Theorem 3.2`) -/

section UniversalApproximation

private lemma hq_ne_top_of_one_lt {p q : ℝ≥0∞} (hp1 : 1 < p) (hpq : p.HolderConjugate q) :
    q ≠ ∞ := by
  intro hq; subst hq
  have h1 := hpq.inv_add_inv_eq_one
  simp only [ENNReal.inv_top, add_zero] at h1
  exact hp1.ne' (ENNReal.inv_eq_one.mp h1)

private lemma continuous_mvPolynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun a ↦ x.ofLp a) P := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun a ↦ x.ofLp a) P) =
      (polyEvalCMap Set.univ P) ∘ (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin d))).symm := by
    ext x
    simp [polyEvalCMap_apply]
  rw [heq]
  exact (polyEvalCMap Set.univ P).continuous.comp
    (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin d))).symm.continuous

private lemma exists_learnedPolyProj_approx_compact {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p q : ℝ≥0∞} (hp1 : 1 < p) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hL_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖)
    {pSeq : ℕ → MvPolynomial (Fin d) ℝ} (horth : IsOrthogonalPolySeq L_fun pSeq)
    (hdense : Dense (⋃ n : ℕ, (polySpanSubmodule p μ pSeq n : Set (Lp ℝ p μ))))
    (hunif : ∃ C > 0, ∀ n : ℕ, ‖polyProjCLM hp_top μ L_fun hL_bound pSeq n‖ ≤ C)
    {K : Set (Lp ℝ p μ)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℕ) (ρ_net : ANN) (hin : ρ_net.inDim = d) (hout : ρ_net.outDim = 1),
      ρ_net.hiddenLength = 1 ∧
      ∀ f ∈ K, ‖learnedPolyProj p μ L_fun pSeq r ρ_net hin hout f - f‖ < δ := by
  have hq_top : q ≠ ∞ := hq_ne_top_of_one_lt hp1 hpq
  obtain ⟨C_proj, hC_pos, hC_unif⟩ := hunif
  let ε' : ℝ := (δ / 3) / (C_proj + 1)
  have hε'_pos : 0 < ε' := div_pos (by positivity) (by linarith)
  let E_inf : Set (Lp ℝ p μ) := ⋃ n : ℕ, (polySpanSubmodule p μ pSeq n : Set (Lp ℝ p μ))
  obtain ⟨t, hcov_t⟩ := hK.elim_finite_subcover
    (fun y : E_inf ↦ Metric.ball (y : Lp ℝ p μ) (ε' / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ by
      obtain ⟨y, hyx, hyE⟩ := Metric.dense_iff.mp hdense x (ε' / 2) (half_pos hε'_pos)
      exact Set.mem_iUnion.mpr ⟨⟨y, hyE⟩, Metric.mem_ball.mpr (by simpa [dist_comm] using hyx)⟩
  classical
  let r : ℕ := t.sup fun y : E_inf ↦ Classical.choose (Set.mem_iUnion.mp y.2)
  have ht_sub : ∀ y ∈ t, (y : Lp ℝ p μ) ∈ polySpanSubmodule p μ pSeq r := fun y hy ↦
    polySpanSubmodule_mono p μ pSeq (Finset.le_sup hy)
      (Classical.choose_spec (Set.mem_iUnion.mp y.2))
  obtain ⟨M₀, hM₀⟩ := hK.isBounded.subset_closedBall (0 : Lp ℝ p μ)
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hM_bound : ∀ f ∈ K, ‖f‖ ≤ M := fun f hf ↦ by
    have h1 : ‖f‖ ≤ M₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hM₀ hf
    exact h1.trans ((le_max_left M₀ 0).trans (le_add_of_nonneg_right zero_le_one))
  let N : ℝ := ∑ k : Fin (r + 1),
    ‖polyEvalCMap S (pSeq k)‖ * ‖polyToLp p μ (pSeq k)‖ / |L_fun (pSeq k ^ 2)|
  have hN_nonneg : 0 ≤ N := Finset.sum_nonneg fun _ _ ↦ by positivity
  obtain ⟨ρ, hρ, _⟩ := exists_riesz_density_of_polyFunctional (hpq := hpq) hp_top μ L_fun hL_bound
  let η : ℝ := (δ / 3) / (M * (N + 1))
  have hη_pos : 0 < η := div_pos (by positivity) (by positivity)
  obtain ⟨ζ, hζ⟩ := exists_poly_lp_approx hq_top ρ (half_pos hη_pos)
  let C_meas : ℝ := (measureUnivNNReal μ ^ q.toReal⁻¹ : ℝ) + 1
  have hC_meas_pos : 0 < C_meas := by positivity
  obtain ⟨_, W₁, b₁, w₂, b₂, hNN⟩ :=
    exists_singleHiddenLayer_sigmoid_approx_compact (isCompact_iff_compactSpace.mpr ‹_›)
      (continuous_mvPolynomial_eval ζ).continuousOn (div_pos (half_pos hη_pos) hC_meas_pos)
  let ρ_net : ANN := ANN.singleHiddenLayer W₁ b₁ w₂ b₂
  let hin : ρ_net.inDim = d := ANN.inDim_singleHiddenLayer W₁ b₁ w₂ b₂
  let hout : ρ_net.outDim = 1 := ANN.outDim_singleHiddenLayer W₁ b₁ w₂ b₂
  refine ⟨r, ρ_net, hin, hout, ANN.hiddenLength_singleHiddenLayer W₁ b₁ w₂ b₂, fun f hf ↦ ?_⟩
  let ρ_hat : Lp ℝ q μ := ContinuousMap.toLp q μ ℝ (annScalarCMap ρ_net hin hout)
  have hρ_hat_ζ : ‖ρ_hat - polyToLp q μ ζ‖ < η / 2 := by
    let g_diff : C(S, ℝ) := annScalarCMap ρ_net hin hout - polyEvalCMap S ζ
    have heq_lp : ρ_hat - polyToLp q μ ζ = ContinuousMap.toLp q μ ℝ g_diff := by
      dsimp [ρ_hat, g_diff]; rw [polyToLp_apply, ← map_sub]
    rw [heq_lp]
    have hg_norm : ‖g_diff‖ ≤ (η / 2) / C_meas := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
      rw [Real.norm_eq_abs]
      dsimp [g_diff, annScalarCMap]
      rw [polyEvalCMap_apply]
      exact (hNN x.1 x.2).le
    calc
      ‖ContinuousMap.toLp q μ ℝ g_diff‖
        ≤ ‖(ContinuousMap.toLp q μ ℝ : C(S, ℝ) →L[ℝ] Lp ℝ q μ)‖ * ‖g_diff‖ :=
          (ContinuousMap.toLp q μ ℝ).le_opNorm g_diff
      _ ≤ (measureUnivNNReal μ ^ q.toReal⁻¹ : ℝ) * ((η / 2) / C_meas) :=
        mul_le_mul (ContinuousMap.toLp_norm_le μ) hg_norm (norm_nonneg g_diff) (by positivity)
      _ < C_meas * ((η / 2) / C_meas) :=
        mul_lt_mul_of_pos_right (by dsimp [C_meas]; linarith)
          (div_pos (half_pos hη_pos) hC_meas_pos)
      _ = η / 2 := mul_div_cancel₀ (η / 2) hC_meas_pos.ne'
  have hρ_hat_ρ : ‖ρ_hat - ρ‖ < η :=
    (norm_sub_le_norm_sub_add_norm_sub _ (polyToLp q μ ζ) _).trans_lt
      (by rw [norm_sub_rev (polyToLp q μ ζ) ρ]; linarith [add_halves η])
  rcases Set.mem_iUnion₂.mp (hcov_t hf) with ⟨y, hy_t, hfy⟩
  have hfy_lt : ‖f - (y : Lp ℝ p μ)‖ < ε' := by
    have h1 : ‖f - (y : Lp ℝ p μ)‖ < ε' / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hfy
    linarith
  have hy_fix : polyProj hp_top μ L_fun hL_bound pSeq r (y : Lp ℝ p μ) = (y : Lp ℝ p μ) :=
    polyProj_eq_self_of_mem_polySpanSubmodule hp_top μ L_fun hL_bound horth r (ht_sub y hy_t)
  have hterm1 : ‖learnedPolyProj p μ L_fun pSeq r ρ_net hin hout f -
      polyProj hp_top μ L_fun hL_bound pSeq r f‖ < δ / 3 := by
    rw [learnedPolyProj_def, polyProj_def, ← Finset.sum_sub_distrib]
    have hsum_le :
        ‖∑ k : Fin (r + 1),
            (((∫ x : S, (f : S → ℝ) x * MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq k) *
                  ρ_net.realizeEuclidScalar Real.sigmoid hin hout x.1 ∂μ) /
                L_fun (pSeq k ^ 2)) • polyToLp p μ (pSeq k) -
              (extendPolyFunctional hp_top μ L_fun hL_bound
                  (mulContinuousLp (polyEvalCMap S (pSeq k)) f) /
                L_fun (pSeq k ^ 2)) • polyToLp p μ (pSeq k))‖ ≤
          ‖f‖ * ‖ρ_hat - ρ‖ * N := by
      refine (norm_sum_le _ _).trans ?_
      dsimp [N]; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_div, abs_div]
      have hdiff_int :
          (∫ x : S, (f : S → ℝ) x * MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq k) *
              ρ_net.realizeEuclidScalar Real.sigmoid hin hout x.1 ∂μ) -
            extendPolyFunctional hp_top μ L_fun hL_bound
              (mulContinuousLp (polyEvalCMap S (pSeq k)) f) =
            ∫ x : S, (f : S → ℝ) x * polyEvalCMap S (pSeq k) x *
              ((ρ_hat - ρ : Lp ℝ q μ) : S → ℝ) x ∂μ := by
        have h1 :
            (∫ x : S, (f : S → ℝ) x * MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq k) *
                ρ_net.realizeEuclidScalar Real.sigmoid hin hout x.1 ∂μ) =
              ∫ x : S, (f : S → ℝ) x * polyEvalCMap S (pSeq k) x * (ρ_hat : S → ℝ) x ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ContinuousMap.coeFn_toLp (p := q) (μ := μ) (𝕜 := ℝ)
            (annScalarCMap ρ_net hin hout)] with x hx
          rw [hx, polyEvalCMap_apply]; rfl
        have h2 :
            extendPolyFunctional hp_top μ L_fun hL_bound
                (mulContinuousLp (polyEvalCMap S (pSeq k)) f) =
              ∫ x : S, (f : S → ℝ) x * polyEvalCMap S (pSeq k) x * (ρ : S → ℝ) x ∂μ := by
          rw [hρ]
          refine integral_congr_ae ?_
          filter_upwards [mulContinuousLp_coeFn (polyEvalCMap S (pSeq k)) f] with x hx
          rw [hx]; ring
        rw [h1, h2, ← integral_sub]
        · refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub ρ_hat ρ] with x hx
          rw [hx, Pi.sub_apply]; ring
        · exact ((Lp.memLp (mulContinuousLp (polyEvalCMap S (pSeq k)) f)).integrable_mul
            (Lp.memLp ρ_hat)).congr (by
              filter_upwards [mulContinuousLp_coeFn (polyEvalCMap S (pSeq k)) f] with x hx
              simp only [Pi.mul_apply, hx, polyEvalCMap_apply]; ring)
        · exact ((Lp.memLp (mulContinuousLp (polyEvalCMap S (pSeq k)) f)).integrable_mul
            (Lp.memLp ρ)).congr (by
              filter_upwards [mulContinuousLp_coeFn (polyEvalCMap S (pSeq k)) f] with x hx
              simp only [Pi.mul_apply, hx, polyEvalCMap_apply]; ring)
      change |((∫ x : S, (f : S → ℝ) x * MvPolynomial.eval (fun a ↦ x.1.ofLp a) (pSeq k) *
          ρ_net.realizeEuclidScalar Real.sigmoid hin hout x.1 ∂μ) -
        extendPolyFunctional hp_top μ L_fun hL_bound
          (mulContinuousLp (polyEvalCMap S (pSeq k)) f))| /
        |L_fun (pSeq k ^ 2)| * ‖polyToLp p μ (pSeq k)‖ ≤ _
      rw [hdiff_int]
      have habs := abs_integral_mul_continuous_le (hpq := hpq) f (polyEvalCMap S (pSeq k))
        (ρ_hat - ρ)
      calc
        |∫ x : S, (f : S → ℝ) x * polyEvalCMap S (pSeq k) x *
              ((ρ_hat - ρ : Lp ℝ q μ) : S → ℝ) x ∂μ| /
            |L_fun (pSeq k ^ 2)| * ‖polyToLp p μ (pSeq k)‖
          ≤ (‖f‖ * ‖ρ_hat - ρ‖ * ‖polyEvalCMap S (pSeq k)‖) / |L_fun (pSeq k ^ 2)| *
              ‖polyToLp p μ (pSeq k)‖ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs (abs_nonneg _))
              (norm_nonneg _)
        _ = ‖f‖ * ‖ρ_hat - ρ‖ *
              (‖polyEvalCMap S (pSeq k)‖ * ‖polyToLp p μ (pSeq k)‖ / |L_fun (pSeq k ^ 2)|) := by
            ring
    calc
      ‖∑ k : Fin (r + 1), _‖ ≤ ‖f‖ * ‖ρ_hat - ρ‖ * N := hsum_le
      _ ≤ M * ‖ρ_hat - ρ‖ * (N + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hM_bound f hf) (norm_nonneg _))
          (by linarith) hN_nonneg (by positivity)
      _ < M * η * (N + 1) := by
        have hM1 : 0 < M * (N + 1) := by positivity
        nlinarith
      _ = δ / 3 := by dsimp [η]; field_simp [hM_pos.ne', (show N + 1 ≠ 0 by linarith)]
  have hterm2 : ‖polyProj hp_top μ L_fun hL_bound pSeq r f -
      polyProj hp_top μ L_fun hL_bound pSeq r (y : Lp ℝ p μ)‖ < δ / 3 := by
    rw [← polyProjCLM_apply, ← polyProjCLM_apply, ← map_sub]
    calc
      ‖polyProjCLM hp_top μ L_fun hL_bound pSeq r (f - (y : Lp ℝ p μ))‖
        ≤ ‖polyProjCLM hp_top μ L_fun hL_bound pSeq r‖ * ‖f - (y : Lp ℝ p μ)‖ :=
          (polyProjCLM hp_top μ L_fun hL_bound pSeq r).le_opNorm (f - (y : Lp ℝ p μ))
      _ ≤ C_proj * ‖f - (y : Lp ℝ p μ)‖ :=
          mul_le_mul_of_nonneg_right (hC_unif r) (norm_nonneg _)
      _ < (C_proj + 1) * ε' := by nlinarith
      _ = δ / 3 := mul_div_cancel₀ (δ / 3) (by linarith)
  have hterm3 : ‖(y : Lp ℝ p μ) - f‖ < δ / 3 := by
    rw [norm_sub_rev]
    calc
      ‖f - (y : Lp ℝ p μ)‖ < ε' := hfy_lt
      _ < (C_proj + 1) * ε' := lt_mul_of_one_lt_left hε'_pos (by linarith)
      _ = δ / 3 := mul_div_cancel₀ (δ / 3) (by linarith)
  have h1 := norm_sub_le_norm_sub_add_norm_sub
    (learnedPolyProj p μ L_fun pSeq r ρ_net hin hout f)
    (polyProj hp_top μ L_fun hL_bound pSeq r f) f
  have h2 := norm_sub_le_norm_sub_add_norm_sub
    (polyProj hp_top μ L_fun hL_bound pSeq r f) (y : Lp ℝ p μ) f
  rw [hy_fix] at hterm2
  linarith

private lemma nonempty_cle_euclideanSpace_of_finrank_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (V : Submodule ℝ E)
    [FiniteDimensional ℝ V] {k : ℕ} (hk : Module.finrank ℝ V = k) :
    Nonempty (V ≃L[ℝ] EuclideanSpace ℝ (Fin k)) :=
  ⟨(LinearEquiv.ofFinrankEq V (EuclideanSpace ℝ (Fin k))
    (by rw [hk, finrank_euclideanSpace_fin])).toContinuousLinearEquiv⟩

/-- **Neural Projection Universal Approximation under Neighborhood Uniform Continuity**
(Section 3, lines 384–398): if `T : Lp ℝ p₁ μ → Lp ℝ p₂ μ` (`1 < p₁, p₂ < ∞`) is continuous and
uniformly continuous on an open neighborhood `U` of compact `X`, then for any `ε > 0` there
exists a single-hidden-layer `Real.sigmoid` `NeuralProjectionOperator` uniformly approximating `T`
within `ε` on `X`. -/
theorem lpNeuralProjectionUniversal_of_uniformContinuousOn {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p₁ q₁ p₂ q₂ : ℝ≥0∞} (hp₁_gt : 1 < p₁) [Fact (1 ≤ p₁)] [Fact (1 ≤ q₁)]
    (hpq₁ : p₁.HolderConjugate q₁) (hp₁_top : p₁ ≠ ∞)
    (hp₂_gt : 1 < p₂) [Fact (1 ≤ p₂)] [Fact (1 ≤ q₂)]
    (hpq₂ : p₂.HolderConjugate q₂) (hp₂_top : p₂ ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {L₁ : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ}
    (hL₁_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L₁ P| ≤ C * ‖polyToLp p₁ μ P‖)
    {pSeq₁ : ℕ → MvPolynomial (Fin d) ℝ} (horth₁ : IsOrthogonalPolySeq L₁ pSeq₁)
    (hdense₁ : Dense (⋃ n : ℕ, (polySpanSubmodule p₁ μ pSeq₁ n : Set (Lp ℝ p₁ μ))))
    (hunif₁ : ∃ C > 0, ∀ n : ℕ, ‖polyProjCLM hp₁_top μ L₁ hL₁_bound pSeq₁ n‖ ≤ C)
    {L₂ : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ}
    (hL₂_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L₂ P| ≤ C * ‖polyToLp p₂ μ P‖)
    {pSeq₂ : ℕ → MvPolynomial (Fin d) ℝ} (horth₂ : IsOrthogonalPolySeq L₂ pSeq₂)
    (hdense₂ : Dense (⋃ m : ℕ, (polySpanSubmodule p₂ μ pSeq₂ m : Set (Lp ℝ p₂ μ))))
    (hunif₂ : ∃ C > 0, ∀ m : ℕ, ‖polyProjCLM hp₂_top μ L₂ hL₂_bound pSeq₂ m‖ ≤ C)
    {T : Lp ℝ p₁ μ → Lp ℝ p₂ μ} {X U : Set (Lp ℝ p₁ μ)}
    (hX : IsCompact X) (hU : IsOpen U) (hXU : X ⊆ U)
    (hT_cont : Continuous T) (hT_uc : UniformContinuousOn T U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (op : NeuralProjectionOperator d d)
      (φ₁ : polySpanSubmodule p₁ μ op.pSeq₁ op.r₁ ≃L[ℝ] EuclideanSpace ℝ (Fin op.n))
      (φ₂ : polySpanSubmodule p₂ μ op.pSeq₂ op.r₂ ≃L[ℝ] EuclideanSpace ℝ (Fin op.m)),
      op.pSeq₁ = pSeq₁ ∧ op.pSeq₂ = pSeq₂ ∧ op.L₁ = L₁ ∧ op.L₂ = L₂ ∧
      op.fNet.hiddenLength = 1 ∧ op.ρNet₁.hiddenLength = 1 ∧ op.ρNet₂.hiddenLength = 1 ∧
      (∀ f ∈ X, ‖T f - op.eval φ₁ φ₂ f‖ < ε) ∧
      ∀ y ∈ T '' (learnedPolyProj p₁ μ L₁ pSeq₁ op.r₁ op.ρNet₁ op.ρNet₁_inDim op.ρNet₁_outDim '' X),
        ‖y - op.codomainProj p₂ μ y‖ < ε / 3 := by
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hT_uc (ε / 3) (by positivity)
  obtain ⟨δ₂, hδ₂, hthick⟩ := hX.exists_thickening_subset_open hU hXU
  obtain ⟨r₁, ρNet₁, hin₁, hout₁, hlen₁, hP₁_approx⟩ :=
    exists_learnedPolyProj_approx_compact hp₁_gt hpq₁ hp₁_top μ L₁ hL₁_bound horth₁ hdense₁
      hunif₁ hX (lt_min hδ₁ hδ₂)
  let P₁ : Lp ℝ p₁ μ → Lp ℝ p₁ μ := learnedPolyProj p₁ μ L₁ pSeq₁ r₁ ρNet₁ hin₁ hout₁
  have hP₁_cont : Continuous P₁ := by
    have h1 : P₁ = learnedPolyProjCLM hpq₁ μ L₁ pSeq₁ r₁ ρNet₁ hin₁ hout₁ :=
      funext fun f ↦ (learnedPolyProjCLM_apply hpq₁ μ L₁ pSeq₁ r₁ ρNet₁ hin₁ hout₁ f).symm
    rw [h1]; exact (learnedPolyProjCLM hpq₁ μ L₁ pSeq₁ r₁ ρNet₁ hin₁ hout₁).continuous
  let K₂ : Set (Lp ℝ p₂ μ) := T '' (P₁ '' X)
  obtain ⟨r₂, ρNet₂, hin₂, hout₂, hlen₂, hP₂_approx⟩ :=
    exists_learnedPolyProj_approx_compact hp₂_gt hpq₂ hp₂_top μ L₂ hL₂_bound horth₂ hdense₂
      hunif₂ ((hX.image hP₁_cont).image hT_cont) (by positivity : 0 < ε / 3)
  let P₂ : Lp ℝ p₂ μ → Lp ℝ p₂ μ := learnedPolyProj p₂ μ L₂ pSeq₂ r₂ ρNet₂ hin₂ hout₂
  have hP₂_cont : Continuous P₂ := by
    have h2 : P₂ = learnedPolyProjCLM hpq₂ μ L₂ pSeq₂ r₂ ρNet₂ hin₂ hout₂ :=
      funext fun y ↦ (learnedPolyProjCLM_apply hpq₂ μ L₂ pSeq₂ r₂ ρNet₂ hin₂ hout₂ y).symm
    rw [h2]; exact (learnedPolyProjCLM hpq₂ μ L₂ pSeq₂ r₂ ρNet₂ hin₂ hout₂).continuous
  let E₁ : Submodule ℝ (Lp ℝ p₁ μ) := polySpanSubmodule p₁ μ pSeq₁ r₁
  let E₂ : Submodule ℝ (Lp ℝ p₂ μ) := polySpanSubmodule p₂ μ pSeq₂ r₂
  have _ : FiniteDimensional ℝ E₁ := finiteDimensional_polySpanSubmodule p₁ μ pSeq₁ r₁
  have _ : FiniteDimensional ℝ E₂ := finiteDimensional_polySpanSubmodule p₂ μ pSeq₂ r₂
  have hTP₁_near : ∀ f ∈ X, ‖T f - T (P₁ f)‖ < ε / 3 := fun f hf ↦ by
    have hdist : dist (P₁ f) f < min δ₁ δ₂ := by rw [dist_eq_norm]; exact hP₁_approx f hf
    have hP₁_U : P₁ f ∈ U := hthick (Metric.mem_thickening_iff.mpr
      ⟨f, hf, hdist.trans_le (min_le_right _ _)⟩)
    simpa [dist_eq_norm] using huc f (hXU hf) (P₁ f) hP₁_U
      (by rw [dist_comm]; exact hdist.trans_le (min_le_left _ _))
  have hP₂_near : ∀ y ∈ K₂, ‖y - P₂ y‖ < ε / 3 := fun y hy ↦ by
    rw [norm_sub_rev]; exact hP₂_approx y hy
  obtain ⟨φ₁⟩ := nonempty_cle_euclideanSpace_of_finrank_eq E₁ rfl
  obtain ⟨φ₂⟩ := nonempty_cle_euclideanSpace_of_finrank_eq E₂ rfl
  obtain ⟨N, W₁, b₁, W₂, b₂, happrox⟩ :=
    exists_singleHiddenLayerVec_approx_of_proj_pair hX hP₁_cont.continuousOn
      (fun f _ ↦ learnedPolyProj_mem p₁ μ L₁ pSeq₁ r₁ ρNet₁ hin₁ hout₁ f)
      hT_cont.continuousOn hε hTP₁_near hP₂_cont.continuousOn
      (fun y _ ↦ learnedPolyProj_mem p₂ μ L₂ pSeq₂ r₂ ρNet₂ hin₂ hout₂ y) hP₂_near φ₁ φ₂
  let op : NeuralProjectionOperator d d :=
    { n := Module.finrank ℝ E₁, m := Module.finrank ℝ E₂, r₁ := r₁, r₂ := r₂,
      fNet := singleHiddenLayerVec W₁ b₁ W₂ b₂, fNet_inDim := rfl, fNet_outDim := rfl,
      ρNet₁ := ρNet₁, ρNet₁_inDim := hin₁, ρNet₁_outDim := hout₁,
      ρNet₂ := ρNet₂, ρNet₂_inDim := hin₂, ρNet₂_outDim := hout₂,
      pSeq₁ := pSeq₁, pSeq₂ := pSeq₂, L₁ := L₁, L₂ := L₂ }
  exact ⟨op, φ₁, φ₂, rfl, rfl, rfl, rfl,
    hiddenLength_singleHiddenLayerVec W₁ b₁ W₂ b₂, hlen₁, hlen₂, happrox, hP₂_near⟩

/-- **Universal Approximation Theorem for Neural Projection Operators (`Theorem 3.2`)**:
for any continuous (possibly
nonlinear) operator `T : Lp ℝ p₁ μ → Lp ℝ p₂ μ` (`1 < p₁, p₂ < ∞`) on a compact subset `S ⊆ ℝ^d`
with finite weakly-regular Borel measure `μ`, any compact `X ⊆ Lp ℝ p₁ μ`, and any `ε > 0`, there
exist a single-hidden-layer `Real.sigmoid` `NeuralProjectionOperator` and coordinate isomorphisms
`φ₁, φ₂` uniformly approximating `T` within `ε` on `X`. -/
theorem lpNeuralProjectionUniversal {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p₁ q₁ p₂ q₂ : ℝ≥0∞} (hp₁_gt : 1 < p₁) [Fact (1 ≤ p₁)] [Fact (1 ≤ q₁)]
    (hpq₁ : p₁.HolderConjugate q₁) (hp₁_top : p₁ ≠ ∞)
    (hp₂_gt : 1 < p₂) [Fact (1 ≤ p₂)] [Fact (1 ≤ q₂)]
    (hpq₂ : p₂.HolderConjugate q₂) (hp₂_top : p₂ ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    {L₁ : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ}
    (hL₁_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L₁ P| ≤ C * ‖polyToLp p₁ μ P‖)
    {pSeq₁ : ℕ → MvPolynomial (Fin d) ℝ} (horth₁ : IsOrthogonalPolySeq L₁ pSeq₁)
    (hdense₁ : Dense (⋃ n : ℕ, (polySpanSubmodule p₁ μ pSeq₁ n : Set (Lp ℝ p₁ μ))))
    (hunif₁ : ∃ C > 0, ∀ n : ℕ, ‖polyProjCLM hp₁_top μ L₁ hL₁_bound pSeq₁ n‖ ≤ C)
    {L₂ : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ}
    (hL₂_bound : ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L₂ P| ≤ C * ‖polyToLp p₂ μ P‖)
    {pSeq₂ : ℕ → MvPolynomial (Fin d) ℝ} (horth₂ : IsOrthogonalPolySeq L₂ pSeq₂)
    (hdense₂ : Dense (⋃ m : ℕ, (polySpanSubmodule p₂ μ pSeq₂ m : Set (Lp ℝ p₂ μ))))
    (hunif₂ : ∃ C > 0, ∀ m : ℕ, ‖polyProjCLM hp₂_top μ L₂ hL₂_bound pSeq₂ m‖ ≤ C)
    {T : Lp ℝ p₁ μ → Lp ℝ p₂ μ} {X : Set (Lp ℝ p₁ μ)}
    (hX : IsCompact X) (hT : Continuous T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (op : NeuralProjectionOperator d d)
      (φ₁ : polySpanSubmodule p₁ μ op.pSeq₁ op.r₁ ≃L[ℝ] EuclideanSpace ℝ (Fin op.n))
      (φ₂ : polySpanSubmodule p₂ μ op.pSeq₂ op.r₂ ≃L[ℝ] EuclideanSpace ℝ (Fin op.m)),
      op.pSeq₁ = pSeq₁ ∧ op.pSeq₂ = pSeq₂ ∧ op.L₁ = L₁ ∧ op.L₂ = L₂ ∧
      op.fNet.hiddenLength = 1 ∧ op.ρNet₁.hiddenLength = 1 ∧ op.ρNet₂.hiddenLength = 1 ∧
      ∀ f ∈ X, ‖T f - op.eval φ₁ φ₂ f‖ < ε := by
  obtain ⟨U, ψ, hU, hXU, hψ_cont, hψ_uc, hTψ⟩ :=
    exists_uniformContinuousOn_nhds_approx_compact hX hT.continuousOn (half_pos hε)
  obtain ⟨op, φ₁, φ₂, hp1, hp2, hl1, hl2, hlenf, hlen1, hlen2, hψ_approx, _⟩ :=
    lpNeuralProjectionUniversal_of_uniformContinuousOn hp₁_gt hpq₁ hp₁_top hp₂_gt hpq₂ hp₂_top μ
      hL₁_bound horth₁ hdense₁ hunif₁ hL₂_bound horth₂ hdense₂ hunif₂
      hX hU hXU hψ_cont hψ_uc (half_pos hε)
  refine ⟨op, φ₁, φ₂, hp1, hp2, hl1, hl2, hlenf, hlen1, hlen2, fun f hf ↦ ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ψ f) _).trans_lt
    (by linarith [hTψ f hf, hψ_approx f hf, add_halves ε])

end UniversalApproximation

end Papers.arxiv_2406_12264
