module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yuan Gao, Sebastian U.
   Stich, "Towards Faster Decentralized Stochastic Optimization with Communication Compression",
   arXiv:2405.20114 (v1), https://arxiv.org/abs/2405.20114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20114.Defs
public import Papers.arxiv_2405_20114.Compressors
public import Papers.arxiv_2405_20114.Algorithms
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Stochastic Gradient Oracles, Mean-Squared Smoothness, and Initial Mini-Batch States

Formalization in Lean with standard Lean axioms of the stochastic gradient oracle assumption,
the repaired mean-squared smoothness assumption, `L^2(μ)` trajectory preservation under adapted
compressors,
automatic `L^2(μ)` / Bochner integrability of Lyapunov functionals, and explicit `B_init` initial
mini-batch state bounds from `arXiv:2405.20114v1`.

## Main declarations

* `Papers.arxiv_2405_20114.IsStochasticGradOracle`,
  `Papers.arxiv_2405_20114.IsAdaptedStochasticGradOracle`: single-step and trajectory-adapted
  unbiased bounded-variance stochastic gradient oracles with matrix/column-sum variance bounds.
* `Papers.arxiv_2405_20114.IsMeanSquaredSmooth`,
  `Papers.arxiv_2405_20114.IsAdaptedMeanSquaredSmooth`: repaired `ℓ`-mean-squared smoothness
  (squared norm `‖x - y‖ ^ 2`) with bridges to `IsLocalSmooth` and centered variance-reduced
  difference bounds.
* `Papers.arxiv_2405_20114.stateMemLp_motefIter`,
  `Papers.arxiv_2405_20114.stateMemLp_motefVRIter`: `L^2(μ)` preservation along `MoTEF` and
  `MoTEF-VR` trajectories with adapted contractive compressors.
* `Papers.arxiv_2405_20114.batchAvgGradMatrix`, `Papers.arxiv_2405_20114.batchInitState`,
  `Papers.arxiv_2405_20114.IsInitBatchGradOracle`: initial mini-batch state construction with
  `B_init` samples and sharp `n * σ ^ 2 / B_init` bounds on `hatG^0` and `tildeG^0`.

## Source correspondence

* Section 2, Assumption 3:
  `IsStochasticGradOracle`, `IsAdaptedStochasticGradOracle`.
* Section 3.3, Assumption 5: `IsMeanSquaredSmooth`,
  `IsAdaptedMeanSquaredSmooth`, `IsMeanSquaredSmooth.lipschitz_of_isStochasticGradOracle`,
  `IsAdaptedMeanSquaredSmooth.isLocalSmooth`.
* Appendix B (`\label{sec:missing_proofs_motef}`, lines 1188–1198) and Appendix C
  (`\label{sec:missing_proofs_motef_vr}`, lines 1443–1448, 2053–2063):
  `IsAdaptedMeanSquaredSmooth.integral_norm_sumCols_centered_sub_sq_le`, `batchInitState`,
  `tildeG_err_batchInitState_le`, `hatG_err_batchInitState_le`, `Omega4_err_batchInitState_le`.

## Formalization Notes

* Assumption 5 (`\label{asmp:avg-smoothness}`, line 396) prints `‖x - y‖` rather than `‖x - y‖^2`;
  repaired here as `ℓ ^ 2 * ‖x - y‖ ^ 2` (see `README.md#formalization-notes`).
* Lines 1190 and 2055 claim `Ω_4^0 = 0` for `batchInitState`; `Omega4_err_batchInitState_le`
  formalizes the sharp heterogeneity-plus-variance bound
  `‖∇F(x₀ 1ᵀ) - ∇f(x₀) 1ᵀ‖_F^2 + n * σ ^ 2 / B_init`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2405_20114

section StochasticGradOracle

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_two_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

private lemma memLp_two_integrable_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) μ := by
  have h_eq : (fun ω ↦ ⟪f ω, g ω⟫_ℝ) =
      fun ω ↦ (2 : ℝ)⁻¹ * (‖f ω + g ω‖ ^ 2 - ‖f ω‖ ^ 2 - ‖g ω‖ ^ 2) := by
    ext ω; linarith [norm_add_sq_real (f ω) (g ω)]
  rw [h_eq]
  exact (((memLp_two_integrable_norm_sq (hf.add hg)).sub
    (memLp_two_integrable_norm_sq hf)).sub (memLp_two_integrable_norm_sq hg)).const_mul _

/-- Single-step unbiased stochastic gradient oracle with variance bound `σ ^ 2`. -/
def IsStochasticGradOracle
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      MemLp (fun ω ↦ g₀ i ω x) 2 μ ∧
        (∀ u : EuclideanSpace ℝ (Fin d), (∫ ω, ⟪u, g₀ i ω x - gradF i x⟫_ℝ ∂μ) = 0) ∧
        (∫ ω, ‖g₀ i ω x - gradF i x‖ ^ 2 ∂μ) ≤ σ ^ 2

/-- Defining formula for `IsStochasticGradOracle`. -/
theorem isStochasticGradOracle_def
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (σ : ℝ) :
    IsStochasticGradOracle gradF g₀ μ σ =
      (0 ≤ σ ∧
        ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
          MemLp (fun ω ↦ g₀ i ω x) 2 μ ∧
            (∀ u : EuclideanSpace ℝ (Fin d), (∫ ω, ⟪u, g₀ i ω x - gradF i x⟫_ℝ ∂μ) = 0) ∧
            (∫ ω, ‖g₀ i ω x - gradF i x‖ ^ 2 ∂μ) ≤ σ ^ 2) := by rfl

/-- Unfolding equivalence for `IsStochasticGradOracle`. -/
@[simp, grind =] theorem isStochasticGradOracle_iff
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} {σ : ℝ} :
    IsStochasticGradOracle gradF g₀ μ σ ↔
      0 ≤ σ ∧
        ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
          MemLp (fun ω ↦ g₀ i ω x) 2 μ ∧
            (∀ u : EuclideanSpace ℝ (Fin d), (∫ ω, ⟪u, g₀ i ω x - gradF i x⟫_ℝ ∂μ) = 0) ∧
            (∫ ω, ‖g₀ i ω x - gradF i x‖ ^ 2 ∂μ) ≤ σ ^ 2 := by rfl

/-- Adapted trajectory stochastic gradient oracle with conditional unbiasedness, bounded conditional
variance `σ ^ 2`, and client-wise conditional independence of gradient noise at step `t`. -/
def IsAdaptedStochasticGradOracle
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    (∀ (t : ℕ) (i : Fin n) (Y U : Ω → EuclideanSpace ℝ (Fin d)),
      MemLp Y 2 μ → MemLp U 2 μ →
        DependsOnHistory s₀ Ch Cg g t Y → DependsOnHistory s₀ Ch Cg g t U →
          MemLp (fun ω ↦ g t i ω (Y ω)) 2 μ ∧
            MemLp (fun ω ↦ gradF i (Y ω)) 2 μ ∧
            (∫ ω, ⟪U ω, g t i ω (Y ω) - gradF i (Y ω)⟫_ℝ ∂μ) = 0 ∧
            (∫ ω, ‖g t i ω (Y ω) - gradF i (Y ω)‖ ^ 2 ∂μ) ≤ σ ^ 2) ∧
    ∀ (t : ℕ) (i j : Fin n), i ≠ j →
      ∀ (Y₁ Y₂ : Ω → EuclideanSpace ℝ (Fin d)),
        MemLp Y₁ 2 μ → MemLp Y₂ 2 μ →
          DependsOnHistory s₀ Ch Cg g t Y₁ → DependsOnHistory s₀ Ch Cg g t Y₂ →
            (∫ ω, ⟪g t i ω (Y₁ ω) - gradF i (Y₁ ω),
              g t j ω (Y₂ ω) - gradF j (Y₂ ω)⟫_ℝ ∂μ) = 0

/-- Defining formula for `IsAdaptedStochasticGradOracle`. -/
theorem isAdaptedStochasticGradOracle_def
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (σ : ℝ) :
    IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ =
      (0 ≤ σ ∧
        (∀ (t : ℕ) (i : Fin n) (Y U : Ω → EuclideanSpace ℝ (Fin d)),
          MemLp Y 2 μ → MemLp U 2 μ →
            DependsOnHistory s₀ Ch Cg g t Y → DependsOnHistory s₀ Ch Cg g t U →
              MemLp (fun ω ↦ g t i ω (Y ω)) 2 μ ∧
                MemLp (fun ω ↦ gradF i (Y ω)) 2 μ ∧
                (∫ ω, ⟪U ω, g t i ω (Y ω) - gradF i (Y ω)⟫_ℝ ∂μ) = 0 ∧
                (∫ ω, ‖g t i ω (Y ω) - gradF i (Y ω)‖ ^ 2 ∂μ) ≤ σ ^ 2) ∧
        ∀ (t : ℕ) (i j : Fin n), i ≠ j →
          ∀ (Y₁ Y₂ : Ω → EuclideanSpace ℝ (Fin d)),
            MemLp Y₁ 2 μ → MemLp Y₂ 2 μ →
              DependsOnHistory s₀ Ch Cg g t Y₁ → DependsOnHistory s₀ Ch Cg g t Y₂ →
                (∫ ω, ⟪g t i ω (Y₁ ω) - gradF i (Y₁ ω),
                  g t j ω (Y₂ ω) - gradF j (Y₂ ω)⟫_ℝ ∂μ) = 0) := by rfl

/-- Unfolding equivalence for `IsAdaptedStochasticGradOracle`. -/
@[simp, grind =] theorem isAdaptedStochasticGradOracle_iff
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} {σ : ℝ} :
    IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ ↔
      0 ≤ σ ∧
        (∀ (t : ℕ) (i : Fin n) (Y U : Ω → EuclideanSpace ℝ (Fin d)),
          MemLp Y 2 μ → MemLp U 2 μ →
            DependsOnHistory s₀ Ch Cg g t Y → DependsOnHistory s₀ Ch Cg g t U →
              MemLp (fun ω ↦ g t i ω (Y ω)) 2 μ ∧
                MemLp (fun ω ↦ gradF i (Y ω)) 2 μ ∧
                (∫ ω, ⟪U ω, g t i ω (Y ω) - gradF i (Y ω)⟫_ℝ ∂μ) = 0 ∧
                (∫ ω, ‖g t i ω (Y ω) - gradF i (Y ω)‖ ^ 2 ∂μ) ≤ σ ^ 2) ∧
        ∀ (t : ℕ) (i j : Fin n), i ≠ j →
          ∀ (Y₁ Y₂ : Ω → EuclideanSpace ℝ (Fin d)),
            MemLp Y₁ 2 μ → MemLp Y₂ 2 μ →
              DependsOnHistory s₀ Ch Cg g t Y₁ → DependsOnHistory s₀ Ch Cg g t Y₂ →
                (∫ ω, ⟪g t i ω (Y₁ ω) - gradF i (Y₁ ω),
                  g t j ω (Y₂ ω) - gradF j (Y₂ ω)⟫_ℝ ∂μ) = 0 := by rfl

private lemma integral_norm_sum_sq_eq_of_ortho {ι : Type*} [Fintype ι] {μ : Measure Ω}
    (V : ι → Ω → EuclideanSpace ℝ (Fin d))
    (hV : ∀ i : ι, MemLp (V i) 2 μ)
    (hortho : ∀ i j : ι, i ≠ j → (∫ ω, ⟪V i ω, V j ω⟫_ℝ ∂μ) = 0) :
    (∫ ω, ‖∑ i : ι, V i ω‖ ^ 2 ∂μ) = ∑ i : ι, ∫ ω, ‖V i ω‖ ^ 2 ∂μ := by
  have hpoint (ω : Ω) : ‖∑ i : ι, V i ω‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, ⟪V i ω, V j ω⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ
    (fun i _ ↦ integrable_finsetSum Finset.univ
      fun j _ ↦ memLp_two_integrable_inner (hV i) (hV j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ
    (fun j _ ↦ memLp_two_integrable_inner (hV i) (hV j)), Finset.sum_eq_single i]
  · simp_rw [real_inner_self_eq_norm_sq]
  · intro j _ hji; exact hortho i j hji.symm
  · intro h; exact False.elim (h (Finset.mem_univ i))

namespace IsAdaptedStochasticGradOracle

variable {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {s₀ : Ω → MotefState d n}
  {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {μ : Measure Ω} {σ : ℝ}

/-- The variance parameter `σ` is nonnegative. -/
theorem sigma_nonneg (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ) : 0 ≤ σ :=
  (isAdaptedStochasticGradOracle_iff.1 hG).1

/-- `g t i` maps adapted `L^2(μ)` random vectors to `L^2(μ)`. -/
theorem memLp_stochGrad (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) (i : Fin n) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : MemLp Y 2 μ) (hdY : DependsOnHistory s₀ Ch Cg g t Y) :
    MemLp (fun ω ↦ g t i ω (Y ω)) 2 μ :=
  ((isAdaptedStochasticGradOracle_iff.1 hG).2.1 t i Y Y hY hY hdY hdY).1

/-- `gradF i` maps adapted `L^2(μ)` random vectors to `L^2(μ)`. -/
theorem memLp_gradF (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) (i : Fin n) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : MemLp Y 2 μ) (hdY : DependsOnHistory s₀ Ch Cg g t Y) :
    MemLp (fun ω ↦ gradF i (Y ω)) 2 μ :=
  ((isAdaptedStochasticGradOracle_iff.1 hG).2.1 t i Y Y hY hY hdY hdY).2.1

/-- The stochastic gradient noise `g t i ω (Y ω) - gradF i (Y ω)` belongs to `L^2(μ)`. -/
theorem memLp_noise (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) (i : Fin n) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : MemLp Y 2 μ) (hdY : DependsOnHistory s₀ Ch Cg g t Y) :
    MemLp (fun ω ↦ g t i ω (Y ω) - gradF i (Y ω)) 2 μ :=
  (hG.memLp_stochGrad t i hY hdY).sub (hG.memLp_gradF t i hY hdY)

/-- Conditional orthogonality `∫ ω, ⟪U ω, g t i ω (Y ω) - gradF i (Y ω)⟫_ℝ ∂μ = 0`. -/
theorem integral_inner_noise_eq_zero (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) (i : Fin n) {Y U : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : MemLp Y 2 μ) (hU : MemLp U 2 μ)
    (hdY : DependsOnHistory s₀ Ch Cg g t Y) (hdU : DependsOnHistory s₀ Ch Cg g t U) :
    (∫ ω, ⟪U ω, g t i ω (Y ω) - gradF i (Y ω)⟫_ℝ ∂μ) = 0 :=
  ((isAdaptedStochasticGradOracle_iff.1 hG).2.1 t i Y U hY hU hdY hdU).2.2.1

/-- Conditional variance bound `∫ ω, ‖g t i ω (Y ω) - gradF i (Y ω)‖ ^ 2 ∂μ ≤ σ ^ 2`. -/
theorem integral_norm_noise_sq_le (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) (i : Fin n) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : MemLp Y 2 μ) (hdY : DependsOnHistory s₀ Ch Cg g t Y) :
    (∫ ω, ‖g t i ω (Y ω) - gradF i (Y ω)‖ ^ 2 ∂μ) ≤ σ ^ 2 :=
  ((isAdaptedStochasticGradOracle_iff.1 hG).2.1 t i Y Y hY hY hdY hdY).2.2.2

/-- Cross-client noise orthogonality for `i ≠ j`. -/
theorem integral_inner_noise_ne_eq_zero (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) {i j : Fin n} (hij : i ≠ j) {Y₁ Y₂ : Ω → EuclideanSpace ℝ (Fin d)}
    (hY₁ : MemLp Y₁ 2 μ) (hY₂ : MemLp Y₂ 2 μ)
    (hdY₁ : DependsOnHistory s₀ Ch Cg g t Y₁) (hdY₂ : DependsOnHistory s₀ Ch Cg g t Y₂) :
    (∫ ω, ⟪g t i ω (Y₁ ω) - gradF i (Y₁ ω), g t j ω (Y₂ ω) - gradF j (Y₂ ω)⟫_ℝ ∂μ) = 0 :=
  (isAdaptedStochasticGradOracle_iff.1 hG).2.2 t i j hij Y₁ Y₂ hY₁ hY₂ hdY₁ hdY₂

/-- On a probability space, every time slice `g t` of an `IsAdaptedStochasticGradOracle` satisfies
`IsStochasticGradOracle`. -/
theorem isStochasticGradOracle [IsProbabilityMeasure μ]
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ) (t : ℕ) :
    IsStochasticGradOracle gradF (g t) μ σ := by
  refine isStochasticGradOracle_iff.2 ⟨hG.sigma_nonneg, fun i x ↦ ?_⟩
  have hY : MemLp (fun _ : Ω ↦ x) 2 μ := memLp_const x
  have hdY : DependsOnHistory s₀ Ch Cg g t (fun _ : Ω ↦ x) := DependsOnHistory.const x
  refine ⟨hG.memLp_stochGrad t i hY hdY, fun u ↦ ?_, hG.integral_norm_noise_sq_le t i hY hdY⟩
  exact hG.integral_inner_noise_eq_zero t i hY (memLp_const u) hdY (DependsOnHistory.const u)

/-- `stochGradMatrix (g t)` maps adapted `MatrixMemLp` random matrices to `MatrixMemLp`. -/
theorem matrixMemLp_stochGradMatrix (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) {X_var : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hX : MatrixMemLp X_var μ) (hdX : DependsOnHistory s₀ Ch Cg g t X_var) :
    MatrixMemLp (fun ω ↦ stochGradMatrix (g t) ω (X_var ω)) μ := by
  rw [matrixMemLp_iff]
  intro i
  simpa only [colVec_stochGradMatrix] using
    hG.memLp_stochGrad t i ((matrixMemLp_iff.1 hX) i) (hdX.comp fun M ↦ colVec M i)

/-- `gradMatrix gradF` maps adapted `MatrixMemLp` random matrices to `MatrixMemLp`. -/
theorem matrixMemLp_gradMatrix (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (t : ℕ) {X_var : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hX : MatrixMemLp X_var μ) (hdX : DependsOnHistory s₀ Ch Cg g t X_var) :
    MatrixMemLp (fun ω ↦ gradMatrix gradF (X_var ω)) μ := by
  rw [matrixMemLp_iff]
  intro i
  simpa only [colVec_gradMatrix] using
    hG.memLp_gradF t i ((matrixMemLp_iff.1 hX) i) (hdX.comp fun M ↦ colVec M i)

/-- Matrix-level conditional orthogonality
`∫ ω, ⟪W_var ω, stochGradMatrix (g t) ω (X_var ω) - gradMatrix gradF (X_var ω)⟫_ℝ ∂μ = 0`. -/
theorem integral_frobenius_inner_stochGradMatrix_sub_eq_zero
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ) (t : ℕ)
    {X_var W_var : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hX : MatrixMemLp X_var μ) (hW : MatrixMemLp W_var μ)
    (hdX : DependsOnHistory s₀ Ch Cg g t X_var) (hdW : DependsOnHistory s₀ Ch Cg g t W_var) :
    (∫ ω, ⟪W_var ω, stochGradMatrix (g t) ω (X_var ω) - gradMatrix gradF (X_var ω)⟫_ℝ ∂μ) = 0 := by
  have hnoise := (hG.matrixMemLp_stochGradMatrix t hX hdX).sub (hG.matrixMemLp_gradMatrix t hX hdX)
  simp_rw [frobenius_inner_eq_sum_colVec]
  rw [integral_finsetSum Finset.univ
    (fun i _ ↦ memLp_two_integrable_inner
      ((matrixMemLp_iff.1 hW) i) ((matrixMemLp_iff.1 hnoise) i))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [colVec_sub, colVec_stochGradMatrix, colVec_gradMatrix]
  exact hG.integral_inner_noise_eq_zero t i ((matrixMemLp_iff.1 hX) i)
    ((matrixMemLp_iff.1 hW) i) (hdX.comp fun M ↦ colVec M i) (hdW.comp fun M ↦ colVec M i)

/-- Column-sum conditional orthogonality
`∫ ω, ⟪sumCols (W_var ω), sumCols (stochGradMatrix (g t) ω (X_var ω) -
gradMatrix gradF (X_var ω))⟫_ℝ ∂μ = 0`. -/
theorem integral_inner_sumCols_stochGradMatrix_sub_eq_zero
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ) (t : ℕ)
    {X_var W_var : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hX : MatrixMemLp X_var μ) (hW : MatrixMemLp W_var μ)
    (hdX : DependsOnHistory s₀ Ch Cg g t X_var) (hdW : DependsOnHistory s₀ Ch Cg g t W_var) :
    (∫ ω, ⟪sumCols (W_var ω),
      sumCols (stochGradMatrix (g t) ω (X_var ω) - gradMatrix gradF (X_var ω))⟫_ℝ ∂μ) = 0 := by
  have hrep (ω : Ω) : ⟪sumCols (W_var ω),
      sumCols (stochGradMatrix (g t) ω (X_var ω) - gradMatrix gradF (X_var ω))⟫_ℝ =
      ⟪replicateCol (sumCols (W_var ω)),
        stochGradMatrix (g t) ω (X_var ω) - gradMatrix gradF (X_var ω)⟫_ℝ := by
    rw [real_inner_comm _ (replicateCol (sumCols (W_var ω))),
      frobenius_inner_replicateCol_right, real_inner_comm]
  simp_rw [hrep]
  exact hG.integral_frobenius_inner_stochGradMatrix_sub_eq_zero t hX
    (MatrixMemLp.replicateCol hW.sumCols) hdX (hdW.comp fun M ↦ replicateCol (sumCols M))

/-- Matrix-level variance bound
`∫ ω, ‖stochGradMatrix (g t) ω (X_var ω) - gradMatrix gradF (X_var ω)‖ ^ 2 ∂μ ≤ n * σ ^ 2`. -/
theorem integral_frobenius_norm_stochGradMatrix_sub_sq_le
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ) (t : ℕ)
    {X_var : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hX : MatrixMemLp X_var μ) (hdX : DependsOnHistory s₀ Ch Cg g t X_var) :
    (∫ ω, ‖stochGradMatrix (g t) ω (X_var ω) - gradMatrix gradF (X_var ω)‖ ^ 2 ∂μ) ≤
      (n : ℝ) * σ ^ 2 := by
  have hnoise := (hG.matrixMemLp_stochGradMatrix t hX hdX).sub (hG.matrixMemLp_gradMatrix t hX hdX)
  simp_rw [frobenius_norm_sq_eq_sum_colVec]
  rw [integral_finsetSum Finset.univ
    (fun i _ ↦ memLp_two_integrable_norm_sq ((matrixMemLp_iff.1 hnoise) i))]
  refine (Finset.sum_le_card_nsmul Finset.univ _ (σ ^ 2) fun i _ ↦ ?_).trans (by simp)
  simp_rw [colVec_sub, colVec_stochGradMatrix, colVec_gradMatrix]
  exact hG.integral_norm_noise_sq_le t i ((matrixMemLp_iff.1 hX) i) (hdX.comp fun M ↦ colVec M i)

/-- Column-sum variance bound
`∫ ω, ‖sumCols (stochGradMatrix (g t) ω (X_var ω) - gradMatrix gradF (X_var ω))‖ ^ 2 ∂μ ≤
n * σ ^ 2`. -/
theorem integral_norm_sumCols_stochGradMatrix_sub_sq_le
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ) (t : ℕ)
    {X_var : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hX : MatrixMemLp X_var μ) (hdX : DependsOnHistory s₀ Ch Cg g t X_var) :
    (∫ ω, ‖sumCols (stochGradMatrix (g t) ω (X_var ω) - gradMatrix gradF (X_var ω))‖ ^ 2 ∂μ) ≤
      (n : ℝ) * σ ^ 2 := by
  have hnoise := (hG.matrixMemLp_stochGradMatrix t hX hdX).sub (hG.matrixMemLp_gradMatrix t hX hdX)
  have h_eq : (∫ ω, ‖sumCols (stochGradMatrix (g t) ω (X_var ω) -
      gradMatrix gradF (X_var ω))‖ ^ 2 ∂μ) =
      ∫ ω, ‖stochGradMatrix (g t) ω (X_var ω) - gradMatrix gradF (X_var ω)‖ ^ 2 ∂μ := by
    simp_rw [sumCols_def, frobenius_norm_sq_eq_sum_colVec]
    rw [integral_norm_sum_sq_eq_of_ortho
      (fun i ω ↦ colVec (stochGradMatrix (g t) ω (X_var ω) - gradMatrix gradF (X_var ω)) i)
      (matrixMemLp_iff.1 hnoise)]
    · exact (integral_finsetSum Finset.univ
        (fun i _ ↦ memLp_two_integrable_norm_sq ((matrixMemLp_iff.1 hnoise) i))).symm
    · intro i j hij
      simp_rw [colVec_sub, colVec_stochGradMatrix, colVec_gradMatrix]
      exact hG.integral_inner_noise_ne_eq_zero t hij ((matrixMemLp_iff.1 hX) i)
        ((matrixMemLp_iff.1 hX) j) (hdX.comp fun M ↦ colVec M i) (hdX.comp fun M ↦ colVec M j)
  rw [h_eq]
  exact hG.integral_frobenius_norm_stochGradMatrix_sub_sq_le t hX hdX

end IsAdaptedStochasticGradOracle

end StochasticGradOracle

/-! ### Repaired mean-squared smoothness (Assumption 5) -/

section MeanSquaredSmooth

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Single-step mean-squared smoothness with parameter `ℓ > 0` (`\label{asmp:avg-smoothness}`,
repaired with squared distance `‖x - y‖ ^ 2`). -/
def IsMeanSquaredSmooth
    (g₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧
    ∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
      Integrable (fun ω ↦ ‖g₀ i ω x - g₀ i ω y‖ ^ 2) μ ∧
        (∫ ω, ‖g₀ i ω x - g₀ i ω y‖ ^ 2 ∂μ) ≤ ℓ ^ 2 * ‖x - y‖ ^ 2

/-- Defining formula for `IsMeanSquaredSmooth`. -/
theorem isMeanSquaredSmooth_def
    (g₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (ℓ : ℝ) :
    IsMeanSquaredSmooth g₀ μ ℓ =
      (0 < ℓ ∧
        ∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
          Integrable (fun ω ↦ ‖g₀ i ω x - g₀ i ω y‖ ^ 2) μ ∧
            (∫ ω, ‖g₀ i ω x - g₀ i ω y‖ ^ 2 ∂μ) ≤ ℓ ^ 2 * ‖x - y‖ ^ 2) := by rfl

/-- Unfolding equivalence for `IsMeanSquaredSmooth`. -/
@[simp, grind =] theorem isMeanSquaredSmooth_iff
    {g₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} {ℓ : ℝ} :
    IsMeanSquaredSmooth g₀ μ ℓ ↔
      0 < ℓ ∧
        ∀ (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)),
          Integrable (fun ω ↦ ‖g₀ i ω x - g₀ i ω y‖ ^ 2) μ ∧
            (∫ ω, ‖g₀ i ω x - g₀ i ω y‖ ^ 2 ∂μ) ≤ ℓ ^ 2 * ‖x - y‖ ^ 2 := by rfl

/-- On a probability space, an unbiased stochastic gradient oracle `g₀` satisfying `ℓ`-mean-squared
smoothness implies `ℓ`-Lipschitzness of each exact local gradient `gradF i`. -/
theorem IsMeanSquaredSmooth.lipschitz_of_isStochasticGradOracle
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ ℓ : ℝ} (hG : IsStochasticGradOracle gradF g₀ μ σ)
    (hMS : IsMeanSquaredSmooth g₀ μ ℓ) (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradF i x - gradF i y‖ ≤ ℓ * ‖x - y‖ := by
  have hG' := isStochasticGradOracle_iff.1 hG
  have hMS' := isMeanSquaredSmooth_iff.1 hMS
  set u := gradF i x - gradF i y
  set ξ₁ := fun ω : Ω ↦ g₀ i ω x - gradF i x
  set ξ₂ := fun ω : Ω ↦ g₀ i ω y - gradF i y
  set ξ := fun ω : Ω ↦ ξ₁ ω - ξ₂ ω
  have hgx : MemLp ξ₁ 2 μ := (hG'.2 i x).1.sub (memLp_const (gradF i x))
  have hgy : MemLp ξ₂ 2 μ := (hG'.2 i y).1.sub (memLp_const (gradF i y))
  have hξ : MemLp ξ 2 μ := hgx.sub hgy
  have hu : MemLp (fun _ : Ω ↦ u) 2 μ := memLp_const u
  have hpoint (ω : Ω) : ‖g₀ i ω x - g₀ i ω y‖ ^ 2 =
      (‖ξ ω‖ ^ 2 + 2 * ⟪u, ξ ω⟫_ℝ) + ‖u‖ ^ 2 := by
    have hsplit : g₀ i ω x - g₀ i ω y = ξ ω + u := by simp [ξ, ξ₁, ξ₂, u]; abel
    rw [hsplit, norm_add_sq_real, real_inner_comm]
  have hint_ξ : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) μ := memLp_two_integrable_norm_sq hξ
  have hint_inner : Integrable (fun ω ↦ 2 * ⟪u, ξ ω⟫_ℝ) μ :=
    (memLp_two_integrable_inner hu hξ).const_mul 2
  have hint_12 : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2 + 2 * ⟪u, ξ ω⟫_ℝ) μ := hint_ξ.add hint_inner
  have hint_u : Integrable (fun _ : Ω ↦ ‖u‖ ^ 2) μ := integrable_const _
  have hzero : (∫ ω, 2 * ⟪u, ξ ω⟫_ℝ ∂μ) = 0 := by
    rw [integral_const_mul]
    have hsub (ω : Ω) : ⟪u, ξ ω⟫_ℝ = ⟪u, ξ₁ ω⟫_ℝ - ⟪u, ξ₂ ω⟫_ℝ := inner_sub_right u (ξ₁ ω) (ξ₂ ω)
    simp_rw [hsub]
    rw [integral_sub (memLp_two_integrable_inner hu hgx)
      (memLp_two_integrable_inner hu hgy), (hG'.2 i x).2.1 u, (hG'.2 i y).2.1 u, sub_self, mul_zero]
  have hint_eq : (∫ ω, ‖g₀ i ω x - g₀ i ω y‖ ^ 2 ∂μ) = (∫ ω, ‖ξ ω‖ ^ 2 ∂μ) + ‖u‖ ^ 2 := by
    simp_rw [hpoint]
    rw [integral_add hint_12 hint_u, integral_add hint_ξ hint_inner, hzero]
    simp [integral_const]
  have hξ_nonneg : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : ‖u‖ ^ 2 ≤ (ℓ * ‖x - y‖) ^ 2 := by
    linarith [(hMS'.2 i x y).2, show (ℓ * ‖x - y‖) ^ 2 = ℓ ^ 2 * ‖x - y‖ ^ 2 by ring]
  nlinarith [hsq, norm_nonneg u, mul_nonneg hMS'.1.le (norm_nonneg (x - y))]

/-- On a probability space, differentiable local objectives `f` with gradients `gradF`, an unbiased
stochastic oracle `g₀`, and `ℓ`-mean-squared smoothness satisfy `IsLocalSmooth ℓ f gradF`. -/
theorem IsMeanSquaredSmooth.isLocalSmooth_of_isStochasticGradOracle
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g₀ : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ ℓ : ℝ} (hderiv : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x)
    (hG : IsStochasticGradOracle gradF g₀ μ σ) (hMS : IsMeanSquaredSmooth g₀ μ ℓ) :
    IsLocalSmooth ℓ f gradF := by
  have hMS' := isMeanSquaredSmooth_iff.1 hMS
  refine isLocalSmooth_iff.2 ⟨hMS'.1, fun i ↦
    ⟨hMS'.1.le, hderiv i, fun x y ↦ hMS.lipschitz_of_isStochasticGradOracle hG i x y⟩⟩

/-- Adapted trajectory `ℓ`-mean-squared smoothness. -/
def IsAdaptedMeanSquaredSmooth (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (ℓ : ℝ) : Prop :=
  0 < ℓ ∧
    ∀ (t : ℕ) (i : Fin n) (X_var Y_var : Ω → EuclideanSpace ℝ (Fin d)),
      MemLp X_var 2 μ → MemLp Y_var 2 μ →
        DependsOnHistory s₀ Ch Cg g t X_var → DependsOnHistory s₀ Ch Cg g t Y_var →
          (∫ ω, ‖g t i ω (X_var ω) - g t i ω (Y_var ω)‖ ^ 2 ∂μ) ≤
            ℓ ^ 2 * ∫ ω, ‖X_var ω - Y_var ω‖ ^ 2 ∂μ

/-- Defining formula for `IsAdaptedMeanSquaredSmooth`. -/
theorem isAdaptedMeanSquaredSmooth_def (s₀ : Ω → MotefState d n)
    (Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (ℓ : ℝ) :
    IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ =
      (0 < ℓ ∧
        ∀ (t : ℕ) (i : Fin n) (X_var Y_var : Ω → EuclideanSpace ℝ (Fin d)),
          MemLp X_var 2 μ → MemLp Y_var 2 μ →
            DependsOnHistory s₀ Ch Cg g t X_var → DependsOnHistory s₀ Ch Cg g t Y_var →
              (∫ ω, ‖g t i ω (X_var ω) - g t i ω (Y_var ω)‖ ^ 2 ∂μ) ≤
                ℓ ^ 2 * ∫ ω, ‖X_var ω - Y_var ω‖ ^ 2 ∂μ) := by rfl

/-- Unfolding equivalence for `IsAdaptedMeanSquaredSmooth`. -/
@[simp, grind =] theorem isAdaptedMeanSquaredSmooth_iff {s₀ : Ω → MotefState d n}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} {ℓ : ℝ} :
    IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ ↔
      0 < ℓ ∧
        ∀ (t : ℕ) (i : Fin n) (X_var Y_var : Ω → EuclideanSpace ℝ (Fin d)),
          MemLp X_var 2 μ → MemLp Y_var 2 μ →
            DependsOnHistory s₀ Ch Cg g t X_var → DependsOnHistory s₀ Ch Cg g t Y_var →
              (∫ ω, ‖g t i ω (X_var ω) - g t i ω (Y_var ω)‖ ^ 2 ∂μ) ≤
                ℓ ^ 2 * ∫ ω, ‖X_var ω - Y_var ω‖ ^ 2 ∂μ := by rfl

namespace IsAdaptedMeanSquaredSmooth

variable {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {s₀ : Ω → MotefState d n}
  {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {μ : Measure Ω} {σ ℓ : ℝ}

/-- The mean-squared smoothness parameter `ℓ` is strictly positive. -/
theorem ell_pos (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) : 0 < ℓ :=
  (isAdaptedMeanSquaredSmooth_iff.1 hMS).1

/-- Client-level expected squared difference bound for `g t i`. -/
theorem integral_norm_sub_sq_le (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ)
    (t : ℕ) (i : Fin n) {X_var Y_var : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X_var 2 μ) (hY : MemLp Y_var 2 μ)
    (hdX : DependsOnHistory s₀ Ch Cg g t X_var) (hdY : DependsOnHistory s₀ Ch Cg g t Y_var) :
    (∫ ω, ‖g t i ω (X_var ω) - g t i ω (Y_var ω)‖ ^ 2 ∂μ) ≤
      ℓ ^ 2 * ∫ ω, ‖X_var ω - Y_var ω‖ ^ 2 ∂μ :=
  (isAdaptedMeanSquaredSmooth_iff.1 hMS).2 t i X_var Y_var hX hY hdX hdY

/-- On a probability space, every time slice `g t` of an `IsAdaptedMeanSquaredSmooth` oracle
satisfies `IsMeanSquaredSmooth`. -/
theorem isMeanSquaredSmooth [IsProbabilityMeasure μ]
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) (t : ℕ) :
    IsMeanSquaredSmooth (g t) μ ℓ := by
  refine isMeanSquaredSmooth_iff.2 ⟨hMS.ell_pos, fun i x y ↦ ?_⟩
  have hx : MemLp (fun _ : Ω ↦ x) 2 μ := memLp_const x
  have hy : MemLp (fun _ : Ω ↦ y) 2 μ := memLp_const y
  have hdx := DependsOnHistory.const (s₀ := s₀) (Ch := Ch) (Cg := Cg) (g := g) (t := t) x
  have hdy := DependsOnHistory.const (s₀ := s₀) (Ch := Ch) (Cg := Cg) (g := g) (t := t) y
  refine ⟨memLp_two_integrable_norm_sq
    ((hG.memLp_stochGrad t i hx hdx).sub (hG.memLp_stochGrad t i hy hdy)), ?_⟩
  simpa [integral_const] using hMS.integral_norm_sub_sq_le t i hx hy hdx hdy

/-- On a probability space, differentiable local objectives `f` under adapted stochastic oracle
and adapted `ℓ`-mean-squared smoothness satisfy `IsLocalSmooth ℓ f gradF`. -/
theorem isLocalSmooth [IsProbabilityMeasure μ]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hderiv : ∀ (i : Fin n) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (f i) (innerSL ℝ (gradF i x)) x)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) :
    IsLocalSmooth ℓ f gradF :=
  (hMS.isMeanSquaredSmooth hG 0).isLocalSmooth_of_isStochasticGradOracle hderiv
    (hG.isStochasticGradOracle 0)

/-- Matrix-level mean-squared smoothness bound
`∫ ω, ‖stochGradMatrix (g t) ω (X₁ ω) - stochGradMatrix (g t) ω (X₂ ω)‖ ^ 2 ∂μ ≤
ℓ ^ 2 * ∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂μ`. -/
theorem integral_frobenius_norm_stochGradMatrix_sub_sq_le
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) (t : ℕ)
    {X₁ X₂ : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hX₁ : MatrixMemLp X₁ μ) (hX₂ : MatrixMemLp X₂ μ)
    (hdX₁ : DependsOnHistory s₀ Ch Cg g t X₁) (hdX₂ : DependsOnHistory s₀ Ch Cg g t X₂) :
    (∫ ω, ‖stochGradMatrix (g t) ω (X₁ ω) - stochGradMatrix (g t) ω (X₂ ω)‖ ^ 2 ∂μ) ≤
      ℓ ^ 2 * ∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂μ := by
  have hg₁ := hG.matrixMemLp_stochGradMatrix t hX₁ hdX₁
  have hg₂ := hG.matrixMemLp_stochGradMatrix t hX₂ hdX₂
  simp_rw [frobenius_norm_sq_eq_sum_colVec]
  rw [integral_finsetSum Finset.univ
    (fun i _ ↦ memLp_two_integrable_norm_sq ((matrixMemLp_iff.1 (hg₁.sub hg₂)) i)),
    integral_finsetSum Finset.univ
    (fun i _ ↦ memLp_two_integrable_norm_sq ((matrixMemLp_iff.1 (hX₁.sub hX₂)) i)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp_rw [colVec_sub, colVec_stochGradMatrix]
  exact hMS.integral_norm_sub_sq_le t i ((matrixMemLp_iff.1 hX₁) i) ((matrixMemLp_iff.1 hX₂) i)
    (hdX₁.comp fun M ↦ colVec M i) (hdX₂.comp fun M ↦ colVec M i)

/-- Client-level variance-reduced centered difference bound
`∫ ω, ‖(g t i ω (X_var ω) - gradF i (X_var ω)) - (g t i ω (Y_var ω) - gradF i (Y_var ω))‖ ^ 2 ∂μ ≤
ℓ ^ 2 * ∫ ω, ‖X_var ω - Y_var ω‖ ^ 2 ∂μ`. -/
theorem integral_norm_centered_sub_sq_le
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ)
    (t : ℕ) (i : Fin n) {X_var Y_var : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X_var 2 μ) (hY : MemLp Y_var 2 μ)
    (hdX : DependsOnHistory s₀ Ch Cg g t X_var) (hdY : DependsOnHistory s₀ Ch Cg g t Y_var) :
    (∫ ω, ‖(g t i ω (X_var ω) - gradF i (X_var ω)) -
        (g t i ω (Y_var ω) - gradF i (Y_var ω))‖ ^ 2 ∂μ) ≤
      ℓ ^ 2 * ∫ ω, ‖X_var ω - Y_var ω‖ ^ 2 ∂μ := by
  set ξ₁ := fun ω : Ω ↦ g t i ω (X_var ω) - gradF i (X_var ω)
  set ξ₂ := fun ω : Ω ↦ g t i ω (Y_var ω) - gradF i (Y_var ω)
  set ξ := fun ω : Ω ↦ ξ₁ ω - ξ₂ ω
  set m := fun ω : Ω ↦ gradF i (X_var ω) - gradF i (Y_var ω)
  have hξ₁ : MemLp ξ₁ 2 μ := hG.memLp_noise t i hX hdX
  have hξ₂ : MemLp ξ₂ 2 μ := hG.memLp_noise t i hY hdY
  have hξ : MemLp ξ 2 μ := hξ₁.sub hξ₂
  have hm : MemLp m 2 μ := (hG.memLp_gradF t i hX hdX).sub (hG.memLp_gradF t i hY hdY)
  have hdm : DependsOnHistory s₀ Ch Cg g t m :=
    DependsOnHistory.comp₂ (hdX.comp (gradF i)) (hdY.comp (gradF i)) (· - ·)
  have hpoint (ω : Ω) : ‖g t i ω (X_var ω) - g t i ω (Y_var ω)‖ ^ 2 =
      (‖ξ ω‖ ^ 2 + 2 * ⟪m ω, ξ ω⟫_ℝ) + ‖m ω‖ ^ 2 := by
    have hsplit : g t i ω (X_var ω) - g t i ω (Y_var ω) = ξ ω + m ω := by
      simp [ξ, ξ₁, ξ₂, m]; abel
    rw [hsplit, norm_add_sq_real, real_inner_comm]
  have hint_ξ := memLp_two_integrable_norm_sq hξ
  have hint_inner := (memLp_two_integrable_inner hm hξ).const_mul 2
  have hint_12 : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2 + 2 * ⟪m ω, ξ ω⟫_ℝ) μ := hint_ξ.add hint_inner
  have hint_m := memLp_two_integrable_norm_sq hm
  have hzero : (∫ ω, 2 * ⟪m ω, ξ ω⟫_ℝ ∂μ) = 0 := by
    rw [integral_const_mul]
    have hsub (ω : Ω) : ⟪m ω, ξ ω⟫_ℝ = ⟪m ω, ξ₁ ω⟫_ℝ - ⟪m ω, ξ₂ ω⟫_ℝ :=
      inner_sub_right (m ω) (ξ₁ ω) (ξ₂ ω)
    simp_rw [hsub]
    rw [integral_sub (memLp_two_integrable_inner hm hξ₁) (memLp_two_integrable_inner hm hξ₂),
      hG.integral_inner_noise_eq_zero t i hX hm hdX hdm,
      hG.integral_inner_noise_eq_zero t i hY hm hdY hdm, sub_self, mul_zero]
  have hint_eq : (∫ ω, ‖g t i ω (X_var ω) - g t i ω (Y_var ω)‖ ^ 2 ∂μ) =
      (∫ ω, ‖ξ ω‖ ^ 2 ∂μ) + ∫ ω, ‖m ω‖ ^ 2 ∂μ := by
    simp_rw [hpoint]
    rw [integral_add hint_12 hint_m, integral_add hint_ξ hint_inner, hzero, add_zero]
  have hm_nonneg : 0 ≤ ∫ ω, ‖m ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  linarith [hMS.integral_norm_sub_sq_le t i hX hY hdX hdY]

/-- Matrix-level variance-reduced centered difference bound. -/
theorem integral_frobenius_norm_centered_sub_sq_le
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) (t : ℕ)
    {X₁ X₂ : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hX₁ : MatrixMemLp X₁ μ) (hX₂ : MatrixMemLp X₂ μ)
    (hdX₁ : DependsOnHistory s₀ Ch Cg g t X₁) (hdX₂ : DependsOnHistory s₀ Ch Cg g t X₂) :
    (∫ ω, ‖(stochGradMatrix (g t) ω (X₁ ω) - gradMatrix gradF (X₁ ω)) -
        (stochGradMatrix (g t) ω (X₂ ω) - gradMatrix gradF (X₂ ω))‖ ^ 2 ∂μ) ≤
      ℓ ^ 2 * ∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂μ := by
  have hΔ := ((hG.matrixMemLp_stochGradMatrix t hX₁ hdX₁).sub
    (hG.matrixMemLp_gradMatrix t hX₁ hdX₁)).sub
    ((hG.matrixMemLp_stochGradMatrix t hX₂ hdX₂).sub (hG.matrixMemLp_gradMatrix t hX₂ hdX₂))
  simp_rw [frobenius_norm_sq_eq_sum_colVec]
  rw [integral_finsetSum Finset.univ
      (fun i _ ↦ memLp_two_integrable_norm_sq ((matrixMemLp_iff.1 hΔ) i)),
    integral_finsetSum Finset.univ
      (fun i _ ↦ memLp_two_integrable_norm_sq ((matrixMemLp_iff.1 (hX₁.sub hX₂)) i)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp_rw [colVec_sub, colVec_stochGradMatrix, colVec_gradMatrix]
  exact hMS.integral_norm_centered_sub_sq_le hG t i ((matrixMemLp_iff.1 hX₁) i)
    ((matrixMemLp_iff.1 hX₂) i) (hdX₁.comp fun M ↦ colVec M i) (hdX₂.comp fun M ↦ colVec M i)

/-- Column-sum variance-reduced centered difference bound (Appendix C, lines 1443–1448). -/
theorem integral_norm_sumCols_centered_sub_sq_le
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hMS : IsAdaptedMeanSquaredSmooth s₀ Ch Cg g μ ℓ) (t : ℕ)
    {X₁ X₂ : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hX₁ : MatrixMemLp X₁ μ) (hX₂ : MatrixMemLp X₂ μ)
    (hdX₁ : DependsOnHistory s₀ Ch Cg g t X₁) (hdX₂ : DependsOnHistory s₀ Ch Cg g t X₂) :
    (∫ ω, ‖sumCols ((stochGradMatrix (g t) ω (X₁ ω) - gradMatrix gradF (X₁ ω)) -
        (stochGradMatrix (g t) ω (X₂ ω) - gradMatrix gradF (X₂ ω)))‖ ^ 2 ∂μ) ≤
      ℓ ^ 2 * ∫ ω, ‖X₁ ω - X₂ ω‖ ^ 2 ∂μ := by
  set Δ := fun ω : Ω ↦ (stochGradMatrix (g t) ω (X₁ ω) - gradMatrix gradF (X₁ ω)) -
    (stochGradMatrix (g t) ω (X₂ ω) - gradMatrix gradF (X₂ ω))
  have hΔ : MatrixMemLp Δ μ := ((hG.matrixMemLp_stochGradMatrix t hX₁ hdX₁).sub
    (hG.matrixMemLp_gradMatrix t hX₁ hdX₁)).sub
    ((hG.matrixMemLp_stochGradMatrix t hX₂ hdX₂).sub (hG.matrixMemLp_gradMatrix t hX₂ hdX₂))
  have h_eq : (∫ ω, ‖sumCols (Δ ω)‖ ^ 2 ∂μ) = ∫ ω, ‖Δ ω‖ ^ 2 ∂μ := by
    simp_rw [sumCols_def, frobenius_norm_sq_eq_sum_colVec]
    rw [integral_norm_sum_sq_eq_of_ortho (fun i ω ↦ colVec (Δ ω) i) (matrixMemLp_iff.1 hΔ)]
    · exact (integral_finsetSum Finset.univ
        (fun i _ ↦ memLp_two_integrable_norm_sq ((matrixMemLp_iff.1 hΔ) i))).symm
    · intro i j hij
      set a₁ := fun ω : Ω ↦ g t i ω (colVec (X₁ ω) i) - gradF i (colVec (X₁ ω) i)
      set a₂ := fun ω : Ω ↦ g t i ω (colVec (X₂ ω) i) - gradF i (colVec (X₂ ω) i)
      set b₁ := fun ω : Ω ↦ g t j ω (colVec (X₁ ω) j) - gradF j (colVec (X₁ ω) j)
      set b₂ := fun ω : Ω ↦ g t j ω (colVec (X₂ ω) j) - gradF j (colVec (X₂ ω) j)
      have ha₁ : MemLp a₁ 2 μ :=
        hG.memLp_noise t i ((matrixMemLp_iff.1 hX₁) i) (hdX₁.comp fun M ↦ colVec M i)
      have ha₂ : MemLp a₂ 2 μ :=
        hG.memLp_noise t i ((matrixMemLp_iff.1 hX₂) i) (hdX₂.comp fun M ↦ colVec M i)
      have hb₁ : MemLp b₁ 2 μ :=
        hG.memLp_noise t j ((matrixMemLp_iff.1 hX₁) j) (hdX₁.comp fun M ↦ colVec M j)
      have hb₂ : MemLp b₂ 2 μ :=
        hG.memLp_noise t j ((matrixMemLp_iff.1 hX₂) j) (hdX₂.comp fun M ↦ colVec M j)
      have h_inner (ω : Ω) : ⟪colVec (Δ ω) i, colVec (Δ ω) j⟫_ℝ =
          (⟪a₁ ω, b₁ ω⟫_ℝ - ⟪a₁ ω, b₂ ω⟫_ℝ) - (⟪a₂ ω, b₁ ω⟫_ℝ - ⟪a₂ ω, b₂ ω⟫_ℝ) := by
        simp only [Δ, colVec_sub, colVec_stochGradMatrix, colVec_gradMatrix]
        rw [inner_sub_left, inner_sub_right (a₁ ω) (b₁ ω) (b₂ ω),
          inner_sub_right (a₂ ω) (b₁ ω) (b₂ ω)]
      simp_rw [h_inner]
      have hi11 := memLp_two_integrable_inner ha₁ hb₁
      have hi12 := memLp_two_integrable_inner ha₁ hb₂
      have hi21 := memLp_two_integrable_inner ha₂ hb₁
      have hi22 := memLp_two_integrable_inner ha₂ hb₂
      have hsub1 : Integrable (fun ω ↦ ⟪a₁ ω, b₁ ω⟫_ℝ - ⟪a₁ ω, b₂ ω⟫_ℝ) μ := hi11.sub hi12
      have hsub2 : Integrable (fun ω ↦ ⟪a₂ ω, b₁ ω⟫_ℝ - ⟪a₂ ω, b₂ ω⟫_ℝ) μ := hi21.sub hi22
      rw [integral_sub hsub1 hsub2, integral_sub hi11 hi12, integral_sub hi21 hi22,
        hG.integral_inner_noise_ne_eq_zero t hij ((matrixMemLp_iff.1 hX₁) i)
          ((matrixMemLp_iff.1 hX₁) j) (hdX₁.comp fun M ↦ colVec M i)
          (hdX₁.comp fun M ↦ colVec M j),
        hG.integral_inner_noise_ne_eq_zero t hij ((matrixMemLp_iff.1 hX₁) i)
          ((matrixMemLp_iff.1 hX₂) j) (hdX₁.comp fun M ↦ colVec M i)
          (hdX₂.comp fun M ↦ colVec M j),
        hG.integral_inner_noise_ne_eq_zero t hij ((matrixMemLp_iff.1 hX₂) i)
          ((matrixMemLp_iff.1 hX₁) j) (hdX₂.comp fun M ↦ colVec M i)
          (hdX₁.comp fun M ↦ colVec M j),
        hG.integral_inner_noise_ne_eq_zero t hij ((matrixMemLp_iff.1 hX₂) i)
          ((matrixMemLp_iff.1 hX₂) j) (hdX₂.comp fun M ↦ colVec M i)
          (hdX₂.comp fun M ↦ colVec M j)]
      ring
  rw [h_eq]
  exact hMS.integral_frobenius_norm_centered_sub_sq_le hG t hX₁ hX₂ hdX₁ hdX₂

end IsAdaptedMeanSquaredSmooth

end MeanSquaredSmooth

/-! ### `L^2(μ)` preservation and smoothness integrability along trajectories -/

section TrajectoryMemLpAndSmoothness

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- `trackingStep` preserves `StateMemLp` under adapted contractive compressors when `M_next`
is `MatrixMemLp` and the compression inputs satisfy the respective adaptedness predicates. -/
theorem StateMemLp.trackingStep {μ : Measure Ω} {α : ℝ}
    {Ch Cg : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ah Ag : ℕ → (Ω → EuclideanSpace ℝ (Fin d)) → Prop}
    (hCh : IsAdaptedContractiveCompressor Ch μ Ah α)
    (hCg : IsAdaptedContractiveCompressor Cg μ Ag α)
    (γ η : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (t : ℕ)
    {M_next : Ω → Matrix (Fin d) (Fin n) ℝ} {S : Ω → MotefState d n}
    (hM : MatrixMemLp M_next μ) (hS : StateMemLp S μ)
    (haH : ∀ i : Fin n,
      Ah t (fun ω ↦ colVec (Papers.arxiv_2405_20114.nextX γ η W (S ω) - (S ω).H) i))
    (haG : ∀ i : Fin n,
      Ag t (fun ω ↦ colVec (((S ω).V + γ • ((S ω).G * (W - 1)) + M_next ω - (S ω).M) -
        (S ω).G) i)) :
    StateMemLp (fun ω ↦
      Papers.arxiv_2405_20114.trackingStep γ η W (Ch t) (Cg t) (M_next ω) ω (S ω)) μ := by
  have hX' : MatrixMemLp
      (fun ω ↦ Papers.arxiv_2405_20114.nextX γ η W (S ω)) μ := hS.nextX γ η W
  have hH' : MatrixMemLp (fun ω ↦
      (S ω).H + compressMatrix (Ch t) ω (Papers.arxiv_2405_20114.nextX γ η W (S ω) - (S ω).H))
      μ :=
    hS.H.add (matrixMemLp_iff.2 fun i ↦
      hCh.memLp_colVec_compressMatrix t (matrixMemLp_iff.1 (hX'.sub hS.H)) haH i)
  have hV' : MatrixMemLp (fun ω ↦
      (S ω).V + γ • ((S ω).G * (W - 1)) + M_next ω - (S ω).M) μ :=
    ((hS.V.add ((hS.G.mul_const (W - 1)).smul γ)).add hM).sub hS.M
  have hG' : MatrixMemLp (fun ω ↦
      (S ω).G + compressMatrix (Cg t) ω
        (((S ω).V + γ • ((S ω).G * (W - 1)) + M_next ω - (S ω).M) - (S ω).G)) μ :=
    hS.G.add (matrixMemLp_iff.2 fun i ↦
      hCg.memLp_colVec_compressMatrix t (matrixMemLp_iff.1 (hV'.sub hS.G)) haG i)
  rw [stateMemLp_iff]
  simp_rw [trackingStep_X, trackingStep_H, trackingStep_M, trackingStep_V, trackingStep_G]
  exact ⟨hX', hH', hM, hV', hG'⟩

/-- Every iterate `motefIter γ η lmb W Ch Cg g s₀ t` satisfies `StateMemLp`. -/
theorem stateMemLp_motefIter {μ : Measure Ω} {α σ : ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hs₀ : StateMemLp s₀ μ) (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    StateMemLp (motefIter γ η lmb W Ch Cg g s₀ t) μ := by
  induction t with
  | zero =>
    have h0 : motefIter γ η lmb W Ch Cg g s₀ 0 = s₀ := funext (motefIter_zero _ _ _ _ _ _ _ _)
    rwa [h0]
  | succ t ih =>
    have hdS := dependsOnHistory_motefIter γ η lmb W Ch Cg g s₀ t
    have hX' := ih.nextX γ η W
    have hdX' := hdS.comp (nextX γ η W)
    have hM' := (ih.M.smul (1 - lmb)).add
      ((hG.matrixMemLp_stochGradMatrix t hX' hdX').smul lmb)
    have haH : ∀ i : Fin n, DependsOnHistory s₀ Ch Cg g t
        (fun ω ↦ colVec (nextX γ η W (motefIter γ η lmb W Ch Cg g s₀ t ω) -
          (motefIter γ η lmb W Ch Cg g s₀ t ω).H) i) :=
      fun i ↦ ((hdX'.comp₂ (hdS.comp MotefState.H) (· - ·)).comp fun M ↦ colVec M i)
    have haG : ∀ i : Fin n, DependsOnPostGradHistory s₀ Ch Cg g t
        (fun ω ↦ colVec (((motefIter γ η lmb W Ch Cg g s₀ t ω).V +
          γ • ((motefIter γ η lmb W Ch Cg g s₀ t ω).G * (W - 1)) +
          ((1 - lmb) • (motefIter γ η lmb W Ch Cg g s₀ t ω).M +
            lmb • stochGradMatrix (g t) ω
              (nextX γ η W (motefIter γ η lmb W Ch Cg g s₀ t ω))) -
          (motefIter γ η lmb W Ch Cg g s₀ t ω).M) -
          (motefIter γ η lmb W Ch Cg g s₀ t ω).G) i) :=
      fun i ↦ (dependsOnPostGradHistory_motefIter_V_succ_sub_G γ η lmb W Ch Cg g s₀ t).comp
        fun M ↦ colVec M i
    have hsuc : motefIter γ η lmb W Ch Cg g s₀ (t + 1) = fun ω ↦
        trackingStep γ η W (Ch t) (Cg t)
          ((1 - lmb) • (motefIter γ η lmb W Ch Cg g s₀ t ω).M +
            lmb • stochGradMatrix (g t) ω (nextX γ η W (motefIter γ η lmb W Ch Cg g s₀ t ω)))
          ω (motefIter γ η lmb W Ch Cg g s₀ t ω) := by
      funext ω; rw [motefIter_succ, motefStep_def]
    rw [hsuc]
    exact ih.trackingStep hCh hCg γ η W t hM' haH haG

/-- Every iterate `motefVRIter γ η lmb W Ch Cg g s₀ t` satisfies `StateMemLp`. -/
theorem stateMemLp_motefVRIter {μ : Measure Ω} {α σ : ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ch Cg g : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s₀ : Ω → MotefState d n}
    (hCh : IsAdaptedContractiveCompressor Ch μ (DependsOnHistory s₀ Ch Cg g) α)
    (hCg : IsAdaptedContractiveCompressor Cg μ (DependsOnPostGradHistory s₀ Ch Cg g) α)
    (hG : IsAdaptedStochasticGradOracle gradF s₀ Ch Cg g μ σ)
    (hs₀ : StateMemLp s₀ μ) (γ η lmb : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    StateMemLp (motefVRIter γ η lmb W Ch Cg g s₀ t) μ := by
  induction t with
  | zero =>
    have h0 : motefVRIter γ η lmb W Ch Cg g s₀ 0 = s₀ :=
      funext (motefVRIter_zero _ _ _ _ _ _ _ _)
    rwa [h0]
  | succ t ih =>
    have hdS := dependsOnHistory_motefVRIter γ η lmb W Ch Cg g s₀ t
    have hX' := ih.nextX γ η W
    have hdX' := hdS.comp (nextX γ η W)
    have hdX := hdS.comp MotefState.X
    have hM' := (hG.matrixMemLp_stochGradMatrix t hX' hdX').add
      ((ih.M.sub (hG.matrixMemLp_stochGradMatrix t ih.X hdX)).smul (1 - lmb))
    have haH : ∀ i : Fin n, DependsOnHistory s₀ Ch Cg g t
        (fun ω ↦ colVec (nextX γ η W (motefVRIter γ η lmb W Ch Cg g s₀ t ω) -
          (motefVRIter γ η lmb W Ch Cg g s₀ t ω).H) i) :=
      fun i ↦ ((hdX'.comp₂ (hdS.comp MotefState.H) (· - ·)).comp fun M ↦ colVec M i)
    have haG : ∀ i : Fin n, DependsOnPostGradHistory s₀ Ch Cg g t
        (fun ω ↦ colVec (((motefVRIter γ η lmb W Ch Cg g s₀ t ω).V +
          γ • ((motefVRIter γ η lmb W Ch Cg g s₀ t ω).G * (W - 1)) +
          (stochGradMatrix (g t) ω
            (nextX γ η W (motefVRIter γ η lmb W Ch Cg g s₀ t ω)) +
            (1 - lmb) • ((motefVRIter γ η lmb W Ch Cg g s₀ t ω).M -
              stochGradMatrix (g t) ω (motefVRIter γ η lmb W Ch Cg g s₀ t ω).X)) -
          (motefVRIter γ η lmb W Ch Cg g s₀ t ω).M) -
          (motefVRIter γ η lmb W Ch Cg g s₀ t ω).G) i) :=
      fun i ↦ (dependsOnPostGradHistory_motefVRIter_V_succ_sub_G γ η lmb W Ch Cg g s₀ t).comp
        fun M ↦ colVec M i
    have hsuc : motefVRIter γ η lmb W Ch Cg g s₀ (t + 1) = fun ω ↦
        trackingStep γ η W (Ch t) (Cg t)
          (stochGradMatrix (g t) ω (nextX γ η W (motefVRIter γ η lmb W Ch Cg g s₀ t ω)) +
            (1 - lmb) • ((motefVRIter γ η lmb W Ch Cg g s₀ t ω).M -
              stochGradMatrix (g t) ω (motefVRIter γ η lmb W Ch Cg g s₀ t ω).X))
          ω (motefVRIter γ η lmb W Ch Cg g s₀ t ω) := by
      funext ω; rw [motefVRIter_succ, motefVRStep_def]
    rw [hsuc]
    exact ih.trackingStep hCh hCg γ η W t hM' haH haG

/-- Under `IsLocalSmooth L f gradF`, `globalGrad gradF (X ·)` belongs to `L^2(μ)` whenever
`X ∈ L^2(μ)` on a finite measure space. -/
theorem IsLocalSmooth.memLp_globalGrad [NeZero n] {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : IsLocalSmooth L f gradF) {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : MemLp X 2 μ) :
    MemLp (fun ω ↦ globalGrad gradF (X ω)) 2 μ := by
  have hsmooth := hL.hasLipschitzGrad_globalObj
  have hcont : Continuous (globalGrad gradF) := by
    rw [continuous_iff_continuousAt]
    intro x
    refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
    have hL1 : 0 < L + 1 := by linarith [hL.pos]
    refine ⟨ε / (L + 1), div_pos hε hL1, fun {y} hy ↦ ?_⟩
    have hlip := hsmooth.lipschitz y x
    rw [dist_eq_norm] at hy ⊢
    calc ‖globalGrad gradF y - globalGrad gradF x‖ ≤ L * ‖y - x‖ := hlip
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL.nonneg
      _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε hL1]
      _ = ε := mul_div_cancel₀ ε hL1.ne'
  refine (memLp_two_iff_integrable_sq_norm
    (hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable)).2 ?_
  have hint_dom : Integrable
      (fun ω ↦ 2 * ‖globalGrad gradF 0‖ ^ 2 + 2 * L ^ 2 * ‖X ω‖ ^ 2) μ :=
    (integrable_const _).add ((memLp_two_integrable_norm_sq hX).const_mul _)
  refine Integrable.mono' hint_dom
    ((hcont.comp_aestronglyMeasurable hX.aestronglyMeasurable).norm.pow 2) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖globalGrad gradF (X ω)‖ ≤ ‖globalGrad gradF 0‖ + L * ‖X ω‖ := by
    have h1 := norm_sub_norm_le (globalGrad gradF (X ω)) (globalGrad gradF 0)
    have h2 := hsmooth.lipschitz (X ω) 0
    rw [sub_zero] at h2
    linarith
  have hsq : ‖globalGrad gradF (X ω)‖ ^ 2 ≤ (‖globalGrad gradF 0‖ + L * ‖X ω‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : (‖globalGrad gradF 0‖ + L * ‖X ω‖) ^ 2 ≤
      2 * ‖globalGrad gradF 0‖ ^ 2 + 2 * L ^ 2 * ‖X ω‖ ^ 2 := by
    have hs : 0 ≤ (‖globalGrad gradF 0‖ - L * ‖X ω‖) ^ 2 := sq_nonneg _
    nlinarith
  exact hsq.trans h2

/-- Under `IsLocalSmooth L f gradF`, `gradMatrix gradF (X ·)` satisfies `MatrixMemLp` whenever
`X` satisfies `MatrixMemLp` on a finite measure space. -/
theorem IsLocalSmooth.matrixMemLp_gradMatrix {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : IsLocalSmooth L f gradF) {X : Ω → Matrix (Fin d) (Fin n) ℝ} (hX : MatrixMemLp X μ) :
    MatrixMemLp (fun ω ↦ gradMatrix gradF (X ω)) μ := by
  rw [matrixMemLp_iff]
  intro i
  simp_rw [colVec_gradMatrix]
  have hXi := (matrixMemLp_iff.1 hX) i
  have hcont : Continuous (gradF i) := by
    rw [continuous_iff_continuousAt]
    intro x
    refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
    have hL1 : 0 < L + 1 := by linarith [hL.pos]
    refine ⟨ε / (L + 1), div_pos hε hL1, fun {y} hy ↦ ?_⟩
    have hlip := hL.lipschitz i y x
    rw [dist_eq_norm] at hy ⊢
    calc ‖gradF i y - gradF i x‖ ≤ L * ‖y - x‖ := hlip
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL.nonneg
      _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε hL1]
      _ = ε := mul_div_cancel₀ ε hL1.ne'
  refine (memLp_two_iff_integrable_sq_norm
    (hcont.comp_aestronglyMeasurable hXi.aestronglyMeasurable)).2 ?_
  have hint_dom : Integrable
      (fun ω ↦ 2 * ‖gradF i 0‖ ^ 2 + 2 * L ^ 2 * ‖colVec (X ω) i‖ ^ 2) μ :=
    (integrable_const _).add ((memLp_two_integrable_norm_sq hXi).const_mul _)
  refine Integrable.mono' hint_dom
    ((hcont.comp_aestronglyMeasurable hXi.aestronglyMeasurable).norm.pow 2) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖gradF i (colVec (X ω) i)‖ ≤ ‖gradF i 0‖ + L * ‖colVec (X ω) i‖ := by
    have h1 := norm_sub_norm_le (gradF i (colVec (X ω) i)) (gradF i 0)
    have h2 := hL.lipschitz i (colVec (X ω) i) 0
    rw [sub_zero] at h2
    linarith
  have hsq : ‖gradF i (colVec (X ω) i)‖ ^ 2 ≤ (‖gradF i 0‖ + L * ‖colVec (X ω) i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : (‖gradF i 0‖ + L * ‖colVec (X ω) i‖) ^ 2 ≤
      2 * ‖gradF i 0‖ ^ 2 + 2 * L ^ 2 * ‖colVec (X ω) i‖ ^ 2 := by
    have hs : 0 ≤ (‖gradF i 0‖ - L * ‖colVec (X ω) i‖) ^ 2 := sq_nonneg _
    nlinarith
  exact hsq.trans h2

/-- Under `IsLocalSmooth L f gradF`, `globalObj f (X ·) - fStar` is Bochner integrable whenever
`X ∈ L^2(μ)` on a finite measure space. -/
theorem IsLocalSmooth.integrable_globalObj_sub [NeZero n] {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hL : IsLocalSmooth L f gradF) (fStar : ℝ) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : MemLp X 2 μ) :
    Integrable (fun ω ↦ globalObj f (X ω) - fStar) μ := by
  have hsmooth := hL.hasLipschitzGrad_globalObj
  have hcont : Continuous (globalObj f) :=
    continuous_iff_continuousAt.2 fun x ↦ (hsmooth.hasFDerivAt x).continuousAt
  have hX1 : Integrable (fun ω ↦ ‖X ω‖) μ := (hX.integrable one_le_two).norm
  have hdom : Integrable (fun ω ↦
      |globalObj f 0 - fStar| + ‖globalGrad gradF 0‖ * ‖X ω‖ + (3 * L / 2) * ‖X ω‖ ^ 2) μ :=
    ((integrable_const _).add (hX1.const_mul _)).add
      ((memLp_two_integrable_norm_sq hX).const_mul _)
  refine Integrable.mono' hdom
    (((hcont.sub continuous_const).comp_aestronglyMeasurable hX.aestronglyMeasurable)) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs]
  have hup := hsmooth.apply_le_add_inner_add_div_norm_sq 0 (X ω)
  have hlo := hsmooth.apply_le_add_inner_add_div_norm_sq (X ω) 0
  rw [sub_zero] at hup
  rw [zero_sub] at hlo
  have hcs0 : |⟪globalGrad gradF 0, X ω⟫_ℝ| ≤ ‖globalGrad gradF 0‖ * ‖X ω‖ :=
    abs_real_inner_le_norm _ _
  have hcsx : |⟪globalGrad gradF (X ω), -X ω⟫_ℝ| ≤ ‖globalGrad gradF (X ω)‖ * ‖X ω‖ := by
    simpa [norm_neg] using abs_real_inner_le_norm (globalGrad gradF (X ω)) (-X ω)
  have hglip : ‖globalGrad gradF (X ω)‖ ≤ ‖globalGrad gradF 0‖ + L * ‖X ω‖ := by
    have h1 := norm_sub_norm_le (globalGrad gradF (X ω)) (globalGrad gradF 0)
    have h2 := hsmooth.lipschitz (X ω) 0
    rw [sub_zero] at h2
    linarith
  have hx_mul : ‖globalGrad gradF (X ω)‖ * ‖X ω‖ ≤
      ‖globalGrad gradF 0‖ * ‖X ω‖ + L * ‖X ω‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hglip (norm_nonneg _)).trans_eq (by ring)
  have habs_diff : |globalObj f (X ω) - globalObj f 0| ≤
      ‖globalGrad gradF 0‖ * ‖X ω‖ + (3 * L / 2) * ‖X ω‖ ^ 2 := by
    rw [abs_le]
    have hsq_neg : ‖-X ω‖ ^ 2 = ‖X ω‖ ^ 2 := by simp
    have hL_nonneg : 0 ≤ L * ‖X ω‖ ^ 2 := mul_nonneg hL.nonneg (sq_nonneg _)
    rw [hsq_neg] at hlo
    constructor <;> linarith [(abs_le.1 hcs0).1, (abs_le.1 hcs0).2,
      (abs_le.1 hcsx).1, (abs_le.1 hcsx).2]
  have htri : |globalObj f (X ω) - fStar| ≤
      |globalObj f 0 - fStar| + |globalObj f (X ω) - globalObj f 0| := by
    calc |globalObj f (X ω) - fStar|
        = |(globalObj f (X ω) - globalObj f 0) + (globalObj f 0 - fStar)| := by ring_nf
      _ ≤ |globalObj f (X ω) - globalObj f 0| + |globalObj f 0 - fStar| := abs_add_le _ _
      _ = |globalObj f 0 - fStar| + |globalObj f (X ω) - globalObj f 0| := add_comm _ _
  linarith

end TrajectoryMemLpAndSmoothness

/-! ### Initial mini-batch state with `B_init` samples -/

section InitialBatchState

section InitialBatchDefs

variable {d n : ℕ} {Ω : Type*}

/-- Mini-batch stochastic gradient matrix averaged over `B_init` independent oracle calls. -/
def batchAvgGradMatrix (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  (B_init : ℝ)⁻¹ • ∑ b : Fin B_init, stochGradMatrix (g_init b) ω X

/-- Defining formula for `batchAvgGradMatrix`. -/
theorem batchAvgGradMatrix_def (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (X : Matrix (Fin d) (Fin n) ℝ) :
    batchAvgGradMatrix B_init g_init ω X =
      (B_init : ℝ)⁻¹ • ∑ b : Fin B_init, stochGradMatrix (g_init b) ω X := by rfl

/-- Column evaluation of `batchAvgGradMatrix`. -/
@[simp, grind =] theorem colVec_batchAvgGradMatrix (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    colVec (batchAvgGradMatrix B_init g_init ω X) i =
      (B_init : ℝ)⁻¹ • ∑ b : Fin B_init, g_init b i ω (colVec X i) := by
  have hsum : ∀ (s : Finset (Fin B_init)) (F : Fin B_init → Matrix (Fin d) (Fin n) ℝ),
      colVec (∑ b ∈ s, F b) i = ∑ b ∈ s, colVec (F b) i := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [batchAvgGradMatrix_def, colVec_smul, hsum]
  simp only [colVec_stochGradMatrix]

/-- Initial algorithmic state `s₀(ω)` at consensus `X^0 = H^0 = x₀ 1ᵀ` and mini-batch gradient
average `M^0 = V^0 = G^0 = batchAvgGradMatrix B_init g_init ω (replicateCol x₀)`. -/
def batchInitState (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) : MotefState d n :=
  let X₀ := replicateCol x₀
  let M₀ := batchAvgGradMatrix B_init g_init ω X₀
  ⟨X₀, X₀, M₀, M₀, M₀⟩

/-- Defining formula for `batchInitState`. -/
theorem batchInitState_def (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    batchInitState B_init g_init x₀ ω =
      ⟨replicateCol x₀, replicateCol x₀,
        batchAvgGradMatrix B_init g_init ω (replicateCol x₀),
        batchAvgGradMatrix B_init g_init ω (replicateCol x₀),
        batchAvgGradMatrix B_init g_init ω (replicateCol x₀)⟩ := by rfl

/-- `X`-component of `batchInitState`. -/
@[simp, grind =] theorem batchInitState_X (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (batchInitState B_init g_init x₀ ω).X = replicateCol x₀ := by rfl

/-- `H`-component of `batchInitState`. -/
@[simp, grind =] theorem batchInitState_H (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (batchInitState B_init g_init x₀ ω).H = replicateCol x₀ := by rfl

/-- `M`-component of `batchInitState`. -/
@[simp, grind =] theorem batchInitState_M (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (batchInitState B_init g_init x₀ ω).M =
      batchAvgGradMatrix B_init g_init ω (replicateCol x₀) := by rfl

/-- `V`-component of `batchInitState`. -/
@[simp, grind =] theorem batchInitState_V (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (batchInitState B_init g_init x₀ ω).V =
      batchAvgGradMatrix B_init g_init ω (replicateCol x₀) := by rfl

/-- `G`-component of `batchInitState`. -/
@[simp, grind =] theorem batchInitState_G (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    (batchInitState B_init g_init x₀ ω).G =
      batchAvgGradMatrix B_init g_init ω (replicateCol x₀) := by rfl

/-- `batchInitState` satisfies the initial gradient-tracking invariant `avgCol V^0 = avgCol M^0`. -/
theorem avgCol_batchInitState_V_eq_M (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    avgCol (batchInitState B_init g_init x₀ ω).V =
      avgCol (batchInitState B_init g_init x₀ ω).M := by rfl

end InitialBatchDefs

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Independent `B_init`-sample initial stochastic gradient oracle family: each draw satisfies
`IsStochasticGradOracle gradF (g_init b) μ σ` and distinct `(b, i)` noise vectors are pairwise
orthogonal in `L^2(μ)`. -/
def IsInitBatchGradOracle (B_init : ℕ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    (∀ b : Fin B_init, IsStochasticGradOracle gradF (g_init b) μ σ) ∧
    ∀ (b₁ b₂ : Fin B_init) (i₁ i₂ : Fin n), (b₁, i₁) ≠ (b₂, i₂) →
      ∀ x : EuclideanSpace ℝ (Fin d),
        (∫ ω, ⟪g_init b₁ i₁ ω x - gradF i₁ x, g_init b₂ i₂ ω x - gradF i₂ x⟫_ℝ ∂μ) = 0

/-- Defining formula for `IsInitBatchGradOracle`. -/
theorem isInitBatchGradOracle_def (B_init : ℕ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (σ : ℝ) :
    IsInitBatchGradOracle B_init gradF g_init μ σ =
      (0 ≤ σ ∧
        (∀ b : Fin B_init, IsStochasticGradOracle gradF (g_init b) μ σ) ∧
        ∀ (b₁ b₂ : Fin B_init) (i₁ i₂ : Fin n), (b₁, i₁) ≠ (b₂, i₂) →
          ∀ x : EuclideanSpace ℝ (Fin d),
            (∫ ω, ⟪g_init b₁ i₁ ω x - gradF i₁ x, g_init b₂ i₂ ω x - gradF i₂ x⟫_ℝ ∂μ) = 0) := by
  rfl

/-- Unfolding equivalence for `IsInitBatchGradOracle`. -/
@[simp, grind =] theorem isInitBatchGradOracle_iff {B_init : ℕ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} {σ : ℝ} :
    IsInitBatchGradOracle B_init gradF g_init μ σ ↔
      0 ≤ σ ∧
        (∀ b : Fin B_init, IsStochasticGradOracle gradF (g_init b) μ σ) ∧
        ∀ (b₁ b₂ : Fin B_init) (i₁ i₂ : Fin n), (b₁, i₁) ≠ (b₂, i₂) →
          ∀ x : EuclideanSpace ℝ (Fin d),
            (∫ ω, ⟪g_init b₁ i₁ ω x - gradF i₁ x, g_init b₂ i₂ ω x - gradF i₂ x⟫_ℝ ∂μ) = 0 := by
  rfl

/-- `batchInitState` satisfies `StateMemLp` on any finite measure space under
`IsInitBatchGradOracle`. -/
theorem stateMemLp_batchInitState {B_init : ℕ} {μ : Measure Ω} [IsFiniteMeasure μ]
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ} (hInit : IsInitBatchGradOracle B_init gradF g_init μ σ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    StateMemLp (batchInitState B_init g_init x₀) μ := by
  have hM : MatrixMemLp
      (fun ω ↦ batchAvgGradMatrix B_init g_init ω (replicateCol x₀)) μ := by
    rw [matrixMemLp_iff]
    intro i
    simp_rw [colVec_batchAvgGradMatrix, colVec_replicateCol]
    refine MemLp.const_smul (memLp_finsetSum Finset.univ fun b _ ↦ ?_) (B_init : ℝ)⁻¹
    exact ((isStochasticGradOracle_iff.1 ((isInitBatchGradOracle_iff.1 hInit).2.1 b)).2 i x₀).1
  have hX : MatrixMemLp (fun _ : Ω ↦ replicateCol (n := n) x₀) μ := by
    rw [matrixMemLp_iff]
    intro i; simp_rw [colVec_replicateCol]; exact memLp_const x₀
  exact stateMemLp_iff.2 ⟨hX, hX, hM, hM, hM⟩

/-- `Omega1_err` vanishes at time `0` for `batchInitState`. -/
theorem Omega1_err_batchInitState_zero (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (μ : Measure Ω)
    {S : ℕ → Ω → MotefState d n} (h0 : ∀ ω, S 0 ω = batchInitState B_init g_init x₀ ω) :
    Omega1_err μ S 0 = 0 := by
  simp [Omega1_err_def, h0]

/-- `Omega2_err` vanishes at time `0` for `batchInitState`. -/
theorem Omega2_err_batchInitState_zero (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (μ : Measure Ω)
    {S : ℕ → Ω → MotefState d n} (h0 : ∀ ω, S 0 ω = batchInitState B_init g_init x₀ ω) :
    Omega2_err μ S 0 = 0 := by
  simp [Omega2_err_def, h0]

/-- `Omega3_err` vanishes at time `0` for `batchInitState` when `n ≠ 0`. -/
theorem Omega3_err_batchInitState_zero [NeZero n] (B_init : ℕ)
    (g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (μ : Measure Ω)
    {S : ℕ → Ω → MotefState d n} (h0 : ∀ ω, S 0 ω = batchInitState B_init g_init x₀ ω) :
    Omega3_err μ S 0 = 0 := by
  simp [Omega3_err_def, h0]

/-- Initial Frobenius momentum error bound `G̃^0 ≤ n * σ ^ 2 / B_init`. -/
theorem tildeG_err_batchInitState_le {B_init : ℕ} [NeZero B_init]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ} (hInit : IsInitBatchGradOracle B_init gradF g_init μ σ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {S : ℕ → Ω → MotefState d n}
    (h0 : ∀ ω, S 0 ω = batchInitState B_init g_init x₀ ω) :
    tildeG_err gradF μ S 0 ≤ (n : ℝ) * σ ^ 2 / (B_init : ℝ) := by
  have hB_pos : (0 : ℝ) < B_init := Nat.cast_pos.2 (NeZero.pos B_init)
  have hInit' := isInitBatchGradOracle_iff.1 hInit
  have hnoise (b : Fin B_init) (i : Fin n) :
      MemLp (fun ω ↦ g_init b i ω x₀ - gradF i x₀) 2 μ :=
    ((isStochasticGradOracle_iff.1 (hInit'.2.1 b)).2 i x₀).1.sub (memLp_const (gradF i x₀))
  have hcol_int (i : Fin n) : Integrable (fun ω ↦
      ‖gradF i x₀ - (B_init : ℝ)⁻¹ • ∑ b : Fin B_init, g_init b i ω x₀‖ ^ 2) μ :=
    memLp_two_integrable_norm_sq ((memLp_const (gradF i x₀)).sub
      (MemLp.const_smul (memLp_finsetSum Finset.univ fun b _ ↦
        ((isStochasticGradOracle_iff.1 (hInit'.2.1 b)).2 i x₀).1) (B_init : ℝ)⁻¹))
  have h_eq : tildeG_err gradF μ S 0 =
      ∑ i : Fin n, ∫ ω,
        ‖gradF i x₀ - (B_init : ℝ)⁻¹ • ∑ b : Fin B_init, g_init b i ω x₀‖ ^ 2 ∂μ := by
    rw [tildeG_err_def]
    simp_rw [h0, frobenius_norm_sq_eq_sum_colVec, colVec_sub, colVec_gradMatrix,
      batchInitState_X, batchInitState_M, colVec_batchAvgGradMatrix, colVec_replicateCol]
    exact integral_finsetSum Finset.univ fun i _ ↦ hcol_int i
  rw [h_eq]
  have hcol_bound (i : Fin n) :
      (∫ ω, ‖gradF i x₀ - (B_init : ℝ)⁻¹ • ∑ b : Fin B_init, g_init b i ω x₀‖ ^ 2 ∂μ) ≤
        σ ^ 2 / (B_init : ℝ) := by
    have hdiff (ω : Ω) : gradF i x₀ - (B_init : ℝ)⁻¹ • ∑ b : Fin B_init, g_init b i ω x₀ =
        -(B_init : ℝ)⁻¹ • ∑ b : Fin B_init, (g_init b i ω x₀ - gradF i x₀) := by
      have hcard : (B_init : ℝ)⁻¹ • ∑ _b : Fin B_init, gradF i x₀ = gradF i x₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hB_pos.ne', one_smul]
      rw [Finset.sum_sub_distrib, neg_smul, smul_sub, hcard, neg_sub]
    have hnorm (ω : Ω) :
        ‖-(B_init : ℝ)⁻¹ • ∑ b : Fin B_init, (g_init b i ω x₀ - gradF i x₀)‖ ^ 2 =
          (B_init : ℝ)⁻¹ ^ 2 * ‖∑ b : Fin B_init, (g_init b i ω x₀ - gradF i x₀)‖ ^ 2 := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hB_pos.le), mul_pow]
    simp_rw [hdiff, hnorm]
    rw [integral_const_mul, integral_norm_sum_sq_eq_of_ortho
      (fun b ω ↦ g_init b i ω x₀ - gradF i x₀) (fun b ↦ hnoise b i)
      (fun b₁ b₂ hne ↦ hInit'.2.2 b₁ b₂ i i (by simp [hne]) x₀)]
    have hsum : ∑ b : Fin B_init, ∫ ω, ‖g_init b i ω x₀ - gradF i x₀‖ ^ 2 ∂μ ≤
        (B_init : ℝ) * σ ^ 2 :=
      (Finset.sum_le_card_nsmul Finset.univ _ (σ ^ 2) fun b _ ↦
        ((isStochasticGradOracle_iff.1 (hInit'.2.1 b)).2 i x₀).2.2).trans (by simp)
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (B_init : ℝ)⁻¹ ^ 2)
    exact hmul.trans_eq (by field_simp [hB_pos.ne'])
  refine (Finset.sum_le_card_nsmul Finset.univ _ (σ ^ 2 / (B_init : ℝ))
    fun i _ ↦ hcol_bound i).trans_eq (by simp; ring)

/-- Initial tracking consensus error bound
`Ω_4^0 ≤ ‖∇F(x₀ 1ᵀ) - ∇f(x₀) 1ᵀ‖_F^2 + n * σ ^ 2 / B_init` for `batchInitState`. -/
theorem Omega4_err_batchInitState_le {B_init : ℕ} [NeZero B_init] [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ} (hInit : IsInitBatchGradOracle B_init gradF g_init μ σ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {S : ℕ → Ω → MotefState d n}
    (h0 : ∀ ω, S 0 ω = batchInitState B_init g_init x₀ ω) :
    Omega4_err μ S 0 ≤
      ‖gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)‖ ^ 2 +
        (n : ℝ) * σ ^ 2 / (B_init : ℝ) := by
  have hB_pos : (0 : ℝ) < B_init := Nat.cast_pos.2 (NeZero.pos B_init)
  have hInit' := isInitBatchGradOracle_iff.1 hInit
  let Δhet : Matrix (Fin d) (Fin n) ℝ :=
    gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀)
  let Ξ : Ω → Matrix (Fin d) (Fin n) ℝ := fun ω ↦
    batchAvgGradMatrix B_init g_init ω (replicateCol x₀) - gradMatrix gradF (replicateCol x₀)
  have hM : MatrixMemLp
      (fun ω ↦ batchAvgGradMatrix B_init g_init ω (replicateCol x₀)) μ := by
    rw [matrixMemLp_iff]
    intro i
    simp_rw [colVec_batchAvgGradMatrix, colVec_replicateCol]
    refine MemLp.const_smul (memLp_finsetSum Finset.univ fun b _ ↦ ?_) (B_init : ℝ)⁻¹
    exact ((isStochasticGradOracle_iff.1 (hInit'.2.1 b)).2 i x₀).1
  have hG₀ : MatrixMemLp (fun _ : Ω ↦ gradMatrix gradF (replicateCol (n := n) x₀)) μ := by
    rw [matrixMemLp_iff]; intro i; exact memLp_const _
  have hΞ : MatrixMemLp Ξ μ := hM.sub hG₀
  have hΞc : MatrixMemLp (fun ω ↦ Ξ ω - replicateCol (avgCol (Ξ ω))) μ :=
    hΞ.sub (MatrixMemLp.replicateCol hΞ.avgCol)
  have hΔ : MatrixMemLp (fun _ : Ω ↦ Δhet) μ := by
    rw [matrixMemLp_iff]; intro i; exact memLp_const _
  have hsplit (ω : Ω) : (S 0 ω).V - replicateCol (avgCol (S 0 ω).V) =
      Δhet + (Ξ ω - replicateCol (avgCol (Ξ ω))) := by
    have hV : (S 0 ω).V = gradMatrix gradF (replicateCol x₀) + Ξ ω := by
      rw [h0 ω, batchInitState_V]; simp only [Ξ]; abel
    rw [hV, avgCol_add, avgCol_gradMatrix_replicateCol, replicateCol_add]
    simp only [Δhet]; abel
  have hortho_rep (ω : Ω) : ⟪Δhet, replicateCol (avgCol (Ξ ω))⟫_ℝ = 0 := by
    have havg : avgCol (gradMatrix gradF (replicateCol (n := n) x₀)) = globalGrad gradF x₀ :=
      avgCol_gradMatrix_replicateCol gradF x₀
    change ⟪gradMatrix gradF (replicateCol x₀) - replicateCol (globalGrad gradF x₀),
      replicateCol (avgCol (Ξ ω))⟫_ℝ = 0
    rw [← havg]
    exact frobenius_inner_sub_replicateCol_avgCol_replicateCol_eq_zero _ _
  have hpoint (ω : Ω) : ‖(S 0 ω).V - replicateCol (avgCol (S 0 ω).V)‖ ^ 2 =
      (‖Δhet‖ ^ 2 + 2 * ⟪Δhet, Ξ ω⟫_ℝ) + ‖Ξ ω - replicateCol (avgCol (Ξ ω))‖ ^ 2 := by
    rw [hsplit ω, @norm_add_sq_real (Matrix (Fin d) (Fin n) ℝ),
      inner_sub_right, hortho_rep ω, sub_zero]
  have hint_inner : Integrable (fun ω ↦ 2 * ⟪Δhet, Ξ ω⟫_ℝ) μ :=
    (hΔ.integrable_frobenius_inner hΞ).const_mul 2
  have hint_c : Integrable (fun ω ↦ ‖Ξ ω - replicateCol (avgCol (Ξ ω))‖ ^ 2) μ :=
    hΞc.integrable_frobenius_norm_sq
  have hint_Ξ : Integrable (fun ω ↦ ‖Ξ ω‖ ^ 2) μ := hΞ.integrable_frobenius_norm_sq
  have hzero : (∫ ω, 2 * ⟪Δhet, Ξ ω⟫_ℝ ∂μ) = 0 := by
    rw [integral_const_mul]
    have hcol_int (i : Fin n) : Integrable (fun ω ↦ ⟪colVec Δhet i, colVec (Ξ ω) i⟫_ℝ) μ :=
      memLp_two_integrable_inner ((matrixMemLp_iff.1 hΔ) i) ((matrixMemLp_iff.1 hΞ) i)
    have hinner_eq (ω : Ω) : ⟪Δhet, Ξ ω⟫_ℝ = ∑ i : Fin n, ⟪colVec Δhet i, colVec (Ξ ω) i⟫_ℝ :=
      frobenius_inner_eq_sum_colVec _ _
    simp_rw [hinner_eq]
    rw [integral_finsetSum Finset.univ fun i _ ↦ hcol_int i]
    have hcol0 (i : Fin n) : (∫ ω, ⟪colVec Δhet i, colVec (Ξ ω) i⟫_ℝ ∂μ) = 0 := by
      have hvec (ω : Ω) : colVec (Ξ ω) i =
          (B_init : ℝ)⁻¹ • ∑ b : Fin B_init, (g_init b i ω x₀ - gradF i x₀) := by
        have hcard : (B_init : ℝ)⁻¹ • ∑ _b : Fin B_init, gradF i x₀ = gradF i x₀ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hB_pos.ne', one_smul]
        simp only [Ξ, colVec_sub, colVec_batchAvgGradMatrix, colVec_gradMatrix,
          colVec_replicateCol]
        rw [Finset.sum_sub_distrib, smul_sub, hcard]
      have hlin (ω : Ω) : ⟪colVec Δhet i, colVec (Ξ ω) i⟫_ℝ =
          (B_init : ℝ)⁻¹ * ∑ b : Fin B_init,
            ⟪colVec Δhet i, g_init b i ω x₀ - gradF i x₀⟫_ℝ := by
        rw [hvec ω, inner_smul_right, inner_sum]
      have hb_int (b : Fin B_init) :
          Integrable (fun ω ↦ ⟪colVec Δhet i, g_init b i ω x₀ - gradF i x₀⟫_ℝ) μ :=
        memLp_two_integrable_inner (memLp_const _)
          (((isStochasticGradOracle_iff.1 (hInit'.2.1 b)).2 i x₀).1.sub (memLp_const _))
      simp_rw [hlin]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun b _ ↦ hb_int b]
      have hb0 : ∑ b : Fin B_init, ∫ ω, ⟪colVec Δhet i, g_init b i ω x₀ - gradF i x₀⟫_ℝ ∂μ = 0 :=
        Finset.sum_eq_zero fun b _ ↦
          ((isStochasticGradOracle_iff.1 (hInit'.2.1 b)).2 i x₀).2.1 (colVec Δhet i)
      rw [hb0, mul_zero]
    simp [hcol0]
  have hc_le : (∫ ω, ‖Ξ ω - replicateCol (avgCol (Ξ ω))‖ ^ 2 ∂μ) ≤ ∫ ω, ‖Ξ ω‖ ^ 2 ∂μ := by
    refine integral_mono hint_c hint_Ξ fun ω ↦ ?_
    have hdecomp := frobenius_norm_sq_eq_sub_avgCol_add (Ξ ω)
    linarith [show 0 ≤ (n : ℝ) * ‖avgCol (Ξ ω)‖ ^ 2 by positivity]
  have hΞ_eq : (∫ ω, ‖Ξ ω‖ ^ 2 ∂μ) = tildeG_err gradF μ S 0 := by
    rw [tildeG_err_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    simp only [Ξ, h0 ω, batchInitState_X, batchInitState_M]
    rw [norm_sub_rev]
  have htilde := tildeG_err_batchInitState_le hInit x₀ h0
  have hadd1 : Integrable (fun ω ↦ ‖Δhet‖ ^ 2 + 2 * ⟪Δhet, Ξ ω⟫_ℝ) μ :=
    (integrable_const (‖Δhet‖ ^ 2)).add hint_inner
  rw [Omega4_err_def]
  simp_rw [hpoint]
  rw [integral_add hadd1 hint_c, integral_add (integrable_const (‖Δhet‖ ^ 2)) hint_inner,
    hzero, add_zero, integral_const]
  simp only [probReal_univ, one_smul]
  linarith [hc_le, hΞ_eq, htilde]

/-- Initial column-sum momentum error bound `Ĝ^0 ≤ n * σ ^ 2 / B_init`. -/
theorem hatG_err_batchInitState_le {B_init : ℕ} [NeZero B_init]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g_init : Fin B_init → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ} (hInit : IsInitBatchGradOracle B_init gradF g_init μ σ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {S : ℕ → Ω → MotefState d n}
    (h0 : ∀ ω, S 0 ω = batchInitState B_init g_init x₀ ω) :
    hatG_err gradF μ S 0 ≤ (n : ℝ) * σ ^ 2 / (B_init : ℝ) := by
  have hB_pos : (0 : ℝ) < B_init := Nat.cast_pos.2 (NeZero.pos B_init)
  have hInit' := isInitBatchGradOracle_iff.1 hInit
  let V : Fin B_init × Fin n → Ω → EuclideanSpace ℝ (Fin d) :=
    fun p ω ↦ g_init p.1 p.2 ω x₀ - gradF p.2 x₀
  have hnoise (p : Fin B_init × Fin n) : MemLp (V p) 2 μ :=
    ((isStochasticGradOracle_iff.1 (hInit'.2.1 p.1)).2 p.2 x₀).1.sub (memLp_const (gradF p.2 x₀))
  have hdiff (ω : Ω) :
      sumCols (gradMatrix gradF (S 0 ω).X) - sumCols (S 0 ω).M =
        -(B_init : ℝ)⁻¹ • ∑ p : Fin B_init × Fin n, V p ω := by
    simp only [h0, batchInitState_X, batchInitState_M, sumCols_def, colVec_gradMatrix,
      colVec_batchAvgGradMatrix, colVec_replicateCol, ← Finset.smul_sum]
    rw [Fintype.sum_prod_type_right (fun p ↦ V p ω)]
    simp_rw [V, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have hsmul : (B_init : ℝ)⁻¹ • ∑ i : Fin n, (B_init : ℝ) • gradF i x₀ =
        ∑ i : Fin n, gradF i x₀ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, inv_mul_cancel₀ hB_pos.ne', one_smul]
    rw [neg_smul, smul_sub, hsmul, neg_sub]
  have hnorm (ω : Ω) :
      ‖sumCols (gradMatrix gradF (S 0 ω).X) - sumCols (S 0 ω).M‖ ^ 2 =
        (B_init : ℝ)⁻¹ ^ 2 * ‖∑ p : Fin B_init × Fin n, V p ω‖ ^ 2 := by
    rw [hdiff ω, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hB_pos.le), mul_pow]
  rw [hatG_err_def]
  simp_rw [hnorm]
  rw [integral_const_mul, integral_norm_sum_sq_eq_of_ortho V hnoise
    (fun p₁ p₂ hne ↦ hInit'.2.2 p₁.1 p₂.1 p₁.2 p₂.2 hne x₀)]
  have hsum : ∑ p : Fin B_init × Fin n, ∫ ω, ‖V p ω‖ ^ 2 ∂μ ≤
      ((B_init * n : ℕ) : ℝ) * σ ^ 2 :=
    (Finset.sum_le_card_nsmul Finset.univ _ (σ ^ 2) fun p _ ↦
      ((isStochasticGradOracle_iff.1 (hInit'.2.1 p.1)).2 p.2 x₀).2.2).trans (by
        simp [Fintype.card_prod, nsmul_eq_mul])
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (B_init : ℝ)⁻¹ ^ 2)
  exact hmul.trans_eq (by push_cast; field_simp [hB_pos.ne'])

end InitialBatchState

end Papers.arxiv_2405_20114
