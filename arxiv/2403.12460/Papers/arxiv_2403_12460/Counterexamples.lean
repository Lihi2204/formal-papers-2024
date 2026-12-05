module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Liuhong Chen, "Stochastic
   variance reduced gradient method for linear ill-posed inverse problems", arXiv:2403.12460
   (v1), https://arxiv.org/abs/2403.12460, DOI: https://doi.org/10.1088/1361-6420/add04b.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2403_12460.ExactRate

/-!
# Counterexamples for Two-Step-Size SVRG

Constructive Hilbert-space and collocation counterexamples establishing the mathematical necessity
of all four repairs documented in `README.md#formalization-notes` for Qinian Jin and Liuhong
Chen, *"Stochastic variance reduced gradient method for linear ill-posed inverse problems"*
(`main.tex`, `arXiv:2403.12460v1`), proved under standard Lean
axioms while satisfying every remaining hypothesis of the corresponding source statements.

## Main declarations

- **Single-coordinate Hilbert operator family and exact second-moment dynamics**: `firstCoordOp`,
  `firstCoordOp_def`, `firstCoordOp_zero`, `firstCoordOp_of_ne`, `maxOpNorm_firstCoordOp`,
  `maxSqOpNorm_firstCoordOp`, `opNorm_sq_piLp2_firstCoordOp`,
  `isMinimalNormSolution_firstCoordOp_zero`, `expect_norm_svrgOuter_firstCoordOp_sq`.
- **Literal component norm `maxOpNorm` vs. repaired `maxSqOpNorm`**:
  `expect_norm_svrgOuter_maxOpNorm_counterexample_eq`,
  `not_expect_norm_svrgOuter_init_sub_sq_le_of_maxOpNorm`,
  `not_tendsto_expect_norm_svrgOuter_sub_sq_of_maxOpNorm`.
- **Printed epoch filtration $\mathcal{F}_{n-1, m-1}$ vs. repaired $\mathcal{F}_{n, 0}$**:
  `not_stronglyMeasurable_svrgOuter_stepFiltration_pred`,
  `not_condExp_svrgOuter_sub_sol_sq_le_stepFiltration_pred`.
- **Printed $\gamma_1^2$ numerator in $C_0$ and unscaled noisy mean-square bound**:
  `svrgPrintedStabilityConst`, `svrgPrintedStabilityConst_def`,
  `not_expect_norm_svrgOuter_sub_sq_le_printedStabilityConst`,
  `not_expect_norm_svrgOuter_noisy_sub_sq_le_unscaled`.
- **Unshifted Fredholm midpoint collocation nodes**: `fredholmPrintedNode`,
  `fredholmPrintedNode_def`, `fredholmPrintedNode_notMem_symmetric_Icc`,
  `fredholmPrintedNode_notMem_phillips_Icc`, `fredholmPrintedNode_notMem_shaw_Icc`.

## Source correspondence

- Section 1 (eq. (1.6), line 279), Section 3 (Lemma 3.3), and Section 4
  (Lemma 4.2, Theorem 4.3): divergence at geometric rate $(33 / 20)^n$ under
  literal $L = \max_i \|A_i\|$.
- Section 1 (Algorithm 2, line 267) and Section 3 (Lemma 3.1, lines 458–462):
  failure of $\mathcal{F}_{n-1, m-1}$-measurability and failure of epoch-conditional error
  decrease at $n = 1$.
- Section 2 (Lemma 2.1, eq. (2.1), line 303 vs. line 426) and Section 3
  (Theorem 3.4, line 730): violation of
  $\mathbb{E}[\|x_n^\delta - x_n\|^2] \le C_0 n \delta^2$ with $\gamma_1^2$ in the second summand
  of $C_0$, and violation of the intermediate noisy error bound when omitting the factor of $2$.
- Section 6 (eq. (6.1), line 1050; Example 6.1; Example 6.3): exit of the unshifted midpoint
  collocation node $(N - 0.5)(d - c) / N$ from $[c, d]$ on symmetric intervals $[-a, a]$ with
  $a > 0$ and $N \ge 2$.
-/

public section

namespace Papers.arxiv_2403_12460

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### Part 1: Single-Coordinate Hilbert Operator Family and Exact Second Moments -/

/-- Component operator family `∀ _ : Fin N, ℝ →L[ℝ] ℝ` acting as `c • id` on coordinate
`0 : Fin N` and `0` on all remaining coordinates. -/
noncomputable def firstCoordOp (N : ℕ) [NeZero N] (c : ℝ) : ∀ _ : Fin N, ℝ →L[ℝ] ℝ :=
  fun i ↦ if i = 0 then c • ContinuousLinearMap.id ℝ ℝ else 0

theorem firstCoordOp_def (N : ℕ) [NeZero N] (c : ℝ) (i : Fin N) :
    firstCoordOp N c i = if i = 0 then c • ContinuousLinearMap.id ℝ ℝ else 0 := by rfl

@[simp, grind =]
theorem firstCoordOp_zero (N : ℕ) [NeZero N] (c : ℝ) :
    firstCoordOp N c 0 = c • ContinuousLinearMap.id ℝ ℝ := by
  simp [firstCoordOp_def]

theorem firstCoordOp_of_ne (N : ℕ) [NeZero N] (c : ℝ) {i : Fin N} (hi : i ≠ 0) :
    firstCoordOp N c i = 0 := by
  simp [firstCoordOp_def, hi]

private lemma adjoint_smul_id_apply (c x : ℝ) :
    (c • ContinuousLinearMap.id ℝ ℝ).adjoint x = c * x := by
  rw [map_smul, ContinuousLinearMap.adjoint_id]
  simp

private lemma norm_firstCoordOp_zero (N : ℕ) [NeZero N] (c : ℝ) :
    ‖firstCoordOp N c 0‖ = |c| := by
  rw [firstCoordOp_zero, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]

/-- The literal maximum component norm `maxOpNorm (firstCoordOp N c)` equals `|c|`. -/
@[simp, grind =]
theorem maxOpNorm_firstCoordOp (N : ℕ) [NeZero N] (c : ℝ) :
    maxOpNorm (firstCoordOp N c) = |c| := by
  apply le_antisymm
  · rw [maxOpNorm_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    by_cases hi : i = 0
    · rw [hi, norm_firstCoordOp_zero]
    · rw [firstCoordOp_of_ne N c hi, norm_zero]
      exact abs_nonneg c
  · rw [← norm_firstCoordOp_zero N c]
    exact opNorm_le_maxOpNorm (firstCoordOp N c) 0

/-- The repaired squared component norm `maxSqOpNorm (firstCoordOp N c)` equals `c ^ 2`. -/
@[simp, grind =]
theorem maxSqOpNorm_firstCoordOp (N : ℕ) [NeZero N] (c : ℝ) :
    maxSqOpNorm (firstCoordOp N c) = c ^ 2 := by
  rw [maxSqOpNorm_eq_sq_maxOpNorm, maxOpNorm_firstCoordOp, sq_abs]

/-- The squared stacked operator norm `‖piLp2 (firstCoordOp N c)‖ ^ 2` equals `c ^ 2`. -/
@[simp, grind =]
theorem opNorm_sq_piLp2_firstCoordOp (N : ℕ) [NeZero N] (c : ℝ) :
    ‖piLp2 (firstCoordOp N c)‖ ^ 2 = c ^ 2 := by
  apply le_antisymm
  · have hle : ‖piLp2 (firstCoordOp N c)‖ ≤ |c| := by
      refine (piLp2 (firstCoordOp N c)).opNorm_le_bound (abs_nonneg c) fun x ↦ ?_
      have hsq : ‖piLp2 (firstCoordOp N c) x‖ ^ 2 ≤ (|c| * ‖x‖) ^ 2 := by
        rw [norm_sq_piLp2_apply, Finset.sum_eq_single (0 : Fin N)]
        · rw [firstCoordOp_zero, smul_apply, ContinuousLinearMap.id_apply,
            norm_smul, Real.norm_eq_abs]
        · intro i _ hi
          rw [firstCoordOp_of_ne N c hi, zero_apply, norm_zero, sq]
          ring
        · intro h0
          exact absurd (Finset.mem_univ (0 : Fin N)) h0
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (abs_nonneg c) (norm_nonneg x))).2
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (sq_abs c)
  · rw [← maxSqOpNorm_firstCoordOp N c]
    exact maxSqOpNorm_le_opNorm_sq_piLp2 (firstCoordOp N c)

/-- When `c ≠ 0`, `0 : ℝ` is the `x₀`-minimal norm solution of `piLp2 (firstCoordOp N c) x = 0`
and satisfies the benchmark source condition with `lamdag = PiLp.single 2 0 (-x₀ / c)`. -/
theorem isMinimalNormSolution_firstCoordOp_zero (N : ℕ) [NeZero N] {c : ℝ} (hc : c ≠ 0) (x₀ : ℝ) :
    IsMinimalNormSolution (piLp2 (firstCoordOp N c)) 0 x₀ 0 ∧
      (0 : ℝ) - x₀ = (piLp2 (firstCoordOp N c)).adjoint (PiLp.single 2 0 (-x₀ / c)) := by
  have hsc : (0 : ℝ) - x₀ = (piLp2 (firstCoordOp N c)).adjoint (PiLp.single 2 0 (-x₀ / c)) := by
    rw [piLp2_adjoint_single, firstCoordOp_zero, adjoint_smul_id_apply]
    field_simp [hc]
    ring
  exact ⟨isMinimalNormSolution_of_sourceCondition (map_zero _) hsc, hsc⟩

private lemma svrgFullGrad_firstCoordOp_zero (N : ℕ) [NeZero N] (c x : ℝ) :
    svrgFullGrad (firstCoordOp N c) 0 x = c ^ 2 * x := by
  rw [svrgFullGrad_def, sub_zero, piLp2_adjoint_apply, Finset.sum_eq_single (0 : Fin N)]
  · rw [piLp2_apply, firstCoordOp_zero, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, adjoint_smul_id_apply]
    ring
  · intro i _ hi
    rw [piLp2_apply, firstCoordOp_of_ne N c hi, zero_apply, map_zero]
  · intro h0
    exact absurd (Finset.mem_univ (0 : Fin N)) h0

private lemma svrgOuter_firstCoordOp_succ (N : ℕ) [NeZero N] (c γ₀ γ₁ x₀ : ℝ) (n : ℕ)
    (ω : SamplePath N) :
    svrgOuter (firstCoordOp N c) 0 1 γ₀ γ₁ x₀ (n + 1) ω =
      (if ω (n, 0) = 0 then 1 - γ₀ * c ^ 2 + γ₁ * γ₀ * c ^ 4 - γ₁ * c ^ 2 / (N : ℝ)
        else 1 - γ₀ * c ^ 2 - γ₁ * c ^ 2 / (N : ℝ)) *
        svrgOuter (firstCoordOp N c) 0 1 γ₀ γ₁ x₀ n ω := by
  let xs := svrgOuter (firstCoordOp N c) 0 1 γ₀ γ₁ x₀ n ω
  rw [svrgOuter_succ, svrgInner_succ, svrgInner_zero]
  change (xs - γ₀ • svrgFullGrad (firstCoordOp N c) 0 xs) -
      γ₁ • svrgStochGrad (firstCoordOp N c) 0 xs
        (xs - γ₀ • svrgFullGrad (firstCoordOp N c) 0 xs) (ω (n, 0)) = _
  rw [svrgStochGrad_def, svrgFullGrad_firstCoordOp_zero]
  by_cases h0 : ω (n, 0) = 0
  · simp only [h0, ↓reduceIte, firstCoordOp_zero, smul_apply,
      ContinuousLinearMap.id_apply, adjoint_smul_id_apply, smul_eq_mul]
    ring
  · simp only [h0, ↓reduceIte]
    rw [firstCoordOp_of_ne N c h0, zero_apply, map_zero]
    simp only [smul_eq_mul]
    ring

/-- Exact mean-square error formula across all epochs `n : ℕ` for `svrgOuter` on
`firstCoordOp N c` with exact zero data `y = 0` and inner-loop frequency `m = 1`. -/
theorem expect_norm_svrgOuter_firstCoordOp_sq (N : ℕ) [NeZero N] (c γ₀ γ₁ x₀ : ℝ) (n : ℕ) :
    ∫ ω, ‖svrgOuter (firstCoordOp N c) 0 1 γ₀ γ₁ x₀ n ω - 0‖ ^ 2 ∂sampleMeasure N =
      (((1 - γ₀ * c ^ 2 + γ₁ * γ₀ * c ^ 4 - γ₁ * c ^ 2 / (N : ℝ)) ^ 2 +
          ((N : ℝ) - 1) * (1 - γ₀ * c ^ 2 - γ₁ * c ^ 2 / (N : ℝ)) ^ 2) / (N : ℝ)) ^ n *
        ‖x₀ - 0‖ ^ 2 := by
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let a₀ : ℝ := 1 - γ₀ * c ^ 2 + γ₁ * γ₀ * c ^ 4 - γ₁ * c ^ 2 / (N : ℝ)
  let a₁ : ℝ := 1 - γ₀ * c ^ 2 - γ₁ * c ^ 2 / (N : ℝ)
  let q : ℝ := (a₀ ^ 2 + ((N : ℝ) - 1) * a₁ ^ 2) / (N : ℝ)
  change ∫ ω, ‖svrgOuter (firstCoordOp N c) 0 1 γ₀ γ₁ x₀ n ω - 0‖ ^ 2 ∂sampleMeasure N =
    q ^ n * ‖x₀ - 0‖ ^ 2
  induction n with
  | zero => simp
  | succ n ih =>
    let u : SamplePath N → ℝ := svrgOuter (firstCoordOp N c) 0 1 γ₀ γ₁ x₀ n
    have hu : DependsOnFinset (pastPairs 1 n 0) u :=
      dependsOnFinset_svrgOuter (firstCoordOp N c) 0 1 γ₀ γ₁ x₀ n
    let ψ : ℝ → Fin N → ℝ := fun x i ↦ ‖(if i = 0 then a₀ else a₁) * x - 0‖ ^ 2
    have hstep_eq :
        (fun ω ↦ ‖svrgOuter (firstCoordOp N c) 0 1 γ₀ γ₁ x₀ (n + 1) ω - 0‖ ^ 2) =
          fun ω ↦ ψ (u ω) (ω (n, 0)) := by
      ext ω
      dsimp only [ψ, u, a₀, a₁]
      rw [svrgOuter_firstCoordOp_succ]
    have hsum_ψ (x : ℝ) : (N : ℝ)⁻¹ • ∑ i : Fin N, ψ x i = q * ‖x - 0‖ ^ 2 := by
      rw [smul_eq_mul, ← Finset.add_sum_erase Finset.univ (fun i ↦ ψ x i) (Finset.mem_univ 0)]
      have herase :
          ∑ i ∈ Finset.univ.erase (0 : Fin N), ψ x i =
            ((N : ℝ) - 1) * (a₁ ^ 2 * ‖x - 0‖ ^ 2) := by
        have hcongr :
            ∑ i ∈ Finset.univ.erase (0 : Fin N), ψ x i =
              ∑ _i ∈ Finset.univ.erase (0 : Fin N), a₁ ^ 2 * ‖x - 0‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ 0 := Finset.ne_of_mem_erase hi
          dsimp only [ψ]
          simp only [hne, ↓reduceIte, sub_zero, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hN_pos, Nat.cast_one]
      have hzero_term : ψ x 0 = a₀ ^ 2 * ‖x - 0‖ ^ 2 := by
        dsimp only [ψ]
        simp only [↓reduceIte, sub_zero, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [hzero_term, herase]
      dsimp only [q]
      ring
    have hcond := DependsOnFinset.condExp_stepFiltration_coord hu ψ
    rw [← hstep_eq] at hcond
    calc
      ∫ ω, ‖svrgOuter (firstCoordOp N c) 0 1 γ₀ γ₁ x₀ (n + 1) ω - 0‖ ^ 2 ∂sampleMeasure N
        = ∫ ω, (sampleMeasure N)[fun ω' ↦
            ‖svrgOuter (firstCoordOp N c) 0 1 γ₀ γ₁ x₀ (n + 1) ω' - 0‖ ^ 2 |
            stepFiltration N 1 n 0] ω ∂sampleMeasure N :=
          (integral_condExp (stepFiltration_le N 1 n 0)).symm
      _ = ∫ ω, ((N : ℝ)⁻¹ • ∑ i : Fin N, ψ (u ω) i) ∂sampleMeasure N :=
          integral_congr_ae hcond
      _ = ∫ ω, q * ‖u ω - 0‖ ^ 2 ∂sampleMeasure N := by
          simp_rw [hsum_ψ]
      _ = q * ∫ ω, ‖u ω - 0‖ ^ 2 ∂sampleMeasure N := integral_const_mul q _
      _ = q * (q ^ n * ‖x₀ - 0‖ ^ 2) := by rw [ih]
      _ = q ^ (n + 1) * ‖x₀ - 0‖ ^ 2 := by rw [pow_succ']; ring

/-! ### Part 2: Component Norm Parameter `maxOpNorm` vs. `maxSqOpNorm` -/

/-- For `firstCoordOp 40 20` with `m = 1`, `γ₀ = 1 / 800`, `γ₁ = 1 / 25`, `y = 0`, `xdag = 0`, and
`x₀ = 1`, the exact-data mean-square error at epoch `n` equals `(33 / 20) ^ n`. -/
theorem expect_norm_svrgOuter_maxOpNorm_counterexample_eq (n : ℕ) :
    ∫ ω, ‖svrgOuter (firstCoordOp 40 20) 0 1 (1 / 800) (1 / 25) 1 n ω - 0‖ ^ 2
        ∂sampleMeasure 40 = (33 / 20 : ℝ) ^ n := by
  rw [expect_norm_svrgOuter_firstCoordOp_sq, sub_zero, norm_one]
  norm_num

/-- Under the literal parameter `maxOpNorm` ($\max_i \|A_i\| = 20$), `firstCoordOp 40 20` with
`m = 1`, `γ₀ = 1 / 800`, `γ₁ = 1 / 25`, `y = 0`, `xdag = 0`, `x₀ = 1`, and `xhat₀ = 0` satisfies
every step-size inequality, minimal-norm solution condition, and benchmark source condition, yet
violates both initial-guess stability
($\mathbb{E}[\|x_1 - \hat{x}_1\|^2] \le \|x_0 - \hat{x}_0\|^2$) and one-step exact-data error
decrease ($\mathbb{E}[\|x_1 - x^\dagger\|^2] \le \|x_0 - x^\dagger\|^2$). -/
theorem not_expect_norm_svrgOuter_init_sub_sq_le_of_maxOpNorm :
    maxOpNorm (firstCoordOp 40 20) = 20 ∧
      ‖piLp2 (firstCoordOp 40 20)‖ ^ 2 = 400 ∧
      (0 : ℝ) < 1 / 800 ∧
      (0 : ℝ) < 1 / 25 ∧
      0 < 1 - (1 / 25 : ℝ) * maxOpNorm (firstCoordOp 40 20) ∧
      0 < 2 * (1 / 800 : ℝ) -
          (1 / 800 : ℝ) ^ 2 * ‖piLp2 (firstCoordOp 40 20)‖ ^ 2 -
          2 * ((1 : ℕ) : ℝ) * (1 / 25 : ℝ) ^ 2 *
            maxOpNorm (firstCoordOp 40 20) / ((40 : ℕ) : ℝ) ∧
      IsMinimalNormSolution (piLp2 (firstCoordOp 40 20)) 0 (1 : ℝ) 0 ∧
      (0 : ℝ) - 1 =
        (piLp2 (firstCoordOp 40 20)).adjoint (PiLp.single 2 0 (-1 / 20)) ∧
      ¬ (∫ ω, ‖svrgOuter (firstCoordOp 40 20) 0 1 (1 / 800) (1 / 25) 1 1 ω -
            svrgOuter (firstCoordOp 40 20) 0 1 (1 / 800) (1 / 25) 0 1 ω‖ ^ 2
            ∂sampleMeasure 40 ≤ ‖(1 : ℝ) - 0‖ ^ 2) ∧
      ¬ (∫ ω, ‖svrgOuter (firstCoordOp 40 20) 0 1 (1 / 800) (1 / 25) 1 1 ω - 0‖ ^ 2
            ∂sampleMeasure 40 ≤ ‖(1 : ℝ) - 0‖ ^ 2) := by
  obtain ⟨hmin, hsc⟩ := isMinimalNormSolution_firstCoordOp_zero 40 (by norm_num : (20 : ℝ) ≠ 0) 1
  have hdiv : (-(1 : ℝ) / 20) = (-1 / 20 : ℝ) := by ring
  rw [hdiv] at hsc
  have hexp₁ := expect_norm_svrgOuter_maxOpNorm_counterexample_eq 1
  have hinit_eq :
      (∫ ω, ‖svrgOuter (firstCoordOp 40 20) 0 1 (1 / 800) (1 / 25) 1 1 ω -
          svrgOuter (firstCoordOp 40 20) 0 1 (1 / 800) (1 / 25) 0 1 ω‖ ^ 2 ∂sampleMeasure 40) =
        (33 / 20 : ℝ) := by
    have hcongr (ω : SamplePath 40) :
        ‖svrgOuter (firstCoordOp 40 20) 0 1 (1 / 800) (1 / 25) 1 1 ω -
            svrgOuter (firstCoordOp 40 20) 0 1 (1 / 800) (1 / 25) 0 1 ω‖ ^ 2 =
          ‖svrgOuter (firstCoordOp 40 20) 0 1 (1 / 800) (1 / 25) 1 1 ω - 0‖ ^ 2 := by
      rw [svrgOuter_sub_svrgOuter, sub_zero, sub_zero, sub_zero]
    simp_rw [hcongr]
    rw [hexp₁, pow_one]
  refine ⟨by rw [maxOpNorm_firstCoordOp]; norm_num,
    by rw [opNorm_sq_piLp2_firstCoordOp]; norm_num,
    by norm_num, by norm_num,
    by rw [maxOpNorm_firstCoordOp]; norm_num,
    by rw [opNorm_sq_piLp2_firstCoordOp, maxOpNorm_firstCoordOp]; norm_num,
    hmin, hsc, ?_, ?_⟩
  · rw [hinit_eq, sub_zero, norm_one]
    norm_num
  · rw [hexp₁, pow_one, sub_zero, norm_one]
    norm_num

/-- Under the literal parameter `maxOpNorm` ($\max_i \|A_i\| = 20$), `firstCoordOp 40 20` with
`m = 1`, `γ₀ = 1 / 800`, `γ₁ = 1 / 25`, `y = 0`, `xdag = 0`, and `x₀ = 1` satisfies every
step-size inequality, minimal-norm solution condition, and benchmark source condition, yet
violates both exact-data mean-square convergence
$\lim_{n \to \infty} \mathbb{E}[\|x_n - x^\dagger\|^2] = 0$ and every $O((n + 1)^{-1})$
convergence-rate bound. -/
theorem not_tendsto_expect_norm_svrgOuter_sub_sq_of_maxOpNorm :
    (0 : ℝ) < 1 / 800 ∧
      (0 : ℝ) < 1 / 25 ∧
      0 < 1 - (1 / 25 : ℝ) * maxOpNorm (firstCoordOp 40 20) ∧
      0 < 2 * (1 / 800 : ℝ) -
          (1 / 800 : ℝ) ^ 2 * ‖piLp2 (firstCoordOp 40 20)‖ ^ 2 -
          2 * ((1 : ℕ) : ℝ) * (1 / 25 : ℝ) ^ 2 *
            maxOpNorm (firstCoordOp 40 20) / ((40 : ℕ) : ℝ) ∧
      IsMinimalNormSolution (piLp2 (firstCoordOp 40 20)) 0 (1 : ℝ) 0 ∧
      (∃ lamdag, (0 : ℝ) - 1 = (piLp2 (firstCoordOp 40 20)).adjoint lamdag) ∧
      ¬ Filter.Tendsto
          (fun n : ℕ ↦ ∫ ω,
            ‖svrgOuter (firstCoordOp 40 20) 0 1 (1 / 800) (1 / 25) 1 n ω - 0‖ ^ 2
              ∂sampleMeasure 40)
          Filter.atTop (nhds 0) ∧
      ¬ (∃ C : ℝ, ∀ n : ℕ,
          ∫ ω, ‖svrgOuter (firstCoordOp 40 20) 0 1 (1 / 800) (1 / 25) 1 n ω - 0‖ ^ 2
              ∂sampleMeasure 40 ≤ C / ((n : ℝ) + 1)) := by
  obtain ⟨hmin, hsc⟩ := isMinimalNormSolution_firstCoordOp_zero 40 (by norm_num : (20 : ℝ) ≠ 0) 1
  refine ⟨by norm_num, by norm_num,
    by rw [maxOpNorm_firstCoordOp]; norm_num,
    by rw [opNorm_sq_piLp2_firstCoordOp, maxOpNorm_firstCoordOp]; norm_num,
    hmin, ⟨PiLp.single 2 0 (-(1 : ℝ) / 20), hsc⟩, ?_, ?_⟩
  · intro htend
    have hev : ∀ᶠ n : ℕ in Filter.atTop, (33 / 20 : ℝ) ^ n < 1 := by
      have hlt := (tendsto_order.mp htend).2 1 zero_lt_one
      simpa only [expect_norm_svrgOuter_maxOpNorm_counterexample_eq] using hlt
    obtain ⟨n, hn⟩ := hev.exists
    have hge : (1 : ℝ) ≤ (33 / 20 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hle := hC n
    rw [expect_norm_svrgOuter_maxOpNorm_counterexample_eq] at hle
    have hge : (1 : ℝ) ≤ (33 / 20 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul : (n : ℝ) + 1 ≤ C := by
      have h1 : (1 : ℝ) ≤ C / ((n : ℝ) + 1) := hge.trans hle
      rwa [le_div_iff₀ hpos, one_mul] at h1
    linarith

/-! ### Part 3: Predecessor-Step Filtration `stepFiltration N m (n - 1) (m - 1)` -/

/-- At epoch `n = 1` with `N = 2` and `m = 1`, the exact-data outer iterate
`svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1` is not strongly measurable with respect to
the predecessor-step filtration `stepFiltration 2 1 0 0` ($\mathcal{F}_{1-1, 1-1}$). -/
theorem not_stronglyMeasurable_svrgOuter_stepFiltration_pred :
    ¬ StronglyMeasurable[stepFiltration 2 1 0 0]
      (svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1) := by
  intro hsm
  have hbot : stepFiltration 2 1 0 0 = ⊥ := by
    rw [← epochFiltration_def, epochFiltration_zero]
  rw [hbot] at hsm
  have hmeas :
      MeasurableSet[(⊥ : MeasurableSpace (SamplePath 2))]
        (svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1 ⁻¹' {(3 / 8 : ℝ)}) :=
    hsm.measurable (measurableSet_singleton (3 / 8 : ℝ))
  rcases MeasurableSpace.measurableSet_bot_iff.mp hmeas with hemp | huniv
  · have hmem : (fun _ : ℕ × ℕ ↦ (0 : Fin 2)) ∈
        svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1 ⁻¹' {(3 / 8 : ℝ)} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [svrgOuter_firstCoordOp_succ, svrgOuter_zero]
      simp only [↓reduceIte]
      norm_num
    rw [hemp] at hmem
    exact hmem
  · have hmem : (fun _ : ℕ × ℕ ↦ (1 : Fin 2)) ∈
        svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1 ⁻¹' {(3 / 8 : ℝ)} := by
      rw [huniv]
      trivial
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
    rw [svrgOuter_firstCoordOp_succ, svrgOuter_zero] at hmem
    simp only [one_ne_zero, ↓reduceIte] at hmem
    norm_num at hmem

/-- For `firstCoordOp 2 1` with `N = 2`, `m = 1`, `y = 0`, `xdag = 0`, `x₀ = 1`, `γ₀ = 3 / 4`, and
`γ₁ = 1 / 2`, both `maxSqOpNorm` and `maxOpNorm` equal `1` and all step-size and minimal-norm
solution hypotheses hold, yet conditioning on `stepFiltration 2 1 0 0` ($\mathcal{F}_{1-1, 1-1}$)
at epoch `n = 1` refutes the epoch-conditional residual decrease inequality. -/
theorem not_condExp_svrgOuter_sub_sol_sq_le_stepFiltration_pred :
    maxSqOpNorm (firstCoordOp 2 1) = maxOpNorm (firstCoordOp 2 1) ∧
      (0 : ℝ) < 3 / 4 ∧
      (0 : ℝ) < 1 / 2 ∧
      0 < 1 - (1 / 2 : ℝ) * maxSqOpNorm (firstCoordOp 2 1) ∧
      0 < 2 * (3 / 4 : ℝ) -
          (3 / 4 : ℝ) ^ 2 * ‖piLp2 (firstCoordOp 2 1)‖ ^ 2 -
          2 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2 *
            maxSqOpNorm (firstCoordOp 2 1) / ((2 : ℕ) : ℝ) ∧
      IsMinimalNormSolution (piLp2 (firstCoordOp 2 1)) 0 (1 : ℝ) 0 ∧
      ¬ ((sampleMeasure 2)[fun ω ↦
            ‖svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 2 ω - 0‖ ^ 2 |
            stepFiltration 2 1 0 0] -
          (fun ω ↦ ‖svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1 ω - 0‖ ^ 2)
          ≤ᵐ[sampleMeasure 2]
        fun ω ↦ -(2 * (1 / 2 : ℝ) *
              (1 - (1 / 2 : ℝ) * maxSqOpNorm (firstCoordOp 2 1)) /
              ((2 : ℕ) : ℝ)) *
            (∑ k ∈ Finset.range 1,
              (sampleMeasure 2)[fun ω' ↦
                ‖piLp2 (firstCoordOp 2 1)
                    (svrgInner (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1 k ω') - 0‖ ^ 2 |
                stepFiltration 2 1 0 0] ω) -
          (2 * (3 / 4 : ℝ) -
              (3 / 4 : ℝ) ^ 2 * ‖piLp2 (firstCoordOp 2 1)‖ ^ 2 -
              2 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2 *
                maxSqOpNorm (firstCoordOp 2 1) / ((2 : ℕ) : ℝ)) *
            ‖piLp2 (firstCoordOp 2 1)
                (svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1 ω) - 0‖ ^ 2) := by
  obtain ⟨hmin, _⟩ := isMinimalNormSolution_firstCoordOp_zero 2 one_ne_zero 1
  refine ⟨by rw [maxSqOpNorm_firstCoordOp, maxOpNorm_firstCoordOp]; norm_num,
    by norm_num, by norm_num,
    by rw [maxSqOpNorm_firstCoordOp]; norm_num,
    by rw [opNorm_sq_piLp2_firstCoordOp, maxSqOpNorm_firstCoordOp]; norm_num,
    hmin, ?_⟩
  intro hle
  have hbot : stepFiltration 2 1 0 0 = ⊥ := by
    rw [← epochFiltration_def, epochFiltration_zero]
  have hint₂ :
      ∫ ω, ‖svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 2 ω - 0‖ ^ 2 ∂sampleMeasure 2 =
        81 / 16384 := by
    rw [expect_norm_svrgOuter_firstCoordOp_sq, sub_zero, norm_one]
    norm_num
  let E : Set (SamplePath 2) := {ω | ω (0, 0) = 1}
  have hE_ne : sampleMeasure 2 E ≠ 0 := by
    have hE_pi : E = (({(0, 0)} : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).pi (fun _ ↦ {(1 : Fin 2)}) := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_singleton, Set.mem_singleton_iff,
        forall_eq]
    rw [hE_pi, sampleMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton (1 : Fin 2)),
      Finset.prod_singleton, uniformOn_univ, Measure.count_singleton, Fintype.card_fin]
    simp
  have hsub : E ⊆ {ω | ¬ (((sampleMeasure 2)[fun ω' ↦
        ‖svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 2 ω' - 0‖ ^ 2 |
        stepFiltration 2 1 0 0] -
      (fun ω' ↦ ‖svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1 ω' - 0‖ ^ 2)) ω ≤
      (-(2 * (1 / 2 : ℝ) *
            (1 - (1 / 2 : ℝ) * maxSqOpNorm (firstCoordOp 2 1)) /
            ((2 : ℕ) : ℝ)) *
          (∑ k ∈ Finset.range 1,
            (sampleMeasure 2)[fun ω' ↦
              ‖piLp2 (firstCoordOp 2 1)
                  (svrgInner (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1 k ω') - 0‖ ^ 2 |
              stepFiltration 2 1 0 0] ω) -
        (2 * (3 / 4 : ℝ) -
            (3 / 4 : ℝ) ^ 2 * ‖piLp2 (firstCoordOp 2 1)‖ ^ 2 -
            2 * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 2 *
              maxSqOpNorm (firstCoordOp 2 1) / ((2 : ℕ) : ℝ)) *
          ‖piLp2 (firstCoordOp 2 1)
              (svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1 ω) - 0‖ ^ 2))} := by
    intro ω hω hω_le
    dsimp only [Pi.sub_apply] at hω_le
    rw [Finset.sum_range_one, hbot, condExp_bot, condExp_bot] at hω_le
    have hx₁ : svrgOuter (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1 ω = 0 := by
      have hω1 : ω (0, 0) = 1 := hω
      rw [svrgOuter_firstCoordOp_succ, svrgOuter_zero, hω1]
      simp only [one_ne_zero, ↓reduceIte]
      norm_num
    have hinner_nn : 0 ≤
        ∫ ω', ‖piLp2 (firstCoordOp 2 1)
            (svrgInner (firstCoordOp 2 1) 0 1 (3 / 4) (1 / 2) 1 1 0 ω')‖ ^ 2
          ∂sampleMeasure 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [hx₁, hint₂] at hω_le
    simp only [maxSqOpNorm_firstCoordOp, opNorm_sq_piLp2_firstCoordOp, map_zero, sub_zero,
      norm_zero, Nat.cast_ofNat, Nat.cast_one] at hω_le
    linarith
  exact hE_ne (measure_mono_null hsub hle)

/-! ### Part 4: Data-Stability Constant $C_0$ and Unscaled Noisy Mean-Square Bound -/

section PrintedStabilityConst

variable {N : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Fin N → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- Literal data-stability constant
$C_0^{\mathrm{printed}} =
\frac{\gamma_0^2}{2 \gamma_0 - \gamma_0^2 \|A\|^2 - 2 m \gamma_1^2 L / N} +
\frac{m \gamma_1^2}{2 N (1 - \gamma_1 L)}$
with $\gamma_1^2$ in the second numerator. -/
noncomputable def svrgPrintedStabilityConst [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ)
    (γ₀ γ₁ : ℝ) : ℝ :=
  γ₀ ^ 2 /
      (2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
        2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) +
    (m : ℝ) * γ₁ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A))

theorem svrgPrintedStabilityConst_def [NeZero N] (A : ∀ i : Fin N, X →L[ℝ] Y i) (m : ℕ)
    (γ₀ γ₁ : ℝ) :
    svrgPrintedStabilityConst A m γ₀ γ₁ =
      γ₀ ^ 2 /
          (2 * γ₀ - γ₀ ^ 2 * ‖piLp2 A‖ ^ 2 -
            2 * (m : ℝ) * γ₁ ^ 2 * maxSqOpNorm A / (N : ℝ)) +
        (m : ℝ) * γ₁ ^ 2 / (2 * (N : ℝ) * (1 - γ₁ * maxSqOpNorm A)) := by rfl

end PrintedStabilityConst

/-- For `N = 1`, `m = 3`, `A_0 = id_ℝ`, `γ₀ = 1 / 6`, `γ₁ = 1 / 6`, `x₀ = 0`, `y = 0`,
`yδ = PiLp.single 2 0 1`, `δ = 1`, and epoch `n = 1`, both `maxSqOpNorm` and `maxOpNorm` equal `1`
and all data-perturbation and step-size hypotheses hold, yet the mean-square perturbation is
`450241 / 1679616 > 1 / 4 = svrgPrintedStabilityConst A 3 (1 / 6) (1 / 6) * 1 * 1 ^ 2`. -/
theorem not_expect_norm_svrgOuter_sub_sq_le_printedStabilityConst :
    ‖(PiLp.single 2 0 1 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) - 0‖ ≤ (1 : ℝ) ∧
      (0 : ℝ) < 1 / 6 ∧
      0 < 1 - (1 / 6 : ℝ) * maxSqOpNorm (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) ∧
      0 < 2 * (1 / 6 : ℝ) -
          (1 / 6 : ℝ) ^ 2 * ‖piLp2 (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)‖ ^ 2 -
          2 * ((3 : ℕ) : ℝ) * (1 / 6 : ℝ) ^ 2 *
            maxSqOpNorm (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) / ((1 : ℕ) : ℝ) ∧
      maxSqOpNorm (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) =
        maxOpNorm (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) ∧
      (∫ ω, ‖svrgOuter (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
            (PiLp.single 2 0 1) 3 (1 / 6) (1 / 6) 0 1 ω -
          svrgOuter (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
            0 3 (1 / 6) (1 / 6) 0 1 ω‖ ^ 2 ∂sampleMeasure 1) = 450241 / 1679616 ∧
      svrgPrintedStabilityConst (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) 3 (1 / 6) (1 / 6) *
          ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 = 1 / 4 ∧
      ¬ ((∫ ω, ‖svrgOuter (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
              (PiLp.single 2 0 1) 3 (1 / 6) (1 / 6) 0 1 ω -
            svrgOuter (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
              0 3 (1 / 6) (1 / 6) 0 1 ω‖ ^ 2 ∂sampleMeasure 1) ≤
          svrgPrintedStabilityConst (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
            3 (1 / 6) (1 / 6) * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2) := by
  let A : ∀ _ : Fin 1, ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let yδ : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := PiLp.single 2 0 1
  have hA : (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) = firstCoordOp 1 1 := by
    funext i
    rw [Subsingleton.elim i 0, firstCoordOp_zero, one_smul]
  have hyδ_norm : ‖yδ - 0‖ ≤ (1 : ℝ) := by
    rw [sub_zero, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  have hfg (x : ℝ) : svrgFullGrad A yδ x = x - 1 := by
    rw [svrgFullGrad_def, piLp2_adjoint_apply, Finset.sum_eq_single (0 : Fin 1)]
    · dsimp only [A, yδ]
      rw [ContinuousLinearMap.adjoint_id, PiLp.sub_apply, piLp2_apply,
        PiLp.single_eq_same, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
    · intro i _ hi
      exact absurd (Subsingleton.elim i 0) hi
    · intro h0
      exact absurd (Finset.mem_univ (0 : Fin 1)) h0
  have hsg (x : ℝ) (i : Fin 1) : svrgStochGrad A yδ 0 x i = x - 1 := by
    rw [svrgStochGrad_def, hfg 0]
    dsimp only [A]
    rw [ContinuousLinearMap.adjoint_id]
    simp only [ContinuousLinearMap.id_apply, sub_zero, Nat.cast_one, inv_one, one_smul]
    ring
  have hpath (ω : SamplePath 1) :
      ‖svrgOuter A yδ 3 (1 / 6) (1 / 6) 0 1 ω -
          svrgOuter A 0 3 (1 / 6) (1 / 6) 0 1 ω‖ ^ 2 = 450241 / 1679616 := by
    rw [svrgOuter_sub_svrgOuter, sub_zero, sub_self, svrgOuter_succ, svrgInner_succ,
      svrgInner_succ, svrgInner_succ, svrgInner_zero, svrgOuter_zero, hfg, hsg, hsg, hsg]
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
  have hint :
      (∫ ω, ‖svrgOuter A yδ 3 (1 / 6) (1 / 6) 0 1 ω -
          svrgOuter A 0 3 (1 / 6) (1 / 6) 0 1 ω‖ ^ 2 ∂sampleMeasure 1) = 450241 / 1679616 := by
    simp_rw [hpath]
    rw [integral_const]
    simp
  have hC :
      svrgPrintedStabilityConst A 3 (1 / 6) (1 / 6) * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2 = 1 / 4 := by
    dsimp only [A]
    rw [svrgPrintedStabilityConst_def, hA, maxSqOpNorm_firstCoordOp, opNorm_sq_piLp2_firstCoordOp]
    norm_num
  refine ⟨hyδ_norm, by norm_num,
    by rw [hA, maxSqOpNorm_firstCoordOp]; norm_num,
    by rw [hA, opNorm_sq_piLp2_firstCoordOp, maxSqOpNorm_firstCoordOp]; norm_num,
    by rw [hA, maxSqOpNorm_firstCoordOp, maxOpNorm_firstCoordOp]; norm_num,
    hint, hC, ?_⟩
  change ¬ ((∫ ω, ‖svrgOuter A yδ 3 (1 / 6) (1 / 6) 0 1 ω -
        svrgOuter A 0 3 (1 / 6) (1 / 6) 0 1 ω‖ ^ 2 ∂sampleMeasure 1) ≤
      svrgPrintedStabilityConst A 3 (1 / 6) (1 / 6) * ((1 : ℕ) : ℝ) * (1 : ℝ) ^ 2)
  rw [hint, hC]
  norm_num

/-- For `N = 1`, `m = 1`, `A_0 = id_ℝ`, `γ₀ = 1 / 2`, `γ₁ = 1 / 100`, `x₀ = 1`, `xdag = 0`,
`lamdag = PiLp.single 2 0 (-1)`, `y = 0`, `yδ = PiLp.single 2 0 3`, `δ = 3`, and epoch `n = 1`,
all data-perturbation, step-size, minimal-norm solution, and benchmark source-condition hypotheses
hold, yet the unscaled noisy mean-square bound omitting the factor of `2` fails. -/
theorem not_expect_norm_svrgOuter_noisy_sub_sq_le_unscaled :
    ‖(PiLp.single 2 0 3 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) - 0‖ ≤ (3 : ℝ) ∧
      (0 : ℝ) < 1 / 2 ∧
      (0 : ℝ) < 1 / 100 ∧
      0 < 1 - (1 / 100 : ℝ) * maxSqOpNorm (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) ∧
      0 < 2 * (1 / 2 : ℝ) -
          (1 / 2 : ℝ) ^ 2 * ‖piLp2 (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)‖ ^ 2 -
          2 * ((1 : ℕ) : ℝ) * (1 / 100 : ℝ) ^ 2 *
            maxSqOpNorm (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) / ((1 : ℕ) : ℝ) ∧
      maxSqOpNorm (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) =
        maxOpNorm (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) ∧
      IsMinimalNormSolution (piLp2 (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)) 0 (1 : ℝ) 0 ∧
      (0 : ℝ) - 1 =
        (piLp2 (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)).adjoint (PiLp.single 2 0 (-1)) ∧
      ¬ ((∫ ω, ‖svrgOuter (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
              (PiLp.single 2 0 3) 1 (1 / 2) (1 / 100) 1 1 ω - 0‖ ^ 2 ∂sampleMeasure 1) ≤
          (‖(1 : ℝ) - 0‖ ^ 2 +
              svrgRateEta (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) 1 (1 / 2) (1 / 100) *
                ‖(PiLp.single 2 0 (-1) : PiLp 2 (fun _ : Fin 1 ↦ ℝ))‖ ^ 2) /
            (2 * (1 / 2 : ℝ) *
              svrgRateEta (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) 1 (1 / 2) (1 / 100) *
              (((1 : ℕ) : ℝ) + 1)) +
          svrgStabilityConst (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) 1 (1 / 2) (1 / 100) *
            ((1 : ℕ) : ℝ) * (3 : ℝ) ^ 2) := by
  let A : ∀ _ : Fin 1, ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let yδ : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := PiLp.single 2 0 3
  let lamdag : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := PiLp.single 2 0 (-1)
  have hA : (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ) = firstCoordOp 1 1 := by
    funext i
    rw [Subsingleton.elim i 0, firstCoordOp_zero, one_smul]
  have hyδ_norm : ‖yδ - 0‖ ≤ (3 : ℝ) := by
    rw [sub_zero, PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  obtain ⟨hmin, hsc⟩ := isMinimalNormSolution_firstCoordOp_zero 1 one_ne_zero 1
  rw [← hA] at hmin hsc
  have hdiv : (-(1 : ℝ) / 1) = (-1 : ℝ) := by ring
  rw [hdiv] at hsc
  have hfg (x : ℝ) : svrgFullGrad A yδ x = x - 3 := by
    rw [svrgFullGrad_def, piLp2_adjoint_apply, Finset.sum_eq_single (0 : Fin 1)]
    · dsimp only [A, yδ]
      rw [ContinuousLinearMap.adjoint_id, PiLp.sub_apply, piLp2_apply,
        PiLp.single_eq_same, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
    · intro i _ hi
      exact absurd (Subsingleton.elim i 0) hi
    · intro h0
      exact absurd (Finset.mem_univ (0 : Fin 1)) h0
  have hsg (x : ℝ) (i : Fin 1) : svrgStochGrad A yδ 1 x i = x - 3 := by
    rw [svrgStochGrad_def, hfg 1]
    dsimp only [A]
    rw [ContinuousLinearMap.adjoint_id]
    simp only [ContinuousLinearMap.id_apply, Nat.cast_one, inv_one, one_smul]
    ring
  have hpath (ω : SamplePath 1) :
      ‖svrgOuter A yδ 1 (1 / 2) (1 / 100) 1 1 ω - 0‖ ^ 2 = 40401 / 10000 := by
    rw [svrgOuter_succ, svrgInner_succ, svrgInner_zero, svrgOuter_zero, hfg, hsg]
    simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
  have hint :
      (∫ ω, ‖svrgOuter A yδ 1 (1 / 2) (1 / 100) 1 1 ω - 0‖ ^ 2 ∂sampleMeasure 1) =
        40401 / 10000 := by
    simp_rw [hpath]
    rw [integral_const]
    simp
  have hη : svrgRateEta A 1 (1 / 2) (1 / 100) = 3749 / 1251 := by
    dsimp only [A]
    rw [svrgRateEta_def, hA, maxSqOpNorm_firstCoordOp, opNorm_sq_piLp2_firstCoordOp,
      min_eq_right (by norm_num)]
    norm_num
  have hC₀ : svrgStabilityConst A 1 (1 / 2) (1 / 100) = 1250 / 3749 + 1 / 198 := by
    dsimp only [A]
    rw [svrgStabilityConst_def, hA, maxSqOpNorm_firstCoordOp, opNorm_sq_piLp2_firstCoordOp]
    norm_num
  have hlam : ‖lamdag‖ = 1 := by
    dsimp only [lamdag]
    rw [PiLp.norm_single, Real.norm_eq_abs]
    norm_num
  refine ⟨hyδ_norm, by norm_num, by norm_num,
    by rw [hA, maxSqOpNorm_firstCoordOp]; norm_num,
    by rw [hA, opNorm_sq_piLp2_firstCoordOp, maxSqOpNorm_firstCoordOp]; norm_num,
    by rw [hA, maxSqOpNorm_firstCoordOp, maxOpNorm_firstCoordOp]; norm_num,
    hmin, hsc, ?_⟩
  change ¬ ((∫ ω, ‖svrgOuter A yδ 1 (1 / 2) (1 / 100) 1 1 ω - 0‖ ^ 2 ∂sampleMeasure 1) ≤
      (‖(1 : ℝ) - 0‖ ^ 2 + svrgRateEta A 1 (1 / 2) (1 / 100) * ‖lamdag‖ ^ 2) /
        (2 * (1 / 2 : ℝ) * svrgRateEta A 1 (1 / 2) (1 / 100) * (((1 : ℕ) : ℝ) + 1)) +
      svrgStabilityConst A 1 (1 / 2) (1 / 100) * ((1 : ℕ) : ℝ) * (3 : ℝ) ^ 2)
  rw [hint, hη, hC₀, hlam, sub_zero, norm_one]
  norm_num

/-! ### Part 5: Unshifted Fredholm Midpoint Collocation Formula -/

/-- Literal midpoint collocation formula $((i + 1 / 2)(d - c)) / N$ (`0`-indexed `i : Fin N`,
corresponding to `1`-indexed $(i_1 - 0.5)(d - c) / N$) omitting the left-endpoint shift `c +`. -/
noncomputable def fredholmPrintedNode (c d : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  ((i : ℝ) + 1 / 2) * (d - c) / (N : ℝ)

theorem fredholmPrintedNode_def (c d : ℝ) (N : ℕ) (i : Fin N) :
    fredholmPrintedNode c d N i = ((i : ℝ) + 1 / 2) * (d - c) / (N : ℝ) := by rfl

/-- For every symmetric interval `[-a, a]` with `a > 0` and every discretization size `N ≥ 2`, the
final node `fredholmPrintedNode (-a) a N ⟨N - 1, _⟩` lies strictly outside `Set.Icc (-a) a`. -/
theorem fredholmPrintedNode_notMem_symmetric_Icc {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 2 ≤ N) :
    fredholmPrintedNode (-a) a N ⟨N - 1, by omega⟩ ∉ Set.Icc (-a) a := by
  intro hmem
  have hle : fredholmPrintedNode (-a) a N ⟨N - 1, by omega⟩ ≤ a := hmem.2
  rw [fredholmPrintedNode_def] at hle
  dsimp only at hle
  have hN1 : 1 ≤ N := by omega
  rw [Nat.cast_sub hN1, Nat.cast_one] at hle
  have hN_two : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  rw [div_le_iff₀ hN_pos] at hle
  nlinarith

/-- For every discretization size `N ≥ 2`, the final unshifted collocation node on `[-6, 6]` lies
outside `Set.Icc (-6 : ℝ) 6`. -/
theorem fredholmPrintedNode_notMem_phillips_Icc {N : ℕ} (hN : 2 ≤ N) :
    fredholmPrintedNode (-6) 6 N ⟨N - 1, by omega⟩ ∉ Set.Icc (-6 : ℝ) 6 :=
  fredholmPrintedNode_notMem_symmetric_Icc (by norm_num) hN

/-- For every discretization size `N ≥ 2`, the final unshifted collocation node on
`[-(π / 2), π / 2]` lies outside `Set.Icc (-(Real.pi / 2)) (Real.pi / 2)`. -/
theorem fredholmPrintedNode_notMem_shaw_Icc {N : ℕ} (hN : 2 ≤ N) :
    fredholmPrintedNode (-(Real.pi / 2)) (Real.pi / 2) N ⟨N - 1, by omega⟩ ∉
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
  fredholmPrintedNode_notMem_symmetric_Icc (div_pos Real.pi_pos zero_lt_two) hN

end Papers.arxiv_2403_12460
