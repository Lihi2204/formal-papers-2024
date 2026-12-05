module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Jiancheng An,
   Pandelis Kourtessis, Tharmalingam Ratnarajah, Symeon Chatzinotas, "Achievable Rate
   Optimization for Stacked Intelligent Metasurface-Assisted Holographic MIMO Communications",
   arXiv:2402.16415 (v1), https://arxiv.org/abs/2402.16415. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16415.Projections
public import Papers.arxiv_2402_16415.Smoothness

/-!
# Convergence of Algorithm 1, Armijo Backtracking, Complexity, Erratum 4, and Witnesses

This module establishes the global convergence and critical-point guarantees of Algorithm 1
(Theorem 2), finite termination of the Armijo–Goldstein backtracking line search, the
per-iteration computational complexity formula from Section IV.B, counterexamples documenting
Erratum 4 in Theorem 2 and Appendix D, and a joint non-vacuity witness on a non-degenerate
`2×2` multi-layer SIM-assisted HMIMO system.

## Main declarations

- **First-order criticality and repaired Theorem 2**: `IsCriticalPoint`,
  `isCriticalPoint_of_proxFixed`, `algoOne_convergence_and_criticality`,
  `algoOne_achievableRate_convergence`.
- **Armijo–Goldstein backtracking termination**: `exists_armijo_backtrack_algoOne`,
  `exists_armijo_backtrack_achievableRate`.
- **Section IV.B complexity analysis**: `paperAlgoOneComplexity`,
  `paperAlgoOneComplexity_eq_expanded`, `paperAlgoOneComplexity_le_cubic`.
- **Erratum 4 counterexamples**: `erratum_thm2_vanishing_stepsize_counterexample`,
  `erratum_appD_torus_convex_vi_counterexample`.
- **Joint non-vacuity witness**: `twoByTwo_joint_nonvacuity_witness`.

## Source correspondence & errata

Corresponds to Section IV.A (Theorem 2 and Armijo–Goldstein backtracking),
Section IV.B (complexity analysis), and Appendix D of
`StackedMIMOCapacity.tex`. In `arXiv:2402.16415v1`, Theorem 2 omits
the uniform positive lower bound `0 < μMin ≤ μ_n^q` on step sizes, and Appendix D applies a convex
variational inequality to the non-convex unit-modulus SIM manifolds `Φ_l, Ψ_k`.
-/

public section
noncomputable section

open Filter Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius
  MatrixOrder

namespace Papers.arxiv_2402_16415

/-! ### 1. First-Order Criticality and Repaired Theorem 2 -/
section ConvergenceTheory

/-- First-order criticality of `xStar = (Q*, φ*, ψ*)` for Problem `(P)`:
1. `xStar ∈ simFeasibleSet cfg`;
2. convex variational inequality `⟪∇_Q f(x*), Q - Q*⟫_ℝ ≤ 0` for all `Q ∈ covFeasibleSet cfg`;
3. Riemannian unit-modulus stationarity `Im(conj(∇_{φ_l} f(x*)_m) * φ*_l,m) = 0` for all `l, m`;
4. Riemannian unit-modulus stationarity `Im(conj(∇_{ψ_k} f(x*)_n) * ψ*_k,n) = 0` for all `k, n`. -/
@[expose] def IsCriticalPoint (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (xStar : SimState cfg) : Prop :=
  xStar ∈ simFeasibleSet cfg ∧
    (∀ Q ∈ covFeasibleSet cfg,
      ⟪covGrad cfg G (Optimization.block₁ xStar) (Optimization.block₂ xStar)
          (Optimization.block₃ xStar),
        Q - Optimization.block₁ xStar⟫_ℝ ≤ 0) ∧
    (∀ (l : Fin cfg.txLayers) (m : Fin cfg.txAtoms),
      (star (txWirtingerGrad cfg G (Optimization.block₁ xStar) (Optimization.block₂ xStar)
          (Optimization.block₃ xStar) l m) *
        Optimization.block₂ xStar l m).im = 0) ∧
    (∀ (k : Fin cfg.rxLayers) (n : Fin cfg.rxAtoms),
      (star (rxWirtingerGrad cfg G (Optimization.block₁ xStar) (Optimization.block₂ xStar)
          (Optimization.block₃ xStar) k n) *
        Optimization.block₃ xStar k n).im = 0)

/-- Definitional unfolding of `IsCriticalPoint`. -/
theorem isCriticalPoint_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (xStar : SimState cfg) :
    IsCriticalPoint cfg G xStar =
      (xStar ∈ simFeasibleSet cfg ∧
        (∀ Q ∈ covFeasibleSet cfg,
          ⟪covGrad cfg G (Optimization.block₁ xStar) (Optimization.block₂ xStar)
              (Optimization.block₃ xStar),
            Q - Optimization.block₁ xStar⟫_ℝ ≤ 0) ∧
        (∀ (l : Fin cfg.txLayers) (m : Fin cfg.txAtoms),
          (star (txWirtingerGrad cfg G (Optimization.block₁ xStar) (Optimization.block₂ xStar)
              (Optimization.block₃ xStar) l m) *
            Optimization.block₂ xStar l m).im = 0) ∧
        (∀ (k : Fin cfg.rxLayers) (n : Fin cfg.rxAtoms),
          (star (rxWirtingerGrad cfg G (Optimization.block₁ xStar) (Optimization.block₂ xStar)
              (Optimization.block₃ xStar) k n) *
            Optimization.block₃ xStar k n).im = 0)) := rfl

/-- Any proximal fixed point of the three-block projected Wirtinger ascent update with strictly
positive step sizes `(μ₁, μ₂, μ₃)` satisfies `IsCriticalPoint cfg G xStar`. -/
theorem isCriticalPoint_of_proxFixed {cfg : SimConfig}
    {G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ} {xStar : SimState cfg}
    {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hp₁ : Optimization.IsMetricProjOf (covFeasibleSet cfg)
      (Optimization.block₁ xStar + μ₁ • covGrad cfg G (Optimization.block₁ xStar)
        (Optimization.block₂ xStar) (Optimization.block₃ xStar))
      (Optimization.block₁ xStar))
    (hp₂ : Optimization.IsMetricProjOf (txPhaseSet cfg)
      (Optimization.block₂ xStar + μ₂ • txWirtingerGrad cfg G (Optimization.block₁ xStar)
        (Optimization.block₂ xStar) (Optimization.block₃ xStar))
      (Optimization.block₂ xStar))
    (hp₃ : Optimization.IsMetricProjOf (rxPhaseSet cfg)
      (Optimization.block₃ xStar + μ₃ • rxWirtingerGrad cfg G (Optimization.block₁ xStar)
        (Optimization.block₂ xStar) (Optimization.block₃ xStar))
      (Optimization.block₃ xStar)) :
    IsCriticalPoint cfg G xStar := by
  refine ⟨⟨hp₁.mem, hp₂.mem, hp₃.mem⟩,
    fun Q hQ ↦ hp₁.inner_sub_le_zero_of_convex (convex_covFeasibleSet cfg) hμ₁ hQ,
    fun l m ↦ ?_, fun k n ↦ ?_⟩
  · have htx := Optimization.im_star_mul_eq_zero_of_isMetricProjOf_layeredTorusSet hμ₂ hp₂ l m
    simpa [PiLp.smul_apply] using htx
  · have hrx := Optimization.im_star_mul_eq_zero_of_isMetricProjOf_layeredTorusSet hμ₃ hp₃ k n
    simpa [PiLp.smul_apply] using hrx

/-- **Repaired Theorem 2 (global convergence and criticality of Algorithm 1)**:
given `IsAlgoOneSeq cfg G μ x` starting at `x 0 ∈ simFeasibleSet cfg` with uniformly bounded
positive step sizes `0 < μMin ≤ μ_n^q ≤ μMax` (`q = 1, 2, 3`) satisfying
`smoothnessConst cfg G * μMax < 1`:
1. every iterate remains in the compact feasible set `simFeasibleSet cfg`;
2. `objFnState cfg G (x n)` is monotone nondecreasing and converges to a finite limit `fStar`;
3. `∑ n, ‖x (n + 1) - x n‖ ^ 2 < ∞` and `‖x (n + 1) - x n‖ → 0`;
4. `x` possesses at least one cluster point `xStar ∈ simFeasibleSet cfg`, and every cluster point
   `xStar` satisfies `IsCriticalPoint cfg G xStar`. -/
theorem algoOne_convergence_and_criticality {cfg : SimConfig}
    {G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ} {μ : ℕ → ℝ × ℝ × ℝ}
    {x : ℕ → SimState cfg} (hx0 : x 0 ∈ simFeasibleSet cfg)
    (hseq : IsAlgoOneSeq cfg G μ x) {μMin μMax : ℝ} (hμMin : 0 < μMin)
    (hμ_bounds : ∀ n,
      (μMin ≤ (μ n).1 ∧ (μ n).1 ≤ μMax) ∧
      (μMin ≤ (μ n).2.1 ∧ (μ n).2.1 ≤ μMax) ∧
      (μMin ≤ (μ n).2.2 ∧ (μ n).2.2 ≤ μMax))
    (hLμ : smoothnessConst cfg G * μMax < 1) :
    (∀ n, x n ∈ simFeasibleSet cfg) ∧
    Monotone (fun n ↦ objFnState cfg G (x n)) ∧
    (∃ fStar : ℝ, Tendsto (fun n ↦ objFnState cfg G (x n)) atTop (𝓝 fStar)) ∧
    Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) ∧
    Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) ∧
    (∃ xStar ∈ simFeasibleSet cfg,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
    (∀ xStar, MapClusterPt xStar atTop x → IsCriticalPoint cfg G xStar) := by
  have hasc := (isAlgoOneSeq_iff_isThreeBlockProjAscent cfg G μ x).mp hseq
  have hμMax_pos : 0 < μMax := hμMin.trans_le ((hμ_bounds 0).1.1.trans (hμ_bounds 0).1.2)
  have hhalf_pos : 0 < μMin / 2 := half_pos hμMin
  have hhalf_le : μMin / 2 ≤ μMin := half_le_self hμMin.le
  have hMax_half : μMax / 2 ≤ μMax := half_le_self hμMax_pos.le
  have hbounds' : ∀ n,
      (μMin / 2 ≤ (μ n).1 ∧ (μ n).1 ≤ μMax) ∧
      (μMin / 2 ≤ (μ n).2.1 / 2 ∧ (μ n).2.1 / 2 ≤ μMax) ∧
      (μMin / 2 ≤ (μ n).2.2 / 2 ∧ (μ n).2.2 / 2 ≤ μMax) := fun n ↦ by
    obtain ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ⟨h3l, h3u⟩⟩ := hμ_bounds n
    exact ⟨⟨hhalf_le.trans h1l, h1u⟩,
      ⟨div_le_div_of_nonneg_right h2l zero_le_two,
        (div_le_div_of_nonneg_right h2u zero_le_two).trans hMax_half⟩,
      ⟨div_le_div_of_nonneg_right h3l zero_le_two,
        (div_le_div_of_nonneg_right h3u zero_le_two).trans hMax_half⟩⟩
  have hconv := Optimization.threeBlockProjAscent_convergence
    (isSmoothOn_objFnState_polydisk cfg G) (convex_polydiskFeasibleSet cfg)
    (isCompact_covFeasibleSet cfg) (isCompact_txPhaseSet cfg) (isCompact_rxPhaseSet cfg)
    (simFeasibleSet_subset_polydiskFeasibleSet cfg) hx0 hasc hhalf_pos hbounds' hLμ
  refine ⟨hseq.mem hx0, hconv.2.1, hconv.2.2.1, hconv.2.2.2.1, hconv.2.2.2.2.1,
    hconv.2.2.2.2.2.1, fun xStar hcl ↦ ?_⟩
  obtain ⟨_, μStar₁, μStar₂, μStar₃, hμ1, hμ2, hμ3, hp1, hp2, hp3⟩ :=
    hconv.2.2.2.2.2.2 xStar hcl
  rw [block₁_gradState] at hp1
  rw [block₂_gradState, gradTx_def, smul_smul] at hp2
  rw [block₃_gradState, gradRx_def, smul_smul] at hp3
  exact isCriticalPoint_of_proxFixed (hhalf_pos.trans_le hμ1.1)
    (mul_pos (hhalf_pos.trans_le hμ2.1) two_pos)
    (mul_pos (hhalf_pos.trans_le hμ3.1) two_pos) hp1 hp2 hp3

/-- Monotone convergence of the base-2 achievable rate `achievableRateState cfg G (x n)` along
Algorithm 1. -/
theorem algoOne_achievableRate_convergence {cfg : SimConfig}
    {G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ} {μ : ℕ → ℝ × ℝ × ℝ}
    {x : ℕ → SimState cfg} (hx0 : x 0 ∈ simFeasibleSet cfg)
    (hseq : IsAlgoOneSeq cfg G μ x) {μMin μMax : ℝ} (hμMin : 0 < μMin)
    (hμ_bounds : ∀ n,
      (μMin ≤ (μ n).1 ∧ (μ n).1 ≤ μMax) ∧
      (μMin ≤ (μ n).2.1 ∧ (μ n).2.1 ≤ μMax) ∧
      (μMin ≤ (μ n).2.2 ∧ (μ n).2.2 ≤ μMax))
    (hLμ : smoothnessConst cfg G * μMax < 1) :
    Monotone (fun n ↦ achievableRateState cfg G (x n)) ∧
    ∃ rStar : ℝ, Tendsto (fun n ↦ achievableRateState cfg G (x n)) atTop (𝓝 rStar) := by
  have hconv := algoOne_convergence_and_criticality hx0 hseq hμMin hμ_bounds hLμ
  have hlog : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  obtain ⟨fStar, hfStar⟩ := hconv.2.2.1
  refine ⟨fun m n hmn ↦ ?_, (Real.log 2)⁻¹ * fStar, ?_⟩
  · dsimp only
    rw [achievableRateState_def, achievableRateState_def, achievableRate_def, achievableRate_def,
      div_eq_inv_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hconv.2.1 hmn) hlog
  · simp_rw [achievableRateState_def, achievableRate_def, div_eq_inv_mul, ← objFnState_def]
    exact hfStar.const_mul (Real.log 2)⁻¹

end ConvergenceTheory

/-! ### 2. Finite Termination of Armijo–Goldstein Backtracking -/
section ArmijoBacktracking

/-- **Finite termination of Armijo–Goldstein backtracking (`(48)–(52)`)**: given
`x ∈ simFeasibleSet cfg`, initial step scales `L₁, L₂, L₃ > 0`, contraction factor `ρ ∈ (0, 1)`,
and sufficient-ascent parameters `δ₁, δ₂, δ₃ > 0`, there exists a finite exponent `κ : ℕ` such
that the Algorithm 1 step with `μ_q = L_q * ρ ^ κ` satisfies the Armijo–Goldstein ascent
condition `(52)`. -/
theorem exists_armijo_backtrack_algoOne {cfg : SimConfig}
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {x : SimState cfg}
    (hx : x ∈ simFeasibleSet cfg) {L₁ L₂ L₃ ρ δ₁ δ₂ δ₃ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) (hρ : ρ ∈ Set.Ioo 0 1)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) :
    ∃ κ : ℕ,
      let μ : ℝ × ℝ × ℝ := (L₁ * ρ ^ κ, L₂ * ρ ^ κ, L₃ * ρ ^ κ)
      let x' : SimState cfg := algoOneStep cfg G μ x
      objFnState cfg G x +
        δ₁ * ‖Optimization.block₁ x' - Optimization.block₁ x‖ ^ 2 +
        δ₂ * ‖Optimization.block₂ x' - Optimization.block₂ x‖ ^ 2 +
        δ₃ * ‖Optimization.block₃ x' - Optimization.block₃ x‖ ^ 2 ≤
          objFnState cfg G x' := by
  have hP : 0 ≤ cfg.maxPower := le_trans (RCLike.nonneg_iff.mp hx.1.1.trace_nonneg).1 hx.1.2
  obtain ⟨κ, hκ⟩ := Optimization.exists_armijo_backtrack_threeBlock
    (isSmoothOn_objFnState_polydisk cfg G) (convex_polydiskFeasibleSet cfg)
    (simFeasibleSet_subset_polydiskFeasibleSet cfg) hx
    hL₁ (half_pos hL₂) (half_pos hL₃) hρ hδ₁ hδ₂ hδ₃
  refine ⟨κ, ?_⟩
  dsimp only
  set μ : ℝ × ℝ × ℝ := (L₁ * ρ ^ κ, L₂ * ρ ^ κ, L₃ * ρ ^ κ)
  have hp := algoOneStep_isMetricProjOf hP G μ x
  have hp1 : Optimization.IsMetricProjOf (covFeasibleSet cfg)
      (Optimization.block₁ x + (L₁ * ρ ^ κ) • Optimization.block₁ (gradState cfg G x))
      (Optimization.block₁ (algoOneStep cfg G μ x)) := by
    rw [block₁_gradState]; exact hp.1
  have hp2 : Optimization.IsMetricProjOf (txPhaseSet cfg)
      (Optimization.block₂ x + (L₂ / 2 * ρ ^ κ) • Optimization.block₂ (gradState cfg G x))
      (Optimization.block₂ (algoOneStep cfg G μ x)) := by
    rw [block₂_gradState, gradTx_def, smul_smul, show L₂ / 2 * ρ ^ κ * 2 = L₂ * ρ ^ κ by ring]
    exact hp.2.1
  have hp3 : Optimization.IsMetricProjOf (rxPhaseSet cfg)
      (Optimization.block₃ x + (L₃ / 2 * ρ ^ κ) • Optimization.block₃ (gradState cfg G x))
      (Optimization.block₃ (algoOneStep cfg G μ x)) := by
    rw [block₃_gradState, gradRx_def, smul_smul, show L₃ / 2 * ρ ^ κ * 2 = L₃ * ρ ^ κ by ring]
    exact hp.2.2
  exact hκ (algoOneStep cfg G μ x) hp1 hp2 hp3

/-- Finite termination of Armijo–Goldstein backtracking for the base-2 achievable rate
`achievableRateState cfg G`. -/
theorem exists_armijo_backtrack_achievableRate {cfg : SimConfig}
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {x : SimState cfg}
    (hx : x ∈ simFeasibleSet cfg) {L₁ L₂ L₃ ρ δ₁ δ₂ δ₃ : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hL₃ : 0 < L₃) (hρ : ρ ∈ Set.Ioo 0 1)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) :
    ∃ κ : ℕ,
      let μ : ℝ × ℝ × ℝ := (L₁ * ρ ^ κ, L₂ * ρ ^ κ, L₃ * ρ ^ κ)
      let x' : SimState cfg := algoOneStep cfg G μ x
      achievableRateState cfg G x +
        ((Real.log 2)⁻¹ * δ₁) * ‖Optimization.block₁ x' - Optimization.block₁ x‖ ^ 2 +
        ((Real.log 2)⁻¹ * δ₂) * ‖Optimization.block₂ x' - Optimization.block₂ x‖ ^ 2 +
        ((Real.log 2)⁻¹ * δ₃) * ‖Optimization.block₃ x' - Optimization.block₃ x‖ ^ 2 ≤
          achievableRateState cfg G x' := by
  obtain ⟨κ, hκ⟩ := exists_armijo_backtrack_algoOne G hx hL₁ hL₂ hL₃ hρ hδ₁ hδ₂ hδ₃
  refine ⟨κ, ?_⟩
  dsimp only at hκ ⊢
  have hlog : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_pos one_lt_two).le
  rw [achievableRateState_def, achievableRateState_def, achievableRate_def, achievableRate_def,
    ← objFnState_def, ← objFnState_def, div_eq_inv_mul, div_eq_inv_mul]
  have hmul := mul_le_mul_of_nonneg_left hκ hlog
  have hdist :
      (Real.log 2)⁻¹ * (objFnState cfg G x +
        δ₁ * ‖Optimization.block₁ (algoOneStep cfg G (L₁ * ρ ^ κ, L₂ * ρ ^ κ, L₃ * ρ ^ κ) x) -
          Optimization.block₁ x‖ ^ 2 +
        δ₂ * ‖Optimization.block₂ (algoOneStep cfg G (L₁ * ρ ^ κ, L₂ * ρ ^ κ, L₃ * ρ ^ κ) x) -
          Optimization.block₂ x‖ ^ 2 +
        δ₃ * ‖Optimization.block₃ (algoOneStep cfg G (L₁ * ρ ^ κ, L₂ * ρ ^ κ, L₃ * ρ ^ κ) x) -
          Optimization.block₃ x‖ ^ 2) =
      (Real.log 2)⁻¹ * objFnState cfg G x +
        ((Real.log 2)⁻¹ * δ₁) *
          ‖Optimization.block₁ (algoOneStep cfg G (L₁ * ρ ^ κ, L₂ * ρ ^ κ, L₃ * ρ ^ κ) x) -
            Optimization.block₁ x‖ ^ 2 +
        ((Real.log 2)⁻¹ * δ₂) *
          ‖Optimization.block₂ (algoOneStep cfg G (L₁ * ρ ^ κ, L₂ * ρ ^ κ, L₃ * ρ ^ κ) x) -
            Optimization.block₂ x‖ ^ 2 +
        ((Real.log 2)⁻¹ * δ₃) *
          ‖Optimization.block₃ (algoOneStep cfg G (L₁ * ρ ^ κ, L₂ * ρ ^ κ, L₃ * ρ ^ κ) x) -
            Optimization.block₃ x‖ ^ 2 := by ring
  linarith

end ArmijoBacktracking

/-! ### 3. Section IV.B Per-Iteration Complexity Analysis -/
section ComplexityAnalysis

/-- Per-iteration complex-multiplication count `C_{Alg.1, IT}` from Section IV.B `(56)` of
`arXiv:2402.16415v1`. -/
@[expose] def paperAlgoOneComplexity (cfg : SimConfig) : ℝ :=
  (cfg.txAntennas : ℝ) ^ 3 + 2 * (cfg.txAntennas : ℝ) ^ 2 +
    ((cfg.txAntennas : ℝ) ^ 2 + (cfg.txAntennas : ℝ)) * (cfg.txAntennas : ℝ) / 2 +
    (cfg.rxAtoms : ℝ) * (cfg.rxAntennas : ℝ) ^ 2 +
    (cfg.txAntennas : ℝ) * (cfg.rxAntennas : ℝ) ^ 2 +
    (cfg.txAtoms : ℝ) ^ 2 * (cfg.txAntennas : ℝ) +
    (cfg.txAtoms : ℝ) * (cfg.txAntennas : ℝ) ^ 2 +
    2 * (cfg.txAntennas : ℝ) ^ 2 * (cfg.rxAntennas : ℝ) +
    (cfg.txAntennas : ℝ) ^ 2 * (cfg.txAtoms : ℝ) +
    (cfg.rxAntennas : ℝ) ^ 2 * (cfg.rxAtoms : ℝ) +
    (cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) * ((cfg.txAntennas : ℝ) + (cfg.rxAntennas : ℝ)) +
    ((cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) + 3) * ((cfg.txAtoms : ℝ) + (cfg.rxAtoms : ℝ)) +
    ((cfg.txLayers : ℝ) - 2) * (cfg.txAtoms : ℝ) ^ 3 +
    ((cfg.rxLayers : ℝ) - 2) * (cfg.rxAtoms : ℝ) ^ 3

/-- Definitional unfolding of `paperAlgoOneComplexity`. -/
theorem paperAlgoOneComplexity_def (cfg : SimConfig) :
    paperAlgoOneComplexity cfg =
      (cfg.txAntennas : ℝ) ^ 3 + 2 * (cfg.txAntennas : ℝ) ^ 2 +
        ((cfg.txAntennas : ℝ) ^ 2 + (cfg.txAntennas : ℝ)) * (cfg.txAntennas : ℝ) / 2 +
        (cfg.rxAtoms : ℝ) * (cfg.rxAntennas : ℝ) ^ 2 +
        (cfg.txAntennas : ℝ) * (cfg.rxAntennas : ℝ) ^ 2 +
        (cfg.txAtoms : ℝ) ^ 2 * (cfg.txAntennas : ℝ) +
        (cfg.txAtoms : ℝ) * (cfg.txAntennas : ℝ) ^ 2 +
        2 * (cfg.txAntennas : ℝ) ^ 2 * (cfg.rxAntennas : ℝ) +
        (cfg.txAntennas : ℝ) ^ 2 * (cfg.txAtoms : ℝ) +
        (cfg.rxAntennas : ℝ) ^ 2 * (cfg.rxAtoms : ℝ) +
        (cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) * ((cfg.txAntennas : ℝ) + (cfg.rxAntennas : ℝ)) +
        ((cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) + 3) * ((cfg.txAtoms : ℝ) + (cfg.rxAtoms : ℝ)) +
        ((cfg.txLayers : ℝ) - 2) * (cfg.txAtoms : ℝ) ^ 3 +
        ((cfg.rxLayers : ℝ) - 2) * (cfg.rxAtoms : ℝ) ^ 3 := rfl

/-- Expanded polynomial normal form of `paperAlgoOneComplexity` collecting like monomials. -/
theorem paperAlgoOneComplexity_eq_expanded (cfg : SimConfig) :
    paperAlgoOneComplexity cfg =
      (3 / 2 : ℝ) * (cfg.txAntennas : ℝ) ^ 3 + (5 / 2 : ℝ) * (cfg.txAntennas : ℝ) ^ 2 +
        2 * (cfg.rxAtoms : ℝ) * (cfg.rxAntennas : ℝ) ^ 2 +
        (cfg.txAntennas : ℝ) * (cfg.rxAntennas : ℝ) ^ 2 +
        (cfg.txAtoms : ℝ) ^ 2 * (cfg.txAntennas : ℝ) +
        2 * (cfg.txAtoms : ℝ) * (cfg.txAntennas : ℝ) ^ 2 +
        2 * (cfg.txAntennas : ℝ) ^ 2 * (cfg.rxAntennas : ℝ) +
        (cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) * ((cfg.txAntennas : ℝ) + (cfg.rxAntennas : ℝ)) +
        ((cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) + 3) * ((cfg.txAtoms : ℝ) + (cfg.rxAtoms : ℝ)) +
        ((cfg.txLayers : ℝ) - 2) * (cfg.txAtoms : ℝ) ^ 3 +
        ((cfg.rxLayers : ℝ) - 2) * (cfg.rxAtoms : ℝ) ^ 3 := by
  rw [paperAlgoOneComplexity_def]; ring

/-- Cubic upper bound `O((L + K + 18) * max(M, N)^3)` on `paperAlgoOneComplexity` when
`N_t ≤ M`, `N_r ≤ N`, `2 ≤ L`, `2 ≤ K`, and `1 ≤ max(M, N)`. -/
theorem paperAlgoOneComplexity_le_cubic {cfg : SimConfig}
    (hNt : cfg.txAntennas ≤ cfg.txAtoms) (hNr : cfg.rxAntennas ≤ cfg.rxAtoms)
    (hL : 2 ≤ cfg.txLayers) (hK : 2 ≤ cfg.rxLayers)
    (hS : 1 ≤ max (cfg.txAtoms : ℝ) (cfg.rxAtoms : ℝ)) :
    paperAlgoOneComplexity cfg ≤
      ((cfg.txLayers : ℝ) + (cfg.rxLayers : ℝ) + 18) *
        (max (cfg.txAtoms : ℝ) (cfg.rxAtoms : ℝ)) ^ 3 := by
  set S : ℝ := max (cfg.txAtoms : ℝ) (cfg.rxAtoms : ℝ)
  have hM_le : (cfg.txAtoms : ℝ) ≤ S := le_max_left _ _
  have hN_le : (cfg.rxAtoms : ℝ) ≤ S := le_max_right _ _
  have hNt_le : (cfg.txAntennas : ℝ) ≤ S := (Nat.cast_le.mpr hNt).trans hM_le
  have hNr_le : (cfg.rxAntennas : ℝ) ≤ S := (Nat.cast_le.mpr hNr).trans hN_le
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hS3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have hNt2 : (cfg.txAntennas : ℝ) ^ 2 ≤ S ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) cfg.txAntennas]
  have hNr2 : (cfg.rxAntennas : ℝ) ^ 2 ≤ S ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) cfg.rxAntennas]
  have hM2 : (cfg.txAtoms : ℝ) ^ 2 ≤ S ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) cfg.txAtoms]
  have hN2 : (cfg.rxAtoms : ℝ) ^ 2 ≤ S ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) cfg.rxAtoms]
  have hNt3 : (cfg.txAntennas : ℝ) ^ 3 ≤ S ^ 3 := by
    calc (cfg.txAntennas : ℝ) ^ 3 = (cfg.txAntennas : ℝ) ^ 2 * (cfg.txAntennas : ℝ) := by ring
      _ ≤ S ^ 2 * S := mul_le_mul hNt2 hNt_le (Nat.cast_nonneg _) (by positivity)
      _ = S ^ 3 := by ring
  have hM3 : (cfg.txAtoms : ℝ) ^ 3 ≤ S ^ 3 := by
    calc (cfg.txAtoms : ℝ) ^ 3 = (cfg.txAtoms : ℝ) ^ 2 * (cfg.txAtoms : ℝ) := by ring
      _ ≤ S ^ 2 * S := mul_le_mul hM2 hM_le (Nat.cast_nonneg _) (by positivity)
      _ = S ^ 3 := by ring
  have hN3 : (cfg.rxAtoms : ℝ) ^ 3 ≤ S ^ 3 := by
    calc (cfg.rxAtoms : ℝ) ^ 3 = (cfg.rxAtoms : ℝ) ^ 2 * (cfg.rxAtoms : ℝ) := by ring
      _ ≤ S ^ 2 * S := mul_le_mul hN2 hN_le (Nat.cast_nonneg _) (by positivity)
      _ = S ^ 3 := by ring
  have hNNr2 : (cfg.rxAtoms : ℝ) * (cfg.rxAntennas : ℝ) ^ 2 ≤ S ^ 3 := by
    calc (cfg.rxAtoms : ℝ) * (cfg.rxAntennas : ℝ) ^ 2 ≤ S * S ^ 2 :=
          mul_le_mul hN_le hNr2 (sq_nonneg _) (by positivity)
      _ = S ^ 3 := by ring
  have hNtNr2 : (cfg.txAntennas : ℝ) * (cfg.rxAntennas : ℝ) ^ 2 ≤ S ^ 3 := by
    calc (cfg.txAntennas : ℝ) * (cfg.rxAntennas : ℝ) ^ 2 ≤ S * S ^ 2 :=
          mul_le_mul hNt_le hNr2 (sq_nonneg _) (by positivity)
      _ = S ^ 3 := by ring
  have hM2Nt : (cfg.txAtoms : ℝ) ^ 2 * (cfg.txAntennas : ℝ) ≤ S ^ 3 := by
    calc (cfg.txAtoms : ℝ) ^ 2 * (cfg.txAntennas : ℝ) ≤ S ^ 2 * S :=
          mul_le_mul hM2 hNt_le (Nat.cast_nonneg _) (by positivity)
      _ = S ^ 3 := by ring
  have hMNt2 : (cfg.txAtoms : ℝ) * (cfg.txAntennas : ℝ) ^ 2 ≤ S ^ 3 := by
    calc (cfg.txAtoms : ℝ) * (cfg.txAntennas : ℝ) ^ 2 ≤ S * S ^ 2 :=
          mul_le_mul hM_le hNt2 (sq_nonneg _) (by positivity)
      _ = S ^ 3 := by ring
  have hNt2Nr : (cfg.txAntennas : ℝ) ^ 2 * (cfg.rxAntennas : ℝ) ≤ S ^ 3 := by
    calc (cfg.txAntennas : ℝ) ^ 2 * (cfg.rxAntennas : ℝ) ≤ S ^ 2 * S :=
          mul_le_mul hNt2 hNr_le (Nat.cast_nonneg _) (by positivity)
      _ = S ^ 3 := by ring
  have hMN_prod : (cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) ≤ S ^ 2 := by
    calc (cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) ≤ S * S :=
          mul_le_mul hM_le hN_le (Nat.cast_nonneg _) (by positivity)
      _ = S ^ 2 := by ring
  have hMN_ant : (cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) *
      ((cfg.txAntennas : ℝ) + (cfg.rxAntennas : ℝ)) ≤ 2 * S ^ 3 := by
    calc (cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) * ((cfg.txAntennas : ℝ) + (cfg.rxAntennas : ℝ))
        ≤ S ^ 2 * (S + S) :=
          mul_le_mul hMN_prod (add_le_add hNt_le hNr_le) (by positivity) (by positivity)
      _ = 2 * S ^ 3 := by ring
  have hMN_sum : ((cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) + 3) *
      ((cfg.txAtoms : ℝ) + (cfg.rxAtoms : ℝ)) ≤ 8 * S ^ 3 := by
    calc ((cfg.txAtoms : ℝ) * (cfg.rxAtoms : ℝ) + 3) * ((cfg.txAtoms : ℝ) + (cfg.rxAtoms : ℝ))
        ≤ (S ^ 2 + 3 * S ^ 2) * (S + S) :=
          mul_le_mul (by linarith) (add_le_add hM_le hN_le) (by positivity) (by positivity)
      _ = 8 * S ^ 3 := by ring
  have hL2 : (0 : ℝ) ≤ (cfg.txLayers : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (cfg.txLayers : ℝ) := by exact_mod_cast hL
    linarith
  have hK2 : (0 : ℝ) ≤ (cfg.rxLayers : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (cfg.rxLayers : ℝ) := by exact_mod_cast hK
    linarith
  have hLM3 : ((cfg.txLayers : ℝ) - 2) * (cfg.txAtoms : ℝ) ^ 3 ≤ ((cfg.txLayers : ℝ) - 2) * S ^ 3 :=
    mul_le_mul_of_nonneg_left hM3 hL2
  have hKN3 : ((cfg.rxLayers : ℝ) - 2) * (cfg.rxAtoms : ℝ) ^ 3 ≤ ((cfg.rxLayers : ℝ) - 2) * S ^ 3 :=
    mul_le_mul_of_nonneg_left hN3 hK2
  rw [paperAlgoOneComplexity_eq_expanded]
  linarith

end ComplexityAnalysis

/-! ### 4. Erratum 4 Counterexamples for Theorem 2 and Appendix D -/
section ConvergenceErrata

/-- **Erratum 4a counterexample**: omitting a uniform positive lower bound `0 < μMin ≤ μ_n^q` in
Theorem 2 of `arXiv:2402.16415v1` allows vanishing step sizes `0 < μ_n^q ≤ 1 / 4 < 1 / L` whose
three-block projected gradient ascent trajectory converges to a non-critical point. -/
theorem erratum_thm2_vanishing_stepsize_counterexample :
    let X₁ : Set ℝ := Set.Icc 0 1
    let X₂ : Set ℝ := Set.Icc 0 1
    let X₃ : Set ℝ := Set.Icc 0 1
    let f : Optimization.BlockState ℝ ℝ ℝ → ℝ := Optimization.block₁
    let g : Optimization.BlockState ℝ ℝ ℝ → Optimization.BlockState ℝ ℝ ℝ :=
      fun _ ↦ Optimization.mkBlock 1 0 0
    let μ : ℕ → ℝ × ℝ × ℝ := fun n ↦
      ((1 / 2) ^ (n + 2), (1 / 2) ^ (n + 2), (1 / 2) ^ (n + 2))
    let x : ℕ → Optimization.BlockState ℝ ℝ ℝ := fun n ↦
      Optimization.mkBlock (1 / 2 - (1 / 2) ^ (n + 1)) 0 0
    let xStar : Optimization.BlockState ℝ ℝ ℝ := Optimization.mkBlock (1 / 2) 0 0
    Optimization.IsSmoothOn Set.univ 1 f g ∧
    Optimization.IsThreeBlockProjAscent X₁ X₂ X₃ g μ x ∧
    x 0 ∈ Optimization.blockProdSet X₁ X₂ X₃ ∧
    (∀ n, 0 < (μ n).1 ∧ (μ n).1 ≤ 1 / 4 ∧ 0 < (μ n).2.1 ∧ (μ n).2.1 ≤ 1 / 4 ∧
      0 < (μ n).2.2 ∧ (μ n).2.2 ≤ 1 / 4) ∧
    Tendsto x atTop (𝓝 xStar) ∧
    ∀ μStar₁ : ℝ, 0 < μStar₁ →
      ¬ Optimization.IsMetricProjOf X₁
        (Optimization.block₁ xStar + μStar₁ • Optimization.block₁ (g xStar))
        (Optimization.block₁ xStar) :=
  Optimization.not_critical_of_vanishing_stepsize_witness

/-- **Erratum 4b counterexample**: Appendix D of `arXiv:2402.16415v1` applies a
convex variational inequality `⟪-∇_{φ_l} f(x*), φ - φ*⟫_ℝ ≤ 0` to the non-convex unit-modulus SIM
manifold `txPhaseSet cfg`. On `unitSimConfig`, at the Riemannian stationary point `φ* = 1` with
gradient `g = 1` (`Im(conj(g) * φ*) = 0`), choosing `φ = -1 ∈ txPhaseSet unitSimConfig` yields
`⟪-g, φ - φ*⟫_ℝ = 2 > 0`. -/
theorem erratum_appD_torus_convex_vi_counterexample :
    let φStar : TxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let φ : TxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (-1 : ℂ)
    let g : TxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    φStar ∈ txPhaseSet unitSimConfig ∧
    φ ∈ txPhaseSet unitSimConfig ∧
    (∀ (l : Fin unitSimConfig.txLayers) (m : Fin unitSimConfig.txAtoms),
      (star (g l m) * φStar l m).im = 0) ∧
    0 < ⟪-g, φ - φStar⟫_ℝ := by
  intro φStar φ g
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_txPhaseSet_iff]; intro _ _; simp [φStar]
  · rw [mem_txPhaseSet_iff]; intro _ _; simp [φ]
  · intro _ _; simp [g, φStar]
  · have hl_eq : ∀ l : Fin unitSimConfig.txLayers, l = ⟨0, by decide⟩ := fun l ↦
      Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq l.isLt (rfl : unitSimConfig.txLayers = 1)))
    have hm_eq : ∀ m : Fin unitSimConfig.txAtoms, m = ⟨0, by decide⟩ := fun m ↦
      Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq m.isLt (rfl : unitSimConfig.txAtoms = 1)))
    have huniv_l : (Finset.univ : Finset (Fin unitSimConfig.txLayers)) = {⟨0, by decide⟩} := by
      ext l; simp [hl_eq l]
    have huniv_m : (Finset.univ : Finset (Fin unitSimConfig.txAtoms)) = {⟨0, by decide⟩} := by
      ext m; simp [hm_eq m]
    rw [PiLp.inner_apply, huniv_l, Finset.sum_singleton, PiLp.inner_apply, huniv_m,
      Finset.sum_singleton]
    simp [φStar, φ, g]

end ConvergenceErrata

/-! ### 5. Joint Non-Vacuity Witness on a Non-Degenerate `2×2` Multi-Layer SIM System -/
section JointNonVacuity

private lemma twoByTwo_txCorrMat_eq_rxCorrMat :
    txCorrMat twoByTwoSimConfig = rxCorrMat twoByTwoSimConfig := by
  ext i j
  change txCorrMat twoByTwoSimConfig i j =
    rxCorrMat twoByTwoSimConfig ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [txCorrMat_apply, rxCorrMat_apply, txIntraDist_def, rxIntraDist_def]
  have hsp : twoByTwoSimConfig.txSpacing = twoByTwoSimConfig.rxSpacing := rfl
  have hz : txAtomZ twoByTwoSimConfig i = rxAtomZ twoByTwoSimConfig ⟨i.val, i.isLt⟩ := rfl
  have hz' : txAtomZ twoByTwoSimConfig j = rxAtomZ twoByTwoSimConfig ⟨j.val, j.isLt⟩ := rfl
  have hx : txAtomX twoByTwoSimConfig i = rxAtomX twoByTwoSimConfig ⟨i.val, i.isLt⟩ := rfl
  have hx' : txAtomX twoByTwoSimConfig j = rxAtomX twoByTwoSimConfig ⟨j.val, j.isLt⟩ := rfl
  rw [hsp, hz, hz', hx, hx', add_comm]

private lemma twoByTwo_hmimoChannel_one_eq_rxCorrMat :
    hmimoChannel twoByTwoSimConfig (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      rxCorrMat twoByTwoSimConfig := by
  let I4_4 : Matrix (Fin 4) (Fin 4) ℂ := 1
  let I4 : Matrix (Fin twoByTwoSimConfig.rxAtoms) (Fin twoByTwoSimConfig.txAtoms) ℂ := I4_4
  have hI4_entry (a : Fin twoByTwoSimConfig.rxAtoms) (b : Fin twoByTwoSimConfig.txAtoms) :
      I4 a b = I4_4 ⟨a.val, a.isLt⟩ ⟨b.val, b.isLt⟩ := rfl
  change hmimoChannel twoByTwoSimConfig I4 = rxCorrMat twoByTwoSimConfig
  have hmul : CFC.sqrt (rxCorrMat twoByTwoSimConfig) * I4 =
      CFC.sqrt (rxCorrMat twoByTwoSimConfig) := by
    ext i j
    rw [Matrix.mul_apply]
    calc ∑ k : Fin twoByTwoSimConfig.rxAtoms,
          CFC.sqrt (rxCorrMat twoByTwoSimConfig) i k * I4 k j
        = CFC.sqrt (rxCorrMat twoByTwoSimConfig) i j * I4 j j := by
          apply Finset.sum_eq_single j
          · intro k _ hkj
            have hne : (⟨k.val, k.isLt⟩ : Fin 4) ≠ ⟨j.val, j.isLt⟩ := fun h ↦
              hkj (Fin.ext (congrArg Fin.val h))
            exact mul_eq_zero_of_right _ ((hI4_entry k j).trans (Matrix.one_apply_ne hne))
          · intro hj
            exact absurd (Finset.mem_univ j) hj
      _ = CFC.sqrt (rxCorrMat twoByTwoSimConfig) i j * 1 :=
          congrArg _ ((hI4_entry j j).trans (Matrix.one_apply_eq _))
      _ = CFC.sqrt (rxCorrMat twoByTwoSimConfig) i j := mul_one _
  rw [hmimoChannel_def, hmul, twoByTwo_txCorrMat_eq_rxCorrMat]
  exact cfcSqrt_rxCorrMat_mul_self rxCorrMat_twoByTwo_posDef.posSemidef

private lemma rsCoeff_one_one_decomposed (d : ℝ) (hd : d ≠ 0) :
    let θ : ℝ := 2 * Real.pi * d - 2 * Real.pi
    rayleighSommerfeldCoeff 1 1 d 1 =
      ((1 / d ^ 3 : ℝ) : ℂ) * (((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I * (d : ℂ)) *
        ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) := by
  intro θ
  rw [rayleighSommerfeldCoeff_def]
  have hexp : Complex.exp (((2 * Real.pi * d / 1 : ℝ) : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    have hsplit : ((2 * Real.pi * d / 1 : ℝ) : ℂ) * Complex.I =
        (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      dsimp [θ]; push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm _ Complex.I]
  rw [hexp]
  have hd_c : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  push_cast
  field_simp [hd_c]

private lemma twoByTwo_rsCoeff_signs :
    let α : ℂ := rayleighSommerfeldCoeff 1 1 1 1
    let β : ℂ := rayleighSommerfeldCoeff 1 1 (Real.sqrt (5 / 4)) 1
    let γ : ℂ := rayleighSommerfeldCoeff 1 1 (Real.sqrt (3 / 2)) 1
    0 < α.re ∧ α.im = -1 ∧ 0 < β.re ∧ β.im < 0 ∧ 0 < γ.re ∧ γ.im < 1 := by
  intro α β γ
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hα : α = ((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I := rayleighSommerfeldCoeff_one_one_one_one
  have hα_re : 0 < α.re := by
    rw [hα]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero]
    positivity
  have hα_im : α.im = -1 := by rw [hα]; simp
  let d₁ : ℝ := Real.sqrt (5 / 4)
  have hd₁_gt : (11 / 10 : ℝ) < d₁ := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hd₁_lt : d₁ < 9 / 8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hd₁_pos : 0 < d₁ := by linarith
  let θ₁ : ℝ := 2 * Real.pi * d₁ - 2 * Real.pi
  have hθ₁_pos : 0 < θ₁ := by dsimp [θ₁]; nlinarith
  have hθ₁_lt_pi4 : θ₁ < Real.pi / 4 := by dsimp [θ₁]; nlinarith
  have hsin₁_pos : 0 < Real.sin θ₁ := Real.sin_pos_of_mem_Ioo ⟨hθ₁_pos, by linarith⟩
  have hsin₁_le : Real.sin θ₁ ≤ 1 := Real.sin_le_one θ₁
  have hcos₁_gt : Real.sqrt 2 / 2 < Real.cos θ₁ := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hθ₁_pos.le (by linarith) hθ₁_lt_pi4
  have hsqrt2_gt : (7 / 10 : ℝ) < Real.sqrt 2 / 2 := by
    have : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hcos₁_pos : 0 < Real.cos θ₁ := by linarith
  have hβ_eq := rsCoeff_one_one_decomposed d₁ hd₁_pos.ne'
  have hβ_re : 0 < β.re := by
    change 0 < (rayleighSommerfeldCoeff 1 1 d₁ 1).re
    rw [hβ_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    have h1 : 0 < (1 / d₁ ^ 3) * ((1 / (2 * Real.pi)) * Real.cos θ₁ + d₁ * Real.sin θ₁) :=
      mul_pos (by positivity) (by positivity)
    linarith
  have hβ_im : β.im < 0 := by
    change (rayleighSommerfeldCoeff 1 1 d₁ 1).im < 0
    rw [hβ_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    have hsub : (1 / (2 * Real.pi)) * Real.sin θ₁ - d₁ * Real.cos θ₁ < 0 := by
      have h1 : (1 / (2 * Real.pi)) * Real.sin θ₁ ≤ 1 / 4 := by
        have hpi4 : (1 / (2 * Real.pi) : ℝ) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        nlinarith
      have h2 : (77 / 100 : ℝ) < d₁ * Real.cos θ₁ := by nlinarith
      linarith
    have hmul : (1 / d₁ ^ 3) * ((1 / (2 * Real.pi)) * Real.sin θ₁ - d₁ * Real.cos θ₁) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hsub
    linarith
  let d₂ : ℝ := Real.sqrt (3 / 2)
  have hd₂_gt : (6 / 5 : ℝ) < d₂ := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hd₂_pos : 0 < d₂ := by linarith
  let θ₂ : ℝ := 2 * Real.pi * d₂ - 2 * Real.pi
  have hθ₂_pos : 0 < θ₂ := by dsimp [θ₂]; nlinarith
  have hθ₂_lt_pi2 : θ₂ < Real.pi / 2 := by
    have hd₂_lt : d₂ < 5 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [θ₂]; nlinarith
  have hsin₂_pos : 0 < Real.sin θ₂ := Real.sin_pos_of_mem_Ioo ⟨hθ₂_pos, by linarith⟩
  have hcos₂_pos : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₂_lt_pi2⟩
  have hγ_eq := rsCoeff_one_one_decomposed d₂ hd₂_pos.ne'
  have hγ_re : 0 < γ.re := by
    change 0 < (rayleighSommerfeldCoeff 1 1 d₂ 1).re
    rw [hγ_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    have h1 : 0 < (1 / d₂ ^ 3) * ((1 / (2 * Real.pi)) * Real.cos θ₂ + d₂ * Real.sin θ₂) :=
      mul_pos (by positivity) (by positivity)
    linarith
  have hγ_im : γ.im < 1 := by
    change (rayleighSommerfeldCoeff 1 1 d₂ 1).im < 1
    rw [hγ_eq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
    have hinv_le : (1 / d₂ ^ 3 : ℝ) ≤ 1 := by
      have : 1 ≤ d₂ ^ 3 := one_le_pow₀ (by linarith)
      exact div_le_one_of_le₀ this (by positivity)
    have hsin_le : (1 / (2 * Real.pi)) * Real.sin θ₂ ≤ 1 / 4 := by
      have hpi4 : (1 / (2 * Real.pi) : ℝ) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      nlinarith [Real.sin_le_one θ₂]
    have hcos_pos : 0 < d₂ * Real.cos θ₂ := mul_pos hd₂_pos hcos₂_pos
    nlinarith [show (0 : ℝ) ≤ 1 / d₂ ^ 3 by positivity]
  exact ⟨hα_re, hα_im, hβ_re, hβ_im, hγ_re, hγ_im⟩

private def twoByTwoAtomIdx (i : Fin 4) : Fin twoByTwoSimConfig.txAtoms :=
  ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (rfl : 4 = twoByTwoSimConfig.txAtoms)⟩

private def twoByTwoRxAtomIdx (i : Fin 4) : Fin twoByTwoSimConfig.rxAtoms :=
  ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (rfl : 4 = twoByTwoSimConfig.rxAtoms)⟩

private def twoByTwoTxAntIdx (i : Fin 2) : Fin twoByTwoSimConfig.txAntennas :=
  ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (rfl : 2 = twoByTwoSimConfig.txAntennas)⟩

private def twoByTwoRxAntIdx (i : Fin 2) : Fin twoByTwoSimConfig.rxAntennas :=
  ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (rfl : 2 = twoByTwoSimConfig.rxAntennas)⟩

private lemma twoByTwo_channel_ne_zero :
    let G : Matrix (Fin twoByTwoSimConfig.rxAtoms) (Fin twoByTwoSimConfig.txAtoms) ℂ :=
      hmimoChannel twoByTwoSimConfig (1 : Matrix (Fin 4) (Fin 4) ℂ)
    let φ₀ : TxPhaseSpace twoByTwoSimConfig :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let ψ₀ : RxPhaseSpace twoByTwoSimConfig :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    normalizedChannel twoByTwoSimConfig G φ₀ ψ₀ ≠ 0 := by
  intro G φ₀ ψ₀ hzero
  let α : ℂ := rayleighSommerfeldCoeff 1 1 1 1
  let β : ℂ := rayleighSommerfeldCoeff 1 1 (Real.sqrt (5 / 4)) 1
  let γ : ℂ := rayleighSommerfeldCoeff 1 1 (Real.sqrt (3 / 2)) 1
  let δ₁ : ℂ := rayleighSommerfeldCoeff 1 1 (Real.sqrt (17 / 16)) 1
  let δ₂ : ℂ := rayleighSommerfeldCoeff 1 1 (Real.sqrt (21 / 16)) 1
  let s : ℝ := Real.sinc (Real.sqrt 2 * Real.pi)
  have htxSim : txSimMat twoByTwoSimConfig φ₀ =
      txInterDiffMat twoByTwoSimConfig * txInputDiffMat twoByTwoSimConfig := by
    rw [txSimMat_of_pos twoByTwoSimConfig φ₀ (by decide : 0 < twoByTwoSimConfig.txLayers)]
    have hdiag1 : Matrix.diagonal (φ₀ ⟨1, by decide⟩).ofLp = 1 := by ext i j; simp [φ₀]
    have hdiag0 : Matrix.diagonal (φ₀ ⟨0, by decide⟩).ofLp = 1 := by ext i j; simp [φ₀]
    have hsub : twoByTwoSimConfig.txLayers - 1 = 1 := rfl
    rw [hdiag1, Matrix.one_mul, hsub,
      txPrefixAux_succ_of_lt twoByTwoSimConfig φ₀ (by decide : 0 < twoByTwoSimConfig.txLayers),
      hdiag0, Matrix.mul_one, txPrefixAux_zero]
  have hrxSim : rxSimMat twoByTwoSimConfig ψ₀ =
      rxOutputDiffMat twoByTwoSimConfig * rxInterDiffMat twoByTwoSimConfig := by
    rw [rxSimMat_of_pos twoByTwoSimConfig ψ₀ (by decide : 0 < twoByTwoSimConfig.rxLayers)]
    have hdiag1 : Matrix.diagonal (ψ₀ ⟨1, by decide⟩).ofLp = 1 := by ext i j; simp [ψ₀]
    have hdiag0 : Matrix.diagonal (ψ₀ ⟨0, by decide⟩).ofLp = 1 := by ext i j; simp [ψ₀]
    have hsub : twoByTwoSimConfig.rxLayers - 1 = 1 := rfl
    rw [hdiag1, Matrix.mul_one, hsub,
      rxPrefixAux_succ_of_lt twoByTwoSimConfig ψ₀ (by decide : 0 < twoByTwoSimConfig.rxLayers),
      hdiag0, Matrix.mul_one, rxPrefixAux_zero]
  have hsp_t : twoByTwoSimConfig.txSpacing = 1 / 2 := rfl
  have hsp_r : twoByTwoSimConfig.rxSpacing = 1 / 2 := rfl
  have hls_t : twoByTwoSimConfig.txLayerSpacing = 1 := rfl
  have hls_r : twoByTwoSimConfig.rxLayerSpacing = 1 := rfl
  have hsd_t : twoByTwoSimConfig.txSide = 2 := rfl
  have hsd_r : twoByTwoSimConfig.rxSide = 2 := rfl
  have har_t : twoByTwoSimConfig.txAtomArea = 1 := rfl
  have har_r : twoByTwoSimConfig.rxAtomArea = 1 := rfl
  have hwl : twoByTwoSimConfig.wavelength = 1 := rfl
  have hsinc_pi : Real.sinc (2 * Real.pi * (1 / 2)) = 0 := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  have hsinc_rt : Real.sinc (2 * Real.pi * (1 / 2 * Real.sqrt 2)) = s := by
    dsimp [s]; congr 1; ring
  have hδ₁_sq : Real.sqrt (17 / 16) = Real.sqrt 17 / Real.sqrt 16 := Real.sqrt_div (by norm_num) _
  have hδ₂_sq : Real.sqrt (21 / 16) = Real.sqrt 21 / Real.sqrt 16 := Real.sqrt_div (by norm_num) _
  have hW_entry (i j : Fin 4) :
      txInterDiffMat twoByTwoSimConfig (twoByTwoAtomIdx i) (twoByTwoAtomIdx j) =
        ![![α, β, β, γ], ![β, α, γ, β], ![β, γ, α, β], ![γ, β, β, α]] i j := by
    rw [txInterDiffMat_apply, txLayerDist_def, txIntraDist_def, txAtomZ_def, txAtomZ_def,
      txAtomX_def, txAtomX_def, hls_t, hsp_t, hsd_t, har_t, hwl]
    have htx_val (k : Fin 4) : (twoByTwoAtomIdx k).val = k.val := rfl
    have hγ_dist : Real.sqrt ((1 / 2 * Real.sqrt 2) ^ 2 + 1) = Real.sqrt (3 / 2) := by
      congr 1; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    change rayleighSommerfeldCoeff 1 1 (Real.sqrt _) 1 = _
    fin_cases i <;> fin_cases j <;> norm_num [α, β, γ, htx_val, hγ_dist]
  have hU_entry (i j : Fin 4) :
      rxInterDiffMat twoByTwoSimConfig (twoByTwoRxAtomIdx i) (twoByTwoRxAtomIdx j) =
        ![![α, β, β, γ], ![β, α, γ, β], ![β, γ, α, β], ![γ, β, β, α]] i j := by
    rw [rxInterDiffMat_apply, rxLayerDist_def, rxIntraDist_def, rxAtomZ_def, rxAtomZ_def,
      rxAtomX_def, rxAtomX_def, hls_r, hsp_r, hsd_r, har_r, hwl]
    have hrx_val (k : Fin 4) : (twoByTwoRxAtomIdx k).val = k.val := rfl
    have hγ_dist : Real.sqrt (1 + (1 / 2 * Real.sqrt 2) ^ 2) = Real.sqrt (3 / 2) := by
      congr 1; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    change rayleighSommerfeldCoeff 1 1 (Real.sqrt _) 1 = _
    fin_cases i <;> fin_cases j <;> norm_num [α, β, γ, hrx_val, hγ_dist]
  have hW1_entry (i : Fin 4) (j : Fin 2) :
      txInputDiffMat twoByTwoSimConfig (twoByTwoAtomIdx i) (twoByTwoTxAntIdx j) =
        ![![δ₁, δ₂], ![δ₁, δ₂], ![δ₂, δ₁], ![δ₂, δ₁]] i j := by
    simp only [txInputDiffMat_apply, txFirstLayerDist_def, txAtomZ_def,
      txAtomX_def, hls_t, hsp_t, hsd_t, har_t, hwl]
    have htx_val (k : Fin 4) : (twoByTwoAtomIdx k).val = k.val := rfl
    have htxant_val (k : Fin 2) : (twoByTwoTxAntIdx k).val = k.val := rfl
    have hNt2 : twoByTwoSimConfig.txAntennas = 2 := rfl
    change rayleighSommerfeldCoeff 1 1 (Real.sqrt _) 1 = _
    fin_cases i <;> fin_cases j <;>
      norm_num [δ₁, δ₂, htx_val, htxant_val, hNt2, hδ₁_sq, hδ₂_sq]
  have hU1_entry (i : Fin 2) (j : Fin 4) :
      rxOutputDiffMat twoByTwoSimConfig (twoByTwoRxAntIdx i) (twoByTwoRxAtomIdx j) =
        ![![δ₁, δ₁, δ₂, δ₂], ![δ₂, δ₂, δ₁, δ₁]] i j := by
    simp only [rxOutputDiffMat_apply, rxFirstLayerDist_def, rxAtomX_def,
      rxAtomZ_def, hls_r, hsp_r, hsd_r, har_r, hwl]
    have hrx_val (k : Fin 4) : (twoByTwoRxAtomIdx k).val = k.val := rfl
    have hrxant_val (k : Fin 2) : (twoByTwoRxAntIdx k).val = k.val := rfl
    have hNr2 : twoByTwoSimConfig.rxAntennas = 2 := rfl
    change rayleighSommerfeldCoeff 1 1 (Real.sqrt _) 1 = _
    fin_cases i <;> fin_cases j <;>
      norm_num [δ₁, δ₂, hrx_val, hrxant_val, hNr2, hδ₁_sq, hδ₂_sq]
  have hG_eq : G = rxCorrMat twoByTwoSimConfig := twoByTwo_hmimoChannel_one_eq_rxCorrMat
  have hG_entry (i j : Fin 4) :
      G (twoByTwoRxAtomIdx i) (twoByTwoAtomIdx j) =
        ![![1, 0, 0, (s : ℂ)], ![0, 1, (s : ℂ), 0],
          ![0, (s : ℂ), 1, 0], ![(s : ℂ), 0, 0, 1]] i j := by
    rw [hG_eq]
    change rxCorrMat twoByTwoSimConfig (twoByTwoRxAtomIdx i) (twoByTwoRxAtomIdx j) = _
    rw [rxCorrMat_apply, rxIntraDist_def, rxAtomZ_def, rxAtomZ_def, rxAtomX_def,
      rxAtomX_def, hsp_r, hwl, hsd_r]
    have hrx_val (k : Fin 4) : (twoByTwoRxAtomIdx k).val = k.val := rfl
    change (Real.sinc (2 * Real.pi * (1 / 2 * Real.sqrt _) / 1) : ℂ) = _
    fin_cases i <;> fin_cases j <;> norm_num [s, hsinc_pi, hsinc_rt, hrx_val]
  have hH_eq : normalizedChannel twoByTwoSimConfig G φ₀ ψ₀ =
      endToEndChannel twoByTwoSimConfig G φ₀ ψ₀ := by
    rw [normalizedChannel_def, show twoByTwoSimConfig.noiseVar = 1 from rfl, Real.sqrt_one,
      Complex.ofReal_one, inv_one, one_smul]
  have h00 : endToEndChannel twoByTwoSimConfig G φ₀ ψ₀
      (twoByTwoRxAntIdx 0) (twoByTwoTxAntIdx 0) = 0 := by
    have := congrFun (congrFun hzero (twoByTwoRxAntIdx 0)) (twoByTwoTxAntIdx 0)
    rwa [hH_eq] at this
  have h10 : endToEndChannel twoByTwoSimConfig G φ₀ ψ₀
      (twoByTwoRxAntIdx 1) (twoByTwoTxAntIdx 0) = 0 := by
    have := congrFun (congrFun hzero (twoByTwoRxAntIdx 1)) (twoByTwoTxAntIdx 0)
    rwa [hH_eq] at this
  have hsum4_tx : ∀ f : Fin twoByTwoSimConfig.txAtoms → ℂ,
      (∑ x : Fin twoByTwoSimConfig.txAtoms, f x) = ∑ i : Fin 4, f (twoByTwoAtomIdx i) := fun f ↦
    (Equiv.sum_comp ⟨twoByTwoAtomIdx, fun x ↦ ⟨x.val, x.isLt⟩, fun _ ↦ Fin.ext rfl,
      fun _ ↦ Fin.ext rfl⟩ f).symm
  have hsum4_rx : ∀ f : Fin twoByTwoSimConfig.rxAtoms → ℂ,
      (∑ x : Fin twoByTwoSimConfig.rxAtoms, f x) = ∑ i : Fin 4, f (twoByTwoRxAtomIdx i) := fun f ↦
    (Equiv.sum_comp ⟨twoByTwoRxAtomIdx, fun x ↦ ⟨x.val, x.isLt⟩, fun _ ↦ Fin.ext rfl,
      fun _ ↦ Fin.ext rfl⟩ f).symm
  rw [endToEndChannel_def, hrxSim, htxSim] at h00 h10
  simp only [Matrix.mul_apply, hsum4_tx, hsum4_rx, Fin.sum_univ_four, hU1_entry, hU_entry,
    hG_entry, hW_entry, hW1_entry] at h00 h10
  norm_num at h00 h10
  let u : ℂ := 2 * (α + β) * δ₁ + 2 * (β + γ) * δ₂
  let v : ℂ := 2 * (β + γ) * δ₁ + 2 * (α + β) * δ₂
  have h00_uv : (2 : ℂ) * (u ^ 2 + v ^ 2 + 2 * (s : ℂ) * u * v) = 0 := by
    dsimp [u, v]; linear_combination 4 * h00
  have h10_uv : (2 : ℂ) * (2 * u * v + (s : ℂ) * (u ^ 2 + v ^ 2)) = 0 := by
    dsimp [u, v]; linear_combination 4 * h10
  have habs : |s| ≤ 1 / 2 := by
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2lt : 2 < Real.sqrt 2 * Real.pi := by nlinarith [Real.two_le_pi]
    have hne : Real.sqrt 2 * Real.pi ≠ 0 := by linarith
    dsimp [s]
    rw [Real.sinc_of_ne_zero hne, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt 2 * Real.pi)]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by linarith)).trans
      (div_le_div_of_nonneg_left zero_le_one zero_lt_two h2lt.le)
  have hsum_uv : u + v = 0 := by
    have hs_pos : (0 : ℝ) < 2 * (1 + s) := by linarith [(abs_le.mp habs).1]
    have hc_ne : ((2 * (1 + s) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hmul : ((2 * (1 + s) : ℝ) : ℂ) * (u + v) ^ 2 = 0 := by
      push_cast; linear_combination h00_uv + h10_uv
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hc_ne)
  have hδ_sum : δ₁ + δ₂ = 0 := by
    obtain ⟨hα_re, _, hβ_re, _, hγ_re, _⟩ := twoByTwo_rsCoeff_signs
    have hcoeff_re : 0 < ((2 : ℂ) * (α + γ + 2 * β)).re := by
      simp only [Complex.mul_re, Complex.add_re, Complex.re_ofNat, Complex.im_ofNat]
      linarith
    have hcoeff_ne : (2 : ℂ) * (α + γ + 2 * β) ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hcoeff_re; exact lt_irrefl 0 hcoeff_re
    have hprod : (2 : ℂ) * (α + γ + 2 * β) * (δ₁ + δ₂) = 0 := by
      dsimp [u, v] at hsum_uv; linear_combination hsum_uv
    exact (mul_eq_zero.mp hprod).resolve_left hcoeff_ne
  have hnorm_eq : Complex.normSq δ₁ = Complex.normSq δ₂ := by
    have h1 : δ₁ = -δ₂ := eq_neg_of_add_eq_zero_left hδ_sum
    rw [h1]
    simp only [Complex.normSq_apply, Complex.neg_re, Complex.neg_im]
    ring
  have hnorm_formula : ∀ d : ℝ, 0 < d →
      Complex.normSq (rayleighSommerfeldCoeff 1 1 d 1) =
        (1 / d ^ 6) * ((1 / (2 * Real.pi)) ^ 2 + d ^ 2) := fun d hd ↦ by
    rw [rsCoeff_one_one_decomposed d hd.ne']
    simp only [map_mul, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im]
    have htrig : Real.cos (2 * Real.pi * d - 2 * Real.pi) ^ 2 +
        Real.sin (2 * Real.pi * d - 2 * Real.pi) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    linear_combination
      (1 / d ^ 6) * ((1 / (2 * Real.pi)) ^ 2 + d ^ 2) * htrig
  have hn1 : Complex.normSq δ₁ = (16 / 17) ^ 3 * ((1 / (2 * Real.pi)) ^ 2 + 17 / 16) := by
    dsimp [δ₁]
    rw [hnorm_formula _ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : Real.sqrt (17 / 16) ^ 2 = 17 / 16 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt (17 / 16) ^ 6 = (Real.sqrt (17 / 16) ^ 2) ^ 3 := by ring
    rw [h6, hsq]; ring
  have hn2 : Complex.normSq δ₂ = (16 / 21) ^ 3 * ((1 / (2 * Real.pi)) ^ 2 + 21 / 16) := by
    dsimp [δ₂]
    rw [hnorm_formula _ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : Real.sqrt (21 / 16) ^ 2 = 21 / 16 := Real.sq_sqrt (by norm_num)
    have h6 : Real.sqrt (21 / 16) ^ 6 = (Real.sqrt (21 / 16) ^ 2) ^ 3 := by ring
    rw [h6, hsq]; ring
  have hpi_pos : 0 < (1 / (2 * Real.pi)) ^ 2 := by positivity
  linarith

private lemma re_det_one_add_half_mul_conjTranspose_gt_one
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H ≠ 0) :
    1 < ((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 2 : ℝ) : ℂ) • (H * Hᴴ)).det.re := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (H * Hᴴ)
  have hdet2 : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + B).det = 1 + B.trace + B.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have hdetB_nonneg : 0 ≤ B.det.re := by
    have hdet_eq : B.det = ((1 / 4 : ℝ) : ℂ) * (H.det * (starRingEnd ℂ) H.det) := by
      simp only [B, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_conjTranspose,
        RCLike.star_def]
      push_cast; ring
    rw [hdet_eq, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith [Complex.normSq_nonneg H.det]
  have htrB_pos : 0 < B.trace.re := by
    have hH_entry : ∃ (i : Fin 2) (j : Fin 2), H i j ≠ 0 := by
      by_contra! hall
      exact hH (Matrix.ext fun i j ↦ hall i j)
    obtain ⟨i₀, j₀, hij₀⟩ := hH_entry
    have hns_pos : 0 < Complex.normSq (H i₀ j₀) := Complex.normSq_pos.mpr hij₀
    have htr_eq : B.trace.re = (1 / 2) * ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (H i j) := by
      dsimp [B]
      rw [Matrix.trace_smul, Complex.smul_re]
      congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        RCLike.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.mul_conj, Complex.ofReal_re]
    have hsum_ge : Complex.normSq (H i₀ j₀) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (H i j) :=
      (Finset.single_le_sum (fun j _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j₀)).trans
        (Finset.single_le_sum
          (f := fun i : Fin 2 ↦ ∑ j : Fin 2, Complex.normSq (H i j))
          (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i₀))
    linarith
  have hre_eq : (((1 : Matrix (Fin 2) (Fin 2) ℂ) + B).det).re = 1 + B.trace.re + B.det.re := by
    rw [hdet2]; simp
  linarith

private lemma re_det_one_add_half_sq_gt_re_det_one_add
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H ≠ 0) :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) + H * Hᴴ).det.re <
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 2 : ℝ) : ℂ) • (H * Hᴴ)).det.re) ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := H * Hᴴ
  let B : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • A
  have hdetA : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + A).det = 1 + A.trace + A.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have hdetB : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + B).det = 1 + B.trace + B.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne Fin.zero_ne_one,
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have htrB : B.trace.re = (1 / 2) * A.trace.re := by
    dsimp [B]; rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  have hdetB_eq : B.det.re = (1 / 4) * A.det.re := by
    have hd : B.det = ((1 / 4 : ℝ) : ℂ) * A.det := by
      simp only [B, Matrix.det_smul, Fintype.card_fin]; push_cast; ring
    rw [hd, Complex.re_ofReal_mul]
  have htrA_eq : A.trace.re =
      Complex.normSq (H 0 0) + Complex.normSq (H 0 1) +
      Complex.normSq (H 1 0) + Complex.normSq (H 1 1) := by
    simp only [A, Matrix.trace_fin_two, Complex.add_re, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
    ring
  have hdetA_eq : A.det.re = Complex.normSq (H 0 0 * H 1 1 - H 0 1 * H 1 0) := by
    have hd : A.det = (H 0 0 * H 1 1 - H 0 1 * H 1 0) *
        (starRingEnd ℂ) (H 0 0 * H 1 1 - H 0 1 * H 1 0) := by
      simp only [A, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, RCLike.star_def, map_sub, map_mul]
      ring
    rw [hd, Complex.mul_conj, Complex.ofReal_re]
  have hdetA_nonneg : 0 ≤ A.det.re := by rw [hdetA_eq]; exact Complex.normSq_nonneg _
  have hamgm : 4 * A.det.re ≤ A.trace.re ^ 2 := by
    rw [htrA_eq, hdetA_eq]
    have hcs : 0 ≤ (Complex.normSq (H 0 0) - Complex.normSq (H 1 1)) ^ 2 +
        (Complex.normSq (H 0 1) - Complex.normSq (H 1 0)) ^ 2 +
        2 * Complex.normSq (H 0 0 * (starRingEnd ℂ) (H 1 0) +
          H 0 1 * (starRingEnd ℂ) (H 1 1)) +
        2 * Complex.normSq (H 0 0 * (starRingEnd ℂ) (H 0 1) +
          H 1 0 * (starRingEnd ℂ) (H 1 1)) := by
      linarith [sq_nonneg (Complex.normSq (H 0 0) - Complex.normSq (H 1 1)),
        sq_nonneg (Complex.normSq (H 0 1) - Complex.normSq (H 1 0)),
        Complex.normSq_nonneg (H 0 0 * (starRingEnd ℂ) (H 1 0) +
          H 0 1 * (starRingEnd ℂ) (H 1 1)),
        Complex.normSq_nonneg (H 0 0 * (starRingEnd ℂ) (H 0 1) +
          H 1 0 * (starRingEnd ℂ) (H 1 1))]
    have hid : (Complex.normSq (H 0 0) + Complex.normSq (H 0 1) +
        Complex.normSq (H 1 0) + Complex.normSq (H 1 1)) ^ 2 -
        4 * Complex.normSq (H 0 0 * H 1 1 - H 0 1 * H 1 0) =
        (Complex.normSq (H 0 0) - Complex.normSq (H 1 1)) ^ 2 +
        (Complex.normSq (H 0 1) - Complex.normSq (H 1 0)) ^ 2 +
        2 * Complex.normSq (H 0 0 * (starRingEnd ℂ) (H 1 0) +
          H 0 1 * (starRingEnd ℂ) (H 1 1)) +
        2 * Complex.normSq (H 0 0 * (starRingEnd ℂ) (H 0 1) +
          H 1 0 * (starRingEnd ℂ) (H 1 1)) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    linarith
  have htrA_nonneg : 0 ≤ A.trace.re := by
    rw [htrA_eq]
    linarith [Complex.normSq_nonneg (H 0 0), Complex.normSq_nonneg (H 0 1),
      Complex.normSq_nonneg (H 1 0), Complex.normSq_nonneg (H 1 1)]
  have htrA_pos : 0 < A.trace.re := by
    have hgt : 1 < (((1 : Matrix (Fin 2) (Fin 2) ℂ) + B).det).re :=
      re_det_one_add_half_mul_conjTranspose_gt_one hH
    have hreB : (((1 : Matrix (Fin 2) (Fin 2) ℂ) + B).det).re = 1 + B.trace.re + B.det.re := by
      rw [hdetB]; simp
    rw [hreB, htrB, hdetB_eq] at hgt
    nlinarith
  have hreA : (((1 : Matrix (Fin 2) (Fin 2) ℂ) + A).det).re = 1 + A.trace.re + A.det.re := by
    rw [hdetA]; simp
  have hreB : (((1 : Matrix (Fin 2) (Fin 2) ℂ) + B).det).re = 1 + B.trace.re + B.det.re := by
    rw [hdetB]; simp
  rw [hreA, hreB, htrB, hdetB_eq]
  nlinarith [sq_nonneg A.trace.re, sq_nonneg A.det.re]

/-- **Joint non-vacuity witness on a non-degenerate `2×2` multi-layer SIM-assisted HMIMO
system (`twoByTwoSimConfig`)**:
1. `twoByTwoSimConfig.WellPosed` holds (`M = N = 4` meta-atoms, `L = K = 2` layers, `N_t = N_r = 2`
   antennas);
2. both spatial correlation matrices `txCorrMat twoByTwoSimConfig` and `rxCorrMat twoByTwoSimConfig`
   are strictly positive definite;
3. the initial state `x₀ = ((1/2) • I, 1, 1)` belongs to `simFeasibleSet twoByTwoSimConfig`, has
   strictly positive Lipschitz constant `0 < smoothnessConst twoByTwoSimConfig G`, and achieves
   strictly positive achievable rate `0 < achievableRateState twoByTwoSimConfig G x₀`;
4. constant-step Algorithm 1 iterates `x` starting from `x₀` remain feasible, have monotone
   nondecreasing achievable rate, and possess a cluster point
   `xStar ∈ simFeasibleSet twoByTwoSimConfig`
   satisfying `IsCriticalPoint twoByTwoSimConfig G xStar`. -/
theorem twoByTwo_joint_nonvacuity_witness :
    let cfg := twoByTwoSimConfig
    let G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ :=
      hmimoChannel cfg (1 : Matrix (Fin 4) (Fin 4) ℂ)
    let Q₀ : CovSpace cfg :=
      (1 / 2 : ℝ) • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    let φ₀ : TxPhaseSpace cfg := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let ψ₀ : RxPhaseSpace cfg := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let x₀ : SimState cfg := Optimization.mkBlock Q₀ φ₀ ψ₀
    let step : ℝ := 1 / (2 * (smoothnessConst cfg G + 1))
    let μ : ℕ → ℝ × ℝ × ℝ := fun _ ↦ (step, step, step)
    let x : ℕ → SimState cfg := Nat.rec x₀ (fun _ prev ↦ algoOneStep cfg G (μ 0) prev)
    cfg.WellPosed ∧
    (txCorrMat cfg).PosDef ∧
    (rxCorrMat cfg).PosDef ∧
    x₀ ∈ simFeasibleSet cfg ∧
    0 < smoothnessConst cfg G ∧
    0 < achievableRateState cfg G x₀ ∧
    IsAlgoOneSeq cfg G μ x ∧
    (∃ xStar ∈ simFeasibleSet cfg, IsCriticalPoint cfg G xStar) := by
  intro cfg G Q₀ φ₀ ψ₀ x₀ step μ x
  have hQ₀_mat : Q₀.toMatrix =
      (1 / 2 : ℝ) • (1 : Matrix (Fin cfg.txAntennas) (Fin cfg.txAntennas) ℂ) := by
    dsimp [Q₀]
    rw [map_smul Matrix.HermFrobenius.toMatrix, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
  have hQ₀_mem : Q₀ ∈ covFeasibleSet cfg := by
    rw [mem_covFeasibleSet_iff, hQ₀_mat]
    refine ⟨Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 2), ?_⟩
    have htx2 : (Fintype.card (Fin cfg.txAntennas) : ℝ) = 2 := by
      simp only [Fintype.card_fin]; exact congrArg Nat.cast (rfl : cfg.txAntennas = 2)
    have hP1 : cfg.maxPower = 1 := rfl
    rw [Matrix.trace_smul, Matrix.trace_one, Complex.smul_re,
      Complex.natCast_re, htx2, hP1]
    norm_num
  have hφ₀_mem : φ₀ ∈ txPhaseSet cfg := by rw [mem_txPhaseSet_iff]; intro _ _; simp [φ₀]
  have hψ₀_mem : ψ₀ ∈ rxPhaseSet cfg := by rw [mem_rxPhaseSet_iff]; intro _ _; simp [ψ₀]
  have hx₀_mem : x₀ ∈ simFeasibleSet cfg := ⟨hQ₀_mem, hφ₀_mem, hψ₀_mem⟩
  have hH_ne : normalizedChannel cfg G φ₀ ψ₀ ≠ 0 := twoByTwo_channel_ne_zero
  let er : Fin cfg.rxAntennas ≃ Fin 2 := finCongr (rfl : cfg.rxAntennas = 2)
  let et : Fin cfg.txAntennas ≃ Fin 2 := finCongr (rfl : cfg.txAntennas = 2)
  let H₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.reindex er et (normalizedChannel cfg G φ₀ ψ₀)
  have hH₂_ne : H₂ ≠ 0 := fun h0 ↦ hH_ne ((Matrix.reindex er et).injective (by simpa [H₂] using h0))
  have hdet_half : ((1 : Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAntennas) ℂ) +
      normalizedChannel cfg G (Optimization.block₂ x₀) (Optimization.block₃ x₀) *
        (Optimization.block₁ x₀).toMatrix *
        (normalizedChannel cfg G (Optimization.block₂ x₀) (Optimization.block₃ x₀))ᴴ).det =
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 2 : ℝ) : ℂ) • (H₂ * H₂ᴴ)).det := by
    have hb : Optimization.block₁ x₀ = Q₀ ∧ Optimization.block₂ x₀ = φ₀ ∧
        Optimization.block₃ x₀ = ψ₀ := ⟨rfl, rfl, rfl⟩
    rw [hb.1, hb.2.1, hb.2.2, hQ₀_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      ← Matrix.det_reindex_self er]
    congr 1
  have hrate_pos : 0 < achievableRateState cfg G x₀ := by
    rw [achievableRateState_def, achievableRate_def, objFn_def, hdet_half]
    exact div_pos (Real.log_pos (re_det_one_add_half_mul_conjTranspose_gt_one hH₂_ne))
      (Real.log_pos one_lt_two)
  have hL_pos : 0 < smoothnessConst cfg G := by
    by_contra! hle
    have hL0 : smoothnessConst cfg G = 0 := le_antisymm hle (smoothnessConst_nonneg cfg G)
    let QQuarter : CovSpace cfg :=
      (1 / 4 : ℝ) • Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    have hQQuarter_mat : QQuarter.toMatrix =
        (1 / 4 : ℝ) • (1 : Matrix (Fin cfg.txAntennas) (Fin cfg.txAntennas) ℂ) := by
      dsimp [QQuarter]
      rw [map_smul Matrix.HermFrobenius.toMatrix, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    have hQQuarter_mem : QQuarter ∈ covFeasibleSet cfg := by
      rw [mem_covFeasibleSet_iff, hQQuarter_mat]
      refine ⟨Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1 / 4), ?_⟩
      have htx2 : (Fintype.card (Fin cfg.txAntennas) : ℝ) = 2 := by
        simp only [Fintype.card_fin]; exact congrArg Nat.cast (rfl : cfg.txAntennas = 2)
      have hP1 : cfg.maxPower = 1 := rfl
      rw [Matrix.trace_smul, Matrix.trace_one, Complex.smul_re,
        Complex.natCast_re, htx2, hP1]
      norm_num
    let xZero : SimState cfg := Optimization.mkBlock 0 φ₀ ψ₀
    let xQuarter : SimState cfg := Optimization.mkBlock QQuarter φ₀ ψ₀
    have hxZero_mem : xZero ∈ polydiskFeasibleSet cfg :=
      simFeasibleSet_subset_polydiskFeasibleSet cfg
        ⟨Optimization.zero_mem_hermTraceBallCone (by change (0 : ℝ) ≤ 1; norm_num),
          hφ₀_mem, hψ₀_mem⟩
    have hxQuarter_poly : xQuarter ∈ polydiskFeasibleSet cfg :=
      simFeasibleSet_subset_polydiskFeasibleSet cfg ⟨hQQuarter_mem, hφ₀_mem, hψ₀_mem⟩
    have hx₀_poly : x₀ ∈ polydiskFeasibleSet cfg :=
      simFeasibleSet_subset_polydiskFeasibleSet cfg hx₀_mem
    have hsmooth := isSmoothOn_objFnState_polydisk cfg G
    have hconv_poly := convex_polydiskFeasibleSet cfg
    have ht1 := hsmooth.abs_sub_sub_inner_le hconv_poly hxQuarter_poly hxZero_mem
    have ht2 := hsmooth.abs_sub_sub_inner_le hconv_poly hxQuarter_poly hx₀_poly
    rw [hL0, zero_div, zero_mul, abs_nonpos_iff, sub_eq_zero] at ht1 ht2
    have hmid : (xZero - xQuarter) + (x₀ - xQuarter) = 0 := by
      apply Optimization.blockState_ext <;>
        simp only [Optimization.block₁_add, Optimization.block₂_add, Optimization.block₃_add,
          Optimization.block₁_sub, Optimization.block₂_sub, Optimization.block₃_sub,
          Optimization.block₂_zero, Optimization.block₃_zero,
          xZero, xQuarter, x₀, Optimization.block₁_mkBlock, Optimization.block₂_mkBlock,
          Optimization.block₃_mkBlock, sub_self, add_zero]
      ext i j
      simp [QQuarter, Q₀, map_sub, map_add, map_smul]
      ring
    have hlin : objFnState cfg G xZero + objFnState cfg G x₀ = 2 * objFnState cfg G xQuarter := by
      have hinner : ⟪gradState cfg G xQuarter, xZero - xQuarter⟫_ℝ +
          ⟪gradState cfg G xQuarter, x₀ - xQuarter⟫_ℝ = 0 := by
        rw [← inner_add_right, hmid, inner_zero_right]
      linarith
    have hfZero : objFnState cfg G xZero = 0 := by
      rw [objFnState_def, objFn_def]
      have hb : Optimization.block₁ xZero = 0 := rfl
      rw [hb, map_zero Matrix.HermFrobenius.toMatrix, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        Matrix.det_one, Complex.one_re, Real.log_one]
    have hdet_quarter : ((1 : Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAntennas) ℂ) +
        normalizedChannel cfg G (Optimization.block₂ xQuarter) (Optimization.block₃ xQuarter) *
          (Optimization.block₁ xQuarter).toMatrix *
          (normalizedChannel cfg G (Optimization.block₂ xQuarter)
            (Optimization.block₃ xQuarter))ᴴ).det =
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 4 : ℝ) : ℂ) • (H₂ * H₂ᴴ)).det := by
      have hb : Optimization.block₁ xQuarter = QQuarter ∧ Optimization.block₂ xQuarter = φ₀ ∧
          Optimization.block₃ xQuarter = ψ₀ := ⟨rfl, rfl, rfl⟩
      rw [hb.1, hb.2.1, hb.2.2, hQQuarter_mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        ← Matrix.det_reindex_self er]
      congr 1
    let c : ℝ := 1 / Real.sqrt 2
    have hc_ne : c ≠ 0 := by dsimp [c]; positivity
    have hc_sq : c * star c = 1 / 2 := by
      dsimp [c]
      rw [conj_trivial, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    let H₂' : Matrix (Fin 2) (Fin 2) ℂ := c • H₂
    have hH₂'_ne : H₂' ≠ 0 := fun h0 ↦ hH₂_ne ((smul_eq_zero.mp h0).resolve_left hc_ne)
    have hH₂'_gram : H₂' * H₂'ᴴ = ((1 / 2 : ℝ) : ℂ) • (H₂ * H₂ᴴ) := by
      dsimp [H₂']
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq]
    have hgt_det : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 2 : ℝ) : ℂ) • (H₂ * H₂ᴴ)).det.re <
        (((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 4 : ℝ) : ℂ) • (H₂ * H₂ᴴ)).det.re) ^ 2 := by
      have h := re_det_one_add_half_sq_gt_re_det_one_add hH₂'_ne
      rw [hH₂'_gram, smul_smul] at h
      convert h using 4
      push_cast; norm_num
    have hpos_half : 0 < (((1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((1 / 2 : ℝ) : ℂ) • (H₂ * H₂ᴴ)).det).re :=
      lt_trans zero_lt_one (re_det_one_add_half_mul_conjTranspose_gt_one hH₂_ne)
    have hlog_lt : Real.log (((1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((1 / 2 : ℝ) : ℂ) • (H₂ * H₂ᴴ)).det.re) <
        2 * Real.log (((1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((1 / 4 : ℝ) : ℂ) • (H₂ * H₂ᴴ)).det.re) := by
      have h2 : (2 : ℝ) * Real.log
          (((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 4 : ℝ) : ℂ) • (H₂ * H₂ᴴ)).det.re) =
          Real.log (((1 : Matrix (Fin 2) (Fin 2) ℂ) +
            ((1 / 4 : ℝ) : ℂ) • (H₂ * H₂ᴴ)).det.re ^ (2 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      rw [h2]
      exact Real.log_lt_log hpos_half hgt_det
    have hf0_eq : objFnState cfg G x₀ =
        Real.log (((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 2 : ℝ) : ℂ) • (H₂ * H₂ᴴ)).det.re) := by
      rw [objFnState_def, objFn_def, hdet_half]
    have hfq_eq : objFnState cfg G xQuarter =
        Real.log (((1 : Matrix (Fin 2) (Fin 2) ℂ) + ((1 / 4 : ℝ) : ℂ) • (H₂ * H₂ᴴ)).det.re) := by
      rw [objFnState_def, objFn_def, hdet_quarter]
    linarith
  have hP0 : 0 ≤ cfg.maxPower := by change (0 : ℝ) ≤ 1; norm_num
  have hseq : IsAlgoOneSeq cfg G μ x :=
    isAlgoOneSeq_of_algoOneStep hP0 fun _ ↦ rfl
  have hstep_pos : 0 < step := by dsimp [step]; positivity
  have hLstep : smoothnessConst cfg G * step < 1 := by
    dsimp [step]
    rw [← div_eq_mul_one_div, div_lt_one (by positivity)]
    linarith
  have hconv := algoOne_convergence_and_criticality hx₀_mem hseq hstep_pos
    (fun _ ↦ ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩) hLstep
  obtain ⟨xStar, hxStar_mem, φ, hφ_mono, hφ_lim⟩ := hconv.2.2.2.2.2.1
  have hcl : MapClusterPt xStar atTop x :=
    ClusterPt.mono hφ_lim.mapClusterPt (Filter.map_mono hφ_mono.tendsto_atTop)
  exact ⟨twoByTwoSimConfig_wellPosed, txCorrMat_twoByTwo_posDef, rxCorrMat_twoByTwo_posDef,
    hx₀_mem, hL_pos, hrate_pos, hseq, ⟨xStar, hxStar_mem, hconv.2.2.2.2.2.2 xStar hcl⟩⟩

end JointNonVacuity

end Papers.arxiv_2402_16415
