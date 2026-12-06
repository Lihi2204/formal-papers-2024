module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliy A. Es'kin, Alexey O. Malkhanov,
   Mikhail E. Smorkalov, "Are Two Hidden Layers Still Enough for the Physics-Informed Neural
   Networks?", arXiv:2412.19235, https://arxiv.org/abs/2412.19235, DOI:
   https://doi.org/10.1016/j.jcp.2025.114085. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2412_19235.DeterministicInit

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Gradient-Free Initialization, Generalization, and NbN Training (`arXiv:2412.19235v1`)

Formalization of Section 4 (*Gradient-free methods for fitting neural network parameters*) and
Appendices A–B (*Measure of accuracy* and *Measure of generalization properties*) of
Vasiliy A. Es'kin, Alexey O. Malkhanov, and Mikhail E. Smorkalov, *Are Two Hidden Layers Still
Enough for the Physics-Informed Neural Networks?* (`arXiv:2412.19235v1`,
`Eskin_tinyPINN_2024_arxiv.tex`), under standard Lean axioms:

1. **Section 4.1 — Physics-informed data-driven (PIDD) initialization**
   (Eqs. (47)–(51), Algorithm 3): translation-invariant neighbor-kernel sum
   `piddKappa`, `piddInitComponent` and `piddInitSystem`, exact `L = 0` prefactor agreement with
   Algorithm 2, exact initial-condition satisfaction via bias compensation,
   second- and third-derivative inflection conditions (Eqs. (50)–(51)), exact
   integer recurrence `piddLucas` yielding `deriv Real.sigmoid (2 * optimalDeltaZeta) = 1 / 6`, and
   the certified rational enclosure `|piddKappa optimalDeltaZeta 10 - 0.75934| < 1 / 100000`.
2. **Section 4.3 — Parametric SPINN generalization and least-squares bump windows
   (Eqs. (55)–(57), Algorithm 4)**: statement-discrepancy
   counterexample at `x = 2 * Δζ` and sharp `x = Δζ` peak verification for Suggestion 9 item 2,
   activation matrix `alg4ActivationMatrix`, normal-equations optimality for `windowLSResidualSq`,
   exact cardinal parameter interpolation under `IsUnit A`, and unconditional `IsUnit A` for
   `N_q = 1`, `N_q = 2` (`0 < Δζ`), and arbitrary `N_q` (`Real.log 3 < Δζ`, via telescoping row
   sums and Levy–Desplanques diagonal dominance).
3. **Section 4.4.4 — Neuron-by-neuron (NbN) training (Algorithm 5)**: local truncation analysis
   proving `alg5LiteralEulerStep` (`+` sign) has nonzero residual limit `2 • N_op g x₀` whenever
   `N_op g x₀ ≠ 0` (instantiated on the harmonic oscillator) while `repairedEulerStep` (`-` sign)
   is first-order consistent and satisfies Ladyzhenskaya–Grönwall multi-step convergence, together
   with the sequential in-place Gauss–Seidel Algorithm 5 sweep (`nbnNeuronStep`, `nbnSweep`,
   `nbnSweepIter`), its synchronous Jacobi counterpart (`nbnStep`, `nbnIter`), exact fixed-point
   equivalence (`nbnSweep_isFixedPt_iff`), 1-epoch stationarity for state-independent operators,
   and uniform-in-`N` Banach contraction theorems on short time windows `[x₀, X]`.
4. **Appendices A & B — Relative $\ell^2$ error $\epsilon$ and generalization ratio $\mu$**:
   `paperRelL2Error` bridged to `NumericalAnalysis.relativeL2Error`, `paramGridError1`,
   `midpointParam`, `paramGridErrorHalf`, and `generalizationMu` with nonnegativity, scale
   invariance, unit benchmark, and zero-training-error cardinal specialization.

## Main declarations

- `Papers.arxiv_2412_19235.piddKappa`,
  `Papers.arxiv_2412_19235.sum_Icc_deriv_sigmoid_sub_eq_piddKappa`,
  `Papers.arxiv_2412_19235.piddKappa_pos`, `Papers.arxiv_2412_19235.piddKappa_zero_radius`,
  `Papers.arxiv_2412_19235.piddInitComponent`, `Papers.arxiv_2412_19235.piddInitSystem`,
  `Papers.arxiv_2412_19235.piddInitComponent_eval_init`,
  `Papers.arxiv_2412_19235.systemICLoss_piddInitSystem`,
  `Papers.arxiv_2412_19235.iteratedDeriv_two_sum_eq`,
  `Papers.arxiv_2412_19235.iteratedDeriv_three_sum_eq_iff`, `Papers.arxiv_2412_19235.piddLucas`,
  `Papers.arxiv_2412_19235.deriv_sigmoid_two_mul_optimalDeltaZeta`,
  `Papers.arxiv_2412_19235.abs_piddKappa_optimalDeltaZeta_ten_sub_lt`.
- `Papers.arxiv_2412_19235.not_isMaxOn_sigmoidWindow_two_mul`,
  `Papers.arxiv_2412_19235.deriv_sigmoidWindow_two_mul_optimalDeltaZeta`,
  `Papers.arxiv_2412_19235.alg4WindowPreact_at_grid_eq_deltaZeta`,
  `Papers.arxiv_2412_19235.alg4ActivationMatrix`, `Papers.arxiv_2412_19235.windowLSResidualSq`,
  `Papers.arxiv_2412_19235.isMinOn_windowLSResidualSq_of_normalEq`,
  `Papers.arxiv_2412_19235.cardinalWindowNet_eval_eq_ite`,
  `Papers.arxiv_2412_19235.parametricSPINN_eval_at_grid_eq`,
  `Papers.arxiv_2412_19235.isUnit_alg4UniformMatrix_one`,
  `Papers.arxiv_2412_19235.isUnit_alg4UniformMatrix_two`,
  `Papers.arxiv_2412_19235.isUnit_alg4UniformMatrix_of_log_three_lt`.
- `Papers.arxiv_2412_19235.alg5LiteralEulerStep`, `Papers.arxiv_2412_19235.repairedEulerStep`,
  `Papers.arxiv_2412_19235.tendsto_alg5LiteralEulerStep_defect`,
  `Papers.arxiv_2412_19235.tendsto_alg5LiteralEulerStep_harmonic_ne_zero`,
  `Papers.arxiv_2412_19235.tendsto_repairedEulerStep_defect_zero`,
  `Papers.arxiv_2412_19235.repairedEulerStep_eq_forwardEulerStep`,
  `Papers.arxiv_2412_19235.norm_iterate_repairedEulerStep_sub_le`,
  `Papers.arxiv_2412_19235.nbnComponent`, `Papers.arxiv_2412_19235.nbnSystem`,
  `Papers.arxiv_2412_19235.nbnStep`, `Papers.arxiv_2412_19235.nbnIter`,
  `Papers.arxiv_2412_19235.nbnIter_succ_eq_of_state_indep`,
  `Papers.arxiv_2412_19235.norm_nbnStep_sub_le`, `Papers.arxiv_2412_19235.contractingWith_nbnStep`,
  `Papers.arxiv_2412_19235.existsUnique_fixedPt_and_tendsto_nbnIter`,
  `Papers.arxiv_2412_19235.nbnNeuronStep`, `Papers.arxiv_2412_19235.nbnSweep`,
  `Papers.arxiv_2412_19235.nbnSweepIter`,
  `Papers.arxiv_2412_19235.nbnSweep_isFixedPt_iff`,
  `Papers.arxiv_2412_19235.nbnSweepIter_succ_eq_of_state_indep`,
  `Papers.arxiv_2412_19235.norm_nbnSweep_sub_le`,
  `Papers.arxiv_2412_19235.contractingWith_nbnSweep`,
  `Papers.arxiv_2412_19235.existsUnique_fixedPt_and_tendsto_nbnSweepIter`.
- `Papers.arxiv_2412_19235.paperRelL2Error`,
  `Papers.arxiv_2412_19235.paperRelL2Error_eq_relativeL2Error`,
  `Papers.arxiv_2412_19235.paramGridError1`, `Papers.arxiv_2412_19235.midpointParam`,
  `Papers.arxiv_2412_19235.paramGridErrorHalf`, `Papers.arxiv_2412_19235.generalizationMu`,
  `generalizationMu_nonneg`, `generalizationMu_smul`,
  `Papers.arxiv_2412_19235.generalizationMu_eq_one_of_eq`,
  `Papers.arxiv_2412_19235.generalizationMu_eq_zero_of_cardinal_interp`.

## Source correspondence

- Section 4.1 (Eqs. (47)–(51), Algorithm 3, lines 1416–1471): `piddKappa`,
  `piddInitComponent`, `piddInitSystem`, `piddInitComponent_eval_init`,
  `iteratedDeriv_two_sum_eq`, `iteratedDeriv_three_sum_eq_iff`,
  `abs_piddKappa_optimalDeltaZeta_ten_sub_lt`.
- Section 4.3 (Eqs. (55)–(57), Algorithm 4, lines 1576–1648):
  `not_isMaxOn_sigmoidWindow_two_mul`, `alg4WindowPreact_at_grid_eq_deltaZeta`,
  `alg4ActivationMatrix`, `windowLSResidualSq`, `isMinOn_windowLSResidualSq_of_normalEq`,
  `parametricSPINN_eval_at_grid_eq`, `isUnit_alg4UniformMatrix_of_log_three_lt`.
- Section 4.4.4 (Algorithm 5, lines 1800–1833): `alg5LiteralEulerStep`, `repairedEulerStep`,
  `tendsto_alg5LiteralEulerStep_defect`, `tendsto_repairedEulerStep_defect_zero`,
  `nbnNeuronStep`, `nbnSweep`, `nbnSweepIter`, `nbnSweep_isFixedPt_iff`,
  `nbnSweepIter_succ_eq_of_state_indep`, `contractingWith_nbnSweep`,
  `existsUnique_fixedPt_and_tendsto_nbnSweepIter`, `nbnStep`, `nbnIter`,
  `nbnIter_succ_eq_of_state_indep`, `contractingWith_nbnStep`,
  `existsUnique_fixedPt_and_tendsto_nbnIter`.
- Appendices A & B (lines 2085–2110): `paperRelL2Error`,
  `paperRelL2Error_eq_relativeL2Error`, `paramGridError1`, `midpointParam`, `paramGridErrorHalf`,
  `generalizationMu`.

## Formalization notes

- **Section 4.3, Suggestion 9 item 2 (`line 1607`)**: Line 1607 states that the bump activation
  `σ(x) - σ(x - 2 Δζ)` attains its maximum at `x = 2 Δζ`. For every `Δζ > 0`, `x = 2 Δζ` is
  strictly suboptimal (`not_isMaxOn_sigmoidWindow_two_mul`, with derivative `-1 / 12` at
  `Δζ = optimalDeltaZeta`), whereas the unique global maximizer is `x = Δζ`; Algorithm 4's actual
  bias formula `b^(1)_k = -(2k - 1) Δζ` (`line 1636`) evaluates at `q_k = k Δq` to `+Δζ`
  (`alg4WindowPreact_at_grid_eq_deltaZeta`), centering each bump at its true peak.
- **Section 4.4.4, Suggestion 10 item 2 & Algorithm 5 (`lines 1805 & 1824`)**: For the ODE
  convention `du/dx + N[u, x] = 0` (Eq. (1)), lines 1805 and 1824 write the Euler warm-start
  step as `u_k = u_{k-1} + N[u_{k-1}, x_{k-1}] Δx`, whose normalized one-step defect tends to
  `2 • N[g, x₀] ≠ 0` whenever `N[g, x₀] ≠ 0` (`tendsto_alg5LiteralEulerStep_defect`); flipping the
  sign to `u_{k-1} - N[u_{k-1}, x_{k-1}] Δx` (`repairedEulerStep`) restores first-order consistency
  (`tendsto_repairedEulerStep_defect_zero`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2412_19235

/-! ### 1. Section 4.1: PIDD Initialization, Kernel Sum `κ`, and Optimal `Δζ` -/

section PIDDInit

/-- Symmetric neighbor-kernel sum `κ(Δζ, L) = ∑ j ∈ [-L, L], σ'(2 Δζ j)` normalizing the output
weights in Algorithm 3. -/
@[expose] noncomputable def piddKappa (Δζ : ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), deriv Real.sigmoid (2 * Δζ * (j : ℝ))

lemma piddKappa_def (Δζ : ℝ) (L : ℕ) : piddKappa Δζ L =
    ∑ j ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), deriv Real.sigmoid (2 * Δζ * (j : ℝ)) := rfl

/-- Index-shift invariance of the neighbor sum: for every integer `k : ℤ`,
`∑ m ∈ [k - L, k + L], σ'(2 Δζ (k - m)) = piddKappa Δζ L`. -/
theorem sum_Icc_deriv_sigmoid_sub_eq_piddKappa (Δζ : ℝ) (L : ℕ) (k : ℤ) :
    (∑ m ∈ Finset.Icc (k - (L : ℤ)) (k + (L : ℤ)),
        deriv Real.sigmoid (2 * Δζ * ((k : ℝ) - (m : ℝ)))) =
      piddKappa Δζ L := by
  rw [piddKappa_def]
  refine Finset.sum_bij (fun m _ ↦ k - m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro m₁ _ m₂ _ h; omega
  · intro j hj
    refine ⟨k - j, ?_, by omega⟩
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro m _
    push_cast; rfl

/-- `piddKappa Δζ L` is strictly positive for all `Δζ : ℝ` and `L : ℕ`. -/
theorem piddKappa_pos (Δζ : ℝ) (L : ℕ) : 0 < piddKappa Δζ L := by
  rw [piddKappa_def]
  have hne : (Finset.Icc (-(L : ℤ)) (L : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  exact Finset.sum_pos (fun j _ ↦ Real.deriv_sigmoid_pos _) hne

/-- At truncation radius `L = 0`, `piddKappa Δζ 0 = 1 / 4`. -/
@[simp, grind =]
theorem piddKappa_zero_radius (Δζ : ℝ) : piddKappa Δζ 0 = 1 / 4 := by
  rw [piddKappa_def]; simp; norm_num

/-- **Algorithm 3 PIDD Component Initialization**: centers hidden neurons at
`x_k = gridPoint x₀ Δx k`, normalizes output weights by `piddKappa Δζ L`, and subtracts the exact
initial hidden-layer sum from `b2` so `(piddInitComponent ...).eval x₀ = uData₀ l`. -/
@[expose] noncomputable def piddInitComponent {n N : ℕ} (x₀ X Δζ : ℝ) (L : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (uData₀ : EuclideanSpace ℝ (Fin n)) (uData : Fin N → EuclideanSpace ℝ (Fin n))
    (l : Fin n) : SingleHiddenPINN N :=
  let Δx := gridStep x₀ X N
  let w1 : Fin N → ℝ := fun _ ↦ 2 * Δζ / Δx
  let b1 : Fin N → ℝ := fun k ↦ -(2 * Δζ / Δx) * gridPoint x₀ Δx k.val
  let w2 : Fin N → ℝ := fun k ↦
    -(Δx / (2 * Δζ)) * (N_op (uData k) (gridPoint x₀ Δx k.val) l / piddKappa Δζ L)
  { w1 := w1
    b1 := b1
    w2 := w2
    b2 := uData₀ l - ∑ k : Fin N, w2 k * Real.sigmoid (w1 k * x₀ + b1 k) }

/-- **Algorithm 3 PIDD System Initialization** across all `n` state components. -/
@[expose] noncomputable def piddInitSystem {n N : ℕ} (x₀ X Δζ : ℝ) (L : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (uData₀ : EuclideanSpace ℝ (Fin n)) (uData : Fin N → EuclideanSpace ℝ (Fin n)) :
    SystemPINN n N :=
  fun l ↦ piddInitComponent x₀ X Δζ L N_op uData₀ uData l

@[simp, grind =] lemma piddInitSystem_apply {n N : ℕ} (x₀ X Δζ : ℝ) (L : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (uData₀ : EuclideanSpace ℝ (Fin n)) (uData : Fin N → EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    piddInitSystem x₀ X Δζ L N_op uData₀ uData l =
      piddInitComponent x₀ X Δζ L N_op uData₀ uData l := rfl

/-- At `L = 0`, Algorithm 3's output-weight prefactor `-(Δx / (2 * Δζ)) * (s / piddKappa Δζ 0)`
reduces identically to Algorithm 2's resonant prefactor `-2 * Δx * s / Δζ`. -/
theorem pidd_weight_prefactor_zero_radius (Δx Δζ s : ℝ) :
    -(Δx / (2 * Δζ)) * (s / piddKappa Δζ 0) = -2 * Δx * s / Δζ := by
  rw [piddKappa_zero_radius]; ring

/-- **Exact Initial-Condition Satisfaction of PIDD**: `(piddInitComponent ...).eval x₀ = uData₀ l`
identically for all sampled trajectories `uData`, step sizes, and widths `N`. -/
@[simp, grind =]
theorem piddInitComponent_eval_init {n N : ℕ} (x₀ X Δζ : ℝ) (L : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (uData₀ : EuclideanSpace ℝ (Fin n)) (uData : Fin N → EuclideanSpace ℝ (Fin n))
    (l : Fin n) :
    (piddInitComponent x₀ X Δζ L N_op uData₀ uData l).eval x₀ = uData₀ l := by
  simp [piddInitComponent, SingleHiddenPINN.eval_def]

/-- `evalSystem` of `piddInitSystem` matches `uData₀` exactly at `x = x₀`. -/
@[simp, grind =]
theorem evalSystem_piddInitSystem_init {n N : ℕ} (x₀ X Δζ : ℝ) (L : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (uData₀ : EuclideanSpace ℝ (Fin n)) (uData : Fin N → EuclideanSpace ℝ (Fin n)) :
    evalSystem (piddInitSystem x₀ X Δζ L N_op uData₀ uData) x₀ = uData₀ := by
  ext l; simp

/-- `systemICLoss` of `piddInitSystem` at `(x₀, uData₀)` vanishes identically (`= 0`). -/
@[simp, grind =]
theorem systemICLoss_piddInitSystem {n N : ℕ} (x₀ X Δζ : ℝ) (L : ℕ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (uData₀ : EuclideanSpace ℝ (Fin n)) (uData : Fin N → EuclideanSpace ℝ (Fin n)) :
    systemICLoss x₀ uData₀ (piddInitSystem x₀ X Δζ L N_op uData₀ uData) = 0 := by
  rw [systemICLoss_def, evalSystem_piddInitSystem_init, sub_self, norm_zero, sq]; ring

/-- Nearest-neighbor second-derivative cancellation `σ''(-2 Δζ) + σ''(0) + σ''(2 Δζ) = σ''(0)`
holds identically for every `Δζ : ℝ` by oddness of `σ''`. -/
theorem iteratedDeriv_two_sum_eq (Δζ : ℝ) :
    iteratedDeriv 2 Real.sigmoid (-2 * Δζ) + iteratedDeriv 2 Real.sigmoid 0 +
        iteratedDeriv 2 Real.sigmoid (2 * Δζ) =
      iteratedDeriv 2 Real.sigmoid 0 := by
  rw [show -2 * Δζ = -(2 * Δζ) by ring, Real.iteratedDeriv_two_sigmoid_odd]
  ring

/-- For `0 < Δζ`, the nearest-neighbor third-derivative non-distortion condition
`σ'''(-2 Δζ) + σ'''(0) + σ'''(2 Δζ) = σ'''(0)` holds if and only if `Δζ = optimalDeltaZeta`. -/
theorem iteratedDeriv_three_sum_eq_iff {Δζ : ℝ} (hΔζ : 0 < Δζ) :
    iteratedDeriv 3 Real.sigmoid (-2 * Δζ) + iteratedDeriv 3 Real.sigmoid 0 +
        iteratedDeriv 3 Real.sigmoid (2 * Δζ) =
      iteratedDeriv 3 Real.sigmoid 0 ↔ Δζ = optimalDeltaZeta := by
  rw [show -2 * Δζ = -(2 * Δζ) by ring, Real.iteratedDeriv_three_sigmoid_even]
  have heq : iteratedDeriv 3 Real.sigmoid (2 * Δζ) + iteratedDeriv 3 Real.sigmoid 0 +
        iteratedDeriv 3 Real.sigmoid (2 * Δζ) = iteratedDeriv 3 Real.sigmoid 0 ↔
      iteratedDeriv 3 Real.sigmoid (2 * Δζ) = 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, iteratedDeriv_three_sigmoid_two_mul_eq_zero_iff hΔζ]

/-- Integer Lucas-type sequence `a_0 = 2, a_1 = 4, a_{j+2} = 4 a_{j+1} - a_j` satisfying
`a_j = (2 + √3)^j + (2 - √3)^j`. -/
@[expose] def piddLucas : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | n + 2 => 4 * piddLucas (n + 1) - piddLucas n

private lemma piddLucas_eq_pow (j : ℕ) :
    (piddLucas j : ℝ) = (2 + Real.sqrt 3) ^ j + (2 - Real.sqrt 3) ^ j := by
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [piddLucas]; norm_num
    | 1 => simp [piddLucas]; ring
    | m + 2 =>
      have hm1 := ih (m + 1) (by omega)
      have hm0 := ih m (by omega)
      simp only [piddLucas, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hm1, hm0]
      have hprod : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith
      calc
        4 * ((2 + Real.sqrt 3) ^ (m + 1) + (2 - Real.sqrt 3) ^ (m + 1)) -
            ((2 + Real.sqrt 3) ^ m + (2 - Real.sqrt 3) ^ m)
        _ = ((2 + Real.sqrt 3) + (2 - Real.sqrt 3)) *
              ((2 + Real.sqrt 3) ^ (m + 1) + (2 - Real.sqrt 3) ^ (m + 1)) -
            ((2 + Real.sqrt 3) * (2 - Real.sqrt 3)) *
              ((2 + Real.sqrt 3) ^ m + (2 - Real.sqrt 3) ^ m) := by
          rw [hprod]; ring
        _ = (2 + Real.sqrt 3) ^ (m + 2) + (2 - Real.sqrt 3) ^ (m + 2) := by ring

private lemma deriv_sigmoid_eq_inv_two_add_exp (x : ℝ) :
    deriv Real.sigmoid x = 1 / (2 + Real.exp x + Real.exp (-x)) := by
  rw [Real.deriv_sigmoid_apply, Real.sigmoid_def]
  have h1 : 1 + Real.exp (-x) ≠ 0 := by positivity
  have h2 : 2 + Real.exp x + Real.exp (-x) ≠ 0 := by positivity
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [h1, h2]
  nlinarith [hprod]

/-- For every `j : ℕ`, `deriv Real.sigmoid (2 * optimalDeltaZeta * j)` is the exact rational number
`1 / (2 + piddLucas j)`. -/
theorem deriv_sigmoid_two_mul_optimalDeltaZeta_nat (j : ℕ) :
    deriv Real.sigmoid (2 * optimalDeltaZeta * (j : ℝ)) = 1 / (2 + (piddLucas j : ℝ)) := by
  have hpos1 : 0 < 2 + Real.sqrt 3 := by positivity
  have hprod : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hexp_pos : Real.exp (2 * optimalDeltaZeta * (j : ℝ)) = (2 + Real.sqrt 3) ^ j := by
    rw [optimalDeltaZeta_def, mul_div_cancel₀ _ two_ne_zero, mul_comm, Real.exp_nat_mul,
      Real.exp_log hpos1]
  have hexp_neg : Real.exp (-(2 * optimalDeltaZeta * (j : ℝ))) = (2 - Real.sqrt 3) ^ j := by
    rw [Real.exp_neg, hexp_pos]
    have hinv : (2 + Real.sqrt 3)⁻¹ = 2 - Real.sqrt 3 :=
      inv_eq_of_mul_eq_one_right hprod
    rw [← inv_pow, hinv]
  rw [deriv_sigmoid_eq_inv_two_add_exp, hexp_pos, hexp_neg, piddLucas_eq_pow]
  ring

/-- At the inflection root `2 * optimalDeltaZeta = log(2 + √3)`,
`σ'(2 * optimalDeltaZeta) = 1 / 6`. -/
@[grind =]
theorem deriv_sigmoid_two_mul_optimalDeltaZeta :
    deriv Real.sigmoid (2 * optimalDeltaZeta) = 1 / 6 := by
  have h := deriv_sigmoid_two_mul_optimalDeltaZeta_nat 1
  rw [Nat.cast_one, mul_one] at h; rw [h]; simp [piddLucas]; norm_num

private lemma piddKappa_eq_zero_add_two_sum (Δζ : ℝ) (L : ℕ) :
    piddKappa Δζ L =
      deriv Real.sigmoid 0 +
        2 * ∑ j ∈ Finset.Icc 1 L, deriv Real.sigmoid (2 * Δζ * (j : ℝ)) := by
  induction L with
  | zero => simp; norm_num
  | succ m ih =>
    rw [piddKappa_def] at ih ⊢
    have hsplit : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ)
          (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
    have hni1 : ((m + 1 : ℕ) : ℤ) ∉
        insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hni2 : -((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    rw [hsplit, Finset.sum_insert hni1, Finset.sum_insert hni2, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hni3 : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hni3]
    have heven : deriv Real.sigmoid (2 * Δζ * ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ)) =
        deriv Real.sigmoid (2 * Δζ * ((m + 1 : ℕ) : ℝ)) := by
      rw [Int.cast_neg, Int.cast_natCast, mul_neg, Real.deriv_sigmoid_even]
    rw [Int.cast_natCast, heven]; ring

/-- **Certified Numerical Value of `piddKappa optimalDeltaZeta 10`**:
`piddKappa optimalDeltaZeta 10` agrees with the reported value `0.75934` to within `< 1 / 100000`
(in fact `< 2 / 1000000`). -/
theorem abs_piddKappa_optimalDeltaZeta_ten_sub_lt :
    |piddKappa optimalDeltaZeta 10 - 75934 / 100000| < 1 / 100000 := by
  rw [piddKappa_eq_zero_add_two_sum, Real.deriv_sigmoid_zero]
  have hsum : (∑ j ∈ Finset.Icc (1 : ℕ) 10,
        deriv Real.sigmoid (2 * optimalDeltaZeta * (j : ℝ))) =
      (1 / (2 + (piddLucas 1 : ℝ))) + (1 / (2 + (piddLucas 2 : ℝ))) +
      (1 / (2 + (piddLucas 3 : ℝ))) + (1 / (2 + (piddLucas 4 : ℝ))) +
      (1 / (2 + (piddLucas 5 : ℝ))) + (1 / (2 + (piddLucas 6 : ℝ))) +
      (1 / (2 + (piddLucas 7 : ℝ))) + (1 / (2 + (piddLucas 8 : ℝ))) +
      (1 / (2 + (piddLucas 9 : ℝ))) + (1 / (2 + (piddLucas 10 : ℝ))) := by
    have hset : Finset.Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [hset]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6, 7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8, 9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (8 : ℕ) ∉ ({9, 10} : Finset ℕ)),
      Finset.sum_insert (by decide : (9 : ℕ) ∉ ({10} : Finset ℕ)),
      Finset.sum_singleton, deriv_sigmoid_two_mul_optimalDeltaZeta_nat]
    ring
  rw [hsum]
  simp only [piddLucas]
  norm_num

end PIDDInit

/-! ### 2. Section 4.3: Parametric SPINN Generalization and Least-Squares Bump Windows -/

section ParametricGeneralization

/-- **Discrepancy Counterexample for Suggestion 9 item 2**: for every `0 < Δζ`, `x = 2 * Δζ` is
strictly smaller than the peak `Real.sigmoidWindow Δζ Δζ` and is NOT a global maximizer of
`Real.sigmoidWindow Δζ` on `ℝ`, whereas `x = Δζ` is the unique global maximizer. -/
theorem not_isMaxOn_sigmoidWindow_two_mul {Δζ : ℝ} (hΔζ : 0 < Δζ) :
    ¬ IsMaxOn (Real.sigmoidWindow Δζ) Set.univ (2 * Δζ) ∧
      IsMaxOn (Real.sigmoidWindow Δζ) Set.univ Δζ :=
  ⟨by rw [Real.isMaxOn_sigmoidWindow_univ_iff hΔζ]; linarith,
   (Real.isMaxOn_sigmoidWindow_univ_iff hΔζ).mpr rfl⟩

/-- At `Δζ = optimalDeltaZeta`, `Real.sigmoidWindow` has strictly negative slope `-1 / 12` at
`x = 2 * optimalDeltaZeta`. -/
theorem deriv_sigmoidWindow_two_mul_optimalDeltaZeta :
    deriv (Real.sigmoidWindow optimalDeltaZeta) (2 * optimalDeltaZeta) = -1 / 12 := by
  rw [Real.deriv_sigmoidWindow, sub_self, deriv_sigmoid_two_mul_optimalDeltaZeta,
    Real.deriv_sigmoid_zero]
  norm_num

/-- Algorithm 4's hidden weights `2 * Δζ / Δq` and biases `-(2 * k - 1) * Δζ` evaluate at
`q_k = k * Δq` (`Δq ≠ 0`) to `+Δζ`, centering the `k`-th bump window at its true global maximizer
`x = Δζ`. -/
theorem alg4WindowPreact_at_grid_eq_deltaZeta {Δq : ℝ} (hΔq : Δq ≠ 0) (Δζ : ℝ) (k : ℕ) :
    (2 * Δζ / Δq) * ((k : ℝ) * Δq) + (-(2 * (k : ℝ) - 1) * Δζ) = Δζ := by
  field_simp [hΔq]; ring

/-- Hidden activation matrix `A_{k, j} = sigmoidWindow Δζ (w1_k q_j + b1_k)` of `Q` in
Algorithm 4. -/
@[expose] noncomputable def alg4ActivationMatrix {N_q : ℕ} (Δζ : ℝ) (w1 b1 q : Fin N_q → ℝ) :
    Matrix (Fin N_q) (Fin N_q) ℝ :=
  Matrix.of fun k j ↦ Real.sigmoidWindow Δζ (w1 k * q j + b1 k)

@[simp, grind =]
lemma alg4ActivationMatrix_apply {N_q : ℕ} (Δζ : ℝ) (w1 b1 q : Fin N_q → ℝ)
    (k j : Fin N_q) :
    alg4ActivationMatrix Δζ w1 b1 q k j = Real.sigmoidWindow Δζ (w1 k * q j + b1 k) := rfl

/-- Squared Frobenius residual `∑ i, ∑ j, ((W2 * A - 1) i j) ^ 2` for the Algorithm 4 least-squares
system `W2 * A ≈ I`. -/
@[expose] def windowLSResidualSq {N_q : ℕ} (W2 A : Matrix (Fin N_q) (Fin N_q) ℝ) : ℝ :=
  ∑ i : Fin N_q, ∑ j : Fin N_q, ((W2 * A - 1) i j) ^ 2

lemma windowLSResidualSq_def {N_q : ℕ} (W2 A : Matrix (Fin N_q) (Fin N_q) ℝ) :
    windowLSResidualSq W2 A = ∑ i : Fin N_q, ∑ j : Fin N_q, ((W2 * A - 1) i j) ^ 2 := rfl

/-- **Normal-Equations Global Optimality**: any `W2` solving `W2 * (A * Aᵀ) = Aᵀ` globally
minimizes `M ↦ windowLSResidualSq M A` over `Matrix (Fin N_q) (Fin N_q) ℝ`. -/
theorem isMinOn_windowLSResidualSq_of_normalEq {N_q : ℕ}
    {W2 A : Matrix (Fin N_q) (Fin N_q) ℝ} (hnorm : W2 * (A * A.transpose) = A.transpose) :
    IsMinOn (fun M ↦ windowLSResidualSq M A) Set.univ W2 := by
  intro M _
  dsimp
  have horth : (W2 * A - 1) * A.transpose = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hnorm, sub_self]
  let D : Matrix (Fin N_q) (Fin N_q) ℝ := M - W2
  have hsplit : ∀ i j : Fin N_q,
      ((M * A - 1) i j) ^ 2 =
        ((W2 * A - 1) i j) ^ 2 + ((D * A) i j) ^ 2 +
          2 * ((D * A) i j * (W2 * A - 1) i j) := fun i j ↦ by
    have hij : (M * A - 1) i j = (W2 * A - 1) i j + (D * A) i j := by
      have hm : M * A - 1 = (W2 * A - 1) + D * A := by
        dsimp [D]; rw [Matrix.sub_mul]; abel
      rw [hm, Matrix.add_apply]
    rw [hij]; ring
  have hcross : (∑ i : Fin N_q, ∑ j : Fin N_q, (D * A) i j * (W2 * A - 1) i j) = 0 := by
    have hrow : ∀ i : Fin N_q,
        (∑ j : Fin N_q, (D * A) i j * (W2 * A - 1) i j) =
          ∑ k : Fin N_q, D i k * ((W2 * A - 1) * A.transpose) i k := fun i ↦ by
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.transpose_apply]; ring
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [hrow i, horth]
      simp
  rw [windowLSResidualSq_def, windowLSResidualSq_def]
  have hexp : (∑ i : Fin N_q, ∑ j : Fin N_q, ((M * A - 1) i j) ^ 2) =
      (∑ i : Fin N_q, ∑ j : Fin N_q, ((W2 * A - 1) i j) ^ 2) +
        (∑ i : Fin N_q, ∑ j : Fin N_q, ((D * A) i j) ^ 2) +
        2 * ∑ i : Fin N_q, ∑ j : Fin N_q, (D * A) i j * (W2 * A - 1) i j := by
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hcross, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When `A = alg4ActivationMatrix Δζ w1 b1 q` is invertible (`IsUnit A`), setting `W2 = A⁻¹` and
`b2 = 0` achieves zero least-squares residual and exact Kronecker-delta cardinal values
`Q.eval (q m) n = if n = m then 1 else 0`. -/
theorem cardinalWindowNet_eval_eq_ite {N_q : ℕ} (Δζ : ℝ) (w1 b1 q : Fin N_q → ℝ)
    (hA : IsUnit (alg4ActivationMatrix Δζ w1 b1 q)) (n m : Fin N_q) :
    let A := alg4ActivationMatrix Δζ w1 b1 q
    windowLSResidualSq A⁻¹ A = 0 ∧
      (WindowNet.mk w1 b1 A⁻¹ 0 Δζ).eval (q m) n = if n = m then 1 else 0 := by
  intro A
  have hmul : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((A.isUnit_iff_isUnit_det).mp hA)
  refine ⟨?_, ?_⟩
  · rw [windowLSResidualSq_def, hmul, sub_self]; simp
  · rw [WindowNet.eval_mk, Pi.zero_apply, add_zero]
    have hentry : (∑ k : Fin N_q, A⁻¹ n k * Real.sigmoidWindow Δζ (w1 k * q m + b1 k)) =
        (A⁻¹ * A) n m := by simp [A, Matrix.mul_apply]
    rw [hentry, hmul, Matrix.one_apply]

/-- **Exact Parametric Cardinal Interpolation**: when `IsUnit (alg4ActivationMatrix Δζ w1 b1 q)`,
the `ParametricSPINN` with `Q = ⟨w1, b1, A⁻¹, 0, Δζ⟩` reproduces every basis solution `(U m).eval`
identically along the training parameter nodes `q m`. -/
theorem parametricSPINN_eval_at_grid_eq {N_q N_x : ℕ} (Δζ : ℝ) (w1 b1 q : Fin N_q → ℝ)
    (hA : IsUnit (alg4ActivationMatrix Δζ w1 b1 q))
    (U : Fin N_q → SingleHiddenPINN N_x) (x : ℝ) (m : Fin N_q) :
    (ParametricSPINN.mk U ⟨w1, b1, (alg4ActivationMatrix Δζ w1 b1 q)⁻¹, 0, Δζ⟩).eval x (q m) =
      (U m).eval x := by
  rw [ParametricSPINN.eval_mk]
  have hcard : ∀ n : Fin N_q,
      (WindowNet.mk w1 b1 (alg4ActivationMatrix Δζ w1 b1 q)⁻¹ 0 Δζ).eval (q m) n =
        if n = m then 1 else 0 := fun n ↦ (cardinalWindowNet_eval_eq_ite Δζ w1 b1 q hA n m).2
  simp [hcard]

/-- Canonical Toeplitz bump matrix `A_{k, j} = sigmoidWindow Δζ ((2 * (j - k) + 1) * Δζ)` arising
from Algorithm 4 on any uniform parameter grid with nonzero step `Δq ≠ 0`. -/
@[expose] noncomputable def alg4UniformMatrix (N_q : ℕ) (Δζ : ℝ) : Matrix (Fin N_q) (Fin N_q) ℝ :=
  Matrix.of fun k j ↦ Real.sigmoidWindow Δζ ((2 * ((j.val : ℝ) - (k.val : ℝ)) + 1) * Δζ)
lemma alg4UniformMatrix_def (N_q : ℕ) (Δζ : ℝ) :
    alg4UniformMatrix N_q Δζ =
      Matrix.of fun k j ↦ Real.sigmoidWindow Δζ ((2 * ((j.val : ℝ) - (k.val : ℝ)) + 1) * Δζ) := rfl
@[simp, grind =] lemma alg4UniformMatrix_apply (N_q : ℕ) (Δζ : ℝ) (k j : Fin N_q) :
    alg4UniformMatrix N_q Δζ k j =
      Real.sigmoidWindow Δζ ((2 * ((j.val : ℝ) - (k.val : ℝ)) + 1) * Δζ) := rfl

/-- On any uniform parameter grid `q j = gridPoint q₀ Δq j` (`Δq ≠ 0`) with shifted Algorithm 4
hidden weights `2 * Δζ / Δq` and biases `-(2 * Δζ / Δq) * q_k + Δζ`, `alg4ActivationMatrix` equals
`alg4UniformMatrix N_q Δζ`. -/
theorem alg4ActivationMatrix_uniform_eq {N_q : ℕ} {q₀ Δq : ℝ} (hΔq : Δq ≠ 0) (Δζ : ℝ) :
    alg4ActivationMatrix Δζ (fun _ ↦ 2 * Δζ / Δq)
        (fun k ↦ -(2 * Δζ / Δq) * gridPoint q₀ Δq k.val + Δζ)
        (fun j ↦ gridPoint q₀ Δq j.val) =
      alg4UniformMatrix N_q Δζ := by
  ext k j
  simp only [alg4ActivationMatrix_apply, alg4UniformMatrix_apply, gridPoint_def]
  congr 1; field_simp [hΔq]; ring

/-- For `N_q = 1` and `0 < Δζ`, `alg4UniformMatrix 1 Δζ` is unconditionally invertible. -/
theorem isUnit_alg4UniformMatrix_one {Δζ : ℝ} (hΔζ : 0 < Δζ) :
    IsUnit (alg4UniformMatrix 1 Δζ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
  simp only [alg4UniformMatrix_apply, Fin.val_zero, sub_self, mul_zero, zero_add, one_mul]
  exact (Real.sigmoidWindow_pos hΔζ Δζ).ne'

/-- For `N_q = 2` and `0 < Δζ`, `alg4UniformMatrix 2 Δζ` is unconditionally invertible (with
strictly positive determinant `ψ(Δζ)² - ψ(3 Δζ)² > 0`). -/
theorem isUnit_alg4UniformMatrix_two {Δζ : ℝ} (hΔζ : 0 < Δζ) :
    IsUnit (alg4UniformMatrix 2 Δζ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp only [alg4UniformMatrix_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
  have h00 : (2 * ((0 : ℝ) - 0) + 1) * Δζ = Δζ := by ring
  have h11 : (2 * ((1 : ℝ) - 1) + 1) * Δζ = Δζ := by ring
  have h01 : (2 * ((1 : ℝ) - 0) + 1) * Δζ = 3 * Δζ := by ring
  have h10 : Real.sigmoidWindow Δζ ((2 * ((0 : ℝ) - 1) + 1) * Δζ) =
      Real.sigmoidWindow Δζ (3 * Δζ) := by
    have hsym := Real.sigmoidWindow_symm Δζ (2 * Δζ)
    convert hsym.symm using 2 <;> ring
  rw [h00, h11, h01, h10]
  have hpos : 0 < Real.sigmoidWindow Δζ (3 * Δζ) := Real.sigmoidWindow_pos hΔζ _
  have hlt : Real.sigmoidWindow Δζ (3 * Δζ) < Real.sigmoidWindow Δζ Δζ :=
    Real.sigmoidWindow_lt_of_ne hΔζ (by linarith)
  nlinarith

/-- **Unconditional Arbitrary-`N_q` Invertibility via Telescoping Diagonal Dominance**: whenever
`Real.log 3 < Δζ`, `alg4UniformMatrix N_q Δζ` is strictly row diagonally dominant and hence
`IsUnit` for every parameter-grid size `N_q : ℕ`. -/
theorem isUnit_alg4UniformMatrix_of_log_three_lt (N_q : ℕ) {Δζ : ℝ}
    (hΔζ : Real.log 3 < Δζ) : IsUnit (alg4UniformMatrix N_q Δζ) := by
  have hΔζ_pos : 0 < Δζ := lt_trans (Real.log_pos (by norm_num)) hΔζ
  suffices hdom : (alg4UniformMatrix N_q Δζ).IsStrictlyRowDiagDominant from hdom.isUnit
  intro k
  rw [Matrix.offDiagRowSum_def]
  have hentry_pos : ∀ j : Fin N_q, 0 < alg4UniformMatrix N_q Δζ k j := fun j ↦
    Real.sigmoidWindow_pos hΔζ_pos _
  have hnorm_eq : ∀ j : Fin N_q, ‖alg4UniformMatrix N_q Δζ k j‖ = alg4UniformMatrix N_q Δζ k j :=
    fun j ↦ by rw [Real.norm_eq_abs, abs_of_pos (hentry_pos j)]
  simp_rw [hnorm_eq]
  -- Telescoping total row sum `< 1`.
  have hrow_lt_one : (∑ j : Fin N_q, alg4UniformMatrix N_q Δζ k j) < 1 := by
    let g : ℕ → ℝ := fun m ↦ Real.sigmoid ((2 * ((m : ℝ) - (k.val : ℝ)) - 1) * Δζ)
    have hstep : ∀ j : ℕ, Real.sigmoidWindow Δζ ((2 * ((j : ℝ) - (k.val : ℝ)) + 1) * Δζ) =
        g (j + 1) - g j := fun j ↦ by
      rw [Real.sigmoidWindow_def]; dsimp [g]; push_cast
      congr 1 <;> congr 1 <;> ring
    have hsum : (∑ j : Fin N_q, alg4UniformMatrix N_q Δζ k j) = g N_q - g 0 := by
      simp only [alg4UniformMatrix, Matrix.of_apply]
      rw [Fin.sum_univ_eq_sum_range
        (fun j ↦ Real.sigmoidWindow Δζ ((2 * ((j : ℝ) - (k.val : ℝ)) + 1) * Δζ)) N_q]
      simp_rw [hstep]
      exact Finset.sum_range_sub g N_q
    rw [hsum]
    have hlt1 : g N_q < 1 := Real.sigmoid_lt_one _
    have hpos0 : 0 < g 0 := Real.sigmoid_pos _
    linarith
  -- Diagonal entry `A k k = 2 * sigmoid Δζ - 1 > 1 / 2` because `Δζ > log 3`.
  have hdiag_eq : alg4UniformMatrix N_q Δζ k k = 2 * Real.sigmoid Δζ - 1 := by
    simp only [alg4UniformMatrix, Matrix.of_apply, sub_self, mul_zero, zero_add, one_mul]
    exact Real.sigmoidWindow_apply_self Δζ
  have hdiag_gt_half : (1 / 2 : ℝ) < alg4UniformMatrix N_q Δζ k k := by
    rw [hdiag_eq]
    have hexp_lt : Real.exp (-Δζ) < 1 / 3 := by
      have hgt3 : (3 : ℝ) < Real.exp Δζ := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        exact Real.exp_lt_exp.mpr hΔζ
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos Δζ) (by norm_num)]
      linarith
    have hsig_gt : (3 / 4 : ℝ) < Real.sigmoid Δζ := by
      rw [Real.sigmoid_def, lt_inv_comm₀ (by norm_num) (by positivity)]
      linarith
    linarith
  have herase := Finset.add_sum_erase Finset.univ (fun j ↦ alg4UniformMatrix N_q Δζ k j)
    (Finset.mem_univ k)
  linarith

end ParametricGeneralization

/-! ### 3. Section 4.4.4: Neuron-by-Neuron Training, Euler Sign Analysis, and Contraction -/

section NeuronByNeuron

/-- Literal warm-start step `u + Δx • N_op u x` written in Suggestion 10 item 2 and Algorithm 5. -/
@[expose] def alg5LiteralEulerStep {n : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (Δx x : ℝ) (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  u + Δx • N_op u x
lemma alg5LiteralEulerStep_def {n : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (Δx x : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    alg5LiteralEulerStep N_op Δx x u = u + Δx • N_op u x := rfl

/-- Sign-consistent forward-Euler warm-start step `u - Δx • N_op u x` matching `du/dx = -N_op`. -/
@[expose] def repairedEulerStep {n : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (Δx x : ℝ) (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  u - Δx • N_op u x
lemma repairedEulerStep_def {n : ℕ}
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (Δx x : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    repairedEulerStep N_op Δx x u = u - Δx • N_op u x := rfl

/-- **Statement Discrepancy Theorem for Algorithm 5's Literal Euler Sign**: for any classical
solution `IsODESolutionOn N_op x₀ X g u` (`x₀ ≤ X`), the normalized one-step error
`Δx⁻¹ • (alg5LiteralEulerStep N_op Δx x₀ g - u (x₀ + Δx))` tends to `2 • N_op g x₀` as `Δx → 0⁺`,
which is nonzero whenever `N_op g x₀ ≠ 0`. -/
theorem tendsto_alg5LiteralEulerStep_defect {n : ℕ}
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {x₀ X : ℝ} (hx : x₀ ≤ X)
    {g : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsODESolutionOn N_op x₀ X g u) :
    Filter.Tendsto
      (fun Δx : ℝ ↦ Δx⁻¹ • (alg5LiteralEulerStep N_op Δx x₀ g - u (x₀ + Δx)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 : ℝ) • N_op g x₀)) := by
  have hd : HasDerivAt u (-N_op g x₀) x₀ := by
    simpa [hu.1] using hu.2 x₀ ⟨le_rfl, hx⟩
  have hslope := hd.tendsto_slope_zero_right
  rw [hu.1] at hslope
  have hlim := tendsto_const_nhds (x := N_op g x₀).sub hslope
  rw [sub_neg_eq_add, ← two_smul ℝ (N_op g x₀)] at hlim
  refine hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun Δx hΔx ↦ ?_)
  have hne : Δx ≠ 0 := (Set.mem_Ioi.mp hΔx).ne'
  ext i
  simp only [alg5LiteralEulerStep_def, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  field_simp [hne]; ring

/-- Concrete instantiation on the unit Harmonic Oscillator (`g = vec2 1 0`): the normalized one-step
defect of `alg5LiteralEulerStep` converges to `vec2 0 2 ≠ 0`. -/
theorem tendsto_alg5LiteralEulerStep_harmonic_ne_zero :
    Filter.Tendsto
      (fun Δx : ℝ ↦ Δx⁻¹ •
        (alg5LiteralEulerStep (harmonicOp 1 1) Δx 0 (vec2 1 0) -
          vec2 (Real.cos (0 + Δx)) (-Real.sin (0 + Δx))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (vec2 0 2)) ∧
    vec2 0 2 ≠ 0 := by
  have hlim := tendsto_alg5LiteralEulerStep_defect (by norm_num : (0 : ℝ) ≤ 100)
    isODESolutionOn_harmonic_unit
  have hvec : (2 : ℝ) • harmonicOp 1 1 (vec2 1 0) 0 = vec2 0 2 := by
    ext i; fin_cases i <;> simp [harmonicOp_apply]
  rw [hvec] at hlim
  refine ⟨hlim, fun h0 ↦ ?_⟩
  have h1 : (vec2 0 2) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun v ↦ v 1) h0
  simp at h1

/-- **First-Order Local Consistency of `repairedEulerStep`**: for any classical solution
`IsODESolutionOn N_op x₀ X g u` (`x₀ ≤ X`), the normalized one-step truncation error tends to `0`
as `Δx → 0⁺`. -/
theorem tendsto_repairedEulerStep_defect_zero {n : ℕ}
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)} {x₀ X : ℝ} (hx : x₀ ≤ X)
    {g : EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsODESolutionOn N_op x₀ X g u) :
    Filter.Tendsto
      (fun Δx : ℝ ↦ Δx⁻¹ • (repairedEulerStep N_op Δx x₀ g - u (x₀ + Δx)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hd : HasDerivAt u (-N_op g x₀) x₀ := by
    simpa [hu.1] using hu.2 x₀ ⟨le_rfl, hx⟩
  have hslope := hd.tendsto_slope_zero_right
  rw [hu.1] at hslope
  have hlim := tendsto_const_nhds (x := -N_op g x₀).sub hslope
  rw [sub_self] at hlim
  refine hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun Δx hΔx ↦ ?_)
  have hne : Δx ≠ 0 := (Set.mem_Ioi.mp hΔx).ne'
  ext i
  simp only [repairedEulerStep_def, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hne]; ring

/-- For autonomous operators `(fun u _ ↦ F u)`, `repairedEulerStep` coincides with
`forwardEulerStep (fun u ↦ -F u)`. -/
theorem repairedEulerStep_eq_forwardEulerStep {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Δx x : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    repairedEulerStep (fun v _ ↦ F v) Δx x u = forwardEulerStep (fun v ↦ -F v) Δx u := by
  rw [repairedEulerStep_def, forwardEulerStep_apply, smul_neg, sub_eq_add_neg]

/-- **Multi-Step Global Error Bound for `repairedEulerStep`** via Ladyzhenskaya–discrete Grönwall
(`norm_iterate_sub_le_gronwallEnvelope`): if `F` is `Λ`-Lipschitz (`0 ≤ Λ`) and the exact flow `φ`
has `O(h²)` local truncation defect `≤ C_loc * h ^ 2`, then after `m` steps of size `h ≥ 0` from
exact initial state `u 0 = g`, the global error is bounded by
`C_loc * h * gronwallEnvelope Λ (m * h)`. -/
theorem norm_iterate_repairedEulerStep_sub_le {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {h Λ C_loc : ℝ} (m : ℕ)
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (hLip : ∀ v₁ v₂, ‖F v₁ - F v₂‖ ≤ Λ * ‖v₁ - v₂‖)
    (href : ∀ k < m, u (((k : ℝ) + 1) * h) = φ h (u (k * h)))
    (hloc : ∀ k < m, ‖localTruncationDefect
      (fun τ v ↦ repairedEulerStep (fun z _ ↦ F z) τ 0 v) φ h (u (k * h))‖ ≤ C_loc * h ^ 2) :
    ‖(repairedEulerStep (fun z _ ↦ F z) h 0)^[m] (u 0) - u (m * h)‖ ≤
      C_loc * h * gronwallEnvelope Λ (m * h) := by
  have hstab : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin n),
      ‖repairedEulerStep (fun z _ ↦ F z) h 0 v₁ -
          repairedEulerStep (fun z _ ↦ F z) h 0 v₂‖ ≤ (1 + h * Λ) * ‖v₁ - v₂‖ := fun v₁ v₂ ↦ by
    have hsub : repairedEulerStep (fun z _ ↦ F z) h 0 v₁ -
        repairedEulerStep (fun z _ ↦ F z) h 0 v₂ = (v₁ - v₂) - h • (F v₁ - F v₂) := by
      simp only [repairedEulerStep_def, smul_sub]; abel
    calc
      ‖repairedEulerStep (fun z _ ↦ F z) h 0 v₁ -
          repairedEulerStep (fun z _ ↦ F z) h 0 v₂‖
      _ ≤ ‖v₁ - v₂‖ + ‖h • (F v₁ - F v₂)‖ := hsub ▸ norm_sub_le _ _
      _ = ‖v₁ - v₂‖ + h * ‖F v₁ - F v₂‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
      _ ≤ ‖v₁ - v₂‖ + h * (Λ * ‖v₁ - v₂‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hLip v₁ v₂) hh) ‖v₁ - v₂‖
      _ = (1 + h * Λ) * ‖v₁ - v₂‖ := by ring
  have hgron := norm_iterate_sub_le_gronwallEnvelope (Φ := fun τ v ↦
      repairedEulerStep (fun z _ ↦ F z) τ 0 v) (φ := φ) (y := u) (p := 1) (n := m)
    (u 0) hh hΛ hC hstab href (by simpa [pow_two] using hloc)
  simpa using hgron

/-! #### NbN Self-Improving Iteration and Uniform-in-`N` Contraction -/

/-- Component network in Algorithm 5 with frozen hidden weights `2 * Δζ / Δx`, hidden biases
`-(2 * Δζ / Δx) * x_k`, output weights `w2`, and initial-value bias `g_l`. -/
@[expose] noncomputable def nbnComponent {N : ℕ} (x₀ X Δζ : ℝ) (w2 : Fin N → ℝ) (g_l : ℝ) :
    SingleHiddenPINN N :=
  let Δx := gridStep x₀ X N
  { w1 := fun _ ↦ 2 * Δζ / Δx
    b1 := fun k ↦ -(2 * Δζ / Δx) * gridPoint x₀ Δx k.val
    w2 := w2
    b2 := g_l }
lemma nbnComponent_def {N : ℕ} (x₀ X Δζ : ℝ) (w2 : Fin N → ℝ) (g_l : ℝ) :
    nbnComponent x₀ X Δζ w2 g_l =
      let Δx := gridStep x₀ X N
      { w1 := fun _ ↦ 2 * Δζ / Δx
        b1 := fun k ↦ -(2 * Δζ / Δx) * gridPoint x₀ Δx k.val
        w2 := w2
        b2 := g_l } := rfl

/-- Multi-component `SystemPINN n N` parameterized by output-weight array `W : Fin n → Fin N → ℝ` in
Algorithm 5. -/
@[expose] noncomputable def nbnSystem {n N : ℕ} (x₀ X Δζ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (W : Fin n → Fin N → ℝ) : SystemPINN n N :=
  fun l ↦ nbnComponent x₀ X Δζ (W l) (g l)
lemma nbnSystem_def {n N : ℕ} (x₀ X Δζ : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (W : Fin n → Fin N → ℝ) (l : Fin n) :
    nbnSystem x₀ X Δζ g W l = nbnComponent x₀ X Δζ (W l) (g l) := rfl

/-- Synchronous (Jacobi) epoch map of Algorithm 5 updating all output weights `k : Fin N`
simultaneously from the previous epoch's weights via
`W'_{l, k} = -2 * Δx * N_op (u_θ(x_k)) x_k l / Δζ`. -/
@[expose] noncomputable def nbnStep {n N : ℕ} (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W : Fin n → Fin N → ℝ) : Fin n → Fin N → ℝ :=
  let Δx := gridStep x₀ X N
  fun l k ↦ -2 * Δx *
    N_op (evalSystem (nbnSystem x₀ X Δζ g W) (gridPoint x₀ Δx k.val))
      (gridPoint x₀ Δx k.val) l / Δζ
lemma nbnStep_def {n N : ℕ} (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W : Fin n → Fin N → ℝ) (l : Fin n) (k : Fin N) :
    nbnStep x₀ X Δζ N_op g W l k =
      -2 * gridStep x₀ X N *
        N_op (evalSystem (nbnSystem x₀ X Δζ g W) (gridPoint x₀ (gridStep x₀ X N) k.val))
          (gridPoint x₀ (gridStep x₀ X N) k.val) l / Δζ := rfl

/-- `E`-epoch iterate `(nbnStep x₀ X Δζ N_op g)^[E]` of synchronous (Jacobi) Neuron-by-Neuron
training. -/
@[expose] noncomputable def nbnIter {n N : ℕ} (E : ℕ) (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W₀ : Fin n → Fin N → ℝ) : Fin n → Fin N → ℝ :=
  (nbnStep x₀ X Δζ N_op g)^[E] W₀
lemma nbnIter_def {n N : ℕ} (E : ℕ) (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W₀ : Fin n → Fin N → ℝ) :
    nbnIter E x₀ X Δζ N_op g W₀ = (nbnStep x₀ X Δζ N_op g)^[E] W₀ := rfl

/-- **1-Epoch Exact Stationarity for State-Independent Operators**: when `N_op u x` depends only on
`x` (as in the Charged Sphere and Charged Plane benchmarks), `nbnIter (E + 1)` stabilizes in a
single epoch (`= nbnStep ... W₀`) for every `E : ℕ` and initial weight array `W₀`. -/
theorem nbnIter_succ_eq_of_state_indep {n N : ℕ} (E : ℕ) (x₀ X Δζ : ℝ)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hind : ∀ u₁ u₂ x, N_op u₁ x = N_op u₂ x)
    (g : EuclideanSpace ℝ (Fin n)) (W₀ : Fin n → Fin N → ℝ) :
    nbnIter (E + 1) x₀ X Δζ N_op g W₀ = nbnStep x₀ X Δζ N_op g W₀ := by
  have hconst : ∀ W₁ W₂ : Fin n → Fin N → ℝ,
      nbnStep x₀ X Δζ N_op g W₁ = nbnStep x₀ X Δζ N_op g W₂ := fun W₁ W₂ ↦ by
    ext l k; rw [nbnStep_def, nbnStep_def]
    rw [hind _ (evalSystem (nbnSystem x₀ X Δζ g W₂) (gridPoint x₀ (gridStep x₀ X N) k.val)) _]
  induction E with
  | zero => rfl
  | succ m _ =>
    rw [nbnIter_def, Function.iterate_succ_apply']
    exact hconst _ W₀

/-- **Uniform-in-`N` Lipschitz Bound for `nbnStep`**: because `N * gridStep x₀ X N = X - x₀`
cancels the `N`-neuron hidden-layer sum, `nbnStep` is Lipschitz in the `Pi` sup norm on
`Fin n → Fin N → ℝ` with `N`-independent constant `2 * (X - x₀) * L * √n / Δζ`. -/
theorem norm_nbnStep_sub_le {n N : ℕ} {x₀ X Δζ : ℝ} {L : NNReal}
    (hx : x₀ < X) (hN : 0 < N) (hΔζ : 0 < Δζ)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hLip : ∀ x, LipschitzWith L (fun u ↦ N_op u x))
    (g : EuclideanSpace ℝ (Fin n)) (W₁ W₂ : Fin n → Fin N → ℝ) :
    ‖nbnStep x₀ X Δζ N_op g W₁ - nbnStep x₀ X Δζ N_op g W₂‖ ≤
      (2 * (X - x₀) * (L : ℝ) * Real.sqrt (n : ℝ) / Δζ) * ‖W₁ - W₂‖ := by
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hΔx_pos : 0 < gridStep x₀ X N := gridStep_pos hx hN
  have hN_mul_step : (N : ℝ) * gridStep x₀ X N = X - x₀ := by
    rw [gridStep_def]; exact mul_div_cancel₀ _ hN_real.ne'
  have hcoord_eval : ∀ (l : Fin n) (x : ℝ),
      |(nbnSystem x₀ X Δζ g W₁ l).eval x - (nbnSystem x₀ X Δζ g W₂ l).eval x| ≤
        (N : ℝ) * ‖W₁ - W₂‖ := fun l x ↦ by
    simp only [nbnSystem_def, nbnComponent_def, SingleHiddenPINN.eval_mk,
      add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← sub_mul]
    calc
      |∑ k : Fin N, (W₁ l k - W₂ l k) * Real.sigmoid _|
      _ ≤ ∑ k : Fin N, |(W₁ l k - W₂ l k) * Real.sigmoid _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, ‖W₁ - W₂‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_of_pos (Real.sigmoid_pos _)]
        have hw_le : |W₁ l k - W₂ l k| ≤ ‖W₁ - W₂‖ := by
          have h1 : ‖(W₁ - W₂) l k‖ ≤ ‖(W₁ - W₂) l‖ := norm_le_pi_norm ((W₁ - W₂) l) k
          have h2 : ‖(W₁ - W₂) l‖ ≤ ‖W₁ - W₂‖ := norm_le_pi_norm (W₁ - W₂) l
          simpa [Real.norm_eq_abs] using h1.trans h2
        exact (mul_le_mul_of_nonneg_left (Real.sigmoid_le_one _) (abs_nonneg _)).trans
          (by simpa using hw_le)
      _ = (N : ℝ) * ‖W₁ - W₂‖ := by simp
  have heuclid_eval : ∀ x : ℝ,
      ‖evalSystem (nbnSystem x₀ X Δζ g W₁) x - evalSystem (nbnSystem x₀ X Δζ g W₂) x‖ ≤
        Real.sqrt (n : ℝ) * ((N : ℝ) * ‖W₁ - W₂‖) := fun x ↦ by
    have hrhs_nn : 0 ≤ Real.sqrt (n : ℝ) * ((N : ℝ) * ‖W₁ - W₂‖) := by positivity
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      (∑ l : Fin n, (evalSystem (nbnSystem x₀ X Δζ g W₁) x l -
          evalSystem (nbnSystem x₀ X Δζ g W₂) x l) ^ 2)
      _ ≤ ∑ _ : Fin n, ((N : ℝ) * ‖W₁ - W₂‖) ^ 2 := Finset.sum_le_sum fun l _ ↦ by
        rw [evalSystem_apply, evalSystem_apply, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_eval l x) 2
      _ = (n : ℝ) * ((N : ℝ) * ‖W₁ - W₂‖) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt (n : ℝ) * ((N : ℝ) * ‖W₁ - W₂‖)) ^ 2 := by
        have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
        linear_combination -((N : ℝ) ^ 2 * ‖W₁ - W₂‖ ^ 2) * hsqn
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, nbnStep_def, nbnStep_def]
  let xk := gridPoint x₀ (gridStep x₀ X N) k.val
  let u₁ := evalSystem (nbnSystem x₀ X Δζ g W₁) xk
  let u₂ := evalSystem (nbnSystem x₀ X Δζ g W₂) xk
  have hsub : -2 * gridStep x₀ X N * N_op u₁ xk l / Δζ -
      (-2 * gridStep x₀ X N * N_op u₂ xk l / Δζ) =
      -(2 * gridStep x₀ X N / Δζ) * (N_op u₁ xk l - N_op u₂ xk l) := by ring
  rw [hsub, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * gridStep x₀ X N / Δζ)]
  have hNop_le : |N_op u₁ xk l - N_op u₂ xk l| ≤
      (L : ℝ) * (Real.sqrt (n : ℝ) * ((N : ℝ) * ‖W₁ - W₂‖)) := by
    have hcomp : |N_op u₁ xk l - N_op u₂ xk l| ≤ ‖N_op u₁ xk - N_op u₂ xk‖ := by
      simpa using PiLp.norm_apply_le (N_op u₁ xk - N_op u₂ xk) l
    have hL := (hLip xk).dist_le_mul u₁ u₂
    rw [dist_eq_norm, dist_eq_norm] at hL
    exact (hcomp.trans hL).trans
      (mul_le_mul_of_nonneg_left (heuclid_eval xk) (NNReal.coe_nonneg L))
  calc
    (2 * gridStep x₀ X N / Δζ) * |N_op u₁ xk l - N_op u₂ xk l|
    _ ≤ (2 * gridStep x₀ X N / Δζ) *
          ((L : ℝ) * (Real.sqrt (n : ℝ) * ((N : ℝ) * ‖W₁ - W₂‖))) :=
      mul_le_mul_of_nonneg_left hNop_le (by positivity)
    _ = (2 * ((N : ℝ) * gridStep x₀ X N) * (L : ℝ) * Real.sqrt (n : ℝ) / Δζ) * ‖W₁ - W₂‖ := by
      ring
    _ = (2 * (X - x₀) * (L : ℝ) * Real.sqrt (n : ℝ) / Δζ) * ‖W₁ - W₂‖ := by
      rw [hN_mul_step]

/-- **Short-Window Contraction of NbN Training**: whenever the window length `X - x₀ > 0` satisfies
`2 * (X - x₀) * L * √n < Δζ`, `nbnStep` is a strict contraction (`ContractingWith`) with
`N`-independent contraction factor `κ = 2 * (X - x₀) * L * √n / Δζ < 1`. -/
theorem contractingWith_nbnStep {n N : ℕ} {x₀ X Δζ : ℝ} {L : NNReal}
    (hx : x₀ < X) (hN : 0 < N) (hΔζ : 0 < Δζ)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hLip : ∀ x, LipschitzWith L (fun u ↦ N_op u x))
    (hsmall : 2 * (X - x₀) * (L : ℝ) * Real.sqrt (n : ℝ) < Δζ)
    (g : EuclideanSpace ℝ (Fin n)) :
    ContractingWith
      (NNReal.mk (2 * (X - x₀) * (L : ℝ) * Real.sqrt (n : ℝ) / Δζ) (by
        have : 0 ≤ X - x₀ := sub_nonneg.mpr hx.le
        positivity))
      (nbnStep (N := N) x₀ X Δζ N_op g) := by
  refine ⟨(div_lt_one hΔζ).mpr hsmall, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_
  rw [NNReal.coe_mk, dist_eq_norm, dist_eq_norm]
  exact norm_nbnStep_sub_le hx hN hΔζ hLip g W₁ W₂

/-- **Existence, Uniqueness, and Geometric Convergence of NbN Fixed Points**: on any time window
satisfying `2 * (X - x₀) * L * √n < Δζ`, `nbnStep` possesses a unique output-weight fixed point
`W_star : Fin n → Fin N → ℝ`, and `nbnIter E ... W₀` converges to `W_star` from every initialization
`W₀` as `E → ∞`. -/
theorem existsUnique_fixedPt_and_tendsto_nbnIter {n N : ℕ} {x₀ X Δζ : ℝ} {L : NNReal}
    (hx : x₀ < X) (hN : 0 < N) (hΔζ : 0 < Δζ)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hLip : ∀ x, LipschitzWith L (fun u ↦ N_op u x))
    (hsmall : 2 * (X - x₀) * (L : ℝ) * Real.sqrt (n : ℝ) < Δζ)
    (g : EuclideanSpace ℝ (Fin n)) :
    ∃! W_star : Fin n → Fin N → ℝ,
      Function.IsFixedPt (nbnStep x₀ X Δζ N_op g) W_star ∧
      ∀ W₀ : Fin n → Fin N → ℝ,
        Filter.Tendsto (fun E ↦ nbnIter E x₀ X Δζ N_op g W₀) Filter.atTop (nhds W_star) := by
  have hcon := contractingWith_nbnStep (N := N) hx hN hΔζ hLip hsmall g
  let W_star := ContractingWith.fixedPoint (nbnStep x₀ X Δζ N_op g) hcon
  refine ⟨W_star, ⟨hcon.fixedPoint_isFixedPt, fun W₀ ↦ hcon.tendsto_iterate_fixedPoint W₀⟩, ?_⟩
  rintro W' ⟨hfix', _⟩
  exact hcon.fixedPoint_unique hfix'

/-- Single inner-loop neuron update of Algorithm 5 at index `k : Fin N`: updates the `k`-th
output-weight column `W · k` in place using the current network prediction `u_θ(x_k)` while
leaving all other columns `j ≠ k` unchanged. -/
@[expose] noncomputable def nbnNeuronStep {n N : ℕ} (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (k : Fin N) (W : Fin n → Fin N → ℝ) :
    Fin n → Fin N → ℝ :=
  fun l j ↦ if j = k then nbnStep x₀ X Δζ N_op g W l k else W l j
lemma nbnNeuronStep_def {n N : ℕ} (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (k : Fin N) (W : Fin n → Fin N → ℝ)
    (l : Fin n) (j : Fin N) :
    nbnNeuronStep x₀ X Δζ N_op g k W l j =
      if j = k then nbnStep x₀ X Δζ N_op g W l k else W l j := rfl

/-- One sequential (in-place Gauss–Seidel) epoch of Algorithm 5's inner loop
(`for k = 0, ..., N - 1`), updating each neuron column `k : Fin N` in place from the immediately
preceding weights. -/
@[expose] noncomputable def nbnSweep {n N : ℕ} (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W : Fin n → Fin N → ℝ) : Fin n → Fin N → ℝ :=
  Fin.foldl N (fun W' k ↦ nbnNeuronStep x₀ X Δζ N_op g k W') W
lemma nbnSweep_def {n N : ℕ} (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W : Fin n → Fin N → ℝ) :
    nbnSweep x₀ X Δζ N_op g W =
      Fin.foldl N (fun W' k ↦ nbnNeuronStep x₀ X Δζ N_op g k W') W := rfl

/-- `E`-epoch iterate `(nbnSweep x₀ X Δζ N_op g)^[E]` of Algorithm 5's sequential
(in-place Gauss–Seidel) Neuron-by-Neuron training. -/
@[expose] noncomputable def nbnSweepIter {n N : ℕ} (E : ℕ) (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W₀ : Fin n → Fin N → ℝ) : Fin n → Fin N → ℝ :=
  (nbnSweep x₀ X Δζ N_op g)^[E] W₀
lemma nbnSweepIter_def {n N : ℕ} (E : ℕ) (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W₀ : Fin n → Fin N → ℝ) :
    nbnSweepIter E x₀ X Δζ N_op g W₀ = (nbnSweep x₀ X Δζ N_op g)^[E] W₀ := rfl

private noncomputable def nbnSweepPrefix {n N : ℕ} (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W : Fin n → Fin N → ℝ) :
    (m : ℕ) → m ≤ N → Fin n → Fin N → ℝ
  | 0, _ => W
  | m + 1, hm =>
    nbnNeuronStep x₀ X Δζ N_op g ⟨m, hm⟩
      (nbnSweepPrefix x₀ X Δζ N_op g W m (Nat.le_of_succ_le hm))

private lemma foldl_nbnNeuronStep_eq_nbnSweepPrefix {n N : ℕ} (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W : Fin n → Fin N → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ N),
      Fin.foldl m (fun W' (k : Fin m) ↦
        nbnNeuronStep x₀ X Δζ N_op g ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ W') W =
      nbnSweepPrefix x₀ X Δζ N_op g W m hm
  | 0, _ => by simp [Fin.foldl_zero, nbnSweepPrefix]
  | m + 1, hm => by
    rw [Fin.foldl_succ_last, nbnSweepPrefix]
    congr 1
    exact foldl_nbnNeuronStep_eq_nbnSweepPrefix x₀ X Δζ N_op g W m (Nat.le_of_succ_le hm)

private lemma nbnSweep_eq_nbnSweepPrefix {n N : ℕ} (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W : Fin n → Fin N → ℝ) :
    nbnSweep x₀ X Δζ N_op g W = nbnSweepPrefix x₀ X Δζ N_op g W N le_rfl :=
  foldl_nbnNeuronStep_eq_nbnSweepPrefix x₀ X Δζ N_op g W N le_rfl

private lemma nbnSweepPrefix_stable_of_le {n N : ℕ} (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W : Fin n → Fin N → ℝ)
    (m₁ : ℕ) (hm₁ : m₁ ≤ N) (l : Fin n) (j : Fin N) (hj : j.val < m₁) :
    ∀ (m₂ : ℕ) (hm₂ : m₂ ≤ N), m₁ ≤ m₂ →
      nbnSweepPrefix x₀ X Δζ N_op g W m₂ hm₂ l j =
        nbnSweepPrefix x₀ X Δζ N_op g W m₁ hm₁ l j
  | 0, _, hle => by omega
  | m₂ + 1, hm₂, hle => by
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : m₁ ≤ m₂ := Nat.lt_succ_iff.mp hlt
      have hne : j ≠ ⟨m₂, hm₂⟩ := fun heq ↦ by
        have : j.val = m₂ := congrArg Fin.val heq
        omega
      simp only [nbnSweepPrefix, nbnNeuronStep_def, hne, ↓reduceIte]
      exact nbnSweepPrefix_stable_of_le x₀ X Δζ N_op g W m₁ hm₁ l j hj m₂
        (Nat.le_of_succ_le hm₂) hle'

/-- **Exact Fixed-Point Equivalence between Sequential (Gauss–Seidel) and Synchronous (Jacobi)
Algorithm 5 Epochs**: `W` is a fixed point of the in-place sequential sweep `nbnSweep` if and only
if it is a fixed point of the synchronous epoch map `nbnStep`. -/
theorem nbnSweep_isFixedPt_iff {n N : ℕ} (x₀ X Δζ : ℝ)
    (N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n)) (W : Fin n → Fin N → ℝ) :
    Function.IsFixedPt (nbnSweep x₀ X Δζ N_op g) W ↔
      Function.IsFixedPt (nbnStep x₀ X Δζ N_op g) W := by
  constructor
  · intro hfix
    have hpref_fix : ∀ (m : ℕ) (hm : m ≤ N), nbnSweepPrefix x₀ X Δζ N_op g W m hm = W := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hm' := Nat.le_of_succ_le hm
        have him : nbnSweepPrefix x₀ X Δζ N_op g W m hm' = W := ih hm'
        ext l j
        rw [nbnSweepPrefix, him, nbnNeuronStep_def]
        split_ifs with hj
        · subst hj
          have hstab := nbnSweepPrefix_stable_of_le x₀ X Δζ N_op g W (m + 1) hm l ⟨m, hm⟩
            (Nat.lt_succ_self m) N le_rfl hm
          simp only [nbnSweepPrefix, him, nbnNeuronStep_def, ↓reduceIte] at hstab
          rw [← hstab, ← nbnSweep_eq_nbnSweepPrefix]
          exact congrFun (congrFun hfix l) ⟨m, hm⟩
        · rfl
    ext l k
    have hm1 := hpref_fix (k.val + 1) k.isLt
    have hm0 := hpref_fix k.val (Nat.le_of_succ_le k.isLt)
    rw [nbnSweepPrefix, hm0] at hm1
    have hm1l := congrFun (congrFun hm1 l) k
    simpa [nbnNeuronStep_def] using hm1l
  · intro hfix
    have hstep_fix : ∀ k : Fin N, nbnNeuronStep x₀ X Δζ N_op g k W = W := fun k ↦ by
      ext l j
      rw [nbnNeuronStep_def]
      split_ifs with hj
      · subst hj; exact congrFun (congrFun hfix l) j
      · rfl
    have hpref_fix : ∀ (m : ℕ) (hm : m ≤ N), nbnSweepPrefix x₀ X Δζ N_op g W m hm = W := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [nbnSweepPrefix, ih (Nat.le_of_succ_le hm), hstep_fix ⟨m, hm⟩]
    rw [Function.IsFixedPt, nbnSweep_eq_nbnSweepPrefix]
    exact hpref_fix N le_rfl

/-- **1-Epoch Exact Stationarity of Sequential `nbnSweepIter` for State-Independent Operators**:
when `N_op u x` depends only on `x`, `nbnSweepIter (E + 1)` stabilizes in a single epoch to
`nbnStep x₀ X Δζ N_op g W₀` for every `E : ℕ` and initial weight array `W₀`. -/
theorem nbnSweepIter_succ_eq_of_state_indep {n N : ℕ} (E : ℕ) (x₀ X Δζ : ℝ)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hind : ∀ u₁ u₂ x, N_op u₁ x = N_op u₂ x)
    (g : EuclideanSpace ℝ (Fin n)) (W₀ : Fin n → Fin N → ℝ) :
    nbnSweepIter (E + 1) x₀ X Δζ N_op g W₀ = nbnStep x₀ X Δζ N_op g W₀ := by
  have hconst : ∀ W₁ W₂ : Fin n → Fin N → ℝ,
      nbnStep x₀ X Δζ N_op g W₁ = nbnStep x₀ X Δζ N_op g W₂ := fun W₁ W₂ ↦ by
    ext l k; rw [nbnStep_def, nbnStep_def]
    rw [hind _ (evalSystem (nbnSystem x₀ X Δζ g W₂) (gridPoint x₀ (gridStep x₀ X N) k.val)) _]
  have hpref : ∀ (W : Fin n → Fin N → ℝ) (m : ℕ) (hm : m ≤ N) (l : Fin n) (j : Fin N),
      nbnSweepPrefix x₀ X Δζ N_op g W m hm l j =
        if j.val < m then nbnStep x₀ X Δζ N_op g W₀ l j else W l j := by
    intro W m
    induction m with
    | zero => intro _ l j; simp [nbnSweepPrefix]
    | succ m ih =>
      intro hm l j
      rw [nbnSweepPrefix, nbnNeuronStep_def]
      by_cases hj : j = ⟨m, hm⟩
      · subst hj
        simp only [Nat.lt_succ_self, ↓reduceIte]
        rw [hconst _ W₀]
      · have hne : j.val ≠ m := fun h ↦ hj (Fin.ext h)
        by_cases hlt : j.val < m
        · have hlt1 : j.val < m + 1 := Nat.lt_succ_of_lt hlt
          simp only [hj, hlt1, ↓reduceIte]
          rw [ih (Nat.le_of_succ_le hm) l j]
          simp only [hlt, ↓reduceIte]
        · have hnot1 : ¬ j.val < m + 1 := by omega
          simp only [hj, hnot1, ↓reduceIte]
          rw [ih (Nat.le_of_succ_le hm) l j]
          simp only [hlt, ↓reduceIte]
  have hsweep : ∀ W : Fin n → Fin N → ℝ,
      nbnSweep x₀ X Δζ N_op g W = nbnStep x₀ X Δζ N_op g W₀ := fun W ↦ by
    ext l j
    rw [nbnSweep_eq_nbnSweepPrefix, hpref W N le_rfl l j]
    simp only [j.isLt, ↓reduceIte]
  induction E with
  | zero => exact hsweep W₀
  | succ m _ =>
    rw [nbnSweepIter_def, Function.iterate_succ_apply']
    exact hsweep _

/-- **Uniform-in-`N` Lipschitz Bound for Sequential `nbnSweep`**: whenever the window length
`X - x₀ > 0` satisfies `2 * (X - x₀) * L * √n ≤ Δζ`, one full Gauss–Seidel sweep `nbnSweep`
satisfies the exact same `N`-independent Lipschitz bound `2 * (X - x₀) * L * √n / Δζ` in the
`Pi` sup norm on `Fin n → Fin N → ℝ`. -/
theorem norm_nbnSweep_sub_le {n N : ℕ} {x₀ X Δζ : ℝ} {L : NNReal}
    (hx : x₀ < X) (hN : 0 < N) (hΔζ : 0 < Δζ)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hLip : ∀ x, LipschitzWith L (fun u ↦ N_op u x))
    (hle : 2 * (X - x₀) * (L : ℝ) * Real.sqrt (n : ℝ) ≤ Δζ)
    (g : EuclideanSpace ℝ (Fin n)) (W₁ W₂ : Fin n → Fin N → ℝ) :
    ‖nbnSweep x₀ X Δζ N_op g W₁ - nbnSweep x₀ X Δζ N_op g W₂‖ ≤
      (2 * (X - x₀) * (L : ℝ) * Real.sqrt (n : ℝ) / Δζ) * ‖W₁ - W₂‖ := by
  let κ : ℝ := 2 * (X - x₀) * (L : ℝ) * Real.sqrt (n : ℝ) / Δζ
  have hκ_nonneg : 0 ≤ κ := by
    have : 0 ≤ X - x₀ := sub_nonneg.mpr hx.le
    positivity
  have hκ_le_one : κ ≤ 1 := (div_le_one hΔζ).mpr hle
  have hpref : ∀ (m : ℕ) (hm : m ≤ N) (l : Fin n) (j : Fin N),
      |nbnSweepPrefix x₀ X Δζ N_op g W₁ m hm l j -
          nbnSweepPrefix x₀ X Δζ N_op g W₂ m hm l j| ≤
        if j.val < m then κ * ‖W₁ - W₂‖ else ‖W₁ - W₂‖ := by
    intro m
    induction m with
    | zero =>
      intro _ l j
      simp only [nbnSweepPrefix, Nat.not_lt_zero, ↓reduceIte]
      have h1 : ‖(W₁ - W₂) l j‖ ≤ ‖(W₁ - W₂) l‖ := norm_le_pi_norm ((W₁ - W₂) l) j
      have h2 : ‖(W₁ - W₂) l‖ ≤ ‖W₁ - W₂‖ := norm_le_pi_norm (W₁ - W₂) l
      simpa [Real.norm_eq_abs] using h1.trans h2
    | succ m ih =>
      intro hm l j
      have hm' := Nat.le_of_succ_le hm
      let U₁ := nbnSweepPrefix x₀ X Δζ N_op g W₁ m hm'
      let U₂ := nbnSweepPrefix x₀ X Δζ N_op g W₂ m hm'
      have hU_le : ‖U₁ - U₂‖ ≤ ‖W₁ - W₂‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun l' ↦
          (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j' ↦ ?_
        rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
        have hih := ih hm' l' j'
        split_ifs at hih
        · exact hih.trans (mul_le_of_le_one_left (norm_nonneg _) hκ_le_one)
        · exact hih
      simp only [nbnSweepPrefix, nbnNeuronStep_def]
      by_cases hj : j = ⟨m, hm⟩
      · subst hj
        simp only [Nat.lt_succ_self, ↓reduceIte]
        have hstep := norm_nbnStep_sub_le (N := N) hx hN hΔζ hLip g U₁ U₂
        have hcoord : |nbnStep x₀ X Δζ N_op g U₁ l ⟨m, hm⟩ -
            nbnStep x₀ X Δζ N_op g U₂ l ⟨m, hm⟩| ≤
            ‖nbnStep x₀ X Δζ N_op g U₁ - nbnStep x₀ X Δζ N_op g U₂‖ := by
          have h1 : ‖(nbnStep x₀ X Δζ N_op g U₁ - nbnStep x₀ X Δζ N_op g U₂) l ⟨m, hm⟩‖ ≤
              ‖(nbnStep x₀ X Δζ N_op g U₁ - nbnStep x₀ X Δζ N_op g U₂) l‖ :=
            norm_le_pi_norm _ _
          have h2 : ‖(nbnStep x₀ X Δζ N_op g U₁ - nbnStep x₀ X Δζ N_op g U₂) l‖ ≤
              ‖nbnStep x₀ X Δζ N_op g U₁ - nbnStep x₀ X Δζ N_op g U₂‖ :=
            norm_le_pi_norm _ _
          simpa [Real.norm_eq_abs] using h1.trans h2
        exact (hcoord.trans hstep).trans (mul_le_mul_of_nonneg_left hU_le hκ_nonneg)
      · have hne : j.val ≠ m := fun h ↦ hj (Fin.ext h)
        by_cases hlt : j.val < m
        · have hlt1 : j.val < m + 1 := Nat.lt_succ_of_lt hlt
          simp only [hj, hlt1, ↓reduceIte]
          have hih := ih hm' l j
          simpa [hlt] using hih
        · have hnot1 : ¬ j.val < m + 1 := by omega
          simp only [hj, hnot1, ↓reduceIte]
          have hih := ih hm' l j
          simpa [hlt] using hih
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hκ_nonneg (norm_nonneg _))).mpr fun l ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hκ_nonneg (norm_nonneg _))).mpr fun j ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs, nbnSweep_eq_nbnSweepPrefix,
    nbnSweep_eq_nbnSweepPrefix]
  have hN := hpref N le_rfl l j
  simpa [j.isLt] using hN

/-- **Short-Window Contraction of Sequential Algorithm 5 Training**: whenever the window length
`X - x₀ > 0` satisfies `2 * (X - x₀) * L * √n < Δζ`, the sequential Gauss–Seidel epoch sweep
`nbnSweep` is a strict contraction (`ContractingWith`) with the `N`-independent contraction factor
`κ = 2 * (X - x₀) * L * √n / Δζ < 1`. -/
theorem contractingWith_nbnSweep {n N : ℕ} {x₀ X Δζ : ℝ} {L : NNReal}
    (hx : x₀ < X) (hN : 0 < N) (hΔζ : 0 < Δζ)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hLip : ∀ x, LipschitzWith L (fun u ↦ N_op u x))
    (hsmall : 2 * (X - x₀) * (L : ℝ) * Real.sqrt (n : ℝ) < Δζ)
    (g : EuclideanSpace ℝ (Fin n)) :
    ContractingWith
      (NNReal.mk (2 * (X - x₀) * (L : ℝ) * Real.sqrt (n : ℝ) / Δζ) (by
        have : 0 ≤ X - x₀ := sub_nonneg.mpr hx.le
        positivity))
      (nbnSweep (N := N) x₀ X Δζ N_op g) := by
  refine ⟨(div_lt_one hΔζ).mpr hsmall, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_
  rw [NNReal.coe_mk, dist_eq_norm, dist_eq_norm]
  exact norm_nbnSweep_sub_le hx hN hΔζ hLip hsmall.le g W₁ W₂

/-- **Existence, Uniqueness, and Geometric Convergence of Sequential Algorithm 5 Training**: on any
time window satisfying `2 * (X - x₀) * L * √n < Δζ`, `nbnSweep` possesses a unique output-weight
fixed point `W_star : Fin n → Fin N → ℝ` (coinciding with the unique fixed point of `nbnStep`),
and `nbnSweepIter E ... W₀` converges to `W_star` from every initialization `W₀` as `E → ∞`. -/
theorem existsUnique_fixedPt_and_tendsto_nbnSweepIter {n N : ℕ} {x₀ X Δζ : ℝ} {L : NNReal}
    (hx : x₀ < X) (hN : 0 < N) (hΔζ : 0 < Δζ)
    {N_op : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hLip : ∀ x, LipschitzWith L (fun u ↦ N_op u x))
    (hsmall : 2 * (X - x₀) * (L : ℝ) * Real.sqrt (n : ℝ) < Δζ)
    (g : EuclideanSpace ℝ (Fin n)) :
    ∃! W_star : Fin n → Fin N → ℝ,
      Function.IsFixedPt (nbnSweep x₀ X Δζ N_op g) W_star ∧
      Function.IsFixedPt (nbnStep x₀ X Δζ N_op g) W_star ∧
      ∀ W₀ : Fin n → Fin N → ℝ,
        Filter.Tendsto (fun E ↦ nbnSweepIter E x₀ X Δζ N_op g W₀) Filter.atTop (nhds W_star) := by
  have hcon := contractingWith_nbnSweep (N := N) hx hN hΔζ hLip hsmall g
  let W_star := ContractingWith.fixedPoint (nbnSweep x₀ X Δζ N_op g) hcon
  refine ⟨W_star, ⟨hcon.fixedPoint_isFixedPt,
    (nbnSweep_isFixedPt_iff x₀ X Δζ N_op g W_star).mp hcon.fixedPoint_isFixedPt,
    fun W₀ ↦ hcon.tendsto_iterate_fixedPoint W₀⟩, ?_⟩
  rintro W' ⟨hfix', _, _⟩
  exact hcon.fixedPoint_unique hfix'

end NeuronByNeuron

/-! ### 4. Appendices A & B: Relative $\ell^2$ Error $\epsilon$ and Generalization Ratio $\mu$ -/

section AccuracyAndGeneralization

/-- Appendix A relative total discrete $\ell^2$ accuracy functional
`√((∑ i, (u_pred (pts i) - u_ref (pts i))²) / |ι|) * (√((∑ i, u_ref (pts i)²) / |ι|))⁻¹`. -/
@[expose] noncomputable def paperRelL2Error {ι α : Type*} [Fintype ι] (pts : ι → α)
    (u_pred u_ref : α → ℝ) : ℝ :=
  Real.sqrt ((∑ i : ι, (u_pred (pts i) - u_ref (pts i)) ^ 2) / (Fintype.card ι : ℝ)) *
    (Real.sqrt ((∑ i : ι, (u_ref (pts i)) ^ 2) / (Fintype.card ι : ℝ)))⁻¹

lemma paperRelL2Error_def {ι α : Type*} [Fintype ι] (pts : ι → α)
    (u_pred u_ref : α → ℝ) :
    paperRelL2Error pts u_pred u_ref =
      Real.sqrt ((∑ i : ι, (u_pred (pts i) - u_ref (pts i)) ^ 2) / (Fintype.card ι : ℝ)) *
        (Real.sqrt ((∑ i : ι, (u_ref (pts i)) ^ 2) / (Fintype.card ι : ℝ)))⁻¹ := rfl

/-- On any nonempty evaluation set `[Nonempty ι]`, `paperRelL2Error` coincides identically with
`NumericalAnalysis.relativeL2Error (u_ref ∘ pts) (u_pred ∘ pts)`. -/
theorem paperRelL2Error_eq_relativeL2Error {ι α : Type*} [Fintype ι] [Nonempty ι]
    (pts : ι → α) (u_pred u_ref : α → ℝ) :
    paperRelL2Error pts u_pred u_ref =
      NumericalAnalysis.relativeL2Error (u_ref ∘ pts) (u_pred ∘ pts) := by
  have hsqrt : Real.sqrt (Fintype.card ι : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  rw [paperRelL2Error_def, NumericalAnalysis.relativeL2Error_def,
    NumericalAnalysis.l2GridNorm_def, NumericalAnalysis.l2GridNorm_def,
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← div_eq_mul_inv,
    div_div_div_cancel_right₀ hsqrt]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply, Function.comp_apply]; ring

/-- Appendix B training-parameter-grid relative $\ell^2$ error `ε_1[u_pred, u_ref]` over
`Fin N_e × Fin N_q`. -/
@[expose] noncomputable def paramGridError1 {N_e N_q : ℕ} (xPts : Fin N_e → ℝ) (qPts : Fin N_q → ℝ)
    (u_pred u_ref : ℝ → ℝ → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error
    (fun p : Fin N_e × Fin N_q ↦ u_ref (xPts p.1) (qPts p.2))
    (fun p : Fin N_e × Fin N_q ↦ u_pred (xPts p.1) (qPts p.2))
lemma paramGridError1_def {N_e N_q : ℕ} (xPts : Fin N_e → ℝ) (qPts : Fin N_q → ℝ)
    (u_pred u_ref : ℝ → ℝ → ℝ) :
    paramGridError1 xPts qPts u_pred u_ref =
      NumericalAnalysis.relativeL2Error
        (fun p : Fin N_e × Fin N_q ↦ u_ref (xPts p.1) (qPts p.2))
        (fun p : Fin N_e × Fin N_q ↦ u_pred (xPts p.1) (qPts p.2)) := rfl

/-- Midpoint test parameter `q_{j + 1/2} = q₀ + (j + 1 / 2) * Δq` maximally separated from adjacent
training nodes `q_j` and `q_{j+1}`. -/
@[expose] noncomputable def midpointParam (q₀ Δq : ℝ) (j : ℕ) : ℝ :=
  q₀ + ((j : ℝ) + 1 / 2) * Δq
lemma midpointParam_def (q₀ Δq : ℝ) (j : ℕ) :
    midpointParam q₀ Δq j = q₀ + ((j : ℝ) + 1 / 2) * Δq := rfl

/-- `midpointParam q₀ Δq j` is the exact midpoint `(q_j + q_{j+1}) / 2` of consecutive uniform
parameter nodes. -/
theorem midpointParam_eq_avg (q₀ Δq : ℝ) (j : ℕ) :
    midpointParam q₀ Δq j = (gridPoint q₀ Δq j + gridPoint q₀ Δq (j + 1)) / 2 := by
  rw [midpointParam_def, gridPoint_def, gridPoint_def]; push_cast; ring

/-- Appendix B offset-parameter-grid relative $\ell^2$ error `ε_{1/2}[u_pred, u_ref]` over
`Fin N_e × Fin (N_q - 1)`. -/
@[expose] noncomputable def paramGridErrorHalf {N_e N_q : ℕ} (xPts : Fin N_e → ℝ) (q₀ Δq : ℝ)
    (u_pred u_ref : ℝ → ℝ → ℝ) : ℝ :=
  NumericalAnalysis.relativeL2Error
    (fun p : Fin N_e × Fin (N_q - 1) ↦ u_ref (xPts p.1) (midpointParam q₀ Δq p.2.val))
    (fun p : Fin N_e × Fin (N_q - 1) ↦ u_pred (xPts p.1) (midpointParam q₀ Δq p.2.val))
lemma paramGridErrorHalf_def {N_e N_q : ℕ} (xPts : Fin N_e → ℝ) (q₀ Δq : ℝ)
    (u_pred u_ref : ℝ → ℝ → ℝ) :
    paramGridErrorHalf (N_q := N_q) xPts q₀ Δq u_pred u_ref =
      NumericalAnalysis.relativeL2Error
        (fun p : Fin N_e × Fin (N_q - 1) ↦ u_ref (xPts p.1) (midpointParam q₀ Δq p.2.val))
        (fun p : Fin N_e × Fin (N_q - 1) ↦ u_pred (xPts p.1) (midpointParam q₀ Δq p.2.val)) := rfl

/-- Appendix B generalization ratio `μ[u_pred, u_ref] = ε_1 / ε_{1/2}`. -/
@[expose] noncomputable def generalizationMu {N_e N_q : ℕ} (xPts : Fin N_e → ℝ) (qPts : Fin N_q → ℝ)
    (q₀ Δq : ℝ) (u_pred u_ref : ℝ → ℝ → ℝ) : ℝ :=
  paramGridError1 xPts qPts u_pred u_ref /
    paramGridErrorHalf (N_q := N_q) xPts q₀ Δq u_pred u_ref
lemma generalizationMu_def {N_e N_q : ℕ} (xPts : Fin N_e → ℝ) (qPts : Fin N_q → ℝ)
    (q₀ Δq : ℝ) (u_pred u_ref : ℝ → ℝ → ℝ) :
    generalizationMu xPts qPts q₀ Δq u_pred u_ref =
      paramGridError1 xPts qPts u_pred u_ref /
        paramGridErrorHalf (N_q := N_q) xPts q₀ Δq u_pred u_ref := rfl

/-- `generalizationMu` is nonnegative everywhere. -/
theorem generalizationMu_nonneg {N_e N_q : ℕ} (xPts : Fin N_e → ℝ) (qPts : Fin N_q → ℝ)
    (q₀ Δq : ℝ) (u_pred u_ref : ℝ → ℝ → ℝ) :
    0 ≤ generalizationMu xPts qPts q₀ Δq u_pred u_ref :=
  div_nonneg (NumericalAnalysis.relativeL2Error_nonneg _ _)
    (NumericalAnalysis.relativeL2Error_nonneg _ _)

/-- Nonzero-scalar invariance `μ[c • u_pred, c • u_ref] = μ[u_pred, u_ref]` for `c ≠ 0`. -/
theorem generalizationMu_smul {N_e N_q : ℕ} {c : ℝ} (hc : c ≠ 0)
    (xPts : Fin N_e → ℝ) (qPts : Fin N_q → ℝ) (q₀ Δq : ℝ)
    (u_pred u_ref : ℝ → ℝ → ℝ) :
    generalizationMu xPts qPts q₀ Δq (fun x q ↦ c * u_pred x q) (fun x q ↦ c * u_ref x q) =
      generalizationMu xPts qPts q₀ Δq u_pred u_ref := by
  rw [generalizationMu_def, generalizationMu_def, paramGridError1_def, paramGridError1_def,
    paramGridErrorHalf_def, paramGridErrorHalf_def,
    NumericalAnalysis.relativeL2Error_const_mul hc,
    NumericalAnalysis.relativeL2Error_const_mul hc]

/-- Ideal generalization benchmark: when `0 < ε_1` and the midpoint-grid error matches the
training-grid error (`ε_1 = ε_{1/2}`), `generalizationMu = 1`. -/
theorem generalizationMu_eq_one_of_eq {N_e N_q : ℕ} (xPts : Fin N_e → ℝ) (qPts : Fin N_q → ℝ)
    (q₀ Δq : ℝ) (u_pred u_ref : ℝ → ℝ → ℝ)
    (hpos : 0 < paramGridError1 xPts qPts u_pred u_ref)
    (heq : paramGridError1 xPts qPts u_pred u_ref =
      paramGridErrorHalf (N_q := N_q) xPts q₀ Δq u_pred u_ref) :
    generalizationMu xPts qPts q₀ Δq u_pred u_ref = 1 := by
  rw [generalizationMu_def, ← heq, div_self hpos.ne']

/-- When an invertible-window `ParametricSPINN` interpolates exact basis nodal values
`(U m).eval (xPts i) = u_ref (xPts i) (qPts m)` on the training parameter grid, its training error
`paramGridError1` and generalization ratio `generalizationMu` both equal `0`. -/
theorem generalizationMu_eq_zero_of_cardinal_interp {N_e N_q N_x : ℕ}
    (xPts : Fin N_e → ℝ) (qPts : Fin N_q → ℝ) (q₀ Δq Δζ : ℝ)
    (w1 b1 : Fin N_q → ℝ) (hA : IsUnit (alg4ActivationMatrix Δζ w1 b1 qPts))
    (U : Fin N_q → SingleHiddenPINN N_x) (u_ref : ℝ → ℝ → ℝ)
    (hexact : ∀ (i : Fin N_e) (m : Fin N_q), (U m).eval (xPts i) = u_ref (xPts i) (qPts m)) :
    let P := ParametricSPINN.mk U ⟨w1, b1, (alg4ActivationMatrix Δζ w1 b1 qPts)⁻¹, 0, Δζ⟩
    paramGridError1 xPts qPts P.eval u_ref = 0 ∧
      generalizationMu xPts qPts q₀ Δq P.eval u_ref = 0 := by
  intro P
  have hfun : (fun p : Fin N_e × Fin N_q ↦ P.eval (xPts p.1) (qPts p.2)) =
      (fun p : Fin N_e × Fin N_q ↦ u_ref (xPts p.1) (qPts p.2)) := by
    ext ⟨i, m⟩
    rw [parametricSPINN_eval_at_grid_eq Δζ w1 b1 qPts hA U (xPts i) m, hexact i m]
  have herr : paramGridError1 xPts qPts P.eval u_ref = 0 := by
    rw [paramGridError1_def, hfun, NumericalAnalysis.relativeL2Error_self]
  exact ⟨herr, by rw [generalizationMu_def, herr, zero_div]⟩

end AccuracyAndGeneralization

end Papers.arxiv_2412_19235
