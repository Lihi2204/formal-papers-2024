module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob W. Knaup, Panagiotis Tsiotras,
   "Recursively Feasible Stochastic Model Predictive Control for Time-Varying Linear Systems
   Subject to Unbounded Disturbances", arXiv:2410.11107, https://arxiv.org/abs/2410.11107.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11107.Defs
public import Papers.arxiv_2410_11107.GaussianChance
public import PaperLib.LinearAlgebra.Matrix.AlbertSchur

import Mathlib.Analysis.Convex.Combination
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Recursive Feasibility and Terminal Constraint Design

Formalization of Section 3 (`Recursive Feasibility Conditions` and `Terminal Constraint Design`)
of Knaup and Tsiotras (`arXiv:2410.11107`) under standard Lean axioms:

1. Deterministic static-initialization moment rollout `staticMoments` (`eq:initialization`,
   `eq:moment_dynamics`).
2. **Theorem 1 (`thm:sufficient_conditions_recursive_feasibility`)**: single-step shift-and-append
   recursive feasibility `recursive_feasibility_step`, together with inductive recursive feasibility
   `sufficient_conditions_recursive_feasibility_of_terminalInvariance` and
   `sufficient_conditions_recursive_feasibility`.
3. **Lemma 1 (`lem:terminal_covariance`)**: `terminal_covariance_sdp_implies_invariance`, showing
   via Albert's Schur complement criterion (`Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂`,
   `Matrix.PosDef.fromBlocks_diagonal_iff`) and convexity of positive semidefiniteness over the
   parameter hull that `TerminalCovSDPFeasible` yields `Σ_f - nextCov S Σ Lstar ⪰ 0` for all
   `0 ⪯ Σ ⪯ Σ_f` and `S ∈ setup.parameterHull`.
4. **Theorem 2 (`thm:terminal_constraints`), Counterexample & Sharp Repairs**:
   - Greatest-element characterizations of `maxRobustControlInvariantSet` and
     `uniformMaxRobustControlInvariantSet`.
   - Concrete 1D 2-vertex counterexample `terminal_constraints_quantifier_counterexample`
     separating vertex-wise robust control invariance from `UniformTerminalInvariance`.
   - Sharp repairs `terminal_constraints_uniform_invariance` (using
     `uniformMaxRobustControlInvariantSet`) and `terminal_constraints_constant_B_invariance` (using
     `maxRobustControlInvariantSet` when `B^ℓ` is independent of `ℓ`).

## Main declarations

- `staticMoments`: Static-initialization closed-loop mean and covariance rollout.
- `recursive_feasibility_step`,
  `sufficient_conditions_recursive_feasibility_of_terminalInvariance`,
  `sufficient_conditions_recursive_feasibility`: Theorem 1 recursive feasibility results.
- `terminal_covariance_sdp_implies_invariance`: Lemma 1 terminal covariance SDP invariance.
- `isRobustControlInvariant_maxRobustControlInvariantSet`,
  `maxRobustControlInvariantSet_greatest`,
  `isUniformRobustControlInvariant_uniformMaxRobustControlInvariantSet`,
  `uniformMaxRobustControlInvariantSet_greatest`: Maximal robust control invariant set API.
- `terminal_constraints_quantifier_counterexample`: Quantifier-order separation counterexample.
- `terminal_constraints_uniform_invariance`, `terminal_constraints_constant_B_invariance`:
  Theorem 2 sharp repairs.

## Source correspondence

- `main.tex` (Section 3):
  - `eq:initialization`, `eq:moment_dynamics`: `staticMoments`.
  - `thm:sufficient_conditions_recursive_feasibility`: `recursive_feasibility_step`,
    `sufficient_conditions_recursive_feasibility_of_terminalInvariance`,
    `sufficient_conditions_recursive_feasibility`.
  - `lem:terminal_covariance`: `terminal_covariance_sdp_implies_invariance`.
  - `thm:terminal_constraints`: `terminal_constraints_quantifier_counterexample`,
    `terminal_constraints_uniform_invariance`, `terminal_constraints_constant_B_invariance`.

## Formalization Notes

In `thm:terminal_constraints`, vertex-wise robust control invariance (`eq:terminal_set_comp`)
allows the nominal control `v = v(μ, ℓ)` to depend on the vertex index `ℓ`, whereas
`eq:terminal_invariance` (`UniformTerminalInvariance`) requires a single `v` for all vertices when
`B^ℓ` varies with `ℓ` (or when `B` is constant, `TerminalInvariance` suffices for
`recursive_feasibility_step`). See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2410_11107

open scoped Matrix
open MeasureTheory ProbabilityTheory

public section

/-! ### 1. Static-initialization moment rollout and Theorem 1 -/

/-- Deterministic static-initialization moment rollout `(μ_k, Σ_k)` (`eq:initialization`,
`eq:moment_dynamics`), starting at `(μ₀, cov₀)` for `k = 0` and propagating one step via
`nextMean` and `nextCov` using the applied feedback policy `policies k`. -/
def staticMoments {nx nu nw : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (policies : ℕ → AffinePolicy nx nu) (μ₀ : EuclideanSpace ℝ (Fin nx))
    (cov₀ : Matrix (Fin nx) (Fin nx) ℝ) :
    ℕ → EuclideanSpace ℝ (Fin nx) × Matrix (Fin nx) (Fin nx) ℝ
  | 0 => (μ₀, cov₀)
  | k + 1 =>
    let prev := staticMoments seq policies μ₀ cov₀ k
    (nextMean (seq k) prev.1 (policies k).v, nextCov (seq k) prev.2 (policies k).L)

@[simp]
theorem staticMoments_zero {nx nu nw : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (policies : ℕ → AffinePolicy nx nu) (μ₀ : EuclideanSpace ℝ (Fin nx))
    (cov₀ : Matrix (Fin nx) (Fin nx) ℝ) :
    staticMoments seq policies μ₀ cov₀ 0 = (μ₀, cov₀) := by rfl

@[simp]
theorem staticMoments_succ {nx nu nw : ℕ} (seq : ℕ → SystemTuple nx nu nw)
    (policies : ℕ → AffinePolicy nx nu) (μ₀ : EuclideanSpace ℝ (Fin nx))
    (cov₀ : Matrix (Fin nx) (Fin nx) ℝ) (k : ℕ) :
    staticMoments seq policies μ₀ cov₀ (k + 1) =
      let prev := staticMoments seq policies μ₀ cov₀ k
      (nextMean (seq k) prev.1 (policies k).v, nextCov (seq k) prev.2 (policies k).L) := by
  rfl

private def shiftAppendPlan {nx nu H : ℕ}
    (plan : Fin H → AffinePolicy nx nu) (π : AffinePolicy nx nu) :
    Fin H → AffinePolicy nx nu := fun s ↦
  if hs : (s : ℕ) + 1 < H then plan ⟨(s : ℕ) + 1, hs⟩ else π

private theorem shiftAppendPlan_lt {nx nu H : ℕ}
    (plan : Fin H → AffinePolicy nx nu) (π : AffinePolicy nx nu)
    (s : Fin H) (hs : (s : ℕ) + 1 < H) :
    shiftAppendPlan plan π s = plan ⟨(s : ℕ) + 1, hs⟩ := by
  simp [shiftAppendPlan, hs]

private theorem shiftAppendPlan_last {nx nu H : ℕ}
    (plan : Fin H → AffinePolicy nx nu) (π : AffinePolicy nx nu)
    (s : Fin H) (hs : ¬ (s : ℕ) + 1 < H) :
    shiftAppendPlan plan π s = π := by
  simp [shiftAppendPlan, hs]

private theorem predMean_shiftAppendPlan {nx nu nw H : ℕ} (hH : 1 ≤ H)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ) (μₖ : EuclideanSpace ℝ (Fin nx))
    (plan : Fin H → AffinePolicy nx nu) (π : AffinePolicy nx nu) :
    let _hne : NeZero H := ⟨by omega⟩
    ∀ s : Fin H,
      predMean seq (k + 1) (nextMean (seq k) μₖ (plan 0).v)
          (shiftAppendPlan plan π) s.castSucc =
        predMean seq k μₖ plan s.succ := by
  let _hne : NeZero H := ⟨by omega⟩
  intro _hne s
  have hrec : ∀ n : ℕ, ∀ hn : n < H,
      predMean seq (k + 1) (nextMean (seq k) μₖ (plan 0).v)
          (shiftAppendPlan plan π) ⟨n, by omega⟩ =
        predMean seq k μₖ plan ⟨n + 1, by omega⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : (⟨0, by omega⟩ : Fin (H + 1)) = 0 := rfl
      have h1 : (⟨0 + 1, by omega⟩ : Fin (H + 1)) = (0 : Fin H).succ := rfl
      rw [h0, predMean_zero, h1, predMean_succ, Fin.castSucc_zero, predMean_zero]
      simp
    | succ m ih =>
      intro hm
      have hm_lt : m < H := by omega
      let i : Fin H := ⟨m, hm_lt⟩
      let i' : Fin H := ⟨m + 1, hm⟩
      have his : (⟨m + 1, by omega⟩ : Fin (H + 1)) = i.succ := rfl
      have hic : i.castSucc = (⟨m, by omega⟩ : Fin (H + 1)) := rfl
      have hi'_succ : (⟨m + 1 + 1, by omega⟩ : Fin (H + 1)) = i'.succ := rfl
      have hi'_cast : (⟨m + 1, by omega⟩ : Fin (H + 1)) = i'.castSucc := rfl
      have hshift : shiftAppendPlan plan π i = plan i' := shiftAppendPlan_lt plan π i hm
      have hidx : (k + 1) + (i : ℕ) = k + (i' : ℕ) := by simp [i, i']; omega
      rw [his, predMean_succ, hic, ih hm_lt, hi'_cast, hshift, hidx, hi'_succ, predMean_succ]
  exact hrec s.val s.isLt

private theorem predCov_shiftAppendPlan {nx nu nw H : ℕ} (hH : 1 ≤ H)
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ) (covₖ : Matrix (Fin nx) (Fin nx) ℝ)
    (plan : Fin H → AffinePolicy nx nu) (π : AffinePolicy nx nu) :
    let _hne : NeZero H := ⟨by omega⟩
    ∀ s : Fin H,
      predCov seq (k + 1) (nextCov (seq k) covₖ (plan 0).L)
          (shiftAppendPlan plan π) s.castSucc =
        predCov seq k covₖ plan s.succ := by
  let _hne : NeZero H := ⟨by omega⟩
  intro _hne s
  have hrec : ∀ n : ℕ, ∀ hn : n < H,
      predCov seq (k + 1) (nextCov (seq k) covₖ (plan 0).L)
          (shiftAppendPlan plan π) ⟨n, by omega⟩ =
        predCov seq k covₖ plan ⟨n + 1, by omega⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : (⟨0, by omega⟩ : Fin (H + 1)) = 0 := rfl
      have h1 : (⟨0 + 1, by omega⟩ : Fin (H + 1)) = (0 : Fin H).succ := rfl
      rw [h0, predCov_zero, h1, predCov_succ, Fin.castSucc_zero, predCov_zero]
      simp
    | succ m ih =>
      intro hm
      have hm_lt : m < H := by omega
      let i : Fin H := ⟨m, hm_lt⟩
      let i' : Fin H := ⟨m + 1, hm⟩
      have his : (⟨m + 1, by omega⟩ : Fin (H + 1)) = i.succ := rfl
      have hic : i.castSucc = (⟨m, by omega⟩ : Fin (H + 1)) := rfl
      have hi'_succ : (⟨m + 1 + 1, by omega⟩ : Fin (H + 1)) = i'.succ := rfl
      have hi'_cast : (⟨m + 1, by omega⟩ : Fin (H + 1)) = i'.castSucc := rfl
      have hshift : shiftAppendPlan plan π i = plan i' := shiftAppendPlan_lt plan π i hm
      have hidx : (k + 1) + (i : ℕ) = k + (i' : ℕ) := by simp [i, i']; omega
      rw [his, predCov_succ, hic, ih hm_lt, hi'_cast, hshift, hidx, hi'_succ, predCov_succ]
  exact hrec s.val s.isLt

private theorem predCov_posSemidef {nx nu nw H : ℕ}
    (seq : ℕ → SystemTuple nx nu nw) (k : ℕ)
    {cov₀ : Matrix (Fin nx) (Fin nx) ℝ} (hcov₀ : cov₀.PosSemidef)
    (plan : Fin H → AffinePolicy nx nu) (s : Fin (H + 1)) :
    (predCov seq k cov₀ plan s).PosSemidef := by
  induction s using Fin.induction with
  | zero =>
    rw [predCov_zero]
    exact hcov₀
  | succ i ih =>
    rw [predCov_succ]
    exact nextCov_posSemidef ih (seq (k + i)) (plan i).L

/-- **Theorem 1 (one-step induction, `thm:sufficient_conditions_recursive_feasibility`)**:
if `TerminalInvariance setup Xf covf` holds, `seq (k + setup.horizon) ∈ setup.parameterHull`,
`covₖ.PosSemidef`, and `IsFeasiblePlan setup Xf covf seq k μₖ covₖ plan`, then Problem `(1)`
remains feasible at step `k + 1` from the rolled-out moments `(nextMean (seq k) μₖ (plan 0).v,
nextCov (seq k) covₖ (plan 0).L)`. -/
theorem recursive_feasibility_step {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    {Xf : Set (EuclideanSpace ℝ (Fin nx))} {covf : Matrix (Fin nx) (Fin nx) ℝ}
    (hterm : TerminalInvariance setup Xf covf)
    {seq : ℕ → SystemTuple nx nu nw} {k : ℕ}
    (hseq : seq (k + setup.horizon) ∈ setup.parameterHull)
    {μₖ : EuclideanSpace ℝ (Fin nx)} {covₖ : Matrix (Fin nx) (Fin nx) ℝ}
    (hcov : covₖ.PosSemidef)
    {plan : Fin setup.horizon → AffinePolicy nx nu}
    (hplan : IsFeasiblePlan setup Xf covf seq k μₖ covₖ plan) :
    let _hne : NeZero setup.horizon := ⟨by have := setup.horizon_pos; omega⟩
    IsSMPCFeasible setup Xf covf seq (k + 1)
      (nextMean (seq k) μₖ (plan 0).v) (nextCov (seq k) covₖ (plan 0).L) := by
  let _hne : NeZero setup.horizon := ⟨by have := setup.horizon_pos; omega⟩
  rw [isFeasiblePlan_iff] at hplan
  rcases hplan with ⟨hstate, hctrl, hmean_last, hcov_last⟩
  have hcov_last_psd :
      (predCov seq k covₖ plan (Fin.last setup.horizon)).PosSemidef :=
    predCov_posSemidef seq k hcov plan (Fin.last setup.horizon)
  rw [terminalInvariance_iff] at hterm
  obtain ⟨π, hπ_state, hπ_ctrl, hπ_mean, hπ_cov⟩ :=
    hterm (predMean seq k μₖ plan (Fin.last setup.horizon)) hmean_last
      (predCov seq k covₖ plan (Fin.last setup.horizon)) hcov_last_psd hcov_last
      (seq (k + setup.horizon)) hseq
  have hH : 1 ≤ setup.horizon := setup.horizon_pos
  let shifted := shiftAppendPlan plan π
  have hmean_eq := predMean_shiftAppendPlan hH seq k μₖ plan π
  have hcov_eq := predCov_shiftAppendPlan hH seq k covₖ plan π
  let sLast : Fin setup.horizon := ⟨setup.horizon - 1, by omega⟩
  have hsLast_not_lt : ¬ (sLast : ℕ) + 1 < setup.horizon := by
    simp [sLast]
    omega
  have hsLast_succ : sLast.succ = Fin.last setup.horizon := by
    ext
    simp [sLast]
    omega
  have hshifted_last : shifted sLast = π :=
    shiftAppendPlan_last plan π sLast hsLast_not_lt
  rw [isSMPCFeasible_iff]
  refine ⟨shifted, ?_⟩
  rw [isFeasiblePlan_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s i
    rw [hmean_eq s, hcov_eq s]
    by_cases hs : (s : ℕ) + 1 < setup.horizon
    · let s' : Fin setup.horizon := ⟨(s : ℕ) + 1, hs⟩
      have hss : s.succ = s'.castSucc := by
        ext
        simp [s']
      rw [hss]
      exact hstate s' i
    · have hse : s = sLast := by
        ext
        simp [sLast]
        omega
      rw [hse, hsLast_succ]
      exact hπ_state i
  · intro s j
    rw [hcov_eq s]
    by_cases hs : (s : ℕ) + 1 < setup.horizon
    · let s' : Fin setup.horizon := ⟨(s : ℕ) + 1, hs⟩
      have hss : s.succ = s'.castSucc := by
        ext
        simp [s']
      have hsh : shifted s = plan s' := shiftAppendPlan_lt plan π s hs
      rw [hsh, hss]
      exact hctrl s' j
    · have hse : s = sLast := by
        ext
        simp [sLast]
        omega
      rw [hse, hshifted_last, hsLast_succ]
      exact hπ_ctrl j
  · have hlast_eq : Fin.last setup.horizon = sLast.succ := hsLast_succ.symm
    rw [hlast_eq, predMean_succ]
    have hmean_sLast := hmean_eq sLast
    rw [hsLast_succ] at hmean_sLast
    rw [hmean_sLast, hshifted_last]
    have hk_eq : (k + 1) + (sLast : ℕ) = k + setup.horizon := by
      simp [sLast]
      omega
    rw [hk_eq]
    exact hπ_mean
  · have hlast_eq : Fin.last setup.horizon = sLast.succ := hsLast_succ.symm
    rw [hlast_eq, predCov_succ]
    have hcov_sLast := hcov_eq sLast
    rw [hsLast_succ] at hcov_sLast
    rw [hcov_sLast, hshifted_last]
    have hk_eq : (k + 1) + (sLast : ℕ) = k + setup.horizon := by
      simp [sLast]
      omega
    rw [hk_eq]
    exact hπ_cov

/-- **Theorem 1 (`thm:sufficient_conditions_recursive_feasibility`, under `TerminalInvariance`)**:
if `TerminalInvariance setup Xf covf` holds, all `seq k` lie in `setup.parameterHull`, `cov₀ ⪰ 0`,
and `IsSMPCFeasible setup Xf covf seq 0 μ₀ cov₀`, then along any sequence of feasible
receding-horizon plans `plans` (whose first step `plans k 0` defines the closed-loop moment
rollout `staticMoments`), Problem `(1)` remains feasible at every step `k : ℕ`. -/
theorem sufficient_conditions_recursive_feasibility_of_terminalInvariance
    {nx nu nw Np Nx Nu : ℕ} (setup : SMPCSetup nx nu nw Np Nx Nu)
    {Xf : Set (EuclideanSpace ℝ (Fin nx))} {covf : Matrix (Fin nx) (Fin nx) ℝ}
    (hterm : TerminalInvariance setup Xf covf)
    {seq : ℕ → SystemTuple nx nu nw} (hseq : ∀ k, seq k ∈ setup.parameterHull)
    {μ₀ : EuclideanSpace ℝ (Fin nx)} {cov₀ : Matrix (Fin nx) (Fin nx) ℝ}
    (hcov₀ : cov₀.PosSemidef)
    (hinit : IsSMPCFeasible setup Xf covf seq 0 μ₀ cov₀)
    (plans : ℕ → Fin setup.horizon → AffinePolicy nx nu)
    (hplans :
      let _hne : NeZero setup.horizon := ⟨by have := setup.horizon_pos; omega⟩
      ∀ k,
        let m := staticMoments seq (fun t ↦ plans t 0) μ₀ cov₀ k
        IsSMPCFeasible setup Xf covf seq k m.1 m.2 →
          IsFeasiblePlan setup Xf covf seq k m.1 m.2 (plans k)) :
    let _hne : NeZero setup.horizon := ⟨by have := setup.horizon_pos; omega⟩
    ∀ k : ℕ,
      let m := staticMoments seq (fun t ↦ plans t 0) μ₀ cov₀ k
      IsSMPCFeasible setup Xf covf seq k m.1 m.2 ∧ m.2.PosSemidef := by
  let _hne : NeZero setup.horizon := ⟨by have := setup.horizon_pos; omega⟩
  intro _hne k
  induction k with
  | zero =>
    rw [staticMoments_zero]
    exact ⟨hinit, hcov₀⟩
  | succ k ih =>
    rw [staticMoments_succ]
    have hfeas_k : IsFeasiblePlan setup Xf covf seq k
        (staticMoments seq (fun t ↦ plans t 0) μ₀ cov₀ k).1
        (staticMoments seq (fun t ↦ plans t 0) μ₀ cov₀ k).2 (plans k) :=
      hplans k ih.1
    refine ⟨recursive_feasibility_step setup hterm (hseq (k + setup.horizon)) ih.2 hfeas_k,
      nextCov_posSemidef ih.2 (seq k) (plans k 0).L⟩

private theorem terminalInvariance_of_uniformTerminalInvariance
    {nx nu nw Np Nx Nu : ℕ} (setup : SMPCSetup nx nu nw Np Nx Nu)
    {Xf : Set (EuclideanSpace ℝ (Fin nx))} {covf : Matrix (Fin nx) (Fin nx) ℝ}
    (hunif : UniformTerminalInvariance setup Xf covf) :
    TerminalInvariance setup Xf covf := by
  rw [uniformTerminalInvariance_iff] at hunif
  rw [terminalInvariance_iff]
  intro μ hμ cov hcov hdiff S hS
  obtain ⟨π, hstate, hctrl, hinv⟩ := hunif μ hμ cov hcov hdiff
  exact ⟨π, hstate, hctrl, (hinv S hS).1, (hinv S hS).2⟩

/-- **Theorem 1 (`thm:sufficient_conditions_recursive_feasibility`, under
`UniformTerminalInvariance`)**: recursive feasibility of Problem `(1)` along closed-loop static
moment rollouts whenever `UniformTerminalInvariance setup Xf covf` holds. -/
theorem sufficient_conditions_recursive_feasibility
    {nx nu nw Np Nx Nu : ℕ} (setup : SMPCSetup nx nu nw Np Nx Nu)
    {Xf : Set (EuclideanSpace ℝ (Fin nx))} {covf : Matrix (Fin nx) (Fin nx) ℝ}
    (hterm : UniformTerminalInvariance setup Xf covf)
    {seq : ℕ → SystemTuple nx nu nw} (hseq : ∀ k, seq k ∈ setup.parameterHull)
    {μ₀ : EuclideanSpace ℝ (Fin nx)} {cov₀ : Matrix (Fin nx) (Fin nx) ℝ}
    (hcov₀ : cov₀.PosSemidef)
    (hinit : IsSMPCFeasible setup Xf covf seq 0 μ₀ cov₀)
    (plans : ℕ → Fin setup.horizon → AffinePolicy nx nu)
    (hplans :
      let _hne : NeZero setup.horizon := ⟨by have := setup.horizon_pos; omega⟩
      ∀ k,
        let m := staticMoments seq (fun t ↦ plans t 0) μ₀ cov₀ k
        IsSMPCFeasible setup Xf covf seq k m.1 m.2 →
          IsFeasiblePlan setup Xf covf seq k m.1 m.2 (plans k)) :
    let _hne : NeZero setup.horizon := ⟨by have := setup.horizon_pos; omega⟩
    ∀ k : ℕ,
      let m := staticMoments seq (fun t ↦ plans t 0) μ₀ cov₀ k
      IsSMPCFeasible setup Xf covf seq k m.1 m.2 ∧ m.2.PosSemidef :=
  sufficient_conditions_recursive_feasibility_of_terminalInvariance setup
    (terminalInvariance_of_uniformTerminalInvariance setup hterm) hseq hcov₀ hinit plans hplans

/-! ### 2. Lemma 1: Terminal covariance SDP implies covariance invariance -/

private def block12 {nx nw : ℕ} (K : Matrix (Fin nx) (Fin nx) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) : Matrix (Fin nx) (Fin nx ⊕ Fin nw) ℝ :=
  fun i ↦ Sum.elim (K i) (D i)

private lemma block12_inl {nx nw : ℕ} (K : Matrix (Fin nx) (Fin nx) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (i j : Fin nx) :
    block12 K D i (Sum.inl j) = K i j := rfl

private lemma block12_inr {nx nw : ℕ} (K : Matrix (Fin nx) (Fin nx) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) (i : Fin nx) (j : Fin nw) :
    block12 K D i (Sum.inr j) = D i j := rfl

private lemma block12_mul_diag_mul_conjTranspose {nx nw : ℕ}
    (K : Matrix (Fin nx) (Fin nx) ℝ) (D : Matrix (Fin nx) (Fin nw) ℝ)
    (covf : Matrix (Fin nx) (Fin nx) ℝ) :
    block12 K D *
      Matrix.fromBlocks covf (0 : Matrix (Fin nx) (Fin nw) ℝ) 0 (1 : Matrix (Fin nw) (Fin nw) ℝ) *
      (block12 K D)ᴴ =
    K * covf * Kᵀ + D * Dᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, star_trivial,
    Fintype.sum_sum_type, block12_inl, block12_inr, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.one_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  have h1 :
      ∑ x : Fin nx, (∑ y : Fin nx, K i y * covf y x) * K j x = (K * covf * Kᵀ) i j := by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  have h2 :
      ∑ x : Fin nw, (∑ y : Fin nw, D i y * (if y = x then (1 : ℝ) else 0)) * D j x =
        (D * Dᵀ) i j := by
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  change (∑ x : Fin nx, (∑ y : Fin nx, K i y * covf y x) * K j x) +
      (∑ x : Fin nw, (∑ y : Fin nw, D i y * (if y = x then (1 : ℝ) else 0)) * D j x) =
    (K * covf * Kᵀ) i j + (D * Dᵀ) i j
  rw [h1, h2]

private lemma posSemidef_fromBlocks_lmi_of_sdp {nx nu nw : ℕ}
    {covf : Matrix (Fin nx) (Fin nx) ℝ} (hcovf : covf.PosDef)
    {Z : Matrix (Fin nu) (Fin nx) ℝ} (S : SystemTuple nx nu nw)
    (hlmi : (Matrix.fromBlocks
      (covf - S.2.2.1 * S.2.2.1ᵀ)
      (S.1 * covf + S.2.1 * Z)
      (covf * S.1ᵀ + Zᵀ * S.2.1ᵀ)
      covf).PosSemidef) :
    let Lstar := Z * covf⁻¹
    let K := S.1 + S.2.1 * Lstar
    (Matrix.fromBlocks
      covf
      (block12 K S.2.2.1)
      (block12 K S.2.2.1)ᴴ
      (Matrix.fromBlocks covf⁻¹ 0 0 (1 : Matrix (Fin nw) (Fin nw) ℝ))).PosSemidef := by
  intro Lstar K
  have hcovf_symm : covf.IsSymm := hcovf.isHermitian
  have hcovf_inv_pd : covf⁻¹.PosDef := hcovf.inv
  have hdet : IsUnit covf.det := (Matrix.isUnit_iff_isUnit_det covf).mp hcovf.isUnit
  have hK_covf : K * covf = S.1 * covf + S.2.1 * Z := by
    dsimp only [K, Lstar]
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul covf hdet,
      Matrix.mul_one]
  have hK_covf_conj : (K * covf)ᴴ = covf * S.1ᵀ + Zᵀ * S.2.1ᵀ := by
    rw [hK_covf]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add, Matrix.transpose_mul,
      hcovf_symm.eq]
  have hcovf_K_conj : (covf * S.1ᵀ + Zᵀ * S.2.1ᵀ) = (S.1 * covf + S.2.1 * Z)ᴴ := by
    rw [← hK_covf_conj, hK_covf]
  rw [hcovf_K_conj, Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ _ _ hcovf] at hlmi
  have hschur_eq :
      covf - S.2.2.1 * S.2.2.1ᵀ -
          (S.1 * covf + S.2.1 * Z) * covf⁻¹ * (S.1 * covf + S.2.1 * Z)ᴴ =
        covf - S.2.2.1 * S.2.2.1ᵀ - K * covf * Kᵀ := by
    rw [← hK_covf]
    have hmul : (K * covf) * covf⁻¹ * (K * covf)ᴴ = K * covf * Kᵀ := by
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hcovf_symm.eq]
      rw [← Matrix.mul_assoc (K * covf * covf⁻¹), Matrix.mul_assoc K covf covf⁻¹,
        Matrix.mul_nonsing_inv covf hdet, Matrix.mul_one]
    rw [hmul]
  rw [hschur_eq] at hlmi
  have hdiag_pd :
      (Matrix.fromBlocks covf⁻¹ (0 : Matrix (Fin nx) (Fin nw) ℝ) 0
        (1 : Matrix (Fin nw) (Fin nw) ℝ)).PosDef :=
    Matrix.PosDef.fromBlocks_diagonal_iff.mpr ⟨hcovf_inv_pd, Matrix.PosDef.one⟩
  rw [Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ _ _ hdiag_pd]
  have hinv_diag :
      (Matrix.fromBlocks covf⁻¹ (0 : Matrix (Fin nx) (Fin nw) ℝ) 0
        (1 : Matrix (Fin nw) (Fin nw) ℝ))⁻¹ =
      Matrix.fromBlocks covf (0 : Matrix (Fin nx) (Fin nw) ℝ) 0
        (1 : Matrix (Fin nw) (Fin nw) ℝ) := by
    rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _
      (by simp [hcovf_inv_pd.isUnit, isUnit_one])]
    simp [Matrix.nonsing_inv_nonsing_inv covf hdet]
  rw [hinv_diag, block12_mul_diag_mul_conjTranspose]
  have hsub : covf - (K * covf * Kᵀ + S.2.2.1 * S.2.2.1ᵀ) =
      covf - S.2.2.1 * S.2.2.1ᵀ - K * covf * Kᵀ := by
    abel
  rw [hsub]
  exact hlmi

private lemma block12_add {nx nw : ℕ} (K₁ K₂ : Matrix (Fin nx) (Fin nx) ℝ)
    (D₁ D₂ : Matrix (Fin nx) (Fin nw) ℝ) :
    block12 (K₁ + K₂) (D₁ + D₂) = block12 K₁ D₁ + block12 K₂ D₂ := by
  ext i (j | j) <;> rfl

private lemma block12_smul {nx nw : ℕ} (a : ℝ) (K : Matrix (Fin nx) (Fin nx) ℝ)
    (D : Matrix (Fin nx) (Fin nw) ℝ) :
    block12 (a • K) (a • D) = a • block12 K D := by
  ext i (j | j) <;> rfl

private lemma fromBlocks_lmi_convex_mem_hull {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    {covf : Matrix (Fin nx) (Fin nx) ℝ} (hcovf : covf.PosDef)
    {Z : Matrix (Fin nu) (Fin nx) ℝ}
    (hsdp : TerminalCovSDPFeasible vertices covf Z)
    {S : SystemTuple nx nu nw} (hS : S ∈ convexHull ℝ (Set.range vertices)) :
    let Lstar := Z * covf⁻¹
    let K := S.1 + S.2.1 * Lstar
    (Matrix.fromBlocks
      covf
      (block12 K S.2.2.1)
      (block12 K S.2.2.1)ᴴ
      (Matrix.fromBlocks covf⁻¹ 0 0 (1 : Matrix (Fin nw) (Fin nw) ℝ))).PosSemidef := by
  intro Lstar
  let Ddiag := Matrix.fromBlocks covf⁻¹ (0 : Matrix (Fin nx) (Fin nw) ℝ) 0
    (1 : Matrix (Fin nw) (Fin nw) ℝ)
  have hM_conv : Convex ℝ {T : SystemTuple nx nu nw |
      (Matrix.fromBlocks covf (block12 (T.1 + T.2.1 * Lstar) T.2.2.1)
        (block12 (T.1 + T.2.1 * Lstar) T.2.2.1)ᴴ Ddiag).PosSemidef} := by
    intro T₁ hT₁ T₂ hT₂ a b ha hb hab
    have hblk :
        block12 ((a • T₁ + b • T₂).1 + (a • T₁ + b • T₂).2.1 * Lstar) (a • T₁ + b • T₂).2.2.1 =
          a • block12 (T₁.1 + T₁.2.1 * Lstar) T₁.2.2.1 +
            b • block12 (T₂.1 + T₂.2.1 * Lstar) T₂.2.2.1 := by
      have hK : (a • T₁ + b • T₂).1 + (a • T₁ + b • T₂).2.1 * Lstar =
          a • (T₁.1 + T₁.2.1 * Lstar) + b • (T₂.1 + T₂.2.1 * Lstar) := by
        simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Matrix.add_mul,
          Matrix.smul_mul, smul_add]
        abel
      have hD : (a • T₁ + b • T₂).2.2.1 = a • T₁.2.2.1 + b • T₂.2.2.1 := rfl
      rw [hK, hD, block12_add, block12_smul, block12_smul]
    have hcovf_comb : a • covf + b • covf = covf := by rw [← add_smul, hab, one_smul]
    have hDdiag_comb : a • Ddiag + b • Ddiag = Ddiag := by rw [← add_smul, hab, one_smul]
    have hM_comb :
        Matrix.fromBlocks covf
          (block12 ((a • T₁ + b • T₂).1 + (a • T₁ + b • T₂).2.1 * Lstar)
            (a • T₁ + b • T₂).2.2.1)
          (block12 ((a • T₁ + b • T₂).1 + (a • T₁ + b • T₂).2.1 * Lstar)
            (a • T₁ + b • T₂).2.2.1)ᴴ Ddiag =
          a • Matrix.fromBlocks covf (block12 (T₁.1 + T₁.2.1 * Lstar) T₁.2.2.1)
            (block12 (T₁.1 + T₁.2.1 * Lstar) T₁.2.2.1)ᴴ Ddiag +
          b • Matrix.fromBlocks covf (block12 (T₂.1 + T₂.2.1 * Lstar) T₂.2.2.1)
            (block12 (T₂.1 + T₂.2.1 * Lstar) T₂.2.2.1)ᴴ Ddiag := by
      rw [hblk, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, star_trivial, star_trivial]
      symm
      rw [Matrix.fromBlocks_smul, Matrix.fromBlocks_smul b, Matrix.fromBlocks_add, hcovf_comb,
        hDdiag_comb]
    change (Matrix.fromBlocks covf _ _ Ddiag).PosSemidef
    rw [hM_comb]
    exact (hT₁.smul ha).add (hT₂.smul hb)
  refine convexHull_min (fun T hT ↦ ?_) hM_conv hS
  obtain ⟨l, rfl⟩ := hT
  exact posSemidef_fromBlocks_lmi_of_sdp hcovf (vertices l)
    (((terminalCovSDPFeasible_iff vertices covf Z).mp hsdp).2 l)

/-- **Lemma 1 (`lem:terminal_covariance`)**: if `(covf, Z)` satisfies the terminal covariance SDP
vertex LMIs (`TerminalCovSDPFeasible setup.vertices covf Z`), let `Lstar := Z * covf⁻¹`. Then for
every parameter tuple `S ∈ setup.parameterHull` and every covariance `0 ⪯ cov ⪯ covf`, the
propagated covariance satisfies `covf - nextCov S cov Lstar ⪰ 0`. -/
theorem terminal_covariance_sdp_implies_invariance {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    {covf : Matrix (Fin nx) (Fin nx) ℝ} {Z : Matrix (Fin nu) (Fin nx) ℝ}
    (hsdp : TerminalCovSDPFeasible setup.vertices covf Z)
    {S : SystemTuple nx nu nw} (hS : S ∈ setup.parameterHull)
    {cov : Matrix (Fin nx) (Fin nx) ℝ} (_hcov : cov.PosSemidef)
    (hdiff : (covf - cov).PosSemidef) :
    let Lstar := Z * covf⁻¹
    (covf - nextCov S cov Lstar).PosSemidef := by
  intro Lstar
  have hcovf : covf.PosDef := ((terminalCovSDPFeasible_iff setup.vertices covf Z).mp hsdp).1
  have hcovf_inv_pd : covf⁻¹.PosDef := hcovf.inv
  have hdet : IsUnit covf.det := (Matrix.isUnit_iff_isUnit_det covf).mp hcovf.isUnit
  rw [SMPCSetup.parameterHull_def] at hS
  have h3 := fromBlocks_lmi_convex_mem_hull setup.vertices hcovf hsdp hS
  dsimp only at h3
  set K := S.1 + S.2.1 * Lstar
  have hdiag_pd :
      (Matrix.fromBlocks covf⁻¹ (0 : Matrix (Fin nx) (Fin nw) ℝ) 0
        (1 : Matrix (Fin nw) (Fin nw) ℝ)).PosDef :=
    Matrix.PosDef.fromBlocks_diagonal_iff.mpr ⟨hcovf_inv_pd, Matrix.PosDef.one⟩
  rw [Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ _ _ hdiag_pd] at h3
  have hinv_diag :
      (Matrix.fromBlocks covf⁻¹ (0 : Matrix (Fin nx) (Fin nw) ℝ) 0
        (1 : Matrix (Fin nw) (Fin nw) ℝ))⁻¹ =
      Matrix.fromBlocks covf (0 : Matrix (Fin nx) (Fin nw) ℝ) 0
        (1 : Matrix (Fin nw) (Fin nw) ℝ) := by
    rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _
      (by simp [hcovf_inv_pd.isUnit, isUnit_one])]
    simp [Matrix.nonsing_inv_nonsing_inv covf hdet]
  rw [hinv_diag, block12_mul_diag_mul_conjTranspose] at h3
  have hmono : (K * (covf - cov) * Kᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hdiff.mul_mul_conjTranspose_same K
  have hadd := h3.add hmono
  have hEq :
      covf - (K * covf * Kᵀ + S.2.2.1 * S.2.2.1ᵀ) + K * (covf - cov) * Kᵀ =
        covf - nextCov S cov Lstar := by
    rw [nextCov_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, K]
    abel
  rw [hEq] at hadd
  exact hadd

/-! ### 3. Maximal robust control invariant sets and convexity -/

/-- The union `maxRobustControlInvariantSet vertices Xsafe Usafe` is itself vertex-wise robust
control invariant. -/
theorem isRobustControlInvariant_maxRobustControlInvariantSet {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu))) :
    IsRobustControlInvariant vertices Xsafe Usafe
      (maxRobustControlInvariantSet vertices Xsafe Usafe) := by
  rw [isRobustControlInvariant_iff, maxRobustControlInvariantSet_def]
  refine ⟨?_, ?_⟩
  · rintro μ ⟨X, hX, hμX⟩
    exact ((isRobustControlInvariant_iff vertices Xsafe Usafe X).mp hX).1 hμX
  · rintro μ ⟨X, hX, hμX⟩ l
    obtain ⟨v, hvU, hvX⟩ :=
      ((isRobustControlInvariant_iff vertices Xsafe Usafe X).mp hX).2 μ hμX l
    exact ⟨v, hvU, Set.mem_sUnion_of_mem hvX hX⟩

/-- `maxRobustControlInvariantSet` contains every vertex-wise robust control invariant subset
of `Xsafe`. -/
theorem maxRobustControlInvariantSet_greatest {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu)))
    {X : Set (EuclideanSpace ℝ (Fin nx))}
    (hX : IsRobustControlInvariant vertices Xsafe Usafe X) :
    X ⊆ maxRobustControlInvariantSet vertices Xsafe Usafe := by
  rw [maxRobustControlInvariantSet_def]
  exact Set.subset_sUnion_of_mem hX

/-- The union `uniformMaxRobustControlInvariantSet vertices Xsafe Usafe` is itself uniform-input
robust control invariant. -/
theorem isUniformRobustControlInvariant_uniformMaxRobustControlInvariantSet {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu))) :
    IsUniformRobustControlInvariant vertices Xsafe Usafe
      (uniformMaxRobustControlInvariantSet vertices Xsafe Usafe) := by
  rw [isUniformRobustControlInvariant_iff, uniformMaxRobustControlInvariantSet_def]
  refine ⟨?_, ?_⟩
  · rintro μ ⟨X, hX, hμX⟩
    exact ((isUniformRobustControlInvariant_iff vertices Xsafe Usafe X).mp hX).1 hμX
  · rintro μ ⟨X, hX, hμX⟩
    obtain ⟨v, hvU, hvX⟩ :=
      ((isUniformRobustControlInvariant_iff vertices Xsafe Usafe X).mp hX).2 μ hμX
    exact ⟨v, hvU, fun l ↦ Set.mem_sUnion_of_mem (hvX l) hX⟩

/-- `uniformMaxRobustControlInvariantSet` contains every uniform-input robust control invariant
subset of `Xsafe`. -/
theorem uniformMaxRobustControlInvariantSet_greatest {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    (Xsafe : Set (EuclideanSpace ℝ (Fin nx)))
    (Usafe : Set (EuclideanSpace ℝ (Fin nu)))
    {X : Set (EuclideanSpace ℝ (Fin nx))}
    (hX : IsUniformRobustControlInvariant vertices Xsafe Usafe X) :
    X ⊆ uniformMaxRobustControlInvariantSet vertices Xsafe Usafe := by
  rw [uniformMaxRobustControlInvariantSet_def]
  exact Set.subset_sUnion_of_mem hX

private lemma convex_halfspaceSet {n N : ℕ} (α : Fin N → EuclideanSpace ℝ (Fin n))
    (β : Fin N → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, (α i).ofLp ⬝ᵥ x.ofLp ≤ β i} := by
  intro x hx y hy a b ha hb hab i
  have hxy : (α i).ofLp ⬝ᵥ (a • x + b • y).ofLp =
      a * ((α i).ofLp ⬝ᵥ x.ofLp) + b * ((α i).ofLp ⬝ᵥ y.ofLp) := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hxy]
  have hx' : a * ((α i).ofLp ⬝ᵥ x.ofLp) ≤ a * β i := mul_le_mul_of_nonneg_left (hx i) ha
  have hy' : b * ((α i).ofLp ⬝ᵥ y.ofLp) ≤ b * β i := mul_le_mul_of_nonneg_left (hy i) hb
  calc
    a * ((α i).ofLp ⬝ᵥ x.ofLp) + b * ((α i).ofLp ⬝ᵥ y.ofLp) ≤ a * β i + b * β i :=
      add_le_add hx' hy'
    _ = (a + b) * β i := by ring
    _ = β i := by rw [hab, one_mul]

private lemma nextMean_convex_state {nx nu nw : ℕ} (S : SystemTuple nx nu nw)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin nx)) (v₁ v₂ : EuclideanSpace ℝ (Fin nu))
    {a b : ℝ} (hab : a + b = 1) :
    nextMean S (a • μ₁ + b • μ₂) (a • v₁ + b • v₂) =
      a • nextMean S μ₁ v₁ + b • nextMean S μ₂ v₂ := by
  ext i
  rw [nextMean_def, nextMean_def, nextMean_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, ofLp_toEucl, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec_add, Matrix.mulVec_smul]
  have h1 : a + b = 1 := hab
  linear_combination -(S.2.2.2.ofLp i) * h1

private lemma nextMean_hull_mem_of_uniform {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    {X : Set (EuclideanSpace ℝ (Fin nx))} (hXconv : Convex ℝ X)
    {μ : EuclideanSpace ℝ (Fin nx)} {v : EuclideanSpace ℝ (Fin nu)}
    (hvert : ∀ l : Fin Np, nextMean (vertices l) μ v ∈ X)
    {S : SystemTuple nx nu nw} (hS : S ∈ convexHull ℝ (Set.range vertices)) :
    nextMean S μ v ∈ X := by
  have hconv : Convex ℝ {T : SystemTuple nx nu nw | nextMean T μ v ∈ X} := by
    intro T₁ hT₁ T₂ hT₂ a b ha hb hab
    have hmean : nextMean (a • T₁ + b • T₂) μ v =
        a • nextMean T₁ μ v + b • nextMean T₂ μ v := by
      ext i
      rw [nextMean_def, nextMean_def, nextMean_def]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, ofLp_toEucl, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        Matrix.add_mulVec, Matrix.smul_mulVec]
      ring
    change nextMean (a • T₁ + b • T₂) μ v ∈ X
    rw [hmean]
    exact hXconv hT₁ hT₂ ha hb hab
  refine convexHull_min (fun T hT ↦ ?_) hconv hS
  obtain ⟨l, rfl⟩ := hT
  exact hvert l

private lemma convex_maxRobustControlInvariantSet {nx nu nw Np : ℕ}
    (vertices : Fin Np → SystemTuple nx nu nw)
    {Xsafe : Set (EuclideanSpace ℝ (Fin nx))} (hXsafe : Convex ℝ Xsafe)
    {Usafe : Set (EuclideanSpace ℝ (Fin nu))} (hUsafe : Convex ℝ Usafe) :
    Convex ℝ (maxRobustControlInvariantSet vertices Xsafe Usafe) := by
  let Xf := maxRobustControlInvariantSet vertices Xsafe Usafe
  have hXf : IsRobustControlInvariant vertices Xsafe Usafe Xf :=
    isRobustControlInvariant_maxRobustControlInvariantSet vertices Xsafe Usafe
  rw [isRobustControlInvariant_iff] at hXf
  have hconv_inv : IsRobustControlInvariant vertices Xsafe Usafe (convexHull ℝ Xf) := by
    rw [isRobustControlInvariant_iff]
    refine ⟨convexHull_min hXf.1 hXsafe, fun μ hμ l ↦ ?_⟩
    have hinv_hull : Convex ℝ {x : EuclideanSpace ℝ (Fin nx) |
        ∃ v ∈ Usafe, nextMean (vertices l) x v ∈ convexHull ℝ Xf} := by
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      obtain ⟨v₁, hv₁U, hv₁X⟩ := hx₁
      obtain ⟨v₂, hv₂U, hv₂X⟩ := hx₂
      refine ⟨a • v₁ + b • v₂, hUsafe hv₁U hv₂U ha hb hab, ?_⟩
      rw [nextMean_convex_state (vertices l) x₁ x₂ v₁ v₂ hab]
      exact (convex_convexHull ℝ Xf) hv₁X hv₂X ha hb hab
    refine convexHull_min (fun x hx ↦ ?_) hinv_hull hμ
    obtain ⟨v, hvU, hvX⟩ := hXf.2 x hx l
    exact ⟨v, hvU, subset_convexHull ℝ Xf hvX⟩
  have hsub : convexHull ℝ Xf ⊆ Xf :=
    maxRobustControlInvariantSet_greatest vertices Xsafe Usafe hconv_inv
  intro x hx y hy a b ha hb hab
  exact hsub ((convex_convexHull ℝ Xf) (subset_convexHull ℝ Xf hx)
    (subset_convexHull ℝ Xf hy) ha hb hab)

/-! ### 4. Theorem 2, quantifier-order counterexample, and sharp repairs -/

private lemma posSemidef_fin1 {M : Matrix (Fin 1) (Fin 1) ℝ} (h : 0 ≤ M 0 0) : M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i; fin_cases j; rfl
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial]
    nlinarith [mul_self_nonneg (x 0)]

private lemma posDef_fin1 {M : Matrix (Fin 1) (Fin 1) ℝ} (h : 0 < M 0 0) : M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i; fin_cases j; rfl
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial]
    nlinarith [mul_self_pos.mpr hx0]

private lemma stdNormalQuantile_half_eq_zero : stdNormalQuantile (1 / 2) = 0 := by
  rw [stdNormalQuantile_def]
  exact Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero)
    ⟨by norm_num, by norm_num⟩

/-- **Quantifier-order counterexample (`thm:terminal_constraints`)**: on a concrete 1D 2-vertex
system (`nx = 1, nu = 1, nw = 1, Np = 2`) with `A = 0`, `B = 1`, `D = 1/2`, `r^1 = 2`, `r^2 = -2`,
`Xsafe = [-1, 1]`, and `Usafe = [-3, 3]` (for `Σ_f = !![1]` and `Z = 0` satisfying
`TerminalCovSDPFeasible`), `0 ∈ maxRobustControlInvariantSet` holds via vertex-dependent inputs
`v^1 = -2` and `v^2 = 2`, yet `UniformTerminalInvariance` fails because no single nominal input `v`
can keep both `v + 2` and `v - 2` inside `[-1, 1]`. -/
theorem terminal_constraints_quantifier_counterexample :
    ∃ (setup : SMPCSetup 1 1 1 2 2 2) (covf : Matrix (Fin 1) (Fin 1) ℝ)
      (Z : Matrix (Fin 1) (Fin 1) ℝ),
      setup.statePoly.IsWellPosed ∧ setup.controlPoly.IsWellPosed ∧
      TerminalCovSDPFeasible setup.vertices covf Z ∧
      let Xsafe := stateSafeSet setup.statePoly covf
      let Lstar := Z * covf⁻¹
      let Usafe := controlSafeSet setup.controlPoly (controlCov covf Lstar)
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ maxRobustControlInvariantSet setup.vertices Xsafe Usafe ∧
      ¬ UniformTerminalInvariance setup
          (maxRobustControlInvariantSet setup.vertices Xsafe Usafe) covf := by
  let verts : Fin 2 → SystemTuple 1 1 1
    | 0 => (!![(0 : ℝ)], !![(1 : ℝ)], !![(1 / 2 : ℝ)], toEucl ![(2 : ℝ)])
    | 1 => (!![(0 : ℝ)], !![(1 : ℝ)], !![(1 / 2 : ℝ)], toEucl ![(-2 : ℝ)])
  let xPoly : PolytopeConstraints 1 2 :=
    { α := fun i ↦ if i = 0 then toEucl ![1] else toEucl ![-1], β := fun _ ↦ 1, p := fun _ ↦ 1 / 2 }
  let uPoly : PolytopeConstraints 1 2 :=
    { α := fun j ↦ if j = 0 then toEucl ![1] else toEucl ![-1], β := fun _ ↦ 3, p := fun _ ↦ 1 / 2 }
  let setup : SMPCSetup 1 1 1 2 2 2 :=
    { vertices := verts, statePoly := xPoly, controlPoly := uPoly,
      cost := { Q := fun _ ↦ 1, R := fun _ ↦ 1, xg := fun _ ↦ 0 },
      horizon := 1, horizon_pos := le_rfl }
  let covf : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
  let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hwpX : setup.statePoly.IsWellPosed := by
    rw [PolytopeConstraints.isWellPosed_iff]
    intro _; exact ⟨by norm_num, by norm_num⟩
  have hwpU : setup.controlPoly.IsWellPosed := by
    rw [PolytopeConstraints.isWellPosed_iff]
    intro _; exact ⟨by norm_num, by norm_num⟩
  have hcovf_pd : covf.PosDef := posDef_fin1 (by norm_num [covf])
  have hsdp : TerminalCovSDPFeasible setup.vertices covf Z := by
    rw [terminalCovSDPFeasible_iff]
    refine ⟨hcovf_pd, fun l ↦ ?_⟩
    dsimp only
    have hconj : covf * (setup.vertices l).1ᵀ + Zᵀ * (setup.vertices l).2.1ᵀ =
        ((setup.vertices l).1 * covf + (setup.vertices l).2.1 * Z)ᴴ := by
      ext i j; fin_cases i; fin_cases j
      fin_cases l <;> simp [covf, Z, setup, verts, Matrix.vecHead]
    rw [hconj, Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ _ _ hcovf_pd]
    refine posSemidef_fin1 ?_
    fin_cases l <;> simp [covf, Z, setup, verts, Matrix.vecHead] <;> norm_num
  have hq : stdNormalQuantile (1 - (1 / 2 : ℝ)) = 0 := by
    norm_num [stdNormalQuantile_half_eq_zero]
  refine ⟨setup, covf, Z, hwpX, hwpU, hsdp, ?_⟩
  intro Xsafe Lstar Usafe
  have hXsafe_iff : ∀ μ : EuclideanSpace ℝ (Fin 1),
      μ ∈ Xsafe ↔ -1 ≤ μ.ofLp 0 ∧ μ.ofLp 0 ≤ 1 := by
    intro μ
    rw [mem_stateSafeSet_iff, Fin.forall_fin_two]
    have h0' : (setup.statePoly.α 0).ofLp ⬝ᵥ μ.ofLp = μ.ofLp 0 := by
      simp [setup, xPoly, dotProduct]
    have h1' : (setup.statePoly.α 1).ofLp ⬝ᵥ μ.ofLp = -μ.ofLp 0 := by
      simp [setup, xPoly, dotProduct]
    have hp0 : setup.statePoly.p 0 = 1 / 2 := rfl
    have hp1 : setup.statePoly.p 1 = 1 / 2 := rfl
    have hb0 : setup.statePoly.β 0 = 1 := rfl
    have hb1 : setup.statePoly.β 1 = 1 := rfl
    simp only [hp0, hp1, hb0, hb1, h0', h1', hq, mul_zero, sub_zero]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, a⟩, fun ⟨a, b⟩ ↦ ⟨b, by linarith⟩⟩
  have hUsafe_iff : ∀ v : EuclideanSpace ℝ (Fin 1),
      v ∈ Usafe ↔ -3 ≤ v.ofLp 0 ∧ v.ofLp 0 ≤ 3 := by
    intro v
    rw [mem_controlSafeSet_iff, Fin.forall_fin_two]
    have h0' : (setup.controlPoly.α 0).ofLp ⬝ᵥ v.ofLp = v.ofLp 0 := by
      simp [setup, uPoly, dotProduct]
    have h1' : (setup.controlPoly.α 1).ofLp ⬝ᵥ v.ofLp = -v.ofLp 0 := by
      simp [setup, uPoly, dotProduct]
    have hp0 : setup.controlPoly.p 0 = 1 / 2 := rfl
    have hp1 : setup.controlPoly.p 1 = 1 / 2 := rfl
    have hb0 : setup.controlPoly.β 0 = 3 := rfl
    have hb1 : setup.controlPoly.β 1 = 3 := rfl
    simp only [hp0, hp1, hb0, hb1, h0', h1', hq, mul_zero, sub_zero]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, a⟩, fun ⟨a, b⟩ ↦ ⟨b, by linarith⟩⟩
  have h0_inv :
      IsRobustControlInvariant setup.vertices Xsafe Usafe {(0 : EuclideanSpace ℝ (Fin 1))} := by
    rw [isRobustControlInvariant_iff]
    refine ⟨fun x hx ↦ ?_, fun μ hμ l ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hx, hXsafe_iff]
      norm_num
    · rw [Set.mem_singleton_iff.mp hμ]
      fin_cases l
      · refine ⟨toEucl ![(-2 : ℝ)], (hUsafe_iff _).mpr (by norm_num), ?_⟩
        ext i; fin_cases i
        simp [nextMean_def, setup, verts]
      · refine ⟨toEucl ![(2 : ℝ)], (hUsafe_iff _).mpr (by norm_num), ?_⟩
        ext i; fin_cases i
        simp [nextMean_def, setup, verts]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      maxRobustControlInvariantSet setup.vertices Xsafe Usafe :=
    maxRobustControlInvariantSet_greatest setup.vertices Xsafe Usafe h0_inv rfl
  refine ⟨h0_mem, fun hunif ↦ ?_⟩
  rw [uniformTerminalInvariance_iff] at hunif
  obtain ⟨π, _, _, hinv⟩ :=
    hunif 0 h0_mem covf hcovf_pd.posSemidef (by simp [Matrix.PosSemidef.zero])
  have hXf_sub : maxRobustControlInvariantSet setup.vertices Xsafe Usafe ⊆ Xsafe :=
    ((isRobustControlInvariant_iff _ _ _ _).mp
      (isRobustControlInvariant_maxRobustControlInvariantSet setup.vertices Xsafe Usafe)).1
  have hS0 : setup.vertices 0 ∈ setup.parameterHull := by
    rw [SMPCSetup.parameterHull_def]
    exact subset_convexHull ℝ (Set.range setup.vertices) (Set.mem_range_self 0)
  have hS1 : setup.vertices 1 ∈ setup.parameterHull := by
    rw [SMPCSetup.parameterHull_def]
    exact subset_convexHull ℝ (Set.range setup.vertices) (Set.mem_range_self 1)
  have hm0 := (hXsafe_iff _).mp (hXf_sub (hinv (setup.vertices 0) hS0).1)
  have hm1 := (hXsafe_iff _).mp (hXf_sub (hinv (setup.vertices 1) hS1).1)
  simp only [nextMean_def, setup, verts, WithLp.ofLp_add, ofLp_toEucl, WithLp.ofLp_zero,
    Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_fin_one, zero_mul, one_mul, zero_add] at hm0 hm1
  linarith [hm0.2, hm1.1]

/-- **Theorem 2 (Sharp repair 1, `thm:terminal_constraints`)**: replacing vertex-wise invariance
with `uniformMaxRobustControlInvariantSet` under `TerminalCovSDPFeasible setup.vertices covf Z`
yields `UniformTerminalInvariance`. -/
theorem terminal_constraints_uniform_invariance {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    {covf : Matrix (Fin nx) (Fin nx) ℝ} {Z : Matrix (Fin nu) (Fin nx) ℝ}
    (hwpX : setup.statePoly.IsWellPosed) (hwpU : setup.controlPoly.IsWellPosed)
    (hsdp : TerminalCovSDPFeasible setup.vertices covf Z) :
    let Xsafe := stateSafeSet setup.statePoly covf
    let Lstar := Z * covf⁻¹
    let Usafe := controlSafeSet setup.controlPoly (controlCov covf Lstar)
    UniformTerminalInvariance setup
      (uniformMaxRobustControlInvariantSet setup.vertices Xsafe Usafe) covf := by
  intro Xsafe Lstar Usafe
  let Xf := uniformMaxRobustControlInvariantSet setup.vertices Xsafe Usafe
  have hXf_inv := isUniformRobustControlInvariant_uniformMaxRobustControlInvariantSet
    setup.vertices Xsafe Usafe
  rw [isUniformRobustControlInvariant_iff] at hXf_inv
  have hXsafe_conv : Convex ℝ Xsafe := by
    have hEq : Xsafe = {μ | ∀ i : Fin Nx, (setup.statePoly.α i).ofLp ⬝ᵥ μ.ofLp ≤
        setup.statePoly.β i -
          Real.sqrt ((setup.statePoly.α i).ofLp ⬝ᵥ (covf *ᵥ (setup.statePoly.α i).ofLp)) *
            stdNormalQuantile (1 - setup.statePoly.p i)} := by
      ext μ; exact mem_stateSafeSet_iff setup.statePoly covf μ
    rw [hEq]
    exact convex_halfspaceSet setup.statePoly.α _
  have hUsafe_conv : Convex ℝ Usafe := by
    have hEq : Usafe = {v | ∀ j : Fin Nu, (setup.controlPoly.α j).ofLp ⬝ᵥ v.ofLp ≤
        setup.controlPoly.β j -
          Real.sqrt ((setup.controlPoly.α j).ofLp ⬝ᵥ
            (controlCov covf Lstar *ᵥ (setup.controlPoly.α j).ofLp)) *
            stdNormalQuantile (1 - setup.controlPoly.p j)} := by
      ext v; exact mem_controlSafeSet_iff setup.controlPoly (controlCov covf Lstar) v
    rw [hEq]
    exact convex_halfspaceSet setup.controlPoly.α _
  have hXf_conv : Convex ℝ Xf := by
    have hhull : IsUniformRobustControlInvariant setup.vertices Xsafe Usafe (convexHull ℝ Xf) := by
      rw [isUniformRobustControlInvariant_iff]
      refine ⟨convexHull_min hXf_inv.1 hXsafe_conv, fun μ hμ ↦ ?_⟩
      have hconv_set : Convex ℝ {x : EuclideanSpace ℝ (Fin nx) |
          ∃ v ∈ Usafe, ∀ l, nextMean (setup.vertices l) x v ∈ convexHull ℝ Xf} := by
        intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        obtain ⟨v₁, hv₁U, hv₁X⟩ := hx₁
        obtain ⟨v₂, hv₂U, hv₂X⟩ := hx₂
        refine ⟨a • v₁ + b • v₂, hUsafe_conv hv₁U hv₂U ha hb hab, fun l ↦ ?_⟩
        rw [nextMean_convex_state (setup.vertices l) x₁ x₂ v₁ v₂ hab]
        exact (convex_convexHull ℝ Xf) (hv₁X l) (hv₂X l) ha hb hab
      refine convexHull_min (fun x hx ↦ ?_) hconv_set hμ
      obtain ⟨v, hvU, hvX⟩ := hXf_inv.2 x hx
      exact ⟨v, hvU, fun l ↦ subset_convexHull ℝ Xf (hvX l)⟩
    have hsub := uniformMaxRobustControlInvariantSet_greatest setup.vertices Xsafe Usafe hhull
    intro x hx y hy a b ha hb hab
    exact hsub ((convex_convexHull ℝ Xf) (subset_convexHull ℝ Xf hx)
      (subset_convexHull ℝ Xf hy) ha hb hab)
  rw [uniformTerminalInvariance_iff]
  intro μ hμ cov hcov hdiff
  obtain ⟨v, hvU, hvX⟩ := hXf_inv.2 μ hμ
  let π : AffinePolicy nx nu := ⟨v, Lstar⟩
  have hctrl_diff : (controlCov covf Lstar - controlCov cov Lstar).PosSemidef := by
    rw [controlCov_def, controlCov_def]
    have hsub : Lstar * covf * Lstarᵀ - Lstar * cov * Lstarᵀ = Lstar * (covf - cov) * Lstarᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiff.mul_mul_conjTranspose_same Lstar
  refine ⟨π, satisfiesLinearChance_of_mem_stateSafeSet setup hwpX hcov hdiff (hXf_inv.1 hμ),
    satisfiesLinearChance_of_mem_controlSafeSet setup Lstar hwpU hcov hctrl_diff hvU,
    fun S hS ↦ ⟨?_, ?_⟩⟩
  · rw [SMPCSetup.parameterHull_def] at hS
    exact nextMean_hull_mem_of_uniform setup.vertices hXf_conv hvX hS
  · exact terminal_covariance_sdp_implies_invariance setup hsdp hS hcov hdiff

/-- **Theorem 2 (Sharp repair 2, `thm:terminal_constraints` under constant `B`)**: when the
input matrix `B^ℓ` is independent of the vertex `ℓ`, the vertex-wise maximal robust control
invariant set `maxRobustControlInvariantSet` satisfies `TerminalInvariance` under
`TerminalCovSDPFeasible setup.vertices covf Z`. -/
theorem terminal_constraints_constant_B_invariance {nx nu nw Np Nx Nu : ℕ}
    (setup : SMPCSetup nx nu nw Np Nx Nu)
    {covf : Matrix (Fin nx) (Fin nx) ℝ} {Z : Matrix (Fin nu) (Fin nx) ℝ}
    (hwpX : setup.statePoly.IsWellPosed) (hwpU : setup.controlPoly.IsWellPosed)
    (hsdp : TerminalCovSDPFeasible setup.vertices covf Z)
    (hB : ∀ l₁ l₂ : Fin Np, (setup.vertices l₁).2.1 = (setup.vertices l₂).2.1) :
    let Xsafe := stateSafeSet setup.statePoly covf
    let Lstar := Z * covf⁻¹
    let Usafe := controlSafeSet setup.controlPoly (controlCov covf Lstar)
    TerminalInvariance setup
      (maxRobustControlInvariantSet setup.vertices Xsafe Usafe) covf := by
  intro Xsafe Lstar Usafe
  let Xf := maxRobustControlInvariantSet setup.vertices Xsafe Usafe
  have hXf_inv := isRobustControlInvariant_maxRobustControlInvariantSet setup.vertices Xsafe Usafe
  rw [isRobustControlInvariant_iff] at hXf_inv
  have hXsafe_conv : Convex ℝ Xsafe := by
    have hEq : Xsafe = {μ | ∀ i : Fin Nx, (setup.statePoly.α i).ofLp ⬝ᵥ μ.ofLp ≤
        setup.statePoly.β i -
          Real.sqrt ((setup.statePoly.α i).ofLp ⬝ᵥ (covf *ᵥ (setup.statePoly.α i).ofLp)) *
            stdNormalQuantile (1 - setup.statePoly.p i)} := by
      ext μ; exact mem_stateSafeSet_iff setup.statePoly covf μ
    rw [hEq]
    exact convex_halfspaceSet setup.statePoly.α _
  have hUsafe_conv : Convex ℝ Usafe := by
    have hEq : Usafe = {v | ∀ j : Fin Nu, (setup.controlPoly.α j).ofLp ⬝ᵥ v.ofLp ≤
        setup.controlPoly.β j -
          Real.sqrt ((setup.controlPoly.α j).ofLp ⬝ᵥ
            (controlCov covf Lstar *ᵥ (setup.controlPoly.α j).ofLp)) *
            stdNormalQuantile (1 - setup.controlPoly.p j)} := by
      ext v; exact mem_controlSafeSet_iff setup.controlPoly (controlCov covf Lstar) v
    rw [hEq]
    exact convex_halfspaceSet setup.controlPoly.α _
  have hXf_conv : Convex ℝ Xf :=
    convex_maxRobustControlInvariantSet setup.vertices hXsafe_conv hUsafe_conv
  rw [terminalInvariance_iff]
  intro μ hμ cov hcov hdiff S hS
  have hS_hull : S ∈ convexHull ℝ (Set.range setup.vertices) := by
    simpa [SMPCSetup.parameterHull_def] using hS
  rw [mem_convexHull_iff_exists_fintype] at hS_hull
  rcases hS_hull with ⟨ι, _hfin, w, z, hw_nonneg, hw_sum, hz_mem, hz_eq⟩
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp [Finset.univ_eq_empty] at hw_sum
  obtain ⟨i₀⟩ := hne
  choose l_of hl_eq using hz_mem
  choose v_of hvU hvX using fun i : ι ↦ hXf_inv.2 μ hμ (l_of i)
  let v : EuclideanSpace ℝ (Fin nu) := ∑ i : ι, w i • v_of i
  have hv_mem : v ∈ Usafe :=
    hUsafe_conv.sum_mem (fun i _ ↦ hw_nonneg i) hw_sum (fun i _ ↦ hvU i)
  have hB_eq : ∀ i : ι, (z i).2.1 = (z i₀).2.1 := by
    intro i
    rw [← hl_eq i, ← hl_eq i₀]
    exact hB (l_of i) (l_of i₀)
  have hSB : S.2.1 = (z i₀).2.1 := by
    rw [← hz_eq]
    have hsum : (∑ i : ι, w i • z i).2.1 = ∑ i : ι, w i • (z i).2.1 := by
      simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst]
    rw [hsum]
    calc
      ∑ i : ι, w i • (z i).2.1 = ∑ i : ι, w i • (z i₀).2.1 := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hB_eq i]
      _ = (∑ i : ι, w i) • (z i₀).2.1 := by rw [← Finset.sum_smul]
      _ = (z i₀).2.1 := by rw [hw_sum, one_smul]
  have hmean_eq :
      nextMean S μ v = ∑ i : ι, w i • nextMean (setup.vertices (l_of i)) μ (v_of i) := by
    have hS1 : S.1 = ∑ i : ι, w i • (z i).1 := by
      rw [← hz_eq, Prod.fst_sum]; rfl
    have hS4 : S.2.2.2 = ∑ i : ι, w i • (z i).2.2.2 := by
      rw [← hz_eq]
      simp only [Prod.snd_sum, Prod.smul_snd]
    have hB_term : S.2.1 *ᵥ v.ofLp = ∑ i : ι, w i • ((z i).2.1 *ᵥ (v_of i).ofLp) := by
      rw [hSB]
      dsimp only [v]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hB_eq i]
    ext r
    rw [nextMean_def, hS1, hS4]
    simp only [WithLp.ofLp_add, ofLp_toEucl, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec, Matrix.smul_mulVec,
      hB_term]
    simp only [nextMean_def, WithLp.ofLp_add, ofLp_toEucl, Pi.add_apply, hl_eq]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hmean_mem : nextMean S μ v ∈ Xf := by
    rw [hmean_eq]
    exact hXf_conv.sum_mem (fun i _ ↦ hw_nonneg i) hw_sum (fun i _ ↦ hvX i)
  let π : AffinePolicy nx nu := ⟨v, Lstar⟩
  have hctrl_diff : (controlCov covf Lstar - controlCov cov Lstar).PosSemidef := by
    rw [controlCov_def, controlCov_def]
    have hsub : Lstar * covf * Lstarᵀ - Lstar * cov * Lstarᵀ = Lstar * (covf - cov) * Lstarᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiff.mul_mul_conjTranspose_same Lstar
  exact ⟨π, satisfiesLinearChance_of_mem_stateSafeSet setup hwpX hcov hdiff (hXf_inv.1 hμ),
    satisfiesLinearChance_of_mem_controlSafeSet setup Lstar hwpU hcov hctrl_diff hv_mem,
    hmean_mem, terminal_covariance_sdp_implies_invariance setup hsdp hS hcov hdiff⟩

end

end Papers.arxiv_2410_11107
