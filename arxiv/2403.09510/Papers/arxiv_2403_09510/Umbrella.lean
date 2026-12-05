module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zainab Alalawi, Paolo Bova, Theodor
   Cimpeanu, Alessandro Di Stefano, Manh Hong Duong, Elias Fernandez Domingos, The Anh Han,
   Marcus Krellner, Bianca Ogbo, Simon T. Powers, Filippo Zimmaro, "Trust AI Regulation?
   Discerning users are vital to build trust and effective AI regulation", arXiv:2403.09510
   (v1), https://arxiv.org/abs/2403.09510. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09510.Games
public import Papers.arxiv_2403_09510.StochasticDynamics
public import Papers.arxiv_2403_09510.BaselineReplicator
public import Papers.arxiv_2403_09510.ExtendedReplicator
public import Papers.arxiv_2403_09510.CycleAndDominance
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Trust AI Regulation? Discerning Users Are Vital to Build Trust and Effective AI Regulation

Top-level umbrella module exporting the Lean 4 formalization of Zainab Alalawi et al.,
*Trust AI Regulation? Discerning users are vital to build trust and effective AI regulation*,
`arXiv:2403.09510v1`, together with an intended-domain joint realization linking the payoff
tensors, finite-population stochastic transitions, infinite-population replicator ODEs, and
Picard–Lindelöf / Grönwall uniqueness on the Figure 1(f) and Figure 7 parameter regimes under
standard Lean axioms.

## Submodules

- `Papers.arxiv_2403_09510.Games`: three-population payoff tensors (`baselinePayoff`,
  `rewardPayoff`, `conditionalTrustPayoff`), multilinear expected payoffs, fitness differences,
  and pure-strategy Nash equilibria.
- `Papers.arxiv_2403_09510.StochasticDynamics`: pairwise Fermi imitation probabilities,
  birth-death transition probabilities, single-mutant fixation probability `fixationProb`, the
  monomorphic Markov chain transition matrix `monomorphicTransitionMatrix`, and the
  multi-population replicator reduction `twoStrategy_replicator_eq`.
- `Papers.arxiv_2403_09510.BaselineReplicator`: baseline equilibria in `[0, 1]³`, Fréchet
  derivative `hasFDerivAt_baselineField`, vertex linear stability, and instability of the
  non-vertex equilibrium.
- `Papers.arxiv_2403_09510.ExtendedReplicator`: extended regulator-reward and
  conditional-trust replicator dynamics, Fréchet derivatives, vertex linear stability
  classifications, and interior-equilibrium / vertex-stability source discrepancies analyses.
- `Papers.arxiv_2403_09510.CycleAndDominance`: invariant `x = 1` boundary dynamics, conserved
  first integral `faceCycleHamiltonian`, and finite-population edge fixation-dominance theorems.
-/

namespace Papers.arxiv_2403_09510

open GameTheory

public section

/-- Local Lipschitz bound for the baseline replicator ODE on any closed Euclidean ball around
an initial condition `p₀ : Fin 3 → ℝ`, ensuring autonomous Picard–Lindelöf / Grönwall uniqueness
under standard Lean axioms. -/
theorem baselineField_lipschitzOnWith (bU ε cP u cR v : ℝ) (p₀ : Fin 3 → ℝ) (r : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (baselineField bU ε cP u cR v) (Metric.closedBall p₀ r) := by
  have hdiff : Differentiable ℝ (baselineField bU ε cP u cR v) := fun p ↦
    (hasFDerivAt_baselineField bU ε cP u cR v p).differentiableAt
  have hcont : Continuous (fun p ↦
      LinearMap.toContinuousLinearMap
        (Matrix.toLin' (baselineJacobian bU ε cP u cR v p))) := by
    have hmat : Continuous (baselineJacobian bU ε cP u cR v) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          baselineJacobian_row0, baselineJacobian_row1, baselineJacobian_row2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] <;>
        fun_prop
    let L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
      { toFun := fun M ↦ LinearMap.toContinuousLinearMap (Matrix.toLin' M)
        map_add' := fun M N ↦ by ext x i; simp
        map_smul' := fun c M ↦ by ext x i; simp }
    have hlin : Continuous (fun (M : Matrix (Fin 3) (Fin 3) ℝ) ↦
        LinearMap.toContinuousLinearMap (Matrix.toLin' M)) :=
      LinearMap.continuous_of_finiteDimensional L
    exact hlin.comp hmat
  have hfd : ∀ p, fderiv ℝ (baselineField bU ε cP u cR v) p =
      LinearMap.toContinuousLinearMap (Matrix.toLin' (baselineJacobian bU ε cP u cR v p)) :=
    fun p ↦ (hasFDerivAt_baselineField bU ε cP u cR v p).fderiv
  have hbdd : BddAbove (Set.image (fun p ↦
      ‖fderiv ℝ (baselineField bU ε cP u cR v) p‖) (Metric.closedBall p₀ r)) := by
    refine IsCompact.bddAbove ((isCompact_closedBall p₀ r).image ?_)
    simpa only [hfd] using hcont.norm
  obtain ⟨M, hM⟩ := hbdd
  let K : NNReal := Real.toNNReal (max M 0)
  refine ⟨K, ?_⟩
  refine (convex_closedBall p₀ r).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun p _ ↦ hdiff p) fun p hp ↦ ?_
  change (‖fderiv ℝ (baselineField bU ε cP u cR v) p‖ : ℝ) ≤ (K : ℝ)
  have hle : ‖fderiv ℝ (baselineField bU ε cP u cR v) p‖ ≤ max M 0 :=
    (hM ⟨p, hp, rfl⟩).trans (le_max_left _ _)
  simpa [K, Real.coe_toNNReal, le_max_right] using hle

/-- Joint realization on the paper's benchmark high-risk Figure 1(f) / Figure 7(D) regime
(`bU = 4`, `ε = -1/10`, `bP = 4`, `cP = 1/2`, `bR = 4`, `cR = 1/2`, `v = 1/2`, `u = 3/2`,
`bfo = 5`, `Z = 100`, `β = 1/10`):
1. Under baseline incentives, `(N, D, D)` is a Nash equilibrium and `(0, 0, 0)` is the unique
   Hurwitz-stable vertex equilibrium;
2. Under regulator rewards alone, `(1, 1, 0)` remains unstable (`cP > 0`), while `TCD` still
   dominates `TCC` in the finite-population Markov chain;
3. Under conditional trust, `(CT, C, C)` is both a pure Nash equilibrium and the unique
   Hurwitz-stable vertex equilibrium in `[0, 1]³`, and `TCC` fixation-dominates `TCD` while
   `NDD ↔ TDD` and `NCD ↔ TCD` are neutral transitions. -/
theorem paper_benchmark_regime_realization :
    let bU : ℝ := 4
    let ε : ℝ := -1 / 10
    let bP : ℝ := 4
    let cP : ℝ := 1 / 2
    let bR : ℝ := 4
    let cR : ℝ := 1 / 2
    let v : ℝ := 1 / 2
    let u : ℝ := 3 / 2
    let bfo : ℝ := 5
    let Z : ℕ := 100
    let β : ℝ := 1 / 10
    IsNashEquilibrium (baselinePayoff bU ε bP cP bR cR v u) (actionProfile 1 1 1) ∧
      isHurwitzDiag3 (baselineJacobian bU ε cP u cR v ![0, 0, 0]) ∧
      ¬ isHurwitzExtDiag3 (extendedJacobian bU ε cP u cR v bfo ![1, 1, 0]) ∧
      fixationProb Z β (fun _ ↦ -cR) < 1 / (Z : ℝ) ∧
      IsNashEquilibrium (conditionalTrustPayoff bU ε bP cP bR cR v u bfo)
        (actionProfile 0 0 0) ∧
      isHurwitzExtDiag3 (conditionalTrustJacobian bU ε cP u bR cR v bfo ![1, 1, 1]) ∧
      (1 / (Z : ℝ) < fixationProb Z β (fun _ ↦ bR - cR)) ∧
      (fixationProb Z β (fun _ ↦
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 0 0 0) -
        multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) 0
          (pureUserProfile 1 0 0)) = 1 / (Z : ℝ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isNashEquilibrium_baseline_NDD_iff]
    norm_num
  · rw [baseline_vertex_isHurwitzDiag3_neg_eps 4 (-1 / 10) (1 / 2) (3 / 2) (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_]
    rw [isVertex_iff]
    intro i; fin_cases i <;> simp
  · exact extended_vertex_110_not_hurwitz (by norm_num)
  · exact (reward_TCD_dominates_TCC 4 (-1 / 10) 4 (1 / 2) 4 (1 / 2) (1 / 2) (3 / 2) 5
      (by norm_num) (by norm_num) (by norm_num)).2.1
  · rw [isNashEquilibrium_conditionalTrust_CTCC_iff]
    norm_num
  · rw [conditionalTrust_allCoop_stable_iff]
    norm_num
  · exact (conditionalTrust_TCC_dominates_TCD 4 (-1 / 10) 4 (1 / 2) 4 (1 / 2) (1 / 2) (3 / 2) 5
      (by norm_num) (by norm_num) (by norm_num)).2.2
  · exact (conditionalTrust_neutral_NDD_TDD 4 (-1 / 10) 4 (1 / 2) 4 (1 / 2) (1 / 2) (3 / 2) 5
      (by norm_num)).1

end

end Papers.arxiv_2403_09510
