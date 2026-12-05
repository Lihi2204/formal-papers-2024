module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Paz, Camilo Rocha, Luis Tobòn, Frank
   Valencia, "Consensus in Models for Opinion Dynamics with Generalized-Bias", arXiv:2409.10809
   (v1), https://arxiv.org/abs/2409.10809. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10809.Consensus
public import Papers.arxiv_2409_10809.Defs
public import Papers.arxiv_2409_10809.Expressiveness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Counterexamples to Literal Source Statements

Compiling counterexamples on genuine carriers satisfying all standing assumptions of Paz, Rocha,
Tobón, and Valencia (`arXiv:2409.10809v1`) for the four compiled-source discrepancies:

1. `unitEntryQuiver_not_stronglyConnected_counterexample`: `prelimapp.tex:15` defines the edge set
   of the graph associated to a matrix `A` via `a_{ij} = 1` (`unitEntryQuiver`) rather than
   `a_{ij} ≠ 0`, under which the row-stochastic irreducible matrix
   `A = !![(0.5 : ℝ), 0.5; 0.5, 0.5]` fails strong connectivity (`thm.prelim.redstcon`,
   `prelimapp.tex:24-27`; repaired in `isIrreducible_iff_stronglyConnected_adjMatQuiver`).
2. `degroot_no_selfLoop_oscillation_counterexample`: on the strongly connected self-loop-free
   4-agent cycle `0 ↔ 1 ↔ 2 ↔ 3 ↔ 0` with edge weights `0.5`, every agent has two inbound
   neighbors of normalized weight `0.5 < 1` (satisfying the literal condition (2) of
   `consensus-degroot` in `model.tex:140-146`), yet alternating initial opinions `![1, 0, 1, 0]`
   oscillate permanently without converging to consensus (repaired in `degroot_consensus` under
   positive self-influence `∀ i, 0 < G.weight i i`).
3. `not_isPrimitive_updateMatrix_counterexample`: on the strongly connected two-agent
   generalized-bias model initialized at consensus `x⁰ = (0.5, 0.5)` with
   `α_{i,j}(x) = 0.5 |x_j - x_i|`, the update matrix `A(x^t)` equals `1` for all `t > 0`, refuting
   the unconditional primitivity claim in `lem.consensus.primmat` (`consensus.tex:36-42`;
   repaired in `isPrimitive_updateMatrix_of_pos` when `0 < α_{i,j}(x)` on edges).
4. `zero_extension_biasFactor_not_continuous` and `no_continuous_genBias_lift_counterexample`: in
   `thm.expr.strictincl` Part (1) (`expr.tex:51-54`) and its proof (`expr.tex:65-69`), extending
   `β_{i,j}(d) / d` by `0` at `d = 0` yields a discontinuous bias factor even for linear
   disagreement bias `β₁(d) = 0.5 d`, and the continuous oscillatory disagreement bias
   `β₂(d) = 0.5 d (1 + 0.5 sin(1 / d))` admits no continuous generalized-bias lift `α` on
   `[0, 1]^2` (repaired in `expressiveness_inclusion_of_continuousQuotient`).
-/

@[expose] public section

namespace Papers.arxiv_2409_10809

open Filter Finset Set
open scoped Matrix Topology

/-! ### Helper facts for `twoAgentGraph` -/

private def twoAgentEdge01 : @Quiver.Hom (Fin 2) twoAgentGraph.toQuiver 0 1 := ⟨by decide⟩
private def twoAgentEdge10 : @Quiver.Hom (Fin 2) twoAgentGraph.toQuiver 1 0 := ⟨by decide⟩

private lemma twoAgentGraph_isStronglyConnected : twoAgentGraph.IsStronglyConnected := by
  intro i j
  let _ : Quiver (Fin 2) := twoAgentGraph.toQuiver
  fin_cases i <;> fin_cases j
  · exact ⟨(Quiver.Path.nil.cons twoAgentEdge01).cons twoAgentEdge10, by decide⟩
  · exact ⟨Quiver.Path.nil.cons twoAgentEdge01, by decide⟩
  · exact ⟨Quiver.Path.nil.cons twoAgentEdge10, by decide⟩
  · exact ⟨(Quiver.Path.nil.cons twoAgentEdge10).cons twoAgentEdge01, by decide⟩

private lemma twoAgent_inNeighbors_zero : twoAgentGraph.inNeighbors 0 = {1} := by
  ext j; rw [InfluenceGraph.mem_inNeighbors_iff, ← twoAgentGraph.mem_edges_iff_weight_pos]
  fin_cases j <;> decide

private lemma twoAgent_inNeighbors_one : twoAgentGraph.inNeighbors 1 = {0} := by
  ext j; rw [InfluenceGraph.mem_inNeighbors_iff, ← twoAgentGraph.mem_edges_iff_weight_pos]
  fin_cases j <;> decide

private lemma twoAgent_normWeight_one_zero : twoAgentGraph.normWeight 1 0 = 1 := by
  have hsum := twoAgentGraph.sum_normWeight_inNeighbors (i := 0)
    ⟨1, by rw [twoAgent_inNeighbors_zero]; simp⟩
  simpa [twoAgent_inNeighbors_zero] using hsum

/-! ### Case 1: `unitEntryQuiver` vs. irreducibility (`prelimapp.tex:15, 24-27`) -/

/-- Counterexample showing that defining a matrix quiver by unit entries `a_{ij} = 1`
(`unitEntryQuiver`) rather than nonzero entries `a_{ij} ≠ 0` fails to preserve strong
connectivity for irreducible row-stochastic matrices: `A = !![(0.5 : ℝ), 0.5; 0.5, 0.5]` is
row-stochastic and irreducible, yet `unitEntryQuiver A` is not strongly connected. -/
theorem unitEntryQuiver_not_stronglyConnected_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(0.5 : ℝ), 0.5; 0.5, 0.5]
    A ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      A.IsIrreducible ∧
      ¬ @Quiver.IsSStronglyConnected (Fin 2) (unitEntryQuiver A) := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    · fin_cases i <;> simp [A, Fin.sum_univ_two] <;> norm_num
  · have hpos : ∀ i j : Fin 2, 0 < A i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    let _ : Quiver (Fin 2) := A.toQuiver
    refine ⟨fun i j ↦ (hpos i j).le, fun i j ↦ ?_⟩
    refine ⟨@Quiver.Hom.toPath (Fin 2) A.toQuiver i j (PLift.up (hpos i j)), ?_⟩
    rw [Quiver.Path.length_toPath]
    exact Nat.zero_lt_one
  · intro hconn
    let _ : Quiver (Fin 2) := unitEntryQuiver A
    obtain ⟨p, hp⟩ := hconn 0 0
    cases p with
    | nil => simp at hp
    | @cons b _ _ e =>
      have he : A b 0 = 1 := e.down
      fin_cases b <;> simp [A] at he <;> norm_num at he

/-! ### Case 2: DeGroot oscillation without self-loops (`model.tex:140-146`) -/

private def fourCycleGraph : InfluenceGraph (Fin 4) where
  edges := Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.2 = p.1 + 1 ∨ p.1 = p.2 + 1
  weight i j := if j = i + 1 ∨ i = j + 1 then 0.5 else 0
  weight_nonneg i j := by split_ifs <;> norm_num
  weight_le_one i j := by split_ifs <;> norm_num
  weight_eq_zero_iff i j := by fin_cases i <;> fin_cases j <;> simp <;> norm_num

private def fcStep (i : Fin 4) : @Quiver.Hom (Fin 4) fourCycleGraph.toQuiver i (i + 1) :=
  ⟨by fin_cases i <;> decide⟩

private lemma fourCycleGraph_isStronglyConnected : fourCycleGraph.IsStronglyConnected := by
  intro i j
  let _ : Quiver (Fin 4) := fourCycleGraph.toQuiver
  have hcases : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
    fin_cases i <;> fin_cases j <;> decide
  have h1 : i + 1 + 1 = i + 2 := add_assoc i 1 1
  have h2 : i + 2 + 1 = i + 3 := add_assoc i 2 1
  rcases hcases with h0 | h1' | h2' | h3'
  · rw [h0]
    have h3 : i + 3 + 1 = i := by fin_cases i <;> decide
    exact ⟨(((Quiver.Path.nil.cons (fcStep i)).cons (h1 ▸ fcStep (i + 1))).cons
      (h2 ▸ fcStep (i + 2))).cons
      (h3.rec (motive := fun x _ ↦ @Quiver.Hom (Fin 4) fourCycleGraph.toQuiver (i + 3) x)
        (fcStep (i + 3))), by simp⟩
  · rw [h1']
    exact ⟨Quiver.Path.nil.cons (fcStep i), by simp⟩
  · rw [h2']
    exact ⟨(Quiver.Path.nil.cons (fcStep i)).cons (h1 ▸ fcStep (i + 1)), by simp⟩
  · rw [h3']
    exact ⟨((Quiver.Path.nil.cons (fcStep i)).cons (h1 ▸ fcStep (i + 1))).cons
      (h2 ▸ fcStep (i + 2)), by simp⟩

private lemma fc_totalInWeight (i : Fin 4) : fourCycleGraph.totalInWeight i = 1 := by
  rw [InfluenceGraph.totalInWeight_eq_sum_univ, Fin.sum_univ_four]
  fin_cases i <;> simp [fourCycleGraph] <;> norm_num

private lemma fc_normWeight_lt_one (i : Fin 4) :
    ∃ j ∈ fourCycleGraph.inNeighbors i, fourCycleGraph.normWeight j i < 1 := by
  refine ⟨i + 1, ?_, ?_⟩
  · rw [fourCycleGraph.mem_inNeighbors_iff]; fin_cases i <;> simp [fourCycleGraph] <;> norm_num
  · rw [InfluenceGraph.normWeight_def, fc_totalInWeight]
    fin_cases i <;> simp [fourCycleGraph] <;> norm_num

private def altStateEven : OpinionState (Fin 4) :=
  ![⟨1, zero_le_one, le_rfl⟩, ⟨0, le_rfl, zero_le_one⟩,
    ⟨1, zero_le_one, le_rfl⟩, ⟨0, le_rfl, zero_le_one⟩]

private def altStateOdd : OpinionState (Fin 4) :=
  ![⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩,
    ⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩]

private lemma fc_degrootUpdate_even : fourCycleGraph.degrootUpdate altStateEven = altStateOdd := by
  ext i
  change fourCycleGraph.degrootCoord altStateEven i = (altStateOdd i : ℝ)
  rw [InfluenceGraph.degrootCoord_eq_sum_univ, Fin.sum_univ_four]
  fin_cases i <;> dsimp only <;>
    simp only [InfluenceGraph.normWeight_def, fc_totalInWeight] <;>
    simp [fourCycleGraph, altStateEven, altStateOdd] <;> norm_num

private lemma fc_degrootUpdate_odd : fourCycleGraph.degrootUpdate altStateOdd = altStateEven := by
  ext i
  change fourCycleGraph.degrootCoord altStateOdd i = (altStateEven i : ℝ)
  rw [InfluenceGraph.degrootCoord_eq_sum_univ, Fin.sum_univ_four]
  fin_cases i <;> dsimp only <;>
    simp only [InfluenceGraph.normWeight_def, fc_totalInWeight] <;>
    simp [fourCycleGraph, altStateEven, altStateOdd] <;> norm_num

/-- Counterexample showing that Theorem `consensus-degroot` (`model.tex:140-146`) fails without
positive self-influence (`model.tex:137`): on the strongly connected self-loop-free 4-agent cycle
`0 ↔ 1 ↔ 2 ↔ 3 ↔ 0` with edge weights `0.5`, every agent `i` has inbound neighbors of normalized
weight `0.5 < 1`, yet `degrootUpdate` swaps `![1, 0, 1, 0]` and `![0, 1, 0, 1]` at every step, so
the model never converges to consensus. -/
theorem degroot_no_selfLoop_oscillation_counterexample :
    ∃ (G : InfluenceGraph (Fin 4)) (x₀ : OpinionState (Fin 4)),
      G.IsStronglyConnected ∧
      (∀ i, ∃ j ∈ G.inNeighbors i, G.normWeight j i < 1) ∧
      (∀ i, G.weight i i = 0) ∧
      ¬ (⟨G, x₀, G.degrootUpdate⟩ : OpinionModel (Fin 4)).ConvergesToConsensus Set.univ := by
  refine ⟨fourCycleGraph, altStateEven, fourCycleGraph_isStronglyConnected,
    fc_normWeight_lt_one, fun i ↦ by fin_cases i <;> simp [fourCycleGraph], fun ⟨v, hv⟩ ↦ ?_⟩
  let M : OpinionModel (Fin 4) := ⟨fourCycleGraph, altStateEven, fourCycleGraph.degrootUpdate⟩
  have hcycle : ∀ k : ℕ, M.state (2 * k) = altStateEven ∧ M.state (2 * k + 1) = altStateOdd := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      rw [show 2 * 0 + 1 = 0 + 1 by omega, M.state_succ, M.state_zero]
      exact fc_degrootUpdate_even
    | succ k ih =>
      have hev : M.state (2 * (k + 1)) = altStateEven := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, M.state_succ, ih.2]
        exact fc_degrootUpdate_odd
      refine ⟨hev, ?_⟩
      rw [M.state_succ, hev]
      exact fc_degrootUpdate_even
  have hlim : Tendsto (fun t ↦ (M.state t 0 : ℝ)) atTop (𝓝 v) := hv 0 (Set.mem_univ 0)
  have hlim_even : Tendsto (fun k : ℕ ↦ (M.state (2 * k) 0 : ℝ)) atTop (𝓝 v) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have hlim_odd : Tendsto (fun k : ℕ ↦ (M.state (2 * k + 1) 0 : ℝ)) atTop (𝓝 v) :=
    hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
  have h1 : (1 : ℝ) = v := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun k ↦ by rw [(hcycle k).1]; simp [altStateEven]) hlim_even
  have h0 : (0 : ℝ) = v := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun k ↦ by rw [(hcycle k).2]; simp [altStateOdd]) hlim_odd
  linarith

/-! ### Case 3: Non-primitive `updateMatrix` at consensus (`consensus.tex:36-42`) -/

/-- Counterexample showing that `A(x^t)` need not be primitive for `t > 0` without ruling out
consensual states (`lem.consensus.primmat`, `consensus.tex:36-42`): on `twoAgentGraph` with
generalized bias factors `α_{i,j}(x) = 0.5 |x_j - x_i|` and initial state `x⁰ = (0.5, 0.5)`,
`x^t = (0.5, 0.5)` and `A(x^t) = 1` is not primitive for any `t > 0`. -/
theorem not_isPrimitive_updateMatrix_counterexample :
    ∃ (G : InfluenceGraph (Fin 2)) (α : Fin 2 → Fin 2 → OpinionState (Fin 2) → ℝ)
      (hα : G.IsGeneralizedBiasFactor α) (M : OpinionModel (Fin 2)),
      G.IsStronglyConnected ∧
        M.graph = G ∧
        M.update = G.generalizedBiasUpdate α hα.mem_Icc ∧
        ∀ t > 0, ¬ (G.updateMatrix α (M.state t)).IsPrimitive := by
  let α : Fin 2 → Fin 2 → OpinionState (Fin 2) → ℝ :=
    fun i j x ↦ 0.5 * |(x j : ℝ) - (x i : ℝ)|
  have habs_le : ∀ (i j : Fin 2) (x : OpinionState (Fin 2)), |(x j : ℝ) - (x i : ℝ)| ≤ 1 := by
    intro i j x; rw [abs_le]; constructor <;> linarith [(x i).2.1, (x i).2.2, (x j).2.1, (x j).2.2]
  let hα : twoAgentGraph.IsGeneralizedBiasFactor α :=
    { continuous := fun i j ↦ continuous_const.mul
        ((continuous_subtype_val.comp (continuous_apply j)).sub
          (continuous_subtype_val.comp (continuous_apply i))).abs
      mem_Icc := fun i j x ↦
        ⟨mul_nonneg (by norm_num) (abs_nonneg _), by dsimp [α]; linarith [habs_le i j x]⟩
      pos_of_ne := fun i j x hne ↦
        mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hne.symm))
      exists_lt_one := fun i x ↦ by
        fin_cases i
        · refine ⟨1, by simp [twoAgent_inNeighbors_zero], ?_⟩; dsimp [α]; linarith [habs_le 0 1 x]
        · refine ⟨0, by simp [twoAgent_inNeighbors_one], ?_⟩; dsimp [α]; linarith [habs_le 1 0 x] }
  let x₀ : OpinionState (Fin 2) := OpinionState.const (Fin 2) ⟨0.5, by norm_num, by norm_num⟩
  let M : OpinionModel (Fin 2) :=
    { graph := twoAgentGraph, init := x₀
      update := twoAgentGraph.generalizedBiasUpdate α hα.mem_Icc }
  have hstate : ∀ t : ℕ, M.state t = x₀ := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [M.state_succ, ih]; ext i
      simp [M, InfluenceGraph.generalizedBiasUpdate_apply, x₀]
  have hmat : twoAgentGraph.updateMatrix α x₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp only
    · rw [twoAgentGraph.updateMatrix_diag]; simp [twoAgent_inNeighbors_zero, α, x₀]
    · rw [twoAgentGraph.updateMatrix_offDiag α x₀ (by decide)]; simp [α, x₀]
    · rw [twoAgentGraph.updateMatrix_offDiag α x₀ (by decide)]; simp [α, x₀]
    · rw [twoAgentGraph.updateMatrix_diag]; simp [twoAgent_inNeighbors_one, α, x₀]
  refine ⟨twoAgentGraph, α, hα, M, twoAgentGraph_isStronglyConnected, rfl, rfl, ?_⟩
  intro t _ hprim
  rw [hstate t, hmat] at hprim
  obtain ⟨_, ⟨k, _, hpos⟩⟩ := hprim
  have h01 := hpos 0 1
  simp at h01

/-! ### Case 4: Failure of continuous generalized-bias lift (`expr.tex:51-54, 65-69`) -/

private noncomputable def twoAgentProbeState (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    OpinionState (Fin 2) :=
  fun i ↦ if i = 0 then ⟨0, le_rfl, zero_le_one⟩ else ⟨d, hd⟩

private lemma tendsto_twoAgentProbeState_zero {u : ℕ → ℝ} (hu : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1)
    (hlim : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ twoAgentProbeState (u n) (hu n)) atTop
      (𝓝 (OpinionState.const (Fin 2) ⟨0, le_rfl, zero_le_one⟩)) := by
  rw [tendsto_pi_nhds]; intro i; fin_cases i
  · simp [twoAgentProbeState]
  · rw [tendsto_subtype_rng]; simpa [twoAgentProbeState] using hlim

/-- Counterexample showing that the zero-at-equality extension in `expr.tex:65-69` produces a
discontinuous bias factor on `OpinionState (Fin 2)` even for linear disagreement bias
`β₁(d) = 0.5 d`. -/
theorem zero_extension_biasFactor_not_continuous :
    let β₁ : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ d ↦ 0.5 * d
    let α₀ : Fin 2 → Fin 2 → OpinionState (Fin 2) → ℝ :=
      fun i j x ↦ if (x j : ℝ) = (x i : ℝ) then 0 else 0.5
    twoAgentGraph.IsStronglyConnected ∧
      twoAgentGraph.IsDisagreementBiasFunction β₁ ∧
      (∀ i j x, (x j : ℝ) ≠ (x i : ℝ) →
        α₀ i j x = β₁ i j ((x j : ℝ) - (x i : ℝ)) / ((x j : ℝ) - (x i : ℝ))) ∧
      ¬ ∀ i j, Continuous (α₀ i j) := by
  intro β₁ α₀
  refine ⟨twoAgentGraph_isStronglyConnected, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ (continuous_const.mul continuous_id).continuousOn, fun _ _ d hd ↦ ?_⟩
    by_cases hd0 : d = 0
    · right; simp [β₁, hd0]
    · left
      have hd2 : 0 < d * d := mul_self_pos.mpr hd0
      have habs_d : 0 < |d| := abs_pos.mpr hd0
      dsimp only [β₁]
      refine ⟨hd, ⟨by linarith [hd.1, hd.2], by linarith [hd.1, hd.2]⟩, by nlinarith, ?_⟩
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.5)]; linarith
  · intro i j x hne
    simp [α₀, β₁, hne, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
  · intro hcont
    let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have hu_pos : ∀ n, 0 < u n := fun n ↦ by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; dsimp [u]; positivity
    have hu_mem : ∀ n, u n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨(hu_pos n).le, by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      dsimp [u]; rw [div_le_one (by linarith)]; linarith⟩
    have hu_lim : Tendsto u atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp [u]; push_cast; ring
    let x₀ : OpinionState (Fin 2) := OpinionState.const (Fin 2) ⟨0, le_rfl, zero_le_one⟩
    have hlim_val :
        Tendsto (fun n ↦ α₀ 0 1 (twoAgentProbeState (u n) (hu_mem n))) atTop (𝓝 (α₀ 0 1 x₀)) :=
      ((hcont 0 1).tendsto x₀).comp (tendsto_twoAgentProbeState_zero hu_mem hu_lim)
    rw [show α₀ 0 1 x₀ = 0 by simp [α₀, x₀]] at hlim_val
    have hconst : ∀ n, α₀ 0 1 (twoAgentProbeState (u n) (hu_mem n)) = 0.5 := fun n ↦ by
      simp [α₀, twoAgentProbeState, (hu_pos n).ne']
    have heq : (0.5 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) hlim_val
    norm_num at heq

private noncomputable def oscDisagreementBias (_ _ : Fin 2) (d : ℝ) : ℝ :=
  if d = 0 then 0 else 0.5 * d * (1 + 0.5 * Real.sin (1 / d))

private lemma continuous_oscDisagreementBias (i j : Fin 2) :
    Continuous (oscDisagreementBias i j) := by
  rw [continuous_iff_continuousAt]; intro d₀
  by_cases hd₀ : d₀ = 0
  · subst hd₀; rw [ContinuousAt, oscDisagreementBias]; simp only [↓reduceIte]
    refine squeeze_zero_norm (a := fun d : ℝ ↦ 0.75 * |d|) (fun d ↦ ?_) ?_
    · by_cases hd : d = 0
      · simp [oscDisagreementBias, hd]
      · simp only [oscDisagreementBias, hd, ↓reduceIte, Real.norm_eq_abs, abs_mul]
        have hsin1 := Real.neg_one_le_sin (1 / d)
        have hsin2 := Real.sin_le_one (1 / d)
        have habs_sin : |1 + 0.5 * Real.sin (1 / d)| ≤ 1.5 := by
          rw [abs_le]; constructor <;> linarith
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.5)]; nlinarith [abs_nonneg d]
    · have h0 : Tendsto (fun d : ℝ ↦ 0.75 * |d|) (𝓝 0) (𝓝 (0.75 * |(0 : ℝ)|)) :=
        (continuous_const.mul continuous_abs).continuousAt
      simpa using h0
  · have hev : ∀ᶠ d in 𝓝 d₀,
        oscDisagreementBias i j d = 0.5 * d * (1 + 0.5 * Real.sin (1 / d)) := by
      filter_upwards [eventually_ne_nhds hd₀] with d hd; simp [oscDisagreementBias, hd]
    rw [ContinuousAt, tendsto_congr' hev]; simp only [oscDisagreementBias, hd₀, ↓reduceIte]
    exact (continuousAt_const.mul continuousAt_id).mul
      (continuousAt_const.add (continuousAt_const.mul
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hd₀))))

private noncomputable def oscProbeSeq (c : ℝ) (n : ℕ) : ℝ :=
  1 / (2 * Real.pi * ((n : ℝ) + 1) + c)

private lemma oscProbeSeq_spec {c : ℝ} (hc : 1 ≤ c) :
    (∀ n, 0 < oscProbeSeq c n) ∧ (∀ n, oscProbeSeq c n ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (oscProbeSeq c) atTop (𝓝 0) ∧
      ∀ n, Real.sin (1 / oscProbeSeq c n) = Real.sin c := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : ∀ n, 0 < oscProbeSeq c n := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; dsimp [oscProbeSeq]; positivity
  refine ⟨hpos, fun n ↦ ⟨(hpos n).le, ?_⟩, ?_, fun n ↦ ?_⟩
  · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [oscProbeSeq]; rw [div_le_one (by positivity)]; nlinarith
  · exact tendsto_const_nhds.div_atTop
      ((Tendsto.const_mul_atTop (by positivity)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).atTop_add
          tendsto_const_nhds)
  · have hinv : 1 / oscProbeSeq c n = c + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [oscProbeSeq]
      have hne : 2 * Real.pi * ((n : ℝ) + 1) + c ≠ 0 := by positivity
      field_simp; push_cast; ring
    rw [hinv, Real.sin_add_nat_mul_two_pi]

/-- Counterexample showing that `thm.expr.strictincl` Part (1) (`expr.tex:51-54`) fails without
continuity of the difference quotient `d ↦ β_{i,j}(d) / d`: the continuous disagreement-bias
function `β₂(d) = 0.5 d (1 + 0.5 sin(1 / d))` has graphs in `disagreementRegion`, yet its
disagreement-bias update on `twoAgentGraph` is not realized by any generalized-bias update. -/
theorem no_continuous_genBias_lift_counterexample :
    ∃ (β₂ : Fin 2 → Fin 2 → ℝ → ℝ) (hβ₂ : twoAgentGraph.IsDisagreementBiasFunction β₂),
      twoAgentGraph.IsStronglyConnected ∧
      ¬ ∃ (α : Fin 2 → Fin 2 → OpinionState (Fin 2) → ℝ)
          (hα : twoAgentGraph.IsGeneralizedBiasFactor α),
          twoAgentGraph.generalizedBiasUpdate α hα.mem_Icc =
            twoAgentGraph.disagreementBiasUpdate β₂ hβ₂ := by
  have hβ₂ : twoAgentGraph.IsDisagreementBiasFunction oscDisagreementBias :=
    { continuous := fun i j ↦ (continuous_oscDisagreementBias i j).continuousOn
      in_region := fun i j d hd ↦ by
        by_cases hd0 : d = 0
        · right; simp [oscDisagreementBias, hd0]
        · left; simp only [oscDisagreementBias, hd0, ↓reduceIte]
          have hsin1 := Real.neg_one_le_sin (1 / d)
          have hsin2 := Real.sin_le_one (1 / d)
          have hfac1 : 0.5 ≤ 1 + 0.5 * Real.sin (1 / d) := by linarith
          have hfac2 : 1 + 0.5 * Real.sin (1 / d) ≤ 1.5 := by linarith
          have hd2 : 0 < d * d := mul_self_pos.mpr hd0
          have habs_d : 0 < |d| := abs_pos.mpr hd0
          have habs_val : |0.5 * d * (1 + 0.5 * Real.sin (1 / d))| < |d| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.5)]
            have habs_fac : |1 + 0.5 * Real.sin (1 / d)| ≤ 1.5 := by
              rw [abs_le]; constructor <;> linarith
            nlinarith
          refine ⟨hd, abs_le.mp (habs_val.le.trans (abs_le.mpr ⟨hd.1, hd.2⟩)), ?_, habs_val⟩
          have hmul : d * (0.5 * d * (1 + 0.5 * Real.sin (1 / d))) =
              0.5 * (d * d) * (1 + 0.5 * Real.sin (1 / d)) := by ring
          rw [hmul]; nlinarith }
  refine ⟨oscDisagreementBias, hβ₂, twoAgentGraph_isStronglyConnected, ?_⟩
  rintro ⟨α, hα, heq⟩
  have hrel : ∀ (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1),
      d ≠ 0 → α 0 1 (twoAgentProbeState d hd) = 0.5 * (1 + 0.5 * Real.sin (1 / d)) := by
    intro d hd hd0
    have h0 := congr_arg (fun f : OpinionState (Fin 2) ↦ (f 0 : ℝ))
      (congr_fun heq (twoAgentProbeState d hd))
    simp only [InfluenceGraph.generalizedBiasUpdate_apply,
      InfluenceGraph.disagreementBiasUpdate_apply, twoAgent_inNeighbors_zero,
      Finset.sum_singleton, twoAgent_normWeight_one_zero, twoAgentProbeState,
      one_ne_zero, ↓reduceIte, sub_zero, zero_add, one_mul, oscDisagreementBias, hd0] at h0
    exact mul_right_cancel₀ hd0 (by linarith)
  obtain ⟨hd₁_pos, hd₁_mem, hd₁_lim, hsin₁⟩ := oscProbeSeq_spec
    (show (1 : ℝ) ≤ Real.pi / 2 by linarith [Real.two_le_pi])
  obtain ⟨hd₂_pos, hd₂_mem, hd₂_lim, hsin₂⟩ := oscProbeSeq_spec
    (show (1 : ℝ) ≤ 3 * Real.pi / 2 by linarith [Real.two_le_pi])
  let x₀ : OpinionState (Fin 2) := OpinionState.const (Fin 2) ⟨0, le_rfl, zero_le_one⟩
  have hlim₁ : Tendsto (fun n ↦ α 0 1 (twoAgentProbeState (oscProbeSeq (Real.pi / 2) n)
      (hd₁_mem n))) atTop (𝓝 (α 0 1 x₀)) :=
    ((hα.continuous 0 1).tendsto x₀).comp (tendsto_twoAgentProbeState_zero hd₁_mem hd₁_lim)
  have hlim₂ : Tendsto (fun n ↦ α 0 1 (twoAgentProbeState (oscProbeSeq (3 * Real.pi / 2) n)
      (hd₂_mem n))) atTop (𝓝 (α 0 1 x₀)) :=
    ((hα.continuous 0 1).tendsto x₀).comp (tendsto_twoAgentProbeState_zero hd₂_mem hd₂_lim)
  have h75 : (0.75 : ℝ) = α 0 1 x₀ := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ by
      rw [hrel _ (hd₁_mem n) (hd₁_pos n).ne', hsin₁ n, Real.sin_pi_div_two]; norm_num)
    hlim₁
  have h25 : (0.25 : ℝ) = α 0 1 x₀ := tendsto_nhds_unique
    (tendsto_const_nhds.congr fun n ↦ by
      rw [hrel _ (hd₂_mem n) (hd₂_pos n).ne', hsin₂ n,
        show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]; norm_num)
    hlim₂
  linarith

end Papers.arxiv_2409_10809
