module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "Direct sum theorems beyond
   query complexity", arXiv:2408.15570v1, https://arxiv.org/abs/2408.15570, DOI:
   https://doi.org/10.1109/ISIT63088.2025.11195428. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15570.ClassicalDefs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Randomized Classical Oracle Algorithms and Combinators

This module defines randomized classical adaptive oracle algorithms `ClassicalAlg` with arbitrary
Borel probability spaces of private randomness, proves Fact 3 (continuity of expected query cost
and standard deviation in the input distribution `μ`), Markov and Chebyshev query-count tail
bounds, and the mixture, truncation, and `n`-fold independent repetition combinators.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter MeasureTheory Topology
open scoped ENNReal NNReal

universe u v v' w

private theorem cont_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | @insert i s hi ih =>
    have hstep : Continuous fun a ↦ f i a + ∑ j ∈ s, f j a :=
      Continuous.add (hf i (mem_insert_self i s)) (ih fun j hj ↦ hf j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using hstep

private theorem measure_sum_apply_aux {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [sum_insert ha, ih]

/-! ### Randomized Classical Oracle Algorithms (with Arbitrary Borel Private Randomness) -/

/-- A randomized classical adaptive oracle algorithm `π` making at most `bound < ∞` oracle queries
(`Technical.tex:3`), equipped with an arbitrary Borel probability space `(Seed, law)` of private
randomness (covering both discrete coins, continuous `[0, 1]` random variables, and privately
sampled parameters `θ̃^{n-1} ~ μ^{n-1}`). -/
structure ClassicalAlg (X Y Out : Type*) [Fintype Y] [MeasurableSpace Out] where
  /-- Finite upper bound on the number of oracle queries across all random seeds. -/
  bound : ℕ
  /-- Sample space of private classical randomness. -/
  Seed : Type w
  /-- Measurable-space structure on `Seed`. -/
  instMeas : MeasurableSpace Seed
  /-- Probability distribution of the private randomness. -/
  law : @ProbabilityMeasure Seed instMeas
  /-- Deterministic adaptive decision tree selected by random seed `r`. -/
  tree : Seed → OracleTree X Y Out
  /-- Every execution terminates within `bound` oracle calls. -/
  depth_le : ∀ r, (tree r).depth ≤ bound
  /-- Every query-branching skeleton fiber is measurable. -/
  measurableSet_skeleton : ∀ s : OracleTree X Y Unit,
    @MeasurableSet Seed instMeas {r | (tree r).skeleton = s}
  /-- Every root-to-leaf output map `r ↦ (tree r).outputOr o₀ ys` is measurable. -/
  measurable_outputOr : ∀ (o₀ : Out) (ys : List Y),
    @Measurable Seed Out instMeas _ (fun r ↦ (tree r).outputOr o₀ ys)

attribute [instance] ClassicalAlg.instMeas

/-- Universe-aligned classical algorithm type for oracle problems on `(Θ, X, Y)`. -/
abbrev OracleAlg (_Θ : Type u) (X : Type v) (Y : Type v') (Out : Type*)
    [Fintype Y] [MeasurableSpace Out] :=
  ClassicalAlg.{max u v v'} X Y Out

/-- Universe-aligned `n`-oracle classical algorithm type for oracle problems on `(Θ, X, Y)`. -/
abbrev OracleAlgN (_Θ : Type u) (X : Type v) (Y : Type v') (Out : Type*) (n : ℕ)
    [Fintype Y] [MeasurableSpace Out] :=
  ClassicalAlg.{max u v v'} (Fin n × X) Y (Fin n → Out)

namespace ClassicalAlg

section Metrics

variable {Θ X Y Out : Type*} [TopologicalSpace Θ] [Fintype X] [Fintype Y]
  [MeasurableSpace Out]

/-- Worst-case number of oracle queries `|π| = min {k ∈ ℕ | ∀ r, depth(π_r) ≤ k}`
(`Preliminaries.tex:12`, `Technical.tex:3`). -/
@[expose] noncomputable def worstCost (π : ClassicalAlg.{w} X Y Out) : ℕ :=
  sInf {k : ℕ | ∀ r, (π.tree r).depth ≤ k}

omit [Fintype X] in
theorem depth_le_worstCost (π : ClassicalAlg.{w} X Y Out) (r : π.Seed) :
    (π.tree r).depth ≤ π.worstCost :=
  Nat.sInf_mem (s := {k : ℕ | ∀ r, (π.tree r).depth ≤ k}) ⟨π.bound, π.depth_le⟩ r

omit [Fintype X] in
theorem worstCost_le_iff (π : ClassicalAlg.{w} X Y Out) {k : ℕ} :
    π.worstCost ≤ k ↔ ∀ r, (π.tree r).depth ≤ k :=
  ⟨fun hk r ↦ (π.depth_le_worstCost r).trans hk, fun h ↦ Nat.sInf_le h⟩

omit [Fintype X] in
theorem worstCost_le_bound (π : ClassicalAlg.{w} X Y Out) :
    π.worstCost ≤ π.bound :=
  π.worstCost_le_iff.mpr π.depth_le

/-- Probability `Pr_θ(π finishes at the k-th step)` averaged over `π`'s private randomness. -/
noncomputable def stepProb (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (θ : Θ) (k : ℕ) : ℝ :=
  ∑ s ∈ OracleTree.skeletonsLe π.bound,
    (π.law : Measure π.Seed).real {r | (π.tree r).skeleton = s} * s.stepProb N θ k

/-- Pointwise decomposition of `(π.tree r).stepProb` over skeletons of depth `≤ bound`. -/
theorem integral_stepProb_eq (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (θ : Θ) (k : ℕ) :
    ∫ r, (π.tree r).stepProb N θ k ∂(π.law : Measure π.Seed) = π.stepProb N θ k := by
  classical
  have hpt : ∀ r : π.Seed, (π.tree r).stepProb N θ k =
      ∑ s ∈ OracleTree.skeletonsLe π.bound,
        ({r' : π.Seed | (π.tree r').skeleton = s}).indicator
          (fun _ ↦ s.stepProb N θ k) r := fun r ↦ by
    have hmem : (π.tree r).skeleton ∈ OracleTree.skeletonsLe π.bound :=
      (OracleTree.mem_skeletonsLe_iff π.bound _).mpr (by simpa using π.depth_le r)
    rw [Finset.sum_eq_single ((π.tree r).skeleton)]
    · simp [OracleTree.stepProb_skeleton]
    · intro s _ hs; simp [Set.indicator_of_notMem, Ne.symm hs]
    · intro hnot; exact absurd hmem hnot
  simp_rw [hpt]
  rw [integral_finsetSum _ fun s _ ↦
    (integrable_const _).indicator (π.measurableSet_skeleton s)]
  unfold stepProb
  refine sum_congr rfl fun s _ ↦ ?_
  rw [integral_indicator_const _ (π.measurableSet_skeleton s), smul_eq_mul]

/-- `θ ↦ Pr_θ(π finishes at step k)` is continuous on `Θ` (`Technical.tex:23`). -/
theorem continuous_stepProb (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) (k : ℕ) :
    Continuous fun θ ↦ π.stepProb N θ k :=
  cont_finset_sum _ _ fun s _ ↦ continuous_const.mul (s.continuous_stepProb N k)

/-- Pointwise expected query cost `E_θ[π] = ∑_{k ≤ bound} k · Pr_θ(π finishes at step k)`. -/
@[expose] noncomputable def expectedCostAt (π : ClassicalAlg.{w} X Y Out)
  (N : ClassicalOracle Θ X Y)
    (θ : Θ) : ℝ :=
  ∑ k ∈ range (π.bound + 1), (k : ℝ) * π.stepProb N θ k

/-- Pointwise expected squared query cost `E_θ[π^2]`. -/
@[expose] noncomputable def expectedSqCostAt (π : ClassicalAlg.{w} X Y Out)
  (N : ClassicalOracle Θ X Y)
    (θ : Θ) : ℝ :=
  ∑ k ∈ range (π.bound + 1), (k : ℝ) ^ 2 * π.stepProb N θ k

theorem expectedSqCostAt_eq_sum (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (θ : Θ) :
    π.expectedSqCostAt N θ = ∑ k ∈ range (π.bound + 1), (k : ℝ) ^ 2 * π.stepProb N θ k := rfl

omit [TopologicalSpace Θ] [Fintype X] in
/-- Any tree functional depending only on `t.skeleton` is integrable over `π.law`. -/
theorem integrable_tree_of_skeleton [Finite X] (π : ClassicalAlg.{w} X Y Out)
    (f : OracleTree X Y Out → ℝ) (g : OracleTree X Y Unit → ℝ)
    (hfg : ∀ t, f t = g t.skeleton) :
    Integrable (fun r ↦ f (π.tree r)) (π.law : Measure π.Seed) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have heq : (fun r ↦ f (π.tree r)) = fun r ↦
      ∑ s ∈ OracleTree.skeletonsLe π.bound,
        ({r' : π.Seed | (π.tree r').skeleton = s}).indicator (fun _ ↦ g s) r := by
    ext r
    rw [Finset.sum_eq_single (π.tree r).skeleton]
    · simp [hfg]
    · intro s _ hs; simp [Set.indicator_of_notMem, Ne.symm hs]
    · intro hn
      exact absurd ((OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π.depth_le r)) hn
  rw [heq]
  exact integrable_finsetSum _ fun s _ ↦ (integrable_const _).indicator (π.measurableSet_skeleton s)

theorem integral_expectedCost_eq (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (θ : Θ) :
    ∫ r, (π.tree r).expectedCost N θ ∂(π.law : Measure π.Seed) = π.expectedCostAt N θ := by
  have hpt : ∀ r, (π.tree r).expectedCost N θ =
      ∑ k ∈ range (π.bound + 1), (k : ℝ) * (π.tree r).stepProb N θ k :=
    fun r ↦ (π.tree r).expectedCost_eq_sum_stepProb N θ (π.depth_le r)
  have hint : ∀ k : ℕ, Integrable (fun r ↦ (π.tree r).stepProb N θ k) (π.law : Measure π.Seed) :=
    fun k ↦ π.integrable_tree_of_skeleton (fun t ↦ t.stepProb N θ k)
      (fun s ↦ s.stepProb N θ k) (fun t ↦ (t.stepProb_skeleton N θ k).symm)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ ↦ (hint k).const_mul _]
  unfold expectedCostAt
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, π.integral_stepProb_eq]

theorem integral_expectedSqCost_eq (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (θ : Θ) :
    ∫ r, (π.tree r).expectedSqCost N θ ∂(π.law : Measure π.Seed) = π.expectedSqCostAt N θ := by
  have hpt : ∀ r, (π.tree r).expectedSqCost N θ =
      ∑ k ∈ range (π.bound + 1), (k : ℝ) ^ 2 * (π.tree r).stepProb N θ k :=
    fun r ↦ (π.tree r).expectedSqCost_eq_sum_stepProb N θ (π.depth_le r)
  have hint : ∀ k : ℕ, Integrable (fun r ↦ (π.tree r).stepProb N θ k) (π.law : Measure π.Seed) :=
    fun k ↦ π.integrable_tree_of_skeleton (fun t ↦ t.stepProb N θ k)
      (fun s ↦ s.stepProb N θ k) (fun t ↦ (t.stepProb_skeleton N θ k).symm)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ ↦ (hint k).const_mul _]
  unfold expectedSqCostAt
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, π.integral_stepProb_eq]

theorem continuous_expectedCostAt (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) :
    Continuous fun θ ↦ π.expectedCostAt N θ :=
  cont_finset_sum _ _ fun k _ ↦ continuous_const.mul (π.continuous_stepProb N k)

theorem continuous_expectedSqCostAt (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) :
    Continuous fun θ ↦ π.expectedSqCostAt N θ :=
  cont_finset_sum _ _ fun k _ ↦ continuous_const.mul (π.continuous_stepProb N k)

theorem expectedCostAt_nonneg (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (θ : Θ) : 0 ≤ π.expectedCostAt N θ := by
  rw [← π.integral_expectedCost_eq]
  exact integral_nonneg fun r ↦ (π.tree r).expectedCost_nonneg N θ

theorem expectedCostAt_le_worstCost (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (θ : Θ) : π.expectedCostAt N θ ≤ π.worstCost := by
  rw [← π.integral_expectedCost_eq]
  calc ∫ r, (π.tree r).expectedCost N θ ∂(π.law : Measure π.Seed)
      ≤ ∫ _, (π.worstCost : ℝ) ∂(π.law : Measure π.Seed) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun r ↦
          (π.tree r).expectedCost_nonneg N θ) (integrable_const _)
          (Eventually.of_forall fun r ↦ ((π.tree r).expectedCost_le_depth N θ).trans
            (Nat.cast_le.mpr (π.depth_le_worstCost r)))
    _ = π.worstCost := by simp

/-- Expected number of oracle calls `E_μ[π] = ∫ θ, E_θ[π] dμ` under input distribution `μ`. -/
@[expose] noncomputable def expectedCost [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) : ℝ :=
  ∫ θ, π.expectedCostAt N θ ∂(μ : Measure Θ)

theorem expectedCost_eq_integral [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) :
    π.expectedCost N μ = ∫ θ, π.expectedCostAt N θ ∂(μ : Measure Θ) := rfl

/-- Expected squared number of oracle calls `E_μ[π^2] = ∫ θ, E_θ[π^2] dμ`. -/
@[expose] noncomputable def expectedSqCost [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) : ℝ :=
  ∫ θ, π.expectedSqCostAt N θ ∂(μ : Measure Θ)

theorem expectedSqCost_eq_integral [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) :
    π.expectedSqCost N μ = ∫ θ, π.expectedSqCostAt N θ ∂(μ : Measure Θ) := rfl

/-- Variance `σ^2(π, μ) = E_μ[π^2] - E_μ[π]^2` (`Technical.tex:32`). -/
@[expose] noncomputable def varianceCost [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) : ℝ :=
  π.expectedSqCost N μ - π.expectedCost N μ ^ 2

theorem varianceCost_eq_sub [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) :
    π.varianceCost N μ = π.expectedSqCost N μ - π.expectedCost N μ ^ 2 := rfl

/-- Standard deviation `σ(π, μ) = √(E_μ[π^2] - E_μ[π]^2)` (`Technical.tex:20, 32`). -/
@[expose] noncomputable def stdDev [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) : ℝ :=
  Real.sqrt (π.varianceCost N μ)

theorem expectedCost_nonneg [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) :
    0 ≤ π.expectedCost N μ :=
  integral_nonneg fun θ ↦ π.expectedCostAt_nonneg N θ

theorem expectedCost_le_worstCost [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) :
    π.expectedCost N μ ≤ π.worstCost := by
  unfold expectedCost
  calc ∫ θ, π.expectedCostAt N θ ∂(μ : Measure Θ)
      ≤ ∫ _, (π.worstCost : ℝ) ∂(μ : Measure Θ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun θ ↦ π.expectedCostAt_nonneg N θ)
          (integrable_const _)
          (Eventually.of_forall fun θ ↦ π.expectedCostAt_le_worstCost N θ)
    _ = π.worstCost := by simp

theorem expectedCost_dirac [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) (θ₀ : Θ) :
    π.expectedCost N (diracProb θ₀) = π.expectedCostAt N θ₀ := by
  rw [expectedCost_eq_integral, coe_diracProb]
  exact integral_dirac (π.expectedCostAt N) θ₀

theorem sum_stepProb_alg (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) (θ : Θ) :
    ∑ k ∈ range (π.bound + 1), π.stepProb N θ k = 1 := by
  unfold stepProb
  rw [sum_comm]
  calc ∑ s ∈ OracleTree.skeletonsLe π.bound,
        ∑ k ∈ range (π.bound + 1),
          (π.law : Measure π.Seed).real {r | (π.tree r).skeleton = s} * s.stepProb N θ k
      = ∑ s ∈ OracleTree.skeletonsLe π.bound,
          (π.law : Measure π.Seed).real {r | (π.tree r).skeleton = s} := by
        refine sum_congr rfl fun s hs ↦ ?_
        rw [← mul_sum, s.sum_stepProb N θ ((OracleTree.mem_skeletonsLe_iff _ _).mp hs), mul_one]
    _ = 1 := by
        let S : Finset (OracleTree X Y Unit) := OracleTree.skeletonsLe π.bound
        have hdisj : (S : Set (OracleTree X Y Unit)).PairwiseDisjoint
            (fun s ↦ {r : π.Seed | (π.tree r).skeleton = s}) :=
          fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
        rw [← measureReal_biUnion_finset (μ := (π.law : Measure π.Seed)) hdisj
          (fun s _ ↦ π.measurableSet_skeleton s)]
        have huniv : (⋃ s ∈ OracleTree.skeletonsLe π.bound,
            {r : π.Seed | (π.tree r).skeleton = s}) = Set.univ := by
          ext r
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact ⟨(π.tree r).skeleton,
            (OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π.depth_le r), rfl⟩
        rw [huniv]
        simp [Measure.real]

theorem stepProb_alg_nonneg (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (θ : Θ) (k : ℕ) : 0 ≤ π.stepProb N θ k :=
  sum_nonneg fun s _ ↦ mul_nonneg measureReal_nonneg (s.stepProb_nonneg N θ k)

theorem varianceCost_nonneg [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) :
    0 ≤ π.varianceCost N μ := by
  let m := π.expectedCost N μ
  have hint_k : ∀ k : ℕ, Integrable (fun θ ↦ π.stepProb N θ k) (μ : Measure Θ) :=
    fun k ↦ (π.continuous_stepProb N k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnn : 0 ≤ ∑ k ∈ range (π.bound + 1),
      ((k : ℝ) - m) ^ 2 * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) :=
    sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _)
      (integral_nonneg fun θ ↦ π.stepProb_alg_nonneg N θ k)
  have h1 : ∑ k ∈ range (π.bound + 1), ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) = 1 := by
    rw [← integral_finsetSum _ fun k _ ↦ hint_k k]
    simp [π.sum_stepProb_alg N]
  have h2 : ∑ k ∈ range (π.bound + 1), (k : ℝ) * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) = m := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul _]
    rfl
  have h3 : ∑ k ∈ range (π.bound + 1),
      (k : ℝ) ^ 2 * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) = π.expectedSqCost N μ := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul _]
    rfl
  have hexp : ∑ k ∈ range (π.bound + 1),
      ((k : ℝ) - m) ^ 2 * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) = π.varianceCost N μ := by
    have hlin : ∀ k : ℕ, ((k : ℝ) - m) ^ 2 * (∫ θ, π.stepProb N θ k ∂(μ : Measure Θ)) =
        (k : ℝ) ^ 2 * (∫ θ, π.stepProb N θ k ∂(μ : Measure Θ)) -
          2 * m * ((k : ℝ) * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ)) +
          m ^ 2 * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) := fun k ↦ by ring
    simp_rw [hlin, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, h3]
    unfold varianceCost
    ring
  linarith

private theorem integral_seed_tailProb_eq (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (θ : Θ) (B : ℕ) :
    ∫ r, (π.tree r).tailProb N θ B ∂(π.law : Measure π.Seed) =
      ∑ k ∈ (range (π.bound + 1)).filter (B < ·), π.stepProb N θ k := by
  have hpt : ∀ r, (π.tree r).tailProb N θ B =
      ∑ k ∈ (range (π.bound + 1)).filter (B < ·), (π.tree r).stepProb N θ k :=
    fun r ↦ (π.tree r).tailProb_eq_sum_range N θ B (π.depth_le r)
  have hint_r : ∀ k : ℕ,
      Integrable (fun r ↦ (π.tree r).stepProb N θ k) (π.law : Measure π.Seed) :=
    fun k ↦ π.integrable_tree_of_skeleton (fun t ↦ t.stepProb N θ k)
      (fun s ↦ s.stepProb N θ k) (fun t ↦ (t.stepProb_skeleton N θ k).symm)
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ ↦ hint_r k]
  exact sum_congr rfl fun k _ ↦ π.integral_stepProb_eq N θ k

/-- Markov / Chebyshev tail inequality for the query count of `π` under `μ`:
for any `c > 0`, `∫ θ, Pr_θ(cost(π) ≥ E_μ[π] + c) dμ ≤ σ^2(π, μ) / c^2`. -/
theorem integral_tailProb_le_variance_div_sq [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ)
    {B : ℕ} {c : ℝ} (hc : 0 < c) (hBc : π.expectedCost N μ + c ≤ (B : ℝ) + 1) :
    ∫ θ, (∫ r, (π.tree r).tailProb N θ B ∂(π.law : Measure π.Seed)) ∂(μ : Measure Θ) ≤
      π.varianceCost N μ / c ^ 2 := by
  let m := π.expectedCost N μ
  have hint_k : ∀ k : ℕ, Integrable (fun θ ↦ π.stepProb N θ k) (μ : Measure Θ) :=
    fun k ↦ (π.continuous_stepProb N k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [π.integral_seed_tailProb_eq N _ B]
  rw [integral_finsetSum _ fun k _ ↦ hint_k k, le_div_iff₀ (sq_pos_of_pos hc), mul_comm, mul_sum]
  have hle_filter : ∑ k ∈ (range (π.bound + 1)).filter (B < ·),
      c ^ 2 * (∫ θ, π.stepProb N θ k ∂(μ : Measure Θ)) ≤
      ∑ k ∈ range (π.bound + 1), ((k : ℝ) - m) ^ 2 * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) := by
    refine le_trans (sum_le_sum fun k hk ↦ ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦
        mul_nonneg (sq_nonneg _) (integral_nonneg fun θ ↦ π.stepProb_alg_nonneg N θ k))
    have hBk : (B : ℝ) + 1 ≤ (k : ℝ) := by
      have := (mem_filter.mp hk).2
      exact_mod_cast Nat.succ_le_of_lt this
    have hck : c ≤ (k : ℝ) - m := by linarith
    exact mul_le_mul_of_nonneg_right (by nlinarith)
      (integral_nonneg fun θ ↦ π.stepProb_alg_nonneg N θ k)
  refine hle_filter.trans_eq ?_
  have h1 : ∑ k ∈ range (π.bound + 1), ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) = 1 := by
    rw [← integral_finsetSum _ fun k _ ↦ hint_k k]
    simp [π.sum_stepProb_alg N]
  have h2 : ∑ k ∈ range (π.bound + 1), (k : ℝ) * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) = m := by
    simp_rw [← integral_const_mul, ← integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul _]; rfl
  have h3 : ∑ k ∈ range (π.bound + 1),
      (k : ℝ) ^ 2 * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) = π.expectedSqCost N μ := by
    simp_rw [← integral_const_mul, ← integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul _]; rfl
  have hlin : ∀ k : ℕ, ((k : ℝ) - m) ^ 2 * (∫ θ, π.stepProb N θ k ∂(μ : Measure Θ)) =
      (k : ℝ) ^ 2 * (∫ θ, π.stepProb N θ k ∂(μ : Measure Θ)) -
        2 * m * ((k : ℝ) * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ)) +
        m ^ 2 * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) := fun k ↦ by ring
  simp_rw [hlin, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, h3]
  unfold varianceCost
  ring

/-- Markov inequality for query tail: `∫ θ, Pr_θ(cost(π) > B) dμ ≤ E_μ[π] / (B + 1)`. -/
theorem integral_tailProb_le_expectedCost_div [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ)
    (B : ℕ) :
    ∫ θ, (∫ r, (π.tree r).tailProb N θ B ∂(π.law : Measure π.Seed)) ∂(μ : Measure Θ) ≤
      π.expectedCost N μ / ((B : ℝ) + 1) := by
  have hint_k : ∀ k : ℕ, Integrable (fun θ ↦ π.stepProb N θ k) (μ : Measure Θ) :=
    fun k ↦ (π.continuous_stepProb N k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [π.integral_seed_tailProb_eq N _ B]
  rw [integral_finsetSum _ fun k _ ↦ hint_k k, le_div_iff₀ (by positivity), mul_comm, mul_sum]
  calc ∑ k ∈ (range (π.bound + 1)).filter (B < ·),
        ((B : ℝ) + 1) * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ)
      ≤ ∑ k ∈ (range (π.bound + 1)).filter (B < ·),
          (k : ℝ) * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) := by
        refine sum_le_sum fun k hk ↦ ?_
        have hBk : (B : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (mem_filter.mp hk).2
        exact mul_le_mul_of_nonneg_right hBk
          (integral_nonneg fun θ ↦ π.stepProb_alg_nonneg N θ k)
    _ ≤ ∑ k ∈ range (π.bound + 1),
          (k : ℝ) * ∫ θ, π.stepProb N θ k ∂(μ : Measure Θ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦
          mul_nonneg (Nat.cast_nonneg k)
            (integral_nonneg fun θ ↦ π.stepProb_alg_nonneg N θ k)
    _ = π.expectedCost N μ := by
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum _ fun k _ ↦ (hint_k k).const_mul _]
        rfl

/-- **Fact 3 (expectation)** (`Technical.tex:19–21`, `Fact_conti_expe`): For any classical oracle
algorithm `π`, `μ ↦ E_μ[π]` is continuous with respect to `μ ∈ P(Θ)`. -/
theorem fact_continuous_expectedCost [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) :
    Continuous fun μ : ProbabilityMeasure Θ ↦ π.expectedCost N μ :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨fun θ ↦ π.expectedCostAt N θ, π.continuous_expectedCostAt N⟩ : C(Θ, ℝ))

/-- **Fact 3 (standard deviation)** (`Technical.tex:19–21`, `Fact_conti_expe`): For any classical
oracle algorithm `π`, `μ ↦ σ(π, μ)` is continuous with respect to `μ ∈ P(Θ)`. -/
theorem fact_continuous_stdDev [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) :
    Continuous fun μ : ProbabilityMeasure Θ ↦ π.stdDev N μ := by
  have hsq : Continuous fun μ : ProbabilityMeasure Θ ↦ π.expectedSqCost N μ :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun θ ↦ π.expectedSqCostAt N θ, π.continuous_expectedSqCostAt N⟩ : C(Θ, ℝ))
  exact Real.continuous_sqrt.comp (hsq.sub ((π.fact_continuous_expectedCost N).pow 2))

/-- Error probability `Pr_θ(π_out ∉ F_θ)` at parameter `θ`. -/
@[expose] noncomputable def errorProbAt (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) : ℝ :=
  ∫ r, (π.tree r).errorProb N F θ ∂(π.law : Measure π.Seed)

omit [Fintype X] in
theorem errorProbAt_eq_integral (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) :
    π.errorProbAt N F θ = ∫ r, (π.tree r).errorProb N F θ ∂(π.law : Measure π.Seed) := rfl

/-- Distributional error probability `Pr_{θ ~ μ}(π_out ∉ F_θ)`. -/
@[expose] noncomputable def distErrorProb [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (F : Θ → Set Out) (μ : ProbabilityMeasure Θ) : ℝ :=
  ∫ θ, π.errorProbAt N F θ ∂(μ : Measure Θ)

omit [Fintype X] in
theorem distErrorProb_eq_integral [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (F : Θ → Set Out) (μ : ProbabilityMeasure Θ) :
    π.distErrorProb N F μ = ∫ θ, π.errorProbAt N F θ ∂(μ : Measure Θ) := rfl

omit [Fintype X] in
/-- Joint measurability of `(r, θ) ↦ (π.tree r).errorProb N F θ` when `{(θ, o) | o ∈ F θ}` is
measurable and `Out` is nonempty. -/
theorem measurable_tree_errorProb [Finite X] [MeasurableSpace Θ] [BorelSpace Θ] [Nonempty Out]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) {F : Θ → Set Out}
    (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1}) :
    Measurable fun p : π.Seed × Θ ↦ (π.tree p.1).errorProb N F p.2 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨o₀⟩ := ‹Nonempty Out›
  have hpt : (fun p : π.Seed × Θ ↦ (π.tree p.1).errorProb N F p.2) = fun p ↦
      ∑ s ∈ OracleTree.skeletonsLe π.bound,
        (if (π.tree p.1).skeleton = s then (1 : ℝ) else 0) *
          (s.leafPaths.map fun ys ↦
            s.pathProb N p.2 ys *
              (if (π.tree p.1).outputOr o₀ ys ∈ F p.2 then (0 : ℝ) else 1)).sum := by
    ext ⟨r, θ⟩
    have hmem : (π.tree r).skeleton ∈ OracleTree.skeletonsLe π.bound :=
      (OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π.depth_le r)
    rw [Finset.sum_eq_single (π.tree r).skeleton]
    · simp only [↓reduceIte, one_mul]
      exact (π.tree r).errorProb_eq_leafPaths_sum N F θ o₀
    · intro s _ hs; simp [Ne.symm hs]
    · intro hn; exact absurd hmem hn
  rw [hpt]
  refine Finset.measurable_sum _ fun s _ ↦ ?_
  have hsk : Measurable fun p : π.Seed × Θ ↦ if (π.tree p.1).skeleton = s then (1 : ℝ) else 0 :=
    (measurable_const.piecewise ((π.measurableSet_skeleton s).preimage measurable_fst)
      measurable_const)
  refine hsk.mul ?_
  have hlist : ∀ L : List (List Y),
      Measurable fun p : π.Seed × Θ ↦
        (L.map fun ys ↦ s.pathProb N p.2 ys *
          (if (π.tree p.1).outputOr o₀ ys ∈ F p.2 then (0 : ℝ) else 1)).sum := by
    intro L
    induction L with
    | nil => exact measurable_const
    | cons ys L ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp : Measurable fun p : π.Seed × Θ ↦ s.pathProb N p.2 ys :=
        (s.continuous_pathProb N ys).measurable.comp measurable_snd
      have hset : MeasurableSet {p : π.Seed × Θ | (π.tree p.1).outputOr o₀ ys ∈ F p.2} :=
        hF.preimage (measurable_snd.prodMk ((π.measurable_outputOr o₀ ys).comp measurable_fst))
      exact (hp.mul (measurable_const.piecewise hset measurable_const)).add ih
  exact hlist s.leafPaths

omit [Fintype X] in
theorem integrable_tree_errorProb_seed [Finite X] [MeasurableSpace Θ] [BorelSpace Θ] [Nonempty Out]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) {F : Θ → Set Out}
    (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1}) (θ : Θ) :
    Integrable (fun r ↦ (π.tree r).errorProb N F θ) (π.law : Measure π.Seed) := by
  refine Integrable.of_bound
    (((π.measurable_tree_errorProb N hF).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    1 (Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg ((π.tree r).errorProb_nonneg N F θ)]
  exact (π.tree r).errorProb_le_one N F θ

omit [Fintype X] in
theorem integrable_errorProbAt [Finite X] [MeasurableSpace Θ] [BorelSpace Θ] [Nonempty Out]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) {F : Θ → Set Out}
    (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1}) (μ : ProbabilityMeasure Θ) :
    Integrable (fun θ ↦ π.errorProbAt N F θ) (μ : Measure Θ) := by
  have hprod : Integrable (fun p : π.Seed × Θ ↦ (π.tree p.1).errorProb N F p.2)
      ((π.law : Measure π.Seed).prod (μ : Measure Θ)) :=
    Integrable.of_bound (π.measurable_tree_errorProb N hF).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg ((π.tree p.1).errorProb_nonneg N F p.2)]
        exact (π.tree p.1).errorProb_le_one N F p.2)
  exact hprod.integral_prod_right

omit [Fintype X] in
theorem errorProbAt_nonneg (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) : 0 ≤ π.errorProbAt N F θ :=
  integral_nonneg fun r ↦ (π.tree r).errorProb_nonneg N F θ

omit [Fintype X] in
theorem errorProbAt_le_one (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) : π.errorProbAt N F θ ≤ 1 := by
  unfold errorProbAt
  calc ∫ r, (π.tree r).errorProb N F θ ∂(π.law : Measure π.Seed)
      ≤ ∫ _, (1 : ℝ) ∂(π.law : Measure π.Seed) :=
        integral_mono_of_nonneg (Eventually.of_forall fun r ↦ (π.tree r).errorProb_nonneg N F θ)
          (integrable_const 1) (Eventually.of_forall fun r ↦ (π.tree r).errorProb_le_one N F θ)
    _ = 1 := by simp

omit [Fintype X] in
theorem distErrorProb_nonneg [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (F : Θ → Set Out) (μ : ProbabilityMeasure Θ) :
    0 ≤ π.distErrorProb N F μ :=
  integral_nonneg fun θ ↦ π.errorProbAt_nonneg N F θ

omit [Fintype X] in
theorem distErrorProb_le_of_forall [MeasurableSpace Θ] (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (F : Θ → Set Out) (μ : ProbabilityMeasure Θ) {ε : ℝ}
    (h : ∀ θ, π.errorProbAt N F θ ≤ ε) :
    π.distErrorProb N F μ ≤ ε := by
  unfold distErrorProb
  calc ∫ θ, π.errorProbAt N F θ ∂(μ : Measure Θ)
      ≤ ∫ _, ε ∂(μ : Measure Θ) :=
        integral_mono_of_nonneg (Eventually.of_forall fun θ ↦ π.errorProbAt_nonneg N F θ)
          (integrable_const ε) (Eventually.of_forall h)
    _ = ε := by simp

end Metrics

section Combinators

variable {Θ X Y Out : Type*} [TopologicalSpace Θ] [Fintype X] [Fintype Y]
  [MeasurableSpace Out]

/-- Promote a deterministic `OracleTree` to a `ClassicalAlg` with trivial private randomness. -/
@[expose] noncomputable def ofTree (t : OracleTree X Y Out) : ClassicalAlg.{w} X Y Out where
  bound := t.depth
  Seed := PUnit
  instMeas := ⊤
  law := diracProb PUnit.unit
  tree _ := t
  depth_le _ := le_rfl
  measurableSet_skeleton _ := trivial
  measurable_outputOr _ _ _ _ := trivial

omit [Fintype X] in
@[simp] theorem bound_ofTree (t : OracleTree X Y Out) :
    (ofTree.{w} t).bound = t.depth := rfl

omit [Fintype X] in
@[simp] theorem tree_ofTree (t : OracleTree X Y Out) (r : (ofTree.{w} t).Seed) :
    (ofTree.{w} t).tree r = t := rfl

omit [Fintype X] in
@[simp]
theorem worstCost_ofTree (t : OracleTree X Y Out) :
    (ofTree.{w} t).worstCost = t.depth :=
  le_antisymm ((ofTree t).worstCost_le_iff.mpr fun _ ↦ le_rfl)
    ((ofTree t).depth_le_worstCost PUnit.unit)

@[simp]
theorem expectedCostAt_ofTree (t : OracleTree X Y Out) (N : ClassicalOracle Θ X Y) (θ : Θ) :
    (ofTree.{w} t).expectedCostAt N θ = t.expectedCost N θ := by
  rw [← (ofTree.{w} t).integral_expectedCost_eq]
  have hconst : (fun r : (ofTree.{w} t).Seed ↦ ((ofTree.{w} t).tree r).expectedCost N θ) =
      fun _ ↦ t.expectedCost N θ := rfl
  rw [hconst, integral_const, probReal_univ, one_smul]

omit [Fintype X] in
/-- Error probability of a deterministic algorithm `ofTree t` equals `t.errorProb`. -/
@[simp]
theorem errorProbAt_ofTree (t : OracleTree X Y Out) (N : ClassicalOracle Θ X Y)
    (F : Θ → Set Out) (θ : Θ) :
    (ofTree.{w} t).errorProbAt N F θ = t.errorProb N F θ := by
  unfold errorProbAt
  have hconst : (fun r : (ofTree.{w} t).Seed ↦ ((ofTree.{w} t).tree r).errorProb N F θ) =
      fun _ ↦ t.errorProb N F θ := rfl
  rw [hconst, integral_const, probReal_univ, one_smul]

/-- Zero-query constant algorithm immediately returning `o : Out`. -/
@[expose] noncomputable def const (o : Out) : ClassicalAlg.{w} X Y Out :=
  ofTree (.leaf o)

omit [Fintype X] in
theorem const_eq_ofTree (o : Out) : (const.{w} (X := X) (Y := Y) o) = ofTree (.leaf o) := rfl

@[simp] theorem expectedCostAt_const (o : Out) (N : ClassicalOracle Θ X Y) (θ : Θ) :
    (const.{w} (X := X) (Y := Y) o).expectedCostAt N θ = 0 := by
  simp [const]

@[simp] theorem expectedCost_const [MeasurableSpace Θ] (o : Out) (N : ClassicalOracle Θ X Y)
    (μ : ProbabilityMeasure Θ) :
    (const.{w} (X := X) (Y := Y) o).expectedCost N μ = 0 := by
  simp [expectedCost]

omit [Fintype X] in
theorem errorProbAt_const (o : Out) (N : ClassicalOracle Θ X Y) (F : Θ → Set Out) (θ : Θ)
    [Decidable (o ∈ F θ)] :
    (const.{w} (X := X) (Y := Y) o).errorProbAt N F θ = if o ∈ F θ then 0 else 1 := by
  rw [const, errorProbAt_ofTree, OracleTree.errorProb_leaf]

/-- Finite randomized mixture `π(ν_A)` selecting `π i` (`i : Fin m`) with weight `w i`
(`Appendix.tex:41`, `Proof_continuity.tex:15`). -/
@[expose] noncomputable def mixFin {m : ℕ} (π : Fin m → ClassicalAlg.{w} X Y Out)
    (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ClassicalAlg.{w} X Y Out := by
  let Sidx := ULift.{w} (Fin m)
  let mIdx : MeasurableSpace Sidx := ⊤
  have : MeasurableSingletonClass Sidx := ⟨fun _ ↦ trivial⟩
  let lawIdx : ProbabilityMeasure Sidx :=
    ⟨∑ i : Fin m, ENNReal.ofReal (w i) • Measure.dirac (ULift.up i), by
      refine ⟨?_⟩
      rw [measure_sum_apply_aux]
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw0 i, hw1, ENNReal.ofReal_one]⟩
  let Sprod := ∀ i : Fin m, (π i).Seed
  let _ : MeasurableSpace Sprod := MeasurableSpace.pi
  let lawProd : ProbabilityMeasure Sprod :=
    ⟨Measure.pi fun i ↦ ((π i).law : Measure _), inferInstance⟩
  exact
    { bound := univ.sup fun i ↦ (π i).bound
      Seed := Sidx × Sprod
      instMeas := inferInstance
      law := ⟨(lawIdx : Measure Sidx).prod (lawProd : Measure Sprod), inferInstance⟩
      tree := fun p ↦ (π p.1.down).tree (p.2 p.1.down)
      depth_le := fun p ↦ ((π p.1.down).depth_le _).trans
        (Finset.le_sup (f := fun i ↦ (π i).bound) (mem_univ p.1.down))
      measurableSet_skeleton := fun s ↦ by
        have heq : {p : Sidx × Sprod | ((π p.1.down).tree (p.2 p.1.down)).skeleton = s} =
            ⋃ i : Fin m, ({ULift.up i} : Set Sidx) ×ˢ
              {rs : Sprod | ((π i).tree (rs i)).skeleton = s} := by
          ext ⟨⟨j⟩, rs⟩
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
          exact ⟨fun h ↦ ⟨j, rfl, h⟩, fun ⟨_, hij, h⟩ ↦ by cases hij; exact h⟩
        rw [heq]
        exact MeasurableSet.iUnion fun i ↦
          (measurableSet_singleton _).prod
            (((π i).measurableSet_skeleton s).preimage (measurable_pi_apply i))
      measurable_outputOr := fun o₀ ys ↦ by
        intro E hE
        have heq : (fun p : Sidx × Sprod ↦
            ((π p.1.down).tree (p.2 p.1.down)).outputOr o₀ ys) ⁻¹' E =
            ⋃ i : Fin m, ({ULift.up i} : Set Sidx) ×ˢ
              {rs : Sprod | ((π i).tree (rs i)).outputOr o₀ ys ∈ E} := by
          ext ⟨⟨j⟩, rs⟩
          simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff,
            Set.mem_ofPred_eq]
          exact ⟨fun h ↦ ⟨j, rfl, h⟩, fun ⟨_, hij, h⟩ ↦ by cases hij; exact h⟩
        rw [heq]
        exact MeasurableSet.iUnion fun i ↦
          (measurableSet_singleton _).prod
            (hE.preimage (((π i).measurable_outputOr o₀ ys).comp (measurable_pi_apply i))) }

omit [Fintype X] in
/-- Integral against `(mixFin π w).law` of a branchwise integrable function. -/
private theorem integral_mixFin {m : ℕ} (π : Fin m → ClassicalAlg.{w} X Y Out)
    (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (g : OracleTree X Y Out → ℝ) {C : ℝ} (hbound : ∀ i r, ‖g ((π i).tree r)‖ ≤ C)
    (hint : ∀ i, Integrable (fun r ↦ g ((π i).tree r)) ((π i).law : Measure _)) :
    ∫ p, g ((mixFin π w hw0 hw1).tree p) ∂((mixFin π w hw0 hw1).law : Measure _) =
      ∑ i : Fin m, w i * ∫ r, g ((π i).tree r) ∂((π i).law : Measure _) := by
  let Sidx := ULift.{w} (Fin m)
  let mIdx : MeasurableSpace Sidx := ⊤
  have : MeasurableSingletonClass Sidx := ⟨fun _ ↦ trivial⟩
  let Sprod := ∀ i : Fin m, (π i).Seed
  let lawIdx : Measure Sidx := ∑ i : Fin m, ENNReal.ofReal (w i) • Measure.dirac (ULift.up i)
  let lawProd : Measure Sprod := Measure.pi fun i ↦ ((π i).law : Measure (π i).Seed)
  have : IsProbabilityMeasure lawProd := inferInstance
  have hint_coord : ∀ i : Fin m, Integrable (fun rs : Sprod ↦ g ((π i).tree (rs i))) lawProd :=
    fun i ↦ (MeasureTheory.measurePreserving_eval
      (fun j : Fin m ↦ ((π j).law : Measure (π j).Seed)) i
      |>.integrable_comp_of_integrable (g := fun r ↦ g ((π i).tree r)) (hint i))
  have hint_prod : Integrable (fun p : Sidx × Sprod ↦ g ((π p.1.down).tree (p.2 p.1.down)))
      (lawIdx.prod lawProd) := by
    have haesm : AEStronglyMeasurable
        (fun p : Sidx × Sprod ↦ g ((π p.1.down).tree (p.2 p.1.down))) (lawIdx.prod lawProd) := by
      have hsum_eq : (fun p : Sidx × Sprod ↦ g ((π p.1.down).tree (p.2 p.1.down))) = fun p ↦
          ∑ i : Fin m, (if p.1 = ULift.up i then (1 : ℝ) else 0) *
            g ((π i).tree (p.2 i)) := by
        ext ⟨⟨j⟩, rs⟩
        simp [ULift.up.injEq]
      rw [hsum_eq]
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
      have h1 : Measurable fun p : Sidx × Sprod ↦ if p.1 = ULift.up i then (1 : ℝ) else 0 :=
        measurable_const.piecewise ((show MeasurableSet ({ULift.up i} : Set Sidx) from trivial)
          |>.preimage measurable_fst) measurable_const
      have h2 : AEStronglyMeasurable (fun p : Sidx × Sprod ↦ g ((π i).tree (p.2 i)))
          (lawIdx.prod lawProd) :=
        (hint_coord i).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      exact h1.aestronglyMeasurable.mul h2
    have : IsFiniteMeasure lawIdx := ⟨by
      dsimp only [lawIdx]
      rw [measure_sum_apply_aux]
      simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.sum_lt_top.mpr fun i _ ↦ ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound haesm C (Eventually.of_forall fun p ↦ hbound p.1.down _)
  change ∫ p, g ((π p.1.down).tree (p.2 p.1.down)) ∂(lawIdx.prod lawProd) = _
  rw [integral_prod _ hint_prod]
  have heval : ∀ i : Fin m, ∫ rs, g ((π i).tree (rs i)) ∂lawProd =
      ∫ r, g ((π i).tree r) ∂((π i).law : Measure _) := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun j : Fin m ↦ ((π j).law : Measure (π j).Seed)) i
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
      (by simpa [hmp.map_eq] using (hint i).aestronglyMeasurable)]
  dsimp only [lawIdx]
  rw [integral_finsetSum_measure fun i _ ↦ by
    have : IsFiniteMeasure (ENNReal.ofReal (w i) • Measure.dirac (ULift.up i)) := ⟨by simp⟩
    exact Integrable.of_finite]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hw0 i), integral_dirac, smul_eq_mul, heval i]

theorem expectedCostAt_mixFin {m : ℕ} (π : Fin m → ClassicalAlg.{w} X Y Out)
    (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (N : ClassicalOracle Θ X Y) (θ : Θ) :
    (mixFin π w hw0 hw1).expectedCostAt N θ =
      ∑ i : Fin m, w i * (π i).expectedCostAt N θ := by
  rw [← (mixFin π w hw0 hw1).integral_expectedCost_eq]
  have hint : ∀ i, Integrable (fun r ↦ ((π i).tree r).expectedCost N θ)
      ((π i).law : Measure _) := by
    classical
    intro i
    have heq : (fun r ↦ ((π i).tree r).expectedCost N θ) = fun r ↦
        ∑ s ∈ OracleTree.skeletonsLe (π i).bound,
          ({r' | ((π i).tree r').skeleton = s}).indicator (fun _ ↦ s.expectedCost N θ) r := by
      ext r
      rw [Finset.sum_eq_single ((π i).tree r).skeleton]
      · simp [OracleTree.expectedCost_skeleton]
      · intro s _ hs; simp [Set.indicator_of_notMem, Ne.symm hs]
      · intro hn
        exact absurd ((OracleTree.mem_skeletonsLe_iff _ _).mpr
          (by simpa using (π i).depth_le r)) hn
    rw [heq]
    exact integrable_finsetSum _ fun s _ ↦
      (integrable_const _).indicator ((π i).measurableSet_skeleton s)
  rw [integral_mixFin π w hw0 hw1 (fun t ↦ t.expectedCost N θ)
    (C := ((univ.sup fun i ↦ (π i).bound : ℕ) : ℝ))
    (fun i r ↦ by
      rw [Real.norm_of_nonneg (((π i).tree r).expectedCost_nonneg N θ)]
      exact (((π i).tree r).expectedCost_le_depth N θ).trans
        (Nat.cast_le.mpr (((π i).depth_le r).trans
          (Finset.le_sup (f := fun j ↦ (π j).bound) (Finset.mem_univ i)))))
    hint]
  exact sum_congr rfl fun i _ ↦ by rw [(π i).integral_expectedCost_eq]

theorem expectedCost_mixFin [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {m : ℕ} (π : Fin m → ClassicalAlg.{w} X Y Out)
    (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) :
    (mixFin π w hw0 hw1).expectedCost N μ =
      ∑ i : Fin m, w i * (π i).expectedCost N μ := by
  unfold expectedCost
  simp_rw [expectedCostAt_mixFin]
  rw [integral_finsetSum _ fun i _ ↦
    (((π i).continuous_expectedCostAt N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _]
  exact sum_congr rfl fun i _ ↦ integral_const_mul _ _

omit [Fintype X] in
theorem errorProbAt_mixFin [Finite X] [MeasurableSpace Θ] [BorelSpace Θ] [Nonempty Out]
    {m : ℕ} (π : Fin m → ClassicalAlg.{w} X Y Out)
    (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (N : ClassicalOracle Θ X Y) {F : Θ → Set Out}
    (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1}) (θ : Θ) :
    (mixFin π w hw0 hw1).errorProbAt N F θ =
      ∑ i : Fin m, w i * (π i).errorProbAt N F θ :=
  integral_mixFin π w hw0 hw1 (fun t ↦ t.errorProb N F θ) (C := 1)
    (fun i r ↦ by
      rw [Real.norm_of_nonneg (((π i).tree r).errorProb_nonneg N F θ)]
      exact ((π i).tree r).errorProb_le_one N F θ)
    (fun i ↦ (π i).integrable_tree_errorProb_seed N hF θ)

omit [Fintype X] in
theorem distErrorProb_mixFin [Finite X] [MeasurableSpace Θ] [BorelSpace Θ] [Nonempty Out]
    {m : ℕ} (π : Fin m → ClassicalAlg.{w} X Y Out)
    (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (N : ClassicalOracle Θ X Y) {F : Θ → Set Out}
    (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1}) (μ : ProbabilityMeasure Θ) :
    (mixFin π w hw0 hw1).distErrorProb N F μ =
      ∑ i : Fin m, w i * (π i).distErrorProb N F μ := by
  unfold distErrorProb
  simp_rw [errorProbAt_mixFin π w hw0 hw1 N hF]
  rw [integral_finsetSum _ fun i _ ↦ ((π i).integrable_errorProbAt N hF μ).const_mul _]
  exact sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-- Two-way mixture: run `π₁` with probability `p` and `π₂` with probability `1 - p`. -/
noncomputable def mixTwo (π₁ π₂ : ClassicalAlg.{w} X Y Out) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ClassicalAlg.{w} X Y Out :=
  mixFin (m := 2) ![π₁, π₂] ![p, 1 - p]
    (fun i ↦ by fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_two])

theorem expectedCost_mixTwo [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (π₁ π₂ : ClassicalAlg.{w} X Y Out) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) :
    (mixTwo π₁ π₂ hp0 hp1).expectedCost N μ =
      p * π₁.expectedCost N μ + (1 - p) * π₂.expectedCost N μ := by
  rw [mixTwo, expectedCost_mixFin _ _ _ _ N μ]
  simp [Fin.sum_univ_two]

omit [Fintype X] in
theorem errorProbAt_mixTwo [Finite X] [MeasurableSpace Θ] [BorelSpace Θ] [Nonempty Out]
    (π₁ π₂ : ClassicalAlg.{w} X Y Out) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (N : ClassicalOracle Θ X Y) {F : Θ → Set Out}
    (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1}) (θ : Θ) :
    (mixTwo π₁ π₂ hp0 hp1).errorProbAt N F θ =
      p * π₁.errorProbAt N F θ + (1 - p) * π₂.errorProbAt N F θ := by
  rw [mixTwo, errorProbAt_mixFin _ _ _ _ N hF θ]
  simp [Fin.sum_univ_two]

omit [Fintype X] in
theorem distErrorProb_mixTwo [Finite X] [MeasurableSpace Θ] [BorelSpace Θ] [Nonempty Out]
    (π₁ π₂ : ClassicalAlg.{w} X Y Out) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (N : ClassicalOracle Θ X Y) {F : Θ → Set Out}
    (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1}) (μ : ProbabilityMeasure Θ) :
    (mixTwo π₁ π₂ hp0 hp1).distErrorProb N F μ =
      p * π₁.distErrorProb N F μ + (1 - p) * π₂.distErrorProb N F μ := by
  rw [mixTwo, distErrorProb_mixFin _ _ _ _ N hF μ]
  simp [Fin.sum_univ_two]

/-- Truncate a classical algorithm after at most `B` oracle queries, returning `o₀` if aborted. -/
private def isOrigLeaf {X Y : Type*} : ℕ → OracleTree X Y Unit → List Y → Bool
  | _, .leaf (), [] => true
  | _, .leaf (), _ :: _ => false
  | 0, .query _ _, _ => false
  | _ + 1, .query _ _, [] => false
  | k + 1, .query _ next, y :: rest => isOrigLeaf k (next y) rest

private def isTruncAborted {X Y : Type*} : ℕ → OracleTree X Y Unit → List Y → Bool
  | 0, .query _ _, [] => true
  | k + 1, .query _ next, y :: rest => isTruncAborted k (next y) rest
  | _, _, _ => false

omit [Fintype X] in
/-- Truncate every tree in `π` at query depth `B` with default leaf output `o₀`. -/
noncomputable def truncate [Finite X] (π : ClassicalAlg.{w} X Y Out) (o₀ : Out) (B : ℕ) :
    ClassicalAlg.{w} X Y Out where
  bound := B
  Seed := π.Seed
  instMeas := π.instMeas
  law := π.law
  tree r := (π.tree r).truncate o₀ B
  depth_le r := (π.tree r).depth_truncate_le o₀ B
  measurableSet_skeleton s := by
    classical
    let _ : Fintype X := Fintype.ofFinite X
    have hskel_trunc : ∀ (u : OracleTree X Y Out) (k : ℕ),
        (u.truncate o₀ k).skeleton = u.skeleton.truncate () k := by
      intro u k
      induction k generalizing u with
      | zero => cases u <;> rfl
      | succ k ih =>
        cases u with
        | leaf _ => rfl
        | query x next =>
          simp only [OracleTree.truncate_succ_query, OracleTree.skeleton_query]
          exact congrArg (OracleTree.query x) (funext fun y ↦ ih (next y))
    have heq : {r : π.Seed | ((π.tree r).truncate o₀ B).skeleton = s} =
        ⋃ u ∈ (OracleTree.skeletonsLe π.bound).filter (fun u ↦ u.truncate () B = s),
          {r : π.Seed | (π.tree r).skeleton = u} := by
      ext r
      simp only [Set.mem_ofPred_eq, hskel_trunc, Set.mem_iUnion, mem_filter,
        OracleTree.mem_skeletonsLe_iff]
      exact ⟨fun h ↦ ⟨(π.tree r).skeleton, ⟨by simpa using π.depth_le r, h⟩, rfl⟩,
        by rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact hu⟩
    rw [heq]
    exact (Finset.measurableSet_biUnion _ fun u _ ↦ π.measurableSet_skeleton u)
  measurable_outputOr d ys := by
    classical
    let _ : Fintype X := Fintype.ofFinite X
    have hout : ∀ (k : ℕ) (t : OracleTree X Y Out) (l : List Y),
        (t.truncate o₀ k).outputOr d l =
          if isOrigLeaf k t.skeleton l then t.outputOr d l
          else if isTruncAborted k t.skeleton l then o₀ else d := by
      intro k t l
      induction k generalizing t l with
      | zero =>
        cases t <;> cases l <;>
          simp [isOrigLeaf, isTruncAborted]
      | succ k ih =>
        cases t with
        | leaf o =>
          cases l <;>
            simp [isOrigLeaf, isTruncAborted]
        | query x next =>
          cases l with
          | nil =>
            simp [isOrigLeaf, isTruncAborted]
          | cons y rest =>
            change ((next y).truncate o₀ k).outputOr d rest =
              if isOrigLeaf k (next y).skeleton rest then (next y).outputOr d rest
              else if isTruncAborted k (next y).skeleton rest then o₀ else d
            exact ih (next y) rest
    intro E hE
    have heq : (fun r ↦ ((π.tree r).truncate o₀ B).outputOr d ys) ⁻¹' E =
        ⋃ u ∈ OracleTree.skeletonsLe π.bound,
          {r | (π.tree r).skeleton = u} ∩
            (if isOrigLeaf B u ys = true then (fun r ↦ (π.tree r).outputOr d ys) ⁻¹' E
             else if isTruncAborted B u ys = true then {r | o₀ ∈ E}
             else {r | d ∈ E}) := by
      ext r
      have hmem : (π.tree r).skeleton ∈ OracleTree.skeletonsLe π.bound :=
        (OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π.depth_le r)
      simp only [Set.mem_preimage, hout, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨(π.tree r).skeleton, hmem, rfl, ?_⟩
        by_cases h1 : isOrigLeaf B (π.tree r).skeleton ys = true
        · simpa [h1] using h
        · by_cases h2 : isTruncAborted B (π.tree r).skeleton ys = true <;> simpa [h1, h2] using h
      · rintro ⟨u, _, rfl, h⟩
        by_cases h1 : isOrigLeaf B (π.tree r).skeleton ys = true
        · simpa [h1] using h
        · by_cases h2 : isTruncAborted B (π.tree r).skeleton ys = true <;> simpa [h1, h2] using h
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun u _ ↦ (π.measurableSet_skeleton u).inter ?_
    split_ifs
    · exact hE.preimage (π.measurable_outputOr d ys)
    · exact MeasurableSet.const _
    · exact MeasurableSet.const _

omit [Fintype X] in
theorem worstCost_truncate_le [Finite X] (π : ClassicalAlg.{w} X Y Out) (o₀ : Out) (B : ℕ) :
    (π.truncate o₀ B).worstCost ≤ B :=
  worstCost_le_bound _

omit [Fintype X] in
theorem errorProbAt_truncate_le [Finite X] [MeasurableSpace Θ] [BorelSpace Θ] [Nonempty Out]
    (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y) {F : Θ → Set Out}
    (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1}) (o₀ : Out) (B : ℕ) (θ : Θ) :
    (π.truncate o₀ B).errorProbAt N F θ ≤
      π.errorProbAt N F θ + ∫ r, (π.tree r).tailProb N θ B ∂(π.law : Measure π.Seed) := by
  let _ : Fintype X := Fintype.ofFinite X
  have hint_tail : Integrable (fun r ↦ (π.tree r).tailProb N θ B) (π.law : Measure π.Seed) :=
    π.integrable_tree_of_skeleton (fun t ↦ t.tailProb N θ B)
      (fun s ↦ s.tailProb N θ B) (fun t ↦ (t.tailProb_skeleton N θ B).symm)
  unfold errorProbAt
  rw [← integral_add (π.integrable_tree_errorProb_seed N hF θ) hint_tail]
  exact integral_mono ((π.truncate o₀ B).integrable_tree_errorProb_seed N hF θ)
    ((π.integrable_tree_errorProb_seed N hF θ).add hint_tail)
    fun r ↦ (π.tree r).errorProb_truncate_le N F θ o₀ B

omit [Fintype X] in
theorem distErrorProb_truncate_le [Finite X] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Nonempty Out] (π : ClassicalAlg.{w} X Y Out) (N : ClassicalOracle Θ X Y)
    {F : Θ → Set Out} (hF : MeasurableSet {p : Θ × Out | p.2 ∈ F p.1})
    (μ : ProbabilityMeasure Θ) (o₀ : Out) (B : ℕ) :
    (π.truncate o₀ B).distErrorProb N F μ ≤
      π.distErrorProb N F μ +
        ∫ θ, (∫ r, (π.tree r).tailProb N θ B ∂(π.law : Measure π.Seed)) ∂(μ : Measure Θ) := by
  let _ : Fintype X := Fintype.ofFinite X
  have hint_tail : Integrable
      (fun θ ↦ ∫ r, (π.tree r).tailProb N θ B ∂(π.law : Measure π.Seed)) (μ : Measure Θ) := by
    simp_rw [π.integral_seed_tailProb_eq N _ B]
    exact (cont_finset_sum _ _ fun k _ ↦ π.continuous_stepProb N k)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold distErrorProb
  rw [← integral_add (π.integrable_errorProbAt N hF μ) hint_tail]
  exact integral_mono ((π.truncate o₀ B).integrable_errorProbAt N hF μ)
    ((π.integrable_errorProbAt N hF μ).add hint_tail)
    fun θ ↦ π.errorProbAt_truncate_le N hF o₀ B θ

/-- Consume answers along `s : OracleTree X Y Unit`, returning `some rest` when `s` hits a leaf. -/
private def dropTree : OracleTree X Y Unit → List Y → Option (List Y)
  | .leaf (), ys => some ys
  | .query _ _, [] => none
  | .query _ next, y :: ys => dropTree (next y) ys

private def takeTree : OracleTree X Y Unit → List Y → List Y
  | .leaf (), _ => []
  | .query _ _, [] => []
  | .query _ next, y :: ys => y :: takeTree (next y) ys

omit [Fintype X] [Fintype Y] [TopologicalSpace Θ] [MeasurableSpace Out] in
private theorem outputOr_bind_map {X' Out₁ Out₂ Out₃ : Type*} (d : Out₃) (d₁ : Out₁) (d₂ : Out₂)
    (t₁ : OracleTree X' Y Out₁) (t₂ : OracleTree X' Y Out₂) (g : Out₁ → Out₂ → Out₃)
    (ys : List Y) :
    (t₁.bind fun o₁ ↦ t₂.map fun o₂ ↦ g o₁ o₂).outputOr d ys =
      match dropTree t₁.skeleton ys with
      | none => d
      | some rest =>
          match dropTree t₂.skeleton rest with
          | some [] => g (t₁.outputOr d₁ (takeTree t₁.skeleton ys)) (t₂.outputOr d₂ rest)
          | _ => d := by
  induction t₁ generalizing ys with
  | leaf o₁ =>
    simp only [OracleTree.bind_leaf, OracleTree.skeleton_leaf, dropTree, takeTree,
      OracleTree.outputOr_leaf_nil]
    induction t₂ generalizing ys with
    | leaf o₂ => cases ys <;> rfl
    | query x next ih =>
      cases ys with
      | nil => rfl
      | cons y rest => exact ih y rest
  | query x next ih =>
    cases ys with
    | nil => rfl
    | cons y rest => exact ih y rest

omit [Fintype X] in
/-- Prepend a single-instance algorithm `π₁` (on oracle `0`) before an `n`-oracle algorithm `π₂`
(shifted onto oracles `1, …, n`), using independent private seeds. -/
@[expose] noncomputable def seqFirst {n : ℕ} [Finite X] (π₁ : ClassicalAlg.{w} X Y Out)
    (π₂ : ClassicalAlg.{w} (Fin n × X) Y (Fin n → Out)) :
    ClassicalAlg.{w} (Fin (n + 1) × X) Y (Fin (n + 1) → Out) where
  bound := π₁.bound + π₂.bound
  Seed := π₁.Seed × π₂.Seed
  instMeas := inferInstance
  law := ⟨(π₁.law : Measure π₁.Seed).prod (π₂.law : Measure π₂.Seed), inferInstance⟩
  tree p := ((π₁.tree p.1).onCoord 0).bind fun o₀ ↦
    ((π₂.tree p.2).shiftCoords).map fun os ↦ Fin.cons o₀ os
  depth_le p := by
    refine (OracleTree.depth_bind_le _ _ (d := π₂.bound) fun _ ↦ ?_).trans ?_
    · simp only [OracleTree.depth_map, OracleTree.depth_shiftCoords]
      exact π₂.depth_le p.2
    · simp only [OracleTree.depth_onCoord]
      exact Nat.add_le_add (π₁.depth_le p.1) le_rfl
  measurableSet_skeleton s := by
    classical
    let _ : Fintype X := Fintype.ofFinite X
    let _ : Fintype (Fin n × X) := Fintype.ofFinite (Fin n × X)
    have hon : ∀ t : OracleTree X Y Out,
        (t.onCoord (0 : Fin (n + 1))).skeleton = t.skeleton.onCoord 0 := fun t ↦ by
      induction t with
      | leaf _ => rfl
      | query x next ih =>
        simp only [OracleTree.onCoord_query, OracleTree.skeleton_query]
        exact congrArg (OracleTree.query (0, x)) (funext ih)
    have hsh : ∀ t : OracleTree (Fin n × X) Y (Fin n → Out),
        t.shiftCoords.skeleton = t.skeleton.shiftCoords := fun t ↦ by
      induction t with
      | leaf _ => rfl
      | query q next ih =>
        simp only [OracleTree.shiftCoords_query, OracleTree.skeleton_query]
        exact congrArg (OracleTree.query (q.1.succ, q.2)) (funext ih)
    let pairs := (OracleTree.skeletonsLe π₁.bound ×ˢ OracleTree.skeletonsLe π₂.bound).filter
      fun p ↦ ((p.1.onCoord (0 : Fin (n + 1))).bind fun _ ↦ p.2.shiftCoords) = s
    have heq : {p : π₁.Seed × π₂.Seed |
        (((π₁.tree p.1).onCoord (0 : Fin (n + 1))).bind fun o₀ ↦
          ((π₂.tree p.2).shiftCoords).map fun os ↦
            Fin.cons (α := fun _ ↦ Out) o₀ os).skeleton = s} =
        ⋃ q ∈ pairs, {r₁ | (π₁.tree r₁).skeleton = q.1} ×ˢ
          {r₂ | (π₂.tree r₂).skeleton = q.2} := by
      ext ⟨r₁, r₂⟩
      have hsk : (((π₁.tree r₁).onCoord (0 : Fin (n + 1))).bind fun o₀ ↦
          ((π₂.tree r₂).shiftCoords).map fun os ↦
            Fin.cons (α := fun _ ↦ Out) o₀ os).skeleton =
          (((π₁.tree r₁).skeleton.onCoord (0 : Fin (n + 1))).bind fun _ ↦
            (π₂.tree r₂).skeleton.shiftCoords) := by
        rw [OracleTree.skeleton_bind_eq _ _ (π₂.tree r₂).shiftCoords.skeleton
          (fun _ ↦ OracleTree.skeleton_map _ _), hon, hsh]
      simp only [Set.mem_ofPred_eq, hsk, Set.mem_iUnion, Set.mem_prod, pairs, mem_filter,
        mem_product, OracleTree.mem_skeletonsLe_iff]
      exact ⟨fun h ↦ ⟨((π₁.tree r₁).skeleton, (π₂.tree r₂).skeleton),
          ⟨⟨by simpa using π₁.depth_le r₁, by simpa using π₂.depth_le r₂⟩, h⟩, rfl, rfl⟩,
        by rintro ⟨⟨s₁, s₂⟩, ⟨_, hs⟩, rfl, rfl⟩; exact hs⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun q _ ↦
      (π₁.measurableSet_skeleton q.1).prod (π₂.measurableSet_skeleton q.2)
  measurable_outputOr d ys := by
    classical
    let _ : Fintype X := Fintype.ofFinite X
    let _ : Fintype (Fin n × X) := Fintype.ofFinite (Fin n × X)
    have hon : ∀ (t : OracleTree X Y Out) (m : List Y),
        dropTree (t.onCoord (0 : Fin (n + 1))).skeleton m = dropTree t.skeleton m ∧
        takeTree (t.onCoord (0 : Fin (n + 1))).skeleton m = takeTree t.skeleton m ∧
        (t.onCoord (0 : Fin (n + 1))).outputOr (d 0) (takeTree t.skeleton m) =
          t.outputOr (d 0) (takeTree t.skeleton m) := fun t m ↦ by
      induction t generalizing m with
      | leaf _ => simp [dropTree, takeTree]
      | query x next ih =>
        cases m with
        | nil => simp [dropTree, takeTree]
        | cons y rest =>
          simpa only [OracleTree.onCoord_query, OracleTree.skeleton_query,
            dropTree, takeTree, OracleTree.outputOr_query_cons,
            List.cons.injEq, true_and] using ih y rest
    have hsh : ∀ (u : OracleTree (Fin n × X) Y (Fin n → Out)) (m : List Y),
        dropTree u.shiftCoords.skeleton m = dropTree u.skeleton m ∧
        u.shiftCoords.outputOr (fun i ↦ d i.succ) m = u.outputOr (fun i ↦ d i.succ) m :=
      fun u m ↦ by
        induction u generalizing m with
        | leaf _ => cases m <;> exact ⟨rfl, rfl⟩
        | query q next ih =>
          cases m with
          | nil => exact ⟨rfl, rfl⟩
          | cons y rest =>
            simpa only [OracleTree.shiftCoords_query, OracleTree.skeleton_query,
              dropTree, OracleTree.outputOr_query_cons] using ih y rest
    let allPairs : Finset (OracleTree X Y Unit × OracleTree (Fin n × X) Y Unit) :=
      OracleTree.skeletonsLe (X := X) π₁.bound ×ˢ
        OracleTree.skeletonsLe (X := Fin n × X) π₂.bound
    rw [measurable_pi_iff]
    intro i E hE
    let active : OracleTree X Y Unit × OracleTree (Fin n × X) Y Unit → Option (List Y) := fun q ↦
      match dropTree q.1 ys with
      | none => none
      | some rest =>
          match dropTree q.2 rest with
          | some [] => some rest
          | _ => none
    have hval : ∀ p : π₁.Seed × π₂.Seed,
        (((π₁.tree p.1).onCoord 0).bind fun o₀ ↦
          ((π₂.tree p.2).shiftCoords).map fun os ↦ Fin.cons o₀ os).outputOr d ys =
        match active ((π₁.tree p.1).skeleton, (π₂.tree p.2).skeleton) with
        | none => d
        | some rest => Fin.cons ((π₁.tree p.1).outputOr (d 0) (takeTree (π₁.tree p.1).skeleton ys))
            ((π₂.tree p.2).outputOr (fun j ↦ d j.succ) rest) := fun ⟨r₁, r₂⟩ ↦ by
      rw [outputOr_bind_map d (d 0) (fun j ↦ d j.succ), (hon (π₁.tree r₁) ys).1,
        (hon (π₁.tree r₁) ys).2.1, (hon (π₁.tree r₁) ys).2.2]
      dsimp only [active]
      cases dropTree (π₁.tree r₁).skeleton ys with
      | none => rfl
      | some rest =>
        dsimp only
        rw [(hsh (π₂.tree r₂) rest).1, (hsh (π₂.tree r₂) rest).2]
        cases h2 : dropTree (π₂.tree r₂).skeleton rest with
        | none => rfl
        | some rem => cases rem <;> rfl
    have heq : (fun p : π₁.Seed × π₂.Seed ↦
        (((π₁.tree p.1).onCoord 0).bind fun o₀ ↦
          ((π₂.tree p.2).shiftCoords).map fun os ↦ Fin.cons o₀ os).outputOr d ys i) ⁻¹' E =
        ⋃ q ∈ allPairs, ({r₁ | (π₁.tree r₁).skeleton = q.1} ×ˢ
          {r₂ | (π₂.tree r₂).skeleton = q.2}) ∩
          match active q with
          | none => {p | d i ∈ E}
          | some rest => Fin.cases
              {p : π₁.Seed × π₂.Seed | (π₁.tree p.1).outputOr (d 0) (takeTree q.1 ys) ∈ E}
              (fun j ↦ {p : π₁.Seed × π₂.Seed |
                (π₂.tree p.2).outputOr (fun l ↦ d l.succ) rest j ∈ E}) i := by
      ext ⟨r₁, r₂⟩
      have hmem : ((π₁.tree r₁).skeleton, (π₂.tree r₂).skeleton) ∈ allPairs :=
        mem_product.mpr ⟨(OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π₁.depth_le r₁),
          (OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π₂.depth_le r₂)⟩
      simp only [Set.mem_preimage, hval, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨_, hmem, ⟨rfl, rfl⟩, ?_⟩
        cases ha : active ((π₁.tree r₁).skeleton, (π₂.tree r₂).skeleton) with
        | none => simpa [ha] using h
        | some rest =>
          rw [ha] at h
          revert h
          exact Fin.cases (fun h ↦ by simpa using h) (fun j h ↦ by simpa using h) i
      · rintro ⟨⟨s₁, s₂⟩, _, ⟨hs₁, hs₂⟩, h⟩
        rw [hs₁, hs₂]
        cases ha : active (s₁, s₂) with
        | none => simpa [ha] using h
        | some rest =>
          rw [ha] at h
          revert h
          exact Fin.cases (fun h ↦ by simpa using h) (fun j h ↦ by simpa using h) i
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun q _ ↦
      ((π₁.measurableSet_skeleton q.1).prod (π₂.measurableSet_skeleton q.2)).inter ?_
    cases active q with
    | none => exact MeasurableSet.const _
    | some rest =>
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact hE.preimage ((π₁.measurable_outputOr (d 0) _).comp measurable_fst)
      · exact hE.preimage (((measurable_pi_apply j).comp
          (π₂.measurable_outputOr _ rest)).comp measurable_snd)

omit [Fintype X] [TopologicalSpace Θ] in
@[simp] theorem tree_seqFirst {n : ℕ} [Finite X] (π₁ : ClassicalAlg.{w} X Y Out)
    (π₂ : ClassicalAlg.{w} (Fin n × X) Y (Fin n → Out)) (p : π₁.Seed × π₂.Seed) :
    (seqFirst π₁ π₂).tree p = ((π₁.tree p.1).onCoord 0).bind fun o₀ ↦
      ((π₂.tree p.2).shiftCoords).map fun os ↦ Fin.cons o₀ os := rfl

theorem stepProb_seqFirst {n : ℕ} (π₁ : ClassicalAlg.{w} X Y Out)
    (π₂ : ClassicalAlg.{w} (Fin n × X) Y (Fin n → Out))
    (N : ClassicalOracle Θ X Y) (θ : Fin (n + 1) → Θ) (k : ℕ) :
    (seqFirst π₁ π₂).stepProb (N.prod (n + 1)) θ k =
      ∑ p ∈ Finset.antidiagonal k,
        π₁.stepProb N (θ 0) p.1 * π₂.stepProb (N.prod n) (fun i ↦ θ i.succ) p.2 := by
  classical
  rw [← (seqFirst π₁ π₂).integral_stepProb_eq]
  have hpt : ∀ p : π₁.Seed × π₂.Seed,
      ((seqFirst π₁ π₂).tree p).stepProb (N.prod (n + 1)) θ k =
        ∑ q ∈ Finset.antidiagonal k,
          (π₁.tree p.1).stepProb N (θ 0) q.1 *
            (π₂.tree p.2).stepProb (N.prod n) (fun i ↦ θ i.succ) q.2 := fun ⟨r₁, r₂⟩ ↦ by
    have hsk : ((seqFirst π₁ π₂).tree (r₁, r₂)).skeleton =
        (((π₁.tree r₁).onCoord 0).skeleton.bind fun _ ↦
          ((π₂.tree r₂).shiftCoords).skeleton) :=
      OracleTree.skeleton_bind_eq _ _ _ fun _ ↦ OracleTree.skeleton_map _ _
    rw [← OracleTree.stepProb_skeleton, hsk, OracleTree.stepProb_bind_const]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [OracleTree.stepProb_skeleton, OracleTree.stepProb_skeleton,
      OracleTree.stepProb_onCoord, OracleTree.stepProb_shiftCoords]
  have hint₁ : ∀ a : ℕ, Integrable (fun r₁ ↦ (π₁.tree r₁).stepProb N (θ 0) a)
      (π₁.law : Measure π₁.Seed) :=
    fun a ↦ π₁.integrable_tree_of_skeleton (fun t ↦ t.stepProb N (θ 0) a)
      (fun s ↦ s.stepProb N (θ 0) a) (fun t ↦ (t.stepProb_skeleton N (θ 0) a).symm)
  have hint₂ : ∀ b : ℕ, Integrable
      (fun r₂ ↦ (π₂.tree r₂).stepProb (N.prod n) (fun i ↦ θ i.succ) b)
      (π₂.law : Measure π₂.Seed) :=
    fun b ↦ π₂.integrable_tree_of_skeleton (fun t ↦ t.stepProb (N.prod n) (fun i ↦ θ i.succ) b)
      (fun s ↦ s.stepProb (N.prod n) (fun i ↦ θ i.succ) b)
      (fun t ↦ (t.stepProb_skeleton (N.prod n) (fun i ↦ θ i.succ) b).symm)
  have hcongr : ∫ p : π₁.Seed × π₂.Seed,
      ((seqFirst π₁ π₂).tree p).stepProb (N.prod (n + 1)) θ k
      ∂((π₁.law : Measure π₁.Seed).prod (π₂.law : Measure π₂.Seed)) =
      ∫ p : π₁.Seed × π₂.Seed, ∑ q ∈ Finset.antidiagonal k,
        (π₁.tree p.1).stepProb N (θ 0) q.1 *
          (π₂.tree p.2).stepProb (N.prod n) (fun i ↦ θ i.succ) q.2
      ∂((π₁.law : Measure π₁.Seed).prod (π₂.law : Measure π₂.Seed)) :=
    integral_congr_ae (Eventually.of_forall hpt)
  change ∫ p : π₁.Seed × π₂.Seed, _
      ∂((π₁.law : Measure π₁.Seed).prod (π₂.law : Measure π₂.Seed)) = _
  rw [hcongr, integral_finsetSum _ fun q _ ↦ (hint₁ q.1).mul_prod (hint₂ q.2)]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [integral_prod_mul (fun r₁ ↦ (π₁.tree r₁).stepProb N (θ 0) q.1)
      (fun r₂ ↦ (π₂.tree r₂).stepProb (N.prod n) (fun i ↦ θ i.succ) q.2),
    π₁.integral_stepProb_eq, π₂.integral_stepProb_eq]

/-- Convolution sum over `range (B₁ + B₂ + 1)` splits over `range (B₁ + 1) × range (B₂ + 1)`. -/
private theorem sum_range_convolution {B₁ B₂ : ℕ} {p₁ p₂ : ℕ → ℝ}
    (hp₁ : ∀ a, B₁ < a → p₁ a = 0) (hp₂ : ∀ b, B₂ < b → p₂ b = 0) (f : ℕ → ℝ) :
    ∑ k ∈ range (B₁ + B₂ + 1), f k * ∑ q ∈ Finset.antidiagonal k, p₁ q.1 * p₂ q.2 =
      ∑ a ∈ range (B₁ + 1), ∑ b ∈ range (B₂ + 1), f (a + b) * (p₁ a * p₂ b) := by
  classical
  simp_rw [mul_sum]
  rw [Finset.sum_sigma']
  have hsub : (range (B₁ + 1) ×ˢ range (B₂ + 1)).image
      (fun q : ℕ × ℕ ↦ (⟨q.1 + q.2, q⟩ : Σ _ : ℕ, ℕ × ℕ)) ⊆
      (range (B₁ + B₂ + 1)).sigma Finset.antidiagonal := by
    intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hs
    simp only [mem_product, mem_range] at hab
    simp only [mem_sigma, mem_range, mem_antidiagonal, and_true]
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ congrArg Sigma.snd h, Finset.sum_product]
  · rintro ⟨k, a, b⟩ hs hnot
    simp only [mem_sigma, mem_range, mem_antidiagonal] at hs
    have hnotin : (a, b) ∉ range (B₁ + 1) ×ˢ range (B₂ + 1) := fun hm ↦
      hnot (mem_image.mpr ⟨(a, b), hm, Sigma.ext hs.2 HEq.rfl⟩)
    simp only [mem_product, mem_range, not_and_or, not_lt, Nat.succ_le_iff] at hnotin
    rcases hnotin with ha | hb
    · simp [hp₁ a ha]
    · simp [hp₂ b hb]

private theorem stepProb_alg_eq_zero_of_gt (π : ClassicalAlg.{w} X Y Out)
    (N : ClassicalOracle Θ X Y) (θ : Θ) {k : ℕ} (hk : π.bound < k) :
    π.stepProb N θ k = 0 := by
  unfold stepProb
  refine sum_eq_zero fun s hs ↦ ?_
  rw [s.stepProb_eq_zero_of_gt N θ
    (((OracleTree.mem_skeletonsLe_iff _ _).mp hs).trans_lt hk), mul_zero]

theorem expectedCost_seqFirst [CompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    {n : ℕ} (π₁ : ClassicalAlg.{w} X Y Out)
    (π₂ : ClassicalAlg.{w} (Fin n × X) Y (Fin n → Out))
    (N : ClassicalOracle Θ X Y) (μ : Fin (n + 1) → ProbabilityMeasure Θ) :
    (seqFirst π₁ π₂).expectedCost (N.prod (n + 1)) (piProb μ) =
      π₁.expectedCost N (μ 0) + π₂.expectedCost (N.prod n) (piProb fun i ↦ μ i.succ) := by
  have hat : ∀ θ : Fin (n + 1) → Θ,
      (seqFirst π₁ π₂).expectedCostAt (N.prod (n + 1)) θ =
        π₁.expectedCostAt N (θ 0) + π₂.expectedCostAt (N.prod n) (fun i ↦ θ i.succ) := fun θ ↦ by
    unfold expectedCostAt
    change ∑ k ∈ range (π₁.bound + π₂.bound + 1), _ = _
    simp_rw [stepProb_seqFirst]
    rw [sum_range_convolution (fun a ha ↦ π₁.stepProb_alg_eq_zero_of_gt _ _ ha)
      (fun b hb ↦ π₂.stepProb_alg_eq_zero_of_gt _ _ hb) (fun k ↦ (k : ℝ))]
    have hexp : ∀ a b : ℕ, ((a + b : ℕ) : ℝ) *
        (π₁.stepProb N (θ 0) a * π₂.stepProb (N.prod n) (fun i ↦ θ i.succ) b) =
        ((a : ℝ) * π₁.stepProb N (θ 0) a) * π₂.stepProb (N.prod n) (fun i ↦ θ i.succ) b +
        π₁.stepProb N (θ 0) a * ((b : ℝ) * π₂.stepProb (N.prod n) (fun i ↦ θ i.succ) b) :=
      fun a b ↦ by push_cast; ring
    simp_rw [hexp, sum_add_distrib, ← mul_sum, ← sum_mul,
      π₁.sum_stepProb_alg, π₂.sum_stepProb_alg, mul_one, one_mul]
  unfold expectedCost
  simp_rw [hat, coe_piProb]
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun i : Fin (n + 1) ↦ (μ i : Measure Θ)) 0).symm
  have h1 : Integrable (fun θ : Θ ↦ π₁.expectedCostAt N θ) (μ 0 : Measure Θ) :=
    (π₁.continuous_expectedCostAt N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun θ' : Fin n → Θ ↦ π₂.expectedCostAt (N.prod n) θ')
      (Measure.pi fun i : Fin n ↦ (μ i.succ : Measure Θ)) :=
    (π₂.continuous_expectedCostAt (N.prod n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← hmp.integral_comp' (fun θ : Fin (n + 1) → Θ ↦
    π₁.expectedCostAt N (θ 0) + π₂.expectedCostAt (N.prod n) (fun i ↦ θ i.succ))]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, Fin.succAbove_zero, cast_eq]
  rw [integral_add (h1.comp_fst _) (h2.comp_snd _),
    MeasureTheory.integral_prod _ (h1.comp_fst _),
    MeasureTheory.integral_prod _ (h2.comp_snd _)]
  simp

theorem varianceCost_seqFirst [CompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    {n : ℕ} (π₁ : ClassicalAlg.{w} X Y Out)
    (π₂ : ClassicalAlg.{w} (Fin n × X) Y (Fin n → Out))
    (N : ClassicalOracle Θ X Y) (μ : Fin (n + 1) → ProbabilityMeasure Θ) :
    (seqFirst π₁ π₂).varianceCost (N.prod (n + 1)) (piProb μ) =
      π₁.varianceCost N (μ 0) + π₂.varianceCost (N.prod n) (piProb fun i ↦ μ i.succ) := by
  have hsq_at : ∀ θ : Fin (n + 1) → Θ,
      (seqFirst π₁ π₂).expectedSqCostAt (N.prod (n + 1)) θ =
        π₁.expectedSqCostAt N (θ 0) +
          2 * π₁.expectedCostAt N (θ 0) * π₂.expectedCostAt (N.prod n) (fun i ↦ θ i.succ) +
          π₂.expectedSqCostAt (N.prod n) (fun i ↦ θ i.succ) := fun θ ↦ by
    unfold expectedSqCostAt expectedCostAt
    change ∑ k ∈ range (π₁.bound + π₂.bound + 1), _ = _
    simp_rw [stepProb_seqFirst]
    rw [sum_range_convolution (fun a ha ↦ π₁.stepProb_alg_eq_zero_of_gt _ _ ha)
      (fun b hb ↦ π₂.stepProb_alg_eq_zero_of_gt _ _ hb) (fun k ↦ (k : ℝ) ^ 2)]
    have hexp : ∀ a b : ℕ, ((a + b : ℕ) : ℝ) ^ 2 *
        (π₁.stepProb N (θ 0) a * π₂.stepProb (N.prod n) (fun i ↦ θ i.succ) b) =
        ((a : ℝ) ^ 2 * π₁.stepProb N (θ 0) a) * π₂.stepProb (N.prod n) (fun i ↦ θ i.succ) b +
        (2 * ((a : ℝ) * π₁.stepProb N (θ 0) a)) *
          ((b : ℝ) * π₂.stepProb (N.prod n) (fun i ↦ θ i.succ) b) +
        π₁.stepProb N (θ 0) a * ((b : ℝ) ^ 2 * π₂.stepProb (N.prod n) (fun i ↦ θ i.succ) b) :=
      fun a b ↦ by push_cast; ring
    simp only [hexp, sum_add_distrib, ← mul_sum, ← sum_mul,
      π₁.sum_stepProb_alg, π₂.sum_stepProb_alg, mul_one, one_mul]
  unfold varianceCost
  rw [expectedCost_seqFirst]
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun i : Fin (n + 1) ↦ (μ i : Measure Θ)) 0).symm
  have hc₁ : Integrable (fun θ : Θ ↦ π₁.expectedCostAt N θ) (μ 0 : Measure Θ) :=
    (π₁.continuous_expectedCostAt N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs₁ : Integrable (fun θ : Θ ↦ π₁.expectedSqCostAt N θ) (μ 0 : Measure Θ) :=
    (π₁.continuous_expectedSqCostAt N).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc₂ : Integrable (fun θ' : Fin n → Θ ↦ π₂.expectedCostAt (N.prod n) θ')
      (Measure.pi fun i : Fin n ↦ (μ i.succ : Measure Θ)) :=
    (π₂.continuous_expectedCostAt (N.prod n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs₂ : Integrable (fun θ' : Fin n → Θ ↦ π₂.expectedSqCostAt (N.prod n) θ')
      (Measure.pi fun i : Fin n ↦ (μ i.succ : Measure Θ)) :=
    (π₂.continuous_expectedSqCostAt (N.prod n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsq_int : (seqFirst π₁ π₂).expectedSqCost (N.prod (n + 1)) (piProb μ) =
      π₁.expectedSqCost N (μ 0) +
        2 * π₁.expectedCost N (μ 0) * π₂.expectedCost (N.prod n) (piProb fun i ↦ μ i.succ) +
        π₂.expectedSqCost (N.prod n) (piProb fun i ↦ μ i.succ) := by
    unfold expectedSqCost expectedCost
    simp_rw [coe_piProb]
    rw [← hmp.integral_comp' (fun θ : Fin (n + 1) → Θ ↦
      (seqFirst π₁ π₂).expectedSqCostAt (N.prod (n + 1)) θ)]
    simp_rw [hsq_at, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, Fin.succAbove_zero, cast_eq]
    have hmid : Integrable (fun p : Θ × (Fin n → Θ) ↦
        (2 * π₁.expectedCostAt N p.1) * π₂.expectedCostAt (N.prod n) p.2)
        ((μ 0 : Measure Θ).prod (Measure.pi fun i : Fin n ↦ (μ i.succ : Measure Θ))) :=
      (hc₁.const_mul 2).mul_prod hc₂
    change ∫ p : Θ × (Fin n → Θ),
        ((π₁.expectedSqCostAt N p.1 +
          (2 * π₁.expectedCostAt N p.1) * π₂.expectedCostAt (N.prod n) p.2) +
          π₂.expectedSqCostAt (N.prod n) p.2)
        ∂((μ 0 : Measure Θ).prod (Measure.pi fun i : Fin n ↦ (μ i.succ : Measure Θ))) = _
    have ha : Integrable (fun p : Θ × (Fin n → Θ) ↦ π₁.expectedSqCostAt N p.1)
        ((μ 0 : Measure Θ).prod (Measure.pi fun i : Fin n ↦ (μ i.succ : Measure Θ))) :=
      hs₁.comp_fst _
    have hb : Integrable (fun p : Θ × (Fin n → Θ) ↦ π₂.expectedSqCostAt (N.prod n) p.2)
        ((μ 0 : Measure Θ).prod (Measure.pi fun i : Fin n ↦ (μ i.succ : Measure Θ))) :=
      hs₂.comp_snd _
    have hab : Integrable (fun p : Θ × (Fin n → Θ) ↦
        π₁.expectedSqCostAt N p.1 +
          (2 * π₁.expectedCostAt N p.1) * π₂.expectedCostAt (N.prod n) p.2)
        ((μ 0 : Measure Θ).prod (Measure.pi fun i : Fin n ↦ (μ i.succ : Measure Θ))) :=
      ha.add hmid
    rw [integral_add hab hb, integral_add ha hmid,
      integral_prod_mul (fun x ↦ 2 * π₁.expectedCostAt N x)
        (fun y ↦ π₂.expectedCostAt (N.prod n) y),
      integral_const_mul,
      MeasureTheory.integral_prod _ ha,
      MeasureTheory.integral_prod _ hb]
    simp
  rw [hsq_int]
  ring


end Combinators

end ClassicalAlg

end Papers.arxiv_2408_15570
