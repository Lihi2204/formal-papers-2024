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

public import Papers.arxiv_2408_15570.QuantumAlgs
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Repetition, Coordinate Simulation, and Classical Embedding of Quantum Algorithms

Sections 2.2, 4, and 6 (`Preliminaries.tex:56–126`, `Proof_additivity.tex:102–141`,
`Proof_algorithms.tex:95–126`) of Daiki Suruga, *Direct sum theorems beyond query complexity*
(`arXiv:2408.15570v1`):

## Main definitions & results

* `QuantumAlg.repeatN`: `n`-fold independent sequential repetition `π^{\otimes n}` of a quantum
  oracle algorithm, with exact expected-cost and variance additivity (`expectedCost_repeatN`,
  `varianceCost_repeatN`), coordinate error preservation (`errorProbAt_repeatN_coord`,
  `distErrorProb_repeatN_coord`), and joint-error union bound (`errorProbAt_repeatN_joint_le`).
* `QuantumAlg.simulateCoord`: single-coordinate internal simulation running an `n`-oracle quantum
  algorithm on a real oracle at coordinate `i` while locally simulating coordinates `j ≠ i` from
  product prior `piProb μ` (`sum_expectedCost_simulateCoord`, `errorProbAt_simulateCoord`,
  `distErrorProb_simulateCoord`).
* `QuantumAlg.ofClassicalAlg`: exact isometric embedding of any `ClassicalAlg` into a
  classical-output `QuantumAlg` over `QuantumOracle.ofClassical N`, preserving worst-case query
  cost, expected cost, and Born-rule error probability.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter Matrix MeasureTheory Topology
open scoped ComplexOrder ENNReal Kronecker NNReal

universe u v v' z w

namespace QuantumAlg

/-! ### Budget Truncation (`truncate`) -/

section Truncate

variable {Dom Idx QIn QOut HOut COut : Type*}
  [TopologicalSpace Dom] [MeasurableSpace COut]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [Fintype HOut]

omit [TopologicalSpace Dom] [DecidableEq QIn] in
/-- Truncate a quantum algorithm after at most `B` oracle queries, returning `(σ₀, c₀)` if
exceeded. -/
noncomputable def truncate (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (σ₀ : DensityState HOut) (c₀ : COut) (B : ℕ) :
    QuantumAlg.{w} Idx QIn QOut HOut COut where
  bound := B
  Seed := π.Seed
  instMeas := π.instMeas
  law := π.law
  tree r := (π.tree r).truncate σ₀ c₀ B
  depth_le r := (π.tree r).queryDepth_truncate_le σ₀ c₀ B
  measurable_tree := π.measurable_tree.truncate σ₀ c₀ B

omit [TopologicalSpace Dom] [DecidableEq QIn] in
theorem worstCost_truncate_le (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (σ₀ : DensityState HOut) (c₀ : COut) (B : ℕ) :
    (π.truncate σ₀ c₀ B).worstCost ≤ B :=
  worstCost_le_bound _

theorem errorProbAt_truncate_le [MeasurableSpace Dom] [OpensMeasurableSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    {F : Dom → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Dom × (DensityState HOut × COut) | q.2 ∈ F q.1})
    (σ₀ : DensityState HOut) (c₀ : COut) (B : ℕ) (d : Dom) :
    (π.truncate σ₀ c₀ B).errorProbAt E F d ≤
      π.errorProbAt E F d +
        ∫ r, (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B
          ∂(π.law : Measure π.Seed) := by
  have hint_tail : Integrable
      (fun r : π.Seed ↦ (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B)
      (π.law : Measure π.Seed) := by
    have heq : (fun r : π.Seed ↦ (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B) =
        fun r ↦ ∑ k ∈ (range (π.bound + 1)).filter (B < ·),
          (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k := by
      ext r; exact (π.tree r).tailProb_eq_sum_filter _ initAncilla B π.bound (π.depth_le r)
    rw [heq]
    exact integrable_finsetSum _ fun k _ ↦ π.integrable_seed_stepProb E d k
  simp_rw [errorProbAt_eq_integral]
  rw [← integral_add (π.integrable_seed_errorProb E hF d) hint_tail]
  exact integral_mono ((π.truncate σ₀ c₀ B).integrable_seed_errorProb E hF d)
    ((π.integrable_seed_errorProb E hF d).add hint_tail)
    fun r ↦ (π.tree r).errorProb_truncate_le σ₀ c₀ _ _ B posSemidef_initAncilla

theorem distErrorProb_truncate_le [FirstCountableTopology Dom] [CompactSpace Dom]
    [MeasurableSpace Dom] [BorelSpace Dom]
    (π : QuantumAlg.{w} Idx QIn QOut HOut COut)
    (E : Idx → QuantumOracle Dom QIn QOut)
    {F : Dom → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Dom × (DensityState HOut × COut) | q.2 ∈ F q.1})
    (μ : ProbabilityMeasure Dom) (σ₀ : DensityState HOut) (c₀ : COut) (B : ℕ) :
    (π.truncate σ₀ c₀ B).distErrorProb E F μ ≤
      π.distErrorProb E F μ +
        ∫ d, (∫ r, (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B
          ∂(π.law : Measure π.Seed)) ∂(μ : Measure Dom) := by
  have htail_eq : ∀ d, ∫ r, (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B
      ∂(π.law : Measure π.Seed) =
      ∑ k ∈ (range (π.bound + 1)).filter (B < ·), π.stepProbAt E d k := fun d ↦ by
    have hpt : ∀ r : π.Seed, (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B =
        ∑ k ∈ (range (π.bound + 1)).filter (B < ·),
          (π.tree r).stepProb (fun i ↦ (E i).chan d) initAncilla k :=
      fun r ↦ (π.tree r).tailProb_eq_sum_filter _ initAncilla B π.bound (π.depth_le r)
    simp_rw [hpt, stepProbAt_eq_integral]
    exact integral_finsetSum _ fun k _ ↦ π.integrable_seed_stepProb E d k
  have hint_tail : Integrable
      (fun d ↦ ∫ r, (π.tree r).tailProb (fun i ↦ (E i).chan d) initAncilla B
        ∂(π.law : Measure π.Seed)) (μ : Measure Dom) := by
    simp_rw [htail_eq]
    exact (continuous_finsetSum _ fun k _ ↦ π.continuous_stepProbAt E k)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [distErrorProb_eq_integral]
  rw [← integral_add (π.integrable_errorProbAt E hF μ) hint_tail]
  exact integral_mono ((π.truncate σ₀ c₀ B).integrable_errorProbAt E hF μ)
    ((π.integrable_errorProbAt E hF μ).add hint_tail)
    fun d ↦ π.errorProbAt_truncate_le E hF σ₀ c₀ B d

end Truncate

/-! ### `n`-Fold Repetition (`repeatN`) -/

section RepeatN

variable {Θ QIn QOut HOut COut : Type*}
  [TopologicalSpace Θ] [MeasurableSpace COut]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [Fintype HOut]

private theorem integral_pi_eval {n : ℕ} {α : Fin n → Type*} [∀ k, MeasurableSpace (α k)]
    (ν : ∀ k, Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)] (i : Fin n)
    {f : α i → ℝ} (hf : Integrable f (ν i)) :
    ∫ x, f (x i) ∂Measure.pi ν = ∫ a, f a ∂ν i := by
  have hmp := MeasureTheory.measurePreserving_eval ν i
  rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable
    (by simpa [hmp.map_eq] using hf.aestronglyMeasurable)]

private theorem integral_pi_mul_of_ne {n : ℕ} {α : Fin n → Type*} [∀ k, MeasurableSpace (α k)]
    (ν : ∀ k, Measure (α k)) [∀ k, IsProbabilityMeasure (ν k)] {i j : Fin n} (hij : i ≠ j)
    {f : α i → ℝ} {g : α j → ℝ} (hf : Integrable f (ν i)) (hg : Integrable g (ν j)) :
    ∫ x, f (x i) * g (x j) ∂Measure.pi ν = (∫ a, f a ∂ν i) * (∫ b, g b ∂ν j) := by
  classical
  let eSub := MeasurableEquiv.piEquivPiSubtypeProd α (· = i)
  have hmp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd ν (· = i)
  let ftEq : Fintype {k : Fin n // k = i} := Subtype.fintype (· = i)
  let mEq := @Measure.pi {k : Fin n // k = i} (fun k ↦ α k.1) ftEq _ fun k ↦ ν k.1
  let F₁ : (∀ k : {k : Fin n // k = i}, α k.1) → ℝ := fun y ↦ f (y ⟨i, rfl⟩)
  let F₂ : (∀ k : {k : Fin n // ¬(k = i)}, α k.1) → ℝ := fun z ↦ g (z ⟨j, hij.symm⟩)
  have h1 : ∫ y, F₁ y ∂mEq = ∫ a, f a ∂ν i := by
    have hm1 := @MeasureTheory.measurePreserving_eval {k : Fin n // k = i} (fun k ↦ α k.1)
      ftEq _ (fun k ↦ ν k.1) _ ⟨i, rfl⟩
    rw [← hm1.map_eq, integral_map (measurable_pi_apply _).aemeasurable
      (by simpa [hm1.map_eq] using hf.aestronglyMeasurable)]
  have h2 : ∫ z, F₂ z ∂Measure.pi (fun k : {k : Fin n // ¬(k = i)} ↦ ν k.1) = ∫ b, g b ∂ν j := by
    have hm2 := MeasureTheory.measurePreserving_eval (fun k : {k : Fin n // ¬(k = i)} ↦ ν k.1)
      ⟨j, hij.symm⟩
    rw [← hm2.map_eq, integral_map (measurable_pi_apply _).aemeasurable
      (by simpa [hm2.map_eq] using hg.aestronglyMeasurable)]
  calc ∫ x, f (x i) * g (x j) ∂Measure.pi ν
      = ∫ x, (fun p ↦ F₁ p.1 * F₂ p.2) (eSub x) ∂Measure.pi ν := rfl
    _ = ∫ p, F₁ p.1 * F₂ p.2
          ∂(mEq.prod (Measure.pi fun k : {k : Fin n // ¬(k = i)} ↦ ν k.1)) :=
        hmp.integral_comp eSub.measurableEmbedding (fun p ↦ F₁ p.1 * F₂ p.2)
    _ = (∫ a, f a ∂ν i) * (∫ b, g b ∂ν j) := by
        have : IsProbabilityMeasure mEq := @Measure.pi.instIsProbabilityMeasure _ _ ftEq _ _ _
        rw [integral_prod_mul F₁ F₂, h1, h2]

private theorem sq_sum_eq_diag_add_offDiag {n : ℕ} (a : Fin n → ℝ) :
    (∑ i : Fin n, a i) ^ 2 =
      (∑ i : Fin n, a i ^ 2) + ∑ i : Fin n, ∑ j ∈ univ.erase i, a i * a j := by
  rw [sq, sum_mul]
  simp_rw [mul_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase univ (fun j ↦ a i * a j) (mem_univ i), sq]

omit [TopologicalSpace Θ] in
/-- Measurability of the coordinate-`i` hybrid target graph on `(Fin n → Θ) × ...`. -/
theorem measurableSet_qCoordTarget [MeasurableSpace Θ]
    {F : Θ → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Θ × (DensityState HOut × COut) | q.2 ∈ F q.1})
    {n : ℕ} (i : Fin n) :
    MeasurableSet
      {p : (Fin n → Θ) × (DensityState (Fin n → HOut) × (Fin n → COut)) |
        p.2 ∈ qCoordTarget F i p.1} := by
  change MeasurableSet
    ((fun p : (Fin n → Θ) × (DensityState (Fin n → HOut) × (Fin n → COut)) ↦
      (p.1 i, (p.2.1.marginal i, p.2.2 i))) ⁻¹' {q | q.2 ∈ F q.1})
  have hmarg : Measurable fun ρ : DensityState (Fin n → HOut) ↦ ρ.marginal i :=
    (DensityState.continuous_marginal i).measurable
  exact hF.preimage (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((hmarg.comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))

omit [TopologicalSpace Θ] in
/-- Measurability of the joint `n`-instance hybrid target graph. -/
theorem measurableSet_qJointTarget [MeasurableSpace Θ]
    {F : Θ → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Θ × (DensityState HOut × COut) | q.2 ∈ F q.1}) (n : ℕ) :
    MeasurableSet
      {p : (Fin n → Θ) × (DensityState (Fin n → HOut) × (Fin n → COut)) |
        p.2 ∈ qJointTarget F n p.1} := by
  have heq : {p : (Fin n → Θ) × (DensityState (Fin n → HOut) × (Fin n → COut)) |
      p.2 ∈ qJointTarget F n p.1} =
      ⋂ i : Fin n, {p | p.2 ∈ qCoordTarget F i p.1} := by
    ext ⟨θ, q⟩; simp [mem_qJointTarget_iff, mem_qCoordTarget_iff]
  rw [heq]
  exact MeasurableSet.iInter (measurableSet_qCoordTarget hF)

omit [TopologicalSpace Θ] [DecidableEq QIn] in
/-- Sequential `n`-fold repetition `π^{\otimes n}` running `n` independent copies of `π` on the `n`
quantum oracles (`Proof_additivity.tex:118, 136`, `Proof_algorithms.tex:100–126`). -/
@[expose] noncomputable def repeatN [DecidableEq HOut]
    (π : QuantumAlg.{w} Unit QIn QOut HOut COut) (n : ℕ) :
    QuantumAlg.{w} (Fin n) QIn QOut (Fin n → HOut) (Fin n → COut) where
  bound := n * π.bound
  Seed := Fin n → π.Seed
  instMeas := inferInstance
  law := ⟨Measure.pi fun _ : Fin n ↦ (π.law : Measure π.Seed), inferInstance⟩
  tree rs := QuantumTree.seqTrees n fun i ↦ π.tree (rs i)
  depth_le rs := (QuantumTree.queryDepth_seqTrees_le n _).trans
    ((sum_le_sum fun i _ ↦ π.depth_le (rs i)).trans_eq (by simp))
  measurable_tree := MeasurableQTree.seqTrees n fun i ↦
    π.measurable_tree.comp (measurable_pi_apply i)

omit [TopologicalSpace Θ] [DecidableEq QIn] in
@[simp] theorem bound_repeatN [DecidableEq HOut]
    (π : QuantumAlg.{w} Unit QIn QOut HOut COut) (n : ℕ) :
    (π.repeatN n).bound = n * π.bound := rfl

theorem expectedCostAt_repeatN [DecidableEq HOut]
    (π : QuantumAlg.{w} Unit QIn QOut HOut COut)
    (E : QuantumOracle Θ QIn QOut) {n : ℕ} (θ : Fin n → Θ) :
    (π.repeatN n).expectedCostAt (fun i ↦ E.onCoord i) θ =
      ∑ i : Fin n, π.expectedCostAt (fun _ ↦ E) (θ i) := by
  rw [← (π.repeatN n).integral_expectedCost_eq]
  change ∫ rs : Fin n → π.Seed,
      (QuantumTree.seqTrees n fun i ↦ π.tree (rs i)).expectedCost
        (fun i ↦ E.chan (θ i)) initAncilla
      ∂Measure.pi (fun _ : Fin n ↦ (π.law : Measure π.Seed)) = _
  simp_rw [QuantumTree.expectedCost_seqTrees]
  have hint : ∀ i : Fin n,
      Integrable (fun rs : Fin n → π.Seed ↦
        (π.tree (rs i)).expectedCost (fun _ ↦ E.chan (θ i)) initAncilla)
      (Measure.pi fun _ : Fin n ↦ (π.law : Measure π.Seed)) := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ (π.law : Measure π.Seed)) i)
      |>.integrable_comp_of_integrable (π.integrable_seed_expectedCost (fun _ ↦ E) (θ i))
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine sum_congr rfl fun i _ ↦ ?_
  exact (integral_pi_eval (fun _ : Fin n ↦ (π.law : Measure π.Seed)) i
    (f := fun r ↦ (π.tree r).expectedCost (fun _ ↦ E.chan (θ i)) initAncilla)
    (π.integrable_seed_expectedCost (fun _ ↦ E) (θ i))).trans
    (π.integral_expectedCost_eq (fun _ ↦ E) (θ i))

theorem expectedCost_repeatN [DecidableEq HOut] [SecondCountableTopology Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    (π : QuantumAlg.{w} Unit QIn QOut HOut COut)
    (E : QuantumOracle Θ QIn QOut) {n : ℕ} (μ : Fin n → ProbabilityMeasure Θ) :
    (π.repeatN n).expectedCost (fun i ↦ E.onCoord i) (piProb μ) =
      ∑ i : Fin n, π.expectedCost (fun _ ↦ E) (μ i) := by
  simp_rw [expectedCost_eq_integral]
  simp_rw [π.expectedCostAt_repeatN E, coe_piProb]
  have hint : ∀ i : Fin n, Integrable (fun d : Θ ↦ π.expectedCostAt (fun _ ↦ E) d) (μ i) :=
    fun i ↦ (π.continuous_expectedCostAt (fun _ ↦ E)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_pi : ∀ i : Fin n,
      Integrable (fun d : Fin n → Θ ↦ π.expectedCostAt (fun _ ↦ E) (d i))
        (Measure.pi fun j ↦ (μ j : Measure Θ)) := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun j ↦ (μ j : Measure Θ)) i)
      |>.integrable_comp_of_integrable (hint i)
  rw [integral_finsetSum _ fun i _ ↦ hint_pi i]
  exact sum_congr rfl fun i _ ↦
    integral_pi_eval (fun j ↦ (μ j : Measure Θ)) i
      (f := fun d ↦ π.expectedCostAt (fun _ ↦ E) d) (hint i)

theorem varianceCost_repeatN [DecidableEq HOut] [SecondCountableTopology Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    (π : QuantumAlg.{w} Unit QIn QOut HOut COut)
    (E : QuantumOracle Θ QIn QOut) {n : ℕ} (μ : Fin n → ProbabilityMeasure Θ) :
    (π.repeatN n).varianceCost (fun i ↦ E.onCoord i) (piProb μ) =
      ∑ i : Fin n, π.varianceCost (fun _ ↦ E) (μ i) := by
  have hsq_at : ∀ θ : Fin n → Θ,
      (π.repeatN n).expectedSqCostAt (fun i ↦ E.onCoord i) θ =
        (∑ i : Fin n, π.expectedSqCostAt (fun _ ↦ E) (θ i)) +
          ∑ i : Fin n, ∑ j ∈ univ.erase i,
            π.expectedCostAt (fun _ ↦ E) (θ i) * π.expectedCostAt (fun _ ↦ E) (θ j) := fun θ ↦ by
    rw [← (π.repeatN n).integral_expectedSqCost_eq]
    have hpt : ∀ rs : Fin n → π.Seed,
        (QuantumTree.seqTrees n fun i ↦ π.tree (rs i)).expectedSqCost
          (fun i ↦ E.chan (θ i)) initAncilla =
        (∑ i : Fin n, (π.tree (rs i)).expectedSqCost (fun _ ↦ E.chan (θ i)) initAncilla) +
          ∑ i : Fin n, ∑ j ∈ univ.erase i,
            (π.tree (rs i)).expectedCost (fun _ ↦ E.chan (θ i)) initAncilla *
              (π.tree (rs j)).expectedCost (fun _ ↦ E.chan (θ j)) initAncilla := fun rs ↦ by
      have hv := QuantumTree.variance_seqTrees n (fun i ↦ E.chan (θ i)) (fun i ↦ π.tree (rs i))
      rw [QuantumTree.expectedCost_seqTrees, sq_sum_eq_diag_add_offDiag] at hv
      have hsub : (∑ i : Fin n,
          ((π.tree (rs i)).expectedSqCost (fun _ ↦ E.chan (θ i)) initAncilla -
            (π.tree (rs i)).expectedCost (fun _ ↦ E.chan (θ i)) initAncilla ^ 2)) =
          (∑ i : Fin n, (π.tree (rs i)).expectedSqCost (fun _ ↦ E.chan (θ i)) initAncilla) -
            ∑ i : Fin n, (π.tree (rs i)).expectedCost (fun _ ↦ E.chan (θ i)) initAncilla ^ 2 :=
        sum_sub_distrib _ _
      linarith
    let νS : Fin n → Measure π.Seed := fun _ ↦ (π.law : Measure π.Seed)
    have hint1 : ∀ i : Fin n,
        Integrable (fun rs : Fin n → π.Seed ↦
          (π.tree (rs i)).expectedSqCost (fun _ ↦ E.chan (θ i)) initAncilla)
        (Measure.pi νS) := fun i ↦
      (MeasureTheory.measurePreserving_eval νS i).integrable_comp_of_integrable
        (π.integrable_seed_expectedSqCost (fun _ ↦ E) (θ i))
    have hint2 : ∀ (i j : Fin n), i ≠ j →
        Integrable (fun rs : Fin n → π.Seed ↦
          (π.tree (rs i)).expectedCost (fun _ ↦ E.chan (θ i)) initAncilla *
            (π.tree (rs j)).expectedCost (fun _ ↦ E.chan (θ j)) initAncilla)
        (Measure.pi νS) := fun i j _ ↦ by
      refine Integrable.mono' (integrable_const ((π.bound : ℝ) * (π.bound : ℝ)))
        (((MeasureTheory.measurePreserving_eval νS i).integrable_comp_of_integrable
          (π.integrable_seed_expectedCost (fun _ ↦ E) (θ i))).aestronglyMeasurable.mul
          ((MeasureTheory.measurePreserving_eval νS j).integrable_comp_of_integrable
            (π.integrable_seed_expectedCost (fun _ ↦ E) (θ j))).aestronglyMeasurable)
        (Eventually.of_forall fun rs ↦ ?_)
      have hbi : 0 ≤ (π.tree (rs i)).expectedCost (fun _ ↦ E.chan (θ i)) initAncilla ∧
          (π.tree (rs i)).expectedCost (fun _ ↦ E.chan (θ i)) initAncilla ≤ π.bound :=
        ⟨(π.tree (rs i)).expectedCost_nonneg _ posSemidef_initAncilla,
          (((π.tree (rs i)).expectedCost_le_queryDepth _ posSemidef_initAncilla).trans_eq
            (by rw [trace_re_initAncilla, mul_one])).trans (Nat.cast_le.mpr (π.depth_le (rs i)))⟩
      have hbj : 0 ≤ (π.tree (rs j)).expectedCost (fun _ ↦ E.chan (θ j)) initAncilla ∧
          (π.tree (rs j)).expectedCost (fun _ ↦ E.chan (θ j)) initAncilla ≤ π.bound :=
        ⟨(π.tree (rs j)).expectedCost_nonneg _ posSemidef_initAncilla,
          (((π.tree (rs j)).expectedCost_le_queryDepth _ posSemidef_initAncilla).trans_eq
            (by rw [trace_re_initAncilla, mul_one])).trans (Nat.cast_le.mpr (π.depth_le (rs j)))⟩
      rw [Real.norm_of_nonneg (mul_nonneg hbi.1 hbj.1)]
      exact mul_le_mul hbi.2 hbj.2 hbj.1 (Nat.cast_nonneg _)
    change ∫ rs : Fin n → π.Seed,
        (QuantumTree.seqTrees n fun i ↦ π.tree (rs i)).expectedSqCost
          (fun i ↦ E.chan (θ i)) initAncilla ∂Measure.pi νS = _
    simp_rw [hpt]
    rw [integral_add (integrable_finsetSum _ fun i _ ↦ hint1 i)
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
          hint2 i j (ne_of_mem_erase hj).symm),
      integral_finsetSum _ fun i _ ↦ hint1 i,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
        hint2 i j (ne_of_mem_erase hj).symm]
    congr 1
    · exact sum_congr rfl fun i _ ↦
        (integral_pi_eval νS i (π.integrable_seed_expectedSqCost (fun _ ↦ E) (θ i))).trans
          (π.integral_expectedSqCost_eq (fun _ ↦ E) (θ i))
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j hj ↦ hint2 i j (ne_of_mem_erase hj).symm]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [integral_pi_mul_of_ne νS (ne_of_mem_erase hj).symm
          (π.integrable_seed_expectedCost (fun _ ↦ E) (θ i))
          (π.integrable_seed_expectedCost (fun _ ↦ E) (θ j)),
        π.integral_expectedCost_eq, π.integral_expectedCost_eq]
  simp_rw [varianceCost_eq_sub]
  rw [π.expectedCost_repeatN E μ, sq_sum_eq_diag_add_offDiag]
  simp_rw [expectedSqCost_eq_integral]
  simp_rw [hsq_at, coe_piProb]
  let νΘ : Fin n → Measure Θ := fun j ↦ (μ j : Measure Θ)
  have hc : ∀ i : Fin n, Integrable (fun d : Θ ↦ π.expectedCostAt (fun _ ↦ E) d) (νΘ i) :=
    fun i ↦ (π.continuous_expectedCostAt (fun _ ↦ E)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : ∀ i : Fin n, Integrable (fun d : Θ ↦ π.expectedSqCostAt (fun _ ↦ E) d) (νΘ i) :=
    fun i ↦ (π.continuous_expectedSqCostAt (fun _ ↦ E)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmul : ∀ i j : Fin n,
      Integrable (fun θ : Fin n → Θ ↦
        π.expectedCostAt (fun _ ↦ E) (θ i) * π.expectedCostAt (fun _ ↦ E) (θ j))
      (Measure.pi νΘ) := fun i j ↦
    (((π.continuous_expectedCostAt (fun _ ↦ E)).comp (_root_.continuous_apply i)).mul
      ((π.continuous_expectedCostAt (fun _ ↦ E)).comp (_root_.continuous_apply j)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiag : ∀ i : Fin n,
      Integrable (fun θ : Fin n → Θ ↦ π.expectedSqCostAt (fun _ ↦ E) (θ i)) (Measure.pi νΘ) :=
    fun i ↦ (MeasureTheory.measurePreserving_eval νΘ i).integrable_comp_of_integrable (hs i)
  rw [integral_add (integrable_finsetSum _ fun i _ ↦ hdiag i)
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hmul i j),
    integral_finsetSum _ fun i _ ↦ hdiag i,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hmul i j]
  have hd_eq : (∑ i : Fin n, ∫ θ, π.expectedSqCostAt (fun _ ↦ E) (θ i) ∂Measure.pi νΘ) =
      ∑ i : Fin n, π.expectedSqCost (fun _ ↦ E) (μ i) :=
    sum_congr rfl fun i _ ↦ integral_pi_eval νΘ i (hs i)
  have hoff_eq : (∑ i : Fin n, ∫ θ, (∑ j ∈ univ.erase i,
      π.expectedCostAt (fun _ ↦ E) (θ i) * π.expectedCostAt (fun _ ↦ E) (θ j)) ∂Measure.pi νΘ) =
      ∑ i : Fin n, ∑ j ∈ univ.erase i,
        π.expectedCost (fun _ ↦ E) (μ i) * π.expectedCost (fun _ ↦ E) (μ j) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hmul i j]
    exact sum_congr rfl fun j hj ↦
      integral_pi_mul_of_ne νΘ (ne_of_mem_erase hj).symm (hc i) (hc j)
  have hcancel : ∀ a b c : ℝ, a + c - (b + c) = a - b := fun _ _ _ ↦ by ring
  rw [hd_eq, hoff_eq, hcancel]
  exact (sum_sub_distrib _ _).symm

theorem errorProbAt_repeatN_coord [DecidableEq HOut] [Nonempty HOut]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (π : QuantumAlg.{w} Unit QIn QOut HOut COut)
    (E : QuantumOracle Θ QIn QOut)
    {F : Θ → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Θ × (DensityState HOut × COut) | q.2 ∈ F q.1})
    {n : ℕ} (i : Fin n) (θ : Fin n → Θ) :
    (π.repeatN n).errorProbAt (fun j ↦ E.onCoord j) (qCoordTarget F i) θ =
      π.errorProbAt (fun _ ↦ E) F (θ i) := by
  simp_rw [errorProbAt_eq_integral]
  change ∫ rs : Fin n → π.Seed,
      (QuantumTree.seqTrees n fun j ↦ π.tree (rs j)).errorProb
        (fun j ↦ E.chan (θ j)) (qCoordTarget F i θ) initAncilla
      ∂Measure.pi (fun _ : Fin n ↦ (π.law : Measure π.Seed)) = _
  have hpt : ∀ rs : Fin n → π.Seed,
      (QuantumTree.seqTrees n fun j ↦ π.tree (rs j)).errorProb
        (fun j ↦ E.chan (θ j)) (qCoordTarget F i θ) initAncilla =
      (π.tree (rs i)).errorProb (fun _ ↦ E.chan (θ i)) (F (θ i)) initAncilla := fun rs ↦
    QuantumTree.errorProb_seqTrees_coord n (fun j ↦ E.chan (θ j)) (fun j ↦ F (θ j))
      (fun j ↦ π.tree (rs j)) i
  simp_rw [hpt]
  exact integral_pi_eval (fun _ : Fin n ↦ (π.law : Measure π.Seed)) i
    (π.integrable_seed_errorProb (fun _ ↦ E) hF (θ i))

theorem distErrorProb_repeatN_coord [DecidableEq HOut] [Nonempty HOut]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    (π : QuantumAlg.{w} Unit QIn QOut HOut COut)
    (E : QuantumOracle Θ QIn QOut)
    {F : Θ → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Θ × (DensityState HOut × COut) | q.2 ∈ F q.1})
    {n : ℕ} (i : Fin n) (μ : Fin n → ProbabilityMeasure Θ) :
    (π.repeatN n).distErrorProb (fun j ↦ E.onCoord j) (qCoordTarget F i) (piProb μ) =
      π.distErrorProb (fun _ ↦ E) F (μ i) := by
  simp_rw [distErrorProb_eq_integral]
  simp_rw [π.errorProbAt_repeatN_coord E hF i, coe_piProb]
  exact integral_pi_eval (fun j ↦ (μ j : Measure Θ)) i
    (π.integrable_errorProbAt (fun _ ↦ E) hF (μ i))

/-- Joint-error union bound for `π.repeatN n`. -/
theorem errorProbAt_repeatN_joint_le [DecidableEq HOut] [Nonempty HOut]
    [SecondCountableTopology Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (π : QuantumAlg.{w} Unit QIn QOut HOut COut)
    (E : QuantumOracle Θ QIn QOut)
    {F : Θ → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Θ × (DensityState HOut × COut) | q.2 ∈ F q.1})
    {n : ℕ} (θ : Fin n → Θ) :
    (π.repeatN n).errorProbAt (fun j ↦ E.onCoord j) (qJointTarget F n) θ ≤
      ∑ i : Fin n, π.errorProbAt (fun _ ↦ E) F (θ i) := by
  have hFc := fun i : Fin n ↦ measurableSet_qCoordTarget hF i
  have hFj := measurableSet_qJointTarget hF n
  calc (π.repeatN n).errorProbAt (fun j ↦ E.onCoord j) (qJointTarget F n) θ
      ≤ ∑ i : Fin n, (π.repeatN n).errorProbAt (fun j ↦ E.onCoord j) (qCoordTarget F i) θ := by
        simp_rw [errorProbAt_eq_integral]
        rw [← integral_finsetSum _ fun i _ ↦
          (π.repeatN n).integrable_seed_errorProb _ (hFc i) θ]
        exact integral_mono ((π.repeatN n).integrable_seed_errorProb _ hFj θ)
          (integrable_finsetSum _ fun i _ ↦
            (π.repeatN n).integrable_seed_errorProb _ (hFc i) θ)
          fun rs ↦ by
            rw [qJointTarget_eq_iInter]
            exact (((π.repeatN n).tree rs).errorProb_iInter_le_sum _ _ posSemidef_initAncilla)
    _ = ∑ i : Fin n, π.errorProbAt (fun _ ↦ E) F (θ i) :=
        sum_congr rfl fun i _ ↦ π.errorProbAt_repeatN_coord E hF i θ

end RepeatN

/-! ### Single-Coordinate Internal Simulation (`simulateCoord`, Section 4) -/

section SimulateCoord

variable {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z} {COut : Type*}
  [TopologicalSpace Θ] [SecondCountableTopology Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
  [MeasurableSpace COut]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [Fintype HOut] [DecidableEq HOut]

omit [TopologicalSpace Θ] [SecondCountableTopology Θ] [CompactSpace Θ] [BorelSpace Θ]
  [Fintype QIn] [DecidableEq QIn] [Fintype QOut] [Fintype HOut] [DecidableEq HOut]
  [MeasurableSpace COut] in
private theorem integral_update_piProb_q {n : ℕ} (μ : Fin n → ProbabilityMeasure Θ) (i : Fin n)
    {f : (Fin n → Θ) → ℝ} (hf : Integrable f (piProb μ : Measure (Fin n → Θ))) :
    ∫ θ_i : Θ, (∫ θ : Fin n → Θ, (by classical exact f (Function.update θ i θ_i))
      ∂(piProb μ : Measure (Fin n → Θ))) ∂(μ i : Measure Θ) =
      ∫ θ : Fin n → Θ, f θ ∂(piProb μ : Measure (Fin n → Θ)) := by
  classical
  let upd : Θ × (Fin n → Θ) → (Fin n → Θ) := fun p ↦ Function.update p.2 i p.1
  have hmp_upd : MeasurePreserving upd
      ((μ i : Measure Θ).prod (Measure.pi fun j ↦ (μ j : Measure Θ)))
      (Measure.pi fun j ↦ (μ j : Measure Θ)) := by
    let eSub := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Θ) (· = i)
    have hmpSub := MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun j : Fin n ↦ (μ j : Measure Θ)) (· = i)
    let ftEq : Fintype {k : Fin n // k = i} := Subtype.fintype (· = i)
    let mEq := @Measure.pi {k : Fin n // k = i} (fun _ ↦ Θ) ftEq _ fun j ↦ (μ j.1 : Measure Θ)
    let mNe := Measure.pi fun j : {k : Fin n // ¬(k = i)} ↦ (μ j.1 : Measure Θ)
    have hprojNe : MeasurePreserving (fun θ : Fin n → Θ ↦ (eSub θ).2)
        (Measure.pi fun j ↦ (μ j : Measure Θ)) mNe :=
      MeasureTheory.measurePreserving_snd.comp hmpSub
    let toEq : Θ → ∀ j : {k : Fin n // k = i}, Θ := fun x _ ↦ x
    have hmpEq : MeasurePreserving toEq (μ i : Measure Θ) mEq := by
      let _ : Unique {k : Fin n // k = i} :=
        ⟨⟨⟨i, rfl⟩⟩, fun ⟨k, hk⟩ ↦ Subtype.ext hk⟩
      have hmEq : mEq = @Measure.pi {k : Fin n // k = i} (fun _ ↦ Θ) Unique.fintype _
          fun _ ↦ (μ i : Measure Θ) := by
        dsimp only [mEq]
        have hft : ftEq = Unique.fintype := Subsingleton.elim _ _
        rw [hft]
        exact congrArg (@Measure.pi _ _ Unique.fintype _) (funext fun ⟨k, hk⟩ ↦ by subst hk; rfl)
      rw [hmEq]
      exact (MeasureTheory.measurePreserving_funUnique (μ i : Measure Θ)
        {k : Fin n // k = i}).symm
    have hprod : MeasurePreserving (Prod.map toEq (fun θ : Fin n → Θ ↦ (eSub θ).2))
        ((μ i : Measure Θ).prod (Measure.pi fun j ↦ (μ j : Measure Θ))) (mEq.prod mNe) :=
      hmpEq.prod hprojNe
    dsimp only [mEq, mNe] at hprod
    have hcomp : MeasurePreserving (eSub.symm ∘ Prod.map toEq (fun θ ↦ (eSub θ).2))
        ((μ i : Measure Θ).prod (Measure.pi fun j ↦ (μ j : Measure Θ)))
        (Measure.pi fun j ↦ (μ j : Measure Θ)) := hmpSub.symm.comp hprod
    convert hcomp using 1
    ext ⟨x, θ⟩ j
    simp only [upd, Function.comp_apply, Prod.map_apply, eSub,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.piEquivPiSubtypeProd_apply,
      toEq]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp only [coe_piProb] at hf ⊢
  let mProd := (μ i : Measure Θ).prod (Measure.pi fun j ↦ (μ j : Measure Θ))
  have hint_comp : Integrable (f ∘ upd) mProd :=
    hmp_upd.integrable_comp_of_integrable hf
  calc ∫ θ_i, (∫ θ, (f ∘ upd) (θ_i, θ) ∂(Measure.pi fun j ↦ (μ j : Measure Θ))) ∂(μ i : Measure Θ)
      = ∫ z, (f ∘ upd) z ∂mProd := (MeasureTheory.integral_prod (f ∘ upd) hint_comp).symm
    _ = ∫ θ, f θ ∂(Measure.map upd mProd) :=
        (integral_map hmp_upd.measurable.aemeasurable
          (by simpa [mProd, hmp_upd.map_eq] using hf.aestronglyMeasurable)).symm
    _ = ∫ θ, f θ ∂(Measure.pi fun j ↦ (μ j : Measure Θ)) := by rw [hmp_upd.map_eq]

omit [SecondCountableTopology Θ] [CompactSpace Θ] in
/-- Simulate an `n`-oracle quantum algorithm `π_n` on a single real quantum oracle placed at
coordinate `i : Fin n`, privately sampling simulated parameters `θ ~ piProb μ`, executing all
calls `j ≠ i` locally via `E_{θ_j}` with `0` real queries, and tracing out coordinates `j ≠ i`
(`Proof_additivity.tex:109–111, 128–132`). -/
@[expose] noncomputable def simulateCoord {n : ℕ}
    (π : QOracleAlgN Θ QIn QOut HOut COut n)
    (E : QuantumOracle Θ QIn QOut) (μ : Fin n → ProbabilityMeasure Θ) (i : Fin n) :
    QOracleAlg Θ QIn QOut HOut COut :=
  let Snew : Type (max u v v' z) := π.Seed × (Fin n → Θ)
  { bound := π.bound
    Seed := Snew
    instMeas := inferInstance
    law := ⟨(π.law : Measure π.Seed).prod (piProb μ : Measure (Fin n → Θ)), inferInstance⟩
    tree := fun p ↦
      ((((π.tree p.1).simCoord (fun j ↦ E.chan (p.2 j)) i).mapHOut
        (QuantumChannel.partialTraceCoord HOut i)).mapCOut fun c ↦ c i)
    depth_le := fun p ↦ by
      simp only [QuantumTree.queryDepth_mapCOut, QuantumTree.queryDepth_mapHOut]
      exact ((π.tree p.1).queryDepth_simCoord_le _ i).trans (π.depth_le p.1)
    measurable_tree :=
      MeasurableQTree.mapCOut (measurable_pi_apply i)
        (MeasurableQTree.mapHOut (QuantumChannel.partialTraceCoord HOut i)
          (MeasurableQTree.simCoord E (fun p : Snew ↦ p.2)
            (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
            (π.measurable_tree.comp measurable_fst))) }

/-- Sum of expected query costs of `simulateCoord i` equals the `n`-fold expected cost of `π`
(`Proof_additivity.tex:109–111, 128–132`). -/
theorem sum_expectedCost_simulateCoord {n : ℕ}
    (π : QOracleAlgN Θ QIn QOut HOut COut n)
    (E : QuantumOracle Θ QIn QOut) (μ : Fin n → ProbabilityMeasure Θ) :
    ∑ i : Fin n, (π.simulateCoord E μ i).expectedCost (fun _ ↦ E) (μ i) =
      π.expectedCost (fun i ↦ E.onCoord i) (piProb μ) := by
  classical
  have hcc_le : ∀ (r : π.Seed) (θ : Fin n → Θ) (i : Fin n),
      0 ≤ (π.tree r).coordCost (fun j ↦ E.chan (θ j)) i initAncilla ∧
        (π.tree r).coordCost (fun j ↦ E.chan (θ j)) i initAncilla ≤ π.bound := fun r θ i ↦ by
    refine ⟨(π.tree r).coordCost_nonneg _ i posSemidef_initAncilla, ?_⟩
    have hsum := (π.tree r).sum_coordCost (fun j ↦ E.chan (θ j)) initAncilla
    exact (single_le_sum (fun j _ ↦ (π.tree r).coordCost_nonneg _ j posSemidef_initAncilla)
      (mem_univ i)).trans ((hsum.trans_le
        (((π.tree r).expectedCost_le_queryDepth _ posSemidef_initAncilla).trans_eq
          (by rw [trace_re_initAncilla, mul_one]))).trans (Nat.cast_le.mpr (π.depth_le r)))
  have hcc_meas_joint : ∀ i : Fin n,
      Measurable fun p : π.Seed × (Fin n → Θ) ↦
        (π.tree p.1).coordCost (fun j ↦ E.chan (p.2 j)) i initAncilla := fun i ↦ by
    refine (π.measurable_tree.comp measurable_fst).measurable_coordCost
      (fun anc idx x₁ x₂ y₁ y₂ ↦ ?_) i (fun _ _ ↦ measurable_const)
    have hcont : Continuous fun θ : Θ ↦
        (((E.chan θ).amplified anc).apply (Matrix.single x₁ x₂ 1)) y₁ y₂ :=
      (_root_.continuous_apply y₂).comp
        ((_root_.continuous_apply y₁).comp
          (E.continuous_amplified_joint anc continuous_id continuous_const))
    exact hcont.measurable.comp ((measurable_pi_apply idx).comp measurable_snd)
  have hcc_cont : ∀ i : Fin n,
      Continuous fun θ : Fin n → Θ ↦
        ∫ r, (π.tree r).coordCost (fun j ↦ E.chan (θ j)) i initAncilla
          ∂(π.law : Measure π.Seed) := fun i ↦ by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ : π.Seed ↦ (π.bound : ℝ))
      (fun θ ↦ ((hcc_meas_joint i).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (fun θ ↦ Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (hcc_le r θ i).1]; exact (hcc_le r θ i).2)
      (integrable_const _)
      (Eventually.of_forall fun r ↦
        (π.tree r).continuous_coordCost E i (fun _ ↦ initAncilla) continuous_const)
  have heach : ∀ i : Fin n, (π.simulateCoord E μ i).expectedCost (fun _ ↦ E) (μ i) =
      ∫ θ : Fin n → Θ,
        (∫ r, (π.tree r).coordCost (fun j ↦ E.chan (θ j)) i initAncilla
          ∂(π.law : Measure π.Seed)) ∂(piProb μ : Measure (Fin n → Θ)) := fun i ↦ by
    rw [expectedCost_eq_integral]
    simp_rw [← (π.simulateCoord E μ i).integral_expectedCost_eq]
    have hstep : ∀ θ_i : Θ,
        ∫ p : (π.simulateCoord E μ i).Seed,
          ((π.simulateCoord E μ i).tree p).expectedCost (fun _ ↦ E.chan θ_i) initAncilla
          ∂((π.simulateCoord E μ i).law : Measure _) =
        ∫ θ : Fin n → Θ,
          (∫ r, (π.tree r).coordCost (fun j ↦ E.chan (Function.update θ i θ_i j)) i initAncilla
            ∂(π.law : Measure π.Seed)) ∂(piProb μ : Measure (Fin n → Θ)) := fun θ_i ↦ by
      have hpt : ∀ p : π.Seed × (Fin n → Θ),
          ((π.simulateCoord E μ i).tree p).expectedCost (fun _ ↦ E.chan θ_i) initAncilla =
            (π.tree p.1).coordCost (fun j ↦ E.chan (Function.update p.2 i θ_i j)) i initAncilla :=
        fun ⟨r, θ⟩ ↦ by
          dsimp only [simulateCoord]
          rw [QuantumTree.expectedCost_mapCOut, QuantumTree.expectedCost_mapHOut]
          exact (π.tree r).expectedCost_simCoord (fun j ↦ E.chan (θ j)) (E.chan θ_i) i
            (fun j ↦ E.chan (Function.update θ i θ_i j))
            (by simp) (fun j hj ↦ by simp [hj]) initAncilla
      have hupd_meas : Measurable fun θ : Fin n → Θ ↦ Function.update θ i θ_i := by
        refine measurable_pi_iff.mpr fun j ↦ ?_
        by_cases hj : j = i
        · subst hj; simp [measurable_const]
        · simpa [hj] using measurable_pi_apply j
      have hint_prod : Integrable
          (fun p : π.Seed × (Fin n → Θ) ↦
            (π.tree p.1).coordCost (fun j ↦ E.chan (Function.update p.2 i θ_i j)) i initAncilla)
          ((π.law : Measure π.Seed).prod (piProb μ : Measure (Fin n → Θ))) :=
        Integrable.mono' (integrable_const (π.bound : ℝ))
          ((hcc_meas_joint i).comp
            (measurable_fst.prodMk (hupd_meas.comp measurable_snd))).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            rw [Real.norm_of_nonneg (hcc_le p.1 _ i).1]; exact (hcc_le p.1 _ i).2)
      change ∫ p : π.Seed × (Fin n → Θ), _
          ∂((π.law : Measure π.Seed).prod (piProb μ : Measure (Fin n → Θ))) = _
      simp_rw [hpt]
      exact integral_prod_symm _ hint_prod
    simp_rw [hstep]
    exact integral_update_piProb_q μ i
      ((hcc_cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp_rw [heach]
  rw [← integral_finsetSum _ fun i _ ↦
    (hcc_cont i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  rw [expectedCost_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  have hint_r : ∀ i : Fin n,
      Integrable (fun r : π.Seed ↦ (π.tree r).coordCost (fun j ↦ E.chan (θ j)) i initAncilla)
      (π.law : Measure π.Seed) := fun i ↦
    Integrable.mono' (integrable_const (π.bound : ℝ))
      ((hcc_meas_joint i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (hcc_le r θ i).1]; exact (hcc_le r θ i).2)
  dsimp only
  rw [← integral_finsetSum _ fun i _ ↦ hint_r i]
  simp_rw [QuantumTree.sum_coordCost]
  exact π.integral_expectedCost_eq (fun i ↦ E.onCoord i) θ

omit [CompactSpace Θ] in
/-- Pointwise Born-rule error probability of `simulateCoord i` at `θ_i ∈ Θ`. -/
theorem errorProbAt_simulateCoord {n : ℕ}
    (π : QOracleAlgN Θ QIn QOut HOut COut n)
    (E : QuantumOracle Θ QIn QOut)
    {F : Θ → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Θ × (DensityState HOut × COut) | q.2 ∈ F q.1})
    (μ : Fin n → ProbabilityMeasure Θ) (i : Fin n) (θ_i : Θ) :
    (π.simulateCoord E μ i).errorProbAt (fun _ ↦ E) F θ_i =
      ∫ θ : Fin n → Θ,
        (by
          classical
          exact π.errorProbAt (fun j ↦ E.onCoord j) (qCoordTarget F i) (Function.update θ i θ_i))
        ∂(piProb μ : Measure (Fin n → Θ)) := by
  classical
  have hFc := measurableSet_qCoordTarget hF i
  have hpt : ∀ p : π.Seed × (Fin n → Θ),
      ((π.simulateCoord E μ i).tree p).errorProb (fun _ ↦ E.chan θ_i) (F θ_i) initAncilla =
        (π.tree p.1).errorProb (fun j ↦ E.chan (Function.update p.2 i θ_i j))
          (qCoordTarget F i (Function.update p.2 i θ_i)) initAncilla := fun ⟨r, θ⟩ ↦ by
    dsimp only [simulateCoord]
    rw [QuantumTree.errorProb_mapCOut,
      QuantumTree.errorProb_mapHOut_partialTrace i _ _ _ posSemidef_initAncilla,
      (π.tree r).errorProb_simCoord (fun j ↦ E.chan (θ j)) (E.chan θ_i) i
        (fun j ↦ E.chan (Function.update θ i θ_i j))
        (by simp) (fun j hj ↦ by simp [hj]) _ initAncilla]
    refine congrArg (fun S ↦ (π.tree r).errorProb _ S initAncilla) ?_
    ext p; simp [mem_qCoordTarget_iff]
  have hupd_meas : Measurable fun θ : Fin n → Θ ↦ Function.update θ i θ_i := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst hj; simp [measurable_const]
    · simpa [hj] using measurable_pi_apply j
  have hint_prod : Integrable
      (fun p : π.Seed × (Fin n → Θ) ↦
        (π.tree p.1).errorProb (fun j ↦ E.chan (Function.update p.2 i θ_i j))
          (qCoordTarget F i (Function.update p.2 i θ_i)) initAncilla)
      ((π.law : Measure π.Seed).prod (piProb μ : Measure (Fin n → Θ))) :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((π.measurable_joint_errorProb (fun j ↦ E.onCoord j) hFc).comp
        (measurable_fst.prodMk (hupd_meas.comp measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg ((π.tree p.1).errorProb_nonneg _ _ posSemidef_initAncilla)]
        exact ((π.tree p.1).errorProb_le_trace_re _ _ posSemidef_initAncilla).trans_eq
          trace_re_initAncilla)
  simp_rw [errorProbAt_eq_integral]
  change ∫ p : π.Seed × (Fin n → Θ), _
      ∂((π.law : Measure π.Seed).prod (piProb μ : Measure (Fin n → Θ))) = _
  simp_rw [hpt]
  exact integral_prod_symm _ hint_prod

omit [CompactSpace Θ] in
/-- Distributional Born-rule error of `simulateCoord i` under `μ i` equals coordinate-`i` error of
`π` under `piProb μ`. -/
theorem distErrorProb_simulateCoord {n : ℕ}
    (π : QOracleAlgN Θ QIn QOut HOut COut n)
    (E : QuantumOracle Θ QIn QOut)
    {F : Θ → Set (DensityState HOut × COut)}
    (hF : MeasurableSet {q : Θ × (DensityState HOut × COut) | q.2 ∈ F q.1})
    (μ : Fin n → ProbabilityMeasure Θ) (i : Fin n) :
    (π.simulateCoord E μ i).distErrorProb (fun _ ↦ E) F (μ i) =
      π.distErrorProb (fun j ↦ E.onCoord j) (qCoordTarget F i) (piProb μ) := by
  simp_rw [distErrorProb_eq_integral]
  simp_rw [π.errorProbAt_simulateCoord E hF μ i]
  exact integral_update_piProb_q μ i
    (π.integrable_errorProbAt (fun j ↦ E.onCoord j) (measurableSet_qCoordTarget hF i) (piProb μ))

end SimulateCoord

/-! ### Isometric Embedding of Classical Randomized Algorithms (`ofClassicalAlg`) -/

section OfClassicalAlg

private def ofSkeletonAux {X Y COut : Type*} :
    OracleTree X Y Unit → (List Y → COut) → OracleTree X Y COut
  | .leaf (), lbl => .leaf (lbl [])
  | .query x next, lbl => .query x fun y ↦ ofSkeletonAux (next y) fun ys ↦ lbl (y :: ys)

private theorem ofSkeletonAux_eq {X Y COut : Type*} (o₀ : COut) :
    ∀ t : OracleTree X Y COut, ofSkeletonAux t.skeleton (t.outputOr o₀) = t
  | .leaf _ => rfl
  | .query x next => by
      simp only [OracleTree.skeleton, OracleTree.map, ofSkeletonAux]
      exact congrArg (OracleTree.query x) (funext fun y ↦ ofSkeletonAux_eq o₀ (next y))

private theorem measurableQTree_ofSkeletonAux {α X Y COut : Type*}
    [MeasurableSpace α] [MeasurableSpace COut] [Fintype X] [Fintype Y]
    (s : OracleTree X Y Unit) :
    ∀ {lbl : α → List Y → COut}, (∀ ys, Measurable fun r ↦ lbl r ys) →
      MeasurableQTree (fun r ↦ QuantumTree.ofOracleTree (ofSkeletonAux s (lbl r))) := by
  induction s with
  | leaf u =>
    intro lbl hlbl
    cases u
    exact .halt 1 _ _ (fun r _ ↦ lbl r [])
      (fun _ _ _ _ _ ↦ measurable_const) (fun _ ↦ hlbl [])
  | query x next ih =>
    intro lbl hlbl
    refine .measure 1 (1 * Fintype.card X) _ _
      (fun _ r ↦ .call 1 ()
        (.measure (Fintype.card Y) 1
          (QuantumChannel.basisMeasOp Y)
          (QuantumChannel.isTracePreservingFamily_basisMeasOp Y)
          fun b ↦ QuantumTree.ofOracleTree
            (ofSkeletonAux (next ((Fintype.equivFin Y).symm b))
              (fun ys ↦ lbl r (((Fintype.equivFin Y).symm b) :: ys)))))
      (fun _ _ _ _ _ ↦ measurable_const) fun _ ↦
        .call 1 () _ (.measure (Fintype.card Y) 1
          (fun _ ↦ QuantumChannel.basisMeasOp Y)
          (fun _ ↦ QuantumChannel.isTracePreservingFamily_basisMeasOp Y)
          _ (fun _ _ _ _ _ ↦ measurable_const)
          fun b ↦ ih _ fun ys ↦ hlbl _)

private theorem measurableQTree_ofOracleTree {X Y COut : Type*}
    [Fintype X] [Fintype Y] [MeasurableSpace COut] [Nonempty COut]
    (π : ClassicalAlg.{w} X Y COut) :
    MeasurableQTree (fun r : π.Seed ↦ QuantumTree.ofOracleTree (π.tree r)) := by
  classical
  let o₀ : COut := Classical.arbitrary COut
  let dflt : QuantumTree Unit X Y Unit COut 1 :=
    QuantumTree.haltConst 1 (DensityState.basis ()) o₀
  have hS : ∀ S : Finset (OracleTree X Y Unit),
      MeasurableQTree (fun r : π.Seed ↦
        if (π.tree r).skeleton ∈ S then QuantumTree.ofOracleTree (π.tree r) else dflt) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact (MeasurableQTree.const dflt).congr fun r ↦ by simp
    | @insert s S _ ih =>
      refine .piece (π.measurableSet_skeleton s)
        (f₁ := fun r ↦ QuantumTree.ofOracleTree (ofSkeletonAux s ((π.tree r).outputOr o₀)))
        (measurableQTree_ofSkeletonAux s (lbl := fun r ↦ (π.tree r).outputOr o₀)
          (fun ys ↦ π.measurable_outputOr o₀ ys))
        ih fun r ↦ ?_
      by_cases h1 : (π.tree r).skeleton = s
      · simp only [Set.mem_ofPred_eq, h1, mem_insert_self, ↓reduceIte]
        rw [← h1, ofSkeletonAux_eq]
      · simp [h1]
  refine (hS (OracleTree.skeletonsLe π.bound)).congr fun r ↦ ?_
  have hmem : (π.tree r).skeleton ∈ OracleTree.skeletonsLe π.bound :=
    (OracleTree.mem_skeletonsLe_iff _ _).mpr (by simpa using π.depth_le r)
  simp [hmem]

/-- Embed any `ClassicalAlg.{w} X Y COut` as a classical-output `QuantumAlg.{w} Unit X Y Unit COut`
preserving worst-case query cost, expected query cost, and error probability over
`QuantumOracle.ofClassical N`. -/
noncomputable def ofClassicalAlg {X Y COut : Type*}
    [Fintype X] [Fintype Y] [MeasurableSpace COut] [Nonempty COut]
    (π : ClassicalAlg.{w} X Y COut) :
    QuantumAlg.{w} Unit X Y Unit COut where
  bound := π.bound
  Seed := π.Seed
  instMeas := π.instMeas
  law := π.law
  tree r := QuantumTree.ofOracleTree (π.tree r)
  depth_le r := (QuantumTree.queryDepth_ofOracleTree _).trans_le (π.depth_le r)
  measurable_tree := measurableQTree_ofOracleTree π

@[simp] theorem worstCost_ofClassicalAlg {X Y COut : Type*}
    [Fintype X] [Fintype Y] [MeasurableSpace COut] [Nonempty COut]
    (π : ClassicalAlg.{w} X Y COut) :
    (ofClassicalAlg π).worstCost = π.worstCost := by
  refine le_antisymm ?_ ?_
  · rw [worstCost_le_iff]
    intro r
    dsimp only [ofClassicalAlg]
    rw [QuantumTree.queryDepth_ofOracleTree]
    exact π.depth_le_worstCost r
  · rw [ClassicalAlg.worstCost_le_iff]
    intro r
    have h := (ofClassicalAlg π).depth_le_worstCost r
    dsimp only [ofClassicalAlg] at h
    rwa [QuantumTree.queryDepth_ofOracleTree] at h

@[simp] theorem expectedCostAt_ofClassicalAlg {Θ X Y COut : Type*}
    [TopologicalSpace Θ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace COut] [Nonempty COut]
    (π : ClassicalAlg.{w} X Y COut) (N : ClassicalOracle Θ X Y) (θ : Θ) :
    (ofClassicalAlg π).expectedCostAt (fun _ ↦ QuantumOracle.ofClassical N) θ =
      π.expectedCostAt N θ := by
  rw [← (ofClassicalAlg π).integral_expectedCost_eq, ← π.integral_expectedCost_eq]
  exact integral_congr_ae (Eventually.of_forall fun r ↦
    QuantumTree.expectedCost_ofOracleTree N θ (π.tree r))

@[simp] theorem expectedCost_ofClassicalAlg {Θ X Y COut : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace COut] [Nonempty COut]
    (π : ClassicalAlg.{w} X Y COut) (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) :
    (ofClassicalAlg π).expectedCost (fun _ ↦ QuantumOracle.ofClassical N) μ =
      π.expectedCost N μ := by
  rw [expectedCost_eq_integral, ClassicalAlg.expectedCost_eq_integral]
  simp_rw [expectedCostAt_ofClassicalAlg π N]

@[simp] theorem errorProbAt_ofClassicalAlg {Θ X Y COut : Type*}
    [TopologicalSpace Θ] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace COut] [Nonempty COut]
    (π : ClassicalAlg.{w} X Y COut) (N : ClassicalOracle Θ X Y)
    (F : Θ → Set COut) (θ : Θ) :
    (ofClassicalAlg π).errorProbAt (fun _ ↦ QuantumOracle.ofClassical N)
        (fun d ↦ Set.univ ×ˢ F d) θ =
      π.errorProbAt N F θ := by
  rw [errorProbAt_eq_integral, ClassicalAlg.errorProbAt_eq_integral]
  exact integral_congr_ae (Eventually.of_forall fun r ↦
    QuantumTree.errorProb_ofOracleTree N F θ (π.tree r))

@[simp] theorem distErrorProb_ofClassicalAlg {Θ X Y COut : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace COut] [Nonempty COut]
    (π : ClassicalAlg.{w} X Y COut) (N : ClassicalOracle Θ X Y)
    (F : Θ → Set COut) (μ : ProbabilityMeasure Θ) :
    (ofClassicalAlg π).distErrorProb (fun _ ↦ QuantumOracle.ofClassical N)
        (fun d ↦ Set.univ ×ˢ F d) μ =
      π.distErrorProb N F μ := by
  rw [distErrorProb_eq_integral, ClassicalAlg.distErrorProb_eq_integral]
  simp_rw [errorProbAt_ofClassicalAlg π N F]

end OfClassicalAlg

end QuantumAlg

end Papers.arxiv_2408_15570
