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


public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import PaperLib.Optimization.Minimax.KyFan
public import Papers.arxiv_2408_15570.ClassicalSim
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Classical Oracle Problems and Algorithm Minimax Duality

This module defines classical distributional (`P_D`) and randomized (`P_R`) oracle problems,
their complexity measures `D`, `D̄`, `R`, `R̄`, `R̄_D` on `[P_C, ε]`, `[P_C, ε]^n`, `[P_C^n, ε]`,
and Appendix B minimax duality (`Prop_minimax`, `Lem_finite_minimax`, `Lem_inf_minimax`,
`R̄([P_R, ε]) = R̄_D([P_R, ε])`).
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter MeasureTheory PaperLib Set Topology
open scoped ENNReal NNReal

universe u v v' w

/-! ### Section 2.1: Classical Distributional (`P_D`) and Randomized (`P_R`) Oracle Problems -/

/-- A classical distributional oracle problem `P_D = (F_Θ, N_Θ, μ)` (`Preliminaries.tex:18–31`,
`Technical.tex:3–6`): a compact metric parameter space `Θ`, target subsets `F_θ ⊆ ℝ^d` (`d ≥ 1`),
a classical stochastic oracle `N_Θ` with finite input/output alphabets `X, Y`, and an input Borel
probability distribution `μ ∈ P(Θ)`, satisfying the standing non-emptiness assumption
`[P_D, ε] ≠ ∅` for all `ε > 0` (`Technical.tex:4`). -/
structure DistProblem (Θ X Y : Type u) (d : ℕ) [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [Fintype X] [Fintype Y] [NeZero d] where
  /-- Target subset family `F_Θ : θ ↦ F_θ ⊆ ℝ^d`. -/
  target : Θ → Set (EuclideanSpace ℝ (Fin d))
  /-- Borel measurability of the target graph `{(θ, y) ∈ Θ × ℝ^d | y ∈ F_θ}`. -/
  measurableSet_target : MeasurableSet {p : Θ × EuclideanSpace ℝ (Fin d) | p.2 ∈ target p.1}
  /-- Classical stochastic oracle family `N_Θ`. -/
  oracle : ClassicalOracle Θ X Y
  /-- Input parameter distribution `μ ∈ P(Θ)`. -/
  dist : ProbabilityMeasure Θ
  /-- Standing assumption (`Technical.tex:4`): `[P_D, ε] ≠ ∅` for every `ε > 0`. -/
  feasible_pos : ∀ ε : ℝ, 0 < ε →
    ∃ π : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)),
      π.distErrorProb oracle target dist ≤ ε

/-- A classical randomized oracle problem `P_R = (F_Θ, N_Θ)` (`Preliminaries.tex:37–54`,
`Technical.tex:3–6`) on a nonempty compact metric parameter space `Θ` with target subsets
`F_θ ⊆ ℝ^d` (`d ≥ 1`) and standing non-emptiness `[P_R, ε] ≠ ∅` for every `ε > 0`. -/
structure RandProblem (Θ X Y : Type u) (d : ℕ) [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] [Fintype X] [Fintype Y] [NeZero d] where
  /-- Target subset family `F_Θ : θ ↦ F_θ ⊆ ℝ^d`. -/
  target : Θ → Set (EuclideanSpace ℝ (Fin d))
  /-- Borel measurability of the target graph `{(θ, y) ∈ Θ × ℝ^d | y ∈ F_θ}`. -/
  measurableSet_target : MeasurableSet {p : Θ × EuclideanSpace ℝ (Fin d) | p.2 ∈ target p.1}
  /-- Classical stochastic oracle family `N_Θ`. -/
  oracle : ClassicalOracle Θ X Y
  /-- Standing assumption (`Technical.tex:4`): `[P_R, ε] ≠ ∅` for every `ε > 0`. -/
  feasible_pos : ∀ ε : ℝ, 0 < ε →
    ∃ π : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)),
      ∀ θ : Θ, π.errorProbAt oracle target θ ≤ ε

namespace DistProblem

variable {Θ X Y : Type u} {d : ℕ} [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [Fintype X] [Fintype Y] [NeZero d]

/-- `[P_D, ε]`: algorithms solving `P_D` with distributional error `≤ ε`
(`Preliminaries.tex:20`). -/
@[expose] def feasible (P : DistProblem Θ X Y d) (ε : ℝ) :
    Set (OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d))) :=
  {π | π.distErrorProb P.oracle P.target P.dist ≤ ε}

/-- `[P_D, ε]^n`: `n`-oracle algorithms solving `P_D^n` under `μ^n` with error `≤ ε` on *each*
coordinate `i : Fin n` (`Preliminaries.tex:21`, `Introduction.tex:141`). -/
@[expose] def feasibleCoord (P : DistProblem Θ X Y d) (n : ℕ) (ε : ℝ) :
    Set (OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n) :=
  {π | ∀ i : Fin n, π.distErrorProb (P.oracle.prod n) (coordTarget P.target i)
    (iidProb n P.dist) ≤ ε}

/-- `[P_D^n, ε]`: `n`-oracle algorithms solving `P_D^n` under `μ^n` with joint error `≤ ε` on
*all `n` coordinates simultaneously* (`Introduction.tex:142`). -/
@[expose] def feasibleJoint (P : DistProblem Θ X Y d) (n : ℕ) (ε : ℝ) :
    Set (OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n) :=
  {π | π.distErrorProb (P.oracle.prod n) (jointTarget P.target n) (iidProb n P.dist) ≤ ε}

/-- `D̄([P_D, ε]) := inf_{π ∈ [P_D, ε]} E_μ[π]` (`Preliminaries.tex:25`). -/
@[expose] noncomputable def exp (P : DistProblem Θ X Y d) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasible ε, π.1.expectedCost P.oracle P.dist

/-- `D̄([P_D, ε]^n) := inf_{π_n ∈ [P_D, ε]^n} E_{μ^n}[π_n]` (`Preliminaries.tex:26`). -/
@[expose] noncomputable def expCoord (P : DistProblem Θ X Y d) (n : ℕ) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasibleCoord n ε, π.1.expectedCost (P.oracle.prod n) (iidProb n P.dist)

theorem expCoord_eq_iInf (P : DistProblem Θ X Y d) (n : ℕ) (ε : ℝ) :
    P.expCoord n ε =
      ⨅ π : P.feasibleCoord n ε, π.1.expectedCost (P.oracle.prod n) (iidProb n P.dist) := rfl

/-- `D̄([P_D^n, ε]) := inf_{π_n ∈ [P_D^n, ε]} E_{μ^n}[π_n]`. -/
@[expose] noncomputable def expJoint (P : DistProblem Θ X Y d) (n : ℕ) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasibleJoint n ε, π.1.expectedCost (P.oracle.prod n) (iidProb n P.dist)

theorem expJoint_eq_iInf (P : DistProblem Θ X Y d) (n : ℕ) (ε : ℝ) :
    P.expJoint n ε =
      ⨅ π : P.feasibleJoint n ε, π.1.expectedCost (P.oracle.prod n) (iidProb n P.dist) := rfl

/-- `D([P_D, ε]) := min_{π ∈ [P_D, ε]} |π|` (`Preliminaries.tex:29`). -/
@[expose] noncomputable def worst (P : DistProblem Θ X Y d) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasible ε, π.1.worstCost

/-- `D([P_D, ε]^n) := min_{π_n ∈ [P_D, ε]^n} |π_n|` (`Preliminaries.tex:30`). -/
@[expose] noncomputable def worstCoord (P : DistProblem Θ X Y d) (n : ℕ) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasibleCoord n ε, π.1.worstCost

/-- `D([P_D^n, ε]) := min_{π_n ∈ [P_D^n, ε]} |π_n|`. -/
@[expose] noncomputable def worstJoint (P : DistProblem Θ X Y d) (n : ℕ) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasibleJoint n ε, π.1.worstCost

theorem feasible_mono (P : DistProblem Θ X Y d) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    P.feasible ε₁ ⊆ P.feasible ε₂ :=
  fun π (hπ : π.distErrorProb P.oracle P.target P.dist ≤ ε₁) ↦ hπ.trans h

private theorem measurableSet_coord (P : DistProblem Θ X Y d) {n : ℕ} (i : Fin n) :
    MeasurableSet
      {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
        p.2 ∈ coordTarget P.target i p.1} := by
  change MeasurableSet
    ((fun p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦ (p.1 i, p.2 i)) ⁻¹'
      {q | q.2 ∈ P.target q.1})
  exact P.measurableSet_target.preimage (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))

private theorem measurableSet_joint (P : DistProblem Θ X Y d) (n : ℕ) :
    MeasurableSet
      {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
        p.2 ∈ jointTarget P.target n p.1} := by
  have heq : {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
      p.2 ∈ jointTarget P.target n p.1} =
      ⋂ j : Fin n, {p | p.2 ∈ coordTarget P.target j p.1} := by
    ext ⟨θ, o⟩; simp [mem_jointTarget_iff, mem_coordTarget_iff]
  rw [heq]
  exact MeasurableSet.iInter P.measurableSet_coord

/-- Joint feasibility `[P_D^n, ε]` implies coordinate feasibility `[P_D, ε]^n`. -/
theorem feasibleJoint_subset_feasibleCoord (P : DistProblem Θ X Y d) (n : ℕ) (ε : ℝ) :
    P.feasibleJoint n ε ⊆ P.feasibleCoord n ε := by
  intro π hπ i
  refine le_trans ?_ hπ
  refine integral_mono (π.integrable_errorProbAt _ (P.measurableSet_coord i) _)
    (π.integrable_errorProbAt _ (P.measurableSet_joint n) _)
    fun θ ↦ integral_mono (π.integrable_tree_errorProb_seed _ (P.measurableSet_coord i) θ)
      (π.integrable_tree_errorProb_seed _ (P.measurableSet_joint n) θ)
      fun r ↦ OracleTree.errorProb_coord_le_joint P.oracle P.target i θ _

/-- Coordinate feasibility at error `ε / n` implies joint feasibility `[P_D^n, ε]` by union
bound. -/
theorem feasibleCoord_div_subset_feasibleJoint (P : DistProblem Θ X Y d) {n : ℕ} (hn : 0 < n)
    (ε : ℝ) :
    P.feasibleCoord n (ε / n) ⊆ P.feasibleJoint n ε := by
  intro π hπ
  have hFc := fun i : Fin n ↦ P.measurableSet_coord i
  have hFj := P.measurableSet_joint n
  calc π.distErrorProb (P.oracle.prod n) (jointTarget P.target n) (iidProb n P.dist)
      ≤ ∑ i : Fin n, π.distErrorProb (P.oracle.prod n) (coordTarget P.target i)
          (iidProb n P.dist) := by
        simp_rw [ClassicalAlg.distErrorProb_eq_integral]
        rw [← integral_finsetSum _ fun i _ ↦ π.integrable_errorProbAt _ (hFc i) _]
        refine integral_mono (π.integrable_errorProbAt _ hFj _)
          (integrable_finsetSum _ fun i _ ↦ π.integrable_errorProbAt _ (hFc i) _) fun θ ↦ ?_
        simp_rw [ClassicalAlg.errorProbAt_eq_integral]
        rw [← integral_finsetSum _ fun i _ ↦ π.integrable_tree_errorProb_seed _ (hFc i) θ]
        exact integral_mono (π.integrable_tree_errorProb_seed _ hFj θ)
          (integrable_finsetSum _ fun i _ ↦ π.integrable_tree_errorProb_seed _ (hFc i) θ)
          fun r ↦ OracleTree.errorProb_joint_le_sum_coord P.oracle P.target θ _
    _ ≤ ∑ _ : Fin n, ε / (n : ℝ) := sum_le_sum fun i _ ↦ hπ i
    _ = ε := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hn.ne')

theorem feasibleCoord_zero_eq_feasibleJoint_zero (P : DistProblem Θ X Y d) (n : ℕ) :
    P.feasibleCoord n 0 = P.feasibleJoint n 0 := by
  refine Subset.antisymm ?_ (P.feasibleJoint_subset_feasibleCoord n 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro π _
    change π.distErrorProb _ _ _ ≤ 0
    have h0 : ∀ (t : OracleTree (Fin 0 × X) Y (Fin 0 → EuclideanSpace ℝ (Fin d))) (θ : Fin 0 → Θ),
        t.errorProb (P.oracle.prod 0) (jointTarget P.target 0) θ = 0 := fun t θ ↦ by
      induction t with
      | leaf o =>
        classical
        rw [OracleTree.errorProb_leaf, jointTarget_zero]
        simp
      | query q _ ih => simp [ih]
    simp [ClassicalAlg.distErrorProb_eq_integral, ClassicalAlg.errorProbAt_eq_integral, h0]
  · simpa using P.feasibleCoord_div_subset_feasibleJoint hn 0

/-- If `[P_D, ε]` is nonempty, so is `[P_D, ε]^n` via `n`-fold independent repetition. -/
theorem feasibleCoord_nonempty (P : DistProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (h : (P.feasible ε).Nonempty) : (P.feasibleCoord n ε).Nonempty := by
  obtain ⟨π, hπ⟩ := h
  have hiid : iidProb n P.dist = piProb fun _ : Fin n ↦ P.dist :=
    Subtype.ext (by simp [coe_iidProb, coe_piProb])
  refine ⟨π.repeatN n, fun i ↦ ?_⟩
  rwa [hiid, π.distErrorProb_repeatN_coord P.oracle P.measurableSet_target i]

/-- For every `ε > 0`, the joint feasible set `[P_D^n, ε]` is nonempty. -/
theorem feasibleJoint_nonempty_pos (P : DistProblem Θ X Y d) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (P.feasibleJoint n ε).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ClassicalAlg.const Fin.elim0 ∈ P.feasibleJoint 0 0 := by
      rw [← P.feasibleCoord_zero_eq_feasibleJoint_zero 0]
      exact fun i ↦ Fin.elim0 i
    exact ⟨ClassicalAlg.const Fin.elim0, le_trans h0 hε.le⟩
  · have hpos : 0 < ε / (n : ℝ) := div_pos hε (Nat.cast_pos.mpr hn)
    obtain ⟨π, hπ⟩ := P.feasibleCoord_nonempty n (P.feasible_pos _ hpos)
    exact ⟨π, P.feasibleCoord_div_subset_feasibleJoint hn ε hπ⟩

/-- Expected distributional complexity `D̄([P_D, ε])` is nonnegative. -/
theorem exp_nonneg (P : DistProblem Θ X Y d) (ε : ℝ) : 0 ≤ P.exp ε :=
  Real.iInf_nonneg fun π ↦ π.1.expectedCost_nonneg P.oracle P.dist

/-- Expected distributional complexity `D̄([P_D, ε])` is nonincreasing in `ε`. -/
theorem exp_anti (P : DistProblem Θ X Y d) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂)
    (hne : (P.feasible ε₁).Nonempty) :
    P.exp ε₂ ≤ P.exp ε₁ := by
  have : Nonempty (P.feasible ε₁) := hne.to_subtype
  unfold exp
  refine le_ciInf fun π ↦ ciInf_le ⟨(0 : ℝ), by
    rintro _ ⟨σ, rfl⟩
    exact σ.1.expectedCost_nonneg _ _⟩
    (⟨π.1, P.feasible_mono h π.2⟩ : P.feasible ε₂)

/-- Expected coordinate complexity is at most worst-case coordinate complexity. -/
theorem expCoord_le_worstCoord (P : DistProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (hne : (P.feasibleCoord n ε).Nonempty) :
    P.expCoord n ε ≤ P.worstCoord n ε := by
  have : Nonempty (P.feasibleCoord n ε) := hne.to_subtype
  obtain ⟨π, hπ⟩ : ∃ π : P.feasibleCoord n ε, π.1.worstCost = P.worstCoord n ε :=
    Nat.sInf_mem (Set.range_nonempty fun σ : P.feasibleCoord n ε ↦ σ.1.worstCost)
  rw [← hπ]
  unfold expCoord
  exact (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩ π).trans
    (π.1.expectedCost_le_worstCost _ _)

/-- Expected joint complexity is at most worst-case joint complexity. -/
theorem expJoint_le_worstJoint (P : DistProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (hne : (P.feasibleJoint n ε).Nonempty) :
    P.expJoint n ε ≤ P.worstJoint n ε := by
  have : Nonempty (P.feasibleJoint n ε) := hne.to_subtype
  obtain ⟨π, hπ⟩ : ∃ π : P.feasibleJoint n ε, π.1.worstCost = P.worstJoint n ε :=
    Nat.sInf_mem (Set.range_nonempty fun σ : P.feasibleJoint n ε ↦ σ.1.worstCost)
  rw [← hπ]
  unfold expJoint
  exact (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩ π).trans
    (π.1.expectedCost_le_worstCost _ _)

end DistProblem

namespace RandProblem

variable {Θ X Y : Type u} {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [Fintype X] [Fintype Y] [NeZero d]

/-- View a randomized problem `P_R` under a fixed distribution `μ ∈ P(Θ)` as a distributional
problem `(F_Θ, N_Θ, μ)`. -/
@[expose] def toDist (P : RandProblem Θ X Y d) (μ : ProbabilityMeasure Θ) :
    DistProblem Θ X Y d where
  target := P.target
  measurableSet_target := P.measurableSet_target
  oracle := P.oracle
  dist := μ
  feasible_pos ε hε := by
    obtain ⟨π, hπ⟩ := P.feasible_pos ε hε
    exact ⟨π, π.distErrorProb_le_of_forall P.oracle P.target μ hπ⟩

@[simp] theorem toDist_target (P : RandProblem Θ X Y d) (μ : ProbabilityMeasure Θ) :
    (P.toDist μ).target = P.target := rfl

@[simp] theorem toDist_oracle (P : RandProblem Θ X Y d) (μ : ProbabilityMeasure Θ) :
    (P.toDist μ).oracle = P.oracle := rfl

@[simp] theorem toDist_dist (P : RandProblem Θ X Y d) (μ : ProbabilityMeasure Θ) :
    (P.toDist μ).dist = μ := rfl

/-- `[P_R, ε]`: algorithms computing `F_Θ` with worst-case error `Pr_θ(π_out ∉ F_θ) ≤ ε` for every
`θ ∈ Θ` (`Preliminaries.tex:38`; note typo `∈` in `Preliminaries.tex:38` for `∉`). -/
@[expose] def feasible (P : RandProblem Θ X Y d) (ε : ℝ) :
    Set (OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d))) :=
  {π | ∀ θ : Θ, π.errorProbAt P.oracle P.target θ ≤ ε}

theorem mem_feasible_iff (P : RandProblem Θ X Y d) {ε : ℝ}
    {π : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d))} :
    π ∈ P.feasible ε ↔ ∀ θ : Θ, π.errorProbAt P.oracle P.target θ ≤ ε := by rfl

/-- `[P_R, ε]^n`: `n`-oracle algorithms computing `F_Θ^n` with coordinate-wise error `≤ ε` for
every parameter tuple `θ ∈ Θ^n` (`Preliminaries.tex:39`). -/
@[expose] def feasibleCoord (P : RandProblem Θ X Y d) (n : ℕ) (ε : ℝ) :
    Set (OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n) :=
  {π | ∀ (θ : Fin n → Θ) (i : Fin n),
    π.errorProbAt (P.oracle.prod n) (coordTarget P.target i) θ ≤ ε}

/-- `[P_R^n, ε]`: `n`-oracle algorithms computing `F_Θ^n` with joint error `≤ ε` across all `n`
instances for every `θ ∈ Θ^n` (`Introduction.tex:142`). -/
@[expose] def feasibleJoint (P : RandProblem Θ X Y d) (n : ℕ) (ε : ℝ) :
    Set (OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n) :=
  {π | ∀ θ : Fin n → Θ, π.errorProbAt (P.oracle.prod n) (jointTarget P.target n) θ ≤ ε}

/-- `R̄([P_R, ε]) := inf_{π ∈ [P_R, ε]} max_{μ ∈ P(Θ)} E_μ[π]` (`Preliminaries.tex:42`). -/
@[expose] noncomputable def exp (P : RandProblem Θ X Y d) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasible ε, ⨆ μ : ProbabilityMeasure Θ, π.1.expectedCost P.oracle μ

/-- `R̄_D([P_R, ε]) := max_{μ ∈ P(Θ)} inf_{π ∈ [P_R, ε]} E_μ[π]` (`Preliminaries.tex:47`). -/
@[expose] noncomputable def expDual (P : RandProblem Θ X Y d) (ε : ℝ) : ℝ :=
  ⨆ μ : ProbabilityMeasure Θ, ⨅ π : P.feasible ε, π.1.expectedCost P.oracle μ

/-- `R̄([P_R, ε]^n) := inf_{π_n ∈ [P_R, ε]^n} max_{μ^{\otimes n} ∈ P(Θ)^n} E_{μ^{\otimes n}}[π_n]`
(`Preliminaries.tex:43`, `Proof_additivity.tex:51`). -/
@[expose] noncomputable def expCoord (P : RandProblem Θ X Y d) (n : ℕ) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasibleCoord n ε,
    ⨆ μ : Fin n → ProbabilityMeasure Θ, π.1.expectedCost (P.oracle.prod n) (piProb μ)

theorem expCoord_eq_iInf (P : RandProblem Θ X Y d) (n : ℕ) (ε : ℝ) :
    P.expCoord n ε = ⨅ π : P.feasibleCoord n ε,
      ⨆ μ : Fin n → ProbabilityMeasure Θ, π.1.expectedCost (P.oracle.prod n) (piProb μ) := rfl

/-- `R̄([P_R^n, ε]) := inf_{π_n ∈ [P_R^n, ε]} max_{μ^{\otimes n} ∈ P(Θ)^n} E_{μ^{\otimes n}}[π_n]`
(`Preliminaries.tex:43`). -/
@[expose] noncomputable def expJoint (P : RandProblem Θ X Y d) (n : ℕ) (ε : ℝ) : ℝ :=
  ⨅ π : P.feasibleJoint n ε,
    ⨆ μ : Fin n → ProbabilityMeasure Θ, π.1.expectedCost (P.oracle.prod n) (piProb μ)

theorem expJoint_eq_iInf (P : RandProblem Θ X Y d) (n : ℕ) (ε : ℝ) :
    P.expJoint n ε = ⨅ π : P.feasibleJoint n ε,
      ⨆ μ : Fin n → ProbabilityMeasure Θ, π.1.expectedCost (P.oracle.prod n) (piProb μ) := rfl

/-- `R([P_R, ε]) := min_{π ∈ [P_R, ε]} |π|` (`Preliminaries.tex:52`). -/
@[expose] noncomputable def worst (P : RandProblem Θ X Y d) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasible ε, π.1.worstCost

/-- `R([P_R, ε]^n) := min_{π_n ∈ [P_R, ε]^n} |π_n|` (`Preliminaries.tex:53`). -/
@[expose] noncomputable def worstCoord (P : RandProblem Θ X Y d) (n : ℕ) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasibleCoord n ε, π.1.worstCost

/-- `R([P_R^n, ε]) := min_{π_n ∈ [P_R^n, ε]} |π_n|`. -/
@[expose] noncomputable def worstJoint (P : RandProblem Θ X Y d) (n : ℕ) (ε : ℝ) : ℕ :=
  ⨅ π : P.feasibleJoint n ε, π.1.worstCost

theorem feasible_mono (P : RandProblem Θ X Y d) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) :
    P.feasible ε₁ ⊆ P.feasible ε₂ :=
  fun π (hπ : ∀ θ, π.errorProbAt P.oracle P.target θ ≤ ε₁) θ ↦ (hπ θ).trans h

theorem feasible_subset_dist (P : RandProblem Θ X Y d) (μ : ProbabilityMeasure Θ) (ε : ℝ) :
    P.feasible ε ⊆ (P.toDist μ).feasible ε :=
  fun π hπ ↦ π.distErrorProb_le_of_forall P.oracle P.target μ hπ

private theorem measurableSet_coord (P : RandProblem Θ X Y d) {n : ℕ} (i : Fin n) :
    MeasurableSet
      {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
        p.2 ∈ coordTarget P.target i p.1} := by
  change MeasurableSet
    ((fun p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦ (p.1 i, p.2 i)) ⁻¹'
      {q | q.2 ∈ P.target q.1})
  exact P.measurableSet_target.preimage (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))

private theorem measurableSet_joint (P : RandProblem Θ X Y d) (n : ℕ) :
    MeasurableSet
      {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
        p.2 ∈ jointTarget P.target n p.1} := by
  have heq : {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
      p.2 ∈ jointTarget P.target n p.1} =
      ⋂ j : Fin n, {p | p.2 ∈ coordTarget P.target j p.1} := by
    ext ⟨θ, o⟩; simp [mem_jointTarget_iff, mem_coordTarget_iff]
  rw [heq]
  exact MeasurableSet.iInter P.measurableSet_coord

/-- Joint feasibility `[P_R^n, ε]` implies coordinate feasibility `[P_R, ε]^n`. -/
theorem feasibleJoint_subset_feasibleCoord (P : RandProblem Θ X Y d) (n : ℕ) (ε : ℝ) :
    P.feasibleJoint n ε ⊆ P.feasibleCoord n ε := by
  intro π hπ θ i
  exact (integral_mono (π.integrable_tree_errorProb_seed _ (P.measurableSet_coord i) θ)
    (π.integrable_tree_errorProb_seed _ (P.measurableSet_joint n) θ)
    fun r ↦ OracleTree.errorProb_coord_le_joint P.oracle P.target i θ _).trans (hπ θ)

/-- Coordinate feasibility at error `ε / n` implies joint feasibility `[P_R^n, ε]`. -/
theorem feasibleCoord_div_subset_feasibleJoint (P : RandProblem Θ X Y d) {n : ℕ} (hn : 0 < n)
    (ε : ℝ) :
    P.feasibleCoord n (ε / n) ⊆ P.feasibleJoint n ε := by
  intro π hπ θ
  have hFc := fun i : Fin n ↦ P.measurableSet_coord i
  have hFj := P.measurableSet_joint n
  calc π.errorProbAt (P.oracle.prod n) (jointTarget P.target n) θ
      ≤ ∑ i : Fin n, π.errorProbAt (P.oracle.prod n) (coordTarget P.target i) θ := by
        simp_rw [ClassicalAlg.errorProbAt_eq_integral]
        rw [← integral_finsetSum _ fun i _ ↦ π.integrable_tree_errorProb_seed _ (hFc i) θ]
        exact integral_mono (π.integrable_tree_errorProb_seed _ hFj θ)
          (integrable_finsetSum _ fun i _ ↦ π.integrable_tree_errorProb_seed _ (hFc i) θ)
          fun r ↦ OracleTree.errorProb_joint_le_sum_coord P.oracle P.target θ _
    _ ≤ ∑ _ : Fin n, ε / (n : ℝ) := sum_le_sum fun i _ ↦ hπ θ i
    _ = ε := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr hn.ne')

theorem feasibleCoord_zero_eq_feasibleJoint_zero (P : RandProblem Θ X Y d) (n : ℕ) :
    P.feasibleCoord n 0 = P.feasibleJoint n 0 := by
  refine Subset.antisymm ?_ (P.feasibleJoint_subset_feasibleCoord n 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro π _ θ
    have h0 : ∀ t : OracleTree (Fin 0 × X) Y (Fin 0 → EuclideanSpace ℝ (Fin d)),
        t.errorProb (P.oracle.prod 0) (jointTarget P.target 0) θ = 0 := fun t ↦ by
      induction t with
      | leaf o => classical rw [OracleTree.errorProb_leaf, jointTarget_zero]; simp
      | query q _ ih => simp [ih]
    simp [ClassicalAlg.errorProbAt_eq_integral, h0]
  · simpa using P.feasibleCoord_div_subset_feasibleJoint hn 0

theorem feasibleCoord_nonempty (P : RandProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (h : (P.feasible ε).Nonempty) : (P.feasibleCoord n ε).Nonempty := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π.repeatN n, fun θ i ↦ ?_⟩
  rw [π.errorProbAt_repeatN_coord P.oracle P.target i θ]
  exact hπ (θ i)

theorem feasibleJoint_nonempty_pos (P : RandProblem Θ X Y d) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (P.feasibleJoint n ε).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨ClassicalAlg.const Fin.elim0, fun θ ↦ ?_⟩
    have : (ClassicalAlg.const Fin.elim0 :
        OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) 0) ∈ P.feasibleJoint 0 0 := by
      rw [← P.feasibleCoord_zero_eq_feasibleJoint_zero 0]
      exact fun _ i ↦ Fin.elim0 i
    exact (this θ).trans hε.le
  · obtain ⟨π, hπ⟩ := P.feasibleCoord_nonempty n
      (P.feasible_pos _ (div_pos hε (Nat.cast_pos.mpr hn)))
    exact ⟨π, P.feasibleCoord_div_subset_feasibleJoint hn ε hπ⟩

/-- Finite mixtures preserve membership in `[P_R, ε]`. -/
theorem mixFin_mem_feasible (P : RandProblem Θ X Y d) {ε : ℝ} {m : ℕ}
    (π : Fin m → OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)))
    (hπ : ∀ i, π i ∈ P.feasible ε) (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) :
    ClassicalAlg.mixFin π w hw0 hw1 ∈ P.feasible ε := by
  intro θ
  rw [ClassicalAlg.errorProbAt_mixFin π w hw0 hw1 P.oracle P.measurableSet_target θ]
  calc ∑ i : Fin m, w i * (π i).errorProbAt P.oracle P.target θ
      ≤ ∑ i : Fin m, w i * ε := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hπ i θ) (hw0 i)
    _ = ε := by rw [← sum_mul, hw1, one_mul]

/-- Expected randomized complexity `R̄([P_R, ε])` is nonnegative. -/
theorem exp_nonneg (P : RandProblem Θ X Y d) (ε : ℝ) : 0 ≤ P.exp ε :=
  Real.iInf_nonneg fun π ↦ Real.iSup_nonneg fun μ ↦ π.1.expectedCost_nonneg P.oracle μ

/-- Expected randomized complexity `R̄([P_R, ε])` is nonincreasing in `ε`. -/
theorem exp_anti (P : RandProblem Θ X Y d) {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂)
    (hne : (P.feasible ε₁).Nonempty) :
    P.exp ε₂ ≤ P.exp ε₁ := by
  have : Nonempty (P.feasible ε₁) := hne.to_subtype
  unfold exp
  refine le_ciInf fun π ↦ ciInf_le ⟨(0 : ℝ), by
    rintro _ ⟨σ, rfl⟩
    exact Real.iSup_nonneg fun μ ↦ σ.1.expectedCost_nonneg P.oracle μ⟩
    (⟨π.1, P.feasible_mono h π.2⟩ : P.feasible ε₂)

/-- Expected coordinate complexity is at most worst-case coordinate complexity. -/
theorem expCoord_le_worstCoord (P : RandProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (hne : (P.feasibleCoord n ε).Nonempty) :
    P.expCoord n ε ≤ P.worstCoord n ε := by
  have : Nonempty (P.feasibleCoord n ε) := hne.to_subtype
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb (Classical.arbitrary Θ)⟩
  obtain ⟨π, hπ⟩ : ∃ π : P.feasibleCoord n ε, π.1.worstCost = P.worstCoord n ε :=
    Nat.sInf_mem (Set.range_nonempty fun σ : P.feasibleCoord n ε ↦ σ.1.worstCost) |>
      fun ⟨σ, hσ⟩ ↦ ⟨σ, hσ⟩
  rw [← hπ]
  refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦
    σ.1.expectedCost_nonneg _ _⟩ π).trans ?_
  exact ciSup_le fun μ ↦ π.1.expectedCost_le_worstCost _ _

/-- Expected joint complexity is at most worst-case joint complexity. -/
theorem expJoint_le_worstJoint (P : RandProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (hne : (P.feasibleJoint n ε).Nonempty) :
    P.expJoint n ε ≤ P.worstJoint n ε := by
  have : Nonempty (P.feasibleJoint n ε) := hne.to_subtype
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb (Classical.arbitrary Θ)⟩
  obtain ⟨π, hπ⟩ : ∃ π : P.feasibleJoint n ε, π.1.worstCost = P.worstJoint n ε :=
    Nat.sInf_mem (Set.range_nonempty fun σ : P.feasibleJoint n ε ↦ σ.1.worstCost) |>
      fun ⟨σ, hσ⟩ ↦ ⟨σ, hσ⟩
  rw [← hπ]
  refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦
    σ.1.expectedCost_nonneg _ _⟩ π).trans ?_
  exact ciSup_le fun μ ↦ π.1.expectedCost_le_worstCost _ _

end RandProblem

/-! ### Appendix B: Minimax Theorem for Randomized Oracle Algorithms -/

section Minimax

variable {Θ X Y : Type u} {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [Fintype X] [Fintype Y] [NeZero d]

/-- Convert finite-mixture algorithm convexity (`F(π(ν_A), μ) ≤ E_{ν_A}[F(π, μ)]`,
`Appendix.tex:41`) into `PaperLib.Optimization.IsConvexlikeOn`. -/
private theorem isConvexlikeOn_of_mixFin (P : RandProblem Θ X Y d) {ε : ℝ}
    {U : Set (ProbabilityMeasure Θ)}
    {F : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)) → ProbabilityMeasure Θ → ℝ}
    (hconv : ∀ {m : ℕ} [NeZero m] (π : Fin m → OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d))),
      (∀ i, π i ∈ P.feasible ε) →
      ∀ (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1),
      ∀ μ ∈ U, F (ClassicalAlg.mixFin π w hw0 hw1) μ ≤ ∑ i, w i * F (π i) μ) :
    Optimization.IsConvexlikeOn F (P.feasible ε) U := by
  classical
  rw [Optimization.isConvexlikeOn_iff]
  intro H hHne hHS w hw0 hw1
  have hm : 0 < H.card := Finset.card_pos.mpr hHne
  have : NeZero H.card := ⟨hm.ne'⟩
  let e : Fin H.card ≃ H := H.equivFin.symm
  let πs : Fin H.card → OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)) := fun i ↦ (e i).1
  let ws : Fin H.card → ℝ := fun i ↦ w (e i).1
  have hws0 : ∀ i, 0 ≤ ws i := fun i ↦ hw0 (e i).1 (e i).2
  have hws1 : ∑ i, ws i = 1 := by
    rw [Equiv.sum_comp e (fun x : H ↦ w x.1), Finset.sum_coe_sort H]
    exact hw1
  have hπs : ∀ i, πs i ∈ P.feasible ε := fun i ↦ hHS (e i).2
  refine ⟨ClassicalAlg.mixFin πs ws hws0 hws1, P.mixFin_mem_feasible πs hπs ws hws0 hws1,
    fun μ hμ ↦ (hconv πs hπs ws hws0 hws1 μ hμ).trans_eq ?_⟩
  exact (Equiv.sum_comp e (fun x : H ↦ w x.1 * F x.1 μ)).trans
    (Finset.sum_coe_sort H fun a ↦ w a * F a μ)

/-- **Lemma `Lem_finite_minimax`** (`Appendix.tex:54–59`): For any nonempty finite subsets
`H_π ⊆ [P_R, ε]` and `H_μ ⊆ Ũ` of a convex subset `Ũ ⊆ P(Θ)`, if `F` satisfies mixture concavity
in `μ` and `α ≥ max_{μ ∈ Ũ} min_{π ∈ H_π} F(π, μ)`, then
`min_{ν_A on H_π} max_{ν_B on H_μ} E_{ν_A, ν_B}[F(π, μ)] ≤ α`. -/
theorem lem_finite_minimax (P : RandProblem Θ X Y d) {ε : ℝ}
    {U : Set (ProbabilityMeasure Θ)} (hUconv : IsProbConvex U)
    {F : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)) → ProbabilityMeasure Θ → ℝ}
    (hconc : ∀ (G : Finset (ProbabilityMeasure Θ)) (_ : G.Nonempty)
      (_ : (G : Set (ProbabilityMeasure Θ)) ⊆ U) (v : ProbabilityMeasure Θ → ℝ)
      (hv0 : ∀ μ ∈ G, 0 ≤ v μ) (hv1 : ∑ μ ∈ G, v μ = 1),
      ∀ π ∈ P.feasible ε, ∑ μ ∈ G, v μ * F π μ ≤ F π (mixProb G v hv0 hv1))
    {Hπ : Finset (OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)))}
    (hHπne : Hπ.Nonempty) (hHπ : (Hπ : Set _) ⊆ P.feasible ε)
    {Hμ : Finset (ProbabilityMeasure Θ)} (hHμne : Hμ.Nonempty) (hHμ : (Hμ : Set _) ⊆ U)
    {α : ℝ} (hα : ∀ μ ∈ U, ∃ π ∈ Hπ, F π μ ≤ α) :
    ∃ w : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)) → ℝ,
      (∀ π ∈ Hπ, 0 ≤ w π) ∧ ∑ π ∈ Hπ, w π = 1 ∧
      ∀ v : ProbabilityMeasure Θ → ℝ, (∀ μ ∈ Hμ, 0 ≤ v μ) → ∑ μ ∈ Hμ, v μ = 1 →
        ∑ π ∈ Hπ, ∑ μ ∈ Hμ, w π * v μ * F π μ ≤ α :=
  Optimization.finite_minimax_le
    (Optimization.isConcavelikeOn_iff.mpr fun G hGne hGU v hv0 hv1 ↦
      ⟨mixProb G v hv0 hv1, hUconv G hGne hGU v hv0 hv1, hconc G hGne hGU v hv0 hv1⟩)
    hHπne hHπ hHμne hHμ hα

/-- **Lemma `Lem_inf_minimax`** (`Appendix.tex:83–88`): For any nonempty finite subset
`H_π ⊆ [P_R, ε]`, any nonempty convex compact subset `Ũ ⊆ P(Θ)`, and any
`α ≥ max_{μ ∈ Ũ} min_{π ∈ H_π} F(π, μ)`, there exists `τ ∈ [P_R, ε]` such that
`max_{μ ∈ Ũ} F(τ, μ) ≤ α`. -/
theorem lem_inf_minimax (P : RandProblem Θ X Y d) {ε : ℝ}
    {U : Set (ProbabilityMeasure Θ)} (hUne : U.Nonempty) (hUconv : IsProbConvex U)
    (hUcomp : IsCompact U)
    {F : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)) → ProbabilityMeasure Θ → ℝ}
    (hconv : ∀ {m : ℕ} [NeZero m] (π : Fin m → OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d))),
      (∀ i, π i ∈ P.feasible ε) →
      ∀ (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1),
      ∀ μ ∈ U, F (ClassicalAlg.mixFin π w hw0 hw1) μ ≤ ∑ i, w i * F (π i) μ)
    (hconc : ∀ (G : Finset (ProbabilityMeasure Θ)) (_ : G.Nonempty)
      (_ : (G : Set (ProbabilityMeasure Θ)) ⊆ U) (v : ProbabilityMeasure Θ → ℝ)
      (hv0 : ∀ μ ∈ G, 0 ≤ v μ) (hv1 : ∑ μ ∈ G, v μ = 1),
      ∀ π ∈ P.feasible ε, ∑ μ ∈ G, v μ * F π μ ≤ F π (mixProb G v hv0 hv1))
    (hcont : ∀ π ∈ P.feasible ε, ContinuousOn (F π) U)
    {Hπ : Finset (OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)))}
    (hHπne : Hπ.Nonempty) (hHπ : (Hπ : Set _) ⊆ P.feasible ε)
    {α : ℝ} (hα : ∀ μ ∈ U, ∃ π ∈ Hπ, F π μ ≤ α) :
    ∃ τ ∈ P.feasible ε, ∀ μ ∈ U, F τ μ ≤ α :=
  Optimization.exists_forall_le_of_finset_minimax hUcomp hUne
    (isConvexlikeOn_of_mixFin P hconv)
    (Optimization.isConcavelikeOn_iff.mpr fun G hGne hGU v hv0 hv1 ↦
      ⟨mixProb G v hv0 hv1, hUconv G hGne hGU v hv0 hv1, hconc G hGne hGU v hv0 hv1⟩)
    hHπne hHπ (fun π hπ ↦ hcont π (hHπ hπ)) hα

/-- **Proposition `Prop_minimax`** (`Appendix.tex:36–51`): For any nonempty convex compact subset
`Ũ ⊆ P(Θ)` and any lower-bounded payoff `F : [P_R, ε] × Ũ → ℝ` (with `[P_R, ε] ≠ ∅`) satisfying
algorithm-mixture convexity, distribution-barycenter concavity, and continuity in `μ ∈ Ũ`,
`inf_{π ∈ [P_R, ε]} max_{μ ∈ Ũ} F(π, μ) = max_{μ ∈ Ũ} inf_{π ∈ [P_R, ε]} F(π, μ)`, with the outer
maximum over `μ ∈ Ũ` attained. -/
theorem prop_minimax (P : RandProblem Θ X Y d) {ε : ℝ} (hfeas : (P.feasible ε).Nonempty)
    {U : Set (ProbabilityMeasure Θ)} (hUne : U.Nonempty) (hUconv : IsProbConvex U)
    (hUcomp : IsCompact U)
    {F : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)) → ProbabilityMeasure Θ → ℝ}
    (hconv : ∀ {m : ℕ} [NeZero m] (π : Fin m → OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d))),
      (∀ i, π i ∈ P.feasible ε) →
      ∀ (w : Fin m → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1),
      ∀ μ ∈ U, F (ClassicalAlg.mixFin π w hw0 hw1) μ ≤ ∑ i, w i * F (π i) μ)
    (hconc : ∀ (G : Finset (ProbabilityMeasure Θ)) (_ : G.Nonempty)
      (_ : (G : Set (ProbabilityMeasure Θ)) ⊆ U) (v : ProbabilityMeasure Θ → ℝ)
      (hv0 : ∀ μ ∈ G, 0 ≤ v μ) (hv1 : ∑ μ ∈ G, v μ = 1),
      ∀ π ∈ P.feasible ε, ∑ μ ∈ G, v μ * F π μ ≤ F π (mixProb G v hv0 hv1))
    (hcont : ∀ π ∈ P.feasible ε, ContinuousOn (F π) U)
    (hbdd : ∃ B : ℝ, ∀ π ∈ P.feasible ε, ∀ μ ∈ U, B ≤ F π μ) :
    (⨅ π : P.feasible ε, ⨆ μ : U, F π.1 μ.1) = (⨆ μ : U, ⨅ π : P.feasible ε, F π.1 μ.1) ∧
      ∃ μ₀ ∈ U, IsMaxOn (fun μ ↦ ⨅ π : P.feasible ε, F π.1 μ) U μ₀ :=
  ⟨Optimization.kyFan_minimax hfeas hUcomp hUne
      (isConvexlikeOn_of_mixFin P hconv)
      (Optimization.isConcavelikeOn_iff.mpr fun G hGne hGU v hv0 hv1 ↦
        ⟨mixProb G v hv0 hv1, hUconv G hGne hGU v hv0 hv1, hconc G hGne hGU v hv0 hv1⟩)
      hcont hbdd,
    Optimization.exists_isMaxOn_iInf hfeas hUcomp hUne hcont hbdd⟩

/-- Minimax duality `R̄([P_R, ε]) = R̄_D([P_R, ε])` (`Preliminaries.tex:49`) with attained
worst-case distribution `μ* ∈ P(Θ)`. -/
theorem randExp_eq_randExpDual (P : RandProblem Θ X Y d) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    P.exp ε = P.expDual ε ∧
      ∃ μ₀ : ProbabilityMeasure Θ,
        (⨅ π : P.feasible ε, π.1.expectedCost P.oracle μ₀) = P.expDual ε := by
  have : CompactSpace (ProbabilityMeasure Θ) := fact_compactSpace_probabilityMeasure Θ
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb θ₀⟩
  have hUne : (univ : Set (ProbabilityMeasure Θ)).Nonempty := ⟨diracProb θ₀, mem_univ _⟩
  obtain ⟨heq, μ₀, _, hmax⟩ := prop_minimax P hfeas hUne isProbConvex_univ isCompact_univ
    (F := fun π μ ↦ π.expectedCost P.oracle μ)
    (fun π _ w hw0 hw1 μ _ ↦ le_of_eq (ClassicalAlg.expectedCost_mixFin π w hw0 hw1 P.oracle μ))
    (fun G _ _ v hv0 hv1 π _ ↦ le_of_eq
      (integral_mixProb G v hv0 hv1 (π.continuous_expectedCostAt P.oracle)).symm)
    (fun π _ ↦ (π.fact_continuous_expectedCost P.oracle).continuousOn)
    ⟨0, fun π _ μ _ ↦ π.expectedCost_nonneg P.oracle μ⟩
  have hsup_eq : ∀ g : ProbabilityMeasure Θ → ℝ,
      (⨆ μ : (univ : Set (ProbabilityMeasure Θ)), g μ.1) = ⨆ μ : ProbabilityMeasure Θ, g μ :=
    fun g ↦ Equiv.iSup_comp (g := g) (Equiv.Set.univ (ProbabilityMeasure Θ))
  have heq' : P.exp ε = P.expDual ε := by
    unfold RandProblem.exp RandProblem.expDual
    calc (⨅ π : P.feasible ε, ⨆ μ : ProbabilityMeasure Θ, π.1.expectedCost P.oracle μ)
        = ⨅ π : P.feasible ε, ⨆ μ : (univ : Set (ProbabilityMeasure Θ)),
            π.1.expectedCost P.oracle μ.1 :=
          iInf_congr fun π ↦ (hsup_eq fun μ ↦ π.1.expectedCost P.oracle μ).symm
      _ = ⨆ μ : (univ : Set (ProbabilityMeasure Θ)),
            ⨅ π : P.feasible ε, π.1.expectedCost P.oracle μ.1 := heq
      _ = ⨆ μ : ProbabilityMeasure Θ, ⨅ π : P.feasible ε, π.1.expectedCost P.oracle μ :=
          hsup_eq fun μ ↦ ⨅ π : P.feasible ε, π.1.expectedCost P.oracle μ
  refine ⟨heq', μ₀, le_antisymm ?_ (ciSup_le fun μ ↦ hmax (mem_univ μ))⟩
  obtain ⟨π₀, hπ₀⟩ := hfeas
  refine le_ciSup (f := fun μ ↦ ⨅ π : P.feasible ε, π.1.expectedCost P.oracle μ)
    ⟨π₀.worstCost, ?_⟩ μ₀
  rintro _ ⟨μ, rfl⟩
  have : Nonempty (P.feasible ε) := ⟨⟨π₀, hπ₀⟩⟩
  exact (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩ ⟨π₀, hπ₀⟩).trans
    (π₀.expectedCost_le_worstCost P.oracle μ)

end Minimax

end Papers.arxiv_2408_15570
