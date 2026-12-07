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

public import Papers.arxiv_2408_15570.ClassicalProblems
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Classical Additivity, Positive-Error Continuity, and Optimal Algorithms

Sections 4, 5 (positive error `ε > 0`), and 6 of `arXiv:2408.15570v1` for classical distributional
(`D`) and randomized (`R`) oracle problems: `prop_equal_go`, `prop_direct_sum_randomized_go`,
`lem_conti_cd`, `lem_conti_cr`, `lem_algo_cd`, `lem_algo_cd_zero`, `lem_algo_cr`, and
`lem_algo_cr_zero`.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter MeasureTheory Topology
open scoped ENNReal NNReal

universe u

/-! ### Section 4: Classical Additivity of Expected Query Complexity -/

section ClassicalAdditivity

variable {Θ X Y : Type u} {d : ℕ} [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [Fintype X] [Fintype Y] [NeZero d]

omit [MetricSpace Θ] [CompactSpace Θ] [BorelSpace Θ] in
private theorem iidProb_eq_piProb (n : ℕ) (μ : ProbabilityMeasure Θ) :
    iidProb n μ = piProb fun _ : Fin n ↦ μ :=
  Subtype.ext (by simp [coe_iidProb, coe_piProb])

/-- **Lemma `Lem_nleq_GO`** (`Proof_additivity.tex:4–19`):
`n · D̄([P_D, ε]) ≤ D̄([P_D, ε]^n)` for every `n : ℕ` and `ε : ℝ` with `[P_D, ε] ≠ ∅`. -/
theorem lem_nleq_go (P : DistProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    (n : ℝ) * P.exp ε ≤ P.expCoord n ε := by
  have : Nonempty (P.feasibleCoord n ε) := (P.feasibleCoord_nonempty n hfeas).to_subtype
  rw [DistProblem.expCoord_eq_iInf]
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  let μs : Fin n → ProbabilityMeasure Θ := fun _ ↦ P.dist
  have hiid : iidProb n P.dist = piProb μs := iidProb_eq_piProb n P.dist
  have hsim_feas : ∀ i : Fin n, π.simulateCoord P.oracle μs 0 i ∈ P.feasible ε := fun i ↦ by
    change (π.simulateCoord P.oracle μs 0 i).distErrorProb P.oracle P.target (μs i) ≤ ε
    rw [π.distErrorProb_simulateCoord P.oracle P.measurableSet_target μs 0 i, ← hiid]
    exact hπ i
  have hle_i : ∀ i : Fin n,
      P.exp ε ≤ (π.simulateCoord P.oracle μs 0 i).expectedCost P.oracle P.dist := fun i ↦
    ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
      (⟨π.simulateCoord P.oracle μs 0 i, hsim_feas i⟩ : P.feasible ε)
  calc (n : ℝ) * P.exp ε
      = ∑ _i : Fin n, P.exp ε := by simp
    _ ≤ ∑ i : Fin n, (π.simulateCoord P.oracle μs 0 i).expectedCost P.oracle (μs i) :=
        sum_le_sum fun i _ ↦ hle_i i
    _ = π.expectedCost (P.oracle.prod n) (piProb μs) :=
        π.sum_expectedCost_simulateCoord P.oracle μs 0
    _ = π.expectedCost (P.oracle.prod n) (iidProb n P.dist) := by rw [hiid]

/-- **Lemma `Lem_leqn_GO`** (`Proof_additivity.tex:21–31`):
`D̄([P_D, ε]^n) ≤ n · D̄([P_D, ε])` for every `n : ℕ` and `ε : ℝ` with `[P_D, ε] ≠ ∅`. -/
theorem lem_leqn_go (P : DistProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε ≤ (n : ℝ) * P.exp ε := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    have h0 : ClassicalAlg.const (fun _ : Fin 0 ↦ (0 : EuclideanSpace ℝ (Fin d))) ∈
        P.feasibleCoord 0 ε := fun i ↦ Fin.elim0 i
    refine (ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
      (⟨_, h0⟩ : P.feasibleCoord 0 ε)).trans ?_
    simp
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hηn : 0 < η / n := div_pos hη (Nat.cast_pos.mpr hn)
    have : Nonempty (P.feasible ε) := hfeas.to_subtype
    obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε) hηn)
    have hiid : iidProb n P.dist = piProb fun _ : Fin n ↦ P.dist := iidProb_eq_piProb n P.dist
    have hrep_feas : π.repeatN n ∈ P.feasibleCoord n ε := fun i ↦ by
      rwa [hiid, π.distErrorProb_repeatN_coord P.oracle P.measurableSet_target i]
    have hcost : (π.repeatN n).expectedCost (P.oracle.prod n) (iidProb n P.dist) =
        (n : ℝ) * π.expectedCost P.oracle P.dist := by
      rw [hiid, π.expectedCost_repeatN P.oracle]
      simp
    calc P.expCoord n ε
        ≤ (π.repeatN n).expectedCost (P.oracle.prod n) (iidProb n P.dist) :=
          ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
            (⟨π.repeatN n, hrep_feas⟩ : P.feasibleCoord n ε)
      _ = (n : ℝ) * π.expectedCost P.oracle P.dist := hcost
      _ ≤ (n : ℝ) * (P.exp ε + η / n) :=
          mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg n)
      _ = (n : ℝ) * P.exp ε + η := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp

/-- **Proposition `Prop_equal_GO`** (`Proof_additivity.tex:35–37`):
`D̄([P_D, ε]^n) = n · D̄([P_D, ε])` for every `n : ℕ` and `ε : ℝ` with `[P_D, ε] ≠ ∅`
(in particular unconditionally for every `ε > 0`, and at `ε = 0` whenever `[P_D, 0] ≠ ∅`). -/
theorem prop_equal_go (P : DistProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε = (n : ℝ) * P.exp ε :=
  le_antisymm (lem_leqn_go P n hfeas) (lem_nleq_go P n hfeas)

private theorem measurableSet_coordTarget_prod {α Out : Type*} [MeasurableSpace α]
    [MeasurableSpace Out] {F : α → Set Out} (hF : MeasurableSet {q : α × Out | q.2 ∈ F q.1})
    {n : ℕ} (i : Fin n) :
    MeasurableSet {p : (Fin n → α) × (Fin n → Out) | p.2 ∈ coordTarget F i p.1} := by
  change MeasurableSet ((fun p : (Fin n → α) × (Fin n → Out) ↦ (p.1 i, p.2 i)) ⁻¹'
    {q | q.2 ∈ F q.1})
  exact hF.preimage (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd))

/-- **Lemma `Lem_nE_randomized_GO`** (`Proof_additivity.tex:42–77`):
`n · R̄([P_R, ε]) ≤ R̄([P_R, ε]^n)` (equivalently `n · R̄_D([P_R, ε]) ≤ R̄([P_R, ε]^n)` via
Appendix B minimax duality `R̄ = R̄_D`) for every `n : ℕ` and `ε : ℝ` with `[P_R, ε] ≠ ∅`. -/
theorem lem_nE_randomized_go [Nonempty Θ] (P : RandProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    (n : ℝ) * P.exp ε ≤ P.expCoord n ε := by
  obtain ⟨hdual, μ₀, hμ₀⟩ := randExp_eq_randExpDual P hfeas
  rw [hdual, ← hμ₀]
  have : Nonempty (P.feasibleCoord n ε) := (P.feasibleCoord_nonempty n hfeas).to_subtype
  obtain ⟨π_top, hπ_top⟩ := hfeas
  have : Nonempty (ProbabilityMeasure Θ) := ⟨μ₀⟩
  rw [RandProblem.expCoord_eq_iInf]
  refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
  let μs : Fin n → ProbabilityMeasure Θ := fun _ ↦ μ₀
  have hsim_feas : ∀ i : Fin n,
      (π.simulateCoord P.oracle μs 0 i) ∈ (P.toDist μ₀).feasible ε := fun i ↦ by
    change (π.simulateCoord P.oracle μs 0 i).distErrorProb P.oracle P.target (μs i) ≤ ε
    rw [π.distErrorProb_simulateCoord P.oracle P.measurableSet_target μs 0 i]
    exact π.distErrorProb_le_of_forall (P.oracle.prod n) (coordTarget P.target i) (piProb μs)
      fun θ ↦ hπ θ i
  -- In fact, `simulateCoord` uses `P_R` worst-case feasibility to stay inside `[P_R, ε]` when
  -- we compare against `[P_D(μ₀), ε]`: for any `π' ∈ [P_R, ε]`, `π' ∈ [P_D(μ₀), ε]`, and in fact
  -- for `π ∈ [P_R, ε]^n`, `simulateCoord` is directly in `[P_R, ε]`!
  have hsim_rand : ∀ i : Fin n, π.simulateCoord P.oracle μs 0 i ∈ P.feasible ε := fun i θ_i ↦ by
    rw [π.errorProbAt_simulateCoord P.oracle P.measurableSet_target μs 0 i θ_i]
    have hFc : MeasurableSet
        {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
          p.2 ∈ coordTarget P.target i p.1} :=
      measurableSet_coordTarget_prod P.measurableSet_target i
    have hupd_meas : Measurable fun θ : Fin n → Θ ↦ by classical exact Function.update θ i θ_i := by
      classical
      refine measurable_pi_iff.mpr fun j ↦ ?_
      by_cases hji : j = i
      · subst hji; simp
      · simpa [hji] using measurable_pi_apply j
    have hint : Integrable
        (fun θ : Fin n → Θ ↦ by
          classical
          exact π.errorProbAt (P.oracle.prod n) (coordTarget P.target i)
            (Function.update θ i θ_i))
        (piProb μs : Measure (Fin n → Θ)) := by
      classical
      have hmeas_p : Measurable fun p : π.Seed × (Fin n → Θ) ↦
          (π.tree p.1).errorProb (P.oracle.prod n) (coordTarget P.target i)
            (Function.update p.2 i θ_i) :=
        (π.measurable_tree_errorProb (P.oracle.prod n) hFc).comp
          (measurable_fst.prodMk (hupd_meas.comp measurable_snd))
      exact Integrable.of_bound
        hmeas_p.stronglyMeasurable.integral_prod_left.aestronglyMeasurable 1
        (Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (π.errorProbAt_nonneg _ _ _)]
          exact π.errorProbAt_le_one _ _ _)
    refine (integral_mono hint (integrable_const ε) fun θ ↦ by classical exact hπ _ i).trans_eq
      (by simp)
  have _ := hsim_feas
  have _ := hπ_top
  calc (n : ℝ) * (⨅ σ : P.feasible ε, σ.1.expectedCost P.oracle μ₀)
      = ∑ _i : Fin n, (⨅ σ : P.feasible ε, σ.1.expectedCost P.oracle μ₀) := by simp
    _ ≤ ∑ i : Fin n, (π.simulateCoord P.oracle μs 0 i).expectedCost P.oracle (μs i) :=
        sum_le_sum fun i _ ↦
          ciInf_le ⟨(0 : ℝ), by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
            (⟨π.simulateCoord P.oracle μs 0 i, hsim_rand i⟩ : P.feasible ε)
    _ = π.expectedCost (P.oracle.prod n) (piProb μs) :=
        π.sum_expectedCost_simulateCoord P.oracle μs 0
    _ ≤ ⨆ μ : Fin n → ProbabilityMeasure Θ, π.expectedCost (P.oracle.prod n) (piProb μ) :=
        le_ciSup
          (f := fun μ : Fin n → ProbabilityMeasure Θ ↦
            π.expectedCost (P.oracle.prod n) (piProb μ))
          ⟨(π.worstCost : ℝ), by
            rintro _ ⟨μ, rfl⟩; exact π.expectedCost_le_worstCost (P.oracle.prod n) (piProb μ)⟩ μs

/-- **Lemma `Lem_En_randomized_GO`** (`Proof_additivity.tex:80–94`):
`R̄([P_R, ε]^n) ≤ n · R̄([P_R, ε])` for every `n : ℕ` and `ε : ℝ` with `[P_R, ε] ≠ ∅`. -/
theorem lem_En_randomized_go [Nonempty Θ] (P : RandProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε ≤ (n : ℝ) * P.exp ε := by
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb (Classical.arbitrary Θ)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    have h0 : ClassicalAlg.const (fun _ : Fin 0 ↦ (0 : EuclideanSpace ℝ (Fin d))) ∈
        P.feasibleCoord 0 ε := fun _ i ↦ Fin.elim0 i
    refine (ciInf_le ⟨(0 : ℝ), by
      rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ σ.1.expectedCost_nonneg _ _⟩
      (⟨_, h0⟩ : P.feasibleCoord 0 ε)).trans ?_
    exact ciSup_le fun _ ↦ by simp
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hηn : 0 < η / n := div_pos hη (Nat.cast_pos.mpr hn)
    have : Nonempty (P.feasible ε) := hfeas.to_subtype
    obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε) hηn)
    have hrep_feas : π.repeatN n ∈ P.feasibleCoord n ε := fun θ i ↦ by
      rw [π.errorProbAt_repeatN_coord P.oracle P.target i θ]
      exact hπ (θ i)
    have hsup_le :
        (⨆ μ : Fin n → ProbabilityMeasure Θ,
          (π.repeatN n).expectedCost (P.oracle.prod n) (piProb μ)) ≤
        (n : ℝ) * (P.exp ε + η / n) := by
      refine ciSup_le fun μ ↦ ?_
      rw [π.expectedCost_repeatN P.oracle μ]
      calc ∑ i : Fin n, π.expectedCost P.oracle (μ i)
          ≤ ∑ _i : Fin n, (P.exp ε + η / n) := sum_le_sum fun i _ ↦
            (le_ciSup ⟨(π.worstCost : ℝ), by
              rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ _⟩ (μ i)).trans hlt.le
        _ = (n : ℝ) * (P.exp ε + η / n) := by simp only [sum_const, card_fin, nsmul_eq_mul]
    calc P.expCoord n ε
        ≤ ⨆ μ : Fin n → ProbabilityMeasure Θ,
            (π.repeatN n).expectedCost (P.oracle.prod n) (piProb μ) :=
          ciInf_le ⟨(0 : ℝ), by
            rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ σ.1.expectedCost_nonneg _ _⟩
            (⟨π.repeatN n, hrep_feas⟩ : P.feasibleCoord n ε)
      _ ≤ (n : ℝ) * (P.exp ε + η / n) := hsup_le
      _ = (n : ℝ) * P.exp ε + η := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp

/-- **Proposition `Prop_direct_sum_randomized_GO`** (`Proof_additivity.tex:97–99`):
`R̄([P_R, ε]^n) = n · R̄([P_R, ε])` for every `n : ℕ` and `ε : ℝ` with `[P_R, ε] ≠ ∅`
(in particular unconditionally for every `ε > 0`, and at `ε = 0` whenever `[P_R, 0] ≠ ∅`). -/
theorem prop_direct_sum_randomized_go [Nonempty Θ] (P : RandProblem Θ X Y d) (n : ℕ) {ε : ℝ}
    (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε = (n : ℝ) * P.exp ε :=
  le_antisymm (lem_En_randomized_go P n hfeas) (lem_nE_randomized_go P n hfeas)

end ClassicalAdditivity

/-! ### Section 5.1: Classical Continuity at Positive Error (`ε > 0`) -/

section ClassicalContinuityPos

variable {Θ X Y : Type u} {d : ℕ} [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [Fintype X] [Fintype Y] [NeZero d]

/-- The function `ε ↦ D̄([P_D, ε])` is convex on `(0, ∞)` (`Proof_continuity.tex:6–31`). -/
theorem convexOn_distExp (P : DistProblem Θ X Y d) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) P.exp := by
  refine ⟨convex_Ioi 0, fun ε₁ hε₁ ε₂ hε₂ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hcomb : 0 < a * ε₁ + b * ε₂ := by
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hε₁) (mul_nonneg hb (le_of_lt hε₂))
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hε₂
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have : Nonempty (P.feasible ε₁) := Set.Nonempty.to_subtype (P.feasible_pos ε₁ hε₁)
  have : Nonempty (P.feasible ε₂) := Set.Nonempty.to_subtype (P.feasible_pos ε₂ hε₂)
  obtain ⟨⟨π₁, hπ₁⟩, h₁⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε₁) hη)
  obtain ⟨⟨π₂, hπ₂⟩, h₂⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε₂) hη)
  let σ := ClassicalAlg.mixTwo π₁ π₂ ha ha1
  have hσ_feas : σ ∈ P.feasible (a * ε₁ + b * ε₂) := by
    change σ.distErrorProb P.oracle P.target P.dist ≤ a * ε₁ + b * ε₂
    rw [ClassicalAlg.distErrorProb_mixTwo π₁ π₂ ha ha1 P.oracle P.measurableSet_target P.dist,
      ← hb_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left hπ₁ ha) (mul_le_mul_of_nonneg_left hπ₂ hb)
  have _ := hcomb
  calc P.exp (a * ε₁ + b * ε₂)
      ≤ σ.expectedCost P.oracle P.dist :=
        ciInf_le ⟨(0 : ℝ), by rintro _ ⟨τ, rfl⟩; exact τ.1.expectedCost_nonneg _ _⟩
          (⟨σ, hσ_feas⟩ : P.feasible (a * ε₁ + b * ε₂))
    _ = a * π₁.expectedCost P.oracle P.dist + b * π₂.expectedCost P.oracle P.dist := by
        rw [ClassicalAlg.expectedCost_mixTwo, ← hb_eq]
    _ ≤ a * (P.exp ε₁ + η) + b * (P.exp ε₂ + η) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.le ha) (mul_le_mul_of_nonneg_left h₂.le hb)
    _ = a * P.exp ε₁ + b * P.exp ε₂ + η := by linear_combination η * hab

/-- **Lemma `Lem_conti_CD`** (`Proof_continuity.tex:6–31`):
For every `ε > 0`, `ε' ↦ D̄([P_D, ε'])` is continuous at `ε` (equivalently
`lim_{α → 0} D̄([P_D, ε + α]) = D̄([P_D, ε])`). -/
theorem lem_conti_cd (P : DistProblem Θ X Y d) {ε : ℝ} (hε : 0 < ε) :
    ContinuousAt P.exp ε := by
  have hcont := (convexOn_distExp P).continuousOn_interior
  rw [isOpen_Ioi.interior_eq] at hcont
  exact hcont.continuousAt (isOpen_Ioi.mem_nhds hε)

/-- The function `ε ↦ R̄([P_R, ε])` is convex on `(0, ∞)` (`Proof_continuity.tex:89–115`). -/
theorem convexOn_randExp [Nonempty Θ] (P : RandProblem Θ X Y d) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) P.exp := by
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb (Classical.arbitrary Θ)⟩
  refine ⟨convex_Ioi 0, fun ε₁ hε₁ ε₂ hε₂ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have ha1 : a ≤ 1 := by linarith
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have : Nonempty (P.feasible ε₁) := Set.Nonempty.to_subtype (P.feasible_pos ε₁ hε₁)
  have : Nonempty (P.feasible ε₂) := Set.Nonempty.to_subtype (P.feasible_pos ε₂ hε₂)
  obtain ⟨⟨π₁, hπ₁⟩, h₁⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε₁) hη)
  obtain ⟨⟨π₂, hπ₂⟩, h₂⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (P.exp ε₂) hη)
  let σ := ClassicalAlg.mixTwo π₁ π₂ ha ha1
  have hσ_feas : σ ∈ P.feasible (a * ε₁ + b * ε₂) := fun θ ↦ by
    rw [ClassicalAlg.errorProbAt_mixTwo π₁ π₂ ha ha1 P.oracle P.measurableSet_target θ, ← hb_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hπ₁ θ) ha) (mul_le_mul_of_nonneg_left (hπ₂ θ) hb)
  calc P.exp (a * ε₁ + b * ε₂)
      ≤ ⨆ μ : ProbabilityMeasure Θ, σ.expectedCost P.oracle μ :=
        ciInf_le ⟨(0 : ℝ), by
          rintro _ ⟨τ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ τ.1.expectedCost_nonneg _ _⟩
          (⟨σ, hσ_feas⟩ : P.feasible (a * ε₁ + b * ε₂))
    _ ≤ a * (P.exp ε₁ + η) + b * (P.exp ε₂ + η) := ciSup_le fun μ ↦ by
        rw [ClassicalAlg.expectedCost_mixTwo π₁ π₂ ha ha1 P.oracle μ, ← hb_eq]
        have hm₁ : π₁.expectedCost P.oracle μ ≤ P.exp ε₁ + η :=
          (le_ciSup ⟨(π₁.worstCost : ℝ), by
            rintro _ ⟨ν, rfl⟩; exact π₁.expectedCost_le_worstCost _ _⟩ μ).trans h₁.le
        have hm₂ : π₂.expectedCost P.oracle μ ≤ P.exp ε₂ + η :=
          (le_ciSup ⟨(π₂.worstCost : ℝ), by
            rintro _ ⟨ν, rfl⟩; exact π₂.expectedCost_le_worstCost _ _⟩ μ).trans h₂.le
        exact add_le_add (mul_le_mul_of_nonneg_left hm₁ ha) (mul_le_mul_of_nonneg_left hm₂ hb)
    _ = a * P.exp ε₁ + b * P.exp ε₂ + η := by linear_combination η * hab

/-- **Lemma `Lem_conti_CR`** (`Proof_continuity.tex:89–115`):
For every `ε > 0`, `ε' ↦ R̄([P_R, ε'])` is continuous at `ε`. -/
theorem lem_conti_cr [Nonempty Θ] (P : RandProblem Θ X Y d) {ε : ℝ} (hε : 0 < ε) :
    ContinuousAt P.exp ε := by
  have hcont := (convexOn_randExp P).continuousOn_interior
  rw [isOpen_Ioi.interior_eq] at hcont
  exact hcont.continuousAt (isOpen_Ioi.mem_nhds hε)

end ClassicalContinuityPos


/-! ### Section 6: Asymptotically Optimal Classical Worst-Case Algorithms -/

section ClassicalAlgorithms

variable {Θ X Y : Type u} {d : ℕ} [MetricSpace Θ] [CompactSpace Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] [Fintype X] [Fintype Y] [NeZero d]

omit [MetricSpace Θ] [CompactSpace Θ] [BorelSpace Θ] in
/-- Product of Dirac probability measures is the Dirac probability measure on the tuple. -/
private theorem piProb_dirac {n : ℕ} (θ : Fin n → Θ) :
    (piProb (fun i ↦ diracProb (θ i)) : Measure (Fin n → Θ)) = Measure.dirac θ := by
  rw [coe_piProb]
  simp_rw [coe_diracProb]
  apply Measure.pi_eq
  intro s hs
  classical
  rw [Measure.dirac_apply' θ (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i, θ i ∈ s i
  · rw [Set.indicator_of_mem (by simpa using h) (1 : (Fin n → Θ) → ℝ≥0∞)]
    symm
    refine prod_eq_one fun i _ ↦ ?_
    rw [Measure.dirac_apply' (θ i) (hs i)]
    exact Set.indicator_of_mem (h i) (1 : Θ → ℝ≥0∞)
  · push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    rw [Set.indicator_of_notMem
      (by simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall]; exact ⟨i₀, hi₀⟩)
      (1 : (Fin n → Θ) → ℝ≥0∞)]
    symm
    refine Finset.prod_eq_zero (mem_univ i₀) ?_
    rw [Measure.dirac_apply' (θ i₀) (hs i₀)]
    exact Set.indicator_of_notMem hi₀ (1 : Θ → ℝ≥0∞)

/-- Diagonal Chebyshev truncation engine: from a sequence of single-instance algorithms with costs
`≤ E + 1 / (k + 1)`, build `n`-instance algorithms with worst-case cost `n · E + o(n)` and
Chebyshev query-tail bound `≤ n^{-1/4}` for all `n ≥ N₀`. -/
private theorem exists_chebyshev_schedule {B : ℕ → ℕ} :
    ∃ (kOf : ℕ → ℕ),
      (∀ n : ℕ, 1 ≤ n → (B 0 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) →
        (B (kOf n) : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((kOf n : ℝ) + 1)) atTop (𝓝 0) := by
  classical
  let S : ℕ → Finset ℕ := fun n ↦
    (range (n + 1)).filter fun k ↦ (B k : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)
  let kOf : ℕ → ℕ := fun n ↦ if h : (S n).Nonempty then (S n).max' h else 0
  refine ⟨kOf, fun n _ h0 ↦ ?_, ?_⟩
  · have hmem0 : 0 ∈ S n := mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ n), h0⟩
    have hne : (S n).Nonempty := ⟨0, hmem0⟩
    have hmax := Finset.max'_mem (S n) hne
    simpa [kOf, hne] using (mem_filter.mp hmax).2
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
    let M : ℕ := (range (K + 1)).sup B
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((M : ℝ) ^ 4)
    refine ⟨max K (max N₁ 1), fun n hn ↦ ?_⟩
    have hnK : K ≤ n := (le_max_left _ _).trans hn
    have hnN : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hMK : (B K : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hBM : (B K : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast le_sup (f := B) (mem_range.mpr (Nat.lt_succ_self K))
      have hM4 : (M : ℝ) ^ 4 ≤ (n : ℝ) := hN₁.le.trans (by exact_mod_cast hnN)
      have hMr : (M : ℝ) = ((M : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (M : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg M)]
        norm_num
      exact hBM.trans (hMr.trans_le (Real.rpow_le_rpow (by positivity) hM4 (by norm_num)))
    have hK_mem : K ∈ S n := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hnK), hMK⟩
    have hne : (S n).Nonempty := ⟨K, hK_mem⟩
    have hK_le : (K : ℝ) ≤ (kOf n : ℝ) := by
      simp only [kOf, hne, ↓reduceDIte]
      exact_mod_cast Finset.le_max' (S n) K hK_mem
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hK_pos : 0 < (K : ℝ) := lt_trans (div_pos zero_lt_one hη) hK
    calc (1 : ℝ) / ((kOf n : ℝ) + 1)
        ≤ 1 / (K : ℝ) := one_div_le_one_div_of_le hK_pos (by linarith)
      _ < η := (div_lt_iff₀ hK_pos).mpr (by
          have := (div_lt_iff₀ hη).mp hK; linarith)

private theorem tendsto_rpow_neg_eighth :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop

omit [NeZero d] in
private theorem varianceCost_le_bound_sq (π : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)))
    (N : ClassicalOracle Θ X Y) (μ : ProbabilityMeasure Θ) :
    π.varianceCost N μ ≤ (π.bound : ℝ) ^ 2 := by
  have hsq : π.expectedSqCost N μ ≤ (π.bound : ℝ) ^ 2 := by
    have hat : ∀ θ, π.expectedSqCostAt N θ ≤ (π.bound : ℝ) ^ 2 := fun θ ↦ by
      rw [ClassicalAlg.expectedSqCostAt_eq_sum]
      calc ∑ k ∈ range (π.bound + 1), (k : ℝ) ^ 2 * π.stepProb N θ k
          ≤ ∑ k ∈ range (π.bound + 1), (π.bound : ℝ) ^ 2 * π.stepProb N θ k :=
            sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg k)
                (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)) 2)
              (π.stepProb_alg_nonneg N θ k)
        _ = (π.bound : ℝ) ^ 2 := by rw [← mul_sum, π.sum_stepProb_alg, mul_one]
    rw [ClassicalAlg.expectedSqCost_eq_integral]
    calc ∫ θ, π.expectedSqCostAt N θ ∂(μ : Measure Θ)
        ≤ ∫ _θ, (π.bound : ℝ) ^ 2 ∂(μ : Measure Θ) :=
          integral_mono ((π.continuous_expectedSqCostAt N).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const _) hat
      _ = (π.bound : ℝ) ^ 2 := by simp
  rw [ClassicalAlg.varianceCost_eq_sub]
  linarith [sq_nonneg (π.expectedCost N μ)]

private theorem rpow_tail_bound {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : b ≤ (n : ℝ) ^ (1 / 4 : ℝ)) :
    (n : ℝ) * b ^ 2 / ((n : ℝ) ^ (7 / 8 : ℝ)) ^ 2 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb2 : b ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc b ^ 2 ≤ ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ hb0 hb 2
      _ = (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
          norm_num
  have hden : ((n : ℝ) ^ (7 / 8 : ℝ)) ^ 2 = (n : ℝ) ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (7 / 8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  rw [hden]
  calc (n : ℝ) * b ^ 2 / (n : ℝ) ^ (7 / 4 : ℝ)
      ≤ (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (7 / 4 : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 hn_pos.le) (by positivity)
    _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [mul_comm, ← Real.rpow_add_one hn_pos.ne', ← Real.rpow_sub hn_pos]
        norm_num

/-- Unified Section 6 Chebyshev construction for `P_D` at base error `β ≥ 0` (`[P_D, β] ≠ ∅`) and
additive tail slack `α > 0`: builds `π_n` with `|π_n| ≤ n · D̄([P_D, β]) + o(n)` satisfying
`π_n ∈ [P_D, β + α]^n` for every `n`, and `π_n ∈ [P_D^n, α]` when `β = 0`. -/
private theorem lem_algo_cd_aux (P : DistProblem Θ X Y d) {β α : ℝ}
    (hfeas : (P.feasible β).Nonempty) (hα : 0 < α) :
    ∃ (πs : ∀ n : ℕ, OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleCoord n (β + α)) ∧
      (β = 0 → ∀ n, πs n ∈ P.feasibleJoint n α) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp β + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  classical
  have : Nonempty (P.feasible β) := hfeas.to_subtype
  have hchoose : ∀ k : ℕ, ∃ π : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)),
      π ∈ P.feasible β ∧ π.expectedCost P.oracle P.dist ≤ P.exp β + 1 / ((k : ℝ) + 1) :=
    fun k ↦ by
      obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt
        (lt_add_of_pos_right (P.exp β) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      exact ⟨π, hπ, hlt.le⟩
  choose πk hπk_feas hπk_cost using hchoose
  obtain ⟨kOf, hk_bd, hk_lim⟩ := exists_chebyshev_schedule (B := fun k ↦ (πk k).bound)
  let good : ℕ → Prop := fun n ↦
    1 ≤ n ∧ ((πk 0).bound : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧ (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ α
  let cutoff : ℕ → ℕ := fun n ↦
    Nat.floor ((n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ))
  let πs : ∀ n : ℕ, OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n := fun n ↦
    if good n then ((πk (kOf n)).repeatN n).truncate 0 (cutoff n)
    else (πk 0).repeatN n
  let err : ℕ → ℝ := fun n ↦
    if good n then 1 / ((kOf n : ℝ) + 1) + (n : ℝ) ^ (-(1 / 8 : ℝ))
    else (((πk 0).repeatN n).worstCost : ℝ)
  have hgood_ev : ∀ᶠ n : ℕ in atTop, good n := by
    have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    have h2 : ∀ᶠ n : ℕ in atTop, ((πk 0).bound : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have h3 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ α :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hα)
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3 using ⟨hn1, hn2, hn3⟩
  have htail_le : ∀ n : ℕ, good n →
      ∫ θ, (∫ r, (((πk (kOf n)).repeatN n).tree r).tailProb (P.oracle.prod n) θ (cutoff n)
        ∂(((πk (kOf n)).repeatN n).law : Measure _)) ∂(iidProb n P.dist : Measure _) ≤ α := by
    rintro n ⟨hn1, hb0, hna⟩
    let ρ := πk (kOf n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hc_pos : (0 : ℝ) < (n : ℝ) ^ (7 / 8 : ℝ) := by positivity
    have hiid := iidProb_eq_piProb n P.dist
    have hrep_exp : (ρ.repeatN n).expectedCost (P.oracle.prod n) (iidProb n P.dist) ≤
        (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) := by
      rw [hiid, ρ.expectedCost_repeatN]
      simp only [sum_const, card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hπk_cost (kOf n)) hn_pos.le
    have hBc : (ρ.repeatN n).expectedCost (P.oracle.prod n) (iidProb n P.dist) +
        (n : ℝ) ^ (7 / 8 : ℝ) ≤ (cutoff n : ℝ) + 1 := by
      have hlt := Nat.lt_floor_add_one
        ((n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ))
      linarith
    have hcheb := (ρ.repeatN n).integral_tailProb_le_variance_div_sq
      (P.oracle.prod n) (iidProb n P.dist) hc_pos hBc
    have hvar : (ρ.repeatN n).varianceCost (P.oracle.prod n) (iidProb n P.dist) ≤
        (n : ℝ) * (ρ.bound : ℝ) ^ 2 := by
      rw [hiid, ρ.varianceCost_repeatN]
      simp only [sum_const, card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (varianceCost_le_bound_sq ρ P.oracle P.dist) hn_pos.le
    refine hcheb.trans ((div_le_div_of_nonneg_right hvar (by positivity)).trans ?_)
    exact (rpow_tail_bound hn1 (Nat.cast_nonneg _) (hk_bd n hn1 hb0)).trans hna
  have hFc : ∀ (n : ℕ) (i : Fin n), MeasurableSet
      {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
        p.2 ∈ coordTarget P.target i p.1} := fun _ i ↦
    measurableSet_coordTarget_prod P.measurableSet_target i
  refine ⟨πs, err, fun n i ↦ ?_, fun hβ0 n ↦ ?_, fun n hn1 ↦ ?_, ?_⟩
  · dsimp only [πs]
    split_ifs with hg
    · refine (((πk (kOf n)).repeatN n).distErrorProb_truncate_le (P.oracle.prod n) (hFc n i)
        (iidProb n P.dist) 0 (cutoff n)).trans ?_
      have hbase : ((πk (kOf n)).repeatN n).distErrorProb (P.oracle.prod n)
          (coordTarget P.target i) (iidProb n P.dist) ≤ β := by
        rw [iidProb_eq_piProb, (πk (kOf n)).distErrorProb_repeatN_coord P.oracle
          P.measurableSet_target i]
        exact hπk_feas (kOf n)
      exact add_le_add hbase (htail_le n hg)
    · rw [iidProb_eq_piProb, (πk 0).distErrorProb_repeatN_coord P.oracle P.measurableSet_target i]
      exact (hπk_feas 0).trans (by linarith)
  · have hFj : MeasurableSet
        {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
          p.2 ∈ jointTarget P.target n p.1} := by
      have : {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
          p.2 ∈ jointTarget P.target n p.1} =
          ⋂ i : Fin n, {p | p.2 ∈ coordTarget P.target i p.1} := by
        ext ⟨θ, o⟩; simp [mem_jointTarget_iff, mem_coordTarget_iff]
      rw [this]; exact MeasurableSet.iInter (hFc n)
    have hrep0 : ∀ k : ℕ, ((πk k).repeatN n).distErrorProb (P.oracle.prod n)
        (jointTarget P.target n) (iidProb n P.dist) = 0 := fun k ↦ by
      refine le_antisymm ?_ (ClassicalAlg.distErrorProb_nonneg _ _ _ _)
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have h0 : (πk k).repeatN 0 ∈ P.feasibleJoint 0 0 := by
          rw [← P.feasibleCoord_zero_eq_feasibleJoint_zero 0]
          exact fun i ↦ Fin.elim0 i
        exact h0
      · refine P.feasibleCoord_div_subset_feasibleJoint hn_pos 0 fun i ↦ ?_
        simp only [zero_div]
        change ((πk k).repeatN n).distErrorProb _ _ _ ≤ 0
        rw [iidProb_eq_piProb, (πk k).distErrorProb_repeatN_coord P.oracle
          P.measurableSet_target i, ← hβ0]
        exact hπk_feas k
    dsimp only [πs]
    split_ifs with hg
    · refine (((πk (kOf n)).repeatN n).distErrorProb_truncate_le (P.oracle.prod n) hFj
        (iidProb n P.dist) 0 (cutoff n)).trans ?_
      rw [hrep0 (kOf n), zero_add]
      exact htail_le n hg
    · change ((πk 0).repeatN n).distErrorProb _ _ _ ≤ α
      rw [hrep0 0]; exact hα.le
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp only [πs, err]
    split_ifs with hg
    · have hwc : ((((πk (kOf n)).repeatN n).truncate 0 (cutoff n)).worstCost : ℝ) ≤
          (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ) := by
        have h1 : (((πk (kOf n)).repeatN n).truncate 0 (cutoff n)).worstCost ≤ cutoff n :=
          ClassicalAlg.worstCost_truncate_le _ _ _
        have hnn : 0 ≤ (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ) :=
          add_nonneg (mul_nonneg hn_pos.le (add_nonneg (P.exp_nonneg β) (by positivity)))
            (by positivity)
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hnn)
      rw [div_le_iff₀ hn_pos]
      refine hwc.trans_eq ?_
      have hpow : (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add_one hn_pos.ne']
        norm_num
      linear_combination hpow.symm
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hdiv : (((πk 0).repeatN n).worstCost : ℝ) / (n : ℝ) ≤
          (((πk 0).repeatN n).worstCost : ℝ) :=
        div_le_self (Nat.cast_nonneg _) h1
      linarith [P.exp_nonneg β]
  · have hlim : Tendsto (fun n : ℕ ↦ 1 / ((kOf n : ℝ) + 1) + (n : ℝ) ^ (-(1 / 8 : ℝ)))
        atTop (𝓝 0) := by
      simpa using hk_lim.add tendsto_rpow_neg_eighth
    exact hlim.congr' (by filter_upwards [hgood_ev] with n hn; simp [err, hn])

/-- **Lemma `Lem_algo_CD`** (`Proof_algorithms.tex:5–18`, positive error `ε > 0`):
For every `ε > 0` and `α ∈ (0, ε)`, there exist `π_n ∈ [P_D, ε]^n` (`n : ℕ`) whose amortized
worst-case complexity obeys `|π_n| / n ≤ D̄([P_D, ε - α]) + o(1)` (hence
`D([P_D, ε]^n) ≤ n · D̄([P_D, ε - α]) + o(n)`). -/
theorem lem_algo_cd (P : DistProblem Θ X Y d) {ε α : ℝ} (hα0 : 0 < α) (hαε : α < ε) :
    ∃ (πs : ∀ n : ℕ, OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleCoord n ε) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp (ε - α) + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  obtain ⟨πs, err, hcoord, _, hcost, hlim⟩ :=
    lem_algo_cd_aux P (P.feasible_pos (ε - α) (sub_pos.mpr hαε)) hα0
  exact ⟨πs, err, fun n ↦ by simpa using hcoord n, hcost, hlim⟩

/-- **Lemma `Lem_algo_CD` at `ε = 0`** (`Proof_algorithms.tex:5–18`, with `[P_D, 0] ≠ ∅`):
For every `α > 0`, there exist `π_n ∈ [P_D^n, α]` (`n : ℕ`) whose amortized worst-case complexity
obeys `|π_n| / n ≤ D̄([P_D, 0]) + o(1)` (hence `D([P_D^n, α]) ≤ n · D̄([P_D, 0]) + o(n)`). -/
theorem lem_algo_cd_zero (P : DistProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty)
    {α : ℝ} (hα0 : 0 < α) :
    ∃ (πs : ∀ n : ℕ, OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleJoint n α) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp 0 + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  obtain ⟨πs, err, _, hjoint, hcost, hlim⟩ := lem_algo_cd_aux P hfeas0 hα0
  exact ⟨πs, err, hjoint rfl, hcost, hlim⟩

/-- Unified Section 6 Chebyshev construction for `P_R` at base error `β ≥ 0` (`[P_R, β] ≠ ∅`) and
additive tail slack `α > 0`. -/
private theorem lem_algo_cr_aux [Nonempty Θ] (P : RandProblem Θ X Y d) {β α : ℝ}
    (hfeas : (P.feasible β).Nonempty) (hα : 0 < α) :
    ∃ (πs : ∀ n : ℕ, OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleCoord n (β + α)) ∧
      (β = 0 → ∀ n, πs n ∈ P.feasibleJoint n α) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp β + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  classical
  have : Nonempty (P.feasible β) := hfeas.to_subtype
  have : Nonempty (ProbabilityMeasure Θ) := ⟨diracProb (Classical.arbitrary Θ)⟩
  have hchoose : ∀ k : ℕ, ∃ π : OracleAlg Θ X Y (EuclideanSpace ℝ (Fin d)),
      π ∈ P.feasible β ∧
        ∀ μ : ProbabilityMeasure Θ, π.expectedCost P.oracle μ ≤ P.exp β + 1 / ((k : ℝ) + 1) :=
    fun k ↦ by
      obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt
        (lt_add_of_pos_right (P.exp β) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      exact ⟨π, hπ, fun μ ↦
        (le_ciSup ⟨(π.worstCost : ℝ), by
          rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ _⟩ μ).trans hlt.le⟩
  choose πk hπk_feas hπk_cost using hchoose
  obtain ⟨kOf, hk_bd, hk_lim⟩ := exists_chebyshev_schedule (B := fun k ↦ (πk k).bound)
  let good : ℕ → Prop := fun n ↦
    1 ≤ n ∧ ((πk 0).bound : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧ (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ α
  let cutoff : ℕ → ℕ := fun n ↦
    Nat.floor ((n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ))
  let πs : ∀ n : ℕ, OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n := fun n ↦
    if good n then ((πk (kOf n)).repeatN n).truncate 0 (cutoff n)
    else (πk 0).repeatN n
  let err : ℕ → ℝ := fun n ↦
    if good n then 1 / ((kOf n : ℝ) + 1) + (n : ℝ) ^ (-(1 / 8 : ℝ))
    else (((πk 0).repeatN n).worstCost : ℝ)
  have hgood_ev : ∀ᶠ n : ℕ in atTop, good n := by
    have h1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    have h2 : ∀ᶠ n : ℕ in atTop, ((πk 0).bound : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have h3 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ α :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds hα)
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3 using ⟨hn1, hn2, hn3⟩
  have htail_pt : ∀ (n : ℕ), good n → ∀ (θ : Fin n → Θ),
      ∫ r, (((πk (kOf n)).repeatN n).tree r).tailProb (P.oracle.prod n) θ (cutoff n)
        ∂(((πk (kOf n)).repeatN n).law : Measure _) ≤ α := by
    rintro n ⟨hn1, hb0, hna⟩ θ
    let ρ := πk (kOf n)
    let μs : Fin n → ProbabilityMeasure Θ := fun j ↦ diracProb (θ j)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hc_pos : (0 : ℝ) < (n : ℝ) ^ (7 / 8 : ℝ) := by positivity
    have hrep_exp : (ρ.repeatN n).expectedCost (P.oracle.prod n) (piProb μs) ≤
        (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) := by
      rw [ρ.expectedCost_repeatN]
      calc ∑ j : Fin n, ρ.expectedCost P.oracle (μs j)
          ≤ ∑ _j : Fin n, (P.exp β + 1 / ((kOf n : ℝ) + 1)) :=
            sum_le_sum fun j _ ↦ hπk_cost (kOf n) (μs j)
        _ = (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) := by
            simp only [sum_const, card_fin, nsmul_eq_mul]
    have hBc : (ρ.repeatN n).expectedCost (P.oracle.prod n) (piProb μs) +
        (n : ℝ) ^ (7 / 8 : ℝ) ≤ (cutoff n : ℝ) + 1 := by
      have hlt := Nat.lt_floor_add_one
        ((n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ))
      linarith
    have hcheb := (ρ.repeatN n).integral_tailProb_le_variance_div_sq
      (P.oracle.prod n) (piProb μs) hc_pos hBc
    rw [piProb_dirac θ, integral_dirac] at hcheb
    have hvar : (ρ.repeatN n).varianceCost (P.oracle.prod n) (piProb μs) ≤
        (n : ℝ) * (ρ.bound : ℝ) ^ 2 := by
      rw [ρ.varianceCost_repeatN]
      calc ∑ j : Fin n, ρ.varianceCost P.oracle (μs j)
          ≤ ∑ _j : Fin n, (ρ.bound : ℝ) ^ 2 :=
            sum_le_sum fun j _ ↦ varianceCost_le_bound_sq ρ P.oracle (μs j)
        _ = (n : ℝ) * (ρ.bound : ℝ) ^ 2 := by simp
    refine hcheb.trans ((div_le_div_of_nonneg_right hvar (by positivity)).trans ?_)
    exact (rpow_tail_bound hn1 (Nat.cast_nonneg _) (hk_bd n hn1 hb0)).trans hna
  have hFc : ∀ (n : ℕ) (i : Fin n), MeasurableSet
      {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
        p.2 ∈ coordTarget P.target i p.1} := fun _ i ↦
    measurableSet_coordTarget_prod P.measurableSet_target i
  refine ⟨πs, err, fun n θ i ↦ ?_, fun hβ0 n θ ↦ ?_, fun n hn1 ↦ ?_, ?_⟩
  · dsimp only [πs]
    split_ifs with hg
    · refine (((πk (kOf n)).repeatN n).errorProbAt_truncate_le (P.oracle.prod n) (hFc n i)
        0 (cutoff n) θ).trans ?_
      rw [(πk (kOf n)).errorProbAt_repeatN_coord P.oracle P.target i θ]
      exact add_le_add (hπk_feas (kOf n) (θ i)) (htail_pt n hg θ)
    · rw [(πk 0).errorProbAt_repeatN_coord P.oracle P.target i θ]
      linarith [hπk_feas 0 (θ i)]
  · have hFj : MeasurableSet
        {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
          p.2 ∈ jointTarget P.target n p.1} := by
      have : {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
          p.2 ∈ jointTarget P.target n p.1} =
          ⋂ i : Fin n, {p | p.2 ∈ coordTarget P.target i p.1} := by
        ext ⟨θ, o⟩; simp [mem_jointTarget_iff, mem_coordTarget_iff]
      rw [this]; exact MeasurableSet.iInter (hFc n)
    have hrep0 : ∀ k : ℕ, ((πk k).repeatN n).errorProbAt (P.oracle.prod n)
        (jointTarget P.target n) θ ≤ 0 := fun k ↦
      (((πk k).errorProbAt_repeatN_joint_le P.oracle P.measurableSet_target θ).trans
        (sum_nonpos fun i _ ↦ by rw [← hβ0]; exact hπk_feas k (θ i)))
    dsimp only [πs]
    split_ifs with hg
    · refine (((πk (kOf n)).repeatN n).errorProbAt_truncate_le (P.oracle.prod n) hFj
        0 (cutoff n) θ).trans ?_
      linarith [hrep0 (kOf n), htail_pt n hg θ]
    · exact (hrep0 0).trans hα.le
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp only [πs, err]
    split_ifs with hg
    · have hwc : ((((πk (kOf n)).repeatN n).truncate 0 (cutoff n)).worstCost : ℝ) ≤
          (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ) := by
        have h1 : (((πk (kOf n)).repeatN n).truncate 0 (cutoff n)).worstCost ≤ cutoff n :=
          ClassicalAlg.worstCost_truncate_le _ _ _
        have hnn : 0 ≤ (n : ℝ) * (P.exp β + 1 / ((kOf n : ℝ) + 1)) + (n : ℝ) ^ (7 / 8 : ℝ) :=
          add_nonneg (mul_nonneg hn_pos.le (add_nonneg (P.exp_nonneg β) (by positivity)))
            (by positivity)
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hnn)
      rw [div_le_iff₀ hn_pos]
      refine hwc.trans_eq ?_
      have hpow : (n : ℝ) ^ (-(1 / 8 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add_one hn_pos.ne']
        norm_num
      linear_combination hpow.symm
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hdiv : (((πk 0).repeatN n).worstCost : ℝ) / (n : ℝ) ≤
          (((πk 0).repeatN n).worstCost : ℝ) :=
        div_le_self (Nat.cast_nonneg _) h1
      linarith [P.exp_nonneg β]
  · have hlim : Tendsto (fun n : ℕ ↦ 1 / ((kOf n : ℝ) + 1) + (n : ℝ) ^ (-(1 / 8 : ℝ)))
        atTop (𝓝 0) := by
      simpa using hk_lim.add tendsto_rpow_neg_eighth
    exact hlim.congr' (by filter_upwards [hgood_ev] with n hn; simp [err, hn])

/-- **Lemma `Lem_algo_CR`** (`Proof_algorithms.tex:44–56`, positive error `ε > 0`):
For every `ε > 0` and `α ∈ (0, ε)`, there exist `π_n ∈ [P_R, ε]^n` (`n : ℕ`) whose amortized
worst-case complexity obeys `|π_n| / n ≤ R̄([P_R, ε - α]) + o(1)` (hence
`R([P_R, ε]^n) ≤ n · R̄([P_R, ε - α]) + o(n)`). -/
theorem lem_algo_cr [Nonempty Θ] (P : RandProblem Θ X Y d) {ε α : ℝ}
    (hα0 : 0 < α) (hαε : α < ε) :
    ∃ (πs : ∀ n : ℕ, OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleCoord n ε) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp (ε - α) + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  obtain ⟨πs, err, hcoord, _, hcost, hlim⟩ :=
    lem_algo_cr_aux P (P.feasible_pos (ε - α) (sub_pos.mpr hαε)) hα0
  exact ⟨πs, err, fun n ↦ by simpa using hcoord n, hcost, hlim⟩

/-- **Lemma `Lem_algo_CR` at `ε = 0`** (`Proof_algorithms.tex:44–56`, with `[P_R, 0] ≠ ∅`):
For every `α > 0`, there exist `π_n ∈ [P_R^n, α]` (`n : ℕ`) whose amortized worst-case complexity
obeys `|π_n| / n ≤ R̄([P_R, 0]) + o(1)` (hence `R([P_R^n, α]) ≤ n · R̄([P_R, 0]) + o(n)`). -/
theorem lem_algo_cr_zero [Nonempty Θ] (P : RandProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty)
    {α : ℝ} (hα0 : 0 < α) :
    ∃ (πs : ∀ n : ℕ, OracleAlgN Θ X Y (EuclideanSpace ℝ (Fin d)) n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ P.feasibleJoint n α) ∧
      (∀ n : ℕ, 1 ≤ n → ((πs n).worstCost : ℝ) / n ≤ P.exp 0 + err n) ∧
      Tendsto err atTop (𝓝 0) := by
  obtain ⟨πs, err, _, hjoint, hcost, hlim⟩ := lem_algo_cr_aux P hfeas0 hα0
  exact ⟨πs, err, hjoint rfl, hcost, hlim⟩

end ClassicalAlgorithms

end Papers.arxiv_2408_15570
