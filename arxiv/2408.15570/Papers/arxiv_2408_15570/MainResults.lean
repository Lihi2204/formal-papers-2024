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

public import Papers.arxiv_2408_15570.QuantumCounterexamples
public import Papers.arxiv_2408_15570.QuerySeparation

/-!
# Main Direct-Sum Theorems and Intended-Domain Instantiations

Section 7 (`Results.tex:1–187`) and Section 1 (`Introduction.tex:146–200`) of Daiki Suruga,
*Direct sum theorems beyond query complexity* (`arXiv:2408.15570v1`), plus Section 2.3 domain
instantiations (`Preliminaries.tex:127–169`).

## Main definitions

* `Papers.arxiv_2408_15570.bernoulliEstimationOracle`,
  `Papers.arxiv_2408_15570.bernoulliEstimationRandProblem`,
  `Papers.arxiv_2408_15570.bernoulliEstimationDistProblem`,
  `Papers.arxiv_2408_15570.quantumBernoulliEstimationRandProblem`,
  `Papers.arxiv_2408_15570.pacConceptRandProblem`: Section 2.3 continuum and discrete problems.

## Main results

* `thm_unified_amortized_d`, `thm_unified_amortized_r`, `thm_unified_amortized_qd`,
  `thm_unified_amortized_qr` (**Theorem 1**, `Results.tex:4–11`, `Introduction.tex:146–153`).
* `prop_unified_additivity_d`, `prop_unified_additivity_r`, `prop_unified_additivity_qd`,
  `prop_unified_additivity_qr` (**Proposition 5**, `Results.tex:39–44`).
* `prop_direct_sum_expec_d_deterministic`, `prop_direct_sum_expec_r_deterministic`,
  `prop_direct_sum_expec_d`, `prop_direct_sum_expec_r`, `prop_direct_sum_expec_qd`,
  `prop_direct_sum_expec_qr` (**Proposition 6**, `Results.tex:50–67`).
* `thm_direct_sum_expec_0_d_deterministic`, `thm_direct_sum_expec_0_r_deterministic`,
  `thm_direct_sum_expec_0_d`, `thm_direct_sum_expec_0_r`, `thm_direct_sum_expec_0_qd`,
  `thm_direct_sum_expec_0_qr` (**Theorem 3**, `Results.tex:127–144`, `Introduction.tex:193–200`).
* `cor_direct_sum_worst_d`, `cor_direct_sum_worst_d_deterministic`, `cor_direct_sum_worst_upper_d`,
  `cor_direct_sum_worst_upper_qd` (**Corollary 3**, `Results.tex:150–160`).
* `thm_unified_amortized_Theta_d_deterministic`, `thm_unified_amortized_Theta_r_deterministic`,
  `thm_unified_amortized_Theta_d`, `thm_unified_amortized_Theta_r`,
  `thm_unified_amortized_Theta_qd`, `thm_unified_amortized_Theta_qr` (**Theorem 2**,
  `Results.tex:173–182`, `Introduction.tex:160–169`).
* `bernoulliEstimation_nondegenerate`, `pacConceptRandProblem_nondegenerate`: Section 2.3 witnesses.
-/

public section

namespace Papers.arxiv_2408_15570

open Finset Filter MeasureTheory Topology
open scoped ENNReal NNReal

universe u v v' z

/-! ### Part 1: Theorem 1 (`Results.tex:4–11`, `Introduction.tex:146–153`,
  `Thm_unified_amortized`) -/

private theorem tendsto_of_ge_and_forall_pos {f : ℕ → ℝ} {L : ℝ}
    (hlb : ∀ n : ℕ, 1 ≤ n → L ≤ f n)
    (hub : ∀ η : ℝ, 0 < η → ∃ err : ℕ → ℝ,
      Tendsto err atTop (𝓝 0) ∧ ∀ n : ℕ, 1 ≤ n → f n ≤ L + η / 2 + err n) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨err, herr_lim, herr_ub⟩ := hub η hη
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp herr_lim (η / 2) (half_pos hη)
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have hn0 : N₀ ≤ n := (le_max_right 1 N₀).trans hn
  have he := hN₀ n hn0
  rw [Real.dist_eq, sub_zero] at he
  have he_lt : err n < η / 2 := (abs_lt.mp he).2
  have hge := hlb n hn1
  have hle := herr_ub n hn1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private theorem tendsto_amortized_of_add_and_algo {worstCoord : ℕ → ℕ} {exp : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hlb_coord : ∀ n : ℕ, (n : ℝ) * exp ε ≤ worstCoord n)
    (hcont_at : ContinuousAt exp ε)
    (halgo : ∀ {α : ℝ}, 0 < α → α < ε → ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → (worstCoord n : ℝ) / n ≤ exp (ε - α) + err n) :
    Tendsto (fun n : ℕ ↦ (worstCoord n : ℝ) / n) atTop (𝓝 (exp ε)) := by
  refine tendsto_of_ge_and_forall_pos (fun n hn ↦ ?_) (fun η hη ↦ ?_)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn_pos, mul_comm]; exact hlb_coord n
  · obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hcont_at (η / 2) (half_pos hη)
    let α : ℝ := min (ε / 2) (δ / 2)
    have hα0 : 0 < α := lt_min (half_pos hε) (half_pos hδ)
    have hαε : α < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hdist : dist (ε - α) ε < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hα0]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hexp_lt : exp (ε - α) < exp ε + η / 2 := by
      have := hcont hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
    obtain ⟨err, herr_lim, hub⟩ := halgo hα0 hαε
    exact ⟨err, herr_lim, fun n hn ↦ (hub n hn).trans (by linarith)⟩

private theorem exists_err_worst_div_le {Alg : ℕ → Type*} {S : ∀ n, Set (Alg n)}
    {cost : ∀ {n}, Alg n → ℕ} {target : ℝ} {P : ℕ → Prop}
    (h : ∃ (πs : ∀ n, Alg n) (err : ℕ → ℝ),
      (∀ n, πs n ∈ S n) ∧
      (∀ n, P n → (cost (πs n) : ℝ) / n ≤ target + err n) ∧
      Tendsto err atTop (𝓝 0)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n, P n → ((⨅ π : S n, cost π.1 : ℕ) : ℝ) / n ≤ target + err n := by
  obtain ⟨πs, err, hπs_feas, hπs_cost, herr_lim⟩ := h
  exact ⟨err, herr_lim, fun n hn ↦
    (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sInf_le (Set.mem_range_self ⟨πs n, hπs_feas n⟩)))
      (Nat.cast_nonneg n)).trans (hπs_cost n hn)⟩

/-- **Theorem 1 (`C = D`)** (`Results.tex:4–11`, `Introduction.tex:146–153`,
`Thm_unified_amortized`): for any classical distributional problem `P_D` and any `ε > 0`,
`lim_{n → ∞} D([P_D, ε]^n) / n = D̄([P_D, ε])`. -/
theorem thm_unified_amortized_d {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P.worstCoord n ε : ℝ) / n) atTop (𝓝 (P.exp ε)) := by
  have hfeas : (P.feasible ε).Nonempty := P.feasible_pos ε hε
  exact tendsto_amortized_of_add_and_algo hε
    (fun n ↦ (prop_equal_go P n hfeas).symm.trans_le
      (P.expCoord_le_worstCoord n (P.feasibleCoord_nonempty n hfeas)))
    (lem_conti_cd P hε) fun hα0 hαε ↦ exists_err_worst_div_le (lem_algo_cd P hα0 hαε)

/-- **Theorem 1 (`C = R`)** (`Results.tex:4–11`, `Introduction.tex:146–153`,
`Thm_unified_amortized`): for any classical randomized problem `P_R` and any `ε > 0`,
`lim_{n → ∞} R([P_R, ε]^n) / n = R̄([P_R, ε])`. -/
theorem thm_unified_amortized_r {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P.worstCoord n ε : ℝ) / n) atTop (𝓝 (P.exp ε)) := by
  have hfeas : (P.feasible ε).Nonempty := P.feasible_pos ε hε
  exact tendsto_amortized_of_add_and_algo hε
    (fun n ↦ (prop_direct_sum_randomized_go P n hfeas).symm.trans_le
      (P.expCoord_le_worstCoord n (P.feasibleCoord_nonempty n hfeas)))
    (lem_conti_cr P hε) fun hα0 hαε ↦ exists_err_worst_div_le (lem_algo_cr P hα0 hαε)

/-- **Theorem 1 (`C = QD`)** (`Results.tex:4–11`, `Introduction.tex:146–153`,
`Thm_unified_amortized`): for any quantum distributional problem `P_{QD}` and any `ε > 0`,
`lim_{n → ∞} QD([P_{QD}, ε]^n) / n = QD̄([P_{QD}, ε])`. -/
theorem thm_unified_amortized_qd {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]
    (P : QDistProblem Θ QIn QOut HOut d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P.worstCoord n ε : ℝ) / n) atTop (𝓝 (P.exp ε)) := by
  have hfeas : (P.feasible ε).Nonempty := P.feasible_pos ε hε
  exact tendsto_amortized_of_add_and_algo hε
    (fun n ↦ (prop_equal_qd P n hfeas).symm.trans_le
      (P.expCoord_le_worstCoord n (P.feasibleCoord_nonempty n hfeas)))
    (lem_conti_qd P hε) fun hα0 hαε ↦ exists_err_worst_div_le (lem_algo_qd P hα0 hαε)

/-- **Theorem 1 (`C = QR`)** (`Results.tex:4–11`, `Introduction.tex:146–153`,
`Thm_unified_amortized`): for any quantum randomized problem `P_{QR}` and any `ε > 0`,
`lim_{n → ∞} QR([P_{QR}, ε]^n) / n = QR̄([P_{QR}, ε])`. -/
theorem thm_unified_amortized_qr {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]
    (P : QRandProblem Θ QIn QOut HOut d) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P.worstCoord n ε : ℝ) / n) atTop (𝓝 (P.exp ε)) := by
  have hfeas : (P.feasible ε).Nonempty := P.feasible_pos ε hε
  exact tendsto_amortized_of_add_and_algo hε
    (fun n ↦ (prop_equal_qr P n hfeas).symm.trans_le
      (P.expCoord_le_worstCoord n (P.feasibleCoord_nonempty n hfeas)))
    (lem_conti_qr P hε) fun hα0 hαε ↦ exists_err_worst_div_le (lem_algo_qr P hα0 hαε)

/-! ### Part 2: Proposition `Prop_unified_additivity` (`Results.tex:39–44`) -/

/-- **Proposition 5 (`C = D`)** (`Results.tex:39–44`, `Prop_unified_additivity`):
`D̄([P_D, ε]^n) = n · D̄([P_D, ε])` whenever `[P_D, ε] ≠ ∅` (automatic for all `ε > 0`). -/
theorem prop_unified_additivity_d {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (n : ℕ) {ε : ℝ} (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε = (n : ℝ) * P.exp ε :=
  prop_equal_go P n hfeas

/-- **Proposition 5 (`C = R`)** (`Results.tex:39–44`, `Prop_unified_additivity`):
`R̄([P_R, ε]^n) = n · R̄([P_R, ε])` whenever `[P_R, ε] ≠ ∅` (automatic for all `ε > 0`). -/
theorem prop_unified_additivity_r {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (n : ℕ) {ε : ℝ} (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε = (n : ℝ) * P.exp ε :=
  prop_direct_sum_randomized_go P n hfeas

/-- **Proposition 5 (`C = QD`)** (`Results.tex:39–44`, `Prop_unified_additivity`):
`QD̄([P_{QD}, ε]^n) = n · QD̄([P_{QD}, ε])` whenever `[P_{QD}, ε] ≠ ∅` (automatic for `ε > 0`). -/
theorem prop_unified_additivity_qd {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]
    (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ} (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε = (n : ℝ) * P.exp ε :=
  prop_equal_qd P n hfeas

/-- **Proposition 5 (`C = QR`)** (`Results.tex:39–44`, `Prop_unified_additivity`):
`QR̄([P_{QR}, ε]^n) = n · QR̄([P_{QR}, ε])` whenever `[P_{QR}, ε] ≠ ∅` (automatic for `ε > 0`). -/
theorem prop_unified_additivity_qr {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]
    (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ} (hfeas : (P.feasible ε).Nonempty) :
    P.expCoord n ε = (n : ℝ) * P.exp ε :=
  prop_equal_qr P n hfeas

/-! ### Part 3: Structural Joint-vs-Coordinate Expected Complexity Inequalities -/

private theorem mul_exp_le_expJoint_d {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (n : ℝ) * P.exp ε ≤ P.expJoint n ε := by
  rw [← prop_equal_go P n (P.feasible_pos ε hε)]
  have : Nonempty (P.feasibleJoint n ε) := (P.feasibleJoint_nonempty_pos n hε).to_subtype
  refine le_ciInf fun ⟨σ, hσ⟩ ↦ ciInf_le
    ⟨0, by rintro _ ⟨τ, rfl⟩; exact τ.1.expectedCost_nonneg _ _⟩
    (⟨σ, P.feasibleJoint_subset_feasibleCoord n ε hσ⟩ : P.feasibleCoord n ε)

private theorem expJoint_le_mul_exp_div_d {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.expJoint n ε ≤ (n : ℝ) * P.exp (ε / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    have h0 : ClassicalAlg.const Fin.elim0 ∈ P.feasibleJoint 0 ε := by
      have h00 : ClassicalAlg.const Fin.elim0 ∈ P.feasibleJoint 0 0 := by
        rw [← P.feasibleCoord_zero_eq_feasibleJoint_zero 0]
        exact fun i ↦ Fin.elim0 i
      exact le_trans h00 hε.le
    refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
      (⟨ClassicalAlg.const Fin.elim0, h0⟩ : P.feasibleJoint 0 ε)).trans ?_
    simp
  · have hfeas_div : (P.feasible (ε / n)).Nonempty :=
      P.feasible_pos _ (div_pos hε (Nat.cast_pos.mpr hn))
    rw [← prop_equal_go P n hfeas_div]
    have : Nonempty (P.feasibleCoord n (ε / n)) :=
      (P.feasibleCoord_nonempty n hfeas_div).to_subtype
    refine le_ciInf fun ⟨σ, hσ⟩ ↦ ciInf_le
      ⟨0, by rintro _ ⟨τ, rfl⟩; exact τ.1.expectedCost_nonneg _ _⟩
      (⟨σ, P.feasibleCoord_div_subset_feasibleJoint hn ε hσ⟩ : P.feasibleJoint n ε)

private theorem mul_exp_le_expJoint_r {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (n : ℝ) * P.exp ε ≤ P.expJoint n ε := by
  rw [← prop_direct_sum_randomized_go P n (P.feasible_pos ε hε)]
  have : Nonempty (P.feasibleJoint n ε) := (P.feasibleJoint_nonempty_pos n hε).to_subtype
  refine le_ciInf fun ⟨σ, hσ⟩ ↦ ciInf_le
    ⟨0, by rintro _ ⟨τ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ τ.1.expectedCost_nonneg _ _⟩
    (⟨σ, P.feasibleJoint_subset_feasibleCoord n ε hσ⟩ : P.feasibleCoord n ε)

private theorem expJoint_le_mul_exp_div_r {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.expJoint n ε ≤ (n : ℝ) * P.exp (ε / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    have : Nonempty (Fin 0 → ProbabilityMeasure Θ) := ⟨Fin.elim0⟩
    have h0 : ClassicalAlg.const Fin.elim0 ∈ P.feasibleJoint 0 ε := by
      have h00 : ClassicalAlg.const Fin.elim0 ∈ P.feasibleJoint 0 0 := by
        rw [← P.feasibleCoord_zero_eq_feasibleJoint_zero 0]
        exact fun _ i ↦ Fin.elim0 i
      exact fun θ ↦ (h00 θ).trans hε.le
    refine (ciInf_le ⟨0, by
      rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ σ.1.expectedCost_nonneg _ _⟩
      (⟨ClassicalAlg.const Fin.elim0, h0⟩ : P.feasibleJoint 0 ε)).trans ?_
    refine ciSup_le fun _ ↦ ?_
    simp
  · have hfeas_div : (P.feasible (ε / n)).Nonempty :=
      P.feasible_pos _ (div_pos hε (Nat.cast_pos.mpr hn))
    rw [← prop_direct_sum_randomized_go P n hfeas_div]
    have : Nonempty (P.feasibleCoord n (ε / n)) :=
      (P.feasibleCoord_nonempty n hfeas_div).to_subtype
    refine le_ciInf fun ⟨σ, hσ⟩ ↦ ciInf_le
      ⟨0, by rintro _ ⟨τ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ τ.1.expectedCost_nonneg _ _⟩
      (⟨σ, P.feasibleCoord_div_subset_feasibleJoint hn ε hσ⟩ : P.feasibleJoint n ε)

private theorem mul_exp_le_expJoint_qd {Θ : Type u} {QIn : Type v} {QOut : Type v'}
    {HOut : Type z} {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]
    (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (n : ℝ) * P.exp ε ≤ P.expJoint n ε := by
  rw [← prop_equal_qd P n (P.feasible_pos ε hε)]
  have : Nonempty (P.feasibleJoint n ε) := (P.feasibleJoint_nonempty_pos n hε).to_subtype
  refine le_ciInf fun ⟨σ, hσ⟩ ↦ ciInf_le
    ⟨0, by rintro _ ⟨τ, rfl⟩; exact τ.1.expectedCost_nonneg _ _⟩
    (⟨σ, P.feasibleJoint_subset_feasibleCoord n ε hσ⟩ : P.feasibleCoord n ε)

private theorem expJoint_le_mul_exp_div_qd {Θ : Type u} {QIn : Type v} {QOut : Type v'}
    {HOut : Type z} {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]
    (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.expJoint n ε ≤ (n : ℝ) * P.exp (ε / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    let σ₀ : DensityState (Fin 0 → HOut) := DensityState.basis Fin.elim0
    have h0 : (QuantumAlg.const σ₀ Fin.elim0 :
        QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) 0) ∈ P.feasibleJoint 0 ε := by
      have h00 : (QuantumAlg.const σ₀ Fin.elim0 :
          QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) 0) ∈ P.feasibleJoint 0 0 := by
        rw [← P.feasibleCoord_zero_eq_feasibleJoint_zero 0]
        exact fun i ↦ Fin.elim0 i
      exact le_trans h00 hε.le
    refine (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
      (⟨QuantumAlg.const σ₀ Fin.elim0, h0⟩ : P.feasibleJoint 0 ε)).trans ?_
    simp
  · have hfeas_div : (P.feasible (ε / n)).Nonempty :=
      P.feasible_pos _ (div_pos hε (Nat.cast_pos.mpr hn))
    rw [← prop_equal_qd P n hfeas_div]
    have : Nonempty (P.feasibleCoord n (ε / n)) :=
      (P.feasibleCoord_nonempty n hfeas_div).to_subtype
    refine le_ciInf fun ⟨σ, hσ⟩ ↦ ciInf_le
      ⟨0, by rintro _ ⟨τ, rfl⟩; exact τ.1.expectedCost_nonneg _ _⟩
      (⟨σ, P.feasibleCoord_div_subset_feasibleJoint hn ε hσ⟩ : P.feasibleJoint n ε)

private theorem mul_exp_le_expJoint_qr {Θ : Type u} {QIn : Type v} {QOut : Type v'}
    {HOut : Type z} {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]
    (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (n : ℝ) * P.exp ε ≤ P.expJoint n ε := by
  rw [← prop_equal_qr P n (P.feasible_pos ε hε)]
  have : Nonempty (P.feasibleJoint n ε) := (P.feasibleJoint_nonempty_pos n hε).to_subtype
  refine le_ciInf fun ⟨σ, hσ⟩ ↦ ciInf_le
    ⟨0, by rintro _ ⟨τ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ τ.1.expectedCost_nonneg _ _⟩
    (⟨σ, P.feasibleJoint_subset_feasibleCoord n ε hσ⟩ : P.feasibleCoord n ε)

private theorem expJoint_le_mul_exp_div_qr {Θ : Type u} {QIn : Type v} {QOut : Type v'}
    {HOut : Type z} {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]
    (P : QRandProblem Θ QIn QOut HOut d) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.expJoint n ε ≤ (n : ℝ) * P.exp (ε / n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    have : Nonempty (Fin 0 → ProbabilityMeasure Θ) := ⟨Fin.elim0⟩
    let σ₀ : DensityState (Fin 0 → HOut) := DensityState.basis Fin.elim0
    have h0 : (QuantumAlg.const σ₀ Fin.elim0 :
        QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) 0) ∈ P.feasibleJoint 0 ε := by
      have h00 : (QuantumAlg.const σ₀ Fin.elim0 :
          QOracleAlgN Θ QIn QOut HOut (EuclideanSpace ℝ (Fin d)) 0) ∈ P.feasibleJoint 0 0 := by
        rw [← P.feasibleCoord_zero_eq_feasibleJoint_zero 0]
        exact fun _ i ↦ Fin.elim0 i
      exact fun θ ↦ (h00 θ).trans hε.le
    refine (ciInf_le ⟨0, by
      rintro _ ⟨σ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ σ.1.expectedCost_nonneg _ _⟩
      (⟨QuantumAlg.const σ₀ Fin.elim0, h0⟩ : P.feasibleJoint 0 ε)).trans ?_
    refine ciSup_le fun _ ↦ ?_
    simp
  · have hfeas_div : (P.feasible (ε / n)).Nonempty :=
      P.feasible_pos _ (div_pos hε (Nat.cast_pos.mpr hn))
    rw [← prop_equal_qr P n hfeas_div]
    have : Nonempty (P.feasibleCoord n (ε / n)) :=
      (P.feasibleCoord_nonempty n hfeas_div).to_subtype
    refine le_ciInf fun ⟨σ, hσ⟩ ↦ ciInf_le
      ⟨0, by rintro _ ⟨τ, rfl⟩; exact Real.iSup_nonneg fun _ ↦ τ.1.expectedCost_nonneg _ _⟩
      (⟨σ, P.feasibleCoord_div_subset_feasibleJoint hn ε hσ⟩ : P.feasibleJoint n ε)

/-! ### Part 4: Proposition `Prop_direct_sum_expec` (`Results.tex:50–67`) -/

/-- Any classical `RandProblem` on a nonempty finite space `Θ` with a deterministic oracle
automatically satisfies `[P_R, 0] ≠ ∅` via union-bound derandomization at `ε = 1 / (2 |Θ|)`. -/
theorem feasible_zero_nonempty_of_isDeterministic {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Finite Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hdet : P.oracle.IsDeterministic) :
    (P.feasible 0).Nonempty := by
  let _ : Fintype Θ := Fintype.ofFinite Θ
  have hcard_pos : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  let ε : ℝ := 1 / (2 * (Fintype.card Θ : ℝ))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨π, hπ⟩ := P.feasible_pos ε hε_pos
  let g : π.Seed → ℝ := fun r ↦ ∑ θ : Θ, (π.tree r).errorProb P.oracle P.target θ
  have hg_int : Integrable g (π.law : Measure π.Seed) :=
    integrable_finsetSum _ fun θ _ ↦
      π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ
  have hint_lt1 : ∫ r, g r ∂(π.law : Measure π.Seed) < 1 := by
    dsimp only [g]
    rw [integral_finsetSum _ fun θ _ ↦
      π.integrable_tree_errorProb_seed P.oracle P.measurableSet_target θ]
    calc ∑ θ : Θ, π.errorProbAt P.oracle P.target θ
        ≤ ∑ _θ : Θ, ε := sum_le_sum fun θ _ ↦ hπ θ
      _ = (Fintype.card Θ : ℝ) * (1 / (2 * (Fintype.card Θ : ℝ))) := by simp [ε]
      _ = 1 / 2 := by field_simp [hcard_pos.ne']
      _ < 1 := by norm_num
  have hex : ∃ r : π.Seed, g r < 1 := by
    by_contra hall
    push Not at hall
    have h1 : (1 : ℝ) ≤ ∫ r, g r ∂(π.law : Measure π.Seed) := by
      calc (1 : ℝ) = ∫ _r, (1 : ℝ) ∂(π.law : Measure π.Seed) := by simp
        _ ≤ ∫ r, g r ∂(π.law : Measure π.Seed) :=
            integral_mono (integrable_const 1) hg_int hall
    linarith
  obtain ⟨r, hr⟩ := hex
  have htree01 : ∀ (θ : Θ) (t : OracleTree X Y (EuclideanSpace ℝ (Fin d))),
      t.errorProb P.oracle P.target θ = 0 ∨ t.errorProb P.oracle P.target θ = 1 := fun θ t ↦ by
    classical
    induction t with
    | leaf o =>
      rw [OracleTree.errorProb_leaf]
      by_cases ho : o ∈ P.target θ <;> simp [ho]
    | query x next ih =>
      obtain ⟨y₀, hy₀⟩ := hdet.exists_prob_eq_one θ x
      have hother : ∀ y ≠ y₀, P.oracle.prob θ x y = 0 := fun y hy ↦ by
        have hsum := P.oracle.sum_prob θ x
        rw [← add_sum_erase univ _ (mem_univ y₀), hy₀] at hsum
        have h0 : ∑ z ∈ univ.erase y₀, P.oracle.prob θ x z = 0 := by linarith
        exact le_antisymm
          ((single_le_sum (fun z _ ↦ P.oracle.prob_nonneg θ x z)
            (mem_erase.mpr ⟨hy, mem_univ y⟩)).trans_eq h0)
          (P.oracle.prob_nonneg θ x y)
      rw [OracleTree.errorProb_query, sum_eq_single y₀
        (fun y _ hy ↦ by simp [hother y hy]) (by simp), hy₀, one_mul]
      exact ih y₀
  refine ⟨ClassicalAlg.ofTree (π.tree r), fun θ ↦ ?_⟩
  rw [errorProbAt_ofTree]
  rcases htree01 θ (π.tree r) with h0 | h1
  · exact h0.le
  · exfalso
    have hge : (1 : ℝ) ≤ g r := by
      rw [← h1]
      exact single_le_sum (fun θ' _ ↦ (π.tree r).errorProb_nonneg P.oracle P.target θ')
        (mem_univ θ)
    linarith

/-- **Proposition 6(i) (`Prop_direct_sum_expec`, deterministic `C = D`)** (`Results.tex:53–59`):
for any finite-`Θ` classical distributional problem `P_D` with deterministic oracle and non-trivial
distribution `μ`, for all `n : ℕ` and `0 < ε < min(99 / 100, μ_min ^ 2)`,
`(1 - √ε) · n · D̄([P_D, ε / n]) ≤ D̄([P_D^n, ε]) ≤
  n · D̄([P_D, ε / n])` (with `1 - √ε ≥ 1 / 2`). -/
theorem prop_direct_sum_expec_d_deterministic {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hdet : P.oracle.IsDeterministic)
    (hnontriv : IsNontrivialDist P.dist) (n : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε_lt : ε < min (99 / 100) (minSupportProb P.dist ^ 2)) :
    (1 - Real.sqrt ε) * ((n : ℝ) * P.exp (ε / n)) ≤ P.expJoint n ε ∧
      (1 / 2 : ℝ) * ((n : ℝ) * P.exp (ε / n)) ≤ P.expJoint n ε ∧
      P.expJoint n ε ≤ (n : ℝ) * P.exp (ε / n) := by
  have hub := expJoint_le_mul_exp_div_d P n hε0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero] at hub ⊢
    have h0 : 0 ≤ P.expJoint 0 ε := by simpa using mul_exp_le_expJoint_d P 0 hε0
    exact ⟨h0, h0, hub⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmin_pos := minSupportProb_pos P.dist
    have hmin_half := minSupportProb_le_half_of_isNontrivial hnontriv
    have hε_sq : ε < minSupportProb P.dist ^ 2 := lt_of_lt_of_le hε_lt (min_le_right _ _)
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    have hsqrt_min : Real.sqrt ε < minSupportProb P.dist := (Real.sqrt_lt' hmin_pos).mpr hε_sq
    have hsqrt_half : Real.sqrt ε < 1 / 2 := lt_of_lt_of_le hsqrt_min hmin_half
    let α : ℝ := ε * Real.sqrt ε / (n : ℝ)
    have hα_pos : 0 < α := by dsimp only [α]; positivity
    have hα_div : α / Real.sqrt ε = ε / (n : ℝ) := by
      dsimp only [α]
      rw [div_right_comm, mul_div_cancel_right₀ _ hsqrt_pos.ne']
    have hα_le : α ≤ ε / (n : ℝ) := by
      dsimp only [α]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hε0.le (by linarith)) hn_pos.le
    have hcd := lem_conti_0_cd_deterministic P hdet hα_pos.le hε0 hsqrt_min
      (by rw [hα_div]; exact P.feasible_pos _ (div_pos hε0 hn_pos))
    rw [hα_div] at hcd
    have hanti : P.exp (ε / n) ≤ P.exp α := P.exp_anti hα_le (P.feasible_pos α hα_pos)
    have h1 : (1 - Real.sqrt ε) * P.exp (ε / n) ≤ P.exp ε := by linarith
    have hlb1 : (1 - Real.sqrt ε) * ((n : ℝ) * P.exp (ε / n)) ≤ P.expJoint n ε := by
      calc (1 - Real.sqrt ε) * ((n : ℝ) * P.exp (ε / n))
          = (n : ℝ) * ((1 - Real.sqrt ε) * P.exp (ε / n)) := by ring
        _ ≤ (n : ℝ) * P.exp ε := mul_le_mul_of_nonneg_left h1 hn_pos.le
        _ ≤ P.expJoint n ε := mul_exp_le_expJoint_d P n hε0
    have hlb2 : (1 / 2 : ℝ) * ((n : ℝ) * P.exp (ε / n)) ≤ P.expJoint n ε := by
      refine le_trans ?_ hlb1
      exact mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg hn_pos.le (P.exp_nonneg _))
    exact ⟨hlb1, hlb2, hub⟩

/-- **Proposition 6(ii) (`Prop_direct_sum_expec`, deterministic `C = R`)** (`Results.tex:61–66`):
for any nonempty finite-`Θ` classical randomized problem `P_R` with deterministic oracle, for all
`n : ℕ` and `0 < ε < 1 / (128 |Θ| ^ 2)`,
`(1 / 2) · n · R̄([P_R, ε / n]) ≤ R̄([P_R^n, ε]) ≤ n · R̄([P_R, ε / n])`. -/
theorem prop_direct_sum_expec_r_deterministic {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hdet : P.oracle.IsDeterministic) (n : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε_lt : ε < 1 / (128 * (Fintype.card Θ : ℝ) ^ 2)) :
    (1 / 2 : ℝ) * ((n : ℝ) * P.exp (ε / n)) ≤ P.expJoint n ε ∧
      P.expJoint n ε ≤ (n : ℝ) * P.exp (ε / n) := by
  have hcard_pos : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  have hfeas0 := feasible_zero_nonempty_of_isDeterministic P hdet
  have hε_cr : ε < ((1 / 2 : ℝ) / (4 * (Fintype.card Θ : ℝ))) ^ 2 := by
    rw [show ((1 / 2 : ℝ) / (4 * (Fintype.card Θ : ℝ))) ^ 2 =
      1 / (64 * (Fintype.card Θ : ℝ) ^ 2) by ring]
    exact hε_lt.trans ((div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      (by nlinarith [sq_pos_of_pos hcard_pos]))
  have hcr := lem_conti_0_cr_deterministic P hdet hfeas0 (δ := 1 / 2)
    (by norm_num) (by norm_num) hε0 hε_cr
  refine ⟨?_, expJoint_le_mul_exp_div_r P n hε0⟩
  calc (1 / 2 : ℝ) * ((n : ℝ) * P.exp (ε / n))
      ≤ (1 / 2 : ℝ) * ((n : ℝ) * P.exp 0) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (P.exp_anti (by positivity) hfeas0) (Nat.cast_nonneg n))
          (by norm_num)
    _ = (n : ℝ) * ((1 - 1 / 2 : ℝ) * P.exp 0) := by ring
    _ ≤ (n : ℝ) * P.exp ε := mul_le_mul_of_nonneg_left hcr (Nat.cast_nonneg n)
    _ ≤ P.expJoint n ε := mul_exp_le_expJoint_r P n hε0

private theorem exists_small_eps_threshold {g : ℝ → ℝ}
    (hnn : ∀ ε, 0 ≤ g ε) (hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε < ε₀ → (1 / 2 : ℝ) * g 0 ≤ g ε := by
  rcases eq_or_lt_of_le (hnn 0) with h0 | hp
  · exact ⟨1, zero_lt_one, fun {ε} _ _ ↦ by rw [← h0, mul_zero]; exact hnn ε⟩
  · have hev := (Metric.tendsto_nhdsWithin_nhds.mp hlim) (g 0 / 2) (half_pos hp)
    obtain ⟨ε₀, hε₀, hball⟩ := hev
    refine ⟨ε₀, hε₀, fun {ε} hε hlt ↦ ?_⟩
    have hd : dist ε 0 < ε₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hε]
    have hclose := hball hε hd
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1]

private theorem expec_div_bounds_of_conti_0 {expJoint : ℕ → ℝ → ℝ} {exp : ℝ → ℝ}
    (hnn : ∀ ε, 0 ≤ exp ε) (hlim : Tendsto exp (𝓝[>] 0) (𝓝 (exp 0)))
    (hanti : ∀ {δ : ℝ}, 0 ≤ δ → exp δ ≤ exp 0)
    (hlb_joint : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → (n : ℝ) * exp ε ≤ expJoint n ε)
    (hub_joint : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → expJoint n ε ≤ (n : ℝ) * exp (ε / n)) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * exp (ε / n)) ≤ expJoint n ε ∧
        expJoint n ε ≤ (n : ℝ) * exp (ε / n)) ∧
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * exp 0) ≤ expJoint n ε ∧
        expJoint n ε ≤ (n : ℝ) * exp 0) := by
  obtain ⟨ε₀, hε₀, hlb0⟩ := exists_small_eps_threshold hnn hlim
  have h0_lb : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * exp 0) ≤ expJoint n ε := fun n {ε} hε hlt ↦ by
    calc (1 / 2 : ℝ) * ((n : ℝ) * exp 0)
        = (n : ℝ) * ((1 / 2 : ℝ) * exp 0) := by ring
      _ ≤ (n : ℝ) * exp ε := mul_le_mul_of_nonneg_left (hlb0 hε hlt) (Nat.cast_nonneg n)
      _ ≤ expJoint n ε := hlb_joint n hε
  refine ⟨⟨ε₀, hε₀, fun n {ε} hε hlt ↦ ⟨?_, hub_joint n hε⟩⟩,
    ⟨ε₀, hε₀, fun n {ε} hε hlt ↦ ⟨h0_lb n hε hlt,
      (hub_joint n hε).trans
        (mul_le_mul_of_nonneg_left (hanti (by positivity)) (Nat.cast_nonneg n))⟩⟩⟩
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hanti (by positivity)) (Nat.cast_nonneg n))
    (by norm_num)).trans (h0_lb n hε hlt)

/-- **Proposition 6 (`Prop_direct_sum_expec`, general stochastic `C = D`)** (`Results.tex:50–60`):
for any finite-`Θ` classical distributional problem `P_D` with `[P_D, 0] ≠ ∅`, there exists
`ε₀ > 0` such that for all `n : ℕ` and `0 < ε < ε₀`,
`(1 / 2) · n · D̄([P_D, ε / n]) ≤ D̄([P_D^n, ε]) ≤ n · D̄([P_D, ε / n])`. -/
theorem prop_direct_sum_expec_d {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * P.exp (ε / n)) ≤ P.expJoint n ε ∧
        P.expJoint n ε ≤ (n : ℝ) * P.exp (ε / n) :=
  (expec_div_bounds_of_conti_0 P.exp_nonneg (lem_conti_0_cd P hfeas0)
    (fun h ↦ P.exp_anti h hfeas0) (fun n {_} hε ↦ mul_exp_le_expJoint_d P n hε)
    (fun n {_} hε ↦ expJoint_le_mul_exp_div_d P n hε)).1

/-- **Proposition 6 (`Prop_direct_sum_expec`, general stochastic `C = R`)** (`Results.tex:61–66`):
for any finite nonempty-`Θ` classical randomized problem `P_R` with `[P_R, 0] ≠ ∅`, there exists
`ε₀ > 0` such that for all `n : ℕ` and `0 < ε < ε₀`,
`(1 / 2) · n · R̄([P_R, ε / n]) ≤ R̄([P_R^n, ε]) ≤ n · R̄([P_R, ε / n])`. -/
theorem prop_direct_sum_expec_r {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Finite Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * P.exp (ε / n)) ≤ P.expJoint n ε ∧
        P.expJoint n ε ≤ (n : ℝ) * P.exp (ε / n) :=
  (expec_div_bounds_of_conti_0 P.exp_nonneg (lem_conti_0_cr P hfeas0)
    (fun h ↦ P.exp_anti h hfeas0) (fun n {_} hε ↦ mul_exp_le_expJoint_r P n hε)
    (fun n {_} hε ↦ expJoint_le_mul_exp_div_r P n hε)).1

/-- **Proposition 6 (`Prop_direct_sum_expec`, quantum `C = QD`)** (`Results.tex:53–60`):
for any finite-`Θ` classical-output quantum distributional problem `P_{QD}` with `[P_{QD}, 0] ≠ ∅`,
there exists `ε₀ > 0` such that for all `n : ℕ` and `0 < ε < ε₀`,
`(1 / 2) · n · QD̄([P_{QD}, ε / n]) ≤ QD̄([P_{QD}^n, ε]) ≤ n · QD̄([P_{QD}, ε / n])`. -/
theorem prop_direct_sum_expec_qd {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Subsingleton HOut] [Nonempty HOut] [NeZero d]
    (P : QDistProblem Θ QIn QOut HOut d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * P.exp (ε / n)) ≤ P.expJoint n ε ∧
        P.expJoint n ε ≤ (n : ℝ) * P.exp (ε / n) :=
  (expec_div_bounds_of_conti_0 P.exp_nonneg (lem_conti_0_qd P hfeas0)
    (fun h ↦ P.exp_anti h hfeas0) (fun n {_} hε ↦ mul_exp_le_expJoint_qd P n hε)
    (fun n {_} hε ↦ expJoint_le_mul_exp_div_qd P n hε)).1

/-- **Proposition 6 (`Prop_direct_sum_expec`, quantum `C = QR`)** (`Results.tex:61–66`):
for any nonempty finite-`Θ` classical-output quantum randomized problem `P_{QR}` with
`[P_{QR}, 0] ≠ ∅`, there exists `ε₀ > 0` such that for all `n : ℕ` and `0 < ε < ε₀`,
`(1 / 2) · n · QR̄([P_{QR}, ε / n]) ≤ QR̄([P_{QR}^n, ε]) ≤ n · QR̄([P_{QR}, ε / n])`. -/
theorem prop_direct_sum_expec_qr {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Finite Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Subsingleton HOut] [Nonempty HOut] [NeZero d]
    (P : QRandProblem Θ QIn QOut HOut d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * P.exp (ε / n)) ≤ P.expJoint n ε ∧
        P.expJoint n ε ≤ (n : ℝ) * P.exp (ε / n) :=
  (expec_div_bounds_of_conti_0 P.exp_nonneg (lem_conti_0_qr P hfeas0)
    (fun h ↦ P.exp_anti h hfeas0) (fun n {_} hε ↦ mul_exp_le_expJoint_qr P n hε)
    (fun n {_} hε ↦ expJoint_le_mul_exp_div_qr P n hε)).1

/-! ### Part 5: Theorem 3 (`Results.tex:127–144`, `Introduction.tex:193–200`,
  `Thm_direct_sum_expec_0`) -/

/-- **Theorem 3(i) (`Thm_direct_sum_expec_0`, deterministic `C = D`)** (`Results.tex:130–136`):
for any finite-`Θ` classical distributional problem `P_D` with deterministic oracle, non-trivial
distribution `μ`, and `[P_D, 0] ≠ ∅`, for all `n : ℕ` and `0 < ε < min(99 / 100, μ_min ^ 2)`,
`(1 - √ε) · n · D̄([P_D, 0]) ≤ D̄([P_D^n, ε]) ≤ n · D̄([P_D, 0])` (with `1 - √ε ≥ 1 / 2`). -/
theorem thm_direct_sum_expec_0_d_deterministic {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hdet : P.oracle.IsDeterministic)
    (hnontriv : IsNontrivialDist P.dist) (hfeas0 : (P.feasible 0).Nonempty)
    (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < min (99 / 100) (minSupportProb P.dist ^ 2)) :
    (1 - Real.sqrt ε) * ((n : ℝ) * P.exp 0) ≤ P.expJoint n ε ∧
      (1 / 2 : ℝ) * ((n : ℝ) * P.exp 0) ≤ P.expJoint n ε ∧
      P.expJoint n ε ≤ (n : ℝ) * P.exp 0 := by
  have hmin_pos := minSupportProb_pos P.dist
  have hmin_half := minSupportProb_le_half_of_isNontrivial hnontriv
  have hsqrt_min : Real.sqrt ε < minSupportProb P.dist :=
    (Real.sqrt_lt' hmin_pos).mpr (lt_of_lt_of_le hε_lt (min_le_right _ _))
  have hsqrt_half : Real.sqrt ε < 1 / 2 := lt_of_lt_of_le hsqrt_min hmin_half
  have hcd := lem_conti_0_cd_deterministic P hdet le_rfl hε0 hsqrt_min (by simpa using hfeas0)
  simp only [zero_div] at hcd
  have h1 : (1 - Real.sqrt ε) * P.exp 0 ≤ P.exp ε := by linarith
  have hlb1 : (1 - Real.sqrt ε) * ((n : ℝ) * P.exp 0) ≤ P.expJoint n ε := by
    calc (1 - Real.sqrt ε) * ((n : ℝ) * P.exp 0)
        = (n : ℝ) * ((1 - Real.sqrt ε) * P.exp 0) := by ring
      _ ≤ (n : ℝ) * P.exp ε := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      _ ≤ P.expJoint n ε := mul_exp_le_expJoint_d P n hε0
  have hlb2 : (1 / 2 : ℝ) * ((n : ℝ) * P.exp 0) ≤ P.expJoint n ε :=
    (mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (Nat.cast_nonneg n) (P.exp_nonneg 0))).trans hlb1
  have hub : P.expJoint n ε ≤ (n : ℝ) * P.exp 0 :=
    (expJoint_le_mul_exp_div_d P n hε0).trans
      (mul_le_mul_of_nonneg_left (P.exp_anti (by positivity) hfeas0) (Nat.cast_nonneg n))
  exact ⟨hlb1, hlb2, hub⟩

/-- **Theorem 3(ii) (`Thm_direct_sum_expec_0`, deterministic `C = R`)** (`Results.tex:138–143`):
for any nonempty finite-`Θ` classical randomized problem `P_R` with deterministic oracle and
`[P_R, 0] ≠ ∅`, for all `n : ℕ` and `0 < ε < 1 / (128 |Θ| ^ 2)`,
`(1 / 2) · n · R̄([P_R, 0]) ≤ R̄([P_R^n, ε]) ≤ n · R̄([P_R, 0])`. -/
theorem thm_direct_sum_expec_0_r_deterministic {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hdet : P.oracle.IsDeterministic)
    (hfeas0 : (P.feasible 0).Nonempty)
    (n : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < 1 / (128 * (Fintype.card Θ : ℝ) ^ 2)) :
    (1 / 2 : ℝ) * ((n : ℝ) * P.exp 0) ≤ P.expJoint n ε ∧
      P.expJoint n ε ≤ (n : ℝ) * P.exp 0 := by
  have hcard_pos : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  have hε_cr : ε < ((1 / 2 : ℝ) / (4 * (Fintype.card Θ : ℝ))) ^ 2 := by
    have hsq : ((1 / 2 : ℝ) / (4 * (Fintype.card Θ : ℝ))) ^ 2 =
        1 / (64 * (Fintype.card Θ : ℝ) ^ 2) := by ring
    rw [hsq]
    refine hε_lt.trans ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hcard_pos]
  have hcr := lem_conti_0_cr_deterministic P hdet hfeas0 (δ := 1 / 2)
    (by norm_num) (by norm_num) hε0 hε_cr
  refine ⟨?_, (expJoint_le_mul_exp_div_r P n hε0).trans
    (mul_le_mul_of_nonneg_left (P.exp_anti (by positivity) hfeas0) (Nat.cast_nonneg n))⟩
  calc (1 / 2 : ℝ) * ((n : ℝ) * P.exp 0)
      = (n : ℝ) * ((1 - 1 / 2 : ℝ) * P.exp 0) := by ring
    _ ≤ (n : ℝ) * P.exp ε := mul_le_mul_of_nonneg_left hcr (Nat.cast_nonneg n)
    _ ≤ P.expJoint n ε := mul_exp_le_expJoint_r P n hε0

/-- **Theorem 3 (`Thm_direct_sum_expec_0`, general stochastic `C = D`)**
(`Introduction.tex:193–200`, `Results.tex:127–136`): for any finite-`Θ` classical distributional
problem `P_D` with `[P_D, 0] ≠ ∅`, there exists `ε₀ > 0` such that for all `n : ℕ` and
`0 < ε < ε₀`, `(1 / 2) · n · D̄([P_D, 0]) ≤ D̄([P_D^n, ε]) ≤ n · D̄([P_D, 0])`. -/
theorem thm_direct_sum_expec_0_d {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * P.exp 0) ≤ P.expJoint n ε ∧
        P.expJoint n ε ≤ (n : ℝ) * P.exp 0 :=
  (expec_div_bounds_of_conti_0 P.exp_nonneg (lem_conti_0_cd P hfeas0)
    (fun h ↦ P.exp_anti h hfeas0) (fun n {_} hε ↦ mul_exp_le_expJoint_d P n hε)
    (fun n {_} hε ↦ expJoint_le_mul_exp_div_d P n hε)).2

/-- **Theorem 3 (`Thm_direct_sum_expec_0`, general stochastic `C = R`)**
(`Introduction.tex:193–200`, `Results.tex:138–143`): for any nonempty finite-`Θ` classical
randomized problem `P_R` with `[P_R, 0] ≠ ∅`, there exists `ε₀ > 0` such that for all `n : ℕ` and
`0 < ε < ε₀`, `(1 / 2) · n · R̄([P_R, 0]) ≤ R̄([P_R^n, ε]) ≤ n · R̄([P_R, 0])`. -/
theorem thm_direct_sum_expec_0_r {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Finite Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * P.exp 0) ≤ P.expJoint n ε ∧
        P.expJoint n ε ≤ (n : ℝ) * P.exp 0 :=
  (expec_div_bounds_of_conti_0 P.exp_nonneg (lem_conti_0_cr P hfeas0)
    (fun h ↦ P.exp_anti h hfeas0) (fun n {_} hε ↦ mul_exp_le_expJoint_r P n hε)
    (fun n {_} hε ↦ expJoint_le_mul_exp_div_r P n hε)).2

/-- **Theorem 3 (`Thm_direct_sum_expec_0`, quantum `C = QD`)**
(`Introduction.tex:193–200`, `Results.tex:130–136`): for any finite-`Θ` classical-output quantum
distributional problem `P_{QD}` with `[P_{QD}, 0] ≠ ∅`, there exists `ε₀ > 0` such that for all
`n : ℕ` and `0 < ε < ε₀`, `(1 / 2) · n · QD̄([P_{QD}, 0]) ≤ QD̄([P_{QD}^n, ε]) ≤
  n · QD̄([P_{QD}, 0])`. -/
theorem thm_direct_sum_expec_0_qd {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Subsingleton HOut] [Nonempty HOut] [NeZero d]
    (P : QDistProblem Θ QIn QOut HOut d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * P.exp 0) ≤ P.expJoint n ε ∧
        P.expJoint n ε ≤ (n : ℝ) * P.exp 0 :=
  (expec_div_bounds_of_conti_0 P.exp_nonneg (lem_conti_0_qd P hfeas0)
    (fun h ↦ P.exp_anti h hfeas0) (fun n {_} hε ↦ mul_exp_le_expJoint_qd P n hε)
    (fun n {_} hε ↦ expJoint_le_mul_exp_div_qd P n hε)).2

/-- **Theorem 3 (`Thm_direct_sum_expec_0`, quantum `C = QR`)**
(`Introduction.tex:193–200`, `Results.tex:138–143`): for any nonempty finite-`Θ` classical-output
quantum randomized problem `P_{QR}` with `[P_{QR}, 0] ≠ ∅`, there exists `ε₀ > 0` such that for all
`n : ℕ` and `0 < ε < ε₀`,
`(1 / 2) · n · QR̄([P_{QR}, 0]) ≤ QR̄([P_{QR}^n, ε]) ≤ n · QR̄([P_{QR}, 0])`. -/
theorem thm_direct_sum_expec_0_qr {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Finite Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Subsingleton HOut] [Nonempty HOut] [NeZero d]
    (P : QRandProblem Θ QIn QOut HOut d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * P.exp 0) ≤ P.expJoint n ε ∧
        P.expJoint n ε ≤ (n : ℝ) * P.exp 0 :=
  (expec_div_bounds_of_conti_0 P.exp_nonneg (lem_conti_0_qr P hfeas0)
    (fun h ↦ P.exp_anti h hfeas0) (fun n {_} hε ↦ mul_exp_le_expJoint_qr P n hε)
    (fun n {_} hε ↦ expJoint_le_mul_exp_div_qr P n hε)).2

/-! ### Part 6: Corollary `Cor_direct_sum_worst` (`Results.tex:150–160`) -/

/-- **Universal Markov Upper Bound in `Cor_direct_sum_worst` (`C = D`)** (`Results.tex:155, 165`):
for every classical distributional problem `P_D` and every `n : ℕ`,
`D([P_D^n, 1 / 100]) ≤ 200 · D̄([P_D^n, 1 / 200]) ≤ 200 · n · D̄([P_D, 1 / (200 n)])`. -/
theorem cor_direct_sum_worst_upper_d {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (n : ℕ) :
    (P.worstJoint n (1 / 100) : ℝ) ≤ 200 * P.expJoint n (1 / 200) ∧
      (P.worstJoint n (1 / 100) : ℝ) ≤ 200 * ((n : ℝ) * P.exp ((1 / 200 : ℝ) / n)) := by
  have hmarkov_ub : (P.worstJoint n (1 / 100) : ℝ) ≤ 200 * P.expJoint n (1 / 200) := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have : Nonempty (P.feasibleJoint n (1 / 200)) :=
      (P.feasibleJoint_nonempty_pos n (by norm_num)).to_subtype
    obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt
      (lt_add_of_pos_right (P.expJoint n (1 / 200)) (div_pos hη (by norm_num : (0 : ℝ) < 200)))
    have hexp_nn : 0 ≤ P.expJoint n (1 / 200) :=
      Real.iInf_nonneg fun σ ↦ σ.1.expectedCost_nonneg _ _
    let B : ℕ := Nat.floor (200 * P.expJoint n (1 / 200) + η)
    have hB_le : (B : ℝ) ≤ 200 * P.expJoint n (1 / 200) + η := Nat.floor_le (by positivity)
    have hB_gt : 200 * P.expJoint n (1 / 200) + η < (B : ℝ) + 1 :=
      Nat.lt_floor_add_one (200 * P.expJoint n (1 / 200) + η)
    have hFj : MeasurableSet
        {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
          p.2 ∈ jointTarget P.target n p.1} := by
      have heq : {p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) |
          p.2 ∈ jointTarget P.target n p.1} =
          ⋂ i : Fin n,
            ((fun p : (Fin n → Θ) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦ (p.1 i, p.2 i)) ⁻¹'
              {q | q.2 ∈ P.target q.1}) := by
        ext; simp [mem_jointTarget_iff]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ P.measurableSet_target.preimage
        (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    let π' := π.truncate 0 B
    have hπ'_feas : π' ∈ P.feasibleJoint n (1 / 100) := by
      change π'.distErrorProb (P.oracle.prod n) (jointTarget P.target n) (iidProb n P.dist) ≤
        1 / 100
      have htr := π.distErrorProb_truncate_le (P.oracle.prod n) hFj (iidProb n P.dist) 0 B
      have htail : ∫ θ, (∫ r, (π.tree r).tailProb (P.oracle.prod n) θ B ∂(π.law : Measure π.Seed))
          ∂(iidProb n P.dist : Measure _) ≤ 1 / 200 := by
        refine (π.integral_tailProb_le_expectedCost_div (P.oracle.prod n) (iidProb n P.dist) B
          |>.trans ?_)
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc π'.distErrorProb (P.oracle.prod n) (jointTarget P.target n) (iidProb n P.dist)
          ≤ π.distErrorProb (P.oracle.prod n) (jointTarget P.target n) (iidProb n P.dist) +
              1 / 200 := htr.trans (add_le_add le_rfl htail)
        _ ≤ 1 / 200 + 1 / 200 := add_le_add hπ le_rfl
        _ = 1 / 100 := by norm_num
    have : Nonempty (P.feasibleJoint n (1 / 100)) := ⟨⟨π', hπ'_feas⟩⟩
    have hwc : P.worstJoint n (1 / 100) ≤ B :=
      (Nat.sInf_le (Set.mem_range_self (⟨π', hπ'_feas⟩ : P.feasibleJoint n (1 / 100)))).trans
        (ClassicalAlg.worstCost_truncate_le π 0 B)
    exact (Nat.cast_le.mpr hwc).trans hB_le
  exact ⟨hmarkov_ub, hmarkov_ub.trans
    (mul_le_mul_of_nonneg_left (expJoint_le_mul_exp_div_d P n (by norm_num)) (by norm_num))⟩

/-- **Universal Markov Upper Bound in `Cor_direct_sum_worst` (`C = QD`)** (`Results.tex:155, 165`):
for every quantum distributional problem `P_{QD}` and every `n : ℕ`,
`QD([P_{QD}^n, 1 / 100]) ≤ 200 · QD̄([P_{QD}^n, 1 / 200]) ≤
  200 · n · QD̄([P_{QD}, 1 / (200 n)])`. -/
theorem cor_direct_sum_worst_upper_qd {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Nonempty HOut] [NeZero d]
    (P : QDistProblem Θ QIn QOut HOut d) (n : ℕ) :
    (P.worstJoint n (1 / 100) : ℝ) ≤ 200 * P.expJoint n (1 / 200) ∧
      (P.worstJoint n (1 / 100) : ℝ) ≤ 200 * ((n : ℝ) * P.exp ((1 / 200 : ℝ) / n)) := by
  have hmarkov_ub : (P.worstJoint n (1 / 100) : ℝ) ≤ 200 * P.expJoint n (1 / 200) := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have : Nonempty (P.feasibleJoint n (1 / 200)) :=
      (P.feasibleJoint_nonempty_pos n (by norm_num)).to_subtype
    obtain ⟨⟨π, hπ⟩, hlt⟩ := exists_lt_of_ciInf_lt
      (lt_add_of_pos_right (P.expJoint n (1 / 200)) (div_pos hη (by norm_num : (0 : ℝ) < 200)))
    have hexp_nn : 0 ≤ P.expJoint n (1 / 200) :=
      Real.iInf_nonneg fun σ ↦ σ.1.expectedCost_nonneg _ _
    let B : ℕ := Nat.floor (200 * P.expJoint n (1 / 200) + η)
    have hB_le : (B : ℝ) ≤ 200 * P.expJoint n (1 / 200) + η := Nat.floor_le (by positivity)
    have hB_gt : 200 * P.expJoint n (1 / 200) + η < (B : ℝ) + 1 :=
      Nat.lt_floor_add_one (200 * P.expJoint n (1 / 200) + η)
    let σ₀ : DensityState (Fin n → HOut) := DensityState.basis fun _ ↦ Classical.arbitrary HOut
    let π' := π.truncate σ₀ 0 B
    have hFj := QuantumAlg.measurableSet_qJointTarget P.measurableSet_target n
    have hπ'_feas : π' ∈ P.feasibleJoint n (1 / 100) := by
      change π'.distErrorProb (fun j ↦ P.oracle.onCoord j) (qJointTarget P.target n)
        (iidProb n P.dist) ≤ 1 / 100
      have htr := π.distErrorProb_truncate_le (fun j ↦ P.oracle.onCoord j) hFj
        (iidProb n P.dist) σ₀ 0 B
      have htail : ∫ θ : Fin n → Θ, (∫ r, (π.tree r).tailProb (fun j ↦ P.oracle.chan (θ j))
          initAncilla B ∂(π.law : Measure π.Seed)) ∂(iidProb n P.dist : Measure (Fin n → Θ)) ≤
          1 / 200 := by
        refine (π.integral_tailProb_le_expectedCost_div (fun j ↦ P.oracle.onCoord j)
          (iidProb n P.dist) B).trans ?_
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc π'.distErrorProb (fun j ↦ P.oracle.onCoord j) (qJointTarget P.target n)
            (iidProb n P.dist)
          ≤ π.distErrorProb (fun j ↦ P.oracle.onCoord j) (qJointTarget P.target n)
              (iidProb n P.dist) + 1 / 200 := htr.trans (add_le_add le_rfl htail)
        _ ≤ 1 / 200 + 1 / 200 := add_le_add hπ le_rfl
        _ = 1 / 100 := by norm_num
    have : Nonempty (P.feasibleJoint n (1 / 100)) := ⟨⟨π', hπ'_feas⟩⟩
    have hwc : P.worstJoint n (1 / 100) ≤ B :=
      (Nat.sInf_le (Set.mem_range_self (⟨π', hπ'_feas⟩ : P.feasibleJoint n (1 / 100)))).trans
        (QuantumAlg.worstCost_truncate_le π σ₀ 0 B)
    exact (Nat.cast_le.mpr hwc).trans hB_le
  exact ⟨hmarkov_ub, hmarkov_ub.trans
    (mul_le_mul_of_nonneg_left (expJoint_le_mul_exp_div_qd P n (by norm_num)) (by norm_num))⟩

/-- **Corollary 3 (`Cor_direct_sum_worst`, unconditional classical `C = D`)**
(`Results.tex:150–160`): for *every* finite-`Θ` classical distributional problem `P_D` (including
arbitrary stochastic classical oracles) with `μ_min > 1 / 10` and `[P_D, 0] ≠ ∅`, both equations of
Corollary 3 hold unconditionally for all `n : ℕ` with explicit universal constants `9 / 80` and
`200` (whereas the quantum `C =
  QD` counterpart is refuted by `not_cor_direct_sum_worst_zero_qd`). -/
theorem cor_direct_sum_worst_d {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hmin : 1 / 10 < minSupportProb P.dist)
    (hfeas0 : (P.feasible 0).Nonempty) (n : ℕ) :
    ((9 / 80 : ℝ) * ((n : ℝ) * P.exp ((1 / 200 : ℝ) / n)) ≤ (P.worstJoint n (1 / 100) : ℝ) ∧
      (P.worstJoint n (1 / 100) : ℝ) ≤ 200 * ((n : ℝ) * P.exp ((1 / 200 : ℝ) / n))) ∧
    ((9 / 80 : ℝ) * ((n : ℝ) * P.exp 0) ≤ (P.worstJoint n (1 / 100) : ℝ) ∧
      (P.worstJoint n (1 / 100) : ℝ) ≤ 200 * ((n : ℝ) * P.exp 0)) := by
  obtain ⟨_, hub_div⟩ := cor_direct_sum_worst_upper_d P n
  have hub0 : (P.worstJoint n (1 / 100) : ℝ) ≤ 200 * ((n : ℝ) * P.exp 0) :=
    hub_div.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (P.exp_anti (by positivity) hfeas0) (Nat.cast_nonneg n))
      (by norm_num))
  -- Support cardinality `|supp μ| ≤ 9`, hence `P.exp 0 ≤ P.worst 0 ≤ 8`.
  have hsupp_le9 : (probSupport P.dist).card ≤ 9 := by
    have hsum_supp : ∑ θ ∈ probSupport P.dist, (P.dist : Measure Θ).real {θ} = 1 := by
      rw [← sum_measureReal_singleton P.dist]
      refine Finset.sum_subset (Finset.subset_univ _) fun θ _ hnot ↦ ?_
      simp only [mem_probSupport_iff, not_lt] at hnot
      exact le_antisymm hnot measureReal_nonneg
    have hmul : ((probSupport P.dist).card : ℝ) * minSupportProb P.dist ≤ 1 := by
      rw [← hsum_supp, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun θ hθ ↦ minSupportProb_le P.dist (mem_filter.mp hθ).2
    have hlt10 : ((probSupport P.dist).card : ℝ) < 10 := by
      by_contra hge
      push Not at hge
      nlinarith
    have hlt_nat : (probSupport P.dist).card < 10 := by exact_mod_cast hlt10
    omega
  have hexp0_le8 : P.exp 0 ≤ 8 := by
    have hw_le8 : P.worst 0 ≤ 8 :=
      (worst_zero_le_card_support_sub_one P hfeas0).trans (by omega)
    have : Nonempty (P.feasible 0) := hfeas0.to_subtype
    obtain ⟨π₀, hπ₀⟩ := Nat.sInf_mem
      (Set.range_nonempty fun σ : P.feasible 0 ↦ σ.1.worstCost)
    have hexp_le_w : P.exp 0 ≤ (P.worst 0 : ℝ) := by
      change P.exp 0 ≤ ((sInf (Set.range fun σ : P.feasible 0 ↦ σ.1.worstCost) : ℕ) : ℝ)
      rw [← hπ₀]
      exact (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩ π₀).trans
        (π₀.1.expectedCost_le_worstCost _ _)
    exact hexp_le_w.trans (by exact_mod_cast hw_le8)
  have hlb0 : (9 / 80 : ℝ) * ((n : ℝ) * P.exp 0) ≤ (P.worstJoint n (1 / 100) : ℝ) := by
    rcases eq_or_lt_of_le (P.exp_nonneg 0) with h0 | hp0
    · rw [← h0, mul_zero, mul_zero]; exact Nat.cast_nonneg _
    · have h1 := one_sub_div_minSupportProb_le_exp P hp0 (P.feasible_pos (1 / 100) (by norm_num))
      have hdiv_lt : (1 / 100 : ℝ) / minSupportProb P.dist < 1 / 10 := by
        rw [div_lt_div_iff₀ (minSupportProb_pos P.dist) (by norm_num)]
        linarith
      have hexp100 : (9 / 80 : ℝ) * P.exp 0 ≤ P.exp (1 / 100) := by linarith
      calc (9 / 80 : ℝ) * ((n : ℝ) * P.exp 0)
          = (n : ℝ) * ((9 / 80 : ℝ) * P.exp 0) := by ring
        _ ≤ (n : ℝ) * P.exp (1 / 100) := mul_le_mul_of_nonneg_left hexp100 (Nat.cast_nonneg n)
        _ ≤ P.expJoint n (1 / 100) := mul_exp_le_expJoint_d P n (by norm_num)
        _ ≤ (P.worstJoint n (1 / 100) : ℝ) :=
            P.expJoint_le_worstJoint n (P.feasibleJoint_nonempty_pos n (by norm_num))
  have hlb_div :
      (9 / 80 : ℝ) * ((n : ℝ) * P.exp ((1 / 200 : ℝ) / n)) ≤ (P.worstJoint n (1 / 100) : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (P.exp_anti (by positivity) hfeas0) (Nat.cast_nonneg n))
      (by norm_num)).trans hlb0
  exact ⟨⟨hlb_div, hub_div⟩, ⟨hlb0, hub0⟩⟩

/-- **Corollary 3 (`Cor_direct_sum_worst`, deterministic `C = D` with `9 / 10` constant)**
(`Results.tex:150–169`): when `P.oracle.IsDeterministic` and `μ_min > 1 / 10`, the lower-bound
constant sharpens to `9 / 10` (and Eq. 1 requires neither `[P_D, 0] ≠ ∅` nor `IsNontrivialDist`). -/
theorem cor_direct_sum_worst_d_deterministic {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hdet : P.oracle.IsDeterministic)
    (hmin : 1 / 10 < minSupportProb P.dist) (n : ℕ) :
    ((9 / 10 : ℝ) * ((n : ℝ) * P.exp ((1 / 200 : ℝ) / n)) ≤ (P.worstJoint n (1 / 100) : ℝ) ∧
      (P.worstJoint n (1 / 100) : ℝ) ≤ 200 * ((n : ℝ) * P.exp ((1 / 200 : ℝ) / n))) ∧
    ((P.feasible 0).Nonempty →
      (9 / 10 : ℝ) * ((n : ℝ) * P.exp 0) ≤ (P.worstJoint n (1 / 100) : ℝ) ∧
        (P.worstJoint n (1 / 100) : ℝ) ≤ 200 * ((n : ℝ) * P.exp 0)) := by
  obtain ⟨_, hub_div⟩ := cor_direct_sum_worst_upper_d P n
  have hsqrt100 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_lt : Real.sqrt (1 / 100 : ℝ) < minSupportProb P.dist := hsqrt100 ▸ hmin
  refine ⟨⟨?_, hub_div⟩, fun hfeas0 ↦ ⟨?_, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      let α : ℝ := (1 / 2000 : ℝ) / (n : ℝ)
      have hα_pos : 0 < α := by dsimp only [α]; positivity
      have hα_div : α / Real.sqrt (1 / 100 : ℝ) = (1 / 200 : ℝ) / (n : ℝ) := by
        dsimp only [α]; rw [hsqrt100]; ring
      have hα_le : α ≤ (1 / 200 : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hn_pos.le
      have hcd := lem_conti_0_cd_deterministic P hdet hα_pos.le (by norm_num) hsqrt_lt
        (by rw [hα_div]; exact P.feasible_pos _ (by positivity))
      rw [hα_div, hsqrt100] at hcd
      have hanti : P.exp ((1 / 200 : ℝ) / n) ≤ P.exp α :=
        P.exp_anti hα_le (P.feasible_pos α hα_pos)
      have h910 : (9 / 10 : ℝ) * P.exp ((1 / 200 : ℝ) / n) ≤ P.exp (1 / 100) := by linarith
      calc (9 / 10 : ℝ) * ((n : ℝ) * P.exp ((1 / 200 : ℝ) / n))
          = (n : ℝ) * ((9 / 10 : ℝ) * P.exp ((1 / 200 : ℝ) / n)) := by ring
        _ ≤ (n : ℝ) * P.exp (1 / 100) := mul_le_mul_of_nonneg_left h910 hn_pos.le
        _ ≤ P.expJoint n (1 / 100) := mul_exp_le_expJoint_d P n (by norm_num)
        _ ≤ (P.worstJoint n (1 / 100) : ℝ) :=
            P.expJoint_le_worstJoint n (P.feasibleJoint_nonempty_pos n (by norm_num))
  · have hcd := lem_conti_0_cd_deterministic P hdet le_rfl (by norm_num) hsqrt_lt
      (by simpa using hfeas0)
    simp only [zero_div, hsqrt100] at hcd
    have h910 : (9 / 10 : ℝ) * P.exp 0 ≤ P.exp (1 / 100) := by linarith
    calc (9 / 10 : ℝ) * ((n : ℝ) * P.exp 0)
        = (n : ℝ) * ((9 / 10 : ℝ) * P.exp 0) := by ring
      _ ≤ (n : ℝ) * P.exp (1 / 100) := mul_le_mul_of_nonneg_left h910 (Nat.cast_nonneg n)
      _ ≤ P.expJoint n (1 / 100) := mul_exp_le_expJoint_d P n (by norm_num)
      _ ≤ (P.worstJoint n (1 / 100) : ℝ) :=
          P.expJoint_le_worstJoint n (P.feasibleJoint_nonempty_pos n (by norm_num))
  · exact hub_div.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (P.exp_anti (by positivity) hfeas0) (Nat.cast_nonneg n))
      (by norm_num))

/-! ### Part 7: Theorem 2 (`Results.tex:173–182`, `Introduction.tex:160–169`,
  `Thm_unified_amortized_Theta`) -/

/-- **Theorem 2 (`Thm_unified_amortized_Theta`, deterministic `C = D`)** (`Results.tex:173–182`):
for any finite-`Θ` classical distributional problem `P_D` with deterministic oracle and
`[P_D, 0] ≠ ∅`, and any `0 < ε < μ_min ^ 2`, `1 - √ε > 0`,
`(1 - √ε) · D̄([P_D, 0]) ≤ D([P_D^n, ε]) / n` for all `n ≥ 1`, and
`D([P_D^n, ε]) / n ≤ D̄([P_D, 0]) + o(1)`. -/
theorem thm_unified_amortized_Theta_d_deterministic {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hdet : P.oracle.IsDeterministic)
    (hfeas0 : (P.feasible 0).Nonempty) {ε : ℝ}
    (hε0 : 0 < ε) (hε_lt : ε < minSupportProb P.dist ^ 2) :
    0 < 1 - Real.sqrt ε ∧
      (∀ n : ℕ, 1 ≤ n → (1 - Real.sqrt ε) * P.exp 0 ≤ (P.worstJoint n ε : ℝ) / n) ∧
      (∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n → (P.worstJoint n ε : ℝ) / n ≤ P.exp 0 + err n) := by
  have hsqrt_min : Real.sqrt ε < minSupportProb P.dist :=
    (Real.sqrt_lt' (minSupportProb_pos P.dist)).mpr hε_lt
  have hpos_coef : 0 < 1 - Real.sqrt ε := by
    linarith [minSupportProb_le_one P.dist]
  have hcd := lem_conti_0_cd_deterministic P hdet le_rfl hε0 hsqrt_min (by simpa using hfeas0)
  simp only [zero_div] at hcd
  have h1 : (1 - Real.sqrt ε) * P.exp 0 ≤ P.exp ε := by linarith
  obtain ⟨πs, err, hπs_feas, hπs_cost, herr_lim⟩ := lem_algo_cd_zero P hfeas0 hε0
  refine ⟨hpos_coef, fun n hn ↦ ?_, err, herr_lim, fun n hn ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left h1 hn_pos.le).trans
      ((mul_exp_le_expJoint_d P n hε0).trans
        (P.expJoint_le_worstJoint n (P.feasibleJoint_nonempty_pos n hε0)))
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : Nonempty (P.feasibleJoint n ε) := ⟨⟨πs n, hπs_feas n⟩⟩
    have hwc : P.worstJoint n ε ≤ (πs n).worstCost :=
      Nat.sInf_le (Set.mem_range_self (⟨πs n, hπs_feas n⟩ : P.feasibleJoint n ε))
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hwc) hn_pos.le).trans (hπs_cost n hn)

/-- **Theorem 2 (`Thm_unified_amortized_Theta`, deterministic `C = R`)** (`Results.tex:173–182`):
for any nonempty finite-`Θ` classical randomized problem `P_R` with deterministic oracle and
`[P_R, 0] ≠ ∅`, and any `0 < ε < 1 / (128 |Θ| ^ 2)`,
`(1 / 2) · R̄([P_R, 0]) ≤ R([P_R^n, ε]) / n ≤ R̄([P_R, 0]) + o(1)`. -/
theorem thm_unified_amortized_Theta_r_deterministic {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Fintype Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hdet : P.oracle.IsDeterministic)
    (hfeas0 : (P.feasible 0).Nonempty) {ε : ℝ}
    (hε0 : 0 < ε) (hε_lt : ε < 1 / (128 * (Fintype.card Θ : ℝ) ^ 2)) :
    (∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * P.exp 0 ≤ (P.worstJoint n ε : ℝ) / n) ∧
      (∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n → (P.worstJoint n ε : ℝ) / n ≤ P.exp 0 + err n) := by
  obtain ⟨πs, err, hπs_feas, hπs_cost, herr_lim⟩ := lem_algo_cr_zero P hfeas0 hε0
  refine ⟨fun n hn ↦ ?_, err, herr_lim, fun n hn ↦ ?_⟩
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn_pos]
    have hlb := (thm_direct_sum_expec_0_r_deterministic P hdet hfeas0 n hε0 hε_lt).1
    have h1 : (1 / 2 : ℝ) * P.exp 0 * (n : ℝ) = (1 / 2 : ℝ) * ((n : ℝ) * P.exp 0) := by ring
    exact (h1 ▸ hlb).trans (P.expJoint_le_worstJoint n (P.feasibleJoint_nonempty_pos n hε0))
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : Nonempty (P.feasibleJoint n ε) := ⟨⟨πs n, hπs_feas n⟩⟩
    have hwc : P.worstJoint n ε ≤ (πs n).worstCost :=
      Nat.sInf_le (Set.mem_range_self (⟨πs n, hπs_feas n⟩ : P.feasibleJoint n ε))
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hwc) hn_pos.le).trans (hπs_cost n hn)

private theorem amortized_theta_of_expec_0 {worstJoint : ℕ → ℝ → ℕ} {expJoint : ℕ → ℝ → ℝ}
    {exp0 ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hexp : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε < ε₀ →
      (1 / 2 : ℝ) * ((n : ℝ) * exp0) ≤ expJoint n ε ∧ expJoint n ε ≤ (n : ℝ) * exp0)
    (hle_wj : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → expJoint n ε ≤ worstJoint n ε)
    (halgo0 : ∀ {ε : ℝ}, 0 < ε → ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n → (worstJoint n ε : ℝ) / n ≤ exp0 + err n) :
    ∃ ε₀' : ℝ, 0 < ε₀' ∧ ∀ {ε : ℝ}, 0 < ε → ε < ε₀' →
      (∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * exp0 ≤ (worstJoint n ε : ℝ) / n) ∧
      (∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n → (worstJoint n ε : ℝ) / n ≤ exp0 + err n) := by
  refine ⟨ε₀, hε₀, fun {ε} hε hlt ↦ ⟨fun n hn ↦ ?_, halgo0 hε⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hn_pos]
  have h1 : (1 / 2 : ℝ) * exp0 * (n : ℝ) = (1 / 2 : ℝ) * ((n : ℝ) * exp0) := by ring
  exact (h1 ▸ (hexp n hε hlt).1).trans (hle_wj n hε)

/-- **Theorem 2 (`Thm_unified_amortized_Theta`, general stochastic `C = D`)**
(`Introduction.tex:160–169`, `Results.tex:173–182`): for any finite-`Θ` classical distributional
problem `P_D` with `[P_D, 0] ≠ ∅`, there exists `ε₀ > 0` such that for all `0 < ε < ε₀`,
`(1 / 2) · D̄([P_D, 0]) ≤ D([P_D^n, ε]) / n ≤ D̄([P_D, 0]) + o(1)`. -/
theorem thm_unified_amortized_Theta_d {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : DistProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      (∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * P.exp 0 ≤ (P.worstJoint n ε : ℝ) / n) ∧
      (∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n → (P.worstJoint n ε : ℝ) / n ≤ P.exp 0 + err n) := by
  obtain ⟨ε₀, hε₀, hexp⟩ := thm_direct_sum_expec_0_d P hfeas0
  exact amortized_theta_of_expec_0 hε₀ hexp
    (fun n {ε} hε ↦ P.expJoint_le_worstJoint n (P.feasibleJoint_nonempty_pos n hε))
    fun {ε} hε ↦ exists_err_worst_div_le (lem_algo_cd_zero P hfeas0 hε)

/-- **Theorem 2 (`Thm_unified_amortized_Theta`, general stochastic `C = R`)**
(`Introduction.tex:160–169`, `Results.tex:173–182`): for any nonempty finite-`Θ` classical
randomized problem `P_R` with `[P_R, 0] ≠ ∅`, there exists `ε₀ > 0` such that for all `0 < ε < ε₀`,
`(1 / 2) · R̄([P_R, 0]) ≤ R([P_R^n, ε]) / n ≤ R̄([P_R, 0]) + o(1)`. -/
theorem thm_unified_amortized_Theta_r {Θ X Y : Type u} {d : ℕ}
    [MetricSpace Θ] [Finite Θ] [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype X] [Fintype Y] [NeZero d]
    (P : RandProblem Θ X Y d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      (∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * P.exp 0 ≤ (P.worstJoint n ε : ℝ) / n) ∧
      (∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n → (P.worstJoint n ε : ℝ) / n ≤ P.exp 0 + err n) := by
  obtain ⟨ε₀, hε₀, hexp⟩ := thm_direct_sum_expec_0_r P hfeas0
  exact amortized_theta_of_expec_0 hε₀ hexp
    (fun n {ε} hε ↦ P.expJoint_le_worstJoint n (P.feasibleJoint_nonempty_pos n hε))
    fun {ε} hε ↦ exists_err_worst_div_le (lem_algo_cr_zero P hfeas0 hε)

/-- **Theorem 2 (`Thm_unified_amortized_Theta`, quantum `C = QD`)**
(`Introduction.tex:160–169`, `Results.tex:173–182`): for any finite-`Θ` classical-output quantum
distributional problem `P_{QD}` with `[P_{QD}, 0] ≠ ∅`, there exists `ε₀ > 0` such that for all
`0 < ε < ε₀`, `(1 / 2) · QD̄([P_{QD}, 0]) ≤ QD([P_{QD}^n, ε]) / n ≤ QD̄([P_{QD}, 0]) + o(1)`. -/
theorem thm_unified_amortized_Theta_qd {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Finite Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Subsingleton HOut] [Nonempty HOut] [NeZero d]
    (P : QDistProblem Θ QIn QOut HOut d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      (∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * P.exp 0 ≤ (P.worstJoint n ε : ℝ) / n) ∧
      (∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n → (P.worstJoint n ε : ℝ) / n ≤ P.exp 0 + err n) := by
  obtain ⟨ε₀, hε₀, hexp⟩ := thm_direct_sum_expec_0_qd P hfeas0
  exact amortized_theta_of_expec_0 hε₀ hexp
    (fun n {ε} hε ↦ P.expJoint_le_worstJoint n (P.feasibleJoint_nonempty_pos n hε))
    fun {ε} hε ↦ exists_err_worst_div_le (lem_algo_qd_zero P hfeas0 hε)

/-- **Theorem 2 (`Thm_unified_amortized_Theta`, quantum `C = QR`)**
(`Introduction.tex:160–169`, `Results.tex:173–182`): for any nonempty finite-`Θ` classical-output
quantum randomized problem `P_{QR}` with `[P_{QR}, 0] ≠ ∅`, there exists `ε₀ > 0` such that for all
`0 < ε < ε₀`, `(1 / 2) · QR̄([P_{QR}, 0]) ≤ QR([P_{QR}^n, ε]) / n ≤ QR̄([P_{QR}, 0]) + o(1)`. -/
theorem thm_unified_amortized_Theta_qr {Θ : Type u} {QIn : Type v} {QOut : Type v'} {HOut : Type z}
    {d : ℕ} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Finite Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [Fintype QIn] [DecidableEq QIn] [Fintype QOut]
    [Fintype HOut] [DecidableEq HOut] [Subsingleton HOut] [Nonempty HOut] [NeZero d]
    (P : QRandProblem Θ QIn QOut HOut d) (hfeas0 : (P.feasible 0).Nonempty) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      (∀ n : ℕ, 1 ≤ n → (1 / 2 : ℝ) * P.exp 0 ≤ (P.worstJoint n ε : ℝ) / n) ∧
      (∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n → (P.worstJoint n ε : ℝ) / n ≤ P.exp 0 + err n) := by
  obtain ⟨ε₀, hε₀, hexp⟩ := thm_direct_sum_expec_0_qr P hfeas0
  exact amortized_theta_of_expec_0 hε₀ hexp
    (fun n {ε} hε ↦ P.expJoint_le_worstJoint n (P.feasibleJoint_nonempty_pos n hε))
    fun {ε} hε ↦ exists_err_worst_div_le (lem_algo_qr_zero P hfeas0 hε)

/-! ### Part 8: Section 2.3 Intended-Domain Witnesses (`Preliminaries.tex:127–169`) -/

/-- Continuum Bernoulli bias-sampling oracle on `Θ = [0, 1]` (`Preliminaries.tex:139–147`):
returns `true` with probability `θ` and `false` with probability `1 - θ`. -/
@[expose] noncomputable def bernoulliEstimationOracle :
    ClassicalOracle (Set.Icc (0 : ℝ) 1) Unit Bool where
  prob θ _ y := if y then θ.1 else 1 - θ.1
  prob_nonneg θ _ y := by
    rcases θ with ⟨t, ht0, ht1⟩
    cases y <;> simp <;> linarith
  sum_prob _ _ := by simp
  continuous_prob _ y := by
    cases y
    · exact continuous_const.sub continuous_subtype_val
    · exact continuous_subtype_val

private noncomputable def empMeanTree (scale : ℝ) :
    ℕ → ℝ → OracleTree Unit Bool (EuclideanSpace ℝ (Fin 1))
  | 0, sumVal => .leaf ((scale * sumVal) • EuclideanSpace.single 0 (1 : ℝ))
  | r + 1, sumVal => .query () fun b ↦ empMeanTree scale r (sumVal + if b then 1 else 0)

private theorem norm_single_zero_one :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  simp

private theorem empMeanTree_chebyshev_bound {k : ℕ} (hk : 1 ≤ k)
    (θ : Set.Icc (0 : ℝ) 1) :
    ∀ (r : ℕ) (sumVal : ℝ),
      ((k : ℝ) / 4) ^ 2 *
        (empMeanTree (1 / (k : ℝ)) r sumVal).errorProb bernoulliEstimationOracle
          (fun θ' ↦ Metric.closedBall (θ'.1 • EuclideanSpace.single 0 (1 : ℝ)) (1 / 4)) θ ≤
        (sumVal + (r : ℝ) * θ.1 - (k : ℝ) * θ.1) ^ 2 + (r : ℝ) * θ.1 * (1 - θ.1)
  | 0, sumVal => by
      classical
      rw [empMeanTree, OracleTree.errorProb_leaf]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      split_ifs with hmem
      · rw [mul_zero]; exact sq_nonneg _
      · rw [mul_one]
        rw [Metric.mem_closedBall, dist_eq_norm, ← sub_smul, norm_smul, norm_single_zero_one,
          mul_one, Real.norm_eq_abs, not_le] at hmem
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hgt : (k : ℝ) / 4 < |sumVal - (k : ℝ) * θ.1| := by
          have h1 := mul_lt_mul_of_pos_left hmem hk_pos
          have h2 : (k : ℝ) * |1 / (k : ℝ) * sumVal - θ.1| = |sumVal - (k : ℝ) * θ.1| := by
            calc (k : ℝ) * |1 / (k : ℝ) * sumVal - θ.1|
                = |(k : ℝ)| * |1 / (k : ℝ) * sumVal - θ.1| := by rw [abs_of_pos hk_pos]
              _ = |(k : ℝ) * (1 / (k : ℝ) * sumVal - θ.1)| := (abs_mul _ _).symm
              _ = |sumVal - (k : ℝ) * θ.1| := by congr 1; field_simp [hk_pos.ne']
          linarith
        have hsq : ((k : ℝ) / 4) ^ 2 ≤ |sumVal - (k : ℝ) * θ.1| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hgt.le 2
        rwa [sq_abs] at hsq
  | r + 1, sumVal => by
      have ih_t := empMeanTree_chebyshev_bound hk θ r (sumVal + 1)
      have ih_f := empMeanTree_chebyshev_bound hk θ r sumVal
      have hp0 : 0 ≤ θ.1 := θ.2.1
      have hp1 : 0 ≤ 1 - θ.1 := sub_nonneg.mpr θ.2.2
      simp only [empMeanTree, OracleTree.errorProb_query, Fintype.sum_bool,
        bernoulliEstimationOracle, ↓reduceIte, Bool.false_eq_true, add_zero]
      calc ((k : ℝ) / 4) ^ 2 *
            (θ.1 * (empMeanTree (1 / (k : ℝ)) r (sumVal + 1)).errorProb bernoulliEstimationOracle
                (fun θ' ↦ Metric.closedBall (θ'.1 • EuclideanSpace.single 0 1) (1 / 4)) θ +
              (1 - θ.1) * (empMeanTree (1 / (k : ℝ)) r sumVal).errorProb bernoulliEstimationOracle
                (fun θ' ↦ Metric.closedBall (θ'.1 • EuclideanSpace.single 0 1) (1 / 4)) θ)
          = θ.1 * (((k : ℝ) / 4) ^ 2 *
              (empMeanTree (1 / (k : ℝ)) r (sumVal + 1)).errorProb bernoulliEstimationOracle
                (fun θ' ↦ Metric.closedBall (θ'.1 • EuclideanSpace.single 0 1) (1 / 4)) θ) +
            (1 - θ.1) * (((k : ℝ) / 4) ^ 2 *
              (empMeanTree (1 / (k : ℝ)) r sumVal).errorProb bernoulliEstimationOracle
                (fun θ' ↦ Metric.closedBall (θ'.1 • EuclideanSpace.single 0 1) (1 / 4)) θ) := by
              ring
        _ ≤ θ.1 * ((sumVal + 1 + (r : ℝ) * θ.1 - (k : ℝ) * θ.1) ^ 2 +
              (r : ℝ) * θ.1 * (1 - θ.1)) +
            (1 - θ.1) * ((sumVal + (r : ℝ) * θ.1 - (k : ℝ) * θ.1) ^ 2 +
              (r : ℝ) * θ.1 * (1 - θ.1)) :=
              add_le_add (mul_le_mul_of_nonneg_left ih_t hp0)
                (mul_le_mul_of_nonneg_left ih_f hp1)
        _ = (sumVal + ((r + 1 : ℕ) : ℝ) * θ.1 - (k : ℝ) * θ.1) ^ 2 +
              ((r + 1 : ℕ) : ℝ) * θ.1 * (1 - θ.1) := by push_cast; ring

/-- Continuum classical parameter estimation problem on `Θ = [0, 1]` (`Preliminaries.tex:139–147`):
estimating `θ ∈ [0, 1]` within radius `1 / 4` from Bernoulli(`θ`) samples. -/
@[expose] noncomputable def bernoulliEstimationRandProblem :
    RandProblem (Set.Icc (0 : ℝ) 1) Unit Bool 1 where
  target θ := Metric.closedBall (θ.1 • EuclideanSpace.single 0 (1 : ℝ)) (1 / 4)
  measurableSet_target := by
    have heq : {p : Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 1) |
        p.2 ∈ Metric.closedBall (p.1.1 • EuclideanSpace.single 0 (1 : ℝ)) (1 / 4)} =
        {p | dist p.2 (p.1.1 • EuclideanSpace.single 0 (1 : ℝ)) ≤ 1 / 4} := by
      ext; simp [Metric.mem_closedBall]
    rw [heq]
    exact (isClosed_le
      (continuous_snd.dist ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
      continuous_const).measurableSet
  oracle := bernoulliEstimationOracle
  feasible_pos ε hε := by
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 / ε)
    let k : ℕ := k₀ + 1
    have hk1 : 1 ≤ k := Nat.le_add_left 1 k₀
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    refine ⟨ClassicalAlg.ofTree (empMeanTree (1 / (k : ℝ)) k 0), fun θ ↦ ?_⟩
    rw [errorProbAt_ofTree]
    have hcheb := empMeanTree_chebyshev_bound hk1 θ k 0
    have hvar : θ.1 * (1 - θ.1) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ.1 - 1 / 2)]
    have hquad : (0 + (k : ℝ) * θ.1 - (k : ℝ) * θ.1) ^ 2 + (k : ℝ) * θ.1 * (1 - θ.1) ≤
        (k : ℝ) / 4 := by nlinarith
    have herr_le : (empMeanTree (1 / (k : ℝ)) k 0).errorProb bernoulliEstimationOracle
        (fun θ' ↦ Metric.closedBall (θ'.1 • EuclideanSpace.single 0 1) (1 / 4)) θ ≤
          4 / (k : ℝ) := by
      have hpos_sq : 0 < ((k : ℝ) / 4) ^ 2 := by positivity
      rw [← mul_le_mul_iff_right₀ hpos_sq]
      calc ((k : ℝ) / 4) ^ 2 * _ ≤ (k : ℝ) / 4 := hcheb.trans hquad
        _ = ((k : ℝ) / 4) ^ 2 * (4 / (k : ℝ)) := by field_simp [hk_pos.ne']
    refine herr_le.trans ?_
    have hk_gt : 4 / ε < (k : ℝ) := hk₀.trans (by dsimp only [k]; push_cast; linarith)
    exact ((div_lt_iff₀ hk_pos).mpr (by have := (div_lt_iff₀ hε).mp hk_gt; linarith)).le

/-- Continuum distributional Bernoulli parameter estimation problem under the two-endpoint prior
`(δ_0 + δ_1) / 2` on `Θ = [0, 1]` (`Preliminaries.tex:139–147`). -/
@[expose] noncomputable def bernoulliEstimationDistProblem :
    DistProblem (Set.Icc (0 : ℝ) 1) Unit Bool 1 :=
  bernoulliEstimationRandProblem.toDist
    (mixProbTwo (diracProb ⟨0, by norm_num⟩) (diracProb ⟨1, by norm_num⟩)
      (t := 1 / 2) (by norm_num) (by norm_num))

/-- Continuum quantum state parameter estimation problem on `Θ = [0, 1]`
(`Preliminaries.tex:150–158`): preparing `ρ_θ = (1 - θ)|0⟩⟨0| + θ|1⟩⟨1|` on each oracle call. -/
@[expose] noncomputable def quantumBernoulliEstimationRandProblem :
    QRandProblem (Set.Icc (0 : ℝ) 1) Unit Bool Unit 1 :=
  QRandProblem.ofClassical bernoulliEstimationRandProblem

/-- **Non-Degeneracy Witness on Uncountable Continuum `Θ = [0, 1]`**: both
`bernoulliEstimationDistProblem` and `bernoulliEstimationRandProblem` have strictly positive
expected complexity `≥ 3 / 8` at `ε = 1 / 8` and satisfy Theorem 1 (`lim_{n → ∞} C([P_C, 1/8]^n)/n
= C̄([P_C, 1/8]) ≥ 3 / 8`). -/
theorem bernoulliEstimation_nondegenerate :
    (3 / 8 : ℝ) ≤ bernoulliEstimationDistProblem.exp (1 / 8) ∧
      (3 / 8 : ℝ) ≤ bernoulliEstimationRandProblem.exp (1 / 8) ∧
      Tendsto (fun n : ℕ ↦ (bernoulliEstimationDistProblem.worstCoord n (1 / 8) : ℝ) / n)
        atTop (𝓝 (bernoulliEstimationDistProblem.exp (1 / 8))) ∧
      Tendsto (fun n : ℕ ↦ (bernoulliEstimationRandProblem.worstCoord n (1 / 8) : ℝ) / n)
        atTop (𝓝 (bernoulliEstimationRandProblem.exp (1 / 8))) := by
  let θ₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let θ₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let PD := bernoulliEstimationDistProblem
  let PR := bernoulliEstimationRandProblem
  have hd : ∀ x : Set.Icc (0 : ℝ) 1,
      (diracProb x : Measure (Set.Icc (0 : ℝ) 1)) = Measure.dirac x := fun _ ↦ rfl
  have htree_lb : ∀ t : OracleTree Unit Bool (EuclideanSpace ℝ (Fin 1)),
      1 ≤ (t.expectedCost PR.oracle θ₀ + t.expectedCost PR.oracle θ₁) +
        (t.errorProb PR.oracle PR.target θ₀ + t.errorProb PR.oracle PR.target θ₁) := fun t ↦ by
    cases t with
    | leaf v =>
      classical
      simp only [OracleTree.expectedCost_leaf, add_zero, OracleTree.errorProb_leaf]
      have hdisj : ¬(v ∈ PR.target θ₀ ∧ v ∈ PR.target θ₁) := by
        rintro ⟨h0, h1⟩
        simp only [PR, bernoulliEstimationRandProblem, θ₀, θ₁, zero_smul, one_smul,
          Metric.mem_closedBall, dist_zero_right] at h0 h1
        have htri : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ ≤
            ‖v‖ + dist v (EuclideanSpace.single 0 1) := by
          rw [dist_eq_norm, norm_sub_rev]
          calc ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖
              = ‖v + (EuclideanSpace.single 0 (1 : ℝ) - v)‖ := by simp
            _ ≤ ‖v‖ + ‖EuclideanSpace.single 0 (1 : ℝ) - v‖ := norm_add_le _ _
        rw [norm_single_zero_one] at htri
        linarith
      by_cases h0 : v ∈ PR.target θ₀
      · have h1 : v ∉ PR.target θ₁ := fun h1 ↦ hdisj ⟨h0, h1⟩
        simp [h0, h1]
      · simp only [h0, ↓reduceIte]; split_ifs <;> norm_num
    | query u next =>
      have hc0 : 1 ≤ (OracleTree.query u next).expectedCost PR.oracle θ₀ := by
        simp only [OracleTree.expectedCost_query, le_add_iff_nonneg_right]
        exact sum_nonneg fun y _ ↦
          mul_nonneg (PR.oracle.prob_nonneg _ _ _) ((next y).expectedCost_nonneg _ _)
      have hc1 := (OracleTree.query u next).expectedCost_nonneg PR.oracle θ₁
      have he0 := (OracleTree.query u next).errorProb_nonneg PR.oracle PR.target θ₀
      have he1 := (OracleTree.query u next).errorProb_nonneg PR.oracle PR.target θ₁
      linarith
  have hPD_ge : (3 / 8 : ℝ) ≤ PD.exp (1 / 8) := by
    obtain ⟨π₀, hπ₀⟩ := PD.feasible_pos (1 / 8) (by norm_num)
    have : Nonempty (PD.feasible (1 / 8)) := ⟨⟨π₀, hπ₀⟩⟩
    refine le_ciInf fun ⟨π, hπ⟩ ↦ ?_
    have hcost_mix : π.expectedCost PD.oracle PD.dist =
        (1 / 2 : ℝ) * π.expectedCostAt PR.oracle θ₀ +
          (1 / 2 : ℝ) * π.expectedCostAt PR.oracle θ₁ := by
      dsimp only [PD, bernoulliEstimationDistProblem]
      rw [RandProblem.toDist_oracle, RandProblem.toDist_dist, ClassicalAlg.expectedCost_eq_integral]
      rw [integral_mixProbTwo _ _ (by norm_num) (by norm_num)
        (π.continuous_expectedCostAt PR.oracle), hd, hd, integral_dirac, integral_dirac]
      ring
    have herr_mix : π.distErrorProb PD.oracle PD.target PD.dist =
        (1 / 2 : ℝ) * π.errorProbAt PR.oracle PR.target θ₀ +
          (1 / 2 : ℝ) * π.errorProbAt PR.oracle PR.target θ₁ := by
      dsimp only [PD, bernoulliEstimationDistProblem]
      rw [RandProblem.toDist_oracle, RandProblem.toDist_target, RandProblem.toDist_dist,
        ClassicalAlg.distErrorProb_eq_integral]
      have hmeas_eq : (mixProbTwo (diracProb θ₀) (diracProb θ₁)
          (t := 1 / 2) (by norm_num) (by norm_num) : Measure (Set.Icc (0 : ℝ) 1)) =
          ENNReal.ofReal (1 - 1 / 2) • (diracProb θ₀ : Measure (Set.Icc (0 : ℝ) 1)) +
            ENNReal.ofReal (1 / 2) • (diracProb θ₁ : Measure (Set.Icc (0 : ℝ) 1)) := by
        ext s hs
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ s)]
        change ENNReal.ofReal ((mixProbTwo (diracProb θ₀) (diracProb θ₁)
          (t := 1 / 2) (by norm_num) (by norm_num) : Measure _).real s) = _
        rw [mixProbTwo_real_apply, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        by_cases h0 : θ₀ ∈ s <;> by_cases h1 : θ₁ ∈ s <;> simp [Measure.real, hs, h0, h1]
      have hdirac_int : ∀ (c : ℝ) (x : Set.Icc (0 : ℝ) 1),
          Integrable (fun θ ↦ π.errorProbAt PR.oracle PR.target θ)
            (ENNReal.ofReal c • (diracProb x : Measure (Set.Icc (0 : ℝ) 1))) := fun c x ↦ by
        rw [hd]
        exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      rw [hmeas_eq, integral_add_measure (hdirac_int _ _) (hdirac_int _ _),
        integral_smul_measure, integral_smul_measure, hd, hd, integral_dirac, integral_dirac]
      simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul]
      ring
    have hsum_ge1 : 1 ≤ (π.expectedCostAt PR.oracle θ₀ + π.expectedCostAt PR.oracle θ₁) +
        (π.errorProbAt PR.oracle PR.target θ₀ + π.errorProbAt PR.oracle PR.target θ₁) := by
      have hc_int : ∀ θ, Integrable (fun r ↦ (π.tree r).expectedCost PR.oracle θ)
          (π.law : Measure π.Seed) := fun θ ↦ by
        classical
        have heq : (fun r ↦ (π.tree r).expectedCost PR.oracle θ) = fun r ↦
            ∑ s ∈ OracleTree.skeletonsLe π.bound,
              ({r' | (π.tree r').skeleton = s}).indicator
                (fun _ ↦ s.expectedCost PR.oracle θ) r := by
          ext r
          rw [Finset.sum_eq_single (π.tree r).skeleton]
          · rw [Set.indicator_of_mem (by simp), OracleTree.expectedCost_skeleton]
          · intro s _ hs; exact Set.indicator_of_notMem (Ne.symm hs) _
          · intro hn; exact absurd ((OracleTree.mem_skeletonsLe_iff _ _).mpr
              (by simpa using π.depth_le r)) hn
        rw [heq]
        exact integrable_finsetSum _ fun s _ ↦
          (integrable_const _).indicator (π.measurableSet_skeleton s)
      have he_int : ∀ θ, Integrable (fun r ↦ (π.tree r).errorProb PR.oracle PR.target θ)
          (π.law : Measure π.Seed) :=
        fun θ ↦ π.integrable_tree_errorProb_seed PR.oracle PR.measurableSet_target θ
      have hc_sum : Integrable (fun r ↦ (π.tree r).expectedCost PR.oracle θ₀ +
          (π.tree r).expectedCost PR.oracle θ₁) (π.law : Measure π.Seed) :=
        (hc_int θ₀).add (hc_int θ₁)
      have he_sum : Integrable (fun r ↦ (π.tree r).errorProb PR.oracle PR.target θ₀ +
          (π.tree r).errorProb PR.oracle PR.target θ₁) (π.law : Measure π.Seed) :=
        (he_int θ₀).add (he_int θ₁)
      calc (1 : ℝ) = ∫ _r, (1 : ℝ) ∂(π.law : Measure π.Seed) := by simp
        _ ≤ ∫ r, (((π.tree r).expectedCost PR.oracle θ₀ + (π.tree r).expectedCost PR.oracle θ₁) +
              ((π.tree r).errorProb PR.oracle PR.target θ₀ +
                (π.tree r).errorProb PR.oracle PR.target θ₁)) ∂(π.law : Measure π.Seed) :=
            integral_mono (integrable_const 1) (hc_sum.add he_sum) fun r ↦ htree_lb (π.tree r)
        _ = _ := by
            rw [integral_add hc_sum he_sum, integral_add (hc_int θ₀) (hc_int θ₁),
              integral_add (he_int θ₀) (he_int θ₁)]
            simp only [π.integral_expectedCost_eq, ClassicalAlg.errorProbAt_eq_integral]
    have herr_le : π.distErrorProb PD.oracle PD.target PD.dist ≤ 1 / 8 := hπ
    dsimp only
    linarith
  have hPD_le_PR : PD.exp (1 / 8) ≤ PR.exp (1 / 8) := by
    obtain ⟨π₀, hπ₀⟩ := PR.feasible_pos (1 / 8) (by norm_num)
    have : Nonempty (PR.feasible (1 / 8)) := ⟨⟨π₀, hπ₀⟩⟩
    have : Nonempty (ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) := ⟨PD.dist⟩
    refine le_ciInf fun ⟨π, hπ⟩ ↦
      (ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact σ.1.expectedCost_nonneg _ _⟩
        (⟨π, PR.feasible_subset_dist PD.dist (1 / 8) hπ⟩ : PD.feasible (1 / 8))).trans
        (le_ciSup ⟨(π.worstCost : ℝ), by
          rintro _ ⟨ν, rfl⟩; exact π.expectedCost_le_worstCost _ _⟩ PD.dist)
  exact ⟨hPD_ge, hPD_ge.trans hPD_le_PR,
    thm_unified_amortized_d PD (by norm_num),
    thm_unified_amortized_r PR (by norm_num)⟩

/-- Classical PAC learning example (`Preliminaries.tex:161–169`): learning a constant Boolean
concept `h_b : Bool → Bool` (`b ∈ Unit → DFin 2`) under the uniform instance distribution
(`δ = 1 / 4`), instantiating `RandProblem (Unit → DFin 2) Unit Bool 1`. -/
@[expose] noncomputable def pacConceptRandProblem : RandProblem (Unit → DFin 2) Unit Bool 1 :=
  queryRandProblem (ι := Unit) fun f ↦ f ()

/-- Non-degeneracy of `pacConceptRandProblem`: `R̄([P, 0]) = 1` and Theorem 1 + Theorem 3 apply. -/
theorem pacConceptRandProblem_nondegenerate :
    pacConceptRandProblem.exp 0 = 1 ∧
      Tendsto (fun n : ℕ ↦ (pacConceptRandProblem.worstCoord n (1 / 4) : ℝ) / n)
        atTop (𝓝 (pacConceptRandProblem.exp (1 / 4))) := by
  refine ⟨?_, thm_unified_amortized_r pacConceptRandProblem (by norm_num)⟩
  dsimp only [pacConceptRandProblem]
  rw [exp_zero_queryRandProblem_eq_zeroErrorComplexity]
  refine le_antisymm ?_ ?_
  · refine (Cslib.QueryComplexity.zeroErrorComplexity_le_complexity _).trans ?_
    exact_mod_cast (Cslib.DecisionTree.complexity_le_card (fun f : Unit → Bool ↦ f ())).trans_eq
      Fintype.card_unit
  · refine Cslib.QueryComplexity.one_le_zeroErrorComplexity ⟨fun _ ↦ false, fun _ ↦ true, ?_⟩
    simp

end Papers.arxiv_2408_15570
