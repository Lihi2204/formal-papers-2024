module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A Pavan, "Improved
   Evolutionary Algorithms for Submodular Maximization with Cost Constraints", arXiv:2405.05942,
   https://arxiv.org/abs/2405.05942, DOI: https://doi.org/10.24963/ijcai.2024/783. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05942.StEvoSMC
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Counterexamples (`st-evo-SMC`)

This module provides compiling, standard-Lean-axioms counterexamples witnessing the Section 4
statement discrepancies documented in `Papers/arxiv_2405_05942/README.md`
(`## Formalization Notes`):

* `Papers.arxiv_2405_05942.claim2_literal_counterexample`: refutes Claim 2 (`claim:Ft`,
  `main.tex:1068-1071`) on the first increment under Algorithm 2's literal `ℓ ← 1` initialization.
* `Papers.arxiv_2405_05942.lemma6_literal_counterexample`: refutes Lemma 6 (`main.tex:1085-1089`)
  under the literal threshold `T ≥ 2 e n K_β log(1 / ε) / p` when `e n log(1 / ε) < 1`.
* `Papers.arxiv_2405_05942.lemma5_bare_counterexample`: refutes bare Lemma 5 (`lem:Xt-bpo`,
  `main.tex:1073-1080`) without the WLOG disjunction on a 4-element modular instance.
* `Papers.arxiv_2405_05942.theorem2_literal_n1_counterexample`: refutes literal Theorem 2
  (`th:bpo`, `main.tex:1060-1063`) at `n = 1` for every `ε ∈ (0, 1)` due to `[0, n - 1]` output
  indexing in Algorithm 2 (`main.tex:1026`).
* `Papers.arxiv_2405_05942.theorem2_ceiling_counterexample`: refutes Theorem 2's ceiling-dropped
  threshold `T ≥ 2 e n K_β log(1 / ε) / p` at `n = 16, K_β = 16, p = 1, ε = 1999/2000, T = 1`,
  even after fixing `[0, n]` output indexing, `ℓ₀ = 0`, and either augmentation line order.
-/

public section

namespace Papers.arxiv_2405_05942

open Cslib.Algorithms.Lean.Submodular
open scoped unitInterval

/-! ## Counterexample to Literal Claim 2 (`claim:Ft`) -/

/-- **Counterexample to Claim 2 (`claim:Ft`, `main.tex:1068-1071`) under literal `ℓ ← 1`**:
at `n = 10`, `ε = 19 / 20`, `p = 1`, we have `H = ⌈10 e log(20 / 19)⌉ = 2`. Because Algorithm 2
initializes `ℓ ← 1` (`main.tex:1028`), the very first iteration (`t = 0`) sets `ℓ = 2` and triggers
`2 % 2 = 0` (`E_0` occurs with probability `1`), allowing only `1` mutation trial instead of `2`.
The probability of hitting any single target element `e` is `(1/10) * (9/10)^9 < 1/20 = 1 - ε`. -/
theorem claim2_literal_counterexample :
    let hn : 0 < Fintype.card (Fin 10) := by decide
    let ε : ℝ := 19 / 20
    let p : I := 1
    let H := stEvoBlockLen (Fintype.card (Fin 10)) ε
    let π := Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ stEvoStepPMF (Fin 10) hn p)
    let E₀ : Set (Fin 1 → StEvoStepRand (Fin 10)) :=
      {r | (r 0).1 = true ∧ (1 + 1) % H = 0}
    let F₀ : Set (Fin 1 → StEvoStepRand (Fin 10)) :=
      {r | (r 0).2.2 = singleFlip (0 : Fin 10)}
    H = 2 ∧
      (π.toOuterMeasure E₀).toReal = 1 ∧
      (π.toOuterMeasure (E₀ ∩ F₀)).toReal < (1 - ε) * (π.toOuterMeasure E₀).toReal := by
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hlog_lo : (1 / 20 : ℝ) ≤ Real.log (20 / 19 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 20 / 19 by norm_num)
    linarith [show (1 : ℝ) - (20 / 19 : ℝ)⁻¹ = 1 / 20 by norm_num]
  have hlog_hi : Real.log (20 / 19 : ℝ) ≤ (1 / 19 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 / 19 by norm_num)
    linarith
  have hH : stEvoBlockLen (Fintype.card (Fin 10)) (19 / 20 : ℝ) = 2 := by
    rw [stEvoBlockLen_eq_ceil, Fintype.card_fin, Nat.ceil_eq_iff (by norm_num)]
    have hinv : (1 : ℝ) / (19 / 20 : ℝ) = 20 / 19 := by norm_num
    rw [hinv]
    constructor <;> nlinarith
  have hn : 0 < Fintype.card (Fin 10) := by decide
  let π := Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ stEvoStepPMF (Fin 10) hn 1)
  have hE₀_eq : (π.toOuterMeasure
      {r : Fin 1 → StEvoStepRand (Fin 10) |
        (r 0).1 = true ∧
          (1 + 1) % stEvoBlockLen (Fintype.card (Fin 10)) (19 / 20 : ℝ) = 0}).toReal = 1 := by
    rw [hH]
    have hmap : π.map (fun r ↦ (r 0).1) = Cslib.Probability.PMF.coin (1 : I) := by
      have h1 : π.map (fun r ↦ r 0) = stEvoStepPMF (Fin 10) hn 1 :=
        Cslib.Probability.PMF.pi_map_eval _ 0
      rw [← stEvoStepPMF_map_fst hn (1 : I), ← h1, PMF.map_comp]
      rfl
    have heq : {r : Fin 1 → StEvoStepRand (Fin 10) | (r 0).1 = true ∧ (1 + 1) % 2 = 0} =
        (fun r : Fin 1 → StEvoStepRand (Fin 10) ↦ (r 0).1) ⁻¹' {true} := by
      ext r; simp
    rw [heq, ← toOuterMeasure_map_eq_preimage, hmap, PMF.toOuterMeasure_apply_singleton,
      Cslib.Probability.PMF.coin_apply_toReal]
    simp
  have hEF_le : (π.toOuterMeasure
      ({r : Fin 1 → StEvoStepRand (Fin 10) |
          (r 0).1 = true ∧ (1 + 1) % stEvoBlockLen (Fintype.card (Fin 10)) (19 / 20 : ℝ) = 0} ∩
        {r | (r 0).2.2 = singleFlip (0 : Fin 10)})).toReal ≤
      (flipMaskPMF (Fin 10) hn (singleFlip (0 : Fin 10))).toReal := by
    have hsub :
        ({r : Fin 1 → StEvoStepRand (Fin 10) |
            (r 0).1 = true ∧ (1 + 1) % stEvoBlockLen (Fintype.card (Fin 10)) (19 / 20 : ℝ) = 0} ∩
          {r | (r 0).2.2 = singleFlip (0 : Fin 10)}) ⊆
        (fun r : Fin 1 → StEvoStepRand (Fin 10) ↦ (r 0).2.2) ⁻¹' {singleFlip (0 : Fin 10)} :=
      fun _ hr ↦ hr.2
    have hmap : π.map (fun r ↦ (r 0).2.2) = flipMaskPMF (Fin 10) hn := by
      have h1 : π.map (fun r ↦ r 0) = stEvoStepPMF (Fin 10) hn 1 :=
        Cslib.Probability.PMF.pi_map_eval _ 0
      rw [← stEvoStepPMF_map_mask hn (1 : I), ← h1, PMF.map_comp]
      rfl
    have hle := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := π.toOuterMeasure) hsub)
    rwa [← toOuterMeasure_map_eq_preimage, hmap, PMF.toOuterMeasure_apply_singleton] at hle
  refine ⟨hH, hE₀_eq, ?_⟩
  rw [hE₀_eq, mul_one]
  refine lt_of_le_of_lt hEF_le ?_
  rw [flipMaskPMF_singleFlip_toReal hn 0, Fintype.card_fin]
  norm_num

/-! ## Counterexample to Literal Lemma 6 (`main.tex:1085-1089`) -/

/-- **Counterexample to literal Lemma 6 (`main.tex:1085-1089`)**: at `n = 2`, `K_β = 2`, `p = 1`,
`ε = 99 / 100`, `T = 1`, the literal condition `T ≥ 2 e n K_β log(1 / ε) / p` holds, yet
`H = ⌈2 e log(100 / 99)⌉ = 1`, `H * K_β = 2 > 1 = T`, so `Pr[∑ Y_i < H K_β] = 1 > ε`. -/
theorem lemma6_literal_counterexample :
    let n : ℕ := 2
    let K : ℕ := 2
    let p : I := 1
    let ε : ℝ := 99 / 100
    let T : ℕ := 1
    let H := stEvoBlockLen n ε
    2 * Real.exp 1 * (n : ℝ) * (K : ℝ) * Real.log (1 / ε) / (p : ℝ) ≤ (T : ℝ) ∧
      ε < ((Cslib.Probability.PMF.pi (fun _ : Fin T ↦ Cslib.Probability.PMF.coin p)).toOuterMeasure
        {y | (∑ i : Fin T, if y i then (1 : ℝ) else 0) < ((H * K : ℕ) : ℝ)}).toReal := by
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hlog_pos : (0 : ℝ) < Real.log (100 / 99 : ℝ) := Real.log_pos (by norm_num)
  have hlog_hi : Real.log (100 / 99 : ℝ) ≤ (1 / 99 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 / 99 by norm_num)
    linarith
  have hH : stEvoBlockLen 2 (99 / 100 : ℝ) = 1 := by
    rw [stEvoBlockLen_eq_ceil, Nat.ceil_eq_iff (by norm_num)]
    have hinv : (1 : ℝ) / (99 / 100 : ℝ) = 100 / 99 := by norm_num
    rw [hinv]
    constructor
    · simp only [Nat.sub_self, Nat.cast_zero]
      positivity
    · nlinarith
  refine ⟨?_, ?_⟩
  · have hinv : (1 : ℝ) / (99 / 100 : ℝ) = 100 / 99 := by norm_num
    simp only [Set.Icc.coe_one, div_one, hinv]
    nlinarith
  · rw [hH]
    have huniv :
        {y : Fin 1 → Bool | (∑ i : Fin 1, if y i then (1 : ℝ) else 0) < ((1 * 2 : ℕ) : ℝ)} =
        Set.univ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fin.sum_univ_one]
      cases y 0 <;> norm_num
    let π1 := Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ Cslib.Probability.PMF.coin (1 : I))
    have hprob1 : (π1.toOuterMeasure Set.univ).toReal = 1 := by
      have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl π1 Set.univ
      rw [Set.compl_univ, MeasureTheory.measure_empty, ENNReal.toReal_zero, add_zero] at h
      exact h
    rw [huniv, hprob1]
    norm_num

/-! ## Counterexample to Bare Lemma 5 (`lem:Xt-bpo`) Without WLOG Disjunction -/

/-- Cost function for the 4-element modular Lemma 5 counterexample (`β = 100`). -/
private def lem5Cost : Fin 4 → ℝ
  | 0 => 50
  | 1 => 50
  | 2 => 1
  | 3 => 1

/-- Value function for the 4-element modular Lemma 5 counterexample (`OPT_β = {0, 1}`, value `100`,
`K_β = 3`). Every feasible 3-element set (`{0, 2, 3}` or `{1, 2, 3}`) has `f(X) < c(X)`. -/
private noncomputable def lem5Val : Fin 4 → ℝ
  | 0 => 51
  | 1 => 49
  | 2 => 1 / 100
  | 3 => 1 / 100

private noncomputable def lem5Instance : SMCInstance (Fin 4) where
  f := modularSum lem5Val
  c := lem5Cost
  β := 100
  monotone := monotone_modularSum (fun x ↦ by fin_cases x <;> norm_num [lem5Val])
  submodular := isSubmodular_modularSum lem5Val
  empty_eq_zero := modularSum_empty lem5Val
  cost_pos := fun x ↦ by fin_cases x <;> norm_num [lem5Cost]
  budget_pos := by norm_num

private theorem lem5_isOptimal : lem5Instance.IsOptimal {0, 1} := by
  rw [lem5Instance.isOptimal_iff]
  refine ⟨?_, ?_⟩
  · rw [lem5Instance.isFeasible_iff, lem5Instance.cost_eq_sum]
    norm_num [lem5Instance, lem5Cost]
  · intro X hX
    rw [lem5Instance.isFeasible_iff] at hX
    have hnot_all :
        ¬ ((0 : Fin 4) ∈ X ∧ (1 : Fin 4) ∈ X ∧ ((2 : Fin 4) ∈ X ∨ (3 : Fin 4) ∈ X)) := by
      rintro ⟨h0, h1, h2 | h3⟩
      · have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ X := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hle := (lem5Instance.cost_mono hsub).trans hX
        rw [lem5Instance.cost_eq_sum] at hle
        norm_num [lem5Instance, lem5Cost] at hle
      · have hsub : ({0, 1, 3} : Finset (Fin 4)) ⊆ X := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hle := (lem5Instance.cost_mono hsub).trans hX
        rw [lem5Instance.cost_eq_sum] at hle
        norm_num [lem5Instance, lem5Cost] at hle
    have hoptVal : lem5Instance.f {0, 1} = 100 := by
      change ∑ x ∈ ({0, 1} : Finset (Fin 4)), lem5Val x = 100; norm_num [lem5Val]
    rw [hoptVal]
    by_cases h0 : (0 : Fin 4) ∈ X
    · by_cases h1 : (1 : Fin 4) ∈ X
      · have hsub : X ⊆ {0, 1} := by
          intro x hx
          fin_cases x
          · decide
          · decide
          · exact absurd ⟨h0, h1, Or.inl hx⟩ hnot_all
          · exact absurd ⟨h0, h1, Or.inr hx⟩ hnot_all
        exact (lem5Instance.monotone hsub).trans hoptVal.le
      · have hsub : X ⊆ {0, 2, 3} := by
          intro x hx
          fin_cases x
          · decide
          · exact absurd hx h1
          · decide
          · decide
        have hle := lem5Instance.monotone hsub
        change lem5Instance.f X ≤ ∑ x ∈ ({0, 2, 3} : Finset (Fin 4)), lem5Val x at hle
        norm_num [lem5Val] at hle
        linarith
    · have hsub : X ⊆ {1, 2, 3} := by
        intro x hx
        fin_cases x
        · exact absurd hx h0
        · decide
        · decide
        · decide
      have hle := lem5Instance.monotone hsub
      change lem5Instance.f X ≤ ∑ x ∈ ({1, 2, 3} : Finset (Fin 4)), lem5Val x at hle
      norm_num [lem5Val] at hle
      linarith

private theorem lem5_K_eq_three : lem5Instance.maxFeasibleCard = 3 := by
  have hfeas023 : lem5Instance.IsFeasible {0, 2, 3} := by
    rw [lem5Instance.isFeasible_iff, lem5Instance.cost_eq_sum]
    norm_num [lem5Instance, lem5Cost]
  refine le_antisymm ?_ (by simpa using lem5Instance.card_le_maxFeasibleCard hfeas023)
  refine lem5Instance.maxFeasibleCard_le fun X hfeasX ↦ ?_
  by_contra hgt
  push Not at hgt
  have hcard4 : X.card = 4 := le_antisymm (Finset.card_le_univ X) hgt
  have huniv : X = Finset.univ := Finset.eq_univ_of_card X hcard4
  rw [huniv, lem5Instance.isFeasible_iff, lem5Instance.cost_eq_sum, Fin.sum_univ_four] at hfeasX
  norm_num [lem5Instance, lem5Cost] at hfeasX

/-- For every subset `S ⊆ Fin 4`, mutating `S` yields `{0, 2, 3}` or `{1, 2, 3}` with probability
at least `6 / 256 = 3 / 128` (so the complement has probability at most `125 / 128`). -/
private theorem lem5_miss_prob_le (S : Finset (Fin 4)) :
    let hn : 0 < Fintype.card (Fin 4) := by decide
    ((stEvoStepPMF (Fin 4) hn 1).toOuterMeasure
      {a | applyFlip S a.2.2 ≠ {0, 2, 3} ∧ applyFlip S a.2.2 ≠ {1, 2, 3}}).toReal ≤ 125 / 128 := by
  classical
  have hn : 0 < Fintype.card (Fin 4) := by decide
  let m1 : Fin 4 → Bool := fun x ↦ xor (decide (x ∈ S)) (decide (x ∈ ({0, 2, 3} : Finset (Fin 4))))
  let m2 : Fin 4 → Bool := fun x ↦ xor (decide (x ∈ S)) (decide (x ∈ ({1, 2, 3} : Finset (Fin 4))))
  have hm1_flip : applyFlip S m1 = {0, 2, 3} := by
    ext x; rw [mem_applyFlip_iff]
    cases h : decide (x ∈ S) <;> cases decide (x ∈ ({0, 2, 3} : Finset (Fin 4))) <;> simp [m1, h]
  have hm2_flip : applyFlip S m2 = {1, 2, 3} := by
    ext x; rw [mem_applyFlip_iff]
    cases h : decide (x ∈ S) <;> cases decide (x ∈ ({1, 2, 3} : Finset (Fin 4))) <;> simp [m2, h]
  have hm_ne : m1 ≠ m2 := by
    intro hEq
    have h0 := congrFun hEq 0
    cases h : decide ((0 : Fin 4) ∈ S) <;> simp [m1, m2, h] at h0
  have hmass_ge : ∀ m : Fin 4 → Bool,
      (flipMaskPMF (Fin 4) hn m).toReal =
        ((1 / 4 : ℝ) ^ (Finset.univ.filter fun x : Fin 4 ↦ m x = true).card) *
        ((3 / 4 : ℝ) ^ (Finset.univ.filter fun x : Fin 4 ↦ m x = false).card) := by
    intro m
    rw [flipMaskPMF_apply_toReal hn m, Fintype.card_fin]
    norm_num
  have hsum_ge :
      3 / 128 ≤ (flipMaskPMF (Fin 4) hn m1).toReal + (flipMaskPMF (Fin 4) hn m2).toReal := by
    rw [hmass_ge m1, hmass_ge m2]
    have hcard : ∀ m : Fin 4 → Bool,
        (Finset.univ.filter fun x : Fin 4 ↦ m x = true).card +
          (Finset.univ.filter fun x : Fin 4 ↦ m x = false).card = 4 := by
      intro m
      have hdisj : Disjoint (Finset.univ.filter fun x : Fin 4 ↦ m x = true)
          (Finset.univ.filter fun x : Fin 4 ↦ m x = false) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        rw [h1] at h2; cases h2
      have hunion : (Finset.univ.filter fun x : Fin 4 ↦ m x = true) ∪
          (Finset.univ.filter fun x : Fin 4 ↦ m x = false) = Finset.univ := by
        ext x; cases h : m x <;> simp [h]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hbound_of_le3 : ∀ m : Fin 4 → Bool,
        (Finset.univ.filter fun x : Fin 4 ↦ m x = true).card ≤ 3 →
        (3 / 256 : ℝ) ≤
          ((1 / 4 : ℝ) ^ (Finset.univ.filter fun x : Fin 4 ↦ m x = true).card) *
          ((3 / 4 : ℝ) ^ (Finset.univ.filter fun x : Fin 4 ↦ m x = false).card) := by
      intro m hle
      have hsum4 := hcard m
      set a := (Finset.univ.filter fun x : Fin 4 ↦ m x = true).card
      set b := (Finset.univ.filter fun x : Fin 4 ↦ m x = false).card
      have hb : b = 4 - a := by omega
      rw [hb]
      interval_cases a <;> norm_num
    have hbound_of_le2 : ∀ m : Fin 4 → Bool,
        (Finset.univ.filter fun x : Fin 4 ↦ m x = true).card ≤ 2 →
        (9 / 256 : ℝ) ≤
          ((1 / 4 : ℝ) ^ (Finset.univ.filter fun x : Fin 4 ↦ m x = true).card) *
          ((3 / 4 : ℝ) ^ (Finset.univ.filter fun x : Fin 4 ↦ m x = false).card) := by
      intro m hle
      have hsum4 := hcard m
      set a := (Finset.univ.filter fun x : Fin 4 ↦ m x = true).card
      set b := (Finset.univ.filter fun x : Fin 4 ↦ m x = false).card
      have hb : b = 4 - a := by omega
      rw [hb]
      interval_cases a <;> norm_num
    set c1 := (Finset.univ.filter fun x : Fin 4 ↦ m1 x = true).card
    set c2 := (Finset.univ.filter fun x : Fin 4 ↦ m2 x = true).card
    by_cases h1 : c1 ≤ 3
    · by_cases h2 : c2 ≤ 3
      · linarith [hbound_of_le3 m1 h1, hbound_of_le3 m2 h2]
      · have hc2 : c2 = 4 := le_antisymm (Finset.card_le_univ _) (by omega)
        have hm2_all : ∀ x : Fin 4, m2 x = true := by
          have hU : (Finset.univ.filter fun x : Fin 4 ↦ m2 x = true) = Finset.univ :=
            Finset.eq_univ_of_card _ hc2
          intro x
          have hx : x ∈ Finset.univ.filter (fun x : Fin 4 ↦ m2 x = true) :=
            hU.symm ▸ Finset.mem_univ x
          exact (Finset.mem_filter.mp hx).2
        have hm1_0 : m1 0 = false := by
          have h := hm2_all 0
          cases hs : decide ((0 : Fin 4) ∈ S) <;> simp [m1, m2, hs] at h ⊢
        have hm1_1 : m1 1 = false := by
          have h := hm2_all 1
          cases hs : decide ((1 : Fin 4) ∈ S) <;> simp [m1, m2, hs] at h ⊢
        have hc1_le2 : c1 ≤ 2 := by
          have hsub : (Finset.univ.filter fun x : Fin 4 ↦ m1 x = true) ⊆
              ({2, 3} : Finset (Fin 4)) := by
            intro x hx
            have htx := (Finset.mem_filter.mp hx).2
            fin_cases x
            · simp [hm1_0] at htx
            · simp [hm1_1] at htx
            · decide
            · decide
          exact (Finset.card_le_card hsub).trans (by decide)
        have hpos2 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ c2 * (3 / 4 : ℝ) ^
            (Finset.univ.filter fun x : Fin 4 ↦ m2 x = false).card := by positivity
        linarith [hbound_of_le2 m1 hc1_le2]
    · have hc1 : c1 = 4 := le_antisymm (Finset.card_le_univ _) (by omega)
      have hm1_all : ∀ x : Fin 4, m1 x = true := by
        have hU : (Finset.univ.filter fun x : Fin 4 ↦ m1 x = true) = Finset.univ :=
          Finset.eq_univ_of_card _ hc1
        intro x
        have hx : x ∈ Finset.univ.filter (fun x : Fin 4 ↦ m1 x = true) :=
          hU.symm ▸ Finset.mem_univ x
        exact (Finset.mem_filter.mp hx).2
      have hm2_0 : m2 0 = false := by
        have h := hm1_all 0
        cases hs : decide ((0 : Fin 4) ∈ S) <;> simp [m1, m2, hs] at h ⊢
      have hm2_1 : m2 1 = false := by
        have h := hm1_all 1
        cases hs : decide ((1 : Fin 4) ∈ S) <;> simp [m1, m2, hs] at h ⊢
      have hc2_le2 : c2 ≤ 2 := by
        have hsub : (Finset.univ.filter fun x : Fin 4 ↦ m2 x = true) ⊆
            ({2, 3} : Finset (Fin 4)) := by
          intro x hx
          have htx := (Finset.mem_filter.mp hx).2
          fin_cases x
          · simp [hm2_0] at htx
          · simp [hm2_1] at htx
          · decide
          · decide
        exact (Finset.card_le_card hsub).trans (by decide)
      have hpos1 : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ c1 * (3 / 4 : ℝ) ^
          (Finset.univ.filter fun x : Fin 4 ↦ m1 x = false).card := by positivity
      linarith [hbound_of_le2 m2 hc2_le2]
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (flipMaskPMF (Fin 4) hn)
    ({m1, m2} : Set (Fin 4 → Bool))
  have hpair : ((flipMaskPMF (Fin 4) hn).toOuterMeasure ({m1, m2} : Set (Fin 4 → Bool))).toReal =
      (flipMaskPMF (Fin 4) hn m1).toReal + (flipMaskPMF (Fin 4) hn m2).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [Finset.sum_eq_add m1 m2 hm_ne]
    · simp
    · intro x _ hne; simp [hne.1, hne.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub :
      {a : StEvoStepRand (Fin 4) | applyFlip S a.2.2 ≠ {0, 2, 3} ∧ applyFlip S a.2.2 ≠ {1, 2, 3}} ⊆
      (fun a : StEvoStepRand (Fin 4) ↦ a.2.2) ⁻¹' ({m1, m2} : Set (Fin 4 → Bool))ᶜ := by
    rintro a ⟨h1, h2⟩ hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with hm | hm
    · rw [hm] at h1; exact h1 hm1_flip
    · rw [hm] at h2; exact h2 hm2_flip
  have hle := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := (stEvoStepPMF (Fin 4) hn 1).toOuterMeasure) hsub)
  rw [← toOuterMeasure_map_eq_preimage, stEvoStepPMF_map_mask hn (1 : I)] at hle
  linarith

/-- **Counterexample to bare Lemma 5 (`lem:Xt-bpo`, `main.tex:1073-1080`) without the WLOG
disjunction**: on a 4-element modular instance (`O = {0, 1}`, `o* = 1`, `K_β = 3`) with `p = 1`,
`ε = 1 / 2`, `H = ⌈4 e log 2⌉ = 8`, `T = 48 ≥ 2 e n K_β log(1/ε) / p`, and `t = 30`, for BOTH
`ℓ₀ ∈ {0, 1}` and BOTH augmentation orders `augAfterUpdate : Bool`, we have `ω(30) = 3` almost
surely and the bare density inequality
`f(G_{ω(30)}) ≥ (c(G_{ω(30)}) / (2 (c(O) - c(o*)))) * f(O)` holds with probability at most
`(125 / 128) ^ 30 < 1 / 2 = 1 - ε`. -/
theorem lemma5_bare_counterexample (augAfterUpdate : Bool) {ℓ₀ : ℕ} (hℓ₀ : ℓ₀ = 0 ∨ ℓ₀ = 1) :
    let hn : 0 < Fintype.card (Fin 4) := by decide
    let ε : ℝ := 1 / 2
    let p : I := 1
    let H := stEvoBlockLen (Fintype.card (Fin 4)) ε
    let T : ℕ := 48
    let t : ℕ := 30
    ∃ (inst : SMCInstance (Fin 4)),
      inst.IsOptimal {0, 1} ∧
      inst.maxFeasibleCard = 3 ∧
      H = 8 ∧
      2 * Real.exp 1 * (Fintype.card (Fin 4) : ℝ) * (inst.maxFeasibleCard : ℝ) *
        Real.log (1 / ε) / (p : ℝ) ≤ (T : ℝ) ∧
      ((Cslib.Probability.PMF.pi (fun _ : Fin t ↦ stEvoStepPMF (Fin 4) hn p)).toOuterMeasure
        {r |
          let st := stEvoRunPrefix inst augAfterUpdate ℓ₀ H t r
          let X := st.pool.G ⟨min st.ω (Fintype.card (Fin 4)),
            Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
          inst.cost X / (2 * (inst.cost {0, 1} - inst.c 1)) *
            inst.f {0, 1} ≤ inst.f X}).toReal < 1 - ε := by
  have hn : 0 < Fintype.card (Fin 4) := by decide
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hH : stEvoBlockLen (Fintype.card (Fin 4)) (1 / 2 : ℝ) = 8 := by
    rw [stEvoBlockLen_eq_ceil, Fintype.card_fin, Nat.ceil_eq_iff (by norm_num)]
    have hinv : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    rw [hinv]
    norm_num
    constructor <;> nlinarith
  have hT : 2 * Real.exp 1 * (Fintype.card (Fin 4) : ℝ) * (lem5Instance.maxFeasibleCard : ℝ) *
      Real.log (1 / (1 / 2 : ℝ)) / ((1 : I) : ℝ) ≤ (48 : ℝ) := by
    rw [Fintype.card_fin, lem5_K_eq_three]
    have hinv : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    simp only [Set.Icc.coe_one, div_one, hinv]
    push_cast
    nlinarith
  refine ⟨lem5Instance, lem5_isOptimal, lem5_K_eq_three, hH, hT, ?_⟩
  let π := Cslib.Probability.PMF.pi (fun _ : Fin 30 ↦ stEvoStepPMF (Fin 4) hn 1)
  let bad : ∀ s : Fin 30, (Fin s.1 → StEvoStepRand (Fin 4)) → Set (StEvoStepRand (Fin 4)) :=
    fun s pref ↦
      let st := stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 s.1 pref
      let S := if hω : st.ω < Fintype.card (Fin 4) + 1 then st.pool.G ⟨st.ω, hω⟩ else ∅
      {a | a.1 = true ∧ applyFlip S a.2.2 ≠ {0, 2, 3} ∧ applyFlip S a.2.2 ≠ {1, 2, 3}}
  have hbad_le : ∀ (s : Fin 30) (pref : Fin s.1 → StEvoStepRand (Fin 4)),
      ((stEvoStepPMF (Fin 4) hn 1).toOuterMeasure (bad s pref)).toReal ≤ 125 / 128 := by
    intro s pref
    let st := stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 s.1 pref
    let S := if hω : st.ω < Fintype.card (Fin 4) + 1 then st.pool.G ⟨st.ω, hω⟩ else ∅
    have hsub : bad s pref ⊆
        {a : StEvoStepRand (Fin 4) |
          applyFlip S a.2.2 ≠ {0, 2, 3} ∧ applyFlip S a.2.2 ≠ {1, 2, 3}} :=
      fun _ ha ↦ ⟨ha.2.1, ha.2.2⟩
    exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)).trans (lem5_miss_prob_le S)
  have hpow := pi_toOuterMeasure_all_le_pow (stEvoStepPMF (Fin 4) hn 1) (q := 125 / 128)
    (by norm_num) 30 bad hbad_le
  have hsupp_true : ∀ r ∈ π.support, ∀ s : Fin 30, (r s).1 = true := by
    intro r hr s
    have hs := (Cslib.Probability.PMF.mem_support_pi_iff _ r).mp hr s
    rw [PMF.mem_support_iff, stEvoStepPMF_apply] at hs
    cases hc : (r s).1
    · exfalso; apply hs
      simp [hc, Cslib.Probability.PMF.coin_apply]
    · rfl
  have hℓ₀_lt8 : ℓ₀ < 8 := by rcases hℓ₀ with rfl | rfl <;> omega
  have hω_all_true : ∀ (k : ℕ) (r : Fin k → StEvoStepRand (Fin 4)),
      (∀ i : Fin k, (r i).1 = true) →
      (stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 k r).ω = (ℓ₀ + k) / 8 := by
    intro k r hall
    rw [stEvoRunPrefix_ω_eq_div_of_lt lem5Instance augAfterUpdate (by norm_num) hℓ₀_lt8,
      coinCount_of_all_true hall]
  have hG3_nonempty_if_hit : ∀ (r : Fin 30 → StEvoStepRand (Fin 4)) (s : Fin 30),
      (∀ i : Fin 30, (r i).1 = true) →
      (let st := stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 s.1 (prefixOf r s)
       let S := if hω : st.ω < Fintype.card (Fin 4) + 1 then st.pool.G ⟨st.ω, hω⟩ else ∅
       applyFlip S (r s).2.2 = {0, 2, 3} ∨ applyFlip S (r s).2.2 = {1, 2, 3}) →
      ((stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).pool.G 3).Nonempty := by
    intro r s hall hhit
    let rPrev : Fin s.1 → StEvoStepRand (Fin 4) := fun i ↦ r ⟨i.1, Nat.lt_trans i.2 s.2⟩
    have hpref_eq : prefixOf r s = rPrev := funext fun i ↦ prefixOf_apply r s i
    rw [hpref_eq] at hhit
    let stPrev := stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 s.1 rPrev
    let stAfter := stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 (s.1 + 1)
      (fun i : Fin (s.1 + 1) ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt s.2)⟩)
    have hsurr_pos : 0 < lem5Instance.surrogate (stAfter.pool.G 3) := by
      have hmono_cand : ∀ T : Finset (Fin 4),
          T = {0, 2, 3} ∨ T = {1, 2, 3} →
          lem5Instance.IsFeasible T ∧ T.card = 3 ∧ 0 < lem5Instance.surrogate T := by
        intro T hT
        rcases hT with rfl | rfl
        · refine ⟨?_, by decide, ?_⟩
          · rw [lem5Instance.isFeasible_iff, lem5Instance.cost_eq_sum]
            norm_num [lem5Instance, lem5Cost]
          · rw [lem5Instance.surrogate_of_nonempty (by decide), lem5Instance.cost_eq_sum]
            change 0 < (∑ x ∈ ({0, 2, 3} : Finset (Fin 4)), lem5Val x) /
              (∑ x ∈ ({0, 2, 3} : Finset (Fin 4)), lem5Cost x)
            norm_num [lem5Val, lem5Cost]
        · refine ⟨?_, by decide, ?_⟩
          · rw [lem5Instance.isFeasible_iff, lem5Instance.cost_eq_sum]
            norm_num [lem5Instance, lem5Cost]
          · rw [lem5Instance.surrogate_of_nonempty (by decide), lem5Instance.cost_eq_sum]
            change 0 < (∑ x ∈ ({1, 2, 3} : Finset (Fin 4)), lem5Val x) /
              (∑ x ∈ ({1, 2, 3} : Finset (Fin 4)), lem5Cost x)
            norm_num [lem5Val, lem5Cost]
      set S := if hω : stPrev.ω < Fintype.card (Fin 4) + 1 then stPrev.pool.G ⟨stPrev.ω, hω⟩ else ∅
      set S' := applyFlip S (r s).2.2
      obtain ⟨hfeas, hcard, hpos⟩ := hmono_cand S' hhit
      have hge := (evoUpdate_ge_candidate lem5Instance augAfterUpdate stPrev.pool hfeas).2
      have hidx3 : (⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩ :
          Fin (Fintype.card (Fin 4) + 1)) = 3 := by
        ext; exact hcard
      have hpoolAfter : stAfter.pool = evoUpdate lem5Instance augAfterUpdate stPrev.pool S' := by
        have hstep := stEvoRunPrefix_pool_succ lem5Instance augAfterUpdate ℓ₀ 8 s.1
          (fun i : Fin (s.1 + 1) ↦ r ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt s.2)⟩)
        dsimp only at hstep
        have hlast_eq : (⟨(Fin.last s.1).1,
            Nat.lt_of_lt_of_le (Fin.last s.1).2 (Nat.succ_le_of_lt s.2)⟩ : Fin 30) = s := by
          ext; simp
        rw [hlast_eq, ite_eq_left (hall s)] at hstep
        exact hstep
      rw [hpoolAfter]
      rw [hidx3] at hge
      exact lt_of_lt_of_le hpos hge
    have hmonoT := stEvoRunPrefix_surrogate_G_mono lem5Instance augAfterUpdate ℓ₀ 8 r 3
      (Nat.succ_le_of_lt s.2) le_rfl
    exact lem5Instance.nonempty_of_surrogate_pos (lt_of_lt_of_le hsurr_pos hmonoT)
  have hcard3_fail : ∀ X : Finset (Fin 4), lem5Instance.IsFeasible X → X.card = 3 →
      lem5Instance.f X < lem5Instance.cost X := by
    intro X hfeas hcard
    have hnot01 : ¬ ((0 : Fin 4) ∈ X ∧ (1 : Fin 4) ∈ X) := by
      rintro ⟨h0, h1⟩
      have h23 : (2 : Fin 4) ∈ X ∨ (3 : Fin 4) ∈ X := by
        by_contra hnone
        push Not at hnone
        have hsub : X ⊆ {0, 1} := by
          intro x hx
          fin_cases x
          · decide
          · decide
          · exact absurd hx hnone.1
          · exact absurd hx hnone.2
        have hle := Finset.card_le_card hsub
        rw [hcard] at hle
        exact absurd hle (by decide)
      rcases h23 with h2 | h3
      · have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ X := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hle := (lem5Instance.cost_mono hsub).trans ((lem5Instance.isFeasible_iff X).mp hfeas)
        rw [lem5Instance.cost_eq_sum] at hle
        norm_num [lem5Instance, lem5Cost] at hle
      · have hsub : ({0, 1, 3} : Finset (Fin 4)) ⊆ X := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hle := (lem5Instance.cost_mono hsub).trans ((lem5Instance.isFeasible_iff X).mp hfeas)
        rw [lem5Instance.cost_eq_sum] at hle
        norm_num [lem5Instance, lem5Cost] at hle
    have hcases : X = {0, 2, 3} ∨ X = {1, 2, 3} := by
      by_cases h0 : (0 : Fin 4) ∈ X
      · have h1 : (1 : Fin 4) ∉ X := fun h1 ↦ hnot01 ⟨h0, h1⟩
        have hsub : X ⊆ {0, 2, 3} := by
          intro x hx
          fin_cases x
          · decide
          · exact absurd hx h1
          · decide
          · decide
        exact Or.inl (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide))
      · have hsub : X ⊆ {1, 2, 3} := by
          intro x hx
          fin_cases x
          · exact absurd hx h0
          · decide
          · decide
          · decide
        exact Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide))
    rcases hcases with rfl | rfl
    · rw [lem5Instance.cost_eq_sum]
      change ∑ x ∈ ({0, 2, 3} : Finset (Fin 4)), lem5Val x <
        ∑ x ∈ ({0, 2, 3} : Finset (Fin 4)), lem5Cost x
      norm_num [lem5Val, lem5Cost]
    · rw [lem5Instance.cost_eq_sum]
      change ∑ x ∈ ({1, 2, 3} : Finset (Fin 4)), lem5Val x <
        ∑ x ∈ ({1, 2, 3} : Finset (Fin 4)), lem5Cost x
      norm_num [lem5Val, lem5Cost]
  let Target : Set (Fin 30 → StEvoStepRand (Fin 4)) :=
    {r |
      let st := stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r
      let X := st.pool.G ⟨min st.ω (Fintype.card (Fin 4)),
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
      lem5Instance.cost X / (2 * (lem5Instance.cost {0, 1} - lem5Instance.c 1)) *
        lem5Instance.f {0, 1} ≤ lem5Instance.f X}
  let AllBad : Set (Fin 30 → StEvoStepRand (Fin 4)) :=
    {r | ∀ s : Fin 30, r s ∈ bad s (prefixOf r s)}
  have hle_target : (π.toOuterMeasure Target).toReal ≤ (π.toOuterMeasure AllBad).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    by_cases hsupp : r ∈ π.support
    · by_cases hrT : r ∈ Target
      · have hrB : r ∈ AllBad := by
          intro s
          have hall := hsupp_true r hsupp
          have hω30 : (stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).ω = 3 := by
            rw [hω_all_true 30 r hall]
            rcases hℓ₀ with rfl | rfl <;> norm_num
          have hidx_eq : (⟨min (stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).ω
              (Fintype.card (Fin 4)), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
              Fin (Fintype.card (Fin 4) + 1)) = 3 := by
            ext; simp [hω30]
          have hX_eq : (stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).pool.G
              ⟨min (stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).ω (Fintype.card (Fin 4)),
                Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ =
              (stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).pool.G 3 := by
            rw [hidx_eq]
          have hrT' : lem5Instance.cost
              ((stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).pool.G 3) ≤
              lem5Instance.f ((stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).pool.G 3) := by
            have h1 : lem5Instance.cost
                ((stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).pool.G 3) /
                (2 * (lem5Instance.cost {0, 1} - lem5Instance.c 1)) *
                lem5Instance.f {0, 1} ≤
                lem5Instance.f
                  ((stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).pool.G 3) := by
              simpa only [Target, Set.mem_ofPred_eq, hX_eq] using hrT
            have hconst : 2 * (lem5Instance.cost {0, 1} - lem5Instance.c 1) = 100 ∧
                lem5Instance.f {0, 1} = 100 := by
              constructor
              · rw [lem5Instance.cost_eq_sum]
                norm_num [lem5Instance, lem5Cost]
              · change ∑ x ∈ ({0, 1} : Finset (Fin 4)), lem5Val x = 100
                norm_num [lem5Val]
            rw [hconst.1, hconst.2] at h1
            linarith [show lem5Instance.cost
              ((stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).pool.G 3) / 100 * 100 =
              lem5Instance.cost
                ((stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).pool.G 3) by ring]
          refine ⟨hall s, ?_, ?_⟩
          · intro heq
            have hne := hG3_nonempty_if_hit r s hall (Or.inl heq)
            have hvalid := stEvoRunPrefix_valid lem5Instance augAfterUpdate ℓ₀ 8 30 r
            have hcard3 :
                ((stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).pool.G 3).card = 3 :=
              (hvalid.card_G_eq_or_empty 3).resolve_left (Finset.nonempty_iff_ne_empty.mp hne)
            have hlt := hcard3_fail _ (hvalid.isFeasible_G 3) hcard3
            linarith
          · intro heq
            have hne := hG3_nonempty_if_hit r s hall (Or.inr heq)
            have hvalid := stEvoRunPrefix_valid lem5Instance augAfterUpdate ℓ₀ 8 30 r
            have hcard3 :
                ((stEvoRunPrefix lem5Instance augAfterUpdate ℓ₀ 8 30 r).pool.G 3).card = 3 :=
              (hvalid.card_G_eq_or_empty 3).resolve_left (Finset.nonempty_iff_ne_empty.mp hne)
            have hlt := hcard3_fail _ (hvalid.isFeasible_G 3) hcard3
            linarith
        rw [ite_eq_left hrT, ite_eq_left hrB]
      · rw [ite_eq_right hrT]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    · have h0 : π r = 0 := (π.apply_eq_zero_iff r).mpr hsupp
      simp [h0]
  rw [hH]
  refine lt_of_le_of_lt (hle_target.trans hpow) ?_
  norm_num

/-! ## Counterexamples to Literal Theorem 2 (`th:bpo`) -/

/-- **Counterexample 1 to literal Theorem 2 (`th:bpo`, `main.tex:1060-1063`)**: for `n = 1`
(`V = Fin 1`, `f(S) = |S|`, `c(x) = 1`, `β = 1`, `OPT_β = {0}`), Algorithm 2's literal output line
(`main.tex:1026`) only scans indices `j ∈ [0, n - 1] = {0}`. Because `F_0 = G_0 = G'_0 = ∅`
throughout execution, `stEvoSMCLiteral` outputs `∅` with probability `1`, failing the
`1/2`-approximation guarantee with probability `0 < 1 - ε` for EVERY `ε ∈ (0, 1)`, `p ∈ [0, 1]`,
and `T : ℕ`. -/
theorem theorem2_literal_n1_counterexample {ε : ℝ} (hε1 : ε < 1) (p : I) (T : ℕ) :
    let hn : 0 < Fintype.card (Fin 1) := by decide
    let inst : SMCInstance (Fin 1) :=
      { f := modularSum (fun _ : Fin 1 ↦ (1 : ℝ))
        c := fun _ ↦ 1
        β := 1
        monotone := monotone_modularSum (fun _ ↦ by norm_num)
        submodular := isSubmodular_modularSum _
        empty_eq_zero := modularSum_empty _
        cost_pos := fun _ ↦ by norm_num
        budget_pos := by norm_num }
    inst.IsOptimal {0} ∧
      ((stEvoSMCLiteral inst hn p ε T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f {0} ≤ inst.f X}).toReal = 0 ∧
      ((stEvoSMCLiteral inst hn p ε T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f {0} ≤ inst.f X}).toReal < 1 - ε := by
  extract_lets hn inst
  have hopt : inst.IsOptimal {0} := by
    rw [inst.isOptimal_iff]
    refine ⟨?_, fun X _ ↦ ?_⟩
    · rw [inst.isFeasible_iff, inst.cost_singleton]
    · have hsub : X ⊆ {0} := fun x _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim x 0)
      exact inst.monotone hsub
  have hrun0 : ∀ (k : ℕ) (r : Fin k → StEvoStepRand (Fin 1)),
      let pool := (stEvoRunPrefix inst false 1 (stEvoBlockLen (Fintype.card (Fin 1)) ε) k r).pool
      pool.F 0 = ∅ ∧ pool.G 0 = ∅ ∧ pool.G' 0 = ∅ := by
    intro k
    induction k with
    | zero =>
      intro r
      rw [stEvoRunPrefix_zero, (stEvoPool_init_fields 1).1]
      exact ⟨EvoPool.empty_F 0, EvoPool.empty_G 0, EvoPool.empty_G' 0⟩
    | succ m ih =>
      intro r
      obtain ⟨h1, h2, h3⟩ := ih (fun i ↦ r i.castSucc)
      dsimp only
      rw [stEvoRunPrefix_pool_succ]
      exact evoUpdate_slot_zero_empty inst false _ h1 h2 h3
  have hzero : ((stEvoSMCLiteral inst hn p ε T).toOuterMeasure
      {X | (1 / 2 : ℝ) * inst.f {0} ≤ inst.f X}).toReal = 0 := by
    rw [stEvoSMCLiteral_eq_map, toOuterMeasure_map_eq_preimage]
    have hemp : (fun r ↦ (stEvoRunPrefix inst false 1
        (stEvoBlockLen (Fintype.card (Fin 1)) ε) T r).pool.outputPrefix hn inst) ⁻¹'
        {X | (1 / 2 : ℝ) * inst.f {0} ≤ inst.f X} = ∅ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      set pool := (stEvoRunPrefix inst false 1 (stEvoBlockLen (Fintype.card (Fin 1)) ε) T r).pool
      have hmem := pool.outputPrefix_mem_prefixSets hn inst
      obtain ⟨hF0, hG0, hG'0⟩ := hrun0 T r
      have hout : pool.outputPrefix hn inst = ∅ := by
        rcases (EvoPool.mem_prefixSets_iff pool _).mp hmem with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
        · have hj0 : j.castSucc = 0 := by
            have hlt : j.1 < 1 := j.2.trans_eq (Fintype.card_fin 1)
            ext; simp only [Fin.val_castSucc, Fin.val_zero]; omega
          rw [← hj, hj0]; exact hF0
        · have hj0 : j.castSucc = 0 := by
            have hlt : j.1 < 1 := j.2.trans_eq (Fintype.card_fin 1)
            ext; simp only [Fin.val_castSucc, Fin.val_zero]; omega
          rw [← hj, hj0]; exact hG0
        · have hj0 : j.castSucc = 0 := by
            have hlt : j.1 < 1 := j.2.trans_eq (Fintype.card_fin 1)
            ext; simp only [Fin.val_castSucc, Fin.val_zero]; omega
          rw [← hj, hj0]; exact hG'0
      rw [hout, inst.empty_eq_zero]
      change (0 : ℝ) < 1 / 2 * ∑ x ∈ ({0} : Finset (Fin 1)), (1 : ℝ)
      norm_num
    rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
  exact ⟨hopt, hzero, by linarith⟩

/-- **Counterexample 2 to literal Theorem 2 (`th:bpo`, `main.tex:1060-1063`)**: even AFTER fixing
Algorithm 2's output range to `[0, n]`, setting `ℓ₀ = 0`, and choosing either augmentation order
`augAfterUpdate : Bool`, the ceiling-dropped threshold `T ≥ 2 e n K_β log(1 / ε) / p` fails at
`n = 16`, `K_β = 16`, `p = 1`, `ε = 1999 / 2000`, `T = 1` on `f(S) = |S|, c(x) = 1, β = 16`.
In `1` iteration starting from `∅`, reaching `f(X) ≥ 8` requires at least `7` of the `16` bits to
flip, which occurs with probability at most
`C(16, 7) / 16^7 = 11440 / 268435456 < 1 / 2000 = 1 - ε`. -/
theorem theorem2_ceiling_counterexample (augAfterUpdate : Bool) (H : ℕ) :
    let hn : 0 < Fintype.card (Fin 16) := by decide
    let inst : SMCInstance (Fin 16) :=
      { f := modularSum (fun _ : Fin 16 ↦ (1 : ℝ))
        c := fun _ ↦ 1
        β := 16
        monotone := monotone_modularSum (fun _ ↦ by norm_num)
        submodular := isSubmodular_modularSum _
        empty_eq_zero := modularSum_empty _
        cost_pos := fun _ ↦ by norm_num
        budget_pos := by norm_num }
    let ε : ℝ := 1999 / 2000
    let p : I := 1
    let T : ℕ := 1
    inst.IsOptimal Finset.univ ∧
      inst.maxFeasibleCard = 16 ∧
      2 * Real.exp 1 * (Fintype.card (Fin 16) : ℝ) * (inst.maxFeasibleCard : ℝ) *
        Real.log (1 / ε) / (p : ℝ) ≤ (T : ℝ) ∧
      ((stEvoSMCWithH inst augAfterUpdate H hn p T).toOuterMeasure
        {X | (1 / 2 : ℝ) * inst.f Finset.univ ≤ inst.f X}).toReal < 1 - ε := by
  extract_lets hn inst ε p T
  have hf_card : ∀ S : Finset (Fin 16), inst.f S = (S.card : ℝ) := fun S ↦ by
    change ∑ _x ∈ S, (1 : ℝ) = (S.card : ℝ)
    simp
  have hfeas_all : ∀ S : Finset (Fin 16), inst.IsFeasible S := fun S ↦ by
    rw [inst.isFeasible_iff, inst.cost_eq_sum]
    change ∑ _x ∈ S, (1 : ℝ) ≤ 16
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle : S.card ≤ 16 := Finset.card_le_univ S
    exact_mod_cast hle
  have hopt : inst.IsOptimal Finset.univ :=
    inst.isOptimal_iff.mpr ⟨hfeas_all Finset.univ, fun X _ ↦ inst.monotone (Finset.subset_univ X)⟩
  have hK : inst.maxFeasibleCard = 16 :=
    le_antisymm inst.maxFeasibleCard_le_card
      (by simpa using inst.card_le_maxFeasibleCard hopt.feasible)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hlog_hi : Real.log (2000 / 1999 : ℝ) ≤ (1 / 1999 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2000 / 1999 by norm_num)
    linarith
  have hT : 2 * Real.exp 1 * (Fintype.card (Fin 16) : ℝ) * (inst.maxFeasibleCard : ℝ) *
      Real.log (1 / ε) / (p : ℝ) ≤ (T : ℝ) := by
    rw [Fintype.card_fin, hK]
    have hinv : (1 : ℝ) / ε = 2000 / 1999 := by dsimp only [ε]; norm_num
    simp only [p, T, Set.Icc.coe_one, div_one, hinv, Nat.cast_one]
    push_cast
    nlinarith
  refine ⟨hopt, hK, hT, ?_⟩
  rw [stEvoSMCWithH_eq_map, toOuterMeasure_map_eq_preimage]
  let π := Cslib.Probability.PMF.pi (fun _ : Fin 1 ↦ stEvoStepPMF (Fin 16) hn 1)
  have hmap : π.map (fun r ↦ (r 0).2.2) = flipMaskPMF (Fin 16) hn := by
    have h1 : π.map (fun r ↦ r 0) = stEvoStepPMF (Fin 16) hn 1 :=
      Cslib.Probability.PMF.pi_map_eval _ 0
    rw [← stEvoStepPMF_map_mask hn (1 : I), ← h1, PMF.map_comp]
    rfl
  have hsub :
      (fun r : Fin 1 → StEvoStepRand (Fin 16) ↦
        (stEvoRunPrefix inst augAfterUpdate 0 H 1 r).pool.output inst) ⁻¹'
        {X | (1 / 2 : ℝ) * inst.f Finset.univ ≤ inst.f X} ⊆
      (fun r : Fin 1 → StEvoStepRand (Fin 16) ↦ (r 0).2.2) ⁻¹'
        {m : Fin 16 → Bool | 7 ≤ (Finset.univ.filter fun x : Fin 16 ↦ m x = true).card} := by
    intro r hr
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hr ⊢
    have hS0 : (stEvoRunPrefix inst augAfterUpdate 0 H 1 r).pool =
        evoUpdate inst augAfterUpdate EvoPool.empty (applyFlip ∅ (r 0).2.2) := by
      have hstep := stEvoRunPrefix_pool_succ inst augAfterUpdate 0 H 0 r
      dsimp only at hstep
      rw [stEvoRunPrefix_zero, (stEvoPool_init_fields 0).1, (stEvoPool_init_fields 0).2.1] at hstep
      have hsel : (if (r (Fin.last 0)).1 = true then
          if hω : (0 : ℕ) < Fintype.card (Fin 16) + 1 then
            (EvoPool.empty : EvoPool (Fin 16)).G ⟨0, hω⟩
          else ∅
          else (EvoPool.empty : EvoPool (Fin 16)).select (r (Fin.last 0)).2.1) = ∅ := by
        split_ifs
        · exact EvoPool.empty_G _
        · rfl
        · rcases hpair : (r (Fin.last 0)).2.1 with ⟨b, j⟩
          cases b
          · rw [EvoPool.select_false, EvoPool.empty_F]
          · rw [EvoPool.select_true, EvoPool.empty_G]
      rw [hsel] at hstep
      exact hstep
    have hcard_out := card_le_of_mem_evoUpdate_empty inst augAfterUpdate (applyFlip ∅ (r 0).2.2)
      (hS0 ▸ (stEvoRunPrefix inst augAfterUpdate 0 H 1 r).pool.output_mem_allSets inst)
    rw [← hS0] at hcard_out
    rw [hf_card, hf_card, Finset.card_univ, Fintype.card_fin] at hr
    have h8 : 8 ≤ ((stEvoRunPrefix inst augAfterUpdate 0 H 1 r).pool.output inst).card := by
      have : (8 : ℝ) ≤
          (((stEvoRunPrefix inst augAfterUpdate 0 H 1 r).pool.output inst).card : ℝ) := by
        linarith
      exact_mod_cast this
    have hflip_eq : applyFlip (∅ : Finset (Fin 16)) (r 0).2.2 =
        Finset.univ.filter fun x : Fin 16 ↦ (r 0).2.2 x = true := by
      ext x; rw [mem_applyFlip_iff]; simp
    rw [hflip_eq] at hcard_out
    omega
  have hle1 : (π.toOuterMeasure ((fun r : Fin 1 → StEvoStepRand (Fin 16) ↦
        (stEvoRunPrefix inst augAfterUpdate 0 H 1 r).pool.output inst) ⁻¹'
        {X | (1 / 2 : ℝ) * inst.f Finset.univ ≤ inst.f X})).toReal ≤
      ((flipMaskPMF (Fin 16) hn).toOuterMeasure
        {m : Fin 16 → Bool |
          7 ≤ (Finset.univ.filter fun x : Fin 16 ↦ m x = true).card}).toReal := by
    calc
      (π.toOuterMeasure ((fun r : Fin 1 → StEvoStepRand (Fin 16) ↦
            (stEvoRunPrefix inst augAfterUpdate 0 H 1 r).pool.output inst) ⁻¹'
            {X | (1 / 2 : ℝ) * inst.f Finset.univ ≤ inst.f X})).toReal
          ≤ (π.toOuterMeasure ((fun r : Fin 1 → StEvoStepRand (Fin 16) ↦ (r 0).2.2) ⁻¹'
              {m : Fin 16 → Bool |
                7 ≤ (Finset.univ.filter fun x : Fin 16 ↦ m x = true).card})).toReal :=
            ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono (μ := π.toOuterMeasure) hsub)
      _ = ((flipMaskPMF (Fin 16) hn).toOuterMeasure
            {m : Fin 16 → Bool |
              7 ≤ (Finset.univ.filter fun x : Fin 16 ↦ m x = true).card}).toReal := by
            rw [← toOuterMeasure_map_eq_preimage, hmap]
  let subsets7 : Finset (Finset (Fin 16)) := Finset.powersetCard 7 Finset.univ
  have hsub7 :
      {m : Fin 16 → Bool | 7 ≤ (Finset.univ.filter fun x : Fin 16 ↦ m x = true).card} ⊆
      ⋃ A ∈ subsets7, {m : Fin 16 → Bool | ∀ x ∈ A, m x = true} := by
    intro m hm
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hm
    refine Set.mem_iUnion₂.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAcard⟩,
      fun x hx ↦ (Finset.mem_filter.mp (hAsub hx)).2⟩
  have hunion7 :
      ((flipMaskPMF (Fin 16) hn).toOuterMeasure
        {m : Fin 16 → Bool | 7 ≤ (Finset.univ.filter fun x : Fin 16 ↦ m x = true).card}).toReal ≤
      ∑ A ∈ subsets7, ((flipMaskPMF (Fin 16) hn).toOuterMeasure
        {m : Fin 16 → Bool | ∀ x ∈ A, m x = true}).toReal := by
    have hfin : ∀ A ∈ subsets7,
        (flipMaskPMF (Fin 16) hn).toOuterMeasure {m | ∀ x ∈ A, m x = true} ≠ ⊤ :=
      fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    have h1 := (MeasureTheory.measure_mono (μ := (flipMaskPMF (Fin 16) hn).toOuterMeasure)
      hsub7).trans (MeasureTheory.measure_biUnion_finset_le _ _)
    rw [← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) h1
  have hterm7 : ∀ A ∈ subsets7,
      ((flipMaskPMF (Fin 16) hn).toOuterMeasure {m | ∀ x ∈ A, m x = true}).toReal =
        (1 / 16 : ℝ) ^ 7 := by
    intro A hA
    have hAcard : A.card = 7 := (Finset.mem_powersetCard.mp hA).2
    rw [flipMaskPMF_subset_true_toReal hn A, Fintype.card_fin, hAcard]
    norm_num
  have hsum7 :
      (∑ A ∈ subsets7, ((flipMaskPMF (Fin 16) hn).toOuterMeasure
        {m : Fin 16 → Bool | ∀ x ∈ A, m x = true}).toReal) =
      (Nat.choose 16 7 : ℝ) * (1 / 16 : ℝ) ^ 7 := by
    rw [Finset.sum_congr rfl hterm7, Finset.sum_const, nsmul_eq_mul]
    have hcard7 : subsets7.card = Nat.choose 16 7 := by
      simp [subsets7]
    rw [hcard7]
  have hnum : (Nat.choose 16 7 : ℝ) * (1 / 16 : ℝ) ^ 7 < 1 - (1999 / 2000 : ℝ) := by
    have hch : Nat.choose 16 7 = 11440 := by decide
    rw [hch]
    norm_num
  exact lt_of_le_of_lt (hle1.trans (hunion7.trans_eq hsum7)) hnum

end Papers.arxiv_2405_05942
