module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhao Wang, Lulu Zhou, Aviv Yaish, Fan
   Zhang, Ben Fisch, Benjamin Livshits, "$Prooφ$: A ZKP Market Mechanism", arXiv:2404.06495,
   https://arxiv.org/abs/2404.06495. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06495.ProverUserCollusion
public import Papers.arxiv_2404_06495.TwoProverCollusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Examples and Non-Vacuity Witnesses

This module formalizes all four worked examples from *"$Proo\varphi$: A ZKP Market Mechanism"*
(`arXiv:2404.06495`), proves the failure of Definitions 6–8 on the core $Proo\varphi$ mechanism
without system-level mitigations, and provides concrete non-degenerate joint-hypothesis witnesses.

## Main results

* `example1_brief_intro`: Example 1 (`eg:brief-example-intro`, `main.tex:169-175`).
* `example2_capacity_misreport`: Example 2 (`eg:new-not-pic`, `main.tex:588-598`), together with
  `prooPhi_not_isProverCollusionResistant` and `prooPhi_not_isUserCollusionResistant`.
* `example3_user_sybil`, `prooPhi_not_isUserSybilProof`: Example 3 (`eg:new-user-sybil`,
  `main.tex:620-629`) refuting Definition 6 (`def:user-sybil-proof`).
* `example4_prover_sybil`: Example 4 (`eg:new-prover-sybil`, `main.tex:652-665`), illustrating an
  unallocated prover's profitable Sybil split increasing social welfare (`33 → 34`).
* `nonvacuity_headline_hypotheses`: concrete non-degenerate joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2404_06495

open Cslib.GameTheory.SingleParameter
open Cslib.GameTheory.SingleParameter.MultiUnit

/-! ### Example 1 (`eg:brief-example-intro`, `main.tex:169-175`) -/

/-- User task fees `(10, 10, 10, 10, 9, 9, 1, 1)` of Examples 1 and 2 (`main.tex:171`). -/
@[expose] def example1Users : Fin 8 → ℝ := ![10, 10, 10, 10, 9, 9, 1, 1]

/-- Prover bids `(4, 0), (2, 1), (2, 10)` of Examples 1 and 2 (`main.tex:171`). -/
@[expose] def example1Provers : Fin 3 → ProverBid := ![⟨4, 0⟩, ⟨2, 1⟩, ⟨2, 10⟩]

private theorem example1Users_antitone : Antitone example1Users := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [example1Users] <;> norm_num

private theorem example1Provers_monotone : Monotone fun k => (example1Provers k).cost := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [example1Provers]

/-- **Example 1 (`eg:brief-example-intro`, `main.tex:169-175`)**:
When all parties bid honestly on `example1Users` and `example1Provers`, `\ell = 1`, the first
`\bar{S}_1 = 4` tasks are allocated and charged `9`, and Prover 1 (0-indexed `0`) is paid `1` per
task with utility `(1 - 0) * 4 = 4`. -/
theorem example1_brief_intro :
    allocProverCount example1Users example1Provers = 1 ∧
    cumCap example1Provers 1 = 4 ∧
    (prooPhiOutcome example1Users example1Provers).userPayment 0 = 9 ∧
    (prooPhiOutcome example1Users example1Provers).proverPayment 0 = 4 ∧
    outcomeProverUtility (prooPhiOutcome example1Users example1Provers) 0 0 = 4 := by
  have hc1 : cumCap example1Provers 1 = 4 := by
    rw [cumCap_eq_of_monotone example1Provers_monotone]; decide
  have hc2 : cumCap example1Provers 2 = 6 := by
    rw [cumCap_eq_of_monotone example1Provers_monotone]; decide
  have hℓ : allocProverCount example1Users example1Provers = 1 := by
    rw [allocProverCount_eq_iff_of_pos Nat.one_pos]
    refine ⟨⟨by omega, by omega, ?_⟩, fun hf => ?_⟩
    · rw [costAtRank_eq_of_monotone example1Provers_monotone (by omega), hc1,
        feeAtRank_eq_of_antitone example1Users_antitone (by omega)]
      norm_num [example1Provers, example1Users]
    · have hle := hf.2.2
      rw [costAtRank_eq_of_monotone example1Provers_monotone (by omega), hc2,
        feeAtRank_eq_of_antitone example1Users_antitone (by omega)] at hle
      norm_num [example1Provers, example1Users] at hle
  have hsel0 : userRank example1Users 0 <
      cumCap example1Provers (allocProverCount example1Users example1Provers) := by
    rw [userRank_eq_val_of_antitone example1Users_antitone, hℓ, hc1]; omega
  have hall0 : proverRank example1Provers 0 < allocProverCount example1Users example1Provers := by
    rw [proverRank_eq_val_of_monotone example1Provers_monotone, hℓ]; omega
  refine ⟨hℓ, hc1, ?_, ?_, ?_⟩
  · rw [prooPhi_userPayment_of_selected hsel0, hℓ, hc1,
      feeAtRank_eq_of_antitone example1Users_antitone (by omega)]
    norm_num [example1Users]
  · rw [prooPhi_proverPayment_of_lt hall0, hℓ,
      costAtRank_eq_of_monotone example1Provers_monotone (by omega)]
    norm_num [example1Provers]
  · rw [prooPhi_proverUtility_of_lt hall0, hℓ,
      costAtRank_eq_of_monotone example1Provers_monotone (by omega)]
    norm_num [example1Provers]

/-! ### Example 2 (`eg:new-not-pic`, `main.tex:588-598`) and Collusion Failure -/

/-- **Example 2 (`eg:new-not-pic`, `main.tex:588-598`)**:
When Prover 1 underreports its capacity from `4` to `1`, `\ell` increases to `2`, Prover 1's
utility increases from `4` to `10`, while allocated user count drops from `4` to `3` and User 0's
utility drops from `1` to `0`. -/
theorem example2_capacity_misreport :
    let p' := Function.update example1Provers 0 ⟨1, 0⟩
    allocProverCount example1Users p' = 2 ∧
    cumCap p' 2 = 3 ∧
    outcomeProverUtility (prooPhiOutcome example1Users p') 0 0 = 10 ∧
    outcomeUserUtility (prooPhiOutcome example1Users p') 0 (example1Users 0) = 0 ∧
    outcomeUserUtility (prooPhiOutcome example1Users example1Provers) 0 (example1Users 0) = 1 := by
  let p' := Function.update example1Provers 0 ⟨1, 0⟩
  have hp'_mono : Monotone fun k => (p' k).cost := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [p', example1Provers]
  have hc2 : cumCap p' 2 = 3 := by
    rw [cumCap_eq_of_monotone hp'_mono]; decide
  have hℓ' : allocProverCount example1Users p' = 2 := by
    rw [allocProverCount_eq_iff_of_pos (by omega)]
    refine ⟨⟨by omega, by omega, ?_⟩, fun hf => ?_⟩
    · rw [costAtRank_eq_of_monotone hp'_mono (by omega), hc2,
        feeAtRank_eq_of_antitone example1Users_antitone (by omega)]
      norm_num [p', example1Provers, example1Users]
    · have := hf.1; omega
  have hall0 : proverRank p' 0 < allocProverCount example1Users p' := by
    rw [proverRank_eq_val_of_monotone hp'_mono, hℓ']; omega
  have hsel0' : userRank example1Users 0 < cumCap p' (allocProverCount example1Users p') := by
    rw [userRank_eq_val_of_antitone example1Users_antitone, hℓ', hc2]; omega
  obtain ⟨hℓ₀, hc1₀, _, _, _⟩ := example1_brief_intro
  have hsel0 : userRank example1Users 0 <
      cumCap example1Provers (allocProverCount example1Users example1Provers) := by
    rw [userRank_eq_val_of_antitone example1Users_antitone, hℓ₀, hc1₀]; omega
  refine ⟨hℓ', hc2, ?_, ?_, ?_⟩
  · rw [prooPhi_proverUtility_of_lt hall0, hℓ',
      costAtRank_eq_of_monotone hp'_mono (by omega)]
    norm_num [p', example1Provers]
  · rw [prooPhi_userUtility_of_selected hsel0', hℓ', hc2,
      feeAtRank_eq_of_antitone example1Users_antitone (by omega)]
    norm_num [example1Users]
  · rw [prooPhi_userUtility_of_selected hsel0, hℓ₀, hc1₀,
      feeAtRank_eq_of_antitone example1Users_antitone (by omega)]
    norm_num [example1Users]

/-- Core $Proo\varphi$ alone is NOT prover collusion resistant (Definition 8,
`def:prover-collusion-resistance`, `main.tex:394-397`), already witnessed by Example 2. -/
theorem prooPhi_not_isProverCollusionResistant : ¬ IsProverCollusionResistant prooPhiMechanism := by
  rw [isProverCollusionResistant_iff]
  intro h
  let p' := Function.update example1Provers 0 ⟨1, 0⟩
  obtain ⟨_, _, _, _, hu0⟩ := example1_brief_intro
  obtain ⟨_, _, hu1, hu_user1, hu_user0⟩ := example2_capacity_misreport
  have hres := h example1Users example1Provers p' {0}
    (fun i => by fin_cases i <;> norm_num [example1Users])
    (fun j => by fin_cases j <;> norm_num [example1Provers])
    (fun j => by fin_cases j <;> norm_num [p', example1Provers])
    (fun j hj => by
      have hne : j ≠ 0 := by simpa using hj
      simp [p', hne])
    (by
      simp only [Finset.sum_singleton, prooPhiMechanism_run]
      have hc : (example1Provers 0).cost = 0 := by norm_num [example1Provers]
      rw [hc]
      linarith)
  have hle := hres.1 0
  rw [prooPhiMechanism_run, prooPhiMechanism_run] at hle
  linarith

/-- Core $Proo\varphi$ alone is NOT user collusion resistant (Definition 7,
`def:user-collusion-resistance`, `main.tex:389-392`), already witnessed by Example 2. -/
theorem prooPhi_not_isUserCollusionResistant : ¬ IsUserCollusionResistant prooPhiMechanism := by
  rw [isUserCollusionResistant_iff]
  intro h
  let p' := Function.update example1Provers 0 ⟨1, 0⟩
  obtain ⟨_, _, _, _, hu0⟩ := example1_brief_intro
  obtain ⟨_, _, hu1, hu_user1, hu_user0⟩ := example2_capacity_misreport
  have hres := h example1Users example1Users example1Provers p' ∅ {0}
    (fun i => by fin_cases i <;> norm_num [example1Users])
    (fun i => by fin_cases i <;> norm_num [example1Users])
    (fun j => by fin_cases j <;> norm_num [example1Provers])
    (fun j => by fin_cases j <;> norm_num [p', example1Provers])
    (fun _ _ => rfl)
    (fun j hj => by
      have hne : j ≠ 0 := by simpa using hj
      simp [p', hne])
    (by
      simp only [Finset.sum_empty, Finset.sum_singleton, zero_add, prooPhiMechanism_run]
      have hc : (example1Provers 0).cost = 0 := by norm_num [example1Provers]
      rw [hc]
      linarith)
  have hle := hres.1 0 (by simp)
  rw [prooPhiMechanism_run, prooPhiMechanism_run] at hle
  linarith

/-! ### Example 3 (`eg:new-user-sybil`, `main.tex:620-629`) and Failure of Definition 6 -/

/-- **Example 3 (`eg:new-user-sybil`, `main.tex:620-629`)**:
On 8 user tasks `(10, 10, 10, 2, 2, 2, 2, 2)` and 3 provers `(4, 0), (2, 2), (2, 9)`:
* Honestly, `\ell = 1`, Prover 1 earns `(2 - 0) * 4 = 8`, and User 0 earns `10 - 2 = 8`.
* When Prover 1 adds 4 Sybil tasks at bid `9`, `\ell' = 2`, 3 of the 4 Sybil tasks are allocated
  at fee `9`, Prover 1 nets `(9 - 0) * 4 - 9 * 3 = 9 > 8`, while User 0's utility drops to
  `10 - 9 = 1 < 8`. -/
theorem example3_user_sybil :
    let users : Fin 8 → ℝ := ![10, 10, 10, 2, 2, 2, 2, 2]
    let provers : Fin 3 → ProverBid := ![⟨4, 0⟩, ⟨2, 2⟩, ⟨2, 9⟩]
    let sybils : Fin 4 → ℝ := fun _ => 9
    let u' := userSybilProfile users sybils
    allocProverCount users provers = 1 ∧
    outcomeProverUtility (prooPhiOutcome users provers) 0 0 = 8 ∧
    outcomeUserUtility (prooPhiOutcome users provers) 0 (users 0) = 8 ∧
    allocProverCount u' provers = 2 ∧
    proverWithUserSybilsUtility (prooPhiOutcome u' provers) 0 0 = 9 ∧
    outcomeUserUtility (prooPhiOutcome u' provers) (Fin.castAdd 4 0) (users 0) = 1 := by
  classical
  let users : Fin 8 → ℝ := ![10, 10, 10, 2, 2, 2, 2, 2]
  let provers : Fin 3 → ProverBid := ![⟨4, 0⟩, ⟨2, 2⟩, ⟨2, 9⟩]
  let sybils : Fin 4 → ℝ := fun _ => 9
  let u' : Fin 12 → ℝ := userSybilProfile users sybils
  have hu_anti : Antitone users := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [users] <;> norm_num
  have hp_mono : Monotone fun k => (provers k).cost := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [provers]; norm_num
  have hc1 : cumCap provers 1 = 4 := by rw [cumCap_eq_of_monotone hp_mono]; decide
  have hc2 : cumCap provers 2 = 6 := by rw [cumCap_eq_of_monotone hp_mono]; decide
  have hℓ₀ : allocProverCount users provers = 1 := by
    rw [allocProverCount_eq_iff_of_pos Nat.one_pos]
    refine ⟨⟨by omega, by omega, ?_⟩, fun hf => ?_⟩
    · rw [costAtRank_eq_of_monotone hp_mono (by omega), hc1,
        feeAtRank_eq_of_antitone hu_anti (by omega)]
      norm_num [provers, users]
    · have hle := hf.2.2
      rw [costAtRank_eq_of_monotone hp_mono (by omega), hc2,
        feeAtRank_eq_of_antitone hu_anti (by omega)] at hle
      norm_num [provers, users] at hle
  -- Explicit values of `u'` on `Fin 12`: indices 0,1,2 have 10; 3..7 have 2; 8,9,10,11 have 9!
  have hu'_val : ∀ x : Fin 12,
      u' x = if x.val < 3 then 10 else if x.val < 8 then 2 else 9 := by
    intro x
    fin_cases x <;> rfl
  -- Exact ranks of key tasks in `u'`:
  -- indices 0,1,2 -> ranks 0,1,2; indices 8,9,10,11 -> ranks 3,4,5,6!
  have hr_u'0 : userRank u' 0 = 0 := by
    rw [userRank_eq_rank, MultiUnit.rank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _; fin_cases x <;> simp [MultiUnit.Beats, hu'_val] <;> norm_num
  have hr_u'8 : userRank u' 8 = 3 := by
    rw [userRank_eq_rank, MultiUnit.rank_def]
    have hfilt : (Finset.univ.filter fun x : Fin 12 => MultiUnit.Beats u' x 8) = {0, 1, 2} := by
      ext x; fin_cases x <;> simp [MultiUnit.Beats, hu'_val] <;> norm_num
    rw [hfilt]; decide
  have hr_u'9 : userRank u' 9 = 4 := by
    rw [userRank_eq_rank, MultiUnit.rank_def]
    have hfilt : (Finset.univ.filter fun x : Fin 12 => MultiUnit.Beats u' x 9) = {0, 1, 2, 8} := by
      ext x; fin_cases x <;> simp [MultiUnit.Beats, hu'_val] <;> norm_num
    rw [hfilt]; decide
  have hr_u'10 : userRank u' 10 = 5 := by
    rw [userRank_eq_rank, MultiUnit.rank_def]
    have hfilt : (Finset.univ.filter fun x : Fin 12 => MultiUnit.Beats u' x 10) =
        {0, 1, 2, 8, 9} := by
      ext x; fin_cases x <;> simp [MultiUnit.Beats, hu'_val] <;> norm_num
    rw [hfilt]; decide
  have hr_u'11 : userRank u' 11 = 6 := by
    rw [userRank_eq_rank, MultiUnit.rank_def]
    have hfilt : (Finset.univ.filter fun x : Fin 12 => MultiUnit.Beats u' x 11) =
        {0, 1, 2, 8, 9, 10} := by
      ext x; fin_cases x <;> simp [MultiUnit.Beats, hu'_val] <;> norm_num
    rw [hfilt]; decide
  have hℓ₁ : allocProverCount u' provers = 2 := by
    rw [allocProverCount_eq_iff_of_pos (by omega)]
    refine ⟨⟨by omega, by omega, ?_⟩, fun hf => ?_⟩
    · rw [costAtRank_eq_of_monotone hp_mono (by omega), hc2, feeAtRank_eq_of_rank hr_u'11,
        hu'_val 11]
      norm_num [provers]
    · have := hf.1; omega
  have hall0 : proverRank provers 0 < allocProverCount users provers := by
    rw [proverRank_eq_val_of_monotone hp_mono, hℓ₀]; omega
  have hall1 : proverRank provers 0 < allocProverCount u' provers := by
    rw [proverRank_eq_val_of_monotone hp_mono, hℓ₁]; omega
  have hsel0 : userRank users 0 < cumCap provers (allocProverCount users provers) := by
    rw [userRank_eq_val_of_antitone hu_anti, hℓ₀, hc1]; omega
  have hsel1 : userRank u' (Fin.castAdd 4 0) < cumCap provers (allocProverCount u' provers) := by
    change userRank u' 0 < cumCap provers (allocProverCount u' provers)
    rw [hr_u'0, hℓ₁, hc2]; omega
  refine ⟨hℓ₀, ?_, ?_, hℓ₁, ?_, ?_⟩
  · rw [prooPhi_proverUtility_of_lt hall0, hℓ₀, costAtRank_eq_of_monotone hp_mono (by omega)]
    norm_num [provers]
  · rw [prooPhi_userUtility_of_selected hsel0, hℓ₀, hc1,
      feeAtRank_eq_of_antitone hu_anti (by omega)]
    norm_num [users]
  · rw [proverWithUserSybilsUtility_eq_sub,
      prooPhi_proverUtility_of_lt hall1, hℓ₁, costAtRank_eq_of_monotone hp_mono (by omega),
      Fin.sum_univ_four]
    have hna0 : Fin.natAdd 8 (0 : Fin 4) = (8 : Fin 12) := rfl
    have hna1 : Fin.natAdd 8 (1 : Fin 4) = (9 : Fin 12) := rfl
    have hna2 : Fin.natAdd 8 (2 : Fin 4) = (10 : Fin 12) := rfl
    have hna3 : Fin.natAdd 8 (3 : Fin 4) = (11 : Fin 12) := rfl
    rw [hna0, hna1, hna2, hna3,
      prooPhi_userPayment_of_selected (by rw [hr_u'8, hℓ₁, hc2]; omega),
      prooPhi_userPayment_of_selected (by rw [hr_u'9, hℓ₁, hc2]; omega),
      prooPhi_userPayment_of_selected (by rw [hr_u'10, hℓ₁, hc2]; omega),
      prooPhi_userPayment_of_not_selected (by rw [hr_u'11, hℓ₁, hc2]; omega),
      hℓ₁, hc2, feeAtRank_eq_of_rank hr_u'11, hu'_val 11]
    norm_num [provers]
  · rw [prooPhi_userUtility_of_selected hsel1, hℓ₁, hc2, feeAtRank_eq_of_rank hr_u'11, hu'_val 11]
    norm_num [users]

/-- Corollary of Example 3: the core $Proo\varphi$ mechanism is NOT user-Sybil-proof in the sense
of Definition 6 (`def:user-sybil-proof`, `main.tex:382-385`). -/
theorem prooPhi_not_isUserSybilProof : ¬ IsUserSybilProof prooPhiMechanism := by
  rw [isUserSybilProof_iff]
  intro h
  let users : Fin 8 → ℝ := ![10, 10, 10, 2, 2, 2, 2, 2]
  let provers : Fin 3 → ProverBid := ![⟨4, 0⟩, ⟨2, 2⟩, ⟨2, 9⟩]
  let sybils : Fin 4 → ℝ := fun _ => 9
  obtain ⟨_, hp0, hu0, _, hp1, hu1⟩ := example3_user_sybil
  have hres := h users provers 0 sybils
    (fun i => by fin_cases i <;> norm_num [users])
    (fun k => by fin_cases k <;> norm_num [provers])
    (fun _ => by norm_num [sybils])
    (by
      rw [prooPhiMechanism_run, prooPhiMechanism_run]
      have hc : (provers 0).cost = 0 := by norm_num [provers]
      rw [hc]
      linarith)
  have hle := hres.1 0
  rw [prooPhiMechanism_run, prooPhiMechanism_run] at hle
  linarith

/-! ### Example 4 (`eg:new-prover-sybil`, `main.tex:652-665`) -/

/-- **Example 4 (`eg:new-prover-sybil`, `main.tex:652-665`)**:
On 8 user tasks `(10, 10, 10, 3, 3, 3, 3, 3)` and 3 provers `(4, 0), (2, 2), (2, 9)`:
* Honestly, `\ell = 1`, Prover 2 (0-indexed `1`) is unallocated (`0` utility), and classical
  social welfare is `33`.
* When Prover 2 splits into `(1, 2)` and `(1, 3)`, `\ell' = 2`, Prover 2's total utility becomes
  `1 > 0`, and classical social welfare strictly increases to `34 > 33`. -/
theorem example4_prover_sybil :
    let users : Fin 8 → ℝ := ![10, 10, 10, 3, 3, 3, 3, 3]
    let provers : Fin 3 → ProverBid := ![⟨4, 0⟩, ⟨2, 2⟩, ⟨2, 9⟩]
    let splits : Fin 2 → ProverBid := ![⟨1, 2⟩, ⟨1, 3⟩]
    let p₁ := proverSybilProfile provers 1 splits
    allocProverCount users provers = 1 ∧
    outcomeProverUtility (prooPhiOutcome users provers) 1 2 = 0 ∧
    socialWelfare users (fun k => (provers k).cost) (prooPhiOutcome users provers) = 33 ∧
    allocProverCount users p₁ = 2 ∧
    proverSybilTotalUtility (prooPhiOutcome users p₁) 2 = 1 ∧
    socialWelfare users (proverSybilTrueCosts provers 1) (prooPhiOutcome users p₁) = 34 := by
  classical
  let users : Fin 8 → ℝ := ![10, 10, 10, 3, 3, 3, 3, 3]
  let provers : Fin 3 → ProverBid := ![⟨4, 0⟩, ⟨2, 2⟩, ⟨2, 9⟩]
  let splits : Fin 2 → ProverBid := ![⟨1, 2⟩, ⟨1, 3⟩]
  let p₁ : Fin (2 + 2) → ProverBid := proverSybilProfile provers 1 splits
  have hu_anti : Antitone users := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [users] <;> norm_num
  have hp_mono : Monotone fun k => (provers k).cost := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [provers]; norm_num
  have hc1 : cumCap provers 1 = 4 := by rw [cumCap_eq_of_monotone hp_mono]; decide
  have hc2 : cumCap provers 2 = 6 := by rw [cumCap_eq_of_monotone hp_mono]; decide
  have hℓ₀ : allocProverCount users provers = 1 := by
    rw [allocProverCount_eq_iff_of_pos Nat.one_pos]
    refine ⟨⟨by omega, by omega, ?_⟩, fun hf => ?_⟩
    · rw [costAtRank_eq_of_monotone hp_mono (by omega), hc1,
        feeAtRank_eq_of_antitone hu_anti (by omega)]
      norm_num [provers, users]
    · have hle := hf.2.2
      rw [costAtRank_eq_of_monotone hp_mono (by omega), hc2,
        feeAtRank_eq_of_antitone hu_anti (by omega)] at hle
      norm_num [provers, users] at hle
  -- `p₁`: index 0 is `(4, 0)`, index 1 is `(2, 9)`, index 2 is `(1, 2)`, index 3 is `(1, 3)`
  have hp₁_vals : p₁ 0 = ⟨4, 0⟩ ∧ p₁ 1 = ⟨2, 9⟩ ∧ p₁ 2 = ⟨1, 2⟩ ∧ p₁ 3 = ⟨1, 3⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl
  have hr0 : proverRank p₁ 0 = 0 := by
    rw [proverRank_eq_rank, MultiUnit.rank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _; fin_cases k <;> simp [MultiUnit.Beats, hp₁_vals]
  have hr2 : proverRank p₁ 2 = 1 := by
    rw [proverRank_eq_rank, MultiUnit.rank_def]
    have hfilt : (Finset.univ.filter fun k : Fin 4 =>
        MultiUnit.Beats (fun x => -(p₁ x).cost) k 2) = {0} := by
      ext k; fin_cases k <;> simp [MultiUnit.Beats, hp₁_vals] <;> norm_num
    rw [hfilt]; simp
  have hr3 : proverRank p₁ 3 = 2 := by
    rw [proverRank_eq_rank, MultiUnit.rank_def]
    have hfilt : (Finset.univ.filter fun k : Fin 4 =>
        MultiUnit.Beats (fun x => -(p₁ x).cost) k 3) = {0, 2} := by
      ext k; fin_cases k <;> simp [MultiUnit.Beats, hp₁_vals] <;> norm_num
    rw [hfilt]; decide
  have hr1 : proverRank p₁ 1 = 3 := by
    rw [proverRank_eq_rank, MultiUnit.rank_def]
    have hfilt : (Finset.univ.filter fun k : Fin 4 =>
        MultiUnit.Beats (fun x => -(p₁ x).cost) k 1) = {0, 2, 3} := by
      ext k; fin_cases k <;> simp [MultiUnit.Beats, hp₁_vals] <;> norm_num
    rw [hfilt]; decide
  have hcum₁2 : cumCap p₁ 2 = 5 := by
    rw [cumCap_eq_sum]
    have hfilt : (Finset.univ.filter fun k : Fin 4 => proverRank p₁ k < 2) = {0, 2} := by
      ext k; fin_cases k <;> simp [hr0, hr1, hr2, hr3]
    rw [hfilt, Finset.sum_pair (by decide), hp₁_vals.1, hp₁_vals.2.2.1]
    rfl
  have hcum₁3 : cumCap p₁ 3 = 6 := by
    rw [cumCap_eq_sum]
    have hfilt : (Finset.univ.filter fun k : Fin 4 => proverRank p₁ k < 3) = {0, 2, 3} := by
      ext k; fin_cases k <;> simp [hr0, hr1, hr2, hr3]
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      hp₁_vals.1, hp₁_vals.2.2.1, hp₁_vals.2.2.2]
    rfl
  have hℓ₁ : allocProverCount users p₁ = 2 := by
    rw [allocProverCount_eq_iff_of_pos (by omega)]
    refine ⟨⟨by omega, by omega, ?_⟩, fun hf => ?_⟩
    · rw [costAtRank_eq_of_rank hr3, hcum₁2, feeAtRank_eq_of_antitone hu_anti (by omega)]
      simp [hp₁_vals, users]
    · have hle := hf.2.2
      rw [costAtRank_eq_of_rank hr1, hcum₁3, feeAtRank_eq_of_antitone hu_anti (by omega)] at hle
      simp [hp₁_vals, users] at hle; linarith
  refine ⟨hℓ₀, ?_, ?_, hℓ₁, ?_, ?_⟩
  · exact prooPhi_proverUtility_of_not_lt
      (by rw [proverRank_eq_val_of_monotone hp_mono, hℓ₀]; omega)
  · rw [socialWelfare_eq_sub]
    have hU : (∑ i : Fin 8, if (prooPhiOutcome users provers).userSelected i then users i else 0) =
        33 := by
      rw [Fin.sum_univ_eight]
      have hs : ∀ i : Fin 8, (prooPhiOutcome users provers).userSelected i = decide (i.val < 4) :=
        fun i => by
          cases h : (prooPhiOutcome users provers).userSelected i
          · have hnot : ¬ userRank users i < cumCap provers (allocProverCount users provers) :=
              fun ht => by rw [prooPhi_userSelected_eq_true_iff.2 ht] at h; exact Bool.noConfusion h
            rw [userRank_eq_val_of_antitone hu_anti, hℓ₀, hc1] at hnot
            symm; simp [hnot]
          · have ht := prooPhi_userSelected_eq_true_iff.1 h
            rw [userRank_eq_val_of_antitone hu_anti, hℓ₀, hc1] at ht
            symm; simp [ht]
      simp only [hs]; norm_num [users]
    have hP : (∑ k : Fin 3, ((prooPhiOutcome users provers).proverAlloc k : ℝ) *
        (provers k).cost) = 0 := by
      rw [Fin.sum_univ_three,
        prooPhi_proverAlloc_of_lt (by rw [proverRank_eq_val_of_monotone hp_mono, hℓ₀]; omega),
        prooPhi_proverAlloc_of_not_lt (by rw [proverRank_eq_val_of_monotone hp_mono, hℓ₀]; omega),
        prooPhi_proverAlloc_of_not_lt (by rw [proverRank_eq_val_of_monotone hp_mono, hℓ₀]; omega)]
      norm_num [provers]
    linarith
  · rw [proverSybilTotalUtility_eq_sum, Fin.sum_univ_two]
    have hna0 : Fin.natAdd 2 (0 : Fin 2) = (2 : Fin 4) := rfl
    have hna1 : Fin.natAdd 2 (1 : Fin 2) = (3 : Fin 4) := rfl
    rw [hna0, hna1,
      prooPhi_proverUtility_of_lt (by rw [hr2, hℓ₁]; omega),
      prooPhi_proverUtility_of_not_lt (by rw [hr3, hℓ₁]; omega),
      hℓ₁, costAtRank_eq_of_rank hr3]
    have hp12 : proverSybilProfile provers 1 splits 2 = ⟨1, 2⟩ := rfl
    rw [hp12, hp₁_vals.2.2.2]
    norm_num
  · rw [socialWelfare_eq_sub]
    have hU : (∑ i : Fin 8, if (prooPhiOutcome users p₁).userSelected i then users i else 0) =
        36 := by
      rw [Fin.sum_univ_eight]
      have hs : ∀ i : Fin 8, (prooPhiOutcome users p₁).userSelected i = decide (i.val < 5) :=
        fun i => by
          cases h : (prooPhiOutcome users p₁).userSelected i
          · have hnot : ¬ userRank users i < cumCap p₁ (allocProverCount users p₁) :=
              fun ht => by rw [prooPhi_userSelected_eq_true_iff.2 ht] at h; exact Bool.noConfusion h
            rw [userRank_eq_val_of_antitone hu_anti, hℓ₁, hcum₁2] at hnot
            symm; simp [hnot]
          · have ht := prooPhi_userSelected_eq_true_iff.1 h
            rw [userRank_eq_val_of_antitone hu_anti, hℓ₁, hcum₁2] at ht
            symm; simp [ht]
      simp only [hs]; norm_num [users]
    have hP : (∑ k : Fin (2 + 2), ((prooPhiOutcome users p₁).proverAlloc k : ℝ) *
        proverSybilTrueCosts provers 1 k) = 2 := by
      rw [Fin.sum_univ_four,
        prooPhi_proverAlloc_of_lt (by rw [hr0, hℓ₁]; omega),
        prooPhi_proverAlloc_of_not_lt (by rw [hr1, hℓ₁]; omega),
        prooPhi_proverAlloc_of_lt (by rw [hr2, hℓ₁]; omega),
        prooPhi_proverAlloc_of_not_lt (by rw [hr3, hℓ₁]; omega),
        hp₁_vals.1, hp₁_vals.2.2.1]
      have htc0 : proverSybilTrueCosts (m := 2) provers 1 0 = 0 := rfl
      have htc2 : proverSybilTrueCosts (m := 2) provers 1 2 = 2 := rfl
      rw [htc0, htc2]
      norm_num
    linarith

/-! ### Joint Non-Vacuity Witness -/

/-- Non-degenerate joint-hypothesis witness confirming that the intended-domain hypotheses of the
headline theorems (positive capacities, nonnegative fees/costs, nontrivial `n = 8, N = 3` market,
unallocated-prover Sybil profit, and refund cap `pBar = 10`) are simultaneously inhabited. -/
theorem nonvacuity_headline_hypotheses :
    ∃ (users : Fin 8 → ℝ) (provers : Fin 3 → ProverBid) (j : Fin 3) (splits : Fin 2 → ProverBid)
      (pBar : ℝ),
      0 ≤ pBar ∧ (∀ i, 0 ≤ users i ∧ users i ≤ pBar) ∧
      (∀ k, 1 ≤ (provers k).capacity ∧ 0 ≤ (provers k).cost) ∧
      allocProverCount users provers ≤ proverRank provers j ∧
      (∑ t : Fin 2, (splits t).capacity) = (provers j).capacity ∧
      outcomeProverUtility (prooPhiOutcome users provers) j (provers j).cost <
        proverSybilTotalUtility (prooPhiOutcome users (proverSybilProfile provers j splits))
          (provers j).cost := by
  let users : Fin 8 → ℝ := ![10, 10, 10, 3, 3, 3, 3, 3]
  let provers : Fin 3 → ProverBid := ![⟨4, 0⟩, ⟨2, 2⟩, ⟨2, 9⟩]
  let splits : Fin 2 → ProverBid := ![⟨1, 2⟩, ⟨1, 3⟩]
  have hp_mono : Monotone fun k => (provers k).cost := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [provers]; norm_num
  obtain ⟨hℓ₀, hu0, _, _, hu1, _⟩ := example4_prover_sybil
  refine ⟨users, provers, 1, splits, 10, by norm_num,
    fun i => by fin_cases i <;> norm_num [users],
    fun k => by fin_cases k <;> norm_num [provers],
    ?_, ?_, ?_⟩
  · rw [hℓ₀, proverRank_eq_val_of_monotone hp_mono]; decide
  · simp [Fin.sum_univ_two, splits, provers]
  · have hc : (provers 1).cost = 2 := by norm_num [provers]
    rw [hc]; linarith

end Papers.arxiv_2404_06495
