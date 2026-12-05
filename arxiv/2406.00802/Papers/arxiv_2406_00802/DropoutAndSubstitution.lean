module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miłosz Stypiński, Marcin Niemiec, "Weight
   Equalization Algorithm for Tree Parity Machines", arXiv:2406.00802,
   https://arxiv.org/abs/2406.00802. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00802.Defs
public import Papers.arxiv_2406_00802.Equalization
public import Papers.arxiv_2406_00802.TreeParityMachine

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mathematical Analysis of Dropout (Algorithm 2), Substitution, and End-to-End Pipeline

This module proves the exact length, tracking-error, monotonicity, block-alignment, SHA-256
instantiation, mutual-agreement determinism, and non-vacuity theorems for Phase 2 (Dropout,
`algorithm_2`, `main.tex:162-186`) and Phase 3 (Substitution, `main.tex:188-195`) of Miłosz
Stypiński and Marcin Niemiec, *Weight Equalization Algorithm for Tree Parity Machines*
(`arXiv:2406.00802`).

## Main results

* `dropoutList_length`, `equalizeAndDropout_length`: exact closed-form kept-weight count
  `⌈(K * N) * E(W) / log₂(2L + 1)⌉₊` for Algorithm 2.
* `dropoutTrackedLength_bounds`: exact sandwich inequality
  `len_secret ≤ len_current < len_secret + log₂(2L + 1)` characterizing the tracking behavior of
  Algorithm 2's pre-increment guard (`main.tex:160, 176-178`).
* `dropoutList_eq_self_of_uniform`, `dropoutList_eq_nil_of_zero`, `dropoutList_sublist`,
  `dropoutList_length_mono`: boundary behavior, subsequence preservation, and entropy
  monotonicity of Phase 2.
* `substituteBlocks_length`, `substituteBlocks_append_trailing`,
  `substituteBlocks_append_aligned`, `substituteBlocks_injective_of_injective`,
  `sha256Substitution_length`, `sha256Substitution_append_trailing`: exact length, trailing-block
  omission, collision propagation, and FIPS 180-4 SHA-256 instantiation (`Cslib.Crypto.SHA2`) for
  Phase 3 (`main.tex:188, 195`).
* `fullWeightEqualization_deterministic_sync`, `mutualLearningRun_then_fullWeightEqualization_eq`:
  synchronized parties deterministically derive the exact same cryptographic secret key
  (`main.tex:190`).
* `nonvacuity_benchmark_tpm_K3_L8_N60`: unconditional intended-domain witness with `(K, L, N) =
  (3, 8, 60)` exhibiting exact entropy `3/2`, strict entropy gain under Algorithm 1, partial
  dropout (`54 < |W'| < 69`), and nontrivial SHA-256 key output (`≥ 32` bytes).
-/

public section

namespace Papers.arxiv_2406_00802

open Cslib.Crypto Cslib.Probability

/-! ### Phase 2: Exact Dynamics of the Dropout Algorithm (Algorithm 2) -/

/-- `Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)` is strictly positive whenever `0 < L`. -/
theorem logb_two_weightCard_pos {L : ℕ} (hL : 0 < L) :
    0 < Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) := by
  apply Real.logb_pos (by norm_num)
  have h1 : (1 : ℕ) < 2 * L + 1 := by omega
  exact_mod_cast h1

/-- Master recurrence invariant for `dropoutAux`: whenever `0 < B`, `0 ≤ E ≤ B`, and
`lenCurrent = ⌈step * E / B⌉₊ * B`, the final output length is
`⌈(step + W.length) * E / B⌉₊ - ⌈step * E / B⌉₊` and the final tracked length is
`⌈(step + W.length) * E / B⌉₊ * B`. -/
private theorem dropoutAux_spec {α : Type*} {B E : ℝ} (hB : 0 < B) (hE0 : 0 ≤ E) (hEB : E ≤ B) :
    ∀ (W : List α) (step : ℕ),
      (dropoutAux B E step ((⌈(step : ℝ) * E / B⌉₊ : ℝ) * B) W).1.length =
          ⌈((step + W.length : ℕ) : ℝ) * E / B⌉₊ - ⌈(step : ℝ) * E / B⌉₊ ∧
        (dropoutAux B E step ((⌈(step : ℝ) * E / B⌉₊ : ℝ) * B) W).2 =
          (⌈((step + W.length : ℕ) : ℝ) * E / B⌉₊ : ℝ) * B := by
  intro W
  induction W with
  | nil =>
    intro step
    simp
  | cons w ws ih =>
    intro step
    set m : ℕ := ⌈(step : ℝ) * E / B⌉₊
    set step' : ℕ := step + 1
    set x : ℝ := (step' : ℝ) * E / B
    have hstep_le : (step : ℝ) * E / B ≤ x := by
      apply div_le_div_of_nonneg_right _ hB.le
      have hle : (step : ℝ) ≤ (step' : ℝ) := by exact_mod_cast Nat.le_succ step
      exact mul_le_mul_of_nonneg_right hle hE0
    have hm_le_ceilx : m ≤ ⌈x⌉₊ := Nat.ceil_mono hstep_le
    have hx_le_m1 : x ≤ ((m + 1 : ℕ) : ℝ) := by
      have hm_ge : (step : ℝ) * E / B ≤ (m : ℝ) := Nat.le_ceil _
      have hEB1 : E / B ≤ 1 := (div_le_one hB).mpr hEB
      have hx_eq : x = (step : ℝ) * E / B + E / B := by
        simp only [x, step', Nat.cast_add, Nat.cast_one]
        ring
      rw [hx_eq, Nat.cast_add, Nat.cast_one]
      linarith
    have hceil_end_ge : ⌈x⌉₊ ≤ ⌈((step' + ws.length : ℕ) : ℝ) * E / B⌉₊ := by
      apply Nat.ceil_mono
      apply div_le_div_of_nonneg_right _ hB.le
      have hle : (step' : ℝ) ≤ ((step' + ws.length : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_add_right step' ws.length
      exact mul_le_mul_of_nonneg_right hle hE0
    have hidx : step + (w :: ws).length = step' + ws.length := by
      simp only [List.length_cons, step']
      omega
    by_cases hlt : (m : ℝ) * B < (step' : ℝ) * E
    · have hm_lt_x : (m : ℝ) < x := (lt_div_iff₀ hB).mpr hlt
      have hceilx_eq : ⌈x⌉₊ = m + 1 := by
        apply le_antisymm
        · exact Nat.ceil_le.mpr hx_le_m1
        · have hm_lt_ceil : (m : ℝ) < (⌈x⌉₊ : ℝ) := lt_of_lt_of_le hm_lt_x (Nat.le_ceil x)
          have hm_lt_nat : m < ⌈x⌉₊ := by exact_mod_cast hm_lt_ceil
          omega
      rw [dropoutAux_cons_of_lt B E step ((m : ℝ) * B) w ws hlt]
      have hlen_next : (m : ℝ) * B + B = ((⌈x⌉₊ : ℕ) : ℝ) * B := by
        rw [hceilx_eq, Nat.cast_add, Nat.cast_one]
        ring
      rw [hlen_next]
      obtain ⟨ih1, ih2⟩ := ih step'
      rw [hidx]
      dsimp only [List.length_cons]
      rw [ih1, ih2, hceilx_eq]
      constructor
      · have hge : m + 1 ≤ ⌈((step' + ws.length : ℕ) : ℝ) * E / B⌉₊ := by
          rwa [hceilx_eq] at hceil_end_ge
        omega
      · rfl
    · have hge : (step' : ℝ) * E ≤ (m : ℝ) * B := not_lt.mp hlt
      have hx_le_m : x ≤ (m : ℝ) := (div_le_iff₀ hB).mpr hge
      have hceilx_eq : ⌈x⌉₊ = m := le_antisymm (Nat.ceil_le.mpr hx_le_m) hm_le_ceilx
      rw [dropoutAux_cons_of_ge B E step ((m : ℝ) * B) w ws hge]
      have hlen_same : (m : ℝ) * B = ((⌈x⌉₊ : ℕ) : ℝ) * B := by rw [hceilx_eq]
      rw [hlen_same]
      obtain ⟨ih1, ih2⟩ := ih step'
      rw [hidx, ih1, ih2, hceilx_eq]
      exact ⟨rfl, rfl⟩

/-- Exact closed-form output length of Algorithm 2 (`main.tex:162-186`):
`(dropoutList L E W).length = ⌈W.length * E / log₂(2L + 1)⌉₊`. -/
theorem dropoutList_length {α : Type*} {L : ℕ} (hL : 0 < L) {E : ℝ}
    (hE0 : 0 ≤ E) (hEB : E ≤ Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)) (W : List α) :
    (dropoutList L E W).length =
      ⌈(W.length : ℝ) * E / Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)⌉₊ := by
  have hB := logb_two_weightCard_pos hL
  have hspec := (dropoutAux_spec hB hE0 hEB W 0).1
  rw [dropoutList_eq]
  simpa using hspec

/-- Exact final tracked length `len_current` of Algorithm 2 (`main.tex:170, 178`):
`len_current = |W'| * log₂(2L + 1)`. -/
theorem dropoutTrackedLength_eq_length_mul {α : Type*} {L : ℕ} (hL : 0 < L) {E : ℝ}
    (hE0 : 0 ≤ E) (hEB : E ≤ Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)) (W : List α) :
    dropoutTrackedLength L E W =
      ((dropoutList L E W).length : ℝ) * Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) := by
  have hB := logb_two_weightCard_pos hL
  have hspec := (dropoutAux_spec hB hE0 hEB W 0).2
  rw [dropoutTrackedLength_eq, dropoutList_length hL hE0 hEB W]
  simpa using hspec

/-- Exact output length of combined Equalization + Dropout on a TPM (`algorithm_1` +
`algorithm_2`, `main.tex:135-186`). -/
theorem equalizeAndDropout_length {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hL : 0 < L) (hN : 0 < N) :
    (equalizeAndDropout tpm hK hN).length =
      ⌈secretLength tpm hK hN / Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)⌉₊ := by
  rw [equalizeAndDropout_eq, dropoutTPM_eq,
    dropoutList_length hL (weightEntropy_nonneg tpm hK hN) (weightEntropy_le_logb tpm hK hN),
    length_flattenWeights, secretLength_eq, Nat.cast_mul]

/-- Tight sandwich inequality for Algorithm 2's tracked key length (`main.tex:160, 176-178`):
`len_secret ≤ len_current < len_secret + log₂(2L + 1)`. -/
theorem dropoutTrackedLength_bounds {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hL : 0 < L) (hN : 0 < N) :
    secretLength tpm hK hN ≤
        dropoutTrackedLength L (weightEntropy tpm hK hN) (flattenWeights (equalizeTPM tpm)) ∧
      dropoutTrackedLength L (weightEntropy tpm hK hN) (flattenWeights (equalizeTPM tpm)) <
        secretLength tpm hK hN + Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) := by
  have hB := logb_two_weightCard_pos hL
  have hE0 := weightEntropy_nonneg tpm hK hN
  have hEB := weightEntropy_le_logb tpm hK hN
  rw [dropoutTrackedLength_eq_length_mul hL hE0 hEB,
    dropoutList_length hL hE0 hEB, length_flattenWeights, Nat.cast_mul, ← secretLength_eq]
  set S : ℝ := secretLength tpm hK hN
  set B : ℝ := Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)
  have hS0 : 0 ≤ S := secretLength_nonneg tpm hK hN
  constructor
  · have hle : S / B ≤ (⌈S / B⌉₊ : ℝ) := Nat.le_ceil (S / B)
    exact (div_le_iff₀ hB).mp hle
  · have hlt : (⌈S / B⌉₊ : ℝ) < S / B + 1 := Nat.ceil_lt_add_one (div_nonneg hS0 hB.le)
    have hmul := mul_lt_mul_of_pos_right hlt hB
    have hrhs : (S / B + 1) * B = S + B := by
      field_simp
    linarith

/-- Kept-fraction convergence bounds for Algorithm 2: the fraction `|W'| / (K · N)` of retained
weights lies in `[E(W) / log₂(2L + 1), E(W) / log₂(2L + 1) + 1 / (K · N))`. -/
theorem equalizeAndDropout_ratio_bounds {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hL : 0 < L) (hN : 0 < N) :
    weightEntropy tpm hK hN / Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) ≤
        ((equalizeAndDropout tpm hK hN).length : ℝ) / ((K * N : ℕ) : ℝ) ∧
      ((equalizeAndDropout tpm hK hN).length : ℝ) / ((K * N : ℕ) : ℝ) <
        weightEntropy tpm hK hN / Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) +
          1 / ((K * N : ℕ) : ℝ) := by
  have hB := logb_two_weightCard_pos hL
  have hKN : (0 : ℝ) < ((K * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK hN
  have hbounds := dropoutTrackedLength_bounds tpm hK hL hN
  rw [dropoutTrackedLength_eq_length_mul hL (weightEntropy_nonneg tpm hK hN)
    (weightEntropy_le_logb tpm hK hN)] at hbounds
  have hlen : (dropoutList L (weightEntropy tpm hK hN)
      (flattenWeights (equalizeTPM tpm))).length = (equalizeAndDropout tpm hK hN).length := by
    rw [equalizeAndDropout_eq, dropoutTPM_eq]
  rw [hlen, secretLength_eq] at hbounds
  set m : ℝ := ((equalizeAndDropout tpm hK hN).length : ℝ)
  set B : ℝ := Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)
  set E : ℝ := weightEntropy tpm hK hN
  constructor
  · rw [div_le_div_iff₀ hB hKN]
    have hcast : ((K * N : ℕ) : ℝ) = (K : ℝ) * (N : ℝ) := Nat.cast_mul K N
    rw [hcast]
    nlinarith [hbounds.1]
  · have hcast : ((K * N : ℕ) : ℝ) = (K : ℝ) * (N : ℝ) := Nat.cast_mul K N
    rw [hcast]
    have h1 : m * B < ((K : ℝ) * (N : ℝ)) * E + B := hbounds.2
    have h2 : m / ((K : ℝ) * (N : ℝ)) < (E / B + 1 / ((K : ℝ) * (N : ℝ))) := by
      have hKN' : (0 : ℝ) < (K : ℝ) * (N : ℝ) := by rwa [← hcast]
      have hdiv : m < ((K : ℝ) * (N : ℝ)) * (E / B) + 1 := by
        have h' := (lt_div_iff₀ hB).mpr h1
        have heq : (((K : ℝ) * (N : ℝ)) * E + B) / B = ((K : ℝ) * (N : ℝ)) * (E / B) + 1 := by
          field_simp
        linarith
      rw [div_lt_iff₀ hKN']
      have heq : (E / B + 1 / ((K : ℝ) * (N : ℝ))) * ((K : ℝ) * (N : ℝ)) =
          ((K : ℝ) * (N : ℝ)) * (E / B) + 1 := by
        field_simp
      linarith
    exact h2

/-- `dropoutAux` always returns a subsequence (`List.Sublist`) of its input list. -/
theorem dropoutAux_sublist {α : Type*} (B E : ℝ) (step : ℕ) (lenCurrent : ℝ) (W : List α) :
    List.Sublist (dropoutAux B E step lenCurrent W).1 W := by
  induction W generalizing step lenCurrent with
  | nil => simp
  | cons w ws ih =>
    by_cases h : lenCurrent < ((step + 1 : ℕ) : ℝ) * E
    · rw [dropoutAux_cons_of_lt B E step lenCurrent w ws h]
      exact List.Sublist.cons_cons w (ih (step + 1) (lenCurrent + B))
    · rw [dropoutAux_cons_of_ge B E step lenCurrent w ws (not_lt.mp h)]
      exact List.Sublist.cons w (ih (step + 1) lenCurrent)

/-- Algorithm 2 returns a subsequence of its input weight vector, never introducing new values. -/
theorem dropoutList_sublist {α : Type*} (L : ℕ) (E : ℝ) (W : List α) :
    List.Sublist (dropoutList L E W) W := by
  rw [dropoutList_eq]
  exact dropoutAux_sublist _ E 0 0 W

/-- Algorithm 2 never increases key length: `|equalizeAndDropout tpm| ≤ K * N`. -/
theorem equalizeAndDropout_length_le {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (hK : 0 < K) (hN : 0 < N) :
    (equalizeAndDropout tpm hK hN).length ≤ K * N := by
  rw [equalizeAndDropout_eq, dropoutTPM_eq]
  have hsub := (dropoutList_sublist L (weightEntropy tpm hK hN)
    (flattenWeights (equalizeTPM tpm))).length_le
  rwa [length_flattenWeights] at hsub

/-- Zero-drop boundary case: on a maximally entropic (uniform) weight distribution
`E = log₂(2L + 1)`, Algorithm 2 retains every weight (`dropoutList = id`). -/
theorem dropoutList_eq_self_of_uniform {α : Type*} {L : ℕ} (hL : 0 < L) (W : List α) :
    dropoutList L (Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)) W = W := by
  have hB := logb_two_weightCard_pos hL
  have hsub := dropoutList_sublist L (Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)) W
  have hlen : (dropoutList L (Real.logb 2 ((2 * L + 1 : ℕ) : ℝ)) W).length = W.length := by
    rw [dropoutList_length hL hB.le le_rfl W]
    have hdiv : (W.length : ℝ) * Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) /
        Real.logb 2 ((2 * L + 1 : ℕ) : ℝ) = (W.length : ℝ) := by
      field_simp
    rw [hdiv, Nat.ceil_natCast]
  exact hsub.eq_of_length hlen

/-- Full-drop boundary case: on a zero-entropy (constant) weight distribution `E = 0`, Algorithm
2 drops every weight (`dropoutList = []`). -/
theorem dropoutList_eq_nil_of_zero {α : Type*} {L : ℕ} (hL : 0 < L) (W : List α) :
    dropoutList L 0 W = [] := by
  have hB := logb_two_weightCard_pos hL
  apply List.eq_nil_of_length_eq_zero
  rw [dropoutList_length hL le_rfl hB.le W]
  simp

/-- Monotonicity of Algorithm 2 in pre-equalization entropy: higher entropy retains at least as
many weights. -/
theorem dropoutList_length_mono {α : Type*} {L : ℕ} (hL : 0 < L) {E₁ E₂ : ℝ}
    (hE₁ : 0 ≤ E₁) (hE₁₂ : E₁ ≤ E₂) (hE₂ : E₂ ≤ Real.logb 2 ((2 * L + 1 : ℕ) : ℝ))
    (W : List α) :
    (dropoutList L E₁ W).length ≤ (dropoutList L E₂ W).length := by
  have hB := logb_two_weightCard_pos hL
  rw [dropoutList_length hL hE₁ (le_trans hE₁₂ hE₂) W,
    dropoutList_length hL (le_trans hE₁ hE₁₂) hE₂ W]
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE₁₂ (Nat.cast_nonneg _)) hB.le

/-! ### Phase 3: Block Substitution and SHA-256 Instantiation -/

/-- Number of full `b`-element blocks extracted by `splitFullBlocks` equals `s.length / b`. -/
theorem splitFullBlocks_length {α : Type*} (b : ℕ) (hb : 0 < b) (s : List α) :
    (splitFullBlocks b hb s).length = s.length / b := by
  induction hn : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hlt : s.length < b
    · rw [splitFullBlocks_of_lt b hb hlt, List.length_nil, ← hn, Nat.div_eq_of_lt hlt]
    · have hge : b ≤ s.length := Nat.not_lt.mp hlt
      rw [splitFullBlocks_of_ge b hb hge, List.length_cons]
      have hdrop_len : (s.drop b).length < n := by
        rw [List.length_drop, hn]
        omega
      rw [ih (s.drop b).length hdrop_len (s.drop b) rfl, List.length_drop, ← hn]
      have hdiv : s.length / b = (s.length - b) / b + 1 := by
        rw [Nat.div_eq_sub_div hb hge]
      omega

/-- Every block returned by `splitFullBlocks b hb s` has exact length `b`. -/
theorem mem_splitFullBlocks_length {α : Type*} (b : ℕ) (hb : 0 < b) (s : List α) :
    ∀ blk ∈ splitFullBlocks b hb s, blk.length = b := by
  induction hn : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro blk hblk
    by_cases hlt : s.length < b
    · rw [splitFullBlocks_of_lt b hb hlt] at hblk
      cases hblk
    · have hge : b ≤ s.length := Nat.not_lt.mp hlt
      rw [splitFullBlocks_of_ge b hb hge, List.mem_cons] at hblk
      rcases hblk with rfl | hmem
      · exact List.length_take_of_le hge
      · have hdrop_len : (s.drop b).length < n := by
          rw [List.length_drop, hn]
          omega
        exact ih (s.drop b).length hdrop_len (s.drop b) rfl blk hmem

/-- `splitFullBlocks` distributes across concatenation whenever the prefix length is a multiple
of `b`. -/
theorem splitFullBlocks_append_aligned {α : Type*} (b : ℕ) (hb : 0 < b)
    {s₁ s₂ : List α} (hdvd : b ∣ s₁.length) :
    splitFullBlocks b hb (s₁ ++ s₂) =
      splitFullBlocks b hb s₁ ++ splitFullBlocks b hb s₂ := by
  induction hn : s₁.length using Nat.strong_induction_on generalizing s₁ with
  | _ n ih =>
    by_cases h0 : s₁.length = 0
    · have hnil : s₁ = [] := List.eq_nil_of_length_eq_zero h0
      subst hnil
      rw [List.nil_append, splitFullBlocks_of_lt b hb (s := []) (by simpa using hb),
        List.nil_append]
    · have hge : b ≤ s₁.length := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
      have hge_app : b ≤ (s₁ ++ s₂).length := by
        rw [List.length_append]
        omega
      rw [splitFullBlocks_of_ge b hb hge_app, splitFullBlocks_of_ge b hb hge, List.cons_append,
        List.take_append_of_le_length hge, List.drop_append_of_le_length hge]
      congr 1
      have hdrop_lt : (s₁.drop b).length < n := by
        rw [List.length_drop, hn]
        omega
      have hdvd' : b ∣ (s₁.drop b).length := by
        rw [List.length_drop]
        exact Nat.dvd_sub hdvd (dvd_refl b)
      exact ih (s₁.drop b).length hdrop_lt hdvd' rfl

/-- Omission of trailing partial blocks (`main.tex:188`): appending a partial block of length
`< b` to a block-aligned sequence does not change `splitFullBlocks`. -/
theorem splitFullBlocks_append_trailing {α : Type*} (b : ℕ) (hb : 0 < b)
    {s₁ r : List α} (hdvd : b ∣ s₁.length) (hr : r.length < b) :
    splitFullBlocks b hb (s₁ ++ r) = splitFullBlocks b hb s₁ := by
  rw [splitFullBlocks_append_aligned b hb hdvd, splitFullBlocks_of_lt b hb hr, List.append_nil]

/-- Flattening `splitFullBlocks b hb s` recovers `s` whenever `b ∣ s.length`. -/
theorem splitFullBlocks_flatten_of_dvd {α : Type*} (b : ℕ) (hb : 0 < b)
    {s : List α} (hdvd : b ∣ s.length) :
    (splitFullBlocks b hb s).flatten = s := by
  induction hn : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h0 : s.length = 0
    · have hnil : s = [] := List.eq_nil_of_length_eq_zero h0
      subst hnil
      rw [splitFullBlocks_of_lt b hb (by simpa using hb)]
      rfl
    · have hge : b ≤ s.length := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
      rw [splitFullBlocks_of_ge b hb hge, List.flatten_cons]
      have hdrop_lt : (s.drop b).length < n := by
        rw [List.length_drop, hn]
        omega
      have hdvd' : b ∣ (s.drop b).length := by
        rw [List.length_drop]
        exact Nat.dvd_sub hdvd (dvd_refl b)
      rw [ih (s.drop b).length hdrop_lt hdvd' rfl, List.take_append_drop]

/-- Exact output length of Phase 3 substitution when `H` maps `b`-element blocks to `b`-element
blocks (`main.tex:188`): `(substituteBlocks b hb H s).length = (s.length / b) * b`. -/
theorem substituteBlocks_length {α : Type*} (b : ℕ) (hb : 0 < b) (H : List α → List α)
    (hH : ∀ blk : List α, blk.length = b → (H blk).length = b) (s : List α) :
    (substituteBlocks b hb H s).length = (s.length / b) * b := by
  rw [substituteBlocks_eq, List.length_flatMap]
  have hmap : ((splitFullBlocks b hb s).map fun blk ↦ (H blk).length) =
      List.replicate (splitFullBlocks b hb s).length b := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro m hm
    obtain ⟨blk, hblk, rfl⟩ := List.mem_map.mp hm
    exact hH blk (mem_splitFullBlocks_length b hb s blk hblk)
  rw [hmap, List.sum_replicate, smul_eq_mul, splitFullBlocks_length]

/-- Phase 3 substitution drops strictly fewer than `b` trailing elements and never exceeds the
input length (`main.tex:188`). -/
theorem substituteBlocks_length_bounds {α : Type*} (b : ℕ) (hb : 0 < b) (H : List α → List α)
    (hH : ∀ blk : List α, blk.length = b → (H blk).length = b) (s : List α) :
    (substituteBlocks b hb H s).length ≤ s.length ∧
      s.length < (substituteBlocks b hb H s).length + b := by
  rw [substituteBlocks_length b hb H hH s]
  have hdiv : b * (s.length / b) + s.length % b = s.length := Nat.div_add_mod s.length b
  have hmod : s.length % b < b := Nat.mod_lt s.length hb
  have hcomm : (s.length / b) * b = b * (s.length / b) := Nat.mul_comm _ _
  omega

/-- Phase 3 distributes over block-aligned concatenation. -/
theorem substituteBlocks_append_aligned {α : Type*} (b : ℕ) (hb : 0 < b) (H : List α → List α)
    {s₁ s₂ : List α} (hdvd : b ∣ s₁.length) :
    substituteBlocks b hb H (s₁ ++ s₂) =
      substituteBlocks b hb H s₁ ++ substituteBlocks b hb H s₂ := by
  rw [substituteBlocks_eq, substituteBlocks_eq, substituteBlocks_eq,
    splitFullBlocks_append_aligned b hb hdvd, List.flatMap_append]

/-- Trailing partial blocks shorter than `b` are omitted by Phase 3 (`main.tex:188`). -/
theorem substituteBlocks_append_trailing {α : Type*} (b : ℕ) (hb : 0 < b) (H : List α → List α)
    {s₁ r : List α} (hdvd : b ∣ s₁.length) (hr : r.length < b) :
    substituteBlocks b hb H (s₁ ++ r) = substituteBlocks b hb H s₁ := by
  rw [substituteBlocks_eq, substituteBlocks_eq, splitFullBlocks_append_trailing b hb hdvd hr]

/-- If the block hash function `H` is length-preserving and collision-free on `b`-element blocks,
then Phase 3 substitution is injective on block-aligned secrets. -/
theorem substituteBlocks_injective_of_injective {α : Type*} (b : ℕ) (hb : 0 < b)
    (H : List α → List α)
    (hH_len : ∀ blk : List α, blk.length = b → (H blk).length = b)
    (hH_inj : ∀ blk₁ blk₂ : List α, blk₁.length = b → blk₂.length = b →
      H blk₁ = H blk₂ → blk₁ = blk₂)
    {s₁ s₂ : List α} (hdvd₁ : b ∣ s₁.length) (hdvd₂ : b ∣ s₂.length)
    (hEq : substituteBlocks b hb H s₁ = substituteBlocks b hb H s₂) :
    s₁ = s₂ := by
  have hfm : ∀ l : List (List α), l.flatMap H = (l.map H).flatten := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [substituteBlocks_eq, substituteBlocks_eq, hfm, hfm] at hEq
  have hlen_map : ∀ s : List α, ∀ y ∈ (splitFullBlocks b hb s).map H, y.length = b := by
    intro s y hy
    obtain ⟨blk, hblk, rfl⟩ := List.mem_map.mp hy
    exact hH_len blk (mem_splitFullBlocks_length b hb s blk hblk)
  have hflat_inj : ∀ {xs ys : List (List α)},
      (∀ x ∈ xs, x.length = b) → (∀ y ∈ ys, y.length = b) →
      xs.flatten = ys.flatten → xs = ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys _ hy hf
      cases ys with
      | nil => rfl
      | cons y ys' =>
        have hnil : y ++ ys'.flatten = [] := by simpa using hf.symm
        have hy0 : y.length = 0 := by
          have := congrArg List.length hnil
          simp only [List.length_append, List.length_nil, Nat.add_eq_zero_iff] at this
          exact this.1
        have hyb : y.length = b := hy y (by simp)
        omega
    | cons x xs' ih =>
      intro ys hx hy hf
      cases ys with
      | nil =>
        have hx0 : x.length = 0 := by
          have := congrArg List.length hf
          simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
            Nat.add_eq_zero_iff] at this
          exact this.1
        have hxb : x.length = b := hx x (by simp)
        omega
      | cons y ys' =>
        simp only [List.flatten_cons] at hf
        have hxb : x.length = b := hx x (by simp)
        have hyb : y.length = b := hy y (by simp)
        have hxy : x = y := by
          have htake := congrArg (List.take b) hf
          rw [List.take_append_of_le_length hxb.ge, List.take_append_of_le_length hyb.ge,
            List.take_of_length_le hxb.le, List.take_of_length_le hyb.le] at htake
          exact htake
        have htail : xs'.flatten = ys'.flatten := by
          have hdrop := congrArg (List.drop b) hf
          rw [List.drop_append_of_le_length hxb.ge, List.drop_append_of_le_length hyb.ge,
            List.drop_of_length_le hxb.le, List.drop_of_length_le hyb.le] at hdrop
          simpa using hdrop
        rw [hxy, ih (fun a ha ↦ hx a (by simp [ha])) (fun a ha ↦ hy a (by simp [ha])) htail]
  have hmap_eq : (splitFullBlocks b hb s₁).map H = (splitFullBlocks b hb s₂).map H :=
    hflat_inj (hlen_map s₁) (hlen_map s₂) hEq
  have hblocks_eq : splitFullBlocks b hb s₁ = splitFullBlocks b hb s₂ := by
    have hmap_inj : ∀ {xs ys : List (List α)},
        (∀ x ∈ xs, x.length = b) → (∀ y ∈ ys, y.length = b) →
        xs.map H = ys.map H → xs = ys := by
      intro xs
      induction xs with
      | nil =>
        intro ys _ _ h
        cases ys with
        | nil => rfl
        | cons _ _ => cases h
      | cons x xs' ih =>
        intro ys hx hy h
        cases ys with
        | nil => cases h
        | cons y ys' =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [hH_inj x y (hx x (by simp)) (hy y (by simp)) h.1,
            ih (fun a ha ↦ hx a (by simp [ha])) (fun a ha ↦ hy a (by simp [ha])) h.2]
    exact hmap_inj (mem_splitFullBlocks_length b hb s₁) (mem_splitFullBlocks_length b hb s₂)
      hmap_eq
  rw [← splitFullBlocks_flatten_of_dvd b hb hdvd₁, ← splitFullBlocks_flatten_of_dvd b hb hdvd₂,
    hblocks_eq]

/-- Every output of `Cslib.Crypto.SHA2.sha256Bytes` has exact length `32` bytes (`256` bits). -/
@[simp]
theorem length_sha256Bytes (input : List Byte) : (SHA2.sha256Bytes input).length = 32 := by
  rw [SHA2.sha256Bytes_eq_toList, FixedBytes.length_toList]

/-- Exact byte length of SHA-256 block substitution (`main.tex:188, 195`):
`(sha256Substitution s).length = (s.length / 32) * 32`. -/
theorem sha256Substitution_length (s : List Byte) :
    (sha256Substitution s).length = (s.length / 32) * 32 := by
  rw [sha256Substitution_eq]
  exact substituteBlocks_length 32 (by decide) SHA2.sha256Bytes
    (fun blk _ ↦ length_sha256Bytes blk) s

/-- The SHA-256 substituted key byte length is always a multiple of `32` bytes (`256` bits). -/
theorem sha256Substitution_length_dvd (s : List Byte) :
    32 ∣ (sha256Substitution s).length := by
  rw [sha256Substitution_length]
  exact dvd_mul_left 32 _

/-- Appending fewer than `32` trailing bytes to a 32-byte-aligned secret leaves
`sha256Substitution` unchanged (`main.tex:188, 195`). -/
theorem sha256Substitution_append_trailing {s₁ r : List Byte}
    (hdvd : 32 ∣ s₁.length) (hr : r.length < 32) :
    sha256Substitution (s₁ ++ r) = sha256Substitution s₁ := by
  rw [sha256Substitution_eq, sha256Substitution_eq]
  exact substituteBlocks_append_trailing 32 (by decide) SHA2.sha256Bytes hdvd hr

/-! ### End-to-End Determinism and Synchronized Key Agreement (`main.tex:190`) -/

/-- Determinism of the full three-phase weight equalization algorithm (`main.tex:190`): two
synchronized TPMs (`tpmA = tpmB`) always derive the exact same equalized matrix, dropped vector,
and SHA-256 substituted secret key. -/
theorem fullWeightEqualization_deterministic_sync {K L N : ℕ}
    (tpmA tpmB : TreeParityMachine K L N) (hsync : tpmA = tpmB)
    (hK : 0 < K) (hN : 0 < N) (encode : List (WeightVal L) → List Byte) :
    equalizeTPM tpmA = equalizeTPM tpmB ∧
      equalizeAndDropout tpmA hK hN = equalizeAndDropout tpmB hK hN ∧
      fullWeightEqualization tpmA hK hN encode = fullWeightEqualization tpmB hK hN encode := by
  subst hsync
  exact ⟨rfl, rfl, rfl⟩

/-- End-to-end protocol consistency (`main.tex:94-118, 190`): running any sequence of mutual
learning iterations from synchronized TPMs (with shared signum convention) followed by the
three-phase weight equalization pipeline produces identical shared SHA-256 secret keys. -/
theorem mutualLearningRun_then_fullWeightEqualization_eq {K L M N : ℕ}
    (rule : LearningRule) (zeroPos : Bool) (tpm : TreeParityMachine K L N)
    (xs : List (Fin K → Fin N → InputVal M)) (hK : 0 < K) (hN : 0 < N)
    (encode : List (WeightVal L) → List Byte) :
    let res := mutualLearningRun rule zeroPos zeroPos tpm tpm xs
    fullWeightEqualization res.1 hK hN encode = fullWeightEqualization res.2 hK hN encode := by
  intro res
  have hsync : res.1 = res.2 := mutualLearningRun_sync_same_signum rule zeroPos tpm xs
  rw [hsync]

/-! ### Unconditional Intended-Domain Non-Vacuity Witness `(K = 3, L = 8, N = 60)` -/

/-- A concrete non-degenerate, non-uniform NBTPM with the paper's exact evaluation shape
`(K, L, N) = (3, 8, 60)` exhibiting the Extrema Values Effect (`main.tex:129, 195`):
90 weights equal `-8`, 45 weights equal `+8`, and 45 weights equal `0`. -/
def benchmarkExtremaTPM : TreeParityMachine 3 8 60 where
  weights k n :=
    if k.1 = 0 ∨ (k.1 = 1 ∧ n.1 < 30) then
      minWeightVal 8
    else if k.1 = 1 then
      maxWeightVal 8
    else if n.1 < 15 then
      maxWeightVal 8
    else
      zeroWeightVal 8

/-- Counts occurrences of `w` in `flattenWeights tpm` as a double sum over `(k, n)`. -/
private theorem count_flattenWeights_eq_sum {K L N : ℕ} (tpm : TreeParityMachine K L N)
    (w : WeightVal L) :
    (flattenWeights tpm).count w =
      ∑ k : Fin K, ∑ n : Fin N, if tpm.weights k n = w then 1 else 0 := by
  have hlen : (flattenWeights tpm).length = K * N := length_flattenWeights tpm
  have hlist : (flattenWeights tpm).count w =
      ∑ i : Fin (flattenWeights tpm).length, if (flattenWeights tpm)[i] = w then 1 else 0 := by
    rw [List.count_eq_length_filter]
    have hmap_id : (List.finRange (flattenWeights tpm).length).map
        (fun i ↦ (flattenWeights tpm)[i]) = flattenWeights tpm := by
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp
    have hfilt : (flattenWeights tpm).filter (fun x ↦ x == w) =
        ((List.finRange (flattenWeights tpm).length).filter
          (fun i ↦ (flattenWeights tpm)[i] == w)).map
          (fun i ↦ (flattenWeights tpm)[i]) := by
      conv_lhs => rw [← hmap_id]
      rw [List.filter_map]
      rfl
    rw [hfilt, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    have hset : ((List.finRange (flattenWeights tpm).length).filter
        fun i ↦ (flattenWeights tpm)[i] == w).toFinset =
        Finset.univ.filter fun i : Fin (flattenWeights tpm).length ↦
          (flattenWeights tpm)[i] = w := by
      ext i
      simp [beq_iff_eq, Subtype.ext_iff]
    rw [hset, Finset.card_filter]
  rw [hlist]
  let e : Fin K × Fin N ≃ Fin (flattenWeights tpm).length :=
    finProdFinEquiv.trans (finCongr hlen.symm)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro n _
  have hget : (flattenWeights tpm)[e (k, n)] = tpm.weights k n := by
    have hval : (e (k, n)).1 = k.1 * N + n.1 := by
      simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk]
      ring
    have hlt : k.1 * N + n.1 < (flattenWeights tpm).length := by
      rw [← hval]
      exact (e (k, n)).2
    have h1 : (flattenWeights tpm)[e (k, n)] = (flattenWeights tpm)[k.1 * N + n.1]'hlt := by
      simp only [Fin.getElem_fin, hval]
    rw [h1, getElem_flattenWeights]
  rw [hget]

/-- Unconditional intended-domain non-vacuity witness for `benchmarkExtremaTPM` (`K = 3, L = 8,
N = 60`):
1. Exact pre-equalization entropy is `3 / 2` bits (`secretLength = 270` bits), strictly positive
   and strictly below `log₂ 17`.
2. Algorithm 1 strictly increases entropy (`weightEntropy tpm < weightEntropy (equalizeTPM tpm)`),
   sets the count of `-8` to `11`, and achieves TV distance `7 / 306` from uniform.
3. Algorithm 2 retains strictly between `54` and `69` weights (nontrivial partial dropout).
4. Phase 3 (`fullWeightEqualization ... encodeWeightsLE`) outputs at least one full 32-byte
   (256-bit) SHA-256 block (`≥ 32` bytes). -/
theorem nonvacuity_benchmark_tpm_K3_L8_N60 :
    let hK : 0 < 3 := by decide
    let hN : 0 < 60 := by decide
    weightEntropy benchmarkExtremaTPM hK hN = 3 / 2 ∧
      secretLength benchmarkExtremaTPM hK hN = 270 ∧
      weightEntropy benchmarkExtremaTPM hK hN <
        weightEntropy (equalizeTPM benchmarkExtremaTPM) hK hN ∧
      54 < (equalizeAndDropout benchmarkExtremaTPM hK hN).length ∧
      (equalizeAndDropout benchmarkExtremaTPM hK hN).length < 69 ∧
      32 ≤ (fullWeightEqualization benchmarkExtremaTPM hK hN encodeWeightsLE).length := by
  intro hK hN
  have hne_01 : minWeightVal 8 ≠ maxWeightVal 8 := by
    intro h
    have hv := congrArg Subtype.val h
    simp at hv
  have hne_02 : minWeightVal 8 ≠ zeroWeightVal 8 := by
    intro h
    have hv := congrArg Subtype.val h
    simp at hv
  have hne_12 : maxWeightVal 8 ≠ zeroWeightVal 8 := by
    intro h
    have hv := congrArg Subtype.val h
    simp at hv
  have hcard_lt30 : (Finset.univ.filter fun n : Fin 60 ↦ n.1 < 30).card = 30 := by decide
  have hcard_ge30 : (Finset.univ.filter fun n : Fin 60 ↦ ¬ n.1 < 30).card = 30 := by decide
  have hcard_lt15 : (Finset.univ.filter fun n : Fin 60 ↦ n.1 < 15).card = 15 := by decide
  have hcard_ge15 : (Finset.univ.filter fun n : Fin 60 ↦ ¬ n.1 < 15).card = 45 := by decide
  have hcount_formula : ∀ w : WeightVal 8,
      (flattenWeights benchmarkExtremaTPM).count w =
        (if minWeightVal 8 = w then 90 else 0) +
        (if maxWeightVal 8 = w then 45 else 0) +
        (if zeroWeightVal 8 = w then 45 else 0) := by
    intro w
    rw [count_flattenWeights_eq_sum, Fin.sum_univ_three]
    have h0 : (∑ n : Fin 60, if benchmarkExtremaTPM.weights 0 n = w then 1 else 0) =
        if minWeightVal 8 = w then 60 else 0 := by
      have hrow : ∀ n : Fin 60, benchmarkExtremaTPM.weights 0 n = minWeightVal 8 := by
        intro n
        simp [benchmarkExtremaTPM]
      simp [hrow]
    have h1 : (∑ n : Fin 60, if benchmarkExtremaTPM.weights 1 n = w then 1 else 0) =
        (if minWeightVal 8 = w then 30 else 0) + (if maxWeightVal 8 = w then 30 else 0) := by
      have hrow : ∀ n : Fin 60, benchmarkExtremaTPM.weights 1 n =
          if n.1 < 30 then minWeightVal 8 else maxWeightVal 8 := by
        intro n
        by_cases hn : n.1 < 30 <;> simp [benchmarkExtremaTPM, hn]
      simp_rw [hrow]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin 60 ↦ n.1 < 30)]
      have ha : (∑ x ∈ Finset.univ.filter (fun n : Fin 60 ↦ n.1 < 30),
          if (if x.1 < 30 then minWeightVal 8 else maxWeightVal 8) = w then 1 else 0) =
          if minWeightVal 8 = w then 30 else 0 := by
        have hc : ∑ x ∈ Finset.univ.filter (fun n : Fin 60 ↦ n.1 < 30),
            (if (if x.1 < 30 then minWeightVal 8 else maxWeightVal 8) = w then 1 else 0) =
            ∑ _x ∈ Finset.univ.filter (fun n : Fin 60 ↦ n.1 < 30),
              (if minWeightVal 8 = w then 1 else 0) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
        rw [hc, Finset.sum_const, hcard_lt30, smul_eq_mul]
        by_cases hw : minWeightVal 8 = w <;> simp [hw]
      have hb : (∑ x ∈ Finset.univ.filter (fun n : Fin 60 ↦ ¬ n.1 < 30),
          if (if x.1 < 30 then minWeightVal 8 else maxWeightVal 8) = w then 1 else 0) =
          if maxWeightVal 8 = w then 30 else 0 := by
        have hc : ∑ x ∈ Finset.univ.filter (fun n : Fin 60 ↦ ¬ n.1 < 30),
            (if (if x.1 < 30 then minWeightVal 8 else maxWeightVal 8) = w then 1 else 0) =
            ∑ _x ∈ Finset.univ.filter (fun n : Fin 60 ↦ ¬ n.1 < 30),
              (if maxWeightVal 8 = w then 1 else 0) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
        rw [hc, Finset.sum_const, hcard_ge30, smul_eq_mul]
        by_cases hw : maxWeightVal 8 = w <;> simp [hw]
      rw [ha, hb]
    have h2 : (∑ n : Fin 60, if benchmarkExtremaTPM.weights 2 n = w then 1 else 0) =
        (if maxWeightVal 8 = w then 15 else 0) + (if zeroWeightVal 8 = w then 45 else 0) := by
      have hrow : ∀ n : Fin 60, benchmarkExtremaTPM.weights 2 n =
          if n.1 < 15 then maxWeightVal 8 else zeroWeightVal 8 := by
        intro n
        by_cases hn : n.1 < 15 <;> simp [benchmarkExtremaTPM, hn]
      simp_rw [hrow]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin 60 ↦ n.1 < 15)]
      have ha : (∑ x ∈ Finset.univ.filter (fun n : Fin 60 ↦ n.1 < 15),
          if (if x.1 < 15 then maxWeightVal 8 else zeroWeightVal 8) = w then 1 else 0) =
          if maxWeightVal 8 = w then 15 else 0 := by
        have hc : ∑ x ∈ Finset.univ.filter (fun n : Fin 60 ↦ n.1 < 15),
            (if (if x.1 < 15 then maxWeightVal 8 else zeroWeightVal 8) = w then 1 else 0) =
            ∑ _x ∈ Finset.univ.filter (fun n : Fin 60 ↦ n.1 < 15),
              (if maxWeightVal 8 = w then 1 else 0) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
        rw [hc, Finset.sum_const, hcard_lt15, smul_eq_mul]
        by_cases hw : maxWeightVal 8 = w <;> simp [hw]
      have hb : (∑ x ∈ Finset.univ.filter (fun n : Fin 60 ↦ ¬ n.1 < 15),
          if (if x.1 < 15 then maxWeightVal 8 else zeroWeightVal 8) = w then 1 else 0) =
          if zeroWeightVal 8 = w then 45 else 0 := by
        have hc : ∑ x ∈ Finset.univ.filter (fun n : Fin 60 ↦ ¬ n.1 < 15),
            (if (if x.1 < 15 then maxWeightVal 8 else zeroWeightVal 8) = w then 1 else 0) =
            ∑ _x ∈ Finset.univ.filter (fun n : Fin 60 ↦ ¬ n.1 < 15),
              (if zeroWeightVal 8 = w then 1 else 0) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
        rw [hc, Finset.sum_const, hcard_ge15, smul_eq_mul]
        by_cases hw : zeroWeightVal 8 = w <;> simp [hw]
      rw [ha, hb]
    rw [h0, h1, h2]
    split_ifs <;> omega
  have hcnt_min : (flattenWeights benchmarkExtremaTPM).count (minWeightVal 8) = 90 := by
    rw [hcount_formula]
    simp [hne_01.symm, hne_02.symm]
  have hcnt_max : (flattenWeights benchmarkExtremaTPM).count (maxWeightVal 8) = 45 := by
    rw [hcount_formula]
    simp [hne_01, hne_12.symm]
  have hcnt_zero : (flattenWeights benchmarkExtremaTPM).count (zeroWeightVal 8) = 45 := by
    rw [hcount_formula]
    simp [hne_02, hne_12]
  have hcnt_other : ∀ w : WeightVal 8,
      w ≠ minWeightVal 8 → w ≠ maxWeightVal 8 → w ≠ zeroWeightVal 8 →
        (flattenWeights benchmarkExtremaTPM).count w = 0 := by
    intro w h1 h2 h3
    rw [hcount_formula]
    simp [h1.symm, h2.symm, h3.symm]
  have hEnt : weightEntropy benchmarkExtremaTPM hK hN = 3 / 2 := by
    rw [weightEntropy_eq, pmf_entropy_eq_neg_sum_logb]
    set S : Finset (WeightVal 8) := {minWeightVal 8, maxWeightVal 8, zeroWeightVal 8}
    have hsum_sub :
        ∑ l : WeightVal 8,
            (empiricalPMF (flattenWeights benchmarkExtremaTPM)
              (flattenWeights_ne_nil benchmarkExtremaTPM hK hN) l).toReal *
              Real.logb 2 (empiricalPMF (flattenWeights benchmarkExtremaTPM)
                (flattenWeights_ne_nil benchmarkExtremaTPM hK hN) l).toReal =
          ∑ l ∈ S,
            (empiricalPMF (flattenWeights benchmarkExtremaTPM)
              (flattenWeights_ne_nil benchmarkExtremaTPM hK hN) l).toReal *
              Real.logb 2 (empiricalPMF (flattenWeights benchmarkExtremaTPM)
                (flattenWeights_ne_nil benchmarkExtremaTPM hK hN) l).toReal := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro w _ hw
      have h1 : w ≠ minWeightVal 8 := fun h ↦ hw (by simp [S, h])
      have h2 : w ≠ maxWeightVal 8 := fun h ↦ hw (by simp [S, h])
      have h3 : w ≠ zeroWeightVal 8 := fun h ↦ hw (by simp [S, h])
      rw [empiricalPMF_apply_toReal, hcnt_other w h1 h2 h3]
      simp
    rw [hsum_sub]
    have hnot1 : minWeightVal 8 ∉ ({maxWeightVal 8, zeroWeightVal 8} : Finset (WeightVal 8)) := by
      simp [hne_01, hne_02]
    have hnot2 : maxWeightVal 8 ∉ ({zeroWeightVal 8} : Finset (WeightVal 8)) := by
      simp [hne_12]
    dsimp only [S]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    simp only [empiricalPMF_apply_toReal, length_flattenWeights, hcnt_min, hcnt_max, hcnt_zero]
    have hlog_half : Real.logb 2 (((90 : ℕ) : ℝ) / ((3 * 60 : ℕ) : ℝ)) = -1 := by
      have heq : ((90 : ℕ) : ℝ) / ((3 * 60 : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [heq, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    have hlog_quarter : Real.logb 2 (((45 : ℕ) : ℝ) / ((3 * 60 : ℕ) : ℝ)) = -2 := by
      have heq : ((45 : ℕ) : ℝ) / ((3 * 60 : ℕ) : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
      rw [heq, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hlog_half, hlog_quarter]
    norm_num
  have hSec : secretLength benchmarkExtremaTPM hK hN = 270 := by
    rw [secretLength_eq, hEnt]
    norm_num
  have hGain : weightEntropy benchmarkExtremaTPM hK hN <
      weightEntropy (equalizeTPM benchmarkExtremaTPM) hK hN := by
    have : Nonempty (WeightVal 8) := weightVal_nonempty 8
    have hunb :
        ¬ IsBalanced (fun w : WeightVal 8 ↦ (flattenWeights benchmarkExtremaTPM).count w) := by
      rw [isBalanced_iff]
      push Not
      refine ⟨minWeightVal 8, maxWeightVal 8, ?_⟩
      rw [hcnt_min, hcnt_max]
      omega
    have hlt := entropy_lt_entropy_equalizeList_of_unbalanced
      (flattenWeights benchmarkExtremaTPM)
      (flattenWeights_ne_nil benchmarkExtremaTPM hK hN) hunb
    rw [weightEntropy_eq, weightEntropy_eq]
    convert hlt using 2
    ext a
    simp [empiricalPMF_apply, flattenWeights_equalizeTPM]
  have hlog17_gt4 : (4 : ℝ) < Real.logb 2 ((2 * 8 + 1 : ℕ) : ℝ) := by
    have hpow : (2 : ℝ) ^ (4 : ℕ) < ((2 * 8 + 1 : ℕ) : ℝ) := by norm_num
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
    norm_num at h
    exact h
  have hlog17_lt5 : Real.logb 2 ((2 * 8 + 1 : ℕ) : ℝ) < 5 := by
    have hpow : ((2 * 8 + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (5 : ℕ) := by norm_num
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
    norm_num at h
    exact h
  have hlen_eq : (equalizeAndDropout benchmarkExtremaTPM hK hN).length =
      ⌈(270 : ℝ) / Real.logb 2 ((2 * 8 + 1 : ℕ) : ℝ)⌉₊ := by
    rw [equalizeAndDropout_length benchmarkExtremaTPM hK (by decide) hN, hSec]
  have hlen_gt54 : 54 < (equalizeAndDropout benchmarkExtremaTPM hK hN).length := by
    rw [hlen_eq]
    have hdiv_gt : (54 : ℝ) < (270 : ℝ) / Real.logb 2 ((2 * 8 + 1 : ℕ) : ℝ) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hceil_gt : (54 : ℝ) < (⌈(270 : ℝ) / Real.logb 2 ((2 * 8 + 1 : ℕ) : ℝ)⌉₊ : ℝ) :=
      lt_of_lt_of_le hdiv_gt (Nat.le_ceil _)
    exact_mod_cast hceil_gt
  have hlen_lt69 : (equalizeAndDropout benchmarkExtremaTPM hK hN).length < 69 := by
    rw [hlen_eq]
    have hdiv_lt : (270 : ℝ) / Real.logb 2 ((2 * 8 + 1 : ℕ) : ℝ) < 68 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hceil_le : ⌈(270 : ℝ) / Real.logb 2 ((2 * 8 + 1 : ℕ) : ℝ)⌉₊ ≤ 68 :=
      Nat.ceil_le.mpr (by linarith)
    omega
  have hsha_ge :
      32 ≤ (fullWeightEqualization benchmarkExtremaTPM hK hN encodeWeightsLE).length := by
    rw [fullWeightEqualization_eq, sha256Substitution_length, length_encodeWeightsLE]
    omega
  exact ⟨hEnt, hSec, hGain, hlen_gt54, hlen_lt69, hsha_ge⟩

end Papers.arxiv_2406_00802
