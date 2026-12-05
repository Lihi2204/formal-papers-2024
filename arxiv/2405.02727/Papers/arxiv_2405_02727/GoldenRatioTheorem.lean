module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02727.ZeckendorfDigits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Synchronized Golden-Ratio DFA and Constructive Base-`b` Digit Automaton

This module formalizes Figure 1 and Theorem 1 from Section 3 of Aaron Barnoff, Curtis Bright, and
Jeffrey Shallit, *"Using finite automata to compute the base-`b` representation of the golden ratio
and other quadratic irrationals"* (`arXiv:2405.02727v1`), under standard Lean axioms:

1. **The 7-state synchronized DFA for `⌊n φ⌋` (Figure 1) and its Myhill–Nerode minimality**:
   Explicit 7-state partial transition table `phinStep`, partial automaton `phinPartialDFA`,
   totalized automaton `phinDFA`, verification of the trace on `n = 11` and `⌊11 φ⌋₊ = 17`, the
   exact 7-state algebraic invariant `phinStateInvariant`, full soundness and completeness
   theorems, and Myhill–Nerode minimality showing `phinPartialDFA.accepts.liveStateCount = 7`.
2. **Constructive base-`b` DFAO `goldenRatioBaseDFAO b` for all `b ≥ 2` (Theorem 1)**:
   Explicit finite-state subset carry construction `GoldenRatioState b = Finset (CarryTuple b)`
   over bounded carry pairs `(|d| ≤ 4b + 2, |dv| ≤ 9b + 4)` paired with `ZeckParityState ×
   ZeckParityState`, soundness via `floor_zeckWordEval_mul_goldenRatio`, carry boundedness via
   Binet residual bounds and suffix Fibonacci decomposition, and the unconditional proof that for
   every `b ≥ 2` and `n : ℕ`,
   `(goldenRatioBaseDFAO b).output ((goldenRatioBaseDFAO b).eval (zeckWord (b ^ n))) =
   phiBaseBDigit b n`.

## Main declarations

* `Papers.arxiv_2405_02727.eq_of_isValidZeckWord_of_length_eq_of_zeckWordEval_eq`
* `Papers.arxiv_2405_02727.phinStep`, `Papers.arxiv_2405_02727.phinTotalStep`,
  `Papers.arxiv_2405_02727.phinIsAccept`, `Papers.arxiv_2405_02727.phinDFA`,
  `Papers.arxiv_2405_02727.phinPartialDFA`, `Papers.arxiv_2405_02727.phinDFA_accepts_sound`,
  `Papers.arxiv_2405_02727.exists_phinDFA_accepts_cons_zero`,
  `Papers.arxiv_2405_02727.phinDFA_accepts_cons_zero_iff`,
  `Papers.arxiv_2405_02727.phinPartialDFA_minimal`,
  `Papers.arxiv_2405_02727.liveStateCount_phinPartialDFA_accepts`
* `Papers.arxiv_2405_02727.CarryTuple`, `Papers.arxiv_2405_02727.GoldenRatioState`,
  `Papers.arxiv_2405_02727.goldenRatioBaseDFAO`,
  `Papers.arxiv_2405_02727.goldenRatioBaseDFAO_hasLeadingZeroLoop`,
  `Papers.arxiv_2405_02727.exists_balanced_carryTuple_mem_eval`,
  `Papers.arxiv_2405_02727.goldenRatioBaseDFAO_output_eval`,
  `Papers.arxiv_2405_02727.goldenRatioBaseDFAO_computes_phiBaseBDigit`,
  `Papers.arxiv_2405_02727.exists_dfao_phiBaseBDigit`,
  `Papers.arxiv_2405_02727.exists_dfao_phiBaseBDigit_canonical`

## Source correspondence

* Section 3, Figure 1 (`\label{fig1}`, lines 230–255): `phinStep`, `phinTotalStep`,
  `phinIsAccept`, `phinDFA`, `phinPartialDFA`, `phinDFA_trace_11_17`, `phinDFA_accepts_11_17`,
  `phinDFA_accepts_sound`, `exists_phinDFA_accepts_cons_zero`, `phinDFA_accepts_cons_zero_iff`,
  `phinPartialDFA_minimal`, `liveStateCount_phinPartialDFA_accepts`
* Section 3, Theorem 1 (`\label{main}`, lines 221–290): `carryBoundD`, `carryBoundV`,
  `CarryTuple`, `GoldenRatioState`, `carryOrigin`, `carryNextBit`, `carryNext`, `carryStepFinset`,
  `carryOutputFinset`, `goldenRatioBaseDFAO`, `goldenRatioBaseDFAO_hasLeadingZeroLoop`,
  `exists_balanced_carryTuple_mem_eval`, `goldenRatioBaseDFAO_output_eval`,
  `goldenRatioBaseDFAO_computes_phiBaseBDigit`, `exists_dfao_phiBaseBDigit`,
  `exists_dfao_phiBaseBDigit_canonical`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_02727

private theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

@[simp] private theorem zeckParityStep_zero_zero : zeckParityStep .zero 0 = .zero := rfl
@[simp] private theorem zeckParityStep_zero_one : zeckParityStep .zero 1 = .one := rfl
@[simp] private theorem zeckParityStep_one_zero : zeckParityStep .one 0 = .oddZero := rfl
@[simp] private theorem zeckParityStep_one_one : zeckParityStep .one 1 = .dead := rfl
@[simp] private theorem zeckParityStep_oddZero_zero : zeckParityStep .oddZero 0 = .evenZero := rfl
@[simp] private theorem zeckParityStep_oddZero_one : zeckParityStep .oddZero 1 = .one := rfl
@[simp] private theorem zeckParityStep_evenZero_zero : zeckParityStep .evenZero 0 = .oddZero := rfl
@[simp] private theorem zeckParityStep_evenZero_one : zeckParityStep .evenZero 1 = .one := rfl
@[simp] private theorem zeckParityStep_dead (a : Fin 2) : zeckParityStep .dead a = .dead := by
  rcases fin2_cases a with rfl | rfl <;> rfl

@[simp] private theorem zeckParityOffset_zero : zeckParityOffset .zero = 0 := rfl
@[simp] private theorem zeckParityOffset_one : zeckParityOffset .one = 1 := rfl
@[simp] private theorem zeckParityOffset_oddZero : zeckParityOffset .oddZero = 0 := rfl
@[simp] private theorem zeckParityOffset_evenZero : zeckParityOffset .evenZero = 1 := rfl
@[simp] private theorem zeckParityOffset_dead : zeckParityOffset .dead = 0 := rfl

/-- Two valid Zeckendorf words of equal length with the same `zeckWordEval` are identical. -/
theorem eq_of_isValidZeckWord_of_length_eq_of_zeckWordEval_eq {w₁ w₂ : List (Fin 2)}
    (hw₁ : IsValidZeckWord w₁) (hw₂ : IsValidZeckWord w₂) (hlen : w₁.length = w₂.length)
    (heval : zeckWordEval w₁ = zeckWordEval w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a₁ t₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons a₂ t₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ht₁ : IsValidZeckWord t₁ := hw₁.of_cons
      have ht₂ : IsValidZeckWord t₂ := hw₂.of_cons
      have hlt₁ : zeckWordEval t₁ < Nat.fib (t₁.length + 2) :=
        zeckWordEval_lt_fib_of_isValidZeckWord ht₁
      have hlt₂ : zeckWordEval t₂ < Nat.fib (t₁.length + 2) := by
        rw [hlen]; exact zeckWordEval_lt_fib_of_isValidZeckWord ht₂
      rw [zeckWordEval_cons, zeckWordEval_cons, ← hlen] at heval
      rcases fin2_cases a₁ with rfl | rfl <;> rcases fin2_cases a₂ with rfl | rfl
      · simp only [Fin.val_zero, zero_mul, zero_add] at heval
        exact congrArg (0 :: ·) (ih ht₁ ht₂ hlen heval)
      · simp only [Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add] at heval; omega
      · simp only [Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add] at heval; omega
      · simp only [Fin.val_one, one_mul, Nat.add_left_cancel_iff] at heval
        exact congrArg (1 :: ·) (ih ht₁ ht₂ hlen heval)

/-! ### Part 1: Figure 1 (`phinDFA` and `phinPartialDFA`) — 7-state synchronized DFA for `⌊n φ⌋` -/

/-- Partial transition function of the 7-state synchronized automaton for `⌊n φ⌋`. -/
@[expose] def phinStep : Fin 7 → Fin 2 × Fin 2 → Option (Fin 7)
  | 0, (0, 0) => some 0 | 0, (0, 1) => some 1 | 0, (1, 1) => some 2
  | 1, (1, 0) => some 3 | 2, (0, 0) => some 4
  | 3, (0, 1) => some 1 | 3, (0, 0) => some 5 | 4, (0, 1) => some 2
  | 5, (0, 1) => some 1 | 5, (1, 1) => some 2 | 5, (0, 0) => some 6
  | 6, (0, 0) => some 5 | 6, (0, 1) => some 1 | 6, (1, 1) => some 2
  | _, _ => none

/-- Total transition function on `Option (Fin 7)` obtained by adjoining the dead state `none`. -/
@[expose] def phinTotalStep (s : Option (Fin 7)) (ab : Fin 2 × Fin 2) : Option (Fin 7) :=
  s.bind (fun q ↦ phinStep q ab)

/-- Boolean accepting-state predicate for `phinDFA` (`{some 0, some 2, some 5}`). -/
@[expose] def phinIsAccept : Option (Fin 7) → Bool
  | some 0 | some 2 | some 5 => true
  | _ => false

/-- The 7-state synchronized `DFA` (with dead state `none`) accepting `(w_n, w_x)` in parallel when
`[w_x]_F = ⌊[w_n]_F φ⌋₊`. -/
@[expose] def phinDFA : DFA (Fin 2 × Fin 2) (Option (Fin 7)) where
  step := phinTotalStep
  start := some 0
  accept := {s | phinIsAccept s = true}

/-- The 7-state partial synchronized `DFA` for `⌊n φ⌋` with implicit dead sink `none`. -/
@[expose] def phinPartialDFA : PartialDFA (Fin 2 × Fin 2) (Fin 7) where
  step := phinStep
  start := 0
  accept := {q | phinIsAccept (some q) = true}

/-- Explicit characterization of the accepting states `{some 0, some 2, some 5}` of `phinDFA`. -/
@[simp] theorem mem_accept_phinDFA (s : Option (Fin 7)) :
    s ∈ phinDFA.accept ↔ s = some 0 ∨ s = some 2 ∨ s = some 5 := by
  change phinIsAccept s = true ↔ s = some 0 ∨ s = some 2 ∨ s = some 5
  cases s with
  | none => decide
  | some q => fin_cases q <;> decide

/-- Explicit characterization of the accepting states `{0, 2, 5}` of `phinPartialDFA`. -/
@[simp] theorem mem_accept_phinPartialDFA (q : Fin 7) :
    q ∈ phinPartialDFA.accept ↔ q = 0 ∨ q = 2 ∨ q = 5 := by
  change phinIsAccept (some q) = true ↔ q = 0 ∨ q = 2 ∨ q = 5
  fin_cases q <;> decide

/-- `phinDFA.step = phinTotalStep`. -/
@[simp] theorem phinDFA_step : phinDFA.step = phinTotalStep := rfl

/-- `phinDFA.start = some 0`. -/
@[simp] theorem phinDFA_start : phinDFA.start = some 0 := rfl

/-- `phinPartialDFA.step = phinStep`. -/
@[simp] theorem phinPartialDFA_step : phinPartialDFA.step = phinStep := rfl

/-- `phinPartialDFA.start = 0`. -/
@[simp] theorem phinPartialDFA_start : phinPartialDFA.start = 0 := rfl

/-- Totalizing `phinPartialDFA` recovers `phinDFA`. -/
theorem phinPartialDFA_toDFA_eq_phinDFA : phinPartialDFA.toDFA = phinDFA := by
  cases h : phinPartialDFA.toDFA with
  | mk step start accept =>
    have hstep : step = phinTotalStep := by
      funext s a
      have := congrArg (fun M ↦ M.step s a) h.symm
      simpa [PartialDFA.toDFA_step, phinTotalStep] using this
    have hstart : start = some 0 := by
      have := congrArg DFA.start h.symm
      simpa [PartialDFA.toDFA_start] using this
    have hacc : accept = phinDFA.accept := by
      have h' : accept = phinPartialDFA.toDFA.accept := congrArg DFA.accept h.symm
      ext s
      rw [h', PartialDFA.toDFA_accept, mem_accept_phinDFA, Set.mem_image]
      cases s with
      | none => simp
      | some q => simp [mem_accept_phinPartialDFA]
    subst hstep hstart hacc
    rfl

/-- `phinPartialDFA` accepts the exact same language as `phinDFA`. -/
theorem phinPartialDFA_accepts_eq_phinDFA_accepts : phinPartialDFA.accepts = phinDFA.accepts := by
  rw [phinPartialDFA.accepts_eq_toDFA_accepts, phinPartialDFA_toDFA_eq_phinDFA]

instance instDecidableMemAcceptPhinDFA (s : Option (Fin 7)) : Decidable (s ∈ phinDFA.accept) :=
  inferInstanceAs (Decidable (phinIsAccept s = true))

instance instDecidableMemAcceptsPhinDFA (w : List (Fin 2 × Fin 2)) :
    Decidable (w ∈ phinDFA.accepts) :=
  inferInstanceAs (Decidable (phinIsAccept (phinDFA.eval w) = true))

/-- Verification of the synchronized state trace on `n = 11` (`010100`) and `⌊11 φ⌋₊ = 17`
(`100101`), visiting states `1, 3, 5, 2, 4, 2` successively from state `0`. -/
theorem phinDFA_trace_11_17 :
    List.scanl phinTotalStep (some 0)
      (List.zip ([0, 1, 0, 1, 0, 0] : List (Fin 2)) ([1, 0, 0, 1, 0, 1] : List (Fin 2))) =
    [some 0, some 1, some 3, some 5, some 2, some 4, some 2] := by
  simp only [List.zip_cons_cons, List.zip_nil_left, List.scanl_cons, List.scanl_nil]; decide

/-- Verification that `phinDFA` accepts the zipped Zeckendorf pair for `n = 11` and `17`. -/
theorem phinDFA_accepts_11_17 :
    List.zip ([0, 1, 0, 1, 0, 0] : List (Fin 2)) ([1, 0, 0, 1, 0, 1] : List (Fin 2)) ∈
      phinDFA.accepts := by decide

/-- Exact 7-state algebraic invariant for `phinDFA.eval (List.zip w_n w_x)`. -/
def phinStateInvariant (w_n w_x : List (Fin 2)) : Option (Fin 7) → Prop
  | some 0 => zeckParityEval w_n = .zero ∧ zeckParityEval w_x = .zero ∧
      zeckWordEval w_n = 0 ∧ zeckWordShiftEval w_n = 0 ∧
      zeckWordEval w_x = 0 ∧ zeckWordShiftEval w_x = 0
  | some 1 => (zeckParityEval w_n = .zero ∨ zeckParityEval w_n = .oddZero ∨
      zeckParityEval w_n = .evenZero) ∧ zeckParityEval w_x = .one ∧
      zeckWordEval w_x = zeckWordShiftEval w_n + 1 ∧
      zeckWordShiftEval w_x = zeckWordEval w_n + zeckWordShiftEval w_n + 2
  | some 2 => (zeckParityEval w_n = .one ∨ zeckParityEval w_n = .evenZero) ∧
      zeckParityEval w_x = .one ∧ 1 ≤ zeckWordShiftEval w_n ∧
      zeckWordEval w_x + 1 = zeckWordShiftEval w_n ∧
      zeckWordShiftEval w_x + 1 = zeckWordEval w_n + zeckWordShiftEval w_n
  | some 3 => zeckParityEval w_n = .one ∧ zeckParityEval w_x = .oddZero ∧
      zeckWordEval w_x = zeckWordShiftEval w_n ∧
      zeckWordShiftEval w_x = zeckWordEval w_n + zeckWordShiftEval w_n
  | some 4 => zeckParityEval w_n = .oddZero ∧ zeckParityEval w_x = .oddZero ∧
      1 ≤ zeckWordShiftEval w_n ∧ 2 ≤ zeckWordEval w_n + zeckWordShiftEval w_n ∧
      zeckWordEval w_x + 1 = zeckWordShiftEval w_n ∧
      zeckWordShiftEval w_x + 2 = zeckWordEval w_n + zeckWordShiftEval w_n
  | some 5 => zeckParityEval w_n = .oddZero ∧ zeckParityEval w_x = .evenZero ∧
      zeckWordEval w_x = zeckWordShiftEval w_n ∧
      zeckWordShiftEval w_x = zeckWordEval w_n + zeckWordShiftEval w_n
  | some 6 => zeckParityEval w_n = .evenZero ∧ zeckParityEval w_x = .oddZero ∧
      zeckWordEval w_x = zeckWordShiftEval w_n ∧
      zeckWordShiftEval w_x = zeckWordEval w_n + zeckWordShiftEval w_n
  | none => True

private theorem phinStateInvariant_step {w_n w_x : List (Fin 2)} {s : Option (Fin 7)}
    (hs : phinStateInvariant w_n w_x s) (a b : Fin 2) :
    phinStateInvariant (w_n ++ [a]) (w_x ++ [b]) (phinTotalStep s (a, b)) := by
  cases s with
  | none => trivial
  | some q =>
    fin_cases q <;> rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    all_goals dsimp [phinTotalStep, phinStep, phinStateInvariant] at hs ⊢; try trivial
    · rcases hs with ⟨hp1, hp2, hu1, hv1, hu2, hv2⟩
      simp [zeckParityEval_append_singleton, hp1, hp2, hu1, hv1, hu2, hv2]
    · rcases hs with ⟨hp1, hp2, hu1, hv1, hu2, hv2⟩
      simp [zeckParityEval_append_singleton, hp1, hp2, hu1, hv1, hu2, hv2]
    · rcases hs with ⟨hp1, hp2, hu1, hv1, hu2, hv2⟩
      simp [zeckParityEval_append_singleton, hp1, hp2, hu1, hv1, hu2, hv2]
    · rcases hs with ⟨hp1, hp2, hu, hv⟩
      have hp1' : zeckParityStep (zeckParityEval w_n) 1 = .one := by
        rcases hp1 with h | h | h <;> simp [h]
      refine ⟨by simp [hp1'], by simp [hp2], ?_, ?_⟩ <;>
        simp only [zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          Fin.val_one, Fin.val_zero] <;> omega
    · rcases hs with ⟨hp1, hp2, hle, hu, hv⟩
      have hp1' : zeckParityStep (zeckParityEval w_n) 0 = .oddZero := by
        rcases hp1 with h | h <;> simp [h]
      refine ⟨by simp [hp1'], by simp [hp2], ?_, ?_, ?_, ?_⟩ <;>
        simp only [zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          Fin.val_zero] <;> omega
    · rcases hs with ⟨hp1, hp2, hu, hv⟩
      refine ⟨by simp [hp1], by simp [hp2], ?_, ?_⟩ <;>
        simp only [zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          Fin.val_zero] <;> omega
    · rcases hs with ⟨hp1, hp2, hu, hv⟩
      refine ⟨Or.inr (Or.inl (by simp [hp1])), by simp [hp2], ?_, ?_⟩ <;>
        simp only [zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          Fin.val_zero, Fin.val_one] <;> omega
    · rcases hs with ⟨hp1, hp2, hle1, hle2, hu, hv⟩
      refine ⟨Or.inr (by simp [hp1]), by simp [hp2], ?_, ?_, ?_⟩ <;>
        simp only [zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          Fin.val_zero, Fin.val_one] <;> omega
    · rcases hs with ⟨hp1, hp2, hu, hv⟩
      refine ⟨by simp [hp1], by simp [hp2], ?_, ?_⟩ <;>
        simp only [zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          Fin.val_zero] <;> omega
    · rcases hs with ⟨hp1, hp2, hu, hv⟩
      refine ⟨Or.inr (Or.inr (by simp [hp1])), by simp [hp2], ?_, ?_⟩ <;>
        simp only [zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          Fin.val_zero, Fin.val_one] <;> omega
    · rcases hs with ⟨hp1, hp2, hu, hv⟩
      refine ⟨Or.inl (by simp [hp1]), by simp [hp2], ?_, ?_, ?_⟩ <;>
        simp only [zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          Fin.val_one] <;> omega
    · rcases hs with ⟨hp1, hp2, hu, hv⟩
      refine ⟨by simp [hp1], by simp [hp2], ?_, ?_⟩ <;>
        simp only [zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          Fin.val_zero] <;> omega
    · rcases hs with ⟨hp1, hp2, hu, hv⟩
      refine ⟨Or.inr (Or.inl (by simp [hp1])), by simp [hp2], ?_, ?_⟩ <;>
        simp only [zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          Fin.val_zero, Fin.val_one] <;> omega
    · rcases hs with ⟨hp1, hp2, hu, hv⟩
      refine ⟨Or.inl (by simp [hp1]), by simp [hp2], ?_, ?_, ?_⟩ <;>
        simp only [zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          Fin.val_one] <;> omega

/-- For any equal-length words `w_n` and `w_x`, `phinDFA.eval (List.zip w_n w_x)` satisfies
`phinStateInvariant w_n w_x`. -/
theorem phinStateInvariant_eval :
    ∀ {w_n w_x : List (Fin 2)}, w_n.length = w_x.length →
      phinStateInvariant w_n w_x (phinDFA.eval (List.zip w_n w_x)) := by
  intro w_n; induction w_n using List.reverseRecOn with
  | nil =>
    intro w_x hlen; cases w_x with
    | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons _ _ => simp at hlen
  | append_singleton w_n a ih =>
    intro w_x hlen; induction w_x using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton w_x b _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      rw [List.zip_append hlen, List.zip_cons_cons, List.zip_nil_right, DFA.eval_append_singleton]
      exact phinStateInvariant_step (ih hlen) a b

/-- **Soundness of `phinDFA`**: if `w_n` and `w_x` have the same length and `phinDFA` accepts
`List.zip w_n w_x`, then `w_n` and `w_x` are valid Zeckendorf binary words and
`zeckWordEval w_x = ⌊(zeckWordEval w_n : ℝ) * φ⌋₊`. -/
theorem phinDFA_accepts_sound {w_n w_x : List (Fin 2)} (hlen : w_n.length = w_x.length)
    (hacc : List.zip w_n w_x ∈ phinDFA.accepts) :
    IsValidZeckWord w_n ∧ IsValidZeckWord w_x ∧
      zeckWordEval w_x = ⌊(zeckWordEval w_n : ℝ) * Real.goldenRatio⌋₊ := by
  have hinv := phinStateInvariant_eval hlen
  rw [DFA.mem_accepts, mem_accept_phinDFA] at hacc
  rcases hacc with h0 | h2 | h5
  · rw [h0] at hinv; rcases hinv with ⟨hp1, hp2, hu1, _, hu2, _⟩
    refine ⟨(isValidZeckWord_iff_zeckParityEval_ne_dead w_n).mpr (by simp [hp1]),
      (isValidZeckWord_iff_zeckParityEval_ne_dead w_x).mpr (by simp [hp2]), by rw [hu1, hu2]; simp⟩
  · rw [h2] at hinv; rcases hinv with ⟨hp1, hp2, _, hu, _⟩
    have hv1 : IsValidZeckWord w_n := (isValidZeckWord_iff_zeckParityEval_ne_dead w_n).mpr
      (by rcases hp1 with h | h <;> simp [h])
    have hv2 : IsValidZeckWord w_x :=
      (isValidZeckWord_iff_zeckParityEval_ne_dead w_x).mpr (by simp [hp2])
    have hoff : zeckParityOffset (zeckParityEval w_n) = 1 := by rcases hp1 with h | h <;> simp [h]
    refine ⟨hv1, hv2, ?_⟩; rw [natFloor_zeckWordEval_mul_goldenRatio hv1]; omega
  · rw [h5] at hinv; rcases hinv with ⟨hp1, hp2, hu, _⟩
    have hv1 : IsValidZeckWord w_n :=
      (isValidZeckWord_iff_zeckParityEval_ne_dead w_n).mpr (by simp [hp1])
    have hv2 : IsValidZeckWord w_x :=
      (isValidZeckWord_iff_zeckParityEval_ne_dead w_x).mpr (by simp [hp2])
    refine ⟨hv1, hv2, ?_⟩
    rw [natFloor_zeckWordEval_mul_goldenRatio hv1, hp1, zeckParityOffset_oddZero, Nat.sub_zero, hu]

private def phinShiftState : ZeckParityState → Option (Fin 7)
  | .zero => some 0 | .one => some 3 | .oddZero => some 5 | .evenZero => some 6 | .dead => none

private theorem phinDFA_eval_shift_completeness (w : List (Fin 2)) (hw : IsValidZeckWord w) :
    phinDFA.eval (List.zip (0 :: w) (w ++ [0])) = phinShiftState (zeckParityEval w) ∧
    ((zeckParityEval w = .zero ∨ zeckParityEval w = .oddZero ∨ zeckParityEval w = .evenZero) →
      phinDFA.eval (List.zip (0 :: w) (w ++ [1])) = some 1) ∧
    ((zeckParityEval w = .one ∨ zeckParityEval w = .evenZero) →
      ∃ w_x : List (Fin 2), w_x.length = w.length + 1 ∧
        phinDFA.eval (List.zip (0 :: w) w_x) = some 2) ∧
    (zeckParityEval w = .oddZero →
      ∃ w_x : List (Fin 2), w_x.length = w.length + 1 ∧
        phinDFA.eval (List.zip (0 :: w) w_x) = some 4) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun _ ↦ rfl, ?_, ?_⟩
    · rintro (h | h) <;> cases h
    · intro h; cases h
  | append_singleton w a ih =>
    rcases ih (hw.prefix ⟨[a], rfl⟩) with ⟨ih0, ih1, ih2, ih4⟩
    have hvalid : zeckParityEval (w ++ [a]) ≠ .dead :=
      (isValidZeckWord_iff_zeckParityEval_ne_dead (w ++ [a])).mp hw
    rw [zeckParityEval_append_singleton] at hvalid ⊢
    have hzip : ∀ (b c : Fin 2), List.zip (0 :: (w ++ [a])) (w ++ [b] ++ [c]) =
        List.zip (0 :: w) (w ++ [b]) ++ [(a, c)] := fun b c ↦ by
      change List.zip ((0 :: w) ++ [a]) ((w ++ [b]) ++ [c]) = _
      rw [List.zip_append (by simp), List.zip_cons_cons, List.zip_nil_right]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hzip a 0, DFA.eval_append_singleton]
      rcases fin2_cases a with rfl | rfl
      · rw [ih0]; cases hs : zeckParityEval w <;> simp [hs] at hvalid <;> rfl
      · have hpw : zeckParityEval w = .zero ∨ zeckParityEval w = .oddZero ∨
            zeckParityEval w = .evenZero := by
          cases hs : zeckParityEval w <;> simp [hs] at hvalid ⊢
        rw [ih1 hpw]; rcases hpw with h | h | h <;> rw [h] <;> rfl
    · intro hnext; rw [hzip a 1, DFA.eval_append_singleton]
      rcases fin2_cases a with rfl | rfl
      · rw [ih0]; cases hs : zeckParityEval w <;> simp [hs] at hvalid <;> rfl
      · exfalso; cases hs : zeckParityEval w <;> simp [hs] at hnext
    · intro hnext; rcases fin2_cases a with rfl | rfl
      · have hpw : zeckParityEval w = .oddZero := by
          cases hs : zeckParityEval w <;> simp [hs] at hnext ⊢
        rcases ih4 hpw with ⟨w_x, hlen_x, heval_x⟩
        refine ⟨w_x ++ [1], by simp [hlen_x], ?_⟩
        change phinDFA.eval (List.zip ((0 :: w) ++ [0]) (w_x ++ [1])) = some 2
        rw [List.zip_append (by simp [hlen_x]), List.zip_cons_cons, List.zip_nil_right,
          DFA.eval_append_singleton, heval_x]; rfl
      · have hpw : zeckParityEval w = .zero ∨ zeckParityEval w = .oddZero ∨
            zeckParityEval w = .evenZero := by
          cases hs : zeckParityEval w <;> simp [hs] at hvalid ⊢
        refine ⟨(w ++ [0]) ++ [1], by simp, ?_⟩
        rw [hzip 0 1, DFA.eval_append_singleton, ih0]
        rcases hpw with h | h | h <;> rw [h] <;> rfl
    · intro hnext; rcases fin2_cases a with rfl | rfl
      · have hpw : zeckParityEval w = .one ∨ zeckParityEval w = .evenZero := by
          cases hs : zeckParityEval w <;> simp [hs] at hnext ⊢
        rcases ih2 hpw with ⟨w_x, hlen_x, heval_x⟩
        refine ⟨w_x ++ [0], by simp [hlen_x], ?_⟩
        change phinDFA.eval (List.zip ((0 :: w) ++ [0]) (w_x ++ [0])) = some 4
        rw [List.zip_append (by simp [hlen_x]), List.zip_cons_cons, List.zip_nil_right,
          DFA.eval_append_singleton, heval_x]; rfl
      · exfalso; cases hs : zeckParityEval w <;> simp [hs] at hnext

/-- **Completeness of `phinDFA`**: for every valid Zeckendorf word `w`, padding `w` with one leading
`'0'` admits a unique valid partner word `w_x` of the same length `w.length + 1` accepted by
`phinDFA`, and `zeckWordEval w_x = ⌊(zeckWordEval w : ℝ) * φ⌋₊`. -/
theorem exists_phinDFA_accepts_cons_zero {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    ∃ w_x : List (Fin 2), w_x.length = (0 :: w).length ∧
      IsValidZeckWord w_x ∧ List.zip (0 :: w) w_x ∈ phinDFA.accepts ∧
      zeckWordEval w_x = ⌊(zeckWordEval w : ℝ) * Real.goldenRatio⌋₊ := by
  rcases phinDFA_eval_shift_completeness w hw with ⟨h0, _, h2, _⟩
  have hvalid : zeckParityEval w ≠ .dead :=
    (isValidZeckWord_iff_zeckParityEval_ne_dead w).mp hw
  have hex : ∃ w_x : List (Fin 2), w_x.length = (0 :: w).length ∧
      List.zip (0 :: w) w_x ∈ phinDFA.accepts := by
    cases hs : zeckParityEval w with
    | zero =>
      refine ⟨w ++ [0], by simp, ?_⟩
      rw [DFA.mem_accepts, h0, hs, phinShiftState, mem_accept_phinDFA]; exact Or.inl rfl
    | oddZero =>
      refine ⟨w ++ [0], by simp, ?_⟩
      rw [DFA.mem_accepts, h0, hs, phinShiftState, mem_accept_phinDFA]; exact Or.inr (Or.inr rfl)
    | one =>
      rcases h2 (Or.inl hs) with ⟨w_x, hlen_x, heval_x⟩
      refine ⟨w_x, hlen_x, ?_⟩
      rw [DFA.mem_accepts, heval_x, mem_accept_phinDFA]; exact Or.inr (Or.inl rfl)
    | evenZero =>
      rcases h2 (Or.inr hs) with ⟨w_x, hlen_x, heval_x⟩
      refine ⟨w_x, hlen_x, ?_⟩
      rw [DFA.mem_accepts, heval_x, mem_accept_phinDFA]; exact Or.inr (Or.inl rfl)
    | dead => exact (hvalid hs).elim
  rcases hex with ⟨w_x, hlen_x, hacc⟩
  rcases phinDFA_accepts_sound hlen_x.symm hacc with ⟨_, hvw_x, heval_x⟩
  rw [zeckWordEval_cons_zero] at heval_x
  exact ⟨w_x, hlen_x, hvw_x, hacc, heval_x⟩

/-- **Soundness and Completeness Equivalence for `phinDFA`**: for any valid Zeckendorf words `w` and
`w_x` with `w_x.length = (0 :: w).length`, `phinDFA` accepts `List.zip (0 :: w) w_x` if and only if
`zeckWordEval w_x = ⌊(zeckWordEval w : ℝ) * φ⌋₊`. -/
theorem phinDFA_accepts_cons_zero_iff {w w_x : List (Fin 2)} (hw : IsValidZeckWord w)
    (hw_x : IsValidZeckWord w_x) (hlen : w_x.length = (0 :: w).length) :
    List.zip (0 :: w) w_x ∈ phinDFA.accepts ↔
      zeckWordEval w_x = ⌊(zeckWordEval w : ℝ) * Real.goldenRatio⌋₊ := by
  refine ⟨fun hacc ↦ by simpa [zeckWordEval_cons_zero] using
    (phinDFA_accepts_sound hlen.symm hacc).2.2, fun heval ↦ ?_⟩
  rcases exists_phinDFA_accepts_cons_zero hw with ⟨w_x', hlen', hvw_x', hacc', heval'⟩
  have heq : w_x = w_x' :=
    eq_of_isValidZeckWord_of_length_eq_of_zeckWordEval_eq hw_x hvw_x' (hlen.trans hlen'.symm)
      (heval.trans heval'.symm)
  rwa [heq]

/-! ### Part 2: Myhill–Nerode Minimality of the 7-State `phinPartialDFA` -/

private def phinReachWord : Fin 7 → List (Fin 2 × Fin 2)
  | 0 => []
  | 1 => [(0, 1)]
  | 2 => [(1, 1)]
  | 3 => [(0, 1), (1, 0)]
  | 4 => [(1, 1), (0, 0)]
  | 5 => [(0, 1), (1, 0), (0, 0)]
  | 6 => [(0, 1), (1, 0), (0, 0), (0, 0)]

private def phinLiveWord : Fin 7 → List (Fin 2 × Fin 2)
  | 0 => []
  | 1 => [(1, 0), (0, 0)]
  | 2 => []
  | 3 => [(0, 0)]
  | 4 => [(0, 1)]
  | 5 => []
  | 6 => [(0, 0)]

private def phinTestSuffixes : List (List (Fin 2 × Fin 2)) :=
  [[], [(0, 0)], [(0, 1)], [(1, 1)], [(1, 0), (0, 0)]]

private theorem phinReachWord_spec :
    ∀ q : Fin 7, (phinReachWord q).foldl phinTotalStep (some 0) = some q := by decide

private theorem phinLiveWord_spec :
    ∀ q : Fin 7, phinIsAccept ((phinLiveWord q).foldl phinTotalStep (some q)) = true := by decide

private theorem phinDistinguish_spec :
    ∀ q₁ q₂ : Fin 7, q₁ ≠ q₂ →
      ∃ u ∈ phinTestSuffixes,
        phinIsAccept (u.foldl phinTotalStep (some q₁)) ≠
          phinIsAccept (u.foldl phinTotalStep (some q₂)) := by decide

private theorem phinPartialDFA_toDFA_evalFrom_eq (s : Option (Fin 7))
    (w : List (Fin 2 × Fin 2)) :
    phinPartialDFA.toDFA.evalFrom s w = w.foldl phinTotalStep s := by
  rw [phinPartialDFA_toDFA_eq_phinDFA]; rfl

private theorem mem_accept_phinPartialDFA_toDFA_iff (s : Option (Fin 7)) :
    s ∈ phinPartialDFA.toDFA.accept ↔ phinIsAccept s = true := by
  rw [phinPartialDFA_toDFA_eq_phinDFA]; rfl

/-- Every state `q : Fin 7` of `phinPartialDFA` is reachable from the start state `0`. -/
theorem phinPartialDFA_reachable (q : Fin 7) :
    ∃ w : List (Fin 2 × Fin 2), phinPartialDFA.toDFA.eval w = some q :=
  ⟨phinReachWord q, by
    rw [DFA.eval, PartialDFA.toDFA_start, phinPartialDFA_start,
      phinPartialDFA_toDFA_evalFrom_eq]
    exact phinReachWord_spec q⟩

/-- Every state `q : Fin 7` of `phinPartialDFA` is live (reaches an accepting state `{0, 2, 5}`). -/
theorem phinPartialDFA_live (q : Fin 7) :
    ∃ u : List (Fin 2 × Fin 2),
      phinPartialDFA.toDFA.evalFrom (some q) u ∈ phinPartialDFA.toDFA.accept :=
  ⟨phinLiveWord q, by
    rw [phinPartialDFA_toDFA_evalFrom_eq, mem_accept_phinPartialDFA_toDFA_iff]
    exact phinLiveWord_spec q⟩

/-- Any two distinct states `q₁ ≠ q₂ : Fin 7` of `phinPartialDFA` are distinguished by a suffix
`u` in `phinPartialDFA.toDFA.evalFrom (some ·) u ∈ phinPartialDFA.toDFA.accept`. -/
theorem phinPartialDFA_distinguishable {q₁ q₂ : Fin 7} (hne : q₁ ≠ q₂) :
    ∃ u : List (Fin 2 × Fin 2),
      (phinPartialDFA.toDFA.evalFrom (some q₁) u ∈ phinPartialDFA.toDFA.accept) ≠
        (phinPartialDFA.toDFA.evalFrom (some q₂) u ∈ phinPartialDFA.toDFA.accept) := by
  rcases phinDistinguish_spec q₁ q₂ hne with ⟨u, _, hne_acc⟩
  refine ⟨u, fun hEq ↦ hne_acc ?_⟩
  rw [phinPartialDFA_toDFA_evalFrom_eq, phinPartialDFA_toDFA_evalFrom_eq,
    mem_accept_phinPartialDFA_toDFA_iff, mem_accept_phinPartialDFA_toDFA_iff] at hEq
  exact Bool.eq_iff_iff.mpr (iff_of_eq hEq)

/-- **Myhill–Nerode Minimality of `phinPartialDFA`**: all 7 states are reachable from `0`, all 7
states can reach an accepting state `{0, 2, 5}`, and every pair of distinct states is distinguished
by some suffix `u`. -/
theorem phinPartialDFA_minimal :
    (∀ q : Fin 7, ∃ w : List (Fin 2 × Fin 2), phinPartialDFA.toDFA.eval w = some q) ∧
    (∀ q : Fin 7, ∃ u : List (Fin 2 × Fin 2),
      phinPartialDFA.toDFA.evalFrom (some q) u ∈ phinPartialDFA.toDFA.accept) ∧
    (∀ q₁ q₂ : Fin 7, q₁ ≠ q₂ →
      ∃ u : List (Fin 2 × Fin 2),
        (phinPartialDFA.toDFA.evalFrom (some q₁) u ∈ phinPartialDFA.toDFA.accept) ≠
          (phinPartialDFA.toDFA.evalFrom (some q₂) u ∈ phinPartialDFA.toDFA.accept)) :=
  ⟨phinPartialDFA_reachable, phinPartialDFA_live, fun _ _ hne ↦ phinPartialDFA_distinguishable hne⟩

/-- The live Myhill–Nerode state count of `phinPartialDFA.accepts` is exactly `7`. -/
theorem liveStateCount_phinPartialDFA_accepts : liveStateCount phinPartialDFA.accepts = 7 := by
  have hacc : phinPartialDFA.toDFA.accepts = phinPartialDFA.accepts :=
    phinPartialDFA.accepts_eq_toDFA_accepts.symm
  have hreg : phinPartialDFA.accepts.IsRegular :=
    Language.isRegular_iff.mpr ⟨Option (Fin 7), inferInstance, phinPartialDFA.toDFA, hacc⟩
  have : Finite (LiveNerodeQuotient phinPartialDFA.accepts) :=
    finite_liveNerodeQuotient_of_isRegular hreg
  have hle : liveStateCount phinPartialDFA.accepts ≤ 7 := by
    simpa using liveStateCount_le_of_partialDFA_accepts_eq hacc
  have hge : 7 ≤ liveStateCount phinPartialDFA.accepts := by
    refine le_liveStateCount_of_distinguishable phinPartialDFA.accepts phinReachWord
      (fun q₁ q₂ hne hcong ↦ ?_) (fun q ↦ ?_)
    · rcases phinPartialDFA_distinguishable hne with ⟨u, hdist⟩
      have hiff := phinPartialDFA.accepts.nerodeCongruence_iff_forall.mp hcong u
      rw [← hacc, DFA.mem_accepts, DFA.mem_accepts, DFA.eval_append, DFA.eval_append] at hiff
      have hr₁ : phinPartialDFA.toDFA.eval (phinReachWord q₁) = some q₁ := by
        rw [DFA.eval, PartialDFA.toDFA_start, phinPartialDFA_start,
          phinPartialDFA_toDFA_evalFrom_eq]
        exact phinReachWord_spec q₁
      have hr₂ : phinPartialDFA.toDFA.eval (phinReachWord q₂) = some q₂ := by
        rw [DFA.eval, PartialDFA.toDFA_start, phinPartialDFA_start,
          phinPartialDFA_toDFA_evalFrom_eq]
        exact phinReachWord_spec q₂
      rw [hr₁, hr₂] at hiff
      exact hdist (propext hiff)
    · refine ⟨phinLiveWord q, ?_⟩
      rw [← hacc, DFA.mem_accepts, DFA.eval_append]
      have hr : phinPartialDFA.toDFA.eval (phinReachWord q) = some q := by
        rw [DFA.eval, PartialDFA.toDFA_start, phinPartialDFA_start,
          phinPartialDFA_toDFA_evalFrom_eq]
        exact phinReachWord_spec q
      rw [hr, phinPartialDFA_toDFA_evalFrom_eq, mem_accept_phinPartialDFA_toDFA_iff]
      exact phinLiveWord_spec q
  omega

/-- Every finite partial DFA recognizing `phinPartialDFA.accepts` has at least `7` states. -/
theorem phinPartialDFA_card_le_of_accepts_eq {τ : Type*} [Finite τ]
    (N : PartialDFA (Fin 2 × Fin 2) τ)
    (hN : N.accepts = phinPartialDFA.accepts) : 7 ≤ Nat.card τ := by
  have h := liveStateCount_le_of_partialDFA_accepts_eq
    (N.accepts_eq_toDFA_accepts.symm.trans hN)
  rwa [liveStateCount_phinPartialDFA_accepts] at h

/-! ### Part 3: Theorem 1 — Constructive base-`b` DFAO `A_b` for all `b ≥ 2` -/

/-- Upper bound `4b + 2` on the primary carry `|b [w_r]_F - [e_r]_F|` in `goldenRatioBaseDFAO b`. -/
def carryBoundD (b : ℕ) : ℕ := 4 * b + 2

/-- Explicit formula for `carryBoundD b`. -/
theorem carryBoundD_def (b : ℕ) : carryBoundD b = 4 * b + 2 := by rfl

/-- Upper bound `9b + 4` on the shifted carry `|b [w_r 0]_F - [e_r 0]_F|` in
`goldenRatioBaseDFAO b`. -/
def carryBoundV (b : ℕ) : ℕ := 9 * b + 4

/-- Explicit formula for `carryBoundV b`. -/
theorem carryBoundV_def (b : ℕ) : carryBoundV b = 9 * b + 4 := by rfl

/-- Finite type of bounded carry tuples `(d, dv, pw, pe)` tracking `d = b [w]_F - [e]_F`,
`dv = b [w 0]_F - [e 0]_F`, `pw = zeckParityEval w`, and `pe = zeckParityEval e`. -/
structure CarryTuple (b : ℕ) where
  /-- Bounded primary carry `d = b [w]_F - [e]_F` with `|d| ≤ 4b + 2`. -/
  d : {x : ℤ // x ∈ Finset.Icc (-(carryBoundD b : ℤ)) (carryBoundD b : ℤ)}
  /-- Bounded shifted carry `dv = b [w 0]_F - [e 0]_F` with `|dv| ≤ 9b + 4`. -/
  dv : {x : ℤ // x ∈ Finset.Icc (-(carryBoundV b : ℤ)) (carryBoundV b : ℤ)}
  /-- Zeckendorf parity state of the input word `w`. -/
  pw : ZeckParityState
  /-- Zeckendorf parity state of the nondeterministically guessed multiplier word `e`. -/
  pe : ZeckParityState
  deriving DecidableEq

/-- Equivalence between `CarryTuple b` and a finite product of `Finset.Icc` subtypes and
`ZeckParityState`. -/
def carryTupleEquiv (b : ℕ) :
    CarryTuple b ≃
      {x : ℤ // x ∈ Finset.Icc (-(carryBoundD b : ℤ)) (carryBoundD b : ℤ)} ×
      {x : ℤ // x ∈ Finset.Icc (-(carryBoundV b : ℤ)) (carryBoundV b : ℤ)} ×
      ZeckParityState × ZeckParityState where
  toFun s := (s.d, s.dv, s.pw, s.pe)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

instance instFintypeCarryTuple (b : ℕ) : Fintype (CarryTuple b) :=
  Fintype.ofEquiv _ (carryTupleEquiv b).symm

private theorem zero_mem_Icc_nat (n : ℕ) : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
  Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Nat.cast_nonneg n), Nat.cast_nonneg n⟩

/-- The origin carry tuple `(0, 0, .zero, .zero)` corresponding to the empty prefix `([], [])`. -/
def carryOrigin (b : ℕ) : CarryTuple b where
  d := ⟨0, by exact zero_mem_Icc_nat (carryBoundD b)⟩
  dv := ⟨0, by exact zero_mem_Icc_nat (carryBoundV b)⟩
  pw := .zero
  pe := .zero

@[simp] private theorem carryOrigin_d (b : ℕ) : (carryOrigin b).d.val = 0 := rfl
@[simp] private theorem carryOrigin_dv (b : ℕ) : (carryOrigin b).dv.val = 0 := rfl
@[simp] private theorem carryOrigin_pw (b : ℕ) : (carryOrigin b).pw = .zero := rfl
@[simp] private theorem carryOrigin_pe (b : ℕ) : (carryOrigin b).pe = .zero := rfl

/-- One-step transition relation on `CarryTuple b` on input bit `a : Fin 2` and guessed bit
`eb : Fin 2`. -/
def carryNextBit (b : ℕ) (a eb : Fin 2) (s s' : CarryTuple b) : Bool :=
  (zeckParityStep s.pe eb != .dead) && (s'.pw == zeckParityStep s.pw a) &&
  (s'.pe == zeckParityStep s.pe eb) &&
  (s'.d.val == s.dv.val + (b : ℤ) * (a.val : ℤ) - (eb.val : ℤ)) &&
  (s'.dv.val == s.d.val + s.dv.val + 2 * ((b : ℤ) * (a.val : ℤ) - (eb.val : ℤ)))

/-- Nondeterministic one-step carry transition on input bit `a : Fin 2`, existential over
`eb : Fin 2`. -/
def carryNext (b : ℕ) (a : Fin 2) (s s' : CarryTuple b) : Bool :=
  carryNextBit b a 0 s s' || carryNextBit b a 1 s s'

private theorem carryNextBit_iff (b : ℕ) (a eb : Fin 2) (s s' : CarryTuple b) :
    carryNextBit b a eb s s' = true ↔
      zeckParityStep s.pe eb ≠ .dead ∧ s'.pw = zeckParityStep s.pw a ∧
      s'.pe = zeckParityStep s.pe eb ∧
      s'.d.val = s.dv.val + (b : ℤ) * (a.val : ℤ) - (eb.val : ℤ) ∧
      s'.dv.val = s.d.val + s.dv.val + 2 * ((b : ℤ) * (a.val : ℤ) - (eb.val : ℤ)) := by
  simp [carryNextBit, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, and_assoc]

private theorem carryNext_iff (b : ℕ) (a : Fin 2) (s s' : CarryTuple b) :
    carryNext b a s s' = true ↔ ∃ eb : Fin 2, carryNextBit b a eb s s' = true := by
  rw [carryNext, Bool.or_eq_true]
  refine ⟨fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩), fun ⟨eb, heb⟩ ↦ ?_⟩
  rcases fin2_cases eb with rfl | rfl <;> [exact Or.inl heb; exact Or.inr heb]

/-- Finite state space `Finset (CarryTuple b)` of the deterministic subset-construction DFAO
`goldenRatioBaseDFAO b`. -/
abbrev GoldenRatioState (b : ℕ) : Type := Finset (CarryTuple b)

/-- Deterministic subset-transition function on `GoldenRatioState b`. -/
def carryStepFinset (b : ℕ) (S : GoldenRatioState b) (a : Fin 2) : GoldenRatioState b :=
  Finset.univ.filter (fun s' ↦ ∃ s ∈ S, carryNext b a s s' = true)

private theorem mem_carryStepFinset {b : ℕ} {S : GoldenRatioState b} {a : Fin 2}
    {s' : CarryTuple b} :
    s' ∈ carryStepFinset b S a ↔ ∃ s ∈ S, carryNext b a s s' = true := by
  simp [carryStepFinset]

private theorem carryStepFinset_mono {b : ℕ} {S T : GoldenRatioState b} (hST : S ⊆ T) (a : Fin 2) :
    carryStepFinset b S a ⊆ carryStepFinset b T a := by
  intro s' hs'; rw [mem_carryStepFinset] at hs' ⊢
  rcases hs' with ⟨s, hs, hnext⟩; exact ⟨s, hST hs, hnext⟩

/-- Initial state of `goldenRatioBaseDFAO b`: the subset of carry tuples reached from
`{carryOrigin b}` by iterating leading `'0'` transitions `Fintype.card (CarryTuple b)` times. -/
def carryStartFinset (b : ℕ) : GoldenRatioState b :=
  (fun S ↦ carryStepFinset b S 0)^[Fintype.card (CarryTuple b)] {carryOrigin b}

private theorem carryNext_origin_zero (b : ℕ) :
    carryNext b 0 (carryOrigin b) (carryOrigin b) = true := by
  rw [carryNext_iff]; refine ⟨0, ?_⟩; rw [carryNextBit_iff]; simp

private theorem iterate_carryStepFinset_zero_subset (b : ℕ) (n : ℕ) :
    (fun S ↦ carryStepFinset b S 0)^[n] {carryOrigin b} ⊆
      (fun S ↦ carryStepFinset b S 0)^[n + 1] {carryOrigin b} := by
  induction n with
  | zero =>
    intro s hs; rw [Function.iterate_zero_apply, Finset.mem_singleton] at hs; subst hs
    change carryOrigin b ∈ carryStepFinset b {carryOrigin b} 0
    rw [mem_carryStepFinset]; exact ⟨carryOrigin b, Finset.mem_singleton_self _,
      carryNext_origin_zero b⟩
  | succ n ih =>
    rw [Function.iterate_succ', Function.iterate_succ' (n := n + 1)]
    exact carryStepFinset_mono ih 0

private theorem iterate_carryStepFinset_zero_card_or_fixed (b : ℕ) (n : ℕ) :
    (∃ k < n, (fun S ↦ carryStepFinset b S 0)^[k + 1] {carryOrigin b} =
      (fun S ↦ carryStepFinset b S 0)^[k] {carryOrigin b}) ∨
    n + 1 ≤ ((fun S ↦ carryStepFinset b S 0)^[n] {carryOrigin b}).card := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rcases ih with ⟨k, hk, hfix⟩ | hcard
    · exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, hfix⟩
    · by_cases hEq : (fun S ↦ carryStepFinset b S 0)^[n + 1] {carryOrigin b} =
          (fun S ↦ carryStepFinset b S 0)^[n] {carryOrigin b}
      · exact Or.inl ⟨n, Nat.lt_succ_self n, hEq⟩
      · right
        have hssub : (fun S ↦ carryStepFinset b S 0)^[n] {carryOrigin b} ⊂
            (fun S ↦ carryStepFinset b S 0)^[n + 1] {carryOrigin b} :=
          Finset.ssubset_iff_subset_ne.mpr ⟨iterate_carryStepFinset_zero_subset b n, Ne.symm hEq⟩
        have hlt := Finset.card_lt_card hssub; omega

private theorem iterate_carryStepFinset_zero_eq_of_fixed (b : ℕ) {k : ℕ}
    (hfix : (fun S ↦ carryStepFinset b S 0)^[k + 1] {carryOrigin b} =
      (fun S ↦ carryStepFinset b S 0)^[k] {carryOrigin b}) :
    ∀ m ≥ k, (fun S ↦ carryStepFinset b S 0)^[m] {carryOrigin b} =
      (fun S ↦ carryStepFinset b S 0)^[k] {carryOrigin b} := by
  intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (Nat.le_add_right k d),
      ← Function.iterate_succ_apply' (f := fun S ↦ carryStepFinset b S 0), hfix]

/-- `carryOrigin b` belongs to `carryStartFinset b`. -/
theorem carryOrigin_mem_carryStartFinset (b : ℕ) : carryOrigin b ∈ carryStartFinset b := by
  unfold carryStartFinset
  have h : ∀ n : ℕ, carryOrigin b ∈ (fun S ↦ carryStepFinset b S 0)^[n] {carryOrigin b} := by
    intro n; induction n with
    | zero => exact Finset.mem_singleton_self _
    | succ n ih => exact iterate_carryStepFinset_zero_subset b n ih
  exact h _

/-- `carryStartFinset b` is a fixed point under `carryStepFinset b · 0`. -/
@[simp] theorem carryStepFinset_carryStartFinset_zero (b : ℕ) :
    carryStepFinset b (carryStartFinset b) 0 = carryStartFinset b := by
  let N := Fintype.card (CarryTuple b)
  rcases iterate_carryStepFinset_zero_card_or_fixed b N with ⟨k, hk, hfix⟩ | hcard
  · have hN := iterate_carryStepFinset_zero_eq_of_fixed b hfix N (Nat.le_of_lt hk)
    have hN1 := iterate_carryStepFinset_zero_eq_of_fixed b hfix (N + 1)
      (Nat.le_succ_of_le (Nat.le_of_lt hk))
    unfold carryStartFinset
    rw [← Function.iterate_succ_apply' (f := fun S ↦ carryStepFinset b S 0) N, hN1, hN]
  · exfalso; have hle := Finset.card_le_univ ((fun S ↦ carryStepFinset b S 0)^[N] {carryOrigin b})
    omega

/-- Candidate digit output attached to a single `CarryTuple b`. -/
def carryTupleOutput (b : ℕ) (s : CarryTuple b) : ℕ :=
  (-s.dv.val - (zeckParityOffset s.pe : ℤ) + (b : ℤ) * (zeckParityOffset s.pw : ℤ)).toNat

/-- Acceptance filter on `CarryTuple b` checking `d = 0` and valid states `pw, pe ≠ .dead`. -/
def carryTupleIsBalanced (b : ℕ) (s : CarryTuple b) : Bool :=
  (s.d.val == 0) && (s.pw != .dead) && (s.pe != .dead)

private theorem carryTupleIsBalanced_iff (b : ℕ) (s : CarryTuple b) :
    carryTupleIsBalanced b s = true ↔ s.d.val = 0 ∧ s.pw ≠ .dead ∧ s.pe ≠ .dead := by
  simp [carryTupleIsBalanced, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc]

/-- Output function on `GoldenRatioState b`, taking the supremum of `carryTupleOutput b` over all
balanced tuples in `S`. -/
def carryOutputFinset (b : ℕ) (S : GoldenRatioState b) : ℕ :=
  (S.filter (fun s ↦ carryTupleIsBalanced b s)).sup (carryTupleOutput b)

/-- The constructive finite-state DFAO `A_b` computing `⌊b q φ⌋₊ - b ⌊q φ⌋₊` on any valid
Zeckendorf binary word `w` with `q = [w]_F`, and hence computing the `n`-th base-`b` digit
`phiBaseBDigit b n` of `φ` on input `zeckWord (b ^ n)`. -/
def goldenRatioBaseDFAO (b : ℕ) : TauCeti.DFAO (Fin 2) (GoldenRatioState b) ℕ where
  step := carryStepFinset b
  start := carryStartFinset b
  output := carryOutputFinset b

/-- `(goldenRatioBaseDFAO b).step = carryStepFinset b`. -/
@[simp] theorem goldenRatioBaseDFAO_step (b : ℕ) :
    (goldenRatioBaseDFAO b).step = carryStepFinset b := by rfl

/-- `(goldenRatioBaseDFAO b).start = carryStartFinset b`. -/
@[simp] theorem goldenRatioBaseDFAO_start (b : ℕ) :
    (goldenRatioBaseDFAO b).start = carryStartFinset b := by rfl

/-- `(goldenRatioBaseDFAO b).output = carryOutputFinset b`. -/
@[simp] theorem goldenRatioBaseDFAO_output (b : ℕ) :
    (goldenRatioBaseDFAO b).output = carryOutputFinset b := by rfl

/-- The start state of `goldenRatioBaseDFAO b` has a self-loop on `'0'`. -/
theorem goldenRatioBaseDFAO_hasLeadingZeroLoop (b : ℕ) :
    (goldenRatioBaseDFAO b).step (goldenRatioBaseDFAO b).start 0 =
      (goldenRatioBaseDFAO b).start :=
  carryStepFinset_carryStartFinset_zero b

/-- Prepending a leading `'0'` leaves `(goldenRatioBaseDFAO b).eval` unchanged. -/
theorem goldenRatioBaseDFAO_eval_cons_zero (b : ℕ) (w : List (Fin 2)) :
    (goldenRatioBaseDFAO b).eval (0 :: w) = (goldenRatioBaseDFAO b).eval w := by
  rw [dfao_eval_eq_foldl, dfao_eval_eq_foldl, List.foldl_cons]
  change w.foldl (carryStepFinset b) (carryStepFinset b (carryStartFinset b) 0) =
    w.foldl (carryStepFinset b) (carryStartFinset b)
  rw [carryStepFinset_carryStartFinset_zero]

/-- Prepending `k` leading `'0'`s leaves `(goldenRatioBaseDFAO b).eval` unchanged. -/
@[simp] theorem goldenRatioBaseDFAO_eval_replicate_zero_append (b k : ℕ) (w : List (Fin 2)) :
    (goldenRatioBaseDFAO b).eval (List.replicate k 0 ++ w) = (goldenRatioBaseDFAO b).eval w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, goldenRatioBaseDFAO_eval_cons_zero, ih]

/-- Semantic realization predicate for a `CarryTuple b` on input word `w`: there exists a valid
Zeckendorf word `e` matching the carry equations. -/
def CarryTupleRealized (b : ℕ) (w : List (Fin 2)) (s : CarryTuple b) : Prop :=
  ∃ e : List (Fin 2), IsValidZeckWord e ∧
    s.d.val = (b : ℤ) * (zeckWordEval w : ℤ) - (zeckWordEval e : ℤ) ∧
    s.dv.val = (b : ℤ) * (zeckWordShiftEval w : ℤ) - (zeckWordShiftEval e : ℤ) ∧
    s.pw = zeckParityEval w ∧ s.pe = zeckParityEval e

private theorem carryTupleRealized_step {b : ℕ} {w : List (Fin 2)} {a : Fin 2}
    {s s' : CarryTuple b} (hs : CarryTupleRealized b w s) (hnext : carryNext b a s s' = true) :
    CarryTupleRealized b (w ++ [a]) s' := by
  rcases hs with ⟨e, he_valid, hd, hdv, hpw, hpe⟩
  rw [carryNext_iff] at hnext; rcases hnext with ⟨eb, heb⟩
  rw [carryNextBit_iff] at heb; rcases heb with ⟨hpe_ne, hpw', hpe', hd', hdv'⟩
  refine ⟨e ++ [eb], ?_, ?_, ?_, by rw [hpw', hpw, zeckParityEval_append_singleton],
    by rw [hpe', hpe, zeckParityEval_append_singleton]⟩
  · rw [isValidZeckWord_iff_zeckParityEval_ne_dead, zeckParityEval_append_singleton, ← hpe]
    exact hpe_ne
  · rw [hd', hdv, zeckWordEval_append_singleton, zeckWordEval_append_singleton]; push_cast; ring
  · rw [hdv', hd, hdv, zeckWordShiftEval_append_singleton, zeckWordShiftEval_append_singleton]
    push_cast; ring

private theorem carryTupleRealized_of_mem_carryStartFinset (b : ℕ) :
    ∀ {s : CarryTuple b}, s ∈ carryStartFinset b → CarryTupleRealized b [] s := by
  unfold carryStartFinset; generalize Fintype.card (CarryTuple b) = n
  induction n with
  | zero =>
    intro s hs; rw [Function.iterate_zero_apply, Finset.mem_singleton] at hs; subst hs
    exact ⟨[], isValidZeckWord_nil, by simp, by simp, rfl, rfl⟩
  | succ n ih =>
    intro s' hs'; rw [Function.iterate_succ_apply', mem_carryStepFinset] at hs'
    rcases hs' with ⟨s, hs, hnext⟩; exact carryTupleRealized_step (ih hs) hnext

/-- **Soundness of Reachable Carry Tuples**: every carry tuple `s ∈ (goldenRatioBaseDFAO b).eval w`
is realized by some valid Zeckendorf binary word `e`. -/
theorem carryTupleRealized_of_mem_eval {b : ℕ} {w : List (Fin 2)} {s : CarryTuple b}
    (hs : s ∈ (goldenRatioBaseDFAO b).eval w) : CarryTupleRealized b w s := by
  induction w using List.reverseRecOn generalizing s with
  | nil =>
    rw [TauCeti.DFAO.eval_nil] at hs; exact carryTupleRealized_of_mem_carryStartFinset b hs
  | append_singleton w a ih =>
    rw [TauCeti.DFAO.eval_append_singleton] at hs
    change s ∈ carryStepFinset b ((goldenRatioBaseDFAO b).eval w) a at hs
    rw [mem_carryStepFinset] at hs; rcases hs with ⟨s_prev, hs_prev, hnext⟩
    exact carryTupleRealized_step (ih hs_prev) hnext

/-- Every balanced carry tuple `s ∈ (goldenRatioBaseDFAO b).eval w` on a valid Zeckendorf word `w`
outputs `phiDigitDiff b (zeckWordEval w)`. -/
theorem carryTupleOutput_eq_phiDigitDiff {b : ℕ} {w : List (Fin 2)} (hw : IsValidZeckWord w)
    {s : CarryTuple b} (hs : s ∈ (goldenRatioBaseDFAO b).eval w)
    (hbal : carryTupleIsBalanced b s = true) :
    carryTupleOutput b s = phiDigitDiff b (zeckWordEval w) := by
  rcases carryTupleRealized_of_mem_eval hs with ⟨e, he_valid, hd, hdv, hpw, hpe⟩
  rw [carryTupleIsBalanced_iff] at hbal; rcases hbal with ⟨hd0, _, _⟩
  have he_eval : zeckWordEval e = b * zeckWordEval w := by omega
  have hfloor_w := floor_zeckWordEval_mul_goldenRatio hw
  have hfloor_e := floor_zeckWordEval_mul_goldenRatio he_valid
  have hdiff :
      -s.dv.val - (zeckParityOffset s.pe : ℤ) + (b : ℤ) * (zeckParityOffset s.pw : ℤ) =
        ⌊((b * zeckWordEval w : ℕ) : ℝ) * Real.goldenRatio⌋ -
          (b : ℤ) * ⌊(zeckWordEval w : ℝ) * Real.goldenRatio⌋ := by
    rw [he_eval] at hfloor_e; rw [hfloor_e, hfloor_w, hdv, hpw, hpe]; ring
  have h1 : 0 ≤ ((b * zeckWordEval w : ℕ) : ℝ) * Real.goldenRatio :=
    mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le
  have h2 : 0 ≤ (zeckWordEval w : ℝ) * Real.goldenRatio :=
    mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le
  have hf1 : ⌊((b * zeckWordEval w : ℕ) : ℝ) * Real.goldenRatio⌋ =
      (⌊((b * zeckWordEval w : ℕ) : ℝ) * Real.goldenRatio⌋₊ : ℤ) := by
    rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr h1)]
  have hf2 : ⌊(zeckWordEval w : ℝ) * Real.goldenRatio⌋ =
      (⌊(zeckWordEval w : ℝ) * Real.goldenRatio⌋₊ : ℤ) := by
    rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr h2)]
  rw [carryTupleOutput, hdiff, hf1, hf2, ← Int.natCast_mul, Int.toNat_sub, phiDigitDiff_def]

private theorem fib_add_two_le_three_mul_fib {s : ℕ} (hs : 1 ≤ s) :
    Nat.fib (s + 2) ≤ 3 * Nat.fib s := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · decide
  · have hmono : Nat.fib (s - 1) ≤ Nat.fib s := Nat.fib_mono (by omega)
    have h1 : Nat.fib (s + 1) = Nat.fib (s - 1) + Nat.fib s := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs; simp [Nat.fib_add_two]
    have h2 : Nat.fib (s + 2) = Nat.fib s + Nat.fib (s + 1) := Nat.fib_add_two
    omega

private theorem carry_bounds_of_valid_splits {b : ℕ} (hb : 1 ≤ b)
    {w₁ w₂ e₁ e₂ : List (Fin 2)} (hw₁ : IsValidZeckWord w₁) (hw₂ : IsValidZeckWord w₂)
    (he₁ : IsValidZeckWord e₁) (he₂ : IsValidZeckWord e₂) (hlen : w₂.length = e₂.length)
    (hbalance : b * zeckWordEval (w₁ ++ w₂) = zeckWordEval (e₁ ++ e₂)) :
    let d : ℤ := (b : ℤ) * (zeckWordEval w₁ : ℤ) - (zeckWordEval e₁ : ℤ)
    let dv : ℤ := (b : ℤ) * (zeckWordShiftEval w₁ : ℤ) - (zeckWordShiftEval e₁ : ℤ)
    d ∈ Finset.Icc (-(carryBoundD b : ℤ)) (carryBoundD b : ℤ) ∧
      dv ∈ Finset.Icc (-(carryBoundV b : ℤ)) (carryBoundV b : ℤ) := by
  intro d dv
  have hbinet_w := abs_zeckBinetError_lt_one hw₁
  have hbinet_e := abs_zeckBinetError_lt_one he₁
  rw [abs_lt] at hbinet_w hbinet_e
  have hrel : (dv : ℝ) - Real.goldenRatio * (d : ℝ) =
      (b : ℝ) * zeckBinetError w₁ - zeckBinetError e₁ := by
    dsimp [d, dv]; rw [zeckBinetError_def, zeckBinetError_def]; push_cast; ring
  have hb_nonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hdelta_low : -((b : ℝ) + 1) < (dv : ℝ) - Real.goldenRatio * (d : ℝ) := by
    rw [hrel]; nlinarith [hbinet_w.1, hbinet_e.2]
  have hdelta_high : (dv : ℝ) - Real.goldenRatio * (d : ℝ) < (b : ℝ) + 1 := by
    rw [hrel]; nlinarith [hbinet_w.2, hbinet_e.1]
  have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  by_cases hs : w₂.length = 0
  · have hw₂_nil : w₂ = [] := List.eq_nil_of_length_eq_zero hs
    have he₂_nil : e₂ = [] := List.eq_nil_of_length_eq_zero (hlen.symm.trans hs)
    subst hw₂_nil he₂_nil; simp only [List.append_nil] at hbalance
    have hd0 : d = 0 := by dsimp [d]; omega
    have hd_Cast : (d : ℝ) = 0 := by exact_mod_cast hd0
    rw [hd_Cast, mul_zero, sub_zero] at hdelta_low hdelta_high
    have hdv_low : -((carryBoundV b : ℤ) : ℝ) < (dv : ℝ) := by
      rw [carryBoundV_def]; push_cast; linarith
    have hdv_high : (dv : ℝ) < ((carryBoundV b : ℤ) : ℝ) := by
      rw [carryBoundV_def]; push_cast; linarith
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨Int.le_of_lt (by exact_mod_cast hdv_low),
        Int.le_of_lt (by exact_mod_cast hdv_high)⟩⟩
  · have hs_pos : 1 ≤ w₂.length := Nat.pos_of_ne_zero hs
    have hs_pos_e : 1 ≤ e₂.length := hlen ▸ hs_pos
    have happ_w := zeckWordEval_append w₁ w₂ hs_pos
    have happ_e := zeckWordEval_append e₁ e₂ hs_pos_e
    rw [← hlen] at happ_e
    have hfib_eq : (Nat.fib (w₂.length - 1) : ℤ) * d + (Nat.fib w₂.length : ℤ) * dv =
        (zeckWordEval e₂ : ℤ) - (b : ℤ) * (zeckWordEval w₂ : ℤ) := by
      dsimp [d, dv]
      have hbalZ : (b : ℤ) * (zeckWordEval (w₁ ++ w₂) : ℤ) = (zeckWordEval (e₁ ++ e₂) : ℤ) := by
        exact_mod_cast hbalance
      rw [happ_w, happ_e] at hbalZ; push_cast at hbalZ; linarith
    have hlt_w : zeckWordEval w₂ < Nat.fib (w₂.length + 2) :=
      zeckWordEval_lt_fib_of_isValidZeckWord hw₂
    have hlt_e : zeckWordEval e₂ < Nat.fib (w₂.length + 2) := by
      rw [hlen]; exact zeckWordEval_lt_fib_of_isValidZeckWord he₂
    have hfib3 : Nat.fib (w₂.length + 2) ≤ 3 * Nat.fib w₂.length :=
      fib_add_two_le_three_mul_fib hs_pos
    have hfib_pos : 1 ≤ Nat.fib w₂.length := Nat.fib_pos.mpr hs_pos
    have hfib_low : -(3 * (b : ℝ) * (Nat.fib w₂.length : ℝ)) ≤
        (Nat.fib (w₂.length - 1) : ℝ) * (d : ℝ) + (Nat.fib w₂.length : ℝ) * (dv : ℝ) := by
      have hZ : -(3 * (b : ℤ) * (Nat.fib w₂.length : ℤ)) ≤
          (Nat.fib (w₂.length - 1) : ℤ) * d + (Nat.fib w₂.length : ℤ) * dv := by
        rw [hfib_eq]
        have : (zeckWordEval w₂ : ℤ) ≤ 3 * (Nat.fib w₂.length : ℤ) := by omega
        nlinarith
      exact_mod_cast hZ
    have hfib_high : (Nat.fib (w₂.length - 1) : ℝ) * (d : ℝ) + (Nat.fib w₂.length : ℝ) * (dv : ℝ) ≤
        3 * (b : ℝ) * (Nat.fib w₂.length : ℝ) := by
      have hZ : (Nat.fib (w₂.length - 1) : ℤ) * d + (Nat.fib w₂.length : ℤ) * dv ≤
          3 * (b : ℤ) * (Nat.fib w₂.length : ℤ) := by
        rw [hfib_eq]
        have : (zeckWordEval e₂ : ℤ) ≤ 3 * (Nat.fib w₂.length : ℤ) := by omega
        have : (1 : ℤ) ≤ (b : ℤ) := by omega
        nlinarith
      exact_mod_cast hZ
    have hFs_pos : (0 : ℝ) < (Nat.fib w₂.length : ℝ) := by positivity
    have hFs1_nonneg : (0 : ℝ) ≤ (Nat.fib (w₂.length - 1) : ℝ) := Nat.cast_nonneg _
    have hmul_low := mul_lt_mul_of_pos_left hdelta_low hFs_pos
    have hmul_high := mul_lt_mul_of_pos_left hdelta_high hFs_pos
    have hd_upper_R : (d : ℝ) < (4 * (b : ℝ) + 1) := by
      by_cases hd_nonneg : (0 : ℝ) ≤ (d : ℝ)
      · have hFφd := mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hd_nonneg hφ_gt.le) hFs_pos.le
        have hFs1_d := mul_nonneg hFs1_nonneg hd_nonneg
        have hFd_lt : (Nat.fib w₂.length : ℝ) * (d : ℝ) <
            (Nat.fib w₂.length : ℝ) * (4 * (b : ℝ) + 1) := by linarith
        exact lt_of_mul_lt_mul_left hFd_lt hFs_pos.le
      · push Not at hd_nonneg; linarith
    have hd_lower_R : -(4 * (b : ℝ) + 1) < (d : ℝ) := by
      by_cases hd_nonpos : (d : ℝ) ≤ 0
      · have hφd : Real.goldenRatio * (d : ℝ) ≤ (d : ℝ) := by nlinarith
        have hFφd := mul_le_mul_of_nonneg_left hφd hFs_pos.le
        have hFs1_d := mul_nonpos_of_nonneg_of_nonpos hFs1_nonneg hd_nonpos
        have hFd_gt : (Nat.fib w₂.length : ℝ) * (-(4 * (b : ℝ) + 1)) <
            (Nat.fib w₂.length : ℝ) * (d : ℝ) := by linarith
        exact lt_of_mul_lt_mul_left hFd_gt hFs_pos.le
      · push Not at hd_nonpos; linarith
    have hd_low_Z : -(carryBoundD b : ℤ) ≤ d := by
      have : -((carryBoundD b : ℤ) : ℝ) < (d : ℝ) := by rw [carryBoundD_def]; push_cast; linarith
      exact Int.le_of_lt (by exact_mod_cast this)
    have hd_high_Z : d ≤ (carryBoundD b : ℤ) := by
      have : (d : ℝ) < ((carryBoundD b : ℤ) : ℝ) := by rw [carryBoundD_def]; push_cast; linarith
      exact Int.le_of_lt (by exact_mod_cast this)
    have hdv_low_Z : -(carryBoundV b : ℤ) ≤ dv := by
      have : -((carryBoundV b : ℤ) : ℝ) < (dv : ℝ) := by
        rw [carryBoundV_def]; push_cast; nlinarith
      exact Int.le_of_lt (by exact_mod_cast this)
    have hdv_high_Z : dv ≤ (carryBoundV b : ℤ) := by
      have : (dv : ℝ) < ((carryBoundV b : ℤ) : ℝ) := by
        rw [carryBoundV_def]; push_cast; nlinarith
      exact Int.le_of_lt (by exact_mod_cast this)
    exact ⟨Finset.mem_Icc.mpr ⟨hd_low_Z, hd_high_Z⟩, Finset.mem_Icc.mpr ⟨hdv_low_Z, hdv_high_Z⟩⟩

private theorem exists_balanced_carryTuple_along_padded {b : ℕ} :
    ∀ (w' e : List (Fin 2)), IsValidZeckWord w' → IsValidZeckWord e →
      w'.length = e.length →
      (∀ r ≤ w'.length,
        ((b : ℤ) * (zeckWordEval (w'.take r) : ℤ) - (zeckWordEval (e.take r) : ℤ)) ∈
          Finset.Icc (-(carryBoundD b : ℤ)) (carryBoundD b : ℤ) ∧
        ((b : ℤ) * (zeckWordShiftEval (w'.take r) : ℤ) - (zeckWordShiftEval (e.take r) : ℤ)) ∈
          Finset.Icc (-(carryBoundV b : ℤ)) (carryBoundV b : ℤ)) →
      ∃ s ∈ (goldenRatioBaseDFAO b).eval w',
        s.d.val = (b : ℤ) * (zeckWordEval w' : ℤ) - (zeckWordEval e : ℤ) ∧
        s.dv.val = (b : ℤ) * (zeckWordShiftEval w' : ℤ) - (zeckWordShiftEval e : ℤ) ∧
        s.pw = zeckParityEval w' ∧ s.pe = zeckParityEval e := by
  intro w'; induction w' using List.reverseRecOn with
  | nil =>
    intro e _ _ hlen _; cases e with
    | nil =>
      rw [TauCeti.DFAO.eval_nil]
      exact ⟨carryOrigin b, carryOrigin_mem_carryStartFinset b, by simp, by simp, rfl, rfl⟩
    | cons _ _ => simp at hlen
  | append_singleton w' a ih =>
    intro e hw' he hlen hbox; induction e using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton e eb _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      have hbox_pref : ∀ r ≤ w'.length,
          ((b : ℤ) * (zeckWordEval (w'.take r) : ℤ) - (zeckWordEval (e.take r) : ℤ)) ∈
            Finset.Icc (-(carryBoundD b : ℤ)) (carryBoundD b : ℤ) ∧
          ((b : ℤ) * (zeckWordShiftEval (w'.take r) : ℤ) - (zeckWordShiftEval (e.take r) : ℤ)) ∈
            Finset.Icc (-(carryBoundV b : ℤ)) (carryBoundV b : ℤ) := fun r hr ↦ by
        have h := hbox r (by simp; omega)
        rwa [List.take_append_of_le_length hr, List.take_append_of_le_length (hlen ▸ hr)] at h
      rcases ih e (hw'.prefix ⟨[a], rfl⟩) (he.prefix ⟨[eb], rfl⟩) hlen hbox_pref with
        ⟨s, hs_mem, hd, hdv, hpw, hpe⟩
      have hfull := hbox (w' ++ [a]).length le_rfl
      rw [List.take_length,
        show (w' ++ [a]).length = (e ++ [eb]).length by simp [hlen], List.take_length] at hfull
      let s' : CarryTuple b :=
        { d := ⟨(b : ℤ) * (zeckWordEval (w' ++ [a]) : ℤ) - (zeckWordEval (e ++ [eb]) : ℤ),
            hfull.1⟩
          dv := ⟨(b : ℤ) * (zeckWordShiftEval (w' ++ [a]) : ℤ) -
              (zeckWordShiftEval (e ++ [eb]) : ℤ), hfull.2⟩
          pw := zeckParityEval (w' ++ [a])
          pe := zeckParityEval (e ++ [eb]) }
      refine ⟨s', ?_, rfl, rfl, rfl, rfl⟩
      rw [TauCeti.DFAO.eval_append_singleton]
      change s' ∈ carryStepFinset b ((goldenRatioBaseDFAO b).eval w') a
      rw [mem_carryStepFinset]; refine ⟨s, hs_mem, ?_⟩
      rw [carryNext_iff]; refine ⟨eb, ?_⟩; rw [carryNextBit_iff]
      have hpe_ne : zeckParityStep s.pe eb ≠ .dead := by
        rw [hpe, ← zeckParityEval_append_singleton]
        exact (isValidZeckWord_iff_zeckParityEval_ne_dead (e ++ [eb])).mp he
      refine ⟨hpe_ne, by simp [s', hpw], by simp [s', hpe], ?_, ?_⟩
      · dsimp [s']; rw [hdv, zeckWordEval_append_singleton, zeckWordEval_append_singleton]
        push_cast; ring
      · dsimp [s']
        rw [hd, hdv, zeckWordShiftEval_append_singleton, zeckWordShiftEval_append_singleton]
        push_cast; ring

private theorem isValidZeckWord_replicate_zero_append (k : ℕ) {w : List (Fin 2)}
    (hw : IsValidZeckWord w) : IsValidZeckWord (List.replicate k 0 ++ w) := by
  induction k with
  | zero => exact hw
  | succ k ih => simpa [List.replicate_succ] using ih

/-- **Existence of a Balanced Carry Tuple**: for every `1 ≤ b` and every valid Zeckendorf binary
word `w`, `(goldenRatioBaseDFAO b).eval w` contains a balanced carry tuple `s`. -/
theorem exists_balanced_carryTuple_mem_eval {b : ℕ} (hb : 1 ≤ b) {w : List (Fin 2)}
    (hw : IsValidZeckWord w) :
    ∃ s ∈ (goldenRatioBaseDFAO b).eval w, carryTupleIsBalanced b s = true := by
  let e₀ := zeckWord (b * zeckWordEval w)
  let L := max w.length e₀.length
  let w' := List.replicate (L - w.length) 0 ++ w
  let e := List.replicate (L - e₀.length) 0 ++ e₀
  have hw'_valid : IsValidZeckWord w' := isValidZeckWord_replicate_zero_append _ hw
  have he_valid : IsValidZeckWord e :=
    isValidZeckWord_replicate_zero_append _ (isValidZeckWord_zeckWord _)
  have hlen : w'.length = e.length := by simp [w', e, L]
  have hbal_eval : b * zeckWordEval w' = zeckWordEval e := by simp [w', e, e₀]
  have hbox : ∀ r ≤ w'.length,
      ((b : ℤ) * (zeckWordEval (w'.take r) : ℤ) - (zeckWordEval (e.take r) : ℤ)) ∈
        Finset.Icc (-(carryBoundD b : ℤ)) (carryBoundD b : ℤ) ∧
      ((b : ℤ) * (zeckWordShiftEval (w'.take r) : ℤ) - (zeckWordShiftEval (e.take r) : ℤ)) ∈
        Finset.Icc (-(carryBoundV b : ℤ)) (carryBoundV b : ℤ) := fun r _ ↦
    carry_bounds_of_valid_splits hb (hw'_valid.prefix (List.take_prefix r w'))
      (hw'_valid.suffix (List.drop_suffix r w')) (he_valid.prefix (List.take_prefix r e))
      (he_valid.suffix (List.drop_suffix r e)) (by simp [hlen])
      (by simpa [List.take_append_drop] using hbal_eval)
  rcases exists_balanced_carryTuple_along_padded w' e hw'_valid he_valid hlen hbox with
    ⟨s, hs_mem, hd, _, hpw, hpe⟩
  rw [goldenRatioBaseDFAO_eval_replicate_zero_append] at hs_mem
  refine ⟨s, hs_mem, ?_⟩
  rw [carryTupleIsBalanced_iff]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hpw]; exact (isValidZeckWord_iff_zeckParityEval_ne_dead w').mp hw'_valid
  · rw [hpe]; exact (isValidZeckWord_iff_zeckParityEval_ne_dead e).mp he_valid

/-- **Correctness of `goldenRatioBaseDFAO b` on all valid Zeckendorf words**: for every `1 ≤ b` and
every valid Zeckendorf binary word `w`, `goldenRatioBaseDFAO b` outputs
`phiDigitDiff b (zeckWordEval w) = ⌊b [w]_F φ⌋₊ - b ⌊[w]_F φ⌋₊`. -/
theorem goldenRatioBaseDFAO_output_eval {b : ℕ} (hb : 1 ≤ b) {w : List (Fin 2)}
    (hw : IsValidZeckWord w) :
    (goldenRatioBaseDFAO b).output ((goldenRatioBaseDFAO b).eval w) =
      phiDigitDiff b (zeckWordEval w) := by
  change carryOutputFinset b ((goldenRatioBaseDFAO b).eval w) = phiDigitDiff b (zeckWordEval w)
  unfold carryOutputFinset
  rcases exists_balanced_carryTuple_mem_eval hb hw with ⟨s₀, hs₀_mem, hs₀_bal⟩
  apply le_antisymm
  · apply Finset.sup_le; intro s hs; rw [Finset.mem_filter] at hs
    rw [carryTupleOutput_eq_phiDigitDiff hw hs.1 hs.2]
  · rw [← carryTupleOutput_eq_phiDigitDiff hw hs₀_mem hs₀_bal]
    exact Finset.le_sup (f := carryTupleOutput b) (Finset.mem_filter.mpr ⟨hs₀_mem, hs₀_bal⟩)

/-- **Constructive Base-`b` Golden-Ratio Digit Automaton Theorem**: for all integers `b ≥ 2` and
all `n : ℕ`, running the finite-state DFAO `goldenRatioBaseDFAO b` on `zeckWord (b ^ n)` outputs
the `n`-th base-`b` digit `phiBaseBDigit b n` to the right of the radix point of `φ`. -/
theorem goldenRatioBaseDFAO_computes_phiBaseBDigit {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (goldenRatioBaseDFAO b).output ((goldenRatioBaseDFAO b).eval (zeckWord (b ^ n))) =
      phiBaseBDigit b n := by
  rw [goldenRatioBaseDFAO_output_eval (by omega) (isValidZeckWord_zeckWord (b ^ n)),
    zeckWordEval_zeckWord, phiDigitDiff_pow]

/-- **Existential statement of the main base-`b` golden-ratio DFAO theorem**: for every integer
`b ≥ 2`, there exists a finite-state DFAO `A_b` that, on input the Zeckendorf representation
`zeckWord (b ^ n)` of `b ^ n`, computes the `n`-th base-`b` fractional digit `phiBaseBDigit b n`
of `φ`. -/
theorem exists_dfao_phiBaseBDigit (b : ℕ) (hb : 2 ≤ b) :
    ∃ (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin 2) σ ℕ),
      ∀ n : ℕ, A.output (A.eval (zeckWord (b ^ n))) = phiBaseBDigit b n :=
  ⟨GoldenRatioState b, inferInstance, goldenRatioBaseDFAO b,
    goldenRatioBaseDFAO_computes_phiBaseBDigit hb⟩

/-- **Canonical existential statement of the main base-`b` golden-ratio DFAO theorem**: for every
integer `b ≥ 2`, there exists a finite-state DFAO `A` with output alphabet `Fin b` whose start
state loops on `'0'`, which computes `phiDigitDiff b (zeckWordEval w)` on every valid Zeckendorf
binary word `w`, and which computes `phiBaseBDigit b n` on `zeckWord (b ^ n)` for every `n : ℕ`. -/
theorem exists_dfao_phiBaseBDigit_canonical (b : ℕ) (hb : 2 ≤ b) :
    ∃ (σ : Type) (_ : Fintype σ) (A : TauCeti.DFAO (Fin 2) σ (Fin b)),
      A.step A.start 0 = A.start ∧
      (∀ w : List (Fin 2), IsValidZeckWord w →
        (A.output (A.eval w)).val = phiDigitDiff b (zeckWordEval w)) ∧
      (∀ n : ℕ, (A.output (A.eval (zeckWord (b ^ n)))).val = phiBaseBDigit b n) := by
  let A : TauCeti.DFAO (Fin 2) (GoldenRatioState b) (Fin b) :=
    (goldenRatioBaseDFAO b).mapOutput (fun d ↦ ⟨min d (b - 1), by omega⟩)
  have hvalid : ∀ w : List (Fin 2), IsValidZeckWord w →
      (A.output (A.eval w)).val = phiDigitDiff b (zeckWordEval w) := by
    intro w hw
    have hout : (goldenRatioBaseDFAO b).output ((goldenRatioBaseDFAO b).eval w) =
        phiDigitDiff b (zeckWordEval w) :=
      goldenRatioBaseDFAO_output_eval (by omega) hw
    have hlt : phiDigitDiff b (zeckWordEval w) < b :=
      phiDigitDiff_lt (by omega) (zeckWordEval w)
    simp only [A, TauCeti.DFAO.eval_mapOutput, TauCeti.DFAO.mapOutput_output]
    rw [hout]
    omega
  refine ⟨GoldenRatioState b, inferInstance, A, ?_, hvalid, fun n ↦ ?_⟩
  · simp only [A, TauCeti.DFAO.mapOutput_step, TauCeti.DFAO.mapOutput_start]
    exact goldenRatioBaseDFAO_hasLeadingZeroLoop b
  · rw [hvalid (zeckWord (b ^ n)) (isValidZeckWord_zeckWord (b ^ n)),
      zeckWordEval_zeckWord, phiDigitDiff_pow]

end Papers.arxiv_2405_02727
