module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Martens, Anton Wijs, "An Evaluation of
   Massively Parallel Algorithms for DFA Minimization", arXiv:2410.22764,
   https://arxiv.org/abs/2410.22764, DOI: https://doi.org/10.4204/EPTCS.409.13. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.FLTS.LTSToFLTS
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2410_22764.Defs
public import Papers.arxiv_2410_22764.NaivePR
public import Papers.arxiv_2410_22764.SortPR
public import Papers.arxiv_2410_22764.TransitiveClosure
public import Papers.arxiv_2410_22764.TransPR

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.GCD.Basic

/-!
# Benchmark Families and VLTS Conversion (`arXiv:2410.22764`, Section 4.1)

This module formalizes all three benchmark constructions of Martens and Wijs, *An Evaluation of
Massively Parallel Algorithms for DFA Minimization* (`arXiv:2410.22764`, Section 4.1,
`main.tex:789-974`), together with unconditional non-degenerate joint-hypothesis witnesses for the
minimization algorithms.

## Main definitions

* `Papers.arxiv_2410_22764.fibWord` and `Papers.arxiv_2410_22764.fibDFA`: Fibonacci words
  `w_n` and unary cyclic Fibonacci automata `Fib_n` (`main.tex:791-842`, Figure 2 left).
* `Papers.arxiv_2410_22764.bitSplitter`: the bit-splitter family `B_n` (`main.tex:844-949`,
  Figure 2 right).
* `Papers.arxiv_2410_22764.detLTSToDFA`, `powersetDetLTS`, and `ltsToDFA`: powerset
  determinization and sink completion converting an LTS into a trace-accepting DFA
  (`main.tex:952-970`).
* `Papers.arxiv_2410_22764.redundantExampleDFA`: a concrete 4-state reachable non-minimal DFA
  with 3-state minimal quotient, used for joint non-vacuity verification.

## Main results

* `Papers.arxiv_2410_22764.fibDFA_isMinimal`: every Fibonacci automaton `Fib_n` is minimal with
  `Nat.fib (n + 1)` states (proved via coprimality of bit counts).
* `Papers.arxiv_2410_22764.fibWord_almost_comm`, `fibDFA_naivePR_lower_bound`, and
  `fibDFA_sortPR_exact_iterations`: for every `n ≥ 2`, `Fib_n` has a state pair with shortest
  distinguishing word of length `|w_n| - 2`, forcing linear iteration count `|w_n| - 2` for both
  `naivePR` and `sortPR` (`main.tex:670-672, 794-796, 1036`).
* `Papers.arxiv_2410_22764.bitSplitter_cards`, `bitSplitter_step_fresh`, and
  `bitSplitter_step_old`: state/alphabet cardinalities (`2^n` and `n - 1`) and verification of
  the inductive definition of `B_{n+1}` from `B_n` (`main.tex:897-899, 914-940`), plus
  `bitSplitter_three_fig2` matching all transitions of Figure 2 right (`main.tex:844-888`).
* `Papers.arxiv_2410_22764.bitSplitter_kStepEquiv_iff`, `bitSplitter_block_card`, and
  `bitSplitter_naivePR_exact_iterations`: exact equal-size bisection at every step, state
  minimality (`2^n` inequivalent states), and exact `n - 1` iterations for both `sortPR` and
  `naivePR` (`main.tex:897-903, 944-948`).
* `Papers.arxiv_2410_22764.bitSplitter_tr_idemp` and `bitSplitter_closureStep_eq_tr`: every
  transition in `B_n` is idempotent, so partial transitive closure adds no new transitions
  (`main.tex:1047-1050`).
* `Papers.arxiv_2410_22764.detLTSToDFA_language_eq` and `ltsToDFA_language_eq`: the VLTS
  determinization-and-completion DFA accepts exactly the trace language `lts.traces q_0`
  (`main.tex:968-969`).
* `Papers.arxiv_2410_22764.all_algorithms_nonvacuity_witness`: unconditional joint non-vacuity
  witness on a concrete reachable reducible 4-state DFA.
-/

public section

namespace Papers.arxiv_2410_22764

open Cslib Cslib.Automata

section FibonacciDFAs

/-- Binary Fibonacci words `w_0 = 1`, `w_1 = 0`, `w_{n+2} = w_{n+1} · w_n`
(`main.tex:798-806`, encoding `1` as `true` and `0` as `false`). -/
def fibWord : ℕ → List Bool
  | 0 => [true]
  | 1 => [false]
  | n + 2 => fibWord (n + 1) ++ fibWord n

@[simp]
theorem fibWord_zero : fibWord 0 = [true] := by rfl

@[simp]
theorem fibWord_one : fibWord 1 = [false] := by rfl

@[simp]
theorem fibWord_succ_succ (n : ℕ) : fibWord (n + 2) = fibWord (n + 1) ++ fibWord n := by rfl

/-- Verification of the initial Fibonacci words `w_2, w_3, w_4, w_5` listed at
`main.tex:800-805`. -/
theorem fibWord_initial_values :
    fibWord 2 = [false, true] ∧
    fibWord 3 = [false, true, false] ∧
    fibWord 4 = [false, true, false, false, true] ∧
    fibWord 5 = [false, true, false, false, true, false, true, false] := by
  decide

/-- Length of `w_n` equals `Nat.fib (n + 1)`. -/
theorem fibWord_length (n : ℕ) : (fibWord n).length = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [fibWord_succ_succ, List.length_append, ih (k + 1) (by omega), ih k (by omega)]
      exact (Nat.add_comm _ _).trans (Nat.fib_add_two (n := k + 1)).symm

/-- Every Fibonacci word `w_n` has positive length. -/
theorem fibWord_length_pos (n : ℕ) : 0 < (fibWord n).length := by
  rw [fibWord_length]
  exact Nat.fib_pos.mpr (Nat.succ_pos n)

/-- Count of `1`-bits (`true`) in `w_{n+1}` equals `Nat.fib n`. -/
theorem fibWord_count_true_succ (n : ℕ) : (fibWord (n + 1)).count true = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      rw [fibWord_succ_succ, List.count_append, ih (k + 1) (by omega), ih k (by omega),
        Nat.fib_add_two, Nat.add_comm]

/-- The number of `1`-bits in `w_n` is coprime to `|w_n|` for every `n : ℕ`. -/
theorem fibWord_count_true_coprime_length (n : ℕ) :
    Nat.Coprime ((fibWord n).count true) (fibWord n).length := by
  cases n with
  | zero => simp [fibWord]
  | succ k =>
    rw [fibWord_count_true_succ, fibWord_length, Nat.fib_add_two, Nat.add_comm,
      Nat.coprime_add_self_right]
    exact Nat.fib_coprime_fib_succ k

/-- The Fibonacci automaton `Fib_n = (Q, {a}, δ, F, q_0)` (`main.tex:808-817`, Figure 2 left):
a cyclic unary DFA of length `|w_n|` whose accepting states are the positions `i` with
`w_n[i] = 1`. -/
def fibDFA (n : ℕ) : DA.FinAcc (Fin (fibWord n).length) (Fin 1) where
  tr q _ := ⟨(q.val + 1) % (fibWord n).length, Nat.mod_lt _ (fibWord_length_pos n)⟩
  start := ⟨0, fibWord_length_pos n⟩
  accept := {q | (fibWord n)[q.val]'q.isLt = true}

@[simp]
theorem fibDFA_tr_val (n : ℕ) (q : Fin (fibWord n).length) (a : Fin 1) :
    ((fibDFA n).tr q a).val = (q.val + 1) % (fibWord n).length := by rfl

@[simp]
theorem fibDFA_mem_accept_iff (n : ℕ) (q : Fin (fibWord n).length) :
    q ∈ (fibDFA n).accept ↔ (fibWord n)[q.val]'q.isLt = true := by rfl

/-- Verification of Figure 2 left (`main.tex:820-842`): `Fib_5` has `8` states and its accepting
states are exactly `{q_1, q_4, q_6}`. -/
theorem fibDFA_five_fig2 :
    (fibWord 5).length = 8 ∧
    ∀ q : Fin (fibWord 5).length,
      q ∈ (fibDFA 5).accept ↔ q.val = 1 ∨ q.val = 4 ∨ q.val = 6 := by
  refine ⟨by decide, ?_⟩
  intro q
  rw [fibDFA_mem_accept_iff]
  fin_cases q <;> decide

/-- Exact multistep state index in `fibDFA n`: reading `w` shifts mod `|w_n|` by `w.length`. -/
theorem fibDFA_mtr_val (n : ℕ) (q : Fin (fibWord n).length) (w : List (Fin 1)) :
    ((fibDFA n).mtr q w).val = (q.val + w.length) % (fibWord n).length := by
  induction w generalizing q with
  | nil =>
    simp only [FLTS.mtr_nil_eq, List.length_nil, Nat.add_zero]
    exact (Nat.mod_eq_of_lt q.isLt).symm
  | cons a u ih =>
    rw [mtr_cons, ih, fibDFA_tr_val]
    simp only [List.length_cons, Nat.mod_add_mod]
    congr 1
    omega

/-- Exact multistep acceptance criterion for `fibDFA n`. -/
private theorem fibDFA_mtr_mem_accept_iff (n : ℕ) (q : Fin (fibWord n).length) (w : List (Fin 1)) :
    (fibDFA n).mtr q w ∈ (fibDFA n).accept ↔
      (fibWord n)[(q.val + w.length) % (fibWord n).length]'(Nat.mod_lt _
        (fibWord_length_pos n)) = true := by
  rw [fibDFA_mem_accept_iff]
  have hval := fibDFA_mtr_val n q w
  have heq : (fibWord n)[((fibDFA n).mtr q w).val]'((fibDFA n).mtr q w).isLt =
      (fibWord n)[(q.val + w.length) % (fibWord n).length]'(Nat.mod_lt _
        (fibWord_length_pos n)) := by
    congr 1
  rw [heq]

/-- Every state of `fibDFA n` is reachable from `q_0`. -/
theorem fibDFA_allReachable (n : ℕ) : AllReachable (fibDFA n) := by
  rw [allReachable_iff]
  intro q
  refine ⟨List.replicate q.val 0, ?_⟩
  ext
  rw [fibDFA_mtr_val]
  change (0 + (List.replicate q.val (0 : Fin 1)).length) % (fibWord n).length = q.val
  simp only [List.length_replicate, Nat.zero_add]
  exact Nat.mod_eq_of_lt q.isLt

/-- Periodicity subgroup helper: if `f : ℕ → Bool` is periodic with periods `r₁` and `r₂`, then
it is also periodic with period `Nat.gcd r₁ r₂`. -/
private theorem periodic_gcd {f : ℕ → Bool} {a b : ℕ}
    (ha : ∀ i, f (i + a) = f i) (hb : ∀ i, f (i + b) = f i) :
    ∀ i, f (i + Nat.gcd a b) = f i := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0
      simpa only [Nat.gcd_zero_right] using ha
    · have hmod : ∀ i, f (i + a % b) = f i := by
        have hmul : ∀ m i, f (i + m * b) = f i := by
          intro m
          induction m with
          | zero => intro i; simp
          | succ m ihm =>
            intro i
            have : i + (m + 1) * b = (i + m * b) + b := by ring
            rw [this, hb, ihm]
        intro i
        have hdiv := Nat.div_add_mod a b
        have h1 : f (i + a) = f i := ha i
        have h2 : i + a = (i + a % b) + (a / b) * b := by
          have : b * (a / b) = (a / b) * b := Nat.mul_comm _ _
          omega
        rw [h2, hmul] at h1
        exact h1
      rw [Nat.gcd_comm a b, Nat.gcd_rec, Nat.gcd_comm]
      have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
      exact ih (a % b) hlt hb hmod

/-- Count of `true` entries in `l` equals the cardinality of matching indices in `Fin l.length`. -/
private theorem list_count_true_eq_card_filter (l : List Bool) :
    l.count true = (Finset.univ.filter fun i : Fin l.length ↦ l[i.val]'i.isLt = true).card := by
  induction l with
  | nil => simp
  | cons b rest ih =>
    rw [List.count_cons, ih]
    have hsplit :
        (Finset.univ.filter fun i : Fin (b :: rest).length ↦ (b :: rest)[i.val]'i.isLt = true).card
        = (if b = true then 1 else 0) +
          (Finset.univ.filter fun i : Fin rest.length ↦ rest[i.val]'i.isLt = true).card := by
      let S := Finset.univ.filter (fun i : Fin (rest.length + 1) ↦ (b :: rest)[i.val]'i.isLt = true)
      let T := (Finset.univ.filter (fun i : Fin rest.length ↦ rest[i.val]'i.isLt = true)).map
        ⟨Fin.succ, Fin.succ_injective _⟩
      have hcardT : T.card =
          (Finset.univ.filter fun i : Fin rest.length ↦ rest[i.val]'i.isLt = true).card :=
        Finset.card_map _
      have h0not : (0 : Fin (rest.length + 1)) ∉ T := by
        simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        rintro ⟨i, _, hi⟩
        exact Fin.succ_ne_zero i hi
      by_cases hb : b = true
      · have hST : S = insert 0 T := by
          ext i
          cases i using Fin.cases with
          | zero =>
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
              List.getElem_cons_zero, hb, Finset.mem_insert, true_or]
          | succ j =>
            simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
              List.getElem_cons_succ, Finset.mem_insert, Fin.succ_ne_zero, false_or,
              Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right]
        change S.card = _
        rw [hST, Finset.card_insert_of_notMem h0not, hcardT]
        simp only [hb, ↓reduceIte, Nat.add_comm]
      · have hbf : b = false := Bool.eq_false_iff.mpr hb
        have hST : S = T := by
          ext i
          cases i using Fin.cases with
          | zero =>
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero,
              List.getElem_cons_zero, hbf, Bool.false_eq_true, false_iff]
            exact h0not
          | succ j =>
            simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
              List.getElem_cons_succ, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj,
              exists_eq_right]
        change S.card = _
        rw [hST, hcardT]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [hsplit]
    cases b <;> simp [Nat.add_comm]

/-- Primitivity of `fibWord n`: all `|w_n|` states of `fibDFA n` are pairwise inequivalent. -/
theorem fibDFA_stateEquiv_iff (n : ℕ) (q₁ q₂ : Fin (fibWord n).length) :
    StateEquiv (fibDFA n) q₁ q₂ ↔ q₁ = q₂ := by
  constructor
  · intro h
    by_contra hne
    let L := (fibWord n).length
    have hL : 0 < L := fibWord_length_pos n
    let f : ℕ → Bool := fun i ↦ (fibWord n)[i % L]'(Nat.mod_lt i hL)
    have hfL : ∀ i, f (i + L) = f i := by
      intro i; simp only [f, Nat.add_mod_right]
    let k := (q₂.val + L - q₁.val) % L
    have hk_pos : 0 < k := by
      have h1 := q₁.isLt; have h2 := q₂.isLt
      have hval : q₁.val ≠ q₂.val := fun hv ↦ hne (Fin.ext hv)
      by_cases hle : q₁.val ≤ q₂.val
      · have : (q₂.val + L - q₁.val) % L = q₂.val - q₁.val := by
          have : q₂.val + L - q₁.val = (q₂.val - q₁.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have : (q₂.val + L - q₁.val) % L = q₂.val + L - q₁.val := Nat.mod_eq_of_lt (by omega)
        omega
    have hk_lt : k < L := Nat.mod_lt _ hL
    have hfk : ∀ i, f (i + k) = f i := by
      intro i
      let r := (i + L - q₁.val) % L
      have hw := (stateEquiv_iff _ _ _).mp h (List.replicate r 0)
      rw [fibDFA_mtr_mem_accept_iff, fibDFA_mtr_mem_accept_iff] at hw
      simp only [List.length_replicate] at hw
      have hmod1 : (q₁.val + r) % L = i % L := by
        have h1 := q₁.isLt
        dsimp only [r]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : q₁.val + (i + L - q₁.val) = i + L := by omega
        rw [this, Nat.add_mod_right]
      have hmod2 : (q₂.val + r) % L = (i + k) % L := by
        have h1 := q₁.isLt
        dsimp only [r, k]
        rw [Nat.add_mod q₂.val, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod i, Nat.mod_mod, ← Nat.add_mod]
        have : q₂.val + (i + L - q₁.val) = i + (q₂.val + L - q₁.val) := by omega
        rw [this]
      change (fibWord n)[(i + k) % L]'(Nat.mod_lt _ hL) = (fibWord n)[i % L]'(Nat.mod_lt _ hL)
      have h1' : (fibWord n)[(q₁.val + r) % L]'(Nat.mod_lt _ hL) =
          (fibWord n)[i % L]'(Nat.mod_lt _ hL) := by congr 1
      have h2' : (fibWord n)[(q₂.val + r) % L]'(Nat.mod_lt _ hL) =
          (fibWord n)[(i + k) % L]'(Nat.mod_lt _ hL) := by congr 1
      rw [← h1', ← h2']
      cases hb1 : (fibWord n)[(q₁.val + r) % L]'(Nat.mod_lt _ hL) <;>
        cases hb2 : (fibWord n)[(q₂.val + r) % L]'(Nat.mod_lt _ hL)
      · rfl
      · exfalso; have := hw.mpr hb2; rw [hb1] at this; cases this
      · exfalso; have := hw.mp hb1; rw [hb2] at this; cases this
      · rfl
    let d := Nat.gcd k L
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left L hk_pos
    have hd_dvd : d ∣ L := Nat.gcd_dvd_right k L
    have hd_le : d ≤ k := Nat.gcd_le_left L hk_pos
    have hfd : ∀ i, f (i + d) = f i := periodic_gcd hfk hfL
    have hfd_mul : ∀ m i, f (i + m * d) = f i := by
      intro m
      induction m with
      | zero => intro i; simp
      | succ m ihm =>
        intro i
        have : i + (m + 1) * d = (i + m * d) + d := by ring
        rw [this, hfd, ihm]
    let m := L / d
    have hm_mul : m * d = L := Nat.div_mul_cancel hd_dvd
    have hm_ge : 2 ≤ m := by
      by_contra hlt; push Not at hlt
      have : m * d ≤ 1 * d := Nat.mul_le_mul_right d (by omega)
      omega
    -- Count of `true` in `Fin L` is `m` times the count in `Fin d`.
    let A := Finset.univ.filter fun i : Fin L ↦ f i.val = true
    let B := Finset.univ.filter fun j : Fin d ↦ f j.val = true
    have hA_eq : (fibWord n).count true = A.card := by
      rw [list_count_true_eq_card_filter]
      congr 1; ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, f]
      have hget : (fibWord n)[i.val % L]'(Nat.mod_lt _ hL) = (fibWord n)[i.val]'i.isLt := by
        congr 1; exact Nat.mod_eq_of_lt i.isLt
      rw [hget]
    have hcard_mul : A.card = m * B.card := by
      let e : Fin L ≃ Fin m × Fin d :=
        { toFun := fun i ↦ (⟨i.val / d, by
              have := i.isLt
              exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hm_mul]; exact this)⟩,
            ⟨i.val % d, Nat.mod_lt _ hd_pos⟩)
          invFun := fun p ↦ ⟨p.1.val * d + p.2.val, by
            have h1 := p.1.isLt; have h2 := p.2.isLt
            have h3 : (p.1.val + 1) * d ≤ m * d := Nat.mul_le_mul_right d h1
            rw [Nat.add_mul, one_mul, hm_mul] at h3
            omega⟩
          left_inv := fun i ↦ by
            ext; dsimp only
            rw [Nat.mul_comm, Nat.div_add_mod]
          right_inv := fun ⟨q, r⟩ ↦ by
            ext
            · dsimp only
              rw [Nat.mul_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
            · dsimp only
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt] }
      have hmap : A.map e.toEmbedding = (Finset.univ : Finset (Fin m)) ×ˢ B := by
        ext ⟨q, r⟩
        simp only [A, B, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply, Finset.mem_product]
        constructor
        · rintro ⟨i, hi, hpair⟩
          have hi_eq : i = e.symm (q, r) := (e.eq_symm_apply).mpr hpair
          subst hi_eq
          have hval : (e.symm (q, r)).val = r.val + q.val * d := by
            change q.val * d + r.val = r.val + q.val * d; omega
          rw [hval, hfd_mul] at hi
          exact hi
        · intro hr
          refine ⟨e.symm (q, r), ?_, e.apply_symm_apply (q, r)⟩
          have hval : (e.symm (q, r)).val = r.val + q.val * d := by
            change q.val * d + r.val = r.val + q.val * d; omega
          rw [hval, hfd_mul]
          exact hr
      have h1 := congrArg Finset.card hmap
      rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hcop := fibWord_count_true_coprime_length n
    have hdiv_c : m ∣ (fibWord n).count true := ⟨B.card, by rw [hA_eq, hcard_mul]⟩
    have hdiv_L : m ∣ L := ⟨d, hm_mul.symm⟩
    have hm1 : m ∣ 1 := hcop ▸ Nat.dvd_gcd hdiv_c hdiv_L
    have := Nat.le_of_dvd (by omega) hm1
    omega
  · rintro rfl
    exact StateEquiv.refl _ _

/-- Every Fibonacci DFA `Fib_n` is already minimal (`Table 2: Size output = N`). -/
theorem fibDFA_isMinimal (n : ℕ) :
    (fibDFA n).IsMinimalAutomaton (Acceptor.language (fibDFA n)) :=
  isMinimal_of_stateEquiv_eq (fibDFA n) (fibDFA_allReachable n)
    (fun _ _ h ↦ (fibDFA_stateEquiv_iff n _ _).mp h)

/-- Almost-commutativity of Fibonacci words: for every `n ≥ 2`, `w_{n-1} · w_{n-2}` and
`w_{n-2} · w_{n-1}` share a common prefix `p` of length `|w_n| - 2` and differ on their last two
bits (`ab` vs `ba`, `a ≠ b`). -/
theorem fibWord_almost_comm (n : ℕ) (hn : 2 ≤ n) :
    ∃ (p : List Bool) (a b : Bool),
      p.length = (fibWord n).length - 2 ∧ a ≠ b ∧
      fibWord (n - 1) ++ fibWord (n - 2) = p ++ [a, b] ∧
      fibWord (n - 2) ++ fibWord (n - 1) = p ++ [b, a] := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨[], false, true, by decide, by decide, by decide, by decide⟩
  | succ k hk ih =>
    obtain ⟨p, a, b, hplen, hab, h1, h2⟩ := ih
    have hk_eq : fibWord k = fibWord (k - 1) ++ fibWord (k - 2) := by
      have : k = (k - 2) + 2 := by omega
      conv_lhs => rw [this, fibWord_succ_succ]
      have h1' : k - 2 + 1 = k - 1 := by omega
      rw [h1']
    refine ⟨fibWord (k - 1) ++ p, b, a, ?_, hab.symm, ?_, ?_⟩
    · have hlen_k : (fibWord (k + 1)).length = (fibWord k).length + (fibWord (k - 1)).length := by
        have : k + 1 = (k - 1) + 2 := by omega
        conv_lhs => rw [this, fibWord_succ_succ, List.length_append]
        have h1' : k - 1 + 1 = k := by omega
        rw [h1']
      have h2le : 2 ≤ (fibWord k).length := by
        rw [hk_eq, h1, List.length_append]; simp
      simp only [List.length_append, hplen]
      omega
    · have hk1 : k + 1 - 1 = k := by omega
      have hk2 : k + 1 - 2 = k - 1 := by omega
      rw [hk1, hk2, hk_eq, List.append_assoc, h2, ← List.append_assoc]
    · have hk1 : k + 1 - 1 = k := by omega
      have hk2 : k + 1 - 2 = k - 1 := by omega
      rw [hk1, hk2, hk_eq, h1, ← List.append_assoc]

/-- For `n ≥ 2`, the length of `w_{n-1}` is strictly less than the length of `w_n`. -/
theorem fibWord_length_pred_lt {n : ℕ} (hn : 2 ≤ n) :
    (fibWord (n - 1)).length < (fibWord n).length := by
  have h : n = (n - 2) + 2 := by omega
  rw [h, fibWord_succ_succ, List.length_append]
  have h1 : n - 2 + 1 = n - 1 := by omega
  rw [← h, h1]
  have := fibWord_length_pos (n - 2)
  omega

/-- Hardest state pair in `Fib_n` (`n ≥ 2`, `main.tex:670-672, 794-796, 1036`): the states `q_0`
and `q_{|w_{n-1}|}` are `t`-step equivalent for every `t < |w_n| - 2`, and distinguished at
length `|w_n| - 2`. -/
theorem fibDFA_hard_pair (n : ℕ) (hn : 2 ≤ n) :
    let q₀ : Fin (fibWord n).length := ⟨0, fibWord_length_pos n⟩
    let q₁ : Fin (fibWord n).length := ⟨(fibWord (n - 1)).length, fibWord_length_pred_lt hn⟩
    (∀ t < (fibWord n).length - 2, KStepEquiv (fibDFA n) t q₀ q₁) ∧
    ¬ KStepEquiv (fibDFA n) ((fibWord n).length - 2) q₀ q₁ := by
  intro q₀ q₁
  obtain ⟨p, a, b, hplen, hab, h1, h2⟩ := fibWord_almost_comm n hn
  have hwn : fibWord n = fibWord (n - 1) ++ fibWord (n - 2) := by
    have : n = (n - 2) + 2 := by omega
    conv_lhs => rw [this, fibWord_succ_succ]
    have h1' : n - 2 + 1 = n - 1 := by omega
    rw [h1']
  have hlen_sum : (fibWord n).length = (fibWord (n - 1)).length + (fibWord (n - 2)).length := by
    rw [hwn, List.length_append]
  -- Helper: indexing `w_n` shifted by `|w_{n-1}|` equals indexing `w_{n-2} ++ w_{n-1}`.
  have hshift : ∀ j (hj : j < (fibWord n).length),
      (fibWord n)[((fibWord (n - 1)).length + j) % (fibWord n).length]'(Nat.mod_lt _
        (fibWord_length_pos n)) =
      (fibWord (n - 2) ++ fibWord (n - 1))[j]'(by rw [List.length_append]; omega) := by
    intro j hj
    by_cases hsmall : j < (fibWord (n - 2)).length
    · have hmod : ((fibWord (n - 1)).length + j) % (fibWord n).length =
          (fibWord (n - 1)).length + j := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      have hgetL : (fibWord n)[(fibWord (n - 1)).length + j]'(by omega) =
          (fibWord (n - 2))[j]'hsmall := by
        simp only [hwn, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [hgetL, List.getElem_append_left hsmall]
    · have hmod : ((fibWord (n - 1)).length + j) % (fibWord n).length =
          j - (fibWord (n - 2)).length := by
        have : (fibWord (n - 1)).length + j =
            (j - (fibWord (n - 2)).length) + (fibWord n).length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      have hlt1 : j - (fibWord (n - 2)).length < (fibWord (n - 1)).length := by omega
      have hgetL : (fibWord n)[j - (fibWord (n - 2)).length]'(by omega) =
          (fibWord (n - 1))[j - (fibWord (n - 2)).length]'hlt1 := by
        simp only [hwn, List.getElem_append_left hlt1]
      rw [hgetL, List.getElem_append_right (by omega)]
  constructor
  · intro t ht
    rw [kStepEquiv_iff]
    intro w hw
    rw [fibDFA_mtr_mem_accept_iff, fibDFA_mtr_mem_accept_iff]
    have hj : w.length < (fibWord n).length := by omega
    have hj_p : w.length < p.length := by omega
    have h0mod : (q₀.val + w.length) % (fibWord n).length = w.length := by
      change (0 + w.length) % (fibWord n).length = w.length
      rw [Nat.zero_add, Nat.mod_eq_of_lt hj]
    have h0val : (fibWord n)[(q₀.val + w.length) % (fibWord n).length]'(Nat.mod_lt _
        (fibWord_length_pos n)) = p[w.length]'hj_p := by
      have hidx : (fibWord n)[(q₀.val + w.length) % (fibWord n).length]'(Nat.mod_lt _
          (fibWord_length_pos n)) = (fibWord n)[w.length]'hj := by congr 1
      rw [hidx]
      simp only [hwn, h1, List.getElem_append_left hj_p]
    have h1val : (fibWord n)[(q₁.val + w.length) % (fibWord n).length]'(Nat.mod_lt _
        (fibWord_length_pos n)) = p[w.length]'hj_p := by
      change (fibWord n)[((fibWord (n - 1)).length + w.length) % (fibWord n).length]'(Nat.mod_lt _
        (fibWord_length_pos n)) = _
      rw [hshift w.length hj]
      simp only [h2, List.getElem_append_left hj_p]
    rw [h0val, h1val]
  · rw [kStepEquiv_iff]
    intro hk
    let j := (fibWord n).length - 2
    have h2le : 2 ≤ (fibWord n).length := by
      rw [hwn, h1, List.length_append]; simp
    have hj : j < (fibWord n).length := by omega
    have hw := hk (List.replicate j 0) (by simp only [List.length_replicate]; exact le_refl j)
    rw [fibDFA_mtr_mem_accept_iff, fibDFA_mtr_mem_accept_iff] at hw
    simp only [List.length_replicate] at hw
    have h0mod : (q₀.val + j) % (fibWord n).length = j := by
      change (0 + j) % (fibWord n).length = j
      rw [Nat.zero_add, Nat.mod_eq_of_lt hj]
    have h0val : (fibWord n)[(q₀.val + j) % (fibWord n).length]'(Nat.mod_lt _
        (fibWord_length_pos n)) = a := by
      have hidx : (fibWord n)[(q₀.val + j) % (fibWord n).length]'(Nat.mod_lt _
          (fibWord_length_pos n)) = (fibWord n)[j]'hj := by congr 1
      rw [hidx]
      simp only [hwn, h1, List.getElem_append_right (by omega : p.length ≤ j)]
      have hsub : j - p.length = 0 := by omega
      simp only [hsub, List.getElem_cons_zero]
    have h1val : (fibWord n)[(q₁.val + j) % (fibWord n).length]'(Nat.mod_lt _
        (fibWord_length_pos n)) = b := by
      change (fibWord n)[((fibWord (n - 1)).length + j) % (fibWord n).length]'(Nat.mod_lt _
        (fibWord_length_pos n)) = _
      rw [hshift j hj]
      simp only [h2, List.getElem_append_right (by omega : p.length ≤ j)]
      have hsub : j - p.length = 0 := by omega
      simp only [hsub, List.getElem_cons_zero]
    rw [h0val, h1val] at hw
    cases a <;> cases b <;> simp_all

/-- Linear iteration lower bound for `naivePR` on `Fib_n` (`main.tex:670-672, 794-796, 1036`):
in any `t < |w_n| - 2` iterations (under any CRCW leader election), `naivePR` fails to separate
all inequivalent states of `Fib_n`. -/
theorem fibDFA_naivePR_lower_bound (n : ℕ) (hn : 2 ≤ n) {t : ℕ} (ht : t < (fibWord n).length - 2)
    {qf qn : Fin (fibWord n).length} {b : Fin (fibWord n).length → Fin (fibWord n).length}
    (hrun : NaivePRRun (fibDFA n) t (initLeaderBlock (fibDFA n) qf qn) b) :
    ∃ q₀ q₁, q₀ ≠ q₁ ∧ b q₀ = b q₁ := by
  refine ⟨⟨0, fibWord_length_pos n⟩, ⟨(fibWord (n - 1)).length, fibWord_length_pred_lt hn⟩,
    ?_, ?_⟩
  · intro heq
    have hval := congrArg Fin.val heq
    have hpos := fibWord_length_pos (n - 1)
    dsimp only at hval
    omega
  · exact naivePRRun_coarser_kStepEquiv hrun _ _ ((fibDFA_hard_pair n hn).1 t ht)

/-- Exact iteration count for `sortPR` on `Fib_n` (`main.tex:670-672, 1036`): `sortPR` does not
separate all states in any `t < |w_n| - 2` iterations, and separates all states at `t = |w_n| - 2`.
-/
theorem fibDFA_sortPR_exact_iterations (n : ℕ) (hn : 2 ≤ n) :
    (∀ t < (fibWord n).length - 2, ∀ b, SortPRRun (fibDFA n) t (initSortBlock (fibDFA n)) b →
      ∃ q₀ q₁, q₀ ≠ q₁ ∧ b q₀ = b q₁) ∧
    (∀ b, SortPRRun (fibDFA n) ((fibWord n).length - 2) (initSortBlock (fibDFA n)) b →
      ∀ q₀ q₁, b q₀ = b q₁ ↔ q₀ = q₁) := by
  constructor
  · intro t ht b hrun
    refine ⟨⟨0, fibWord_length_pos n⟩, ⟨(fibWord (n - 1)).length, fibWord_length_pred_lt hn⟩,
      ?_, ?_⟩
    · intro heq
      have hval := congrArg Fin.val heq
      have hpos := fibWord_length_pos (n - 1)
      dsimp only at hval
      omega
    · exact (sortPRRun_iff_kStepEquiv hrun _ _).mpr ((fibDFA_hard_pair n hn).1 t ht)
  · intro b hrun q₀ q₁
    rw [sortPRRun_iff_kStepEquiv hrun q₀ q₁]
    have hcard : Fintype.card (Fin (fibWord n).length) = (fibWord n).length := Fintype.card_fin _
    have hk := kStepEquiv_card_sub_two_iff_stateEquiv (fibDFA n) q₀ q₁
    rw [hcard] at hk
    rw [hk, fibDFA_stateEquiv_iff]

end FibonacciDFAs

section BitSplitters

/-- Transition function of the bit-splitter automaton `B_n` (`main.tex:914-940`):
state `s : Fin n → Bool` represents a length-`n` bitstring `s(0)s(1)...s(n-1)`, and symbol
`a : Fin (n - 1)` represents letter `a_{n - 1 - a.val}` acting at bit position `a.val`. -/
def bitSplitterTr (n : ℕ) (s : Fin n → Bool) (a : Fin (n - 1)) : Fin n → Bool :=
  fun j ↦
    if j.val < a.val then s j
    else if s ⟨a.val + 1, by omega⟩ then
      if j.val = a.val then !(s j) else false
    else s j

/-- The bit-splitter automaton `B_n` (`n ≥ 1`, `main.tex:895-949`, Figure 2 right).
Following `main.tex:905-911`, `B_n` has no distinguished start state in the LTS setting; we set
`start := fun _ ↦ false` as a canonical placeholder while studying its state-equivalence partition.
-/
def bitSplitter (n : ℕ) (hn : 1 ≤ n) : DA.FinAcc (Fin n → Bool) (Fin (n - 1)) where
  tr := bitSplitterTr n
  start := fun _ ↦ false
  accept := {s | s ⟨0, by omega⟩ = true}

/-- Bitstring prefixing `b · σ` used in the inductive definition of `B_{n+1}` (`main.tex:921`). -/
def consBit {n : ℕ} (b : Bool) (σ : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cases b σ

@[simp]
theorem bitSplitter_tr (n : ℕ) (hn : 1 ≤ n) (s : Fin n → Bool) (a : Fin (n - 1)) :
    (bitSplitter n hn).tr s a = bitSplitterTr n s a := by rfl

@[simp]
theorem bitSplitter_mem_accept_iff (n : ℕ) (hn : 1 ≤ n) (s : Fin n → Bool) :
    s ∈ (bitSplitter n hn).accept ↔ s ⟨0, by omega⟩ = true := by rfl

/-- State-space and alphabet cardinalities of `B_n`: `|Q_n| = 2^n` and `|Σ_n| = n - 1`
(`main.tex:897-899`). -/
theorem bitSplitter_cards (n : ℕ) :
    Fintype.card (Fin n → Bool) = 2 ^ n ∧ Fintype.card (Fin (n - 1)) = n - 1 := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, and_self]

/-- Inductive step of `B_{n+1}` for the fresh symbol `a_n` (`0 : Fin n`, `main.tex:928-937`):
`δ_{n+1}(b·σ, a_n) = (!b)·0^n` if `σ[0] = 1`, and `b·σ` otherwise. -/
theorem bitSplitter_step_fresh (n : ℕ) (hn : 1 ≤ n) (b : Bool) (σ : Fin n → Bool) :
    (bitSplitter (n + 1) (by omega)).tr (consBit b σ) ⟨0, by omega⟩ =
      if σ ⟨0, by omega⟩ then consBit (!b) (fun _ ↦ false) else consBit b σ := by
  funext j
  have h1 : consBit b σ ⟨1, by omega⟩ = σ ⟨0, by omega⟩ := by
    change Fin.cases b σ (Fin.succ ⟨0, by omega⟩) = σ ⟨0, by omega⟩
    rw [Fin.cases_succ]
  cases j using Fin.cases with
  | zero =>
    change bitSplitterTr (n + 1) (consBit b σ) ⟨0, by omega⟩ 0 = _
    unfold bitSplitterTr
    have h01 : (⟨(⟨0, by omega⟩ : Fin n).val + 1, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ := rfl
    rw [h01, h1]
    by_cases hσ : σ ⟨0, by omega⟩ = true
    · simp only [Fin.val_zero, lt_irrefl, hσ, ↓reduceIte, consBit, Fin.cases_zero]
    · simp only [Fin.val_zero, lt_irrefl, hσ, Bool.false_eq_true, ↓reduceIte, consBit,
        Fin.cases_zero]
  | succ i =>
    change bitSplitterTr (n + 1) (consBit b σ) ⟨0, by omega⟩ i.succ = _
    unfold bitSplitterTr
    have h01 : (⟨(⟨0, by omega⟩ : Fin n).val + 1, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ := rfl
    rw [h01, h1]
    by_cases hσ : σ ⟨0, by omega⟩ = true
    · simp only [Fin.val_succ, Nat.not_lt_zero, Nat.succ_ne_zero, hσ, ↓reduceIte, consBit,
        Fin.cases_succ]
    · simp only [Fin.val_succ, Nat.not_lt_zero, hσ, Bool.false_eq_true, ↓reduceIte, consBit,
        Fin.cases_succ]

/-- Inductive step of `B_{n+1}` for inherited symbols `a_m ∈ Σ_n` (`main.tex:925-928`):
`δ_{n+1}(b·σ, a_m) = b · δ_n(σ, a_m)`. -/
theorem bitSplitter_step_old (n : ℕ) (hn : 1 ≤ n) (b : Bool) (σ : Fin n → Bool)
    (a : Fin (n - 1)) :
    (bitSplitter (n + 1) (by omega)).tr (consBit b σ) ⟨a.val + 1, by omega⟩ =
      consBit b ((bitSplitter n hn).tr σ a) := by
  funext j
  cases j using Fin.cases with
  | zero =>
    change bitSplitterTr (n + 1) (consBit b σ) ⟨a.val + 1, by omega⟩ 0 = b
    unfold bitSplitterTr
    simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, consBit, Fin.cases_zero]
  | succ i =>
    change bitSplitterTr (n + 1) (consBit b σ) ⟨a.val + 1, by omega⟩ i.succ =
      bitSplitterTr n σ a i
    unfold bitSplitterTr
    have h1 : consBit b σ ⟨a.val + 1 + 1, by omega⟩ = σ ⟨a.val + 1, by omega⟩ := by
      change Fin.cases b σ (Fin.succ ⟨a.val + 1, by omega⟩) = σ ⟨a.val + 1, by omega⟩
      rw [Fin.cases_succ]
    have hi : consBit b σ i.succ = σ i := by
      change Fin.cases b σ i.succ = σ i; rw [Fin.cases_succ]
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff, h1, hi]

/-- Concrete verification of all transitions of `B_3` against Figure 2 right (`main.tex:844-888`),
where `a₁ = ⟨1, _⟩` and `a₂ = ⟨0, _⟩`. -/
theorem bitSplitter_three_fig2 :
    let B := bitSplitter 3 (by omega)
    let st (x y z : Bool) : Fin 3 → Bool :=
      fun i ↦ match i.val with | 0 => x | 1 => y | _ => z
    let a1 : Fin 2 := ⟨1, by omega⟩
    let a2 : Fin 2 := ⟨0, by omega⟩
    B.tr (st false false false) a1 = st false false false ∧
    B.tr (st false false false) a2 = st false false false ∧
    B.tr (st false false true) a1 = st false true false ∧
    B.tr (st false false true) a2 = st false false true ∧
    B.tr (st false true false) a1 = st false true false ∧
    B.tr (st false true false) a2 = st true false false ∧
    B.tr (st false true true) a1 = st false false false ∧
    B.tr (st false true true) a2 = st true false false ∧
    B.tr (st true false false) a1 = st true false false ∧
    B.tr (st true false false) a2 = st true false false ∧
    B.tr (st true false true) a1 = st true true false ∧
    B.tr (st true false true) a2 = st true false true ∧
    B.tr (st true true false) a1 = st true true false ∧
    B.tr (st true true false) a2 = st false false false ∧
    B.tr (st true true true) a1 = st true false false ∧
    B.tr (st true true true) a2 = st false false false := by
  decide

/-- Exact `t`-step equivalence on `B_n` (`t < n`): two bitstring states are `t`-step equivalent
if and only if they agree on their first `t + 1` bits (`j ≤ t`). -/
theorem bitSplitter_kStepEquiv_iff (n : ℕ) (hn : 1 ≤ n) {t : ℕ} (ht : t < n)
    (s₁ s₂ : Fin n → Bool) :
    KStepEquiv (bitSplitter n hn) t s₁ s₂ ↔ ∀ j : Fin n, j.val ≤ t → s₁ j = s₂ j := by
  induction t generalizing s₁ s₂ with
  | zero =>
    rw [kStepEquiv_zero_iff, bitSplitter_mem_accept_iff, bitSplitter_mem_accept_iff]
    constructor
    · intro h j hj
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
      rw [hj0]
      cases h1 : s₁ ⟨0, by omega⟩ <;> cases h2 : s₂ ⟨0, by omega⟩ <;> simp_all
    · intro h
      rw [h ⟨0, by omega⟩ (le_refl 0)]
  | succ t ih =>
    rw [kStepEquiv_succ_iff, ih (by omega)]
    constructor
    · rintro ⟨hpre, htr⟩ j hj
      by_cases hle : j.val ≤ t
      · exact hpre j hle
      · have hjeq : j = ⟨t + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hjeq]
        have hstep := (ih (by omega) _ _).mp (htr ⟨t, by omega⟩) ⟨t, by omega⟩ (le_refl t)
        simp only [bitSplitter_tr, bitSplitterTr, lt_irrefl, ↓reduceIte] at hstep
        have ht_eq : s₁ ⟨t, by omega⟩ = s₂ ⟨t, by omega⟩ := hpre ⟨t, by omega⟩ (le_refl t)
        cases h1 : s₁ ⟨t + 1, by omega⟩ <;> cases h2 : s₂ ⟨t + 1, by omega⟩
        · rfl
        · exfalso
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ht_eq] at hstep
          cases hb : s₂ ⟨t, by omega⟩ <;> simp [hb] at hstep
        · exfalso
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ht_eq] at hstep
          cases hb : s₂ ⟨t, by omega⟩ <;> simp [hb] at hstep
        · rfl
    · intro hall
      refine ⟨fun j hj ↦ hall j (Nat.le_succ_of_le hj), fun a ↦ (ih (by omega) _ _).mpr ?_⟩
      intro j hj
      simp only [bitSplitter_tr, bitSplitterTr]
      by_cases hlt : j.val < a.val
      · simp only [hlt, ↓reduceIte]
        exact hall j (by omega)
      · have ha : a.val ≤ t := by omega
        have h1 : s₁ ⟨a.val + 1, by omega⟩ = s₂ ⟨a.val + 1, by omega⟩ :=
          hall ⟨a.val + 1, by omega⟩ (by dsimp only; omega)
        have hj' : s₁ j = s₂ j := hall j (by omega)
        simp only [hlt, ↓reduceIte, h1, hj']

/-- All `2^n` states of `B_n` are pairwise inequivalent (`Table 2: Size output = 2^n`). -/
theorem bitSplitter_stateEquiv_iff (n : ℕ) (hn : 1 ≤ n) (s₁ s₂ : Fin n → Bool) :
    StateEquiv (bitSplitter n hn) s₁ s₂ ↔ s₁ = s₂ := by
  constructor
  · intro h
    funext j
    exact ((bitSplitter_kStepEquiv_iff n hn (t := n - 1) (by omega) s₁ s₂).mp
      (h.toKStepEquiv (n - 1))) j (by have := j.isLt; omega)
  · rintro rfl
    exact StateEquiv.refl _ _

/-- Exact equal-size bisection property of `B_n` (`main.tex:899-900, 944-946`):
every `t`-step block (`t < n`) has cardinality `2^(n - 1 - t)`, so going from `t` to `t + 1`
splits every block into two subblocks of equal cardinality `2^(n - 2 - t)`. -/
theorem bitSplitter_block_card (n : ℕ) (hn : 1 ≤ n) {t : ℕ} (ht : t < n) (s : Fin n → Bool) :
    Nat.card {x : Fin n → Bool // KStepEquiv (bitSplitter n hn) t s x} = 2 ^ (n - 1 - t) := by
  let e1 : {x : Fin n → Bool // KStepEquiv (bitSplitter n hn) t s x} ≃
      {x : Fin n → Bool // ∀ j : Fin n, j.val ≤ t → s j = x j} :=
    Equiv.subtypeEquivRight fun x ↦ bitSplitter_kStepEquiv_iff n hn ht s x
  let e2 : {x : Fin n → Bool // ∀ j : Fin n, j.val ≤ t → s j = x j} ≃
      (Fin (n - 1 - t) → Bool) :=
    { toFun := fun x i ↦ x.1 ⟨t + 1 + i.val, by have := i.isLt; omega⟩
      invFun := fun f ↦
        ⟨fun j ↦ if h : j.val ≤ t then s j else f ⟨j.val - (t + 1), by have := j.isLt; omega⟩,
          fun j hj ↦ by simp only [hj, ↓reduceDIte]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext j
        by_cases hj : j.val ≤ t
        · simp only [hj, ↓reduceDIte, hx j hj]
        · simp only [hj, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      right_inv := fun f ↦ by
        funext i
        have hnot : ¬ (t + 1 + i.val ≤ t) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; ext; dsimp only; omega }
  rw [Nat.card_congr (e1.trans e2), Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Exact logarithmic iteration count of `naivePR` on `B_n` (`main.tex:901-903`, Table 2):
under EVERY valid CRCW execution of `naivePR` from any valid initial leaders `qf ∈ F`, `qn ∉ F`,
the block partition at step `t < n` coincides with exact `t`-step equivalence, so `naivePR`
stabilizes in exact `n - 1 = log₂ |Q_n| - 1` iterations. -/
theorem bitSplitter_naivePR_exact_iterations (n : ℕ) (hn : 1 ≤ n)
    {qf qn : Fin n → Bool} (hqf : qf ∈ (bitSplitter n hn).accept)
    (hqn : qn ∉ (bitSplitter n hn).accept)
    {t : ℕ} (ht : t < n) {b : (Fin n → Bool) → (Fin n → Bool)}
    (hrun : NaivePRRun (bitSplitter n hn) t (initLeaderBlock (bitSplitter n hn) qf qn) b) :
    (∀ s₁ s₂, b s₁ = b s₂ ↔ ∀ j : Fin n, j.val ≤ t → s₁ j = s₂ j) ∧
    (t = n - 1 → NaivePRStable (bitSplitter n hn) b) ∧
    (t < n - 1 → ¬ NaivePRStable (bitSplitter n hn) b) := by
  let B := bitSplitter n hn
  have hmain : ∀ t' (ht' : t' < n) (b' : (Fin n → Bool) → (Fin n → Bool)),
      NaivePRRun B t' (initLeaderBlock B qf qn) b' →
      ∀ s₁ s₂, b' s₁ = b' s₂ ↔ ∀ j : Fin n, j.val ≤ t' → s₁ j = s₂ j := by
    intro t' ht' b' hrun'
    induction t' generalizing b' with
    | zero =>
      cases hrun' with
      | refl _ =>
        intro s₁ s₂
        have hne : qf ≠ qn := fun h ↦ hqn (h ▸ hqf)
        constructor
        · intro heq
          have hacc : s₁ ∈ B.accept ↔ s₂ ∈ B.accept :=
            (initLeaderBlock_isLeaderPartition B hqf hqn).respects_accept s₁ s₂ heq
          exact (bitSplitter_kStepEquiv_iff n hn (t := 0) (by omega) s₁ s₂).mp
            ((kStepEquiv_zero_iff B s₁ s₂).mpr hacc)
        · intro hall
          exact initLeaderBlock_of_kStepEquiv_zero B qf qn
            ((bitSplitter_kStepEquiv_iff n hn (t := 0) (by omega) s₁ s₂).mpr hall)
    | succ t' ih =>
      cases hrun' with
      | step hprev he =>
        rename_i b₁ nl
        have hb₁_part :=
          naivePRRun_isLeaderPartition hprev (initLeaderBlock_isLeaderPartition B hqf hqn)
        have hb₁_iff := ih (by omega) b₁ hprev
        -- Characterize `NaiveSplits B b₁ s`: `s` splits iff bit `t' + 1` differs from its leader.
        have hsplit_iff : ∀ s : Fin n → Bool,
            NaiveSplits B b₁ s ↔ s ⟨t' + 1, by omega⟩ ≠ (b₁ s) ⟨t' + 1, by omega⟩ := by
          intro s
          have hpre : ∀ j : Fin n, j.val ≤ t' → s j = (b₁ s) j :=
            (hb₁_iff s (b₁ s)).mp (hb₁_part.idemp s).symm
          rw [naiveSplits_iff]
          constructor
          · rintro ⟨a, hne⟩
            by_contra hbit
            apply hne
            rw [hb₁_iff]
            intro j hj
            simp only [B, bitSplitter_tr, bitSplitterTr]
            by_cases hlt : j.val < a.val
            · simp only [hlt, ↓reduceIte]; exact hpre j hj
            · have ha : a.val ≤ t' := by omega
              have h1 : s ⟨a.val + 1, by omega⟩ = (b₁ s) ⟨a.val + 1, by omega⟩ := by
                by_cases ha_eq : a.val = t'
                · have hfin : (⟨a.val + 1, by omega⟩ : Fin n) = ⟨t' + 1, by omega⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [hfin]; exact hbit
                · exact hpre ⟨a.val + 1, by omega⟩ (by dsimp only; omega)
              simp only [hlt, ↓reduceIte, h1, hpre j hj]
          · intro hbit
            refine ⟨⟨t', by omega⟩, ?_⟩
            intro heq
            have hstep := (hb₁_iff _ _).mp heq ⟨t', by omega⟩ (le_refl t')
            simp only [B, bitSplitter_tr, bitSplitterTr, lt_irrefl, ↓reduceIte] at hstep
            have ht_eq : s ⟨t', by omega⟩ = (b₁ s) ⟨t', by omega⟩ :=
              hpre ⟨t', by omega⟩ (le_refl t')
            cases h1 : s ⟨t' + 1, by omega⟩ <;> cases h2 : (b₁ s) ⟨t' + 1, by omega⟩
            · exact hbit (h1.trans h2.symm)
            · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ht_eq] at hstep
              cases hb : (b₁ s) ⟨t', by omega⟩ <;> simp [hb] at hstep
            · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ht_eq] at hstep
              cases hb : (b₁ s) ⟨t', by omega⟩ <;> simp [hb] at hstep
            · exact hbit (h1.trans h2.symm)
        intro s₁ s₂
        constructor
        · intro heq
          have hb1eq : b₁ s₁ = b₁ s₂ := naivePRStep_refines B hb₁_part he heq
          have hpre := (hb₁_iff s₁ s₂).mp hb1eq
          intro j hj
          by_cases hle : j.val ≤ t'
          · exact hpre j hle
          · have hjeq : j = ⟨t' + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hjeq]
            by_cases hsp1 : NaiveSplits B b₁ s₁ <;> by_cases hsp2 : NaiveSplits B b₁ s₂
            · have h1 := (hsplit_iff s₁).mp hsp1
              have h2 := (hsplit_iff s₂).mp hsp2
              rw [hb1eq] at h1
              cases hc1 : s₁ ⟨t' + 1, by omega⟩ <;> cases hc2 : s₂ ⟨t' + 1, by omega⟩ <;>
                cases hc3 : (b₁ s₂) ⟨t' + 1, by omega⟩ <;> simp_all
            · exfalso
              rw [naivePRStep_of_splits B b₁ nl hsp1,
                naivePRStep_of_not_splits B b₁ nl hsp2, hb1eq] at heq
              have hnl_sp : NaiveSplits B b₁ (nl (b₁ s₂)) :=
                he.splits (b₁ s₂) ⟨s₁, hb1eq, hsp1⟩
              rw [heq] at hnl_sp
              exact not_naiveSplits_of_leader B (hb₁_part.idemp s₂) hnl_sp
            · exfalso
              rw [naivePRStep_of_not_splits B b₁ nl hsp1,
                naivePRStep_of_splits B b₁ nl hsp2, hb1eq] at heq
              have hnl_sp : NaiveSplits B b₁ (nl (b₁ s₂)) :=
                he.splits (b₁ s₂) ⟨s₂, rfl, hsp2⟩
              rw [← heq] at hnl_sp
              exact not_naiveSplits_of_leader B (hb₁_part.idemp s₂) hnl_sp
            · have h1 := (hsplit_iff s₁).not.mp hsp1
              have h2 := (hsplit_iff s₂).not.mp hsp2
              rw [Classical.not_not.mp h1, Classical.not_not.mp h2, hb1eq]
        · intro hall
          have hk : KStepEquiv B (t' + 1) s₁ s₂ :=
            (bitSplitter_kStepEquiv_iff n hn ht' s₁ s₂).mpr hall
          exact naivePRRun_coarser_kStepEquiv (.step hprev he) s₁ s₂ hk
  have hb_iff := hmain t ht b hrun
  refine ⟨hb_iff, ?_, ?_⟩
  · intro hteq
    rw [naivePRStable_iff]
    intro s a
    have hself : b s = s := by
      have hid := (naivePRRun_isLeaderPartition hrun
        (initLeaderBlock_isLeaderPartition B hqf hqn)).idemp s
      have hpre := (hb_iff (b s) s).mp hid
      funext j
      exact hpre j (by have := j.isLt; omega)
    rw [hself]
  · intro htlt hst
    have hcorr := naivePR_correct_of_stable B
      (naivePRRun_isLeaderPartition hrun (initLeaderBlock_isLeaderPartition B hqf hqn)) hst
    let s₀ : Fin n → Bool := fun _ ↦ false
    let s₁ : Fin n → Bool := fun j ↦ decide (j.val = t + 1)
    have hbeq : b s₀ = b s₁ := (hb_iff s₀ s₁).mpr (fun j hj ↦ by
      simp only [s₀, s₁, decide_eq_false (by omega : j.val ≠ t + 1)])
    have hst_eq := (bitSplitter_stateEquiv_iff n hn s₀ s₁).mp ((hcorr s₀ s₁).mp hbeq)
    have hval := congrFun hst_eq ⟨t + 1, by omega⟩
    simp [s₀, s₁] at hval

/-- Every letter in the bit-splitter `B_n` acts idempotently: `δ_n(δ_n(s, a), a) = δ_n(s, a)`. -/
theorem bitSplitter_tr_idemp (n : ℕ) (hn : 1 ≤ n) (s : Fin n → Bool) (a : Fin (n - 1)) :
    (bitSplitter n hn).tr ((bitSplitter n hn).tr s a) a = (bitSplitter n hn).tr s a := by
  have hfix : ∀ t : Fin n → Bool, t ⟨a.val + 1, by omega⟩ = false → bitSplitterTr n t a = t := by
    intro t ht
    funext j
    unfold bitSplitterTr
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  simp only [bitSplitter_tr]
  by_cases hs : s ⟨a.val + 1, by omega⟩ = true
  · apply hfix
    unfold bitSplitterTr
    have hnotlt : ¬ (a.val + 1 < a.val) := by omega
    have hnotEq : a.val + 1 ≠ a.val := by omega
    simp only [hnotlt, hs, hnotEq, ↓reduceIte]
  · rw [hfix s (Bool.eq_false_iff.mpr hs), hfix s (Bool.eq_false_iff.mpr hs)]

/-- Partial transitive closure adds no new transitions to `B_n` (`main.tex:1047-1050`):
for every exponent `i`, `δ_n^T(s, a^(2^i)) = δ_n(s, a)`. -/
theorem bitSplitter_closureStep_eq_tr (n : ℕ) (hn : 1 ≤ n) (i : ℕ)
    (s : Fin n → Bool) (a : Fin (n - 1)) :
    closureStep (bitSplitter n hn) i s a = (bitSplitter n hn).tr s a := by
  induction i generalizing s with
  | zero => exact closureStep_zero _ _ _
  | succ i ih =>
    rw [closureStep_succ, ih, ih, bitSplitter_tr_idemp]

end BitSplitters

section VLTSConversion

universe u v

variable {State : Type u} {Label : Type v}

/-- Sink-completion of a deterministic LTS into a DFA (`main.tex:963-969`):
every original state `some q` is accepting, a fresh non-accepting sink `none` (`⊥`) absorbs all
undefined transitions, and `none` loops to itself on every label. -/
noncomputable def detLTSToDFA (lts : LTS State Label) (q₀ : State) :
    DA.FinAcc (Option State) Label where
  tr s a := by
    classical
    exact match s with
      | none => none
      | some q => if h : ∃ q', lts.Tr q a q' then some (Classical.choose h) else none
  start := some q₀
  accept := {s | s.isSome}

private theorem detLTSToDFA_mtr_none (lts : LTS State Label) (q₀ : State) (w : List Label) :
    (detLTSToDFA lts q₀).mtr none w = none := by
  induction w with
  | nil => rfl
  | cons a u ih => exact ih

/-- For any deterministic LTS, multistep evaluation of `detLTSToDFA` reaches `some q'` iff
`lts.MTr q w q'`. -/
theorem detLTSToDFA_mtr_eq_some_iff (lts : LTS State Label) [lts.Deterministic] (q₀ q q' : State)
    (w : List Label) :
    (detLTSToDFA lts q₀).mtr (some q) w = some q' ↔ lts.MTr q w q' := by
  induction w generalizing q with
  | nil =>
    simp only [FLTS.mtr_nil_eq, Option.some.injEq, LTS.MTr.nil_iff]
  | cons a u ih =>
    rw [mtr_cons, LTS.MTr.cons_iff]
    change (detLTSToDFA lts q₀).mtr
      (by classical exact if h : ∃ q₁, lts.Tr q a q₁ then some (Classical.choose h) else none) u
      = some q' ↔ _
    classical
    by_cases h : ∃ q₁, lts.Tr q a q₁
    · simp only [h, ↓reduceDIte, ih]
      constructor
      · intro hm
        exact ⟨Classical.choose h, Classical.choose_spec h, hm⟩
      · rintro ⟨q₁, htr, hm⟩
        have heq : q₁ = Classical.choose h :=
          LTS.Deterministic.eq_of_tr htr (Classical.choose_spec h)
        rwa [← heq]
    · simp only [h, ↓reduceDIte, detLTSToDFA_mtr_none]
      constructor
      · intro hbad; cases hbad
      · rintro ⟨q₁, htr, _⟩
        exact (h ⟨q₁, htr⟩).elim

/-- Correctness of deterministic-LTS sink completion (`main.tex:963-969`):
for every deterministic LTS `lts`, `detLTSToDFA lts q₀` accepts exactly `lts.traces q₀`. -/
theorem detLTSToDFA_language_eq (lts : LTS State Label) [lts.Deterministic] (q₀ : State) :
    Acceptor.language (detLTSToDFA lts q₀) = lts.traces q₀ := by
  ext w
  change ((detLTSToDFA lts q₀).mtr (some q₀) w).isSome = true ↔ w ∈ lts.traces q₀
  rw [LTS.mem_traces_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨q', hq'⟩
    exact ⟨q', (detLTSToDFA_mtr_eq_some_iff lts q₀ q₀ q' w).mp hq'⟩
  · rintro ⟨q', hq'⟩
    exact ⟨q', (detLTSToDFA_mtr_eq_some_iff lts q₀ q₀ q' w).mpr hq'⟩

/-- Powerset determinization of an arbitrary LTS into a deterministic partial LTS on nonempty
state subsets (`main.tex:960-963`), reusing `Cslib.LTS.toFLTS`. -/
def powersetDetLTS (lts : LTS State Label) : LTS {S : Set State // S.Nonempty} Label where
  Tr S a T := T.val = lts.toFLTS.tr S.val a

/-- The powerset LTS `powersetDetLTS lts` is deterministic (`main.tex:961-962`). -/
theorem powersetDetLTS_deterministic (lts : LTS State Label) :
    (powersetDetLTS lts).Deterministic :=
  ⟨fun _ _ _ _ h1 h2 ↦ Subtype.ext (h1.trans h2.symm)⟩

/-- Direct powerset + sink DFA for an arbitrary LTS (`main.tex:960-969`), where `∅` serves as the
non-accepting sink `⊥` and all nonempty subsets are accepting. -/
def ltsToDFA (lts : LTS State Label) (q₀ : State) : DA.FinAcc (Set State) Label where
  tr := lts.toFLTS.tr
  start := {q₀}
  accept := {S : Set State | S.Nonempty}

/-- Correctness of the full VLTS-to-DFA conversion (`main.tex:960-969`): for any LTS `lts`
(possibly nondeterministic and incomplete), `ltsToDFA lts q₀` accepts exactly the trace language
`lts.traces q₀`. -/
theorem ltsToDFA_language_eq (lts : LTS State Label) (q₀ : State) :
    Acceptor.language (ltsToDFA lts q₀) = lts.traces q₀ := by
  ext w
  change (lts.toFLTS.mtr {q₀} w).Nonempty ↔ w ∈ lts.traces q₀
  rw [LTS.mem_traces_iff]
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨s, hs, hm⟩ := LTS.toFLTS_mem_mtr.mp hq'
    rw [Set.mem_singleton_iff] at hs
    exact ⟨q', hs ▸ hm⟩
  · rintro ⟨q', hm⟩
    exact ⟨q', LTS.toFLTS_mem_mtr.mpr ⟨q₀, Set.mem_singleton q₀, hm⟩⟩

/-- Two-stage VLTS conversion theorem (`main.tex:960-969`): applying powerset determinization
(`powersetDetLTS`) followed by `Option`-sink completion (`detLTSToDFA`) yields a DFA accepting
exactly `lts.traces q₀`. -/
theorem powerset_then_sink_language_eq (lts : LTS State Label) (q₀ : State) :
    Acceptor.language (detLTSToDFA (powersetDetLTS lts) ⟨{q₀}, Set.singleton_nonempty q₀⟩) =
      lts.traces q₀ := by
  have : (powersetDetLTS lts).Deterministic := powersetDetLTS_deterministic lts
  rw [detLTSToDFA_language_eq]
  ext w
  change w ∈ (powersetDetLTS lts).traces ⟨{q₀}, Set.singleton_nonempty q₀⟩ ↔ w ∈ lts.traces q₀
  rw [LTS.mem_traces_iff, LTS.mem_traces_iff]
  have hmtr : ∀ (S : {S : Set State // S.Nonempty}) (u : List Label),
      (∃ T, (powersetDetLTS lts).MTr S u T) ↔ (lts.toFLTS.mtr S.val u).Nonempty := by
    intro S u
    induction u generalizing S with
    | nil =>
      simp only [LTS.MTr.nil_iff, exists_eq', FLTS.mtr_nil_eq, S.2]
    | cons a rest ih =>
      have hcons : lts.toFLTS.mtr S.val (a :: rest) =
          lts.toFLTS.mtr (lts.toFLTS.tr S.val a) rest := rfl
      rw [hcons]
      simp only [LTS.MTr.cons_iff]
      constructor
      · rintro ⟨T, S', htr, hrest⟩
        have hS' : S'.val = lts.toFLTS.tr S.val a := htr
        have := (ih S').mp ⟨T, hrest⟩
        rwa [hS'] at this
      · intro hne
        have hstep_ne : (lts.toFLTS.tr S.val a).Nonempty := by
          obtain ⟨q', hq'⟩ := hne
          obtain ⟨s, hs, hm⟩ := LTS.toFLTS_mem_mtr.mp hq'
          exact ⟨s, hs⟩
        let S' : {S : Set State // S.Nonempty} := ⟨lts.toFLTS.tr S.val a, hstep_ne⟩
        obtain ⟨T, hT⟩ := (ih S').mpr hne
        exact ⟨T, S', rfl, hT⟩
  rw [hmtr]
  constructor
  · rintro ⟨q', hq'⟩
    obtain ⟨s, hs, hm⟩ := LTS.toFLTS_mem_mtr.mp hq'
    rw [Set.mem_singleton_iff] at hs
    exact ⟨q', hs ▸ hm⟩
  · rintro ⟨q', hm⟩
    exact ⟨q', LTS.toFLTS_mem_mtr.mpr ⟨q₀, Set.mem_singleton q₀, hm⟩⟩

end VLTSConversion

section JointNonVacuity

/-- A concrete 4-state reachable, non-minimal DFA over alphabet `Fin 2`:
states `0` (start), `1`, `2` (accepting), `3` (accepting), where `2` and `3` are equivalent
accepting sinks, yielding a 3-state minimal quotient DFA. -/
def redundantExampleDFA : DA.FinAcc (Fin 4) (Fin 2) where
  tr q a :=
    match q.val, a.val with
    | 0, 0 => ⟨1, by omega⟩
    | 0, _ => ⟨2, by omega⟩
    | 1, 0 => ⟨3, by omega⟩
    | 1, _ => ⟨0, by omega⟩
    | 2, _ => ⟨3, by omega⟩
    | _, _ => ⟨2, by omega⟩
  start := ⟨0, by omega⟩
  accept := {q | q.val = 2 ∨ q.val = 3}

/-- `redundantExampleDFA` satisfies `AllReachable`. -/
theorem redundantExampleDFA_allReachable : AllReachable redundantExampleDFA := by
  rw [allReachable_iff]
  intro q
  fin_cases q
  · exact ⟨[], rfl⟩
  · exact ⟨[0], rfl⟩
  · exact ⟨[1], rfl⟩
  · exact ⟨[0, 0], rfl⟩

/-- Exact state equivalence on `redundantExampleDFA`: `2 ~ 3` while `0`, `1`, and `{2, 3}` are
pairwise inequivalent (so the minimal DFA has 3 states, strictly smaller than 4). -/
theorem redundantExampleDFA_stateEquiv_iff (q₁ q₂ : Fin 4) :
    StateEquiv redundantExampleDFA q₁ q₂ ↔
      q₁ = q₂ ∨ (q₁ = ⟨2, by omega⟩ ∧ q₂ = ⟨3, by omega⟩) ∨
        (q₁ = ⟨3, by omega⟩ ∧ q₂ = ⟨2, by omega⟩) := by
  have h23 : StateEquiv redundantExampleDFA ⟨2, by omega⟩ ⟨3, by omega⟩ := by
    rw [stateEquiv_iff]
    intro w
    have hstay : ∀ u (q : Fin 4), (q.val = 2 ∨ q.val = 3) →
        (redundantExampleDFA.mtr q u).val = 2 ∨ (redundantExampleDFA.mtr q u).val = 3 := by
      intro u
      induction u with
      | nil => intro q hq; exact hq
      | cons a rest ih =>
        intro q hq
        apply ih
        fin_cases q <;> fin_cases a <;> simp_all [redundantExampleDFA]
    have h2 := hstay w ⟨2, by omega⟩ (Or.inl rfl)
    have h3 := hstay w ⟨3, by omega⟩ (Or.inr rfl)
    exact ⟨fun _ ↦ h3, fun _ ↦ h2⟩
  constructor
  · intro h
    fin_cases q₁ <;> fin_cases q₂
    · exact Or.inl rfl
    · exfalso
      have hw := (stateEquiv_iff _ _ _).mp h [1]
      have h0 : redundantExampleDFA.mtr ⟨0, by omega⟩ [1] ∈ redundantExampleDFA.accept := by
        change (⟨2, by omega⟩ : Fin 4).val = 2 ∨ _; left; rfl
      have h1 := hw.mp h0
      change (0 : ℕ) = 2 ∨ (0 : ℕ) = 3 at h1
      omega
    · exfalso
      have h0 := h.accept_iff.mpr (Or.inl rfl)
      change (0 : ℕ) = 2 ∨ (0 : ℕ) = 3 at h0
      omega
    · exfalso
      have h0 := h.accept_iff.mpr (Or.inr rfl)
      change (0 : ℕ) = 2 ∨ (0 : ℕ) = 3 at h0
      omega
    · exfalso
      have hw := (stateEquiv_iff _ _ _).mp h [1]
      have h0 : redundantExampleDFA.mtr ⟨0, by omega⟩ [1] ∈ redundantExampleDFA.accept := by
        change (⟨2, by omega⟩ : Fin 4).val = 2 ∨ _; left; rfl
      have h1 := hw.mpr h0
      change (0 : ℕ) = 2 ∨ (0 : ℕ) = 3 at h1
      omega
    · exact Or.inl rfl
    · exfalso
      have h0 := h.accept_iff.mpr (Or.inl rfl)
      change (1 : ℕ) = 2 ∨ (1 : ℕ) = 3 at h0
      omega
    · exfalso
      have h0 := h.accept_iff.mpr (Or.inr rfl)
      change (1 : ℕ) = 2 ∨ (1 : ℕ) = 3 at h0
      omega
    · exfalso
      have h0 := h.accept_iff.mp (Or.inl rfl)
      change (0 : ℕ) = 2 ∨ (0 : ℕ) = 3 at h0
      omega
    · exfalso
      have h0 := h.accept_iff.mp (Or.inl rfl)
      change (1 : ℕ) = 2 ∨ (1 : ℕ) = 3 at h0
      omega
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exfalso
      have h0 := h.accept_iff.mp (Or.inr rfl)
      change (0 : ℕ) = 2 ∨ (0 : ℕ) = 3 at h0
      omega
    · exfalso
      have h0 := h.accept_iff.mp (Or.inr rfl)
      change (1 : ℕ) = 2 ∨ (1 : ℕ) = 3 at h0
      omega
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inl rfl
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact StateEquiv.refl _ _
    · exact h23
    · exact h23.symm

/-- Unconditional joint non-vacuity witness: on the non-degenerate 4-state reachable reducible DFA
`redundantExampleDFA`, all four minimization algorithms (`trans`, `naivePR`, `sortPR`, `transPR`)
simultaneously terminate with minimal 3-state quotient DFAs accepting its language. -/
theorem all_algorithms_nonvacuity_witness :
    AllReachable redundantExampleDFA ∧
    (∃ (k : ℕ) (hk : transStable redundantExampleDFA k),
      (quotientBy redundantExampleDFA (fun q₁ q₂ ↦ ¬ apartIter redundantExampleDFA k (q₁, q₂))
        (trans_isCongruence_of_stable redundantExampleDFA k hk)).IsMinimalAutomaton
        (Acceptor.language redundantExampleDFA)) ∧
    (∃ b, IsLeaderPartition redundantExampleDFA b ∧ NaivePRStable redundantExampleDFA b ∧
      ∀ q₁ q₂, b q₁ = b q₂ ↔ StateEquiv redundantExampleDFA q₁ q₂) ∧
    (∃ t b, SortPRRun redundantExampleDFA t (initSortBlock redundantExampleDFA) b ∧
      ∀ q₁ q₂, b q₁ = b q₂ ↔ StateEquiv redundantExampleDFA q₁ q₂) ∧
    (∃ b, IsLeaderPartition (partialClosureLogDFA redundantExampleDFA) b ∧
      NaivePRStable (partialClosureLogDFA redundantExampleDFA) b ∧
      ∀ q₁ q₂, b q₁ = b q₂ ↔ StateEquiv redundantExampleDFA q₁ q₂) ∧
    Nat.card (Quotient (stateEquivSetoid redundantExampleDFA)) = 3 := by
  have hreach := redundantExampleDFA_allReachable
  have htrans := trans_quotient_isMinimal redundantExampleDFA hreach _ (transStable_log _)
  have hqf : (⟨2, by omega⟩ : Fin 4) ∈ redundantExampleDFA.accept := Or.inl rfl
  have hqn : (⟨0, by omega⟩ : Fin 4) ∉ redundantExampleDFA.accept := by
    change ¬ ((0 : ℕ) = 2 ∨ (0 : ℕ) = 3); omega
  have hqf' : (⟨2, by omega⟩ : Fin 4) ∈ (partialClosureLogDFA redundantExampleDFA).accept := by
    rw [partialClosureDFA_accept]; exact hqf
  have hqn' : (⟨0, by omega⟩ : Fin 4) ∉ (partialClosureLogDFA redundantExampleDFA).accept := by
    rw [partialClosureDFA_accept]; exact hqn
  have helect : ∀ b, ∃ nl, IsValidElection redundantExampleDFA b nl :=
    fun b ↦ exists_validElection redundantExampleDFA b
  let elect : (Fin 4 → Fin 4) → (Fin 4 → Fin 4) := fun b ↦ Classical.choose (helect b)
  have helect_spec : ∀ b, IsValidElection redundantExampleDFA b (elect b) :=
    fun b ↦ Classical.choose_spec (helect b)
  obtain ⟨kn, _, hnst, hncorr⟩ := naivePRIter_terminates redundantExampleDFA elect helect_spec
    (initLeaderBlock_isLeaderPartition redundantExampleDFA hqf hqn)
  have hnb_part := naivePRRun_isLeaderPartition
    (naivePRIter_run redundantExampleDFA elect helect_spec _ kn)
    (initLeaderBlock_isLeaderPartition redundantExampleDFA hqf hqn)
  obtain ⟨bs, hsrun⟩ := exists_sortPRRun redundantExampleDFA (initSortBlock redundantExampleDFA)
    (Fintype.card (Fin 4) - 2)
  have hscorr := sortPRRun_card_sub_two_iff_stateEquiv hsrun
  have helectT : ∀ b, ∃ nl, IsValidElection (partialClosureLogDFA redundantExampleDFA) b nl :=
    fun b ↦ exists_validElection (partialClosureLogDFA redundantExampleDFA) b
  let electT : (Fin 4 → Fin 4) → (Fin 4 → Fin 4) := fun b ↦ Classical.choose (helectT b)
  have helectT_spec :
      ∀ b, IsValidElection (partialClosureLogDFA redundantExampleDFA) b (electT b) :=
    fun b ↦ Classical.choose_spec (helectT b)
  obtain ⟨kt, _, htst, htcorr⟩ := transPR_terminates redundantExampleDFA electT helectT_spec
    (initLeaderBlock_isLeaderPartition (partialClosureLogDFA redundantExampleDFA) hqf' hqn')
  have htb_part := naivePRRun_isLeaderPartition
    (naivePRIter_run (partialClosureLogDFA redundantExampleDFA) electT helectT_spec _ kt)
    (initLeaderBlock_isLeaderPartition (partialClosureLogDFA redundantExampleDFA) hqf' hqn')
  have hcard3 : Nat.card (Quotient (stateEquivSetoid redundantExampleDFA)) = 3 := by
    let e : Quotient (stateEquivSetoid redundantExampleDFA) ≃ Fin 3 :=
      { toFun := Quotient.lift (fun q : Fin 4 ↦
            match q.val with
            | 0 => ⟨0, by omega⟩
            | 1 => ⟨1, by omega⟩
            | _ => ⟨2, by omega⟩) (by
          intro q₁ q₂ h
          have h' : StateEquiv redundantExampleDFA q₁ q₂ :=
            (stateEquivSetoid_r redundantExampleDFA q₁ q₂).mp h
          rw [redundantExampleDFA_stateEquiv_iff] at h'
          rcases h' with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
        invFun := fun i ↦
          match i.val with
          | 0 => ⟦⟨0, by omega⟩⟧
          | 1 => ⟦⟨1, by omega⟩⟧
          | _ => ⟦⟨2, by omega⟩⟧
        left_inv := fun c ↦ by
          induction c using Quotient.inductionOn with
          | h q =>
            fin_cases q
            · rfl
            · rfl
            · rfl
            · exact Quotient.sound ((stateEquivSetoid_r redundantExampleDFA _ _).mpr
                ((redundantExampleDFA_stateEquiv_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    rw [Nat.card_congr e, Nat.card_fin]
  exact ⟨hreach, ⟨_, transStable_log _, htrans⟩, ⟨_, hnb_part, hnst, hncorr⟩,
    ⟨_, bs, hsrun, hscorr⟩, ⟨_, htb_part, htst, htcorr⟩, hcard3⟩

end JointNonVacuity

end Papers.arxiv_2410_22764
