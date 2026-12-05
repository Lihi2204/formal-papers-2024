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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2410_22764.Defs
public import Papers.arxiv_2410_22764.NaivePR
public import Papers.arxiv_2410_22764.SortPR

/-!
# Partial Transitive Closure Partition Refinement (`arXiv:2410.22764`, Section 3.4, Algorithm 5)

This module formalizes Algorithm 5 (`\label{alg:partref-trans}`, `transPR`, `main.tex:675-778`)
and the exponential speedup on unary chain automata including Figure 1 (`\label{fig:dfalong}`,
`main.tex:737-778`) of Martens and Wijs, *An Evaluation of Massively Parallel Algorithms for DFA
Minimization* (`arXiv:2410.22764`).

## Main definitions

* `Papers.arxiv_2410_22764.closureStep`: iterative squaring transition function
  `δ^T(q, a^(2^i))` (`main.tex:695-702`).
* `Papers.arxiv_2410_22764.partialClosureDFA` and `partialClosureLogDFA`: augmented DFA
  `A' = (Q, Σ^T, δ^T, F, q_0)` with `Σ^T = {a^(2^i) | a ∈ Σ, 0 ≤ i ≤ ⌊log₂ n⌋}`
  (`main.tex:692-703, 715-719`).
* `Papers.arxiv_2410_22764.expandClosureWord`: word-expansion homomorphism `(Σ^T)* → Σ*`
  (`main.tex:728-735`).
* `Papers.arxiv_2410_22764.chainDFA` and `Papers.arxiv_2410_22764.fig1DFA`: the `n`-state
  unary chain DFA family and the 10-state DFA of Figure 1 (`main.tex:737-778`).

## Main results

* `Papers.arxiv_2410_22764.closureStep_eq_mtr_replicate`: `δ^T(q, a^(2^i)) = δ*(q, a^(2^i))`
  (`main.tex:719-735`).
* `Papers.arxiv_2410_22764.partialClosureDFA_mem_language_iff`: word-expanded language
  equivalence between `A'` and `A` (`main.tex:728-730`).
* `Papers.arxiv_2410_22764.partialClosureDFA_stateEquiv_iff`: state equivalence is invariant
  under partial transitive closure (`main.tex:727-728`).
* `Papers.arxiv_2410_22764.transPR_correct_of_stable` and `transPR_quotient_isMinimal`:
  soundness, completeness, and minimality of Algorithm 5 (`transPR`).
* `Papers.arxiv_2410_22764.fig1DFA_mem_language_iff`: Figure 1 accepts `{a^j | j > 8}`
  (`main.tex:738-739`).
* `Papers.arxiv_2410_22764.chainDFA_naivePR_lower_bound` and `chainDFA_sortPR_lower_bound`:
  without partial closure, `naivePR` and `sortPR` require at least `n - 2` iterations (`8` on
  Figure 1, `main.tex:739-740`).
* `Papers.arxiv_2410_22764.fig1DFA_closure_separates_step_one`: on Figure 1 with partial
  closure, `a^8` distinguishes `q_0` and `q_1` in iteration 1 (`main.tex:742-744`).
* `Papers.arxiv_2410_22764.chainDFA_closure_kStepEquiv_log` and
  `Papers.arxiv_2410_22764.dyadicChain_transPR_logarithmic`: logarithmic `O(log n)` parallel
  iteration upper bound for `transPR` on the chain family (`main.tex:686-688, 1168-1170`).
-/

public section

namespace Papers.arxiv_2410_22764

open Cslib Cslib.Automata

section PartialClosure

universe u v

variable {Q : Type u} {α : Type v}

/-- Iterative squaring transition function `δ^T(q, a^(2^i))` from Algorithm 5
(`main.tex:695-702`): `δ^T(q, a^(2^0)) = δ(q, a)` and
`δ^T(q, a^(2^(i+1))) = δ^T(δ^T(q, a^(2^i)), a^(2^i))`. -/
def closureStep (A : DA.FinAcc Q α) : ℕ → Q → α → Q
  | 0, q, a => A.tr q a
  | i + 1, q, a => closureStep A i (closureStep A i q a) a

@[simp]
theorem closureStep_zero (A : DA.FinAcc Q α) (q : Q) (a : α) :
    closureStep A 0 q a = A.tr q a := by rfl

@[simp]
theorem closureStep_succ (A : DA.FinAcc Q α) (i : ℕ) (q : Q) (a : α) :
    closureStep A (i + 1) q a = closureStep A i (closureStep A i q a) a := by rfl

/-- Iterative squaring computes `2^i`-fold transitions (`main.tex:719-725, 731-735`):
`δ^T(q, a^(2^i)) = δ*(q, a^(2^i))`. -/
theorem closureStep_eq_mtr_replicate (A : DA.FinAcc Q α) (i : ℕ) (q : Q) (a : α) :
    closureStep A i q a = A.mtr q (List.replicate (2 ^ i) a) := by
  induction i generalizing q with
  | zero =>
    simp only [closureStep_zero, pow_zero, List.replicate_one, mtr_singleton]
  | succ i ih =>
    rw [closureStep_succ, ih, ih, ← FLTS.mtr_append_eq, ← List.replicate_add]
    have hpow : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by ring
    rw [hpow]

/-- Augmented DFA `A' = (Q, Σ^T, δ^T, F, q_0)` with exponent bound `K`
(`main.tex:692-703, 715-719`). -/
def partialClosureDFA (A : DA.FinAcc Q α) (K : ℕ) : DA.FinAcc Q (α × Fin (K + 1)) where
  tr q s := closureStep A s.2.val q s.1
  start := A.start
  accept := A.accept

/-- Algorithm 5's augmented DFA with `K = ⌊log₂ |Q|⌋` (`main.tex:692`). -/
abbrev partialClosureLogDFA [Fintype Q] (A : DA.FinAcc Q α) :
    DA.FinAcc Q (α × Fin (Nat.log 2 (Fintype.card Q) + 1)) :=
  partialClosureDFA A (Nat.log 2 (Fintype.card Q))

@[simp]
theorem partialClosureDFA_tr (A : DA.FinAcc Q α) (K : ℕ) (q : Q) (s : α × Fin (K + 1)) :
    (partialClosureDFA A K).tr q s = closureStep A s.2.val q s.1 := by rfl

@[simp]
theorem partialClosureDFA_start (A : DA.FinAcc Q α) (K : ℕ) :
    (partialClosureDFA A K).start = A.start := by rfl

@[simp]
theorem partialClosureDFA_accept (A : DA.FinAcc Q α) (K : ℕ) :
    (partialClosureDFA A K).accept = A.accept := by rfl

/-- Word-expansion homomorphism `(Σ^T)* → Σ*` replacing each symbol `(a, i)` by `a^(2^i)`
(`main.tex:728-735`). -/
def expandClosureWord (K : ℕ) (W : List (α × Fin (K + 1))) : List α :=
  W.flatMap fun s ↦ List.replicate (2 ^ s.2.val) s.1

@[simp]
theorem expandClosureWord_nil (K : ℕ) : expandClosureWord (α := α) K [] = [] := by rfl

@[simp]
theorem expandClosureWord_cons (K : ℕ) (s : α × Fin (K + 1)) (W : List (α × Fin (K + 1))) :
    expandClosureWord K (s :: W) = List.replicate (2 ^ s.2.val) s.1 ++ expandClosureWord K W := by
  rfl

/-- Canonical embedding `Σ* → (Σ^T)*` sending `a ↦ (a, 0)` (exponent `2^0 = 1`). -/
def embedClosureWord (K : ℕ) (w : List α) : List (α × Fin (K + 1)) :=
  w.map fun a ↦ (a, ⟨0, Nat.zero_lt_succ K⟩)

@[simp]
theorem expandClosureWord_embedClosureWord (K : ℕ) (w : List α) :
    expandClosureWord K (embedClosureWord K w) = w := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    simp only [embedClosureWord, List.map_cons, expandClosureWord_cons, pow_zero,
      List.replicate_one, List.singleton_append]
    exact congrArg (a :: ·) ih

/-- Running `A'` on an expanded word `W` reaches the exact same state as running `A` on
`expandClosureWord K W` (`main.tex:728-735`). -/
theorem partialClosureDFA_mtr (A : DA.FinAcc Q α) (K : ℕ) (q : Q)
    (W : List (α × Fin (K + 1))) :
    (partialClosureDFA A K).mtr q W = A.mtr q (expandClosureWord K W) := by
  induction W generalizing q with
  | nil => rfl
  | cons s rest ih =>
    rw [mtr_cons, partialClosureDFA_tr, closureStep_eq_mtr_replicate, ih,
      expandClosureWord_cons, FLTS.mtr_append_eq]

/-- Running `A'` on `embedClosureWord K w` agrees with running `A` on `w`. -/
theorem partialClosureDFA_mtr_embed (A : DA.FinAcc Q α) (K : ℕ) (q : Q) (w : List α) :
    (partialClosureDFA A K).mtr q (embedClosureWord K w) = A.mtr q w := by
  rw [partialClosureDFA_mtr, expandClosureWord_embedClosureWord]

/-- Language equivalence under word expansion (`main.tex:728-730`): `W ∈ L(A') ↔ φ(W) ∈ L(A)`. -/
theorem partialClosureDFA_mem_language_iff (A : DA.FinAcc Q α) (K : ℕ)
    (W : List (α × Fin (K + 1))) :
    W ∈ Acceptor.language (partialClosureDFA A K) ↔
      expandClosureWord K W ∈ Acceptor.language A := by
  simp only [mem_language_iff, partialClosureDFA_start, partialClosureDFA_accept,
    partialClosureDFA_mtr]

/-- State-equivalence invariance under partial transitive closure (`main.tex:727-728`):
two states are equivalent in `A'` iff they are equivalent in `A`. -/
theorem partialClosureDFA_stateEquiv_iff (A : DA.FinAcc Q α) (K : ℕ) (q₁ q₂ : Q) :
    StateEquiv (partialClosureDFA A K) q₁ q₂ ↔ StateEquiv A q₁ q₂ := by
  rw [stateEquiv_iff, stateEquiv_iff]
  constructor
  · intro h w
    have h' := h (embedClosureWord K w)
    simpa only [partialClosureDFA_mtr_embed, partialClosureDFA_accept] using h'
  · intro h W
    simpa only [partialClosureDFA_mtr, partialClosureDFA_accept] using h (expandClosureWord K W)

/-- Reachability is preserved by partial transitive closure. -/
theorem partialClosureDFA_allReachable (A : DA.FinAcc Q α) (K : ℕ) (hreach : AllReachable A) :
    AllReachable (partialClosureDFA A K) := by
  rw [allReachable_iff]
  intro q
  obtain ⟨w, hw⟩ := hreach.exists_word q
  exact ⟨embedClosureWord K w, by simpa only [partialClosureDFA_start,
    partialClosureDFA_mtr_embed] using hw⟩

/-- Soundness and completeness of Algorithm 5 (`transPR`, `main.tex:703, 727-735`):
any stable `naivePR` partition on `partialClosureDFA A K` computes exact `StateEquiv A`. -/
theorem transPR_correct_of_stable (A : DA.FinAcc Q α) (K : ℕ) {b : Q → Q}
    (hb : IsLeaderPartition (partialClosureDFA A K) b)
    (hstable : NaivePRStable (partialClosureDFA A K) b) (q₁ q₂ : Q) :
    b q₁ = b q₂ ↔ StateEquiv A q₁ q₂ := by
  rw [naivePR_correct_of_stable (partialClosureDFA A K) hb hstable q₁ q₂,
    partialClosureDFA_stateEquiv_iff]

/-- Termination and correctness of Algorithm 5 (`transPR`) on any finite DFA `A`. -/
theorem transPR_terminates [Fintype Q] (A : DA.FinAcc Q α)
    (elect : (Q → Q) → (Q → Q))
    (helect : ∀ b, IsValidElection (partialClosureLogDFA A) b (elect b))
    {b₀ : Q → Q} (hb₀ : IsLeaderPartition (partialClosureLogDFA A) b₀) :
    ∃ k ≤ Fintype.card Q - leaderCount b₀,
      NaivePRStable (partialClosureLogDFA A) (naivePRIter (partialClosureLogDFA A) elect b₀ k) ∧
      ∀ q₁ q₂,
        naivePRIter (partialClosureLogDFA A) elect b₀ k q₁ =
          naivePRIter (partialClosureLogDFA A) elect b₀ k q₂ ↔ StateEquiv A q₁ q₂ := by
  obtain ⟨k, hk, hst, hcorr⟩ := naivePRIter_terminates (partialClosureLogDFA A) elect helect hb₀
  refine ⟨k, hk, hst, fun q₁ q₂ ↦ ?_⟩
  rw [hcorr q₁ q₂]
  exact partialClosureDFA_stateEquiv_iff A _ q₁ q₂

end PartialClosure

section TransPRMinimality

variable {Q : Type} {α : Type}

/-- Minimality of the quotient DFA of `A` produced by Algorithm 5 (`transPR`, `main.tex:703`). -/
theorem transPR_quotient_isMinimal (A : DA.FinAcc Q α) (hreach : AllReachable A) (K : ℕ)
    {b : Q → Q} (hb : IsLeaderPartition (partialClosureDFA A K) b)
    (hstable : NaivePRStable (partialClosureDFA A K) b) :
    (quotientBy A (fun q₁ q₂ ↦ b q₁ = b q₂)
      (isCongruence_of_block_iff_stateEquiv A b
        (transPR_correct_of_stable A K hb hstable))).IsMinimalAutomaton (Acceptor.language A) :=
  block_quotient_isMinimal A hreach b (transPR_correct_of_stable A K hb hstable)

end TransPRMinimality

section ChainFamilyAndFigure1

/-- The `n`-state unary chain DFA (`n ≥ 1`): `q_0 → q_1 → ... → q_{n-1} ↻` with unique accepting
state `q_{n-1}` (generalizing Figure 1, `main.tex:737-778`). -/
def chainDFA (n : ℕ) (hn : 0 < n) : DA.FinAcc (Fin n) (Fin 1) where
  tr q _ := if h : q.val + 1 < n then ⟨q.val + 1, h⟩ else ⟨n - 1, by omega⟩
  start := ⟨0, hn⟩
  accept := {⟨n - 1, by omega⟩}

/-- The 10-state unary chain DFA from Figure 1 (`\label{fig:dfalong}`, `main.tex:746-778`). -/
abbrev fig1DFA : DA.FinAcc (Fin 10) (Fin 1) :=
  chainDFA 10 (by omega)

@[simp]
theorem chainDFA_tr_val (n : ℕ) (hn : 0 < n) (q : Fin n) (a : Fin 1) :
    ((chainDFA n hn).tr q a).val = min (q.val + 1) (n - 1) := by
  change (if h : q.val + 1 < n then ⟨q.val + 1, h⟩ else (⟨n - 1, by omega⟩ : Fin n)).val = _
  split_ifs with h <;> dsimp <;> omega

@[simp]
theorem chainDFA_mem_accept_iff (n : ℕ) (hn : 0 < n) (q : Fin n) :
    q ∈ (chainDFA n hn).accept ↔ q.val = n - 1 := by
  change q = ⟨n - 1, by omega⟩ ↔ q.val = n - 1
  exact Fin.ext_iff

/-- Exact multistep state index in `chainDFA n`: reading `w` advances by `w.length`, clamped at
`n - 1`. -/
theorem chainDFA_mtr_val (n : ℕ) (hn : 0 < n) (q : Fin n) (w : List (Fin 1)) :
    ((chainDFA n hn).mtr q w).val = min (q.val + w.length) (n - 1) := by
  induction w generalizing q with
  | nil =>
    have hlt := q.isLt
    simp only [FLTS.mtr_nil_eq, List.length_nil, Nat.add_zero]
    omega
  | cons a u ih =>
    rw [mtr_cons, ih, chainDFA_tr_val]
    simp only [List.length_cons]
    omega

/-- Language of `chainDFA n`: all unary words of length at least `n - 1`. -/
theorem chainDFA_mem_language_iff (n : ℕ) (hn : 0 < n) (w : List (Fin 1)) :
    w ∈ Acceptor.language (chainDFA n hn) ↔ n - 1 ≤ w.length := by
  rw [mem_language_iff, chainDFA_mem_accept_iff, chainDFA_mtr_val]
  change min (0 + w.length) (n - 1) = n - 1 ↔ n - 1 ≤ w.length
  omega

/-- Language of Figure 1 (`main.tex:738-739`): `fig1DFA` accepts all words `a^j` with `j > 8`. -/
theorem fig1DFA_mem_language_iff (w : List (Fin 1)) :
    w ∈ Acceptor.language fig1DFA ↔ 8 < w.length := by
  rw [fig1DFA, chainDFA_mem_language_iff]
  omega

/-- Every state of `chainDFA n` is reachable from `q_0`. -/
theorem chainDFA_allReachable (n : ℕ) (hn : 0 < n) : AllReachable (chainDFA n hn) := by
  rw [allReachable_iff]
  intro q
  refine ⟨List.replicate q.val 0, ?_⟩
  ext
  rw [chainDFA_mtr_val]
  change min (0 + (List.replicate q.val (0 : Fin 1)).length) (n - 1) = q.val
  simp only [List.length_replicate, Nat.zero_add]
  have := q.isLt
  omega

/-- `chainDFA n` is already minimal (`StateEquiv` is equality). -/
theorem chainDFA_stateEquiv_iff (n : ℕ) (hn : 0 < n) (q₁ q₂ : Fin n) :
    StateEquiv (chainDFA n hn) q₁ q₂ ↔ q₁ = q₂ := by
  constructor
  · intro h
    by_contra hne
    have hval : q₁.val ≠ q₂.val := fun hv ↦ hne (Fin.ext hv)
    wlog hlt : q₁.val < q₂.val generalizing q₁ q₂
    · exact this q₂ q₁ h.symm (Ne.symm hne) (Ne.symm hval) (by omega)
    have hw := (stateEquiv_iff _ _ _).mp h (List.replicate ((n - 1) - q₂.val) 0)
    rw [chainDFA_mem_accept_iff, chainDFA_mem_accept_iff, chainDFA_mtr_val, chainDFA_mtr_val] at hw
    simp only [List.length_replicate] at hw
    have h2lt := q₂.isLt
    have h2eq : min (q₂.val + (n - 1 - q₂.val)) (n - 1) = n - 1 := by omega
    have h1lt : min (q₁.val + (n - 1 - q₂.val)) (n - 1) < n - 1 := by omega
    have h1eq := hw.mpr h2eq
    omega
  · rintro rfl
    exact StateEquiv.refl _ _

/-- `chainDFA n` satisfies `IsMinimalAutomaton`. -/
theorem chainDFA_isMinimal (n : ℕ) (hn : 0 < n) :
    (chainDFA n hn).IsMinimalAutomaton (Acceptor.language (chainDFA n hn)) :=
  isMinimal_of_stateEquiv_eq (chainDFA n hn) (chainDFA_allReachable n hn)
    (fun _ _ h ↦ (chainDFA_stateEquiv_iff n hn _ _).mp h)

/-- On `chainDFA n` (`n ≥ 2`), `q_0` and `q_1` are `t`-step equivalent for every `t < n - 2`:
no word of length strictly less than `n - 2` distinguishes them. -/
theorem chainDFA_kStepEquiv_q0_q1 (n : ℕ) (hn : 2 ≤ n) {t : ℕ} (ht : t < n - 2) :
    KStepEquiv (chainDFA n (by omega)) t ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rw [kStepEquiv_iff]
  intro w hw
  rw [chainDFA_mem_accept_iff, chainDFA_mem_accept_iff, chainDFA_mtr_val, chainDFA_mtr_val]
  have h0 : min (0 + w.length) (n - 1) ≠ n - 1 := by
    rw [Nat.min_eq_left (by omega)]; omega
  have h1 : min (1 + w.length) (n - 1) ≠ n - 1 := by
    rw [Nat.min_eq_left (by omega)]; omega
  exact ⟨fun h ↦ (h0 h).elim, fun h ↦ (h1 h).elim⟩

/-- On `chainDFA n` (`n ≥ 2`), `a^(n - 2)` distinguishes `q_0` and `q_1`. -/
theorem chainDFA_not_kStepEquiv_q0_q1 (n : ℕ) (hn : 2 ≤ n) :
    ¬ KStepEquiv (chainDFA n (by omega)) (n - 2) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rw [kStepEquiv_iff]
  intro h
  have hw := h (List.replicate (n - 2) 0) (by simp)
  rw [chainDFA_mem_accept_iff, chainDFA_mem_accept_iff, chainDFA_mtr_val, chainDFA_mtr_val] at hw
  simp only [List.length_replicate] at hw
  have h1 : min (1 + (n - 2)) (n - 1) = n - 1 := by omega
  have h0 := hw.mpr h1
  omega

/-- Linear lower bound for `naivePR` on `chainDFA n` (`main.tex:739-740, 1169-1170`):
in any `t < n - 2` iterations (for any CRCW election), `naivePR` cannot separate `q_0` and `q_1`.
-/
theorem chainDFA_naivePR_lower_bound (n : ℕ) (hn : 2 ≤ n) {t : ℕ} (ht : t < n - 2)
    {qf qn : Fin n} {b : Fin n → Fin n}
    (hrun : NaivePRRun (chainDFA n (by omega)) t
      (initLeaderBlock (chainDFA n (by omega)) qf qn) b) :
    b ⟨0, by omega⟩ = b ⟨1, by omega⟩ :=
  naivePRRun_coarser_kStepEquiv hrun _ _ (chainDFA_kStepEquiv_q0_q1 n hn ht)

/-- Linear lower bound for `sortPR` on `chainDFA n` (`main.tex:739-740, 1169-1170`):
in any `t < n - 2` iterations, `sortPR` keeps `q_0` and `q_1` in the same block. -/
theorem chainDFA_sortPR_lower_bound (n : ℕ) (hn : 2 ≤ n) {t : ℕ} (ht : t < n - 2)
    {b : Fin n → ℕ}
    (hrun : SortPRRun (chainDFA n (by omega)) t (initSortBlock (chainDFA n (by omega))) b) :
    b ⟨0, by omega⟩ = b ⟨1, by omega⟩ :=
  (sortPRRun_iff_kStepEquiv hrun _ _).mpr (chainDFA_kStepEquiv_q0_q1 n hn ht)

/-- Figure 1 lower bound (`main.tex:739-740`): without partial closure, neither `naivePR` nor
`sortPR` can separate `q_0` and `q_1` in fewer than `8` iterations. -/
theorem fig1DFA_lower_bound {t : ℕ} (ht : t < 8) :
    KStepEquiv fig1DFA t ⟨0, by omega⟩ ⟨1, by omega⟩ :=
  chainDFA_kStepEquiv_q0_q1 10 (by omega) ht

/-- Figure 1 first-iteration separation with partial closure (`main.tex:742-744`): the shortcut
transition `a^8` sends `q_0 ↦ q_8 ∉ F` and `q_1 ↦ q_9 ∈ F`, separating `q_0` and `q_1` in
iteration 1. -/
theorem fig1DFA_closure_separates_step_one :
    (partialClosureLogDFA fig1DFA).tr ⟨0, by omega⟩ (0, ⟨3, by decide⟩) = ⟨8, by omega⟩ ∧
    (partialClosureLogDFA fig1DFA).tr ⟨1, by omega⟩ (0, ⟨3, by decide⟩) = ⟨9, by omega⟩ ∧
    ¬ KStepEquiv (partialClosureLogDFA fig1DFA) 1 ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  have h0 : (partialClosureLogDFA fig1DFA).tr ⟨0, by omega⟩ (0, ⟨3, by decide⟩) =
      ⟨8, by omega⟩ := by
    ext
    simp only [partialClosureLogDFA, partialClosureDFA_tr, closureStep_eq_mtr_replicate, fig1DFA,
      chainDFA_mtr_val, List.length_replicate]
    decide
  have h1 : (partialClosureLogDFA fig1DFA).tr ⟨1, by omega⟩ (0, ⟨3, by decide⟩) =
      ⟨9, by omega⟩ := by
    ext
    simp only [partialClosureLogDFA, partialClosureDFA_tr, closureStep_eq_mtr_replicate, fig1DFA,
      chainDFA_mtr_val, List.length_replicate]
    decide
  refine ⟨h0, h1, ?_⟩
  rw [kStepEquiv_iff]
  intro hk
  have hstep := hk [(0, ⟨3, by decide⟩)] (by simp)
  rw [mtr_singleton, mtr_singleton, h0, h1] at hstep
  have hacc : (⟨9, by omega⟩ : Fin 10) ∈ (partialClosureLogDFA fig1DFA).accept := by
    simp only [partialClosureLogDFA, partialClosureDFA_accept, fig1DFA, chainDFA_mem_accept_iff]
  have hrej : (⟨8, by omega⟩ : Fin 10) ∉ (partialClosureLogDFA fig1DFA).accept := by
    simp only [partialClosureLogDFA, partialClosureDFA_accept, fig1DFA, chainDFA_mem_accept_iff]
    decide
  exact hrej (hstep.mpr hacc)

/-- On Figure 1 with partial closure, `naivePR` starting with initial non-accepting leader `q_0`
separates `q_0` and `q_1` in its very first iteration (`main.tex:742-744`). -/
theorem fig1DFA_transPR_step_one_separates {newLeader : Fin 10 → Fin 10}
    (he : IsValidElection (partialClosureLogDFA fig1DFA)
      (initLeaderBlock (partialClosureLogDFA fig1DFA) ⟨9, by omega⟩ ⟨0, by omega⟩) newLeader) :
    naivePRStep (partialClosureLogDFA fig1DFA)
      (initLeaderBlock (partialClosureLogDFA fig1DFA) ⟨9, by omega⟩ ⟨0, by omega⟩) newLeader
      ⟨0, by omega⟩ ≠
    naivePRStep (partialClosureLogDFA fig1DFA)
      (initLeaderBlock (partialClosureLogDFA fig1DFA) ⟨9, by omega⟩ ⟨0, by omega⟩) newLeader
      ⟨1, by omega⟩ := by
  let A' := partialClosureLogDFA fig1DFA
  let b₀ := initLeaderBlock A' ⟨9, by omega⟩ ⟨0, by omega⟩
  have h0rej : (⟨0, by omega⟩ : Fin 10) ∉ A'.accept := by
    simp [A', partialClosureLogDFA, fig1DFA]
  have h1rej : (⟨1, by omega⟩ : Fin 10) ∉ A'.accept := by
    simp [A', partialClosureLogDFA, fig1DFA]
  have h8rej : (⟨8, by omega⟩ : Fin 10) ∉ A'.accept := by
    simp [A', partialClosureLogDFA, fig1DFA]
  have h9acc : (⟨9, by omega⟩ : Fin 10) ∈ A'.accept := by
    simp [A', partialClosureLogDFA, fig1DFA]
  have hb0 : b₀ ⟨0, by omega⟩ = ⟨0, by omega⟩ := initLeaderBlock_of_not_mem A' _ _ h0rej
  have hb1 : b₀ ⟨1, by omega⟩ = ⟨0, by omega⟩ := initLeaderBlock_of_not_mem A' _ _ h1rej
  have hsp1 : NaiveSplits A' b₀ ⟨1, by omega⟩ := by
    rw [naiveSplits_iff]
    refine ⟨(0, ⟨3, by decide⟩), ?_⟩
    rw [hb1, fig1DFA_closure_separates_step_one.1, fig1DFA_closure_separates_step_one.2.1]
    simp only [b₀, initLeaderBlock_of_mem A' _ _ h9acc, initLeaderBlock_of_not_mem A' _ _ h8rej]
    decide
  have hsp_nl : NaiveSplits A' b₀ (newLeader ⟨0, by omega⟩) :=
    he.splits ⟨0, by omega⟩ ⟨⟨1, by omega⟩, hb1, hsp1⟩
  have hnot_nl : newLeader ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    intro heq
    rw [heq] at hsp_nl
    exact not_naiveSplits_of_leader A' hb0 hsp_nl
  rw [naivePRStep_leader_preserved A' hb0, naivePRStep_of_splits A' b₀ newLeader hsp1, hb1]
  exact hnot_nl.symm

private theorem expandClosureWord_map_castSucc (K : ℕ) (W : List (Fin 1 × Fin (K + 1))) :
    expandClosureWord (K + 1) (W.map fun s ↦ (s.1, s.2.castSucc)) = expandClosureWord K W := by
  induction W with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, expandClosureWord_cons, Fin.val_castSucc, ih]

/-- Binary expansion into partial-closure words: every `m < 2^(K + 1)` is the expanded length of
a word over `Fin 1 × Fin (K + 1)` of length at most `K + 1`. -/
theorem exists_closureWord_of_lt_two_pow (K m : ℕ) (hm : m < 2 ^ (K + 1)) :
    ∃ W : List (Fin 1 × Fin (K + 1)),
      W.length ≤ K + 1 ∧ (expandClosureWord K W).length = m := by
  induction K generalizing m with
  | zero =>
    by_cases hm0 : m = 0
    · exact ⟨[], by simp, by simp [hm0]⟩
    · have hm1 : m = 1 := by omega
      exact ⟨[(0, ⟨0, by omega⟩)], by simp, by simp [hm1]⟩
  | succ K ih =>
    by_cases hsmall : m < 2 ^ (K + 1)
    · obtain ⟨W, hlen, hexp⟩ := ih m hsmall
      refine ⟨W.map fun s ↦ (s.1, s.2.castSucc), by simp only [List.length_map]; omega, ?_⟩
      rw [expandClosureWord_map_castSucc, hexp]
    · have hrem : m - 2 ^ (K + 1) < 2 ^ (K + 1) := by
        have : 2 ^ (K + 2) = 2 ^ (K + 1) * 2 := pow_succ 2 (K + 1)
        omega
      obtain ⟨W, hlen, hexp⟩ := ih (m - 2 ^ (K + 1)) hrem
      refine ⟨(0, ⟨K + 1, by omega⟩) :: W.map (fun s ↦ (s.1, s.2.castSucc)),
        by simp only [List.length_cons, List.length_map]; omega, ?_⟩
      simp only [expandClosureWord_cons, List.length_append, List.length_replicate,
        expandClosureWord_map_castSucc, hexp]
      omega

/-- Logarithmic distinguishing-word bound on `chainDFA n` with partial transitive closure
(`main.tex:686-688, 1168-1170`): every pair of distinct states is distinguished in at most
`⌊log₂ n⌋ + 1` steps over `Σ^T`. -/
theorem chainDFA_closure_kStepEquiv_log (n : ℕ) (hn : 0 < n) (q₁ q₂ : Fin n) :
    KStepEquiv (partialClosureLogDFA (chainDFA n hn)) (Nat.log 2 n + 1) q₁ q₂ ↔ q₁ = q₂ := by
  constructor
  · intro h
    by_contra hne
    have hval : q₁.val ≠ q₂.val := fun hv ↦ hne (Fin.ext hv)
    wlog hlt : q₁.val < q₂.val generalizing q₁ q₂
    · exact this q₂ q₁ h.symm (Ne.symm hne) (Ne.symm hval) (by omega)
    let K := Nat.log 2 (Fintype.card (Fin n))
    have hKeq : K = Nat.log 2 n := by simp only [K, Fintype.card_fin]
    have hpow : n < 2 ^ (K + 1) := by
      rw [hKeq]; exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
    have hm : n - 1 - q₂.val < 2 ^ (K + 1) := by omega
    obtain ⟨W, hWlen, hWexp⟩ := exists_closureWord_of_lt_two_pow K (n - 1 - q₂.val) hm
    have hstep := (kStepEquiv_iff _ _ _ _).mp h W (by omega)
    simp only [partialClosureLogDFA, partialClosureDFA_mtr, partialClosureDFA_accept,
      chainDFA_mem_accept_iff, chainDFA_mtr_val] at hstep
    rw [hWexp] at hstep
    have h2lt := q₂.isLt
    have h2eq : min (q₂.val + (n - 1 - q₂.val)) (n - 1) = n - 1 := by omega
    have h1eq := hstep.mpr h2eq
    omega
  · rintro rfl
    exact KStepEquiv.refl _ _ _

/-- Dyadic block leader map at iteration `t ≤ m` for the `(2^m + 1)`-state chain DFA. -/
def dyadicBlock (m t : ℕ) (q : Fin (2 ^ m + 1)) : Fin (2 ^ m + 1) :=
  if h : q.val < 2 ^ m then
    ⟨(q.val / 2 ^ (m - t)) * 2 ^ (m - t), by
      have hle : (q.val / 2 ^ (m - t)) * 2 ^ (m - t) ≤ q.val := Nat.div_mul_le_self _ _
      omega⟩
  else
    ⟨2 ^ m, by omega⟩

/-- Minimum-index dyadic leader election for `dyadicBlock m t`: elects `L + 2^(m - t - 1)`. -/
def dyadicElection (m t : ℕ) (L : Fin (2 ^ m + 1)) : Fin (2 ^ m + 1) :=
  if h : L.val + 2 ^ (m - t - 1) < 2 ^ m then ⟨L.val + 2 ^ (m - t - 1), by omega⟩ else L

private theorem dyadicBlock_val (m t : ℕ) (x : Fin (2 ^ m + 1)) :
    (dyadicBlock m t x).val =
      if x.val < 2 ^ m then (x.val / 2 ^ (m - t)) * 2 ^ (m - t) else 2 ^ m := by
  unfold dyadicBlock
  split_ifs <;> rfl

private theorem dyadic_block_upper_bound {m r x : ℕ} (hr : r ≤ m) (hx : x < 2 ^ m) :
    (x / 2 ^ r) * 2 ^ r + 2 ^ r ≤ 2 ^ m := by
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hr
  have hdiv : x / 2 ^ r < c := by
    by_contra hge
    push Not at hge
    have h1 : c * 2 ^ r ≤ (x / 2 ^ r) * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) hge
    have h2 : 2 ^ m = c * 2 ^ r := by rw [hc, Nat.mul_comm]
    have h3 : (x / 2 ^ r) * 2 ^ r ≤ x := Nat.div_mul_le_self x (2 ^ r)
    omega
  have hmul : (x / 2 ^ r + 1) * 2 ^ r ≤ c * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) hdiv
  have h2 : 2 ^ m = c * 2 ^ r := by rw [hc, Nat.mul_comm]
  rw [Nat.add_mul, one_mul] at hmul
  omega

private theorem dyadic_splits_iff (m t : ℕ) (ht : t < m) (q : Fin (2 ^ m + 1)) :
    NaiveSplits (partialClosureDFA (chainDFA (2 ^ m + 1) (by positivity)) m)
      (dyadicBlock m t) q ↔
      q.val < 2 ^ m ∧ (dyadicBlock m t q).val + 2 ^ (m - t - 1) ≤ q.val := by
  let A := chainDFA (2 ^ m + 1) (by positivity)
  let A' := partialClosureDFA A m
  have hr : 1 ≤ m - t := by omega
  have hr_eq : 2 ^ (m - t) = 2 ^ (m - t - 1) + 2 ^ (m - t - 1) := by
    have : m - t = (m - t - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hpos_h : 0 < 2 ^ (m - t - 1) := by positivity
  have hpos_r : 0 < 2 ^ (m - t) := by positivity
  by_cases hq : q.val < 2 ^ m
  · have hLq : (dyadicBlock m t q).val = (q.val / 2 ^ (m - t)) * 2 ^ (m - t) := by
      simp only [dyadicBlock, hq, ↓reduceDIte]
    let L := (q.val / 2 ^ (m - t)) * 2 ^ (m - t)
    have hL_le : L ≤ q.val := Nat.div_mul_le_self _ _
    have hq_lt : q.val < L + 2 ^ (m - t) := by
      have := Nat.div_add_mod q.val (2 ^ (m - t))
      have := Nat.mod_lt q.val hpos_r
      have hcomm : 2 ^ (m - t) * (q.val / 2 ^ (m - t)) = L := Nat.mul_comm _ _
      omega
    have hL_block : L + 2 ^ (m - t) ≤ 2 ^ m := dyadic_block_upper_bound (by omega) hq
    constructor
    · intro hsp
      obtain ⟨⟨_, i⟩, hne⟩ := (naiveSplits_iff _ _ _).mp hsp
      refine ⟨hq, ?_⟩
      by_contra hlow
      push Not at hlow
      rw [hLq] at hlow
      apply hne
      ext
      rw [dyadicBlock_val, dyadicBlock_val]
      simp only [partialClosureDFA_tr, closureStep_eq_mtr_replicate, chainDFA_mtr_val,
        List.length_replicate, Nat.add_sub_cancel]
      by_cases hi : i.val < m - t
      · have hipow : 2 ^ i.val ≤ 2 ^ (m - t - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hq_lt' : q.val + 2 ^ i.val < 2 ^ m := by omega
        have hL_lt' : L + 2 ^ i.val < 2 ^ m := by omega
        have hq_step : min (q.val + 2 ^ i.val) (2 ^ m) = q.val + 2 ^ i.val := by omega
        have hL_step : min ((dyadicBlock m t q).val + 2 ^ i.val) (2 ^ m) = L + 2 ^ i.val := by
          rw [hLq]; omega
        have hq_div : (q.val + 2 ^ i.val) / 2 ^ (m - t) = q.val / 2 ^ (m - t) := by
          apply Nat.div_eq_of_lt_le
          · exact Nat.le_trans hL_le (Nat.le_add_right _ _)
          · rw [Nat.add_mul, one_mul]; omega
        have hL_div : (L + 2 ^ i.val) / 2 ^ (m - t) = q.val / 2 ^ (m - t) := by
          apply Nat.div_eq_of_lt_le
          · exact Nat.le_add_right _ _
          · rw [Nat.add_mul, one_mul]; omega
        simp only [hq_step, hL_step, hq_lt', hL_lt', ↓reduceIte, hq_div, hL_div]
      · have hge : m - t ≤ i.val := by omega
        obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 hge
        by_cases hcap : L + 2 ^ i.val < 2 ^ m
        · have hmul : L + 2 ^ i.val = (q.val / 2 ^ (m - t) + k) * 2 ^ (m - t) := by
            rw [hk, Nat.add_mul, Nat.mul_comm k (2 ^ (m - t))]
          have hbound := dyadic_block_upper_bound (m := m) (r := m - t) (by omega) hcap
          rw [hmul, Nat.mul_div_cancel _ hpos_r, ← hmul] at hbound
          have hcap_q : q.val + 2 ^ i.val < 2 ^ m := by omega
          have hq_step : min (q.val + 2 ^ i.val) (2 ^ m) = q.val + 2 ^ i.val := by omega
          have hL_step : min ((dyadicBlock m t q).val + 2 ^ i.val) (2 ^ m) = L + 2 ^ i.val := by
            rw [hLq]; omega
          have hq_div : (q.val + 2 ^ i.val) / 2 ^ (m - t) = q.val / 2 ^ (m - t) + k := by
            rw [hk, Nat.add_mul_div_left _ _ hpos_r]
          have hL_div : (L + 2 ^ i.val) / 2 ^ (m - t) = q.val / 2 ^ (m - t) + k := by
            rw [hk, Nat.add_mul_div_left _ _ hpos_r, Nat.mul_div_cancel _ hpos_r]
          simp only [hq_step, hL_step, hcap_q, hcap, ↓reduceIte, hq_div, hL_div]
        · have hq_step : min (q.val + 2 ^ i.val) (2 ^ m) = 2 ^ m := by omega
          have hL_step : min ((dyadicBlock m t q).val + 2 ^ i.val) (2 ^ m) = 2 ^ m := by
            rw [hLq]; omega
          simp only [hq_step, hL_step, lt_irrefl, ↓reduceIte]
    · rintro ⟨_, hhi⟩
      rw [hLq] at hhi
      rw [naiveSplits_iff]
      refine ⟨(0, ⟨m - t - 1, by omega⟩), ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      rw [dyadicBlock_val, dyadicBlock_val] at hval
      simp only [partialClosureDFA_tr, closureStep_eq_mtr_replicate, chainDFA_mtr_val,
        List.length_replicate, Nat.add_sub_cancel] at hval
      have hL_lt : L + 2 ^ (m - t - 1) < 2 ^ m := by omega
      have hL_step : min ((dyadicBlock m t q).val + 2 ^ (m - t - 1)) (2 ^ m) =
          L + 2 ^ (m - t - 1) := by
        rw [hLq]; omega
      have hL_div : (L + 2 ^ (m - t - 1)) / 2 ^ (m - t) = q.val / 2 ^ (m - t) := by
        apply Nat.div_eq_of_lt_le
        · exact Nat.le_add_right _ _
        · rw [Nat.add_mul, one_mul]; omega
      by_cases hq_lt' : q.val + 2 ^ (m - t - 1) < 2 ^ m
      · have hq_step : min (q.val + 2 ^ (m - t - 1)) (2 ^ m) = q.val + 2 ^ (m - t - 1) := by omega
        have hq_div : (q.val + 2 ^ (m - t - 1)) / 2 ^ (m - t) = q.val / 2 ^ (m - t) + 1 := by
          apply Nat.div_eq_of_lt_le
          · rw [Nat.add_mul, one_mul]; omega
          · rw [Nat.add_mul, Nat.add_mul, one_mul]; omega
        simp only [hq_step, hL_step, hq_lt', hL_lt, ↓reduceIte, hq_div, hL_div] at hval
        rw [Nat.add_mul, one_mul] at hval
        omega
      · have hq_step : min (q.val + 2 ^ (m - t - 1)) (2 ^ m) = 2 ^ m := by omega
        simp only [hq_step, hL_step, lt_irrefl, hL_lt, ↓reduceIte, hL_div] at hval
        omega
  · constructor
    · intro hsp
      have hqeq : q = ⟨2 ^ m, by omega⟩ := by
        ext; have := q.isLt; dsimp only; omega
      have hl : dyadicBlock m t q = q := by
        ext
        simp only [dyadicBlock, hq, ↓reduceDIte]
        exact (congrArg Fin.val hqeq).symm
      exact (not_naiveSplits_of_leader A' hl hsp).elim
    · rintro ⟨hbad, _⟩
      exact (hq hbad).elim

/-- Exponential speedup of Algorithm 5 (`transPR`) over standard partition refinement on the
dyadic chain family `chainDFA (2^m + 1)` (`main.tex:686-688, 1168-1170`):
`transPR` (`naivePR` on `partialClosureDFA`) reaches the exact minimal partition in `m` parallel
iterations, whereas `naivePR` and `sortPR` without partial closure require at least `2^m - 1`
iterations. -/
theorem dyadicChain_transPR_logarithmic (m : ℕ) :
    let A := chainDFA (2 ^ m + 1) (by positivity)
    let A' := partialClosureDFA A m
    let b₀ := initLeaderBlock A' ⟨2 ^ m, by omega⟩ ⟨0, by positivity⟩
    ∃ b, NaivePRRun A' m b₀ b ∧ NaivePRStable A' b ∧ ∀ q₁ q₂, b q₁ = b q₂ ↔ q₁ = q₂ := by
  intro A A' b₀
  have hb0 : dyadicBlock m 0 = b₀ := by
    funext q
    by_cases hq : q.val < 2 ^ m
    · have hrej : q ∉ A'.accept := by
        simp only [A', partialClosureDFA_accept, A, chainDFA_mem_accept_iff, Nat.add_sub_cancel]
        omega
      simp only [b₀, initLeaderBlock_of_not_mem A' _ _ hrej]
      ext
      simp only [dyadicBlock, hq, ↓reduceDIte, Nat.sub_zero, Nat.div_eq_of_lt hq, Nat.zero_mul]
    · have hqeq : q = ⟨2 ^ m, by omega⟩ := by
        ext; have := q.isLt; dsimp only; omega
      have hacc : q ∈ A'.accept := by
        simp only [A', partialClosureDFA_accept, A, chainDFA_mem_accept_iff, Nat.add_sub_cancel]
        exact congrArg Fin.val hqeq
      simp only [b₀, initLeaderBlock_of_mem A' _ _ hacc, dyadicBlock, hq, ↓reduceDIte]
  have hrun_t : ∀ t ≤ m, NaivePRRun A' t b₀ (dyadicBlock m t) := by
    intro t ht
    induction t with
    | zero => rw [← hb0]; exact .refl _
    | succ t ih =>
      have htlt : t < m := by omega
      have hr_eq : 2 ^ (m - t) = 2 ^ (m - t - 1) + 2 ^ (m - t - 1) := by
        have : m - t = (m - t - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      have hpos_h : 0 < 2 ^ (m - t - 1) := by positivity
      have hpos_r : 0 < 2 ^ (m - t) := by positivity
      have he : IsValidElection A' (dyadicBlock m t) (dyadicElection m t) := by
        have haux : ∀ L, (∃ q, dyadicBlock m t q = L ∧ NaiveSplits A' (dyadicBlock m t) q) →
            L.val + 2 ^ (m - t - 1) < 2 ^ m ∧
              dyadicBlock m t (dyadicElection m t L) = L := by
          rintro L ⟨q, hqL, hqsp⟩
          obtain ⟨hqlt, _⟩ := (dyadic_splits_iff m t htlt q).mp hqsp
          have hLq : (dyadicBlock m t q).val = (q.val / 2 ^ (m - t)) * 2 ^ (m - t) := by
            simp only [dyadicBlock, hqlt, ↓reduceDIte]
          have hLval : L.val = (q.val / 2 ^ (m - t)) * 2 ^ (m - t) := by rw [← hqL, hLq]
          have hL_block : L.val + 2 ^ (m - t) ≤ 2 ^ m := by
            rw [hLval]; exact dyadic_block_upper_bound (by omega) hqlt
          have hlt_new : L.val + 2 ^ (m - t - 1) < 2 ^ m := by omega
          have hdiv_new : (L.val + 2 ^ (m - t - 1)) / 2 ^ (m - t) = q.val / 2 ^ (m - t) := by
            apply Nat.div_eq_of_lt_le
            · rw [← hLval]; exact Nat.le_add_right _ _
            · rw [Nat.add_mul, one_mul, ← hLval]; omega
          refine ⟨hlt_new, ?_⟩
          have hval_e : (dyadicElection m t L).val = L.val + 2 ^ (m - t - 1) := by
            simp only [dyadicElection, hlt_new, ↓reduceDIte]
          ext
          simp only [dyadicBlock, hval_e, hlt_new, ↓reduceDIte, hdiv_new, ← hLval]
        refine ⟨fun L hL ↦ (haux L hL).2, fun L hL ↦ ?_⟩
        obtain ⟨hlt_new, hmem⟩ := haux L hL
        rw [dyadic_splits_iff m t htlt, hmem]
        have hval_e : (dyadicElection m t L).val = L.val + 2 ^ (m - t - 1) := by
          simp only [dyadicElection, hlt_new, ↓reduceDIte]
        rw [hval_e]
        exact ⟨hlt_new, le_refl _⟩
      have hstep_eq :
          naivePRStep A' (dyadicBlock m t) (dyadicElection m t) = dyadicBlock m (t + 1) := by
        funext q
        have hsub : m - (t + 1) = m - t - 1 := by omega
        have h2mul : 2 ^ (m - t) = 2 * 2 ^ (m - t - 1) := by omega
        by_cases hq : q.val < 2 ^ m
        · have hLq : (dyadicBlock m t q).val = (q.val / 2 ^ (m - t)) * 2 ^ (m - t) := by
            simp only [dyadicBlock, hq, ↓reduceDIte]
          have hL_le : (dyadicBlock m t q).val ≤ q.val := by
            rw [hLq]; exact Nat.div_mul_le_self _ _
          have hq_lt : q.val < (dyadicBlock m t q).val + 2 ^ (m - t) := by
            rw [hLq]
            have := Nat.div_add_mod q.val (2 ^ (m - t))
            have := Nat.mod_lt q.val hpos_r
            have hcomm : 2 ^ (m - t) * (q.val / 2 ^ (m - t)) =
                (q.val / 2 ^ (m - t)) * 2 ^ (m - t) := Nat.mul_comm _ _
            omega
          by_cases hhi : (dyadicBlock m t q).val + 2 ^ (m - t - 1) ≤ q.val
          · have hsp : NaiveSplits A' (dyadicBlock m t) q :=
              (dyadic_splits_iff m t htlt q).mpr ⟨hq, hhi⟩
            rw [naivePRStep_of_splits A' _ _ hsp]
            have hlt_new : (dyadicBlock m t q).val + 2 ^ (m - t - 1) < 2 ^ m := by omega
            have hdiv : q.val / 2 ^ (m - t - 1) = 2 * (q.val / 2 ^ (m - t)) + 1 := by
              apply Nat.div_eq_of_lt_le
              · have hmul : (2 * (q.val / 2 ^ (m - t)) + 1) * 2 ^ (m - t - 1) =
                    (q.val / 2 ^ (m - t)) * 2 ^ (m - t) + 2 ^ (m - t - 1) := by
                  rw [h2mul]; ring
                rw [hmul, ← hLq]; exact hhi
              · have hmul : (2 * (q.val / 2 ^ (m - t)) + 1 + 1) * 2 ^ (m - t - 1) =
                    (q.val / 2 ^ (m - t)) * 2 ^ (m - t) + 2 ^ (m - t) := by
                  rw [h2mul]; ring
                rw [hmul, ← hLq]; exact hq_lt
            have hval_e : (dyadicElection m t (dyadicBlock m t q)).val =
                (dyadicBlock m t q).val + 2 ^ (m - t - 1) := by
              simp only [dyadicElection, hlt_new, ↓reduceDIte]
            ext
            rw [hval_e, hLq]
            simp only [dyadicBlock, hq, ↓reduceDIte, hsub, hdiv]
            rw [h2mul]
            ring
          · push Not at hhi
            have hnotsp : ¬ NaiveSplits A' (dyadicBlock m t) q := by
              rw [dyadic_splits_iff m t htlt]; omega
            rw [naivePRStep_of_not_splits A' _ _ hnotsp]
            have hdiv : q.val / 2 ^ (m - t - 1) = 2 * (q.val / 2 ^ (m - t)) := by
              apply Nat.div_eq_of_lt_le
              · have hmul : (2 * (q.val / 2 ^ (m - t))) * 2 ^ (m - t - 1) =
                    (q.val / 2 ^ (m - t)) * 2 ^ (m - t) := by
                  rw [h2mul]; ring
                rw [hmul]; exact Nat.div_mul_le_self _ _
              · have hmul : (2 * (q.val / 2 ^ (m - t)) + 1) * 2 ^ (m - t - 1) =
                    (q.val / 2 ^ (m - t)) * 2 ^ (m - t) + 2 ^ (m - t - 1) := by
                  rw [h2mul]; ring
                rw [hmul, ← hLq]; exact hhi
            ext
            rw [hLq]
            simp only [dyadicBlock, hq, ↓reduceDIte, hsub, hdiv]
            rw [h2mul]
            ring
        · have hnotsp : ¬ NaiveSplits A' (dyadicBlock m t) q := by
            rw [dyadic_splits_iff m t htlt]; exact fun h ↦ hq h.1
          rw [naivePRStep_of_not_splits A' _ _ hnotsp]
          simp only [dyadicBlock, hq, ↓reduceDIte]
      rw [← hstep_eq]
      exact .step (ih (by omega)) he
  have hbm_id : ∀ q, dyadicBlock m m q = q := by
    intro q
    by_cases hq : q.val < 2 ^ m
    · ext
      simp only [dyadicBlock, hq, ↓reduceDIte, Nat.sub_self, pow_zero, Nat.div_one, Nat.mul_one]
    · ext
      simp only [dyadicBlock, hq, ↓reduceDIte]
      have := q.isLt
      omega
  refine ⟨dyadicBlock m m, hrun_t m (le_refl m), ?_, ?_⟩
  · rw [naivePRStable_iff]
    intro q a
    simp only [hbm_id]
  · intro q₁ q₂
    simp only [hbm_id]

end ChainFamilyAndFigure1

end Papers.arxiv_2410_22764
