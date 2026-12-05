module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan M. Cleary, Joseph Winjum, Jordan Dood,
   Shunsuke Inenaga, "Revisiting the Folklore Algorithm for Random Access to Grammar-Compressed
   Strings", arXiv:2407.08190, https://arxiv.org/abs/2407.08190. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2407_08190.Defs
public import Papers.arxiv_2407_08190.BitVector
public import Papers.arxiv_2407_08190.Folklore
public import Papers.arxiv_2407_08190.ModifiedFolklore
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Bounds and Space Analysis for FRAS (Section 3.3)

This module formalizes the time and space complexity claims of Section 3.3
(`main.tex:505-537`) of Cleary, Winjum, Dood, and Inenaga (`arXiv:2407.08190`), including:

* **CNF equivalence** (`main.tex:533`): on any length-ordered CNF grammar, Algorithm 2 traverses
  the exact same sequence of non-terminals as Algorithm 1 (`modifiedFolklore_path_eq_folklore`)
  and performs at most `2 * G.height` inner-loop iterations.
* **Standard-bitvector time bounds** (`main.tex:534-535`):
  - `O(log n)` bitvector operations on balanced ordered CNF grammars
    (`modifiedFolklore_balanced_cnf_standard_time`);
  - `O(n)` (`≤ 2 * n`) worst-case inner-loop iterations on arbitrary non-unary SLPs
    (`modifiedFolkloreForSteps_noUnary_le`), together with the `unaryChainSLP` sharpness family
    showing that unary non-terminal chains (`n = 1`, `m` rules) take `m - 1` iterations.
* **Sparse-bitvector query complexity** (`main.tex:529, 534`): wiring the actual Elias–Fano
  `Cslib.Query.lowerBoundQ` binary-search probe counts on `B_S` and `B_X` to prove the exact
  `O(log(n / |S|) + log n * log(m / |L|))` probe bound (`frasSparseTotalProbes_balanced_cnf_le`).
* **Space bounds and Formalization Note 3** (`main.tex:511, 529-532`):
  - `extendedGrammarBits_le_folkloreGrammarBits` (`main.tex:511`);
  - Repaired FRAS metadata space bound `|S|(2 + log₂(n/|S|)) + |L|(2 + log₂(m/|L|)) +
    |L| ⌈log₂(n + 1)⌉` (`frasMetaBits_le`) and the tighter all-sparse variant
    (`frasMetaBitsSparseL_le`);
  - Information-theoretic pigeonhole disproof (`fras_space_literal_impossible`) of the literal
    `+ |L| lg |L|` term in `main.tex:531` on a family of valid, reduced, non-unary, length-ordered
    SLPs (`spaceCounterexampleSLP`).

## Main definitions

* `Papers.arxiv_2407_08190.unaryChainSLP`: unary non-terminal chain SLP showing sharpness of the
  non-unary hypothesis for `O(n)` worst-case runtime.
* `Papers.arxiv_2407_08190.frasSparseTotalProbes`: actual Elias–Fano binary-search probe count
  across `sparseBS` and `sparseBX` during an Algorithm 2 query.
* `Papers.arxiv_2407_08190.frasMetaBits`, `frasMetaBitsSparseL`: repaired FRAS metadata bit
  counts (fixed-width `L` array vs. sparse-bitvector encoding of `L`).
* `Papers.arxiv_2407_08190.paperClaimedMetaBits`, `spaceCounterexampleSLP`: literal `main.tex:531`
  space formula and counterexample family of valid reduced length-ordered SLPs.

## Main results

* `Papers.arxiv_2407_08190.modifiedFolklore_path_eq_folklore`: exact path equivalence with
  Algorithm 1 on ordered CNF grammars (`main.tex:533`).
* `Papers.arxiv_2407_08190.modifiedFolkloreForSteps_noUnary_le`: `≤ 2 * n` worst-case bound for
  non-unary SLPs (`main.tex:535`).
* `Papers.arxiv_2407_08190.frasSparseTotalProbes_balanced_cnf_le`:
  `O(log(n / |S|) + log n * log(m / |L|))` sparse-bitvector query bound (`main.tex:534`).
* `Papers.arxiv_2407_08190.frasMetaBits_le`, `frasMetaBitsSparseL_le`: sharp repaired FRAS space
  bounds.
* `Papers.arxiv_2407_08190.fras_space_literal_impossible`: pigeonhole impossibility of the literal
  `+ |L| lg |L|` bound in `main.tex:531`.
-/

public section

namespace Papers.arxiv_2407_08190

universe u

variable {α : Type u}

/-! ### 1. Equivalence of Algorithms 1 and 2 on CNF Grammars (`main.tex:533`) -/

private theorem modifiedFolkloreDescend_cnf_eq (G : SLP α) (hcnf : G.IsCNF)
    (i : Fin G.numRules) {p : ℕ} (hp1 : 1 ≤ p) (hplen : p ≤ G.expLen i) :
    (modifiedFolkloreDescend G G.symLen (.nonterminal i) p).2.1 =
      (folkloreTraceFrom G G.dpLengthsArray i p).2 ∧
    (modifiedFolkloreDescend G G.symLen (.nonterminal i) p).2.2 ≤ 2 * G.heightOf i := by
  induction hn : i.val using Nat.strong_induction_on generalizing i p with
  | _ n ih =>
    subst hn
    rw [modifiedFolkloreDescend_nonterminal]
    rcases (G.isCNF_iff.mp hcnf) i with ⟨c, hc⟩ | ⟨l, r, hlr⟩
    · rw [folkloreTraceFrom_terminal G G.dpLengthsArray hc, hc, scanRhs_cons]
      have hlen1 : G.expLen i = 1 := by
        rw [SLP.expLen_eq_length_expand, G.expand_eq_flatMap, hc]; rfl
      have hpeq : p = 1 := by omega
      subst hpeq
      have hsym1 : G.symLen (.terminal c) = 1 := rfl
      simp only [hsym1, le_refl, ↓reduceIte]
      rw [G.heightOf_eq_one_of_terminal hc]
      exact ⟨trivial, by omega⟩
    · rw [folkloreTraceFrom_binary G G.dpLengthsArray hlr, hlr, scanRhs_cons]
      have hl : l.val < i.val := G.acyclic i l (by rw [hlr]; simp)
      have hr : r.val < i.val := G.acyclic i r (by rw [hlr]; simp)
      have hdp : G.dpLengthsArray.getD l.val 0 = G.expLen l := dpLengthsArray_getD G l
      have hlen_i : G.expLen i = G.expLen l + G.expLen r := by
        rw [G.expLen_eq_sum_rhs, hlr]
        simp [SLP.symLen_nonterminal]
      have hh : G.heightOf i = 1 + max (G.heightOf l) (G.heightOf r) :=
        G.heightOf_eq_of_binary hlr
      rw [hdp]
      have hsym_l : G.symLen (.nonterminal l) = G.expLen l := rfl
      rw [hsym_l]
      by_cases hple : p ≤ G.expLen l
      · simp only [hple, ↓reduceIte, hl, ↓reduceDIte]
        obtain ⟨ih_path, ih_steps⟩ := ih l.val hl l hp1 hple rfl
        refine ⟨congrArg (i :: ·) ih_path, ?_⟩
        omega
      · simp only [hple, ↓reduceIte]
        have hpr : p - G.expLen l ≤ G.expLen r := by omega
        have hpr1 : 1 ≤ p - G.expLen l := by omega
        rw [scanRhs_cons]
        have hsym_r : G.symLen (.nonterminal r) = G.expLen r := rfl
        simp only [hsym_r, hpr, ↓reduceIte, hr, ↓reduceDIte]
        obtain ⟨ih_path, ih_steps⟩ := ih r.val hr r hpr1 hpr rfl
        refine ⟨congrArg (i :: ·) ih_path, ?_⟩
        omega

/-- Equivalence of Algorithms 1 and 2 on length-ordered CNF grammars (`main.tex:533`): both visit
the exact same derivation-tree path from `S` to the target leaf, and Algorithm 2 executes at most
`2 * G.height` inner `for`-loop iterations. -/
theorem modifiedFolklore_path_eq_folklore (G : SLP α) (hcnf : G.IsCNF) (hmono : Monotone G.expLen)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    modifiedFolklorePath G p = folklorePath G p ∧
    modifiedFolkloreForSteps G p ≤ 2 * G.height := by
  obtain ⟨hr1, hrS, hlo, hhi, -, hpath_eq, hsteps_eq⟩ := modifiedFolkloreTrace_spec G hmono hp1 hpn
  set r := rank1 (startRuleBits G) p
  rw [hpath_eq, hsteps_eq, folklorePath_eq_trace_snd]
  rcases (G.isCNF_iff.mp hcnf) G.start with ⟨c, hc⟩ | ⟨l, rch, hlr⟩
  · have hr_eq : r = 1 := by
      have : (G.rhs G.start).length = 1 := by rw [hc]; rfl
      omega
    have hsym : (G.rhs G.start)[r - 1]'(by omega) = .terminal c := by
      simp [hc, hr_eq]
    rw [hsym, modifiedFolkloreDescend_terminal, folkloreTraceFrom_terminal G G.dpLengthsArray hc]
    exact ⟨rfl, Nat.zero_le _⟩
  · have hlenS : (G.rhs G.start).length = 2 := by rw [hlr]; rfl
    have hlen_t : G.text.length = G.expLen l + G.expLen rch := by
      change G.expLen G.start = G.expLen l + G.expLen rch
      rw [G.expLen_eq_sum_rhs, hlr]
      simp [SLP.symLen_nonterminal]
    have hpos0 : startPos G 0 = 0 := startPos_zero G
    have hpos1 : startPos G 1 = G.expLen l := by
      rw [startPos_eq_sum_take, hlr]
      simp [SLP.symLen_nonterminal]
    rw [folkloreTraceFrom_binary G G.dpLengthsArray hlr, dpLengthsArray_getD]
    have hh : G.height = 1 + max (G.heightOf l) (G.heightOf rch) :=
      G.heightOf_eq_of_binary hlr
    have hr_cases : r = 1 ∨ r = 2 := by omega
    rcases hr_cases with hr1_eq | hr2_eq
    · have hle_l : p ≤ G.expLen l := by
        rw [hr1_eq, hpos1] at hhi; exact hhi
      have hsym : (G.rhs G.start)[r - 1]'(by omega) = .nonterminal l := by
        simp [hlr, hr1_eq]
      have hsp : startPos G (r - 1) = 0 := by rw [hr1_eq, Nat.sub_self, hpos0]
      rw [hsym, hsp, Nat.sub_zero]
      simp only [hle_l, ↓reduceIte]
      obtain ⟨hpath, hsteps⟩ := modifiedFolkloreDescend_cnf_eq G hcnf l hp1 hle_l
      exact ⟨congrArg (G.start :: ·) hpath, by omega⟩
    · have hgt_l : ¬ p ≤ G.expLen l := by
        rw [hr2_eq, show 2 - 1 = 1 by decide, hpos1] at hlo
        omega
      have hsym : (G.rhs G.start)[r - 1]'(by omega) = .nonterminal rch := by
        simp [hlr, hr2_eq]
      have hsp : startPos G (r - 1) = G.expLen l := by
        rw [hr2_eq, show 2 - 1 = 1 by decide, hpos1]
      rw [hsym, hsp]
      simp only [hgt_l, ↓reduceIte]
      obtain ⟨hpath, hsteps⟩ :=
        modifiedFolkloreDescend_cnf_eq G hcnf rch (p := p - G.expLen l) (by omega) (by omega)
      exact ⟨congrArg (G.start :: ·) hpath, by omega⟩

/-! ### 2. General SLP Time Bounds and Standard Bitvectors (`main.tex:534-535`) -/

private theorem le_foldl_max {l : List ℕ} {acc x : ℕ} (hx : x ≤ acc ∨ x ∈ l) :
    x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil =>
    rcases hx with h | h
    · exact h
    · simp at h
  | cons a rest ih =>
    simp only [List.foldl_cons]
    refine ih ?_
    rcases hx with h | h
    · exact Or.inl (le_trans h (le_max_left _ _))
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr hmem

private theorem symHeight_add_one_le_heightOf (G : SLP α) (i : Fin G.numRules)
    {s : Symbol α (Fin G.numRules)} (hs : s ∈ G.rhs i) :
    G.symHeight s + 1 ≤ G.heightOf i := by
  rw [G.heightOf_eq]
  have hmem : G.symHeight s ∈ (G.rhs i).map G.symHeight := List.mem_map_of_mem hs
  have hle := le_foldl_max (acc := 0) (Or.inr hmem)
  omega

private theorem modifiedFolkloreDescend_steps_general (G : SLP α)
    (sym : Symbol α (Fin G.numRules)) {p : ℕ} (hp1 : 1 ≤ p) (hplen : p ≤ G.symLen sym) :
    (modifiedFolkloreDescend G G.symLen sym p).2.1.length ≤ G.symHeight sym ∧
    (modifiedFolkloreDescend G G.symLen sym p).2.2 ≤ (p - 1) + G.symHeight sym := by
  cases sym with
  | terminal c =>
    rw [modifiedFolkloreDescend_terminal]
    simp [SLP.symHeight_terminal]
  | nonterminal i =>
    induction hn : i.val using Nat.strong_induction_on generalizing i p with
    | _ n ih =>
      subst hn
      rw [modifiedFolkloreDescend_nonterminal]
      have hplen_sum : p ≤ ((G.rhs i).map G.symLen).sum := by
        rw [← G.expLen_eq_sum_rhs]; exact hplen
      obtain ⟨s, p', iters, hscan, hmem, hp'1, hp'le, hp'p, _, _, hitp, _⟩ :=
        scanRhs_spec G (G.rhs i) p hp1 hplen_sum
      simp only [hscan]
      cases s with
      | terminal c =>
        have hh1 : 1 ≤ G.heightOf i := G.heightOf_pos i
        refine ⟨?_, ?_⟩
        · simpa [SLP.symHeight_nonterminal] using hh1
        · change iters ≤ (p - 1) + G.heightOf i
          omega
      | nonterminal j =>
        have hlt : j.val < i.val := G.acyclic i j hmem
        have hhj : G.heightOf j + 1 ≤ G.heightOf i :=
          symHeight_add_one_le_heightOf G i hmem
        simp only [hlt, ↓reduceDIte]
        obtain ⟨ih_len, ih_it⟩ := ih j.val hlt hp'1 j hp'le rfl
        refine ⟨?_, ?_⟩
        · simp only [List.length_cons, SLP.symHeight_nonterminal] at ih_len ⊢
          omega
        · simp only [SLP.symHeight_nonterminal] at ih_it ⊢
          omega

/-- The number of non-terminals visited by Algorithm 2 is at most the derivation-tree height
`h(G)`. -/
theorem modifiedFolklorePath_length_le_height (G : SLP α) (hmono : Monotone G.expLen) {p : ℕ}
    (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    (modifiedFolklorePath G p).length ≤ G.height := by
  obtain ⟨hr1, hrS, hlo, hhi, -, hpath_eq, -⟩ := modifiedFolkloreTrace_spec G hmono hp1 hpn
  set r := rank1 (startRuleBits G) p
  have hhi_succ : p ≤ startPos G (r - 1 + 1) := by
    have heq : r - 1 + 1 = r := by omega
    rwa [heq]
  have hp'_le : p - startPos G (r - 1) ≤ G.symLen ((G.rhs G.start)[r - 1]'(by omega)) := by
    rw [startPos_succ G (by omega)] at hhi_succ; omega
  have hstep :=
    (modifiedFolkloreDescend_steps_general G ((G.rhs G.start)[r - 1]'(by omega)) (by omega)
      hp'_le).1
  have hsym_h := symHeight_add_one_le_heightOf G G.start
    (List.getElem_mem (l := G.rhs G.start) (n := r - 1) (by omega))
  rw [hpath_eq, List.length_cons]
  dsimp only [r] at hstep hsym_h
  change (modifiedFolkloreDescend G G.symLen _ _).2.1.length + 1 ≤ G.heightOf G.start
  omega

/-- General upper bound on Algorithm 2 inner `for`-loop iterations: at most `(p - 1) + h(G)`. -/
theorem modifiedFolkloreForSteps_le_add_height (G : SLP α) (hmono : Monotone G.expLen) {p : ℕ}
    (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    modifiedFolkloreForSteps G p ≤ (p - 1) + G.height := by
  obtain ⟨hr1, hrS, hlo, hhi, -, -, hsteps_eq⟩ := modifiedFolkloreTrace_spec G hmono hp1 hpn
  set r := rank1 (startRuleBits G) p
  have hhi_succ : p ≤ startPos G (r - 1 + 1) := by
    have heq : r - 1 + 1 = r := by omega
    rwa [heq]
  have hp'_le : p - startPos G (r - 1) ≤ G.symLen ((G.rhs G.start)[r - 1]'(by omega)) := by
    rw [startPos_succ G (by omega)] at hhi_succ; omega
  have hstep :=
    (modifiedFolkloreDescend_steps_general G ((G.rhs G.start)[r - 1]'(by omega)) (by omega)
      hp'_le).2
  have hsym_h := symHeight_add_one_le_heightOf G G.start
    (List.getElem_mem (l := G.rhs G.start) (n := r - 1) (by omega))
  rw [hsteps_eq]
  dsimp only [r] at hstep hsym_h
  change (modifiedFolkloreDescend G G.symLen _ _).2.2 ≤ (p - 1) + G.heightOf G.start
  omega

/-- Under `IsNoUnaryNonterminal`, derivation-tree height satisfies `G.height ≤ |G.text|`. -/
theorem height_le_text_length_of_noUnary (G : SLP α) (hnu : G.IsNoUnaryNonterminal) :
    G.height ≤ G.text.length :=
  G.heightOf_le_expLen_of_noUnary hnu G.start

/-- Worst-case `O(n)` time bound for Algorithm 2 on arbitrary non-unary SLPs (`main.tex:535`):
without CNF conversion or balancing, `modifiedFolkloreForSteps G p ≤ 2 * |G.text|`. -/
theorem modifiedFolkloreForSteps_noUnary_le (G : SLP α) (hnu : G.IsNoUnaryNonterminal)
    (hmono : Monotone G.expLen) {p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    modifiedFolkloreForSteps G p ≤ 2 * G.text.length := by
  have h1 := modifiedFolkloreForSteps_le_add_height G hmono hp1 hpn
  have h2 := height_le_text_length_of_noUnary G hnu
  omega

/-- Balanced CNF standard-bitvector query bound (`main.tex:534`): when `G` is a balanced
length-ordered CNF grammar (`h(G) ≤ c * (⌊log₂ n⌋ + 1)`), Algorithm 2 performs at most
`1 + 2 * c * (⌊log₂ n⌋ + 1) = O(log n)` bitvector operations. -/
theorem modifiedFolklore_balanced_cnf_standard_time (G : SLP α) (hcnf : G.IsCNF)
    (hmono : Monotone G.expLen) {c : ℕ}
    (hbal : G.height ≤ c * (Nat.log 2 G.text.length + 1))
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    1 + modifiedFolkloreForSteps G p ≤ 1 + 2 * c * (Nat.log 2 G.text.length + 1) := by
  have h1 := (modifiedFolklore_path_eq_folklore G hcnf hmono hp1 hpn).2
  have h2 : 2 * G.height ≤ 2 * (c * (Nat.log 2 G.text.length + 1)) :=
    Nat.mul_le_mul_left 2 hbal
  rw [← Nat.mul_assoc] at h2
  omega

/-- Unary non-terminal chain SLP of `m` rules (`X_0 → c`, `X_{k+1} → X_k`) deriving `[c]` of
length `n = 1`, witnessing that `IsNoUnaryNonterminal` is necessary for the `O(n)` worst-case
runtime bound in `main.tex:535`. -/
@[expose] def unaryChainSLP (c : α) (m : ℕ) (hm : 1 ≤ m) : SLP α where
  numRules := m
  start := ⟨m - 1, by omega⟩
  rhs i :=
    if _ : i.val = 0 then [.terminal c]
    else [.nonterminal ⟨i.val - 1, by have := i.isLt; omega⟩]
  rhs_ne_nil i := by
    split_ifs <;> simp
  acyclic i j hj := by
    split_ifs at hj with h0
    · simp at hj
    · simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hj
      subst hj
      dsimp only
      omega

/-- Sharpness of `IsNoUnaryNonterminal`: `unaryChainSLP c m hm` is reduced and length-ordered with
`|text| = 1`, `height = m`, and Algorithm 2 performs `m - 1` inner-loop iterations at `p = 1`. -/
theorem unaryChainSLP_spec (c : α) (m : ℕ) (hm : 1 ≤ m) :
    (unaryChainSLP c m hm).IsNoUselessRules ∧
    (unaryChainSLP c m hm).IsLengthOrdered ∧
    (unaryChainSLP c m hm).text = [c] ∧
    (unaryChainSLP c m hm).height = m ∧
    modifiedFolkloreForSteps (unaryChainSLP c m hm) 1 = m - 1 := by
  set G := unaryChainSLP c m hm
  have hnum : G.numRules = m := rfl
  have hexp : ∀ (k : ℕ) (hk : k < m), G.expand ⟨k, by rw [hnum]; exact hk⟩ = [c] := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [G.expand_eq_flatMap]
      have hr : G.rhs ⟨0, by rw [hnum]; exact hk⟩ = [.terminal c] := by simp [G, unaryChainSLP]
      rw [hr]; rfl
    | succ k ih =>
      intro hk
      rw [G.expand_eq_flatMap]
      have hr : G.rhs ⟨k + 1, by rw [hnum]; exact hk⟩ =
          [.nonterminal ⟨k, by rw [hnum]; omega⟩] := by
        simp [G, unaryChainSLP]
      rw [hr]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal]
      exact ih (by omega)
  have hlen : ∀ i : Fin G.numRules, G.expLen i = 1 := by
    intro i
    have hi : i.val < m := by simpa [hnum] using i.isLt
    have h1 : G.expand i = [c] := by
      convert hexp i.val hi
    rw [SLP.expLen_eq_length_expand, h1]
    rfl
  have hmono : Monotone G.expLen := by
    intro a b _; rw [hlen a, hlen b]
  have hh_of : ∀ (k : ℕ) (hk : k < m), G.heightOf ⟨k, by rw [hnum]; exact hk⟩ = k + 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact G.heightOf_eq_one_of_terminal (c := c) (by simp [G, unaryChainSLP])
    | succ k ih =>
      intro hk
      rw [G.heightOf_eq]
      have hr : G.rhs ⟨k + 1, by rw [hnum]; exact hk⟩ =
          [.nonterminal ⟨k, by rw [hnum]; omega⟩] := by
        simp [G, unaryChainSLP]
      rw [hr]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
        SLP.symHeight_nonterminal, Nat.zero_max, ih (by omega)]
      omega
  have hnu : G.IsNoUselessRules := by
    rw [SLP.isNoUselessRules_iff]
    have hreach : ∀ d (hd : d ≤ m - 1),
        G.Reachable G.start ⟨m - 1 - d, by rw [hnum]; omega⟩ := by
      intro d
      induction d with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        refine hprev.tail ?_
        rw [SLP.directDep_iff]
        have hne : m - 1 - d ≠ 0 := by omega
        have hr : G.rhs ⟨m - 1 - d, by rw [hnum]; omega⟩ =
            [.nonterminal ⟨m - 1 - d - 1, by rw [hnum]; omega⟩] := by
          simp [G, unaryChainSLP, hne]
        rw [hr]
        have hsub : (⟨m - 1 - (d + 1), by rw [hnum]; omega⟩ : Fin G.numRules) =
            ⟨m - 1 - d - 1, by rw [hnum]; omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub]
        exact List.mem_cons_self
    intro j
    have hj : j.val < m := by simpa [hnum] using j.isLt
    have h := hreach (m - 1 - j.val) (by omega)
    have hlt' : m - 1 - (m - 1 - j.val) < G.numRules := by
      have : m - 1 - (m - 1 - j.val) = j.val := by omega
      rw [this]; exact j.isLt
    have heq : (⟨m - 1 - (m - 1 - j.val), hlt'⟩ : Fin G.numRules) = j :=
      Fin.ext (by dsimp only; omega)
    rwa [heq] at h
  have hdesc : ∀ (k : ℕ) (hk : k < m),
      (modifiedFolkloreDescend G G.symLen (.nonterminal ⟨k, by rw [hnum]; exact hk⟩) 1).2.2 =
        k + 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [modifiedFolkloreDescend_nonterminal]
      have hr : G.rhs ⟨0, by rw [hnum]; exact hk⟩ = [.terminal c] := by simp [G, unaryChainSLP]
      rw [hr, scanRhs_cons]
      have hsym1 : G.symLen (.terminal c) = 1 := rfl
      simp [hsym1]
    | succ k ih =>
      intro hk
      rw [modifiedFolkloreDescend_nonterminal]
      have hr : G.rhs ⟨k + 1, by rw [hnum]; exact hk⟩ =
          [.nonterminal ⟨k, by rw [hnum]; omega⟩] := by
        simp [G, unaryChainSLP]
      rw [hr, scanRhs_cons]
      have hsym1 : G.symLen (.nonterminal ⟨k, by rw [hnum]; omega⟩) = 1 :=
        hlen ⟨k, by rw [hnum]; omega⟩
      simp only [hsym1, le_refl, ↓reduceIte, Nat.lt_succ_self, ↓reduceDIte]
      rw [ih (by omega)]
      omega
  have htext : G.text = [c] := hexp (m - 1) (by omega)
  have hsteps : modifiedFolkloreForSteps G 1 = m - 1 := by
    obtain ⟨hr1, hrS, -, -, -, -, hst⟩ :=
      modifiedFolkloreTrace_spec G hmono (p := 1) (le_refl 1) (by rw [htext]; simp)
    have hlen1 : (G.rhs G.start).length = 1 := by
      change (G.rhs ⟨m - 1, by rw [hnum]; omega⟩).length = 1
      by_cases hm1 : m - 1 = 0 <;> simp [G, unaryChainSLP, hm1]
    have hr_eq : rank1 (startRuleBits G) 1 = 1 := by omega
    rw [hst]
    simp only [hr_eq, Nat.sub_self, startPos_zero, Nat.sub_zero]
    by_cases hm1 : m = 1
    · subst hm1
      have hsym : (G.rhs G.start)[0]'(by omega) = .terminal c := by
        simp [G, unaryChainSLP]
      rw [hsym, modifiedFolkloreDescend_terminal]
    · have hne : m - 1 ≠ 0 := by omega
      have hsym : (G.rhs G.start)[0]'(by omega) = .nonterminal ⟨m - 2, by rw [hnum]; omega⟩ := by
        have hr : G.rhs G.start = [.nonterminal ⟨m - 2, by rw [hnum]; omega⟩] := by
          change G.rhs ⟨m - 1, by rw [hnum]; omega⟩ = _
          have hsub : m - 1 - 1 = m - 2 := by omega
          simp [G, unaryChainSLP, hne, hsub]
        simp [hr]
      rw [hsym, hdesc (m - 2) (by omega)]
      omega
  refine ⟨hnu, (G.isLengthOrdered_iff).mpr ⟨hmono, by change (m - 1) + 1 = m; omega⟩, htext, ?_,
    hsteps⟩
  have := hh_of (m - 1) (by omega)
  have heq : m - 1 + 1 = m := by omega
  rwa [heq] at this

/-! ### 3. Sparse-Bitvector Query Complexity (`main.tex:529, 534`) -/

/-- Actual Elias–Fano binary-search probe count incurred by `scanRhs` on `sparseBX`. -/
def scanRhsProbes {m : ℕ} (svX : SparseBitVector) (L : List ℕ) :
    List (Symbol α (Fin m)) → ℕ → ℕ
  | [], _ => 0
  | s :: rest, p =>
    let len := frasSymLen L svX.efRank s
    let here := match s with
      | .terminal _ => 0
      | .nonterminal j => (svX.efRankQuery (j.val + 1)).countQueries (svX.efRankOracle (j.val + 1))
    if p ≤ len then here
    else here + scanRhsProbes svX L rest (p - len)

/-- Actual Elias–Fano binary-search probe count incurred by `modifiedFolkloreDescend` on
`sparseBX`. -/
def modifiedFolkloreDescendProbes (G : SLP α) (svX : SparseBitVector) (L : List ℕ)
    (sym : Symbol α (Fin G.numRules)) (p : ℕ) : ℕ :=
  match sym with
  | .terminal _ => 0
  | .nonterminal i =>
    let lenFn := frasSymLen L svX.efRank
    let scan := scanRhs lenFn (G.rhs i) p
    let here := scanRhsProbes svX L (G.rhs i) p
    match scan.1 with
    | none => here
    | some (.terminal _) => here
    | some (.nonterminal j) =>
      if _ : j.val < i.val then
        here + modifiedFolkloreDescendProbes G svX L (.nonterminal j) scan.2.1
      else here
termination_by match sym with | .terminal _ => 0 | .nonterminal i => i.val + 1

/-- Total Elias–Fano binary-search probes (`Cslib.FreeM.countQueries` on `Cslib.Query.lowerBoundQ`)
performed by Algorithm 2 across `sparseBS` (one `rank` query) and `sparseBX` (one `rank` query per
non-terminal inspected in the inner loop). -/
@[expose] def frasSparseTotalProbes (G : SLP α) (p : ℕ) : ℕ :=
  let idx := FRASIndex.build G
  let pS := (idx.sparseBS.efRankQuery p).countQueries (idx.sparseBS.efRankOracle p)
  let r := idx.sparseBS.efRank p
  match (G.rhs G.start)[r - 1]? with
  | none => pS
  | some sym =>
    let p' := p - idx.sparseBS.efSelectZero r
    pS + modifiedFolkloreDescendProbes G idx.sparseBX idx.uniqueLen sym p'

private theorem scanRhsProbes_le (G : SLP α) (syms : List (Symbol α (Fin G.numRules))) (p : ℕ) :
    let svX := SparseBitVector.ofBitString (ruleLengthBits G)
    scanRhsProbes svX (uniqueLengths G) syms p ≤
      (scanRhs (frasSymLen (uniqueLengths G) svX.efRank) syms p).2.2 *
        (Nat.log 2 (G.numRules / (uniqueLengths G).length) + 1) := by
  intro svX
  set B := Nat.log 2 (G.numRules / (uniqueLengths G).length) + 1
  induction syms generalizing p with
  | nil => simp [scanRhsProbes, scanRhs_nil]
  | cons s rest ih =>
    rw [scanRhsProbes.eq_def, scanRhs_cons]
    dsimp only
    cases s with
    | terminal c =>
      dsimp only
      split_ifs with hple
      · exact Nat.zero_le _
      · have ih' := ih (p - frasSymLen (m := G.numRules) (uniqueLengths G) svX.efRank (.terminal c))
        rw [Nat.add_mul, Nat.one_mul]
        omega
    | nonterminal j =>
      dsimp only
      have hpr : (svX.efRankQuery (j.val + 1)).countQueries (svX.efRankOracle (j.val + 1)) ≤ B := by
        have h := SparseBitVector.efRank_probes_le (ruleLengthBits G) (j.val + 1)
        rwa [weight_ruleLengthBits] at h
      split_ifs with hple
      · dsimp only
        rw [Nat.one_mul]
        exact hpr
      · dsimp only
        have ih' := ih (p - frasSymLen (α := α) (uniqueLengths G) svX.efRank (.nonterminal j))
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm _ B]
        exact Nat.add_le_add hpr ih'

private theorem modifiedFolkloreDescendProbes_le (G : SLP α)
    (sym : Symbol α (Fin G.numRules)) (p : ℕ) :
    let svX := SparseBitVector.ofBitString (ruleLengthBits G)
    modifiedFolkloreDescendProbes G svX (uniqueLengths G) sym p ≤
      (modifiedFolkloreDescend G (frasSymLen (uniqueLengths G) svX.efRank) sym p).2.2 *
        (Nat.log 2 (G.numRules / (uniqueLengths G).length) + 1) := by
  intro svX
  set B := Nat.log 2 (G.numRules / (uniqueLengths G).length) + 1
  cases sym with
  | terminal c =>
    rw [modifiedFolkloreDescendProbes, modifiedFolkloreDescend_terminal]
    simp
  | nonterminal i =>
    induction hn : i.val using Nat.strong_induction_on generalizing i p with
    | _ n ih =>
      subst hn
      rw [modifiedFolkloreDescendProbes, modifiedFolkloreDescend_nonterminal]
      have hscan := scanRhsProbes_le G (G.rhs i) p
      dsimp only at hscan ⊢
      cases h1 : (scanRhs (frasSymLen (uniqueLengths G) svX.efRank) (G.rhs i) p).1 with
      | none => exact hscan
      | some nextSym =>
        cases nextSym with
        | terminal c => exact hscan
        | nonterminal j =>
          dsimp only
          split_ifs with hlt
          · have ih' := ih j.val hlt
              (scanRhs (frasSymLen (uniqueLengths G) svX.efRank) (G.rhs i) p).2.1 j rfl
            rw [Nat.add_mul]
            exact Nat.add_le_add hscan ih'
          · exact hscan

/-- General sparse-bitvector probe bound for Algorithm 2 (`main.tex:529, 534`): total Elias–Fano
binary-search probes are at most `(⌊log₂(n / |S|)⌋ + 1) + forSteps * (⌊log₂(m / |L|)⌋ + 1)`. -/
theorem frasSparseTotalProbes_le (G : SLP α) (p : ℕ) :
    frasSparseTotalProbes G p ≤
      (Nat.log 2 (G.text.length / (G.rhs G.start).length) + 1) +
        modifiedFolkloreForSteps G p *
          (Nat.log 2 (G.numRules / (uniqueLengths G).length) + 1) := by
  unfold frasSparseTotalProbes
  rw [modifiedFolkloreForSteps_eq_sparse]
  simp only [FRASIndex.build_uniqueLen, FRASIndex.build_sparseBS, FRASIndex.build_sparseBX]
  have hpS :
      ((SparseBitVector.ofBitString (startRuleBits G)).efRankQuery p).countQueries
        ((SparseBitVector.ofBitString (startRuleBits G)).efRankOracle p) ≤
      Nat.log 2 (G.text.length / (G.rhs G.start).length) + 1 := by
    have h := SparseBitVector.efRank_probes_le (startRuleBits G) p
    rwa [weight_startRuleBits] at h
  cases hget : (G.rhs G.start)[(SparseBitVector.ofBitString (startRuleBits G)).efRank p - 1]? with
  | none =>
    simp only [Nat.zero_mul, add_zero]
    exact hpS
  | some sym =>
    dsimp only
    have hdesc := modifiedFolkloreDescendProbes_le G sym
      (p - (SparseBitVector.ofBitString (startRuleBits G)).efSelectZero
        ((SparseBitVector.ofBitString (startRuleBits G)).efRank p))
    exact Nat.add_le_add hpS hdesc

/-- Sparse-bitvector probe bound on length-ordered CNF grammars: at most
`(⌊log₂(n / |S|)⌋ + 1) + 2 * h(G) * (⌊log₂(m / |L|)⌋ + 1)`. -/
theorem frasSparseTotalProbes_cnf_le (G : SLP α) (hcnf : G.IsCNF) (hmono : Monotone G.expLen)
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    frasSparseTotalProbes G p ≤
      (Nat.log 2 (G.text.length / (G.rhs G.start).length) + 1) +
        2 * G.height * (Nat.log 2 (G.numRules / (uniqueLengths G).length) + 1) := by
  have h1 := frasSparseTotalProbes_le G p
  have h2 := (modifiedFolklore_path_eq_folklore G hcnf hmono hp1 hpn).2
  have h3 := Nat.mul_le_mul_right (Nat.log 2 (G.numRules / (uniqueLengths G).length) + 1) h2
  omega

/-- Balanced CNF sparse-bitvector query bound (`main.tex:534`): on a balanced length-ordered CNF
grammar (`h(G) ≤ c * (⌊log₂ n⌋ + 1)`), Algorithm 2 performs at most
`O(log(n / |S|) + log n * log(m / |L|))` binary-search probes. -/
theorem frasSparseTotalProbes_balanced_cnf_le (G : SLP α) (hcnf : G.IsCNF)
    (hmono : Monotone G.expLen) {c : ℕ}
    (hbal : G.height ≤ c * (Nat.log 2 G.text.length + 1))
    {p : ℕ} (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    frasSparseTotalProbes G p ≤
      (Nat.log 2 (G.text.length / (G.rhs G.start).length) + 1) +
        2 * c * (Nat.log 2 G.text.length + 1) *
          (Nat.log 2 (G.numRules / (uniqueLengths G).length) + 1) := by
  have h1 := frasSparseTotalProbes_cnf_le G hcnf hmono hp1 hpn
  have h2 : 2 * G.height ≤ 2 * c * (Nat.log 2 G.text.length + 1) := by
    have := Nat.mul_le_mul_left 2 hbal
    rwa [← Nat.mul_assoc] at this
  have h3 := Nat.mul_le_mul_right (Nat.log 2 (G.numRules / (uniqueLengths G).length) + 1) h2
  omega

/-! ### 4. Space Complexity Bounds and Formalization Note 3 (`main.tex:511, 529-532`) -/

/-- For any CNF grammar `G`, the extended grammar encoding size (c) is at most the folklore pair
array size (a) (`main.tex:511`). -/
theorem extendedGrammarBits_le_folkloreGrammarBits (G : SLP α) (hcnf : G.IsCNF) (σ : ℕ) :
    extendedGrammarBits G σ ≤ folkloreGrammarBits G.numRules σ := by
  rw [extendedGrammarBits_eq_mul_clog, folkloreGrammarBits_eq_mul_clog]
  exact Nat.mul_le_mul_right _ (cnf_size_le_two_mul_numRules G hcnf)

/-- Exact bit size of the FRAS metadata `(sparseBS, sparseBX, L)` when the sorted array `L` of
`|L|` unique rule lengths in `{1, ..., n}` is stored in fixed width `⌈log₂(n + 1)⌉` bits per
entry (`main.tex:516-519, 528-531`, repaired). -/
@[expose] def frasMetaBits (G : SLP α) : ℕ :=
  let idx := FRASIndex.build G
  idx.sparseBS.bitSize + idx.sparseBX.bitSize +
    (uniqueLengths G).length * Nat.clog 2 (G.text.length + 1)

/-- Sharp repaired FRAS metadata space bound (`main.tex:529-531`):
`frasMetaBits G ≤ |S|(2 + log₂(n / |S|)) + |L|(2 + log₂(m / |L|)) + |L| ⌈log₂(n + 1)⌉`. -/
theorem frasMetaBits_le (G : SLP α) :
    (frasMetaBits G : ℝ) ≤
      ((G.rhs G.start).length : ℝ) *
        (2 + Real.logb 2 ((G.text.length : ℝ) / ((G.rhs G.start).length : ℝ))) +
      ((uniqueLengths G).length : ℝ) *
        (2 + Real.logb 2 ((G.numRules : ℝ) / ((uniqueLengths G).length : ℝ))) +
      ((uniqueLengths G).length : ℝ) * (Nat.clog 2 (G.text.length + 1) : ℝ) := by
  unfold frasMetaBits
  simp only [FRASIndex.build_sparseBS, FRASIndex.build_sparseBX]
  have hS_pos : 0 < Cslib.BitString.weight (startRuleBits G) := by
    rw [weight_startRuleBits]
    exact List.length_pos_of_ne_nil (G.rhs_ne_nil G.start)
  have hX_pos : 0 < Cslib.BitString.weight (ruleLengthBits G) := by
    rw [weight_ruleLengthBits]
    have : 0 < Cslib.BitString.weight (ruleLengthBits G) := by
      have h0 := ruleLengthBits_zero G
      have hmem : (⟨0, G.numRules_pos⟩ : Fin G.numRules) ∈
          Cslib.BitString.positions (ruleLengthBits G) :=
        (Cslib.BitString.mem_positions (x := ruleLengthBits G)).mpr h0
      rw [← Cslib.BitString.length_positions]
      exact List.length_pos_of_mem hmem
    rwa [← weight_ruleLengthBits]
  have hbS := SparseBitVector.bitSize_le (startRuleBits G) hS_pos
  have hbX := SparseBitVector.bitSize_le (ruleLengthBits G) hX_pos
  rw [weight_startRuleBits] at hbS
  rw [weight_ruleLengthBits] at hbX
  push_cast
  linarith

/-- Bitvector of length `n + 1` encoding the set of unique rule lengths `L ⊆ {1, ..., n}` when
`G` has no useless rules. -/
@[expose] def uniqueLengthsBitString (G : SLP α) : Cslib.BitString (G.text.length + 1) :=
  fun i ↦ decide (i.val ∈ uniqueLengths G)

/-- Alternative FRAS metadata bit size when `L` is also stored as an Elias–Fano sparse bitvector
over `{0, ..., n}`. -/
@[expose] def frasMetaBitsSparseL (G : SLP α) : ℕ :=
  let idx := FRASIndex.build G
  idx.sparseBS.bitSize + idx.sparseBX.bitSize +
    (SparseBitVector.ofBitString (uniqueLengthsBitString G)).bitSize

private theorem weight_uniqueLengthsBitString (G : SLP α) (hnu : G.IsNoUselessRules)
    (hmono : Monotone G.expLen) :
    Cslib.BitString.weight (uniqueLengthsBitString G) = (uniqueLengths G).length := by
  have hnodup : (uniqueLengths G).Nodup :=
    (uniqueLengths_pairwise_lt G hmono).imp fun {_ _} h ↦ ne_of_lt h
  have hmap_eq : (Cslib.BitString.positions (uniqueLengthsBitString G)).map Fin.val =
      uniqueLengths G := by
    have h1 : ((Cslib.BitString.positions (uniqueLengthsBitString G)).map Fin.val).Pairwise
        (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_map]
      exact (List.pairwise_iff_getElem.mp
        (Cslib.BitString.pairwise_positions (uniqueLengthsBitString G))) i j
          (by simpa using hi) (by simpa using hj) hij
    have h2 : (uniqueLengths G).Pairwise (· < ·) := uniqueLengths_pairwise_lt G hmono
    have hperm : ((Cslib.BitString.positions (uniqueLengthsBitString G)).map Fin.val).Perm
        (uniqueLengths G) := by
      refine (List.perm_ext_iff_of_nodup (h1.imp fun {_ _} h ↦ ne_of_lt h) hnodup).mpr fun x ↦ ?_
      simp only [List.mem_map]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have ht := (Cslib.BitString.mem_positions (x := uniqueLengthsBitString G)).mp hi
        simpa [uniqueLengthsBitString] using ht
      · intro hx
        obtain ⟨j, hj⟩ := (mem_uniqueLengths_iff G hmono x).mp hx
        have hle : x ≤ G.text.length := by
          rw [← hj]
          exact G.expLen_le_text_length_of_noUseless hnu j
        refine ⟨⟨x, by omega⟩, ?_, rfl⟩
        exact (Cslib.BitString.mem_positions (x := uniqueLengthsBitString G)).mpr
          (by simp [uniqueLengthsBitString, hx])
    exact hperm.eq_of_pairwise (fun _ _ _ _ hlt1 hlt2 ↦ absurd (lt_trans hlt1 hlt2) (lt_irrefl _))
      h1 h2
  rw [← Cslib.BitString.length_positions, ← List.length_map (f := Fin.val), hmap_eq]

/-- Tighter all-sparse FRAS metadata space bound: when `L` is also encoded as an Elias–Fano sparse
bitvector over `{0, ..., n}`, the metadata uses at most
`|S|(2 + log₂(n/|S|)) + |L|(2 + log₂(m/|L|)) + |L|(2 + log₂((n + 1)/|L|))` bits. -/
theorem frasMetaBitsSparseL_le (G : SLP α) (hnu : G.IsNoUselessRules) (hmono : Monotone G.expLen) :
    (frasMetaBitsSparseL G : ℝ) ≤
      ((G.rhs G.start).length : ℝ) *
        (2 + Real.logb 2 ((G.text.length : ℝ) / ((G.rhs G.start).length : ℝ))) +
      ((uniqueLengths G).length : ℝ) *
        (2 + Real.logb 2 ((G.numRules : ℝ) / ((uniqueLengths G).length : ℝ))) +
      ((uniqueLengths G).length : ℝ) *
        (2 + Real.logb 2 (((G.text.length + 1 : ℕ) : ℝ) / ((uniqueLengths G).length : ℝ))) := by
  unfold frasMetaBitsSparseL
  simp only [FRASIndex.build_sparseBS, FRASIndex.build_sparseBX]
  have hS_pos : 0 < Cslib.BitString.weight (startRuleBits G) := by
    rw [weight_startRuleBits]
    exact List.length_pos_of_ne_nil (G.rhs_ne_nil G.start)
  have hX_pos : 0 < Cslib.BitString.weight (ruleLengthBits G) := by
    have h0 := ruleLengthBits_zero G
    have hmem : (⟨0, G.numRules_pos⟩ : Fin G.numRules) ∈
        Cslib.BitString.positions (ruleLengthBits G) :=
      (Cslib.BitString.mem_positions (x := ruleLengthBits G)).mpr h0
    rw [← Cslib.BitString.length_positions]
    exact List.length_pos_of_mem hmem
  have hL_pos : 0 < Cslib.BitString.weight (uniqueLengthsBitString G) := by
    rw [weight_uniqueLengthsBitString G hnu hmono, ← weight_ruleLengthBits]
    exact hX_pos
  have hbS := SparseBitVector.bitSize_le (startRuleBits G) hS_pos
  have hbX := SparseBitVector.bitSize_le (ruleLengthBits G) hX_pos
  have hbL := SparseBitVector.bitSize_le (uniqueLengthsBitString G) hL_pos
  rw [weight_startRuleBits] at hbS
  rw [weight_ruleLengthBits] at hbX
  rw [weight_uniqueLengthsBitString G hnu hmono] at hbL
  push_cast at hbL ⊢
  linarith

/-! #### Formalization Note 3: Information-Theoretic Disproof of Literal `main.tex:531` -/

/-- Literal FRAS metadata space bound claimed in `main.tex:531`:
`|S|(2 + log₂(n/|S|)) + |L|(2 + log₂(m/|L|)) + |L| log₂ |L|`. -/
@[expose] noncomputable def paperClaimedMetaBits (n m s l : ℕ) : ℝ :=
  (s : ℝ) * (2 + Real.logb 2 ((n : ℝ) / (s : ℝ))) +
    (l : ℝ) * (2 + Real.logb 2 ((m : ℝ) / (l : ℝ))) +
    (l : ℝ) * Real.logb 2 (l : ℝ)

/-- Family of `(2^30)^4 = 2^120` valid, reduced, non-unary, length-ordered 7-rule SLPs with fixed
parameters `(n, m, |S|, |L|) = (2^33 + 4, 7, 2, 7)` whose unique-length arrays `L` are pairwise
distinct, witnessing the impossibility of the literal `+ |L| lg |L|` bound in `main.tex:531`. -/
@[expose] def spaceCounterexampleSLP (f : Fin 4 → Fin (2 ^ 30)) : SLP Unit :=
  let M : ℕ := 2 ^ 30
  let d0 : ℕ := 2 + (f 0).val
  let d1 : ℕ := 2 + M + (f 1).val
  let d2 : ℕ := 2 + 2 * M + (f 2).val
  let d3 : ℕ := 2 + 3 * M + (f 3).val
  let N : ℕ := 4 * M + 2
  { numRules := 7
    start := ⟨6, by decide⟩
    rhs := fun i ↦
      match i.val with
      | 0 => [.terminal ()]
      | 1 => List.replicate d0 (.nonterminal ⟨0, by decide⟩)
      | 2 => .nonterminal ⟨1, by decide⟩ :: List.replicate (d1 - d0) (.nonterminal ⟨0, by decide⟩)
      | 3 => .nonterminal ⟨2, by decide⟩ :: List.replicate (d2 - d1) (.nonterminal ⟨0, by decide⟩)
      | 4 => .nonterminal ⟨3, by decide⟩ :: List.replicate (d3 - d2) (.nonterminal ⟨0, by decide⟩)
      | 5 => .nonterminal ⟨4, by decide⟩ :: List.replicate (N - d3) (.nonterminal ⟨0, by decide⟩)
      | _ => [.nonterminal ⟨5, by decide⟩, .nonterminal ⟨5, by decide⟩]
    rhs_ne_nil := fun i ↦ by
      have hi := i.isLt
      have hd0 : d0 ≠ 0 := by omega
      match h : i.val with
      | 0 => simp
      | 1 => simp [hd0]
      | 2 => simp
      | 3 => simp
      | 4 => simp
      | 5 => simp
      | n + 6 => simp
    acyclic := fun i j hj ↦ by
      have hi := i.isLt
      match h : i.val with
      | 0 => simp [h] at hj
      | 1 =>
        simp only [h, List.mem_replicate] at hj
        have : j = ⟨0, by decide⟩ := Symbol.nonterminal.inj hj.2
        subst this; dsimp only; omega
      | 2 =>
        simp only [h, List.mem_cons, List.mem_replicate, Symbol.nonterminal.injEq] at hj
        rcases hj with rfl | ⟨_, rfl⟩ <;> (dsimp only; omega)
      | 3 =>
        simp only [h, List.mem_cons, List.mem_replicate, Symbol.nonterminal.injEq] at hj
        rcases hj with rfl | ⟨_, rfl⟩ <;> (dsimp only; omega)
      | 4 =>
        simp only [h, List.mem_cons, List.mem_replicate, Symbol.nonterminal.injEq] at hj
        rcases hj with rfl | ⟨_, rfl⟩ <;> (dsimp only; omega)
      | 5 =>
        simp only [h, List.mem_cons, List.mem_replicate, Symbol.nonterminal.injEq] at hj
        rcases hj with rfl | ⟨_, rfl⟩ <;> (dsimp only; omega)
      | n + 6 =>
        simp only [h, List.mem_cons, List.not_mem_nil, or_false, or_self,
          Symbol.nonterminal.injEq] at hj
        subst hj; dsimp only; omega }

private theorem sum_map_replicate {β : Type*} (k : ℕ) (x : β) (g : β → ℕ) :
    ((List.replicate k x).map g).sum = k * g x := by
  rw [List.map_replicate, List.sum_replicate, smul_eq_mul]

/-- Every member of `spaceCounterexampleSLP` is a valid, reduced, non-unary, length-ordered SLP
with fixed `(n, m, |S|, |L|) = (2^33 + 4, 7, 2, 7)` and exact unique-lengths list `L`. -/
theorem spaceCounterexampleSLP_valid (f : Fin 4 → Fin (2 ^ 30)) :
    let G := spaceCounterexampleSLP f
    let M : ℕ := 2 ^ 30
    G.IsNoUselessRules ∧
    G.IsNoUnaryNonterminal ∧
    G.IsLengthOrdered ∧
    G.text.length = 8 * M + 4 ∧
    G.numRules = 7 ∧
    (G.rhs G.start).length = 2 ∧
    uniqueLengths G =
      [1, 2 + (f 0).val, 2 + M + (f 1).val, 2 + 2 * M + (f 2).val,
        2 + 3 * M + (f 3).val, 4 * M + 2, 8 * M + 4] := by
  intro G M
  set d0 : ℕ := 2 + (f 0).val
  set d1 : ℕ := 2 + M + (f 1).val
  set d2 : ℕ := 2 + 2 * M + (f 2).val
  set d3 : ℕ := 2 + 3 * M + (f 3).val
  set N : ℕ := 4 * M + 2
  have hf0 := (f 0).isLt
  have hf1 := (f 1).isLt
  have hf2 := (f 2).isLt
  have hf3 := (f 3).isLt
  have hnum : G.numRules = 7 := rfl
  let r0 : Fin G.numRules := ⟨0, by rw [hnum]; decide⟩
  let r1 : Fin G.numRules := ⟨1, by rw [hnum]; decide⟩
  let r2 : Fin G.numRules := ⟨2, by rw [hnum]; decide⟩
  let r3 : Fin G.numRules := ⟨3, by rw [hnum]; decide⟩
  let r4 : Fin G.numRules := ⟨4, by rw [hnum]; decide⟩
  let r5 : Fin G.numRules := ⟨5, by rw [hnum]; decide⟩
  let r6 : Fin G.numRules := ⟨6, by rw [hnum]; decide⟩
  have hlen0 : G.expLen r0 = 1 := by
    rw [G.expLen_eq_sum_rhs]; rfl
  have hlen1 : G.expLen r1 = d0 := by
    rw [G.expLen_eq_sum_rhs]
    have hr : G.rhs r1 = List.replicate d0 (.nonterminal r0) := rfl
    rw [hr, sum_map_replicate, SLP.symLen_nonterminal, hlen0, mul_one]
  have hlen2 : G.expLen r2 = d1 := by
    rw [G.expLen_eq_sum_rhs]
    have hr : G.rhs r2 = .nonterminal r1 :: List.replicate (d1 - d0) (.nonterminal r0) := rfl
    rw [hr, List.map_cons, List.sum_cons, sum_map_replicate, SLP.symLen_nonterminal,
      SLP.symLen_nonterminal, hlen1, hlen0, mul_one]
    omega
  have hlen3 : G.expLen r3 = d2 := by
    rw [G.expLen_eq_sum_rhs]
    have hr : G.rhs r3 = .nonterminal r2 :: List.replicate (d2 - d1) (.nonterminal r0) := rfl
    rw [hr, List.map_cons, List.sum_cons, sum_map_replicate, SLP.symLen_nonterminal,
      SLP.symLen_nonterminal, hlen2, hlen0, mul_one]
    omega
  have hlen4 : G.expLen r4 = d3 := by
    rw [G.expLen_eq_sum_rhs]
    have hr : G.rhs r4 = .nonterminal r3 :: List.replicate (d3 - d2) (.nonterminal r0) := rfl
    rw [hr, List.map_cons, List.sum_cons, sum_map_replicate, SLP.symLen_nonterminal,
      SLP.symLen_nonterminal, hlen3, hlen0, mul_one]
    omega
  have hlen5 : G.expLen r5 = N := by
    rw [G.expLen_eq_sum_rhs]
    have hr : G.rhs r5 = .nonterminal r4 :: List.replicate (N - d3) (.nonterminal r0) := rfl
    rw [hr, List.map_cons, List.sum_cons, sum_map_replicate, SLP.symLen_nonterminal,
      SLP.symLen_nonterminal, hlen4, hlen0, mul_one]
    omega
  have hlen6 : G.expLen r6 = 8 * M + 4 := by
    rw [G.expLen_eq_sum_rhs]
    have hr : G.rhs r6 = [.nonterminal r5, .nonterminal r5] := rfl
    rw [hr]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, SLP.symLen_nonterminal,
      hlen5, add_zero]
    omega
  have hexp_match : ∀ i : Fin G.numRules, G.expLen i = match i.val with
      | 0 => 1 | 1 => d0 | 2 => d1 | 3 => d2 | 4 => d3 | 5 => N | _ => 8 * M + 4 := by
    intro i
    have hi : i.val < 7 := by simpa [hnum] using i.isLt
    have hcases : i = r0 ∨ i = r1 ∨ i = r2 ∨ i = r3 ∨ i = r4 ∨ i = r5 ∨ i = r6 := by
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 :=
        by omega
      rcases this with h | h | h | h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hlen0
    · exact hlen1
    · exact hlen2
    · exact hlen3
    · exact hlen4
    · exact hlen5
    · exact hlen6
  have hstrict : StrictMono G.expLen := by
    intro a b hab
    rw [hexp_match a, hexp_match b]
    have ha : a.val < 7 := by simpa [hnum] using a.isLt
    have hb : b.val < 7 := by simpa [hnum] using b.isLt
    have hlt : a.val < b.val := hab
    have hca : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 :=
      by omega
    have hcb : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 :=
      by omega
    rcases hca with ha' | ha' | ha' | ha' | ha' | ha' | ha' <;>
      rcases hcb with hb' | hb' | hb' | hb' | hb' | hb' | hb' <;>
      simp only [ha', hb'] at hlt ⊢ <;> omega
  have hnoUseless : G.IsNoUselessRules := by
    rw [SLP.isNoUselessRules_iff]
    have h65 : G.DirectDep r6 r5 := by
      change Symbol.nonterminal r5 ∈ [Symbol.nonterminal r5, Symbol.nonterminal r5]
      exact List.mem_cons_self
    have h54 : G.DirectDep r5 r4 := by
      change Symbol.nonterminal r4 ∈
        Symbol.nonterminal r4 :: List.replicate (N - d3) (Symbol.nonterminal r0)
      exact List.mem_cons_self
    have h43 : G.DirectDep r4 r3 := by
      change Symbol.nonterminal r3 ∈
        Symbol.nonterminal r3 :: List.replicate (d3 - d2) (Symbol.nonterminal r0)
      exact List.mem_cons_self
    have h32 : G.DirectDep r3 r2 := by
      change Symbol.nonterminal r2 ∈
        Symbol.nonterminal r2 :: List.replicate (d2 - d1) (Symbol.nonterminal r0)
      exact List.mem_cons_self
    have h21 : G.DirectDep r2 r1 := by
      change Symbol.nonterminal r1 ∈
        Symbol.nonterminal r1 :: List.replicate (d1 - d0) (Symbol.nonterminal r0)
      exact List.mem_cons_self
    have h10 : G.DirectDep r1 r0 := by
      change Symbol.nonterminal r0 ∈ List.replicate d0 (Symbol.nonterminal r0)
      exact List.mem_replicate.mpr ⟨by omega, rfl⟩
    intro j
    have hj : j.val < 7 := by simpa [hnum] using j.isLt
    have hcases : j = r0 ∨ j = r1 ∨ j = r2 ∨ j = r3 ∨ j = r4 ∨ j = r5 ∨ j = r6 := by
      have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 :=
        by omega
      rcases this with h | h | h | h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))))
    have hr6 : G.Reachable G.start r6 := Relation.ReflTransGen.refl
    have hr5 := hr6.tail h65
    have hr4 := hr5.tail h54
    have hr3 := hr4.tail h43
    have hr2 := hr3.tail h32
    have hr1 := hr2.tail h21
    have hr0 := hr1.tail h10
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hnoUnary : G.IsNoUnaryNonterminal := by
    rw [SLP.isNoUnaryNonterminal_iff]
    intro i
    have hi : i.val < 7 := by simpa [hnum] using i.isLt
    have hcases : i = r0 ∨ i = r1 ∨ i = r2 ∨ i = r3 ∨ i = r4 ∨ i = r5 ∨ i = r6 := by
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 :=
        by omega
      rcases this with h | h | h | h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨(), rfl⟩
    · exact Or.inr (by simp [G, spaceCounterexampleSLP, r1])
    · exact Or.inr (by simp [G, spaceCounterexampleSLP, r2]; omega)
    · exact Or.inr (by simp [G, spaceCounterexampleSLP, r3]; omega)
    · exact Or.inr (by simp [G, spaceCounterexampleSLP, r4]; omega)
    · exact Or.inr (by simp [G, spaceCounterexampleSLP, r5]; omega)
    · exact Or.inr (by simp [G, spaceCounterexampleSLP, r6])
  have hord : G.IsLengthOrdered :=
    (G.isLengthOrdered_iff).mpr ⟨hstrict.monotone, rfl⟩
  have hbx_all : ∀ i : Fin G.numRules, ruleLengthBits G i = true := by
    intro i
    by_cases h0 : i.val = 0
    · have : i = ⟨0, G.numRules_pos⟩ := Fin.ext h0
      rw [this]; exact ruleLengthBits_zero G
    · rw [ruleLengthBits_of_ne_zero G h0, decide_eq_true_eq]
      exact hstrict (show (⟨i.val - 1, by omega⟩ : Fin G.numRules) < i from by
        change i.val - 1 < i.val; omega)
  have hpos_all : Cslib.BitString.positions (ruleLengthBits G) = [r0, r1, r2, r3, r4, r5, r6] := by
    have h1 : (Cslib.BitString.positions (ruleLengthBits G)).Pairwise (· < ·) :=
      Cslib.BitString.pairwise_positions _
    have h2 : ([r0, r1, r2, r3, r4, r5, r6] : List (Fin G.numRules)).Pairwise (· < ·) := by
      simp [r0, r1, r2, r3, r4, r5, r6]
    have hperm : (Cslib.BitString.positions (ruleLengthBits G)).Perm
        [r0, r1, r2, r3, r4, r5, r6] := by
      refine (List.perm_ext_iff_of_nodup (h1.imp fun {_ _} h ↦ ne_of_lt h)
        (h2.imp fun {_ _} h ↦ ne_of_lt h)).mpr fun i ↦ ?_
      rw [Cslib.BitString.mem_positions, hbx_all i]
      simp only [true_iff, List.mem_cons, List.not_mem_nil, or_false]
      have hi : i.val < 7 := by simpa [hnum] using i.isLt
      have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 :=
        by omega
      rcases this with h | h | h | h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))))
    exact hperm.eq_of_pairwise (fun _ _ _ _ hlt1 hlt2 ↦ absurd (lt_trans hlt1 hlt2) (lt_irrefl _))
      h1 h2
  have huniq : uniqueLengths G = [1, d0, d1, d2, d3, N, 8 * M + 4] := by
    rw [uniqueLengths_eq_map_positions, hpos_all]
    simp [hlen0, hlen1, hlen2, hlen3, hlen4, hlen5, hlen6]
  exact ⟨hnoUseless, hnoUnary, hord, hlen6, rfl, rfl, huniq⟩

/-- Information-theoretic disproof of the literal `main.tex:531` space bound
`|S|(2 + log(n/|S|)) + |L|(2 + log(m/|L|)) + |L| lg |L|`: no injective bitstring encoding of the
unique-length array `L` can fit within `paperClaimedMetaBits n m |S| |L|` on all valid, reduced,
non-unary, length-ordered SLPs. -/
theorem fras_space_literal_impossible :
    ¬ ∃ enc : List ℕ → List Bool,
      Function.Injective enc ∧
      ∀ f : Fin 4 → Fin (2 ^ 30),
        let G := spaceCounterexampleSLP f
        ((enc (uniqueLengths G)).length : ℝ) ≤
          paperClaimedMetaBits G.text.length G.numRules (G.rhs G.start).length
            (uniqueLengths G).length := by
  rintro ⟨enc, henc_inj, hbound⟩
  -- First upper-bound `paperClaimedMetaBits (8 * 2^30 + 4) 7 2 7 < 105`
  have hmeta_lt : paperClaimedMetaBits (8 * 2 ^ 30 + 4) 7 2 7 < (105 : ℝ) := by
    unfold paperClaimedMetaBits
    have hlog1 : Real.logb 2 (((8 * 2 ^ 30 + 4 : ℕ) : ℝ) / (2 : ℝ)) < (33 : ℝ) := by
      have hpow : Real.logb 2 ((2 : ℝ) ^ (33 : ℕ)) = (33 : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
        norm_num
      rw [← hpow]
      exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num)
    have hlog2 : Real.logb 2 ((7 : ℝ) / (7 : ℝ)) = 0 := by
      rw [div_self (by norm_num : (7 : ℝ) ≠ 0), Real.logb_one]
    have hlog3 : Real.logb 2 (7 : ℝ) < (3 : ℝ) := by
      have hpow : Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) = (3 : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
        norm_num
      rw [← hpow]
      exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num)
    push_cast at hlog1 ⊢
    linarith
  -- Every `f : Fin 4 → Fin (2^30)` maps injectively into `uniqueLengths (spaceCounterexampleSLP f)`
  have huniq_inj : Function.Injective (fun f : Fin 4 → Fin (2 ^ 30) ↦
      uniqueLengths (spaceCounterexampleSLP f)) := by
    intro f₁ f₂ heq
    dsimp only at heq
    have hv1 := (spaceCounterexampleSLP_valid f₁).2.2.2.2.2.2
    have hv2 := (spaceCounterexampleSLP_valid f₂).2.2.2.2.2.2
    rw [hv1, hv2] at heq
    simp only [List.cons.injEq, true_and, and_true] at heq
    funext idx
    fin_cases idx
    · exact Fin.ext (by change (f₁ 0).val = (f₂ 0).val; omega)
    · exact Fin.ext (by change (f₁ 1).val = (f₂ 1).val; omega)
    · exact Fin.ext (by change (f₁ 2).val = (f₂ 2).val; omega)
    · exact Fin.ext (by change (f₁ 3).val = (f₂ 3).val; omega)
  -- Every codeword has length ≤ 105, giving an injection into `Fin 106 × (Fin 105 → Bool)`
  have hlen_le : ∀ f : Fin 4 → Fin (2 ^ 30),
      (enc (uniqueLengths (spaceCounterexampleSLP f))).length ≤ 105 := by
    intro f
    have hv := spaceCounterexampleSLP_valid f
    have hb := hbound f
    dsimp only at hb
    have hLlen : (uniqueLengths (spaceCounterexampleSLP f)).length = 7 := by
      rw [hv.2.2.2.2.2.2]; rfl
    rw [hv.2.2.2.2.2.1, hLlen, hv.2.2.2.1, hv.2.2.2.2.1] at hb
    have hlt_r : ((enc (uniqueLengths (spaceCounterexampleSLP f))).length : ℝ) < (105 : ℝ) :=
      lt_of_le_of_lt hb hmeta_lt
    have hlt_n : (enc (uniqueLengths (spaceCounterexampleSLP f))).length < 105 := by
      exact_mod_cast hlt_r
    omega
  let φ : (Fin 4 → Fin (2 ^ 30)) → Fin 106 × (Fin 105 → Bool) := fun f ↦
    let bs := enc (uniqueLengths (spaceCounterexampleSLP f))
    (⟨bs.length, by dsimp only [bs]; have := hlen_le f; omega⟩, fun i ↦ bs.getD i.val false)
  have hφ_inj : Function.Injective φ := by
    intro f₁ f₂ heq
    have hlen_eq : (enc (uniqueLengths (spaceCounterexampleSLP f₁))).length =
        (enc (uniqueLengths (spaceCounterexampleSLP f₂))).length :=
      congrArg (fun x ↦ x.1.val) heq
    have hfun_eq : ∀ i : Fin 105,
        (enc (uniqueLengths (spaceCounterexampleSLP f₁))).getD i.val false =
        (enc (uniqueLengths (spaceCounterexampleSLP f₂))).getD i.val false :=
      fun i ↦ congrFun (congrArg Prod.snd heq) i
    have hbs_eq : enc (uniqueLengths (spaceCounterexampleSLP f₁)) =
        enc (uniqueLengths (spaceCounterexampleSLP f₂)) := by
      refine List.ext_getElem hlen_eq fun k hk1 hk2 ↦ ?_
      have hk105 : k < 105 := lt_of_lt_of_le hk1 (hlen_le f₁)
      have h := hfun_eq ⟨k, hk105⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
        List.getElem?_eq_getElem hk2] using h
    exact huniq_inj (henc_inj hbs_eq)
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ] at hcard
  norm_num at hcard

end Papers.arxiv_2407_08190
