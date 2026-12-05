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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2407_08190.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Algorithm 1: The Folklore Random Access Algorithm on CNF Grammars

This module formalizes Section 3.1 and Algorithm 1 (`main.tex:89-91, 410-432, 468-487`) of
Cleary, Winjum, Dood, and Inenaga (`arXiv:2407.08190`):

* The literal pseudocode of Algorithm 1 (`main.tex:421`) under the prose definition of `A`
  (`main.tex:471`), together with a formal proof that `leftLength ← A[X_i]` always descends left
  and fails on any position with `T[p] ≠ T[1]` (`folkloreLiteral_counterexample`).
* The repaired Folklore algorithm (`folkloreAccess`, using `leftLength ← A[X_l]`, matching
  `main.tex:471-472`) and the equivalent left-child-length-table variant
  (`folkloreAccessLeftTable`), with exact correctness (`folkloreAccess_eq`) and height step bound
  (`folkloreSteps_le_height`).
* Extremal CNF height families (`balancedDoublingCNF` of height `log₂ n + 1` and `caterpillarCNF`
  of height `n`, matching `main.tex:91`).
* Space accounting formulas (a) and (b) (`main.tex:478-486`).

## Main definitions

* `Papers.arxiv_2407_08190.folkloreLiteral`: literal Algorithm 1 with `leftLength ← A[X_i]`.
* `Papers.arxiv_2407_08190.folkloreTrace`, `folkloreAccess`, `folklorePath`, `folkloreSteps`:
  repaired Folklore random access, its derivation path, and visited-node count.
* `Papers.arxiv_2407_08190.dpLeftLengthsArray`, `folkloreAccessLeftTable`: left-child-length
  table variant under which line 421 holds verbatim.
* `Papers.arxiv_2407_08190.balancedDoublingCNF`, `caterpillarCNF`: extremal height CNF grammars.
* `Papers.arxiv_2407_08190.folkloreGrammarBits`, `folkloreLengthBits`: space formulas (a)–(b).

## Main results

* `Papers.arxiv_2407_08190.folkloreLiteral_always_left_of_le`, `folkloreLiteral_counterexample`:
  disproof of literal line 421 under the prose definition `A[i] = |expand i|`.
* `Papers.arxiv_2407_08190.folkloreAccess_eq`: exact correctness on all CNF grammars.
* `Papers.arxiv_2407_08190.folkloreSteps_le_height`, `folkloreSteps_balanced_log`:
  `O(h(G_CNF))` and balanced `O(log n)` query-time bounds (`main.tex:472`).
* `Papers.arxiv_2407_08190.cnf_size_add_terminalRules`: exact size relation `size(G) + σ = 2m`.
-/

public section

namespace Papers.arxiv_2407_08190

universe u

variable {α : Type u}

/-! ### Repaired Folklore Random Access (Algorithm 1, `main.tex:410-432, 471-472`) -/

/-- Recursive descent of Algorithm 1 starting from non-terminal `i` with 1-based offset `p`, using
`leftLength := A[X_l]` where `A = G.dpLengthsArray` stores each non-terminal's expansion length.
Returns `(outputChar, visitedNonterminals)`. -/
def folkloreTraceFrom (G : SLP α) (A : Array ℕ) (i : Fin G.numRules) (p : ℕ) :
    Option α × List (Fin G.numRules) :=
  match G.rhs i with
  | [.terminal c] => (some c, [i])
  | [.nonterminal l, .nonterminal r] =>
    if _ : l.val < i.val ∧ r.val < i.val then
      let leftLen := A.getD l.val 0
      let res :=
        if p ≤ leftLen then folkloreTraceFrom G A l p
        else folkloreTraceFrom G A r (p - leftLen)
      (res.1, i :: res.2)
    else (none, [i])
  | _ => (none, [i])
termination_by i.val

/-- Full trace `(character, path)` of Algorithm 1 on CNF grammar `G` at 1-based position `p`. -/
@[expose] def folkloreTrace (G : SLP α) (p : ℕ) : Option α × List (Fin G.numRules) :=
  folkloreTraceFrom G G.dpLengthsArray G.start p

/-- Character returned by Algorithm 1 on CNF grammar `G` at 1-based position `p`
(`main.tex:410-432, 471-472`). -/
@[expose] def folkloreAccess (G : SLP α) (p : ℕ) : Option α :=
  (folkloreTrace G p).1

/-- Sequence of non-terminals visited from `G.start` down to the leaf rule by Algorithm 1. -/
@[expose] def folklorePath (G : SLP α) (p : ℕ) : List (Fin G.numRules) :=
  (folkloreTrace G p).2

/-- `folklorePath G p` is the visited-node trace of `folkloreTraceFrom` from `G.start`. -/
theorem folklorePath_eq_trace_snd (G : SLP α) (p : ℕ) :
    folklorePath G p = (folkloreTraceFrom G G.dpLengthsArray G.start p).2 := by rfl

/-- Number of non-terminals visited (1 plus the number of `while`-loop iterations) by
Algorithm 1. -/
@[expose] def folkloreSteps (G : SLP α) (p : ℕ) : ℕ :=
  (folklorePath G p).length

private theorem folkloreTraceFrom_spec (G : SLP α) (hcnf : G.IsCNF)
    (A : Array ℕ) (hA : ∀ j : Fin G.numRules, A.getD j.val 0 = G.expLen j)
    (i : Fin G.numRules) (p : ℕ) :
    (∀ (hp1 : 1 ≤ p) (hplen : p ≤ G.expLen i),
      (folkloreTraceFrom G A i p).1 =
        some ((G.expand i)[p - 1]'(by change p - 1 < G.expLen i; omega))) ∧
    (folkloreTraceFrom G A i p).2.length ≤ G.heightOf i := by
  induction hn : i.val using Nat.strong_induction_on generalizing i p with
  | _ n ih =>
    subst hn
    rw [folkloreTraceFrom]
    rcases (G.isCNF_iff.mp hcnf) i with ⟨c, hc⟩ | ⟨l, r, hlr⟩
    · rw [hc]
      refine ⟨fun hp1 hplen ↦ ?_, ?_⟩
      · have hexp : G.expand i = [c] := by
          rw [G.expand_eq_flatMap, hc]; rfl
        have hlen1 : G.expLen i = 1 := by rw [SLP.expLen_eq_length_expand, hexp]; rfl
        have hp_eq : p = 1 := by omega
        subst hp_eq
        simp [hexp]
      · rw [G.heightOf_eq_one_of_terminal hc]
        simp
    · rw [hlr]
      have hl : l.val < i.val := G.acyclic i l (by rw [hlr]; simp)
      have hr : r.val < i.val := G.acyclic i r (by rw [hlr]; simp)
      simp only [hl, hr, and_self, ↓reduceDIte]
      have hleft : A.getD l.val 0 = G.expLen l := hA l
      have hexp : G.expand i = G.expand l ++ G.expand r := by
        rw [G.expand_eq_flatMap, hlr]
        simp
      have hlen : G.expLen i = G.expLen l + G.expLen r := by
        rw [SLP.expLen_eq_length_expand, hexp, List.length_append]
        rfl
      have hh : G.heightOf i = 1 + max (G.heightOf l) (G.heightOf r) :=
        G.heightOf_eq_of_binary hlr
      split_ifs with hple
      · obtain ⟨ih_acc, ih_len⟩ := ih l.val hl l p rfl
        refine ⟨fun hp1 hplen ↦ ?_, ?_⟩
        · have hp_le_l : p ≤ G.expLen l := hleft ▸ hple
          rw [ih_acc hp1 hp_le_l]
          congr 1
          have hlt_l : p - 1 < (G.expand l).length := by
            rw [← SLP.expLen_eq_length_expand]; omega
          simp only [hexp, List.getElem_append_left hlt_l]
        · simp only [List.length_cons]
          omega
      · obtain ⟨ih_acc, ih_len⟩ := ih r.val hr r (p - A.getD l.val 0) rfl
        refine ⟨fun hp1 hplen ↦ ?_, ?_⟩
        · have hp_gt_l : G.expLen l < p := by omega
          have hp'_ge : 1 ≤ p - A.getD l.val 0 := by omega
          have hp'_le : p - A.getD l.val 0 ≤ G.expLen r := by omega
          rw [ih_acc hp'_ge hp'_le]
          congr 1
          have hge_l : (G.expand l).length ≤ p - 1 := by
            rw [← SLP.expLen_eq_length_expand]; omega
          simp only [hexp, List.getElem_append_right hge_l]
          congr 1
          rw [hleft, SLP.expLen_eq_length_expand]
          omega
        · simp only [List.length_cons]
          omega

/-- `folkloreTraceFrom` at a single-terminal rule `X_i → c`. -/
theorem folkloreTraceFrom_terminal (G : SLP α) (A : Array ℕ) {i : Fin G.numRules} {c : α}
    (hc : G.rhs i = [.terminal c]) (p : ℕ) :
    folkloreTraceFrom G A i p = (some c, [i]) := by
  rw [folkloreTraceFrom, hc]

/-- `folkloreTraceFrom` at a binary non-terminal rule `X_i → X_l X_r`. -/
theorem folkloreTraceFrom_binary (G : SLP α) (A : Array ℕ) {i l r : Fin G.numRules}
    (hlr : G.rhs i = [.nonterminal l, .nonterminal r]) (p : ℕ) :
    folkloreTraceFrom G A i p =
      let leftLen := A.getD l.val 0
      let res :=
        if p ≤ leftLen then folkloreTraceFrom G A l p
        else folkloreTraceFrom G A r (p - leftLen)
      (res.1, i :: res.2) := by
  have hl : l.val < i.val := G.acyclic i l (by rw [hlr]; simp)
  have hr : r.val < i.val := G.acyclic i r (by rw [hlr]; simp)
  rw [folkloreTraceFrom, hlr]
  simp only [hl, hr, and_self, ↓reduceDIte]

/-- `G.dpLengthsArray.getD j.val 0 = G.expLen j` for every non-terminal `j`. -/
theorem dpLengthsArray_getD (G : SLP α) (j : Fin G.numRules) :
    G.dpLengthsArray.getD j.val 0 = G.expLen j := by
  have hj : j.val < G.dpLengthsArray.size := by rw [G.size_dpLengthsArray]; exact j.isLt
  simp only [Array.getD, hj, ↓reduceDIte]
  exact G.dpLengthsArray_getElem j

/-- Correctness of Algorithm 1 (`main.tex:410-432, 471-472`): for any CNF grammar `G` and any
1-based position `1 ≤ p ≤ |T|`, `folkloreAccess G p` returns `some T[p - 1]`. -/
theorem folkloreAccess_eq (G : SLP α) (hcnf : G.IsCNF) {p : ℕ}
    (hp1 : 1 ≤ p) (hpn : p ≤ G.text.length) :
    folkloreAccess G p = some (G.text[p - 1]'(by omega)) :=
  (folkloreTraceFrom_spec G hcnf G.dpLengthsArray (dpLengthsArray_getD G) G.start p).1 hp1 hpn

/-- Step-count bound for Algorithm 1 (`main.tex:90, 472`): `folkloreSteps G p ≤ G.height`, so
the algorithm runs in `O(h(G_CNF))` time. -/
theorem folkloreSteps_le_height (G : SLP α) (hcnf : G.IsCNF) (p : ℕ) :
    folkloreSteps G p ≤ G.height :=
  (folkloreTraceFrom_spec G hcnf G.dpLengthsArray (dpLengthsArray_getD G) G.start p).2

/-- Balanced CNF query-time corollary (`main.tex:472`): when `h(G_CNF) ≤ c * (⌊log₂ n⌋ + 1)`,
Algorithm 1 runs in `O(log n)` steps. -/
theorem folkloreSteps_balanced_log (G : SLP α) (hcnf : G.IsCNF) {c : ℕ}
    (hbal : G.height ≤ c * (Nat.log 2 G.text.length + 1)) (p : ℕ) :
    folkloreSteps G p ≤ c * (Nat.log 2 G.text.length + 1) :=
  le_trans (folkloreSteps_le_height G hcnf p) hbal

/-- Worst-case step bound for Algorithm 1 on any CNF grammar: `folkloreSteps G p ≤ |G.text|`. -/
theorem folkloreSteps_le_text_length (G : SLP α) (hcnf : G.IsCNF) (p : ℕ) :
    folkloreSteps G p ≤ G.text.length :=
  le_trans (folkloreSteps_le_height G hcnf p) (G.height_le_text_length_of_isCNF hcnf)

/-! ### Left-Child-Length Table Variant (`A_left[X_i] = |X_l|`) -/

/-- Left-child length table `A_left` storing `|expand l|` for binary rules `X_i → X_l X_r` and
`1` for terminal rules; under this alternative table definition, Algorithm 1 line 421
(`leftLength ← A[X_i]`) holds verbatim. -/
def dpLeftLengthsArray (G : SLP α) : Array ℕ :=
  let A := G.dpLengthsArray
  Array.ofFn fun i : Fin G.numRules ↦
    match G.rhs i with
    | [.nonterminal l, _] => A.getD l.val 0
    | _ => 1

/-- Algorithm 1 reading `leftLength ← A_left[X_i]` directly from `dpLeftLengthsArray`. -/
def folkloreAccessLeftTableFrom (G : SLP α) (AL : Array ℕ) (i : Fin G.numRules) (p : ℕ) :
    Option α :=
  match G.rhs i with
  | [.terminal c] => some c
  | [.nonterminal l, .nonterminal r] =>
    if _ : l.val < i.val ∧ r.val < i.val then
      let leftLen := AL.getD i.val 0
      if p ≤ leftLen then folkloreAccessLeftTableFrom G AL l p
      else folkloreAccessLeftTableFrom G AL r (p - leftLen)
    else none
  | _ => none
termination_by i.val

/-- Left-child-table variant of Algorithm 1 (`leftLength ← A_left[X_i]`). -/
@[expose] def folkloreAccessLeftTable (G : SLP α) (p : ℕ) : Option α :=
  folkloreAccessLeftTableFrom G (dpLeftLengthsArray G) G.start p

/-- Under `dpLeftLengthsArray`, line 421 (`leftLength ← A_left[X_i]`) computes the exact same
output as `folkloreAccess`. -/
theorem folkloreAccessLeftTable_eq (G : SLP α) (hcnf : G.IsCNF) (p : ℕ) :
    folkloreAccessLeftTable G p = folkloreAccess G p := by
  have haux : ∀ (i : Fin G.numRules) (q : ℕ),
      folkloreAccessLeftTableFrom G (dpLeftLengthsArray G) i q =
        (folkloreTraceFrom G G.dpLengthsArray i q).1 := by
    intro i
    induction hn : i.val using Nat.strong_induction_on generalizing i with
    | _ n ih =>
      subst hn
      intro q
      rw [folkloreAccessLeftTableFrom, folkloreTraceFrom]
      rcases (G.isCNF_iff.mp hcnf) i with ⟨c, hc⟩ | ⟨l, r, hlr⟩
      · rw [hc]
      · rw [hlr]
        have hl : l.val < i.val := G.acyclic i l (by rw [hlr]; simp)
        have hr : r.val < i.val := G.acyclic i r (by rw [hlr]; simp)
        simp only [hl, hr, and_self, ↓reduceDIte]
        have hAL : (dpLeftLengthsArray G).getD i.val 0 = G.dpLengthsArray.getD l.val 0 := by
          simp [dpLeftLengthsArray, Array.getD, i.isLt, hlr]
        rw [hAL]
        split_ifs
        · exact ih l.val hl l rfl q
        · exact ih r.val hr r rfl (q - G.dpLengthsArray.getD l.val 0)
  exact haux G.start p

/-! ### Formalization Note 1: Literal Algorithm 1 (`main.tex:421` vs `main.tex:471`) -/

/-- Literal Algorithm 1 (`main.tex:410-432`) reading `leftLength ← A[X_i]` (line 421) from the
non-terminal expansion-length array `A[i] = |expand i|` defined in `main.tex:471`. -/
def folkloreLiteralFrom (G : SLP α) (A : Array ℕ) (i : Fin G.numRules) (p : ℕ) : Option α :=
  match G.rhs i with
  | [.terminal c] => some c
  | [.nonterminal l, .nonterminal r] =>
    if _ : l.val < i.val ∧ r.val < i.val then
      let leftLen := A.getD i.val 0
      if p ≤ leftLen then folkloreLiteralFrom G A l p
      else folkloreLiteralFrom G A r (p - leftLen)
    else none
  | _ => none
termination_by i.val

/-- Literal Algorithm 1 starting at `G.start` with `A = G.dpLengthsArray`. -/
@[expose] def folkloreLiteral (G : SLP α) (p : ℕ) : Option α :=
  folkloreLiteralFrom G G.dpLengthsArray G.start p

/-- Under `A[i] = |expand i|` (`main.tex:471`), literal line 421 (`leftLength ← A[X_i]`) satisfies
`p ≤ A[X_i]` whenever `p ≤ |expand i|`, forcing a left descent regardless of `|expand l|`. -/
theorem folkloreLiteral_always_left_of_le (G : SLP α) (hcnf : G.IsCNF)
    (i : Fin G.numRules) {p : ℕ} (hp : p ≤ G.expLen i) :
    match G.rhs i with
    | [.terminal c] => folkloreLiteralFrom G G.dpLengthsArray i p = some c
    | [.nonterminal l, .nonterminal _] =>
      folkloreLiteralFrom G G.dpLengthsArray i p = folkloreLiteralFrom G G.dpLengthsArray l p
    | _ => True := by
  rcases (G.isCNF_iff.mp hcnf) i with ⟨c, hc⟩ | ⟨l, r, hlr⟩
  · rw [hc]
    rw [folkloreLiteralFrom, hc]
  · have hl : l.val < i.val := G.acyclic i l (by rw [hlr]; simp)
    have hr : r.val < i.val := G.acyclic i r (by rw [hlr]; simp)
    rw [hlr]
    rw [folkloreLiteralFrom, hlr]
    simp only [hl, hr, and_self, ↓reduceDIte, dpLengthsArray_getD G i, hp, ↓reduceIte]

/-- Concrete minimal CNF grammar deriving `"ab"` (`X_0 → 'a'`, `X_1 → 'b'`, `X_2 → X_0 X_1`). -/
@[expose] def abCNF : SLP Char where
  numRules := 3
  start := ⟨2, by omega⟩
  rhs i :=
    if i.val = 0 then [.terminal 'a']
    else if i.val = 1 then [.terminal 'b']
    else [.nonterminal ⟨0, by omega⟩, .nonterminal ⟨1, by omega⟩]
  rhs_ne_nil i := by
    split_ifs <;> simp
  acyclic i j hmem := by
    split_ifs at hmem with h0 h1
    · simp at hmem
    · simp at hmem
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Symbol.nonterminal.injEq] at hmem
      have hi := i.isLt
      rcases hmem with rfl | rfl <;> (dsimp only; omega)

/-- `abCNF` satisfies all standing and local hypotheses of Algorithm 1: it is a valid CNF grammar
with no useless rules deriving `"ab"`. -/
theorem abCNF_valid :
    abCNF.IsCNF ∧ abCNF.IsNoUselessRules ∧ abCNF.text = ['a', 'b'] := by
  have hnum : abCNF.numRules = 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [SLP.isCNF_iff]
    intro i
    by_cases h0 : i.val = 0
    · exact Or.inl ⟨'a', by simp [abCNF, h0]⟩
    · by_cases h1 : i.val = 1
      · exact Or.inl ⟨'b', by simp [abCNF, h1]⟩
      · exact Or.inr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [abCNF, h0, h1]⟩
  · rw [SLP.isNoUselessRules_iff]
    intro j
    have hj : j.val < 3 := hnum ▸ j.isLt
    let i0 : Fin abCNF.numRules := ⟨0, by rw [hnum]; omega⟩
    let i1 : Fin abCNF.numRules := ⟨1, by rw [hnum]; omega⟩
    by_cases h0 : j.val = 0
    · have heq : j = i0 := Fin.ext h0
      rw [heq]
      exact Relation.ReflTransGen.single (by
        change Symbol.nonterminal i0 ∈ [Symbol.nonterminal i0, Symbol.nonterminal i1]
        exact List.mem_cons_self)
    · by_cases h1 : j.val = 1
      · have heq : j = i1 := Fin.ext h1
        rw [heq]
        exact Relation.ReflTransGen.single (by
          change Symbol.nonterminal i1 ∈ [Symbol.nonterminal i0, Symbol.nonterminal i1]
          exact List.mem_cons_of_mem _ List.mem_cons_self)
      · have heq : j = abCNF.start := Fin.ext (by change j.val = 2; omega)
        rw [heq]
        exact Relation.ReflTransGen.refl
  · have h0 : abCNF.expand ⟨0, by rw [hnum]; omega⟩ = ['a'] := by
      rw [abCNF.expand_eq_flatMap]; rfl
    have h1 : abCNF.expand ⟨1, by rw [hnum]; omega⟩ = ['b'] := by
      rw [abCNF.expand_eq_flatMap]; rfl
    rw [SLP.text_eq_expand_start, abCNF.expand_eq_flatMap]
    have hrs : abCNF.rhs abCNF.start =
        [.nonterminal ⟨0, by rw [hnum]; omega⟩, .nonterminal ⟨1, by rw [hnum]; omega⟩] := rfl
    rw [hrs]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, SLP.expandSym_nonterminal,
      h0, h1]
    rfl

/-- Counterexample to literal Algorithm 1 line 421 (`leftLength ← A[X_i]`) under `main.tex:471`
(`A[i] = |expand i|`): on the valid reduced CNF grammar `abCNF` deriving `"ab"`, querying `p = 2`
returns `'a'` instead of `T[2] = 'b'`. -/
theorem folkloreLiteral_counterexample :
    folkloreLiteral abCNF 2 = some 'a' ∧
    folkloreLiteral abCNF 2 ≠ some (abCNF.text[1]'(by rw [abCNF_valid.2.2]; decide)) := by
  have hnum : abCNF.numRules = 3 := rfl
  have htext : abCNF.text = ['a', 'b'] := abCNF_valid.2.2
  have hcnf : abCNF.IsCNF := abCNF_valid.1
  have h2 : abCNF.expLen abCNF.start = 2 := by
    rw [SLP.expLen_eq_length_expand, ← SLP.text_eq_expand_start, htext]; rfl
  have hstep1 := folkloreLiteral_always_left_of_le abCNF hcnf abCNF.start (p := 2) (by omega)
  have hr2 : abCNF.rhs abCNF.start =
      [.nonterminal ⟨0, by rw [hnum]; omega⟩, .nonterminal ⟨1, by rw [hnum]; omega⟩] := rfl
  rw [hr2] at hstep1
  have hstep2 : folkloreLiteralFrom abCNF abCNF.dpLengthsArray ⟨0, by rw [hnum]; omega⟩ 2 =
      some 'a' := by
    rw [folkloreLiteralFrom]; rfl
  have hlit : folkloreLiteral abCNF 2 = some 'a' := by
    change folkloreLiteralFrom abCNF abCNF.dpLengthsArray abCNF.start 2 = some 'a'
    rw [hstep1, hstep2]
  refine ⟨hlit, ?_⟩
  rw [hlit]
  have hb : abCNF.text[1]'(by rw [htext]; decide) = 'b' := by
    simp [htext]
  rw [hb]
  decide

/-! ### Extremal CNF Height Families (`main.tex:91`) -/

/-- Balanced doubling CNF grammar of `k + 1` rules deriving `List.replicate (2 ^ k) c` with height
`k + 1 = log₂ n + 1 = Θ(log n)` (`main.tex:91`). -/
@[expose] def balancedDoublingCNF (c : α) (k : ℕ) : SLP α where
  numRules := k + 1
  start := ⟨k, Nat.lt_succ_self k⟩
  rhs i :=
    if h : i.val = 0 then [.terminal c]
    else [.nonterminal ⟨i.val - 1, by omega⟩, .nonterminal ⟨i.val - 1, by omega⟩]
  rhs_ne_nil i := by
    split_ifs <;> simp
  acyclic i j hj := by
    split_ifs at hj with h
    · simp at hj
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Symbol.nonterminal.injEq] at hj
      rcases hj with rfl | rfl <;> (dsimp only; omega)

/-- Properties of `balancedDoublingCNF c k`: CNF, no useless rules, text length `2 ^ k`, and
exact height `k + 1 = Nat.log 2 |T| + 1`. -/
theorem balancedDoublingCNF_spec (c : α) (k : ℕ) :
    (balancedDoublingCNF c k).IsCNF ∧
    (balancedDoublingCNF c k).IsNoUselessRules ∧
    (balancedDoublingCNF c k).text.length = 2 ^ k ∧
    (balancedDoublingCNF c k).height = Nat.log 2 (balancedDoublingCNF c k).text.length + 1 := by
  have hnum : (balancedDoublingCNF c k).numRules = k + 1 := rfl
  have hcnf : (balancedDoublingCNF c k).IsCNF := by
    rw [SLP.isCNF_iff]
    intro i
    by_cases h : i.val = 0
    · exact Or.inl ⟨c, by simp [balancedDoublingCNF, h]⟩
    · refine Or.inr ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
        ⟨i.val - 1, by have := i.isLt; omega⟩, ?_⟩
      simp [balancedDoublingCNF, h]
  have hnu : (balancedDoublingCNF c k).IsNoUselessRules := by
    rw [SLP.isNoUselessRules_iff]
    have hreach : ∀ d (hd : d ≤ k),
        (balancedDoublingCNF c k).Reachable (balancedDoublingCNF c k).start
          ⟨k - d, by rw [hnum]; omega⟩ := by
      intro d
      induction d with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hne : k - d ≠ 0 := by omega
        have hstep : (balancedDoublingCNF c k).DirectDep
            ⟨k - d, by rw [hnum]; omega⟩ ⟨k - (d + 1), by rw [hnum]; omega⟩ := by
          rw [SLP.directDep_iff]
          have hr : (balancedDoublingCNF c k).rhs ⟨k - d, by rw [hnum]; omega⟩ =
              [.nonterminal ⟨k - d - 1, by rw [hnum]; omega⟩,
               .nonterminal ⟨k - d - 1, by rw [hnum]; omega⟩] := by
            simp [balancedDoublingCNF, hne]
          rw [hr]
          have hsub : (⟨k - (d + 1), by rw [hnum]; omega⟩ :
              Fin (balancedDoublingCNF c k).numRules) =
              ⟨k - d - 1, by rw [hnum]; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hsub]
          exact List.mem_cons_self
        exact hprev.tail hstep
    intro j
    have hj : j.val < k + 1 := by simpa [hnum] using j.isLt
    have h := hreach (k - j.val) (by omega)
    have heq : (⟨k - (k - j.val), by have := j.isLt; omega⟩ :
        Fin (balancedDoublingCNF c k).numRules) = j := Fin.ext (by dsimp only; omega)
    rwa [heq] at h
  have hexp_len : ∀ (i : ℕ) (hi : i < k + 1),
      (balancedDoublingCNF c k).expLen ⟨i, by rw [hnum]; exact hi⟩ = 2 ^ i := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [SLP.expLen_eq_sum_rhs]
      have hr : (balancedDoublingCNF c k).rhs ⟨0, by rw [hnum]; exact hi⟩ = [.terminal c] := by
        simp [balancedDoublingCNF]
      rw [hr]
      simp
    | succ i ih =>
      intro hi
      rw [SLP.expLen_eq_sum_rhs]
      have hr : (balancedDoublingCNF c k).rhs ⟨i + 1, by rw [hnum]; exact hi⟩ =
          [.nonterminal ⟨i, by rw [hnum]; omega⟩, .nonterminal ⟨i, by rw [hnum]; omega⟩] := by
        simp [balancedDoublingCNF]
      rw [hr]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, SLP.symLen_nonterminal,
        add_zero]
      rw [ih (by omega), Nat.pow_succ, Nat.mul_two]
  have hh_of : ∀ (i : ℕ) (hi : i < k + 1),
      (balancedDoublingCNF c k).heightOf ⟨i, by rw [hnum]; exact hi⟩ = i + 1 := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact (balancedDoublingCNF c k).heightOf_eq_one_of_terminal (c := c)
        (by simp [balancedDoublingCNF])
    | succ i ih =>
      intro hi
      have hr : (balancedDoublingCNF c k).rhs ⟨i + 1, by rw [hnum]; exact hi⟩ =
          [.nonterminal ⟨i, by rw [hnum]; omega⟩, .nonterminal ⟨i, by rw [hnum]; omega⟩] := by
        simp [balancedDoublingCNF]
      rw [(balancedDoublingCNF c k).heightOf_eq_of_binary hr, ih (by omega), max_self]
      omega
  have hlen : (balancedDoublingCNF c k).text.length = 2 ^ k := hexp_len k (Nat.lt_succ_self k)
  have hh : (balancedDoublingCNF c k).height =
      Nat.log 2 (balancedDoublingCNF c k).text.length + 1 := by
    rw [hlen, Nat.log_pow (by decide : 1 < 2)]
    exact hh_of k (Nat.lt_succ_self k)
  exact ⟨hcnf, hnu, hlen, hh⟩

/-- Right-deep caterpillar CNF grammar of `n` rules deriving `List.replicate n c` with worst-case
height `n = Θ(n)` (`main.tex:91`). -/
@[expose] def caterpillarCNF (c : α) (n : ℕ) (hn : 1 ≤ n) : SLP α where
  numRules := n
  start := ⟨n - 1, by omega⟩
  rhs i :=
    if h : i.val = 0 then [.terminal c]
    else [.nonterminal ⟨0, by omega⟩, .nonterminal ⟨i.val - 1, by omega⟩]
  rhs_ne_nil i := by
    split_ifs <;> simp
  acyclic i j hj := by
    split_ifs at hj with h
    · simp at hj
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Symbol.nonterminal.injEq] at hj
      rcases hj with rfl | rfl <;> (dsimp only; omega)

/-- Properties of `caterpillarCNF c n hn`: CNF, no useless rules, text length `n`, and worst-case
height `n`. -/
theorem caterpillarCNF_spec (c : α) (n : ℕ) (hn : 1 ≤ n) :
    (caterpillarCNF c n hn).IsCNF ∧
    (caterpillarCNF c n hn).IsNoUselessRules ∧
    (caterpillarCNF c n hn).text.length = n ∧
    (caterpillarCNF c n hn).height = n := by
  have hnum : (caterpillarCNF c n hn).numRules = n := rfl
  have hcnf : (caterpillarCNF c n hn).IsCNF := by
    rw [SLP.isCNF_iff]
    intro i
    by_cases h : i.val = 0
    · exact Or.inl ⟨c, by simp [caterpillarCNF, h]⟩
    · refine Or.inr ⟨⟨0, by have := i.isLt; omega⟩, ⟨i.val - 1, by have := i.isLt; omega⟩, ?_⟩
      simp [caterpillarCNF, h]
  have hnu : (caterpillarCNF c n hn).IsNoUselessRules := by
    rw [SLP.isNoUselessRules_iff]
    have hreach : ∀ d (hd : d ≤ n - 1),
        (caterpillarCNF c n hn).Reachable (caterpillarCNF c n hn).start
          ⟨n - 1 - d, by rw [hnum]; omega⟩ := by
      intro d
      induction d with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hne : n - 1 - d ≠ 0 := by omega
        have hstep : (caterpillarCNF c n hn).DirectDep
            ⟨n - 1 - d, by rw [hnum]; omega⟩ ⟨n - 1 - (d + 1), by rw [hnum]; omega⟩ := by
          rw [SLP.directDep_iff]
          have hr : (caterpillarCNF c n hn).rhs ⟨n - 1 - d, by rw [hnum]; omega⟩ =
              [.nonterminal ⟨0, by rw [hnum]; omega⟩,
               .nonterminal ⟨n - 1 - d - 1, by rw [hnum]; omega⟩] := by
            simp [caterpillarCNF, hne]
          rw [hr]
          have hsub : (⟨n - 1 - (d + 1), by rw [hnum]; omega⟩ :
              Fin (caterpillarCNF c n hn).numRules) =
              ⟨n - 1 - d - 1, by rw [hnum]; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hsub]
          simp
        exact hprev.tail hstep
    intro j
    have hj : j.val < n := by simpa [hnum] using j.isLt
    have h := hreach (n - 1 - j.val) (by omega)
    have heq : (⟨n - 1 - (n - 1 - j.val), by have := j.isLt; omega⟩ :
        Fin (caterpillarCNF c n hn).numRules) = j := Fin.ext (by dsimp only; omega)
    rwa [heq] at h
  have hexp_len : ∀ (i : ℕ) (hi : i < n),
      (caterpillarCNF c n hn).expLen ⟨i, by rw [hnum]; exact hi⟩ = i + 1 := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [SLP.expLen_eq_sum_rhs]
      have hr : (caterpillarCNF c n hn).rhs ⟨0, by rw [hnum]; exact hi⟩ = [.terminal c] := by
        simp [caterpillarCNF]
      rw [hr]
      simp
    | succ i ih =>
      intro hi
      rw [SLP.expLen_eq_sum_rhs]
      have hr : (caterpillarCNF c n hn).rhs ⟨i + 1, by rw [hnum]; exact hi⟩ =
          [.nonterminal ⟨0, by rw [hnum]; omega⟩, .nonterminal ⟨i, by rw [hnum]; omega⟩] := by
        simp [caterpillarCNF]
      rw [hr]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, SLP.symLen_nonterminal,
        add_zero]
      have h0 : (caterpillarCNF c n hn).expLen ⟨0, by rw [hnum]; omega⟩ = 1 := by
        rw [SLP.expLen_eq_sum_rhs]
        have hr0 : (caterpillarCNF c n hn).rhs ⟨0, by rw [hnum]; omega⟩ = [.terminal c] := by
          simp [caterpillarCNF]
        rw [hr0]; simp
      rw [h0, ih (by omega)]
      omega
  have hh_of : ∀ (i : ℕ) (hi : i < n),
      (caterpillarCNF c n hn).heightOf ⟨i, by rw [hnum]; exact hi⟩ = i + 1 := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact (caterpillarCNF c n hn).heightOf_eq_one_of_terminal (c := c)
        (by simp [caterpillarCNF])
    | succ i ih =>
      intro hi
      have hr : (caterpillarCNF c n hn).rhs ⟨i + 1, by rw [hnum]; exact hi⟩ =
          [.nonterminal ⟨0, by rw [hnum]; omega⟩, .nonterminal ⟨i, by rw [hnum]; omega⟩] := by
        simp [caterpillarCNF]
      have h0 : (caterpillarCNF c n hn).heightOf ⟨0, by rw [hnum]; omega⟩ = 1 :=
        (caterpillarCNF c n hn).heightOf_eq_one_of_terminal (c := c) (by simp [caterpillarCNF])
      rw [(caterpillarCNF c n hn).heightOf_eq_of_binary hr, h0, ih (by omega)]
      omega
  have hlen : (caterpillarCNF c n hn).text.length = n := by
    have := hexp_len (n - 1) (by omega)
    have heq : n - 1 + 1 = n := by omega
    rwa [heq] at this
  have hh : (caterpillarCNF c n hn).height = n := by
    have := hh_of (n - 1) (by omega)
    have heq : n - 1 + 1 = n := by omega
    rwa [heq] at this
  exact ⟨hcnf, hnu, hlen, hh⟩

/-! ### Folklore Space Formulas (a)–(b) (`main.tex:478-486`) -/

/-- Space formula (a) (`main.tex:480`): fixed-width pair array representation of a CNF grammar with
`m` non-terminals and alphabet size `σ` uses `2 * m * ⌈log₂(m + σ)⌉` bits. -/
@[expose] def folkloreGrammarBits (m σ : ℕ) : ℕ :=
  2 * m * Nat.clog 2 (m + σ)

/-- Explicit formula for `folkloreGrammarBits`. -/
theorem folkloreGrammarBits_eq_mul_clog (m σ : ℕ) :
    folkloreGrammarBits m σ = 2 * m * Nat.clog 2 (m + σ) := rfl

/-- Space formula (b) (`main.tex:482`): fixed-width rule string-length array `A` for `m`
non-terminals over a text of length `n` uses `m * ⌈log₂(n + 1)⌉` bits. -/
@[expose] def folkloreLengthBits (m n : ℕ) : ℕ :=
  m * Nat.clog 2 (n + 1)

/-- For any CNF grammar `G`, the number of single-terminal rules `σ_rules` satisfies
`G.size + σ_rules = 2 * G.numRules`, and hence `G.size ≤ 2 * G.numRules`
(`main.tex:480, 485, 511`). -/
theorem cnf_size_add_terminalRules (G : SLP α) (hcnf : G.IsCNF) :
    G.size + (Finset.univ.filter fun i : Fin G.numRules ↦ (G.rhs i).length = 1).card =
      2 * G.numRules := by
  have hlen : ∀ i : Fin G.numRules,
      (G.rhs i).length + (if (G.rhs i).length = 1 then 1 else 0) = 2 := by
    intro i
    rcases (G.isCNF_iff.mp hcnf) i with ⟨c, hc⟩ | ⟨l, r, hlr⟩
    · simp [hc]
    · simp [hlr]
  calc
    G.size + (Finset.univ.filter fun i : Fin G.numRules ↦ (G.rhs i).length = 1).card
        = ∑ i : Fin G.numRules, (G.rhs i).length +
          ∑ i : Fin G.numRules, (if (G.rhs i).length = 1 then 1 else 0) := by
          rw [SLP.size_eq_sum_rhs_length, Finset.card_filter]
    _ = ∑ i : Fin G.numRules, ((G.rhs i).length + (if (G.rhs i).length = 1 then 1 else 0)) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ _i : Fin G.numRules, 2 := Finset.sum_congr rfl fun i _ ↦ hlen i
    _ = 2 * G.numRules := by simp [Nat.mul_comm]

/-- For any CNF grammar `G`, `G.size ≤ 2 * G.numRules`. -/
theorem cnf_size_le_two_mul_numRules (G : SLP α) (hcnf : G.IsCNF) :
    G.size ≤ 2 * G.numRules := by
  have h := cnf_size_add_terminalRules G hcnf
  omega

end Papers.arxiv_2407_08190
