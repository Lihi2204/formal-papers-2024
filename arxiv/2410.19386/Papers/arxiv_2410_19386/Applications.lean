module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Peter Rossmanith, Stefan
   Schwoon, "A Uniform Framework for Problems on Context-Free Grammars", arXiv:2410.19386,
   https://arxiv.org/abs/2410.19386. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19386.Defs
public import Papers.arxiv_2410_19386.Saturation
public import Papers.arxiv_2410_19386.WorklistAlgorithm

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Applications of the `pre*` Framework (`arXiv:2410.19386`, Section 5)

Formalization of the Section 5 applications (`s:app`, `main.tex:514-592`, `606-615`) of Javier
Esparza, Peter Rossmanith, and Stefan Schwoon, "A Uniform Framework for Problems on
Context-Free Grammars" (`arXiv:2410.19386`):

1. **Membership** (`main.tex:521-528`): `(n + 1)`-state automaton `wordNFA` for `{w}`,
   characterization `w ∈ L(G) ↔ S ∈ pre*({w})`, `O(p (n + 1)³)` time and `O(p (n + 1)²)`
   space.
2. **Unambiguous grammars** (`main.tex:529-546`): unique binary decomposition lemma for
   unambiguous grammars without unreachable variables, subword invariant on `wordNFA`,
   and quadratic `O(p (n + 1)²)` time bound for `runPrestarWorklist`.
3. **Parsing** (`main.tex:548-558`): derivation and parse-tree extraction from transition
   annotations on `wordNFA`.
4. **Identifying useless variables** (`main.tex:559-581`): 1-state automaton for `T*`
   (all productive variables in `O(p)` time), 2-state automaton for `T* A T*` (reachability
   in `O(p)` time per variable), `IsUseful ↔ IsProductive ∧ IsReachable`, and useless-symbol
   elimination `trimUseless`.
5. **Emptiness and containment** (`main.tex:582-592`): `L(G) = ∅ ↔ S ∉ pre*(T*)` and
   `L(G) ⊆ L ↔ S ∉ pre*(T* \ L)`.
6. **Nullable variables** (`main.tex:606-614`): 1-state automaton for `{ε}` computing all
   nullable variables simultaneously in `O(p)` time and space.

Finiteness (`main.tex:593-605`, Hopcroft–Ullman Theorem 6.6) and concrete joint non-vacuity
witnesses are formalized in `Papers.arxiv_2410_19386.Finiteness`.

## Main definitions

* `Papers.arxiv_2410_19386.wordNFA`: `(w.length + 1)`-state NFA accepting `{w}`.
* `Papers.arxiv_2410_19386.terminalStarNFA`: 1-state NFA accepting `T*`.
* `Papers.arxiv_2410_19386.reachableLang`, `Papers.arxiv_2410_19386.reachableNFA`:
  `T* A T*` and its 2-state NFA.
* `Papers.arxiv_2410_19386.trimUseless`: grammar with useless variables removed.
* `Papers.arxiv_2410_19386.epsNFA`: 1-state NFA accepting `{ε}`.

## Main results

* `Papers.arxiv_2410_19386.mem_language_iff_mem_prestar_word`: membership via `pre*({w})`.
* `Papers.arxiv_2410_19386.unambiguous_binary_decomposition`: unique split lemma for
  unambiguous grammars without unreachable variables (`main.tex:531-535`).
* `Papers.arxiv_2410_19386.unambiguous_wordNFA_time_quadratic`: `O(p (n + 1)²)` time
  bound for unambiguous grammars (`main.tex:529-546`).
* `Papers.arxiv_2410_19386.parse_word_from_worklist`: derivation and parse-tree
  extraction for `w ∈ L(G)` (`main.tex:548-558`).
* `Papers.arxiv_2410_19386.isUseful_iff_productive_and_reachable`,
  `Papers.arxiv_2410_19386.isProductive_iff_mem_prestar`,
  `Papers.arxiv_2410_19386.isReachable_iff_mem_prestar`,
  `Papers.arxiv_2410_19386.trimUseless_language_eq`.
* `Papers.arxiv_2410_19386.language_eq_zero_iff_not_mem_prestar`,
  `Papers.arxiv_2410_19386.language_subset_iff_not_mem_prestar_compl`.
* `Papers.arxiv_2410_19386.isNullable_iff_mem_prestar_one` (`main.tex:606-614`).
-/

public section

namespace Papers.arxiv_2410_19386

open Set

section Membership

variable {T : Type*}

/-- The `(w.length + 1)`-state automaton accepting `{w}` (Section 5, `main.tex:524-525`,
`535-537`), with transitions `(q_{i-1}, w_i, q_i)` for `1 ≤ i ≤ n`. -/
def wordNFA (g : ContextFreeGrammar T) (w : List T) :
    NFA (Symbol T g.NT) (Fin (w.length + 1)) where
  step q a := { q' | ∃ h : q.val < w.length, a = .terminal w[q.val] ∧ q'.val = q.val + 1 }
  start := {0}
  accept := {Fin.last w.length}

/-- Transition characterization for `wordNFA`. -/
theorem mem_wordNFA_step_iff (g : ContextFreeGrammar T) (w : List T)
    (q q' : Fin (w.length + 1)) (a : Symbol T g.NT) :
    q' ∈ (wordNFA g w).step q a ↔
      ∃ h : q.val < w.length, a = .terminal w[q.val] ∧ q'.val = q.val + 1 := by
  rfl

/-- Start state set of `wordNFA`. -/
theorem wordNFA_start (g : ContextFreeGrammar T) (w : List T) :
    (wordNFA g w).start = {0} := by
  rfl

/-- Accepting state set of `wordNFA`. -/
theorem wordNFA_accept (g : ContextFreeGrammar T) (w : List T) :
    (wordNFA g w).accept = {Fin.last w.length} := by
  rfl

/-- Exact subword characterization of reachability in `wordNFA g w`. -/
theorem wordNFA_reaches_iff (g : ContextFreeGrammar T) (w : List T)
    (q q' : Fin (w.length + 1)) (α : List (Symbol T g.NT)) :
    nfaReaches (wordNFA g w) q α q' ↔
      q.val ≤ q'.val ∧ α = ((w.drop q.val).take (q'.val - q.val)).map .terminal := by
  induction α generalizing q with
  | nil =>
    rw [nfaReaches_nil_iff]
    constructor
    · rintro rfl
      exact ⟨le_rfl, by simp⟩
    · rintro ⟨hle, hmap⟩
      have hlen := congrArg List.length hmap
      simp only [List.length_nil, List.length_map, List.length_take, List.length_drop] at hlen
      have hq' : q'.val ≤ w.length := Nat.le_of_lt_succ q'.isLt
      have heq : q'.val = q.val := by omega
      exact Fin.ext heq
  | cons a α ih =>
    rw [nfaReaches_cons_iff]
    constructor
    · rintro ⟨q'', ⟨hlt, rfl, hq''⟩, hrest⟩
      obtain ⟨hle', hα⟩ := (ih q'').mp hrest
      have hle : q.val ≤ q'.val := by omega
      refine ⟨hle, ?_⟩
      rw [hα, hq'']
      have hsub : q'.val - q.val = (q'.val - (q.val + 1)) + 1 := by omega
      have hdrop : w.drop q.val = w[q.val] :: w.drop (q.val + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hdrop, hsub, List.take_succ_cons, List.map_cons]
    · rintro ⟨hle, hcons⟩
      have hne : q.val < q'.val := by
        by_contra hge
        have heq : q'.val - q.val = 0 := by omega
        rw [heq] at hcons
        simp at hcons
      have hlt : q.val < w.length := by
        have := q'.isLt; omega
      have hsub : q'.val - q.val = (q'.val - (q.val + 1)) + 1 := by omega
      have hdrop : w.drop q.val = w[q.val] :: w.drop (q.val + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hdrop, hsub, List.take_succ_cons, List.map_cons, List.cons.injEq] at hcons
      obtain ⟨rfl, hα⟩ := hcons
      let q'' : Fin (w.length + 1) := ⟨q.val + 1, by omega⟩
      refine ⟨q'', ⟨hlt, rfl, rfl⟩, (ih q'').mpr ⟨by dsimp [q'']; omega, hα⟩⟩

/-- `wordNFA g w` accepts precisely the singleton language `{w}` (embedded as terminals). -/
theorem wordNFA_accepts (g : ContextFreeGrammar T) (w : List T) :
    (wordNFA g w).accepts = {w.map Symbol.terminal} := by
  ext α
  rw [mem_accepts_iff_nfaReaches]
  have h0 : ∀ q, q ∈ (wordNFA g w).start ↔ q = 0 := fun _ => Set.mem_singleton_iff
  have h1 : ∀ q, q ∈ (wordNFA g w).accept ↔ q = Fin.last w.length := fun _ => Set.mem_singleton_iff
  simp only [h0, h1, exists_eq_left, wordNFA_reaches_iff, Fin.val_zero, Fin.val_last,
    Nat.zero_le, List.drop_zero, Nat.sub_zero, List.take_length, true_and]
  exact Iff.rfl

/-- Membership reduction (`main.tex:521-525`): `w ∈ L(G) ↔ S ∈ pre*({w})`, equivalently
`(q_0, S, q_n)` is a transition of `A_{pre*}` for `wordNFA g w`. -/
theorem mem_language_iff_mem_prestar_word (g : ContextFreeGrammar T) (w : List T) :
    w ∈ g.language ↔ [.nonterminal g.initial] ∈ prestar g (wordNFA g w).accepts := by
  rw [ContextFreeGrammar.mem_language_iff, wordNFA_accepts, mem_prestar_iff]
  constructor
  · intro h
    exact ⟨w.map .terminal, rfl, h⟩
  · rintro ⟨β, hβ, h⟩
    have hβ' : β = w.map .terminal := hβ
    rwa [hβ'] at h

/-- Automaton-transition form of membership (`main.tex:555-557`):
`w ∈ L(G) ↔ PrestarStep g (wordNFA g w) 0 (.nonterminal g.initial) (Fin.last w.length)`. -/
theorem mem_language_iff_prestarStep_word (g : ContextFreeGrammar T) (w : List T) :
    w ∈ g.language ↔
      PrestarStep g (wordNFA g w) 0 (.nonterminal g.initial) (Fin.last w.length) := by
  rw [mem_language_iff_mem_prestar_word, ← prestarNFA_accepts_eq, mem_accepts_iff_nfaReaches]
  simp only [prestarNFA_start, prestarNFA_accept, wordNFA, Set.mem_singleton_iff,
    exists_eq_left, nfaReaches_singleton_iff, prestarNFA_step, Set.mem_ofPred_eq]

/-- Subword invariant on `wordNFA` (`main.tex:537-539`): every transition `(q_i, A, q_j)`
in `A_{pre*}` implies `i ≤ j` and `A ⇒* w_{i+1} … w_j`. -/
theorem prestarStep_wordNFA_derives (g : ContextFreeGrammar T) (w : List T)
    {i j : Fin (w.length + 1)} {A : g.NT}
    (h : PrestarStep g (wordNFA g w) i (.nonterminal A) j) :
    i.val ≤ j.val ∧
      g.Derives [.nonterminal A] (((w.drop i.val).take (j.val - i.val)).map .terminal) := by
  obtain ⟨β, hder, hreach⟩ := prestarStep_exists_derives h
  obtain ⟨hle, rfl⟩ := (wordNFA_reaches_iff g w i j β).mp hreach
  exact ⟨hle, hder⟩

/-- Parsing via `runPrestarWorklist` (`main.tex:548-558`): given `w ∈ L(g)` for an ECNF
grammar `g`, running `runPrestarWorklist` on `wordNFA g w` produces the transition
`(0, S, n) ∈ δ'`, from whose recorded reasons `reconstructDerivation_of_mem` extracts a
derivation `S ⇒* w` (and hence a parse tree yielding `w`). -/
theorem parse_word_from_worklist [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (w : List T) {rulesList : List (ContextFreeRule T g.NT)}
    {initList : List (Trans T g.NT (Fin (w.length + 1)))}
    {statesList : List (Fin (w.length + 1))}
    (hecnf : IsExtendedCNF g)
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hndR : rulesList.Nodup)
    (hinit : ∀ q a q', (q, a, q') ∈ initList ↔ q' ∈ (wordNFA g w).step q a)
    (hndI : initList.Nodup)
    (hstates : ∀ q : Fin (w.length + 1), q ∈ statesList) (hndS : statesList.Nodup)
    (hw : w ∈ g.language) :
    let st := runPrestarWorklist g rulesList initList statesList
    (0, .nonterminal g.initial, Fin.last w.length) ∈ st.delta' ∧
    ∃ t : ParseTree g (.nonterminal g.initial), t.yield = w := by
  have hspec := runPrestarWorklist_spec g hecnf hrules hndR hinit hndI hstates hndS
  set st := runPrestarWorklist g rulesList initList statesList
  have hmem : (0, .nonterminal g.initial, Fin.last w.length) ∈ st.delta' :=
    (hspec.2.2.1 0 (.nonterminal g.initial) (Fin.last w.length)).mpr
      ((mem_language_iff_prestarStep_word g w).mp hw)
  have hinitF : ∀ q a q', (q, a, q') ∈ initList.toFinset ↔ q' ∈ (wordNFA g w).step q a := by
    intro q a q'; simp [hinit]
  obtain ⟨β, hder, hreach⟩ :=
    reconstructDerivation_of_mem g hinitF hspec.2.2.2.2.1 _ hmem
  obtain ⟨_, rfl⟩ := (wordNFA_reaches_iff g w 0 (Fin.last w.length) β).mp hreach
  simp only [Fin.val_zero, Fin.val_last, List.drop_zero, Nat.sub_zero, List.take_length] at hder
  exact ⟨hmem, derives_singleton_iff_exists_parseTree.mp hder⟩

end Membership

section UnambiguousQuadratic

variable {T : Type*}

/-- Every reachable variable `A` admits an injective parse-tree context plugging any tree
rooted at `A` into a tree rooted at `g.initial` while adding fixed flanking terminal words
`w₁, w₂` (`main.tex:531-535`). -/
theorem exists_injective_plug_of_isReachable {g : ContextFreeGrammar T} {A : g.NT}
    (hreach : IsReachable g A) :
    ∃ w₁ w₂ : List T,
      ∃ plug : ParseTree g (.nonterminal A) → ParseTree g (.nonterminal g.initial),
        Function.Injective plug ∧ ∀ t, (plug t).yield = w₁ ++ t.yield ++ w₂ := by
  obtain ⟨w₁, w₂, hder⟩ := isReachable_iff.mp hreach
  have hforest : ∀ u, g.Derives u (w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal) →
      ∃ plug : ParseTree g (.nonterminal A) → ParseForest g u,
        Function.Injective plug ∧ ∀ t, (plug t).yield = w₁ ++ t.yield ++ w₂ := by
    intro u hu
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨fun t =>
          ((ParseForest.ofTerminals g w₁).append (.cons t .nil)).append
            (ParseForest.ofTerminals g w₂), ?_, ?_⟩
      · intro t₁ t₂ heq
        have h1 := congrArg ParseForest.split heq
        simp only [ParseForest.split_append, Prod.mk.injEq] at h1
        have h2 := congrArg ParseForest.split h1.1
        simp only [ParseForest.split_append, Prod.mk.injEq] at h2
        have hc := h2.2
        injection hc
      · intro t
        simp
    | head hp _ ih =>
      obtain ⟨plugV, hinj, hyield⟩ := ih
      obtain ⟨r, hr, hrw⟩ := hp
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      refine ⟨fun t => ParseForest.applyRule r hr (plugV t),
        (ParseForest.applyRule_injective r hr).comp hinj, fun t => ?_⟩
      rw [ParseForest.yield_applyRule, hyield]
  obtain ⟨plugF, hinjF, hyieldF⟩ := hforest [.nonterminal g.initial] hder
  let extract : ParseForest g [.nonterminal g.initial] → ParseTree g (.nonterminal g.initial)
    | .cons t .nil => t
  have hextract_inj : Function.Injective extract := by
    intro f₁ f₂ heq
    cases f₁ with
    | cons t₁ fs₁ =>
      cases fs₁ with
      | nil =>
        cases f₂ with
        | cons t₂ fs₂ =>
          cases fs₂ with
          | nil =>
            change t₁ = t₂ at heq
            rw [heq]
  have hextract_yield : ∀ f, (extract f).yield = f.yield := by
    intro f
    cases f with
    | cons t fs =>
      cases fs with
      | nil => simp [extract]
  refine ⟨w₁, w₂, fun t => extract (plugF t), hextract_inj.comp hinjF, fun t => ?_⟩
  rw [hextract_yield, hyieldF]

/-- Unambiguous binary decomposition lemma (`main.tex:531-535`): if `g` is unambiguous and
`A` is reachable, then any two binary derivations `A → BC ⇒* u₁ u₂` and `A → DE ⇒* u₃ u₄`
of the same terminal word `u₁ u₂ = u₃ u₄` must have `B = D`, `C = E`, `u₁ = u₃`, and
`u₂ = u₄`. -/
theorem unambiguous_binary_decomposition {g : ContextFreeGrammar T}
    (hunamb : IsUnambiguous g) {A B C D E : g.NT} (hreach : IsReachable g A)
    {r₁ r₂ : ContextFreeRule T g.NT} (hr₁ : r₁ ∈ g.rules) (hr₂ : r₂ ∈ g.rules)
    (hi₁ : r₁.input = A) (hi₂ : r₂.input = A)
    (ho₁ : r₁.output = [.nonterminal B, .nonterminal C])
    (ho₂ : r₂.output = [.nonterminal D, .nonterminal E])
    {u₁ u₂ u₃ u₄ : List T}
    (hB : g.Derives [.nonterminal B] (u₁.map .terminal))
    (hC : g.Derives [.nonterminal C] (u₂.map .terminal))
    (hD : g.Derives [.nonterminal D] (u₃.map .terminal))
    (hE : g.Derives [.nonterminal E] (u₄.map .terminal))
    (heq_word : u₁ ++ u₂ = u₃ ++ u₄) :
    B = D ∧ C = E ∧ u₁ = u₃ ∧ u₂ = u₄ := by
  rcases r₁ with ⟨in₁, out₁⟩
  rcases r₂ with ⟨in₂, out₂⟩
  dsimp only at hi₁ hi₂ ho₁ ho₂
  rcases hi₁.symm with rfl
  rcases hi₂.symm with rfl
  rcases ho₁.symm with rfl
  rcases ho₂.symm with rfl
  obtain ⟨tB, htB⟩ := derives_singleton_iff_exists_parseTree.mp hB
  obtain ⟨tC, htC⟩ := derives_singleton_iff_exists_parseTree.mp hC
  obtain ⟨tD, htD⟩ := derives_singleton_iff_exists_parseTree.mp hD
  obtain ⟨tE, htE⟩ := derives_singleton_iff_exists_parseTree.mp hE
  obtain ⟨w₁, w₂, plug, hinj, hyield⟩ := exists_injective_plug_of_isReachable hreach
  let tree₁ : ParseTree g (.nonterminal A) :=
    ParseTree.node ⟨A, [.nonterminal B, .nonterminal C]⟩ hr₁ (.cons tB (.cons tC .nil))
  let tree₂ : ParseTree g (.nonterminal A) :=
    ParseTree.node ⟨A, [.nonterminal D, .nonterminal E]⟩ hr₂ (.cons tD (.cons tE .nil))
  have hy₁ : tree₁.yield = u₁ ++ u₂ := by simp [tree₁, htB, htC]
  have hy₂ : tree₂.yield = u₃ ++ u₄ := by simp [tree₂, htD, htE]
  have hplug_eq : plug tree₁ = plug tree₂ :=
    isUnambiguous_iff.mp hunamb (w₁ ++ (u₁ ++ u₂) ++ w₂) (plug tree₁) (plug tree₂)
      (by rw [hyield, hy₁]) (by rw [hyield, hy₂, heq_word])
  have htree_eq : tree₁ = tree₂ := hinj hplug_eq
  have hreq : (⟨A, [.nonterminal B, .nonterminal C]⟩ : ContextFreeRule T g.NT) =
      ⟨A, [.nonterminal D, .nonterminal E]⟩ := by
    injection htree_eq
  have hout : ([Symbol.nonterminal B, Symbol.nonterminal C] : List (Symbol T g.NT)) =
      [.nonterminal D, .nonterminal E] := congrArg ContextFreeRule.output hreq
  have hBD : B = D := Symbol.nonterminal.inj (List.cons.inj hout).1
  have hCE : C = E := Symbol.nonterminal.inj (List.cons.inj (List.cons.inj hout).2).1
  subst hBD; subst hCE
  have hcons : ParseForest.cons tB (.cons tC .nil) = ParseForest.cons tD (.cons tE .nil) := by
    injection htree_eq
  have htB_eq : tB = tD := by injection hcons
  have htail : ParseForest.cons tC .nil = ParseForest.cons tE .nil := by injection hcons
  have htC_eq : tC = tE := by injection htail
  exact ⟨rfl, rfl, htB.symm.trans ((congrArg ParseTree.yield htB_eq).trans htD),
    htC.symm.trans ((congrArg ParseTree.yield htC_eq).trans htE)⟩

/-- Unique split-state bound for unambiguous grammars (`main.tex:540-546`): on `wordNFA g w`,
once `A → BC`, `q`, and `q'` are fixed, the midpoint state `q''` is uniquely determined,
so `|validBinQuads g (wordNFA g w)| ≤ |P| · (|w| + 1)²`. -/
theorem unambiguous_validBinQuads_card_le {g : ContextFreeGrammar T}
    (w : List T) (hunamb : IsUnambiguous g) (hreach : ∀ A : g.NT, IsReachable g A) :
    (validBinQuads g (wordNFA g w)).card ≤ g.rules.card * (w.length + 1) ^ 2 := by
  classical
  let proj : ContextFreeRule T g.NT × Fin (w.length + 1) × Fin (w.length + 1) ×
        Fin (w.length + 1) →
      ContextFreeRule T g.NT × Fin (w.length + 1) × Fin (w.length + 1) :=
    fun x => (x.1, x.2.1, x.2.2.2)
  have hinj : Set.InjOn proj (validBinQuads g (wordNFA g w) : Set _) := by
    rintro ⟨r₁, i₁, k₁, j₁⟩ h₁ ⟨r₂, i₂, k₂, j₂⟩ h₂ hpeq
    simp only [proj, Prod.mk.injEq] at hpeq
    obtain ⟨rfl, rfl, rfl⟩ := hpeq
    rw [Finset.mem_coe, mem_validBinQuads_iff] at h₁ h₂
    obtain ⟨hr, B₁, C₁, ho₁, hsB₁, hsC₁⟩ := h₁
    obtain ⟨_, B₂, C₂, ho₂, hsB₂, hsC₂⟩ := h₂
    obtain ⟨hik₁, hdB₁⟩ := prestarStep_wordNFA_derives g w hsB₁
    obtain ⟨hkj₁, hdC₁⟩ := prestarStep_wordNFA_derives g w hsC₁
    obtain ⟨hik₂, hdB₂⟩ := prestarStep_wordNFA_derives g w hsB₂
    obtain ⟨hkj₂, hdC₂⟩ := prestarStep_wordNFA_derives g w hsC₂
    dsimp only at hik₁ hkj₁ hik₂ hkj₂ hdB₁ hdC₁ hdB₂ hdC₂
    have hsplit : ∀ (i k j : ℕ), i ≤ k → k ≤ j → j ≤ w.length →
        (w.drop i).take (k - i) ++ (w.drop k).take (j - k) = (w.drop i).take (j - i) := by
      intro i k j hik hkj hjw
      have h1 : (w.drop i).take (j - i) =
          ((w.drop i).take (j - i)).take (k - i) ++ ((w.drop i).take (j - i)).drop (k - i) :=
        (List.take_append_drop (k - i) _).symm
      have h2 : j - i - (k - i) = j - k := by omega
      have h3 : i + (k - i) = k := by omega
      rw [h1, List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop, h2, h3]
    have hjw : j₁.val ≤ w.length := Nat.le_of_lt_succ j₁.isLt
    have hword_eq :
        (w.drop i₁.val).take (k₁.val - i₁.val) ++ (w.drop k₁.val).take (j₁.val - k₁.val) =
        (w.drop i₁.val).take (k₂.val - i₁.val) ++ (w.drop k₂.val).take (j₁.val - k₂.val) := by
      rw [hsplit i₁.val k₁.val j₁.val hik₁ hkj₁ hjw, hsplit i₁.val k₂.val j₁.val hik₂ hkj₂ hjw]
    have hdec := unambiguous_binary_decomposition hunamb (hreach r₁.input) hr hr rfl rfl ho₁ ho₂
      hdB₁ hdC₁ hdB₂ hdC₂ hword_eq
    have hlen := congrArg List.length hdec.2.2.1
    simp only [List.length_take, List.length_drop] at hlen
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at hlen
    have hk_eq : k₁ = k₂ := Fin.ext (by omega)
    rw [hk_eq]
  have hsub : (validBinQuads g (wordNFA g w)).image proj ⊆
      g.rules ×ˢ (Finset.univ ×ˢ (Finset.univ : Finset (Fin (w.length + 1)))) := by
    intro y hy
    simp only [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨hr, _⟩ := (mem_validBinQuads_iff g (wordNFA g w) x).mp hx
    simp only [proj, Finset.mem_product, Finset.mem_univ, and_true]
    exact hr
  calc (validBinQuads g (wordNFA g w)).card
      = ((validBinQuads g (wordNFA g w)).image proj).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (g.rules ×ˢ (Finset.univ ×ˢ (Finset.univ : Finset (Fin (w.length + 1))))).card :=
        Finset.card_le_card hsub
    _ = g.rules.card * (w.length + 1) ^ 2 := by
        simp [Finset.card_product, sq]

/-- Quadratic time complexity for unambiguous grammars (`main.tex:529-546`):
on `wordNFA g w` for an unambiguous ECNF grammar `g` without unreachable variables,
`runPrestarWorklist` executes at most `12 * p * (n + 1)² + p * (n + 1) = O(p (n + 1)²)`
operations. -/
theorem unambiguous_wordNFA_time_quadratic [Finite T] [DecidableEq T]
    (g : ContextFreeGrammar T) [Finite g.NT] [DecidableEq g.NT]
    (w : List T)
    {rulesList : List (ContextFreeRule T g.NT)}
    {initList : List (Trans T g.NT (Fin (w.length + 1)))}
    {statesList : List (Fin (w.length + 1))}
    (hecnf : IsExtendedCNF g) (hocc : AllSymbolsOccur g)
    (hunamb : IsUnambiguous g) (hreach : ∀ A : g.NT, IsReachable g A)
    (hrules : ∀ r, r ∈ rulesList ↔ r ∈ g.rules) (hndR : rulesList.Nodup)
    (hinit : ∀ q a q', (q, a, q') ∈ initList ↔ q' ∈ (wordNFA g w).step q a)
    (hndI : initList.Nodup)
    (hstates : ∀ q : Fin (w.length + 1), q ∈ statesList) (hndS : statesList.Nodup) :
    let st := runPrestarWorklist g rulesList initList statesList
    let p := g.rules.card
    let n := w.length
    st.totalOps ≤ 12 * p * (n + 1) ^ 2 + p * (n + 1) := by
  have h1 := runPrestarWorklist_totalOps_le_via_binQuads g hecnf hocc hrules hndR hinit hndI
    hstates hndS
  have h2 := unambiguous_validBinQuads_card_le w hunamb hreach
  simp only [Fintype.card_fin] at h1
  have h10 : 10 * g.rules.card * (w.length + 1) ^ 2 =
      10 * (g.rules.card * (w.length + 1) ^ 2) := by ring
  have h12 : 12 * g.rules.card * (w.length + 1) ^ 2 =
      12 * (g.rules.card * (w.length + 1) ^ 2) := by ring
  dsimp only at h1 ⊢
  omega

end UnambiguousQuadratic

section UselessVariables

variable {T : Type*}

/-- One-state automaton accepting `T*` (Section 5, `main.tex:568-571`, `589-591`). -/
def terminalStarNFA (g : ContextFreeGrammar T) : NFA (Symbol T g.NT) Unit where
  step _ a := match a with
    | .terminal _ => {()}
    | .nonterminal _ => ∅
  start := {()}
  accept := {()}

/-- Terminal transition set of `terminalStarNFA`. -/
theorem terminalStarNFA_step_terminal (g : ContextFreeGrammar T) (a : T) :
    (terminalStarNFA g).step () (.terminal a) = {()} := by
  rfl

/-- Nonterminal transition set of `terminalStarNFA`. -/
theorem terminalStarNFA_step_nonterminal (g : ContextFreeGrammar T) (A : g.NT) :
    (terminalStarNFA g).step () (.nonterminal A) = ∅ := by
  rfl

/-- `terminalStarNFA g` accepts precisely `T*`. -/
theorem terminalStarNFA_accepts (g : ContextFreeGrammar T) :
    (terminalStarNFA g).accepts = terminalStarLang g := by
  have hreach : ∀ α : List (Symbol T g.NT),
      nfaReaches (terminalStarNFA g) () α () ↔ ∃ w : List T, w.map .terminal = α := by
    intro α
    induction α with
    | nil =>
      simp only [nfaReaches_nil_iff, true_iff]
      exact ⟨[], rfl⟩
    | cons s α ih =>
      rw [nfaReaches_cons_iff]
      cases s with
      | terminal a =>
        constructor
        · rintro ⟨⟨⟩, _, h⟩
          obtain ⟨w, rfl⟩ := ih.mp h
          exact ⟨a :: w, rfl⟩
        · rintro ⟨w, hw⟩
          cases w with
          | nil => simp at hw
          | cons b ws =>
            simp only [List.map_cons, List.cons.injEq, Symbol.terminal.injEq] at hw
            exact ⟨(), rfl, ih.mpr ⟨ws, hw.2⟩⟩
      | nonterminal B =>
        constructor
        · rintro ⟨_, h, _⟩; exact h.elim
        · rintro ⟨w, hw⟩
          cases w with
          | nil => simp at hw
          | cons b ws => simp at hw
  ext α
  rw [mem_accepts_iff_nfaReaches, mem_terminalStarLang_iff]
  constructor
  · rintro ⟨⟨⟩, _, ⟨⟩, _, h⟩; exact (hreach α).mp h
  · intro h; exact ⟨(), rfl, (), rfl, (hreach α).mpr h⟩

/-- Productive-variable characterization (`main.tex:568-571`):
`IsProductive g A ↔ [A] ∈ pre*(T*)`. -/
theorem isProductive_iff_mem_prestar (g : ContextFreeGrammar T) (A : g.NT) :
    IsProductive g A ↔ [.nonterminal A] ∈ prestar g (terminalStarLang g) := by
  rw [isProductive_iff, mem_prestar_iff]
  constructor
  · rintro ⟨w', hw'⟩
    exact ⟨w'.map .terminal, mem_terminalStarLang_iff.mpr ⟨w', rfl⟩, hw'⟩
  · rintro ⟨β, hβ, hd⟩
    obtain ⟨w', rfl⟩ := mem_terminalStarLang_iff.mp hβ
    exact ⟨w', hd⟩

/-- Automaton-transition form of productivity (`main.tex:568-571`):
`IsProductive g A ↔ ((), A, ()) ∈ δ_{pre*}` for the 1-state automaton `terminalStarNFA g`
(computing all productive variables simultaneously in `O(p)` time). -/
theorem isProductive_iff_prestarStep (g : ContextFreeGrammar T) (A : g.NT) :
    IsProductive g A ↔ PrestarStep g (terminalStarNFA g) () (.nonterminal A) () := by
  rw [isProductive_iff_mem_prestar, ← terminalStarNFA_accepts, ← prestarNFA_accepts_eq,
    mem_accepts_iff_nfaReaches]
  simp only [prestarNFA_start, prestarNFA_accept, nfaReaches_singleton_iff, prestarNFA_step,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟩, _, ⟨⟩, _, h⟩; exact h
  · intro h; exact ⟨(), rfl, (), rfl, h⟩

/-- The language `T* A T*` over `V ∪ T` (`main.tex:574-575`). -/
def reachableLang (g : ContextFreeGrammar T) (A : g.NT) : Language (Symbol T g.NT) :=
  { α | ∃ w₁ w₂ : List T, α = w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal }

/-- Membership characterization for `reachableLang`. -/
theorem mem_reachableLang_iff (g : ContextFreeGrammar T) (A : g.NT) (α : List (Symbol T g.NT)) :
    α ∈ reachableLang g A ↔
      ∃ w₁ w₂ : List T, α = w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal := by
  rfl

/-- Two-state automaton accepting `T* A T*` (`main.tex:574-576`). -/
def reachableNFA (g : ContextFreeGrammar T) (A : g.NT) : NFA (Symbol T g.NT) Bool where
  step q a := match q, a with
    | false, .terminal _ => {false}
    | false, .nonterminal B => { q' | q' = true ∧ B = A }
    | true, .terminal _ => {true}
    | true, .nonterminal _ => ∅
  start := {false}
  accept := {true}

/-- Transition characterization for `reachableNFA`. -/
theorem mem_reachableNFA_step_iff (g : ContextFreeGrammar T) (A : g.NT)
    (q q' : Bool) (a : Symbol T g.NT) :
    q' ∈ (reachableNFA g A).step q a ↔
      (∃ t : T, a = .terminal t ∧ q' = q) ∨ (q = false ∧ q' = true ∧ a = .nonterminal A) := by
  cases q <;> cases a with
  | terminal t =>
    simp only [reachableNFA, Set.mem_singleton_iff, Symbol.terminal.injEq, exists_eq_left',
      reduceCtorEq, and_false, or_false]
  | nonterminal B =>
    simp only [reachableNFA, Set.mem_ofPred_eq, Set.mem_empty_iff_false, reduceCtorEq, false_and,
      exists_false, false_or, true_and, Bool.true_eq_false, Symbol.nonterminal.injEq]

/-- `reachableNFA g A` accepts precisely `T* A T*`. -/
theorem reachableNFA_accepts (g : ContextFreeGrammar T) (A : g.NT) :
    (reachableNFA g A).accepts = reachableLang g A := by
  have htrue : ∀ α : List (Symbol T g.NT),
      nfaReaches (reachableNFA g A) true α true ↔ ∃ w : List T, α = w.map .terminal := by
    intro α
    induction α with
    | nil =>
      simp only [nfaReaches_nil_iff, true_iff]
      exact ⟨[], rfl⟩
    | cons s α ih =>
      rw [nfaReaches_cons_iff]
      cases s with
      | terminal a =>
        constructor
        · rintro ⟨q', hq', h⟩
          have hq : q' = true := hq'
          subst hq
          obtain ⟨w, rfl⟩ := ih.mp h
          exact ⟨a :: w, rfl⟩
        · rintro ⟨w, hw⟩
          cases w with
          | nil => simp at hw
          | cons b ws =>
            simp only [List.map_cons, List.cons.injEq] at hw
            exact ⟨true, rfl, ih.mpr ⟨ws, hw.2⟩⟩
      | nonterminal B =>
        constructor
        · rintro ⟨_, h, _⟩; exact h.elim
        · rintro ⟨w, hw⟩
          cases w with
          | nil => simp at hw
          | cons b ws => simp at hw
  have hfalse : ∀ α : List (Symbol T g.NT),
      nfaReaches (reachableNFA g A) false α true ↔ α ∈ reachableLang g A := by
    intro α
    induction α with
    | nil =>
      simp only [nfaReaches_nil_iff, Bool.true_eq_false, false_iff]
      rintro ⟨w₁, w₂, h⟩
      have := congrArg List.length h
      simp at this
    | cons s α ih =>
      rw [nfaReaches_cons_iff]
      cases s with
      | terminal a =>
        constructor
        · rintro ⟨q', hq', h⟩
          have hq : q' = false := hq'
          subst hq
          obtain ⟨w₁, w₂, rfl⟩ := ih.mp h
          exact ⟨a :: w₁, w₂, by simp⟩
        · rintro ⟨w₁, w₂, h⟩
          cases w₁ with
          | nil => simp at h
          | cons b ws =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
            exact ⟨false, rfl, ih.mpr ⟨ws, w₂, h.2⟩⟩
      | nonterminal B =>
        constructor
        · rintro ⟨q', ⟨rfl, rfl⟩, h⟩
          obtain ⟨w₂, rfl⟩ := (htrue α).mp h
          exact ⟨[], w₂, by simp⟩
        · rintro ⟨w₁, w₂, h⟩
          cases w₁ with
          | nil =>
            simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
              Symbol.nonterminal.injEq] at h
            exact ⟨true, ⟨rfl, h.1⟩, (htrue α).mpr ⟨w₂, h.2⟩⟩
          | cons b ws => simp at h
  ext α
  rw [mem_accepts_iff_nfaReaches]
  constructor
  · rintro ⟨q₀, hq₀, q₁, hq₁, h⟩
    have h0 : q₀ = false := hq₀
    have h1 : q₁ = true := hq₁
    subst h0; subst h1
    exact (hfalse α).mp h
  · intro h
    exact ⟨false, rfl, true, rfl, (hfalse α).mpr h⟩

/-- Reachability characterization (`main.tex:574-576`):
`IsReachable g A ↔ [S] ∈ pre*(T* A T*)`. -/
theorem isReachable_iff_mem_prestar (g : ContextFreeGrammar T) (A : g.NT) :
    IsReachable g A ↔ [.nonterminal g.initial] ∈ prestar g (reachableLang g A) := by
  rw [isReachable_iff, mem_prestar_iff]
  constructor
  · rintro ⟨w₁, w₂, hd⟩
    exact ⟨w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal, ⟨w₁, w₂, rfl⟩, hd⟩
  · rintro ⟨β, ⟨w₁, w₂, rfl⟩, hd⟩
    exact ⟨w₁, w₂, hd⟩

/-- Automaton-transition form of reachability (`main.tex:574-576`):
`IsReachable g A ↔ (false, S, true) ∈ δ_{pre*}` for the 2-state automaton `reachableNFA g A`. -/
theorem isReachable_iff_prestarStep (g : ContextFreeGrammar T) (A : g.NT) :
    IsReachable g A ↔ PrestarStep g (reachableNFA g A) false (.nonterminal g.initial) true := by
  rw [isReachable_iff_mem_prestar, ← reachableNFA_accepts, ← prestarNFA_accepts_eq,
    mem_accepts_iff_nfaReaches]
  simp only [prestarNFA_start, prestarNFA_accept, nfaReaches_singleton_iff, prestarNFA_step,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q₀, hq₀, q₁, hq₁, h⟩
    have h0 : q₀ = false := hq₀
    have h1 : q₁ = true := hq₁
    subst h0; subst h1
    exact h
  · intro h
    exact ⟨false, rfl, true, rfl, h⟩

/-- Decomposition of usefulness into productivity and reachability (`main.tex:564-567`):
`IsUseful g A ↔ IsProductive g A ∧ IsReachable g A`. -/
theorem isUseful_iff_productive_and_reachable (g : ContextFreeGrammar T) (A : g.NT) :
    IsUseful g A ↔ IsProductive g A ∧ IsReachable g A := by
  rw [isUseful_iff, isProductive_iff, isReachable_iff]
  constructor
  · rintro ⟨w₁, w₂, w, h1, h2⟩
    refine ⟨?_, ⟨w₁, w₂, h1⟩⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := h2.append_split
    obtain ⟨x₁, x₂, hx₁, hx₂, hx₁₂⟩ := hx.append_split
    rw [ContextFreeGrammar.derives_map_terminal_iff] at hx₁ hy
    subst hx₁; subst hy
    have hw_split : w.map .terminal = (w₁.map .terminal ++ x₂) ++ w₂.map .terminal := by
      rw [hxy, hx₁₂]
    have hx₂_term : ∀ s ∈ x₂, ∃ a : T, s = .terminal a := by
      intro s hs
      have hmem : s ∈ w.map Symbol.terminal := by
        rw [hw_split]; simp [hs]
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hmem
      exact ⟨a, rfl⟩
    have hex_w' : ∃ w' : List T, x₂ = w'.map .terminal := by
      clear h1 h2 hxy hx₁₂ hw_split hx₂
      induction x₂ with
      | nil => exact ⟨[], rfl⟩
      | cons s xs ih =>
        obtain ⟨a, rfl⟩ := hx₂_term s List.mem_cons_self
        obtain ⟨ws, rfl⟩ := ih (fun u hu => hx₂_term u (List.mem_cons_of_mem _ hu))
        exact ⟨a :: ws, rfl⟩
    obtain ⟨w', rfl⟩ := hex_w'
    exact ⟨w', hx₂⟩
  · rintro ⟨⟨w', hw'⟩, ⟨w₁, w₂, h1⟩⟩
    refine ⟨w₁, w₂, w₁ ++ w' ++ w₂, h1, ?_⟩
    rw [List.map_append, List.map_append]
    exact (hw'.append_left (w₁.map .terminal)).append_right (w₂.map .terminal)

/-- Equivalence of `IsUseful` with occurring in a sentential derivation of some word
`w ∈ L(g)` (`main.tex:561-563`). -/
theorem isUseful_iff_exists_sentential (g : ContextFreeGrammar T) (A : g.NT) :
    IsUseful g A ↔
      ∃ α γ : List (Symbol T g.NT), ∃ w : List T,
        g.Derives [.nonterminal g.initial] (α ++ [.nonterminal A] ++ γ) ∧
        g.Derives (α ++ [.nonterminal A] ++ γ) (w.map .terminal) := by
  constructor
  · intro h
    obtain ⟨w₁, w₂, w, h1, h2⟩ := isUseful_iff.mp h
    exact ⟨w₁.map .terminal, w₂.map .terminal, w, h1, h2⟩
  · rintro ⟨α, γ, w, h1, h2⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := h2.append_split
    obtain ⟨x₁, x₂, hx₁, hx₂, hx₁₂⟩ := hx.append_split
    have hsplit_all : w.map .terminal = (x₁ ++ x₂) ++ y := by rw [hxy, hx₁₂]
    obtain ⟨u₁, u₂, _, hu₁, hu₂⟩ := List.map_eq_append_iff.mp hsplit_all
    obtain ⟨w₁, w', _, hw₁, hw'⟩ := List.map_eq_append_iff.mp hu₁
    rw [← hw₁] at hx₁
    rw [← hw'] at hx₂
    rw [← hu₂] at hy
    refine (isUseful_iff_productive_and_reachable g A).mpr
      ⟨isProductive_iff.mpr ⟨w', hx₂⟩, isReachable_iff.mpr ⟨w₁, u₂, ?_⟩⟩
    exact h1.trans (((hx₁.append_right _).append_right _).trans (hy.append_left _))

/-- Filtered production set retaining only rules whose nonterminals are all useful. -/
noncomputable def trimUselessRules (g : ContextFreeGrammar T) :
    Finset (ContextFreeRule T g.NT) := by
  classical
  exact g.rules.filter fun r =>
    IsUseful g r.input ∧ ∀ B, Symbol.nonterminal B ∈ r.output → IsUseful g B

/-- Grammar obtained by removing all useless variables and productions mentioning them
(`main.tex:560`, `594`). -/
noncomputable abbrev trimUseless (g : ContextFreeGrammar T) : ContextFreeGrammar T where
  NT := g.NT
  initial := g.initial
  rules := trimUselessRules g

private theorem trimUseless_derives_of_orig {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    (h : (trimUseless g).Derives u v) : g.Derives u v := by
  induction h with
  | refl => exact ContextFreeGrammar.Derives.refl _
  | tail _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    have hr' : r ∈ g.rules := by
      classical
      exact (Finset.mem_filter.mp hr).1
    exact ih.trans_produces ⟨r, hr', hrw⟩

/-- Eliminating useless variables preserves the generated language (`main.tex:560`, `594`). -/
theorem trimUseless_language_eq (g : ContextFreeGrammar T) :
    (trimUseless g).language = g.language := by
  classical
  ext w
  simp only [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro h
    exact trimUseless_derives_of_orig h
  · intro h
    have huseful_der : ∀ u, g.Derives [.nonterminal g.initial] u →
        g.Derives u (w.map .terminal) → (trimUseless g).Derives u (w.map .terminal) := by
      intro u hsu huw
      induction huw using Relation.ReflTransGen.head_induction_on with
      | refl => exact ContextFreeGrammar.Derives.refl _
      | head hp hrest ih =>
        obtain ⟨r, hr, hrw⟩ := hp
        obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
        have hstep_g : g.Derives [.nonterminal g.initial] (p ++ r.output ++ q) :=
          hsu.trans_produces ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p q⟩
        have huseful_lhs : IsUseful g r.input :=
          (isUseful_iff_exists_sentential g r.input).mpr
            ⟨p, q, w, hsu, (ContextFreeGrammar.Produces.single
              ⟨r, hr, ContextFreeRule.rewrites_of_exists_parts r p q⟩).trans hrest⟩
        have huseful_rhs : ∀ B, Symbol.nonterminal B ∈ r.output → IsUseful g B := by
          intro B hB
          obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hB
          refine (isUseful_iff_exists_sentential g B).mpr ⟨p ++ l₁, l₂ ++ q, w, ?_, ?_⟩
          · simpa [hl, List.append_assoc] using hstep_g
          · simpa [hl, List.append_assoc] using hrest
        have hr_trim : r ∈ (trimUseless g).rules := by
          simp only [trimUselessRules, Finset.mem_filter]
          exact ⟨hr, huseful_lhs, huseful_rhs⟩
        exact (ContextFreeGrammar.Produces.single (g := trimUseless g)
          ⟨r, hr_trim, ContextFreeRule.rewrites_of_exists_parts r p q⟩).trans (ih hstep_g)
    exact huseful_der [.nonterminal g.initial] (ContextFreeGrammar.Derives.refl _) h

/-- Every variable appearing in a rule of `trimUseless g` is useful in `trimUseless g`. -/
theorem trimUseless_rule_vars_useful (g : ContextFreeGrammar T) {r : ContextFreeRule T g.NT}
    (hr : r ∈ (trimUseless g).rules) :
    IsUseful (trimUseless g) r.input ∧
      ∀ B, Symbol.nonterminal B ∈ r.output → IsUseful (trimUseless g) B := by
  classical
  have hlift : ∀ A, IsUseful g A → IsUseful (trimUseless g) A := by
    intro A hA
    obtain ⟨w₁, w₂, w, h1, h2⟩ := isUseful_iff.mp hA
    have hstep_lift : ∀ u v, g.Derives [.nonterminal g.initial] u →
        g.Derives u v → g.Derives v (w.map .terminal) → (trimUseless g).Derives u v := by
      intro u v hsu huv hvw
      induction huv using Relation.ReflTransGen.head_induction_on with
      | refl => exact ContextFreeGrammar.Derives.refl _
      | head hp hrest ih =>
        obtain ⟨r', hr', hrw⟩ := hp
        obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
        have hsu' : g.Derives [.nonterminal g.initial] (p ++ r'.output ++ q) :=
          hsu.trans_produces ⟨r', hr', ContextFreeRule.rewrites_of_exists_parts r' p q⟩
        have huseful_lhs : IsUseful g r'.input :=
          (isUseful_iff_exists_sentential g r'.input).mpr
            ⟨p, q, w, hsu, ((ContextFreeGrammar.Produces.single
              ⟨r', hr', ContextFreeRule.rewrites_of_exists_parts r' p q⟩).trans
              hrest).trans hvw⟩
        have huseful_rhs : ∀ B, Symbol.nonterminal B ∈ r'.output → IsUseful g B := by
          intro B hB
          obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hB
          refine (isUseful_iff_exists_sentential g B).mpr ⟨p ++ l₁, l₂ ++ q, w, ?_, ?_⟩
          · simpa [hl, List.append_assoc] using hsu'
          · simpa [hl, List.append_assoc] using hrest.trans hvw
        have hr_trim : r' ∈ (trimUseless g).rules := by
          simp only [trimUselessRules, Finset.mem_filter]
          exact ⟨hr', huseful_lhs, huseful_rhs⟩
        exact (ContextFreeGrammar.Produces.single (g := trimUseless g)
          ⟨r', hr_trim, ContextFreeRule.rewrites_of_exists_parts r' p q⟩).trans (ih hsu')
    exact isUseful_iff.mpr ⟨w₁, w₂, w,
      hstep_lift _ _ (ContextFreeGrammar.Derives.refl _) h1 h2,
      hstep_lift _ _ h1 h2 (ContextFreeGrammar.Derives.refl _)⟩
  simp only [trimUselessRules, Finset.mem_filter] at hr
  exact ⟨hlift r.input hr.2.1, fun B hB => hlift B (hr.2.2 B hB)⟩

end UselessVariables

section EmptinessAndContainment

variable {T : Type*}

/-- Emptiness characterization (`main.tex:582-584`): `L(G) = ∅ ↔ S ∉ pre*(T*)`. -/
theorem language_eq_zero_iff_not_mem_prestar (g : ContextFreeGrammar T) :
    g.language = 0 ↔ [.nonterminal g.initial] ∉ prestar g (terminalStarLang g) := by
  rw [← isProductive_iff_mem_prestar, isProductive_iff]
  constructor
  · intro h ⟨w, hw⟩
    have hw_mem : w ∈ g.language := hw
    rw [h] at hw_mem
    exact Language.notMem_zero w hw_mem
  · intro h
    ext w
    simp only [Language.notMem_zero, iff_false]
    intro hw
    exact h ⟨w, hw⟩

/-- Regular containment characterization (`main.tex:584-591`):
`L(G) ⊆ L ↔ S ∉ pre*(T* \ L)` (with `T* \ L` embedded via `Symbol.terminal`). -/
theorem language_subset_iff_not_mem_prestar_compl (g : ContextFreeGrammar T) (L : Language T) :
    g.language ≤ L ↔
      [.nonterminal g.initial] ∉ prestar g (Language.map Symbol.terminal Lᶜ) := by
  rw [mem_prestar_iff]
  constructor
  · rintro hsub ⟨β, hβ, hd⟩
    change β ∈ (List.map Symbol.terminal) '' (Lᶜ : Set (List T)) at hβ
    obtain ⟨w, hw, rfl⟩ := hβ
    exact hw (hsub hd)
  · intro h w hw
    by_contra hnot
    exact h ⟨w.map .terminal, by
      change w.map .terminal ∈ (List.map Symbol.terminal) '' (Lᶜ : Set (List T))
      exact ⟨w, hnot, rfl⟩, hw⟩

end EmptinessAndContainment

section NullableVariables

variable {T : Type*}

/-- One-state automaton accepting `{ε}` (`main.tex:606-613`). -/
def epsNFA (g : ContextFreeGrammar T) : NFA (Symbol T g.NT) Unit where
  step _ _ := ∅
  start := {()}
  accept := {()}

/-- `epsNFA` has no transitions. -/
theorem epsNFA_step (g : ContextFreeGrammar T) (a : Symbol T g.NT) :
    (epsNFA g).step () a = ∅ := by
  rfl

/-- `epsNFA g` accepts precisely `{ε}` (`1 : Language`). -/
theorem epsNFA_accepts (g : ContextFreeGrammar T) :
    (epsNFA g).accepts = 1 := by
  ext α
  rw [mem_accepts_iff_nfaReaches, Language.mem_one]
  cases α with
  | nil =>
    constructor
    · intro _; rfl
    · intro _; exact ⟨(), rfl, (), rfl, nfaReaches_nil_iff.mpr rfl⟩
  | cons a α =>
    constructor
    · rintro ⟨⟨⟩, _, ⟨⟩, _, h⟩
      obtain ⟨_, hstep, _⟩ := nfaReaches_cons_iff.mp h
      exact hstep.elim
    · intro h; cases h

/-- Nullable-variable characterization (`main.tex:608-613`):
`IsNullable g A ↔ [A] ∈ pre*({ε})`. -/
theorem isNullable_iff_mem_prestar_one (g : ContextFreeGrammar T) (A : g.NT) :
    IsNullable g A ↔ [.nonterminal A] ∈ prestar g 1 := by
  rw [isNullable_iff, mem_prestar_iff]
  simp

/-- Automaton-transition form of nullability (`main.tex:608-613`):
`IsNullable g A ↔ ((), A, ()) ∈ δ_{pre*}` for the 1-state automaton `epsNFA g`
(computing all nullable variables simultaneously in `O(p)` time and space). -/
theorem isNullable_iff_prestarStep (g : ContextFreeGrammar T) (A : g.NT) :
    IsNullable g A ↔ PrestarStep g (epsNFA g) () (.nonterminal A) () := by
  rw [isNullable_iff_mem_prestar_one, ← epsNFA_accepts, ← prestarNFA_accepts_eq,
    mem_accepts_iff_nfaReaches]
  simp only [prestarNFA_start, prestarNFA_accept, nfaReaches_singleton_iff, prestarNFA_step,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟩, _, ⟨⟩, _, h⟩; exact h
  · intro h; exact ⟨(), rfl, (), rfl, h⟩

end NullableVariables

end Papers.arxiv_2410_19386
