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

public import CslibFrontier.Foundations.Computability.ContextFreeGrammar
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.NFA

/-!
# Core Definitions for Context-Free Grammar Predecessors (`arXiv:2410.19386`)

Core definitions and basic API for Javier Esparza, Peter Rossmanith, and Stefan Schwoon,
"A Uniform Framework for Problems on Context-Free Grammars" (`arXiv:2410.19386`,
Section 2 `s:notation`, Section 3 `s:prestar`, Section 4 `s:impl`, and Section 5 `s:app`).

We reuse Mathlib's `ContextFreeGrammar`, `ContextFreeRule`, `Symbol`, `Language`, and `NFA`
together with `CslibFrontier.Foundations.Computability.ContextFreeGrammar` for derivation
splitting.

## Main definitions

* `Papers.arxiv_2410_19386.prestar`: the predecessor language `pre*(L)` of a language `L`
  over `Symbol T g.NT`.
* `Papers.arxiv_2410_19386.IsSaturated`: saturation closure condition of Section 3.
* `Papers.arxiv_2410_19386.PrestarStep`, `Papers.arxiv_2410_19386.prestarNFA`: the
  saturated automaton `A_{pre*}` obtained by closing an NFA under the saturation rule.
* `Papers.arxiv_2410_19386.IsExtendedCNF`: extended Chomsky normal form allowing rules
  `A → BC`, `A → a`, `A → B`, and `A → ε`.
* `Papers.arxiv_2410_19386.ParseTree`, `Papers.arxiv_2410_19386.IsUnambiguous`: genuine
  parse trees, yields, sizes, and grammar unambiguity.
* `Papers.arxiv_2410_19386.IsProductive`, `Papers.arxiv_2410_19386.IsReachable`,
  `Papers.arxiv_2410_19386.IsUseful`, `Papers.arxiv_2410_19386.IsNullable`: standard
  variable predicates of Section 5.
-/

public section

namespace Papers.arxiv_2410_19386

open Set

section Prestar

variable {T : Type*}

/-- The predecessor language `pre*(L)` of a language `L` over `V ∪ T` with respect to a
context-free grammar `g` (Section 2, `s:notation`, `main.tex:228-232`):
`pre*(L) = { α ∈ Σ* | ∃ β ∈ L, α ⇒* β }`. -/
def prestar (g : ContextFreeGrammar T) (L : Language (Symbol T g.NT)) :
    Language (Symbol T g.NT) :=
  { α | ∃ β ∈ L, g.Derives α β }

/-- Membership characterization for `prestar`. -/
theorem mem_prestar_iff {g : ContextFreeGrammar T} {L : Language (Symbol T g.NT)}
    {α : List (Symbol T g.NT)} :
    α ∈ prestar g L ↔ ∃ β ∈ L, g.Derives α β := by
  rfl

/-- Every word in `L` belongs to `pre*(L)` via the zero-step derivation. -/
theorem le_prestar (g : ContextFreeGrammar T) (L : Language (Symbol T g.NT)) :
    L ≤ prestar g L :=
  fun _ h => ⟨_, h, ContextFreeGrammar.Derives.refl _⟩

/-- `prestar` is monotone in the target language. -/
@[gcongr]
theorem prestar_mono (g : ContextFreeGrammar T) {L₁ L₂ : Language (Symbol T g.NT)}
    (h : L₁ ≤ L₂) : prestar g L₁ ≤ prestar g L₂ :=
  fun _ ⟨β, hβ, hd⟩ => ⟨β, h hβ, hd⟩

/-- Backward closure of `prestar` under grammar derivations. -/
theorem mem_prestar_of_derives {g : ContextFreeGrammar T} {L : Language (Symbol T g.NT)}
    {α β : List (Symbol T g.NT)} (hαβ : g.Derives α β) (hβ : β ∈ prestar g L) :
    α ∈ prestar g L := by
  obtain ⟨γ, hγ, hβγ⟩ := hβ
  exact ⟨γ, hγ, hαβ.trans hβγ⟩

/-- `prestar` is idempotent. -/
@[simp]
theorem prestar_prestar (g : ContextFreeGrammar T) (L : Language (Symbol T g.NT)) :
    prestar g (prestar g L) = prestar g L := by
  ext α
  constructor
  · rintro ⟨β, hβ, hαβ⟩
    exact mem_prestar_of_derives hαβ hβ
  · intro hα
    exact le_prestar g (prestar g L) hα

end Prestar

section NFAReach

variable {α σ : Type*}

/-- Multistep transition relation `q --w--> q'` of an `NFA` (Section 2, `s:notation`,
`main.tex:234-241`), expressed directly via Mathlib's `NFA.evalFrom`. -/
def nfaReaches (A : NFA α σ) (q : σ) (w : List α) (q' : σ) : Prop :=
  q' ∈ A.evalFrom {q} w

/-- `nfaReaches` characterizes membership in `A.evalFrom {q} w`. -/
theorem nfaReaches_iff {A : NFA α σ} {q q' : σ} {w : List α} :
    nfaReaches A q w q' ↔ q' ∈ A.evalFrom {q} w := by
  rfl

@[simp]
theorem nfaReaches_nil_iff {A : NFA α σ} {q q' : σ} :
    nfaReaches A q [] q' ↔ q' = q := by
  simp [nfaReaches]

theorem nfaReaches_refl (A : NFA α σ) (q : σ) : nfaReaches A q [] q := by
  simp [nfaReaches]

@[simp]
theorem nfaReaches_singleton_iff {A : NFA α σ} {q q' : σ} {a : α} :
    nfaReaches A q [a] q' ↔ q' ∈ A.step q a := by
  simp [nfaReaches]

theorem nfaReaches_cons_iff {A : NFA α σ} {q q' : σ} {a : α} {w : List α} :
    nfaReaches A q (a :: w) q' ↔ ∃ q'' ∈ A.step q a, nfaReaches A q'' w q' := by
  rw [nfaReaches, NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
  rfl

theorem nfaReaches_append_iff {A : NFA α σ} {q q' : σ} {u v : List α} :
    nfaReaches A q (u ++ v) q' ↔ ∃ q'', nfaReaches A q u q'' ∧ nfaReaches A q'' v q' := by
  rw [nfaReaches, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
  rfl

theorem nfaReaches_pair_iff {A : NFA α σ} {q q' : σ} {a b : α} :
    nfaReaches A q [a, b] q' ↔ ∃ q'', q'' ∈ A.step q a ∧ q' ∈ A.step q'' b := by
  rw [nfaReaches_cons_iff]
  simp only [nfaReaches_singleton_iff]

theorem mem_accepts_iff_nfaReaches {A : NFA α σ} {w : List α} :
    w ∈ A.accepts ↔ ∃ q₀ ∈ A.start, ∃ qf ∈ A.accept, nfaReaches A q₀ w qf := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨qf, hqf, hev⟩
    obtain ⟨q₀, hq₀, h⟩ := NFA.mem_evalFrom_iff_exists.mp hev
    exact ⟨q₀, hq₀, qf, hqf, h⟩
  · rintro ⟨q₀, hq₀, qf, hqf, h⟩
    exact ⟨qf, hqf, NFA.mem_evalFrom_iff_exists.mpr ⟨q₀, hq₀, h⟩⟩

/-- Monotonicity of `nfaReaches` with respect to transition-relation inclusion. -/
theorem nfaReaches_mono {A B : NFA α σ} (hstep : ∀ q a q', q' ∈ A.step q a → q' ∈ B.step q a)
    {q q' : σ} {w : List α} (h : nfaReaches A q w q') :
    nfaReaches B q w q' := by
  induction w generalizing q with
  | nil =>
    rw [nfaReaches_nil_iff] at h ⊢
    exact h
  | cons a w ih =>
    rw [nfaReaches_cons_iff] at h ⊢
    obtain ⟨q'', hq'', hw⟩ := h
    exact ⟨q'', hstep q a q'' hq'', ih hw⟩

/-- Monotonicity of `NFA.accepts` when start and accept sets match and transitions grow. -/
theorem nfa_accepts_mono {A B : NFA α σ} (hstart : A.start ⊆ B.start)
    (haccept : A.accept ⊆ B.accept)
    (hstep : ∀ q a q', q' ∈ A.step q a → q' ∈ B.step q a) :
    A.accepts ≤ B.accepts := by
  intro w hw
  obtain ⟨q₀, hq₀, qf, hqf, hpath⟩ := mem_accepts_iff_nfaReaches.mp hw
  exact mem_accepts_iff_nfaReaches.mpr
    ⟨q₀, hstart hq₀, qf, haccept hqf, nfaReaches_mono hstep hpath⟩

end NFAReach

section SaturationDefs

variable {T Q : Type*}

/-- Build an `NFA` over `Symbol T g.NT` from a transition relation `δ` and the start/accept
sets of a base automaton `A`. -/
def mkNFAWithStep {g : ContextFreeGrammar T} (A : NFA (Symbol T g.NT) Q)
    (δ : Q → Symbol T g.NT → Set Q) : NFA (Symbol T g.NT) Q where
  step := δ
  start := A.start
  accept := A.accept

@[simp]
theorem mkNFAWithStep_step {g : ContextFreeGrammar T} (A : NFA (Symbol T g.NT) Q)
    (δ : Q → Symbol T g.NT → Set Q) : (mkNFAWithStep A δ).step = δ := by
  rfl

@[simp]
theorem mkNFAWithStep_start {g : ContextFreeGrammar T} (A : NFA (Symbol T g.NT) Q)
    (δ : Q → Symbol T g.NT → Set Q) : (mkNFAWithStep A δ).start = A.start := by
  rfl

@[simp]
theorem mkNFAWithStep_accept {g : ContextFreeGrammar T} (A : NFA (Symbol T g.NT) Q)
    (δ : Q → Symbol T g.NT → Set Q) : (mkNFAWithStep A δ).accept = A.accept := by
  rfl

/-- A transition relation `δ` on states `Q` is saturated with respect to `g` (Section 3,
`s:prestar`, `main.tex:259-265`) if whenever `A → β ∈ g.rules` and `q --β--> q'` under `δ`,
the transition `(q, A, q')` is in `δ`. -/
def IsSaturated (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q)
    (δ : Q → Symbol T g.NT → Set Q) : Prop :=
  ∀ r ∈ g.rules, ∀ q q', nfaReaches (mkNFAWithStep A δ) q r.output q' →
    q' ∈ δ q (.nonterminal r.input)

/-- Characterization of `IsSaturated`. -/
theorem isSaturated_iff {g : ContextFreeGrammar T} {A : NFA (Symbol T g.NT) Q}
    {δ : Q → Symbol T g.NT → Set Q} :
    IsSaturated g A δ ↔
      ∀ r ∈ g.rules, ∀ q q', nfaReaches (mkNFAWithStep A δ) q r.output q' →
        q' ∈ δ q (.nonterminal r.input) := by
  rfl

mutual
  /-- Single transition `(q, a, q')` in the saturated automaton `A_{pre*}` (Section 3,
  `s:prestar`, `main.tex:256-265`). -/
  inductive PrestarStep (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q) :
      Q → Symbol T g.NT → Q → Prop
    | base {q a q'} : q' ∈ A.step q a → PrestarStep g A q a q'
    | saturate {r : ContextFreeRule T g.NT} {q q'} :
        r ∈ g.rules → PrestarPath g A q r.output q' →
        PrestarStep g A q (.nonterminal r.input) q'

  /-- Multistep path `q --w--> q'` in the saturated automaton `A_{pre*}`. -/
  inductive PrestarPath (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q) :
      Q → List (Symbol T g.NT) → Q → Prop
    | nil (q : Q) : PrestarPath g A q [] q
    | cons {q q'' q' a w} :
        PrestarStep g A q a q'' → PrestarPath g A q'' w q' →
        PrestarPath g A q (a :: w) q'
end

/-- The saturated automaton `A_{pre*}` of Section 3 (`s:prestar`, `main.tex:256-265`). -/
def prestarNFA (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q) :
    NFA (Symbol T g.NT) Q where
  step q a := { q' | PrestarStep g A q a q' }
  start := A.start
  accept := A.accept

@[simp]
theorem prestarNFA_step (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q) :
    (prestarNFA g A).step = fun q a => { q' | PrestarStep g A q a q' } := by
  rfl

@[simp]
theorem prestarNFA_start (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q) :
    (prestarNFA g A).start = A.start := by
  rfl

@[simp]
theorem prestarNFA_accept (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q) :
    (prestarNFA g A).accept = A.accept := by
  rfl

/-- `PrestarPath` agrees identically with `nfaReaches (prestarNFA g A)`. -/
theorem prestarPath_iff_nfaReaches {g : ContextFreeGrammar T} {A : NFA (Symbol T g.NT) Q}
    {q q' : Q} {w : List (Symbol T g.NT)} :
    PrestarPath g A q w q' ↔ nfaReaches (prestarNFA g A) q w q' := by
  constructor
  · intro h
    exact @PrestarPath.rec T Q g A
      (fun q a q' _ => q' ∈ (prestarNFA g A).step q a)
      (fun q w q' _ => nfaReaches (prestarNFA g A) q w q')
      (fun hb => PrestarStep.base hb)
      (fun hr hp _ => PrestarStep.saturate hr hp)
      (fun q => nfaReaches_refl _ q)
      (fun _ _ ihs ihp => nfaReaches_cons_iff.mpr ⟨_, ihs, ihp⟩)
      q w q' h
  · intro h
    induction w generalizing q with
    | nil =>
      rw [nfaReaches_nil_iff] at h
      subst h
      exact PrestarPath.nil _
    | cons a w ih =>
      rw [nfaReaches_cons_iff] at h
      obtain ⟨q'', hs, hw⟩ := h
      exact PrestarPath.cons hs (ih hw)

/-- `prestarNFA g A` extends `A`'s transition relation. -/
theorem step_subset_prestarNFA (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q)
    {q q' : Q} {a : Symbol T g.NT} (h : q' ∈ A.step q a) :
    q' ∈ (prestarNFA g A).step q a :=
  PrestarStep.base h

/-- `prestarNFA g A` is closed under the saturation rule. -/
theorem isSaturated_prestarNFA (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q) :
    IsSaturated g A (prestarNFA g A).step := by
  intro r hr q q' hpath
  exact PrestarStep.saturate hr (prestarPath_iff_nfaReaches.mpr hpath)

/-- `prestarNFA g A` has the smallest transition relation extending `A.step` and closed under
the saturation rule (minimality, `main.tex:440-442`). -/
theorem prestarStep_minimal {g : ContextFreeGrammar T} {A : NFA (Symbol T g.NT) Q}
    {δ : Q → Symbol T g.NT → Set Q}
    (hbase : ∀ q a q', q' ∈ A.step q a → q' ∈ δ q a)
    (hsat : IsSaturated g A δ) :
    (∀ q a q', PrestarStep g A q a q' → q' ∈ δ q a) ∧
    (∀ q w q', PrestarPath g A q w q' → nfaReaches (mkNFAWithStep A δ) q w q') := by
  refine ⟨fun q a q' h => ?_, fun q w q' h => ?_⟩
  · exact @PrestarStep.rec T Q g A
      (fun q a q' _ => q' ∈ δ q a)
      (fun q w q' _ => nfaReaches (mkNFAWithStep A δ) q w q')
      (fun h => hbase _ _ _ h)
      (fun hr _ ih => hsat _ hr _ _ ih)
      (fun q => nfaReaches_refl _ q)
      (fun _ _ ihs ihp => nfaReaches_cons_iff.mpr ⟨_, ihs, ihp⟩)
      q a q' h
  · exact @PrestarPath.rec T Q g A
      (fun q a q' _ => q' ∈ δ q a)
      (fun q w q' _ => nfaReaches (mkNFAWithStep A δ) q w q')
      (fun h => hbase _ _ _ h)
      (fun hr _ ih => hsat _ hr _ _ ih)
      (fun q => nfaReaches_refl _ q)
      (fun _ _ ihs ihp => nfaReaches_cons_iff.mpr ⟨_, ihs, ihp⟩)
      q w q' h

/-- Any terminal transition in `prestarNFA g A` already belongs to `A` (`main.tex:266-267`,
`main.tex:423-425`). -/
theorem prestarStep_terminal_iff {g : ContextFreeGrammar T} {A : NFA (Symbol T g.NT) Q}
    {q q' : Q} {a : T} :
    PrestarStep g A q (.terminal a) q' ↔ q' ∈ A.step q (.terminal a) := by
  constructor
  · intro h
    cases h with
    | base hb => exact hb
  · exact PrestarStep.base

/-- Every newly added transition in `prestarNFA g A` is labelled by the left-hand side of
some rule in `g.rules`. -/
theorem prestarStep_mem_or_lhs {g : ContextFreeGrammar T} {A : NFA (Symbol T g.NT) Q}
    {q q' : Q} {a : Symbol T g.NT} (h : PrestarStep g A q a q') :
    q' ∈ A.step q a ∨ ∃ r ∈ g.rules, a = .nonterminal r.input := by
  cases h with
  | base hb => exact Or.inl hb
  | saturate hr _ => exact Or.inr ⟨_, hr, rfl⟩

/-- One step of single-transition saturation (Section 3, `main.tex:259-265`, `327-347`):
`δ₂` is obtained from `δ₁` by adding a single transition `(q, A, q')` licensed by a rule
`A → β ∈ g.rules` with `q --β--> q'` in `δ₁`. -/
def SingleSatAddition (g : ContextFreeGrammar T) (A : NFA (Symbol T g.NT) Q)
    (δ₁ δ₂ : Q → Symbol T g.NT → Set Q) : Prop :=
  ∃ r ∈ g.rules, ∃ q q',
    nfaReaches (mkNFAWithStep A δ₁) q r.output q' ∧
    q' ∉ δ₁ q (.nonterminal r.input) ∧
    ∀ s x t, t ∈ δ₂ s x ↔ t ∈ δ₁ s x ∨ (s = q ∧ x = .nonterminal r.input ∧ t = q')

/-- Characterization of `SingleSatAddition`. -/
theorem singleSatAddition_iff {g : ContextFreeGrammar T} {A : NFA (Symbol T g.NT) Q}
    {δ₁ δ₂ : Q → Symbol T g.NT → Set Q} :
    SingleSatAddition g A δ₁ δ₂ ↔
      ∃ r ∈ g.rules, ∃ q q',
        nfaReaches (mkNFAWithStep A δ₁) q r.output q' ∧
        q' ∉ δ₁ q (.nonterminal r.input) ∧
        ∀ s x t, t ∈ δ₂ s x ↔ t ∈ δ₁ s x ∨ (s = q ∧ x = .nonterminal r.input ∧ t = q') := by
  rfl

end SaturationDefs

section ExtendedCNF

variable {T : Type*}

/-- A context-free rule is in extended Chomsky normal form (Section 4, `s:impl`,
`main.tex:378-380`) if it has one of the four forms `A → BC`, `A → a`, `A → B`, or `A → ε`. -/
def IsExtendedCNFRule {N : Type*} (r : ContextFreeRule T N) : Prop :=
  r.output = [] ∨
  (∃ a : T, r.output = [.terminal a]) ∨
  (∃ B : N, r.output = [.nonterminal B]) ∨
  (∃ B C : N, r.output = [.nonterminal B, .nonterminal C])

/-- Characterization of `IsExtendedCNFRule`. -/
theorem isExtendedCNFRule_iff {N : Type*} {r : ContextFreeRule T N} :
    IsExtendedCNFRule r ↔
      r.output = [] ∨
      (∃ a : T, r.output = [.terminal a]) ∨
      (∃ B : N, r.output = [.nonterminal B]) ∨
      (∃ B C : N, r.output = [.nonterminal B, .nonterminal C]) := by
  rfl

/-- A context-free grammar is in extended Chomsky normal form if every production is in
extended Chomsky normal form (`main.tex:378-380`). -/
def IsExtendedCNF (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, IsExtendedCNFRule r

/-- Characterization of `IsExtendedCNF`. -/
theorem isExtendedCNF_iff {g : ContextFreeGrammar T} :
    IsExtendedCNF g ↔ ∀ r ∈ g.rules, IsExtendedCNFRule r := by
  rfl

/-- Every extended CNF rule has right-hand side length at most 2. -/
theorem IsExtendedCNFRule.output_length_le_two {N : Type*} {r : ContextFreeRule T N}
    (hr : IsExtendedCNFRule r) : r.output.length ≤ 2 := by
  rcases hr with h | ⟨a, h⟩ | ⟨B, h⟩ | ⟨B, C, h⟩ <;> simp [h]

end ExtendedCNF

section ParseTrees

variable {T : Type*}

mutual
  /-- Genuine parse tree for a context-free grammar `g`, rooted at a symbol `s : Symbol T g.NT`
  (used in Section 5 for unambiguity `main.tex:531-535`, parsing `main.tex:548-558`, useful
  variables `main.tex:561-563`, and finiteness `main.tex:594-598`). -/
  inductive ParseTree (g : ContextFreeGrammar T) : Symbol T g.NT → Type _
    | leaf (a : T) : ParseTree g (.terminal a)
    | node (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
        (children : ParseForest g r.output) : ParseTree g (.nonterminal r.input)

  /-- Ordered list of parse trees whose roots match a sentential form `w`. -/
  inductive ParseForest (g : ContextFreeGrammar T) : List (Symbol T g.NT) → Type _
    | nil : ParseForest g []
    | cons {s : Symbol T g.NT} {w : List (Symbol T g.NT)} :
        ParseTree g s → ParseForest g w → ParseForest g (s :: w)
end

mutual
  /-- Terminal word yielded by a parse tree. -/
  def ParseTree.yield {g : ContextFreeGrammar T} :
      {s : Symbol T g.NT} → ParseTree g s → List T
    | _, .leaf a => [a]
    | _, .node _ _ cs => cs.yield

  /-- Terminal word yielded by a parse forest. -/
  def ParseForest.yield {g : ContextFreeGrammar T} :
      {w : List (Symbol T g.NT)} → ParseForest g w → List T
    | _, .nil => []
    | _, .cons t fs => t.yield ++ fs.yield
end

mutual
  /-- Number of nodes in a parse tree (at least 1). -/
  def ParseTree.size {g : ContextFreeGrammar T} :
      {s : Symbol T g.NT} → ParseTree g s → ℕ
    | _, .leaf _ => 1
    | _, .node _ _ cs => 1 + cs.size

  /-- Total number of nodes in a parse forest. -/
  def ParseForest.size {g : ContextFreeGrammar T} :
      {w : List (Symbol T g.NT)} → ParseForest g w → ℕ
    | _, .nil => 0
    | _, .cons t fs => t.size + fs.size
end

@[simp]
theorem ParseTree.yield_leaf {g : ContextFreeGrammar T} (a : T) :
    (ParseTree.leaf (g := g) a).yield = [a] := by
  rfl

@[simp]
theorem ParseTree.yield_node {g : ContextFreeGrammar T} (r : ContextFreeRule T g.NT)
    (hr : r ∈ g.rules) (cs : ParseForest g r.output) :
    (ParseTree.node r hr cs).yield = cs.yield := by
  rfl

@[simp]
theorem ParseForest.yield_nil {g : ContextFreeGrammar T} :
    (ParseForest.nil (g := g)).yield = [] := by
  rfl

@[simp]
theorem ParseForest.yield_cons {g : ContextFreeGrammar T} {s : Symbol T g.NT}
    {w : List (Symbol T g.NT)} (t : ParseTree g s) (fs : ParseForest g w) :
    (ParseForest.cons t fs).yield = t.yield ++ fs.yield := by
  rfl

@[simp]
theorem ParseTree.size_leaf {g : ContextFreeGrammar T} (a : T) :
    (ParseTree.leaf (g := g) a).size = 1 := by
  rfl

@[simp]
theorem ParseTree.size_node {g : ContextFreeGrammar T} (r : ContextFreeRule T g.NT)
    (hr : r ∈ g.rules) (cs : ParseForest g r.output) :
    (ParseTree.node r hr cs).size = 1 + cs.size := by
  rfl

@[simp]
theorem ParseForest.size_nil {g : ContextFreeGrammar T} :
    (ParseForest.nil (g := g)).size = 0 := by
  rfl

@[simp]
theorem ParseForest.size_cons {g : ContextFreeGrammar T} {s : Symbol T g.NT}
    {w : List (Symbol T g.NT)} (t : ParseTree g s) (fs : ParseForest g w) :
    (ParseForest.cons t fs).size = t.size + fs.size := by
  rfl

/-- Concatenate two parse forests. -/
def ParseForest.append {g : ContextFreeGrammar T} :
    {u v : List (Symbol T g.NT)} → ParseForest g u → ParseForest g v → ParseForest g (u ++ v)
  | [], _, .nil, f₂ => f₂
  | _ :: _, _, .cons t f₁, f₂ => .cons t (f₁.append f₂)

@[simp]
theorem ParseForest.yield_append {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    (f₁ : ParseForest g u) (f₂ : ParseForest g v) :
    (f₁.append f₂).yield = f₁.yield ++ f₂.yield := by
  induction u with
  | nil =>
    cases f₁
    rfl
  | cons s u ih =>
    cases f₁ with
    | cons t f₁ =>
      simp [ParseForest.append, ih, List.append_assoc]

@[simp]
theorem ParseForest.size_append {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    (f₁ : ParseForest g u) (f₂ : ParseForest g v) :
    (f₁.append f₂).size = f₁.size + f₂.size := by
  induction u with
  | nil =>
    cases f₁
    simp [ParseForest.append]
  | cons s u ih =>
    cases f₁ with
    | cons t f₁ =>
      simp [ParseForest.append, ih, Nat.add_assoc]

/-- Build a parse forest of terminal leaves for any terminal word `w`. -/
def ParseForest.ofTerminals (g : ContextFreeGrammar T) :
    (w : List T) → ParseForest g (w.map .terminal)
  | [] => .nil
  | a :: w => .cons (.leaf a) (ofTerminals g w)

@[simp]
theorem ParseForest.yield_ofTerminals (g : ContextFreeGrammar T) (w : List T) :
    (ParseForest.ofTerminals g w).yield = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ofTerminals, ih]

mutual
  /-- Every parse tree yields a derivation of its terminal word. -/
  theorem ParseTree.derives_yield {g : ContextFreeGrammar T} :
      ∀ {s : Symbol T g.NT} (t : ParseTree g s), g.Derives [s] (t.yield.map .terminal)
    | _, .leaf a => ContextFreeGrammar.Derives.refl _
    | _, .node r hr cs =>
      (ContextFreeGrammar.Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩).trans
        cs.derives_yield

  /-- Every parse forest yields a derivation of its terminal word. -/
  theorem ParseForest.derives_yield {g : ContextFreeGrammar T} :
      ∀ {w : List (Symbol T g.NT)} (f : ParseForest g w), g.Derives w (f.yield.map .terminal)
    | _, .nil => ContextFreeGrammar.Derives.refl _
    | _, .cons t fs => by
      rw [ParseForest.yield_cons, List.map_append]
      exact ContextFreeGrammar.Derives.append (u := [_]) t.derives_yield fs.derives_yield
end

/-- Split a parse forest along a concatenation `u ++ v`. -/
def ParseForest.split {g : ContextFreeGrammar T} :
    ∀ {u v : List (Symbol T g.NT)}, ParseForest g (u ++ v) →
      ParseForest g u × ParseForest g v
  | [], _, f => (.nil, f)
  | _ :: _, _, .cons t f =>
    let p := ParseForest.split f
    (.cons t p.1, p.2)

@[simp]
theorem ParseForest.append_split {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    (f : ParseForest g (u ++ v)) :
    (ParseForest.split f).1.append (ParseForest.split f).2 = f := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    cases f with
    | cons t f =>
      simp [ParseForest.split, ParseForest.append, ih]

@[simp]
theorem ParseForest.split_append {g : ContextFreeGrammar T} {u v : List (Symbol T g.NT)}
    (f₁ : ParseForest g u) (f₂ : ParseForest g v) :
    ParseForest.split (f₁.append f₂) = (f₁, f₂) := by
  induction u with
  | nil =>
    cases f₁
    rfl
  | cons s u ih =>
    cases f₁ with
    | cons t f₁ =>
      simp [ParseForest.append, ParseForest.split, ih]

/-- Replace a single nonterminal leaf in a parse forest with a parse tree for that
nonterminal, realizing one grammar production step backward. -/
def ParseForest.applyRule {g : ContextFreeGrammar T} {p q : List (Symbol T g.NT)}
    (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
    (f : ParseForest g (p ++ r.output ++ q)) :
    ParseForest g (p ++ [.nonterminal r.input] ++ q) :=
  let pair₁ := ParseForest.split f
  let pair₂ := ParseForest.split pair₁.1
  (pair₂.1.append (.cons (.node r hr pair₂.2) .nil)).append pair₁.2

theorem ParseForest.yield_applyRule {g : ContextFreeGrammar T} {p q : List (Symbol T g.NT)}
    (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
    (f : ParseForest g (p ++ r.output ++ q)) :
    (ParseForest.applyRule r hr f).yield = f.yield := by
  dsimp only [ParseForest.applyRule]
  rw [ParseForest.yield_append, ParseForest.yield_append, ParseForest.yield_cons,
    ParseForest.yield_nil, List.append_nil, ParseTree.yield_node]
  have h1 : ((ParseForest.split f).1.append (ParseForest.split f).2).yield = f.yield := by
    rw [ParseForest.append_split]
  have h2 : ((ParseForest.split (ParseForest.split f).1).1.append
      (ParseForest.split (ParseForest.split f).1).2).yield =
      (ParseForest.split f).1.yield := by
    rw [ParseForest.append_split]
  rw [ParseForest.yield_append] at h1 h2
  rw [h2, h1]

theorem ParseForest.applyRule_injective {g : ContextFreeGrammar T} {p q : List (Symbol T g.NT)}
    (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) :
    Function.Injective (ParseForest.applyRule (p := p) (q := q) r hr) := by
  intro f₁ f₂ heq
  have h1 := congrArg ParseForest.split heq
  simp only [ParseForest.applyRule, ParseForest.split_append, Prod.mk.injEq] at h1
  have h2 := congrArg ParseForest.split h1.1
  simp only [ParseForest.split_append, Prod.mk.injEq] at h2
  have hnode : ParseTree.node r hr (ParseForest.split (ParseForest.split f₁).1).2 =
      ParseTree.node r hr (ParseForest.split (ParseForest.split f₂).1).2 := by
    have hc := h2.2
    injection hc
  have hcs : (ParseForest.split (ParseForest.split f₁).1).2 =
      (ParseForest.split (ParseForest.split f₂).1).2 := by
    injection hnode with _ hcs'
  have hleft : (ParseForest.split f₁).1 = (ParseForest.split f₂).1 := by
    rw [← ParseForest.append_split (ParseForest.split f₁).1,
      ← ParseForest.append_split (ParseForest.split f₂).1, h2.1, hcs]
  rw [← ParseForest.append_split f₁, ← ParseForest.append_split f₂, hleft, h1.2]

/-- Every derivation `u ⇒* w` (with `w` a terminal word) is witnessed by a parse forest
rooted at `u` with yield `w`. -/
theorem exists_parseForest_of_derives {g : ContextFreeGrammar T}
    {u : List (Symbol T g.NT)} {w : List T}
    (h : g.Derives u (w.map .terminal)) :
    ∃ f : ParseForest g u, f.yield = w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨ParseForest.ofTerminals g w, ParseForest.yield_ofTerminals g w⟩
  | head hp _ ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    exact ⟨ParseForest.applyRule r hr f, by rw [ParseForest.yield_applyRule, hf]⟩

/-- A derivation `[s] ⇒* w` (with `w` a terminal word) exists iff there is a parse tree
rooted at `s` with yield `w`. -/
theorem derives_singleton_iff_exists_parseTree {g : ContextFreeGrammar T}
    {s : Symbol T g.NT} {w : List T} :
    g.Derives [s] (w.map .terminal) ↔ ∃ t : ParseTree g s, t.yield = w := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_parseForest_of_derives h
    cases f with
    | cons t fs =>
      cases fs with
      | nil =>
        refine ⟨t, ?_⟩
        simpa using hf
  · rintro ⟨t, rfl⟩
    exact t.derives_yield

/-- A context-free grammar `g` is unambiguous (Section 5, `main.tex:531-535`) if every
word `w ∈ L(g)` has a unique parse tree rooted at `g.initial`. -/
def IsUnambiguous (g : ContextFreeGrammar T) : Prop :=
  ∀ w : List T, ∀ t₁ t₂ : ParseTree g (.nonterminal g.initial),
    t₁.yield = w → t₂.yield = w → t₁ = t₂

/-- Characterization of `IsUnambiguous`. -/
theorem isUnambiguous_iff {g : ContextFreeGrammar T} :
    IsUnambiguous g ↔
      ∀ w : List T, ∀ t₁ t₂ : ParseTree g (.nonterminal g.initial),
        t₁.yield = w → t₂.yield = w → t₁ = t₂ := by
  rfl

end ParseTrees

section VariablePredicates

variable {T : Type*}

/-- A variable `A` is productive if it derives some terminal word `w' ∈ T*` (Section 5,
`main.tex:565-566`). -/
def IsProductive (g : ContextFreeGrammar T) (A : g.NT) : Prop :=
  ∃ w' : List T, g.Derives [.nonterminal A] (w'.map .terminal)

/-- Characterization of `IsProductive`. -/
theorem isProductive_iff {g : ContextFreeGrammar T} {A : g.NT} :
    IsProductive g A ↔ ∃ w' : List T, g.Derives [.nonterminal A] (w'.map .terminal) := by
  rfl

/-- A variable `A` is reachable (in the sense of Section 5, `main.tex:566-567`) if there
exist terminal strings `w₁, w₂ ∈ T*` such that `S ⇒* w₁ A w₂`. -/
def IsReachable (g : ContextFreeGrammar T) (A : g.NT) : Prop :=
  ∃ w₁ w₂ : List T, g.Derives [.nonterminal g.initial]
    (w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal)

/-- Characterization of `IsReachable`. -/
theorem isReachable_iff {g : ContextFreeGrammar T} {A : g.NT} :
    IsReachable g A ↔
      ∃ w₁ w₂ : List T, g.Derives [.nonterminal g.initial]
        (w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal) := by
  rfl

/-- A variable `A` is useful if it occurs in a derivation `S ⇒* w₁ A w₂ ⇒* w` of some
word `w ∈ L(g)` with `w₁, w₂ ∈ T*` (Section 5, `main.tex:561-563`). -/
def IsUseful (g : ContextFreeGrammar T) (A : g.NT) : Prop :=
  ∃ w₁ w₂ w : List T,
    g.Derives [.nonterminal g.initial]
      (w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal) ∧
    g.Derives (w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal) (w.map .terminal)

/-- Characterization of `IsUseful`. -/
theorem isUseful_iff {g : ContextFreeGrammar T} {A : g.NT} :
    IsUseful g A ↔
      ∃ w₁ w₂ w : List T,
        g.Derives [.nonterminal g.initial]
          (w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal) ∧
        g.Derives (w₁.map .terminal ++ [.nonterminal A] ++ w₂.map .terminal) (w.map .terminal) := by
  rfl

/-- A variable `A` is nullable if `A ⇒* ε` (Section 5, `main.tex:608-609`). -/
def IsNullable (g : ContextFreeGrammar T) (A : g.NT) : Prop :=
  g.Derives [.nonterminal A] []

/-- Characterization of `IsNullable`. -/
theorem isNullable_iff {g : ContextFreeGrammar T} {A : g.NT} :
    IsNullable g A ↔ g.Derives [.nonterminal A] [] := by
  rfl

/-- The language `T*` embedded into `(V ∪ T)*`. -/
def terminalStarLang (g : ContextFreeGrammar T) : Language (Symbol T g.NT) :=
  Language.map Symbol.terminal (⊤ : Language T)

/-- Membership in `terminalStarLang g`. -/
theorem mem_terminalStarLang_iff {g : ContextFreeGrammar T} {α : List (Symbol T g.NT)} :
    α ∈ terminalStarLang g ↔ ∃ w : List T, w.map .terminal = α := by
  change α ∈ (List.map Symbol.terminal) '' (⊤ : Set (List T)) ↔ _
  simp

end VariablePredicates

end Papers.arxiv_2410_19386
