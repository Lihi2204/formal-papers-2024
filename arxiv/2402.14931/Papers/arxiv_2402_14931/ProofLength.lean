module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. R. Emamy-K. and Gustavo A. Meléndez Ríos,
"Notes on a short-cut to the proof of the M_3-N_5 Theorem", arXiv:2402.14931 (v1),
https://arxiv.org/abs/2402.14931v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Order.FreeLattice.Basic
public import PaperLib.Order.Lattice.ForbiddenSublattice

/-!
# Comparing Proof Lengths: Proof Count and Proof Poset Methods

Formalization of Sections 3 and 4 of M. R. Emamy-K. and Gustavo A. Meléndez Ríos,
*Notes on a short-cut to the proof of the $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem*
(`arXiv:2402.14931v1`).

Given three elements `d, e, f` in a modular lattice `L`, Birkhoff's $\mathbf{M}_3$ diamond
construction sets `p = birkhoffBot d e f`, `q = birkhoffTop d e f`, `u = birkhoffAtom₁ d e f`,
and `v = birkhoffAtom₂ d e f`. Section 3 gives three equational derivations of the key identity
`u ⊓ v = p` (the classical proof from Davey–Priestley and Burris–Sankappanavar and two shortcuts),
and Section 4 introduces two quantitative proof-length comparison methods:

1. **Proof Count Method**: syntactic counting of display lines, variable
   occurrences, binary lattice operation symbols, explicit grouping symbols, equal signs, and total
   symbols on grouped lattice expression ASTs (`GroupedLatticeExpr`, `DisplayEquationalProof`),
   coupled with semantic soundness (`DisplayEquationalProof.IsSound`) in every modular lattice.
2. **Proof Poset Method**: single-redex equational decomposition (`RootRuleStep`, `SingleRuleStep`,
   `DecomposedProof`) over `LatticeTerm M3ProofVar` using lattice axioms `L1`–`L4`, five combined
   modular-commutativity laws `M`, `M1`–`M4`, definitional unfolding/folding of `p` and `q`, and
   Connecting Lemma order steps certified via Whitman's decision procedure `LatticeTerm.wLe`,
   realizing each decomposed proof as a finite bounded chain poset `DecomposedProof.Poset`.

## Main declarations

- `M3ProofVar`, `M3ProofVar.eval`: seven-variable alphabet `{d, e, f, p, q, u, v}` and its
  canonical evaluation in any lattice onto `d, e, f`, `birkhoffBot`, `birkhoffTop`,
  `birkhoffAtom₁`, and `birkhoffAtom₂`.
- `GroupedLatticeExpr`, `DisplayEquationalProof`, `DisplayEquationalProof.IsSound`,
  `DisplayEquationalProof.IsSound.u_inf_v_eq_p`: grouped lattice expression ASTs, display
  equational proof metrics (`lineCount`, `varCount`, `opCount`, `groupingCount`, `eqCount`,
  `symbolTotal`), and universal modular-lattice soundness.
- `displayProof1`, `displayProof2`, `displayProof3`, `displayProof1_isSound`,
  `displayProof2_isSound`, `displayProof3_isSound`, `displayProof1_counts`,
  `displayProof2_counts`, `displayProof3_counts`, `displayProof_symbolTotal_comparison`: the three
  display proofs of `u ⊓ v = p`, their modular-lattice soundness, and exact symbol counts.
- `modular_comb_m`, `modular_comb_m1`, `modular_comb_m2`, `modular_comb_m3`, `modular_comb_m4`:
  the five modular-law/commutativity combinations over any modular lattice.
- `pDefTerm`, `qDefTerm`, `topProofTerm`, `m3Expand`, `eval_m3Expand`, `BasicProofRule`,
  `RootRuleStep`, `SingleRuleStep`, `SingleRuleStep.eval_eq`: basic rewrite rules and their
  universal semantic soundness across all modular lattices.
- `ChainValid`, `DecomposedProof`, `DecomposedProof.Poset`, `DecomposedProof.vertex`,
  `DecomposedProof.covBy_step`, `DecomposedProof.covBy_iff`,
  `DecomposedProof.singleRuleStep_step`, `DecomposedProof.singleRuleStep_of_covBy`,
  `DecomposedProof.eval_u_inf_v_eq_p`: cycle-free single-redex decomposed proofs and their
  associated finite bounded chain posets.
- `sharedDecomposedPrefix`, `decomposedProof1`, `decomposedProof2`, `decomposedProof3`,
  `displayProof1_toTerm_mem_decomposedProof1`, `displayProof2_toTerm_mem_decomposedProof2`,
  `displayProof3_toTerm_mem_decomposedProof3`, `decomposedProof_vertexCounts`,
  `decomposedProof1_ruleCounts`, `decomposedProof2_ruleCounts`, `decomposedProof3_ruleCounts`,
  `decomposedProof_modularRuleCounts`, `decomposedProof_comparison`: fully decomposed proofs,
  refinement from the display proofs, poset vertex counts, per-rule invocation counts, and
  comparison inequalities.

## Source correspondence

In M. R. Emamy-K. and Gustavo A. Meléndez Ríos,
*Notes on a short-cut to the proof of the $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem*
(`arXiv:2402.14931v1`):
- Section 3:
  - Proof 1 (`\label{dp1}`–`\label{dp9}`): `displayProof1`, `displayProof1_isSound`,
    `decomposedProof1`, `displayProof1_toTerm_mem_decomposedProof1`.
  - Proof 2 (`\label{prof1}`–`\label{prof5}`): `displayProof2`,
    `displayProof2_isSound`, `sharedDecomposedPrefix`, `decomposedProof2`,
    `displayProof2_toTerm_mem_decomposedProof2`.
  - Proof 3: `displayProof3`, `displayProof3_isSound`,
    `decomposedProof3`, `displayProof3_toTerm_mem_decomposedProof3`.
- Section 4:
  - Subsection 4.1 & Table 1: `GroupedLatticeExpr`,
    `DisplayEquationalProof`, `displayProof1_counts`, `displayProof2_counts`,
    `displayProof3_counts`, `displayProof_symbolTotal_comparison`.
  - Definition 4: `BasicProofRule`, `RootRuleStep`, `SingleRuleStep`,
    `SingleRuleStep.eval_eq`.
  - Definition 5: `modular_comb_m`, `modular_comb_m1`,
    `modular_comb_m2`, `modular_comb_m3`, `modular_comb_m4`.
  - Subsection 4.2, Table 2, & Table 3:
    `DecomposedProof`, `DecomposedProof.Poset`, `DecomposedProof.covBy_step`,
    `DecomposedProof.singleRuleStep_of_covBy`, `decomposedProof_vertexCounts`,
    `decomposedProof1_ruleCounts`, `decomposedProof2_ruleCounts`, `decomposedProof3_ruleCounts`,
    `decomposedProof_modularRuleCounts`, `decomposedProof_comparison`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

/-! ### 1. Shared Proof Variable Alphabet and Modular-Lattice Valuation -/

/-- Variables appearing in the three algebraic proofs of `u ⊓ v = p` in Birkhoff's $\mathbf{M}_3$
diamond construction (`d, e, f` are the three lattice generators; `p, q, u, v` are the defined
lower median, upper median, and first two interior elements). -/
inductive M3ProofVar : Type
  /-- First generator variable `d`. -/
  | d : M3ProofVar
  /-- Second generator variable `e`. -/
  | e : M3ProofVar
  /-- Third generator variable `f`. -/
  | f : M3ProofVar
  /-- Lower symmetric median variable `p = (d ⊓ e) ⊔ (e ⊓ f) ⊔ (f ⊓ d)`. -/
  | p : M3ProofVar
  /-- Upper symmetric median variable `q = (d ⊔ e) ⊓ (e ⊔ f) ⊓ (f ⊔ d)`. -/
  | q : M3ProofVar
  /-- First interior atom variable `u = (d ⊓ q) ⊔ p`. -/
  | u : M3ProofVar
  /-- Second interior atom variable `v = (e ⊓ q) ⊔ p`. -/
  | v : M3ProofVar

namespace M3ProofVar

/-- Numerical code (`0..6`) for `M3ProofVar`, supporting kernel-reducible decidable equality. -/
def code : M3ProofVar → ℕ
  | .d => 0 | .e => 1 | .f => 2 | .p => 3 | .q => 4 | .u => 5 | .v => 6

@[simp, grind =] lemma code_d : d.code = 0 := rfl
@[simp, grind =] lemma code_e : e.code = 1 := rfl
@[simp, grind =] lemma code_f : f.code = 2 := rfl
@[simp, grind =] lemma code_p : p.code = 3 := rfl
@[simp, grind =] lemma code_q : q.code = 4 := rfl
@[simp, grind =] lemma code_u : u.code = 5 := rfl
@[simp, grind =] lemma code_v : v.code = 6 := rfl

/-- Injectivity of `M3ProofVar.code`. -/
theorem code_injective : Function.Injective code := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

/-- Explicit kernel-reducible `DecidableEq` instance on `M3ProofVar`. -/
instance instDecidableEq : DecidableEq M3ProofVar :=
  fun a b ↦ decidable_of_iff (a.code = b.code) code_injective.eq_iff

/-- Canonical valuation of `M3ProofVar` in a lattice `L` generated by `d, e, f : L`, sending
`.p ↦ birkhoffBot d e f`, `.q ↦ birkhoffTop d e f`, `.u ↦ birkhoffAtom₁ d e f`, and
`.v ↦ birkhoffAtom₂ d e f`. -/
def eval {L : Type*} [Lattice L] (d e f : L) : M3ProofVar → L
  | .d => d
  | .e => e
  | .f => f
  | .p => birkhoffBot d e f
  | .q => birkhoffTop d e f
  | .u => birkhoffAtom₁ d e f
  | .v => birkhoffAtom₂ d e f

lemma eval_def {L : Type*} [Lattice L] (d e f : L) (x : M3ProofVar) :
    eval d e f x = match x with
      | .d => d
      | .e => e
      | .f => f
      | .p => birkhoffBot d e f
      | .q => birkhoffTop d e f
      | .u => birkhoffAtom₁ d e f
      | .v => birkhoffAtom₂ d e f := by
  cases x <;> rfl

@[simp, grind =] lemma eval_d {L : Type*} [Lattice L] (d e f : L) : eval d e f .d = d := rfl
@[simp, grind =] lemma eval_e {L : Type*} [Lattice L] (d e f : L) : eval d e f .e = e := rfl
@[simp, grind =] lemma eval_f {L : Type*} [Lattice L] (d e f : L) : eval d e f .f = f := rfl
@[simp, grind =]
lemma eval_p {L : Type*} [Lattice L] (d e f : L) : eval d e f .p = birkhoffBot d e f := rfl
@[simp, grind =]
lemma eval_q {L : Type*} [Lattice L] (d e f : L) : eval d e f .q = birkhoffTop d e f := rfl
@[simp, grind =]
lemma eval_u {L : Type*} [Lattice L] (d e f : L) : eval d e f .u = birkhoffAtom₁ d e f := rfl
@[simp, grind =]
lemma eval_v {L : Type*} [Lattice L] (d e f : L) : eval d e f .v = birkhoffAtom₂ d e f := rfl

end M3ProofVar

/-! ### 2. Grouped Lattice Expressions and Display Proof Symbol Counting -/

/-- Lattice expression syntax tree preserving explicit delimiter pairs (`(...)`, `[...]`, `{...}`)
for exact symbol counting in the proof count method. Each `group` node contributes `2` grouping
symbols, while `meet` and `join` each contribute `1` binary operation symbol and `0` delimiters. -/
inductive GroupedLatticeExpr (V : Type*) : Type _
  /-- Variable occurrence (`1` variable symbol). -/
  | var : V → GroupedLatticeExpr V
  /-- Binary meet `s ∧ t` (`1` operation symbol). -/
  | meet : GroupedLatticeExpr V → GroupedLatticeExpr V → GroupedLatticeExpr V
  /-- Binary join `s ∨ t` (`1` operation symbol). -/
  | join : GroupedLatticeExpr V → GroupedLatticeExpr V → GroupedLatticeExpr V
  /-- Explicit delimiter pair `(e)`, `[e]`, or `{e}` (`2` grouping symbols). -/
  | group : GroupedLatticeExpr V → GroupedLatticeExpr V

namespace GroupedLatticeExpr

/-- Explicit kernel-reducible equality decision procedure on `GroupedLatticeExpr V`. -/
def decEq {V : Type*} [DecidableEq V] : (a b : GroupedLatticeExpr V) → Decidable (a = b)
  | .var x, .var y => decidable_of_iff (x = y) ⟨congrArg var, fun h ↦ by injection h⟩
  | .meet a₁ a₂, .meet b₁ b₂ =>
      match decEq a₁ b₁, decEq a₂ b₂ with
      | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
      | isFalse h₁, _ => isFalse fun h ↦ by injection h with h₁' _; exact h₁ h₁'
      | _, isFalse h₂ => isFalse fun h ↦ by injection h with _ h₂'; exact h₂ h₂'
  | .join a₁ a₂, .join b₁ b₂ =>
      match decEq a₁ b₁, decEq a₂ b₂ with
      | isTrue h₁, isTrue h₂ => isTrue (h₁ ▸ h₂ ▸ rfl)
      | isFalse h₁, _ => isFalse fun h ↦ by injection h with h₁' _; exact h₁ h₁'
      | _, isFalse h₂ => isFalse fun h ↦ by injection h with _ h₂'; exact h₂ h₂'
  | .group a, .group b =>
      match decEq a b with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse fun h' ↦ by injection h' with h''; exact h h''
  | .var _, .meet _ _ | .var _, .join _ _ | .var _, .group _
  | .meet _ _, .var _ | .meet _ _, .join _ _ | .meet _ _, .group _
  | .join _ _, .var _ | .join _ _, .meet _ _ | .join _ _, .group _
  | .group _, .var _ | .group _, .meet _ _ | .group _, .join _ _ => isFalse nofun

/-- Kernel-reducible `DecidableEq` instance on `GroupedLatticeExpr V`. -/
instance instDecidableEq {V : Type*} [DecidableEq V] : DecidableEq (GroupedLatticeExpr V) := decEq

section MetricsAndEval

variable {V : Type*}

/-- Semantic evaluation of a `GroupedLatticeExpr V` in a lattice `L` under `ν : V → L`. -/
def eval {L : Type*} [Lattice L] (ν : V → L) : GroupedLatticeExpr V → L
  | .var x => ν x
  | .meet a b => a.eval ν ⊓ b.eval ν
  | .join a b => a.eval ν ⊔ b.eval ν
  | .group a => a.eval ν

lemma eval_def {L : Type*} [Lattice L] (ν : V → L) (e : GroupedLatticeExpr V) :
    e.eval ν = match e with
      | .var x => ν x
      | .meet a b => a.eval ν ⊓ b.eval ν
      | .join a b => a.eval ν ⊔ b.eval ν
      | .group a => a.eval ν := by cases e <;> rfl

@[simp, grind =]
lemma eval_var {L : Type*} [Lattice L] (ν : V → L) (x : V) : (var x).eval ν = ν x := rfl
@[simp, grind =]
lemma eval_meet {L : Type*} [Lattice L] (ν : V → L) (a b : GroupedLatticeExpr V) :
    (meet a b).eval ν = a.eval ν ⊓ b.eval ν := rfl
@[simp, grind =]
lemma eval_join {L : Type*} [Lattice L] (ν : V → L) (a b : GroupedLatticeExpr V) :
    (join a b).eval ν = a.eval ν ⊔ b.eval ν := rfl
@[simp, grind =]
lemma eval_group {L : Type*} [Lattice L] (ν : V → L) (a : GroupedLatticeExpr V) :
    (group a).eval ν = a.eval ν := rfl

/-- Underlying delimiter-free `LatticeTerm V` obtained by erasing `group` nodes. -/
def toTerm : GroupedLatticeExpr V → LatticeTerm V
  | .var x => .var x
  | .meet a b => (a.toTerm).inf (b.toTerm)
  | .join a b => (a.toTerm).sup (b.toTerm)
  | .group a => a.toTerm

lemma toTerm_def (e : GroupedLatticeExpr V) :
    e.toTerm = match e with
      | .var x => .var x
      | .meet a b => (a.toTerm).inf (b.toTerm)
      | .join a b => (a.toTerm).sup (b.toTerm)
      | .group a => a.toTerm := by cases e <;> rfl

@[simp, grind =] lemma toTerm_var (x : V) : (var x).toTerm = .var x := rfl
@[simp, grind =] lemma toTerm_meet (a b : GroupedLatticeExpr V) :
    (meet a b).toTerm = (a.toTerm).inf (b.toTerm) := rfl
@[simp, grind =] lemma toTerm_join (a b : GroupedLatticeExpr V) :
    (join a b).toTerm = (a.toTerm).sup (b.toTerm) := rfl
@[simp, grind =] lemma toTerm_group (a : GroupedLatticeExpr V) :
    (group a).toTerm = a.toTerm := rfl

/-- Erasing grouping delimiters preserves lattice evaluation. -/
@[simp, grind =]
theorem eval_toTerm {L : Type*} [Lattice L] (ν : V → L) (e : GroupedLatticeExpr V) :
    e.toTerm.eval ν = e.eval ν := by
  induction e with
  | var x => rfl
  | meet a b iha ihb => simp [iha, ihb]
  | join a b iha ihb => simp [iha, ihb]
  | group a iha => exact iha

/-- Number of variable occurrences in a grouped lattice expression. -/
def varCount : GroupedLatticeExpr V → ℕ
  | .var _ => 1
  | .meet a b => a.varCount + b.varCount
  | .join a b => a.varCount + b.varCount
  | .group a => a.varCount

lemma varCount_def (e : GroupedLatticeExpr V) :
    e.varCount = match e with
      | .var _ => 1
      | .meet a b => a.varCount + b.varCount
      | .join a b => a.varCount + b.varCount
      | .group a => a.varCount := by cases e <;> rfl

@[simp, grind =] lemma varCount_var (x : V) : (var x).varCount = 1 := rfl
@[simp, grind =] lemma varCount_meet (a b : GroupedLatticeExpr V) :
    (meet a b).varCount = a.varCount + b.varCount := rfl
@[simp, grind =] lemma varCount_join (a b : GroupedLatticeExpr V) :
    (join a b).varCount = a.varCount + b.varCount := rfl
@[simp, grind =] lemma varCount_group (a : GroupedLatticeExpr V) :
    (group a).varCount = a.varCount := rfl

/-- Number of binary lattice operation symbols (`∧` and `∨`) in a grouped lattice expression. -/
def opCount : GroupedLatticeExpr V → ℕ
  | .var _ => 0
  | .meet a b => a.opCount + b.opCount + 1
  | .join a b => a.opCount + b.opCount + 1
  | .group a => a.opCount

lemma opCount_def (e : GroupedLatticeExpr V) :
    e.opCount = match e with
      | .var _ => 0
      | .meet a b => a.opCount + b.opCount + 1
      | .join a b => a.opCount + b.opCount + 1
      | .group a => a.opCount := by cases e <;> rfl

@[simp, grind =] lemma opCount_var (x : V) : (var x).opCount = 0 := rfl
@[simp, grind =] lemma opCount_meet (a b : GroupedLatticeExpr V) :
    (meet a b).opCount = a.opCount + b.opCount + 1 := rfl
@[simp, grind =] lemma opCount_join (a b : GroupedLatticeExpr V) :
    (join a b).opCount = a.opCount + b.opCount + 1 := rfl
@[simp, grind =] lemma opCount_group (a : GroupedLatticeExpr V) :
    (group a).opCount = a.opCount := rfl

/-- Number of explicit grouping delimiter characters (`(`, `)`, `[`, `]`, `{`, `}`) in a grouped
lattice expression, counting `+ 2` per `group` node. -/
def groupingCount : GroupedLatticeExpr V → ℕ
  | .var _ => 0
  | .meet a b => a.groupingCount + b.groupingCount
  | .join a b => a.groupingCount + b.groupingCount
  | .group a => a.groupingCount + 2

lemma groupingCount_def (e : GroupedLatticeExpr V) :
    e.groupingCount = match e with
      | .var _ => 0
      | .meet a b => a.groupingCount + b.groupingCount
      | .join a b => a.groupingCount + b.groupingCount
      | .group a => a.groupingCount + 2 := by cases e <;> rfl

@[simp, grind =] lemma groupingCount_var (x : V) : (var x).groupingCount = 0 := rfl
@[simp, grind =] lemma groupingCount_meet (a b : GroupedLatticeExpr V) :
    (meet a b).groupingCount = a.groupingCount + b.groupingCount := rfl
@[simp, grind =] lemma groupingCount_join (a b : GroupedLatticeExpr V) :
    (join a b).groupingCount = a.groupingCount + b.groupingCount := rfl
@[simp, grind =] lemma groupingCount_group (a : GroupedLatticeExpr V) :
    (group a).groupingCount = a.groupingCount + 2 := rfl

end MetricsAndEval

end GroupedLatticeExpr

/-- Multi-line aligned equational proof `lhs = E₁₁ = ... / = E₂₁ = ... / ...` over grouped lattice
expressions, modeling display-style algebraic derivations in the proof count method. -/
@[ext]
structure DisplayEquationalProof (V : Type*) where
  /-- Initial left-hand side expression prior to the first `=` on line 1. -/
  lhs : GroupedLatticeExpr V
  /-- Display lines; each entry lists the right-hand side expressions following `=` on that line. -/
  lines : List (List (GroupedLatticeExpr V))

namespace DisplayEquationalProof

section Metrics

variable {V : Type*}

/-- Number of display lines in a `DisplayEquationalProof`. -/
def lineCount (P : DisplayEquationalProof V) : ℕ := P.lines.length

lemma lineCount_def (P : DisplayEquationalProof V) : P.lineCount = P.lines.length := rfl

@[simp, grind =]
lemma lineCount_mk (lhs : GroupedLatticeExpr V) (lines : List (List (GroupedLatticeExpr V))) :
    (⟨lhs, lines⟩ : DisplayEquationalProof V).lineCount = lines.length := rfl

/-- Total variable symbol occurrences across `lhs` and all display lines. -/
def varCount (P : DisplayEquationalProof V) : ℕ :=
  P.lhs.varCount + (P.lines.flatten.map GroupedLatticeExpr.varCount).sum

lemma varCount_def (P : DisplayEquationalProof V) :
    P.varCount = P.lhs.varCount + (P.lines.flatten.map GroupedLatticeExpr.varCount).sum := rfl

@[simp, grind =]
lemma varCount_mk (lhs : GroupedLatticeExpr V) (lines : List (List (GroupedLatticeExpr V))) :
    (⟨lhs, lines⟩ : DisplayEquationalProof V).varCount =
      lhs.varCount + (lines.flatten.map GroupedLatticeExpr.varCount).sum := rfl

/-- Total binary lattice operation symbols across `lhs` and all display lines. -/
def opCount (P : DisplayEquationalProof V) : ℕ :=
  P.lhs.opCount + (P.lines.flatten.map GroupedLatticeExpr.opCount).sum

lemma opCount_def (P : DisplayEquationalProof V) :
    P.opCount = P.lhs.opCount + (P.lines.flatten.map GroupedLatticeExpr.opCount).sum := rfl

@[simp, grind =]
lemma opCount_mk (lhs : GroupedLatticeExpr V) (lines : List (List (GroupedLatticeExpr V))) :
    (⟨lhs, lines⟩ : DisplayEquationalProof V).opCount =
      lhs.opCount + (lines.flatten.map GroupedLatticeExpr.opCount).sum := rfl

/-- Total grouping delimiter symbols across `lhs` and all display lines. -/
def groupingCount (P : DisplayEquationalProof V) : ℕ :=
  P.lhs.groupingCount + (P.lines.flatten.map GroupedLatticeExpr.groupingCount).sum

lemma groupingCount_def (P : DisplayEquationalProof V) :
    P.groupingCount =
      P.lhs.groupingCount + (P.lines.flatten.map GroupedLatticeExpr.groupingCount).sum := rfl

@[simp, grind =]
lemma groupingCount_mk (lhs : GroupedLatticeExpr V) (lines : List (List (GroupedLatticeExpr V))) :
    (⟨lhs, lines⟩ : DisplayEquationalProof V).groupingCount =
      lhs.groupingCount + (lines.flatten.map GroupedLatticeExpr.groupingCount).sum := rfl

/-- Total number of `=` signs across all display lines (one per right-hand side expression). -/
def eqCount (P : DisplayEquationalProof V) : ℕ :=
  (P.lines.map List.length).sum

lemma eqCount_def (P : DisplayEquationalProof V) :
    P.eqCount = (P.lines.map List.length).sum := rfl

@[simp, grind =]
lemma eqCount_mk (lhs : GroupedLatticeExpr V) (lines : List (List (GroupedLatticeExpr V))) :
    (⟨lhs, lines⟩ : DisplayEquationalProof V).eqCount = (lines.map List.length).sum := rfl

/-- Total symbol count (`varCount + opCount + groupingCount + eqCount`) in the proof count
method. -/
def symbolTotal (P : DisplayEquationalProof V) : ℕ :=
  P.varCount + P.opCount + P.groupingCount + P.eqCount

lemma symbolTotal_def (P : DisplayEquationalProof V) :
    P.symbolTotal = P.varCount + P.opCount + P.groupingCount + P.eqCount := rfl

end Metrics

/-- Semantic soundness of a display equational proof of `u ∧ v = p`: it begins with `u ∧ v`, has
nonempty lines terminating with `p`, and every expression in the chain evaluates to
`birkhoffBot d e f` in every modular lattice `L` of universe `u`. -/
def IsSound (P : DisplayEquationalProof M3ProofVar) : Prop :=
  P.lhs = .meet (.var .u) (.var .v) ∧
    (∀ line ∈ P.lines, line ≠ []) ∧
    P.lines.flatten.getLast? = some (.var .p) ∧
    ∀ {L : Type u} [Lattice L] [IsModularLattice L] (d e f : L)
      (expr : GroupedLatticeExpr M3ProofVar),
      expr ∈ P.lhs :: P.lines.flatten →
        expr.eval (M3ProofVar.eval d e f) = birkhoffBot d e f

lemma isSound_def (P : DisplayEquationalProof M3ProofVar) :
    IsSound.{u} P ↔
      P.lhs = .meet (.var .u) (.var .v) ∧
        (∀ line ∈ P.lines, line ≠ []) ∧
        P.lines.flatten.getLast? = some (.var .p) ∧
        ∀ {L : Type u} [Lattice L] [IsModularLattice L] (d e f : L)
          (expr : GroupedLatticeExpr M3ProofVar),
          expr ∈ P.lhs :: P.lines.flatten →
            expr.eval (M3ProofVar.eval d e f) = birkhoffBot d e f := Iff.rfl

/-- Any semantically sound `DisplayEquationalProof` witnesses
`birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f` in every modular lattice. -/
theorem IsSound.u_inf_v_eq_p {P : DisplayEquationalProof M3ProofVar} (h : IsSound.{u} P)
    {L : Type u} [Lattice L] [IsModularLattice L] (d e f : L) :
    birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f := by
  have hlhs := h.2.2.2 d e f P.lhs List.mem_cons_self
  rw [h.1] at hlhs
  simpa using hlhs

end DisplayEquationalProof

/-! ### 3. Modular-Commutativity Combinations, Basic Rewrite Rules, and Proof Posets -/

section ModularCombinations

variable {L : Type*} [Lattice L] [IsModularLattice L]

/-- Modular law (`M`): `c ≤ a` implies `a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ c`. -/
theorem modular_comb_m {a c : L} (b : L) (hac : c ≤ a) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ c :=
  (inf_sup_assoc_of_le b hac).symm

/-- Modular law with inner commute (`M1`): `c ≤ a` implies `a ⊓ (c ⊔ b) = (a ⊓ b) ⊔ c`. -/
theorem modular_comb_m1 {a c : L} (b : L) (hac : c ≤ a) :
    a ⊓ (c ⊔ b) = (a ⊓ b) ⊔ c := by
  rw [sup_comm c b, modular_comb_m b hac]

/-- Modular law with outer commute (`M2`): `c ≤ a` implies `(b ⊔ c) ⊓ a = (a ⊓ b) ⊔ c`. -/
theorem modular_comb_m2 {a c : L} (b : L) (hac : c ≤ a) :
    (b ⊔ c) ⊓ a = (a ⊓ b) ⊔ c := by
  rw [inf_comm (b ⊔ c) a, modular_comb_m b hac]

/-- Modular law with reverse inner commute (`M3`): `c ≤ a` implies `(b ⊓ a) ⊔ c = a ⊓ (b ⊔ c)`. -/
theorem modular_comb_m3 {a c : L} (b : L) (hac : c ≤ a) :
    (b ⊓ a) ⊔ c = a ⊓ (b ⊔ c) := by
  rw [inf_comm b a, inf_sup_assoc_of_le b hac]

/-- Modular law with reverse outer commute (`M4`): `c ≤ a` implies `c ⊔ (a ⊓ b) = a ⊓ (b ⊔ c)`. -/
theorem modular_comb_m4 {a c : L} (b : L) (hac : c ≤ a) :
    c ⊔ (a ⊓ b) = a ⊓ (b ⊔ c) := by
  rw [sup_comm c (a ⊓ b), inf_sup_assoc_of_le b hac]

end ModularCombinations

/-- Formal lattice term `(((d ⊓ e) ⊔ (e ⊓ f)) ⊔ (f ⊓ d))` defining `p` in Birkhoff's diamond
construction. -/
def pDefTerm : LatticeTerm M3ProofVar :=
  open LatticeTerm in
  sup (sup (inf (var .d) (var .e)) (inf (var .e) (var .f))) (inf (var .f) (var .d))

lemma pDefTerm_def :
    pDefTerm =
      LatticeTerm.sup
        (LatticeTerm.sup (LatticeTerm.inf (.var .d) (.var .e))
          (LatticeTerm.inf (.var .e) (.var .f)))
        (LatticeTerm.inf (.var .f) (.var .d)) := rfl

@[simp, grind =]
theorem eval_pDefTerm {L : Type*} [Lattice L] (d e f : L) :
    pDefTerm.eval (M3ProofVar.eval d e f) = birkhoffBot d e f := by
  simp [pDefTerm_def, birkhoffBot_def]

/-- Formal lattice term `(((d ⊔ e) ⊓ (e ⊔ f)) ⊓ (f ⊔ d))` defining `q` in Birkhoff's diamond
construction. -/
def qDefTerm : LatticeTerm M3ProofVar :=
  open LatticeTerm in
  inf (inf (sup (var .d) (var .e)) (sup (var .e) (var .f))) (sup (var .f) (var .d))

lemma qDefTerm_def :
    qDefTerm =
      LatticeTerm.inf
        (LatticeTerm.inf (LatticeTerm.sup (.var .d) (.var .e))
          (LatticeTerm.sup (.var .e) (.var .f)))
        (LatticeTerm.sup (.var .f) (.var .d)) := rfl

@[simp, grind =]
theorem eval_qDefTerm {L : Type*} [Lattice L] (d e f : L) :
    qDefTerm.eval (M3ProofVar.eval d e f) = birkhoffTop d e f := by
  simp [qDefTerm_def, birkhoffTop_def]

/-- Top element `((d ⊓ q) ⊔ p) ⊓ ((e ⊓ q) ⊔ p)` of the proof posets for `u ⊓ v = p`. -/
def topProofTerm : LatticeTerm M3ProofVar :=
  open LatticeTerm in
  inf (sup (inf (var .d) (var .q)) (var .p)) (sup (inf (var .e) (var .q)) (var .p))

lemma topProofTerm_def :
    topProofTerm =
      LatticeTerm.inf
        (LatticeTerm.sup (LatticeTerm.inf (.var .d) (.var .q)) (.var .p))
        (LatticeTerm.sup (LatticeTerm.inf (.var .e) (.var .q)) (.var .p)) := rfl

@[simp, grind =]
theorem eval_topProofTerm {L : Type*} [Lattice L] (d e f : L) :
    topProofTerm.eval (M3ProofVar.eval d e f) = birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f := by
  simp [topProofTerm_def, birkhoffAtom₁_def, birkhoffAtom₂_def]

/-- Expansion of a single `M3ProofVar` into `LatticeTerm (Fin 3)` (`0 ↦ d`, `1 ↦ e`, `2 ↦ f`). -/
def m3VarExpand : M3ProofVar → LatticeTerm (Fin 3)
  | .d => .var 0
  | .e => .var 1
  | .f => .var 2
  | .p =>
      open LatticeTerm in
      sup (sup (inf (var 0) (var 1)) (inf (var 1) (var 2))) (inf (var 2) (var 0))
  | .q =>
      open LatticeTerm in
      inf (inf (sup (var 0) (var 1)) (sup (var 1) (var 2))) (sup (var 2) (var 0))
  | .u =>
      open LatticeTerm in
      sup (inf (var 0)
        (inf (inf (sup (var 0) (var 1)) (sup (var 1) (var 2))) (sup (var 2) (var 0))))
        (sup (sup (inf (var 0) (var 1)) (inf (var 1) (var 2))) (inf (var 2) (var 0)))
  | .v =>
      open LatticeTerm in
      sup (inf (var 1)
        (inf (inf (sup (var 0) (var 1)) (sup (var 1) (var 2))) (sup (var 2) (var 0))))
        (sup (sup (inf (var 0) (var 1)) (inf (var 1) (var 2))) (inf (var 2) (var 0)))

@[simp, grind =]
theorem eval_m3VarExpand {L : Type*} [Lattice L] (d e f : L) (x : M3ProofVar) :
    (m3VarExpand x).eval ![d, e, f] = M3ProofVar.eval d e f x := by
  cases x <;>
    simp [m3VarExpand, birkhoffBot_def, birkhoffTop_def, birkhoffAtom₁_def, birkhoffAtom₂_def]

/-- Syntactic expansion of a `LatticeTerm M3ProofVar` into `LatticeTerm (Fin 3)` by substituting
the defining 3-generator terms of `p, q, u, v`. -/
def m3Expand : LatticeTerm M3ProofVar → LatticeTerm (Fin 3)
  | .var x => m3VarExpand x
  | .sup s t => (m3Expand s).sup (m3Expand t)
  | .inf s t => (m3Expand s).inf (m3Expand t)

@[simp, grind =] lemma m3Expand_var (x : M3ProofVar) : m3Expand (.var x) = m3VarExpand x := rfl
@[simp, grind =] lemma m3Expand_sup (s t : LatticeTerm M3ProofVar) :
    m3Expand (s.sup t) = (m3Expand s).sup (m3Expand t) := rfl
@[simp, grind =] lemma m3Expand_inf (s t : LatticeTerm M3ProofVar) :
    m3Expand (s.inf t) = (m3Expand s).inf (m3Expand t) := rfl

/-- Evaluating `m3Expand t` on `![d, e, f]` agrees with `t.eval (M3ProofVar.eval d e f)` in every
lattice `L`. -/
@[simp, grind =]
theorem eval_m3Expand {L : Type*} [Lattice L] (d e f : L) (t : LatticeTerm M3ProofVar) :
    (m3Expand t).eval ![d, e, f] = t.eval (M3ProofVar.eval d e f) := by
  induction t with
  | var x => exact eval_m3VarExpand d e f x
  | sup s w ihs ihw => simp [ihs, ihw]
  | inf s w ihs ihw => simp [ihs, ihw]

/-- Any Whitman preorder certificate `LatticeTerm.wLe (m3Expand s) (m3Expand t)` implies semantic
inequality `s.eval (M3ProofVar.eval d e f) ≤ t.eval (M3ProofVar.eval d e f)` in every lattice. -/
theorem eval_le_of_wLe_m3Expand {s t : LatticeTerm M3ProofVar}
    (h : LatticeTerm.wLe (m3Expand s) (m3Expand t)) {L : Type*} [Lattice L] (d e f : L) :
    s.eval (M3ProofVar.eval d e f) ≤ t.eval (M3ProofVar.eval d e f) := by
  rw [← eval_m3Expand d e f s, ← eval_m3Expand d e f t]
  exact LatticeTerm.wLe_sound ![d, e, f] h

/-- Basic proof rules admitted as covering steps in the proof poset method: lattice axioms
`L1`–`L4`, modular-commutativity laws `M` and `M1`–`M4`, definitional substitution `defSubst`,
and Connecting Lemma order steps `other`. -/
inductive BasicProofRule : Type
  /-- Associative laws (`L1`). -/
  | L1 : BasicProofRule
  /-- Commutative laws (`L2`). -/
  | L2 : BasicProofRule
  /-- Idempotency laws (`L3`). -/
  | L3 : BasicProofRule
  /-- Absorption laws (`L4`). -/
  | L4 : BasicProofRule
  /-- Modular law `a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ c` for `c ≤ a` (`M`). -/
  | M : BasicProofRule
  /-- Modular law with inner commute `a ⊓ (c ⊔ b) = (a ⊓ b) ⊔ c` for `c ≤ a` (`M1`). -/
  | M1 : BasicProofRule
  /-- Modular law with outer commute `(b ⊔ c) ⊓ a = (a ⊓ b) ⊔ c` for `c ≤ a` (`M2`). -/
  | M2 : BasicProofRule
  /-- Modular law with reverse inner commute `(b ⊓ a) ⊔ c = a ⊓ (b ⊔ c)` for `c ≤ a` (`M3`). -/
  | M3 : BasicProofRule
  /-- Modular law with reverse outer commute `c ⊔ (a ⊓ b) = a ⊓ (b ⊔ c)` for `c ≤ a` (`M4`). -/
  | M4 : BasicProofRule
  /-- Definitional unfolding or folding of `p` or `q` (`Def`). -/
  | defSubst : BasicProofRule
  /-- Application of the Connecting Lemma (`a ≤ b ↔ a ⊔ b = b ↔ a ⊓ b = a`) (`Other`). -/
  | other : BasicProofRule

namespace BasicProofRule

/-- Numerical code (`0..10`) for `BasicProofRule`, supporting kernel-reducible decidable
equality. -/
def code : BasicProofRule → ℕ
  | .L1 => 0 | .L2 => 1 | .L3 => 2 | .L4 => 3
  | .M => 4 | .M1 => 5 | .M2 => 6 | .M3 => 7 | .M4 => 8
  | .defSubst => 9 | .other => 10

@[simp, grind =] lemma code_L1 : L1.code = 0 := rfl
@[simp, grind =] lemma code_L2 : L2.code = 1 := rfl
@[simp, grind =] lemma code_L3 : L3.code = 2 := rfl
@[simp, grind =] lemma code_L4 : L4.code = 3 := rfl
@[simp, grind =] lemma code_M : M.code = 4 := rfl
@[simp, grind =] lemma code_M1 : M1.code = 5 := rfl
@[simp, grind =] lemma code_M2 : M2.code = 6 := rfl
@[simp, grind =] lemma code_M3 : M3.code = 7 := rfl
@[simp, grind =] lemma code_M4 : M4.code = 8 := rfl
@[simp, grind =] lemma code_defSubst : defSubst.code = 9 := rfl
@[simp, grind =] lemma code_other : other.code = 10 := rfl

/-- Injectivity of `BasicProofRule.code`. -/
theorem code_injective : Function.Injective code := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

/-- Explicit kernel-reducible `DecidableEq` instance on `BasicProofRule`. -/
instance instDecidableEq : DecidableEq BasicProofRule :=
  fun a b ↦ decidable_of_iff (a.code = b.code) code_injective.eq_iff

end BasicProofRule

/-- Root-level rewrite step under a `BasicProofRule` on `LatticeTerm M3ProofVar`. -/
inductive RootRuleStep :
    BasicProofRule → LatticeTerm M3ProofVar → LatticeTerm M3ProofVar → Prop
  /-- Rightward join associativity `(x ⊔ y) ⊔ z → x ⊔ (y ⊔ z)`. -/
  | assocSupRight {x y z : LatticeTerm M3ProofVar} :
      RootRuleStep .L1 ((x.sup y).sup z) (x.sup (y.sup z))
  /-- Leftward join associativity `x ⊔ (y ⊔ z) → (x ⊔ y) ⊔ z`. -/
  | assocSupLeft {x y z : LatticeTerm M3ProofVar} :
      RootRuleStep .L1 (x.sup (y.sup z)) ((x.sup y).sup z)
  /-- Rightward meet associativity `(x ⊓ y) ⊓ z → x ⊓ (y ⊓ z)`. -/
  | assocInfRight {x y z : LatticeTerm M3ProofVar} :
      RootRuleStep .L1 ((x.inf y).inf z) (x.inf (y.inf z))
  /-- Leftward meet associativity `x ⊓ (y ⊓ z) → (x ⊓ y) ⊓ z`. -/
  | assocInfLeft {x y z : LatticeTerm M3ProofVar} :
      RootRuleStep .L1 (x.inf (y.inf z)) ((x.inf y).inf z)
  /-- Join commutativity `x ⊔ y → y ⊔ x`. -/
  | commSup {x y : LatticeTerm M3ProofVar} : RootRuleStep .L2 (x.sup y) (y.sup x)
  /-- Meet commutativity `x ⊓ y → y ⊓ x`. -/
  | commInf {x y : LatticeTerm M3ProofVar} : RootRuleStep .L2 (x.inf y) (y.inf x)
  /-- Join idempotency `x ⊔ x → x`. -/
  | idemSup {x : LatticeTerm M3ProofVar} : RootRuleStep .L3 (x.sup x) x
  /-- Meet idempotency `x ⊓ x → x`. -/
  | idemInf {x : LatticeTerm M3ProofVar} : RootRuleStep .L3 (x.inf x) x
  /-- Absorption `x ⊔ (x ⊓ y) → x`. -/
  | absorbSupInfLeft {x y : LatticeTerm M3ProofVar} : RootRuleStep .L4 (x.sup (x.inf y)) x
  /-- Absorption `x ⊔ (y ⊓ x) → x`. -/
  | absorbSupInfRight {x y : LatticeTerm M3ProofVar} : RootRuleStep .L4 (x.sup (y.inf x)) x
  /-- Absorption `(x ⊓ y) ⊔ x → x`. -/
  | absorbInfSupLeft' {x y : LatticeTerm M3ProofVar} : RootRuleStep .L4 ((x.inf y).sup x) x
  /-- Absorption `(y ⊓ x) ⊔ x → x`. -/
  | absorbInfSupRight' {x y : LatticeTerm M3ProofVar} : RootRuleStep .L4 ((y.inf x).sup x) x
  /-- Absorption `x ⊓ (x ⊔ y) → x`. -/
  | absorbInfSupLeft {x y : LatticeTerm M3ProofVar} : RootRuleStep .L4 (x.inf (x.sup y)) x
  /-- Absorption `x ⊓ (y ⊔ x) → x`. -/
  | absorbInfSupRight {x y : LatticeTerm M3ProofVar} : RootRuleStep .L4 (x.inf (y.sup x)) x
  /-- Absorption `(x ⊔ y) ⊓ x → x`. -/
  | absorbSupInfLeft' {x y : LatticeTerm M3ProofVar} : RootRuleStep .L4 ((x.sup y).inf x) x
  /-- Absorption `(y ⊔ x) ⊓ x → x`. -/
  | absorbSupInfRight' {x y : LatticeTerm M3ProofVar} : RootRuleStep .L4 ((y.sup x).inf x) x
  /-- Modular law `M`: `a ⊓ (b ⊔ c) → (a ⊓ b) ⊔ c` when `c ≤ a`. -/
  | modM {a b c : LatticeTerm M3ProofVar} (h : LatticeTerm.wLe (m3Expand c) (m3Expand a)) :
      RootRuleStep .M (a.inf (b.sup c)) ((a.inf b).sup c)
  /-- Modular law `M1`: `a ⊓ (c ⊔ b) → (a ⊓ b) ⊔ c` when `c ≤ a`. -/
  | modM1 {a b c : LatticeTerm M3ProofVar} (h : LatticeTerm.wLe (m3Expand c) (m3Expand a)) :
      RootRuleStep .M1 (a.inf (c.sup b)) ((a.inf b).sup c)
  /-- Modular law `M2`: `(b ⊔ c) ⊓ a → (a ⊓ b) ⊔ c` when `c ≤ a`. -/
  | modM2 {a b c : LatticeTerm M3ProofVar} (h : LatticeTerm.wLe (m3Expand c) (m3Expand a)) :
      RootRuleStep .M2 ((b.sup c).inf a) ((a.inf b).sup c)
  /-- Modular law `M3`: `(b ⊓ a) ⊔ c → a ⊓ (b ⊔ c)` when `c ≤ a`. -/
  | modM3 {a b c : LatticeTerm M3ProofVar} (h : LatticeTerm.wLe (m3Expand c) (m3Expand a)) :
      RootRuleStep .M3 ((b.inf a).sup c) (a.inf (b.sup c))
  /-- Modular law `M4`: `c ⊔ (a ⊓ b) → a ⊓ (b ⊔ c)` when `c ≤ a`. -/
  | modM4 {a b c : LatticeTerm M3ProofVar} (h : LatticeTerm.wLe (m3Expand c) (m3Expand a)) :
      RootRuleStep .M4 (c.sup (a.inf b)) (a.inf (b.sup c))
  /-- Unfold `p` to `pDefTerm`. -/
  | unfoldP : RootRuleStep .defSubst (.var .p) pDefTerm
  /-- Fold `pDefTerm` to `p`. -/
  | foldP : RootRuleStep .defSubst pDefTerm (.var .p)
  /-- Unfold `q` to `qDefTerm`. -/
  | unfoldQ : RootRuleStep .defSubst (.var .q) qDefTerm
  /-- Fold `qDefTerm` to `q`. -/
  | foldQ : RootRuleStep .defSubst qDefTerm (.var .q)
  /-- Connecting Lemma `a ⊔ b → b` when `a ≤ b`. -/
  | supEqRight {a b : LatticeTerm M3ProofVar} (h : LatticeTerm.wLe (m3Expand a) (m3Expand b)) :
      RootRuleStep .other (a.sup b) b
  /-- Connecting Lemma `b ⊔ a → b` when `a ≤ b`. -/
  | supEqLeft {a b : LatticeTerm M3ProofVar} (h : LatticeTerm.wLe (m3Expand a) (m3Expand b)) :
      RootRuleStep .other (b.sup a) b
  /-- Connecting Lemma `a ⊓ b → a` when `a ≤ b`. -/
  | infEqLeft {a b : LatticeTerm M3ProofVar} (h : LatticeTerm.wLe (m3Expand a) (m3Expand b)) :
      RootRuleStep .other (a.inf b) a
  /-- Connecting Lemma `b ⊓ a → a` when `a ≤ b`. -/
  | infEqRight {a b : LatticeTerm M3ProofVar} (h : LatticeTerm.wLe (m3Expand a) (m3Expand b)) :
      RootRuleStep .other (b.inf a) a

/-- Every root-level basic proof rule step preserves semantic evaluation in every modular
lattice. -/
theorem RootRuleStep.eval_eq {r : BasicProofRule} {s t : LatticeTerm M3ProofVar}
    (h : RootRuleStep r s t) {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    s.eval (M3ProofVar.eval d e f) = t.eval (M3ProofVar.eval d e f) := by
  cases h with
  | assocSupRight | assocSupLeft => simp [sup_assoc]
  | assocInfRight | assocInfLeft => simp [inf_assoc]
  | commSup => simp [sup_comm]
  | commInf => simp [inf_comm]
  | idemSup | idemInf | absorbSupInfLeft | absorbInfSupLeft'
  | absorbInfSupLeft | absorbSupInfLeft' | unfoldP | foldP | unfoldQ | foldQ => simp
  | absorbSupInfRight | absorbInfSupRight' => simp [inf_comm]
  | absorbInfSupRight | absorbSupInfRight' => simp [sup_comm]
  | modM hw =>
    simp only [LatticeTerm.eval_inf, LatticeTerm.eval_sup]
    exact modular_comb_m _ (eval_le_of_wLe_m3Expand hw d e f)
  | modM1 hw =>
    simp only [LatticeTerm.eval_inf, LatticeTerm.eval_sup]
    exact modular_comb_m1 _ (eval_le_of_wLe_m3Expand hw d e f)
  | modM2 hw =>
    simp only [LatticeTerm.eval_inf, LatticeTerm.eval_sup]
    exact modular_comb_m2 _ (eval_le_of_wLe_m3Expand hw d e f)
  | modM3 hw =>
    simp only [LatticeTerm.eval_inf, LatticeTerm.eval_sup]
    exact modular_comb_m3 _ (eval_le_of_wLe_m3Expand hw d e f)
  | modM4 hw =>
    simp only [LatticeTerm.eval_inf, LatticeTerm.eval_sup]
    exact modular_comb_m4 _ (eval_le_of_wLe_m3Expand hw d e f)
  | supEqRight hw =>
    simp only [LatticeTerm.eval_sup]
    exact sup_eq_right.mpr (eval_le_of_wLe_m3Expand hw d e f)
  | supEqLeft hw =>
    simp only [LatticeTerm.eval_sup]
    exact sup_eq_left.mpr (eval_le_of_wLe_m3Expand hw d e f)
  | infEqLeft hw =>
    simp only [LatticeTerm.eval_inf]
    exact inf_eq_left.mpr (eval_le_of_wLe_m3Expand hw d e f)
  | infEqRight hw =>
    simp only [LatticeTerm.eval_inf]
    exact inf_eq_right.mpr (eval_le_of_wLe_m3Expand hw d e f)

/-- Single-redex congruence closure of `RootRuleStep` applying exactly one basic proof rule at a
single subterm position of a `LatticeTerm M3ProofVar`. -/
inductive SingleRuleStep (r : BasicProofRule) :
    LatticeTerm M3ProofVar → LatticeTerm M3ProofVar → Prop
  /-- Apply rule `r` at the root of the term. -/
  | root {s t : LatticeTerm M3ProofVar} (h : RootRuleStep r s t) : SingleRuleStep r s t
  /-- Apply rule `r` inside the left joinand of `s₁ ⊔ t`. -/
  | supLeft {s₁ s₂ t : LatticeTerm M3ProofVar} (h : SingleRuleStep r s₁ s₂) :
      SingleRuleStep r (s₁.sup t) (s₂.sup t)
  /-- Apply rule `r` inside the right joinand of `s ⊔ t₁`. -/
  | supRight {s t₁ t₂ : LatticeTerm M3ProofVar} (h : SingleRuleStep r t₁ t₂) :
      SingleRuleStep r (s.sup t₁) (s.sup t₂)
  /-- Apply rule `r` inside the left meetand of `s₁ ⊓ t`. -/
  | infLeft {s₁ s₂ t : LatticeTerm M3ProofVar} (h : SingleRuleStep r s₁ s₂) :
      SingleRuleStep r (s₁.inf t) (s₂.inf t)
  /-- Apply rule `r` inside the right meetand of `s ⊓ t₁`. -/
  | infRight {s t₁ t₂ : LatticeTerm M3ProofVar} (h : SingleRuleStep r t₁ t₂) :
      SingleRuleStep r (s.inf t₁) (s.inf t₂)

/-- Universal modular-lattice soundness of single-redex proof steps: any `SingleRuleStep r s t`
preserves evaluation `s.eval (M3ProofVar.eval d e f) = t.eval (M3ProofVar.eval d e f)` in every
modular lattice `L`. -/
theorem SingleRuleStep.eval_eq {r : BasicProofRule} {s t : LatticeTerm M3ProofVar}
    (h : SingleRuleStep r s t) {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    s.eval (M3ProofVar.eval d e f) = t.eval (M3ProofVar.eval d e f) := by
  induction h with
  | root hr => exact hr.eval_eq d e f
  | supLeft _ ih => simp [ih]
  | supRight _ ih => simp [ih]
  | infLeft _ ih => simp [ih]
  | infRight _ ih => simp [ih]

/-- Step-by-step validity of a chain of `(rule, nextTerm)` transitions starting from `cur`. -/
def ChainValid : LatticeTerm M3ProofVar → List (BasicProofRule × LatticeTerm M3ProofVar) → Prop
  | _, [] => True
  | cur, (r, nxt) :: rest => SingleRuleStep r cur nxt ∧ ChainValid nxt rest

@[simp] lemma chainValid_nil (cur : LatticeTerm M3ProofVar) : ChainValid cur [] := trivial

@[simp, grind =]
lemma chainValid_cons (cur : LatticeTerm M3ProofVar) (r : BasicProofRule)
    (nxt : LatticeTerm M3ProofVar) (rest : List (BasicProofRule × LatticeTerm M3ProofVar)) :
    ChainValid cur ((r, nxt) :: rest) ↔ SingleRuleStep r cur nxt ∧ ChainValid nxt rest := Iff.rfl

/-- Concatenation of two valid single-redex rule chains. -/
theorem ChainValid.append {cur mid : LatticeTerm M3ProofVar}
    {s₁ s₂ : List (BasicProofRule × LatticeTerm M3ProofVar)}
    (h₁ : ChainValid cur s₁) (hmid : (s₁.map Prod.snd).getLastD cur = mid)
    (h₂ : ChainValid mid s₂) : ChainValid cur (s₁ ++ s₂) := by
  induction s₁ generalizing cur with
  | nil => subst hmid; exact h₂
  | cons hd tl ih =>
    exact ⟨h₁.1, ih h₁.2 (by simpa only [List.map_cons, List.getLastD_cons] using hmid)⟩

/-- Fully decomposed, cycle-free single-redex proof of `u ⊓ v = p` in the proof poset method,
starting at `topProofTerm = ((d ⊓ q) ⊔ p) ⊓ ((e ⊓ q) ⊔ p)` and terminating at `.var .p`. -/
@[ext]
structure DecomposedProof where
  /-- Initial top statement of the decomposed proof. -/
  start : LatticeTerm M3ProofVar
  /-- Sequence of single-rule transitions `(rule, resultingTerm)`. -/
  steps : List (BasicProofRule × LatticeTerm M3ProofVar)
  /-- The top statement equals `topProofTerm`. -/
  hStart : start = topProofTerm
  /-- The final statement equals `.var .p`. -/
  hEnd : (steps.map Prod.snd).getLastD start = .var .p
  /-- All statements in the chain are pairwise distinct, ensuring an acyclic poset. -/
  hNodup : (start :: steps.map Prod.snd).Nodup
  /-- Each consecutive pair of statements is connected by a valid single-redex rule step. -/
  hValid : ChainValid start steps

namespace DecomposedProof

/-- Ordered list of all proof statements (vertices) from top to bottom. -/
def vertices (P : DecomposedProof) : List (LatticeTerm M3ProofVar) :=
  P.start :: P.steps.map Prod.snd

lemma vertices_def (P : DecomposedProof) : P.vertices = P.start :: P.steps.map Prod.snd := rfl

/-- Total number of vertices in the proof poset (`steps.length + 1`). -/
def vertexCount (P : DecomposedProof) : ℕ :=
  P.steps.length + 1

lemma vertexCount_def (P : DecomposedProof) : P.vertexCount = P.steps.length + 1 := rfl

@[simp, grind =]
lemma length_vertices (P : DecomposedProof) : P.vertices.length = P.vertexCount := by
  simp [vertices_def, vertexCount_def]

/-- Every `DecomposedProof` has positive vertex count. -/
instance instNeZeroVertexCount (P : DecomposedProof) : NeZero P.vertexCount :=
  ⟨Nat.succ_ne_zero _⟩

/-- Number of times `P` invokes basic rule `r`. -/
def ruleCount (P : DecomposedProof) (r : BasicProofRule) : ℕ :=
  P.steps.countP (fun s ↦ s.1 == r)

lemma ruleCount_def (P : DecomposedProof) (r : BasicProofRule) :
    P.ruleCount r = P.steps.countP (fun s ↦ s.1 == r) := rfl

/-- Total invocations of the modular law and its commutativity variants (`M` and `M1`–`M4`). -/
def modularRuleCount (P : DecomposedProof) : ℕ :=
  P.ruleCount .M + P.ruleCount .M1 + P.ruleCount .M2 + P.ruleCount .M3 + P.ruleCount .M4

lemma modularRuleCount_def (P : DecomposedProof) :
    P.modularRuleCount =
      P.ruleCount .M + P.ruleCount .M1 + P.ruleCount .M2 + P.ruleCount .M3 + P.ruleCount .M4 :=
  rfl

/-- Finite bounded chain poset (`OrderDual (Fin P.vertexCount)`) associated to a decomposed proof,
with `⊤` at index `0` (`topProofTerm`) and `⊥` at index `P.steps.length` (`.var .p`). -/
abbrev Poset (P : DecomposedProof) : Type := OrderDual (Fin P.vertexCount)

/-- Cardinality of `P.Poset` equals `P.vertexCount`. -/
theorem card_poset (P : DecomposedProof) : Fintype.card P.Poset = P.vertexCount := by
  change Fintype.card (OrderDual (Fin P.vertexCount)) = P.vertexCount
  simp

/-- Proof statement labeling vertex `x` of `P.Poset`. -/
def vertex (P : DecomposedProof) (x : P.Poset) : LatticeTerm M3ProofVar :=
  P.vertices[(OrderDual.ofDual x).val]'(by rw [P.length_vertices]; exact (OrderDual.ofDual x).isLt)

lemma vertex_def (P : DecomposedProof) (x : P.Poset) :
    P.vertex x =
      P.vertices[(OrderDual.ofDual x).val]'(by
        rw [P.length_vertices]; exact (OrderDual.ofDual x).isLt) := rfl

/-- The top element `⊤` of `P.Poset` is labeled by `topProofTerm`. -/
@[simp, grind =]
theorem vertex_top (P : DecomposedProof) : P.vertex ⊤ = topProofTerm := by
  rw [vertex_def]
  have h0 : (OrderDual.ofDual (⊤ : P.Poset)).val = 0 := rfl
  simp only [h0, vertices_def, List.getElem_cons_zero, P.hStart]

private lemma getLastD_eq_getElem_cons {α : Type*} (a : α) (l : List α) :
    l.getLastD a = (a :: l)[l.length]'(by simp) := by
  induction l generalizing a with
  | nil => rfl
  | cons b bs ih => rw [List.getLastD_cons]; simpa using ih b

/-- The bottom element `⊥` of `P.Poset` is labeled by `.var .p`. -/
@[simp, grind =]
theorem vertex_bot (P : DecomposedProof) : P.vertex ⊥ = .var .p := by
  have hidx : (OrderDual.ofDual (⊥ : P.Poset)).val = (P.steps.map Prod.snd).length := by
    change P.vertexCount - 1 = (P.steps.map Prod.snd).length
    simp [vertexCount_def]
  have hget := getLastD_eq_getElem_cons P.start (P.steps.map Prod.snd)
  rw [P.hEnd] at hget
  simpa only [vertex_def, vertices_def, hidx] using hget.symm

/-- Distinct elements of `P.Poset` carry distinct lattice terms (`Function.Injective P.vertex`). -/
theorem vertex_injective (P : DecomposedProof) : Function.Injective P.vertex := by
  intro x y hxy
  have hnodup : P.vertices.Nodup := P.hNodup
  have hidx := (hnodup.getElem_inj_iff).mp hxy
  exact OrderDual.ofDual.injective (Fin.ext hidx)

/-- Covering relation characterization in `P.Poset`: `y ⋖ x` holds if and only if `y` is the
immediate successor step index of `x`. -/
theorem covBy_iff (P : DecomposedProof) {x y : P.Poset} :
    y ⋖ x ↔ (OrderDual.ofDual x).val + 1 = (OrderDual.ofDual y).val := by
  constructor
  · intro hcov
    have hlt : (OrderDual.ofDual x).val < (OrderDual.ofDual y).val := hcov.lt
    by_contra hne
    have hgt : (OrderDual.ofDual x).val + 1 < (OrderDual.ofDual y).val := by omega
    let z : P.Poset := OrderDual.toDual ⟨(OrderDual.ofDual x).val + 1,
      Nat.lt_trans hgt (OrderDual.ofDual y).isLt⟩
    have hyz : y < z := hgt
    have hzx : z < x := Nat.lt_succ_self _
    exact hcov.2 hyz hzx
  · intro hsucc
    refine ⟨?_, fun z hyz hzx ↦ ?_⟩
    · change (OrderDual.ofDual x).val < (OrderDual.ofDual y).val
      omega
    · have h1 : (OrderDual.ofDual z).val < (OrderDual.ofDual y).val := hyz
      have h2 : (OrderDual.ofDual x).val < (OrderDual.ofDual z).val := hzx
      omega

/-- Consecutive step indices `(i.succ, i.castSucc)` form a covering pair in `P.Poset`. -/
theorem covBy_step (P : DecomposedProof) (i : Fin P.steps.length) :
    (OrderDual.toDual i.succ : P.Poset) ⋖ OrderDual.toDual i.castSucc :=
  (P.covBy_iff).mpr rfl

private lemma chainValid_step_at (cur : LatticeTerm M3ProofVar)
    (steps : List (BasicProofRule × LatticeTerm M3ProofVar)) (hval : ChainValid cur steps)
    (i : ℕ) (hi : i < steps.length) :
    SingleRuleStep (steps[i]'hi).1
      ((cur :: steps.map Prod.snd)[i]'(by simp; omega))
      ((cur :: steps.map Prod.snd)[i + 1]'(by simp; omega)) := by
  induction steps generalizing cur i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons hd tl ih =>
    cases i with
    | zero => exact hval.1
    | succ j => exact ih hd.2 hval.2 j (Nat.lt_of_succ_lt_succ hi)

/-- Step `i` of `P.steps` witnesses a single-redex transition between `i.castSucc` and `i.succ`
in `P.Poset`. -/
theorem singleRuleStep_step (P : DecomposedProof) (i : Fin P.steps.length) :
    SingleRuleStep (P.steps[i]).1
      (P.vertex (OrderDual.toDual i.castSucc))
      (P.vertex (OrderDual.toDual i.succ)) :=
  chainValid_step_at P.start P.steps P.hValid i.val i.isLt

/-- Every covering relation `y ⋖ x` in `P.Poset` is witnessed by a single basic proof rule step
`SingleRuleStep r (P.vertex x) (P.vertex y)`. -/
theorem singleRuleStep_of_covBy (P : DecomposedProof) {x y : P.Poset} (hcov : y ⋖ x) :
    ∃ r : BasicProofRule, SingleRuleStep r (P.vertex x) (P.vertex y) := by
  have hsucc := (P.covBy_iff).mp hcov
  have hi : (OrderDual.ofDual x).val < P.steps.length := by
    have hy : (OrderDual.ofDual y).val < P.steps.length + 1 := (OrderDual.ofDual y).isLt
    omega
  refine ⟨(P.steps[(OrderDual.ofDual x).val]'hi).1, ?_⟩
  have hstep := chainValid_step_at P.start P.steps P.hValid (OrderDual.ofDual x).val hi
  simpa only [vertex_def, vertices_def, hsucc] using hstep

private lemma chainValid_eval_eq_last {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L)
    (cur : LatticeTerm M3ProofVar) (steps : List (BasicProofRule × LatticeTerm M3ProofVar))
    (hval : ChainValid cur steps) (t : LatticeTerm M3ProofVar)
    (ht : t ∈ cur :: steps.map Prod.snd) :
    t.eval (M3ProofVar.eval d e f) =
      ((steps.map Prod.snd).getLastD cur).eval (M3ProofVar.eval d e f) := by
  induction steps generalizing cur t with
  | nil =>
    simp only [List.map_nil, List.mem_singleton] at ht
    subst ht; rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.getLastD_cons] at ht ⊢
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact (hval.1.eval_eq d e f).trans (ih hd.2 hval.2 hd.2 List.mem_cons_self)
    · exact ih hd.2 hval.2 t hmem

/-- Every statement in `P.vertices` evaluates to `birkhoffBot d e f` in every modular lattice. -/
theorem eval_eq_birkhoffBot_of_mem_vertices (P : DecomposedProof)
    {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L)
    {t : LatticeTerm M3ProofVar} (ht : t ∈ P.vertices) :
    t.eval (M3ProofVar.eval d e f) = birkhoffBot d e f := by
  have heq := chainValid_eval_eq_last d e f P.start P.steps P.hValid t ht
  rw [P.hEnd, LatticeTerm.eval_var, M3ProofVar.eval_p] at heq
  exact heq

/-- Every `DecomposedProof` semantically establishes `birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f =
birkhoffBot d e f` (`u ⊓ v = p`) in every modular lattice `L`. -/
theorem eval_u_inf_v_eq_p (P : DecomposedProof)
    {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f := by
  have htop : topProofTerm ∈ P.vertices := by
    rw [vertices_def, P.hStart]; exact List.mem_cons_self
  simpa using P.eval_eq_birkhoffBot_of_mem_vertices d e f htop

end DecomposedProof

/-! ### 4. Concrete Display Proofs 1–3, Decomposed Proofs 1–3, and Proof-Length Comparisons -/

/-- Classical 9-line display proof of `u ∧ v = p` (`Proof 1`). -/
def displayProof1 : DisplayEquationalProof M3ProofVar :=
  open GroupedLatticeExpr in
  { lhs := meet (var .u) (var .v)
    lines :=
      [ [meet (group (join (group (meet (var .d) (var .q))) (var .p)))
          (group (join (group (meet (var .e) (var .q))) (var .p)))]
      , [join (group (meet (group (join (group (meet (var .e) (var .q))) (var .p)))
          (group (meet (var .d) (var .q))))) (var .p)]
      , [join (group (meet (group (meet (var .q) (group (join (var .e) (var .p)))))
          (group (meet (var .d) (var .q))))) (var .p)]
      , [join (group (meet (group (join (var .e) (var .p)))
          (group (meet (var .d) (var .q))))) (var .p)]
      , [join (group (meet (group (meet (var .d) (group (join (var .e) (var .f)))))
          (group (join (var .e) (group (meet (var .f) (var .d))))))) (var .p)]
      , [join (group (meet (var .d) (group (meet (group (join (var .e) (var .f)))
          (group (join (var .e) (group (meet (var .f) (var .d))))))))) (var .p)]
      , [join (group (meet (var .d) (group (join (group (meet (group (join (var .e) (var .f)))
          (group (meet (var .f) (var .d))))) (var .e))))) (var .p)]
      , [join (group (meet (var .d) (group (join (group (meet (var .f) (var .d))) (var .e)))))
          (var .p)]
      , [join (group (join (group (meet (var .d) (var .e))) (group (meet (var .f) (var .d)))))
          (var .p), var .p] ] }

/-- Six-line shortcut display proof of `u ∧ v = p` (`Proof 2`). -/
def displayProof2 : DisplayEquationalProof M3ProofVar :=
  open GroupedLatticeExpr in
  { lhs := meet (var .u) (var .v)
    lines :=
      [ [meet (group (join (group (meet (var .d) (var .q))) (var .p)))
          (group (join (group (meet (var .e) (var .q))) (var .p)))]
      , [join (group (meet (group (join (group (meet (var .e) (var .q))) (var .p)))
          (group (meet (var .d) (var .q))))) (var .p)]
      , [join (group (meet (group (meet (var .q) (group (join (var .e) (var .p)))))
          (group (meet (var .d) (var .q))))) (var .p)]
      , [join (group (meet (group (join (var .e) (var .p)))
          (group (meet (var .d) (var .q))))) (var .p)]
      , [join (group (meet (group (meet (var .d) (group (join (var .e) (var .f)))))
          (group (join (var .e) (group (meet (var .f) (var .d))))))) (var .p)]
      , [join (group (meet (group (join (var .e) (var .f)))
          (group (join (group (meet (var .d) (var .e))) (group (meet (var .f) (var .d)))))))
          (var .p), var .p] ] }

/-- Seven-line alternative display proof of `u ∧ v = p` (`Proof 3`). -/
def displayProof3 : DisplayEquationalProof M3ProofVar :=
  open GroupedLatticeExpr in
  { lhs := meet (var .u) (var .v)
    lines :=
      [ [meet (group (join (group (meet (var .d) (var .q))) (var .p)))
          (group (join (group (meet (var .e) (var .q))) (var .p)))]
      , [meet (group (meet (var .q) (group (join (var .d) (var .p)))))
          (group (meet (var .q) (group (join (var .e) (var .p)))))]
      , [meet (var .q) (group (meet (group (join (var .d) (var .p)))
          (group (join (var .e) (var .p)))))]
      , [meet (var .q) (group (meet (group (join (var .d) (group (meet (var .e) (var .f)))))
          (group (join (var .e) (group (meet (var .d) (var .f)))))))]
      , [meet (var .q) (group (join (group (meet
          (group (join (var .d) (group (meet (var .e) (var .f))))) (var .e)))
          (group (meet (var .d) (var .f)))))]
      , [meet (var .q) (group (join (group (join (group (meet (var .e) (var .d)))
          (group (meet (var .e) (var .f))))) (group (meet (var .d) (var .f)))))]
      , [meet (var .q) (group (join (join (group (meet (var .e) (var .d)))
          (group (meet (var .e) (var .f)))) (group (meet (var .d) (var .f))))), var .p] ] }

/-- Proof count metrics for `displayProof1`: `(9, 57, 46, 72, 10, 185)`. -/
theorem displayProof1_counts :
    (displayProof1.lineCount, displayProof1.varCount, displayProof1.opCount,
      displayProof1.groupingCount, displayProof1.eqCount, displayProof1.symbolTotal) =
      (9, 57, 46, 72, 10, 185) := rfl

/-- Proof count metrics for `displayProof2`: `(6, 40, 32, 50, 7, 129)`. -/
theorem displayProof2_counts :
    (displayProof2.lineCount, displayProof2.varCount, displayProof2.opCount,
      displayProof2.groupingCount, displayProof2.eqCount, displayProof2.symbolTotal) =
      (6, 40, 32, 50, 7, 129) := rfl

/-- Proof count metrics for `displayProof3`: `(7, 48, 39, 60, 8, 155)`. -/
theorem displayProof3_counts :
    (displayProof3.lineCount, displayProof3.varCount, displayProof3.opCount,
      displayProof3.groupingCount, displayProof3.eqCount, displayProof3.symbolTotal) =
      (7, 48, 39, 60, 8, 155) := rfl

/-- Total symbol count ordering under the proof count method (`129 < 155 < 185`). -/
theorem displayProof_symbolTotal_comparison :
    displayProof2.symbolTotal < displayProof3.symbolTotal ∧
      displayProof3.symbolTotal < displayProof1.symbolTotal := by decide

/-- Shared 24-step single-redex prefix common to `decomposedProof1` and `decomposedProof2`,
carrying `topProofTerm` to `((d ⊓ (e ⊔ f)) ⊓ (e ⊔ (f ⊓ d))) ⊔ p`. -/
def sharedDecomposedPrefix : List (BasicProofRule × LatticeTerm M3ProofVar) :=
  open LatticeTerm in
  [ (.M2, sup (inf (sup (inf (var .e) (var .q)) (var .p)) (inf (var .d) (var .q))) (var .p))
  , (.M3, sup (inf (inf (var .q) (sup (var .e) (var .p))) (inf (var .d) (var .q))) (var .p))
  , (.L2, sup (inf (inf (var .d) (var .q)) (inf (var .q) (sup (var .e) (var .p)))) (var .p))
  , (.L1, sup (inf (inf (inf (var .d) (var .q)) (var .q)) (sup (var .e) (var .p))) (var .p))
  , (.L1, sup (inf (inf (var .d) (inf (var .q) (var .q))) (sup (var .e) (var .p))) (var .p))
  , (.L3, sup (inf (inf (var .d) (var .q)) (sup (var .e) (var .p))) (var .p))
  , (.L2, sup (inf (sup (var .e) (var .p)) (inf (var .d) (var .q))) (var .p))
  , (.defSubst, sup (inf (sup (var .e) pDefTerm) (inf (var .d) (var .q))) (var .p))
  , (.L2, sup (inf (sup (var .e) (sup (sup (inf (var .d) (var .e)) (inf (var .f) (var .e)))
      (inf (var .f) (var .d)))) (inf (var .d) (var .q))) (var .p))
  , (.L2, sup (inf (sup (var .e) (sup (sup (inf (var .e) (var .d)) (inf (var .f) (var .e)))
      (inf (var .f) (var .d)))) (inf (var .d) (var .q))) (var .p))
  , (.L1, sup (inf (sup (var .e) (sup (inf (var .e) (var .d)) (sup (inf (var .f) (var .e))
      (inf (var .f) (var .d))))) (inf (var .d) (var .q))) (var .p))
  , (.L1, sup (inf (sup (sup (var .e) (inf (var .e) (var .d))) (sup (inf (var .f) (var .e))
      (inf (var .f) (var .d)))) (inf (var .d) (var .q))) (var .p))
  , (.L1, sup (inf (sup (sup (sup (var .e) (inf (var .e) (var .d))) (inf (var .f) (var .e)))
      (inf (var .f) (var .d))) (inf (var .d) (var .q))) (var .p))
  , (.L4, sup (inf (sup (sup (var .e) (inf (var .f) (var .e))) (inf (var .f) (var .d)))
      (inf (var .d) (var .q))) (var .p))
  , (.L4, sup (inf (sup (var .e) (inf (var .f) (var .d))) (inf (var .d) (var .q))) (var .p))
  , (.defSubst, sup (inf (sup (var .e) (inf (var .f) (var .d)))
      (inf (var .d) qDefTerm)) (var .p))
  , (.L2, sup (inf (sup (var .e) (inf (var .f) (var .d)))
      (inf (var .d) (inf (inf (sup (var .d) (var .e)) (sup (var .e) (var .f)))
        (sup (var .d) (var .f))))) (var .p))
  , (.L1, sup (inf (sup (var .e) (inf (var .f) (var .d)))
      (inf (var .d) (inf (sup (var .d) (var .e))
        (inf (sup (var .e) (var .f)) (sup (var .d) (var .f)))))) (var .p))
  , (.L2, sup (inf (sup (var .e) (inf (var .f) (var .d)))
      (inf (var .d) (inf (sup (var .d) (var .e))
        (inf (sup (var .d) (var .f)) (sup (var .e) (var .f)))))) (var .p))
  , (.L1, sup (inf (sup (var .e) (inf (var .f) (var .d)))
      (inf (inf (var .d) (sup (var .d) (var .e)))
        (inf (sup (var .d) (var .f)) (sup (var .e) (var .f))))) (var .p))
  , (.L1, sup (inf (sup (var .e) (inf (var .f) (var .d)))
      (inf (inf (inf (var .d) (sup (var .d) (var .e))) (sup (var .d) (var .f)))
        (sup (var .e) (var .f)))) (var .p))
  , (.L4, sup (inf (sup (var .e) (inf (var .f) (var .d)))
      (inf (inf (var .d) (sup (var .d) (var .f))) (sup (var .e) (var .f)))) (var .p))
  , (.L4, sup (inf (sup (var .e) (inf (var .f) (var .d)))
      (inf (var .d) (sup (var .e) (var .f)))) (var .p))
  , (.L2, sup (inf (inf (var .d) (sup (var .e) (var .f)))
      (sup (var .e) (inf (var .f) (var .d)))) (var .p)) ]

/-- Validity of the shared 24-step single-redex prefix `sharedDecomposedPrefix`. -/
theorem chainValid_sharedDecomposedPrefix : ChainValid topProofTerm sharedDecomposedPrefix :=
  ⟨.root (.modM2 (by decide)),
  ⟨.supLeft (.infLeft (.root (.modM3 (by decide)))),
  ⟨.supLeft (.root .commInf),
  ⟨.supLeft (.root .assocInfLeft),
  ⟨.supLeft (.infLeft (.root .assocInfRight)),
  ⟨.supLeft (.infLeft (.infRight (.root .idemInf))),
  ⟨.supLeft (.root .commInf),
  ⟨.supLeft (.infLeft (.supRight (.root .unfoldP))),
  ⟨.supLeft (.infLeft (.supRight (.supLeft (.supRight (.root .commInf))))),
  ⟨.supLeft (.infLeft (.supRight (.supLeft (.supLeft (.root .commInf))))),
  ⟨.supLeft (.infLeft (.supRight (.root .assocSupRight))),
  ⟨.supLeft (.infLeft (.root .assocSupLeft)),
  ⟨.supLeft (.infLeft (.root .assocSupLeft)),
  ⟨.supLeft (.infLeft (.supLeft (.supLeft (.root .absorbSupInfLeft)))),
  ⟨.supLeft (.infLeft (.supLeft (.root .absorbSupInfRight))),
  ⟨.supLeft (.infRight (.infRight (.root .unfoldQ))),
  ⟨.supLeft (.infRight (.infRight (.infRight (.root .commSup)))),
  ⟨.supLeft (.infRight (.infRight (.root .assocInfRight))),
  ⟨.supLeft (.infRight (.infRight (.infRight (.root .commInf)))),
  ⟨.supLeft (.infRight (.root .assocInfLeft)),
  ⟨.supLeft (.infRight (.root .assocInfLeft)),
  ⟨.supLeft (.infRight (.infLeft (.infLeft (.root .absorbInfSupLeft)))),
  ⟨.supLeft (.infRight (.infLeft (.root .absorbInfSupLeft))),
  ⟨.supLeft (.root .commInf), trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Fully decomposed 32-vertex single-redex proof corresponding to Proof 1. -/
def decomposedProof1 : DecomposedProof where
  start := topProofTerm
  steps :=
    open LatticeTerm in
    sharedDecomposedPrefix ++
      [ (.L1, sup (inf (var .d) (inf (sup (var .e) (var .f))
          (sup (var .e) (inf (var .f) (var .d))))) (var .p))
      , (.M1, sup (inf (var .d) (sup (inf (sup (var .e) (var .f))
          (inf (var .f) (var .d))) (var .e))) (var .p))
      , (.L2, sup (inf (var .d) (sup (inf (inf (var .f) (var .d))
          (sup (var .e) (var .f))) (var .e))) (var .p))
      , (.other, sup (inf (var .d) (sup (inf (var .f) (var .d)) (var .e))) (var .p))
      , (.M1, sup (sup (inf (var .d) (var .e)) (inf (var .f) (var .d))) (var .p))
      , (.L2, sup (sup (inf (var .d) (var .e)) (inf (var .d) (var .f))) (var .p))
      , (.other, var .p) ]
  hStart := rfl
  hEnd := rfl
  hNodup := by decide
  hValid :=
    chainValid_sharedDecomposedPrefix.append rfl
      ⟨.supLeft (.root .assocInfRight),
      ⟨.supLeft (.infRight (.root (.modM1 (by decide)))),
      ⟨.supLeft (.infRight (.supLeft (.root .commInf))),
      ⟨.supLeft (.infRight (.supLeft (.root (.infEqLeft (by decide))))),
      ⟨.supLeft (.root (.modM1 (by decide))),
      ⟨.supLeft (.supRight (.root .commInf)),
      ⟨.root (.supEqRight (by decide)), trivial⟩⟩⟩⟩⟩⟩⟩

/-- Fully decomposed 29-vertex single-redex proof corresponding to Proof 2. -/
def decomposedProof2 : DecomposedProof where
  start := topProofTerm
  steps :=
    open LatticeTerm in
    sharedDecomposedPrefix ++
      [ (.L2, sup (inf (inf (sup (var .e) (var .f)) (var .d))
          (sup (var .e) (inf (var .f) (var .d)))) (var .p))
      , (.L1, sup (inf (sup (var .e) (var .f)) (inf (var .d)
          (sup (var .e) (inf (var .f) (var .d))))) (var .p))
      , (.M, sup (inf (sup (var .e) (var .f)) (sup (inf (var .d) (var .e))
          (inf (var .f) (var .d)))) (var .p))
      , (.other, var .p) ]
  hStart := rfl
  hEnd := rfl
  hNodup := by decide
  hValid :=
    chainValid_sharedDecomposedPrefix.append rfl
      ⟨.supLeft (.infLeft (.root .commInf)),
      ⟨.supLeft (.root .assocInfRight),
      ⟨.supLeft (.infRight (.root (.modM (by decide)))),
      ⟨.root (.supEqRight (by decide)), trivial⟩⟩⟩⟩

/-- Fully decomposed 30-vertex single-redex proof corresponding to Proof 3. -/
def decomposedProof3 : DecomposedProof where
  start := topProofTerm
  steps :=
    open LatticeTerm in
    [ (.M3, inf (inf (var .q) (sup (var .d) (var .p))) (sup (inf (var .e) (var .q)) (var .p)))
    , (.M3, inf (inf (var .q) (sup (var .d) (var .p))) (inf (var .q) (sup (var .e) (var .p))))
    , (.L1, inf (inf (inf (var .q) (sup (var .d) (var .p))) (var .q)) (sup (var .e) (var .p)))
    , (.L2, inf (inf (var .q) (inf (var .q) (sup (var .d) (var .p)))) (sup (var .e) (var .p)))
    , (.L1, inf (inf (inf (var .q) (var .q)) (sup (var .d) (var .p))) (sup (var .e) (var .p)))
    , (.L3, inf (inf (var .q) (sup (var .d) (var .p))) (sup (var .e) (var .p)))
    , (.L1, inf (var .q) (inf (sup (var .d) (var .p)) (sup (var .e) (var .p))))
    , (.defSubst, inf (var .q) (inf (sup (var .d) pDefTerm) (sup (var .e) (var .p))))
    , (.L1, inf (var .q) (inf (sup (sup (var .d) (sup (inf (var .d) (var .e))
        (inf (var .e) (var .f)))) (inf (var .f) (var .d))) (sup (var .e) (var .p))))
    , (.L1, inf (var .q) (inf (sup (sup (sup (var .d) (inf (var .d) (var .e)))
        (inf (var .e) (var .f))) (inf (var .f) (var .d))) (sup (var .e) (var .p))))
    , (.L4, inf (var .q) (inf (sup (sup (var .d) (inf (var .e) (var .f)))
        (inf (var .f) (var .d))) (sup (var .e) (var .p))))
    , (.L1, inf (var .q) (inf (sup (var .d) (sup (inf (var .e) (var .f))
        (inf (var .f) (var .d)))) (sup (var .e) (var .p))))
    , (.L2, inf (var .q) (inf (sup (var .d) (sup (inf (var .f) (var .d))
        (inf (var .e) (var .f)))) (sup (var .e) (var .p))))
    , (.L1, inf (var .q) (inf (sup (sup (var .d) (inf (var .f) (var .d)))
        (inf (var .e) (var .f))) (sup (var .e) (var .p))))
    , (.L4, inf (var .q) (inf (sup (var .d) (inf (var .e) (var .f))) (sup (var .e) (var .p))))
    , (.defSubst, inf (var .q) (inf (sup (var .d) (inf (var .e) (var .f)))
        (sup (var .e) pDefTerm)))
    , (.L2, inf (var .q) (inf (sup (var .d) (inf (var .e) (var .f)))
        (sup (var .e) (sup (sup (inf (var .d) (var .e)) (inf (var .e) (var .f)))
          (inf (var .d) (var .f))))))
    , (.L2, inf (var .q) (inf (sup (var .d) (inf (var .e) (var .f)))
        (sup (var .e) (sup (sup (inf (var .d) (var .e)) (inf (var .f) (var .e)))
          (inf (var .d) (var .f))))))
    , (.L1, inf (var .q) (inf (sup (var .d) (inf (var .e) (var .f)))
        (sup (var .e) (sup (inf (var .d) (var .e)) (sup (inf (var .f) (var .e))
          (inf (var .d) (var .f)))))))
    , (.L1, inf (var .q) (inf (sup (var .d) (inf (var .e) (var .f)))
        (sup (sup (var .e) (inf (var .d) (var .e))) (sup (inf (var .f) (var .e))
          (inf (var .d) (var .f))))))
    , (.L4, inf (var .q) (inf (sup (var .d) (inf (var .e) (var .f)))
        (sup (var .e) (sup (inf (var .f) (var .e)) (inf (var .d) (var .f))))))
    , (.L1, inf (var .q) (inf (sup (var .d) (inf (var .e) (var .f)))
        (sup (sup (var .e) (inf (var .f) (var .e))) (inf (var .d) (var .f)))))
    , (.L4, inf (var .q) (inf (sup (var .d) (inf (var .e) (var .f)))
        (sup (var .e) (inf (var .d) (var .f)))))
    , (.M, inf (var .q) (sup (inf (sup (var .d) (inf (var .e) (var .f))) (var .e))
        (inf (var .d) (var .f))))
    , (.M2, inf (var .q) (sup (sup (inf (var .e) (var .d)) (inf (var .e) (var .f)))
        (inf (var .d) (var .f))))
    , (.L2, inf (var .q) (sup (sup (inf (var .e) (var .d)) (inf (var .e) (var .f)))
        (inf (var .f) (var .d))))
    , (.L2, inf (var .q) (sup (sup (inf (var .d) (var .e)) (inf (var .e) (var .f)))
        (inf (var .f) (var .d))))
    , (.defSubst, inf (var .q) (var .p))
    , (.other, var .p) ]
  hStart := rfl
  hEnd := rfl
  hNodup := by decide
  hValid :=
    ⟨.infLeft (.root (.modM3 (by decide))),
    ⟨.infRight (.root (.modM3 (by decide))),
    ⟨.root .assocInfLeft,
    ⟨.infLeft (.root .commInf),
    ⟨.infLeft (.root .assocInfLeft),
    ⟨.infLeft (.infLeft (.root .idemInf)),
    ⟨.root .assocInfRight,
    ⟨.infRight (.infLeft (.supRight (.root .unfoldP))),
    ⟨.infRight (.infLeft (.root .assocSupLeft)),
    ⟨.infRight (.infLeft (.supLeft (.root .assocSupLeft))),
    ⟨.infRight (.infLeft (.supLeft (.supLeft (.root .absorbSupInfLeft)))),
    ⟨.infRight (.infLeft (.root .assocSupRight)),
    ⟨.infRight (.infLeft (.supRight (.root .commSup))),
    ⟨.infRight (.infLeft (.root .assocSupLeft)),
    ⟨.infRight (.infLeft (.supLeft (.root .absorbSupInfRight))),
    ⟨.infRight (.infRight (.supRight (.root .unfoldP))),
    ⟨.infRight (.infRight (.supRight (.supRight (.root .commInf)))),
    ⟨.infRight (.infRight (.supRight (.supLeft (.supRight (.root .commInf))))),
    ⟨.infRight (.infRight (.supRight (.root .assocSupRight))),
    ⟨.infRight (.infRight (.root .assocSupLeft)),
    ⟨.infRight (.infRight (.supLeft (.root .absorbSupInfRight))),
    ⟨.infRight (.infRight (.root .assocSupLeft)),
    ⟨.infRight (.infRight (.supLeft (.root .absorbSupInfRight))),
    ⟨.infRight (.root (.modM (by decide))),
    ⟨.infRight (.supLeft (.root (.modM2 (by decide)))),
    ⟨.infRight (.supRight (.root .commInf)),
    ⟨.infRight (.supLeft (.supLeft (.root .commInf))),
    ⟨.infRight (.root .foldP),
    ⟨.root (.infEqRight (by decide)), trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma isSound_of_decomposedProof {P : DisplayEquationalProof M3ProofVar}
    (D : DecomposedProof)
    (hlhs : P.lhs = .meet (.var .u) (.var .v))
    (hne : ∀ line ∈ P.lines, line ≠ [])
    (hlast : P.lines.flatten.getLast? = some (.var .p))
    (hmem : ∀ expr ∈ P.lines.flatten, expr.toTerm ∈ D.vertices) :
    DisplayEquationalProof.IsSound.{u} P := by
  refine ⟨hlhs, hne, hlast, fun {L} _ _ d e f expr hexpr ↦ ?_⟩
  rcases List.mem_cons.mp hexpr with rfl | hrhs
  · rw [hlhs]
    simpa using D.eval_u_inf_v_eq_p d e f
  · rw [← GroupedLatticeExpr.eval_toTerm]
    exact D.eval_eq_birkhoffBot_of_mem_vertices d e f (hmem expr hrhs)

/-- Every right-hand side expression in `displayProof1` appears (upon erasing explicit grouping
delimiters) as a vertex of `decomposedProof1`. -/
theorem displayProof1_toTerm_mem_decomposedProof1 :
    ∀ expr ∈ displayProof1.lines.flatten, expr.toTerm ∈ decomposedProof1.vertices := by decide

/-- Every right-hand side expression in `displayProof2` appears (upon erasing explicit grouping
delimiters) as a vertex of `decomposedProof2`. -/
theorem displayProof2_toTerm_mem_decomposedProof2 :
    ∀ expr ∈ displayProof2.lines.flatten, expr.toTerm ∈ decomposedProof2.vertices := by decide

/-- Every right-hand side expression in `displayProof3` appears (upon erasing explicit grouping
delimiters) as a vertex of `decomposedProof3`. -/
theorem displayProof3_toTerm_mem_decomposedProof3 :
    ∀ expr ∈ displayProof3.lines.flatten, expr.toTerm ∈ decomposedProof3.vertices := by decide

/-- Modular-lattice soundness of `displayProof1`. -/
theorem displayProof1_isSound : DisplayEquationalProof.IsSound.{u} displayProof1 :=
  isSound_of_decomposedProof decomposedProof1 rfl (by decide) rfl
    displayProof1_toTerm_mem_decomposedProof1

/-- Modular-lattice soundness of `displayProof2`. -/
theorem displayProof2_isSound : DisplayEquationalProof.IsSound.{u} displayProof2 :=
  isSound_of_decomposedProof decomposedProof2 rfl (by decide) rfl
    displayProof2_toTerm_mem_decomposedProof2

/-- Modular-lattice soundness of `displayProof3`. -/
theorem displayProof3_isSound : DisplayEquationalProof.IsSound.{u} displayProof3 :=
  isSound_of_decomposedProof decomposedProof3 rfl (by decide) rfl
    displayProof3_toTerm_mem_decomposedProof3

/-- Vertex counts of the three proof posets (`(32, 29, 30)`). -/
theorem decomposedProof_vertexCounts :
    (decomposedProof1.vertexCount, decomposedProof2.vertexCount, decomposedProof3.vertexCount) =
      (32, 29, 30) := rfl

/-- Basic rule invocation counts for `decomposedProof1`:
`(L1=9, L2=9, L3=1, L4=4, M=0, M1=2, M2=1, M3=1, M4=0, defSubst=2, other=2)`. -/
theorem decomposedProof1_ruleCounts :
    (decomposedProof1.ruleCount .L1, decomposedProof1.ruleCount .L2,
      decomposedProof1.ruleCount .L3, decomposedProof1.ruleCount .L4,
      decomposedProof1.ruleCount .M, decomposedProof1.ruleCount .M1,
      decomposedProof1.ruleCount .M2, decomposedProof1.ruleCount .M3,
      decomposedProof1.ruleCount .M4, decomposedProof1.ruleCount .defSubst,
      decomposedProof1.ruleCount .other) =
      (9, 9, 1, 4, 0, 2, 1, 1, 0, 2, 2) := rfl

/-- Basic rule invocation counts for `decomposedProof2`:
`(L1=9, L2=8, L3=1, L4=4, M=1, M1=0, M2=1, M3=1, M4=0, defSubst=2, other=1)`. -/
theorem decomposedProof2_ruleCounts :
    (decomposedProof2.ruleCount .L1, decomposedProof2.ruleCount .L2,
      decomposedProof2.ruleCount .L3, decomposedProof2.ruleCount .L4,
      decomposedProof2.ruleCount .M, decomposedProof2.ruleCount .M1,
      decomposedProof2.ruleCount .M2, decomposedProof2.ruleCount .M3,
      decomposedProof2.ruleCount .M4, decomposedProof2.ruleCount .defSubst,
      decomposedProof2.ruleCount .other) =
      (9, 8, 1, 4, 1, 0, 1, 1, 0, 2, 1) := rfl

/-- Basic rule invocation counts for `decomposedProof3`:
`(L1=10, L2=6, L3=1, L4=4, M=1, M1=0, M2=1, M3=2, M4=0, defSubst=3, other=1)`. -/
theorem decomposedProof3_ruleCounts :
    (decomposedProof3.ruleCount .L1, decomposedProof3.ruleCount .L2,
      decomposedProof3.ruleCount .L3, decomposedProof3.ruleCount .L4,
      decomposedProof3.ruleCount .M, decomposedProof3.ruleCount .M1,
      decomposedProof3.ruleCount .M2, decomposedProof3.ruleCount .M3,
      decomposedProof3.ruleCount .M4, decomposedProof3.ruleCount .defSubst,
      decomposedProof3.ruleCount .other) =
      (10, 6, 1, 4, 1, 0, 1, 2, 0, 3, 1) := rfl

/-- Total modular-rule invocations (`M` + `M1`–`M4`) for the three decomposed proofs
(`(4, 3, 4)`). -/
theorem decomposedProof_modularRuleCounts :
    (decomposedProof1.modularRuleCount, decomposedProof2.modularRuleCount,
      decomposedProof3.modularRuleCount) = (4, 3, 4) := rfl

/-- Proof poset comparison conclusions: `decomposedProof2` has strictly fewer vertices than
`decomposedProof3`, which has strictly fewer vertices than `decomposedProof1`, and
`decomposedProof2` invokes strictly fewer modular rules than both `decomposedProof1` and
`decomposedProof3`. -/
theorem decomposedProof_comparison :
    decomposedProof2.vertexCount < decomposedProof3.vertexCount ∧
      decomposedProof3.vertexCount < decomposedProof1.vertexCount ∧
      decomposedProof2.modularRuleCount < decomposedProof1.modularRuleCount ∧
      decomposedProof2.modularRuleCount < decomposedProof3.modularRuleCount := by decide
