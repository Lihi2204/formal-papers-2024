module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Mugnier, Emmanuel Anaya Gonzalez,
   Ranjit Jhala, Nadia Polikarpova, Yuanyuan Zhou, "Laurel: Unblocking Automated Verification
   with Large Language Models", arXiv:2405.16792, https://arxiv.org/abs/2405.16792. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Assertion Placeholder Localization on Acyclic CFGs (`§3`)

Formalization of the acyclic control-flow graph placeholder localization model from
Section 3 (`main.tex:782-889`) of Mugnier–Anaya Gonzalez–Jhala–Polikarpova–Zhou,
*Laurel: Unblocking Automated Verification with Large Language Models* (`arXiv:2405.16792`).

Built on canonical upstream `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`) and
`Relation.Acyclic` (`Cslib.Foundations.Relation.Defs`), this module formalizes:
* Primitive Boogie intermediate-representation statements (`BoogieStmt`: `assume`, `assert`,
  and local variable declarations `localVar`, `main.tex:839-845`).
* Acyclic intermediate-representation CFGs (`BoogieCFG`) with an entry node and per-block
  statement lists (`stmts`), from which assumption/local-variable tracking
  (`HasAssumptionOrLocal`, `HasAssumptionOrLocalBefore`) is derived directly.
* Intra-block placeholder insertion positions (`PlaceholderLoc`, with `endLoc` for the end of
  a basic block) and violations (`Violation`) pointing to an `assert` statement index with an
  optional faulty-branch node.
* Candidate placeholder locations (`candidateLocations`, `main.tex:862-875`), together with
  partial-order properties of the ancestor relation, intra-block soundness, unconditional
  nonemptiness on finite CFGs, upstream containment, and faulty-branch narrowing.
* Concrete verification of the 7-node `LemmaUnionSize` CFG running example
  (`Fig. 3–4`, `main.tex:791-825, 876-888`), yielding candidate locations in nodes 2, 4, and 5
  without faulty-branch info (for both postcondition violations) and strictly in node 4 with
  faulty-branch info.
-/

public section

namespace Papers.arxiv_2405_16792

section AbstractCFG

/-- Primitive intermediate-representation statement in a desugared Boogie basic block
(`main.tex:839-845, 869-871`): an `assume` statement, an `assert` statement, or a local
variable declaration/binding. -/
inductive BoogieStmt (Expr Var : Type*) where
  /-- Assumption introduced by a branch condition or desugared callee postcondition. -/
  | assume (cond : Expr)
  /-- Verification obligation (`assert`) checked by the solver. -/
  | assert (cond : Expr)
  /-- Local variable declaration or binding (`var x ...`). -/
  | localVar (name : Var)
  deriving DecidableEq, Repr

/-- Whether a statement introduces an assumption or local variable (`main.tex:869-871`). -/
@[expose] def BoogieStmt.isAssumeOrLocal {Expr Var : Type*} : BoogieStmt Expr Var → Bool
  | .assume _ => true
  | .assert _ => false
  | .localVar _ => true

/-- Whether a statement is an `assert` obligation (`main.tex:850`). -/
@[expose] def BoogieStmt.isAssert {Expr Var : Type*} : BoogieStmt Expr Var → Bool
  | .assume _ => false
  | .assert _ => true
  | .localVar _ => false

/-- An acyclic control-flow graph representing a desugared Dafny/Boogie lemma
(`main.tex:836-845`), extending Mathlib's `Digraph` with an entry node, acyclicity via
Cslib's `Relation.Acyclic`, and the sequence of primitive Boogie statements in each basic
block (`main.tex:839-845, 869-871`). -/
@[ext]
structure BoogieCFG (V Expr Var : Type*) extends Digraph V where
  /-- The unique entry basic block of the lemma. -/
  entry : V
  /-- The CFG has no nonempty directed cycles (`main.tex:839`). -/
  acyclic : Relation.Acyclic Adj
  /-- Desugared Boogie statements contained in each CFG basic block. -/
  stmts : V → List (BoogieStmt Expr Var)

variable {V Expr Var : Type*}

/-- Reflexive–transitive reachability in `G`: `u` is an ancestor of `v` in the CFG. -/
@[expose] def BoogieCFG.IsAncestor (G : BoogieCFG V Expr Var) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v

/-- Strict reachability in `G`: there is a nonempty directed path from `u` to `v`. -/
@[expose] def BoogieCFG.IsStrictAncestor (G : BoogieCFG V Expr Var) (u v : V) : Prop :=
  Relation.TransGen G.Adj u v

/-- A basic block `u` introduces additional assumptions or local variables iff `G.stmts u`
contains an `assume` or `localVar` statement (`main.tex:869-871`). -/
@[expose] def BoogieCFG.HasAssumptionOrLocal (G : BoogieCFG V Expr Var) (u : V) : Prop :=
  ∃ s ∈ G.stmts u, s.isAssumeOrLocal = true

/-- A basic block `u` introduces an assumption or local variable strictly before statement index
`idx` iff some `i < idx` in `G.stmts u` is an `assume` or `localVar`. -/
@[expose] def BoogieCFG.HasAssumptionOrLocalBefore (G : BoogieCFG V Expr Var) (u : V)
    (idx : ℕ) : Prop :=
  ∃ i < idx, ∃ s, (G.stmts u)[i]? = some s ∧ s.isAssumeOrLocal = true

/-- Defining equivalence for `BoogieCFG.IsAncestor`. -/
theorem BoogieCFG.isAncestor_iff (G : BoogieCFG V Expr Var) (u v : V) :
    G.IsAncestor u v ↔ Relation.ReflTransGen G.Adj u v := by rfl

/-- Defining equivalence for `BoogieCFG.IsStrictAncestor`. -/
theorem BoogieCFG.isStrictAncestor_iff (G : BoogieCFG V Expr Var) (u v : V) :
    G.IsStrictAncestor u v ↔ Relation.TransGen G.Adj u v := by rfl

/-- Defining equivalence for `BoogieCFG.HasAssumptionOrLocal`. -/
theorem BoogieCFG.hasAssumptionOrLocal_iff (G : BoogieCFG V Expr Var) (u : V) :
    G.HasAssumptionOrLocal u ↔ ∃ s ∈ G.stmts u, s.isAssumeOrLocal = true := by rfl

/-- Defining equivalence for `BoogieCFG.HasAssumptionOrLocalBefore`. -/
theorem BoogieCFG.hasAssumptionOrLocalBefore_iff (G : BoogieCFG V Expr Var) (u : V) (idx : ℕ) :
    G.HasAssumptionOrLocalBefore u idx ↔
      ∃ i < idx, ∃ s, (G.stmts u)[i]? = some s ∧ s.isAssumeOrLocal = true := by rfl

/-- Every node is an ancestor of itself. -/
theorem BoogieCFG.isAncestor_refl (G : BoogieCFG V Expr Var) (v : V) :
    G.IsAncestor v v :=
  @Relation.ReflTransGen.refl V G.Adj v

/-- Every directed CFG edge yields an ancestor relation. -/
theorem BoogieCFG.isAncestor_of_adj (G : BoogieCFG V Expr Var) {u v : V} (h : G.Adj u v) :
    G.IsAncestor u v :=
  @Relation.ReflTransGen.single V G.Adj u v h

/-- Transitivity of the CFG ancestor relation. -/
theorem BoogieCFG.isAncestor_trans (G : BoogieCFG V Expr Var) {u v w : V}
    (huv : G.IsAncestor u v) (hvw : G.IsAncestor v w) :
    G.IsAncestor u w :=
  @Relation.ReflTransGen.trans V G.Adj u v w huv hvw

/-- Every directed CFG edge yields a strict ancestor relation. -/
theorem BoogieCFG.isStrictAncestor_of_adj (G : BoogieCFG V Expr Var) {u v : V} (h : G.Adj u v) :
    G.IsStrictAncestor u v :=
  @Relation.TransGen.single V G.Adj u v h

/-- Transitivity of the strict CFG ancestor relation. -/
theorem BoogieCFG.isStrictAncestor_trans (G : BoogieCFG V Expr Var) {u v w : V}
    (huv : G.IsStrictAncestor u v) (hvw : G.IsStrictAncestor v w) :
    G.IsStrictAncestor u w :=
  @Relation.TransGen.trans V G.Adj u v w huv hvw

/-- Every strict ancestor is also a (reflexive–transitive) ancestor. -/
theorem BoogieCFG.isStrictAncestor_to_isAncestor (G : BoogieCFG V Expr Var) {u v : V}
    (h : G.IsStrictAncestor u v) : G.IsAncestor u v :=
  @Relation.TransGen.to_reflTransGen V G.Adj u v h

/-- Acyclicity prevents any node from being a strict ancestor of itself. -/
theorem BoogieCFG.not_isStrictAncestor_self (G : BoogieCFG V Expr Var) (v : V) :
    ¬ G.IsStrictAncestor v v :=
  G.acyclic.irrefl v

/-- In an acyclic CFG, `IsAncestor` is antisymmetric (hence a partial order on nodes). -/
theorem BoogieCFG.isAncestor_antisymm (G : BoogieCFG V Expr Var) {u v : V}
    (huv : G.IsAncestor u v) (hvu : G.IsAncestor v u) :
    u = v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 huv with rfl | h1
  · rfl
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 hvu with rfl | h2
    · rfl
    · exact False.elim (G.acyclic.irrefl u (Relation.TransGen.trans h1 h2))

/-- An intra-block assertion placeholder location `(node, pos)` inside a CFG basic block
`node`, denoting insertion before statement index `pos` (with `pos = (G.stmts node).length`
representing the end of `node`, `main.tex:864-882`). -/
@[ext]
structure PlaceholderLoc (V : Type*) where
  /-- Enclosing CFG basic block. -/
  node : V
  /-- 0-based statement insertion index within `node`. -/
  pos : ℕ
  deriving DecidableEq, Repr

/-- The end-of-block placeholder location inside node `u` (`main.tex:880-881`). -/
@[expose] def BoogieCFG.endLoc (G : BoogieCFG V Expr Var) (u : V) : PlaceholderLoc V :=
  ⟨u, (G.stmts u).length⟩

/-- A verification violation in `G` (`main.tex:849-860`), recording the CFG basic block
`node`, the statement index `stmtIdx` of the unproved `assert` inside `G.stmts node`, and an
optional faulty-branch node lying on a path from `G.entry` to `node`. -/
@[ext]
structure Violation (G : BoogieCFG V Expr Var) where
  /-- Enclosing CFG node of the failing `assert` statement. -/
  node : V
  /-- 0-based index of the failing `assert` statement within `G.stmts node`. -/
  stmtIdx : ℕ
  /-- The statement at `stmtIdx` in `G.stmts node` is an `assert` (`main.tex:850`). -/
  isAssert : ∃ cond, (G.stmts node)[stmtIdx]? = some (.assert cond)
  /-- Optional faulty branch node reported by the verifier error message. -/
  faultyBranch : Option V
  /-- When present, the faulty branch lies on a path from `G.entry` to `node`
  (`main.tex:859-860`). -/
  faultyBranch_on_path : ∀ b, faultyBranch = some b →
    G.IsAncestor G.entry b ∧ G.IsAncestor b node

/-- Candidate assertion placeholder locations for a violation (`main.tex:864-874`):
1. Without faulty-branch info:
   - include the intra-block position `⟨viol.node, viol.stmtIdx⟩` immediately before the
     violation when `viol.node` contains an `assume`/`localVar` before `viol.stmtIdx`, or when
     no strict ancestor of `viol.node` introduces assumptions or local variables
     (consideration 1, `main.tex:867-868`);
   - include the end-of-block location `G.endLoc u` for every maximal (closest-to-violation)
     strict ancestor `u` of `viol.node` that introduces an `assume` or `localVar`
     (considerations 1 and 2, `main.tex:867-871, 879-881`).
2. With a faulty branch `b`, restrict strictly to the location inside `b` closest before the
   violation (`⟨b, viol.stmtIdx⟩` if `b = viol.node`, else `G.endLoc b`;
   `main.tex:872-873, 883-884`). -/
@[expose] def candidateLocations (G : BoogieCFG V Expr Var) (viol : Violation G) :
    Set (PlaceholderLoc V) :=
  match viol.faultyBranch with
  | some b =>
      {loc | loc.node = b ∧
        ((b = viol.node ∧ loc.pos = viol.stmtIdx) ∨
          (b ≠ viol.node ∧ loc.pos = (G.stmts b).length))}
  | none =>
      {loc |
        (loc.node = viol.node ∧ loc.pos = viol.stmtIdx ∧
          (G.HasAssumptionOrLocalBefore viol.node viol.stmtIdx ∨
            ¬ ∃ u, G.IsStrictAncestor u viol.node ∧ G.HasAssumptionOrLocal u)) ∨
        (G.IsStrictAncestor loc.node viol.node ∧
          G.HasAssumptionOrLocal loc.node ∧
          (∀ w, G.IsStrictAncestor loc.node w → G.IsStrictAncestor w viol.node →
            ¬ G.HasAssumptionOrLocal w) ∧
          loc.pos = (G.stmts loc.node).length)}

/-- Membership characterization for `candidateLocations` when a faulty branch is present. -/
theorem mem_candidateLocations_some_iff (G : BoogieCFG V Expr Var) (viol : Violation G)
    {b : V} (hb : viol.faultyBranch = some b) (loc : PlaceholderLoc V) :
    loc ∈ candidateLocations G viol ↔
      loc.node = b ∧
        ((b = viol.node ∧ loc.pos = viol.stmtIdx) ∨
          (b ≠ viol.node ∧ loc.pos = (G.stmts b).length)) := by
  rcases loc with ⟨u, pos⟩
  have hdef : candidateLocations G viol =
      {p : PlaceholderLoc V | p.node = b ∧
        ((b = viol.node ∧ p.pos = viol.stmtIdx) ∨
          (b ≠ viol.node ∧ p.pos = (G.stmts b).length))} := by
    simp [candidateLocations, hb]
  rw [hdef]
  rfl

/-- Membership characterization for `candidateLocations` when no faulty branch is present. -/
theorem mem_candidateLocations_none_iff (G : BoogieCFG V Expr Var) (viol : Violation G)
    (hb : viol.faultyBranch = none) (loc : PlaceholderLoc V) :
    loc ∈ candidateLocations G viol ↔
      (loc.node = viol.node ∧ loc.pos = viol.stmtIdx ∧
        (G.HasAssumptionOrLocalBefore viol.node viol.stmtIdx ∨
          ¬ ∃ u, G.IsStrictAncestor u viol.node ∧ G.HasAssumptionOrLocal u)) ∨
      (G.IsStrictAncestor loc.node viol.node ∧
        G.HasAssumptionOrLocal loc.node ∧
        (∀ w, G.IsStrictAncestor loc.node w → G.IsStrictAncestor w viol.node →
          ¬ G.HasAssumptionOrLocal w) ∧
        loc.pos = (G.stmts loc.node).length) := by
  rcases loc with ⟨u, pos⟩
  have hdef : candidateLocations G viol =
      {p : PlaceholderLoc V |
        (p.node = viol.node ∧ p.pos = viol.stmtIdx ∧
          (G.HasAssumptionOrLocalBefore viol.node viol.stmtIdx ∨
            ¬ ∃ u, G.IsStrictAncestor u viol.node ∧ G.HasAssumptionOrLocal u)) ∨
        (G.IsStrictAncestor p.node viol.node ∧
          G.HasAssumptionOrLocal p.node ∧
          (∀ w, G.IsStrictAncestor p.node w → G.IsStrictAncestor w viol.node →
            ¬ G.HasAssumptionOrLocal w) ∧
          p.pos = (G.stmts p.node).length)} := by
    simp [candidateLocations, hb]
  rw [hdef]
  rfl

/-- Every candidate placeholder location lies in an ancestor of the violation node at a
valid statement insertion index `≤ (G.stmts loc.node).length`. -/
theorem candidateLocations_subset_ancestors (G : BoogieCFG V Expr Var) (viol : Violation G) :
    ∀ loc ∈ candidateLocations G viol,
      G.IsAncestor loc.node viol.node ∧ loc.pos ≤ (G.stmts loc.node).length := by
  rintro ⟨u, pos⟩ hloc
  rcases viol.isAssert with ⟨_, hidx⟩
  have hlt : viol.stmtIdx < (G.stmts viol.node).length := by
    by_contra hge
    have hnone : (G.stmts viol.node)[viol.stmtIdx]? = none :=
      List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hnone] at hidx
    cases hidx
  cases hf : viol.faultyBranch with
  | some b =>
    simp only [candidateLocations, hf, Set.mem_ofPred_eq] at hloc
    rcases hloc with ⟨rfl, ⟨rfl, hpos⟩ | ⟨_, hpos⟩⟩
    · exact ⟨G.isAncestor_refl _, hpos ▸ le_of_lt hlt⟩
    · exact ⟨(viol.faultyBranch_on_path _ hf).2, hpos ▸ le_rfl⟩
  | none =>
    simp only [candidateLocations, hf, Set.mem_ofPred_eq] at hloc
    rcases hloc with ⟨rfl, hpos, _⟩ | ⟨hanc, _, _, hpos⟩
    · exact ⟨G.isAncestor_refl _, hpos ▸ le_of_lt hlt⟩
    · exact ⟨Relation.TransGen.to_reflTransGen hanc, hpos ▸ le_rfl⟩

/-- No candidate placeholder location inside `viol.node` is ever placed after the violated
`assert` statement (`loc.pos ≤ viol.stmtIdx`). -/
theorem candidateLocations_pos_le_of_node (G : BoogieCFG V Expr Var) (viol : Violation G)
    {loc : PlaceholderLoc V} (hloc : loc ∈ candidateLocations G viol)
    (hnode : loc.node = viol.node) :
    loc.pos ≤ viol.stmtIdx := by
  cases hf : viol.faultyBranch with
  | some b =>
    simp only [candidateLocations, hf, Set.mem_ofPred_eq] at hloc
    rcases hloc with ⟨hbn, ⟨_, hpos⟩ | ⟨hne, _⟩⟩
    · exact hpos ▸ le_rfl
    · exact absurd (hbn.symm.trans hnode) hne
  | none =>
    simp only [candidateLocations, hf, Set.mem_ofPred_eq] at hloc
    rcases hloc with ⟨_, hpos, _⟩ | ⟨hanc, _, _, _⟩
    · exact hpos ▸ le_rfl
    · rw [hnode] at hanc
      exact absurd hanc (G.not_isStrictAncestor_self viol.node)

/-- On any finite acyclic CFG, the candidate placeholder set for any violation is nonempty
(`main.tex:867-873`). -/
theorem candidateLocations_nonempty [Finite V] (G : BoogieCFG V Expr Var) (viol : Violation G) :
    (candidateLocations G viol).Nonempty := by
  classical
  cases hf : viol.faultyBranch with
  | some b =>
    by_cases hb : b = viol.node
    · refine ⟨⟨b, viol.stmtIdx⟩, ?_⟩
      simp [candidateLocations, hf, hb]
    · refine ⟨G.endLoc b, ?_⟩
      simp [candidateLocations, BoogieCFG.endLoc, hf, hb]
  | none =>
    by_cases hanc : ∃ u, G.IsStrictAncestor u viol.node ∧ G.HasAssumptionOrLocal u
    · let : Fintype V := Fintype.ofFinite V
      let s : Finset V :=
        Finset.univ.filter fun u ↦ G.IsStrictAncestor u viol.node ∧ G.HasAssumptionOrLocal u
      have hs : s.Nonempty := by
        rcases hanc with ⟨u, hu1, hu2⟩
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1, hu2⟩⟩
      obtain ⟨u, hu_mem, hu_min⟩ :=
        s.exists_min_image (fun x ↦ (s.filter fun w ↦ G.IsStrictAncestor x w).card) hs
      obtain ⟨hu_anc, hu_loc⟩ := (Finset.mem_filter.mp hu_mem).2
      refine ⟨G.endLoc u, ?_⟩
      refine (mem_candidateLocations_none_iff G viol hf (G.endLoc u)).2 ?_
      refine Or.inr ⟨hu_anc, hu_loc, ?_, rfl⟩
      intro w huw hw_anc hw_loc
      have hw_mem : w ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_anc, hw_loc⟩
      have hsub : (s.filter fun z ↦ G.IsStrictAncestor w z) ⊂
          (s.filter fun z ↦ G.IsStrictAncestor u z) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨w, Finset.mem_filter.mpr ⟨hw_mem, huw⟩, ?_⟩
          simp [G.not_isStrictAncestor_self w]
        · intro z hz
          obtain ⟨hz_s, hwz⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hz_s, G.isStrictAncestor_trans huw hwz⟩
      have hlt := Finset.card_lt_card hsub
      have hle := hu_min w hw_mem
      omega
    · refine ⟨⟨viol.node, viol.stmtIdx⟩, ?_⟩
      exact (mem_candidateLocations_none_iff G viol hf ⟨viol.node, viol.stmtIdx⟩).2
        (Or.inl ⟨rfl, rfl, Or.inr hanc⟩)

/-- When a faulty branch `b ≠ viol.node` is reported, `candidateLocations` narrows strictly to
the end-of-block location `{G.endLoc b}` (`main.tex:872-873, 883-884`). -/
theorem candidateLocations_eq_singleton_of_faultyBranch (G : BoogieCFG V Expr Var)
    (viol : Violation G) {b : V} (hb : viol.faultyBranch = some b) (hbne : b ≠ viol.node) :
    candidateLocations G viol = {G.endLoc b} := by
  ext ⟨u, pos⟩
  simp only [candidateLocations, BoogieCFG.endLoc, hb, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, PlaceholderLoc.ext_iff]
  constructor
  · rintro ⟨rfl, ⟨heq, _⟩ | ⟨_, hpos⟩⟩
    · exact absurd heq hbne
    · exact ⟨rfl, hpos⟩
  · rintro ⟨rfl, hpos⟩
    exact ⟨rfl, Or.inr ⟨hbne, hpos⟩⟩

/-- Supplying a faulty branch `b` that either equals `viol.node` (when `viol.node` has a preceding
assumption/local or no strict ancestor does) or is a maximal assumption/local-bearing strict
ancestor refines (is a subset of) the unrestricted candidate set for the same violation. -/
theorem candidateLocations_faultyBranch_subset (G : BoogieCFG V Expr Var) (viol : Violation G)
    {b : V} (hb : viol.faultyBranch = some b)
    (hvalid :
      (b = viol.node ∧
        (G.HasAssumptionOrLocalBefore viol.node viol.stmtIdx ∨
          ¬ ∃ u, G.IsStrictAncestor u viol.node ∧ G.HasAssumptionOrLocal u)) ∨
      (b ≠ viol.node ∧ G.HasAssumptionOrLocal b ∧
        ∀ w, G.IsStrictAncestor b w → G.IsStrictAncestor w viol.node →
          ¬ G.HasAssumptionOrLocal w)) :
    candidateLocations G viol ⊆
      candidateLocations G
        { node := viol.node
          stmtIdx := viol.stmtIdx
          isAssert := viol.isAssert
          faultyBranch := none
          faultyBranch_on_path := fun _ h ↦ nomatch h } := by
  rintro ⟨u, pos⟩ hloc
  simp only [candidateLocations, hb, Set.mem_ofPred_eq] at hloc
  simp only [candidateLocations, Set.mem_ofPred_eq]
  rcases hloc with ⟨rfl, ⟨rfl, hpos⟩ | ⟨hbne, hpos⟩⟩
  · rcases hvalid with ⟨_, hnode⟩ | ⟨hne, _⟩
    · exact Or.inl ⟨rfl, hpos, hnode⟩
    · exact absurd rfl hne
  · rcases hvalid with ⟨heq, _⟩ | ⟨_, hloc_b, hmax_b⟩
    · exact absurd heq hbne
    · have hanc : G.IsAncestor u viol.node := (viol.faultyBranch_on_path u hb).2
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hanc with heq | hstrict
      · exact absurd heq.symm hbne
      · exact Or.inr ⟨hstrict, hloc_b, hmax_b, hpos⟩

/-- On a CFG with no assumption- or local-variable-bearing strict ancestors of `viol.node`
(e.g. a branchless single-block lemma), reporting `faultyBranch = some viol.node` always refines
the unrestricted candidate set regardless of `viol.stmtIdx`. -/
theorem candidateLocations_faultyBranch_subset_of_no_ancestor
    (G : BoogieCFG V Expr Var) (viol : Violation G)
    (hb : viol.faultyBranch = some viol.node)
    (hno : ¬ ∃ u, G.IsStrictAncestor u viol.node ∧ G.HasAssumptionOrLocal u) :
    candidateLocations G viol ⊆
      candidateLocations G
        { node := viol.node
          stmtIdx := viol.stmtIdx
          isAssert := viol.isAssert
          faultyBranch := none
          faultyBranch_on_path := fun _ h ↦ nomatch h } :=
  candidateLocations_faultyBranch_subset G viol hb (Or.inl ⟨rfl, Or.inr hno⟩)

end AbstractCFG

section UnionSizeExample

/-- Directed edges of the 7-node CFG for `LemmaUnionSize` (`Fig. 3–4`, `main.tex:791-825,
842-888`), indexed by `Fin 7` (representing 1-based CFG nodes 1..7, where `0` is entry,
`1` is the `ys == {}` branch, `2` is the `ys != {}` branch introducing local variable `y`,
`3` is the `y ∈ xs` branch with local variables `xr, yr` and assumed recursive postcondition,
`4` is the `y ∉ xs` branch, `5` is the inner join, and `6` holds the two postcondition
`assert` statements). -/
@[expose] def unionSizeAdj (u v : Fin 7) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (u = 1 ∧ v = 6) ∨
    (u = 2 ∧ (v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ v = 5) ∨
    (u = 4 ∧ v = 5) ∨
    (u = 5 ∧ v = 6)

/-- Defining equivalence for `unionSizeAdj`. -/
theorem unionSizeAdj_iff (u v : Fin 7) :
    unionSizeAdj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
        (u = 1 ∧ v = 6) ∨
        (u = 2 ∧ (v = 3 ∨ v = 4)) ∨
        (u = 3 ∧ v = 5) ∨
        (u = 4 ∧ v = 5) ∨
        (u = 5 ∧ v = 6) :=
  Iff.rfl

private theorem unionSizeAdj_lt {u v : Fin 7} (h : unionSizeAdj u v) : u.val < v.val := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem unionSizeTransGen_lt {u v : Fin 7}
    (h : Relation.TransGen unionSizeAdj u v) : u.val < v.val := by
  induction h with
  | single h' => exact unionSizeAdj_lt h'
  | tail _ h' ih => exact lt_trans ih (unionSizeAdj_lt h')

/-- Basic-block Boogie statements for each node of the `LemmaUnionSize` CFG
(`main.tex:793-805, 842-888`):
* Node 2 (`1`): `assume (ys == {})`
* Node 3 (`2`): `assume (ys != {})`, `var y`
* Node 4 (`3`): `assume (y in xs)`, `var xr`, `var yr`, `assume post(LemmaUnionSize(xr, yr))`
* Node 5 (`4`): `assume (y !in xs)`
* Node 7 (`6`): `assert |xs + ys| >= |xs|`, `assert |xs + ys| >= |ys|` -/
@[expose] def unionSizeStmts : Fin 7 → List (BoogieStmt String String)
  | 0 => []
  | 1 => [.assume "ys == {}"]
  | 2 => [.assume "ys != {}", .localVar "y"]
  | 3 => [.assume "y in xs", .localVar "xr", .localVar "yr",
      .assume "|xr + yr| >= |xr| && |xr + yr| >= |yr|"]
  | 4 => [.assume "y !in xs"]
  | 5 => []
  | 6 => [.assert "|xs + ys| >= |xs|", .assert "|xs + ys| >= |ys|"]

/-- The concrete acyclic CFG for `LemmaUnionSize` (`Fig. 4`, `main.tex:842-888`). -/
@[expose] def unionSizeCFG : BoogieCFG (Fin 7) String String where
  Adj := unionSizeAdj
  entry := 0
  acyclic := ⟨fun v h ↦ by
    have hlt : ∀ {a b : Fin 7}, Relation.TransGen unionSizeAdj a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h' =>
        rcases h' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h' ih =>
        refine Nat.lt_trans ih ?_
        rcases h' with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    exact Nat.lt_irrefl v.val (hlt h)⟩
  stmts := unionSizeStmts

/-- Adjacency relation of `unionSizeCFG`. -/
theorem unionSizeCFG_adj (u v : Fin 7) : unionSizeCFG.Adj u v ↔ unionSizeAdj u v :=
  Iff.rfl

/-- Entry node of `unionSizeCFG`. -/
theorem unionSizeCFG_entry : unionSizeCFG.entry = 0 :=
  rfl

/-- Statement list of each node in `unionSizeCFG`. -/
theorem unionSizeCFG_stmts (u : Fin 7) : unionSizeCFG.stmts u = unionSizeStmts u :=
  rfl

private theorem unionSize_strict_1_6 : unionSizeCFG.IsStrictAncestor 1 6 :=
  Relation.TransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))

private theorem unionSize_strict_2_3 : unionSizeCFG.IsStrictAncestor 2 3 :=
  Relation.TransGen.single (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))

private theorem unionSize_strict_3_6 : unionSizeCFG.IsStrictAncestor 3 6 :=
  Relation.TransGen.tail
    (Relation.TransGen.single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))

private theorem unionSize_strict_4_6 : unionSizeCFG.IsStrictAncestor 4 6 :=
  Relation.TransGen.tail
    (Relation.TransGen.single (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))

private theorem unionSize_hasAssume_iff (u : Fin 7) :
    unionSizeCFG.HasAssumptionOrLocal u ↔ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by
  fin_cases u <;> simp [BoogieCFG.HasAssumptionOrLocal, unionSizeCFG, unionSizeStmts,
    BoogieStmt.isAssumeOrLocal]

private theorem unionSize_from_1 {w : Fin 7} (h : Relation.TransGen unionSizeAdj 1 w) :
    w = 6 := by
  induction h with
  | single h' =>
    rcases h' with ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ <;>
      first | rfl | contradiction
  | tail _ h' ih =>
    subst ih
    rcases h' with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ <;> contradiction

private theorem unionSize_from_3 {w : Fin 7} (h : Relation.TransGen unionSizeAdj 3 w) :
    w = 5 ∨ w = 6 := by
  induction h with
  | single h' =>
    rcases h' with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, rfl⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ <;>
      first | exact Or.inl rfl | contradiction
  | tail _ h' ih =>
    rcases ih with rfl | rfl
    · rcases h' with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, rfl⟩ <;>
        first | exact Or.inr rfl | contradiction
    · rcases h' with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ <;> contradiction

private theorem unionSize_no_strict_between_of_mem {u : Fin 7}
    (hu : u = 1 ∨ u = 3 ∨ u = 4) :
    ∀ w, unionSizeCFG.IsStrictAncestor u w → unionSizeCFG.IsStrictAncestor w 6 →
      ¬ unionSizeCFG.HasAssumptionOrLocal w := by
  intro w huw hw6 hwloc
  have h1 : u.val < w.val := unionSizeTransGen_lt huw
  have h2 : w.val < 6 := unionSizeTransGen_lt hw6
  rw [unionSize_hasAssume_iff] at hwloc
  rcases hu with rfl | rfl | rfl
  · have : w = 6 := unionSize_from_1 huw
    subst this
    omega
  · rcases unionSize_from_3 huw with rfl | rfl <;>
      rcases hwloc with h | h | h | h <;> cases h
  · rcases hwloc with rfl | rfl | rfl | rfl <;> omega

/-- The first postcondition violation in `LemmaUnionSize` at node 7 (`6 : Fin 7`), statement
index `0`, without faulty-branch information (`main.tex:856, 876-881`). -/
@[expose] def unionSizeViolationNoFaulty : Violation unionSizeCFG where
  node := 6
  stmtIdx := 0
  isAssert := ⟨"|xs + ys| >= |xs|", rfl⟩
  faultyBranch := none
  faultyBranch_on_path := fun _ h ↦ nomatch h

/-- The second postcondition violation in `LemmaUnionSize` at node 7 (`6 : Fin 7`), statement
index `1`, without faulty-branch information (`main.tex:852-853, 876-881`). -/
@[expose] def unionSizeViolationNoFaulty2 : Violation unionSizeCFG where
  node := 6
  stmtIdx := 1
  isAssert := ⟨"|xs + ys| >= |ys|", rfl⟩
  faultyBranch := none
  faultyBranch_on_path := fun _ h ↦ nomatch h

/-- Node of `unionSizeViolationNoFaulty`. -/
theorem unionSizeViolationNoFaulty_node : unionSizeViolationNoFaulty.node = 6 := rfl

/-- Statement index of `unionSizeViolationNoFaulty`. -/
theorem unionSizeViolationNoFaulty_stmtIdx : unionSizeViolationNoFaulty.stmtIdx = 0 := rfl

/-- Faulty branch of `unionSizeViolationNoFaulty`. -/
theorem unionSizeViolationNoFaulty_faultyBranch :
    unionSizeViolationNoFaulty.faultyBranch = none := rfl

/-- Node of `unionSizeViolationNoFaulty2`. -/
theorem unionSizeViolationNoFaulty2_node : unionSizeViolationNoFaulty2.node = 6 := rfl

/-- Statement index of `unionSizeViolationNoFaulty2`. -/
theorem unionSizeViolationNoFaulty2_stmtIdx : unionSizeViolationNoFaulty2.stmtIdx = 1 := rfl

/-- Faulty branch of `unionSizeViolationNoFaulty2`. -/
theorem unionSizeViolationNoFaulty2_faultyBranch :
    unionSizeViolationNoFaulty2.faultyBranch = none := rfl

/-- The first postcondition violation in `LemmaUnionSize` at node 7 (`6 : Fin 7`), statement
index `0`, with faulty branch node 4 (`3 : Fin 7`, `main.tex:883-885`). -/
@[expose] def unionSizeViolationFaulty : Violation unionSizeCFG where
  node := 6
  stmtIdx := 0
  isAssert := ⟨"|xs + ys| >= |xs|", rfl⟩
  faultyBranch := some 3
  faultyBranch_on_path := by
    intro b hb
    cases hb
    exact ⟨Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inr rfl⟩))
        (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))),
      Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩

/-- Node of `unionSizeViolationFaulty`. -/
theorem unionSizeViolationFaulty_node : unionSizeViolationFaulty.node = 6 := rfl

/-- Statement index of `unionSizeViolationFaulty`. -/
theorem unionSizeViolationFaulty_stmtIdx : unionSizeViolationFaulty.stmtIdx = 0 := rfl

/-- Faulty branch of `unionSizeViolationFaulty`. -/
theorem unionSizeViolationFaulty_faultyBranch :
    unionSizeViolationFaulty.faultyBranch = some 3 := rfl

private theorem unionSize_candidates_without_faultyBranch_aux
    (viol : Violation unionSizeCFG) (hnode : viol.node = 6)
    (hf : viol.faultyBranch = none)
    (hno : ¬ unionSizeCFG.HasAssumptionOrLocalBefore 6 viol.stmtIdx) :
    candidateLocations unionSizeCFG viol =
      {unionSizeCFG.endLoc 1, unionSizeCFG.endLoc 3, unionSizeCFG.endLoc 4} := by
  ext ⟨u, pos⟩
  rw [mem_candidateLocations_none_iff unionSizeCFG viol hf ⟨u, pos⟩]
  simp only [hnode, BoogieCFG.endLoc, Set.mem_insert_iff, Set.mem_singleton_iff,
    PlaceholderLoc.ext_iff]
  constructor
  · rintro (⟨rfl, _, hleft⟩ | ⟨_, hu, hmax, hpos⟩)
    · rcases hleft with hbef | hnone
      · exact absurd hbef hno
      · exact absurd ⟨1, unionSize_strict_1_6, (unionSize_hasAssume_iff 1).2 (Or.inl rfl)⟩ hnone
    · rw [unionSize_hasAssume_iff] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, hpos⟩
      · exact absurd ((unionSize_hasAssume_iff 3).2 (Or.inr (Or.inr (Or.inl rfl))))
          (hmax 3 unionSize_strict_2_3 unionSize_strict_3_6)
      · exact Or.inr (Or.inl ⟨rfl, hpos⟩)
      · exact Or.inr (Or.inr ⟨rfl, hpos⟩)
  · rintro (⟨rfl, hpos⟩ | ⟨rfl, hpos⟩ | ⟨rfl, hpos⟩)
    · exact Or.inr ⟨unionSize_strict_1_6, (unionSize_hasAssume_iff 1).2 (Or.inl rfl),
        unionSize_no_strict_between_of_mem (Or.inl rfl), hpos⟩
    · exact Or.inr ⟨unionSize_strict_3_6,
        (unionSize_hasAssume_iff 3).2 (Or.inr (Or.inr (Or.inl rfl))),
        unionSize_no_strict_between_of_mem (Or.inr (Or.inl rfl)), hpos⟩
    · exact Or.inr ⟨unionSize_strict_4_6,
        (unionSize_hasAssume_iff 4).2 (Or.inr (Or.inr (Or.inr rfl))),
        unionSize_no_strict_between_of_mem (Or.inr (Or.inr rfl)), hpos⟩

/-- Without faulty-branch info, the candidate placeholder locations for the first violation of
`LemmaUnionSize` are at the ends of 1-based nodes 2, 4, and 5 (`endLoc 1`, `endLoc 3`,
`endLoc 4`), matching `main.tex:879-881` and Figure 4 (excluding node 3 structurally and
excluding node 7). -/
theorem unionSize_candidates_without_faultyBranch :
    candidateLocations unionSizeCFG unionSizeViolationNoFaulty =
      {unionSizeCFG.endLoc 1, unionSizeCFG.endLoc 3, unionSizeCFG.endLoc 4} := by
  refine unionSize_candidates_without_faultyBranch_aux unionSizeViolationNoFaulty rfl rfl ?_
  rintro ⟨i, hi, _⟩
  rw [unionSizeViolationNoFaulty_stmtIdx] at hi
  omega

/-- Without faulty-branch info, the candidate placeholder locations for the second postcondition
violation of `LemmaUnionSize` (`stmtIdx = 1`, `main.tex:852-853`) are likewise strictly
`{endLoc 1, endLoc 3, endLoc 4}`, excluding node 7 (`⟨6, 1⟩`). -/
theorem unionSize_second_candidates_without_faultyBranch :
    candidateLocations unionSizeCFG unionSizeViolationNoFaulty2 =
      {unionSizeCFG.endLoc 1, unionSizeCFG.endLoc 3, unionSizeCFG.endLoc 4} := by
  refine unionSize_candidates_without_faultyBranch_aux unionSizeViolationNoFaulty2 rfl rfl ?_
  rintro ⟨i, hi, s, hs, hasm⟩
  rw [unionSizeViolationNoFaulty2_stmtIdx] at hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [unionSizeCFG, unionSizeStmts, List.getElem?_cons_zero, Option.some.injEq] at hs
  subst hs
  simp [BoogieStmt.isAssumeOrLocal] at hasm

/-- With faulty branch node 4 (`3 : Fin 7`), the only candidate placeholder location is at the
end of node 4 (`main.tex:883-885`). -/
theorem unionSize_candidates_with_faultyBranch :
    candidateLocations unionSizeCFG unionSizeViolationFaulty = {unionSizeCFG.endLoc 3} :=
  candidateLocations_eq_singleton_of_faultyBranch unionSizeCFG unionSizeViolationFaulty rfl
    (by decide)

/-- Joint non-vacuity witness on the 7-node `LemmaUnionSize` CFG: faulty-branch localization
strictly refines the unrestricted candidate set `{endLoc 1, endLoc 3, endLoc 4}` to
`{endLoc 3}`. -/
theorem localization_nonvacuity :
    candidateLocations unionSizeCFG unionSizeViolationFaulty ⊆
      candidateLocations unionSizeCFG unionSizeViolationNoFaulty ∧
      (candidateLocations unionSizeCFG unionSizeViolationFaulty).Nonempty ∧
      unionSizeCFG.endLoc 1 ∉ candidateLocations unionSizeCFG unionSizeViolationFaulty := by
  refine ⟨?_, candidateLocations_nonempty _ _, ?_⟩
  · exact candidateLocations_faultyBranch_subset unionSizeCFG unionSizeViolationFaulty rfl
      (Or.inr ⟨by decide, (unionSize_hasAssume_iff 3).2 (Or.inr (Or.inr (Or.inl rfl))),
        unionSize_no_strict_between_of_mem (Or.inr (Or.inl rfl))⟩)
  · rw [unionSize_candidates_with_faultyBranch]
    simp [BoogieCFG.endLoc]

end UnionSizeExample

end Papers.arxiv_2405_16792
