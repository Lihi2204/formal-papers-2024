module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Eisenhofer, Michael Rawson, Laura
   Kovács, "Spanning Matrices via Satisfiability Solving", arXiv:2402.10610,
   https://arxiv.org/abs/2402.10610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10610.MatrixEncoding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Flat Post-Order First-Order Problems and DAG Unification Certificates

This module defines the canonical flat post-order DAG encoding of first-order clausal problems
over the countable universal signature `NatLang` and proves the equivalence between first-order
term unifiability of connection sets and finite congruence-closure / strict-order DAG unification
certificates (`IsDagUnifCert`). This equivalence gives the polynomial-size witness reduction used
in `Complexity.lean` to place the matrix encoding $\mathcal{E}_M$ in `Cslib.Complexity.SigmaP 2`
(`thm:complexity`, Section 4.4, `main.tex:423-435`).

## Main definitions

* `Papers.arxiv_2402_10610.NatLang`: countable universal first-order language with `ℕ`-indexed
  function and relation symbols of every arity.
* `Papers.arxiv_2402_10610.FlatNode`, `FlatLiteral`, `FlatFOProblem`, `FlatFOProblem.WellFormed`,
  `ofFlat`, `toFlat`: canonical post-order DAG encoding of `FOProblem NatLang ℕ`.
* `Papers.arxiv_2402_10610.IsDagUnifCert`: congruence-closure (`R`) and acyclicity (`O`)
  certificate for first-order term unification over a flat problem at depth `d`.

## Main results

* `Papers.arxiv_2402_10610.ofFlat_toFlat`: round-trip faithfulness of the flat representation.
* `Papers.arxiv_2402_10610.dagUnif_iff_unifiable`: equivalence between first-order term
  unifiability and finite congruence-closure / strict-order DAG certificates.
-/

public section

namespace Papers.arxiv_2402_10610

open FirstOrder Language

/-! ### Universal countable first-order signature and flat post-order problem representation -/

/-- Universal countable first-order signature with `ℕ`-indexed function and relation symbols of
every arity. -/
@[expose]
def NatLang : Language.{0, 0} where
  Functions _ := ℕ
  Relations _ := ℕ

/-- A flat post-order term node `(isFunc, (sym, childIndices))`.
When `isFunc = false`, it denotes variable `sym`.
When `isFunc = true`, it denotes function symbol `sym` applied to subterm nodes `childIndices`. -/
abbrev FlatNode : Type := Bool × ℕ × List ℕ

/-- A flat relational literal `(pos, (relSym, argNodeIndices))`. -/
abbrev FlatLiteral : Type := Bool × ℕ × List ℕ

/-- A flat first-order clausal problem `(nodes, (clauses, startFlags))`. -/
abbrev FlatFOProblem : Type := List FlatNode × List (List FlatLiteral) × List Bool

/-- Computable well-formedness check for a `FlatFOProblem`:
1. `startFlags.length = clauses.length`,
2. every function node at index `i` only references strictly earlier nodes `j < i`,
3. every literal argument index is `< nodes.length`. -/
def checkWellFormed (p : FlatFOProblem) : Bool :=
  let nodes := p.1
  let clauses := p.2.1
  let starts := p.2.2
  (starts.length == clauses.length) &&
  ((List.range nodes.length).all fun i ↦
    let nd := nodes.getD i (false, 0, [])
    !nd.1 || nd.2.2.all fun j ↦ decide (j < i)) &&
  (clauses.all fun cl ↦
    cl.all fun lit ↦
      lit.2.2.all fun j ↦ decide (j < nodes.length))

/-- Definitional expansion of `checkWellFormed` for polynomial-time computability proofs. -/
theorem checkWellFormed_eq (p : FlatFOProblem) :
    checkWellFormed p =
      ((p.2.2.length == p.2.1.length) &&
      ((List.range p.1.length).all fun i ↦
        let nd := p.1.getD i (false, 0, [])
        !nd.1 || nd.2.2.all fun j ↦ decide (j < i)) &&
      (p.2.1.all fun cl ↦
        cl.all fun lit ↦
          lit.2.2.all fun j ↦ decide (j < p.1.length))) := by
  simp [checkWellFormed]

/-- Propositional well-formedness of a `FlatFOProblem`. -/
def FlatFOProblem.WellFormed (p : FlatFOProblem) : Prop :=
  checkWellFormed p = true

/-- Characterization of `FlatFOProblem.WellFormed`. -/
theorem flatFOProblem_wellFormed_iff (p : FlatFOProblem) :
    p.WellFormed ↔
      p.2.2.length = p.2.1.length ∧
      (∀ i (hi : i < p.1.length),
        p.1[i].1 = true → ∀ j ∈ p.1[i].2.2, j < i) ∧
      (∀ cl ∈ p.2.1, ∀ lit ∈ cl, ∀ j ∈ lit.2.2, j < p.1.length) := by
  simp only [FlatFOProblem.WellFormed, checkWellFormed, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hlen, hnodes⟩, hcl⟩
    refine ⟨hlen, fun i hi hf j hj ↦ ?_, hcl⟩
    have hnd := hnodes i hi
    have hget : p.1.getD i (false, 0, []) = p.1[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget] at hnd
    rcases hnd with hfalse | hall
    · simp [hf] at hfalse
    · exact hall j hj
  · rintro ⟨hlen, hnodes, hcl⟩
    refine ⟨⟨hlen, fun i hi ↦ ?_⟩, hcl⟩
    have hget : p.1.getD i (false, 0, []) = p.1[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget]
    cases hf : p.1[i].1 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hnodes i hi hf)

/-- Decode node `idx` from a post-order node table `nodes` into a `NatLang.Term ℕ` using a fuel
bound `fuel` (when `fuel ≥ idx + 1` and `nodes` is well-formed, the fuel never runs out). -/
def decodeNodeFuel (nodes : List FlatNode) : ℕ → ℕ → NatLang.Term ℕ
  | 0, _ => Term.var 0
  | fuel + 1, idx =>
    match nodes[idx]? with
    | none => Term.var 0
    | some (false, x, _) => Term.var x
    | some (true, f, args) =>
      Term.func (l := args.length) f (fun t ↦ decodeNodeFuel nodes fuel args[t])

private theorem decodeNodeFuel_eq_of_ge {nodes : List FlatNode}
    (hwf : ∀ i (hi : i < nodes.length), nodes[i].1 = true → ∀ j ∈ nodes[i].2.2, j < i) :
    ∀ (idx : ℕ), idx < nodes.length → ∀ (f₁ f₂ : ℕ),
      idx < f₁ → idx < f₂ → decodeNodeFuel nodes f₁ idx = decodeNodeFuel nodes f₂ idx := by
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro hidx f₁ f₂ hf₁ hf₂
    obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
    obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
    simp only [decodeNodeFuel, List.getElem?_eq_getElem hidx]
    rcases hnd : nodes[idx] with ⟨b, sym, args⟩
    cases b with
    | false => rfl
    | true =>
      dsimp only
      congr 1
      funext t
      have hmem : args[t] ∈ nodes[idx].2.2 := by
        rw [hnd]; exact List.getElem_mem t.isLt
      have hjlt : args[t] < idx := hwf idx hidx (by simp [hnd]) args[t] hmem
      exact ih args[t] hjlt (lt_trans hjlt hidx) f₁' f₂' (by omega) (by omega)

/-- Decode node `idx` in `nodes` into a `NatLang.Term ℕ`. -/
def decodeNode (nodes : List FlatNode) (idx : ℕ) : NatLang.Term ℕ :=
  decodeNodeFuel nodes (idx + 1) idx

/-- Unfolding equation for `decodeNode` on a variable node. -/
theorem decodeNode_var {nodes : List FlatNode} {idx : ℕ} (hidx : idx < nodes.length)
    {x : ℕ} {args : List ℕ} (hnd : nodes[idx] = (false, x, args)) :
    decodeNode nodes idx = Term.var x := by
  simp [decodeNode, decodeNodeFuel, List.getElem?_eq_getElem hidx, hnd]

/-- Unfolding equation for `decodeNode` on a function node under well-formedness. -/
theorem decodeNode_func {nodes : List FlatNode}
    (hwf : ∀ i (hi : i < nodes.length), nodes[i].1 = true → ∀ j ∈ nodes[i].2.2, j < i)
    {idx : ℕ} (hidx : idx < nodes.length) {f : ℕ} {args : List ℕ}
    (hnd : nodes[idx] = (true, f, args)) :
    decodeNode nodes idx =
      Term.func (l := args.length) f (fun t ↦ decodeNode nodes args[t]) := by
  simp only [decodeNode, decodeNodeFuel, List.getElem?_eq_getElem hidx, hnd]
  congr 1
  funext t
  have hmem : args[t] ∈ nodes[idx].2.2 := by
    rw [hnd]; exact List.getElem_mem t.isLt
  have hjlt : args[t] < idx := hwf idx hidx (by simp [hnd]) args[t] hmem
  exact decodeNodeFuel_eq_of_ge hwf args[t] (lt_trans hjlt hidx) idx (args[t] + 1) hjlt (by omega)

/-- Decode a flat literal against node table `nodes`. -/
def decodeLiteral (nodes : List FlatNode) (lit : FlatLiteral) : Literal NatLang ℕ :=
  ⟨lit.1, ⟨lit.2.2.length, lit.2.1, fun t ↦ decodeNode nodes lit.2.2[t]⟩⟩

private theorem decodeLiteral_subst {β : Type*} (nodes : List FlatNode) (lit : FlatLiteral)
    (σ : ℕ → NatLang.Term β) :
    (decodeLiteral nodes lit).subst σ =
      ⟨lit.1, Atom.mk (L := NatLang) lit.2.2.length lit.2.1
        (fun t ↦ (decodeNode nodes lit.2.2[t]).subst σ)⟩ := by
  apply Literal.ext
  · simp [decodeLiteral]
  · simp only [decodeLiteral, Literal.subst_atom]
    exact Atom.subst_mk (L := NatLang) (r := lit.2.1) _ σ

/-- Decode a `FlatFOProblem` into a genuine `FOProblem NatLang ℕ`. -/
def ofFlat (p : FlatFOProblem) : FOProblem NatLang ℕ where
  clauses := p.2.1.map fun cl ↦ cl.map (decodeLiteral p.1)
  isStart i := p.2.2.getD i.val false

/-- Number of clauses in `ofFlat p`. -/
@[simp]
theorem ofFlat_clauses_length (p : FlatFOProblem) :
    (ofFlat p).clauses.length = p.2.1.length := by
  simp [ofFlat]

/-- Length of clause `i` in `ofFlat p`. -/
theorem ofFlat_clause_length (p : FlatFOProblem) (i : Fin (ofFlat p).clauses.length) :
    ((ofFlat p).clauses[i]).length = (p.2.1[i.val]'(by simpa using i.isLt)).length := by
  change ((p.2.1.map fun cl : List FlatLiteral ↦ cl.map (decodeLiteral p.1))[i.val]'(
    by simpa using i.isLt)).length = _
  simp

/-- Length of clause `cIdx` in `ofFlat p` indexed by `ℕ`. -/
theorem ofFlat_clause_length_nat (p : FlatFOProblem) {cIdx : ℕ} (hc : cIdx < p.2.1.length) :
    ((ofFlat p).clauses[cIdx]'(by simpa using hc)).length = p.2.1[cIdx].length := by
  simp [ofFlat]

/-- Start-clause flag of `ofFlat p`. -/
@[simp]
theorem ofFlat_isStart (p : FlatFOProblem) (i : Fin (ofFlat p).clauses.length) :
    (ofFlat p).isStart i = p.2.2.getD i.val false := by
  simp [ofFlat]

/-- Substituted literal occurrence in `ofFlat p` as decoded from the underlying flat literal. -/
theorem ofFlat_occLiteral_subst (p : FlatFOProblem) (u : (ofFlat p).LitOcc)
    (σ : (ofFlat p).CopyVar → NatLang.Term (ofFlat p).CopyVar) :
    ((ofFlat p).occLiteral u).subst σ =
      (decodeLiteral p.1
        ((p.2.1[u.inst.1.val]'(by simpa using u.inst.1.isLt))[u.pos.val]'(
          lt_of_lt_of_eq u.pos.isLt (ofFlat_clause_length p u.inst.1)))).subst
        (fun x ↦ σ (u.inst, x)) := by
  rw [FOProblem.occLiteral_subst]
  simp [ofFlat]

/-! ### Compiling any `FOProblem NatLang ℕ` to a well-formed `FlatFOProblem` (`toFlat`) -/

/-- Append a `NatLang.Term ℕ` in post-order to an existing node table `acc`, returning the
extended table and the root index of the term. -/
noncomputable def compileTerm (t : NatLang.Term ℕ) : List FlatNode → List FlatNode × ℕ :=
  Term.rec
    (motive := fun _ ↦ List FlatNode → List FlatNode × ℕ)
    (fun x acc ↦ (acc ++ [(false, x, [])], acc.length))
    (fun {n} f _ recArgs acc ↦
      let fNat : ℕ := f
      let res := (List.finRange n).foldl (fun (st : List FlatNode × List ℕ) (i : Fin n) ↦
        let (a', j) := recArgs i st.1
        (a', st.2 ++ [j])) (acc, [])
      (res.1 ++ [(true, fNat, res.2)], res.1.length))
    t

private def NodesWF (nodes : List FlatNode) : Prop :=
  ∀ i (hi : i < nodes.length), nodes[i].1 = true → ∀ j ∈ nodes[i].2.2, j < i

private theorem decodeNode_append {a b : List FlatNode} (hwf : NodesWF (a ++ b))
    {idx : ℕ} (hidx : idx < a.length) :
    decodeNode (a ++ b) idx = decodeNode a idx := by
  have hwfA : NodesWF a := by
    intro i hi hf j hj
    have hlt : i < (a ++ b).length := by simp; omega
    have hget : (a ++ b)[i] = a[i] := List.getElem_append_left hi
    exact hwf i hlt (by rwa [hget]) j (by rwa [hget])
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    have hlt : idx < (a ++ b).length := by simp; omega
    have hget : (a ++ b)[idx] = a[idx] := List.getElem_append_left hidx
    rcases hnd : a[idx] with ⟨isF, sym, args⟩
    cases isF with
    | false =>
      rw [decodeNode_var hlt (by rw [hget, hnd]), decodeNode_var hidx hnd]
    | true =>
      rw [decodeNode_func hwf hlt (by rw [hget, hnd]), decodeNode_func hwfA hidx hnd]
      congr 1
      funext t
      have hmem : args[t] ∈ a[idx].2.2 := by rw [hnd]; exact List.getElem_mem t.isLt
      have hjlt : args[t] < idx := hwfA idx hidx (by simp [hnd]) args[t] hmem
      exact ih args[t] hjlt (lt_trans hjlt hidx)

private theorem nodesWF_append_single {a : List FlatNode} (hwf : NodesWF a) (nd : FlatNode)
    (hnd : nd.1 = true → ∀ j ∈ nd.2.2, j < a.length) :
    NodesWF (a ++ [nd]) := by
  intro i hi hf j hj
  by_cases hlt : i < a.length
  · have hget : (a ++ [nd])[i] = a[i] := List.getElem_append_left hlt
    exact hwf i hlt (by rwa [hget] at hf) j (by rwa [hget] at hj)
  · have heq : i = a.length := by simp at hi; omega
    subst heq
    have hget : (a ++ [nd])[a.length] = nd := by simp
    rw [hget] at hf hj
    exact hnd hf j hj

private theorem atom_mk_eq_of_eq {β : Type*} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {r₁ r₂ : ℕ} (hr : r₁ = r₂)
    {ts₁ : Fin n₁ → NatLang.Term β} {ts₂ : Fin n₂ → NatLang.Term β}
    (hts : ∀ i : Fin n₁, ts₁ i = ts₂ ⟨i.val, by omega⟩) :
    Atom.mk (L := NatLang) n₁ r₁ ts₁ = Atom.mk (L := NatLang) n₂ r₂ ts₂ := by
  subst hn
  subst hr
  congr 1
  funext i
  exact hts i

private theorem term_func_eq_of_eq {β : Type*} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {f₁ f₂ : ℕ} (hf : f₁ = f₂)
    {ts₁ : Fin n₁ → NatLang.Term β} {ts₂ : Fin n₂ → NatLang.Term β}
    (hts : ∀ i : Fin n₁, ts₁ i = ts₂ ⟨i.val, by omega⟩) :
    Term.func (L := NatLang) (l := n₁) f₁ ts₁ = Term.func (L := NatLang) (l := n₂) f₂ ts₂ := by
  subst hn
  subst hf
  congr 1
  funext i
  exact hts i

private theorem foProblem_eq {L : Language} {α : Type*} {p₁ p₂ : FOProblem L α}
    (hcls : p₁.clauses = p₂.clauses)
    (hstart : ∀ i (hi : i < p₁.clauses.length),
      p₁.isStart ⟨i, hi⟩ = p₂.isStart ⟨i, hcls ▸ hi⟩) :
    p₁ = p₂ := by
  cases p₁; cases p₂
  dsimp only at hcls hstart
  subst hcls
  congr 1
  funext i
  exact hstart i.val i.isLt

private theorem atom_mk_inj_all {β : Type*} {n₁ n₂ : ℕ} {r₁ r₂ : ℕ}
    {ts₁ : Fin n₁ → NatLang.Term β} {ts₂ : Fin n₂ → NatLang.Term β}
    (h : Atom.mk (L := NatLang) n₁ r₁ ts₁ = Atom.mk (L := NatLang) n₂ r₂ ts₂) :
    n₁ = n₂ ∧ r₁ = r₂ ∧ ∀ (t : ℕ) (ht₁ : t < n₁) (ht₂ : t < n₂),
      ts₁ ⟨t, ht₁⟩ = ts₂ ⟨t, ht₂⟩ := by
  obtain ⟨rfl, hr, hts⟩ := Atom.mk.inj h
  refine ⟨rfl, eq_of_heq hr, fun t ht₁ ht₂ ↦ ?_⟩
  exact congrFun (eq_of_heq hts) ⟨t, ht₁⟩

private theorem term_func_inj_all {β : Type*} {n₁ n₂ : ℕ} {f₁ f₂ : ℕ}
    {ts₁ : Fin n₁ → NatLang.Term β} {ts₂ : Fin n₂ → NatLang.Term β}
    (h : Term.func (L := NatLang) (l := n₁) f₁ ts₁ = Term.func (L := NatLang) (l := n₂) f₂ ts₂) :
    n₁ = n₂ ∧ f₁ = f₂ ∧ ∀ (t : ℕ) (ht₁ : t < n₁) (ht₂ : t < n₂),
      ts₁ ⟨t, ht₁⟩ = ts₂ ⟨t, ht₂⟩ := by
  obtain ⟨rfl, hf, hts⟩ := Term.func.inj h
  refine ⟨rfl, eq_of_heq hf, fun t ht₁ ht₂ ↦ ?_⟩
  exact congrFun (eq_of_heq hts) ⟨t, ht₁⟩

private theorem compileTerm_spec (t : NatLang.Term ℕ) :
    ∀ acc : List FlatNode, NodesWF acc →
      let r := compileTerm t acc
      (∃ ext, r.1 = acc ++ ext) ∧
      NodesWF r.1 ∧
      r.2 < r.1.length ∧
      decodeNode r.1 r.2 = t := by
  induction t with
  | var x =>
    intro acc hwf
    refine ⟨⟨[(false, x, [])], by simp [compileTerm]⟩,
      nodesWF_append_single hwf (false, x, []) (by simp),
      by simp [compileTerm], ?_⟩
    simp only [compileTerm]
    exact decodeNode_var (args := []) (by simp) (by simp)
  | @func n f ts ih =>
    intro acc hwf
    let fNat : ℕ := f
    let step : List FlatNode × List ℕ → Fin n → List FlatNode × List ℕ :=
      fun st i ↦ let (a', j) := compileTerm (ts i) st.1; (a', st.2 ++ [j])
    have hfold : ∀ (ls : List (Fin n)) (a : List FlatNode) (js : List ℕ),
        NodesWF a →
        let res := ls.foldl step (a, js)
        (∃ ext, res.1 = a ++ ext) ∧
        NodesWF res.1 ∧
        ∃ newJs : List ℕ, res.2 = js ++ newJs ∧
          ∃ hlen : newJs.length = ls.length,
            ∀ m (hm : m < ls.length),
              newJs[m]'(by omega) < res.1.length ∧
              decodeNode res.1 (newJs[m]'(by omega)) = ts ls[m] := by
      intro ls
      induction ls with
      | nil =>
        intro a js hwfA
        exact ⟨⟨[], by simp⟩, hwfA, ⟨[], by simp, rfl, fun m hm ↦ by simp at hm⟩⟩
      | cons i₀ rest ihL =>
        intro a js hwfA
        simp only [List.foldl_cons, step]
        obtain ⟨⟨ext₁, hext₁⟩, hwf₁, hjlt₁, hjdec₁⟩ := ih i₀ a hwfA
        obtain ⟨⟨ext₂, hext₂⟩, hwf₂, newJs, hres2, hlen, hdec⟩ :=
          ihL (compileTerm (ts i₀) a).1 (js ++ [(compileTerm (ts i₀) a).2]) hwf₁
        refine ⟨⟨ext₁ ++ ext₂, by rw [hext₂, hext₁, List.append_assoc]⟩, hwf₂,
          ⟨(compileTerm (ts i₀) a).2 :: newJs, by rw [hres2, List.append_assoc]; rfl,
            by rw [List.length_cons, List.length_cons, hlen], fun m hm ↦ ?_⟩⟩
        cases m with
        | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨by rw [hext₂, List.length_append]; omega, ?_⟩
          rw [hext₂, decodeNode_append (hext₂ ▸ hwf₂) hjlt₁, hjdec₁]
        | succ m' =>
          simp only [List.getElem_cons_succ]
          exact hdec m' (by simpa using hm)
    obtain ⟨⟨ext, hext⟩, hwf', newJs, hres2, hlen, hdec⟩ :=
      hfold (List.finRange n) acc [] hwf
    simp only [List.nil_append] at hres2
    have hlenN : newJs.length = n := by simpa using hlen
    set res := (List.finRange n).foldl step (acc, [])
    have hwfFinal : NodesWF (res.1 ++ [(true, fNat, res.2)]) :=
      nodesWF_append_single hwf' (true, fNat, res.2) fun _ j hj ↦ by
        rw [hres2] at hj
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hj
        exact (hdec m (by simp; omega)).1
    have hcomp : compileTerm (Term.func (L := NatLang) f ts) acc =
        (res.1 ++ [(true, fNat, res.2)], res.1.length) := rfl
    rw [hcomp]
    refine ⟨⟨ext ++ [(true, fNat, res.2)], by rw [hext, List.append_assoc]⟩,
      hwfFinal, by simp, ?_⟩
    rw [decodeNode_func hwfFinal (f := fNat) (args := res.2) (by simp) (by simp)]
    apply term_func_eq_of_eq (by rw [hres2, hlenN]) rfl
    intro t
    have htlt : t.val < (List.finRange n).length := by
      rw [List.length_finRange]; exact lt_of_lt_of_eq t.isLt (by rw [hres2, hlenN])
    have hdt := hdec t.val htlt
    have hgetEq : res.2[t] = newJs[t.val]'(by omega) := by
      simp [hres2]
    rw [hgetEq, decodeNode_append hwfFinal hdt.1, hdt.2]
    simp

/-- Append a list of terms to a node table `acc`. -/
noncomputable def compileTerms : List (NatLang.Term ℕ) → List FlatNode → List FlatNode × List ℕ
  | [], acc => (acc, [])
  | t :: ts, acc =>
    let (acc₁, j) := compileTerm t acc
    let (acc₂, js) := compileTerms ts acc₁
    (acc₂, j :: js)

private theorem compileTerms_spec (ts : List (NatLang.Term ℕ)) :
    ∀ acc : List FlatNode, NodesWF acc →
      let r := compileTerms ts acc
      (∃ ext, r.1 = acc ++ ext) ∧
      NodesWF r.1 ∧
      ∃ hlen : r.2.length = ts.length,
        ∀ i (hi : i < ts.length), r.2[i]'(by omega) < r.1.length ∧
          decodeNode r.1 (r.2[i]'(by omega)) = ts[i] := by
  induction ts with
  | nil =>
    intro acc hwf
    exact ⟨⟨[], by simp [compileTerms]⟩, hwf, ⟨rfl, fun i hi ↦ by simp at hi⟩⟩
  | cons t ts ih =>
    intro acc hwf
    simp only [compileTerms]
    obtain ⟨⟨ext₁, hext₁⟩, hwf₁, hjlt₁, hjdec₁⟩ := compileTerm_spec t acc hwf
    obtain ⟨⟨ext₂, hext₂⟩, hwf₂, hlen₂, hdec₂⟩ := ih _ hwf₁
    refine ⟨⟨ext₁ ++ ext₂, by rw [hext₂, hext₁, List.append_assoc]⟩, hwf₂,
      ⟨by simp [hlen₂], fun i hi ↦ ?_⟩⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      refine ⟨by rw [hext₂, List.length_append]; omega, ?_⟩
      rw [hext₂, decodeNode_append (hext₂ ▸ hwf₂) hjlt₁, hjdec₁]
    | succ i' =>
      simpa only [List.getElem_cons_succ] using hdec₂ i' (by simpa using hi)

/-- Compile a single literal into a `FlatLiteral` by extending `acc`. -/
noncomputable def compileLiteral (lit : Literal NatLang ℕ) (acc : List FlatNode) :
    List FlatNode × FlatLiteral :=
  let (acc', js) := compileTerms (List.ofFn lit.atom.args) acc
  (acc', (lit.pos, lit.atom.rel, js))

private theorem compileLiteral_spec (lit : Literal NatLang ℕ) (acc : List FlatNode)
    (hwf : NodesWF acc) :
    let r := compileLiteral lit acc
    (∃ ext, r.1 = acc ++ ext) ∧
    NodesWF r.1 ∧
    (∀ j ∈ r.2.2.2, j < r.1.length) ∧
    decodeLiteral r.1 r.2 = lit := by
  simp only [compileLiteral]
  obtain ⟨hpref, hwf', hlen, hdec⟩ := compileTerms_spec (List.ofFn lit.atom.args) acc hwf
  refine ⟨hpref, hwf', ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    exact (hdec i (by omega)).1
  · rcases lit with ⟨p, ⟨arity, rel, args⟩⟩
    simp only [decodeLiteral]
    congr 1
    have hlen' : (compileTerms (List.ofFn args) acc).2.length = arity := by
      simpa using hlen
    apply atom_mk_eq_of_eq hlen' rfl
    intro t
    have ht := (hdec t.val (by simp; omega)).2
    simpa using ht

/-- Compile a clause into a list of `FlatLiteral`s by extending `acc`. -/
noncomputable def compileClause :
    Clause NatLang ℕ → List FlatNode → List FlatNode × List FlatLiteral
  | [], acc => (acc, [])
  | l :: ls, acc =>
    let (acc₁, fl) := compileLiteral l acc
    let (acc₂, fls) := compileClause ls acc₁
    (acc₂, fl :: fls)

private theorem compileClause_spec (cl : Clause NatLang ℕ) :
    ∀ acc : List FlatNode, NodesWF acc →
      let r := compileClause cl acc
      (∃ ext, r.1 = acc ++ ext) ∧
      NodesWF r.1 ∧
      (∀ fl ∈ r.2, ∀ j ∈ fl.2.2, j < r.1.length) ∧
      r.2.map (decodeLiteral r.1) = cl := by
  induction cl with
  | nil =>
    intro acc hwf
    exact ⟨⟨[], by simp [compileClause]⟩, hwf, by simp [compileClause], rfl⟩
  | cons l ls ih =>
    intro acc hwf
    simp only [compileClause]
    obtain ⟨⟨ext₁, hext₁⟩, hwf₁, hlt₁, hdec₁⟩ := compileLiteral_spec l acc hwf
    obtain ⟨⟨ext₂, hext₂⟩, hwf₂, hlt₂, hdec₂⟩ := ih _ hwf₁
    refine ⟨⟨ext₁ ++ ext₂, by rw [hext₂, hext₁, List.append_assoc]⟩, hwf₂, ?_, ?_⟩
    · intro fl hfl j hj
      rcases List.mem_cons.mp hfl with rfl | hfl'
      · have := hlt₁ j hj
        rw [hext₂, List.length_append]
        omega
      · exact hlt₂ fl hfl' j hj
    · simp only [List.map_cons, hdec₂, List.cons.injEq, and_true]
      have hdeq :
          decodeLiteral (compileClause ls (compileLiteral l acc).1).1 (compileLiteral l acc).2 =
          decodeLiteral (compileLiteral l acc).1 (compileLiteral l acc).2 := by
        simp only [decodeLiteral]
        congr 1
        congr 1
        funext t
        rw [hext₂]
        exact decodeNode_append (hext₂ ▸ hwf₂) (hlt₁ _ (List.getElem_mem t.isLt))
      rw [hdeq, hdec₁]

/-- Compile a list of clauses into a `List FlatNode` and `List (List FlatLiteral)`. -/
noncomputable def compileClauses : List (Clause NatLang ℕ) → List FlatNode →
    List FlatNode × List (List FlatLiteral)
  | [], acc => (acc, [])
  | c :: cs, acc =>
    let (acc₁, fc) := compileClause c acc
    let (acc₂, fcs) := compileClauses cs acc₁
    (acc₂, fc :: fcs)

private theorem compileClauses_spec (cls : List (Clause NatLang ℕ)) :
    ∀ acc : List FlatNode, NodesWF acc →
      let r := compileClauses cls acc
      (∃ ext, r.1 = acc ++ ext) ∧
      NodesWF r.1 ∧
      (∀ fc ∈ r.2, ∀ fl ∈ fc, ∀ j ∈ fl.2.2, j < r.1.length) ∧
      r.2.map (fun fc ↦ fc.map (decodeLiteral r.1)) = cls := by
  induction cls with
  | nil =>
    intro acc hwf
    exact ⟨⟨[], by simp [compileClauses]⟩, hwf, by simp [compileClauses], rfl⟩
  | cons c cs ih =>
    intro acc hwf
    simp only [compileClauses]
    obtain ⟨⟨ext₁, hext₁⟩, hwf₁, hlt₁, hdec₁⟩ := compileClause_spec c acc hwf
    obtain ⟨⟨ext₂, hext₂⟩, hwf₂, hlt₂, hdec₂⟩ := ih _ hwf₁
    refine ⟨⟨ext₁ ++ ext₂, by rw [hext₂, hext₁, List.append_assoc]⟩, hwf₂, ?_, ?_⟩
    · intro fc hfc fl hfl j hj
      rcases List.mem_cons.mp hfc with rfl | hfc'
      · have := hlt₁ fl hfl j hj
        rw [hext₂, List.length_append]
        omega
      · exact hlt₂ fc hfc' fl hfl j hj
    · simp only [List.map_cons, hdec₂, List.cons.injEq, and_true]
      have hmap : (compileClause c acc).2.map
          (decodeLiteral (compileClauses cs (compileClause c acc).1).1) =
          (compileClause c acc).2.map (decodeLiteral (compileClause c acc).1) := by
        apply List.map_congr_left
        intro fl hfl
        simp only [decodeLiteral]
        congr 1
        congr 1
        funext t
        rw [hext₂]
        exact decodeNode_append (hext₂ ▸ hwf₂) (hlt₁ fl hfl _ (List.getElem_mem t.isLt))
      rw [hmap, hdec₁]

/-- Compile any `FOProblem NatLang ℕ` canonically into a well-formed `FlatFOProblem`. -/
noncomputable def toFlat (prob : FOProblem NatLang ℕ) : FlatFOProblem :=
  let (nodes, fcls) := compileClauses prob.clauses []
  (nodes, fcls, List.ofFn prob.isStart)

/-- **Round-trip faithfulness**: every `FOProblem NatLang ℕ` compiles to a well-formed
`FlatFOProblem` that decodes back to the exact original problem. -/
theorem ofFlat_toFlat (prob : FOProblem NatLang ℕ) :
    (toFlat prob).WellFormed ∧ ofFlat (toFlat prob) = prob := by
  have hspec := compileClauses_spec prob.clauses [] (by intro i hi; simp at hi)
  rcases hspec with ⟨_, hwf, hlt, hdec⟩
  have hlen : (compileClauses prob.clauses []).2.length = prob.clauses.length := by
    have := congrArg List.length hdec
    simpa using this
  refine ⟨?_, ?_⟩
  · rw [flatFOProblem_wellFormed_iff]
    exact ⟨by simp [toFlat, hlen], hwf, hlt⟩
  · apply foProblem_eq hdec
    intro i hi
    have hi' : i < prob.clauses.length := by rwa [← hdec]
    simp [ofFlat, toFlat, List.getD_eq_getElem?_getD, hi']

/-! ### DAG Congruence-Closure Unification Equivalence -/

/-- Flat subterm node index for clause `cIdx`, copy `k`, and node `idx`. -/
abbrev flatNodeIndex (d m cIdx k idx : ℕ) : ℕ :=
  (cIdx * d + k) * m + idx

/-- Bound on `flatNodeIndex` for in-range clause, copy, and node indices. -/
theorem flatNodeIndex_lt {c d m cIdx k idx : ℕ}
    (hc : cIdx < c) (hk : k < d) (hi : idx < m) :
    flatNodeIndex d m cIdx k idx < c * d * m := by
  have hslot : cIdx * d + k < c * d := by
    calc cIdx * d + k < cIdx * d + d := Nat.add_lt_add_left hk _
      _ = (cIdx + 1) * d := by rw [Nat.succ_mul]
      _ ≤ c * d := Nat.mul_le_mul_right d hc
  calc (cIdx * d + k) * m + idx
      < (cIdx * d + k) * m + m := Nat.add_lt_add_left hi _
    _ = (cIdx * d + k + 1) * m := by rw [Nat.succ_mul]
    _ ≤ (c * d) * m := Nat.mul_le_mul_right m hslot

/-- Decode a flat node index `a < c * d * m` back to `(cIdx, k, idx)`. -/
theorem decode_flatNodeIndex {c d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {a : ℕ} (ha : a < c * d * m) :
    let slot := a / m
    let idx := a % m
    let cIdx := slot / d
    let k := slot % d
    cIdx < c ∧ k < d ∧ idx < m ∧ flatNodeIndex d m cIdx k idx = a := by
  have hslot : a / m < c * d := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcIdx : a / m / d < c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hk : a / m % d < d := Nat.mod_lt _ hd
  have hidx : a % m < m := Nat.mod_lt _ hm
  refine ⟨hcIdx, hk, hidx, ?_⟩
  simp only [flatNodeIndex]
  have h1 : a / m / d * d + a / m % d = a / m := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (a / m) d
  rw [h1, Nat.mul_comm]
  exact Nat.div_add_mod a m

/-- Valid DAG unification certificate `(R, O)` on `N = c * d * m` subterm copies for a well-formed
`FlatFOProblem`, depth `d`, and connection relation `conn`. -/
structure IsDagUnifCert (p : FlatFOProblem) (d : ℕ)
    (conn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (R O : ℕ → ℕ → Bool) : Prop where
  /-- Reflexivity of `R`. -/
  refl : ∀ a < p.2.1.length * d * p.1.length, R a a = true
  /-- Symmetry of `R`. -/
  symm : ∀ a < p.2.1.length * d * p.1.length, ∀ b < p.2.1.length * d * p.1.length,
    R a b = true → R b a = true
  /-- Transitivity of `R`. -/
  trans : ∀ a < p.2.1.length * d * p.1.length, ∀ b < p.2.1.length * d * p.1.length,
    ∀ c < p.2.1.length * d * p.1.length, R a b = true → R b c = true → R a c = true
  /-- Variable identity within each clause copy. -/
  varEq : ∀ cIdx (_ : cIdx < p.2.1.length) (k : ℕ), k < d →
    ∀ i₁ (hi₁ : i₁ < p.1.length) i₂ (hi₂ : i₂ < p.1.length),
      p.1[i₁].1 = false → p.1[i₂].1 = false → p.1[i₁].2.1 = p.1[i₂].2.1 →
      R (flatNodeIndex d p.1.length cIdx k i₁) (flatNodeIndex d p.1.length cIdx k i₂) = true
  /-- No function-symbol clash and argument decomposition under `R`. -/
  decomp : ∀ c₁ (_ : c₁ < p.2.1.length) k₁ (_ : k₁ < d) i₁ (hi₁ : i₁ < p.1.length),
    ∀ c₂ (_ : c₂ < p.2.1.length) k₂ (_ : k₂ < d) i₂ (hi₂ : i₂ < p.1.length),
      R (flatNodeIndex d p.1.length c₁ k₁ i₁) (flatNodeIndex d p.1.length c₂ k₂ i₂) = true →
      p.1[i₁].1 = true → p.1[i₂].1 = true →
      p.1[i₁].2.1 = p.1[i₂].2.1 ∧ p.1[i₁].2.2.length = p.1[i₂].2.2.length ∧
      ∀ (t : ℕ) (ht₁ : t < p.1[i₁].2.2.length) (ht₂ : t < p.1[i₂].2.2.length),
        R (flatNodeIndex d p.1.length c₁ k₁ p.1[i₁].2.2[t])
          (flatNodeIndex d p.1.length c₂ k₂ p.1[i₂].2.2[t]) = true
  /-- Irreflexivity of `O`. -/
  irrefl : ∀ a < p.2.1.length * d * p.1.length, O a a = false
  /-- Transitivity of `O`. -/
  otrans : ∀ a < p.2.1.length * d * p.1.length, ∀ b < p.2.1.length * d * p.1.length,
    ∀ c < p.2.1.length * d * p.1.length, O a b = true → O b c = true → O a c = true
  /-- Strict parent-child order modulo `R`. -/
  childLt : ∀ a < p.2.1.length * d * p.1.length,
    ∀ c₂ (_ : c₂ < p.2.1.length) k₂ (_ : k₂ < d) i₂ (hi₂ : i₂ < p.1.length),
      R a (flatNodeIndex d p.1.length c₂ k₂ i₂) = true → p.1[i₂].1 = true →
      ∀ j ∈ p.1[i₂].2.2, O a (flatNodeIndex d p.1.length c₂ k₂ j) = true
  /-- Connection compatibility: every asserted connection links dual literals whose argument
  terms are pairwise `R`-equivalent. -/
  connCompat : ∀ c₁ (hc₁ : c₁ < p.2.1.length) k₁ (_ : k₁ < d)
    pos₁ (hp₁ : pos₁ < p.2.1[c₁].length),
    ∀ c₂ (hc₂ : c₂ < p.2.1.length) k₂ (_ : k₂ < d)
      pos₂ (hp₂ : pos₂ < p.2.1[c₂].length),
      conn c₁ k₁ pos₁ c₂ k₂ pos₂ = true →
      let l₁ := p.2.1[c₁][pos₁]
      let l₂ := p.2.1[c₂][pos₂]
      l₁.1 = !l₂.1 ∧ l₁.2.1 = l₂.2.1 ∧ l₁.2.2.length = l₂.2.2.length ∧
      ∀ (t : ℕ) (ht₁ : t < l₁.2.2.length) (ht₂ : t < l₂.2.2.length),
        R (flatNodeIndex d p.1.length c₁ k₁ l₁.2.2[t])
          (flatNodeIndex d p.1.length c₂ k₂ l₂.2.2[t]) = true

private def termSize {β : Type*} : NatLang.Term β → ℕ
  | .var _ => 1
  | @Term.func _ _ _ _ ts => 1 + ∑ i, termSize (ts i)

private theorem termSize_arg_lt {β : Type*} {n : ℕ} (f : NatLang.Functions n)
    (ts : Fin n → NatLang.Term β) (i : Fin n) :
    termSize (ts i) < termSize (Term.func f ts) := by
  simp only [termSize]
  have hle : termSize (ts i) ≤ ∑ j : Fin n, termSize (ts j) :=
    Finset.single_le_sum (f := fun j ↦ termSize (ts j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private def dagOutRank (N : ℕ) (O : ℕ → ℕ → Bool) (a : ℕ) : ℕ :=
  ((Finset.range N).filter fun b ↦ O a b = true).card

private theorem dagOutRank_lt {N : ℕ} {O : ℕ → ℕ → Bool}
    (hirrefl : ∀ x < N, O x x = false)
    (htrans : ∀ x < N, ∀ y < N, ∀ z < N, O x y = true → O y z = true → O x z = true)
    {a b : ℕ} (ha : a < N) (hb : b < N) (hab : O a b = true) :
    dagOutRank N O b < dagOutRank N O a := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨b, ?_, ?_⟩
    · simp [Finset.mem_range, hb, hab]
    · simp [hirrefl b hb]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
    exact ⟨hz.1, htrans a ha b hb z hz.1 hab hz.2⟩

private def pickFirstVar (p : FlatFOProblem) (d : ℕ)
    (hcpos : 0 < p.2.1.length) (hdpos : 0 < d) (hmpos : 0 < p.1.length)
    (xs : List ℕ) (hxs : ∀ b ∈ xs, b < p.2.1.length * d * p.1.length) :
    NatLang.Term (ofFlat p).CopyVar :=
  match xs with
  | [] => Term.var ((⟨0, by simp [hcpos]⟩, 0), 0)
  | b :: _ =>
    let m := p.1.length
    let nd := p.1.getD (b % m) (false, 0, [])
    Term.var ((⟨(b / m) / d, by
      have hlt := (decode_flatNodeIndex hdpos hmpos (hxs b List.mem_cons_self)).1
      simpa using hlt⟩, (b / m) % d), nd.2.1)

private theorem pickFirstVar_congr (p : FlatFOProblem) (d : ℕ)
    (hcpos : 0 < p.2.1.length) (hdpos : 0 < d) (hmpos : 0 < p.1.length)
    {xs ys : List ℕ} (hxy : xs = ys)
    (hxs : ∀ b ∈ xs, b < p.2.1.length * d * p.1.length)
    (hys : ∀ b ∈ ys, b < p.2.1.length * d * p.1.length) :
    pickFirstVar p d hcpos hdpos hmpos xs hxs = pickFirstVar p d hcpos hdpos hmpos ys hys := by
  subst hxy; rfl

private def dagEvalAux (p : FlatFOProblem) (d : ℕ) (R : ℕ → ℕ → Bool)
    (hcpos : 0 < p.2.1.length) (hdpos : 0 < d) (hmpos : 0 < p.1.length) :
    ℕ → ℕ → NatLang.Term (ofFlat p).CopyVar
  | 0, a =>
    let N := p.2.1.length * d * p.1.length
    let m := p.1.length
    if a < N then
      let funcs := (List.range N).filter fun b ↦
        R a b && (p.1.getD (b % m) (false, 0, [])).1
      match funcs with
      | b :: _ =>
        let nd := p.1.getD (b % m) (false, 0, [])
        Term.func (l := nd.2.2.length) nd.2.1
          (fun _ ↦ Term.var ((⟨0, by simp [hcpos]⟩, 0), 0))
      | [] =>
        pickFirstVar p d hcpos hdpos hmpos ((List.range N).filter fun b ↦ R a b)
          (fun _ hb ↦ List.mem_range.mp (List.mem_filter.mp hb).1)
    else Term.var ((⟨0, by simp [hcpos]⟩, 0), 0)
  | r + 1, a =>
    let N := p.2.1.length * d * p.1.length
    let m := p.1.length
    if a < N then
      let funcs := (List.range N).filter fun b ↦
        R a b && (p.1.getD (b % m) (false, 0, [])).1
      match funcs with
      | b :: _ =>
        let nd := p.1.getD (b % m) (false, 0, [])
        Term.func (l := nd.2.2.length) nd.2.1 fun t ↦
          dagEvalAux p d R hcpos hdpos hmpos r
            (flatNodeIndex d m ((b / m) / d) ((b / m) % d) nd.2.2[t])
      | [] =>
        pickFirstVar p d hcpos hdpos hmpos ((List.range N).filter fun b ↦ R a b)
          (fun _ hb ↦ List.mem_range.mp (List.mem_filter.mp hb).1)
    else Term.var ((⟨0, by simp [hcpos]⟩, 0), 0)

/-- **DAG Congruence-Closure Unification Equivalence**:
For a well-formed `FlatFOProblem` `p`, depth `d`, and connection predicate `conn`, there exists
a first-order global unifier `σ` for all asserted connections if and only if there exist Boolean
matrices `R, O` satisfying `IsDagUnifCert`. -/
theorem dagUnif_iff_unifiable {p : FlatFOProblem} (hwf : p.WellFormed) (d : ℕ)
    (conn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    (∃ R O : ℕ → ℕ → Bool, IsDagUnifCert p d conn R O) ↔
      ∃ σ : (ofFlat p).CopyVar → NatLang.Term (ofFlat p).CopyVar,
        ∀ (u v : BoundedLitOcc (ofFlat p) d),
          conn u.clauseIdx.val u.copyIdx.val u.pos.val
               v.clauseIdx.val v.copyIdx.val v.pos.val = true →
            (((ofFlat p).occLiteral u.toLitOcc).subst σ).IsDual
              (((ofFlat p).occLiteral v.toLitOcc).subst σ) := by
  classical
  obtain ⟨_, hnodesWF, hclWF⟩ := (flatFOProblem_wellFormed_iff p).mp hwf
  have hclLen : (ofFlat p).clauses.length = p.2.1.length := ofFlat_clauses_length p
  constructor
  · rintro ⟨R, O, hcert⟩
    by_cases hN0 : p.2.1.length * d * p.1.length = 0
    · refine ⟨fun x ↦ Term.var x, fun u v hconn ↦ ?_⟩
      have hc1 : u.clauseIdx.val < p.2.1.length := by have := u.clauseIdx.isLt; omega
      have hk1 : u.copyIdx.val < d := u.copyIdx.isLt
      have hc2 : v.clauseIdx.val < p.2.1.length := by have := v.clauseIdx.isLt; omega
      have hk2 : v.copyIdx.val < d := v.copyIdx.isLt
      have hp1 : u.pos.val < p.2.1[u.clauseIdx.val].length :=
        lt_of_lt_of_eq u.pos.isLt (ofFlat_clause_length p u.clauseIdx)
      have hp2 : v.pos.val < p.2.1[v.clauseIdx.val].length :=
        lt_of_lt_of_eq v.pos.isLt (ofFlat_clause_length p v.clauseIdx)
      obtain ⟨hpos, hrel, _, _⟩ :=
        hcert.connCompat u.clauseIdx.val hc1 u.copyIdx.val hk1 u.pos.val hp1
          v.clauseIdx.val hc2 v.copyIdx.val hk2 v.pos.val hp2 hconn
      have hm0 : p.1.length = 0 := by
        have hcd : 0 < p.2.1.length * d := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hc1)
          (Nat.lt_of_le_of_lt (Nat.zero_le _) hk1)
        rcases Nat.mul_eq_zero.mp hN0 with h0 | h0
        · omega
        · exact h0
      have hnil1 : p.2.1[u.clauseIdx.val][u.pos.val].2.2 = [] := by
        cases hlist : p.2.1[u.clauseIdx.val][u.pos.val].2.2 with
        | nil => rfl
        | cons j _ =>
          have hjlt := hclWF _ (List.getElem_mem hc1) _ (List.getElem_mem hp1) j (by simp [hlist])
          omega
      have hnil2 : p.2.1[v.clauseIdx.val][v.pos.val].2.2 = [] := by
        cases hlist : p.2.1[v.clauseIdx.val][v.pos.val].2.2 with
        | nil => rfl
        | cons j _ =>
          have hjlt := hclWF _ (List.getElem_mem hc2) _ (List.getElem_mem hp2) j (by simp [hlist])
          omega
      rw [BoundedLitOcc.toLitOcc_eq, BoundedLitOcc.toLitOcc_eq,
        ofFlat_occLiteral_subst, ofFlat_occLiteral_subst,
        decodeLiteral_subst, decodeLiteral_subst, Literal.isDual_iff]
      simp only [hpos, and_true]
      apply atom_mk_eq_of_eq (by rw [hnil1, hnil2]) hrel
      intro t
      have ht := t.isLt
      simp [hnil1] at ht
    · have hcpos : 0 < p.2.1.length := by
        by_contra h; have hc0 : p.2.1.length = 0 := by omega
        exact hN0 (by simp [hc0])
      have hdpos : 0 < d := by
        by_contra h; have hd0 : d = 0 := by omega
        exact hN0 (by simp [hd0])
      have hmpos : 0 < p.1.length := by
        by_contra h; have hm0 : p.1.length = 0 := by omega
        exact hN0 (by simp [hm0])
      let evalAux := dagEvalAux p d R hcpos hdpos hmpos
      have heval_zero_eq : ∀ (r₂ a : ℕ), a < p.2.1.length * d * p.1.length →
          dagOutRank (p.2.1.length * d * p.1.length) O a = 0 →
          evalAux 0 a = evalAux (r₂ + 1) a := by
        intro r₂ a ha hr0
        simp only [evalAux, dagEvalAux, ha, ↓reduceIte]
        split
        · rename_i b bs hfilt
          have hbmem : b ∈ (List.range (p.2.1.length * d * p.1.length)).filter fun x ↦
              R a x && (p.1.getD (x % p.1.length) (false, 0, [])).1 := by
            rw [hfilt]; exact List.mem_cons_self
          simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at hbmem
          obtain ⟨hbN, hRab, hbfunc⟩ := hbmem
          obtain ⟨hcb, hkb, hib, hbeq⟩ := decode_flatNodeIndex hdpos hmpos hbN
          have hgetb : p.1.getD (b % p.1.length) (false, 0, []) = p.1[b % p.1.length] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib]
          rw [hgetb] at hbfunc
          congr 1
          funext t
          have hmem : (p.1.getD (b % p.1.length) (false, 0, [])).2.2[t] ∈
              p.1[b % p.1.length].2.2 := by
            rw [← hgetb]; exact List.getElem_mem t.isLt
          have hjlt := hnodesWF (b % p.1.length) hib hbfunc _ hmem
          have hOb := hcert.childLt a ha ((b / p.1.length) / d) hcb ((b / p.1.length) % d) hkb
            (b % p.1.length) hib (hbeq.symm ▸ hRab) hbfunc _ hmem
          have hranklt := dagOutRank_lt hcert.irrefl hcert.otrans ha
            (flatNodeIndex_lt hcb hkb (lt_trans hjlt hib)) hOb
          omega
        · rfl
      have heval_indep : ∀ (r₁ r₂ a : ℕ), a < p.2.1.length * d * p.1.length →
          dagOutRank (p.2.1.length * d * p.1.length) O a ≤ r₁ →
          dagOutRank (p.2.1.length * d * p.1.length) O a ≤ r₂ →
          evalAux r₁ a = evalAux r₂ a := by
        intro r₁
        induction r₁ with
        | zero =>
          intro r₂ a ha hr₁ _
          cases r₂ with
          | zero => rfl
          | succ r₂' => exact heval_zero_eq r₂' a ha (Nat.eq_zero_of_le_zero hr₁)
        | succ r₁' ih =>
          intro r₂ a ha hr₁ hr₂
          cases r₂ with
          | zero => exact (heval_zero_eq r₁' a ha (Nat.eq_zero_of_le_zero hr₂)).symm
          | succ r₂' =>
            simp only [evalAux, dagEvalAux, ha, ↓reduceIte]
            split
            · rename_i b bs hfilt
              have hbmem : b ∈ (List.range (p.2.1.length * d * p.1.length)).filter fun x ↦
                  R a x && (p.1.getD (x % p.1.length) (false, 0, [])).1 := by
                rw [hfilt]; exact List.mem_cons_self
              simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at hbmem
              obtain ⟨hbN, hRab, hbfunc⟩ := hbmem
              obtain ⟨hcb, hkb, hib, hbeq⟩ := decode_flatNodeIndex hdpos hmpos hbN
              have hgetb : p.1.getD (b % p.1.length) (false, 0, []) = p.1[b % p.1.length] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib]
              rw [hgetb] at hbfunc
              congr 1
              funext t
              have hmem : (p.1.getD (b % p.1.length) (false, 0, [])).2.2[t] ∈
                  p.1[b % p.1.length].2.2 := by
                rw [← hgetb]; exact List.getElem_mem t.isLt
              have hjlt := hnodesWF (b % p.1.length) hib hbfunc _ hmem
              have hchildN : flatNodeIndex d p.1.length ((b / p.1.length) / d)
                  ((b / p.1.length) % d)
                  (p.1.getD (b % p.1.length) (false, 0, [])).2.2[t] <
                  p.2.1.length * d * p.1.length :=
                flatNodeIndex_lt hcb hkb (lt_trans hjlt hib)
              have hOb : O a (flatNodeIndex d p.1.length ((b / p.1.length) / d)
                  ((b / p.1.length) % d)
                  (p.1.getD (b % p.1.length) (false, 0, [])).2.2[t]) = true :=
                hcert.childLt a ha ((b / p.1.length) / d) hcb ((b / p.1.length) % d) hkb
                  (b % p.1.length) hib (hbeq.symm ▸ hRab) hbfunc _ hmem
              have hranklt := dagOutRank_lt hcert.irrefl hcert.otrans ha hchildN hOb
              exact ih r₂' _ hchildN (by omega) (by omega)
            · rfl
      let eval (a : ℕ) : NatLang.Term (ofFlat p).CopyVar :=
        evalAux (p.2.1.length * d * p.1.length) a
      have hrank_le : ∀ a, dagOutRank (p.2.1.length * d * p.1.length) O a ≤
          p.2.1.length * d * p.1.length := fun a ↦
        le_trans (Finset.card_filter_le _ _) (by simp)
      have heval_R : ∀ a < p.2.1.length * d * p.1.length,
          ∀ b < p.2.1.length * d * p.1.length, R a b = true → eval a = eval b := by
        intro a ha b hb hRab
        have hRiff : ∀ x < p.2.1.length * d * p.1.length, R a x = R b x := by
          intro x hx
          cases hax : R a x with
          | true =>
            symm
            exact hcert.trans b hb a ha x hx (hcert.symm a ha b hb hRab) hax
          | false =>
            cases hbx : R b x with
            | false => rfl
            | true =>
              have := hcert.trans a ha b hb x hx hRab hbx
              simp [hax] at this
        have hfuncs_eq :
            ((List.range (p.2.1.length * d * p.1.length)).filter fun x ↦
              R a x && (p.1.getD (x % p.1.length) (false, 0, [])).1) =
            ((List.range (p.2.1.length * d * p.1.length)).filter fun x ↦
              R b x && (p.1.getD (x % p.1.length) (false, 0, [])).1) := by
          apply List.filter_congr
          intro x hx
          rw [hRiff x (List.mem_range.mp hx)]
        have hvars_eq : ((List.range (p.2.1.length * d * p.1.length)).filter fun x ↦ R a x) =
            ((List.range (p.2.1.length * d * p.1.length)).filter fun x ↦ R b x) := by
          apply List.filter_congr
          intro x hx
          rw [hRiff x (List.mem_range.mp hx)]
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hN0
        simp only [eval, evalAux]
        conv_lhs => rw [hr']
        conv_rhs => rw [hr']
        simp only [dagEvalAux, ha, hb, ↓reduceIte, hfuncs_eq]
        split
        · rfl
        · exact pickFirstVar_congr p d hcpos hdpos hmpos hvars_eq _ _
      let σ : (ofFlat p).CopyVar → NatLang.Term (ofFlat p).CopyVar := fun v ↦
        if v.1.2 < d then
          match (List.range p.1.length).find? fun i ↦
            !(p.1.getD i (false, 0, [])).1 && ((p.1.getD i (false, 0, [])).2.1 == v.2) with
          | some i => eval (flatNodeIndex d p.1.length v.1.1.val v.1.2 i)
          | none => Term.var v
        else
          Term.var v
      have hterm_subst : ∀ (cIdx : ℕ) (hc : cIdx < p.2.1.length) (k : ℕ) (hk : k < d)
          (i : ℕ) (hi : i < p.1.length),
          ((decodeNode p.1 i).relabel (fun x ↦ ((⟨cIdx, by omega⟩, k), x))).subst σ =
            eval (flatNodeIndex d p.1.length cIdx k i) := by
        intro cIdx hc k hk i
        induction i using Nat.strong_induction_on with
        | ind i ih =>
          intro hi
          rcases hnd : p.1[i] with ⟨isF, sym, args⟩
          cases isF with
          | false =>
            rw [decodeNode_var hi hnd]
            simp only [Term.relabel, Term.subst, σ, hk, ↓reduceIte]
            have hex : ∃ j ∈ List.range p.1.length,
                (!(p.1.getD j (false, 0, [])).1 &&
                  ((p.1.getD j (false, 0, [])).2.1 == sym)) = true := by
              refine ⟨i, List.mem_range.mpr hi, ?_⟩
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hnd]
            have hisSome : ((List.range p.1.length).find? fun j ↦
                !(p.1.getD j (false, 0, [])).1 &&
                  ((p.1.getD j (false, 0, [])).2.1 == sym)).isSome = true :=
              List.find?_isSome.mpr hex
            cases hfind : (List.range p.1.length).find? (fun j ↦
                !(p.1.getD j (false, 0, [])).1 && ((p.1.getD j (false, 0, [])).2.1 == sym)) with
            | none => rw [hfind] at hisSome; simp at hisSome
            | some j₀ =>
              have hj₀mem := List.mem_of_find?_eq_some hfind
              have hj₀pred := List.find?_some hfind
              have hj₀lt : j₀ < p.1.length := List.mem_range.mp hj₀mem
              have hgetj₀ : p.1.getD j₀ (false, 0, []) = p.1[j₀] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₀lt]
              rw [hgetj₀] at hj₀pred
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hj₀pred
              have hRji := hcert.varEq cIdx hc k hk j₀ hj₀lt i hi hj₀pred.1 (by simp [hnd])
                (by simp [hnd, hj₀pred.2])
              exact heval_R _ (flatNodeIndex_lt hc hk hj₀lt) _ (flatNodeIndex_lt hc hk hi) hRji
          | true =>
            rw [decodeNode_func hnodesWF hi hnd]
            simp only [Term.relabel, Term.subst]
            have haN : flatNodeIndex d p.1.length cIdx k i < p.2.1.length * d * p.1.length :=
              flatNodeIndex_lt hc hk hi
            obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hN0
            have hselfFunc : flatNodeIndex d p.1.length cIdx k i ∈
                (List.range (p.2.1.length * d * p.1.length)).filter fun b ↦
                R (flatNodeIndex d p.1.length cIdx k i) b &&
                  (p.1.getD (b % p.1.length) (false, 0, [])).1 := by
              simp only [List.mem_filter, List.mem_range, Bool.and_eq_true]
              refine ⟨haN, hcert.refl _ haN, ?_⟩
              have hidxEq : flatNodeIndex d p.1.length cIdx k i % p.1.length = i := by
                simp [flatNodeIndex, Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hi]
              simp [hidxEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hnd]
            have hfiltNe : ((List.range (p.2.1.length * d * p.1.length)).filter fun b ↦
                R (flatNodeIndex d p.1.length cIdx k i) b &&
                  (p.1.getD (b % p.1.length) (false, 0, [])).1) ≠ [] :=
              List.ne_nil_of_mem hselfFunc
            cases hfilt : (List.range (p.2.1.length * d * p.1.length)).filter (fun b ↦
                R (flatNodeIndex d p.1.length cIdx k i) b &&
                  (p.1.getD (b % p.1.length) (false, 0, [])).1) with
            | nil => exact (hfiltNe hfilt).elim
            | cons b bs =>
              have hbmem : b ∈ (List.range (p.2.1.length * d * p.1.length)).filter fun x ↦
                  R (flatNodeIndex d p.1.length cIdx k i) x &&
                    (p.1.getD (x % p.1.length) (false, 0, [])).1 := by
                rw [hfilt]; exact List.mem_cons_self
              simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at hbmem
              obtain ⟨hbN, hRab, hbfunc⟩ := hbmem
              obtain ⟨hcb, hkb, hib, hbeq⟩ := decode_flatNodeIndex hdpos hmpos hbN
              have hgetb : p.1.getD (b % p.1.length) (false, 0, []) = p.1[b % p.1.length] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib]
              rw [hgetb] at hbfunc
              obtain ⟨hsymEq, hlenEq, hargR⟩ := hcert.decomp cIdx hc k hk i hi
                ((b / p.1.length) / d) hcb ((b / p.1.length) % d) hkb (b % p.1.length) hib
                (hbeq.symm ▸ hRab) (by simp [hnd]) hbfunc
              have hEvalUnfold : eval (flatNodeIndex d p.1.length cIdx k i) =
                  Term.func (l := (p.1[b % p.1.length]).2.2.length) (p.1[b % p.1.length]).2.1
                    fun t ↦ eval (flatNodeIndex d p.1.length ((b / p.1.length) / d)
                      ((b / p.1.length) % d) (p.1[b % p.1.length]).2.2[t]) := by
                simp only [eval, evalAux]
                conv_lhs => rw [hr']
                simp only [dagEvalAux, haN, ↓reduceIte, hfilt]
                apply term_func_eq_of_eq (by rw [hgetb]) (by rw [hgetb])
                intro t
                have ht' : t.val < (p.1[b % p.1.length]).2.2.length := by rw [← hgetb]; exact t.isLt
                have hgetArg : (p.1.getD (b % p.1.length) (false, 0, [])).2.2[t] =
                    (p.1[b % p.1.length]).2.2[t.val]'ht' := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib]
                rw [hgetArg]
                have hjlt := hnodesWF (b % p.1.length) hib hbfunc _ (List.getElem_mem ht')
                have hchildN := flatNodeIndex_lt hcb hkb (lt_trans hjlt hib)
                have hOb := hcert.childLt _ haN ((b / p.1.length) / d) hcb
                  ((b / p.1.length) % d) hkb (b % p.1.length) hib (hbeq.symm ▸ hRab) hbfunc _
                  (List.getElem_mem ht')
                have hranklt := dagOutRank_lt hcert.irrefl hcert.otrans haN hchildN hOb
                exact heval_indep r' (p.2.1.length * d * p.1.length) _ hchildN
                  (by have := hrank_le (flatNodeIndex d p.1.length cIdx k i); omega)
                  (hrank_le _)
              rw [hEvalUnfold]
              simp only [hnd] at hsymEq hlenEq hargR
              apply term_func_eq_of_eq hlenEq hsymEq
              intro t
              have hmem : args[t] ∈ p.1[i].2.2 := by rw [hnd]; exact List.getElem_mem t.isLt
              have hjlt := hnodesWF i hi (by simp [hnd]) args[t] hmem
              have ht2 : t.val < (p.1[b % p.1.length]).2.2.length := by omega
              have hjltB := hnodesWF (b % p.1.length) hib hbfunc _ (List.getElem_mem ht2)
              rw [ih args[t] hjlt (lt_trans hjlt hi)]
              exact heval_R _ (flatNodeIndex_lt hc hk (lt_trans hjlt hi)) _
                (flatNodeIndex_lt hcb hkb (lt_trans hjltB hib)) (hargR t.val t.isLt ht2)
      refine ⟨σ, fun u v hconn ↦ ?_⟩
      have hc1 : u.clauseIdx.val < p.2.1.length := by have := u.clauseIdx.isLt; omega
      have hk1 : u.copyIdx.val < d := u.copyIdx.isLt
      have hp1 : u.pos.val < p.2.1[u.clauseIdx.val].length :=
        lt_of_lt_of_eq u.pos.isLt (ofFlat_clause_length p u.clauseIdx)
      have hc2 : v.clauseIdx.val < p.2.1.length := by have := v.clauseIdx.isLt; omega
      have hk2 : v.copyIdx.val < d := v.copyIdx.isLt
      have hp2 : v.pos.val < p.2.1[v.clauseIdx.val].length :=
        lt_of_lt_of_eq v.pos.isLt (ofFlat_clause_length p v.clauseIdx)
      obtain ⟨hpos, hrel, hargLen, hargR⟩ :=
        hcert.connCompat u.clauseIdx.val hc1 u.copyIdx.val hk1 u.pos.val hp1
          v.clauseIdx.val hc2 v.copyIdx.val hk2 v.pos.val hp2 hconn
      rw [BoundedLitOcc.toLitOcc_eq, BoundedLitOcc.toLitOcc_eq,
        ofFlat_occLiteral_subst, ofFlat_occLiteral_subst,
        decodeLiteral_subst, decodeLiteral_subst, Literal.isDual_iff]
      simp only [hpos, and_true]
      apply atom_mk_eq_of_eq hargLen hrel
      intro t
      have ht2 : t.val < p.2.1[v.clauseIdx.val][v.pos.val].2.2.length := by omega
      have hj1 := hclWF _ (List.getElem_mem hc1) _ (List.getElem_mem hp1) _
        (List.getElem_mem t.isLt)
      have hj2 := hclWF _ (List.getElem_mem hc2) _ (List.getElem_mem hp2) _
        (List.getElem_mem ht2)
      have hsubstRel : ∀ (tm : NatLang.Term ℕ) (f : ℕ → (ofFlat p).CopyVar)
          (τ : (ofFlat p).CopyVar → NatLang.Term (ofFlat p).CopyVar),
          (tm.relabel f).subst τ = tm.subst (fun x ↦ τ (f x)) := by
        intro tm f τ
        induction tm with
        | var _ => rfl
        | func g ts ih => simp [Term.relabel, Term.subst, ih]
      have hs1 : (decodeNode p.1 p.2.1[u.clauseIdx.val][u.pos.val].2.2[t]).subst
          (fun x ↦ σ ((u.clauseIdx, u.copyIdx.val), x)) =
          eval (flatNodeIndex d p.1.length u.clauseIdx.val u.copyIdx.val
            p.2.1[u.clauseIdx.val][u.pos.val].2.2[t]) := by
        have h1 := hterm_subst u.clauseIdx.val hc1 u.copyIdx.val hk1 _ hj1
        have h2 := hsubstRel (decodeNode p.1 p.2.1[u.clauseIdx.val][u.pos.val].2.2[t.val])
          (fun x ↦ ((⟨u.clauseIdx.val, by simpa using hc1⟩, u.copyIdx.val), x)) σ
        simpa [Fin.eta] using h2.symm.trans h1
      let t2 : Fin p.2.1[v.clauseIdx.val][v.pos.val].2.2.length := ⟨t.val, ht2⟩
      have hs2 : (decodeNode p.1 p.2.1[v.clauseIdx.val][v.pos.val].2.2[t2]).subst
          (fun x ↦ σ ((v.clauseIdx, v.copyIdx.val), x)) =
          eval (flatNodeIndex d p.1.length v.clauseIdx.val v.copyIdx.val
            p.2.1[v.clauseIdx.val][v.pos.val].2.2[t.val]) := by
        have h1 := hterm_subst v.clauseIdx.val hc2 v.copyIdx.val hk2 _ hj2
        have h2 := hsubstRel (decodeNode p.1 p.2.1[v.clauseIdx.val][v.pos.val].2.2[t.val])
          (fun x ↦ ((⟨v.clauseIdx.val, by simpa using hc2⟩, v.copyIdx.val), x)) σ
        simpa [Fin.eta] using h2.symm.trans h1
      rw [hs1]
      change eval _ = (decodeNode p.1 p.2.1[v.clauseIdx.val][v.pos.val].2.2[t2]).subst _
      rw [hs2]
      exact heval_R _ (flatNodeIndex_lt hc1 hk1 hj1) _ (flatNodeIndex_lt hc2 hk2 hj2)
        (hargR t.val t.isLt ht2)
  · -- `(⇐)` Given a unifier `σ`, construct `R` and `O` directly!
    rintro ⟨σ, hσ⟩
    by_cases hN0 : p.2.1.length * d * p.1.length = 0
    · refine ⟨fun _ _ ↦ false, fun _ _ ↦ false,
        ⟨fun a ha ↦ by omega, fun a ha ↦ by omega, fun a ha ↦ by omega,
         fun cIdx hc k hk i₁ hi₁ ↦ by
           have := flatNodeIndex_lt hc hk hi₁; omega,
         fun c₁ hc₁ k₁ hk₁ i₁ hi₁ ↦ by
           have := flatNodeIndex_lt hc₁ hk₁ hi₁; omega,
         fun a ha ↦ by omega, fun a ha ↦ by omega, fun a ha ↦ by omega, ?_⟩⟩
      intro c₁ hc₁ k₁ hk₁ pos₁ hp₁ c₂ hc₂ k₂ hk₂ pos₂ hp₂ hconn
      let u : BoundedLitOcc (ofFlat p) d :=
        ⟨⟨c₁, by omega⟩, ⟨k₁, hk₁⟩,
          ⟨pos₁, by rw [ofFlat_clause_length p ⟨c₁, by omega⟩]; exact hp₁⟩⟩
      let v : BoundedLitOcc (ofFlat p) d :=
        ⟨⟨c₂, by omega⟩, ⟨k₂, hk₂⟩,
          ⟨pos₂, by rw [ofFlat_clause_length p ⟨c₂, by omega⟩]; exact hp₂⟩⟩
      have hd := hσ u v hconn
      rw [BoundedLitOcc.toLitOcc_eq, BoundedLitOcc.toLitOcc_eq,
        ofFlat_occLiteral_subst, ofFlat_occLiteral_subst,
        decodeLiteral_subst, decodeLiteral_subst, Literal.isDual_iff] at hd
      simp only [u, v] at hd
      rcases hd with ⟨ha, hpos⟩
      obtain ⟨hlen, hrel, _⟩ := atom_mk_inj_all ha
      refine ⟨hpos, hrel, hlen, fun t ht₁ _ ↦ ?_⟩
      have hj1 := hclWF _ (List.getElem_mem hc₁) _ (List.getElem_mem hp₁) _ (List.getElem_mem ht₁)
      have := flatNodeIndex_lt hc₁ hk₁ hj1
      omega
    · have hcpos : 0 < p.2.1.length := by
        by_contra h; have hc0 : p.2.1.length = 0 := by omega
        exact hN0 (by simp [hc0])
      have hdpos : 0 < d := by
        by_contra h; have hd0 : d = 0 := by omega
        exact hN0 (by simp [hd0])
      have hmpos : 0 < p.1.length := by
        by_contra h; have hm0 : p.1.length = 0 := by omega
        exact hN0 (by simp [hm0])
      let termAt (a : ℕ) : NatLang.Term (ofFlat p).CopyVar :=
        if ha : a < p.2.1.length * d * p.1.length then
          (decodeNode p.1 (a % p.1.length)).subst
            (fun x ↦ σ ((⟨(a / p.1.length) / d, by
              have hdec := decode_flatNodeIndex hdpos hmpos ha
              omega⟩, (a / p.1.length) % d), x))
        else
          Term.var ((⟨0, by omega⟩, 0), 0)
      have htermAt_eq : ∀ (cIdx : ℕ) (hc : cIdx < p.2.1.length) (k : ℕ) (hk : k < d)
          (i : ℕ) (hi : i < p.1.length),
          termAt (flatNodeIndex d p.1.length cIdx k i) =
            (decodeNode p.1 i).subst (fun x ↦ σ ((⟨cIdx, by omega⟩, k), x)) := by
        intro cIdx hc k hk i hi
        have haN := flatNodeIndex_lt hc hk hi
        simp only [termAt, haN, ↓reduceDIte]
        have hmod : flatNodeIndex d p.1.length cIdx k i % p.1.length = i := by
          simp [flatNodeIndex, Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hi]
        have hdiv : flatNodeIndex d p.1.length cIdx k i / p.1.length = cIdx * d + k := by
          rw [flatNodeIndex, Nat.mul_comm _ p.1.length, Nat.mul_add_div hmpos,
            Nat.div_eq_of_lt hi, Nat.add_zero]
        have hk' : (cIdx * d + k) % d = k := by
          simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hk]
        have hc' : (cIdx * d + k) / d = cIdx := by
          rw [Nat.mul_comm cIdx d, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hk, Nat.add_zero]
        simp [hmod, hdiv, hk', hc']
      let R : ℕ → ℕ → Bool := fun a b ↦ decide (termAt a = termAt b)
      let O : ℕ → ℕ → Bool := fun a b ↦ decide (termSize (termAt b) < termSize (termAt a))
      refine ⟨R, O, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro a _; simp [R]
      · intro a _ b _ h; simp only [R, decide_eq_true_eq] at h ⊢; exact h.symm
      · intro a _ b _ c' _ h1 h2; simp only [R, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2
      · intro cIdx hc k hk i₁ hi₁ i₂ hi₂ hf₁ hf₂ hsym
        simp only [R, decide_eq_true_eq, htermAt_eq cIdx hc k hk i₁ hi₁,
          htermAt_eq cIdx hc k hk i₂ hi₂]
        rcases h1 : p.1[i₁] with ⟨b₁, x₁, a₁⟩
        rcases h2 : p.1[i₂] with ⟨b₂, x₂, a₂⟩
        simp only [h1, h2] at hf₁ hf₂ hsym
        subst hf₁; subst hf₂; subst hsym
        rw [decodeNode_var hi₁ h1, decodeNode_var hi₂ h2]
      · intro c₁ hc₁ k₁ hk₁ i₁ hi₁ c₂ hc₂ k₂ hk₂ i₂ hi₂ hR hf₁ hf₂
        simp only [R, decide_eq_true_eq, htermAt_eq c₁ hc₁ k₁ hk₁ i₁ hi₁,
          htermAt_eq c₂ hc₂ k₂ hk₂ i₂ hi₂] at hR
        rcases h1 : p.1[i₁] with ⟨b₁, f₁, a₁⟩
        rcases h2 : p.1[i₂] with ⟨b₂, f₂, a₂⟩
        simp only [h1, h2] at hf₁ hf₂
        subst hf₁; subst hf₂
        rw [decodeNode_func hnodesWF hi₁ h1, decodeNode_func hnodesWF hi₂ h2] at hR
        simp only [Term.subst] at hR
        obtain ⟨hlen, hfEq, hargs⟩ := term_func_inj_all hR
        refine ⟨hfEq, hlen, fun t ht₁ ht₂ ↦ ?_⟩
        simp only [R, decide_eq_true_eq]
        have hmem1 : a₁[t] ∈ p.1[i₁].2.2 := by rw [h1]; exact List.getElem_mem ht₁
        have hmem2 : a₂[t] ∈ p.1[i₂].2.2 := by rw [h2]; exact List.getElem_mem ht₂
        have hj1 := hnodesWF i₁ hi₁ (by simp [h1]) a₁[t] hmem1
        have hj2 := hnodesWF i₂ hi₂ (by simp [h2]) a₂[t] hmem2
        rw [htermAt_eq c₁ hc₁ k₁ hk₁ a₁[t] (lt_trans hj1 hi₁),
          htermAt_eq c₂ hc₂ k₂ hk₂ a₂[t] (lt_trans hj2 hi₂)]
        exact hargs t ht₁ ht₂
      · intro a _; simp [O]
      · intro a _ b _ c' _ h1 h2
        simp only [O, decide_eq_true_eq] at h1 h2 ⊢; omega
      · intro a _ c₂ hc₂ k₂ hk₂ i₂ hi₂ hR hf₂ j hj
        simp only [R, decide_eq_true_eq, htermAt_eq c₂ hc₂ k₂ hk₂ i₂ hi₂] at hR
        rcases h2 : p.1[i₂] with ⟨b₂, f₂, a₂⟩
        simp only [h2] at hf₂ hj
        subst hf₂
        have hmem2 : j ∈ p.1[i₂].2.2 := by rw [h2]; exact hj
        have hjlt := hnodesWF i₂ hi₂ (by simp [h2]) j hmem2
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hj
        simp only [O, decide_eq_true_eq, hR,
          htermAt_eq c₂ hc₂ k₂ hk₂ a₂[t] (lt_trans hjlt hi₂),
          decodeNode_func hnodesWF hi₂ h2, Term.subst]
        exact termSize_arg_lt (n := a₂.length) f₂
          (fun i ↦ (decodeNode p.1 a₂[i]).subst (fun x ↦ σ ((⟨c₂, by omega⟩, k₂), x))) ⟨t, ht⟩
      · intro c₁ hc₁ k₁ hk₁ pos₁ hp₁ c₂ hc₂ k₂ hk₂ pos₂ hp₂ hconn
        let u : BoundedLitOcc (ofFlat p) d :=
          ⟨⟨c₁, by omega⟩, ⟨k₁, hk₁⟩,
            ⟨pos₁, by rw [ofFlat_clause_length p ⟨c₁, by omega⟩]; exact hp₁⟩⟩
        let v : BoundedLitOcc (ofFlat p) d :=
          ⟨⟨c₂, by omega⟩, ⟨k₂, hk₂⟩,
            ⟨pos₂, by rw [ofFlat_clause_length p ⟨c₂, by omega⟩]; exact hp₂⟩⟩
        have hd := hσ u v hconn
        rw [BoundedLitOcc.toLitOcc_eq, BoundedLitOcc.toLitOcc_eq,
          ofFlat_occLiteral_subst, ofFlat_occLiteral_subst,
          decodeLiteral_subst, decodeLiteral_subst, Literal.isDual_iff] at hd
        simp only [u, v] at hd
        rcases hd with ⟨ha, hpos⟩
        obtain ⟨hlen, hrel, hargs⟩ := atom_mk_inj_all ha
        refine ⟨hpos, hrel, hlen, fun t ht₁ ht₂ ↦ ?_⟩
        have hj1 := hclWF _ (List.getElem_mem hc₁) _ (List.getElem_mem hp₁) _
          (List.getElem_mem ht₁)
        have hj2 := hclWF _ (List.getElem_mem hc₂) _ (List.getElem_mem hp₂) _
          (List.getElem_mem ht₂)
        simp only [R, decide_eq_true_eq,
          htermAt_eq c₁ hc₁ k₁ hk₁ _ hj1, htermAt_eq c₂ hc₂ k₂ hk₂ _ hj2]
        exact hargs t ht₁ ht₂

end Papers.arxiv_2402_10610
