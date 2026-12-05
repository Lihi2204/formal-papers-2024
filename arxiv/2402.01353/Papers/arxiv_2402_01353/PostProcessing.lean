module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew L. Daggitt, Wen Kokke, Robert
   Atkey, "Compiling High-Level Neural Network Specifications into VNN-LIB Queries",
   arXiv:2402.01353, https://arxiv.org/abs/2402.01353. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01353.Compiler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.11 Post-Processing and Figure 1 VNN-LIB Translation

This module formalizes the vector-equality lowering pass of Section 3.11 (`main.tex:1258`) of
`arXiv:2402.01353` and translates lowered embedding-space queries directly into the Figure 1
VNN-LIB solver query language (`VnnQuery`, `main.tex:562-584`), proving an exact two-way
equivalence with `VnnQuery.Satisfiable`.

## Main definitions

* `Query.NoVecEq`, `conjQueries`, `lowerVecEq`, `lowerVectorEqualities`: converts remaining
  `VectorEquality` atoms into conjunctions of coordinatewise `RealEquality` atoms (`main.tex:1258`).
* `ctxNetworkDims`, `ctxNetworkList`, `ctxToVnnVar`, `toVnnAssertion`, `toVnnQuery`: translates
  lowered embedding-space queries over `ctx.networkApps` into Figure 1 `VnnQuery` trees
  (`main.tex:562-584`).
* `Ctx.NetworkAppsDistinct`, `Ctx.OnlyRealAndVec`: structural invariants for exact VNN-LIB
  embedding-space correspondence.

## Main results

* `lowerVectorEqualities_noVecEq`, `lowerVectorEqualities_inCtx`,
  `lowerVectorEqualities_eval_iff`: exact soundness of vector-equality lowering.
* `flatInputOffset_inj`, `flatOutputOffset_inj`: injectivity of flattened solver variable slots.
* `toVnnQuery_eval_iff`, `toVnnQuery_satisfiable_iff`: exact two-way equivalence between coherent
  embedding-space query satisfiability and Figure 1 `VnnQuery.Satisfiable`.
-/

public section

namespace Papers.arxiv_2402_01353

/-! ### Section 3.11 (Part 1): Lowering `VectorEquality` to Coordinatewise `RealEquality` -/

/-- Predicate asserting that a `Query` contains only scalar assertions (no `VectorEquality`). -/
@[expose] def Query.NoVecEq : Query → Prop
  | .atom (.re _) => True
  | .atom (.ri _) => True
  | .atom (.ve _) => False
  | .conj l r => Query.NoVecEq l ∧ Query.NoVecEq r
  | .disj l r => Query.NoVecEq l ∧ Query.NoVecEq r

/-- Conjoin a list of queries into a `MaybeTrivial Query` (empty list yields `.trivial true`). -/
@[expose] def conjQueries : List Query → MaybeTrivial Query
  | [] => .trivial true
  | [q] => .nonTrivial q
  | q :: qs => andTrivial .conj (.nonTrivial q) (conjQueries qs)

/-- Exact evaluation semantics of `conjQueries`. -/
theorem conjQueries_eval_iff (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ)
    (qs : List Query) :
    (conjQueries qs).eval (Query.eval ρR ρV) ↔ ∀ q ∈ qs, Query.eval ρR ρV q := by
  induction qs with
  | nil => simp [conjQueries]
  | cons q rest ih =>
    cases rest with
    | nil => simp [conjQueries]
    | cons q₂ qs₂ =>
      simp only [conjQueries]
      rw [andTrivial_eval_iff (fun _ _ => Query.eval_conj _ _ _ _), MaybeTrivial.eval_nonTrivial,
        ih]
      simp

/-- `conjQueries` preserves any conjunctive query predicate `P` whenever all elements satisfy it. -/
private theorem conjQueries_forall {P : Query → Prop}
    (hconj : ∀ l r, P l → P r → P (.conj l r)) :
    ∀ (qs : List Query), (∀ q ∈ qs, P q) →
      match conjQueries qs with
      | .trivial _ => True
      | .nonTrivial q => P q
  | [], _ => trivial
  | [q], h => h q List.mem_cons_self
  | q :: q₂ :: qs, h => by
      have hq : P q := h q List.mem_cons_self
      have hrest := conjQueries_forall hconj (q₂ :: qs)
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
      dsimp only [conjQueries]
      cases hc : conjQueries (q₂ :: qs) with
      | trivial b =>
        cases b with
        | false => simp
        | true => simpa using hq
      | nonTrivial qr =>
        rw [hc] at hrest
        simpa using hconj q qr hq hrest

/-- Lower a single `VectorEquality` into a conjunction of coordinatewise `RealEquality` atoms
using registered element variables `ctxElemAt ctx veq.dim` (`main.tex:1258`). -/
@[expose] noncomputable def lowerVecEq (ctx : Ctx) (veq : VectorEquality) : MaybeTrivial Query :=
  conjQueries ((List.finRange veq.dim).map fun i =>
    .atom (.re ⟨veq.expr.projectCoord (ctxElemAt ctx veq.dim) i⟩))

/-- Lower all `VectorEquality` atoms inside a `Query` into scalar `RealEquality` conjunctions
(Section 3.11, `main.tex:1258`). -/
@[expose] noncomputable def lowerVectorEqualities (ctx : Ctx) : Query → MaybeTrivial Query
  | .atom (.re eq) => .nonTrivial (.atom (.re eq))
  | .atom (.ri ineq) => .nonTrivial (.atom (.ri ineq))
  | .atom (.ve veq) => lowerVecEq ctx veq
  | .conj l r => andTrivial .conj (lowerVectorEqualities ctx l) (lowerVectorEqualities ctx r)
  | .disj l r => orTrivial .disj (lowerVectorEqualities ctx l) (lowerVectorEqualities ctx r)

/-- Any non-trivial output of `lowerVectorEqualities` is completely free of `VectorEquality`. -/
theorem lowerVectorEqualities_noVecEq (ctx : Ctx) (q : Query) :
    match lowerVectorEqualities ctx q with
    | .trivial _ => True
    | .nonTrivial q' => Query.NoVecEq q' := by
  induction q with
  | atom a =>
    cases a with
    | re _ => trivial
    | ri _ => trivial
    | ve veq =>
      dsimp only [lowerVectorEqualities, lowerVecEq]
      refine conjQueries_forall (P := Query.NoVecEq) (fun _ _ hl hr => ⟨hl, hr⟩) _ ?_
      intro x hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      trivial
  | conj l r ihl ihr =>
    dsimp only [lowerVectorEqualities]
    cases hl : lowerVectorEqualities ctx l with
    | trivial bl =>
      cases bl with
      | false => simp
      | true =>
        cases hr : lowerVectorEqualities ctx r with
        | trivial _ => simp
        | nonTrivial qr => rw [hr] at ihr; simpa using ihr
    | nonTrivial ql =>
      rw [hl] at ihl
      cases hr : lowerVectorEqualities ctx r with
      | trivial br =>
        cases br with
        | false => simp
        | true => simpa using ihl
      | nonTrivial qr =>
        rw [hr] at ihr
        simp only [andTrivial_nonTrivial, Query.NoVecEq]
        exact ⟨ihl, ihr⟩
  | disj l r ihl ihr =>
    dsimp only [lowerVectorEqualities]
    cases hl : lowerVectorEqualities ctx l with
    | trivial bl =>
      cases bl with
      | true => simp
      | false =>
        cases hr : lowerVectorEqualities ctx r with
        | trivial _ => simp
        | nonTrivial qr => rw [hr] at ihr; simpa using ihr
    | nonTrivial ql =>
      rw [hl] at ihl
      cases hr : lowerVectorEqualities ctx r with
      | trivial br =>
        cases br with
        | true => simp
        | false => simpa using ihl
      | nonTrivial qr =>
        rw [hr] at ihr
        simp only [orTrivial_nonTrivial, Query.NoVecEq]
        exact ⟨ihl, ihr⟩

/-- `lowerVectorEqualities` preserves `Query.InCtx` under `Ctx.CompilerInv`. -/
theorem lowerVectorEqualities_inCtx {nsig : NetworkSig} {ctx : Ctx} (hinv : ctx.CompilerInv nsig)
    {q : Query} (hq : Query.InCtx ctx q) :
    match lowerVectorEqualities ctx q with
    | .trivial _ => True
    | .nonTrivial q' => Query.InCtx ctx q' := by
  induction q with
  | atom a =>
    cases a with
    | re _ => exact hq
    | ri _ => exact hq
    | ve veq =>
      dsimp only [lowerVectorEqualities, lowerVecEq]
      refine conjQueries_forall (P := Query.InCtx ctx) (fun _ _ hl hr => ⟨hl, hr⟩) _ ?_
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
      intro r hr
      obtain ⟨w, hw, rfl⟩ := LinearExpr.projectCoord_references_imp hr
      exact ctxElemAt_boundVars hinv (hq w hw) i
  | conj l r ihl ihr =>
    have ihl' := ihl hq.1
    have ihr' := ihr hq.2
    dsimp only [lowerVectorEqualities]
    cases hl : lowerVectorEqualities ctx l with
    | trivial bl =>
      cases bl with
      | false => simp
      | true =>
        cases hr : lowerVectorEqualities ctx r with
        | trivial _ => simp
        | nonTrivial qr => rw [hr] at ihr'; simpa using ihr'
    | nonTrivial ql =>
      rw [hl] at ihl'
      cases hr : lowerVectorEqualities ctx r with
      | trivial br =>
        cases br with
        | false => simp
        | true => simpa using ihl'
      | nonTrivial qr =>
        rw [hr] at ihr'
        simp only [andTrivial_nonTrivial]
        exact ⟨ihl', ihr'⟩
  | disj l r ihl ihr =>
    have ihl' := ihl hq.1
    have ihr' := ihr hq.2
    dsimp only [lowerVectorEqualities]
    cases hl : lowerVectorEqualities ctx l with
    | trivial bl =>
      cases bl with
      | true => simp
      | false =>
        cases hr : lowerVectorEqualities ctx r with
        | trivial _ => simp
        | nonTrivial qr => rw [hr] at ihr'; simpa using ihr'
    | nonTrivial ql =>
      rw [hl] at ihl'
      cases hr : lowerVectorEqualities ctx r with
      | trivial br =>
        cases br with
        | true => simp
        | false => simpa using ihl'
      | nonTrivial qr =>
        rw [hr] at ihr'
        simp only [orTrivial_nonTrivial]
        exact ⟨ihl', ihr'⟩

/-- **Soundness of `lowerVectorEqualities`** (Section 3.11, `main.tex:1258`):
lowering every `VectorEquality` into coordinatewise `RealEquality`s preserves exact evaluation on
every `CtxCoherent` valuation. -/
theorem lowerVectorEqualities_eval_iff {nsig : NetworkSig} {nets : NetworkInterp nsig}
    {ctx : Ctx} (hinv : ctx.CompilerInv nsig) {ρ : EnvVal ctx.boundVars}
    (hcoh : CtxCoherent nets ctx ρ) {q : Query} (hq : Query.InCtx ctx q) :
    (lowerVectorEqualities ctx q).eval (Query.eval (extractRealVal ρ) (extractVecVal ρ)) ↔
      Query.eval (extractRealVal ρ) (extractVecVal ρ) q := by
  induction q with
  | atom a =>
    cases a with
    | re _ => simp [lowerVectorEqualities]
    | ri _ => simp [lowerVectorEqualities]
    | ve veq =>
      simp only [lowerVectorEqualities, lowerVecEq, conjQueries_eval_iff, List.mem_map,
        forall_exists_index, and_imp, List.mem_finRange, true_implies, Query.eval_atom,
        Assertion.eval_ve, VectorEquality.eval_iff]
      have hcoord : ∀ i : Fin veq.dim,
          (veq.expr.projectCoord (ctxElemAt ctx veq.dim) i).evalReal (extractRealVal ρ) =
            veq.expr.evalVec (fun w => extractVecVal ρ w veq.dim) i := fun i =>
        LinearExpr.evalReal_projectCoord (ctxElemAt ctx veq.dim) (extractRealVal ρ)
          (fun w => extractVecVal ρ w veq.dim) veq.expr i
          (fun w hw => extractVecVal_eq_extractRealVal_ctxElemAt hinv hcoh (hq w hw) i)
      constructor
      · intro h i
        have hi := h _ i rfl
        simp only [Query.eval_atom, Assertion.eval_re, RealEquality.eval_iff, hcoord i] at hi
        exact hi
      · rintro h _ i rfl
        simp only [Query.eval_atom, Assertion.eval_re, RealEquality.eval_iff, hcoord i]
        exact h i
  | conj l r ihl ihr =>
    dsimp only [lowerVectorEqualities]
    rw [andTrivial_eval_iff (fun _ _ => Query.eval_conj _ _ _ _), ihl hq.1, ihr hq.2,
      Query.eval_conj]
  | disj l r ihl ihr =>
    dsimp only [lowerVectorEqualities]
    rw [orTrivial_eval_iff (fun _ _ => Query.eval_disj _ _ _ _), ihl hq.1, ihr hq.2,
      Query.eval_disj]

/-! ### Figure 1 VNN-LIB Query Translation & `VnnQuery.Satisfiable` Soundness -/

/-- Helper: `flatInputOffset` increases by at least `dims[a].1` from `a` to any `b > a`. -/
private theorem flatInputOffset_add_le_of_lt (dims : List (ℕ × ℕ)) {a b : ℕ}
    (hab : a < b) (hb : b < dims.length) :
    flatInputOffset dims a + dims[a].1 ≤ flatInputOffset dims b := by
  induction dims generalizing a b with
  | nil => cases hb
  | cons d ds ih =>
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [flatInputOffset_zero, flatInputOffset_cons_succ, zero_add,
          List.getElem_cons_zero]
        exact Nat.le_add_right _ _
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [flatInputOffset_cons_succ, List.getElem_cons_succ, Nat.add_assoc]
        exact Nat.add_le_add_left (ih (by omega) (by simpa using hb)) d.1

/-- Helper: `flatOutputOffset` increases by at least `dims[a].2` from `a` to any `b > a`. -/
private theorem flatOutputOffset_add_le_of_lt (dims : List (ℕ × ℕ)) {a b : ℕ}
    (hab : a < b) (hb : b < dims.length) :
    flatOutputOffset dims a + dims[a].2 ≤ flatOutputOffset dims b := by
  induction dims generalizing a b with
  | nil => cases hb
  | cons d ds ih =>
    cases a with
    | zero =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [flatOutputOffset_zero, flatOutputOffset_cons_succ, zero_add,
          List.getElem_cons_zero]
        exact Nat.le_add_right _ _
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [flatOutputOffset_cons_succ, List.getElem_cons_succ, Nat.add_assoc]
        exact Nat.add_le_add_left (ih (by omega) (by simpa using hb)) d.2

/-- Flat input index slots `(a, i) ↦ flatInputOffset dims a + i` are injective across all
networks `a < dims.length` and coordinates `i < dims[a].1`. -/
theorem flatInputOffset_inj (dims : List (ℕ × ℕ)) {a b : Fin dims.length}
    {i : Fin dims[a].1} {j : Fin dims[b].1}
    (heq : flatInputOffset dims a.1 + i.1 = flatInputOffset dims b.1 + j.1) :
    a = b ∧ i.1 = j.1 := by
  have hi : i.1 < dims[a.1].1 := i.2
  have hj : j.1 < dims[b.1].1 := j.2
  rcases lt_trichotomy a.1 b.1 with hlt | heq_ab | hgt
  · have h := flatInputOffset_add_le_of_lt dims hlt b.2
    omega
  · have hab : a = b := Fin.ext heq_ab
    subst hab
    exact ⟨rfl, by omega⟩
  · have h := flatInputOffset_add_le_of_lt dims hgt a.2
    omega

/-- Flat output index slots `(a, i) ↦ flatOutputOffset dims a + i` are injective across all
networks `a < dims.length` and coordinates `i < dims[a].2`. -/
theorem flatOutputOffset_inj (dims : List (ℕ × ℕ)) {a b : Fin dims.length}
    {i : Fin dims[a].2} {j : Fin dims[b].2}
    (heq : flatOutputOffset dims a.1 + i.1 = flatOutputOffset dims b.1 + j.1) :
    a = b ∧ i.1 = j.1 := by
  have hi : i.1 < dims[a.1].2 := i.2
  have hj : j.1 < dims[b.1].2 := j.2
  rcases lt_trichotomy a.1 b.1 with hlt | heq_ab | hgt
  · have h := flatOutputOffset_add_le_of_lt dims hlt b.2
    omega
  · have hab : a = b := Fin.ext heq_ab
    subst hab
    exact ⟨rfl, by omega⟩
  · have h := flatOutputOffset_add_le_of_lt dims hgt a.2
    omega

/-- Dimensions list `(m_a, n_a)` extracted from `ctx.networkApps`. -/
@[expose] def ctxNetworkDims (ctx : Ctx) : List (ℕ × ℕ) :=
  ctx.networkApps.map (fun r => (r.inputDim, r.outputDim))

/-- Concrete family of neural networks indexed by `a : Fin (ctxNetworkDims ctx).length` extracted
from a `NetworkInterp` and well-formed `ctx`. -/
@[expose] def ctxNetworkList {nsig : NetworkSig} (nets : NetworkInterp nsig) {ctx : Ctx}
    (hwf : ctx.WellFormed nsig) (a : Fin (ctxNetworkDims ctx).length) :
    (Fin (ctxNetworkDims ctx)[a].1 → ℝ) → (Fin (ctxNetworkDims ctx)[a].2 → ℝ) :=
  let ha : a.1 < ctx.networkApps.length := by simpa [ctxNetworkDims] using a.2
  let appRec := ctx.networkApps[a.1]'ha
  have hsig : nsig appRec.networkId = some (appRec.inputDim, appRec.outputDim) :=
    (hwf.networkApps_valid appRec (List.getElem_mem ha)).1
  have hdim1 : (ctxNetworkDims ctx)[a].1 = appRec.inputDim := by
    change (ctxNetworkDims ctx)[a.1].1 = appRec.inputDim; simp [ctxNetworkDims, appRec]
  have hdim2 : (ctxNetworkDims ctx)[a].2 = appRec.outputDim := by
    change (ctxNetworkDims ctx)[a.1].2 = appRec.outputDim; simp [ctxNetworkDims, appRec]
  fun x j =>
    nets.eval appRec.networkId appRec.inputDim appRec.outputDim hsig
      (fun i => x ⟨i.1, by rw [hdim1]; exact i.2⟩)
      ⟨j.1, by rw [← hdim2]; exact j.2⟩

/-- Map a scalar embedding-space real variable `r` to its Figure 1 `VnnVar` (`Xᵢ` or `Yⱼ`)
relative to the network application records in `ctx`. -/
@[expose] def ctxToVnnVar (ctx : Ctx) (r : RealVar) : Option VnnVar :=
  let dims := ctxNetworkDims ctx
  (List.finRange ctx.networkApps.length).findSome? fun a =>
    let appRec := ctx.networkApps[a]
    match (List.finRange appRec.inputDim).find?
        (fun i => ctxElemAt ctx appRec.inputDim appRec.inputVar i == r) with
    | some i => some (.input (flatInputOffset dims a.1 + i.1))
    | none =>
      match (List.finRange appRec.outputDim).find?
          (fun j => ctxElemAt ctx appRec.outputDim appRec.outputVar j == r) with
      | some j => some (.output (flatOutputOffset dims a.1 + j.1))
      | none => none

/-- Translate a scalar `Assertion` into a Figure 1 `VnnAssertion` via `varMap`. Returns `none`
on unlowered `VectorEquality` atoms or any variable outside `varMap`'s domain. -/
@[expose] noncomputable def toVnnAssertion (varMap : RealVar → Option VnnVar) :
    Assertion → Option VnnAssertion
  | .re eq =>
      by
        classical
        exact if ∀ v ∈ eq.expr.coeffs.support, (varMap v).isSome then
          some ⟨Finsupp.mapDomain (fun v => (varMap v).getD (.input 0)) eq.expr.coeffs,
            .eq, -eq.expr.const⟩
        else none
  | .ri ineq =>
      by
        classical
        exact if ∀ v ∈ ineq.expr.coeffs.support, (varMap v).isSome then
          some ⟨Finsupp.mapDomain (fun v => (varMap v).getD (.input 0)) ineq.expr.coeffs,
            .order ineq.op, -ineq.expr.const⟩
        else none
  | .ve _ => none

/-- Translate a lowered `Query` into a Figure 1 `VnnQuery` via `varMap`. -/
@[expose] noncomputable def toVnnQuery (varMap : RealVar → Option VnnVar) :
    Query → Option VnnQuery
  | .atom a => (toVnnAssertion varMap a).map .atom
  | .conj l r => do
      let vl ← toVnnQuery varMap l
      let vr ← toVnnQuery varMap r
      some (.conj vl vr)
  | .disj l r => do
      let vl ← toVnnQuery varMap l
      let vr ← toVnnQuery varMap r
      some (.disj vl vr)

/-- Evaluating a `VnnVar` under flattened `(X, Y)`. -/
private def evalVnnVar (X Y : ℕ → ℝ) : VnnVar → ℝ
  | .input i => X i
  | .output j => Y j

/-- Helper: `Finsupp.mapDomain` preserves linear sums on any valuation agreeing with `varMap`. -/
private theorem sum_mapDomain_vnn (varMap : RealVar → Option VnnVar)
    (ρR : RealVar → ℝ) (X Y : ℕ → ℝ)
    (hagree : ∀ v w, varMap v = some w → ρR v = evalVnnVar X Y w)
    (coeffs : RealVar →₀ ℝ) (hdom : ∀ v ∈ coeffs.support, (varMap v).isSome) :
    (Finsupp.mapDomain (fun v => (varMap v).getD (.input 0)) coeffs).sum
      (fun w c => c * evalVnnVar X Y w) = coeffs.sum (fun v c => c * ρR v) := by
  rw [Finsupp.sum_mapDomain_index (fun _ => by ring) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hsome := Option.isSome_iff_exists.1 (hdom v hv)
  rcases hsome with ⟨w, hw⟩
  simp only [hw, Option.getD_some]
  rw [hagree v w hw]

/-- Exact evaluation soundness of `toVnnAssertion`. -/
theorem toVnnAssertion_eval_iff (varMap : RealVar → Option VnnVar)
    (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (X Y : ℕ → ℝ)
    (hagree : ∀ v w, varMap v = some w →
      ρR v = match w with | .input i => X i | .output j => Y j)
    {a : Assertion} {va : VnnAssertion} (h : toVnnAssertion varMap a = some va) :
    va.eval X Y ↔ a.eval ρR ρV := by
  have hagree' : ∀ v w, varMap v = some w → ρR v = evalVnnVar X Y w := fun v w hw => by
    cases w <;> exact hagree v _ hw
  cases a with
  | ve _ => simp [toVnnAssertion] at h
  | re eq =>
    dsimp only [toVnnAssertion] at h
    split_ifs at h with hdom
    cases Option.some.inj h
    simp only [VnnAssertion.eval_iff, VnnRel.eval_eq, Assertion.eval_re, RealEquality.eval_iff,
      LinearExpr.evalReal_eq_sum]
    have hsum := sum_mapDomain_vnn varMap ρR X Y hagree' eq.expr.coeffs hdom
    change (Finsupp.mapDomain (fun v => (varMap v).getD (.input 0)) eq.expr.coeffs).sum
      (fun w c => c * evalVnnVar X Y w) = -eq.expr.const ↔ _
    rw [hsum]
    exact ⟨fun he => by linarith, fun he => by linarith⟩
  | ri ineq =>
    dsimp only [toVnnAssertion] at h
    split_ifs at h with hdom
    cases Option.some.inj h
    simp only [VnnAssertion.eval_iff, VnnRel.eval_order, Assertion.eval_ri, RealInequality.eval_iff,
      LinearExpr.evalReal_eq_sum]
    have hsum := sum_mapDomain_vnn varMap ρR X Y hagree' ineq.expr.coeffs hdom
    change ineq.op.eval
      ((Finsupp.mapDomain (fun v => (varMap v).getD (.input 0)) ineq.expr.coeffs).sum
        (fun w c => c * evalVnnVar X Y w)) (-ineq.expr.const) ↔ _
    rw [hsum]
    cases ineq.op <;>
      simp only [OrderOp.eval_lt, OrderOp.eval_le, OrderOp.eval_gt, OrderOp.eval_ge] <;>
      constructor <;> intro he <;> linarith

/-- Exact evaluation soundness of `toVnnQuery`. -/
theorem toVnnQuery_eval_iff (varMap : RealVar → Option VnnVar)
    (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (X Y : ℕ → ℝ)
    (hagree : ∀ v w, varMap v = some w →
      ρR v = match w with | .input i => X i | .output j => Y j)
    {q : Query} {vq : VnnQuery} (h : toVnnQuery varMap q = some vq) :
    vq.eval X Y ↔ Query.eval ρR ρV q := by
  induction q generalizing vq with
  | atom a =>
    simp only [toVnnQuery, Option.map_eq_some_iff] at h
    rcases h with ⟨va, hva, rfl⟩
    simp only [VnnQuery.eval_atom, Query.eval_atom]
    exact toVnnAssertion_eval_iff varMap ρR ρV X Y hagree hva
  | conj l r ihl ihr =>
    simp only [toVnnQuery, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨vl, hvl, vr, hvr, rfl⟩
    simp only [VnnQuery.eval_conj, Query.eval_conj]
    exact and_congr (ihl hvl) (ihr hvr)
  | disj l r ihl ihr =>
    simp only [toVnnQuery, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    rcases h with ⟨vl, hvl, vr, hvr, rfl⟩
    simp only [VnnQuery.eval_disj, Query.eval_disj]
    exact or_congr (ihl hvl) (ihr hvr)

/-- Structural invariant asserting that all network input and output vector variables recorded in
`ctx.networkApps` are pairwise distinct (guaranteed by `elimNetworkApplication`). -/
structure Ctx.NetworkAppsDistinct (ctx : Ctx) : Prop where
  /-- Each network application has distinct input and output vector variables. -/
  in_ne_out : ∀ a : Fin ctx.networkApps.length,
    ctx.networkApps[a].inputVar ≠ ctx.networkApps[a].outputVar
  /-- Distinct network applications have pairwise disjoint input/output vector variables. -/
  pairwise_disjoint : ∀ a b : Fin ctx.networkApps.length, a ≠ b →
    ctx.networkApps[a].inputVar ≠ ctx.networkApps[b].inputVar ∧
    ctx.networkApps[a].inputVar ≠ ctx.networkApps[b].outputVar ∧
    ctx.networkApps[a].outputVar ≠ ctx.networkApps[b].inputVar ∧
    ctx.networkApps[a].outputVar ≠ ctx.networkApps[b].outputVar

/-- Every bound variable in a compiler context has type `.real` or `.vec .real n` (because only
`addRealVar` and `addVectorVar` extend `ctx.boundVars`). -/
@[expose] def Ctx.OnlyRealAndVec (ctx : Ctx) : Prop :=
  ∀ τ ∈ ctx.boundVars, τ = .real ∨ ∃ n, τ = .vec .real n

/-- Characterization of `ctxToVnnVar ctx r = some w`. -/
private theorem ctxToVnnVar_eq_some_imp {ctx : Ctx} {r : RealVar} {w : VnnVar}
    (h : ctxToVnnVar ctx r = some w) :
    (∃ (a : Fin ctx.networkApps.length) (i : Fin ctx.networkApps[a].inputDim),
      ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar i = r ∧
      w = .input (flatInputOffset (ctxNetworkDims ctx) a.1 + i.1)) ∨
    (∃ (a : Fin ctx.networkApps.length) (j : Fin ctx.networkApps[a].outputDim),
      ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar j = r ∧
      w = .output (flatOutputOffset (ctxNetworkDims ctx) a.1 + j.1)) := by
  dsimp only [ctxToVnnVar] at h
  obtain ⟨a, _, ha_some⟩ := List.exists_of_findSome?_eq_some h
  cases hfin : (List.finRange ctx.networkApps[a].inputDim).find?
      (fun i => ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar i == r) with
  | some i =>
    rw [hfin] at ha_some
    cases Option.some.inj ha_some
    have hbeq := List.find?_some hfin
    exact Or.inl ⟨a, i, beq_iff_eq.1 hbeq, rfl⟩
  | none =>
    rw [hfin] at ha_some
    dsimp only at ha_some
    cases hfout : (List.finRange ctx.networkApps[a].outputDim).find?
        (fun j => ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar j == r)
        with
    | some j =>
      rw [hfout] at ha_some
      cases Option.some.inj ha_some
      have hbeq := List.find?_some hfout
      exact Or.inr ⟨a, j, beq_iff_eq.1 hbeq, rfl⟩
    | none =>
      rw [hfout] at ha_some
      cases ha_some

/-- Under `Ctx.CompilerInv`, distinct typed vector variables have pairwise disjoint element real
variables across arbitrary dimensions `n₁, n₂`. -/
theorem networkApp_elems_disjoint {nsig : NetworkSig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) {v₁ v₂ : VectorVar} {n₁ n₂ : ℕ}
    (hv₁ : ctx.boundVars[v₁]? = some (.vec .real n₁))
    (hv₂ : ctx.boundVars[v₂]? = some (.vec .real n₂))
    (hne : v₁ ≠ v₂) (i : Fin n₁) (j : Fin n₂) :
    ctxElemAt ctx n₁ v₁ i ≠ ctxElemAt ctx n₂ v₂ j := by
  obtain ⟨e₁, hm₁⟩ := hinv.all_vec_registered v₁ n₁ hv₁
  obtain ⟨e₂, hm₂⟩ := hinv.all_vec_registered v₂ n₂ hv₂
  have hl₁ : e₁.length = n₁ := by
    have h := (hinv.wf.vectorVars_valid (v₁, e₁) hm₁).1; rw [h] at hv₁
    cases Option.some.inj hv₁; rfl
  have hl₂ : e₂.length = n₂ := by
    have h := (hinv.wf.vectorVars_valid (v₂, e₂) hm₂).1; rw [h] at hv₂
    cases Option.some.inj hv₂; rfl
  rw [ctxElemAt_eq hinv.wf hm₁ hl₁ i, ctxElemAt_eq hinv.wf hm₂ hl₂ j]
  exact hinv.elems_disjoint (v₁, e₁) hm₁ (v₂, e₂) hm₂ hne
    _ (List.getElem_mem _) _ (List.getElem_mem _)

private theorem list_findSome?_unique {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) {a : α} {b : β}, a ∈ l → f a = some b →
      (∀ x ∈ l, x ≠ a → f x = none) → l.findSome? f = some b
  | [], _, _, h, _, _ => nomatch h
  | x :: xs, a, b, hmem, hfa, hnone => by
    by_cases hxa : x = a
    · subst hxa; simp [hfa]
    · simp only [List.findSome?_cons, hnone x (List.mem_cons_self ..) hxa]
      exact list_findSome?_unique f xs (List.mem_of_ne_of_mem (Ne.symm hxa) hmem) hfa
        (fun y hy => hnone y (List.mem_cons_of_mem _ hy))

private theorem list_find?_unique {α : Type*} (p : α → Bool) :
    ∀ (l : List α) {a : α}, a ∈ l → p a = true →
      (∀ x ∈ l, x ≠ a → p x = false) → l.find? p = some a
  | [], _, h, _, _ => nomatch h
  | x :: xs, a, hmem, hpa, hfalse => by
    by_cases hxa : x = a
    · subst hxa; simp [hpa]
    · simp only [List.find?_cons, hfalse x (List.mem_cons_self ..) hxa]
      exact list_find?_unique p xs (List.mem_of_ne_of_mem (Ne.symm hxa) hmem) hpa
        (fun y hy => hfalse y (List.mem_cons_of_mem _ hy))

/-- Under `Ctx.CompilerInv` and `Ctx.NetworkAppsDistinct`, `ctxToVnnVar` maps the `i`-th input
element variable of network application `a` to `VnnVar.input (flatInputOffset dims a + i)`. -/
theorem ctxToVnnVar_elem_in {nsig : NetworkSig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) (hdist : ctx.NetworkAppsDistinct)
    (a : Fin ctx.networkApps.length) (i : Fin ctx.networkApps[a].inputDim) :
    ctxToVnnVar ctx (ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar i) =
      some (.input (flatInputOffset (ctxNetworkDims ctx) a.1 + i.1)) := by
  dsimp only [ctxToVnnVar]
  have hi_a := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.1
  obtain ⟨elems, hmem⟩ := hinv.all_vec_registered _ _ hi_a
  have hlen : elems.length = ctx.networkApps[a].inputDim := by
    have h1 := Option.some.inj ((hinv.wf.vectorVars_valid (_, elems) hmem).1.symm.trans hi_a)
    injection h1
  refine list_findSome?_unique _ (List.finRange ctx.networkApps.length) (List.mem_finRange a) ?_ ?_
  · have hfind : (List.finRange ctx.networkApps[a].inputDim).find?
        (fun k => ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar k ==
          ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar i) = some i := by
      refine list_find?_unique _ _ (List.mem_finRange i) (by simp) fun k _ hne => ?_
      simp only [beq_eq_false_iff_ne]
      exact fun heq => hne (ctxElemAt_injective hinv.wf hmem hlen heq)
    rw [hfind]
  · intro a' _ hne
    have hdis := hdist.pairwise_disjoint a' a hne
    have hi_a' := (hinv.wf.networkApps_valid ctx.networkApps[a'] (List.getElem_mem a'.2)).2.1
    have ho_a' := (hinv.wf.networkApps_valid ctx.networkApps[a'] (List.getElem_mem a'.2)).2.2
    have h1 : (List.finRange ctx.networkApps[a'].inputDim).find?
        (fun k => ctxElemAt ctx ctx.networkApps[a'].inputDim ctx.networkApps[a'].inputVar k ==
          ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar i) = none := by
      rw [List.find?_eq_none]
      intro k _; simp only [beq_iff_eq]
      exact networkApp_elems_disjoint hinv hi_a' hi_a hdis.1 k i
    have h2 : (List.finRange ctx.networkApps[a'].outputDim).find?
        (fun k => ctxElemAt ctx ctx.networkApps[a'].outputDim ctx.networkApps[a'].outputVar k ==
          ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar i) = none := by
      rw [List.find?_eq_none]
      intro k _; simp only [beq_iff_eq]
      exact networkApp_elems_disjoint hinv ho_a' hi_a hdis.2.2.1 k i
    rw [h1, h2]

/-- Under `Ctx.CompilerInv` and `Ctx.NetworkAppsDistinct`, `ctxToVnnVar` maps the `j`-th output
element variable of network application `a` to `VnnVar.output (flatOutputOffset dims a + j)`. -/
theorem ctxToVnnVar_elem_out {nsig : NetworkSig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) (hdist : ctx.NetworkAppsDistinct)
    (a : Fin ctx.networkApps.length) (j : Fin ctx.networkApps[a].outputDim) :
    ctxToVnnVar ctx (ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar j) =
      some (.output (flatOutputOffset (ctxNetworkDims ctx) a.1 + j.1)) := by
  dsimp only [ctxToVnnVar]
  have hi_a := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.1
  have ho_a := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.2
  obtain ⟨elems, hmem⟩ := hinv.all_vec_registered _ _ ho_a
  have hlen : elems.length = ctx.networkApps[a].outputDim := by
    have h1 := Option.some.inj ((hinv.wf.vectorVars_valid (_, elems) hmem).1.symm.trans ho_a)
    injection h1
  refine list_findSome?_unique _ (List.finRange ctx.networkApps.length) (List.mem_finRange a) ?_ ?_
  · have h1 : (List.finRange ctx.networkApps[a].inputDim).find?
        (fun k => ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar k ==
          ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar j) = none := by
      rw [List.find?_eq_none]
      intro k _; simp only [beq_iff_eq]
      exact networkApp_elems_disjoint hinv hi_a ho_a (hdist.in_ne_out a) k j
    have h2 : (List.finRange ctx.networkApps[a].outputDim).find?
        (fun k => ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar k ==
          ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar j) = some j := by
      refine list_find?_unique _ _ (List.mem_finRange j) (by simp) fun k _ hne => ?_
      simp only [beq_eq_false_iff_ne]
      exact fun heq => hne (ctxElemAt_injective hinv.wf hmem hlen heq)
    rw [h1, h2]
  · intro a' _ hne
    have hdis := hdist.pairwise_disjoint a' a hne
    have hi_a' := (hinv.wf.networkApps_valid ctx.networkApps[a'] (List.getElem_mem a'.2)).2.1
    have ho_a' := (hinv.wf.networkApps_valid ctx.networkApps[a'] (List.getElem_mem a'.2)).2.2
    have h1 : (List.finRange ctx.networkApps[a'].inputDim).find?
        (fun k => ctxElemAt ctx ctx.networkApps[a'].inputDim ctx.networkApps[a'].inputVar k ==
          ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar j) = none := by
      rw [List.find?_eq_none]
      intro k _; simp only [beq_iff_eq]
      exact networkApp_elems_disjoint hinv hi_a' ho_a hdis.2.1 k j
    have h2 : (List.finRange ctx.networkApps[a'].outputDim).find?
        (fun k => ctxElemAt ctx ctx.networkApps[a'].outputDim ctx.networkApps[a'].outputVar k ==
          ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar j) = none := by
      rw [List.find?_eq_none]
      intro k _; simp only [beq_iff_eq]
      exact networkApp_elems_disjoint hinv ho_a' ho_a hdis.2.2.2 k j
    rw [h1, h2]

/-- Translation of a `RealInequality` whose referenced variables lie in `varMap`'s domain. -/
theorem toVnnAssertion_ri (varMap : RealVar → Option VnnVar) (ineq : RealInequality)
    (hdom : ∀ v ∈ ineq.expr.coeffs.support, (varMap v).isSome) :
    toVnnAssertion varMap (.ri ineq) =
      some ⟨Finsupp.mapDomain (fun v => (varMap v).getD (.input 0)) ineq.expr.coeffs,
        .order ineq.op, -ineq.expr.const⟩ := by
  classical
  dsimp only [toVnnAssertion]; rw [ite_eq_left hdom]

/-- Equation lemma for `toVnnQuery` on an atomic assertion. -/
@[simp] theorem toVnnQuery_atom (varMap : RealVar → Option VnnVar) (a : Assertion) :
    toVnnQuery varMap (.atom a) = (toVnnAssertion varMap a).map .atom := rfl

/-- Equation lemma for `toVnnQuery` on a conjunction. -/
@[simp] theorem toVnnQuery_conj (varMap : RealVar → Option VnnVar) (l r : Query) :
    toVnnQuery varMap (.conj l r) =
      (toVnnQuery varMap l).bind fun vl =>
        (toVnnQuery varMap r).bind fun vr => some (.conj vl vr) := rfl

/-- Evaluating `ctxNetworkList` at index `a` invokes `nets.eval` on `ctx.networkApps[a]`. -/
theorem ctxNetworkList_apply {nsig : NetworkSig} (nets : NetworkInterp nsig) {ctx : Ctx}
    (hwf : ctx.WellFormed nsig) (a : Fin (ctxNetworkDims ctx).length)
    (ha : a.1 < ctx.networkApps.length)
    (hsig : nsig ctx.networkApps[a.1].networkId =
      some (ctx.networkApps[a.1].inputDim, ctx.networkApps[a.1].outputDim))
    (x : Fin (ctxNetworkDims ctx)[a].1 → ℝ) (j : Fin (ctxNetworkDims ctx)[a].2)
    (hdim1 : (ctxNetworkDims ctx)[a].1 = ctx.networkApps[a.1].inputDim)
    (hdim2 : (ctxNetworkDims ctx)[a].2 = ctx.networkApps[a.1].outputDim) :
    ctxNetworkList nets hwf a x j =
      nets.eval ctx.networkApps[a.1].networkId ctx.networkApps[a.1].inputDim
        ctx.networkApps[a.1].outputDim hsig
        (fun i => x ⟨i.1, by rw [hdim1]; exact i.2⟩) ⟨j.1, by rw [← hdim2]; exact j.2⟩ := rfl

private theorem castTy_eq {Δ : TyCtx} {l : ℕ} (hl : l < Δ.length) {τ : Ty}
    (h : Δ[l]? = some τ) : Δ[l] = τ :=
  Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans h)

private theorem envVal_get_of_apply_cast {Δ : TyCtx} (ρ : EnvVal Δ) {l : ℕ} (hl : l < Δ.length)
    {τ : Ty} (hget : Δ[l]? = some τ) (hty : Δ[l] = τ) (val : τ.Denote)
    (hval : ρ l hl = Eq.rec (motive := fun t _ => t.Denote) val hty.symm) :
    ρ.get hget = val := by
  have hc : ∀ (τ₁ τ₂ : Ty) (h : τ₁ = τ₂) (h₁ : Δ[l]? = some τ₁) (h₂ : Δ[l]? = some τ₂),
      ρ.get h₂ = Eq.rec (motive := fun t _ => t.Denote) (ρ.get h₁) h := by
    intro τ₁ τ₂ h; subst h; intro _ _; rfl
  rw [hc Δ[l] τ hty (List.getElem?_eq_getElem hl) hget, EnvVal.get_eq_apply, hval]
  have hcancel : ∀ (τ₁ τ₂ : Ty) (h : τ₁ = τ₂) (x : τ₂.Denote),
      Eq.rec (motive := fun t _ => t.Denote)
        (Eq.rec (motive := fun t _ => t.Denote) x h.symm) h = x := by
    intro τ₁ τ₂ h; subst h; intro _; rfl
  exact hcancel Δ[l] τ hty val

/-- Build a typed `EnvVal ctx.boundVars` from flattened solver arrays `(X, Y)` by assigning
network input/output vectors and their element variables from `(X, Y)` and setting unreferenced
user variables to `0`. -/
private noncomputable def envValOfXY {nsig : NetworkSig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) (hrv : ctx.OnlyRealAndVec) (X Y : ℕ → ℝ) :
    EnvVal ctx.boundVars :=
  fun l hl => by
    classical
    let dims := ctxNetworkDims ctx
    exact
      if hin : ∃ a : Fin ctx.networkApps.length, l = ctx.networkApps[a].inputVar then
        let a := Classical.choose hin
        have hty : ctx.boundVars[l] = .vec .real ctx.networkApps[a].inputDim :=
          castTy_eq hl (Classical.choose_spec hin ▸
            (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.1)
        Eq.rec (motive := fun t _ => t.Denote)
          (fun i : Fin ctx.networkApps[a].inputDim => X (flatInputOffset dims a.1 + i.1)) hty.symm
      else if hout : ∃ a : Fin ctx.networkApps.length, l = ctx.networkApps[a].outputVar then
        let a := Classical.choose hout
        have hty : ctx.boundVars[l] = .vec .real ctx.networkApps[a].outputDim :=
          castTy_eq hl (Classical.choose_spec hout ▸
            (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.2)
        Eq.rec (motive := fun t _ => t.Denote)
          (fun j : Fin ctx.networkApps[a].outputDim => Y (flatOutputOffset dims a.1 + j.1)) hty.symm
      else if hreal : ctx.boundVars[l] = .real then
        if hein : ∃ (a : Fin ctx.networkApps.length) (i : Fin ctx.networkApps[a].inputDim),
            l = ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar i then
          let a := Classical.choose hein
          let i := Classical.choose (Classical.choose_spec hein)
          Eq.rec (motive := fun t _ => t.Denote) (X (flatInputOffset dims a.1 + i.1)) hreal.symm
        else if heout : ∃ (a : Fin ctx.networkApps.length) (j : Fin ctx.networkApps[a].outputDim),
            l = ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar j then
          let a := Classical.choose heout
          let j := Classical.choose (Classical.choose_spec heout)
          Eq.rec (motive := fun t _ => t.Denote) (Y (flatOutputOffset dims a.1 + j.1)) hreal.symm
        else Eq.rec (motive := fun t _ => t.Denote) (0 : ℝ) hreal.symm
      else
        have hvec : ∃ n, ctx.boundVars[l] = .vec .real n := by
          rcases hrv ctx.boundVars[l] (List.getElem_mem hl) with hr | hv
          · exact False.elim (hreal hr)
          · exact hv
        Eq.rec (motive := fun t _ => t.Denote)
          (fun _ : Fin (Classical.choose hvec) => (0 : ℝ)) (Classical.choose_spec hvec).symm

private theorem envValOfXY_get_in {nsig : NetworkSig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) (hdist : ctx.NetworkAppsDistinct) (hrv : ctx.OnlyRealAndVec)
    (X Y : ℕ → ℝ) (a : Fin ctx.networkApps.length)
    (hi : ctx.boundVars[ctx.networkApps[a].inputVar]? =
      some (.vec .real ctx.networkApps[a].inputDim)) :
    (envValOfXY hinv hrv X Y).get hi =
      fun i => X (flatInputOffset (ctxNetworkDims ctx) a.1 + i.1) := by
  classical
  have hlt : ctx.networkApps[a].inputVar < ctx.boundVars.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi; cases hi
  have hin : ∃ a' : Fin ctx.networkApps.length,
      ctx.networkApps[a].inputVar = ctx.networkApps[a'].inputVar := ⟨a, rfl⟩
  have ha_eq : Classical.choose hin = a := by
    by_contra hne
    exact (hdist.pairwise_disjoint a (Classical.choose hin) (Ne.symm hne)).1
      (Classical.choose_spec hin)
  refine envVal_get_of_apply_cast _ hlt hi (castTy_eq hlt hi) _ ?_
  dsimp only [envValOfXY]
  simp only [hin, ↓reduceDIte]
  have hch : ∀ (a' : Fin ctx.networkApps.length) (heq : a' = a)
      (h₁ : ctx.boundVars[ctx.networkApps[a].inputVar] = .vec .real ctx.networkApps[a'].inputDim)
      (h₂ : ctx.boundVars[ctx.networkApps[a].inputVar] = .vec .real ctx.networkApps[a].inputDim),
      Eq.rec (motive := fun t _ => t.Denote)
        (fun i : Fin ctx.networkApps[a'].inputDim =>
          X (flatInputOffset (ctxNetworkDims ctx) a'.1 + i.1)) h₁.symm =
      Eq.rec (motive := fun t _ => t.Denote)
        (fun i : Fin ctx.networkApps[a].inputDim =>
          X (flatInputOffset (ctxNetworkDims ctx) a.1 + i.1)) h₂.symm := by
    intro a' heq; subst heq; intro _ _; rfl
  have hi' : ctx.boundVars[ctx.networkApps[a].inputVar]? =
      some (.vec .real ctx.networkApps[Classical.choose hin].inputDim) := by
    have h := (hinv.wf.networkApps_valid ctx.networkApps[Classical.choose hin]
      (List.getElem_mem (Classical.choose hin).2)).2.1
    rw [← Classical.choose_spec hin] at h; exact h
  exact hch (Classical.choose hin) ha_eq (castTy_eq hlt hi') (castTy_eq hlt hi)

private theorem envValOfXY_get_out {nsig : NetworkSig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) (hdist : ctx.NetworkAppsDistinct) (hrv : ctx.OnlyRealAndVec)
    (X Y : ℕ → ℝ) (a : Fin ctx.networkApps.length)
    (ho : ctx.boundVars[ctx.networkApps[a].outputVar]? =
      some (.vec .real ctx.networkApps[a].outputDim)) :
    (envValOfXY hinv hrv X Y).get ho =
      fun j => Y (flatOutputOffset (ctxNetworkDims ctx) a.1 + j.1) := by
  classical
  have hlt : ctx.networkApps[a].outputVar < ctx.boundVars.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ho; cases ho
  have hnin : ¬ ∃ a' : Fin ctx.networkApps.length,
      ctx.networkApps[a].outputVar = ctx.networkApps[a'].inputVar := by
    rintro ⟨a', heq⟩
    by_cases hab : a = a'
    · subst hab; exact hdist.in_ne_out a heq.symm
    · exact (hdist.pairwise_disjoint a a' hab).2.2.1 heq
  have hout : ∃ a' : Fin ctx.networkApps.length,
      ctx.networkApps[a].outputVar = ctx.networkApps[a'].outputVar := ⟨a, rfl⟩
  have ha_eq : Classical.choose hout = a := by
    by_contra hne
    exact (hdist.pairwise_disjoint a (Classical.choose hout) (Ne.symm hne)).2.2.2
      (Classical.choose_spec hout)
  refine envVal_get_of_apply_cast _ hlt ho (castTy_eq hlt ho) _ ?_
  dsimp only [envValOfXY]
  simp only [hnin, hout, ↓reduceDIte]
  have hch : ∀ (a' : Fin ctx.networkApps.length) (heq : a' = a)
      (h₁ : ctx.boundVars[ctx.networkApps[a].outputVar] = .vec .real ctx.networkApps[a'].outputDim)
      (h₂ : ctx.boundVars[ctx.networkApps[a].outputVar] = .vec .real ctx.networkApps[a].outputDim),
      Eq.rec (motive := fun t _ => t.Denote)
        (fun j : Fin ctx.networkApps[a'].outputDim =>
          Y (flatOutputOffset (ctxNetworkDims ctx) a'.1 + j.1)) h₁.symm =
      Eq.rec (motive := fun t _ => t.Denote)
        (fun j : Fin ctx.networkApps[a].outputDim =>
          Y (flatOutputOffset (ctxNetworkDims ctx) a.1 + j.1)) h₂.symm := by
    intro a' heq; subst heq; intro _ _; rfl
  have ho' : ctx.boundVars[ctx.networkApps[a].outputVar]? =
      some (.vec .real ctx.networkApps[Classical.choose hout].outputDim) := by
    have h := (hinv.wf.networkApps_valid ctx.networkApps[Classical.choose hout]
      (List.getElem_mem (Classical.choose hout).2)).2.2
    rw [← Classical.choose_spec hout] at h; exact h
  exact hch (Classical.choose hout) ha_eq (castTy_eq hlt ho') (castTy_eq hlt ho)

private theorem envValOfXY_get_elem_in {nsig : NetworkSig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) (hdist : ctx.NetworkAppsDistinct) (hrv : ctx.OnlyRealAndVec)
    (X Y : ℕ → ℝ) (a : Fin ctx.networkApps.length) (i : Fin ctx.networkApps[a].inputDim)
    (he : ctx.boundVars[ctxElemAt ctx ctx.networkApps[a].inputDim
        ctx.networkApps[a].inputVar i]? = some .real) :
    (envValOfXY hinv hrv X Y).get he =
      X (flatInputOffset (ctxNetworkDims ctx) a.1 + i.1) := by
  classical
  set r := ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar i
  have hlt : r < ctx.boundVars.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at he; cases he
  have hnin : ¬ ∃ a' : Fin ctx.networkApps.length, r = ctx.networkApps[a'].inputVar := by
    rintro ⟨a', heq⟩
    have h1 := (hinv.wf.networkApps_valid ctx.networkApps[a'] (List.getElem_mem a'.2)).2.1
    rw [← heq, he] at h1; cases h1
  have hnout : ¬ ∃ a' : Fin ctx.networkApps.length, r = ctx.networkApps[a'].outputVar := by
    rintro ⟨a', heq⟩
    have h1 := (hinv.wf.networkApps_valid ctx.networkApps[a'] (List.getElem_mem a'.2)).2.2
    rw [← heq, he] at h1; cases h1
  have hreal : ctx.boundVars[r] = .real := castTy_eq hlt he
  have hein : ∃ (a' : Fin ctx.networkApps.length) (i' : Fin ctx.networkApps[a'].inputDim),
      r = ctxElemAt ctx ctx.networkApps[a'].inputDim ctx.networkApps[a'].inputVar i' :=
    ⟨a, i, rfl⟩
  have ha_eq : Classical.choose hein = a := by
    by_contra hne
    have hi_a := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.1
    have hi_a' := (hinv.wf.networkApps_valid ctx.networkApps[Classical.choose hein]
      (List.getElem_mem (Classical.choose hein).2)).2.1
    exact networkApp_elems_disjoint hinv hi_a hi_a'
      (hdist.pairwise_disjoint a (Classical.choose hein) (Ne.symm hne)).1
      i (Classical.choose (Classical.choose_spec hein))
      (Classical.choose_spec (Classical.choose_spec hein))
  have hval_eq : (Classical.choose hein).1 = a.1 ∧
      (Classical.choose (Classical.choose_spec hein)).1 = i.1 := by
    have hspec := Classical.choose_spec (Classical.choose_spec hein)
    have hco : ∀ (a' : Fin ctx.networkApps.length) (i' : Fin ctx.networkApps[a'].inputDim),
        a' = a → r = ctxElemAt ctx ctx.networkApps[a'].inputDim ctx.networkApps[a'].inputVar i' →
        a'.1 = a.1 ∧ i'.1 = i.1 := by
      intro a' i' ha' hreq; subst ha'
      have hi_a := (hinv.wf.networkApps_valid ctx.networkApps[a'] (List.getElem_mem a'.2)).2.1
      obtain ⟨elems, hmem⟩ := hinv.all_vec_registered _ _ hi_a
      have hlen_e : elems.length = ctx.networkApps[a'].inputDim := by
        have h1 := Option.some.inj ((hinv.wf.vectorVars_valid (_, elems) hmem).1.symm.trans hi_a)
        injection h1
      exact ⟨rfl, congrArg Fin.val (ctxElemAt_injective hinv.wf hmem hlen_e hreq.symm)⟩
    exact hco _ _ ha_eq hspec
  refine envVal_get_of_apply_cast _ hlt he hreal _ ?_
  dsimp only [envValOfXY]
  simp only [hnin, hnout, hreal, hein, ↓reduceDIte]
  rw [hval_eq.1, hval_eq.2]

private theorem envValOfXY_get_elem_out {nsig : NetworkSig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) (hdist : ctx.NetworkAppsDistinct) (hrv : ctx.OnlyRealAndVec)
    (X Y : ℕ → ℝ) (a : Fin ctx.networkApps.length) (j : Fin ctx.networkApps[a].outputDim)
    (he : ctx.boundVars[ctxElemAt ctx ctx.networkApps[a].outputDim
        ctx.networkApps[a].outputVar j]? = some .real) :
    (envValOfXY hinv hrv X Y).get he =
      Y (flatOutputOffset (ctxNetworkDims ctx) a.1 + j.1) := by
  classical
  set r := ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar j
  have hlt : r < ctx.boundVars.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at he; cases he
  have hnin : ¬ ∃ a' : Fin ctx.networkApps.length, r = ctx.networkApps[a'].inputVar := by
    rintro ⟨a', heq⟩
    have h1 := (hinv.wf.networkApps_valid ctx.networkApps[a'] (List.getElem_mem a'.2)).2.1
    rw [← heq, he] at h1; cases h1
  have hnout : ¬ ∃ a' : Fin ctx.networkApps.length, r = ctx.networkApps[a'].outputVar := by
    rintro ⟨a', heq⟩
    have h1 := (hinv.wf.networkApps_valid ctx.networkApps[a'] (List.getElem_mem a'.2)).2.2
    rw [← heq, he] at h1; cases h1
  have hreal : ctx.boundVars[r] = .real := castTy_eq hlt he
  have hnein : ¬ ∃ (a' : Fin ctx.networkApps.length) (i' : Fin ctx.networkApps[a'].inputDim),
      r = ctxElemAt ctx ctx.networkApps[a'].inputDim ctx.networkApps[a'].inputVar i' := by
    rintro ⟨a', i', heq⟩
    have ho_a := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.2
    have hi_a' := (hinv.wf.networkApps_valid ctx.networkApps[a'] (List.getElem_mem a'.2)).2.1
    have hvne : ctx.networkApps[a].outputVar ≠ ctx.networkApps[a'].inputVar := by
      by_cases hab : a = a'
      · subst hab; exact (hdist.in_ne_out a).symm
      · exact (hdist.pairwise_disjoint a a' hab).2.2.1
    exact networkApp_elems_disjoint hinv ho_a hi_a' hvne j i' heq
  have heout : ∃ (a' : Fin ctx.networkApps.length) (j' : Fin ctx.networkApps[a'].outputDim),
      r = ctxElemAt ctx ctx.networkApps[a'].outputDim ctx.networkApps[a'].outputVar j' :=
    ⟨a, j, rfl⟩
  have ha_eq : Classical.choose heout = a := by
    by_contra hne
    have ho_a := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.2
    have ho_a' := (hinv.wf.networkApps_valid ctx.networkApps[Classical.choose heout]
      (List.getElem_mem (Classical.choose heout).2)).2.2
    exact networkApp_elems_disjoint hinv ho_a ho_a'
      (hdist.pairwise_disjoint a (Classical.choose heout) (Ne.symm hne)).2.2.2
      j (Classical.choose (Classical.choose_spec heout))
      (Classical.choose_spec (Classical.choose_spec heout))
  have hval_eq : (Classical.choose heout).1 = a.1 ∧
      (Classical.choose (Classical.choose_spec heout)).1 = j.1 := by
    have hspec := Classical.choose_spec (Classical.choose_spec heout)
    have hco : ∀ (a' : Fin ctx.networkApps.length) (j' : Fin ctx.networkApps[a'].outputDim),
        a' = a → r = ctxElemAt ctx ctx.networkApps[a'].outputDim ctx.networkApps[a'].outputVar j' →
        a'.1 = a.1 ∧ j'.1 = j.1 := by
      intro a' j' ha' hreq; subst ha'
      have ho_a := (hinv.wf.networkApps_valid ctx.networkApps[a'] (List.getElem_mem a'.2)).2.2
      obtain ⟨elems, hmem⟩ := hinv.all_vec_registered _ _ ho_a
      have hlen_e : elems.length = ctx.networkApps[a'].outputDim := by
        have h1 := Option.some.inj ((hinv.wf.vectorVars_valid (_, elems) hmem).1.symm.trans ho_a)
        injection h1
      exact ⟨rfl, congrArg Fin.val (ctxElemAt_injective hinv.wf hmem hlen_e hreq.symm)⟩
    exact hco _ _ ha_eq hspec
  refine envVal_get_of_apply_cast _ hlt he hreal _ ?_
  dsimp only [envValOfXY]
  simp only [hnin, hnout, hreal, hnein, heout, ↓reduceDIte]
  rw [hval_eq.1, hval_eq.2]

private theorem envValOfXY_get_other_vec {nsig : NetworkSig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) (hrv : ctx.OnlyRealAndVec) (X Y : ℕ → ℝ)
    {v : VectorVar} {m : ℕ} (hv : ctx.boundVars[v]? = some (.vec .real m))
    (hnin : ¬ ∃ a : Fin ctx.networkApps.length, v = ctx.networkApps[a].inputVar)
    (hnout : ¬ ∃ a : Fin ctx.networkApps.length, v = ctx.networkApps[a].outputVar) :
    (envValOfXY hinv hrv X Y).get hv = fun _ => 0 := by
  classical
  have hlt : v < ctx.boundVars.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv; cases hv
  have hty : ctx.boundVars[v] = .vec .real m := castTy_eq hlt hv
  have hnr : ctx.boundVars[v] ≠ .real := by rw [hty]; intro h; cases h
  refine envVal_get_of_apply_cast _ hlt hv hty (fun _ => 0) ?_
  dsimp only [envValOfXY]
  simp only [hnin, hnout, hnr, ↓reduceDIte]
  have hch : ∀ (n₁ n₂ : ℕ) (h₁ : ctx.boundVars[v] = .vec .real n₁)
      (h₂ : ctx.boundVars[v] = .vec .real n₂),
      Eq.rec (motive := fun t _ => t.Denote) (fun _ : Fin n₁ => (0 : ℝ)) h₁.symm =
      Eq.rec (motive := fun t _ => t.Denote) (fun _ : Fin n₂ => (0 : ℝ)) h₂.symm := by
    intro n₁ n₂ h₁ h₂
    have hn : n₁ = n₂ := by have h := h₁.symm.trans h₂; injection h
    subst hn; rfl
  exact hch _ _
    (Classical.choose_spec (show ∃ n, ctx.boundVars[v] = .vec .real n from ⟨m, hty⟩)) hty

private theorem envValOfXY_get_other_real {nsig : NetworkSig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) (hrv : ctx.OnlyRealAndVec) (X Y : ℕ → ℝ)
    {r : RealVar} (he : ctx.boundVars[r]? = some .real)
    (hnein : ¬ ∃ (a : Fin ctx.networkApps.length) (k : Fin ctx.networkApps[a].inputDim),
      r = ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar k)
    (hneout : ¬ ∃ (a : Fin ctx.networkApps.length) (k : Fin ctx.networkApps[a].outputDim),
      r = ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar k) :
    (envValOfXY hinv hrv X Y).get he = 0 := by
  classical
  have hlt : r < ctx.boundVars.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at he; cases he
  have hty : ctx.boundVars[r] = .real := castTy_eq hlt he
  have hnin : ¬ ∃ a : Fin ctx.networkApps.length, r = ctx.networkApps[a].inputVar := by
    rintro ⟨a, heq⟩
    have h1 := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.1
    rw [← heq, he] at h1; cases h1
  have hnout : ¬ ∃ a : Fin ctx.networkApps.length, r = ctx.networkApps[a].outputVar := by
    rintro ⟨a, heq⟩
    have h1 := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.2
    rw [← heq, he] at h1; cases h1
  refine envVal_get_of_apply_cast _ hlt he hty 0 ?_
  dsimp only [envValOfXY]
  simp only [hnin, hnout, hty, hnein, hneout, ↓reduceDIte]

private theorem extractVecVal_app_in_congr {ctx : Ctx} (ρ : EnvVal ctx.boundVars)
    {a a' : Fin ctx.networkApps.length} (ha : a = a')
    {i : Fin ctx.networkApps[a].inputDim} {i' : Fin ctx.networkApps[a'].inputDim}
    (hi : i.1 = i'.1) :
    extractVecVal ρ ctx.networkApps[a'].inputVar ctx.networkApps[a'].inputDim i' =
      extractVecVal ρ ctx.networkApps[a].inputVar ctx.networkApps[a].inputDim i := by
  subst ha; have : i' = i := Fin.ext hi.symm; subst this; rfl

private theorem extractVecVal_app_out_congr {ctx : Ctx} (ρ : EnvVal ctx.boundVars)
    {a a' : Fin ctx.networkApps.length} (ha : a = a')
    {j : Fin ctx.networkApps[a].outputDim} {j' : Fin ctx.networkApps[a'].outputDim}
    (hj : j.1 = j'.1) :
    extractVecVal ρ ctx.networkApps[a'].outputVar ctx.networkApps[a'].outputDim j' =
      extractVecVal ρ ctx.networkApps[a].outputVar ctx.networkApps[a].outputDim j := by
  subst ha; have : j' = j := Fin.ext hj.symm; subst this; rfl

/-- **End-to-End Figure 1 VNN-LIB Satisfiability Soundness** (`main.tex:562-584, 1256-1258`):
for any lowered embedding-space query `q` that translates via `toVnnQuery (ctxToVnnVar ctx)` to a
Figure 1 query `vq`, existential satisfiability of `q` over `CtxCoherent nets ctx` holds if and
only if `VnnQuery.Satisfiable (ctxNetworkDims ctx) (ctxNetworkList nets hinv.wf) vq` holds. -/
theorem toVnnQuery_satisfiable_iff {nsig : NetworkSig} (nets : NetworkInterp nsig) {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) (hdist : ctx.NetworkAppsDistinct) (hrv : ctx.OnlyRealAndVec)
    {q : Query} {vq : VnnQuery} (hconv : toVnnQuery (ctxToVnnVar ctx) q = some vq) :
    (∃ ρ : EnvVal ctx.boundVars,
        CtxCoherent nets ctx ρ ∧ Query.eval (extractRealVal ρ) (extractVecVal ρ) q) ↔
      VnnQuery.Satisfiable (ctxNetworkDims ctx) (ctxNetworkList nets hinv.wf) vq := by
  classical
  let dims := ctxNetworkDims ctx
  have hlen_dims : dims.length = ctx.networkApps.length := List.length_map _
  constructor
  · rintro ⟨ρ, hcoh, hq⟩
    let X : ℕ → ℝ := fun k =>
      if h : ∃ (a : Fin ctx.networkApps.length) (i : Fin ctx.networkApps[a].inputDim),
          k = flatInputOffset dims a.1 + i.1 then
        let a := Classical.choose h
        let i := Classical.choose (Classical.choose_spec h)
        extractVecVal ρ ctx.networkApps[a].inputVar ctx.networkApps[a].inputDim i
      else 0
    let Y : ℕ → ℝ := fun k =>
      if h : ∃ (a : Fin ctx.networkApps.length) (j : Fin ctx.networkApps[a].outputDim),
          k = flatOutputOffset dims a.1 + j.1 then
        let a := Classical.choose h
        let j := Classical.choose (Classical.choose_spec h)
        extractVecVal ρ ctx.networkApps[a].outputVar ctx.networkApps[a].outputDim j
      else 0
    have hX_at : ∀ (a : Fin ctx.networkApps.length) (i : Fin ctx.networkApps[a].inputDim),
        X (flatInputOffset dims a.1 + i.1) =
          extractVecVal ρ ctx.networkApps[a].inputVar ctx.networkApps[a].inputDim i := by
      intro a i
      have hex : ∃ (a' : Fin ctx.networkApps.length) (i' : Fin ctx.networkApps[a'].inputDim),
          flatInputOffset dims a.1 + i.1 = flatInputOffset dims a'.1 + i'.1 := ⟨a, i, rfl⟩
      dsimp only [X]
      simp only [hex, ↓reduceDIte]
      have heq : flatInputOffset dims a.1 + i.1 =
          flatInputOffset dims (Classical.choose hex).1 +
            (Classical.choose (Classical.choose_spec hex)).1 :=
        Classical.choose_spec (Classical.choose_spec hex)
      have hdim_a : dims[a.1]'(hlen_dims.symm ▸ a.2) =
          (ctx.networkApps[a].inputDim, ctx.networkApps[a].outputDim) := by
        simp [dims, ctxNetworkDims]
      have hdim_a' : dims[(Classical.choose hex).1]'(hlen_dims.symm ▸ (Classical.choose hex).2) =
          (ctx.networkApps[Classical.choose hex].inputDim,
            ctx.networkApps[Classical.choose hex].outputDim) := by
        simp [dims, ctxNetworkDims]
      have hinj := flatInputOffset_inj dims
        (a := ⟨a.1, hlen_dims.symm ▸ a.2⟩)
        (b := ⟨(Classical.choose hex).1, hlen_dims.symm ▸ (Classical.choose hex).2⟩)
        (i := ⟨i.1, (congrArg Prod.fst hdim_a).symm ▸ i.2⟩)
        (j := ⟨(Classical.choose (Classical.choose_spec hex)).1,
          (congrArg Prod.fst hdim_a').symm ▸ (Classical.choose (Classical.choose_spec hex)).2⟩)
        heq
      exact extractVecVal_app_in_congr ρ
        (Fin.ext (by simpa using congrArg Fin.val hinj.1)) hinj.2
    have hY_at : ∀ (a : Fin ctx.networkApps.length) (j : Fin ctx.networkApps[a].outputDim),
        Y (flatOutputOffset dims a.1 + j.1) =
          extractVecVal ρ ctx.networkApps[a].outputVar ctx.networkApps[a].outputDim j := by
      intro a j
      have hex : ∃ (a' : Fin ctx.networkApps.length) (j' : Fin ctx.networkApps[a'].outputDim),
          flatOutputOffset dims a.1 + j.1 = flatOutputOffset dims a'.1 + j'.1 := ⟨a, j, rfl⟩
      dsimp only [Y]
      simp only [hex, ↓reduceDIte]
      have heq : flatOutputOffset dims a.1 + j.1 =
          flatOutputOffset dims (Classical.choose hex).1 +
            (Classical.choose (Classical.choose_spec hex)).1 :=
        Classical.choose_spec (Classical.choose_spec hex)
      have hdim_a : dims[a.1]'(hlen_dims.symm ▸ a.2) =
          (ctx.networkApps[a].inputDim, ctx.networkApps[a].outputDim) := by
        simp [dims, ctxNetworkDims]
      have hdim_a' : dims[(Classical.choose hex).1]'(hlen_dims.symm ▸ (Classical.choose hex).2) =
          (ctx.networkApps[Classical.choose hex].inputDim,
            ctx.networkApps[Classical.choose hex].outputDim) := by
        simp [dims, ctxNetworkDims]
      have hinj := flatOutputOffset_inj dims
        (a := ⟨a.1, hlen_dims.symm ▸ a.2⟩)
        (b := ⟨(Classical.choose hex).1, hlen_dims.symm ▸ (Classical.choose hex).2⟩)
        (i := ⟨j.1, (congrArg Prod.snd hdim_a).symm ▸ j.2⟩)
        (j := ⟨(Classical.choose (Classical.choose_spec hex)).1,
          (congrArg Prod.snd hdim_a').symm ▸ (Classical.choose (Classical.choose_spec hex)).2⟩)
        heq
      exact extractVecVal_app_out_congr ρ
        (Fin.ext (by simpa using congrArg Fin.val hinj.1)) hinj.2
    refine ⟨X, Y, ?_, ?_⟩
    · intro a j
      have ha : a.1 < ctx.networkApps.length := by simpa [dims, ctxNetworkDims] using a.2
      let a' : Fin ctx.networkApps.length := ⟨a.1, ha⟩
      let appRec := ctx.networkApps[a']
      obtain ⟨hsig, hi, ho⟩ := hinv.wf.networkApps_valid appRec (List.getElem_mem ha)
      have hdim2 : dims[a.1].2 = appRec.outputDim := by
        simp [dims, ctxNetworkDims, appRec, a']
      let j' : Fin appRec.outputDim := ⟨j.1, hdim2 ▸ j.2⟩
      rw [show flatOutputOffset dims a.1 + j.1 = flatOutputOffset dims a'.1 + j'.1 from rfl,
        hY_at a' j', extractVecVal_get ρ ho,
        hcoh.network_eq appRec (List.getElem_mem ha) hsig hi ho]
      dsimp only [ctxNetworkList]
      congr 1
      funext i
      rw [show flatInputOffset dims a.1 + i.1 = flatInputOffset dims a'.1 + i.1 from rfl,
        hX_at a' i, extractVecVal_get ρ hi]
    · refine (toVnnQuery_eval_iff (ctxToVnnVar ctx) (extractRealVal ρ) (extractVecVal ρ) X Y ?_
        hconv).2 hq
      intro v w hw
      rcases ctxToVnnVar_eq_some_imp hw with ⟨a, i, rfl, rfl⟩ | ⟨a, j, rfl, rfl⟩
      · dsimp only
        have hi := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.1
        rw [hX_at a i, extractVecVal_eq_extractRealVal_ctxElemAt hinv hcoh hi i]
      · dsimp only
        have ho := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.2
        rw [hY_at a j, extractVecVal_eq_extractRealVal_ctxElemAt hinv hcoh ho j]
  · rintro ⟨X, Y, hnetXY, hvq⟩
    let ρ := envValOfXY hinv hrv X Y
    have hcoh : CtxCoherent nets ctx ρ := by
      refine ⟨?_, ?_⟩
      · intro p hp hv i he
        rcases p with ⟨v, elems⟩
        by_cases hin : ∃ a : Fin ctx.networkApps.length, v = ctx.networkApps[a].inputVar
        · rcases hin with ⟨a, rfl⟩
          have hi_a := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.1
          have hdim : ctx.networkApps[a].inputDim = elems.length := by
            have h1 := Option.some.inj (hi_a.symm.trans hv)
            injection h1
          let i' : Fin ctx.networkApps[a].inputDim := ⟨i.1, hdim.symm ▸ i.2⟩
          have helem_eq : ctxElemAt ctx ctx.networkApps[a].inputDim ctx.networkApps[a].inputVar i' =
              elems[i] := by rw [ctxElemAt_eq hinv.wf hp hdim.symm i']; rfl
          have hv_cast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
              (h₁ : ctx.boundVars[ctx.networkApps[a].inputVar]? = some (.vec .real m₁))
              (h₂ : ctx.boundVars[ctx.networkApps[a].inputVar]? = some (.vec .real m₂))
              (k : Fin m₁), ρ.get h₁ k = ρ.get h₂ ⟨k.1, hm ▸ k.2⟩ := by
            intro m₁ m₂ hm; subst hm; intro _ _ _; rfl
          have he_cast : ∀ (r₁ r₂ : ℕ) (hr : r₁ = r₂)
              (h₁ : ctx.boundVars[r₁]? = some .real) (h₂ : ctx.boundVars[r₂]? = some .real),
              ρ.get h₁ = ρ.get h₂ := by intro r₁ r₂ hr; subst hr; intro _ _; rfl
          have he' : ctx.boundVars[ctxElemAt ctx ctx.networkApps[a].inputDim
              ctx.networkApps[a].inputVar i']? = some .real := helem_eq.symm ▸ he
          rw [hv_cast elems.length ctx.networkApps[a].inputDim hdim.symm hv hi_a i,
            envValOfXY_get_in hinv hdist hrv X Y a hi_a,
            he_cast _ _ helem_eq.symm he he',
            envValOfXY_get_elem_in hinv hdist hrv X Y a i' he']
        · by_cases hout : ∃ a : Fin ctx.networkApps.length, v = ctx.networkApps[a].outputVar
          · rcases hout with ⟨a, rfl⟩
            have ho_a := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.2
            have hdim : ctx.networkApps[a].outputDim = elems.length := by
              have h1 := Option.some.inj (ho_a.symm.trans hv)
              injection h1
            let i' : Fin ctx.networkApps[a].outputDim := ⟨i.1, hdim.symm ▸ i.2⟩
            have helem_eq :
                ctxElemAt ctx ctx.networkApps[a].outputDim ctx.networkApps[a].outputVar i' =
                elems[i] := by rw [ctxElemAt_eq hinv.wf hp hdim.symm i']; rfl
            have hv_cast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
                (h₁ : ctx.boundVars[ctx.networkApps[a].outputVar]? = some (.vec .real m₁))
                (h₂ : ctx.boundVars[ctx.networkApps[a].outputVar]? = some (.vec .real m₂))
                (k : Fin m₁), ρ.get h₁ k = ρ.get h₂ ⟨k.1, hm ▸ k.2⟩ := by
              intro m₁ m₂ hm; subst hm; intro _ _ _; rfl
            have he_cast : ∀ (r₁ r₂ : ℕ) (hr : r₁ = r₂)
                (h₁ : ctx.boundVars[r₁]? = some .real) (h₂ : ctx.boundVars[r₂]? = some .real),
                ρ.get h₁ = ρ.get h₂ := by intro r₁ r₂ hr; subst hr; intro _ _; rfl
            have he' : ctx.boundVars[ctxElemAt ctx ctx.networkApps[a].outputDim
                ctx.networkApps[a].outputVar i']? = some .real := helem_eq.symm ▸ he
            rw [hv_cast elems.length ctx.networkApps[a].outputDim hdim.symm hv ho_a i,
              envValOfXY_get_out hinv hdist hrv X Y a ho_a,
              he_cast _ _ helem_eq.symm he he',
              envValOfXY_get_elem_out hinv hdist hrv X Y a i' he']
          · have hnein_e : ¬ ∃ (a : Fin ctx.networkApps.length)
                (k : Fin ctx.networkApps[a].inputDim),
                elems[i] = ctxElemAt ctx ctx.networkApps[a].inputDim
                  ctx.networkApps[a].inputVar k := by
              rintro ⟨a, k, heq⟩
              have hne : v ≠ ctx.networkApps[a].inputVar := fun h => hin ⟨a, h⟩
              have hi_a := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.1
              have hdis := networkApp_elems_disjoint hinv hv hi_a hne i k
              rw [ctxElemAt_eq hinv.wf hp rfl i] at hdis
              exact hdis heq
            have hneout_e : ¬ ∃ (a : Fin ctx.networkApps.length)
                (k : Fin ctx.networkApps[a].outputDim),
                elems[i] = ctxElemAt ctx ctx.networkApps[a].outputDim
                  ctx.networkApps[a].outputVar k := by
              rintro ⟨a, k, heq⟩
              have hne : v ≠ ctx.networkApps[a].outputVar := fun h => hout ⟨a, h⟩
              have ho_a := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.2
              have hdis := networkApp_elems_disjoint hinv hv ho_a hne i k
              rw [ctxElemAt_eq hinv.wf hp rfl i] at hdis
              exact hdis heq
            rw [envValOfXY_get_other_vec hinv hrv X Y hv hin hout,
              envValOfXY_get_other_real hinv hrv X Y he hnein_e hneout_e]
      · intro appRec hrec hsig hi ho
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 hrec
        let a : Fin ctx.networkApps.length := ⟨idx, hidx_lt⟩
        have hrec_eq : ctx.networkApps[a] = appRec := hidx_eq
        subst hrec_eq
        rw [envValOfXY_get_in hinv hdist hrv X Y a hi,
          envValOfXY_get_out hinv hdist hrv X Y a ho]
        funext j
        let a' : Fin dims.length := ⟨a.1, hlen_dims.symm ▸ a.2⟩
        have hdim2 : dims[a'.1].2 = ctx.networkApps[a].outputDim := by
          simp [dims, ctxNetworkDims, a']
        let j' : Fin dims[a'].2 := ⟨j.1, hdim2.symm ▸ j.2⟩
        have hxy := hnetXY a' j'
        dsimp only [ctxNetworkList] at hxy
        simpa [a', j'] using hxy
    refine ⟨ρ, hcoh, ?_⟩
    refine (toVnnQuery_eval_iff (ctxToVnnVar ctx) (extractRealVal ρ) (extractVecVal ρ) X Y ?_
      hconv).1 hvq
    intro v w hw
    rcases ctxToVnnVar_eq_some_imp hw with ⟨a, i, rfl, rfl⟩ | ⟨a, j, rfl, rfl⟩
    · dsimp only
      have hi := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.1
      have he := ctxElemAt_boundVars hinv hi i
      rw [extractRealVal_get ρ he, envValOfXY_get_elem_in hinv hdist hrv X Y a i he]
    · dsimp only
      have ho := (hinv.wf.networkApps_valid ctx.networkApps[a] (List.getElem_mem a.2)).2.2
      have he := ctxElemAt_boundVars hinv ho j
      rw [extractRealVal_get ρ he, envValOfXY_get_elem_out hinv hdist hrv X Y a j he]

end Papers.arxiv_2402_01353
