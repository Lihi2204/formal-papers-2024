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

public import Papers.arxiv_2402_01353.Unblocking
public import Papers.arxiv_2402_01353.Elimination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Valuation Bridge, Compiler Invariants, and Linear Assertion Compilers (Section 3.9)

This module connects the typed WHNF value semantics (`Syntax`, `Context`, `Unblocking`) to the
query-level sparse linear arithmetic semantics (`Query`, `Constraints`, `Elimination`), and
formalizes the linear assertion compilers of Section 3.9 (`main.tex:1089-1091, 1107, 1309-1328`)
of `arXiv:2402.01353`.

## Main definitions

* `extractRealVal`, `extractVecVal`: extract scalar and vector query valuations from a typed
  `EnvVal Δ`.
* `ctxElemAt`: map a vector variable and coordinate index to its registered element real variable.
* `Ctx.CompilerInv`: strengthened context invariant adding pairwise disjointness of element
  variables and complete vector-variable registration to `Ctx.WellFormed`.
* `FreshNetworkApps`: freshness invariant asserting that newly introduced `NetworkAppRecord`s use
  levels `≥ ctx₁.boundVars.length`.
* `Ctx.Scoped`: shorthand for `Query.Scoped` relative to a compiler context `ctx`.
* `compileRealExpr`, `compileEq`, `compileIneq`, `compileVecExpr`, `inferVecDim`, `compileVecEq`.

## Main results

* `Ctx.empty_compilerInv`, `Ctx.addRealVar_compilerInv`, `Ctx.addVectorVar_compilerInv`,
  `unblock_compilerInv`, `eliminateNot_compilerInv`: invariant preservation across all compiler
  transformations.
* `Query.eval_restrict_of_scoped`: scoping invariance of query evaluation under context extension.
* `extractRealVal_addRealVar`, `extractVecVal_addRealVar`, `extractRealVal_addVectorVar`,
  `extractVecVal_addVectorVar`: exact agreement between `EnvVal` extensions and `Elimination`
  valuation updates.
* `compileRealExpr_sound`, `compileEq_sound`, `compileIneq_sound`, `compileVecExpr_sound`,
  `compileVecEq_sound`: exact semantic soundness and scoping of linear assertion compilation.
-/

public section

namespace Papers.arxiv_2402_01353

/-! ### Valuation Extraction & Element Variable Mapping -/

/-- Extract the scalar real valuation `RealVar → ℝ` from a typed environment valuation `ρ`
(defaulting to `0` at levels not typed as `.real`). -/
noncomputable def extractRealVal {Δ : TyCtx} (ρ : EnvVal Δ) (v : RealVar) : ℝ :=
  match h : Δ[v]? with
  | some .real => ρ.get h
  | _ => 0

/-- Extract the vector valuation `VectorVar → (n : ℕ) → Fin n → ℝ` from a typed environment
valuation `ρ` (defaulting to `0` when level `v` does not have type `.vec .real n`). -/
noncomputable def extractVecVal {Δ : TyCtx} (ρ : EnvVal Δ) (v : VectorVar) (n : ℕ) :
    Fin n → ℝ :=
  match h : Δ[v]? with
  | some (.vec .real m) => if hm : m = n then hm ▸ ρ.get h else 0
  | _ => 0

/-- Reading a level typed as `.real` via `extractRealVal` recovers `ρ.get h`. -/
theorem extractRealVal_get {Δ : TyCtx} (ρ : EnvVal Δ) {v : RealVar} (h : Δ[v]? = some .real) :
    extractRealVal ρ v = ρ.get h := by
  unfold extractRealVal
  split
  · rfl
  · next hne => exact absurd h hne

/-- Reading a level typed as `.vec .real n` via `extractVecVal` recovers `ρ.get h`. -/
theorem extractVecVal_get {Δ : TyCtx} (ρ : EnvVal Δ) {v : VectorVar} {n : ℕ}
    (h : Δ[v]? = some (.vec .real n)) :
    extractVecVal ρ v n = ρ.get h := by
  unfold extractVecVal
  split
  · next m h' =>
    have hmn : m = n := by
      have heq := h'.symm.trans h
      injection heq with hty
      injection hty
    subst hmn; simp
  · next hne => exact absurd h (hne n)

/-- Reading a level not typed as `.real` via `extractRealVal` returns `0`. -/
theorem extractRealVal_eq_zero_of_ne {Δ : TyCtx} (ρ : EnvVal Δ) {v : RealVar}
    (h : Δ[v]? ≠ some .real) : extractRealVal ρ v = 0 := by
  unfold extractRealVal
  split
  · next heq => exact absurd heq h
  · rfl

/-- Reading a level not typed as `.vec .real n` via `extractVecVal` returns `0`. -/
theorem extractVecVal_eq_zero_of_ne {Δ : TyCtx} (ρ : EnvVal Δ) {v : VectorVar} {n : ℕ}
    (h : Δ[v]? ≠ some (.vec .real n)) : extractVecVal ρ v n = 0 := by
  unfold extractVecVal
  split
  · next m hm =>
    have hne : m ≠ n := fun hmn => h (hmn ▸ hm)
    simp [hne]
  · rfl

/-- Look up the `i`-th registered element real variable for vector variable `v` in `ctx`
(defaulting to `0` if unregistered or out of bounds). -/
@[expose] def ctxElemAt (ctx : Ctx) (n : ℕ) (v : VectorVar) (i : Fin n) : RealVar :=
  match ctx.lookupVectorVars v with
  | some elems => if h : i.1 < elems.length then elems[i.1]'h else 0
  | none => 0

/-- Restriction preserves `extractRealVal` at every scalar level in `ctx₁`. -/
theorem CtxExt.extractRealVal_restrict {ctx₁ ctx₂ : Ctx} (ext : CtxExt ctx₁ ctx₂)
    (ρ₂ : EnvVal ctx₂.boundVars) {v : RealVar} (h : ctx₁.boundVars[v]? = some .real) :
    extractRealVal (ext.restrictVal ρ₂) v = extractRealVal ρ₂ v := by
  have h₂ : ctx₂.boundVars[v]? = some .real := by
    rw [ext.boundVars_eq]; exact list_getElem?_append_of_some h
  rw [extractRealVal_get _ h, extractRealVal_get _ h₂, ext.get_restrictVal ρ₂ h h₂]

/-- Restriction preserves `extractVecVal` at every vector level in `ctx₁`. -/
theorem CtxExt.extractVecVal_restrict {ctx₁ ctx₂ : Ctx} (ext : CtxExt ctx₁ ctx₂)
    (ρ₂ : EnvVal ctx₂.boundVars) {v : VectorVar} {n : ℕ}
    (h : ctx₁.boundVars[v]? = some (.vec .real n)) :
    extractVecVal (ext.restrictVal ρ₂) v n = extractVecVal ρ₂ v n := by
  have h₂ : ctx₂.boundVars[v]? = some (.vec .real n) := by
    rw [ext.boundVars_eq]; exact list_getElem?_append_of_some h
  rw [extractVecVal_get _ h, extractVecVal_get _ h₂, ext.get_restrictVal ρ₂ h h₂]

/-! ### Context Scoping Shorthand & Extension Invariance -/

/-- Predicate asserting that every real variable referenced in `q` has type `.real` in `ctx` and
every vector variable of dimension `m` referenced in `q` has type `.vec .real m` in `ctx`. -/
@[expose] def Query.InCtx (ctx : Ctx) (q : Query) : Prop :=
  Query.Scoped (fun v => ctx.boundVars[v]? = some .real)
    (fun v n => ctx.boundVars[v]? = some (.vec .real n)) q

/-- Predicate asserting that every query in a `QuerySet` is scoped in `ctx`. -/
@[expose] def QuerySet.InCtx (ctx : Ctx) (qs : QuerySet) : Prop :=
  ∀ q ∈ qs, Query.InCtx ctx q

/-- Predicate asserting that a `MaybeTrivial QuerySet` is scoped in `ctx`. -/
@[expose] def MaybeTrivial.InCtx (ctx : Ctx) : MaybeTrivial QuerySet → Prop
  | .trivial _ => True
  | .nonTrivial qs => QuerySet.InCtx ctx qs

/-- Every trivial query set is scoped in any context. -/
@[simp] theorem MaybeTrivial.inCtx_trivial (ctx : Ctx) (b : Bool) :
    MaybeTrivial.InCtx ctx (.trivial b) ↔ True := Iff.rfl

/-- Scoping of a non-trivial query set delegates to `QuerySet.InCtx`. -/
@[simp] theorem MaybeTrivial.inCtx_nonTrivial (ctx : Ctx) (qs : QuerySet) :
    MaybeTrivial.InCtx ctx (.nonTrivial qs) ↔ QuerySet.InCtx ctx qs := Iff.rfl

/-- Weakening `Query.InCtx` along a `CtxExt`. -/
theorem Query.inCtx_weaken {ctx₁ ctx₂ : Ctx} (ext : CtxExt ctx₁ ctx₂) {q : Query}
    (hq : Query.InCtx ctx₁ q) : Query.InCtx ctx₂ q :=
  Query.Scoped.mono
    (fun _ h => by rw [ext.boundVars_eq]; exact list_getElem?_append_of_some h)
    (fun _ _ h => by rw [ext.boundVars_eq]; exact list_getElem?_append_of_some h) hq

/-- Weakening `QuerySet.InCtx` along a `CtxExt`. -/
theorem QuerySet.inCtx_weaken {ctx₁ ctx₂ : Ctx} (ext : CtxExt ctx₁ ctx₂) {qs : QuerySet}
    (hqs : QuerySet.InCtx ctx₁ qs) : QuerySet.InCtx ctx₂ qs :=
  fun q hq => Query.inCtx_weaken ext (hqs q hq)

/-- Weakening `MaybeTrivial.InCtx` along a `CtxExt`. -/
theorem MaybeTrivial.inCtx_weaken {ctx₁ ctx₂ : Ctx} (ext : CtxExt ctx₁ ctx₂)
    {mq : MaybeTrivial QuerySet} (h : mq.InCtx ctx₁) : mq.InCtx ctx₂ := by
  cases mq with
  | trivial _ => trivial
  | nonTrivial qs => exact QuerySet.inCtx_weaken ext h

/-- A query scoped in `ctx₁` evaluates identically under `ρ₂` and `ext.restrictVal ρ₂`. -/
theorem Query.eval_restrict_of_inCtx {ctx₁ ctx₂ : Ctx} (ext : CtxExt ctx₁ ctx₂)
    (ρ₂ : EnvVal ctx₂.boundVars) {q : Query} (hq : Query.InCtx ctx₁ q) :
    Query.eval (extractRealVal (ext.restrictVal ρ₂)) (extractVecVal (ext.restrictVal ρ₂)) q ↔
      Query.eval (extractRealVal ρ₂) (extractVecVal ρ₂) q := by
  induction q with
  | atom a =>
    cases a with
    | re eq =>
      simp only [Query.eval_atom, Assertion.eval_re, RealEquality.eval_iff]
      have heq := LinearExpr.evalReal_congr (e := eq.expr)
        (ρ₁ := extractRealVal (ext.restrictVal ρ₂)) (ρ₂ := extractRealVal ρ₂)
        (fun v hv => ext.extractRealVal_restrict ρ₂ (hq v hv))
      rw [heq]
    | ri ineq =>
      simp only [Query.eval_atom, Assertion.eval_ri, RealInequality.eval_iff]
      have heq := LinearExpr.evalReal_congr (e := ineq.expr)
        (ρ₁ := extractRealVal (ext.restrictVal ρ₂)) (ρ₂ := extractRealVal ρ₂)
        (fun v hv => ext.extractRealVal_restrict ρ₂ (hq v hv))
      rw [heq]
    | ve veq =>
      simp only [Query.eval_atom, Assertion.eval_ve, VectorEquality.eval_iff]
      refine forall_congr' fun i => ?_
      rw [LinearExpr.evalVec_congr (fun w hw => ext.extractVecVal_restrict ρ₂ (hq w hw)) i]
  | conj l r ihl ihr => rw [Query.eval_conj, Query.eval_conj]; exact and_congr (ihl hq.1) (ihr hq.2)
  | disj l r ihl ihr => rw [Query.eval_disj, Query.eval_disj]; exact or_congr (ihl hq.1) (ihr hq.2)

/-- A `MaybeTrivial QuerySet` scoped in `ctx₁` evaluates identically under `ρ₂` and
`ext.restrictVal ρ₂`. -/
theorem MaybeTrivial.eval_restrict_of_inCtx {ctx₁ ctx₂ : Ctx} (ext : CtxExt ctx₁ ctx₂)
    (ρ₂ : EnvVal ctx₂.boundVars) {mq : MaybeTrivial QuerySet} (h : mq.InCtx ctx₁) :
    mq.eval (QuerySet.eval (extractRealVal (ext.restrictVal ρ₂))
        (extractVecVal (ext.restrictVal ρ₂))) ↔
      mq.eval (QuerySet.eval (extractRealVal ρ₂) (extractVecVal ρ₂)) := by
  cases mq with
  | trivial _ => simp
  | nonTrivial qs =>
    simp only [MaybeTrivial.eval_nonTrivial, QuerySet.eval_iff]
    exact exists_congr fun q =>
      and_congr_right fun hq => Query.eval_restrict_of_inCtx ext ρ₂ (h q hq)

/-! ### Strengthened Compiler Context Invariant & Freshness -/

/-- Strengthened compiler context invariant extending `Ctx.WellFormed` with pairwise disjointness
of registered vector element variables and complete registration of every real-vector variable in
`boundVars`. -/
structure Ctx.CompilerInv (nsig : NetworkSig) (ctx : Ctx) : Prop where
  /-- Base structural well-formedness. -/
  wf : ctx.WellFormed nsig
  /-- Distinct vector variables have pairwise disjoint element real variables. -/
  elems_disjoint :
    ∀ p ∈ ctx.vectorVars, ∀ q ∈ ctx.vectorVars, p.1 ≠ q.1 →
      ∀ e₁ ∈ p.2, ∀ e₂ ∈ q.2, e₁ ≠ e₂
  /-- Every real-vector variable in `boundVars` is registered in `vectorVars`. -/
  all_vec_registered :
    ∀ v n, ctx.boundVars[v]? = some (.vec .real n) → ∃ elems, (v, elems) ∈ ctx.vectorVars

/-- Every `NetworkAppRecord` and `vectorVars` entry newly added between `ctx₁` and `ctx₂` uses
freshly allocated levels `≥ ctx₁.boundVars.length`. -/
@[expose] def FreshNetworkApps (ctx₁ ctx₂ : Ctx) : Prop :=
  (∀ rec ∈ ctx₂.networkApps, rec ∈ ctx₁.networkApps ∨
    (ctx₁.boundVars.length ≤ rec.inputVar ∧ ctx₁.boundVars.length ≤ rec.outputVar)) ∧
  (∀ p ∈ ctx₂.vectorVars, p ∈ ctx₁.vectorVars ∨
    (ctx₁.boundVars.length ≤ p.1 ∧ ∀ e ∈ p.2, ctx₁.boundVars.length ≤ e))

/-- Reflexivity of `FreshNetworkApps`. -/
theorem FreshNetworkApps.refl (ctx : Ctx) : FreshNetworkApps ctx ctx :=
  ⟨fun _ h => Or.inl h, fun _ h => Or.inl h⟩

/-- Transitivity of `FreshNetworkApps` along non-shrinking `boundVars`. -/
theorem FreshNetworkApps.trans {ctx₁ ctx₂ ctx₃ : Ctx}
    (h₁₂ : FreshNetworkApps ctx₁ ctx₂) (h₂₃ : FreshNetworkApps ctx₂ ctx₃)
    (hlen : ctx₁.boundVars.length ≤ ctx₂.boundVars.length) :
    FreshNetworkApps ctx₁ ctx₃ := by
  refine ⟨fun rec hrec => ?_, fun p hp => ?_⟩
  · rcases h₂₃.1 rec hrec with h₂ | ⟨hi, ho⟩
    · exact h₁₂.1 rec h₂
    · exact Or.inr ⟨le_trans hlen hi, le_trans hlen ho⟩
  · rcases h₂₃.2 p hp with h₂ | ⟨hv, he⟩
    · exact h₁₂.2 p h₂
    · exact Or.inr ⟨le_trans hlen hv, fun e hem => le_trans hlen (he e hem)⟩

/-- Every `CtxExt` has `ctx₁.boundVars.length ≤ ctx₂.boundVars.length`. -/
theorem CtxExt.length_le {ctx₁ ctx₂ : Ctx} (ext : CtxExt ctx₁ ctx₂) :
    ctx₁.boundVars.length ≤ ctx₂.boundVars.length := by
  rw [ext.boundVars_eq, List.length_append]
  exact Nat.le_add_right _ _

/-- `Ctx.empty` satisfies `Ctx.CompilerInv`. -/
theorem Ctx.empty_compilerInv (nsig : NetworkSig) : Ctx.empty.CompilerInv nsig where
  wf := Ctx.empty_wellFormed nsig
  elems_disjoint := by intro _ hp; cases hp
  all_vec_registered := by intro _ _ h; simp at h

/-- `Ctx.addRealVar` preserves `Ctx.CompilerInv`. -/
theorem Ctx.addRealVar_compilerInv {nsig : NetworkSig} {ctx : Ctx}
    (h : ctx.CompilerInv nsig) : (ctx.addRealVar).2.CompilerInv nsig where
  wf := ctx.addRealVar_wellFormed h.wf
  elems_disjoint := by rw [ctx.addRealVar_vectorVars]; exact h.elems_disjoint
  all_vec_registered := by
    intro v n hv
    rw [(ctx.addRealVar_boundVars).2] at hv
    rw [ctx.addRealVar_vectorVars]
    by_cases hlt : v < ctx.boundVars.length
    · rw [List.getElem?_append_left hlt] at hv
      exact h.all_vec_registered v n hv
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hv
      cases hsub : v - ctx.boundVars.length with
      | zero => simp [hsub] at hv
      | succ k => simp [hsub] at hv

/-- `Ctx.addVectorVar` preserves `Ctx.CompilerInv`. -/
theorem Ctx.addVectorVar_compilerInv {nsig : NetworkSig} {ctx : Ctx} (m : ℕ)
    (h : ctx.CompilerInv nsig) : (ctx.addVectorVar m).2.CompilerInv nsig where
  wf := ctx.addVectorVar_wellFormed m h.wf
  elems_disjoint := by
    intro p hp q hq hne e₁ he₁ e₂ he₂
    simp only [Ctx.addVectorVar_vectorVars, List.mem_cons] at hp hq
    have hlt_old : ∀ r ∈ ctx.vectorVars, ∀ e ∈ r.2, e < ctx.boundVars.length := by
      intro r hr e he
      have hget := (h.wf.vectorVars_valid r hr).2.1 e he
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    have hge_new : ∀ e ∈ (List.range m).map (fun k => ctx.boundVars.length + 1 + k),
        ctx.boundVars.length < e := by
      intro e he
      obtain ⟨k, _, rfl⟩ := List.mem_map.1 he
      omega
    rcases hp with rfl | hp'
    · rcases hq with rfl | hq'
      · exact False.elim (hne rfl)
      · exact Nat.ne_of_gt (lt_trans (hlt_old q hq' e₂ he₂) (hge_new e₁ he₁))
    · rcases hq with rfl | hq'
      · exact Nat.ne_of_lt (lt_trans (hlt_old p hp' e₁ he₁) (hge_new e₂ he₂))
      · exact h.elems_disjoint p hp' q hq' hne e₁ he₁ e₂ he₂
  all_vec_registered := by
    intro v n hv
    rw [(ctx.addVectorVar_boundVars m).2] at hv
    by_cases hlt : v < ctx.boundVars.length
    · rw [List.getElem?_append_left hlt] at hv
      obtain ⟨elems, hmem⟩ := h.all_vec_registered v n hv
      exact ⟨elems, by simp [List.mem_cons, hmem]⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hv
      cases hsub : v - ctx.boundVars.length with
      | zero =>
        have hv_eq : v = ctx.boundVars.length := Nat.le_antisymm (Nat.sub_eq_zero_iff_le.1 hsub)
          (Nat.le_of_not_lt hlt)
        subst hv_eq
        exact ⟨(List.range m).map (fun k => ctx.boundVars.length + 1 + k),
          by simp [Ctx.addVectorVar_vectorVars]⟩
      | succ k =>
        simp only [List.cons_append, List.nil_append, hsub, List.getElem?_cons_succ] at hv
        by_cases hkm : k < m
        · simp [hkm] at hv
        · simp [hkm] at hv

/-- Every `CtxStep` preserves `Ctx.CompilerInv`, `FreshNetworkApps`, and `boundVars.length`. -/
theorem CtxStep.preserves_compilerInv {nsig : NetworkSig} {c₁ c₂ : Ctx}
    (hstep : CtxStep nsig c₁ c₂) (h : c₁.CompilerInv nsig) :
    c₂.CompilerInv nsig ∧ FreshNetworkApps c₁ c₂ ∧
      c₁.boundVars.length ≤ c₂.boundVars.length := by
  induction hstep with
  | refl ctx => exact ⟨h, FreshNetworkApps.refl ctx, le_refl _⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨h₁, hf₁, hl₁⟩ := ih₁ h
    obtain ⟨h₂, hf₂, hl₂⟩ := ih₂ h₁
    exact ⟨h₂, hf₁.trans hf₂ hl₁, le_trans hl₁ hl₂⟩
  | addNetworkApp ctx nid m n hsig =>
    have h₁ := ctx.addVectorVar_compilerInv m h
    have h₂ := (ctx.addVectorVar m).2.addVectorVar_compilerInv n h₁
    set x := (ctx.addVectorVar m).1
    set ctx₁ := (ctx.addVectorVar m).2
    set y := (ctx₁.addVectorVar n).1
    set ctx₂ := (ctx₁.addVectorVar n).2
    have hx_eq : x = ctx.boundVars.length := (ctx.addVectorVar_boundVars m).1
    have hy_eq : y = ctx₁.boundVars.length := (ctx₁.addVectorVar_boundVars n).1
    have hx₁ : ctx₁.boundVars[x]? = some (.vec .real m) := by
      rw [(ctx.addVectorVar_boundVars m).2, hx_eq,
        List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have hx₂ : ctx₂.boundVars[x]? = some (.vec .real m) := by
      rw [(ctx₁.addVectorVar_boundVars n).2]; exact list_getElem?_append_of_some hx₁
    have hy₂ : ctx₂.boundVars[y]? = some (.vec .real n) := by
      rw [(ctx₁.addVectorVar_boundVars n).2, hy_eq,
        List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have hlen₁ : ctx.boundVars.length ≤ ctx₁.boundVars.length := by
      rw [(ctx.addVectorVar_boundVars m).2, List.length_append]; exact Nat.le_add_right _ _
    have hlen₂ : ctx₁.boundVars.length ≤ ctx₂.boundVars.length := by
      rw [(ctx₁.addVectorVar_boundVars n).2, List.length_append]; exact Nat.le_add_right _ _
    refine ⟨⟨⟨h₂.wf.vectorVars_valid, h₂.wf.vectorVars_keys_nodup, ?_⟩,
      h₂.elems_disjoint, h₂.all_vec_registered⟩, ?_, le_trans hlen₁ hlen₂⟩
    · intro rec hrec
      rcases List.mem_cons.1 hrec with rfl | hmem
      · exact ⟨hsig, hx₂, hy₂⟩
      · exact h₂.wf.networkApps_valid rec hmem
    · refine ⟨fun rec hrec => ?_, fun p hp => ?_⟩
      · rcases List.mem_cons.1 hrec with rfl | hmem
        · exact Or.inr ⟨by dsimp only; exact le_of_eq hx_eq.symm,
            by dsimp only; exact le_trans hlen₁ (le_of_eq hy_eq.symm)⟩
        · exact Or.inl hmem
      · dsimp only [ctx₂, ctx₁] at hp
        simp only [Ctx.addVectorVar_vectorVars, List.mem_cons] at hp
        rcases hp with rfl | rfl | hmem
        · refine Or.inr ⟨hlen₁, fun e he => ?_⟩
          obtain ⟨k, _, rfl⟩ := List.mem_map.1 he
          dsimp only [ctx₁] at hlen₁; omega
        · refine Or.inr ⟨le_refl _, fun e he => ?_⟩
          obtain ⟨k, _, rfl⟩ := List.mem_map.1 he
          omega
        · exact Or.inl hmem

/-- `elimNetworkApplication` preserves `Ctx.CompilerInv` and satisfies `FreshNetworkApps`. -/
theorem elimNetworkApplication_compilerInv {nsig : NetworkSig} {ctx : Ctx}
    (h : ctx.CompilerInv nsig) (nid : NetworkId) (arg : Value) :
    let r := elimNetworkApplication nsig nid arg ctx
    r.1.CompilerInv nsig ∧ FreshNetworkApps ctx r.1 ∧
      ctx.boundVars.length ≤ r.1.boundVars.length :=
  (elimNetworkApplication_ctxStep nsig nid arg ctx).preserves_compilerInv h

/-- `unblock` preserves `Ctx.CompilerInv` and satisfies `FreshNetworkApps`. -/
theorem unblock_compilerInv (fuel : ℕ) (nsig : NetworkSig)
    (isVecOpArg : Bool) (e : Value) (ctx : Ctx) (h : ctx.CompilerInv nsig) :
    let r := unblock fuel nsig isVecOpArg e ctx
    r.1.CompilerInv nsig ∧ FreshNetworkApps ctx r.1 ∧
      ctx.boundVars.length ≤ r.1.boundVars.length :=
  (unblock_ctxStep fuel nsig isVecOpArg e ctx).preserves_compilerInv h

/-- Repaired `eliminateNot` preserves `Ctx.CompilerInv` and satisfies `FreshNetworkApps`. -/
theorem eliminateNot_compilerInv (fuel : ℕ) (nsig : NetworkSig)
    (depth : ℕ) (e : Value) (ctx : Ctx) (h : ctx.CompilerInv nsig) :
    let r := eliminateNot fuel nsig depth e ctx
    r.1.CompilerInv nsig ∧ FreshNetworkApps ctx r.1 ∧
      ctx.boundVars.length ≤ r.1.boundVars.length :=
  (eliminateNot_ctxStep fuel nsig depth e ctx).preserves_compilerInv h

/-! ### Lookup, Injectivity, Disjointness & Valuation Update Bridges -/

/-- In a well-formed `Ctx`, every registered `(v, elems) ∈ ctx.vectorVars` is returned by
`ctx.lookupVectorVars v`. -/
theorem Ctx.lookupVectorVars_of_mem {nsig : NetworkSig} {ctx : Ctx}
    (hwf : ctx.WellFormed nsig) {v : VectorVar} {elems : List RealVar}
    (hmem : (v, elems) ∈ ctx.vectorVars) :
    ctx.lookupVectorVars v = some elems := by
  have haux : ∀ (l : List (VectorVar × List RealVar)),
      (l.map Prod.fst).Nodup → (v, elems) ∈ l →
      (l.find? (fun p => p.1 == v)).map Prod.snd = some elems := by
    intro l
    induction l with
    | nil => intro _ hm; cases hm
    | cons p ps ih =>
      intro hnd hm
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.1 hm with rfl | hrest
      · simp
      · have hne : p.1 ≠ v := fun heq =>
          hnd.1 (heq ▸ List.mem_map.2 ⟨(v, elems), hrest, rfl⟩)
        have hbeq : (p.1 == v) = false := beq_false_of_ne hne
        simp only [List.find?_cons, hbeq]
        exact ih hnd.2 hrest
  exact haux ctx.vectorVars hwf.vectorVars_keys_nodup hmem

/-- `ctxElemAt` recovers the `i`-th element variable of a registered vector variable. -/
theorem ctxElemAt_eq {nsig : NetworkSig} {ctx : Ctx} (hwf : ctx.WellFormed nsig)
    {v : VectorVar} {elems : List RealVar} (hmem : (v, elems) ∈ ctx.vectorVars)
    {n : ℕ} (hlen : elems.length = n) (i : Fin n) :
    ctxElemAt ctx n v i = elems[i.1]'(hlen.symm ▸ i.2) := by
  subst hlen
  simp [ctxElemAt, Ctx.lookupVectorVars_of_mem hwf hmem]

/-- In a well-formed context, `ctxElemAt ctx n v` is injective on `Fin n`. -/
theorem ctxElemAt_injective {nsig : NetworkSig} {ctx : Ctx} (hwf : ctx.WellFormed nsig)
    {v : VectorVar} {elems : List RealVar} (hmem : (v, elems) ∈ ctx.vectorVars)
    {n : ℕ} (hlen : elems.length = n) :
    Function.Injective (ctxElemAt ctx n v) := by
  intro i j hij
  rw [ctxElemAt_eq hwf hmem hlen i, ctxElemAt_eq hwf hmem hlen j] at hij
  have hnd := (hwf.vectorVars_valid (v, elems) hmem).2.2
  have hval := (List.Nodup.getElem_inj_iff hnd).1 hij
  exact Fin.ext hval

/-- Under `Ctx.CompilerInv`, every typed vector variable of dimension `n` has well-typed element
variables `ctxElemAt ctx n w i`. -/
theorem ctxElemAt_boundVars {nsig : NetworkSig} {ctx : Ctx} (hinv : ctx.CompilerInv nsig)
    {w : VectorVar} {n : ℕ} (hw : ctx.boundVars[w]? = some (.vec .real n)) (i : Fin n) :
    ctx.boundVars[ctxElemAt ctx n w i]? = some .real := by
  obtain ⟨elems, hmem⟩ := hinv.all_vec_registered w n hw
  obtain ⟨hv_get, he_get, _⟩ := hinv.wf.vectorVars_valid (w, elems) hmem
  rw [hv_get] at hw
  cases Option.some.inj hw
  rw [ctxElemAt_eq hinv.wf hmem rfl i]
  exact he_get _ (List.getElem_mem i.2)

/-- Under `Ctx.CompilerInv`, distinct typed vector variables have disjoint element variables. -/
theorem ctxElemAt_disjoint {nsig : NetworkSig} {ctx : Ctx} (hinv : ctx.CompilerInv nsig)
    {v w : VectorVar} {n : ℕ} (hv : ctx.boundVars[v]? = some (.vec .real n))
    (hw : ctx.boundVars[w]? = some (.vec .real n)) (hne : w ≠ v) (i j : Fin n) :
    ctxElemAt ctx n w i ≠ ctxElemAt ctx n v j := by
  obtain ⟨ev, hmv⟩ := hinv.all_vec_registered v n hv
  obtain ⟨ew, hmw⟩ := hinv.all_vec_registered w n hw
  have hlv : ev.length = n := by
    have h1 := (hinv.wf.vectorVars_valid (v, ev) hmv).1
    rw [h1] at hv; cases Option.some.inj hv; rfl
  have hlw : ew.length = n := by
    have h1 := (hinv.wf.vectorVars_valid (w, ew) hmw).1
    rw [h1] at hw; cases Option.some.inj hw; rfl
  rw [ctxElemAt_eq hinv.wf hmw hlw i, ctxElemAt_eq hinv.wf hmv hlv j]
  exact hinv.elems_disjoint (w, ew) hmw (v, ev) hmv hne
    _ (List.getElem_mem _) _ (List.getElem_mem _)

/-- Under `Ctx.CompilerInv` and `CtxCoherent`, `extractVecVal ρ w n i` equals
`extractRealVal ρ (ctxElemAt ctx n w i)`. -/
theorem extractVecVal_eq_extractRealVal_ctxElemAt {nsig : NetworkSig} {nets : NetworkInterp nsig}
    {ctx : Ctx} (hinv : ctx.CompilerInv nsig) {ρ : EnvVal ctx.boundVars}
    (hcoh : CtxCoherent nets ctx ρ) {w : VectorVar} {n : ℕ}
    (hw : ctx.boundVars[w]? = some (.vec .real n)) (i : Fin n) :
    extractVecVal ρ w n i = extractRealVal ρ (ctxElemAt ctx n w i) := by
  obtain ⟨elems, hmem⟩ := hinv.all_vec_registered w n hw
  obtain ⟨hv_get, he_get, _⟩ := hinv.wf.vectorVars_valid (w, elems) hmem
  rw [hv_get] at hw
  cases Option.some.inj hw
  rw [ctxElemAt_eq hinv.wf hmem rfl i, extractVecVal_get ρ hv_get]
  have hei : ctx.boundVars[elems[i.1]]? = some .real := he_get _ (List.getElem_mem i.2)
  rw [extractRealVal_get ρ hei]
  exact hcoh.vec_elem_eq (w, elems) hmem hv_get i hei

private theorem eq_rec_symm_eq {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b) (x : P b) :
    h ▸ (h.symm ▸ x) = x := by
  subst h; rfl

private theorem extractRealVal_eq_of_get_eq {Δ : TyCtx} {ρ₁ ρ₂ : EnvVal Δ} {w : RealVar}
    (h : ∀ hw : Δ[w]? = some .real, ρ₁.get hw = ρ₂.get hw) :
    extractRealVal ρ₁ w = extractRealVal ρ₂ w := by
  unfold extractRealVal
  split
  · next hw => exact h hw
  · rfl

private theorem extractVecVal_eq_of_get_eq {Δ : TyCtx} {ρ₁ ρ₂ : EnvVal Δ} {w : VectorVar} {n : ℕ}
    (h : ∀ m (hw : Δ[w]? = some (.vec .real m)), m = n → ρ₁.get hw = ρ₂.get hw) :
    extractVecVal ρ₁ w n = extractVecVal ρ₂ w n := by
  unfold extractVecVal
  split
  · next m hw =>
    split_ifs with hmn
    · rw [h m hw hmn]
    · rfl
  · rfl

/-- Pointwise update of a typed `EnvVal Δ` at a single scalar real level `v`. -/
noncomputable def EnvVal.updateReal {Δ : TyCtx} (ρ : EnvVal Δ) (v : RealVar)
    (hv : Δ[v]? = some .real) (x : ℝ) : EnvVal Δ :=
  fun l hl =>
    if hlv : l = v then
      have hty : Δ[l] = .real :=
        Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans (hlv ▸ hv))
      hty.symm ▸ x
    else
      ρ l hl

/-- Reading `EnvVal.updateReal` at level `v` returns `x`. -/
theorem EnvVal.get_updateReal_self {Δ : TyCtx} (ρ : EnvVal Δ) {v : RealVar}
    (hv : Δ[v]? = some .real) (x : ℝ) :
    (ρ.updateReal v hv x).get hv = x := by
  have hvlt : v < Δ.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv
    cases hv
  have hget : (ρ.updateReal v hv x).get (List.getElem?_eq_getElem hvlt) =
      (ρ.updateReal v hv x) v hvlt := EnvVal.get_eq_apply _ hvlt
  have hty : Δ[v] = .real :=
    Option.some.inj ((List.getElem?_eq_getElem hvlt).symm.trans hv)
  have hcast : ∀ (τ₁ τ₂ : Ty) (h : τ₁ = τ₂) (h₁ : Δ[v]? = some τ₁) (h₂ : Δ[v]? = some τ₂)
      (ρ' : EnvVal Δ), ρ'.get h₂ = h ▸ ρ'.get h₁ := by
    intro τ₁ τ₂ h; subst h; intro _ _ _; rfl
  rw [hcast Δ[v] .real hty (List.getElem?_eq_getElem hvlt) hv, hget]
  simp only [EnvVal.updateReal, ↓reduceDIte]
  exact eq_rec_symm_eq (P := Ty.Denote) hty x

/-- Reading `EnvVal.updateReal` at any level `w ≠ v` leaves `ρ.get hw` unchanged. -/
theorem EnvVal.get_updateReal_ne {Δ : TyCtx} (ρ : EnvVal Δ) {v w : Level} {τ : Ty}
    (hv : Δ[v]? = some .real) (hw : Δ[w]? = some τ) (hne : w ≠ v) (x : ℝ) :
    (ρ.updateReal v hv x).get hw = ρ.get hw := by
  have hwlt : w < Δ.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hw
    cases hw
  have hty : Δ[w] = τ :=
    Option.some.inj ((List.getElem?_eq_getElem hwlt).symm.trans hw)
  have hcast : ∀ (τ₁ τ₂ : Ty) (h : τ₁ = τ₂) (h₁ : Δ[w]? = some τ₁) (h₂ : Δ[w]? = some τ₂)
      (ρ' : EnvVal Δ), ρ'.get h₂ = h ▸ ρ'.get h₁ := by
    intro τ₁ τ₂ h; subst h; intro _ _ _; rfl
  rw [hcast Δ[w] τ hty (List.getElem?_eq_getElem hwlt) hw,
    hcast Δ[w] τ hty (List.getElem?_eq_getElem hwlt) hw,
    EnvVal.get_eq_apply, EnvVal.get_eq_apply]
  simp [EnvVal.updateReal, hne]

/-- `extractRealVal` of `EnvVal.updateReal` equals `Function.update (extractRealVal ρ) v x`. -/
theorem extractRealVal_updateReal {Δ : TyCtx} (ρ : EnvVal Δ) {v : RealVar}
    (hv : Δ[v]? = some .real) (x : ℝ) :
    extractRealVal (ρ.updateReal v hv x) = Function.update (extractRealVal ρ) v x := by
  funext w
  by_cases hwv : w = v
  · subst hwv; rw [extractRealVal_get _ hv, EnvVal.get_updateReal_self, Function.update_self]
  · rw [Function.update_of_ne hwv]
    exact extractRealVal_eq_of_get_eq fun hw => EnvVal.get_updateReal_ne ρ hv hw hwv x

/-- `extractVecVal` is completely unchanged by `EnvVal.updateReal`. -/
theorem extractVecVal_updateReal {Δ : TyCtx} (ρ : EnvVal Δ) {v : RealVar}
    (hv : Δ[v]? = some .real) (x : ℝ) :
    extractVecVal (ρ.updateReal v hv x) = extractVecVal ρ := by
  funext w n
  refine extractVecVal_eq_of_get_eq fun m hw _ => ?_
  have hwv : w ≠ v := by rintro rfl; rw [hv] at hw; cases hw
  exact EnvVal.get_updateReal_ne ρ hv hw hwv x

/-- Simultaneous update of a typed `EnvVal Δ` at a freshly allocated vector block
`(v, v + 1, ..., v + n)` (`v` of type `.vec .real n` and `v + 1 + i` of type `.real`). -/
noncomputable def EnvVal.updateVecBlock {Δ : TyCtx} (ρ : EnvVal Δ) (v n : ℕ)
    (hv : Δ[v]? = some (.vec .real n))
    (he : ∀ i : Fin n, Δ[v + 1 + i.1]? = some .real) (x : Fin n → ℝ) : EnvVal Δ :=
  fun l hl =>
    if hlv : l = v then
      have hty : Δ[l] = .vec .real n :=
        Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans (hlv ▸ hv))
      hty.symm ▸ x
    else if hrange : v + 1 ≤ l ∧ l < v + 1 + n then
      let i : Fin n := ⟨l - (v + 1), by omega⟩
      have hli : v + 1 + i.1 = l := by simp [i]; omega
      have hty : Δ[l] = .real :=
        Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans (hli ▸ he i))
      hty.symm ▸ (x i)
    else
      ρ l hl

/-- Reading `EnvVal.updateVecBlock` at the vector level `v` returns `x`. -/
theorem EnvVal.get_updateVecBlock_vec {Δ : TyCtx} (ρ : EnvVal Δ) {v n : ℕ}
    (hv : Δ[v]? = some (.vec .real n)) (he : ∀ i : Fin n, Δ[v + 1 + i.1]? = some .real)
    (x : Fin n → ℝ) :
    (ρ.updateVecBlock v n hv he x).get hv = x := by
  have hvlt : v < Δ.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv; cases hv
  have hty : Δ[v] = .vec .real n :=
    Option.some.inj ((List.getElem?_eq_getElem hvlt).symm.trans hv)
  have hcast : ∀ (τ₁ τ₂ : Ty) (h : τ₁ = τ₂) (h₁ : Δ[v]? = some τ₁) (h₂ : Δ[v]? = some τ₂)
      (ρ' : EnvVal Δ), ρ'.get h₂ = h ▸ ρ'.get h₁ := by
    intro τ₁ τ₂ h; subst h; intro _ _ _; rfl
  rw [hcast Δ[v] (.vec .real n) hty (List.getElem?_eq_getElem hvlt) hv, EnvVal.get_eq_apply]
  simp only [EnvVal.updateVecBlock, ↓reduceDIte]
  exact eq_rec_symm_eq (P := Ty.Denote) hty x

/-- Reading `EnvVal.updateVecBlock` at element level `v + 1 + i` returns `x i`. -/
theorem EnvVal.get_updateVecBlock_elem {Δ : TyCtx} (ρ : EnvVal Δ) {v n : ℕ}
    (hv : Δ[v]? = some (.vec .real n)) (he : ∀ i : Fin n, Δ[v + 1 + i.1]? = some .real)
    (x : Fin n → ℝ) (i : Fin n) :
    (ρ.updateVecBlock v n hv he x).get (he i) = x i := by
  have hilt : v + 1 + i.1 < Δ.length := by
    by_contra hge
    have hi := he i
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi
    cases hi
  have hty : Δ[v + 1 + i.1] = .real :=
    Option.some.inj ((List.getElem?_eq_getElem hilt).symm.trans (he i))
  have hcast : ∀ (τ₁ τ₂ : Ty) (h : τ₁ = τ₂) (h₁ : Δ[v + 1 + i.1]? = some τ₁)
      (h₂ : Δ[v + 1 + i.1]? = some τ₂) (ρ' : EnvVal Δ), ρ'.get h₂ = h ▸ ρ'.get h₁ := by
    intro τ₁ τ₂ h; subst h; intro _ _ _; rfl
  rw [hcast Δ[v + 1 + i.1] .real hty (List.getElem?_eq_getElem hilt) (he i), EnvVal.get_eq_apply]
  have hne : v + 1 + i.1 ≠ v := by omega
  have hr : v + 1 ≤ v + 1 + i.1 ∧ v + 1 + i.1 < v + 1 + n := ⟨by omega, by omega⟩
  simp only [EnvVal.updateVecBlock, hne, ↓reduceDIte, hr, and_self]
  have hi_eq : (⟨v + 1 + i.1 - (v + 1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rw [hi_eq]
  exact eq_rec_symm_eq (P := Ty.Denote) hty (x i)

/-- Reading `EnvVal.updateVecBlock` outside `[v, v + 1 + n)` leaves `ρ.get hw` unchanged. -/
theorem EnvVal.get_updateVecBlock_outside {Δ : TyCtx} (ρ : EnvVal Δ) {v n : ℕ}
    (hv : Δ[v]? = some (.vec .real n)) (he : ∀ i : Fin n, Δ[v + 1 + i.1]? = some .real)
    (x : Fin n → ℝ) {w : Level} {τ : Ty} (hw : Δ[w]? = some τ)
    (hout : w < v ∨ v + 1 + n ≤ w) :
    (ρ.updateVecBlock v n hv he x).get hw = ρ.get hw := by
  have hwlt : w < Δ.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hw; cases hw
  have hty : Δ[w] = τ :=
    Option.some.inj ((List.getElem?_eq_getElem hwlt).symm.trans hw)
  have hcast : ∀ (τ₁ τ₂ : Ty) (h : τ₁ = τ₂) (h₁ : Δ[w]? = some τ₁) (h₂ : Δ[w]? = some τ₂)
      (ρ' : EnvVal Δ), ρ'.get h₂ = h ▸ ρ'.get h₁ := by
    intro τ₁ τ₂ h; subst h; intro _ _ _; rfl
  rw [hcast Δ[w] τ hty (List.getElem?_eq_getElem hwlt) hw,
    hcast Δ[w] τ hty (List.getElem?_eq_getElem hwlt) hw,
    EnvVal.get_eq_apply, EnvVal.get_eq_apply]
  have hne : w ≠ v := by
    rcases hout with h | h
    · exact Nat.ne_of_lt h
    · exact Nat.ne_of_gt (by omega)
  have hnr : ¬ (v + 1 ≤ w ∧ w < v + 1 + n) := by
    rintro ⟨h1, h2⟩
    rcases hout with h | h
    · exact absurd (lt_of_le_of_lt h1 h) (by omega)
    · exact absurd h2 (Nat.not_lt.2 h)
  simp [EnvVal.updateVecBlock, hne, hnr]

/-- `extractVecVal` of `EnvVal.updateVecBlock` equals the `updVec` update of
`solveVectorVariable_equisat`. -/
theorem extractVecVal_updateVecBlock {Δ : TyCtx} (ρ : EnvVal Δ) {v n : ℕ}
    (hv : Δ[v]? = some (.vec .real n)) (he : ∀ i : Fin n, Δ[v + 1 + i.1]? = some .real)
    (x : Fin n → ℝ) :
    extractVecVal (ρ.updateVecBlock v n hv he x) =
      Function.update (extractVecVal ρ) v
        (fun m => if h : m = n then h ▸ x else extractVecVal ρ v m) := by
  funext w m
  by_cases hwv : w = v
  · subst hwv
    rw [Function.update_self]
    by_cases hm : m = n
    · subst hm
      simp only [↓reduceDIte]
      rw [extractVecVal_get _ hv, EnvVal.get_updateVecBlock_vec]
    · simp only [hm, ↓reduceDIte]
      exact extractVecVal_eq_of_get_eq fun m' hw hmeq => by
        rw [hv] at hw
        injection hw with hty
        injection hty with _ heq
        exact absurd (heq.trans hmeq).symm hm
  · rw [Function.update_of_ne hwv]
    refine extractVecVal_eq_of_get_eq fun m' hw _ => ?_
    have hout : w < v ∨ v + 1 + n ≤ w := by
      by_contra h
      push Not at h
      have hlt : v < w := Nat.lt_of_le_of_ne h.1 (Ne.symm hwv)
      let i : Fin n := ⟨w - (v + 1), by omega⟩
      have hwi : v + 1 + i.1 = w := by simp [i]; omega
      have h1 := he i
      rw [hwi, hw] at h1
      cases h1
    exact EnvVal.get_updateVecBlock_outside ρ hv he x hw hout

/-- `extractRealVal` of `EnvVal.updateVecBlock` equals `updateVecElems` from
`solveVectorVariable_equisat`. -/
theorem extractRealVal_updateVecBlock {Δ : TyCtx} (ρ : EnvVal Δ) {v n : ℕ}
    (hv : Δ[v]? = some (.vec .real n)) (he : ∀ i : Fin n, Δ[v + 1 + i.1]? = some .real)
    (elems : Fin n → RealVar) (helems : ∀ i : Fin n, elems i = v + 1 + i.1) (x : Fin n → ℝ) :
    extractRealVal (ρ.updateVecBlock v n hv he x) =
      updateVecElems (extractRealVal ρ) elems x (List.finRange n) := by
  have hinj : Function.Injective elems := by
    intro i j hij
    have hnat : v + 1 + i.1 = v + 1 + j.1 := by
      simpa [helems i, helems j] using hij
    exact Fin.ext (Nat.add_left_cancel hnat)
  funext r
  by_cases hr : v + 1 ≤ (r : ℕ) ∧ (r : ℕ) < v + 1 + n
  · let i : Fin n := ⟨(r : ℕ) - (v + 1), Nat.sub_lt_left_of_lt_add hr.1 hr.2⟩
    have hri' : v + 1 + i.1 = (r : ℕ) := Nat.add_sub_of_le hr.1
    have hri : r = elems i := by rw [helems i, hri']
    rw [hri, updateVecElems_apply_of_mem hinj x (List.mem_finRange i), ← hri,
      extractRealVal_get _ (hri' ▸ he i)]
    have hget := EnvVal.get_updateVecBlock_elem ρ hv he x i
    simpa [hri'] using hget
  · have hnotmem : ∀ i ∈ List.finRange n, r ≠ elems i := by
      intro i _ h
      apply hr
      have h' : (r : ℕ) = v + 1 + i.1 := by rw [h, helems i]
      rw [h']
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.2 _⟩
    rw [updateVecElems_apply_of_not_mem x hnotmem]
    by_cases hrv : r = v
    · subst hrv
      exact extractRealVal_eq_of_get_eq fun hget => by rw [hv] at hget; cases hget
    · have hout : (r : ℕ) < v ∨ v + 1 + n ≤ (r : ℕ) := by
        by_contra h
        push Not at h
        have hlt : v < (r : ℕ) := Nat.lt_of_le_of_ne h.1 (Ne.symm hrv)
        exact hr ⟨hlt, h.2⟩
      exact extractRealVal_eq_of_get_eq fun hget =>
        EnvVal.get_updateVecBlock_outside ρ hv he x hget hout

/-! ### Section 3.9: Linear Assertion Compilers (`compileEq`, `compileIneq`, `compileVecEq`) -/

/-- Compile a scalar linear `Value` of type `Real` into a sparse `LinearExpr RealVar ℝ`
(`compileRealAssert`, Section 3.9, `main.tex:1107, 1312-1328`). -/
@[expose] noncomputable def compileRealExpr : Value → Option (LinearExpr RealVar ℝ)
  | .realLit r => some (.constExpr r)
  | .var v [] => some (.singleVar v 1)
  | .add e₁ e₂ => do
      let l₁ ← compileRealExpr e₁
      let l₂ ← compileRealExpr e₂
      some (l₁.add l₂)
  | .mul e₁ e₂ => do
      let l₁ ← compileRealExpr e₁
      let l₂ ← compileRealExpr e₂
      by
        classical
        exact if l₁.coeffs = 0 then some (l₂.smul l₁.const)
          else if l₂.coeffs = 0 then some (l₁.smul l₂.const)
          else none
  | _ => none

/-- **Soundness of `compileRealExpr`**: preserves scoping and exact real denotation. -/
theorem compileRealExpr_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {ctx : Ctx} :
    ∀ {e : Value} {lin : LinearExpr RealVar ℝ},
      (he : TypingValue nsig ctx.boundVars e .real) →
      compileRealExpr e = some lin →
      (∀ v, lin.references v → ctx.boundVars[v]? = some .real) ∧
      (∀ ρ, lin.evalReal (extractRealVal ρ) = denoteValue nets he ρ)
  | .realLit r, _, .realLit _, h => by
      simp only [compileRealExpr, Option.some.injEq] at h; subst h
      exact ⟨fun v hv => False.elim (LinearExpr.not_references_constExpr r v hv),
        fun ρ => by simp⟩
  | .var v [], _, .var hget hsp, h => by
      cases hsp with
      | nil =>
        simp only [compileRealExpr, Option.some.injEq] at h; subst h
        refine ⟨fun w hw => ?_, fun ρ => ?_⟩
        · rw [LinearExpr.references_iff, LinearExpr.coeff_singleVar] at hw
          split_ifs at hw with hvw
          · subst hvw; exact hget
          · exact False.elim (hw rfl)
        · simp [extractRealVal_get ρ hget]
  | .add e₁ e₂, _, .add h₁ h₂, h => by
      simp only [compileRealExpr, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      rcases h with ⟨l₁, hl₁, l₂, hl₂, rfl⟩
      obtain ⟨hs₁, hd₁⟩ := compileRealExpr_sound nets h₁ hl₁
      obtain ⟨hs₂, hd₂⟩ := compileRealExpr_sound nets h₂ hl₂
      refine ⟨fun v hv => ?_, fun ρ => by simp [hd₁ ρ, hd₂ ρ]⟩
      rw [LinearExpr.references_iff, LinearExpr.coeff_add] at hv
      by_cases h1 : l₁.coeff v ≠ 0
      · exact hs₁ v ((LinearExpr.references_iff v l₁).2 h1)
      · push Not at h1
        rw [h1, zero_add] at hv
        exact hs₂ v ((LinearExpr.references_iff v l₂).2 hv)
  | .mul e₁ e₂, _, .mul h₁ h₂, h => by
      classical
      simp only [compileRealExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨l₁, hl₁, l₂, hl₂, hite⟩
      obtain ⟨hs₁, hd₁⟩ := compileRealExpr_sound nets h₁ hl₁
      obtain ⟨hs₂, hd₂⟩ := compileRealExpr_sound nets h₂ hl₂
      by_cases hc₁ : l₁.coeffs = 0
      · simp only [hc₁, ↓reduceIte, Option.some.injEq] at hite
        subst hite
        refine ⟨fun v hv => ?_, fun ρ => ?_⟩
        · rw [LinearExpr.references_iff, LinearExpr.coeff_smul] at hv
          exact hs₂ v ((LinearExpr.references_iff v l₂).2 (right_ne_zero_of_mul hv))
        · simp only [LinearExpr.evalReal_smul, hd₂ ρ, denoteValue_mul]
          rw [← LinearExpr.evalReal_of_coeffs_zero (ρ := extractRealVal ρ) hc₁, hd₁ ρ]
      · simp only [hc₁, ↓reduceIte] at hite
        by_cases hc₂ : l₂.coeffs = 0
        · simp only [hc₂, ↓reduceIte, Option.some.injEq] at hite
          subst hite
          refine ⟨fun v hv => ?_, fun ρ => ?_⟩
          · rw [LinearExpr.references_iff, LinearExpr.coeff_smul] at hv
            exact hs₁ v ((LinearExpr.references_iff v l₁).2 (right_ne_zero_of_mul hv))
          · simp only [LinearExpr.evalReal_smul, hd₁ ρ, denoteValue_mul]
            rw [← LinearExpr.evalReal_of_coeffs_zero (ρ := extractRealVal ρ) hc₂, hd₂ ρ, mul_comm]
        · simp [hc₂] at hite
  | .var _ (_ :: _), _, _, h => by simp [compileRealExpr] at h
  | .ite _ _ _, _, _, h => by simp [compileRealExpr] at h
  | .at _ _, _, _, h => by simp [compileRealExpr] at h
  | .fold _ _ _, _, _, h => by simp [compileRealExpr] at h

/-- Compile a scalar equality `x == y` into a `MaybeTrivial QuerySet` (`compileEq`, Section 3.9,
`main.tex:1090`). -/
@[expose] noncomputable def compileEq (x y : Value) : Option (MaybeTrivial QuerySet) := do
  let lx ← compileRealExpr x
  let ly ← compileRealExpr y
  let d := lx.sub ly
  by
    classical
    exact if d.coeffs = 0 then some (.trivial (decide (d.const = 0)))
      else some (.nonTrivial [.atom (.re ⟨d⟩)])

/-- **Soundness of `compileEq`**: preserves scoping and exact real equality semantics. -/
theorem compileEq_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {ctx : Ctx}
    {x y : Value} {mq : MaybeTrivial QuerySet}
    (hx : TypingValue nsig ctx.boundVars x .real) (hy : TypingValue nsig ctx.boundVars y .real)
    (h : compileEq x y = some mq) :
    mq.InCtx ctx ∧
    ∀ ρ, mq.eval (QuerySet.eval (extractRealVal ρ) (extractVecVal ρ)) ↔
      denoteValue nets (.eq hx hy) ρ := by
  classical
  simp only [compileEq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨lx, hlx, ly, hly, hite⟩
  obtain ⟨hsx, hdx⟩ := compileRealExpr_sound nets hx hlx
  obtain ⟨hsy, hdy⟩ := compileRealExpr_sound nets hy hly
  have hd_val : ∀ ρ, (lx.sub ly).evalReal (extractRealVal ρ) =
      denoteValue nets hx ρ - denoteValue nets hy ρ := fun ρ => by
    rw [LinearExpr.evalReal_sub, hdx ρ, hdy ρ]
  by_cases hc : (lx.sub ly).coeffs = 0
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hite
    subst hite
    refine ⟨trivial, fun ρ => ?_⟩
    simp only [MaybeTrivial.eval_trivial, decide_eq_true_eq, denoteValue_eq]
    rw [← LinearExpr.evalReal_of_coeffs_zero (ρ := extractRealVal ρ) hc, hd_val ρ, sub_eq_zero]
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hite
    subst hite
    refine ⟨fun q hq => ?_, fun ρ => ?_⟩
    · simp only [List.mem_singleton] at hq; subst hq
      intro v hv
      rw [LinearExpr.references_iff, LinearExpr.coeff_sub] at hv
      by_cases h1 : lx.coeff v ≠ 0
      · exact hsx v ((LinearExpr.references_iff v lx).2 h1)
      · push Not at h1
        rw [h1, zero_sub, neg_ne_zero] at hv
        exact hsy v ((LinearExpr.references_iff v ly).2 hv)
    · simp only [MaybeTrivial.eval_nonTrivial, QuerySet.eval_singleton, Query.eval_atom,
        Assertion.eval_re, RealEquality.eval_iff, hd_val ρ, sub_eq_zero, denoteValue_eq]

/-- Compile a scalar order inequality `x op y` into a `MaybeTrivial QuerySet`
(`compileIneq`, Section 3.9, `main.tex:1089`). -/
@[expose] noncomputable def compileIneq (op : OrderOp) (x y : Value) :
    Option (MaybeTrivial QuerySet) := do
  let lx ← compileRealExpr x
  let ly ← compileRealExpr y
  let d := lx.sub ly
  by
    classical
    exact if d.coeffs = 0 then some (.trivial (decide (op.eval d.const 0)))
      else some (.nonTrivial [.atom (.ri ⟨op, d⟩)])

/-- **Soundness of `compileIneq`**: preserves scoping and exact scalar inequality semantics. -/
theorem compileIneq_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {ctx : Ctx}
    {op : OrderOp} {x y : Value} {mq : MaybeTrivial QuerySet}
    (hx : TypingValue nsig ctx.boundVars x .real) (hy : TypingValue nsig ctx.boundVars y .real)
    (h : compileIneq op x y = some mq) :
    mq.InCtx ctx ∧
    ∀ ρ, mq.eval (QuerySet.eval (extractRealVal ρ) (extractVecVal ρ)) ↔
      denoteValue nets (.order op hx hy) ρ := by
  classical
  simp only [compileIneq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨lx, hlx, ly, hly, hite⟩
  obtain ⟨hsx, hdx⟩ := compileRealExpr_sound nets hx hlx
  obtain ⟨hsy, hdy⟩ := compileRealExpr_sound nets hy hly
  have hd_val : ∀ ρ, (lx.sub ly).evalReal (extractRealVal ρ) =
      denoteValue nets hx ρ - denoteValue nets hy ρ := fun ρ => by
    rw [LinearExpr.evalReal_sub, hdx ρ, hdy ρ]
  have hop_sub : ∀ a b : ℝ, op.eval (a - b) 0 ↔ op.eval a b := by
    intro a b; cases op <;> simp [sub_pos, sub_nonneg]
  by_cases hc : (lx.sub ly).coeffs = 0
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hite
    subst hite
    refine ⟨trivial, fun ρ => ?_⟩
    simp only [MaybeTrivial.eval_trivial, decide_eq_true_eq, denoteValue_order]
    rw [← LinearExpr.evalReal_of_coeffs_zero (ρ := extractRealVal ρ) hc, hd_val ρ, hop_sub]
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hite
    subst hite
    refine ⟨fun q hq => ?_, fun ρ => ?_⟩
    · simp only [List.mem_singleton] at hq; subst hq
      intro v hv
      rw [LinearExpr.references_iff, LinearExpr.coeff_sub] at hv
      by_cases h1 : lx.coeff v ≠ 0
      · exact hsx v ((LinearExpr.references_iff v lx).2 h1)
      · push Not at h1
        rw [h1, zero_sub, neg_ne_zero] at hv
        exact hsy v ((LinearExpr.references_iff v ly).2 hv)
    · simp only [MaybeTrivial.eval_nonTrivial, QuerySet.eval_singleton, Query.eval_atom,
        Assertion.eval_ri, RealInequality.eval_iff, hd_val ρ, hop_sub, denoteValue_order]

/-- Infer the static dimension `n` of a vector `Value` in `ctx` from vector literals, registered
vector variables, or vector additions. -/
@[expose] def inferVecDim (ctx : Ctx) : Value → Option ℕ
  | .vecLit vs => some vs.length
  | .var v [] => (ctx.lookupVectorVars v).map List.length
  | .vecAdd xs ys => inferVecDim ctx xs <|> inferVecDim ctx ys
  | _ => none

/-- Soundness of `inferVecDim`: whenever `inferVecDim ctx e = some n` on a well-typed real vector
of dimension `m` in a well-formed `ctx`, `n = m`. -/
theorem inferVecDim_sound {nsig : NetworkSig} {ctx : Ctx} (hwf : ctx.WellFormed nsig) :
    ∀ {e : Value} {m n : ℕ},
      TypingValue nsig ctx.boundVars e (.vec .real m) →
      inferVecDim ctx e = some n → n = m
  | .vecLit vs, _, _, .vecLit hvs, h => by
      simp only [inferVecDim, Option.some.injEq] at h
      rw [← h, hvs.length_eq]
  | .var v [], _, _, .var hget hsp, h => by
      cases hsp with
      | nil =>
        simp only [inferVecDim, Option.map_eq_some_iff] at h
        rcases h with ⟨elems, hlu, rfl⟩
        have hmem := Ctx.lookupVectorVars_mem hlu
        have hv := (hwf.vectorVars_valid (v, elems) hmem).1
        rw [hv] at hget
        cases Option.some.inj hget
        rfl
  | .vecAdd xs ys, _, _, .vecAdd hxs hys, h => by
      simp only [inferVecDim, Option.orElse_eq_orElse] at h
      cases hx : inferVecDim ctx xs with
      | some n₁ =>
        rw [hx] at h
        simp only [Option.orElse_some, Option.some.injEq] at h
        subst h
        exact inferVecDim_sound hwf hxs hx
      | none =>
        rw [hx] at h
        simp only [Option.orElse_none] at h
        exact inferVecDim_sound hwf hys h
  | .var _ (_ :: _), _, _, _, h => by simp [inferVecDim] at h
  | .ite _ _ _, _, _, _, h => by simp [inferVecDim] at h
  | .at _ _, _, _, _, h => by simp [inferVecDim] at h
  | .map _ _, _, _, _, h => by simp [inferVecDim] at h
  | .fold _ _ _, _, _, _, h => by simp [inferVecDim] at h
  | .netApp _ _, _, _, _, h => by simp [inferVecDim] at h

/-- Compile a vector linear `Value` of dimension `n` into a sparse
`LinearExpr VectorVar (Fin n → ℝ)`. -/
@[expose] noncomputable def compileVecExpr (n : ℕ) :
    Value → Option (LinearExpr VectorVar (Fin n → ℝ))
  | .var v [] => some (.singleVar v 1)
  | .vecLit vs =>
      if vs.length = n then
        match vs.mapM (fun v => match v with | .realLit r => some r | _ => none) with
        | some rs =>
            if hrs : rs.length = n then
              some (.constExpr fun i : Fin n => rs[i.1]'(hrs.symm ▸ i.2))
            else none
        | none => none
      else none
  | .vecAdd xs ys => do
      let l₁ ← compileVecExpr n xs
      let l₂ ← compileVecExpr n ys
      some (l₁.add l₂)
  | _ => none

private theorem mapM_realLit_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx} :
    {n : ℕ} → {vs : List Value} → {rs : List ℝ} →
    (hvs : VecTyping nsig Δ .real n vs) →
    vs.mapM (fun v => match v with | .realLit r => some r | _ => none) = some rs →
    ∃ (hlen : rs.length = n),
      ∀ (ρ : EnvVal Δ) (i : Fin n), rs[i.1]'(hlen.symm ▸ i.2) = denoteVec nets hvs ρ i
  | 0, [], _, .nil, h => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun _ i => Fin.elim0 i⟩
  | _ + 1, v :: vs, rs, .cons hv hvs, h => by
      cases v with
      | realLit r =>
        cases hv
        simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        rcases h with ⟨_, rfl, rest, hrest, rfl⟩
        obtain ⟨hlen, hden⟩ := mapM_realLit_sound nets hvs hrest
        refine ⟨by simp [hlen], fun ρ i => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using hden ρ j
      | _ => simp [List.mapM_cons, bind] at h

/-- **Soundness of `compileVecExpr`**: preserves scoping and exact coordinatewise denotation. -/
theorem compileVecExpr_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {ctx : Ctx} {n : ℕ} :
    ∀ {e : Value} {lin : LinearExpr VectorVar (Fin n → ℝ)},
      (he : TypingValue nsig ctx.boundVars e (.vec .real n)) →
      compileVecExpr n e = some lin →
      (∀ v, lin.references v → ctx.boundVars[v]? = some (.vec .real n)) ∧
      (∀ ρ i, lin.evalVec (fun w => extractVecVal ρ w n) i = denoteValue nets he ρ i)
  | .var v [], _, .var hget hsp, h => by
      cases hsp with
      | nil =>
        simp only [compileVecExpr, Option.some.injEq] at h; subst h
        refine ⟨fun w hw => ?_, fun ρ i => ?_⟩
        · rw [LinearExpr.references_iff, LinearExpr.coeff_singleVar] at hw
          split_ifs at hw with hvw
          · subst hvw; exact hget
          · exact False.elim (hw rfl)
        · simp [extractVecVal_get ρ hget]
  | .vecLit vs, _, .vecLit hvs, h => by
      dsimp only [compileVecExpr] at h
      have hlen : vs.length = n := hvs.length_eq
      simp only [hlen, ↓reduceIte] at h
      split at h
      · next rs hm =>
        obtain ⟨hrs, hden⟩ := mapM_realLit_sound nets hvs hm
        simp only [hrs, ↓reduceDIte, Option.some.injEq] at h
        subst h
        refine ⟨fun v hv => False.elim (LinearExpr.not_references_constExpr _ v hv),
          fun ρ i => by simpa [denoteValue_vecLit] using hden ρ i⟩
      · cases h
  | .vecAdd xs ys, _, .vecAdd hxs hys, h => by
      simp only [compileVecExpr, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      rcases h with ⟨l₁, hl₁, l₂, hl₂, rfl⟩
      obtain ⟨hs₁, hd₁⟩ := compileVecExpr_sound nets hxs hl₁
      obtain ⟨hs₂, hd₂⟩ := compileVecExpr_sound nets hys hl₂
      refine ⟨fun v hv => ?_, fun ρ i => by simp [hd₁ ρ i, hd₂ ρ i]⟩
      rw [LinearExpr.references_iff, LinearExpr.coeff_add] at hv
      by_cases h1 : l₁.coeff v ≠ 0
      · exact hs₁ v ((LinearExpr.references_iff v l₁).2 h1)
      · push Not at h1
        rw [h1, zero_add] at hv
        exact hs₂ v ((LinearExpr.references_iff v l₂).2 hv)
  | .var _ (_ :: _), _, _, h => by simp [compileVecExpr] at h
  | .ite _ _ _, _, _, h => by simp [compileVecExpr] at h
  | .at _ _, _, _, h => by simp [compileVecExpr] at h
  | .map _ _, _, _, h => by simp [compileVecExpr] at h
  | .fold _ _ _, _, _, h => by simp [compileVecExpr] at h
  | .netApp _ _, _, _, h => by simp [compileVecExpr] at h

/-- Expand a vector literal or registered vector variable into its list of scalar element `Value`s
for elementwise equality compilation. -/
@[expose] def expandToElems (ctx : Ctx) : Value → Option (List Value)
  | .vecLit vs => some vs
  | .var v [] => (ctx.lookupVectorVars v).map (fun elems => elems.map (fun e => .var e []))
  | _ => none

private theorem expandToElems_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {ctx : Ctx}
    (hwf : ctx.WellFormed nsig) {n : ℕ} {e : Value} {vs : List Value}
    (he : TypingValue nsig ctx.boundVars e (.vec .real n))
    (h : expandToElems ctx e = some vs) :
    ∃ (hvs : VecTyping nsig ctx.boundVars .real n vs),
      ∀ (ρ : EnvVal ctx.boundVars), CtxCoherent nets ctx ρ →
        denoteVec nets hvs ρ = denoteValue nets he ρ := by
  cases e with
  | vecLit ws =>
    cases he with
    | vecLit hws =>
      simp only [expandToElems, Option.some.injEq] at h
      subst h
      exact ⟨hws, fun ρ _ => (denoteValue_vecLit nets hws ρ).symm⟩
  | var v sp =>
    cases sp with
    | cons _ _ => simp [expandToElems] at h
    | nil =>
      cases he with
      | var hget hsp =>
        cases hsp with
        | nil =>
          simp only [expandToElems, Option.map_eq_some_iff] at h
          rcases h with ⟨elems, hlu, rfl⟩
          have hmem := Ctx.lookupVectorVars_mem hlu
          obtain ⟨hv_get, he_get, _⟩ := hwf.vectorVars_valid (v, elems) hmem
          rw [hv_get] at hget
          cases Option.some.inj hget
          have hvt : ∀ (es : List RealVar), (∀ r ∈ es, ctx.boundVars[r]? = some .real) →
              ∃ (hes : VecTyping nsig ctx.boundVars .real es.length (es.map fun r => .var r [])),
                ∀ (ρ : EnvVal ctx.boundVars) (i : Fin es.length)
                  (hr : ctx.boundVars[es[i]]? = some .real),
                  denoteVec nets hes ρ i = ρ.get hr := by
            intro es
            induction es with
            | nil => intro _; exact ⟨.nil, fun _ i _ => Fin.elim0 i⟩
            | cons r rs ih =>
              intro hall
              have hr₀ : ctx.boundVars[r]? = some .real := hall r List.mem_cons_self
              obtain ⟨hrs, hden⟩ := ih (fun r' hr' => hall r' (List.mem_cons_of_mem _ hr'))
              refine ⟨.cons (.var hr₀ .nil) hrs, fun ρ i => ?_⟩
              refine Fin.cases ?_ (fun j => ?_) i
              · intro _; simp only [denoteVec_cons, Fin.cons_zero, denoteValue_var_nil]; rfl
              · intro hr; simp only [denoteVec_cons, Fin.cons_succ]; exact hden ρ j hr
          obtain ⟨hvs, hden⟩ := hvt elems he_get
          refine ⟨hvs, fun ρ hcoh => funext fun i => ?_⟩
          have hei : ctx.boundVars[elems[i]]? = some .real := he_get _ (List.getElem_mem i.2)
          rw [hden ρ i hei, denoteValue_var_nil]
          exact (hcoh.vec_elem_eq (v, elems) hmem hv_get i hei).symm
  | _ => simp [expandToElems] at h

/-- Compile two same-length lists of scalar element `Value`s into a conjunction of scalar
equalities. -/
@[expose] noncomputable def compileEqList :
    List Value → List Value → Option (MaybeTrivial QuerySet)
  | [], [] => some (.trivial true)
  | x :: xs, y :: ys => do
      let q₁ ← compileEq x y
      let q₂ ← compileEqList xs ys
      some (andTrivial (cartesianProduct .conj) q₁ q₂)
  | _, _ => none

private theorem andTrivial_cartesian_inCtx {ctx : Ctx} {m₁ m₂ : MaybeTrivial QuerySet}
    (h₁ : m₁.InCtx ctx) (h₂ : m₂.InCtx ctx) :
    (andTrivial (cartesianProduct .conj) m₁ m₂).InCtx ctx := by
  cases m₁ with
  | trivial b => cases b with
    | false => simp [MaybeTrivial.InCtx]
    | true => simpa using h₂
  | nonTrivial qs₁ =>
    cases m₂ with
    | trivial b => cases b with
      | false => simp [MaybeTrivial.InCtx]
      | true => simpa using h₁
    | nonTrivial qs₂ =>
      simp only [andTrivial_nonTrivial, MaybeTrivial.InCtx]
      intro q hq
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := mem_cartesianProduct_iff.1 hq
      exact ⟨h₁ q₁ hq₁, h₂ q₂ hq₂⟩

private theorem compileEqList_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {ctx : Ctx} :
    {n : ℕ} → {xs ys : List Value} → {mq : MaybeTrivial QuerySet} →
    (hxs : VecTyping nsig ctx.boundVars .real n xs) →
    (hys : VecTyping nsig ctx.boundVars .real n ys) →
    compileEqList xs ys = some mq →
    mq.InCtx ctx ∧
    ∀ ρ, mq.eval (QuerySet.eval (extractRealVal ρ) (extractVecVal ρ)) ↔
      denoteVec nets hxs ρ = denoteVec nets hys ρ
  | 0, [], [], _, .nil, .nil, h => by
      simp only [compileEqList, Option.some.injEq] at h; subst h
      exact ⟨trivial, fun _ => by simp⟩
  | _ + 1, x :: xs, y :: ys, _, .cons hx hxs, .cons hy hys, h => by
      simp only [compileEqList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at h
      rcases h with ⟨q₁, hq₁, q₂, hq₂, rfl⟩
      obtain ⟨hs₁, hd₁⟩ := compileEq_sound nets hx hy hq₁
      obtain ⟨hs₂, hd₂⟩ := compileEqList_sound nets hxs hys hq₂
      refine ⟨andTrivial_cartesian_inCtx hs₁ hs₂, fun ρ => ?_⟩
      rw [andTrivial_eval_iff (cartesianProduct_conj_eval_iff _ _), hd₁ ρ, hd₂ ρ,
        denoteValue_eq, denoteVec_cons, denoteVec_cons]
      constructor
      · rintro ⟨hhead, htail⟩; rw [hhead, htail]
      · intro heq
        refine ⟨by simpa using congrFun heq 0, funext fun j => by simpa using congrFun heq j.succ⟩

/-- Compile a vector equality `xs == ys` into a `MaybeTrivial QuerySet` (`compileVecEq`,
Section 3.9, `main.tex:1091, 1107`): emits a single `VectorEquality` whenever both sides are
pure vector linear combinations (enabling vector-level variable elimination), and falls back to
coordinatewise scalar equalities when an operand is a vector literal containing scalar linear
expressions (e.g., `[a, b] == x₀` in `example6`). -/
@[expose] noncomputable def compileVecEq (ctx : Ctx) (xs ys : Value) :
    Option (MaybeTrivial QuerySet) :=
  match inferVecDim ctx xs <|> inferVecDim ctx ys with
  | some n =>
      match compileVecExpr n xs, compileVecExpr n ys with
      | some lx, some ly =>
          let d := lx.sub ly
          by
            classical
            exact if d.coeffs = 0 then some (.trivial (decide (∀ i : Fin n, d.const i = 0)))
              else some (.nonTrivial [.atom (.ve ⟨n, d⟩)])
      | _, _ => do
          let exs ← expandToElems ctx xs
          let eys ← expandToElems ctx ys
          compileEqList exs eys
  | none => none

/-- **Soundness of `compileVecEq`**: preserves scoping and exact vector equality semantics on
every `CtxCoherent` valuation. -/
theorem compileVecEq_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {ctx : Ctx}
    (hwf : ctx.WellFormed nsig) {n : ℕ} {xs ys : Value} {mq : MaybeTrivial QuerySet}
    (hxs : TypingValue nsig ctx.boundVars xs (.vec .real n))
    (hys : TypingValue nsig ctx.boundVars ys (.vec .real n))
    (h : compileVecEq ctx xs ys = some mq) :
    mq.InCtx ctx ∧
    ∀ ρ, CtxCoherent nets ctx ρ →
      (mq.eval (QuerySet.eval (extractRealVal ρ) (extractVecVal ρ)) ↔
        denoteValue nets (.vecEq hxs hys) ρ) := by
  classical
  dsimp only [compileVecEq] at h
  cases hdim : (inferVecDim ctx xs <|> inferVecDim ctx ys) with
  | none => rw [hdim] at h; cases h
  | some m =>
    rw [hdim] at h
    have hmn : m = n := by
      simp only [Option.orElse_eq_orElse] at hdim
      cases h1 : inferVecDim ctx xs with
      | some k =>
        rw [h1] at hdim
        simp only [Option.orElse_some, Option.some.injEq] at hdim
        subst hdim
        exact inferVecDim_sound hwf hxs h1
      | none =>
        rw [h1] at hdim
        simp only [Option.orElse_none] at hdim
        exact inferVecDim_sound hwf hys hdim
    subst hmn
    have hfallback :
        (do
          let exs ← expandToElems ctx xs
          let eys ← expandToElems ctx ys
          compileEqList exs eys) = some mq →
        mq.InCtx ctx ∧
        ∀ ρ, CtxCoherent nets ctx ρ →
          (mq.eval (QuerySet.eval (extractRealVal ρ) (extractVecVal ρ)) ↔
            denoteValue nets (.vecEq hxs hys) ρ) := by
      intro hf
      simp only [bind, Option.bind_eq_some_iff] at hf
      rcases hf with ⟨exs, hexs, eys, heys, hcomp⟩
      obtain ⟨hvx, hdx⟩ := expandToElems_sound nets hwf hxs hexs
      obtain ⟨hvy, hdy⟩ := expandToElems_sound nets hwf hys heys
      obtain ⟨hsc, hde⟩ := compileEqList_sound nets hvx hvy hcomp
      refine ⟨hsc, fun ρ hcoh => ?_⟩
      rw [hde ρ, hdx ρ hcoh, hdy ρ hcoh, denoteValue_vecEq]
    dsimp only at h
    cases hx : compileVecExpr m xs with
    | none => rw [hx] at h; dsimp only at h; exact hfallback h
    | some lx =>
      rw [hx] at h
      cases hy : compileVecExpr m ys with
      | none => rw [hy] at h; dsimp only at h; exact hfallback h
      | some ly =>
        rw [hy] at h; dsimp only at h
        obtain ⟨hsx, hdx⟩ := compileVecExpr_sound nets hxs hx
        obtain ⟨hsy, hdy⟩ := compileVecExpr_sound nets hys hy
        have hd_val : ∀ ρ i, (lx.sub ly).evalVec (fun w => extractVecVal ρ w m) i =
            denoteValue nets hxs ρ i - denoteValue nets hys ρ i := fun ρ i => by
          rw [LinearExpr.evalVec_sub, hdx ρ i, hdy ρ i]
        by_cases hc : (lx.sub ly).coeffs = 0
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h
          subst h
          refine ⟨trivial, fun ρ _ => ?_⟩
          simp only [MaybeTrivial.eval_trivial, decide_eq_true_eq, denoteValue_vecEq, funext_iff]
          refine forall_congr' fun i => ?_
          rw [← LinearExpr.evalVec_of_coeffs_zero (ρ := fun w => extractVecVal ρ w m) hc i,
            hd_val ρ i, sub_eq_zero]
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h
          subst h
          refine ⟨fun q hq => ?_, fun ρ _ => ?_⟩
          · simp only [List.mem_singleton] at hq; subst hq
            intro v hv
            rw [LinearExpr.references_iff, LinearExpr.coeff_sub] at hv
            by_cases h1 : lx.coeff v ≠ 0
            · exact hsx v ((LinearExpr.references_iff v lx).2 h1)
            · push Not at h1
              rw [h1, zero_sub, neg_ne_zero] at hv
              exact hsy v ((LinearExpr.references_iff v ly).2 hv)
          · simp only [MaybeTrivial.eval_nonTrivial, QuerySet.eval_singleton, Query.eval_atom,
              Assertion.eval_ve, VectorEquality.eval_iff, hd_val ρ, sub_eq_zero,
              denoteValue_vecEq, funext_iff]

end Papers.arxiv_2402_01353
