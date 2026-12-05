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

public import Papers.arxiv_2402_01353.Assertions
import Mathlib.Tactic.Linarith

/-!
# Query Compilation and Top-Level Property Compilation (Sections 3.9–3.10)

This module formalizes the two core recursive compilation passes of `arXiv:2402.01353`:
- `compileQueries` (Section 3.9, `main.tex:1079-1101`) together with existential variable
  elimination (`eliminateExists`, Section 3.10, `main.tex:1148-1155`) for `Real`, `Vector Real n`,
  `Bool`, and `Index n` binders;
- `compileProperty` (Section 3.9, `main.tex:1038-1066`) together with `Property.eval` and
  `Property.neg`, compiling closed specifications into boolean trees of negated/non-negated
  embedding-space `QuerySet`s.

## Main definitions

* `compileIndexList`: finite unrolling of `Index n` existential quantifiers into `orTrivial`.
* `compileQueries`: recursive query-set compiler handling boolean connectives, `If`, repaired
  `eliminateNot`, `!=`, vector `!=`, existential elimination via `solveRealVariable` and
  `solveVectorVariable`, and on-demand unblocking.
* `Property.Scoped`, `Property.eval`, `Property.neg`: scoping, semantics, and De Morgan negation
  of compiled top-level properties.
* `compilePropertyVal`, `compileProperty`: top-level property compiler.

## Main results

* `compileQueries_sound`: exact equisatisfiability, scoping, total coherent extensibility, and
  `Ctx.CompilerInv` / `FreshNetworkApps` preservation for `compileQueries`.
* `Property.eval_weaken`, `Property.eval_neg`: extension invariance and negation soundness for
  compiled properties.
* `compileProperty_sound`: **Main End-to-End Compiler Soundness Theorem** — for every closed
  well-typed specification `e : Bool`, whenever `compileProperty` succeeds with `(ctx, prop)`,
  `Property.eval nets ctx prop ↔ denoteExpr nets he EnvVal.empty` under every neural network
  interpretation `nets`.
-/

public section

namespace Papers.arxiv_2402_01353

/-! ### Helper Combinators for `compileQueries` -/

/-- Unroll an existential quantifier over a finite list of `Fin n` indices into a disjunction of
compiled query sets. -/
@[expose] noncomputable def compileIndexList {n : ℕ} (evalFuel : ℕ)
    (go : Value → Ctx → Option (Ctx × MaybeTrivial QuerySet))
    (env : Env) (body : Expr) :
    List (Fin n) → Ctx → Option (Ctx × MaybeTrivial QuerySet)
  | [], ctx => some (ctx, .trivial false)
  | i :: is, ctx => do
      let ni ← evalExpr evalFuel (env ++ [.indexLit i.1]) body
      let (ctx₁, qi) ← go ni ctx
      let (ctx₂, qrest) ← compileIndexList evalFuel go env body is ctx₁
      some (ctx₂, orTrivial (· ++ ·) qi qrest)

/-- `andTrivial (cartesianProduct .conj)` preserves `MaybeTrivial.InCtx`. -/
private theorem andTrivial_cart_inCtx {ctx : Ctx} {m₁ m₂ : MaybeTrivial QuerySet}
    (h₁ : m₁.InCtx ctx) (h₂ : m₂.InCtx ctx) :
    (andTrivial (cartesianProduct .conj) m₁ m₂).InCtx ctx := by
  cases m₁ with
  | trivial b => cases b with
    | false => simp
    | true => simpa using h₂
  | nonTrivial qs₁ =>
    cases m₂ with
    | trivial b => cases b with
      | false => simp
      | true => simpa using h₁
    | nonTrivial qs₂ =>
      simp only [andTrivial_nonTrivial, MaybeTrivial.inCtx_nonTrivial]
      intro q hq
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := mem_cartesianProduct_iff.1 hq
      exact ⟨h₁ q₁ hq₁, h₂ q₂ hq₂⟩

/-- `orTrivial (· ++ ·)` preserves `MaybeTrivial.InCtx`. -/
private theorem orTrivial_append_inCtx {ctx : Ctx} {m₁ m₂ : MaybeTrivial QuerySet}
    (h₁ : m₁.InCtx ctx) (h₂ : m₂.InCtx ctx) :
    (orTrivial (· ++ ·) m₁ m₂).InCtx ctx := by
  cases m₁ with
  | trivial b =>
    cases b with
    | true => simp
    | false => simpa using h₂
  | nonTrivial qs₁ =>
    cases m₂ with
    | trivial b =>
      cases b with
      | true => simp
      | false => simpa using h₁
    | nonTrivial qs₂ =>
      simp only [orTrivial_nonTrivial, MaybeTrivial.inCtx_nonTrivial]
      intro q hq
      rcases List.mem_append.1 hq with h | h
      · exact h₁ q h
      · exact h₂ q h

/-- Exact evaluation semantics of `QuerySet.eval` on list append. -/
private theorem querySet_eval_append (ρR : RealVar → ℝ)
    (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (qs₁ qs₂ : QuerySet) :
    QuerySet.eval ρR ρV (qs₁ ++ qs₂) ↔ QuerySet.eval ρR ρV qs₁ ∨ QuerySet.eval ρR ρV qs₂ := by
  simp only [QuerySet.eval_iff, List.mem_append]
  constructor
  · rintro ⟨q, h | h, hq⟩
    · exact Or.inl ⟨q, h, hq⟩
    · exact Or.inr ⟨q, h, hq⟩
  · rintro (⟨q, h, hq⟩ | ⟨q, h, hq⟩)
    · exact ⟨q, Or.inl h, hq⟩
    · exact ⟨q, Or.inr h, hq⟩

/-! ### Section 3.9–3.10: `compileQueries` (`main.tex:1079-1101, 1148-1155`) -/

/-- Compile a boolean `Value` in global context `ctx` into an extended context and a
`MaybeTrivial QuerySet` (`compileQueries` + `eliminateExists`, Sections 3.9–3.10,
`main.tex:1079-1101, 1148-1155`). Returns `none` on alternating universal quantifiers,
non-linear assertions, unsupported binder types, or fuel exhaustion. -/
@[expose] noncomputable def compileQueries (nsig : NetworkSig) (evalFuel : ℕ) :
    ℕ → Value → Ctx → Option (Ctx × MaybeTrivial QuerySet)
  | 0, _, _ => none
  | depth + 1, expr, ctx =>
    match expr with
    | .boolLit b => some (ctx, .trivial b)
    | .forallV _ _ _ => none
    | .order op x y =>
        tryUnblockBool evalFuel nsig (.order op x y)
          (compileQueries nsig evalFuel depth)
          (fun c => (compileIneq op x y).map (c, ·)) ctx
    | .eq x y =>
        tryUnblockBool evalFuel nsig (.eq x y)
          (compileQueries nsig evalFuel depth)
          (fun c => (compileEq x y).map (c, ·)) ctx
    | .vecEq xs ys =>
        tryUnblockBool evalFuel nsig (.vecEq xs ys)
          (compileQueries nsig evalFuel depth)
          (fun c => (compileVecEq c xs ys).map (c, ·)) ctx
    | .ite c x y => compileQueries nsig evalFuel depth (eliminateIf c x y) ctx
    | .not x =>
        let (ctx₁, x') := eliminateNot evalFuel nsig depth x ctx
        compileQueries nsig evalFuel depth x' ctx₁
    | .neq x y => compileQueries nsig evalFuel depth (eliminateNotEqual x y) ctx
    | .vecNeq xs ys =>
        match inferVecDim ctx xs <|> inferVecDim ctx ys with
        | some n => compileQueries nsig evalFuel depth (eliminateVectorNotEqual n xs ys) ctx
        | none => none
    | .existsV b env body =>
        match b.ty with
        | .real =>
            let (v, ctx₁) := ctx.addRealVar
            match evalExpr evalFuel (env ++ [.var v []]) body with
            | some norm =>
                match compileQueries nsig evalFuel depth norm ctx₁ with
                | some (ctx₂, qs) => some (ctx₂, solveRealVariable qs v)
                | none => none
            | none => none
        | .vec .real n =>
            let (v, ctx₁) := ctx.addVectorVar n
            match evalExpr evalFuel (env ++ [.var v []]) body with
            | some norm =>
                match compileQueries nsig evalFuel depth norm ctx₁ with
                | some (ctx₂, qs) => some (ctx₂, solveVectorVariable qs v (ctxElemAt ctx₂ n))
                | none => none
            | none => none
        | .bool => do
            let nF ← evalExpr evalFuel (env ++ [.boolLit false]) body
            let (ctx₁, qF) ← compileQueries nsig evalFuel depth nF ctx
            let nT ← evalExpr evalFuel (env ++ [.boolLit true]) body
            let (ctx₂, qT) ← compileQueries nsig evalFuel depth nT ctx₁
            some (ctx₂, orTrivial (· ++ ·) qF qT)
        | .index n =>
            compileIndexList evalFuel (compileQueries nsig evalFuel depth) env body
              (List.finRange n) ctx
        | _ => none
    | .and x y => do
        let (ctx₁, qx) ← compileQueries nsig evalFuel depth x ctx
        let (ctx₂, qy) ← compileQueries nsig evalFuel depth y ctx₁
        some (ctx₂, andTrivial (cartesianProduct .conj) qx qy)
    | .or x y => do
        let (ctx₁, qx) ← compileQueries nsig evalFuel depth x ctx
        let (ctx₂, qy) ← compileQueries nsig evalFuel depth y ctx₁
        some (ctx₂, orTrivial (· ++ ·) qx qy)
    | _ =>
        tryUnblockBool evalFuel nsig expr
          (compileQueries nsig evalFuel depth) (fun _ => none) ctx

/-! ### Coherence Preservation for User-Variable Updates -/

/-- Updating a freshly introduced scalar user variable `v = ctx.boundVars.length` inside any
fresh extension `ctx₂` of `ctx₁ = (ctx.addRealVar).2` preserves `CtxCoherent`. -/
private theorem ctxCoherent_updateReal_fresh {nsig : NetworkSig} {nets : NetworkInterp nsig}
    {ctx ctx₂ : Ctx} (hinv : ctx.CompilerInv nsig)
    (hfresh₂ : FreshNetworkApps (ctx.addRealVar).2 ctx₂)
    {ρ₂ : EnvVal ctx₂.boundVars} (hcoh₂ : CtxCoherent nets ctx₂ ρ₂)
    (hv₂ : ctx₂.boundVars[(ctx.addRealVar).1]? = some .real) (x : ℝ) :
    CtxCoherent nets ctx₂ (ρ₂.updateReal (ctx.addRealVar).1 hv₂ x) := by
  set v := (ctx.addRealVar).1
  have hv_eq : v = ctx.boundVars.length := (ctx.addRealVar_boundVars).1
  have hlen₁ : (ctx.addRealVar).2.boundVars.length = v + 1 := by
    rw [(ctx.addRealVar_boundVars).2, List.length_append, List.length_singleton, hv_eq]
  refine ⟨?_, ?_⟩
  · intro p hp hvp i hep
    have hvp_ne : p.1 ≠ v := by
      intro heq; rw [heq, hv₂] at hvp; cases hvp
    have hep_ne : p.2[i] ≠ v := by
      rcases hfresh₂.2 p hp with hp₁ | ⟨_, hge⟩
      · have hp0 : p ∈ ctx.vectorVars := by simpa using hp₁
        have he0 := (hinv.wf.vectorVars_valid p hp0).2.1 p.2[i] (List.getElem_mem i.2)
        have hlt : p.2[i] < ctx.boundVars.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at he0; cases he0
        exact Nat.ne_of_lt (hv_eq.symm ▸ hlt)
      · have hge' := hge p.2[i] (List.getElem_mem i.2)
        rw [hlen₁] at hge'
        exact Nat.ne_of_gt (Nat.lt_of_succ_le hge')
    rw [EnvVal.get_updateReal_ne ρ₂ hv₂ hvp hvp_ne x,
      EnvVal.get_updateReal_ne ρ₂ hv₂ hep hep_ne x]
    exact hcoh₂.vec_elem_eq p hp hvp i hep
  · intro rec hrec hsig hi ho
    have hine : rec.inputVar ≠ v := by intro heq; rw [heq, hv₂] at hi; cases hi
    have hone : rec.outputVar ≠ v := by intro heq; rw [heq, hv₂] at ho; cases ho
    rw [EnvVal.get_updateReal_ne ρ₂ hv₂ hi hine x,
      EnvVal.get_updateReal_ne ρ₂ hv₂ ho hone x]
    exact hcoh₂.network_eq rec hrec hsig hi ho

private theorem get_eq_of_eq_idx_dim {Δ : TyCtx} (ρ : EnvVal Δ) {a b m₁ m₂ : ℕ}
    (hab : a = b) (hm : m₁ = m₂)
    (h₁ : Δ[a]? = some (.vec .real m₁)) (h₂ : Δ[b]? = some (.vec .real m₂)) (i : Fin m₁) :
    ρ.get h₁ i = ρ.get h₂ ⟨i.1, hm ▸ i.2⟩ := by
  subst hab; subst hm; rfl

private theorem get_eq_of_eq_idx_real {Δ : TyCtx} (ρ : EnvVal Δ) {a b : ℕ}
    (hab : a = b) (ha : Δ[a]? = some .real) (hb : Δ[b]? = some .real) :
    ρ.get ha = ρ.get hb := by
  subst hab; rfl

/-- Updating a freshly introduced vector user variable block `(v, v + 1, ..., v + n)` inside any
fresh extension `ctx₂` of `ctx₁ = (ctx.addVectorVar n).2` preserves `CtxCoherent`. -/
private theorem ctxCoherent_updateVecBlock_fresh {nsig : NetworkSig} {nets : NetworkInterp nsig}
    {ctx ctx₂ : Ctx} {n : ℕ} (hinv : ctx.CompilerInv nsig) (_hinv₂ : ctx₂.CompilerInv nsig)
    (hfresh₂ : FreshNetworkApps (ctx.addVectorVar n).2 ctx₂)
    {ρ₂ : EnvVal ctx₂.boundVars} (hcoh₂ : CtxCoherent nets ctx₂ ρ₂)
    (hv₂ : ctx₂.boundVars[(ctx.addVectorVar n).1]? = some (.vec .real n))
    (he₂ : ∀ i : Fin n, ctx₂.boundVars[(ctx.addVectorVar n).1 + 1 + i.1]? = some .real)
    (x : Fin n → ℝ) :
    CtxCoherent nets ctx₂ (ρ₂.updateVecBlock (ctx.addVectorVar n).1 n hv₂ he₂ x) := by
  set v := (ctx.addVectorVar n).1
  set ctx₁ := (ctx.addVectorVar n).2
  have hv_eq : v = ctx.boundVars.length := (ctx.addVectorVar_boundVars n).1
  have hlen₁ : ctx₁.boundVars.length = v + 1 + n := by
    rw [(ctx.addVectorVar_boundVars n).2, List.length_append, List.length_append,
      List.length_singleton, List.length_replicate, hv_eq, Nat.add_assoc]
  have hlt_old_vec : ∀ w m, ctx.boundVars[w]? = some (.vec .real m) → w < v := by
    intro w m hw
    by_contra hge
    have hge' : ctx.boundVars.length ≤ w := hv_eq ▸ Nat.le_of_not_lt hge
    rw [List.getElem?_eq_none hge'] at hw; cases hw
  have hlt_old_real : ∀ r, ctx.boundVars[r]? = some .real → r < v := by
    intro r hr
    by_contra hge
    have hge' : ctx.boundVars.length ≤ r := hv_eq ▸ Nat.le_of_not_lt hge
    rw [List.getElem?_eq_none hge'] at hr; cases hr
  refine ⟨?_, ?_⟩
  · intro p hp hvp i hep
    rcases hfresh₂.2 p hp with hp₁ | ⟨hw_ge, he_ge⟩
    · simp only [ctx₁, Ctx.addVectorVar_vectorVars, List.mem_cons] at hp₁
      rcases hp₁ with rfl | hp₀
      · dsimp only at hvp hep ⊢
        have hlen_es : ((List.range n).map (fun k => ctx.boundVars.length + 1 + k)).length = n := by
          simp
        have hi_lt : i.1 < n := by have h := i.2; simpa using h
        have hi_val : ((List.range n).map (fun k => ctx.boundVars.length + 1 + k))[i.1] =
            v + 1 + i.1 := by simp [hv_eq]
        rw [get_eq_of_eq_idx_dim _ hv_eq.symm hlen_es hvp hv₂ i,
          EnvVal.get_updateVecBlock_vec ρ₂ hv₂ he₂ x,
          get_eq_of_eq_idx_real _ hi_val hep (he₂ ⟨i.1, hi_lt⟩),
          EnvVal.get_updateVecBlock_elem ρ₂ hv₂ he₂ x ⟨i.1, hi_lt⟩]
      · obtain ⟨hw₀, he₀, _⟩ := hinv.wf.vectorVars_valid p hp₀
        have hw_out : p.1 < v ∨ v + 1 + n ≤ p.1 := Or.inl (hlt_old_vec p.1 p.2.length hw₀)
        have he_out : p.2[i] < v ∨ v + 1 + n ≤ p.2[i] :=
          Or.inl (hlt_old_real p.2[i] (he₀ p.2[i] (List.getElem_mem i.2)))
        rw [EnvVal.get_updateVecBlock_outside ρ₂ hv₂ he₂ x hvp hw_out,
          EnvVal.get_updateVecBlock_outside ρ₂ hv₂ he₂ x hep he_out]
        exact hcoh₂.vec_elem_eq p hp hvp i hep
    · have hw_out : p.1 < v ∨ v + 1 + n ≤ p.1 := Or.inr (hlen₁ ▸ hw_ge)
      have he_out : p.2[i] < v ∨ v + 1 + n ≤ p.2[i] :=
        Or.inr (hlen₁ ▸ he_ge p.2[i] (List.getElem_mem i.2))
      rw [EnvVal.get_updateVecBlock_outside ρ₂ hv₂ he₂ x hvp hw_out,
        EnvVal.get_updateVecBlock_outside ρ₂ hv₂ he₂ x hep he_out]
      exact hcoh₂.vec_elem_eq p hp hvp i hep
  · intro rec hrec hsig hi ho
    rcases hfresh₂.1 rec hrec with hrec₁ | ⟨hi_ge, ho_ge⟩
    · have hrec₀ : rec ∈ ctx.networkApps := by simpa [ctx₁] using hrec₁
      obtain ⟨_, hi₀, ho₀⟩ := hinv.wf.networkApps_valid rec hrec₀
      have hi_out : rec.inputVar < v ∨ v + 1 + n ≤ rec.inputVar :=
        Or.inl (hlt_old_vec rec.inputVar rec.inputDim hi₀)
      have ho_out : rec.outputVar < v ∨ v + 1 + n ≤ rec.outputVar :=
        Or.inl (hlt_old_vec rec.outputVar rec.outputDim ho₀)
      rw [EnvVal.get_updateVecBlock_outside ρ₂ hv₂ he₂ x hi hi_out,
        EnvVal.get_updateVecBlock_outside ρ₂ hv₂ he₂ x ho ho_out]
      exact hcoh₂.network_eq rec hrec hsig hi ho
    · have hi_out : rec.inputVar < v ∨ v + 1 + n ≤ rec.inputVar := Or.inr (hlen₁ ▸ hi_ge)
      have ho_out : rec.outputVar < v ∨ v + 1 + n ≤ rec.outputVar := Or.inr (hlen₁ ▸ ho_ge)
      rw [EnvVal.get_updateVecBlock_outside ρ₂ hv₂ he₂ x hi hi_out,
        EnvVal.get_updateVecBlock_outside ρ₂ hv₂ he₂ x ho ho_out]
      exact hcoh₂.network_eq rec hrec hsig hi ho

/-! ### Soundness of `compileQueries` -/

private def CtxExt.weakenEnv {nsig : NetworkSig} {ctx₁ ctx₂ : Ctx} (e : CtxExt ctx₁ ctx₂)
    {env : Env} {Γ : TyCtx} :
    EnvTyping nsig ctx₁.boundVars env Γ → EnvTyping nsig ctx₂.boundVars env Γ
  | .nil => .nil
  | .snoc henv hv => .snoc (e.weakenEnv henv) (e.weakenTyping hv)

private theorem CtxExt.denoteEnv_weaken {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {ctx₁ ctx₂ : Ctx} (e : CtxExt ctx₁ ctx₂) :
    {env : Env} → {Γ : TyCtx} →
    (henv : EnvTyping nsig ctx₁.boundVars env Γ) → (ρ₂ : EnvVal ctx₂.boundVars) →
    denoteEnv nets (e.weakenEnv henv) ρ₂ = denoteEnv nets henv (e.restrictVal ρ₂)
  | _, _, .nil, _ => by simp [CtxExt.weakenEnv, denoteEnv_nil]
  | _, _, .snoc henv hv, ρ₂ => by
    simp only [CtxExt.weakenEnv, denoteEnv_snoc, CtxExt.denoteEnv_weaken nets e henv ρ₂]
    rw [e.denoteValue_weaken nets hv ρ₂]

private theorem vec_solve_compat {nsig : NetworkSig} {nets : NetworkInterp nsig}
    {ctx₂ : Ctx} (hinv₂ : ctx₂.CompilerInv nsig) {v : VectorVar} {n : ℕ}
    (hv₂ : ctx₂.boundVars[v]? = some (.vec .real n))
    (qs : MaybeTrivial QuerySet) (ρ₂ : EnvVal ctx₂.boundVars) (hc₂ : CtxCoherent nets ctx₂ ρ₂)
    (hsc₂ : qs.InCtx ctx₂) :
    match (generalizing := false) qs with
    | .trivial _ => True
    | .nonTrivial qlist => ∀ q' ∈ qlist, ∀ cq ∈ findConstraintsVec v q',
        ∀ veq rem, cq = .equality (.inr veq) rem →
          veq.dim = n ∧
          (∀ w, veq.expr.references w → w ≠ v →
            ∀ i j : Fin n, ctxElemAt ctx₂ n w i ≠ ctxElemAt ctx₂ n v j) ∧
          (∀ w, veq.expr.references w → w ≠ v →
            ∀ i : Fin n, extractVecVal ρ₂ w n i = extractRealVal ρ₂ (ctxElemAt ctx₂ n w i)) := by
  cases qs with
  | trivial _ => trivial
  | nonTrivial qlist =>
    intro q' hq' cq hcq veq rem hce
    have hval := findConstraintsVec_valid v q' cq hcq
    have hcsc := findConstraintsVec_scoped v (hsc₂ q' hq') cq hcq
    rw [hce] at hval hcsc
    have hv_ref : veq.expr.references v :=
      (ConstrainedQuery.validVec_equality_inr_iff v veq rem).1 hval
    have hv_dim : ctx₂.boundVars[v]? = some (.vec .real veq.dim) := hcsc.1 v hv_ref
    rw [hv₂] at hv_dim
    have hdim : veq.dim = n := by cases Option.some.inj hv_dim; rfl
    refine ⟨hdim, fun w hw hne i j => ?_, fun w hw hne i => ?_⟩
    · have hw' : ctx₂.boundVars[w]? = some (.vec .real n) := hdim ▸ hcsc.1 w hw
      exact ctxElemAt_disjoint hinv₂ hv₂ hw' hne i j
    · have hw' : ctx₂.boundVars[w]? = some (.vec .real n) := hdim ▸ hcsc.1 w hw
      exact extractVecVal_eq_extractRealVal_ctxElemAt hinv₂ hc₂ hw' i

/-- Soundness of `compileIndexList` given an inductive hypothesis on `go`. -/
private theorem compileIndexList_sound {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {evalFuel n : ℕ} {go : Value → Ctx → Option (Ctx × MaybeTrivial QuerySet)}
    (hgo : ∀ (v : Value) (ctx ctx' : Ctx) (mq : MaybeTrivial QuerySet),
      ctx.CompilerInv nsig → (hv : TypingValue nsig ctx.boundVars v .bool) →
      go v ctx = some (ctx', mq) →
      ctx'.CompilerInv nsig ∧ FreshNetworkApps ctx ctx' ∧ mq.InCtx ctx' ∧
      ∃ (ext : CtxExt ctx ctx'),
        (∀ ρ, CtxCoherent nets ctx ρ → ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx' ρ') ∧
        (∀ ρ, CtxCoherent nets ctx ρ →
          (denoteValue nets hv ρ ↔
            ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx' ρ' ∧
              mq.eval (QuerySet.eval (extractRealVal ρ') (extractVecVal ρ')))))
    {Γ : TyCtx} {b : Binder} (hb : b.ty = .index n) {env : Env} {body : Expr}
    (hbody : TypingExpr nsig (Γ ++ [b.ty]) body .bool) :
    ∀ (is : List (Fin n)) (ctx ctx' : Ctx) (mq : MaybeTrivial QuerySet),
      ctx.CompilerInv nsig → (henv : EnvTyping nsig ctx.boundVars env Γ) →
      compileIndexList evalFuel go env body is ctx = some (ctx', mq) →
      ctx'.CompilerInv nsig ∧ FreshNetworkApps ctx ctx' ∧ mq.InCtx ctx' ∧
      ∃ (ext : CtxExt ctx ctx'),
        (∀ ρ, CtxCoherent nets ctx ρ → ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx' ρ') ∧
        (∀ ρ, CtxCoherent nets ctx ρ →
          ((∃ i ∈ is, denoteExpr nets hbody ((denoteEnv nets henv ρ).snoc (hb.symm ▸ i))) ↔
            ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx' ρ' ∧
              mq.eval (QuerySet.eval (extractRealVal ρ') (extractVecVal ρ'))))
  | [], ctx, ctx', mq, hinv, _, h => by
      simp only [compileIndexList, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨hinv, FreshNetworkApps.refl ctx, trivial, CtxExt.refl ctx,
        fun ρ hcoh => ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh⟩, fun _ _ => by simp⟩
  | i :: is, ctx, ctx', mq, hinv, henv, h => by
      simp only [compileIndexList, bind, Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨ni, hni, ⟨ctx₁, qi⟩, hqi, ⟨ctx₂, qrest⟩, hqrest, rfl, rfl⟩
      let hi_ty : TypingValue nsig ctx.boundVars (.indexLit i.1) b.ty :=
        hb ▸ TypingValue.indexLit i.2
      obtain ⟨hni_ty, hni_den⟩ := evalExpr_sound nets (henv.snoc hi_ty) hbody hni
      obtain ⟨hinv₁, hfr₁, hsc₁, ext₁, htot₁, heq₁⟩ := hgo ni ctx ctx₁ qi hinv hni_ty hqi
      obtain ⟨hinv₂, hfr₂, hsc₂, ext₂, htot₂, heq₂⟩ :=
        compileIndexList_sound nets hgo hb hbody is ctx₁ ctx₂ qrest hinv₁ (ext₁.weakenEnv henv)
          hqrest
      have hsc_or : (orTrivial (· ++ ·) qi qrest).InCtx ctx₂ :=
        orTrivial_append_inCtx (MaybeTrivial.inCtx_weaken ext₂ hsc₁) hsc₂
      refine ⟨hinv₂, hfr₁.trans hfr₂ ext₁.length_le, hsc_or, ext₁.trans ext₂, ?_, ?_⟩
      · intro ρ hcoh
        obtain ⟨ρ₁, hr₁, hc₁⟩ := htot₁ ρ hcoh
        obtain ⟨ρ₂, hr₂, hc₂⟩ := htot₂ ρ₁ hc₁
        exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂⟩
      · intro ρ hcoh
        have hden_i : denoteValue nets hni_ty ρ =
            denoteExpr nets hbody ((denoteEnv nets henv ρ).snoc (hb.symm ▸ i)) := by
          rw [hni_den ρ, denoteEnv_snoc]
          have hidx_val : denoteValue nets hi_ty ρ = hb.symm ▸ i := by
            have hgen : ∀ (τ : Ty) (hτ : τ = .index n),
                denoteValue nets (hτ ▸ TypingValue.indexLit i.2 :
                  TypingValue nsig ctx.boundVars (.indexLit i.1) τ) ρ = hτ.symm ▸ i := by
              intro τ hτ; subst hτ; simp
            exact hgen b.ty hb
          rw [hidx_val]
        have hden_env : ∀ ρ₁, ext₁.restrictVal ρ₁ = ρ →
            denoteEnv nets (ext₁.weakenEnv henv) ρ₁ = denoteEnv nets henv ρ := by
          intro ρ₁ hr₁
          rw [ext₁.denoteEnv_weaken nets henv ρ₁, hr₁]
        simp only [List.mem_cons, exists_eq_or_imp]
        constructor
        · rintro (hhead | htail)
          · obtain ⟨ρ₁, hr₁, hc₁, hsat₁⟩ := (heq₁ ρ hcoh).1 (Eq.mp hden_i.symm hhead)
            obtain ⟨ρ₂, hr₂, hc₂⟩ := htot₂ ρ₁ hc₁
            refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂, ?_⟩
            rw [orTrivial_eval_iff (querySet_eval_append _ _)]
            exact Or.inl ((MaybeTrivial.eval_restrict_of_inCtx ext₂ ρ₂ hsc₁).1 (hr₂.symm ▸ hsat₁))
          · obtain ⟨ρ₁, hr₁, hc₁⟩ := htot₁ ρ hcoh
            have htail₁ : ∃ j ∈ is,
                denoteExpr nets hbody
                  ((denoteEnv nets (ext₁.weakenEnv henv) ρ₁).snoc (hb.symm ▸ j)) := by
              simpa [hden_env ρ₁ hr₁] using htail
            obtain ⟨ρ₂, hr₂, hc₂, hsat₂⟩ := (heq₂ ρ₁ hc₁).1 htail₁
            refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂, ?_⟩
            rw [orTrivial_eval_iff (querySet_eval_append _ _)]
            exact Or.inr hsat₂
        · rintro ⟨ρ₂, hrest, hc₂, hor⟩
          rw [orTrivial_eval_iff (querySet_eval_append _ _)] at hor
          set ρ₁ := ext₂.restrictVal ρ₂
          have hr₁ : ext₁.restrictVal ρ₁ = ρ := by rw [← CtxExt.restrictVal_trans]; exact hrest
          have hc₁ : CtxCoherent nets ctx₁ ρ₁ := hc₂.restrict ext₂
          rcases hor with hsat₁ | hsat₂
          · have hsat₁' := (MaybeTrivial.eval_restrict_of_inCtx ext₂ ρ₂ hsc₁).2 hsat₁
            exact Or.inl (Eq.mp hden_i ((heq₁ ρ hcoh).2 ⟨ρ₁, hr₁, hc₁, hsat₁'⟩))
          · have htail₁ := (heq₂ ρ₁ hc₁).2 ⟨ρ₂, rfl, hc₂, hsat₂⟩
            exact Or.inr (by simpa [hden_env ρ₁ hr₁] using htail₁)

/-- **Soundness of `compileQueries`** (Sections 3.9–3.10, `main.tex:1079-1101, 1148-1155`):
whenever `compileQueries nsig evalFuel depth expr ctx = some (ctx', mq)` on a well-typed boolean
`Value` in a context satisfying `Ctx.CompilerInv`, the resulting context preserves
`Ctx.CompilerInv` and `FreshNetworkApps`, `mq` is well-scoped in `ctx'`, and `expr` is exactly
equisatisfiable with `mq` over total-coherent-extensible `CtxExt ctx ctx'`. -/
theorem compileQueries_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) (evalFuel : ℕ) :
    ∀ (depth : ℕ) (expr : Value) (ctx ctx' : Ctx) (mq : MaybeTrivial QuerySet),
      ctx.CompilerInv nsig →
      (he : TypingValue nsig ctx.boundVars expr .bool) →
      compileQueries nsig evalFuel depth expr ctx = some (ctx', mq) →
      ctx'.CompilerInv nsig ∧ FreshNetworkApps ctx ctx' ∧ mq.InCtx ctx' ∧
      ∃ (ext : CtxExt ctx ctx'),
        (∀ ρ, CtxCoherent nets ctx ρ → ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx' ρ') ∧
        (∀ ρ, CtxCoherent nets ctx ρ →
          (denoteValue nets he ρ ↔
            ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx' ρ' ∧
              mq.eval (QuerySet.eval (extractRealVal ρ') (extractVecVal ρ')))) := by
  intro depth
  induction depth with
  | zero => intro _ _ _ _ _ _ h; simp [compileQueries] at h
  | succ depth ih =>
    intro expr ctx ctx' mq hinv he hcomp
    -- Shared helper for `tryUnblockBool` fallback arms (assertions + catch-all).
    have htry :
        ∀ (fail : Ctx → Option (Ctx × MaybeTrivial QuerySet)),
          (∀ c' q', fail ctx = some (c', q') →
            c' = ctx ∧ q'.InCtx ctx ∧
            ∀ ρ, CtxCoherent nets ctx ρ →
              (q'.eval (QuerySet.eval (extractRealVal ρ) (extractVecVal ρ)) ↔
                denoteValue nets he ρ)) →
          tryUnblockBool evalFuel nsig expr (compileQueries nsig evalFuel depth) fail ctx =
            some (ctx', mq) →
          ctx'.CompilerInv nsig ∧ FreshNetworkApps ctx ctx' ∧ mq.InCtx ctx' ∧
          ∃ (ext : CtxExt ctx ctx'),
            (∀ ρ, CtxCoherent nets ctx ρ →
              ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx' ρ') ∧
            (∀ ρ, CtxCoherent nets ctx ρ →
              (denoteValue nets he ρ ↔
                ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx' ρ' ∧
                  mq.eval (QuerySet.eval (extractRealVal ρ') (extractVecVal ρ')))) := by
      intro fail hfail htb
      rw [tryUnblockBool_eq] at htb
      dsimp only at htb
      split_ifs at htb with hprog
      · obtain ⟨hinv₁, hfr₁, hl₁⟩ := unblock_compilerInv evalFuel nsig false expr ctx hinv
        obtain ⟨_, ext₁, hfinal, heq₁⟩ := tryUnblockBool_equisat nets evalFuel hinv.wf he
        obtain ⟨hinv₂, hfr₂, hsc₂, ext₂, htot₂, heq₂⟩ := ih _ _ ctx' mq hinv₁ hfinal htb
        have htot₁ : ∀ ρ, CtxCoherent nets ctx ρ →
            ∃ ρ₁, ext₁.restrictVal ρ₁ = ρ ∧ CtxCoherent nets _ ρ₁ := by
          intro ρ hcoh
          obtain ⟨_, ext₁', _, _, hex₁', _⟩ := unblock_sound nets evalFuel false expr ctx hinv.wf he
          obtain ⟨ρ₁, hrest₁, hcoh₁, _⟩ := hex₁' ρ hcoh
          have hext_eq : ext₁.restrictVal ρ₁ = ext₁'.restrictVal ρ₁ := by
            funext l hl
            have h1 : ctx.boundVars[l]? = some ctx.boundVars[l] := List.getElem?_eq_getElem hl
            have h2 : (unblock evalFuel nsig false expr ctx).1.boundVars[l]? =
                some ctx.boundVars[l] := by
              rw [ext₁.boundVars_eq]; exact list_getElem?_append_of_some h1
            have hA := EnvVal.get_eq_apply (ext₁.restrictVal ρ₁) hl
            have hB := EnvVal.get_eq_apply (ext₁'.restrictVal ρ₁) hl
            rw [← hA, ext₁.get_restrictVal ρ₁ h1 h2,
              ← ext₁'.get_restrictVal ρ₁ h1 h2, hB]
          exact ⟨ρ₁, hext_eq.trans hrest₁, hcoh₁⟩
        refine ⟨hinv₂, hfr₁.trans hfr₂ hl₁, hsc₂, ext₁.trans ext₂, ?_, ?_⟩
        · intro ρ hcoh
          obtain ⟨ρ₁, hr₁, hc₁⟩ := htot₁ ρ hcoh
          obtain ⟨ρ₂, hr₂, hc₂⟩ := htot₂ ρ₁ hc₁
          exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂⟩
        · intro ρ hcoh
          rw [heq₁ ρ hcoh]
          constructor
          · rintro ⟨ρ₁, hr₁, hc₁, hsat₁⟩
            obtain ⟨ρ₂, hr₂, hc₂, hsat₂⟩ := (heq₂ ρ₁ hc₁).1 hsat₁
            exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂, hsat₂⟩
          · rintro ⟨ρ₂, hrest, hc₂, hsat₂⟩
            set ρ₁ := ext₂.restrictVal ρ₂
            have hr₁ : ext₁.restrictVal ρ₁ = ρ := by rw [← CtxExt.restrictVal_trans]; exact hrest
            have hc₁ : CtxCoherent nets _ ρ₁ := hc₂.restrict ext₂
            exact ⟨ρ₁, hr₁, hc₁, (heq₂ ρ₁ hc₁).2 ⟨ρ₂, rfl, hc₂, hsat₂⟩⟩
      · obtain ⟨hctx, hsc, hiff⟩ := hfail ctx' mq htb
        subst hctx
        refine ⟨hinv, FreshNetworkApps.refl ctx', hsc, CtxExt.refl ctx',
          fun ρ hcoh => ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh⟩, fun ρ hcoh => ?_⟩
        constructor
        · intro h; exact ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh, (hiff ρ hcoh).2 h⟩
        · rintro ⟨ρ', hrest, _, hsat⟩
          rw [CtxExt.restrictVal_refl] at hrest; subst hrest; exact (hiff ρ' hcoh).1 hsat
    cases he with
    | boolLit b =>
      simp only [compileQueries, Option.some.injEq, Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨rfl, rfl⟩
      refine ⟨hinv, FreshNetworkApps.refl ctx, trivial, CtxExt.refl ctx,
        fun ρ hcoh => ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh⟩, fun ρ hcoh => ?_⟩
      simp only [denoteValue_boolLit, MaybeTrivial.eval_trivial]
      exact ⟨fun hb => ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh, hb⟩, fun ⟨_, _, _, hb⟩ => hb⟩
    | forallV _ _ => simp [compileQueries] at hcomp
    | order op hx hy =>
      dsimp only [compileQueries] at hcomp
      refine htry _ (fun c' q' hf => ?_) hcomp
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hf
      rcases hf with ⟨q₀, hq₀, rfl, rfl⟩
      obtain ⟨hsc, hiff⟩ := compileIneq_sound nets hx hy hq₀
      exact ⟨rfl, hsc, fun ρ _ => hiff ρ⟩
    | eq hx hy =>
      dsimp only [compileQueries] at hcomp
      refine htry _ (fun c' q' hf => ?_) hcomp
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hf
      rcases hf with ⟨q₀, hq₀, rfl, rfl⟩
      obtain ⟨hsc, hiff⟩ := compileEq_sound nets hx hy hq₀
      exact ⟨rfl, hsc, fun ρ _ => hiff ρ⟩
    | vecEq hxs hys =>
      dsimp only [compileQueries] at hcomp
      refine htry _ (fun c' q' hf => ?_) hcomp
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hf
      rcases hf with ⟨q₀, hq₀, rfl, rfl⟩
      obtain ⟨hsc, hiff⟩ := compileVecEq_sound nets hinv.wf hxs hys hq₀
      exact ⟨rfl, hsc, hiff⟩
    | ite hc hx hy =>
      dsimp only [compileQueries] at hcomp
      obtain ⟨hif, hif_iff⟩ := eliminateIf_sound nets hc hx hy
      obtain ⟨hinv', hfr', hsc', ext, htot, heq⟩ := ih _ ctx ctx' mq hinv hif hcomp
      exact ⟨hinv', hfr', hsc', ext, htot, fun ρ hcoh => (hif_iff ρ).symm.trans (heq ρ hcoh)⟩
    | not hx =>
      dsimp only [compileQueries] at hcomp
      obtain ⟨hinv₁, hfr₁, hl₁⟩ := eliminateNot_compilerInv evalFuel nsig depth _ ctx hinv
      obtain ⟨_, ext₁, hx', htot₁, heq₁⟩ := eliminateNot_sound nets evalFuel depth _ ctx hinv.wf hx
      obtain ⟨hinv₂, hfr₂, hsc₂, ext₂, htot₂, heq₂⟩ := ih _ _ ctx' mq hinv₁ hx' hcomp
      refine ⟨hinv₂, hfr₁.trans hfr₂ hl₁, hsc₂, ext₁.trans ext₂, ?_, ?_⟩
      · intro ρ hcoh
        obtain ⟨ρ₁, hr₁, hc₁⟩ := htot₁ ρ hcoh
        obtain ⟨ρ₂, hr₂, hc₂⟩ := htot₂ ρ₁ hc₁
        exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂⟩
      · intro ρ hcoh
        rw [denoteValue_not, heq₁ ρ hcoh]
        constructor
        · rintro ⟨ρ₁, hr₁, hc₁, hsat₁⟩
          obtain ⟨ρ₂, hr₂, hc₂, hsat₂⟩ := (heq₂ ρ₁ hc₁).1 hsat₁
          exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂, hsat₂⟩
        · rintro ⟨ρ₂, hrest, hc₂, hsat₂⟩
          set ρ₁ := ext₂.restrictVal ρ₂
          have hr₁ : ext₁.restrictVal ρ₁ = ρ := by rw [← CtxExt.restrictVal_trans]; exact hrest
          have hc₁ : CtxCoherent nets _ ρ₁ := hc₂.restrict ext₂
          exact ⟨ρ₁, hr₁, hc₁, (heq₂ ρ₁ hc₁).2 ⟨ρ₂, rfl, hc₂, hsat₂⟩⟩
    | neq hx hy =>
      dsimp only [compileQueries] at hcomp
      obtain ⟨hne, hne_iff⟩ := eliminateNotEqual_sound nets hx hy
      obtain ⟨hinv', hfr', hsc', ext, htot, heq⟩ := ih _ ctx ctx' mq hinv hne hcomp
      exact ⟨hinv', hfr', hsc', ext, htot, fun ρ hcoh => (hne_iff ρ).symm.trans (heq ρ hcoh)⟩
    | @vecNeq _ _ n hxs hys =>
      dsimp only [compileQueries] at hcomp
      cases hdim : (inferVecDim ctx _ <|> inferVecDim ctx _) with
      | none => rw [hdim] at hcomp; cases hcomp
      | some m =>
        rw [hdim] at hcomp; dsimp only at hcomp
        have hmn : m = n := by
          simp only [Option.orElse_eq_orElse] at hdim
          cases h1 : inferVecDim ctx _ with
          | some k =>
            rw [h1] at hdim
            simp only [Option.orElse_some, Option.some.injEq] at hdim
            subst hdim; exact inferVecDim_sound hinv.wf hxs h1
          | none =>
            rw [h1] at hdim
            simp only [Option.orElse_none] at hdim
            exact inferVecDim_sound hinv.wf hys hdim
        subst hmn
        obtain ⟨hvne, hvne_iff⟩ := eliminateVectorNotEqual_sound nets hxs hys
        obtain ⟨hinv', hfr', hsc', ext, htot, heq⟩ := ih _ ctx ctx' mq hinv hvne hcomp
        exact ⟨hinv', hfr', hsc', ext, htot, fun ρ hcoh => (hvne_iff ρ).symm.trans (heq ρ hcoh)⟩
    | and hx hy =>
      simp only [compileQueries, bind, Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨⟨ctx₁, qx⟩, hqx, ⟨ctx₂, qy⟩, hqy, rfl, rfl⟩
      obtain ⟨hinv₁, hfr₁, hsc₁, ext₁, htot₁, heq₁⟩ := ih _ ctx ctx₁ qx hinv hx hqx
      obtain ⟨hinv₂, hfr₂, hsc₂, ext₂, htot₂, heq₂⟩ :=
        ih _ ctx₁ ctx₂ qy hinv₁ (ext₁.weakenTyping hy) hqy
      refine ⟨hinv₂, hfr₁.trans hfr₂ ext₁.length_le,
        andTrivial_cart_inCtx (MaybeTrivial.inCtx_weaken ext₂ hsc₁) hsc₂, ext₁.trans ext₂, ?_, ?_⟩
      · intro ρ hcoh
        obtain ⟨ρ₁, hr₁, hc₁⟩ := htot₁ ρ hcoh
        obtain ⟨ρ₂, hr₂, hc₂⟩ := htot₂ ρ₁ hc₁
        exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂⟩
      · intro ρ hcoh
        rw [denoteValue_and]
        constructor
        · rintro ⟨hxd, hyd⟩
          obtain ⟨ρ₁, hr₁, hc₁, hsat₁⟩ := (heq₁ ρ hcoh).1 hxd
          have hyd₁ : denoteValue nets (ext₁.weakenTyping hy) ρ₁ := by
            rw [ext₁.denoteValue_weaken nets hy ρ₁, hr₁]; exact hyd
          obtain ⟨ρ₂, hr₂, hc₂, hsat₂⟩ := (heq₂ ρ₁ hc₁).1 hyd₁
          refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂, ?_⟩
          rw [andTrivial_eval_iff (cartesianProduct_conj_eval_iff _ _)]
          exact ⟨(MaybeTrivial.eval_restrict_of_inCtx ext₂ ρ₂ hsc₁).1 (hr₂.symm ▸ hsat₁), hsat₂⟩
        · rintro ⟨ρ₂, hrest, hc₂, hand⟩
          rw [andTrivial_eval_iff (cartesianProduct_conj_eval_iff _ _)] at hand
          set ρ₁ := ext₂.restrictVal ρ₂
          have hr₁ : ext₁.restrictVal ρ₁ = ρ := by rw [← CtxExt.restrictVal_trans]; exact hrest
          have hc₁ : CtxCoherent nets ctx₁ ρ₁ := hc₂.restrict ext₂
          have hxd := (heq₁ ρ hcoh).2 ⟨ρ₁, hr₁, hc₁,
            (MaybeTrivial.eval_restrict_of_inCtx ext₂ ρ₂ hsc₁).2 hand.1⟩
          have hyd₁ := (heq₂ ρ₁ hc₁).2 ⟨ρ₂, rfl, hc₂, hand.2⟩
          rw [ext₁.denoteValue_weaken nets hy ρ₁, hr₁] at hyd₁
          exact ⟨hxd, hyd₁⟩
    | or hx hy =>
      simp only [compileQueries, bind, Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨⟨ctx₁, qx⟩, hqx, ⟨ctx₂, qy⟩, hqy, rfl, rfl⟩
      obtain ⟨hinv₁, hfr₁, hsc₁, ext₁, htot₁, heq₁⟩ := ih _ ctx ctx₁ qx hinv hx hqx
      obtain ⟨hinv₂, hfr₂, hsc₂, ext₂, htot₂, heq₂⟩ :=
        ih _ ctx₁ ctx₂ qy hinv₁ (ext₁.weakenTyping hy) hqy
      refine ⟨hinv₂, hfr₁.trans hfr₂ ext₁.length_le,
        orTrivial_append_inCtx (MaybeTrivial.inCtx_weaken ext₂ hsc₁) hsc₂, ext₁.trans ext₂, ?_, ?_⟩
      · intro ρ hcoh
        obtain ⟨ρ₁, hr₁, hc₁⟩ := htot₁ ρ hcoh
        obtain ⟨ρ₂, hr₂, hc₂⟩ := htot₂ ρ₁ hc₁
        exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂⟩
      · intro ρ hcoh
        rw [denoteValue_or]
        constructor
        · rintro (hxd | hyd)
          · obtain ⟨ρ₁, hr₁, hc₁, hsat₁⟩ := (heq₁ ρ hcoh).1 hxd
            obtain ⟨ρ₂, hr₂, hc₂⟩ := htot₂ ρ₁ hc₁
            refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂, ?_⟩
            rw [orTrivial_eval_iff (querySet_eval_append _ _)]
            exact Or.inl ((MaybeTrivial.eval_restrict_of_inCtx ext₂ ρ₂ hsc₁).1 (hr₂.symm ▸ hsat₁))
          · obtain ⟨ρ₁, hr₁, hc₁⟩ := htot₁ ρ hcoh
            have hyd₁ : denoteValue nets (ext₁.weakenTyping hy) ρ₁ := by
              rw [ext₁.denoteValue_weaken nets hy ρ₁, hr₁]; exact hyd
            obtain ⟨ρ₂, hr₂, hc₂, hsat₂⟩ := (heq₂ ρ₁ hc₁).1 hyd₁
            refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂, ?_⟩
            rw [orTrivial_eval_iff (querySet_eval_append _ _)]
            exact Or.inr hsat₂
        · rintro ⟨ρ₂, hrest, hc₂, hor⟩
          rw [orTrivial_eval_iff (querySet_eval_append _ _)] at hor
          set ρ₁ := ext₂.restrictVal ρ₂
          have hr₁ : ext₁.restrictVal ρ₁ = ρ := by rw [← CtxExt.restrictVal_trans]; exact hrest
          have hc₁ : CtxCoherent nets ctx₁ ρ₁ := hc₂.restrict ext₂
          rcases hor with hsat₁ | hsat₂
          · exact Or.inl ((heq₁ ρ hcoh).2 ⟨ρ₁, hr₁, hc₁,
              (MaybeTrivial.eval_restrict_of_inCtx ext₂ ρ₂ hsc₁).2 hsat₁⟩)
          · have hyd₁ := (heq₂ ρ₁ hc₁).2 ⟨ρ₂, rfl, hc₂, hsat₂⟩
            rw [ext₁.denoteValue_weaken nets hy ρ₁, hr₁] at hyd₁
            exact Or.inr hyd₁
    | @existsV _ b env body henv hbody =>
      rcases b with ⟨bname, bty⟩
      dsimp only [compileQueries] at hcomp
      cases bty with
      | fn _ _ => cases hcomp
      | real =>
        dsimp only at hcomp
        set v := (ctx.addRealVar).1
        set ctx₁ := (ctx.addRealVar).2
        cases hev : evalExpr evalFuel (env ++ [.var v []]) body with
        | none => rw [hev] at hcomp; cases hcomp
        | some norm =>
          rw [hev] at hcomp; dsimp only at hcomp
          cases hcq : compileQueries nsig evalFuel depth norm ctx₁ with
          | none => rw [hcq] at hcomp; cases hcomp
          | some p =>
            rcases p with ⟨ctx₂, qs⟩
            rw [hcq] at hcomp; dsimp only at hcomp
            simp only [Option.some.injEq, Prod.mk.injEq] at hcomp
            rcases hcomp with ⟨rfl, rfl⟩
            have hinv₁ : ctx₁.CompilerInv nsig := ctx.addRealVar_compilerInv hinv
            let ext₁ : CtxExt ctx ctx₁ := CtxExt.addRealVar ctx
            have hv_eq : v = ctx.boundVars.length := (ctx.addRealVar_boundVars).1
            have hv₁ : ctx₁.boundVars[v]? = some .real := by
              rw [(ctx.addRealVar_boundVars).2, hv_eq,
                List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
            let henv₁ : EnvTyping nsig ctx₁.boundVars (env ++ [.var v []]) (_ ++ [.real]) :=
              (ext₁.weakenEnv henv).snoc (TypingValue.var hv₁ .nil)
            obtain ⟨hnorm, hnorm_den⟩ := evalExpr_sound nets henv₁ hbody hev
            obtain ⟨hinv₂, hfr₂, hsc₂, ext₂, htot₂, heq₂⟩ := ih norm ctx₁ ctx₂ qs hinv₁ hnorm hcq
            have hfr₁ : FreshNetworkApps ctx ctx₁ :=
              ⟨fun _ h => Or.inl (by simpa [ctx₁] using h),
                fun _ h => Or.inl (by simpa [ctx₁] using h)⟩
            have hsc_sol : (solveRealVariable qs v).InCtx ctx₂ := by
              have hsc := solveRealVariable_scoped v hsc₂
              cases hs : solveRealVariable qs v with
              | trivial _ => trivial
              | nonTrivial qs' => rw [hs] at hsc; exact hsc
            have hv₂ : ctx₂.boundVars[v]? = some .real := by
              rw [ext₂.boundVars_eq]; exact list_getElem?_append_of_some hv₁
            have hmk₁ : ∀ (ρ : EnvVal ctx.boundVars) (x : ℝ), CtxCoherent nets ctx ρ →
                ∃ ρ₁ : EnvVal ctx₁.boundVars,
                  ext₁.restrictVal ρ₁ = ρ ∧ CtxCoherent nets ctx₁ ρ₁ ∧ ρ₁.get hv₁ = x := by
              intro ρ x hcoh
              obtain ⟨hc₁, hr₁, hg₁⟩ := CtxCoherent.addRealVar (nets := nets) hinv.wf hcoh x
              exact ⟨(ctx.addRealVar_boundVars).2.symm ▸ (ρ.snoc x), hr₁, hc₁, hg₁ hv₁⟩
            refine ⟨hinv₂, hfr₁.trans hfr₂ ext₁.length_le, hsc_sol, ext₁.trans ext₂, ?_, ?_⟩
            · intro ρ hcoh
              obtain ⟨ρ₁, hr₁, hc₁, _⟩ := hmk₁ ρ 0 hcoh
              obtain ⟨ρ₂, hr₂, hc₂⟩ := htot₂ ρ₁ hc₁
              exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂⟩
            · intro ρ hcoh
              rw [denoteValue_existsV]
              constructor
              · rintro ⟨x, hx⟩
                obtain ⟨ρ₁, hr₁, hc₁, hg₁⟩ := hmk₁ ρ x hcoh
                have hnorm_sat : denoteValue nets hnorm ρ₁ := by
                  rw [hnorm_den ρ₁]
                  dsimp only [henv₁]
                  rw [denoteEnv_snoc, ext₁.denoteEnv_weaken nets henv ρ₁, hr₁,
                    denoteValue_var_nil, hg₁]
                  exact hx
                obtain ⟨ρ₂, hr₂, hc₂, hsat₂⟩ := (heq₂ ρ₁ hc₁).1 hnorm_sat
                refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂, ?_⟩
                rw [← solveRealVariable_equisat qs v (extractRealVal ρ₂) (extractVecVal ρ₂)]
                have hget₂ : extractRealVal ρ₂ v = x := by
                  rw [extractRealVal_get ρ₂ hv₂, ← ext₂.get_restrictVal ρ₂ hv₁ hv₂, hr₂, hg₁]
                have hupd : Function.update (extractRealVal ρ₂) v x = extractRealVal ρ₂ := by
                  rw [← hget₂]; exact Function.update_eq_self v (extractRealVal ρ₂)
                exact ⟨x, by rwa [hupd]⟩
              · rintro ⟨ρ₂, hrest, hc₂, hsol⟩
                rw [← solveRealVariable_equisat qs v (extractRealVal ρ₂) (extractVecVal ρ₂)] at hsol
                rcases hsol with ⟨xR, hqs_x⟩
                let ρ₂' : EnvVal ctx₂.boundVars := ρ₂.updateReal v hv₂ xR
                have hc₂' : CtxCoherent nets ctx₂ ρ₂' :=
                  ctxCoherent_updateReal_fresh hinv hfr₂ hc₂ hv₂ xR
                set ρ₁' := ext₂.restrictVal ρ₂'
                have hc₁' : CtxCoherent nets ctx₁ ρ₁' := hc₂'.restrict ext₂
                have hr₁' : ext₁.restrictVal ρ₁' = ρ := by
                  rw [← CtxExt.restrictVal_trans]
                  funext l hl
                  have hl_ne : l ≠ v := Nat.ne_of_lt (hv_eq.symm ▸ hl)
                  have hl0 : ctx.boundVars[l]? = some ctx.boundVars[l] :=
                    List.getElem?_eq_getElem hl
                  have hl2 : ctx₂.boundVars[l]? = some ctx.boundVars[l] := by
                    rw [(ext₁.trans ext₂).boundVars_eq]; exact list_getElem?_append_of_some hl0
                  have hA := EnvVal.get_eq_apply ((ext₁.trans ext₂).restrictVal ρ₂') hl
                  have hB := EnvVal.get_eq_apply ((ext₁.trans ext₂).restrictVal ρ₂) hl
                  rw [← hA, (ext₁.trans ext₂).get_restrictVal ρ₂' hl0 hl2,
                    EnvVal.get_updateReal_ne ρ₂ hv₂ hl2 hl_ne xR,
                    ← (ext₁.trans ext₂).get_restrictVal ρ₂ hl0 hl2, hB, hrest]
                have hsat' : qs.eval (QuerySet.eval (extractRealVal ρ₂') (extractVecVal ρ₂')) := by
                  rwa [extractRealVal_updateReal, extractVecVal_updateReal]
                have hnorm_sat := (heq₂ ρ₁' hc₁').2 ⟨ρ₂', rfl, hc₂', hsat'⟩
                rw [hnorm_den ρ₁'] at hnorm_sat
                dsimp only [henv₁] at hnorm_sat
                rw [denoteEnv_snoc, ext₁.denoteEnv_weaken nets henv ρ₁', hr₁',
                  denoteValue_var_nil] at hnorm_sat
                have hg₁' : ρ₁'.get hv₁ = xR := by
                  rw [ext₂.get_restrictVal ρ₂' hv₁ hv₂, EnvVal.get_updateReal_self]
                rw [hg₁'] at hnorm_sat
                exact ⟨xR, hnorm_sat⟩
      | vec τ₀ n =>
        cases τ₀ with
        | bool | index _ | vec _ _ | fn _ _ => cases hcomp
        | real =>
          dsimp only at hcomp
          set v := (ctx.addVectorVar n).1
          set ctx₁ := (ctx.addVectorVar n).2
          cases hev : evalExpr evalFuel (env ++ [.var v []]) body with
          | none => rw [hev] at hcomp; cases hcomp
          | some norm =>
            rw [hev] at hcomp; dsimp only at hcomp
            cases hcq : compileQueries nsig evalFuel depth norm ctx₁ with
            | none => rw [hcq] at hcomp; cases hcomp
            | some p =>
              rcases p with ⟨ctx₂, qs⟩
              rw [hcq] at hcomp; dsimp only at hcomp
              simp only [Option.some.injEq, Prod.mk.injEq] at hcomp
              rcases hcomp with ⟨rfl, rfl⟩
              have hinv₁ : ctx₁.CompilerInv nsig := ctx.addVectorVar_compilerInv n hinv
              let ext₁ : CtxExt ctx ctx₁ := CtxExt.addVectorVar ctx n
              have hv_eq : v = ctx.boundVars.length := (ctx.addVectorVar_boundVars n).1
              have hv₁ : ctx₁.boundVars[v]? = some (.vec .real n) := by
                rw [(ctx.addVectorVar_boundVars n).2, hv_eq,
                  List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
              have he₁ : ∀ i : Fin n, ctx₁.boundVars[v + 1 + i.1]? = some .real := by
                intro i
                rw [(ctx.addVectorVar_boundVars n).2, hv_eq,
                  List.getElem?_append_right (by omega)]
                have hsub : ctx.boundVars.length + 1 + i.1 - ctx.boundVars.length = i.1 + 1 := by
                  omega
                rw [hsub, List.cons_append, List.nil_append, List.getElem?_cons_succ]
                simp [i.2]
              let henv₁ :
                  EnvTyping nsig ctx₁.boundVars (env ++ [.var v []]) (_ ++ [.vec .real n]) :=
                (ext₁.weakenEnv henv).snoc (TypingValue.var hv₁ .nil)
              obtain ⟨hnorm, hnorm_den⟩ := evalExpr_sound nets henv₁ hbody hev
              obtain ⟨hinv₂, hfr₂, hsc₂, ext₂, htot₂, heq₂⟩ := ih norm ctx₁ ctx₂ qs hinv₁ hnorm hcq
              have hfr₁ : FreshNetworkApps ctx ctx₁ := by
                refine ⟨fun _ h => Or.inl (by simpa [ctx₁] using h), fun p hp => ?_⟩
                simp only [ctx₁, Ctx.addVectorVar_vectorVars, List.mem_cons] at hp
                rcases hp with rfl | hmem
                · refine Or.inr ⟨le_refl _, fun e he => ?_⟩
                  obtain ⟨k, _, rfl⟩ := List.mem_map.1 he; omega
                · exact Or.inl hmem
              have hsc_sol : (solveVectorVariable qs v (ctxElemAt ctx₂ n)).InCtx ctx₂ := by
                have hsc := solveVectorVariable_scoped (n := n) v (ctxElemAt ctx₂ n)
                  (fun w hw i => ctxElemAt_boundVars hinv₂ hw i) hsc₂
                cases hs : solveVectorVariable qs v (ctxElemAt ctx₂ n) with
                | trivial _ => trivial
                | nonTrivial qs' => rw [hs] at hsc; exact hsc
              have hv₂ : ctx₂.boundVars[v]? = some (.vec .real n) := by
                rw [ext₂.boundVars_eq]; exact list_getElem?_append_of_some hv₁
              have he₂ : ∀ i : Fin n, ctx₂.boundVars[v + 1 + i.1]? = some .real := fun i => by
                rw [ext₂.boundVars_eq]; exact list_getElem?_append_of_some (he₁ i)
              have hv_mem₂ : (v, (List.range n).map (fun k => v + 1 + k)) ∈ ctx₂.vectorVars := by
                apply ext₂.vectorVars_sub
                simp [ctx₁, hv_eq]
              have helems_len : ((List.range n).map (fun k => v + 1 + k)).length = n := by simp
              have helems_eq : ∀ i : Fin n, ctxElemAt ctx₂ n v i = v + 1 + i.1 := by
                intro i
                rw [ctxElemAt_eq hinv₂.wf hv_mem₂ helems_len i]
                simp
              have hinj : Function.Injective (ctxElemAt ctx₂ n v) :=
                ctxElemAt_injective hinv₂.wf hv_mem₂ helems_len
              have hmk₁ : ∀ (ρ : EnvVal ctx.boundVars) (x : Fin n → ℝ), CtxCoherent nets ctx ρ →
                  ∃ ρ₁ : EnvVal ctx₁.boundVars,
                    ext₁.restrictVal ρ₁ = ρ ∧ CtxCoherent nets ctx₁ ρ₁ ∧ ρ₁.get hv₁ = x := by
                intro ρ x hcoh
                obtain ⟨hc₁, hr₁, hg₁⟩ := CtxCoherent.addVectorVar (nets := nets) hinv.wf hcoh x
                exact ⟨(ctx.addVectorVar_boundVars n).2.symm ▸ (ρ.extend (envValOfVec x)),
                  hr₁, hc₁, hg₁ hv₁⟩
              refine ⟨hinv₂, hfr₁.trans hfr₂ ext₁.length_le, hsc_sol, ext₁.trans ext₂, ?_, ?_⟩
              · intro ρ hcoh
                obtain ⟨ρ₁, hr₁, hc₁, _⟩ := hmk₁ ρ (fun _ => 0) hcoh
                obtain ⟨ρ₂, hr₂, hc₂⟩ := htot₂ ρ₁ hc₁
                exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂⟩
              · intro ρ hcoh
                rw [denoteValue_existsV]
                constructor
                · rintro ⟨x, hx⟩
                  obtain ⟨ρ₁, hr₁, hc₁, hg₁⟩ := hmk₁ ρ x hcoh
                  have hnorm_sat : denoteValue nets hnorm ρ₁ := by
                    rw [hnorm_den ρ₁]
                    dsimp only [henv₁]
                    rw [denoteEnv_snoc, ext₁.denoteEnv_weaken nets henv ρ₁, hr₁,
                      denoteValue_var_nil, hg₁]
                    exact hx
                  obtain ⟨ρ₂, hr₂, hc₂, hsat₂⟩ := (heq₂ ρ₁ hc₁).1 hnorm_sat
                  refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂, ?_⟩
                  have hsol_iff := solveVectorVariable_equisat qs v (ctxElemAt ctx₂ n)
                    (extractRealVal ρ₂) (extractVecVal ρ₂) hinj
                    (vec_solve_compat hinv₂ hv₂ qs ρ₂ hc₂ hsc₂)
                  dsimp only at hsol_iff
                  rw [← hsol_iff]
                  refine ⟨x, ?_⟩
                  have hget_v : extractVecVal ρ₂ v n = x := by
                    rw [extractVecVal_get ρ₂ hv₂, ← ext₂.get_restrictVal ρ₂ hv₁ hv₂, hr₂, hg₁]
                  have hupd_v : Function.update (extractVecVal ρ₂) v
                      (fun m => if h : m = n then h ▸ x else extractVecVal ρ₂ v m) =
                      extractVecVal ρ₂ := by
                    funext w m
                    by_cases hwv : w = v
                    · subst hwv; simp only [Function.update_self]
                      split_ifs with hm
                      · subst hm; exact hget_v.symm
                      · rfl
                    · rw [Function.update_of_ne hwv]
                  have hupd_r : updateVecElems (extractRealVal ρ₂) (ctxElemAt ctx₂ n v) x
                      (List.finRange n) = extractRealVal ρ₂ := by
                    funext r
                    by_cases hr : ∃ i ∈ List.finRange n, r = ctxElemAt ctx₂ n v i
                    · rcases hr with ⟨i, hi, rfl⟩
                      rw [updateVecElems_apply_of_mem hinj x hi,
                        ← extractVecVal_eq_extractRealVal_ctxElemAt hinv₂ hc₂ hv₂ i, hget_v]
                    · push Not at hr
                      exact updateVecElems_apply_of_not_mem x hr
                  rwa [hupd_v, hupd_r]
                · rintro ⟨ρ₂, hrest, hc₂, hsol⟩
                  have hsol_iff := solveVectorVariable_equisat qs v (ctxElemAt ctx₂ n)
                    (extractRealVal ρ₂) (extractVecVal ρ₂) hinj
                    (vec_solve_compat hinv₂ hv₂ qs ρ₂ hc₂ hsc₂)
                  dsimp only at hsol_iff
                  rw [← hsol_iff] at hsol
                  rcases hsol with ⟨xV, hqs_x⟩
                  let ρ₂' : EnvVal ctx₂.boundVars := ρ₂.updateVecBlock v n hv₂ he₂ xV
                  have hc₂' : CtxCoherent nets ctx₂ ρ₂' :=
                    ctxCoherent_updateVecBlock_fresh hinv hinv₂ hfr₂ hc₂ hv₂ he₂ xV
                  set ρ₁' := ext₂.restrictVal ρ₂'
                  have hc₁' : CtxCoherent nets ctx₁ ρ₁' := hc₂'.restrict ext₂
                  have hr₁' : ext₁.restrictVal ρ₁' = ρ := by
                    rw [← CtxExt.restrictVal_trans]
                    funext l hl
                    have hl_out : l < v ∨ v + 1 + n ≤ l := Or.inl (hv_eq.symm ▸ hl)
                    have hl0 : ctx.boundVars[l]? = some ctx.boundVars[l] :=
                      List.getElem?_eq_getElem hl
                    have hl2 : ctx₂.boundVars[l]? = some ctx.boundVars[l] := by
                      rw [(ext₁.trans ext₂).boundVars_eq]; exact list_getElem?_append_of_some hl0
                    have hA := EnvVal.get_eq_apply ((ext₁.trans ext₂).restrictVal ρ₂') hl
                    have hB := EnvVal.get_eq_apply ((ext₁.trans ext₂).restrictVal ρ₂) hl
                    rw [← hA, (ext₁.trans ext₂).get_restrictVal ρ₂' hl0 hl2,
                      EnvVal.get_updateVecBlock_outside ρ₂ hv₂ he₂ xV hl2 hl_out,
                      ← (ext₁.trans ext₂).get_restrictVal ρ₂ hl0 hl2, hB, hrest]
                  have hsat' : qs.eval (QuerySet.eval (extractRealVal ρ₂') (extractVecVal ρ₂'))
                    := by
                    rwa [extractRealVal_updateVecBlock ρ₂ hv₂ he₂ (ctxElemAt ctx₂ n v) helems_eq xV,
                      extractVecVal_updateVecBlock ρ₂ hv₂ he₂ xV]
                  have hnorm_sat := (heq₂ ρ₁' hc₁').2 ⟨ρ₂', rfl, hc₂', hsat'⟩
                  rw [hnorm_den ρ₁'] at hnorm_sat
                  dsimp only [henv₁] at hnorm_sat
                  rw [denoteEnv_snoc, ext₁.denoteEnv_weaken nets henv ρ₁', hr₁',
                    denoteValue_var_nil] at hnorm_sat
                  have hg₁' : ρ₁'.get hv₁ = xV := by
                    rw [ext₂.get_restrictVal ρ₂' hv₁ hv₂, EnvVal.get_updateVecBlock_vec]
                  rw [hg₁'] at hnorm_sat
                  exact ⟨xV, hnorm_sat⟩
      | bool =>
        dsimp only at hcomp
        simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hcomp
        rcases hcomp with ⟨nF, hnF, ⟨ctx₁, qF⟩, hqF, nT, hnT, ⟨ctx₂, qT⟩, hqT, rfl, rfl⟩
        obtain ⟨hnF_ty, hnF_den⟩ :=
          evalExpr_sound nets (henv.snoc (TypingValue.boolLit false)) hbody hnF
        obtain ⟨hinv₁, hfr₁, hsc₁, ext₁, htot₁, heq₁⟩ := ih nF ctx ctx₁ qF hinv hnF_ty hqF
        obtain ⟨hnT_ty, hnT_den⟩ :=
          evalExpr_sound nets ((ext₁.weakenEnv henv).snoc (TypingValue.boolLit true)) hbody hnT
        obtain ⟨hinv₂, hfr₂, hsc₂, ext₂, htot₂, heq₂⟩ := ih nT ctx₁ ctx₂ qT hinv₁ hnT_ty hqT
        refine ⟨hinv₂, hfr₁.trans hfr₂ ext₁.length_le,
          orTrivial_append_inCtx (MaybeTrivial.inCtx_weaken ext₂ hsc₁) hsc₂,
          ext₁.trans ext₂, ?_, ?_⟩
        · intro ρ hcoh
          obtain ⟨ρ₁, hr₁, hc₁⟩ := htot₁ ρ hcoh
          obtain ⟨ρ₂, hr₂, hc₂⟩ := htot₂ ρ₁ hc₁
          exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂⟩
        · intro ρ hcoh
          rw [denoteValue_existsV]
          have hdenF : denoteValue nets hnF_ty ρ =
              denoteExpr nets hbody ((denoteEnv nets henv ρ).snoc False) := by
            rw [hnF_den ρ, denoteEnv_snoc, denoteValue_boolLit]
            simp
          have hdenT : ∀ ρ₁, ext₁.restrictVal ρ₁ = ρ →
              denoteValue nets hnT_ty ρ₁ =
                denoteExpr nets hbody ((denoteEnv nets henv ρ).snoc True) := by
            intro ρ₁ hr₁
            rw [hnT_den ρ₁, denoteEnv_snoc, ext₁.denoteEnv_weaken nets henv ρ₁, hr₁,
              denoteValue_boolLit]
            simp
          constructor
          · rintro ⟨x, hx⟩
            by_cases hxt : x
            · have hx_eq : x = True := propext ⟨fun _ => trivial, fun _ => hxt⟩
              obtain ⟨ρ₁, hr₁, hc₁⟩ := htot₁ ρ hcoh
              have hT_sat : denoteValue nets hnT_ty ρ₁ := by
                rw [hdenT ρ₁ hr₁, ← hx_eq]; exact hx
              obtain ⟨ρ₂, hr₂, hc₂, hsat₂⟩ := (heq₂ ρ₁ hc₁).1 hT_sat
              refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂, ?_⟩
              rw [orTrivial_eval_iff (querySet_eval_append _ _)]
              exact Or.inr hsat₂
            · have hx_eq : x = False := propext ⟨fun h => False.elim (hxt h), False.elim⟩
              have hF_sat : denoteValue nets hnF_ty ρ := by rw [hdenF, ← hx_eq]; exact hx
              obtain ⟨ρ₁, hr₁, hc₁, hsat₁⟩ := (heq₁ ρ hcoh).1 hF_sat
              obtain ⟨ρ₂, hr₂, hc₂⟩ := htot₂ ρ₁ hc₁
              refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂, ?_⟩
              rw [orTrivial_eval_iff (querySet_eval_append _ _)]
              exact Or.inl ((MaybeTrivial.eval_restrict_of_inCtx ext₂ ρ₂ hsc₁).1 (hr₂.symm ▸ hsat₁))
          · rintro ⟨ρ₂, hrest, hc₂, hor⟩
            rw [orTrivial_eval_iff (querySet_eval_append _ _)] at hor
            set ρ₁ := ext₂.restrictVal ρ₂
            have hr₁ : ext₁.restrictVal ρ₁ = ρ := by rw [← CtxExt.restrictVal_trans]; exact hrest
            have hc₁ : CtxCoherent nets ctx₁ ρ₁ := hc₂.restrict ext₂
            rcases hor with hsat₁ | hsat₂
            · have hF_sat := (heq₁ ρ hcoh).2 ⟨ρ₁, hr₁, hc₁,
                (MaybeTrivial.eval_restrict_of_inCtx ext₂ ρ₂ hsc₁).2 hsat₁⟩
              exact ⟨False, Eq.mp hdenF hF_sat⟩
            · have hT_sat := (heq₂ ρ₁ hc₁).2 ⟨ρ₂, rfl, hc₂, hsat₂⟩
              exact ⟨True, Eq.mp (hdenT ρ₁ hr₁) hT_sat⟩
      | index n =>
        dsimp only at hcomp
        obtain ⟨hinv', hfr', hsc', ext, htot, heq⟩ :=
          compileIndexList_sound nets (ih ·) (b := ⟨bname, .index n⟩) rfl hbody
            (List.finRange n) ctx ctx' mq hinv henv hcomp
        refine ⟨hinv', hfr', hsc', ext, htot, fun ρ hcoh => ?_⟩
        rw [denoteValue_existsV, ← heq ρ hcoh]
        constructor
        · rintro ⟨x, hx⟩
          exact ⟨x, List.mem_finRange x, hx⟩
        · rintro ⟨i, _, hi⟩
          exact ⟨i, hi⟩
    | var _ _ =>
      dsimp only [compileQueries] at hcomp
      exact htry (fun _ => none) (fun _ _ hf => by cases hf) hcomp
    | «at» _ _ =>
      dsimp only [compileQueries] at hcomp
      exact htry (fun _ => none) (fun _ _ hf => by cases hf) hcomp
    | fold _ _ _ =>
      dsimp only [compileQueries] at hcomp
      exact htry (fun _ => none) (fun _ _ hf => by cases hf) hcomp

/-! ### Section 3.9: Top-Level `Property` Semantics, Negation, and `compileProperty` -/

/-- Recursive tree-level scoping helper for `Property.Scoped`. -/
@[expose] def Property.treeScoped (ctx : Ctx) : Tree (Bool × QuerySet) → Prop
  | .atom (_, qs) => QuerySet.InCtx ctx qs
  | .conj l r => Property.treeScoped ctx l ∧ Property.treeScoped ctx r
  | .disj l r => Property.treeScoped ctx l ∧ Property.treeScoped ctx r

/-- Predicate asserting that every query set leaf inside a `Property` is scoped in `ctx`. -/
@[expose] def Property.Scoped (ctx : Ctx) : Property → Prop
  | .trivial _ => True
  | .nonTrivial t => Property.treeScoped ctx t

/-- Semantics of a compiled top-level `Property` under network interpretation `nets` and context
`ctx` (Section 3.8–3.9, `main.tex:1023, 1038-1066`): each leaf `(negated, qs)` evaluates to the
existential satisfiability of `qs` over `CtxCoherent nets ctx`, negated when `negated = true`. -/
@[expose] def Property.eval {nsig : NetworkSig} (nets : NetworkInterp nsig) (ctx : Ctx)
    (prop : Property) : Prop :=
  MaybeTrivial.eval (fun tree =>
    tree.eval fun p =>
      let sat := ∃ (ρ : EnvVal ctx.boundVars),
        CtxCoherent nets ctx ρ ∧
        QuerySet.eval (extractRealVal ρ) (extractVecVal ρ) p.2
      if p.1 then ¬ sat else sat) prop

/-- Recursive De Morgan tree negation helper for `Property.neg`. -/
@[expose] def Property.negTree : Tree (Bool × QuerySet) → Tree (Bool × QuerySet)
  | .atom (neg, qs) => .atom (!neg, qs)
  | .conj l r => .disj (Property.negTree l) (Property.negTree r)
  | .disj l r => .conj (Property.negTree l) (Property.negTree r)

/-- De Morgan negation of a compiled `Property` (flipping trivial booleans, swapping `conj`/`disj`,
and toggling leaf negation flags). -/
@[expose] def Property.neg : Property → Property
  | .trivial b => .trivial (!b)
  | .nonTrivial t => .nonTrivial (Property.negTree t)

/-- `Property.Scoped` is preserved by `CtxExt` weakening. -/
theorem Property.scoped_weaken {ctx₁ ctx₂ : Ctx} (ext : CtxExt ctx₁ ctx₂) {p : Property}
    (hp : Property.Scoped ctx₁ p) : Property.Scoped ctx₂ p := by
  cases p with
  | trivial _ => trivial
  | nonTrivial t =>
    induction t with
    | atom a => exact QuerySet.inCtx_weaken ext hp
    | conj l r ihl ihr => exact ⟨ihl hp.1, ihr hp.2⟩
    | disj l r ihl ihr => exact ⟨ihl hp.1, ihr hp.2⟩

/-- `Property.neg` preserves `Property.Scoped`. -/
theorem Property.scoped_neg {ctx : Ctx} {p : Property} (hp : Property.Scoped ctx p) :
    Property.Scoped ctx (Property.neg p) := by
  cases p with
  | trivial _ => trivial
  | nonTrivial t =>
    induction t with
    | atom a => exact hp
    | conj l r ihl ihr => exact ⟨ihl hp.1, ihr hp.2⟩
    | disj l r ihl ihr => exact ⟨ihl hp.1, ihr hp.2⟩

/-- Extension invariance of `Property.eval` along any total-coherent-extensible `CtxExt`. -/
theorem Property.eval_weaken {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {ctx₁ ctx₂ : Ctx} (ext : CtxExt ctx₁ ctx₂)
    (htot : ∀ ρ₁, CtxCoherent nets ctx₁ ρ₁ →
      ∃ ρ₂, ext.restrictVal ρ₂ = ρ₁ ∧ CtxCoherent nets ctx₂ ρ₂)
    {p : Property} (hp : Property.Scoped ctx₁ p) :
    Property.eval nets ctx₁ p ↔ Property.eval nets ctx₂ p := by
  cases p with
  | trivial _ => simp [Property.eval]
  | nonTrivial t =>
    induction t with
    | atom a =>
      rcases a with ⟨neg, qs⟩
      have hsat :
          (∃ ρ₁, CtxCoherent nets ctx₁ ρ₁ ∧
            QuerySet.eval (extractRealVal ρ₁) (extractVecVal ρ₁) qs) ↔
          (∃ ρ₂, CtxCoherent nets ctx₂ ρ₂ ∧
            QuerySet.eval (extractRealVal ρ₂) (extractVecVal ρ₂) qs) := by
        constructor
        · rintro ⟨ρ₁, hc₁, hq₁⟩
          obtain ⟨ρ₂, hr₂, hc₂⟩ := htot ρ₁ hc₁
          refine ⟨ρ₂, hc₂, ?_⟩
          have heq := MaybeTrivial.eval_restrict_of_inCtx ext ρ₂
            (mq := .nonTrivial qs) hp
          simp only [MaybeTrivial.eval_nonTrivial] at heq
          exact heq.1 (by simpa [hr₂] using hq₁)
        · rintro ⟨ρ₂, hc₂, hq₂⟩
          have heq := MaybeTrivial.eval_restrict_of_inCtx ext ρ₂
            (mq := .nonTrivial qs) hp
          simp only [MaybeTrivial.eval_nonTrivial] at heq
          exact ⟨ext.restrictVal ρ₂, hc₂.restrict ext, heq.2 hq₂⟩
      cases neg
      · simpa [Property.eval] using hsat
      · simpa [Property.eval] using not_congr hsat
    | conj l r ihl ihr =>
      simp only [Property.eval, MaybeTrivial.eval_nonTrivial, Tree.eval_conj] at ihl ihr ⊢
      exact and_congr (ihl hp.1) (ihr hp.2)
    | disj l r ihl ihr =>
      simp only [Property.eval, MaybeTrivial.eval_nonTrivial, Tree.eval_disj] at ihl ihr ⊢
      exact or_congr (ihl hp.1) (ihr hp.2)

/-- Exact logical negation soundness of `Property.neg`. -/
theorem Property.eval_neg {nsig : NetworkSig} (nets : NetworkInterp nsig) (ctx : Ctx)
    (p : Property) :
    Property.eval nets ctx (Property.neg p) ↔ ¬ Property.eval nets ctx p := by
  cases p with
  | trivial b => cases b <;> simp [Property.neg, Property.eval]
  | nonTrivial t =>
    induction t with
    | atom a =>
      rcases a with ⟨neg, qs⟩
      cases neg <;> simp [Property.neg, Property.negTree, Property.eval]
    | conj l r ihl ihr =>
      simp only [Property.neg, Property.negTree, Property.eval, MaybeTrivial.eval_nonTrivial,
        Tree.eval_disj, Tree.eval_conj, not_and_or] at ihl ihr ⊢
      exact or_congr ihl ihr
    | disj l r ihl ihr =>
      simp only [Property.neg, Property.negTree, Property.eval, MaybeTrivial.eval_nonTrivial,
        Tree.eval_conj, Tree.eval_disj, not_or] at ihl ihr ⊢
      exact and_congr ihl ihr

/-- Wrap a compiled `MaybeTrivial QuerySet` into a `Property` with optional negation flag. -/
@[expose] def wrapQuerySet (negated : Bool) : MaybeTrivial QuerySet → Property
  | .trivial b => .trivial (if negated then !b else b)
  | .nonTrivial qs => .nonTrivial (.atom (negated, qs))

/-- Recursive top-level property compiler on WHNF boolean values typed in the empty context
(`go` inside `compileProperty`, Section 3.9, `main.tex:1041-1066`). -/
@[expose] noncomputable def compilePropertyVal (nsig : NetworkSig) (evalFuel : ℕ) :
    ℕ → Value → Ctx → Option (Ctx × Property)
  | 0, _, _ => none
  | depth + 1, expr, ctx =>
    match expr with
    | .boolLit b => some (ctx, .trivial b)
    | .and e₁ e₂ => do
        let (c₁, p₁) ← compilePropertyVal nsig evalFuel depth e₁ ctx
        let (c₂, p₂) ← compilePropertyVal nsig evalFuel depth e₂ c₁
        some (c₂, andTrivial .conj p₁ p₂)
    | .or e₁ e₂ => do
        let (c₁, p₁) ← compilePropertyVal nsig evalFuel depth e₁ ctx
        let (c₂, p₂) ← compilePropertyVal nsig evalFuel depth e₂ c₁
        some (c₂, orTrivial .disj p₁ p₂)
    | .ite c x y => compilePropertyVal nsig evalFuel depth (eliminateIf c x y) ctx
    | .not e =>
        (compilePropertyVal nsig evalFuel depth e ctx).map fun (c', p) => (c', Property.neg p)
    | .existsV b env body =>
        (compileQueries nsig evalFuel depth (.existsV b env body) ctx).map fun (c', mq) =>
          (c', wrapQuerySet false mq)
    | .forallV b env body =>
        (compileQueries nsig evalFuel depth (.existsV b env (.not body)) ctx).map fun (c', mq) =>
          (c', wrapQuerySet true mq)
    | _ =>
        let (c₀, unb, eqs) := unblock evalFuel nsig false expr Ctx.empty
        by
          classical
          exact if c₀ = Ctx.empty ∧ eqs.isEmpty ∧ expr ≠ unb then
            compilePropertyVal nsig evalFuel depth unb ctx
          else
            (compileQueries nsig evalFuel depth expr ctx).map fun (c', mq) =>
              (c', wrapQuerySet false mq)

/-- Top-level compiler entrypoint (`compileProperty`, Section 3.9, `main.tex:1038-1066`):
evaluates a closed boolean specification `expr` in the empty environment and compiles it into a
`Property` over embedding-space queries. -/
@[expose] noncomputable def compileProperty (nsig : NetworkSig) (evalFuel depth : ℕ)
    (expr : Expr) : Option (Ctx × Property) := do
  let v ← evalExpr evalFuel [] expr
  compilePropertyVal nsig evalFuel depth v Ctx.empty

private theorem andTrivial_prop_scoped {ctx : Ctx} {p₁ p₂ : Property}
    (h₁ : Property.Scoped ctx p₁) (h₂ : Property.Scoped ctx p₂) :
    Property.Scoped ctx (andTrivial .conj p₁ p₂) := by
  cases p₁ with
  | trivial b => cases b with
    | false => simp [Property.Scoped]
    | true => simpa using h₂
  | nonTrivial t₁ =>
    cases p₂ with
    | trivial b => cases b with
      | false => simp [Property.Scoped]
      | true => simpa using h₁
    | nonTrivial t₂ =>
      simp only [andTrivial_nonTrivial, Property.Scoped]
      exact ⟨h₁, h₂⟩

private theorem orTrivial_prop_scoped {ctx : Ctx} {p₁ p₂ : Property}
    (h₁ : Property.Scoped ctx p₁) (h₂ : Property.Scoped ctx p₂) :
    Property.Scoped ctx (orTrivial .disj p₁ p₂) := by
  cases p₁ with
  | trivial b =>
    cases b with
    | true => simp [Property.Scoped]
    | false => simpa using h₂
  | nonTrivial t₁ =>
    cases p₂ with
    | trivial b =>
      cases b with
      | true => simp [Property.Scoped]
      | false => simpa using h₁
    | nonTrivial t₂ =>
      simp only [orTrivial_nonTrivial, Property.Scoped]
      exact ⟨h₁, h₂⟩

private def ctxExt_from_empty (ctx : Ctx) : CtxExt Ctx.empty ctx :=
  { suffix := ctx.boundVars
    boundVars_eq := by simp
    vectorVars_sub := fun _ h => by simp at h
    networkApps_sub := fun _ h => by simp at h }

private theorem envVal_empty_eq {ρ : EnvVal Ctx.empty.boundVars} : ρ = EnvVal.empty := by
  funext l hl
  exact (Nat.not_lt_zero _ hl).elim

/-- Soundness of `compilePropertyVal` on closed boolean values (typed in `[]`) relative to any
ambient context `ctx` that has at least one `CtxCoherent` valuation. -/
theorem compilePropertyVal_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) (evalFuel : ℕ) :
    ∀ (depth : ℕ) (v : Value) (ctx ctx' : Ctx) (prop : Property),
      ctx.CompilerInv nsig →
      (∃ ρ₀, CtxCoherent nets ctx ρ₀) →
      (hv : TypingValue nsig [] v .bool) →
      compilePropertyVal nsig evalFuel depth v ctx = some (ctx', prop) →
      ctx'.CompilerInv nsig ∧ Property.Scoped ctx' prop ∧
      ∃ (ext : CtxExt ctx ctx'),
        (∀ ρ, CtxCoherent nets ctx ρ → ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx' ρ') ∧
        (Property.eval nets ctx' prop ↔ denoteValue nets hv EnvVal.empty) := by
  intro depth
  induction depth with
  | zero => intro _ _ _ _ _ _ _ h; simp [compilePropertyVal] at h
  | succ depth ih =>
    intro v ctx ctx' prop hinv ⟨ρ_init, hcoh_init⟩ hv hcomp
    have hwrap_q : ∀ (negated : Bool) (u : Value) (hu : TypingValue nsig [] u .bool)
        (c' : Ctx) (mq : MaybeTrivial QuerySet),
        compileQueries nsig evalFuel depth u ctx = some (c', mq) →
        c'.CompilerInv nsig ∧ Property.Scoped c' (wrapQuerySet negated mq) ∧
        ∃ (ext : CtxExt ctx c'),
          (∀ ρ, CtxCoherent nets ctx ρ → ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets c' ρ') ∧
          (Property.eval nets c' (wrapQuerySet negated mq) ↔
            if negated then ¬ denoteValue nets hu EnvVal.empty
            else denoteValue nets hu EnvVal.empty) := by
      intro negated u hu c' mq hcq
      let ext0 : CtxExt Ctx.empty ctx := ctxExt_from_empty ctx
      let hu_ctx : TypingValue nsig ctx.boundVars u .bool := ext0.weakenTyping hu
      obtain ⟨hinv', _, hsc', ext, htot, heq⟩ := compileQueries_sound nets evalFuel depth u
        ctx c' mq hinv hu_ctx hcq
      have hsc_p : Property.Scoped c' (wrapQuerySet negated mq) := by
        cases mq with
        | trivial _ => trivial
        | nonTrivial qs => exact hsc'
      have hsat_iff :
          (∃ ρ', CtxCoherent nets c' ρ' ∧
            mq.eval (QuerySet.eval (extractRealVal ρ') (extractVecVal ρ'))) ↔
          denoteValue nets hu EnvVal.empty := by
        have hden_eq : ∀ ρ : EnvVal ctx.boundVars,
            denoteValue nets hu_ctx ρ = denoteValue nets hu EnvVal.empty := fun ρ => by
          dsimp only [hu_ctx]
          rw [ext0.denoteValue_weaken nets hu ρ]
          exact congrArg _ envVal_empty_eq
        constructor
        · rintro ⟨ρ', hc', hsat⟩
          set ρ := ext.restrictVal ρ'
          have hc : CtxCoherent nets ctx ρ := hc'.restrict ext
          have h := (heq ρ hc).2 ⟨ρ', rfl, hc', hsat⟩
          rwa [hden_eq ρ] at h
        · intro hu_true
          have h := (heq ρ_init hcoh_init).1 (by rwa [hden_eq ρ_init])
          rcases h with ⟨ρ', _, hc', hsat⟩
          exact ⟨ρ', hc', hsat⟩
      refine ⟨hinv', hsc_p, ext, htot, ?_⟩
      cases mq with
      | trivial b =>
        obtain ⟨ρ', _, hc'⟩ := htot ρ_init hcoh_init
        have hb : (b = true) ↔ denoteValue nets hu EnvVal.empty := by
          rw [← hsat_iff]
          simp only [MaybeTrivial.eval_trivial]
          exact ⟨fun h => ⟨ρ', hc', h⟩, fun ⟨_, _, h⟩ => h⟩
        cases negated <;> cases b <;> simp [wrapQuerySet, Property.eval, ← hb]
      | nonTrivial qs =>
        simp only [MaybeTrivial.eval_nonTrivial] at hsat_iff
        cases negated
        · simpa [wrapQuerySet, Property.eval] using hsat_iff
        · simpa [wrapQuerySet, Property.eval] using not_congr hsat_iff
    have hfallback :
        (let (c₀, unb, eqs) := unblock evalFuel nsig false v Ctx.empty
          by
            classical
            exact if c₀ = Ctx.empty ∧ eqs.isEmpty ∧ v ≠ unb then
              compilePropertyVal nsig evalFuel depth unb ctx
            else
              (compileQueries nsig evalFuel depth v ctx).map fun (c', mq) =>
                (c', wrapQuerySet false mq)) = some (ctx', prop) →
        ctx'.CompilerInv nsig ∧ Property.Scoped ctx' prop ∧
        ∃ (ext : CtxExt ctx ctx'),
          (∀ ρ, CtxCoherent nets ctx ρ → ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx' ρ') ∧
          (Property.eval nets ctx' prop ↔ denoteValue nets hv EnvVal.empty) := by
      intro hf
      dsimp only at hf
      split_ifs at hf with hpure
      · obtain ⟨_, ext_u, hunb, heqs, hex_u, hag_u⟩ :=
          unblock_sound nets evalFuel false v Ctx.empty (Ctx.empty_wellFormed nsig) hv
        have hc0 : (unblock evalFuel nsig false v Ctx.empty).1 = Ctx.empty := hpure.1
        have hc0_bv : (unblock evalFuel nsig false v Ctx.empty).1.boundVars = [] := by
          rw [hc0]; rfl
        let hunb0 : TypingValue nsig [] (unblock evalFuel nsig false v Ctx.empty).2.1 .bool :=
          hc0_bv ▸ hunb
        obtain ⟨hinv', hsc', ext, htot, hiff⟩ :=
          ih _ ctx ctx' prop hinv ⟨ρ_init, hcoh_init⟩ hunb0 hf
        refine ⟨hinv', hsc', ext, htot, hiff.trans ?_⟩
        obtain ⟨ρ_u, hrest_u, hcoh_u, hsat_u⟩ := hex_u EnvVal.empty (CtxCoherent.empty nets)
        have hag := hag_u EnvVal.empty ρ_u hrest_u hcoh_u hsat_u
        have hρ_eq : (hc0_bv.symm ▸ EnvVal.empty) = ρ_u := by
          funext l hl
          rw [hc0_bv] at hl
          exact (Nat.not_lt_zero _ hl).elim
        have hsame : denoteValue nets hunb0 EnvVal.empty = denoteValue nets hunb ρ_u := by
          dsimp only [hunb0]
          rw [denoteValue_cast nets hc0_bv hunb EnvVal.empty, hρ_eq]
        rw [hsame, hag]
        rfl
      · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hf
        rcases hf with ⟨⟨c₁, mq⟩, hcq, rfl, rfl⟩
        simpa using hwrap_q false v hv c₁ mq hcq
    cases hv with
    | boolLit b =>
      simp only [compilePropertyVal, Option.some.injEq, Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨rfl, rfl⟩
      exact ⟨hinv, trivial, CtxExt.refl ctx, fun ρ hcoh => ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh⟩,
        by simp [Property.eval]⟩
    | and hx hy =>
      simp only [compilePropertyVal, bind, Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨⟨c₁, p₁⟩, hp₁, ⟨c₂, p₂⟩, hp₂, rfl, rfl⟩
      obtain ⟨hinv₁, hsc₁, ext₁, htot₁, hiff₁⟩ := ih _ ctx c₁ p₁ hinv ⟨ρ_init, hcoh_init⟩ hx hp₁
      obtain ⟨ρ₁, _, hc₁⟩ := htot₁ ρ_init hcoh_init
      obtain ⟨hinv₂, hsc₂, ext₂, htot₂, hiff₂⟩ := ih _ c₁ c₂ p₂ hinv₁ ⟨ρ₁, hc₁⟩ hy hp₂
      refine ⟨hinv₂, andTrivial_prop_scoped (Property.scoped_weaken ext₂ hsc₁) hsc₂,
        ext₁.trans ext₂, ?_, ?_⟩
      · intro ρ hcoh
        obtain ⟨ρ₁', hr₁, hc₁'⟩ := htot₁ ρ hcoh
        obtain ⟨ρ₂', hr₂, hc₂'⟩ := htot₂ ρ₁' hc₁'
        exact ⟨ρ₂', by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂'⟩
      · rw [Property.eval, andTrivial_eval_iff (fun _ _ => Tree.eval_conj _ _ _),
          denoteValue_and, ← hiff₁, ← hiff₂]
        change Property.eval nets c₂ p₁ ∧ Property.eval nets c₂ p₂ ↔
          Property.eval nets c₁ p₁ ∧ Property.eval nets c₂ p₂
        exact and_congr_left fun _ => (Property.eval_weaken nets ext₂ htot₂ hsc₁).symm
    | or hx hy =>
      simp only [compilePropertyVal, bind, Option.bind_eq_some_iff,
        Option.some.injEq, Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨⟨c₁, p₁⟩, hp₁, ⟨c₂, p₂⟩, hp₂, rfl, rfl⟩
      obtain ⟨hinv₁, hsc₁, ext₁, htot₁, hiff₁⟩ := ih _ ctx c₁ p₁ hinv ⟨ρ_init, hcoh_init⟩ hx hp₁
      obtain ⟨ρ₁, _, hc₁⟩ := htot₁ ρ_init hcoh_init
      obtain ⟨hinv₂, hsc₂, ext₂, htot₂, hiff₂⟩ := ih _ c₁ c₂ p₂ hinv₁ ⟨ρ₁, hc₁⟩ hy hp₂
      refine ⟨hinv₂, orTrivial_prop_scoped (Property.scoped_weaken ext₂ hsc₁) hsc₂,
        ext₁.trans ext₂, ?_, ?_⟩
      · intro ρ hcoh
        obtain ⟨ρ₁', hr₁, hc₁'⟩ := htot₁ ρ hcoh
        obtain ⟨ρ₂', hr₂, hc₂'⟩ := htot₂ ρ₁' hc₁'
        exact ⟨ρ₂', by rw [CtxExt.restrictVal_trans, hr₂, hr₁], hc₂'⟩
      · rw [Property.eval, orTrivial_eval_iff (fun _ _ => Tree.eval_disj _ _ _),
          denoteValue_or, ← hiff₁, ← hiff₂]
        change Property.eval nets c₂ p₁ ∨ Property.eval nets c₂ p₂ ↔
          Property.eval nets c₁ p₁ ∨ Property.eval nets c₂ p₂
        exact or_congr_left (Property.eval_weaken nets ext₂ htot₂ hsc₁).symm
    | ite hc hx hy =>
      dsimp only [compilePropertyVal] at hcomp
      obtain ⟨hif, hif_iff⟩ := eliminateIf_sound nets hc hx hy
      obtain ⟨hinv', hsc', ext, htot, hiff⟩ := ih _ ctx ctx' prop hinv ⟨ρ_init, hcoh_init⟩ hif hcomp
      exact ⟨hinv', hsc', ext, htot, hiff.trans (hif_iff EnvVal.empty)⟩
    | not hx =>
      simp only [compilePropertyVal, Option.map_eq_some_iff, Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨⟨c₁, p₁⟩, hp₁, rfl, rfl⟩
      obtain ⟨hinv', hsc', ext, htot, hiff⟩ := ih _ ctx c₁ p₁ hinv ⟨ρ_init, hcoh_init⟩ hx hp₁
      refine ⟨hinv', Property.scoped_neg hsc', ext, htot, ?_⟩
      rw [Property.eval_neg, hiff, denoteValue_not]
    | existsV henv hbody =>
      simp only [compilePropertyVal, Option.map_eq_some_iff, Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨⟨c₁, mq⟩, hcq, rfl, rfl⟩
      simpa using hwrap_q false _ (.existsV henv hbody) c₁ mq hcq
    | forallV henv hbody =>
      simp only [compilePropertyVal, Option.map_eq_some_iff, Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨⟨c₁, mq⟩, hcq, rfl, rfl⟩
      obtain ⟨hinv', hsc', ext, htot, hiff⟩ :=
        hwrap_q true _ (.existsV henv (.not hbody)) c₁ mq hcq
      refine ⟨hinv', hsc', ext, htot, ?_⟩
      simp only [↓reduceIte] at hiff
      rw [hiff, denoteValue_existsV, denoteValue_forallV]
      simp only [denoteExpr_not, not_exists, not_not]
    | eq _ _ => dsimp only [compilePropertyVal] at hcomp; exact hfallback hcomp
    | neq _ _ => dsimp only [compilePropertyVal] at hcomp; exact hfallback hcomp
    | order _ _ _ => dsimp only [compilePropertyVal] at hcomp; exact hfallback hcomp
    | vecEq _ _ => dsimp only [compilePropertyVal] at hcomp; exact hfallback hcomp
    | vecNeq _ _ => dsimp only [compilePropertyVal] at hcomp; exact hfallback hcomp
    | var hget _ => cases hget
    | «at» _ _ => dsimp only [compilePropertyVal] at hcomp; exact hfallback hcomp
    | fold _ _ _ => dsimp only [compilePropertyVal] at hcomp; exact hfallback hcomp

/-- **End-to-End Soundness of `compileProperty`** (Section 3.9, `main.tex:1038-1066`):
for every closed well-typed specification `e : Bool` and every neural network interpretation `nets`,
whenever `compileProperty nsig evalFuel depth e = some (ctx, prop)`, `ctx` satisfies
`Ctx.CompilerInv`, `prop` is scoped in `ctx`, and `Property.eval nets ctx prop` holds if and only
if `denoteExpr nets he EnvVal.empty` holds. -/
theorem compileProperty_sound {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {evalFuel depth : ℕ} {expr : Expr} {ctx : Ctx} {prop : Property}
    (he : TypingExpr nsig [] expr .bool)
    (hcomp : compileProperty nsig evalFuel depth expr = some (ctx, prop)) :
    ctx.CompilerInv nsig ∧ Property.Scoped ctx prop ∧
      (Property.eval nets ctx prop ↔ denoteExpr nets he EnvVal.empty) := by
  simp only [compileProperty, bind, Option.bind_eq_some_iff] at hcomp
  rcases hcomp with ⟨v, hv_ev, hv_comp⟩
  obtain ⟨hv_ty, hv_den⟩ := evalExpr_sound nets EnvTyping.nil he hv_ev
  obtain ⟨hinv, hsc, _, _, hiff⟩ :=
    compilePropertyVal_sound nets evalFuel depth v Ctx.empty ctx prop
    (Ctx.empty_compilerInv nsig) ⟨EnvVal.empty, CtxCoherent.empty nets⟩ hv_ty hv_comp
  refine ⟨hinv, hsc, hiff.trans ?_⟩
  rw [hv_den EnvVal.empty, denoteEnv_nil]

end Papers.arxiv_2402_01353
