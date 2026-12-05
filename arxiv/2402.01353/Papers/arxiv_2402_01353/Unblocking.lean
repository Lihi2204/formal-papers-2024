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

public import Papers.arxiv_2402_01353.Eval
import Mathlib.Tactic.Linarith

/-!
# Unblocking, Network Elimination, and Boolean Elimination (Sections 3.4–3.7, 3.10)

This module formalizes the unblocking and expression-level elimination algorithms of
`arXiv:2402.01353`:
- `liftIf` (Section 3.4, `main.tex:888-890`);
- `elimNetworkApplication` (Section 3.5, `main.tex:899-906`);
- `elimVectorVariable` (Section 3.6, `main.tex:931-940`);
- `unblock` and `tryUnblockBool` (Section 3.7, `main.tex:948-992`);
- `eliminateNotEqual`, `eliminateVectorNotEqual`, `eliminateIf` (Section 3.10,
  `main.tex:1117-1126`);
- Both `eliminateNotLiteral` (literal `main.tex:1130-1145` rule passing `tryUnblockBool`'s
  conjoined writer equalities directly into `eliminateNot`) and the repaired `eliminateNot`
  (conjoining writer equalities *outside* the negation), together with a formal counterexample
  (`eliminateNotLiteral_unsound_counterexample`) and full equisatisfiability proof
  (`eliminateNot_sound`) for the repair.

## Main definitions

* `liftIf`, `elimNetworkApplication`, `elimVectorVariable`.
* `unblock`, `tryUnblockBool`.
* `eliminateNotEqual`, `eliminateVectorNotEqual`, `eliminateIf`.
* `eliminateNotLiteral` (literal `main.tex:1144`), `eliminateNot` (repaired).

## Main results

* `liftIf_sound`, `elimNetworkApplication_sound`, `elimVectorVariable_sound`.
* `unblock_sound`, `tryUnblockBool_equisat`: exact equisatisfiability of unblocking.
* `eliminateNotEqual_sound`, `eliminateVectorNotEqual_sound`, `eliminateIf_sound`.
* `eliminateNotLiteral_unsound_counterexample`: concrete disproof of soundness for the literal
  `main.tex:1144` clause on a constant 1D neural network.
* `eliminateNot_sound`, `eliminateNot_counterexample_repaired`: exact equisatisfiability of the
  repaired `eliminateNot`.
-/

public section

namespace Papers.arxiv_2402_01353

/-! ### Section 3.4: Handling Blocking `If`s (`liftIf`, `main.tex:888-890`) -/

/-- Lift top-level `If` expressions out of a value before applying a state/writer continuation `k`
(`liftIf`, Section 3.4, `main.tex:888-890`). -/
@[expose] def liftIf (k : Value → Ctx → Ctx × Value × List Value) :
    Value → Ctx → Ctx × Value × List Value
  | .ite c x y, ctx =>
      let (ctx₁, x', eqs₁) := liftIf k x ctx
      let (ctx₂, y', eqs₂) := liftIf k y ctx₁
      (ctx₂, .ite c x' y', eqs₁ ++ eqs₂)
  | e, ctx => k e ctx

/-- **Soundness of `liftIf`** (Section 3.4, `main.tex:888-890`):
lifting arbitrary nested `If` expressions out of a state+writer continuation `k` preserves the
two-part `TransformSound` invariant (total network extensions allow both branches' fresh
embedding-space equalities to be satisfied simultaneously). -/
theorem liftIf_sound {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {τ₁ τ₂ : Ty} (F : τ₁.Denote → τ₂.Denote)
    (k : Value → Ctx → Ctx × Value × List Value)
    (hk : ∀ (ctx : Ctx) (e : Value), ctx.WellFormed nsig →
      (he : TypingValue nsig ctx.boundVars e τ₁) →
      TransformSound nets F ctx (k e ctx).1 he (k e ctx).2.1 (k e ctx).2.2) :
    ∀ (e : Value) (ctx : Ctx), ctx.WellFormed nsig →
      (he : TypingValue nsig ctx.boundVars e τ₁) →
      TransformSound nets F ctx (liftIf k e ctx).1 he (liftIf k e ctx).2.1 (liftIf k e ctx).2.2
  | .ite c x y, ctx, hwf, .ite hc hx hy => by
      dsimp only [liftIf]
      have ih₁ := liftIf_sound nets F k hk x ctx hwf hx
      obtain ⟨wf₁, ext₁, hx', heqs₁, hex₁, hag₁⟩ := ih₁
      let hy₁ : TypingValue nsig (liftIf k x ctx).1.boundVars y τ₁ := ext₁.weakenTyping hy
      have ih₂ := liftIf_sound nets F k hk y (liftIf k x ctx).1 wf₁ hy₁
      obtain ⟨wf₂, ext₂, hy', heqs₂, hex₂, hag₂⟩ := ih₂
      let ext := ext₁.trans ext₂
      refine ⟨wf₂, ext, .ite (ext.weakenTyping hc) (ext₂.weakenTyping hx') hy',
        (heqs₁.weaken ext₂).append heqs₂, ?_, ?_⟩
      · intro ρ₀ hcoh₀
        obtain ⟨ρ₁, hrest₁, hcoh₁, hsat₁⟩ := hex₁ ρ₀ hcoh₀
        obtain ⟨ρ₂, hrest₂, hcoh₂, hsat₂⟩ := hex₂ ρ₁ hcoh₁
        refine ⟨ρ₂, ?_, hcoh₂, ?_⟩
        · rw [CtxExt.restrictVal_trans, hrest₂, hrest₁]
        · rw [denoteBoolList_append, denoteBoolList_weaken, hrest₂]
          exact ⟨hsat₁, hsat₂⟩
      · intro ρ₀ ρ₂ hrest hcoh₂ hsat
        rw [denoteBoolList_append, denoteBoolList_weaken] at hsat
        set ρ₁ := ext₂.restrictVal ρ₂
        have hrest₁ : ext₁.restrictVal ρ₁ = ρ₀ := by
          rw [← CtxExt.restrictVal_trans]; exact hrest
        have hcoh₁ : CtxCoherent nets (liftIf k x ctx).1 ρ₁ := hcoh₂.restrict ext₂
        simp only [denoteValue_ite]
        rw [ext.denoteValue_weaken nets hc ρ₂, hrest,
          ext₂.denoteValue_weaken nets hx' ρ₂, hag₁ ρ₀ ρ₁ hrest₁ hcoh₁ hsat.1,
          hag₂ ρ₁ ρ₂ rfl hcoh₂ hsat.2, ext₁.denoteValue_weaken nets hy ρ₁, hrest₁]
        by_cases hcv : denoteValue nets hc ρ₀ <;> simp [hcv]
  | .lam _ _ _, ctx, hwf, he => hk ctx _ hwf he
  | .var _ _, ctx, hwf, he => hk ctx _ hwf he
  | .realLit _, ctx, hwf, he => hk ctx _ hwf he
  | .add _ _, ctx, hwf, he => hk ctx _ hwf he
  | .mul _ _, ctx, hwf, he => hk ctx _ hwf he
  | .boolLit _, ctx, hwf, he => hk ctx _ hwf he
  | .not _, ctx, hwf, he => hk ctx _ hwf he
  | .and _ _, ctx, hwf, he => hk ctx _ hwf he
  | .or _ _, ctx, hwf, he => hk ctx _ hwf he
  | .eq _ _, ctx, hwf, he => hk ctx _ hwf he
  | .neq _ _, ctx, hwf, he => hk ctx _ hwf he
  | .order _ _ _, ctx, hwf, he => hk ctx _ hwf he
  | .forallV _ _ _, ctx, hwf, he => hk ctx _ hwf he
  | .existsV _ _ _, ctx, hwf, he => hk ctx _ hwf he
  | .indexLit _, ctx, hwf, he => hk ctx _ hwf he
  | .vecLit _, ctx, hwf, he => hk ctx _ hwf he
  | .at _ _, ctx, hwf, he => hk ctx _ hwf he
  | .vecEq _ _, ctx, hwf, he => hk ctx _ hwf he
  | .vecNeq _ _, ctx, hwf, he => hk ctx _ hwf he
  | .vecAdd _ _, ctx, hwf, he => hk ctx _ hwf he
  | .map _ _, ctx, hwf, he => hk ctx _ hwf he
  | .fold _ _ _, ctx, hwf, he => hk ctx _ hwf he
  | .netApp _ _, ctx, hwf, he => hk ctx _ hwf he

/-! ### Section 3.5: Handling Blocking `NetworkApplication`s (`main.tex:899-906`) -/

/-- Eliminate a network application `nid arg` by allocating fresh input/output vector variables
`x : Vector Real m` and `y : Vector Real n`, recording `(nid, m, n, x, y)` in `ctx.networkApps`,
emitting the writer equality `arg == x`, and returning `y`
(`elimNetworkApplication`, Section 3.5, `main.tex:899-906`). -/
@[expose] def elimNetworkApplication (nsig : NetworkSig) (nid : NetworkId) (arg : Value)
    (ctx : Ctx) :
    Ctx × Value × List Value :=
  match nsig nid with
  | some (m, n) =>
      let (x, ctx₁) := ctx.addVectorVar m
      let (y, ctx₂) := ctx₁.addVectorVar n
      let ctx₃ : Ctx := { ctx₂ with networkApps := ⟨nid, m, n, x, y⟩ :: ctx₂.networkApps }
      (ctx₃, .var y [], [.vecEq arg (.var x [])])
  | none => (ctx, .netApp nid arg, [])

/-- **Soundness of `elimNetworkApplication`** (Section 3.5, `main.tex:899-906`):
introducing fresh input/output embedding-space variables `(x, y)` with constraint `arg == x`
preserves `Ctx.WellFormed`, typing, and exact equisatisfiability under total neural networks. -/
theorem elimNetworkApplication_sound {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {ctx : Ctx} (hwf : ctx.WellFormed nsig) {nid : NetworkId} {m n : ℕ} {arg : Value}
    (hsig : nsig nid = some (m, n)) (harg : TypingValue nsig ctx.boundVars arg (.vec .real m)) :
    let r := elimNetworkApplication nsig nid arg ctx
    TransformSound nets id ctx r.1 (.netApp hsig harg) r.2.1 r.2.2 := by
  dsimp only [elimNetworkApplication]
  rw [hsig]
  set x := (ctx.addVectorVar m).1
  set ctx₁ := (ctx.addVectorVar m).2
  set y := (ctx₁.addVectorVar n).1
  set ctx₂ := (ctx₁.addVectorVar n).2
  set ctx₃ : Ctx := { ctx₂ with networkApps := ⟨nid, m, n, x, y⟩ :: ctx₂.networkApps }
  have hwf₁ : ctx₁.WellFormed nsig := ctx.addVectorVar_wellFormed m hwf
  have hwf₂ : ctx₂.WellFormed nsig := ctx₁.addVectorVar_wellFormed n hwf₁
  let e₁ : CtxExt ctx ctx₁ := CtxExt.addVectorVar ctx m
  let e₂ : CtxExt ctx₁ ctx₂ := CtxExt.addVectorVar ctx₁ n
  let e₃ : CtxExt ctx₂ ctx₃ :=
    { suffix := []
      boundVars_eq := (List.append_nil _).symm
      vectorVars_sub := fun _ h => h
      networkApps_sub := fun _ h => List.mem_cons_of_mem _ h }
  let ext : CtxExt ctx ctx₃ := (e₁.trans e₂).trans e₃
  have hx_eq : x = ctx.boundVars.length := (ctx.addVectorVar_boundVars m).1
  have hy_eq : y = ctx₁.boundVars.length := (ctx₁.addVectorVar_boundVars n).1
  have hx₁ : ctx₁.boundVars[x]? = some (.vec .real m) := by
    rw [(ctx.addVectorVar_boundVars m).2, hx_eq,
      List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have hx₂ : ctx₂.boundVars[x]? = some (.vec .real m) := by
    rw [e₂.boundVars_eq]; exact list_getElem?_append_of_some hx₁
  have hy₂ : ctx₂.boundVars[y]? = some (.vec .real n) := by
    rw [(ctx₁.addVectorVar_boundVars n).2, hy_eq,
      List.getElem?_append_right (le_refl _), Nat.sub_self]
    rfl
  have hwf₃ : ctx₃.WellFormed nsig :=
    { vectorVars_valid := hwf₂.vectorVars_valid
      vectorVars_keys_nodup := hwf₂.vectorVars_keys_nodup
      networkApps_valid := by
        intro rec hrec
        rcases List.mem_cons.1 hrec with rfl | hmem
        · exact ⟨hsig, hx₂, hy₂⟩
        · exact hwf₂.networkApps_valid rec hmem }
  let heq_t : BoolListTyping nsig ctx₃.boundVars [.vecEq arg (.var x [])] :=
    .cons (.vecEq (ext.weakenTyping harg) (.var hx₂ .nil)) .nil
  refine ⟨hwf₃, ext, .var hy₂ .nil, heq_t, ?_, ?_⟩
  · intro ρ₀ hcoh₀
    let a : Fin m → ℝ := denoteValue nets harg ρ₀
    let b : Fin n → ℝ := nets.eval nid m n hsig a
    obtain ⟨hcoh₁, hrest₁, hget_x₁⟩ := CtxCoherent.addVectorVar (nets := nets) hwf hcoh₀ a
    let ρ₁ : EnvVal ctx₁.boundVars :=
      (ctx.addVectorVar_boundVars m).2.symm ▸ (ρ₀.extend (envValOfVec a))
    obtain ⟨hcoh₂, hrest₂, hget_y₂⟩ := CtxCoherent.addVectorVar (nets := nets) hwf₁ hcoh₁ b
    let ρ₂ : EnvVal ctx₂.boundVars :=
      (ctx₁.addVectorVar_boundVars n).2.symm ▸ (ρ₁.extend (envValOfVec b))
    have hrest_ext : ext.restrictVal ρ₂ = ρ₀ := by
      have h3 : e₃.restrictVal ρ₂ = ρ₂ := by
        funext l hl
        have h1 : ctx₂.boundVars[l]? = some ctx₂.boundVars[l] := List.getElem?_eq_getElem hl
        simpa [EnvVal.get_eq_apply] using e₃.get_restrictVal ρ₂ h1 h1
      rw [CtxExt.restrictVal_trans, h3, CtxExt.restrictVal_trans, hrest₂, hrest₁]
    have hget_x₂ : ρ₂.get hx₂ = a := by
      rw [← e₂.get_restrictVal ρ₂ hx₁ hx₂, hrest₂, hget_x₁ hx₁]
    have hcoh₃ : CtxCoherent nets ctx₃ ρ₂ :=
      { vec_elem_eq := hcoh₂.vec_elem_eq
        network_eq := by
          intro rec hrec hsig' hi ho
          rcases List.mem_cons.1 hrec with rfl | hmem
          · have hye : ρ₂.get ho = b := hget_y₂ ho
            have hxe : ρ₂.get hi = a := hget_x₂
            rw [hye, hxe]
          · exact hcoh₂.network_eq rec hmem hsig' hi ho }
    refine ⟨ρ₂, hrest_ext, hcoh₃, ?_⟩
    dsimp only [heq_t]
    simp only [denoteBoolList_cons, denoteBoolList_nil, and_true, denoteValue_vecEq,
      denoteValue_var_nil, ext.denoteValue_weaken nets harg ρ₂, hrest_ext, hget_x₂]
    rfl
  · intro ρ₀ ρ₃ hrest hcoh₃ hsat
    dsimp only [heq_t] at hsat
    simp only [denoteBoolList_cons, denoteBoolList_nil, and_true, denoteValue_vecEq,
      denoteValue_var_nil, ext.denoteValue_weaken nets harg ρ₃, hrest] at hsat
    simp only [denoteValue_var_nil, denoteValue_netApp, id_eq]
    have hnet := hcoh₃.network_eq ⟨nid, m, n, x, y⟩ List.mem_cons_self hsig hx₂ hy₂
    rw [hnet, ← hsat]

/-! ### Section 3.6: Handling Blocking `Var` of Type `Vector` (`main.tex:931-940`) -/

/-- Expand a vector variable `v` into a vector literal of its registered element real variables
whenever it is not an argument to a vector-level linear operation (`elimVectorVariable`,
Section 3.6, `main.tex:931-940`). -/
@[expose] def elimVectorVariable (isVecOpArg : Bool) (v : Level) (ctx : Ctx) : Value :=
  match ctx.lookupVectorVars v with
  | some elems =>
      if !isVecOpArg then .vecLit (elems.map (fun e => .var e [])) else .var v []
  | none => .var v []

/-- Helper: build `VecTyping` for a list of element real variables registered in `ctx.boundVars`. -/
private theorem elemVars_vecTyping {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    (elems : List RealVar) (he : ∀ e ∈ elems, Δ[e]? = some .real) :
    ∃ (hvs : VecTyping nsig Δ .real elems.length (elems.map fun e => .var e [])),
      ∀ (ρ : EnvVal Δ) (i : Fin elems.length) (h : Δ[elems[i]]? = some .real),
        denoteVec nets hvs ρ i = ρ.get h := by
  induction elems with
  | nil => exact ⟨.nil, fun _ i _ => Fin.elim0 i⟩
  | cons e es ih =>
    have he₀ : Δ[e]? = some .real := he e List.mem_cons_self
    obtain ⟨hes, hes_den⟩ := ih (fun e' he' => he e' (List.mem_cons_of_mem _ he'))
    refine ⟨.cons (.var he₀ .nil) hes, fun ρ i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · intro h
      simp only [denoteVec_cons, Fin.cons_zero, denoteValue_var_nil]
      rfl
    · intro h
      simp only [denoteVec_cons, Fin.cons_succ]
      exact hes_den ρ j h

/-- **Soundness of `elimVectorVariable`** (Section 3.6, `main.tex:931-940`):
expanding a registered vector variable into its element variables preserves typing and exact
denotation on every `CtxCoherent` valuation. -/
theorem elimVectorVariable_sound {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {ctx : Ctx} (hwf : ctx.WellFormed nsig) {isVecOpArg : Bool} {v : Level} {τ : Ty}
    (hv : TypingValue nsig ctx.boundVars (.var v []) τ) :
    TransformSound nets id ctx ctx hv (elimVectorVariable isVecOpArg v ctx) [] := by
  dsimp only [elimVectorVariable]
  cases hlu : ctx.lookupVectorVars v with
  | none => exact TransformSound.refl nets hwf hv
  | some elems =>
    cases isVecOpArg with
    | true => exact TransformSound.refl nets hwf hv
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      have hmem : (v, elems) ∈ ctx.vectorVars := Ctx.lookupVectorVars_mem hlu
      obtain ⟨hv_get, he_get, _⟩ := hwf.vectorVars_valid (v, elems) hmem
      cases hv with
      | var hget hsp =>
        cases hsp with
        | nil =>
          rw [hv_get] at hget
          cases Option.some.inj hget
          obtain ⟨hvs, hvs_den⟩ := elemVars_vecTyping nets elems he_get
          refine ⟨hwf, CtxExt.refl ctx, .vecLit hvs, .nil,
            fun ρ hcoh => ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh, by simp⟩, ?_⟩
          intro ρ₁ ρ₂ hrest hcoh₂ _
          rw [CtxExt.restrictVal_refl] at hrest
          subst hrest
          simp only [denoteValue_vecLit, denoteValue_var_nil, id_eq]
          funext i
          have hei : ctx.boundVars[elems[i]]? = some .real := he_get elems[i] (List.getElem_mem i.2)
          rw [hvs_den ρ₂ i hei]
          exact (hcoh₂.vec_elem_eq (v, elems) hmem hv_get i hei).symm

/-! ### Section 3.7: `unblock` and `tryUnblockBool` (`main.tex:948-992`) -/

/-- Unblock a `Value` by recursively unblocking blocking subexpressions, lifting `If`s out of
arguments, eliminating `NetworkApplication`s via fresh embedding-space variables, expanding
blocking vector variables (when `isVecOpArg = false`), and reducing exposed builtins
(`unblock`, Section 3.7, `main.tex:948-974`). -/
@[expose] def unblock (fuel : ℕ) (nsig : NetworkSig) (isVecOpArg : Bool) (expr : Value)
    (ctx : Ctx) :
    Ctx × Value × List Value :=
  match expr with
  | .var v [] => (ctx, elimVectorVariable isVecOpArg v ctx, [])
  | .var v sp => (ctx, .var v sp, [])
  | .boolLit _ | .and _ _ | .or _ _ | .not _ | .ite _ _ _ | .forallV _ _ _ | .existsV _ _ _
  | .lam _ _ _ | .realLit _ | .indexLit _ | .vecLit _ => (ctx, expr, [])
  | .netApp nid arg =>
      let (ctx₁, arg₁, eqs₁) := unblock fuel nsig true arg ctx
      let (ctx₂, res, eqs₂) := liftIf (elimNetworkApplication nsig nid) arg₁ ctx₁
      (ctx₂, res, eqs₁ ++ eqs₂)
  | .vecAdd xs ys =>
      let (ctx₁, xs₁, eqs₁) := unblock fuel nsig true xs ctx
      let (ctx₂, ys₁, eqs₂) := unblock fuel nsig true ys ctx₁
      let (ctx₃, res, eqs₃) :=
        liftIf (fun xs' c₁ => liftIf (fun ys' c₂ => (c₂, evalVecAdd xs' ys', [])) ys₁ c₁) xs₁ ctx₂
      (ctx₃, res, eqs₁ ++ eqs₂ ++ eqs₃)
  | .vecEq xs ys =>
      let (ctx₁, xs₁, eqs₁) := unblock fuel nsig true xs ctx
      let (ctx₂, ys₁, eqs₂) := unblock fuel nsig true ys ctx₁
      let (ctx₃, res, eqs₃) :=
        liftIf (fun xs' c₁ => liftIf (fun ys' c₂ => (c₂, .vecEq xs' ys', [])) ys₁ c₁) xs₁ ctx₂
      (ctx₃, res, eqs₁ ++ eqs₂ ++ eqs₃)
  | .vecNeq xs ys =>
      let (ctx₁, xs₁, eqs₁) := unblock fuel nsig true xs ctx
      let (ctx₂, ys₁, eqs₂) := unblock fuel nsig true ys ctx₁
      let (ctx₃, res, eqs₃) :=
        liftIf (fun xs' c₁ => liftIf (fun ys' c₂ => (c₂, .vecNeq xs' ys', [])) ys₁ c₁) xs₁ ctx₂
      (ctx₃, res, eqs₁ ++ eqs₂ ++ eqs₃)
  | .add x y =>
      let (ctx₁, x₁, eqs₁) := unblock fuel nsig false x ctx
      let (ctx₂, y₁, eqs₂) := unblock fuel nsig false y ctx₁
      let (ctx₃, res, eqs₃) :=
        liftIf (fun x' c₁ => liftIf (fun y' c₂ => (c₂, evalAdd x' y', [])) y₁ c₁) x₁ ctx₂
      (ctx₃, res, eqs₁ ++ eqs₂ ++ eqs₃)
  | .mul x y =>
      let (ctx₁, x₁, eqs₁) := unblock fuel nsig false x ctx
      let (ctx₂, y₁, eqs₂) := unblock fuel nsig false y ctx₁
      let (ctx₃, res, eqs₃) :=
        liftIf (fun x' c₁ => liftIf (fun y' c₂ => (c₂, evalMul x' y', [])) y₁ c₁) x₁ ctx₂
      (ctx₃, res, eqs₁ ++ eqs₂ ++ eqs₃)
  | .eq x y =>
      let (ctx₁, x₁, eqs₁) := unblock fuel nsig false x ctx
      let (ctx₂, y₁, eqs₂) := unblock fuel nsig false y ctx₁
      let (ctx₃, res, eqs₃) :=
        liftIf (fun x' c₁ => liftIf (fun y' c₂ => (c₂, .eq x' y', [])) y₁ c₁) x₁ ctx₂
      (ctx₃, res, eqs₁ ++ eqs₂ ++ eqs₃)
  | .neq x y =>
      let (ctx₁, x₁, eqs₁) := unblock fuel nsig false x ctx
      let (ctx₂, y₁, eqs₂) := unblock fuel nsig false y ctx₁
      let (ctx₃, res, eqs₃) :=
        liftIf (fun x' c₁ => liftIf (fun y' c₂ => (c₂, .neq x' y', [])) y₁ c₁) x₁ ctx₂
      (ctx₃, res, eqs₁ ++ eqs₂ ++ eqs₃)
  | .order op x y =>
      let (ctx₁, x₁, eqs₁) := unblock fuel nsig false x ctx
      let (ctx₂, y₁, eqs₂) := unblock fuel nsig false y ctx₁
      let (ctx₃, res, eqs₃) :=
        liftIf (fun x' c₁ => liftIf (fun y' c₂ => (c₂, .order op x' y', [])) y₁ c₁) x₁ ctx₂
      (ctx₃, res, eqs₁ ++ eqs₂ ++ eqs₃)
  | .at xs i =>
      let (ctx₁, xs₁, eqs₁) := unblock fuel nsig false xs ctx
      let (ctx₂, i₁, eqs₂) := unblock fuel nsig false i ctx₁
      let (ctx₃, res, eqs₃) :=
        liftIf (fun xs' c₁ => liftIf (fun i' c₂ => (c₂, evalAt xs' i', [])) i₁ c₁) xs₁ ctx₂
      (ctx₃, res, eqs₁ ++ eqs₂ ++ eqs₃)
  | .map f xs =>
      let (ctx₁, xs₁, eqs₁) := unblock fuel nsig false xs ctx
      let (ctx₂, res, eqs₂) := liftIf (fun xs' c₁ => (c₁, evalMap fuel f xs', [])) xs₁ ctx₁
      (ctx₂, res, eqs₁ ++ eqs₂)
  | .fold f init xs =>
      let (ctx₁, xs₁, eqs₁) := unblock fuel nsig false xs ctx
      let (ctx₂, res, eqs₂) := liftIf (fun xs' c₁ => (c₁, evalFold fuel f init xs', [])) xs₁ ctx₁
      (ctx₂, res, eqs₁ ++ eqs₂)

/-- Pure specialization of `liftIf` (when the continuation leaves `ctx` unchanged and emits no
writer equalities): allows `F` to depend on the ambient valuation `ρ`. -/
private theorem liftIf_pure_sound {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {τ₁ τ₂ : Ty} {ctx : Ctx} (F : EnvVal ctx.boundVars → τ₁.Denote → τ₂.Denote)
    (k : Value → Value)
    (hk : ∀ e (he : TypingValue nsig ctx.boundVars e τ₁),
      ∃ (h : TypingValue nsig ctx.boundVars (k e) τ₂),
        ∀ ρ, denoteValue nets h ρ = F ρ (denoteValue nets he ρ)) :
    ∀ e (he : TypingValue nsig ctx.boundVars e τ₁),
      let r := liftIf (fun v c => (c, k v, [])) e ctx
      r.1 = ctx ∧ r.2.2 = [] ∧
      ∃ (h : TypingValue nsig ctx.boundVars r.2.1 τ₂),
        ∀ ρ, denoteValue nets h ρ = F ρ (denoteValue nets he ρ)
  | .ite c x y, .ite hc hx hy => by
      obtain ⟨hctx₁, heqs₁, hx', hdx⟩ := liftIf_pure_sound nets F k hk x hx
      dsimp only [liftIf]
      rw [hctx₁]
      obtain ⟨hctx₂, heqs₂, hy', hdy⟩ := liftIf_pure_sound nets F k hk y hy
      refine ⟨hctx₂, by simp [heqs₁, heqs₂], .ite hc hx' hy', fun ρ => ?_⟩
      simp only [denoteValue_ite, hdx ρ, hdy ρ]
      by_cases hcv : denoteValue nets hc ρ <;> simp [hcv]
  | .lam _ _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .var _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .realLit _, he => ⟨rfl, rfl, hk _ he⟩
  | .add _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .mul _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .boolLit _, he => ⟨rfl, rfl, hk _ he⟩
  | .not _, he => ⟨rfl, rfl, hk _ he⟩
  | .and _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .or _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .eq _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .neq _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .order _ _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .forallV _ _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .existsV _ _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .indexLit _, he => ⟨rfl, rfl, hk _ he⟩
  | .vecLit _, he => ⟨rfl, rfl, hk _ he⟩
  | .at _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .vecEq _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .vecNeq _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .vecAdd _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .map _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .fold _ _ _, he => ⟨rfl, rfl, hk _ he⟩
  | .netApp _ _, he => ⟨rfl, rfl, hk _ he⟩

/-- Helper: pure `liftIf` (ctx-preserving, no equalities) leaves `ctx` unchanged and emits `[]`. -/
private theorem liftIf_pure_ctx_eq {k : Value → Ctx → Value} :
    ∀ (e : Value) (ctx : Ctx),
      (liftIf (fun v c => (c, k v c, [])) e ctx).1 = ctx ∧
      (liftIf (fun v c => (c, k v c, [])) e ctx).2.2 = []
  | .ite _ x y, ctx => by
      simp only [liftIf]
      obtain ⟨hc₁, he₁⟩ := liftIf_pure_ctx_eq (k := k) x ctx
      rw [hc₁]
      obtain ⟨hc₂, he₂⟩ := liftIf_pure_ctx_eq (k := k) y ctx
      exact ⟨hc₂, by simp [he₁, he₂]⟩
  | .lam _ _ _, _ => ⟨rfl, rfl⟩
  | .var _ _, _ => ⟨rfl, rfl⟩
  | .realLit _, _ => ⟨rfl, rfl⟩
  | .add _ _, _ => ⟨rfl, rfl⟩
  | .mul _ _, _ => ⟨rfl, rfl⟩
  | .boolLit _, _ => ⟨rfl, rfl⟩
  | .not _, _ => ⟨rfl, rfl⟩
  | .and _ _, _ => ⟨rfl, rfl⟩
  | .or _ _, _ => ⟨rfl, rfl⟩
  | .eq _ _, _ => ⟨rfl, rfl⟩
  | .neq _ _, _ => ⟨rfl, rfl⟩
  | .order _ _ _, _ => ⟨rfl, rfl⟩
  | .forallV _ _ _, _ => ⟨rfl, rfl⟩
  | .existsV _ _ _, _ => ⟨rfl, rfl⟩
  | .indexLit _, _ => ⟨rfl, rfl⟩
  | .vecLit _, _ => ⟨rfl, rfl⟩
  | .at _ _, _ => ⟨rfl, rfl⟩
  | .vecEq _ _, _ => ⟨rfl, rfl⟩
  | .vecNeq _ _, _ => ⟨rfl, rfl⟩
  | .vecAdd _ _, _ => ⟨rfl, rfl⟩
  | .map _ _, _ => ⟨rfl, rfl⟩
  | .fold _ _ _, _ => ⟨rfl, rfl⟩
  | .netApp _ _, _ => ⟨rfl, rfl⟩

/-- Helper: pure `liftIf` value output is independent of the context argument when `k` is. -/
private theorem liftIf_pure_val_indep (k : Value → Value) :
    ∀ (e : Value) (c₁ c₂ : Ctx),
      (liftIf (fun v c => (c, k v, [])) e c₁).2.1 =
        (liftIf (fun v c => (c, k v, [])) e c₂).2.1
  | .ite _ a b, c₁, c₂ => by
      simp only [liftIf]
      rw [(liftIf_pure_ctx_eq (k := fun v _ => k v) a c₁).1,
        (liftIf_pure_ctx_eq (k := fun v _ => k v) a c₂).1,
        liftIf_pure_val_indep k a c₁ c₂, liftIf_pure_val_indep k b c₁ c₂]
  | .lam _ _ _, _, _ => rfl
  | .var _ _, _, _ => rfl
  | .realLit _, _, _ => rfl
  | .add _ _, _, _ => rfl
  | .mul _ _, _, _ => rfl
  | .boolLit _, _, _ => rfl
  | .not _, _, _ => rfl
  | .and _ _, _, _ => rfl
  | .or _ _, _, _ => rfl
  | .eq _ _, _, _ => rfl
  | .neq _ _, _, _ => rfl
  | .order _ _ _, _, _ => rfl
  | .forallV _ _ _, _, _ => rfl
  | .existsV _ _ _, _, _ => rfl
  | .indexLit _, _, _ => rfl
  | .vecLit _, _, _ => rfl
  | .at _ _, _, _ => rfl
  | .vecEq _ _, _, _ => rfl
  | .vecNeq _ _, _, _ => rfl
  | .vecAdd _ _, _, _ => rfl
  | .map _ _, _, _ => rfl
  | .fold _ _ _, _, _ => rfl
  | .netApp _ _, _, _ => rfl

/-- Helper: outer `liftIf` around an inner pure `liftIf` equals a single pure `liftIf` fixed at
the initial context `ctx₀`. -/
private theorem liftIf_bin_eq (comb : Value → Value → Value) (y : Value) (ctx₀ : Ctx) :
    ∀ (x : Value) (ctx : Ctx),
      liftIf (fun x' c₁ => liftIf (fun y' c₂ => (c₂, comb x' y', [])) y c₁) x ctx =
        liftIf (fun x' c =>
          (c, (liftIf (fun y' c₂ => (c₂, comb x' y', [])) y ctx₀).2.1, [])) x ctx
  | .ite c t f, ctx => by
      simp only [liftIf]
      rw [liftIf_bin_eq comb y ctx₀ t ctx,
        (liftIf_pure_ctx_eq (k := fun x' _ =>
          (liftIf (fun y' c₂ => (c₂, comb x' y', [])) y ctx₀).2.1) t ctx).1,
        liftIf_bin_eq comb y ctx₀ f ctx]
  | .lam _ _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .var _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .realLit _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .add _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .mul _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .boolLit _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .not _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .and _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .or _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .eq _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .neq _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .order _ _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .forallV _ _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .existsV _ _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .indexLit _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .vecLit _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .at _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .vecEq _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .vecNeq _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .vecAdd _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .map _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .fold _ _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)
  | .netApp _ _, ctx => by
      dsimp only [liftIf]
      exact Prod.ext (liftIf_pure_ctx_eq y ctx).1
        (Prod.ext (liftIf_pure_val_indep _ y ctx ctx₀) (liftIf_pure_ctx_eq y ctx).2)

/-- Reusable soundness combinator for binary unblocking + nested `liftIf` (covers all 9 binary
operators in `unblock`). -/
private theorem binUnblockLift_sound {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {τ₁ τ₂ τ₃ : Ty} (G : τ₁.Denote → τ₂.Denote → τ₃.Denote)
    (comb : Value → Value → Value)
    (hcomb : ∀ {Δ : TyCtx} {a b : Value}
      (ha : TypingValue nsig Δ a τ₁) (hb : TypingValue nsig Δ b τ₂),
      ∃ (h : TypingValue nsig Δ (comb a b) τ₃),
        ∀ ρ, denoteValue nets h ρ = G (denoteValue nets ha ρ) (denoteValue nets hb ρ))
    {ctx₀ ctx₁ ctx₂ : Ctx} {x y x₁ y₁ orig : Value} {eqs₁ eqs₂ : List Value}
    (hx : TypingValue nsig ctx₀.boundVars x τ₁) (hy : TypingValue nsig ctx₀.boundVars y τ₂)
    (horig : TypingValue nsig ctx₀.boundVars orig τ₃)
    (horig_eq : ∀ ρ, denoteValue nets horig ρ = G (denoteValue nets hx ρ) (denoteValue nets hy ρ))
    (sx : TransformSound nets id ctx₀ ctx₁ hx x₁ eqs₁)
    (sy : ∀ (hy' : TypingValue nsig ctx₁.boundVars y τ₂),
      ctx₁.WellFormed nsig → TransformSound nets id ctx₁ ctx₂ hy' y₁ eqs₂) :
    let r := liftIf (fun x' c₁ => liftIf (fun y' c₂ => (c₂, comb x' y', [])) y₁ c₁) x₁ ctx₂
    TransformSound nets id ctx₀ r.1 horig r.2.1 (eqs₁ ++ eqs₂ ++ r.2.2) := by
  obtain ⟨wf₁, ext₁, hx₁, heqs₁, hex₁, hag₁⟩ := sx
  obtain ⟨wf₂, ext₂, hy₁, heqs₂, hex₂, hag₂⟩ := sy (ext₁.weakenTyping hy) wf₁
  let kOuter : Value → Value :=
    fun x' => (liftIf (fun y' c₂ => (c₂, comb x' y', [])) y₁ ctx₂).2.1
  have hkOuter : ∀ (x' : Value) (hx' : TypingValue nsig ctx₂.boundVars x' τ₁),
      ∃ (h : TypingValue nsig ctx₂.boundVars (kOuter x') τ₃),
        ∀ ρ, denoteValue nets h ρ = G (denoteValue nets hx' ρ) (denoteValue nets hy₁ ρ) := by
    intro x' hx'
    obtain ⟨_, _, h, hden⟩ := liftIf_pure_sound nets (ctx := ctx₂)
      (F := fun ρ b => G (denoteValue nets hx' ρ) b) (k := comb x')
      (fun y' hy' => hcomb hx' hy') y₁ hy₁
    exact ⟨h, hden⟩
  have houter_eq :
      liftIf (fun x' c₁ => liftIf (fun y' c₂ => (c₂, comb x' y', [])) y₁ c₁) x₁ ctx₂ =
        liftIf (fun x' c => (c, kOuter x', [])) x₁ ctx₂ :=
    liftIf_bin_eq comb y₁ ctx₂ x₁ ctx₂
  obtain ⟨hctx₃, heqs₃, hres, hres_den⟩ := liftIf_pure_sound nets (ctx := ctx₂)
    (F := fun ρ a => G a (denoteValue nets hy₁ ρ)) (k := kOuter) hkOuter x₁ (ext₂.weakenTyping hx₁)
  dsimp only
  rw [houter_eq, hctx₃, heqs₃, List.append_nil]
  refine ⟨wf₂, ext₁.trans ext₂, hres, (heqs₁.weaken ext₂).append heqs₂, ?_, ?_⟩
  · intro ρ₀ hcoh₀
    obtain ⟨ρ₁, hrest₁, hcoh₁, hsat₁⟩ := hex₁ ρ₀ hcoh₀
    obtain ⟨ρ₂, hrest₂, hcoh₂, hsat₂⟩ := hex₂ ρ₁ hcoh₁
    refine ⟨ρ₂, ?_, hcoh₂, ?_⟩
    · rw [CtxExt.restrictVal_trans, hrest₂, hrest₁]
    · rw [denoteBoolList_append, denoteBoolList_weaken, hrest₂]
      exact ⟨hsat₁, hsat₂⟩
  · intro ρ₀ ρ₂ hrest hcoh₂ hsat
    rw [denoteBoolList_append, denoteBoolList_weaken] at hsat
    set ρ₁ := ext₂.restrictVal ρ₂
    have hrest₁ : ext₁.restrictVal ρ₁ = ρ₀ := by
      rw [← CtxExt.restrictVal_trans]; exact hrest
    have hcoh₁ : CtxCoherent nets ctx₁ ρ₁ := hcoh₂.restrict ext₂
    rw [hres_den ρ₂, ext₂.denoteValue_weaken nets hx₁ ρ₂, hag₁ ρ₀ ρ₁ hrest₁ hcoh₁ hsat.1,
      hag₂ ρ₁ ρ₂ rfl hcoh₂ hsat.2, ext₁.denoteValue_weaken nets hy ρ₁, hrest₁, horig_eq ρ₀]
    rfl

/-- Reusable soundness combinator for unary unblocking + pure `liftIf` (covers `map`, `fold`). -/
private theorem unaryUnblockLift_sound {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {τ₁ τ₂ : Ty} {ctx₀ ctx₁ : Ctx} {x x₁ orig : Value} {eqs₁ : List Value}
    (hx : TypingValue nsig ctx₀.boundVars x τ₁)
    (horig : TypingValue nsig ctx₀.boundVars orig τ₂)
    (F : EnvVal ctx₀.boundVars → τ₁.Denote → τ₂.Denote)
    (horig_eq : ∀ ρ, denoteValue nets horig ρ = F ρ (denoteValue nets hx ρ))
    (comb : Value → Value)
    (sx : TransformSound nets id ctx₀ ctx₁ hx x₁ eqs₁)
    (hcomb : ∀ (ext : CtxExt ctx₀ ctx₁) (a : Value) (ha : TypingValue nsig ctx₁.boundVars a τ₁),
      ∃ (h : TypingValue nsig ctx₁.boundVars (comb a) τ₂),
        ∀ ρ, denoteValue nets h ρ = F (ext.restrictVal ρ) (denoteValue nets ha ρ)) :
    let r := liftIf (fun a c => (c, comb a, [])) x₁ ctx₁
    TransformSound nets id ctx₀ r.1 horig r.2.1 (eqs₁ ++ r.2.2) := by
  obtain ⟨wf₁, ext₁, hx₁, heqs₁, hex₁, hag₁⟩ := sx
  obtain ⟨hctx₂, heqs₂, hres, hres_den⟩ := liftIf_pure_sound nets (ctx := ctx₁)
    (F := fun ρ a => F (ext₁.restrictVal ρ) a) (k := comb) (hcomb ext₁) x₁ hx₁
  dsimp only
  rw [hctx₂, heqs₂, List.append_nil]
  refine ⟨wf₁, ext₁, hres, heqs₁, hex₁, ?_⟩
  intro ρ₀ ρ₁ hrest hcoh₁ hsat
  rw [hres_den ρ₁, hrest, hag₁ ρ₀ ρ₁ hrest hcoh₁ hsat, horig_eq ρ₀]
  rfl

/-- **Soundness of `unblock`** (Section 3.7, `main.tex:948-974`):
for every well-typed `Value` in a well-formed `Ctx`, `unblock` preserves well-formedness, typing,
and exact two-part equisatisfiability under coherent network valuations. -/
theorem unblock_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) (fuel : ℕ) :
    ∀ (isVecOpArg : Bool) (e : Value) (ctx : Ctx) {τ : Ty},
      ctx.WellFormed nsig →
      (he : TypingValue nsig ctx.boundVars e τ) →
      let r := unblock fuel nsig isVecOpArg e ctx
      TransformSound nets id ctx r.1 he r.2.1 r.2.2
  | isVecOpArg, .var v [], ctx, _, hwf, he =>
      elimVectorVariable_sound nets hwf he
  | _, .var _ (_ :: _), ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .boolLit _, ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .and _ _, ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .or _ _, ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .not _, ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .ite _ _ _, ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .forallV _ _ _, ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .existsV _ _ _, ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .lam _ _ _, ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .realLit _, ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .indexLit _, ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .vecLit _, ctx, _, hwf, he => TransformSound.refl nets hwf he
  | _, .netApp nid arg, ctx, _, hwf, .netApp (m := m) (n := n) hsig harg => by
      dsimp only [unblock]
      have s₁ := unblock_sound nets fuel true arg ctx hwf harg
      have s₂ : ∀ (harg₁ : TypingValue nsig (unblock fuel nsig true arg ctx).1.boundVars
          (unblock fuel nsig true arg ctx).2.1 (.vec .real m)),
          (unblock fuel nsig true arg ctx).1.WellFormed nsig →
          TransformSound nets (τ₁ := .vec .real m) (τ₂ := .vec .real n) (nets.eval nid m n hsig)
            (unblock fuel nsig true arg ctx).1
            (liftIf (elimNetworkApplication nsig nid) (unblock fuel nsig true arg ctx).2.1
              (unblock fuel nsig true arg ctx).1).1
            harg₁
            (liftIf (elimNetworkApplication nsig nid) (unblock fuel nsig true arg ctx).2.1
              (unblock fuel nsig true arg ctx).1).2.1
            (liftIf (elimNetworkApplication nsig nid) (unblock fuel nsig true arg ctx).2.1
              (unblock fuel nsig true arg ctx).1).2.2 := by
        intro harg₁ hwf₁
        refine liftIf_sound nets (τ₁ := .vec .real m) (τ₂ := .vec .real n)
          (nets.eval nid m n hsig) (elimNetworkApplication nsig nid)
          (fun c e hwc he => ?_) _ _ hwf₁ harg₁
        have hs := elimNetworkApplication_sound nets hwc hsig he
        obtain ⟨wf', ext', hv', heqs', hex', hag'⟩ := hs
        exact ⟨wf', ext', hv', heqs', hex', fun ρ₁ ρ₂ hr hc hs => by
          simpa using hag' ρ₁ ρ₂ hr hc hs⟩
      obtain ⟨wf₂, ext, hv₂, heqs, hex, hag⟩ := TransformSound.comp s₁ s₂
      exact ⟨wf₂, ext, hv₂, heqs, hex, fun ρ₁ ρ₂ hr hc hs => by
        simpa [denoteValue_netApp] using hag ρ₁ ρ₂ hr hc hs⟩
  | _, .vecAdd xs ys, ctx, _, hwf, .vecAdd (n := n) hxs hys => by
      dsimp only [unblock]
      exact binUnblockLift_sound nets (τ₁ := .vec .real n) (τ₂ := .vec .real n)
        (τ₃ := .vec .real n) (fun a b i => a i + b i) evalVecAdd
        (fun ha hb => evalVecAdd_sound nets ha hb)
        hxs hys (.vecAdd hxs hys) (fun _ => by simp)
        (unblock_sound nets fuel true xs ctx hwf hxs)
        (fun hy' wf₁ => unblock_sound nets fuel true ys _ wf₁ hy')
  | _, .vecEq xs ys, ctx, _, hwf, .vecEq (n := n) hxs hys => by
      dsimp only [unblock]
      exact binUnblockLift_sound nets (τ₁ := .vec .real n) (τ₂ := .vec .real n) (τ₃ := .bool)
        (fun a b => a = b) Value.vecEq
        (fun ha hb => ⟨.vecEq ha hb, fun _ => by simp⟩)
        hxs hys (.vecEq hxs hys) (fun _ => by simp)
        (unblock_sound nets fuel true xs ctx hwf hxs)
        (fun hy' wf₁ => unblock_sound nets fuel true ys _ wf₁ hy')
  | _, .vecNeq xs ys, ctx, _, hwf, .vecNeq (n := n) hxs hys => by
      dsimp only [unblock]
      exact binUnblockLift_sound nets (τ₁ := .vec .real n) (τ₂ := .vec .real n) (τ₃ := .bool)
        (fun a b => a ≠ b) Value.vecNeq
        (fun ha hb => ⟨.vecNeq ha hb, fun _ => by simp⟩)
        hxs hys (.vecNeq hxs hys) (fun _ => by simp)
        (unblock_sound nets fuel true xs ctx hwf hxs)
        (fun hy' wf₁ => unblock_sound nets fuel true ys _ wf₁ hy')
  | _, .add x y, ctx, _, hwf, .add hx hy => by
      dsimp only [unblock]
      exact binUnblockLift_sound nets (τ₁ := .real) (τ₂ := .real) (τ₃ := .real) (· + ·) evalAdd
        (fun ha hb => evalAdd_sound nets ha hb)
        hx hy (.add hx hy) (fun _ => by simp)
        (unblock_sound nets fuel false x ctx hwf hx)
        (fun hy' wf₁ => unblock_sound nets fuel false y _ wf₁ hy')
  | _, .mul x y, ctx, _, hwf, .mul hx hy => by
      dsimp only [unblock]
      exact binUnblockLift_sound nets (τ₁ := .real) (τ₂ := .real) (τ₃ := .real) (· * ·) evalMul
        (fun ha hb => evalMul_sound nets ha hb)
        hx hy (.mul hx hy) (fun _ => by simp)
        (unblock_sound nets fuel false x ctx hwf hx)
        (fun hy' wf₁ => unblock_sound nets fuel false y _ wf₁ hy')
  | _, .eq x y, ctx, _, hwf, .eq hx hy => by
      dsimp only [unblock]
      exact binUnblockLift_sound nets (τ₁ := .real) (τ₂ := .real) (τ₃ := .bool) (· = ·) Value.eq
        (fun ha hb => ⟨.eq ha hb, fun _ => by simp⟩)
        hx hy (.eq hx hy) (fun _ => by simp)
        (unblock_sound nets fuel false x ctx hwf hx)
        (fun hy' wf₁ => unblock_sound nets fuel false y _ wf₁ hy')
  | _, .neq x y, ctx, _, hwf, .neq hx hy => by
      dsimp only [unblock]
      exact binUnblockLift_sound nets (τ₁ := .real) (τ₂ := .real) (τ₃ := .bool) (· ≠ ·) Value.neq
        (fun ha hb => ⟨.neq ha hb, fun _ => by simp⟩)
        hx hy (.neq hx hy) (fun _ => by simp)
        (unblock_sound nets fuel false x ctx hwf hx)
        (fun hy' wf₁ => unblock_sound nets fuel false y _ wf₁ hy')
  | _, .order op x y, ctx, _, hwf, .order _ hx hy => by
      dsimp only [unblock]
      exact binUnblockLift_sound nets (τ₁ := .real) (τ₂ := .real) (τ₃ := .bool)
        op.eval (Value.order op)
        (fun ha hb => ⟨.order op ha hb, fun _ => by simp⟩)
        hx hy (.order op hx hy) (fun _ => by simp)
        (unblock_sound nets fuel false x ctx hwf hx)
        (fun hy' wf₁ => unblock_sound nets fuel false y _ wf₁ hy')
  | _, .at xs i, ctx, _, hwf, .at (τ := τ) (n := n) hxs hi => by
      dsimp only [unblock]
      exact binUnblockLift_sound nets (τ₁ := .vec τ n) (τ₂ := .index n) (τ₃ := τ)
        (fun v k => v k) evalAt
        (fun ha hb => evalAt_sound nets ha hb)
        hxs hi (.at hxs hi) (fun _ => by simp)
        (unblock_sound nets fuel false xs ctx hwf hxs)
        (fun hi' wf₁ => unblock_sound nets fuel false i _ wf₁ hi')
  | _, .map f xs, ctx, _, hwf, .map hf hxs => by
      dsimp only [unblock]
      refine unaryUnblockLift_sound nets hxs (.map hf hxs)
        (fun ρ v i => denoteValue nets hf ρ (v i)) (fun _ => by simp) (evalMap fuel f)
        (unblock_sound nets fuel false xs ctx hwf hxs) ?_
      intro ext a ha
      obtain ⟨h, hden⟩ := evalMap_sound nets fuel (ext.weakenTyping hf) ha
      exact ⟨h, fun ρ => by rw [hden ρ]; funext i; rw [ext.denoteValue_weaken nets hf ρ]⟩
  | _, .fold f init xs, ctx, _, hwf, .fold hf hinit hxs => by
      dsimp only [unblock]
      refine unaryUnblockLift_sound nets hxs (.fold hf hinit hxs)
        (fun ρ v => Fin.foldr _ (fun i acc => denoteValue nets hf ρ (v i) acc)
          (denoteValue nets hinit ρ))
        (fun _ => by simp) (evalFold fuel f init)
        (unblock_sound nets fuel false xs ctx hwf hxs) ?_
      intro ext a ha
      obtain ⟨h, hden⟩ := evalFold_sound nets fuel (ext.weakenTyping hf) (ext.weakenTyping hinit) ha
      exact ⟨h, fun ρ => by
        rw [hden ρ, ext.denoteValue_weaken nets hf ρ, ext.denoteValue_weaken nets hinit ρ]⟩

/-- Attempt to unblock a boolean `Value`, conjoining any writer-generated network input equalities
onto the result and branching to `success` if progress was made or `failure` otherwise
(`tryUnblockBool`, Section 3.7, `main.tex:986-992`). -/
@[expose] noncomputable def tryUnblockBool {α : Type*} (fuel : ℕ) (nsig : NetworkSig)
    (expr : Value) (success : Value → Ctx → α) (failure : Ctx → α) (ctx : Ctx) : α := by
  classical
  let (ctx', unblockedExpr, networkEqualities) := unblock fuel nsig false expr ctx
  let finalExpr := conjoinValues unblockedExpr networkEqualities
  exact if expr ≠ finalExpr then success finalExpr ctx' else failure ctx

/-- Equation lemma characterizing `tryUnblockBool` in terms of `unblock` and `conjoinValues`. -/
theorem tryUnblockBool_eq {α : Type*} (fuel : ℕ) (nsig : NetworkSig)
    (expr : Value) (success : Value → Ctx → α) (failure : Ctx → α) (ctx : Ctx) :
    tryUnblockBool fuel nsig expr success failure ctx = by
      classical
      let r := unblock fuel nsig false expr ctx
      exact if expr ≠ conjoinValues r.2.1 r.2.2 then success (conjoinValues r.2.1 r.2.2) r.1
        else failure ctx := rfl

/-- **Soundness of `tryUnblockBool`** (Section 3.7, `main.tex:986-995`):
the conjoined unblocked expression `conjoinValues unblockedExpr networkEqualities` is exactly
equisatisfiable with the original boolean value `expr` over coherent context extensions. -/
theorem tryUnblockBool_equisat {nsig : NetworkSig} (nets : NetworkInterp nsig) (fuel : ℕ)
    {ctx : Ctx} (hwf : ctx.WellFormed nsig) {expr : Value}
    (hexpr : TypingValue nsig ctx.boundVars expr .bool) :
    let (ctx', unblockedExpr, eqs) := unblock fuel nsig false expr ctx
    let finalExpr := conjoinValues unblockedExpr eqs
    ctx'.WellFormed nsig ∧
    ∃ (ext : CtxExt ctx ctx') (hfinal : TypingValue nsig ctx'.boundVars finalExpr .bool),
      ∀ (ρ : EnvVal ctx.boundVars), CtxCoherent nets ctx ρ →
        (denoteValue nets hexpr ρ ↔
          ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx' ρ' ∧
            denoteValue nets hfinal ρ') := by
  have hs := unblock_sound nets fuel false expr ctx hwf hexpr
  exact ⟨hs.1, TransformSound.bool_equisat hs⟩

/-! ### Section 3.10a: `eliminateNotEqual`, `eliminateVectorNotEqual`, `eliminateIf` -/

/-- Eliminate scalar disequality `x != y` via `(x < y) or (x > y)`
(`eliminateNotEqual`, Section 3.10, `main.tex:1117-1118`; recall `\leSymbol` = `<`,
`\geSymbol` = `>` in `main.tex:170-171`). -/
@[expose] def eliminateNotEqual (x y : Value) : Value :=
  .or (.order .lt x y) (.order .gt x y)

/-- **Soundness of `eliminateNotEqual`** (`main.tex:1117-1118`):
exact logical equivalence over `ℝ` (`x ≠ y ↔ x < y ∨ x > y`). -/
theorem eliminateNotEqual_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {x y : Value} (hx : TypingValue nsig Δ x .real) (hy : TypingValue nsig Δ y .real) :
    ∃ (h : TypingValue nsig Δ (eliminateNotEqual x y) .bool),
      ∀ ρ, denoteValue nets h ρ ↔ denoteValue nets (.neq hx hy) ρ := by
  dsimp only [eliminateNotEqual]
  refine ⟨.or (.order .lt hx hy) (.order .gt hx hy), fun ρ => ?_⟩
  simp only [denoteValue_or, denoteValue_order, OrderOp.eval_lt, OrderOp.eval_gt,
    denoteValue_neq, ne_iff_lt_or_gt]

/-- Eliminate vector disequality `xs != ys` on vectors of length `n` via coordinatewise
disjunction `fold (\a b -> a or b) False (zipWith (!=) xs ys)`
(`eliminateVectorNotEqual`, Section 3.10, `main.tex:1120-1122`). -/
@[expose] def eliminateVectorNotEqual (n : ℕ) (xs ys : Value) : Value :=
  (List.finRange n).foldr
    (fun i acc => .or (.neq (.at xs (.indexLit i.1)) (.at ys (.indexLit i.1))) acc)
    (.boolLit false)

/-- **Soundness of `eliminateVectorNotEqual`** (`main.tex:1120-1122`):
exact logical equivalence (`xs ≠ ys ↔ ∃ i : Fin n, xs i ≠ ys i`). -/
theorem eliminateVectorNotEqual_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {n : ℕ} {xs ys : Value}
    (hxs : TypingValue nsig Δ xs (.vec .real n)) (hys : TypingValue nsig Δ ys (.vec .real n)) :
    ∃ (h : TypingValue nsig Δ (eliminateVectorNotEqual n xs ys) .bool),
      ∀ ρ, denoteValue nets h ρ ↔ denoteValue nets (.vecNeq hxs hys) ρ := by
  have hfold : ∀ (is : List (Fin n)),
      ∃ (h : TypingValue nsig Δ
        (is.foldr (fun i acc => .or (.neq (.at xs (.indexLit i.1)) (.at ys (.indexLit i.1))) acc)
          (.boolLit false)) .bool),
        ∀ ρ, denoteValue nets h ρ ↔
          ∃ i ∈ is, denoteValue nets hxs ρ i ≠ denoteValue nets hys ρ i := by
    intro is
    induction is with
    | nil => exact ⟨.boolLit false, fun _ => by simp⟩
    | cons i is ih =>
      obtain ⟨hrest, hrest_iff⟩ := ih
      dsimp only [List.foldr_cons]
      refine ⟨.or (.neq (.at hxs (.indexLit i.2)) (.at hys (.indexLit i.2))) hrest, fun ρ => ?_⟩
      simp only [denoteValue_or, denoteValue_neq, denoteValue_at, denoteValue_indexLit,
        hrest_iff ρ, List.mem_cons, exists_eq_or_imp]
  dsimp only [eliminateVectorNotEqual]
  obtain ⟨h, hiff⟩ := hfold (List.finRange n)
  refine ⟨h, fun ρ => ?_⟩
  rw [hiff ρ, denoteValue_vecNeq, Function.ne_iff]
  simp [List.mem_finRange]

/-- Eliminate a boolean conditional `if c then x else y` via `(c and x) or (not c and y)`
(`eliminateIf`, Section 3.10, `main.tex:1124-1125`). -/
@[expose] def eliminateIf (c x y : Value) : Value :=
  .or (.and c x) (.and (.not c) y)

/-- **Soundness of `eliminateIf`** (`main.tex:1124-1125`):
exact boolean equivalence. -/
theorem eliminateIf_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {c x y : Value} (hc : TypingValue nsig Δ c .bool)
    (hx : TypingValue nsig Δ x .bool) (hy : TypingValue nsig Δ y .bool) :
    ∃ (h : TypingValue nsig Δ (eliminateIf c x y) .bool),
      ∀ ρ, denoteValue nets h ρ ↔ denoteValue nets (.ite hc hx hy) ρ := by
  dsimp only [eliminateIf]
  refine ⟨.or (.and hc hx) (.and (.not hc) hy), fun ρ => ?_⟩
  simp only [denoteValue_or, denoteValue_and, denoteValue_not, denoteValue_ite]
  by_cases hcv : denoteValue nets hc ρ <;> simp [hcv]

/-! ### Section 3.10b: `eliminateNot` — Literal Clause Disproof (`main.tex:1144`) & Sharp Repair -/

/-- Literal translation of `eliminateNot` from Section 3.10 (`main.tex:1130-1145`), where the
catch-all arm (`main.tex:1144`) calls `tryUnblockBool expr eliminateNot IMPOSSIBLE`, passing the
conjoined `networkEqualities` back into `eliminateNot` where De Morgan negates them. -/
noncomputable def eliminateNotLiteral (fuel : ℕ) (nsig : NetworkSig) :
    ℕ → Value → Ctx → Ctx × Value
  | 0, expr, ctx => (ctx, .not expr)
  | depth + 1, expr, ctx =>
    match expr with
    | .not x => (ctx, x)
    | .boolLit b => (ctx, .boolLit (!b))
    | .order op x y => (ctx, .order op.neg x y)
    | .eq x y => (ctx, .neq x y)
    | .neq x y => (ctx, .eq x y)
    | .forallV b env body => (ctx, .existsV b env (.not body))
    | .existsV b env body => (ctx, .forallV b env (.not body))
    | .vecEq xs ys => (ctx, .vecNeq xs ys)
    | .vecNeq xs ys => (ctx, .vecEq xs ys)
    | .or x y =>
        let (ctx₁, x') := eliminateNotLiteral fuel nsig depth x ctx
        let (ctx₂, y') := eliminateNotLiteral fuel nsig depth y ctx₁
        (ctx₂, .and x' y')
    | .and x y =>
        let (ctx₁, x') := eliminateNotLiteral fuel nsig depth x ctx
        let (ctx₂, y') := eliminateNotLiteral fuel nsig depth y ctx₁
        (ctx₂, .or x' y')
    | .ite c x y =>
        let (ctx₁, x') := eliminateNotLiteral fuel nsig depth x ctx
        let (ctx₂, y') := eliminateNotLiteral fuel nsig depth y ctx₁
        (ctx₂, .ite c x' y')
    | _ =>
        tryUnblockBool fuel nsig expr (eliminateNotLiteral fuel nsig depth)
          (fun c => (c, .not expr)) ctx

/-- **Counterexample Disproving Soundness of the Literal `eliminateNot` Catch-All Clause
(`main.tex:1144`)**:
For the constant 1D neural network `f([x]) = [1]` and the closed boolean expression
`e = fold (\a r -> a >= 0 and r) true (f [0])` in the empty context `Ctx.empty`:
1. The true semantics of `Not e` is **`False`** (unsatisfiable), since `f([0]) = [1]` and `1 ≥ 0`.
2. Running `eliminateNotLiteral 10 nsig 5 e Ctx.empty` produces a fully compilable, well-typed
   boolean value `out` in an extended well-formed context `ctx'` whose top-level disjunction has
   left disjunct `[0] != x₀` (the De Morgan negation of the writer-emitted network input equality
   `[0] == x₀`).
3. Choosing `x₀ = [1] ≠ [0]` and `y₀ = f([1]) = [1]` yields an explicit `CtxCoherent` valuation on
   `ctx'` under which `out` evaluates to **`True`** (satisfiable), refuting equisatisfiability. -/
theorem eliminateNotLiteral_unsound_counterexample :
    let nsig : NetworkSig := fun id => if id = 0 then some (1, 1) else none
    let nets : NetworkInterp nsig :=
      { eval := fun id m n hsig _ =>
          match id, m, n, hsig with
          | 0, 1, 1, _ => fun _ => (1 : ℝ)
          | _ + 1, _, _, hsig => by simp [nsig] at hsig }
    let stepFn : Value := .lam ⟨"a", .real⟩ []
      (.lam ⟨"r", .bool⟩ (.and (.order .ge (.var 0) (.realLit 0)) (.var 1)))
    let e : Value := .fold stepFn (.boolLit true) (.netApp 0 (.vecLit [.realLit 0]))
    let res := eliminateNotLiteral 10 nsig 5 e Ctx.empty
    ∃ (he : TypingValue nsig Ctx.empty.boundVars e .bool)
      (hout : TypingValue nsig res.1.boundVars res.2 .bool),
      ¬ denoteValue nets (.not he) (Ctx.empty_boundVars.symm ▸ EnvVal.empty) ∧
      IsCompilable res.2 ∧
      res.1.WellFormed nsig ∧
      ∃ (ρ' : EnvVal res.1.boundVars),
        CtxCoherent nets res.1 ρ' ∧ denoteValue nets hout ρ' := by
  intro nsig nets stepFn e res
  let hstep : TypingValue nsig [] stepFn (.fn .real (.fn .bool .bool)) :=
    .lam .nil (.lam (.and (.order .ge (.var (by rfl)) (.realLit 0)) (.var (by rfl))))
  let he : TypingValue nsig [] e .bool :=
    .fold hstep (.boolLit true) (.netApp (by rfl) (.vecLit (.cons (.realLit 0) .nil)))
  have he_true : denoteValue nets he EnvVal.empty := by
    change denoteValue nets
      (.fold hstep (.boolLit true) (.netApp (by rfl) (.vecLit (.cons (.realLit 0) .nil))))
      EnvVal.empty
    rw [denoteValue_fold, denoteValue_lam, denoteValue_netApp, denoteValue_boolLit]
    simp only [denoteExpr, denoteEnv_nil, Fin.foldr_succ, Fin.foldr_zero, OrderOp.eval_ge, nets]
    refine ⟨?_, ?_⟩
    · rw [EnvVal.get_snoc_of_lt _ _ (by rfl), EnvVal.get_snoc_self]
      norm_num
    · rw [EnvVal.get_snoc_self]
      trivial
  have hnot_false : ¬ denoteValue nets (.not he) (Ctx.empty_boundVars.symm ▸ EnvVal.empty) := by
    change ¬ denoteValue nets (.not he) EnvVal.empty
    rw [denoteValue_not, not_not]
    exact he_true
  -- Compute the exact context and output of `eliminateNotLiteral 10 nsig 4 e Ctx.empty`.
  set ctx₁ := (elimNetworkApplication nsig 0 (.vecLit [.realLit 0]) Ctx.empty).1
  have hctx₁_eq : ctx₁ =
      { boundVars := [.vec .real 1, .real, .vec .real 1, .real]
        vectorVars := [(2, [3]), (0, [1])]
        networkApps := [⟨0, 1, 1, 0, 2⟩] } := by
    rfl
  have hunb₁ : unblock 10 nsig false e Ctx.empty =
      (ctx₁, .fold stepFn (.boolLit true) (.var 2 []),
        [.vecEq (.vecLit [.realLit 0]) (.var 0 [])]) := by
    rfl
  have hne₁ : e ≠ conjoinValues (.fold stepFn (.boolLit true) (.var 2 []))
      [.vecEq (.vecLit [.realLit 0]) (.var 0 [])] := by
    intro h; dsimp only [e] at h; rw [conjoinValues_cons, conjoinValues_nil] at h; cases h
  have hfold_unb : unblock 10 nsig false (.fold stepFn (.boolLit true) (.var 2 [])) ctx₁ =
      (ctx₁, .and (.order .ge (.var 3 []) (.realLit 0)) (.boolLit true), []) := by
    rfl
  have hfold_ne : Value.fold stepFn (.boolLit true) (.var 2 []) ≠
      conjoinValues (.and (.order .ge (.var 3 []) (.realLit 0)) (.boolLit true)) [] := by
    intro h; rw [conjoinValues_nil] at h; cases h
  have hstep_fold :
      eliminateNotLiteral 10 nsig 3 (.fold stepFn (.boolLit true) (.var 2 [])) ctx₁ =
        (ctx₁, .or (.order .lt (.var 3 []) (.realLit 0)) (.boolLit false)) := by
    classical
    change tryUnblockBool 10 nsig (.fold stepFn (.boolLit true) (.var 2 []))
      (eliminateNotLiteral 10 nsig 2)
      (fun c => (c, .not (.fold stepFn (.boolLit true) (.var 2 [])))) ctx₁ = _
    dsimp only [tryUnblockBool]
    rw [hfold_unb]
    dsimp only
    rw [ite_eq_left_iff.2 (fun h => (h hfold_ne).elim)]
    simp only [conjoinValues_nil, eliminateNotLiteral, OrderOp.neg_ge, Bool.not_true]
  have hvec_step :
      eliminateNotLiteral 10 nsig 3 (.vecEq (.vecLit [.realLit 0]) (.var 0 [])) ctx₁ =
        (ctx₁, .vecNeq (.vecLit [.realLit 0]) (.var 0 [])) := by
    rfl
  have hres_eq : res =
      (ctx₁, .or (.vecNeq (.vecLit [.realLit 0]) (.var 0 []))
        (.or (.order .lt (.var 3 []) (.realLit 0)) (.boolLit false))) := by
    classical
    change tryUnblockBool 10 nsig e (eliminateNotLiteral 10 nsig 4)
      (fun c => (c, .not e)) Ctx.empty = _
    dsimp only [tryUnblockBool]
    rw [hunb₁]
    dsimp only
    rw [ite_eq_left_iff.2 (fun h => (h hne₁).elim)]
    rw [conjoinValues_cons, conjoinValues_nil]
    unfold eliminateNotLiteral
    dsimp only
    rw [hvec_step, hstep_fold]
  have hwf₁ : ctx₁.WellFormed nsig := by
    have hs := elimNetworkApplication_sound nets (Ctx.empty_wellFormed nsig)
      (nid := 0) (m := 1) (n := 1) (by rfl)
      (.vecLit (.cons (.realLit 0) .nil))
    exact hs.1
  have hx0 : ctx₁.boundVars[0]? = some (.vec .real 1) := by rw [hctx₁_eq]; rfl
  have hx3 : ctx₁.boundVars[3]? = some .real := by rw [hctx₁_eq]; rfl
  let hout₁ : TypingValue nsig ctx₁.boundVars
      (.or (.vecNeq (.vecLit [.realLit 0]) (.var 0 []))
        (.or (.order .lt (.var 3 []) (.realLit 0)) (.boolLit false))) .bool :=
    .or (.vecNeq (.vecLit (.cons (.realLit 0) .nil)) (.var hx0 .nil))
      (.or (.order .lt (.var hx3 .nil) (.realLit 0)) (.boolLit false))
  have hcomp₁ : IsCompilable
      (.or (.vecNeq (.vecLit [.realLit 0]) (.var 0 []))
        (.or (.order .lt (.var 3 []) (.realLit 0)) (.boolLit false))) := by simp
  let x₁ : Fin 1 → ℝ := fun _ => (1 : ℝ)
  let y₁ : Fin 1 → ℝ := fun _ => (1 : ℝ)
  obtain ⟨hcoh_a, _, hget_x⟩ := CtxCoherent.addVectorVar (nets := nets)
    (Ctx.empty_wellFormed nsig) (CtxCoherent.empty nets) x₁
  have hwf_a := Ctx.addVectorVar_wellFormed (nsig := nsig) 1 (Ctx.empty_wellFormed nsig)
  obtain ⟨hcoh_b, hrest_b, hget_y⟩ := CtxCoherent.addVectorVar (nets := nets) hwf_a hcoh_a y₁
  let ctx_a := (Ctx.empty.addVectorVar 1).2
  let ctx_b := (ctx_a.addVectorVar 1).2
  let ρ_a : EnvVal ctx_a.boundVars := (Ctx.empty.addVectorVar_boundVars 1).2.symm ▸
    ((Ctx.empty_boundVars.symm ▸ EnvVal.empty).extend (envValOfVec x₁))
  let ρ₁ : EnvVal ctx₁.boundVars :=
    (ctx_a.addVectorVar_boundVars 1).2.symm ▸ (ρ_a.extend (envValOfVec y₁))
  have hget_x_b : ∀ (hx : ctx₁.boundVars[0]? = some (.vec .real 1)), ρ₁.get hx = x₁ := by
    intro hx
    have hrest := (CtxExt.addVectorVar ctx_a 1).get_restrictVal ρ₁ (rfl : ctx_a.boundVars[0]? =
      _) hx
    rw [hrest_b] at hrest; exact hrest.symm.trans (hget_x rfl)
  have hcoh₁ : CtxCoherent nets ctx₁ ρ₁ :=
    { vec_elem_eq := hcoh_b.vec_elem_eq
      network_eq := by
        intro rec hrec _ hi ho; rw [hctx₁_eq] at hrec; simp only [List.mem_singleton] at hrec
        subst hrec; rw [show ρ₁.get ho = y₁ from hget_y ho, hget_x_b hi] }
  have hsat₁ : denoteValue nets hout₁ ρ₁ := by
    dsimp only [hout₁]; rw [denoteValue_or]; left
    simp only [denoteValue_vecNeq, denoteValue_vecLit, denoteValue_var_nil, hget_x_b hx0]
    intro hfun; have h0 := congrFun hfun 0; simp [x₁] at h0
  generalize hres_gen : res = res' at hres_eq; rcases res' with ⟨r1, r2⟩
  simp only [Prod.mk.injEq] at hres_eq; rcases hres_eq with ⟨rfl, rfl⟩
  exact ⟨he, hout₁, hnot_false, hcomp₁, hwf₁, ρ₁, hcoh₁, hsat₁⟩

/-- **Repaired `eliminateNot`** (Section 3.10, repairing `main.tex:1144`):
instead of passing `tryUnblockBool`'s conjoined `networkEqualities` into `eliminateNot` (which
negates them via De Morgan), unblock first, push negation *only* into `unblockedExpr`, and
conjoin `networkEqualities` *outside* the negation. -/
@[expose] noncomputable def eliminateNot (fuel : ℕ) (nsig : NetworkSig) :
    ℕ → Value → Ctx → Ctx × Value
  | 0, expr, ctx => (ctx, .not expr)
  | depth + 1, expr, ctx =>
    match expr with
    | .not x => (ctx, x)
    | .boolLit b => (ctx, .boolLit (!b))
    | .order op x y => (ctx, .order op.neg x y)
    | .eq x y => (ctx, .neq x y)
    | .neq x y => (ctx, .eq x y)
    | .forallV b env body => (ctx, .existsV b env (.not body))
    | .existsV b env body => (ctx, .forallV b env (.not body))
    | .vecEq xs ys => (ctx, .vecNeq xs ys)
    | .vecNeq xs ys => (ctx, .vecEq xs ys)
    | .or x y =>
        let (ctx₁, x') := eliminateNot fuel nsig depth x ctx
        let (ctx₂, y') := eliminateNot fuel nsig depth y ctx₁
        (ctx₂, .and x' y')
    | .and x y =>
        let (ctx₁, x') := eliminateNot fuel nsig depth x ctx
        let (ctx₂, y') := eliminateNot fuel nsig depth y ctx₁
        (ctx₂, .or x' y')
    | .ite c x y =>
        let (ctx₁, x') := eliminateNot fuel nsig depth x ctx
        let (ctx₂, y') := eliminateNot fuel nsig depth y ctx₁
        (ctx₂, .ite c x' y')
    | _ => by
        classical
        let (ctx₁, unblocked, eqs) := unblock fuel nsig false expr ctx
        exact if expr ≠ unblocked ∨ !eqs.isEmpty then
          let (ctx₂, negUnblocked) := eliminateNot fuel nsig depth unblocked ctx₁
          (ctx₂, conjoinValues negUnblocked eqs)
        else
          (ctx, .not expr)

/-- **Soundness of Repaired `eliminateNot`** (Section 3.10, repairing `main.tex:1144`):
for every well-typed boolean `Value` in a well-formed `Ctx` and every `fuel`/`depth`,
`eliminateNot` produces a well-typed boolean value in an extended well-formed context whose
extensions are total-coherent-extensible and equisatisfiable with `¬ denoteValue nets he ρ`. -/
theorem eliminateNot_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) (fuel : ℕ) :
    ∀ (depth : ℕ) (e : Value) (ctx : Ctx),
      ctx.WellFormed nsig →
      (he : TypingValue nsig ctx.boundVars e .bool) →
      let r := eliminateNot fuel nsig depth e ctx
      r.1.WellFormed nsig ∧
      ∃ (ext : CtxExt ctx r.1) (hres : TypingValue nsig r.1.boundVars r.2 .bool),
        (∀ (ρ : EnvVal ctx.boundVars), CtxCoherent nets ctx ρ →
          ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets r.1 ρ') ∧
        (∀ (ρ : EnvVal ctx.boundVars), CtxCoherent nets ctx ρ →
          (¬ denoteValue nets he ρ ↔
            ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets r.1 ρ' ∧
              denoteValue nets hres ρ')) := by
  intro depth
  induction depth with
  | zero =>
    intro e ctx hwf he
    dsimp only [eliminateNot]
    refine ⟨hwf, CtxExt.refl ctx, .not he,
      fun ρ hcoh => ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh⟩, fun ρ hcoh => ?_⟩
    constructor
    · intro h; exact ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh, by rw [denoteValue_not]; exact h⟩
    · rintro ⟨ρ', hrest, _, h'⟩
      rw [CtxExt.restrictVal_refl] at hrest; subst hrest
      rw [denoteValue_not] at h'; exact h'
  | succ depth ih =>
    intro e ctx hwf he
    have htriv : ∀ (v' : Value) (hv' : TypingValue nsig ctx.boundVars v' .bool),
        (∀ ρ, denoteValue nets hv' ρ ↔ ¬ denoteValue nets he ρ) →
        ctx.WellFormed nsig ∧
        ∃ (ext : CtxExt ctx ctx) (hres : TypingValue nsig ctx.boundVars v' .bool),
          (∀ ρ, CtxCoherent nets ctx ρ →
            ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx ρ') ∧
          (∀ ρ, CtxCoherent nets ctx ρ →
            (¬ denoteValue nets he ρ ↔
              ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets ctx ρ' ∧
                denoteValue nets hres ρ')) := by
      intro v' hv' hiff
      refine ⟨hwf, CtxExt.refl ctx, hv',
        fun ρ hcoh => ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh⟩, fun ρ hcoh => ?_⟩
      constructor
      · intro h; exact ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh, (hiff ρ).2 h⟩
      · rintro ⟨ρ', hrest, _, h'⟩
        rw [CtxExt.restrictVal_refl] at hrest; subst hrest; exact (hiff ρ').1 h'
    have hcatch :
        ∀ (r : Ctx × Value),
          r = (let (ctx₁, unblocked, eqs) := unblock fuel nsig false e ctx
            by
              classical
              exact if e ≠ unblocked ∨ !eqs.isEmpty then
                let (ctx₂, negUnblocked) := eliminateNot fuel nsig depth unblocked ctx₁
                (ctx₂, conjoinValues negUnblocked eqs)
              else (ctx, .not e)) →
          r.1.WellFormed nsig ∧
          ∃ (ext : CtxExt ctx r.1) (hres : TypingValue nsig r.1.boundVars r.2 .bool),
            (∀ (ρ : EnvVal ctx.boundVars), CtxCoherent nets ctx ρ →
              ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets r.1 ρ') ∧
            (∀ (ρ : EnvVal ctx.boundVars), CtxCoherent nets ctx ρ →
              (¬ denoteValue nets he ρ ↔
                ∃ ρ', ext.restrictVal ρ' = ρ ∧ CtxCoherent nets r.1 ρ' ∧
                  denoteValue nets hres ρ')) := by
      intro r hr
      by_cases hprog : e ≠ (unblock fuel nsig false e ctx).2.1 ∨
          !(unblock fuel nsig false e ctx).2.2.isEmpty
      · simp only [hprog, ↓reduceIte] at hr
        subst hr
        obtain ⟨wf₁, ext₁, hunb, heqs, hex₁, hag₁⟩ := unblock_sound nets fuel false e ctx hwf he
        obtain ⟨wf₂, ext₂, hneg, htot₂, ihu⟩ := ih _ _ wf₁ hunb
        let heqs₂ := heqs.weaken ext₂
        refine ⟨wf₂, ext₁.trans ext₂, conjoinValues_typing hneg heqs₂, ?_, ?_⟩
        · intro ρ₀ hcoh₀
          obtain ⟨ρ₁, hrest₁, hcoh₁, _⟩ := hex₁ ρ₀ hcoh₀
          obtain ⟨ρ₂, hrest₂, hcoh₂⟩ := htot₂ ρ₁ hcoh₁
          exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hrest₂, hrest₁], hcoh₂⟩
        · intro ρ₀ hcoh₀
          constructor
          · intro hne
            obtain ⟨ρ₁, hrest₁, hcoh₁, hsat₁⟩ := hex₁ ρ₀ hcoh₀
            have hnunb : ¬ denoteValue nets hunb ρ₁ := by
              rw [hag₁ ρ₀ ρ₁ hrest₁ hcoh₁ hsat₁]; exact hne
            obtain ⟨ρ₂, hrest₂, hcoh₂, hnegsat⟩ := (ihu ρ₁ hcoh₁).1 hnunb
            refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hrest₂, hrest₁], hcoh₂,
              (denoteValue_conjoinValues nets hneg heqs₂ ρ₂).2 ⟨hnegsat, ?_⟩⟩
            rw [denoteBoolList_weaken, hrest₂]
            exact hsat₁
          · rintro ⟨ρ₂, hrest, hcoh₂, hconj⟩
            obtain ⟨hnegsat, hsat₂⟩ := (denoteValue_conjoinValues nets hneg heqs₂ ρ₂).1 hconj
            set ρ₁ := ext₂.restrictVal ρ₂
            have hrest₁ : ext₁.restrictVal ρ₁ = ρ₀ := by
              rw [← CtxExt.restrictVal_trans]; exact hrest
            have hcoh₁ : CtxCoherent nets _ ρ₁ := hcoh₂.restrict ext₂
            have hsat₁ : denoteBoolList nets heqs ρ₁ :=
              (denoteBoolList_weaken nets ext₂ heqs ρ₂).1 hsat₂
            have hnunb : ¬ denoteValue nets hunb ρ₁ := (ihu ρ₁ hcoh₁).2 ⟨ρ₂, rfl, hcoh₂, hnegsat⟩
            rw [hag₁ ρ₀ ρ₁ hrest₁ hcoh₁ hsat₁] at hnunb
            exact hnunb
      · simp only [hprog, ↓reduceIte] at hr
        subst hr
        exact htriv (.not e) (.not he) (fun _ => by simp)
    cases he with
    | not hx =>
      dsimp only [eliminateNot]
      exact htriv _ hx (fun _ => by simp)
    | boolLit b =>
      dsimp only [eliminateNot]
      exact htriv _ (.boolLit (!b)) (fun _ => by cases b <;> simp)
    | order op hx hy =>
      dsimp only [eliminateNot]
      exact htriv _ (.order op.neg hx hy) (fun _ => by simp [OrderOp.eval_neg_iff])
    | eq hx hy => dsimp only [eliminateNot]; exact htriv _ (.neq hx hy) (fun _ => by simp)
    | neq hx hy => dsimp only [eliminateNot]; exact htriv _ (.eq hx hy) (fun _ => by simp)
    | forallV henv hbody =>
      dsimp only [eliminateNot]
      exact htriv _ (.existsV henv (.not hbody)) (fun _ => by
        rw [denoteValue_existsV, denoteValue_forallV]
        simp only [denoteExpr_not, not_forall])
    | existsV henv hbody =>
      dsimp only [eliminateNot]
      exact htriv _ (.forallV henv (.not hbody)) (fun _ => by
        rw [denoteValue_forallV, denoteValue_existsV]
        simp only [denoteExpr_not, not_exists])
    | vecEq hxs hys => dsimp only [eliminateNot]; exact htriv _ (.vecNeq hxs hys) (fun _ => by simp)
    | vecNeq hxs hys => dsimp only [eliminateNot]; exact htriv _ (.vecEq hxs hys) (fun _ => by simp)
    | or hx hy =>
      dsimp only [eliminateNot]
      obtain ⟨wf₁, ext₁, hx', htot₁, ihx⟩ := ih _ ctx hwf hx
      obtain ⟨wf₂, ext₂, hy', htot₂, ihy⟩ := ih _ _ wf₁ (ext₁.weakenTyping hy)
      refine ⟨wf₂, ext₁.trans ext₂, .and (ext₂.weakenTyping hx') hy', ?_, ?_⟩
      · intro ρ₀ hcoh₀
        obtain ⟨ρ₁, hrest₁, hcoh₁⟩ := htot₁ ρ₀ hcoh₀
        obtain ⟨ρ₂, hrest₂, hcoh₂⟩ := htot₂ ρ₁ hcoh₁
        exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hrest₂, hrest₁], hcoh₂⟩
      · intro ρ₀ hcoh₀
        simp only [denoteValue_or, not_or]
        constructor
        · rintro ⟨hnx, hny⟩
          obtain ⟨ρ₁, hrest₁, hcoh₁, hx'sat⟩ := (ihx ρ₀ hcoh₀).1 hnx
          have hny₁ : ¬ denoteValue nets (ext₁.weakenTyping hy) ρ₁ := by
            rw [ext₁.denoteValue_weaken nets hy ρ₁, hrest₁]; exact hny
          obtain ⟨ρ₂, hrest₂, hcoh₂, hy'sat⟩ := (ihy ρ₁ hcoh₁).1 hny₁
          refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hrest₂, hrest₁], hcoh₂, ?_⟩
          simp only [denoteValue_and, ext₂.denoteValue_weaken nets hx' ρ₂, hrest₂]
          exact ⟨hx'sat, hy'sat⟩
        · rintro ⟨ρ₂, hrest, hcoh₂, hand⟩
          simp only [denoteValue_and, ext₂.denoteValue_weaken nets hx' ρ₂] at hand
          set ρ₁ := ext₂.restrictVal ρ₂
          have hrest₁ : ext₁.restrictVal ρ₁ = ρ₀ := by
            rw [← CtxExt.restrictVal_trans]; exact hrest
          have hcoh₁ : CtxCoherent nets _ ρ₁ := hcoh₂.restrict ext₂
          have hnx := (ihx ρ₀ hcoh₀).2 ⟨ρ₁, hrest₁, hcoh₁, hand.1⟩
          have hny₁ := (ihy ρ₁ hcoh₁).2 ⟨ρ₂, rfl, hcoh₂, hand.2⟩
          rw [ext₁.denoteValue_weaken nets hy ρ₁, hrest₁] at hny₁
          exact ⟨hnx, hny₁⟩
    | and hx hy =>
      dsimp only [eliminateNot]
      obtain ⟨wf₁, ext₁, hx', htot₁, ihx⟩ := ih _ ctx hwf hx
      obtain ⟨wf₂, ext₂, hy', htot₂, ihy⟩ := ih _ _ wf₁ (ext₁.weakenTyping hy)
      refine ⟨wf₂, ext₁.trans ext₂, .or (ext₂.weakenTyping hx') hy', ?_, ?_⟩
      · intro ρ₀ hcoh₀
        obtain ⟨ρ₁, hrest₁, hcoh₁⟩ := htot₁ ρ₀ hcoh₀
        obtain ⟨ρ₂, hrest₂, hcoh₂⟩ := htot₂ ρ₁ hcoh₁
        exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hrest₂, hrest₁], hcoh₂⟩
      · intro ρ₀ hcoh₀
        simp only [denoteValue_and, not_and_or]
        constructor
        · rintro (hnx | hny)
          · obtain ⟨ρ₁, hrest₁, hcoh₁, hx'sat⟩ := (ihx ρ₀ hcoh₀).1 hnx
            obtain ⟨ρ₂, hrest₂, hcoh₂⟩ := htot₂ ρ₁ hcoh₁
            refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hrest₂, hrest₁], hcoh₂, ?_⟩
            rw [denoteValue_or]
            left
            rw [ext₂.denoteValue_weaken nets hx' ρ₂, hrest₂]
            exact hx'sat
          · obtain ⟨ρ₁, hrest₁, hcoh₁⟩ := htot₁ ρ₀ hcoh₀
            have hny₁ : ¬ denoteValue nets (ext₁.weakenTyping hy) ρ₁ := by
              rw [ext₁.denoteValue_weaken nets hy ρ₁, hrest₁]; exact hny
            obtain ⟨ρ₂, hrest₂, hcoh₂, hy'sat⟩ := (ihy ρ₁ hcoh₁).1 hny₁
            refine ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hrest₂, hrest₁], hcoh₂, ?_⟩
            rw [denoteValue_or]
            exact Or.inr hy'sat
        · rintro ⟨ρ₂, hrest, hcoh₂, hor⟩
          simp only [denoteValue_or, ext₂.denoteValue_weaken nets hx' ρ₂] at hor
          set ρ₁ := ext₂.restrictVal ρ₂
          have hrest₁ : ext₁.restrictVal ρ₁ = ρ₀ := by
            rw [← CtxExt.restrictVal_trans]; exact hrest
          have hcoh₁ : CtxCoherent nets _ ρ₁ := hcoh₂.restrict ext₂
          rcases hor with hx'sat | hy'sat
          · exact Or.inl ((ihx ρ₀ hcoh₀).2 ⟨ρ₁, hrest₁, hcoh₁, hx'sat⟩)
          · have hny₁ := (ihy ρ₁ hcoh₁).2 ⟨ρ₂, rfl, hcoh₂, hy'sat⟩
            rw [ext₁.denoteValue_weaken nets hy ρ₁, hrest₁] at hny₁
            exact Or.inr hny₁
    | ite hc hx hy =>
      dsimp only [eliminateNot]
      obtain ⟨wf₁, ext₁, hx', htot₁, ihx⟩ := ih _ ctx hwf hx
      obtain ⟨wf₂, ext₂, hy', htot₂, ihy⟩ := ih _ _ wf₁ (ext₁.weakenTyping hy)
      let ext := ext₁.trans ext₂
      refine ⟨wf₂, ext, .ite (ext.weakenTyping hc) (ext₂.weakenTyping hx') hy', ?_, ?_⟩
      · intro ρ₀ hcoh₀
        obtain ⟨ρ₁, hrest₁, hcoh₁⟩ := htot₁ ρ₀ hcoh₀
        obtain ⟨ρ₂, hrest₂, hcoh₂⟩ := htot₂ ρ₁ hcoh₁
        exact ⟨ρ₂, by rw [CtxExt.restrictVal_trans, hrest₂, hrest₁], hcoh₂⟩
      · intro ρ₀ hcoh₀
        simp only [denoteValue_ite]
        by_cases hcv : denoteValue nets hc ρ₀
        · simp only [hcv, ↓reduceIte]
          constructor
          · intro hnx
            obtain ⟨ρ₁, hrest₁, hcoh₁, hx'sat⟩ := (ihx ρ₀ hcoh₀).1 hnx
            obtain ⟨ρ₂, hrest₂, hcoh₂⟩ := htot₂ ρ₁ hcoh₁
            have hrest : ext.restrictVal ρ₂ = ρ₀ := by
              rw [CtxExt.restrictVal_trans, hrest₂, hrest₁]
            refine ⟨ρ₂, hrest, hcoh₂, ?_⟩
            simp only [ext.denoteValue_weaken nets hc ρ₂, hrest, hcv, ↓reduceIte,
              ext₂.denoteValue_weaken nets hx' ρ₂, hrest₂]
            exact hx'sat
          · rintro ⟨ρ₂, hrest, hcoh₂, hite⟩
            simp only [ext.denoteValue_weaken nets hc ρ₂, hrest, hcv, ↓reduceIte,
              ext₂.denoteValue_weaken nets hx' ρ₂] at hite
            set ρ₁ := ext₂.restrictVal ρ₂
            have hrest₁ : ext₁.restrictVal ρ₁ = ρ₀ := by
              rw [← CtxExt.restrictVal_trans]; exact hrest
            exact (ihx ρ₀ hcoh₀).2 ⟨ρ₁, hrest₁, hcoh₂.restrict ext₂, hite⟩
        · simp only [hcv, ↓reduceIte]
          constructor
          · intro hny
            obtain ⟨ρ₁, hrest₁, hcoh₁⟩ := htot₁ ρ₀ hcoh₀
            have hny₁ : ¬ denoteValue nets (ext₁.weakenTyping hy) ρ₁ := by
              rw [ext₁.denoteValue_weaken nets hy ρ₁, hrest₁]; exact hny
            obtain ⟨ρ₂, hrest₂, hcoh₂, hy'sat⟩ := (ihy ρ₁ hcoh₁).1 hny₁
            have hrest : ext.restrictVal ρ₂ = ρ₀ := by
              rw [CtxExt.restrictVal_trans, hrest₂, hrest₁]
            refine ⟨ρ₂, hrest, hcoh₂, ?_⟩
            simp only [ext.denoteValue_weaken nets hc ρ₂, hrest, hcv, ↓reduceIte]
            exact hy'sat
          · rintro ⟨ρ₂, hrest, hcoh₂, hite⟩
            simp only [ext.denoteValue_weaken nets hc ρ₂, hrest, hcv, ↓reduceIte] at hite
            set ρ₁ := ext₂.restrictVal ρ₂
            have hrest₁ : ext₁.restrictVal ρ₁ = ρ₀ := by
              rw [← CtxExt.restrictVal_trans]; exact hrest
            have hny₁ := (ihy ρ₁ (hcoh₂.restrict ext₂)).2 ⟨ρ₂, rfl, hcoh₂, hite⟩
            rw [ext₁.denoteValue_weaken nets hy ρ₁, hrest₁] at hny₁
            exact hny₁
    | var _ _ => exact hcatch _ rfl
    | «at» _ _ => exact hcatch _ rfl
    | fold _ _ _ => exact hcatch _ rfl

/-- Sharpness verification of the repaired `eliminateNot` on the exact counterexample of
`eliminateNotLiteral_unsound_counterexample`: the repaired algorithm produces an unsatisfiable
boolean formula matching the true value `False` under every `CtxCoherent` valuation. -/
theorem eliminateNot_counterexample_repaired :
    let nsig : NetworkSig := fun id => if id = 0 then some (1, 1) else none
    let nets : NetworkInterp nsig :=
      { eval := fun id m n hsig _ =>
          match id, m, n, hsig with
          | 0, 1, 1, _ => fun _ => (1 : ℝ)
          | _ + 1, _, _, hsig => by simp [nsig] at hsig }
    let stepFn : Value := .lam ⟨"a", .real⟩ []
      (.lam ⟨"r", .bool⟩ (.and (.order .ge (.var 0) (.realLit 0)) (.var 1)))
    let e : Value := .fold stepFn (.boolLit true) (.netApp 0 (.vecLit [.realLit 0]))
    let res := eliminateNot 10 nsig 5 e Ctx.empty
    ∃ (hout : TypingValue nsig res.1.boundVars res.2 .bool),
      res.1.WellFormed nsig ∧
      ∀ (ρ' : EnvVal res.1.boundVars), CtxCoherent nets res.1 ρ' → ¬ denoteValue nets hout ρ' := by
  intro nsig nets stepFn e res
  let hstep : TypingValue nsig [] stepFn (.fn .real (.fn .bool .bool)) :=
    .lam .nil (.lam (.and (.order .ge (.var (by rfl)) (.realLit 0)) (.var (by rfl))))
  let he : TypingValue nsig [] e .bool :=
    .fold hstep (.boolLit true) (.netApp (by rfl) (.vecLit (.cons (.realLit 0) .nil)))
  obtain ⟨hwf, ext, hout, _, heq⟩ :=
    eliminateNot_sound nets 10 5 e Ctx.empty (Ctx.empty_wellFormed nsig) he
  refine ⟨hout, hwf, fun ρ' hcoh' hsat => ?_⟩
  have hρ0 : ext.restrictVal ρ' = (Ctx.empty_boundVars.symm ▸ EnvVal.empty) := by
    funext l hl; rw [Ctx.empty_boundVars] at hl; exact (Nat.not_lt_zero _ hl).elim
  have hne : ¬ denoteValue nets he (Ctx.empty_boundVars.symm ▸ EnvVal.empty) :=
    (heq (Ctx.empty_boundVars.symm ▸ EnvVal.empty) (CtxCoherent.empty nets)).2
      ⟨ρ', hρ0, hcoh', hsat⟩
  apply hne
  change denoteValue nets
    (.fold hstep (.boolLit true) (.netApp (by rfl) (.vecLit (.cons (.realLit 0) .nil))))
    EnvVal.empty
  rw [denoteValue_fold, denoteValue_lam, denoteValue_netApp, denoteValue_boolLit]
  simp only [denoteExpr, denoteEnv_nil, Fin.foldr_succ, Fin.foldr_zero, OrderOp.eval_ge, nets]
  refine ⟨by rw [EnvVal.get_snoc_of_lt _ _ (by rfl), EnvVal.get_snoc_self]; norm_num,
    by rw [EnvVal.get_snoc_self]; trivial⟩

/-- `elimNetworkApplication` mutates the context only via a `CtxStep`. -/
theorem elimNetworkApplication_ctxStep (nsig : NetworkSig) (nid : NetworkId) (arg : Value)
    (ctx : Ctx) : CtxStep nsig ctx (elimNetworkApplication nsig nid arg ctx).1 := by
  dsimp only [elimNetworkApplication]
  cases h : nsig nid with
  | none => exact .refl ctx
  | some p => exact CtxStep.addNetworkApp ctx nid p.1 p.2 h

/-- `liftIf` preserves `CtxStep` whenever its base function does. -/
theorem liftIf_ctxStep {nsig : NetworkSig} (f : Value → Ctx → Ctx × Value × List Value)
    (hf : ∀ v c, CtxStep nsig c (f v c).1) :
    ∀ (v : Value) (c : Ctx), CtxStep nsig c (liftIf f v c).1
  | .ite _ x y, c => (liftIf_ctxStep f hf x c).trans (liftIf_ctxStep f hf y _)
  | .var _ _, c | .boolLit _, c | .not _, c | .and _ _, c | .or _ _, c | .eq _ _, c
  | .neq _ _, c | .order _ _ _, c | .forallV _ _ _, c | .existsV _ _ _, c | .realLit _, c
  | .add _ _, c | .mul _ _, c | .indexLit _, c | .vecLit _, c | .at _ _, c | .vecEq _ _, c
  | .vecNeq _ _, c | .vecAdd _ _, c | .map _ _, c | .fold _ _ _, c | .netApp _ _, c
  | .lam _ _ _, c => hf _ c

/-- Every recursive call of `unblock` transforms `ctx` by a `CtxStep`. -/
theorem unblock_ctxStep (fuel : ℕ) (nsig : NetworkSig) (unblockVec : Bool) :
    ∀ (e : Value) (ctx : Ctx), CtxStep nsig ctx (unblock fuel nsig unblockVec e ctx).1
  | .var _ [], ctx | .var _ (_ :: _), ctx
  | .boolLit _, ctx | .and _ _, ctx | .or _ _, ctx | .not _, ctx | .ite _ _ _, ctx
  | .forallV _ _ _, ctx | .existsV _ _ _, ctx | .lam _ _ _, ctx | .realLit _, ctx
  | .indexLit _, ctx | .vecLit _, ctx => .refl ctx
  | .netApp nid arg, ctx => (unblock_ctxStep fuel nsig true arg ctx).trans
      (liftIf_ctxStep _ (fun e c => elimNetworkApplication_ctxStep nsig nid e c) _ _)
  | .vecAdd x y, ctx | .vecEq x y, ctx | .vecNeq x y, ctx =>
      ((unblock_ctxStep fuel nsig true x ctx).trans (unblock_ctxStep fuel nsig true y _)).trans
        (liftIf_ctxStep _ (fun _ _ => liftIf_ctxStep _ (fun _ c => .refl c) _ _) _ _)
  | .add x y, ctx | .mul x y, ctx | .eq x y, ctx | .neq x y, ctx | .order _ x y, ctx
  | .at x y, ctx =>
      ((unblock_ctxStep fuel nsig false x ctx).trans (unblock_ctxStep fuel nsig false y _)).trans
        (liftIf_ctxStep _ (fun _ _ => liftIf_ctxStep _ (fun _ c => .refl c) _ _) _ _)
  | .map _ xs, ctx | .fold _ _ xs, ctx =>
      (unblock_ctxStep fuel nsig false xs ctx).trans (liftIf_ctxStep _ (fun _ c => .refl c) _ _)

/-- Every call of `eliminateNot` transforms `ctx` by a `CtxStep`. -/
theorem eliminateNot_ctxStep (fuel : ℕ) (nsig : NetworkSig) :
    ∀ (depth : ℕ) (e : Value) (ctx : Ctx), CtxStep nsig ctx (eliminateNot fuel nsig depth e ctx).1
  | 0, _, ctx => .refl ctx
  | depth + 1, e, ctx => by
    cases e with
    | or x y | and x y | ite _ x y =>
      exact (eliminateNot_ctxStep fuel nsig depth x ctx).trans
        (eliminateNot_ctxStep fuel nsig depth y _)
    | not _ | boolLit _ | order _ _ _ | eq _ _ | neq _ _ | forallV _ _ _ | existsV _ _ _
    | vecEq _ _ | vecNeq _ _ => exact .refl ctx
    | _ =>
      dsimp only [eliminateNot]; split_ifs
      · exact (unblock_ctxStep fuel nsig false _ ctx).trans
          (eliminateNot_ctxStep fuel nsig depth _ _)
      · exact .refl ctx

end Papers.arxiv_2402_01353

