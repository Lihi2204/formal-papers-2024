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

public import Papers.arxiv_2402_01353.Blocking

/-!
# Context Weakening, Monotonic Extensions, and Compositional Unblocking Soundness

This module provides the typed context-extension and coherence infrastructure shared by WHNF
evaluation (`Eval.lean`), unblocking (`Unblocking.lean`), and top-level compilation
(`Compiler.lean`) for `arXiv:2402.01353`:
- Context weakening (`TypingValue.weaken`, `denoteValue_weaken`);
- Monotonic context extensions (`CtxExt`) and contravariant valuation restriction;
- Typed coherent valuations (`CtxCoherent`) directly on `EnvVal ctx.boundVars`, with sound
  extension lemmas for `Ctx.addRealVar` and `Ctx.addVectorVar`;
- Typed writer-equality lists (`BoolListTyping`, `denoteBoolList`, `conjoinValues`) and the
  compositional two-part soundness predicate `TransformSound`.

## Main definitions

* `TypingValue.weaken`, `CtxExt`, `CtxCoherent`.
* `BoolListTyping`, `denoteBoolList`, `conjoinValues`, `TransformSound`.

## Main results

* `denoteValue_weaken`, `CtxExt.denoteValue_weaken`: context weakening preserves denotation.
* `CtxCoherent.addRealVar`, `CtxCoherent.addVectorVar`: adding fresh variables preserves
  coherence.
* `TransformSound.refl`, `TransformSound.comp`, `TransformSound.bool_equisat`: compositional
  equisatisfiability of writer-monadic transformations.
-/

public section

namespace Papers.arxiv_2402_01353

/-! ### Weakening for `TypingValue`, `SpineTyping`, `EnvTyping`, and `VecTyping` -/

mutual
  /-- Weaken a `TypingValue` derivation by appending suffix `Δ'` to the context `Δ`. -/
  def TypingValue.weaken {nsig : NetworkSig} {Δ : TyCtx} (Δ' : TyCtx) :
      {v : Value} → {τ : Ty} → TypingValue nsig Δ v τ → TypingValue nsig (Δ ++ Δ') v τ
    | _, _, .lam henv hbody => .lam (henv.weaken Δ') hbody
    | _, _, .var hget hsp => .var (list_getElem?_append_of_some hget) (hsp.weaken Δ')
    | _, _, .realLit r => .realLit r
    | _, _, .add h₁ h₂ => .add (h₁.weaken Δ') (h₂.weaken Δ')
    | _, _, .mul h₁ h₂ => .mul (h₁.weaken Δ') (h₂.weaken Δ')
    | _, _, .boolLit b => .boolLit b
    | _, _, .not h => .not (h.weaken Δ')
    | _, _, .and h₁ h₂ => .and (h₁.weaken Δ') (h₂.weaken Δ')
    | _, _, .or h₁ h₂ => .or (h₁.weaken Δ') (h₂.weaken Δ')
    | _, _, .eq h₁ h₂ => .eq (h₁.weaken Δ') (h₂.weaken Δ')
    | _, _, .neq h₁ h₂ => .neq (h₁.weaken Δ') (h₂.weaken Δ')
    | _, _, .order op h₁ h₂ => .order op (h₁.weaken Δ') (h₂.weaken Δ')
    | _, _, .ite hc ht hf => .ite (hc.weaken Δ') (ht.weaken Δ') (hf.weaken Δ')
    | _, _, .forallV henv hbody => .forallV (henv.weaken Δ') hbody
    | _, _, .existsV henv hbody => .existsV (henv.weaken Δ') hbody
    | _, _, .indexLit hi => .indexLit hi
    | _, _, .vecLit hvs => .vecLit (hvs.weaken Δ')
    | _, _, .at hxs hi => .at (hxs.weaken Δ') (hi.weaken Δ')
    | _, _, .vecEq hxs hys => .vecEq (hxs.weaken Δ') (hys.weaken Δ')
    | _, _, .vecNeq hxs hys => .vecNeq (hxs.weaken Δ') (hys.weaken Δ')
    | _, _, .vecAdd hxs hys => .vecAdd (hxs.weaken Δ') (hys.weaken Δ')
    | _, _, .map hf hxs => .map (hf.weaken Δ') (hxs.weaken Δ')
    | _, _, .fold hf hinit hxs => .fold (hf.weaken Δ') (hinit.weaken Δ') (hxs.weaken Δ')
    | _, _, .netApp hsig harg => .netApp hsig (harg.weaken Δ')

  /-- Weaken a `SpineTyping` derivation by appending suffix `Δ'`. -/
  def SpineTyping.weaken {nsig : NetworkSig} {Δ : TyCtx} (Δ' : TyCtx) :
      {τ₀ τ : Ty} → {sp : List Value} →
      SpineTyping nsig Δ τ₀ sp τ → SpineTyping nsig (Δ ++ Δ') τ₀ sp τ
    | _, _, _, .nil => .nil
    | _, _, _, .cons ha hsp => .cons (ha.weaken Δ') (hsp.weaken Δ')

  /-- Weaken an `EnvTyping` derivation by appending suffix `Δ'`. -/
  def EnvTyping.weaken {nsig : NetworkSig} {Δ : TyCtx} (Δ' : TyCtx) :
      {env : Env} → {Γ : TyCtx} → EnvTyping nsig Δ env Γ → EnvTyping nsig (Δ ++ Δ') env Γ
    | _, _, .nil => .nil
    | _, _, .snoc henv hv => .snoc (henv.weaken Δ') (hv.weaken Δ')

  /-- Weaken a `VecTyping` derivation by appending suffix `Δ'`. -/
  def VecTyping.weaken {nsig : NetworkSig} {Δ : TyCtx} (Δ' : TyCtx) :
      {τ : Ty} → {n : ℕ} → {vs : List Value} →
      VecTyping nsig Δ τ n vs → VecTyping nsig (Δ ++ Δ') τ n vs
    | _, _, _, .nil => .nil
    | _, _, _, .cons hv hvs => .cons (hv.weaken Δ') (hvs.weaken Δ')
end

mutual
  /-- Weakening a `TypingValue` derivation preserves denotation under valuation restriction. -/
  theorem denoteValue_weaken {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ Δ' : TyCtx} :
      {v : Value} → {τ : Ty} → (hv : TypingValue nsig Δ v τ) → (ρ : EnvVal (Δ ++ Δ')) →
      denoteValue nets (hv.weaken Δ') ρ = denoteValue nets hv ρ.restrict
    | _, _, .lam henv _, ρ => by
      simp only [TypingValue.weaken, denoteValue_lam, denoteEnv_weaken nets henv ρ]
    | _, _, .var hget hsp, ρ => by
      simp only [TypingValue.weaken, denoteValue_var]
      rw [EnvVal.get_restrict ρ hget (list_getElem?_append_of_some hget)]
      exact denoteSpine_weaken nets hsp ρ (ρ.get (list_getElem?_append_of_some hget))
    | _, _, .realLit _, _ => by simp [TypingValue.weaken]
    | _, _, .add h₁ h₂, ρ => by
      simp only [TypingValue.weaken, denoteValue_add, denoteValue_weaken nets h₁ ρ,
        denoteValue_weaken nets h₂ ρ]
    | _, _, .mul h₁ h₂, ρ => by
      simp only [TypingValue.weaken, denoteValue_mul, denoteValue_weaken nets h₁ ρ,
        denoteValue_weaken nets h₂ ρ]
    | _, _, .boolLit _, _ => by simp [TypingValue.weaken]
    | _, _, .not h, ρ => by
      simp only [TypingValue.weaken, denoteValue_not, denoteValue_weaken nets h ρ]
    | _, _, .and h₁ h₂, ρ => by
      simp only [TypingValue.weaken, denoteValue_and, denoteValue_weaken nets h₁ ρ,
        denoteValue_weaken nets h₂ ρ]
    | _, _, .or h₁ h₂, ρ => by
      simp only [TypingValue.weaken, denoteValue_or, denoteValue_weaken nets h₁ ρ,
        denoteValue_weaken nets h₂ ρ]
    | _, _, .eq h₁ h₂, ρ => by
      simp only [TypingValue.weaken, denoteValue_eq, denoteValue_weaken nets h₁ ρ,
        denoteValue_weaken nets h₂ ρ]
    | _, _, .neq h₁ h₂, ρ => by
      simp only [TypingValue.weaken, denoteValue_neq, denoteValue_weaken nets h₁ ρ,
        denoteValue_weaken nets h₂ ρ]
    | _, _, .order _ h₁ h₂, ρ => by
      simp only [TypingValue.weaken, denoteValue_order, denoteValue_weaken nets h₁ ρ,
        denoteValue_weaken nets h₂ ρ]
    | _, _, .ite hc ht hf, ρ => by
      simp only [TypingValue.weaken, denoteValue_ite]
      rw [denoteValue_weaken nets hc ρ, denoteValue_weaken nets ht ρ, denoteValue_weaken nets hf ρ]
    | _, _, .forallV henv _, ρ => by
      simp only [TypingValue.weaken, denoteValue_forallV, denoteEnv_weaken nets henv ρ]
    | _, _, .existsV henv _, ρ => by
      simp only [TypingValue.weaken, denoteValue_existsV, denoteEnv_weaken nets henv ρ]
    | _, _, .indexLit _, _ => by simp [TypingValue.weaken]
    | _, _, .vecLit hvs, ρ => by
      simp only [TypingValue.weaken, denoteValue_vecLit, denoteVec_weaken nets hvs ρ]
    | _, _, .at hxs hi, ρ => by
      simp only [TypingValue.weaken, denoteValue_at, denoteValue_weaken nets hxs ρ,
        denoteValue_weaken nets hi ρ]
    | _, _, .vecEq hxs hys, ρ => by
      simp only [TypingValue.weaken, denoteValue_vecEq, denoteValue_weaken nets hxs ρ,
        denoteValue_weaken nets hys ρ]
    | _, _, .vecNeq hxs hys, ρ => by
      simp only [TypingValue.weaken, denoteValue_vecNeq, denoteValue_weaken nets hxs ρ,
        denoteValue_weaken nets hys ρ]
    | _, _, .vecAdd hxs hys, ρ => by
      simp only [TypingValue.weaken, denoteValue_vecAdd, denoteValue_weaken nets hxs ρ,
        denoteValue_weaken nets hys ρ]
    | _, _, .map hf hxs, ρ => by
      simp only [TypingValue.weaken, denoteValue_map, denoteValue_weaken nets hf ρ,
        denoteValue_weaken nets hxs ρ]
    | _, _, .fold hf hinit hxs, ρ => by
      simp only [TypingValue.weaken, denoteValue_fold, denoteValue_weaken nets hf ρ,
        denoteValue_weaken nets hinit ρ, denoteValue_weaken nets hxs ρ]
    | _, _, .netApp _ harg, ρ => by
      simp only [TypingValue.weaken, denoteValue_netApp, denoteValue_weaken nets harg ρ]

  /-- Weakening a `SpineTyping` derivation preserves denotation under restriction. -/
  theorem denoteSpine_weaken {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ Δ' : TyCtx} :
      {τ₀ τ : Ty} → {sp : List Value} → (hsp : SpineTyping nsig Δ τ₀ sp τ) →
      (ρ : EnvVal (Δ ++ Δ')) → (f : τ₀.Denote) →
      denoteSpine nets (hsp.weaken Δ') ρ f = denoteSpine nets hsp ρ.restrict f
    | _, _, _, .nil, _, _ => by simp [SpineTyping.weaken]
    | _, _, _, .cons ha hsp, ρ, f => by
      simp only [SpineTyping.weaken, denoteSpine_cons, denoteValue_weaken nets ha ρ]
      exact denoteSpine_weaken nets hsp ρ (f (denoteValue nets ha ρ.restrict))

  /-- Weakening an `EnvTyping` derivation preserves denotation under restriction. -/
  theorem denoteEnv_weaken {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ Δ' : TyCtx} :
      {env : Env} → {Γ : TyCtx} → (henv : EnvTyping nsig Δ env Γ) → (ρ : EnvVal (Δ ++ Δ')) →
      denoteEnv nets (henv.weaken Δ') ρ = denoteEnv nets henv ρ.restrict
    | _, _, .nil, _ => by simp [EnvTyping.weaken]
    | _, _, .snoc henv hv, ρ => by
      simp only [EnvTyping.weaken, denoteEnv_snoc, denoteEnv_weaken nets henv ρ,
        denoteValue_weaken nets hv ρ]

  /-- Weakening a `VecTyping` derivation preserves denotation under restriction. -/
  theorem denoteVec_weaken {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ Δ' : TyCtx} :
      {τ : Ty} → {n : ℕ} → {vs : List Value} → (hvs : VecTyping nsig Δ τ n vs) →
      (ρ : EnvVal (Δ ++ Δ')) →
      denoteVec nets (hvs.weaken Δ') ρ = denoteVec nets hvs ρ.restrict
    | _, _, _, .nil, _ => by simp [VecTyping.weaken]
    | _, _, _, .cons hv hvs, ρ => by
      simp only [VecTyping.weaken, denoteVec_cons, denoteValue_weaken nets hv ρ,
        denoteVec_weaken nets hvs ρ]
end

/-! ### Monotonic Context Extensions (`CtxExt`) and Typed Coherence (`CtxCoherent`) -/

/-- Monotonic extension witness between two compiler contexts `ctx₁` and `ctx₂`. -/
structure CtxExt (ctx₁ ctx₂ : Ctx) : Type where
  /-- Newly appended variable types in `ctx₂.boundVars`. -/
  suffix : TyCtx
  /-- `ctx₂.boundVars` extends `ctx₁.boundVars` on the right by `suffix`. -/
  boundVars_eq : ctx₂.boundVars = ctx₁.boundVars ++ suffix
  /-- All vector-variable registrations from `ctx₁` persist in `ctx₂`. -/
  vectorVars_sub : ∀ p ∈ ctx₁.vectorVars, p ∈ ctx₂.vectorVars
  /-- All network-application records from `ctx₁` persist in `ctx₂`. -/
  networkApps_sub : ∀ r ∈ ctx₁.networkApps, r ∈ ctx₂.networkApps

/-- Reflexive context extension. -/
def CtxExt.refl (ctx : Ctx) : CtxExt ctx ctx where
  suffix := []
  boundVars_eq := (List.append_nil _).symm
  vectorVars_sub := fun _ h => h
  networkApps_sub := fun _ h => h

/-- Transitive composition of context extensions. -/
def CtxExt.trans {ctx₁ ctx₂ ctx₃ : Ctx} (e₁ : CtxExt ctx₁ ctx₂) (e₂ : CtxExt ctx₂ ctx₃) :
    CtxExt ctx₁ ctx₃ where
  suffix := e₁.suffix ++ e₂.suffix
  boundVars_eq := by rw [e₂.boundVars_eq, e₁.boundVars_eq, List.append_assoc]
  vectorVars_sub := fun p hp => e₂.vectorVars_sub p (e₁.vectorVars_sub p hp)
  networkApps_sub := fun r hr => e₂.networkApps_sub r (e₁.networkApps_sub r hr)

/-- Restrict a valuation on `ctx₂.boundVars` along a context extension `CtxExt ctx₁ ctx₂`. -/
def CtxExt.restrictVal {ctx₁ ctx₂ : Ctx} (e : CtxExt ctx₁ ctx₂) (ρ₂ : EnvVal ctx₂.boundVars) :
    EnvVal ctx₁.boundVars :=
  (e.boundVars_eq ▸ ρ₂).restrict

/-- Weaken a `TypingValue` along a context extension `CtxExt ctx₁ ctx₂`. -/
def CtxExt.weakenTyping {nsig : NetworkSig} {ctx₁ ctx₂ : Ctx} (e : CtxExt ctx₁ ctx₂)
    {v : Value} {τ : Ty} (hv : TypingValue nsig ctx₁.boundVars v τ) :
    TypingValue nsig ctx₂.boundVars v τ :=
  e.boundVars_eq.symm ▸ hv.weaken e.suffix

/-- Transporting a valuation across an equality of contexts commutes with `EnvVal.get`. -/
theorem envVal_get_cast {Δ₁ Δ₂ : TyCtx} (heq : Δ₁ = Δ₂) (ρ : EnvVal Δ₁) {l : ℕ} {τ : Ty}
    (h₁ : Δ₁[l]? = some τ) (h₂ : Δ₂[l]? = some τ) :
    (heq ▸ ρ).get h₂ = ρ.get h₁ := by
  subst heq
  rfl

/-- Transporting a `TypingValue` across a context equality commutes with `denoteValue`. -/
theorem denoteValue_cast {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {Δ₁ Δ₂ : TyCtx} (heq : Δ₁ = Δ₂) {v : Value} {τ : Ty}
    (hv : TypingValue nsig Δ₁ v τ) (ρ : EnvVal Δ₂) :
    denoteValue nets (heq ▸ hv) ρ = denoteValue nets hv (heq.symm ▸ ρ) := by
  subst heq
  rfl

/-- Looking up a level in `e.restrictVal ρ₂` agrees with looking it up in `ρ₂`. -/
theorem CtxExt.get_restrictVal {ctx₁ ctx₂ : Ctx} (e : CtxExt ctx₁ ctx₂)
    (ρ₂ : EnvVal ctx₂.boundVars) {l : ℕ} {τ : Ty}
    (h₁ : ctx₁.boundVars[l]? = some τ) (h₂ : ctx₂.boundVars[l]? = some τ) :
    (e.restrictVal ρ₂).get h₁ = ρ₂.get h₂ := by
  have h₃ : (ctx₁.boundVars ++ e.suffix)[l]? = some τ := list_getElem?_append_of_some h₁
  rw [CtxExt.restrictVal, EnvVal.get_restrict _ h₁ h₃, envVal_get_cast e.boundVars_eq ρ₂ h₂ h₃]

/-- `CtxExt.restrictVal` on `CtxExt.refl` is the identity valuation. -/
@[simp] theorem CtxExt.restrictVal_refl {ctx : Ctx} (ρ : EnvVal ctx.boundVars) :
    (CtxExt.refl ctx).restrictVal ρ = ρ := by
  funext l hl
  have h1 : ctx.boundVars[l]? = some ctx.boundVars[l] := List.getElem?_eq_getElem hl
  have hget := CtxExt.get_restrictVal (CtxExt.refl ctx) ρ h1 h1
  simpa [EnvVal.get_eq_apply] using hget

/-- `CtxExt.restrictVal` composes contravariantly along `CtxExt.trans`. -/
theorem CtxExt.restrictVal_trans {ctx₁ ctx₂ ctx₃ : Ctx} (e₁ : CtxExt ctx₁ ctx₂)
    (e₂ : CtxExt ctx₂ ctx₃) (ρ₃ : EnvVal ctx₃.boundVars) :
    (e₁.trans e₂).restrictVal ρ₃ = e₁.restrictVal (e₂.restrictVal ρ₃) := by
  funext l hl
  have h₁ : ctx₁.boundVars[l]? = some ctx₁.boundVars[l] := List.getElem?_eq_getElem hl
  have h₂ : ctx₂.boundVars[l]? = some ctx₁.boundVars[l] := by
    rw [e₁.boundVars_eq]; exact list_getElem?_append_of_some h₁
  have h₃ : ctx₃.boundVars[l]? = some ctx₁.boundVars[l] := by
    rw [e₂.boundVars_eq]; exact list_getElem?_append_of_some h₂
  have hlhs := CtxExt.get_restrictVal (e₁.trans e₂) ρ₃ h₁ h₃
  have hrhs₁ := CtxExt.get_restrictVal e₁ (e₂.restrictVal ρ₃) h₁ h₂
  have hrhs₂ := CtxExt.get_restrictVal e₂ ρ₃ h₂ h₃
  have heq : ((e₁.trans e₂).restrictVal ρ₃).get h₁ =
      (e₁.restrictVal (e₂.restrictVal ρ₃)).get h₁ :=
    hlhs.trans (hrhs₁.trans hrhs₂).symm
  simpa [EnvVal.get_eq_apply] using heq

/-- Weakening a `TypingValue` along `CtxExt` preserves exact denotation. -/
theorem CtxExt.denoteValue_weaken {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {ctx₁ ctx₂ : Ctx} (e : CtxExt ctx₁ ctx₂) {v : Value} {τ : Ty}
    (hv : TypingValue nsig ctx₁.boundVars v τ) (ρ₂ : EnvVal ctx₂.boundVars) :
    denoteValue nets (e.weakenTyping hv) ρ₂ = denoteValue nets hv (e.restrictVal ρ₂) := by
  rw [CtxExt.weakenTyping, denoteValue_cast, Papers.arxiv_2402_01353.denoteValue_weaken]
  rfl

/-- Typed coherent valuation directly on `EnvVal ctx.boundVars`:
1. Every registered vector variable agrees coordinatewise with its registered element variables.
2. Every recorded network application satisfies `y = f(x)` under `nets`. -/
structure CtxCoherent {nsig : NetworkSig} (nets : NetworkInterp nsig) (ctx : Ctx)
    (ρ : EnvVal ctx.boundVars) : Prop where
  /-- Coordinate coherence between each registered vector variable and its element variables. -/
  vec_elem_eq : ∀ p ∈ ctx.vectorVars,
    ∀ (hv : ctx.boundVars[p.1]? = some (.vec .real p.2.length))
      (i : Fin p.2.length) (he : ctx.boundVars[p.2[i]]? = some .real),
      ρ.get hv i = ρ.get he
  /-- Network semantics coherence for every eliminated network application. -/
  network_eq : ∀ rec ∈ ctx.networkApps,
    ∀ (hsig : nsig rec.networkId = some (rec.inputDim, rec.outputDim))
      (hi : ctx.boundVars[rec.inputVar]? = some (.vec .real rec.inputDim))
      (ho : ctx.boundVars[rec.outputVar]? = some (.vec .real rec.outputDim)),
      ρ.get ho = nets.eval rec.networkId rec.inputDim rec.outputDim hsig (ρ.get hi)

/-- Restricting a `CtxCoherent` valuation along a `CtxExt` preserves `CtxCoherent`. -/
theorem CtxCoherent.restrict {nsig : NetworkSig} {nets : NetworkInterp nsig}
    {ctx₁ ctx₂ : Ctx} (e : CtxExt ctx₁ ctx₂) {ρ₂ : EnvVal ctx₂.boundVars}
    (hcoh : CtxCoherent nets ctx₂ ρ₂) :
    CtxCoherent nets ctx₁ (e.restrictVal ρ₂) where
  vec_elem_eq := by
    intro p hp hv i he
    have hv₂ : ctx₂.boundVars[p.1]? = some (.vec .real p.2.length) := by
      rw [e.boundVars_eq]; exact list_getElem?_append_of_some hv
    have he₂ : ctx₂.boundVars[p.2[i]]? = some .real := by
      rw [e.boundVars_eq]; exact list_getElem?_append_of_some he
    rw [e.get_restrictVal ρ₂ hv hv₂, e.get_restrictVal ρ₂ he he₂]
    exact hcoh.vec_elem_eq p (e.vectorVars_sub p hp) hv₂ i he₂
  network_eq := by
    intro rec hrec hsig hi ho
    have hi₂ : ctx₂.boundVars[rec.inputVar]? = some (.vec .real rec.inputDim) := by
      rw [e.boundVars_eq]; exact list_getElem?_append_of_some hi
    have ho₂ : ctx₂.boundVars[rec.outputVar]? = some (.vec .real rec.outputDim) := by
      rw [e.boundVars_eq]; exact list_getElem?_append_of_some ho
    rw [e.get_restrictVal ρ₂ hi hi₂, e.get_restrictVal ρ₂ ho ho₂]
    exact hcoh.network_eq rec (e.networkApps_sub rec hrec) hsig hi₂ ho₂

/-- `CtxCoherent` holds vacuously for `Ctx.empty`. -/
theorem CtxCoherent.empty {nsig : NetworkSig} (nets : NetworkInterp nsig) :
    CtxCoherent nets Ctx.empty (Ctx.empty_boundVars.symm ▸ EnvVal.empty) where
  vec_elem_eq := by intro _ h; simp at h
  network_eq := by intro _ h; simp at h

/-- Context extension produced by `Ctx.addRealVar`. -/
def CtxExt.addRealVar (ctx : Ctx) : CtxExt ctx (ctx.addRealVar).2 where
  suffix := [Ty.real]
  boundVars_eq := (ctx.addRealVar_boundVars).2
  vectorVars_sub := fun _ h => by simpa using h
  networkApps_sub := fun _ h => by simpa using h

/-- Context extension produced by `Ctx.addVectorVar`. -/
def CtxExt.addVectorVar (ctx : Ctx) (n : ℕ) : CtxExt ctx (ctx.addVectorVar n).2 where
  suffix := [Ty.vec Ty.real n] ++ List.replicate n Ty.real
  boundVars_eq := (ctx.addVectorVar_boundVars n).2
  vectorVars_sub := fun p hp => by
    rw [Ctx.addVectorVar_vectorVars]
    exact List.mem_cons_of_mem _ hp
  networkApps_sub := fun _ hr => by simpa using hr

private theorem envVal_get_idx_cast {Δ : TyCtx} (ρ : EnvVal Δ) {i j : ℕ} {τ : Ty}
    (hij : i = j) (h₁ : Δ[i]? = some τ) (h₂ : Δ[j]? = some τ) :
    ρ.get h₁ = ρ.get h₂ := by
  subst hij
  rfl

private theorem envVal_get_vec_cast {Δ : TyCtx} (ρ : EnvVal Δ) {i j m n : ℕ}
    (hij : i = j) (hmn : m = n)
    (h₁ : Δ[i]? = some (.vec .real m)) (h₂ : Δ[j]? = some (.vec .real n)) (k : Fin m) :
    ρ.get h₁ k = ρ.get h₂ ⟨k.1, hmn ▸ k.2⟩ := by
  subst hij
  subst hmn
  rfl

private theorem eqRec_symm_cancel {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b) (x : P b) :
    h ▸ (h.symm ▸ x) = x := by
  subst h
  rfl

/-- Extending a coherent valuation by `x : ℝ` preserves `CtxCoherent` across `Ctx.addRealVar`. -/
theorem CtxCoherent.addRealVar {nsig : NetworkSig} {nets : NetworkInterp nsig}
    {ctx : Ctx} (hwf : ctx.WellFormed nsig)
    {ρ : EnvVal ctx.boundVars} (hcoh : CtxCoherent nets ctx ρ) (x : ℝ) :
    let e := CtxExt.addRealVar ctx
    let ρ' : EnvVal (ctx.addRealVar).2.boundVars :=
      (ctx.addRealVar_boundVars).2.symm ▸ (ρ.snoc (τ := .real) x)
    CtxCoherent nets (ctx.addRealVar).2 ρ' ∧ e.restrictVal ρ' = ρ ∧
    ∀ (hv : (ctx.addRealVar).2.boundVars[(ctx.addRealVar).1]? = some .real),
      ρ'.get hv = x := by
  intro e ρ'
  have hrest : e.restrictVal ρ' = ρ := by
    funext l hl
    have h₁ : ctx.boundVars[l]? = some ctx.boundVars[l] := List.getElem?_eq_getElem hl
    have h₂ : (ctx.addRealVar).2.boundVars[l]? = some ctx.boundVars[l] := by
      rw [e.boundVars_eq]; exact list_getElem?_append_of_some h₁
    have h₃ : (ctx.boundVars ++ [.real])[l]? = some ctx.boundVars[l] :=
      list_getElem?_append_of_some h₁
    have hg := e.get_restrictVal ρ' h₁ h₂
    have hg₂ : ρ'.get h₂ = (ρ.snoc (τ := .real) x).get h₃ :=
      envVal_get_cast (ctx.addRealVar_boundVars).2.symm (ρ.snoc (τ := .real) x) h₃ h₂
    rw [hg₂, EnvVal.get_snoc_of_lt ρ (τ := .real) x h₁ h₃] at hg
    simpa [EnvVal.get_eq_apply] using hg
  have hnew : ∀ (hv : (ctx.addRealVar).2.boundVars[(ctx.addRealVar).1]? = some .real),
      ρ'.get hv = x := by
    intro hv
    have hidx : (ctx.addRealVar).1 = ctx.boundVars.length := ctx.addRealVar_boundVars.1
    have hv' : (ctx.addRealVar).2.boundVars[ctx.boundVars.length]? = some .real :=
      hidx ▸ hv
    have h₃ : (ctx.boundVars ++ [.real])[ctx.boundVars.length]? = some .real := by simp
    rw [envVal_get_idx_cast ρ' hidx hv hv',
      envVal_get_cast (ctx.addRealVar_boundVars).2.symm (ρ.snoc (τ := .real) x) h₃ hv',
      EnvVal.get_snoc_self]
  refine ⟨⟨?_, ?_⟩, hrest, hnew⟩
  · intro p hp hv i he
    rw [Ctx.addRealVar_vectorVars] at hp
    obtain ⟨hv₁, he₁, _⟩ := hwf.vectorVars_valid p hp
    have he₁' := he₁ p.2[i] (List.getElem_mem i.2)
    rw [← e.get_restrictVal ρ' hv₁ hv, ← e.get_restrictVal ρ' he₁' he, hrest]
    exact hcoh.vec_elem_eq p hp hv₁ i he₁'
  · intro rec hrec hsig hi ho
    rw [Ctx.addRealVar_networkApps] at hrec
    obtain ⟨_, hi₁, ho₁⟩ := hwf.networkApps_valid rec hrec
    rw [← e.get_restrictVal ρ' hi₁ hi, ← e.get_restrictVal ρ' ho₁ ho, hrest]
    exact hcoh.network_eq rec hrec hsig hi₁ ho₁

/-- Extending a coherent valuation by `envValOfVec x` preserves `CtxCoherent` across
`Ctx.addVectorVar`, with the newly introduced vector variable evaluating to `x`. -/
theorem CtxCoherent.addVectorVar {nsig : NetworkSig} {nets : NetworkInterp nsig}
    {ctx : Ctx} {n : ℕ} (hwf : ctx.WellFormed nsig)
    {ρ : EnvVal ctx.boundVars} (hcoh : CtxCoherent nets ctx ρ) (x : Fin n → ℝ) :
    let e := CtxExt.addVectorVar ctx n
    let ρ' : EnvVal (ctx.addVectorVar n).2.boundVars :=
      (ctx.addVectorVar_boundVars n).2.symm ▸ (ρ.extend (envValOfVec x))
    CtxCoherent nets (ctx.addVectorVar n).2 ρ' ∧ e.restrictVal ρ' = ρ ∧
    ∀ (hv : (ctx.addVectorVar n).2.boundVars[(ctx.addVectorVar n).1]? = some (.vec .real n)),
      ρ'.get hv = x := by
  intro e ρ'
  set suf : TyCtx := [Ty.vec Ty.real n] ++ List.replicate n Ty.real
  have hbv : (ctx.addVectorVar n).2.boundVars = ctx.boundVars ++ suf :=
    (ctx.addVectorVar_boundVars n).2
  have hcast_eq : hbv ▸ ρ' = ρ.extend (envValOfVec x) :=
    eqRec_symm_cancel (P := EnvVal) hbv (ρ.extend (envValOfVec x))
  have hrest : e.restrictVal ρ' = ρ := by
    funext l hl
    have h₁ : ctx.boundVars[l]? = some ctx.boundVars[l] := List.getElem?_eq_getElem hl
    have h₂ : (ctx.addVectorVar n).2.boundVars[l]? = some ctx.boundVars[l] := by
      rw [hbv]; exact list_getElem?_append_of_some h₁
    have h₃ : (ctx.boundVars ++ suf)[l]? = some ctx.boundVars[l] :=
      list_getElem?_append_of_some h₁
    have hg := e.get_restrictVal ρ' h₁ h₂
    have hg₂ : ρ'.get h₂ = (ρ.extend (envValOfVec x)).get h₃ := by
      rw [← hcast_eq, envVal_get_cast hbv ρ' h₂ h₃]
    rw [hg₂, EnvVal.get_extend_left ρ (envValOfVec x) h₁ h₃] at hg
    simpa [EnvVal.get_eq_apply] using hg
  have hget_new : ∀ (hv : (ctx.addVectorVar n).2.boundVars[(ctx.addVectorVar n).1]? =
      some (.vec .real n)), ρ'.get hv = x := by
    intro hv
    have hidx : (ctx.addVectorVar n).1 = ctx.boundVars.length + 0 := by
      rw [(ctx.addVectorVar_boundVars n).1, Nat.add_zero]
    have hv_cast : (ctx.boundVars ++ suf)[ctx.boundVars.length + 0]? = some (.vec .real n) := by
      rw [Nat.add_zero, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have h0 : suf[0]? = some (.vec .real n) := rfl
    have hv' : (ctx.addVectorVar n).2.boundVars[ctx.boundVars.length + 0]? =
        some (.vec .real n) := by
      rw [hbv]; exact hv_cast
    have h1 := envVal_get_cast hbv ρ' hv' hv_cast
    rw [envVal_get_idx_cast ρ' hidx hv hv', ← h1, hcast_eq,
      EnvVal.get_extend_right ρ (envValOfVec x) h0 hv_cast, envValOfVec_get_zero]
  refine ⟨⟨?_, ?_⟩, hrest, hget_new⟩
  · intro p hp hv i he
    rw [Ctx.addVectorVar_vectorVars, List.mem_cons] at hp
    rcases hp with rfl | hp
    · dsimp only at hv i he ⊢
      have hlen : ((List.range n).map (fun k => ctx.boundVars.length + 1 + k)).length = n := by
        simp
      have hi_lt : i.1 < n := Nat.lt_of_lt_of_eq i.2 hlen
      have hidx0 : ctx.boundVars.length = (ctx.addVectorVar n).1 :=
        ((ctx.addVectorVar_boundVars n).1).symm
      have hv_new : (ctx.addVectorVar n).2.boundVars[(ctx.addVectorVar n).1]? =
          some (.vec .real n) := by
        rw [hbv, (ctx.addVectorVar_boundVars n).1, List.getElem?_append_right (le_refl _),
          Nat.sub_self]
        rfl
      have hget_v : ρ'.get hv_new = x := hget_new hv_new
      have helem : ((List.range n).map (fun k => ctx.boundVars.length + 1 + k))[i] =
          ctx.boundVars.length + (i.1 + 1) := by
        change ((List.range n).map (fun k => ctx.boundVars.length + 1 + k))[i.1]'i.2 = _
        rw [List.getElem_map, List.getElem_range]
        omega
      have he_cast : (ctx.boundVars ++ suf)[ctx.boundVars.length + (i.1 + 1)]? = some .real := by
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        simp [suf, hi_lt]
      have hs : suf[i.1 + 1]? = some .real := by simp [suf, hi_lt]
      have hget_e : ρ'.get he = x ⟨i.1, hi_lt⟩ := by
        have he' : (ctx.addVectorVar n).2.boundVars[ctx.boundVars.length + (i.1 + 1)]? =
            some .real := by rw [hbv]; exact he_cast
        have h1 := envVal_get_cast hbv ρ' he' he_cast
        rw [envVal_get_idx_cast ρ' helem he he', ← h1, hcast_eq,
          EnvVal.get_extend_right ρ (envValOfVec x) hs he_cast,
          envValOfVec_get_succ x hi_lt hs]
      rw [hget_e, envVal_get_vec_cast ρ' hidx0 hlen hv hv_new i, hget_v]
    · obtain ⟨hv₁, he₁, _⟩ := hwf.vectorVars_valid p hp
      have he₁' := he₁ p.2[i] (List.getElem_mem i.2)
      rw [← e.get_restrictVal ρ' hv₁ hv, ← e.get_restrictVal ρ' he₁' he, hrest]
      exact hcoh.vec_elem_eq p hp hv₁ i he₁'
  · intro rec hrec hsig hi ho
    rw [Ctx.addVectorVar_networkApps] at hrec
    obtain ⟨_, hi₁, ho₁⟩ := hwf.networkApps_valid rec hrec
    rw [← e.get_restrictVal ρ' hi₁ hi, ← e.get_restrictVal ρ' ho₁ ho, hrest]
    exact hcoh.network_eq rec hrec hsig hi₁ ho₁

/-! ### Typed Writer Equality Lists and Compositional `TransformSound` -/

/-- Inductive typing derivation for a list of boolean `Value` constraints emitted by a writer. -/
inductive BoolListTyping (nsig : NetworkSig) (Δ : TyCtx) : List Value → Type where
  /-- Empty equality list. -/
  | nil : BoolListTyping nsig Δ []
  /-- Cons a well-typed boolean constraint onto a typed list. -/
  | cons {e : Value} {es : List Value} :
      TypingValue nsig Δ e .bool → BoolListTyping nsig Δ es →
      BoolListTyping nsig Δ (e :: es)

/-- Weaken a `BoolListTyping` derivation along a `CtxExt`. -/
def BoolListTyping.weaken {nsig : NetworkSig} {ctx₁ ctx₂ : Ctx} (e : CtxExt ctx₁ ctx₂) :
    {eqs : List Value} → BoolListTyping nsig ctx₁.boundVars eqs →
    BoolListTyping nsig ctx₂.boundVars eqs
  | [], .nil => .nil
  | _ :: _, .cons h hs => .cons (e.weakenTyping h) (hs.weaken e)

/-- Concatenate two `BoolListTyping` derivations. -/
def BoolListTyping.append {nsig : NetworkSig} {Δ : TyCtx} :
    {eqs₁ eqs₂ : List Value} → BoolListTyping nsig Δ eqs₁ → BoolListTyping nsig Δ eqs₂ →
    BoolListTyping nsig Δ (eqs₁ ++ eqs₂)
  | [], _, .nil, h₂ => h₂
  | _ :: _, _, .cons h hs, h₂ => .cons h (hs.append h₂)

/-- Conjunctive denotation of a typed list of boolean `Value` constraints. -/
noncomputable def denoteBoolList {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx} :
    {eqs : List Value} → BoolListTyping nsig Δ eqs → EnvVal Δ → Prop
  | [], .nil, _ => True
  | _ :: _, .cons h hs, ρ => denoteValue nets h ρ ∧ denoteBoolList nets hs ρ

/-- Denotation of `BoolListTyping.nil`. -/
@[simp] theorem denoteBoolList_nil {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    (ρ : EnvVal Δ) :
    denoteBoolList nets (BoolListTyping.nil (nsig := nsig) (Δ := Δ)) ρ ↔ True := by rfl

/-- Denotation of `BoolListTyping.cons`. -/
@[simp] theorem denoteBoolList_cons {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {e : Value} {es : List Value} (h : TypingValue nsig Δ e .bool)
    (hs : BoolListTyping nsig Δ es) (ρ : EnvVal Δ) :
    denoteBoolList nets (.cons h hs) ρ ↔ denoteValue nets h ρ ∧ denoteBoolList nets hs ρ := by rfl

/-- Weakening a `BoolListTyping` preserves `denoteBoolList` under valuation restriction. -/
theorem denoteBoolList_weaken {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {ctx₁ ctx₂ : Ctx} (e : CtxExt ctx₁ ctx₂) {eqs : List Value}
    (heqs : BoolListTyping nsig ctx₁.boundVars eqs) (ρ₂ : EnvVal ctx₂.boundVars) :
    denoteBoolList nets (heqs.weaken e) ρ₂ ↔ denoteBoolList nets heqs (e.restrictVal ρ₂) := by
  induction heqs with
  | nil => simp [BoolListTyping.weaken]
  | cons h hs ih =>
    simp only [BoolListTyping.weaken, denoteBoolList_cons, e.denoteValue_weaken nets h ρ₂, ih]

/-- Concatenating `BoolListTyping` derivations corresponds to conjunction of denotations. -/
theorem denoteBoolList_append {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {eqs₁ eqs₂ : List Value} (h₁ : BoolListTyping nsig Δ eqs₁) (h₂ : BoolListTyping nsig Δ eqs₂)
    (ρ : EnvVal Δ) :
    denoteBoolList nets (h₁.append h₂) ρ ↔
      denoteBoolList nets h₁ ρ ∧ denoteBoolList nets h₂ ρ := by
  induction h₁ with
  | nil => simp [BoolListTyping.append]
  | cons h hs ih =>
    simp only [BoolListTyping.append, denoteBoolList_cons, ih, and_assoc]

/-- Conjoin a list of boolean `Value` equalities onto a base boolean `Value`
(`foldr And unblockedExpr networkEqualities`, Section 3.7, `main.tex:990`). -/
@[expose] def conjoinValues (base : Value) : List Value → Value
  | [] => base
  | eq :: eqs => .and eq (conjoinValues base eqs)

/-- Base case of `conjoinValues`. -/
@[simp] theorem conjoinValues_nil (base : Value) : conjoinValues base [] = base := by rfl

/-- Recursive case of `conjoinValues`. -/
@[simp] theorem conjoinValues_cons (base eq : Value) (eqs : List Value) :
    conjoinValues base (eq :: eqs) = .and eq (conjoinValues base eqs) := by rfl

/-- Typing derivation for `conjoinValues`. -/
def conjoinValues_typing {nsig : NetworkSig} {Δ : TyCtx} {base : Value}
    (hbase : TypingValue nsig Δ base .bool) :
    {eqs : List Value} → BoolListTyping nsig Δ eqs →
    TypingValue nsig Δ (conjoinValues base eqs) .bool
  | [], .nil => hbase
  | _ :: _, .cons h hs => .and h (conjoinValues_typing hbase hs)

/-- Exact evaluation of `conjoinValues`: holds iff both `base` and every equality in `eqs` hold. -/
theorem denoteValue_conjoinValues {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {base : Value} (hbase : TypingValue nsig Δ base .bool) :
    {eqs : List Value} → (heqs : BoolListTyping nsig Δ eqs) → (ρ : EnvVal Δ) →
    denoteValue nets (conjoinValues_typing hbase heqs) ρ ↔
      denoteValue nets hbase ρ ∧ denoteBoolList nets heqs ρ
  | [], .nil, ρ => by
    change denoteValue nets hbase ρ ↔ _
    simp
  | _ :: _, .cons h hs, ρ => by
    change denoteValue nets (.and h (conjoinValues_typing hbase hs)) ρ ↔ _
    rw [denoteValue_and, denoteValue_conjoinValues nets hbase hs ρ, denoteBoolList_cons]
    exact ⟨fun ⟨he, hbase', hes⟩ => ⟨hbase', he, hes⟩,
      fun ⟨hbase', he, hes⟩ => ⟨he, hbase', hes⟩⟩

/-- Two-part compositional soundness predicate (`Prop`) for a state+writer transformation
`(ctx₁, v₁) ↦ (ctx₂, v₂, eqs)` realizing semantic map `F : τ₁.Denote → τ₂.Denote`. -/
@[expose] def TransformSound {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {τ₁ τ₂ : Ty} (F : τ₁.Denote → τ₂.Denote)
    (ctx₁ ctx₂ : Ctx) {v₁ : Value} (hv₁ : TypingValue nsig ctx₁.boundVars v₁ τ₁)
    (v₂ : Value) (eqs : List Value) : Prop :=
  ctx₂.WellFormed nsig ∧
  ∃ (ext : CtxExt ctx₁ ctx₂)
    (hv₂ : TypingValue nsig ctx₂.boundVars v₂ τ₂)
    (heqs : BoolListTyping nsig ctx₂.boundVars eqs),
    (∀ ρ₁, CtxCoherent nets ctx₁ ρ₁ →
      ∃ ρ₂, ext.restrictVal ρ₂ = ρ₁ ∧ CtxCoherent nets ctx₂ ρ₂ ∧ denoteBoolList nets heqs ρ₂) ∧
    (∀ ρ₁ ρ₂, ext.restrictVal ρ₂ = ρ₁ → CtxCoherent nets ctx₂ ρ₂ →
      denoteBoolList nets heqs ρ₂ → denoteValue nets hv₂ ρ₂ = F (denoteValue nets hv₁ ρ₁))

/-- Trivial (no-op) `TransformSound` for an unchanged value with no writer equalities. -/
theorem TransformSound.refl {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {ctx : Ctx} (hwf : ctx.WellFormed nsig) {v : Value} {τ : Ty}
    (hv : TypingValue nsig ctx.boundVars v τ) :
    TransformSound nets id ctx ctx hv v [] :=
  ⟨hwf, CtxExt.refl ctx, hv, .nil,
    fun ρ hcoh => ⟨ρ, CtxExt.restrictVal_refl ρ, hcoh, trivial⟩,
    fun _ ρ₂ hrest _ _ => by rw [CtxExt.restrictVal_refl] at hrest; subst hrest; rfl⟩

/-- Exact equisatisfiability corollary of `TransformSound` at type `Bool`:
`F (denote v₁ ρ₁)` holds iff there exists a coherent extension `ρ₂` satisfying
`conjoinValues v₂ eqs`. -/
theorem TransformSound.bool_equisat {nsig : NetworkSig} {nets : NetworkInterp nsig}
    {F : Ty.bool.Denote → Ty.bool.Denote} {ctx₁ ctx₂ : Ctx} {v₁ v₂ : Value}
    {hv₁ : TypingValue nsig ctx₁.boundVars v₁ .bool} {eqs : List Value}
    (hs : TransformSound nets F ctx₁ ctx₂ hv₁ v₂ eqs) :
    ∃ (ext : CtxExt ctx₁ ctx₂)
      (hconj : TypingValue nsig ctx₂.boundVars (conjoinValues v₂ eqs) .bool),
      ∀ (ρ₁ : EnvVal ctx₁.boundVars), CtxCoherent nets ctx₁ ρ₁ →
        (F (denoteValue nets hv₁ ρ₁) ↔
          ∃ ρ₂, ext.restrictVal ρ₂ = ρ₁ ∧ CtxCoherent nets ctx₂ ρ₂ ∧
            denoteValue nets hconj ρ₂) := by
  obtain ⟨_, ext, hv₂, heqs, hex, hag⟩ := hs
  refine ⟨ext, conjoinValues_typing hv₂ heqs, fun ρ₁ hcoh₁ => ?_⟩
  constructor
  · intro h₁
    obtain ⟨ρ₂, hrest, hcoh₂, hsat⟩ := hex ρ₁ hcoh₁
    refine ⟨ρ₂, hrest, hcoh₂, (denoteValue_conjoinValues nets hv₂ heqs ρ₂).2 ⟨?_, hsat⟩⟩
    rw [hag ρ₁ ρ₂ hrest hcoh₂ hsat]
    exact h₁
  · rintro ⟨ρ₂, hrest, hcoh₂, hconj⟩
    obtain ⟨h₂, hsat⟩ := (denoteValue_conjoinValues nets hv₂ heqs ρ₂).1 hconj
    rw [← hag ρ₁ ρ₂ hrest hcoh₂ hsat]
    exact h₂

/-- Sequential composition of two `TransformSound` predicates. -/
theorem TransformSound.comp {nsig : NetworkSig} {nets : NetworkInterp nsig}
    {τ₁ τ₂ τ₃ : Ty} {F : τ₁.Denote → τ₂.Denote} {G : τ₂.Denote → τ₃.Denote}
    {ctx₁ ctx₂ ctx₃ : Ctx} {v₁ v₂ v₃ : Value}
    {hv₁ : TypingValue nsig ctx₁.boundVars v₁ τ₁} {eqs₁ eqs₂ : List Value}
    (s₁ : TransformSound nets F ctx₁ ctx₂ hv₁ v₂ eqs₁)
    (s₂ : ∀ (hv₂ : TypingValue nsig ctx₂.boundVars v₂ τ₂),
      ctx₂.WellFormed nsig → TransformSound nets G ctx₂ ctx₃ hv₂ v₃ eqs₂) :
    TransformSound nets (fun x => G (F x)) ctx₁ ctx₃ hv₁ v₃ (eqs₁ ++ eqs₂) := by
  obtain ⟨wf₂, ext₁, hv₂, heqs₁, hex₁, hag₁⟩ := s₁
  obtain ⟨wf₃, ext₂, hv₃, heqs₂, hex₂, hag₂⟩ := s₂ hv₂ wf₂
  refine ⟨wf₃, ext₁.trans ext₂, hv₃, (heqs₁.weaken ext₂).append heqs₂, ?_, ?_⟩
  · intro ρ₁ hcoh₁
    obtain ⟨ρ₂, hrest₁, hcoh₂, hsat₁⟩ := hex₁ ρ₁ hcoh₁
    obtain ⟨ρ₃, hrest₂, hcoh₃, hsat₂⟩ := hex₂ ρ₂ hcoh₂
    refine ⟨ρ₃, ?_, hcoh₃, ?_⟩
    · rw [CtxExt.restrictVal_trans, hrest₂, hrest₁]
    · rw [denoteBoolList_append, denoteBoolList_weaken, hrest₂]
      exact ⟨hsat₁, hsat₂⟩
  · intro ρ₁ ρ₃ hrest hcoh₃ hsat
    rw [denoteBoolList_append, denoteBoolList_weaken] at hsat
    set ρ₂ := ext₂.restrictVal ρ₃
    have hrest₁ : ext₁.restrictVal ρ₂ = ρ₁ := by
      rw [← CtxExt.restrictVal_trans]; exact hrest
    have hcoh₂ : CtxCoherent nets ctx₂ ρ₂ := hcoh₃.restrict ext₂
    rw [hag₂ ρ₂ ρ₃ rfl hcoh₃ hsat.2, hag₁ ρ₁ ρ₂ hrest₁ hcoh₂ hsat.1]

/-- Reflexive-transitive closure of network-application allocation steps on `Ctx`
(characterizing every context mutation performed by `liftIf`, `unblock`, and `eliminateNot`). -/
inductive CtxStep (nsig : NetworkSig) : Ctx → Ctx → Prop where
  /-- Identity step leaving the context unchanged. -/
  | refl (ctx : Ctx) : CtxStep nsig ctx ctx
  /-- Sequential composition of context steps. -/
  | trans {c₁ c₂ c₃ : Ctx} : CtxStep nsig c₁ c₂ → CtxStep nsig c₂ c₃ → CtxStep nsig c₁ c₃
  /-- Allocating input/output vector variables and recording a valid network application. -/
  | addNetworkApp (ctx : Ctx) (nid : NetworkId) (m n : ℕ) (hsig : nsig nid = some (m, n)) :
      CtxStep nsig ctx
        { ((ctx.addVectorVar m).2.addVectorVar n).2 with
          networkApps := ⟨nid, m, n, (ctx.addVectorVar m).1,
            ((ctx.addVectorVar m).2.addVectorVar n).1⟩ ::
              ((ctx.addVectorVar m).2.addVectorVar n).2.networkApps }

end Papers.arxiv_2402_01353
