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

public import Papers.arxiv_2402_01353.Context

/-!
# Sound WHNF Builtin Evaluation and Fuel-Bounded NbE (`eval`, Sections 3.2, 3.7, 3.9–3.10)

This module formalizes the weak-head normal form evaluator used throughout `arXiv:2402.01353`:
- Builtin partial evaluators `evalAdd`, `evalMul`, `evalVecAdd`, `evalAt`, `evalMap`, `evalFold`;
- Fuel-bounded mutually recursive `evalExpr` and `applyVal` handling all 26 constructors of
  Figure 2 `Expr` (closures, spine application, vectors, higher-order `map`/`fold`/`zipWith`,
  and neural network applications);
- Complete type-preservation and exact denotational soundness theorems for every evaluator.

## Main definitions

* `evalAdd`, `evalMul`, `evalVecAdd`, `evalAt`, `evalMap`, `evalFold`.
* `mapMVal`, `foldrMVal`, `zipWithMVal`, `evalExpr`, `applyVal`.

## Main results

* `evalAdd_sound`, `evalMul_sound`, `evalVecAdd_sound`, `evalAt_sound`.
* `evalExpr_sound`, `applyVal_sound`, `evalMap_sound`, `evalFold_sound`.
-/

public section

namespace Papers.arxiv_2402_01353

/-- Reduce scalar addition on two real literals (`evalAdd`, Section 3.7, `main.tex:971`). -/
@[expose] def evalAdd : Value → Value → Value
  | .realLit r₁, .realLit r₂ => .realLit (r₁ + r₂)
  | x, y => .add x y

/-- Soundness of `evalAdd`: preserves typing and exact denotation. -/
theorem evalAdd_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {x y : Value} (hx : TypingValue nsig Δ x .real) (hy : TypingValue nsig Δ y .real) :
    ∃ (h : TypingValue nsig Δ (evalAdd x y) .real),
      ∀ ρ, denoteValue nets h ρ = denoteValue nets hx ρ + denoteValue nets hy ρ := by
  cases x with
  | realLit r₁ =>
    cases y with
    | realLit r₂ =>
      cases hx; cases hy
      exact ⟨.realLit (r₁ + r₂), fun _ => by simp [evalAdd]⟩
    | _ => exact ⟨.add hx hy, fun _ => by simp [evalAdd]⟩
  | _ => exact ⟨.add hx hy, fun _ => by simp [evalAdd]⟩

/-- Reduce scalar multiplication on two real literals. -/
@[expose] def evalMul : Value → Value → Value
  | .realLit r₁, .realLit r₂ => .realLit (r₁ * r₂)
  | x, y => .mul x y

/-- Soundness of `evalMul`: preserves typing and exact denotation. -/
theorem evalMul_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {x y : Value} (hx : TypingValue nsig Δ x .real) (hy : TypingValue nsig Δ y .real) :
    ∃ (h : TypingValue nsig Δ (evalMul x y) .real),
      ∀ ρ, denoteValue nets h ρ = denoteValue nets hx ρ * denoteValue nets hy ρ := by
  cases x with
  | realLit r₁ =>
    cases y with
    | realLit r₂ =>
      cases hx; cases hy
      exact ⟨.realLit (r₁ * r₂), fun _ => by simp [evalMul]⟩
    | _ => exact ⟨.mul hx hy, fun _ => by simp [evalMul]⟩
  | _ => exact ⟨.mul hx hy, fun _ => by simp [evalMul]⟩

/-- Reduce vector addition on two same-length vector literals (`evalVecAdd`). -/
@[expose] def evalVecAdd : Value → Value → Value
  | .vecLit xs, .vecLit ys =>
      if xs.length = ys.length then .vecLit (List.zipWith evalAdd xs ys)
      else .vecAdd (.vecLit xs) (.vecLit ys)
  | xs, ys => .vecAdd xs ys

/-- Helper: `List.zipWith evalAdd` preserves `VecTyping` and coordinatewise addition. -/
private theorem vecTyping_zipWith_evalAdd {nsig : NetworkSig} (nets : NetworkInterp nsig)
    {Δ : TyCtx} : {n : ℕ} → {xs ys : List Value} →
    (hxs : VecTyping nsig Δ .real n xs) → (hys : VecTyping nsig Δ .real n ys) →
    ∃ (h : VecTyping nsig Δ .real n (List.zipWith evalAdd xs ys)),
      ∀ ρ (i : Fin n), denoteVec nets h ρ i = denoteVec nets hxs ρ i + denoteVec nets hys ρ i
  | 0, [], [], .nil, .nil => ⟨.nil, fun _ i => Fin.elim0 i⟩
  | _ + 1, _ :: _, _ :: _, .cons hx hxs, .cons hy hys => by
      obtain ⟨hxy, hxy_eq⟩ := evalAdd_sound nets hx hy
      obtain ⟨hrest, hrest_eq⟩ := vecTyping_zipWith_evalAdd nets hxs hys
      refine ⟨.cons hxy hrest, fun ρ i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hxy_eq ρ]
      · simp [hrest_eq ρ j]

/-- Helper: transporting a `TypingValue` across a value equality preserves denotation. -/
private theorem denoteValue_val_cast {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {v₁ v₂ : Value} {τ : Ty} (h : v₁ = v₂) (ht : TypingValue nsig Δ v₁ τ) (ρ : EnvVal Δ) :
    denoteValue nets (h ▸ ht) ρ = denoteValue nets ht ρ := by
  subst h
  rfl

/-- Soundness of `evalVecAdd`: preserves typing and exact coordinatewise denotation. -/
theorem evalVecAdd_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx} {n : ℕ}
    {xs ys : Value} (hxs : TypingValue nsig Δ xs (.vec .real n))
    (hys : TypingValue nsig Δ ys (.vec .real n)) :
    ∃ (h : TypingValue nsig Δ (evalVecAdd xs ys) (.vec .real n)),
      ∀ ρ, denoteValue nets h ρ = fun i => denoteValue nets hxs ρ i + denoteValue nets hys ρ i := by
  cases xs with
  | vecLit xs' =>
    cases ys with
    | vecLit ys' =>
      cases hxs with
      | vecLit hxs' =>
        cases hys with
        | vecLit hys' =>
          have hlen : xs'.length = ys'.length :=
            (VecTyping.length_eq hxs').trans (VecTyping.length_eq hys').symm
          obtain ⟨hz, hzeq⟩ := vecTyping_zipWith_evalAdd nets hxs' hys'
          have heq : Value.vecLit (List.zipWith evalAdd xs' ys') =
              evalVecAdd (.vecLit xs') (.vecLit ys') := by
            simp [evalVecAdd, hlen]
          refine ⟨heq ▸ TypingValue.vecLit hz, fun ρ => ?_⟩
          rw [denoteValue_val_cast nets heq (.vecLit hz) ρ]
          funext i
          simpa using hzeq ρ i
    | _ => exact ⟨.vecAdd hxs hys, fun _ => by simp [evalVecAdd]⟩
  | _ => exact ⟨.vecAdd hxs hys, fun _ => by simp [evalVecAdd]⟩

/-- Reduce vector lookup `xs ! k` when `xs` is a vector literal and `k` is an in-bounds index. -/
@[expose] def evalAt : Value → Value → Value
  | .vecLit xs, .indexLit k =>
      if hk : k < xs.length then xs[k]'hk else .at (.vecLit xs) (.indexLit k)
  | xs, i => .at xs i

/-- Helper: extract the `k`-th typing derivation from a `VecTyping`. -/
private theorem vecTyping_getElem {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ : Ty} : {n : ℕ} → {vs : List Value} → (hvs : VecTyping nsig Δ τ n vs) →
    (i : Fin n) → (hi : i.1 < vs.length) →
    ∃ (h : TypingValue nsig Δ (vs[i.1]'hi) τ),
      ∀ ρ, denoteValue nets h ρ = denoteVec nets hvs ρ i
  | 0, [], .nil, i, _ => Fin.elim0 i
  | _ + 1, _ :: _, .cons hv _, ⟨0, _⟩, _ => ⟨hv, fun ρ => by simp⟩
  | _ + 1, _ :: _, .cons _ hvs, ⟨k + 1, hk⟩, hi => by
      obtain ⟨h, heq⟩ := vecTyping_getElem nets hvs ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        (Nat.lt_of_succ_lt_succ hi)
      refine ⟨h, fun ρ => ?_⟩
      rw [denoteVec_cons]
      exact heq ρ

/-- Soundness of `evalAt`: preserves typing and exact denotation. -/
theorem evalAt_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx} {τ : Ty} {n : ℕ}
    {xs i : Value} (hxs : TypingValue nsig Δ xs (.vec τ n))
    (hi : TypingValue nsig Δ i (.index n)) :
    ∃ (h : TypingValue nsig Δ (evalAt xs i) τ),
      ∀ ρ, denoteValue nets h ρ = denoteValue nets hxs ρ (denoteValue nets hi ρ) := by
  cases xs with
  | vecLit vs =>
    cases i with
    | indexLit k =>
      cases hxs with
      | vecLit hvs =>
        cases hi with
        | indexLit hk =>
          have hk' : k < vs.length := (VecTyping.length_eq hvs).symm ▸ hk
          obtain ⟨he, heq⟩ := vecTyping_getElem nets hvs ⟨k, hk⟩ hk'
          have heval : vs[k]'hk' = evalAt (.vecLit vs) (.indexLit k) := by simp [evalAt, hk']
          refine ⟨heval ▸ he, fun ρ => ?_⟩
          rw [denoteValue_val_cast nets heval he ρ, heq ρ]
          simp
    | _ => exact ⟨.at hxs hi, fun _ => by simp [evalAt]⟩
  | _ => exact ⟨.at hxs hi, fun _ => by simp [evalAt]⟩

/-- Monadic map over a `List Value`. -/
@[expose] def mapMVal (step : Value → Option Value) : List Value → Option (List Value)
  | [] => some []
  | v :: vs => do
      let v' ← step v
      let vs' ← mapMVal step vs
      some (v' :: vs')

/-- Monadic right fold over a `List Value`. -/
@[expose] def foldrMVal (step : Value → Value → Option Value) (init : Value) :
    List Value → Option Value
  | [] => some init
  | v :: vs => do
      let acc ← foldrMVal step init vs
      step v acc

/-- Monadic `zipWith` over two `List Value`s. -/
@[expose] def zipWithMVal (step : Value → Value → Option Value) :
    List Value → List Value → Option (List Value)
  | [], [] => some []
  | x :: xs, y :: ys => do
      let v ← step x y
      let rest ← zipWithMVal step xs ys
      some (v :: rest)
  | _, _ => none

private theorem envTyping_length {nsig : NetworkSig} {Δ : TyCtx} :
    {env : Env} → {Γ : TyCtx} → EnvTyping nsig Δ env Γ → env.length = Γ.length
  | _, _, .nil => rfl
  | _, _, .snoc henv _ => by simp [envTyping_length henv]

/-- Helper: `EnvTyping` lookup at level `l` recovers the typed `Value` and matching denotation. -/
private theorem envTyping_getElem {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx} :
    {env : Env} → {Γ : TyCtx} → (henv : EnvTyping nsig Δ env Γ) →
    {l : Level} → {τ : Ty} → (hget : Γ[l]? = some τ) →
    ∃ (v : Value) (_ : env[l]? = some v) (hv : TypingValue nsig Δ v τ),
      ∀ ρ, denoteValue nets hv ρ = (denoteEnv nets henv ρ).get hget
  | _, _, .nil, _, _, hget => by cases hget
  | _, _, .snoc (env := env) (Γ := Γ) (v := v) henv hv, l, τ, hget => by
      have hlen : env.length = Γ.length := envTyping_length henv
      by_cases hlt : l < Γ.length
      · have hget' : Γ[l]? = some τ := by
          rw [List.getElem?_append_left hlt] at hget
          exact hget
        obtain ⟨v', hv'get, hv', hden⟩ := envTyping_getElem nets henv hget'
        refine ⟨v', ?_, hv', fun ρ => ?_⟩
        · rw [List.getElem?_append_left (hlen.symm ▸ hlt)]; exact hv'get
        · rw [denoteEnv_snoc, EnvVal.get_snoc_of_lt _ _ hget' hget, hden ρ]
      · have hl_le : Γ.length ≤ l := Nat.le_of_not_lt hlt
        have hget_r := hget
        rw [List.getElem?_append_right hl_le] at hget_r
        have hl_eq : l = Γ.length := by
          by_contra hne
          have hgt : Γ.length < l := Nat.lt_of_le_of_ne hl_le (Ne.symm hne)
          have hge : 1 ≤ l - Γ.length := Nat.sub_pos_of_lt hgt
          rw [List.getElem?_eq_none (by simpa using hge)] at hget_r
          cases hget_r
        subst hl_eq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget_r
        subst hget_r
        refine ⟨v, ?_, hv, fun ρ => ?_⟩
        · rw [← hlen, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
        · rw [denoteEnv_snoc, EnvVal.get_snoc_self]

/-- Helper: `mapMVal` soundness over a `VecTyping`. -/
private theorem mapMVal_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ₁ τ₂ : Ty} {F : EnvVal Δ → τ₁.Denote → τ₂.Denote} {step : Value → Option Value}
    (hstep : ∀ v v' (hv : TypingValue nsig Δ v τ₁), step v = some v' →
      ∃ (hv' : TypingValue nsig Δ v' τ₂),
        ∀ ρ, denoteValue nets hv' ρ = F ρ (denoteValue nets hv ρ)) :
    {n : ℕ} → {vs vs' : List Value} → (hvs : VecTyping nsig Δ τ₁ n vs) →
    mapMVal step vs = some vs' →
    ∃ (hvs' : VecTyping nsig Δ τ₂ n vs'),
      ∀ ρ, denoteVec nets hvs' ρ = fun i => F ρ (denoteVec nets hvs ρ i)
  | 0, [], _, .nil, h => by
      simp only [mapMVal, Option.some.injEq] at h
      subst h
      exact ⟨.nil, fun _ => funext fun i => Fin.elim0 i⟩
  | _ + 1, v :: vs, vs', .cons hv hvs, h => by
      simp only [mapMVal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      rcases h with ⟨v', hv'eq, rest, hrest_eq, rfl⟩
      obtain ⟨hv', hv'_den⟩ := hstep v v' hv hv'eq
      obtain ⟨hrest, hrest_den⟩ := mapMVal_sound nets hstep hvs hrest_eq
      refine ⟨.cons hv' hrest, fun ρ => funext fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hv'_den ρ
      · simpa using congrFun (hrest_den ρ) j

/-- Helper: `foldrMVal` soundness over a `VecTyping`. -/
private theorem foldrMVal_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ₁ τ₂ : Ty} {F : EnvVal Δ → τ₁.Denote → τ₂.Denote → τ₂.Denote}
    {step : Value → Value → Option Value}
    (hstep : ∀ v acc res (hv : TypingValue nsig Δ v τ₁) (hacc : TypingValue nsig Δ acc τ₂),
      step v acc = some res →
      ∃ (hres : TypingValue nsig Δ res τ₂),
        ∀ ρ, denoteValue nets hres ρ = F ρ (denoteValue nets hv ρ) (denoteValue nets hacc ρ))
    {init : Value} (hinit : TypingValue nsig Δ init τ₂) :
    {n : ℕ} → {vs : List Value} → {res : Value} → (hvs : VecTyping nsig Δ τ₁ n vs) →
    foldrMVal step init vs = some res →
    ∃ (hres : TypingValue nsig Δ res τ₂),
      ∀ ρ, denoteValue nets hres ρ =
        Fin.foldr n (fun i acc => F ρ (denoteVec nets hvs ρ i) acc) (denoteValue nets hinit ρ)
  | 0, [], _, .nil, h => by
      simp only [foldrMVal, Option.some.injEq] at h
      subst h
      exact ⟨hinit, fun _ => rfl⟩
  | _ + 1, v :: vs, res, .cons hv hvs, h => by
      simp only [foldrMVal, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      rcases h with ⟨acc, hacc_eq, hres_eq⟩
      obtain ⟨hacc, hacc_den⟩ := foldrMVal_sound nets hstep hinit hvs hacc_eq
      obtain ⟨hres, hres_den⟩ := hstep v acc res hv hacc hres_eq
      refine ⟨hres, fun ρ => ?_⟩
      rw [hres_den ρ, hacc_den ρ, Fin.foldr_succ]
      simp

/-- Helper: `zipWithMVal` soundness over two `VecTyping`s. -/
private theorem zipWithMVal_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ₁ τ₂ τ₃ : Ty} {F : EnvVal Δ → τ₁.Denote → τ₂.Denote → τ₃.Denote}
    {step : Value → Value → Option Value}
    (hstep : ∀ x y res (hx : TypingValue nsig Δ x τ₁) (hy : TypingValue nsig Δ y τ₂),
      step x y = some res →
      ∃ (hres : TypingValue nsig Δ res τ₃),
        ∀ ρ, denoteValue nets hres ρ = F ρ (denoteValue nets hx ρ) (denoteValue nets hy ρ)) :
    {n : ℕ} → {xs ys zs : List Value} →
    (hxs : VecTyping nsig Δ τ₁ n xs) → (hys : VecTyping nsig Δ τ₂ n ys) →
    zipWithMVal step xs ys = some zs →
    ∃ (hzs : VecTyping nsig Δ τ₃ n zs),
      ∀ ρ, denoteVec nets hzs ρ = fun i => F ρ (denoteVec nets hxs ρ i) (denoteVec nets hys ρ i)
  | 0, [], [], _, .nil, .nil, h => by
      simp only [zipWithMVal, Option.some.injEq] at h
      subst h
      exact ⟨.nil, fun _ => funext fun i => Fin.elim0 i⟩
  | _ + 1, x :: xs, y :: ys, zs, .cons hx hxs, .cons hy hys, h => by
      simp only [zipWithMVal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      rcases h with ⟨v, hveq, rest, hrest_eq, rfl⟩
      obtain ⟨hv, hv_den⟩ := hstep x y v hx hy hveq
      obtain ⟨hrest, hrest_den⟩ := zipWithMVal_sound nets hstep hxs hys hrest_eq
      refine ⟨.cons hv hrest, fun ρ => funext fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hv_den ρ
      · simpa using congrFun (hrest_den ρ) j

/-- Helper: appending an argument onto a `SpineTyping`. -/
private def SpineTyping.snoc {nsig : NetworkSig} {Δ : TyCtx} {τ₁ τ₂ : Ty} {a : Value} :
    {τ₀ : Ty} → {sp : List Value} →
    SpineTyping nsig Δ τ₀ sp (.fn τ₁ τ₂) → TypingValue nsig Δ a τ₁ →
    SpineTyping nsig Δ τ₀ (sp ++ [a]) τ₂
  | _, _, .nil, ha => .cons ha .nil
  | _, _, .cons hb hsp, ha => .cons hb (hsp.snoc ha)

/-- Denotation of `SpineTyping.snoc`. -/
private theorem denoteSpine_snoc {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ₁ τ₂ : Ty} {a : Value} :
    {τ₀ : Ty} → {sp : List Value} →
    (hsp : SpineTyping nsig Δ τ₀ sp (.fn τ₁ τ₂)) → (ha : TypingValue nsig Δ a τ₁) →
    (ρ : EnvVal Δ) → (f : τ₀.Denote) →
    denoteSpine nets (hsp.snoc ha) ρ f = denoteSpine nets hsp ρ f (denoteValue nets ha ρ)
  | _, _, .nil, _, _, _ => by simp [SpineTyping.snoc]
  | _, _, .cons hb hsp, ha, ρ, f => by
    simp only [SpineTyping.snoc, denoteSpine_cons]
    exact denoteSpine_snoc nets hsp ha ρ (f (denoteValue nets hb ρ))

mutual
  /-- Fuel-bounded WHNF evaluator `evalExpr` (`eval`, Sections 3.2 & 3.9–3.10). -/
  @[expose] def evalExpr : ℕ → Env → Expr → Option Value
    | 0, _, _ => none
    | fuel + 1, env, e =>
      match e with
      | .lam b body => some (.lam b env body)
      | .app f arg => do
          let fv ← evalExpr fuel env f
          let av ← evalExpr fuel env arg
          applyVal fuel fv av
      | .var l => env[l]?
      | .realLit r => some (.realLit r)
      | .add e₁ e₂ => do
          let v₁ ← evalExpr fuel env e₁
          let v₂ ← evalExpr fuel env e₂
          some (evalAdd v₁ v₂)
      | .mul e₁ e₂ => do
          let v₁ ← evalExpr fuel env e₁
          let v₂ ← evalExpr fuel env e₂
          some (evalMul v₁ v₂)
      | .boolLit b => some (.boolLit b)
      | .not e₁ => do
          let v ← evalExpr fuel env e₁
          some (.not v)
      | .and e₁ e₂ => do
          let v₁ ← evalExpr fuel env e₁
          let v₂ ← evalExpr fuel env e₂
          some (.and v₁ v₂)
      | .or e₁ e₂ => do
          let v₁ ← evalExpr fuel env e₁
          let v₂ ← evalExpr fuel env e₂
          some (.or v₁ v₂)
      | .eq e₁ e₂ => do
          let v₁ ← evalExpr fuel env e₁
          let v₂ ← evalExpr fuel env e₂
          some (.eq v₁ v₂)
      | .neq e₁ e₂ => do
          let v₁ ← evalExpr fuel env e₁
          let v₂ ← evalExpr fuel env e₂
          some (.neq v₁ v₂)
      | .order op e₁ e₂ => do
          let v₁ ← evalExpr fuel env e₁
          let v₂ ← evalExpr fuel env e₂
          some (.order op v₁ v₂)
      | .ite c t f => do
          let vc ← evalExpr fuel env c
          let vt ← evalExpr fuel env t
          let vf ← evalExpr fuel env f
          some (.ite vc vt vf)
      | .forallE b body => some (.forallV b env body)
      | .existsE b body => some (.existsV b env body)
      | .indexLit i => some (.indexLit i)
      | .vecLit es => do
          let vs ← es.mapM (evalExpr fuel env)
          some (.vecLit vs)
      | .at xs i => do
          let vxs ← evalExpr fuel env xs
          let vi ← evalExpr fuel env i
          some (evalAt vxs vi)
      | .vecAdd xs ys => do
          let vxs ← evalExpr fuel env xs
          let vys ← evalExpr fuel env ys
          some (evalVecAdd vxs vys)
      | .vecEq xs ys => do
          let vxs ← evalExpr fuel env xs
          let vys ← evalExpr fuel env ys
          some (.vecEq vxs vys)
      | .vecNeq xs ys => do
          let vxs ← evalExpr fuel env xs
          let vys ← evalExpr fuel env ys
          some (.vecNeq vxs vys)
      | .map f xs => do
          let vf ← evalExpr fuel env f
          let vxs ← evalExpr fuel env xs
          match vxs with
          | .vecLit vs =>
              match mapMVal (applyVal fuel vf) vs with
              | some vs' => some (.vecLit vs')
              | none => some (.map vf (.vecLit vs))
          | _ => some (.map vf vxs)
      | .fold f init xs => do
          let vf ← evalExpr fuel env f
          let vi ← evalExpr fuel env init
          let vxs ← evalExpr fuel env xs
          match vxs with
          | .vecLit vs =>
              match foldrMVal (fun v acc => applyVal fuel vf v >>= fun f' => applyVal fuel f' acc)
                  vi vs with
              | some res => some res
              | none => some (.fold vf vi (.vecLit vs))
          | _ => some (.fold vf vi vxs)
      | .zipWith f xs ys => do
          let vf ← evalExpr fuel env f
          let vxs ← evalExpr fuel env xs
          let vys ← evalExpr fuel env ys
          match vxs, vys with
          | .vecLit vs₁, .vecLit vs₂ => do
              let vs' ← zipWithMVal
                (fun x y => applyVal fuel vf x >>= fun f' => applyVal fuel f' y) vs₁ vs₂
              some (.vecLit vs')
          | _, _ => none
      | .netApp name arg => do
          let varg ← evalExpr fuel env arg
          some (.netApp name varg)

  /-- Fuel-bounded function-value application (`applyVal`). -/
  @[expose] def applyVal : ℕ → Value → Value → Option Value
    | 0, _, _ => none
    | fuel + 1, f, arg =>
      match f with
      | .lam _ env body => evalExpr fuel (env ++ [arg]) body
      | .var l sp => some (.var l (sp ++ [arg]))
      | .ite c t f' => do
          let t' ← applyVal fuel t arg
          let f'' ← applyVal fuel f' arg
          some (.ite c t' f'')
      | _ => none
end

/-- Total fuel-bounded `evalMap` with sound fallback to `.map f xs` if fuel runs out or `xs` is
not a vector literal. -/
@[expose] def evalMap (fuel : ℕ) (f xs : Value) : Value :=
  match xs with
  | .vecLit vs =>
      match mapMVal (applyVal fuel f) vs with
      | some vs' => .vecLit vs'
      | none => .map f (.vecLit vs)
  | _ => .map f xs

/-- Total fuel-bounded `evalFold` (`evalFold`, Section 3.7, `main.tex:973`) with sound fallback
to `.fold f init xs` if fuel runs out or `xs` is not a vector literal. -/
@[expose] def evalFold (fuel : ℕ) (f init xs : Value) : Value :=
  match xs with
  | .vecLit vs =>
      match foldrMVal (fun v acc => applyVal fuel f v >>= fun f' => applyVal fuel f' acc)
          init vs with
      | some res => res
      | none => .fold f init (.vecLit vs)
  | _ => .fold f init xs

/-- Helper: `List.mapM (evalExpr fuel env)` soundness on `ExprVecTyping`. -/
private theorem evalExprVec_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ Γ : TyCtx}
    {env : Env} (henv : EnvTyping nsig Δ env Γ) {fuel : ℕ}
    (ih : ∀ {e : Expr} {τ : Ty} {v : Value} (he : TypingExpr nsig Γ e τ),
      evalExpr fuel env e = some v →
      ∃ (hv : TypingValue nsig Δ v τ),
        ∀ ρ, denoteValue nets hv ρ = denoteExpr nets he (denoteEnv nets henv ρ)) :
    {τ : Ty} → {n : ℕ} → {es : List Expr} → {vs : List Value} →
    (hes : ExprVecTyping nsig Γ τ n es) → es.mapM (evalExpr fuel env) = some vs →
    ∃ (hvs : VecTyping nsig Δ τ n vs),
      ∀ ρ, denoteVec nets hvs ρ = denoteExprVec nets hes (denoteEnv nets henv ρ)
  | _, 0, [], _, .nil, h => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact ⟨.nil, fun _ => by simp [denoteExprVec]⟩
  | _, _ + 1, _ :: _, _, .cons he hes, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨v, hveq, rest, hrest_eq, rfl⟩
      obtain ⟨hv, hv_den⟩ := ih he hveq
      obtain ⟨hrest, hrest_den⟩ := evalExprVec_sound nets henv ih hes hrest_eq
      refine ⟨.cons hv hrest, fun ρ => ?_⟩
      simp only [denoteVec_cons, denoteExprVec, hv_den ρ, hrest_den ρ]

/-- Joint soundness induction for `evalExpr` and `applyVal` for every fuel bound `fuel : ℕ`. -/
private theorem eval_and_apply_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) (fuel : ℕ) :
    (∀ {Δ Γ : TyCtx} {env : Env} {e : Expr} {τ : Ty} {v : Value}
      (henv : EnvTyping nsig Δ env Γ) (he : TypingExpr nsig Γ e τ),
      evalExpr fuel env e = some v →
      ∃ (hv : TypingValue nsig Δ v τ),
        ∀ ρ, denoteValue nets hv ρ = denoteExpr nets he (denoteEnv nets henv ρ)) ∧
    (∀ {Δ : TyCtx} {f arg res : Value} {τ₁ τ₂ : Ty}
      (hf : TypingValue nsig Δ f (.fn τ₁ τ₂)) (harg : TypingValue nsig Δ arg τ₁),
      applyVal fuel f arg = some res →
      ∃ (hres : TypingValue nsig Δ res τ₂),
        ∀ ρ, denoteValue nets hres ρ = denoteValue nets hf ρ (denoteValue nets harg ρ)) := by
  induction fuel with
  | zero =>
    exact ⟨fun _ _ h => by simp [evalExpr] at h, fun _ _ h => by simp [applyVal] at h⟩
  | succ fuel ih =>
    obtain ⟨ih_eval, ih_apply⟩ := ih
    refine ⟨?_, ?_⟩
    · intro Δ Γ env e τ v henv he h
      cases he with
      | lam hbody =>
        simp only [evalExpr, Option.some.injEq] at h
        subst h
        exact ⟨.lam henv hbody, fun _ => by simp [denoteExpr]⟩
      | app hf harg =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        rcases h with ⟨fv, hfv, av, hav, happ⟩
        obtain ⟨hfv', hfv_den⟩ := ih_eval henv hf hfv
        obtain ⟨hav', hav_den⟩ := ih_eval henv harg hav
        obtain ⟨hres, hres_den⟩ := ih_apply hfv' hav' happ
        exact ⟨hres, fun ρ => by rw [hres_den ρ, hfv_den ρ, hav_den ρ]; rfl⟩
      | var hget =>
        simp only [evalExpr] at h
        obtain ⟨v', hv'eq, hv', hv'_den⟩ := envTyping_getElem nets henv hget
        rw [hv'eq] at h
        cases Option.some.inj h
        exact ⟨hv', fun ρ => by simpa [denoteExpr] using hv'_den ρ⟩
      | realLit r =>
        simp only [evalExpr, Option.some.injEq] at h
        subst h
        exact ⟨.realLit r, fun _ => by simp [denoteExpr]⟩
      | add h₁ h₂ =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        obtain ⟨hv₁', hd₁⟩ := ih_eval henv h₁ hv₁
        obtain ⟨hv₂', hd₂⟩ := ih_eval henv h₂ hv₂
        obtain ⟨hsum, hsum_den⟩ := evalAdd_sound nets hv₁' hv₂'
        exact ⟨hsum, fun ρ => by rw [hsum_den ρ, hd₁ ρ, hd₂ ρ]; rfl⟩
      | mul h₁ h₂ =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        obtain ⟨hv₁', hd₁⟩ := ih_eval henv h₁ hv₁
        obtain ⟨hv₂', hd₂⟩ := ih_eval henv h₂ hv₂
        obtain ⟨hprod, hprod_den⟩ := evalMul_sound nets hv₁' hv₂'
        exact ⟨hprod, fun ρ => by rw [hprod_den ρ, hd₁ ρ, hd₂ ρ]; rfl⟩
      | boolLit b =>
        simp only [evalExpr, Option.some.injEq] at h
        subst h
        exact ⟨.boolLit b, fun _ => by simp [denoteExpr]⟩
      | not h₁ =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨v₁, hv₁, rfl⟩
        obtain ⟨hv₁', hd₁⟩ := ih_eval henv h₁ hv₁
        exact ⟨.not hv₁', fun ρ => by simp [denoteExpr, hd₁ ρ]⟩
      | and h₁ h₂ =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        obtain ⟨hv₁', hd₁⟩ := ih_eval henv h₁ hv₁
        obtain ⟨hv₂', hd₂⟩ := ih_eval henv h₂ hv₂
        exact ⟨.and hv₁' hv₂', fun ρ => by simp [denoteExpr, hd₁ ρ, hd₂ ρ]⟩
      | or h₁ h₂ =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        obtain ⟨hv₁', hd₁⟩ := ih_eval henv h₁ hv₁
        obtain ⟨hv₂', hd₂⟩ := ih_eval henv h₂ hv₂
        exact ⟨.or hv₁' hv₂', fun ρ => by simp [denoteExpr, hd₁ ρ, hd₂ ρ]⟩
      | eq h₁ h₂ =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        obtain ⟨hv₁', hd₁⟩ := ih_eval henv h₁ hv₁
        obtain ⟨hv₂', hd₂⟩ := ih_eval henv h₂ hv₂
        exact ⟨.eq hv₁' hv₂', fun ρ => by simp [denoteExpr, hd₁ ρ, hd₂ ρ]⟩
      | neq h₁ h₂ =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        obtain ⟨hv₁', hd₁⟩ := ih_eval henv h₁ hv₁
        obtain ⟨hv₂', hd₂⟩ := ih_eval henv h₂ hv₂
        exact ⟨.neq hv₁' hv₂', fun ρ => by simp [denoteExpr, hd₁ ρ, hd₂ ρ]⟩
      | order op h₁ h₂ =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        obtain ⟨hv₁', hd₁⟩ := ih_eval henv h₁ hv₁
        obtain ⟨hv₂', hd₂⟩ := ih_eval henv h₂ hv₂
        exact ⟨.order op hv₁' hv₂', fun ρ => by simp [denoteExpr, hd₁ ρ, hd₂ ρ]⟩
      | ite hc ht hf =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨vc, hvc, vt, hvt, vf, hvf, rfl⟩
        obtain ⟨hvc', hdc⟩ := ih_eval henv hc hvc
        obtain ⟨hvt', hdt⟩ := ih_eval henv ht hvt
        obtain ⟨hvf', hdf⟩ := ih_eval henv hf hvf
        exact ⟨.ite hvc' hvt' hvf', fun ρ => by
          simp only [denoteValue_ite, denoteExpr]
          rw [hdc ρ, hdt ρ, hdf ρ]⟩
      | forallE hbody =>
        simp only [evalExpr, Option.some.injEq] at h
        subst h
        exact ⟨.forallV henv hbody, fun ρ => by rw [denoteValue_forallV]; rfl⟩
      | existsE hbody =>
        simp only [evalExpr, Option.some.injEq] at h
        subst h
        exact ⟨.existsV henv hbody, fun ρ => by rw [denoteValue_existsV]; rfl⟩
      | indexLit hi =>
        simp only [evalExpr, Option.some.injEq] at h
        subst h
        exact ⟨.indexLit hi, fun _ => by simp [denoteExpr]⟩
      | vecLit hes =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨vs, hvs, rfl⟩
        obtain ⟨hvs', hden⟩ := evalExprVec_sound nets henv (fun h' => ih_eval henv h') hes hvs
        exact ⟨.vecLit hvs', fun ρ => by simp [denoteExpr, hden ρ]⟩
      | «at» hxs hi =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨vxs, hvxs, vi, hvi, rfl⟩
        obtain ⟨hvxs', hdxs⟩ := ih_eval henv hxs hvxs
        obtain ⟨hvi', hdi⟩ := ih_eval henv hi hvi
        obtain ⟨hat, hat_den⟩ := evalAt_sound nets hvxs' hvi'
        exact ⟨hat, fun ρ => by rw [hat_den ρ, hdxs ρ, hdi ρ]; rfl⟩
      | vecAdd hxs hys =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨vxs, hvxs, vys, hvys, rfl⟩
        obtain ⟨hvxs', hdxs⟩ := ih_eval henv hxs hvxs
        obtain ⟨hvys', hdys⟩ := ih_eval henv hys hvys
        obtain ⟨hva, hva_den⟩ := evalVecAdd_sound nets hvxs' hvys'
        exact ⟨hva, fun ρ => by rw [hva_den ρ, hdxs ρ, hdys ρ]; rfl⟩
      | vecEq hxs hys =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨vxs, hvxs, vys, hvys, rfl⟩
        obtain ⟨hvxs', hdxs⟩ := ih_eval henv hxs hvxs
        obtain ⟨hvys', hdys⟩ := ih_eval henv hys hvys
        exact ⟨.vecEq hvxs' hvys', fun ρ => by simp [denoteExpr, hdxs ρ, hdys ρ]⟩
      | vecNeq hxs hys =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨vxs, hvxs, vys, hvys, rfl⟩
        obtain ⟨hvxs', hdxs⟩ := ih_eval henv hxs hvxs
        obtain ⟨hvys', hdys⟩ := ih_eval henv hys hvys
        exact ⟨.vecNeq hvxs' hvys', fun ρ => by simp [denoteExpr, hdxs ρ, hdys ρ]⟩
      | map hf hxs =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        rcases h with ⟨vf, hvf, vxs, hvxs, hres⟩
        obtain ⟨hvf', hdf⟩ := ih_eval henv hf hvf
        obtain ⟨hvxs', hdxs⟩ := ih_eval henv hxs hvxs
        cases vxs with
        | vecLit vs =>
          cases hvxs' with
          | vecLit hvs =>
            dsimp only at hres
            cases hm : mapMVal (applyVal fuel vf) vs with
            | none =>
              rw [hm] at hres
              cases Option.some.inj hres
              exact ⟨.map hvf' (.vecLit hvs), fun ρ => by simp [denoteExpr, hdf ρ, hdxs ρ]⟩
            | some vs' =>
              rw [hm] at hres
              cases Option.some.inj hres
              obtain ⟨hvs', hvs'_den⟩ := mapMVal_sound nets
                (F := fun ρ a => denoteValue nets hvf' ρ a)
                (fun _ _ hv happ => ih_apply hvf' hv happ) hvs hm
              exact ⟨.vecLit hvs', fun ρ => by
                simp only [denoteValue_vecLit, hvs'_den ρ]
                funext i
                rw [← denoteValue_vecLit nets hvs ρ, hdxs ρ, hdf ρ]
                rfl⟩
        | _ =>
          cases Option.some.inj hres
          exact ⟨.map hvf' hvxs', fun ρ => by simp [denoteExpr, hdf ρ, hdxs ρ]⟩
      | fold hf hinit hxs =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        rcases h with ⟨vf, hvf, vi, hvi, vxs, hvxs, hres⟩
        obtain ⟨hvf', hdf⟩ := ih_eval henv hf hvf
        obtain ⟨hvi', hdi⟩ := ih_eval henv hinit hvi
        obtain ⟨hvxs', hdxs⟩ := ih_eval henv hxs hvxs
        cases vxs with
        | vecLit vs =>
          cases hvxs' with
          | vecLit hvs =>
            dsimp only at hres
            cases hf_res : foldrMVal
                (fun v acc => (applyVal fuel vf v).bind fun f' => applyVal fuel f' acc) vi vs with
            | none =>
              rw [hf_res] at hres
              cases Option.some.inj hres
              exact ⟨.fold hvf' hvi' (.vecLit hvs),
                fun ρ => by simp [denoteExpr, hdf ρ, hdi ρ, hdxs ρ]⟩
            | some res' =>
              rw [hf_res] at hres
              cases Option.some.inj hres
              have hstep : ∀ v acc r (hv : TypingValue nsig Δ v _)
                  (hacc : TypingValue nsig Δ acc _),
                  ((applyVal fuel vf v).bind fun f' => applyVal fuel f' acc) = some r →
                  ∃ (hr : TypingValue nsig Δ r _),
                    ∀ ρ, denoteValue nets hr ρ =
                      denoteValue nets hvf' ρ (denoteValue nets hv ρ)
                        (denoteValue nets hacc ρ) := by
                intro v acc r hv hacc hs
                simp only [Option.bind_eq_some_iff] at hs
                rcases hs with ⟨f', hf'eq, hreq⟩
                obtain ⟨hf'', hdf''⟩ := ih_apply hvf' hv hf'eq
                obtain ⟨hr, hdr⟩ := ih_apply hf'' hacc hreq
                exact ⟨hr, fun ρ => by rw [hdr ρ, hdf'' ρ]⟩
              obtain ⟨hres', hres'_den⟩ := foldrMVal_sound nets
                (F := fun ρ a acc => denoteValue nets hvf' ρ a acc) hstep hvi' hvs hf_res
              exact ⟨hres', fun ρ => by
                rw [hres'_den ρ, hdi ρ]
                have hdxs' : denoteVec nets hvs ρ = denoteExpr nets hxs (denoteEnv nets henv ρ) :=
                  by simpa using hdxs ρ
                simp only [denoteExpr, hdf ρ, hdxs']⟩
        | _ =>
          cases Option.some.inj hres
          exact ⟨.fold hvf' hvi' hvxs', fun ρ => by simp [denoteExpr, hdf ρ, hdi ρ, hdxs ρ]⟩
      | zipWith hf hxs hys =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        rcases h with ⟨vf, hvf, vxs, hvxs, vys, hvys, hres⟩
        obtain ⟨hvf', hdf⟩ := ih_eval henv hf hvf
        obtain ⟨hvxs', hdxs⟩ := ih_eval henv hxs hvxs
        obtain ⟨hvys', hdys⟩ := ih_eval henv hys hvys
        cases hvxs' with
        | vecLit hvs₁ =>
          cases hvys' with
          | vecLit hvs₂ =>
            simp only [Option.bind_eq_some_iff, Option.some.injEq] at hres
            rcases hres with ⟨zs, hzs, rfl⟩
            have hstep : ∀ x y r (hx : TypingValue nsig Δ x _) (hy : TypingValue nsig Δ y _),
                (applyVal fuel vf x >>= fun f' => applyVal fuel f' y) = some r →
                ∃ (hr : TypingValue nsig Δ r _),
                  ∀ ρ, denoteValue nets hr ρ =
                    denoteValue nets hvf' ρ (denoteValue nets hx ρ) (denoteValue nets hy ρ) := by
              intro x y r hx hy hs
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
              rcases hs with ⟨f', hf'eq, hreq⟩
              obtain ⟨hf'', hdf''⟩ := ih_apply hvf' hx hf'eq
              obtain ⟨hr, hdr⟩ := ih_apply hf'' hy hreq
              exact ⟨hr, fun ρ => by rw [hdr ρ, hdf'' ρ]⟩
            obtain ⟨hzs', hzs'_den⟩ := zipWithMVal_sound nets
              (F := fun ρ a b => denoteValue nets hvf' ρ a b) hstep hvs₁ hvs₂ hzs
            exact ⟨.vecLit hzs', fun ρ => by
              simp only [denoteValue_vecLit, hzs'_den ρ]
              funext i
              rw [← denoteValue_vecLit nets hvs₁ ρ, ← denoteValue_vecLit nets hvs₂ ρ,
                hdxs ρ, hdys ρ, hdf ρ]
              rfl⟩
          | _ => simp at hres
        | _ => simp at hres
      | netApp hsig harg =>
        simp only [evalExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨varg, hvarg, rfl⟩
        obtain ⟨hvarg', hdarg⟩ := ih_eval henv harg hvarg
        exact ⟨.netApp hsig hvarg', fun ρ => by simp [denoteExpr, hdarg ρ]⟩
    · intro Δ f arg res τ₁ τ₂ hf harg h
      cases hf with
      | lam henv hbody =>
        simp only [applyVal] at h
        obtain ⟨hres, hres_den⟩ := ih_eval (.snoc henv harg) hbody h
        exact ⟨hres, fun ρ => by rw [hres_den ρ, denoteEnv_snoc, denoteValue_lam]⟩
      | var hget hsp =>
        simp only [applyVal, Option.some.injEq] at h
        subst h
        exact ⟨.var hget (hsp.snoc harg), fun ρ => by
          simp only [denoteValue_var, denoteSpine_snoc]⟩
      | ite hc ht hf' =>
        simp only [applyVal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        rcases h with ⟨t', ht', f'', hf'', rfl⟩
        obtain ⟨ht'', hdt⟩ := ih_apply ht harg ht'
        obtain ⟨hf''', hdf⟩ := ih_apply hf' harg hf''
        refine ⟨.ite hc ht'' hf''', fun ρ => ?_⟩
        simp only [denoteValue_ite, hdt ρ, hdf ρ]
        by_cases hcv : denoteValue nets hc ρ <;> simp [hcv]
      | «at» _ _ => simp [applyVal] at h
      | fold _ _ _ => simp [applyVal] at h

/-- **Soundness of `evalExpr`**: whenever `evalExpr fuel env e = some v`, the result `v` has the
same type and exact denotation as `e` under `denoteEnv`. -/
theorem evalExpr_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {fuel : ℕ}
    {Δ Γ : TyCtx} {env : Env} {e : Expr} {τ : Ty} {v : Value}
    (henv : EnvTyping nsig Δ env Γ) (he : TypingExpr nsig Γ e τ)
    (h : evalExpr fuel env e = some v) :
    ∃ (hv : TypingValue nsig Δ v τ),
      ∀ ρ, denoteValue nets hv ρ = denoteExpr nets he (denoteEnv nets henv ρ) :=
  (eval_and_apply_sound nets fuel).1 henv he h

/-- **Soundness of `applyVal`**: whenever `applyVal fuel f arg = some res`, the result `res` has
type `τ₂` and denotes `(denoteValue f ρ) (denoteValue arg ρ)`. -/
theorem applyVal_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) {fuel : ℕ}
    {Δ : TyCtx} {f arg res : Value} {τ₁ τ₂ : Ty}
    (hf : TypingValue nsig Δ f (.fn τ₁ τ₂)) (harg : TypingValue nsig Δ arg τ₁)
    (h : applyVal fuel f arg = some res) :
    ∃ (hres : TypingValue nsig Δ res τ₂),
      ∀ ρ, denoteValue nets hres ρ = denoteValue nets hf ρ (denoteValue nets harg ρ) :=
  (eval_and_apply_sound nets fuel).2 hf harg h

/-- **Soundness of `evalMap`**: preserves typing and exact denotation for every fuel bound. -/
theorem evalMap_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) (fuel : ℕ) {Δ : TyCtx}
    {τ₁ τ₂ : Ty} {n : ℕ} {f xs : Value}
    (hf : TypingValue nsig Δ f (.fn τ₁ τ₂)) (hxs : TypingValue nsig Δ xs (.vec τ₁ n)) :
    ∃ (h : TypingValue nsig Δ (evalMap fuel f xs) (.vec τ₂ n)),
      ∀ ρ, denoteValue nets h ρ = fun i => denoteValue nets hf ρ (denoteValue nets hxs ρ i) := by
  cases xs with
  | vecLit vs =>
    cases hxs with
    | vecLit hvs =>
      dsimp only [evalMap]
      cases hm : mapMVal (applyVal fuel f) vs with
      | none => exact ⟨.map hf (.vecLit hvs), fun _ => by simp⟩
      | some vs' =>
        obtain ⟨hvs', hvs'_den⟩ := mapMVal_sound nets
          (F := fun ρ a => denoteValue nets hf ρ a)
          (fun _ _ hv happ => applyVal_sound nets hf hv happ) hvs hm
        exact ⟨.vecLit hvs', fun ρ => by simpa using hvs'_den ρ⟩
  | _ => exact ⟨.map hf hxs, fun _ => by simp [evalMap]⟩

/-- **Soundness of `evalFold`**: preserves typing and exact denotation for every fuel bound. -/
theorem evalFold_sound {nsig : NetworkSig} (nets : NetworkInterp nsig) (fuel : ℕ) {Δ : TyCtx}
    {τ₁ τ₂ : Ty} {n : ℕ} {f init xs : Value}
    (hf : TypingValue nsig Δ f (.fn τ₁ (.fn τ₂ τ₂)))
    (hinit : TypingValue nsig Δ init τ₂)
    (hxs : TypingValue nsig Δ xs (.vec τ₁ n)) :
    ∃ (h : TypingValue nsig Δ (evalFold fuel f init xs) τ₂),
      ∀ ρ, denoteValue nets h ρ =
        Fin.foldr n (fun i acc => denoteValue nets hf ρ (denoteValue nets hxs ρ i) acc)
          (denoteValue nets hinit ρ) := by
  cases xs with
  | vecLit vs =>
    cases hxs with
    | vecLit hvs =>
      dsimp only [evalFold]
      cases hf_res : foldrMVal
          (fun v acc => applyVal fuel f v >>= fun f' => applyVal fuel f' acc) init vs with
      | none => exact ⟨.fold hf hinit (.vecLit hvs), fun _ => by simp⟩
      | some res' =>
        have hstep : ∀ v acc r (hv : TypingValue nsig Δ v _) (hacc : TypingValue nsig Δ acc _),
            (applyVal fuel f v >>= fun f' => applyVal fuel f' acc) = some r →
            ∃ (hr : TypingValue nsig Δ r _),
              ∀ ρ, denoteValue nets hr ρ =
                denoteValue nets hf ρ (denoteValue nets hv ρ) (denoteValue nets hacc ρ) := by
          intro v acc r hv hacc hs
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
          rcases hs with ⟨f', hf'eq, hreq⟩
          obtain ⟨hf'', hdf''⟩ := applyVal_sound nets hf hv hf'eq
          obtain ⟨hr, hdr⟩ := applyVal_sound nets hf'' hacc hreq
          exact ⟨hr, fun ρ => by rw [hdr ρ, hdf'' ρ]⟩
        obtain ⟨hres', hres'_den⟩ := foldrMVal_sound nets
          (F := fun ρ a acc => denoteValue nets hf ρ a acc) hstep hinit hvs hf_res
        exact ⟨hres', fun ρ => by simpa using hres'_den ρ⟩
  | _ => exact ⟨.fold hf hinit hxs, fun _ => by simp [evalFold]⟩

end Papers.arxiv_2402_01353
