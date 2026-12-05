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

public import Papers.arxiv_2402_01353.PostProcessing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semantic Network Application Deduplication and Verified Paper Specifications

This module formalizes the second Section 3.11 post-processing optimization — semantic
deduplication of provably equal neural network applications (`main.tex:1260-1267`, `example9`) —
together with concrete, non-degenerate verified formalizations of the paper's named specifications
(the Section 1 braking specification and `example4`–`example9`) and an end-to-end VNN-LIB pipeline
non-vacuity witness.

## Main definitions

* `LinearExpr.renameVar`, `Query.renameVars`, `dedupVecMap`, `dedupRealMap`,
  `dedupNetworkAppQuery`: variable renaming and semantic deduplication of duplicate network
  application records (`main.tex:1260-1267`).
* `paperSig`, `paperNets`, `paperNetsZero`, `paperNetsTwo`: concrete network signature and
  non-trivial affine/constant interpretations matching `main.tex:692-693`.
* `brakingSpec`, `example4Expr`–`example9Expr`, `affineProblemSpec`: formalized Vehicle
  specifications from `main.tex:544-546, 698-719, 1027, 1264`.

## Main results

* `dedupNetworkApp_eval_iff`, `dedupNetworkApp_equisat`: pointwise and existential
  equisatisfiability of semantic network application deduplication (`main.tex:1260-1267`).
* `brakingSpec_typed`, `example4_typed`–`example9_typed`, `affineProblemSpec_typed`:
  size-safe typing derivations in the empty context under `paperSig`.
* `example5_denote`, `example5_nonvacuous`, `example8_nonvacuous`: non-trivial semantic
  sensitivity witnesses.
* `end_to_end_vnn_pipeline_witness`: unconditional positive and negative non-vacuity witness
  bridging problem-space `Expr` denotation all the way to Figure 1 `VnnQuery.Satisfiable`.
-/

public section

namespace Papers.arxiv_2402_01353

/-! ### Section 3.11 (Part 2): Semantic Network Application Deduplication (`main.tex:1260-1267`) -/

/-- Rename variables in a `LinearExpr` via `f : Var → Var`. -/
@[expose] noncomputable def LinearExpr.renameVar {Var Const : Type*} (f : Var → Var)
    (e : LinearExpr Var Const) : LinearExpr Var Const :=
  ⟨Finsupp.mapDomain f e.coeffs, e.const⟩

/-- Exact scalar evaluation semantics of `LinearExpr.renameVar`. -/
theorem LinearExpr.evalReal_renameVar {Var : Type*} (f : Var → Var) (ρ : Var → ℝ)
    (e : LinearExpr Var ℝ) :
    (e.renameVar f).evalReal ρ = e.evalReal (fun v => ρ (f v)) := by
  simp only [LinearExpr.evalReal_eq_sum, LinearExpr.renameVar]
  rw [Finsupp.sum_mapDomain_index (fun _ => by ring) (fun _ _ _ => by ring)]

/-- Exact vector evaluation semantics of `LinearExpr.renameVar`. -/
theorem LinearExpr.evalVec_renameVar {Var : Type*} {n : ℕ} (f : Var → Var)
    (ρ : Var → Fin n → ℝ) (e : LinearExpr Var (Fin n → ℝ)) (i : Fin n) :
    (e.renameVar f).evalVec ρ i = e.evalVec (fun v => ρ (f v)) i := by
  simp only [LinearExpr.evalVec_eq_sum, LinearExpr.renameVar]
  rw [Finsupp.sum_mapDomain_index (fun _ => by ring) (fun _ _ _ => by ring)]

/-- Rename scalar and vector variables across a `Query`. -/
@[expose] noncomputable def Query.renameVars (fR : RealVar → RealVar)
    (fV : VectorVar → VectorVar) : Query → Query
  | .atom (.re eq) => .atom (.re ⟨eq.expr.renameVar fR⟩)
  | .atom (.ri ineq) => .atom (.ri ⟨ineq.op, ineq.expr.renameVar fR⟩)
  | .atom (.ve veq) => .atom (.ve ⟨veq.dim, veq.expr.renameVar fV⟩)
  | .conj l r => .conj (Query.renameVars fR fV l) (Query.renameVars fR fV r)
  | .disj l r => .disj (Query.renameVars fR fV l) (Query.renameVars fR fV r)

/-- Exact evaluation semantics of `Query.renameVars`. -/
theorem Query.eval_renameVars (fR : RealVar → RealVar) (fV : VectorVar → VectorVar)
    (ρR : RealVar → ℝ) (ρV : VectorVar → (n : ℕ) → Fin n → ℝ) (q : Query) :
    Query.eval ρR ρV (Query.renameVars fR fV q) ↔ Query.eval (fun v => ρR (fR v))
      (fun v n => ρV (fV v) n) q := by
  induction q with
  | atom a =>
    cases a with
    | re eq =>
      simp only [Query.renameVars, Query.eval_atom, Assertion.eval_re, RealEquality.eval_iff,
        LinearExpr.evalReal_renameVar]
    | ri ineq =>
      simp only [Query.renameVars, Query.eval_atom, Assertion.eval_ri, RealInequality.eval_iff,
        LinearExpr.evalReal_renameVar]
    | ve veq =>
      simp only [Query.renameVars, Query.eval_atom, Assertion.eval_ve, VectorEquality.eval_iff]
      exact forall_congr' fun i => by rw [LinearExpr.evalVec_renameVar]
  | conj l r ihl ihr =>
    simp only [Query.renameVars, Query.eval_conj]
    exact and_congr ihl ihr
  | disj l r ihl ihr =>
    simp only [Query.renameVars, Query.eval_disj]
    exact or_congr ihl ihr

/-- Rename vector variables of duplicate network application `rec₂` to those of `rec₁`. -/
@[expose] def dedupVecMap (rec₁ rec₂ : NetworkAppRecord) (v : VectorVar) : VectorVar :=
  if v = rec₂.inputVar then rec₁.inputVar
  else if v = rec₂.outputVar then rec₁.outputVar
  else v

/-- Rename element scalar variables of duplicate network application `rec₂` to those of `rec₁`. -/
@[expose] def dedupRealMap (ctx : Ctx) (rec₁ rec₂ : NetworkAppRecord) (r : RealVar) : RealVar :=
  if hdim_in : rec₁.inputDim = rec₂.inputDim then
    match (List.finRange rec₂.inputDim).find?
        (fun i => ctxElemAt ctx rec₂.inputDim rec₂.inputVar i == r) with
    | some i => ctxElemAt ctx rec₁.inputDim rec₁.inputVar ⟨i.1, hdim_in.symm ▸ i.2⟩
    | none =>
      if hdim_out : rec₁.outputDim = rec₂.outputDim then
        match (List.finRange rec₂.outputDim).find?
            (fun j => ctxElemAt ctx rec₂.outputDim rec₂.outputVar j == r) with
        | some j => ctxElemAt ctx rec₁.outputDim rec₁.outputVar ⟨j.1, hdim_out.symm ▸ j.2⟩
        | none => r
      else r
  else r

/-- Semantically deduplicate network application `rec₂` into `rec₁` throughout a query `q`
(Section 3.11, `main.tex:1260-1267`). -/
@[expose] noncomputable def dedupNetworkAppQuery (ctx : Ctx) (rec₁ rec₂ : NetworkAppRecord)
    (q : Query) : Query :=
  q.renameVars (dedupRealMap ctx rec₁ rec₂) (dedupVecMap rec₁ rec₂)

/-- **Pointwise Soundness of Semantic Network Application Deduplication** (`main.tex:1260-1267`):
whenever two recorded applications `rec₁, rec₂ ∈ ctx.networkApps` of the same network receive
semantically equal inputs under a `CtxCoherent` valuation `ρ`, deduplicating `rec₂` into `rec₁`
preserves exact query evaluation. -/
theorem dedupNetworkApp_eval_iff {nsig : NetworkSig} {nets : NetworkInterp nsig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) {rec₁ rec₂ : NetworkAppRecord}
    (hrec₁ : rec₁ ∈ ctx.networkApps) (hrec₂ : rec₂ ∈ ctx.networkApps)
    (hid : rec₁.networkId = rec₂.networkId)
    (hdim_in : rec₁.inputDim = rec₂.inputDim)
    (hdim_out : rec₁.outputDim = rec₂.outputDim)
    {ρ : EnvVal ctx.boundVars} (hcoh : CtxCoherent nets ctx ρ)
    (hinput_eq : ∀ i : Fin rec₂.inputDim,
      extractVecVal ρ rec₁.inputVar rec₁.inputDim ⟨i.1, hdim_in.symm ▸ i.2⟩ =
        extractVecVal ρ rec₂.inputVar rec₂.inputDim i)
    (q : Query) :
    Query.eval (extractRealVal ρ) (extractVecVal ρ) (dedupNetworkAppQuery ctx rec₁ rec₂ q) ↔
      Query.eval (extractRealVal ρ) (extractVecVal ρ) q := by
  obtain ⟨hsig₁, hi₁, ho₁⟩ := hinv.wf.networkApps_valid rec₁ hrec₁
  obtain ⟨hsig₂, hi₂, ho₂⟩ := hinv.wf.networkApps_valid rec₂ hrec₂
  have houtput_eq : ∀ j : Fin rec₂.outputDim,
      extractVecVal ρ rec₁.outputVar rec₁.outputDim ⟨j.1, hdim_out.symm ▸ j.2⟩ =
        extractVecVal ρ rec₂.outputVar rec₂.outputDim j := by
    intro j
    rw [extractVecVal_get ρ ho₁, extractVecVal_get ρ ho₂,
      hcoh.network_eq rec₁ hrec₁ hsig₁ hi₁ ho₁, hcoh.network_eq rec₂ hrec₂ hsig₂ hi₂ ho₂]
    have hnet_eq : ∀ (nid₁ nid₂ m₁ m₂ n₁ n₂ : ℕ)
        (hnid : nid₁ = nid₂) (hm : m₁ = m₂) (hn : n₁ = n₂)
        (hs₁ : nsig nid₁ = some (m₁, n₁)) (hs₂ : nsig nid₂ = some (m₂, n₂))
        (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ)
        (hx : ∀ i : Fin m₂, x₁ ⟨i.1, hm.symm ▸ i.2⟩ = x₂ i) (k : Fin n₂),
        nets.eval nid₁ m₁ n₁ hs₁ x₁ ⟨k.1, hn.symm ▸ k.2⟩ = nets.eval nid₂ m₂ n₂ hs₂ x₂ k := by
      intro nid₁ nid₂ m₁ m₂ n₁ n₂ hnid hm hn; subst hnid; subst hm; subst hn
      intro hs₁ hs₂ x₁ x₂ hx k
      have hx' : x₁ = x₂ := funext hx
      subst hx'; rfl
    exact hnet_eq _ _ _ _ _ _ hid hdim_in hdim_out hsig₁ hsig₂ _ _
      (fun i => by rw [← extractVecVal_get ρ hi₁, ← extractVecVal_get ρ hi₂]; exact hinput_eq i) j
  rw [dedupNetworkAppQuery, Query.eval_renameVars]
  have hR_eq : (fun v => extractRealVal ρ (dedupRealMap ctx rec₁ rec₂ v)) = extractRealVal ρ := by
    funext r
    dsimp only [dedupRealMap]
    simp only [hdim_in, hdim_out, ↓reduceDIte]
    cases hfin : (List.finRange rec₂.inputDim).find?
        (fun i => ctxElemAt ctx rec₂.inputDim rec₂.inputVar i == r) with
    | some i =>
      have hr : ctxElemAt ctx rec₂.inputDim rec₂.inputVar i = r := by
        simpa using List.find?_some hfin
      rw [← extractVecVal_eq_extractRealVal_ctxElemAt hinv hcoh hi₁, hinput_eq i,
        extractVecVal_eq_extractRealVal_ctxElemAt hinv hcoh hi₂, hr]
    | none =>
      dsimp only
      cases hfout : (List.finRange rec₂.outputDim).find?
          (fun j => ctxElemAt ctx rec₂.outputDim rec₂.outputVar j == r) with
      | some j =>
        have hr : ctxElemAt ctx rec₂.outputDim rec₂.outputVar j = r := by
          simpa using List.find?_some hfout
        rw [← extractVecVal_eq_extractRealVal_ctxElemAt hinv hcoh ho₁, houtput_eq j,
          extractVecVal_eq_extractRealVal_ctxElemAt hinv hcoh ho₂, hr]
      | none => rfl
  have hV_eq : (fun v n => extractVecVal ρ (dedupVecMap rec₁ rec₂ v) n) = extractVecVal ρ := by
    funext v n
    dsimp only [dedupVecMap]
    split_ifs with h1 h2
    · subst h1
      by_cases hn : n = rec₂.inputDim
      · subst hn
        have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂),
            extractVecVal ρ rec₁.inputVar m₂ =
              fun i => extractVecVal ρ rec₁.inputVar m₁ ⟨i.1, hm.symm ▸ i.2⟩ := by
          intro m₁ m₂ hm; subst hm; rfl
        rw [hcast _ _ hdim_in]; exact funext hinput_eq
      · have hne1 : ctx.boundVars[rec₁.inputVar]? ≠ some (.vec .real n) := by
          rw [hi₁]; intro h; have hty := Option.some.inj h
          injection hty with _ heq; exact hn (heq.symm.trans hdim_in)
        have hne2 : ctx.boundVars[rec₂.inputVar]? ≠ some (.vec .real n) := by
          rw [hi₂]; intro h; have hty := Option.some.inj h
          injection hty with _ heq; exact hn heq.symm
        rw [extractVecVal_eq_zero_of_ne ρ hne1, extractVecVal_eq_zero_of_ne ρ hne2]
    · subst h2
      by_cases hn : n = rec₂.outputDim
      · subst hn
        have hcast : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂),
            extractVecVal ρ rec₁.outputVar m₂ =
              fun j => extractVecVal ρ rec₁.outputVar m₁ ⟨j.1, hm.symm ▸ j.2⟩ := by
          intro m₁ m₂ hm; subst hm; rfl
        rw [hcast _ _ hdim_out]; exact funext houtput_eq
      · have hne1 : ctx.boundVars[rec₁.outputVar]? ≠ some (.vec .real n) := by
          rw [ho₁]; intro h; have hty := Option.some.inj h
          injection hty with _ heq; exact hn (heq.symm.trans hdim_out)
        have hne2 : ctx.boundVars[rec₂.outputVar]? ≠ some (.vec .real n) := by
          rw [ho₂]; intro h; have hty := Option.some.inj h
          injection hty with _ heq; exact hn heq.symm
        rw [extractVecVal_eq_zero_of_ne ρ hne1, extractVecVal_eq_zero_of_ne ρ hne2]
    · rfl
  rw [hR_eq, hV_eq]

/-- **Equisatisfiability of Semantic Network Deduplication** (`main.tex:1260-1267`):
removing duplicate network application `rec₂` from `ctx.networkApps` while renaming its variables
to `rec₁` preserves exact existential satisfiability over `CtxCoherent` whenever `q` semantically
entails equal inputs on `rec₁` and `rec₂`. -/
theorem dedupNetworkApp_equisat {nsig : NetworkSig} {nets : NetworkInterp nsig} {ctx : Ctx}
    (hinv : ctx.CompilerInv nsig) (hdist : ctx.NetworkAppsDistinct)
    {rec₁ rec₂ : NetworkAppRecord}
    (hrec₁ : rec₁ ∈ ctx.networkApps) (hrec₂ : rec₂ ∈ ctx.networkApps) (hne_rec : rec₁ ≠ rec₂)
    (hid : rec₁.networkId = rec₂.networkId)
    (hdim_in : rec₁.inputDim = rec₂.inputDim)
    (hdim_out : rec₁.outputDim = rec₂.outputDim)
    {q : Query}
    (hentails : ∀ ρ, CtxCoherent nets ctx ρ →
      Query.eval (extractRealVal ρ) (extractVecVal ρ) q →
      ∀ i : Fin rec₂.inputDim,
        extractVecVal ρ rec₁.inputVar rec₁.inputDim ⟨i.1, hdim_in.symm ▸ i.2⟩ =
          extractVecVal ρ rec₂.inputVar rec₂.inputDim i) :
    let ctx' : Ctx :=
      { ctx with networkApps := ctx.networkApps.filter (fun r => decide (r ≠ rec₂)) }
    (∃ ρ, CtxCoherent nets ctx ρ ∧ Query.eval (extractRealVal ρ) (extractVecVal ρ) q) ↔
    (∃ ρ, CtxCoherent nets ctx' ρ ∧
      Query.eval (extractRealVal ρ) (extractVecVal ρ) (dedupNetworkAppQuery ctx rec₁ rec₂ q)) := by
  classical
  dsimp only
  set ctx' : Ctx :=
    { ctx with networkApps := ctx.networkApps.filter (fun r => decide (r ≠ rec₂)) }
  have hrec₁' : rec₁ ∈ ctx'.networkApps := by
    simp [ctx', List.mem_filter, hrec₁, hne_rec]
  constructor
  · rintro ⟨ρ, hcoh, hq⟩
    have hcoh' : CtxCoherent nets ctx' ρ :=
      ⟨hcoh.vec_elem_eq, fun r hr => hcoh.network_eq r (List.mem_filter.1 hr).1⟩
    refine ⟨ρ, hcoh', ?_⟩
    exact (dedupNetworkApp_eval_iff hinv hrec₁ hrec₂ hid hdim_in hdim_out hcoh
      (hentails ρ hcoh hq) q).2 hq
  · rintro ⟨ρ, hcoh', hq'⟩
    obtain ⟨hsig₁, hi₁, ho₁⟩ := hinv.wf.networkApps_valid rec₁ hrec₁
    obtain ⟨hsig₂, hi₂, ho₂⟩ := hinv.wf.networkApps_valid rec₂ hrec₂
    obtain ⟨i₁, hi₁_lt, hi₁_eq⟩ := List.mem_iff_getElem.1 hrec₁
    obtain ⟨i₂, hi₂_lt, hi₂_eq⟩ := List.mem_iff_getElem.1 hrec₂
    have hi_ne : (⟨i₁, hi₁_lt⟩ : Fin ctx.networkApps.length) ≠ ⟨i₂, hi₂_lt⟩ := by
      intro h; have h12 : i₁ = i₂ := congrArg Fin.val h
      subst h12; exact hne_rec (hi₁_eq.symm.trans hi₂_eq)
    have hvar_in_out_ne : rec₂.inputVar ≠ rec₂.outputVar := by
      simpa [hi₂_eq] using hdist.in_ne_out ⟨i₂, hi₂_lt⟩
    let inVal : Fin rec₂.inputDim → ℝ := fun i =>
      extractVecVal ρ rec₁.inputVar rec₁.inputDim ⟨i.1, hdim_in.symm ▸ i.2⟩
    let outVal : Fin rec₂.outputDim → ℝ := fun j =>
      extractVecVal ρ rec₁.outputVar rec₁.outputDim ⟨j.1, hdim_out.symm ▸ j.2⟩
    have hcast_ty : ∀ (l : ℕ) (hl : l < ctx.boundVars.length) (τ : Ty),
        ctx.boundVars[l]? = some τ → ctx.boundVars[l] = τ := fun l hl τ h =>
      Option.some.inj ((List.getElem?_eq_getElem hl).symm.trans h)
    let ρ' : EnvVal ctx.boundVars := fun l hl =>
      if h1 : l = rec₂.inputVar then
        (hcast_ty l hl _ (h1 ▸ hi₂)).symm ▸ inVal
      else if h2 : l = rec₂.outputVar then
        (hcast_ty l hl _ (h2 ▸ ho₂)).symm ▸ outVal
      else if h3 : ∃ i : Fin rec₂.inputDim,
          l = ctxElemAt ctx rec₂.inputDim rec₂.inputVar i then
        let i := Classical.choose h3
        (hcast_ty l hl .real (Classical.choose_spec h3 ▸ ctxElemAt_boundVars hinv hi₂ i)).symm ▸
          inVal i
      else if h4 : ∃ j : Fin rec₂.outputDim,
          l = ctxElemAt ctx rec₂.outputDim rec₂.outputVar j then
        let j := Classical.choose h4
        (hcast_ty l hl .real (Classical.choose_spec h4 ▸ ctxElemAt_boundVars hinv ho₂ j)).symm ▸
          outVal j
      else ρ l hl
    have hget_cast : ∀ (l : ℕ) (hl : l < ctx.boundVars.length) (τ : Ty)
        (hget : ctx.boundVars[l]? = some τ) (hty : ctx.boundVars[l] = τ) (val : τ.Denote),
        ρ' l hl = hty.symm ▸ val → ρ'.get hget = val := by
      intro l hl τ hget hty val hval
      have hc : ∀ (τ₁ τ₂ : Ty) (h : τ₁ = τ₂) (h₁ : ctx.boundVars[l]? = some τ₁)
          (h₂ : ctx.boundVars[l]? = some τ₂) (ρ'' : EnvVal ctx.boundVars),
          ρ''.get h₂ = h ▸ ρ''.get h₁ := by intro τ₁ τ₂ h; subst h; intro _ _ _; rfl
      rw [hc ctx.boundVars[l] τ hty (List.getElem?_eq_getElem hl) hget, EnvVal.get_eq_apply, hval]
      have hcancel : ∀ (τ₁ τ₂ : Ty) (h : τ₁ = τ₂) (x : τ₂.Denote), h ▸ (h.symm ▸ x) = x := by
        intro τ₁ τ₂ h; subst h; intro _; rfl
      exact hcancel _ _ hty val
    have hget_unch : ∀ {l : ℕ} {τ : Ty} (hget : ctx.boundVars[l]? = some τ),
        l ≠ rec₂.inputVar → l ≠ rec₂.outputVar →
        (∀ i : Fin rec₂.inputDim, l ≠ ctxElemAt ctx rec₂.inputDim rec₂.inputVar i) →
        (∀ j : Fin rec₂.outputDim, l ≠ ctxElemAt ctx rec₂.outputDim rec₂.outputVar j) →
        ρ'.get hget = ρ.get hget := by
      intro l τ hget h1 h2 h3 h4
      have hlt : l < ctx.boundVars.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      have hty := hcast_ty l hlt τ hget
      have hc : ∀ (τ₁ τ₂ : Ty) (h : τ₁ = τ₂) (h₁ : ctx.boundVars[l]? = some τ₁)
          (h₂ : ctx.boundVars[l]? = some τ₂) (ρ'' : EnvVal ctx.boundVars),
          ρ''.get h₂ = h ▸ ρ''.get h₁ := by intro τ₁ τ₂ h; subst h; intro _ _ _; rfl
      rw [hc ctx.boundVars[l] τ hty (List.getElem?_eq_getElem hlt) hget,
        hc ctx.boundVars[l] τ hty (List.getElem?_eq_getElem hlt) hget,
        EnvVal.get_eq_apply, EnvVal.get_eq_apply]
      have h3' : ¬ ∃ i : Fin rec₂.inputDim, l = ctxElemAt ctx rec₂.inputDim rec₂.inputVar i :=
        fun ⟨i, hi⟩ => h3 i hi
      have h4' : ¬ ∃ j : Fin rec₂.outputDim, l = ctxElemAt ctx rec₂.outputDim rec₂.outputVar j :=
        fun ⟨j, hj⟩ => h4 j hj
      dsimp only [ρ']
      simp only [h1, h2, h3', h4', ↓reduceDIte]
    have hρ'_in₂ : ρ'.get hi₂ = inVal := by
      have hlt : rec₂.inputVar < ctx.boundVars.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hi₂; cases hi₂
      refine hget_cast _ hlt _ hi₂ (hcast_ty _ hlt _ hi₂) inVal ?_
      dsimp only [ρ']; simp only [↓reduceDIte]
    have hρ'_out₂ : ρ'.get ho₂ = outVal := by
      have hlt : rec₂.outputVar < ctx.boundVars.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at ho₂; cases ho₂
      refine hget_cast _ hlt _ ho₂ (hcast_ty _ hlt _ ho₂) outVal ?_
      dsimp only [ρ']; simp only [hvar_in_out_ne.symm, ↓reduceDIte]
    have hρ'_ein₂ : ∀ (i : Fin rec₂.inputDim)
        (he : ctx.boundVars[ctxElemAt ctx rec₂.inputDim rec₂.inputVar i]? = some .real),
        ρ'.get he = inVal i := by
      intro i he
      set r := ctxElemAt ctx rec₂.inputDim rec₂.inputVar i
      have hlt : r < ctx.boundVars.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at he; cases he
      have h1 : r ≠ rec₂.inputVar := fun h => by rw [h, hi₂] at he; cases he
      have h2 : r ≠ rec₂.outputVar := fun h => by rw [h, ho₂] at he; cases he
      have h3 : ∃ i' : Fin rec₂.inputDim, r = ctxElemAt ctx rec₂.inputDim rec₂.inputVar i' :=
        ⟨i, rfl⟩
      have hi_eq : Classical.choose h3 = i := by
        obtain ⟨elems, hmem⟩ := hinv.all_vec_registered _ _ hi₂
        have hlen_e : elems.length = rec₂.inputDim := by
          have h1 := Option.some.inj ((hinv.wf.vectorVars_valid (_, elems) hmem).1.symm.trans hi₂)
          injection h1
        exact (ctxElemAt_injective hinv.wf hmem hlen_e (Classical.choose_spec h3)).symm
      refine hget_cast r hlt .real he (hcast_ty r hlt .real he) (inVal i) ?_
      dsimp only [ρ']; simp only [h1, h2, h3, ↓reduceDIte, hi_eq]
    have hρ'_eout₂ : ∀ (j : Fin rec₂.outputDim)
        (he : ctx.boundVars[ctxElemAt ctx rec₂.outputDim rec₂.outputVar j]? = some .real),
        ρ'.get he = outVal j := by
      intro j he
      set r := ctxElemAt ctx rec₂.outputDim rec₂.outputVar j
      have hlt : r < ctx.boundVars.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at he; cases he
      have h1 : r ≠ rec₂.inputVar := fun h => by rw [h, hi₂] at he; cases he
      have h2 : r ≠ rec₂.outputVar := fun h => by rw [h, ho₂] at he; cases he
      have h3 : ¬ ∃ i : Fin rec₂.inputDim, r = ctxElemAt ctx rec₂.inputDim rec₂.inputVar i := by
        rintro ⟨i, hi⟩
        exact networkApp_elems_disjoint hinv ho₂ hi₂ hvar_in_out_ne.symm j i hi
      have h4 : ∃ j' : Fin rec₂.outputDim, r = ctxElemAt ctx rec₂.outputDim rec₂.outputVar j' :=
        ⟨j, rfl⟩
      have hj_eq : Classical.choose h4 = j := by
        obtain ⟨elems, hmem⟩ := hinv.all_vec_registered _ _ ho₂
        have hlen_e : elems.length = rec₂.outputDim := by
          have h1 := Option.some.inj ((hinv.wf.vectorVars_valid (_, elems) hmem).1.symm.trans ho₂)
          injection h1
        exact (ctxElemAt_injective hinv.wf hmem hlen_e (Classical.choose_spec h4)).symm
      refine hget_cast r hlt .real he (hcast_ty r hlt .real he) (outVal j) ?_
      dsimp only [ρ']; simp only [h1, h2, h3, h4, ↓reduceDIte, hj_eq]
    have hcoh_ρ' : CtxCoherent nets ctx ρ' := by
      refine ⟨?_, ?_⟩
      · intro p hp hv i he
        rcases p with ⟨v, elems⟩
        by_cases h1 : v = rec₂.inputVar
        · subst h1
          have hdim : rec₂.inputDim = elems.length := by
            have h1 := Option.some.inj (hi₂.symm.trans hv)
            injection h1
          let i' : Fin rec₂.inputDim := ⟨i.1, hdim.symm ▸ i.2⟩
          have helem : ctxElemAt ctx rec₂.inputDim rec₂.inputVar i' = elems[i] := by
            rw [ctxElemAt_eq hinv.wf hp hdim.symm i']; rfl
          have he' : ctx.boundVars[ctxElemAt ctx rec₂.inputDim rec₂.inputVar i']? = some .real :=
            helem.symm ▸ he
          have hv_c : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
              (h₁ : ctx.boundVars[rec₂.inputVar]? = some (.vec .real m₁))
              (h₂ : ctx.boundVars[rec₂.inputVar]? = some (.vec .real m₂)) (k : Fin m₁),
              ρ'.get h₁ k = ρ'.get h₂ ⟨k.1, hm ▸ k.2⟩ := by
            intro m₁ m₂ hm; subst hm; intro _ _ _; rfl
          have he_c : ∀ (r₁ r₂ : ℕ) (hr : r₁ = r₂)
              (h₁ : ctx.boundVars[r₁]? = some .real) (h₂ : ctx.boundVars[r₂]? = some .real),
              ρ'.get h₁ = ρ'.get h₂ := by intro r₁ r₂ hr; subst hr; intro _ _; rfl
          rw [hv_c _ _ hdim.symm hv hi₂ i, hρ'_in₂, he_c _ _ helem.symm he he', hρ'_ein₂ i' he']
        · by_cases h2 : v = rec₂.outputVar
          · subst h2
            have hdim : rec₂.outputDim = elems.length := by
              have h1 := Option.some.inj (ho₂.symm.trans hv)
              injection h1
            let i' : Fin rec₂.outputDim := ⟨i.1, hdim.symm ▸ i.2⟩
            have helem : ctxElemAt ctx rec₂.outputDim rec₂.outputVar i' = elems[i] := by
              rw [ctxElemAt_eq hinv.wf hp hdim.symm i']; rfl
            have he' : ctx.boundVars[ctxElemAt ctx rec₂.outputDim rec₂.outputVar i']? =
              some .real :=
              helem.symm ▸ he
            have hv_c : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
                (h₁ : ctx.boundVars[rec₂.outputVar]? = some (.vec .real m₁))
                (h₂ : ctx.boundVars[rec₂.outputVar]? = some (.vec .real m₂)) (k : Fin m₁),
                ρ'.get h₁ k = ρ'.get h₂ ⟨k.1, hm ▸ k.2⟩ := by
              intro m₁ m₂ hm; subst hm; intro _ _ _; rfl
            have he_c : ∀ (r₁ r₂ : ℕ) (hr : r₁ = r₂)
                (h₁ : ctx.boundVars[r₁]? = some .real) (h₂ : ctx.boundVars[r₂]? = some .real),
                ρ'.get h₁ = ρ'.get h₂ := by intro r₁ r₂ hr; subst hr; intro _ _; rfl
            rw [hv_c _ _ hdim.symm hv ho₂ i, hρ'_out₂, he_c _ _ helem.symm he he', hρ'_eout₂ i' he']
          · have hv_eq : ρ'.get hv = ρ.get hv := hget_unch hv h1 h2
              (fun k heq => by have h :=
                ctxElemAt_boundVars hinv hi₂ k; rw [← heq, hv] at h; cases h)
              (fun k heq => by have h :=
                ctxElemAt_boundVars hinv ho₂ k; rw [← heq, hv] at h; cases h)
            have he_eq : ρ'.get he = ρ.get he := hget_unch he
              (fun heq => by rw [heq, hi₂] at he; cases he)
              (fun heq => by rw [heq, ho₂] at he; cases he)
              (fun k heq => by
                have hdis := networkApp_elems_disjoint hinv hv hi₂ h1 i k
                rw [ctxElemAt_eq hinv.wf hp rfl i] at hdis; exact hdis heq)
              (fun k heq => by
                have hdis := networkApp_elems_disjoint hinv hv ho₂ h2 i k
                rw [ctxElemAt_eq hinv.wf hp rfl i] at hdis; exact hdis heq)
            rw [hv_eq, he_eq]
            exact hcoh'.vec_elem_eq (v, elems) hp hv i he
      · intro rec hrec hsig hi ho
        by_cases hr2 : rec = rec₂
        · subst hr2
          rw [hρ'_in₂, hρ'_out₂]
          funext j
          dsimp only [inVal, outVal]
          rw [extractVecVal_get ρ ho₁, hcoh'.network_eq rec₁ hrec₁' hsig₁ hi₁ ho₁]
          have hnet_eq : ∀ (nid₁ nid₂ m₁ m₂ n₁ n₂ : ℕ)
              (hnid : nid₁ = nid₂) (hm : m₁ = m₂) (hn : n₁ = n₂)
              (hs₁ : nsig nid₁ = some (m₁, n₁)) (hs₂ : nsig nid₂ = some (m₂, n₂))
              (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ)
              (hx : ∀ i : Fin m₂, x₁ ⟨i.1, hm.symm ▸ i.2⟩ = x₂ i) (k : Fin n₂),
              nets.eval nid₁ m₁ n₁ hs₁ x₁ ⟨k.1, hn.symm ▸ k.2⟩ = nets.eval nid₂ m₂ n₂ hs₂ x₂ k := by
            intro nid₁ nid₂ m₁ m₂ n₁ n₂ hnid hm hn; subst hnid; subst hm; subst hn
            intro hs₁ hs₂ x₁ x₂ hx k
            have hx' : x₁ = x₂ := funext hx
            subst hx'; rfl
          exact hnet_eq _ _ _ _ _ _ hid hdim_in hdim_out hsig₁ hsig _ _
            (fun i => (extractVecVal_get ρ hi₁).symm ▸ rfl) j
        · obtain ⟨ir, hir_lt, hir_eq⟩ := List.mem_iff_getElem.1 hrec
          have hir_ne : (⟨ir, hir_lt⟩ : Fin ctx.networkApps.length) ≠ ⟨i₂, hi₂_lt⟩ := by
            intro h; have h12 : ir = i₂ := congrArg Fin.val h
            subst h12; exact hr2 (hir_eq.symm.trans hi₂_eq)
          have hdis : rec.inputVar ≠ rec₂.inputVar ∧ rec.inputVar ≠ rec₂.outputVar ∧
              rec.outputVar ≠ rec₂.inputVar ∧ rec.outputVar ≠ rec₂.outputVar := by
            simpa [Fin.getElem_fin, hir_eq, hi₂_eq] using
              hdist.pairwise_disjoint ⟨ir, hir_lt⟩ ⟨i₂, hi₂_lt⟩ hir_ne
          have hi_eq : ρ'.get hi = ρ.get hi := hget_unch hi hdis.1 hdis.2.1
            (fun k heq => by have h := ctxElemAt_boundVars hinv hi₂ k; rw [← heq, hi] at h; cases h)
            (fun k heq => by have h := ctxElemAt_boundVars hinv ho₂ k; rw [← heq, hi] at h; cases h)
          have ho_eq : ρ'.get ho = ρ.get ho := hget_unch ho hdis.2.2.1 hdis.2.2.2
            (fun k heq => by have h := ctxElemAt_boundVars hinv hi₂ k; rw [← heq, ho] at h; cases h)
            (fun k heq => by have h := ctxElemAt_boundVars hinv ho₂ k; rw [← heq, ho] at h; cases h)
          rw [hi_eq, ho_eq]
          have hrec' : rec ∈ ctx'.networkApps := by simp [ctx', List.mem_filter, hrec, hr2]
          exact hcoh'.network_eq rec hrec' hsig hi ho
    have hdis₁₂ : rec₁.inputVar ≠ rec₂.inputVar ∧ rec₁.inputVar ≠ rec₂.outputVar ∧
        rec₁.outputVar ≠ rec₂.inputVar ∧ rec₁.outputVar ≠ rec₂.outputVar := by
      simpa [Fin.getElem_fin, hi₁_eq, hi₂_eq] using
        hdist.pairwise_disjoint ⟨i₁, hi₁_lt⟩ ⟨i₂, hi₂_lt⟩ hi_ne
    have hinput_eq' : ∀ i : Fin rec₂.inputDim,
        extractVecVal ρ' rec₁.inputVar rec₁.inputDim ⟨i.1, hdim_in.symm ▸ i.2⟩ =
          extractVecVal ρ' rec₂.inputVar rec₂.inputDim i := by
      intro i
      have hi₁_eq_val : ρ'.get hi₁ = ρ.get hi₁ := hget_unch hi₁ hdis₁₂.1 hdis₁₂.2.1
        (fun k heq => by have h := ctxElemAt_boundVars hinv hi₂ k; rw [← heq, hi₁] at h; cases h)
        (fun k heq => by have h := ctxElemAt_boundVars hinv ho₂ k; rw [← heq, hi₁] at h; cases h)
      rw [extractVecVal_get ρ' hi₁, hi₁_eq_val, extractVecVal_get ρ' hi₂, hρ'_in₂]
      dsimp only [inVal]; rw [extractVecVal_get ρ hi₁]
    have hq'_ρ' : Query.eval (extractRealVal ρ') (extractVecVal ρ')
        (dedupNetworkAppQuery ctx rec₁ rec₂ q) := by
      rw [dedupNetworkAppQuery, Query.eval_renameVars] at hq' ⊢
      have hR_same : (fun v => extractRealVal ρ' (dedupRealMap ctx rec₁ rec₂ v)) =
          (fun v => extractRealVal ρ (dedupRealMap ctx rec₁ rec₂ v)) := by
        funext r
        have hnot_elems :
            (∀ i : Fin rec₂.inputDim,
              dedupRealMap ctx rec₁ rec₂ r ≠ ctxElemAt ctx rec₂.inputDim rec₂.inputVar i) ∧
            (∀ j : Fin rec₂.outputDim,
              dedupRealMap ctx rec₁ rec₂ r ≠ ctxElemAt ctx rec₂.outputDim rec₂.outputVar j) := by
          dsimp only [dedupRealMap]
          simp only [hdim_in, hdim_out, ↓reduceDIte]
          cases hfin : (List.finRange rec₂.inputDim).find?
              (fun i => ctxElemAt ctx rec₂.inputDim rec₂.inputVar i == r) with
          | some i =>
            exact ⟨fun k => networkApp_elems_disjoint hinv hi₁ hi₂ hdis₁₂.1 _ k,
              fun k => networkApp_elems_disjoint hinv hi₁ ho₂ hdis₁₂.2.1 _ k⟩
          | none =>
            dsimp only
            cases hfout : (List.finRange rec₂.outputDim).find?
                (fun j => ctxElemAt ctx rec₂.outputDim rec₂.outputVar j == r) with
            | some j =>
              exact ⟨fun k => networkApp_elems_disjoint hinv ho₁ hi₂ hdis₁₂.2.2.1 _ k,
                fun k => networkApp_elems_disjoint hinv ho₁ ho₂ hdis₁₂.2.2.2 _ k⟩
            | none =>
              refine ⟨fun i heq => ?_, fun j heq => ?_⟩
              · have hno := List.find?_eq_none.1 hfin i (List.mem_finRange i)
                simp [heq] at hno
              · have hno := List.find?_eq_none.1 hfout j (List.mem_finRange j)
                simp [heq] at hno
        by_cases hw : ctx.boundVars[dedupRealMap ctx rec₁ rec₂ r]? = some .real
        · rw [extractRealVal_get ρ' hw, extractRealVal_get ρ hw]
          have h1 : dedupRealMap ctx rec₁ rec₂ r ≠ rec₂.inputVar := fun h => by
            rw [h, hi₂] at hw; cases hw
          have h2 : dedupRealMap ctx rec₁ rec₂ r ≠ rec₂.outputVar := fun h => by
            rw [h, ho₂] at hw; cases hw
          exact hget_unch hw h1 h2 hnot_elems.1 hnot_elems.2
        · rw [extractRealVal_eq_zero_of_ne ρ' hw, extractRealVal_eq_zero_of_ne ρ hw]
      have hV_same : (fun v n => extractVecVal ρ' (dedupVecMap rec₁ rec₂ v) n) =
          (fun v n => extractVecVal ρ (dedupVecMap rec₁ rec₂ v) n) := by
        funext v n
        have hvne1 : dedupVecMap rec₁ rec₂ v ≠ rec₂.inputVar := by
          dsimp only [dedupVecMap]; split_ifs with h1 h2
          · exact hdis₁₂.1
          · exact hdis₁₂.2.2.1
          · exact h1
        have hvne2 : dedupVecMap rec₁ rec₂ v ≠ rec₂.outputVar := by
          dsimp only [dedupVecMap]; split_ifs with h1 h2
          · exact hdis₁₂.2.1
          · exact hdis₁₂.2.2.2
          · exact h2
        by_cases hw : ctx.boundVars[dedupVecMap rec₁ rec₂ v]? = some (.vec .real n)
        · rw [extractVecVal_get ρ' hw, extractVecVal_get ρ hw]
          exact hget_unch hw hvne1 hvne2
            (fun k heq => by have h :=
              ctxElemAt_boundVars hinv hi₂ k; rw [← heq, hw] at h; cases h)
            (fun k heq => by have h :=
              ctxElemAt_boundVars hinv ho₂ k; rw [← heq, hw] at h; cases h)
        · rw [extractVecVal_eq_zero_of_ne ρ' hw, extractVecVal_eq_zero_of_ne ρ hw]
      rwa [hR_same, hV_same]
    refine ⟨ρ', hcoh_ρ', ?_⟩
    exact (dedupNetworkApp_eval_iff hinv hrec₁ hrec₂ hid hdim_in hdim_out hcoh_ρ' hinput_eq' q).1
      hq'_ρ'

/-! ### Concrete Verified Paper Specifications & End-to-End Non-Vacuity Witnesses -/

/-- Two-network signature from Section 2.3 (`main.tex:692-693`):
network `0` (`f`) has type `Vector Real 1 → Vector Real 1` and
network `1` (`g`) has type `Vector Real 2 → Vector Real 1`. -/
@[expose] def paperSig : NetworkSig
  | 0 => some (1, 1)
  | 1 => some (2, 1)
  | _ => none

/-- Network `0` (`f`) in `paperSig` has input/output dimensions `(1, 1)`. -/
theorem paperSig_zero : paperSig 0 = some (1, 1) := rfl

/-- Network `1` (`g`) in `paperSig` has input/output dimensions `(2, 1)`. -/
theorem paperSig_one : paperSig 1 = some (2, 1) := rfl

/-- Non-trivial affine interpretation of `paperSig`:
`f [a] = [a + 1]` and `g [a, b] = [a + 2 * b]`. -/
@[expose] def paperNets : NetworkInterp paperSig where
  eval
    | 0, 1, 1, _, x => fun _ => x 0 + 1
    | 1, 2, 1, _, x => fun _ => x 0 + 2 * x 1

/-- Constant-zero interpretation of `paperSig` (for negative non-vacuity checks). -/
@[expose] def paperNetsZero : NetworkInterp paperSig where
  eval _ _ _ _ _ := fun _ => 0

/-- Constant-two interpretation of `paperSig` (`f [a] = [2]`, `g [a, b] = [2]`). -/
@[expose] def paperNetsTwo : NetworkInterp paperSig where
  eval _ _ _ _ _ := fun _ => 2

/-- Problem-space braking specification (Section 1, `main.tex:544-546`) with affine embedding
`e(d) = 0.007514 * d` and unembedding `u(y) = 2226 * y`:
`∀ (d : Real), not (d > 100) ∨ (2226 * (f [0.007514 * d] ! 0) < 250)`. -/
@[expose] noncomputable def brakingSpec : Expr :=
  .forallE ⟨"d", .real⟩
    (.or (.not (.order .gt (.var 0) (.realLit 100)))
      (.order .lt (.mul (.realLit 2226)
        (.at (.netApp 0 (.vecLit [.mul (.realLit (7514 / 1000000)) (.var 0)])) (.indexLit 0)))
        (.realLit 250)))

/-- `brakingSpec` is well-typed in the empty context under `paperSig`. -/
@[expose] noncomputable def brakingSpec_typed : TypingExpr paperSig [] brakingSpec .bool :=
  .forallE (.or (.not (.order .gt (.var (by simp)) (.realLit 100)))
    (.order .lt (.mul (.realLit 2226)
      (.at (.netApp (m := 1) (n := 1) paperSig_zero
        (.vecLit (.cons (.mul (.realLit _) (.var (by simp))) .nil)))
        (.indexLit (by omega))))
      (.realLit 250)))

/-- Paper `example4` (`main.tex:698-699`): multiple nested network applications
`forall (a : Real). g [0.5 + f [a] ! 0, g [0, a] ! 0] ! 0 >= 0`. -/
@[expose] noncomputable def example4Expr : Expr :=
  .forallE ⟨"a", .real⟩
    (.order .ge
      (.at (.netApp 1 (.vecLit [
        .add (.realLit (1 / 2)) (.at (.netApp 0 (.vecLit [.var 0])) (.indexLit 0)),
        .at (.netApp 1 (.vecLit [.realLit 0, .var 0])) (.indexLit 0)]))
        (.indexLit 0))
      (.realLit 0))

/-- `example4Expr` is well-typed in the empty context under `paperSig`. -/
@[expose] noncomputable def example4_typed : TypingExpr paperSig [] example4Expr .bool :=
  .forallE (.order .ge
    (.at (.netApp (m := 2) (n := 1) paperSig_one
      (.vecLit (.cons (.add (.realLit _)
        (.at (.netApp (m := 1) (n := 1) paperSig_zero (.vecLit (.cons (.var (by simp)) .nil)))
          (.indexLit (by omega))))
        (.cons (.at (.netApp (m := 2) (n := 1) paperSig_one
          (.vecLit (.cons (.realLit 0) (.cons (.var (by simp)) .nil))))
          (.indexLit (by omega))) .nil))))
      (.indexLit (by omega)))
    (.realLit 0))

/-- Paper `example5` (`main.tex:704-705`): hidden boolean structure with quantifier inside `if`
`0.5 <= (if (forall (a : Real). f [a] ! 0 >= 1) then 0 else 1)`. -/
@[expose] noncomputable def example5Expr : Expr :=
  .order .le (.realLit (1 / 2))
    (.ite (.forallE ⟨"a", .real⟩
        (.order .ge (.at (.netApp 0 (.vecLit [.var 0])) (.indexLit 0)) (.realLit 1)))
      (.realLit 0) (.realLit 1))

/-- `example5Expr` is well-typed in the empty context under `paperSig`. -/
@[expose] noncomputable def example5_typed : TypingExpr paperSig [] example5Expr .bool :=
  .order .le (.realLit _)
    (.ite (.forallE (.order .ge
        (.at (.netApp (m := 1) (n := 1) paperSig_zero (.vecLit (.cons (.var (by simp)) .nil)))
          (.indexLit (by omega)))
        (.realLit 1)))
      (.realLit 0) (.realLit 1))

/-- Paper `example6` (`main.tex:711-712`): multiply- and under-determined user variables
`exists (a b : Real). g [a, b] ! 0 >= 5 or f [a + b] ! 0 >= 0`. -/
@[expose] def example6Expr : Expr :=
  .existsE ⟨"a", .real⟩ (.existsE ⟨"b", .real⟩
    (.or
      (.order .ge (.at (.netApp 1 (.vecLit [.var 0, .var 1])) (.indexLit 0)) (.realLit 5))
      (.order .ge (.at (.netApp 0 (.vecLit [.add (.var 0) (.var 1)])) (.indexLit 0)) (.realLit 0))))

/-- `example6Expr` is well-typed in the empty context under `paperSig`. -/
@[expose] def example6_typed : TypingExpr paperSig [] example6Expr .bool :=
  .existsE (.existsE (.or
    (.order .ge (.at (.netApp (m := 2) (n := 1) paperSig_one
      (.vecLit (.cons (.var (by simp)) (.cons (.var (by simp)) .nil))))
      (.indexLit (by omega))) (.realLit 5))
    (.order .ge (.at (.netApp (m := 1) (n := 1) paperSig_zero
      (.vecLit (.cons (.add (.var (by simp)) (.var (by simp))) .nil)))
      (.indexLit (by omega))) (.realLit 0))))

/-- Paper `example7` (`main.tex:717-718`): quantified vector variable blocking `fold`
`forall (as : Vector Real 10). fold (\a r -> f [a] ! 0 >= 0 and r) false as`. -/
@[expose] def example7Expr : Expr :=
  .forallE ⟨"as", .vec .real 10⟩
    (.fold
      (.lam ⟨"a", .real⟩ (.lam ⟨"r", .bool⟩
        (.and (.order .ge (.at (.netApp 0 (.vecLit [.var 1])) (.indexLit 0)) (.realLit 0))
          (.var 2))))
      (.boolLit false)
      (.var 0))

/-- `example7Expr` is well-typed in the empty context under `paperSig`. -/
@[expose] def example7_typed : TypingExpr paperSig [] example7Expr .bool :=
  .forallE (.fold (n := 10)
    (.lam (.lam (.and (.order .ge
      (.at (.netApp (m := 1) (n := 1) paperSig_zero (.vecLit (.cons (.var (by simp)) .nil)))
        (.indexLit (by omega)))
      (.realLit 0)) (.var (by simp)))))
    (.boolLit false)
    (.var (by simp)))

/-- Paper `example8` (`main.tex:1027`): top-level disjunction of universal and existential specs
`(forall (a : Real). f [a] ! 0 > 0) or (exists (b : Real). f [b] ! 0 < -5)`. -/
@[expose] def example8Expr : Expr :=
  .or
    (.forallE ⟨"a", .real⟩
      (.order .gt (.at (.netApp 0 (.vecLit [.var 0])) (.indexLit 0)) (.realLit 0)))
    (.existsE ⟨"b", .real⟩
      (.order .lt (.at (.netApp 0 (.vecLit [.var 0])) (.indexLit 0)) (.realLit (-5))))

/-- `example8Expr` is well-typed in the empty context under `paperSig`. -/
@[expose] def example8_typed : TypingExpr paperSig [] example8Expr .bool :=
  .or
    (.forallE (.order .gt
      (.at (.netApp (m := 1) (n := 1) paperSig_zero (.vecLit (.cons (.var (by simp)) .nil)))
        (.indexLit (by omega))) (.realLit 0)))
    (.existsE (.order .lt
      (.at (.netApp (m := 1) (n := 1) paperSig_zero (.vecLit (.cons (.var (by simp)) .nil)))
        (.indexLit (by omega))) (.realLit (-5))))

/-- Paper `example9` (`main.tex:1264`): semantically identical network applications
`forall (x y : Vector Real 1). f x == f y and x == y`. -/
@[expose] def example9Expr : Expr :=
  .forallE ⟨"x", .vec .real 1⟩ (.forallE ⟨"y", .vec .real 1⟩
    (.and (.vecEq (.netApp 0 (.var 0)) (.netApp 0 (.var 1))) (.vecEq (.var 0) (.var 1))))

/-- `example9Expr` is well-typed in the empty context under `paperSig`. -/
@[expose] def example9_typed : TypingExpr paperSig [] example9Expr .bool :=
  .forallE (.forallE (.and
    (.vecEq (.netApp (m := 1) (n := 1) paperSig_zero (.var (by simp)))
      (.netApp (m := 1) (n := 1) paperSig_zero (.var (by simp))))
    (.vecEq (n := 1) (.var (by simp)) (.var (by simp)))))

/-- Problem-space specification for end-to-end VNN-LIB pipeline verification:
`exists (a : Real). f [2 * a + 1] ! 0 >= 3 and a >= 0`. -/
@[expose] def affineProblemSpec : Expr :=
  .existsE ⟨"a", .real⟩
    (.and
      (.order .ge
        (.at (.netApp 0 (.vecLit [.add (.mul (.realLit 2) (.var 0)) (.realLit 1)])) (.indexLit 0))
        (.realLit 3))
      (.order .ge (.var 0) (.realLit 0)))

/-- `affineProblemSpec` is well-typed in the empty context under `paperSig`. -/
@[expose] def affineProblemSpec_typed : TypingExpr paperSig [] affineProblemSpec .bool :=
  .existsE (.and
    (.order .ge
      (.at (.netApp (m := 1) (n := 1) paperSig_zero
        (.vecLit (.cons (.add (.mul (.realLit 2) (.var (by simp))) (.realLit 1)) .nil)))
        (.indexLit (by omega)))
      (.realLit 3))
    (.order .ge (.var (by simp)) (.realLit 0)))

/-- Exact denotation of `example5Expr` under any `NetworkInterp paperSig`. -/
theorem example5_denote (nets : NetworkInterp paperSig) :
    denoteExpr nets example5_typed EnvVal.empty ↔
      ¬ (∀ a : ℝ, nets.eval 0 1 1 rfl (fun _ => a) 0 ≥ 1) := by
  classical
  let hbody : TypingExpr paperSig [] (.forallE ⟨"a", .real⟩
      (.order .ge (.at (.netApp 0 (.vecLit [.var 0])) (.indexLit 0)) (.realLit 1))) .bool :=
    .forallE (.order .ge
      (.at (.netApp (m := 1) (n := 1) paperSig_zero (.vecLit (.cons (.var (by simp)) .nil)))
        (.indexLit (by omega)))
      (.realLit 1))
  have hcons : ∀ a : ℝ, (Fin.cons a Fin.elim0 : Fin 1 → ℝ) = fun _ => a := fun a =>
    funext fun i => by fin_cases i; rfl
  have hbody_iff : denoteExpr nets hbody EnvVal.empty ↔
      ∀ a : ℝ, nets.eval 0 1 1 rfl (fun _ => a) 0 ≥ 1 := by
    simp only [hbody, denoteExpr, denoteExprVec, OrderOp.eval_ge, EnvVal.get_snoc_self, hcons]
    rfl
  change OrderOp.le.eval (1 / 2) (if denoteExpr nets hbody EnvVal.empty then (0 : ℝ) else 1) ↔ _
  rw [OrderOp.eval_le]
  by_cases h : denoteExpr nets hbody EnvVal.empty
  · rw [ite_eq_left h]
    constructor
    · intro hle; norm_num at hle
    · intro hnot; exact False.elim (hnot (hbody_iff.1 h))
  · rw [ite_eq_right h]
    constructor
    · intro _ hall; exact h (hbody_iff.2 hall)
    · intro _; norm_num

/-- Non-vacuity witness for `example5Expr` (`main.tex:704-705`): true on `paperNets` (`f [a] = a+1`)
and false on `paperNetsTwo` (`f [a] = 2`), demonstrating genuine non-trivial sensitivity. -/
theorem example5_nonvacuous :
    denoteExpr paperNets example5_typed EnvVal.empty ∧
    ¬ denoteExpr paperNetsTwo example5_typed EnvVal.empty := by
  rw [example5_denote paperNets, example5_denote paperNetsTwo]
  refine ⟨fun h => ?_, fun h => h (fun _ => by simp [paperNetsTwo])⟩
  have h0 := h (-1)
  simp [paperNets] at h0
  linarith

/-- Concrete non-vacuity witness for `example8Expr` (`main.tex:1027`): satisfied on `paperNets`
(via the existential disjunct `b = -7`, giving `f [-7] ! 0 = -6 < -5`) and unsatisfied on
`paperNetsZero`. -/
theorem example8_nonvacuous :
    denoteExpr paperNets example8_typed EnvVal.empty ∧
    ¬ denoteExpr paperNetsZero example8_typed EnvVal.empty := by
  simp only [example8_typed, example8Expr, denoteExpr, denoteExprVec,
    OrderOp.eval_gt, OrderOp.eval_lt, EnvVal.get_snoc_self]
  constructor
  · refine Or.inr ⟨-7, ?_⟩
    simp [paperNets]
    norm_num
  · rintro (h | ⟨b, hb⟩)
    · have h0 := h 0; simp [paperNetsZero] at h0
    · simp [paperNetsZero] at hb; linarith

/-- **End-to-End VNN-LIB Pipeline Non-Vacuity Witness**:
for `affineProblemSpec` (`exists a. f [2 * a + 1] ! 0 >= 3 and a >= 0`), builds an explicit
non-trivial embedding-space context `ctx` and Figure 1 query `vq` (encoding `Y₀ ≥ 3 ∧ X₀ ≥ 1`,
obtained by eliminating `a = (X₀ - 1)/2` from `X₀ = 2a + 1 ∧ a ≥ 0 ∧ Y₀ ≥ 3`), proves
`toVnnQuery (ctxToVnnVar ctx) q = some vq`, verifies exact equivalence with `affineProblemSpec`,
and shows `VnnQuery.Satisfiable` holds on `paperNets` (`f [x] = [x + 1]`) and fails on
`paperNetsZero` (`f [x] = [0]`). -/
theorem end_to_end_vnn_pipeline_witness :
    ∃ (ctx : Ctx) (q : Query) (vq : VnnQuery)
      (hinv : ctx.CompilerInv paperSig) (_hdist : ctx.NetworkAppsDistinct)
      (_hrv : ctx.OnlyRealAndVec),
      Query.NoVecEq q ∧
      toVnnQuery (ctxToVnnVar ctx) q = some vq ∧
      (∀ nets : NetworkInterp paperSig,
        VnnQuery.Satisfiable (ctxNetworkDims ctx) (ctxNetworkList nets hinv.wf) vq ↔
          denoteExpr nets affineProblemSpec_typed EnvVal.empty) ∧
      VnnQuery.Satisfiable (ctxNetworkDims ctx) (ctxNetworkList paperNets hinv.wf) vq ∧
      ¬ VnnQuery.Satisfiable (ctxNetworkDims ctx) (ctxNetworkList paperNetsZero hinv.wf) vq := by
  let ctx₁ := (Ctx.empty.addVectorVar 1).2
  let ctx₂ := (ctx₁.addVectorVar 1).2
  let ctx : Ctx :=
    { boundVars := ctx₂.boundVars
      vectorVars := ctx₂.vectorVars
      networkApps := [⟨0, 1, 1, 0, 2⟩] }
  have hinv : ctx.CompilerInv paperSig := by
    have h1 := Ctx.empty.addVectorVar_compilerInv (nsig := paperSig) 1 (Ctx.empty_compilerInv _)
    have h2 := ctx₁.addVectorVar_compilerInv (nsig := paperSig) 1 h1
    refine ⟨⟨h2.wf.vectorVars_valid, h2.wf.vectorVars_keys_nodup, ?_⟩,
      h2.elems_disjoint, h2.all_vec_registered⟩
    intro rec hrec
    simp only [ctx, List.mem_singleton] at hrec; subst hrec
    refine ⟨rfl, ?_, ?_⟩ <;> rfl
  have hdist : ctx.NetworkAppsDistinct :=
    ⟨fun a => by fin_cases a; decide,
      fun a b hab => by fin_cases a; fin_cases b; exact (hab rfl).elim⟩
  have hrv : ctx.OnlyRealAndVec := by
    intro τ hτ
    have hbv : ctx.boundVars = [.vec .real 1, .real, .vec .real 1, .real] := rfl
    rw [hbv] at hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inl rfl
  let q : Query := .conj
    (.atom (.ri ⟨.ge, ⟨Finsupp.single 3 1, -3⟩⟩))
    (.atom (.ri ⟨.ge, ⟨Finsupp.single 1 1, -1⟩⟩))
  have h1_mem : (0, [1]) ∈ ctx.vectorVars := by
    change (0, [1]) ∈ ctx₂.vectorVars
    rw [ctx₁.addVectorVar_vectorVars, Ctx.empty.addVectorVar_vectorVars]
    simp [Ctx.empty_boundVars]
  have h3_mem : (2, [3]) ∈ ctx.vectorVars := by
    change (2, [3]) ∈ ctx₂.vectorVars
    rw [ctx₁.addVectorVar_vectorVars]
    have hlen1 : ctx₁.boundVars.length = 2 := by
      rw [(Ctx.empty.addVectorVar_boundVars 1).2, Ctx.empty_boundVars]; rfl
    simp [hlen1]
  have h1_eq : ctxElemAt ctx 1 0 ⟨0, by decide⟩ = 1 :=
    ctxElemAt_eq hinv.wf h1_mem rfl ⟨0, by decide⟩
  have h3_eq : ctxElemAt ctx 1 2 ⟨0, by decide⟩ = 3 :=
    ctxElemAt_eq hinv.wf h3_mem rfl ⟨0, by decide⟩
  have hmap1 : ctxToVnnVar ctx 1 = some (.input 0) := by
    rw [← h1_eq]
    simpa [ctx, flatInputOffset_zero] using
      ctxToVnnVar_elem_in hinv hdist ⟨0, by simp [ctx]⟩ ⟨0, by simp [ctx]⟩
  have hmap3 : ctxToVnnVar ctx 3 = some (.output 0) := by
    rw [← h3_eq]
    simpa [ctx, flatOutputOffset_zero] using
      ctxToVnnVar_elem_out hinv hdist ⟨0, by simp [ctx]⟩ ⟨0, by simp [ctx]⟩
  let vq : VnnQuery := .conj
    (.atom ⟨Finsupp.single (.output 0) 1, .order .ge, 3⟩)
    (.atom ⟨Finsupp.single (.input 0) 1, .order .ge, 1⟩)
  have hconv : toVnnQuery (ctxToVnnVar ctx) q = some vq := by
    have hdom3 : ∀ v ∈ (Finsupp.single (3 : RealVar) (1 : ℝ)).support,
        (ctxToVnnVar ctx v).isSome := by
      intro v hv
      have hveq : v = 3 := by
        by_contra hne
        exact (Finsupp.mem_support_iff.1 hv) (Finsupp.single_eq_of_ne hne)
      subst hveq; simp [hmap3]
    have hdom1 : ∀ v ∈ (Finsupp.single (1 : RealVar) (1 : ℝ)).support,
        (ctxToVnnVar ctx v).isSome := by
      intro v hv
      have hveq : v = 1 := by
        by_contra hne
        exact (Finsupp.mem_support_iff.1 hv) (Finsupp.single_eq_of_ne hne)
      subst hveq; simp [hmap1]
    rw [show q = .conj (.atom (.ri ⟨.ge, ⟨Finsupp.single 3 1, -3⟩⟩))
      (.atom (.ri ⟨.ge, ⟨Finsupp.single 1 1, -1⟩⟩)) from rfl,
      toVnnQuery_conj, toVnnQuery_atom, toVnnQuery_atom,
      toVnnAssertion_ri _ _ hdom3, toVnnAssertion_ri _ _ hdom1]
    simp [vq, Finsupp.mapDomain_single, hmap3, hmap1]
  have hcons : ∀ a : ℝ, (Fin.cons a Fin.elim0 : Fin 1 → ℝ) = fun _ => a := fun a =>
    funext fun i => by fin_cases i; rfl
  have hiff : ∀ nets : NetworkInterp paperSig,
      VnnQuery.Satisfiable (ctxNetworkDims ctx) (ctxNetworkList nets hinv.wf) vq ↔
        denoteExpr nets affineProblemSpec_typed EnvVal.empty := by
    intro nets
    rw [VnnQuery.satisfiable_iff]
    simp only [vq, VnnQuery.eval_conj, VnnQuery.eval_atom, VnnAssertion.eval_iff,
      VnnRel.eval_order, OrderOp.eval_ge,
      affineProblemSpec_typed, affineProblemSpec, denoteExpr, denoteExprVec,
      EnvVal.get_snoc_self, hcons]
    constructor
    · rintro ⟨X, Y, hnet, hy, hx⟩
      rw [Finsupp.sum_single_index (by simp), one_mul] at hy hx
      dsimp only at hy hx
      refine ⟨(X 0 - 1) / 2, ?_, by linarith⟩
      have h0 := hnet ⟨0, by decide⟩ ⟨0, by decide⟩
      rw [ctxNetworkList_apply nets hinv.wf ⟨0, by decide⟩ (by decide) paperSig_zero _ _ rfl rfl,
        flatInputOffset_zero, flatOutputOffset_zero] at h0
      have harg : (fun _ : Fin 1 => 2 * ((X 0 - 1) / 2) + 1) = fun _ => X 0 := by
        funext _; ring
      rw [harg]
      have hX1 : (fun i : Fin 1 => X (0 + i.1)) = fun _ => X 0 :=
        funext fun i => by fin_cases i; rfl
      have h0' : Y 0 = nets.eval 0 1 1 paperSig_zero (fun _ => X 0) 0 := by
        simpa [ctx, hX1] using h0
      change nets.eval 0 1 1 paperSig_zero (fun _ => X 0) 0 ≥ 3
      linarith
    · rintro ⟨a, hnet_a, ha⟩
      refine ⟨fun _ => 2 * a + 1, fun _ => nets.eval 0 1 1 rfl (fun _ => 2 * a + 1) 0, ?_, ?_, ?_⟩
      · intro idx j
        fin_cases idx; fin_cases j
        rw [ctxNetworkList_apply nets hinv.wf ⟨0, by decide⟩ (by decide) paperSig_zero _ _ rfl rfl]
        rfl
      · rw [Finsupp.sum_single_index (by simp), one_mul]
        exact hnet_a
      · rw [Finsupp.sum_single_index (by simp), one_mul]
        linarith
  refine ⟨ctx, q, vq, hinv, hdist, hrv, ⟨trivial, trivial⟩, hconv, hiff, ?_, ?_⟩
  · rw [hiff paperNets]
    simp only [affineProblemSpec_typed, affineProblemSpec, denoteExpr, denoteExprVec,
      OrderOp.eval_ge, EnvVal.get_snoc_self, hcons, paperNets]
    refine ⟨1, ?_, by norm_num⟩
    norm_num
  · rw [hiff paperNetsZero]
    simp only [affineProblemSpec_typed, affineProblemSpec, denoteExpr, OrderOp.eval_ge,
      EnvVal.get_snoc_self, paperNetsZero]
    rintro ⟨_, h1, _⟩; linarith

end Papers.arxiv_2402_01353
