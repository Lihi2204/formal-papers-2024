module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cynthia Kop, "A weakly monotonic, logically
   constrained, HORPO-variant", arXiv:2406.18493, https://arxiv.org/abs/2406.18493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Confluence
public import Cslib.Foundations.Relation.Termination
public import Papers.arxiv_2406_18493.Syntax

/-!
# Logically Constrained Simply Typed Rewriting Systems and Constrained Reduction Pairs

Formalization of LCSTRS signatures, theory terms, calculation reduction `→_κ`,
confluence and termination of `→_κ`, canonical calculation normal forms `↓_κ`,
and Definition 1 (`def:redpair`, constrained reduction pairs, `main.tex:95-118`)
of Cynthia Kop, *A weakly monotonic, logically constrained, HORPO-variant*
(`arXiv:2406.18493`).

## Main definitions

* `Papers.arxiv_2406_18493.LCSTRS`: LCSTRS signature with sorts, theory/value
  partition, first-order theory symbols, distinguished Boolean sort/`true` value,
  and calculation interpretation.
* `Papers.arxiv_2406_18493.CalcStep`: one-step calculation reduction `→_κ`.
* `Papers.arxiv_2406_18493.LCSTRS.calcNF`: unique calculation normal form `s↓_κ`.
* `Papers.arxiv_2406_18493.ConstrainedRel`, `Covers`, `IsConstrainedReductionPair`,
  `IsStronglyMonotonicConstrainedReductionPair`: Definition 1 (`def:redpair`,
  `main.tex:95-118`).

## Main results

* `Papers.arxiv_2406_18493.calcStep_terminating`,
  `Papers.arxiv_2406_18493.calcStep_confluent`,
  `Papers.arxiv_2406_18493.calcStep_convergent`: `→_κ` is terminating and confluent
  (using `Cslib.Foundations.Relation.Confluence`).
* `Papers.arxiv_2406_18493.calcNF_ground_theory_isValue`: every ground theory term
  of base sort normalizes to a value of that sort.
* `Papers.arxiv_2406_18493.calcNF_applyList_cases`: head-spine normalization dichotomy
  for well-typed curried terms.
-/

public section

namespace Papers.arxiv_2406_18493

universe u v w

/-! ### LCSTRS signature and theory interpretation -/

/-- Logically Constrained Simply Typed Rewriting System (LCSTRS) signature and theory
interpretation (following Guo–Kop 2024 as assumed in `main.tex:83-85,499-520`). -/
structure LCSTRS (Base : Type u) (Sym : Type v) (Var : Type w) where
  /-- Type of each function symbol. -/
  symType : Sym → SimpleType Base
  /-- Type of each variable. -/
  varType : Var → SimpleType Base
  /-- Every simple type is inhabited by at least one variable. -/
  var_inhabited : ∀ τ : SimpleType Base, ∃ x : Var, varType x = τ
  /-- Distinguished Boolean sort for logical constraints. -/
  boolSort : Base
  /-- Distinguished `true` value of sort `boolSort`. -/
  trueVal : Sym
  /-- Theory symbol predicate `Σ_theory`. -/
  isTheory : Sym → Prop
  /-- Value symbol predicate `Val ⊆ Σ_theory`. -/
  isValue : Sym → Prop
  /-- `trueVal` is a value. -/
  trueVal_isValue : isValue trueVal
  /-- `trueVal` has sort `boolSort`. -/
  trueVal_type : symType trueVal = .base boolSort
  /-- Every value is a theory symbol. -/
  isValue_imp_isTheory : ∀ {v}, isValue v → isTheory v
  /-- Every value has a base sort (arity 0). -/
  isValue_base : ∀ {v}, isValue v → ∃ ι, symType v = .base ι
  /-- Every theory symbol has a first-order type `ι₁ ⇒ … ⇒ ιₘ ⇒ ι`. -/
  isTheory_firstOrder : ∀ {f}, isTheory f → ∀ σ ∈ argTypes (symType f), ∃ ι, σ = .base ι
  /-- Calculation interpretation `J(f)(v₁, …, vₘ)` for non-value theory symbols. -/
  evalTheory : Sym → List Sym → Sym
  /-- `evalTheory` returns a value of the return sort when applied to matching values. -/
  evalTheory_spec : ∀ {f vs}, isTheory f → ¬ isValue f →
    List.Forall₂ (fun v σ ↦ isValue v ∧ symType v = σ) vs (argTypes (symType f)) →
    isValue (evalTheory f vs) ∧ symType (evalTheory f vs) = .base (retSort (symType f))

/-- Lift a collapsed `TypeStruct` to a `SimpleType Base` using `L.boolSort`. -/
@[expose] public def liftType {Base : Type u} (ι : Base) : TypeStruct → SimpleType Base
  | .base _ => .base ι
  | .arrow σ τ => .arrow (liftType ι σ) (liftType ι τ)

/-- Erasing a lifted type recovers the original `TypeStruct`. -/
@[simp] public theorem eraseType_liftType {Base : Type u} (ι : Base) (τ : TypeStruct) :
    eraseType (liftType ι τ) = τ := by
  induction τ with
  | base u => cases u; rfl
  | arrow σ τ ih₁ ih₂ => simp [liftType, ih₁, ih₂]

/-- Every collapsed `TypeStruct` is inhabited by a variable of `L`. -/
public theorem LCSTRS.var_inhabited_erased {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (τ : TypeStruct) :
    ∃ x : Var, eraseType (L.varType x) = τ := by
  obtain ⟨x, hx⟩ := L.var_inhabited (liftType L.boolSort τ)
  exact ⟨x, by rw [hx, eraseType_liftType]⟩

/-- Every value symbol has arity `0`. -/
public theorem LCSTRS.arity_eq_zero_of_isValue {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {v : Sym} (hv : L.isValue v) :
    arity (L.symType v) = 0 := by
  obtain ⟨ι, hι⟩ := L.isValue_base hv
  rw [hι, arity_base]

/-! ### Theory terms, ground terms, constraints, and respecting substitutions -/

/-- A term is a theory term if all function symbols occurring in it are theory symbols. -/
@[expose] public def LCSTRS.IsTheoryTerm {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) : RawTerm Sym Var → Prop
  | .var _ => True
  | .sym f => L.isTheory f
  | .app s t => L.IsTheoryTerm s ∧ L.IsTheoryTerm t

/-- A term is ground if no variables occur in it. -/
@[expose] public def IsGround {Sym : Type u} {Var : Type v} (s : RawTerm Sym Var) : Prop :=
  termVars s = ∅

/-- A term is a ground theory term if it is both a theory term and ground. -/
@[expose] public def LCSTRS.IsGroundTheoryTerm {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (s : RawTerm Sym Var) : Prop :=
  L.IsTheoryTerm s ∧ IsGround s

/-- A constraint `φ` is a theory term of sort `boolSort`. -/
@[expose] public def LCSTRS.IsConstraint {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (φ : RawTerm Sym Var) : Prop :=
  L.IsTheoryTerm φ ∧ HasType L.symType L.varType φ (.base L.boolSort)

/-- A substitution `γ` is well-typed if every variable `x` maps to a term of type `varType x`. -/
@[expose] public def LCSTRS.WellTypedSubst {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (γ : Var → RawTerm Sym Var) : Prop :=
  ∀ x, HasType L.symType L.varType (γ x) (L.varType x)

/-- Characterization of `IsTheoryTerm` on a spine application. -/
public theorem LCSTRS.isTheoryTerm_applyList_iff {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {h : RawTerm Sym Var} {args : List (RawTerm Sym Var)} :
    L.IsTheoryTerm (applyList h args) ↔ L.IsTheoryTerm h ∧ ∀ a ∈ args, L.IsTheoryTerm a := by
  induction args using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    simp only [applyList_concat, LCSTRS.IsTheoryTerm, ih, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨⟨hh, hxs⟩, ha⟩
      refine ⟨hh, fun b hb ↦ ?_⟩
      rcases hb with hb | rfl
      · exact hxs b hb
      · exact ha
    · rintro ⟨hh, hall⟩
      exact ⟨⟨hh, fun b hb ↦ hall b (Or.inl hb)⟩, hall a (Or.inr rfl)⟩

/-- Characterization of `IsGround` on a spine application. -/
public theorem isGround_applyList_iff {Sym : Type u} {Var : Type v}
    {h : RawTerm Sym Var} {args : List (RawTerm Sym Var)} :
    IsGround (applyList h args) ↔ IsGround h ∧ ∀ a ∈ args, IsGround a := by
  simp only [IsGround, termVars_applyList, Set.eq_empty_iff_forall_notMem,
    Set.mem_union, Set.mem_iUnion, not_or, not_exists, forall_and]
  constructor
  · rintro ⟨hh, hargs⟩
    exact ⟨hh, fun a ha x ↦ hargs x a ha⟩
  · rintro ⟨hh, hargs⟩
    exact ⟨hh, fun x a ha ↦ hargs a ha x⟩

/-- Substitution cannot eliminate non-theory symbols: if `s` is not a theory term, then
neither is `sγ`. -/
public theorem LCSTRS.not_isTheoryTerm_subst {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {γ : Var → RawTerm Sym Var} {s : RawTerm Sym Var}
    (hs : ¬ L.IsTheoryTerm s) :
    ¬ L.IsTheoryTerm (subst γ s) := by
  induction s with
  | var x => exact absurd trivial hs
  | sym f => simpa [subst, LCSTRS.IsTheoryTerm] using hs
  | app s t ihs iht =>
    intro h
    simp only [subst, LCSTRS.IsTheoryTerm] at h
    exact hs ⟨by_contra fun hns ↦ ihs hns h.1, by_contra fun hnt ↦ iht hnt h.2⟩

/-- Substituting ground theory terms for all variables of a theory term yields a ground
theory term. -/
public theorem LCSTRS.isGroundTheoryTerm_subst {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {γ : Var → RawTerm Sym Var} {s : RawTerm Sym Var}
    (hs : L.IsTheoryTerm s) (hγ : ∀ x ∈ termVars s, L.IsGroundTheoryTerm (γ x)) :
    L.IsGroundTheoryTerm (subst γ s) := by
  induction s with
  | var x => exact hγ x rfl
  | sym f => exact ⟨hs, rfl⟩
  | app s t ihs iht =>
    have h1 := ihs hs.1 (fun x hx ↦ hγ x (Or.inl hx))
    have h2 := iht hs.2 (fun x hx ↦ hγ x (Or.inr hx))
    refine ⟨⟨h1.1, h2.1⟩, ?_⟩
    have hg1 : termVars (subst γ s) = ∅ := h1.2
    have hg2 : termVars (subst γ t) = ∅ := h2.2
    simp [IsGround, subst, hg1, hg2]

/-! ### Calculation reduction `→_κ`, termination, confluence, and `↓_κ` -/

/-- One-step calculation reduction `s →_κ t` (`main.tex:31`). -/
inductive CalcStep {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) : RawTerm Sym Var → RawTerm Sym Var → Prop where
  /-- Root contraction `f v₁ ⋯ vₘ →_κ J(f)(v₁, …, vₘ)`. -/
  | root {f : Sym} {vs : List Sym} :
      L.isTheory f →
      ¬ L.isValue f →
      List.Forall₂ (fun v σ ↦ L.isValue v ∧ L.symType v = σ) vs (argTypes (L.symType f)) →
      CalcStep L (applyList (.sym f) (vs.map .sym)) (.sym (L.evalTheory f vs))
  /-- Congruence in the left argument of an application. -/
  | appLeft {s s' t : RawTerm Sym Var} :
      CalcStep L s s' → CalcStep L (.app s t) (.app s' t)
  /-- Congruence in the right argument of an application. -/
  | appRight {s t t' : RawTerm Sym Var} :
      CalcStep L t t' → CalcStep L (.app s t) (.app s t')

/-- Congruence of `CalcStep` on the head of a spine application. -/
public theorem CalcStep.applyList_head {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {h h' : RawTerm Sym Var} {args : List (RawTerm Sym Var)}
    (hh : CalcStep L h h') :
    CalcStep L (applyList h args) (applyList h' args) := by
  induction args using List.reverseRecOn with
  | nil => exact hh
  | append_singleton xs a ih =>
    simpa only [applyList_concat] using CalcStep.appLeft ih

/-- Congruence of `ReflTransGen (CalcStep L)` under application on the left. -/
public theorem calcStep_rtc_appLeft {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s s' t : RawTerm Sym Var}
    (h : Relation.ReflTransGen (CalcStep L) s s') :
    Relation.ReflTransGen (CalcStep L) (.app s t) (.app s' t) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.appLeft hstep)

/-- Congruence of `ReflTransGen (CalcStep L)` under application on the right. -/
public theorem calcStep_rtc_appRight {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s t t' : RawTerm Sym Var}
    (h : Relation.ReflTransGen (CalcStep L) t t') :
    Relation.ReflTransGen (CalcStep L) (.app s t) (.app s t') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.appRight hstep)

/-- Congruence of `ReflTransGen (CalcStep L)` across a full spine application. -/
public theorem calcStep_rtc_applyList {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {h h' : RawTerm Sym Var} {xs ys : List (RawTerm Sym Var)}
    (hh : Relation.ReflTransGen (CalcStep L) h h')
    (hxy : List.Forall₂ (Relation.ReflTransGen (CalcStep L)) xs ys) :
    Relation.ReflTransGen (CalcStep L) (applyList h xs) (applyList h' ys) := by
  induction hxy generalizing h h' with
  | nil => exact hh
  | cons ha _ ih =>
    exact ih ((calcStep_rtc_appLeft hh).trans (calcStep_rtc_appRight ha))

/-- `CalcStep` preserves term typing. -/
public theorem CalcStep.hasType {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s t : RawTerm Sym Var} {τ : SimpleType Base}
    (hstep : CalcStep L s t) (hs : HasType L.symType L.varType s τ) :
    HasType L.symType L.varType t τ := by
  induction hstep generalizing τ with
  | @root f vs hth hnv hfa =>
    obtain ⟨σs, hh, hfa_ty⟩ := hasType_applyList_iff.mp hs
    have heq_f : L.symType f = mkArrowList σs τ := (HasType.sym f).unique hh
    have hlen1 : vs.length = (argTypes (L.symType f)).length := hfa.length_eq
    have hlen2 : vs.length = σs.length := by simpa using hfa_ty.length_eq
    have har : arity (L.symType f) = σs.length + arity τ := by
      rw [heq_f, arity_mkArrowList]
    have har_τ : arity τ = 0 := by
      change (argTypes (L.symType f)).length = σs.length + arity τ at har
      omega
    obtain ⟨ι, rfl⟩ := arity_eq_zero_iff.mp har_τ
    have hret : retSort (L.symType f) = ι := by
      rw [heq_f, retSort_mkArrowList, retSort_base]
    have heval := (L.evalTheory_spec hth hnv hfa).2
    rw [hret] at heval
    exact heval ▸ HasType.sym (L.evalTheory f vs)
  | appLeft _ ih =>
    cases hs with
    | app hs₁ hs₂ => exact .app (ih hs₁) hs₂
  | appRight _ ih =>
    cases hs with
    | app hs₁ hs₂ => exact .app hs₁ (ih hs₂)

/-- `ReflTransGen (CalcStep L)` preserves term typing. -/
public theorem calcStep_rtc_hasType {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s t : RawTerm Sym Var} {τ : SimpleType Base}
    (h : Relation.ReflTransGen (CalcStep L) s t) (hs : HasType L.symType L.varType s τ) :
    HasType L.symType L.varType t τ := by
  induction h with
  | refl => exact hs
  | tail _ hstep ih => exact hstep.hasType ih

/-- `CalcStep` preserves non-theory status (and theory status). -/
public theorem CalcStep.isTheoryTerm_iff {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s t : RawTerm Sym Var}
    (hstep : CalcStep L s t) :
    L.IsTheoryTerm s ↔ L.IsTheoryTerm t := by
  induction hstep with
  | @root f vs hth hnv hfa =>
    have hval := (L.evalTheory_spec hth hnv hfa).1
    have h1 : L.IsTheoryTerm (applyList (.sym f) (vs.map .sym)) := by
      rw [LCSTRS.isTheoryTerm_applyList_iff]
      refine ⟨hth, fun a ha ↦ ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hiσ : i < (argTypes (L.symType f)).length := hfa.length_eq ▸ hi
      exact L.isValue_imp_isTheory ((List.forall₂_iff_get.mp hfa).2 i hi hiσ).1
    exact ⟨fun _ ↦ L.isValue_imp_isTheory hval, fun _ ↦ h1⟩
  | appLeft _ ih => exact and_congr_left' ih
  | appRight _ ih => exact and_congr_right' ih

/-- `ReflTransGen (CalcStep L)` preserves `IsTheoryTerm`. -/
public theorem calcStep_rtc_isTheoryTerm_iff {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s t : RawTerm Sym Var}
    (h : Relation.ReflTransGen (CalcStep L) s t) :
    L.IsTheoryTerm s ↔ L.IsTheoryTerm t := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans hstep.isTheoryTerm_iff

/-- `CalcStep` is stable under any substitution `γ`. -/
public theorem CalcStep.subst_mono {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {γ : Var → RawTerm Sym Var} {s t : RawTerm Sym Var}
    (hstep : CalcStep L s t) :
    CalcStep L (subst γ s) (subst γ t) := by
  induction hstep with
  | @root f vs hth hnv hfa =>
    rw [subst_applyList]
    have hmap : (vs.map RawTerm.sym).map (subst γ) = vs.map RawTerm.sym := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact .root hth hnv hfa
  | appLeft _ ih => exact .appLeft ih
  | appRight _ ih => exact .appRight ih

/-- `ReflTransGen (CalcStep L)` is stable under any substitution `γ`. -/
public theorem calcStep_rtc_subst {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {γ : Var → RawTerm Sym Var} {s t : RawTerm Sym Var}
    (h : Relation.ReflTransGen (CalcStep L) s t) :
    Relation.ReflTransGen (CalcStep L) (subst γ s) (subst γ t) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih hstep.subst_mono

/-- Decreasing measure proving termination of `CalcStep`. -/
private noncomputable def calcMeasure {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) : RawTerm Sym Var → ℕ
  | .var _ => 0
  | .sym f => by classical exact if L.isValue f then 0 else 1
  | .app s t => calcMeasure L s + calcMeasure L t + 1

private theorem calcMeasure_applyList_ge {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (h : RawTerm Sym Var) (args : List (RawTerm Sym Var)) :
    calcMeasure L h ≤ calcMeasure L (applyList h args) := by
  induction args using List.reverseRecOn with
  | nil => exact le_refl _
  | append_singleton xs a ih =>
    rw [applyList_concat]
    simp only [calcMeasure]
    omega

private theorem calcMeasure_lt_of_calcStep {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s t : RawTerm Sym Var}
    (hstep : CalcStep L s t) :
    calcMeasure L t < calcMeasure L s := by
  induction hstep with
  | @root f vs hth hnv hfa =>
    have hval := (L.evalTheory_spec hth hnv hfa).1
    have ht0 : calcMeasure L (.sym (L.evalTheory f vs)) = 0 := by
      classical
      simp [calcMeasure, hval]
    have hf1 : calcMeasure L (.sym f) = 1 := by
      classical
      simp [calcMeasure, hnv]
    have hge := calcMeasure_applyList_ge L (.sym f) (vs.map .sym)
    omega
  | appLeft _ ih => simp only [calcMeasure]; omega
  | appRight _ ih => simp only [calcMeasure]; omega

/-- Calculation reduction `→_κ` is terminating (`Relation.Terminating`). -/
public theorem calcStep_terminating {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) :
    Relation.Terminating (CalcStep L) := by
  have hwf : WellFounded (fun t s ↦ calcMeasure L t < calcMeasure L s) :=
    InvImage.wf (calcMeasure L) Nat.lt_wfRel.wf
  exact Subrelation.wf (fun h ↦ calcMeasure_lt_of_calcStep h) hwf

/-- A value term `.sym v` is in `CalcStep`-normal form. -/
public theorem normal_of_isValue {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {v : Sym} (hv : L.isValue v) :
    Relation.Normal (CalcStep L) (.sym v) := by
  rintro ⟨t, hstep⟩
  generalize hs : RawTerm.sym v = s at hstep
  cases hstep with
  | @root f vs _ hnv _ =>
    have heq : applyList (.sym f) (vs.map .sym) = applyList (.sym v) [] := hs.symm
    obtain ⟨rfl, _⟩ := applyList_sym_inj heq
    exact hnv hv
  | appLeft _ => cases hs
  | appRight _ => cases hs

/-- A variable term `.var x` is in `CalcStep`-normal form. -/
public theorem normal_var {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (x : Var) :
    Relation.Normal (CalcStep L) (.var x) := by
  rintro ⟨t, hstep⟩
  generalize hs : RawTerm.var x = s at hstep
  cases hstep with
  | @root f vs _ _ _ =>
    have heq : applyList (.var x) [] = applyList (.sym f) (vs.map .sym) := hs
    exact absurd heq (applyList_var_ne_sym x f [] _)
  | appLeft _ => cases hs
  | appRight _ => cases hs

/-- No proper prefix of a `CalcStep.root` redex can take a `CalcStep`. -/
private theorem no_calcStep_prefix {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {f : Sym} {vs : List Sym}
    (hlt : vs.length < (argTypes (L.symType f)).length)
    (hvals : ∀ v ∈ vs, L.isValue v) :
    Relation.Normal (CalcStep L) (applyList (.sym f) (vs.map .sym)) := by
  induction vs using List.reverseRecOn with
  | nil =>
    rintro ⟨t, hstep⟩
    generalize hs : RawTerm.sym f = s at hstep
    cases hstep with
    | @root f' vs' _ _ hfa =>
      have heq : applyList (.sym f') (vs'.map .sym) = applyList (.sym f) [] := hs.symm
      obtain ⟨rfl, hnil⟩ := applyList_sym_inj heq
      have hvs0 : vs' = [] := List.map_eq_nil_iff.mp hnil
      subst hvs0
      have hlen := hfa.length_eq
      simp at hlen hlt
      omega
    | appLeft _ => cases hs
    | appRight _ => cases hs
  | append_singleton xs v ih =>
    rintro ⟨t, hstep⟩
    rw [List.map_append, List.map_singleton, applyList_concat] at hstep
    generalize hs : RawTerm.app (applyList (.sym f) (xs.map .sym)) (.sym v) = s at hstep
    cases hstep with
    | @root f' vs' _ _ hfa =>
      have heq : applyList (.sym (Var := Var) f') (vs'.map (.sym (Var := Var))) =
          applyList (.sym (Var := Var) f) ((xs ++ [v]).map (.sym (Var := Var))) := by
        simpa [List.map_append, List.map_singleton, applyList_concat] using hs.symm
      obtain ⟨rfl, hmap⟩ := applyList_sym_inj heq
      have hlen1 : vs'.length = (xs ++ [v]).length := by
        have := congrArg List.length hmap
        simpa using this
      have hlen2 : vs'.length = (argTypes (L.symType f')).length := hfa.length_eq
      omega
    | appLeft hstep' =>
      injection hs with hs₁ _
      rw [← hs₁] at hstep'
      exact ih (by simp at hlt; omega) (fun u hu ↦ hvals u (by simp [hu])) ⟨_, hstep'⟩
    | appRight hstep' =>
      injection hs with _ hs₂
      rw [← hs₂] at hstep'
      exact normal_of_isValue (hvals v (by simp)) ⟨_, hstep'⟩

/-- Any `CalcStep` out of a root redex must produce the exact root contractum. -/
private theorem calcStep_of_root_redex {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {f : Sym} {vs : List Sym} {t : RawTerm Sym Var}
    (hfa : List.Forall₂ (fun v σ ↦ L.isValue v ∧ L.symType v = σ) vs (argTypes (L.symType f)))
    (hstep : CalcStep L (applyList (.sym f) (vs.map .sym)) t) :
    t = .sym (L.evalTheory f vs) := by
  have hvals : ∀ v ∈ vs, L.isValue v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hiσ : i < (argTypes (L.symType f)).length := hfa.length_eq ▸ hi
    exact ((List.forall₂_iff_get.mp hfa).2 i hi hiσ).1
  generalize hs : applyList (.sym f) (vs.map .sym) = s at hstep
  cases hstep with
  | @root f' vs' _ _ _ =>
    obtain ⟨rfl, hmap⟩ := applyList_sym_inj hs
    have hinj : Function.Injective (RawTerm.sym : Sym → RawTerm Sym Var) := fun _ _ h ↦ by
      injection h
    have hvs : vs' = vs := (List.map_injective_iff.mpr hinj hmap).symm
    subst hvs
    rfl
  | appLeft hstep' =>
    rcases List.eq_nil_or_concat vs with rfl | ⟨xs, v, rfl⟩
    · simp at hs
    · simp only [List.concat_eq_append, List.map_append, List.map_singleton,
        applyList_concat] at hs
      injection hs with hs₁ _
      rw [← hs₁] at hstep'
      have hlen : xs.length < (argTypes (L.symType f)).length := by
        have := hfa.length_eq; simp at this; omega
      exact absurd ⟨_, hstep'⟩ (no_calcStep_prefix hlen (fun u hu ↦ hvals u (by simp [hu])))
  | appRight hstep' =>
    rcases List.eq_nil_or_concat vs with rfl | ⟨xs, v, rfl⟩
    · simp at hs
    · simp only [List.concat_eq_append, List.map_append, List.map_singleton,
        applyList_concat] at hs
      injection hs with _ hs₂
      rw [← hs₂] at hstep'
      exact absurd ⟨_, hstep'⟩ (normal_of_isValue (hvals v (by simp)))

/-- Calculation reduction `→_κ` is locally confluent. -/
public theorem calcStep_locallyConfluent {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) :
    Relation.LocallyConfluent (CalcStep L) := by
  intro s t₁ t₂ h₁ h₂
  induction h₁ generalizing t₂ with
  | root _ _ hfa =>
    have heq := calcStep_of_root_redex hfa h₂
    rw [heq]
    exact ⟨_, .refl, .refl⟩
  | @appLeft s₁ s₁' t h₁' ih =>
    generalize hs : RawTerm.app s₁ t = s₀ at h₂
    cases h₂ with
    | root _ _ hfa =>
      have heq := calcStep_of_root_redex hfa (hs ▸ CalcStep.appLeft h₁')
      rw [heq]
      exact ⟨_, .refl, .refl⟩
    | appLeft h₂' =>
      injection hs with hs₁ hs₂
      subst hs₁ hs₂
      obtain ⟨u, hu₁, hu₂⟩ := ih h₂'
      exact ⟨.app u t, calcStep_rtc_appLeft hu₁, calcStep_rtc_appLeft hu₂⟩
    | appRight h₂' =>
      injection hs with hs₁ hs₂
      subst hs₁ hs₂
      exact ⟨.app s₁' _, .single (.appRight h₂'), .single (.appLeft h₁')⟩
  | @appRight s₁ t₁ t₁' h₁' ih =>
    generalize hs : RawTerm.app s₁ t₁ = s₀ at h₂
    cases h₂ with
    | root _ _ hfa =>
      have heq := calcStep_of_root_redex hfa (hs ▸ CalcStep.appRight h₁')
      rw [heq]
      exact ⟨_, .refl, .refl⟩
    | appLeft h₂' =>
      injection hs with hs₁ hs₂
      subst hs₁ hs₂
      exact ⟨.app _ t₁', .single (.appLeft h₂'), .single (.appRight h₁')⟩
    | appRight h₂' =>
      injection hs with hs₁ hs₂
      subst hs₁ hs₂
      obtain ⟨u, hu₁, hu₂⟩ := ih h₂'
      exact ⟨.app s₁ u, calcStep_rtc_appRight hu₁, calcStep_rtc_appRight hu₂⟩

/-- Calculation reduction `→_κ` is confluent (by Newman's lemma from Cslib). -/
public theorem calcStep_confluent {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) :
    Relation.Confluent (CalcStep L) :=
  Relation.LocallyConfluent.terminating_toConfluent
    (calcStep_locallyConfluent L) (calcStep_terminating L)

/-- Calculation reduction `→_κ` is convergent (confluent and terminating). -/
public theorem calcStep_convergent {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) :
    Relation.Convergent (CalcStep L) :=
  ⟨calcStep_confluent L, calcStep_terminating L⟩

/-- Canonical calculation normal form `s↓_κ` (`main.tex:28`), uniquely determined by
convergence of `→_κ` (`Cslib`'s `Relation.Convergent.unique_normal`). -/
public noncomputable def LCSTRS.calcNF {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (s : RawTerm Sym Var) : RawTerm Sym Var :=
  Classical.choose ((calcStep_convergent L).unique_normal s)

/-- Specification of `calcNF`: `s →_κ* s↓_κ` and `s↓_κ` is in `CalcStep`-normal form. -/
public theorem LCSTRS.calcNF_spec {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (s : RawTerm Sym Var) :
    Relation.ReflTransGen (CalcStep L) s (L.calcNF s) ∧ Relation.Normal (CalcStep L) (L.calcNF s) :=
  (Classical.choose_spec ((calcStep_convergent L).unique_normal s)).1

/-- Uniqueness of calculation normal forms. -/
public theorem LCSTRS.calcNF_unique {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s u : RawTerm Sym Var}
    (hred : Relation.ReflTransGen (CalcStep L) s u)
    (hnorm : Relation.Normal (CalcStep L) u) :
    u = L.calcNF s :=
  (Classical.choose_spec ((calcStep_convergent L).unique_normal s)).2 u ⟨hred, hnorm⟩

/-- `s↓_κ = s` for any term already in `CalcStep`-normal form. -/
public theorem LCSTRS.calcNF_of_normal {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s : RawTerm Sym Var}
    (hnorm : Relation.Normal (CalcStep L) s) :
    L.calcNF s = s :=
  (L.calcNF_unique .refl hnorm).symm

/-- `s →_κ* t` implies `s↓_κ = t↓_κ`. -/
public theorem LCSTRS.calcNF_eq_of_rtc {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s t : RawTerm Sym Var}
    (h : Relation.ReflTransGen (CalcStep L) s t) :
    L.calcNF s = L.calcNF t := by
  have ht := L.calcNF_spec t
  exact (L.calcNF_unique (h.trans ht.1) ht.2).symm

/-- `s↓_κ = t↓_κ` implies `(sγ)↓_κ = (tγ)↓_κ` (`main.tex:615-616`). -/
public theorem LCSTRS.calcNF_subst_congr {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {γ : Var → RawTerm Sym Var} {s t : RawTerm Sym Var}
    (h : L.calcNF s = L.calcNF t) :
    L.calcNF (subst γ s) = L.calcNF (subst γ t) := by
  have hs := calcStep_rtc_subst (γ := γ) (L.calcNF_spec s).1
  have ht := calcStep_rtc_subst (γ := γ) (L.calcNF_spec t).1
  rw [L.calcNF_eq_of_rtc hs, L.calcNF_eq_of_rtc ht, h]

/-- `calcNF` preserves typing. -/
public theorem LCSTRS.calcNF_hasType {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s : RawTerm Sym Var} {τ : SimpleType Base}
    (hs : HasType L.symType L.varType s τ) :
    HasType L.symType L.varType (L.calcNF s) τ :=
  calcStep_rtc_hasType (L.calcNF_spec s).1 hs

/-- `calcNF` preserves `IsTheoryTerm`. -/
public theorem LCSTRS.calcNF_isTheoryTerm_iff {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s : RawTerm Sym Var} :
    L.IsTheoryTerm (L.calcNF s) ↔ L.IsTheoryTerm s :=
  (calcStep_rtc_isTheoryTerm_iff (L.calcNF_spec s).1).symm

/-- `calcNF` of a value `.sym v` is `.sym v`. -/
public theorem LCSTRS.calcNF_of_isValue {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {v : Sym} (hv : L.isValue v) :
    L.calcNF (.sym v) = .sym v :=
  L.calcNF_of_normal (normal_of_isValue hv)

/-- Normalizing a spine application factors through normalizing the head and arguments. -/
public theorem LCSTRS.calcNF_applyList {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (h : RawTerm Sym Var) (args : List (RawTerm Sym Var)) :
    L.calcNF (applyList h args) = L.calcNF (applyList (L.calcNF h) (args.map L.calcNF)) := by
  apply L.calcNF_eq_of_rtc
  refine calcStep_rtc_applyList (L.calcNF_spec h).1 ?_
  induction args with
  | nil => exact .nil
  | cons a xs ih => exact .cons (L.calcNF_spec a).1 ih

/-- If `applyList h ws` is well-typed with atomic head `h` (`var` or `sym`) and every `w ∈ ws`
is in `CalcStep`-normal form, then either `applyList h ws` is itself `CalcStep`-normal, or it
contracts at the root to a value of the same base sort. -/
public theorem calcNF_applyList_normal_args_cases {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {h : RawTerm Sym Var} {ws : List (RawTerm Sym Var)}
    {τ : SimpleType Base}
    (hatom : (∃ x, h = .var x) ∨ (∃ f, h = .sym f))
    (hty : HasType L.symType L.varType (applyList h ws) τ)
    (hnorm : ∀ w ∈ ws, Relation.Normal (CalcStep L) w) :
    L.calcNF (applyList h ws) = applyList h ws ∨
      ∃ f vs, h = .sym f ∧ L.isTheory f ∧ ¬ L.isValue f ∧
        ws = vs.map .sym ∧
        List.Forall₂ (fun v σ ↦ L.isValue v ∧ L.symType v = σ) vs (argTypes (L.symType f)) ∧
        τ = .base (retSort (L.symType f)) ∧
        L.calcNF (applyList h ws) = .sym (L.evalTheory f vs) := by
  classical
  by_cases hred : Relation.Normal (CalcStep L) (applyList h ws)
  · exact Or.inl (L.calcNF_of_normal hred)
  · right
    have hex : ∃ u, CalcStep L (applyList h ws) u := by
      by_contra hnone
      exact hred hnone
    obtain ⟨u, hstep⟩ := hex
    -- Prove by reverse induction on `ws` that any `CalcStep` must be at the root.
    have hroot : ∀ {ws' : List (RawTerm Sym Var)} {τ' : SimpleType Base} {u' : RawTerm Sym Var},
        HasType L.symType L.varType (applyList h ws') τ' →
        (∀ w ∈ ws', Relation.Normal (CalcStep L) w) →
        CalcStep L (applyList h ws') u' →
        ∃ f vs, h = .sym f ∧ L.isTheory f ∧ ¬ L.isValue f ∧
          ws' = vs.map .sym ∧
          List.Forall₂ (fun v σ ↦ L.isValue v ∧ L.symType v = σ) vs (argTypes (L.symType f)) := by
      intro ws'
      induction ws' using List.reverseRecOn with
      | nil =>
        intro τ' u' _ _ hst
        rcases hatom with ⟨x, rfl⟩ | ⟨f, rfl⟩
        · exact absurd ⟨u', hst⟩ (normal_var L x)
        · generalize hs : RawTerm.sym f = s at hst
          cases hst with
          | @root f' vs' hth hnv hfa =>
            have heq : applyList (.sym f') (vs'.map .sym) = applyList (.sym f) [] := hs.symm
            obtain ⟨rfl, hnil⟩ := applyList_sym_inj heq
            have hvs0 : vs' = [] := List.map_eq_nil_iff.mp hnil
            subst hvs0
            exact ⟨f', [], rfl, hth, hnv, rfl, hfa⟩
          | appLeft _ => cases hs
          | appRight _ => cases hs
      | append_singleton xs a ih =>
        intro τ' u' hty' hnorm' hst
        rw [applyList_concat] at hty' hst
        generalize hs : RawTerm.app (applyList h xs) a = s at hst
        cases hst with
        | @root f' vs' hth hnv hfa =>
          have heq : applyList h (xs ++ [a]) = applyList (.sym f') (vs'.map .sym) := by
            simpa [applyList_concat] using hs
          rcases hatom with ⟨x, rfl⟩ | ⟨f, rfl⟩
          · exact absurd heq (applyList_var_ne_sym x f' (xs ++ [a]) _)
          · obtain ⟨rfl, hmap⟩ := applyList_sym_inj heq.symm
            exact ⟨f', vs', rfl, hth, hnv, hmap.symm, hfa⟩
        | appLeft hst' =>
          injection hs with hs₁ _
          rw [← hs₁] at hst'
          cases hty' with
          | app hxs _ =>
            obtain ⟨f, vs, rfl, _, _, hxs_eq, hfa⟩ :=
              ih hxs (fun w hw ↦ hnorm' w (by simp [hw])) hst'
            -- The prefix has arrow type, contradicting `vs.length = arity f`.
            obtain ⟨har, _⟩ := hasType_applyList_arg (hxs_eq ▸ hxs) (.sym f)
            have hlen : vs.length = arity (L.symType f) := by
              simpa only [length_argTypes] using hfa.length_eq
            simp only [List.length_map, arity_arrow] at har
            omega
        | appRight hst' =>
          injection hs with _ hs₂
          rw [← hs₂] at hst'
          exact absurd ⟨_, hst'⟩ (hnorm' a (by simp))
    obtain ⟨f, vs, rfl, hth, hnv, rfl, hfa⟩ := hroot hty hnorm hstep
    have hstep_root : CalcStep L (applyList (.sym f) (vs.map .sym)) (.sym (L.evalTheory f vs)) :=
      .root hth hnv hfa
    have heval := L.evalTheory_spec hth hnv hfa
    have hnf : L.calcNF (applyList (.sym f) (vs.map .sym)) = .sym (L.evalTheory f vs) :=
      (L.calcNF_unique (.single hstep_root) (normal_of_isValue heval.1)).symm
    have hty_res := hstep_root.hasType hty
    have hτ : τ = .base (retSort (L.symType f)) := (hty_res.unique (.sym _)).trans heval.2
    exact ⟨f, vs, rfl, hth, hnv, rfl, hfa, hτ, hnf⟩

/-- Pointwise `ReflTransGen (CalcStep L)` from a list of terms to its `calcNF` map. -/
private theorem calcStep_rtc_map_calcNF {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (xs : List (RawTerm Sym Var)) :
    List.Forall₂ (Relation.ReflTransGen (CalcStep L)) xs (xs.map L.calcNF) := by
  induction xs with
  | nil => exact .nil
  | cons a tl ihtl => exact .cons (L.calcNF_spec a).1 ihtl

/-- Every ground theory term of base sort `ι` evaluates under `↓_κ` to a value of sort `ι`
(`main.tex:605-606,654-655`). -/
public theorem calcNF_ground_theory_isValue {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {s : RawTerm Sym Var} {ι : Base}
    (hth : L.IsTheoryTerm s) (hgr : IsGround s)
    (hty : HasType L.symType L.varType s (.base ι)) :
    ∃ v : Sym, L.isValue v ∧ L.symType v = .base ι ∧ L.calcNF s = .sym v := by
  induction hn : termSize s using Nat.strong_induction_on generalizing s ι with
  | ind k ih =>
    rcases eq_applyList_var_or_sym s with ⟨x, xs, rfl⟩ | ⟨f, xs, rfl⟩
    · have hx : x ∈ termVars (applyList (.var x) xs) := by
        rw [termVars_applyList]; exact Or.inl rfl
      rw [hgr] at hx
      exact hx.elim
    · rw [LCSTRS.isTheoryTerm_applyList_iff] at hth
      rw [isGround_applyList_iff] at hgr
      obtain ⟨hf_th, hxs_th⟩ := hth
      obtain ⟨_, hxs_gr⟩ := hgr
      obtain ⟨har, hargs_ty⟩ := hasType_applyList_arg hty (.sym f)
      simp only [arity_base, add_zero] at har
      have hxs_vals : ∀ (i : ℕ) (hi : i < xs.length),
          ∃ v : Sym, L.isValue v ∧
            ∃ (hτi : i < (argTypes (L.symType f)).length),
              L.symType v = (argTypes (L.symType f))[i] ∧ L.calcNF xs[i] = .sym v := by
        intro i hi
        obtain ⟨hτi, hty_i⟩ := hargs_ty i hi
        obtain ⟨ι_i, hι_i⟩ := L.isTheory_firstOrder hf_th _ (List.getElem_mem hτi)
        have hlt : termSize xs[i] < k := hn ▸ termSize_lt_applyList (List.getElem_mem hi)
        obtain ⟨v, hv, hvty, hvnf⟩ := ih _ hlt (hxs_th _ (List.getElem_mem hi))
          (hxs_gr _ (List.getElem_mem hi)) (hι_i ▸ hty_i) rfl
        exact ⟨v, hv, hτi, hvty.trans hι_i.symm, hvnf⟩
      by_cases hfv : L.isValue f
      · have hxs_nil : xs = [] := by
          have har0 := L.arity_eq_zero_of_isValue hfv
          have hlen0 : xs.length = 0 := har.trans har0
          exact List.eq_nil_of_length_eq_zero hlen0
        subst hxs_nil
        exact ⟨f, hfv, (HasType.sym f).unique hty, L.calcNF_of_isValue hfv⟩
      · classical
        let vs : List Sym := List.ofFn fun (i : Fin xs.length) ↦ Classical.choose (hxs_vals i.1 i.2)
        have hvs_map : xs.map L.calcNF = vs.map .sym := by
          apply List.ext_getElem
          · simp [vs]
          · intro i hi₁ hi₂
            have hi : i < xs.length := by simpa using hi₁
            have hspec := Classical.choose_spec (hxs_vals i hi)
            simp only [List.getElem_map, List.getElem_ofFn, vs]
            exact hspec.2.2.2
        have hvs_fa : List.Forall₂ (fun v σ ↦ L.isValue v ∧ L.symType v = σ)
            vs (argTypes (L.symType f)) := by
          rw [List.forall₂_iff_get]
          refine ⟨by simpa only [List.length_ofFn, length_argTypes, vs] using har,
            fun i hi hiσ ↦ ?_⟩
          have hi_xs : i < xs.length := by simpa [vs] using hi
          have hspec := Classical.choose_spec (hxs_vals i hi_xs)
          have hget : vs.get ⟨i, hi⟩ = Classical.choose (hxs_vals i hi_xs) := by
            simp [vs]
          rw [hget]
          exact ⟨hspec.1, hspec.2.2.1⟩
        have hred : Relation.ReflTransGen (CalcStep L) (applyList (.sym f) xs)
            (.sym (L.evalTheory f vs)) := by
          have h1 : Relation.ReflTransGen (CalcStep L) (applyList (.sym f) xs)
              (applyList (.sym f) (xs.map L.calcNF)) :=
            calcStep_rtc_applyList .refl (calcStep_rtc_map_calcNF L xs)
          rw [hvs_map] at h1
          exact h1.tail (.root hf_th hfv hvs_fa)
        have heval := L.evalTheory_spec hf_th hfv hvs_fa
        have hnf : L.calcNF (applyList (.sym f) xs) = .sym (L.evalTheory f vs) :=
          (L.calcNF_unique hred (normal_of_isValue heval.1)).symm
        have hty_res := calcStep_rtc_hasType hred hty
        exact ⟨L.evalTheory f vs, heval.1, (HasType.sym _).unique hty_res, hnf⟩

/-! ### Definition 1 (`def:redpair`, `main.tex:95-118`): Constrained reduction pairs -/

/-- A substitution `γ` respects a constraint `φ` if it is well-typed, maps every variable
of `φ` to a ground theory term, and satisfies `(φγ)↓_κ = trueVal`. -/
@[expose] public def LCSTRS.Respects {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (φ : RawTerm Sym Var) (γ : Var → RawTerm Sym Var) : Prop :=
  L.WellTypedSubst γ ∧
  (∀ x ∈ termVars φ, L.IsGroundTheoryTerm (γ x)) ∧
  L.calcNF (subst γ φ) = .sym L.trueVal

/-- A constrained relation `R` is a set of tuples `(s, t, φ, Lset)` (denoted `s R_φ^L t`,
Definition 1, `main.tex:96-98`). -/
public abbrev ConstrainedRel (Sym : Type v) (Var : Type w) : Type max v w :=
  RawTerm Sym Var → RawTerm Sym Var → RawTerm Sym Var → Set Var → Prop

/-- A binary relation `R'` on terms covers a constrained relation `R` if `s R_φ^L t` implies
`(sγ)↓_κ R' (tγ)↓_κ` for every substitution `γ` respecting `φ` and mapping `L` to ground
theory terms (Definition 1, `main.tex:100-102`). -/
@[expose] public def Covers {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var)
    (R' : RawTerm Sym Var → RawTerm Sym Var → Prop)
    (R : ConstrainedRel Sym Var) : Prop :=
  ∀ s t φ Lset, R s t φ Lset →
    ∀ γ, L.Respects φ γ → (∀ x ∈ Lset, L.IsGroundTheoryTerm (γ x)) →
      R' (L.calcNF (subst γ s)) (L.calcNF (subst γ t))

/-- A pair `(R_ge, R_gt)` of constrained relations is a constrained reduction pair
(Definition 1, `main.tex:104-115`) if there exist a reflexive relation `⊒` covering `R_ge`
and a well-founded relation `⊐` covering `R_gt` such that `→_κ ⊆ ⊒`,
`(⊒ · ⊐ ⊆ ⊐⁺ ∨ ⊐ · ⊒ ⊆ ⊐⁺)`, and `⊒` is monotonic for every appropriately-typed context. -/
@[expose] public def IsConstrainedReductionPair {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var)
    (R_ge R_gt : ConstrainedRel Sym Var) : Prop :=
  ∃ sqge sqgt : RawTerm Sym Var → RawTerm Sym Var → Prop,
    (∀ s τ, HasType L.symType L.varType s τ → sqge s s) ∧
    Covers L sqge R_ge ∧
    Relation.Terminating (fun s t : TypedTerm L.symType L.varType ↦ sqgt s.1 t.1) ∧
    Covers L sqgt R_gt ∧
    (∀ s t τ, HasType L.symType L.varType s τ → CalcStep L s t → sqge s t) ∧
    ((∀ s t u, sqge s t → sqgt t u → Relation.TransGen sqgt s u) ∨
      (∀ s t u, sqgt s t → sqge t u → Relation.TransGen sqgt s u)) ∧
    (∀ C s t σ τ, HasContextType L.symType L.varType C σ τ →
      HasType L.symType L.varType s σ → HasType L.symType L.varType t σ →
      sqge s t → sqge (C.fill s) (C.fill t))

/-- A constrained reduction pair `(R_ge, R_gt)` is strongly monotonic if the witnessing
well-founded relation `⊐` is also monotonic for every appropriately-typed context
(Definition 1, `main.tex:116-117`). -/
@[expose] public def IsStronglyMonotonicConstrainedReductionPair {Base : Type u} {Sym : Type v}
    {Var : Type w} (L : LCSTRS Base Sym Var)
    (R_ge R_gt : ConstrainedRel Sym Var) : Prop :=
  ∃ sqge sqgt : RawTerm Sym Var → RawTerm Sym Var → Prop,
    (∀ s τ, HasType L.symType L.varType s τ → sqge s s) ∧
    Covers L sqge R_ge ∧
    Relation.Terminating (fun s t : TypedTerm L.symType L.varType ↦ sqgt s.1 t.1) ∧
    Covers L sqgt R_gt ∧
    (∀ s t τ, HasType L.symType L.varType s τ → CalcStep L s t → sqge s t) ∧
    ((∀ s t u, sqge s t → sqgt t u → Relation.TransGen sqgt s u) ∨
      (∀ s t u, sqgt s t → sqge t u → Relation.TransGen sqgt s u)) ∧
    (∀ C s t σ τ, HasContextType L.symType L.varType C σ τ →
      HasType L.symType L.varType s σ → HasType L.symType L.varType t σ →
      sqge s t → sqge (C.fill s) (C.fill t)) ∧
    (∀ C s t σ τ, HasContextType L.symType L.varType C σ τ →
      HasType L.symType L.varType s σ → HasType L.symType L.varType t σ →
      sqgt s t → sqgt (C.fill s) (C.fill t))

end Papers.arxiv_2406_18493
