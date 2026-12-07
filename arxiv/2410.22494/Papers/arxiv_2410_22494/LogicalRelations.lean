module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Barbarossa, "An excursion into
   Dialectica and Differentiation", arXiv:2410.22494, https://arxiv.org/abs/2410.22494. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22494.DialecticaTransform
public import Papers.arxiv_2410_22494.DiffLinearLenses
public import Papers.arxiv_2410_22494.RelModel

/-!
# Categorical Logical Relations for Dialectica and Differentiation

This module formalizes Section 2.2 of Barbarossa (`arXiv:2410.22494`): the categorical
interpretation of `STLC` in `CoKl C`, the mutually inductive logical relations `∼` (`simRel`) and
`⋈` (`bowtieRel`), the lifting of the six ground closure rules, a concrete counterexample in
`RelCat` to the two erroneous first-component equalities in the published proof of Theorem 2.6(2),
the repaired main theorem under first-component irrelevance of `bowtieBase`, Corollary 2.7,
Remark 2.8, and a non-vacuous instantiation on `RelCat`:

* **Section 1**: Interpretation of `STLC` in `CoKl C` (`semType`, `semCtx`, `varToCtxVar`,
  `evalSTerm`, `evalSingle`, `iterArr`, `evalVecST`).
* **Section 2**: Definition 2.3 (`def:log_rels`, Figure `fig:log_rel`): `simRel`, `bowtieRel`,
  `simTuple`, and `toWSubst`.
* **Section 3**: Lemma 2.4 (`lm:lift`, Figure `fig:rules`): `GroundRules` and lifted closure
  theorems (`simRel_eqv`, `bowtieRel_eqv`, `bowtieRel_zero`, `bowtieRel_add`, `bowtieRel_bind`,
  `bowtieRel_eval`, `bowtieRel_d`).
* **Section 4**: Counterexamples in `RelCat` (`app_proof_step1_counterexample`,
  `app_proof_step2_counterexample`), Theorem 2.6 (`th:main`: `main_logical_relations`,
  `main_logical_relations_witness`, `main_logical_relations_counter`), Corollary 2.7
  (`cor:dial_rev`: `dial_rev_cor`), Rmk 2.8 (`dial_rev_single_var`, `dial_rev_single_var_ctx`).
* **Section 5**: Concrete non-vacuous instantiation on `RelCat` (`relGroundRules`,
  `relSimBase_nontrivial`, `rel_main_logical_relations_witness`, `rel_dial_rev_single_var_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22494

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ClassicalDiLLCategory
open scoped ZeroObject

universe u v w₁ w₂

/-! ### 1. Interpretation of `STLC` in `CoKl C` (Section 2.2) -/

section STLCInterpretation

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C]

/-- Evaluating a closed coKleisli arrow `f : !0 ⟶ B` at the empty tuple `.nil` is `f` itself. -/
@[simp] theorem evalAt_nil {B : C} (f : (bang (C := C)).obj (0 : C) ⟶ B) :
    evalAt (Γ := []) f .nil = f := by
  rw [evalAt_def, ctxTupleMap_nil, ← prom_zero_obj_eq, wkn_zero_comp_seelyUnit_hom,
    Category.id_comp]

private theorem d_eqToHom {X Y : C} (h : X = Y) :
    d X ≫ eqToHom h = eqToHom (congrArg (bang (C := C)).obj h) ≫ d Y := by subst h; simp

private theorem restr_id_eqToHom {A X Y : C} (p : 𝟙_ C ⟶ (bang (C := C)).obj A) (h : X = Y) :
    restr (𝟙 ((bang (C := C)).obj A ⟶[C] X)) p ≫ eqToHom h =
      eqToHom (congrArg ((ihom ((bang (C := C)).obj A)).obj) h) ≫
        restr (𝟙 ((bang (C := C)).obj A ⟶[C] Y)) p := by subst h; simp

variable {G : Type w₁}

/-- Right-nested simple arrow type `[A₁ → [A₂ → ... → [Aₙ → B]]]`. -/
abbrev iterArr : List (SType G) → SType G → SType G
  | [], B => B
  | A :: As, B => .arr A (iterArr As B)

theorem iterArr_append (As Bs : List (SType G)) (F : SType G) :
    iterArr (As ++ Bs) F = iterArr As (iterArr Bs F) := by
  induction As with
  | nil => rfl
  | cons A As ih => exact congrArg (SType.arr A) ih

variable (semG : G → C)

/-- Canonical interpretation of simple types `SType G` as objects of a classical DiLL category
`C` extending a ground-type interpretation `semG : G → C` (Section 2.2). -/
abbrev semType : SType G → C
  | .base α => semG α
  | .arr E F => (bang (C := C)).obj (semType E) ⟶[C] semType F

/-- Interpretation of an `STLC` typing context as a list of objects of `C`. -/
abbrev semCtx (Γ : List (SType G)) : List C := Γ.map (semType semG)

/-- Translation of a De Bruijn variable `Var Γ A` to a categorical context variable
`CtxVar (semCtx semG Γ) (semType semG A)`. -/
@[expose]
def varToCtxVar :
    ∀ {Γ : List (SType G)} {A : SType G}, Var Γ A → CtxVar (semCtx semG Γ) (semType semG A)
  | _, _, .here => .here
  | _, _, .there x => .there (varToCtxVar x)

@[simp] theorem varToCtxVar_here {A : SType G} {Γ : List (SType G)} :
    varToCtxVar semG (Var.here (A := A) (Γ := Γ)) = .here := rfl

@[simp] theorem varToCtxVar_there {A B : SType G} {Γ : List (SType G)} (x : Var Γ A) :
    varToCtxVar semG (Var.there (B := B) x) = .there (varToCtxVar semG x) := rfl

@[simp] theorem varToCtxVar_index {Γ : List (SType G)} {A : SType G} (x : Var Γ A) :
    (varToCtxVar semG x).index = x.toNat := by
  induction x with | here => simp | there _ ih => simp [ih]

/-- Interpretation $\llbracket \Gamma \vdash M : B \rrbracket : !(\mathrm{ctxObj}\,\Gamma) \to B$
of a simply typed $\lambda$-term in `CoKl C` (Section 2.2). -/
def evalSTerm :
    ∀ {Γ : List (SType G)} {B : SType G},
      STerm Γ B → ((bang (C := C)).obj (ctxObj (semCtx semG Γ)) ⟶ semType semG B)
  | _, _, .var x => ctxProj (varToCtxVar semG x)
  | _, _, .lam M => ctxLam (evalSTerm M)
  | _, _, .app P Q => evalApp (evalSTerm P) (evalSTerm Q)

@[simp] theorem evalSTerm_var {Γ : List (SType G)} {A : SType G} (x : Var Γ A) :
    evalSTerm semG (.var x) = ctxProj (varToCtxVar semG x) := by rw [evalSTerm]

@[simp] theorem evalSTerm_lam {Γ : List (SType G)} {E F : SType G} (M : STerm (E :: Γ) F) :
    evalSTerm semG (.lam M) = ctxLam (evalSTerm semG M) := by rw [evalSTerm]

@[simp] theorem evalSTerm_app {Γ : List (SType G)} {E F : SType G}
    (P : STerm Γ (.arr E F)) (Q : STerm Γ E) :
    evalSTerm semG (.app P Q) = evalApp (evalSTerm semG P) (evalSTerm semG Q) := by rw [evalSTerm]

/-- CoKleisli arrow `!A ⟶ B` interpreting a single-variable term `x : A ⊢ M : B`
(Remark 2.8, `rmk:dial_rev`). -/
def evalSingle {A B : SType G} (M : STerm [A] B) :
    (bang (C := C)).obj (semType semG A) ⟶ semType semG B :=
  uncurryElem (evalSTerm semG (.lam M))

theorem evalSingle_def {A B : SType G} (M : STerm [A] B) :
    evalSingle semG M = uncurryElem (evalSTerm semG (.lam M)) := by unfold evalSingle; rfl

/-- For a single-variable term `M : STerm [A] B`, `evalSingle semG M` coincides with fixing the
(empty) remaining context variables of `evalSTerm semG M` at any point `a`. -/
theorem evalSingle_eq_fixOthers {A B : SType G} (M : STerm [A] B)
    (a : (bang (C := C)).obj (0 : C) ⟶ semType semG A) :
    evalSingle semG M = fixOthers (evalSTerm semG M) (.cons a .nil) .here := by
  rw [evalSingle_def, evalSTerm_lam, ← evalAt_nil (ctxLam (evalSTerm semG M)),
    uncurryElem_evalAt_ctxLam]

/-- Semantic interpretation of `iterArr As B` agrees with `iterIHom (semCtx semG As)`. -/
theorem semType_iterArr (As : List (SType G)) (B : SType G) :
    semType semG (iterArr As B) = iterIHom (semCtx semG As) (semType semG B) := by
  induction As with
  | nil => rfl
  | cons A As ih => exact congrArg ((ihom ((bang (C := C)).obj (semType semG A))).obj) ih

/-- Append an element at the end of a context tuple `ElemTuple (semCtx semG As)`. -/
@[expose]
def elemTupleSnoc {E : SType G} :
    {As : List (SType G)} → ElemTuple (semCtx semG As) →
      ((bang (C := C)).obj (0 : C) ⟶ semType semG E) → ElemTuple (semCtx semG (As ++ [E]))
  | [], .nil, e => .cons e .nil
  | _ :: _, .cons a as, e => .cons a (elemTupleSnoc as e)

/-- Linear evaluation chain `semType semG (iterArr As B) ⟶ semType semG B` typed directly on
simple types `SType G`. -/
@[expose]
def evalVecLinST :
    {As : List (SType G)} → {B : SType G} → ElemTuple (semCtx semG As) →
      (semType semG (iterArr As B) ⟶ semType semG B)
  | [], _, .nil => 𝟙 _
  | _ :: _, _, .cons a as => restr (𝟙 _) (bangPt a) ≫ evalVecLinST as

/-- Iterated coKleisli evaluation `evalVecST semG as : !(semType semG (iterArr As B)) ⟶
semType semG B` matching `evalVec` in Figure `fig:rules`. -/
def evalVecST {As : List (SType G)} {B : SType G} (as : ElemTuple (semCtx semG As)) :
    (bang (C := C)).obj (semType semG (iterArr As B)) ⟶ semType semG B :=
  d (semType semG (iterArr As B)) ≫ evalVecLinST semG as

theorem evalVecST_def {As : List (SType G)} {B : SType G} (as : ElemTuple (semCtx semG As)) :
    evalVecST semG (B := B) as = d (semType semG (iterArr As B)) ≫ evalVecLinST semG as := by
  unfold evalVecST; rfl

/-- `evalVecST` coincides with `evalVec` from `DiffLinearLenses` up to `semType_iterArr`. -/
theorem evalVecST_eq_evalVec {As : List (SType G)} {B : SType G}
    (as : ElemTuple (semCtx semG As)) :
    evalVecST semG (B := B) as =
      eqToHom (congrArg (bang (C := C)).obj (semType_iterArr semG As B)) ≫
        evalVec (B := semType semG B) as := by
  rw [evalVecST_def, evalVec_def, ← Category.assoc, ← d_eqToHom (semType_iterArr semG As B),
    Category.assoc]
  congr 1; induction As with
  | nil => cases as with | nil => simp [evalVecLinST]
  | cons A As ih => cases as with
    | cons a as => simp only [evalVecLinST, evalVecLin_cons]; rw [ih as, ← Category.assoc,
        restr_id_eqToHom (bangPt a) (semType_iterArr semG As B), Category.assoc]

private theorem evalVecLinST_singleton {E F : SType G}
    (e : (bang (C := C)).obj (0 : C) ⟶ semType semG E) :
    evalVecLinST semG (As := [E]) (B := F) (.cons e .nil) =
      restr (𝟙 (semType semG (.arr E F))) (bangPt e) := Category.comp_id _

theorem evalVecST_singleton {E F : SType G} (e : (bang (C := C)).obj (0 : C) ⟶ semType semG E) :
    evalVecST semG (As := [E]) (B := F) (.cons e .nil) =
      coKlRestr (d (semType semG (.arr E F))) e := by
  rw [evalVecST_def, evalVecLinST_singleton, ← comp_restr, Category.comp_id, coKlRestr_def]

@[simp] theorem pushforwardAt_evalVecST {As : List (SType G)} {B : SType G}
    (as : ElemTuple (semCtx semG As))
    (a : (bang (C := C)).obj (0 : C) ⟶ semType semG (iterArr As B)) :
    pushforwardAt (evalVecST semG (B := B) as) a = evalVecLinST semG as := by
  rw [evalVecST_def, pushforwardAt_comp_linear, pushforwardAt_d, Category.id_comp]

private theorem restr_evalVecLinST {As : List (SType G)} {E F : SType G}
    (as : ElemTuple (semCtx semG As)) (e : (bang (C := C)).obj (0 : C) ⟶ semType semG E) :
    restr (evalVecLinST semG (B := .arr E F) as) (bangPt e) =
      eqToHom (congrArg (semType semG) (iterArr_append As [E] F).symm) ≫
        evalVecLinST semG (B := F) (elemTupleSnoc semG as e) := by
  induction As with
  | nil => cases as with | nil =>
      change restr (𝟙 (semType semG (.arr E F))) (bangPt e) =
        eqToHom rfl ≫ evalVecLinST semG (As := [E]) (B := F) (.cons e .nil)
      rw [eqToHom_refl, Category.id_comp, evalVecLinST_singleton]
  | cons A As ih => cases as with | cons a as =>
      simp only [elemTupleSnoc, evalVecLinST]
      rw [comp_restr, ih as, ← Category.assoc,
        restr_id_eqToHom (bangPt a) (congrArg (semType semG) (iterArr_append As [E] F).symm),
        Category.assoc]

theorem coKlRestr_evalVecST {As : List (SType G)} {E F : SType G}
    (as : ElemTuple (semCtx semG As)) (e : (bang (C := C)).obj (0 : C) ⟶ semType semG E) :
    coKlRestr (evalVecST semG (B := .arr E F) as) e =
      eqToHom (congrArg (fun X => (bang (C := C)).obj (semType semG X))
        (iterArr_append As [E] F).symm) ≫
        evalVecST semG (B := F) (elemTupleSnoc semG as e) := by
  rw [coKlRestr_def, evalVecST_def, evalVecST_def, comp_restr, restr_evalVecLinST,
    ← Category.assoc, d_eqToHom (congrArg (semType semG) (iterArr_append As [E] F).symm),
    Category.assoc]

end STLCInterpretation

/-! ### 2. Definition 2.3 (`def:log_rels`, Figure `fig:log_rel`) -/

section LogicalRelationsDef

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C]

/-- Heterogeneous list of witness `PTerm`s `Mᵢ : WType Aᵢ` in ambient context `Δ₀`, used to state
rule `(eval)` in Figure `fig:rules`. -/
inductive WTermTuple {G : Type w₁} {G_P : Type w₂} (αW αC : G → G_P) (Δ₀ : List (PType G_P)) :
    List (SType G) → Type (max w₁ w₂) where
  | nil : WTermTuple αW αC Δ₀ []
  | cons {A : SType G} {As : List (SType G)}
      (M : PTerm Δ₀ (WType αW αC A)) (Ms : WTermTuple αW αC Δ₀ As) :
      WTermTuple αW αC Δ₀ (A :: As)

/-- Append a witness term at the end of a `WTermTuple`. -/
@[expose]
def WTermTuple.snoc {G : Type w₁} {G_P : Type w₂} {αW αC : G → G_P} {Δ₀ : List (PType G_P)}
    {E : SType G} : {As : List (SType G)} →
    WTermTuple αW αC Δ₀ As → PTerm Δ₀ (WType αW αC E) → WTermTuple αW αC Δ₀ (As ++ [E])
  | [], .nil, H => .cons H .nil
  | _ :: _, .cons M Ms, H => .cons M (Ms.snoc H)

/-- Nested right-associated tuple `⟨M₁, ..., Mₙ, π⟩` of type `C([A₁ → ... → [Aₙ → B]])` in
context `C(B) :: Δ₀`. -/
@[expose]
def WTermTuple.packPair {G : Type w₁} {G_P : Type w₂} {αW αC : G → G_P} {Δ₀ : List (PType G_P)}
    {B : SType G} : {As : List (SType G)} →
    WTermTuple αW αC Δ₀ As → PTerm (CType αW αC B :: Δ₀) (CType αW αC B) →
    PTerm (CType αW αC B :: Δ₀) (CType αW αC (iterArr As B))
  | [], .nil, π => π
  | _ :: _, .cons M Ms, π => .pair M.wk (Ms.packPair π)

/-- The syntactic term `λ π. [⟨M₁, ..., Mₙ, π⟩]` appearing in rule `(eval)` of Figure
`fig:rules`. -/
def WTermTuple.evalTerm {G : Type w₁} {G_P : Type w₂} {αW αC : G → G_P} {Δ₀ : List (PType G_P)}
    {As : List (SType G)} {B : SType G} (Ms : WTermTuple αW αC Δ₀ As) :
    PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC (iterArr As B)))) :=
  .lam (.ret (Ms.packPair (.var .here)))

theorem WTermTuple.evalTerm_def {G : Type w₁} {G_P : Type w₂} {αW αC : G → G_P}
    {Δ₀ : List (PType G_P)} {As : List (SType G)} {B : SType G} (Ms : WTermTuple αW αC Δ₀ As) :
    Ms.evalTerm (B := B) = .lam (.ret (Ms.packPair (.var .here))) := by
  unfold WTermTuple.evalTerm; rfl

variable {G : Type w₁} {G_P : Type w₂} (semG : G → C) (αW αC : G → G_P)
  {Δ₀ : List (PType G_P)}

/-- Type of ground witness relations `simBase` from Definition 2.3 (`def:log_rels`). -/
abbrev SimBase (Δ₀ : List (PType G_P)) :=
  ∀ α : G, PTerm Δ₀ (WType αW αC (.base α)) → ((bang (C := C)).obj (0 : C) ⟶ semG α) → Prop

/-- Type of ground counter relations `bowtieBase` from Definition 2.3 (`def:log_rels`). -/
abbrev BowtieBase (Δ₀ : List (PType G_P)) :=
  ∀ (α : G) (A : SType G),
    PTerm Δ₀ (.arr (CType αW αC (.base α)) (.mon (CType αW αC A))) →
    ((bang (C := C)).obj (semType semG A) ⟶ semG α) →
    ((dual (C := C)).obj (.op (semG α)) ⟶ (dual (C := C)).obj (.op (semType semG A))) → Prop

mutual
/-- **Definition 2.3** (`def:log_rels`, Figure `fig:log_rel`): witness logical relation
$M \sim_B f$ lifting ground relations `simBase` and `bowtieBase` by mutual induction on `B`. -/
def simRel (simBase : SimBase semG αW αC Δ₀) (bowtieBase : BowtieBase semG αW αC Δ₀) :
    ∀ B : SType G, PTerm Δ₀ (WType αW αC B) →
      ((bang (C := C)).obj (0 : C) ⟶ semType semG B) → Prop
  | .base α, M, f => simBase α M f
  | .arr E F, M, f =>
      ∀ (H : PTerm Δ₀ (WType αW αC E)) (e : (bang (C := C)).obj (0 : C) ⟶ semType semG E),
        simRel simBase bowtieBase E H e →
          simRel simBase bowtieBase F (.app (.fst M) H) (coKlRestr f e) ∧
          bowtieRel simBase bowtieBase F E
            (.lam (.app (.snd M.wk) (.pair H.wk (.var .here))))
            (uncurryElem f)
            (dualMap (pushforwardAt (uncurryElem f) e))

/-- **Definition 2.3** (`def:log_rels`, Figure `fig:log_rel`): counter logical relation
$M \bowtie_B^A (f, g)$ lifting ground relations `simBase` and `bowtieBase` by mutual induction
on `B`. -/
def bowtieRel (simBase : SimBase semG αW αC Δ₀) (bowtieBase : BowtieBase semG αW αC Δ₀) :
    ∀ (B A : SType G),
      PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A))) →
      ((bang (C := C)).obj (semType semG A) ⟶ semType semG B) →
      ((dual (C := C)).obj (.op (semType semG B)) ⟶
        (dual (C := C)).obj (.op (semType semG A))) → Prop
  | .base α, A, M, f, g => bowtieBase α A M f g
  | .arr E F, A, M, f, g =>
      ∀ (H : PTerm Δ₀ (WType αW αC E)) (e : (bang (C := C)).obj (0 : C) ⟶ semType semG E),
        simRel simBase bowtieBase E H e →
          bowtieRel simBase bowtieBase F A
            (.lam (.app M.wk (.pair H.wk (.var .here))))
            (coKlRestr f e)
            (dualMap (restr (dualHom g) (bangPt e)))
end

section SimBowtieAPI

variable {simBase : SimBase semG αW αC Δ₀} {bowtieBase : BowtieBase semG αW αC Δ₀}

@[simp] theorem simRel_base (α : G) (M : PTerm Δ₀ (WType αW αC (.base α)))
    (f : (bang (C := C)).obj (0 : C) ⟶ semG α) :
    simRel semG αW αC simBase bowtieBase (.base α) M f ↔ simBase α M f := by rw [simRel]

@[simp] theorem simRel_arr (E F : SType G) (M : PTerm Δ₀ (WType αW αC (.arr E F)))
    (f : (bang (C := C)).obj (0 : C) ⟶ semType semG (.arr E F)) :
    simRel semG αW αC simBase bowtieBase (.arr E F) M f ↔
      ∀ (H : PTerm Δ₀ (WType αW αC E)) (e : (bang (C := C)).obj (0 : C) ⟶ semType semG E),
        simRel semG αW αC simBase bowtieBase E H e →
          simRel semG αW αC simBase bowtieBase F (.app (.fst M) H) (coKlRestr f e) ∧
          bowtieRel semG αW αC simBase bowtieBase F E
            (.lam (.app (.snd M.wk) (.pair H.wk (.var .here))))
            (uncurryElem f)
            (dualMap (pushforwardAt (uncurryElem f) e)) := by rw [simRel]

@[simp] theorem bowtieRel_base (α : G) (A : SType G)
    (M : PTerm Δ₀ (.arr (CType αW αC (.base α)) (.mon (CType αW αC A))))
    (f : (bang (C := C)).obj (semType semG A) ⟶ semG α)
    (g : (dual (C := C)).obj (.op (semG α)) ⟶ (dual (C := C)).obj (.op (semType semG A))) :
    bowtieRel semG αW αC simBase bowtieBase (.base α) A M f g ↔ bowtieBase α A M f g := by
  rw [bowtieRel]

@[simp] theorem bowtieRel_arr (E F A : SType G)
    (M : PTerm Δ₀ (.arr (CType αW αC (.arr E F)) (.mon (CType αW αC A))))
    (f : (bang (C := C)).obj (semType semG A) ⟶ semType semG (.arr E F))
    (g : (dual (C := C)).obj (.op (semType semG (.arr E F))) ⟶
      (dual (C := C)).obj (.op (semType semG A))) :
    bowtieRel semG αW αC simBase bowtieBase (.arr E F) A M f g ↔
      ∀ (H : PTerm Δ₀ (WType αW αC E)) (e : (bang (C := C)).obj (0 : C) ⟶ semType semG E),
        simRel semG αW αC simBase bowtieBase E H e →
          bowtieRel semG αW αC simBase bowtieBase F A
            (.lam (.app M.wk (.pair H.wk (.var .here))))
            (coKlRestr f e)
            (dualMap (restr (dualHom g) (bangPt e))) := by rw [bowtieRel]

/-- Pointwise relation between a tuple of witness terms `Ms : WTermTuple αW αC Δ₀ As` and a
categorical tuple `as : ElemTuple (semCtx semG As)`. -/
def simWTermTuple (simBase : SimBase semG αW αC Δ₀) (bowtieBase : BowtieBase semG αW αC Δ₀) :
    {As : List (SType G)} → WTermTuple αW αC Δ₀ As → ElemTuple (semCtx semG As) → Prop
  | [], .nil, .nil => True
  | A :: _, .cons M Ms, .cons a as =>
      simRel semG αW αC simBase bowtieBase A M a ∧ simWTermTuple simBase bowtieBase Ms as

@[simp] theorem simWTermTuple_nil :
    simWTermTuple semG αW αC simBase bowtieBase (As := []) .nil .nil ↔ True := by rw [simWTermTuple]

@[simp] theorem simWTermTuple_cons {A : SType G} {As : List (SType G)}
    (M : PTerm Δ₀ (WType αW αC A)) (Ms : WTermTuple αW αC Δ₀ As)
    (a : (bang (C := C)).obj (0 : C) ⟶ semType semG A) (as : ElemTuple (semCtx semG As)) :
    simWTermTuple semG αW αC simBase bowtieBase (As := A :: As) (.cons M Ms) (.cons a as) ↔
      simRel semG αW αC simBase bowtieBase A M a ∧
      simWTermTuple semG αW αC simBase bowtieBase Ms as := by rw [simWTermTuple]

theorem simWTermTuple_snoc {As : List (SType G)} {E : SType G}
    {Ms : WTermTuple αW αC Δ₀ As} {as : ElemTuple (semCtx semG As)}
    {H : PTerm Δ₀ (WType αW αC E)} {e : (bang (C := C)).obj (0 : C) ⟶ semType semG E}
    (hMs : simWTermTuple semG αW αC simBase bowtieBase Ms as)
    (hHe : simRel semG αW αC simBase bowtieBase E H e) :
    simWTermTuple semG αW αC simBase bowtieBase (Ms.snoc H) (elemTupleSnoc semG as e) := by
  induction As with
  | nil =>
    cases Ms with
    | nil => cases as with | nil => exact (simWTermTuple_cons ..).mpr ⟨hHe, trivial⟩
  | cons A As ih =>
    cases Ms with
    | cons M Ms =>
      cases as with
      | cons a as =>
        rcases (simWTermTuple_cons semG αW αC M Ms a as).mp hMs with ⟨h1, h2⟩
        exact (simWTermTuple_cons semG αW αC M (Ms.snoc H) a (elemTupleSnoc semG as e)).mpr
          ⟨h1, ih h2⟩

/-- Pointwise relation between a context substitution `σ` of witness terms and a categorical
context tuple `as : ElemTuple (semCtx semG Γ)`. -/
def simTuple (simBase : SimBase semG αW αC Δ₀) (bowtieBase : BowtieBase semG αW αC Δ₀)
    {Γ : List (SType G)} (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A))
    (as : ElemTuple (semCtx semG Γ)) : Prop :=
  ∀ {A : SType G} (x : Var Γ A),
    simRel semG αW αC simBase bowtieBase A (σ x) (as.get (varToCtxVar semG x))

theorem simTuple_def {Γ : List (SType G)}
    (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A))
    (as : ElemTuple (semCtx semG Γ)) :
    simTuple semG αW αC simBase bowtieBase σ as ↔
      ∀ {A : SType G} (x : Var Γ A),
        simRel semG αW αC simBase bowtieBase A (σ x) (as.get (varToCtxVar semG x)) := by
  unfold simTuple; rfl

/-- Transport a witness-term assignment `σ : ∀ {A}, Var Γ A → PTerm Δ₀ (WType αW αC A)` to a
`PSubst (Γ.map (WType αW αC)) Δ₀`. -/
def toWSubst {Γ : List (SType G)} (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A)) :
    PSubst (Γ.map (WType αW αC)) Δ₀ :=
  liftMapVar (f := WType αW αC) (P := PTerm Δ₀) σ

@[simp] theorem toWSubst_map {Γ : List (SType G)}
    (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A)) {A : SType G} (x : Var Γ A) :
    toWSubst αW αC σ (x.map (WType αW αC)) = σ x := by
  unfold toWSubst; exact liftMapVar_map σ x

/-- Extend a witness-term assignment `σ` on `Γ` with a head term `H` of type `WType E`. -/
def consWSubst {Γ : List (SType G)} {E : SType G} (H : PTerm Δ₀ (WType αW αC E))
    (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A)) :
    ∀ {A : SType G}, Var (E :: Γ) A → PTerm Δ₀ (WType αW αC A)
  | _, .here => H
  | _, .there x => σ x

theorem simTuple_cons {Γ : List (SType G)} {E : SType G}
    {σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A)} {as : ElemTuple (semCtx semG Γ)}
    {H : PTerm Δ₀ (WType αW αC E)} {e : (bang (C := C)).obj (0 : C) ⟶ semType semG E}
    (hHe : simRel semG αW αC simBase bowtieBase E H e)
    (hσ : simTuple semG αW αC simBase bowtieBase σ as) :
    simTuple semG αW αC simBase bowtieBase (consWSubst αW αC H σ) (.cons e as) := by
  intro A x
  cases x with
  | here => rw [varToCtxVar_here, ElemTuple.get_here]; exact hHe
  | there x => rw [varToCtxVar_there, ElemTuple.get_there]; exact hσ x

theorem subst_liftPSubst_subst0_toWSubst {Γ : List (SType G)} {E : SType G} {R : PType G_P}
    (K : PTerm (WType αW αC E :: Γ.map (WType αW αC)) R)
    (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A))
    (H : PTerm Δ₀ (WType αW αC E)) :
    (K.subst (liftPSubst (toWSubst αW αC σ))).subst0 H =
      K.subst (toWSubst αW αC (consWSubst αW αC H σ)) := by
  rw [PTerm.subst0_def, PTerm.subst_comp]
  apply PTerm.subst_ext
  intro B v
  cases v with
  | here => rfl
  | there v =>
    change (toWSubst αW αC σ v).wk.subst0 H = toWSubst αW αC (consWSubst αW αC H σ) (.there v)
    rw [PTerm.wk_subst0]; rfl

end SimBowtieAPI

end LogicalRelationsDef

/-! ### 3. Equational `PTerm` Helpers and Lemma 2.4 (`lm:lift`, Figure `fig:rules`) -/

section PEqvHelpers

variable {G : Type w₁} {G_P : Type w₂} {αW αC : G → G_P} {Δ₀ : List (PType G_P)}

private theorem peqv_app_lam_wk_var_here {A R : PType G_P} (T : PTerm (A :: Δ₀) R) :
    PEqv (.app ((PTerm.lam T).wk (B := A)) (.var .here)) T := by
  refine .trans (.app_lam _ _) ?_
  have h : (T.ren (liftRen (Var.there (B := A)))).subst0 (.var .here) = T := by
    rw [PTerm.subst0_def, PTerm.subst_ren]
    exact (PTerm.subst_ext (fun x => by cases x <;> rfl) T).trans (PTerm.subst_id T)
  rw [h]; exact .refl T

private theorem peqv_app_wk_pair_zero {E F R : PType G_P} (H : PTerm Δ₀ E) :
    PEqv (.lam (.app ((PTerm.lam (.zero : PTerm ((.prod E F) :: Δ₀) (.mon R))).wk (B := F))
      (.pair H.wk (.var .here))))
      (.lam (.zero : PTerm (F :: Δ₀) (.mon R))) :=
  .lam_cong (.app_lam _ _)

private theorem peqv_app_wk_pair_add {E F R : PType G_P}
    (M₁ M₂ : PTerm Δ₀ (.arr (.prod E F) (.mon R))) (H : PTerm Δ₀ E) :
    PEqv
      (.lam (.add
        (.app (PTerm.lam (.app M₁.wk (.pair H.wk (.var .here)))).wk (.var .here))
        (.app (PTerm.lam (.app M₂.wk (.pair H.wk (.var .here)))).wk (.var .here))))
      (.lam (.app
        (PTerm.lam (.add (.app M₁.wk (.var .here)) (.app M₂.wk (.var .here)))).wk
        (.pair H.wk (.var .here)))) := by
  refine .lam_cong (.trans (.add_cong (peqv_app_lam_wk_var_here _) (peqv_app_lam_wk_var_here _))
    (.symm (.trans (.app_lam _ _) ?_)))
  have hsub : ((PTerm.add (.app M₁.wk (.var .here)) (.app M₂.wk (.var .here))).ren
      (liftRen (Var.there (B := F)))).subst0 (.pair H.wk (.var .here)) =
      .add (.app M₁.wk (.pair H.wk (.var .here))) (.app M₂.wk (.pair H.wk (.var .here))) := by
    change PTerm.add (.app ((M₁.wk.ren (liftRen .there)).subst0 _) _)
      (.app ((M₂.wk.ren (liftRen .there)).subst0 _) _) = _
    rw [PTerm.wk_ren, PTerm.wk_subst0, PTerm.wk_ren, PTerm.wk_subst0]; rfl
  exact hsub ▸ .refl _

private theorem peqv_lam_bind_app_pair {E F D R : PType G_P}
    (T : PTerm Δ₀ (.arr (.prod E F) (.mon D))) (K : PTerm Δ₀ (.arr D (.mon R)))
    (H : PTerm Δ₀ E) :
    PEqv
      (.lam (.app (PTerm.lam (.bind (.app T.wk (.var .here)) K.wk)).wk (.pair H.wk (.var .here))))
      (.lam (.bind (.app T.wk (.pair H.wk (.var .here))) K.wk)) := by
  refine .lam_cong (.trans (.app_lam _ _) ?_)
  have hsub : ((PTerm.bind (.app T.wk (.var .here)) K.wk).ren
      (liftRen (Var.there (B := F)))).subst0 (.pair H.wk (.var .here)) =
      .bind (.app T.wk (.pair H.wk (.var .here))) K.wk := by
    change PTerm.bind (.app ((T.wk.ren (liftRen .there)).subst0 _) _)
      ((K.wk.ren (liftRen .there)).subst0 _) = _
    rw [PTerm.wk_ren, PTerm.wk_subst0, PTerm.wk_ren, PTerm.wk_subst0]; rfl
  exact hsub ▸ .refl _

private theorem peqv_app_wk_pair_bind {E F D R : PType G_P}
    (M : PTerm Δ₀ (.arr (.prod E F) (.mon D))) (K : PTerm Δ₀ (.arr D (.mon R)))
    (H : PTerm Δ₀ E) :
    PEqv
      (.lam (.bind (.app (PTerm.lam (.app M.wk (.pair H.wk (.var .here)))).wk (.var .here)) K.wk))
      (.lam (.app (PTerm.lam (.bind (.app M.wk (.var .here)) K.wk)).wk
        (.pair H.wk (.var .here)))) :=
  .trans (.lam_cong (.bind_cong (peqv_app_lam_wk_var_here _) (.refl _)))
    (.symm (peqv_lam_bind_app_pair M K H))

private theorem eq_rec_pair_arr {A A₁ A₂ : SType G} {Γ : List (PType G_P)}
    (h : A₁ = A₂) (X : PTerm Γ (WType αW αC A)) (Y : PTerm Γ (CType αW αC A₁)) :
    (PTerm.pair X (h ▸ Y) : PTerm Γ (CType αW αC (.arr A A₂))) =
      @Eq.ndrec (SType G) (.arr A A₁) (fun T => PTerm Γ (CType αW αC T))
        (PTerm.pair X Y) (.arr A A₂) (congrArg (SType.arr A) h) := by
  subst h; rfl

private theorem eq_rec_lam_ret {A₁ A₂ B : SType G} (h : A₁ = A₂)
    (P : PTerm (CType αW αC B :: Δ₀) (CType αW αC A₁)) :
    (h ▸ (PTerm.lam (.ret P) : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A₁))))) =
      .lam (.ret (h ▸ P)) := by
  subst h; rfl

private theorem packPair_subst0_snoc {As : List (SType G)} {E F : SType G}
    (Ms : WTermTuple αW αC Δ₀ As) (H : PTerm Δ₀ (WType αW αC E)) :
    ((Ms.packPair (B := .arr E F) (.var .here)).ren
        (liftRen (Var.there (B := CType αW αC F)))).subst0
        (.pair (H.wk (B := CType αW αC F)) (.var .here)) =
      iterArr_append As [E] F ▸ (Ms.snoc H).packPair (B := F) (.var .here) := by
  induction As with
  | nil => cases Ms with | nil => rfl
  | cons A As ih =>
    cases Ms with
    | cons M Ms =>
      have hM : (M.wk.ren (liftRen (Var.there (B := CType αW αC F)))).subst0
          (.pair (H.wk (B := CType αW αC F)) (.var .here)) = M.wk := by
        rw [PTerm.wk_ren, PTerm.wk_subst0]; rfl
      change PTerm.pair ((M.wk.ren (liftRen (Var.there (B := CType αW αC F)))).subst0
          (.pair (H.wk (B := CType αW αC F)) (.var .here)))
        (((Ms.packPair (B := .arr E F) (.var .here)).ren
            (liftRen (Var.there (B := CType αW αC F)))).subst0
          (.pair (H.wk (B := CType αW αC F)) (.var .here))) = _
      rw [hM, ih Ms]; exact eq_rec_pair_arr (iterArr_append As [E] F) M.wk _

private theorem peqv_app_wk_pair_evalTerm {As : List (SType G)} {E F : SType G}
    (Ms : WTermTuple αW αC Δ₀ As) (H : PTerm Δ₀ (WType αW αC E)) :
    PEqv (iterArr_append As [E] F ▸ (Ms.snoc H).evalTerm (B := F))
      (.lam (.app ((Ms.evalTerm (B := .arr E F)).wk (B := CType αW αC F))
        (.pair (H.wk (B := CType αW αC F)) (.var .here)))) := by
  rw [WTermTuple.evalTerm_def, eq_rec_lam_ret (iterArr_append As [E] F), WTermTuple.evalTerm_def]
  refine .lam_cong (.symm (.trans (.app_lam _ _) ?_))
  change PEqv (.ret (((Ms.packPair (B := .arr E F) (.var .here)).ren
    (liftRen (Var.there (B := CType αW αC F)))).subst0
      (.pair (H.wk (B := CType αW αC F)) (.var .here)))) _
  rw [packPair_subst0_snoc]; exact .refl _

private theorem peqv_uncurryLam_wk_app_pair {E F R : PType G_P}
    (K : PTerm (E :: Δ₀) (.arr F R)) (H : PTerm Δ₀ E) :
    PEqv (.app ((PTerm.uncurryLam K).wk (B := F)) (.pair H.wk (.var .here)))
      (.app (K.subst0 H).wk (.var .here)) := by
  rw [PTerm.uncurryLam_wk]; refine .trans (.app_lam _ _) ?_
  have h1 : (PTerm.app (.app (PTerm.lam (K.ren (liftRen (Var.there (B := F))))).wk
      (.fst (.var .here))) (.snd (.var .here))).subst0 (.pair H.wk (.var .here)) =
      .app (.app (.lam (K.ren (liftRen (Var.there (B := F))))) (.fst (.pair H.wk (.var .here))))
        (.snd (.pair H.wk (.var .here))) :=
    congrArg (fun t => PTerm.app (.app t (.fst (.pair H.wk (.var .here))))
      (.snd (.pair H.wk (.var .here)))) (PTerm.wk_subst0 _ _)
  rw [h1]
  refine .trans (.app_cong (.app_cong (.refl _) (.fst_pair _ _)) (.snd_pair _ _))
    (.trans (.app_cong (.app_lam _ _) (.refl _)) ?_)
  rw [PTerm.wk_def, PTerm.wk_def, ← PTerm.subst0_ren (Var.there (B := F)) K H]; exact .refl _

private theorem peqv_uncurryLam_subst_wk_app_pair {Γ : List (PType G_P)} {E F R : PType G_P}
    (σ : PSubst Γ Δ₀) (K : PTerm (E :: Γ) (.arr F R)) (H : PTerm Δ₀ E) :
    PEqv (.app (((PTerm.uncurryLam K).subst σ).wk (B := F)) (.pair H.wk (.var .here)))
      (.app ((K.subst (liftPSubst σ)).subst0 H).wk (.var .here)) := by
  rw [PTerm.uncurryLam_subst]; exact peqv_uncurryLam_wk_app_pair (K.subst (liftPSubst σ)) H

end PEqvHelpers

section GroundRulesAndLift

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C]

variable {G : Type w₁} {G_P : Type w₂} (semG : G → C) (αW αC : G → G_P)
  {Δ₀ : List (PType G_P)}

/-- **Figure `fig:rules` (hypotheses of Lemma 2.4 `lm:lift`)**: the six ground-type closure rules
for `simBase` and `bowtieBase` (compatibility with `PEqv`, `(0)`, `(+)`, `(\bind)`, `(d)`, and
`(eval)` for `n ≥ 1`). -/
structure GroundRules (simBase : SimBase semG αW αC Δ₀)
    (bowtieBase : BowtieBase semG αW αC Δ₀) : Prop where
  /-- Compatibility of `simBase` with `PEqv`. -/
  sim_eqv : ∀ (α : G) {M N : PTerm Δ₀ (WType αW αC (.base α))}
      {f : (bang (C := C)).obj (0 : C) ⟶ semG α},
      PEqv M N → simBase α M f → simBase α N f
  /-- Compatibility of `bowtieBase` with `PEqv`. -/
  bowtie_eqv : ∀ (α : G) (A : SType G)
      {M N : PTerm Δ₀ (.arr (CType αW αC (.base α)) (.mon (CType αW αC A)))}
      {f : (bang (C := C)).obj (semType semG A) ⟶ semG α}
      {g : (dual (C := C)).obj (.op (semG α)) ⟶ (dual (C := C)).obj (.op (semType semG A))},
      PEqv M N → bowtieBase α A M f g → bowtieBase α A N f g
  /-- Rule `(0)` at ground types. -/
  bowtie_zero : ∀ (α : G) (A : SType G)
      (f : (bang (C := C)).obj (semType semG A) ⟶ semG α),
      bowtieBase α A (.lam .zero) f 0
  /-- Rule `(+)` at ground types. -/
  bowtie_add : ∀ (α : G) (A : SType G)
      {M₁ M₂ : PTerm Δ₀ (.arr (CType αW αC (.base α)) (.mon (CType αW αC A)))}
      {f : (bang (C := C)).obj (semType semG A) ⟶ semG α}
      {g₁ g₂ : (dual (C := C)).obj (.op (semG α)) ⟶ (dual (C := C)).obj (.op (semType semG A))},
      bowtieBase α A M₁ f g₁ → bowtieBase α A M₂ f g₂ →
      bowtieBase α A (.lam (.add (.app M₁.wk (.var .here)) (.app M₂.wk (.var .here)))) f (g₁ + g₂)
  /-- Rule `(\bind)` at ground types. -/
  bowtie_bind : ∀ (α : G) (D A : SType G)
      {K : PTerm Δ₀ (.arr (CType αW αC D) (.mon (CType αW αC A)))}
      {M : PTerm Δ₀ (.arr (CType αW αC (.base α)) (.mon (CType αW αC D)))}
      {h : (bang (C := C)).obj (semType semG A) ⟶ semType semG D}
      {g : (dual (C := C)).obj (.op (semType semG D)) ⟶ (dual (C := C)).obj (.op (semType semG A))}
      {f : (bang (C := C)).obj (semType semG D) ⟶ semG α}
      {s : (dual (C := C)).obj (.op (semG α)) ⟶ (dual (C := C)).obj (.op (semType semG D))},
      bowtieRel semG αW αC simBase bowtieBase D A K h g →
      bowtieBase α D M f s →
      bowtieBase α A (.lam (.bind (.app M.wk (.var .here)) K.wk)) (prom h ≫ f) (s ≫ g)
  /-- Rule `(d)` at ground types. -/
  bowtie_d : ∀ (α : G),
      bowtieBase α (.base α) (.lam (.ret (.var .here))) (d (semG α))
        (𝟙 ((dual (C := C)).obj (.op (semG α))))
  /-- Rule `(eval)` at ground types for `n ≥ 1`. -/
  bowtie_eval : ∀ (α : G) (A₁ : SType G) (As : List (SType G))
      (M₁ : PTerm Δ₀ (WType αW αC A₁)) (Ms : WTermTuple αW αC Δ₀ As)
      (a₁ : (bang (C := C)).obj (0 : C) ⟶ semType semG A₁)
      (as : ElemTuple (semCtx semG As)),
      simRel semG αW αC simBase bowtieBase A₁ M₁ a₁ →
      simWTermTuple semG αW αC simBase bowtieBase Ms as →
      bowtieBase α (iterArr (A₁ :: As) (.base α))
        ((WTermTuple.cons M₁ Ms).evalTerm (B := .base α))
        (evalVecST semG (As := A₁ :: As) (B := .base α) (.cons a₁ as))
        (dualMap (pushforwardAt (evalVecST semG (As := A₁ :: As) (B := .base α) (.cons a₁ as)) 0))

section LiftRules

variable {simBase : SimBase semG αW αC Δ₀} {bowtieBase : BowtieBase semG αW αC Δ₀}

private theorem simRel_and_bowtieRel_eqv
    (rules : GroundRules semG αW αC simBase bowtieBase) :
    ∀ B : SType G,
      (∀ {M N : PTerm Δ₀ (WType αW αC B)} {f},
        PEqv M N → simRel semG αW αC simBase bowtieBase B M f →
        simRel semG αW αC simBase bowtieBase B N f) ∧
      (∀ {A : SType G} {M N : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A)))} {f g},
        PEqv M N → bowtieRel semG αW αC simBase bowtieBase B A M f g →
        bowtieRel semG αW αC simBase bowtieBase B A N f g)
  | .base α =>
    ⟨fun hMN h => (simRel_base ..).mpr (rules.sim_eqv α hMN ((simRel_base ..).mp h)),
     fun hMN h => (bowtieRel_base ..).mpr (rules.bowtie_eqv α _ hMN ((bowtieRel_base ..).mp h))⟩
  | .arr E F => by
    have ihF := simRel_and_bowtieRel_eqv rules F
    constructor
    · intro M N f hMN hM
      rw [simRel_arr] at hM ⊢
      intro H e hHe
      rcases hM H e hHe with ⟨h1, h2⟩
      exact ⟨ihF.1 (.app_cong (.fst_cong hMN) (.refl H)) h1,
        ihF.2 (.lam_cong (.app_cong (.snd_cong hMN.wk) (.refl _))) h2⟩
    · intro A M N f g hMN hM
      rw [bowtieRel_arr] at hM ⊢
      intro H e hHe
      exact ihF.2 (.lam_cong (.app_cong hMN.wk (.refl _))) (hM H e hHe)

/-- **Lemma 2.4** (`lm:lift`): compatibility of `simRel` with `PEqv` at all simple types `B`. -/
theorem simRel_eqv (rules : GroundRules semG αW αC simBase bowtieBase) {B : SType G}
    {M N : PTerm Δ₀ (WType αW αC B)} {f : (bang (C := C)).obj (0 : C) ⟶ semType semG B}
    (hMN : PEqv M N) (hM : simRel semG αW αC simBase bowtieBase B M f) :
    simRel semG αW αC simBase bowtieBase B N f :=
  (simRel_and_bowtieRel_eqv semG αW αC rules B).1 hMN hM

/-- **Lemma 2.4** (`lm:lift`): compatibility of `bowtieRel` with `PEqv` at all simple types `B`. -/
theorem bowtieRel_eqv (rules : GroundRules semG αW αC simBase bowtieBase) {B A : SType G}
    {M N : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A)))}
    {f : (bang (C := C)).obj (semType semG A) ⟶ semType semG B}
    {g : (dual (C := C)).obj (.op (semType semG B)) ⟶ (dual (C := C)).obj (.op (semType semG A))}
    (hMN : PEqv M N) (hM : bowtieRel semG αW αC simBase bowtieBase B A M f g) :
    bowtieRel semG αW αC simBase bowtieBase B A N f g :=
  (simRel_and_bowtieRel_eqv semG αW αC rules B).2 hMN hM

private theorem simRel_congr (rules : GroundRules semG αW αC simBase bowtieBase) {B : SType G}
    {M N : PTerm Δ₀ (WType αW αC B)} {f₁ f₂ : (bang (C := C)).obj (0 : C) ⟶ semType semG B}
    (hMN : PEqv M N) (hf : f₁ = f₂) (hM : simRel semG αW αC simBase bowtieBase B M f₁) :
    simRel semG αW αC simBase bowtieBase B N f₂ := by
  subst hf; exact simRel_eqv semG αW αC rules hMN hM

private theorem bowtieRel_congr (rules : GroundRules semG αW αC simBase bowtieBase) {B A : SType G}
    {M N : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A)))}
    {f₁ f₂ : (bang (C := C)).obj (semType semG A) ⟶ semType semG B}
    {g₁ g₂ : (dual (C := C)).obj (.op (semType semG B)) ⟶
      (dual (C := C)).obj (.op (semType semG A))}
    (hMN : PEqv M N) (hf : f₁ = f₂) (hg : g₁ = g₂)
    (hM : bowtieRel semG αW αC simBase bowtieBase B A M f₁ g₁) :
    bowtieRel semG αW αC simBase bowtieBase B A N f₂ g₂ := by
  subst hf; subst hg; exact bowtieRel_eqv semG αW αC rules hMN hM

/-- **Lemma 2.4** (`lm:lift`, rule `(0)`): lifting of `(0)` to all simple types `B`. -/
theorem bowtieRel_zero (rules : GroundRules semG αW αC simBase bowtieBase)
    (B A : SType G) (f : (bang (C := C)).obj (semType semG A) ⟶ semType semG B) :
    bowtieRel semG αW αC simBase bowtieBase B A (.lam .zero) f 0 := by
  induction B with
  | base α => exact (bowtieRel_base ..).mpr (rules.bowtie_zero α A f)
  | arr E F _ ihF =>
    rw [bowtieRel_arr]; intro H e _
    exact bowtieRel_congr semG αW αC rules (.symm (peqv_app_wk_pair_zero H)) rfl
      (by rw [dualHom_zero, restr_zero, dualMap_zero]) (ihF (coKlRestr f e))

/-- **Lemma 2.4** (`lm:lift`, rule `(+)`): lifting of `(+)` to all simple types `B`. -/
theorem bowtieRel_add (rules : GroundRules semG αW αC simBase bowtieBase) {B A : SType G}
    {M₁ M₂ : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A)))}
    {f : (bang (C := C)).obj (semType semG A) ⟶ semType semG B}
    {g₁ g₂ : (dual (C := C)).obj (.op (semType semG B)) ⟶
      (dual (C := C)).obj (.op (semType semG A))}
    (h₁ : bowtieRel semG αW αC simBase bowtieBase B A M₁ f g₁)
    (h₂ : bowtieRel semG αW αC simBase bowtieBase B A M₂ f g₂) :
    bowtieRel semG αW αC simBase bowtieBase B A
      (.lam (.add (.app M₁.wk (.var .here)) (.app M₂.wk (.var .here)))) f (g₁ + g₂) := by
  induction B with
  | base α =>
    exact (bowtieRel_base ..).mpr
      (rules.bowtie_add α A ((bowtieRel_base ..).mp h₁) ((bowtieRel_base ..).mp h₂))
  | arr E F _ ihF =>
    rw [bowtieRel_arr]; intro H e hHe
    exact bowtieRel_congr semG αW αC rules (peqv_app_wk_pair_add M₁ M₂ H) rfl
      (by rw [dualHom_add, restr_add, dualMap_add])
      (ihF ((bowtieRel_arr semG αW αC E F A M₁ f g₁).mp h₁ H e hHe)
        ((bowtieRel_arr semG αW αC E F A M₂ f g₂).mp h₂ H e hHe))

/-- **Lemma 2.4** (`lm:lift`, rule `(\bind)`): lifting of `(\bind)` to all simple types `B`. -/
theorem bowtieRel_bind (rules : GroundRules semG αW αC simBase bowtieBase) {B D A : SType G}
    {K : PTerm Δ₀ (.arr (CType αW αC D) (.mon (CType αW αC A)))}
    {M : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC D)))}
    {h : (bang (C := C)).obj (semType semG A) ⟶ semType semG D}
    {g : (dual (C := C)).obj (.op (semType semG D)) ⟶ (dual (C := C)).obj (.op (semType semG A))}
    {f : (bang (C := C)).obj (semType semG D) ⟶ semType semG B}
    {s : (dual (C := C)).obj (.op (semType semG B)) ⟶ (dual (C := C)).obj (.op (semType semG D))}
    (hK : bowtieRel semG αW αC simBase bowtieBase D A K h g)
    (hM : bowtieRel semG αW αC simBase bowtieBase B D M f s) :
    bowtieRel semG αW αC simBase bowtieBase B A
      (.lam (.bind (.app M.wk (.var .here)) K.wk)) (prom h ≫ f) (s ≫ g) := by
  induction B with
  | base α => exact (bowtieRel_base ..).mpr (rules.bowtie_bind α D A hK ((bowtieRel_base ..).mp hM))
  | arr E F _ ihF =>
    rw [bowtieRel_arr]; intro H e hHe
    exact bowtieRel_congr semG αW αC rules (peqv_app_wk_pair_bind M K H)
      (prom_comp_coKlRestr h f e).symm (dualMap_restr_dualHom s g (bangPt e)).symm
      (ihF ((bowtieRel_arr semG αW αC E F D M f s).mp hM H e hHe))

private theorem bowtieRel_cast_src {B A₁ A₂ : SType G} (h : A₁ = A₂)
    (M : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A₁))))
    (f : (bang (C := C)).obj (semType semG A₁) ⟶ semType semG B)
    (g : (dual (C := C)).obj (.op (semType semG B)) ⟶ (dual (C := C)).obj (.op (semType semG A₁)))
    (hrel : bowtieRel semG αW αC simBase bowtieBase B A₁ M f g) :
    bowtieRel semG αW αC simBase bowtieBase B A₂ (h ▸ M)
      (eqToHom (congrArg (fun X => (bang (C := C)).obj (semType semG X)) h.symm) ≫ f)
      (g ≫ eqToHom (congrArg (fun X => (dual (C := C)).obj (.op (semType semG X))) h)) := by
  subst h; simpa using hrel

private theorem dualMap_eqToHom {X Y : C} (h : X = Y) :
    dualMap (C := C) (eqToHom h) =
      eqToHom (congrArg (fun Z => (dual (C := C)).obj (.op Z)) h.symm) := by subst h; simp

/-- **Lemma 2.4** (`lm:lift`, rule `(eval)`): lifting of `(eval)` (for `n ≥ 1`) to all simple
types `B`. -/
theorem bowtieRel_eval (rules : GroundRules semG αW αC simBase bowtieBase) (B : SType G) :
    ∀ {A₁ : SType G} {As : List (SType G)}
      (M₁ : PTerm Δ₀ (WType αW αC A₁)) (Ms : WTermTuple αW αC Δ₀ As)
      (a₁ : (bang (C := C)).obj (0 : C) ⟶ semType semG A₁)
      (as : ElemTuple (semCtx semG As)),
      simRel semG αW αC simBase bowtieBase A₁ M₁ a₁ →
      simWTermTuple semG αW αC simBase bowtieBase Ms as →
      bowtieRel semG αW αC simBase bowtieBase B (iterArr (A₁ :: As) B)
        ((WTermTuple.cons M₁ Ms).evalTerm (B := B))
        (evalVecST semG (As := A₁ :: As) (B := B) (.cons a₁ as))
        (dualMap (pushforwardAt (evalVecST semG (As := A₁ :: As) (B := B) (.cons a₁ as)) 0)) := by
  induction B with
  | base α => exact fun M₁ Ms a₁ as h1 hs =>
      (bowtieRel_base ..).mpr (rules.bowtie_eval α _ _ M₁ Ms a₁ as h1 hs)
  | arr E F _ ihF =>
    intro A₁ As M₁ Ms a₁ as h1 hs; rw [bowtieRel_arr]; intro H e hHe
    have hIH := ihF M₁ (Ms.snoc H) a₁ (elemTupleSnoc semG as e) h1
      (simWTermTuple_snoc semG αW αC hs hHe)
    refine bowtieRel_congr semG αW αC rules (peqv_app_wk_pair_evalTerm (WTermTuple.cons M₁ Ms) H)
      (coKlRestr_evalVecST semG (As := A₁ :: As) (.cons a₁ as) e).symm ?_
      (bowtieRel_cast_src semG αW αC (iterArr_append (A₁ :: As) [E] F) _ _ _ hIH)
    rw [dualHom_dualMap, pushforwardAt_evalVecST, pushforwardAt_evalVecST,
      restr_evalVecLinST semG (As := A₁ :: As) (.cons a₁ as) e, dualMap_comp, dualMap_eqToHom]; rfl

/-- **Lemma 2.4** (`lm:lift`, rule `(d)`): lifting of `(d)` to all simple types `B` (using
`bowtieRel_eval` on `F` when `B = E → F`). -/
theorem bowtieRel_d (rules : GroundRules semG αW αC simBase bowtieBase) (B : SType G) :
    bowtieRel semG αW αC simBase bowtieBase B B (.lam (.ret (.var .here))) (d (semType semG B))
      (𝟙 ((dual (C := C)).obj (.op (semType semG B)))) := by
  cases B with
  | base α => exact (bowtieRel_base ..).mpr (rules.bowtie_d α)
  | arr E F =>
    rw [bowtieRel_arr]; intro H e hHe
    refine bowtieRel_congr semG αW αC rules ?_ (evalVecST_singleton semG e)
      (by rw [dualHom_id, pushforwardAt_evalVecST, evalVecLinST_singleton])
      (bowtieRel_eval semG αW αC rules F H .nil e .nil hHe trivial)
    rw [WTermTuple.evalTerm_def]; exact .lam_cong (.symm (.app_lam _ _))

end LiftRules

end GroundRulesAndLift

/-! ### 4. Erratum Counterexamples, Theorem 2.6, Corollary 2.7, and Remark 2.8 -/

section ProofErratumCounterexample

open scoped RelCatProdMonoidal Papers.arxiv_2410_22494

/-- Ground-type interpretation on `RelCat.{0}` sending the single ground type to
`(PUnit : RelCat.{0})`, used for the counterexamples to lines 528–530 and 543 of `main.tex`. -/
abbrev errSemG : PUnit → RelCat.{0} := fun _ => (PUnit : RelCat.{0})

/-- Ground simple type `α` in the `RelCat` counterexample. -/
abbrev errBase : SType PUnit := .base ()

/-- Function type `α → α` in the `RelCat` counterexample. -/
abbrev errArr : SType PUnit := .arr errBase errBase

/-- Context `[α → α, α]` in the `RelCat` counterexample. -/
abbrev errCtx : List (SType PUnit) := [errArr, errBase]

/-- Element `a₁ : !0 ⟶ (!(PUnit : RelCat.{0}) ⟶[RelCat] (PUnit : RelCat.{0}))` supported on
`({()}, ())`. -/
def errA1 : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ semType errSemG errArr :=
  RelCat.Hom.ofRel { mp | mp.2 = (({PUnit.unit} : Multiset PUnit), PUnit.unit) }

/-- Total element `a₂ : !0 ⟶ (PUnit : RelCat.{0})`. -/
def errA2 : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ semType errSemG errBase :=
  RelCat.Hom.ofRel { _p | True }

/-- Context tuple `[a₁, a₂]` for `errCtx = [α → α, α]`. -/
def errTuple : ElemTuple (semCtx errSemG errCtx) :=
  .cons errA1 (.cons errA2 .nil)

/-- Interpretation of `P := x : α → α` in context `[α → α, α]`. -/
def errP :
    (bang (C := RelCat.{0})).obj (ctxObj (semCtx errSemG errCtx)) ⟶ semType errSemG errArr :=
  evalSTerm errSemG (.var .here)

/-- Interpretation of `Q := x y : α` in context `[α → α, α]`. -/
def errQ :
    (bang (C := RelCat.{0})).obj (ctxObj (semCtx errSemG errCtx)) ⟶ semType errSemG errBase :=
  evalSTerm errSemG (.app (.var .here) (.var (.there .here)))

private def errWitnessM : Multiset (Multiset PUnit × PUnit) :=
  {(({PUnit.unit} : Multiset PUnit), PUnit.unit), (({PUnit.unit} : Multiset PUnit), PUnit.unit)}

private theorem errWitnessM_card : errWitnessM.card = 2 := by decide

private theorem relCat_ev_rel {A B : RelCat.{0}}
    (p : @id (Type 0) A × (@id (Type 0) A × @id (Type 0) B)) (b : @id (Type 0) B) :
    ((p : @id (Type 0) ((A ⊗ (A ⟶[RelCat.{0}] B) : RelCat.{0}))), b) ∈
        ((ihom.ev A).app B).rel ↔
      p.2 = (p.1, b) := by
  have h := relCat_uncurry_rel (𝟙 (A ⟶[RelCat.{0}] B)) p b
  rw [MonoidalClosed.uncurry_id_eq_ev] at h
  exact h.trans (RelCat.Hom.rel_id_apply₂ p.2 (p.1, b))

private theorem relCat_prom_rel {A B : RelCat.{0}}
    (f : (bang (C := RelCat.{0})).obj A ⟶ B)
    (m : Multiset (@id (Type 0) A)) (n : Multiset (@id (Type 0) B)) :
    (m, n) ∈ (prom f).rel ↔
      ∃ M : Multiset (Multiset (@id (Type 0) A)),
        m = M.join ∧ Multiset.Rel (fun k b => (k, b) ∈ f.rel) M n := by
  rw [prom_def]
  exact RelCat.Hom.rel_comp_apply₂ _ _ m n

private theorem errQ_fixOthers_rel_iff (m : Multiset (Multiset PUnit × PUnit)) :
    (m, PUnit.unit) ∈ (fixOthers errQ errTuple .here).rel ↔
      ∃ n : Multiset PUnit, m = {(n, PUnit.unit)} := by
  have hfix : fixOthers errQ errTuple .here =
      ctr (semType errSemG errArr) ≫
        (prom (wkn (semType errSemG errArr) ≫ (seelyUnit (C := RelCat.{0})).hom ≫ errA2) ⊗ₘ
          d (semType errSemG errArr)) ≫
        (ihom.ev ((bang (C := RelCat.{0})).obj (semType errSemG errBase))).app
          (semType errSemG errBase) := by
    rw [errQ, evalSTerm_app, evalSTerm_var, evalSTerm_var, varToCtxVar_here, varToCtxVar_there,
      varToCtxVar_here, fixOthers_evalApp, fixOthers_ctxProj_self,
      fixOthers_ctxProj_ne errTuple (.there .here) .here (by simp),
      errTuple, ElemTuple.get_there, ElemTuple.get_here]
  rw [hfix]; constructor
  · rintro ⟨⟨(m₁ : Multiset (Multiset PUnit × PUnit)), (m₂ : Multiset (Multiset PUnit × PUnit))⟩,
      hm, ⟨(n : Multiset PUnit), (p : Multiset PUnit × PUnit)⟩, ⟨h1, h2⟩, hev⟩
    have hp : p = (n, PUnit.unit) :=
      (relCat_ev_rel (A := (bang (C := RelCat.{0})).obj (semType errSemG errBase))
        (B := semType errSemG errBase) (n, p) PUnit.unit).mp hev
    subst hp; change m = m₁ + m₂ at hm; change m₂ = (n, PUnit.unit) ::ₘ 0 at h2
    rcases (relCat_prom_rel _ m₁ n).mp h1 with ⟨M, hM, hrel⟩
    have hzero : ∀ {M₀ : Multiset (Multiset (Multiset PUnit × PUnit))} {n₀ : Multiset PUnit},
        Multiset.Rel (fun k₀ b => (k₀, b) ∈ (wkn (semType errSemG errArr) ≫
          (seelyUnit (C := RelCat.{0})).hom ≫ errA2).rel) M₀ n₀ → ∀ k₀ ∈ M₀, k₀ = 0 := by
      intro M₀; induction M₀ using Multiset.induction_on with
      | empty => exact fun _ _ h => False.elim (Multiset.notMem_zero _ h)
      | @cons a M' ih =>
        intro n₀ hr k' hk'; rcases Multiset.rel_cons_left.mp hr with ⟨_, n', ha, hn', _⟩
        rcases Multiset.mem_cons.mp hk' with rfl | hk'
        · rcases (RelCat.Hom.rel_comp_apply₂ _ _ _ _).mp ha with ⟨⟨⟨⟩⟩, ha0, _⟩; exact ha0
        · exact ih hn' k' hk'
    have hm1 : m₁ = 0 := by
      rw [hM, Multiset.eq_zero_iff_forall_notMem]; intro x hx
      rcases Multiset.mem_join.mp hx with ⟨k, hkM, hxk⟩
      rw [hzero hrel k hkM] at hxk; exact Multiset.notMem_zero x hxk
    exact ⟨n, by rw [hm, hm1, h2, zero_add]; rfl⟩
  · rintro ⟨n, rfl⟩
    let s0 : Multiset (Multiset PUnit × PUnit) := 0
    let s1 : Multiset (Multiset PUnit × PUnit) := {(n, PUnit.unit)}
    refine (RelCat.Hom.rel_comp_apply₂ _ _ _ _).mpr ⟨(s0, s1), (zero_add _).symm,
      (RelCat.Hom.rel_comp_apply₂ _ _ _ _).mpr ⟨(n, (n, PUnit.unit)), ⟨?_, rfl⟩,
        (relCat_ev_rel (A := (bang (C := RelCat.{0})).obj (semType errSemG errBase))
          (B := semType errSemG errBase) (n, (n, PUnit.unit)) PUnit.unit).mpr rfl⟩⟩
    refine (relCat_prom_rel _ s0 n).mpr ⟨n.map (fun _ => s0), ?_, Multiset.rel_map_left.mpr ?_⟩
    · symm; rw [Multiset.eq_zero_iff_forall_notMem]; intro x hx
      rcases Multiset.mem_join.mp hx with ⟨k, hk, hxk⟩
      rcases Multiset.mem_map.mp hk with ⟨_, _, rfl⟩; exact Multiset.notMem_zero x hxk
    · refine (Multiset.rel_eq.mpr rfl).mono fun b _ _ _ hb => ?_; subst hb
      exact ⟨ULift.up PUnit.unit, rfl,
        ⟨(0 : Multiset (@id (Type 0) (0 : RelCat.{0}))), rfl, trivial⟩⟩

private theorem err_rhs_holds :
    (errWitnessM, PUnit.unit) ∈
      (prom (d (semType errSemG errArr)) ≫ fixOthers (evalApp errP errQ) errTuple .here).rel := by
  have heq : prom (d (semType errSemG errArr)) ≫ fixOthers (evalApp errP errQ) errTuple .here =
      ctr (semType errSemG errArr) ≫
        (prom (fixOthers errQ errTuple .here) ⊗ₘ d (semType errSemG errArr)) ≫
        (ihom.ev ((bang (C := RelCat.{0})).obj (semType errSemG errBase))).app
          (semType errSemG errBase) := by
    rw [prom_d, Category.id_comp, fixOthers_evalApp, errP, evalSTerm_var, varToCtxVar_here,
      fixOthers_ctxProj_self]
  rw [heq]; let n0 : Multiset PUnit := {PUnit.unit}
  let s : Multiset (Multiset PUnit × PUnit) := {(n0, PUnit.unit)}
  refine ⟨(s, s), rfl, (n0, (n0, PUnit.unit)), ⟨(relCat_prom_rel _ s n0).mpr
    ⟨({s} : Multiset (Multiset (Multiset PUnit × PUnit))), (Multiset.sum_singleton s).symm,
      .cons ((errQ_fixOthers_rel_iff s).mpr ⟨n0, rfl⟩) .zero⟩, rfl⟩,
    (relCat_ev_rel (A := (bang (C := RelCat.{0})).obj (semType errSemG errBase))
      (B := semType errSemG errBase) (n0, (n0, PUnit.unit)) PUnit.unit).mpr rfl⟩

/-- **Erratum counterexample 1** (`main.tex` lines 528–530, proof of Theorem 2.6(2), Case
`M = P Q`): in `RelCat`, for `M = x (x y)` in `Γ = [α → α, α]`, `j = here`, and `h = d`, the
first component `coKlRestr (prom h ≫ fixOthers p as j) (evalAt q as)` from IH2 on `P` does NOT
equal `prom h ≫ fixOthers (evalApp p q) as j`. -/
theorem app_proof_step1_counterexample :
    coKlRestr (prom (d (semType errSemG errArr)) ≫ fixOthers errP errTuple .here)
      (evalAt errQ errTuple) ≠
    prom (d (semType errSemG errArr)) ≫ fixOthers (evalApp errP errQ) errTuple .here := by
  intro heq
  have hrel := (congrArg (fun f => (errWitnessM, PUnit.unit) ∈ f.rel) heq).mpr err_rhs_holds
  have hlhs : coKlRestr (prom (d (semType errSemG errArr)) ≫ fixOthers errP errTuple .here)
      (evalAt errQ errTuple) =
      (λ_ ((bang (C := RelCat.{0})).obj (semType errSemG errArr))).inv ≫
        (bangPt (evalAt errQ errTuple) ⊗ₘ 𝟙 _) ≫
        MonoidalClosed.uncurry (d (semType errSemG errArr)) := by
    rw [prom_d, Category.id_comp, errP, evalSTerm_var, varToCtxVar_here, fixOthers_ctxProj_self,
      coKlRestr_def, restr_def]
  rw [hlhs] at hrel
  rcases hrel with ⟨⟨⟨⟨⟩⟩, m'⟩, hm', ⟨(n : Multiset PUnit), m''⟩, ⟨_, hmm⟩, hunc⟩
  rw [relCat_uncurry_rel] at hunc
  have hm1 : errWitnessM = m' := congrArg Prod.snd hm'
  have hm2 : m' = m'' := (RelCat.Hom.rel_id_apply₂ m' m'').mp hmm; subst hm1; subst hm2
  change errWitnessM = (n, PUnit.unit) ::ₘ 0 at hunc
  have hcard := congrArg Multiset.card hunc
  rw [errWitnessM_card, Multiset.card_cons, Multiset.card_zero] at hcard
  exact absurd hcard (by decide)

/-- **Erratum counterexample 2** (`main.tex` line 543, proof of Theorem 2.6(2), Case `M = P Q`):
in `RelCat`, for `M = x (x y)` in `Γ = [α → α, α]`, `j = here`, and `h = d`, the first component
`prom (prom h ≫ fixOthers q as j) ≫ uncurryElem (evalAt p as)` from rule `(\bind)` does NOT
equal `prom h ≫ fixOthers (evalApp p q) as j`. -/
theorem app_proof_step2_counterexample :
    prom (prom (d (semType errSemG errArr)) ≫ fixOthers errQ errTuple .here) ≫
      uncurryElem (evalAt errP errTuple) ≠
    prom (d (semType errSemG errArr)) ≫ fixOthers (evalApp errP errQ) errTuple .here := by
  intro heq
  have hrel := (congrArg (fun f => (errWitnessM, PUnit.unit) ∈ f.rel) heq).mpr err_rhs_holds
  have hlhs : prom (prom (d (semType errSemG errArr)) ≫ fixOthers errQ errTuple .here) ≫
      uncurryElem (evalAt errP errTuple) =
      prom (fixOthers errQ errTuple .here) ≫ uncurryElem errA1 := by
    rw [prom_d, Category.id_comp, errP, evalSTerm_var, varToCtxVar_here, evalAt_ctxProj,
      errTuple, ElemTuple.get_here]
  rw [hlhs] at hrel
  rcases hrel with ⟨(n : Multiset PUnit), hprom, hunc⟩
  rcases (relCat_prom_rel _ _ _).mp hprom with ⟨M, hM, hrel⟩; rw [uncurryElem_def] at hunc
  rcases hunc with ⟨⟨(n' : Multiset PUnit), ⟨⟨⟩⟩⟩, hn', hu⟩
  rw [relCat_uncurry_rel] at hu; rcases hu with ⟨_, _, ha1⟩
  have hn1 : n = n' := congrArg Prod.fst hn'; subst hn1
  have hn_sing : n = {PUnit.unit} := congrArg Prod.fst ha1; subst hn_sing
  rcases Multiset.rel_cons_right.mp hrel with ⟨k, M', hk, hM', rfl⟩
  obtain rfl := Multiset.rel_zero_right.mp hM'
  rcases (errQ_fixOthers_rel_iff k).mp hk with ⟨n0, hk0⟩
  have hM' : errWitnessM = {(n0, PUnit.unit)} := by
    rw [hM, hk0]; change (({(n0, PUnit.unit)} : Multiset _) ::ₘ 0).sum = _; simp
  have hcard := congrArg Multiset.card hM'
  rw [errWitnessM_card, Multiset.card_singleton] at hcard; exact absurd hcard (by decide)

end ProofErratumCounterexample

section MainTheorem

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C]

variable {G : Type w₁} {G_P : Type w₂} (semG : G → C) (αW αC : G → G_P)
  {Δ₀ : List (PType G_P)}
  {simBase : SimBase semG αW αC Δ₀} {bowtieBase : BowtieBase semG αW αC Δ₀}

/-- First-component irrelevance of `bowtieBase` (minimal extra hypothesis repairing the two
erroneous first-component identifications in the proof of Theorem 2.6(2)). -/
abbrev BowtieFstIrrel (bowtieBase : BowtieBase semG αW αC Δ₀) : Prop :=
  ∀ (α : G) (A : SType G)
    (M : PTerm Δ₀ (.arr (CType αW αC (.base α)) (.mon (CType αW αC A))))
    (f₁ f₂ : (bang (C := C)).obj (semType semG A) ⟶ semG α)
    (g : (dual (C := C)).obj (.op (semG α)) ⟶ (dual (C := C)).obj (.op (semType semG A))),
    bowtieBase α A M f₁ g → bowtieBase α A M f₂ g

/-- First-component irrelevance of `bowtieBase` lifts immediately to `bowtieRel` at every simple
type `B`. -/
theorem bowtieRel_fst_irrel (hfst : BowtieFstIrrel semG αW αC bowtieBase)
    {B A : SType G} {M : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A)))}
    {f₁ f₂ : (bang (C := C)).obj (semType semG A) ⟶ semType semG B}
    {g : (dual (C := C)).obj (.op (semType semG B)) ⟶ (dual (C := C)).obj (.op (semType semG A))}
    (h : bowtieRel semG αW αC simBase bowtieBase B A M f₁ g) :
    bowtieRel semG αW αC simBase bowtieBase B A M f₂ g := by
  induction B with
  | base α => exact (bowtieRel_base ..).mpr (hfst α A M f₁ f₂ g ((bowtieRel_base ..).mp h))
  | arr E F _ ihF =>
    rw [bowtieRel_arr] at h ⊢
    intro H e hHe
    exact ihF (h H e hHe)

/-- **Theorem 2.6** (`th:main`, sharp repair under `BowtieFstIrrel`): fundamental theorem of the
categorical logical relations `∼` and `⋈` for the Dialectica transformation, proved simultaneously
for witnesses (Part 1) and counters (Part 2) by structural induction on `M : STerm Γ B`. -/
theorem main_logical_relations
    (rules : GroundRules semG αW αC simBase bowtieBase)
    (hfst : BowtieFstIrrel semG αW αC bowtieBase) :
    ∀ {Γ : List (SType G)} {B : SType G} (M : STerm Γ B)
      (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A))
      (as : ElemTuple (semCtx semG Γ)),
      simTuple semG αW αC simBase bowtieBase σ as →
      simRel semG αW αC simBase bowtieBase B
        ((M.dialW αW αC).subst (toWSubst αW αC σ))
        (evalAt (evalSTerm semG M) as) ∧
      ∀ {A Y : SType G} (j : Var Γ A)
        {K : PTerm Δ₀ (.arr (CType αW αC A) (.mon (CType αW αC Y)))}
        {h : (bang (C := C)).obj (semType semG Y) ⟶ semType semG A}
        {g : (dual (C := C)).obj (.op (semType semG A)) ⟶
          (dual (C := C)).obj (.op (semType semG Y))},
        bowtieRel semG αW αC simBase bowtieBase A Y K h g →
        bowtieRel semG αW αC simBase bowtieBase B Y
          (.lam (.bind (.app ((M.dialC αW αC j).subst (toWSubst αW αC σ)).wk (.var .here)) K.wk))
          (prom h ≫ fixOthers (evalSTerm semG M) as (varToCtxVar semG j))
          (dualMap (pushforwardAt
            (fixOthers (evalSTerm semG M) as (varToCtxVar semG j))
            (as.get (varToCtxVar semG j))) ≫ g)
  | Γ, B, .var i, σ, as, hσ => by
    constructor
    · simp only [STerm.dialW_var, PTerm.subst, toWSubst_map, evalSTerm_var, evalAt_ctxProj]
      exact hσ i
    · intro A Y j K h g hK
      cases Var.eq_or_toNat_ne i j with
      | inl hEq =>
        rcases hEq with ⟨rfl, rfl⟩
        refine bowtieRel_congr semG αW αC rules ?_
          (by rw [evalSTerm_var, fixOthers_ctxProj_self, prom_comp_d])
          (by rw [evalSTerm_var, fixOthers_ctxProj_self, pushforwardAt_d, dualMap_id,
            Category.id_comp]) hK
        rw [STerm.dialC_var_self]
        exact .symm (.trans (.lam_cong (.trans (.bind_cong (.app_lam _ _) (.refl _))
          (.bind_ret _ _))) (.lam_eta K))
      | inr hNe =>
        have hNe' : (varToCtxVar semG i).index ≠ (varToCtxVar semG j).index := by simpa using hNe
        refine bowtieRel_congr semG αW αC rules ?_ rfl
          (by rw [evalSTerm_var, pushforwardAt_fixOthers_ctxProj_ne as _ _ hNe',
            dualMap_zero, Limits.zero_comp]) (bowtieRel_zero semG αW αC rules B Y _)
        rw [STerm.dialC_var_of_toNat_ne αW αC hNe]
        exact .symm (.lam_cong (.trans (.bind_cong (.app_lam _ _) (.refl _)) (.bind_zero_left _)))
  | Γ, _, .lam (A := E) (B := F) Q, σ, as, hσ => by
    constructor
    · rw [simRel_arr]; intro H e hHe
      have ih := main_logical_relations rules hfst Q (consWSubst αW αC H σ) (.cons e as)
        (simTuple_cons semG αW αC hHe hσ)
      constructor
      · refine simRel_congr semG αW αC rules ?_ (by rw [evalSTerm_lam, coKlRestr_evalAt_ctxLam])
          ih.1
        rw [STerm.dialW_lam]
        refine .symm (.trans (.app_cong (.fst_pair _ _) (.refl H)) (.trans (.app_lam _ _) ?_))
        rw [subst_liftPSubst_subst0_toWSubst]; exact .refl _
      · refine bowtieRel_congr semG αW αC rules ?_
          (by rw [prom_d, Category.id_comp, varToCtxVar_here, evalSTerm_lam,
            uncurryElem_evalAt_ctxLam])
          (by rw [Category.comp_id, varToCtxVar_here, ElemTuple.get_here, evalSTerm_lam,
            uncurryElem_evalAt_ctxLam]) (ih.2 .here (bowtieRel_d semG αW αC rules E))
        rw [STerm.dialW_lam]; refine .lam_cong (.trans (.bind_eta _) (.symm ?_))
        change PEqv (.app (.snd (.pair _ ((PTerm.uncurryLam (Q.dialC αW αC .here)).subst
            (toWSubst αW αC σ)).wk)) (.pair H.wk (.var .here))) _
        refine .trans (.app_cong (.snd_pair _ _) (.refl _))
          (.trans (peqv_uncurryLam_subst_wk_app_pair (toWSubst αW αC σ) (Q.dialC αW αC .here) H) ?_)
        rw [subst_liftPSubst_subst0_toWSubst]; exact .refl _
    · intro A Y j K h g hK; rw [bowtieRel_arr]; intro H e hHe
      have ih := main_logical_relations rules hfst Q (consWSubst αW αC H σ) (.cons e as)
        (simTuple_cons semG αW αC hHe hσ)
      refine bowtieRel_congr semG αW αC rules ?_
        (by rw [evalSTerm_lam, prom_comp_coKlRestr, coKlRestr_fixOthers_ctxLam, varToCtxVar_there])
        (by rw [evalSTerm_lam, dualMap_restr_dualHom, dualHom_dualMap,
          restr_pushforwardAt_fixOthers_ctxLam, varToCtxVar_there, ElemTuple.get_there])
        (ih.2 (.there j) hK)
      refine .symm (.trans (peqv_lam_bind_app_pair _ K H) (.lam_cong (.bind_cong ?_ (.refl _))))
      rw [STerm.dialC_lam]
      refine .trans (peqv_uncurryLam_subst_wk_app_pair (toWSubst αW αC σ)
        (Q.dialC αW αC (.there j)) H) ?_
      rw [subst_liftPSubst_subst0_toWSubst]; exact .refl _
  | Γ, F, .app (A := E) P Q, σ, as, hσ => by
    have ihP := main_logical_relations rules hfst P σ as hσ
    have ihQ := main_logical_relations rules hfst Q σ as hσ
    constructor
    · exact simRel_congr semG αW αC rules (STerm.dialW_app αW αC P Q ▸ .refl _)
        (by rw [evalSTerm_app, evalAt_evalApp])
        (((simRel_arr semG αW αC E F _ _).mp ihP.1 _ _ ihQ.1).1)
    · intro A Y j K h g hK
      let p := evalSTerm semG P; let q := evalSTerm semG Q; let j' := varToCtxVar semG j
      let PW := (P.dialW αW αC).subst (toWSubst αW αC σ)
      let QW := (Q.dialW αW αC).subst (toWSubst αW αC σ)
      let PC := (P.dialC αW αC j).subst (toWSubst αW αC σ)
      let QC := (Q.dialC αW αC j).subst (toWSubst αW αC σ)
      let fT := prom h ≫ fixOthers (evalApp p q) as j'
      have hM₁ : bowtieRel semG αW αC simBase bowtieBase F Y
          (.lam (.bind (.app PC.wk (.pair QW.wk (.var .here))) K.wk)) fT
          (dualMap (restr (pushforwardAt (fixOthers p as j') (as.get j'))
            (bangPt (evalAt q as))) ≫ g) :=
        bowtieRel_congr semG αW αC rules (peqv_lam_bind_app_pair PC K QW) rfl
          (by rw [dualMap_restr_dualHom, dualHom_dualMap])
          (bowtieRel_fst_irrel semG αW αC hfst (f₂ := fT)
            ((bowtieRel_arr semG αW αC E F Y _ _ _).mp (ihP.2 j hK) QW (evalAt q as) ihQ.1))
      have hM₂ : bowtieRel semG αW αC simBase bowtieBase F Y
          (.lam (.bind (.bind (.app (.snd PW.wk) (.pair QW.wk (.var .here))) QC.wk) K.wk)) fT
          (dualMap (pushforwardAt (uncurryElem (evalAt p as)) (evalAt q as)) ≫
            dualMap (pushforwardAt (fixOthers q as j') (as.get j')) ≫ g) := by
        refine bowtieRel_eqv semG αW αC rules ?_
          (bowtieRel_fst_irrel semG αW αC hfst (f₂ := fT)
            (bowtieRel_bind semG αW αC rules (ihQ.2 j hK)
              (((simRel_arr semG αW αC E F _ _).mp ihP.1 _ _ ihQ.1).2)))
        refine .lam_cong (.trans (.bind_cong (peqv_app_lam_wk_var_here _) (.refl _)) ?_)
        have hwkR : (PTerm.lam (.bind (.app QC.wk (.var .here)) K.wk)).wk
            (B := CType αW αC F) = .lam (.bind (.app QC.wk.wk (.var .here)) K.wk.wk) :=
          congrArg PTerm.lam (congrArg₂ PTerm.bind
            (congrArg (fun t => PTerm.app t (.var .here)) (PTerm.wk_ren _ QC)) (PTerm.wk_ren _ K))
        rw [hwkR]; exact .symm (.bind_assoc _ _ _)
      refine bowtieRel_congr semG αW αC rules ?_ (by dsimp only [fT, p, q]; rw [evalSTerm_app])
        (by rw [evalSTerm_app, pushforwardAt_fixOthers_evalApp, dualMap_add, dualMap_comp,
          CMonEnriched.add_comp, Category.assoc]) (bowtieRel_add semG αW αC rules hM₁ hM₂)
      rw [STerm.dialC_app_subst]
      exact .lam_cong (.trans (.add_cong (peqv_app_lam_wk_var_here _) (peqv_app_lam_wk_var_here _))
        (.symm (.trans (.bind_cong (peqv_app_lam_wk_var_here _) (.refl _)) (.bind_add_left _ _ _))))

/-- **Theorem 2.6(1)** (`th:main`): witness logical-relation adequacy for `STerm.dialW`. -/
theorem main_logical_relations_witness
    (rules : GroundRules semG αW αC simBase bowtieBase)
    (hfst : BowtieFstIrrel semG αW αC bowtieBase)
    {Γ : List (SType G)} {B : SType G} (M : STerm Γ B)
    (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A))
    (as : ElemTuple (semCtx semG Γ))
    (hσ : simTuple semG αW αC simBase bowtieBase σ as) :
    simRel semG αW αC simBase bowtieBase B
      ((M.dialW αW αC).subst (toWSubst αW αC σ)) (evalAt (evalSTerm semG M) as) :=
  (main_logical_relations semG αW αC rules hfst M σ as hσ).1

/-- **Theorem 2.6(2)** (`th:main`): counter logical-relation adequacy for `STerm.dialC`. -/
theorem main_logical_relations_counter
    (rules : GroundRules semG αW αC simBase bowtieBase)
    (hfst : BowtieFstIrrel semG αW αC bowtieBase)
    {Γ : List (SType G)} {B A Y : SType G} (M : STerm Γ B) (j : Var Γ A)
    (σ : ∀ {C : SType G}, Var Γ C → PTerm Δ₀ (WType αW αC C))
    (as : ElemTuple (semCtx semG Γ))
    (hσ : simTuple semG αW αC simBase bowtieBase σ as)
    {K : PTerm Δ₀ (.arr (CType αW αC A) (.mon (CType αW αC Y)))}
    {h : (bang (C := C)).obj (semType semG Y) ⟶ semType semG A}
    {g : (dual (C := C)).obj (.op (semType semG A)) ⟶
      (dual (C := C)).obj (.op (semType semG Y))}
    (hK : bowtieRel semG αW αC simBase bowtieBase A Y K h g) :
    bowtieRel semG αW αC simBase bowtieBase B Y
      (.lam (.bind (.app ((M.dialC αW αC j).subst (toWSubst αW αC σ)).wk (.var .here)) K.wk))
      (prom h ≫ fixOthers (evalSTerm semG M) as (varToCtxVar semG j))
      (dualMap (pushforwardAt
        (fixOthers (evalSTerm semG M) as (varToCtxVar semG j))
        (as.get (varToCtxVar semG j))) ≫ g) :=
  (main_logical_relations semG αW αC rules hfst M σ as hσ).2 j hK

/-- **Corollary 2.7** (`cor:dial_rev`): instantiating Theorem 2.6(2) with rule `(d)` yields
$M_{x_j}\{\vec N/\vec x\} \bowtie_B^{A_j} (f_{\vec a^j}^j, ((f_{\vec a^j}^j)_* a_j)^\perp)$. -/
theorem dial_rev_cor
    (rules : GroundRules semG αW αC simBase bowtieBase)
    (hfst : BowtieFstIrrel semG αW αC bowtieBase)
    {Γ : List (SType G)} {B A : SType G} (M : STerm Γ B) (j : Var Γ A)
    (σ : ∀ {C : SType G}, Var Γ C → PTerm Δ₀ (WType αW αC C))
    (as : ElemTuple (semCtx semG Γ))
    (hσ : simTuple semG αW αC simBase bowtieBase σ as) :
    bowtieRel semG αW αC simBase bowtieBase B A
      ((M.dialC αW αC j).subst (toWSubst αW αC σ))
      (fixOthers (evalSTerm semG M) as (varToCtxVar semG j))
      (dualMap (pushforwardAt
        (fixOthers (evalSTerm semG M) as (varToCtxVar semG j))
        (as.get (varToCtxVar semG j)))) :=
  bowtieRel_congr semG αW αC rules (.trans (.lam_cong (.bind_eta _)) (.lam_eta _))
    (by rw [prom_d, Category.id_comp]) (Category.comp_id _)
    (main_logical_relations_counter semG αW αC rules hfst M j σ as hσ
      (bowtieRel_d semG αW αC rules A))

private def PType.evalEmpty {G_P : Type w₂} : PType G_P → Type
  | .base _ => Empty | .arr A B => A.evalEmpty → B.evalEmpty
  | .prod A B => A.evalEmpty × B.evalEmpty | .mon A => Multiset A.evalEmpty

private def PTerm.evalEmpty {G_P : Type w₂} :
    {Γ : List (PType G_P)} → {A : PType G_P} → PTerm Γ A →
    (∀ {B}, Var Γ B → B.evalEmpty) → A.evalEmpty
  | _, _, .var x, ρ => ρ x
  | _, _, .lam M, ρ => fun a => M.evalEmpty fun | .here => a | .there x => ρ x
  | _, _, .app M N, ρ => M.evalEmpty ρ (N.evalEmpty ρ)
  | _, _, .pair M N, ρ => (M.evalEmpty ρ, N.evalEmpty ρ)
  | _, _, .fst M, ρ => (M.evalEmpty ρ).1 | _, _, .snd M, ρ => (M.evalEmpty ρ).2
  | _, _, .ret M, ρ => (fun x : _ => ({x} : Multiset _)) (M.evalEmpty ρ)
  | _, _, .bind M N, ρ => ((M.evalEmpty ρ : Multiset _).map (N.evalEmpty ρ)).join
  | _, _, .zero, _ => (0 : Multiset _)
  | _, _, .add M N, ρ => (fun x y : Multiset _ => x + y) (M.evalEmpty ρ) (N.evalEmpty ρ)

private def SType.evalEmpty {G : Type w₁} : SType G → Type
  | .base _ => Empty | .arr E F => E.evalEmpty → F.evalEmpty

private def STerm.evalEmpty {G : Type w₁} :
    {Γ : List (SType G)} → {A : SType G} → STerm Γ A →
    (∀ {B}, Var Γ B → B.evalEmpty) → A.evalEmpty
  | _, _, .var x, ρ => ρ x
  | _, _, .lam M, ρ => fun a => M.evalEmpty fun | .here => a | .there x => ρ x
  | _, _, .app M N, ρ => M.evalEmpty ρ (N.evalEmpty ρ)

mutual
private def wTypeToEmpty (αW αC : G → G_P) :
    (A : SType G) → PType.evalEmpty (WType αW αC A) → A.evalEmpty
  | .base _, x => x
  | .arr E F, p => fun e => wTypeToEmpty αW αC F (p.1 (emptyToWType αW αC E e))

private def emptyToWType (αW αC : G → G_P) :
    (A : SType G) → A.evalEmpty → PType.evalEmpty (WType αW αC A)
  | .base _, x => x
  | .arr E F, f => (fun e => emptyToWType αW αC F (f (wTypeToEmpty αW αC E e)),
      fun _ => (0 : Multiset _))
end

private theorem empty_sim_and_bowtie (simBase0 : SimBase semG αW αC ([] : List (PType G_P)))
    (bowtieBase0 : BowtieBase semG αW αC ([] : List (PType G_P))) :
    ∀ (B : SType G), B.evalEmpty →
      (∀ M f, simRel semG αW αC simBase0 bowtieBase0 B M f) ∧
      (∀ A M f g, bowtieRel semG αW αC simBase0 bowtieBase0 B A M f g)
  | .base _, x => Empty.elim x
  | .arr E F, f =>
    ⟨fun M _ => by
      rw [simRel_arr]; intro H _ _
      have ih := empty_sim_and_bowtie simBase0 bowtieBase0 F
        (f (wTypeToEmpty αW αC E (H.evalEmpty (fun {_} v => nomatch v))))
      exact ⟨ih.1 _ _, ih.2 E _ _ _⟩,
    fun A M _ _ => by
      rw [bowtieRel_arr]; intro H _ _
      exact (empty_sim_and_bowtie simBase0 bowtieBase0 F
        (f (wTypeToEmpty αW αC E (H.evalEmpty (fun {_} v => nomatch v))))).2 A _ _ _⟩

/-- **Remark 2.8** (`rmk:dial_rev`, closed ambient context `Δ₀ = []`): for a single-variable term
`x : A ⊢ M : B`, `(λ x. M)^\bullet ∼_{A → B} ⟦λ x. M⟧` and `(λ x. M_x) N ⋈_B^A (⟦M⟧, (⟦M⟧_* a)^⊥)`
for every `N ∼_A a`, holding without `BowtieFstIrrel` because `PTerm [] (.base _)` is empty. -/
theorem dial_rev_single_var
    {simBase0 : SimBase semG αW αC ([] : List (PType G_P))}
    {bowtieBase0 : BowtieBase semG αW αC ([] : List (PType G_P))}
    (rules : GroundRules semG αW αC simBase0 bowtieBase0)
    {A B : SType G} (M : STerm [A] B) :
    simRel semG αW αC simBase0 bowtieBase0 (.arr A B)
      ((STerm.lam M).dialW αW αC) (evalSTerm semG (.lam M)) ∧
    ∀ (N : PTerm ([] : List (PType G_P)) (WType αW αC A))
      (a : (bang (C := C)).obj (0 : C) ⟶ semType semG A),
      simRel semG αW αC simBase0 bowtieBase0 A N a →
      bowtieRel semG αW αC simBase0 bowtieBase0 B A
        (.app (.lam (M.dialC αW αC .here)) N)
        (evalSingle semG M)
        (dualMap (pushforwardAt (evalSingle semG M) a)) := by
  let _ := rules; refine ⟨?_, fun N _ _ => ?_⟩
  · rw [simRel_arr]; intro H _ _
    have ih := empty_sim_and_bowtie semG αW αC simBase0 bowtieBase0 B (M.evalEmpty (fun {_} v =>
      match v with | .here => wTypeToEmpty αW αC A (H.evalEmpty (fun {_} v => nomatch v))))
    exact ⟨ih.1 _ _, ih.2 A _ _ _⟩
  · exact (empty_sim_and_bowtie semG αW αC simBase0 bowtieBase0 B (M.evalEmpty (fun {_} v =>
      match v with | .here => wTypeToEmpty αW αC A (N.evalEmpty (fun {_} v => nomatch v))))).2
      A _ _ _

/-- Empty-context renaming `Ren [] Δ₀` for lifting closed `PTerm [] T` into an arbitrary
ambient context `Δ₀`. -/
@[expose] def nilPRen {G_P : Type w₂} {Δ : List (PType G_P)} : Ren [] Δ | _, v => nomatch v

/-- **Remark 2.8** (`rmk:dial_rev`, general ambient context `Δ₀`): lifting `STerm [A] B` into an
arbitrary `P_dial` context `Δ₀` (e.g. carrying ground parameters) recovers Remark 2.8 under
`BowtieFstIrrel` (and both parts fail without `BowtieFstIrrel`). -/
theorem dial_rev_single_var_ctx
    (rules : GroundRules semG αW αC simBase bowtieBase)
    (hfst : BowtieFstIrrel semG αW αC bowtieBase)
    {A B : SType G} (M : STerm [A] B) :
    simRel semG αW αC simBase bowtieBase (.arr A B)
      (((STerm.lam M).dialW αW αC).ren (nilPRen (Δ := Δ₀))) (evalSTerm semG (.lam M)) ∧
    ∀ (N : PTerm Δ₀ (WType αW αC A)) (a : (bang (C := C)).obj (0 : C) ⟶ semType semG A),
      simRel semG αW αC simBase bowtieBase A N a →
      bowtieRel semG αW αC simBase bowtieBase B A
        (.app (.lam ((M.dialC αW αC .here).ren (liftRen (nilPRen (Δ := Δ₀))))) N)
        (evalSingle semG M) (dualMap (pushforwardAt (evalSingle semG M) a)) := by
  let σ₀ : ∀ {D : SType G}, Var ([] : List (SType G)) D → PTerm Δ₀ (WType αW αC D) :=
    fun x => nomatch x
  have hσ₀ : simTuple semG αW αC simBase bowtieBase σ₀ .nil := fun x => nomatch x
  constructor
  · refine simRel_congr semG αW αC rules ?_ (evalAt_nil _)
      (main_logical_relations_witness semG αW αC rules hfst (.lam M) σ₀ .nil hσ₀)
    rw [PTerm.ren_eq_subst]
    exact PTerm.subst_ext (fun x => by change Var [] _ at x; cases x) _ ▸ .refl _
  · intro N a hNa
    refine bowtieRel_congr semG αW αC rules ?_
      (by rw [varToCtxVar_here, evalSingle_eq_fixOthers semG M a])
      (by rw [varToCtxVar_here, ElemTuple.get_here, evalSingle_eq_fixOthers semG M a])
      (dial_rev_cor semG αW αC rules hfst M .here (consWSubst αW αC N σ₀) (.cons a .nil)
        (simTuple_cons semG αW αC hNa hσ₀))
    have hsub : (M.dialC αW αC .here).subst (toWSubst αW αC (consWSubst αW αC N σ₀)) =
        ((M.dialC αW αC .here).ren (liftRen (nilPRen (Δ := Δ₀)))).subst0 N := by
      rw [PTerm.subst0_def, PTerm.subst_ren]
      exact PTerm.subst_ext (fun x => by cases x with | here => rfl | there x => nomatch x) _
    rw [hsub]; exact .symm (.app_lam _ N)

end MainTheorem

/-! ### 5. Non-Vacuous Instantiation on `RelCat` -/

section RelCatNonVacuity

open scoped RelCatProdMonoidal Papers.arxiv_2410_22494

/-- Ground-type interpretation on `RelCat.{0}` sending ground tags to `(Bool : RelCat.{0})`. -/
abbrev relBoolSemG : Bool → RelCat.{0} := fun _ => (Bool : RelCat.{0})

/-- Nontrivial ground witness relation on `RelCat.{0}` (`Δ₀ = [.base true]`): requires every
element in the support of `a : !0 ⟶ (Bool : RelCat.{0})` to be `true`. -/
def relSimBase : SimBase relBoolSemG id id ([.base true] : List (PType Bool))
  | _, _, a =>
      ∀ b : Bool, ((0 : Multiset (@id (Type 0) (0 : RelCat.{0}))), b) ∈ a.rel → b = true

/-- Ground counter relation on `RelCat.{0}` paired with `relSimBase`. -/
def relBowtieBase : BowtieBase relBoolSemG id id ([.base true] : List (PType Bool))
  | _, _, _, _, _ => True

/-- The ground relations `(relSimBase, relBowtieBase)` satisfy all six rules of Figure `fig:rules`.
-/
theorem relGroundRules : GroundRules relBoolSemG id id relSimBase relBowtieBase where
  sim_eqv _ _ _ _ _ h := h; bowtie_eqv _ _ _ _ _ _ _ _ := trivial
  bowtie_zero _ _ _ := trivial; bowtie_add _ _ _ _ _ _ _ _ _ := trivial
  bowtie_bind _ _ _ _ _ _ _ _ _ _ _ := trivial; bowtie_d _ := trivial
  bowtie_eval _ _ _ _ _ _ _ _ _ := trivial

/-- `relBowtieBase` satisfies first-component irrelevance (`BowtieFstIrrel`). -/
theorem relBowtieBase_fst_irrel : BowtieFstIrrel relBoolSemG id id relBowtieBase :=
  fun _ _ _ _ _ _ _ => trivial

/-- Non-triviality witness for `relSimBase`: accepts the nonzero singleton element `{true}` and
rejects `{false}`. -/
theorem relSimBase_nontrivial :
    ∃ (a₁ a₂ : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ (@id RelCat.{0} Bool)),
      a₁ ≠ 0 ∧ relSimBase true (.var .here) a₁ ∧ ¬ relSimBase true (.var .here) a₂ := by
  refine ⟨RelCat.Hom.ofRel { pb | pb.2 = true }, RelCat.Hom.ofRel { pb | pb.2 = false },
    ?_, fun _ h => h, fun h => Bool.false_ne_true (h false rfl)⟩
  intro h
  have h0 := congrArg (fun f : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶
      (@id RelCat.{0} Bool) =>
    ((0 : Multiset (@id (Type 0) (0 : RelCat.{0}))), true) ∈ f.rel) h
  exact (relHom_zero_rel.{0} (0 : Multiset (@id (Type 0) (0 : RelCat.{0}))) true).mp (h0.mp rfl)

private theorem rel_fun_sim :
    let aFun : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶
        semType relBoolSemG (.arr (.base true) (.base true)) :=
      RelCat.Hom.ofRel { mp | mp.2 = (({true} : Multiset Bool), true) }
    let wFun : PTerm ([.base true] : List (PType Bool))
        (WType id id (.arr (.base true) (.base true))) :=
      .pair (.lam (.var .here)) (.lam (.ret (.snd (.var .here))))
    aFun ≠ 0 ∧
      simRel relBoolSemG id id relSimBase relBowtieBase
        (.arr (.base true) (.base true)) wFun aFun := by
  intro aFun wFun
  refine ⟨fun h => (relHom_zero_rel.{0} _ _).mp
    ((congrArg (fun f => ((0 : Multiset (@id (Type 0) (0 : RelCat.{0}))),
      (({true} : Multiset Bool), true)) ∈ f.rel) h).mp rfl), ?_⟩
  rw [simRel_arr]; intro H e _
  refine ⟨(simRel_base ..).mpr fun b hb => ?_, (bowtieRel_base ..).mpr trivial⟩
  rw [coKlRestr_def, restr_def] at hb
  rcases hb with ⟨⟨⟨⟨⟩⟩, _⟩, _, ⟨_, _⟩, ⟨_, _⟩, hunc⟩
  rw [relCat_uncurry_rel] at hunc; exact congrArg Prod.snd hunc

/-- Concrete non-vacuous instantiation of `main_logical_relations` on `RelCat.{0}` with the
double-application term `M = x (x y)` and nonzero inputs supported on `true`. -/
theorem rel_main_logical_relations_witness :
    let B0 : SType Bool := .base true
    let Arr : SType Bool := .arr B0 B0
    let M : STerm [Arr, B0] B0 := .app (.var .here) (.app (.var .here) (.var (.there .here)))
    let aFun : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ semType relBoolSemG Arr :=
      RelCat.Hom.ofRel { mp | mp.2 = (({true} : Multiset Bool), true) }
    let aVal : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ semType relBoolSemG B0 :=
      RelCat.Hom.ofRel { mb | mb.2 = true }
    let σ : ∀ {A : SType Bool}, Var [Arr, B0] A →
        PTerm ([.base true] : List (PType Bool)) (WType id id A) := fun
      | .here => .pair (.lam (.var .here)) (.lam (.ret (.snd (.var .here))))
      | .there .here => .var .here
    aFun ≠ 0 ∧ aVal ≠ 0 ∧
      simRel relBoolSemG id id relSimBase relBowtieBase B0
        ((M.dialW id id).subst (toWSubst id id σ))
        (evalAt (evalSTerm relBoolSemG M) (.cons aFun (.cons aVal .nil))) := by
  intro B0 Arr M aFun aVal σ
  have hValNe : aVal ≠ 0 := fun h => (relHom_zero_rel.{0} _ _).mp
    ((congrArg (fun f => ((0 : Multiset (@id (Type 0) (0 : RelCat.{0}))), true) ∈ f.rel) h).mp rfl)
  have hσ : simTuple relBoolSemG id id relSimBase relBowtieBase σ
      (.cons aFun (.cons aVal .nil)) := by
    intro A x; cases x with
    | here => rw [varToCtxVar_here, ElemTuple.get_here]; exact rel_fun_sim.2
    | there x => cases x with
      | here =>
        rw [varToCtxVar_there, varToCtxVar_here, ElemTuple.get_there, ElemTuple.get_here]
        exact (simRel_base ..).mpr fun _ h => h
      | there x => nomatch x
  exact ⟨rel_fun_sim.1, hValNe, main_logical_relations_witness relBoolSemG id id
    relGroundRules relBowtieBase_fst_irrel M σ (.cons aFun (.cons aVal .nil)) hσ⟩

/-- Non-vacuous witness of parameterized Remark 2.8 (`dial_rev_single_var_ctx`) on `RelCat.{0}`
in context `Δ₀ = [.base true]` with `M = λ y. x (x y) : STerm [Arr] Arr` and nonzero `aFun`. -/
theorem rel_dial_rev_single_var_witness :
    let B0 : SType Bool := .base true
    let Arr : SType Bool := .arr B0 B0
    let M : STerm [Arr] Arr := .lam (.app (.var (.there .here)) (.app (.var (.there .here))
      (.var .here)))
    let aFun : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ semType relBoolSemG Arr :=
      RelCat.Hom.ofRel { mp | mp.2 = (({true} : Multiset Bool), true) }
    let N : PTerm ([.base true] : List (PType Bool)) (WType id id Arr) :=
      .pair (.lam (.var .here)) (.lam (.ret (.snd (.var .here))))
    aFun ≠ 0 ∧
      simRel relBoolSemG id id relSimBase relBowtieBase (.arr Arr Arr)
        (((STerm.lam M).dialW id id).ren nilPRen) (evalSTerm relBoolSemG (.lam M)) ∧
      bowtieRel relBoolSemG id id relSimBase relBowtieBase Arr Arr
        (.app (.lam ((M.dialC id id .here).ren (liftRen nilPRen))) N)
        (evalSingle relBoolSemG M) (dualMap (pushforwardAt (evalSingle relBoolSemG M) aFun)) :=
  let h := dial_rev_single_var_ctx relBoolSemG id id relGroundRules relBowtieBase_fst_irrel
    (.lam (.app (.var (.there .here)) (.app (.var (.there .here)) (.var .here))))
  ⟨rel_fun_sim.1, h.1, h.2 _ _ rel_fun_sim.2⟩

end RelCatNonVacuity

end Papers.arxiv_2410_22494
