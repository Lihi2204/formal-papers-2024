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

public import Papers.arxiv_2410_22494.LogicalRelations

/-!
# Proposition 2.10: Equivalence with the Differential λ-Calculus Logical Relations

This module formalizes **Proposition 2.10** (`prop:Pm_to_me`, Figure `fig:PM_to_me`, and the
appendix proof on `main.tex` lines 1109–1112) of Davide Barbarossa,
*An excursion into Dialectica and Differentiation* (`arXiv:2410.22494`):

* **Section 1**: Syntax and categorical semantics of the simply typed differential λ-calculus
  $\mathrm{ST}\partial\lambda\mathrm{C}$ (`DTerm`, `DLinTerm`, `evalDTerm`, `evalDLin`) in the
  coKleisli category $\mathcal{C}_!$ of a classical DiLL category $\mathcal{C}$, together with the
  semantic substitution theorem (`evalDTerm_toDTerm_subst`) linking syntactic substitution and
  pushforwards (`fixDTerm`) to `evalAt`, `fixOthers`, and `pushforwardAt`.
* **Section 2**: Kerjean–Pédrot [Def. 4.8] syntactic logical relations `kpSimRel`
  ($\overset{\partial\lambda}{\sim}_B$) and `kpBowtieRel`
  ($\overset{\partial\lambda_A}{\bowtie}_B$), full completeness (`FullComplete`), the four ground
  comparison rules of Figure `fig:PM_to_me` (`PMToMeGroundRules`), and **Proposition 2.10 (Part
  1)** (`pm_to_me_lift`, `pm_to_me_rule1`–`pm_to_me_rule4`): lifting all four rules to every
  simple type $B$ by mutual induction on $B$.
* **Section 3**: **Proposition 2.10 (Part 2, "Moreover")**: equivalence between Theorem 2.6
  (`main_logical_relations`) and Kerjean–Pédrot [Theorem 4.10] (`KPTheorem410`) via lifted rules
  `(1)`–`(4)` (`kpTheorem410_of_main`, `kpTheorem410_witness_of_main`,
  `kpTheorem410_counter_of_main`, `kpTheorem410_counter_cor_of_main`,
  `main_witness_of_kpTheorem410`, `dial_rev_cor_of_kpTheorem410`, `main_counter_of_kpTheorem410`).
* **Section 4**: Non-vacuous concrete instantiation of Proposition 2.10 on `RelCat.{0}` with
  ground object `⟨Bool⟩` (`rel_pm_to_me_witness`).
* **Section 5**: Direct counterexamples in `RelCat.{0}` without `BowtieFstIrrel` under all
  rules of `GroundRules`: to Theorem 2.6(2) & Corollary 2.7
  (`main_logical_relations_counterexample`), to Theorem 2.6(1)
  (`main_logical_relations_part1_counterexample`), and to parameterized Remark 2.8
  (`dial_rev_single_var_ctx_counterexample`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22494

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ClassicalDiLLCategory
open scoped ZeroObject

universe u v w₁ w₂ w₃ w₄

/-! ### 1. Syntax and Categorical Semantics of `ST∂λC` -/

section DiffLambdaSyntax

/-- Terms of the simply typed differential λ-calculus $\mathrm{ST}\partial\lambda\mathrm{C}$
with a signature `Const` of typed constants (Section 2.2, Proposition 2.10). -/
inductive DTerm {G : Type w₁} (Const : SType G → Type w₃) :
    List (SType G) → SType G → Type (max w₁ w₃) where
  | var {Γ : List (SType G)} {A : SType G} : Var Γ A → DTerm Const Γ A
  | const {Γ : List (SType G)} {A : SType G} : Const A → DTerm Const Γ A
  | lam {Γ : List (SType G)} {A B : SType G} : DTerm Const (A :: Γ) B → DTerm Const Γ (.arr A B)
  | app {Γ : List (SType G)} {A B : SType G} :
      DTerm Const Γ (.arr A B) → DTerm Const Γ A → DTerm Const Γ B
  | zero {Γ : List (SType G)} {A : SType G} : DTerm Const Γ A
  | add {Γ : List (SType G)} {A : SType G} : DTerm Const Γ A → DTerm Const Γ A → DTerm Const Γ A
  | dapp {Γ : List (SType G)} {A B : SType G} :
      DTerm Const Γ (.arr A B) → DTerm Const Γ A → DTerm Const Γ (.arr A B)

/-- Canonical embedding of simply typed λ-terms `STerm` into `DTerm`. -/
def STerm.toDTerm {G : Type w₁} {Const : SType G → Type w₃} :
    ∀ {Γ : List (SType G)} {A : SType G}, STerm Γ A → DTerm Const Γ A
  | _, _, .var x => .var x
  | _, _, .lam M => .lam M.toDTerm
  | _, _, .app P Q => .app P.toDTerm Q.toDTerm

@[simp] theorem STerm.toDTerm_var {G : Type w₁} {Const : SType G → Type w₃} {Γ : List (SType G)}
    {A : SType G} (x : Var Γ A) : (STerm.var x).toDTerm (Const := Const) = .var x := by rfl

@[simp] theorem STerm.toDTerm_lam {G : Type w₁} {Const : SType G → Type w₃} {Γ : List (SType G)}
    {A B : SType G} (M : STerm (A :: Γ) B) : (STerm.lam M).toDTerm (Const := Const) =
      .lam M.toDTerm := by rfl

@[simp] theorem STerm.toDTerm_app {G : Type w₁} {Const : SType G → Type w₃} {Γ : List (SType G)}
    {A B : SType G} (P : STerm Γ (.arr A B)) (Q : STerm Γ A) :
    (STerm.app P Q).toDTerm (Const := Const) = .app P.toDTerm Q.toDTerm := by rfl

/-- Context renaming for `DTerm`. -/
def DTerm.ren {G : Type w₁} {Const : SType G → Type w₃} :
    ∀ {Γ Δ : List (SType G)} {A : SType G}, Ren Γ Δ → DTerm Const Γ A → DTerm Const Δ A
  | _, _, _, ρ, .var x => .var (ρ x)
  | _, _, _, _, .const c => .const c
  | _, _, _, ρ, .lam M => .lam (M.ren (liftRen ρ))
  | _, _, _, ρ, .app P Q => .app (P.ren ρ) (Q.ren ρ)
  | _, _, _, _, .zero => .zero
  | _, _, _, ρ, .add P Q => .add (P.ren ρ) (Q.ren ρ)
  | _, _, _, ρ, .dapp P U => .dapp (P.ren ρ) (U.ren ρ)

/-- Single-step context weakening for `DTerm`. -/
def DTerm.wk {G : Type w₁} {Const : SType G → Type w₃} {Γ : List (SType G)} {A B : SType G}
    (M : DTerm Const Γ A) : DTerm Const (B :: Γ) A := M.ren .there

/-- Context substitution for `DTerm`. -/
abbrev DSubst {G : Type w₁} (Const : SType G → Type w₃) (Γ Δ : List (SType G)) :=
  ∀ {A : SType G}, Var Γ A → DTerm Const Δ A

/-- Lift a `DTerm` substitution under a binder. -/
def liftDSubst {G : Type w₁} {Const : SType G → Type w₃} {Γ Δ : List (SType G)} {E : SType G}
    (σ : DSubst Const Γ Δ) : DSubst Const (E :: Γ) (E :: Δ)
  | _, .here => .var .here
  | _, .there x => (σ x).wk

/-- Apply a substitution to a `DTerm`. -/
def DTerm.subst {G : Type w₁} {Const : SType G → Type w₃} :
    ∀ {Γ Δ : List (SType G)} {A : SType G}, DSubst Const Γ Δ → DTerm Const Γ A → DTerm Const Δ A
  | _, _, _, σ, .var x => σ x
  | _, _, _, _, .const c => .const c
  | _, _, _, σ, .lam M => .lam (M.subst (liftDSubst σ))
  | _, _, _, σ, .app P Q => .app (P.subst σ) (Q.subst σ)
  | _, _, _, _, .zero => .zero
  | _, _, _, σ, .add P Q => .add (P.subst σ) (Q.subst σ)
  | _, _, _, σ, .dapp P U => .dapp (P.subst σ) (U.subst σ)

@[simp] theorem DTerm.subst_var {G : Type w₁} {Const : SType G → Type w₃} {Γ Δ : List (SType G)}
    {A : SType G} (σ : DSubst Const Γ Δ) (x : Var Γ A) : (DTerm.var x).subst σ = σ x := by rfl

@[simp] theorem DTerm.subst_lam {G : Type w₁} {Const : SType G → Type w₃} {Γ Δ : List (SType G)}
    {A B : SType G} (σ : DSubst Const Γ Δ) (M : DTerm Const (A :: Γ) B) :
    (DTerm.lam M).subst σ = .lam (M.subst (liftDSubst σ)) := by rfl

@[simp] theorem DTerm.subst_app {G : Type w₁} {Const : SType G → Type w₃} {Γ Δ : List (SType G)}
    {A B : SType G} (σ : DSubst Const Γ Δ) (P : DTerm Const Γ (.arr A B)) (Q : DTerm Const Γ A) :
    (DTerm.app P Q).subst σ = .app (P.subst σ) (Q.subst σ) := by rfl

/-- Tuple of closed `ST∂λC` terms matching a typing context `Γ`. -/
inductive DTermTuple {G : Type w₁} (Const : SType G → Type w₃) :
    List (SType G) → Type (max w₁ w₃) where
  | nil : DTermTuple Const []
  | cons {A : SType G} {Γ : List (SType G)} (T : DTerm Const [] A) (Ts : DTermTuple Const Γ) :
      DTermTuple Const (A :: Γ)

/-- Lookup the `j`-th closed term in a `DTermTuple`. -/
def DTermTuple.get {G : Type w₁} {Const : SType G → Type w₃} :
    ∀ {Γ : List (SType G)} {A : SType G}, DTermTuple Const Γ → Var Γ A → DTerm Const [] A
  | _ :: _, _, .cons T _, .here => T
  | _ :: _, _, .cons _ Ts, .there x => Ts.get x

@[simp] theorem DTermTuple.get_here {G : Type w₁} {Const : SType G → Type w₃} {Γ : List (SType G)}
    {A : SType G} (T : DTerm Const [] A) (Ts : DTermTuple Const Γ) :
    (DTermTuple.cons T Ts).get .here = T := by rfl

@[simp] theorem DTermTuple.get_there {G : Type w₁} {Const : SType G → Type w₃} {Γ : List (SType G)}
    {A B : SType G} (T : DTerm Const [] B) (Ts : DTermTuple Const Γ) (x : Var Γ A) :
    (DTermTuple.cons T Ts).get (.there x) = Ts.get x := by rfl

/-- Closed substitution `toDSubst Ts : DSubst Const Γ []` sending each variable `i` to `Ts.get i`.
-/
def toDSubst {G : Type w₁} {Const : SType G → Type w₃} {Γ : List (SType G)}
    (Ts : DTermTuple Const Γ) : DSubst Const Γ [] := fun x => Ts.get x

/-- Substitution fixing every context variable except `j` to `Ts`, while leaving `j` bound as
variable `0` in `[A]`. -/
def fixDSubst {G : Type w₁} {Const : SType G → Type w₃} {Γ : List (SType G)} {A : SType G} :
    DTermTuple Const Γ → Var Γ A → DSubst Const Γ [A]
  | .cons _ _, .here, _, .here => .var .here
  | .cons _ Ts, .here, _, .there x => (Ts.get x).wk
  | .cons T _, .there _, _, .here => T.wk
  | .cons _ Ts, .there j, _, .there x => fixDSubst Ts j x

/-- Closed function term `λ x_j. M{T^j/x^j} : A → B` obtained by fixing every context variable of
`M : STerm Γ B` except `j : Var Γ A` to `Ts`. -/
def fixDTerm {G : Type w₁} {Const : SType G → Type w₃} {Γ : List (SType G)} {A B : SType G}
    (M : STerm Γ B) (Ts : DTermTuple Const Γ) (j : Var Γ A) : DTerm Const [] (.arr A B) :=
  .lam (M.toDTerm.subst (fixDSubst Ts j))

/-- Linear `ST∂λC` terms $x : A \vdash_{\mathrm{lin}} S : B$ representing linear arrows
$A \multimap B$ in $\mathcal{C}$, including the syntactic pushforward
`pushfwd P T` ($\lambda v.\, D[P, v]\, T$ from `main.tex` line 131). -/
inductive DLinTerm {G : Type w₁} (Const : SType G → Type w₃)
    (LinConst : SType G → SType G → Type w₄) : SType G → SType G → Type (max w₁ w₃ w₄) where
  | id {A : SType G} : DLinTerm Const LinConst A A
  | const {A B : SType G} : LinConst A B → DLinTerm Const LinConst A B
  | zero {A B : SType G} : DLinTerm Const LinConst A B
  | add {A B : SType G} :
      DLinTerm Const LinConst A B → DLinTerm Const LinConst A B → DLinTerm Const LinConst A B
  | comp {A B D : SType G} :
      DLinTerm Const LinConst A B → DLinTerm Const LinConst B D → DLinTerm Const LinConst A D
  | app {A E F : SType G} :
      DLinTerm Const LinConst A (.arr E F) → DTerm Const [] E → DLinTerm Const LinConst A F
  | pushfwd {E F : SType G} :
      DTerm Const [] (.arr E F) → DTerm Const [] E → DLinTerm Const LinConst E F

end DiffLambdaSyntax

section DiffLambdaSemantics

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C]

variable {G : Type w₁} {Const : SType G → Type w₃} {LinConst : SType G → SType G → Type w₄}
  (semG : G → C)
  (semC : ∀ {A : SType G}, Const A → ((bang (C := C)).obj (0 : C) ⟶ semType semG A))
  (semLC : ∀ {A B : SType G}, LinConst A B → (semType semG A ⟶ semType semG B))

/-- Categorical differential application in `CoKl C`: given `p : !Γ ⟶ (!A ⊸ B)` and `u : !Γ ⟶ A`,
produces the directional derivative morphism `!Γ ⟶ (!A ⊸ B)`. -/
def evalDApp {Γ : List C} {A B : C} (p : (bang (C := C)).obj (ctxObj Γ) ⟶
      ((bang (C := C)).obj A ⟶[C] B)) (u : (bang (C := C)).obj (ctxObj Γ) ⟶ A) :
    (bang (C := C)).obj (ctxObj Γ) ⟶ ((bang (C := C)).obj A ⟶[C] B) :=
  MonoidalClosed.curry <| (𝟙 ((bang (C := C)).obj A) ⊗ₘ ctr (ctxObj Γ)) ≫
    (𝟙 ((bang (C := C)).obj A) ⊗ₘ (u ⊗ₘ 𝟙 ((bang (C := C)).obj (ctxObj Γ)))) ≫
    (α_ ((bang (C := C)).obj A) A ((bang (C := C)).obj (ctxObj Γ))).inv ≫
    ((β_ ((bang (C := C)).obj A) A).hom ⊗ₘ 𝟙 ((bang (C := C)).obj (ctxObj Γ))) ≫
    (derivingTrans A ⊗ₘ 𝟙 ((bang (C := C)).obj (ctxObj Γ))) ≫ MonoidalClosed.uncurry p

/-- Canonical interpretation $\llbracket \Gamma \vdash_{\mathrm{ST}\partial\lambda\mathrm{C}} S : B
\rrbracket : !(\mathrm{ctxObj}\,\Gamma) \to B$ of `ST∂λC` terms in `CoKl C`. -/
def evalDTerm : ∀ {Γ : List (SType G)} {B : SType G},
      DTerm Const Γ B → ((bang (C := C)).obj (ctxObj (semCtx semG Γ)) ⟶ semType semG B)
  | _, _, .var x => ctxProj (varToCtxVar semG x)
  | Γ, _, .const c => wkn (ctxObj (semCtx semG Γ)) ≫ (seelyUnit (C := C)).hom ≫ semC c
  | _, _, .lam M => ctxLam (evalDTerm M)
  | _, _, .app P Q => evalApp (evalDTerm P) (evalDTerm Q)
  | _, _, .zero => 0
  | _, _, .add P Q => evalDTerm P + evalDTerm Q
  | _, _, .dapp P U => evalDApp (evalDTerm P) (evalDTerm U)

@[simp] theorem evalDTerm_var {Γ : List (SType G)} {A : SType G} (x : Var Γ A) :
    evalDTerm semG semC (.var x) = ctxProj (varToCtxVar semG x) := by rw [evalDTerm]

@[simp] theorem evalDTerm_const_nil {A : SType G} (c : Const A) :
    evalDTerm semG semC (Γ := []) (.const c) = semC c :=
  wkn_zero_comp_seelyUnit_hom_assoc (semC c)

@[simp] theorem evalDTerm_lam {Γ : List (SType G)} {A B : SType G} (M : DTerm Const (A :: Γ) B) :
    evalDTerm semG semC (.lam M) = ctxLam (evalDTerm semG semC M) := by rw [evalDTerm]

@[simp] theorem evalDTerm_app {Γ : List (SType G)} {A B : SType G} (P : DTerm Const Γ (.arr A B))
    (Q : DTerm Const Γ A) : evalDTerm semG semC (.app P Q) =
      evalApp (evalDTerm semG semC P) (evalDTerm semG semC Q) := by rw [evalDTerm]

@[simp] theorem evalDTerm_zero {Γ : List (SType G)} {A : SType G} :
    evalDTerm semG semC (Γ := Γ) (.zero : DTerm Const Γ A) = 0 := by rw [evalDTerm]

@[simp] theorem evalDTerm_add {Γ : List (SType G)} {A : SType G} (P Q : DTerm Const Γ A) :
    evalDTerm semG semC (.add P Q) = evalDTerm semG semC P + evalDTerm semG semC Q := by
  rw [evalDTerm]

/-- `evalDTerm` agrees with `evalSTerm` on the `STLC` fragment. -/
@[simp] theorem evalDTerm_toDTerm {Γ : List (SType G)} {B : SType G} (M : STerm Γ B) :
    evalDTerm semG semC (M.toDTerm (Const := Const)) = evalSTerm semG M := by
  induction M with | var _ => simp | lam _ ih => simp [ih] | app _ _ ihP ihQ => simp [ihP, ihQ]

/-- On closed terms, `ST∂λC` application interprets as coKleisli restriction `coKlRestr`. -/
theorem evalDTerm_app_closed {E F : SType G} (P : DTerm Const [] (.arr E F))
    (Q : DTerm Const [] E) : evalDTerm semG semC (.app P Q) =
      coKlRestr (evalDTerm semG semC P) (evalDTerm semG semC Q) := by
  simpa [evalAt_nil] using evalAt_evalApp (evalDTerm semG semC P) (evalDTerm semG semC Q) .nil

/-- Linear interpretation $\llbracket x : A \vdash_{\mathrm{lin}} S : B \rrbracket : A \multimap B$
in $\mathcal{C}$ of linear `ST∂λC` terms. -/
def evalDLin : ∀ {A B : SType G}, DLinTerm Const LinConst A B → (semType semG A ⟶ semType semG B)
  | _, _, .id => 𝟙 _
  | _, _, .const c => semLC c
  | _, _, .zero => 0
  | _, _, .add S₁ S₂ => evalDLin S₁ + evalDLin S₂
  | _, _, .comp S₁ S₂ => evalDLin S₁ ≫ evalDLin S₂
  | _, _, .app S T => restr (evalDLin S) (bangPt (evalDTerm semG semC T))
  | _, _, .pushfwd P T => pushforwardAt (uncurryElem (evalDTerm semG semC P))
      (evalDTerm semG semC T)

@[simp] theorem evalDLin_id {A : SType G} : evalDLin semG semC semLC
    (.id : DLinTerm Const LinConst A A) = 𝟙 (semType semG A) := by rw [evalDLin]

@[simp] theorem evalDLin_const {A B : SType G} (c : LinConst A B) :
    evalDLin semG semC semLC (.const c) = semLC c := by rw [evalDLin]

@[simp] theorem evalDLin_zero {A B : SType G} :
    evalDLin semG semC semLC (.zero : DLinTerm Const LinConst A B) = 0 := by rw [evalDLin]

@[simp] theorem evalDLin_add {A B : SType G} (S₁ S₂ : DLinTerm Const LinConst A B) :
    evalDLin semG semC semLC (.add S₁ S₂) =
      evalDLin semG semC semLC S₁ + evalDLin semG semC semLC S₂ := by rw [evalDLin]

@[simp] theorem evalDLin_comp {A B D : SType G} (S₁ : DLinTerm Const LinConst A B)
    (S₂ : DLinTerm Const LinConst B D) : evalDLin semG semC semLC (.comp S₁ S₂) =
      evalDLin semG semC semLC S₁ ≫ evalDLin semG semC semLC S₂ := by rw [evalDLin]

@[simp] theorem evalDLin_app {A E F : SType G} (S : DLinTerm Const LinConst A (.arr E F))
    (T : DTerm Const [] E) : evalDLin semG semC semLC (.app S T) =
      restr (evalDLin semG semC semLC S) (bangPt (evalDTerm semG semC T)) := by rw [evalDLin]

@[simp] theorem evalDLin_pushfwd {E F : SType G} (P : DTerm Const [] (.arr E F))
    (T : DTerm Const [] E) : evalDLin semG semC semLC (.pushfwd P T) = pushforwardAt
      (uncurryElem (evalDTerm semG semC P)) (evalDTerm semG semC T) := by rw [evalDLin]

/-- Evaluate a tuple of closed `DTerm`s into a categorical `ElemTuple`. -/
def evalDTermTuple : ∀ {Γ : List (SType G)}, DTermTuple Const Γ → ElemTuple (semCtx semG Γ)
  | [], .nil => .nil
  | _ :: _, .cons T Ts => .cons (evalDTerm semG semC T) (evalDTermTuple Ts)

@[simp] theorem evalDTermTuple_get {Γ : List (SType G)} {A : SType G}
    (Ts : DTermTuple Const Γ) (x : Var Γ A) :
    (evalDTermTuple semG semC Ts).get (varToCtxVar semG x) = evalDTerm semG semC (Ts.get x) := by
  induction x with
  | here => cases Ts; simp only [evalDTermTuple, varToCtxVar_here, ElemTuple.get_here,
      DTermTuple.get_here]
  | there x ih => cases Ts with | cons _ Ts =>
      simp only [evalDTermTuple, varToCtxVar_there, ElemTuple.get_there, DTermTuple.get_there]
      exact ih Ts

/-- Linear morphism `ctxObj (semCtx semG Δ) ⟶ ctxObj (semCtx semG Γ)` induced by a renaming. -/
private def ctxRenLin :
    ∀ {Γ Δ : List (SType G)}, Ren Γ Δ → (ctxObj (semCtx semG Δ) ⟶ ctxObj (semCtx semG Γ))
  | [], _, _ => 0
  | _ :: _, _, ρ => biprod.lift (ctxProjLin (varToCtxVar semG (ρ .here)))
      (ctxRenLin fun x => ρ (.there x))

private theorem ctxRenLin_comp_ctxProjLin {Γ Δ : List (SType G)} {A : SType G} (ρ : Ren Γ Δ)
    (x : Var Γ A) : ctxRenLin semG ρ ≫ ctxProjLin (varToCtxVar semG x) =
      ctxProjLin (varToCtxVar semG (ρ x)) := by
  induction x with
  | here => simp [ctxRenLin]
  | there _ ih =>
    simp only [ctxRenLin, varToCtxVar_there, ctxProjLin_there, biprod.lift_snd_assoc, ih]

private theorem liftRen_here_eq {α : Type w₁} {Γ Δ : List α} {A : α} (ρ : Ren Γ Δ) :
    liftRen (A := A) ρ .here = .here := rfl

private theorem liftRen_there_eq {α : Type w₁} {Γ Δ : List α} {A B : α} (ρ : Ren Γ Δ)
    (x : Var Γ B) : liftRen (A := A) ρ (.there x) = .there (ρ x) := rfl

private theorem ctxRenLin_lift {Γ Δ : List (SType G)} {E : SType G} (ρ : Ren Γ Δ) :
    ctxRenLin semG (liftRen (A := E) ρ) = biprod.map (𝟙 (semType semG E)) (ctxRenLin semG ρ) := by
  apply biprod.hom_ext
  · simp [ctxRenLin, liftRen_here_eq]
  · simp only [ctxRenLin, biprod.lift_snd, biprod.map_snd]
    induction Γ with
    | nil => simp [ctxRenLin]
    | cons _ _ ih => apply biprod.hom_ext <;> first | (simp [ctxRenLin, liftRen_there_eq]; done) |
        (simp only [ctxRenLin, liftRen_there_eq, biprod.lift_snd, Category.assoc]; exact ih _)

private theorem bang_map_ctxRenLin_evalDApp {Γ Δ : List (SType G)} {A B : SType G} (ρ : Ren Γ Δ)
    (p : (bang (C := C)).obj (ctxObj (semCtx semG Γ)) ⟶
      ((bang (C := C)).obj (semType semG A) ⟶[C] semType semG B))
    (u : (bang (C := C)).obj (ctxObj (semCtx semG Γ)) ⟶ semType semG A) :
    (bang (C := C)).map (ctxRenLin semG ρ) ≫ evalDApp p u =
      evalDApp ((bang (C := C)).map (ctxRenLin semG ρ) ≫ p)
        ((bang (C := C)).map (ctxRenLin semG ρ) ≫ u) := by
  let f := (bang (C := C)).map (ctxRenLin semG ρ); let bangA := (bang (C := C)).obj (semType semG A)
  rw [evalDApp, evalDApp, ← MonoidalClosed.curry_natural_left]; congr 1
  have hctr : f ≫ ctr (ctxObj (semCtx semG Γ)) = ctr (ctxObj (semCtx semG Δ)) ≫ (f ⊗ₘ f) := by
    dsimp only [f]; rw [← prom_d_comp, prom_ctr, prom_d_comp]
  have h1 : (𝟙 bangA ⊗ₘ f) ≫ (𝟙 bangA ⊗ₘ ctr (ctxObj (semCtx semG Γ))) = (𝟙 bangA ⊗ₘ
      ctr (ctxObj (semCtx semG Δ))) ≫ (𝟙 bangA ⊗ₘ (f ⊗ₘ f)) := by
    simp only [tensorHom_comp_tensorHom, Category.id_comp, hctr]
  have h2 : (𝟙 bangA ⊗ₘ (f ⊗ₘ f)) ≫ (𝟙 bangA ⊗ₘ (u ⊗ₘ 𝟙 ((bang (C := C)).obj
      (ctxObj (semCtx semG Γ))))) = (𝟙 bangA ⊗ₘ ((f ≫ u) ⊗ₘ 𝟙 _)) ≫ (𝟙 bangA ⊗ₘ
      (𝟙 (semType semG A) ⊗ₘ f)) := by
    simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have h3 : (𝟙 bangA ⊗ₘ (𝟙 (semType semG A) ⊗ₘ f)) ≫
      (α_ bangA (semType semG A) ((bang (C := C)).obj (ctxObj (semCtx semG Γ)))).inv =
      (α_ bangA (semType semG A) ((bang (C := C)).obj (ctxObj (semCtx semG Δ)))).inv ≫
        (𝟙 (bangA ⊗ semType semG A) ⊗ₘ f) := by simp [id_tensorHom]
  have h4a : (𝟙 (bangA ⊗ semType semG A) ⊗ₘ f) ≫ ((β_ bangA (semType semG A)).hom ⊗ₘ 𝟙 _) =
      ((β_ bangA (semType semG A)).hom ⊗ₘ 𝟙 _) ≫ (𝟙 (semType semG A ⊗ bangA) ⊗ₘ f) := by
    simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have h4b : (𝟙 (semType semG A ⊗ bangA) ⊗ₘ f) ≫ (derivingTrans (semType semG A) ⊗ₘ 𝟙 _) =
      (derivingTrans (semType semG A) ⊗ₘ 𝟙 _) ≫ (𝟙 bangA ⊗ₘ f) := by
    dsimp only [bangA]; simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [← id_tensorHom, ← Category.assoc, h1, Category.assoc, ← Category.assoc (𝟙 bangA ⊗ₘ (f ⊗ₘ f)),
    h2, Category.assoc, ← Category.assoc (𝟙 bangA ⊗ₘ (𝟙 _ ⊗ₘ f)), h3, Category.assoc,
    ← Category.assoc (𝟙 (bangA ⊗ semType semG A) ⊗ₘ f), h4a, Category.assoc,
    ← Category.assoc (𝟙 (semType semG A ⊗ bangA) ⊗ₘ f), h4b, Category.assoc,
    MonoidalClosed.uncurry_natural_left, ← id_tensorHom]

private theorem evalDTerm_ren {Γ Δ : List (SType G)} {B : SType G} (ρ : Ren Γ Δ)
    (M : DTerm Const Γ B) : evalDTerm semG semC (M.ren ρ) =
      (bang (C := C)).map (ctxRenLin semG ρ) ≫ evalDTerm semG semC M := by
  induction M generalizing Δ with
  | var x =>
    simp only [DTerm.ren, evalDTerm_var, ctxProj_def]; rw [← Category.assoc,
      (bang (C := C)).ε.naturality (ctxRenLin semG ρ), Functor.id_map, Category.assoc,
      ctxRenLin_comp_ctxProjLin]
  | const c =>
    change wkn _ ≫ (seelyUnit (C := C)).hom ≫ semC c =
      (bang (C := C)).map (ctxRenLin semG ρ) ≫ wkn _ ≫ (seelyUnit (C := C)).hom ≫ semC c
    rw [← Category.assoc ((bang (C := C)).map _), wkn_natural]
  | lam M ih =>
    simp only [DTerm.ren, evalDTerm_lam, ctxLam_def]
    rw [ih (liftRen ρ), ctxRenLin_lift, ← MonoidalClosed.curry_natural_left]; congr 1
    rw [← Category.assoc, ← id_tensorHom, show (𝟙 ((bang (C := C)).obj (semType semG _)) ⊗ₘ
        (bang (C := C)).map (ctxRenLin semG ρ)) = ((bang (C := C)).map (𝟙 (semType semG _)) ⊗ₘ
        (bang (C := C)).map (ctxRenLin semG ρ)) by rw [(bang (C := C)).toFunctor.map_id],
      ← Category.assoc ((bang (C := C)).map _ ⊗ₘ _), seelyIso_natural]
  | app P Q ihP ihQ =>
    simp only [DTerm.ren, evalDTerm_app, evalApp_def, ihP ρ, ihQ ρ]
    rw [← prom_d_comp, prom_ctr_assoc, tensorHom_comp_tensorHom_assoc, prom_comp_prom, prom_d_comp]
  | zero => exact (Limits.comp_zero).symm
  | add P Q ihP ihQ => simp only [DTerm.ren, evalDTerm_add, ihP ρ, ihQ ρ, CMonEnriched.comp_add]
  | dapp P U ihP ihU =>
    change evalDApp _ _ = (bang (C := C)).map (ctxRenLin semG ρ) ≫ evalDApp _ _
    rw [ihP ρ, ihU ρ, bang_map_ctxRenLin_evalDApp]

private theorem ctxRenLin_comp_there {Γ Δ : List (SType G)} {E : SType G} (ρ : Ren Γ Δ) :
    ctxRenLin semG (fun {A} (x : Var Γ A) => Var.there (B := E) (ρ x)) =
      biprod.snd ≫ ctxRenLin semG ρ := by
  induction Γ with
  | nil => exact @Subsingleton.elim (ctxObj (semCtx semG (E :: Δ)) ⟶ (0 : C)) inferInstance _ _
  | cons _ _ ih => apply biprod.hom_ext <;> first | (simp [ctxRenLin]; done) |
      (simp only [ctxRenLin, biprod.lift_snd, Category.assoc]; exact ih _)

private theorem ctxRenLin_id {Γ : List (SType G)} :
    ctxRenLin semG (fun {A} (x : Var Γ A) => x) = 𝟙 (ctxObj (semCtx semG Γ)) := by
  induction Γ with
  | nil => exact @Subsingleton.elim ((0 : C) ⟶ (0 : C)) inferInstance _ _
  | cons _ _ ih => apply biprod.hom_ext <;> first | (simp [ctxRenLin]; done) |
      (simp only [ctxRenLin, biprod.lift_snd, Category.id_comp]; exact
        (ctxRenLin_comp_there semG fun x => x).trans (by rw [ih, Category.comp_id]))

private theorem evalDTerm_wk {Γ : List (SType G)} {A E : SType G} (M : DTerm Const Γ A) :
    evalDTerm semG semC (M.wk (B := E)) = (bang (C := C)).map (biprod.snd (X := semType semG E)
      (Y := ctxObj (semCtx semG Γ))) ≫ evalDTerm semG semC M := by
  rw [DTerm.wk, evalDTerm_ren]; congr 2
  exact (ctxRenLin_comp_there semG fun x => x).trans (by rw [ctxRenLin_id, Category.comp_id])

/-- CoKleisli morphism `!(ctxObj (semCtx semG Δ)) ⟶ ctxObj (semCtx semG Γ)` interpreting a
`DTerm` substitution `σ : DSubst Const Γ Δ`. -/
def evalDSubst : ∀ {Γ Δ : List (SType G)}, DSubst Const Γ Δ →
      ((bang (C := C)).obj (ctxObj (semCtx semG Δ)) ⟶ ctxObj (semCtx semG Γ))
  | [], _, _ => 0
  | _ :: _, _, σ => biprod.lift (evalDTerm semG semC (σ .here)) (evalDSubst fun x => σ (.there x))

private theorem evalDSubst_ext {Γ Δ : List (SType G)} {σ₁ σ₂ : DSubst Const Γ Δ}
    (h : ∀ {A : SType G} (x : Var Γ A), σ₁ x = σ₂ x) :
    evalDSubst semG semC σ₁ = evalDSubst semG semC σ₂ :=
  congrArg (evalDSubst semG semC) (funext fun _ => funext fun x => h x)

private theorem evalDSubst_comp_ctxProjLin {Γ Δ : List (SType G)} {A : SType G}
    (σ : DSubst Const Γ Δ) (x : Var Γ A) :
    evalDSubst semG semC σ ≫ ctxProjLin (varToCtxVar semG x) = evalDTerm semG semC (σ x) := by
  induction x with | here => simp [evalDSubst] | there _ ih =>
    simp only [evalDSubst, varToCtxVar_there, ctxProjLin_there, biprod.lift_snd_assoc, ih]

private theorem seelyIso_inv_eq_ctr_map (A B : C) : (seelyIso A B).inv =
    ctr (A ⊞ B) ≫ ((bang (C := C)).map biprod.fst ⊗ₘ (bang (C := C)).map biprod.snd) := by
  rw [← cancel_mono (seelyIso A B).hom, Iso.inv_hom_id, Category.assoc,
    ← prom_d_comp biprod.fst, ← prom_d_comp biprod.snd, prom_biprod_lift_eq,
    show biprod.lift (d (A ⊞ B) ≫ biprod.fst) (d (A ⊞ B) ≫ biprod.snd) = d (A ⊞ B) by
      apply biprod.hom_ext <;> simp, prom_d]

private theorem evalDSubst_lift {Γ Δ : List (SType G)} {E : SType G} (σ : DSubst Const Γ Δ) :
    prom (evalDSubst semG semC (liftDSubst (E := E) σ)) =
      (seelyIso (semType semG E) (ctxObj (semCtx semG Δ))).inv ≫
        (𝟙 ((bang (C := C)).obj (semType semG E)) ⊗ₘ prom (evalDSubst semG semC σ)) ≫
        (seelyIso (semType semG E) (ctxObj (semCtx semG Γ))).hom := by
  have htail : evalDSubst semG semC (fun {A} (x : Var Γ A) => liftDSubst (E := E) σ (.there x)) =
      (bang (C := C)).map (biprod.snd (X := semType semG E) (Y := ctxObj (semCtx semG Δ))) ≫
        evalDSubst semG semC σ := by
    induction Γ with
    | nil => simp [evalDSubst]
    | cons _ _ ih => apply biprod.hom_ext <;> first |
        (simp [evalDSubst, liftDSubst, evalDTerm_wk]; done) |
        (simp only [evalDSubst, liftDSubst, biprod.lift_snd, Category.assoc]; exact
          (evalDSubst_ext semG semC fun _ => rfl).trans (ih fun x => σ (.there x)))
  have h1 : evalDSubst semG semC (liftDSubst (E := E) σ) = biprod.lift (d (semType semG E ⊞
      ctxObj (semCtx semG Δ)) ≫ biprod.fst) ((bang (C := C)).map (biprod.snd (X := semType semG E)
      (Y := ctxObj (semCtx semG Δ))) ≫ evalDSubst semG semC σ) := by
    simp only [evalDSubst, liftDSubst, evalDTerm_var, ctxProj_def, varToCtxVar_here,
      ctxProjLin_here]; exact congrArg (biprod.lift _) htail
  rw [h1, ← prom_biprod_lift_eq, prom_d_comp (biprod.fst (X := semType semG E)
      (Y := ctxObj (semCtx semG Δ))), ← prom_d_comp (biprod.snd (X := semType semG E)
      (Y := ctxObj (semCtx semG Δ))), ← prom_comp_prom, prom_d_comp (biprod.snd
      (X := semType semG E) (Y := ctxObj (semCtx semG Δ))), seelyIso_inv_eq_ctr_map]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]; rfl

/-- Semantic substitution theorem for `STLC` terms embedded into `ST∂λC`:
$\llbracket M[\sigma] \rrbracket = \mathrm{prom}(\llbracket \sigma \rrbracket) \gg \llbracket M
\rrbracket$. -/
theorem evalDTerm_toDTerm_subst {Γ Δ : List (SType G)} {B : SType G}
    (M : STerm Γ B) (σ : DSubst Const Γ Δ) :
    evalDTerm semG semC (M.toDTerm.subst σ) = prom (evalDSubst semG semC σ) ≫ evalSTerm semG M := by
  induction M generalizing Δ with
  | var x =>
    simp only [STerm.toDTerm_var, DTerm.subst_var, evalSTerm_var, ctxProj_def]
    rw [prom_comp_d_assoc, evalDSubst_comp_ctxProjLin]
  | lam M ih =>
    simp only [STerm.toDTerm_lam, DTerm.subst_lam, evalDTerm_lam, evalSTerm_lam, ctxLam_def]
    rw [ih (liftDSubst σ), ← MonoidalClosed.curry_natural_left]; congr 1
    rw [evalDSubst_lift, ← id_tensorHom]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
  | app P Q ihP ihQ =>
    simp only [STerm.toDTerm_app, DTerm.subst_app, evalDTerm_app, evalSTerm_app, evalApp_def]
    rw [ihP σ, ihQ σ, prom_ctr_assoc, tensorHom_comp_tensorHom_assoc, prom_comp_prom]

private theorem evalDSubst_toDSubst {Γ : List (SType G)} (Ts : DTermTuple Const Γ) :
    evalDSubst semG semC (toDSubst Ts) = ctxTupleMap (evalDTermTuple semG semC Ts) := by
  induction Ts with
  | nil => simp [evalDSubst, evalDTermTuple]
  | cons T Ts ih =>
    simp only [evalDSubst, evalDTermTuple, ctxTupleMap_cons]
    exact congrArg₂ biprod.lift rfl ((evalDSubst_ext semG semC fun _ => rfl).trans ih)

/-- Substituting a tuple of closed `ST∂λC` terms into an `STLC` term evaluates to `evalAt`. -/
theorem evalDTerm_toDTerm_subst_tuple {Γ : List (SType G)} {B : SType G}
    (M : STerm Γ B) (Ts : DTermTuple Const Γ) :
    evalDTerm semG semC (M.toDTerm.subst (toDSubst Ts)) =
      evalAt (evalSTerm semG M) (evalDTermTuple semG semC Ts) := by
  rw [evalDTerm_toDTerm_subst, evalDSubst_toDSubst, evalAt_def]

private theorem evalDTerm_wk_closed {A E : SType G} (T : DTerm Const [] A) :
    evalDTerm semG semC (T.wk (B := E)) = (bang (C := C)).map (biprod.fst (X := semType semG E)
      (Y := (0 : C))) ≫ wkn (semType semG E) ≫ (seelyUnit (C := C)).hom ≫
        evalDTerm semG semC T := by
  rw [evalDTerm_wk]
  have h1 : (bang (C := C)).map (biprod.snd (X := semType semG E) (Y := (0 : C))) =
      wkn (semType semG E ⊞ (0 : C)) ≫ (seelyUnit (C := C)).hom := by
    rw [prom_zero_obj_eq (X := semType semG E ⊞ (0 : C)), ← prom_d_comp]
    exact congrArg prom (Subsingleton.elim _ _)
  change (bang (C := C)).map (biprod.snd (X := semType semG E) (Y := (0 : C))) ≫ _ = _
  rw [h1, ← Category.assoc ((bang (C := C)).map _), wkn_natural, Category.assoc]

private theorem evalDSubst_fixDSubst {Γ : List (SType G)} {A : SType G}
    (Ts : DTermTuple Const Γ) (j : Var Γ A) : evalDSubst semG semC (fixDSubst Ts j) =
      (bang (C := C)).map (biprod.fst (X := semType semG A) (Y := (0 : C))) ≫
        insCtxMap (evalDTermTuple semG semC Ts) (varToCtxVar semG j) := by
  induction j with
  | here => cases Ts with | cons T Ts =>
    simp only [evalDSubst, fixDSubst, evalDTermTuple, varToCtxVar_here, insCtxMap_here]
    apply biprod.hom_ext
    · simp only [biprod.lift_fst, evalDTerm_var, ctxProj_def, varToCtxVar_here, ctxProjLin_here,
        Category.assoc]
      exact ((bang (C := C)).ε.naturality (biprod.fst (X := semType semG _) (Y := (0 : C)))).symm
    · simp only [biprod.lift_snd, Category.assoc]; clear T
      induction Ts with
      | nil => simp [evalDSubst, evalDTermTuple]
      | cons _ _ ih => apply biprod.hom_ext <;> first |
          (simp only [evalDSubst, biprod.lift_fst, evalDTermTuple, ctxTupleMap_cons, Category.assoc,
            evalDTerm_wk_closed, DTermTuple.get_here]; done) |
          (simp only [evalDSubst, biprod.lift_snd, evalDTermTuple, ctxTupleMap_cons,
            Category.assoc]; exact ih)
  | there j ih => cases Ts with | cons _ Ts =>
    simp only [evalDSubst, fixDSubst, evalDTermTuple, varToCtxVar_there, insCtxMap_there]
    apply biprod.hom_ext
    · simp only [biprod.lift_fst, Category.assoc, evalDTerm_wk_closed]
    · simp only [biprod.lift_snd, Category.assoc]; exact ih Ts

/-- Uncurrying the semantics of `fixDTerm M Ts j` recovers `fixOthers (evalSTerm M)`. -/
theorem uncurryElem_evalDTerm_fixDTerm {Γ : List (SType G)} {A B : SType G}
    (M : STerm Γ B) (Ts : DTermTuple Const Γ) (j : Var Γ A) :
    uncurryElem (evalDTerm semG semC (fixDTerm M Ts j)) =
      fixOthers (evalSTerm semG M) (evalDTermTuple semG semC Ts) (varToCtxVar semG j) := by
  have hproj : (ρ_ ((bang (C := C)).obj (semType semG A))).inv ≫ (𝟙 ((bang (C := C)).obj
      (semType semG A)) ⊗ₘ (seelyUnit (C := C)).hom) ≫ (seelyIso (semType semG A) (0 : C)).hom ≫
      (bang (C := C)).map (biprod.fst (X := semType semG A) (Y := (0 : C))) = 𝟙 _ := by
    rw [seelyIso_hom_bang_fst, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      seelyUnit_wkn, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
  have hprom : prom ((bang (C := C)).map (biprod.fst (X := semType semG A) (Y := (0 : C))) ≫
        insCtxMap (evalDTermTuple semG semC Ts) (varToCtxVar semG j)) =
      (bang (C := C)).map (biprod.fst (X := semType semG A) (Y := (0 : C))) ≫
        prom (insCtxMap (evalDTermTuple semG semC Ts) (varToCtxVar semG j)) := by
    rw [← prom_d_comp (biprod.fst (X := semType semG A) (Y := (0 : C))), prom_comp_prom,
      prom_d_comp]
  rw [fixDTerm, evalDTerm_lam, evalDTerm_toDTerm_subst, evalDSubst_fixDSubst, hprom,
    uncurryElem_def, ctxLam_def, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    ← id_tensorHom, ← insCtx_def, Category.assoc, ← fixOthers_def]
  have h := congrArg
    (· ≫ fixOthers (evalSTerm semG M) (evalDTermTuple semG semC Ts) (varToCtxVar semG j)) hproj
  simp only [Category.assoc, Category.id_comp] at h; exact h

/-- The linear interpretation of `pushfwd (fixDTerm M Ts j) (Ts.get j)` is the exact categorical
pushforward `(f^j_{\vec a^j})_* a_j` appearing in Theorem 2.6(2) and Corollary 2.7. -/
theorem evalDLin_pushfwd_fixDTerm {Γ : List (SType G)} {A B : SType G} (M : STerm Γ B)
    (Ts : DTermTuple Const Γ) (j : Var Γ A) :
    evalDLin semG semC semLC (.pushfwd (fixDTerm M Ts j) (Ts.get j)) =
      pushforwardAt (fixOthers (evalSTerm semG M) (evalDTermTuple semG semC Ts)
        (varToCtxVar semG j)) ((evalDTermTuple semG semC Ts).get (varToCtxVar semG j)) := by
  rw [evalDLin_pushfwd, uncurryElem_evalDTerm_fixDTerm, evalDTermTuple_get]

end DiffLambdaSemantics

/-! ### 2. Kerjean–Pédrot Relations, Figure `fig:PM_to_me`, and Proposition 2.10 (Part 1) -/

section KerjeanPedrotRelations

variable {G : Type w₁} {G_P : Type w₂} {Const : SType G → Type w₃}
  {LinConst : SType G → SType G → Type w₄}
  (αW αC : G → G_P) (Δ₀ : List (PType G_P))

/-- Type of ground witness relations $\overset{\partial\lambda}{\sim}_\alpha$ from
[KerjeanPedrot24, Def. 4.8] (Figure `fig:PM_to_me`). -/
abbrev KPSimBase :=
  ∀ α : G, PTerm Δ₀ (WType αW αC (.base α)) → DTerm Const [] (.base α) → Prop

/-- Type of ground counter relations $\overset{\partial\lambda_A}{\bowtie}_\alpha$ from
[KerjeanPedrot24, Def. 4.8] (Figure `fig:PM_to_me`). -/
abbrev KPBowtieBase :=
  ∀ (α : G) (A : SType G),
    PTerm Δ₀ (.arr (CType αW αC (.base α)) (.mon (CType αW αC A))) →
    DLinTerm Const LinConst A (.base α) → Prop

mutual
/-- Syntactic witness logical relation $M \overset{\partial\lambda}{\sim}_B S$ of
[KerjeanPedrot24, Def. 4.8] (Figure `fig:PM_to_me`, Proposition 2.10). -/
def kpSimRel (kpSimBase : KPSimBase (Const := Const) αW αC Δ₀)
    (kpBowtieBase : KPBowtieBase (Const := Const) (LinConst := LinConst) αW αC Δ₀) :
    ∀ B : SType G, PTerm Δ₀ (WType αW αC B) → DTerm Const [] B → Prop
  | .base α, M, S => kpSimBase α M S
  | .arr E F, M, S => ∀ (H : PTerm Δ₀ (WType αW αC E)) (T : DTerm Const [] E),
      kpSimRel kpSimBase kpBowtieBase E H T →
      kpSimRel kpSimBase kpBowtieBase F (.app (.fst M) H) (.app S T) ∧
      kpBowtieRel kpSimBase kpBowtieBase F E (.lam (.app (.snd M.wk) (.pair H.wk (.var .here))))
        (.pushfwd S T)

/-- Syntactic counter logical relation $M \overset{\partial\lambda_A}{\bowtie}_B S$ of
[KerjeanPedrot24, Def. 4.8] (Figure `fig:PM_to_me`, Proposition 2.10). -/
def kpBowtieRel (kpSimBase : KPSimBase (Const := Const) αW αC Δ₀)
    (kpBowtieBase : KPBowtieBase (Const := Const) (LinConst := LinConst) αW αC Δ₀) :
    ∀ (B A : SType G),
      PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A))) →
      DLinTerm Const LinConst A B → Prop
  | .base α, A, M, S => kpBowtieBase α A M S
  | .arr E F, A, M, S => ∀ (H : PTerm Δ₀ (WType αW αC E)) (T : DTerm Const [] E),
      kpSimRel kpSimBase kpBowtieBase E H T → kpBowtieRel kpSimBase kpBowtieBase F A
        (.lam (.app M.wk (.pair H.wk (.var .here)))) (.app S T)
end

@[simp] theorem kpSimRel_base {kpSimBase : KPSimBase (Const := Const) αW αC Δ₀}
    {kpBowtieBase : KPBowtieBase (Const := Const) (LinConst := LinConst) αW αC Δ₀}
    (α : G) (M : PTerm Δ₀ (WType αW αC (.base α))) (S : DTerm Const [] (.base α)) :
    kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase (.base α) M S ↔ kpSimBase α M S := by rw [kpSimRel]

@[simp] theorem kpSimRel_arr {kpSimBase : KPSimBase (Const := Const) αW αC Δ₀}
    {kpBowtieBase : KPBowtieBase (Const := Const) (LinConst := LinConst) αW αC Δ₀} (E F : SType G)
    (M : PTerm Δ₀ (WType αW αC (.arr E F))) (S : DTerm Const [] (.arr E F)) :
    kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase (.arr E F) M S ↔
      ∀ (H : PTerm Δ₀ (WType αW αC E)) (T : DTerm Const [] E),
        kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase E H T →
          kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase F (.app (.fst M) H) (.app S T) ∧
          kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase F E
            (.lam (.app (.snd M.wk) (.pair H.wk (.var .here)))) (.pushfwd S T) := by rw [kpSimRel]

@[simp] theorem kpBowtieRel_base {kpSimBase : KPSimBase (Const := Const) αW αC Δ₀}
    {kpBowtieBase : KPBowtieBase (Const := Const) (LinConst := LinConst) αW αC Δ₀} (α : G)
    (A : SType G) (M : PTerm Δ₀ (.arr (CType αW αC (.base α)) (.mon (CType αW αC A))))
    (S : DLinTerm Const LinConst A (.base α)) : kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase
      (.base α) A M S ↔ kpBowtieBase α A M S := by rw [kpBowtieRel]

@[simp] theorem kpBowtieRel_arr {kpSimBase : KPSimBase (Const := Const) αW αC Δ₀}
    {kpBowtieBase : KPBowtieBase (Const := Const) (LinConst := LinConst) αW αC Δ₀} (E F A : SType G)
    (M : PTerm Δ₀ (.arr (CType αW αC (.arr E F)) (.mon (CType αW αC A))))
    (S : DLinTerm Const LinConst A (.arr E F)) :
    kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase (.arr E F) A M S ↔
      ∀ (H : PTerm Δ₀ (WType αW αC E)) (T : DTerm Const [] E),
        kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase E H T → kpBowtieRel αW αC Δ₀ kpSimBase
          kpBowtieBase F A (.lam (.app M.wk (.pair H.wk (.var .here)))) (.app S T) := by
  rw [kpBowtieRel]

end KerjeanPedrotRelations

section Prop210Lift

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C]

variable {G : Type w₁} {G_P : Type w₂} {Const : SType G → Type w₃}
  {LinConst : SType G → SType G → Type w₄} (semG : G → C)
  (semC : ∀ {A : SType G}, Const A → ((bang (C := C)).obj (0 : C) ⟶ semType semG A))
  (semLC : ∀ {A B : SType G}, LinConst A B → (semType semG A ⟶ semType semG B))
  (αW αC : G → G_P) {Δ₀ : List (PType G_P)}

/-- Full completeness of the `ST∂λC` interpretation on closed-term homsets
$\mathcal{C}_!(\top, E)$ (Proposition 2.10, `prop:Pm_to_me`). -/
abbrev FullComplete : Prop := ∀ (E : SType G) (e : (bang (C := C)).obj (0 : C) ⟶ semType semG E),
  ∃ T : DTerm Const [] E, evalDTerm semG semC T = e

/-- Ground-type hypotheses of **Proposition 2.10** (`prop:Pm_to_me`, Figure `fig:PM_to_me`):
rules `(1)`, `(2)`, `(3)`, and `(4)` hold whenever `B = .base α` is a ground type. -/
structure PMToMeGroundRules (simBase : SimBase semG αW αC Δ₀)
    (bowtieBase : BowtieBase semG αW αC Δ₀) (kpSimBase : KPSimBase (Const := Const) αW αC Δ₀)
    (kpBowtieBase : KPBowtieBase (Const := Const) (LinConst := LinConst) αW αC Δ₀) : Prop where
  /-- Rule `(1)` at ground types: $M \sim_\alpha \llbracket S \rrbracket \Rightarrow
  M \overset{\partial\lambda}{\sim}_\alpha S$. -/
  rule1 : ∀ (α : G) (M : PTerm Δ₀ (WType αW αC (.base α))) (S : DTerm Const [] (.base α)),
      simBase α M (evalDTerm semG semC S) → kpSimBase α M S
  /-- Rule `(2)` at ground types: $M \bowtie_\alpha^A (f, \llbracket S \rrbracket^\perp)
  \Rightarrow M \overset{\partial\lambda_A}{\bowtie}_\alpha S$. -/
  rule2 : ∀ (α : G) (A : SType G)
      (M : PTerm Δ₀ (.arr (CType αW αC (.base α)) (.mon (CType αW αC A))))
      (f : (bang (C := C)).obj (semType semG A) ⟶ semG α) (S : DLinTerm Const LinConst A (.base α)),
      bowtieBase α A M f (dualMap (evalDLin semG semC semLC S)) → kpBowtieBase α A M S
  /-- Rule `(3)` at ground types: $M \overset{\partial\lambda}{\sim}_\alpha S \Rightarrow
  M \sim_\alpha \llbracket S \rrbracket$. -/
  rule3 : ∀ (α : G) (M : PTerm Δ₀ (WType αW αC (.base α))) (S : DTerm Const [] (.base α)),
      kpSimBase α M S → simBase α M (evalDTerm semG semC S)
  /-- Rule `(4)` at ground types: $M \overset{\partial\lambda_A}{\bowtie}_\alpha S \land
  \llbracket S \rrbracket = f_* a \Rightarrow M \bowtie_\alpha^A (f, \llbracket S
  \rrbracket^\perp)$. -/
  rule4 : ∀ (α : G) (A : SType G)
      (M : PTerm Δ₀ (.arr (CType αW αC (.base α)) (.mon (CType αW αC A))))
      (f : (bang (C := C)).obj (semType semG A) ⟶ semG α)
      (a : (bang (C := C)).obj (0 : C) ⟶ semType semG A) (S : DLinTerm Const LinConst A (.base α)),
      kpBowtieBase α A M S → evalDLin semG semC semLC S = pushforwardAt f a →
      bowtieBase α A M f (dualMap (evalDLin semG semC semLC S))

variable {simBase : SimBase semG αW αC Δ₀} {bowtieBase : BowtieBase semG αW αC Δ₀}
  {kpSimBase : KPSimBase (Const := Const) αW αC Δ₀}
  {kpBowtieBase : KPBowtieBase (Const := Const) (LinConst := LinConst) αW αC Δ₀}

/-- **Proposition 2.10 (Part 1, `prop:Pm_to_me`, Figure `fig:PM_to_me`)**: if rules `(1)`–`(4)`
of Figure `fig:PM_to_me` hold at ground types and the interpretation `⟦_⟧` is fully complete, then
all four rules lift to every simple type `B` (proved by simultaneous mutual induction on `B`, using
full completeness in rules `(3)` and `(4)`). -/
theorem pm_to_me_lift (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    (B : SType G) :
    (∀ (M : PTerm Δ₀ (WType αW αC B)) (S : DTerm Const [] B),
      simRel semG αW αC simBase bowtieBase B M (evalDTerm semG semC S) →
      kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase B M S) ∧
    (∀ (A : SType G) (M : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A))))
      (f : (bang (C := C)).obj (semType semG A) ⟶ semType semG B) (S : DLinTerm Const LinConst A B),
      bowtieRel semG αW αC simBase bowtieBase B A M f (dualMap (evalDLin semG semC semLC S)) →
      kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase B A M S) ∧
    (∀ (M : PTerm Δ₀ (WType αW αC B)) (S : DTerm Const [] B),
      kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase B M S →
      simRel semG αW αC simBase bowtieBase B M (evalDTerm semG semC S)) ∧
    (∀ (A : SType G) (M : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A))))
      (f : (bang (C := C)).obj (semType semG A) ⟶ semType semG B)
      (a : (bang (C := C)).obj (0 : C) ⟶ semType semG A) (S : DLinTerm Const LinConst A B),
      kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase B A M S →
      evalDLin semG semC semLC S = pushforwardAt f a →
      bowtieRel semG αW αC simBase bowtieBase B A M f
        (dualMap (evalDLin semG semC semLC S))) := by
  induction B with
  | base α => exact ⟨fun M S h => (kpSimRel_base ..).mpr (hgr.rule1 α M S ((simRel_base ..).mp h)),
      fun A M f S h => (kpBowtieRel_base ..).mpr (hgr.rule2 α A M f S ((bowtieRel_base ..).mp h)),
      fun M S h => (simRel_base ..).mpr (hgr.rule3 α M S ((kpSimRel_base ..).mp h)),
      fun A M f a S h hs => (bowtieRel_base ..).mpr
        (hgr.rule4 α A M f a S ((kpBowtieRel_base ..).mp h) hs)⟩
  | arr E F ihE ihF =>
    rcases ihE with ⟨ihE1, _, ihE3, _⟩; rcases ihF with ⟨ihF1, ihF2, ihF3, ihF4⟩
    refine ⟨fun M S hM => (kpSimRel_arr ..).mpr fun H T hHT => ?_,
      fun A M f S hM => (kpBowtieRel_arr ..).mpr fun H T hHT => ?_,
      fun M S hM => (simRel_arr ..).mpr fun H e hHe => ?_,
      fun A M f a S hM hS => (bowtieRel_arr ..).mpr fun H e hHe => ?_⟩
    · rcases (simRel_arr ..).mp hM H _ (ihE3 H T hHT) with ⟨h1, h2⟩
      exact ⟨ihF1 _ _ (by rw [evalDTerm_app_closed]; exact h1),
        ihF2 E _ _ (.pushfwd S T) (by rw [evalDLin_pushfwd]; exact h2)⟩
    · have hF := (bowtieRel_arr ..).mp hM H _ (ihE3 H T hHT); rw [dualHom_dualMap] at hF
      exact ihF2 A _ _ (.app S T) (by rw [evalDLin_app]; exact hF)
    · rcases hfc E e with ⟨T, rfl⟩; rcases (kpSimRel_arr ..).mp hM H T (ihE1 H T hHe) with ⟨h1, h2⟩
      exact ⟨by simpa only [evalDTerm_app_closed] using ihF3 _ _ h1,
        by simpa only [evalDLin_pushfwd] using ihF4 E _ _ _ (.pushfwd S T) h2 (evalDLin_pushfwd ..)⟩
    · rcases hfc E e with ⟨T, rfl⟩
      have hST : evalDLin semG semC semLC (.app S T) =
          pushforwardAt (coKlRestr f (evalDTerm semG semC T)) a := by
        rw [evalDLin_app, hS, pushforwardAt_coKlRestr]
      simpa only [evalDLin_app, dualHom_dualMap] using
        ihF4 A _ _ a (.app S T) ((kpBowtieRel_arr ..).mp hM H T (ihE1 H T hHe)) hST

/-- Lifted Rule `(1)` of Figure `fig:PM_to_me` (Proposition 2.10). -/
theorem pm_to_me_rule1 (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    {B : SType G} {M : PTerm Δ₀ (WType αW αC B)} {S : DTerm Const [] B}
    (h : simRel semG αW αC simBase bowtieBase B M (evalDTerm semG semC S)) :
    kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase B M S :=
  (pm_to_me_lift semG semC semLC αW αC hfc hgr B).1 M S h

/-- Lifted Rule `(2)` of Figure `fig:PM_to_me` (Proposition 2.10). -/
theorem pm_to_me_rule2 (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    {B A : SType G} {M : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A)))}
    {f : (bang (C := C)).obj (semType semG A) ⟶ semType semG B} {S : DLinTerm Const LinConst A B}
    (h : bowtieRel semG αW αC simBase bowtieBase B A M f (dualMap (evalDLin semG semC semLC S))) :
    kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase B A M S :=
  (pm_to_me_lift semG semC semLC αW αC hfc hgr B).2.1 A M f S h

/-- Lifted Rule `(3)` of Figure `fig:PM_to_me` (Proposition 2.10). -/
theorem pm_to_me_rule3 (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    {B : SType G} {M : PTerm Δ₀ (WType αW αC B)} {S : DTerm Const [] B}
    (h : kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase B M S) :
    simRel semG αW αC simBase bowtieBase B M (evalDTerm semG semC S) :=
  (pm_to_me_lift semG semC semLC αW αC hfc hgr B).2.2.1 M S h

/-- Lifted Rule `(4)` of Figure `fig:PM_to_me` (Proposition 2.10). -/
theorem pm_to_me_rule4 (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    {B A : SType G} {M : PTerm Δ₀ (.arr (CType αW αC B) (.mon (CType αW αC A)))}
    {f : (bang (C := C)).obj (semType semG A) ⟶ semType semG B}
    {a : (bang (C := C)).obj (0 : C) ⟶ semType semG A} {S : DLinTerm Const LinConst A B}
    (h : kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase B A M S)
    (hS : evalDLin semG semC semLC S = pushforwardAt f a) :
    bowtieRel semG αW αC simBase bowtieBase B A M f (dualMap (evalDLin semG semC semLC S)) :=
  (pm_to_me_lift semG semC semLC αW αC hfc hgr B).2.2.2 A M f a S h hS

end Prop210Lift

/-! ### 3. Proposition 2.10 ("Moreover"): Equivalence with [KerjeanPedrot24, Theorem 4.10] -/

section Prop210Equiv

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [SymmetricCategory C]
  [MonoidalClosed C] [CMonEnriched C] [HasFiniteBiproducts C] [HasBinaryBiproducts C]
  [ClassicalDiLLCategory C]

variable {G : Type w₁} {G_P : Type w₂} {Const : SType G → Type w₃}
  {LinConst : SType G → SType G → Type w₄} (semG : G → C)
  (semC : ∀ {A : SType G}, Const A → ((bang (C := C)).obj (0 : C) ⟶ semType semG A))
  (semLC : ∀ {A B : SType G}, LinConst A B → (semType semG A ⟶ semType semG B))
  (αW αC : G → G_P) {Δ₀ : List (PType G_P)} {simBase : SimBase semG αW αC Δ₀}
  {bowtieBase : BowtieBase semG αW αC Δ₀} {kpSimBase : KPSimBase (Const := Const) αW αC Δ₀}
  {kpBowtieBase : KPBowtieBase (Const := Const) (LinConst := LinConst) αW αC Δ₀}

/-- Pointwise syntactic witness relation $N_i \overset{\partial\lambda}{\sim}_{A_i} T_i$ across a
context `Γ`. -/
def kpSimTuple {Γ : List (SType G)} (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A))
    (Ts : DTermTuple Const Γ) : Prop :=
  ∀ {A : SType G} (x : Var Γ A), kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase A (σ x) (Ts.get x)

/-- Statement of **[KerjeanPedrot24, Theorem 4.10]** in our `ST∂λC` formulation: witness adequacy
(Part 1) and counter adequacy (Part 2) for `kpSimRel` and `kpBowtieRel`. -/
structure KPTheorem410 (kpSimBase : KPSimBase (Const := Const) αW αC Δ₀)
    (kpBowtieBase : KPBowtieBase (Const := Const) (LinConst := LinConst) αW αC Δ₀) : Prop where
  /-- Witness part: $M^\bullet\{\vec N/\vec x\} \overset{\partial\lambda}{\sim}_B
  M\{\vec T/\vec x\}$. -/
  witness : ∀ {Γ : List (SType G)} {B : SType G} (M : STerm Γ B)
      (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A)) (Ts : DTermTuple Const Γ),
      kpSimTuple αW αC (kpSimBase := kpSimBase) (kpBowtieBase := kpBowtieBase) σ Ts →
      kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase B
        ((M.dialW αW αC).subst (toWSubst αW αC σ)) (M.toDTerm.subst (toDSubst Ts))
  /-- Counter part: admissibility of the reverse-chain-rule bind inference for `kpBowtieRel`. -/
  counter : ∀ {Γ : List (SType G)} {B A Y : SType G} (M : STerm Γ B) (j : Var Γ A)
      (σ : ∀ {D : SType G}, Var Γ D → PTerm Δ₀ (WType αW αC D)) (Ts : DTermTuple Const Γ),
      kpSimTuple αW αC (kpSimBase := kpSimBase) (kpBowtieBase := kpBowtieBase) σ Ts →
      ∀ {K : PTerm Δ₀ (.arr (CType αW αC A) (.mon (CType αW αC Y)))}
        {S_K : DLinTerm Const LinConst Y A},
      kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase A Y K S_K →
      kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase B Y
        (.lam (.bind (.app ((M.dialC αW αC j).subst (toWSubst αW αC σ)).wk (.var .here)) K.wk))
        (.comp S_K (.pushfwd (fixDTerm M Ts j) (Ts.get j)))
  /-- Unbound counter corollary ($K = \lambda \pi. [\pi]$, $S_K = \mathrm{id}$). -/
  counter_cor : ∀ {Γ : List (SType G)} {B A : SType G} (M : STerm Γ B) (j : Var Γ A)
      (σ : ∀ {D : SType G}, Var Γ D → PTerm Δ₀ (WType αW αC D)) (Ts : DTermTuple Const Γ),
      kpSimTuple αW αC (kpSimBase := kpSimBase) (kpBowtieBase := kpBowtieBase) σ Ts →
      kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase B A
        ((M.dialC αW αC j).subst (toWSubst αW αC σ)) (.pushfwd (fixDTerm M Ts j) (Ts.get j))

private theorem simTuple_of_kpSimTuple (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    {Γ : List (SType G)} {σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A)}
    {Ts : DTermTuple Const Γ}
    (hσ : kpSimTuple αW αC (kpSimBase := kpSimBase) (kpBowtieBase := kpBowtieBase) σ Ts) :
    simTuple semG αW αC simBase bowtieBase σ (evalDTermTuple semG semC Ts) := by
  rw [simTuple_def]; intro _ x; rw [evalDTermTuple_get]
  exact pm_to_me_rule3 semG semC semLC αW αC hfc hgr (hσ x)

/-- **Proposition 2.10 ("Moreover", forward witness direction)**: [KerjeanPedrot24, Theorem 4.10]
(witness part) follows from Theorem 2.6 using lifted rules `(1)` and `(3)`. -/
theorem kpTheorem410_witness_of_main (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    (rules : GroundRules semG αW αC simBase bowtieBase)
    (hfst : BowtieFstIrrel semG αW αC bowtieBase) {Γ : List (SType G)} {B : SType G}
    (M : STerm Γ B) (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A))
    (Ts : DTermTuple Const Γ)
    (hσ : kpSimTuple αW αC (kpSimBase := kpSimBase) (kpBowtieBase := kpBowtieBase) σ Ts) :
    kpSimRel αW αC Δ₀ kpSimBase kpBowtieBase B
      ((M.dialW αW αC).subst (toWSubst αW αC σ)) (M.toDTerm.subst (toDSubst Ts)) := by
  have hM := main_logical_relations_witness semG αW αC rules hfst M σ
    (evalDTermTuple semG semC Ts) (simTuple_of_kpSimTuple semG semC semLC αW αC hfc hgr hσ)
  rw [← evalDTerm_toDTerm_subst_tuple semG semC M Ts] at hM
  exact pm_to_me_rule1 semG semC semLC αW αC hfc hgr hM

/-- **Proposition 2.10 ("Moreover", forward counter corollary)**: the counter corollary of
[KerjeanPedrot24, Theorem 4.10] follows from Corollary 2.7 using lifted rules `(2)` and `(3)`. -/
theorem kpTheorem410_counter_cor_of_main (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    (rules : GroundRules semG αW αC simBase bowtieBase)
    (hfst : BowtieFstIrrel semG αW αC bowtieBase) {Γ : List (SType G)} {B A : SType G}
    (M : STerm Γ B) (j : Var Γ A) (σ : ∀ {D : SType G}, Var Γ D → PTerm Δ₀ (WType αW αC D))
    (Ts : DTermTuple Const Γ)
    (hσ : kpSimTuple αW αC (kpSimBase := kpSimBase) (kpBowtieBase := kpBowtieBase) σ Ts) :
    kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase B A
      ((M.dialC αW αC j).subst (toWSubst αW αC σ)) (.pushfwd (fixDTerm M Ts j) (Ts.get j)) := by
  have hM := dial_rev_cor semG αW αC rules hfst M j σ (evalDTermTuple semG semC Ts)
    (simTuple_of_kpSimTuple semG semC semLC αW αC hfc hgr hσ)
  rw [← evalDLin_pushfwd_fixDTerm semG semC semLC M Ts j] at hM
  exact pm_to_me_rule2 semG semC semLC αW αC hfc hgr hM

/-- **Proposition 2.10 ("Moreover", forward counter direction)**: [KerjeanPedrot24, Theorem 4.10]
(general counter rule) follows from Theorem 2.6(2) using lifted rules `(2)`, `(3)`, and `(4)`. -/
theorem kpTheorem410_counter_of_main (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    (rules : GroundRules semG αW αC simBase bowtieBase)
    (hfst : BowtieFstIrrel semG αW αC bowtieBase) {Γ : List (SType G)} {B A Y : SType G}
    (M : STerm Γ B) (j : Var Γ A) (σ : ∀ {D : SType G}, Var Γ D → PTerm Δ₀ (WType αW αC D))
    (Ts : DTermTuple Const Γ)
    (hσ : kpSimTuple αW αC (kpSimBase := kpSimBase) (kpBowtieBase := kpBowtieBase) σ Ts)
    {K : PTerm Δ₀ (.arr (CType αW αC A) (.mon (CType αW αC Y)))} {S_K : DLinTerm Const LinConst Y A}
    (hK : kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase A Y K S_K) :
    kpBowtieRel αW αC Δ₀ kpSimBase kpBowtieBase B Y
      (.lam (.bind (.app ((M.dialC αW αC j).subst (toWSubst αW αC σ)).wk (.var .here)) K.wk))
      (.comp S_K (.pushfwd (fixDTerm M Ts j) (Ts.get j))) := by
  have hSK : evalDLin semG semC semLC S_K =
      pushforwardAt (d (semType semG Y) ≫ evalDLin semG semC semLC S_K) 0 := by
    rw [pushforwardAt_comp_linear, pushforwardAt_d, Category.id_comp]
  have hM := main_logical_relations_counter semG αW αC rules hfst M j σ
    (evalDTermTuple semG semC Ts) (simTuple_of_kpSimTuple semG semC semLC αW αC hfc hgr hσ)
    (pm_to_me_rule4 semG semC semLC αW αC hfc hgr hK hSK)
  rw [← evalDLin_pushfwd_fixDTerm semG semC semLC M Ts j, ← dualMap_comp, ← evalDLin_comp] at hM
  exact pm_to_me_rule2 semG semC semLC αW αC hfc hgr hM

/-- **Proposition 2.10 ("Moreover", forward direction)**: [KerjeanPedrot24, Theorem 4.10]
(`KPTheorem410`) follows in full from Theorem 2.6 and Corollary 2.7 using rules `(1)`–`(4)`. -/
theorem kpTheorem410_of_main (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    (rules : GroundRules semG αW αC simBase bowtieBase)
    (hfst : BowtieFstIrrel semG αW αC bowtieBase) :
    KPTheorem410 (Const := Const) (LinConst := LinConst) αW αC kpSimBase kpBowtieBase where
  witness := kpTheorem410_witness_of_main semG semC semLC αW αC hfc hgr rules hfst
  counter := kpTheorem410_counter_of_main semG semC semLC αW αC hfc hgr rules hfst
  counter_cor := kpTheorem410_counter_cor_of_main semG semC semLC αW αC hfc hgr rules hfst

private theorem lift_elemTuple_of_fullComplete (hfc : FullComplete semG semC) :
    ∀ {Γ : List (SType G)} (as : ElemTuple (semCtx semG Γ)),
      ∃ Ts : DTermTuple Const Γ, evalDTermTuple semG semC Ts = as
  | [], .nil => ⟨.nil, rfl⟩
  | A :: _, .cons a as => by
    rcases hfc A a with ⟨T, rfl⟩; rcases lift_elemTuple_of_fullComplete hfc as with ⟨Ts, rfl⟩
    exact ⟨.cons T Ts, rfl⟩

private theorem lift_simTuple_of_fullComplete (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    {Γ : List (SType G)} {σ : ∀ {D : SType G}, Var Γ D → PTerm Δ₀ (WType αW αC D)}
    {as : ElemTuple (semCtx semG Γ)} (hσ : simTuple semG αW αC simBase bowtieBase σ as) :
    ∃ Ts : DTermTuple Const Γ, evalDTermTuple semG semC Ts = as ∧
      kpSimTuple αW αC (kpSimBase := kpSimBase) (kpBowtieBase := kpBowtieBase) σ Ts := by
  rcases lift_elemTuple_of_fullComplete semG semC hfc as with ⟨Ts, rfl⟩
  rw [simTuple_def] at hσ; refine ⟨Ts, rfl, fun x => pm_to_me_rule1 semG semC semLC αW αC hfc
    hgr (by have hx := hσ x; rwa [evalDTermTuple_get] at hx)⟩

/-- **Proposition 2.10 ("Moreover", reverse witness direction)**: Theorem 2.6(1) follows from
[KerjeanPedrot24, Theorem 4.10] using lifted rules `(1)` and `(3)` and full completeness. -/
theorem main_witness_of_kpTheorem410 (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    (hKP : KPTheorem410 (Const := Const) (LinConst := LinConst) αW αC kpSimBase kpBowtieBase)
    {Γ : List (SType G)} {B : SType G} (M : STerm Γ B)
    (σ : ∀ {A : SType G}, Var Γ A → PTerm Δ₀ (WType αW αC A)) (as : ElemTuple (semCtx semG Γ))
    (hσ : simTuple semG αW αC simBase bowtieBase σ as) :
    simRel semG αW αC simBase bowtieBase B
      ((M.dialW αW αC).subst (toWSubst αW αC σ)) (evalAt (evalSTerm semG M) as) := by
  rcases lift_simTuple_of_fullComplete semG semC semLC αW αC hfc hgr hσ with ⟨Ts, rfl, hσ'⟩
  simpa only [evalDTerm_toDTerm_subst_tuple] using
    pm_to_me_rule3 semG semC semLC αW αC hfc hgr (hKP.witness M σ Ts hσ')

/-- **Proposition 2.10 ("Moreover", reverse counter corollary)**: Corollary 2.7 follows from
[KerjeanPedrot24, Theorem 4.10] via rules `(1)`, `(4)`, full completeness (no `BowtieFstIrrel`). -/
theorem dial_rev_cor_of_kpTheorem410 (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    (hKP : KPTheorem410 (Const := Const) (LinConst := LinConst) αW αC kpSimBase kpBowtieBase)
    {Γ : List (SType G)} {B A : SType G} (M : STerm Γ B) (j : Var Γ A)
    (σ : ∀ {D : SType G}, Var Γ D → PTerm Δ₀ (WType αW αC D)) (as : ElemTuple (semCtx semG Γ))
    (hσ : simTuple semG αW αC simBase bowtieBase σ as) :
    bowtieRel semG αW αC simBase bowtieBase B A ((M.dialC αW αC j).subst (toWSubst αW αC σ))
      (fixOthers (evalSTerm semG M) as (varToCtxVar semG j))
      (dualMap (pushforwardAt (fixOthers (evalSTerm semG M) as (varToCtxVar semG j))
        (as.get (varToCtxVar semG j)))) := by
  rcases lift_simTuple_of_fullComplete semG semC semLC αW αC hfc hgr hσ with ⟨Ts, rfl, hσ'⟩
  simpa only [evalDLin_pushfwd_fixDTerm] using pm_to_me_rule4 semG semC semLC αW αC hfc hgr
    (hKP.counter_cor M j σ Ts hσ') (evalDLin_pushfwd_fixDTerm semG semC semLC M Ts j)

/-- **Proposition 2.10 ("Moreover", reverse counter direction)**: Theorem 2.6(2) follows in full
from [KerjeanPedrot24, Theorem 4.10] and `GroundRules` via `dial_rev_cor_of_kpTheorem410` and
`bowtieRel_bind`, using rules `(1)`, `(4)`, and full completeness (no `BowtieFstIrrel`). -/
theorem main_counter_of_kpTheorem410 (hfc : FullComplete semG semC)
    (hgr : PMToMeGroundRules semG semC semLC αW αC simBase bowtieBase kpSimBase kpBowtieBase)
    (rules : GroundRules semG αW αC simBase bowtieBase)
    (hKP : KPTheorem410 (Const := Const) (LinConst := LinConst) αW αC kpSimBase kpBowtieBase)
    {Γ : List (SType G)} {B A Y : SType G} (M : STerm Γ B) (j : Var Γ A)
    (σ : ∀ {D : SType G}, Var Γ D → PTerm Δ₀ (WType αW αC D)) (as : ElemTuple (semCtx semG Γ))
    (hσ : simTuple semG αW αC simBase bowtieBase σ as)
    {K : PTerm Δ₀ (.arr (CType αW αC A) (.mon (CType αW αC Y)))}
    {h : (bang (C := C)).obj (semType semG Y) ⟶ semType semG A}
    {g : (dual (C := C)).obj (.op (semType semG A)) ⟶
      (dual (C := C)).obj (.op (semType semG Y))}
    (hK : bowtieRel semG αW αC simBase bowtieBase A Y K h g) :
    bowtieRel semG αW αC simBase bowtieBase B Y
      (.lam (.bind (.app ((M.dialC αW αC j).subst (toWSubst αW αC σ)).wk (.var .here)) K.wk))
      (prom h ≫ fixOthers (evalSTerm semG M) as (varToCtxVar semG j))
      (dualMap (pushforwardAt (fixOthers (evalSTerm semG M) as (varToCtxVar semG j))
        (as.get (varToCtxVar semG j))) ≫ g) :=
  bowtieRel_bind semG αW αC rules hK
    (dial_rev_cor_of_kpTheorem410 semG semC semLC αW αC hfc hgr hKP M j σ as hσ)

end Prop210Equiv

/-! ### 4. Non-Vacuous Concrete Instantiation on `RelCat.{0}` -/

section RelCatProp210Witness

open scoped RelCatProdMonoidal Papers.arxiv_2410_22494

/-- Canonical constant signature realizing every closed homset in `RelCat.{0}` over `⟨Bool⟩`. -/
abbrev relBoolConst (B : SType Bool) : Type :=
  (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ semType relBoolSemG B

/-- Canonical linear constant signature realizing every linear homset in `RelCat.{0}`. -/
abbrev relBoolLinConst (A B : SType Bool) : Type := semType relBoolSemG A ⟶ semType relBoolSemG B

/-- Full completeness of `relBoolConst` on closed homsets of `RelCat.{0}`. -/
theorem relBool_fullComplete : FullComplete (Const := relBoolConst) relBoolSemG (fun {_} c => c) :=
  fun _ e => ⟨.const e, evalDTerm_const_nil relBoolSemG (fun {_} c => c) e⟩

/-- Ground syntactic witness relation on `RelCat.{0}` matching `relSimBase`. -/
def relKPSimBase : KPSimBase (Const := relBoolConst) id id ([.base true] : List (PType Bool))
  | α, M, S => relSimBase α M (evalDTerm relBoolSemG (fun {_} c => c) S)

/-- Ground syntactic counter relation on `RelCat.{0}` matching `relBowtieBase`. -/
def relKPBowtieBase :
    KPBowtieBase (Const := relBoolConst) (LinConst := relBoolLinConst) id id
      ([.base true] : List (PType Bool))
  | α, A, M, S => ∀ f : (bang (C := RelCat.{0})).obj (semType relBoolSemG A) ⟶ relBoolSemG α,
      relBowtieBase α A M f (dualMap (evalDLin relBoolSemG (fun {_} c => c) (fun {_ _} c => c) S))

/-- The ground rules of Figure `fig:PM_to_me` hold for `(relSimBase, relBowtieBase)` and
`(relKPSimBase, relKPBowtieBase)`. -/
theorem relBool_pmToMeGroundRules : PMToMeGroundRules (Const := relBoolConst)
    (LinConst := relBoolLinConst) relBoolSemG (fun {_} c => c) (fun {_ _} c => c) id id
    relSimBase relBowtieBase relKPSimBase relKPBowtieBase where
  rule1 _ _ _ h := h
  rule2 α A M f _ h := fun f' => relBowtieBase_fst_irrel α A M f f' _ h
  rule3 _ _ _ h := h
  rule4 _ _ _ f _ _ h _ := h f

/-- Non-vacuous witness of Proposition 2.10 on `RelCat.{0}` (`⟨Bool⟩`) for `S = const aFun`
and `M = x (x y)`: both `pm_to_me_rule1` and `kpTheorem410_witness_of_main` hold on nonzero
morphisms. -/
theorem rel_pm_to_me_witness :
    let B0 : SType Bool := .base true
    let Arr : SType Bool := .arr B0 B0
    let M : STerm [Arr, B0] B0 := .app (.var .here) (.app (.var .here) (.var (.there .here)))
    let aFun : relBoolConst Arr :=
      RelCat.Hom.ofRel { mp | mp.2 = (({true} : Multiset Bool), true) }
    let aVal : relBoolConst B0 := RelCat.Hom.ofRel { mb | mb.2 = true }
    let Ts : DTermTuple relBoolConst [Arr, B0] := .cons (.const aFun) (.cons (.const aVal) .nil)
    let σ : ∀ {A : SType Bool}, Var [Arr, B0] A →
        PTerm ([.base true] : List (PType Bool)) (WType id id A) := fun
      | .here => .pair (.lam (.var .here)) (.lam (.ret (.snd (.var .here))))
      | .there .here => .var .here
    aFun ≠ 0 ∧ aVal ≠ 0 ∧
      kpSimRel id id ([.base true] : List (PType Bool)) relKPSimBase relKPBowtieBase B0
        ((M.dialW id id).subst (toWSubst id id σ))
        (M.toDTerm.subst (toDSubst Ts)) := by
  intro B0 Arr M aFun aVal Ts σ
  rcases rel_main_logical_relations_witness with ⟨hFunNe, hValNe, hMain⟩
  refine ⟨hFunNe, hValNe, ?_⟩
  have hTs : evalDTermTuple relBoolSemG (fun {_} c => c) Ts = .cons aFun (.cons aVal .nil) := by
    simp only [Ts, evalDTermTuple, evalDTerm_const_nil]
  rw [← hTs, ← evalDTerm_toDTerm_subst_tuple relBoolSemG (fun {_} c => c) M Ts] at hMain
  exact pm_to_me_rule1 (Const := relBoolConst) (LinConst := relBoolLinConst) relBoolSemG
    (fun {_} c => c) (fun {_ _} c => c) id id relBool_fullComplete
    relBool_pmToMeGroundRules hMain

end RelCatProp210Witness

/-! ### 5. Counterexamples to Theorem 2.6, Corollary 2.7, and Remark 2.8 without `BowtieFstIrrel` -/

section MainTheoremCounterexample

open scoped RelCatProdMonoidal Papers.arxiv_2410_22494

private def stypeSize : SType Unit → ℕ
  | .base _ => 0
  | .arr E F => stypeSize E + stypeSize F + 1

private abbrev CtrArgs : SType Unit → Type
  | .base _ => Unit
  | .arr E F => ((bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ semType errSemG E) × CtrArgs F

private def ctrEvalVecLin :
    ∀ (A : SType Unit), CtrArgs A → (semType errSemG A ⟶ semType errSemG errBase)
  | .base _, _ => 𝟙 _
  | .arr _ F, (a, as) => restr (𝟙 _) (bangPt a) ≫ ctrEvalVecLin F as

private def ctrEvalVec (A : SType Unit) (as : CtrArgs A) :
    (bang (C := RelCat.{0})).obj (semType errSemG A) ⟶ semType errSemG errBase :=
  d (semType errSemG A) ≫ ctrEvalVecLin A as

mutual
private def ctrArgsOk : ∀ (A : SType Unit), CtrArgs A → Prop
  | .base _, _ => True
  | .arr E F, (a, as) => ctrSim E a ∧ ctrArgsOk F as
termination_by A _ => (stypeSize A, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by dsimp [stypeSize]; omega)

private def ctrBowtieBase (A : SType Unit)
    (f : (bang (C := RelCat.{0})).obj (semType errSemG A) ⟶ semType errSemG errBase)
    (g : (dual (C := RelCat.{0})).obj (.op (semType errSemG errBase)) ⟶
      (dual (C := RelCat.{0})).obj (.op (semType errSemG A))) : Prop :=
  g = 0 ∨ ∃ as : CtrArgs A, ctrArgsOk A as ∧ f = ctrEvalVec A as ∧ g = dualMap (ctrEvalVecLin A as)
termination_by (stypeSize A, 1)
decreasing_by exact Prod.Lex.right _ (by omega)

private def ctrBowtie : ∀ (B A : SType Unit),
    ((bang (C := RelCat.{0})).obj (semType errSemG A) ⟶ semType errSemG B) →
    ((dual (C := RelCat.{0})).obj (.op (semType errSemG B)) ⟶
      (dual (C := RelCat.{0})).obj (.op (semType errSemG A))) → Prop
  | .base _, A, f, g => ctrBowtieBase A f g
  | .arr E F, A, f, g => ∀ e, ctrSim E e →
      ctrBowtie F A (coKlRestr f e) (dualMap (restr (dualHom g) (bangPt e)))
termination_by B A _ _ => (max (stypeSize B) (stypeSize A), stypeSize B + 2)
decreasing_by
  · simp only [stypeSize, Nat.zero_max]; exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by dsimp [stypeSize]; omega)
  · by_cases h : max (stypeSize F) (stypeSize A) < max (stypeSize (.arr E F)) (stypeSize A)
    · exact Prod.Lex.left _ _ h
    · rw [show max (stypeSize F) (stypeSize A) = max (stypeSize (.arr E F)) (stypeSize A) by
        dsimp [stypeSize] at h ⊢; omega]; exact Prod.Lex.right _ (by dsimp [stypeSize]; omega)

private def ctrSim : ∀ (B : SType Unit),
    ((bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ semType errSemG B) → Prop
  | .base _, _ => True
  | .arr E F, f => ∀ e, ctrSim E e → ctrSim F (coKlRestr f e) ∧
      ctrBowtie F E (uncurryElem f) (dualMap (pushforwardAt (uncurryElem f) e))
termination_by B _ => (stypeSize B, stypeSize B + 3)
decreasing_by all_goals exact Prod.Lex.left _ _ (by dsimp [stypeSize]; omega)
end

private def ctrInhabW : ∀ E : SType Unit, PTerm ([.base ()] : List (PType Unit)) (WType id id E)
  | .base _ => .var .here
  | .arr _ F => .pair (.lam (ctrInhabW F).wk) (.lam .zero)

private theorem ctrRel_iff (B : SType Unit) : let Δ₀ : List (PType Unit) := [.base ()]
    let sB : SimBase errSemG id id Δ₀ := fun _ _ _ => True
    let bB : BowtieBase errSemG id id Δ₀ := fun _ A _ f g => ctrBowtieBase A f g
    (∀ M a, simRel errSemG id id sB bB B M a ↔ ctrSim B a) ∧
    (∀ A M f g, bowtieRel errSemG id id sB bB B A M f g ↔ ctrBowtie B A f g) := by
  induction B with
  | base u => cases u; exact ⟨fun _ _ => by rw [simRel_base, ctrSim],
      fun _ _ _ _ => by rw [bowtieRel_base, ctrBowtie]⟩
  | arr E F ihE ihF =>
    refine ⟨fun M a => ?_, fun A M f g => ?_⟩
    · rw [simRel_arr, ctrSim]; exact ⟨fun h e he =>
        let h' := h (ctrInhabW E) e ((ihE.1 _ e).mpr he)
        ⟨(ihF.1 _ _).mp h'.1, (ihF.2 _ _ _ _).mp h'.2⟩, fun h H e hHe =>
        let h' := h e ((ihE.1 H e).mp hHe); ⟨(ihF.1 _ _).mpr h'.1, (ihF.2 _ _ _ _).mpr h'.2⟩⟩
    · rw [bowtieRel_arr, ctrBowtie]; exact ⟨fun h e he =>
        (ihF.2 _ _ _ _).mp (h (ctrInhabW E) e ((ihE.1 _ e).mpr he)),
        fun h H e hHe => (ihF.2 _ _ _ _).mpr (h e ((ihE.1 H e).mp hHe))⟩

private def toCtrArgs :
    ∀ {As : List (SType Unit)}, ElemTuple (semCtx errSemG As) → CtrArgs (iterArr As errBase)
  | [], .nil => ()
  | _ :: _, .cons a as => (a, toCtrArgs as)

private theorem ctrEvalVecLin_toCtrArgs :
    ∀ {As : List (SType Unit)} (as : ElemTuple (semCtx errSemG As)),
      ctrEvalVecLin (iterArr As errBase) (toCtrArgs as) = evalVecLinST errSemG (B := errBase) as
  | [], .nil => rfl
  | _ :: _, .cons _ as => congrArg (_ ≫ ·) (ctrEvalVecLin_toCtrArgs as)

private theorem ctrArgsOk_toCtrArgs : ∀ {As : List (SType Unit)}
    (Ms : WTermTuple id id ([.base ()] : List (PType Unit)) As)
    (as : ElemTuple (semCtx errSemG As)), simWTermTuple errSemG id id (fun _ _ _ => True)
    (fun _ A _ f g => ctrBowtieBase A f g) Ms as → ctrArgsOk (iterArr As errBase) (toCtrArgs as)
  | [], .nil, .nil, _ => by rw [ctrArgsOk]; trivial
  | E :: _, .cons M Ms, .cons a as, h => by
    rcases (simWTermTuple_cons ..).mp h with ⟨h1, h2⟩
    rw [ctrArgsOk]; exact ⟨(ctrRel_iff E).1 M a |>.mp h1, ctrArgsOk_toCtrArgs Ms as h2⟩

private theorem ctrBowtie_bind_evalVec : ∀ {D A : SType Unit}
    {h : (bang (C := RelCat.{0})).obj (semType errSemG A) ⟶ semType errSemG D}
    {g : (dual (C := RelCat.{0})).obj (.op (semType errSemG D)) ⟶
      (dual (C := RelCat.{0})).obj (.op (semType errSemG A))} (as : CtrArgs D),
    ctrBowtie D A h g → ctrArgsOk D as →
    ctrBowtieBase A (prom h ≫ ctrEvalVec D as) (dualMap (ctrEvalVecLin D as) ≫ g)
  | .base u, _, _, _, _, hK, _ => by cases u; rw [ctrBowtie] at hK; simpa
      [ctrEvalVec, ctrEvalVecLin, prom_comp_d, dualMap_id] using hK
  | .arr E F, _, h, g, (a, as), hK, hok => by
    rw [ctrBowtie] at hK; rw [ctrArgsOk] at hok
    have hIH := ctrBowtie_bind_evalVec as (hK a hok.1) hok.2
    have hf : prom (coKlRestr h a) ≫ ctrEvalVec F as =
        prom h ≫ ctrEvalVec (.arr E F) (a, as) := by
      rw [ctrEvalVec, ctrEvalVec, ctrEvalVecLin, prom_comp_d_assoc, prom_comp_d_assoc,
        coKlRestr_def, ← Category.assoc, ← comp_restr, Category.comp_id]
    have hg : dualMap (ctrEvalVecLin F as) ≫ dualMap (restr (dualHom g) (bangPt a)) =
        dualMap (ctrEvalVecLin (.arr E F) (a, as)) ≫ g := by
      rw [ctrEvalVecLin, ← dualMap_comp, ← Category.comp_id (dualHom g), comp_restr,
        Category.assoc, dualMap_comp, dualMap_dualHom]
    rwa [hf, hg] at hIH

private theorem ctrGroundRules : GroundRules errSemG id id (Δ₀ := [.base ()])
    (fun _ _ _ => True) (fun _ A _ f g => ctrBowtieBase A f g) where
  sim_eqv _ _ _ _ _ _ := trivial
  bowtie_eqv _ _ _ _ _ _ _ h := h
  bowtie_zero _ _ _ := by rw [ctrBowtieBase]; exact Or.inl rfl
  bowtie_add _ A _ _ _ g₁ g₂ h₁ h₂ := by
    rw [ctrBowtieBase] at h₁ h₂ ⊢
    rcases h₁ with rfl | ⟨as₁, ok₁, hf₁, hg₁⟩; · simpa using h₂
    rcases h₂ with rfl | ⟨as₂, _, hf₂, hg₂⟩; · simpa using Or.inr ⟨as₁, ok₁, hf₁, hg₁⟩
    have hl : ctrEvalVecLin A as₁ = ctrEvalVecLin A as₂ := relHom_ext fun x y => by
      let x' : @id (Type 0) (semType (C := RelCat.{0}) errSemG A) := x
      have hEq := congrArg (fun u : (bang (C := RelCat.{0})).obj (semType errSemG A) ⟶ _ =>
        (({x'} : Multiset _), y) ∈ u.rel) (hf₁.symm.trans hf₂)
      have hd (l : semType errSemG A ⟶ semType errSemG errBase) :
          (({x'} : Multiset _), y) ∈ (d (semType errSemG A) ≫ l).rel ↔ (x, y) ∈ l.rel :=
        (RelCat.Hom.rel_comp_apply₂ _ _ _ _).trans ⟨fun ⟨a, ha, hly⟩ => by
          have ha' : ({x'} : Multiset _) = {a} := ha
          have hax : a = x := (Multiset.mem_singleton.mp
            (ha' ▸ Multiset.mem_singleton_self x')).symm
          exact hax ▸ hly, fun h => ⟨x', rfl, h⟩⟩
      exact ⟨fun h => (hd _).mp (hEq.mp ((hd _).mpr h)),
        fun h => (hd _).mp (hEq.mpr ((hd _).mpr h))⟩
    rw [show g₁ + g₂ = g₁ from relHom_ext fun x y => by
      rw [relHom_add_rel, hg₁, hg₂, hl]; exact or_self_iff]
    exact Or.inr ⟨as₁, ok₁, hf₁, hg₁⟩
  bowtie_bind u D A _ _ h g _ _ hK hM := by
    cases u; rw [ctrBowtieBase] at hM; rcases hM with rfl | ⟨as, ok, rfl, rfl⟩
    · rw [Limits.zero_comp, ctrBowtieBase]; exact Or.inl rfl
    · exact ctrBowtie_bind_evalVec as ((ctrRel_iff D).2 A _ h g |>.mp hK) ok
  bowtie_d u := by cases u; rw [ctrBowtieBase]; exact Or.inr ⟨(), by rw [ctrArgsOk]; trivial,
    by simp [ctrEvalVec, ctrEvalVecLin], by simp [ctrEvalVecLin, dualMap_id]⟩
  bowtie_eval u A₁ As M₁ Ms a₁ as h1 hs := by
    cases u; rw [ctrBowtieBase]; refine Or.inr ⟨(a₁, toCtrArgs as), by rw [ctrArgsOk]; exact
      ⟨(ctrRel_iff A₁).1 M₁ a₁ |>.mp h1, ctrArgsOk_toCtrArgs Ms as hs⟩, ?_, ?_⟩
    · rw [evalVecST_def, ← ctrEvalVecLin_toCtrArgs (As := A₁ :: As) (.cons a₁ as)]; rfl
    · rw [pushforwardAt_evalVecST, ← ctrEvalVecLin_toCtrArgs (As := A₁ :: As) (.cons a₁ as)]; rfl

private abbrev relZero0 : Multiset (@id (Type 0) (0 : RelCat.{0})) := 0

private theorem rel_eq_zero0 (k : Multiset (@id (Type 0) (0 : RelCat.{0}))) : k = relZero0 :=
  Multiset.eq_zero_iff_forall_notMem.mpr fun x _ => isEmpty_zero_relCat.false x

private theorem rel_uncurryElem_rel {E F : RelCat.{0}} (f : (bang (C := RelCat.{0})).obj
      (0 : RelCat.{0}) ⟶ ((bang (C := RelCat.{0})).obj E ⟶[RelCat.{0}] F))
    (m : (bang (C := RelCat.{0})).obj E) (y : F) :
    (m, y) ∈ (uncurryElem f).rel ↔ (relZero0, (m, y)) ∈ f.rel := by
  rw [uncurryElem_def]; constructor
  · rintro ⟨⟨m', ⟨⟨⟩⟩⟩, hm, hunc⟩; have hm1 : m = m' := congrArg Prod.fst hm; subst hm1
    rcases (relCat_uncurry_rel _ (m, ULift.up PUnit.unit) y).mp hunc with ⟨k, _, hf⟩
    exact rel_eq_zero0 k ▸ hf
  · exact fun hf => ⟨(m, ULift.up PUnit.unit), rfl,
      (relCat_uncurry_rel _ (m, ULift.up PUnit.unit) y).mpr ⟨relZero0, rfl, hf⟩⟩

private theorem rel_coKlRestr_rel {A E F : RelCat.{0}} (f : (bang (C := RelCat.{0})).obj A ⟶
      ((bang (C := RelCat.{0})).obj E ⟶[RelCat.{0}] F))
    (e : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ E)
    (m : (bang (C := RelCat.{0})).obj A) (y : F) : (m, y) ∈ (coKlRestr f e).rel ↔
      ∃ n : (bang (C := RelCat.{0})).obj E, (relZero0, n) ∈ (prom e).rel ∧ (m, (n, y)) ∈ f.rel := by
  rw [coKlRestr_def, restr_def, bangPt_def]; constructor
  · rintro ⟨⟨⟨⟨⟩⟩, m'⟩, hm, ⟨n, m''⟩, ⟨⟨k, _, hpe⟩, hm'⟩, hunc⟩
    have hm1 : m = m' := congrArg Prod.snd hm
    have hm2 : m' = m'' := (RelCat.Hom.rel_id_apply₂ m' m'').mp hm'; subst hm1; subst hm2
    exact ⟨n, rel_eq_zero0 k ▸ hpe, (relCat_uncurry_rel f (n, m) y).mp hunc⟩
  · exact fun ⟨n, hpe, hf⟩ => ⟨(ULift.up PUnit.unit, m), rfl, (n, m), ⟨⟨relZero0, rfl, hpe⟩, rfl⟩,
      (relCat_uncurry_rel f (n, m) y).mpr hf⟩

private abbrev ctrU1 : Multiset Unit := {()}

private def ctrAZ : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶
    semType errSemG (.arr errBase (.arr errBase errBase)) :=
  RelCat.Hom.ofRel { mp | mp.2 = (ctrU1, (ctrU1, ())) }

private def ctrAY : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ semType errSemG errBase :=
  RelCat.Hom.ofRel { _p | True }

private def ctrM : STerm [.arr errBase (.arr errBase errBase), errBase] errBase :=
  .app (.app (.var .here) (.var (.there .here))) (.var (.there .here))

private def ctrF :
    (bang (C := RelCat.{0})).obj (semType errSemG errBase) ⟶ semType errSemG errBase :=
  fixOthers (evalSTerm errSemG ctrM) (.cons ctrAZ (.cons ctrAY .nil)) (.there .here)

private theorem ctrProm1 (e : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶
    semType errSemG errBase) : (relZero0, ctrU1) ∈ (prom e).rel ↔ (relZero0, ()) ∈ e.rel := by
  rw [prom_def]; refine (RelCat.Hom.rel_comp_apply₂ _ _ _ _).trans ⟨fun ⟨M, _, hr⟩ => ?_,
    fun he => ⟨({relZero0} : Multiset (Multiset (@id (Type 0) (0 : RelCat.{0})))),
      (Multiset.sum_singleton relZero0).symm, Multiset.Rel.cons (r := fun
        (k : Multiset (@id (Type 0) (0 : RelCat.{0}))) b => (k, b) ∈ e.rel) he .zero⟩⟩
  change Multiset.Rel (fun k b => (k, b) ∈ e.rel) M (() ::ₘ 0) at hr
  rcases Multiset.rel_cons_right.mp hr with ⟨k, _, hk, _, _⟩; exact rel_eq_zero0 k ▸ hk

private theorem ctrDOr0 (u : (bang (C := RelCat.{0})).obj (semType errSemG errBase) ⟶
      semType errSemG errBase) (e : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶
      semType errSemG errBase) : (u = d (semType errSemG errBase) ∨ u = 0) →
      ctrBowtieBase errBase u (dualMap (pushforwardAt u e)) := by
  rintro (rfl | rfl) <;> rw [ctrBowtieBase]
  · exact Or.inr ⟨(), by rw [ctrArgsOk]; trivial, by simp [ctrEvalVec, ctrEvalVecLin],
      by simp [ctrEvalVecLin, pushforwardAt_d, dualMap_id]⟩
  · left; simp [pushforwardAt_def, partialDeriv_def]

private theorem ctrAZ_sim : ctrSim (.arr errBase (.arr errBase errBase)) ctrAZ := by
  rw [ctrSim]; intro e₁ _; refine ⟨?_, ?_⟩
  · rw [ctrSim]; intro e₂ _; refine ⟨by rw [ctrSim]; trivial, ?_⟩
    rw [ctrBowtie]; refine ctrDOr0 _ e₂ ?_; by_cases he₁ : (relZero0, ()) ∈ e₁.rel
    · left; refine relHom_ext fun m ⟨⟩ => (rel_uncurryElem_rel _ _ _).trans ⟨fun h => by
        rcases (rel_coKlRestr_rel ctrAZ e₁ relZero0 (m, ())).mp h with ⟨_, _, ha⟩
        exact congrArg (fun p => p.2.1) ha, fun hm => (rel_coKlRestr_rel ctrAZ e₁ relZero0
          (m, ())).mpr ⟨ctrU1, (ctrProm1 e₁).mpr he₁, congrArg (ctrU1, ·, ()) hm⟩⟩
    · right; refine relHom_ext fun m ⟨⟩ => ⟨fun h => by
        rcases (rel_coKlRestr_rel ctrAZ e₁ relZero0 (m, ())).mp
          ((rel_uncurryElem_rel _ _ _).mp h) with ⟨n, hpn, ha⟩
        have hn : n = ctrU1 := congrArg Prod.fst ha; exact he₁ ((ctrProm1 e₁).mp (hn ▸ hpn)),
        fun h => ((relHom_zero_rel m ()).mp h).elim⟩
  · rw [ctrBowtie]; intro e₂ _; rw [ctrBowtie, dualHom_dualMap, pushforwardAt_coKlRestr]
    refine ctrDOr0 _ e₁ ?_; by_cases he₂ : (relZero0, ()) ∈ e₂.rel
    · left; refine relHom_ext fun m ⟨⟩ => (rel_coKlRestr_rel _ _ _ _).trans
        ⟨fun ⟨_, _, ha⟩ => congrArg Prod.fst ((rel_uncurryElem_rel ctrAZ _ _).mp ha),
         fun hm => ⟨ctrU1, (ctrProm1 e₂).mpr he₂, (rel_uncurryElem_rel ctrAZ _ _).mpr
           (by change (m, (ctrU1, ())) = _; exact congrArg (·, (ctrU1, ())) hm)⟩⟩
    · right; refine relHom_ext fun m ⟨⟩ => ⟨fun h => by
        rcases (rel_coKlRestr_rel _ _ _ _).mp h with ⟨n, hpn, ha⟩
        have hn : n = ctrU1 := congrArg (fun p => p.2.1) ((rel_uncurryElem_rel ctrAZ _ _).mp ha)
        exact he₂ ((ctrProm1 e₂).mp (hn ▸ hpn)), fun h => ((relHom_zero_rel m ()).mp h).elim⟩

private abbrev ctrFExpr :=
  let X := (bang (C := RelCat.{0})).obj (semType errSemG errBase)
  ctr (semType errSemG errBase) ≫ (𝟙 X ⊗ₘ (ctr (semType errSemG errBase) ≫
    (𝟙 X ⊗ₘ (wkn (semType errSemG errBase) ≫ (seelyUnit (C := RelCat.{0})).hom ≫ ctrAZ)) ≫
    (ihom.ev X).app (semType errSemG (.arr errBase errBase)))) ≫
    (ihom.ev X).app (semType errSemG errBase)

private theorem ctrF_eq : ctrF = ctrFExpr := by
  dsimp only [ctrF, ctrM, ctrFExpr]; rw [evalSTerm_app, evalSTerm_app, evalSTerm_var, evalSTerm_var,
    varToCtxVar_here, varToCtxVar_there, varToCtxVar_here, fixOthers_evalApp, fixOthers_evalApp,
    fixOthers_ctxProj_self, fixOthers_ctxProj_ne _ .here (.there .here) (by simp), prom_d,
    ElemTuple.get_here]

private theorem ctrF_not_bowtie :
    ¬ ctrBowtieBase errBase ctrF (dualMap (pushforwardAt ctrF ctrAY)) := by
  let X := (bang (C := RelCat.{0})).obj (semType errSemG errBase)
  have hev (Y : RelCat.{0}) p y : (p, y) ∈ ((ihom.ev X).app Y).rel ↔ p.2 = (p.1, y) := by
    have h := relCat_uncurry_rel (𝟙 (X ⟶[RelCat.{0}] Y)) p y
    rw [MonoidalClosed.uncurry_id_eq_ev] at h; exact h.trans (RelCat.Hom.rel_id_apply₂ p.2 _)
  have hf_rel : ∀ m : Multiset Unit, (m, ()) ∈ ctrF.rel ↔ m = ctrU1 + ctrU1 := fun m => by
    rw [ctrF_eq]; constructor
    · rintro ⟨⟨(m₁ : Multiset Unit), (m₂ : Multiset Unit)⟩, hm, ⟨(m₁' : Multiset Unit), p⟩,
        ⟨hm1, ⟨⟨(k₁ : Multiset Unit), (k₂ : Multiset Unit)⟩, hk, ⟨(k₁' : Multiset Unit), q⟩,
          ⟨hk1, ⟨⟨⟨⟩⟩, hk2, ⟨_, _, haZ⟩⟩⟩, hev1⟩⟩, hev2⟩
      change m = m₁ + m₂ at hm; change m₂ = k₁ + k₂ at hk; change k₂ = 0 at hk2
      have hq : (k₁', p) = (ctrU1, (ctrU1, ())) := ((hev _ _ _).mp hev1).symm.trans haZ
      have hp : (m₁', ()) = (ctrU1, ()) := ((hev _ _ _).mp hev2).symm.trans (congrArg Prod.snd hq)
      rw [hm, (RelCat.Hom.rel_id_apply₂ m₁ m₁').mp hm1, hk, (RelCat.Hom.rel_id_apply₂ k₁ k₁').mp
        hk1, hk2, add_zero, (by exact congrArg Prod.fst hp : m₁' = ctrU1),
        (by exact congrArg Prod.fst hq : k₁' = ctrU1)]
    · rintro rfl; exact ⟨(ctrU1, ctrU1), rfl, (ctrU1, (ctrU1, ())), ⟨rfl, ⟨(ctrU1,
        (0 : Multiset Unit)), (add_zero ctrU1).symm, (ctrU1, (ctrU1, (ctrU1, ()))),
        ⟨rfl, ⟨ULift.up PUnit.unit, rfl, relZero0, rfl, rfl⟩⟩, (hev _ _ _).mpr rfl⟩⟩,
        (hev _ _ _).mpr rfl⟩
  have hpf : ((), ()) ∈ (pushforwardAt ctrF ctrAY).rel := by
    rw [pushforwardAt_def, partialDeriv_def, derivingTrans_def, bangPt_def]
    exact ⟨((), ULift.up PUnit.unit), rfl, ((), ctrU1), ⟨rfl, relZero0, rfl,
      (ctrProm1 ctrAY).mpr trivial⟩, ctrU1 + ctrU1, ⟨(ctrU1, ctrU1), ⟨rfl, rfl⟩, rfl⟩,
      (hf_rel _).mpr rfl⟩
  rw [ctrBowtieBase]; rintro (h0 | ⟨w, _, hd, _⟩)
  · exact (relHom_zero_rel.{0} () ()).mp
      ((congrArg (fun u => ((), ()) ∈ u.rel) h0).mp (by rw [dualMap_def]; exact hpf))
  · have h1 : (ctrU1, ()) ∈ ctrF.rel := (congrArg (fun u => (ctrU1, ()) ∈ u.rel) hd).mpr
      (by simp only [ctrEvalVec, ctrEvalVecLin, Category.comp_id]; rfl)
    exact absurd (congrArg Multiset.card ((hf_rel ctrU1).mp h1)) (by decide)

/-- **Erratum counterexample to Theorem 2.6(2) and Corollary 2.7 without `BowtieFstIrrel`**
(`main.tex` lines 473–489, 550–552): in `RelCat.{0}` over `⟨Unit⟩` with `M = z y y` and `j = y`,
there exist `simBase`, `bowtieBase` satisfying `GroundRules` (Figure `fig:rules`), `simTuple σ
as`, and `bowtieRel K h g`, for which BOTH `dial_rev_cor` AND `main_logical_relations_counter`
fail. -/
theorem main_logical_relations_counterexample :
    let B0 : SType Unit := errBase
    let Bin : SType Unit := .arr B0 (.arr B0 B0)
    let Γ : List (SType Unit) := [Bin, B0]
    let M : STerm Γ B0 := .app (.app (.var .here) (.var (.there .here))) (.var (.there .here))
    let j : Var Γ B0 := .there .here
    let Δ₀ : List (PType Unit) := [.base ()]
    ∃ (simBase : SimBase errSemG id id Δ₀) (bowtieBase : BowtieBase errSemG id id Δ₀)
      (σ : ∀ {D : SType Unit}, Var Γ D → PTerm Δ₀ (WType id id D))
      (as : ElemTuple (semCtx errSemG Γ))
      (K : PTerm Δ₀ (.arr (CType id id B0) (.mon (CType id id B0))))
      (h : (bang (C := RelCat.{0})).obj (semType errSemG B0) ⟶ semType errSemG B0)
      (g : (dual (C := RelCat.{0})).obj (.op (semType errSemG B0)) ⟶
        (dual (C := RelCat.{0})).obj (.op (semType errSemG B0))),
      GroundRules errSemG id id simBase bowtieBase ∧
      simTuple errSemG id id simBase bowtieBase σ as ∧
      bowtieRel errSemG id id simBase bowtieBase B0 B0 K h g ∧
      ¬ bowtieRel errSemG id id simBase bowtieBase B0 B0
          ((M.dialC id id j).subst (toWSubst id id σ))
          (fixOthers (evalSTerm errSemG M) as (varToCtxVar errSemG j))
          (dualMap (pushforwardAt (fixOthers (evalSTerm errSemG M) as (varToCtxVar errSemG j))
            (as.get (varToCtxVar errSemG j)))) ∧
      ¬ bowtieRel errSemG id id simBase bowtieBase B0 B0
          (.lam (.bind (.app ((M.dialC id id j).subst (toWSubst id id σ)).wk (.var .here))
            K.wk))
          (prom h ≫ fixOthers (evalSTerm errSemG M) as (varToCtxVar errSemG j))
          (dualMap (pushforwardAt (fixOthers (evalSTerm errSemG M) as (varToCtxVar errSemG j))
            (as.get (varToCtxVar errSemG j))) ≫ g) := by
  refine ⟨fun _ _ _ => True, fun _ A _ f g => ctrBowtieBase A f g, fun {D} _ => ctrInhabW D,
    .cons ctrAZ (.cons ctrAY .nil), .lam (.ret (.var .here)), d (semType errSemG errBase), 𝟙 _,
    ctrGroundRules, ?_, bowtieRel_d errSemG id id ctrGroundRules errBase, ?_, ?_⟩
  · rw [simTuple_def]; intro D x; cases x with
    | here =>
      rw [varToCtxVar_here, ElemTuple.get_here]; exact ((ctrRel_iff _).1 _ ctrAZ).mpr ctrAZ_sim
    | there x => cases x with | here => exact (simRel_base ..).mpr trivial | there x => nomatch x
  · intro hbot; exact ctrF_not_bowtie (by simpa [ctrF, ctrM] using (bowtieRel_base ..).mp hbot)
  · intro hbot
    exact ctrF_not_bowtie (by simpa [ctrF, ctrM, prom_d] using (bowtieRel_base ..).mp hbot)

private theorem ctrM1_eq :
    let M1 : STerm [.arr errBase (.arr errBase errBase)] (.arr errBase errBase) :=
      .lam (.app (.app (.var (.there .here)) (.var .here)) (.var .here))
    uncurryElem (evalAt (evalSTerm errSemG M1) (.cons ctrAZ .nil)) = ctrF := by
  intro M1; rw [evalSTerm_lam, uncurryElem_evalAt_ctxLam _ _ ctrAY, ctrF_eq]; dsimp only [M1,
    ctrFExpr]; rw [evalSTerm_app, evalSTerm_app, evalSTerm_var, evalSTerm_var, varToCtxVar_here,
    varToCtxVar_there, varToCtxVar_here, fixOthers_evalApp, fixOthers_evalApp,
    fixOthers_ctxProj_self, fixOthers_ctxProj_ne _ (.there .here) .here (by simp), prom_d,
    ElemTuple.get_there, ElemTuple.get_here]

/-- **Counterexample to Theorem 2.6(1) without `BowtieFstIrrel`** (`main.tex` line 456) on
`M = λ w. z w w` in `RelCat.{0}` under `ctrGroundRules`. -/
theorem main_logical_relations_part1_counterexample :
    let B0 : SType Unit := errBase
    let Bin : SType Unit := .arr B0 (.arr B0 B0)
    let Γ : List (SType Unit) := [Bin]
    let M : STerm Γ (.arr B0 B0) :=
      .lam (.app (.app (.var (.there .here)) (.var .here)) (.var .here))
    let Δ₀ : List (PType Unit) := [.base ()]
    ∃ (simBase : SimBase errSemG id id Δ₀) (bowtieBase : BowtieBase errSemG id id Δ₀)
      (σ : ∀ {D : SType Unit}, Var Γ D → PTerm Δ₀ (WType id id D))
      (as : ElemTuple (semCtx errSemG Γ)),
      GroundRules errSemG id id simBase bowtieBase ∧
      simTuple errSemG id id simBase bowtieBase σ as ∧
      ¬ simRel errSemG id id simBase bowtieBase (.arr B0 B0)
          ((M.dialW id id).subst (toWSubst id id σ)) (evalAt (evalSTerm errSemG M) as) := by
  refine ⟨fun _ _ _ => True, fun _ A _ f g => ctrBowtieBase A f g, fun {D} _ => ctrInhabW D,
    .cons ctrAZ .nil, ctrGroundRules, ?_, ?_⟩
  · rw [simTuple_def]; intro D x; cases x with
    | here =>
      rw [varToCtxVar_here, ElemTuple.get_here]; exact ((ctrRel_iff _).1 _ ctrAZ).mpr ctrAZ_sim
    | there x => nomatch x
  · intro hsim; have hsim' := ((ctrRel_iff _).1 _ _).mp hsim; rw [ctrSim] at hsim'
    have hbow := (hsim' ctrAY (by rw [ctrSim]; trivial)).2
    rw [ctrM1_eq, ctrBowtie] at hbow; exact ctrF_not_bowtie hbow

/-- **Counterexample to parameterized Remark 2.8 without `BowtieFstIrrel`**: both Part 1 and
Part 2 of `dial_rev_single_var_ctx` fail on `RelCat.{0}` under `ctrGroundRules`. -/
theorem dial_rev_single_var_ctx_counterexample :
    let B0 : SType Unit := errBase
    let Bin : SType Unit := .arr B0 (.arr B0 B0)
    let M₁ : STerm [Bin] (.arr B0 B0) :=
      .lam (.app (.app (.var (.there .here)) (.var .here)) (.var .here))
    let M₂ : STerm [B0] (.arr Bin B0) :=
      .lam (.app (.app (.var .here) (.var (.there .here))) (.var (.there .here)))
    let Δ₀ : List (PType Unit) := [.base ()]
    ∃ (simBase : SimBase errSemG id id Δ₀) (bowtieBase : BowtieBase errSemG id id Δ₀)
      (N₂ : PTerm Δ₀ (WType id id B0))
      (a₂ : (bang (C := RelCat.{0})).obj (0 : RelCat.{0}) ⟶ semType errSemG B0),
      GroundRules errSemG id id simBase bowtieBase ∧
      simRel errSemG id id simBase bowtieBase B0 N₂ a₂ ∧
      ¬ simRel errSemG id id simBase bowtieBase (.arr Bin (.arr B0 B0))
          (((STerm.lam M₁).dialW id id).ren nilPRen) (evalSTerm errSemG (.lam M₁)) ∧
      ¬ bowtieRel errSemG id id simBase bowtieBase (.arr Bin B0) B0
          (.app (.lam ((M₂.dialC id id .here).ren (liftRen nilPRen))) N₂)
          (evalSingle errSemG M₂) (dualMap (pushforwardAt (evalSingle errSemG M₂) a₂)) := by
  refine ⟨fun _ _ _ => True, fun _ A _ f g => ctrBowtieBase A f g, ctrInhabW errBase, ctrAY,
    ctrGroundRules, (simRel_base ..).mpr trivial, ?_, ?_⟩
  · intro hsim
    let M₁ : STerm [.arr errBase (.arr errBase errBase)] (.arr errBase errBase) :=
      .lam (.app (.app (.var (.there .here)) (.var .here)) (.var .here))
    have hsim' := ((ctrRel_iff _).1 _ _).mp hsim; rw [ctrSim] at hsim'
    have h1 := (hsim' ctrAZ ctrAZ_sim).1
    rw [evalSTerm_lam, ← evalAt_nil (ctxLam (evalSTerm errSemG M₁)), coKlRestr_evalAt_ctxLam,
      ctrSim] at h1
    have hbow := (h1 ctrAY (by rw [ctrSim]; trivial)).2
    rw [ctrM1_eq, ctrBowtie] at hbow; exact ctrF_not_bowtie hbow
  · intro hbow; have hbow' := ((ctrRel_iff _).2 _ _ _ _).mp hbow; rw [ctrBowtie] at hbow'
    have h0 := hbow' ctrAZ ctrAZ_sim
    rw [show (((STerm.var .here).app (.var (.there .here))).app (.var (.there .here))) =
      ctrM from rfl, dualHom_dualMap, evalSingle_eq_fixOthers, evalSTerm_lam,
      coKlRestr_fixOthers_ctxLam, ← ElemTuple.get_here ctrAY .nil,
      restr_pushforwardAt_fixOthers_ctxLam, ElemTuple.get_here] at h0
    change ctrBowtie _ _ ctrF (dualMap (pushforwardAt ctrF ctrAY)) at h0
    rw [ctrBowtie] at h0; exact ctrF_not_bowtie h0

end MainTheoremCounterexample

end Papers.arxiv_2410_22494
