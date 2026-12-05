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

public import Papers.arxiv_2410_22494.Lenses
public import Papers.arxiv_2410_22494.Syntax

/-!
# Dialectica Program Transformation, Functor to Lenses, and Functor to Dialectica

This module formalizes Pédrot's syntactic Dialectica transformation from the simply typed
$\lambda$-calculus (`STLC`) into $\mathcal{P}_{\mathrm{dial}}$ (`PCalc`), together with its
renaming, simultaneous substitution (reverse chain rule), $\beta\eta$-soundness, and categorical
realization as functors into Euclidean lenses and Dialectica categories from Sections 2.1 and 4.2
of Barbarossa (`arXiv:2410.22494`):

* **Dialectica type transformation (Figure `fig:WC`)**: `WType` ($W$) and `CType` ($C$).
* **Dialectica term transformation (Figure `fig:dial`)**: `STerm.dialW` ($M^\bullet$) and
  `STerm.dialC` ($M_y$).
* **Renaming, simultaneous substitution, and soundness**: `STerm.dialW_ren`, `STerm.dialC_ren`,
  `STerm.dialW_subst`, `STerm.dialC_subst`, `STerm.dialW_subst1`, `STerm.dialC_subst1`,
  `SEqv.dialW`, and `SEqv.dialC`.
* **Proposition 4.7 (`prop:dial_to_ElensP`) & Figure `fig:LensPcat`**: `dialToELens`,
  `dial_lens_isPullback`, and `dial_lens_triangle`.
* **Corollary 4.8 (`cor:dial=functor`)**: `dialToEDial`, explicit component characterizations, and
  the specialization $z := \langle x, [y] \rangle$ recovering $M_x$.
-/

public section

namespace Papers.arxiv_2410_22494

open CategoryTheory CategoryTheory.Limits

universe u v w

/-! ### 1. Dialectica Type Transformation (Figure `fig:WC`) -/

section TypeTransformation

mutual
/-- Witness type $W(A)$ of a simple type $A$ (Figure `fig:WC`). -/
@[expose]
def WType {G : Type u} {G_P : Type v} (αW αC : G → G_P) : SType G → PType G_P
  | .base α => .base (αW α)
  | .arr E F =>
    .prod (.arr (WType αW αC E) (WType αW αC F))
      (.arr (.prod (WType αW αC E) (CType αW αC F)) (.mon (CType αW αC E)))

/-- Counter type $C(A)$ of a simple type $A$ (Figure `fig:WC`). -/
@[expose]
def CType {G : Type u} {G_P : Type v} (αW αC : G → G_P) : SType G → PType G_P
  | .base α => .base (αC α)
  | .arr E F => .prod (WType αW αC E) (CType αW αC F)
end

@[simp]
theorem WType_base {G : Type u} {G_P : Type v} (αW αC : G → G_P) (α : G) :
    WType αW αC (.base α) = .base (αW α) := rfl

@[simp]
theorem WType_arr {G : Type u} {G_P : Type v} (αW αC : G → G_P) (E F : SType G) :
    WType αW αC (.arr E F) =
      .prod (.arr (WType αW αC E) (WType αW αC F))
        (.arr (.prod (WType αW αC E) (CType αW αC F)) (.mon (CType αW αC E))) := rfl

@[simp]
theorem CType_base {G : Type u} {G_P : Type v} (αW αC : G → G_P) (α : G) :
    CType αW αC (.base α) = .base (αC α) := rfl

@[simp]
theorem CType_arr {G : Type u} {G_P : Type v} (αW αC : G → G_P) (E F : SType G) :
    CType αW αC (.arr E F) = .prod (WType αW αC E) (CType αW αC F) := rfl

end TypeTransformation

/-! ### 2. Dialectica Term Transformation (Figure `fig:dial`) -/

section TermTransformation

/-- Computable decision of equality vs. distinct De Bruijn indices for two variables in the same
context (computable counterpart of `Var.eq_or_toNat_ne`). -/
@[expose]
def Var.decideEq {α : Type u} :
    ∀ {Γ : List α} {A B : α} (x : Var Γ B) (y : Var Γ A),
      PSum (Σ' h : B = A, h ▸ x = y) (x.toNat ≠ y.toNat)
  | _ :: _, _, _, .here, .here => .inl ⟨rfl, rfl⟩
  | _ :: _, _, _, .here, .there _ => .inr (by simp [Var.toNat])
  | _ :: _, _, _, .there _, .here => .inr (by simp [Var.toNat])
  | _ :: _, _, _, .there x, .there y =>
    match Var.decideEq x y with
    | .inl ⟨h, hxy⟩ => .inl ⟨h, by subst h; cases hxy; rfl⟩
    | .inr h => .inr (by simpa [Var.toNat] using h)

theorem Var.decideEq_self {α : Type u} {Γ : List α} {A : α} (x : Var Γ A) :
    Var.decideEq x x = .inl ⟨rfl, rfl⟩ := by
  induction x with
  | here => rfl
  | there x ih => simp [Var.decideEq, ih]

/-- Uncurry helper $\lambda \pi.\, (\lambda x.\, K)\,\pi^1\,\pi^2$ used in Figure `fig:dial`. -/
@[expose]
def PTerm.uncurryLam {G_P : Type v} {Γ : List (PType G_P)} {E F R : PType G_P}
    (K : PTerm (E :: Γ) (.arr F R)) : PTerm Γ (.arr (.prod E F) R) :=
  .lam (.app (.app (PTerm.lam K).wk (.fst (.var .here))) (.snd (.var .here)))

theorem PTerm.uncurryLam_ren {G_P : Type v} {Γ Δ : List (PType G_P)} {E F R : PType G_P}
    (ρ : Ren Γ Δ) (K : PTerm (E :: Γ) (.arr F R)) :
    (PTerm.uncurryLam K).ren ρ = PTerm.uncurryLam (K.ren (liftRen ρ)) :=
  congrArg (fun t => PTerm.lam (.app (.app t (.fst (.var .here))) (.snd (.var .here))))
    (PTerm.wk_ren ρ (.lam K))

theorem PTerm.uncurryLam_wk {G_P : Type v} {Γ : List (PType G_P)} {B E F R : PType G_P}
    (K : PTerm (E :: Γ) (.arr F R)) :
    (PTerm.uncurryLam K).wk (B := B) = PTerm.uncurryLam (K.ren (liftRen (Var.there (B := B)))) :=
  PTerm.uncurryLam_ren _ K

theorem PTerm.uncurryLam_subst {G_P : Type v} {Γ Δ : List (PType G_P)} {E F R : PType G_P}
    (σ : PSubst Γ Δ) (K : PTerm (E :: Γ) (.arr F R)) :
    (PTerm.uncurryLam K).subst σ = PTerm.uncurryLam (K.subst (liftPSubst σ)) :=
  congrArg (fun t => PTerm.lam (.app (.app t (.fst (.var .here))) (.snd (.var .here))))
    (PTerm.wk_subst σ (.lam K))

/-- Combined witness and counter Dialectica translation of a simply typed $\lambda$-term
(Figure `fig:dial`). -/
@[expose]
def STerm.dial {G : Type u} {G_P : Type v} (αW αC : G → G_P) :
    ∀ {Γ : List (SType G)} {B : SType G},
      STerm Γ B →
        PProd
          (PTerm (Γ.map (WType αW αC)) (WType αW αC B))
          (∀ {A : SType G}, Var Γ A →
            PTerm (Γ.map (WType αW αC)) (.arr (CType αW αC B) (.mon (CType αW αC A))))
  | Γ, B, .var x =>
    ⟨.var (x.map (WType αW αC)), fun y =>
      match Var.decideEq x y with
      | .inl ⟨h, _⟩ =>
        h ▸ (.lam (.ret (.var .here)) :
          PTerm (Γ.map (WType αW αC)) (.arr (CType αW αC B) (.mon (CType αW αC B))))
      | .inr _ => .lam .zero⟩
  | _, _, .lam M =>
    let dM := M.dial αW αC
    ⟨.pair (.lam dM.1) (PTerm.uncurryLam (dM.2 .here)),
      fun y => PTerm.uncurryLam (dM.2 (.there y))⟩
  | _, _, .app P Q =>
    let dP := P.dial αW αC
    let dQ := Q.dial αW αC
    ⟨.app (.fst dP.1) dQ.1,
      fun y =>
        .lam (.add
          (.app (dP.2 y).wk (.pair dQ.1.wk (.var .here)))
          (.bind (.app (.snd dP.1.wk) (.pair dQ.1.wk (.var .here))) (dQ.2 y).wk))⟩

/-- Witness Dialectica translation $M^\bullet$ of a simply typed $\lambda$-term $M$
(Figure `fig:dial`). -/
@[expose]
def STerm.dialW {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {B : SType G} (M : STerm Γ B) :
    PTerm (Γ.map (WType αW αC)) (WType αW αC B) :=
  (M.dial αW αC).1

/-- Counter Dialectica translation $M_y$ of a simply typed $\lambda$-term $M$ with respect to a
context variable $y$ (Figure `fig:dial`). -/
@[expose]
def STerm.dialC {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {B A : SType G} (M : STerm Γ B) (y : Var Γ A) :
    PTerm (Γ.map (WType αW αC)) (.arr (CType αW αC B) (.mon (CType αW αC A))) :=
  (M.dial αW αC).2 y

@[simp]
theorem STerm.dialW_var {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {B : SType G} (x : Var Γ B) :
    (STerm.var x).dialW αW αC = .var (x.map (WType αW αC)) := rfl

@[simp]
theorem STerm.dialW_lam {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {E F : SType G} (M : STerm (E :: Γ) F) :
    (STerm.lam M).dialW αW αC =
      .pair (.lam (M.dialW αW αC)) (PTerm.uncurryLam (M.dialC αW αC .here)) := rfl

@[simp]
theorem STerm.dialW_app {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {E F : SType G} (P : STerm Γ (.arr E F)) (Q : STerm Γ E) :
    (STerm.app P Q).dialW αW αC = .app (.fst (P.dialW αW αC)) (Q.dialW αW αC) := rfl

@[simp]
theorem STerm.dialC_var_self {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {A : SType G} (x : Var Γ A) :
    (STerm.var x).dialC αW αC x = .lam (.ret (.var .here)) := by
  simp [STerm.dialC, STerm.dial, Var.decideEq_self]

theorem STerm.dialC_var_of_toNat_ne {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {B A : SType G} {x : Var Γ B} {y : Var Γ A} (h : x.toNat ≠ y.toNat) :
    (STerm.var x).dialC αW αC y = .lam .zero := by
  simp only [STerm.dialC, STerm.dial]
  cases hdec : Var.decideEq x y with
  | inl p =>
    rcases p with ⟨hBA, hxy⟩
    subst hBA
    subst hxy
    exact absurd rfl h
  | inr _ => rfl

@[simp]
theorem STerm.dialC_lam {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {E F A : SType G} (M : STerm (E :: Γ) F) (y : Var Γ A) :
    (STerm.lam M).dialC αW αC y = PTerm.uncurryLam (M.dialC αW αC (.there y)) := rfl

@[simp]
theorem STerm.dialC_app {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {E F A : SType G}
    (P : STerm Γ (.arr E F)) (Q : STerm Γ E) (y : Var Γ A) :
    (STerm.app P Q).dialC αW αC y =
      .lam (.add
        (.app (P.dialC αW αC y).wk (.pair (Q.dialW αW αC).wk (.var .here)))
        (.bind (.app (.snd (P.dialW αW αC).wk) (.pair (Q.dialW αW αC).wk (.var .here)))
          (Q.dialC αW αC y).wk)) := rfl

end TermTransformation

/-! ### 3. Equational and Context-Sum Helpers -/

section EqHelpers

private theorem PTerm.ren_liftRen_there_subst0_wk {G_P : Type v}
    {Γ : List (PType G_P)} {A B C : PType G_P} (M : PTerm (A :: Γ) C) (N : PTerm Γ A) :
    (M.ren (liftRen (A := A) (Var.there (B := B)))).subst0 (N.wk (B := B)) = (M.subst0 N).wk :=
  (PTerm.subst0_ren (Var.there (B := B)) M N).symm

private theorem PEqv.add_add_add_comm {G_P : Type v} {Γ : List (PType G_P)} {A : PType G_P}
    (a b c d : PTerm Γ (.mon A)) :
    PEqv (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) := by
  refine .trans (.add_assoc a b (.add c d)) ?_
  refine .trans (.add_cong (.refl a) (.symm (.add_assoc b c d))) ?_
  refine .trans (.add_cong (.refl a) (.add_cong (.add_comm b c) (.refl d))) ?_
  refine .trans (.add_cong (.refl a) (.add_assoc c b d)) ?_
  exact .symm (.add_assoc a c (.add b d))

private theorem PEqv.uncurryLam_app {G_P : Type v} {Γ : List (PType G_P)} {E F R : PType G_P}
    (K : PTerm (E :: Γ) (.arr F R)) (Z : PTerm Γ (.prod E F)) :
    PEqv (.app (PTerm.uncurryLam K) Z) (.app (K.subst0 (.fst Z)) (.snd Z)) := by
  refine .trans (.app_lam _ Z) ?_
  have heq :
      (PTerm.app (.app (PTerm.lam K).wk (.fst (.var .here))) (.snd (.var .here))).subst0 Z =
        .app (.app (.lam K) (.fst Z)) (.snd Z) :=
    congrArg (fun t => PTerm.app (.app t (.fst Z)) (.snd Z)) (PTerm.wk_subst0 (.lam K) Z)
  exact heq.symm ▸ .app_cong (.app_lam K (.fst Z)) (.refl (.snd Z))

private theorem PEqv.uncurryLam_app_pair {G_P : Type v} {Γ : List (PType G_P)} {E F R : PType G_P}
    (K : PTerm (E :: Γ) (.arr F R)) (P : PTerm Γ E) (Q : PTerm Γ F) :
    PEqv (.app (PTerm.uncurryLam K) (.pair P Q)) (.app (K.subst0 P) Q) :=
  .trans (PEqv.uncurryLam_app K (.pair P Q))
    (.app_cong (PEqv.subst0 (.refl K) (.fst_pair P Q)) (.snd_pair P Q))

private theorem PEqv.uncurryLam_cong {G_P : Type v} {Γ : List (PType G_P)} {E F R : PType G_P}
    {K₁ K₂ : PTerm (E :: Γ) (.arr F R)} (h : PEqv K₁ K₂) :
    PEqv (PTerm.uncurryLam K₁) (PTerm.uncurryLam K₂) :=
  .lam_cong (.app_cong (.app_cong (PEqv.lam_cong h).wk (.refl _)) (.refl _))

private theorem PEqv.uncurryLam_zero {G_P : Type v} {Γ : List (PType G_P)} {E F R : PType G_P} :
    PEqv (PTerm.uncurryLam (PTerm.lam (.zero : PTerm (F :: E :: Γ) (.mon R))))
      (.lam (.zero : PTerm ((.prod E F) :: Γ) (.mon R))) := by
  refine .lam_cong ?_
  have hwk :
      (PTerm.lam (PTerm.lam (.zero : PTerm (F :: E :: Γ) (.mon R)))).wk (B := .prod E F) =
        .lam (.lam .zero) := rfl
  rw [hwk]
  exact .trans (.app_cong (.app_lam _ _) (.refl _)) (.app_lam _ _)

private theorem PEqv.uncurryLam_eta {G_P : Type v} {Γ : List (PType G_P)} {E F R : PType G_P}
    (M : PTerm Γ (.arr (.prod E F) R)) :
    PEqv (PTerm.uncurryLam
        (.lam (.app M.wk.wk (.pair (.var (.there .here)) (.var .here))))) M := by
  refine .trans (.lam_cong ?_) (.lam_eta M)
  have hwk2 :
      (PTerm.lam (PTerm.lam (.app M.wk.wk
        (.pair (.var (.there .here)) (.var .here))))).wk (B := .prod E F) =
      .lam (.lam (.app ((M.wk (B := .prod E F)).wk (B := E)).wk
        (.pair (.var (.there .here)) (.var .here)))) :=
    congrArg (fun t => PTerm.lam (.lam (.app t (.pair (.var (.there .here)) (.var .here)))))
      ((PTerm.wk_ren _ _).trans (congrArg PTerm.wk (PTerm.wk_ren _ _)))
  rw [hwk2]
  refine .trans (.app_cong (.app_lam _ _) (.refl _)) ?_
  have hs1 :
      (PTerm.lam (.app ((M.wk (B := .prod E F)).wk (B := E)).wk
        (.pair (.var (.there .here)) (.var .here)))).subst0 (.fst (.var .here)) =
      .lam (.app (M.wk (B := .prod E F)).wk
        (.pair (.fst (.var (.there .here))) (.var .here))) :=
    congrArg (fun t => PTerm.lam (.app t (.pair (.fst (.var (.there .here))) (.var .here))))
      ((PTerm.wk_subst _ _).trans (congrArg PTerm.wk (PTerm.wk_subst0 _ _)))
  rw [hs1]
  refine .trans (.app_lam _ _) ?_
  have hs2 :
      (PTerm.app (M.wk (B := .prod E F)).wk
        (.pair (.fst (.var (.there .here))) (.var .here))).subst0 (.snd (.var .here)) =
      .app M.wk (.pair (.fst (.var .here)) (.snd (.var .here))) :=
    congrArg (fun t => PTerm.app t (.pair (.fst (.var .here)) (.snd (.var .here))))
      (PTerm.wk_subst0 M.wk (.snd (.var .here)))
  rw [hs2]
  exact .app_cong (.refl M.wk) (.pair_eta (.var .here))

/-- Finite monoidal sum of `PTerm`s indexed by all variables in a context `Γ`. -/
@[expose]
def sumVars {G : Type u} {G_P : Type v} {Ξ : List (PType G_P)} {D : PType G_P} :
    ∀ {Γ : List (SType G)}, (∀ {C}, Var Γ C → PTerm Ξ (.mon D)) → PTerm Ξ (.mon D)
  | [], _ => .zero
  | _ :: _, f => .add (f .here) (sumVars (fun x => f (.there x)))

@[simp]
theorem sumVars_nil {G : Type u} {G_P : Type v} {Ξ : List (PType G_P)} {D : PType G_P}
    (f : ∀ {C}, Var ([] : List (SType G)) C → PTerm Ξ (.mon D)) :
    sumVars f = .zero := rfl

@[simp]
theorem sumVars_cons {G : Type u} {G_P : Type v} {Ξ : List (PType G_P)} {D : PType G_P}
    {A : SType G} {Γ : List (SType G)} (f : ∀ {C}, Var (A :: Γ) C → PTerm Ξ (.mon D)) :
    sumVars f = .add (f .here) (sumVars (fun x => f (.there x))) := rfl

theorem sumVars_cong {G : Type u} {G_P : Type v} {Ξ : List (PType G_P)} {D : PType G_P}
    {Γ : List (SType G)} {f g : ∀ {C}, Var Γ C → PTerm Ξ (.mon D)}
    (h : ∀ {C} (x : Var Γ C), PEqv (f x) (g x)) :
    PEqv (sumVars f) (sumVars g) := by
  induction Γ with
  | nil => exact .refl .zero
  | cons _ _ ih => exact .add_cong (h .here) (ih (fun x => h (.there x)))

theorem sumVars_zero {G : Type u} {G_P : Type v} {Ξ : List (PType G_P)} {D : PType G_P}
    (Γ : List (SType G)) :
    PEqv (sumVars (Γ := Γ) (Ξ := Ξ) (D := D) (fun _ => .zero)) .zero := by
  induction Γ with
  | nil => exact .refl .zero
  | cons _ _ ih => exact .trans (.add_cong (.refl .zero) ih) (.add_zero .zero)

theorem sumVars_add {G : Type u} {G_P : Type v} {Ξ : List (PType G_P)} {D : PType G_P}
    {Γ : List (SType G)} (f g : ∀ {C}, Var Γ C → PTerm Ξ (.mon D)) :
    PEqv (sumVars (fun x => .add (f x) (g x))) (.add (sumVars f) (sumVars g)) := by
  induction Γ with
  | nil => exact .symm (.add_zero .zero)
  | cons _ _ ih =>
    refine .trans (.add_cong (.refl _) (ih (fun x => f (.there x)) (fun x => g (.there x)))) ?_
    exact PEqv.add_add_add_comm _ _ _ _

theorem sumVars_ren {G : Type u} {G_P : Type v} {Ξ Ξ' : List (PType G_P)} {D : PType G_P}
    (ρ : Ren Ξ Ξ') {Γ : List (SType G)} (f : ∀ {C}, Var Γ C → PTerm Ξ (.mon D)) :
    (sumVars f).ren ρ = sumVars (fun x => (f x).ren ρ) := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact congrArg (PTerm.add _) (ih (fun x => f (.there x)))

theorem sumVars_subst {G : Type u} {G_P : Type v} {Ξ Ξ' : List (PType G_P)} {D : PType G_P}
    (σ : PSubst Ξ Ξ') {Γ : List (SType G)} (f : ∀ {C}, Var Γ C → PTerm Ξ (.mon D)) :
    (sumVars f).subst σ = sumVars (fun x => (f x).subst σ) := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact congrArg (PTerm.add _) (ih (fun x => f (.there x)))

theorem sumVars_bind_right {G : Type u} {G_P : Type v} {Ξ : List (PType G_P)} {D D' : PType G_P}
    {Γ : List (SType G)} (M : PTerm Ξ (.mon D))
    (f : ∀ {C}, Var Γ C → PTerm (D :: Ξ) (.mon D')) :
    PEqv (.bind M (.lam (sumVars f))) (sumVars (fun x => .bind M (.lam (f x)))) := by
  induction Γ with
  | nil => exact .bind_zero_right M
  | cons _ _ ih =>
    exact .trans (.bind_add_right M _ _) (.add_cong (.refl _) (ih (fun x => f (.there x))))

theorem sumVars_single {G : Type u} {G_P : Type v} {Ξ : List (PType G_P)} {D : PType G_P}
    {Γ : List (SType G)} {B : SType G} (x₀ : Var Γ B)
    (f : ∀ {C}, Var Γ C → PTerm Ξ (.mon D))
    (hzero : ∀ {C} (x : Var Γ C), x.toNat ≠ x₀.toNat → PEqv (f x) .zero) :
    PEqv (sumVars f) (f x₀) := by
  induction x₀ with
  | @here E Γ' =>
    refine .trans (.add_cong (.refl _) ?_) (.add_zero _)
    exact .trans (sumVars_cong (g := fun _ => .zero)
      (fun x => hzero (.there x) (Nat.succ_ne_zero _))) (sumVars_zero Γ')
  | @there A E Γ' x₀ ih =>
    refine .trans (.add_cong (hzero .here (Nat.succ_ne_zero _).symm) ?_) (.zero_add _)
    exact ih (fun x => f (.there x))
      (fun x hx => hzero (.there x) (Nat.succ_ne_succ_iff.mpr hx))

private theorem PTerm.wk_lam_sumVars_bind {G : Type u} {G_P : Type v}
    {Γ : List (SType G)} {Δ : List (PType G_P)} {A B R : PType G_P}
    (D : SType G → PType G_P)
    (f : ∀ {C}, Var Γ C → PTerm Δ (.arr A (.mon (D C))))
    (g : ∀ {C}, Var Γ C → PTerm Δ (.arr (D C) (.mon R))) :
    (PTerm.lam (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
      .bind (.app (f x).wk (.var .here)) (g x).wk)).wk (B := B) =
    .lam (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
      .bind (.app ((f x).wk (B := B)).wk (.var .here)) (((g x).wk (B := B)).wk)) := by
  refine congrArg PTerm.lam ((sumVars_ren _ _).trans
    (congrArg sumVars (funext fun _ => funext fun x => ?_)))
  exact congrArg₂ PTerm.bind
    (congrArg (fun t => PTerm.app t (.var .here)) (PTerm.wk_ren _ (f x)))
    (PTerm.wk_ren _ (g x))

end EqHelpers

/-! ### 4. Renaming, Simultaneous Substitution, and Soundness -/

section RenSubstSoundness

private theorem STerm.dialW_and_dialC_ren {G : Type u} {G_P : Type v} (αW αC : G → G_P) :
    ∀ {Γ Δ : List (SType G)} {B : SType G} (M : STerm Γ B) (ρ : Ren Γ Δ),
      (M.ren ρ).dialW αW αC = (M.dialW αW αC).ren (mapRen (WType αW αC) ρ) ∧
      ∀ {A : SType G} (y : Var Γ A),
        (∀ {C : SType G} (x : Var Γ C), (ρ x).toNat = (ρ y).toNat → x.toNat = y.toNat) →
        (M.ren ρ).dialC αW αC (ρ y) = (M.dialC αW αC y).ren (mapRen (WType αW αC) ρ)
  | Γ, Δ, B, .var x, ρ => by
    constructor
    · exact congrArg PTerm.var (mapRen_map _ ρ x).symm
    · intro A y hsep
      cases Var.eq_or_toNat_ne x y with
      | inl hEq =>
        rcases hEq with ⟨hBA, hxy⟩
        subst hBA; subst hxy
        exact (STerm.dialC_var_self αW αC (ρ x)).trans
          (congrArg (fun t => t.ren (mapRen (WType αW αC) ρ)) (STerm.dialC_var_self αW αC x)).symm
      | inr hNe =>
        have hNe' : (ρ x).toNat ≠ (ρ y).toNat := fun heq => hNe (hsep x heq)
        exact (STerm.dialC_var_of_toNat_ne αW αC hNe').trans
          (congrArg (fun t => t.ren (mapRen (WType αW αC) ρ))
            (STerm.dialC_var_of_toNat_ne αW αC hNe)).symm
  | Γ, Δ, _, .lam (A := E) (B := F) M, ρ => by
    have ih := STerm.dialW_and_dialC_ren αW αC M (liftRen (A := E) ρ)
    have hhere :
        ∀ {C : SType G} (x : Var (E :: Γ) C),
          (liftRen (A := E) ρ x).toNat = (liftRen (A := E) ρ .here).toNat →
          x.toNat = (Var.here (A := E) (Γ := Γ)).toNat := by
      intro C x hx
      cases x with
      | here => rfl
      | there x => exact absurd hx (Nat.succ_ne_zero _)
    constructor
    · have hW := ih.1.trans (by rw [mapRen_lift])
      have hC := (ih.2 .here hhere).trans (by rw [mapRen_lift])
      exact congrArg₂ PTerm.pair (congrArg PTerm.lam hW)
        ((congrArg PTerm.uncurryLam hC).trans (PTerm.uncurryLam_ren _ _).symm)
    · intro A y hsep
      have hthere :
          ∀ {C : SType G} (x : Var (E :: Γ) C),
            (liftRen (A := E) ρ x).toNat = (liftRen (A := E) ρ (.there y)).toNat →
            x.toNat = (Var.there (B := E) y).toNat := by
        intro C x hx
        cases x with
        | here => exact absurd hx (Nat.succ_ne_zero _).symm
        | there x => exact congrArg Nat.succ (hsep x (Nat.succ.inj hx))
      have hC := (ih.2 (.there y) hthere).trans (by rw [mapRen_lift])
      exact (congrArg PTerm.uncurryLam hC).trans (PTerm.uncurryLam_ren _ _).symm
  | Γ, Δ, _, .app (A := E) (B := F) P Q, ρ => by
    have ihP := STerm.dialW_and_dialC_ren αW αC P ρ
    have ihQ := STerm.dialW_and_dialC_ren αW αC Q ρ
    constructor
    · exact congrArg₂ PTerm.app (congrArg PTerm.fst ihP.1) ihQ.1
    · intro A y hsep
      have hQ := (congrArg (PTerm.wk (B := CType αW αC F)) ihQ.1).trans (PTerm.wk_ren _ _).symm
      exact congrArg PTerm.lam (congrArg₂ PTerm.add
        (congrArg₂ PTerm.app ((congrArg PTerm.wk (ihP.2 y hsep)).trans (PTerm.wk_ren _ _).symm)
          (congrArg (fun t => PTerm.pair t (.var .here)) hQ))
        (congrArg₂ PTerm.bind
          (congrArg₂ PTerm.app (congrArg PTerm.snd ((congrArg PTerm.wk ihP.1).trans
            (PTerm.wk_ren _ _).symm)) (congrArg (fun t => PTerm.pair t (.var .here)) hQ))
          ((congrArg PTerm.wk (ihQ.2 y hsep)).trans (PTerm.wk_ren _ _).symm)))

/-- Renaming commutes strictly with the witness Dialectica translation `STerm.dialW`. -/
theorem STerm.dialW_ren {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ Δ : List (SType G)} {B : SType G} (ρ : Ren Γ Δ) (M : STerm Γ B) :
    (M.ren ρ).dialW αW αC = (M.dialW αW αC).ren (mapRen (WType αW αC) ρ) :=
  (STerm.dialW_and_dialC_ren αW αC M ρ).1

/-- Injective renaming commutes strictly with the counter Dialectica translation `STerm.dialC`. -/
theorem STerm.dialC_ren {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ Δ : List (SType G)} {B A : SType G} {ρ : Ren Γ Δ} (hρ : Ren.Injective ρ)
    (M : STerm Γ B) (y : Var Γ A) :
    (M.ren ρ).dialC αW αC (ρ y) = (M.dialC αW αC y).ren (mapRen (WType αW αC) ρ) :=
  (STerm.dialW_and_dialC_ren αW αC M ρ).2 y (fun x hx => hρ x y hx)

/-- Weakening `STerm.dialW` by `.there` is `PTerm.wk`. -/
theorem STerm.dialW_ren_there {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {E B : SType G} (M : STerm Γ B) :
    (M.ren (Var.there (B := E))).dialW αW αC = (M.dialW αW αC).wk :=
  (STerm.dialW_ren αW αC .there M).trans (by rw [mapRen_there]; rfl)

/-- Weakening `STerm.dialC` by `.there` on both term and variable is `PTerm.wk`. -/
theorem STerm.dialC_ren_there {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {E B A : SType G} (M : STerm Γ B) (y : Var Γ A) :
    (M.ren (Var.there (B := E))).dialC αW αC (.there y) = (M.dialC αW αC y).wk :=
  (STerm.dialC_ren αW αC Ren.Injective.there M y).trans (by rw [mapRen_there]; rfl)

/-- Differentiating a renamed term with respect to a fresh variable not in the image of `ρ`
yields `λ π. 0` up to `PEqv`. -/
theorem STerm.dialC_ren_not_mem {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ Δ : List (SType G)} {B A : SType G} (ρ : Ren Γ Δ) (M : STerm Γ B) (y : Var Δ A)
    (hy : ∀ {C : SType G} (x : Var Γ C), (ρ x).toNat ≠ y.toNat) :
    PEqv ((M.ren ρ).dialC αW αC y) (.lam .zero) := by
  induction M generalizing Δ A with
  | var x =>
    exact (STerm.dialC_var_of_toNat_ne αW αC (hy x)).symm ▸ .refl _
  | @lam Γ' E F M ih =>
    have hy' : ∀ {C : SType G} (x : Var (E :: Γ') C),
        (liftRen (A := E) ρ x).toNat ≠ (Var.there (B := E) y).toNat := by
      intro C x
      cases x with
      | here => exact (Nat.succ_ne_zero _).symm
      | there x => exact Nat.succ_ne_succ_iff.mpr (hy x)
    exact .trans (PEqv.uncurryLam_cong (ih (liftRen ρ) (.there y) hy')) PEqv.uncurryLam_zero
  | app P Q ihP ihQ =>
    refine .lam_cong ?_
    have hP : PEqv (.app ((P.ren ρ).dialC αW αC y).wk
        (.pair ((Q.ren ρ).dialW αW αC).wk (.var .here))) .zero :=
      .trans (.app_cong (ihP ρ y hy).wk (.refl _)) (.app_lam _ _)
    have hQ : PEqv (.bind (.app (.snd ((P.ren ρ).dialW αW αC).wk)
        (.pair ((Q.ren ρ).dialW αW αC).wk (.var .here)))
        ((Q.ren ρ).dialC αW αC y).wk) .zero :=
      .trans (.bind_cong (.refl _) (ihQ ρ y hy).wk) (.bind_zero_right _)
    exact .trans (.add_cong hP hQ) (.add_zero .zero)

/-- Counter translation of a weakened term with respect to the freshly introduced variable `.here`
is equivalent to `λ π. 0`. -/
theorem STerm.dialC_ren_there_here {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {E B : SType G} (M : STerm Γ B) :
    PEqv ((M.ren (Var.there (B := E))).dialC αW αC .here) (.lam .zero) :=
  STerm.dialC_ren_not_mem αW αC .there M .here (fun _ => Nat.succ_ne_zero _)

/-- Witness substitution $\sigma^\bullet$ induced by an `STerm` simultaneous substitution $\sigma$.
-/
@[expose]
def dialWSubst {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ Δ : List (SType G)} (σ : SSubst Γ Δ) :
    PSubst (Γ.map (WType αW αC)) (Δ.map (WType αW αC)) :=
  liftMapVar (P := PTerm (Δ.map (WType αW αC))) (fun x => (σ x).dialW αW αC)

@[simp]
theorem dialWSubst_map {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ Δ : List (SType G)} (σ : SSubst Γ Δ) {A : SType G} (x : Var Γ A) :
    dialWSubst αW αC σ (x.map (WType αW αC)) = (σ x).dialW αW αC :=
  liftMapVar_map _ x

theorem dialWSubst_lift {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ Δ : List (SType G)} {E : SType G} (σ : SSubst Γ Δ) :
    (dialWSubst αW αC (liftSSubst (A := E) σ) :
        PSubst (WType αW αC E :: Γ.map (WType αW αC))
          (WType αW αC E :: Δ.map (WType αW αC))) =
      fun {_} => liftPSubst (A := WType αW αC E) (dialWSubst αW αC σ) := by
  funext B v
  cases v with
  | here => rfl
  | there v =>
    change liftMapVar (fun x => ((σ x).ren .there).dialW αW αC) v =
      (dialWSubst αW αC σ v).wk
    have h1 :
        liftMapVar (f := WType αW αC) (P := PTerm (WType αW αC E :: Δ.map (WType αW αC)))
          (fun x => ((σ x).ren (Var.there (B := E))).dialW αW αC) v =
        liftMapVar (f := WType αW αC) (P := PTerm (WType αW αC E :: Δ.map (WType αW αC)))
          (fun x => ((σ x).dialW αW αC).wk) v :=
      liftMapVar_ext (fun x => STerm.dialW_ren_there αW αC (σ x)) v
    exact h1.trans (liftMapVar_comp
      (P := PTerm (Δ.map (WType αW αC)))
      (Q := PTerm (WType αW αC E :: Δ.map (WType αW αC)))
      (fun t => t.wk (B := WType αW αC E)) (fun x => (σ x).dialW αW αC) v)

theorem dialWSubst_subst0 {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {E : SType G} (N : STerm Γ E) :
    (dialWSubst αW αC (subst0SSubst N) :
        PSubst (WType αW αC E :: Γ.map (WType αW αC)) (Γ.map (WType αW αC))) =
      fun {_} => subst0PSubst (N.dialW αW αC) := by
  funext B v
  cases v with
  | here => rfl
  | there v =>
    change liftMapVar (fun x => PTerm.var (x.map (WType αW αC))) v = .var v
    exact (liftMapVar_comp (P := Var (Γ.map (WType αW αC))) (Q := PTerm (Γ.map (WType αW αC)))
      (fun w => PTerm.var w) (fun x => x.map (WType αW αC)) v).trans
      (congrArg PTerm.var (liftMapVar_var_map (WType αW αC) v))

theorem dialWSubst_single {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {A : SType G} (N : STerm Γ A) :
    (dialWSubst αW αC (singleSSubst N) :
        PSubst [WType αW αC A] (Γ.map (WType αW αC))) =
      fun {_} => singlePSubst (N.dialW αW αC) := by
  funext B v
  cases v with
  | here => rfl
  | there v => cases v

/-- Substituting `τ` into `(.app P Q).dialC y` preserves the reverse-mode chain-rule form. -/
theorem STerm.dialC_app_subst {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {Δ : List (PType G_P)} {E F A : SType G}
    (P : STerm Γ (.arr E F)) (Q : STerm Γ E) (y : Var Γ A)
    (τ : PSubst (Γ.map (WType αW αC)) Δ) :
    ((STerm.app P Q).dialC αW αC y).subst τ =
      .lam (.add
        (.app ((P.dialC αW αC y).subst τ).wk
          (.pair ((Q.dialW αW αC).subst τ).wk (.var .here)))
        (.bind (.app (.snd ((P.dialW αW αC).subst τ).wk)
          (.pair ((Q.dialW αW αC).subst τ).wk (.var .here)))
          ((Q.dialC αW αC y).subst τ).wk)) :=
  congrArg PTerm.lam (congrArg₂ PTerm.add
    (congrArg₂ PTerm.app (PTerm.wk_subst τ (P.dialC αW αC y))
      (congrArg (fun t => PTerm.pair t (.var .here)) (PTerm.wk_subst τ (Q.dialW αW αC))))
    (congrArg₂ PTerm.bind
      (congrArg₂ PTerm.app (congrArg PTerm.snd (PTerm.wk_subst τ (P.dialW αW αC)))
        (congrArg (fun t => PTerm.pair t (.var .here)) (PTerm.wk_subst τ (Q.dialW αW αC))))
      (PTerm.wk_subst τ (Q.dialC αW αC y))))

private theorem STerm.dialW_and_dialC_subst {G : Type u} {G_P : Type v} (αW αC : G → G_P) :
    ∀ {Γ Δ : List (SType G)} {B : SType G} (M : STerm Γ B) (σ : SSubst Γ Δ),
      PEqv ((M.subst σ).dialW αW αC) ((M.dialW αW αC).subst (dialWSubst αW αC σ)) ∧
      ∀ {A : SType G} (y : Var Δ A),
        PEqv ((M.subst σ).dialC αW αC y)
          (.lam (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
            .bind (.app ((M.dialC αW αC x).subst (dialWSubst αW αC σ)).wk (.var .here))
              ((σ x).dialC αW αC y).wk))
  | Γ, Δ, B, .var x₀, σ => by
    constructor
    · exact (dialWSubst_map αW αC σ x₀).symm ▸ .refl _
    · intro A y
      refine .trans (.symm (.lam_eta ((σ x₀).dialC αW αC y))) (.lam_cong (.symm ?_))
      have hsingle :
          PEqv
            (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
              .bind (.app (((STerm.var x₀).dialC αW αC x).subst (dialWSubst αW αC σ)).wk
                (.var .here)) ((σ x).dialC αW αC y).wk)
            (.bind (.app (((STerm.var x₀).dialC αW αC x₀).subst (dialWSubst αW αC σ)).wk
              (.var .here)) ((σ x₀).dialC αW αC y).wk) := by
        refine sumVars_single x₀ _ (fun x hne => ?_)
        rw [STerm.dialC_var_of_toNat_ne αW αC (Ne.symm hne)]
        exact .trans (.bind_cong (.app_lam _ _) (.refl _)) (.bind_zero_left _)
      refine .trans hsingle ?_
      rw [STerm.dialC_var_self]
      have hlam :
          ((PTerm.lam (.ret (.var .here)) :
            PTerm (Γ.map (WType αW αC)) (.arr (CType αW αC B) (.mon (CType αW αC B)))).subst
            (dialWSubst αW αC σ)).wk (B := CType αW αC B) =
          .lam (.ret (.var .here)) := rfl
      rw [hlam]
      exact .trans (.bind_cong (.app_lam _ _) (.refl _)) (.bind_ret _ _)
  | Γ, Δ, _, .lam (A := E) (B := F) M, σ => by
    have ih := STerm.dialW_and_dialC_subst αW αC M (liftSSubst (A := E) σ)
    constructor
    · have hW : PEqv ((M.subst (liftSSubst σ)).dialW αW αC)
          ((M.dialW αW αC).subst (liftPSubst (dialWSubst αW αC σ))) := by
        have h := ih.1; rw [dialWSubst_lift] at h; exact h
      have hChere : PEqv ((M.subst (liftSSubst σ)).dialC αW αC .here)
          ((M.dialC αW αC .here).subst (liftPSubst (dialWSubst αW αC σ))) := by
        refine .trans (ih.2 .here) ?_
        rw [dialWSubst_lift]
        refine .trans (.lam_cong ?_) (.lam_eta _)
        rw [sumVars_cons]
        have h1 :
            PEqv (.bind (.app ((M.dialC αW αC .here).subst
                (liftPSubst (dialWSubst αW αC σ))).wk (.var .here))
                (((STerm.var .here).dialC αW αC .here).wk (B := CType αW αC F)))
              (.app ((M.dialC αW αC .here).subst
                (liftPSubst (dialWSubst αW αC σ))).wk (.var .here)) := by
          rw [STerm.dialC_var_self]; exact .bind_eta _
        have h2 :
            PEqv (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
                .bind (.app ((M.dialC αW αC (.there x)).subst
                  (liftPSubst (dialWSubst αW αC σ))).wk (.var .here))
                  (((σ x).ren (Var.there (B := E))).dialC αW αC .here).wk)
              .zero := by
          refine .trans (sumVars_cong (g := fun _ => .zero) (fun x => ?_)) (sumVars_zero Γ)
          exact .trans (.bind_cong (.refl _) (STerm.dialC_ren_there_here αW αC (σ x)).wk)
            (.bind_zero_right _)
        exact .trans (.add_cong h1 h2) (.add_zero _)
      have hpair :
          ((STerm.lam M).dialW αW αC).subst (dialWSubst αW αC σ) =
            .pair (.lam ((M.dialW αW αC).subst (liftPSubst (dialWSubst αW αC σ))))
              (PTerm.uncurryLam ((M.dialC αW αC .here).subst (liftPSubst (dialWSubst αW αC σ)))) :=
        congrArg (PTerm.pair _) (PTerm.uncurryLam_subst _ _)
      exact hpair.symm ▸ .pair_cong (.lam_cong hW) (PEqv.uncurryLam_cong hChere)
    · intro A y
      have hCthere :
          PEqv ((M.subst (liftSSubst (A := E) σ)).dialC αW αC (.there y))
            (.lam (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
              .bind (.app ((M.dialC αW αC (.there x)).subst
                (liftPSubst (dialWSubst αW αC σ))).wk (.var .here))
                (((σ x).dialC αW αC y).wk (B := WType αW αC E)).wk)) := by
        refine .trans (ih.2 (.there y)) ?_
        rw [dialWSubst_lift]
        refine .lam_cong ?_
        rw [sumVars_cons]
        have hhead :
            PEqv (.bind (.app ((M.dialC αW αC .here).subst
                (liftPSubst (dialWSubst αW αC σ))).wk (.var .here))
                (((STerm.var .here).dialC αW αC (.there y)).wk (B := CType αW αC F)))
              .zero := by
          rw [STerm.dialC_var_of_toNat_ne αW αC (B := E) (x := .here) (y := .there y)
            (Nat.succ_ne_zero y.toNat).symm]
          exact .bind_zero_right _
        refine .trans (.add_cong hhead ?_) (.zero_add _)
        exact sumVars_cong (fun x => .bind_cong (.refl _)
          ((congrArg PTerm.wk (STerm.dialC_ren_there αW αC (σ x) y)) ▸ .refl _))
      refine .trans (PEqv.uncurryLam_cong hCthere) (.lam_cong ?_)
      let EF : PType G_P := .prod (WType αW αC E) (CType αW αC F)
      let fA : ∀ {C}, Var Γ C →
          PTerm (WType αW αC E :: EF :: Δ.map (WType αW αC))
            (.arr (CType αW αC F) (.mon (CType αW αC C))) :=
        fun x => ((M.dialC αW αC (.there x)).subst (liftPSubst (dialWSubst αW αC σ))).ren
          (liftRen (Var.there (B := EF)))
      let gA : ∀ {C}, Var Γ C →
          PTerm (EF :: Δ.map (WType αW αC)) (.arr (CType αW αC C) (.mon (CType αW αC A))) :=
        fun x => ((σ x).dialC αW αC y).wk (B := EF)
      have hwkL :
          (PTerm.lam (PTerm.lam (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
            .bind (.app ((M.dialC αW αC (.there x)).subst
              (liftPSubst (dialWSubst αW αC σ))).wk (.var .here))
              (((σ x).dialC αW αC y).wk (B := WType αW αC E)).wk))).wk (B := EF) =
          .lam (.lam (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
            .bind (.app (fA x).wk (.var .here)) (((gA x).wk (B := WType αW αC E)).wk))) :=
        congrArg (fun t => PTerm.lam (.lam t)) ((sumVars_ren _ _).trans
          (congrArg sumVars (funext fun _ => funext fun x =>
            congrArg₂ PTerm.bind
              (congrArg (fun t => PTerm.app t (.var .here)) (PTerm.wk_ren _ _))
              ((PTerm.wk_ren _ _).trans (congrArg PTerm.wk (PTerm.wk_ren _ _))))))
      rw [hwkL]
      refine .trans (.app_cong (.app_lam _ _) (.refl _)) ?_
      let τ1 : PSubst (CType αW αC F :: WType αW αC E :: EF :: Δ.map (WType αW αC))
          (CType αW αC F :: EF :: Δ.map (WType αW αC)) :=
        liftPSubst (subst0PSubst (.fst (.var .here)))
      let τ2 : PSubst (CType αW αC F :: EF :: Δ.map (WType αW αC))
          (EF :: Δ.map (WType αW αC)) :=
        subst0PSubst (.snd (.var .here))
      have hsub1 :
          (PTerm.lam (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
            .bind (.app (fA x).wk (.var .here)) (((gA x).wk (B := WType αW αC E)).wk))).subst0
            (.fst (.var .here)) =
          .lam (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
            .bind (.app ((fA x).wk.subst τ1) (.var .here))
              (((gA x).wk (B := WType αW αC E)).wk.subst τ1)) :=
        congrArg PTerm.lam (sumVars_subst _ _)
      rw [hsub1]
      refine .trans (.app_lam _ _) ?_
      have hsub2 :
          (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
            .bind (.app ((fA x).wk.subst τ1) (.var .here))
              (((gA x).wk (B := WType αW αC E)).wk.subst τ1)).subst0 (.snd (.var .here)) =
          sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
            .bind (.app (((fA x).wk.subst τ1).subst τ2) (.snd (.var .here)))
              ((((gA x).wk (B := WType αW αC E)).wk.subst τ1).subst τ2) :=
        sumVars_subst _ _
      rw [hsub2]
      refine sumVars_cong (fun x => .bind_cong ?_ ?_)
      · have harg : (((fA x).wk.subst τ1).subst τ2) = (fA x).subst0 (.fst (.var .here)) :=
          (congrArg (fun t => t.subst τ2)
            (PTerm.wk_subst (subst0PSubst (.fst (.var .here))) (fA x))).trans
            (PTerm.wk_subst0 _ (.snd (.var .here)))
        rw [harg]
        have hrhs :
            PEqv
              (.app (((PTerm.uncurryLam (M.dialC αW αC (.there x))).subst
                (dialWSubst αW αC σ)).wk (B := EF)) (.var .here))
              (.app ((fA x).subst0 (.fst (.var .here))) (.snd (.var .here))) := by
          rw [PTerm.uncurryLam_subst, PTerm.uncurryLam_wk]
          exact PEqv.uncurryLam_app (fA x) (.var .here)
        exact .symm hrhs
      · have hsig : (((gA x).wk (B := WType αW αC E)).wk.subst τ1).subst τ2 = gA x :=
          (congrArg (fun t => t.subst τ2)
            (PTerm.wk_subst (subst0PSubst (.fst (.var .here))) ((gA x).wk))).trans
            ((PTerm.wk_subst0 _ (.snd (.var .here))).trans
              (PTerm.wk_subst0 (gA x) (.fst (.var .here))))
        rw [hsig]
        exact .refl _
  | Γ, Δ, _, .app (A := E) (B := F) P Q, σ => by
    have ihP := STerm.dialW_and_dialC_subst αW αC P σ
    have ihQ := STerm.dialW_and_dialC_subst αW αC Q σ
    constructor
    · exact .app_cong (.fst_cong ihP.1) ihQ.1
    · intro A y
      refine .lam_cong ?_
      let σW : PSubst (Γ.map (WType αW αC)) (Δ.map (WType αW αC)) := dialWSubst αW αC σ
      let pairQ : PTerm (CType αW αC F :: Δ.map (WType αW αC))
          (.prod (WType αW αC E) (CType αW αC F)) :=
        .pair ((Q.dialW αW αC).subst σW).wk (.var .here)
      let T : PTerm (CType αW αC F :: Δ.map (WType αW αC)) (.mon (CType αW αC E)) :=
        .app (.snd ((P.dialW αW αC).subst σW).wk) pairQ
      have hfirst :
          PEqv (.app ((P.subst σ).dialC αW αC y).wk
              (.pair ((Q.subst σ).dialW αW αC).wk (.var .here)))
            (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
              .bind (.app ((P.dialC αW αC x).subst σW).wk pairQ)
                ((σ x).dialC αW αC y).wk) := by
        refine .trans (.app_cong (ihP.2 y).wk (.pair_cong ihQ.1.wk (.refl _))) ?_
        rw [PTerm.wk_lam_sumVars_bind (CType αW αC)
          (fun x => (P.dialC αW αC x).subst σW) (fun x => (σ x).dialC αW αC y)]
        refine .trans (.app_lam _ pairQ) ?_
        have hsub :
            (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
              .bind (.app (((P.dialC αW αC x).subst σW).wk (B := CType αW αC F)).wk (.var .here))
                (((σ x).dialC αW αC y).wk (B := CType αW αC F)).wk).subst0 pairQ =
            sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
              .bind (.app ((P.dialC αW αC x).subst σW).wk pairQ)
                ((σ x).dialC αW αC y).wk := by
          refine (sumVars_subst (subst0PSubst pairQ) _).trans ?_
          congr 1; funext C x
          exact congrArg₂ PTerm.bind
            (congrArg (fun t => PTerm.app t pairQ)
              (PTerm.wk_subst0 (((P.dialC αW αC x).subst σW).wk (B := CType αW αC F)) pairQ))
            (PTerm.wk_subst0 (((σ x).dialC αW αC y).wk (B := CType αW αC F)) pairQ)
        exact hsub ▸ .refl _
      have hsecond :
          PEqv (.bind (.app (.snd ((P.subst σ).dialW αW αC).wk)
              (.pair ((Q.subst σ).dialW αW αC).wk (.var .here)))
              ((Q.subst σ).dialC αW αC y).wk)
            (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
              .bind (.bind T ((Q.dialC αW αC x).subst σW).wk)
                ((σ x).dialC αW αC y).wk) := by
        refine .trans (.bind_cong (.app_cong (.snd_cong ihP.1.wk) (.pair_cong ihQ.1.wk (.refl _)))
            (ihQ.2 y).wk) ?_
        rw [PTerm.wk_lam_sumVars_bind (CType αW αC)
          (fun x => (Q.dialC αW αC x).subst σW) (fun x => (σ x).dialC αW αC y)]
        refine .trans (sumVars_bind_right T _) ?_
        refine sumVars_cong (fun x => ?_)
        exact .symm (.bind_assoc T (((Q.dialC αW αC x).subst σW).wk) (((σ x).dialC αW αC y).wk))
      refine .trans (.add_cong hfirst hsecond) ?_
      refine .trans (.symm (sumVars_add _ _)) ?_
      refine sumVars_cong (fun x => ?_)
      refine .trans (.symm (.bind_add_left _ _ _)) ?_
      refine .bind_cong ?_ (.refl _)
      have happSub :
          (((STerm.app P Q).dialC αW αC x).subst σW).wk (B := CType αW αC F) =
          .lam (.add
            (.app (((P.dialC αW αC x).subst σW).wk (B := CType αW αC F)).wk
              (.pair (((Q.dialW αW αC).subst σW).wk (B := CType αW αC F)).wk (.var .here)))
            (.bind (.app (.snd (((P.dialW αW αC).subst σW).wk (B := CType αW αC F)).wk)
              (.pair (((Q.dialW αW αC).subst σW).wk (B := CType αW αC F)).wk (.var .here)))
              (((Q.dialC αW αC x).subst σW).wk (B := CType αW αC F)).wk)) := by
        rw [STerm.dialC_app_subst]
        exact congrArg PTerm.lam (congrArg₂ PTerm.add
          (congrArg₂ PTerm.app (PTerm.wk_ren _ _)
            (congrArg (fun t => PTerm.pair t (.var .here)) (PTerm.wk_ren _ _)))
          (congrArg₂ PTerm.bind
            (congrArg₂ PTerm.app (congrArg PTerm.snd (PTerm.wk_ren _ _))
              (congrArg (fun t => PTerm.pair t (.var .here)) (PTerm.wk_ren _ _)))
            (PTerm.wk_ren _ _)))
      have hstep :
          PEqv (.app ((((STerm.app P Q).dialC αW αC x).subst σW).wk (B := CType αW αC F))
              (.var .here))
            (.add (.app ((P.dialC αW αC x).subst σW).wk pairQ)
              (.bind T ((Q.dialC αW αC x).subst σW).wk)) := by
        rw [happSub]
        refine .trans (.app_lam _ (.var .here)) ?_
        have ofEq : ∀ {R : PType G_P} {a b : PTerm (CType αW αC F :: Δ.map (WType αW αC)) R},
            a = b → PEqv a b := fun h => h ▸ .refl _
        have h2 := ofEq (PTerm.wk_subst0
          (((Q.dialW αW αC).subst σW).wk (B := CType αW αC F)) (.var .here))
        exact PEqv.add_cong
          (PEqv.app_cong (ofEq (PTerm.wk_subst0
              (((P.dialC αW αC x).subst σW).wk (B := CType αW αC F)) (.var .here)))
            (PEqv.pair_cong h2 (.refl _)))
          (PEqv.bind_cong (PEqv.app_cong (PEqv.snd_cong (ofEq (PTerm.wk_subst0
              (((P.dialW αW αC).subst σW).wk (B := CType αW αC F)) (.var .here))))
            (PEqv.pair_cong h2 (.refl _)))
            (ofEq (PTerm.wk_subst0
              (((Q.dialC αW αC x).subst σW).wk (B := CType αW αC F)) (.var .here))))
      exact .symm hstep

/-- Simultaneous substitution commutes with the witness Dialectica translation `STerm.dialW`
up to `PEqv`. -/
theorem STerm.dialW_subst {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ Δ : List (SType G)} {B : SType G} (σ : SSubst Γ Δ) (M : STerm Γ B) :
    PEqv ((M.subst σ).dialW αW αC) ((M.dialW αW αC).subst (dialWSubst αW αC σ)) :=
  (STerm.dialW_and_dialC_subst αW αC M σ).1

/-- Reverse chain rule for simultaneous substitution under the counter Dialectica translation
`STerm.dialC`. -/
theorem STerm.dialC_subst {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ Δ : List (SType G)} {B A : SType G} (σ : SSubst Γ Δ) (M : STerm Γ B) (y : Var Δ A) :
    PEqv ((M.subst σ).dialC αW αC y)
      (.lam (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
        .bind (.app ((M.dialC αW αC x).subst (dialWSubst αW αC σ)).wk (.var .here))
          ((σ x).dialC αW αC y).wk)) :=
  (STerm.dialW_and_dialC_subst αW αC M σ).2 y

/-- Single substitution $M[N/x]$ commutes with `STerm.dialW` up to `PEqv`. -/
theorem STerm.dialW_subst0 {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {E F : SType G} (M : STerm (E :: Γ) F) (N : STerm Γ E) :
    PEqv ((M.subst0 N).dialW αW αC) ((M.dialW αW αC).subst0 (N.dialW αW αC)) := by
  have h := STerm.dialW_subst αW αC (subst0SSubst N) M
  rw [dialWSubst_subst0] at h
  exact h

/-- Reverse chain rule for single substitution $M[N/x]$ under `STerm.dialC`. -/
theorem STerm.dialC_subst0 {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {E F A : SType G}
    (M : STerm (E :: Γ) F) (N : STerm Γ E) (y : Var Γ A) :
    PEqv ((M.subst0 N).dialC αW αC y)
      (.lam (.add
        (.app ((M.dialC αW αC (.there y)).subst0 (N.dialW αW αC)).wk (.var .here))
        (.bind (.app ((M.dialC αW αC .here).subst0 (N.dialW αW αC)).wk (.var .here))
          (N.dialC αW αC y).wk))) := by
  refine .trans (STerm.dialC_subst αW αC (subst0SSubst N) M y) (.lam_cong ?_)
  rw [dialWSubst_subst0, sumVars_cons]
  refine .trans (.add_comm _ _) (.add_cong ?_ (.refl _))
  have hsingle :
      PEqv
        (sumVars (Γ := Γ) fun {C} (x : Var Γ C) =>
          .bind (.app ((M.dialC αW αC (.there x)).subst0 (N.dialW αW αC)).wk (.var .here))
            ((STerm.var x).dialC αW αC y).wk)
        (.bind (.app ((M.dialC αW αC (.there y)).subst0 (N.dialW αW αC)).wk (.var .here))
          ((STerm.var y).dialC αW αC y).wk) := by
    refine sumVars_single y _ (fun x hne => ?_)
    rw [STerm.dialC_var_of_toNat_ne αW αC hne]
    exact .bind_zero_right _
  refine .trans hsingle ?_
  rw [STerm.dialC_var_self]
  exact .bind_eta _

/-- Composition substitution `subst1` commutes with `STerm.dialW` up to `PEqv`. -/
theorem STerm.dialW_subst1 {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {A B : SType G} (N : STerm [A] B) (M : STerm Γ A) :
    PEqv ((N.subst1 M).dialW αW αC) ((N.dialW αW αC).subst1 (M.dialW αW αC)) := by
  have h := STerm.dialW_subst αW αC (singleSSubst M) N
  rw [dialWSubst_single] at h
  exact h

/-- Reverse chain rule for composition substitution `subst1` under `STerm.dialC`:
$(N[M/x])_y \approx \lambda \pi.\; (N_x[M^\bullet/x]\,\pi) \bind M_y$. -/
theorem STerm.dialC_subst1 {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {A B D : SType G}
    (N : STerm [A] B) (M : STerm Γ A) (y : Var Γ D) :
    PEqv ((N.subst1 M).dialC αW αC y)
      (.lam (.bind (.app ((N.dialC αW αC .here).subst1 (M.dialW αW αC)).wk (.var .here))
        (M.dialC αW αC y).wk)) := by
  refine .trans (STerm.dialC_subst αW αC (singleSSubst M) N y) (.lam_cong ?_)
  rw [dialWSubst_single, sumVars_cons, sumVars_nil]
  exact .add_zero _

/-- Special case of `STerm.dialC_subst1` for composable morphisms in `STLCCat`:
for $M : [A] \vdash B$ and $N : [B] \vdash C$,
$(N[M/y])_x \approx \lambda \pi.\; (N_y[M^\bullet/y]\,\pi) \bind M_x$. -/
theorem STerm.dialC_subst1_here {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B C : SType G} (N : STerm [B] C) (M : STerm [A] B) :
    PEqv ((N.subst1 M).dialC αW αC .here)
      (.lam (.bind (.app ((N.dialC αW αC .here).subst1 (M.dialW αW αC)).wk (.var .here))
        (M.dialC αW αC .here).wk)) :=
  STerm.dialC_subst1 αW αC N M .here

private theorem SEqv.dialW_and_dialC {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {B : SType G} {M N : STerm Γ B} (h : SEqv M N) :
    PEqv (M.dialW αW αC) (N.dialW αW αC) ∧
    ∀ {A : SType G} (y : Var Γ A), PEqv (M.dialC αW αC y) (N.dialC αW αC y) := by
  induction h with
  | refl _ => exact ⟨.refl _, fun _ => .refl _⟩
  | symm _ ih => exact ⟨.symm ih.1, fun y => .symm (ih.2 y)⟩
  | trans _ _ ih₁ ih₂ => exact ⟨.trans ih₁.1 ih₂.1, fun y => .trans (ih₁.2 y) (ih₂.2 y)⟩
  | lam_cong _ ih =>
    refine ⟨.pair_cong (.lam_cong ih.1) (PEqv.uncurryLam_cong (ih.2 .here)), ?_⟩
    intro A y
    exact PEqv.uncurryLam_cong (ih.2 (.there y))
  | app_cong _ _ ihP ihQ =>
    refine ⟨.app_cong (.fst_cong ihP.1) ihQ.1, ?_⟩
    intro A y
    refine .lam_cong (.add_cong ?_ ?_)
    · exact .app_cong (ihP.2 y).wk (.pair_cong ihQ.1.wk (.refl _))
    · exact .bind_cong (.app_cong (.snd_cong ihP.1.wk) (.pair_cong ihQ.1.wk (.refl _)))
        (ihQ.2 y).wk
  | @beta Γ' E F M N =>
    constructor
    · simp only [STerm.dialW_app, STerm.dialW_lam]
      refine .trans (.app_cong (.fst_pair _ _) (.refl _)) ?_
      exact .trans (.app_lam _ _) (.symm (STerm.dialW_subst0 αW αC M N))
    · intro A y
      simp only [STerm.dialC_app, STerm.dialC_lam, STerm.dialW_lam]
      refine .trans (.lam_cong ?_) (.symm (STerm.dialC_subst0 αW αC M N y))
      refine .add_cong ?_ ?_
      · dsimp only [CType]
        rw [PTerm.uncurryLam_wk]
        refine .trans (PEqv.uncurryLam_app_pair _ _ _) ?_
        rw [PTerm.ren_liftRen_there_subst0_wk]
        exact .refl _
      · refine .bind_cong ?_ (.refl _)
        have hwkP :
            PEqv
              ((PTerm.pair (PTerm.lam (M.dialW αW αC))
                (PTerm.uncurryLam (M.dialC αW αC .here))).wk (B := CType αW αC F))
              (.pair (PTerm.lam (M.dialW αW αC)).wk
                (PTerm.uncurryLam
                  ((M.dialC αW αC .here).ren (liftRen (Var.there (B := CType αW αC F)))))) := by
          have heq :
              (PTerm.pair (PTerm.lam (M.dialW αW αC))
                (PTerm.uncurryLam (M.dialC αW αC .here))).wk (B := CType αW αC F) = _ :=
            congrArg (PTerm.pair _) (PTerm.uncurryLam_wk _)
          rw [heq]
          exact .refl _
        refine .trans (.app_cong (.snd_cong hwkP) (.refl _)) ?_
        refine .trans (.app_cong (.snd_pair _ _) (.refl _)) ?_
        refine .trans (PEqv.uncurryLam_app_pair _ _ _) ?_
        rw [PTerm.ren_liftRen_there_subst0_wk]
        exact .refl _
  | @eta Γ' E F M =>
    constructor
    · simp only [STerm.dialW_lam, STerm.dialW_app, STerm.dialW_var, STerm.dialW_ren_there]
      refine .trans (.pair_cong (.lam_eta (.fst (M.dialW αW αC))) ?_) (.pair_eta (M.dialW αW αC))
      have hC :
          PEqv ((STerm.app (M.ren (Var.there (B := E))) (.var .here)).dialC αW αC .here)
            (.lam (.app (PTerm.snd (M.dialW αW αC)).wk.wk
              (.pair (.var (.there .here)) (.var .here)))) := by
        rw [STerm.dialC_app, STerm.dialW_var, STerm.dialW_ren_there, STerm.dialC_var_self]
        refine .lam_cong ?_
        have h1 :
            PEqv (.app ((M.ren (Var.there (B := E))).dialC αW αC .here).wk
              (.pair (.var (.there .here)) (.var .here))) .zero :=
          .trans (.app_cong (STerm.dialC_ren_there_here αW αC M).wk (.refl _)) (.app_lam _ _)
        have h2 :
            PEqv (.bind (.app (.snd (M.dialW αW αC).wk.wk)
                (.pair (.var (.there .here)) (.var .here)))
                ((PTerm.lam (.ret (.var .here))).wk (B := CType αW αC F)))
              (.app (PTerm.snd (M.dialW αW αC)).wk.wk
                (.pair (.var (.there .here)) (.var .here))) :=
          .bind_eta _
        exact .trans (.add_cong h1 h2) (.zero_add _)
      exact .trans (PEqv.uncurryLam_cong hC) (PEqv.uncurryLam_eta (PTerm.snd (M.dialW αW αC)))
    · intro A y
      simp only [STerm.dialC_lam]
      have hC :
          PEqv ((STerm.app (M.ren (Var.there (B := E))) (.var .here)).dialC αW αC (.there y))
            (.lam (.app (M.dialC αW αC y).wk.wk (.pair (.var (.there .here)) (.var .here)))) := by
        rw [STerm.dialC_app, STerm.dialW_var, STerm.dialC_ren_there,
          STerm.dialC_var_of_toNat_ne αW αC (B := E) (x := .here) (y := .there y)
            (Nat.succ_ne_zero y.toNat).symm]
        refine .lam_cong ?_
        exact .trans (.add_cong (.refl _) (.bind_zero_right _)) (.add_zero _)
      exact .trans (PEqv.uncurryLam_cong hC) (PEqv.uncurryLam_eta (M.dialC αW αC y))

/-- Soundness of the witness Dialectica translation with respect to $\beta\eta$-equivalence `SEqv`
(Section 2.1, Pédrot). -/
theorem SEqv.dialW {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {B : SType G} {M N : STerm Γ B} (h : SEqv M N) :
    PEqv (M.dialW αW αC) (N.dialW αW αC) :=
  (SEqv.dialW_and_dialC αW αC h).1

/-- Soundness of the counter Dialectica translation with respect to $\beta\eta$-equivalence `SEqv`
(Section 2.1, Pédrot). -/
theorem SEqv.dialC {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {B A : SType G} {M N : STerm Γ B} (h : SEqv M N) (y : Var Γ A) :
    PEqv (M.dialC αW αC y) (N.dialC αW αC y) :=
  (SEqv.dialW_and_dialC αW αC h).2 y

/-! #### Convenience lemmas for `PTerm.subst` under `dialW`/`dialC` (for logical relations) -/

/-- Applying the first projection of a substituted `STerm.lam` witness to a term `H` reduces to
substituting `H` for the bound variable. -/
theorem STerm.dialW_lam_fst_app_subst {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {Δ : List (PType G_P)} {E F : SType G}
    (M : STerm (E :: Γ) F) (τ : PSubst (Γ.map (WType αW αC)) Δ) (H : PTerm Δ (WType αW αC E)) :
    PEqv (.app (.fst (((STerm.lam M).dialW αW αC).subst τ)) H)
      (((M.dialW αW αC).subst (liftPSubst τ)).subst0 H) :=
  .trans (.app_cong (.fst_pair _ _) (.refl H)) (.app_lam _ H)

/-- Partially applying the second projection of a substituted `STerm.lam` witness at `H` yields
the counter translation `M.dialC .here` substituted at `H`. -/
theorem STerm.dialW_lam_snd_curry_subst {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {Δ : List (PType G_P)} {E F : SType G}
    (M : STerm (E :: Γ) F) (τ : PSubst (Γ.map (WType αW αC)) Δ) (H : PTerm Δ (WType αW αC E)) :
    PEqv (.lam (.app (PTerm.snd (((STerm.lam M).dialW αW αC).subst τ)).wk
        (.pair H.wk (.var .here))))
      (((M.dialC αW αC .here).subst (liftPSubst τ)).subst0 H) := by
  refine .trans (.lam_cong ?_) (.lam_eta _)
  have hwkPair :
      (PTerm.snd (((STerm.lam M).dialW αW αC).subst τ)).wk (B := CType αW αC F) =
      .snd (.pair (PTerm.lam ((M.dialW αW αC).subst (liftPSubst τ))).wk
        (PTerm.uncurryLam (((M.dialC αW αC .here).subst (liftPSubst τ)).ren
          (liftRen (Var.there (B := CType αW αC F)))))) :=
    congrArg (fun t => PTerm.snd (.pair _ t))
      ((congrArg PTerm.wk (PTerm.uncurryLam_subst τ _)).trans (PTerm.uncurryLam_wk _))
  rw [hwkPair]
  refine .trans (.app_cong (.snd_pair _ _) (.refl _)) ?_
  refine .trans (PEqv.uncurryLam_app_pair _ _ _) ?_
  rw [PTerm.ren_liftRen_there_subst0_wk]
  exact .refl _

/-- Partially applying a substituted `STerm.lam` counter translation `(.lam M)_y` at `H` yields
`M_{there y}` substituted at `H`. -/
theorem STerm.dialC_lam_curry_subst {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {Γ : List (SType G)} {Δ : List (PType G_P)} {E F A : SType G}
    (M : STerm (E :: Γ) F) (y : Var Γ A)
    (τ : PSubst (Γ.map (WType αW αC)) Δ) (H : PTerm Δ (WType αW αC E)) :
    PEqv (.lam (.app (((STerm.lam M).dialC αW αC y).subst τ).wk
        (.pair H.wk (.var .here))))
      (((M.dialC αW αC (.there y)).subst (liftPSubst τ)).subst0 H) := by
  refine .trans (.lam_cong ?_) (.lam_eta _)
  dsimp only [STerm.dialC_lam, CType]
  rw [PTerm.uncurryLam_subst, PTerm.uncurryLam_wk]
  refine .trans (PEqv.uncurryLam_app_pair _ _ _) ?_
  rw [PTerm.ren_liftRen_there_subst0_wk]
  exact .refl _

end RenSubstSoundness

/-! ### 5. Proposition 4.7 (`prop:dial_to_ElensP`) & Figure `fig:LensPcat` -/

section FunctorToELens

/-- Backward counter term $z : W(A) \times \mathcal{M}[C(B)] \vdash z^2 \bind M_{(z^1)} :
\mathcal{M}[C(A)]$ appearing in Proposition 4.7 and Corollary 4.8. -/
@[expose]
def dialBwdCounterTerm {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : SType G} (M : STerm [A] B) :
    PTerm [.prod (WType αW αC A) (.mon (CType αW αC B))] (.mon (CType αW αC A)) :=
  .bind (.snd (.var .here)) ((M.dialC αW αC .here).subst1 (.fst (.var .here)))

/-- Backward bundle term $z : W(A) \times \mathcal{M}[C(B)] \vdash \langle z^1, z^2 \bind M_{(z^1)}
\rangle : W(A) \times \mathcal{M}[C(A)]$ appearing in Figure `fig:LensPcat` and Proposition 4.7. -/
@[expose]
def dialBwdTerm {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : SType G} (M : STerm [A] B) :
    PTerm [.prod (WType αW αC A) (.mon (CType αW αC B))]
      (.prod (WType αW αC A) (.mon (CType αW αC A))) :=
  .pair (.fst (.var .here)) (dialBwdCounterTerm αW αC M)

/-- Pullback-square top-right term $z : W(A) \times \mathcal{M}[C(B)] \vdash \langle M^\bullet[z^1],
z^2 \rangle : W(B) \times \mathcal{M}[C(B)]$ from Figure `fig:LensPcat`. -/
@[expose]
def dialFwdPullTerm {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : SType G} (M : STerm [A] B) :
    PTerm [.prod (WType αW αC A) (.mon (CType αW αC B))]
      (.prod (WType αW αC B) (.mon (CType αW αC B))) :=
  .pair ((M.dialW αW αC).subst1 (.fst (.var .here))) (.snd (.var .here))

theorem dialBwdCounterTerm_cong {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : SType G} {M N : STerm [A] B} (h : SEqv M N) :
    PEqv (dialBwdCounterTerm αW αC M) (dialBwdCounterTerm αW αC N) :=
  .bind_cong (.refl _) ((h.dialC αW αC .here).subst1 (.refl _))

private theorem dialBwdCounterTerm_subst1 {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : SType G} {Ξ : List (PType G_P)} (M : STerm [A] B)
    (t : PTerm Ξ (.prod (WType αW αC A) (.mon (CType αW αC B)))) :
    (dialBwdCounterTerm αW αC M).subst1 t =
      .bind (.snd t) ((M.dialC αW αC .here).subst1 (.fst t)) :=
  congrArg (PTerm.bind (.snd t)) (PTerm.subst1_subst _ _ _)

theorem dialBwdTerm_cong {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : SType G} {M N : STerm [A] B} (h : SEqv M N) :
    PEqv (dialBwdTerm αW αC M) (dialBwdTerm αW αC N) :=
  .pair_cong (.refl _) (dialBwdCounterTerm_cong αW αC h)

/-- **Figure `fig:LensPcat` (commuting triangle)**: in $\mathcal{P}_{\mathrm{dial,cat}}$,
$\langle z^1, z^2 \bind M_{(z^1)} \rangle \gg z^1 = z^1$. -/
theorem dial_lens_triangle {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : SType G} (M : STerm [A] B) :
    (Quot.mk _ (dialBwdTerm αW αC M) :
        (PType.prod (WType αW αC A) (.mon (CType αW αC B)) : PCat G_P) ⟶
          PType.prod (WType αW αC A) (.mon (CType αW αC A))) ≫
      PCat.fst (WType αW αC A) (.mon (CType αW αC A)) =
    PCat.fst (WType αW αC A) (.mon (CType αW αC B)) :=
  Quot.sound (.fst_pair (.fst (.var .here)) (dialBwdCounterTerm αW αC M))

/-- **Figure `fig:LensPcat` (pullback square)**: in $\mathcal{P}_{\mathrm{dial,cat}}$, the square
with apex $W(A) \times \mathcal{M}[C(B)]$, left leg $z^1$, top leg $\langle M^\bullet[z^1], z^2
\rangle$, bottom leg $M^\bullet$, and right leg $z^1$ is a pullback. -/
theorem dial_lens_isPullback {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : SType G} (M : STerm [A] B) :
    IsPullback
      (PCat.fst (WType αW αC A) (.mon (CType αW αC B)))
      (Quot.mk _ (dialFwdPullTerm αW αC M) :
        (PType.prod (WType αW αC A) (.mon (CType αW αC B)) : PCat G_P) ⟶
          PType.prod (WType αW αC B) (.mon (CType αW αC B)))
      (Quot.mk _ (M.dialW αW αC) : (WType αW αC A : PCat G_P) ⟶ WType αW αC B)
      (PCat.fst (WType αW αC B) (.mon (CType αW αC B))) := by
  have htop :
      (Quot.mk _ (dialFwdPullTerm αW αC M) :
        (PType.prod (WType αW αC A) (.mon (CType αW αC B)) : PCat G_P) ⟶
          PType.prod (WType αW αC B) (.mon (CType αW αC B))) =
      PCat.pair (PCat.fst (WType αW αC A) (.mon (CType αW αC B)) ≫ Quot.mk _ (M.dialW αW αC))
        (PCat.snd (WType αW αC A) (.mon (CType αW αC B))) := rfl
  have hw :
      PCat.fst (WType αW αC A) (.mon (CType αW αC B)) ≫
        (Quot.mk _ (M.dialW αW αC) : (WType αW αC A : PCat G_P) ⟶ WType αW αC B) =
      (Quot.mk _ (dialFwdPullTerm αW αC M) :
        (PType.prod (WType αW αC A) (.mon (CType αW αC B)) : PCat G_P) ⟶
          PType.prod (WType αW αC B) (.mon (CType αW αC B))) ≫
        PCat.fst (WType αW αC B) (.mon (CType αW αC B)) := by
    rw [htop, PCat.pair_fst]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw) ?_
  refine PullbackCone.IsLimit.mk hw
    (fun s => PCat.pair s.fst (s.snd ≫ PCat.snd (WType αW αC B) (.mon (CType αW αC B))))
    (fun s => PCat.pair_fst _ _)
    (fun s => ?_)
    (fun s m hm₁ hm₂ => ?_)
  · rw [htop, PCat.comp_pair, ← Category.assoc, PCat.pair_fst, PCat.pair_snd, s.condition,
      PCat.pair_eta]
  · rw [← PCat.pair_eta m, hm₁]
    congr 1
    have h2 := congrArg (· ≫ PCat.snd (WType αW αC B) (.mon (CType αW αC B))) hm₂
    rw [Category.assoc, htop, PCat.pair_snd] at h2
    exact h2

/-- Quotient backward bundle morphism in `PCat G_P` induced by a morphism in `STLCCat G`. -/
@[expose]
def dialBwdHom {G : Type u} {G_P : Type v} (αW αC : G → G_P) {A B : STLCCat G}
    (f : A ⟶ B) :
    (PType.prod (WType αW αC A) (.mon (CType αW αC B)) : PCat G_P) ⟶
      PType.prod (WType αW αC A) (.mon (CType αW αC A)) :=
  Quot.lift (fun M => Quot.mk _ (dialBwdTerm αW αC M))
    (fun _ _ h => Quot.sound (dialBwdTerm_cong αW αC h)) f

/-- Quotient forward morphism in `PCat G_P` induced by a morphism in `STLCCat G`. -/
@[expose]
def dialFwdHom {G : Type u} {G_P : Type v} (αW αC : G → G_P) {A B : STLCCat G}
    (f : A ⟶ B) :
    (WType αW αC A : PCat G_P) ⟶ WType αW αC B :=
  Quot.lift (fun M => Quot.mk _ (M.dialW αW αC))
    (fun _ _ h => Quot.sound (h.dialW αW αC)) f

/-- **Proposition 4.7** (`prop:dial_to_ElensP`): The Dialectica transformation defines a functor
$\mathrm{ST}\lambda\mathrm{C}_{\mathrm{cat}} \to
\mathcal{E}\mathrm{Lens}(\mathcal{P}_{\mathrm{dial,cat}})$
sending a simple type $A$ to $(W(A), \mathcal{M}[C(A)])$ (representing the bundle
$z^1 : W(A) \times \mathcal{M}[C(A)] \to W(A)$) and a term $z : A \vdash M : B$ to the forward map
$M^\bullet : W(A) \to W(B)$ together with the backward bundle map
$\langle z^1, z^2 \bind M_{(z^1)} \rangle : W(A) \times \mathcal{M}[C(B)] \to W(A) \times
\mathcal{M}[C(A)]$. -/
@[expose]
noncomputable def dialToELens {G : Type u} {G_P : Type v} (αW αC : G → G_P) :
    STLCCat G ⥤ ELens (PCat G_P) where
  obj A := ⟨WType αW αC A, .mon (CType αW αC A)⟩
  map {A B} f :=
    { fwd := dialFwdHom αW αC f
      bwd :=
        (PCat.prodIso (WType αW αC A) (.mon (CType αW αC B))).hom ≫
          dialBwdHom αW αC f ≫
          (PCat.prodIso (WType αW αC A) (.mon (CType αW αC A))).inv
      bwd_fst := by
        refine Quot.inductionOn f fun M => ?_
        simp only [Category.assoc, PCat.prodIso_inv_fst, dialBwdHom]
        rw [dial_lens_triangle, PCat.prodIso_hom_fst] }
  map_id A := by
    apply ELens.Hom.ext
    · rfl
    · dsimp only [ELens.id_bwd, STLCCat.id_def, dialBwdHom]
      have hid :
          (Quot.mk _ (dialBwdTerm αW αC (.var .here : STerm [A] A)) :
            (PType.prod (WType αW αC A) (.mon (CType αW αC A)) : PCat G_P) ⟶
              PType.prod (WType αW αC A) (.mon (CType αW αC A))) =
          𝟙 (PType.prod (WType αW αC A) (.mon (CType αW αC A)) : PCat G_P) := by
        rw [PCat.id_def]
        refine Quot.sound ?_
        refine .trans (.pair_cong (.refl _) ?_) (.pair_eta (.var .here))
        simp only [dialBwdCounterTerm, STerm.dialC_var_self]
        exact .bind_eta (.snd (.var .here))
      rw [hid, Category.id_comp, Iso.hom_inv_id]
  map_comp {A B C} f g := by
    refine Quot.inductionOn f fun M => Quot.inductionOn g fun N => ?_
    apply ELens.Hom.ext
    · exact Quot.sound (STerm.dialW_subst1 αW αC N M)
    · dsimp only [ELens.comp_bwd, STLCCat.comp_mk, dialFwdHom, dialBwdHom]
      have hmid :
          prod.lift prod.fst
            (prod.map (Quot.mk _ (M.dialW αW αC) : (WType αW αC A : PCat G_P) ⟶ WType αW αC B)
              (𝟙 (.mon (CType αW αC C))) ≫
              ((PCat.prodIso (WType αW αC B) (.mon (CType αW αC C))).hom ≫
                Quot.mk _ (dialBwdTerm αW αC N) ≫
                (PCat.prodIso (WType αW αC B) (.mon (CType αW αC B))).inv) ≫ prod.snd) =
          (PCat.prodIso (WType αW αC A) (.mon (CType αW αC C))).hom ≫
            Quot.mk _ (.pair (.fst (.var .here))
              (.bind (.snd (.var .here))
                ((N.dialC αW αC .here).subst1 ((M.dialW αW αC).subst1 (.fst (.var .here)))))) ≫
            (PCat.prodIso (WType αW αC A) (.mon (CType αW αC B))).inv := by
        apply prod.hom_ext
        · simp only [prod.lift_fst, Category.assoc, PCat.prodIso_inv_fst]
          have hfst :
              (Quot.mk _ (.pair (.fst (.var .here))
                (.bind (.snd (.var .here))
                  ((N.dialC αW αC .here).subst1 ((M.dialW αW αC).subst1 (.fst (.var .here)))))) :
                (PType.prod (WType αW αC A) (.mon (CType αW αC C)) : PCat G_P) ⟶
                  PType.prod (WType αW αC A) (.mon (CType αW αC B))) ≫
                PCat.fst (WType αW αC A) (.mon (CType αW αC B)) =
              PCat.fst (WType αW αC A) (.mon (CType αW αC C)) :=
            Quot.sound (.fst_pair _ _)
          rw [hfst, PCat.prodIso_hom_fst]
        · simp only [prod.lift_snd, Category.assoc, PCat.prodIso_inv_snd]
          rw [← Category.assoc (prod.map _ _), PCat.prodMap_comp_prodIso_hom, Category.assoc]
          congr 1
          have hsndL :
              (Quot.mk _ (dialBwdTerm αW αC N) :
                (PType.prod (WType αW αC B) (.mon (CType αW αC C)) : PCat G_P) ⟶
                  PType.prod (WType αW αC B) (.mon (CType αW αC B))) ≫
                PCat.snd (WType αW αC B) (.mon (CType αW αC B)) =
              Quot.mk _ (dialBwdCounterTerm αW αC N) :=
            Quot.sound (.snd_pair _ _)
          have hsndR :
              (Quot.mk _ (.pair (.fst (.var .here))
                (.bind (.snd (.var .here))
                  ((N.dialC αW αC .here).subst1 ((M.dialW αW αC).subst1 (.fst (.var .here)))))) :
                (PType.prod (WType αW αC A) (.mon (CType αW αC C)) : PCat G_P) ⟶
                  PType.prod (WType αW αC A) (.mon (CType αW αC B))) ≫
                PCat.snd (WType αW αC A) (.mon (CType αW αC B)) =
              Quot.mk _ (.bind (.snd (.var .here))
                ((N.dialC αW αC .here).subst1 ((M.dialW αW αC).subst1 (.fst (.var .here))))) :=
            Quot.sound (.snd_pair _ _)
          rw [hsndL, hsndR]
          have hpair :
              PCat.pair
                (PCat.fst (WType αW αC A) (.mon (CType αW αC C)) ≫
                  (Quot.mk _ (M.dialW αW αC) : (WType αW αC A : PCat G_P) ⟶ WType αW αC B))
                (PCat.snd (WType αW αC A) (.mon (CType αW αC C)) ≫
                  𝟙 (PType.mon (CType αW αC C))) =
              Quot.mk _ (.pair ((M.dialW αW αC).subst1 (.fst (.var .here)))
                (.snd (.var .here))) := by
            rw [Category.comp_id]
            rfl
          rw [hpair, PCat.comp_mk]
          refine Quot.sound ?_
          let z : PTerm [.prod (WType αW αC A) (.mon (CType αW αC C))]
              (.prod (WType αW αC B) (.mon (CType αW αC C))) :=
            .pair ((M.dialW αW αC).subst1 (.fst (.var .here))) (.snd (.var .here))
          change PEqv ((dialBwdCounterTerm αW αC N).subst1 z) _
          rw [dialBwdCounterTerm_subst1]
          exact .bind_cong (.snd_pair _ _) (PEqv.subst1 (.refl _) (.fst_pair _ _))
      rw [hmid, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      congr 1
      rw [← Category.assoc]
      congr 1
      rw [PCat.comp_mk]
      refine Quot.sound ?_
      let w : PTerm [.prod (WType αW αC A) (.mon (CType αW αC C))]
          (.prod (WType αW αC A) (.mon (CType αW αC B))) :=
        .pair (.fst (.var .here))
          (.bind (.snd (.var .here))
            ((N.dialC αW αC .here).subst1 ((M.dialW αW αC).subst1 (.fst (.var .here)))))
      change PEqv (dialBwdTerm αW αC (N.subst1 M)) ((dialBwdTerm αW αC M).subst1 w)
      have hwSub :
          (dialBwdTerm αW αC M).subst1 w =
          .pair (.fst w) (.bind (.snd w) ((M.dialC αW αC .here).subst1 (.fst w))) :=
        congrArg (PTerm.pair (.fst w)) (dialBwdCounterTerm_subst1 αW αC M w)
      rw [hwSub, dialBwdTerm, dialBwdCounterTerm]
      refine .pair_cong (.symm (.fst_pair _ _)) ?_
      let z1 : PTerm [.prod (WType αW αC A) (.mon (CType αW αC C))] (WType αW αC A) :=
        .fst (.var .here)
      have hsubComp :
          ((PTerm.lam (.bind (.app ((N.dialC αW αC .here).subst1 (M.dialW αW αC)).wk (.var .here))
            (M.dialC αW αC .here).wk)).subst1 z1) =
          .lam (.bind
            (.app ((N.dialC αW αC .here).subst1 ((M.dialW αW αC).subst1 z1)).wk (.var .here))
            ((M.dialC αW αC .here).subst1 z1).wk) :=
        congrArg PTerm.lam (congrArg₂ PTerm.bind
          (congrArg (fun t => PTerm.app t (.var .here))
            ((PTerm.wk_subst _ _).trans (congrArg PTerm.wk (PTerm.subst1_subst _ _ _))))
          (PTerm.wk_subst _ _))
      change PEqv (.bind (.snd (.var .here)) (((N.subst1 M).dialC αW αC .here).subst1 z1)) _
      refine .trans (.bind_cong (.refl _)
        ((STerm.dialC_subst1_here αW αC N M).subst1 (.refl z1))) ?_
      rw [hsubComp]
      refine .trans (.symm (.bind_assoc (.snd (.var .here))
        ((N.dialC αW αC .here).subst1 ((M.dialW αW αC).subst1 z1))
        ((M.dialC αW αC .here).subst1 z1))) ?_
      exact .bind_cong (.symm (.snd_pair _ _))
        (.symm (PEqv.subst1 (.refl _) (.fst_pair _ _)))

@[simp]
theorem dialToELens_obj {G : Type u} {G_P : Type v} (αW αC : G → G_P) (A : STLCCat G) :
    (dialToELens αW αC).obj A = ⟨WType αW αC A, .mon (CType αW αC A)⟩ := rfl

@[simp]
theorem dialToELens_map_fwd {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : STLCCat G} (M : STerm [A] B) :
    ((dialToELens αW αC).map (Quot.mk _ M : A ⟶ B)).fwd = Quot.mk _ (M.dialW αW αC) := rfl

@[simp]
theorem dialToELens_map_bwd {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : STLCCat G} (M : STerm [A] B) :
    ((dialToELens αW αC).map (Quot.mk _ M : A ⟶ B)).bwd =
      (PCat.prodIso (WType αW αC A) (.mon (CType αW αC B))).hom ≫
        Quot.mk _ (dialBwdTerm αW αC M) ≫
        (PCat.prodIso (WType αW αC A) (.mon (CType αW αC A))).inv := rfl

end FunctorToELens

/-! ### 6. Corollary 4.8 (`cor:dial=functor`) -/

section FunctorToEDial

/-- **Corollary 4.8** (`cor:dial=functor`): The Dialectica transformation as a functor
$\mathrm{ST}\lambda\mathrm{C}_{\mathrm{cat}} \to
\mathcal{E}\mathrm{Lens}(\mathcal{P}_{\mathrm{dial,cat}}) \xrightarrow{G}
\mathcal{E}\mathrm{Dial}(\mathcal{P}_{\mathrm{dial,cat}})$, obtained by composing
`dialToELens` with `ELens.toEDial`. -/
@[expose]
noncomputable def dialToEDial {G : Type u} {G_P : Type v} (αW αC : G → G_P) :
    STLCCat G ⥤ EDial (PCat G_P) :=
  dialToELens αW αC ⋙ ELens.toEDial

/-- Definitional factorization of `dialToEDial` through `ELens (PCat G_P)`. -/
theorem dialToEDial_def {G : Type u} {G_P : Type v} (αW αC : G → G_P) :
    dialToEDial αW αC = dialToELens αW αC ⋙ ELens.toEDial := rfl

@[simp]
theorem dialToEDial_obj {G : Type u} {G_P : Type v} (αW αC : G → G_P) (A : STLCCat G) :
    (dialToEDial αW αC).obj A = ⟨WType αW αC A, .mon (CType αW αC A)⟩ := rfl

@[simp]
theorem dialToEDial_map_f {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : STLCCat G} (M : STerm [A] B) :
    ((dialToEDial αW αC).map (Quot.mk _ M : A ⟶ B)).f = Quot.mk _ (M.dialW αW αC) := rfl

/-- Explicit backward component of `dialToEDial` (Corollary 4.8): up to `PCat.prodIso`, it is the
equational class of $z : W(A) \times \mathcal{M}[C(B)] \vdash z^2 \bind M_{(z^1)} :
\mathcal{M}[C(A)]$. -/
theorem dialToEDial_map_F {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : STLCCat G} (M : STerm [A] B) :
    ((dialToEDial αW αC).map (Quot.mk _ M : A ⟶ B)).F =
      (PCat.prodIso (WType αW αC A) (.mon (CType αW αC B))).hom ≫
        Quot.mk _ (dialBwdCounterTerm αW αC M) := by
  have h :
      ((PCat.prodIso (WType αW αC A) (.mon (CType αW αC B))).hom ≫
        Quot.mk _ (dialBwdTerm αW αC M) ≫
        (PCat.prodIso (WType αW αC A) (.mon (CType αW αC A))).inv) ≫ prod.snd =
      (PCat.prodIso (WType αW αC A) (.mon (CType αW αC B))).hom ≫
        Quot.mk _ (dialBwdCounterTerm αW αC M) := by
    rw [Category.assoc, Category.assoc, PCat.prodIso_inv_snd]
    congr 1
    exact Quot.sound (PEqv.snd_pair _ _)
  exact h

/-- **Corollary 4.8 (specialization $z := \langle x, [y] \rangle$, syntactic form)**: substituting
$z := \langle x, [y] \rangle$ into $z^2 \bind M_{(z^1)}$ yields $M_x\,y$, and abstracting over $y$
recovers $x : W(A) \vdash M_x : C(B) \to \mathcal{M}[C(A)]$. -/
theorem dialBwdCounterTerm_subst1_ret {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : SType G} (M : STerm [A] B) :
    PEqv
      (.lam ((dialBwdCounterTerm αW αC M).subst1 (.pair (.var (.there .here)) (.ret (.var .here)))))
      (M.dialC αW αC .here) := by
  refine .trans (.lam_cong ?_) (.lam_eta (M.dialC αW αC .here))
  rw [dialBwdCounterTerm_subst1]
  refine .trans (.bind_cong (.snd_pair _ _) (PEqv.subst1 (.refl _) (.fst_pair _ _))) ?_
  rw [PTerm.subst1_var_there_here]
  exact .bind_ret _ _

/-- **Corollary 4.8 (specialization $z := \langle x, [y] \rangle$, categorical form)**: precomposing
the backward component of `dialToEDial` with $\mathrm{id}_{W(A)} \times [\cdot]$ yields the
uncurried counter map $z : W(A) \times C(B) \vdash M_{(z^1)}\,z^2 : \mathcal{M}[C(A)]$. -/
theorem dialToEDial_map_F_comp_ret {G : Type u} {G_P : Type v} (αW αC : G → G_P)
    {A B : STLCCat G} (M : STerm [A] B) :
    (PCat.prodIso (WType αW αC A) (CType αW αC B)).inv ≫
      prod.map (𝟙 (WType αW αC A))
        (Quot.mk _ (.ret (.var .here)) : (CType αW αC B : PCat G_P) ⟶ .mon (CType αW αC B)) ≫
      ((dialToEDial αW αC).map (Quot.mk _ M : A ⟶ B)).F =
    Quot.mk _ (.app ((M.dialC αW αC .here).subst1 (.fst (.var .here))) (.snd (.var .here))) := by
  have h1 :
      (PCat.prodIso (WType αW αC A) (CType αW αC B)).inv ≫
        prod.map (𝟙 (WType αW αC A))
          (Quot.mk _ (.ret (.var .here)) : (CType αW αC B : PCat G_P) ⟶ .mon (CType αW αC B)) ≫
        ((PCat.prodIso (WType αW αC A) (.mon (CType αW αC B))).hom ≫
          Quot.mk _ (dialBwdCounterTerm αW αC M)) =
      Quot.mk _ (.app ((M.dialC αW αC .here).subst1 (.fst (.var .here))) (.snd (.var .here))) := by
    rw [← Category.assoc (prod.map _ _), ← Category.assoc (PCat.prodIso _ _).inv,
      Category.assoc (PCat.prodIso _ _).inv, PCat.prodMap_comp_prodIso_hom, ← Category.assoc,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have hpair :
        PCat.pair
          (PCat.fst (WType αW αC A) (CType αW αC B) ≫ 𝟙 (WType αW αC A))
          (PCat.snd (WType αW αC A) (CType αW αC B) ≫
            (Quot.mk _ (.ret (.var .here)) : (CType αW αC B : PCat G_P) ⟶ .mon (CType αW αC B))) =
        Quot.mk _ (.pair (.fst (.var .here)) (.ret (.snd (.var .here)))) := by
      rw [Category.comp_id]; rfl
    rw [hpair, PCat.comp_mk]
    refine Quot.sound ?_
    rw [dialBwdCounterTerm_subst1]
    exact .trans (.bind_cong (.snd_pair _ _) (PEqv.subst1 (.refl _) (.fst_pair _ _)))
      (.bind_ret _ _)
  exact (congrArg (fun k => (PCat.prodIso (WType αW αC A) (CType αW αC B)).inv ≫
    prod.map (𝟙 (WType αW αC A))
      (Quot.mk _ (.ret (.var .here)) : (CType αW αC B : PCat G_P) ⟶ .mon (CType αW αC B)) ≫ k)
    (dialToEDial_map_F αW αC M)).trans h1

end FunctorToEDial

end Papers.arxiv_2410_22494
