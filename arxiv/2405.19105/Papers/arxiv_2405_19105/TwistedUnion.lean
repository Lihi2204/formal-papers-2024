module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Albano, Marzia Mazzotta, Paola
   Stefanelli, "Reflections to set-theoretic solutions of the Yang-Baxter equation",
   arXiv:2405.19105, https://arxiv.org/abs/2405.19105, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.034. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19105.RackReflections
public import Papers.arxiv_2405_19105.RightNondegenerate

/-!
# Reflections of Twisted Unions of Solutions

This module formalizes Section 5.3 ("The reflection of the twisted unions") of Andrea Albano,
Marzia Mazzotta, and Paola Stefanelli, *Reflections to set-theoretic solutions of the Yang-Baxter
equation* (`arXiv:2405.19105`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

It covers the generalized twisted union `twistedUnionSol` on disjoint sums `X ⊕ Y`, its
10-condition YBE characterization (`prop:gen-twisted-union`), the Lyubashenko twisted union
(`ex_lyu`) and its separation criterion, the bijective non-degenerate and involutive ESS
corollaries (`cor:gen-twisted-union`), the non-involutive twist-map construction on `Fin 3 ⊕ Fin 3`,
the mixed left-rack / right-rack twisted union (`ex_twi`), the reflection theorem (`teo_twi`), and
the three closing reflection examples.

## Main declarations

- `Papers.«arxiv-2405.19105».twistedUnionSol`, `Papers.«arxiv-2405.19105».IsTwistedUnionCompat`,
  `Papers.«arxiv-2405.19105».isYBESolution_twistedUnionSol`,
  `Papers.«arxiv-2405.19105».isYBESolution_twistedUnionSol_iff`: generalized twisted union and
  compatibility characterization (`prop:gen-twisted-union`).
- `Papers.«arxiv-2405.19105».isYBESolution_twistedUnionSol_lyubashenkoSol`,
  `Papers.«arxiv-2405.19105».exists_eq_lyubashenkoSol_twistedUnionSol_iff`,
  `Papers.«arxiv-2405.19105».exists_not_lyubashenkoSol_twistedUnionSol_bool`: Lyubashenko twisted
  union and non-Lyubashenko separation (`ex_lyu`).
- `Papers.«arxiv-2405.19105».bijective_twistedUnionSol`,
  `Papers.«arxiv-2405.19105».isNondegenerateYBESolution_twistedUnionSol`,
  `Papers.«arxiv-2405.19105».isInvolutiveYBESolution_twistedUnionSol_inv`,
  `Papers.«arxiv-2405.19105».isInvolutiveYBESolution_twistedUnionSol_swap_iff`,
  `Papers.«arxiv-2405.19105».exNonInvolutiveTwist_witness`: bijective non-degenerate, involutive
  ESS, and non-involutive twist-map constructions (`cor:gen-twisted-union`).
- `Papers.«arxiv-2405.19105».isYBESolution_twistedUnionSol_leftShelfSol_rightShelfSol`,
  `Papers.«arxiv-2405.19105».bijective_twistedUnionSol_leftShelfSol_rightShelfSol`,
  `Papers.«arxiv-2405.19105».isNondegenerateYBESolution_twistedUnionSol_leftShelfSol_rightShelfSol`:
  mixed left-rack / right-rack twisted union (`ex_twi`).
- `Papers.«arxiv-2405.19105».isReflection_twistedUnionSol`,
  `Papers.«arxiv-2405.19105».isReflection_twistedUnionSol_iff`,
  `Papers.«arxiv-2405.19105».isReflection_twistedUnionSol_of_solEquiv`,
  `Papers.«arxiv-2405.19105».isReflection_twistedUnionSol_lyubashenkoSol`,
  `Papers.«arxiv-2405.19105».isReflection_twistedUnionSol_leftShelfSol_rightShelfSol`:
  reflection characterization (`teo_twi`) and closing examples.

## Source notes

In `\label{ex_twi}`, assuming only $\kappa \in C_{\End(R, \triangleright)}(\LMlt(R))$ yields a
Yang--Baxter solution, while bijectivity and non-degeneracy of the twisted union additionally
require $\kappa$ to be a shelf automorphism in $C_{\Aut(R, \triangleright)}(\LMlt(R))$. In the
first example following `\label{teo_twi}`, twisted-union YBE compatibility holds when `eX` and
`eY` are involutive, and reflection invariance additionally requires $\kappa$ and $\kappa'$ to
commute with `eX ∘ eX` and `eY ∘ eY`. Counterexamples for both points are isolated separately.
-/

@[expose] public section

namespace Papers.arxiv_2405_19105

open YangBaxter
open scoped Quandles
open scoped Papers.arxiv_2405_19105

/-! ### Generalized Twisted Union and Compatibility (`prop:gen-twisted-union`) -/

section TwistedUnionDefinition
variable {X Y : Type*}

/-- Generalized twisted union map on $(X \oplus Y) \times (X \oplus Y)$ determined by maps
`u : X × X → X × X`, `v : Y × Y → Y × Y`, `f α : X → X`, and `g β : Y → Y`
(`\label{prop:gen-twisted-union}`). -/
def twistedUnionSol (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (p : (X ⊕ Y) × (X ⊕ Y)) : (X ⊕ Y) × (X ⊕ Y) :=
  match p.1, p.2 with
  | Sum.inl x₁, Sum.inl x₂ => Prod.map Sum.inl Sum.inl (u (x₁, x₂))
  | Sum.inr y₁, Sum.inr y₂ => Prod.map Sum.inr Sum.inr (v (y₁, y₂))
  | Sum.inl x, Sum.inr y => (Sum.inr (g y), Sum.inl (f x))
  | Sum.inr y, Sum.inl x => (Sum.inl (α x), Sum.inr (β y))

lemma twistedUnionSol_def (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (p : (X ⊕ Y) × (X ⊕ Y)) :
    twistedUnionSol u v f α g β p = match p.1, p.2 with
      | Sum.inl x₁, Sum.inl x₂ => Prod.map Sum.inl Sum.inl (u (x₁, x₂))
      | Sum.inr y₁, Sum.inr y₂ => Prod.map Sum.inr Sum.inr (v (y₁, y₂))
      | Sum.inl x, Sum.inr y => (Sum.inr (g y), Sum.inl (f x))
      | Sum.inr y, Sum.inl x => (Sum.inl (α x), Sum.inr (β y)) := rfl

@[simp, grind =] lemma twistedUnionSol_inl_inl (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (x₁ x₂ : X) :
    twistedUnionSol u v f α g β (Sum.inl x₁, Sum.inl x₂) =
      Prod.map Sum.inl Sum.inl (u (x₁, x₂)) := rfl

@[simp, grind =] lemma twistedUnionSol_inr_inr (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (y₁ y₂ : Y) :
    twistedUnionSol u v f α g β (Sum.inr y₁, Sum.inr y₂) =
      Prod.map Sum.inr Sum.inr (v (y₁, y₂)) := rfl

@[simp, grind =] lemma twistedUnionSol_inl_inr (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (x : X) (y : Y) :
    twistedUnionSol u v f α g β (Sum.inl x, Sum.inr y) = (Sum.inr (g y), Sum.inl (f x)) := rfl

@[simp, grind =] lemma twistedUnionSol_inr_inl (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (y : Y) (x : X) :
    twistedUnionSol u v f α g β (Sum.inr y, Sum.inl x) = (Sum.inl (α x), Sum.inr (β y)) := rfl

@[grind =] lemma ybeLeft_twistedUnionSol_inl_inl (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (x₁ x₂ : X) :
    ybeLeft (twistedUnionSol u v f α g β) (Sum.inl x₁) (Sum.inl x₂) =
      Sum.inl (ybeLeft u x₁ x₂) := rfl

@[grind =] lemma ybeLeft_twistedUnionSol_inr_inr (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (y₁ y₂ : Y) :
    ybeLeft (twistedUnionSol u v f α g β) (Sum.inr y₁) (Sum.inr y₂) =
      Sum.inr (ybeLeft v y₁ y₂) := rfl

@[grind =] lemma ybeLeft_twistedUnionSol_inl_inr (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (x : X) (y : Y) :
    ybeLeft (twistedUnionSol u v f α g β) (Sum.inl x) (Sum.inr y) = Sum.inr (g y) := rfl

@[grind =] lemma ybeLeft_twistedUnionSol_inr_inl (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (y : Y) (x : X) :
    ybeLeft (twistedUnionSol u v f α g β) (Sum.inr y) (Sum.inl x) = Sum.inl (α x) := rfl

@[grind =] lemma ybeRight_twistedUnionSol_inl_inl (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (x₂ x₁ : X) :
    ybeRight (twistedUnionSol u v f α g β) (Sum.inl x₂) (Sum.inl x₁) =
      Sum.inl (ybeRight u x₂ x₁) := rfl

@[grind =] lemma ybeRight_twistedUnionSol_inr_inr (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (y₂ y₁ : Y) :
    ybeRight (twistedUnionSol u v f α g β) (Sum.inr y₂) (Sum.inr y₁) =
      Sum.inr (ybeRight v y₂ y₁) := rfl

@[grind =] lemma ybeRight_twistedUnionSol_inr_inl (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (y : Y) (x : X) :
    ybeRight (twistedUnionSol u v f α g β) (Sum.inr y) (Sum.inl x) = Sum.inl (f x) := rfl

@[grind =] lemma ybeRight_twistedUnionSol_inl_inr (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (x : X) (y : Y) :
    ybeRight (twistedUnionSol u v f α g β) (Sum.inl x) (Sum.inr y) = Sum.inr (β y) := rfl

lemma ybeLeft_twistedUnionSol_inl (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (x : X) :
    ybeLeft (twistedUnionSol u v f α g β) (Sum.inl x) = Sum.map (ybeLeft u x) g := by
  funext b; cases b <;> rfl

lemma ybeLeft_twistedUnionSol_inr (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (y : Y) :
    ybeLeft (twistedUnionSol u v f α g β) (Sum.inr y) = Sum.map α (ybeLeft v y) := by
  funext b; cases b <;> rfl

lemma ybeRight_twistedUnionSol_inl (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (x : X) :
    ybeRight (twistedUnionSol u v f α g β) (Sum.inl x) = Sum.map (ybeRight u x) β := by
  funext a; cases a <;> rfl

lemma ybeRight_twistedUnionSol_inr (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) (y : Y) :
    ybeRight (twistedUnionSol u v f α g β) (Sum.inr y) = Sum.map f (ybeRight v y) := by
  funext a; cases a <;> rfl

/-- The 10 compatibility conditions characterizing when `twistedUnionSol u v f α g β` is a
Yang--Baxter solution (`\label{prop:gen-twisted-union}`). -/
def IsTwistedUnionCompat (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) : Prop :=
  α ∘ f = f ∘ α ∧ g ∘ β = β ∘ g ∧
  Prod.map f f ∘ u = u ∘ Prod.map f f ∧ Prod.map g g ∘ v = v ∘ Prod.map g g ∧
  Prod.map α α ∘ u = u ∘ Prod.map α α ∧ Prod.map β β ∘ v = v ∘ Prod.map β β ∧
  (∀ x : X, α ∘ ybeLeft u (f x) = ybeLeft u x ∘ α) ∧
  (∀ y : Y, β ∘ ybeRight v (g y) = ybeRight v y ∘ β) ∧
  (∀ x : X, f ∘ ybeRight u (α x) = ybeRight u x ∘ f) ∧
  (∀ y : Y, g ∘ ybeLeft v (β y) = ybeLeft v y ∘ g)

lemma isTwistedUnionCompat_def (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) :
    IsTwistedUnionCompat u v f α g β =
      (α ∘ f = f ∘ α ∧ g ∘ β = β ∘ g ∧
      Prod.map f f ∘ u = u ∘ Prod.map f f ∧ Prod.map g g ∘ v = v ∘ Prod.map g g ∧
      Prod.map α α ∘ u = u ∘ Prod.map α α ∧ Prod.map β β ∘ v = v ∘ Prod.map β β ∧
      (∀ x : X, α ∘ ybeLeft u (f x) = ybeLeft u x ∘ α) ∧
      (∀ y : Y, β ∘ ybeRight v (g y) = ybeRight v y ∘ β) ∧
      (∀ x : X, f ∘ ybeRight u (α x) = ybeRight u x ∘ f) ∧
      (∀ y : Y, g ∘ ybeLeft v (β y) = ybeLeft v y ∘ g)) := rfl

@[simp, grind =] lemma isTwistedUnionCompat_iff (u : X × X → X × X) (v : Y × Y → Y × Y)
    (f α : X → X) (g β : Y → Y) :
    IsTwistedUnionCompat u v f α g β ↔
      α ∘ f = f ∘ α ∧ g ∘ β = β ∘ g ∧
      Prod.map f f ∘ u = u ∘ Prod.map f f ∧ Prod.map g g ∘ v = v ∘ Prod.map g g ∧
      Prod.map α α ∘ u = u ∘ Prod.map α α ∧ Prod.map β β ∘ v = v ∘ Prod.map β β ∧
      (∀ x : X, α ∘ ybeLeft u (f x) = ybeLeft u x ∘ α) ∧
      (∀ y : Y, β ∘ ybeRight v (g y) = ybeRight v y ∘ β) ∧
      (∀ x : X, f ∘ ybeRight u (α x) = ybeRight u x ∘ f) ∧
      (∀ y : Y, g ∘ ybeLeft v (β y) = ybeLeft v y ∘ g) := Iff.rfl

private lemma ybeLeft_map_of_prodMap {A : Type*} {w : A × A → A × A} {h : A → A}
    (hw : Prod.map h h ∘ w = w ∘ Prod.map h h) (a b : A) :
    h (ybeLeft w a b) = ybeLeft w (h a) (h b) :=
  congrArg Prod.fst (congrFun hw (a, b))

private lemma ybeRight_map_of_prodMap {A : Type*} {w : A × A → A × A} {h : A → A}
    (hw : Prod.map h h ∘ w = w ∘ Prod.map h h) (b a : A) :
    h (ybeRight w b a) = ybeRight w (h b) (h a) :=
  congrArg Prod.snd (congrFun hw (a, b))

private lemma prodMap_comp_eq_of_ybe {A : Type*} {w : A × A → A × A} {h : A → A}
    (hL : ∀ a b : A, h (ybeLeft w a b) = ybeLeft w (h a) (h b))
    (hR : ∀ b a : A, h (ybeRight w b a) = ybeRight w (h b) (h a)) :
    Prod.map h h ∘ w = w ∘ Prod.map h h :=
  funext fun ⟨a, b⟩ ↦ Prod.ext (hL a b) (hR b a)

/-- Forward direction of Proposition `\label{prop:gen-twisted-union}` (unconditional on
nonemptiness): if `u` and `v` are YBE solutions satisfying `IsTwistedUnionCompat`, then
`twistedUnionSol u v f α g β` is a YBE solution. -/
theorem isYBESolution_twistedUnionSol {u : X × X → X × X} {v : Y × Y → Y × Y}
    {f α : X → X} {g β : Y → Y} (hu : IsYBESolution u) (hv : IsYBESolution v)
    (hcomp : IsTwistedUnionCompat u v f α g β) :
    IsYBESolution (twistedUnionSol u v f α g β) := by
  rcases (isTwistedUnionCompat_iff u v f α g β).mp hcomp with
    ⟨hfa, hgb, hfu, hgv, hαu, hβv, hαL, hβR, hfR, hgL⟩
  refine (isYBESolution_iff_y1_y2_y3 _).mpr ⟨fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · rcases a with x | x <;> rcases b with y | y <;> rcases c with z | z <;>
      simp only [ybeLeft_twistedUnionSol_inl_inl, ybeLeft_twistedUnionSol_inr_inr,
        ybeLeft_twistedUnionSol_inl_inr, ybeLeft_twistedUnionSol_inr_inl,
        ybeRight_twistedUnionSol_inl_inl, ybeRight_twistedUnionSol_inr_inr,
        ybeRight_twistedUnionSol_inl_inr, ybeRight_twistedUnionSol_inr_inl]
    · exact congrArg Sum.inl (ybe_y1 hu x y z)
    · exact congrArg Sum.inl (congrFun (hαL x) z).symm
    · exact congrArg Sum.inr (ybeLeft_map_of_prodMap hgv y z)
    · exact congrArg Sum.inl (ybeLeft_map_of_prodMap hαu y z)
    · exact congrArg Sum.inr (congrFun (hgL x) z).symm
    · exact congrArg Sum.inr (ybe_y1 hv x y z)
  · rcases a with x | x <;> rcases b with y | y <;> rcases c with z | z <;>
      simp only [ybeLeft_twistedUnionSol_inl_inl, ybeLeft_twistedUnionSol_inr_inr,
        ybeLeft_twistedUnionSol_inl_inr, ybeLeft_twistedUnionSol_inr_inl,
        ybeRight_twistedUnionSol_inl_inl, ybeRight_twistedUnionSol_inr_inr,
        ybeRight_twistedUnionSol_inl_inr, ybeRight_twistedUnionSol_inr_inl]
    · exact congrArg Sum.inl (ybe_y2 hu x y z)
    · exact congrArg Sum.inl (ybeLeft_map_of_prodMap hfu x y).symm
    · exact congrArg Sum.inr (congrFun hgb y)
    · exact congrArg Sum.inr (ybeRight_map_of_prodMap hgv z y)
    · exact congrArg Sum.inl (ybeRight_map_of_prodMap hαu z y)
    · exact congrArg Sum.inl (congrFun hfa y)
    · exact congrArg Sum.inr (ybeLeft_map_of_prodMap hβv x y).symm
    · exact congrArg Sum.inr (ybe_y2 hv x y z)
  · rcases a with x | x <;> rcases b with y | y <;> rcases c with z | z <;>
      simp only [ybeLeft_twistedUnionSol_inl_inl, ybeLeft_twistedUnionSol_inr_inr,
        ybeLeft_twistedUnionSol_inl_inr, ybeLeft_twistedUnionSol_inr_inl,
        ybeRight_twistedUnionSol_inl_inl, ybeRight_twistedUnionSol_inr_inr,
        ybeRight_twistedUnionSol_inl_inr, ybeRight_twistedUnionSol_inr_inl]
    · exact congrArg Sum.inl (ybe_y3 hu x y z)
    · exact congrArg Sum.inl (ybeRight_map_of_prodMap hfu y x)
    · exact congrArg Sum.inl (congrFun (hfR z) x).symm
    · exact congrArg Sum.inr (congrFun (hβR z) x).symm
    · exact congrArg Sum.inr (ybeRight_map_of_prodMap hβv y x)
    · exact congrArg Sum.inr (ybe_y3 hv x y z)

/-- Proposition `\label{prop:gen-twisted-union}`: for nonempty `X` and `Y` and YBE solutions
`u` and `v`, `twistedUnionSol u v f α g β` is a YBE solution iff `IsTwistedUnionCompat u v f α g β`
holds. -/
theorem isYBESolution_twistedUnionSol_iff [Nonempty X] [Nonempty Y]
    {u : X × X → X × X} {v : Y × Y → Y × Y} (hu : IsYBESolution u) (hv : IsYBESolution v)
    (f α : X → X) (g β : Y → Y) :
    IsYBESolution (twistedUnionSol u v f α g β) ↔ IsTwistedUnionCompat u v f α g β := by
  refine ⟨fun hr ↦ (isTwistedUnionCompat_iff u v f α g β).mpr ?_,
    isYBESolution_twistedUnionSol hu hv⟩
  let x₀ : X := Classical.arbitrary X
  let y₀ : Y := Classical.arbitrary Y
  refine ⟨funext fun x ↦ ?_, funext fun y ↦ ?_,
    prodMap_comp_eq_of_ybe (fun a b ↦ ?_) (fun b a ↦ ?_),
    prodMap_comp_eq_of_ybe (fun a b ↦ ?_) (fun b a ↦ ?_),
    prodMap_comp_eq_of_ybe (fun a b ↦ ?_) (fun b a ↦ ?_),
    prodMap_comp_eq_of_ybe (fun a b ↦ ?_) (fun b a ↦ ?_),
    fun x ↦ funext fun z ↦ ?_, fun y ↦ funext fun z ↦ ?_,
    fun x ↦ funext fun z ↦ ?_, fun y ↦ funext fun z ↦ ?_⟩
  · have h := ybe_y2 hr (Sum.inr y₀) (Sum.inl x) (Sum.inr y₀)
    simpa only [Function.comp_apply, ybeLeft_twistedUnionSol_inr_inl,
      ybeRight_twistedUnionSol_inr_inl, ybeRight_twistedUnionSol_inl_inr,
      ybeLeft_twistedUnionSol_inl_inr] using Sum.inl.inj h
  · have h := ybe_y2 hr (Sum.inl x₀) (Sum.inr y) (Sum.inl x₀)
    simpa only [Function.comp_apply, ybeLeft_twistedUnionSol_inl_inr,
      ybeRight_twistedUnionSol_inl_inr, ybeRight_twistedUnionSol_inr_inl,
      ybeLeft_twistedUnionSol_inr_inl] using Sum.inr.inj h
  · have h := ybe_y2 hr (Sum.inl a) (Sum.inl b) (Sum.inr y₀)
    simpa only [ybeLeft_twistedUnionSol_inl_inr, ybeRight_twistedUnionSol_inl_inr,
      ybeLeft_twistedUnionSol_inl_inl, ybeRight_twistedUnionSol_inl_inl, ybeLeft_apply] using
      (Sum.inl.inj h).symm
  · have h := ybe_y3 hr (Sum.inl a) (Sum.inl b) (Sum.inr y₀)
    simpa only [ybeRight_twistedUnionSol_inl_inl, ybeRight_twistedUnionSol_inl_inr,
      ybeRight_twistedUnionSol_inr_inl, ybeLeft_twistedUnionSol_inl_inr, ybeRight_apply] using
      Sum.inl.inj h
  · have h := ybe_y1 hr (Sum.inl x₀) (Sum.inr a) (Sum.inr b)
    simpa only [ybeLeft_twistedUnionSol_inl_inr, ybeLeft_twistedUnionSol_inr_inr,
      ybeRight_twistedUnionSol_inl_inr, ybeLeft_apply] using Sum.inr.inj h
  · have h := ybe_y2 hr (Sum.inl x₀) (Sum.inr a) (Sum.inr b)
    simpa only [ybeLeft_twistedUnionSol_inr_inr, ybeRight_twistedUnionSol_inl_inr,
      ybeLeft_twistedUnionSol_inl_inr, ybeRight_twistedUnionSol_inr_inr, ybeRight_apply] using
      Sum.inr.inj h
  · have h := ybe_y1 hr (Sum.inr y₀) (Sum.inl a) (Sum.inl b)
    simpa only [ybeLeft_twistedUnionSol_inr_inl, ybeLeft_twistedUnionSol_inl_inl,
      ybeRight_twistedUnionSol_inr_inl, ybeLeft_apply] using Sum.inl.inj h
  · have h := ybe_y2 hr (Sum.inr y₀) (Sum.inl a) (Sum.inl b)
    simpa only [ybeLeft_twistedUnionSol_inl_inl, ybeRight_twistedUnionSol_inr_inl,
      ybeLeft_twistedUnionSol_inr_inl, ybeRight_twistedUnionSol_inl_inl, ybeRight_apply] using
      Sum.inl.inj h
  · have h := ybe_y2 hr (Sum.inr a) (Sum.inr b) (Sum.inl x₀)
    simpa only [ybeLeft_twistedUnionSol_inr_inl, ybeRight_twistedUnionSol_inr_inl,
      ybeLeft_twistedUnionSol_inr_inr, ybeRight_twistedUnionSol_inr_inr, ybeLeft_apply] using
      (Sum.inr.inj h).symm
  · have h := ybe_y3 hr (Sum.inr a) (Sum.inr b) (Sum.inl x₀)
    simpa only [ybeRight_twistedUnionSol_inr_inr, ybeRight_twistedUnionSol_inr_inl,
      ybeRight_twistedUnionSol_inl_inr, ybeLeft_twistedUnionSol_inr_inl, ybeRight_apply] using
      Sum.inr.inj h
  · have h := ybe_y1 hr (Sum.inl x) (Sum.inr y₀) (Sum.inl z)
    simpa only [Function.comp_apply, ybeLeft_twistedUnionSol_inl_inl,
      ybeLeft_twistedUnionSol_inr_inl, ybeLeft_twistedUnionSol_inl_inr,
      ybeRight_twistedUnionSol_inl_inr, ybeLeft_apply] using (Sum.inl.inj h).symm
  · have h := ybe_y3 hr (Sum.inr z) (Sum.inl x₀) (Sum.inr y)
    simpa only [Function.comp_apply, ybeRight_twistedUnionSol_inr_inr,
      ybeRight_twistedUnionSol_inl_inr, ybeRight_twistedUnionSol_inr_inl,
      ybeLeft_twistedUnionSol_inr_inl, ybeRight_apply] using (Sum.inr.inj h).symm
  · have h := ybe_y3 hr (Sum.inl z) (Sum.inr y₀) (Sum.inl x)
    simpa only [Function.comp_apply, ybeRight_twistedUnionSol_inl_inl,
      ybeRight_twistedUnionSol_inr_inl, ybeRight_twistedUnionSol_inl_inr,
      ybeLeft_twistedUnionSol_inl_inr, ybeRight_apply] using (Sum.inl.inj h).symm
  · have h := ybe_y1 hr (Sum.inr y) (Sum.inl x₀) (Sum.inr z)
    simpa only [Function.comp_apply, ybeLeft_twistedUnionSol_inr_inr,
      ybeLeft_twistedUnionSol_inl_inr, ybeLeft_twistedUnionSol_inr_inl,
      ybeRight_twistedUnionSol_inr_inl, ybeLeft_apply] using (Sum.inr.inj h).symm

end TwistedUnionDefinition

/-! ### Lyubashenko Twisted Union (`ex_lyu`) -/

section LyubashenkoTwistedUnion

/-- Compatibility conditions for the twisted union of two Lyubashenko solutions
`lyubashenkoSol f α` and `lyubashenkoSol g β` (`\label{ex_lyu}`). -/
theorem isTwistedUnionCompat_lyubashenkoSol {X Y : Type*} {f α : X → X} {g β : Y → Y}
    (hfa : f ∘ α = α ∘ f) (hgb : g ∘ β = β ∘ g) :
    IsTwistedUnionCompat (lyubashenkoSol f α) (lyubashenkoSol g β) f α g β := by
  refine (isTwistedUnionCompat_iff _ _ _ _ _ _).mpr
    ⟨hfa.symm, hgb, funext fun ⟨a, b⟩ ↦ Prod.ext rfl (congrFun hfa a),
      funext fun ⟨a, b⟩ ↦ Prod.ext rfl (congrFun hgb a),
      funext fun ⟨a, b⟩ ↦ Prod.ext (congrFun hfa b).symm rfl,
      funext fun ⟨a, b⟩ ↦ Prod.ext (congrFun hgb b).symm rfl,
      fun _ ↦ hfa.symm, fun _ ↦ rfl, fun _ ↦ hfa, fun _ ↦ rfl⟩

/-- The twisted union of `lyubashenkoSol f α` and `lyubashenkoSol g β` via `f, α` and `g, β`
is a Yang--Baxter solution (`\label{ex_lyu}`). -/
theorem isYBESolution_twistedUnionSol_lyubashenkoSol {X Y : Type*} {f α : X → X} {g β : Y → Y}
    (hfa : f ∘ α = α ∘ f) (hgb : g ∘ β = β ∘ g) :
    IsYBESolution (twistedUnionSol (lyubashenkoSol f α) (lyubashenkoSol g β) f α g β) :=
  isYBESolution_twistedUnionSol (isYBESolution_lyubashenkoSol hfa)
    (isYBESolution_lyubashenkoSol hgb) (isTwistedUnionCompat_lyubashenkoSol hfa hgb)

/-- For nonempty `X` and `Y`, the twisted union in `\label{ex_lyu}` is itself a Lyubashenko
solution `lyubashenkoSol F G` if and only if `f = α`. -/
theorem exists_eq_lyubashenkoSol_twistedUnionSol_iff {X Y : Type*} [Nonempty X] [Nonempty Y]
    (f α : X → X) (g β : Y → Y) :
    (∃ F G : (X ⊕ Y) → (X ⊕ Y),
      twistedUnionSol (lyubashenkoSol f α) (lyubashenkoSol g β) f α g β = lyubashenkoSol F G) ↔
      f = α := by
  constructor
  · rintro ⟨F, G, h⟩
    funext x
    have h1 := congrArg Prod.fst
      (congrFun h (Sum.inl (Classical.arbitrary X), Sum.inl x))
    have h2 := congrArg Prod.fst
      (congrFun h (Sum.inr (Classical.arbitrary Y), Sum.inl x))
    simp only [twistedUnionSol_inl_inl, twistedUnionSol_inr_inl, Prod.map_apply,
      lyubashenkoSol_apply] at h1 h2
    exact Sum.inl.inj (h1.trans h2.symm)
  · rintro rfl
    refine ⟨Sum.map f g, Sum.map f β, funext fun ⟨a, b⟩ ↦ ?_⟩
    cases a <;> cases b <;> rfl

/-- Explicit non-Lyubashenko twisted union on `Bool ⊕ Bool` with `f = id`, `α = not`, and
`g = β = id` (`\label{ex_lyu}`). -/
theorem exists_not_lyubashenkoSol_twistedUnionSol_bool :
    IsYBESolution (twistedUnionSol (lyubashenkoSol (id : Bool → Bool) not)
        (lyubashenkoSol (id : Bool → Bool) id) id not id id) ∧
      ¬ ∃ F G : (Bool ⊕ Bool) → (Bool ⊕ Bool),
        twistedUnionSol (lyubashenkoSol (id : Bool → Bool) not)
          (lyubashenkoSol (id : Bool → Bool) id) id not id id = lyubashenkoSol F G := by
  refine ⟨isYBESolution_twistedUnionSol_lyubashenkoSol rfl rfl, fun h ↦ ?_⟩
  have hne := (exists_eq_lyubashenkoSol_twistedUnionSol_iff (id : Bool → Bool) not id id).mp h
  exact absurd (congrFun hne true) (by decide)

end LyubashenkoTwistedUnion

/-! ### Bijective Non-Degenerate and Involutive Twisted Unions (`cor:gen-twisted-union`) -/

section CorGenTwistedUnion

/-- Bijectivity of `twistedUnionSol u v f α g β` when `u, v, f, α, g, β` are bijective
(`\label{cor:gen-twisted-union}`). -/
theorem bijective_twistedUnionSol {X Y : Type*} {u : X × X → X × X} {v : Y × Y → Y × Y}
    {f α : X → X} {g β : Y → Y} (hbu : Function.Bijective u) (hbv : Function.Bijective v)
    (hf : Function.Bijective f) (hα : Function.Bijective α)
    (hg : Function.Bijective g) (hβ : Function.Bijective β) :
    Function.Bijective (twistedUnionSol u v f α g β) := by
  classical
  let eu := Equiv.ofBijective u hbu
  let ev := Equiv.ofBijective v hbv
  let ef := Equiv.ofBijective f hf
  let eα := Equiv.ofBijective α hα
  let eg := Equiv.ofBijective g hg
  let eβ := Equiv.ofBijective β hβ
  have hef₁ : ∀ x, ef.symm (f x) = x := ef.symm_apply_apply
  have hef₂ : ∀ x, f (ef.symm x) = x := ef.apply_symm_apply
  have heα₁ : ∀ x, eα.symm (α x) = x := eα.symm_apply_apply
  have heα₂ : ∀ x, α (eα.symm x) = x := eα.apply_symm_apply
  have heg₁ : ∀ y, eg.symm (g y) = y := eg.symm_apply_apply
  have heg₂ : ∀ y, g (eg.symm y) = y := eg.apply_symm_apply
  have heβ₁ : ∀ y, eβ.symm (β y) = y := eβ.symm_apply_apply
  have heβ₂ : ∀ y, β (eβ.symm y) = y := eβ.apply_symm_apply
  let inv : (X ⊕ Y) × (X ⊕ Y) → (X ⊕ Y) × (X ⊕ Y) := fun p ↦ match p.1, p.2 with
    | Sum.inl x₁, Sum.inl x₂ => Prod.map Sum.inl Sum.inl (eu.symm (x₁, x₂))
    | Sum.inr y₁, Sum.inr y₂ => Prod.map Sum.inr Sum.inr (ev.symm (y₁, y₂))
    | Sum.inl x, Sum.inr y => (Sum.inr (eβ.symm y), Sum.inl (eα.symm x))
    | Sum.inr y, Sum.inl x => (Sum.inl (ef.symm x), Sum.inr (eg.symm y))
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun ⟨a, b⟩ ↦ ?_, fun ⟨a, b⟩ ↦ ?_⟩
  · cases a <;> cases b
    · change Prod.map Sum.inl Sum.inl (eu.symm (eu _)) = _
      simp only [Equiv.symm_apply_apply, Prod.map_apply]
    · simp only [twistedUnionSol_inl_inr, inv, hef₁, heg₁]
    · simp only [twistedUnionSol_inr_inl, inv, heα₁, heβ₁]
    · change Prod.map Sum.inr Sum.inr (ev.symm (ev _)) = _
      simp only [Equiv.symm_apply_apply, Prod.map_apply]
  · cases a <;> cases b
    · change Prod.map Sum.inl Sum.inl (eu (eu.symm _)) = _
      simp only [Equiv.apply_symm_apply, Prod.map_apply]
    · simp only [inv, twistedUnionSol_inr_inl, heα₂, heβ₂]
    · simp only [inv, twistedUnionSol_inl_inr, hef₂, heg₂]
    · change Prod.map Sum.inr Sum.inr (ev (ev.symm _)) = _
      simp only [Equiv.apply_symm_apply, Prod.map_apply]

/-- Corollary `\label{cor:gen-twisted-union}`: the twisted union of two non-degenerate solutions via
permutations `f, α ∈ Sym_X` and `g, β ∈ Sym_Y` satisfying `IsTwistedUnionCompat` is a
non-degenerate YBE solution. -/
theorem isNondegenerateYBESolution_twistedUnionSol {X Y : Type*}
    {u : X × X → X × X} {v : Y × Y → Y × Y} (hu : IsNondegenerateYBESolution u)
    (hv : IsNondegenerateYBESolution v) (f α : Equiv.Perm X) (g β : Equiv.Perm Y)
    (hcomp : IsTwistedUnionCompat u v f α g β) :
    IsNondegenerateYBESolution (twistedUnionSol u v f α g β) := by
  refine ⟨isYBESolution_twistedUnionSol hu.1 hv.1 hcomp, fun a ↦ ?_, fun b ↦ ?_⟩
  · cases a with
    | inl x => rw [ybeLeft_twistedUnionSol_inl]; exact (hu.2.1 x).sumMap g.bijective
    | inr y => rw [ybeLeft_twistedUnionSol_inr]; exact α.bijective.sumMap (hv.2.1 y)
  · cases b with
    | inl x => rw [ybeRight_twistedUnionSol_inl]; exact (hu.2.2 x).sumMap β.bijective
    | inr y => rw [ybeRight_twistedUnionSol_inr]; exact f.bijective.sumMap (hv.2.2 y)

/-- Combined bijectivity and non-degeneracy statement for Corollary `\label{cor:gen-twisted-union}`
when `u` and `v` are bijective non-degenerate solutions. -/
theorem bijective_and_isNondegenerateYBESolution_twistedUnionSol {X Y : Type*}
    {u : X × X → X × X} {v : Y × Y → Y × Y} (hu : IsNondegenerateYBESolution u)
    (hbu : Function.Bijective u) (hv : IsNondegenerateYBESolution v) (hbv : Function.Bijective v)
    (f α : Equiv.Perm X) (g β : Equiv.Perm Y) (hcomp : IsTwistedUnionCompat u v f α g β) :
    Function.Bijective (twistedUnionSol u v f α g β) ∧
      IsNondegenerateYBESolution (twistedUnionSol u v f α g β) :=
  ⟨bijective_twistedUnionSol hbu hbv f.bijective α.bijective g.bijective β.bijective,
    isNondegenerateYBESolution_twistedUnionSol hu hv f α g β hcomp⟩

/-- Etingof--Schedler--Soloviev involutive twisted union (Section 5.3 remark): taking `α = f⁻¹`
and `β = g⁻¹` for involutive YBE solutions `u` and `v` gives an involutive YBE solution. -/
theorem isInvolutiveYBESolution_twistedUnionSol_inv {X Y : Type*}
    {u : X × X → X × X} {v : Y × Y → Y × Y} (hu : IsInvolutiveYBESolution u)
    (hv : IsInvolutiveYBESolution v) (f : Equiv.Perm X) (g : Equiv.Perm Y)
    (hcomp : IsTwistedUnionCompat u v f (⇑f⁻¹) g (⇑g⁻¹)) :
    IsInvolutiveYBESolution (twistedUnionSol u v f (⇑f⁻¹) g (⇑g⁻¹)) := by
  refine ⟨isYBESolution_twistedUnionSol hu.1 hv.1 hcomp, fun ⟨a, b⟩ ↦ ?_⟩
  cases a <;> cases b
  · change Prod.map Sum.inl Sum.inl (u (u _)) = _; rw [hu.2]; rfl
  · simp only [twistedUnionSol_inl_inr, twistedUnionSol_inr_inl]
    change (Sum.inl (f.symm (f _)), Sum.inr (g.symm (g _))) = _
    rw [f.symm_apply_apply, g.symm_apply_apply]
  · simp only [twistedUnionSol_inr_inl, twistedUnionSol_inl_inr]
    change (Sum.inr (g (g.symm _)), Sum.inl (f (f.symm _))) = _
    rw [g.apply_symm_apply, f.apply_symm_apply]
  · change Prod.map Sum.inr Sum.inr (v (v _)) = _; rw [hv.2]; rfl

/-- The twisted union of two coordinate swap maps via arbitrary maps `κ : X → X` and `ω : Y → Y`
with `f = α = κ` and `g = β = ω` always satisfies `IsTwistedUnionCompat` (Section 5.3 twist-map
example). -/
theorem isTwistedUnionCompat_swap {X Y : Type*} (κ : X → X) (ω : Y → Y) :
    IsTwistedUnionCompat (Prod.swap : X × X → X × X) (Prod.swap : Y × Y → Y × Y) κ κ ω ω :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The twisted union of `Prod.swap` on `X` and `Y` via `f = α = κ` and `g = β = ω` is always a
YBE solution. -/
theorem isYBESolution_twistedUnionSol_swap {X Y : Type*} (κ : X → X) (ω : Y → Y) :
    IsYBESolution (twistedUnionSol (Prod.swap : X × X → X × X) Prod.swap κ κ ω ω) :=
  isYBESolution_twistedUnionSol isYBESolution_swap isYBESolution_swap
    (isTwistedUnionCompat_swap κ ω)

/-- For permutations `κ ∈ Sym_X` and `ω ∈ Sym_Y`, the twisted union of `Prod.swap` on `X` and `Y`
via `κ` and `ω` is a bijective non-degenerate YBE solution. -/
theorem bijective_and_isNondegenerateYBESolution_twistedUnionSol_swap {X Y : Type*}
    (κ : Equiv.Perm X) (ω : Equiv.Perm Y) :
    Function.Bijective (twistedUnionSol (Prod.swap : X × X → X × X) Prod.swap κ κ ω ω) ∧
      IsNondegenerateYBESolution
        (twistedUnionSol (Prod.swap : X × X → X × X) Prod.swap κ κ ω ω) :=
  bijective_and_isNondegenerateYBESolution_twistedUnionSol isNondegenerateYBESolution_swap
    Prod.swap_bijective isNondegenerateYBESolution_swap Prod.swap_bijective κ κ ω ω
    (isTwistedUnionCompat_swap κ ω)

/-- For nonempty `X` and `Y`, the twisted union of `Prod.swap` via `κ` and `ω` is involutive if
and only if both `κ` and `ω` are involutive (Section 5.3 non-involutive twist example). -/
theorem isInvolutiveYBESolution_twistedUnionSol_swap_iff {X Y : Type*} [Nonempty X] [Nonempty Y]
    (κ : X → X) (ω : Y → Y) :
    IsInvolutiveYBESolution (twistedUnionSol (Prod.swap : X × X → X × X) Prod.swap κ κ ω ω) ↔
      Function.Involutive κ ∧ Function.Involutive ω := by
  refine ⟨fun ⟨_, hinv⟩ ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun ⟨hκ, hω⟩ ↦
      ⟨isYBESolution_twistedUnionSol_swap κ ω, fun ⟨a, b⟩ ↦ ?_⟩⟩
  · have h := congrArg Prod.fst (hinv (Sum.inl x, Sum.inr (Classical.arbitrary Y)))
    simpa only [twistedUnionSol_inl_inr, twistedUnionSol_inr_inl] using Sum.inl.inj h
  · have h := congrArg Prod.snd (hinv (Sum.inl (Classical.arbitrary X), Sum.inr y))
    simpa only [twistedUnionSol_inl_inr, twistedUnionSol_inr_inl] using Sum.inr.inj h
  · cases a <;> cases b <;>
      simp only [twistedUnionSol_inl_inl, twistedUnionSol_inl_inr, twistedUnionSol_inr_inl,
        twistedUnionSol_inr_inr, Prod.map_apply, Prod.swap_prod_mk]
    · rw [hκ _, hω _]
    · rw [hκ _, hω _]

/-- Concrete witness on `Fin 3 ⊕ Fin 3` (`κ = ![1, 2, 0]`, `ω = id`) of a bijective non-degenerate
twisted union of involutive solutions that is not involutive (Section 5.3 twist example). -/
theorem exNonInvolutiveTwist_witness :
    let κ : Fin 3 → Fin 3 := ![1, 2, 0]
    let ω : Fin 3 → Fin 3 := id
    let r := twistedUnionSol (Prod.swap : Fin 3 × Fin 3 → Fin 3 × Fin 3) Prod.swap κ κ ω ω
    Function.Bijective r ∧ IsNondegenerateYBESolution r ∧ ¬ IsInvolutiveYBESolution r := by
  let pκ : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  have hbij := bijective_and_isNondegenerateYBESolution_twistedUnionSol_swap pκ
    (1 : Equiv.Perm (Fin 3))
  refine ⟨hbij.1, hbij.2, fun hinv ↦ ?_⟩
  have ⟨hκ, _⟩ := (isInvolutiveYBESolution_twistedUnionSol_swap_iff ![1, 2, 0] id).mp hinv
  exact absurd (hκ 0) (by decide)

end CorGenTwistedUnion

/-! ### Left-Rack and Right-Rack Twisted Union (`ex_twi`) -/

section RackTwistedUnion

private lemma mem_centralizer_lmlt_end_of_aut {R : Type*} [Rack R] {κ : R ≃◃ R}
    (hκ : κ ∈ Set.centralizer (Rack.innerAutSubgroup R : Set (R ≃◃ R))) :
    κ.toShelfHom ∈
      Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom) := by
  rw [mem_centralizer_lmlt_end_iff]
  have hc := (mem_centralizer_lmlt_aut_iff κ).mp hκ
  intro x; ext a; exact DFunLike.congr_fun (hc x) a

/-- Compatibility conditions for the twisted union of a left-rack solution `leftShelfSol R` and a
right-rack solution `rightShelfSol S` via `κ ∈ C_{End(R, ▷)}(LMlt(R))` and a reflection
`rightMul y` for `rightShelfSol S` (`\label{ex_twi}`). -/
theorem isTwistedUnionCompat_leftShelfSol_rightShelfSol {R S : Type*} [Rack R] [RightRack S]
    (κ : R →◃ R)
    (hκ : κ ∈ Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom))
    (y : S) (hy : IsReflection (rightShelfSol S) (rightMul y)) :
    IsTwistedUnionCompat (leftShelfSol R) (rightShelfSol S) κ κ (rightMul y) (rightMul y) := by
  have hcent := (mem_centralizer_lmlt_end_iff κ).mp hκ
  have hcomm := (isReflection_rightShelfSol_rightMul_iff_comm y).mp hy
  have hself := (isReflection_rightShelfSol_rightMul_iff_self y).mp hy
  have hκu : Prod.map (κ : R → R) κ ∘ leftShelfSol R =
      leftShelfSol R ∘ Prod.map (κ : R → R) κ := funext fun ⟨a, b⟩ ↦
    Prod.ext rfl κ.map_act
  have hωv : Prod.map (rightMul y : S → S) (rightMul y) ∘ rightShelfSol S =
      rightShelfSol S ∘ Prod.map (rightMul y : S → S) (rightMul y) := funext fun ⟨a, b⟩ ↦
    Prod.ext RightShelf.self_distribR rfl
  refine (isTwistedUnionCompat_iff _ _ _ _ _ _).mpr
    ⟨rfl, rfl, hκu, hωv, hκu, hωv, fun _ ↦ rfl, fun _ ↦ rfl, fun x ↦ funext fun a ↦ ?_,
      fun z ↦ funext fun a ↦ ?_⟩
  · simp only [Function.comp_apply, ybeRight_leftShelfSol]
    have h1 : κ (κ x ◃ a) = κ x ◃ κ a := DFunLike.congr_fun (hcent (κ x)) a
    have h2 : κ (x ◃ a) = x ◃ κ a := DFunLike.congr_fun (hcent x) a
    rw [h1, ← κ.map_act, h2]
  · simp only [Function.comp_apply, ybeLeft_rightShelfSol, rightMul_apply]
    rw [hcomm (z ◁ y) a, hself z a]

/-- The twisted union of `leftShelfSol R` and `rightShelfSol S` via `κ ∈ C_{End(R, ▷)}(LMlt(R))`
and a reflection `rightMul y` is a Yang--Baxter solution (`\label{ex_twi}`). -/
theorem isYBESolution_twistedUnionSol_leftShelfSol_rightShelfSol {R S : Type*} [Rack R]
    [RightRack S] (κ : R →◃ R)
    (hκ : κ ∈ Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom))
    (y : S) (hy : IsReflection (rightShelfSol S) (rightMul y)) :
    IsYBESolution
      (twistedUnionSol (leftShelfSol R) (rightShelfSol S) κ κ (rightMul y) (rightMul y)) :=
  isYBESolution_twistedUnionSol (isLeftNondegenerateYBESolution_leftShelfSol R).1
    (isRightNondegenerateYBESolution_rightShelfSol S).1
    (isTwistedUnionCompat_leftShelfSol_rightShelfSol κ hκ y hy)

/-- Repaired bijective non-degenerate version of `\label{ex_twi}`: when `κ` is a shelf
automorphism in $C_{\Aut(R, \triangleright)}(\LMlt(R))$ and `rightMul y` is a reflection for
`rightShelfSol S`, the twisted union using `κ` and `RightRack.innerAutR y` is a bijective
non-degenerate Yang--Baxter solution. -/
theorem bijective_and_isNondegenerateYBESolution_twistedUnionSol_leftShelfSol_rightShelfSol
    {R S : Type*} [Rack R] [RightRack S] (κ : R ≃◃ R)
    (hκ : κ ∈ Set.centralizer (Rack.innerAutSubgroup R : Set (R ≃◃ R)))
    (y : S) (hy : IsReflection (rightShelfSol S) (rightMul y)) :
    Function.Bijective
        (twistedUnionSol (leftShelfSol R) (rightShelfSol S) κ κ
          (RightRack.innerAutR y) (RightRack.innerAutR y)) ∧
      IsNondegenerateYBESolution
        (twistedUnionSol (leftShelfSol R) (rightShelfSol S) κ κ
          (RightRack.innerAutR y) (RightRack.innerAutR y)) :=
  bijective_and_isNondegenerateYBESolution_twistedUnionSol
    (isNondegenerateYBESolution_leftShelfSol R) (bijective_leftShelfSol R)
    (isNondegenerateYBESolution_rightShelfSol S) (bijective_rightShelfSol S)
    κ.toEquiv κ.toEquiv (RightRack.innerAutR y).toEquiv (RightRack.innerAutR y).toEquiv
    (isTwistedUnionCompat_leftShelfSol_rightShelfSol κ.toShelfHom
      (mem_centralizer_lmlt_end_of_aut hκ) y hy)

/-- Bijectivity of the repaired `\label{ex_twi}` twisted union. -/
theorem bijective_twistedUnionSol_leftShelfSol_rightShelfSol {R S : Type*} [Rack R] [RightRack S]
    (κ : R ≃◃ R) (hκ : κ ∈ Set.centralizer (Rack.innerAutSubgroup R : Set (R ≃◃ R)))
    (y : S) (hy : IsReflection (rightShelfSol S) (rightMul y)) :
    Function.Bijective
      (twistedUnionSol (leftShelfSol R) (rightShelfSol S) κ κ
        (RightRack.innerAutR y) (RightRack.innerAutR y)) :=
  (bijective_and_isNondegenerateYBESolution_twistedUnionSol_leftShelfSol_rightShelfSol
    κ hκ y hy).1

/-- Non-degeneracy of the repaired `\label{ex_twi}` twisted union. -/
theorem isNondegenerateYBESolution_twistedUnionSol_leftShelfSol_rightShelfSol
    {R S : Type*} [Rack R] [RightRack S] (κ : R ≃◃ R)
    (hκ : κ ∈ Set.centralizer (Rack.innerAutSubgroup R : Set (R ≃◃ R)))
    (y : S) (hy : IsReflection (rightShelfSol S) (rightMul y)) :
    IsNondegenerateYBESolution
      (twistedUnionSol (leftShelfSol R) (rightShelfSol S) κ κ
        (RightRack.innerAutR y) (RightRack.innerAutR y)) :=
  (bijective_and_isNondegenerateYBESolution_twistedUnionSol_leftShelfSol_rightShelfSol
    κ hκ y hy).2

end RackTwistedUnion

/-! ### Reflections of Twisted Unions (`teo_twi`) and Closing Examples -/

section TwistedUnionReflections

private lemma prodMap_id_sumMap_inl {X Y : Type*} (κ : X → X) (κ' : Y → Y) (p : X × X) :
    Prod.map id (Sum.map κ κ') (Prod.map (Sum.inl : X → X ⊕ Y) Sum.inl p) =
      Prod.map Sum.inl Sum.inl (Prod.map id κ p) := rfl

private lemma prodMap_id_sumMap_inr {X Y : Type*} (κ : X → X) (κ' : Y → Y) (p : Y × Y) :
    Prod.map id (Sum.map κ κ') (Prod.map (Sum.inr : Y → X ⊕ Y) Sum.inr p) =
      Prod.map Sum.inr Sum.inr (Prod.map id κ' p) := rfl

private lemma twistedUnionSol_prodMap_inl {X Y : Type*} (u : X × X → X × X)
    (v : Y × Y → Y × Y) (f α : X → X) (g β : Y → Y) (p : X × X) :
    twistedUnionSol u v f α g β (Prod.map Sum.inl Sum.inl p) =
      Prod.map Sum.inl Sum.inl (u p) := rfl

private lemma twistedUnionSol_prodMap_inr {X Y : Type*} (u : X × X → X × X)
    (v : Y × Y → Y × Y) (f α : X → X) (g β : Y → Y) (p : Y × Y) :
    twistedUnionSol u v f α g β (Prod.map Sum.inr Sum.inr p) =
      Prod.map Sum.inr Sum.inr (v p) := rfl

/-- Pointwise characterization of when `Sum.map κ κ'` is a reflection for
`twistedUnionSol u v f α g β`, without nonemptiness or commutation hypotheses. -/
theorem isReflection_twistedUnionSol_iff_pointwise {X Y : Type*}
    {u : X × X → X × X} {v : Y × Y → Y × Y} (f α : X → X) (g β : Y → Y)
    (κ : X → X) (κ' : Y → Y) :
    IsReflection (twistedUnionSol u v f α g β) (Sum.map κ κ') ↔
      IsReflection u κ ∧ IsReflection v κ' ∧
        (∀ _ : Y, ∀ x : X, κ (f (α x)) = f (α (κ x))) ∧
        (∀ _ : X, ∀ y : Y, κ' (β (g y)) = β (g (κ' y))) := by
  rw [isReflection_iff_forall, isReflection_iff_forall, isReflection_iff_forall]
  constructor
  · intro h
    refine ⟨fun x₁ x₂ ↦ ?_, fun y₁ y₂ ↦ ?_, fun y x ↦ ?_, fun x y ↦ ?_⟩
    · have h1 := h (Sum.inl x₁) (Sum.inl x₂)
      simp only [Sum.map_inl, twistedUnionSol_inl_inl, prodMap_id_sumMap_inl,
        twistedUnionSol_prodMap_inl] at h1
      exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h1)) (Sum.inl.inj (congrArg Prod.snd h1))
    · have h2 := h (Sum.inr y₁) (Sum.inr y₂)
      simp only [Sum.map_inr, twistedUnionSol_inr_inr, prodMap_id_sumMap_inr,
        twistedUnionSol_prodMap_inr] at h2
      exact Prod.ext (Sum.inr.inj (congrArg Prod.fst h2)) (Sum.inr.inj (congrArg Prod.snd h2))
    · have h3 := congrArg Prod.snd (h (Sum.inr y) (Sum.inl x))
      simp only [Prod.map_apply, id_eq, Sum.map_inl, twistedUnionSol_inr_inl,
        Sum.map_inr, twistedUnionSol_inl_inr] at h3
      exact (Sum.inl.inj h3).symm
    · have h4 := congrArg Prod.snd (h (Sum.inl x) (Sum.inr y))
      simp only [Prod.map_apply, id_eq, Sum.map_inr, twistedUnionSol_inl_inr,
        Sum.map_inl, twistedUnionSol_inr_inl] at h4
      exact (Sum.inr.inj h4).symm
  · rintro ⟨hu, hv, hfα, hgβ⟩ a b
    cases a with
    | inl x₁ =>
      cases b with
      | inl x₂ =>
        simp only [Sum.map_inl, twistedUnionSol_inl_inl, prodMap_id_sumMap_inl,
          twistedUnionSol_prodMap_inl, hu x₁ x₂]
      | inr y =>
        simp only [Prod.map_apply, id_eq, Sum.map_inr, twistedUnionSol_inl_inr,
          Sum.map_inl, twistedUnionSol_inr_inl, hgβ x₁ y]
    | inr y₁ =>
      cases b with
      | inl x =>
        simp only [Prod.map_apply, id_eq, Sum.map_inl, twistedUnionSol_inr_inl,
          Sum.map_inr, twistedUnionSol_inl_inr, hfα y₁ x]
      | inr y₂ =>
        simp only [Sum.map_inr, twistedUnionSol_inr_inr, prodMap_id_sumMap_inr,
          twistedUnionSol_prodMap_inr, hv y₁ y₂]

/-- Backward direction of Theorem `\label{teo_twi}` (unconditional on nonemptiness): under
`g ∘ β = β ∘ g`, `Sum.map κ κ'` is a reflection for `twistedUnionSol u v f α g β` whenever `κ`
is a reflection for `u`, `κ'` is a reflection for `v`, `κ ∘ (f ∘ α) = (f ∘ α) ∘ κ`, and
`κ' ∘ (g ∘ β) = (g ∘ β) ∘ κ'`. -/
theorem isReflection_twistedUnionSol {X Y : Type*}
    {u : X × X → X × X} {v : Y × Y → Y × Y} {f α : X → X} {g β : Y → Y}
    (hgb : g ∘ β = β ∘ g) {κ : X → X} {κ' : Y → Y}
    (hκ : IsReflection u κ) (hκ' : IsReflection v κ')
    (hfα : κ ∘ (f ∘ α) = (f ∘ α) ∘ κ) (hgβ : κ' ∘ (g ∘ β) = (g ∘ β) ∘ κ') :
    IsReflection (twistedUnionSol u v f α g β) (Sum.map κ κ') := by
  have hgb' : ∀ z, g (β z) = β (g z) := congrFun hgb
  have hgβ' : ∀ z, κ' (g (β z)) = g (β (κ' z)) := congrFun hgβ
  refine (isReflection_twistedUnionSol_iff_pointwise f α g β κ κ').mpr
    ⟨hκ, hκ', fun _ x ↦ congrFun hfα x, fun _ y ↦ ?_⟩
  rw [← hgb', hgβ', hgb']

/-- Theorem `\label{teo_twi}`: for nonempty `X` and `Y` with `g ∘ β = β ∘ g`, `Sum.map κ κ'` is a
reflection for `twistedUnionSol u v f α g β` if and only if `κ` is a reflection for `u`, `κ'` is a
reflection for `v`, `κ ∘ (f ∘ α) = (f ∘ α) ∘ κ`, and `κ' ∘ (g ∘ β) = (g ∘ β) ∘ κ'`. -/
theorem isReflection_twistedUnionSol_iff {X Y : Type*} [Nonempty X] [Nonempty Y]
    {u : X × X → X × X} {v : Y × Y → Y × Y} {f α : X → X} {g β : Y → Y}
    (hgb : g ∘ β = β ∘ g) (κ : X → X) (κ' : Y → Y) :
    IsReflection (twistedUnionSol u v f α g β) (Sum.map κ κ') ↔
      IsReflection u κ ∧ IsReflection v κ' ∧
        κ ∘ (f ∘ α) = (f ∘ α) ∘ κ ∧ κ' ∘ (g ∘ β) = (g ∘ β) ∘ κ' := by
  rw [isReflection_twistedUnionSol_iff_pointwise]
  have hgb' : ∀ z, g (β z) = β (g z) := congrFun hgb
  refine ⟨fun ⟨hκ, hκ', hfα, hgβ⟩ ↦ ⟨hκ, hκ', funext (hfα (Classical.arbitrary Y)),
      funext fun y ↦ ?_⟩,
    fun ⟨hκ, hκ', hfα, hgβ⟩ ↦ ⟨hκ, hκ', fun _ x ↦ congrFun hfα x, fun _ y ↦ ?_⟩⟩
  · change κ' (g (β y)) = g (β (κ' y))
    rw [hgb' (κ' y), hgb' y]
    exact hgβ (Classical.arbitrary X) y
  · have hgβ' : κ' (g (β y)) = g (β (κ' y)) := congrFun hgβ y
    rw [← hgb' (κ' y), ← hgb' y]
    exact hgβ'

/-- Theorem `\label{teo_twi}` stated directly for any twisted union solution
`hr : IsYBESolution (twistedUnionSol u v f α g β)` on nonempty `X` and `Y`. -/
theorem isReflection_twistedUnionSol_iff_of_isYBESolution {X Y : Type*} [Nonempty X] [Nonempty Y]
    {u : X × X → X × X} {v : Y × Y → Y × Y} {f α : X → X} {g β : Y → Y}
    (hr : IsYBESolution (twistedUnionSol u v f α g β)) (κ : X → X) (κ' : Y → Y) :
    IsReflection (twistedUnionSol u v f α g β) (Sum.map κ κ') ↔
      IsReflection u κ ∧ IsReflection v κ' ∧
        κ ∘ (f ∘ α) = (f ∘ α) ∘ κ ∧ κ' ∘ (g ∘ β) = (g ∘ β) ∘ κ' := by
  have hgb : g ∘ β = β ∘ g := funext fun y ↦ by
    have h := ybe_y2 hr (Sum.inl (Classical.arbitrary X)) (Sum.inr y)
      (Sum.inl (Classical.arbitrary X))
    simpa only [Function.comp_apply, ybeLeft_twistedUnionSol_inl_inr,
      ybeRight_twistedUnionSol_inl_inr, ybeRight_twistedUnionSol_inr_inl,
      ybeLeft_twistedUnionSol_inr_inl] using Sum.inr.inj h
  exact isReflection_twistedUnionSol_iff hgb κ κ'

private lemma ybeLeft_involutive_solAut {A : Type*} {w : A × A → A × A} (e : SolEquiv w w)
    (he : Function.Involutive e) (a : A) : (e : A → A) ∘ ybeLeft w (e a) = ybeLeft w a ∘ e :=
  funext fun z ↦ by
    have hp : ybeLeft w (e a) (e (e z)) = e (ybeLeft w a (e z)) := by
      simpa only [ybeLeft_apply] using congrArg Prod.fst (e.map_pair a (e z))
    rw [he z] at hp
    change e (ybeLeft w (e a) z) = ybeLeft w a (e z)
    rw [hp, he]

private lemma ybeRight_involutive_solAut {A : Type*} {w : A × A → A × A} (e : SolEquiv w w)
    (he : Function.Involutive e) (a : A) : (e : A → A) ∘ ybeRight w (e a) = ybeRight w a ∘ e :=
  funext fun z ↦ by
    have hp : ybeRight w (e a) (e (e z)) = e (ybeRight w a (e z)) := by
      simpa only [ybeRight_apply] using congrArg Prod.snd (e.map_pair (e z) a)
    rw [he z] at hp
    change e (ybeRight w (e a) z) = ybeRight w a (e z)
    rw [hp, he]

/-- Compatibility for the twisted union via involutive self-equivalences `eX : SolEquiv u u` and
`eY : SolEquiv v v` (Section 5.3, first closing example). -/
theorem isTwistedUnionCompat_of_involutive_solEquiv {X Y : Type*}
    {u : X × X → X × X} {v : Y × Y → Y × Y} (eX : SolEquiv u u) (eY : SolEquiv v v)
    (heX : Function.Involutive eX) (heY : Function.Involutive eY) :
    IsTwistedUnionCompat u v eX eX eY eY := by
  have hXu : Prod.map (eX : X → X) eX ∘ u = u ∘ Prod.map (eX : X → X) eX :=
    funext fun p ↦ (eX.map_prod p).symm
  have hYv : Prod.map (eY : Y → Y) eY ∘ v = v ∘ Prod.map (eY : Y → Y) eY :=
    funext fun p ↦ (eY.map_prod p).symm
  exact (isTwistedUnionCompat_iff _ _ _ _ _ _).mpr
    ⟨rfl, rfl, hXu, hYv, hXu, hYv, ybeLeft_involutive_solAut eX heX,
      ybeRight_involutive_solAut eY heY, ybeRight_involutive_solAut eX heX,
      ybeLeft_involutive_solAut eY heY⟩

/-- Repaired first closing example of Section 5.3: given `φ : SolEquiv u v`, self-equivalences
`eX : SolEquiv u u` and `eY : SolEquiv v v`, and `κ` a reflection for `u` such that `κ` commutes
with `eX ∘ eX` and `φ ∘ κ ∘ φ⁻¹` commutes with `eY ∘ eY`, `Sum.map κ (fun y ↦ φ (κ (φ.symm y)))`
is a reflection for `twistedUnionSol u v eX eX eY eY`. -/
theorem isReflection_twistedUnionSol_of_solEquiv {X Y : Type*}
    {u : X × X → X × X} {v : Y × Y → Y × Y} (φ : SolEquiv u v)
    (eX : SolEquiv u u) (eY : SolEquiv v v) {κ : X → X} (hκ : IsReflection u κ)
    (hcommX : κ ∘ ((eX : X → X) ∘ eX) = ((eX : X → X) ∘ eX) ∘ κ)
    (hcommY : (fun y ↦ φ (κ (SolEquiv.symm φ y))) ∘ ((eY : Y → Y) ∘ eY) =
      ((eY : Y → Y) ∘ eY) ∘ (fun y ↦ φ (κ (SolEquiv.symm φ y)))) :
    IsReflection (twistedUnionSol u v eX eX eY eY)
      (Sum.map κ (fun y ↦ φ (κ (SolEquiv.symm φ y)))) :=
  isReflection_twistedUnionSol rfl hκ (hκ.conj_solEquiv φ) hcommX hcommY

/-- Involutive self-equivalence specialization of the first closing example of Section 5.3: when
`eX` and `eY` are involutive, `twistedUnionSol u v eX eX eY eY` is compatible, a YBE solution,
and admits `Sum.map κ (fun y ↦ φ (κ (φ.symm y)))` as a reflection without extra commutation
hypotheses. -/
theorem isYBESolution_and_isReflection_twistedUnionSol_of_involutive_solEquiv {X Y : Type*}
    {u : X × X → X × X} {v : Y × Y → Y × Y} (hu : IsYBESolution u) (hv : IsYBESolution v)
    (φ : SolEquiv u v) (eX : SolEquiv u u) (eY : SolEquiv v v)
    (heX : Function.Involutive eX) (heY : Function.Involutive eY)
    {κ : X → X} (hκ : IsReflection u κ) :
    IsTwistedUnionCompat u v eX eX eY eY ∧
      IsYBESolution (twistedUnionSol u v eX eX eY eY) ∧
      IsReflection (twistedUnionSol u v eX eX eY eY)
        (Sum.map κ (fun y ↦ φ (κ (SolEquiv.symm φ y)))) := by
  have hcomp := isTwistedUnionCompat_of_involutive_solEquiv eX eY heX heY
  have heX2 : (eX : X → X) ∘ eX = id := funext heX
  have heY2 : (eY : Y → Y) ∘ eY = id := funext heY
  refine ⟨hcomp, isYBESolution_twistedUnionSol hu hv hcomp,
    isReflection_twistedUnionSol_of_solEquiv φ eX eY hκ ?_ ?_⟩ <;>
    simp only [heX2, heY2, Function.comp_id, Function.id_comp]

/-- Second closing example of Section 5.3: in `ex_lyu`, if `κ` commutes with `f ∘ α` and `κ'`
commutes with `g ∘ β`, then `κ` and `κ'` are reflections for the summands and `Sum.map κ κ'` is
a reflection for the twisted union. -/
theorem isReflection_twistedUnionSol_lyubashenkoSol {X Y : Type*} {f α : X → X} {g β : Y → Y}
    (hfa : f ∘ α = α ∘ f) (hgb : g ∘ β = β ∘ g) {κ : X → X} {κ' : Y → Y}
    (hκ : κ ∘ (f ∘ α) = (f ∘ α) ∘ κ) (hκ' : κ' ∘ (g ∘ β) = (g ∘ β) ∘ κ') :
    IsReflection (lyubashenkoSol f α) κ ∧
      IsReflection (lyubashenkoSol g β) κ' ∧
      IsReflection (twistedUnionSol (lyubashenkoSol f α) (lyubashenkoSol g β) f α g β)
        (Sum.map κ κ') := by
  have hrX : IsReflection (lyubashenkoSol f α) κ :=
    (isReflection_lyubashenkoSol_iff hfa κ).mpr hκ
  have hrY : IsReflection (lyubashenkoSol g β) κ' :=
    (isReflection_lyubashenkoSol_iff hgb κ').mpr hκ'
  exact ⟨hrX, hrY, isReflection_twistedUnionSol hgb hrX hrY hκ hκ'⟩

/-- Third closing example of Section 5.3: in `ex_twi`, `Sum.map κ (rightMul y)` is a reflection
for `twistedUnionSol (leftShelfSol R) (rightShelfSol S) κ κ (rightMul y) (rightMul y)` whenever
`rightMul y` is a reflection for `rightShelfSol S`. -/
theorem isReflection_twistedUnionSol_leftShelfSol_rightShelfSol {R S : Type*} [Rack R]
    [RightRack S] (κ : R →◃ R)
    (hκ : κ ∈ Set.centralizer (Set.range fun g : Rack.innerAutSubgroup R ↦ g.1.toShelfHom))
    (y : S) (hy : IsReflection (rightShelfSol S) (rightMul y)) :
    IsReflection
      (twistedUnionSol (leftShelfSol R) (rightShelfSol S) κ κ (rightMul y) (rightMul y))
      (Sum.map κ (rightMul y)) :=
  isReflection_twistedUnionSol rfl (mem_reflectionSet_leftShelfSol_of_mem_centralizer_lmlt hκ) hy
    rfl rfl

/-- Center specialization of the third closing example of Section 5.3: when `κ` lies in
`C_{Aut(R, ▷)}(LMlt(R))` and `RightRack.innerAutR y` lies in `Z(RMlt(S, ◁))`, the twisted union
is a bijective non-degenerate YBE solution and `Sum.map κ (RightRack.innerAutR y)` is a
reflection for it. -/
theorem isReflection_twistedUnionSol_leftShelfSol_rightShelfSol_of_center_rmlt {R S : Type*}
    [Rack R] [RightRack S] (κ : R ≃◃ R)
    (hκ : κ ∈ Set.centralizer (Rack.innerAutSubgroup R : Set (R ≃◃ R)))
    (y : S)
    (hy : (⟨RightRack.innerAutR y, RightRack.innerAutR_mem_rmltSubgroup y⟩ :
      RightRack.rmltSubgroup S) ∈ Subgroup.center (RightRack.rmltSubgroup S)) :
    Function.Bijective
        (twistedUnionSol (leftShelfSol R) (rightShelfSol S) κ κ
          (RightRack.innerAutR y) (RightRack.innerAutR y)) ∧
      IsNondegenerateYBESolution
        (twistedUnionSol (leftShelfSol R) (rightShelfSol S) κ κ
          (RightRack.innerAutR y) (RightRack.innerAutR y)) ∧
      IsReflection
        (twistedUnionSol (leftShelfSol R) (rightShelfSol S) κ κ
          (RightRack.innerAutR y) (RightRack.innerAutR y))
        (Sum.map κ (RightRack.innerAutR y)) := by
  have hyrefl : IsReflection (rightShelfSol S) (rightMul y) :=
    (isReflection_rightShelfSol_rightMul_iff_mem_center_rmlt y).mpr hy
  have hbij := bijective_and_isNondegenerateYBESolution_twistedUnionSol_leftShelfSol_rightShelfSol
    κ hκ y hyrefl
  exact ⟨hbij.1, hbij.2, isReflection_twistedUnionSol_leftShelfSol_rightShelfSol κ.toShelfHom
    (mem_centralizer_lmlt_end_of_aut hκ) y hyrefl⟩

/-- Specialization to `RightCyclicRack n` where every `RightRack.innerAutR y` lies in the
center of `RMlt(RightCyclicRack n)`. -/
theorem isReflection_twistedUnionSol_leftShelfSol_rightCyclicRack {R : Type*} [Rack R]
    (κ : R ≃◃ R) (hκ : κ ∈ Set.centralizer (Rack.innerAutSubgroup R : Set (R ≃◃ R)))
    (n : ℕ) (y : RightCyclicRack n) :
    Function.Bijective
        (twistedUnionSol (leftShelfSol R) (rightShelfSol (RightCyclicRack n)) κ κ
          (RightRack.innerAutR y) (RightRack.innerAutR y)) ∧
      IsNondegenerateYBESolution
        (twistedUnionSol (leftShelfSol R) (rightShelfSol (RightCyclicRack n)) κ κ
          (RightRack.innerAutR y) (RightRack.innerAutR y)) ∧
      IsReflection
        (twistedUnionSol (leftShelfSol R) (rightShelfSol (RightCyclicRack n)) κ κ
          (RightRack.innerAutR y) (RightRack.innerAutR y))
        (Sum.map κ (RightRack.innerAutR y)) :=
  isReflection_twistedUnionSol_leftShelfSol_rightShelfSol_of_center_rmlt κ hκ y
    (Subgroup.mem_center_iff.mpr fun h ↦ rmltSubgroup_comm_rightCyclicRack n h _)

end TwistedUnionReflections

end Papers.arxiv_2405_19105
