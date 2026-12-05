module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2401_10143.RoughContext

/-!
# Modal Non-Definability in the $\{\Box, \Diamond\}$-Free Fragment

Semantics of the $\{\Box, \Diamond\}$-free fragment $\mathcal{L}_{\rhd}$ over enriched formal
$\mathcal{L}_{\rhd}$-contexts, truth-preserving reduction from classical Kripke frames via the
translation $\tau({\rhd}\varphi) = \Box\neg\tau(\varphi)$, and modal non-definability of
reflexivity and transitivity of $R_{\rhd}$ in $\mathcal{L}_{\rhd}$.

## Main declarations

- `Papers.arxiv_2401_10143.EnrichedRhdContext`,
  `Papers.arxiv_2401_10143.EnrichedRhdContext.eval`,
  `Papers.arxiv_2401_10143.EnrichedRhdContext.ValidOnFrame`,
  `Papers.arxiv_2401_10143.EnrichedRhdContext.ofKripke`: semantics of $\mathcal{L}_{\rhd}$ and
  Kripke-to-polarity lifting $(W, W, I_{\Delta^c}, H_{R^c})$.
- `Papers.arxiv_2401_10143.RhdFormula.toModalFormula`,
  `Papers.arxiv_2401_10143.EnrichedRhdContext.eval_ofKripke_extent`,
  `Papers.arxiv_2401_10143.EnrichedRhdContext.validOnFrame_ofKripke_iff`: truth-preserving
  translation $\tau : \mathcal{L}_{\rhd} \to \mathcal{L}_{\sim,\Box,\Diamond}$.
- `Papers.arxiv_2401_10143.not_rhdModalDefinable_refl`,
  `Papers.arxiv_2401_10143.not_rhdModalDefinable_refl_single`,
  `Papers.arxiv_2401_10143.not_rhdModalDefinable_trans`,
  `Papers.arxiv_2401_10143.not_rhdModalDefinable_trans_single`,
  `Papers.arxiv_2401_10143.not_enrichedContext_rhdDefinable_refl`,
  `Papers.arxiv_2401_10143.not_enrichedContext_rhdDefinable_refl_single`,
  `Papers.arxiv_2401_10143.not_enrichedContext_rhdDefinable_trans`,
  `Papers.arxiv_2401_10143.not_enrichedContext_rhdDefinable_trans_single`: modal non-definability
  of reflexivity and transitivity of $R_{\rhd}$ in $\mathcal{L}_{\rhd}$.

## Source correspondence

- `main.tex`,
  `arXiv:2401.10143v1`: `EnrichedRhdContext`, `EnrichedRhdContext.eval`,
  `EnrichedRhdContext.ValidOnFrame`, `EnrichedRhdContext.ofKripke`,
  `RhdFormula.toModalFormula`, `EnrichedRhdContext.eval_ofKripke_extent`,
  `EnrichedRhdContext.validOnFrame_ofKripke_iff`, `not_rhdModalDefinable_refl`,
  `not_rhdModalDefinable_refl_single`, `not_rhdModalDefinable_trans`,
  `not_rhdModalDefinable_trans_single`, `not_enrichedContext_rhdDefinable_refl`,
  `not_enrichedContext_rhdDefinable_refl_single`, `not_enrichedContext_rhdDefinable_trans`,
  `not_enrichedContext_rhdDefinable_trans_single`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

section EnrichedRhdContexts

/-- An enriched formal $\mathcal{L}_{\rhd}$-context $\mathbb{F} = (A, X, I, R_{\rhd})$ consisting of
a polarity $(A, X, I)$ and an $I$-compatible object relation $R_{\rhd} \subseteq A \times A$. -/
@[ext]
structure EnrichedRhdContext (A : Type u) (X : Type v) where
  /-- Incidence relation between objects `A` and features `X`. -/
  I : A → X → Prop
  /-- Accessibility relation `RRhd : A → A → Prop` interpreting ${\rhd}$. -/
  RRhd : A → A → Prop
  /-- $I$-compatibility of `RRhd`. -/
  rRhd_compat : IsICompatAA I RRhd

namespace EnrichedRhdContext

variable {A : Type u} {X : Type v} {PropVar : Type w}

/-- Homomorphic interpretation of $\mathcal{L}_{\rhd}$-formulas in the concept lattice
`Concept A X F.I` under a valuation `V : PropVar → Concept A X F.I`. -/
def eval (F : EnrichedRhdContext A X) (V : PropVar → Concept A X F.I) :
    RhdFormula PropVar → Concept A X F.I
  | .bot => ⊥
  | .top => ⊤
  | .var p => V p
  | .and φ ψ => F.eval V φ ⊓ F.eval V ψ
  | .or φ ψ => F.eval V φ ⊔ F.eval V ψ
  | .rhd φ => Concept.ofIsExtent F.I _ (F.rRhd_compat.isExtent_lowerPolar (F.eval V φ).extent)

/-- Structural match expansion of `EnrichedRhdContext.eval`. -/
lemma eval_def (F : EnrichedRhdContext A X) (V : PropVar → Concept A X F.I)
    (φ : RhdFormula PropVar) :
    F.eval V φ = match φ with
      | .bot => ⊥
      | .top => ⊤
      | .var p => V p
      | .and ψ χ => F.eval V ψ ⊓ F.eval V χ
      | .or ψ χ => F.eval V ψ ⊔ F.eval V χ
      | .rhd ψ =>
          Concept.ofIsExtent F.I _ (F.rRhd_compat.isExtent_lowerPolar (F.eval V ψ).extent) := by
  cases φ <;> rfl

@[simp, grind =]
theorem eval_bot (F : EnrichedRhdContext A X) (V : PropVar → Concept A X F.I) :
    F.eval V .bot = ⊥ := rfl

@[simp, grind =]
theorem eval_top (F : EnrichedRhdContext A X) (V : PropVar → Concept A X F.I) :
    F.eval V .top = ⊤ := rfl

@[simp, grind =]
theorem eval_var (F : EnrichedRhdContext A X) (V : PropVar → Concept A X F.I) (p : PropVar) :
    F.eval V (.var p) = V p := rfl

@[simp, grind =]
theorem eval_and (F : EnrichedRhdContext A X) (V : PropVar → Concept A X F.I)
    (φ ψ : RhdFormula PropVar) :
    F.eval V (φ.and ψ) = F.eval V φ ⊓ F.eval V ψ := rfl

@[simp, grind =]
theorem eval_or (F : EnrichedRhdContext A X) (V : PropVar → Concept A X F.I)
    (φ ψ : RhdFormula PropVar) :
    F.eval V (φ.or ψ) = F.eval V φ ⊔ F.eval V ψ := rfl

@[simp, grind =]
theorem eval_rhd (F : EnrichedRhdContext A X) (V : PropVar → Concept A X F.I)
    (φ : RhdFormula PropVar) :
    F.eval V φ.rhd =
      Concept.ofIsExtent F.I _ (F.rRhd_compat.isExtent_lowerPolar (F.eval V φ).extent) := rfl

/-- Model validity `(F, V) ⊨ φ ⊢ ψ` for $\mathcal{L}_{\rhd}$-formulas on an enriched
$\mathcal{L}_{\rhd}$-context `F`. -/
def ValidInModel (F : EnrichedRhdContext A X) (V : PropVar → Concept A X F.I)
    (φ ψ : RhdFormula PropVar) : Prop :=
  F.eval V φ ≤ F.eval V ψ

/-- Definitional expansion of `EnrichedRhdContext.ValidInModel`. -/
lemma validInModel_def (F : EnrichedRhdContext A X) (V : PropVar → Concept A X F.I)
    (φ ψ : RhdFormula PropVar) :
    F.ValidInModel V φ ψ = (F.eval V φ ≤ F.eval V ψ) := rfl

@[simp, grind =]
theorem validInModel_iff {F : EnrichedRhdContext A X} {V : PropVar → Concept A X F.I}
    {φ ψ : RhdFormula PropVar} :
    F.ValidInModel V φ ψ ↔ F.eval V φ ≤ F.eval V ψ := Iff.rfl

/-- Frame validity `F ⊨ φ ⊢ ψ` for $\mathcal{L}_{\rhd}$-formulas on an enriched
$\mathcal{L}_{\rhd}$-context `F`. -/
def ValidOnFrame (F : EnrichedRhdContext A X) (φ ψ : RhdFormula PropVar) : Prop :=
  ∀ V : PropVar → Concept A X F.I, F.eval V φ ≤ F.eval V ψ

/-- Definitional expansion of `EnrichedRhdContext.ValidOnFrame`. -/
lemma validOnFrame_def (F : EnrichedRhdContext A X) (φ ψ : RhdFormula PropVar) :
    F.ValidOnFrame φ ψ = ∀ V : PropVar → Concept A X F.I, F.eval V φ ≤ F.eval V ψ := rfl

@[simp, grind =]
theorem validOnFrame_iff {F : EnrichedRhdContext A X} {φ ψ : RhdFormula PropVar} :
    F.ValidOnFrame φ ψ ↔ ∀ V : PropVar → Concept A X F.I, F.eval V φ ≤ F.eval V ψ := Iff.rfl

/-- Canonical expansion of an enriched $\mathcal{L}_{\rhd}$-context `F` to a full
`EnrichedContext A X` by setting `RBox := F.I` and `RDia := Function.swap F.I`. -/
def toEnrichedContext (F : EnrichedRhdContext A X) : EnrichedContext A X where
  I := F.I
  RBox := F.I
  RDia := Function.swap F.I
  RRhd := F.RRhd
  rBox_compat := isICompatAX_self F.I
  rDia_compat := isICompatXA_swap_self F.I
  rRhd_compat := F.rRhd_compat

/-- Definitional expansion of `EnrichedRhdContext.toEnrichedContext`. -/
lemma toEnrichedContext_def (F : EnrichedRhdContext A X) :
    F.toEnrichedContext =
      { I := F.I
        RBox := F.I
        RDia := Function.swap F.I
        RRhd := F.RRhd
        rBox_compat := isICompatAX_self F.I
        rDia_compat := isICompatXA_swap_self F.I
        rRhd_compat := F.rRhd_compat } := rfl

@[simp, grind =]
theorem toEnrichedContext_I (F : EnrichedRhdContext A X) : F.toEnrichedContext.I = F.I := rfl

@[simp, grind =]
theorem toEnrichedContext_rBox (F : EnrichedRhdContext A X) :
    F.toEnrichedContext.RBox = F.I := rfl

@[simp, grind =]
theorem toEnrichedContext_rDia (F : EnrichedRhdContext A X) :
    F.toEnrichedContext.RDia = Function.swap F.I := rfl

@[simp, grind =]
theorem toEnrichedContext_rRhd (F : EnrichedRhdContext A X) :
    F.toEnrichedContext.RRhd = F.RRhd := rfl

end EnrichedRhdContext

namespace EnrichedContext

variable {A : Type u} {X : Type v} {PropVar : Type w}

/-- Underlying enriched $\mathcal{L}_{\rhd}$-context `(F.I, F.RRhd)` obtained by forgetting
`F.RBox` and `F.RDia`. -/
def toEnrichedRhdContext (F : EnrichedContext A X) : EnrichedRhdContext A X where
  I := F.I
  RRhd := F.RRhd
  rRhd_compat := F.rRhd_compat

/-- Definitional expansion of `EnrichedContext.toEnrichedRhdContext`. -/
lemma toEnrichedRhdContext_def (F : EnrichedContext A X) :
    F.toEnrichedRhdContext =
      { I := F.I, RRhd := F.RRhd, rRhd_compat := F.rRhd_compat } := rfl

@[simp, grind =]
theorem toEnrichedRhdContext_I (F : EnrichedContext A X) :
    F.toEnrichedRhdContext.I = F.I := rfl

@[simp, grind =]
theorem toEnrichedRhdContext_rRhd (F : EnrichedContext A X) :
    F.toEnrichedRhdContext.RRhd = F.RRhd := rfl

/-- Evaluating an $\mathcal{L}_{\rhd}$-formula `φ` in `F.toEnrichedRhdContext` coincides with
evaluating `φ.toFormula` in `F`. -/
@[simp, grind =]
theorem eval_toEnrichedRhdContext (F : EnrichedContext A X) (V : PropVar → Concept A X F.I)
    (φ : RhdFormula PropVar) :
    F.toEnrichedRhdContext.eval V φ = F.eval V φ.toFormula := by
  rcases F with ⟨I, RBox, RDia, RRhd, hBox, hDia, hRhd⟩
  induction φ with
  | bot | top | var _ => rfl
  | and _ _ ih₁ ih₂ => exact congrArg₂ (· ⊓ ·) ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact congrArg₂ (· ⊔ ·) ih₁ ih₂
  | rhd _ ih =>
    exact congrArg
      (fun c ↦ Concept.ofIsExtent I (lowerPolar RRhd c.extent) (hRhd.isExtent_lowerPolar c.extent))
      ih

/-- Frame validity of `φ ⊢ ψ` in `F.toEnrichedRhdContext` is equivalent to frame validity of
`φ.toFormula ⊢ ψ.toFormula` in `F`. -/
theorem validOnFrame_toEnrichedRhdContext_iff (F : EnrichedContext A X)
    (φ ψ : RhdFormula PropVar) :
    F.toEnrichedRhdContext.ValidOnFrame φ ψ ↔ F.ValidOnFrame φ.toFormula ψ.toFormula := by
  rw [EnrichedRhdContext.validOnFrame_iff, EnrichedContext.validOnFrame_iff]
  refine ⟨fun h V ↦ ?_, fun h V ↦ ?_⟩
  · rw [EnrichedContext.validInModel_iff, ← F.eval_toEnrichedRhdContext V φ,
      ← F.eval_toEnrichedRhdContext V ψ]
    exact h V
  · let V' : PropVar → Concept A X F.I := V
    have hV : F.eval V' φ.toFormula ≤ F.eval V' ψ.toFormula :=
      EnrichedContext.validInModel_iff.mp (h V')
    rw [← F.eval_toEnrichedRhdContext V' φ, ← F.eval_toEnrichedRhdContext V' ψ] at hV
    exact hV

end EnrichedContext

/-- Restricting `F.toEnrichedContext` back to $\mathcal{L}_{\rhd}$ recovers `F`. -/
@[simp, grind =]
theorem EnrichedRhdContext.toEnrichedRhdContext_toEnrichedContext {A : Type u} {X : Type v}
    (F : EnrichedRhdContext A X) :
    F.toEnrichedContext.toEnrichedRhdContext = F := rfl

/-- Any rough formal context `G` whose equivalence relation `G.E` is $I$-compatible forms an
enriched $\mathcal{L}_{\rhd}$-context `(G.I, G.E)`. -/
def RoughContext.toEnrichedRhdContext {A : Type u} {X : Type v} (G : RoughContext A X)
    (hE : IsICompatAA G.I G.E) : EnrichedRhdContext A X where
  I := G.I
  RRhd := G.E
  rRhd_compat := hE

/-- Definitional expansion of `RoughContext.toEnrichedRhdContext`. -/
lemma RoughContext.toEnrichedRhdContext_def {A : Type u} {X : Type v} (G : RoughContext A X)
    (hE : IsICompatAA G.I G.E) :
    G.toEnrichedRhdContext hE = { I := G.I, RRhd := G.E, rRhd_compat := hE } := rfl

@[simp, grind =]
theorem RoughContext.toEnrichedRhdContext_I {A : Type u} {X : Type v} (G : RoughContext A X)
    (hE : IsICompatAA G.I G.E) : (G.toEnrichedRhdContext hE).I = G.I := rfl

@[simp, grind =]
theorem RoughContext.toEnrichedRhdContext_rRhd {A : Type u} {X : Type v} (G : RoughContext A X)
    (hE : IsICompatAA G.I G.E) : (G.toEnrichedRhdContext hE).RRhd = G.E := rfl

namespace RhdFormula

variable {PropVar : Type u}

/-- Translation $\tau : \mathcal{L}_{\rhd} \to \mathcal{L}_{\sim,\Box,\Diamond}$ from the
$\{\Box, \Diamond\}$-free non-distributive fragment $\mathcal{L}_{\rhd}$ into classical modal logic,
mapping ${\rhd}\varphi$ to $\Box\neg\tau(\varphi)$. -/
def toModalFormula : RhdFormula PropVar → ModalFormula PropVar
  | .bot => .bot
  | .top => .top
  | .var p => .var p
  | .and φ ψ => .and φ.toModalFormula ψ.toModalFormula
  | .or φ ψ => .or φ.toModalFormula ψ.toModalFormula
  | .rhd φ => .box (.neg φ.toModalFormula)

/-- Structural match expansion of `RhdFormula.toModalFormula`. -/
lemma toModalFormula_def (φ : RhdFormula PropVar) :
    φ.toModalFormula = match φ with
      | .bot => .bot
      | .top => .top
      | .var p => .var p
      | .and ψ χ => .and ψ.toModalFormula χ.toModalFormula
      | .or ψ χ => .or ψ.toModalFormula χ.toModalFormula
      | .rhd ψ => .box (.neg ψ.toModalFormula) := by
  cases φ <;> rfl

@[simp, grind =]
theorem toModalFormula_bot : (RhdFormula.bot : RhdFormula PropVar).toModalFormula = .bot := rfl

@[simp, grind =]
theorem toModalFormula_top : (RhdFormula.top : RhdFormula PropVar).toModalFormula = .top := rfl

@[simp, grind =]
theorem toModalFormula_var (p : PropVar) :
    (RhdFormula.var p).toModalFormula = .var p := rfl

@[simp, grind =]
theorem toModalFormula_and (φ ψ : RhdFormula PropVar) :
    (φ.and ψ).toModalFormula = .and φ.toModalFormula ψ.toModalFormula := rfl

@[simp, grind =]
theorem toModalFormula_or (φ ψ : RhdFormula PropVar) :
    (φ.or ψ).toModalFormula = .or φ.toModalFormula ψ.toModalFormula := rfl

@[simp, grind =]
theorem toModalFormula_rhd (φ : RhdFormula PropVar) :
    φ.rhd.toModalFormula = .box (.neg φ.toModalFormula) := rfl

end RhdFormula

namespace EnrichedRhdContext

/-- Every homogeneous relation on `W` is $I_{\Delta^c}$-compatible with respect to `neRel W`. -/
theorem isICompatAA_neRel {W : Type u} (S : W → W → Prop) : IsICompatAA (neRel W) S :=
  isICompatAA_iff.mpr ⟨fun _ ↦ isExtent_neRel _, fun _ ↦ isExtent_neRel _⟩

/-- Kripke-to-polarity lifting $\mathbb{F}_{\mathbb{X}} = (W, W, I_{\Delta^c}, H_{R^c})$ associating
an enriched $\mathcal{L}_{\rhd}$-context with any classical Kripke frame `R : SetRel W W`. -/
def ofKripke {W : Type u} (R : SetRel W W) : EnrichedRhdContext W W where
  I := neRel W
  RRhd := complRel R
  rRhd_compat := isICompatAA_neRel (complRel R)

/-- Definitional expansion of `EnrichedRhdContext.ofKripke`. -/
lemma ofKripke_def {W : Type u} (R : SetRel W W) :
    ofKripke R =
      { I := neRel W, RRhd := complRel R, rRhd_compat := isICompatAA_neRel (complRel R) } := rfl

@[simp, grind =]
theorem ofKripke_I {W : Type u} (R : SetRel W W) : (ofKripke R).I = neRel W := rfl

@[simp, grind =]
theorem ofKripke_rRhd {W : Type u} (R : SetRel W W) : (ofKripke R).RRhd = complRel R := rfl

/-- Exact truth-set bridge between Kripke frames and lifted $\mathcal{L}_{\rhd}$-contexts:
the extent of `(ofKripke R).eval` under the lifted valuation `(conceptNeRelOrderIso W).symm ∘ V`
coincides with the classical Kripke truth set of `φ.toModalFormula`. -/
theorem eval_ofKripke_extent {W : Type u} {PropVar : Type v} (R : SetRel W W)
    (V : PropVar → Set W) (φ : RhdFormula PropVar) :
    ((ofKripke R).eval (fun p ↦ (conceptNeRelOrderIso W).symm (V p)) φ).extent =
      φ.toModalFormula.truthSet R V := by
  induction φ with
  | bot =>
    change lowerPolar (neRel W) Set.univ = ∅
    rw [lowerPolar_neRel, Set.compl_univ]
  | top | var _ => rfl
  | and _ _ ih₁ ih₂ => exact congrArg₂ (· ∩ ·) ih₁ ih₂
  | or φ ψ ih₁ ih₂ =>
    let V' : PropVar → Concept W W (neRel W) := fun p ↦ (conceptNeRelOrderIso W).symm (V p)
    have hsup : ((ofKripke R).eval V' φ ⊔ (ofKripke R).eval V' ψ).extent =
        ((ofKripke R).eval V' φ).extent ∪ ((ofKripke R).eval V' ψ).extent :=
      (conceptNeRelOrderIso W).map_sup ((ofKripke R).eval V' φ) ((ofKripke R).eval V' ψ)
    rw [ih₁, ih₂] at hsup
    exact hsup
  | rhd φ ih =>
    change lowerPolar (complRel R)
        ((ofKripke R).eval (fun p ↦ (conceptNeRelOrderIso W).symm (V p)) φ).extent =
      {w | ∀ v, (w, v) ∈ R → v ∉ φ.toModalFormula.truthSet R V}
    rw [ih, lowerPolar_complRel_eq]

/-- Frame-validity equivalence between `EnrichedRhdContext.ofKripke R` and the classical Kripke
frame `R` along `RhdFormula.toModalFormula`. -/
theorem validOnFrame_ofKripke_iff {W : Type u} {PropVar : Type v} (R : SetRel W W)
    (φ ψ : RhdFormula PropVar) :
    (ofKripke R).ValidOnFrame φ ψ ↔ (φ.toModalFormula.imp ψ.toModalFormula).ValidOnFrame R := by
  rw [validOnFrame_iff, ModalFormula.validOnFrame_iff]
  constructor
  · intro h V w
    rw [ModalFormula.satisfies_imp, ModalFormula.satisfies_iff, ModalFormula.satisfies_iff,
      ← eval_ofKripke_extent R V φ, ← eval_ofKripke_extent R V ψ]
    exact fun hw ↦ h (fun p ↦ (conceptNeRelOrderIso W).symm (V p)) hw
  · intro h V'
    let V : PropVar → Set W := fun p ↦ conceptNeRelOrderIso W (V' p)
    have hV' : (fun p ↦ (conceptNeRelOrderIso W).symm (V p)) = V' := by
      funext p
      exact (conceptNeRelOrderIso W).symm_apply_apply (V' p)
    change ((ofKripke R).eval V' φ).extent ⊆ ((ofKripke R).eval V' ψ).extent
    rw [← hV', eval_ofKripke_extent R V φ, eval_ofKripke_extent R V ψ]
    intro w hw
    exact ModalFormula.satisfies_imp.mp (h V w) hw

end EnrichedRhdContext

end EnrichedRhdContexts

section RhdUndefinability

/-- No set `S` of $\mathcal{L}_{\rhd}$-sequents defines the class of enriched formal
$\mathcal{L}_{\rhd}$-contexts whose relation `RRhd` is reflexive. -/
theorem not_rhdModalDefinable_refl {PropVar : Type u} :
    ¬ ∃ S : Set (RhdFormula PropVar × RhdFormula PropVar),
      ∀ (A X : Type) (F : EnrichedRhdContext A X),
        (∀ s ∈ S, F.ValidOnFrame s.1 s.2) ↔ ∀ a, F.RRhd a a := by
  rintro ⟨S, hS⟩
  let Smod : Set (ModalFormula PropVar) :=
    (fun s : RhdFormula PropVar × RhdFormula PropVar ↦
      s.1.toModalFormula.imp s.2.toModalFormula) '' S
  refine not_modalDefinable_irrefl Smod fun W R ↦ ?_
  rw [Set.forall_mem_image]
  simp only [← EnrichedRhdContext.validOnFrame_ofKripke_iff R]
  rw [hS W W (EnrichedRhdContext.ofKripke R), EnrichedRhdContext.ofKripke_rRhd,
    refl_complRel_iff R]

/-- No single $\mathcal{L}_{\rhd}$-axiom `φ ⊢ ψ` defines the class of enriched formal
$\mathcal{L}_{\rhd}$-contexts whose relation `RRhd` is reflexive. -/
theorem not_rhdModalDefinable_refl_single {PropVar : Type u} :
    ¬ ∃ φ ψ : RhdFormula PropVar,
      ∀ (A X : Type) (F : EnrichedRhdContext A X),
        F.ValidOnFrame φ ψ ↔ ∀ a, F.RRhd a a := by
  rintro ⟨φ, ψ, h⟩
  refine not_rhdModalDefinable_refl ⟨{(φ, ψ)}, fun A X F ↦ ?_⟩
  rw [Set.forall_mem_singleton]
  exact h A X F

/-- No set `S` of $\mathcal{L}_{\rhd}$-sequents defines the class of enriched formal
$\mathcal{L}_{\rhd}$-contexts whose relation `RRhd` is transitive. -/
theorem not_rhdModalDefinable_trans {PropVar : Type u} :
    ¬ ∃ S : Set (RhdFormula PropVar × RhdFormula PropVar),
      ∀ (A X : Type) (F : EnrichedRhdContext A X),
        (∀ s ∈ S, F.ValidOnFrame s.1 s.2) ↔
          ∀ a b c, F.RRhd a b → F.RRhd b c → F.RRhd a c := by
  rintro ⟨S, hS⟩
  let Smod : Set (ModalFormula PropVar) :=
    (fun s : RhdFormula PropVar × RhdFormula PropVar ↦
      s.1.toModalFormula.imp s.2.toModalFormula) '' S
  refine not_modalDefinable_compl_trans Smod fun W R ↦ ?_
  rw [Set.forall_mem_image]
  simp only [← EnrichedRhdContext.validOnFrame_ofKripke_iff R]
  rw [hS W W (EnrichedRhdContext.ofKripke R), EnrichedRhdContext.ofKripke_rRhd,
    trans_complRel_iff R]

/-- No single $\mathcal{L}_{\rhd}$-axiom `χ ⊢ ξ` defines the class of enriched formal
$\mathcal{L}_{\rhd}$-contexts whose relation `RRhd` is transitive. -/
theorem not_rhdModalDefinable_trans_single {PropVar : Type u} :
    ¬ ∃ χ ξ : RhdFormula PropVar,
      ∀ (A X : Type) (F : EnrichedRhdContext A X),
        F.ValidOnFrame χ ξ ↔ ∀ a b c, F.RRhd a b → F.RRhd b c → F.RRhd a c := by
  rintro ⟨χ, ξ, h⟩
  refine not_rhdModalDefinable_trans ⟨{(χ, ξ)}, fun A X F ↦ ?_⟩
  rw [Set.forall_mem_singleton]
  exact h A X F

/-- No set `S` of $\mathcal{L}_{\rhd}$-sequents defines reflexivity of `RRhd` across the class of
all full enriched formal $\mathcal{L}$-contexts `EnrichedContext A X`. -/
theorem not_enrichedContext_rhdDefinable_refl {PropVar : Type u} :
    ¬ ∃ S : Set (RhdFormula PropVar × RhdFormula PropVar),
      ∀ (A X : Type) (F : EnrichedContext A X),
        (∀ s ∈ S, F.ValidOnFrame s.1.toFormula s.2.toFormula) ↔ ∀ a, F.RRhd a a := by
  rintro ⟨S, hS⟩
  refine not_rhdModalDefinable_refl ⟨S, fun A X F ↦ ?_⟩
  simpa only [← EnrichedContext.validOnFrame_toEnrichedRhdContext_iff,
    EnrichedRhdContext.toEnrichedRhdContext_toEnrichedContext,
    EnrichedRhdContext.toEnrichedContext_rRhd] using hS A X F.toEnrichedContext

/-- No single $\mathcal{L}_{\rhd}$-axiom `φ ⊢ ψ` defines reflexivity of `RRhd` across all full
enriched formal $\mathcal{L}$-contexts `EnrichedContext A X`. -/
theorem not_enrichedContext_rhdDefinable_refl_single {PropVar : Type u} :
    ¬ ∃ φ ψ : RhdFormula PropVar,
      ∀ (A X : Type) (F : EnrichedContext A X),
        F.ValidOnFrame φ.toFormula ψ.toFormula ↔ ∀ a, F.RRhd a a := by
  rintro ⟨φ, ψ, h⟩
  refine not_enrichedContext_rhdDefinable_refl ⟨{(φ, ψ)}, fun A X F ↦ ?_⟩
  rw [Set.forall_mem_singleton]
  exact h A X F

/-- No set `S` of $\mathcal{L}_{\rhd}$-sequents defines transitivity of `RRhd` across the class of
all full enriched formal $\mathcal{L}$-contexts `EnrichedContext A X`. -/
theorem not_enrichedContext_rhdDefinable_trans {PropVar : Type u} :
    ¬ ∃ S : Set (RhdFormula PropVar × RhdFormula PropVar),
      ∀ (A X : Type) (F : EnrichedContext A X),
        (∀ s ∈ S, F.ValidOnFrame s.1.toFormula s.2.toFormula) ↔
          ∀ a b c, F.RRhd a b → F.RRhd b c → F.RRhd a c := by
  rintro ⟨S, hS⟩
  refine not_rhdModalDefinable_trans ⟨S, fun A X F ↦ ?_⟩
  simpa only [← EnrichedContext.validOnFrame_toEnrichedRhdContext_iff,
    EnrichedRhdContext.toEnrichedRhdContext_toEnrichedContext,
    EnrichedRhdContext.toEnrichedContext_rRhd] using hS A X F.toEnrichedContext

/-- No single $\mathcal{L}_{\rhd}$-axiom `χ ⊢ ξ` defines transitivity of `RRhd` across all full
enriched formal $\mathcal{L}$-contexts `EnrichedContext A X`. -/
theorem not_enrichedContext_rhdDefinable_trans_single {PropVar : Type u} :
    ¬ ∃ χ ξ : RhdFormula PropVar,
      ∀ (A X : Type) (F : EnrichedContext A X),
        F.ValidOnFrame χ.toFormula ξ.toFormula ↔
          ∀ a b c, F.RRhd a b → F.RRhd b c → F.RRhd a c := by
  rintro ⟨χ, ξ, h⟩
  refine not_enrichedContext_rhdDefinable_trans ⟨{(χ, ξ)}, fun A X F ↦ ?_⟩
  rw [Set.forall_mem_singleton]
  exact h A X F

end RhdUndefinability

end Papers.arxiv_2401_10143
