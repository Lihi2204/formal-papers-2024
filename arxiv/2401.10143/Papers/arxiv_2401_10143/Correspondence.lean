module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2401_10143.EnrichedContext

/-!
# Soundness, Modal Correspondence, and Conceptual Approximation Spaces

Soundness of the Hilbert calculus $\mathbf{L}.\Sigma$, first-order modal frame correspondence for
all seven extension axiom schemas, conceptual approximation spaces, and a concrete non-distributive
witness context for `arXiv:2401.10143v1`.

## Main declarations

- `Papers.arxiv_2401_10143.Derives.sound`, `Papers.arxiv_2401_10143.Derives.sound_basic`,
  `Papers.arxiv_2401_10143.EnrichedContext.SatisfiesExtAxiom`,
  `Papers.arxiv_2401_10143.DerivesExt.sound`: soundness of $\mathbf{L}$ and $\mathbf{L}.\Sigma$.
- First-order modal correspondences: `validOnFrame_boxRefl_iff`, `validOnFrame_diaRefl_iff`,
  `validOnFrame_boxTrans_iff`, `validOnFrame_rhdSymm_iff`, `validOnFrame_diaTrans_iff`,
  `validOnFrame_boxDiaSymm_iff`, `validOnFrame_diaBoxSymm_iff`, `validOnFrame_extAxiom_iff`.
- `Papers.arxiv_2401_10143.EnrichedContext.IsConceptualApproxSpace`,
  `Papers.arxiv_2401_10143.EnrichedContext.IsReflexive`,
  `Papers.arxiv_2401_10143.EnrichedContext.IsSymmetric`,
  `Papers.arxiv_2401_10143.EnrichedContext.IsTransitive`, and concrete non-distributive witness
  `Papers.arxiv_2401_10143.witnessContext`.

## Source correspondence

- `main.tex`, `arXiv:2401.10143v1`:
  - `\label{ssec:relsem}`: `Derives.sound_basic`, `EnrichedContext.IsConceptualApproxSpace`,
    `EnrichedContext.IsReflexive`, `EnrichedContext.IsSymmetric`, `EnrichedContext.IsTransitive`.
  - `\label{lemma:correspondences}`: `validOnFrame_boxRefl_iff`, `validOnFrame_diaRefl_iff`,
    `validOnFrame_boxTrans_iff`, `validOnFrame_rhdSymm_iff`, `validOnFrame_diaTrans_iff`,
    `validOnFrame_boxDiaSymm_iff`, `validOnFrame_diaBoxSymm_iff`, `validOnFrame_extAxiom_iff`,
    `DerivesExt.sound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

section SoundnessAndCorrespondence

variable {A : Type u} {X : Type v} {PropVar : Type w}

private theorem polar_univ_subset_of_isIntent {I : A → X → Prop} {s : Set X}
    (hs : Order.IsIntent I s) : upperPolar I Set.univ ⊆ s := by
  rcases hs with ⟨t, rfl⟩
  exact upperPolar_anti I (Set.subset_univ t)

private theorem polar_univ_subset_of_isExtent {I : A → X → Prop} {t : Set A}
    (ht : Order.IsExtent I t) : lowerPolar I Set.univ ⊆ t := by
  rcases ht with ⟨s, rfl⟩
  exact lowerPolar_anti I (Set.subset_univ s)

/-- General soundness of `Derives Ax`: if every sequent in `Ax` is valid on `F`, then every
sequent derivable from `Ax` is valid on `F`. -/
theorem Derives.sound {F : EnrichedContext A X} {Ax : Set (Formula PropVar × Formula PropVar)}
    (hAx : ∀ s ∈ Ax, F.ValidOnFrame s.1 s.2) {φ ψ : Formula PropVar} (h : Derives Ax φ ψ) :
    F.ValidOnFrame φ ψ := by
  induction h with
  | id _ => intro V; exact le_rfl
  | bot_le _ => intro V; exact _root_.bot_le
  | le_top _ => intro V; exact _root_.le_top
  | le_or_left _ _ => intro V; exact le_sup_left
  | le_or_right _ _ => intro V; exact le_sup_right
  | and_le_left _ _ => intro V; exact inf_le_left
  | and_le_right _ _ => intro V; exact inf_le_right
  | top_le_box_top =>
    intro V a _ x hx
    exact (mem_upperPolar_singleton _).mp (polar_univ_subset_of_isIntent (F.rBox_compat.2 a) hx)
  | dia_bot_le_bot =>
    intro V
    rw [EnrichedContext.validInModel_iff_intent_subset]
    intro x _ a ha
    exact (mem_upperPolar_singleton _).mp (polar_univ_subset_of_isExtent (F.rDia_compat.2 x) ha)
  | top_le_rhd_bot =>
    intro V a _ b hb
    exact (mem_upperPolar_singleton _).mp (polar_univ_subset_of_isExtent (F.rRhd_compat.2 a) hb)
  | box_and φ ψ =>
    intro V a ha
    let c : Concept A X F.I := Concept.ofIsIntent F.I (upperPolar F.RBox {a}) (F.rBox_compat.2 a)
    have hle : c ≤ F.eval V φ ⊓ F.eval V ψ := le_inf
      (Concept.intent_subset_intent_iff.mp fun _ hx ↦
        (mem_upperPolar_singleton _).mpr (ha.1 hx))
      (Concept.intent_subset_intent_iff.mp fun _ hx ↦
        (mem_upperPolar_singleton _).mpr (ha.2 hx))
    exact fun _ hx ↦
      (mem_upperPolar_singleton _).mp (Concept.intent_subset_intent_iff.mpr hle hx)
  | dia_or φ ψ =>
    intro V
    rw [EnrichedContext.validInModel_iff_intent_subset]
    intro x hx
    let c : Concept A X F.I := Concept.ofIsExtent F.I (upperPolar F.RDia {x}) (F.rDia_compat.2 x)
    have hle : F.eval V φ ⊔ F.eval V ψ ≤ c := sup_le
      (fun _ ha ↦ (mem_upperPolar_singleton _).mpr (hx.1 ha))
      (fun _ ha ↦ (mem_upperPolar_singleton _).mpr (hx.2 ha))
    exact fun _ ha ↦ (mem_upperPolar_singleton _).mp (hle ha)
  | rhd_or φ ψ =>
    intro V a ha
    let c : Concept A X F.I := Concept.ofIsExtent F.I (upperPolar F.RRhd {a}) (F.rRhd_compat.2 a)
    have hle : F.eval V φ ⊔ F.eval V ψ ≤ c := sup_le
      (fun _ hb ↦ (mem_upperPolar_singleton _).mpr (ha.1 hb))
      (fun _ hb ↦ (mem_upperPolar_singleton _).mpr (ha.2 hb))
    exact fun _ hb ↦ (mem_upperPolar_singleton _).mp (hle hb)
  | extra h => exact hAx _ h
  | trans _ _ ih₁ ih₂ => intro V; exact le_trans (ih₁ V) (ih₂ V)
  | subst p χ _ ih =>
    intro V
    rw [EnrichedContext.validInModel_iff, EnrichedContext.eval_subst, EnrichedContext.eval_subst]
    exact ih _
  | and_right _ _ ih₁ ih₂ => intro V; exact le_inf (ih₁ V) (ih₂ V)
  | or_left _ _ ih₁ ih₂ => intro V; exact sup_le (ih₁ V) (ih₂ V)
  | box_mono _ ih =>
    intro V a ha x hx
    exact ha (Concept.intent_subset_intent_iff.mpr (ih V) hx)
  | dia_mono _ ih =>
    intro V
    rw [EnrichedContext.validInModel_iff_intent_subset]
    intro x hx a ha
    exact hx (ih V ha)
  | rhd_anti _ ih =>
    intro V a ha b hb
    exact ha (ih V hb)

/-- Soundness of the basic minimal normal non-distributive modal logic $\mathbf{L}$ with respect
to all enriched formal contexts. -/
theorem Derives.sound_basic {F : EnrichedContext A X} {φ ψ : Formula PropVar}
    (h : Derives (∅ : Set (Formula PropVar × Formula PropVar)) φ ψ) :
    F.ValidOnFrame φ ψ :=
  Derives.sound (fun _ hs ↦ False.elim hs) h

private lemma forces_box_var_of_rel (F : EnrichedContext A X) (p : PropVar) {a : A} {x : X}
    (hR : F.RBox a x) :
    a ∈ (F.eval (fun _ ↦ Concept.ofAttribute F.I x) (Formula.var p).box).extent := by
  have hsub := (F.rBox_compat.2 a).upperPolar_lowerPolar_subset
    (Set.singleton_subset_iff.mpr ((mem_upperPolar_singleton _).mpr hR))
  exact fun _ hy ↦ (mem_upperPolar_singleton _).mp (hsub hy)

private lemma coForces_dia_var_of_rel (F : EnrichedContext A X) (p : PropVar) {x : X} {a : A}
    (hR : F.RDia x a) :
    x ∈ (F.eval (fun _ ↦ Concept.ofObject F.I a) (Formula.var p).dia).intent := by
  have hsub := (F.rDia_compat.2 x).lowerPolar_upperPolar_subset
    (Set.singleton_subset_iff.mpr ((mem_upperPolar_singleton _).mpr hR))
  exact fun _ hb ↦ (mem_upperPolar_singleton _).mp (hsub hb)

private theorem validOnFrame_boxRefl_of_rel {F : EnrichedContext A X}
    (h : ∀ a x, F.RBox a x → F.I a x) (φ : Formula PropVar) :
    F.ValidOnFrame φ.box φ := by
  intro V a ha
  rw [← (F.eval V φ).lowerPolar_intent]
  exact fun x hx ↦ h a x (ha hx)

/-- Single-variable correspondence for $\Box \varphi \vdash \varphi$: validity on `F` holds iff
`RBox ⊆ I`. -/
theorem validOnFrame_boxRefl_var_iff (F : EnrichedContext A X) (p : PropVar) :
    F.ValidOnFrame (Formula.var p).box (Formula.var p) ↔ ∀ a x, F.RBox a x → F.I a x := by
  refine ⟨fun h a x hR ↦ ?_, fun h ↦ validOnFrame_boxRefl_of_rel h (.var p)⟩
  exact h (fun _ ↦ Concept.ofAttribute F.I x) (forces_box_var_of_rel F p hR) (Set.mem_singleton x)

/-- Schematic correspondence for $\Box \varphi \vdash \varphi$: `F` validates all instances over
a propositional variable type inhabited by `p` iff `RBox ⊆ I`. -/
theorem validOnFrame_boxRefl_iff (F : EnrichedContext A X) (p : PropVar) :
    (∀ φ : Formula PropVar, F.ValidOnFrame φ.box φ) ↔ ∀ a x, F.RBox a x → F.I a x :=
  ⟨fun h ↦ (validOnFrame_boxRefl_var_iff F p).mp (h (.var p)), validOnFrame_boxRefl_of_rel⟩

private theorem validOnFrame_diaRefl_of_rel {F : EnrichedContext A X}
    (h : ∀ x a, F.RDia x a → F.J x a) (φ : Formula PropVar) :
    F.ValidOnFrame φ φ.dia := by
  intro V
  rw [EnrichedContext.validInModel_iff_intent_subset]
  intro x hx
  rw [← (F.eval V φ).upperPolar_extent]
  exact fun a ha ↦ h x a (hx ha)

/-- Single-variable correspondence for $\varphi \vdash \Diamond \varphi$: validity on `F` holds iff
`RDia ⊆ J`. -/
theorem validOnFrame_diaRefl_var_iff (F : EnrichedContext A X) (p : PropVar) :
    F.ValidOnFrame (Formula.var p) (Formula.var p).dia ↔ ∀ x a, F.RDia x a → F.J x a := by
  refine ⟨fun h x a hR ↦ ?_, fun h ↦ validOnFrame_diaRefl_of_rel h (.var p)⟩
  have hx := coForces_dia_var_of_rel F p hR
  exact (EnrichedContext.validInModel_iff_intent_subset.mp
    (h (fun _ ↦ Concept.ofObject F.I a)) hx) (Set.mem_singleton a)

/-- Schematic correspondence for $\varphi \vdash \Diamond \varphi$: `F` validates all instances
over a propositional variable type inhabited by `p` iff `RDia ⊆ J`. -/
theorem validOnFrame_diaRefl_iff (F : EnrichedContext A X) (p : PropVar) :
    (∀ φ : Formula PropVar, F.ValidOnFrame φ φ.dia) ↔ ∀ x a, F.RDia x a → F.J x a :=
  ⟨fun h ↦ (validOnFrame_diaRefl_var_iff F p).mp (h (.var p)), validOnFrame_diaRefl_of_rel⟩

private theorem validOnFrame_boxTrans_of_rel {F : EnrichedContext A X}
    (h : ∀ a x, F.RBox a x → iCompAX F.I F.RBox F.RBox a x) (φ : Formula PropVar) :
    F.ValidOnFrame φ.box φ.box.box := by
  intro V a ha x hx
  have hstep : ∀ y ∈ (F.eval V φ).intent,
      lowerPolar F.I (upperPolar F.RBox {a}) ⊆ lowerPolar F.RBox {y} := by
    intro y hy
    have hsub : upperPolar F.I (lowerPolar F.RBox {y}) ⊆ upperPolar F.RBox {a} :=
      fun z hz ↦ (mem_upperPolar_singleton _).mpr (h a y (ha hy) hz)
    calc
      lowerPolar F.I (upperPolar F.RBox {a})
          ⊆ lowerPolar F.I (upperPolar F.I (lowerPolar F.RBox {y})) := lowerPolar_anti F.I hsub
      _ = lowerPolar F.RBox {y} := (F.rBox_compat.1 y).eq
  have hlow : lowerPolar F.I (upperPolar F.RBox {a}) ⊆ lowerPolar F.RBox (F.eval V φ).intent := by
    intro b hb y hy
    exact hstep y hy hb rfl
  have hup : upperPolar F.I (lowerPolar F.RBox (F.eval V φ).intent) ⊆ upperPolar F.RBox {a} := by
    calc
      upperPolar F.I (lowerPolar F.RBox (F.eval V φ).intent)
          ⊆ upperPolar F.I (lowerPolar F.I (upperPolar F.RBox {a})) := upperPolar_anti F.I hlow
      _ = upperPolar F.RBox {a} := (F.rBox_compat.2 a).eq
  exact (mem_upperPolar_singleton _).mp (hup hx)

/-- Single-variable correspondence for $\Box \varphi \vdash \Box\Box \varphi$: validity on `F`
holds iff `RBox ⊆ iCompAX F.I RBox RBox`. -/
theorem validOnFrame_boxTrans_var_iff (F : EnrichedContext A X) (p : PropVar) :
    F.ValidOnFrame (Formula.var p).box (Formula.var p).box.box ↔
      ∀ a x, F.RBox a x → iCompAX F.I F.RBox F.RBox a x := by
  refine ⟨fun h a x hR ↦ ?_, fun h ↦ validOnFrame_boxTrans_of_rel h (.var p)⟩
  let V : PropVar → Concept A X F.I := fun _ ↦ Concept.ofAttribute F.I x
  have ha2 : a ∈ (F.eval V (Formula.var p).box.box).extent := h V (forces_box_var_of_rel F p hR)
  have hx : {x} ⊆ (V p).intent := subset_upperPolar_lowerPolar F.I {x}
  have h1 : lowerPolar F.RBox (V p).intent ⊆ lowerPolar F.RBox {x} := lowerPolar_anti F.RBox hx
  have h2 : upperPolar F.I (lowerPolar F.RBox {x}) ⊆
      upperPolar F.I (lowerPolar F.RBox (V p).intent) := upperPolar_anti F.I h1
  exact lowerPolar_anti F.RBox h2 ha2

/-- Schematic correspondence for $\Box \varphi \vdash \Box\Box \varphi$: `F` validates all
instances over a propositional variable type inhabited by `p` iff
`RBox ⊆ iCompAX F.I RBox RBox`. -/
theorem validOnFrame_boxTrans_iff (F : EnrichedContext A X) (p : PropVar) :
    (∀ φ : Formula PropVar, F.ValidOnFrame φ.box φ.box.box) ↔
      ∀ a x, F.RBox a x → iCompAX F.I F.RBox F.RBox a x :=
  ⟨fun h ↦ (validOnFrame_boxTrans_var_iff F p).mp (h (.var p)), validOnFrame_boxTrans_of_rel⟩

private theorem validOnFrame_rhdSymm_of_rel {F : EnrichedContext A X} (h : F.RRhd = F.RBlackRhd)
    (φ : Formula PropVar) :
    F.ValidOnFrame φ φ.rhd.rhd := by
  intro V a ha b hb
  have hba : F.RRhd b a := hb ha
  have heq : F.RRhd b a = F.RRhd a b := congrFun (congrFun h b) a
  exact heq ▸ hba

/-- Single-variable correspondence for $\varphi \vdash {\rhd}{\rhd} \varphi$: validity on `F`
holds iff `F.RRhd = F.RBlackRhd`. -/
theorem validOnFrame_rhdSymm_var_iff (F : EnrichedContext A X) (p : PropVar) :
    F.ValidOnFrame (Formula.var p) (Formula.var p).rhd.rhd ↔ F.RRhd = F.RBlackRhd := by
  refine ⟨fun h ↦ ?_, fun h ↦ validOnFrame_rhdSymm_of_rel h (.var p)⟩
  have hsymm : ∀ a b, F.RRhd a b → F.RRhd b a := by
    intro a b hR
    let V : PropVar → Concept A X F.I := fun _ ↦ Concept.ofObject F.I b
    have hb : b ∈ (V p).extent := subset_lowerPolar_upperPolar F.I {b} (Set.mem_singleton b)
    have hb2 : b ∈ (F.eval V (Formula.var p).rhd.rhd).extent := h V hb
    have hsub : (V p).extent ⊆ upperPolar F.RRhd {a} :=
      (F.rRhd_compat.2 a).lowerPolar_upperPolar_subset
        (Set.singleton_subset_iff.mpr ((mem_upperPolar_singleton _).mpr hR))
    have ha : a ∈ (F.eval V (Formula.var p).rhd).extent :=
      fun c hc ↦ (mem_upperPolar_singleton _).mp (hsub hc)
    exact hb2 ha
  funext a b
  exact propext ⟨hsymm a b, hsymm b a⟩

/-- Schematic correspondence for $\varphi \vdash {\rhd}{\rhd} \varphi$: `F` validates all
instances over a propositional variable type inhabited by `p` iff `F.RRhd = F.RBlackRhd`. -/
theorem validOnFrame_rhdSymm_iff (F : EnrichedContext A X) (p : PropVar) :
    (∀ φ : Formula PropVar, F.ValidOnFrame φ φ.rhd.rhd) ↔ F.RRhd = F.RBlackRhd :=
  ⟨fun h ↦ (validOnFrame_rhdSymm_var_iff F p).mp (h (.var p)), validOnFrame_rhdSymm_of_rel⟩

private theorem validOnFrame_diaTrans_of_rel {F : EnrichedContext A X}
    (h : ∀ x a, F.RDia x a → iCompXA F.I F.RDia F.RDia x a) (φ : Formula PropVar) :
    F.ValidOnFrame φ.dia.dia φ.dia := by
  intro V
  rw [EnrichedContext.validInModel_iff_intent_subset]
  intro x hx a ha
  have hstep : ∀ b ∈ (F.eval V φ).extent,
      upperPolar F.I (upperPolar F.RDia {x}) ⊆ lowerPolar F.RDia {b} := by
    intro b hb
    have hsub : lowerPolar F.I (lowerPolar F.RDia {b}) ⊆ upperPolar F.RDia {x} :=
      fun c hc ↦ (mem_upperPolar_singleton _).mpr (h x b (hx hb) hc)
    calc
      upperPolar F.I (upperPolar F.RDia {x})
          ⊆ upperPolar F.I (lowerPolar F.I (lowerPolar F.RDia {b})) := upperPolar_anti F.I hsub
      _ = lowerPolar F.RDia {b} := (F.rDia_compat.1 b).eq
  have hup : upperPolar F.I (upperPolar F.RDia {x}) ⊆ lowerPolar F.RDia (F.eval V φ).extent := by
    intro y hy b hb
    exact hstep b hb hy rfl
  have hlow : lowerPolar F.I (lowerPolar F.RDia (F.eval V φ).extent) ⊆ upperPolar F.RDia {x} := by
    calc
      lowerPolar F.I (lowerPolar F.RDia (F.eval V φ).extent)
          ⊆ lowerPolar F.I (upperPolar F.I (upperPolar F.RDia {x})) := lowerPolar_anti F.I hup
      _ = upperPolar F.RDia {x} := (F.rDia_compat.2 x).eq
  exact (mem_upperPolar_singleton _).mp (hlow ha)

/-- Single-variable correspondence for $\Diamond\Diamond \varphi \vdash \Diamond \varphi$: validity
on `F` holds iff `RDia ⊆ iCompXA F.I RDia RDia`. -/
theorem validOnFrame_diaTrans_var_iff (F : EnrichedContext A X) (p : PropVar) :
    F.ValidOnFrame (Formula.var p).dia.dia (Formula.var p).dia ↔
      ∀ x a, F.RDia x a → iCompXA F.I F.RDia F.RDia x a := by
  refine ⟨fun h x a hR ↦ ?_, fun h ↦ validOnFrame_diaTrans_of_rel h (.var p)⟩
  let V : PropVar → Concept A X F.I := fun _ ↦ Concept.ofObject F.I a
  have hx2 : x ∈ (F.eval V (Formula.var p).dia.dia).intent :=
    EnrichedContext.validInModel_iff_intent_subset.mp (h V) (coForces_dia_var_of_rel F p hR)
  have ha : {a} ⊆ (V p).extent := subset_lowerPolar_upperPolar F.I {a}
  have h1 : lowerPolar F.RDia (V p).extent ⊆ lowerPolar F.RDia {a} := lowerPolar_anti F.RDia ha
  have h2 : lowerPolar F.I (lowerPolar F.RDia {a}) ⊆
      lowerPolar F.I (lowerPolar F.RDia (V p).extent) := lowerPolar_anti F.I h1
  exact lowerPolar_anti F.RDia h2 hx2

/-- Schematic correspondence for $\Diamond\Diamond \varphi \vdash \Diamond \varphi$: `F` validates
all instances over a propositional variable type inhabited by `p` iff
`RDia ⊆ iCompXA F.I RDia RDia`. -/
theorem validOnFrame_diaTrans_iff (F : EnrichedContext A X) (p : PropVar) :
    (∀ φ : Formula PropVar, F.ValidOnFrame φ.dia.dia φ.dia) ↔
      ∀ x a, F.RDia x a → iCompXA F.I F.RDia F.RDia x a :=
  ⟨fun h ↦ (validOnFrame_diaTrans_var_iff F p).mp (h (.var p)), validOnFrame_diaTrans_of_rel⟩

private theorem validOnFrame_boxDiaSymm_of_rel {F : EnrichedContext A X}
    (h : ∀ x a, F.RDia x a → F.RBlackDia x a) (φ : Formula PropVar) :
    F.ValidOnFrame φ φ.dia.box := by
  intro V a ha x hx
  exact h x a (hx ha)

/-- Single-variable correspondence for $\varphi \vdash \Box\Diamond \varphi$: validity on `F` holds
iff `RDia ⊆ RBlackDia`. -/
theorem validOnFrame_boxDiaSymm_var_iff (F : EnrichedContext A X) (p : PropVar) :
    F.ValidOnFrame (Formula.var p) (Formula.var p).dia.box ↔
      ∀ x a, F.RDia x a → F.RBlackDia x a := by
  refine ⟨fun h x a hR ↦ ?_, fun h ↦ validOnFrame_boxDiaSymm_of_rel h (.var p)⟩
  let V : PropVar → Concept A X F.I := fun _ ↦ Concept.ofObject F.I a
  have ha : a ∈ (V p).extent := subset_lowerPolar_upperPolar F.I {a} (Set.mem_singleton a)
  exact h V ha (coForces_dia_var_of_rel F p hR)

/-- Schematic correspondence for $\varphi \vdash \Box\Diamond \varphi$: `F` validates all
instances over a propositional variable type inhabited by `p` iff `RDia ⊆ RBlackDia`. -/
theorem validOnFrame_boxDiaSymm_iff (F : EnrichedContext A X) (p : PropVar) :
    (∀ φ : Formula PropVar, F.ValidOnFrame φ φ.dia.box) ↔ ∀ x a, F.RDia x a → F.RBlackDia x a :=
  ⟨fun h ↦ (validOnFrame_boxDiaSymm_var_iff F p).mp (h (.var p)), validOnFrame_boxDiaSymm_of_rel⟩

private theorem validOnFrame_diaBoxSymm_of_rel {F : EnrichedContext A X}
    (h : ∀ x a, F.RBlackDia x a → F.RDia x a) (φ : Formula PropVar) :
    F.ValidOnFrame φ.box.dia φ := by
  intro V
  rw [EnrichedContext.validInModel_iff_intent_subset]
  intro x hx a ha
  exact h x a (ha hx)

/-- Single-variable correspondence for $\Diamond\Box \varphi \vdash \varphi$: validity on `F` holds
iff `RBlackDia ⊆ RDia`. -/
theorem validOnFrame_diaBoxSymm_var_iff (F : EnrichedContext A X) (p : PropVar) :
    F.ValidOnFrame (Formula.var p).box.dia (Formula.var p) ↔
      ∀ x a, F.RBlackDia x a → F.RDia x a := by
  refine ⟨fun h x a hR ↦ ?_, fun h ↦ validOnFrame_diaBoxSymm_of_rel h (.var p)⟩
  let V : PropVar → Concept A X F.I := fun _ ↦ Concept.ofAttribute F.I x
  have hx : x ∈ (V p).intent := subset_upperPolar_lowerPolar F.I {x} (Set.mem_singleton x)
  have hx2 : x ∈ (F.eval V (Formula.var p).box.dia).intent :=
    EnrichedContext.validInModel_iff_intent_subset.mp (h V) hx
  exact hx2 (forces_box_var_of_rel F p hR)

/-- Schematic correspondence for $\Diamond\Box \varphi \vdash \varphi$: `F` validates all
instances over a propositional variable type inhabited by `p` iff `RBlackDia ⊆ RDia`. -/
theorem validOnFrame_diaBoxSymm_iff (F : EnrichedContext A X) (p : PropVar) :
    (∀ φ : Formula PropVar, F.ValidOnFrame φ.box.dia φ) ↔ ∀ x a, F.RBlackDia x a → F.RDia x a :=
  ⟨fun h ↦ (validOnFrame_diaBoxSymm_var_iff F p).mp (h (.var p)), validOnFrame_diaBoxSymm_of_rel⟩

namespace EnrichedContext

/-- First-order relational condition on `F : EnrichedContext A X` corresponding to each
`ExtensionAxiom`. -/
def SatisfiesExtAxiom (F : EnrichedContext A X) : ExtensionAxiom → Prop
  | .boxRefl => ∀ a x, F.RBox a x → F.I a x
  | .diaRefl => ∀ x a, F.RDia x a → F.J x a
  | .boxTrans => ∀ a x, F.RBox a x → iCompAX F.I F.RBox F.RBox a x
  | .diaTrans => ∀ x a, F.RDia x a → iCompXA F.I F.RDia F.RDia x a
  | .boxDiaSymm => ∀ x a, F.RDia x a → F.RBlackDia x a
  | .diaBoxSymm => ∀ x a, F.RBlackDia x a → F.RDia x a
  | .rhdSymm => F.RRhd = F.RBlackRhd

/-- Definitional match expansion of `EnrichedContext.SatisfiesExtAxiom`. -/
lemma satisfiesExtAxiom_def (F : EnrichedContext A X) (ax : ExtensionAxiom) :
    F.SatisfiesExtAxiom ax = match ax with
      | .boxRefl => ∀ a x, F.RBox a x → F.I a x
      | .diaRefl => ∀ x a, F.RDia x a → F.J x a
      | .boxTrans => ∀ a x, F.RBox a x → iCompAX F.I F.RBox F.RBox a x
      | .diaTrans => ∀ x a, F.RDia x a → iCompXA F.I F.RDia F.RDia x a
      | .boxDiaSymm => ∀ x a, F.RDia x a → F.RBlackDia x a
      | .diaBoxSymm => ∀ x a, F.RBlackDia x a → F.RDia x a
      | .rhdSymm => F.RRhd = F.RBlackRhd := by
  cases ax <;> rfl

@[simp, grind =]
theorem satisfiesExtAxiom_boxRefl (F : EnrichedContext A X) :
    F.SatisfiesExtAxiom .boxRefl ↔ ∀ a x, F.RBox a x → F.I a x := Iff.rfl

@[simp, grind =]
theorem satisfiesExtAxiom_diaRefl (F : EnrichedContext A X) :
    F.SatisfiesExtAxiom .diaRefl ↔ ∀ x a, F.RDia x a → F.J x a := Iff.rfl

@[simp, grind =]
theorem satisfiesExtAxiom_boxTrans (F : EnrichedContext A X) :
    F.SatisfiesExtAxiom .boxTrans ↔ ∀ a x, F.RBox a x → iCompAX F.I F.RBox F.RBox a x := Iff.rfl

@[simp, grind =]
theorem satisfiesExtAxiom_diaTrans (F : EnrichedContext A X) :
    F.SatisfiesExtAxiom .diaTrans ↔ ∀ x a, F.RDia x a → iCompXA F.I F.RDia F.RDia x a := Iff.rfl

@[simp, grind =]
theorem satisfiesExtAxiom_boxDiaSymm (F : EnrichedContext A X) :
    F.SatisfiesExtAxiom .boxDiaSymm ↔ ∀ x a, F.RDia x a → F.RBlackDia x a := Iff.rfl

@[simp, grind =]
theorem satisfiesExtAxiom_diaBoxSymm (F : EnrichedContext A X) :
    F.SatisfiesExtAxiom .diaBoxSymm ↔ ∀ x a, F.RBlackDia x a → F.RDia x a := Iff.rfl

@[simp, grind =]
theorem satisfiesExtAxiom_rhdSymm (F : EnrichedContext A X) :
    F.SatisfiesExtAxiom .rhdSymm ↔ F.RRhd = F.RBlackRhd := Iff.rfl

/-- If `F` satisfies the first-order condition for `ax`, then every instance `ax.sequent φ` is
valid on `F`. -/
theorem SatisfiesExtAxiom.validOnFrame {F : EnrichedContext A X} {ax : ExtensionAxiom}
    (h : F.SatisfiesExtAxiom ax) (φ : Formula PropVar) :
    F.ValidOnFrame (ax.sequent φ).1 (ax.sequent φ).2 := by
  cases ax with
  | boxRefl => exact validOnFrame_boxRefl_of_rel h φ
  | diaRefl => exact validOnFrame_diaRefl_of_rel h φ
  | boxTrans => exact validOnFrame_boxTrans_of_rel h φ
  | diaTrans => exact validOnFrame_diaTrans_of_rel h φ
  | boxDiaSymm => exact validOnFrame_boxDiaSymm_of_rel h φ
  | diaBoxSymm => exact validOnFrame_diaBoxSymm_of_rel h φ
  | rhdSymm => exact validOnFrame_rhdSymm_of_rel h φ

/-- Frame validity of all instances of `ax` over a propositional variable type inhabited by `p`
holds iff `F` satisfies the corresponding first-order condition `F.SatisfiesExtAxiom ax`. -/
theorem validOnFrame_extAxiom_iff (F : EnrichedContext A X) (ax : ExtensionAxiom) (p : PropVar) :
    (∀ φ : Formula PropVar, F.ValidOnFrame (ax.sequent φ).1 (ax.sequent φ).2) ↔
      F.SatisfiesExtAxiom ax := by
  cases ax with
  | boxRefl => exact validOnFrame_boxRefl_iff F p
  | diaRefl => exact validOnFrame_diaRefl_iff F p
  | boxTrans => exact validOnFrame_boxTrans_iff F p
  | diaTrans => exact validOnFrame_diaTrans_iff F p
  | boxDiaSymm => exact validOnFrame_boxDiaSymm_iff F p
  | diaBoxSymm => exact validOnFrame_diaBoxSymm_iff F p
  | rhdSymm => exact validOnFrame_rhdSymm_iff F p

end EnrichedContext

/-- Soundness of the axiomatic extension `DerivesExt S` with respect to any enriched formal context
satisfying all first-order correspondents of `S`. -/
theorem DerivesExt.sound {F : EnrichedContext A X} {S : Set ExtensionAxiom}
    {φ ψ : Formula PropVar} (h : DerivesExt S φ ψ)
    (hS : ∀ ax ∈ S, F.SatisfiesExtAxiom ax) :
    F.ValidOnFrame φ ψ := by
  rw [derivesExt_iff] at h
  refine Derives.sound ?_ h
  rintro ⟨φ', ψ'⟩ hs
  rw [ExtensionAxiom.mem_axioms_iff] at hs
  rcases hs with ⟨ax, hax, χ, hEq⟩
  have h1 : φ' = (ax.sequent χ).1 := congrArg Prod.fst hEq
  have h2 : ψ' = (ax.sequent χ).2 := congrArg Prod.snd hEq
  subst h1 h2
  exact (hS ax hax).validOnFrame χ

end SoundnessAndCorrespondence

section ConceptualApproximationSpaces

namespace EnrichedContext

variable {A : Type u} {X : Type v}

/-- An enriched formal context `F` is a *conceptual approximation space* if
`iCompAX F.I F.RBox F.RBlackBox a x → F.I a x` for all `a : A` and `x : X`. -/
def IsConceptualApproxSpace (F : EnrichedContext A X) : Prop :=
  ∀ a x, iCompAX F.I F.RBox F.RBlackBox a x → F.I a x

/-- Definitional expansion of `EnrichedContext.IsConceptualApproxSpace`. -/
lemma isConceptualApproxSpace_def (F : EnrichedContext A X) :
    F.IsConceptualApproxSpace = ∀ a x, iCompAX F.I F.RBox F.RBlackBox a x → F.I a x := rfl

@[simp, grind =]
theorem isConceptualApproxSpace_iff {F : EnrichedContext A X} :
    F.IsConceptualApproxSpace ↔ ∀ a x, iCompAX F.I F.RBox F.RBlackBox a x → F.I a x := Iff.rfl

/-- An enriched formal context `F` is *reflexive* if `RBox ⊆ I` and `RDia ⊆ J`. -/
def IsReflexive (F : EnrichedContext A X) : Prop :=
  (∀ a x, F.RBox a x → F.I a x) ∧ (∀ x a, F.RDia x a → F.J x a)

/-- Definitional expansion of `EnrichedContext.IsReflexive`. -/
lemma isReflexive_def (F : EnrichedContext A X) :
    F.IsReflexive = ((∀ a x, F.RBox a x → F.I a x) ∧ (∀ x a, F.RDia x a → F.J x a)) := rfl

@[simp, grind =]
theorem isReflexive_iff {F : EnrichedContext A X} :
    F.IsReflexive ↔ (∀ a x, F.RBox a x → F.I a x) ∧ (∀ x a, F.RDia x a → F.J x a) := Iff.rfl

/-- An enriched formal context `F` is *symmetric* if `F.RDia = F.RBlackDia`. -/
def IsSymmetric (F : EnrichedContext A X) : Prop :=
  F.RDia = F.RBlackDia

/-- Definitional expansion of `EnrichedContext.IsSymmetric`. -/
lemma isSymmetric_def (F : EnrichedContext A X) :
    F.IsSymmetric = (F.RDia = F.RBlackDia) := rfl

@[simp, grind =]
theorem isSymmetric_iff {F : EnrichedContext A X} :
    F.IsSymmetric ↔ F.RDia = F.RBlackDia := Iff.rfl

/-- Symmetry `F.RDia = F.RBlackDia` is equivalent to `F.RBlackBox = F.RBox`. -/
theorem isSymmetric_iff_rBlackBox_eq_rBox {F : EnrichedContext A X} :
    F.IsSymmetric ↔ F.RBlackBox = F.RBox := by
  constructor
  · intro h
    funext a x
    exact congrFun (congrFun h x) a
  · intro h
    funext x a
    exact congrFun (congrFun h a) x

/-- An enriched formal context `F` is *transitive* if `RBox ⊆ iCompAX F.I RBox RBox` and
`RDia ⊆ iCompXA F.I RDia RDia`. -/
def IsTransitive (F : EnrichedContext A X) : Prop :=
  (∀ a x, F.RBox a x → iCompAX F.I F.RBox F.RBox a x) ∧
    (∀ x a, F.RDia x a → iCompXA F.I F.RDia F.RDia x a)

/-- Definitional expansion of `EnrichedContext.IsTransitive`. -/
lemma isTransitive_def (F : EnrichedContext A X) :
    F.IsTransitive =
      ((∀ a x, F.RBox a x → iCompAX F.I F.RBox F.RBox a x) ∧
        (∀ x a, F.RDia x a → iCompXA F.I F.RDia F.RDia x a)) := rfl

@[simp, grind =]
theorem isTransitive_iff {F : EnrichedContext A X} :
    F.IsTransitive ↔
      (∀ a x, F.RBox a x → iCompAX F.I F.RBox F.RBox a x) ∧
        (∀ x a, F.RDia x a → iCompXA F.I F.RDia F.RDia x a) := Iff.rfl

end EnrichedContext

end ConceptualApproximationSpaces

section NonVacuityWitness

/-- Non-degenerate enriched formal context on `Fin 3` whose concept lattice is the
non-distributive five-element diamond $M_3$ and which forms a reflexive, symmetric, transitive
conceptual approximation space with proper nonempty `RBox ⊂ I`. -/
def witnessContext : EnrichedContext (Fin 3) (Fin 3) where
  I := fun a x ↦ a = x
  RBox := fun a x ↦ a = x ∧ a ≠ 2
  RDia := fun x a ↦ a = x ∧ a ≠ 2
  RRhd := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 2)
  rBox_compat := by
    refine ⟨fun x ↦ ?_, fun a ↦ ?_⟩
    · rw [Order.isExtent_iff]
      ext a
      refine ⟨fun ha ↦ ?_, fun ha ↦ subset_lowerPolar_upperPolar (fun a x : Fin 3 ↦ a = x) _ ha⟩
      simp only [mem_lowerPolar_iff, mem_upperPolar_iff, Set.mem_singleton_iff, forall_eq] at ha ⊢
      revert a x ha
      decide
    · rw [Order.isIntent_iff]
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ subset_upperPolar_lowerPolar (fun a x : Fin 3 ↦ a = x) _ hx⟩
      simp only [mem_upperPolar_iff, mem_lowerPolar_iff, Set.mem_singleton_iff, forall_eq] at hx ⊢
      revert a x hx
      decide
  rDia_compat := by
    rw [← isICompatAX_swap_iff]
    refine ⟨fun x ↦ ?_, fun a ↦ ?_⟩
    · rw [Order.isExtent_iff]
      ext a
      refine ⟨fun ha ↦ ?_, fun ha ↦ subset_lowerPolar_upperPolar (fun a x : Fin 3 ↦ a = x) _ ha⟩
      simp only [mem_lowerPolar_iff, mem_upperPolar_iff, Set.mem_singleton_iff, forall_eq,
        Function.swap] at ha ⊢
      revert a x ha
      decide
    · rw [Order.isIntent_iff]
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ subset_upperPolar_lowerPolar (fun a x : Fin 3 ↦ a = x) _ hx⟩
      simp only [mem_upperPolar_iff, mem_lowerPolar_iff, Set.mem_singleton_iff, forall_eq,
        Function.swap] at hx ⊢
      revert a x hx
      decide
  rRhd_compat := by
    refine ⟨fun b ↦ ?_, fun a ↦ ?_⟩
    · rw [Order.isExtent_iff]
      ext a
      refine ⟨fun ha ↦ ?_, fun ha ↦ subset_lowerPolar_upperPolar (fun a x : Fin 3 ↦ a = x) _ ha⟩
      simp only [mem_lowerPolar_iff, mem_upperPolar_iff, Set.mem_singleton_iff, forall_eq] at ha ⊢
      revert a b ha
      decide
    · rw [Order.isExtent_iff]
      ext b
      refine ⟨fun hb ↦ ?_, fun hb ↦ subset_lowerPolar_upperPolar (fun a x : Fin 3 ↦ a = x) _ hb⟩
      simp only [mem_lowerPolar_iff, mem_upperPolar_iff, Set.mem_singleton_iff, forall_eq] at hb ⊢
      revert a b hb
      decide

/-- `witnessContext` is a conceptual approximation space. -/
theorem witnessContext_isConceptualApproxSpace : witnessContext.IsConceptualApproxSpace := by
  intro a x h
  simp only [iCompAX_iff, mem_lowerPolar_iff, mem_upperPolar_iff, Set.mem_singleton_iff, forall_eq,
    EnrichedContext.rBlackBox_iff, witnessContext] at h ⊢
  revert a x h
  decide

/-- `witnessContext` is reflexive. -/
theorem witnessContext_isReflexive : witnessContext.IsReflexive :=
  ⟨fun _ _ h ↦ h.1, fun _ _ h ↦ h.1⟩

/-- `witnessContext` is symmetric. -/
theorem witnessContext_isSymmetric : witnessContext.IsSymmetric := rfl

/-- `witnessContext` is transitive. -/
theorem witnessContext_isTransitive : witnessContext.IsTransitive := by
  refine ⟨fun a x h ↦ ?_, fun x a h ↦ ?_⟩
  · simp only [iCompAX_iff, mem_lowerPolar_iff, mem_upperPolar_iff, Set.mem_singleton_iff,
      forall_eq, witnessContext] at h ⊢
    revert a x h
    decide
  · simp only [iCompXA_iff, mem_lowerPolar_iff, Set.mem_singleton_iff, forall_eq,
      witnessContext] at h ⊢
    revert x a h
    decide

/-- `witnessContext` satisfies all three axioms in `roughAxioms`. -/
theorem witnessContext_satisfies_roughAxioms :
    ∀ ax ∈ roughAxioms, witnessContext.SatisfiesExtAxiom ax := by
  intro ax hax
  simp only [mem_roughAxioms_iff] at hax
  rcases hax with rfl | rfl | rfl
  · exact witnessContext_isReflexive.1
  · exact witnessContext_isTransitive.1
  · funext a b
    simp only [EnrichedContext.rBlackRhd_iff, witnessContext]
    revert a b
    decide

/-- Non-degeneracy of `witnessContext`: `RBox` is nonempty and strictly contained in `I`. -/
theorem witnessContext_rBox_nontrivial :
    (∃ a x, witnessContext.RBox a x) ∧ witnessContext.RBox ≠ witnessContext.I := by
  refine ⟨⟨0, 0, rfl, by decide⟩, fun h ↦ ?_⟩
  have h2 : witnessContext.RBox 2 2 := by
    have hEq : witnessContext.RBox 2 2 = witnessContext.I 2 2 := congrFun (congrFun h 2) 2
    exact hEq.mpr rfl
  exact h2.2 rfl

/-- Non-distributivity of the concept lattice of `witnessContext` (realizing the diamond $M_3$). -/
theorem witnessContext_non_distributive :
    ∃ c₁ c₂ c₃ : Concept (Fin 3) (Fin 3) witnessContext.I,
      c₁ ⊓ (c₂ ⊔ c₃) ≠ (c₁ ⊓ c₂) ⊔ (c₁ ⊓ c₃) := by
  let c₁ := Concept.ofObject witnessContext.I 0
  let c₂ := Concept.ofObject witnessContext.I 1
  let c₃ := Concept.ofObject witnessContext.I 2
  refine ⟨c₁, c₂, c₃, fun h ↦ ?_⟩
  have hext := congrArg Concept.extent h
  have h0_left : (0 : Fin 3) ∈ (c₁ ⊓ (c₂ ⊔ c₃)).extent := by
    refine ⟨subset_lowerPolar_upperPolar witnessContext.I {0} (Set.mem_singleton 0), ?_⟩
    rintro x ⟨hx1, hx2⟩
    have h1x : witnessContext.I 1 x := hx1 (Set.mem_singleton 1)
    have h2x : witnessContext.I 2 x := hx2 (Set.mem_singleton 2)
    have h12 : (1 : Fin 3) = 2 := h1x.trans h2x.symm
    exact absurd h12 (by decide)
  rw [hext] at h0_left
  have h1_int : (1 : Fin 3) ∈ ((c₁ ⊓ c₂) ⊔ (c₁ ⊓ c₃)).intent := by
    refine ⟨fun a ⟨ha0, ha1⟩ ↦ ?_, fun a ⟨ha0, ha2⟩ ↦ ?_⟩
    · have h0a : a = 0 := ha0 ((mem_upperPolar_singleton _).mpr rfl)
      have h1a : a = 1 := ha1 ((mem_upperPolar_singleton _).mpr rfl)
      exact absurd (h0a.symm.trans h1a) (by decide)
    · have h0a : a = 0 := ha0 ((mem_upperPolar_singleton _).mpr rfl)
      have h2a : a = 2 := ha2 ((mem_upperPolar_singleton _).mpr rfl)
      exact absurd (h0a.symm.trans h2a) (by decide)
  have h01 : witnessContext.I 0 1 := Concept.rel_extent_intent h0_left h1_int
  change (0 : Fin 3) = 1 at h01
  exact absurd h01 (by decide)

end NonVacuityWitness

end Papers.arxiv_2401_10143
