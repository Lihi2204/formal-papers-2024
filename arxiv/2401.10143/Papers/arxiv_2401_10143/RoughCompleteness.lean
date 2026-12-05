module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2401_10143.RoughSoundness

/-!
# Syntactic Completeness of $\mathbf{R.L}\rho$ for the Logic of Rough Concepts

Admissibility of general formula identity and uniform propositional substitution in
$\mathbf{R.L}\rho$, explicit derivations of the three rough-context modal axioms
($\Box \varphi \vdash \varphi$, $\Box \varphi \vdash \Box\Box \varphi$, and
$\varphi \vdash {\rhd}{\rhd} \varphi$), and full syntactic completeness of $\mathbf{R.L}\rho$
with respect to $\mathbf{L}.\rho$ (`DerivesExt roughAxioms`).

## Main declarations

- `Papers.arxiv_2401_10143.RLRhoDerives.id_objForm`,
  `Papers.arxiv_2401_10143.RLRhoDerives.id_featForm`: general formula identity admissibility in
  $\mathbf{R.L}\rho$ over infinite label types.
- `Papers.arxiv_2401_10143.RLRhoDerives.substAll`,
  `Papers.arxiv_2401_10143.RLRhoDerives.subst`: admissibility of simultaneous and single-variable
  propositional substitution in $\mathbf{R.L}\rho$.
- `Papers.arxiv_2401_10143.RLRhoDerives.derives_boxRefl`,
  `Papers.arxiv_2401_10143.RLRhoDerives.derives_boxTrans`,
  `Papers.arxiv_2401_10143.RLRhoDerives.derives_rhdSymm`: explicit labelled derivations of the
  three axioms of rough formal contexts using `reflE`, `transE`, and `symE`.
- `Papers.arxiv_2401_10143.RLRhoDerives.complete_roughAxioms`,
  `Papers.arxiv_2401_10143.RLRhoDerives.complete_roughAxioms_featForm`,
  `Papers.arxiv_2401_10143.RLRhoDerives.complete_roughAxioms_nat`,
  `Papers.arxiv_2401_10143.RLRhoDerives.derivesExt_roughAxioms_imp_and_validOnFrame`: syntactic
  completeness and soundness bridge between $\mathbf{L}.\rho$, $\mathbf{R.L}\rho$, and compatible
  rough formal contexts.

## Source correspondence

- `kent_calculus.tex`,
  `arXiv:2401.10143v1`: `RLRhoDerives.derives_boxRefl`, `RLRhoDerives.derives_boxTrans`,
  `RLRhoDerives.derives_rhdSymm`, `RLRhoDerives.complete_roughAxioms`,
  `RLRhoDerives.complete_roughAxioms_featForm`,
  `RLRhoDerives.derivesExt_roughAxioms_imp_and_validOnFrame`.

## Formalization Notes

None (the source derivation proofs in `kent_calculus.tex` apply `curry` with `b = a` and
left-hand `trans`, both captured directly by `RLRhoDerives.curryS` and `RLRhoDerives.transE`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

namespace RLRhoDerives

variable {ObjLbl FeatLbl : Type u} {PropVar : Type w}

private lemma multiset_swap2 {α : Type*} (u v : α) :
    (u ::ₘ {v} : Multiset α) = v ::ₘ {u} :=
  Multiset.cons_swap u v 0

private lemma multiset_rot3 {α : Type*} (u v w : α) :
    (u ::ₘ v ::ₘ {w} : Multiset α) = w ::ₘ u ::ₘ {v} :=
  (congrArg (u ::ₘ ·) (multiset_swap2 v w)).trans (Multiset.cons_swap u w {v})

private theorem id_both [Infinite ObjLbl] [Infinite FeatLbl] (φ : Formula PropVar) :
    (∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl),
      RLRhoDerives (.objForm a φ ::ₘ Γ) (.objForm a φ ::ₘ Δ)) ∧
    (∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (x : FeatLbl),
      RLRhoDerives (.featForm x φ ::ₘ Γ) (.featForm x φ ::ₘ Δ)) := by
  induction φ with
  | var p => exact ⟨fun Γ Δ a ↦ .axObj Γ Δ a p, fun Γ Δ x ↦ .axFeat Γ Δ x p⟩
  | bot =>
    refine ⟨fun Γ Δ a ↦ ?_, fun Γ Δ x ↦ .wkLeft _ (.botR Γ Δ x)⟩
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh Γ Δ
    exact .swFeatObj x a .bot .bot hx (.wkLeft _ (.botR Γ Δ x))
  | top =>
    refine ⟨fun Γ Δ a ↦ .wkLeft _ (.topR Γ Δ a), fun Γ Δ x ↦ ?_⟩
    obtain ⟨a, ha⟩ := Sequent.exists_objFresh Γ Δ
    exact .swObjFeat a x .top .top ha (.wkLeft _ (.topR Γ Δ a))
  | and φ ψ ihφ ihψ =>
    have hObj : ∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl),
        RLRhoDerives (.objForm a (φ.and ψ) ::ₘ Γ) (.objForm a (φ.and ψ) ::ₘ Δ) := fun Γ Δ a ↦
      .andL a φ ψ (.andR a φ ψ (by rw [Multiset.cons_swap]; exact .wkLeft _ (ihφ.1 Γ Δ a))
        (.wkLeft _ (ihψ.1 Γ Δ a)))
    refine ⟨hObj, fun Γ Δ x ↦ ?_⟩
    obtain ⟨a, ha⟩ := Sequent.exists_objFresh Γ Δ
    exact .swObjFeat a x (φ.and ψ) (φ.and ψ) ha (hObj Γ Δ a)
  | or φ ψ ihφ ihψ =>
    have hFeat : ∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (x : FeatLbl),
        RLRhoDerives (.featForm x (φ.or ψ) ::ₘ Γ) (.featForm x (φ.or ψ) ::ₘ Δ) := fun Γ Δ x ↦
      .orR x φ ψ (.orL x φ ψ (by rw [Multiset.cons_swap]; exact .wkLeft _ (ihφ.2 Γ Δ x))
        (.wkLeft _ (ihψ.2 Γ Δ x)))
    refine ⟨fun Γ Δ a ↦ ?_, hFeat⟩
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh Γ Δ
    exact .swFeatObj x a (φ.or ψ) (φ.or ψ) hx (hFeat Γ Δ x)
  | box φ ih =>
    have hObj : ∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl),
        RLRhoDerives (.objForm a φ.box ::ₘ Γ) (.objForm a φ.box ::ₘ Δ) := by
      intro Γ Δ a
      obtain ⟨x, hx⟩ := Sequent.exists_featFresh (.objForm a φ.box ::ₘ Γ) Δ
      refine .boxR x a φ hx ?_
      rw [Multiset.cons_swap]
      exact .boxL a x φ (by rw [Multiset.cons_swap]; exact ih.2 _ _ x)
    refine ⟨hObj, fun Γ Δ x ↦ ?_⟩
    obtain ⟨a, ha⟩ := Sequent.exists_objFresh Γ Δ
    exact .swObjFeat a x φ.box φ.box ha (hObj Γ Δ a)
  | dia φ ih =>
    have hFeat : ∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (x : FeatLbl),
        RLRhoDerives (.featForm x φ.dia ::ₘ Γ) (.featForm x φ.dia ::ₘ Δ) := by
      intro Γ Δ x
      obtain ⟨a, ha⟩ := Sequent.exists_objFresh (.featForm x φ.dia ::ₘ Γ) Δ
      refine .diaL a x φ ha ?_
      rw [Multiset.cons_swap]
      exact .diaR x a φ (by rw [Multiset.cons_swap]; exact ih.1 _ _ a)
    refine ⟨fun Γ Δ a ↦ ?_, hFeat⟩
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh Γ Δ
    exact .swFeatObj x a φ.dia φ.dia hx (hFeat Γ Δ x)
  | rhd φ ih =>
    have hObj : ∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl),
        RLRhoDerives (.objForm a φ.rhd ::ₘ Γ) (.objForm a φ.rhd ::ₘ Δ) := by
      intro Γ Δ a
      obtain ⟨b, hb, hba⟩ := Sequent.exists_objFresh_avoiding (.objForm a φ.rhd ::ₘ Γ) Δ [a]
      rw [List.mem_singleton] at hba
      refine .rhdR b a φ hb hba ?_
      rw [Multiset.cons_swap]
      exact .rhdL a b φ (by rw [Multiset.cons_swap]; exact ih.1 _ _ b)
    refine ⟨hObj, fun Γ Δ x ↦ ?_⟩
    obtain ⟨a, ha⟩ := Sequent.exists_objFresh Γ Δ
    exact .swObjFeat a x φ.rhd φ.rhd ha (hObj Γ Δ a)

/-- General object-labelled identity admissibility in $\mathbf{R.L}\rho$ for arbitrary formulas
`φ`. -/
theorem id_objForm [Infinite ObjLbl] [Infinite FeatLbl]
    (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl) (φ : Formula PropVar) :
    RLRhoDerives (.objForm a φ ::ₘ Γ) (.objForm a φ ::ₘ Δ) :=
  (id_both φ).1 Γ Δ a

/-- General feature-labelled identity admissibility in $\mathbf{R.L}\rho$ for arbitrary formulas
`φ`. -/
theorem id_featForm [Infinite ObjLbl] [Infinite FeatLbl]
    (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (x : FeatLbl) (φ : Formula PropVar) :
    RLRhoDerives (.featForm x φ ::ₘ Γ) (.featForm x φ ::ₘ Δ) :=
  (id_both φ).2 Γ Δ x

private lemma substAll_freshF {x : FeatLbl} {σ : PropVar → Formula PropVar}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : Sequent.FeatFresh x Γ Δ) :
    Sequent.FeatFresh x (Γ.map (SeqItem.substAll σ)) (Δ.map (SeqItem.substAll σ)) :=
  (Sequent.featFresh_map_substAll x σ Γ Δ).mpr h

private lemma substAll_freshO {a : ObjLbl} {σ : PropVar → Formula PropVar}
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : Sequent.ObjFresh a Γ Δ) :
    Sequent.ObjFresh a (Γ.map (SeqItem.substAll σ)) (Δ.map (SeqItem.substAll σ)) :=
  (Sequent.objFresh_map_substAll a σ Γ Δ).mpr h

/-- Admissibility of simultaneous propositional substitution `SeqItem.substAll` in
$\mathbf{R.L}\rho$. -/
theorem substAll [Infinite ObjLbl] [Infinite FeatLbl]
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : RLRhoDerives Γ Δ)
    (σ : PropVar → Formula PropVar) :
    RLRhoDerives (Γ.map (SeqItem.substAll σ)) (Δ.map (SeqItem.substAll σ)) := by
  induction h <;>
    simp only [Multiset.map_cons, Multiset.map_add, SeqItem.substAll_objForm,
      SeqItem.substAll_featForm, SeqItem.substAll_rel, Formula.substAll_bot,
      Formula.substAll_top, Formula.substAll_var, Formula.substAll_and, Formula.substAll_or,
      Formula.substAll_box, Formula.substAll_dia, Formula.substAll_rhd] at *
  · exact id_objForm _ _ _ _
  · exact id_featForm _ _ _ _
  · exact .botR _ _ _
  · exact .topR _ _ _
  · exact .wkLeft _ ‹_›
  · exact .wkRight _ ‹_›
  · exact .cutObj _ _ ‹RLRhoDerives _ (.objForm _ _ ::ₘ _)› ‹RLRhoDerives (.objForm _ _ ::ₘ _) _›
  · exact .cutFeat _ _ ‹RLRhoDerives _ (.featForm _ _ ::ₘ _)›
      ‹RLRhoDerives (.featForm _ _ ::ₘ _) _›
  · exact .swFeatObj _ _ _ _ (substAll_freshF ‹_›) ‹_›
  · exact .swObjFeat _ _ _ _ (substAll_freshO ‹_›) ‹_›
  · exact .swBox1 ‹_› _ _ _ _ (substAll_freshO ‹_›) ‹_›
  · exact .swBox2 ‹_› _ _ _ _ (substAll_freshF ‹_›) ‹_› ‹_›
  · exact .swBox3 ‹_› _ _ _ _ (substAll_freshF ‹_›) ‹_› ‹_›
  · exact .swBox4 ‹_› _ _ _ _ (substAll_freshO ‹_›) ‹_›
  · exact .swDia1 ‹_› _ _ _ _ (substAll_freshO ‹_›) ‹_› ‹_›
  · exact .swDia2 ‹_› _ _ _ _ (substAll_freshF ‹_›) ‹_›
  · exact .swDia3 ‹_› _ _ _ _ (substAll_freshO ‹_›) ‹_› ‹_›
  · exact .swDia4 ‹_› _ _ _ _ (substAll_freshF ‹_›) ‹_›
  · exact .swRhd1 ‹_› _ _ _ _ (substAll_freshF ‹_›) ‹_›
  · exact .swRhd2 ‹_› _ _ _ _ (substAll_freshO ‹_›) ‹_› ‹_›
  · exact .swRhd3 ‹_› _ _ _ _ (substAll_freshF ‹_›) ‹_›
  · exact .swRhd4 ‹_› _ _ _ _ (substAll_freshO ‹_›) ‹_› ‹_›
  · exact .approxX _ _ _ (substAll_freshF ‹_›) ‹_›
  · exact .approxA _ _ _ (substAll_freshO ‹_›) ‹_›
  · exact .psCompI ‹_› ‹_› _ _ _ _ (substAll_freshF ‹_›) ‹_› ‹_› ‹_›
  · exact .psCompIInv ‹_› ‹_› _ _ _ _ (substAll_freshO ‹_›) ‹_› ‹_› ‹_›
  · exact .psCompJ ‹_› ‹_› _ _ _ _ (substAll_freshO ‹_›) ‹_› ‹_› ‹_›
  · exact .psCompJInv ‹_› ‹_› _ _ _ _ (substAll_freshF ‹_›) ‹_› ‹_› ‹_›
  · exact .idCompIJR ‹_› _ _ ‹_›
  · exact .idCompJIR ‹_› _ _ ‹_›
  · exact .idCompIJL ‹_› _ _ ‹_›
  · exact .idCompJIL ‹_› _ _ ‹_›
  · exact .adjDiaBlackBox _ _ ‹_›
  · exact .adjDiaBlackBoxInv _ _ ‹_›
  · exact .adjBlackDiaBox _ _ ‹_›
  · exact .adjBlackDiaBoxInv _ _ ‹_›
  · exact .adjRhdBlackRhd _ _ ‹_›
  · exact .adjRhdBlackRhdInv _ _ ‹_›
  · exact .andL _ _ _ ‹_›
  · exact .andR _ _ _ ‹RLRhoDerives _ (.objForm _ (Formula.substAll σ _) ::ₘ _)›
      ‹RLRhoDerives _ (.objForm _ (Formula.substAll σ _) ::ₘ _)›
  · exact .orL _ _ _ ‹RLRhoDerives _ (.featForm _ (Formula.substAll σ _) ::ₘ _)›
      ‹RLRhoDerives _ (.featForm _ (Formula.substAll σ _) ::ₘ _)›
  · exact .orR _ _ _ ‹_›
  · exact .boxL _ _ _ ‹_›
  · exact .boxR _ _ _ (substAll_freshF ‹_›) ‹_›
  · exact .diaL _ _ _ (substAll_freshO ‹_›) ‹_›
  · exact .diaR _ _ _ ‹_›
  · exact .rhdL _ _ _ ‹_›
  · exact .rhdR _ _ _ (substAll_freshO ‹_›) ‹_› ‹_›
  · exact .swSf _ _ _ _ (substAll_freshF ‹_›) ‹_› ‹_›
  · exact .swSfi _ _ _ _ (substAll_freshO ‹_›) ‹_›
  · exact .swSdf _ _ _ _ (substAll_freshF ‹_›) ‹_›
  · exact .swSdfi _ _ _ _ (substAll_freshO ‹_›) ‹_› ‹_›
  · exact .swES _ _ _ _ (substAll_freshO ‹_›) ‹_› ‹_›
  · exact .swESi _ _ _ _ (substAll_freshF ‹_›) ‹_› ‹_›
  · exact .curryS _ _ _ ‹_›
  · exact .uncurryS _ _ _ (substAll_freshO ‹_›) ‹_› ‹_›
  · exact .reflE _ ‹_›
  · exact .symE _ _ ‹_›
  · exact .transE _ _ _ ‹_›

/-- Admissibility of single-variable propositional substitution `SeqItem.subst` in
$\mathbf{R.L}\rho$. -/
theorem subst [Infinite ObjLbl] [Infinite FeatLbl]
    {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)} (h : RLRhoDerives Γ Δ)
    (p : PropVar) (χ : Formula PropVar) :
    RLRhoDerives (Γ.map fun γ ↦ γ.subst p χ) (Δ.map fun δ ↦ δ.subst p χ) :=
  h.substAll _

private lemma exists_freshObj [Infinite ObjLbl] (avoid : List ObjLbl) :
    ∃ a : ObjLbl, a ∉ avoid := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset avoid.toFinset
  exact ⟨a, fun hmem ↦ ha (List.mem_toFinset.mpr hmem)⟩

private lemma exists_freshFeat [Infinite FeatLbl] (avoid : List FeatLbl) :
    ∃ x : FeatLbl, x ∉ avoid := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset avoid.toFinset
  exact ⟨x, fun hmem ↦ hx (List.mem_toFinset.mpr hmem)⟩

/-- Explicit derivation of the modal reflexivity axiom `{b : □φ} ⊢ {b : φ}` in $\mathbf{R.L}\rho$
using `boxL`, `curryS` (at `b = b`), `reflE`, and `approxX`. -/
theorem derives_boxRefl [Infinite ObjLbl] [Infinite FeatLbl] (b : ObjLbl) (φ : Formula PropVar) :
    RLRhoDerives (FeatLbl := FeatLbl) {.objForm b φ.box} {.objForm b φ} := by
  obtain ⟨x, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
  have hid := id_featForm ({.objForm b φ.box} : Multiset (SeqItem ObjLbl FeatLbl PropVar))
    {.rel .rBox b x} x φ
  have h1 : RLRhoDerives (.objForm b φ.box ::ₘ {.featForm x φ})
      ({SeqItem.sBoxAtom b x} : Multiset (SeqItem ObjLbl FeatLbl PropVar)) :=
    .boxL b x φ (multiset_swap2 _ _ ▸ hid)
  have h2 : RLRhoDerives (.objForm b φ.box ::ₘ {.featForm x φ}) {.rel .iRel b x} :=
    .reflE b (.curryS b b x h1)
  exact .approxX x b φ (by simp [Sequent.featFresh_iff]) (multiset_swap2 _ _ ▸ h2)

/-- Explicit derivation of the modal transitivity axiom `{a : □φ} ⊢ {a : □□φ}` in
$\mathbf{R.L}\rho$ using `boxL`, `curryS`, `transE`, `uncurryS`, `boxR`, `swSdfi`, and
`adjBlackDiaBoxInv`. -/
theorem derives_boxTrans [Infinite ObjLbl] [Infinite FeatLbl] (a : ObjLbl) (φ : Formula PropVar) :
    RLRhoDerives (FeatLbl := FeatLbl) {.objForm a φ.box} {.objForm a φ.box.box} := by
  obtain ⟨c, hca⟩ := exists_freshObj [a]
  rw [List.mem_singleton] at hca
  obtain ⟨b, hba⟩ := exists_freshObj [a, c]
  rw [List.mem_cons, List.mem_singleton, not_or] at hba
  obtain ⟨x, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
  have hid := id_featForm ({.objForm a φ.box} : Multiset (SeqItem ObjLbl FeatLbl PropVar))
    {.rel .rBox a x} x φ
  have h1 : RLRhoDerives (.objForm a φ.box ::ₘ {.featForm x φ})
      ({SeqItem.sBoxAtom a x} : Multiset (SeqItem ObjLbl FeatLbl PropVar)) :=
    .boxL a x φ (multiset_swap2 _ _ ▸ hid)
  have h2 : RLRhoDerives
      (SeqItem.eAtom b c ::ₘ SeqItem.eAtom c a ::ₘ .objForm a φ.box ::ₘ {.featForm x φ})
      {.rel .iRel b x} :=
    .transE b c a (.curryS b a x h1)
  have h3 : RLRhoDerives
      (SeqItem.eAtom c a ::ₘ .objForm a φ.box ::ₘ {.featForm x φ}) {SeqItem.sBoxAtom c x} :=
    .uncurryS b c x (by simp [Sequent.objFresh_iff, hba.1, hba.2]) hba.2 h2
  have h4 : RLRhoDerives (SeqItem.eAtom c a ::ₘ {.objForm a φ.box}) {.objForm c φ.box} :=
    .boxR x c φ (by simp [Sequent.featFresh_iff])
      (multiset_rot3 (SeqItem.eAtom c a) (.objForm a φ.box) (.featForm x φ) ▸ h3)
  have h5 : RLRhoDerives (.featForm x φ.box ::ₘ {.objForm a φ.box})
      {SeqItem.sBlackDiaAtom x a} :=
    .swSdfi c a x φ.box (by simp [Sequent.objFresh_iff, hca]) hca h4
  exact .boxR x a φ.box (by simp [Sequent.featFresh_iff]) (.adjBlackDiaBoxInv x a h5)

/-- Explicit derivation of the modal symmetry axiom `{a : φ} ⊢ {a : ⊳⊳φ}` in $\mathbf{R.L}\rho$
using `rhdL`, `symE`, and `rhdR`. -/
theorem derives_rhdSymm [Infinite ObjLbl] [Infinite FeatLbl] (a : ObjLbl) (φ : Formula PropVar) :
    RLRhoDerives (FeatLbl := FeatLbl) {.objForm a φ} {.objForm a φ.rhd.rhd} := by
  obtain ⟨b, hba⟩ := exists_freshObj [a]
  rw [List.mem_singleton] at hba
  have hid := id_objForm ({.objForm b φ.rhd} : Multiset (SeqItem ObjLbl FeatLbl PropVar))
    {.rel .rRhd b a} a φ
  have h1 : RLRhoDerives (.objForm b φ.rhd ::ₘ {.objForm a φ})
      ({SeqItem.eAtom b a} : Multiset (SeqItem ObjLbl FeatLbl PropVar)) :=
    .rhdL b a φ (multiset_swap2 _ _ ▸ hid)
  exact .rhdR b a φ.rhd (by simp [Sequent.objFresh_iff, hba]) hba (.symE b a h1)

private theorem box_and_branch
    (a b : ObjLbl) (y : FeatLbl) (φ ψ χ : Formula PropVar)
    (hPrem : RLRhoDerives (.objForm a φ.box ::ₘ .objForm a ψ.box ::ₘ {.featForm y χ})
      ({.rel .rBox a y} : Multiset (SeqItem ObjLbl FeatLbl PropVar))) :
    RLRhoDerives (SeqItem.impRelXA (FeatLbl := FeatLbl) .rBlackDia b a ::ₘ
      {.objForm a (φ.box.and ψ.box)}) {.objForm b χ} :=
  .swDia2 (by simp) y b a χ (by simp [Sequent.featFresh_iff])
    (multiset_swap2 _ _ ▸ .adjBlackDiaBox a y (.andL a φ.box ψ.box hPrem))

private theorem derives_box_and [Infinite ObjLbl] [Infinite FeatLbl]
    (a : ObjLbl) (φ ψ : Formula PropVar) :
    RLRhoDerives (FeatLbl := FeatLbl)
      {.objForm a (φ.box.and ψ.box)} {.objForm a (φ.and ψ).box} := by
  obtain ⟨b, hba⟩ := exists_freshObj [a]
  rw [List.mem_singleton] at hba
  obtain ⟨y, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
  have hφ := box_and_branch a b y φ ψ φ (.boxL a y φ (multiset_rot3
    (SeqItem.objForm a φ.box) (.objForm a ψ.box) (.featForm y φ) ▸
      id_featForm (.objForm a φ.box ::ₘ {.objForm a ψ.box}) {.rel .rBox a y} y φ))
  have hψ : RLRhoDerives (SeqItem.impRelXA (FeatLbl := FeatLbl) .rBlackDia b a ::ₘ
      {.objForm a (φ.box.and ψ.box)}) {.objForm b ψ} := by
    refine box_and_branch a b y φ ψ ψ ?_
    rw [Multiset.cons_swap]
    exact .boxL a y ψ (multiset_rot3 (SeqItem.objForm a ψ.box) (.objForm a φ.box)
      (.featForm y ψ) ▸ id_featForm (.objForm a ψ.box ::ₘ {.objForm a φ.box})
        {.rel .rBox a y} y ψ)
  have hSw := RLRhoDerives.swDia1 (by simp) b a y (φ.and ψ)
    (by simp [Sequent.objFresh_iff, hba]) hba (RLRhoDerives.andR b φ ψ hφ hψ)
  exact .boxR y a (φ.and ψ) (by simp [Sequent.featFresh_iff]) (.adjBlackDiaBoxInv y a hSw)

private theorem dia_or_branch
    (x y : FeatLbl) (b : ObjLbl) (φ ψ χ : Formula PropVar)
    (hPrem : RLRhoDerives (.featForm x φ.dia ::ₘ .featForm x ψ.dia ::ₘ {.objForm b χ})
      ({.rel .rDia x b} : Multiset (SeqItem ObjLbl FeatLbl PropVar))) :
    RLRhoDerives (SeqItem.impRelAX (ObjLbl := ObjLbl) .rBlackBox y x ::ₘ
      {.featForm x (φ.dia.or ψ.dia)}) {.featForm y χ} :=
  .swBox1 (by simp) b y x χ (by simp [Sequent.objFresh_iff])
    (multiset_swap2 _ _ ▸ .adjDiaBlackBox x b (.orR x φ.dia ψ.dia hPrem))

private theorem derives_dia_or [Infinite ObjLbl] [Infinite FeatLbl]
    (a : ObjLbl) (φ ψ : Formula PropVar) :
    RLRhoDerives (FeatLbl := FeatLbl)
      {.objForm a (φ.or ψ).dia} {.objForm a (φ.dia.or ψ.dia)} := by
  obtain ⟨x, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
  obtain ⟨y, hyx⟩ := exists_freshFeat [x]
  rw [List.mem_singleton] at hyx
  obtain ⟨b, _⟩ := exists_freshObj (ObjLbl := ObjLbl) []
  have hφ := dia_or_branch x y b φ ψ φ (.diaR x b φ (multiset_rot3
    (SeqItem.featForm x φ.dia) (.featForm x ψ.dia) (.objForm b φ) ▸
      id_objForm (.featForm x φ.dia ::ₘ {.featForm x ψ.dia}) {.rel .rDia x b} b φ))
  have hψ : RLRhoDerives (SeqItem.impRelAX (ObjLbl := ObjLbl) .rBlackBox y x ::ₘ
      {.featForm x (φ.dia.or ψ.dia)}) {.featForm y ψ} := by
    refine dia_or_branch x y b φ ψ ψ ?_
    rw [Multiset.cons_swap]
    exact .diaR x b ψ (multiset_rot3 (SeqItem.featForm x ψ.dia) (.featForm x φ.dia)
      (.objForm b ψ) ▸ id_objForm (.featForm x ψ.dia ::ₘ {.featForm x φ.dia})
        {.rel .rDia x b} b ψ)
  have hSw := RLRhoDerives.swBox2 (by simp) y x b (φ.or ψ)
    (by simp [Sequent.featFresh_iff, hyx]) hyx (RLRhoDerives.orL y φ ψ hφ hψ)
  exact .swFeatObj x a (φ.or ψ).dia (φ.dia.or ψ.dia) (by simp [Sequent.featFresh_iff])
    (.diaL b x (φ.or ψ) (by simp [Sequent.objFresh_iff]) (.adjDiaBlackBoxInv b x hSw))

private theorem rhd_or_branch
    (a c : ObjLbl) (y : FeatLbl) (φ ψ χ : Formula PropVar) (hca : c ≠ a)
    (hPrem : RLRhoDerives (.objForm a φ.rhd ::ₘ .objForm a ψ.rhd ::ₘ {.objForm c χ})
      ({.rel .rRhd a c} : Multiset (SeqItem ObjLbl FeatLbl PropVar))) :
    RLRhoDerives (SeqItem.impRelAA (FeatLbl := FeatLbl) .rBlackRhd y a ::ₘ
      {.objForm a (φ.rhd.and ψ.rhd)}) {.featForm y χ} :=
  .swRhd2 (by simp) c a y χ (by simp [Sequent.objFresh_iff, hca]) hca
    (multiset_swap2 _ _ ▸ .adjRhdBlackRhd a c (.andL a φ.rhd ψ.rhd hPrem))

private theorem derives_rhd_or [Infinite ObjLbl] [Infinite FeatLbl]
    (a : ObjLbl) (φ ψ : Formula PropVar) :
    RLRhoDerives (FeatLbl := FeatLbl)
      {.objForm a (φ.rhd.and ψ.rhd)} {.objForm a (φ.or ψ).rhd} := by
  obtain ⟨c, hca⟩ := exists_freshObj [a]
  rw [List.mem_singleton] at hca
  obtain ⟨y, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
  have hφ := rhd_or_branch a c y φ ψ φ hca (.rhdL a c φ (multiset_rot3
    (SeqItem.objForm a φ.rhd) (.objForm a ψ.rhd) (.objForm c φ) ▸
      id_objForm (.objForm a φ.rhd ::ₘ {.objForm a ψ.rhd}) {.rel .rRhd a c} c φ))
  have hψ : RLRhoDerives (SeqItem.impRelAA (FeatLbl := FeatLbl) .rBlackRhd y a ::ₘ
      {.objForm a (φ.rhd.and ψ.rhd)}) {.featForm y ψ} := by
    refine rhd_or_branch a c y φ ψ ψ hca ?_
    rw [Multiset.cons_swap]
    exact .rhdL a c ψ (multiset_rot3 (SeqItem.objForm a ψ.rhd) (.objForm a φ.rhd)
      (.objForm c ψ) ▸ id_objForm (.objForm a ψ.rhd ::ₘ {.objForm a φ.rhd})
        {.rel .rRhd a c} c ψ)
  have hSw := RLRhoDerives.swRhd1 (by simp) y c a (φ.or ψ) (by simp [Sequent.featFresh_iff])
    (RLRhoDerives.orL y φ ψ hφ hψ)
  exact .rhdR c a (φ.or ψ) (by simp [Sequent.objFresh_iff, hca]) hca (.adjRhdBlackRhdInv c a hSw)

/-- Syntactic completeness of $\mathbf{R.L}\rho$ with respect to the axiomatic extension
$\mathbf{L}.\rho$ (`DerivesExt roughAxioms`) over infinite object and feature label types: every
$\mathbf{L}.\rho$-derivable sequent $\varphi \vdash \psi$ lifts to a derivation of
`{a : φ} ⊢ {a : ψ}` in $\mathbf{R.L}\rho$. -/
theorem complete_roughAxioms [Infinite ObjLbl] [Infinite FeatLbl]
    {φ ψ : Formula PropVar} (h : DerivesExt roughAxioms φ ψ) (a : ObjLbl) :
    RLRhoDerives (FeatLbl := FeatLbl) {.objForm a φ} {.objForm a ψ} := by
  rw [derivesExt_iff] at h
  induction h generalizing a with
  | id φ => exact id_objForm 0 0 a φ
  | bot_le φ =>
    obtain ⟨x, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
    exact .swFeatObj x a .bot φ (by simp [Sequent.featFresh_iff]) (.botR {.featForm x φ} 0 x)
  | le_top φ => exact .topR {.objForm a φ} 0 a
  | le_or_left φ ψ =>
    obtain ⟨x, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
    exact .swFeatObj x a φ (φ.or ψ) (by simp [Sequent.featFresh_iff])
      (.orR x φ ψ (id_featForm _ 0 x φ))
  | le_or_right φ ψ =>
    obtain ⟨x, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
    refine .swFeatObj x a ψ (φ.or ψ) (by simp [Sequent.featFresh_iff]) (.orR x φ ψ ?_)
    rw [Multiset.cons_swap]
    exact id_featForm _ 0 x ψ
  | and_le_left φ ψ => exact .andL a φ ψ (id_objForm _ 0 a φ)
  | and_le_right φ ψ =>
    refine .andL a φ ψ ?_
    rw [Multiset.cons_swap]
    exact id_objForm _ 0 a ψ
  | top_le_box_top =>
    obtain ⟨b, hba⟩ := exists_freshObj [a]
    rw [List.mem_singleton] at hba
    obtain ⟨x, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
    have hTop : RLRhoDerives
        (SeqItem.impRelXA (FeatLbl := FeatLbl) (PropVar := PropVar) .rBlackDia b a ::ₘ
          {.objForm a .top}) {.objForm b .top} := .topR _ 0 b
    exact .boxR x a .top (by simp [Sequent.featFresh_iff]) (.adjBlackDiaBoxInv x a
      (.swDia1 (by simp) b a x .top (by simp [Sequent.objFresh_iff, hba]) hba hTop))
  | dia_bot_le_bot =>
    obtain ⟨x, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
    obtain ⟨y, hyx⟩ := exists_freshFeat [x]
    rw [List.mem_singleton] at hyx
    obtain ⟨b, _⟩ := exists_freshObj (ObjLbl := ObjLbl) []
    have hBot : RLRhoDerives
        (SeqItem.impRelAX (ObjLbl := ObjLbl) (PropVar := PropVar) .rBlackBox y x ::ₘ
          {.featForm x .bot}) {.featForm y .bot} := .botR _ 0 y
    have hSw := RLRhoDerives.swBox2 (by simp) y x b .bot (by simp [Sequent.featFresh_iff, hyx])
      hyx hBot
    exact .swFeatObj x a (.dia .bot) .bot (by simp [Sequent.featFresh_iff])
      (.diaL b x .bot (by simp [Sequent.objFresh_iff]) (.adjDiaBlackBoxInv b x hSw))
  | top_le_rhd_bot =>
    obtain ⟨b, hba⟩ := exists_freshObj [a]
    rw [List.mem_singleton] at hba
    obtain ⟨y, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
    have hBot : RLRhoDerives
        (SeqItem.impRelAA (FeatLbl := FeatLbl) (PropVar := PropVar) .rBlackRhd y a ::ₘ
          {.objForm a .top}) {.featForm y .bot} := .botR _ 0 y
    exact .rhdR b a .bot (by simp [Sequent.objFresh_iff, hba]) hba (.adjRhdBlackRhdInv b a
      (.swRhd1 (by simp) y b a .bot (by simp [Sequent.featFresh_iff]) hBot))
  | box_and φ ψ => exact derives_box_and a φ ψ
  | dia_or φ ψ => exact derives_dia_or a φ ψ
  | rhd_or φ ψ => exact derives_rhd_or a φ ψ
  | extra hAx =>
    rcases hAx with ⟨ax, hax, χ, hEq⟩
    have h1 : _ = (ax.sequent χ).1 := congrArg Prod.fst hEq
    have h2 : _ = (ax.sequent χ).2 := congrArg Prod.snd hEq
    subst h1 h2
    rw [mem_roughAxioms_iff] at hax
    rcases hax with rfl | rfl | rfl
    · exact derives_boxRefl a χ
    · exact derives_boxTrans a χ
    · exact derives_rhdSymm a χ
  | trans _ _ ih₁ ih₂ => simpa using RLRhoDerives.cutObj a _ (ih₁ a) (ih₂ a)
  | subst p χ _ ih => simpa using (ih a).subst p χ
  | and_right _ _ ih₁ ih₂ => exact .andR a _ _ (ih₁ a) (ih₂ a)
  | or_left _ _ ih₁ ih₂ =>
    obtain ⟨b, _⟩ := exists_freshObj (ObjLbl := ObjLbl) []
    obtain ⟨x, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
    exact .swFeatObj x a _ _ (by simp [Sequent.featFresh_iff])
      (.orL x _ _ (RLRhoDerives.swObjFeat b x _ _ (by simp [Sequent.objFresh_iff]) (ih₁ b))
        (RLRhoDerives.swObjFeat b x _ _ (by simp [Sequent.objFresh_iff]) (ih₂ b)))
  | @box_mono φ₀ ψ₀ _ ih =>
    obtain ⟨b, _⟩ := exists_freshObj (ObjLbl := ObjLbl) []
    obtain ⟨x, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
    have hFeat := RLRhoDerives.swObjFeat b x φ₀ ψ₀ (by simp [Sequent.objFresh_iff]) (ih b)
    have hBoxL := RLRhoDerives.boxL a x φ₀ (.wkLeft (.objForm a φ₀.box)
      (multiset_swap2 (SeqItem.rel .rBox a x) (SeqItem.featForm x φ₀) ▸
        RLRhoDerives.wkRight (.rel .rBox a x) hFeat))
    exact .boxR x a ψ₀ (by simp [Sequent.featFresh_iff]) (multiset_swap2 _ _ ▸ hBoxL)
  | @dia_mono φ₀ ψ₀ _ ih =>
    obtain ⟨b, _⟩ := exists_freshObj (ObjLbl := ObjLbl) []
    obtain ⟨x, _⟩ := exists_freshFeat (FeatLbl := FeatLbl) []
    have hDiaR : RLRhoDerives (.objForm b φ₀ ::ₘ {.featForm x ψ₀.dia}) {.rel .rDia x b} := by
      have hW : RLRhoDerives (.featForm x ψ₀.dia ::ₘ {.objForm b φ₀})
          (.objForm b ψ₀ ::ₘ {.rel .rDia x b}) :=
        .wkLeft (.featForm x ψ₀.dia)
          (multiset_swap2 (SeqItem.rel .rDia x b) (SeqItem.objForm b ψ₀) ▸
            RLRhoDerives.wkRight (.rel .rDia x b) (ih b))
      exact multiset_swap2 (SeqItem.featForm x ψ₀.dia) (SeqItem.objForm b φ₀) ▸
        RLRhoDerives.diaR x b ψ₀ hW
    have hObj : RLRhoDerives {.objForm b φ₀.dia} {.objForm b ψ₀.dia} :=
      .swFeatObj x b φ₀.dia ψ₀.dia (by simp [Sequent.featFresh_iff])
        (.diaL b x φ₀ (by simp [Sequent.objFresh_iff]) hDiaR)
    exact .swFeatObj x a φ₀.dia ψ₀.dia (by simp [Sequent.featFresh_iff])
      (RLRhoDerives.swObjFeat b x φ₀.dia ψ₀.dia (by simp [Sequent.objFresh_iff]) hObj)
  | @rhd_anti φ₀ ψ₀ _ ih =>
    obtain ⟨b, hba⟩ := exists_freshObj [a]
    rw [List.mem_singleton] at hba
    have hRhdL := RLRhoDerives.rhdL a b ψ₀ (.wkLeft (.objForm a ψ₀.rhd)
      (multiset_swap2 (SeqItem.rel .rRhd a b) (SeqItem.objForm b ψ₀) ▸
        RLRhoDerives.wkRight (.rel .rRhd a b) (ih b)))
    exact .rhdR b a φ₀ (by simp [Sequent.objFresh_iff, hba]) hba (multiset_swap2 _ _ ▸ hRhdL)

/-- Dual feature-labelled syntactic completeness of $\mathbf{R.L}\rho$ for `DerivesExt roughAxioms`:
every $\mathbf{L}.\rho$-derivable sequent $\varphi \vdash \psi$ lifts to `{x :: ψ} ⊢ {x :: φ}` in
$\mathbf{R.L}\rho$. -/
theorem complete_roughAxioms_featForm [Infinite ObjLbl] [Infinite FeatLbl]
    {φ ψ : Formula PropVar} (h : DerivesExt roughAxioms φ ψ) (x : FeatLbl) :
    RLRhoDerives (ObjLbl := ObjLbl) {.featForm x ψ} {.featForm x φ} := by
  obtain ⟨a, _⟩ := exists_freshObj (ObjLbl := ObjLbl) []
  exact .swObjFeat a x φ ψ (by simp [Sequent.objFresh_iff]) (complete_roughAxioms h a)

/-- Specialization of syntactic completeness of $\mathbf{R.L}\rho$ to natural-number object and
feature labels `ℕ`. -/
theorem complete_roughAxioms_nat {φ ψ : Formula PropVar} (h : DerivesExt roughAxioms φ ψ)
    (a : ℕ) :
    RLRhoDerives (ObjLbl := ℕ) (FeatLbl := ℕ) {.objForm a φ} {.objForm a ψ} :=
  complete_roughAxioms h a

/-- Combined syntactic completeness and semantic soundness of $\mathbf{R.L}\rho$: over any infinite
object and feature label types, $\mathbf{R.L}\rho$ derives every theorem of $\mathbf{L}.\rho$
(`DerivesExt roughAxioms`) and every $\mathbf{R.L}\rho$-derivable formula sequent is valid on all
compatible rough formal contexts. -/
theorem derivesExt_roughAxioms_imp_and_validOnFrame {ObjLbl FeatLbl : Type u} [Infinite ObjLbl]
    [Infinite FeatLbl] {PropVar : Type w} (a : ObjLbl) (φ ψ : Formula PropVar) :
    (DerivesExt roughAxioms φ ψ →
      RLRhoDerives (FeatLbl := FeatLbl) {.objForm a φ} {.objForm a ψ}) ∧
      (RLRhoDerives (FeatLbl := FeatLbl) {.objForm a φ} {.objForm a ψ} →
        ∀ {A X : Type v} (G : CompatibleRoughContext A X),
          G.toEnrichedContext.ValidOnFrame φ ψ) :=
  ⟨fun h ↦ complete_roughAxioms h a, fun h _ _ G ↦ h.validOnFrame_of_derives_objForm G⟩

end RLRhoDerives

end Papers.arxiv_2401_10143
