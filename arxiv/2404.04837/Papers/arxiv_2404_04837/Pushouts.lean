module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Lynch, Kris Brown, James Fairbanks,
   Evan Patterson, "GATlab: Modeling and Programming with Generalized Algebraic Theories",
   arXiv:2404.04837, https://arxiv.org/abs/2404.04837, DOI:
   https://doi.org/10.46298/entics.14666. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04837.Morphisms

/-!
# Compositional Theory Construction via Pushouts and Renaming

This module formalizes Section 4.3's compositional theory-construction mechanism via pushouts of
simple/inclusion theory morphisms (`main.tex:1064-1086`).

When the span to be pushed out consists of `SimpleTheoryMap` or `InclTheoryMap` morphisms,
GATlab computes the pushout by renaming component theories so their shared overlap matches the
apex theory `A`, and then taking the union of declarations (`main.tex:1077-1085`). We formalize:

* syntactic constructor renaming (`TermExpr.rename`, `TypeExpr.rename`, `Context.rename`,
  `GAT.rename`);
* compatible inclusion spans (`CompatibleSpan A B C`) and the union pushout `unionPushout B C`;
* well-formedness of `unionPushout B C` (`unionPushout_wellFormed`) and validity of its
  canonical inclusions `inl` and `inr`;
* the full categorical pushout universal property in `WellFormedGAT` (`unionPushout_universal`):
  for any cocone `p : B ⟶ D`, `q : C ⟶ D` agreeing on `A`, there exists a unique valid morphism
  `u : unionPushout B C ⟶ D` with `inl ≫ u = p` and `inr ≫ u = q`.
-/

public section

namespace Papers.arxiv_2404_04837

open CategoryTheory

/-! ### Syntactic Constructor Renaming -/

/-- Rename all term constructors inside a `TermExpr` by `ρTm` (`main.tex:1077-1084`). -/
@[expose] def TermExpr.rename (ρTm : String → String) : TermExpr → TermExpr
  | .var x => .var x
  | .app f args => .app (ρTm f) (args.map (TermExpr.rename ρTm))

@[simp]
theorem TermExpr.rename_var (ρTm : String → String) (x : String) :
    TermExpr.rename ρTm (.var x) = .var x := by
  simp [TermExpr.rename]

@[simp]
theorem TermExpr.rename_app (ρTm : String → String) (f : String) (args : List TermExpr) :
    TermExpr.rename ρTm (.app f args) = .app (ρTm f) (args.map (TermExpr.rename ρTm)) := by
  simp [TermExpr.rename]

/-- Rename the head type constructor by `ρTy` and term constructors inside arguments by `ρTm`. -/
@[expose] def TypeExpr.rename (ρTy ρTm : String → String) (A : TypeExpr) : TypeExpr :=
  ⟨ρTy A.head, A.args.map (TermExpr.rename ρTm)⟩

@[simp]
theorem TypeExpr.rename_mk (ρTy ρTm : String → String) (head : String) (args : List TermExpr) :
    TypeExpr.rename ρTy ρTm ⟨head, args⟩ = ⟨ρTy head, args.map (TermExpr.rename ρTm)⟩ := rfl

/-- Rename all type and term constructors inside a context. -/
@[expose] def Context.rename (ρTy ρTm : String → String) (Γ : Context) : Context :=
  Γ.map (fun e ↦ ⟨e.name, e.ty.rename ρTy ρTm⟩)

@[simp]
theorem Context.rename_nil (ρTy ρTm : String → String) :
    Context.rename ρTy ρTm [] = [] := rfl

@[simp]
theorem Context.rename_cons (ρTy ρTm : String → String) (e : CtxEntry) (Γ : Context) :
    Context.rename ρTy ρTm (e :: Γ) =
      ⟨e.name, e.ty.rename ρTy ρTm⟩ :: Context.rename ρTy ρTm Γ := rfl

/-- Rename all type and term constructors of a GAT (`main.tex:1077-1084`). -/
@[expose] def GAT.rename (ρTy ρTm : String → String) (T : GAT) : GAT where
  typeDecls := T.typeDecls.map (fun d ↦ ⟨ρTy d.name, d.ctx.rename ρTy ρTm⟩)
  termDecls := T.termDecls.map (fun d ↦ ⟨ρTm d.name, d.ctx.rename ρTy ρTm, d.retTy.rename ρTy ρTm⟩)
  eqDecls := T.eqDecls.map (fun e ↦
    ⟨e.name, e.ctx.rename ρTy ρTm, e.lhs.rename ρTm, e.rhs.rename ρTm, e.ty.rename ρTy ρTm⟩)

@[simp]
theorem GAT.rename_typeDecls (ρTy ρTm : String → String) (T : GAT) :
    (T.rename ρTy ρTm).typeDecls =
      T.typeDecls.map (fun d ↦ ⟨ρTy d.name, d.ctx.rename ρTy ρTm⟩) := rfl

@[simp]
theorem GAT.rename_termDecls (ρTy ρTm : String → String) (T : GAT) :
    (T.rename ρTy ρTm).termDecls =
      T.termDecls.map (fun d ↦ ⟨ρTm d.name, d.ctx.rename ρTy ρTm, d.retTy.rename ρTy ρTm⟩) := rfl

@[simp]
theorem GAT.rename_eqDecls (ρTy ρTm : String → String) (T : GAT) :
    (T.rename ρTy ρTm).eqDecls =
      T.eqDecls.map (fun e ↦
        ⟨e.name, e.ctx.rename ρTy ρTm, e.lhs.rename ρTm, e.rhs.rename ρTm,
          e.ty.rename ρTy ρTm⟩) := rfl

/-- Constructor equation for `GAT.rename` on `GAT.mk`. -/
theorem GAT.rename_mk (ρTy ρTm : String → String) (tys : List TypeDecl)
    (tms : List TermDecl) (eqs : List EqDecl) :
    (GAT.mk tys tms eqs).rename ρTy ρTm =
      ⟨tys.map (fun d ↦ ⟨ρTy d.name, d.ctx.rename ρTy ρTm⟩),
       tms.map (fun d ↦ ⟨ρTm d.name, d.ctx.rename ρTy ρTm, d.retTy.rename ρTy ρTm⟩),
       eqs.map (fun e ↦
         ⟨e.name, e.ctx.rename ρTy ρTm, e.lhs.rename ρTm, e.rhs.rename ρTm,
           e.ty.rename ρTy ρTm⟩)⟩ := rfl

/-! ### Union Pushout of a Compatible Inclusion Span (§4.3, `main.tex:1077-1086`) -/

/-- A span `B ← A → C` of well-formed GAT inclusions whose shared constructor names lie
precisely in `A` (`main.tex:1077-1084`). -/
structure CompatibleSpan (A B C : GAT) : Prop where
  /-- Apex theory `A` is well-formed. -/
  wfA : A.WellFormed
  /-- Left leg theory `B` is well-formed. -/
  wfB : B.WellFormed
  /-- Right leg theory `C` is well-formed. -/
  wfC : C.WellFormed
  /-- `A ↪ B` is a valid inclusion. -/
  inclAB : (InclTheoryMap.mk A B).checkValid = true
  /-- `A ↪ C` is a valid inclusion. -/
  inclAC : (InclTheoryMap.mk A C).checkValid = true
  /-- Every shared type-constructor name between `B` and `C` already lies in `A` and agrees. -/
  overlapType :
    ∀ dB ∈ B.typeDecls, ∀ dC ∈ C.typeDecls, dB.name = dC.name → dB ∈ A.typeDecls ∧ dB = dC
  /-- Every shared term-constructor name between `B` and `C` already lies in `A` and agrees. -/
  overlapTerm :
    ∀ dB ∈ B.termDecls, ∀ dC ∈ C.termDecls, dB.name = dC.name → dB ∈ A.termDecls ∧ dB = dC

/-- Union pushout of two compatible GATs `B` and `C` (`main.tex:1081-1084`):
appends declarations of `C` whose constructor names do not already appear in `B`, and takes the
union of equational axioms. -/
@[expose] def unionPushout (B C : GAT) : GAT where
  typeDecls :=
    B.typeDecls ++ C.typeDecls.filter (fun d ↦ !B.typeDecls.any (fun d' ↦ d'.name == d.name))
  termDecls :=
    B.termDecls ++ C.termDecls.filter (fun d ↦ !B.termDecls.any (fun d' ↦ d'.name == d.name))
  eqDecls := B.eqDecls ++ C.eqDecls

@[simp]
theorem unionPushout_typeDecls (B C : GAT) :
    (unionPushout B C).typeDecls =
      B.typeDecls ++ C.typeDecls.filter (fun d ↦ !B.typeDecls.any (fun d' ↦ d'.name == d.name)) :=
  rfl

@[simp]
theorem unionPushout_termDecls (B C : GAT) :
    (unionPushout B C).termDecls =
      B.termDecls ++ C.termDecls.filter (fun d ↦ !B.termDecls.any (fun d' ↦ d'.name == d.name)) :=
  rfl

@[simp]
theorem unionPushout_eqDecls (B C : GAT) :
    (unionPushout B C).eqDecls = B.eqDecls ++ C.eqDecls := rfl

/-- Constructor equation for `unionPushout` on `GAT.mk`. -/
theorem unionPushout_mk (tys₁ tys₂ : List TypeDecl) (tms₁ tms₂ : List TermDecl)
    (eqs₁ eqs₂ : List EqDecl) :
    unionPushout ⟨tys₁, tms₁, eqs₁⟩ ⟨tys₂, tms₂, eqs₂⟩ =
      ⟨tys₁ ++ tys₂.filter (fun d ↦ !tys₁.any (fun d' ↦ d'.name == d.name)),
       tms₁ ++ tms₂.filter (fun d ↦ !tms₁.any (fun d' ↦ d'.name == d.name)),
       eqs₁ ++ eqs₂⟩ := rfl

/-- Membership of type declarations in `unionPushout B C` under `CompatibleSpan A B C`. -/
theorem mem_unionPushout_typeDecls_iff {A B C : GAT} (h : CompatibleSpan A B C) (d : TypeDecl) :
    d ∈ (unionPushout B C).typeDecls ↔ d ∈ B.typeDecls ∨ d ∈ C.typeDecls := by
  simp only [unionPushout, List.mem_append, List.mem_filter, Bool.not_eq_true',
    List.any_eq_false, beq_iff_eq]
  constructor
  · rintro (hB | ⟨hC, _⟩)
    · exact Or.inl hB
    · exact Or.inr hC
  · rintro (hB | hC)
    · exact Or.inl hB
    · by_cases hex : ∃ dB ∈ B.typeDecls, dB.name = d.name
      · rcases hex with ⟨dB, hdB, hname⟩
        have ⟨_, heq⟩ := h.overlapType dB hdB d hC hname
        exact Or.inl (heq ▸ hdB)
      · push Not at hex
        exact Or.inr ⟨hC, fun dB hdB ↦ hex dB hdB⟩

/-- Membership of term declarations in `unionPushout B C` under `CompatibleSpan A B C`. -/
theorem mem_unionPushout_termDecls_iff {A B C : GAT} (h : CompatibleSpan A B C) (d : TermDecl) :
    d ∈ (unionPushout B C).termDecls ↔ d ∈ B.termDecls ∨ d ∈ C.termDecls := by
  simp only [unionPushout, List.mem_append, List.mem_filter, Bool.not_eq_true',
    List.any_eq_false, beq_iff_eq]
  constructor
  · rintro (hB | ⟨hC, _⟩)
    · exact Or.inl hB
    · exact Or.inr hC
  · rintro (hB | hC)
    · exact Or.inl hB
    · by_cases hex : ∃ dB ∈ B.termDecls, dB.name = d.name
      · rcases hex with ⟨dB, hdB, hname⟩
        have ⟨_, heq⟩ := h.overlapTerm dB hdB d hC hname
        exact Or.inl (heq ▸ hdB)
      · push Not at hex
        exact Or.inr ⟨hC, fun dB hdB ↦ hex dB hdB⟩

private theorem unionPushout_hasUniqueNames {A B C : GAT} (h : CompatibleSpan A B C) :
    (unionPushout B C).HasUniqueNames := by
  have hBuniq := (GAT.hasUniqueNames_iff B).mp h.wfB.hasUniqueNames
  have hCuniq := (GAT.hasUniqueNames_iff C).mp h.wfC.hasUniqueNames
  rw [GAT.hasUniqueNames_iff]
  refine ⟨?_, ?_⟩
  · simp only [unionPushout, List.map_append]
    rw [List.nodup_append]
    refine ⟨hBuniq.1, ?_, ?_⟩
    · have hsub : List.Sublist
          ((C.typeDecls.filter (fun d ↦ !B.typeDecls.any (fun d' ↦ d'.name == d.name))).map
            TypeDecl.name)
          (C.typeDecls.map TypeDecl.name) :=
        (List.filter_sublist).map TypeDecl.name
      exact hCuniq.1.sublist hsub
    · intro x hxB y hyC heq
      subst heq
      rcases List.mem_map.mp hxB with ⟨dB, hdB, rfl⟩
      rcases List.mem_map.mp hyC with ⟨dC, hdC, hname⟩
      simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hdC
      exact hdC.2 dB hdB hname.symm
  · simp only [unionPushout, List.map_append]
    rw [List.nodup_append]
    refine ⟨hBuniq.2, ?_, ?_⟩
    · have hsub : List.Sublist
          ((C.termDecls.filter (fun d ↦ !B.termDecls.any (fun d' ↦ d'.name == d.name))).map
            TermDecl.name)
          (C.termDecls.map TermDecl.name) :=
        (List.filter_sublist).map TermDecl.name
      exact hCuniq.2.sublist hsub
    · intro x hxB y hyC heq
      subst heq
      rcases List.mem_map.mp hxB with ⟨dB, hdB, rfl⟩
      rcases List.mem_map.mp hyC with ⟨dC, hdC, hname⟩
      simp only [List.mem_filter, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hdC
      exact hdC.2 dB hdB hname.symm

private theorem termExpr_arityOk_mono {T₁ T₂ : GAT}
    (hT₂ : T₂.HasUniqueNames)
    (hsub : ∀ d ∈ T₁.termDecls, d ∈ T₂.termDecls)
    {t : TermExpr} (hok : t.ArityOk T₁) : t.ArityOk T₂ := by
  refine TermExpr.ind (P := fun t ↦ t.ArityOk T₁ → t.ArityOk T₂) ?_ ?_ t hok
  · intro _ _; exact TermExpr.arityOk_var T₂ _
  · intro f args ih hok_app
    rw [TermExpr.arityOk_app_iff] at hok_app ⊢
    rcases hok_app.1 with ⟨td, hfind, hlen⟩
    have hmem : td ∈ T₁.termDecls := List.mem_of_find?_eq_some hfind
    have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
    refine ⟨⟨td, by rw [← hname]; exact GAT.findTermDecl_eq_some_of_mem hT₂ (hsub td hmem), hlen⟩,
      fun a ha ↦ ih a ha (hok_app.2 a ha)⟩

private theorem typeExpr_wellScoped_mono {T₁ T₂ : GAT}
    (hT₂ : T₂.HasUniqueNames)
    (hty : ∀ d ∈ T₁.typeDecls, d ∈ T₂.typeDecls)
    (htm : ∀ d ∈ T₁.termDecls, d ∈ T₂.termDecls)
    {seen : List String} {A : TypeExpr} (hws : A.WellScoped T₁ seen) :
    A.WellScoped T₂ seen := by
  rw [TypeExpr.wellScoped_iff] at hws ⊢
  rcases hws with ⟨⟨td, hmem, hhd, hlen⟩, hargs, hvars⟩
  exact ⟨⟨td, hty td hmem, hhd, hlen⟩,
    fun a ha ↦ termExpr_arityOk_mono hT₂ htm (hargs a ha), hvars⟩

private theorem context_wellFormed_mono {T₁ T₂ : GAT}
    (hT₂ : T₂.HasUniqueNames)
    (hty : ∀ d ∈ T₁.typeDecls, d ∈ T₂.typeDecls)
    (htm : ∀ d ∈ T₁.termDecls, d ∈ T₂.termDecls)
    {Γ : Context} (hΓ : Γ.WellFormed T₁) : Γ.WellFormed T₂ := by
  rw [Context.wellFormed_iff] at hΓ ⊢
  exact ⟨hΓ.1, fun i hi ↦ typeExpr_wellScoped_mono hT₂ hty htm (hΓ.2 i hi)⟩

private theorem wellSortedTerm_mono {T₁ T₂ : GAT}
    (hT₂ : T₂.HasUniqueNames) (htm : ∀ d ∈ T₁.termDecls, d ∈ T₂.termDecls)
    {Γ : Context} {t : TermExpr} {s : String} (ht : WellSortedTerm T₁ Γ t s) :
    WellSortedTerm T₂ Γ t s := by
  induction ht with
  | var h => exact WellSortedTerm.var h
  | @app f td args hfind hlen _ ih =>
    have hmem : td ∈ T₁.termDecls := List.mem_of_find?_eq_some hfind
    have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
    refine WellSortedTerm.app ?_ hlen ih
    rw [← hname]
    exact GAT.findTermDecl_eq_some_of_mem hT₂ (htm td hmem)

/-- The union pushout of any compatible inclusion span is a well-formed GAT
(`main.tex:1081-1084`). -/
theorem unionPushout_wellFormed {A B C : GAT} (h : CompatibleSpan A B C) :
    (unionPushout B C).WellFormed := by
  have hPuniq := unionPushout_hasUniqueNames h
  have hB := (GAT.wellFormed_iff B).mp h.wfB
  have hC := (GAT.wellFormed_iff C).mp h.wfC
  have hBty : ∀ d ∈ B.typeDecls, d ∈ (unionPushout B C).typeDecls :=
    fun d hd ↦ (mem_unionPushout_typeDecls_iff h d).mpr (Or.inl hd)
  have hCty : ∀ d ∈ C.typeDecls, d ∈ (unionPushout B C).typeDecls :=
    fun d hd ↦ (mem_unionPushout_typeDecls_iff h d).mpr (Or.inr hd)
  have hBtm : ∀ d ∈ B.termDecls, d ∈ (unionPushout B C).termDecls :=
    fun d hd ↦ (mem_unionPushout_termDecls_iff h d).mpr (Or.inl hd)
  have hCtm : ∀ d ∈ C.termDecls, d ∈ (unionPushout B C).termDecls :=
    fun d hd ↦ (mem_unionPushout_termDecls_iff h d).mpr (Or.inr hd)
  rw [GAT.wellFormed_iff]
  refine ⟨hPuniq, ?_, ?_, ?_⟩
  · intro td hmem
    rcases (mem_unionPushout_typeDecls_iff h td).mp hmem with hmemB | hmemC
    · exact context_wellFormed_mono hPuniq hBty hBtm (hB.2.1 td hmemB)
    · exact context_wellFormed_mono hPuniq hCty hCtm (hC.2.1 td hmemC)
  · intro td hmem
    rcases (mem_unionPushout_termDecls_iff h td).mp hmem with hmemB | hmemC
    · exact ⟨context_wellFormed_mono hPuniq hBty hBtm (hB.2.2.1 td hmemB).1,
        typeExpr_wellScoped_mono hPuniq hBty hBtm (hB.2.2.1 td hmemB).2⟩
    · exact ⟨context_wellFormed_mono hPuniq hCty hCtm (hC.2.2.1 td hmemC).1,
        typeExpr_wellScoped_mono hPuniq hCty hCtm (hC.2.2.1 td hmemC).2⟩
  · intro eqd hmem
    simp only [unionPushout, List.mem_append] at hmem
    rcases hmem with hmemB | hmemC
    · have he := hB.2.2.2 eqd hmemB
      exact ⟨context_wellFormed_mono hPuniq hBty hBtm he.1,
        typeExpr_wellScoped_mono hPuniq hBty hBtm he.2.1,
        he.2.2.1, he.2.2.2.1,
        wellSortedTerm_mono hPuniq hBtm he.2.2.2.2.1,
        wellSortedTerm_mono hPuniq hBtm he.2.2.2.2.2⟩
    · have he := hC.2.2.2 eqd hmemC
      exact ⟨context_wellFormed_mono hPuniq hCty hCtm he.1,
        typeExpr_wellScoped_mono hPuniq hCty hCtm he.2.1,
        he.2.2.1, he.2.2.2.1,
        wellSortedTerm_mono hPuniq hCtm he.2.2.2.2.1,
        wellSortedTerm_mono hPuniq hCtm he.2.2.2.2.2⟩

/-- The left canonical inclusion `B ↪ unionPushout B C` is a valid `InclTheoryMap`. -/
theorem unionPushout_inl_checkValid {A B C : GAT} (h : CompatibleSpan A B C) :
    (InclTheoryMap.mk B (unionPushout B C)).checkValid = true := by
  rw [InclTheoryMap.checkValid_eq_true_iff]
  refine ⟨fun d hd ↦ (mem_unionPushout_typeDecls_iff h d).mpr (Or.inl hd),
    fun d hd ↦ (mem_unionPushout_termDecls_iff h d).mpr (Or.inl hd),
    fun e he ↦ List.mem_append_left _ he⟩

/-- The right canonical inclusion `C ↪ unionPushout B C` is a valid `InclTheoryMap`. -/
theorem unionPushout_inr_checkValid {A B C : GAT} (h : CompatibleSpan A B C) :
    (InclTheoryMap.mk C (unionPushout B C)).checkValid = true := by
  rw [InclTheoryMap.checkValid_eq_true_iff]
  refine ⟨fun d hd ↦ (mem_unionPushout_typeDecls_iff h d).mpr (Or.inr hd),
    fun d hd ↦ (mem_unionPushout_termDecls_iff h d).mpr (Or.inr hd),
    fun e he ↦ List.mem_append_right _ he⟩

private theorem incl_comp_apply_type {X Y Z : WellFormedGAT}
    (hinc : (InclTheoryMap.mk X.gat Y.gat).checkValid = true)
    (F : Y ⟶ Z) {td : TypeDecl} (hmem : td ∈ X.gat.typeDecls) :
    let ι : X ⟶ Y := GATHom.ofValid (InclTheoryMap.mk X.gat Y.gat).toTheoryMap rfl rfl
      (InclTheoryMap.checkValid_sound X.wf Y.wf hinc)
    (ι ≫ F).typeMap td.name = F.typeMap td.name := by
  intro ι
  have hfindX := GAT.findTypeDecl_eq_some_of_mem X.wf.hasUniqueNames hmem
  have hsub := (InclTheoryMap.checkValid_eq_true_iff _).mp hinc
  have hfindY := GAT.findTypeDecl_eq_some_of_mem Y.wf.hasUniqueNames (hsub.1 td hmem)
  rw [GATHom.comp_typeMap]
  simp only [hfindX, Option.isSome_some, ↓reduceIte]
  have hι : ι.typeMap td.name = ⟨td.name, td.ctx.map (fun e ↦ .var e.name)⟩ :=
    (GATHom.ofValid_typeMap _ _ _ _ _).trans (by simp [hfindX])
  rw [hι, TheoryMap.pushType_eq, GATHom.toTheoryMap_dom, hfindY]
  dsimp only
  have hmap : (td.ctx.map (fun e ↦ TermExpr.var e.name)).map F.toTheoryMap.pushTerm =
      td.ctx.map (fun e ↦ TermExpr.var e.name) := by
    rw [List.map_map]; apply List.map_congr_left; intro e _; simp
  have hsub_id : substOfArgs td.ctx (td.ctx.map (fun e ↦ .var e.name)) = TermExpr.var := by
    funext x; exact substOfArgs_generic td.ctx x
  rw [hmap, hsub_id, TypeExpr.subst_id]
  rfl

private theorem incl_comp_apply_term {X Y Z : WellFormedGAT}
    (hinc : (InclTheoryMap.mk X.gat Y.gat).checkValid = true)
    (F : Y ⟶ Z) {td : TermDecl} (hmem : td ∈ X.gat.termDecls) :
    let ι : X ⟶ Y := GATHom.ofValid (InclTheoryMap.mk X.gat Y.gat).toTheoryMap rfl rfl
      (InclTheoryMap.checkValid_sound X.wf Y.wf hinc)
    (ι ≫ F).termMap td.name = F.termMap td.name := by
  intro ι
  have hfindX := GAT.findTermDecl_eq_some_of_mem X.wf.hasUniqueNames hmem
  have hsub := (InclTheoryMap.checkValid_eq_true_iff _).mp hinc
  have hfindY := GAT.findTermDecl_eq_some_of_mem Y.wf.hasUniqueNames (hsub.2.1 td hmem)
  rw [GATHom.comp_termMap]
  simp only [hfindX, Option.isSome_some, ↓reduceIte]
  have hι : ι.termMap td.name = .app td.name (td.ctx.map (fun e ↦ .var e.name)) :=
    (GATHom.ofValid_termMap _ _ _ _ _).trans (by simp [hfindX])
  rw [hι, TheoryMap.pushTerm_app, GATHom.toTheoryMap_dom, hfindY]
  dsimp only
  have hmap : (td.ctx.map (fun e ↦ TermExpr.var e.name)).map F.toTheoryMap.pushTerm =
      td.ctx.map (fun e ↦ TermExpr.var e.name) := by
    rw [List.map_map]; apply List.map_congr_left; intro e _; simp
  have hsub_id : substOfArgs td.ctx (td.ctx.map (fun e ↦ .var e.name)) = TermExpr.var := by
    funext x; exact substOfArgs_generic td.ctx x
  rw [hmap, hsub_id, TermExpr.subst_id]
  rfl

/-- Full categorical pushout universal property of `unionPushout B C` in `WellFormedGAT`
(`main.tex:1064-1086`): for any compatible inclusion span `B ← A → C`, the square
`f ≫ inl = g ≫ inr` commutes and every cocone `(p : B ⟶ D, q : C ⟶ D)` with `f ≫ p = g ≫ q`
factors uniquely through `unionPushout B C`. -/
theorem unionPushout_universal {A B C : GAT} (h : CompatibleSpan A B C) :
    let Awf : WellFormedGAT := ⟨A, h.wfA⟩
    let Bwf : WellFormedGAT := ⟨B, h.wfB⟩
    let Cwf : WellFormedGAT := ⟨C, h.wfC⟩
    let Pwf : WellFormedGAT := ⟨unionPushout B C, unionPushout_wellFormed h⟩
    let f : Awf ⟶ Bwf := GATHom.ofValid (InclTheoryMap.mk A B).toTheoryMap rfl rfl
      (InclTheoryMap.checkValid_sound h.wfA h.wfB h.inclAB)
    let g : Awf ⟶ Cwf := GATHom.ofValid (InclTheoryMap.mk A C).toTheoryMap rfl rfl
      (InclTheoryMap.checkValid_sound h.wfA h.wfC h.inclAC)
    let inl : Bwf ⟶ Pwf := GATHom.ofValid (InclTheoryMap.mk B (unionPushout B C)).toTheoryMap
      rfl rfl (InclTheoryMap.checkValid_sound h.wfB Pwf.wf (unionPushout_inl_checkValid h))
    let inr : Cwf ⟶ Pwf := GATHom.ofValid (InclTheoryMap.mk C (unionPushout B C)).toTheoryMap
      rfl rfl (InclTheoryMap.checkValid_sound h.wfC Pwf.wf (unionPushout_inr_checkValid h))
    (f ≫ inl = g ≫ inr) ∧
    ∀ (D : WellFormedGAT) (p : Bwf ⟶ D) (q : Cwf ⟶ D),
      f ≫ p = g ≫ q → ∃! u : Pwf ⟶ D, inl ≫ u = p ∧ inr ≫ u = q := by
  intro Awf Bwf Cwf Pwf f g inl inr
  have hsubAB := h.inclAB
  have hsubAC := h.inclAC
  have hsubBP := unionPushout_inl_checkValid h
  have hsubCP := unionPushout_inr_checkValid h
  have hcomm : f ≫ inl = g ≫ inr := by
    apply GATHom.ext
    · funext c
      cases hfindA : A.findTypeDecl c with
      | none =>
        rw [(f ≫ inl).typeMap_outside c hfindA, (g ≫ inr).typeMap_outside c hfindA]
      | some td =>
        have hmemA : td ∈ A.typeDecls := List.mem_of_find?_eq_some hfindA
        have hname : td.name = c := by simpa [beq_iff_eq] using List.find?_some hfindA
        rw [← hname, incl_comp_apply_type hsubAB inl hmemA, incl_comp_apply_type hsubAC inr hmemA]
        have hAB := (InclTheoryMap.checkValid_eq_true_iff _).mp hsubAB
        have hAC := (InclTheoryMap.checkValid_eq_true_iff _).mp hsubAC
        have hfindB := GAT.findTypeDecl_eq_some_of_mem h.wfB.hasUniqueNames (hAB.1 td hmemA)
        have hfindC := GAT.findTypeDecl_eq_some_of_mem h.wfC.hasUniqueNames (hAC.1 td hmemA)
        refine (GATHom.ofValid_typeMap _ _ _ _ _).trans ?_
        refine Eq.trans ?_ (GATHom.ofValid_typeMap _ _ _ _ _).symm
        simp [Bwf, Cwf, hfindB, hfindC]
    · funext name
      cases hfindA : A.findTermDecl name with
      | none =>
        rw [(f ≫ inl).termMap_outside name hfindA, (g ≫ inr).termMap_outside name hfindA]
      | some td =>
        have hmemA : td ∈ A.termDecls := List.mem_of_find?_eq_some hfindA
        have hname : td.name = name := by simpa [beq_iff_eq] using List.find?_some hfindA
        rw [← hname, incl_comp_apply_term hsubAB inl hmemA, incl_comp_apply_term hsubAC inr hmemA]
        have hAB := (InclTheoryMap.checkValid_eq_true_iff _).mp hsubAB
        have hAC := (InclTheoryMap.checkValid_eq_true_iff _).mp hsubAC
        have hfindB := GAT.findTermDecl_eq_some_of_mem h.wfB.hasUniqueNames (hAB.2.1 td hmemA)
        have hfindC := GAT.findTermDecl_eq_some_of_mem h.wfC.hasUniqueNames (hAC.2.1 td hmemA)
        refine (GATHom.ofValid_termMap _ _ _ _ _).trans ?_
        refine Eq.trans ?_ (GATHom.ofValid_termMap _ _ _ _ _).symm
        simp [Bwf, Cwf, hfindB, hfindC]
  refine ⟨hcomm, fun D p q hpq ↦ ?_⟩
  let uType : String → TypeExpr := fun c ↦
    if (B.findTypeDecl c).isSome then p.typeMap c else q.typeMap c
  let uTerm : String → TermExpr := fun k ↦
    if (B.findTermDecl k).isSome then p.termMap k else q.termMap k
  let U : TheoryMap := ⟨Pwf.gat, D.gat, uType, uTerm⟩
  have huTypeB : ∀ td ∈ B.typeDecls, U.typeMap td.name = p.typeMap td.name := by
    intro td hmem
    simp [U, uType, GAT.findTypeDecl_eq_some_of_mem h.wfB.hasUniqueNames hmem]
  have huTermB : ∀ td ∈ B.termDecls, U.termMap td.name = p.termMap td.name := by
    intro td hmem
    simp [U, uTerm, GAT.findTermDecl_eq_some_of_mem h.wfB.hasUniqueNames hmem]
  have huTypeC : ∀ td ∈ C.typeDecls, U.typeMap td.name = q.typeMap td.name := by
    intro td hmemC
    simp only [U, uType]
    cases hfindB : B.findTypeDecl td.name with
    | none => simp
    | some tdB =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hmemB : tdB ∈ B.typeDecls := List.mem_of_find?_eq_some hfindB
      have hnameB : tdB.name = td.name := by simpa [beq_iff_eq] using List.find?_some hfindB
      have ⟨hmemA, heq⟩ := h.overlapType tdB hmemB td hmemC hnameB
      have hfpq := congrArg (fun (m : Awf ⟶ D) ↦ m.typeMap tdB.name) hpq
      rw [incl_comp_apply_type hsubAB p hmemA, incl_comp_apply_type hsubAC q hmemA, heq] at hfpq
      exact hfpq
  have huTermC : ∀ td ∈ C.termDecls, U.termMap td.name = q.termMap td.name := by
    intro td hmemC
    simp only [U, uTerm]
    cases hfindB : B.findTermDecl td.name with
    | none => simp
    | some tdB =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hmemB : tdB ∈ B.termDecls := List.mem_of_find?_eq_some hfindB
      have hnameB : tdB.name = td.name := by simpa [beq_iff_eq] using List.find?_some hfindB
      have ⟨hmemA, heq⟩ := h.overlapTerm tdB hmemB td hmemC hnameB
      have hfpq := congrArg (fun (m : Awf ⟶ D) ↦ m.termMap tdB.name) hpq
      rw [incl_comp_apply_term hsubAB p hmemA, incl_comp_apply_term hsubAC q hmemA, heq] at hfpq
      exact hfpq
  have hpushTermB : ∀ {t : TermExpr}, t.ArityOk B → U.pushTerm t = p.toTheoryMap.pushTerm t := by
    intro t hok
    refine TermExpr.ind
      (P := fun t ↦ t.ArityOk B → U.pushTerm t = p.toTheoryMap.pushTerm t) ?_ ?_ t hok
    · intro x _; simp
    · intro k args ih hok_app
      rw [TermExpr.arityOk_app_iff] at hok_app
      rcases hok_app.1 with ⟨td, hfindB, _⟩
      have hmemB : td ∈ B.termDecls := List.mem_of_find?_eq_some hfindB
      have hname : td.name = k := by simpa [beq_iff_eq] using List.find?_some hfindB
      have hfindP : Pwf.gat.findTermDecl k = some td := by
        rw [← hname]
        exact GAT.findTermDecl_eq_some_of_mem Pwf.wf.hasUniqueNames
          ((mem_unionPushout_termDecls_iff h td).mpr (Or.inl hmemB))
      simp only [TheoryMap.pushTerm_app, U, hfindP, show p.toTheoryMap.dom = B from rfl, hfindB]
      have htm := huTermB td hmemB
      rw [hname] at htm
      simp only [U] at htm
      rw [htm]
      congr 2
      apply List.map_congr_left
      intro a ha
      exact ih a ha (hok_app.2 a ha)
  have hpushTermC : ∀ {t : TermExpr}, t.ArityOk C → U.pushTerm t = q.toTheoryMap.pushTerm t := by
    intro t hok
    refine TermExpr.ind
      (P := fun t ↦ t.ArityOk C → U.pushTerm t = q.toTheoryMap.pushTerm t) ?_ ?_ t hok
    · intro x _; simp
    · intro k args ih hok_app
      rw [TermExpr.arityOk_app_iff] at hok_app
      rcases hok_app.1 with ⟨td, hfindC, _⟩
      have hmemC : td ∈ C.termDecls := List.mem_of_find?_eq_some hfindC
      have hname : td.name = k := by simpa [beq_iff_eq] using List.find?_some hfindC
      have hfindP : Pwf.gat.findTermDecl k = some td := by
        rw [← hname]
        exact GAT.findTermDecl_eq_some_of_mem Pwf.wf.hasUniqueNames
          ((mem_unionPushout_termDecls_iff h td).mpr (Or.inr hmemC))
      simp only [TheoryMap.pushTerm_app, U, hfindP, show q.toTheoryMap.dom = C from rfl, hfindC]
      have htm := huTermC td hmemC
      rw [hname] at htm
      simp only [U] at htm
      rw [htm]
      congr 2
      apply List.map_congr_left
      intro a ha
      exact ih a ha (hok_app.2 a ha)
  have hpushTypeB :
      ∀ {A' : TypeExpr}, A'.ArityOk B → U.pushType A' = p.toTheoryMap.pushType A' := by
    intro A' hok
    rw [TypeExpr.arityOk_iff] at hok
    rcases hok.1 with ⟨td, hfindB, _⟩
    have hmemB : td ∈ B.typeDecls := List.mem_of_find?_eq_some hfindB
    have hname : td.name = A'.head := by simpa [beq_iff_eq] using List.find?_some hfindB
    have hfindP : Pwf.gat.findTypeDecl A'.head = some td := by
      rw [← hname]
      exact GAT.findTypeDecl_eq_some_of_mem Pwf.wf.hasUniqueNames
        ((mem_unionPushout_typeDecls_iff h td).mpr (Or.inl hmemB))
    simp only [TheoryMap.pushType_eq, U, hfindP, show p.toTheoryMap.dom = B from rfl, hfindB]
    have hty := huTypeB td hmemB
    rw [hname] at hty
    simp only [U] at hty
    rw [hty]
    congr 2
    apply List.map_congr_left
    intro a ha
    exact hpushTermB (hok.2 a ha)
  have hpushTypeC :
      ∀ {A' : TypeExpr}, A'.ArityOk C → U.pushType A' = q.toTheoryMap.pushType A' := by
    intro A' hok
    rw [TypeExpr.arityOk_iff] at hok
    rcases hok.1 with ⟨td, hfindC, _⟩
    have hmemC : td ∈ C.typeDecls := List.mem_of_find?_eq_some hfindC
    have hname : td.name = A'.head := by simpa [beq_iff_eq] using List.find?_some hfindC
    have hfindP : Pwf.gat.findTypeDecl A'.head = some td := by
      rw [← hname]
      exact GAT.findTypeDecl_eq_some_of_mem Pwf.wf.hasUniqueNames
        ((mem_unionPushout_typeDecls_iff h td).mpr (Or.inr hmemC))
    simp only [TheoryMap.pushType_eq, U, hfindP, show q.toTheoryMap.dom = C from rfl, hfindC]
    have hty := huTypeC td hmemC
    rw [hname] at hty
    simp only [U] at hty
    rw [hty]
    congr 2
    apply List.map_congr_left
    intro a ha
    exact hpushTermC (hok.2 a ha)
  have hpushCtxB : ∀ {Γ : Context}, Γ.WellFormed B → U.pushCtx Γ = p.toTheoryMap.pushCtx Γ := by
    intro Γ hΓ
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [TheoryMap.pushCtx_getElem]
    have hi : i < Γ.length := by simpa using h1
    have hok := ((Context.wellFormed_iff B Γ).mp hΓ |>.2 i hi).arityOk h.wfB.hasUniqueNames
    congr 1
    exact hpushTypeB hok
  have hpushCtxC : ∀ {Γ : Context}, Γ.WellFormed C → U.pushCtx Γ = q.toTheoryMap.pushCtx Γ := by
    intro Γ hΓ
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [TheoryMap.pushCtx_getElem]
    have hi : i < Γ.length := by simpa using h1
    have hok := ((Context.wellFormed_iff C Γ).mp hΓ |>.2 i hi).arityOk h.wfC.hasUniqueNames
    congr 1
    exact hpushTypeC hok
  have hUvalid : U.IsValid := by
    have hUws : U.IsWellScoped := by
      rw [TheoryMap.isWellScoped_iff]
      refine ⟨fun td hmem ↦ ?_, fun td hmem ↦ ?_⟩
      · rcases (mem_unionPushout_typeDecls_iff h td).mp hmem with hB | hC
        · rw [huTypeB td hB]; exact p.valid.isWellScoped.type_ok hB
        · rw [huTypeC td hC]; exact q.valid.isWellScoped.type_ok hC
      · rcases (mem_unionPushout_termDecls_iff h td).mp hmem with hB | hC
        · rw [huTermB td hB]; exact p.valid.isWellScoped.term_ok hB
        · rw [huTermC td hC]; exact q.valid.isWellScoped.term_ok hC
    rw [TheoryMap.isValid_iff, TheoryMap.isWellTyped_iff, TheoryMap.preservesEq_iff]
    refine ⟨⟨hUws, fun td hmem ↦ ?_⟩, fun eqd hmem ↦ ?_⟩
    · rcases (mem_unionPushout_termDecls_iff h td).mp hmem with hB | hC
      · rw [huTermB td hB, hpushCtxB (h.wfB.termDecl_ctx hB),
          hpushTypeB ((h.wfB.termDecl_retTy hB).arityOk h.wfB.hasUniqueNames)]
        exact p.valid.isWellTyped.term_hasType hB
      · rw [huTermC td hC, hpushCtxC (h.wfC.termDecl_ctx hC),
          hpushTypeC ((h.wfC.termDecl_retTy hC).arityOk h.wfC.hasUniqueNames)]
        exact q.valid.isWellTyped.term_hasType hC
    · simp only [U, Pwf, unionPushout, List.mem_append] at hmem
      rcases hmem with hB | hC
      · have he := (GAT.wellFormed_iff B).mp h.wfB |>.2.2.2 eqd hB
        rw [hpushCtxB he.1, hpushTermB he.2.2.2.2.1.arityOk, hpushTermB he.2.2.2.2.2.arityOk]
        exact (TheoryMap.preservesEq_iff _).mp p.valid.preservesEq eqd hB
      · have he := (GAT.wellFormed_iff C).mp h.wfC |>.2.2.2 eqd hC
        rw [hpushCtxC he.1, hpushTermC he.2.2.2.2.1.arityOk, hpushTermC he.2.2.2.2.2.arityOk]
        exact (TheoryMap.preservesEq_iff _).mp q.valid.preservesEq eqd hC
  let u : Pwf ⟶ D := GATHom.ofValid U rfl rfl hUvalid
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · apply GATHom.ext
    · funext c
      cases hfindB : B.findTypeDecl c with
      | none => rw [(inl ≫ u).typeMap_outside c hfindB, p.typeMap_outside c hfindB]
      | some td =>
        have hmemB : td ∈ B.typeDecls := List.mem_of_find?_eq_some hfindB
        have hname : td.name = c := by simpa [beq_iff_eq] using List.find?_some hfindB
        rw [← hname, incl_comp_apply_type hsubBP u hmemB]
        have hfindP := GAT.findTypeDecl_eq_some_of_mem Pwf.wf.hasUniqueNames
          ((mem_unionPushout_typeDecls_iff h td).mpr (Or.inl hmemB))
        simp only [u, GATHom.ofValid_typeMap, hfindP, Option.isSome_some, ↓reduceIte]
        exact huTypeB td hmemB
    · funext k
      cases hfindB : B.findTermDecl k with
      | none => rw [(inl ≫ u).termMap_outside k hfindB, p.termMap_outside k hfindB]
      | some td =>
        have hmemB : td ∈ B.termDecls := List.mem_of_find?_eq_some hfindB
        have hname : td.name = k := by simpa [beq_iff_eq] using List.find?_some hfindB
        rw [← hname, incl_comp_apply_term hsubBP u hmemB]
        have hfindP := GAT.findTermDecl_eq_some_of_mem Pwf.wf.hasUniqueNames
          ((mem_unionPushout_termDecls_iff h td).mpr (Or.inl hmemB))
        simp only [u, GATHom.ofValid_termMap, hfindP, Option.isSome_some, ↓reduceIte]
        exact huTermB td hmemB
  · apply GATHom.ext
    · funext c
      cases hfindC : C.findTypeDecl c with
      | none => rw [(inr ≫ u).typeMap_outside c hfindC, q.typeMap_outside c hfindC]
      | some td =>
        have hmemC : td ∈ C.typeDecls := List.mem_of_find?_eq_some hfindC
        have hname : td.name = c := by simpa [beq_iff_eq] using List.find?_some hfindC
        rw [← hname, incl_comp_apply_type hsubCP u hmemC]
        have hfindP := GAT.findTypeDecl_eq_some_of_mem Pwf.wf.hasUniqueNames
          ((mem_unionPushout_typeDecls_iff h td).mpr (Or.inr hmemC))
        simp only [u, GATHom.ofValid_typeMap, hfindP, Option.isSome_some, ↓reduceIte]
        exact huTypeC td hmemC
    · funext k
      cases hfindC : C.findTermDecl k with
      | none => rw [(inr ≫ u).termMap_outside k hfindC, q.termMap_outside k hfindC]
      | some td =>
        have hmemC : td ∈ C.termDecls := List.mem_of_find?_eq_some hfindC
        have hname : td.name = k := by simpa [beq_iff_eq] using List.find?_some hfindC
        rw [← hname, incl_comp_apply_term hsubCP u hmemC]
        have hfindP := GAT.findTermDecl_eq_some_of_mem Pwf.wf.hasUniqueNames
          ((mem_unionPushout_termDecls_iff h td).mpr (Or.inr hmemC))
        simp only [u, GATHom.ofValid_termMap, hfindP, Option.isSome_some, ↓reduceIte]
        exact huTermC td hmemC
  · intro v ⟨hvl, hvr⟩
    apply GATHom.ext
    · funext c
      cases hfindP : Pwf.gat.findTypeDecl c with
      | none => rw [v.typeMap_outside c hfindP, u.typeMap_outside c hfindP]
      | some td =>
        have hmemP : td ∈ Pwf.gat.typeDecls := List.mem_of_find?_eq_some hfindP
        have hname : td.name = c := by simpa [beq_iff_eq] using List.find?_some hfindP
        rw [← hname]
        have hfindP' : Pwf.gat.findTypeDecl td.name = some td := hname ▸ hfindP
        simp only [u, GATHom.ofValid_typeMap, hfindP', Option.isSome_some, ↓reduceIte]
        rcases (mem_unionPushout_typeDecls_iff h td).mp hmemP with hB | hC
        · rw [huTypeB td hB, ← incl_comp_apply_type (X := Bwf) hsubBP v hB, hvl]
        · rw [huTypeC td hC, ← incl_comp_apply_type (X := Cwf) hsubCP v hC, hvr]
    · funext k
      cases hfindP : Pwf.gat.findTermDecl k with
      | none => rw [v.termMap_outside k hfindP, u.termMap_outside k hfindP]
      | some td =>
        have hmemP : td ∈ Pwf.gat.termDecls := List.mem_of_find?_eq_some hfindP
        have hname : td.name = k := by simpa [beq_iff_eq] using List.find?_some hfindP
        rw [← hname]
        have hfindP' : Pwf.gat.findTermDecl td.name = some td := hname ▸ hfindP
        simp only [u, GATHom.ofValid_termMap, hfindP', Option.isSome_some, ↓reduceIte]
        rcases (mem_unionPushout_termDecls_iff h td).mp hmemP with hB | hC
        · rw [huTermB td hB, ← incl_comp_apply_term (X := Bwf) hsubBP v hB, hvl]
        · rw [huTermC td hC, ← incl_comp_apply_term (X := Cwf) hsubCP v hC, hvr]

end Papers.arxiv_2404_04837
