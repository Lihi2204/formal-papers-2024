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
# Declarative Model Migration (Pullback Along GAT Morphisms)

This module formalizes model pullback / migration (`migrate_model`) from Section 4.3 of Lynch,
Brown, Fairbanks, and Patterson, *GATlab: Modeling and Programming with Generalized Algebraic
Theories* (`arXiv:2404.04837`, `main.tex:1010-1031`).

Given a valid GAT morphism `I : A → B` and a model `M` of `B`, precomposition with `I`'s
pushforward yields a sound model `migrateModel I ... M` of `A`. We prove:

* `migrateModel` preserves soundness of term typing and equational axioms;
* evaluation of terms and types in a migrated model coincides with evaluating pushed-forward
  terms and types in the target model (`migrateModel_evalTerm`, `migrateModel_evalType`);
* contravariant functoriality: identity and composition laws (`migrateModel_id`,
  `migrateModel_comp`).
-/

public section

namespace Papers.arxiv_2404_04837

universe u

/-- Pulled-back type membership predicate of a model `M` along a `TheoryMap` `I`
(`main.tex:1010-1015`). -/
@[expose] def migrateTypePred {I : TheoryMap} (M : GATModel.{u} I.codom)
    (c : String) (args : List M.Val) (v : M.Val) : Prop :=
  match I.dom.findTypeDecl c with
  | some td => M.evalType (bindEnv td.ctx args (fun _ ↦ v)) (I.typeMap c) v
  | none => M.typePred c args v

/-- Pulled-back term constructor interpretation of a model `M` along a `TheoryMap` `I`
(`main.tex:1010-1015`). -/
@[expose] def migrateTermFun {I : TheoryMap} (M : GATModel.{u} I.codom)
    (f : String) (args : List M.Val) : M.Val :=
  match I.dom.findTermDecl f with
  | some td => M.evalTerm (bindEnv td.ctx args (fun _ ↦ M.termFun "" [])) (I.termMap f)
  | none => M.termFun f args

private theorem evalTermRaw_migrate {I : TheoryMap} (hdom : I.dom.WellFormed)
    (hws : I.IsWellScoped) (M : GATModel.{u} I.codom)
    (ρ : String → M.Val) {t : TermExpr} (hok : t.ArityOk I.dom) :
    evalTermRaw (migrateTermFun M) ρ t = M.evalTerm ρ (I.pushTerm t) := by
  refine TermExpr.ind
    (P := fun t ↦ t.ArityOk I.dom →
      evalTermRaw (migrateTermFun M) ρ t = M.evalTerm ρ (I.pushTerm t)) ?_ ?_ t hok
  · intro x _; simp
  · intro f args ih hok_app
    rw [TermExpr.arityOk_app_iff] at hok_app
    rcases hok_app.1 with ⟨td, hfind, hlen⟩
    have hmem : td ∈ I.dom.termDecls := List.mem_of_find?_eq_some hfind
    have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
    have hnodup : td.ctx.names.Nodup :=
      (Context.wellFormed_iff I.dom td.ctx).mp (hdom.termDecl_ctx hmem) |>.1
    have hvars : ∀ x ∈ (I.termMap f).vars, x ∈ td.ctx.names := by
      rw [← hname]; exact (hws.term_ok hmem).1
    simp only [evalTermRaw_app, migrateTermFun, TheoryMap.pushTerm_app, hfind]
    rw [GATModel.evalTerm_subst]
    apply evalTermRaw_congr M.termFun
    intro x hx
    have hx_ctx := hvars x hx
    rcases List.mem_map.mp hx_ctx with ⟨e, he, rfl⟩
    rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
    rw [bindEnv_getElem hnodup (by simp [hlen]) i hi,
      substOfArgs_getElem hnodup (by simp [hlen]) i hi]
    simp only [List.getElem_map]
    exact ih (args[i]'(hlen.symm ▸ hi)) (List.getElem_mem _) (hok_app.2 _ (List.getElem_mem _))

private theorem evalTypeRaw_migrate {I : TheoryMap} (hdom : I.dom.WellFormed)
    (hws : I.IsWellScoped) (M : GATModel.{u} I.codom)
    (ρ : String → M.Val) {A : TypeExpr} (hok : A.ArityOk I.dom) (v : M.Val) :
    evalTypeRaw (migrateTypePred M) (migrateTermFun M) ρ A v ↔
      M.evalType ρ (I.pushType A) v := by
  rw [TypeExpr.arityOk_iff] at hok
  rcases hok.1 with ⟨td, hfind, hlen⟩
  have hmem : td ∈ I.dom.typeDecls := List.mem_of_find?_eq_some hfind
  have hname : td.name = A.head := by simpa [beq_iff_eq] using List.find?_some hfind
  have hnodup : td.ctx.names.Nodup :=
    (Context.wellFormed_iff I.dom td.ctx).mp (hdom.typeDecl_ctx hmem) |>.1
  have hvars : ∀ x ∈ (I.typeMap A.head).vars, x ∈ td.ctx.names := by
    rw [← hname]; exact (hws.type_ok hmem).1
  rw [evalTypeRaw_iff]
  dsimp only [migrateTypePred]
  rw [TheoryMap.pushType_eq, hfind]
  rw [GATModel.evalType_subst]
  apply evalTypeRaw_congr M.typePred M.termFun
  intro x hx
  have hx_ctx := hvars x hx
  rcases List.mem_map.mp hx_ctx with ⟨e, he, rfl⟩
  rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  rw [bindEnv_getElem hnodup (by simp [hlen]) i hi,
    substOfArgs_getElem hnodup (by simp [hlen]) i hi]
  simp only [List.getElem_map]
  exact evalTermRaw_migrate hdom hws M ρ (hok.2 _ (List.getElem_mem _))

private theorem evalCtxRaw_migrate {I : TheoryMap} (hdom : I.dom.WellFormed)
    (hws : I.IsWellScoped) (M : GATModel.{u} I.codom)
    {Γ : Context} (hΓ : Γ.WellFormed I.dom) (ρ : String → M.Val) :
    evalCtxRaw (migrateTypePred M) (migrateTermFun M) Γ ρ ↔
      M.evalCtx (I.pushCtx Γ) ρ := by
  rw [evalCtxRaw_iff, GATModel.evalCtx_iff]
  constructor
  · intro h i hi
    have hi' : i < Γ.length := by simpa using hi
    have hok := ((Context.wellFormed_iff I.dom Γ).mp hΓ |>.2 i hi').arityOk hdom.hasUniqueNames
    simpa [TheoryMap.pushCtx_getElem] using (evalTypeRaw_migrate hdom hws M ρ hok _).mp (h i hi')
  · intro h i hi
    have hok := ((Context.wellFormed_iff I.dom Γ).mp hΓ |>.2 i hi).arityOk hdom.hasUniqueNames
    have hi' : i < (I.pushCtx Γ).length := by simpa using hi
    exact (evalTypeRaw_migrate hdom hws M ρ hok _).mpr
      (by simpa [TheoryMap.pushCtx_getElem] using h i hi')

/-- Declarative model migration / pullback (`migrate_model`, `main.tex:1010-1031`):
a valid GAT morphism `I : A → B` pulls back any model `M` of `B` to a sound model of `A`. -/
@[expose] def migrateModel (I : TheoryMap) (hdom : I.dom.WellFormed) (hcodom : I.codom.WellFormed)
    (hI : I.IsValid) (M : GATModel.{u} I.codom) : GATModel.{u} I.dom where
  Val := M.Val
  typePred := migrateTypePred M
  termFun := migrateTermFun M
  term_sound td hmem ρ hρ := by
    have hws := hI.isWellScoped
    have hwf_ctx := hdom.termDecl_ctx hmem
    have hnodup : td.ctx.names.Nodup := (Context.wellFormed_iff I.dom td.ctx).mp hwf_ctx |>.1
    have hret_ok := (hdom.termDecl_retTy hmem).arityOk hdom.hasUniqueNames
    have hctxM : M.evalCtx (I.pushCtx td.ctx) ρ :=
      (evalCtxRaw_migrate hdom hws M hwf_ctx ρ).mp hρ
    have hfind := GAT.findTermDecl_eq_some_of_mem hdom.hasUniqueNames hmem
    have hvars := (hws.term_ok hmem).1
    have hval_eq : migrateTermFun M td.name (td.ctx.map (fun e ↦ ρ e.name)) =
        M.evalTerm ρ (I.termMap td.name) := by
      simp only [migrateTermFun, hfind]
      apply evalTermRaw_congr M.termFun
      intro x hx
      rcases List.mem_map.mp (hvars x hx) with ⟨e, he, rfl⟩
      rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
      rw [bindEnv_getElem hnodup (by simp) i hi]
      simp
    rw [hval_eq]
    exact (evalTypeRaw_migrate hdom hws M ρ hret_ok _).mpr
      ((M.sound hcodom (by simpa using hnodup) hctxM).1 (hI.isWellTyped.term_hasType hmem))
  eq_sound eqd hmem ρ hρ := by
    have hws := hI.isWellScoped
    have heqd := (GAT.wellFormed_iff I.dom).mp hdom |>.2.2.2 eqd hmem
    have hnodup : eqd.ctx.names.Nodup := (Context.wellFormed_iff I.dom eqd.ctx).mp heqd.1 |>.1
    have hctxM : M.evalCtx (I.pushCtx eqd.ctx) ρ :=
      (evalCtxRaw_migrate hdom hws M heqd.1 ρ).mp hρ
    rw [evalTermRaw_migrate hdom hws M ρ heqd.2.2.2.2.1.arityOk,
      evalTermRaw_migrate hdom hws M ρ heqd.2.2.2.2.2.arityOk]
    exact M.sound_eq hcodom (by simpa using hnodup) hctxM
      ((TheoryMap.preservesEq_iff I).mp hI.preservesEq eqd hmem)

/-- Term evaluation in a migrated model equals evaluating the pushed-forward term in the target
model (`main.tex:1010-1015`). -/
theorem migrateModel_evalTerm (I : TheoryMap) (hdom : I.dom.WellFormed)
    (hcodom : I.codom.WellFormed) (hI : I.IsValid) (M : GATModel.{u} I.codom)
    (ρ : String → M.Val) {t : TermExpr} (hok : t.ArityOk I.dom) :
    (migrateModel I hdom hcodom hI M).evalTerm ρ t = M.evalTerm ρ (I.pushTerm t) :=
  evalTermRaw_migrate hdom hI.isWellScoped M ρ hok

/-- Type evaluation in a migrated model equals evaluating the pushed-forward type in the target
model (`main.tex:1010-1015`). -/
theorem migrateModel_evalType (I : TheoryMap) (hdom : I.dom.WellFormed)
    (hcodom : I.codom.WellFormed) (hI : I.IsValid) (M : GATModel.{u} I.codom)
    (ρ : String → M.Val) {A : TypeExpr} (hok : A.ArityOk I.dom) (v : M.Val) :
    (migrateModel I hdom hcodom hI M).evalType ρ A v ↔ M.evalType ρ (I.pushType A) v :=
  evalTypeRaw_migrate hdom hI.isWellScoped M ρ hok v

/-- Contravariant identity law for model migration (`main.tex:1002`, `main.tex:1013-1015`):
migrating a model along `IdTheoryMap` preserves all term and type evaluations. -/
theorem migrateModel_id {T : GAT} (hT : T.WellFormed) (M : GATModel.{u} T)
    (ρ : String → M.Val) :
    (∀ t, t.ArityOk T →
      (migrateModel (IdTheoryMap.mk T).toTheoryMap hT hT
        (IdTheoryMap.isValid hT) M).evalTerm ρ t = M.evalTerm ρ t) ∧
    (∀ A v, A.ArityOk T →
      ((migrateModel (IdTheoryMap.mk T).toTheoryMap hT hT
        (IdTheoryMap.isValid hT) M).evalType ρ A v ↔ M.evalType ρ A v)) := by
  refine ⟨fun t hok ↦ ?_, fun A v hok ↦ ?_⟩
  · rw [migrateModel_evalTerm (IdTheoryMap.mk T).toTheoryMap hT hT
      (IdTheoryMap.isValid hT) M ρ hok, IdTheoryMap.pushTerm_eq hT hok]
  · rw [migrateModel_evalType (IdTheoryMap.mk T).toTheoryMap hT hT
      (IdTheoryMap.isValid hT) M ρ hok v, IdTheoryMap.pushType_eq hT hok]

/-- Contravariant composition law for model migration (`main.tex:1013-1015`):
migrating along `F.comp G` coincides with migrating first along `G` and then along `F`. -/
theorem migrateModel_comp {A B C : GAT}
    (hA : A.WellFormed) (hB : B.WellFormed) (hC : C.WellFormed)
    (Ftype : String → TypeExpr) (Fterm : String → TermExpr)
    (Gtype : String → TypeExpr) (Gterm : String → TermExpr)
    (hF : (TheoryMap.mk A B Ftype Fterm).IsValid)
    (hG : (TheoryMap.mk B C Gtype Gterm).IsValid)
    (M : GATModel.{u} C) (ρ : String → M.Val) :
    let F : TheoryMap := ⟨A, B, Ftype, Fterm⟩
    let G : TheoryMap := ⟨B, C, Gtype, Gterm⟩
    let hFG := hF.comp hA hB hC rfl hG
    let MG : GATModel.{u} B := migrateModel G hB hC hG M
    (∀ t, t.ArityOk A →
      (migrateModel (F.comp G) hA hC hFG M).evalTerm ρ t =
        (migrateModel F hA hB hF MG).evalTerm ρ t) ∧
    (∀ ty v, ty.ArityOk A →
      ((migrateModel (F.comp G) hA hC hFG M).evalType ρ ty v ↔
        (migrateModel F hA hB hF MG).evalType ρ ty v)) := by
  intro F G hFG MG
  refine ⟨fun t hok ↦ ?_, fun ty v hok ↦ ?_⟩
  · rw [migrateModel_evalTerm (F.comp G) hA hC hFG M ρ hok,
      migrateModel_evalTerm F hA hB hF MG ρ hok,
      migrateModel_evalTerm G hB hC hG M ρ (F.pushTerm_arityOk hF.isWellScoped hok),
      TheoryMap.pushTerm_comp hA rfl hF.isWellScoped hG.isWellScoped hok]
  · rw [migrateModel_evalType (F.comp G) hA hC hFG M ρ hok v,
      migrateModel_evalType F hA hB hF MG ρ hok v,
      migrateModel_evalType G hB hC hG M ρ (F.pushType_arityOk hF.isWellScoped hok) v,
      TheoryMap.pushType_comp hA rfl hF.isWellScoped hG.isWellScoped hok]

end Papers.arxiv_2404_04837
