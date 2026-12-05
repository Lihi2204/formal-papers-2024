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

public import Papers.arxiv_2404_04837.Migration
public import Papers.arxiv_2404_04837.Theories
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Opposites

/-!
# Concrete Morphisms, Hierarchy Separations, Refutations, and Declarative Migrations

This module formalizes every concrete GAT morphism, pushforward evaluation, hierarchy-separation
witness, invalid-morphism refutation, and declarative model migration from Section 4 of Lynch,
Brown, Fairbanks, and Patterson, *GATlab: Modeling and Programming with Generalized Algebraic
Theories* (`arXiv:2404.04837`, `main.tex:834-1059`):

* **Concrete valid morphisms and pushforward computations**: `plusMSimple` / `plusM` and `timesM`
  (`ThMonoid → ThArith`, `main.tex:834-865`), `catToPreorder` (`ThCategory → ThPreorder`,
  `main.tex:970-975`), `opMonoid` (`ThMonoid → ThMonoid`, `main.tex:989-995`), and `opCat`
  (`ThCategory → ThCategory`, `main.tex:1025-1031`), together with involutivity of `opMonoid` and
  `opCat` in `WellFormedGAT`.
* **Strictness of the 4-class morphism hierarchy** (`main.tex:980-995`): `catToPreorder` is a
  valid `SimpleTheoryMap` not representable as an `InclTheoryMap`, and `opMonoid` is a valid
  `TheoryMap` not representable as a `SimpleTheoryMap`.
* **Refutations of invalid morphisms** (`main.tex:876-905`): `bad1` is well-typed but fails
  validity-preservation (refuted semantically via `GATModel.sound_eq` on `natArithModel`), while
  `bad2` fails well-typedness.
* **Declarative model migrations** (`main.tex:1010-1031`): migrating `intArithModel` along
  `plusM`/`timesM` recovers `(ℤ, 0, +)` / `(ℤ, 1, *)`; migrating `monoidToGATModel M` along
  `opMonoid` recovers `MulOpposite`; migrating `preorderToGATModel P` along `catToPreorder`
  recovers `Preorder.smallCategory P`; migrating `smallCatToGATModel C` along `opCat` recovers
  `Cᵒᵖ`; and `IndexedCategoryModel.toGATModel` bridges Section 3's indexed models to Section 4.
-/

public section

namespace Papers.arxiv_2404_04837

open CategoryTheory

universe u

/-! ### `PlusM`, `TimesM`, `Bad₁`, and `Bad₂` (§4.1, `main.tex:834-905`) -/

/-- `PlusM` as a `SimpleTheoryMap` from `ThMonoid` to `ThArith`
(`main.tex:834-838`, `main.tex:982-984`). -/
@[expose] def plusMSimple : SimpleTheoryMap where
  dom := thMonoid
  codom := thArith
  typeMap c := if c == "default" then "N" else c
  termMap f :=
    if f == "mul" then "add"
    else if f == "e" then "Z"
    else f

/-- `PlusM` as a `TheoryMap` (`main.tex:834-838`). -/
@[expose] def plusM : TheoryMap :=
  plusMSimple.toTheoryMap

/-- `PlusM` passes the decidable `SimpleTheoryMap.checkValid` checker. -/
theorem plusMSimple_checkValid : plusMSimple.checkValid = true := by
  rw [SimpleTheoryMap.checkValid_eq_true_iff, SimpleTheoryMap.checkWellTyped_eq_true_iff]
  refine ⟨⟨fun td hd ↦ ?_, fun td hd ↦ ?_⟩, fun eqd heqd ↦ ?_⟩
  · simp only [plusMSimple, thMonoid_typeDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl
    exact ⟨⟨"N", []⟩, by simp [plusMSimple], rfl⟩
  · simp only [plusMSimple, thMonoid_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine ⟨⟨"add", [⟨"x", ⟨"N", []⟩⟩, ⟨"y", ⟨"N", []⟩⟩], ⟨"N", []⟩⟩, by simp [plusMSimple],
        rfl, fun p hp ↦ ?_, by simp [plusMSimple]⟩
      have hp' : p = (⟨"x", ⟨"N", []⟩⟩, ⟨"x", ⟨"N", []⟩⟩) ∨
          p = (⟨"y", ⟨"N", []⟩⟩, ⟨"y", ⟨"N", []⟩⟩) := by simpa [plusMSimple] using hp
      rcases hp' with rfl | rfl <;> simp
    · exact ⟨⟨"Z", [], ⟨"N", []⟩⟩, by simp [plusMSimple], rfl,
        fun p hp ↦ by simp at hp, by simp [plusMSimple]⟩
  · simp only [plusMSimple, thMonoid_eqDecls, List.mem_cons, List.not_mem_nil, or_false] at heqd
    rcases heqd with rfl | rfl | rfl
    · refine ⟨⟨"add_assoc", [⟨"x", ⟨"N", []⟩⟩, ⟨"y", ⟨"N", []⟩⟩, ⟨"z", ⟨"N", []⟩⟩],
          .app "add" [.app "add" [.var "x", .var "y"], .var "z"],
          .app "add" [.var "x", .app "add" [.var "y", .var "z"]], ⟨"N", []⟩⟩,
        by simp [plusMSimple], rfl, fun p hp ↦ ?_, by simp [plusMSimple], by simp [plusMSimple]⟩
      have hp' : p = (⟨"x", ⟨"N", []⟩⟩, ⟨"x", ⟨"N", []⟩⟩) ∨
          p = (⟨"y", ⟨"N", []⟩⟩, ⟨"y", ⟨"N", []⟩⟩) ∨
          p = (⟨"z", ⟨"N", []⟩⟩, ⟨"z", ⟨"N", []⟩⟩) := by simpa [plusMSimple] using hp
      rcases hp' with rfl | rfl | rfl <;> simp
    · refine ⟨⟨"add_zero_left", [⟨"x", ⟨"N", []⟩⟩],
          .app "add" [.app "Z" [], .var "x"], .var "x", ⟨"N", []⟩⟩,
        by simp [plusMSimple], rfl, fun p hp ↦ ?_, by simp [plusMSimple], by simp [plusMSimple]⟩
      have hp' : p = (⟨"x", ⟨"N", []⟩⟩, ⟨"x", ⟨"N", []⟩⟩) := by simpa [plusMSimple] using hp
      rcases hp' with rfl; simp
    · refine ⟨⟨"add_zero_right", [⟨"x", ⟨"N", []⟩⟩],
          .app "add" [.var "x", .app "Z" []], .var "x", ⟨"N", []⟩⟩,
        by simp [plusMSimple], rfl, fun p hp ↦ ?_, by simp [plusMSimple], by simp [plusMSimple]⟩
      have hp' : p = (⟨"x", ⟨"N", []⟩⟩, ⟨"x", ⟨"N", []⟩⟩) := by simpa [plusMSimple] using hp
      rcases hp' with rfl; simp

/-- `PlusM : ThMonoid → ThArith` is a valid GAT morphism (`main.tex:834-838`). -/
theorem plusM_isValid : plusM.IsValid :=
  SimpleTheoryMap.checkValid_sound thMonoid_wellFormed thArith_wellFormed plusMSimple_checkValid

/-- Concrete pushforward computation (`main.tex:861-865`):
`PlusM(e() ⋅ x ⋅ e() ⊣ [x]) = Z() + x + Z() ⊣ [x::ℕ]`. -/
theorem plusM_pushforward_example :
    plusM.pushTerm (.app "mul" [.app "mul" [.app "e" [], .var "x"], .app "e" []]) =
      .app "add" [.app "add" [.app "Z" [], .var "x"], .app "Z" []] ∧
    plusM.pushCtx [⟨"x", ⟨"default", []⟩⟩] = [⟨"x", ⟨"N", []⟩⟩] := by
  simp [plusM, plusMSimple]

/-- `TimesM : ThMonoid → ThArith` (`default ↦ ℕ`, `x⋅y ↦ x*y`, `e() ↦ S(Z())`,
`main.tex:843-848`). -/
@[expose] def timesM : TheoryMap where
  dom := thMonoid
  codom := thArith
  typeMap _ := ⟨"N", []⟩
  termMap f :=
    if f == "mul" then .app "mul" [.var "x", .var "y"]
    else if f == "e" then .app "S" [.app "Z" []]
    else .app f []

/-- `TimesM : ThMonoid → ThArith` is a valid GAT morphism (`main.tex:843-848`). -/
theorem timesM_isValid : timesM.IsValid := by
  have hws : timesM.IsWellScoped := by
    rw [TheoryMap.isWellScoped_iff]
    refine ⟨fun td hmem ↦ ?_, fun td hmem ↦ ?_⟩
    · simp only [timesM, thMonoid_typeDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      refine ⟨fun x hx ↦ by simp [timesM] at hx, ?_⟩
      rw [TypeExpr.arityOk_iff]
      exact ⟨⟨⟨"N", []⟩, by simp [timesM], by simp [timesM]⟩,
        fun a ha ↦ by simp [timesM] at ha⟩
    · simp only [timesM, thMonoid_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨fun x hx ↦ by simpa [timesM] using hx, ?_⟩
        exact checkTermArity_sound (by decide)
      · refine ⟨fun x hx ↦ by simp [timesM] at hx, ?_⟩
        exact checkTermArity_sound (by decide)
  rw [TheoryMap.isValid_iff, TheoryMap.isWellTyped_iff, TheoryMap.preservesEq_iff]
  refine ⟨⟨hws, fun td hmem ↦ ?_⟩, fun eqd hmem ↦ ?_⟩
  · simp only [timesM, thMonoid_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp only [timesM, TheoryMap.pushCtx_cons, TheoryMap.pushCtx_nil, TheoryMap.pushType_eq,
        thMonoid_findTypeDecl_default, TypeExpr.subst_mk, List.map_nil]
      simpa using HasType.app thArith_findTermDecl_mul (args := [.var "x", .var "y"]) rfl
        (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi2 : i = 0 ∨ i = 1 := by omega
          rcases hi2 with rfl | rfl <;> exact HasType.var (by simp))
    · simp only [timesM, TheoryMap.pushCtx_nil, TheoryMap.pushType_eq,
        thMonoid_findTypeDecl_default, TypeExpr.subst_mk, List.map_nil]
      simpa using HasType.app thArith_findTermDecl_S (args := [.app "Z" []]) rfl (fun i hi ↦ by
        simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using HasType.app thArith_findTermDecl_Z (args := []) rfl
          (fun j hj ↦ by simp at hj))
  · simp only [timesM, thMonoid_eqDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · simp only [timesM, TheoryMap.pushCtx_cons, TheoryMap.pushCtx_nil, TheoryMap.pushType_eq,
        TheoryMap.pushTerm_app, TheoryMap.pushTerm_var, thMonoid_findTypeDecl_default,
        thMonoid_findTermDecl_mul, beq_iff_eq, List.map_cons, List.map_nil,
        TermExpr.subst_app, TermExpr.subst_var, substOfArgs_cons, TypeExpr.subst_mk, ↓reduceIte]
      have hax : ⟨"mul_assoc",
          [⟨"x", ⟨"N", []⟩⟩, ⟨"y", ⟨"N", []⟩⟩, ⟨"z", ⟨"N", []⟩⟩],
          .app "mul" [.app "mul" [.var "x", .var "y"], .var "z"],
          .app "mul" [.var "x", .app "mul" [.var "y", .var "z"]],
          ⟨"N", []⟩⟩ ∈ thArith.eqDecls := by simp
      simpa using DerivesEq.ax hax (σ := TermExpr.var) (fun i hi ↦ by
        simp only [List.length_cons, List.length_nil] at hi
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi3 with rfl | rfl | rfl <;> exact HasType.var (by simp))
    · simp only [timesM, TheoryMap.pushCtx_cons, TheoryMap.pushCtx_nil, TheoryMap.pushType_eq,
        TheoryMap.pushTerm_app, TheoryMap.pushTerm_var, thMonoid_findTypeDecl_default,
        thMonoid_findTermDecl_mul, thMonoid_findTermDecl_e, beq_iff_eq,
        List.map_cons, List.map_nil, TermExpr.subst_app, TermExpr.subst_var, substOfArgs_cons,
        TypeExpr.subst_mk, ↓reduceIte]
      have hax : ⟨"mul_one_left", [⟨"x", ⟨"N", []⟩⟩],
          .app "mul" [.app "S" [.app "Z" []], .var "x"], .var "x",
          ⟨"N", []⟩⟩ ∈ thArith.eqDecls := by simp
      simpa using DerivesEq.ax hax (σ := TermExpr.var) (fun i hi ↦ by
        simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact HasType.var (by simp))
    · simp only [timesM, TheoryMap.pushCtx_cons, TheoryMap.pushCtx_nil, TheoryMap.pushType_eq,
        TheoryMap.pushTerm_app, TheoryMap.pushTerm_var, thMonoid_findTypeDecl_default,
        thMonoid_findTermDecl_mul, thMonoid_findTermDecl_e, beq_iff_eq,
        List.map_cons, List.map_nil, TermExpr.subst_app, TermExpr.subst_var, substOfArgs_cons,
        TypeExpr.subst_mk, ↓reduceIte]
      have hax : ⟨"mul_one_right", [⟨"x", ⟨"N", []⟩⟩],
          .app "mul" [.var "x", .app "S" [.app "Z" []]], .var "x",
          ⟨"N", []⟩⟩ ∈ thArith.eqDecls := by simp
      simpa using DerivesEq.ax hax (σ := TermExpr.var) (fun i hi ↦ by
        simp only [List.length_cons, List.length_nil] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        exact HasType.var (by simp))

/-- `Bad₁ : ThMonoid → ThArith` (`default ↦ ℕ`, `x⋅y ↦ x+y`, `e() ↦ S(Z())`,
`main.tex:876-881`): well-typed, but invalidates the unitality axioms. -/
@[expose] def bad1 : TheoryMap where
  dom := thMonoid
  codom := thArith
  typeMap _ := ⟨"N", []⟩
  termMap f :=
    if f == "mul" then .app "add" [.var "x", .var "y"]
    else if f == "e" then .app "S" [.app "Z" []]
    else .app f []

/-- `Bad₁` is well-typed (`main.tex:876-881`). -/
theorem bad1_isWellTyped : bad1.IsWellTyped := by
  have hws : bad1.IsWellScoped := by
    rw [TheoryMap.isWellScoped_iff]
    refine ⟨fun td hmem ↦ ?_, fun td hmem ↦ ?_⟩
    · simp only [bad1, thMonoid_typeDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      refine ⟨fun x hx ↦ by simp [bad1] at hx, ?_⟩
      rw [TypeExpr.arityOk_iff]
      exact ⟨⟨⟨"N", []⟩, by simp [bad1], by simp [bad1]⟩,
        fun a ha ↦ by simp [bad1] at ha⟩
    · simp only [bad1, thMonoid_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨fun x hx ↦ by simpa [bad1] using hx, ?_⟩
        exact checkTermArity_sound (by decide)
      · refine ⟨fun x hx ↦ by simp [bad1] at hx, ?_⟩
        exact checkTermArity_sound (by decide)
  rw [TheoryMap.isWellTyped_iff]
  refine ⟨hws, fun td hmem ↦ ?_⟩
  simp only [bad1, thMonoid_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · simp only [bad1, TheoryMap.pushCtx_cons, TheoryMap.pushCtx_nil, TheoryMap.pushType_eq,
      thMonoid_findTypeDecl_default, TypeExpr.subst_mk, List.map_nil]
    simpa using HasType.app thArith_findTermDecl_add (args := [.var "x", .var "y"]) rfl
      (fun i hi ↦ by
        simp only [List.length_cons, List.length_nil] at hi
        have hi2 : i = 0 ∨ i = 1 := by omega
        rcases hi2 with rfl | rfl <;> exact HasType.var (by simp))
  · simp only [bad1, TheoryMap.pushCtx_nil, TheoryMap.pushType_eq, thMonoid_findTypeDecl_default,
      TypeExpr.subst_mk, List.map_nil]
    simpa using HasType.app thArith_findTermDecl_S (args := [.app "Z" []]) rfl (fun i hi ↦ by
      simp only [List.length_cons, List.length_nil] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using HasType.app thArith_findTermDecl_Z (args := []) rfl (fun j hj ↦ by simp at hj))

/-- Semantic refutation of `Bad₁` (`main.tex:897-900`): `Bad₁` fails `PreservesEq` (and hence
`IsValid`), because `1 + x = x` is false in `natArithModel` at `x = 0`. -/
theorem bad1_not_preservesEq : ¬ bad1.PreservesEq := by
  intro hpeq
  have hidl : ⟨"idl", [⟨"x", ⟨"default", []⟩⟩],
      .app "mul" [.app "e" [], .var "x"], .var "x", ⟨"default", []⟩⟩ ∈ thMonoid.eqDecls := by
    simp
  have hder := (TheoryMap.preservesEq_iff bad1).mp hpeq _ hidl
  let ρ : String → natArithModel.Val := fun _ ↦ (0 : Nat)
  have hctx : natArithModel.evalCtx (bad1.pushCtx [⟨"x", ⟨"default", []⟩⟩]) ρ := by
    rw [GATModel.evalCtx_iff]
    intro i hi
    rw [GATModel.evalType_iff]
    simp only [bad1, TheoryMap.pushCtx_cons, TheoryMap.pushCtx_nil, List.length_cons,
      List.length_nil] at hi ⊢
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  have heq := natArithModel.sound_eq thArith_wellFormed (by simp) hctx hder
  have heq' : natArithModel.evalTerm ρ
      (.app "add" [.app "S" [.app "Z" []], .var "x"]) =
      natArithModel.evalTerm ρ (.var "x") := by
    simpa [bad1] using heq
  rw [natArithModel_evalTerm_add, natArithModel_evalTerm_S, natArithModel_evalTerm_Z,
    GATModel.evalTerm_var] at heq'
  simp [ρ] at heq'

theorem bad1_not_isValid : ¬ bad1.IsValid :=
  fun h ↦ bad1_not_preservesEq h.preservesEq

/-- `Bad₂ : ThCategory → ThCategory` (`Ob ↦ Hom()`, `main.tex:886-892`): ill-typed because `Hom`
requires two arguments. -/
@[expose] def bad2 : TheoryMap where
  dom := thCategory
  codom := thCategory
  typeMap c :=
    if c == "Ob" then ⟨"Hom", []⟩
    else ⟨"Hom", [.var "dom", .var "codom"]⟩
  termMap f :=
    if f == "id" then .app "id" [.var "a"]
    else .app "compose" [.var "a", .var "b", .var "c", .var "f", .var "g"]

/-- Refutation of `Bad₂` (`main.tex:900-904`): `Bad₂` fails `IsWellTyped` because `Hom()` has
arity `0 ≠ 2` in `ThCategory`. -/
theorem bad2_not_isWellTyped : ¬ bad2.IsWellTyped := by
  intro hwt
  have hob : ⟨"Ob", []⟩ ∈ thCategory.typeDecls := by simp
  have hok := (hwt.isWellScoped.type_ok hob).2
  rw [TypeExpr.arityOk_iff] at hok
  rcases hok.1 with ⟨td, hfind, hlen⟩
  have htd : td = ⟨"Hom", [⟨"dom", ⟨"Ob", []⟩⟩, ⟨"codom", ⟨"Ob", []⟩⟩]⟩ := by
    simpa [bad2] using hfind.symm
  subst htd
  simp [bad2] at hlen

/-! ### `F : ThCategory → ThPreorder` and Hierarchy Separation `Incl ⊊ Simple` (§4.2) -/

/-- `F : ThCategory → ThPreorder` (`Ob ↦ default`, `Hom ↦ Leq`, `compose ↦ tran`, `id ↦ refl`,
`main.tex:970-975`). -/
@[expose] def catToPreorder : SimpleTheoryMap where
  dom := thCategory
  codom := thPreorder
  typeMap c :=
    if c == "Ob" then "default"
    else if c == "Hom" then "Leq"
    else c
  termMap f :=
    if f == "compose" then "tran"
    else if f == "id" then "refl"
    else f

/-- `catToPreorder` passes the decidable `SimpleTheoryMap.checkWellTyped` checker
(`main.tex:1036-1055`). -/
theorem catToPreorder_checkWellTyped : catToPreorder.checkWellTyped = true := by
  rw [SimpleTheoryMap.checkWellTyped_eq_true_iff]
  refine ⟨fun td hd ↦ ?_, fun td hd ↦ ?_⟩
  · simp only [catToPreorder, thCategory_typeDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨⟨"default", []⟩, by simp [catToPreorder], rfl⟩
    · exact ⟨⟨"Leq", [⟨"dom", ⟨"default", []⟩⟩, ⟨"codom", ⟨"default", []⟩⟩]⟩,
        by simp [catToPreorder], rfl⟩
  · simp only [catToPreorder, thCategory_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine ⟨⟨"tran",
          [ ⟨"p", ⟨"default", []⟩⟩, ⟨"q", ⟨"default", []⟩⟩, ⟨"r", ⟨"default", []⟩⟩
          , ⟨"f", ⟨"Leq", [.var "p", .var "q"]⟩⟩, ⟨"g", ⟨"Leq", [.var "q", .var "r"]⟩⟩ ],
          ⟨"Leq", [.var "p", .var "r"]⟩⟩,
        by simp [catToPreorder], rfl, fun p hp ↦ ?_, by simp [catToPreorder]⟩
      have hp' : p = (⟨"p", ⟨"default", []⟩⟩, ⟨"a", ⟨"default", []⟩⟩) ∨
          p = (⟨"q", ⟨"default", []⟩⟩, ⟨"b", ⟨"default", []⟩⟩) ∨
          p = (⟨"r", ⟨"default", []⟩⟩, ⟨"c", ⟨"default", []⟩⟩) ∨
          p = (⟨"f", ⟨"Leq", [.var "p", .var "q"]⟩⟩, ⟨"f", ⟨"Leq", [.var "a", .var "b"]⟩⟩) ∨
          p = (⟨"g", ⟨"Leq", [.var "q", .var "r"]⟩⟩, ⟨"g", ⟨"Leq", [.var "b", .var "c"]⟩⟩) := by
        simpa [catToPreorder] using hp
      rcases hp' with rfl | rfl | rfl | rfl | rfl <;> simp
    · refine ⟨⟨"refl", [⟨"p", ⟨"default", []⟩⟩], ⟨"Leq", [.var "p", .var "p"]⟩⟩,
        by simp [catToPreorder], rfl, fun p hp ↦ ?_, by simp [catToPreorder]⟩
      have hp' : p = (⟨"p", ⟨"default", []⟩⟩, ⟨"a", ⟨"default", []⟩⟩) := by
        simpa [catToPreorder] using hp
      rcases hp' with rfl; simp

/-- `catToPreorder : ThCategory → ThPreorder` is a valid GAT morphism (`main.tex:970-982`):
associativity and unitality follow from proof irrelevance (`irrev`) in `ThPreorder`. -/
theorem catToPreorder_isValid : catToPreorder.toTheoryMap.IsValid := by
  have hwt := SimpleTheoryMap.checkWellTyped_sound thCategory_wellFormed
    catToPreorder_checkWellTyped
  rw [TheoryMap.isValid_iff, TheoryMap.preservesEq_iff]
  refine ⟨hwt, fun eqd hmem ↦ ?_⟩
  have hirrev : ⟨"irrev",
      [ ⟨"p", ⟨"default", []⟩⟩, ⟨"q", ⟨"default", []⟩⟩
      , ⟨"f", ⟨"Leq", [.var "p", .var "q"]⟩⟩
      , ⟨"g", ⟨"Leq", [.var "p", .var "q"]⟩⟩ ],
      .var "f", .var "g", ⟨"Leq", [.var "p", .var "q"]⟩⟩ ∈ thPreorder.eqDecls := by
    simp
  simp only [SimpleTheoryMap.toTheoryMap_dom, catToPreorder, thCategory_eqDecls,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · let Γ : Context :=
      [ ⟨"a", ⟨"default", []⟩⟩, ⟨"b", ⟨"default", []⟩⟩
      , ⟨"c", ⟨"default", []⟩⟩, ⟨"d", ⟨"default", []⟩⟩
      , ⟨"f", ⟨"Leq", [.var "a", .var "b"]⟩⟩
      , ⟨"g", ⟨"Leq", [.var "b", .var "c"]⟩⟩
      , ⟨"h", ⟨"Leq", [.var "c", .var "d"]⟩⟩ ]
    let tL : TermExpr := .app "tran"
      [.var "a", .var "c", .var "d",
        .app "tran" [.var "a", .var "b", .var "c", .var "f", .var "g"], .var "h"]
    let tR : TermExpr := .app "tran"
      [.var "a", .var "b", .var "d",
        .var "f", .app "tran" [.var "b", .var "c", .var "d", .var "g", .var "h"]]
    have htL : HasType thPreorder Γ tL ⟨"Leq", [.var "a", .var "d"]⟩ := by
      have hfg : HasType thPreorder Γ
          (.app "tran" [.var "a", .var "b", .var "c", .var "f", .var "g"])
          ⟨"Leq", [.var "a", .var "c"]⟩ := by
        simpa using HasType.app thPreorder_findTermDecl_tran
          (args := [.var "a", .var "b", .var "c", .var "f", .var "g"]) rfl (fun j hj ↦ by
            simp only [List.length_cons, List.length_nil] at hj
            have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
            rcases hj5 with rfl | rfl | rfl | rfl | rfl <;> exact HasType.var (by simp [Γ]))
      simpa using HasType.app thPreorder_findTermDecl_tran
        (args := [.var "a", .var "c", .var "d",
          .app "tran" [.var "a", .var "b", .var "c", .var "f", .var "g"], .var "h"]) rfl
        (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases hi5 with rfl | rfl | rfl | rfl | rfl
          · exact HasType.var (by simp [Γ])
          · exact HasType.var (by simp [Γ])
          · exact HasType.var (by simp [Γ])
          · simpa using hfg
          · exact HasType.var (by simp [Γ]))
    have htR : HasType thPreorder Γ tR ⟨"Leq", [.var "a", .var "d"]⟩ := by
      have hgh : HasType thPreorder Γ
          (.app "tran" [.var "b", .var "c", .var "d", .var "g", .var "h"])
          ⟨"Leq", [.var "b", .var "d"]⟩ := by
        simpa using HasType.app thPreorder_findTermDecl_tran
          (args := [.var "b", .var "c", .var "d", .var "g", .var "h"]) rfl (fun j hj ↦ by
            simp only [List.length_cons, List.length_nil] at hj
            have hj5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
            rcases hj5 with rfl | rfl | rfl | rfl | rfl <;> exact HasType.var (by simp [Γ]))
      simpa using HasType.app thPreorder_findTermDecl_tran
        (args := [.var "a", .var "b", .var "d", .var "f",
          .app "tran" [.var "b", .var "c", .var "d", .var "g", .var "h"]]) rfl
        (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases hi5 with rfl | rfl | rfl | rfl | rfl
          · exact HasType.var (by simp [Γ])
          · exact HasType.var (by simp [Γ])
          · exact HasType.var (by simp [Γ])
          · exact HasType.var (by simp [Γ])
          · simpa using hgh)
    let σ : String → TermExpr := fun x ↦
      if x = "p" then .var "a" else if x = "q" then .var "d"
      else if x = "f" then tL else if x = "g" then tR else .var x
    simpa [catToPreorder, Γ, tL, tR, σ] using
      DerivesEq.ax hirrev (Γ := Γ) (σ := σ) (fun i hi ↦ by
        simp only [List.length_cons, List.length_nil] at hi
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi4 with rfl | rfl | rfl | rfl
        · exact HasType.var (by simp [Γ])
        · exact HasType.var (by simp [Γ])
        · simpa [σ] using htL
        · simpa [σ] using htR)
  · let Γ : Context :=
      [⟨"a", ⟨"default", []⟩⟩, ⟨"b", ⟨"default", []⟩⟩, ⟨"f", ⟨"Leq", [.var "a", .var "b"]⟩⟩]
    let tL : TermExpr := .app "tran"
      [.var "a", .var "a", .var "b", .app "refl" [.var "a"], .var "f"]
    have htL : HasType thPreorder Γ tL ⟨"Leq", [.var "a", .var "b"]⟩ := by
      have href : HasType thPreorder Γ (.app "refl" [.var "a"]) ⟨"Leq", [.var "a", .var "a"]⟩ := by
        simpa using HasType.app thPreorder_findTermDecl_refl (args := [.var "a"]) rfl (fun j hj ↦ by
          simp only [List.length_cons, List.length_nil] at hj
          have hj0 : j = 0 := by omega
          subst hj0
          exact HasType.var (by simp [Γ]))
      simpa using HasType.app thPreorder_findTermDecl_tran
        (args := [.var "a", .var "a", .var "b", .app "refl" [.var "a"], .var "f"]) rfl
        (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases hi5 with rfl | rfl | rfl | rfl | rfl
          · exact HasType.var (by simp [Γ])
          · exact HasType.var (by simp [Γ])
          · exact HasType.var (by simp [Γ])
          · simpa using href
          · exact HasType.var (by simp [Γ]))
    let σ : String → TermExpr := fun x ↦
      if x = "p" then .var "a" else if x = "q" then .var "b"
      else if x = "f" then tL else if x = "g" then .var "f" else .var x
    simpa [catToPreorder, Γ, tL, σ] using
      DerivesEq.ax hirrev (Γ := Γ) (σ := σ) (fun i hi ↦ by
        simp only [List.length_cons, List.length_nil] at hi
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi4 with rfl | rfl | rfl | rfl
        · exact HasType.var (by simp [Γ])
        · exact HasType.var (by simp [Γ])
        · simpa [σ] using htL
        · exact HasType.var (by simp [Γ, σ]))
  · let Γ : Context :=
      [⟨"a", ⟨"default", []⟩⟩, ⟨"b", ⟨"default", []⟩⟩, ⟨"f", ⟨"Leq", [.var "a", .var "b"]⟩⟩]
    let tL : TermExpr := .app "tran"
      [.var "a", .var "b", .var "b", .var "f", .app "refl" [.var "b"]]
    have htL : HasType thPreorder Γ tL ⟨"Leq", [.var "a", .var "b"]⟩ := by
      have href : HasType thPreorder Γ (.app "refl" [.var "b"]) ⟨"Leq", [.var "b", .var "b"]⟩ := by
        simpa using HasType.app thPreorder_findTermDecl_refl (args := [.var "b"]) rfl (fun j hj ↦ by
          simp only [List.length_cons, List.length_nil] at hj
          have hj0 : j = 0 := by omega
          subst hj0
          exact HasType.var (by simp [Γ]))
      simpa using HasType.app thPreorder_findTermDecl_tran
        (args := [.var "a", .var "b", .var "b", .var "f", .app "refl" [.var "b"]]) rfl
        (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
          rcases hi5 with rfl | rfl | rfl | rfl | rfl
          · exact HasType.var (by simp [Γ])
          · exact HasType.var (by simp [Γ])
          · exact HasType.var (by simp [Γ])
          · exact HasType.var (by simp [Γ])
          · simpa using href)
    let σ : String → TermExpr := fun x ↦
      if x = "p" then .var "a" else if x = "q" then .var "b"
      else if x = "f" then tL else if x = "g" then .var "f" else .var x
    simpa [catToPreorder, Γ, tL, σ] using
      DerivesEq.ax hirrev (Γ := Γ) (σ := σ) (fun i hi ↦ by
        simp only [List.length_cons, List.length_nil] at hi
        have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases hi4 with rfl | rfl | rfl | rfl
        · exact HasType.var (by simp [Γ])
        · exact HasType.var (by simp [Γ])
        · simpa [σ] using htL
        · exact HasType.var (by simp [Γ, σ]))

/-- Strictness of `InclTheoryMap ⊊ SimpleTheoryMap` (`main.tex:980-982`): `ThCategory` does not
include into `ThPreorder`, and no `InclTheoryMap` can represent `catToPreorder`. -/
theorem catToPreorder_not_incl :
    (InclTheoryMap.mk thCategory thPreorder).checkValid = false ∧
    ¬ ∃ I : InclTheoryMap,
        I.dom = thCategory ∧ I.codom = thPreorder ∧
        I.toTheoryMap.typeMap "Ob" = catToPreorder.toTheoryMap.typeMap "Ob" := by
  refine ⟨?_, ?_⟩
  · rw [Bool.eq_false_iff]
    intro h
    rw [InclTheoryMap.checkValid_eq_true_iff] at h
    have hOb := h.1 ⟨"Ob", []⟩ (by simp)
    simp at hOb
  · rintro ⟨I, hdom, _, hOb⟩
    cases I with
    | mk dom codom =>
      dsimp only at hdom
      subst hdom
      simp [catToPreorder] at hOb

/-! ### `OpMonoid`, `OpCat`, Involutivity, and Hierarchy Separation `Simple ⊊ TheoryMap` -/

/-- `OpMonoid : ThMonoid → ThMonoid` (`default ↦ default`, `e() ↦ e()`, `x⋅y ↦ y⋅x`,
`main.tex:989-992`). -/
@[expose] def opMonoid : TheoryMap where
  dom := thMonoid
  codom := thMonoid
  typeMap _ := ⟨"default", []⟩
  termMap f :=
    if f == "mul" then .app "mul" [.var "y", .var "x"]
    else .app "e" []

/-- `OpMonoid` is a valid GAT endomorphism (`main.tex:989-992`, `main.tex:1058-1059`). -/
theorem opMonoid_isValid : opMonoid.IsValid := by
  have hws : opMonoid.IsWellScoped := by
    rw [TheoryMap.isWellScoped_iff]
    refine ⟨fun td hmem ↦ ?_, fun td hmem ↦ ?_⟩
    · simp only [opMonoid, thMonoid_typeDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      refine ⟨fun x hx ↦ by simp [opMonoid] at hx, ?_⟩
      rw [TypeExpr.arityOk_iff]
      exact ⟨⟨⟨"default", []⟩, by simp [opMonoid], by simp [opMonoid]⟩,
        fun a ha ↦ by simp [opMonoid] at ha⟩
    · simp only [opMonoid, thMonoid_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨fun x hx ↦ ?_, checkTermArity_sound (by decide)⟩
        have hx' : x = "y" ∨ x = "x" := by simpa [opMonoid] using hx
        rcases hx' with rfl | rfl <;> simp
      · refine ⟨fun x hx ↦ by simp [opMonoid] at hx, ?_⟩
        exact checkTermArity_sound (by decide)
  rw [TheoryMap.isValid_iff, TheoryMap.isWellTyped_iff, TheoryMap.preservesEq_iff]
  refine ⟨⟨hws, fun td hmem ↦ ?_⟩, fun eqd hmem ↦ ?_⟩
  · simp only [opMonoid, thMonoid_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simpa [opMonoid] using
        HasType.app thMonoid_findTermDecl_mul (args := [.var "y", .var "x"]) rfl (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi2 : i = 0 ∨ i = 1 := by omega
          rcases hi2 with rfl | rfl <;> exact HasType.var (by simp))
    · simpa [opMonoid] using
        HasType.app thMonoid_findTermDecl_e (args := []) rfl (fun i hi ↦ by simp at hi)
  · simp only [opMonoid, thMonoid_eqDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · have hassoc : ⟨"assoc",
          [⟨"x", ⟨"default", []⟩⟩, ⟨"y", ⟨"default", []⟩⟩, ⟨"z", ⟨"default", []⟩⟩],
          .app "mul" [.app "mul" [.var "x", .var "y"], .var "z"],
          .app "mul" [.var "x", .app "mul" [.var "y", .var "z"]],
          ⟨"default", []⟩⟩ ∈ thMonoid.eqDecls := by simp
      let σ : String → TermExpr := fun v ↦
        if v = "x" then .var "z" else if v = "y" then .var "y"
        else if v = "z" then .var "x" else .var v
      have hder := DerivesEq.ax hassoc
        (Γ := [⟨"x", ⟨"default", []⟩⟩, ⟨"y", ⟨"default", []⟩⟩, ⟨"z", ⟨"default", []⟩⟩])
        (σ := σ) (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases hi3 with rfl | rfl | rfl <;> exact HasType.var (by simp))
      simpa [opMonoid, σ] using DerivesEq.symm hder
    · have hidr : ⟨"idr", [⟨"x", ⟨"default", []⟩⟩],
          .app "mul" [.var "x", .app "e" []], .var "x",
          ⟨"default", []⟩⟩ ∈ thMonoid.eqDecls := by simp
      simpa [opMonoid] using
        DerivesEq.ax hidr (σ := TermExpr.var) (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact HasType.var (by simp))
    · have hidl : ⟨"idl", [⟨"x", ⟨"default", []⟩⟩],
          .app "mul" [.app "e" [], .var "x"], .var "x",
          ⟨"default", []⟩⟩ ∈ thMonoid.eqDecls := by simp
      simpa [opMonoid] using
        DerivesEq.ax hidl (σ := TermExpr.var) (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact HasType.var (by simp))

/-- Concrete pushforward computation (`main.tex:994-995`):
`OpMonoid(x ⋅ (e() ⋅ y) ⊣ [x, y]) = (y ⋅ e()) ⋅ x ⊣ [x, y]`. -/
theorem opMonoid_pushforward_example :
    opMonoid.pushTerm (.app "mul" [.var "x", .app "mul" [.app "e" [], .var "y"]]) =
      .app "mul" [.app "mul" [.var "y", .app "e" []], .var "x"] := by
  simp [opMonoid]

/-- Strictness of `SimpleTheoryMap ⊊ TheoryMap` (`main.tex:984-992`): no `SimpleTheoryMap`
can represent `OpMonoid`, because every `SimpleTheoryMap` preserves argument order `[x, y]`. -/
theorem opMonoid_not_simple :
    ¬ ∃ S : SimpleTheoryMap,
        S.dom = thMonoid ∧ S.codom = thMonoid ∧
        S.toTheoryMap.termMap "mul" = opMonoid.termMap "mul" := by
  rintro ⟨S, hdom, _, hmul⟩
  cases S with
  | mk dom codom tym tmm =>
    dsimp only at hdom
    subst hdom
    simp [opMonoid] at hmul

/-- `OpMonoid` is an involution in `WellFormedGAT`. -/
theorem opMonoid_involutive :
    let Mwf : WellFormedGAT := ⟨thMonoid, thMonoid_wellFormed⟩
    let F : Mwf ⟶ Mwf := GATHom.ofValid opMonoid rfl rfl opMonoid_isValid
    F ≫ F = 𝟙 Mwf := by
  intro Mwf F
  apply GATHom.ext
  · funext c
    rw [GATHom.comp_typeMap]
    refine Eq.trans ?_
      (GATHom.ofValid_typeMap (A := Mwf) (B := Mwf) (IdTheoryMap.mk Mwf.gat).toTheoryMap
        rfl rfl (IdTheoryMap.isValid Mwf.wf) c).symm
    cases hfind : thMonoid.findTypeDecl c with
    | none => simp
    | some td =>
      have hmem : td ∈ thMonoid.typeDecls := List.mem_of_find?_eq_some hfind
      have hname : td.name = c := by simpa [beq_iff_eq] using List.find?_some hfind
      simp only [thMonoid_typeDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      subst hname
      simp [Mwf, F, opMonoid]
  · funext f
    rw [GATHom.comp_termMap]
    refine Eq.trans ?_
      (GATHom.ofValid_termMap (A := Mwf) (B := Mwf) (IdTheoryMap.mk Mwf.gat).toTheoryMap
        rfl rfl (IdTheoryMap.isValid Mwf.wf) f).symm
    cases hfind : thMonoid.findTermDecl f with
    | none => simp
    | some td =>
      have hmem : td ∈ thMonoid.termDecls := List.mem_of_find?_eq_some hfind
      have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
      simp only [thMonoid_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;>
      · subst hname
        simp [Mwf, F, opMonoid]

/-- `OpCat : ThCategory → ThCategory` (`main.tex:1025-1031`): sends `Ob ↦ Ob`,
`Hom(dom, codom) ↦ Hom(codom, dom)`, `id(a) ↦ id(a)`, and `compose(a,b,c,f,g) ↦ compose(c,b,a,g,f)`.
-/
@[expose] def opCat : TheoryMap where
  dom := thCategory
  codom := thCategory
  typeMap c :=
    if c == "Ob" then ⟨"Ob", []⟩
    else ⟨"Hom", [.var "codom", .var "dom"]⟩
  termMap f :=
    if f == "id" then .app "id" [.var "a"]
    else .app "compose" [.var "c", .var "b", .var "a", .var "g", .var "f"]

/-- `OpCat : ThCategory → ThCategory` is a valid GAT endomorphism (`main.tex:1025-1031`). -/
theorem opCat_isValid : opCat.IsValid := by
  have hws : opCat.IsWellScoped := by
    rw [TheoryMap.isWellScoped_iff]
    refine ⟨fun td hmem ↦ ?_, fun td hmem ↦ ?_⟩
    · simp only [opCat, thCategory_typeDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨fun x hx ↦ by simp [opCat] at hx, ?_⟩
        rw [TypeExpr.arityOk_iff]
        exact ⟨⟨⟨"Ob", []⟩, by simp [opCat], by simp [opCat]⟩,
          fun a ha ↦ by simp [opCat] at ha⟩
      · refine ⟨fun x hx ↦ ?_, ?_⟩
        · have hx' : x = "codom" ∨ x = "dom" := by simpa [opCat] using hx
          rcases hx' with rfl | rfl <;> simp
        · rw [TypeExpr.arityOk_iff]
          exact ⟨⟨⟨"Hom", [⟨"dom", ⟨"Ob", []⟩⟩, ⟨"codom", ⟨"Ob", []⟩⟩]⟩,
              by simp [opCat], by simp [opCat]⟩,
            fun a ha ↦ by
              have ha' : a = .var "codom" ∨ a = .var "dom" := by simpa [opCat] using ha
              rcases ha' with rfl | rfl <;> simp⟩
    · simp only [opCat, thCategory_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨fun x hx ↦ ?_, checkTermArity_sound (by decide)⟩
        have hx' : x = "c" ∨ x = "b" ∨ x = "a" ∨ x = "g" ∨ x = "f" := by
          simpa [opCat] using hx
        rcases hx' with rfl | rfl | rfl | rfl | rfl <;> simp
      · refine ⟨fun x hx ↦ by simpa [opCat] using hx, ?_⟩
        exact checkTermArity_sound (by decide)
  rw [TheoryMap.isValid_iff, TheoryMap.isWellTyped_iff, TheoryMap.preservesEq_iff]
  refine ⟨⟨hws, fun td hmem ↦ ?_⟩, fun eqd hmem ↦ ?_⟩
  · simp only [opCat, thCategory_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simpa [opCat] using
        HasType.app thCategory_findTermDecl_compose
          (args := [.var "c", .var "b", .var "a", .var "g", .var "f"]) rfl (fun i hi ↦ by
            simp only [List.length_cons, List.length_nil] at hi
            have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
            rcases hi5 with rfl | rfl | rfl | rfl | rfl <;> exact HasType.var (by simp))
    · simpa [opCat] using
        HasType.app thCategory_findTermDecl_id (args := [.var "a"]) rfl (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          exact HasType.var (by simp))
  · simp only [opCat, thCategory_eqDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · have hassoc : ⟨"assoc",
          [ ⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"c", ⟨"Ob", []⟩⟩, ⟨"d", ⟨"Ob", []⟩⟩
          , ⟨"f", ⟨"Hom", [.var "a", .var "b"]⟩⟩
          , ⟨"g", ⟨"Hom", [.var "b", .var "c"]⟩⟩
          , ⟨"h", ⟨"Hom", [.var "c", .var "d"]⟩⟩ ],
          .app "compose" [.var "a", .var "c", .var "d",
            .app "compose" [.var "a", .var "b", .var "c", .var "f", .var "g"], .var "h"],
          .app "compose" [.var "a", .var "b", .var "d",
            .var "f", .app "compose" [.var "b", .var "c", .var "d", .var "g", .var "h"]],
          ⟨"Hom", [.var "a", .var "d"]⟩⟩ ∈ thCategory.eqDecls := by simp
      let σ : String → TermExpr := fun v ↦
        if v = "a" then .var "d" else if v = "b" then .var "c"
        else if v = "c" then .var "b" else if v = "d" then .var "a"
        else if v = "f" then .var "h" else if v = "g" then .var "g"
        else if v = "h" then .var "f" else .var v
      have hder := DerivesEq.ax hassoc
        (Γ :=
          [ ⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"c", ⟨"Ob", []⟩⟩, ⟨"d", ⟨"Ob", []⟩⟩
          , ⟨"f", ⟨"Hom", [.var "b", .var "a"]⟩⟩
          , ⟨"g", ⟨"Hom", [.var "c", .var "b"]⟩⟩
          , ⟨"h", ⟨"Hom", [.var "d", .var "c"]⟩⟩ ])
        (σ := σ) (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi7 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
          rcases hi7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact HasType.var (by simp [σ]))
      simpa [opCat, σ] using DerivesEq.symm hder
    · have hidr : ⟨"idr",
          [⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"f", ⟨"Hom", [.var "a", .var "b"]⟩⟩],
          .app "compose" [.var "a", .var "b", .var "b", .var "f", .app "id" [.var "b"]],
          .var "f", ⟨"Hom", [.var "a", .var "b"]⟩⟩ ∈ thCategory.eqDecls := by simp
      let σ : String → TermExpr := fun v ↦
        if v = "a" then .var "b" else if v = "b" then .var "a" else .var v
      simpa [opCat, σ] using DerivesEq.ax hidr
        (Γ := [⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"f", ⟨"Hom", [.var "b", .var "a"]⟩⟩])
        (σ := σ) (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases hi3 with rfl | rfl | rfl <;> exact HasType.var (by simp [σ]))
    · have hidl : ⟨"idl",
          [⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"f", ⟨"Hom", [.var "a", .var "b"]⟩⟩],
          .app "compose" [.var "a", .var "a", .var "b", .app "id" [.var "a"], .var "f"],
          .var "f", ⟨"Hom", [.var "a", .var "b"]⟩⟩ ∈ thCategory.eqDecls := by simp
      let σ : String → TermExpr := fun v ↦
        if v = "a" then .var "b" else if v = "b" then .var "a" else .var v
      simpa [opCat, σ] using DerivesEq.ax hidl
        (Γ := [⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"f", ⟨"Hom", [.var "b", .var "a"]⟩⟩])
        (σ := σ) (fun i hi ↦ by
          simp only [List.length_cons, List.length_nil] at hi
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases hi3 with rfl | rfl | rfl <;> exact HasType.var (by simp [σ]))

/-- `OpCat` is an involution in `WellFormedGAT` (`main.tex:1025-1031`). -/
theorem opCat_involutive :
    let Cwf : WellFormedGAT := ⟨thCategory, thCategory_wellFormed⟩
    let F : Cwf ⟶ Cwf := GATHom.ofValid opCat rfl rfl opCat_isValid
    F ≫ F = 𝟙 Cwf := by
  intro Cwf F
  apply GATHom.ext
  · funext c
    rw [GATHom.comp_typeMap]
    refine Eq.trans ?_
      (GATHom.ofValid_typeMap (A := Cwf) (B := Cwf) (IdTheoryMap.mk Cwf.gat).toTheoryMap
        rfl rfl (IdTheoryMap.isValid Cwf.wf) c).symm
    cases hfind : thCategory.findTypeDecl c with
    | none => simp
    | some td =>
      have hmem : td ∈ thCategory.typeDecls := List.mem_of_find?_eq_some hfind
      have hname : td.name = c := by simpa [beq_iff_eq] using List.find?_some hfind
      simp only [thCategory_typeDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;>
      · subst hname
        simp [Cwf, F, opCat]
  · funext f
    rw [GATHom.comp_termMap]
    refine Eq.trans ?_
      (GATHom.ofValid_termMap (A := Cwf) (B := Cwf) (IdTheoryMap.mk Cwf.gat).toTheoryMap
        rfl rfl (IdTheoryMap.isValid Cwf.wf) f).symm
    cases hfind : thCategory.findTermDecl f with
    | none => simp
    | some td =>
      have hmem : td ∈ thCategory.termDecls := List.mem_of_find?_eq_some hfind
      have hname : td.name = f := by simpa [beq_iff_eq] using List.find?_some hfind
      simp only [thCategory_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;>
      · subst hname
        simp [Cwf, F, opCat]

/-! ### Declarative Model Migrations (§4.3, `main.tex:1010-1031`) -/

/-- Declarative migration of `intArithModel` along `PlusM` recovers `(ℤ, 0, +)`
(`IntPlusMonoid`, `main.tex:1015-1019`). -/
theorem migrate_plusM_recovers_intPlusMonoid (x y : Int) :
    let M := migrateModel plusM thMonoid_wellFormed thArith_wellFormed plusM_isValid intArithModel
    let ρ : String → Int := fun v ↦ if v = "x" then x else y
    M.evalTerm ρ (.app "e" []) = intPlusMonoid.unit ∧
    M.evalTerm ρ (.app "mul" [.var "x", .var "y"]) = intPlusMonoid.mul x y := by
  intro M ρ
  refine ⟨?_, ?_⟩
  · rw [migrateModel_evalTerm plusM thMonoid_wellFormed thArith_wellFormed plusM_isValid
      intArithModel ρ (checkTermArity_sound (by decide)),
      show plusM.pushTerm (.app "e" []) = .app "Z" [] by simp [plusM, plusMSimple]]
    exact intArithModel_evalTerm_Z ρ
  · rw [migrateModel_evalTerm plusM thMonoid_wellFormed thArith_wellFormed plusM_isValid
      intArithModel ρ (checkTermArity_sound (by decide)),
      show plusM.pushTerm (.app "mul" [.var "x", .var "y"]) = .app "add" [.var "x", .var "y"] by
        simp [plusM, plusMSimple]]
    refine (intArithModel_evalTerm_add ρ (.var "x") (.var "y")).trans ?_
    refine (congrArg₂ Int.add (GATModel.evalTerm_var intArithModel ρ "x")
      (GATModel.evalTerm_var intArithModel ρ "y")).trans ?_
    simp [ρ]

/-- Declarative migration of `intArithModel` along `TimesM` recovers `(ℤ, 1, *)`
(`IntTimesMonoid`, `main.tex:1015-1019`). -/
theorem migrate_timesM_recovers_intTimesMonoid (x y : Int) :
    let M := migrateModel timesM thMonoid_wellFormed thArith_wellFormed timesM_isValid intArithModel
    let ρ : String → Int := fun v ↦ if v = "x" then x else y
    M.evalTerm ρ (.app "e" []) = intTimesMonoid.unit ∧
    M.evalTerm ρ (.app "mul" [.var "x", .var "y"]) = intTimesMonoid.mul x y := by
  intro M ρ
  refine ⟨?_, ?_⟩
  · rw [migrateModel_evalTerm timesM thMonoid_wellFormed thArith_wellFormed timesM_isValid
      intArithModel ρ (checkTermArity_sound (by decide)),
      show timesM.pushTerm (.app "e" []) = .app "S" [.app "Z" []] by simp [timesM]]
    rw [intArithModel_evalTerm_S, intArithModel_evalTerm_Z]
    rfl
  · rw [migrateModel_evalTerm timesM thMonoid_wellFormed thArith_wellFormed timesM_isValid
      intArithModel ρ (checkTermArity_sound (by decide)),
      show timesM.pushTerm (.app "mul" [.var "x", .var "y"]) = .app "mul" [.var "x", .var "y"] by
        simp [timesM]]
    refine (intArithModel_evalTerm_mul ρ (.var "x") (.var "y")).trans ?_
    refine (congrArg₂ Int.mul (GATModel.evalTerm_var intArithModel ρ "x")
      (GATModel.evalTerm_var intArithModel ρ "y")).trans ?_
    simp [ρ]

/-- Interpret any Mathlib `Monoid M` as a `GATModel thMonoid`. -/
@[expose] def monoidToGATModel (M : Type u) [Monoid M] : GATModel.{u} thMonoid where
  Val := M
  typePred c _ _ := c = "default"
  termFun f args :=
    match f, args with
    | "mul", [x, y] => x * y
    | "e", [] => 1
    | _, _ => 1
  term_sound td hmem _ _ := by
    simp only [thMonoid_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp [evalTypeRaw_iff]
  eq_sound eqd hmem ρ _ := by
    simp only [thMonoid_eqDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;> simp [mul_assoc]

/-- Migrating `monoidToGATModel M` along `OpMonoid` recovers the opposite monoid `Mᵐᵒᵖ`
(`MulOpposite`, `main.tex:985-995`, `main.tex:1010-1015`). -/
theorem migrate_opMonoid_recovers_mulOpposite {M : Type u} [Monoid M] (x y : M) :
    let Mop := migrateModel opMonoid thMonoid_wellFormed thMonoid_wellFormed opMonoid_isValid
      (monoidToGATModel M)
    let ρ : String → M := fun v ↦ if v = "x" then x else y
    Mop.evalTerm ρ (.app "e" []) = MulOpposite.unop (1 : Mᵐᵒᵖ) ∧
    Mop.evalTerm ρ (.app "mul" [.var "x", .var "y"]) =
      MulOpposite.unop (MulOpposite.op x * MulOpposite.op y) := by
  intro Mop ρ
  refine ⟨?_, ?_⟩
  · rw [migrateModel_evalTerm opMonoid thMonoid_wellFormed thMonoid_wellFormed opMonoid_isValid
      (monoidToGATModel M) ρ (checkTermArity_sound (by decide))]
    simp [opMonoid, monoidToGATModel]
    rfl
  · rw [migrateModel_evalTerm opMonoid thMonoid_wellFormed thMonoid_wellFormed opMonoid_isValid
      (monoidToGATModel M) ρ (checkTermArity_sound (by decide))]
    simp [opMonoid, monoidToGATModel, ρ]
    rfl

/-- Interpret any Mathlib `Preorder P` as a `GATModel thPreorder`. -/
@[expose] def preorderToGATModel (P : Type u) [Preorder P] : GATModel.{u} thPreorder where
  Val := P ⊕ PUnit.{u + 1}
  typePred c args v :=
    match c, args with
    | "default", [] => ∃ p : P, v = Sum.inl p
    | "Leq", [vp, vq] => ∃ p q : P, vp = Sum.inl p ∧ vq = Sum.inl q ∧ p ≤ q ∧ v = Sum.inr PUnit.unit
    | _, _ => False
  termFun _ _ := Sum.inr PUnit.unit
  term_sound td hmem ρ hρ := by
    rw [evalCtxRaw_iff] at hρ
    simp only [thPreorder_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have hf := hρ 3 (by decide)
      have hg := hρ 4 (by decide)
      simp only [evalTypeRaw_iff, List.getElem_cons_succ, List.getElem_cons_zero,
        List.map_cons, List.map_nil, evalTermRaw_var] at hf hg
      rcases hf with ⟨p, q, hp, hq, hpq, _⟩
      rcases hg with ⟨q', r, hq', hr, hqr, _⟩
      have hqq : q = q' := Sum.inl.inj (hq.symm.trans hq')
      subst hqq
      simp only [evalTypeRaw_iff, List.map_cons, List.map_nil, evalTermRaw_var]
      exact ⟨p, r, hp, hr, le_trans hpq hqr, trivial⟩
    · have hp := hρ 0 (by decide)
      simp only [evalTypeRaw_iff, List.getElem_cons_zero, List.map_nil] at hp
      rcases hp with ⟨p, hp⟩
      simp only [evalTypeRaw_iff, List.map_cons, List.map_nil, evalTermRaw_var]
      exact ⟨p, p, hp, hp, le_refl p, trivial⟩
  eq_sound eqd hmem ρ hρ := by
    rw [evalCtxRaw_iff] at hρ
    simp only [thPreorder_eqDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    have hf := hρ 2 (by decide)
    have hg := hρ 3 (by decide)
    simp only [evalTypeRaw_iff, List.getElem_cons_succ, List.getElem_cons_zero,
      List.map_cons, List.map_nil, evalTermRaw_var] at hf hg
    rcases hf with ⟨_, _, _, _, _, hfv⟩
    rcases hg with ⟨_, _, _, _, _, hgv⟩
    simp [evalTermRaw_var, hfv, hgv]

/-- Migrating `preorderToGATModel P` along `catToPreorder` recovers the thin category
`Preorder.smallCategory P` (`main.tex:952-976`, `main.tex:1010-1015`). -/
theorem migrate_catToPreorder_recovers_preorderCat {P : Type u} [Preorder P] (p q : P) :
    let MC := migrateModel catToPreorder.toTheoryMap thCategory_wellFormed thPreorder_wellFormed
      catToPreorder_isValid (preorderToGATModel P)
    let ρ : String → (preorderToGATModel P).Val := fun v ↦ if v = "a" then Sum.inl p else Sum.inl q
    (∀ v, MC.evalType ρ ⟨"Ob", []⟩ v ↔ ∃ x : P, v = Sum.inl x) ∧
    ((∃ v, MC.evalType ρ ⟨"Hom", [.var "a", .var "b"]⟩ v) ↔ Nonempty (p ⟶ q)) := by
  intro MC ρ
  have hOb_ok : (⟨"Ob", []⟩ : TypeExpr).ArityOk thCategory := by
    rw [TypeExpr.arityOk_iff]
    exact ⟨⟨⟨"Ob", []⟩, thCategory_findTypeDecl_ob, rfl⟩, fun a ha ↦ by simp at ha⟩
  have hHom_ok : (⟨"Hom", [.var "a", .var "b"]⟩ : TypeExpr).ArityOk thCategory := by
    rw [TypeExpr.arityOk_iff]
    exact ⟨⟨⟨"Hom", [⟨"dom", ⟨"Ob", []⟩⟩, ⟨"codom", ⟨"Ob", []⟩⟩]⟩,
        thCategory_findTypeDecl_hom, rfl⟩,
      fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> simp⟩
  have hpushOb : catToPreorder.toTheoryMap.pushType ⟨"Ob", []⟩ = ⟨"default", []⟩ := by
    simp [catToPreorder]
  have hpushHom :
      catToPreorder.toTheoryMap.pushType ⟨"Hom", [.var "a", .var "b"]⟩ =
        ⟨"Leq", [.var "a", .var "b"]⟩ := by
    simp [catToPreorder]
  refine ⟨fun v ↦ ?_, ?_⟩
  · refine (migrateModel_evalType catToPreorder.toTheoryMap thCategory_wellFormed
      thPreorder_wellFormed catToPreorder_isValid (preorderToGATModel P) ρ hOb_ok v).trans ?_
    refine (evalTypeRaw_iff (preorderToGATModel P).typePred (preorderToGATModel P).termFun
      ρ _ v).trans ?_
    rw [hpushOb]
    simp only [List.map_nil]
    exact Iff.rfl
  · constructor
    · rintro ⟨v, hv⟩
      have hv' := (migrateModel_evalType catToPreorder.toTheoryMap thCategory_wellFormed
        thPreorder_wellFormed catToPreorder_isValid (preorderToGATModel P) ρ hHom_ok v).mp hv
      have hv'' := (evalTypeRaw_iff (preorderToGATModel P).typePred (preorderToGATModel P).termFun
        ρ _ v).mp hv'
      rw [hpushHom] at hv''
      simp only [preorderToGATModel, ρ, List.map_cons, List.map_nil, evalTermRaw_var,
        ↓reduceIte, show ("b" = "a") = false from by decide, Bool.false_eq_true] at hv''
      rcases hv'' with ⟨p', q', hp', hq', hpq, _⟩
      cases Sum.inl.inj hp'
      cases Sum.inl.inj hq'
      exact ⟨homOfLE hpq⟩
    · rintro ⟨f⟩
      refine ⟨(Sum.inr PUnit.unit : MC.Val),
        (migrateModel_evalType catToPreorder.toTheoryMap thCategory_wellFormed
          thPreorder_wellFormed catToPreorder_isValid (preorderToGATModel P) ρ hHom_ok
          (Sum.inr PUnit.unit)).mpr ?_⟩
      refine (evalTypeRaw_iff (preorderToGATModel P).typePred (preorderToGATModel P).termFun
        ρ _ (Sum.inr PUnit.unit)).mpr ?_
      rw [hpushHom]
      simpa [preorderToGATModel, ρ] using leOfHom f

/-- Bridge from Section 3's `IndexedCategoryModel` (`Models.lean`) directly to a general
`GATModel thCategory` (`main.tex:691-705`, `main.tex:1010-1031`). -/
@[expose] def IndexedCategoryModel.toGATModel (I : IndexedCategoryModel.{u}) :
    GATModel.{u} thCategory where
  Val := Option (I.Ob ⊕ I.Hom)
  typePred c args v :=
    match c, args with
    | "Ob", [] => ∃ a : I.Ob, I.IsOb a ∧ v = some (Sum.inl a)
    | "Hom", [va, vb] => ∃ (a b : I.Ob) (f : I.Hom),
        va = some (Sum.inl a) ∧ vb = some (Sum.inl b) ∧ I.IsHom f a b ∧ v = some (Sum.inr f)
    | _, _ => False
  termFun f args :=
    match f, args with
    | "id", [some (Sum.inl a)] => some (Sum.inr (I.id a))
    | "compose", [_, _, _, some (Sum.inr g), some (Sum.inr h)] => some (Sum.inr (I.compose g h))
    | _, _ => none
  term_sound td hmem ρ hρ := by
    rw [evalCtxRaw_iff] at hρ
    simp only [thCategory_termDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have ha := hρ 0 (by decide)
      have hb := hρ 1 (by decide)
      have hc := hρ 2 (by decide)
      have hf := hρ 3 (by decide)
      have hg := hρ 4 (by decide)
      simp only [evalTypeRaw_iff, List.getElem_cons_succ, List.getElem_cons_zero,
        List.map_cons, List.map_nil, evalTermRaw_var] at ha hb hc hf hg
      rcases ha with ⟨a₀, ha₀, hva⟩
      rcases hb with ⟨b₀, hb₀, hvb⟩
      rcases hc with ⟨c₀, hc₀, hvc⟩
      rcases hf with ⟨a, b, f, ha', hb', hfab, hfv⟩
      rcases hg with ⟨b', c, g, hb'', hc', hgbc, hgv⟩
      have haa : a₀ = a := Sum.inl.inj (Option.some.inj (hva.symm.trans ha'))
      have hbb₁ : b₀ = b := Sum.inl.inj (Option.some.inj (hvb.symm.trans hb'))
      have hbb₂ : b = b' := Sum.inl.inj (Option.some.inj (hb'.symm.trans hb''))
      have hcc : c₀ = c := Sum.inl.inj (Option.some.inj (hvc.symm.trans hc'))
      subst haa; subst hbb₁; subst hbb₂; subst hcc
      simp only [evalTypeRaw_iff, List.map_cons, List.map_nil, evalTermRaw_var, hfv, hgv]
      exact ⟨a₀, c₀, I.compose f g, ha', hc', I.isHom_comp ha₀ hb₀ hc₀ hfab hgbc, rfl⟩
    · have ha := hρ 0 (by decide)
      simp only [evalTypeRaw_iff, List.getElem_cons_zero, List.map_nil] at ha
      rcases ha with ⟨a, ha_ob, ha⟩
      simp only [evalTypeRaw_iff, List.map_cons, List.map_nil, evalTermRaw_var, ha]
      exact ⟨a, a, I.id a, rfl, rfl, I.isHom_id ha_ob, rfl⟩
  eq_sound eqd hmem ρ hρ := by
    rw [evalCtxRaw_iff] at hρ
    simp only [thCategory_eqDecls, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · have ha := hρ 0 (by decide)
      have hb := hρ 1 (by decide)
      have hc := hρ 2 (by decide)
      have hd := hρ 3 (by decide)
      have hf := hρ 4 (by decide)
      have hg := hρ 5 (by decide)
      have hh := hρ 6 (by decide)
      simp only [evalTypeRaw_iff, List.getElem_cons_succ, List.getElem_cons_zero,
        List.map_cons, List.map_nil, evalTermRaw_var] at ha hb hc hd hf hg hh
      rcases ha with ⟨a₀, ha₀, hva⟩
      rcases hb with ⟨b₀, hb₀, hvb⟩
      rcases hc with ⟨c₀, hc₀, hvc⟩
      rcases hd with ⟨d₀, hd₀, hvd⟩
      rcases hf with ⟨a, b, f, ha', hb', hfab, hfv⟩
      rcases hg with ⟨b', c, g, hb'', hc', hgbc, hgv⟩
      rcases hh with ⟨c', d, h, hc'', hd', hhcd, hhv⟩
      have haa : a₀ = a := Sum.inl.inj (Option.some.inj (hva.symm.trans ha'))
      have hbb₁ : b₀ = b := Sum.inl.inj (Option.some.inj (hvb.symm.trans hb'))
      have hbb₂ : b = b' := Sum.inl.inj (Option.some.inj (hb'.symm.trans hb''))
      have hcc₁ : c₀ = c := Sum.inl.inj (Option.some.inj (hvc.symm.trans hc'))
      have hcc₂ : c = c' := Sum.inl.inj (Option.some.inj (hc'.symm.trans hc''))
      have hdd : d₀ = d := Sum.inl.inj (Option.some.inj (hvd.symm.trans hd'))
      subst haa; subst hbb₁; subst hbb₂; subst hcc₁; subst hcc₂; subst hdd
      simp only [evalTermRaw_app, evalTermRaw_var, List.map_cons, List.map_nil, hfv, hgv, hhv]
      exact congrArg (some ∘ Sum.inr) (I.comp_assoc ha₀ hb₀ hc₀ hd₀ hfab hgbc hhcd)
    · have ha := hρ 0 (by decide)
      have hb := hρ 1 (by decide)
      have hf := hρ 2 (by decide)
      simp only [evalTypeRaw_iff, List.getElem_cons_succ, List.getElem_cons_zero,
        List.map_cons, List.map_nil, evalTermRaw_var] at ha hb hf
      rcases ha with ⟨a₀, ha₀, hva⟩
      rcases hb with ⟨b₀, hb₀, hvb⟩
      rcases hf with ⟨a, b, f, ha', hb', hfab, hfv⟩
      have haa : a₀ = a := Sum.inl.inj (Option.some.inj (hva.symm.trans ha'))
      have hbb : b₀ = b := Sum.inl.inj (Option.some.inj (hvb.symm.trans hb'))
      subst haa; subst hbb
      simp only [evalTermRaw_app, evalTermRaw_var, List.map_cons, List.map_nil, ha', hfv]
      exact congrArg (some ∘ Sum.inr) (I.id_comp ha₀ hb₀ hfab)
    · have ha := hρ 0 (by decide)
      have hb := hρ 1 (by decide)
      have hf := hρ 2 (by decide)
      simp only [evalTypeRaw_iff, List.getElem_cons_succ, List.getElem_cons_zero,
        List.map_cons, List.map_nil, evalTermRaw_var] at ha hb hf
      rcases ha with ⟨a₀, ha₀, hva⟩
      rcases hb with ⟨b₀, hb₀, hvb⟩
      rcases hf with ⟨a, b, f, ha', hb', hfab, hfv⟩
      have haa : a₀ = a := Sum.inl.inj (Option.some.inj (hva.symm.trans ha'))
      have hbb : b₀ = b := Sum.inl.inj (Option.some.inj (hvb.symm.trans hb'))
      subst haa; subst hbb
      simp only [evalTermRaw_app, evalTermRaw_var, List.map_cons, List.map_nil, hb', hfv]
      exact congrArg (some ∘ Sum.inr) (I.comp_id ha₀ hb₀ hfab)

/-- Interpret any Mathlib `SmallCategory C` (with `[DecidableEq C]`) directly as a
`GATModel thCategory` (`main.tex:1020-1031`). -/
@[expose] def smallCatToGATModel (C : Type u) [SmallCategory C] [hdec : DecidableEq C] :
    GATModel.{u} thCategory :=
  (@FiberedCategoryModel.toIndexed (FiberedCategoryModel.ofSmallCategory C) hdec).toGATModel

/-- Declarative migration of `smallCatToGATModel C` along `OpCat` recovers the opposite category
`Cᵒᵖ` (`main.tex:1020-1031`): `Hom(a, b)` is inhabited by `b ⟶ a` (equivalently
`Opposite.op a ⟶ Opposite.op b`) and migrated composition `f ⋅ g` equals `g ≫ f`
(equivalently `(Opposite.op f ≫ Opposite.op g).unop`). -/
theorem migrate_opCat_recovers_opposite {C : Type u} [SmallCategory C] [DecidableEq C]
    {a b c : C} (f : b ⟶ a) (g : c ⟶ b) :
    let MC := migrateModel opCat thCategory_wellFormed thCategory_wellFormed opCat_isValid
      (smallCatToGATModel C)
    let vf : (smallCatToGATModel C).Val := some (Sum.inr (some ⟨(b, a), f⟩))
    let vg : (smallCatToGATModel C).Val := some (Sum.inr (some ⟨(c, b), g⟩))
    let ρ : String → (smallCatToGATModel C).Val := fun v ↦
      if v = "a" then some (Sum.inl a)
      else if v = "b" then some (Sum.inl b)
      else if v = "c" then some (Sum.inl c)
      else if v = "f" then vf
      else if v = "g" then vg
      else none
    MC.evalType ρ ⟨"Hom", [.var "a", .var "b"]⟩ vf ∧
    MC.evalTerm ρ (.app "compose" [.var "a", .var "b", .var "c", .var "f", .var "g"]) =
      some (Sum.inr (some ⟨(c, a), (Opposite.op f ≫ Opposite.op g).unop⟩)) := by
  intro MC vf vg ρ
  have hHom_ok : (⟨"Hom", [.var "a", .var "b"]⟩ : TypeExpr).ArityOk thCategory := by
    rw [TypeExpr.arityOk_iff]
    exact ⟨⟨⟨"Hom", [⟨"dom", ⟨"Ob", []⟩⟩, ⟨"codom", ⟨"Ob", []⟩⟩]⟩,
        thCategory_findTypeDecl_hom, rfl⟩,
      fun t ht ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> simp⟩
  have hComp_ok :
      TermExpr.ArityOk thCategory
        (.app "compose" [.var "a", .var "b", .var "c", .var "f", .var "g"]) :=
    checkTermArity_sound (by decide)
  refine ⟨?_, ?_⟩
  · refine (migrateModel_evalType opCat thCategory_wellFormed thCategory_wellFormed opCat_isValid
      (smallCatToGATModel C) ρ hHom_ok vf).mpr ?_
    refine (evalTypeRaw_iff (smallCatToGATModel C).typePred (smallCatToGATModel C).termFun
      ρ _ vf).mpr ?_
    have hpushTy :
        opCat.pushType ⟨"Hom", [.var "a", .var "b"]⟩ = ⟨"Hom", [.var "b", .var "a"]⟩ := by
      simp [opCat]
    rw [hpushTy]
    simp only [smallCatToGATModel, IndexedCategoryModel.toGATModel, ρ, vf,
      List.map_cons, List.map_nil, evalTermRaw_var, ↓reduceIte,
      show ("b" = "a") = false from by decide, Bool.false_eq_true]
    exact ⟨b, a, some ⟨(b, a), f⟩, rfl, rfl,
      (@FiberedCategoryModel.toIndexed_isHom_some (FiberedCategoryModel.ofSmallCategory C)
        ‹DecidableEq C› ⟨(b, a), f⟩ b a).mpr ⟨rfl, rfl⟩, rfl⟩
  · have h1 := migrateModel_evalTerm opCat thCategory_wellFormed thCategory_wellFormed
      opCat_isValid (smallCatToGATModel C) ρ hComp_ok
    have hpush :
        opCat.pushTerm (.app "compose" [.var "a", .var "b", .var "c", .var "f", .var "g"]) =
          .app "compose" [.var "c", .var "b", .var "a", .var "g", .var "f"] := by
      simp [opCat]
    have h2 :
        (smallCatToGATModel C).evalTerm ρ
          (.app "compose" [.var "c", .var "b", .var "a", .var "g", .var "f"]) =
          some (Sum.inr (some ⟨(c, a), (Opposite.op f ≫ Opposite.op g).unop⟩)) := by
      rw [GATModel.evalTerm_app]
      have hcomp := FiberedCategoryModel.toIndexed_ofSmallCategory_compose (C := C) g f
      have heval :
          (smallCatToGATModel C).termFun "compose"
            ([.var "c", .var "b", .var "a", .var "g", .var "f"].map
              ((smallCatToGATModel C).evalTerm ρ)) =
          some (Sum.inr
            ((@FiberedCategoryModel.toIndexed (FiberedCategoryModel.ofSmallCategory C)
              ‹DecidableEq C›).compose (some ⟨(c, b), g⟩) (some ⟨(b, a), f⟩))) := by
        simp only [smallCatToGATModel, IndexedCategoryModel.toGATModel, ρ, vf, vg,
          List.map_cons, List.map_nil, GATModel.evalTerm_var, ↓reduceIte,
          show ("b" = "a") = false from by decide,
          show ("c" = "a") = false from by decide, show ("c" = "b") = false from by decide,
          show ("f" = "a") = false from by decide, show ("f" = "b") = false from by decide,
          show ("f" = "c") = false from by decide,
          show ("g" = "a") = false from by decide, show ("g" = "b") = false from by decide,
          show ("g" = "c") = false from by decide, show ("g" = "f") = false from by decide,
          Bool.false_eq_true]
        rfl
      exact heval.trans (congrArg (some ∘ Sum.inr) hcomp)
    exact h1.trans ((congrArg ((smallCatToGATModel C).evalTerm ρ) hpush).trans h2)

end Papers.arxiv_2404_04837
