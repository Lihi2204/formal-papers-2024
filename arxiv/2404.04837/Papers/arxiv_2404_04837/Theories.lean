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

public import Papers.arxiv_2404_04837.Pushouts

/-!
# Concrete Generalized Algebraic Theories, Context Examples, and Pushout Constructions

This module defines every concrete generalized algebraic theory appearing in Lynch, Brown,
Fairbanks, and Patterson, *GATlab: Modeling and Programming with Generalized Algebraic Theories*
(`arXiv:2404.04837`, Sections 2 and 4), certifies their well-formedness, and proves the paper's
concrete context, sort-inference, arithmetic-model, and module-pushout results:

* **Decidable arity/well-formedness verification**: `checkTermArity` + `checkTermArity_sound` and
  private checkers certifying `GAT.WellFormed` and `Context.WellFormed` purely in the Lean kernel.
* **Concrete well-formed GATs**: `thEmpty`, `thSet`, `thMonoid` (`main.tex:805-811`), `thCategory`
  (Figure 1(b), `main.tex:385-403`), `thPreorder` (`main.tex:958-964`), `thArith`
  (`main.tex:816-822`), `thRing` (`main.tex:1070`), `thAdditiveAbelianGroup` (`main.tex:1071`),
  and `thModule` (`main.tex:1069-1081`).
* **Compositional `ThModule` pushout** (`main.tex:1069-1085`): `thRingScalar`, `thAbGroupVector`,
  `moduleSpan_compatible`, `thModuleBase := unionPushout thRingScalar thAbGroupVector`, and
  canonical inclusions into `thModule`.
* **Context well-formedness & sort inference** (`main.tex:416-423`, `main.tex:455-460`):
  valid contexts `[]`, `[a::Ob, b::Ob, c::Ob]`, `[a::Ob, b::Ob, f::Hom(a,b)]`, refutation of
  `[f::Hom(a,b), a::Ob, b::Ob]`, and sort inference of `compose`.
* **Standard arithmetic models**: `natArithModel` (on `ℕ`) and `intArithModel` (on `ℤ`).
-/

public section

namespace Papers.arxiv_2404_04837

/-! ### Computable Arity and Well-Formedness Checkers -/

/-- Computable boolean arity checker for term expressions relative to a GAT `T`. -/
@[expose] def checkTermArity (T : GAT) : TermExpr → Bool
  | .var _ => true
  | .app f args =>
    match T.findTermDecl f with
    | none => false
    | some td => (args.length == td.ctx.length) && checkList args
where
  /-- Listwise boolean arity check on argument lists of `TermExpr`. -/
  checkList : List TermExpr → Bool
    | [] => true
    | a :: as => checkTermArity T a && checkList as

/-- Soundness of `checkTermArity`. -/
theorem checkTermArity_sound {T : GAT} {t : TermExpr}
    (h : checkTermArity T t = true) : t.ArityOk T := by
  refine TermExpr.ind (P := fun t ↦ checkTermArity T t = true → t.ArityOk T) ?_ ?_ t h
  · intro x _; exact TermExpr.arityOk_var T x
  · intro f args ih hchk
    simp only [checkTermArity] at hchk
    cases hfind : T.findTermDecl f with
    | none => simp [hfind] at hchk
    | some td =>
      simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hchk
      rw [TermExpr.arityOk_app_iff]
      refine ⟨⟨td, hfind, hchk.1⟩, ?_⟩
      have hlist : ∀ l : List TermExpr,
          (∀ a ∈ l, checkTermArity T a = true → a.ArityOk T) →
          checkTermArity.checkList T l = true → ∀ a ∈ l, a.ArityOk T := by
        intro l
        induction l with
        | nil => intro _ _ a ha; simp at ha
        | cons a as ihl =>
          intro hih hcl x hx
          simp only [checkTermArity.checkList, Bool.and_eq_true] at hcl
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hih x (List.mem_cons_self ..) hcl.1
          · exact ihl (fun y hy ↦ hih y (List.mem_cons_of_mem _ hy)) hcl.2 x hmem
      exact hlist args ih hchk.2

private def checkTermVarsIn (seen : List String) : TermExpr → Bool
  | .var x => seen.contains x
  | .app _ args => checkList args
where
  /-- Listwise variable membership check on argument lists of `TermExpr`. -/
  checkList : List TermExpr → Bool
    | [] => true
    | a :: as => checkTermVarsIn seen a && checkList as

private theorem checkTermVarsIn_sound {seen : List String} {t : TermExpr}
    (h : checkTermVarsIn seen t = true) : ∀ x ∈ t.vars, x ∈ seen := by
  refine TermExpr.ind
    (P := fun t ↦ checkTermVarsIn seen t = true → ∀ x ∈ t.vars, x ∈ seen) ?_ ?_ t h
  · intro y hy x hx
    simp only [TermExpr.vars_var, List.mem_singleton] at hx
    subst hx
    simpa [checkTermVarsIn] using hy
  · intro f args ih hchk x hx
    simp only [TermExpr.vars_app, List.mem_flatMap] at hx
    rcases hx with ⟨a, ha, hxa⟩
    have hlist : ∀ l : List TermExpr,
        checkTermVarsIn.checkList seen l = true → ∀ b ∈ l, checkTermVarsIn seen b = true := by
      intro l
      induction l with
      | nil => intro _ b hb; simp at hb
      | cons b bs ihl =>
        intro hcl c hc
        simp only [checkTermVarsIn.checkList, Bool.and_eq_true] at hcl
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hcl.1
        · exact ihl hcl.2 c hmem
    exact ih a ha (hlist args (by simpa [checkTermVarsIn] using hchk) a ha) x hxa

private def checkTypeWellScoped (T : GAT) (seen : List String) (A : TypeExpr) : Bool :=
  (T.typeDecls.any (fun td ↦ td.name == A.head && td.ctx.length == A.args.length)) &&
  A.args.all (checkTermArity T) &&
  A.args.all (checkTermVarsIn seen)

private theorem checkTypeWellScoped_sound {T : GAT} {seen : List String} {A : TypeExpr}
    (h : checkTypeWellScoped T seen A = true) : A.WellScoped T seen := by
  simp only [checkTypeWellScoped, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    beq_iff_eq] at h
  rw [TypeExpr.wellScoped_iff]
  rcases h with ⟨⟨⟨td, hmem, hhd, hlen⟩, hargs⟩, hvars⟩
  refine ⟨⟨td, hmem, hhd, hlen⟩, fun a ha ↦ checkTermArity_sound (hargs a ha), fun x hx ↦ ?_⟩
  cases A with
  | mk head args =>
    simp only [TypeExpr.vars_mk, List.mem_flatMap] at hx
    rcases hx with ⟨a, ha, hxa⟩
    exact checkTermVarsIn_sound (hvars a ha) x hxa

private def checkNodupStrings : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && checkNodupStrings xs

private theorem checkNodupStrings_sound {l : List String}
    (h : checkNodupStrings l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [checkNodupStrings, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, ih h.2⟩
    have htrue : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at htrue
    exact Bool.false_ne_true htrue

private def checkCtxWellFormed (T : GAT) (Γ : Context) : Bool :=
  checkNodupStrings Γ.names &&
  (List.range Γ.length).all (fun i ↦
    match Γ[i]? with
    | some e => checkTypeWellScoped T ((Γ.take i).map CtxEntry.name) e.ty
    | none => false)

private theorem checkCtxWellFormed_sound {T : GAT} {Γ : Context}
    (h : checkCtxWellFormed T Γ = true) : Γ.WellFormed T := by
  simp only [checkCtxWellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  rw [Context.wellFormed_iff]
  refine ⟨checkNodupStrings_sound h.1, fun i hi ↦ ?_⟩
  have h1 := h.2 i hi
  simp only [List.getElem?_eq_getElem hi] at h1
  exact checkTypeWellScoped_sound h1

private def checkSort (T : GAT) (Γ : Context) : TermExpr → Option String
  | .var x => (Γ.lookup x).map TypeExpr.sort
  | .app f args =>
    match T.findTermDecl f with
    | none => none
    | some td =>
      if checkArgs args td.ctx then some td.retTy.sort else none
where
  checkArgs : List TermExpr → Context → Bool
    | [], [] => true
    | a :: as, e :: es => (checkSort T Γ a == some e.ty.sort) && checkArgs as es
    | _, _ => false

private theorem checkSort_sound {T : GAT} {Γ : Context} {t : TermExpr} {s : String}
    (h : checkSort T Γ t = some s) : WellSortedTerm T Γ t s := by
  refine TermExpr.ind
    (P := fun t ↦ ∀ s, checkSort T Γ t = some s → WellSortedTerm T Γ t s) ?_ ?_ t s h
  · intro x s hx
    simp only [checkSort, Option.map_eq_some_iff] at hx
    rcases hx with ⟨A, hlook, rfl⟩
    exact WellSortedTerm.var hlook
  · intro f args ih s happ
    simp only [checkSort] at happ
    cases hfind : T.findTermDecl f with
    | none => simp [hfind] at happ
    | some td =>
      simp only [hfind] at happ
      split_ifs at happ with hca
      cases happ
      have harg : ∀ (l : List TermExpr) (ctx : Context),
          (∀ a ∈ l, ∀ s', checkSort T Γ a = some s' → WellSortedTerm T Γ a s') →
          checkSort.checkArgs T Γ l ctx = true →
          ∃ hlen : l.length = ctx.length,
            ∀ (i : Nat) (hi : i < ctx.length),
              WellSortedTerm T Γ (l[i]'(hlen.symm ▸ hi)) ctx[i].ty.sort := by
        intro l
        induction l with
        | nil =>
          intro ctx _ hca'
          cases ctx with
          | nil => exact ⟨rfl, fun _ hi ↦ by simp at hi⟩
          | cons _ _ => simp [checkSort.checkArgs] at hca'
        | cons a as ihl =>
          intro ctx hih hca'
          cases ctx with
          | nil => simp [checkSort.checkArgs] at hca'
          | cons e es =>
            simp only [checkSort.checkArgs, Bool.and_eq_true, beq_iff_eq] at hca'
            obtain ⟨hlen', hall'⟩ :=
              ihl es (fun b hb ↦ hih b (List.mem_cons_of_mem _ hb)) hca'.2
            refine ⟨by simp [hlen'], fun i hi ↦ ?_⟩
            cases i with
            | zero => exact hih a (List.mem_cons_self ..) e.ty.sort hca'.1
            | succ j => exact hall' j (Nat.lt_of_succ_lt_succ hi)
      obtain ⟨hlen, hall⟩ := harg args td.ctx ih hca
      exact WellSortedTerm.app hfind hlen hall

private def checkGATWellFormed (T : GAT) : Bool :=
  checkNodupStrings (T.typeDecls.map TypeDecl.name) &&
  checkNodupStrings (T.termDecls.map TermDecl.name) &&
  T.typeDecls.all (fun td ↦ checkCtxWellFormed T td.ctx) &&
  T.termDecls.all (fun td ↦
    checkCtxWellFormed T td.ctx && checkTypeWellScoped T td.ctx.names td.retTy) &&
  T.eqDecls.all (fun eqd ↦
    checkCtxWellFormed T eqd.ctx &&
    checkTypeWellScoped T eqd.ctx.names eqd.ty &&
    checkTermVarsIn eqd.ctx.names eqd.lhs &&
    checkTermVarsIn eqd.ctx.names eqd.rhs &&
    (checkSort T eqd.ctx eqd.lhs == some eqd.ty.sort) &&
    (checkSort T eqd.ctx eqd.rhs == some eqd.ty.sort))

private theorem checkGATWellFormed_sound {T : GAT}
    (h : checkGATWellFormed T = true) : T.WellFormed := by
  simp only [checkGATWellFormed, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  rw [GAT.wellFormed_iff]
  refine ⟨?_, fun td hmem ↦ checkCtxWellFormed_sound (h3 td hmem),
    fun td hmem ↦ ⟨checkCtxWellFormed_sound (h4 td hmem).1,
      checkTypeWellScoped_sound (h4 td hmem).2⟩,
    fun eqd hmem ↦ ?_⟩
  · rw [GAT.hasUniqueNames_iff]
    exact ⟨checkNodupStrings_sound h1, checkNodupStrings_sound h2⟩
  · rcases h5 eqd hmem with ⟨⟨⟨⟨⟨hc, ht⟩, hl⟩, hr⟩, hsl⟩, hsr⟩
    exact ⟨checkCtxWellFormed_sound hc, checkTypeWellScoped_sound ht,
      checkTermVarsIn_sound hl, checkTermVarsIn_sound hr,
      checkSort_sound hsl, checkSort_sound hsr⟩

/-! ### Concrete Generalized Algebraic Theories (§2 & §4) -/

/-- The empty GAT (`main.tex:1079-1080`). -/
@[expose] def thEmpty : GAT where
  typeDecls := []
  termDecls := []
  eqDecls := []

/-- `ThSet`: the theory of a single default type (`main.tex:826-828`). -/
@[expose] def thSet : GAT where
  typeDecls := [⟨"default", []⟩]
  termDecls := []
  eqDecls := []

/-- `ThMonoid <: ThSet`: the theory of monoids (`main.tex:805-811`). -/
@[expose] def thMonoid : GAT :=
  let tyDef : TypeExpr := ⟨"default", []⟩
  let mul (x y : TermExpr) : TermExpr := .app "mul" [x, y]
  let e : TermExpr := .app "e" []
  { typeDecls := [⟨"default", []⟩]
    termDecls :=
      [ ⟨"mul", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩], tyDef⟩
      , ⟨"e", [], tyDef⟩ ]
    eqDecls :=
      [ ⟨"assoc", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩, ⟨"z", tyDef⟩],
          mul (mul (.var "x") (.var "y")) (.var "z"),
          mul (.var "x") (mul (.var "y") (.var "z")), tyDef⟩
      , ⟨"idl", [⟨"x", tyDef⟩], mul e (.var "x"), .var "x", tyDef⟩
      , ⟨"idr", [⟨"x", tyDef⟩], mul (.var "x") e, .var "x", tyDef⟩ ] }

/-- `ThCategory`: the ur-example of a GAT, the theory of categories
(Figure 1(b), `main.tex:385-403`). -/
@[expose] def thCategory : GAT :=
  let tyOb : TypeExpr := ⟨"Ob", []⟩
  let tyHom (a b : TermExpr) : TypeExpr := ⟨"Hom", [a, b]⟩
  let comp (a b c f g : TermExpr) : TermExpr := .app "compose" [a, b, c, f, g]
  let idT (a : TermExpr) : TermExpr := .app "id" [a]
  { typeDecls :=
      [ ⟨"Ob", []⟩
      , ⟨"Hom", [⟨"dom", tyOb⟩, ⟨"codom", tyOb⟩]⟩ ]
    termDecls :=
      [ ⟨"compose",
          [ ⟨"a", tyOb⟩, ⟨"b", tyOb⟩, ⟨"c", tyOb⟩
          , ⟨"f", tyHom (.var "a") (.var "b")⟩
          , ⟨"g", tyHom (.var "b") (.var "c")⟩ ],
          tyHom (.var "a") (.var "c")⟩
      , ⟨"id", [⟨"a", tyOb⟩], tyHom (.var "a") (.var "a")⟩ ]
    eqDecls :=
      [ ⟨"assoc",
          [ ⟨"a", tyOb⟩, ⟨"b", tyOb⟩, ⟨"c", tyOb⟩, ⟨"d", tyOb⟩
          , ⟨"f", tyHom (.var "a") (.var "b")⟩
          , ⟨"g", tyHom (.var "b") (.var "c")⟩
          , ⟨"h", tyHom (.var "c") (.var "d")⟩ ],
          comp (.var "a") (.var "c") (.var "d")
            (comp (.var "a") (.var "b") (.var "c") (.var "f") (.var "g")) (.var "h"),
          comp (.var "a") (.var "b") (.var "d")
            (.var "f") (comp (.var "b") (.var "c") (.var "d") (.var "g") (.var "h")),
          tyHom (.var "a") (.var "d")⟩
      , ⟨"idl",
          [⟨"a", tyOb⟩, ⟨"b", tyOb⟩, ⟨"f", tyHom (.var "a") (.var "b")⟩],
          comp (.var "a") (.var "a") (.var "b") (idT (.var "a")) (.var "f"),
          .var "f", tyHom (.var "a") (.var "b")⟩
      , ⟨"idr",
          [⟨"a", tyOb⟩, ⟨"b", tyOb⟩, ⟨"f", tyHom (.var "a") (.var "b")⟩],
          comp (.var "a") (.var "b") (.var "b") (.var "f") (idT (.var "b")),
          .var "f", tyHom (.var "a") (.var "b")⟩ ] }

/-- `ThPreorder <: ThSet`: the theory of preorders (`main.tex:958-964`). -/
@[expose] def thPreorder : GAT :=
  let tyDef : TypeExpr := ⟨"default", []⟩
  let tyLeq (p q : TermExpr) : TypeExpr := ⟨"Leq", [p, q]⟩
  { typeDecls :=
      [ ⟨"default", []⟩
      , ⟨"Leq", [⟨"dom", tyDef⟩, ⟨"codom", tyDef⟩]⟩ ]
    termDecls :=
      [ ⟨"tran",
          [ ⟨"p", tyDef⟩, ⟨"q", tyDef⟩, ⟨"r", tyDef⟩
          , ⟨"f", tyLeq (.var "p") (.var "q")⟩
          , ⟨"g", tyLeq (.var "q") (.var "r")⟩ ],
          tyLeq (.var "p") (.var "r")⟩
      , ⟨"refl", [⟨"p", tyDef⟩], tyLeq (.var "p") (.var "p")⟩ ]
    eqDecls :=
      [ ⟨"irrev",
          [ ⟨"p", tyDef⟩, ⟨"q", tyDef⟩
          , ⟨"f", tyLeq (.var "p") (.var "q")⟩
          , ⟨"g", tyLeq (.var "p") (.var "q")⟩ ],
          .var "f", .var "g", tyLeq (.var "p") (.var "q")⟩ ] }

/-- `ThArith <: ThNat`: arithmetic with `Z`, `S`, `+`, `*` and its standard equational laws
(`main.tex:816-822`). -/
@[expose] def thArith : GAT :=
  let tyN : TypeExpr := ⟨"N", []⟩
  let z : TermExpr := .app "Z" []
  let s (n : TermExpr) : TermExpr := .app "S" [n]
  let add (x y : TermExpr) : TermExpr := .app "add" [x, y]
  let mul (x y : TermExpr) : TermExpr := .app "mul" [x, y]
  { typeDecls := [⟨"N", []⟩]
    termDecls :=
      [ ⟨"Z", [], tyN⟩
      , ⟨"S", [⟨"n", tyN⟩], tyN⟩
      , ⟨"add", [⟨"x", tyN⟩, ⟨"y", tyN⟩], tyN⟩
      , ⟨"mul", [⟨"x", tyN⟩, ⟨"y", tyN⟩], tyN⟩ ]
    eqDecls :=
      [ ⟨"add_zero_left", [⟨"x", tyN⟩], add z (.var "x"), .var "x", tyN⟩
      , ⟨"add_zero_right", [⟨"x", tyN⟩], add (.var "x") z, .var "x", tyN⟩
      , ⟨"add_succ", [⟨"n", tyN⟩, ⟨"m", tyN⟩],
          add (.var "n") (s (.var "m")), s (add (.var "n") (.var "m")), tyN⟩
      , ⟨"add_assoc", [⟨"x", tyN⟩, ⟨"y", tyN⟩, ⟨"z", tyN⟩],
          add (add (.var "x") (.var "y")) (.var "z"),
          add (.var "x") (add (.var "y") (.var "z")), tyN⟩
      , ⟨"mul_zero_right", [⟨"x", tyN⟩], mul (.var "x") z, z, tyN⟩
      , ⟨"mul_succ", [⟨"n", tyN⟩, ⟨"m", tyN⟩],
          mul (.var "n") (s (.var "m")), add (mul (.var "n") (.var "m")) (.var "n"), tyN⟩
      , ⟨"mul_one_left", [⟨"x", tyN⟩], mul (s z) (.var "x"), .var "x", tyN⟩
      , ⟨"mul_one_right", [⟨"x", tyN⟩], mul (.var "x") (s z), .var "x", tyN⟩
      , ⟨"mul_assoc", [⟨"x", tyN⟩, ⟨"y", tyN⟩, ⟨"z", tyN⟩],
          mul (mul (.var "x") (.var "y")) (.var "z"),
          mul (.var "x") (mul (.var "y") (.var "z")), tyN⟩ ] }

@[simp] theorem thMonoid_typeDecls : thMonoid.typeDecls = [⟨"default", []⟩] := rfl
@[simp] theorem thMonoid_termDecls : thMonoid.termDecls =
    [ ⟨"mul", [⟨"x", ⟨"default", []⟩⟩, ⟨"y", ⟨"default", []⟩⟩], ⟨"default", []⟩⟩
    , ⟨"e", [], ⟨"default", []⟩⟩ ] := rfl
@[simp] theorem thMonoid_eqDecls : thMonoid.eqDecls =
    [ ⟨"assoc", [⟨"x", ⟨"default", []⟩⟩, ⟨"y", ⟨"default", []⟩⟩, ⟨"z", ⟨"default", []⟩⟩],
        .app "mul" [.app "mul" [.var "x", .var "y"], .var "z"],
        .app "mul" [.var "x", .app "mul" [.var "y", .var "z"]], ⟨"default", []⟩⟩
    , ⟨"idl", [⟨"x", ⟨"default", []⟩⟩],
        .app "mul" [.app "e" [], .var "x"], .var "x", ⟨"default", []⟩⟩
    , ⟨"idr", [⟨"x", ⟨"default", []⟩⟩],
        .app "mul" [.var "x", .app "e" []], .var "x", ⟨"default", []⟩⟩ ] := rfl
@[simp] theorem thMonoid_findTypeDecl_default :
    thMonoid.findTypeDecl "default" = some ⟨"default", []⟩ := rfl
@[simp] theorem thMonoid_findTermDecl_mul :
    thMonoid.findTermDecl "mul" =
      some ⟨"mul", [⟨"x", ⟨"default", []⟩⟩, ⟨"y", ⟨"default", []⟩⟩], ⟨"default", []⟩⟩ := rfl
@[simp] theorem thMonoid_findTermDecl_e :
    thMonoid.findTermDecl "e" = some ⟨"e", [], ⟨"default", []⟩⟩ := rfl

@[simp] theorem thCategory_typeDecls : thCategory.typeDecls =
    [ ⟨"Ob", []⟩, ⟨"Hom", [⟨"dom", ⟨"Ob", []⟩⟩, ⟨"codom", ⟨"Ob", []⟩⟩]⟩ ] := rfl
@[simp] theorem thCategory_termDecls : thCategory.termDecls =
    [ ⟨"compose",
        [ ⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"c", ⟨"Ob", []⟩⟩
        , ⟨"f", ⟨"Hom", [.var "a", .var "b"]⟩⟩, ⟨"g", ⟨"Hom", [.var "b", .var "c"]⟩⟩ ],
        ⟨"Hom", [.var "a", .var "c"]⟩⟩
    , ⟨"id", [⟨"a", ⟨"Ob", []⟩⟩], ⟨"Hom", [.var "a", .var "a"]⟩⟩ ] := rfl
@[simp] theorem thCategory_eqDecls : thCategory.eqDecls =
    [ ⟨"assoc",
        [ ⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"c", ⟨"Ob", []⟩⟩, ⟨"d", ⟨"Ob", []⟩⟩
        , ⟨"f", ⟨"Hom", [.var "a", .var "b"]⟩⟩, ⟨"g", ⟨"Hom", [.var "b", .var "c"]⟩⟩
        , ⟨"h", ⟨"Hom", [.var "c", .var "d"]⟩⟩ ],
        .app "compose" [.var "a", .var "c", .var "d",
          .app "compose" [.var "a", .var "b", .var "c", .var "f", .var "g"], .var "h"],
        .app "compose" [.var "a", .var "b", .var "d",
          .var "f", .app "compose" [.var "b", .var "c", .var "d", .var "g", .var "h"]],
        ⟨"Hom", [.var "a", .var "d"]⟩⟩
    , ⟨"idl", [⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"f", ⟨"Hom", [.var "a", .var "b"]⟩⟩],
        .app "compose" [.var "a", .var "a", .var "b", .app "id" [.var "a"], .var "f"],
        .var "f", ⟨"Hom", [.var "a", .var "b"]⟩⟩
    , ⟨"idr", [⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"f", ⟨"Hom", [.var "a", .var "b"]⟩⟩],
        .app "compose" [.var "a", .var "b", .var "b", .var "f", .app "id" [.var "b"]],
        .var "f", ⟨"Hom", [.var "a", .var "b"]⟩⟩ ] := rfl
@[simp] theorem thCategory_findTypeDecl_ob :
    thCategory.findTypeDecl "Ob" = some ⟨"Ob", []⟩ := rfl
@[simp] theorem thCategory_findTypeDecl_hom :
    thCategory.findTypeDecl "Hom" =
      some ⟨"Hom", [⟨"dom", ⟨"Ob", []⟩⟩, ⟨"codom", ⟨"Ob", []⟩⟩]⟩ := rfl
@[simp] theorem thCategory_findTermDecl_compose :
    thCategory.findTermDecl "compose" =
      some ⟨"compose",
        [ ⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"c", ⟨"Ob", []⟩⟩
        , ⟨"f", ⟨"Hom", [.var "a", .var "b"]⟩⟩, ⟨"g", ⟨"Hom", [.var "b", .var "c"]⟩⟩ ],
        ⟨"Hom", [.var "a", .var "c"]⟩⟩ := rfl
@[simp] theorem thCategory_findTermDecl_id :
    thCategory.findTermDecl "id" =
      some ⟨"id", [⟨"a", ⟨"Ob", []⟩⟩], ⟨"Hom", [.var "a", .var "a"]⟩⟩ := rfl

@[simp] theorem thPreorder_typeDecls : thPreorder.typeDecls =
    [ ⟨"default", []⟩, ⟨"Leq", [⟨"dom", ⟨"default", []⟩⟩, ⟨"codom", ⟨"default", []⟩⟩]⟩ ] := rfl
@[simp] theorem thPreorder_termDecls : thPreorder.termDecls =
    [ ⟨"tran",
        [ ⟨"p", ⟨"default", []⟩⟩, ⟨"q", ⟨"default", []⟩⟩, ⟨"r", ⟨"default", []⟩⟩
        , ⟨"f", ⟨"Leq", [.var "p", .var "q"]⟩⟩, ⟨"g", ⟨"Leq", [.var "q", .var "r"]⟩⟩ ],
        ⟨"Leq", [.var "p", .var "r"]⟩⟩
    , ⟨"refl", [⟨"p", ⟨"default", []⟩⟩], ⟨"Leq", [.var "p", .var "p"]⟩⟩ ] := rfl
@[simp] theorem thPreorder_eqDecls : thPreorder.eqDecls =
    [ ⟨"irrev",
        [ ⟨"p", ⟨"default", []⟩⟩, ⟨"q", ⟨"default", []⟩⟩
        , ⟨"f", ⟨"Leq", [.var "p", .var "q"]⟩⟩, ⟨"g", ⟨"Leq", [.var "p", .var "q"]⟩⟩ ],
        .var "f", .var "g", ⟨"Leq", [.var "p", .var "q"]⟩⟩ ] := rfl
@[simp] theorem thPreorder_findTypeDecl_default :
    thPreorder.findTypeDecl "default" = some ⟨"default", []⟩ := rfl
@[simp] theorem thPreorder_findTypeDecl_leq :
    thPreorder.findTypeDecl "Leq" =
      some ⟨"Leq", [⟨"dom", ⟨"default", []⟩⟩, ⟨"codom", ⟨"default", []⟩⟩]⟩ := rfl
@[simp] theorem thPreorder_findTermDecl_tran :
    thPreorder.findTermDecl "tran" =
      some ⟨"tran",
        [ ⟨"p", ⟨"default", []⟩⟩, ⟨"q", ⟨"default", []⟩⟩, ⟨"r", ⟨"default", []⟩⟩
        , ⟨"f", ⟨"Leq", [.var "p", .var "q"]⟩⟩, ⟨"g", ⟨"Leq", [.var "q", .var "r"]⟩⟩ ],
        ⟨"Leq", [.var "p", .var "r"]⟩⟩ := rfl
@[simp] theorem thPreorder_findTermDecl_refl :
    thPreorder.findTermDecl "refl" =
      some ⟨"refl", [⟨"p", ⟨"default", []⟩⟩], ⟨"Leq", [.var "p", .var "p"]⟩⟩ := rfl

@[simp] theorem thArith_typeDecls : thArith.typeDecls = [⟨"N", []⟩] := rfl
@[simp] theorem thArith_termDecls : thArith.termDecls =
    [ ⟨"Z", [], ⟨"N", []⟩⟩, ⟨"S", [⟨"n", ⟨"N", []⟩⟩], ⟨"N", []⟩⟩
    , ⟨"add", [⟨"x", ⟨"N", []⟩⟩, ⟨"y", ⟨"N", []⟩⟩], ⟨"N", []⟩⟩
    , ⟨"mul", [⟨"x", ⟨"N", []⟩⟩, ⟨"y", ⟨"N", []⟩⟩], ⟨"N", []⟩⟩ ] := rfl
@[simp] theorem thArith_eqDecls : thArith.eqDecls =
    [ ⟨"add_zero_left", [⟨"x", ⟨"N", []⟩⟩],
        .app "add" [.app "Z" [], .var "x"], .var "x", ⟨"N", []⟩⟩
    , ⟨"add_zero_right", [⟨"x", ⟨"N", []⟩⟩],
        .app "add" [.var "x", .app "Z" []], .var "x", ⟨"N", []⟩⟩
    , ⟨"add_succ", [⟨"n", ⟨"N", []⟩⟩, ⟨"m", ⟨"N", []⟩⟩],
        .app "add" [.var "n", .app "S" [.var "m"]],
        .app "S" [.app "add" [.var "n", .var "m"]], ⟨"N", []⟩⟩
    , ⟨"add_assoc", [⟨"x", ⟨"N", []⟩⟩, ⟨"y", ⟨"N", []⟩⟩, ⟨"z", ⟨"N", []⟩⟩],
        .app "add" [.app "add" [.var "x", .var "y"], .var "z"],
        .app "add" [.var "x", .app "add" [.var "y", .var "z"]], ⟨"N", []⟩⟩
    , ⟨"mul_zero_right", [⟨"x", ⟨"N", []⟩⟩],
        .app "mul" [.var "x", .app "Z" []], .app "Z" [], ⟨"N", []⟩⟩
    , ⟨"mul_succ", [⟨"n", ⟨"N", []⟩⟩, ⟨"m", ⟨"N", []⟩⟩],
        .app "mul" [.var "n", .app "S" [.var "m"]],
        .app "add" [.app "mul" [.var "n", .var "m"], .var "n"], ⟨"N", []⟩⟩
    , ⟨"mul_one_left", [⟨"x", ⟨"N", []⟩⟩],
        .app "mul" [.app "S" [.app "Z" []], .var "x"], .var "x", ⟨"N", []⟩⟩
    , ⟨"mul_one_right", [⟨"x", ⟨"N", []⟩⟩],
        .app "mul" [.var "x", .app "S" [.app "Z" []]], .var "x", ⟨"N", []⟩⟩
    , ⟨"mul_assoc", [⟨"x", ⟨"N", []⟩⟩, ⟨"y", ⟨"N", []⟩⟩, ⟨"z", ⟨"N", []⟩⟩],
        .app "mul" [.app "mul" [.var "x", .var "y"], .var "z"],
        .app "mul" [.var "x", .app "mul" [.var "y", .var "z"]], ⟨"N", []⟩⟩ ] := rfl
@[simp] theorem thArith_findTypeDecl_N : thArith.findTypeDecl "N" = some ⟨"N", []⟩ := rfl
@[simp] theorem thArith_findTermDecl_Z : thArith.findTermDecl "Z" = some ⟨"Z", [], ⟨"N", []⟩⟩ := rfl
@[simp] theorem thArith_findTermDecl_S :
    thArith.findTermDecl "S" = some ⟨"S", [⟨"n", ⟨"N", []⟩⟩], ⟨"N", []⟩⟩ := rfl
@[simp] theorem thArith_findTermDecl_add :
    thArith.findTermDecl "add" =
      some ⟨"add", [⟨"x", ⟨"N", []⟩⟩, ⟨"y", ⟨"N", []⟩⟩], ⟨"N", []⟩⟩ := rfl
@[simp] theorem thArith_findTermDecl_mul :
    thArith.findTermDecl "mul" =
      some ⟨"mul", [⟨"x", ⟨"N", []⟩⟩, ⟨"y", ⟨"N", []⟩⟩], ⟨"N", []⟩⟩ := rfl

/-- `ThRing`: the theory of rings (`main.tex:1070`). -/
@[expose] def thRing : GAT :=
  let tyDef : TypeExpr := ⟨"default", []⟩
  let zero : TermExpr := .app "zero" []
  let one : TermExpr := .app "one" []
  let add (x y : TermExpr) : TermExpr := .app "add" [x, y]
  let neg (x : TermExpr) : TermExpr := .app "neg" [x]
  let mul (x y : TermExpr) : TermExpr := .app "mul" [x, y]
  { typeDecls := [⟨"default", []⟩]
    termDecls :=
      [ ⟨"zero", [], tyDef⟩
      , ⟨"one", [], tyDef⟩
      , ⟨"add", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩], tyDef⟩
      , ⟨"neg", [⟨"x", tyDef⟩], tyDef⟩
      , ⟨"mul", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩], tyDef⟩ ]
    eqDecls :=
      [ ⟨"add_assoc", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩, ⟨"z", tyDef⟩],
          add (add (.var "x") (.var "y")) (.var "z"),
          add (.var "x") (add (.var "y") (.var "z")), tyDef⟩
      , ⟨"add_comm", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩],
          add (.var "x") (.var "y"), add (.var "y") (.var "x"), tyDef⟩
      , ⟨"add_zero", [⟨"x", tyDef⟩], add (.var "x") zero, .var "x", tyDef⟩
      , ⟨"add_neg", [⟨"x", tyDef⟩], add (.var "x") (neg (.var "x")), zero, tyDef⟩
      , ⟨"mul_assoc", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩, ⟨"z", tyDef⟩],
          mul (mul (.var "x") (.var "y")) (.var "z"),
          mul (.var "x") (mul (.var "y") (.var "z")), tyDef⟩
      , ⟨"mul_one_left", [⟨"x", tyDef⟩], mul one (.var "x"), .var "x", tyDef⟩
      , ⟨"mul_one_right", [⟨"x", tyDef⟩], mul (.var "x") one, .var "x", tyDef⟩
      , ⟨"left_distrib", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩, ⟨"z", tyDef⟩],
          mul (.var "x") (add (.var "y") (.var "z")),
          add (mul (.var "x") (.var "y")) (mul (.var "x") (.var "z")), tyDef⟩
      , ⟨"right_distrib", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩, ⟨"z", tyDef⟩],
          mul (add (.var "x") (.var "y")) (.var "z"),
          add (mul (.var "x") (.var "z")) (mul (.var "y") (.var "z")), tyDef⟩ ] }

/-- `ThAdditiveAbelianGroup`: the theory of additive abelian groups (`main.tex:1071`). -/
@[expose] def thAdditiveAbelianGroup : GAT :=
  let tyDef : TypeExpr := ⟨"default", []⟩
  let zero : TermExpr := .app "zero" []
  let add (x y : TermExpr) : TermExpr := .app "add" [x, y]
  let neg (x : TermExpr) : TermExpr := .app "neg" [x]
  { typeDecls := [⟨"default", []⟩]
    termDecls :=
      [ ⟨"zero", [], tyDef⟩
      , ⟨"add", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩], tyDef⟩
      , ⟨"neg", [⟨"x", tyDef⟩], tyDef⟩ ]
    eqDecls :=
      [ ⟨"add_assoc", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩, ⟨"z", tyDef⟩],
          add (add (.var "x") (.var "y")) (.var "z"),
          add (.var "x") (add (.var "y") (.var "z")), tyDef⟩
      , ⟨"add_comm", [⟨"x", tyDef⟩, ⟨"y", tyDef⟩],
          add (.var "x") (.var "y"), add (.var "y") (.var "x"), tyDef⟩
      , ⟨"add_zero", [⟨"x", tyDef⟩], add (.var "x") zero, .var "x", tyDef⟩
      , ⟨"add_neg", [⟨"x", tyDef⟩], add (.var "x") (neg (.var "x")), zero, tyDef⟩ ] }

/-- `ThRing` renamed to carrier `Scalar` and scalar-prefixed operations (`main.tex:1070`). -/
@[expose] def thRingScalar : GAT :=
  thRing.rename
    (fun c ↦ if c == "default" then "Scalar" else c)
    (fun f ↦ "s_" ++ f)

/-- `ThAdditiveAbelianGroup` renamed to carrier `Vector` and vector-prefixed operations
(`main.tex:1071`). -/
@[expose] def thAbGroupVector : GAT :=
  thAdditiveAbelianGroup.rename
    (fun c ↦ if c == "default" then "Vector" else c)
    (fun f ↦ "v_" ++ f)

/-- Pushout base of `ThModule` computed as `unionPushout thRingScalar thAbGroupVector` over
`thEmpty` (`main.tex:1077-1084`). -/
@[expose] def thModuleBase : GAT :=
  unionPushout thRingScalar thAbGroupVector

/-- `ThModule`: left modules over a ring, extending the pushout `thModuleBase` with scalar
multiplication and its four module axioms (`main.tex:1069-1081`). -/
@[expose] def thModule : GAT :=
  let tyS : TypeExpr := ⟨"Scalar", []⟩
  let tyV : TypeExpr := ⟨"Vector", []⟩
  let smul (a v : TermExpr) : TermExpr := .app "smul" [a, v]
  let sAdd (a b : TermExpr) : TermExpr := .app "s_add" [a, b]
  let sMul (a b : TermExpr) : TermExpr := .app "s_mul" [a, b]
  let sOne : TermExpr := .app "s_one" []
  let vAdd (v w : TermExpr) : TermExpr := .app "v_add" [v, w]
  { typeDecls := thModuleBase.typeDecls
    termDecls := thModuleBase.termDecls ++
      [⟨"smul", [⟨"α", tyS⟩, ⟨"v", tyV⟩], tyV⟩]
    eqDecls := thModuleBase.eqDecls ++
      [ ⟨"smul_add_vec", [⟨"α", tyS⟩, ⟨"v", tyV⟩, ⟨"w", tyV⟩],
          smul (.var "α") (vAdd (.var "v") (.var "w")),
          vAdd (smul (.var "α") (.var "v")) (smul (.var "α") (.var "w")), tyV⟩
      , ⟨"smul_add_scalar", [⟨"α", tyS⟩, ⟨"β", tyS⟩, ⟨"v", tyV⟩],
          smul (sAdd (.var "α") (.var "β")) (.var "v"),
          vAdd (smul (.var "α") (.var "v")) (smul (.var "β") (.var "v")), tyV⟩
      , ⟨"smul_mul", [⟨"α", tyS⟩, ⟨"β", tyS⟩, ⟨"v", tyV⟩],
          smul (sMul (.var "α") (.var "β")) (.var "v"),
          smul (.var "α") (smul (.var "β") (.var "v")), tyV⟩
      , ⟨"one_smul", [⟨"v", tyV⟩], smul sOne (.var "v"), .var "v", tyV⟩ ] }

/-! ### Well-Formedness Certificates for Concrete GATs -/

theorem thEmpty_wellFormed : thEmpty.WellFormed :=
  checkGATWellFormed_sound (by decide)

theorem thSet_wellFormed : thSet.WellFormed :=
  checkGATWellFormed_sound (by decide)

theorem thMonoid_wellFormed : thMonoid.WellFormed :=
  checkGATWellFormed_sound (by decide)

theorem thCategory_wellFormed : thCategory.WellFormed :=
  checkGATWellFormed_sound (by decide)

theorem thPreorder_wellFormed : thPreorder.WellFormed :=
  checkGATWellFormed_sound (by decide)

theorem thArith_wellFormed : thArith.WellFormed :=
  checkGATWellFormed_sound (by decide)

theorem thRing_wellFormed : thRing.WellFormed :=
  checkGATWellFormed_sound (by decide)

theorem thAdditiveAbelianGroup_wellFormed : thAdditiveAbelianGroup.WellFormed :=
  checkGATWellFormed_sound (by decide)

theorem thRingScalar_wellFormed : thRingScalar.WellFormed := by
  apply checkGATWellFormed_sound
  simp only [thRingScalar, thRing, GAT.rename_mk, Context.rename_cons, Context.rename_nil,
    TypeExpr.rename_mk, TermExpr.rename_var, TermExpr.rename_app, List.map_cons, List.map_nil]
  decide

theorem thAbGroupVector_wellFormed : thAbGroupVector.WellFormed := by
  apply checkGATWellFormed_sound
  simp only [thAbGroupVector, thAdditiveAbelianGroup, GAT.rename_mk, Context.rename_cons,
    Context.rename_nil, TypeExpr.rename_mk, TermExpr.rename_var, TermExpr.rename_app,
    List.map_cons, List.map_nil]
  decide

/-- The renamed ring and abelian-group theories form a compatible inclusion span over `thEmpty`
(`main.tex:1077-1084`). -/
theorem moduleSpan_compatible : CompatibleSpan thEmpty thRingScalar thAbGroupVector where
  wfA := thEmpty_wellFormed
  wfB := thRingScalar_wellFormed
  wfC := thAbGroupVector_wellFormed
  inclAB := by decide
  inclAC := by decide
  overlapType := by decide
  overlapTerm := by decide

theorem thModuleBase_wellFormed : thModuleBase.WellFormed :=
  unionPushout_wellFormed moduleSpan_compatible

theorem thModule_wellFormed : thModule.WellFormed := by
  apply checkGATWellFormed_sound
  simp only [thModule, thModuleBase, unionPushout_mk, thRingScalar, thAbGroupVector,
    thRing, thAdditiveAbelianGroup, GAT.rename_mk, Context.rename_cons, Context.rename_nil,
    TypeExpr.rename_mk, TermExpr.rename_var, TermExpr.rename_app, List.map_cons, List.map_nil]
  decide

/-- `thRingScalar` and `thAbGroupVector` embed canonically into `thModule`
(`main.tex:1069-1081`). -/
theorem thModule_includes_components :
    (InclTheoryMap.mk thRingScalar thModule).checkValid = true ∧
    (InclTheoryMap.mk thAbGroupVector thModule).checkValid = true := by
  rw [InclTheoryMap.checkValid_eq_true_iff, InclTheoryMap.checkValid_eq_true_iff]
  simp [thModule, thModuleBase, thRingScalar, thAbGroupVector, thRing, thAdditiveAbelianGroup]

/-! ### Context Well-Formedness and Sort-Inference Examples (§2, `main.tex:416-423`, `455-460`) -/

/-- Valid contexts of `ThCategory` from Section 2 (`main.tex:416-420`):
`[]`, `[a::Ob, b::Ob, c::Ob]`, and `[a::Ob, b::Ob, f::Hom(a,b)]`. -/
theorem thCategory_valid_contexts :
    Context.WellFormed thCategory [] ∧
    Context.WellFormed thCategory
      [⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"c", ⟨"Ob", []⟩⟩] ∧
    Context.WellFormed thCategory
      [⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"f", ⟨"Hom", [.var "a", .var "b"]⟩⟩] :=
  ⟨checkCtxWellFormed_sound (by decide),
   checkCtxWellFormed_sound (by decide),
   checkCtxWellFormed_sound (by decide)⟩

/-- Refutation of the invalid context `[f::Hom(a,b), a::Ob, b::Ob]` (`main.tex:420-423`):
`a` and `b` are referenced in `Hom(a, b)` before being introduced. -/
theorem thCategory_invalid_context :
    ¬ Context.WellFormed thCategory
      [⟨"f", ⟨"Hom", [.var "a", .var "b"]⟩⟩, ⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩] := by
  intro hwf
  have h0 := ((Context.wellFormed_iff thCategory _).mp hwf).2 0 (by decide)
  have hva := ((TypeExpr.wellScoped_iff thCategory _ _).mp h0).2.2 "a" (by simp)
  simp at hva

/-- Sort inference classifies `compose(a, b, c, f, g)` as a `"Hom"` (`main.tex:455-460`). -/
theorem inferSort_compose_hom :
    let Γ : Context :=
      [ ⟨"a", ⟨"Ob", []⟩⟩, ⟨"b", ⟨"Ob", []⟩⟩, ⟨"c", ⟨"Ob", []⟩⟩
      , ⟨"f", ⟨"Hom", [.var "a", .var "b"]⟩⟩, ⟨"g", ⟨"Hom", [.var "b", .var "c"]⟩⟩ ]
    inferSort thCategory Γ
      (.app "compose" [.var "a", .var "b", .var "c", .var "f", .var "g"]) = some "Hom" := by
  intro Γ
  rw [inferSort_eq_some_iff]
  exact checkSort_sound (by decide)

/-! ### Standard Arithmetic Models (`ℕ` and `ℤ`) -/

/-- The standard model of `ThArith` on `ℕ` (`main.tex:816-822`). -/
@[expose] def natArithModel : GATModel.{0} thArith where
  Val := Nat
  typePred c _ _ := c = "N"
  termFun f args :=
    match f, args with
    | "Z", [] => 0
    | "S", [n] => n + 1
    | "add", [x, y] => x + y
    | "mul", [x, y] => x * y
    | _, _ => 0
  term_sound td hmem _ _ := by
    simp only [thArith, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp [evalTypeRaw_iff]
  eq_sound eqd hmem ρ _ := by
    simp only [thArith, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Nat.add_assoc, Nat.mul_add, Nat.mul_assoc]

/-- The standard model of `ThArith` on `ℤ` (analogous to `JuliaArith` in `main.tex:1015-1019`). -/
@[expose] def intArithModel : GATModel.{0} thArith where
  Val := Int
  typePred c _ _ := c = "N"
  termFun f args :=
    match f, args with
    | "Z", [] => 0
    | "S", [n] => n + 1
    | "add", [x, y] => x + y
    | "mul", [x, y] => x * y
    | _, _ => 0
  term_sound td hmem _ _ := by
    simp only [thArith, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp [evalTypeRaw_iff]
  eq_sound eqd hmem ρ _ := by
    simp only [thArith, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Int.add_assoc, Int.mul_add, Int.mul_assoc]

@[simp] theorem natArithModel_typePred (c : String) (args : List natArithModel.Val)
    (v : natArithModel.Val) : natArithModel.typePred c args v = (c = "N") := rfl

/-- Evaluating `Z()` in `natArithModel` returns `0`. -/
theorem natArithModel_evalTerm_Z (ρ : String → natArithModel.Val) :
    natArithModel.evalTerm ρ (.app "Z" []) = (0 : Nat) := by
  rw [GATModel.evalTerm_app]; rfl

/-- Evaluating `S(t)` in `natArithModel` adds `1`. -/
theorem natArithModel_evalTerm_S (ρ : String → natArithModel.Val) (t : TermExpr) :
    natArithModel.evalTerm ρ (.app "S" [t]) = Nat.add (natArithModel.evalTerm ρ t) 1 := by
  rw [GATModel.evalTerm_app]; rfl

/-- Evaluating `add(t₁, t₂)` in `natArithModel` adds the values of `t₁` and `t₂`. -/
theorem natArithModel_evalTerm_add (ρ : String → natArithModel.Val) (t₁ t₂ : TermExpr) :
    natArithModel.evalTerm ρ (.app "add" [t₁, t₂]) =
      Nat.add (natArithModel.evalTerm ρ t₁) (natArithModel.evalTerm ρ t₂) := by
  rw [GATModel.evalTerm_app]; rfl

/-- Evaluating `Z()` in `intArithModel` returns `0`. -/
theorem intArithModel_evalTerm_Z (ρ : String → Int) :
    intArithModel.evalTerm ρ (.app "Z" []) = (0 : Int) :=
  (GATModel.evalTerm_app intArithModel ρ "Z" []).trans rfl

/-- Evaluating `S(t)` in `intArithModel` adds `1`. -/
theorem intArithModel_evalTerm_S (ρ : String → Int) (t : TermExpr) :
    intArithModel.evalTerm ρ (.app "S" [t]) = Int.add (intArithModel.evalTerm ρ t) 1 :=
  (GATModel.evalTerm_app intArithModel ρ "S" [t]).trans rfl

/-- Evaluating `add(t₁, t₂)` in `intArithModel` adds the values of `t₁` and `t₂`. -/
theorem intArithModel_evalTerm_add (ρ : String → Int) (t₁ t₂ : TermExpr) :
    intArithModel.evalTerm ρ (.app "add" [t₁, t₂]) =
      Int.add (intArithModel.evalTerm ρ t₁) (intArithModel.evalTerm ρ t₂) :=
  (GATModel.evalTerm_app intArithModel ρ "add" [t₁, t₂]).trans rfl

/-- Evaluating `mul(t₁, t₂)` in `intArithModel` multiplies the values of `t₁` and `t₂`. -/
theorem intArithModel_evalTerm_mul (ρ : String → Int) (t₁ t₂ : TermExpr) :
    intArithModel.evalTerm ρ (.app "mul" [t₁, t₂]) =
      Int.mul (intArithModel.evalTerm ρ t₁) (intArithModel.evalTerm ρ t₂) :=
  (GATModel.evalTerm_app intArithModel ρ "mul" [t₁, t₂]).trans rfl

end Papers.arxiv_2404_04837
