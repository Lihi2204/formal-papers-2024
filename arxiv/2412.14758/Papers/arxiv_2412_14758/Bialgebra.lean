module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Semantic Foundations of Reductive Reasoning", arXiv:2412.14758,
   https://arxiv.org/abs/2412.14758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monad.Endofunctor.Bialgebra

/-!
# Turi–Plotkin Bialgebras for `List` and `Finset`

Local compatibility aliases and bridge lemmas supporting `Papers.arxiv_2412_14758.Operational` on
top of `PaperLib.CategoryTheory.Monad.Endofunctor.Bialgebra`.
-/

public section

namespace Papers.arxiv_2412_14758.CategoryTheory

open _root_.CategoryTheory

universe u v

/-- Alias for `PaperLib.CategoryTheory.finsetFunctor`. -/
noncomputable abbrev finsetFunctor : Type u ⥤ Type u := PaperLib.CategoryTheory.finsetFunctor

/-- Alias for `PaperLib.CategoryTheory.mem_finsetFunctor_map_iff`. -/
lemma mem_finsetFunctor_map_iff {X Y : Type u} (f : X ⟶ Y) (s : Finset X) (y : Y) :
    y ∈ (dsimp% finsetFunctor.map f s : Finset Y) ↔ ∃ x ∈ s, f x = y :=
  PaperLib.CategoryTheory.mem_finsetFunctor_map_iff f s y

/-- Alias for `PaperLib.CategoryTheory.listFunctor`. -/
abbrev listFunctor : Type u ⥤ Type u := PaperLib.CategoryTheory.listFunctor

/-- Alias for `PaperLib.CategoryTheory.listFunctor_map_apply`. -/
lemma listFunctor_map_apply {X Y : Type u} (f : X ⟶ Y) (l : List X) :
    (dsimp% listFunctor.map f l) = List.map f l :=
  PaperLib.CategoryTheory.listFunctor_map_apply f l

/-- Alias for `PaperLib.CategoryTheory.listMonad`. -/
abbrev listMonad : Monad (Type u) := PaperLib.CategoryTheory.listMonad

/-- Alias for `PaperLib.CategoryTheory.FunctorDistributiveLaw`: a distributive law between
endofunctors `F` and `G` on `C`, given by a natural transformation `G ⋙ F ⟶ F ⋙ G`. -/
abbrev FunctorDistributiveLaw {C : Type u} [Category.{v} C] (F G : C ⥤ C) :=
  PaperLib.CategoryTheory.FunctorDistributiveLaw F G

/-- Alias for `PaperLib.CategoryTheory.Bialgebra`: a Turi–Plotkin `λ`-bialgebra for a functor
distributive law `lam : FunctorDistributiveLaw F G`. -/
abbrev Bialgebra {C : Type u} [Category.{v} C] {F G : C ⥤ C}
    (lam : FunctorDistributiveLaw F G) :=
  PaperLib.CategoryTheory.Bialgebra lam

/-- Alias for `PaperLib.CategoryTheory.MonadEndofunctorDistributiveLaw`: a Turi–Plotkin
distributive law of a monad `T` over an endofunctor `G`, carrying naturality together with the
monad unit (`unit_law`) and multiplication (`mul_law`) coherence axioms. -/
abbrev MonadFunctorDistributiveLaw {C : Type u} [Category.{v} C]
    (T : Monad C) (G : C ⥤ C) :=
  PaperLib.CategoryTheory.MonadEndofunctorDistributiveLaw T G

/-- Pointwise finite Cartesian product distributing `List` over `Finset`. -/
noncomputable abbrev listFinsetDist {X : Type u} (L : List (Finset X)) : Finset (List X) :=
  PaperLib.CategoryTheory.listFinsetDist X L

/-- Empty-list value of `listFinsetDist`. -/
lemma listFinsetDist_nil (X : Type u) :
    listFinsetDist ([] : List (Finset X)) = ({[]} : Finset (List X)) :=
  PaperLib.CategoryTheory.listFinsetDist_nil X

/-- Membership characterization for `listFinsetDist`. -/
lemma mem_listFinsetDist_iff {X : Type u} (L : List (Finset X)) (l : List X) :
    l ∈ listFinsetDist L ↔ List.Forall₂ (· ∈ ·) l L :=
  PaperLib.CategoryTheory.mem_listFinsetDist_iff l L

/-- Distributive law `listMonad ∘ finsetFunctor ⟶ finsetFunctor ∘ listMonad`, satisfying
naturality, `unit_law`, and `mul_law`. -/
noncomputable abbrev listFinsetDistributiveLaw :
    MonadFunctorDistributiveLaw listMonad.{u} finsetFunctor.{u} :=
  PaperLib.CategoryTheory.listFinsetDistributiveLaw.{u}

/-- Naturality of `listFinsetDist`. -/
lemma listFinsetDist_naturality {X Y : Type u} (f : X ⟶ Y) :
    (finsetFunctor ⋙ (listMonad : Type u ⥤ Type u)).map f ≫
      TypeCat.ofHom (listFinsetDist (X := Y)) =
    TypeCat.ofHom (listFinsetDist (X := X)) ≫
      ((listMonad : Type u ⥤ Type u) ⋙ finsetFunctor).map f :=
  listFinsetDistributiveLaw.app_naturality f

/-- Component evaluation of `listFinsetDistributiveLaw`. -/
lemma listFinsetDistributiveLaw_app_apply (X : Type u) (L : List (Finset X)) :
    (dsimp% listFinsetDistributiveLaw.app X L) = listFinsetDist L :=
  PaperLib.CategoryTheory.listFinsetDistributiveLaw_app_apply X L

/-- Free coalgebra map on `List X` induced by a one-step destructor `d : X → Finset (List X)`. -/
noncomputable abbrev listFinsetFreeCoalg {X : Type u} (d : X → Finset (List X)) (S : List X) :
    Finset (List X) :=
  PaperLib.CategoryTheory.listFinsetFreeCoalg d S

/-- Membership characterization for `listFinsetFreeCoalg`. -/
lemma mem_listFinsetFreeCoalg_iff {X : Type u} (d : X → Finset (List X))
    (S S' : List X) :
    S' ∈ listFinsetFreeCoalg d S ↔
      ∃ L : List (List X), List.Forall₂ (fun w g ↦ w ∈ d g) L S ∧ L.flatten = S' :=
  PaperLib.CategoryTheory.mem_listFinsetFreeCoalg_iff d S S'

/-- Free Turi–Plotkin bialgebra over `listFinsetDistributiveLaw` generated by a one-step
destructor `d : X → Finset (List X)`. -/
@[expose]
noncomputable def listFinsetFreeBialgebra {X : Type u} (d : X → Finset (List X)) :
    Bialgebra listFinsetDistributiveLaw.{u}.toFunctorDistributiveLaw :=
  PaperLib.CategoryTheory.listFinsetFreeBialgebra d

/-- Carrier of `listFinsetFreeBialgebra d` is `List X`. -/
lemma listFinsetFreeBialgebra_X {X : Type u} (d : X → Finset (List X)) :
    (listFinsetFreeBialgebra d).X = List X :=
  PaperLib.CategoryTheory.listFinsetFreeBialgebra_X d

/-- Algebra map of `listFinsetFreeBialgebra d` is `List.flatten`. -/
lemma listFinsetFreeBialgebra_alg_apply {X : Type u} (d : X → Finset (List X))
    (L : List (List X)) :
    (dsimp% (listFinsetFreeBialgebra d).alg L) = L.flatten :=
  PaperLib.CategoryTheory.listFinsetFreeBialgebra_alg_apply d L

/-- Coalgebra map of `listFinsetFreeBialgebra d` is `listFinsetFreeCoalg d`. -/
lemma listFinsetFreeBialgebra_coalg_apply {X : Type u} (d : X → Finset (List X))
    (S : List X) :
    (dsimp% (listFinsetFreeBialgebra d).coalg S : Finset (List X)) =
      listFinsetFreeCoalg d S :=
  PaperLib.CategoryTheory.listFinsetFreeBialgebra_coalg_apply d S

/-- General membership characterization for `(listFinsetFreeBialgebra d).coalg`. -/
lemma mem_listFinsetFreeBialgebra_coalg_iff {X : Type u} (d : X → Finset (List X))
    (S S' : List X) :
    S' ∈ (dsimp% (listFinsetFreeBialgebra d).coalg S : Finset (List X)) ↔
      ∃ L : List (List X), List.Forall₂ (fun w g ↦ w ∈ d g) L S ∧ L.flatten = S' :=
  PaperLib.CategoryTheory.mem_listFinsetFreeBialgebra_coalg_iff d S S'

/-- Empty-state membership characterization for `(listFinsetFreeBialgebra d).coalg`. -/
lemma mem_listFinsetFreeBialgebra_coalg_nil_iff {X : Type u} (d : X → Finset (List X))
    (S' : List X) :
    S' ∈ (dsimp% (listFinsetFreeBialgebra d).coalg [] : Finset (List X)) ↔ S' = [] :=
  PaperLib.CategoryTheory.mem_listFinsetFreeBialgebra_coalg_nil_iff d S'

end Papers.arxiv_2412_14758.CategoryTheory
