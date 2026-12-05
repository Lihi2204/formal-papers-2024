module

/- Source paper attribution (adapted work):
   Auxiliary Turi–Plotkin bialgebra infrastructure for: Alexander V. Gheorghiu, David J. Pym,
   "Semantic Foundations of Reductive Reasoning", arXiv:2412.14758,
   https://arxiv.org/abs/2412.14758.
-/

public import PaperLib.CategoryTheory.Monad.Endofunctor.FinalSequence

/-!
# Turi–Plotkin Bialgebras for `List` and `Finset`

Local bialgebra infrastructure supporting `Papers.arxiv_2412_14758.Operational` on top of
`PaperLib.CategoryTheory.Monad.Endofunctor.FinalSequence`.
-/

@[expose] public section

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

/-- A distributive law between endofunctors `F` and `G` on `C` is a natural transformation
`G ⋙ F ⟶ F ⋙ G` (whose component at `X` is `F(G(X)) ⟶ G(F(X))`). -/
abbrev FunctorDistributiveLaw {C : Type u} [Category.{v} C] (F G : C ⥤ C) :=
  G ⋙ F ⟶ F ⋙ G

/-- A Turi–Plotkin `λ`-bialgebra for a functor distributive law `lam : G ⋙ F ⟶ F ⋙ G`, consisting
of a carrier `X`, an `F`-algebra `alg : F.obj X ⟶ X`, a `G`-coalgebra `coalg : X ⟶ G.obj X`,
and the pentagonal compatibility law `alg ≫ coalg = F.map coalg ≫ lam.app X ≫ G.map alg`. -/
structure Bialgebra {C : Type u} [Category.{v} C] {F G : C ⥤ C}
    (lam : FunctorDistributiveLaw F G) where
  /-- Carrier object of the bialgebra. -/
  X : C
  /-- `F`-algebra structure map `F(X) ⟶ X`. -/
  alg : F.obj X ⟶ X
  /-- `G`-coalgebra structure map `X ⟶ G(X)`. -/
  coalg : X ⟶ G.obj X
  /-- Pentagonal bialgebra compatibility law. -/
  pentagon : alg ≫ coalg = F.map coalg ≫ lam.app X ≫ G.map alg

/-- Distributive law of a monad `T` over an endofunctor `G`. -/
structure MonadFunctorDistributiveLaw {C : Type u} [Category.{v} C]
    (T : Monad C) (G : C ⥤ C) where
  /-- Underlying functor distributive law `G ⋙ T ⟶ T ⋙ G`. -/
  toFunctorDistributiveLaw : FunctorDistributiveLaw (T : C ⥤ C) G

/-- Component `X` of a monad-over-functor distributive law. -/
abbrev MonadFunctorDistributiveLaw.app {C : Type u} [Category.{v} C]
    {T : Monad C} {G : C ⥤ C} (lam : MonadFunctorDistributiveLaw T G) (X : C) :
    (G ⋙ (T : C ⥤ C)).obj X ⟶ ((T : C ⥤ C) ⋙ G).obj X :=
  lam.toFunctorDistributiveLaw.app X

/-- Pointwise finite Cartesian product distributing `List` over `Finset`. -/
noncomputable def listFinsetDist {X : Type u} : List (Finset X) → Finset (List X)
  | [] => {[]}
  | s :: ss =>
    @Finset.biUnion X (List X) (Classical.decEq _) s
      (fun x ↦ @Finset.image (List X) (List X) (Classical.decEq _) (x :: ·) (listFinsetDist ss))

/-- Empty-list value of `listFinsetDist`. -/
lemma listFinsetDist_nil (X : Type u) :
    listFinsetDist ([] : List (Finset X)) = ({[]} : Finset (List X)) := rfl

/-- Membership characterization for `listFinsetDist`. -/
lemma mem_listFinsetDist_iff {X : Type u} :
    ∀ (L : List (Finset X)) (l : List X),
      l ∈ listFinsetDist L ↔ List.Forall₂ (· ∈ ·) l L
  | [], l => by
    simp [listFinsetDist]
  | s :: ss, l => by
    classical
    simp only [listFinsetDist, Finset.mem_biUnion, Finset.mem_image, mem_listFinsetDist_iff ss]
    constructor
    · rintro ⟨x, hxs, t, ht, rfl⟩
      exact List.Forall₂.cons hxs ht
    · intro h
      cases h with
      | cons hx ht => exact ⟨_, hx, _, ht, rfl⟩

/-- Naturality of `listFinsetDist`. -/
lemma listFinsetDist_naturality {X Y : Type u} (f : X ⟶ Y) :
    (finsetFunctor ⋙ (listMonad : Type u ⥤ Type u)).map f ≫
      TypeCat.ofHom (listFinsetDist (X := Y)) =
    TypeCat.ofHom (listFinsetDist (X := X)) ≫
      ((listMonad : Type u ⥤ Type u) ⋙ finsetFunctor).map f := by
  apply TypeCat.Hom.ext
  apply TypeCat.Fun.ext
  funext L
  refine Finset.ext fun l' ↦ ?_
  change l' ∈ listFinsetDist (L.map (fun s : Finset X ↦
        (dsimp% finsetFunctor.map f s : Finset Y))) ↔
      l' ∈ (dsimp% finsetFunctor.map (listFunctor.map f) (listFinsetDist L) : Finset (List Y))
  refine (mem_listFinsetDist_iff _ _).trans (Iff.trans ?_ (mem_finsetFunctor_map_iff _ _ _).symm)
  constructor
  · intro h
    induction L generalizing l' with
    | nil =>
      cases h
      exact ⟨[], (mem_listFinsetDist_iff [] []).mpr List.Forall₂.nil, rfl⟩
    | cons s ss ih =>
      cases h with
      | cons hy htail =>
        obtain ⟨x, hxs, rfl⟩ := (mem_finsetFunctor_map_iff f s _).mp hy
        obtain ⟨t, ht, rfl⟩ := ih _ htail
        refine ⟨x :: t, (mem_listFinsetDist_iff (s :: ss) (x :: t)).mpr
          (List.Forall₂.cons hxs ((mem_listFinsetDist_iff ss t).mp ht)), rfl⟩
  · rintro ⟨l, hl, rfl⟩
    have hfl := (mem_listFinsetDist_iff L l).mp hl
    clear hl
    change List.Forall₂ (· ∈ ·) (List.map f l) _
    induction hfl with
    | nil => exact List.Forall₂.nil
    | cons hx _ ih =>
      exact List.Forall₂.cons ((mem_finsetFunctor_map_iff f _ _).mpr ⟨_, hx, rfl⟩) ih

/-- Distributive law `listMonad ∘ finsetFunctor ⟶ finsetFunctor ∘ listMonad`. -/
noncomputable def listFinsetDistributiveLaw :
    MonadFunctorDistributiveLaw listMonad.{u} finsetFunctor.{u} where
  toFunctorDistributiveLaw :=
    { app X := TypeCat.ofHom (listFinsetDist (X := X))
      naturality _ _ f := listFinsetDist_naturality f }

/-- Component evaluation of `listFinsetDistributiveLaw`. -/
lemma listFinsetDistributiveLaw_app_apply (X : Type u) (L : List (Finset X)) :
    (dsimp% listFinsetDistributiveLaw.app X L) = listFinsetDist L := rfl

/-- Free coalgebra map on `List X` induced by a one-step destructor `d : X → Finset (List X)`. -/
noncomputable def listFinsetFreeCoalg {X : Type u} (d : X → Finset (List X)) (S : List X) :
    Finset (List X) :=
  @Finset.image (List (List X)) (List X) (Classical.decEq _) List.flatten
    (listFinsetDist (S.map d))

/-- Membership characterization for `listFinsetFreeCoalg`. -/
lemma mem_listFinsetFreeCoalg_iff {X : Type u} (d : X → Finset (List X))
    (S S' : List X) :
    S' ∈ listFinsetFreeCoalg d S ↔
      ∃ L : List (List X), List.Forall₂ (fun w g ↦ w ∈ d g) L S ∧ L.flatten = S' := by
  classical
  simp only [listFinsetFreeCoalg, Finset.mem_image, mem_listFinsetDist_iff,
    List.forall₂_map_right_iff]

/-- Helper splitting `List.Forall₂` across `List.append`. -/
private lemma forall₂_append_right_iff {α β : Type u} {R : α → β → Prop}
    {l : List α} {s₁ s₂ : List β} :
    List.Forall₂ R l (s₁ ++ s₂) ↔
      ∃ l₁ l₂, l = l₁ ++ l₂ ∧ List.Forall₂ R l₁ s₁ ∧ List.Forall₂ R l₂ s₂ := by
  induction s₁ generalizing l with
  | nil =>
    refine ⟨fun h ↦ ⟨[], l, rfl, List.Forall₂.nil, h⟩, ?_⟩
    rintro ⟨l₁, l₂, rfl, h₁, h₂⟩
    cases h₁
    exact h₂
  | cons b bs ih =>
    constructor
    · intro h
      cases h with
      | cons hab htail =>
        obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := ih.mp htail
        exact ⟨_ :: l₁, l₂, rfl, List.Forall₂.cons hab h₁, h₂⟩
    · rintro ⟨l₁, l₂, rfl, h₁, h₂⟩
      cases h₁ with
      | cons hab h₁' =>
        exact List.Forall₂.cons hab (ih.mpr ⟨_, l₂, rfl, h₁', h₂⟩)

/-- Helper splitting `List.Forall₂` across `List.flatten`. -/
private lemma exists_forall₂_flatten_iff {X : Type u} (d : X → Finset (List X))
    (LL : List (List X)) (S' : List X) :
    (∃ L : List (List X), List.Forall₂ (fun w g ↦ w ∈ d g) L LL.flatten ∧ L.flatten = S') ↔
      ∃ Ts : List (List X),
        List.Forall₂ (fun t s ↦ t ∈ listFinsetFreeCoalg d s) Ts LL ∧ Ts.flatten = S' := by
  induction LL generalizing S' with
  | nil =>
    constructor
    · rintro ⟨L, hL, rfl⟩
      cases hL
      exact ⟨[], List.Forall₂.nil, rfl⟩
    · rintro ⟨Ts, hTs, rfl⟩
      cases hTs
      exact ⟨[], List.Forall₂.nil, rfl⟩
  | cons s ss ih =>
    constructor
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨L₁, L₂, rfl, hL₁, hL₂⟩ := forall₂_append_right_iff.mp hL
      obtain ⟨Ts, hTs, hTsFlat⟩ := (ih L₂.flatten).mp ⟨L₂, hL₂, rfl⟩
      refine ⟨L₁.flatten :: Ts, List.Forall₂.cons ?_ hTs, ?_⟩
      · exact (mem_listFinsetFreeCoalg_iff d s L₁.flatten).mpr ⟨L₁, hL₁, rfl⟩
      · simp [hTsFlat]
    · rintro ⟨Ts, hTs, rfl⟩
      cases hTs with
      | cons ht hTs' =>
        obtain ⟨L₁, hL₁, rfl⟩ := (mem_listFinsetFreeCoalg_iff d s _).mp ht
        obtain ⟨L₂, hL₂, hL₂Flat⟩ := (ih _).mpr ⟨_, hTs', rfl⟩
        refine ⟨L₁ ++ L₂, forall₂_append_right_iff.mpr ⟨L₁, L₂, rfl, hL₁, hL₂⟩, ?_⟩
        simp [hL₂Flat]

/-- Free Turi–Plotkin bialgebra over `listFinsetDistributiveLaw` generated by a one-step
destructor `d : X → Finset (List X)`. -/
noncomputable def listFinsetFreeBialgebra {X : Type u} (d : X → Finset (List X)) :
    Bialgebra listFinsetDistributiveLaw.{u}.toFunctorDistributiveLaw where
  X := List X
  alg := TypeCat.ofHom List.flatten
  coalg := TypeCat.ofHom (listFinsetFreeCoalg d)
  pentagon := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext LL
    refine Finset.ext fun S' ↦ ?_
    change S' ∈ listFinsetFreeCoalg d LL.flatten ↔
      S' ∈ (dsimp% finsetFunctor.map (TypeCat.ofHom List.flatten)
        (listFinsetDist (LL.map (listFinsetFreeCoalg d))) : Finset (List X))
    refine (mem_listFinsetFreeCoalg_iff d LL.flatten S').trans
      (Iff.trans ?_ (mem_finsetFunctor_map_iff _ _ _).symm)
    refine (exists_forall₂_flatten_iff d LL S').trans ?_
    constructor
    · rintro ⟨Ts, hTs, hflat⟩
      exact ⟨Ts, (mem_listFinsetDist_iff _ Ts).mpr
        ((List.forall₂_map_right_iff (R := (· ∈ ·))).mpr hTs), hflat⟩
    · rintro ⟨Ts, hTs, hflat⟩
      exact ⟨Ts, (List.forall₂_map_right_iff (R := (· ∈ ·))).mp
        ((mem_listFinsetDist_iff _ Ts).mp hTs), hflat⟩

/-- Carrier of `listFinsetFreeBialgebra d` is `List X`. -/
lemma listFinsetFreeBialgebra_X {X : Type u} (d : X → Finset (List X)) :
    (listFinsetFreeBialgebra d).X = List X := rfl

/-- Algebra map of `listFinsetFreeBialgebra d` is `List.flatten`. -/
lemma listFinsetFreeBialgebra_alg_apply {X : Type u} (d : X → Finset (List X))
    (L : List (List X)) :
    (dsimp% (listFinsetFreeBialgebra d).alg L) = L.flatten := rfl

/-- Coalgebra map of `listFinsetFreeBialgebra d` is `listFinsetFreeCoalg d`. -/
lemma listFinsetFreeBialgebra_coalg_apply {X : Type u} (d : X → Finset (List X))
    (S : List X) :
    (dsimp% (listFinsetFreeBialgebra d).coalg S : Finset (List X)) =
      listFinsetFreeCoalg d S := rfl

/-- General membership characterization for `(listFinsetFreeBialgebra d).coalg`. -/
lemma mem_listFinsetFreeBialgebra_coalg_iff {X : Type u} (d : X → Finset (List X))
    (S S' : List X) :
    S' ∈ (dsimp% (listFinsetFreeBialgebra d).coalg S : Finset (List X)) ↔
      ∃ L : List (List X), List.Forall₂ (fun w g ↦ w ∈ d g) L S ∧ L.flatten = S' :=
  mem_listFinsetFreeCoalg_iff d S S'

/-- Empty-state membership characterization for `(listFinsetFreeBialgebra d).coalg`. -/
lemma mem_listFinsetFreeBialgebra_coalg_nil_iff {X : Type u} (d : X → Finset (List X))
    (S' : List X) :
    S' ∈ (dsimp% (listFinsetFreeBialgebra d).coalg [] : Finset (List X)) ↔ S' = [] := by
  refine (mem_listFinsetFreeBialgebra_coalg_iff d [] S').trans ?_
  constructor
  · rintro ⟨L, hL, rfl⟩
    cases hL
    rfl
  · rintro rfl
    exact ⟨[], List.Forall₂.nil, rfl⟩

end Papers.arxiv_2412_14758.CategoryTheory
