module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Damato, Thorsten Altenkirch, Axel
   Ljungström, "Formalising Inductive and Coinductive Containers", arXiv:2409.02603 (ITP 2025
   camera-ready revision, July 2025), https://arxiv.org/abs/2409.02603. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.PFunctor.Multivariate.Basic
public import Mathlib.Data.PFunctor.Univariate.M

/-!
# Indexed Containers, Split Containers, and Unary Fixed Points

This module formalizes Section 2.3 of *Formalising Inductive and Coinductive Containers*
(`arXiv:2409.02603`) on canonical Mathlib carriers (`PFunctor`, `MvPFunctor`, `WType`,
`PFunctor.M`, `CategoryTheory.Endofunctor.Algebra`, and `CategoryTheory.Endofunctor.Coalgebra`):

- Arbitrary `I`-ary containers `IndexedContainer`, their functor action `IndexedContainer.Obj` and
  `IndexedContainer.map`, and bridges to `PFunctor` (`I = PUnit`) and `MvPFunctor` (`I = Fin2 n`).
- The list container `listPFunctor` (`⟨ℕ, Fin⟩`) and equivalence `listPFunctorEquivList`.
- Split `(I + 1)`-ary containers `SplitObj`, `splitMap`, `splitPFunctor`, `splitFunctor`, and the
  list signature functor equivalence `listSplitEquiv`.
- Algebras and coalgebras of a `PFunctor` (`PFunctorAlg`, `PFunctorCoalg`), initiality and
  terminality, bridges to Mathlib's `CategoryTheory.Endofunctor.{Algebra, Coalgebra}`, and the
  unary initial-algebra / terminal-coalgebra theorems for `WType` and `PFunctor.M`.

## Main declarations

- `Papers.arxiv_2409_02603.IndexedContainer`, `Papers.arxiv_2409_02603.IndexedContainer.Obj`,
  `Papers.arxiv_2409_02603.IndexedContainer.map`: `I`-ary containers and container functors.
- `Papers.arxiv_2409_02603.listPFunctorEquivList`: `listPFunctor.Obj α ≃ List α`.
- `Papers.arxiv_2409_02603.SplitObj`, `Papers.arxiv_2409_02603.splitMap`,
  `Papers.arxiv_2409_02603.splitPFunctor`, `Papers.arxiv_2409_02603.splitFunctor`:
  `(I + 1)`-ary containers split at their last argument.
- `Papers.arxiv_2409_02603.wType_isInitialAlg`,
  `Papers.arxiv_2409_02603.mType_isTerminalCoalg`: `WType` as initial algebra and
  `PFunctor.M` as terminal coalgebra of a unary container functor.

## Source correspondence

- `sections/background.tex`:
  - `\label{subsec-containers}`, `\label{def:container}`: `IndexedContainer.toPFunctor`,
    `IndexedContainer.ofPFunctor`.
  - `I`-ary container definition and `\label{defn:cont-func}`: `IndexedContainer`,
    `IndexedContainer.Obj`, `IndexedContainer.map`, `IndexedContainer.map_id`,
    `IndexedContainer.map_comp`.
  - `\label{ex:list-N-Fin}`: `listPFunctor`, `listPFunctorEquivList`.
  - `\eqref{eqn:cont-func}` and `\label{example:list-param}`: `SplitObj`, `splitMap`,
    `splitPFunctor`, `splitFunctor`, `listSplitEquiv`.
  - `\label{def:algebras}` and initial/terminal definitions: `PFunctorAlg`, `PFunctorAlgHom`,
    `IsInitialPFunctorAlg`, `PFunctorCoalg`, `PFunctorCoalgHom`, `IsTerminalPFunctorCoalg`,
    `wType_isInitialAlg`, `wType_isInitial`, `mType_isTerminalCoalg`, `mType_isTerminal`.
-/

@[expose] public section

namespace Papers.arxiv_2409_02603

open CategoryTheory CategoryTheory.Limits

universe u v w uA uB uI uS uP uQ uX uY uZ

section IndexedContainers

/-- An `I`-ary container (indexed polynomial functor) `S ◁ P` with shape type `Shape` and position
family `Pos : I → Shape → Type uP`. -/
@[ext]
structure IndexedContainer (I : Type uI) where
  /-- Type of shapes `S`. -/
  Shape : Type uS
  /-- Position family `P : I → S → Type uP`. -/
  Pos : I → Shape → Type uP

namespace IndexedContainer

/-- Object action `⟦ C ⟧ X := Σ s : C.Shape, ∀ i : I, C.Pos i s → X i` of an `I`-ary
container on an `I`-indexed family of types `X : I → Type uX`. -/
def Obj {I : Type uI} (C : IndexedContainer.{uI, uS, uP} I) (X : I → Type uX) :
    Type (max uI uS uP uX) :=
  Σ s : C.Shape, ∀ i : I, C.Pos i s → X i

/-- Definitional unfolding of `IndexedContainer.Obj`. -/
lemma obj_def {I : Type uI} (C : IndexedContainer.{uI, uS, uP} I) (X : I → Type uX) :
    C.Obj X = (Σ s : C.Shape, ∀ i : I, C.Pos i s → X i) :=
  rfl

/-- Constructor for `C.Obj X`. -/
@[match_pattern]
def Obj.mk {I : Type uI} {C : IndexedContainer.{uI, uS, uP} I} {X : I → Type uX}
    (s : C.Shape) (f : ∀ i : I, C.Pos i s → X i) : C.Obj X :=
  ⟨s, f⟩

/-- Shape projection of `C.Obj X`. -/
def Obj.shape {I : Type uI} {C : IndexedContainer.{uI, uS, uP} I} {X : I → Type uX}
    (x : C.Obj X) : C.Shape :=
  x.1

/-- Payload projection of `C.Obj X`. -/
def Obj.payload {I : Type uI} {C : IndexedContainer.{uI, uS, uP} I} {X : I → Type uX}
    (x : C.Obj X) : ∀ i : I, C.Pos i x.shape → X i :=
  x.2

@[simp, grind =]
lemma Obj.shape_mk {I : Type uI} {C : IndexedContainer.{uI, uS, uP} I} {X : I → Type uX}
    (s : C.Shape) (f : ∀ i : I, C.Pos i s → X i) : (Obj.mk s f).shape = s :=
  rfl

@[simp, grind =]
lemma Obj.payload_mk {I : Type uI} {C : IndexedContainer.{uI, uS, uP} I} {X : I → Type uX}
    (s : C.Shape) (f : ∀ i : I, C.Pos i s → X i) : (Obj.mk s f).payload = f :=
  rfl

@[simp]
lemma Obj.eta {I : Type uI} {C : IndexedContainer.{uI, uS, uP} I} {X : I → Type uX}
    (x : C.Obj X) : Obj.mk x.shape x.payload = x :=
  rfl

/-- Morphism action `⟦ C ⟧ f` on an `I`-indexed family of maps `f : ∀ i, X i → Y i`. -/
def map {I : Type uI} (C : IndexedContainer.{uI, uS, uP} I) {X : I → Type uX} {Y : I → Type uY}
    (f : ∀ i : I, X i → Y i) : C.Obj X → C.Obj Y
  | ⟨s, g⟩ => ⟨s, fun i p => f i (g i p)⟩

@[simp, grind =]
lemma map_mk {I : Type uI} (C : IndexedContainer.{uI, uS, uP} I) {X : I → Type uX}
    {Y : I → Type uY} (f : ∀ i : I, X i → Y i) (s : C.Shape)
    (g : ∀ i : I, C.Pos i s → X i) :
    C.map f (Obj.mk s g) = Obj.mk s (fun i p => f i (g i p)) :=
  rfl

/-- Identity functor law for `IndexedContainer.map`. -/
@[simp]
theorem map_id {I : Type uI} (C : IndexedContainer.{uI, uS, uP} I) {X : I → Type uX}
    (x : C.Obj X) : C.map (fun _ => id) x = x := by
  cases x
  rfl

/-- Composition functor law for `IndexedContainer.map`. -/
@[simp]
theorem map_comp {I : Type uI} (C : IndexedContainer.{uI, uS, uP} I)
    {X : I → Type uX} {Y : I → Type uY} {Z : I → Type uZ}
    (f : ∀ i : I, X i → Y i) (g : ∀ i : I, Y i → Z i) (x : C.Obj X) :
    C.map (fun i x => g i (f i x)) x = C.map g (C.map f x) := by
  cases x
  rfl

/-- Convert a `PUnit`-indexed container into Mathlib's canonical unary `PFunctor`. -/
def toPFunctor (C : IndexedContainer.{u, uS, uP} PUnit.{u + 1}) : PFunctor.{uS, uP} where
  A := C.Shape
  B := C.Pos PUnit.unit

/-- Convert Mathlib's canonical unary `PFunctor` into a `PUnit`-indexed container. -/
def ofPFunctor (P : PFunctor.{uA, uB}) : IndexedContainer.{u, uA, uB} PUnit.{u + 1} where
  Shape := P.A
  Pos _ a := P.B a

/-- Equivalence between `C.Obj (fun _ => X)` and `(C.toPFunctor).Obj X` for a unary
(`PUnit`-indexed) container. -/
def objEquivPFunctor (C : IndexedContainer.{u, uS, uP} PUnit.{u + 1}) (X : Type uX) :
    C.Obj (fun _ => X) ≃ C.toPFunctor.Obj X where
  toFun p := PFunctor.Obj.mk p.1 (p.2 PUnit.unit)
  invFun p := ⟨p.1, fun | PUnit.unit, q => p.2 q⟩
  left_inv p := by
    rcases p with ⟨s, g⟩
    refine Sigma.ext rfl ?_
    refine heq_of_eq ?_
    funext i q
    cases i
    rfl
  right_inv p := by
    cases p
    rfl

/-- Naturality of `objEquivPFunctor` with respect to maps `f : X → Y`. -/
theorem objEquivPFunctor_map (C : IndexedContainer.{u, uS, uP} PUnit.{u + 1})
    {X : Type uX} {Y : Type uY} (f : X → Y) (x : C.Obj (fun _ => X)) :
    C.objEquivPFunctor Y (C.map (fun _ => f) x) =
      C.toPFunctor.map f (C.objEquivPFunctor X x) := by
  cases x
  rfl

/-- Convert Mathlib's `MvPFunctor n` into an `IndexedContainer (Fin2 n)`. -/
def ofMvPFunctor {n : ℕ} (P : MvPFunctor.{u} n) : IndexedContainer.{0, u, u} (Fin2 n) where
  Shape := P.A
  Pos i a := P.B a i

/-- Equivalence between `(ofMvPFunctor P).Obj α` and `P.Obj α`. -/
def objEquivMvPFunctor {n : ℕ} (P : MvPFunctor.{u} n) (α : TypeVec.{u} n) :
    (ofMvPFunctor P).Obj α ≃ P.Obj α where
  toFun p := ⟨p.1, p.2⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end IndexedContainer

/-- The unary container `⟨ℕ, Fin⟩ : PFunctor` representing `List`. -/
def listPFunctor : PFunctor.{0, 0} where
  A := ℕ
  B := Fin

/-- Convert an element of `listPFunctor.Obj α` (`Σ n : ℕ, Fin n → α`) to `List α`. -/
def listPFunctorToList {α : Type u} : listPFunctor.Obj α → List α
  | ⟨_, f⟩ => List.ofFn f

/-- Convert `xs : List α` to `listPFunctor.Obj α`. -/
def listToListPFunctor {α : Type u} (xs : List α) : listPFunctor.Obj α :=
  PFunctor.Obj.mk (P := listPFunctor) xs.length (fun (i : Fin xs.length) => xs[i])

private lemma listPFunctorObj_mk_eq {α : Type u} {n m : ℕ} (h : n = m)
    {f : Fin n → α} {g : Fin m → α} (hfg : ∀ i, f i = g (Fin.cast h i)) :
    PFunctor.Obj.mk (P := listPFunctor) n f = PFunctor.Obj.mk (P := listPFunctor) m g := by
  subst h
  congr 1
  funext i
  exact hfg i

@[simp]
theorem listPFunctorToList_listToListPFunctor {α : Type u} (xs : List α) :
    listPFunctorToList (listToListPFunctor xs) = xs := by
  simp [listPFunctorToList, listToListPFunctor]

@[simp]
theorem listToListPFunctor_listPFunctorToList {α : Type u} (x : listPFunctor.Obj α) :
    listToListPFunctor (listPFunctorToList x) = x := by
  rcases x with ⟨n, f⟩
  change ℕ at n
  change Fin n → α at f
  refine listPFunctorObj_mk_eq List.length_ofFn (fun i => ?_)
  have hget : (List.ofFn f)[i.val] = f ⟨i.val, Nat.lt_of_lt_of_eq i.isLt List.length_ofFn⟩ :=
    List.getElem_ofFn (h := i.isLt)
  exact hget.trans (congrArg f (Fin.ext rfl))

/-- Equivalence `listPFunctor.Obj α ≃ List α` identifying the `ℕ ◁ Fin` container with `List α`. -/
def listPFunctorEquivList (α : Type u) : listPFunctor.Obj α ≃ List α where
  toFun := listPFunctorToList
  invFun := listToListPFunctor
  left_inv := listToListPFunctor_listPFunctorToList
  right_inv := listPFunctorToList_listToListPFunctor

end IndexedContainers

section SplitContainers

/-- Object action of an `(I + 1)`-ary container split as `(S ◁ P, Q)` evaluated at `(X, Y)`:
`∑ s : S, ((∀ i : I, P i s → X i) × (Q s → Y))`. -/
def SplitObj {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) (Y : Type uY) : Type (max uI uS uP uQ uX uY) :=
  Σ s : S, (∀ i : I, P i s → X i) × (Q s → Y)

/-- Definitional unfolding of `SplitObj`. -/
lemma splitObj_def {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) (Y : Type uY) :
    SplitObj P Q X Y = (Σ s : S, (∀ i : I, P i s → X i) × (Q s → Y)) :=
  rfl

/-- Constructor for `SplitObj P Q X Y`. -/
@[match_pattern]
def SplitObj.mk {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (s : S) (g : ∀ i : I, P i s → X i) (h : Q s → Y) :
    SplitObj P Q X Y :=
  ⟨s, g, h⟩

/-- Shape projection of `SplitObj P Q X Y`. -/
def SplitObj.shape {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (z : SplitObj P Q X Y) : S :=
  z.1

/-- Parameter payload projection of `SplitObj P Q X Y`. -/
def SplitObj.paramPayload {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (z : SplitObj P Q X Y) :
    ∀ i : I, P i z.shape → X i :=
  z.2.1

/-- Recursive payload projection of `SplitObj P Q X Y`. -/
def SplitObj.recPayload {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (z : SplitObj P Q X Y) : Q z.shape → Y :=
  z.2.2

@[simp, grind =]
lemma SplitObj.shape_mk {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (s : S) (g : ∀ i : I, P i s → X i) (h : Q s → Y) :
    (SplitObj.mk s g h).shape = s :=
  rfl

@[simp, grind =]
lemma SplitObj.paramPayload_mk {I : Type uI} {S : Type uS} {P : I → S → Type uP}
    {Q : S → Type uQ} {X : I → Type uX} {Y : Type uY} (s : S)
    (g : ∀ i : I, P i s → X i) (h : Q s → Y) :
    (SplitObj.mk s g h).paramPayload = g :=
  rfl

@[simp, grind =]
lemma SplitObj.recPayload_mk {I : Type uI} {S : Type uS} {P : I → S → Type uP}
    {Q : S → Type uQ} {X : I → Type uX} {Y : Type uY} (s : S)
    (g : ∀ i : I, P i s → X i) (h : Q s → Y) :
    (SplitObj.mk s g h).recPayload = h :=
  rfl

@[simp]
lemma SplitObj.eta {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (z : SplitObj P Q X Y) :
    SplitObj.mk z.shape z.paramPayload z.recPayload = z :=
  rfl

/-- Functorial action `⟦ S ◁ P, Q ⟧ (f, g)` on `(I + 1)`-indexed morphisms. -/
def splitMapBoth {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    {X₁ : I → Type uX} {X₂ : I → Type uY} {Y₁ : Type uA} {Y₂ : Type uB}
    (f : ∀ i : I, X₁ i → X₂ i) (g : Y₁ → Y₂) :
    SplitObj P Q X₁ Y₁ → SplitObj P Q X₂ Y₂
  | ⟨s, kx, ky⟩ => ⟨s, fun i p => f i (kx i p), g ∘ ky⟩

/-- Functorial action `⟦ S ◁ P, Q ⟧ (X, g)` holding the `I`-indexed parameter `X` fixed and
mapping `g : Y₁ → Y₂` on the distinguished last variable. -/
def splitMap {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) {Y₁ : Type uY} {Y₂ : Type uZ} (g : Y₁ → Y₂) :
    SplitObj P Q X Y₁ → SplitObj P Q X Y₂
  | ⟨s, kx, ky⟩ => ⟨s, kx, g ∘ ky⟩

@[simp, grind =]
lemma splitMap_mk {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) {Y₁ : Type uY} {Y₂ : Type uZ} (g : Y₁ → Y₂)
    (s : S) (kx : ∀ i : I, P i s → X i) (ky : Q s → Y₁) :
    splitMap P Q X g (SplitObj.mk s kx ky) = SplitObj.mk s kx (g ∘ ky) :=
  rfl

@[simp]
theorem splitMap_id {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) {Y : Type uY} (z : SplitObj P Q X Y) :
    splitMap P Q X id z = z := by
  cases z
  rfl

@[simp]
theorem splitMap_comp {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) {Y₁ : Type uY} {Y₂ : Type uZ} {Y₃ : Type uA}
    (g₁ : Y₁ → Y₂) (g₂ : Y₂ → Y₃) (z : SplitObj P Q X Y₁) :
    splitMap P Q X (g₂ ∘ g₁) z = splitMap P Q X g₂ (splitMap P Q X g₁ z) := by
  cases z
  rfl

/-- Combine `(S ◁ P, Q)` into a single `(I ⊕ PUnit)`-indexed container. -/
def splitToIndexedContainer {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) : IndexedContainer.{uI, uS, max uP uQ} (I ⊕ PUnit.{uI + 1}) where
  Shape := S
  Pos
    | Sum.inl i, s => ULift.{uQ} (P i s)
    | Sum.inr _, s => ULift.{uP} (Q s)

/-- Equivalence between `SplitObj P Q X Y` and `(splitToIndexedContainer P Q).Obj` evaluated at
`Sum.elim X (fun _ => Y)`. -/
def splitObjEquivIndexedObj {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) (Y : Type uY) :
    SplitObj P Q X Y ≃
      (splitToIndexedContainer P Q).Obj
        (Sum.elim (fun i => ULift.{uY} (X i)) (fun _ => ULift.{uX} Y)) where
  toFun p :=
    ⟨p.1, fun
      | Sum.inl i, q => ULift.up (p.2.1 i q.down)
      | Sum.inr _, q => ULift.up (p.2.2 q.down)⟩
  invFun p :=
    ⟨p.1, (fun i q => (p.2 (Sum.inl i) (ULift.up q)).down,
      fun q => (p.2 (Sum.inr PUnit.unit) (ULift.up q)).down)⟩
  left_inv p := by
    rcases p with ⟨s, kx, ky⟩
    rfl
  right_inv p := by
    rcases p with ⟨s, f⟩
    refine Sigma.ext rfl ?_
    refine heq_of_eq ?_
    funext i q
    rcases i with i | ⟨⟩ <;> cases q <;> rfl

/-- Bundle `SplitObj P Q X` (with `X` fixed) as a unary `PFunctor` over shapes
`Σ s : S, ∀ i : I, P i s → X i` and positions `Q s`. -/
def splitPFunctor {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) : PFunctor.{max uI uS uP uX, uQ} where
  A := Σ s : S, ∀ i : I, P i s → X i
  B p := Q p.1

/-- Equivalence between `SplitObj P Q X Y` and `(splitPFunctor P Q X).Obj Y`. -/
def splitObjEquivPFunctor {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) (Y : Type uY) :
    SplitObj P Q X Y ≃ (splitPFunctor P Q X).Obj Y where
  toFun p := PFunctor.Obj.mk ⟨p.1, p.2.1⟩ p.2.2
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

/-- Naturality of `splitObjEquivPFunctor` under morphisms `g : Y₁ → Y₂`. -/
theorem splitObjEquivPFunctor_map {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX) {Y₁ : Type uY} {Y₂ : Type uZ} (g : Y₁ → Y₂)
    (z : SplitObj P Q X Y₁) :
    splitObjEquivPFunctor P Q X Y₂ (splitMap P Q X g z) =
      (splitPFunctor P Q X).map g (splitObjEquivPFunctor P Q X Y₁ z) := by
  cases z
  rfl

/-- Categorical endofunctor `Y ↦ SplitObj P Q X Y` on `Type (max uI uS uP uQ uX)`. -/
def splitFunctor {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) :
    Type (max uI uS uP uQ uX) ⥤ Type (max uI uS uP uQ uX) where
  obj Y := SplitObj P Q X Y
  map g := ↾(splitMap P Q X g)
  map_id _ := by
    ext z
    exact splitMap_id P Q X z
  map_comp _ _ := by
    ext z
    exact splitMap_comp P Q X _ _ z

@[simp]
lemma splitFunctor_obj {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) (Y : Type (max uI uS uP uQ uX)) :
    (splitFunctor P Q X).obj Y = SplitObj P Q X Y :=
  rfl

@[simp]
lemma splitFunctor_map {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) {Y₁ Y₂ : Type (max uI uS uP uQ uX)} (g : Y₁ ⟶ Y₂) :
    (splitFunctor P Q X).map g = ↾(splitMap P Q X g) :=
  rfl

/-- Natural isomorphism between `splitFunctor P Q X` and
`CategoryTheory.ofTypeFunctor (splitPFunctor P Q X).Obj` on `Type (max uI uS uP uQ uX)`. -/
def splitFunctorIsoPFunctor {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) :
    splitFunctor P Q X ≅
      CategoryTheory.ofTypeFunctor (splitPFunctor.{uI, uS, uP, uQ, uX} P Q X).Obj :=
  NatIso.ofComponents
    (fun Y => (splitObjEquivPFunctor P Q X Y).toIso)
    (fun {Y₁ Y₂} f => by
      ext z
      exact splitObjEquivPFunctor_map P Q X f z)

/-- Position family `P₀` for the parameter `A` in the signature functor of `List`. -/
def listParamPos0 : PUnit ⊕ PUnit → Type
  | Sum.inl _ => PEmpty
  | Sum.inr _ => PUnit

/-- Position family `P₁` for the recursive argument `X` in the signature functor of `List`. -/
def listParamPos1 : PUnit ⊕ PUnit → Type
  | Sum.inl _ => PEmpty
  | Sum.inr _ => PUnit

@[simp]
lemma listParamPos0_inl (u : PUnit) : listParamPos0 (Sum.inl u) = PEmpty :=
  rfl

@[simp]
lemma listParamPos0_inr (u : PUnit) : listParamPos0 (Sum.inr u) = PUnit :=
  rfl

@[simp]
lemma listParamPos1_inl (u : PUnit) : listParamPos1 (Sum.inl u) = PEmpty :=
  rfl

@[simp]
lemma listParamPos1_inr (u : PUnit) : listParamPos1 (Sum.inr u) = PUnit :=
  rfl

/-- Equivalence between the signature functor `PUnit ⊕ (A × X)` of `List` and the split
container functor `SplitObj (fun _ => listParamPos0) listParamPos1 (fun _ => A) X`. -/
def listSplitEquiv (A : Type uA) (X : Type uX) :
    (PUnit ⊕ (A × X)) ≃
      SplitObj (I := PUnit.{1}) (fun _ => listParamPos0) listParamPos1 (fun _ => A) X where
  toFun
    | Sum.inl _ => ⟨Sum.inl PUnit.unit, fun _ p => PEmpty.elim p, PEmpty.elim⟩
    | Sum.inr (a, x) => ⟨Sum.inr PUnit.unit, fun _ _ => a, fun _ => x⟩
  invFun
    | ⟨Sum.inl _, _, _⟩ => Sum.inl PUnit.unit
    | ⟨Sum.inr _, kx, ky⟩ => Sum.inr (kx PUnit.unit PUnit.unit, ky PUnit.unit)
  left_inv
    | Sum.inl u => by cases u; rfl
    | Sum.inr (_, _) => rfl
  right_inv
    | ⟨Sum.inl u, kx, ky⟩ => by
      cases u
      refine Sigma.ext rfl ?_
      refine heq_of_eq (Prod.ext ?_ ?_)
      · funext i p
        cases p
      · funext p
        cases p
    | ⟨Sum.inr u, kx, ky⟩ => by
      cases u
      refine Sigma.ext rfl ?_
      refine heq_of_eq (Prod.ext ?_ ?_)
      · funext i p
        cases i
        cases p
        rfl
      · funext p
        cases p
        rfl

end SplitContainers

section AlgebrasAndCoalgebras

/-- Universe-polymorphic algebra `(X, α)` of a unary container functor `P : PFunctor.{uA, uB}`
with `X : Type uX`. -/
structure PFunctorAlg (P : PFunctor.{uA, uB}) where
  /-- Carrier type `X`. -/
  carrier : Type uX
  /-- Structure map `P.Obj carrier → carrier`. -/
  str : P.Obj carrier → carrier

/-- Morphism of `P`-algebras `(X, α) → (Y, β)`. -/
@[ext]
structure PFunctorAlgHom {P : PFunctor.{uA, uB}}
    (A : PFunctorAlg.{uA, uB, uX} P) (B : PFunctorAlg.{uA, uB, uY} P) where
  /-- Underlying function on carriers. -/
  toFun : A.carrier → B.carrier
  /-- Square commutativity `f ∘ α = β ∘ P.map f`. -/
  comm : ∀ x : P.Obj A.carrier, toFun (A.str x) = B.str (P.map toFun x)

/-- Identity morphism of a `PFunctorAlg`. -/
def PFunctorAlgHom.id {P : PFunctor.{uA, uB}} (A : PFunctorAlg.{uA, uB, uX} P) :
    PFunctorAlgHom A A where
  toFun := _root_.id
  comm x := by simp

/-- Composition of morphisms of `PFunctorAlg`. -/
def PFunctorAlgHom.comp {P : PFunctor.{uA, uB}}
    {A : PFunctorAlg.{uA, uB, uX} P} {B : PFunctorAlg.{uA, uB, uY} P}
    {C : PFunctorAlg.{uA, uB, uZ} P}
    (g : PFunctorAlgHom B C) (f : PFunctorAlgHom A B) : PFunctorAlgHom A C where
  toFun := g.toFun ∘ f.toFun
  comm x := by
    simp only [Function.comp_apply, f.comm, g.comm, PFunctor.map_map]

/-- Predicate that a `PFunctorAlg P` is initial with respect to `P`-algebras in universe `uY`. -/
def IsInitialPFunctorAlg {P : PFunctor.{uA, uB}} (I : PFunctorAlg.{uA, uB, uX} P) : Prop :=
  ∀ (B : PFunctorAlg.{uA, uB, uY} P), Nonempty (Unique (PFunctorAlgHom I B))

/-- Extract the unique morphism witness from `IsInitialPFunctorAlg`. -/
theorem IsInitialPFunctorAlg.nonempty_unique {P : PFunctor.{uA, uB}}
    {I : PFunctorAlg.{uA, uB, uX} P} (h : IsInitialPFunctorAlg.{uA, uB, uX, uY} I)
    (B : PFunctorAlg.{uA, uB, uY} P) : Nonempty (Unique (PFunctorAlgHom I B)) :=
  h B

/-- Universe-polymorphic coalgebra `(X, β)` of a unary container functor `P : PFunctor.{uA, uB}`. -/
structure PFunctorCoalg (P : PFunctor.{uA, uB}) where
  /-- Carrier type `X`. -/
  carrier : Type uX
  /-- Structure map `carrier → P.Obj carrier`. -/
  str : carrier → P.Obj carrier

/-- Morphism of `P`-coalgebras `(X, α) → (Y, β)`. -/
@[ext]
structure PFunctorCoalgHom {P : PFunctor.{uA, uB}}
    (A : PFunctorCoalg.{uA, uB, uX} P) (B : PFunctorCoalg.{uA, uB, uY} P) where
  /-- Underlying function on carriers. -/
  toFun : A.carrier → B.carrier
  /-- Square commutativity `P.map f ∘ α = β ∘ f`. -/
  comm : ∀ x : A.carrier, P.map toFun (A.str x) = B.str (toFun x)

/-- Identity morphism of a `PFunctorCoalg`. -/
def PFunctorCoalgHom.id {P : PFunctor.{uA, uB}} (A : PFunctorCoalg.{uA, uB, uX} P) :
    PFunctorCoalgHom A A where
  toFun := _root_.id
  comm x := by simp

/-- Composition of morphisms of `PFunctorCoalg`. -/
def PFunctorCoalgHom.comp {P : PFunctor.{uA, uB}}
    {A : PFunctorCoalg.{uA, uB, uX} P} {B : PFunctorCoalg.{uA, uB, uY} P}
    {C : PFunctorCoalg.{uA, uB, uZ} P}
    (g : PFunctorCoalgHom B C) (f : PFunctorCoalgHom A B) : PFunctorCoalgHom A C where
  toFun := g.toFun ∘ f.toFun
  comm x := by
    simp only [Function.comp_apply, ← PFunctor.map_map, f.comm, g.comm]

/-- Predicate that a `PFunctorCoalg P` is terminal with respect to `P`-coalgebras in
universe `uX`. -/
def IsTerminalPFunctorCoalg {P : PFunctor.{uA, uB}} (T : PFunctorCoalg.{uA, uB, uY} P) : Prop :=
  ∀ (A : PFunctorCoalg.{uA, uB, uX} P), Nonempty (Unique (PFunctorCoalgHom A T))

/-- Extract the unique morphism witness from `IsTerminalPFunctorCoalg`. -/
theorem IsTerminalPFunctorCoalg.nonempty_unique {P : PFunctor.{uA, uB}}
    {T : PFunctorCoalg.{uA, uB, uY} P} (h : IsTerminalPFunctorCoalg.{uA, uB, uX, uY} T)
    (A : PFunctorCoalg.{uA, uB, uX} P) : Nonempty (Unique (PFunctorCoalgHom A T)) :=
  h A

/-- Convert a `PFunctorAlg P` in `Type (max uA uB)` into Mathlib's
`CategoryTheory.Endofunctor.Algebra (ofTypeFunctor P.Obj)`. -/
def PFunctorAlg.toEndofunctor {P : PFunctor.{uA, uB}}
    (A : PFunctorAlg.{uA, uB, max uA uB} P) :
    Endofunctor.Algebra (CategoryTheory.ofTypeFunctor P.Obj) where
  a := A.carrier
  str := ↾A.str

/-- Convert Mathlib's `CategoryTheory.Endofunctor.Algebra (ofTypeFunctor P.Obj)` into a
`PFunctorAlg P`. -/
def PFunctorAlg.ofEndofunctor {P : PFunctor.{uA, uB}}
    (A : Endofunctor.Algebra (CategoryTheory.ofTypeFunctor P.Obj)) :
    PFunctorAlg.{uA, uB, max uA uB} P where
  carrier := A.a
  str := A.str

/-- Equivalence between `PFunctorAlgHom A B` and morphisms in Mathlib's
`CategoryTheory.Endofunctor.Algebra (ofTypeFunctor P.Obj)`. -/
def pFunctorAlgHomEquiv {P : PFunctor.{uA, uB}}
    (A B : Endofunctor.Algebra (CategoryTheory.ofTypeFunctor P.Obj)) :
    PFunctorAlgHom (PFunctorAlg.ofEndofunctor A) (PFunctorAlg.ofEndofunctor B) ≃ (A ⟶ B) where
  toFun f :=
    { f := ↾f.toFun
      h := by
        ext x
        exact (f.comm x).symm }
  invFun f :=
    { toFun := f.f
      comm := fun x => by
        have hx := congrArg (fun k => k x) f.h
        exact hx.symm }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Convert a `PFunctorCoalg P` in `Type (max uA uB)` into Mathlib's
`CategoryTheory.Endofunctor.Coalgebra (ofTypeFunctor P.Obj)`. -/
def PFunctorCoalg.toEndofunctor {P : PFunctor.{uA, uB}}
    (A : PFunctorCoalg.{uA, uB, max uA uB} P) :
    Endofunctor.Coalgebra (CategoryTheory.ofTypeFunctor P.Obj) where
  V := A.carrier
  str := ↾A.str

/-- Convert Mathlib's `CategoryTheory.Endofunctor.Coalgebra (ofTypeFunctor P.Obj)` into a
`PFunctorCoalg P`. -/
def PFunctorCoalg.ofEndofunctor {P : PFunctor.{uA, uB}}
    (A : Endofunctor.Coalgebra (CategoryTheory.ofTypeFunctor P.Obj)) :
    PFunctorCoalg.{uA, uB, max uA uB} P where
  carrier := A.V
  str := A.str

/-- Equivalence between `PFunctorCoalgHom A B` and morphisms in Mathlib's
`CategoryTheory.Endofunctor.Coalgebra (ofTypeFunctor P.Obj)`. -/
def pFunctorCoalgHomEquiv {P : PFunctor.{uA, uB}}
    (A B : Endofunctor.Coalgebra (CategoryTheory.ofTypeFunctor P.Obj)) :
    PFunctorCoalgHom (PFunctorCoalg.ofEndofunctor A) (PFunctorCoalg.ofEndofunctor B) ≃ (A ⟶ B) where
  toFun f :=
    { f := ↾f.toFun
      h := by
        ext x
        exact f.comm x }
  invFun f :=
    { toFun := f.f
      comm := fun x => congrArg (fun k => k x) f.h }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The canonical `P`-algebra `(P.W, PFunctor.W.mk)` on the W-type `P.W = WType P.B`. -/
def wTypeAlg (P : PFunctor.{uA, uB}) : PFunctorAlg.{uA, uB, max uA uB} P where
  carrier := P.W
  str := PFunctor.W.mk

/-- Fold (catamorphism) from `P.W` into an arbitrary `P`-algebra `B`. -/
def wTypeFold {P : PFunctor.{uA, uB}} (B : PFunctorAlg.{uA, uB, uY} P) : P.W → B.carrier
  | ⟨a, f⟩ => B.str ⟨a, fun b => wTypeFold B (f b)⟩

@[simp]
theorem wTypeFold_mk {P : PFunctor.{uA, uB}} (B : PFunctorAlg.{uA, uB, uY} P)
    (a : P.A) (f : P.B a → P.W) :
    wTypeFold B (PFunctor.W.mk ⟨a, f⟩) = B.str (P.map (wTypeFold B) ⟨a, f⟩) :=
  rfl

/-- Canonical algebra morphism from `(wTypeAlg P)` to any `P`-algebra `B`. -/
def wTypeFoldHom {P : PFunctor.{uA, uB}} (B : PFunctorAlg.{uA, uB, uY} P) :
    PFunctorAlgHom (wTypeAlg P) B where
  toFun := wTypeFold B
  comm | ⟨_, _⟩ => rfl

/-- Uniqueness of morphisms out of `wTypeAlg P`. -/
theorem wTypeFoldHom_unique {P : PFunctor.{uA, uB}} (B : PFunctorAlg.{uA, uB, uY} P)
    (g : PFunctorAlgHom (wTypeAlg P) B) : g = wTypeFoldHom B := by
  ext w
  induction w with
  | mk a f ih =>
    change P.B a → P.W at f
    have hcomm := g.comm (PFunctor.Obj.mk a f)
    change g.toFun ((wTypeAlg P).str (PFunctor.Obj.mk a f)) =
      wTypeFold B (PFunctor.W.mk ⟨a, f⟩)
    rw [hcomm, wTypeFold_mk]
    refine congrArg B.str (Sigma.ext rfl (heq_of_eq ?_))
    funext b
    exact ih b

/-- `wTypeAlg P` is an initial `P`-algebra with respect to `P`-algebras in universe `uY`. -/
theorem wType_isInitialAlg (P : PFunctor.{uA, uB}) :
    IsInitialPFunctorAlg.{uA, uB, max uA uB, uY} (wTypeAlg P) := by
  intro B
  exact ⟨⟨⟨wTypeFoldHom B⟩, fun g => wTypeFoldHom_unique B g⟩⟩

/-- Categorical statement: `(wTypeAlg P).toEndofunctor` is an initial object in
`CategoryTheory.Endofunctor.Algebra (CategoryTheory.ofTypeFunctor P.Obj)`. -/
def wType_isInitial (P : PFunctor.{uA, uB}) :
    IsInitial (wTypeAlg P).toEndofunctor :=
  IsInitial.ofUniqueHom
    (fun B =>
      (pFunctorAlgHomEquiv (wTypeAlg P).toEndofunctor B)
        (wTypeFoldHom (PFunctorAlg.ofEndofunctor B)))
    (fun B m => by
      have huniq := wTypeFoldHom_unique (PFunctorAlg.ofEndofunctor B)
        ((pFunctorAlgHomEquiv (wTypeAlg P).toEndofunctor B).symm m)
      rw [← (pFunctorAlgHomEquiv (wTypeAlg P).toEndofunctor B).apply_symm_apply m]
      exact congrArg (pFunctorAlgHomEquiv (wTypeAlg P).toEndofunctor B) huniq)

/-- The canonical `P`-coalgebra `(P.M, PFunctor.M.dest)` on the M-type `PFunctor.M P`. -/
def mTypeCoalg (P : PFunctor.{uA, uB}) : PFunctorCoalg.{uA, uB, max uA uB} P where
  carrier := P.M
  str := PFunctor.M.dest

/-- Canonical coalgebra morphism from any `P`-coalgebra `A` into `mTypeCoalg P`. -/
def mTypeCorecHom {P : PFunctor.{uA, uB}} (A : PFunctorCoalg.{uA, uB, uX} P) :
    PFunctorCoalgHom A (mTypeCoalg P) where
  toFun := PFunctor.M.corec A.str
  comm x := (PFunctor.M.dest_corec A.str x).symm

/-- Uniqueness of morphisms into `mTypeCoalg P`. -/
theorem mTypeCorecHom_unique {P : PFunctor.{uA, uB}} (A : PFunctorCoalg.{uA, uB, uX} P)
    (g : PFunctorCoalgHom A (mTypeCoalg P)) : g = mTypeCorecHom A := by
  ext x
  have huniq : g.toFun = PFunctor.M.corec A.str :=
    PFunctor.M.corec_unique A.str g.toFun (fun y => (g.comm y).symm)
  exact congrFun huniq x

/-- `mTypeCoalg P` is a terminal `P`-coalgebra with respect to `P`-coalgebras in universe `uX`,
using Mathlib's `PFunctor.M.corec` and `PFunctor.M.corec_unique`. -/
theorem mType_isTerminalCoalg (P : PFunctor.{uA, uB}) :
    IsTerminalPFunctorCoalg.{uA, uB, uX, max uA uB} (mTypeCoalg P) := by
  intro A
  exact ⟨⟨⟨mTypeCorecHom A⟩, fun g => mTypeCorecHom_unique A g⟩⟩

/-- Categorical statement: `(mTypeCoalg P).toEndofunctor` is a terminal object in
`CategoryTheory.Endofunctor.Coalgebra (CategoryTheory.ofTypeFunctor P.Obj)`. -/
def mType_isTerminal (P : PFunctor.{uA, uB}) :
    IsTerminal (mTypeCoalg P).toEndofunctor :=
  IsTerminal.ofUniqueHom
    (fun A =>
      (pFunctorCoalgHomEquiv A (mTypeCoalg P).toEndofunctor)
        (mTypeCorecHom (PFunctorCoalg.ofEndofunctor A)))
    (fun A m => by
      have huniq := mTypeCorecHom_unique (PFunctorCoalg.ofEndofunctor A)
        ((pFunctorCoalgHomEquiv A (mTypeCoalg P).toEndofunctor).symm m)
      rw [← (pFunctorCoalgHomEquiv A (mTypeCoalg P).toEndofunctor).apply_symm_apply m]
      exact congrArg (pFunctorCoalgHomEquiv A (mTypeCoalg P).toEndofunctor) huniq)

end AlgebrasAndCoalgebras

end Papers.arxiv_2409_02603
