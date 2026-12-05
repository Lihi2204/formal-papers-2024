module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Damato, Thorsten Altenkirch, Axel
   Ljungström, "Formalising Inductive and Coinductive Containers", arXiv:2409.02603 (v1),
   https://arxiv.org/abs/2409.02603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02603.Containers
public import Papers.arxiv_2409_02603.FixedPointPos

/-!
# Least Fixed Points of Indexed Containers

This module formalizes Section 4.1 and Equation `(22)` of
*Formalising Inductive and Coinductive Containers* (`arXiv:2409.02603v1`) on canonical Mathlib
carriers (`WType`, `PFunctor`, `CategoryTheory.Endofunctor.Algebra`, and
`CategoryTheory.Limits.IsInitial`), proving that `(posContainer P (wAlg S Q)).Obj X` is the
initial algebra of the split container endofunctor `splitFunctor P Q X`
(and `splitPFunctor P Q X`) for an arbitrary `(I + 1)`-ary container `(S ◁ P, Q)` and
parameter family `X : I → Type uX`:

- Unit-parameter carrier identification `posContainerPUnitEquiv` and `leastFpPUnitEquiv`
  (Equation `(22)` of `sections/settingup.tex`).
- Algebra structure morphism `intoRepack` and `into`, agreeing with `posFixedPointEquiv` and
  packaging into `leastFpAlg` and `leastFpEndofunctorAlg`.
- Catamorphism `foldAux` and `fold`, commuting diagram `fold_comm`, and algebra homomorphism
  `foldHom`.
- Uniqueness `fold_unique` and `foldHom_unique`, initiality `leastFp_isInitialAlg` (for
  arbitrary target universes `uY`) and `leastFp_isInitial`, and Lambek's isomorphism
  `leastFp_lambek_isIso` / `leastFp_lambekEquiv`.

All proofs rely only on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_02603.posContainerPUnitEquiv`,
  `Papers.arxiv_2409_02603.leastFpPUnitEquiv`: unit-parameter specialization `(22)`.
- `Papers.arxiv_2409_02603.intoRepack`, `Papers.arxiv_2409_02603.into`,
  `Papers.arxiv_2409_02603.leastFpAlg`, `Papers.arxiv_2409_02603.leastFpEndofunctorAlg`:
  initial-algebra structure map and algebra objects.
- `Papers.arxiv_2409_02603.foldAux`, `Papers.arxiv_2409_02603.fold`,
  `Papers.arxiv_2409_02603.fold_comm`, `Papers.arxiv_2409_02603.foldHom`:
  structural catamorphism and commutativity square.
- `Papers.arxiv_2409_02603.fold_unique`, `Papers.arxiv_2409_02603.foldHom_unique`,
  `Papers.arxiv_2409_02603.leastFp_isInitialAlg`,
  `Papers.arxiv_2409_02603.leastFp_isInitial`,
  `Papers.arxiv_2409_02603.leastFp_lambek_isIso`,
  `Papers.arxiv_2409_02603.leastFp_lambekEquiv`: initiality and Lambek isomorphism.

## Source correspondence

- `sections/settingup.tex`:
  - Equation `(22)`: `posContainerPUnitEquiv`, `leastFpPUnitEquiv`.
- `sections/fixedpoints.tex` and `agda/Code.lagda`:
  - `morph`: `intoRepack`, `into`, `leastFpAlg`, `leastFpEndofunctorAlg`.
  - `ae`, `ae2`, `\eqref{comm-least}`: `foldAux`, `fold`, `fold_comm`, `foldHom`.
  - `\eqref{assumption1}` and `\label{thm-least-fp}`: `fold_unique`, `foldHom_unique`,
    `leastFp_isInitialAlg`, `leastFp_isInitial`, `leastFp_lambek_isIso`, `leastFp_lambekEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_02603

open CategoryTheory CategoryTheory.Limits

universe u uI uS uP uQ uC uX uY

section UnitParameter

/-- Evaluating `(posContainer P ϕ).Obj` at the constant unit parameter `fun _ => PUnit.{u + 1}`
collapses the position payload and recovers `ϕ.carrier`. -/
def posContainerPUnitEquiv {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q) :
    (posContainer P ϕ).Obj (fun _ => PUnit.{u + 1}) ≃ ϕ.carrier where
  toFun x := x.1
  invFun c := ⟨c, fun _ _ => PUnit.unit⟩
  left_inv x := by
    rcases x with ⟨c, k⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext i p
    cases k i p
    rfl
  right_inv _ := rfl

@[simp]
lemma posContainerPUnitEquiv_apply {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q)
    (x : (posContainer P ϕ).Obj (fun _ => PUnit.{u + 1})) :
    posContainerPUnitEquiv P ϕ x = x.1 :=
  rfl

@[simp]
lemma posContainerPUnitEquiv_symm_apply {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q) (c : ϕ.carrier) :
    (posContainerPUnitEquiv P ϕ).symm c = ⟨c, fun _ _ => PUnit.unit⟩ :=
  rfl

/-- Evaluating `(posContainer P (wAlg S Q)).Obj` at the constant unit parameter
`fun _ => PUnit.{u + 1}` recovers `(PFunctor.mk S Q).W`. -/
def leastFpPUnitEquiv {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ) :
    (posContainer P (wAlg S Q)).Obj (fun _ => PUnit.{u + 1}) ≃ (PFunctor.mk S Q).W :=
  posContainerPUnitEquiv P (wAlg S Q)

@[simp]
lemma leastFpPUnitEquiv_apply {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (x : (posContainer P (wAlg S Q)).Obj (fun _ => PUnit.{u + 1})) :
    leastFpPUnitEquiv P Q x = x.1 :=
  rfl

@[simp]
lemma leastFpPUnitEquiv_symm_apply {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (w : (PFunctor.mk S Q).W) :
    (leastFpPUnitEquiv P Q).symm w = ⟨w, fun _ _ => PUnit.unit⟩ :=
  rfl

end UnitParameter

section LeastFixedPointAlgebra

/-- Repackaged algebra structure map sending `((s, f), k)` in the distributed domain to
`WType.mk s f` together with the `Pos`-pattern-matched payload assignment. -/
def intoRepack {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) :
    (Σ sf : (PFunctor.mk S Q).Obj (PFunctor.mk S Q).W,
      ∀ i : I, (P i sf.fst ⊕ Σ q : Q sf.fst, Pos P (wAlg S Q) i (sf.snd q)) → X i) →
    (posContainer P (wAlg S Q)).Obj X
  | ⟨⟨s, f⟩, k⟩ =>
    ⟨WType.mk s f, fun i pos =>
      match pos with
      | .here p => k i (Sum.inl p)
      | .child q b => k i (Sum.inr ⟨q, b⟩)⟩

/-- Algebra structure morphism `into : SplitObj P Q X ((posContainer P (wAlg S Q)).Obj X) →
(posContainer P (wAlg S Q)).Obj X` obtained by composing `splitFixedPointDistribEquiv` with
`intoRepack`. -/
def into {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) :
    SplitObj P Q X ((posContainer P (wAlg S Q)).Obj X) → (posContainer P (wAlg S Q)).Obj X :=
  fun z => intoRepack P Q X (splitFixedPointDistribEquiv P Q (Pos P (wAlg S Q)) X z)

@[simp]
lemma into_shape {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) (s : S) (g : ∀ i : I, P i s → X i)
    (h : Q s → (posContainer P (wAlg S Q)).Obj X) :
    (into P Q X (SplitObj.mk s g h)).shape = WType.mk s (fun q => (h q).shape) :=
  rfl

@[simp]
lemma into_fst {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) (s : S) (g : ∀ i : I, P i s → X i)
    (h : Q s → (posContainer P (wAlg S Q)).Obj X) :
    (into P Q X (SplitObj.mk s g h)).1 = WType.mk s (fun q => (h q).1) :=
  rfl

@[simp]
lemma into_snd_here {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) (s : S) (g : ∀ i : I, P i s → X i)
    (h : Q s → (posContainer P (wAlg S Q)).Obj X) (i : I) (p : P i s) :
    (into P Q X (SplitObj.mk s g h)).2 i
      (Pos.here (P := P) (ϕ := wAlg S Q) (c := WType.mk s (fun q => (h q).1)) p) =
      g i p :=
  rfl

@[simp]
lemma into_snd_child {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) (s : S) (g : ∀ i : I, P i s → X i)
    (h : Q s → (posContainer P (wAlg S Q)).Obj X) (i : I) (q : Q s)
    (b : Pos P (wAlg S Q) i (h q).1) :
    (into P Q X (SplitObj.mk s g h)).2 i
      (Pos.child (P := P) (ϕ := wAlg S Q) (c := WType.mk s (fun q => (h q).1)) q b) =
      (h q).2 i b :=
  rfl

/-- `intoRepack` agrees pointwise with `posUnfoldEquiv` specialized to `wAlg S Q`. -/
theorem intoRepack_eq_posUnfoldEquiv {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX)
    (p : Σ sf : (PFunctor.mk S Q).Obj (PFunctor.mk S Q).W,
      ∀ i : I, (P i sf.fst ⊕ Σ q : Q sf.fst, Pos P (wAlg S Q) i (sf.snd q)) → X i) :
    intoRepack P Q X p = posUnfoldEquiv P Q (wAlg S Q) X p := by
  rcases p with ⟨⟨s, f⟩, k⟩
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i pos
  obtain ⟨x, rfl⟩ := (posStepEquiv P (wAlg S Q) i (WType.mk s f)).surjective pos
  rcases x with p | ⟨q, b⟩ <;> rfl

/-- `into` agrees pointwise with the fixed-point equivalence
`posFixedPointEquiv P Q (wAlg S Q) X`. -/
theorem into_eq_posFixedPointEquiv {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX)
    (z : SplitObj P Q X ((posContainer P (wAlg S Q)).Obj X)) :
    into P Q X z = posFixedPointEquiv P Q (wAlg S Q) X z :=
  intoRepack_eq_posUnfoldEquiv P Q X (splitFixedPointDistribEquiv P Q (Pos P (wAlg S Q)) X z)

/-- The canonical `(splitPFunctor P Q X)`-algebra on `(posContainer P (wAlg S Q)).Obj X`
with structure map `into`. -/
def leastFpAlg {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (X : I → Type uX) :
    PFunctorAlg.{max uI uS uP uX, uQ, max uI uS uP uQ uX} (splitPFunctor P Q X) where
  carrier := (posContainer P (wAlg S Q)).Obj X
  str p := into P Q X ((splitObjEquivPFunctor P Q X _).symm p)

/-- The canonical categorical endofunctor algebra on `(posContainer P (wAlg S Q)).Obj X`
for `splitFunctor P Q X`. -/
def leastFpEndofunctorAlg {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX) :
    Endofunctor.Algebra (splitFunctor P Q X) where
  a := (posContainer P (wAlg S Q)).Obj X
  str := ↾(into P Q X)

end LeastFixedPointAlgebra

section Catamorphism

/-- Auxiliary curried fold defined by structural recursion on `w : WType Q`. -/
def foldAux {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (α : SplitObj P Q X Y → Y) :
    ∀ w : (PFunctor.mk S Q).W, (∀ i : I, Pos P (wAlg S Q) i w → X i) → Y
  | WType.mk s f, k =>
    α (SplitObj.mk s
      (fun i p => k i (Pos.here p))
      (fun q => foldAux α (f q) (fun i b => k i (Pos.child q b))))

@[simp]
theorem foldAux_mk {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (α : SplitObj P Q X Y → Y)
    (s : S) (f : Q s → (PFunctor.mk S Q).W)
    (k : ∀ i : I, Pos P (wAlg S Q) i (WType.mk s f) → X i) :
    foldAux α (WType.mk s f) k =
      α (SplitObj.mk s
        (fun i p => k i (Pos.here p))
        (fun q => foldAux α (f q) (fun i b => k i (Pos.child q b)))) :=
  rfl

/-- Catamorphism `fold` from `(posContainer P (wAlg S Q)).Obj X` into an arbitrary algebra
`(Y, α)`. -/
def fold {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (α : SplitObj P Q X Y → Y) :
    (posContainer P (wAlg S Q)).Obj X → Y
  | ⟨w, k⟩ => foldAux α w k

@[simp]
theorem fold_mk {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (α : SplitObj P Q X Y → Y)
    (w : (PFunctor.mk S Q).W) (k : ∀ i : I, Pos P (wAlg S Q) i w → X i) :
    fold α ⟨w, k⟩ = foldAux α w k :=
  rfl

/-- Commutativity of the algebra homomorphism square: `fold α` is a split-container algebra
homomorphism out of `into`. -/
theorem fold_comm {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (α : SplitObj P Q X Y → Y)
    (z : SplitObj P Q X ((posContainer P (wAlg S Q)).Obj X)) :
    fold α (into P Q X z) = α (splitMap P Q X (fold α) z) := by
  rcases z with ⟨s, g, h⟩
  change α (SplitObj.mk s
    (fun i p => (into P Q X (SplitObj.mk s g h)).2 i
      (Pos.here (P := P) (ϕ := wAlg S Q) (c := WType.mk s (fun q => (h q).1)) p))
    (fun q => foldAux α (h q).1 (fun i b => (into P Q X (SplitObj.mk s g h)).2 i
      (Pos.child (P := P) (ϕ := wAlg S Q) (c := WType.mk s (fun q => (h q).1)) q b)))) =
    α (SplitObj.mk s g (fun q => foldAux α (h q).1 (h q).2))
  refine congrArg α (Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_)))
  · funext i p
    exact into_snd_here P Q X s g h i p
  · funext q
    refine congrArg (foldAux α (h q).1) ?_
    funext i b
    exact into_snd_child P Q X s g h i q b

/-- Canonical `PFunctorAlgHom` from `leastFpAlg P Q X` to any `(splitPFunctor P Q X)`-algebra
`B` in universe `uY`. -/
def foldHom {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX}
    (B : PFunctorAlg.{max uI uS uP uX, uQ, uY} (splitPFunctor P Q X)) :
    PFunctorAlgHom (leastFpAlg P Q X) B where
  toFun := fold (fun z => B.str (splitObjEquivPFunctor P Q X B.carrier z))
  comm p := by
    let α : SplitObj P Q X B.carrier → B.carrier :=
      fun z => B.str (splitObjEquivPFunctor P Q X B.carrier z)
    have hc := fold_comm α
      ((splitObjEquivPFunctor P Q X ((posContainer P (wAlg S Q)).Obj X)).symm p)
    exact hc.trans (congrArg B.str (splitObjEquivPFunctor_map P Q X (fold α)
      ((splitObjEquivPFunctor P Q X ((posContainer P (wAlg S Q)).Obj X)).symm p)))

end Catamorphism

section InitialityAndLambek

/-- Any map `g` commuting with `into` and `α` coincides pointwise with `fold α`, proved by induction
on `WType Q`. -/
theorem fold_unique {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX} {Y : Type uY} (α : SplitObj P Q X Y → Y)
    (g : (posContainer P (wAlg S Q)).Obj X → Y)
    (hcomm : ∀ z : SplitObj P Q X ((posContainer P (wAlg S Q)).Obj X),
      g (into P Q X z) = α (splitMap P Q X g z)) :
    ∀ x : (posContainer P (wAlg S Q)).Obj X, g x = fold α x := by
  rintro ⟨w, k⟩
  induction w with
  | mk s f ih =>
    change S at s
    change Q s → (PFunctor.mk S Q).W at f
    let g₀ : ∀ i : I, P i s → X i := fun i p => k i (Pos.here p)
    let h₀ : Q s → (posContainer P (wAlg S Q)).Obj X :=
      fun q => ⟨f q, fun i b => k i (Pos.child q b)⟩
    let z : SplitObj P Q X ((posContainer P (wAlg S Q)).Obj X) := SplitObj.mk s g₀ h₀
    have hinto : into P Q X z = ⟨WType.mk s f, k⟩ := by
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext i pos
      cases pos with
      | here p => exact into_snd_here P Q X s g₀ h₀ i p
      | child q b => exact into_snd_child P Q X s g₀ h₀ i q b
    have hstep : g ⟨WType.mk s f, k⟩ = α (splitMap P Q X g z) :=
      (congrArg g hinto).symm.trans (hcomm z)
    refine hstep.trans (congrArg α ?_)
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
    funext q
    exact ih q (fun i b => k i (Pos.child q b))

/-- Uniqueness of `(splitPFunctor P Q X)`-algebra homomorphisms out of `leastFpAlg P Q X`. -/
theorem foldHom_unique {I : Type uI} {S : Type uS} {P : I → S → Type uP} {Q : S → Type uQ}
    {X : I → Type uX}
    (B : PFunctorAlg.{max uI uS uP uX, uQ, uY} (splitPFunctor P Q X))
    (g : PFunctorAlgHom (leastFpAlg P Q X) B) :
    g = foldHom B := by
  ext x
  refine fold_unique (fun z => B.str (splitObjEquivPFunctor P Q X B.carrier z))
    g.toFun (fun z => ?_) x
  have hcomm := g.comm (splitObjEquivPFunctor P Q X ((posContainer P (wAlg S Q)).Obj X) z)
  exact hcomm.trans (congrArg B.str (splitObjEquivPFunctor_map P Q X g.toFun z).symm)

/-- Universe-polymorphic `PFunctorAlg` initiality: `leastFpAlg P Q X` is an initial
`(splitPFunctor P Q X)`-algebra with respect to algebras in any universe `uY`. -/
theorem leastFp_isInitialAlg {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX) :
    IsInitialPFunctorAlg.{max uI uS uP uX, uQ, max uI uS uP uQ uX, uY}
      (leastFpAlg P Q X) := by
  intro B
  exact ⟨⟨⟨foldHom B⟩, fun g => foldHom_unique B g⟩⟩

/-- Categorical `Endofunctor.Algebra` initiality: `leastFpEndofunctorAlg P Q X` is an initial
object in `CategoryTheory.Endofunctor.Algebra (splitFunctor P Q X)`. -/
def leastFp_isInitial {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX) :
    IsInitial (leastFpEndofunctorAlg P Q X) :=
  IsInitial.ofUniqueHom
    (fun B =>
      { f := ↾(fold (fun z => B.str z))
        h := by
          ext z
          exact (fold_comm (fun z => B.str z) z).symm })
    (fun B m => by
      ext x
      refine fold_unique (fun z => B.str z) m.f (fun z => ?_) x
      have hm := congrArg (fun k => k z) m.h
      exact hm.symm)

/-- Lambek's lemma applied to `leastFpEndofunctorAlg P Q X`: the structure map `↾(into P Q X)` is
a categorical isomorphism. -/
theorem leastFp_lambek_isIso {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX) :
    IsIso (leastFpEndofunctorAlg P Q X).str :=
  Endofunctor.Algebra.Initial.str_isIso (leastFp_isInitial P Q X)

/-- Lambek's isomorphism as an explicit `Equiv`:
`SplitObj P Q X ((posContainer P (wAlg S Q)).Obj X) ≃ (posContainer P (wAlg S Q)).Obj X`. -/
def leastFp_lambekEquiv {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX) :
    SplitObj P Q X ((posContainer P (wAlg S Q)).Obj X) ≃
      (posContainer P (wAlg S Q)).Obj X where
  toFun := into P Q X
  invFun := Endofunctor.Algebra.Initial.strInv (leastFp_isInitial P Q X)
  left_inv z :=
    congrArg (fun k => k z)
      (Endofunctor.Algebra.Initial.right_inv (leastFp_isInitial P Q X))
  right_inv x :=
    congrArg (fun k => k x)
      (Endofunctor.Algebra.Initial.left_inv (leastFp_isInitial P Q X))

@[simp]
lemma leastFp_lambekEquiv_apply {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX)
    (z : SplitObj P Q X ((posContainer P (wAlg S Q)).Obj X)) :
    leastFp_lambekEquiv P Q X z = into P Q X z :=
  rfl

@[simp]
lemma leastFp_lambekEquiv_symm_apply {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) (X : I → Type uX)
    (x : (posContainer P (wAlg S Q)).Obj X) :
    (leastFp_lambekEquiv P Q X).symm x =
      Endofunctor.Algebra.Initial.strInv (leastFp_isInitial P Q X) x :=
  rfl

end InitialityAndLambek

end Papers.arxiv_2409_02603
