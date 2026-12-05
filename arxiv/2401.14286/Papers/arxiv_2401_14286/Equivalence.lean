module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Abel, "Equivalence of Applicative
   Functors and Multifunctors", arXiv:2401.14286, https://arxiv.org/abs/2401.14286. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Monad
public import Papers.arxiv_2401_14286.Multifunctor

import Mathlib.Control.Applicative

/-!
# Equivalence of Applicative Functors and Multifunctors

This module formalizes Sections 2.1 and 2.2 of Andreas Abel,
*Equivalence of Applicative Functors and Multifunctors* (`arXiv:2401.14286`,
`main.tex`, lines 288–531), together with the resulting
bijective equivalences (`Equiv`) between lawful `Applicative` functors, McBride–Paterson
applicative functors, truncated `n ≤ 2` multifunctors, and arbitrary-arity lawful multifunctors.

## Main definitions

- `multifunctorAp`: idiomatic application `u ⊛ v = liftA2 id u v` (`main.tex:294–295`).
- `Multifunctor.toMcBrideApplicative`, `Multifunctor.toApplicative`: constructing an applicative
  functor from a multifunctor (`main.tex:288–380`).
- `applicativeLiftA`, `Applicative.toMultifunctor`: constructing the `liftA` family from an
  applicative functor (`main.tex:384–391`).
- `lawfulApplicativeEquivLawfulMultifunctor`: canonical bijection between lawful Lean
  `Applicative` instances and lawful `Multifunctor` instances on `F`.
- `mcBrideApplicativeEquivLawfulMultifunctor`: canonical bijection between `McBrideApplicative F`
  and lawful `Multifunctor` instances on `F`.
- `truncatedMultifunctorEquivLawfulMultifunctor`: canonical bijection between
  `TruncatedMultifunctor F` and lawful `Multifunctor` instances on `F`.

## Main results

- `multifunctor_identity`, `multifunctor_composition`, `multifunctor_homomorphism`,
  `multifunctor_interchange`: derivation of the four applicative laws from the multifunctor laws
  (`main.tex:299–380`).
- `frame` (`\label{lem:frame}`, `main.tex:395–402`): frame lemma for `applicativeLiftA`.
- `comp_zero_left` (`\label{lem:compnzero}`, `main.tex:411–451`): composition for $n = 0$.
- `comp_zero_right` (`\label{cor:compkzero}`, `main.tex:453–482`): composition for $k = 0$.
- `comp_liftA` (`\label{thm:comp}`, `main.tex:485–530`): composition theorem for $m = 0$.
- `Applicative.toLawfulMultifunctor`: full multifunctor laws for arbitrary $n, k, m$
  (`main.tex:404–409`).
- Concrete intended-domain witnesses for `List`, `Option`, and `Except E`.
-/

public section

namespace Papers.arxiv_2401_14286

universe u v

/-! ### Section 2.1: Multifunctors are applicative (`main.tex:288–380`) -/

section MultifunctorToApplicative

variable {F : Type u → Type v} [Multifunctor F]

/-- Idiomatic application obtained from a multifunctor as a special case of `liftA2`:
$u \circledast v = \mathrm{liftA}_2\,\mathrm{id}\,u\,v$ (`main.tex:290–297`). -/
@[expose] def multifunctorAp {A B : Type u} (u : F (A → B)) (v : F A) : F B :=
  liftA2 id u v

variable [LawfulMultifunctor F]

/-- Applicative **identity** law derived from the multifunctor laws (`main.tex:301–316`):
$\mathrm{pure}\,\mathrm{id} \circledast u = u$. -/
theorem multifunctor_identity {A : Type u} (u : F A) :
    multifunctorAp (liftA0 (id : A → A)) u = u := by
  calc multifunctorAp (liftA0 id) u
      = liftA2 id (liftA0 id) u := rfl
    _ = liftA1 (id id) u :=
        LawfulMultifunctor.liftA_comp (As := .nil) (Bs := .nil) (Ws := SnocList.nil.snoc A)
          (id : (A → A) → A → A) (id : A → A) PUnit.unit PUnit.unit (PUnit.unit, u)
    _ = liftA1 id u := rfl
    _ = u := LawfulMultifunctor.liftA_id u

/-- Applicative **composition** law derived from the multifunctor laws (`main.tex:318–346`):
$\mathrm{pure}\,(\cdot \circ \cdot) \circledast u \circledast v \circledast w =
 u \circledast (v \circledast w)$. -/
theorem multifunctor_composition {A B C : Type u}
    (u : F (B → C)) (v : F (A → B)) (w : F A) :
    multifunctorAp
      (multifunctorAp
        (multifunctorAp (liftA0 (@Function.comp A B C)) u) v) w =
    multifunctorAp u (multifunctorAp v w) := by
  let c : (B → C) → (A → B) → A → C := @Function.comp A B C
  have h1 : liftA2 id (liftA0 c) u = liftA1 c u :=
    LawfulMultifunctor.liftA_comp (As := .nil) (Bs := .nil) (Ws := SnocList.nil.snoc (B → C))
      id c PUnit.unit PUnit.unit (PUnit.unit, u)
  have h2 : liftA2 id (liftA1 c u) v = liftA2 c u v :=
    LawfulMultifunctor.liftA_comp (As := .nil) (Bs := SnocList.nil.snoc (B → C))
      (Ws := SnocList.nil.snoc (A → B)) id c PUnit.unit (PUnit.unit, u) (PUnit.unit, v)
  have h3 : liftA2 id (liftA2 c u v) w = liftA3 c u v w :=
    LawfulMultifunctor.liftA_comp (As := .nil)
      (Bs := (SnocList.nil.snoc (B → C)).snoc (A → B)) (Ws := SnocList.nil.snoc A)
      id c PUnit.unit ((PUnit.unit, u), v) (PUnit.unit, w)
  have h4 : liftA2 id u (liftA2 id v w) = liftA3 c u v w :=
    LawfulMultifunctor.liftA_comp (As := SnocList.nil.snoc (B → C))
      (Bs := (SnocList.nil.snoc (A → B)).snoc A) (Ws := .nil)
      id id (PUnit.unit, u) ((PUnit.unit, v), w) PUnit.unit
  calc multifunctorAp (multifunctorAp (multifunctorAp (liftA0 c) u) v) w
      = liftA2 id (liftA2 id (liftA2 id (liftA0 c) u) v) w := rfl
    _ = liftA2 id (liftA2 id (liftA1 c u) v) w := by rw [h1]
    _ = liftA2 id (liftA2 c u v) w := by rw [h2]
    _ = liftA3 c u v w := h3
    _ = liftA2 id u (liftA2 id v w) := h4.symm
    _ = multifunctorAp u (multifunctorAp v w) := rfl

/-- Applicative **homomorphism** law derived from the multifunctor laws (`main.tex:349–363`):
$\mathrm{pure}\,f \circledast \mathrm{pure}\,x = \mathrm{pure}\,(f\,x)$. -/
theorem multifunctor_homomorphism {A B : Type u} (f : A → B) (x : A) :
    multifunctorAp (liftA0 (F := F) f) (liftA0 x) = liftA0 (f x) := by
  calc multifunctorAp (liftA0 f) (liftA0 x)
      = liftA2 id (liftA0 f) (liftA0 x) := rfl
    _ = liftA1 (id f) (liftA0 x) :=
        LawfulMultifunctor.liftA_comp (As := .nil) (Bs := .nil) (Ws := SnocList.nil.snoc A)
          id f PUnit.unit PUnit.unit (PUnit.unit, liftA0 x)
    _ = liftA1 f (liftA0 x) := rfl
    _ = liftA0 (f x) :=
        LawfulMultifunctor.liftA_comp (As := .nil) (Bs := .nil) (Ws := .nil)
          f x PUnit.unit PUnit.unit PUnit.unit

/-- Applicative **interchange** law derived from the multifunctor laws (`main.tex:365–377`):
$u \circledast \mathrm{pure}\,x = \mathrm{pure}\,(\lambda f \mapsto f\,x) \circledast u$. -/
theorem multifunctor_interchange {A B : Type u} (u : F (A → B)) (x : A) :
    multifunctorAp u (liftA0 x) = multifunctorAp (liftA0 (fun f : A → B => f x)) u := by
  have h1 : liftA2 id u (liftA0 x) = liftA1 (fun f : A → B => f x) u :=
    LawfulMultifunctor.liftA_comp (As := SnocList.nil.snoc (A → B)) (Bs := .nil) (Ws := .nil)
      id x (PUnit.unit, u) PUnit.unit PUnit.unit
  have h2 : liftA2 id (liftA0 (fun f : A → B => f x)) u = liftA1 (fun f : A → B => f x) u :=
    LawfulMultifunctor.liftA_comp (As := .nil) (Bs := .nil) (Ws := SnocList.nil.snoc (A → B))
      id (fun f : A → B => f x) PUnit.unit PUnit.unit (PUnit.unit, u)
  exact h1.trans h2.symm

/-- Construct a `McBrideApplicative F` from a `LawfulMultifunctor F` (`main.tex:288–380`). -/
@[expose] def Multifunctor.toMcBrideApplicative : McBrideApplicative F where
  pure := liftA0
  ap := multifunctorAp
  identity := multifunctor_identity
  composition := multifunctor_composition
  interchange u x := (multifunctor_interchange u x).symm
  homomorphism f x := (multifunctor_homomorphism f x).symm

/-- Construct Lean's core `Applicative F` from a `Multifunctor F` (`main.tex:290–297`). -/
@[expose, instance_reducible] def Multifunctor.toApplicative : Applicative F where
  pure := liftA0
  seq f x := multifunctorAp f (x ())

/-- Every `LawfulMultifunctor F` induces a `LawfulApplicative F` (`main.tex:288–380`). -/
theorem Multifunctor.toLawfulApplicative :
    @LawfulApplicative F Multifunctor.toApplicative :=
  Multifunctor.toMcBrideApplicative.toLawfulApplicative

end MultifunctorToApplicative

/-! ### Section 2.2: Applicative functors are multifunctors (`main.tex:382–531`) -/

section ApplicativeToMultifunctor

variable {F : Type u → Type v} [Applicative F]

/-- Recursive definition of the multi-argument lifting family $\mathrm{liftA}_n$ from an
`Applicative F` (`main.tex:384–391`):
- $\mathrm{liftA}_0\,x = \mathrm{pure}\,x$,
- $\mathrm{liftA}_{n+1}\,f\,\vec u\,v = \mathrm{liftA}_n\,f\,\vec u \circledast v$. -/
@[expose] def applicativeLiftA :
    {As : SnocList.{u}} → {C : Type u} → Fun As C → ArgVec F As → F C
  | .nil, _, x, _ => pure x
  | .snoc As A, C, f, (u, v) => applicativeLiftA (As := As) (C := A → C) f u <*> v

/-- Construct a `Multifunctor F` from an `Applicative F` (`main.tex:384–391`). -/
@[expose, instance_reducible] def Applicative.toMultifunctor : Multifunctor F where
  liftA := applicativeLiftA

/-- Binary lifting coincides with $\mathrm{pure}\,f \circledast u \circledast v$
(`main.tex:168`). -/
theorem applicative_liftA2_eq {A B C : Type u} (f : A → B → C) (u : F A) (v : F B) :
    applicativeLiftA (As := (SnocList.nil.snoc A).snoc B) (C := C) f ((PUnit.unit, u), v) =
    pure f <*> u <*> v :=
  rfl

/-- **Lemma (Frame)** (`\label{lem:frame}`, `main.tex:395–402`):
If $\mathrm{liftA}_n\,f\,\vec u^n = \mathrm{liftA}_k\,g\,\vec v^k$, then
$\mathrm{liftA}_{n+m}\,f\,\vec u\,\vec w^m = \mathrm{liftA}_{k+m}\,g\,\vec v\,\vec w$.
Proved by induction on $m$ (`Ws`). -/
theorem frame {As Bs : SnocList.{u}} :
    ∀ {Ws : SnocList.{u}} {D : Type u}
      (f : Fun As (Fun Ws D)) (g : Fun Bs (Fun Ws D))
      (u : ArgVec F As) (v : ArgVec F Bs) (w : ArgVec F Ws),
      applicativeLiftA (As := As) (C := Fun Ws D) f u =
        applicativeLiftA (As := Bs) (C := Fun Ws D) g v →
      applicativeLiftA (As := As.append Ws) (C := D)
        (uncurryFun (As := As) (Ws := Ws) (D := D) f)
        (ArgVec.append (As := As) (Bs := Ws) u w) =
      applicativeLiftA (As := Bs.append Ws) (C := D)
        (uncurryFun (As := Bs) (Ws := Ws) (D := D) g)
        (ArgVec.append (As := Bs) (Bs := Ws) v w)
  | .nil, _, _, _, _, _, PUnit.unit, h => h
  | .snoc Ws' W, D, f, g, u, v, (w', x), h =>
    congrArg (· <*> x) (frame (As := As) (Bs := Bs) (Ws := Ws') (D := W → D) f g u v w' h)

variable [LawfulApplicative F]

/-- Interdefinability of idiomatic application and `liftA2` (`main.tex:169`):
$h \circledast u = \mathrm{liftA}_2\,(\lambda f\,x \mapsto f\,x)\,h\,u$. -/
theorem applicative_seq_eq_liftA2 {A B : Type u} (h : F (A → B)) (u : F A) :
    h <*> u =
    applicativeLiftA (As := (SnocList.nil.snoc (A → B)).snoc A) (C := B)
      (fun f x => f x) ((PUnit.unit, h), u) := by
  change h <*> u = (pure id <*> h <*> u)
  rw [pure_id_seq]

/-- Multifunctor **identity** law for `applicativeLiftA` (`main.tex:392`). -/
theorem applicativeLiftA_id {A : Type u} (u : F A) :
    applicativeLiftA (As := SnocList.nil.snoc A) (C := A) id (PUnit.unit, u) = u :=
  pure_id_seq u

/-- **Lemma (Composition for $n = 0$)** (`\label{lem:compnzero}`, `main.tex:411–451`):
$\mathrm{liftA}_1\,f\,(\mathrm{liftA}_k\,g\,\vec v) =
 \mathrm{liftA}_k\,(f \circ^k_0 g)\,\vec v$.
Proved by induction on $k$ (`Bs`). -/
theorem comp_zero_left :
    ∀ {Bs : SnocList.{u}} {C D : Type u}
      (f : C → D) (g : Fun Bs C) (v : ArgVec F Bs),
      applicativeLiftA (As := SnocList.nil.snoc C) (C := D) f
        (PUnit.unit, applicativeLiftA (As := Bs) (C := C) g v) =
      applicativeLiftA (As := Bs) (C := D) (funMap (As := Bs) (C := C) (D := D) f g) v
  | .nil, C, D, f, x, PUnit.unit =>
    (pure_seq f (pure (x : C))).trans (map_pure f (x : C))
  | .snoc Bs' B, C, D, f, g, (v', w) => by
    let c : (C → D) → (B → C) → B → D := @Function.comp B C D
    let gv : F (B → C) := applicativeLiftA (As := Bs') (C := B → C) g v'
    have hAssoc : pure f <*> (gv <*> w) = pure c <*> pure f <*> gv <*> w := by
      rw [pure_seq (g := c), ← seq_assoc w gv (pure f)]
    have hHom : pure c <*> pure f = (pure (f ∘ ·) : F ((B → C) → B → D)) :=
      (pure_seq c (pure f)).trans (map_pure c f)
    calc applicativeLiftA (As := SnocList.nil.snoc C) (C := D) f
          (PUnit.unit, applicativeLiftA (As := Bs'.snoc B) (C := C) g (v', w))
        = pure f <*> (gv <*> w) := rfl
      _ = pure c <*> pure f <*> gv <*> w := hAssoc
      _ = pure (f ∘ ·) <*> gv <*> w := by rw [hHom]
      _ = applicativeLiftA (As := Bs') (C := B → D)
            (funMap (As := Bs') (C := B → C) (D := B → D) (f ∘ ·) g) v' <*> w := by
          exact congrArg (· <*> w)
            (comp_zero_left (Bs := Bs') (C := B → C) (D := B → D) (f ∘ ·) g v')
      _ = applicativeLiftA (As := Bs'.snoc B) (C := D)
            (funMap (As := Bs'.snoc B) (C := C) (D := D) f g) (v', w) := rfl

/-- Equivalent form of `comp_zero_left` (`\label{lem:compnzero}`, `main.tex:414`) stated
directly in terms of generalized composition `comp (As := .nil) f g`. -/
theorem comp_zero_left_comp {Bs : SnocList.{u}} {C D : Type u}
    (f : C → D) (g : Fun Bs C) (v : ArgVec F Bs) :
    applicativeLiftA (As := SnocList.nil.snoc C) (C := D) f
      (PUnit.unit, applicativeLiftA (As := Bs) (C := C) g v) =
    applicativeLiftA (As := SnocList.nil.append Bs) (C := D)
      (comp (As := .nil) (Bs := Bs) (C := C) (D := D) f g)
      (ArgVec.append (As := .nil) (Bs := Bs) PUnit.unit v) := by
  refine (comp_zero_left (Bs := Bs) (C := C) (D := D) f g v).trans ?_
  let : Multifunctor F := Applicative.toMultifunctor
  exact liftA_heq (SnocList.nil_append Bs).symm
    (comp_nil_left_heq (Bs := Bs) (C := C) (D := D) f g).symm
    (ArgVec.nil_append_heq (F := F) v).symm

/-- **Corollary (Composition for $k = 0$)** (`\label{cor:compkzero}`, `main.tex:453–482`):
$\mathrm{liftA}_{n+1}\,f\,\vec u\,(\mathrm{pure}\,x) =
 \mathrm{liftA}_n\,(f \circ^0_n x)\,\vec u$. -/
theorem comp_zero_right {As : SnocList.{u}} {C D : Type u}
    (f : Fun (As.snoc C) D) (u : ArgVec F As) (x : C) :
    applicativeLiftA (As := As.snoc C) (C := D) f (u, pure x) =
    applicativeLiftA (As := As) (C := D)
      (comp (As := As) (Bs := .nil) (C := C) (D := D) f x) u := by
  calc applicativeLiftA (As := As.snoc C) (C := D) f (u, pure x)
      = applicativeLiftA (As := As) (C := C → D) f u <*> pure x := rfl
    _ = pure (fun k : C → D => k x) <*> applicativeLiftA (As := As) (C := C → D) f u := by
        rw [pure_seq, seq_pure]
    _ = applicativeLiftA (As := As) (C := D)
          (funMap (As := As) (C := C → D) (D := D) (fun k => k x) f) u :=
        comp_zero_left (Bs := As) (C := C → D) (D := D) (fun k => k x) f u
    _ = applicativeLiftA (As := As) (C := D)
          (comp (As := As) (Bs := .nil) (C := C) (D := D) f x) u := rfl

/-- **Theorem (Composition)** (`\label{thm:comp}`, `main.tex:485–530`):
$\mathrm{liftA}_{n+1}\,f\,\vec u^n\,(\mathrm{liftA}_k\,g\,\vec v^k) =
 \mathrm{liftA}_{n+k}\,(f \circ^k_n g)\,\vec u\,\vec v$.
Proved by induction on $k$ (`Bs`), using `comp_zero_right` in the base case and
applicative composition together with `comp_zero_left` in the inductive step. -/
theorem comp_liftA {As : SnocList.{u}} :
    ∀ {Bs : SnocList.{u}} {C D : Type u}
      (f : Fun (As.snoc C) D) (g : Fun Bs C)
      (u : ArgVec F As) (v : ArgVec F Bs),
      applicativeLiftA (As := As.snoc C) (C := D) f
        (u, applicativeLiftA (As := Bs) (C := C) g v) =
      applicativeLiftA (As := As.append Bs) (C := D)
        (comp (As := As) (Bs := Bs) (C := C) (D := D) f g)
        (ArgVec.append (As := As) (Bs := Bs) u v)
  | .nil, C, D, f, x, u, PUnit.unit =>
    comp_zero_right (As := As) (C := C) (D := D) f u x
  | .snoc Bs' B, C, D, f, g, u, (v', w) => by
    let c : (C → D) → (B → C) → B → D := @Function.comp B C D
    calc applicativeLiftA (As := As.snoc C) (C := D) f
          (u, applicativeLiftA (As := Bs'.snoc B) (C := C) g (v', w))
        = applicativeLiftA (As := As) (C := C → D) f u <*>
            (applicativeLiftA (As := Bs') (C := B → C) g v' <*> w) := rfl
      _ = pure c <*> applicativeLiftA (As := As) (C := C → D) f u <*>
            applicativeLiftA (As := Bs') (C := B → C) g v' <*> w := by
          rw [pure_seq, seq_assoc]
      _ = applicativeLiftA (As := As) (C := (B → C) → B → D)
            (funMap (As := As) (C := C → D) (D := (B → C) → B → D) c f) u <*>
            applicativeLiftA (As := Bs') (C := B → C) g v' <*> w := by
          rw [← comp_zero_left (Bs := As) (C := C → D) (D := (B → C) → B → D) c f u]
          rfl
      _ = applicativeLiftA (As := As.append Bs') (C := B → D)
            (comp (As := As) (Bs := Bs') (C := B → C) (D := B → D)
              (funMap (As := As) (C := C → D) (D := (B → C) → B → D) c f) g)
            (ArgVec.append (As := As) (Bs := Bs') u v') <*> w := by
          exact congrArg (· <*> w)
            (comp_liftA (As := As) (Bs := Bs') (C := B → C) (D := B → D)
              (funMap (As := As) (C := C → D) (D := (B → C) → B → D) c f) g u v')
      _ = applicativeLiftA (As := As.append (Bs'.snoc B)) (C := D)
            (comp (As := As) (Bs := Bs'.snoc B) (C := C) (D := D) f g)
            (ArgVec.append (As := As) (Bs := Bs'.snoc B) u (v', w)) := rfl

/-- Full multifunctor composition law for arbitrary $n, k, m$ (`main.tex:254–257, 404–409`),
obtained by combining `comp_liftA` (`thm:comp`) with `frame` (`lem:frame`). -/
theorem applicativeLiftA_comp {As Bs Ws : SnocList.{u}} {C D : Type u}
    (f : Fun (As.snoc C) (Fun Ws D)) (g : Fun Bs C)
    (u : ArgVec F As) (v : ArgVec F Bs) (w : ArgVec F Ws) :
    applicativeLiftA (As := (As.snoc C).append Ws) (C := D)
      (uncurryFun (As := As.snoc C) (Ws := Ws) (D := D) f)
      (ArgVec.append (As := As.snoc C) (Bs := Ws)
        (u, applicativeLiftA (As := Bs) (C := C) g v) w) =
    applicativeLiftA (As := (As.append Bs).append Ws) (C := D)
      (uncurryFun (As := As.append Bs) (Ws := Ws) (D := D)
        (comp (As := As) (Bs := Bs) (C := C) (D := Fun Ws D) f g))
      (ArgVec.append (As := As.append Bs) (Bs := Ws)
        (ArgVec.append (As := As) (Bs := Bs) u v) w) :=
  frame (As := As.snoc C) (Bs := As.append Bs) (Ws := Ws) (D := D) f
    (comp (As := As) (Bs := Bs) (C := C) (D := Fun Ws D) f g)
    (u, applicativeLiftA (As := Bs) (C := C) g v)
    (ArgVec.append (As := As) (Bs := Bs) u v) w
    (comp_liftA (As := As) (Bs := Bs) (C := C) (D := Fun Ws D) f g u v)

/-- Every `LawfulApplicative F` induces a `LawfulMultifunctor F` (`main.tex:382–531`). -/
theorem Applicative.toLawfulMultifunctor :
    @LawfulMultifunctor F Applicative.toMultifunctor :=
  @LawfulMultifunctor.mk F Applicative.toMultifunctor
    (fun {_} u => applicativeLiftA_id u)
    (fun {_ _ _ _ _} f g u v w => applicativeLiftA_comp f g u v w)

end ApplicativeToMultifunctor

/-! ### Round-Trip Identities and Bijective Equivalences -/

/-- Round-trip `Applicative → Multifunctor → Applicative` recovers the original lawful
`Applicative F` instance identically. -/
theorem toApplicative_toMultifunctor {F : Type u → Type v}
    (inst : Applicative F) (hlaw : @LawfulApplicative F inst) :
    @Multifunctor.toApplicative F (@Applicative.toMultifunctor F inst) = inst := by
  let : Applicative F := inst
  have : LawfulApplicative F := hlaw
  let M : Multifunctor F := @Applicative.toMultifunctor F inst
  have hM : @LawfulMultifunctor F M := @Applicative.toLawfulMultifunctor F inst hlaw
  exact @Applicative.ext F (@Multifunctor.toApplicative F M) inst
    (@Multifunctor.toLawfulApplicative F M hM) hlaw
    (fun _ => rfl)
    (fun f x => by
      change pure id <*> f <*> x = f <*> x
      rw [pure_id_seq])

private theorem liftA_fromApplicative_eq {F : Type u → Type v}
    [Multifunctor F] [LawfulMultifunctor F] :
    ∀ {As : SnocList.{u}} {C : Type u} (f : Fun As C) (u : ArgVec F As),
      @applicativeLiftA F Multifunctor.toApplicative As C f u =
      Multifunctor.liftA (As := As) (C := C) f u
  | .nil, _, _, PUnit.unit => rfl
  | .snoc As' A, C, f, (u', x) => by
    have ih := liftA_fromApplicative_eq (As := As') (C := A → C) f u'
    change multifunctorAp (@applicativeLiftA F Multifunctor.toApplicative As' (A → C) f u') x =
      Multifunctor.liftA (As := As'.snoc A) (C := C) f (u', x)
    rw [ih]
    have hComp := LawfulMultifunctor.liftA_comp (F := F)
      (As := .nil) (Bs := As') (Ws := SnocList.nil.snoc A) (C := A → C) (D := C)
      (id : (A → C) → A → C) f PUnit.unit u' (PUnit.unit, x)
    refine hComp.trans ?_
    have hSnoc : (SnocList.nil.append As').snoc A = As'.snoc A :=
      congrArg (fun Cs => SnocList.snoc Cs A) (SnocList.nil_append As')
    have hFun : HEq (comp (As := .nil) (Bs := As') (C := A → C) (D := A → C) id f) f :=
      (comp_nil_left_heq (Bs := As') (C := A → C) (D := A → C) id f).trans
        (heq_of_eq (funMap_id (As := As') (C := A → C) f))
    have hArg : HEq (ArgVec.append (As := .nil) (Bs := As') PUnit.unit u', x) (u', x) := by
      have hSn := SnocList.nil_append As'
      have hA := ArgVec.nil_append_heq (F := F) u'
      have hPair : ∀ {α α' β : Type v} (hα : α = α') {a : α} {a' : α'} (_ : HEq a a') (b : β),
          HEq (a, b) (a', b) := by
        intro α α' β hα a a' ha b
        subst hα
        cases ha
        rfl
      exact hPair (congrArg (ArgVec F) hSn) hA x
    exact liftA_heq hSnoc hFun hArg

/-- Round-trip `Multifunctor → Applicative → Multifunctor` recovers the original lawful
`Multifunctor F` instance identically. -/
theorem toMultifunctor_toApplicative {F : Type u → Type v}
    (M : Multifunctor F) (hM : @LawfulMultifunctor F M) :
    @Applicative.toMultifunctor F (@Multifunctor.toApplicative F M) = M := by
  let : Multifunctor F := M
  have : LawfulMultifunctor F := hM
  ext As C f u
  exact liftA_fromApplicative_eq f u

/-- **Main Equivalence Theorem**: for every type constructor `F : Type u → Type v`,
lawful Lean `Applicative` instances on `F` are in canonical bijection with lawful
`Multifunctor` instances on `F` (`arXiv:2401.14286`, Section 2). -/
def lawfulApplicativeEquivLawfulMultifunctor (F : Type u → Type v) :
    { inst : Applicative F // @LawfulApplicative F inst } ≃
    { inst : Multifunctor F // @LawfulMultifunctor F inst } where
  toFun p := ⟨@Applicative.toMultifunctor F p.1, @Applicative.toLawfulMultifunctor F p.1 p.2⟩
  invFun q := ⟨@Multifunctor.toApplicative F q.1, @Multifunctor.toLawfulApplicative F q.1 q.2⟩
  left_inv p := Subtype.ext (toApplicative_toMultifunctor p.1 p.2)
  right_inv q := Subtype.ext (toMultifunctor_toApplicative q.1 q.2)

/-- Canonical bijection between McBride–Paterson applicative functors (`main.tex:91–138`)
and lawful multifunctors (`main.tex:245–262`). -/
def mcBrideApplicativeEquivLawfulMultifunctor (F : Type u → Type v) :
    McBrideApplicative F ≃ { inst : Multifunctor F // @LawfulMultifunctor F inst } :=
  (mcBrideApplicativeEquivLawfulApplicative F).trans (lawfulApplicativeEquivLawfulMultifunctor F)

/-- Canonical bijection between the truncated `n ≤ 2` presentation (`main.tex:187–213`)
and arbitrary-arity lawful multifunctors (`main.tex:245–262`). -/
def truncatedMultifunctorEquivLawfulMultifunctor (F : Type u → Type v) :
    TruncatedMultifunctor F ≃ { inst : Multifunctor F // @LawfulMultifunctor F inst } where
  toFun T :=
    ⟨@Applicative.toMultifunctor F T.toMcBrideApplicative.toApplicative,
     @Applicative.toLawfulMultifunctor F T.toMcBrideApplicative.toApplicative
       T.toMcBrideApplicative.toLawfulApplicative⟩
  invFun q := @TruncatedMultifunctor.ofLawfulMultifunctor F q.1 q.2
  left_inv T := by
    apply TruncatedMultifunctor.ext
    · intro A x
      rfl
    · intro A B f u
      exact congrFun (T.law2_hom id f) u
    · intro A B C f u v
      change T.liftA2 id (T.liftA2 id (T.liftA0 f) u) v = T.liftA2 f u v
      have h1 : T.liftA2 id (T.liftA0 f) u = T.liftA1 f u :=
        congrFun (T.law2_hom id f) u
      rw [h1]
      exact congrFun (T.law4_comp_left id f u) v
  right_inv q := by
    rcases q with ⟨M, hM⟩
    apply Subtype.ext
    exact toMultifunctor_toApplicative M hM

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Non-commutative, effectful multifunctor instance on `List`. -/
instance instMultifunctorList : Multifunctor.{u, u} List :=
  Applicative.toMultifunctor

/-- `List` satisfies `LawfulMultifunctor`. -/
instance instLawfulMultifunctorList : LawfulMultifunctor.{u, u} List :=
  Applicative.toLawfulMultifunctor

/-- Multifunctor instance on `Option`. -/
instance instMultifunctorOption : Multifunctor.{u, u} Option :=
  Applicative.toMultifunctor

/-- `Option` satisfies `LawfulMultifunctor`. -/
instance instLawfulMultifunctorOption : LawfulMultifunctor.{u, u} Option :=
  Applicative.toLawfulMultifunctor

/-- Non-commutative error-propagating multifunctor instance on `Except E`. -/
instance instMultifunctorExcept (E : Type u) :
    Multifunctor.{u, u} (Except E) :=
  Applicative.toMultifunctor

/-- `Except E` satisfies `LawfulMultifunctor`. -/
instance instLawfulMultifunctorExcept (E : Type u) :
    LawfulMultifunctor.{u, u} (Except E) :=
  Applicative.toLawfulMultifunctor

/-- Concrete ternary lifting witness on `List Nat`, demonstrating genuine non-degenerate
computational semantics of `liftA3`. -/
theorem listMultifunctor_liftA3_witness :
    liftA3 (F := List) (fun x y z : Nat => x + y + z) [1, 2] [10] [100, 200] =
    [111, 211, 112, 212] :=
  rfl

/-- Non-commutativity witness for `List`, showing that the formalization covers
genuinely order-sensitive (non-commutative) applicative functors. -/
theorem listMultifunctor_noncommutative_witness :
    liftA2 (F := List) Prod.mk [1, 2] [3, 4] ≠
    liftA2 (F := List) (fun y x => (x, y)) [3, 4] [1, 2] := by
  decide

/-- Concrete `TruncatedMultifunctor` witness on `List` via
`truncatedMultifunctorEquivLawfulMultifunctor`. -/
theorem list_truncatedMultifunctor_nonempty :
    Nonempty (TruncatedMultifunctor.{u, u} List) :=
  ⟨(truncatedMultifunctorEquivLawfulMultifunctor List).symm
    ⟨instMultifunctorList, instLawfulMultifunctorList⟩⟩

end Papers.arxiv_2401_14286
