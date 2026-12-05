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

public import Papers.arxiv_2401_14286.GeneralizedComp

import Mathlib.Control.Applicative

/-!
# Multifunctors, McBride–Paterson Applicative Functors, and the `n ≤ 2` Truncation

This module formalizes the core algebraic structures from Sections 1 and 2 of Andreas Abel,
*Equivalence of Applicative Functors and Multifunctors* (`arXiv:2401.14286`,
`main.tex`, lines 91–287):

1. `McBrideApplicative`: the two-operation (`pure`, `ap`), four-law (`identity`, `composition`,
   `interchange`, `homomorphism`) presentation of McBride and Paterson (2008), proved equivalent
   to Lean's canonical `{ inst : Applicative F // @LawfulApplicative F inst }`.
2. `Multifunctor` and `LawfulMultifunctor`: the arbitrary-arity family `liftA` (`main.tex:245–262`)
   satisfying the identity and generalized-composition laws, with functoriality, pure-computation,
   iterated-pure, and truncated `n ≤ 2` consequences (`main.tex:191–212, 269–286`).
3. `TruncatedMultifunctor`: the `n ≤ 2` truncation (`liftA0`, `liftA1`, `liftA2`) together with
   the functor laws and the eight displayed composition laws (`main.tex:187–213`), proved
   sufficient to induce a `McBrideApplicative`.

## Main definitions

- `Multifunctor`, `LawfulMultifunctor`: arbitrary-arity multifunctor class and laws.
- `liftACurried`, `liftA0`, `liftA1`, `liftA2`, `liftA3`: curried and low-arity lifting operations.
- `McBrideApplicative`: McBride–Paterson applicative functor structure (`main.tex:91–138`).
- `TruncatedMultifunctor`: truncated `n ≤ 2` applicative presentation (`main.tex:187–213`).

## Main results

- `mcBrideApplicativeEquivLawfulApplicative`: bijection between `McBrideApplicative F` and
  lawful Lean `Applicative F` instances.
- `LawfulMultifunctor.liftA1_comp`, `LawfulMultifunctor.liftA_comp_pure`,
  `LawfulMultifunctor.liftA_cons_pure`, `LawfulMultifunctor.liftA_iterated_pure`: consequences
  of the multifunctor laws (`main.tex:269–286`).
- `LawfulMultifunctor.liftA1_liftA0` through `LawfulMultifunctor.liftA2_liftA2_right`: all eight
  truncated `n ≤ 2` laws (`main.tex:192–211`).
- `TruncatedMultifunctor.toMcBrideApplicative`: sufficiency of the truncated `n ≤ 2` laws.
-/

public section

namespace Papers.arxiv_2401_14286

universe u v

/-- A multifunctor on `F : Type u → Type v` is witnessed by a family of multi-argument lifting
functions $\mathrm{liftA}_n : (A_1 \to \dots \to A_n \to C) \to F A_1 \to \dots \to F A_n \to F C$
for all $n \ge 0$ (`main.tex:245–249`), presented via heterogeneous argument vectors `ArgVec F As`
(canonically equivalent to the curried signature `FunF F As (F C)` via `funFEquivArgVecFun`). -/
class Multifunctor (F : Type u → Type v) where
  /-- Lift an $n$-ary curried function `Fun As C` to act on `ArgVec F As`. -/
  liftA : {As : SnocList.{u}} → {C : Type u} → Fun As C → ArgVec F As → F C

/-- Extensionality for `Multifunctor` instances. -/
@[ext] theorem Multifunctor.ext {F : Type u → Type v} {M₁ M₂ : Multifunctor F}
    (h : ∀ {As : SnocList.{u}} {C : Type u} (f : Fun As C) (u : ArgVec F As),
      M₁.liftA (As := As) (C := C) f u = M₂.liftA (As := As) (C := C) f u) :
    M₁ = M₂ := by
  cases M₁
  cases M₂
  congr
  funext As C f u
  exact h f u

/-- Curried multi-argument lifting `(A₁ → ⋯ → Aₙ → C) → F A₁ → ⋯ → F Aₙ → F C`
(`main.tex:247–248`). -/
@[expose] def liftACurried {F : Type u → Type v} [Multifunctor F]
    {As : SnocList.{u}} {C : Type u} (f : Fun As C) : FunF F As (F C) :=
  curryArgVec (As := As) (B := F C) (Multifunctor.liftA (As := As) (C := C) f)

/-- Nullary lifting $\mathrm{liftA}_0 : A \to F A$ (`main.tex:180, 273`). -/
@[expose] def liftA0 {F : Type u → Type v} [Multifunctor F] {A : Type u} (x : A) : F A :=
  Multifunctor.liftA (As := .nil) (C := A) x PUnit.unit

/-- Unary lifting $\mathrm{liftA}_1 : (A \to B) \to F A \to F B$ (`main.tex:179, 269`). -/
@[expose] def liftA1 {F : Type u → Type v} [Multifunctor F] {A B : Type u}
    (f : A → B) (u : F A) : F B :=
  Multifunctor.liftA (As := SnocList.nil.snoc A) (C := B) f (PUnit.unit, u)

/-- Binary lifting $\mathrm{liftA}_2 : (A \to B \to C) \to F A \to F B \to F C$
(`main.tex:163`). -/
@[expose] def liftA2 {F : Type u → Type v} [Multifunctor F] {A B C : Type u}
    (f : A → B → C) (u : F A) (v : F B) : F C :=
  Multifunctor.liftA (As := (SnocList.nil.snoc A).snoc B) (C := C) f ((PUnit.unit, u), v)

/-- Ternary lifting $\mathrm{liftA}_3 : (A \to B \to C \to D) \to F A \to F B \to F C \to F D$
(`main.tex:334`). -/
@[expose] def liftA3 {F : Type u → Type v} [Multifunctor F] {A B C D : Type u}
    (f : A → B → C → D) (u : F A) (v : F B) (w : F C) : F D :=
  Multifunctor.liftA (As := ((SnocList.nil.snoc A).snoc B).snoc C) (C := D) f
    (((PUnit.unit, u), v), w)

/-- Congruence for `Multifunctor.liftA` across equal `SnocList` indices. -/
theorem liftA_heq {F : Type u → Type v} [Multifunctor F]
    {As₁ As₂ : SnocList.{u}} {C : Type u}
    {f₁ : Fun As₁ C} {f₂ : Fun As₂ C}
    {u₁ : ArgVec F As₁} {u₂ : ArgVec F As₂}
    (hAs : As₁ = As₂) (hf : HEq f₁ f₂) (hu : HEq u₁ u₂) :
    Multifunctor.liftA (As := As₁) (C := C) f₁ u₁ =
    Multifunctor.liftA (As := As₂) (C := C) f₂ u₂ := by
  subst hAs
  cases hf
  cases hu
  rfl

/-- Lawful multifunctor axioms (`main.tex:250–262`):
- **identity**: $\mathrm{liftA}_1\,\mathrm{id} = \mathrm{id}$,
- **composition**:
  $\mathrm{liftA}_{n+1+m}\,f\,\vec u^n\,(\mathrm{liftA}_k\,g\,\vec v^k)\,\vec w^m =
   \mathrm{liftA}_{n+k+m}\,(f \circ^k_n g)\,\vec u\,\vec v\,\vec w$. -/
class LawfulMultifunctor (F : Type u → Type v) [Multifunctor F] : Prop where
  /-- First (identity) multifunctor law: $\mathrm{liftA}_1\,\mathrm{id}\,u = u$
  (`main.tex:253`). -/
  liftA_id : ∀ {A : Type u} (u : F A), liftA1 (F := F) id u = u
  /-- Second (composition) multifunctor law (`main.tex:254–257`). -/
  liftA_comp :
    ∀ {As Bs Ws : SnocList.{u}} {C D : Type u}
      (f : Fun (As.snoc C) (Fun Ws D)) (g : Fun Bs C)
      (u : ArgVec F As) (v : ArgVec F Bs) (w : ArgVec F Ws),
      Multifunctor.liftA (As := (As.snoc C).append Ws) (C := D)
        (uncurryFun (As := As.snoc C) (Ws := Ws) (D := D) f)
        (ArgVec.append (As := As.snoc C) (Bs := Ws)
          (u, Multifunctor.liftA (As := Bs) (C := C) g v) w) =
      Multifunctor.liftA (As := (As.append Bs).append Ws) (C := D)
        (uncurryFun (As := As.append Bs) (Ws := Ws) (D := D)
          (comp (As := As) (Bs := Bs) (C := C) (D := Fun Ws D) f g))
        (ArgVec.append (As := As.append Bs) (Bs := Ws)
          (ArgVec.append (As := As) (Bs := Bs) u v) w)

namespace LawfulMultifunctor

variable {F : Type u → Type v} [Multifunctor F] [LawfulMultifunctor F]

/-- Point-free identity law $\mathrm{liftA}_1\,\mathrm{id} = \mathrm{id}$ (`main.tex:253`). -/
theorem liftA1_id_eq {A : Type u} : (liftA1 (F := F) (A := A) id) = id :=
  funext liftA_id

/-- Point-free curried composition law matching the `w`-abstracted form at `main.tex:255–257`. -/
theorem liftA_comp_curried {As Bs Ws : SnocList.{u}} {C D : Type u}
    (f : Fun (As.snoc C) (Fun Ws D)) (g : Fun Bs C)
    (u : ArgVec F As) (v : ArgVec F Bs) :
    curryArgVec (As := Ws) (B := F D)
      (fun w => Multifunctor.liftA (As := (As.snoc C).append Ws) (C := D)
        (uncurryFun (As := As.snoc C) (Ws := Ws) (D := D) f)
        (ArgVec.append (As := As.snoc C) (Bs := Ws)
          (u, Multifunctor.liftA (As := Bs) (C := C) g v) w)) =
    curryArgVec (As := Ws) (B := F D)
      (fun w => Multifunctor.liftA (As := (As.append Bs).append Ws) (C := D)
        (uncurryFun (As := As.append Bs) (Ws := Ws) (D := D)
          (comp (As := As) (Bs := Bs) (C := C) (D := Fun Ws D) f g))
        (ArgVec.append (As := As.append Bs) (Bs := Ws)
          (ArgVec.append (As := As) (Bs := Bs) u v) w)) :=
  congrArg (curryArgVec (As := Ws) (B := F D)) (funext (liftA_comp f g u v))

/-- Specialization of `liftA_comp` to $m = 0$ (`Ws = .nil`, `main.tex:405–408`). -/
theorem liftA_comp_nil {As Bs : SnocList.{u}} {C D : Type u}
    (f : Fun (As.snoc C) D) (g : Fun Bs C)
    (u : ArgVec F As) (v : ArgVec F Bs) :
    Multifunctor.liftA (As := As.snoc C) (C := D) f
      (u, Multifunctor.liftA (As := Bs) (C := C) g v) =
    Multifunctor.liftA (As := As.append Bs) (C := D)
      (comp (As := As) (Bs := Bs) (C := C) (D := D) f g)
      (ArgVec.append (As := As) (Bs := Bs) u v) :=
  liftA_comp (Ws := .nil) f g u v PUnit.unit

/-- Second functor law recovered as $n = m = 0, k = 1$ (`main.tex:269–272`). -/
theorem liftA1_comp {A B C : Type u} (f : B → C) (g : A → B) (v : F A) :
    liftA1 f (liftA1 g v) = liftA1 (f ∘ g) v :=
  liftA_comp (As := .nil) (Bs := SnocList.nil.snoc A) (Ws := .nil) f g
    PUnit.unit (PUnit.unit, v) PUnit.unit

/-- Specialization of `liftA_comp` to a pure argument ($k = 0$, `main.tex:275–279`). -/
theorem liftA_comp_pure {As Ws : SnocList.{u}} {C D : Type u}
    (f : Fun (As.snoc C) (Fun Ws D)) (u : ArgVec F As) (x : C) (w : ArgVec F Ws) :
    Multifunctor.liftA (As := (As.snoc C).append Ws) (C := D)
      (uncurryFun (As := As.snoc C) (Ws := Ws) (D := D) f)
      (ArgVec.append (As := As.snoc C) (Bs := Ws) (u, liftA0 x) w) =
    Multifunctor.liftA (As := As.append Ws) (C := D)
      (uncurryFun (As := As) (Ws := Ws) (D := D)
        (comp (As := As) (Bs := .nil) (C := C) (D := Fun Ws D) f x))
      (ArgVec.append (As := As) (Bs := Ws) u w) :=
  liftA_comp (As := As) (Bs := .nil) (Ws := Ws) f x u PUnit.unit w

/-- Homomorphism law for `liftA1` and `liftA0` ($n = m = k = 0$, `main.tex:192, 280`). -/
theorem liftA1_liftA0 {A B : Type u} (f : A → B) (x : A) :
    liftA1 (F := F) f (liftA0 x) = liftA0 (f x) :=
  liftA_comp_pure (As := .nil) (Ws := .nil) f PUnit.unit x PUnit.unit

/-- Absorbing a leading pure argument ($n = k = 0$, `main.tex:282–283`):
$\mathrm{liftA}_{1+m}\,f\,(\mathrm{pure}\,x)\,\vec w = \mathrm{liftA}_m\,(f\,x)\,\vec w$. -/
theorem liftA_cons_pure {Ws : SnocList.{u}} {C D : Type u}
    (f : C → Fun Ws D) (x : C) (w : ArgVec F Ws) :
    Multifunctor.liftA (As := (SnocList.nil.snoc C).append Ws) (C := D)
      (uncurryFun (As := SnocList.nil.snoc C) (Ws := Ws) (D := D) f)
      (ArgVec.append (As := SnocList.nil.snoc C) (Bs := Ws) (PUnit.unit, liftA0 x) w) =
    Multifunctor.liftA (As := Ws) (C := D) (f x) w := by
  have h1 := liftA_comp_pure (As := .nil) (Ws := Ws) (C := C) (D := D) f PUnit.unit x w
  refine h1.trans (liftA_heq (SnocList.nil_append Ws) ?_ (ArgVec.nil_append_heq w))
  have hAux : ∀ {Vs : SnocList.{u}} {E : Type u} (h : Fun Vs E),
      HEq (uncurryFun (As := .nil) (Ws := Vs) (D := E) h) h := by
    intro Vs
    induction Vs with
    | nil => intro E h; exact HEq.rfl
    | snoc Vs' V ih => intro E h; exact ih (E := V → E) h
  exact hAux (f x)

/-- Iterated pure law (`main.tex:284–286`):
$\mathrm{liftA}_n\,f\,(\mathrm{pure}\,x_1)\,\dots\,(\mathrm{pure}\,x_n) =
 \mathrm{pure}\,(f\,x_1\,\dots\,x_n)$. -/
theorem liftA_iterated_pure :
    ∀ {As : SnocList.{u}} {C : Type u} (f : Fun As C) (xs : ArgVec Id As),
      Multifunctor.liftA (As := As) (C := C) f
        (ArgVec.map (fun {A} (x : A) => liftA0 (F := F) x) xs) =
      liftA0 (eval (As := As) (C := C) f xs)
  | .nil, _, _, PUnit.unit => rfl
  | .snoc As' A, C, f, (xs', x) => by
    have h1 := liftA_comp_nil (As := As') (Bs := .nil) (C := A) (D := C) f x
      (ArgVec.map (fun {X} (a : X) => liftA0 (F := F) a) xs') PUnit.unit
    have h2 := liftA_iterated_pure (As := As') (C := C)
      (comp (As := As') (Bs := .nil) (C := A) (D := C) f x) xs'
    exact (h1.trans h2).trans (congrArg liftA0 (eval_comp_zero_right f x xs'))

/-! ### Truncated `n ≤ 2` laws from Section 1 (`main.tex:192–211`) -/

/-- Truncated law 2 (homomorphism for `liftA2`, `main.tex:193`):
$\mathrm{liftA}_2\,f\,(\mathrm{liftA}_0\,x) = \mathrm{liftA}_1\,(f\,x)$. -/
theorem liftA2_liftA0_left {A B C : Type u} (f : A → B → C) (x : A) :
    liftA2 (F := F) f (liftA0 x) = liftA1 (f x) :=
  funext fun v =>
    liftA_comp (As := .nil) (Bs := .nil) (Ws := SnocList.nil.snoc B) f x
      PUnit.unit PUnit.unit (PUnit.unit, v)

/-- Truncated law 3 (exchange for `liftA2`, `main.tex:194`):
$\mathrm{liftA}_2\,f\,u\,(\mathrm{liftA}_0\,y) =
 \mathrm{liftA}_1\,(\lambda x \mapsto f\,x\,y)\,u$. -/
theorem liftA2_liftA0_right {A B C : Type u} (f : A → B → C) (u : F A) (y : B) :
    liftA2 f u (liftA0 y) = liftA1 (fun x => f x y) u :=
  liftA_comp (As := SnocList.nil.snoc A) (Bs := .nil) (Ws := .nil) f y
    (PUnit.unit, u) PUnit.unit PUnit.unit

/-- Truncated law 4 (second functor law in first argument of `liftA2`, `main.tex:196`):
$\mathrm{liftA}_2\,f\,(\mathrm{liftA}_1\,g\,u) = \mathrm{liftA}_2\,(f \circ g)\,u$. -/
theorem liftA2_liftA1_left {A B C D : Type u} (f : B → C → D) (g : A → B) (u : F A) :
    liftA2 f (liftA1 g u) = liftA2 (f ∘ g) u :=
  funext fun v =>
    liftA_comp (As := .nil) (Bs := SnocList.nil.snoc A) (Ws := SnocList.nil.snoc C) f g
      PUnit.unit (PUnit.unit, u) (PUnit.unit, v)

/-- Truncated law 5 (`main.tex:198`):
$\mathrm{liftA}_2\,f\,u\,(\mathrm{liftA}_1\,h\,v) =
 \mathrm{liftA}_2\,(\lambda x \mapsto f\,x \circ h)\,u\,v$. -/
theorem liftA2_liftA1_right {A B C D : Type u} (f : A → C → D) (u : F A) (h : B → C) (v : F B) :
    liftA2 f u (liftA1 h v) = liftA2 (fun x => f x ∘ h) u v :=
  liftA_comp (As := SnocList.nil.snoc A) (Bs := SnocList.nil.snoc B) (Ws := .nil) f h
    (PUnit.unit, u) (PUnit.unit, v) PUnit.unit

/-- Truncated law 6 (`main.tex:199`):
$\mathrm{liftA}_1\,f\,(\mathrm{liftA}_2\,g\,u\,v) =
 \mathrm{liftA}_2\,(\lambda x \mapsto f \circ g\,x)\,u\,v$. -/
theorem liftA1_liftA2 {A B C D : Type u} (f : C → D) (g : A → B → C) (u : F A) (v : F B) :
    liftA1 f (liftA2 g u v) = liftA2 (fun x => f ∘ g x) u v :=
  liftA_comp (As := .nil) (Bs := (SnocList.nil.snoc A).snoc B) (Ws := .nil) f g
    PUnit.unit ((PUnit.unit, u), v) PUnit.unit

/-- Truncated law 7 (`main.tex:200–204`):
$\mathrm{liftA}_2\,f\,(\mathrm{liftA}_2\,g\,u\,v)\,w =
 \mathrm{liftA}_2\,(\lambda x\,(y, z) \mapsto f\,(g\,x\,y)\,z)\,u\,
 (\mathrm{liftA}_2\,(\cdot,\cdot)\,v\,w)$. -/
theorem liftA2_liftA2_left {A B C D E : Type u}
    (f : D → C → E) (g : A → B → D) (u : F A) (v : F B) (w : F C) :
    liftA2 f (liftA2 g u v) w =
    liftA2 (fun x (p : B × C) => f (g x p.1) p.2) u (liftA2 Prod.mk v w) := by
  have hL : liftA2 f (liftA2 g u v) w = liftA3 (fun x y z => f (g x y) z) u v w :=
    liftA_comp (As := .nil) (Bs := (SnocList.nil.snoc A).snoc B) (Ws := SnocList.nil.snoc C)
      f g PUnit.unit ((PUnit.unit, u), v) (PUnit.unit, w)
  have hR : liftA2 (fun x (p : B × C) => f (g x p.1) p.2) u (liftA2 Prod.mk v w) =
      liftA3 (fun x y z => f (g x y) z) u v w :=
    liftA_comp (As := SnocList.nil.snoc A) (Bs := (SnocList.nil.snoc B).snoc C) (Ws := .nil)
      (fun x (p : B × C) => f (g x p.1) p.2) Prod.mk (PUnit.unit, u) ((PUnit.unit, v), w) PUnit.unit
  exact hL.trans hR.symm

/-- Truncated law 8 (`main.tex:205–211`):
$\mathrm{liftA}_2\,f\,u\,(\mathrm{liftA}_2\,g\,v\,w) =
 \mathrm{liftA}_2\,(\lambda (x, y) \mapsto f\,x \circ g\,y)\,
 (\mathrm{liftA}_2\,(\cdot,\cdot)\,u\,v)\,w$. -/
theorem liftA2_liftA2_right {A B C D E : Type u}
    (f : A → D → E) (u : F A) (g : B → C → D) (v : F B) (w : F C) :
    liftA2 f u (liftA2 g v w) =
    liftA2 (fun (p : A × B) => f p.1 ∘ g p.2) (liftA2 Prod.mk u v) w := by
  have hL : liftA2 f u (liftA2 g v w) = liftA3 (fun x y z => f x (g y z)) u v w :=
    liftA_comp (As := SnocList.nil.snoc A) (Bs := (SnocList.nil.snoc B).snoc C) (Ws := .nil)
      f g (PUnit.unit, u) ((PUnit.unit, v), w) PUnit.unit
  have hR : liftA2 (fun (p : A × B) => f p.1 ∘ g p.2) (liftA2 Prod.mk u v) w =
      liftA3 (fun x y z => f x (g y z)) u v w :=
    liftA_comp (As := .nil) (Bs := (SnocList.nil.snoc A).snoc B) (Ws := SnocList.nil.snoc C)
      (fun (p : A × B) => f p.1 ∘ g p.2) Prod.mk PUnit.unit ((PUnit.unit, u), v) (PUnit.unit, w)
  exact hL.trans hR.symm

end LawfulMultifunctor

/-! ### McBride–Paterson (2008) Applicative Presentation (`main.tex:91–153`) -/

/-- McBride and Paterson's (2008) presentation of an applicative functor on `F : Type u → Type v`
via `pure` and idiomatic application `ap` ($\circledast$) satisfying the four laws `identity`,
`composition`, `interchange`, and `homomorphism` (`main.tex:91–138`). -/
structure McBrideApplicative (F : Type u → Type v) where
  /-- Embedding pure values into `F` (`main.tex:95`). -/
  pure : {A : Type u} → A → F A
  /-- Idiomatic application $\_\circledast\_ : F\,(A \to B) \to F A \to F B$ (`main.tex:97`). -/
  ap : {A B : Type u} → F (A → B) → F A → F B
  /-- Identity law: $\mathrm{pure}\,(\lambda x \mapsto x) \circledast u = u$ (`main.tex:105`). -/
  identity : ∀ {A : Type u} (u : F A), ap (pure id) u = u
  /-- Composition law:
  $\mathrm{pure}\,(\cdot \circ \cdot) \circledast u \circledast v \circledast w =
   u \circledast (v \circledast w)$ (`main.tex:108–109, 135–136`). -/
  composition : ∀ {A B C : Type u} (u : F (B → C)) (v : F (A → B)) (w : F A),
    ap (ap (ap (pure Function.comp) u) v) w = ap u (ap v w)
  /-- Interchange law:
  $\mathrm{pure}\,(\lambda f \mapsto f\,x) \circledast u = u \circledast \mathrm{pure}\,x$
  (`main.tex:112–113`). -/
  interchange : ∀ {A B : Type u} (u : F (A → B)) (x : A),
    ap (pure (fun f : A → B => f x)) u = ap u (pure x)
  /-- Homomorphism law:
  $\mathrm{pure}\,(f\,x) = \mathrm{pure}\,f \circledast \mathrm{pure}\,x$ (`main.tex:118–119`). -/
  homomorphism : ∀ {A B : Type u} (f : A → B) (x : A),
    pure (f x) = ap (pure f) (pure x)

/-- Extensionality for `McBrideApplicative`. -/
@[ext] theorem McBrideApplicative.ext {F : Type u → Type v} {A₁ A₂ : McBrideApplicative F}
    (hpure : ∀ {A : Type u} (x : A), A₁.pure x = A₂.pure x)
    (hap : ∀ {A B : Type u} (f : F (A → B)) (x : F A), A₁.ap f x = A₂.ap f x) :
    A₁ = A₂ := by
  cases A₁
  cases A₂
  simp only [mk.injEq]
  constructor
  · funext A x
    exact hpure x
  · funext A B f x
    exact hap f x

namespace McBrideApplicative

variable {F : Type u → Type v}

/-- Functorial action $\mathrm{fmap}\,f\,u = \mathrm{pure}\,f \circledast u$ (`main.tex:140`). -/
@[expose] def fmap (A : McBrideApplicative F) {X Y : Type u} (f : X → Y) (u : F X) : F Y :=
  A.ap (A.pure f) u

/-- First functor law derived from `identity` (`main.tex:141`). -/
theorem fmap_id (A : McBrideApplicative F) {X : Type u} (u : F X) :
    A.fmap id u = u :=
  A.identity u

/-- Second functor law derived via `composition` and `homomorphism` (`main.tex:141–153`). -/
theorem fmap_comp (A : McBrideApplicative F) {X Y Z : Type u}
    (f : Y → Z) (g : X → Y) (u : F X) :
    A.fmap f (A.fmap g u) = A.fmap (f ∘ g) u := by
  calc A.fmap f (A.fmap g u)
      = A.ap (A.pure f) (A.ap (A.pure g) u) := rfl
    _ = A.ap (A.ap (A.ap (A.pure Function.comp) (A.pure f)) (A.pure g)) u :=
        (A.composition (A.pure f) (A.pure g) u).symm
    _ = A.ap (A.ap (A.pure (f ∘ ·)) (A.pure g)) u := by
        rw [← A.homomorphism Function.comp f]
    _ = A.ap (A.pure (f ∘ g)) u := by
        rw [← A.homomorphism (f ∘ ·) g]
    _ = A.fmap (f ∘ g) u := rfl

/-- Construct Lean's core `Applicative F` instance from a `McBrideApplicative F`. -/
@[expose, instance_reducible] def toApplicative (A : McBrideApplicative F) : Applicative F where
  pure := A.pure
  seq f x := A.ap f (x ())

/-- A `McBrideApplicative F` satisfies Lean's `LawfulApplicative F` laws. -/
theorem toLawfulApplicative (A : McBrideApplicative F) :
    @LawfulApplicative F A.toApplicative := by
  let : Applicative F := A.toApplicative
  have hFunctor : LawfulFunctor F :=
    { map_const := fun {_ _} => rfl
      id_map := fun x => A.fmap_id x
      comp_map := fun g h x => (A.fmap_comp h g x).symm }
  exact
    { toLawfulFunctor := hFunctor
      seqLeft_eq := fun _ _ => rfl
      seqRight_eq := fun _ _ => rfl
      pure_seq := fun _ _ => rfl
      map_pure := fun g x => (A.homomorphism g x).symm
      seq_pure := fun g x => (A.interchange g x).symm
      seq_assoc := fun x g h => by
        change A.ap h (A.ap g x) = A.ap (A.ap (A.ap (A.pure Function.comp) h) g) x
        exact (A.composition h g x).symm }

/-- Extract a `McBrideApplicative F` from Lean's canonical
`[Applicative F] [LawfulApplicative F]`. -/
@[expose] def ofLawfulApplicative [Applicative F] [LawfulApplicative F] :
    McBrideApplicative F where
  pure := Pure.pure
  ap f x := Seq.seq f (fun _ => x)
  identity u := pure_id_seq u
  composition u v w := by
    change (Pure.pure Function.comp <*> u <*> v <*> w) = (u <*> (v <*> w))
    rw [pure_seq, seq_assoc]
  interchange u x := by
    change (Pure.pure (fun f => f x) <*> u) = (u <*> Pure.pure x)
    rw [pure_seq, seq_pure]
  homomorphism f x := by
    change Pure.pure (f x) = (Pure.pure f <*> Pure.pure x)
    rw [pure_seq, map_pure]

end McBrideApplicative

/-- Canonical bijection between McBride–Paterson applicative functors and Lean's lawful
`Applicative` instances on `F`. -/
def mcBrideApplicativeEquivLawfulApplicative (F : Type u → Type v) :
    McBrideApplicative F ≃ { inst : Applicative F // @LawfulApplicative F inst } where
  toFun A := ⟨A.toApplicative, A.toLawfulApplicative⟩
  invFun p := @McBrideApplicative.ofLawfulApplicative F p.1 p.2
  left_inv A := by
    ext X x
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨inst, hlaw⟩
    apply Subtype.ext
    exact @Applicative.ext F _ inst
      (McBrideApplicative.toLawfulApplicative
        (@McBrideApplicative.ofLawfulApplicative F inst hlaw))
      hlaw (fun _ => rfl) (fun _ _ => rfl)

/-! ### Truncated `n ≤ 2` Presentation (`main.tex:187–213`) -/

/-- The truncated `n ≤ 2` multifunctor presentation from Section 1 (`main.tex:187–213`),
consisting of `liftA0`, `liftA1`, `liftA2`, the two functor laws, and the eight displayed
composition laws (`main.tex:192–211`). -/
structure TruncatedMultifunctor (F : Type u → Type v) where
  /-- Nullary lifting $\mathrm{liftA}_0$. -/
  liftA0 : {A : Type u} → A → F A
  /-- Unary lifting $\mathrm{liftA}_1$. -/
  liftA1 : {A B : Type u} → (A → B) → F A → F B
  /-- Binary lifting $\mathrm{liftA}_2$. -/
  liftA2 : {A B C : Type u} → (A → B → C) → F A → F B → F C
  /-- First functor law for $\mathrm{liftA}_1$. -/
  liftA1_id : ∀ {A : Type u} (u : F A), liftA1 id u = u
  /-- Second functor law for $\mathrm{liftA}_1$. -/
  liftA1_comp : ∀ {A B C : Type u} (f : B → C) (g : A → B) (u : F A),
    liftA1 f (liftA1 g u) = liftA1 (f ∘ g) u
  /-- Law 1 (`main.tex:192`):
  $\mathrm{liftA}_1\,f\,(\mathrm{liftA}_0\,x) = \mathrm{liftA}_0\,(f\,x)$. -/
  law1_hom : ∀ {A B : Type u} (f : A → B) (x : A),
    liftA1 f (liftA0 x) = liftA0 (f x)
  /-- Law 2 (`main.tex:193`):
  $\mathrm{liftA}_2\,f\,(\mathrm{liftA}_0\,x) = \mathrm{liftA}_1\,(f\,x)$. -/
  law2_hom : ∀ {A B C : Type u} (f : A → B → C) (x : A),
    liftA2 f (liftA0 x) = liftA1 (f x)
  /-- Law 3 (`main.tex:194`):
  $\mathrm{liftA}_2\,f\,u\,(\mathrm{liftA}_0\,y) =
   \mathrm{liftA}_1\,(\lambda x \mapsto f\,x\,y)\,u$. -/
  law3_exchange : ∀ {A B C : Type u} (f : A → B → C) (u : F A) (y : B),
    liftA2 f u (liftA0 y) = liftA1 (fun x => f x y) u
  /-- Law 4 (`main.tex:196`):
  $\mathrm{liftA}_2\,f\,(\mathrm{liftA}_1\,g\,u) = \mathrm{liftA}_2\,(f \circ g)\,u$. -/
  law4_comp_left : ∀ {A B C D : Type u} (f : B → C → D) (g : A → B) (u : F A),
    liftA2 f (liftA1 g u) = liftA2 (f ∘ g) u
  /-- Law 5 (`main.tex:198`):
  $\mathrm{liftA}_2\,f\,u\,(\mathrm{liftA}_1\,h\,v) =
   \mathrm{liftA}_2\,(\lambda x \mapsto f\,x \circ h)\,u\,v$. -/
  law5_comp_right : ∀ {A B C D : Type u} (f : A → C → D) (u : F A) (h : B → C) (v : F B),
    liftA2 f u (liftA1 h v) = liftA2 (fun x => f x ∘ h) u v
  /-- Law 6 (`main.tex:199`):
  $\mathrm{liftA}_1\,f\,(\mathrm{liftA}_2\,g\,u\,v) =
   \mathrm{liftA}_2\,(\lambda x \mapsto f \circ g\,x)\,u\,v$. -/
  law6_map_liftA2 : ∀ {A B C D : Type u} (f : C → D) (g : A → B → C) (u : F A) (v : F B),
    liftA1 f (liftA2 g u v) = liftA2 (fun x => f ∘ g x) u v
  /-- Law 7 (`main.tex:200–204`). -/
  law7_assoc_left : ∀ {A B C D E : Type u}
    (f : D → C → E) (g : A → B → D) (u : F A) (v : F B) (w : F C),
    liftA2 f (liftA2 g u v) w =
    liftA2 (fun x (p : B × C) => f (g x p.1) p.2) u (liftA2 Prod.mk v w)
  /-- Law 8 (`main.tex:205–211`). -/
  law8_assoc_right : ∀ {A B C D E : Type u}
    (f : A → D → E) (u : F A) (g : B → C → D) (v : F B) (w : F C),
    liftA2 f u (liftA2 g v w) =
    liftA2 (fun (p : A × B) => f p.1 ∘ g p.2) (liftA2 Prod.mk u v) w

/-- Extensionality for `TruncatedMultifunctor`. -/
@[ext] theorem TruncatedMultifunctor.ext {F : Type u → Type v} {T₁ T₂ : TruncatedMultifunctor F}
    (h0 : ∀ {A : Type u} (x : A), T₁.liftA0 x = T₂.liftA0 x)
    (h1 : ∀ {A B : Type u} (f : A → B) (u : F A), T₁.liftA1 f u = T₂.liftA1 f u)
    (h2 : ∀ {A B C : Type u} (f : A → B → C) (u : F A) (v : F B),
      T₁.liftA2 f u v = T₂.liftA2 f u v) :
    T₁ = T₂ := by
  cases T₁
  cases T₂
  simp only [mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext A x; exact h0 x
  · funext A B f u; exact h1 f u
  · funext A B C f u v; exact h2 f u v

namespace TruncatedMultifunctor

variable {F : Type u → Type v}

/-- Truncate a `LawfulMultifunctor F` to arities `n ≤ 2` (`main.tex:187–213`). -/
@[expose] def ofLawfulMultifunctor [Multifunctor F] [LawfulMultifunctor F] :
    TruncatedMultifunctor F where
  liftA0 := Papers.arxiv_2401_14286.liftA0
  liftA1 := Papers.arxiv_2401_14286.liftA1
  liftA2 := Papers.arxiv_2401_14286.liftA2
  liftA1_id := LawfulMultifunctor.liftA_id
  liftA1_comp := LawfulMultifunctor.liftA1_comp
  law1_hom := LawfulMultifunctor.liftA1_liftA0
  law2_hom := LawfulMultifunctor.liftA2_liftA0_left
  law3_exchange := LawfulMultifunctor.liftA2_liftA0_right
  law4_comp_left := LawfulMultifunctor.liftA2_liftA1_left
  law5_comp_right := LawfulMultifunctor.liftA2_liftA1_right
  law6_map_liftA2 := LawfulMultifunctor.liftA1_liftA2
  law7_assoc_left := LawfulMultifunctor.liftA2_liftA2_left
  law8_assoc_right := LawfulMultifunctor.liftA2_liftA2_right

/-- Recover a `McBrideApplicative F` from a `TruncatedMultifunctor F`, proving that the
truncated `n ≤ 2` laws of Section 1 are sufficient as well as necessary. -/
@[expose] def toMcBrideApplicative (T : TruncatedMultifunctor F) : McBrideApplicative F where
  pure := T.liftA0
  ap f u := T.liftA2 id f u
  identity {A} u := by
    have h := congrFun (T.law2_hom (A := A → A) id id) u
    exact h.trans (T.liftA1_id u)
  composition {A B C} u v w := by
    let c : (B → C) → (A → B) → (A → C) := Function.comp
    have h1 : T.liftA2 id (T.liftA0 c) u = T.liftA1 c u :=
      congrFun (T.law2_hom id c) u
    have h2 : T.liftA2 id (T.liftA1 c u) v = T.liftA2 c u v :=
      congrFun (T.law4_comp_left id c u) v
    have hL : T.liftA2 id (T.liftA2 id (T.liftA2 id (T.liftA0 c) u) v) w =
        T.liftA2 (fun f (p : (A → B) × A) => f (p.1 p.2)) u (T.liftA2 Prod.mk v w) := by
      rw [h1, h2]
      exact T.law7_assoc_left id c u v w
    have hPair : T.liftA1 (fun p : (A → B) × A => p.1 p.2) (T.liftA2 Prod.mk v w) =
        T.liftA2 id v w :=
      T.law6_map_liftA2 (fun p : (A → B) × A => p.1 p.2) Prod.mk v w
    have hR : T.liftA2 id u (T.liftA2 id v w) =
        T.liftA2 (fun f (p : (A → B) × A) => f (p.1 p.2)) u (T.liftA2 Prod.mk v w) := by
      rw [← hPair]
      exact T.law5_comp_right id u (fun p : (A → B) × A => p.1 p.2) (T.liftA2 Prod.mk v w)
    exact hL.trans hR.symm
  interchange {A B} u x := by
    have h1 : T.liftA2 id (T.liftA0 (fun f : A → B => f x)) u =
        T.liftA1 (fun f : A → B => f x) u :=
      congrFun (T.law2_hom id (fun f : A → B => f x)) u
    have h2 : T.liftA2 id u (T.liftA0 x) = T.liftA1 (fun f : A → B => f x) u :=
      T.law3_exchange id u x
    exact h1.trans h2.symm
  homomorphism {A B} f x := by
    have h1 : T.liftA2 id (T.liftA0 f) (T.liftA0 x) = T.liftA1 f (T.liftA0 x) :=
      congrFun (T.law2_hom id f) (T.liftA0 x)
    exact (T.law1_hom f x).symm.trans h1.symm

end TruncatedMultifunctor

end Papers.arxiv_2401_14286
