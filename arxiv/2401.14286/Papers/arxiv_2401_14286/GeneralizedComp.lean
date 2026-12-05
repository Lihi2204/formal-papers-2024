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

public import Mathlib.Logic.Equiv.Defs

/-!
# Generalized Function Composition for Curried Multi-Argument Functions

This module formalizes the preliminaries of Section 2 of Andreas Abel,
*Equivalence of Applicative Functors and Multifunctors* (`arXiv:2401.14286`,
`main.tex`, lines 217–230).

We represent finite sequences of argument types $A_1, \dots, A_n$ as snoc-lists
(`SnocList`), which makes right-associative curried function types
$A_1 \to \dots \to A_n \to C$ (`Fun`), left-associative argument application
$\liftA_{n+1}\,f\,\vec u\,v = \liftA_n\,f\,\vec u \circledast v$, and generalized
composition $f \circ^m_n g$ reduce cleanly without type casts.

## Main definitions

- `SnocList`: snoc-list of types in `Type u` representing arity telescopes $A_1, \dots, A_n$.
- `Fun`: curried $n$-ary function type $A_1 \to \dots \to A_n \to C$.
- `FunF`: curried $n$-ary lifted function type $F A_1 \to \dots \to F A_n \to B$.
- `ArgVec`: heterogeneous argument vector $(u_1, \dots, u_n)$ with $u_i : F A_i$.
- `curryFun`, `uncurryFun`: currying between `Fun (As.append Ws) D` and `Fun As (Fun Ws D)`.
- `eval`: curried application $h\,x_1\,\dots\,x_n$ of `Fun As C` to `ArgVec Id As`.
- `funMap`: codomain post-composition $h \circ^n_0 f$ on curried $n$-ary functions.
- `comp`: generalized composition $f \circ^k_n g$ (`main.tex:218–224`).

## Main results

- `eval_comp`: semantic defining equation $(f \circ^k_n g)\,\vec a\,\vec b = f\,\vec a\,(g\,\vec b)$
  (`main.tex:222`).
- `comp_unary_eq`, `eval_comp_zero_right`, `comp_zero_zero`: special cases noted at
  `main.tex:229–230` (unary composition, partial application, plain application).
-/

public section

namespace Papers.arxiv_2401_14286

universe u v w

/-- Snoc-list of argument types $A_1, \dots, A_n$ in `Type u`.
Using snoc-lists preserves left-to-right curried arrow order `A₁ → ⋯ → Aₙ → C`
while allowing recursion on the rightmost argument. -/
inductive SnocList : Type (u + 1)
  /-- Empty type list (arity `0`). -/
  | nil : SnocList
  /-- Append a single argument type on the right (arity `n + 1`). -/
  | snoc : SnocList → Type u → SnocList

namespace SnocList

/-- Number of argument types (arity $n$) in a `SnocList`. -/
@[expose] def length : SnocList.{u} → Nat
  | .nil => 0
  | .snoc As _ => As.length + 1

/-- Concatenation of two argument-type telescopes $A_{1..n}$ and $B_{1..k}$. -/
@[expose] def append : SnocList.{u} → SnocList.{u} → SnocList.{u}
  | As, .nil => As
  | As, .snoc Bs B => .snoc (As.append Bs) B

/-- Left identity law for `SnocList.append`. -/
@[simp] theorem nil_append : ∀ Bs : SnocList.{u}, SnocList.nil.append Bs = Bs
  | .nil => rfl
  | .snoc Bs B => congrArg (fun Cs => SnocList.snoc Cs B) (nil_append Bs)

/-- Associativity of `SnocList.append`. -/
theorem append_assoc (As Bs : SnocList.{u}) :
    ∀ Cs : SnocList.{u}, (As.append Bs).append Cs = As.append (Bs.append Cs)
  | .nil => rfl
  | .snoc Cs C => congrArg (fun Ds => SnocList.snoc Ds C) (append_assoc As Bs Cs)

/-- Length of a concatenated `SnocList`. -/
@[simp] theorem length_append (As : SnocList.{u}) :
    ∀ Bs : SnocList.{u}, (As.append Bs).length = As.length + Bs.length
  | .nil => rfl
  | .snoc Bs _ => by simp only [append, length, length_append As Bs, Nat.add_assoc]

end SnocList

/-- Curried $n$-ary function type $A_1 \to \dots \to A_n \to C$. -/
@[expose] def Fun : SnocList.{u} → Type u → Type u
  | .nil, C => C
  | .snoc As A, C => Fun As (A → C)

/-- Curried lifted $n$-ary function type $F A_1 \to \dots \to F A_n \to B$. -/
@[expose] def FunF (F : Type u → Type v) : SnocList.{u} → Type v → Type v
  | .nil, B => B
  | .snoc As A, B => FunF F As (F A → B)

/-- Heterogeneous argument vector of length $n$ with $i$-th component in `F Aᵢ`.
Because `ArgVec` is defined recursively via `PUnit` and `Prod`, it stays in universe `v`. -/
@[expose] def ArgVec (F : Type u → Type v) : SnocList.{u} → Type v
  | .nil => PUnit
  | .snoc As A => ArgVec F As × F A

namespace ArgVec

/-- Concatenate two heterogeneous argument vectors. -/
@[expose] def append {F : Type u → Type v} :
    {As Bs : SnocList.{u}} → ArgVec F As → ArgVec F Bs → ArgVec F (As.append Bs)
  | _, .nil, u, _ => u
  | As, .snoc Bs _, u, (v, x) => (append (As := As) (Bs := Bs) u v, x)

/-- Map a polymorphic natural family `∀ {A}, F A → G A` across every slot of an `ArgVec`. -/
@[expose] def map {F : Type u → Type v} {G : Type u → Type w} (η : ∀ {A : Type u}, F A → G A) :
    {As : SnocList.{u}} → ArgVec F As → ArgVec G As
  | .nil, _ => PUnit.unit
  | .snoc As _, (u, x) => (map η (As := As) u, η x)

private theorem pair_heq {α α' β : Type v} (hα : α = α') {a : α} {a' : α'} (ha : HEq a a')
    (b : β) : HEq (a, b) (a', b) := by
  subst hα
  cases ha
  rfl

/-- Left unit law for `ArgVec.append` expressed heterogeneously over `SnocList.nil_append`. -/
theorem nil_append_heq {F : Type u → Type v} :
    ∀ {Bs : SnocList.{u}} (v : ArgVec F Bs),
      HEq (append (As := .nil) (Bs := Bs) PUnit.unit v) v
  | .nil, PUnit.unit => HEq.rfl
  | .snoc Bs' _, (v', x) =>
    pair_heq (congrArg (ArgVec F) (SnocList.nil_append Bs')) (nil_append_heq v') x

/-- Mapping a natural family distributes over `ArgVec.append`. -/
theorem map_append {F : Type u → Type v} {G : Type u → Type w} (η : ∀ {A : Type u}, F A → G A)
    {As : SnocList.{u}} (u : ArgVec F As) :
    ∀ {Bs : SnocList.{u}} (v : ArgVec F Bs),
      map η (As := As.append Bs) (u.append v) = (map η (As := As) u).append (map η (As := Bs) v)
  | .nil, PUnit.unit => rfl
  | .snoc Bs' _, (v', x) => congrArg (fun p => (p, η x)) (map_append η u (Bs := Bs') v')

end ArgVec

/-- Re-associate a curried function type `Fun (As.append Ws) D` into `Fun As (Fun Ws D)`. -/
@[expose] def curryFun :
    {As Ws : SnocList.{u}} → {D : Type u} → Fun (As.append Ws) D → Fun As (Fun Ws D)
  | _, .nil, _, f => f
  | As, .snoc Ws W, D, f => curryFun (As := As) (Ws := Ws) (D := W → D) f

/-- Inverse of `curryFun`: flatten `Fun As (Fun Ws D)` into `Fun (As.append Ws) D`. -/
@[expose] def uncurryFun :
    {As Ws : SnocList.{u}} → {D : Type u} → Fun As (Fun Ws D) → Fun (As.append Ws) D
  | _, .nil, _, f => f
  | As, .snoc Ws W, D, f => uncurryFun (As := As) (Ws := Ws) (D := W → D) f

/-- `curryFun` is a left inverse of `uncurryFun`. -/
@[simp] theorem curryFun_uncurryFun {As : SnocList.{u}} :
    ∀ {Ws : SnocList.{u}} {D : Type u} (f : Fun As (Fun Ws D)),
      curryFun (As := As) (Ws := Ws) (D := D) (uncurryFun (As := As) (Ws := Ws) (D := D) f) = f
  | .nil, _, _ => rfl
  | .snoc Ws W, D, f => curryFun_uncurryFun (As := As) (Ws := Ws) (D := W → D) f

/-- `uncurryFun` is a left inverse of `curryFun`. -/
@[simp] theorem uncurryFun_curryFun {As : SnocList.{u}} :
    ∀ {Ws : SnocList.{u}} {D : Type u} (f : Fun (As.append Ws) D),
      uncurryFun (As := As) (Ws := Ws) (D := D) (curryFun (As := As) (Ws := Ws) (D := D) f) = f
  | .nil, _, _ => rfl
  | .snoc Ws W, D, f => uncurryFun_curryFun (As := As) (Ws := Ws) (D := W → D) f

/-- Equivalence between `Fun (As.append Ws) D` and `Fun As (Fun Ws D)`. -/
def funAppendEquiv (As Ws : SnocList.{u}) (D : Type u) :
    Fun (As.append Ws) D ≃ Fun As (Fun Ws D) where
  toFun := curryFun (As := As) (Ws := Ws) (D := D)
  invFun := uncurryFun (As := As) (Ws := Ws) (D := D)
  left_inv := uncurryFun_curryFun (As := As) (Ws := Ws) (D := D)
  right_inv := curryFun_uncurryFun (As := As) (Ws := Ws) (D := D)

/-- Convert a function on heterogeneous argument vectors to a curried lifted function `FunF`. -/
@[expose] def curryArgVec {F : Type u → Type v} :
    {As : SnocList.{u}} → {B : Type v} → (ArgVec F As → B) → FunF F As B
  | .nil, _, g => g PUnit.unit
  | .snoc As A, B, g => curryArgVec (As := As) (B := F A → B) fun u x => g (u, x)

/-- Convert a curried lifted function `FunF` to a function on heterogeneous argument vectors. -/
@[expose] def uncurryArgVec {F : Type u → Type v} :
    {As : SnocList.{u}} → {B : Type v} → FunF F As B → ArgVec F As → B
  | .nil, _, b, _ => b
  | .snoc As A, B, g, (u, x) => uncurryArgVec (As := As) (B := F A → B) g u x

/-- `uncurryArgVec` is a left inverse of `curryArgVec`. -/
@[simp] theorem uncurryArgVec_curryArgVec {F : Type u → Type v} :
    ∀ {As : SnocList.{u}} {B : Type v} (g : ArgVec F As → B) (u : ArgVec F As),
      uncurryArgVec (As := As) (B := B) (curryArgVec (As := As) (B := B) g) u = g u
  | .nil, _, _, PUnit.unit => rfl
  | .snoc As A, B, g, (u, x) =>
    congrFun
      (uncurryArgVec_curryArgVec (As := As) (B := F A → B) (fun u' x' => g (u', x')) u) x

/-- `curryArgVec` is a left inverse of `uncurryArgVec`. -/
@[simp] theorem curryArgVec_uncurryArgVec {F : Type u → Type v} :
    ∀ {As : SnocList.{u}} {B : Type v} (g : FunF F As B),
      curryArgVec (As := As) (B := B) (uncurryArgVec (As := As) (B := B) g) = g
  | .nil, _, _ => rfl
  | .snoc As A, B, g => curryArgVec_uncurryArgVec (As := As) (B := F A → B) g

/-- Currying equivalence between `FunF F As B` and `ArgVec F As → B`. -/
def funFEquivArgVecFun (F : Type u → Type v) (As : SnocList.{u}) (B : Type v) :
    FunF F As B ≃ (ArgVec F As → B) where
  toFun := uncurryArgVec (As := As) (B := B)
  invFun := curryArgVec (As := As) (B := B)
  left_inv := curryArgVec_uncurryArgVec (As := As) (B := B)
  right_inv g := funext (uncurryArgVec_curryArgVec (As := As) (B := B) g)

/-- Curried application $h\,x_1\,\dots\,x_n$ of a function `h : Fun As C` to
arguments `xs : ArgVec Id As` (`main.tex:225`). -/
@[expose] def eval : {As : SnocList.{u}} → {C : Type u} → Fun As C → ArgVec Id As → C
  | .nil, _, c, _ => c
  | .snoc As A, C, f, (as, a) => eval (As := As) (C := A → C) f as a

/-- Inverse of `eval`: curry a function `ArgVec Id As → C` into `Fun As C`. -/
@[expose] def curryEval : {As : SnocList.{u}} → {C : Type u} → (ArgVec Id As → C) → Fun As C
  | .nil, _, g => g PUnit.unit
  | .snoc As A, C, g => curryEval (As := As) (C := A → C) fun as a => g (as, a)

/-- `eval` is a left inverse of `curryEval`. -/
@[simp] theorem eval_curryEval :
    ∀ {As : SnocList.{u}} {C : Type u} (g : ArgVec Id As → C) (as : ArgVec Id As),
      eval (As := As) (C := C) (curryEval (As := As) (C := C) g) as = g as
  | .nil, _, _, PUnit.unit => rfl
  | .snoc As A, C, g, (as, a) =>
    congrFun (eval_curryEval (As := As) (C := A → C) (fun as' a' => g (as', a')) as) a

/-- `curryEval` is a left inverse of `eval`. -/
@[simp] theorem curryEval_eval :
    ∀ {As : SnocList.{u}} {C : Type u} (f : Fun As C),
      curryEval (As := As) (C := C) (eval (As := As) (C := C) f) = f
  | .nil, _, _ => rfl
  | .snoc As A, C, f => curryEval_eval (As := As) (C := A → C) f

/-- Currying equivalence between `Fun As C` and `ArgVec Id As → C`. -/
def funEquivArgVecFun (As : SnocList.{u}) (C : Type u) :
    Fun As C ≃ (ArgVec Id As → C) where
  toFun := eval (As := As) (C := C)
  invFun := curryEval (As := As) (C := C)
  left_inv := curryEval_eval (As := As) (C := C)
  right_inv g := funext (eval_curryEval (As := As) (C := C) g)

/-- Extensionality for curried $n$-ary functions via `eval`. -/
theorem fun_ext_eval {As : SnocList.{u}} {C : Type u} {f g : Fun As C}
    (h : ∀ as : ArgVec Id As, eval (As := As) (C := C) f as = eval (As := As) (C := C) g as) :
    f = g :=
  (funEquivArgVecFun As C).injective (funext h)

/-- Evaluating `uncurryFun f` at `a.append w` evaluates `f` at `a` and then at `w`. -/
theorem eval_uncurryFun {As : SnocList.{u}} :
    ∀ {Ws : SnocList.{u}} {D : Type u} (f : Fun As (Fun Ws D))
      (a : ArgVec Id As) (w : ArgVec Id Ws),
      eval (As := As.append Ws) (C := D) (uncurryFun (As := As) (Ws := Ws) (D := D) f)
        (a.append w) =
      eval (As := Ws) (C := D) (eval (As := As) (C := Fun Ws D) f a) w
  | .nil, _, _, _, PUnit.unit => rfl
  | .snoc Ws W, D, f, a, (w', x) =>
    congrFun (eval_uncurryFun (As := As) (Ws := Ws) (D := W → D) f a w') x

/-- Codomain post-composition on curried $n$-ary functions:
`(funMap h f) a₁ ⋯ aₙ = h (f a₁ ⋯ aₙ)`. This coincides with $h \circ^n_0 f$. -/
@[expose] def funMap : {As : SnocList.{u}} → {C D : Type u} → (C → D) → Fun As C → Fun As D
  | .nil, _, _, h, c => h c
  | .snoc As A, C, D, h, f => funMap (As := As) (C := A → C) (D := A → D) (h ∘ ·) f

/-- Evaluation of `funMap h f` equals `h` applied to the evaluation of `f`. -/
@[simp] theorem eval_funMap :
    ∀ {As : SnocList.{u}} {C D : Type u} (h : C → D) (f : Fun As C) (as : ArgVec Id As),
      eval (As := As) (C := D) (funMap (As := As) (C := C) (D := D) h f) as =
      h (eval (As := As) (C := C) f as)
  | .nil, _, _, _, _, PUnit.unit => rfl
  | .snoc As A, C, D, h, f, (as, a) =>
    congrFun (eval_funMap (As := As) (C := A → C) (D := A → D) (h ∘ ·) f as) a

/-- Identity law for `funMap`. -/
@[simp] theorem funMap_id :
    ∀ {As : SnocList.{u}} {C : Type u} (f : Fun As C),
      funMap (As := As) (C := C) (D := C) id f = f
  | .nil, _, _ => rfl
  | .snoc As A, C, f => funMap_id (As := As) (C := A → C) f

/-- Composition law for `funMap`. -/
theorem funMap_comp :
    ∀ {As : SnocList.{u}} {B C D : Type u} (h : C → D) (k : B → C) (f : Fun As B),
      funMap (As := As) (C := C) (D := D) h (funMap (As := As) (C := B) (D := C) k f) =
      funMap (As := As) (C := B) (D := D) (h ∘ k) f
  | .nil, _, _, _, _, _, _ => rfl
  | .snoc As A, B, C, D, h, k, f =>
    funMap_comp (As := As) (B := A → B) (C := A → C) (D := A → D) (h ∘ ·) (k ∘ ·) f

/-- Generalized composition $f \circ^k_n g$ of `f : A₁ → ⋯ → Aₙ → C → D` and
`g : B₁ → ⋯ → Bₖ → C`, returning `A₁ → ⋯ → Aₙ → B₁ → ⋯ → Bₖ → D` (`main.tex:218–224`). -/
@[expose] def comp :
    {As Bs : SnocList.{u}} → {C D : Type u} →
    Fun (As.snoc C) D → Fun Bs C → Fun (As.append Bs) D
  | As, .nil, C, D, f, x => funMap (As := As) (C := C → D) (D := D) (fun k => k x) f
  | As, .snoc Bs B, C, D, f, g =>
    comp (As := As) (Bs := Bs) (C := B → C) (D := B → D)
      (funMap (As := As) (C := C → D) (D := (B → C) → B → D) (· ∘ ·) f) g

/-- Defining equation of generalized composition (`main.tex:222`):
$(f \circ^k_n g)\,\vec a\,\vec b = f\,\vec a\,(g\,\vec b)$. -/
@[simp] theorem eval_comp {As : SnocList.{u}} :
    ∀ {Bs : SnocList.{u}} {C D : Type u} (f : Fun (As.snoc C) D) (g : Fun Bs C)
      (a : ArgVec Id As) (b : ArgVec Id Bs),
      eval (As := As.append Bs) (C := D) (comp (As := As) (Bs := Bs) (C := C) (D := D) f g)
        (a.append b) =
      eval (As := As) (C := C → D) f a (eval (As := Bs) (C := C) g b)
  | .nil, C, D, f, x, a, PUnit.unit =>
    eval_funMap (As := As) (C := C → D) (D := D) (fun k => k x) f a
  | .snoc Bs B, C, D, f, g, a, (b', y) =>
    (congrFun
      (eval_comp (As := As) (Bs := Bs) (C := B → C) (D := B → D)
        (funMap (As := As) (C := C → D) (D := (B → C) → B → D) (· ∘ ·) f) g a b') y).trans
      (congrFun
        (congrFun
          (eval_funMap (As := As) (C := C → D) (D := (B → C) → B → D) (· ∘ ·) f a)
          (eval (As := Bs) (C := B → C) g b')) y)

/-- Special case $n = 0, k = 1$ (`main.tex:229`):
$f \circ^1_0 g$ is ordinary unary function composition $f \circ g$. -/
theorem comp_unary_eq {B C D : Type u} (f : C → D) (g : B → C) :
    comp (As := .nil) (Bs := SnocList.nil.snoc B) (C := C) (D := D) f g = f ∘ g :=
  rfl

/-- Special case $k = 0$ (`main.tex:230`):
$f \circ^0_n y$ is partial application of $f$ to its $(n+1)$-st argument $y$. -/
theorem eval_comp_zero_right {As : SnocList.{u}} {C D : Type u}
    (f : Fun (As.snoc C) D) (y : C) (a : ArgVec Id As) :
    eval (As := As) (C := D) (comp (As := As) (Bs := .nil) (C := C) (D := D) f y) a =
    eval (As := As) (C := C → D) f a y :=
  eval_comp (As := As) (Bs := .nil) (C := C) (D := D) f y a PUnit.unit

/-- Special case $n = 0, k = 0$ (`main.tex:230`):
$f \circ^0_0 y$ is plain function application $f\,y$. -/
theorem comp_zero_zero {C D : Type u} (f : C → D) (y : C) :
    comp (As := .nil) (Bs := .nil) (C := C) (D := D) f y = f y :=
  rfl

/-- For `As = .nil`, generalized composition `comp f g` coincides heterogeneously with `funMap f g`
over `SnocList.nil_append`. -/
theorem comp_nil_left_heq :
    ∀ {Bs : SnocList.{u}} {C D : Type u} (f : C → D) (g : Fun Bs C),
      HEq (comp (As := .nil) (Bs := Bs) (C := C) (D := D) f g)
        (funMap (As := Bs) (C := C) (D := D) f g)
  | .nil, _, _, _, _ => HEq.rfl
  | .snoc Bs B, C, D, f, g =>
    comp_nil_left_heq (Bs := Bs) (C := B → C) (D := B → D) (f ∘ ·) g

end Papers.arxiv_2401_14286
