module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Korablev (Ph. G. Korablev),
   "Pentagon relation and Biedenharn-Elliott identity", arXiv:2402.16682 (v1),
   https://arxiv.org/abs/2402.16682v1. Original paper copyright (c) 2024 Philipp Korablev,
   licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# Algebraic and Component Forms of the Pentagon Relation

Over any commutative ring `K`, colour type `I`, and family of `K`-modules `V a b c` indexed by
ordered triples of colours `a, b, c : I`, we formalize the algebraic diagonal-flip formulation of
the pentagon relation and its equivalence with the component (`6j`-symbol / Biedenharn--Elliott)
identity.

For a coloured oriented square with boundary colours `a, b, c, d : I`, summing over all colours of
the inner diagonal yields the two direct-sum triangulation modules
`SquareLeft K V a b c d = ⨁ x : I, V x c d ⊗[K] V a b x` and
`SquareRight K V a b c d = ⨁ y : I, V a y d ⊗[K] V b c y`. A family `F : FlipFamily K V` of
`K`-linear diagonal flips determines `6j`-symbol components
`sixJComponent F a b c d x y : V x c d ⊗[K] V a b x →ₗ[K] V a y d ⊗[K] V b c y` between individual
summands, and when `I` is finite `F` is uniquely reconstructed from its components via
`flipFamilyOfComponents`.

For a coloured pentagon with boundary colours `a, b, c, d, e : I`, the five triangulations induce
direct-sum triple-tensor modules `PentagonMod1` through `PentagonMod5` (together with the
factor-permuted intermediate module `PentagonMod5Swap`). Distributing `F` across direct sums via
`TensorProduct.directSumRight`, `TensorProduct.directSumLeft`, and `TensorProduct.assoc` defines
the five genuine edge maps `pentagonStep12`, `pentagonStep23`, `pentagonStep34`, `pentagonStep15`,
and `pentagonStep54`, together with the factor swap `pentagonSwap23`. Over a finite colour set `I`,
we prove that `IsPentagonSolution F` holds if and only if the `6j`-symbol components satisfy the
operator-valued Biedenharn--Elliott identity (`sixJComponent_pentagon_eq`,
`isPentagonSolution_iff_sixJComponent_eq`).

## Main declarations

* `Papers.arxiv_2402_16682.PentagonTriangulation`, `Papers.arxiv_2402_16682.geomFlip12`,
  `Papers.arxiv_2402_16682.geomFlip23`, `Papers.arxiv_2402_16682.geomFlip34`,
  `Papers.arxiv_2402_16682.geomFlip15`, `Papers.arxiv_2402_16682.geomFlip54`,
  `Papers.arxiv_2402_16682.geometric_pentagon_eq`: the five triangulations of a labelled pentagon
  and the geometric diagonal-flip pentagon relation.
* `Papers.arxiv_2402_16682.SquareLeft`, `Papers.arxiv_2402_16682.SquareRight`: direct-sum
  modules associated to the two diagonal triangulations of a coloured square.
* `Papers.arxiv_2402_16682.FlipFamily`: family of `K`-linear diagonal-flip maps indexed by
  four boundary colours.
* `Papers.arxiv_2402_16682.squareLeftIn`, `Papers.arxiv_2402_16682.squareLeftProj`,
  `Papers.arxiv_2402_16682.squareRightIn`, `Papers.arxiv_2402_16682.squareRightProj`: summand
  inclusions and projections for `SquareLeft` and `SquareRight`.
* `Papers.arxiv_2402_16682.sixJComponent`, `Papers.arxiv_2402_16682.flipFamily_apply_eq_sum`,
  `Papers.arxiv_2402_16682.flipFamilyOfComponents`: `6j`-symbol summand components of a flip
  family, double sum expansion, and inverse reconstruction from components.
* `Papers.arxiv_2402_16682.directSumProdCurry`,
  `Papers.arxiv_2402_16682.directSumProdSwapCurry`: currying linear equivalences grouping
  direct sums over `I × I` by their first or second index.
* `Papers.arxiv_2402_16682.PentagonMod1`, `Papers.arxiv_2402_16682.PentagonMod2`,
  `Papers.arxiv_2402_16682.PentagonMod3`, `Papers.arxiv_2402_16682.PentagonMod4`,
  `Papers.arxiv_2402_16682.PentagonMod5`, `Papers.arxiv_2402_16682.PentagonMod5Swap`:
  direct-sum triple-tensor modules for the five triangulations of a coloured pentagon.
* `Papers.arxiv_2402_16682.pentagonStep12`, `Papers.arxiv_2402_16682.pentagonStep23`,
  `Papers.arxiv_2402_16682.pentagonStep34`, `Papers.arxiv_2402_16682.pentagonStep15`,
  `Papers.arxiv_2402_16682.pentagonStep54`, `Papers.arxiv_2402_16682.pentagonSwap23`:
  genuine direct-sum flip and factor-permutation maps along the edges of the pentagon of
  triangulations.
* `Papers.arxiv_2402_16682.IsPentagonSolution`: algebraic pentagon relation equating the
  three-flip and two-flip paths from the first to the fourth triangulation.
* `Papers.arxiv_2402_16682.lTensorAssoc`, `Papers.arxiv_2402_16682.swap23`: triple-tensor
  associator-transported left tensor map and permutation of the second and third tensor factors.
* `Papers.arxiv_2402_16682.sixJComponent_pentagon_eq`,
  `Papers.arxiv_2402_16682.isPentagonSolution_of_sixJComponent_eq`,
  `Papers.arxiv_2402_16682.isPentagonSolution_iff_sixJComponent_eq`: component form of the
  pentagon relation (operator Biedenharn--Elliott identity) and its equivalence with
  `IsPentagonSolution`.

## Source correspondence

* Geometric form of the pentagon relation (five triangulations and diagonal-flip paths):
  `main.tex` (`arXiv:2402.16682v1`), Section "Geometric form of the
  pentagon relation" and `\label{Figure:Pentagon}` (lines 53--146).
* Square triangulation modules, diagonal-flip families, `6j`-symbol components, five pentagon
  triangulations, and algebraic pentagon relation: `main.tex`
  (`arXiv:2402.16682v1`), Section "Algebraic form of the pentagon relation" (lines 148--342) and
  Section "Component form" remarks on `6j`-symbols (lines 389--395).
* `Papers.arxiv_2402_16682.sixJComponent_pentagon_eq`,
  `Papers.arxiv_2402_16682.isPentagonSolution_of_sixJComponent_eq`,
  `Papers.arxiv_2402_16682.isPentagonSolution_iff_sixJComponent_eq`:
  `main.tex` (`arXiv:2402.16682v1`), `\label{Theorem:ShortForm}`
  and equivalence remark (lines 348--388).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2402_16682

open scoped DirectSum TensorProduct

universe uK uI uV

/-! ### Geometric form of the pentagon relation -/

section GeometricPentagon

/-- The five triangulations of a convex pentagon with cyclically ordered vertices `0, 1, 2, 3, 4`,
classified by their pair of non-crossing internal diagonals:
* `tri1`: diagonals `(0, 2)` and `(0, 3)` (leftmost triangulation);
* `tri2`: diagonals `(0, 3)` and `(1, 3)` (upper-left triangulation);
* `tri3`: diagonals `(1, 3)` and `(1, 4)` (upper-right triangulation);
* `tri4`: diagonals `(1, 4)` and `(2, 4)` (rightmost triangulation);
* `tri5`: diagonals `(0, 2)` and `(2, 4)` (lower triangulation). -/
inductive PentagonTriangulation : Type
  | tri1
  | tri2
  | tri3
  | tri4
  | tri5
  deriving DecidableEq, Repr

/-- The pair of internal diagonals `{d₁, d₂}` in `Fin 5 × Fin 5` defining each triangulation of the
pentagon. -/
def PentagonTriangulation.diagonals : PentagonTriangulation → Finset (Fin 5 × Fin 5)
  | .tri1 => {(0, 2), (0, 3)}
  | .tri2 => {(0, 3), (1, 3)}
  | .tri3 => {(1, 3), (1, 4)}
  | .tri4 => {(1, 4), (2, 4)}
  | .tri5 => {(0, 2), (2, 4)}

/-- First upper-path diagonal flip replacing `(0, 2)` with `(1, 3)` (`tri1 ↦ tri2`). -/
def geomFlip12 (t : PentagonTriangulation) : PentagonTriangulation :=
  if t = .tri1 then .tri2 else t

/-- Second upper-path diagonal flip replacing `(0, 3)` with `(1, 4)` (`tri2 ↦ tri3`). -/
def geomFlip23 (t : PentagonTriangulation) : PentagonTriangulation :=
  if t = .tri2 then .tri3 else t

/-- Third upper-path diagonal flip replacing `(1, 3)` with `(2, 4)` (`tri3 ↦ tri4`). -/
def geomFlip34 (t : PentagonTriangulation) : PentagonTriangulation :=
  if t = .tri3 then .tri4 else t

/-- First lower-path diagonal flip replacing `(0, 3)` with `(2, 4)` (`tri1 ↦ tri5`). -/
def geomFlip15 (t : PentagonTriangulation) : PentagonTriangulation :=
  if t = .tri1 then .tri5 else t

/-- Second lower-path diagonal flip replacing `(0, 2)` with `(1, 4)` (`tri5 ↦ tri4`). -/
def geomFlip54 (t : PentagonTriangulation) : PentagonTriangulation :=
  if t = .tri5 then .tri4 else t

/-- Geometric pentagon relation: starting from the leftmost triangulation `tri1`, the three-flip
upper path (`geomFlip12` then `geomFlip23` then `geomFlip34`) and the two-flip lower path
(`geomFlip15` then `geomFlip54`) both reach the rightmost triangulation `tri4`. -/
theorem geometric_pentagon_eq :
    geomFlip34 (geomFlip23 (geomFlip12 .tri1)) = geomFlip54 (geomFlip15 .tri1) :=
  rfl

end GeometricPentagon

/-! ### Square triangulation modules, diagonal-flip families, and `6j`-symbol components -/

section Square

/-- Left-diagonal square triangulation module `⨁ x : I, V x c d ⊗[K] V a b x` for a coloured square
with boundary colours `a, b, c, d : I`. -/
abbrev SquareLeft (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d : I) :
    Type (max uI uV) :=
  ⨁ x : I, V x c d ⊗[K] V a b x

/-- Right-diagonal square triangulation module `⨁ y : I, V a y d ⊗[K] V b c y` for a coloured
square with boundary colours `a, b, c, d : I`. -/
abbrev SquareRight (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d : I) :
    Type (max uI uV) :=
  ⨁ y : I, V a y d ⊗[K] V b c y

/-- Family of `K`-linear diagonal-flip maps between the two direct-sum square triangulation modules
for every quadruple of boundary colours `a, b, c, d : I`. -/
abbrev FlipFamily (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] : Type (max uI uV) :=
  ∀ a b c d : I, SquareLeft K V a b c d →ₗ[K] SquareRight K V a b c d

/-- Canonical `K`-linear inclusion of the `x`-summand `V x c d ⊗[K] V a b x` into
`SquareLeft K V a b c d`. -/
def squareLeftIn (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d x : I) :
    V x c d ⊗[K] V a b x →ₗ[K] SquareLeft K V a b c d := by
  classical
  exact DirectSum.lof K I (fun x ↦ V x c d ⊗[K] V a b x) x

/-- Canonical `K`-linear projection of `SquareLeft K V a b c d` onto its `x`-summand
`V x c d ⊗[K] V a b x`. -/
def squareLeftProj (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d x : I) :
    SquareLeft K V a b c d →ₗ[K] V x c d ⊗[K] V a b x :=
  DirectSum.component K I (fun x ↦ V x c d ⊗[K] V a b x) x

/-- Canonical `K`-linear inclusion of the `y`-summand `V a y d ⊗[K] V b c y` into
`SquareRight K V a b c d`. -/
def squareRightIn (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d y : I) :
    V a y d ⊗[K] V b c y →ₗ[K] SquareRight K V a b c d := by
  classical
  exact DirectSum.lof K I (fun y ↦ V a y d ⊗[K] V b c y) y

/-- Canonical `K`-linear projection of `SquareRight K V a b c d` onto its `y`-summand
`V a y d ⊗[K] V b c y`. -/
def squareRightProj (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d y : I) :
    SquareRight K V a b c d →ₗ[K] V a y d ⊗[K] V b c y :=
  DirectSum.component K I (fun y ↦ V a y d ⊗[K] V b c y) y

section SquareAPI

variable {K : Type uK} [CommRing K] {I : Type uI}
  {V : I → I → I → Type uV} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]

theorem squareLeftProj_apply (a b c d x : I) (α : SquareLeft K V a b c d) :
    squareLeftProj K V a b c d x α = α x :=
  rfl

theorem squareRightProj_apply (a b c d y : I) (β : SquareRight K V a b c d) :
    squareRightProj K V a b c d y β = β y :=
  rfl

@[simp, grind =]
theorem squareLeftProj_squareLeftIn_self (a b c d x : I) (v : V x c d ⊗[K] V a b x) :
    squareLeftProj K V a b c d x (squareLeftIn K V a b c d x v) = v := by
  classical
  dsimp only [squareLeftProj, squareLeftIn]
  simp

@[simp, grind =]
theorem squareLeftProj_squareLeftIn_of_ne (a b c d : I) {x x' : I} (h : x ≠ x')
    (v : V x c d ⊗[K] V a b x) :
    squareLeftProj K V a b c d x' (squareLeftIn K V a b c d x v) = 0 := by
  classical
  dsimp only [squareLeftProj, squareLeftIn]
  simp [DirectSum.component.of, h]

@[simp, grind =]
theorem squareLeftProj_comp_squareLeftIn_self (a b c d x : I) :
    squareLeftProj K V a b c d x ∘ₗ squareLeftIn K V a b c d x = LinearMap.id := by
  ext v
  simp

@[simp, grind =]
theorem squareLeftProj_comp_squareLeftIn_of_ne (a b c d : I) {x x' : I} (h : x ≠ x') :
    squareLeftProj K V a b c d x' ∘ₗ squareLeftIn K V a b c d x = 0 := by
  ext v
  simp [h]

@[simp, grind =]
theorem squareRightProj_squareRightIn_self (a b c d y : I) (v : V a y d ⊗[K] V b c y) :
    squareRightProj K V a b c d y (squareRightIn K V a b c d y v) = v := by
  classical
  dsimp only [squareRightProj, squareRightIn]
  simp

@[simp, grind =]
theorem squareRightProj_squareRightIn_of_ne (a b c d : I) {y y' : I} (h : y ≠ y')
    (v : V a y d ⊗[K] V b c y) :
    squareRightProj K V a b c d y' (squareRightIn K V a b c d y v) = 0 := by
  classical
  dsimp only [squareRightProj, squareRightIn]
  simp [DirectSum.component.of, h]

@[simp, grind =]
theorem squareRightProj_comp_squareRightIn_self (a b c d y : I) :
    squareRightProj K V a b c d y ∘ₗ squareRightIn K V a b c d y = LinearMap.id := by
  ext v
  simp

@[simp, grind =]
theorem squareRightProj_comp_squareRightIn_of_ne (a b c d : I) {y y' : I} (h : y ≠ y') :
    squareRightProj K V a b c d y' ∘ₗ squareRightIn K V a b c d y = 0 := by
  ext v
  simp [h]

/-- Two elements of `SquareLeft K V a b c d` are equal when all summand projections agree. -/
theorem squareLeft_ext {a b c d : I} {α β : SquareLeft K V a b c d}
    (h : ∀ x : I, squareLeftProj K V a b c d x α = squareLeftProj K V a b c d x β) :
    α = β :=
  DirectSum.ext_component K h

/-- Two elements of `SquareRight K V a b c d` are equal when all summand projections agree. -/
theorem squareRight_ext {a b c d : I} {α β : SquareRight K V a b c d}
    (h : ∀ y : I, squareRightProj K V a b c d y α = squareRightProj K V a b c d y β) :
    α = β :=
  DirectSum.ext_component K h

/-- Two linear maps out of `SquareLeft K V a b c d` are equal when their restrictions to every
`x`-summand agree. -/
theorem squareLeft_linearMap_ext {N : Type*} [AddCommGroup N] [Module K N] {a b c d : I}
    {f g : SquareLeft K V a b c d →ₗ[K] N}
    (h : ∀ x : I, f ∘ₗ squareLeftIn K V a b c d x = g ∘ₗ squareLeftIn K V a b c d x) :
    f = g := by
  classical
  exact DirectSum.linearMap_ext K fun x ↦ by
    simpa [squareLeftIn, Subsingleton.elim (Classical.decEq I) _] using h x

/-- The `(x, y)`-component (`6j`-symbol operator `𝓕_{abc}^d|_y^x`) of a diagonal-flip family `F`,
mapping the `x`-summand `V x c d ⊗[K] V a b x` to the `y`-summand `V a y d ⊗[K] V b c y`. -/
def sixJComponent (F : FlipFamily K V) (a b c d x y : I) :
    V x c d ⊗[K] V a b x →ₗ[K] V a y d ⊗[K] V b c y :=
  squareRightProj K V a b c d y ∘ₗ F a b c d ∘ₗ squareLeftIn K V a b c d x

theorem sixJComponent_def (F : FlipFamily K V) (a b c d x y : I) :
    sixJComponent F a b c d x y =
      squareRightProj K V a b c d y ∘ₗ F a b c d ∘ₗ squareLeftIn K V a b c d x :=
  rfl

theorem sixJComponent_apply (F : FlipFamily K V) (a b c d x y : I)
    (v : V x c d ⊗[K] V a b x) :
    sixJComponent F a b c d x y v =
      squareRightProj K V a b c d y (F a b c d (squareLeftIn K V a b c d x v)) :=
  rfl

@[simp, grind =]
theorem sixJComponent_zero (a b c d x y : I) :
    sixJComponent (0 : FlipFamily K V) a b c d x y = 0 := by
  ext v
  simp [sixJComponent_apply]

@[simp, grind =]
theorem sixJComponent_add (F G : FlipFamily K V) (a b c d x y : I) :
    sixJComponent (F + G) a b c d x y =
      sixJComponent F a b c d x y + sixJComponent G a b c d x y := by
  ext v
  simp [sixJComponent_apply]

@[simp, grind =]
theorem sixJComponent_smul (r : K) (F : FlipFamily K V) (a b c d x y : I) :
    sixJComponent (r • F) a b c d x y = r • sixJComponent F a b c d x y := by
  ext v
  simp [sixJComponent_apply]

/-- Two diagonal-flip families are equal if and only if all of their `6j`-symbol components
coincide. -/
theorem flipFamily_ext {F G : FlipFamily K V}
    (h : ∀ a b c d x y : I, sixJComponent F a b c d x y = sixJComponent G a b c d x y) :
    F = G := by
  funext a b c d
  refine squareLeft_linearMap_ext fun x ↦ LinearMap.ext fun v ↦ squareRight_ext fun y ↦ ?_
  exact DFunLike.congr_fun (h a b c d x y) v

end SquareAPI

section SquareFintype

variable {K : Type uK} [CommRing K] {I : Type uI} [Fintype I]
  {V : I → I → I → Type uV} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]

/-- Every vector in `SquareLeft K V a b c d` is the sum of its `x`-summand components over the
finite colour set `I`. -/
@[simp]
theorem sum_squareLeftIn_squareLeftProj (a b c d : I) (α : SquareLeft K V a b c d) :
    ∑ x : I, squareLeftIn K V a b c d x (squareLeftProj K V a b c d x α) = α := by
  classical
  refine squareLeft_ext fun x' ↦ ?_
  rw [map_sum, Finset.sum_eq_single x']
  · exact squareLeftProj_squareLeftIn_self a b c d x' _
  · intro x _ hx
    exact squareLeftProj_squareLeftIn_of_ne a b c d hx _
  · intro hx'
    exact absurd (Finset.mem_univ x') hx'

/-- Every vector in `SquareRight K V a b c d` is the sum of its `y`-summand components over the
finite colour set `I`. -/
@[simp]
theorem sum_squareRightIn_squareRightProj (a b c d : I) (β : SquareRight K V a b c d) :
    ∑ y : I, squareRightIn K V a b c d y (squareRightProj K V a b c d y β) = β := by
  classical
  refine squareRight_ext fun y' ↦ ?_
  rw [map_sum, Finset.sum_eq_single y']
  · exact squareRightProj_squareRightIn_self a b c d y' _
  · intro y _ hy
    exact squareRightProj_squareRightIn_of_ne a b c d hy _
  · intro hy'
    exact absurd (Finset.mem_univ y') hy'

/-- Expansion of a diagonal-flip map `F a b c d` on `α : SquareLeft K V a b c d` as a double sum
over `x, y : I` of its `6j`-symbol components `sixJComponent F a b c d x y`. -/
theorem flipFamily_apply_eq_sum (F : FlipFamily K V) (a b c d : I)
    (α : SquareLeft K V a b c d) :
    F a b c d α =
      ∑ x : I, ∑ y : I,
        squareRightIn K V a b c d y
          (sixJComponent F a b c d x y (squareLeftProj K V a b c d x α)) := by
  conv_lhs => rw [← sum_squareLeftIn_squareLeftProj a b c d α]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  conv_lhs =>
    rw [← sum_squareRightIn_squareRightProj a b c d
      (F a b c d (squareLeftIn K V a b c d x (squareLeftProj K V a b c d x α)))]
  rfl

/-- Reconstructs a `FlipFamily K V` over a finite colour set `I` from an arbitrary family of
`K`-linear summand components `C a b c d x y : V x c d ⊗[K] V a b x →ₗ[K] V a y d ⊗[K] V b c y`. -/
def flipFamilyOfComponents
    (C : ∀ a b c d x y : I, V x c d ⊗[K] V a b x →ₗ[K] V a y d ⊗[K] V b c y) :
    FlipFamily K V :=
  fun a b c d ↦
    ∑ x : I, ∑ y : I,
      squareRightIn K V a b c d y ∘ₗ C a b c d x y ∘ₗ squareLeftProj K V a b c d x

theorem flipFamilyOfComponents_def
    (C : ∀ a b c d x y : I, V x c d ⊗[K] V a b x →ₗ[K] V a y d ⊗[K] V b c y) (a b c d : I) :
    flipFamilyOfComponents C a b c d =
      ∑ x : I, ∑ y : I,
        squareRightIn K V a b c d y ∘ₗ C a b c d x y ∘ₗ squareLeftProj K V a b c d x :=
  rfl

theorem flipFamilyOfComponents_apply
    (C : ∀ a b c d x y : I, V x c d ⊗[K] V a b x →ₗ[K] V a y d ⊗[K] V b c y) (a b c d : I)
    (α : SquareLeft K V a b c d) :
    flipFamilyOfComponents C a b c d α =
      ∑ x : I, ∑ y : I,
        squareRightIn K V a b c d y (C a b c d x y (squareLeftProj K V a b c d x α)) := by
  simp [flipFamilyOfComponents_def, LinearMap.sum_apply]

@[simp, grind =]
theorem sixJComponent_flipFamilyOfComponents
    (C : ∀ a b c d x y : I, V x c d ⊗[K] V a b x →ₗ[K] V a y d ⊗[K] V b c y)
    (a b c d x y : I) :
    sixJComponent (flipFamilyOfComponents C) a b c d x y = C a b c d x y := by
  classical
  refine LinearMap.ext fun v ↦ ?_
  rw [sixJComponent_apply, flipFamilyOfComponents_apply, map_sum, Finset.sum_eq_single x]
  · rw [squareLeftProj_squareLeftIn_self, map_sum, Finset.sum_eq_single y]
    · exact squareRightProj_squareRightIn_self a b c d y _
    · intro y' _ hy'
      exact squareRightProj_squareRightIn_of_ne a b c d hy' _
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  · intro x' _ hx'
    simp [squareLeftProj_squareLeftIn_of_ne a b c d hx'.symm]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

@[simp, grind =]
theorem flipFamilyOfComponents_sixJComponent (F : FlipFamily K V) :
    flipFamilyOfComponents (sixJComponent F) = F := by
  funext a b c d
  ext α
  rw [flipFamilyOfComponents_apply, ← flipFamily_apply_eq_sum]

end SquareFintype

end Square

/-! ### Triple-tensor linear map combinators -/

section TripleTensor

/-- Left-tensoring a `K`-linear map `f : A ⊗[K] B →ₗ[K] C ⊗[K] D` by `U` across left-associated
triple tensor products `(U ⊗[K] A) ⊗[K] B →ₗ[K] (U ⊗[K] C) ⊗[K] D` via `TensorProduct.assoc`. -/
def lTensorAssoc {K : Type uK} [CommRing K] (U : Type*) {A B C D : Type*}
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module K U] [Module K A] [Module K B] [Module K C] [Module K D]
    (f : A ⊗[K] B →ₗ[K] C ⊗[K] D) :
    (U ⊗[K] A) ⊗[K] B →ₗ[K] (U ⊗[K] C) ⊗[K] D :=
  (TensorProduct.assoc K U C D).symm.toLinearMap ∘ₗ
    LinearMap.lTensor U f ∘ₗ
    (TensorProduct.assoc K U A B).toLinearMap

theorem lTensorAssoc_def {K : Type uK} [CommRing K] (U : Type*) {A B C D : Type*}
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module K U] [Module K A] [Module K B] [Module K C] [Module K D]
    (f : A ⊗[K] B →ₗ[K] C ⊗[K] D) :
    lTensorAssoc U f =
      (TensorProduct.assoc K U C D).symm.toLinearMap ∘ₗ
        LinearMap.lTensor U f ∘ₗ
        (TensorProduct.assoc K U A B).toLinearMap :=
  rfl

@[simp, grind =]
theorem lTensorAssoc_tmul {K : Type uK} [CommRing K] (U : Type*) {A B C D : Type*}
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module K U] [Module K A] [Module K B] [Module K C] [Module K D]
    (f : A ⊗[K] B →ₗ[K] C ⊗[K] D) (u : U) (a : A) (b : B) :
    lTensorAssoc U f ((u ⊗ₜ[K] a) ⊗ₜ[K] b) =
      (TensorProduct.assoc K U C D).symm (u ⊗ₜ[K] f (a ⊗ₜ[K] b)) :=
  rfl

@[simp, grind =]
theorem lTensorAssoc_id {K : Type uK} [CommRing K] (U A B : Type*)
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B]
    [Module K U] [Module K A] [Module K B] :
    lTensorAssoc U (LinearMap.id : A ⊗[K] B →ₗ[K] A ⊗[K] B) = LinearMap.id := by
  ext u a b
  simp

@[simp, grind =]
theorem lTensorAssoc_zero {K : Type uK} [CommRing K] (U : Type*) {A B C D : Type*}
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module K U] [Module K A] [Module K B] [Module K C] [Module K D] :
    lTensorAssoc U (0 : A ⊗[K] B →ₗ[K] C ⊗[K] D) = 0 := by
  ext u a b
  simp

@[simp, grind =]
theorem lTensorAssoc_add {K : Type uK} [CommRing K] (U : Type*) {A B C D : Type*}
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module K U] [Module K A] [Module K B] [Module K C] [Module K D]
    (f g : A ⊗[K] B →ₗ[K] C ⊗[K] D) :
    lTensorAssoc U (f + g) = lTensorAssoc U f + lTensorAssoc U g := by
  ext u a b
  simp [TensorProduct.tmul_add]

@[simp, grind =]
theorem lTensorAssoc_smul {K : Type uK} [CommRing K] (U : Type*) {A B C D : Type*}
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module K U] [Module K A] [Module K B] [Module K C] [Module K D]
    (r : K) (f : A ⊗[K] B →ₗ[K] C ⊗[K] D) :
    lTensorAssoc U (r • f) = r • lTensorAssoc U f := by
  ext u a b
  simp [TensorProduct.tmul_smul]

theorem lTensorAssoc_comp {K : Type uK} [CommRing K] (U : Type*) {A B C D E F' : Type*}
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F']
    [Module K U] [Module K A] [Module K B] [Module K C]
    [Module K D] [Module K E] [Module K F']
    (g : C ⊗[K] D →ₗ[K] E ⊗[K] F') (f : A ⊗[K] B →ₗ[K] C ⊗[K] D) :
    lTensorAssoc U (g ∘ₗ f) = lTensorAssoc U g ∘ₗ lTensorAssoc U f := by
  ext u a b
  simp [lTensorAssoc_def]

@[simp, grind =]
theorem lTensorAssoc_map {K : Type uK} [CommRing K] (U : Type*) {A B C D : Type*}
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module K U] [Module K A] [Module K B] [Module K C] [Module K D]
    (g : A →ₗ[K] C) (h : B →ₗ[K] D) :
    lTensorAssoc U (TensorProduct.map g h) = TensorProduct.map (LinearMap.lTensor U g) h := by
  ext u a b
  simp

/-- Permutation `P_{23}` of the second and third tensor factors in a left-associated triple tensor
product `(U ⊗[K] A) ⊗[K] B →ₗ[K] (U ⊗[K] B) ⊗[K] A`. -/
def swap23 {K : Type uK} [CommRing K] (U A B : Type*)
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B]
    [Module K U] [Module K A] [Module K B] :
    (U ⊗[K] A) ⊗[K] B →ₗ[K] (U ⊗[K] B) ⊗[K] A :=
  (TensorProduct.rightComm K U A B).toLinearMap

theorem swap23_def {K : Type uK} [CommRing K] (U A B : Type*)
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B]
    [Module K U] [Module K A] [Module K B] :
    swap23 (K := K) U A B = (TensorProduct.rightComm K U A B).toLinearMap :=
  rfl

@[simp, grind =]
theorem swap23_tmul {K : Type uK} [CommRing K] (U A B : Type*)
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B]
    [Module K U] [Module K A] [Module K B]
    (u : U) (a : A) (b : B) :
    swap23 U A B ((u ⊗ₜ[K] a) ⊗ₜ[K] b) = (u ⊗ₜ[K] b) ⊗ₜ[K] a :=
  rfl

@[simp, grind =]
theorem swap23_swap23 {K : Type uK} [CommRing K] (U A B : Type*)
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B]
    [Module K U] [Module K A] [Module K B]
    (x : (U ⊗[K] A) ⊗[K] B) :
    swap23 U B A (swap23 U A B x) = x := by
  rw [swap23_def, swap23_def, ← TensorProduct.rightComm_symm]
  exact (TensorProduct.rightComm K U A B).symm_apply_apply x

@[simp, grind =]
theorem swap23_comp_swap23 {K : Type uK} [CommRing K] (U A B : Type*)
    [AddCommGroup U] [AddCommGroup A] [AddCommGroup B]
    [Module K U] [Module K A] [Module K B] :
    swap23 (K := K) U B A ∘ₗ swap23 (K := K) U A B = LinearMap.id :=
  LinearMap.ext (swap23_swap23 U A B)

end TripleTensor

/-! ### Five pentagon triangulation direct-sum modules and genuine flip maps -/

section PentagonModules

/-- Currying `K`-linear equivalence `(⨁ p : I × I, M p.1 p.2) ≃ₗ[K] ⨁ i : I, ⨁ j : I, M i j`
grouping a direct sum indexed by `I × I` by its first index. -/
def directSumProdCurry (K : Type uK) [CommRing K] {I : Type uI} (M : I → I → Type*)
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module K (M i j)] :
    (⨁ p : I × I, M p.1 p.2) ≃ₗ[K] ⨁ i : I, ⨁ j : I, M i j := by
  classical
  exact LinearEquiv.ofLinearMap
    (DirectSum.toModule K (I × I) _ fun p ↦
      DirectSum.lof K I (fun i ↦ ⨁ j : I, M i j) p.1 ∘ₗ DirectSum.lof K I (M p.1) p.2)
    (DirectSum.toModule K I _ fun i ↦
      DirectSum.toModule K I _ fun j ↦ DirectSum.lof K (I × I) (fun p ↦ M p.1 p.2) (i, j))
    (by ext i j v; simp)
    (by ext ⟨i, j⟩ v; simp)

/-- Swapped currying `K`-linear equivalence
`(⨁ p : I × I, M p.2 p.1) ≃ₗ[K] ⨁ i : I, ⨁ j : I, M i j` grouping a direct sum indexed by `I × I`
by its second index. -/
def directSumProdSwapCurry (K : Type uK) [CommRing K] {I : Type uI} (M : I → I → Type*)
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module K (M i j)] :
    (⨁ p : I × I, M p.2 p.1) ≃ₗ[K] ⨁ i : I, ⨁ j : I, M i j := by
  classical
  exact LinearEquiv.ofLinearMap
    (DirectSum.toModule K (I × I) _ fun p ↦
      DirectSum.lof K I (fun i ↦ ⨁ j : I, M i j) p.2 ∘ₗ DirectSum.lof K I (M p.2) p.1)
    (DirectSum.toModule K I _ fun i ↦
      DirectSum.toModule K I _ fun j ↦ DirectSum.lof K (I × I) (fun p ↦ M p.2 p.1) (j, i))
    (by ext i j v; simp)
    (by ext ⟨j, i⟩ v; simp)

/-- Direct-sum module `⨁ p : I × I, (V p.2 d e ⊗[K] V p.1 c p.2) ⊗[K] V a b p.1` (`p = (x, y)`)
for the first triangulation of a pentagon with boundary colours `a, b, c, d, e : I`. -/
abbrev PentagonMod1 (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d e : I) :
    Type (max uI uV) :=
  ⨁ p : I × I, (V p.2 d e ⊗[K] V p.1 c p.2) ⊗[K] V a b p.1

/-- Direct-sum module `⨁ p : I × I, (V p.1 d e ⊗[K] V a p.2 p.1) ⊗[K] V b c p.2` (`p = (y, z)`)
for the second triangulation of a pentagon with boundary colours `a, b, c, d, e : I`. -/
abbrev PentagonMod2 (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d e : I) :
    Type (max uI uV) :=
  ⨁ p : I × I, (V p.1 d e ⊗[K] V a p.2 p.1) ⊗[K] V b c p.2

/-- Direct-sum module `⨁ p : I × I, (V a p.2 e ⊗[K] V p.1 d p.2) ⊗[K] V b c p.1` (`p = (z, p')`)
for the third triangulation of a pentagon with boundary colours `a, b, c, d, e : I`. -/
abbrev PentagonMod3 (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d e : I) :
    Type (max uI uV) :=
  ⨁ p : I × I, (V a p.2 e ⊗[K] V p.1 d p.2) ⊗[K] V b c p.1

/-- Direct-sum module `⨁ p : I × I, (V a p.1 e ⊗[K] V b p.2 p.1) ⊗[K] V c d p.2` (`p = (p', q)`)
for the fourth triangulation of a pentagon with boundary colours `a, b, c, d, e : I`. -/
abbrev PentagonMod4 (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d e : I) :
    Type (max uI uV) :=
  ⨁ p : I × I, (V a p.1 e ⊗[K] V b p.2 p.1) ⊗[K] V c d p.2

/-- Direct-sum module `⨁ p : I × I, (V p.1 p.2 e ⊗[K] V c d p.2) ⊗[K] V a b p.1` (`p = (x, q)`)
for the fifth triangulation of a pentagon with boundary colours `a, b, c, d, e : I`. -/
abbrev PentagonMod5 (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d e : I) :
    Type (max uI uV) :=
  ⨁ p : I × I, (V p.1 p.2 e ⊗[K] V c d p.2) ⊗[K] V a b p.1

/-- Factor-permuted intermediate direct-sum module
`⨁ p : I × I, (V p.1 p.2 e ⊗[K] V a b p.1) ⊗[K] V c d p.2` (`p = (x, q)`) obtained from
`PentagonMod5` by swapping the second and third tensor factors. -/
abbrev PentagonMod5Swap (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d e : I) :
    Type (max uI uV) :=
  ⨁ p : I × I, (V p.1 p.2 e ⊗[K] V a b p.1) ⊗[K] V c d p.2

/-- Direct-sum permutation map `P_{23}` swapping the second and third tensor factors on every
`(x, q)`-summand of `PentagonMod5 K V a b c d e`. -/
def pentagonSwap23 (K : Type uK) [CommRing K] {I : Type uI} (V : I → I → I → Type uV)
    [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)] (a b c d e : I) :
    PentagonMod5 K V a b c d e →ₗ[K] PentagonMod5Swap K V a b c d e :=
  DirectSum.lmap fun p : I × I ↦ swap23 (V p.1 p.2 e) (V c d p.2) (V a b p.1)

section PentagonMaps

variable {K : Type uK} [CommRing K] {I : Type uI}
  {V : I → I → I → Type uV} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]

@[simp, grind =]
theorem directSumProdCurry_apply {M : I → I → Type*}
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module K (M i j)]
    (α : ⨁ p : I × I, M p.1 p.2) (i j : I) :
    directSumProdCurry K M α i j = α (i, j) := by
  classical
  let lhs : (⨁ p : I × I, M p.1 p.2) →ₗ[K] M i j :=
    DirectSum.component K I (M i) j ∘ₗ
      DirectSum.component K I (fun i ↦ ⨁ j : I, M i j) i ∘ₗ
      (directSumProdCurry K M).toLinearMap
  let rhs : (⨁ p : I × I, M p.1 p.2) →ₗ[K] M i j :=
    DirectSum.component K (I × I) (fun p ↦ M p.1 p.2) (i, j)
  suffices lhs = rhs from DFunLike.congr_fun this α
  refine DirectSum.linearMap_ext K fun ⟨i', j'⟩ ↦ LinearMap.ext fun v ↦ ?_
  dsimp [lhs, rhs, directSumProdCurry]
  simp only [DirectSum.toModule_lof, LinearMap.comp_apply]
  by_cases hi : i' = i
  · subst hi
    rw [DirectSum.component.lof_self]
    by_cases hj : j' = j
    · subst hj
      simp
    · simp [DirectSum.component.of, hj, Prod.ext_iff]
  · simp [DirectSum.component.of, hi, Prod.ext_iff]

@[simp, grind =]
theorem directSumProdCurry_symm_apply {M : I → I → Type*}
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module K (M i j)]
    (β : ⨁ i : I, ⨁ j : I, M i j) (p : I × I) :
    (directSumProdCurry K M).symm β p = β p.1 p.2 := by
  rcases p with ⟨i, j⟩
  rw [← directSumProdCurry_apply (K := K) (M := M) ((directSumProdCurry K M).symm β) i j,
    LinearEquiv.apply_symm_apply]

@[simp, grind =]
theorem directSumProdSwapCurry_apply {M : I → I → Type*}
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module K (M i j)]
    (α : ⨁ p : I × I, M p.2 p.1) (i j : I) :
    directSumProdSwapCurry K M α i j = α (j, i) := by
  classical
  let lhs : (⨁ p : I × I, M p.2 p.1) →ₗ[K] M i j :=
    DirectSum.component K I (M i) j ∘ₗ
      DirectSum.component K I (fun i ↦ ⨁ j : I, M i j) i ∘ₗ
      (directSumProdSwapCurry K M).toLinearMap
  let rhs : (⨁ p : I × I, M p.2 p.1) →ₗ[K] M i j :=
    DirectSum.component K (I × I) (fun p ↦ M p.2 p.1) (j, i)
  suffices lhs = rhs from DFunLike.congr_fun this α
  refine DirectSum.linearMap_ext K fun ⟨j', i'⟩ ↦ LinearMap.ext fun v ↦ ?_
  dsimp [lhs, rhs, directSumProdSwapCurry]
  simp only [DirectSum.toModule_lof, LinearMap.comp_apply]
  by_cases hi : i' = i
  · subst hi
    rw [DirectSum.component.lof_self]
    by_cases hj : j' = j
    · subst hj
      simp
    · simp [DirectSum.component.of, hj, Prod.ext_iff]
  · simp [DirectSum.component.of, hi, Prod.ext_iff]

@[simp, grind =]
theorem directSumProdSwapCurry_symm_apply {M : I → I → Type*}
    [∀ i j, AddCommGroup (M i j)] [∀ i j, Module K (M i j)]
    (β : ⨁ i : I, ⨁ j : I, M i j) (p : I × I) :
    (directSumProdSwapCurry K M).symm β p = β p.2 p.1 := by
  rcases p with ⟨j, i⟩
  rw [← directSumProdSwapCurry_apply (K := K) (M := M) ((directSumProdSwapCurry K M).symm β) i j,
    LinearEquiv.apply_symm_apply]

/-- Genuine direct-sum flip map `⨁ y : I, (id_{V y d e} ⊗ F a b c y)` from `PentagonMod1` to
`PentagonMod2`, constructed by reassociating each triple tensor factor and distributing `V y d e`
over the inner direct sum via `TensorProduct.directSumRight`. -/
def pentagonStep12 (F : FlipFamily K V) (a b c d e : I) :
    PentagonMod1 K V a b c d e →ₗ[K] PentagonMod2 K V a b c d e := by
  classical
  refine (directSumProdCurry K (fun y z ↦ (V y d e ⊗[K] V a z y) ⊗[K] V b c z)).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun y ↦ ?_) ∘ₗ
    (directSumProdSwapCurry K (fun y x ↦ (V y d e ⊗[K] V x c y) ⊗[K] V a b x)).toLinearMap
  exact DirectSum.lmap
      (fun z ↦ (TensorProduct.assoc K (V y d e) (V a z y) (V b c z)).symm.toLinearMap) ∘ₗ
    (TensorProduct.directSumRight K K (V y d e) (fun z ↦ V a z y ⊗[K] V b c z)).toLinearMap ∘ₗ
    LinearMap.lTensor (V y d e) (F a b c y) ∘ₗ
    (TensorProduct.directSumRight K K (V y d e) (fun x ↦ V x c y ⊗[K] V a b x)).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun x ↦ (TensorProduct.assoc K (V y d e) (V x c y) (V a b x)).toLinearMap)

/-- Genuine direct-sum flip map `⨁ z : I, (F a z d e ⊗ id_{V b c z})` from `PentagonMod2` to
`PentagonMod3`, constructed by distributing `V b c z` over the inner direct sum via
`TensorProduct.directSumLeft`. -/
def pentagonStep23 (F : FlipFamily K V) (a b c d e : I) :
    PentagonMod2 K V a b c d e →ₗ[K] PentagonMod3 K V a b c d e := by
  classical
  refine (directSumProdCurry K (fun z p ↦ (V a p e ⊗[K] V z d p) ⊗[K] V b c z)).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun z ↦ ?_) ∘ₗ
    (directSumProdSwapCurry K (fun z y ↦ (V y d e ⊗[K] V a z y) ⊗[K] V b c z)).toLinearMap
  exact (TensorProduct.directSumLeft K K (fun p ↦ V a p e ⊗[K] V z d p) (V b c z)).toLinearMap ∘ₗ
    LinearMap.rTensor (V b c z) (F a z d e) ∘ₗ
    (TensorProduct.directSumLeft K K (fun y ↦ V y d e ⊗[K] V a z y) (V b c z)).symm.toLinearMap

/-- Genuine direct-sum flip map `⨁ p : I, (id_{V a p e} ⊗ F b c d p)` from `PentagonMod3` to
`PentagonMod4`, constructed by reassociating each triple tensor factor and distributing `V a p e`
over the inner direct sum via `TensorProduct.directSumRight`. -/
def pentagonStep34 (F : FlipFamily K V) (a b c d e : I) :
    PentagonMod3 K V a b c d e →ₗ[K] PentagonMod4 K V a b c d e := by
  classical
  refine (directSumProdCurry K (fun p q ↦ (V a p e ⊗[K] V b q p) ⊗[K] V c d q)).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun p ↦ ?_) ∘ₗ
    (directSumProdSwapCurry K (fun p z ↦ (V a p e ⊗[K] V z d p) ⊗[K] V b c z)).toLinearMap
  exact DirectSum.lmap
      (fun q ↦ (TensorProduct.assoc K (V a p e) (V b q p) (V c d q)).symm.toLinearMap) ∘ₗ
    (TensorProduct.directSumRight K K (V a p e) (fun q ↦ V b q p ⊗[K] V c d q)).toLinearMap ∘ₗ
    LinearMap.lTensor (V a p e) (F b c d p) ∘ₗ
    (TensorProduct.directSumRight K K (V a p e) (fun z ↦ V z d p ⊗[K] V b c z)).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun z ↦ (TensorProduct.assoc K (V a p e) (V z d p) (V b c z)).toLinearMap)

/-- Genuine direct-sum flip map `⨁ x : I, (F x c d e ⊗ id_{V a b x})` from `PentagonMod1` to
`PentagonMod5`, constructed by distributing `V a b x` over the inner direct sum via
`TensorProduct.directSumLeft`. -/
def pentagonStep15 (F : FlipFamily K V) (a b c d e : I) :
    PentagonMod1 K V a b c d e →ₗ[K] PentagonMod5 K V a b c d e := by
  classical
  refine (directSumProdCurry K (fun x q ↦ (V x q e ⊗[K] V c d q) ⊗[K] V a b x)).symm.toLinearMap ∘ₗ
    DirectSum.lmap (fun x ↦ ?_) ∘ₗ
    (directSumProdCurry K (fun x y ↦ (V y d e ⊗[K] V x c y) ⊗[K] V a b x)).toLinearMap
  exact (TensorProduct.directSumLeft K K (fun q ↦ V x q e ⊗[K] V c d q) (V a b x)).toLinearMap ∘ₗ
    LinearMap.rTensor (V a b x) (F x c d e) ∘ₗ
    (TensorProduct.directSumLeft K K (fun y ↦ V y d e ⊗[K] V x c y) (V a b x)).symm.toLinearMap

theorem pentagonSwap23_def (a b c d e : I) :
    pentagonSwap23 K V a b c d e =
      DirectSum.lmap fun p : I × I ↦ swap23 (V p.1 p.2 e) (V c d p.2) (V a b p.1) :=
  rfl

@[simp, grind =]
theorem pentagonSwap23_apply (a b c d e : I) (δ : PentagonMod5 K V a b c d e) (p : I × I) :
    pentagonSwap23 K V a b c d e δ p =
      swap23 (V p.1 p.2 e) (V c d p.2) (V a b p.1) (δ p) :=
  rfl

/-- Genuine direct-sum flip map `⨁ q : I, (F a b q e ⊗ id_{V c d q})` from `PentagonMod5Swap` to
`PentagonMod4`, constructed by distributing `V c d q` over the inner direct sum via
`TensorProduct.directSumLeft`. -/
def pentagonStep54 (F : FlipFamily K V) (a b c d e : I) :
    PentagonMod5Swap K V a b c d e →ₗ[K] PentagonMod4 K V a b c d e := by
  classical
  refine
    (directSumProdSwapCurry K (fun q p ↦ (V a p e ⊗[K] V b q p) ⊗[K] V c d q)).symm.toLinearMap ∘ₗ
      DirectSum.lmap (fun q ↦ ?_) ∘ₗ
      (directSumProdSwapCurry K (fun q x ↦ (V x q e ⊗[K] V a b x) ⊗[K] V c d q)).toLinearMap
  exact (TensorProduct.directSumLeft K K (fun p ↦ V a p e ⊗[K] V b q p) (V c d q)).toLinearMap ∘ₗ
    LinearMap.rTensor (V c d q) (F a b q e) ∘ₗ
    (TensorProduct.directSumLeft K K (fun x ↦ V x q e ⊗[K] V a b x) (V c d q)).symm.toLinearMap

/-- Algebraic pentagon relation on a diagonal-flip family `F`: for every quintuple of boundary
colours `a, b, c, d, e : I`, composing the three upper-path flips equals composing the two
lower-path flips with the middle factor permutation `pentagonSwap23`. -/
def IsPentagonSolution (F : FlipFamily K V) : Prop :=
  ∀ a b c d e : I,
    pentagonStep34 F a b c d e ∘ₗ pentagonStep23 F a b c d e ∘ₗ pentagonStep12 F a b c d e =
      pentagonStep54 F a b c d e ∘ₗ pentagonSwap23 K V a b c d e ∘ₗ pentagonStep15 F a b c d e

theorem isPentagonSolution_def (F : FlipFamily K V) :
    IsPentagonSolution F =
      ∀ a b c d e : I,
        pentagonStep34 F a b c d e ∘ₗ pentagonStep23 F a b c d e ∘ₗ pentagonStep12 F a b c d e =
          pentagonStep54 F a b c d e ∘ₗ
            pentagonSwap23 K V a b c d e ∘ₗ
            pentagonStep15 F a b c d e :=
  rfl

@[simp, grind =]
theorem isPentagonSolution_iff (F : FlipFamily K V) :
    IsPentagonSolution F ↔
      ∀ a b c d e : I,
        pentagonStep34 F a b c d e ∘ₗ pentagonStep23 F a b c d e ∘ₗ pentagonStep12 F a b c d e =
          pentagonStep54 F a b c d e ∘ₗ
            pentagonSwap23 K V a b c d e ∘ₗ
            pentagonStep15 F a b c d e :=
  Iff.rfl

/-- The zero flip family trivially satisfies the algebraic pentagon relation. -/
theorem isPentagonSolution_zero : IsPentagonSolution (0 : FlipFamily K V) := by
  intro a b c d e
  have h12 : pentagonStep12 (0 : FlipFamily K V) a b c d e = 0 := by
    refine LinearMap.ext fun α ↦ DFinsupp.ext fun p ↦ ?_
    simp [pentagonStep12]
  have h15 : pentagonStep15 (0 : FlipFamily K V) a b c d e = 0 := by
    refine LinearMap.ext fun α ↦ DFinsupp.ext fun p ↦ ?_
    simp [pentagonStep15]
  simp [h12, h15]

private lemma stepRight_lof_apply [DecidableEq I] (U : Type uV)
    [AddCommGroup U] [Module K U]
    {A B C D : I → Type uV}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (D i)]
    [∀ i, Module K (A i)] [∀ i, Module K (B i)]
    [∀ i, Module K (C i)] [∀ i, Module K (D i)]
    (f : (⨁ x : I, A x ⊗[K] B x) →ₗ[K] ⨁ z : I, C z ⊗[K] D z)
    (x z : I) (w : (U ⊗[K] A x) ⊗[K] B x) :
    ((DirectSum.lmap (fun z ↦ (TensorProduct.assoc K U (C z) (D z)).symm.toLinearMap) ∘ₗ
      (TensorProduct.directSumRight K K U (fun z ↦ C z ⊗[K] D z)).toLinearMap ∘ₗ
      LinearMap.lTensor U f ∘ₗ
      (TensorProduct.directSumRight K K U (fun x ↦ A x ⊗[K] B x)).symm.toLinearMap ∘ₗ
      DirectSum.lmap (fun x ↦ (TensorProduct.assoc K U (A x) (B x)).toLinearMap))
        (DirectSum.lof K I (fun x ↦ (U ⊗[K] A x) ⊗[K] B x) x w)) z =
      lTensorAssoc U
        (DirectSum.component K I (fun z ↦ C z ⊗[K] D z) z ∘ₗ f ∘ₗ
          DirectSum.lof K I (fun x ↦ A x ⊗[K] B x) x) w := by
  let lhs : (U ⊗[K] A x) ⊗[K] B x →ₗ[K] (U ⊗[K] C z) ⊗[K] D z :=
    DirectSum.component K I _ z ∘ₗ
      (DirectSum.lmap (fun z ↦ (TensorProduct.assoc K U (C z) (D z)).symm.toLinearMap) ∘ₗ
        (TensorProduct.directSumRight K K U (fun z ↦ C z ⊗[K] D z)).toLinearMap ∘ₗ
        LinearMap.lTensor U f ∘ₗ
        (TensorProduct.directSumRight K K U (fun x ↦ A x ⊗[K] B x)).symm.toLinearMap ∘ₗ
        DirectSum.lmap (fun x ↦ (TensorProduct.assoc K U (A x) (B x)).toLinearMap)) ∘ₗ
      DirectSum.lof K I (fun x ↦ (U ⊗[K] A x) ⊗[K] B x) x
  suffices lhs =
      lTensorAssoc U
        (DirectSum.component K I (fun z ↦ C z ⊗[K] D z) z ∘ₗ f ∘ₗ
          DirectSum.lof K I (fun x ↦ A x ⊗[K] B x) x) from
    DFunLike.congr_fun this w
  ext u a b
  simp [lhs, ← DirectSum.apply_eq_component]

private lemma stepLeft_lof_apply [DecidableEq I] (W : Type uV)
    [AddCommGroup W] [Module K W]
    {A B C D : I → Type uV}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (D i)]
    [∀ i, Module K (A i)] [∀ i, Module K (B i)]
    [∀ i, Module K (C i)] [∀ i, Module K (D i)]
    (f : (⨁ y : I, A y ⊗[K] B y) →ₗ[K] ⨁ p : I, C p ⊗[K] D p)
    (y p : I) (w : (A y ⊗[K] B y) ⊗[K] W) :
    (((TensorProduct.directSumLeft K K (fun p ↦ C p ⊗[K] D p) W).toLinearMap ∘ₗ
      LinearMap.rTensor W f ∘ₗ
      (TensorProduct.directSumLeft K K (fun y ↦ A y ⊗[K] B y) W).symm.toLinearMap)
        (DirectSum.lof K I (fun y ↦ (A y ⊗[K] B y) ⊗[K] W) y w)) p =
      LinearMap.rTensor W
        (DirectSum.component K I (fun p ↦ C p ⊗[K] D p) p ∘ₗ f ∘ₗ
          DirectSum.lof K I (fun y ↦ A y ⊗[K] B y) y) w := by
  let lhs : (A y ⊗[K] B y) ⊗[K] W →ₗ[K] (C p ⊗[K] D p) ⊗[K] W :=
    DirectSum.component K I _ p ∘ₗ
      ((TensorProduct.directSumLeft K K (fun p ↦ C p ⊗[K] D p) W).toLinearMap ∘ₗ
        LinearMap.rTensor W f ∘ₗ
        (TensorProduct.directSumLeft K K (fun y ↦ A y ⊗[K] B y) W).symm.toLinearMap) ∘ₗ
      DirectSum.lof K I (fun y ↦ (A y ⊗[K] B y) ⊗[K] W) y
  suffices lhs =
      LinearMap.rTensor W
        (DirectSum.component K I (fun p ↦ C p ⊗[K] D p) p ∘ₗ f ∘ₗ
          DirectSum.lof K I (fun y ↦ A y ⊗[K] B y) y) from
    DFunLike.congr_fun this w
  ext a b u
  simp [lhs, ← DirectSum.apply_eq_component]

end PentagonMaps

end PentagonModules

/-! ### Component form of the pentagon relation (Biedenharn--Elliott identity) -/

section ComponentForm

variable {K : Type uK} [CommRing K] {I : Type uI} [Fintype I]
  {V : I → I → I → Type uV} [∀ a b c, AddCommGroup (V a b c)] [∀ a b c, Module K (V a b c)]

variable (K) in
private lemma directSum_sum_lof [DecidableEq I] {M : I → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] (γ : ⨁ i : I, M i) :
    ∑ i : I, DirectSum.lof K I M i (γ i) = γ := by
  refine DirectSum.ext_component K fun j ↦ ?_
  rw [map_sum, Finset.sum_eq_single j]
  · exact DirectSum.component.lof_self K j (γ j)
  · intro i _ hij
    simp [DirectSum.component.of, hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma stepRight_apply [DecidableEq I] (U : Type uV)
    [AddCommGroup U] [Module K U]
    {A B C D : I → Type uV}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (D i)]
    [∀ i, Module K (A i)] [∀ i, Module K (B i)]
    [∀ i, Module K (C i)] [∀ i, Module K (D i)]
    (f : (⨁ x : I, A x ⊗[K] B x) →ₗ[K] ⨁ z : I, C z ⊗[K] D z)
    (γ : ⨁ x : I, (U ⊗[K] A x) ⊗[K] B x) (z : I) :
    ((DirectSum.lmap (fun z ↦ (TensorProduct.assoc K U (C z) (D z)).symm.toLinearMap) ∘ₗ
      (TensorProduct.directSumRight K K U (fun z ↦ C z ⊗[K] D z)).toLinearMap ∘ₗ
      LinearMap.lTensor U f ∘ₗ
      (TensorProduct.directSumRight K K U (fun x ↦ A x ⊗[K] B x)).symm.toLinearMap ∘ₗ
      DirectSum.lmap (fun x ↦ (TensorProduct.assoc K U (A x) (B x)).toLinearMap)) γ) z =
      ∑ x : I,
        lTensorAssoc U
          (DirectSum.component K I (fun z ↦ C z ⊗[K] D z) z ∘ₗ f ∘ₗ
            DirectSum.lof K I (fun x ↦ A x ⊗[K] B x) x) (γ x) := by
  conv_lhs => rw [← directSum_sum_lof K γ]
  rw [map_sum, DirectSum.apply_eq_component K, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ stepRight_lof_apply U f x z (γ x)

private lemma stepLeft_apply [DecidableEq I] (W : Type uV)
    [AddCommGroup W] [Module K W]
    {A B C D : I → Type uV}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (D i)]
    [∀ i, Module K (A i)] [∀ i, Module K (B i)]
    [∀ i, Module K (C i)] [∀ i, Module K (D i)]
    (f : (⨁ y : I, A y ⊗[K] B y) →ₗ[K] ⨁ p : I, C p ⊗[K] D p)
    (γ : ⨁ y : I, (A y ⊗[K] B y) ⊗[K] W) (p : I) :
    (((TensorProduct.directSumLeft K K (fun p ↦ C p ⊗[K] D p) W).toLinearMap ∘ₗ
      LinearMap.rTensor W f ∘ₗ
      (TensorProduct.directSumLeft K K (fun y ↦ A y ⊗[K] B y) W).symm.toLinearMap) γ) p =
      ∑ y : I,
        LinearMap.rTensor W
          (DirectSum.component K I (fun p ↦ C p ⊗[K] D p) p ∘ₗ f ∘ₗ
            DirectSum.lof K I (fun y ↦ A y ⊗[K] B y) y) (γ y) := by
  conv_lhs => rw [← directSum_sum_lof K γ]
  rw [map_sum, DirectSum.apply_eq_component K, map_sum]
  refine Finset.sum_congr rfl fun y _ ↦ stepLeft_lof_apply W f y p (γ y)

@[simp, grind =]
theorem pentagonStep12_apply (F : FlipFamily K V) (a b c d e : I)
    (α : PentagonMod1 K V a b c d e) (q : I × I) :
    pentagonStep12 F a b c d e α q =
      ∑ x : I, lTensorAssoc (V q.1 d e) (sixJComponent F a b c q.1 x q.2) (α (x, q.1)) := by
  classical
  dsimp only [pentagonStep12, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [directSumProdCurry_symm_apply, DirectSum.lmap_apply, stepRight_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [directSumProdSwapCurry_apply]
  rfl

@[simp, grind =]
theorem pentagonStep23_apply (F : FlipFamily K V) (a b c d e : I)
    (β : PentagonMod2 K V a b c d e) (q : I × I) :
    pentagonStep23 F a b c d e β q =
      ∑ y : I, LinearMap.rTensor (V b c q.1) (sixJComponent F a q.1 d e y q.2) (β (y, q.1)) := by
  classical
  dsimp only [pentagonStep23, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [directSumProdCurry_symm_apply, DirectSum.lmap_apply, stepLeft_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [directSumProdSwapCurry_apply]
  rfl

@[simp, grind =]
theorem pentagonStep34_apply (F : FlipFamily K V) (a b c d e : I)
    (γ : PentagonMod3 K V a b c d e) (r : I × I) :
    pentagonStep34 F a b c d e γ r =
      ∑ z : I, lTensorAssoc (V a r.1 e) (sixJComponent F b c d r.1 z r.2) (γ (z, r.1)) := by
  classical
  dsimp only [pentagonStep34, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [directSumProdCurry_symm_apply, DirectSum.lmap_apply, stepRight_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [directSumProdSwapCurry_apply]
  rfl

@[simp, grind =]
theorem pentagonStep15_apply (F : FlipFamily K V) (a b c d e : I)
    (α : PentagonMod1 K V a b c d e) (r : I × I) :
    pentagonStep15 F a b c d e α r =
      ∑ y : I, LinearMap.rTensor (V a b r.1) (sixJComponent F r.1 c d e y r.2) (α (r.1, y)) := by
  classical
  dsimp only [pentagonStep15, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [directSumProdCurry_symm_apply, DirectSum.lmap_apply, stepLeft_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [directSumProdCurry_apply]
  rfl

@[simp, grind =]
theorem pentagonStep54_apply (F : FlipFamily K V) (a b c d e : I)
    (η : PentagonMod5Swap K V a b c d e) (r : I × I) :
    pentagonStep54 F a b c d e η r =
      ∑ x : I, LinearMap.rTensor (V c d r.2) (sixJComponent F a b r.2 e x r.1) (η (x, r.2)) := by
  classical
  dsimp only [pentagonStep54, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [directSumProdSwapCurry_symm_apply, DirectSum.lmap_apply, stepLeft_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [directSumProdSwapCurry_apply]
  rfl

private lemma pentagonUpperPath_apply (F : FlipFamily K V) (a b c d e p q : I)
    (α : PentagonMod1 K V a b c d e) :
    ((pentagonStep34 F a b c d e ∘ₗ pentagonStep23 F a b c d e ∘ₗ pentagonStep12 F a b c d e) α)
        (p, q) =
      ∑ x : I, ∑ y : I,
        (∑ z : I,
          lTensorAssoc (V a p e) (sixJComponent F b c d p z q) ∘ₗ
            LinearMap.rTensor (V b c z) (sixJComponent F a z d e y p) ∘ₗ
            lTensorAssoc (V y d e) (sixJComponent F a b c y x z)) (α (x, y)) := by
  simp only [LinearMap.comp_apply, pentagonStep34_apply, pentagonStep23_apply, pentagonStep12_apply,
    map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext y
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma pentagonLowerPath_apply (F : FlipFamily K V) (a b c d e p q : I)
    (α : PentagonMod1 K V a b c d e) :
    ((pentagonStep54 F a b c d e ∘ₗ pentagonSwap23 K V a b c d e ∘ₗ pentagonStep15 F a b c d e) α)
        (p, q) =
      ∑ x : I, ∑ y : I,
        (LinearMap.rTensor (V c d q) (sixJComponent F a b q e x p) ∘ₗ
          swap23 (V x q e) (V c d q) (V a b x) ∘ₗ
          LinearMap.rTensor (V a b x) (sixJComponent F x c d e y q)) (α (x, y)) := by
  simp only [LinearMap.comp_apply, pentagonStep54_apply, pentagonSwap23_apply, pentagonStep15_apply,
    map_sum]

private lemma sum_prod_lof_apply [DecidableEq I] {M : I × I → Type*}
    [∀ r, AddCommGroup (M r)] [∀ r, Module K (M r)]
    {N : Type*} [AddCommGroup N] [Module K N]
    (G : ∀ x' y' : I, M (x', y') →ₗ[K] N) (x y : I) (v : M (x, y)) :
    ∑ x' : I, ∑ y' : I, G x' y' (DirectSum.lof K (I × I) M (x, y) v (x', y')) = G x y v := by
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'
      have hzero : DirectSum.lof K (I × I) M (x, y) v (x, y') = 0 := by
        simp [DirectSum.lof_eq_of, DirectSum.of_apply, Prod.ext_iff, hy'.symm]
      rw [hzero, map_zero]
    · intro hy
      exact absurd (Finset.mem_univ y) hy
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun y' _ ↦ ?_
    have hzero : DirectSum.lof K (I × I) M (x, y) v (x', y') = 0 := by
      simp [DirectSum.lof_eq_of, DirectSum.of_apply, Prod.ext_iff, hx'.symm]
    rw [hzero, map_zero]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Component form of the pentagon relation (operator Biedenharn--Elliott identity): if a
diagonal-flip family `F` satisfies `IsPentagonSolution F`, then for all colours
`a, b, c, d, e, x, y, p, q : I`, the `6j`-symbol components satisfy the summed three-step to
two-step operator identity from `(V y d e ⊗[K] V x c y) ⊗[K] V a b x` to
`(V a p e ⊗[K] V b q p) ⊗[K] V c d q`. -/
theorem sixJComponent_pentagon_eq {F : FlipFamily K V} (hF : IsPentagonSolution F)
    (a b c d e x y p q : I) :
    ∑ z : I,
      lTensorAssoc (V a p e) (sixJComponent F b c d p z q) ∘ₗ
        LinearMap.rTensor (V b c z) (sixJComponent F a z d e y p) ∘ₗ
        lTensorAssoc (V y d e) (sixJComponent F a b c y x z) =
      LinearMap.rTensor (V c d q) (sixJComponent F a b q e x p) ∘ₗ
        swap23 (V x q e) (V c d q) (V a b x) ∘ₗ
        LinearMap.rTensor (V a b x) (sixJComponent F x c d e y q) := by
  classical
  refine LinearMap.ext fun w ↦ ?_
  let M : I × I → Type uV := fun r ↦ (V r.2 d e ⊗[K] V r.1 c r.2) ⊗[K] V a b r.1
  let α : PentagonMod1 K V a b c d e := DirectSum.lof K (I × I) M (x, y) w
  have hα := congr_arg (fun L : PentagonMod1 K V a b c d e →ₗ[K] PentagonMod4 K V a b c d e ↦
    (L α) (p, q)) (hF a b c d e)
  dsimp only at hα
  rw [pentagonUpperPath_apply, pentagonLowerPath_apply] at hα
  dsimp only [α] at hα
  rw [sum_prod_lof_apply (M := M) (fun x' y' ↦ ∑ z : I,
      lTensorAssoc (V a p e) (sixJComponent F b c d p z q) ∘ₗ
        LinearMap.rTensor (V b c z) (sixJComponent F a z d e y' p) ∘ₗ
        lTensorAssoc (V y' d e) (sixJComponent F a b c y' x' z)),
    sum_prod_lof_apply (M := M) (fun x' y' ↦
      LinearMap.rTensor (V c d q) (sixJComponent F a b q e x' p) ∘ₗ
        swap23 (V x' q e) (V c d q) (V a b x') ∘ₗ
        LinearMap.rTensor (V a b x') (sixJComponent F x' c d e y' q))] at hα
  exact hα

/-- Converse of `sixJComponent_pentagon_eq`: if the `6j`-symbol components of `F` satisfy the
operator Biedenharn--Elliott identity for all `a, b, c, d, e, x, y, p, q : I`, then `F` is a
solution of the algebraic pentagon relation. -/
theorem isPentagonSolution_of_sixJComponent_eq {F : FlipFamily K V}
    (h : ∀ a b c d e x y p q : I,
      ∑ z : I,
        lTensorAssoc (V a p e) (sixJComponent F b c d p z q) ∘ₗ
          LinearMap.rTensor (V b c z) (sixJComponent F a z d e y p) ∘ₗ
          lTensorAssoc (V y d e) (sixJComponent F a b c y x z) =
        LinearMap.rTensor (V c d q) (sixJComponent F a b q e x p) ∘ₗ
          swap23 (V x q e) (V c d q) (V a b x) ∘ₗ
          LinearMap.rTensor (V a b x) (sixJComponent F x c d e y q)) :
    IsPentagonSolution F := by
  intro a b c d e
  refine LinearMap.ext fun α ↦ DFinsupp.ext fun ⟨p, q⟩ ↦ ?_
  rw [pentagonUpperPath_apply, pentagonLowerPath_apply]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [h a b c d e x y p q]

/-- Equivalence between the algebraic direct-sum pentagon relation `IsPentagonSolution F` and the
component (`6j`-symbol / Biedenharn--Elliott) operator identity over a finite colour set `I`. -/
theorem isPentagonSolution_iff_sixJComponent_eq (F : FlipFamily K V) :
    IsPentagonSolution F ↔
      ∀ a b c d e x y p q : I,
        ∑ z : I,
          lTensorAssoc (V a p e) (sixJComponent F b c d p z q) ∘ₗ
            LinearMap.rTensor (V b c z) (sixJComponent F a z d e y p) ∘ₗ
            lTensorAssoc (V y d e) (sixJComponent F a b c y x z) =
          LinearMap.rTensor (V c d q) (sixJComponent F a b q e x p) ∘ₗ
            swap23 (V x q e) (V c d q) (V a b x) ∘ₗ
            LinearMap.rTensor (V a b x) (sixJComponent F x c d e y q) :=
  ⟨sixJComponent_pentagon_eq, isPentagonSolution_of_sixJComponent_eq⟩

end ComponentForm

/-! ### Non-vacuity benchmark on non-commutative finite monoids -/

section NonVacuity

private def monoidAssociatorFlip (K : Type uK) [CommRing K] (M : Type uI) [Monoid M] [Fintype M] :
    FlipFamily K (fun _ _ _ : M ↦ K) := by
  classical
  exact flipFamilyOfComponents fun a b c d x y ↦
    if x = a * b ∧ y = b * c ∧ a * b * c = d then LinearMap.id else 0

private lemma swap23_ring_self {K : Type uK} [CommRing K] :
    swap23 (K := K) K K K = LinearMap.id := by
  ext
  simp

private lemma lTensorAssoc_ite_id {K : Type uK} [CommRing K] (P : Prop) [Decidable P] :
    lTensorAssoc K (if P then (LinearMap.id : K ⊗[K] K →ₗ[K] K ⊗[K] K) else 0) =
      if P then LinearMap.id else 0 := by
  split_ifs <;> simp

private lemma rTensor_ite_id {K : Type uK} [CommRing K] (P : Prop) [Decidable P] :
    LinearMap.rTensor K (if P then (LinearMap.id : K ⊗[K] K →ₗ[K] K ⊗[K] K) else 0) =
      if P then LinearMap.id else 0 := by
  split_ifs <;> simp

private lemma ite_id_comp {K : Type uK} [CommRing K] {M : Type*} [AddCommGroup M] [Module K M]
    (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (LinearMap.id : M →ₗ[K] M) else 0) ∘ₗ (if Q then LinearMap.id else 0) =
      if P ∧ Q then LinearMap.id else 0 := by
  split_ifs <;> simp_all

private theorem isPentagonSolution_monoidAssociatorFlip (K : Type uK) [CommRing K]
    (M : Type uI) [Monoid M] [Fintype M] :
    IsPentagonSolution (monoidAssociatorFlip K M) := by
  classical
  refine isPentagonSolution_of_sixJComponent_eq fun a b c d e x y p q ↦ ?_
  dsimp only [monoidAssociatorFlip]
  simp only [sixJComponent_flipFamilyOfComponents, swap23_ring_self, LinearMap.id_comp,
    lTensorAssoc_ite_id, rTensor_ite_id, ite_id_comp]
  rw [Finset.sum_eq_single (b * c)]
  · split_ifs with hL hR hR
    · rfl
    · exfalso
      rcases hL with ⟨⟨-, rfl, rfl⟩, ⟨-, -, rfl⟩, ⟨rfl, -, rfl⟩⟩
      exact hR ⟨⟨rfl, by simp [mul_assoc], by simp [mul_assoc]⟩,
        ⟨rfl, rfl, by simp [mul_assoc]⟩⟩
    · exfalso
      rcases hR with ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, -⟩⟩
      exact hL ⟨⟨rfl, rfl, by simp [mul_assoc]⟩,
        ⟨by simp [mul_assoc], by simp [mul_assoc], by simp [mul_assoc]⟩,
        ⟨rfl, rfl, rfl⟩⟩
    · rfl
  · intro z _ hz
    refine ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2.1 hz
  · intro hbc
    exact absurd (Finset.mem_univ (b * c)) hbc

private theorem noncomm_pentagon_witness :
    let _ : Fintype (Function.End (Fin 2)) := inferInstanceAs (Fintype (Fin 2 → Fin 2))
    ∃ F : FlipFamily ℤ (fun _ _ _ : Function.End (Fin 2) ↦ ℤ),
      F ≠ 0 ∧ IsPentagonSolution F ∧
      ∃ σ τ : Function.End (Fin 2), σ * τ ≠ τ * σ := by
  let _ : Fintype (Function.End (Fin 2)) := inferInstanceAs (Fintype (Fin 2 → Fin 2))
  refine ⟨monoidAssociatorFlip ℤ (Function.End (Fin 2)), ?_,
    isPentagonSolution_monoidAssociatorFlip ℤ (Function.End (Fin 2)), ?_⟩
  · intro h0
    have h1 := DFunLike.congr_fun
      (congr_arg (fun G ↦ sixJComponent G (1 : Function.End (Fin 2)) 1 1 1 1 1) h0)
      ((1 : ℤ) ⊗ₜ[ℤ] 1)
    simp only [monoidAssociatorFlip, sixJComponent_flipFamilyOfComponents, mul_one, and_self,
      ↓reduceIte, LinearMap.id_apply, sixJComponent_zero, LinearMap.zero_apply] at h1
    have h2 : (1 : ℤ) = 0 := by
      simpa using congr_arg (TensorProduct.lid ℤ ℤ) h1
    omega
  · let σ : Function.End (Fin 2) := fun _ ↦ 0
    let τ : Function.End (Fin 2) := fun i ↦ 1 - i
    refine ⟨σ, τ, fun h ↦ ?_⟩
    have h0 : (σ * τ) 0 = (τ * σ) 0 := congr_fun h 0
    exact absurd h0 (by decide)

end NonVacuity

end Papers.arxiv_2402_16682
