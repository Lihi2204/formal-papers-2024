module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni Järvinen, Sándor Radeleczki, "The
   structure of rough sets defined by reflexive relations", arXiv:2412.10863,
   https://arxiv.org/abs/2412.10863, DOI: https://doi.org/10.1016/j.ijar.2025.109471. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Relational Neighborhoods, Rough Approximations, and Approximation Complete Lattices

This module formalizes the first half of Section 2 of Jouni Järvinen and Sándor Radeleczki,
*The structure of rough sets defined by reflexive relations* (`arXiv:2412.10863`), developing
relational neighborhoods, lower and upper approximation operators for an arbitrary binary relation
and its inverse, Galois connections, complement duality, reflexive properties, the complete
lattices of lower and upper approximations, and the order isomorphisms linking them.

## Main declarations

- `RoughSet.relNbh`, `RoughSet.lowerApprox`, `RoughSet.upperApprox`: relational neighborhood
  `R(x)`, lower approximation `X^\DOWN`, and upper approximation `X^\UP` (with `flip R` giving
  `\breve{R}`, `X^\Down`, and `X^\Up`), together with union/singleton formulas
  `RoughSet.upperApprox_eq_biUnion_relNbh_flip`, `RoughSet.upperApprox_flip_eq_biUnion_relNbh`,
  `RoughSet.upperApprox_singleton`, and `RoughSet.upperApprox_flip_singleton`.
- `RoughSet.galoisConnection_upperApprox_lowerApprox_flip` and
  `RoughSet.galoisConnection_upperApprox_flip_lowerApprox`: the Galois connections
  `(^\UP, ^\Down)` and `(^\Up, ^\DOWN)` on `Set U`, yielding `(GC1)`–`(GC6)`, complement duality
  (`RoughSet.upperApprox_compl`, `RoughSet.lowerApprox_compl`), and reflexive properties
  `(Ref1)`–`(Ref2)` under `[Std.Refl R]`.
- `RoughSet.LowerApproxSet`, `RoughSet.UpperApproxSet`: complete lattices of all lower and upper
  approximations (`\wp(U)^\DOWN` and `\wp(U)^\UP`), equipped with `SetLike`, `ofSet` constructors,
  explicit `CompleteLattice` operations, and Cartesian product formulas.
- `RoughSet.upperApproxSetOrderIsoLowerApproxSetFlip`,
  `RoughSet.upperApproxSetFlipOrderIsoLowerApproxSet`,
  `RoughSet.upperApproxSetOrderIsoDualLowerApproxSet`,
  `RoughSet.upperApproxSetOrderIsoDualUpperApproxSetFlip`, and
  `RoughSet.lowerApproxSetFlipOrderIsoDualUpperApproxSetFlip`: the order isomorphisms `(GC7)`
  and their dualized chain.

## Source correspondence

- `main.tex`, Section 2 (`\label{Sec:BasicDefinitions}`,
  lines 205–337):
  - Neighborhoods & approximations (lines 213–226): `RoughSet.relNbh`, `RoughSet.relNbh_def`,
    `RoughSet.mem_relNbh`, `RoughSet.lowerApprox`, `RoughSet.lowerApprox_def`,
    `RoughSet.mem_lowerApprox`, `RoughSet.upperApprox`, `RoughSet.upperApprox_def`,
    `RoughSet.mem_upperApprox`.
  - Union & singleton formulas (lines 227–231): `RoughSet.upperApprox_eq_biUnion_relNbh_flip`,
    `RoughSet.upperApprox_flip_eq_biUnion_relNbh`, `RoughSet.upperApprox_singleton`,
    `RoughSet.upperApprox_flip_singleton`, `RoughSet.UpperApproxSet.ofSet_eq_biSup`,
    `RoughSet.UpperApproxSet.ofSet_flip_eq_biSup`,
    `RoughSet.UpperApproxSet.eq_biSup_ofSet_singleton`.
  - Galois connections (lines 248–251):
    `RoughSet.galoisConnection_upperApprox_lowerApprox_flip`,
    `RoughSet.galoisConnection_upperApprox_flip_lowerApprox`.
  - `(GC1)` (lines 254–255): `RoughSet.upperApprox_empty`, `RoughSet.lowerApprox_univ`.
  - `(GC2)` (lines 256–257): `RoughSet.upperApprox_lowerApprox_flip_subset`,
    `RoughSet.subset_lowerApprox_flip_upperApprox`, `RoughSet.upperApprox_flip_lowerApprox_subset`,
    `RoughSet.subset_lowerApprox_upperApprox_flip`.
  - `(GC3)` (lines 258–260): `RoughSet.lowerApprox_mono`, `RoughSet.upperApprox_mono`.
  - `(GC4)` (lines 261–264): `RoughSet.upperApprox_sUnion`, `RoughSet.upperApprox_iUnion`,
    `RoughSet.upperApprox_union`.
  - `(GC5)` (lines 265–268): `RoughSet.lowerApprox_sInter`, `RoughSet.lowerApprox_iInter`,
    `RoughSet.lowerApprox_inter`.
  - `(GC6)` (lines 269–272): `RoughSet.upperApprox_lowerApprox_flip_upperApprox`,
    `RoughSet.lowerApprox_flip_upperApprox_lowerApprox_flip`,
    `RoughSet.upperApprox_flip_lowerApprox_upperApprox_flip`,
    `RoughSet.lowerApprox_upperApprox_flip_lowerApprox`.
  - `(GC7)` (lines 273–275): `RoughSet.upperApproxSetOrderIsoLowerApproxSetFlip`,
    `RoughSet.upperApproxSetFlipOrderIsoLowerApproxSet`.
  - Eq `(2.1)` (`\label{eq:dual}`, lines 279–284): `RoughSet.upperApprox_compl`,
    `RoughSet.lowerApprox_compl`.
  - Eq `(2.2)` (`\label{eq:isomorphisms}`, lines 286–292):
    `RoughSet.upperApproxSetOrderIsoDualLowerApproxSet`,
    `RoughSet.upperApproxSetOrderIsoDualUpperApproxSetFlip`,
    `RoughSet.lowerApproxSetFlipOrderIsoDualUpperApproxSetFlip`.
  - `(Ref1)`–`(Ref2)` (lines 293–300): `RoughSet.refl_flip`, `RoughSet.mem_relNbh_self`,
    `RoughSet.mem_relNbh_flip_self`, `RoughSet.lowerApprox_empty_of_refl`,
    `RoughSet.lowerApprox_flip_empty_of_refl`, `RoughSet.upperApprox_univ_of_refl`,
    `RoughSet.upperApprox_flip_univ_of_refl`, `RoughSet.lowerApprox_subset_of_refl`,
    `RoughSet.lowerApprox_flip_subset_of_refl`, `RoughSet.subset_upperApprox_of_refl`,
    `RoughSet.subset_upperApprox_flip_of_refl`.
  - Complete lattices `\wp(U)^\DOWN` and `\wp(U)^\UP` and product formulas
    `\label{Eq:Meet}`, `\label{Eq:Join}` (lines 233–237, 302–336):
    `RoughSet.LowerApproxSet`, `RoughSet.UpperApproxSet`, `RoughSet.coe_prod_iInf_fst`,
    `RoughSet.coe_prod_iInf_snd`, `RoughSet.coe_prod_iSup_fst`, `RoughSet.coe_prod_iSup_snd`.
-/

@[expose] public section

open Function OrderDual Set

namespace Papers.arxiv_2412_10863

namespace RoughSet

section NeighborhoodsAndApproximations

variable {U : Type*}

/-- The `R`-neighborhood `R(x) = {y | R x y}` of an element `x : U`. Note that `relNbh (flip R) x`
is the inverse neighborhood `\breve{R}(x)`. -/
def relNbh (R : U → U → Prop) (x : U) : Set U :=
  {y : U | R x y}

/-- Definitional unfolding of `RoughSet.relNbh`. -/
theorem relNbh_def (R : U → U → Prop) (x : U) : relNbh R x = {y : U | R x y} :=
  rfl

/-- Membership characterization for `RoughSet.relNbh`: `y ∈ relNbh R x ↔ R x y`. -/
@[simp, grind =]
theorem mem_relNbh {R : U → U → Prop} {x y : U} : y ∈ relNbh R x ↔ R x y :=
  Iff.rfl

/-- The `R`-lower approximation `X^\DOWN = {x | R(x) ⊆ X}` of `X : Set U`. Note that
`lowerApprox (flip R) X` is the inverse lower approximation `X^\Down`. -/
def lowerApprox (R : U → U → Prop) (X : Set U) : Set U :=
  {x : U | relNbh R x ⊆ X}

/-- Definitional unfolding of `RoughSet.lowerApprox`. -/
theorem lowerApprox_def (R : U → U → Prop) (X : Set U) :
    lowerApprox R X = {x : U | relNbh R x ⊆ X} :=
  rfl

/-- Membership characterization for `RoughSet.lowerApprox`: `x ∈ lowerApprox R X ↔ relNbh R x ⊆ X`.
-/
@[simp, grind =]
theorem mem_lowerApprox {R : U → U → Prop} {X : Set U} {x : U} :
    x ∈ lowerApprox R X ↔ relNbh R x ⊆ X :=
  Iff.rfl

/-- The `R`-upper approximation `X^\UP = {x | (R(x) ∩ X).Nonempty}` of `X : Set U`. Note that
`upperApprox (flip R) X` is the inverse upper approximation `X^\Up`. -/
def upperApprox (R : U → U → Prop) (X : Set U) : Set U :=
  {x : U | (relNbh R x ∩ X).Nonempty}

/-- Definitional unfolding of `RoughSet.upperApprox`. -/
theorem upperApprox_def (R : U → U → Prop) (X : Set U) :
    upperApprox R X = {x : U | (relNbh R x ∩ X).Nonempty} :=
  rfl

/-- Membership characterization for `RoughSet.upperApprox`:
`x ∈ upperApprox R X ↔ (relNbh R x ∩ X).Nonempty`. -/
@[simp, grind =]
theorem mem_upperApprox {R : U → U → Prop} {X : Set U} {x : U} :
    x ∈ upperApprox R X ↔ (relNbh R x ∩ X).Nonempty :=
  Iff.rfl

/-- The `R`-upper approximation of `X` is the union of inverse neighborhoods `\breve{R}(x)` for
`x ∈ X`. -/
theorem upperApprox_eq_biUnion_relNbh_flip (R : U → U → Prop) (X : Set U) :
    upperApprox R X = ⋃ x ∈ X, relNbh (flip R) x := by
  ext y
  simp only [mem_upperApprox, Set.Nonempty, mem_inter_iff, mem_relNbh, mem_iUnion, exists_prop]
  exact ⟨fun ⟨x, hyx, hxX⟩ ↦ ⟨x, hxX, hyx⟩, fun ⟨x, hxX, hyx⟩ ↦ ⟨x, hyx, hxX⟩⟩

/-- The `\breve{R}`-upper approximation of `X` is the union of `R`-neighborhoods `R(x)` for
`x ∈ X`. -/
theorem upperApprox_flip_eq_biUnion_relNbh (R : U → U → Prop) (X : Set U) :
    upperApprox (flip R) X = ⋃ x ∈ X, relNbh R x :=
  upperApprox_eq_biUnion_relNbh_flip (flip R) X

/-- The `R`-upper approximation of `{x}` is the inverse neighborhood `\breve{R}(x)`. -/
@[simp, grind =]
theorem upperApprox_singleton (R : U → U → Prop) (x : U) :
    upperApprox R {x} = relNbh (flip R) x := by
  rw [upperApprox_eq_biUnion_relNbh_flip, biUnion_singleton]

/-- The `\breve{R}`-upper approximation of `{x}` is the neighborhood `R(x)`.
Not tagged `@[simp]` since `upperApprox_singleton` together with `Function.flip_flip`
already simplifies the left-hand side to `relNbh R x`. -/
@[grind =]
theorem upperApprox_flip_singleton (R : U → U → Prop) (x : U) :
    upperApprox (flip R) {x} = relNbh R x :=
  upperApprox_singleton (flip R) x

end NeighborhoodsAndApproximations

section GaloisConnectionsAndDuality

variable {U : Type*}

/-- For any binary relation `R`, `(upperApprox R, lowerApprox (flip R))` forms a Galois
connection on `Set U`. -/
theorem galoisConnection_upperApprox_lowerApprox_flip (R : U → U → Prop) :
    GaloisConnection (upperApprox R) (lowerApprox (flip R)) := by
  intro X Y
  constructor
  · intro h x hx y hyx
    exact h ⟨x, hyx, hx⟩
  · rintro h x ⟨y, hxy, hyX⟩
    exact h hyX hxy

/-- For any binary relation `R`, `(upperApprox (flip R), lowerApprox R)` forms a Galois
connection on `Set U`. -/
theorem galoisConnection_upperApprox_flip_lowerApprox (R : U → U → Prop) :
    GaloisConnection (upperApprox (flip R)) (lowerApprox R) :=
  galoisConnection_upperApprox_lowerApprox_flip (flip R)

/-- The `R`-upper approximation of the empty set is empty. -/
@[simp, grind =]
theorem upperApprox_empty (R : U → U → Prop) : upperApprox R ∅ = ∅ :=
  (galoisConnection_upperApprox_lowerApprox_flip R).l_bot

/-- The `R`-lower approximation of `Set.univ` is `Set.univ`. -/
@[simp, grind =]
theorem lowerApprox_univ (R : U → U → Prop) : lowerApprox R univ = univ :=
  (galoisConnection_upperApprox_flip_lowerApprox R).u_top

/-- `(X^\Down)^\UP ⊆ X` for any binary relation `R`. -/
theorem upperApprox_lowerApprox_flip_subset (R : U → U → Prop) (X : Set U) :
    upperApprox R (lowerApprox (flip R) X) ⊆ X :=
  (galoisConnection_upperApprox_lowerApprox_flip R).l_u_le X

/-- `X ⊆ (X^\UP)^\Down` for any binary relation `R`. -/
theorem subset_lowerApprox_flip_upperApprox (R : U → U → Prop) (X : Set U) :
    X ⊆ lowerApprox (flip R) (upperApprox R X) :=
  (galoisConnection_upperApprox_lowerApprox_flip R).le_u_l X

/-- `(X^\DOWN)^\Up ⊆ X` for any binary relation `R`. -/
theorem upperApprox_flip_lowerApprox_subset (R : U → U → Prop) (X : Set U) :
    upperApprox (flip R) (lowerApprox R X) ⊆ X :=
  (galoisConnection_upperApprox_flip_lowerApprox R).l_u_le X

/-- `X ⊆ (X^\Up)^\DOWN` for any binary relation `R`. -/
theorem subset_lowerApprox_upperApprox_flip (R : U → U → Prop) (X : Set U) :
    X ⊆ lowerApprox R (upperApprox (flip R) X) :=
  (galoisConnection_upperApprox_flip_lowerApprox R).le_u_l X

/-- `lowerApprox R` is monotone for any binary relation `R`. -/
theorem lowerApprox_mono (R : U → U → Prop) : Monotone (lowerApprox R) :=
  (galoisConnection_upperApprox_flip_lowerApprox R).monotone_u

/-- `upperApprox R` is monotone for any binary relation `R`. -/
theorem upperApprox_mono (R : U → U → Prop) : Monotone (upperApprox R) :=
  (galoisConnection_upperApprox_lowerApprox_flip R).monotone_l

/-- `upperApprox R` distributes over arbitrary set unions `⋃₀ H`. -/
theorem upperApprox_sUnion (R : U → U → Prop) (H : Set (Set U)) :
    upperApprox R (⋃₀ H) = ⋃ X ∈ H, upperApprox R X :=
  (galoisConnection_upperApprox_lowerApprox_flip R).l_sSup

/-- `upperApprox R` distributes over indexed unions `⋃ i, f i`. -/
theorem upperApprox_iUnion (R : U → U → Prop) {ι : Sort*} (f : ι → Set U) :
    upperApprox R (⋃ i, f i) = ⋃ i, upperApprox R (f i) :=
  (galoisConnection_upperApprox_lowerApprox_flip R).l_iSup

/-- `upperApprox R` distributes over binary unions `X ∪ Y`. -/
theorem upperApprox_union (R : U → U → Prop) (X Y : Set U) :
    upperApprox R (X ∪ Y) = upperApprox R X ∪ upperApprox R Y :=
  (galoisConnection_upperApprox_lowerApprox_flip R).l_sup

/-- `lowerApprox R` distributes over arbitrary set intersections `⋂₀ H`. -/
theorem lowerApprox_sInter (R : U → U → Prop) (H : Set (Set U)) :
    lowerApprox R (⋂₀ H) = ⋂ X ∈ H, lowerApprox R X :=
  (galoisConnection_upperApprox_flip_lowerApprox R).u_sInf

/-- `lowerApprox R` distributes over indexed intersections `⋂ i, f i`. -/
theorem lowerApprox_iInter (R : U → U → Prop) {ι : Sort*} (f : ι → Set U) :
    lowerApprox R (⋂ i, f i) = ⋂ i, lowerApprox R (f i) :=
  (galoisConnection_upperApprox_flip_lowerApprox R).u_iInf

/-- `lowerApprox R` distributes over binary intersections `X ∩ Y`. -/
theorem lowerApprox_inter (R : U → U → Prop) (X Y : Set U) :
    lowerApprox R (X ∩ Y) = lowerApprox R X ∩ lowerApprox R Y :=
  (galoisConnection_upperApprox_flip_lowerApprox R).u_inf

/-- `((X^\UP)^\Down)^\UP = X^\UP`. -/
@[simp, grind =]
theorem upperApprox_lowerApprox_flip_upperApprox (R : U → U → Prop) (X : Set U) :
    upperApprox R (lowerApprox (flip R) (upperApprox R X)) = upperApprox R X :=
  (galoisConnection_upperApprox_lowerApprox_flip R).l_u_l_eq_l X

/-- `((X^\Down)^\UP)^\Down = X^\Down`. -/
@[simp, grind =]
theorem lowerApprox_flip_upperApprox_lowerApprox_flip (R : U → U → Prop) (X : Set U) :
    lowerApprox (flip R) (upperApprox R (lowerApprox (flip R) X)) = lowerApprox (flip R) X :=
  (galoisConnection_upperApprox_lowerApprox_flip R).u_l_u_eq_u X

/-- `((X^\Up)^\DOWN)^\Up = X^\Up`. -/
@[simp, grind =]
theorem upperApprox_flip_lowerApprox_upperApprox_flip (R : U → U → Prop) (X : Set U) :
    upperApprox (flip R) (lowerApprox R (upperApprox (flip R) X)) = upperApprox (flip R) X :=
  (galoisConnection_upperApprox_flip_lowerApprox R).l_u_l_eq_l X

/-- `((X^\DOWN)^\Up)^\DOWN = X^\DOWN`. -/
@[simp, grind =]
theorem lowerApprox_upperApprox_flip_lowerApprox (R : U → U → Prop) (X : Set U) :
    lowerApprox R (upperApprox (flip R) (lowerApprox R X)) = lowerApprox R X :=
  (galoisConnection_upperApprox_flip_lowerApprox R).u_l_u_eq_u X

/-- Complement duality `(Xᶜ)^\UP = (X^\DOWN)ᶜ` for any binary relation `R`. -/
@[simp, grind =]
theorem upperApprox_compl (R : U → U → Prop) (X : Set U) :
    upperApprox R Xᶜ = (lowerApprox R X)ᶜ := by
  ext x
  simp [Set.Nonempty, subset_def]

/-- Complement duality `(X^\DOWN)`/`(X^\UP)`: `(Xᶜ)^\DOWN = (X^\UP)ᶜ` for any binary relation
`R`. -/
@[simp, grind =]
theorem lowerApprox_compl (R : U → U → Prop) (X : Set U) :
    lowerApprox R Xᶜ = (upperApprox R X)ᶜ := by
  ext x
  simp [Set.Nonempty, subset_def]

section Reflexive

/-- If `R` is reflexive, then its inverse `flip R` is also reflexive. -/
lemma refl_flip {R : U → U → Prop} [Std.Refl R] : Std.Refl (flip R) where
  refl x := refl_of R x

/-- For a reflexive relation `R`, every `x : U` belongs to `relNbh R x`. -/
theorem mem_relNbh_self (R : U → U → Prop) [Std.Refl R] (x : U) : x ∈ relNbh R x :=
  refl_of R x

/-- For a reflexive relation `R`, every `x : U` belongs to `relNbh (flip R) x`. -/
theorem mem_relNbh_flip_self (R : U → U → Prop) [Std.Refl R] (x : U) : x ∈ relNbh (flip R) x :=
  refl_of R x

/-- For a reflexive relation `R`, `∅^\DOWN = ∅`. -/
@[simp, grind =]
theorem lowerApprox_empty_of_refl (R : U → U → Prop) [Std.Refl R] : lowerApprox R ∅ = ∅ := by
  ext x
  simp only [mem_lowerApprox, subset_empty_iff, mem_empty_iff_false, iff_false]
  intro h
  have hx : x ∈ relNbh R x := mem_relNbh_self R x
  rw [h] at hx
  exact hx

/-- For a reflexive relation `R`, `∅^\Down = ∅`. -/
@[simp, grind =]
theorem lowerApprox_flip_empty_of_refl (R : U → U → Prop) [Std.Refl R] :
    lowerApprox (flip R) ∅ = ∅ := by
  have := refl_flip (R := R)
  exact lowerApprox_empty_of_refl (flip R)

/-- For a reflexive relation `R`, `U^\UP = U`. -/
@[simp, grind =]
theorem upperApprox_univ_of_refl (R : U → U → Prop) [Std.Refl R] : upperApprox R univ = univ := by
  ext x
  simp only [mem_upperApprox, inter_univ, mem_univ, iff_true]
  exact ⟨x, mem_relNbh_self R x⟩

/-- For a reflexive relation `R`, `U^\Up = U`. -/
@[simp, grind =]
theorem upperApprox_flip_univ_of_refl (R : U → U → Prop) [Std.Refl R] :
    upperApprox (flip R) univ = univ := by
  have := refl_flip (R := R)
  exact upperApprox_univ_of_refl (flip R)

/-- For a reflexive relation `R`, `X^\DOWN ⊆ X` for every `X : Set U`. -/
theorem lowerApprox_subset_of_refl (R : U → U → Prop) [Std.Refl R] (X : Set U) :
    lowerApprox R X ⊆ X :=
  fun x hx ↦ hx (mem_relNbh_self R x)

/-- For a reflexive relation `R`, `X^\Down ⊆ X` for every `X : Set U`. -/
theorem lowerApprox_flip_subset_of_refl (R : U → U → Prop) [Std.Refl R] (X : Set U) :
    lowerApprox (flip R) X ⊆ X := by
  have := refl_flip (R := R)
  exact lowerApprox_subset_of_refl (flip R) X

/-- For a reflexive relation `R`, `X ⊆ X^\UP` for every `X : Set U`. -/
theorem subset_upperApprox_of_refl (R : U → U → Prop) [Std.Refl R] (X : Set U) :
    X ⊆ upperApprox R X :=
  fun x hx ↦ ⟨x, mem_relNbh_self R x, hx⟩

/-- For a reflexive relation `R`, `X ⊆ X^\Up` for every `X : Set U`. -/
theorem subset_upperApprox_flip_of_refl (R : U → U → Prop) [Std.Refl R] (X : Set U) :
    X ⊆ upperApprox (flip R) X := by
  have := refl_flip (R := R)
  exact subset_upperApprox_of_refl (flip R) X

end Reflexive

end GaloisConnectionsAndDuality

section ApproximationCompleteLattices

variable {U : Type*}

/-- The family `\wp(U)^\DOWN = {X^\DOWN | X ⊆ U}` of all `R`-lower approximations.
Note that `\wp(U)^\Down` is `LowerApproxSet (flip R)`. -/
@[ext]
structure LowerApproxSet (R : U → U → Prop) where
  /-- The underlying subset of `U`. -/
  carrier : Set U
  /-- Witness that `carrier` is the `R`-lower approximation of some subset of `U`. -/
  exists_lowerApprox : ∃ X : Set U, lowerApprox R X = carrier

namespace LowerApproxSet

variable {R : U → U → Prop}

/-- `SetLike` instance viewing `LowerApproxSet R` as subsets of `U`. -/
instance : SetLike (LowerApproxSet R) U where
  coe := carrier
  coe_injective _ _ h := LowerApproxSet.ext h

/-- Partial order on `LowerApproxSet R` induced by set inclusion. -/
instance : PartialOrder (LowerApproxSet R) :=
  .ofSetLike (LowerApproxSet R)

@[simp]
theorem mem_carrier {A : LowerApproxSet R} {x : U} : x ∈ A.carrier ↔ x ∈ (A : Set U) :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_mk (s : Set U) (hs : ∃ X : Set U, lowerApprox R X = s) :
    ((⟨s, hs⟩ : LowerApproxSet R) : Set U) = s :=
  rfl

/-- Order on `LowerApproxSet R` coincides with subset inclusion of underlying sets. -/
theorem le_iff_subset {A B : LowerApproxSet R} : A ≤ B ↔ (A : Set U) ⊆ B :=
  SetLike.coe_subset_coe.symm

/-- Construct the element `X^\DOWN` of `LowerApproxSet R` from any `X : Set U`. -/
def ofSet (R : U → U → Prop) (X : Set U) : LowerApproxSet R :=
  ⟨lowerApprox R X, X, rfl⟩

@[simp, grind =]
theorem coe_ofSet (R : U → U → Prop) (X : Set U) : (ofSet R X : Set U) = lowerApprox R X :=
  rfl

/-- Every `A : LowerApproxSet R` satisfies `(A^\Up)^\DOWN = A`. -/
theorem lowerApprox_upperApprox_flip_coe (A : LowerApproxSet R) :
    lowerApprox R (upperApprox (flip R) (A : Set U)) = A := by
  rcases A with ⟨s, X, rfl⟩
  exact lowerApprox_upperApprox_flip_lowerApprox R X

@[simp]
theorem ofSet_upperApprox_flip_coe (A : LowerApproxSet R) :
    ofSet R (upperApprox (flip R) (A : Set U)) = A :=
  SetLike.coe_injective (lowerApprox_upperApprox_flip_coe A)

/-- Default inhabited element `ofSet R ∅` of `LowerApproxSet R`. -/
instance : Inhabited (LowerApproxSet R) :=
  ⟨ofSet R ∅⟩

/-- `LowerApproxSet R` (`\wp(U)^\DOWN`) is a complete lattice with set-theoretic meets and
closed joins. -/
instance : CompleteLattice (LowerApproxSet R) where
  inf A B := ⟨(A : Set U) ∩ B, by
    rcases A with ⟨_, X, rfl⟩
    rcases B with ⟨_, Y, rfl⟩
    exact ⟨X ∩ Y, lowerApprox_inter R X Y⟩⟩
  inf_le_left _ _ _ h := h.1
  inf_le_right _ _ _ h := h.2
  le_inf _ _ _ hCA hCB _ hx := ⟨hCA hx, hCB hx⟩
  sup A B := ofSet R (upperApprox (flip R) ((A : Set U) ∪ B))
  le_sup_left _ _ := subset_union_left.trans (subset_lowerApprox_upperApprox_flip R _)
  le_sup_right _ _ := subset_union_right.trans (subset_lowerApprox_upperApprox_flip R _)
  sup_le A B C hAC hBC := by
    rw [le_iff_subset]
    calc
      lowerApprox R (upperApprox (flip R) ((A : Set U) ∪ B))
          ⊆ lowerApprox R (upperApprox (flip R) (C : Set U)) :=
        lowerApprox_mono R (upperApprox_mono (flip R) (union_subset hAC hBC))
      _ = C := lowerApprox_upperApprox_flip_coe C
  top := ⟨univ, univ, lowerApprox_univ R⟩
  le_top _ := subset_univ _
  bot := ofSet R ∅
  bot_le A := by
    rw [le_iff_subset]
    rcases A with ⟨_, X, rfl⟩
    exact lowerApprox_mono R (empty_subset X)
  sSup S := ofSet R (upperApprox (flip R) (⋃ A ∈ S, (A : Set U)))
  isLUB_sSup S := by
    refine ⟨fun A hA ↦ ?_, fun C hC ↦ ?_⟩
    · rw [le_iff_subset]
      exact (subset_biUnion_of_mem hA).trans (subset_lowerApprox_upperApprox_flip R _)
    · rw [le_iff_subset]
      calc
        lowerApprox R (upperApprox (flip R) (⋃ A ∈ S, (A : Set U)))
            ⊆ lowerApprox R (upperApprox (flip R) (C : Set U)) :=
          lowerApprox_mono R (upperApprox_mono (flip R) (iUnion₂_subset hC))
        _ = C := lowerApprox_upperApprox_flip_coe C
  sInf S := ⟨⋂ A ∈ S, (A : Set U), by
    refine ⟨⋂ A ∈ S, upperApprox (flip R) (A : Set U), ?_⟩
    rw [← sInter_image, lowerApprox_sInter]
    ext y
    simp only [mem_iInter, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun A _ ↦ ?_
    rw [lowerApprox_upperApprox_flip_coe A]⟩
  isGLB_sInf _ := ⟨fun _ hA _ hx ↦ mem_iInter₂.mp hx _ hA, fun _ hA _ hx ↦ mem_iInter₂.mpr
    fun B hB ↦ hA hB hx⟩

@[simp, norm_cast]
theorem coe_sInf (S : Set (LowerApproxSet R)) :
    ((sInf S : LowerApproxSet R) : Set U) = ⋂ A ∈ S, (A : Set U) :=
  rfl

@[simp, norm_cast]
theorem coe_iInf {ι : Sort*} (f : ι → LowerApproxSet R) :
    ((⨅ i, f i : LowerApproxSet R) : Set U) = ⋂ i, (f i : Set U) := by
  rw [iInf, coe_sInf]
  ext x
  simp

@[simp, grind =]
theorem coe_sSup (S : Set (LowerApproxSet R)) :
    ((sSup S : LowerApproxSet R) : Set U) =
      lowerApprox R (upperApprox (flip R) (⋃ A ∈ S, (A : Set U))) :=
  rfl

@[simp, grind =]
theorem coe_iSup {ι : Sort*} (f : ι → LowerApproxSet R) :
    ((⨆ i, f i : LowerApproxSet R) : Set U) =
      lowerApprox R (upperApprox (flip R) (⋃ i, (f i : Set U))) := by
  rw [iSup, coe_sSup]
  congr 2
  ext x
  simp

@[simp, norm_cast]
theorem coe_inf (A B : LowerApproxSet R) :
    ((A ⊓ B : LowerApproxSet R) : Set U) = (A : Set U) ∩ B :=
  rfl

@[simp, grind =]
theorem coe_sup (A B : LowerApproxSet R) :
    ((A ⊔ B : LowerApproxSet R) : Set U) =
      lowerApprox R (upperApprox (flip R) ((A : Set U) ∪ B)) :=
  rfl

@[simp, grind =]
theorem coe_bot : ((⊥ : LowerApproxSet R) : Set U) = lowerApprox R ∅ :=
  rfl

@[simp, norm_cast]
theorem coe_top : ((⊤ : LowerApproxSet R) : Set U) = univ :=
  rfl

/-- For a reflexive relation `R`, the bottom element of `LowerApproxSet R` has empty carrier. -/
theorem coe_bot_of_refl [Std.Refl R] : ((⊥ : LowerApproxSet R) : Set U) = ∅ := by
  simp

end LowerApproxSet

/-- The family `\wp(U)^\UP = {X^\UP | X ⊆ U}` of all `R`-upper approximations.
Note that `\wp(U)^\Up` is `UpperApproxSet (flip R)`. -/
@[ext]
structure UpperApproxSet (R : U → U → Prop) where
  /-- The underlying subset of `U`. -/
  carrier : Set U
  /-- Witness that `carrier` is the `R`-upper approximation of some subset of `U`. -/
  exists_upperApprox : ∃ X : Set U, upperApprox R X = carrier

namespace UpperApproxSet

variable {R : U → U → Prop}

/-- `SetLike` instance viewing `UpperApproxSet R` as subsets of `U`. -/
instance : SetLike (UpperApproxSet R) U where
  coe := carrier
  coe_injective _ _ h := UpperApproxSet.ext h

/-- Partial order on `UpperApproxSet R` induced by set inclusion. -/
instance : PartialOrder (UpperApproxSet R) :=
  .ofSetLike (UpperApproxSet R)

@[simp]
theorem mem_carrier {B : UpperApproxSet R} {x : U} : x ∈ B.carrier ↔ x ∈ (B : Set U) :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_mk (s : Set U) (hs : ∃ X : Set U, upperApprox R X = s) :
    ((⟨s, hs⟩ : UpperApproxSet R) : Set U) = s :=
  rfl

/-- Order on `UpperApproxSet R` coincides with subset inclusion of underlying sets. -/
theorem le_iff_subset {A B : UpperApproxSet R} : A ≤ B ↔ (A : Set U) ⊆ B :=
  SetLike.coe_subset_coe.symm

/-- Construct the element `X^\UP` of `UpperApproxSet R` from any `X : Set U`. -/
def ofSet (R : U → U → Prop) (X : Set U) : UpperApproxSet R :=
  ⟨upperApprox R X, X, rfl⟩

@[simp, grind =]
theorem coe_ofSet (R : U → U → Prop) (X : Set U) : (ofSet R X : Set U) = upperApprox R X :=
  rfl

/-- Every `B : UpperApproxSet R` satisfies `(B^\Down)^\UP = B`. -/
theorem upperApprox_lowerApprox_flip_coe (B : UpperApproxSet R) :
    upperApprox R (lowerApprox (flip R) (B : Set U)) = B := by
  rcases B with ⟨s, X, rfl⟩
  exact upperApprox_lowerApprox_flip_upperApprox R X

@[simp]
theorem ofSet_lowerApprox_flip_coe (B : UpperApproxSet R) :
    ofSet R (lowerApprox (flip R) (B : Set U)) = B :=
  SetLike.coe_injective (upperApprox_lowerApprox_flip_coe B)

/-- Default inhabited empty element of `UpperApproxSet R`. -/
instance : Inhabited (UpperApproxSet R) :=
  ⟨⟨∅, ∅, upperApprox_empty R⟩⟩

/-- `UpperApproxSet R` (`\wp(U)^\UP`) is a complete lattice with set-theoretic joins and
closed meets. -/
instance : CompleteLattice (UpperApproxSet R) where
  sup A B := ⟨(A : Set U) ∪ B, by
    rcases A with ⟨_, X, rfl⟩
    rcases B with ⟨_, Y, rfl⟩
    exact ⟨X ∪ Y, upperApprox_union R X Y⟩⟩
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf A B := ofSet R (lowerApprox (flip R) ((A : Set U) ∩ B))
  inf_le_left _ _ := (upperApprox_lowerApprox_flip_subset R _).trans inter_subset_left
  inf_le_right _ _ := (upperApprox_lowerApprox_flip_subset R _).trans inter_subset_right
  le_inf C A B hCA hCB := by
    rw [le_iff_subset]
    calc
      (C : Set U) = upperApprox R (lowerApprox (flip R) (C : Set U)) :=
        (upperApprox_lowerApprox_flip_coe C).symm
      _ ⊆ upperApprox R (lowerApprox (flip R) ((A : Set U) ∩ B)) :=
        upperApprox_mono R (lowerApprox_mono (flip R) (subset_inter hCA hCB))
  top := ofSet R univ
  le_top B := by
    rw [le_iff_subset]
    rcases B with ⟨_, X, rfl⟩
    exact upperApprox_mono R (subset_univ X)
  bot := ⟨∅, ∅, upperApprox_empty R⟩
  bot_le _ := empty_subset _
  sSup S := ⟨⋃ B ∈ S, (B : Set U), by
    refine ⟨⋃ B ∈ S, lowerApprox (flip R) (B : Set U), ?_⟩
    rw [← sUnion_image, upperApprox_sUnion]
    ext y
    simp only [mem_iUnion, mem_image, exists_prop, exists_exists_and_eq_and]
    refine exists_congr fun B ↦ and_congr_right fun _ ↦ ?_
    rw [upperApprox_lowerApprox_flip_coe B]⟩
  isLUB_sSup _ := ⟨fun _ hB ↦ subset_biUnion_of_mem hB, fun _ hB _ hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨B, hBS, hy⟩
    exact hB hBS hy⟩
  sInf S := ofSet R (lowerApprox (flip R) (⋂ B ∈ S, (B : Set U)))
  isGLB_sInf S := by
    refine ⟨fun B hB ↦ ?_, fun A hA ↦ ?_⟩
    · rw [le_iff_subset]
      exact (upperApprox_lowerApprox_flip_subset R _).trans (biInter_subset_of_mem hB)
    · rw [le_iff_subset]
      calc
        (A : Set U) = upperApprox R (lowerApprox (flip R) (A : Set U)) :=
          (upperApprox_lowerApprox_flip_coe A).symm
        _ ⊆ upperApprox R (lowerApprox (flip R) (⋂ B ∈ S, (B : Set U))) :=
          upperApprox_mono R (lowerApprox_mono (flip R) (subset_iInter₂ hA))

@[simp, norm_cast]
theorem coe_sSup (S : Set (UpperApproxSet R)) :
    ((sSup S : UpperApproxSet R) : Set U) = ⋃ B ∈ S, (B : Set U) :=
  rfl

@[simp, norm_cast]
theorem coe_iSup {ι : Sort*} (f : ι → UpperApproxSet R) :
    ((⨆ i, f i : UpperApproxSet R) : Set U) = ⋃ i, (f i : Set U) := by
  rw [iSup, coe_sSup]
  ext x
  simp

@[simp, grind =]
theorem coe_sInf (S : Set (UpperApproxSet R)) :
    ((sInf S : UpperApproxSet R) : Set U) =
      upperApprox R (lowerApprox (flip R) (⋂ B ∈ S, (B : Set U))) :=
  rfl

@[simp, grind =]
theorem coe_iInf {ι : Sort*} (f : ι → UpperApproxSet R) :
    ((⨅ i, f i : UpperApproxSet R) : Set U) =
      upperApprox R (lowerApprox (flip R) (⋂ i, (f i : Set U))) := by
  rw [iInf, coe_sInf]
  congr 2
  ext x
  simp

@[simp, norm_cast]
theorem coe_sup (A B : UpperApproxSet R) :
    ((A ⊔ B : UpperApproxSet R) : Set U) = (A : Set U) ∪ B :=
  rfl

@[simp, grind =]
theorem coe_inf (A B : UpperApproxSet R) :
    ((A ⊓ B : UpperApproxSet R) : Set U) =
      upperApprox R (lowerApprox (flip R) ((A : Set U) ∩ B)) :=
  rfl

@[simp, norm_cast]
theorem coe_bot : ((⊥ : UpperApproxSet R) : Set U) = ∅ :=
  rfl

@[simp, grind =]
theorem coe_top : ((⊤ : UpperApproxSet R) : Set U) = upperApprox R univ :=
  rfl

/-- For a reflexive relation `R`, the top element of `UpperApproxSet R` has universal carrier. -/
theorem coe_top_of_refl [Std.Refl R] : ((⊤ : UpperApproxSet R) : Set U) = univ := by
  simp

/-- In `UpperApproxSet R`, `ofSet R X` equals the supremum of the singleton approximations
`ofSet R {x}` over `x ∈ X`. -/
theorem ofSet_eq_biSup (R : U → U → Prop) (X : Set U) :
    ofSet R X = ⨆ x ∈ X, ofSet R {x} := by
  apply SetLike.coe_injective
  simp [upperApprox_eq_biUnion_relNbh_flip]

/-- In `UpperApproxSet (flip R)`, `ofSet (flip R) X` equals the supremum of `ofSet (flip R) {x}`
over `x ∈ X`. -/
theorem ofSet_flip_eq_biSup (R : U → U → Prop) (X : Set U) :
    ofSet (flip R) X = ⨆ x ∈ X, ofSet (flip R) {x} :=
  ofSet_eq_biSup (flip R) X

/-- Every `B : UpperApproxSet R` equals the supremum of singleton approximations `ofSet R {x}`
over `x ∈ lowerApprox (flip R) B`. -/
theorem eq_biSup_ofSet_singleton (B : UpperApproxSet R) :
    B = ⨆ x ∈ lowerApprox (flip R) (B : Set U), ofSet R {x} := by
  calc
    B = ofSet R (lowerApprox (flip R) (B : Set U)) := (ofSet_lowerApprox_flip_coe B).symm
    _ = ⨆ x ∈ lowerApprox (flip R) (B : Set U), ofSet R {x} := ofSet_eq_biSup R _

end UpperApproxSet

section ProductCompleteLattice

variable {R : U → U → Prop} {ι : Sort*}

/-- First coordinate formula for meets in the product complete lattice
`LowerApproxSet R × UpperApproxSet R`. -/
theorem coe_prod_iInf_fst (f : ι → LowerApproxSet R × UpperApproxSet R) :
    ((⨅ i, f i).1 : Set U) = ⋂ i, ((f i).1 : Set U) := by
  simp [Prod.fst_iInf]

/-- Second coordinate formula for meets in the product complete lattice
`LowerApproxSet R × UpperApproxSet R`. -/
theorem coe_prod_iInf_snd (f : ι → LowerApproxSet R × UpperApproxSet R) :
    ((⨅ i, f i).2 : Set U) =
      upperApprox R (lowerApprox (flip R) (⋂ i, ((f i).2 : Set U))) := by
  simp [Prod.snd_iInf]

/-- First coordinate formula for joins in the product complete lattice
`LowerApproxSet R × UpperApproxSet R`. -/
theorem coe_prod_iSup_fst (f : ι → LowerApproxSet R × UpperApproxSet R) :
    ((⨆ i, f i).1 : Set U) =
      lowerApprox R (upperApprox (flip R) (⋃ i, ((f i).1 : Set U))) := by
  simp [Prod.fst_iSup]

/-- Second coordinate formula for joins in the product complete lattice
`LowerApproxSet R × UpperApproxSet R`. -/
theorem coe_prod_iSup_snd (f : ι → LowerApproxSet R × UpperApproxSet R) :
    ((⨆ i, f i).2 : Set U) = ⋃ i, ((f i).2 : Set U) := by
  simp [Prod.snd_iSup]

end ProductCompleteLattice

end ApproximationCompleteLattices

section OrderIsomorphisms

variable {U : Type*}

/-- Canonical order isomorphism `UpperApproxSet R ≃o LowerApproxSet (flip R)` given by
`B ↦ B^\Down` and `A ↦ A^\UP`. -/
def upperApproxSetOrderIsoLowerApproxSetFlip (R : U → U → Prop) :
    UpperApproxSet R ≃o LowerApproxSet (flip R) where
  toFun B := LowerApproxSet.ofSet (flip R) (B : Set U)
  invFun A := UpperApproxSet.ofSet R (A : Set U)
  left_inv B := UpperApproxSet.ofSet_lowerApprox_flip_coe B
  right_inv A := LowerApproxSet.ofSet_upperApprox_flip_coe (R := flip R) A
  map_rel_iff' {B₁ B₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ lowerApprox_mono (flip R) (SetLike.coe_subset_coe.mpr h)⟩
    rw [← SetLike.coe_subset_coe, ← B₁.upperApprox_lowerApprox_flip_coe,
      ← B₂.upperApprox_lowerApprox_flip_coe]
    exact upperApprox_mono R (SetLike.coe_subset_coe.mpr h)

@[simp, grind =]
theorem coe_upperApproxSetOrderIsoLowerApproxSetFlip_apply (R : U → U → Prop)
    (B : UpperApproxSet R) :
    ((upperApproxSetOrderIsoLowerApproxSetFlip R B : LowerApproxSet (flip R)) : Set U) =
      lowerApprox (flip R) (B : Set U) :=
  rfl

@[simp, grind =]
theorem coe_upperApproxSetOrderIsoLowerApproxSetFlip_symm_apply (R : U → U → Prop)
    (A : LowerApproxSet (flip R)) :
    (((upperApproxSetOrderIsoLowerApproxSetFlip R).symm A : UpperApproxSet R) : Set U) =
      upperApprox R (A : Set U) :=
  rfl

/-- Canonical order isomorphism `UpperApproxSet (flip R) ≃o LowerApproxSet R` given by
`B ↦ B^\DOWN` and `A ↦ A^\Up`. -/
def upperApproxSetFlipOrderIsoLowerApproxSet (R : U → U → Prop) :
    UpperApproxSet (flip R) ≃o LowerApproxSet R where
  toFun B := LowerApproxSet.ofSet R (B : Set U)
  invFun A := UpperApproxSet.ofSet (flip R) (A : Set U)
  left_inv B := UpperApproxSet.ofSet_lowerApprox_flip_coe (R := flip R) B
  right_inv A := LowerApproxSet.ofSet_upperApprox_flip_coe A
  map_rel_iff' {B₁ B₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ lowerApprox_mono R (SetLike.coe_subset_coe.mpr h)⟩
    rw [← SetLike.coe_subset_coe, ← B₁.upperApprox_lowerApprox_flip_coe,
      ← B₂.upperApprox_lowerApprox_flip_coe]
    exact upperApprox_mono (flip R) (SetLike.coe_subset_coe.mpr h)

@[simp, grind =]
theorem coe_upperApproxSetFlipOrderIsoLowerApproxSet_apply (R : U → U → Prop)
    (B : UpperApproxSet (flip R)) :
    ((upperApproxSetFlipOrderIsoLowerApproxSet R B : LowerApproxSet R) : Set U) =
      lowerApprox R (B : Set U) :=
  rfl

@[simp, grind =]
theorem coe_upperApproxSetFlipOrderIsoLowerApproxSet_symm_apply (R : U → U → Prop)
    (A : LowerApproxSet R) :
    (((upperApproxSetFlipOrderIsoLowerApproxSet R).symm A : UpperApproxSet (flip R)) : Set U) =
      upperApprox (flip R) (A : Set U) :=
  rfl

/-- Order isomorphism `UpperApproxSet R ≃o (LowerApproxSet R)ᵒᵈ` given by set complementation
`B ↦ toDual Bᶜ`. -/
def upperApproxSetOrderIsoDualLowerApproxSet (R : U → U → Prop) :
    UpperApproxSet R ≃o (LowerApproxSet R)ᵒᵈ where
  toFun B := toDual ⟨(B : Set U)ᶜ, by
    rcases B with ⟨_, X, rfl⟩
    exact ⟨Xᶜ, lowerApprox_compl R X⟩⟩
  invFun A := ⟨((ofDual A : LowerApproxSet R) : Set U)ᶜ, by
    rcases ofDual A with ⟨_, X, rfl⟩
    exact ⟨Xᶜ, upperApprox_compl R X⟩⟩
  left_inv B := SetLike.coe_injective (compl_compl (B : Set U))
  right_inv A := OrderDual.ofDual_inj.mp
    (SetLike.coe_injective (compl_compl ((ofDual A : LowerApproxSet R) : Set U)))
  map_rel_iff' {B₁ B₂} := by
    change toDual (⟨(B₁ : Set U)ᶜ, _⟩ : LowerApproxSet R) ≤
      toDual (⟨(B₂ : Set U)ᶜ, _⟩ : LowerApproxSet R) ↔ B₁ ≤ B₂
    rw [OrderDual.toDual_le_toDual]
    change (B₂ : Set U)ᶜ ⊆ (B₁ : Set U)ᶜ ↔ (B₁ : Set U) ⊆ B₂
    exact compl_subset_compl

@[simp, grind =]
theorem coe_upperApproxSetOrderIsoDualLowerApproxSet_apply (R : U → U → Prop)
    (B : UpperApproxSet R) :
    ((ofDual (upperApproxSetOrderIsoDualLowerApproxSet R B) : LowerApproxSet R) : Set U) =
      (B : Set U)ᶜ :=
  rfl

@[simp, grind =]
theorem coe_upperApproxSetOrderIsoDualLowerApproxSet_symm_apply (R : U → U → Prop)
    (A : (LowerApproxSet R)ᵒᵈ) :
    (((upperApproxSetOrderIsoDualLowerApproxSet R).symm A : UpperApproxSet R) : Set U) =
      ((ofDual A : LowerApproxSet R) : Set U)ᶜ :=
  rfl

/-- Order isomorphism `UpperApproxSet R ≃o (UpperApproxSet (flip R))ᵒᵈ` sending `B` to
`toDual (B^\Down)ᶜ`. -/
def upperApproxSetOrderIsoDualUpperApproxSetFlip (R : U → U → Prop) :
    UpperApproxSet R ≃o (UpperApproxSet (flip R))ᵒᵈ :=
  (upperApproxSetOrderIsoDualLowerApproxSet R).trans
    (upperApproxSetFlipOrderIsoLowerApproxSet R).symm.dual

@[simp, grind =]
theorem coe_upperApproxSetOrderIsoDualUpperApproxSetFlip_apply (R : U → U → Prop)
    (B : UpperApproxSet R) :
    ((ofDual (upperApproxSetOrderIsoDualUpperApproxSetFlip R B) :
      UpperApproxSet (flip R)) : Set U) = (lowerApprox (flip R) (B : Set U))ᶜ := by
  change upperApprox (flip R) (B : Set U)ᶜ = _
  simp

@[simp, grind =]
theorem coe_upperApproxSetOrderIsoDualUpperApproxSetFlip_symm_apply (R : U → U → Prop)
    (C : (UpperApproxSet (flip R))ᵒᵈ) :
    (((upperApproxSetOrderIsoDualUpperApproxSetFlip R).symm C : UpperApproxSet R) : Set U) =
      (lowerApprox R ((ofDual C : UpperApproxSet (flip R)) : Set U))ᶜ :=
  rfl

/-- Order isomorphism `LowerApproxSet (flip R) ≃o (UpperApproxSet (flip R))ᵒᵈ` given by set
complementation `A ↦ toDual Aᶜ`. -/
def lowerApproxSetFlipOrderIsoDualUpperApproxSetFlip (R : U → U → Prop) :
    LowerApproxSet (flip R) ≃o (UpperApproxSet (flip R))ᵒᵈ :=
  (upperApproxSetOrderIsoDualLowerApproxSet (flip R)).symm.dual

@[simp, grind =]
theorem coe_lowerApproxSetFlipOrderIsoDualUpperApproxSetFlip_apply (R : U → U → Prop)
    (A : LowerApproxSet (flip R)) :
    ((ofDual (lowerApproxSetFlipOrderIsoDualUpperApproxSetFlip R A) :
      UpperApproxSet (flip R)) : Set U) = (A : Set U)ᶜ :=
  rfl

@[simp, grind =]
theorem coe_lowerApproxSetFlipOrderIsoDualUpperApproxSetFlip_symm_apply (R : U → U → Prop)
    (C : (UpperApproxSet (flip R))ᵒᵈ) :
    (((lowerApproxSetFlipOrderIsoDualUpperApproxSetFlip R).symm C :
      LowerApproxSet (flip R)) : Set U) = ((ofDual C : UpperApproxSet (flip R)) : Set U)ᶜ :=
  rfl

end OrderIsomorphisms

section BenchmarkFin3

private def stepReflRel (x y : Fin 3) : Prop :=
  x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)

private lemma fin3_forall_iff {P : Fin 3 → Prop} : (∀ x : Fin 3, P x) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ x ↦ by
    match x with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2⟩

private lemma fin3_exists_iff {P : Fin 3 → Prop} : (∃ x : Fin 3, P x) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨x, hx⟩ ↦ by
    match x with
    | ⟨0, _⟩ => exact Or.inl hx
    | ⟨1, _⟩ => exact Or.inr (Or.inl hx)
    | ⟨2, _⟩ => exact Or.inr (Or.inr hx),
    by rintro (h | h | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]⟩

private lemma refl_stepReflRel : Std.Refl stepReflRel where
  refl _ := Or.inl rfl

private theorem bench_stepReflRel_not_symm : ¬Std.Symm stepReflRel := by
  intro h
  have h10 : stepReflRel 1 0 := symm_of stepReflRel (Or.inr (Or.inl ⟨rfl, rfl⟩))
  simp [stepReflRel] at h10

private theorem bench_stepReflRel_not_trans : ¬IsTrans (Fin 3) stepReflRel := by
  intro h
  have h02 : stepReflRel 0 2 :=
    h.trans 0 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  simp [stepReflRel] at h02

private theorem bench_upperApprox_singleton_one :
    upperApprox stepReflRel ({1} : Set (Fin 3)) = {0, 1} := by
  rw [upperApprox_singleton]
  ext x
  simp [stepReflRel, flip]
  omega

private theorem bench_upperApprox_flip_singleton_one :
    upperApprox (flip stepReflRel) ({1} : Set (Fin 3)) = {1, 2} := by
  rw [upperApprox_flip_singleton]
  ext x
  simp [stepReflRel]
  omega

private lemma bench_lowerApprox_pair_zero_one :
    lowerApprox stepReflRel ({0, 1} : Set (Fin 3)) = {0} := by
  ext x
  simp only [mem_lowerApprox, subset_def, mem_relNbh, stepReflRel, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · intro h
    rcases x with ⟨_ | _ | _ | _, _⟩
    · rfl
    · have : (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1 := h 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      simp at this
    · have : (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1 := h 2 (Or.inl rfl)
      simp at this
    · omega
  · rintro rfl y (rfl | ⟨_, rfl⟩ | ⟨h1, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp at h1

private lemma bench_lowerApprox_singleton_two :
    lowerApprox stepReflRel ({2} : Set (Fin 3)) = {2} := by
  ext x
  simp only [mem_lowerApprox, subset_def, mem_relNbh, stepReflRel, mem_singleton_iff]
  constructor
  · intro h
    rcases x with ⟨_ | _ | _ | _, _⟩
    · have : (0 : Fin 3) = 2 := h 0 (Or.inl rfl)
      simp at this
    · have : (1 : Fin 3) = 2 := h 1 (Or.inl rfl)
      simp at this
    · rfl
    · omega
  · rintro rfl y (rfl | ⟨h0, _⟩ | ⟨h1, _⟩)
    · rfl
    · simp at h0
    · simp at h1

private theorem bench_lowerApproxSet_sup_strict_larger :
    ((LowerApproxSet.ofSet stepReflRel {0, 1} ⊔
      LowerApproxSet.ofSet stepReflRel {2} : LowerApproxSet stepReflRel) : Set (Fin 3)) = univ ∧
      (LowerApproxSet.ofSet stepReflRel {0, 1} : Set (Fin 3)) ∪
        (LowerApproxSet.ofSet stepReflRel {2} : Set (Fin 3)) = {0, 2} := by
  have hunion :
      (LowerApproxSet.ofSet stepReflRel {0, 1} : Set (Fin 3)) ∪
        (LowerApproxSet.ofSet stepReflRel {2} : Set (Fin 3)) = {0, 2} := by
    rw [LowerApproxSet.coe_ofSet, LowerApproxSet.coe_ofSet, bench_lowerApprox_pair_zero_one,
      bench_lowerApprox_singleton_two, singleton_union, pair_comm]
  refine ⟨?_, hunion⟩
  rw [LowerApproxSet.coe_sup, hunion]
  have hup : upperApprox (flip stepReflRel) ({0, 2} : Set (Fin 3)) = univ := by
    refine eq_univ_of_forall (fin3_forall_iff.mpr ⟨?_, ?_, ?_⟩)
    · exact ⟨0, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl rfl⟩
    · exact ⟨2, Or.inl rfl, Or.inr rfl⟩
  rw [hup, lowerApprox_univ]

private theorem bench_upperApproxSet_inf_strict_smaller :
    ((UpperApproxSet.ofSet stepReflRel {1} ⊓
      UpperApproxSet.ofSet stepReflRel {2} : UpperApproxSet stepReflRel) : Set (Fin 3)) = ∅ ∧
      (UpperApproxSet.ofSet stepReflRel {1} : Set (Fin 3)) ∩
        (UpperApproxSet.ofSet stepReflRel {2} : Set (Fin 3)) = {1} := by
  have htwo : upperApprox stepReflRel ({2} : Set (Fin 3)) = {1, 2} := by
    rw [upperApprox_singleton]
    ext x
    simp [stepReflRel, flip]
    omega
  have hinter :
      (UpperApproxSet.ofSet stepReflRel {1} : Set (Fin 3)) ∩
        (UpperApproxSet.ofSet stepReflRel {2} : Set (Fin 3)) = {1} := by
    rw [UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet, bench_upperApprox_singleton_one, htwo]
    ext x
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    omega
  refine ⟨?_, hinter⟩
  rw [UpperApproxSet.coe_inf, hinter]
  have hlow : lowerApprox (flip stepReflRel) ({1} : Set (Fin 3)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    refine fin3_forall_iff.mpr ⟨?_, ?_, ?_⟩ <;> simp only [mem_lowerApprox, subset_def,
      mem_relNbh, flip, stepReflRel, mem_singleton_iff, not_forall]
    · exact ⟨0, Or.inl rfl, by decide⟩
    · exact ⟨0, Or.inr (Or.inl ⟨rfl, trivial⟩), by decide⟩
    · exact ⟨2, Or.inl rfl, by decide⟩
  rw [hlow, upperApprox_empty]

private theorem bench_orderIso_dual_lowerApprox :
    ((ofDual (upperApproxSetOrderIsoDualLowerApproxSet stepReflRel
      (UpperApproxSet.ofSet stepReflRel {1})) : LowerApproxSet stepReflRel) : Set (Fin 3)) =
      {2} := by
  rw [coe_upperApproxSetOrderIsoDualLowerApproxSet_apply, UpperApproxSet.coe_ofSet,
    bench_upperApprox_singleton_one]
  ext x
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff]
  omega

private theorem bench_refl_bounds_and_extremes :
    ((⊥ : LowerApproxSet stepReflRel) : Set (Fin 3)) = ∅ ∧
      ((⊤ : UpperApproxSet stepReflRel) : Set (Fin 3)) = univ ∧
      lowerApprox stepReflRel ({0, 1} : Set (Fin 3)) ⊆ {0, 1} ∧
      ({1} : Set (Fin 3)) ⊆ upperApprox stepReflRel {1} := by
  have hRefl := refl_stepReflRel
  exact ⟨LowerApproxSet.coe_bot_of_refl, UpperApproxSet.coe_top_of_refl,
    lowerApprox_subset_of_refl stepReflRel {0, 1},
    subset_upperApprox_of_refl stepReflRel {1}⟩

end BenchmarkFin3

end RoughSet

end Papers.arxiv_2412_10863
