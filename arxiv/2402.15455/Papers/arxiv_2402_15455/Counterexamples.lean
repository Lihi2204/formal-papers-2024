module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings with $u-1$ Quasinilpotent for Each Unit $u$",
   arXiv:2402.15455v1, https://arxiv.org/abs/2402.15455, DOI:
   https://doi.org/10.1142/s0219498825502470. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Papers.arxiv_2402_15455.Defs
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Separating Counterexamples for Quasinilpotents and UQ, UJ, and UU Rings

This module formalizes the constructions and counterexamples in Section 2 (Example 2.1) of
`arXiv:2402.15455v1` (*Rings with $u - 1$ quasinilpotent for each unit $u$*, by Peter Danchev,
Arash Javan, Omid Hasanzadeh, and Ahmad Moussavi), proved under standard Lean axioms:

1. The inclusions $J(R) \subseteq QN(R)$ and $N(R) \subseteq QN(R)$ hold for every ring $R$, with
   strictness witnessed on $M_2(\mathbb{F}_2)$ by $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$
   and on $\mathbb{F}_2\llbracket x \rrbracket$ by $x$.
2. For every nontrivial ring $R$, $QN(R) \cap U(R) = \emptyset$; for every ring $R$,
   $QN(R) \cap Id(R) = \{0\}$ (recording the sharp repair of the statement $QN(R) \cap Id(R) =
   \emptyset$, together with the counterexample $0 \in QN(R) \cap Id(R)$).
3. On canonical ring carriers:
   - $K = \mathbb{F}_2\llbracket x \rrbracket$ (`PowerSeries (ZMod 2)`) is a UJ ring (hence a UQ
     ring) that is not a UU ring.
   - $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$ (`SquareZeroGenF2`) is a UU ring (hence
     a UQ ring) that is not a UJ ring.
   - $L = S \times K$ (`SquareZeroGenF2 × PowerSeries (ZMod 2)`) is a UQ ring that is neither a
     UJ ring nor a UU ring.

## Main declarations

- `Papers.arxiv_2402_15455.allOnesMatrixF2`: the $2 \times 2$ all-ones matrix over
  $\mathbb{F}_2$, witnessing $J(M_2(\mathbb{F}_2)) \subsetneq QN(M_2(\mathbb{F}_2))$.
- `Papers.arxiv_2402_15455.jacobson_ssubset_quasinilpotentSet_matrix_fin_two_zmod_two`: strict
  inclusion $J(M_2(\mathbb{F}_2)) \subsetneq QN(M_2(\mathbb{F}_2))$.
- `Papers.arxiv_2402_15455.setOf_isNilpotent_ssubset_quasinilpotentSet_powerSeries_zmod_two`:
  strict inclusion $N(\mathbb{F}_2\llbracket x \rrbracket) \subsetneq
  QN(\mathbb{F}_2\llbracket x \rrbracket)$.
- `Papers.arxiv_2402_15455.quasinilpotentSet_inter_setOf_isUnit_eq_empty` and
  `Papers.arxiv_2402_15455.quasinilpotentSet_inter_setOf_isIdempotentElem_eq_singleton_zero`:
  intersections of $QN(R)$ with units and idempotents, alongside
  `Papers.arxiv_2402_15455.quasinilpotentSet_inter_setOf_isIdempotentElem_ne_empty`.
- `Papers.arxiv_2402_15455.SquareZeroGenF2`, `Papers.arxiv_2402_15455.squareZeroGenX`,
  `Papers.arxiv_2402_15455.squareZeroGenY`: the quotient algebra
  $\mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$ and its canonical generators.
- `Papers.arxiv_2402_15455.nontrivial_squareZeroGenF2`,
  `Papers.arxiv_2402_15455.isUURing_squareZeroGenF2`,
  `Papers.arxiv_2402_15455.instIsUQRingSquareZeroGenF2`,
  `Papers.arxiv_2402_15455.not_isUJRing_squareZeroGenF2`: $S$ is nontrivial, UU, and UQ, but
  not UJ.
- `Papers.arxiv_2402_15455.instIsUJRingPowerSeriesZModTwo`,
  `Papers.arxiv_2402_15455.instIsUQRingPowerSeriesZModTwo`,
  `Papers.arxiv_2402_15455.not_isUURing_powerSeries_zmod_two`: $K$ is UJ and UQ, but not UU.
- `Papers.arxiv_2402_15455.isUQRing_squareZeroGenF2_prod_powerSeries`,
  `Papers.arxiv_2402_15455.not_isUJRing_squareZeroGenF2_prod_powerSeries`,
  `Papers.arxiv_2402_15455.not_isUURing_squareZeroGenF2_prod_powerSeries`: $L = S \times K$ is
  UQ, not UJ, and not UU.

## Source correspondence

- `main.tex` Section 2, `\label{first ex}` (lines 249–261): strict inclusions into $QN(R)$,
  intersections with $U(R)$ and $Id(R)$, and separating examples $S$, $K$, and $L = S \times K$
  for UU, UJ, and UQ rings (`arXiv:2402.15455v1`).

## Formalization Notes

- In `main.tex` Section 2, `\label{first ex}` item (2) (line 258), $0 \in QN(R) \cap Id(R)$ for
  every ring $R$, so $QN(R) \cap Id(R) = \{0\}$ rather than $\emptyset$ (and
  $QN(R) \cap U(R) = \emptyset$ requires $R$ to be nontrivial). Both the repaired identity
  `quasinilpotentSet_inter_setOf_isIdempotentElem_eq_singleton_zero` and the counterexample
  `quasinilpotentSet_inter_setOf_isIdempotentElem_ne_empty` are formalized below. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_15455

open PaperLib
open scoped PowerSeries

/-! ### Inclusions into $QN(R)$ and strictness witnesses -/

section InclusionsAndIntersections

variable {R : Type*} [Ring R]

/-- For every ring $R$, the Jacobson radical $J(R)$ is contained in $QN(R)$. -/
theorem jacobson_subset_quasinilpotentSet :
    (Ring.jacobson R : Set R) ⊆ Ring.quasinilpotentSet R :=
  fun _ ha ↦ Ring.mem_quasinilpotentSet_iff.mpr (Ring.isQuasinilpotent_of_mem_jacobson ha)

/-- For every ring $R$, the set $N(R)$ of nilpotent elements is contained in $QN(R)$. -/
theorem setOf_isNilpotent_subset_quasinilpotentSet :
    {a : R | IsNilpotent a} ⊆ Ring.quasinilpotentSet R :=
  fun _ ha ↦ Ring.mem_quasinilpotentSet_iff.mpr (Ring.isQuasinilpotent_of_isNilpotent ha)

/-- For every nontrivial ring $R$, $QN(R) \cap U(R) = \emptyset$. -/
theorem quasinilpotentSet_inter_setOf_isUnit_eq_empty [Nontrivial R] :
    Ring.quasinilpotentSet R ∩ {u : R | IsUnit u} = ∅ := by
  ext a
  simp only [Set.mem_inter_iff, Ring.mem_quasinilpotentSet_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun ha ↦ not_isUnit_of_isQuasinilpotent ha

/-- For every ring $R$, $QN(R) \cap Id(R) = \{0\}$. -/
theorem quasinilpotentSet_inter_setOf_isIdempotentElem_eq_singleton_zero :
    Ring.quasinilpotentSet R ∩ {e : R | IsIdempotentElem e} = {0} := by
  ext e
  simp only [Set.mem_inter_iff, Ring.mem_quasinilpotentSet_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hq, he⟩ ↦ eq_zero_of_isQuasinilpotent_of_isIdempotentElem hq he, ?_⟩
  rintro rfl
  exact ⟨isQuasinilpotent_zero, IsIdempotentElem.zero⟩

/-- Counterexample to $QN(R) \cap Id(R) = \emptyset$: in every ring $R$, the zero element lies in
$QN(R) \cap Id(R)$, so the intersection is nonempty. -/
theorem quasinilpotentSet_inter_setOf_isIdempotentElem_ne_empty :
    Ring.quasinilpotentSet R ∩ {e : R | IsIdempotentElem e} ≠ ∅ := by
  rw [quasinilpotentSet_inter_setOf_isIdempotentElem_eq_singleton_zero]
  exact Set.singleton_ne_empty 0

end InclusionsAndIntersections

/-- Concrete nontrivial ring witness confirming $QN(\mathbb{F}_2) \cap Id(\mathbb{F}_2) \neq
\emptyset$. -/
theorem quasinilpotentSet_inter_setOf_isIdempotentElem_zmod_two_ne_empty :
    Ring.quasinilpotentSet (ZMod 2) ∩ {e : ZMod 2 | IsIdempotentElem e} ≠ ∅ :=
  quasinilpotentSet_inter_setOf_isIdempotentElem_ne_empty

/-- The $2 \times 2$ all-ones matrix $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ over
$\mathbb{F}_2$. -/
def allOnesMatrixF2 : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

theorem allOnesMatrixF2_def :
    allOnesMatrixF2 = Matrix.of fun _ _ ↦ (1 : ZMod 2) := by
  rfl

@[simp]
theorem allOnesMatrixF2_apply (i j : Fin 2) : allOnesMatrixF2 i j = 1 := by
  rfl

/-- Over $\mathbb{F}_2$, the square of $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ is $0$. -/
theorem allOnesMatrixF2_sq : allOnesMatrixF2 ^ 2 = 0 := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  rfl

/-- The all-ones matrix over $\mathbb{F}_2$ is nilpotent. -/
theorem isNilpotent_allOnesMatrixF2 : IsNilpotent allOnesMatrixF2 :=
  ⟨2, allOnesMatrixF2_sq⟩

/-- The all-ones matrix over $\mathbb{F}_2$ is quasinilpotent in $M_2(\mathbb{F}_2)$. -/
theorem isQuasinilpotent_allOnesMatrixF2 : Ring.IsQuasinilpotent allOnesMatrixF2 :=
  Ring.isQuasinilpotent_of_isNilpotent isNilpotent_allOnesMatrixF2

/-- The all-ones matrix over $\mathbb{F}_2$ does not belong to $J(M_2(\mathbb{F}_2))$. -/
theorem allOnesMatrixF2_notMem_jacobson :
    allOnesMatrixF2 ∉ Ring.jacobson (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro h
  let E00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  have hu := h E00
  rcases hu with ⟨u, hu⟩
  have hrow : ∀ j : Fin 2, (1 + allOnesMatrixF2 * E00) 0 j = 0 := by
    intro j
    rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases j
    · simp [E00, Matrix.single]
      rfl
    · simp [E00, Matrix.single]
  have hmul := congr_arg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 0) u.val_inv
  rw [hu, Matrix.mul_apply, Fin.sum_univ_two, hrow 0, hrow 1, zero_mul, zero_mul, add_zero] at hmul
  exact zero_ne_one hmul

/-- Strict inclusion $J(M_2(\mathbb{F}_2)) \subsetneq QN(M_2(\mathbb{F}_2))$. -/
theorem jacobson_ssubset_quasinilpotentSet_matrix_fin_two_zmod_two :
    (Ring.jacobson (Matrix (Fin 2) (Fin 2) (ZMod 2)) :
      Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) ⊂
      Ring.quasinilpotentSet (Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  refine Set.ssubset_iff_of_subset jacobson_subset_quasinilpotentSet |>.mpr ?_
  exact ⟨allOnesMatrixF2, Ring.mem_quasinilpotentSet_iff.mpr isQuasinilpotent_allOnesMatrixF2,
    allOnesMatrixF2_notMem_jacobson⟩

/-- In $K = \mathbb{F}_2\llbracket x \rrbracket$, the indeterminate $x$ is quasinilpotent. -/
theorem isQuasinilpotent_powerSeries_X_zmod_two :
    Ring.IsQuasinilpotent (PowerSeries.X : (ZMod 2)⟦X⟧) := by
  rw [Ring.isQuasinilpotent_iff_one_sub]
  intro g _
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- In $K = \mathbb{F}_2\llbracket x \rrbracket$, the indeterminate $x$ is not nilpotent. -/
theorem not_isNilpotent_powerSeries_X_zmod_two :
    ¬ IsNilpotent (PowerSeries.X : (ZMod 2)⟦X⟧) := by
  rintro ⟨n, hn⟩
  have hcoeff := congr_arg (PowerSeries.coeff n) hn
  simp at hcoeff

/-- Strict inclusion $N(\mathbb{F}_2\llbracket x \rrbracket) \subsetneq
QN(\mathbb{F}_2\llbracket x \rrbracket)$. -/
theorem setOf_isNilpotent_ssubset_quasinilpotentSet_powerSeries_zmod_two :
    {a : (ZMod 2)⟦X⟧ | IsNilpotent a} ⊂ Ring.quasinilpotentSet (ZMod 2)⟦X⟧ := by
  refine Set.ssubset_iff_of_subset setOf_isNilpotent_subset_quasinilpotentSet |>.mpr ?_
  exact ⟨PowerSeries.X,
    Ring.mem_quasinilpotentSet_iff.mpr isQuasinilpotent_powerSeries_X_zmod_two,
    not_isNilpotent_powerSeries_X_zmod_two⟩

/-! ### The power series ring $K = \mathbb{F}_2\llbracket x \rrbracket$: UJ and UQ, but not UU -/

private lemma zmod_two_eq_one_of_isUnit {a : ZMod 2} (ha : IsUnit a) : a = 1 := by
  have hne : a ≠ 0 := ha.ne_zero
  fin_cases a
  · exact (hne rfl).elim
  · rfl

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The formal power series ring $K = \mathbb{F}_2\llbracket x \rrbracket$ is a UJ ring. -/
instance instIsUJRingPowerSeriesZModTwo : IsUJRing (ZMod 2)⟦X⟧ where
  sub_one_mem_jacobson φ hφ := by
    have hc : PowerSeries.constantCoeff φ = 1 :=
      zmod_two_eq_one_of_isUnit (PowerSeries.isUnit_iff_constantCoeff.mp hφ)
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro ψ
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hc]

/-- The formal power series ring $K = \mathbb{F}_2\llbracket x \rrbracket$ is a UQ ring. -/
instance instIsUQRingPowerSeriesZModTwo : IsUQRing (ZMod 2)⟦X⟧ :=
  IsUJRing.toIsUQRing

/-- The formal power series ring $K = \mathbb{F}_2\llbracket x \rrbracket$ is not a UU ring,
witnessed by the unit $1 + x$. -/
theorem not_isUURing_powerSeries_zmod_two : ¬ Ring.IsUURing (ZMod 2)⟦X⟧ := by
  intro hUU
  have hu : IsUnit (1 + (PowerSeries.X : (ZMod 2)⟦X⟧)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hnil : IsNilpotent ((1 + (PowerSeries.X : (ZMod 2)⟦X⟧)) - 1) :=
    @Ring.IsUURing.isNilpotent_sub_one_of_isUnit _ _ hUU _ hu
  rw [add_sub_cancel_left] at hnil
  exact not_isNilpotent_powerSeries_X_zmod_two hnil

/-! ### The algebra $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$: UU and UQ, but not UJ -/

/-- The noncommutative $\mathbb{F}_2$-algebra
$S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$, realized as the quotient of
`FreeAlgebra (ZMod 2) Bool` by the two-sided ideal generated by $x^2$ (`false` for $x$, `true`
for $y$). -/
abbrev SquareZeroGenF2 : Type :=
  FreeAlgebra (ZMod 2) Bool ⧸
    TwoSidedIdeal.span ({FreeAlgebra.ι (ZMod 2) false ^ 2} : Set (FreeAlgebra (ZMod 2) Bool))

private abbrev squareZeroRelIdeal : TwoSidedIdeal (FreeAlgebra (ZMod 2) Bool) :=
  TwoSidedIdeal.span ({FreeAlgebra.ι (ZMod 2) false ^ 2} : Set (FreeAlgebra (ZMod 2) Bool))

/-- The square-zero generator $x$ of $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$. -/
def squareZeroGenX : SquareZeroGenF2 :=
  TwoSidedIdeal.Quotient.mkRingHom
    (TwoSidedIdeal.span ({FreeAlgebra.ι (ZMod 2) false ^ 2} : Set (FreeAlgebra (ZMod 2) Bool)))
    (FreeAlgebra.ι (ZMod 2) false)

theorem squareZeroGenX_def :
    squareZeroGenX =
      TwoSidedIdeal.Quotient.mkRingHom
        (TwoSidedIdeal.span
          ({FreeAlgebra.ι (ZMod 2) false ^ 2} : Set (FreeAlgebra (ZMod 2) Bool)))
        (FreeAlgebra.ι (ZMod 2) false) := by
  rfl

/-- The free generator $y$ of $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$. -/
def squareZeroGenY : SquareZeroGenF2 :=
  TwoSidedIdeal.Quotient.mkRingHom
    (TwoSidedIdeal.span ({FreeAlgebra.ι (ZMod 2) false ^ 2} : Set (FreeAlgebra (ZMod 2) Bool)))
    (FreeAlgebra.ι (ZMod 2) true)

theorem squareZeroGenY_def :
    squareZeroGenY =
      TwoSidedIdeal.Quotient.mkRingHom
        (TwoSidedIdeal.span
          ({FreeAlgebra.ι (ZMod 2) false ^ 2} : Set (FreeAlgebra (ZMod 2) Bool)))
        (FreeAlgebra.ι (ZMod 2) true) := by
  rfl

/-- Defining relation $x^2 = 0$ in $\mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$. -/
@[simp]
theorem squareZeroGenX_sq : squareZeroGenX ^ 2 = 0 := by
  rw [squareZeroGenX, ← map_pow, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact TwoSidedIdeal.subset_span rfl

@[simp]
theorem squareZeroGenX_mul_self : squareZeroGenX * squareZeroGenX = 0 := by
  simpa [sq] using squareZeroGenX_sq

private lemma squareZeroGenF2_add_self (z : SquareZeroGenF2) : z + z = 0 := by
  have htwo : (2 : SquareZeroGenF2) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) SquareZeroGenF2) 2]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, map_zero]
  rw [← two_mul, htwo, zero_mul]

private def freeLiftAux {B : Type*} [Ring B] [Algebra (ZMod 2) B] (bx by_ : B) :
    FreeAlgebra (ZMod 2) Bool →ₐ[ZMod 2] B :=
  FreeAlgebra.lift (ZMod 2) (fun b : Bool ↦ if b then by_ else bx)

private lemma squareZeroLift_ker {B : Type*} [Ring B] [Algebra (ZMod 2) B] (bx by_ : B)
    (hbx : bx ^ 2 = 0) :
    ∀ a ∈ squareZeroRelIdeal, (freeLiftAux bx by_).toRingHom.toNonUnitalRingHom a = 0 := by
  have hle :
      squareZeroRelIdeal ≤ TwoSidedIdeal.ker (freeLiftAux bx by_).toRingHom.toNonUnitalRingHom := by
    rw [TwoSidedIdeal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    change freeLiftAux bx by_ (FreeAlgebra.ι (ZMod 2) false ^ 2) = 0
    simpa [freeLiftAux] using hbx
  exact fun a ha ↦ (TwoSidedIdeal.mem_ker _).mp (hle ha)

/-- Universal ring homomorphism out of $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$ into
any $\mathbb{F}_2$-algebra $B$ given images $b_x, b_y \in B$ with $b_x^2 = 0$. -/
def squareZeroGenLift {B : Type*} [Ring B] [Algebra (ZMod 2) B] (bx by_ : B)
    (hbx : bx ^ 2 = 0) : SquareZeroGenF2 →+* B where
  toFun := TwoSidedIdeal.Quotient.lift squareZeroRelIdeal
    (freeLiftAux bx by_).toRingHom.toNonUnitalRingHom (squareZeroLift_ker bx by_ hbx)
  map_one' := by
    rw [← TwoSidedIdeal.Quotient.mk_one squareZeroRelIdeal, TwoSidedIdeal.Quotient.lift_mk]
    exact (freeLiftAux bx by_).map_one
  map_mul' := map_mul _
  map_zero' := map_zero _
  map_add' := map_add _

private lemma squareZeroGenLift_mk {B : Type*} [Ring B] [Algebra (ZMod 2) B] (bx by_ : B)
    (hbx : bx ^ 2 = 0) (a : FreeAlgebra (ZMod 2) Bool) :
    squareZeroGenLift bx by_ hbx (TwoSidedIdeal.Quotient.mkRingHom squareZeroRelIdeal a) =
      freeLiftAux bx by_ a := by
  rw [TwoSidedIdeal.Quotient.coe_mkRingHom]
  exact TwoSidedIdeal.Quotient.lift_mk squareZeroRelIdeal _ (squareZeroLift_ker bx by_ hbx) a

@[simp]
theorem squareZeroGenLift_genX {B : Type*} [Ring B] [Algebra (ZMod 2) B] (bx by_ : B)
    (hbx : bx ^ 2 = 0) :
    squareZeroGenLift bx by_ hbx squareZeroGenX = bx := by
  rw [squareZeroGenX, squareZeroGenLift_mk]; simp [freeLiftAux]

@[simp]
theorem squareZeroGenLift_genY {B : Type*} [Ring B] [Algebra (ZMod 2) B] (bx by_ : B)
    (hbx : bx ^ 2 = 0) :
    squareZeroGenLift bx by_ hbx squareZeroGenY = by_ := by
  rw [squareZeroGenY, squareZeroGenLift_mk]; simp [freeLiftAux]

/-- In $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$, $1 + x$ is a unit (equal to its own
inverse). -/
theorem isUnit_one_add_squareZeroGenX : IsUnit (1 + squareZeroGenX) := by
  have hmul : (1 + squareZeroGenX) * (1 + squareZeroGenX) = 1 := by
    calc
      (1 + squareZeroGenX) * (1 + squareZeroGenX)
          = 1 + (squareZeroGenX + squareZeroGenX) + squareZeroGenX * squareZeroGenX := by
        noncomm_ring
      _ = 1 := by rw [squareZeroGenF2_add_self, squareZeroGenX_mul_self, add_zero, add_zero]
  exact ⟨⟨1 + squareZeroGenX, 1 + squareZeroGenX, hmul, hmul⟩, rfl⟩

/-- In $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$, $x \notin J(S)$ because $1 + y x$ is
not a unit. -/
theorem squareZeroGenX_notMem_jacobson :
    squareZeroGenX ∉ Ring.jacobson SquareZeroGenF2 := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro h
  have hu : IsUnit (1 + squareZeroGenY * squareZeroGenX) := h squareZeroGenY
  let E01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
  have hE01_sq : E01 ^ 2 = 0 := by
    ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [E01, Matrix.single]
  rcases hu.map (squareZeroGenLift E01 E10 hE01_sq) with ⟨v, hv⟩
  have hrow1 : ∀ j : Fin 2,
      (squareZeroGenLift E01 E10 hE01_sq (1 + squareZeroGenY * squareZeroGenX)) 1 j = 0 := by
    intro j
    rw [map_add, map_one, map_mul, squareZeroGenLift_genY, squareZeroGenLift_genX,
      Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases j
    · simp [E01, E10, Matrix.single]
    · simp [E01, E10, Matrix.single]; rfl
  have hmul := congr_arg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 1 1) v.val_inv
  rw [hv, Matrix.mul_apply, Fin.sum_univ_two, hrow1 0, hrow1 1, zero_mul, zero_mul, add_zero]
    at hmul
  exact zero_ne_one hmul

/-- The algebra $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$ is not a UJ ring. -/
theorem not_isUJRing_squareZeroGenF2 : ¬ IsUJRing SquareZeroGenF2 := by
  intro hUJ
  have hmem := @IsUJRing.sub_one_mem_jacobson _ _ hUJ _ isUnit_one_add_squareZeroGenX
  rw [add_sub_cancel_left] at hmem
  exact squareZeroGenX_notMem_jacobson hmem

/-- The algebra $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$ is nontrivial. -/
theorem nontrivial_squareZeroGenF2 : Nontrivial SquareZeroGenF2 :=
  (subsingleton_or_nontrivial SquareZeroGenF2).resolve_left fun h ↦
    not_isUJRing_squareZeroGenF2 (@instIsUJRingOfSubsingleton _ _ h)

/-! #### Faithful $2 \times 2$ matrix representation of $S$ over $\mathbb{F}_2\langle a, c \rangle$
and unit classification -/

noncomputable section SquareZeroGenF2UU

private abbrev FreeAlgAC : Type := MonoidAlgebra (ZMod 2) (FreeMonoid Bool)

private def genA : FreeAlgAC := MonoidAlgebra.single (FreeMonoid.of false) 1

private def genC : FreeAlgAC := MonoidAlgebra.single (FreeMonoid.of true) 1

private lemma freeAlgAC_add_self (f : FreeAlgAC) : f + f = 0 := by
  ext w
  simp [zmod_two_add_self]

private lemma matFreeAlgAC_add_self (M : Matrix (Fin 2) (Fin 2) FreeAlgAC) : M + M = 0 :=
  Matrix.ext fun i j ↦ freeAlgAC_add_self (M i j)

private def matRepX : Matrix (Fin 2) (Fin 2) FreeAlgAC :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def matRepY : Matrix (Fin 2) (Fin 2) FreeAlgAC :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then genA else if i = 1 ∧ j = 0 then genC else 0

private def matKernelK : Matrix (Fin 2) (Fin 2) FreeAlgAC :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then genA
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then genC
    else 0

private lemma matRepX_sq : matRepX ^ 2 = 0 := by
  ext i j
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [matRepX]

private def matPsi : SquareZeroGenF2 →+* Matrix (Fin 2) (Fin 2) FreeAlgAC :=
  squareZeroGenLift matRepX matRepY matRepX_sq

private lemma matPsi_genX : matPsi squareZeroGenX = matRepX :=
  squareZeroGenLift_genX matRepX matRepY matRepX_sq

private lemma matPsi_genY : matPsi squareZeroGenY = matRepY :=
  squareZeroGenLift_genY matRepX matRepY matRepX_sq

private def liftWord : List Bool → SquareZeroGenF2
  | [] => 1
  | [false] => squareZeroGenY
  | [true] => squareZeroGenX * squareZeroGenY
  | false :: b :: u => squareZeroGenY * liftWord (b :: u)
  | true :: b :: u => (squareZeroGenX * squareZeroGenY) * liftWord (b :: u)

private lemma genX_mul_liftWord_cons (b : Bool) (u : List Bool) :
    squareZeroGenX * liftWord (b :: u) =
      if b then 0 else liftWord (true :: u) := by
  cases b
  · cases u with
    | nil => rfl
    | cons b' u' =>
      change squareZeroGenX * (squareZeroGenY * liftWord (b' :: u')) =
        (squareZeroGenX * squareZeroGenY) * liftWord (b' :: u')
      rw [mul_assoc]
  · cases u with
    | nil =>
      change squareZeroGenX * (squareZeroGenX * squareZeroGenY) = 0
      rw [← mul_assoc, squareZeroGenX_mul_self, zero_mul]
    | cons b' u' =>
      change squareZeroGenX * ((squareZeroGenX * squareZeroGenY) * liftWord (b' :: u')) = 0
      rw [← mul_assoc, ← mul_assoc, squareZeroGenX_mul_self, zero_mul, zero_mul]

private lemma matPsi_liftWord_cons (b : Bool) (u : List Bool) :
    matPsi (liftWord (b :: u)) =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then MonoidAlgebra.single (FreeMonoid.ofList (b :: u)) 1
        else if i = 1 ∧ j = 0 then
          if b then 0 else MonoidAlgebra.single (FreeMonoid.ofList (true :: u)) 1
        else 0 := by
  induction u generalizing b with
  | nil =>
    cases b
    · change matPsi squareZeroGenY = _
      rw [matPsi_genY]; ext i j
      fin_cases i <;> fin_cases j <;> simp [matRepY, genA, genC]
    · change matPsi (squareZeroGenX * squareZeroGenY) = _
      rw [map_mul, matPsi_genX, matPsi_genY]; ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [matRepX, matRepY, genC]
  | cons b' u' ih =>
    cases b
    · change matPsi (squareZeroGenY * liftWord (b' :: u')) = _
      rw [map_mul, matPsi_genY, ih b']; ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [matRepY, genA, genC]
    · change matPsi ((squareZeroGenX * squareZeroGenY) * liftWord (b' :: u')) = _
      rw [map_mul, map_mul, matPsi_genX, matPsi_genY, ih b']; ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [matRepX, matRepY, Matrix.mul_apply, Fin.sum_univ_two, genC]

private lemma matPsi_liftWord_cons_mul_genX (b : Bool) (u : List Bool) :
    matPsi (liftWord (b :: u) * squareZeroGenX) =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 1 then MonoidAlgebra.single (FreeMonoid.ofList (b :: u)) 1
        else if i = 1 ∧ j = 1 then
          if b then 0 else MonoidAlgebra.single (FreeMonoid.ofList (true :: u)) 1
        else 0 := by
  rw [map_mul, matPsi_liftWord_cons, matPsi_genX]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [matRepX]

private def retractMat (M : Matrix (Fin 2) (Fin 2) FreeAlgAC) : SquareZeroGenF2 :=
  (M 0 0).coeff.sum (fun w r ↦ r • liftWord w.toList) +
    (M 0 1).coeff.sum (fun w r ↦ r • (liftWord w.toList * squareZeroGenX))

private lemma retractMat_zero : retractMat 0 = 0 := by
  have h00 : (0 : Matrix (Fin 2) (Fin 2) FreeAlgAC) 0 0 = 0 := rfl
  have h01 : (0 : Matrix (Fin 2) (Fin 2) FreeAlgAC) 0 1 = 0 := rfl
  simp [retractMat, h00, h01]

private lemma retractMat_add (M N : Matrix (Fin 2) (Fin 2) FreeAlgAC) :
    retractMat (M + N) = retractMat M + retractMat N := by
  have hs0 :
      ((M + N) 0 0).coeff.sum (fun w r ↦ r • liftWord w.toList) =
        (M 0 0).coeff.sum (fun w r ↦ r • liftWord w.toList) +
          (N 0 0).coeff.sum (fun w r ↦ r • liftWord w.toList) :=
    Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
  have hs1 :
      ((M + N) 0 1).coeff.sum (fun w r ↦ r • (liftWord w.toList * squareZeroGenX)) =
        (M 0 1).coeff.sum (fun w r ↦ r • (liftWord w.toList * squareZeroGenX)) +
          (N 0 1).coeff.sum (fun w r ↦ r • (liftWord w.toList * squareZeroGenX)) :=
    Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
  rw [retractMat, retractMat, retractMat, hs0, hs1]; abel

private lemma retractMat_neg (M : Matrix (Fin 2) (Fin 2) FreeAlgAC) :
    retractMat (-M) = -retractMat M := by
  have h1 : -M = M := (eq_neg_iff_add_eq_zero.mpr (matFreeAlgAC_add_self M)).symm
  have h2 : -retractMat M = retractMat M :=
    (eq_neg_iff_add_eq_zero.mpr (squareZeroGenF2_add_self (retractMat M))).symm
  rw [h1, h2]

private def basisAtoms : Set SquareZeroGenF2 :=
  {1, squareZeroGenX} ∪ {z | ∃ b u, z = liftWord (b :: u)} ∪
    {z | ∃ b u, z = liftWord (b :: u) * squareZeroGenX}

private lemma squareZeroGenF2_induction {motive : SquareZeroGenF2 → Prop}
    (zero : motive 0) (one : motive 1)
    (genX : motive squareZeroGenX) (genY : motive squareZeroGenY)
    (add : ∀ z w, motive z → motive w → motive (z + w))
    (mul : ∀ z w, motive z → motive w → motive (z * w))
    (z : SquareZeroGenF2) : motive z := by
  refine TwoSidedIdeal.Quotient.induction_on z fun a ↦ ?_
  induction a with
  | grade0 r =>
    rcases zmod_two_eq_zero_or_one r with rfl | rfl
    · rw [map_zero, map_zero]; exact zero
    · rw [map_one, TwoSidedIdeal.Quotient.mk_one]; exact one
  | grade1 b =>
    cases b
    · simpa [squareZeroGenX] using genX
    · simpa [squareZeroGenY] using genY
  | mul a₁ a₂ h₁ h₂ => rw [map_mul]; exact mul _ _ h₁ h₂
  | add a₁ a₂ h₁ h₂ => rw [map_add]; exact add _ _ h₁ h₂

private lemma mem_closure_basisAtoms (z : SquareZeroGenF2) :
    z ∈ AddSubgroup.closure basisAtoms := by
  let H : AddSubgroup SquareZeroGenF2 := AddSubgroup.closure basisAtoms
  have h1 : (1 : SquareZeroGenF2) ∈ H :=
    AddSubgroup.subset_closure (Or.inl (Or.inl (Or.inl rfl)))
  have hX : squareZeroGenX ∈ H :=
    AddSubgroup.subset_closure (Or.inl (Or.inl (Or.inr rfl)))
  have hW : ∀ b u, liftWord (b :: u) ∈ H := fun b u ↦
    AddSubgroup.subset_closure (Or.inl (Or.inr ⟨b, u, rfl⟩))
  have hWX : ∀ b u, liftWord (b :: u) * squareZeroGenX ∈ H := fun b u ↦
    AddSubgroup.subset_closure (Or.inr ⟨b, u, rfl⟩)
  have hmulX : ∀ m ∈ H, squareZeroGenX * m ∈ H := fun m hm ↦ by
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hm
    · rintro _ (((rfl | rfl) | ⟨b, u, rfl⟩) | ⟨b, u, rfl⟩)
      · rw [mul_one]; exact hX
      · rw [squareZeroGenX_mul_self]; exact H.zero_mem
      · rw [genX_mul_liftWord_cons]; cases b
        · exact hW true u
        · exact H.zero_mem
      · rw [← mul_assoc, genX_mul_liftWord_cons]; cases b
        · exact hWX true u
        · simp [H.zero_mem]
    · rw [mul_zero]; exact H.zero_mem
    · intro a b _ _ ha hb; rw [mul_add]; exact H.add_mem ha hb
    · intro a _ ha; rw [mul_neg]; exact H.neg_mem ha
  have hmulY : ∀ m ∈ H, squareZeroGenY * m ∈ H := fun m hm ↦ by
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hm
    · rintro _ (((rfl | rfl) | ⟨b, u, rfl⟩) | ⟨b, u, rfl⟩)
      · rw [mul_one]; exact hW false []
      · exact hWX false []
      · exact hW false (b :: u)
      · rw [← mul_assoc]; exact hWX false (b :: u)
    · rw [mul_zero]; exact H.zero_mem
    · intro a b _ _ ha hb; rw [mul_add]; exact H.add_mem ha hb
    · intro a _ ha; rw [mul_neg]; exact H.neg_mem ha
  have hall : ∀ a : SquareZeroGenF2, ∀ m ∈ H, a * m ∈ H := fun a ↦ by
    refine squareZeroGenF2_induction (motive := fun a ↦ ∀ m ∈ H, a * m ∈ H)
      ?_ ?_ hmulX hmulY ?_ ?_ a
    · intro m _; rw [zero_mul]; exact H.zero_mem
    · intro m hm; rwa [one_mul]
    · intro a₁ a₂ h₁ h₂ m hm; rw [add_mul]; exact H.add_mem (h₁ m hm) (h₂ m hm)
    · intro a₁ a₂ h₁ h₂ m hm; rw [mul_assoc]; exact h₁ _ (h₂ m hm)
  simpa using hall z 1 h1

private lemma retractMat_matPsi (z : SquareZeroGenF2) : retractMat (matPsi z) = z := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ (mem_closure_basisAtoms z)
  · rintro _ (((rfl | rfl) | ⟨b, u, rfl⟩) | ⟨b, u, rfl⟩)
    · rw [map_one]
      have h00 : ((1 : Matrix (Fin 2) (Fin 2) FreeAlgAC) 0 0) = 1 := rfl
      have h01 : ((1 : Matrix (Fin 2) (Fin 2) FreeAlgAC) 0 1) = 0 := rfl
      simp [retractMat, h00, h01, MonoidAlgebra.one_def, liftWord]
    · rw [matPsi_genX]
      have h00 : matRepX 0 0 = 0 := rfl
      have h01 : matRepX 0 1 = 1 := rfl
      simp [retractMat, h00, h01, MonoidAlgebra.one_def, liftWord]
    · rw [matPsi_liftWord_cons]; simp [retractMat]
    · rw [matPsi_liftWord_cons_mul_genX]; simp [retractMat]
  · rw [map_zero, retractMat_zero]
  · intro a b _ _ ha hb; rw [map_add, retractMat_add, ha, hb]
  · intro a _ ha; rw [map_neg, retractMat_neg, ha]

private lemma matPsi_injective : Function.Injective matPsi :=
  Function.LeftInverse.injective retractMat_matPsi

private def upperConstMat (lam mu : ZMod 2) : Matrix (Fin 2) (Fin 2) FreeAlgAC :=
  Matrix.of fun i j ↦
    if i = j then MonoidAlgebra.single 1 lam
    else if i = 0 ∧ j = 1 then MonoidAlgebra.single 1 mu
    else 0

private lemma matPsi_exists_upperConst_add_kernel (z : SquareZeroGenF2) :
    ∃ (lam mu : ZMod 2) (X : Matrix (Fin 2) (Fin 2) FreeAlgAC),
      matPsi z = upperConstMat lam mu + matKernelK * X := by
  have hz := mem_closure_basisAtoms z
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hz
  · rintro _ (((rfl | rfl) | ⟨b, u, rfl⟩) | ⟨b, u, rfl⟩)
    · refine ⟨1, 0, 0, ?_⟩
      rw [map_one, mul_zero, add_zero]; ext i j
      fin_cases i <;> fin_cases j <;> simp [upperConstMat, MonoidAlgebra.one_def]
    · refine ⟨0, 1, 0, ?_⟩
      rw [matPsi_genX, mul_zero, add_zero]; ext i j
      fin_cases i <;> fin_cases j <;> simp [matRepX, upperConstMat, MonoidAlgebra.one_def]
    · refine ⟨0, 0, Matrix.single (if b then 1 else 0) 0
          (MonoidAlgebra.single (FreeMonoid.ofList u) 1), ?_⟩
      rw [matPsi_liftWord_cons]; ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      cases b <;> fin_cases i <;> fin_cases j <;>
        simp [upperConstMat, matKernelK, Matrix.single, genA, genC]
    · refine ⟨0, 0, Matrix.single (if b then 1 else 0) 1
          (MonoidAlgebra.single (FreeMonoid.ofList u) 1), ?_⟩
      rw [matPsi_liftWord_cons_mul_genX]; ext i j
      rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      cases b <;> fin_cases i <;> fin_cases j <;>
        simp [upperConstMat, matKernelK, Matrix.single, genA, genC]
  · refine ⟨0, 0, 0, ?_⟩
    rw [map_zero, mul_zero, add_zero]; ext i j
    fin_cases i <;> fin_cases j <;> simp [upperConstMat]
  · rintro a b _ _ ⟨l₁, m₁, X₁, ha⟩ ⟨l₂, m₂, X₂, hb⟩
    refine ⟨l₁ + l₂, m₁ + m₂, X₁ + X₂, ?_⟩
    rw [map_add, ha, hb, mul_add]
    have huc : upperConstMat (l₁ + l₂) (m₁ + m₂) = upperConstMat l₁ m₁ + upperConstMat l₂ m₂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [upperConstMat]
    rw [huc]; abel
  · rintro a _ ⟨l, m, X, ha⟩
    have hneg : matPsi (-a) = matPsi a := by
      rw [map_neg]; exact (eq_neg_iff_add_eq_zero.mpr (matFreeAlgAC_add_self (matPsi a))).symm
    exact ⟨l, m, X, hneg.trans ha⟩

private def liftYR (W : FreeAlgAC) : SquareZeroGenF2 :=
  W.coeff.sum (fun w r ↦ r • (squareZeroGenY * liftWord w.toList))

private lemma matPsi_genX_mul_liftYR_mul_genX (W : FreeAlgAC) :
    matPsi (squareZeroGenX * liftYR W * squareZeroGenX) =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then genC * W else 0 := by
  have hterm : ∀ w : FreeMonoid Bool,
      matPsi (squareZeroGenX * (squareZeroGenY * liftWord w.toList) * squareZeroGenX) =
        Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then genC * MonoidAlgebra.single w 1 else 0 := by
    rintro ⟨l⟩
    cases l with
    | nil =>
      simp only [liftWord, mul_one, map_mul, matPsi_genX, matPsi_genY, FreeMonoid.ofList_nil,
        ← MonoidAlgebra.one_def, mul_one]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [matRepX, matRepY, Matrix.mul_apply, Fin.sum_univ_two]
    | cons b u =>
      have hy : squareZeroGenY * liftWord (b :: u) = liftWord (false :: b :: u) := rfl
      rw [hy, map_mul, map_mul, matPsi_genX, matPsi_liftWord_cons]
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [matRepX, Matrix.mul_apply, Fin.sum_univ_two, genC]
  have hexp :
      squareZeroGenX * liftYR W * squareZeroGenX =
        W.coeff.sum (fun w r ↦
          r • (squareZeroGenX * (squareZeroGenY * liftWord w.toList) * squareZeroGenX)) := by
    simp only [liftYR, Finsupp.mul_sum, Finsupp.sum_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, mul_assoc]
  rw [hexp, map_finsuppSum matPsi W.coeff _]
  refine Matrix.ext fun i j ↦ ?_
  simp only [Finsupp.sum, Matrix.sum_apply]
  have hcoeff : ∀ x ∈ W.coeff.support,
      (matPsi (W.coeff x •
        (squareZeroGenX * (squareZeroGenY * liftWord x.toList) * squareZeroGenX))) i j =
        if i = 0 ∧ j = 1 then genC * MonoidAlgebra.single x (W.coeff x) else 0 := by
    intro x _
    rcases zmod_two_eq_zero_or_one (W.coeff x) with h0 | h1
    · rw [h0, zero_smul, map_zero, Matrix.zero_apply, MonoidAlgebra.single_zero, mul_zero, ite_self]
    · rw [h1, one_smul, hterm x, Matrix.of_apply]
  rw [Finset.sum_congr rfl hcoeff]
  fin_cases i <;> fin_cases j
  · simp
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, and_self, ↓reduceIte,
      ← Finset.mul_sum]
    congr 1; rw [← Finsupp.sum]; exact MonoidAlgebra.sum_coeff_single W
  · simp
  · simp

private lemma matKernelK_00 : matKernelK 0 0 = genA := rfl
private lemma matKernelK_01 : matKernelK 0 1 = genC := rfl
private lemma matKernelK_10 : matKernelK 1 0 = genC := rfl
private lemma matKernelK_11 : matKernelK 1 1 = 0 := rfl

private lemma coeff_one_single_of_mul (b : Bool) (f : FreeAlgAC) :
    (MonoidAlgebra.single (FreeMonoid.of b) 1 * f).coeff 1 = 0 := by
  apply MonoidAlgebra.coeff_single_mul_of_forall_mul_ne
  intro d hd; have hlen := congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) hd; simp at hlen

private lemma coeff_one_matKernelK_mul (X : Matrix (Fin 2) (Fin 2) FreeAlgAC) (i j : Fin 2) :
    ((matKernelK * X) i j).coeff 1 = 0 := by
  fin_cases i
  · change ((matKernelK * X) 0 j).coeff 1 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, matKernelK_00, matKernelK_01, genA, genC,
      MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_one_single_of_mul,
      coeff_one_single_of_mul, add_zero]
  · change ((matKernelK * X) 1 j).coeff 1 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, matKernelK_10, matKernelK_11, zero_mul, add_zero,
      genC, coeff_one_single_of_mul]

private lemma single_of_mul_eq_zero {b : Bool} {f : FreeAlgAC}
    (h : MonoidAlgebra.single (FreeMonoid.of b) (1 : ZMod 2) * f = 0) : f = 0 := by
  ext w; simpa using congr_arg (fun g : FreeAlgAC ↦ g.coeff (FreeMonoid.of b * w)) h

private lemma matKernelK_mul_eq_zero {Z : Matrix (Fin 2) (Fin 2) FreeAlgAC}
    (h : matKernelK * Z = 0) : Z = 0 := by
  have h0 : ∀ j : Fin 2, Z 0 j = 0 := fun j ↦ by
    have h1j := congr_arg (fun M : Matrix (Fin 2) (Fin 2) FreeAlgAC ↦ M 1 j) h
    rw [Matrix.mul_apply, Fin.sum_univ_two, matKernelK_10, matKernelK_11, zero_mul, add_zero,
      Matrix.zero_apply] at h1j
    exact single_of_mul_eq_zero h1j
  have h1 : ∀ j : Fin 2, Z 1 j = 0 := fun j ↦ by
    have h0j := congr_arg (fun M : Matrix (Fin 2) (Fin 2) FreeAlgAC ↦ M 0 j) h
    rw [Matrix.mul_apply, Fin.sum_univ_two, matKernelK_00, matKernelK_01, h0 j, mul_zero,
      zero_add, Matrix.zero_apply] at h0j
    exact single_of_mul_eq_zero h0j
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  · exact h0 j
  · exact h1 j

private def degNat (f : FreeAlgAC) : ℕ :=
  f.coeff.support.sup (fun w ↦ w.toList.length + 1)

private lemma length_succ_le_degNat {f : FreeAlgAC} {w : FreeMonoid Bool}
    (hw : f.coeff w ≠ 0) : w.toList.length + 1 ≤ degNat f :=
  Finset.le_sup (f := fun u : FreeMonoid Bool ↦ u.toList.length + 1)
    (Finsupp.mem_support_iff.mpr hw)

private lemma coeff_eq_zero_of_degNat_le {f : FreeAlgAC} {w : FreeMonoid Bool}
    (h : degNat f ≤ w.toList.length) : f.coeff w = 0 := by
  by_contra hne; have := length_succ_le_degNat hne; omega

private lemma degNat_eq_zero_iff {f : FreeAlgAC} : degNat f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by ext w; exact coeff_eq_zero_of_degNat_le (by omega), fun h ↦ by simp [h, degNat]⟩

private lemma exists_word_of_degNat_eq_succ {f : FreeAlgAC} {d : ℕ}
    (h : degNat f = d + 1) :
    ∃ u : List Bool, u.length = d ∧ f.coeff (FreeMonoid.ofList u) = 1 := by
  have hne : f.coeff.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by simp [degNat, hemp] at h
  rcases Finset.exists_mem_eq_sup _ hne (fun w : FreeMonoid Bool ↦ w.toList.length + 1) with
    ⟨w, hw_mem, hw_eq⟩
  rw [← degNat, h] at hw_eq
  have hcoeff_ne : f.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw_mem
  have hcoeff_eq : f.coeff w = 1 :=
    (zmod_two_eq_zero_or_one (f.coeff w)).resolve_left hcoeff_ne
  exact ⟨w.toList, by omega, by simpa using hcoeff_eq⟩

private lemma exists_word_of_ne_zero {f : FreeAlgAC} (hf : f ≠ 0) :
    ∃ (d : ℕ) (u : List Bool),
      degNat f = d + 1 ∧ u.length = d ∧ f.coeff (FreeMonoid.ofList u) = 1 := by
  have hpos : 0 < degNat f := Nat.pos_of_ne_zero (fun h0 ↦ hf (degNat_eq_zero_iff.mp h0))
  obtain ⟨d, hd⟩ : ∃ d, degNat f = d + 1 := ⟨degNat f - 1, by omega⟩
  obtain ⟨u, hu_len, hu_coeff⟩ := exists_word_of_degNat_eq_succ hd
  exact ⟨d, u, hd, hu_len, hu_coeff⟩

private lemma degNat_add_le (f g : FreeAlgAC) :
    degNat (f + g) ≤ max (degNat f) (degNat g) := by
  classical
  rw [degNat, Finset.sup_le_iff]
  intro w hw
  have hmem : w ∈ f.coeff.support ∪ g.coeff.support := Finsupp.support_add hw
  rcases Finset.mem_union.mp hmem with hwf | hwg
  · exact le_trans (Finset.le_sup (f := fun u : FreeMonoid Bool ↦ u.toList.length + 1) hwf)
      (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun u : FreeMonoid Bool ↦ u.toList.length + 1) hwg)
      (le_max_right _ _)

private lemma coeff_single_of_mul_ofList_cons (b b' : Bool) (v : List Bool) (g : FreeAlgAC) :
    (MonoidAlgebra.single (FreeMonoid.of b) 1 * g).coeff (FreeMonoid.ofList (b' :: v)) =
      if b = b' then g.coeff (FreeMonoid.ofList v) else 0 := by
  by_cases hbb : b = b'
  · subst hbb
    simp only [↓reduceIte, FreeMonoid.ofList_cons, MonoidAlgebra.coeff_single_mul_mul, one_mul]
  · simp only [hbb, ↓reduceIte]
    apply MonoidAlgebra.coeff_single_mul_of_forall_mul_ne
    intro d hd
    have hlist := congr_arg FreeMonoid.toList hd
    simp [hbb] at hlist

private lemma degNat_mul_single_of_mul_le {f g : FreeAlgAC} {d₁ d₂ : ℕ} (b : Bool)
    (hf : degNat f ≤ d₁ + 1) (hg : degNat g ≤ d₂ + 1) :
    degNat (f * MonoidAlgebra.single (FreeMonoid.of b) 1 * g) ≤ d₁ + 1 + d₂ + 1 := by
  rw [mul_assoc, degNat, Finset.sup_le_iff]
  intro w hw
  have hne : (f * (MonoidAlgebra.single (FreeMonoid.of b) 1 * g)).coeff w ≠ 0 :=
    Finsupp.mem_support_iff.mp hw
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum] at hne
  obtain ⟨m₁, hm₁, hm₁_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.sum] at hm₁_ne
  obtain ⟨m₂, hm₂, hm₂_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm₁_ne
  split_ifs at hm₂_ne with hmul
  · have hl₁ : m₁.toList.length + 1 ≤ degNat f :=
      length_succ_le_degNat (Finsupp.mem_support_iff.mp hm₁)
    have hm₂_coeff : (MonoidAlgebra.single (FreeMonoid.of b) 1 * g).coeff m₂ ≠ 0 :=
      Finsupp.mem_support_iff.mp hm₂
    rcases m₂ with ⟨l₂⟩
    cases l₂ with
    | nil =>
      rw [FreeMonoid.ofList_nil, coeff_one_single_of_mul] at hm₂_coeff
      exact (hm₂_coeff rfl).elim
    | cons b' v =>
      rw [coeff_single_of_mul_ofList_cons] at hm₂_coeff
      split_ifs at hm₂_coeff with hbb
      · have hl₂ : v.length + 1 ≤ degNat g := length_succ_le_degNat hm₂_coeff
        have hw_len : w.toList.length = m₁.toList.length + (v.length + 1) := by
          rw [← hmul, FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_ofList,
            List.length_cons]
        omega
      · exact (hm₂_coeff rfl).elim
  · exact (hm₂_ne rfl).elim

private lemma coeff_mul_single_of_mul_at_split {f g : FreeAlgAC} {d₁ d₂ : ℕ}
    (b b₀ : Bool) (hf : degNat f ≤ d₁ + 1) (hg : degNat g ≤ d₂ + 1)
    {u₀ v₀ : List Bool} (hu₀ : u₀.length = d₁) (hv₀ : v₀.length = d₂) :
    (f * MonoidAlgebra.single (FreeMonoid.of b) 1 * g).coeff
        (FreeMonoid.ofList (u₀ ++ b₀ :: v₀)) =
      if b = b₀ then f.coeff (FreeMonoid.ofList u₀) * g.coeff (FreeMonoid.ofList v₀) else 0 := by
  classical
  rw [mul_assoc]
  let cg := MonoidAlgebra.single (FreeMonoid.of b) 1 * g
  let m₁₀ : FreeMonoid Bool := ⟨u₀⟩
  let m₂₀ : FreeMonoid Bool := ⟨b₀ :: v₀⟩
  let w : FreeMonoid Bool := ⟨u₀ ++ b₀ :: v₀⟩
  change (f * cg).coeff w = _
  have hcg_len : ∀ m₂ ∈ cg.coeff.support, m₂.toList.length ≤ d₂ + 1 := by
    rintro ⟨l₂⟩ hm₂
    have hne : cg.coeff (FreeMonoid.ofList l₂) ≠ 0 := Finsupp.mem_support_iff.mp hm₂
    cases l₂ with
    | nil => simp
    | cons b' v =>
      dsimp only [cg] at hne
      rw [coeff_single_of_mul_ofList_cons] at hne
      split_ifs at hne
      · have hv := length_succ_le_degNat hne
        simp only [List.length_cons] at hv ⊢
        omega
      · exact (hne rfl).elim
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
  rw [Finset.sum_eq_single m₁₀]
  · rw [Finsupp.sum, Finset.sum_eq_single m₂₀]
    · have hmul0 : m₁₀ * m₂₀ = w := rfl
      simp only [hmul0, ↓reduceIte]
      dsimp only [cg, m₁₀, m₂₀]
      change f.coeff (FreeMonoid.ofList u₀) *
        (MonoidAlgebra.single (FreeMonoid.of b) 1 * g).coeff (FreeMonoid.ofList (b₀ :: v₀)) = _
      rw [coeff_single_of_mul_ofList_cons]
      split_ifs <;> simp
    · intro m₂ _ hm₂_ne
      have hne : m₁₀ * m₂ ≠ w := by
        intro heq
        apply hm₂_ne
        have happ := congr_arg FreeMonoid.toList heq
        rw [FreeMonoid.toList_mul] at happ
        ext1
        exact List.append_cancel_left happ
      simp [hne]
    · intro hm₂_not
      rw [Finsupp.notMem_support_iff.mp hm₂_not, mul_zero, ite_self]
  · intro m₁ hm₁ hm₁_ne
    have hl₁ : m₁.toList.length ≤ d₁ := by
      have := length_succ_le_degNat (Finsupp.mem_support_iff.mp hm₁)
      omega
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
    have hne : m₁ * m₂ ≠ w := by
      intro hmul
      apply hm₁_ne
      have hl₂ : m₂.toList.length ≤ d₂ + 1 := hcg_len m₂ hm₂
      have hlen_eq : m₁.toList.length + m₂.toList.length = d₁ + (d₂ + 1) := by
        have := congr_arg (fun x : FreeMonoid Bool ↦ x.toList.length) hmul
        simpa [w, FreeMonoid.toList_mul, hu₀, hv₀] using this
      have hm₁_len : m₁.toList.length = u₀.length := by omega
      have happ := congr_arg FreeMonoid.toList hmul
      rw [FreeMonoid.toList_mul] at happ
      ext1
      exact (List.append_inj happ hm₁_len).1
    simp [hne]
  · intro hm₁_not
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun m₂ _ ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hm₁_not, zero_mul, ite_self]

private lemma mul_matKernelK_mul_apply (X Y : Matrix (Fin 2) (Fin 2) FreeAlgAC) (i j : Fin 2) :
    (X * matKernelK * Y) i j =
      X i 0 * genA * Y 0 j + X i 1 * genC * Y 0 j + X i 0 * genC * Y 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two, matKernelK_00, matKernelK_01, matKernelK_10,
    matKernelK_11]
  noncomm_ring

private def IsKernelUnitMat (X : Matrix (Fin 2) (Fin 2) FreeAlgAC) : Prop :=
  ∃ u : SquareZeroGenF2, IsUnit u ∧ matPsi u = 1 + matKernelK * X

private lemma upperConstMat_one_zero : upperConstMat 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperConstMat, MonoidAlgebra.one_def]

private lemma exists_partner_of_isKernelUnitMat {X : Matrix (Fin 2) (Fin 2) FreeAlgAC}
    (hX : IsKernelUnitMat X) :
    ∃ Y : Matrix (Fin 2) (Fin 2) FreeAlgAC,
      IsKernelUnitMat Y ∧ X + Y = X * matKernelK * Y := by
  rcases hX with ⟨u, ⟨u₀, rfl⟩, hu⟩
  rcases matPsi_exists_upperConst_add_kernel (↑u₀⁻¹ : SquareZeroGenF2) with ⟨lam, mu, Y, hv⟩
  have hprod : (1 + matKernelK * X) * (upperConstMat lam mu + matKernelK * Y) = 1 := by
    rw [← hu, ← hv, ← map_mul, Units.mul_inv, map_one]
  have hexp :
      (1 + matKernelK * X) * (upperConstMat lam mu + matKernelK * Y) =
        upperConstMat lam mu +
          matKernelK * (Y + X * (upperConstMat lam mu + matKernelK * Y)) := by
    noncomm_ring
  have hlam : lam = 1 := by
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) FreeAlgAC ↦ (M 0 0).coeff 1) hprod
    rw [hexp, Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_one_matKernelK_mul, add_zero] at h00
    have huc00 : (upperConstMat lam mu 0 0).coeff 1 = lam := by simp [upperConstMat]
    have hone00 : ((1 : Matrix (Fin 2) (Fin 2) FreeAlgAC) 0 0).coeff 1 = 1 := by
      change (1 : FreeAlgAC).coeff 1 = 1
      simp
    rwa [huc00, hone00] at h00
  have hmu : mu = 0 := by
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) FreeAlgAC ↦ (M 0 1).coeff 1) hprod
    rw [hexp, Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_one_matKernelK_mul, add_zero] at h01
    have huc01 : (upperConstMat lam mu 0 1).coeff 1 = mu := by simp [upperConstMat]
    have hone01 : ((1 : Matrix (Fin 2) (Fin 2) FreeAlgAC) 0 1).coeff 1 = 0 := by
      change (0 : FreeAlgAC).coeff 1 = 0
      simp
    rwa [huc01, hone01] at h01
  subst hlam hmu
  rw [upperConstMat_one_zero] at hv hprod
  refine ⟨Y, ⟨↑u₀⁻¹, u₀⁻¹.isUnit, hv⟩, ?_⟩
  have hrel : 1 + matKernelK * (X + Y + X * matKernelK * Y) = 1 := by
    calc
      1 + matKernelK * (X + Y + X * matKernelK * Y)
          = (1 + matKernelK * X) * (1 + matKernelK * Y) := by noncomm_ring
      _ = 1 := hprod
  have hker : matKernelK * (X + Y + X * matKernelK * Y) = 0 := by
    have := congr_arg (fun M ↦ (1 : Matrix (Fin 2) (Fin 2) FreeAlgAC) + M) hrel
    rwa [← add_assoc, matFreeAlgAC_add_self, zero_add] at this
  have hzero : X + Y + X * matKernelK * Y = 0 := matKernelK_mul_eq_zero hker
  calc
    X + Y = (X + Y + X * matKernelK * Y) + X * matKernelK * Y := by
      rw [add_assoc, matFreeAlgAC_add_self, add_zero]
    _ = X * matKernelK * Y := by rw [hzero, zero_add]

private lemma mat_add_entry (A B : Matrix (Fin 2) (Fin 2) FreeAlgAC) (i j : Fin 2) :
    (A + B) i j = A i j + B i j := rfl

private lemma isKernelUnitMat_shear {X : Matrix (Fin 2) (Fin 2) FreeAlgAC}
    (hX : IsKernelUnitMat X) (W : FreeAlgAC) :
    IsKernelUnitMat (X + Matrix.single 1 1 W + X * matKernelK * Matrix.single 1 1 W) := by
  rcases hX with ⟨u, hu, hpsi⟩
  let s : SquareZeroGenF2 := squareZeroGenX * liftYR W * squareZeroGenX
  have hs_sq : s * s = 0 := by
    dsimp only [s]
    calc
      (squareZeroGenX * liftYR W * squareZeroGenX) *
          (squareZeroGenX * liftYR W * squareZeroGenX)
          = squareZeroGenX * liftYR W * (squareZeroGenX * squareZeroGenX) *
              liftYR W * squareZeroGenX := by noncomm_ring
      _ = 0 := by simp
  have hs_unit : IsUnit (1 + s) := by
    have hmul : (1 + s) * (1 + s) = 1 := by
      calc
        (1 + s) * (1 + s) = 1 + (s + s) + s * s := by noncomm_ring
        _ = 1 := by rw [squareZeroGenF2_add_self, hs_sq, add_zero, add_zero]
    exact ⟨⟨1 + s, 1 + s, hmul, hmul⟩, rfl⟩
  have hpsi_s : matPsi s = matKernelK * Matrix.single 1 1 W := by
    dsimp only [s]
    rw [matPsi_genX_mul_liftYR_mul_genX]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [matKernelK_00, matKernelK_01, matKernelK_10, matKernelK_11, Matrix.single]
  refine ⟨u * (1 + s), hu.mul hs_unit, ?_⟩
  rw [map_mul, map_add, map_one, hpsi, hpsi_s]
  noncomm_ring

private def listWordsOfLen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (listWordsOfLen n).biUnion (fun l ↦ {false :: l, true :: l})

private lemma mem_listWordsOfLen {n : ℕ} {l : List Bool} :
    l ∈ listWordsOfLen n ↔ l.length = n := by
  induction n generalizing l with
  | zero =>
    simp [listWordsOfLen]
  | succ n ih =>
    cases l with
    | nil =>
      simp [listWordsOfLen]
    | cons b u =>
      simp only [listWordsOfLen, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨w, hw, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact ih.mp hw
      · intro hu
        refine ⟨u, ih.mpr hu, ?_⟩
        cases b <;> simp

private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → FreeMonoid Bool →₀ ZMod 2) (v : FreeMonoid Bool) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma degNat_Y10_le_of_entry00_eq {p q r t : FreeAlgAC} {dp dx dr B : ℕ}
    (up : List Bool) (hup_len : up.length = dp) (hup_coeff : p.coeff (FreeMonoid.ofList up) = 1)
    (hp : degNat p ≤ dp + 1) (hq : degNat q ≤ dx + 1) (hr : degNat r ≤ dr + 1)
    (hB_dr : dr ≤ B) (hB_dx : dx + dr ≤ dp + B)
    (heq : p + r = p * genA * r + q * genC * r + p * genC * t) :
    degNat t ≤ B + 1 := by
  by_contra hgt
  obtain ⟨dt, hdt, hdt_gt⟩ : ∃ dt, degNat t = dt + 1 ∧ B < dt :=
    ⟨degNat t - 1, by omega, by omega⟩
  obtain ⟨ut, hut_len, hut_coeff⟩ := exists_word_of_degNat_eq_succ hdt
  let w := FreeMonoid.ofList (up ++ true :: ut)
  have hlen : w.toList.length = dp + 1 + dt := by simp [w, hup_len, hut_len]; omega
  have hlhs : (p + r).coeff w = 0 := by
    have := degNat_add_le p r; exact coeff_eq_zero_of_degNat_le (by omega)
  have ht1 : (p * genA * r).coeff w = 0 := by
    have := degNat_mul_single_of_mul_le false hp hr
    exact coeff_eq_zero_of_degNat_le (by dsimp only [genA]; omega)
  have ht2 : (q * genC * r).coeff w = 0 := by
    have := degNat_mul_single_of_mul_le true hq hr
    exact coeff_eq_zero_of_degNat_le (by dsimp only [genC]; omega)
  have ht3 : (p * genC * t).coeff w = 1 := by
    dsimp only [w, genC]
    rw [coeff_mul_single_of_mul_at_split true true hp hdt.le hup_len hut_len]
    simp [hup_coeff, hut_coeff]
  have heval := congr_arg (fun f : FreeAlgAC ↦ f.coeff w) heq
  rw [hlhs] at heval
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, ht1, ht2, ht3] at heval
  simp at heval

private lemma entry00_eq_zero_of_isKernelUnitMat_aux :
    ∀ (n : ℕ) (X : Matrix (Fin 2) (Fin 2) FreeAlgAC),
      degNat (X 0 1) = n → IsKernelUnitMat X → X 0 0 = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro X hn hX
    by_contra hX00_ne
    obtain ⟨dp, up, hdp, hup_len, hup_coeff⟩ := exists_word_of_ne_zero hX00_ne
    obtain ⟨Y, _, hXY⟩ := exists_partner_of_isKernelUnitMat hX
    have h00_eq :
        X 0 0 + Y 0 0 =
          X 0 0 * genA * Y 0 0 + X 0 1 * genC * Y 0 0 + X 0 0 * genC * Y 1 0 := by
      have := congr_arg (fun M : Matrix (Fin 2) (Fin 2) FreeAlgAC ↦ M 0 0) hXY
      rwa [mat_add_entry, mul_matKernelK_mul_apply] at this
    have hY00_ne : Y 0 0 ≠ 0 := by
      intro hY00
      have h00_red := h00_eq
      rw [hY00, add_zero, mul_zero, mul_zero, zero_add, zero_add] at h00_red
      by_cases hY10 : Y 1 0 = 0
      · rw [hY10, mul_zero] at h00_red; exact hX00_ne h00_red
      · obtain ⟨dt, ut, hdt, hut_len, hut_coeff⟩ := exists_word_of_ne_zero hY10
        let w := FreeMonoid.ofList (up ++ true :: ut)
        have hlen : w.toList.length = dp + 1 + dt := by simp [w, hup_len, hut_len]; omega
        have hlhs : (X 0 0).coeff w = 0 := coeff_eq_zero_of_degNat_le (by omega)
        have hrhs : (X 0 0 * genC * Y 1 0).coeff w = 1 := by
          dsimp only [w, genC]
          rw [coeff_mul_single_of_mul_at_split true true hdp.le hdt.le hup_len hut_len]
          simp [hup_coeff, hut_coeff]
        have heval := congr_arg (fun f : FreeAlgAC ↦ f.coeff w) h00_red
        rw [hlhs, hrhs] at heval; exact zero_ne_one heval
    obtain ⟨dr, ur, hdr, hur_len, hur_coeff⟩ := exists_word_of_ne_zero hY00_ne
    by_cases hn_le : n ≤ dp + 1
    · have hX01_le : degNat (X 0 1) ≤ dp + 1 := hn ▸ hn_le
      have hY10_le : degNat (Y 1 0) ≤ dr + 1 :=
        degNat_Y10_le_of_entry00_eq up hup_len hup_coeff hdp.le hX01_le hdr.le
          (le_refl dr) (le_refl (dp + dr)) h00_eq
      let w := FreeMonoid.ofList (up ++ false :: ur)
      have hlen : w.toList.length = dp + 1 + dr := by simp [w, hup_len, hur_len]; omega
      have hlhs : (X 0 0 + Y 0 0).coeff w = 0 := by
        have := degNat_add_le (X 0 0) (Y 0 0); exact coeff_eq_zero_of_degNat_le (by omega)
      have ht1 : (X 0 0 * genA * Y 0 0).coeff w = 1 := by
        dsimp only [w, genA]
        rw [coeff_mul_single_of_mul_at_split false false hdp.le hdr.le hup_len hur_len]
        simp [hup_coeff, hur_coeff]
      have ht2 : (X 0 1 * genC * Y 0 0).coeff w = 0 := by
        dsimp only [w, genC]
        rw [coeff_mul_single_of_mul_at_split true false hX01_le hdr.le hup_len hur_len]; simp
      have ht3 : (X 0 0 * genC * Y 1 0).coeff w = 0 := by
        dsimp only [w, genC]
        rw [coeff_mul_single_of_mul_at_split true false hdp.le hY10_le hup_len hur_len]; simp
      have heval := congr_arg (fun f : FreeAlgAC ↦ f.coeff w) h00_eq
      rw [hlhs] at heval
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, ht1, ht2, ht3] at heval
      simp at heval
    · obtain ⟨dq, rfl, hdp_lt⟩ : ∃ dq, n = dq + 1 ∧ dp < dq := ⟨n - 1, by omega, by omega⟩
      have hY10_bound : degNat (Y 1 0) ≤ (dq - dp + dr) + 1 :=
        degNat_Y10_le_of_entry00_eq up hup_len hup_coeff hdp.le hn.le hdr.le
          (by omega) (by omega) h00_eq
      let dw := dq - dp - 1
      let W : FreeAlgAC :=
        ∑ l ∈ listWordsOfLen dw,
          MonoidAlgebra.single (FreeMonoid.ofList l)
            ((Y 1 0).coeff (FreeMonoid.ofList (l ++ true :: ur)))
      have hW_coeff : ∀ v : FreeMonoid Bool,
          W.coeff v =
            if v.toList.length = dw then
              (Y 1 0).coeff (FreeMonoid.ofList (v.toList ++ true :: ur))
            else 0 := by
        intro v
        simp only [W, MonoidAlgebra.coeff_sum, finsupp_finset_sum_apply,
          MonoidAlgebra.coeff_single]
        by_cases hv : v.toList.length = dw
        · simp only [hv, ↓reduceIte]
          rw [Finset.sum_eq_single v.toList]
          · simp
          · intro l _ hl_ne
            have hne_v : FreeMonoid.ofList l ≠ v := fun heq ↦
              hl_ne (congr_arg FreeMonoid.toList heq)
            exact Finsupp.single_eq_of_ne hne_v.symm
          · exact fun hnot ↦ (hnot (mem_listWordsOfLen.mpr hv)).elim
        · simp only [hv, ↓reduceIte]
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hne_v : FreeMonoid.ofList l ≠ v := fun heq ↦
            hv (by rw [← heq, FreeMonoid.toList_ofList]; exact mem_listWordsOfLen.mp hl)
          exact Finsupp.single_eq_of_ne hne_v.symm
      have hW_deg : degNat W ≤ dw + 1 := by
        rw [degNat, Finset.sup_le_iff]
        intro v hv
        have hne : W.coeff v ≠ 0 := Finsupp.mem_support_iff.mp hv
        rw [hW_coeff] at hne
        by_cases hlen : v.toList.length = dw
        · omega
        · simp [hlen] at hne
      have hdiff_deg : degNat (X 0 1 + X 0 0 * genC * W) < dq + 1 := by
        have hle_all : degNat (X 0 1 + X 0 0 * genC * W) ≤ dq + 1 := by
          have h1 := degNat_add_le (X 0 1) (X 0 0 * genC * W)
          have h2 := degNat_mul_single_of_mul_le true hdp.le hW_deg
          dsimp only [genC] at h1 ⊢; omega
        suffices hnot_eq : ∀ v : List Bool, v.length = dq →
            (X 0 1 + X 0 0 * genC * W).coeff (FreeMonoid.ofList v) = 0 by
          rw [Nat.lt_iff_le_and_ne]
          refine ⟨hle_all, fun heq ↦ ?_⟩
          obtain ⟨v, hv_len, hv_coeff⟩ := exists_word_of_degNat_eq_succ heq
          exact zero_ne_one ((hnot_eq v hv_len).symm.trans hv_coeff)
        intro v hv_len
        have hdrop_len : (v.drop dp).length = dw + 1 := by rw [List.length_drop, hv_len]; omega
        cases hdrop : v.drop dp with
        | nil => rw [hdrop] at hdrop_len; simp at hdrop_len
        | cons b₀ v₂ =>
          rw [hdrop, List.length_cons] at hdrop_len
          have hv₂_len : v₂.length = dw := by omega
          have hv₁_len : (v.take dp).length = dp := by rw [List.length_take, hv_len]; omega
          have hv_split : v = v.take dp ++ b₀ :: v₂ := by rw [← hdrop, List.take_append_drop]
          let w := FreeMonoid.ofList (v ++ true :: ur)
          have hw_len : w.toList.length = dq + 1 + dr := by simp [w, hv_len, hur_len]; omega
          have hlhs : (X 0 0 + Y 0 0).coeff w = 0 := by
            have := degNat_add_le (X 0 0) (Y 0 0); exact coeff_eq_zero_of_degNat_le (by omega)
          have ht1 : (X 0 0 * genA * Y 0 0).coeff w = 0 := by
            have := degNat_mul_single_of_mul_le false hdp.le hdr.le
            exact coeff_eq_zero_of_degNat_le (by dsimp only [genA]; omega)
          have ht2 : (X 0 1 * genC * Y 0 0).coeff w = (X 0 1).coeff (FreeMonoid.ofList v) := by
            dsimp only [w, genC]
            rw [coeff_mul_single_of_mul_at_split true true hn.le hdr.le hv_len hur_len]
            simp [hur_coeff]
          have hw_reassoc : w = FreeMonoid.ofList (v.take dp ++ b₀ :: (v₂ ++ true :: ur)) := by
            ext1; dsimp only [w]; conv_lhs => rw [hv_split]; simp
          have ht3 : (X 0 0 * genC * Y 1 0).coeff w =
              (X 0 0 * genC * W).coeff (FreeMonoid.ofList v) := by
            have htail_len : (v₂ ++ true :: ur).length = dq - dp + dr := by
              simp [hv₂_len, hur_len]; omega
            have hlhs3 :
                (X 0 0 * genC * Y 1 0).coeff w =
                  if true = b₀ then
                    (X 0 0).coeff (FreeMonoid.ofList (v.take dp)) *
                      (Y 1 0).coeff (FreeMonoid.ofList (v₂ ++ true :: ur))
                  else 0 := by
              rw [hw_reassoc]; dsimp only [genC]
              exact coeff_mul_single_of_mul_at_split true b₀ hdp.le hY10_bound hv₁_len htail_len
            have hrhs3 :
                (X 0 0 * genC * W).coeff (FreeMonoid.ofList v) =
                  if true = b₀ then
                    (X 0 0).coeff (FreeMonoid.ofList (v.take dp)) *
                      (Y 1 0).coeff (FreeMonoid.ofList (v₂ ++ true :: ur))
                  else 0 := by
              have hv_eq : FreeMonoid.ofList v = FreeMonoid.ofList (v.take dp ++ b₀ :: v₂) :=
                congr_arg FreeMonoid.ofList hv_split
              rw [hv_eq]; dsimp only [genC]
              rw [coeff_mul_single_of_mul_at_split true b₀ hdp.le hW_deg hv₁_len hv₂_len,
                hW_coeff (FreeMonoid.ofList v₂)]
              simp [hv₂_len]
            exact hlhs3.trans hrhs3.symm
          have heval := congr_arg (fun f : FreeAlgAC ↦ f.coeff w) h00_eq
          rw [hlhs] at heval
          simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, ht1, ht2, ht3, zero_add] at heval
          simpa [MonoidAlgebra.coeff_add] using heval.symm
      let X' := X + Matrix.single 1 1 W + X * matKernelK * Matrix.single 1 1 W
      have hX'_unit : IsKernelUnitMat X' := isKernelUnitMat_shear hX W
      have hX'_00 : X' 0 0 = X 0 0 := by
        dsimp only [X']; rw [mat_add_entry, mat_add_entry, mul_matKernelK_mul_apply]
        simp [Matrix.single]
      have hX'_01 : X' 0 1 = X 0 1 + X 0 0 * genC * W := by
        dsimp only [X']; rw [mat_add_entry, mat_add_entry, mul_matKernelK_mul_apply]
        simp [Matrix.single]
      have hX00_zero : X' 0 0 = 0 := ih (degNat (X' 0 1)) (hX'_01 ▸ hdiff_deg) X' rfl hX'_unit
      exact hX00_ne (hX'_00 ▸ hX00_zero)

private lemma eq_zero_of_add_eq_mul_genC_mul {f g : FreeAlgAC}
    (h : f + g = f * genC * g) : f = 0 := by
  by_contra hf
  obtain ⟨df, uf, hdf, huf_len, huf_coeff⟩ := exists_word_of_ne_zero hf
  have hg : g ≠ 0 := by rintro rfl; rw [add_zero, mul_zero] at h; exact hf h
  obtain ⟨dg, ug, hdg, hug_len, hug_coeff⟩ := exists_word_of_ne_zero hg
  let w := FreeMonoid.ofList (uf ++ true :: ug)
  have hlen : w.toList.length = df + 1 + dg := by simp [w, huf_len, hug_len]; omega
  have hlhs : (f + g).coeff w = 0 := by
    have := degNat_add_le f g; exact coeff_eq_zero_of_degNat_le (by omega)
  have hrhs : (f * genC * g).coeff w = 1 := by
    dsimp only [w, genC]
    rw [coeff_mul_single_of_mul_at_split true true hdf.le hdg.le huf_len hug_len]
    simp [huf_coeff, hug_coeff]
  have heval := congr_arg (fun p : FreeAlgAC ↦ p.coeff w) h
  rw [hlhs, hrhs] at heval; exact zero_ne_one heval

private lemma eq_single_11_of_isKernelUnitMat {X : Matrix (Fin 2) (Fin 2) FreeAlgAC}
    (hX : IsKernelUnitMat X) : X = Matrix.single 1 1 (X 1 1) := by
  have hX00 : X 0 0 = 0 := entry00_eq_zero_of_isKernelUnitMat_aux (degNat (X 0 1)) X rfl hX
  obtain ⟨Y, hY, hXY⟩ := exists_partner_of_isKernelUnitMat hX
  have hY00 : Y 0 0 = 0 := entry00_eq_zero_of_isKernelUnitMat_aux (degNat (Y 0 1)) Y rfl hY
  have hX01 : X 0 1 = 0 := by
    have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) FreeAlgAC ↦ M 0 1) hXY
    simp only [mat_add_entry, mul_matKernelK_mul_apply, hX00, zero_mul, zero_add, add_zero] at h01
    exact eq_zero_of_add_eq_mul_genC_mul h01
  have hX10 : X 1 0 = 0 := by
    have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) FreeAlgAC ↦ M 1 0) hXY
    simp only [mat_add_entry, mul_matKernelK_mul_apply, hY00, mul_zero, add_zero, zero_add] at h10
    exact eq_zero_of_add_eq_mul_genC_mul h10
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [Matrix.single] using hX00
  · simpa [Matrix.single] using hX01
  · simpa [Matrix.single] using hX10
  · simp [Matrix.single]

/-- The algebra $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$ is a UU ring: every unit $u$
satisfies $(u - 1)^2 = 0$. -/
theorem isUURing_squareZeroGenF2 : Ring.IsUURing SquareZeroGenF2 where
  isNilpotent_sub_one_of_isUnit u hu := by
    rcases hu with ⟨u₀, rfl⟩
    rcases matPsi_exists_upperConst_add_kernel (u₀ : SquareZeroGenF2) with ⟨lam, mu, X₀, hu₀⟩
    rcases matPsi_exists_upperConst_add_kernel (↑u₀⁻¹ : SquareZeroGenF2) with
      ⟨lam', mu', Y₀, hv₀⟩
    have hlam : lam = 1 := by
      have hprod :
          (upperConstMat lam mu + matKernelK * X₀) *
            (upperConstMat lam' mu' + matKernelK * Y₀) = 1 := by
        rw [← hu₀, ← hv₀, ← map_mul, Units.mul_inv, map_one]
      have hexp :
          (upperConstMat lam mu + matKernelK * X₀) *
            (upperConstMat lam' mu' + matKernelK * Y₀) =
            upperConstMat lam mu * upperConstMat lam' mu' +
              upperConstMat lam mu * (matKernelK * Y₀) +
              matKernelK * (X₀ * (upperConstMat lam' mu' + matKernelK * Y₀)) := by
        noncomm_ring
      have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) FreeAlgAC ↦ (M 0 0).coeff 1) hprod
      have hmid00 : ((upperConstMat lam mu * (matKernelK * Y₀)) 0 0).coeff 1 = 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp [upperConstMat, MonoidAlgebra.coeff_single_one_mul, coeff_one_matKernelK_mul]
      rw [hexp, mat_add_entry, mat_add_entry, MonoidAlgebra.coeff_add,
        MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hmid00,
        coeff_one_matKernelK_mul, add_zero, add_zero] at h00
      have huc : ((upperConstMat lam mu * upperConstMat lam' mu') 0 0).coeff 1 = lam * lam' := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        simp [upperConstMat]
      have hone : ((1 : Matrix (Fin 2) (Fin 2) FreeAlgAC) 0 0).coeff 1 = 1 := by
        change (1 : FreeAlgAC).coeff 1 = 1
        simp
      rw [huc, hone] at h00
      rcases zmod_two_eq_zero_or_one lam with rfl | rfl
      · simp at h00
      · rfl
    subst hlam
    let t : SquareZeroGenF2 := 1 + mu • squareZeroGenX
    have ht_inv : t * t = 1 := by
      dsimp only [t]
      rcases zmod_two_eq_zero_or_one mu with rfl | rfl
      · simp
      · simp only [one_smul]
        calc
          (1 + squareZeroGenX) * (1 + squareZeroGenX)
              = 1 + (squareZeroGenX + squareZeroGenX) + squareZeroGenX * squareZeroGenX := by
            noncomm_ring
          _ = 1 := by rw [squareZeroGenF2_add_self, squareZeroGenX_mul_self, add_zero, add_zero]
    have ht_unit : IsUnit t := ⟨⟨t, t, ht_inv, ht_inv⟩, rfl⟩
    have hpsi_t : matPsi t = upperConstMat 1 mu := by
      dsimp only [t]
      rcases zmod_two_eq_zero_or_one mu with rfl | rfl
      · simp [upperConstMat_one_zero]
      · simp only [one_smul, map_add, map_one, matPsi_genX]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [matRepX, upperConstMat, MonoidAlgebra.one_def]
    have huc_sq : upperConstMat 1 mu * upperConstMat 1 mu = 1 := by
      rw [← hpsi_t, ← map_mul, ht_inv, map_one]
    let X : Matrix (Fin 2) (Fin 2) FreeAlgAC := X₀ * upperConstMat 1 mu
    have hu₁_ker : IsKernelUnitMat X := by
      refine ⟨(u₀ : SquareZeroGenF2) * t, u₀.isUnit.mul ht_unit, ?_⟩
      rw [map_mul, hu₀, hpsi_t, add_mul, huc_sq, mul_assoc]
    have hX_eq : X = Matrix.single 1 1 (X 1 1) := eq_single_11_of_isKernelUnitMat hu₁_ker
    let s : SquareZeroGenF2 := squareZeroGenX * liftYR (X 1 1) * squareZeroGenX
    have hpsi_s : matPsi s = matKernelK * X := by
      dsimp only [s]
      rw [matPsi_genX_mul_liftYR_mul_genX, hX_eq]
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [matKernelK_00, matKernelK_01, matKernelK_10, matKernelK_11, Matrix.single]
    have hu₁_eq : (u₀ : SquareZeroGenF2) * t = 1 + s := by
      apply matPsi_injective
      rw [map_mul, hu₀, hpsi_t, add_mul, huc_sq, mul_assoc, map_add, map_one, hpsi_s]
    have hs_mul_genX : s * squareZeroGenX = 0 := by
      dsimp only [s]; rw [mul_assoc, squareZeroGenX_mul_self, mul_zero]
    have hgenX_mul_s : squareZeroGenX * s = 0 := by
      dsimp only [s]; rw [← mul_assoc, ← mul_assoc, squareZeroGenX_mul_self, zero_mul, zero_mul]
    have hs_mul_s : s * s = 0 := by
      dsimp only [s]
      calc
        (squareZeroGenX * liftYR (X 1 1) * squareZeroGenX) *
            (squareZeroGenX * liftYR (X 1 1) * squareZeroGenX)
            = (squareZeroGenX * liftYR (X 1 1)) * (squareZeroGenX * squareZeroGenX) *
                liftYR (X 1 1) * squareZeroGenX := by noncomm_ring
        _ = 0 := by simp
    have hu₀_eq : (u₀ : SquareZeroGenF2) = 1 + (mu • squareZeroGenX + s) := by
      calc
        (u₀ : SquareZeroGenF2) = ((u₀ : SquareZeroGenF2) * t) * t := by
          rw [mul_assoc, ht_inv, mul_one]
        _ = (1 + s) * (1 + mu • squareZeroGenX) := by rw [hu₁_eq]
        _ = 1 + (mu • squareZeroGenX + s) := by
          rcases zmod_two_eq_zero_or_one mu with rfl | rfl
          · simp
          · simp only [one_smul]
            calc
              (1 + s) * (1 + squareZeroGenX) = 1 + squareZeroGenX + s + s * squareZeroGenX := by
                noncomm_ring
              _ = 1 + (squareZeroGenX + s) := by rw [hs_mul_genX, add_zero, add_assoc]
    refine ⟨2, ?_⟩
    rw [hu₀_eq, add_sub_cancel_left, sq]
    rcases zmod_two_eq_zero_or_one mu with rfl | rfl
    · simp [hs_mul_s]
    · simp only [one_smul]
      calc
        (squareZeroGenX + s) * (squareZeroGenX + s)
            = squareZeroGenX * squareZeroGenX + squareZeroGenX * s +
                s * squareZeroGenX + s * s := by noncomm_ring
        _ = 0 := by rw [squareZeroGenX_mul_self, hgenX_mul_s, hs_mul_genX, hs_mul_s]; simp

/-- The algebra $S = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle$ is a UQ ring. -/
instance instIsUQRingSquareZeroGenF2 : IsUQRing SquareZeroGenF2 :=
  @isUQRing_of_isUURing _ _ isUURing_squareZeroGenF2

end SquareZeroGenF2UU

/-! ### The product ring $L = S \times K$: UQ, neither UJ nor UU -/

private lemma isUQRing_prod {A B : Type*} [Ring A] [Ring B] [IsUQRing A] [IsUQRing B] :
    IsUQRing (A × B) where
  isQuasinilpotent_sub_one u hu := by
    rw [Prod.isUnit_iff] at hu
    have hq1 : Ring.IsQuasinilpotent (u.1 - 1) := IsUQRing.isQuasinilpotent_sub_one hu.1
    have hq2 : Ring.IsQuasinilpotent (u.2 - 1) := IsUQRing.isQuasinilpotent_sub_one hu.2
    rw [Ring.isQuasinilpotent_iff_one_sub] at hq1 hq2 ⊢
    intro x hx
    have hx' := Ring.mem_commutant_iff.mp hx
    have hx1 : x.1 ∈ Ring.commutant (u.1 - 1) :=
      Ring.mem_commutant_iff.mpr (congr_arg Prod.fst hx')
    have hx2 : x.2 ∈ Ring.commutant (u.2 - 1) :=
      Ring.mem_commutant_iff.mpr (congr_arg Prod.snd hx')
    rw [Prod.isUnit_iff]
    exact ⟨hq1 x.1 hx1, hq2 x.2 hx2⟩

/-- The direct product $L = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle \times
\mathbb{F}_2\llbracket x \rrbracket$ is a UQ ring. -/
theorem isUQRing_squareZeroGenF2_prod_powerSeries :
    IsUQRing (SquareZeroGenF2 × (ZMod 2)⟦X⟧) :=
  isUQRing_prod

/-- The direct product $L = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle \times
\mathbb{F}_2\llbracket x \rrbracket$ is not a UJ ring. -/
theorem not_isUJRing_squareZeroGenF2_prod_powerSeries :
    ¬ IsUJRing (SquareZeroGenF2 × (ZMod 2)⟦X⟧) := by
  intro hUJ
  have hu : IsUnit ((1 + squareZeroGenX, 1) : SquareZeroGenF2 × (ZMod 2)⟦X⟧) :=
    Prod.isUnit_iff.mpr ⟨isUnit_one_add_squareZeroGenX, isUnit_one⟩
  have hmem := @IsUJRing.sub_one_mem_jacobson _ _ hUJ _ hu
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left] at hmem
  exact squareZeroGenX_notMem_jacobson <| by
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    simpa using (Prod.isUnit_iff.mp (hmem (y, 0))).1

/-- The direct product $L = \mathbb{F}_2\langle x, y \mid x^2 = 0 \rangle \times
\mathbb{F}_2\llbracket x \rrbracket$ is not a UU ring. -/
theorem not_isUURing_squareZeroGenF2_prod_powerSeries :
    ¬ Ring.IsUURing (SquareZeroGenF2 × (ZMod 2)⟦X⟧) := by
  intro hUU
  have huX : IsUnit (1 + (PowerSeries.X : (ZMod 2)⟦X⟧)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hu : IsUnit ((1, 1 + PowerSeries.X) : SquareZeroGenF2 × (ZMod 2)⟦X⟧) :=
    Prod.isUnit_iff.mpr ⟨isUnit_one, huX⟩
  have hnil := @Ring.IsUURing.isNilpotent_sub_one_of_isUnit _ _ hUU _ hu
  have hsnd : IsNilpotent (PowerSeries.X : (ZMod 2)⟦X⟧) := by
    simpa using hnil.map (RingHom.snd SquareZeroGenF2 (ZMod 2)⟦X⟧)
  exact not_isNilpotent_powerSeries_X_zmod_two hsnd

end Papers.arxiv_2402_15455

end
