module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehran Motiee, "A proof for a part of
   noncrossed product theorem", arXiv:2408.12711, https://arxiv.org/abs/2408.12711. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HahnSeries.Henselian
public import Mathlib.Algebra.Order.AddGroupWithTop
public import Mathlib.Algebra.Order.Group.PiLex
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.CentralSimple.Index

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.RingTheory.HahnSeries.EmbDomain
import TauCeti.RingTheory.Henselian.Quotient

/-!
# Mal'cev–Neumann Iterated Twisted Laurent Division Algebras

This module constructs and analyzes the iterated twisted Laurent (Mal'cev–Neumann) division
algebra $\Delta_{2r}(k; n_1, \dots, n_r)$ over a field $k$ under standard Lean axioms.

Given exponents $n : \mathrm{Fin}\, r \to \mathbb{N}$ and a root of unity $\zeta \in k^\times$
with factor roots $\zeta_{n_i} = \zeta^{\mathrm{lcm}(n_1, \dots, n_r) / n_i}$, the algebra
`IteratedLaurentDivAlg k n ζ` consists of formal series over the right-to-left lexicographically
ordered free abelian group `RlexIntVec r` ($\bigoplus_{i=1}^{2r} \mathbb{Z}$) whose support is
well-ordered, equipped with twisted convolution governed by the relations
$x_i a = a x_i$, $y_i a = a y_i$, $x_i x_j = x_j x_i$, $y_i y_j = y_j y_i$, $x_i y_j = y_j x_i$
($i \neq j$), and $x_i y_i = \zeta_{n_i} y_i x_i$.

## Main declarations

- `Papers.arxiv_2408_12711.RlexIntVec`: the value group $\bigoplus_{i=1}^{2r} \mathbb{Z}$
  ordered by the right-to-left lexicographic order, with generators `xBasis`, `yBasis` and
  coordinates `xExp`, `yExp`.
- `Papers.arxiv_2408_12711.zetaFactor`, `Papers.arxiv_2408_12711.cocycleFactor`: the factor
  roots $\zeta_{n_i}$ and bicharacter 2-cocycle governing monomial multiplication.
- `Papers.arxiv_2408_12711.IteratedLaurentDivAlg`: the Mal'cev–Neumann iterated twisted Laurent
  division algebra $\Delta_{2r}(k; n_1, \dots, n_r)$, equipped with `Ring`, `Algebra k`, and
  unconditional `DivisionRing` instances, generators `xGen` and `yGen`, and canonical valuation
  `minSuppVal`.
- `Papers.arxiv_2408_12711.centerValueSubgroup` and
  `Papers.arxiv_2408_12711.IteratedLaurentCenter`:
  the subgroup $\Gamma_F = \bigoplus_{i=1}^r (n_i \mathbb{Z} \oplus n_i \mathbb{Z})$ and central
  subfield $F = k((x_1^{n_1}))((y_1^{n_1}))\cdots((x_r^{n_r}))((y_r^{n_r}))$, together with
  `centerEquivHahnSeries`, `Algebra.IsCentral`, Henselianity of the restricted valuation on $F$,
  residue field isomorphism with $k$, explicit basis of rank $(\prod_i n_i)^2$, degree and Schur
  index $\prod_i n_i$, value group quotient $\bigoplus_{i=1}^r (\mathbb{Z}_{n_i} \oplus
  \mathbb{Z}_{n_i})$, and the valuation unit-kernel decomposition $\ker(v) = k^\times (1 +
  \mathfrak{m}_D)$.

## Source correspondence

- Lines 178–203 (`\eqref{e3}`, `\eqref{e1-1}`): `RlexIntVec`, `zetaFactor`, `cocycleFactor`,
  `IteratedLaurentDivAlg`, `xGen_mul_yGen_same`, `instDivisionRing`.
- Lines 196–210: `minSuppVal`, `centerValueSubgroup`, `IteratedLaurentCenter`,
  `iteratedLaurentCenter_eq_center`, `centerEquivHahnSeries`, `henselianLocalRing_centerValuation`,
  `residueFieldCenterEquiv`, `deg_iteratedLaurentDivAlg`, `index_iteratedLaurentDivAlg`,
  `valueGroupQuotientEquiv`.
- Lines 211–220 (`\eqref{e1-2}`): `monomialOne_eq_prod`, `exists_unit_minSuppVal_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_12711

open scoped Pointwise

universe u

/-! ### 1. Right-to-left lexicographic exponent group `RlexIntVec r` -/

/-- The additive group $\bigoplus_{i=1}^{2r} \mathbb{Z}$ of exponent tuples
$(i_1, j_1, \dots, i_r, j_r)$, ordered by right-to-left lexicographic comparison (`Colex` on
`Fin (2 * r) → ℤ`). -/
@[ext]
structure RlexIntVec (r : ℕ) : Type where
  /-- Underlying element of `Colex (Fin (2 * r) → ℤ)`. -/
  toColexVal : Colex (Fin (2 * r) → ℤ)

namespace RlexIntVec

/-- Underlying coordinate tuple of `α : RlexIntVec r` in `Fin (2 * r) → ℤ`. -/
def toFun {r : ℕ} (α : RlexIntVec r) : Fin (2 * r) → ℤ :=
  ofColex α.toColexVal

instance instZero (r : ℕ) : Zero (RlexIntVec r) := ⟨⟨0⟩⟩
instance instAdd (r : ℕ) : Add (RlexIntVec r) := ⟨fun a b ↦ ⟨a.toColexVal + b.toColexVal⟩⟩
instance instNeg (r : ℕ) : Neg (RlexIntVec r) := ⟨fun a ↦ ⟨-a.toColexVal⟩⟩
instance instSub (r : ℕ) : Sub (RlexIntVec r) := ⟨fun a b ↦ ⟨a.toColexVal - b.toColexVal⟩⟩
instance instNSMul (r : ℕ) : SMul ℕ (RlexIntVec r) := ⟨fun m a ↦ ⟨m • a.toColexVal⟩⟩
instance instZSMul (r : ℕ) : SMul ℤ (RlexIntVec r) := ⟨fun m a ↦ ⟨m • a.toColexVal⟩⟩

theorem toColexVal_injective {r : ℕ} : Function.Injective (toColexVal (r := r)) :=
  fun a b h ↦ by cases a; cases b; cases h; rfl

instance instAddCommGroup (r : ℕ) : AddCommGroup (RlexIntVec r) :=
  toColexVal_injective.addCommGroup toColexVal rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instLinearOrder (r : ℕ) : LinearOrder (RlexIntVec r) :=
  LinearOrder.lift' toColexVal toColexVal_injective

theorem lt_def {r : ℕ} {a b : RlexIntVec r} : a < b ↔ a.toColexVal < b.toColexVal := Iff.rfl
theorem le_def {r : ℕ} {a b : RlexIntVec r} : a ≤ b ↔ a.toColexVal ≤ b.toColexVal := Iff.rfl

instance instIsOrderedCancelAddMonoid (r : ℕ) :
    IsOrderedCancelAddMonoid (RlexIntVec r) where
  add_le_add_left a b hab c := by
    rw [le_def] at hab ⊢
    rcases hab with h | ⟨i, hi⟩
    · rw [toColexVal_injective h]
    · exact Or.inr ⟨i, fun j hji ↦ by
        change a.toColexVal j + c.toColexVal j = b.toColexVal j + c.toColexVal j
        rw [hi.1 j hji],
        by change a.toColexVal i + c.toColexVal i < b.toColexVal i + c.toColexVal i
           exact add_lt_add_left hi.2 (c.toColexVal i)⟩
  le_of_add_le_add_left a b c hab := by
    rw [le_def] at hab ⊢
    exact hab.elim (fun h ↦ (add_left_cancel h).le) fun ⟨i, hi⟩ ↦
      Or.inr ⟨i, fun j hj ↦ add_left_cancel (hi.1 j hj), lt_of_add_lt_add_left hi.2⟩

instance instIsOrderedAddMonoid (r : ℕ) : IsOrderedAddMonoid (RlexIntVec r) :=
  (instIsOrderedCancelAddMonoid r).toIsOrderedAddMonoid

end RlexIntVec

section RlexIntVec

variable {r : ℕ}

/-- Slot index `2 * i` in `Fin (2 * r)` corresponding to $x_i$. -/
def xSlot (i : Fin r) : Fin (2 * r) := ⟨2 * i.1, by omega⟩
/-- Slot index `2 * i + 1` in `Fin (2 * r)` corresponding to $y_i$. -/
def ySlot (i : Fin r) : Fin (2 * r) := ⟨2 * i.1 + 1, by omega⟩
theorem xSlot_def (i : Fin r) : xSlot i = ⟨2 * i.1, by omega⟩ := rfl
theorem ySlot_def (i : Fin r) : ySlot i = ⟨2 * i.1 + 1, by omega⟩ := rfl
@[simp] theorem xSlot_val (i : Fin r) : (xSlot i).1 = 2 * i.1 := rfl
@[simp] theorem ySlot_val (i : Fin r) : (ySlot i).1 = 2 * i.1 + 1 := rfl
theorem xSlot_lt_ySlot (i : Fin r) : xSlot i < ySlot i := by change 2 * i.1 < 2 * i.1 + 1; omega
theorem xSlot_ne_ySlot (i j : Fin r) : xSlot i ≠ ySlot j := fun h ↦ by
  have hv := congrArg Fin.val h; dsimp [xSlot, ySlot] at hv; omega
theorem xSlot_injective : Function.Injective (xSlot (r := r)) := fun i j h ↦ by
  ext; have hv := congrArg Fin.val h; dsimp [xSlot] at hv; omega
theorem ySlot_injective : Function.Injective (ySlot (r := r)) := fun i j h ↦ by
  ext; have hv := congrArg Fin.val h; dsimp [ySlot] at hv; omega

/-- Coordinate of $\alpha \in \bigoplus_{i=1}^{2r} \mathbb{Z}$ at $x_i$. -/
def xExp (α : RlexIntVec r) (i : Fin r) : ℤ := ofColex α.toColexVal (xSlot i)

/-- Coordinate of $\alpha \in \bigoplus_{i=1}^{2r} \mathbb{Z}$ at $y_i$. -/
def yExp (α : RlexIntVec r) (i : Fin r) : ℤ := ofColex α.toColexVal (ySlot i)

theorem xExp_def (α : RlexIntVec r) (i : Fin r) : xExp α i = ofColex α.toColexVal (xSlot i) :=
  rfl
theorem yExp_def (α : RlexIntVec r) (i : Fin r) : yExp α i = ofColex α.toColexVal (ySlot i) :=
  rfl

/-- Construct an element of `RlexIntVec r` from its $(x_i, y_i)$ exponent pairs. -/
def rlexOfPair (p : Fin r → ℤ × ℤ) : RlexIntVec r :=
  ⟨toColex fun k ↦ if k.1 % 2 = 0 then (p ⟨k.1 / 2, by omega⟩).1 else (p ⟨k.1 / 2, by omega⟩).2⟩

@[simp]
theorem toColexVal_rlexOfPair_apply (p : Fin r → ℤ × ℤ) (k : Fin (2 * r)) :
    (rlexOfPair p).toColexVal k =
      if k.1 % 2 = 0 then (p ⟨k.1 / 2, by omega⟩).1 else (p ⟨k.1 / 2, by omega⟩).2 :=
  rfl

@[simp, grind =]
theorem xExp_rlexOfPair (p : Fin r → ℤ × ℤ) (i : Fin r) : xExp (rlexOfPair p) i = (p i).1 := by
  have hmod : (2 * i.1) % 2 = 0 := by omega
  have hdiv : (⟨(2 * i.1) / 2, by omega⟩ : Fin r) = i := by ext; dsimp; omega
  dsimp [xExp, rlexOfPair, xSlot]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h, hdiv]

@[simp, grind =]
theorem yExp_rlexOfPair (p : Fin r → ℤ × ℤ) (i : Fin r) : yExp (rlexOfPair p) i = (p i).2 := by
  have hmod : (2 * i.1 + 1) % 2 ≠ 0 := by omega
  have hdiv : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin r) = i := by ext; dsimp; omega
  dsimp [yExp, rlexOfPair, ySlot]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod, hdiv]

@[ext]
theorem rlexIntVec_ext {α β : RlexIntVec r}
    (hx : ∀ i, xExp α i = xExp β i) (hy : ∀ i, yExp α i = yExp β i) : α = β := by
  apply RlexIntVec.toColexVal_injective
  apply ofColex.injective; funext k
  rcases Nat.mod_two_eq_zero_or_one k.1 with h0 | h1
  · rw [show k = xSlot ⟨k.1 / 2, by omega⟩ by ext; dsimp [xSlot]; omega]; exact hx _
  · rw [show k = ySlot ⟨k.1 / 2, by omega⟩ by ext; dsimp [ySlot]; omega]; exact hy _

@[simp]
theorem rlexOfPair_xExp_yExp (α : RlexIntVec r) :
    rlexOfPair (fun i ↦ (xExp α i, yExp α i)) = α := by ext i <;> simp

@[simp, grind =] theorem xExp_zero (i : Fin r) : xExp (0 : RlexIntVec r) i = 0 := rfl
@[simp, grind =] theorem yExp_zero (i : Fin r) : yExp (0 : RlexIntVec r) i = 0 := rfl
@[simp, grind =] theorem xExp_add (α β : RlexIntVec r) (i : Fin r) :
    xExp (α + β) i = xExp α i + xExp β i := rfl
@[simp, grind =] theorem yExp_add (α β : RlexIntVec r) (i : Fin r) :
    yExp (α + β) i = yExp α i + yExp β i := rfl
@[simp, grind =] theorem xExp_neg (α : RlexIntVec r) (i : Fin r) : xExp (-α) i = -xExp α i := rfl
@[simp, grind =] theorem yExp_neg (α : RlexIntVec r) (i : Fin r) : yExp (-α) i = -yExp α i := rfl
@[simp, grind =] theorem xExp_sub (α β : RlexIntVec r) (i : Fin r) :
    xExp (α - β) i = xExp α i - xExp β i := rfl
@[simp, grind =] theorem yExp_sub (α β : RlexIntVec r) (i : Fin r) :
    yExp (α - β) i = yExp α i - yExp β i := rfl
@[simp, grind =] theorem xExp_zsmul (m : ℤ) (α : RlexIntVec r) (i : Fin r) :
    xExp (m • α) i = m * xExp α i := rfl
@[simp, grind =] theorem yExp_zsmul (m : ℤ) (α : RlexIntVec r) (i : Fin r) :
    yExp (m • α) i = m * yExp α i := rfl
@[simp, grind =] theorem xExp_nsmul (m : ℕ) (α : RlexIntVec r) (i : Fin r) :
    xExp (m • α) i = (m : ℤ) * xExp α i := by rw [← natCast_zsmul, xExp_zsmul]
@[simp, grind =] theorem yExp_nsmul (m : ℕ) (α : RlexIntVec r) (i : Fin r) :
    yExp (m • α) i = (m : ℤ) * yExp α i := by rw [← natCast_zsmul, yExp_zsmul]

@[simp]
theorem xExp_sum {ι : Type*} (s : Finset ι) (f : ι → RlexIntVec r) (i : Fin r) :
    xExp (∑ a ∈ s, f a) i = ∑ a ∈ s, xExp (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem yExp_sum {ι : Type*} (s : Finset ι) (f : ι → RlexIntVec r) (i : Fin r) :
    yExp (∑ a ∈ s, f a) i = ∑ a ∈ s, yExp (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Standard basis vector of `RlexIntVec r` at $x_i$. -/
def xBasis (i : Fin r) : RlexIntVec r := ⟨toColex (Pi.single (xSlot i) 1)⟩

/-- Standard basis vector of `RlexIntVec r` at $y_i$. -/
def yBasis (i : Fin r) : RlexIntVec r := ⟨toColex (Pi.single (ySlot i) 1)⟩

@[simp, grind =] theorem xExp_xBasis (i j : Fin r) :
    xExp (xBasis i) j = if j = i then 1 else 0 := by
  simp [xExp, xBasis, Pi.single_apply, xSlot_injective.eq_iff]

@[simp, grind =] theorem yExp_xBasis (i j : Fin r) : yExp (xBasis i) j = 0 := by
  simp [yExp, xBasis, (xSlot_ne_ySlot i j).symm]

@[simp, grind =] theorem xExp_yBasis (i j : Fin r) : xExp (yBasis i) j = 0 := by
  simp [xExp, yBasis, xSlot_ne_ySlot j i]

@[simp, grind =] theorem yExp_yBasis (i j : Fin r) :
    yExp (yBasis i) j = if j = i then 1 else 0 := by
  simp [yExp, yBasis, Pi.single_apply, ySlot_injective.eq_iff]

theorem xBasis_pos (i : Fin r) : (0 : RlexIntVec r) < xBasis i := by
  rw [RlexIntVec.lt_def]
  change toColex (0 : Fin (2 * r) → ℤ) <
    toColex (Function.update (0 : Fin (2 * r) → ℤ) (xSlot i) 1)
  rw [Pi.lt_toColex_update_self_iff]; exact Int.zero_lt_one

theorem yBasis_pos (i : Fin r) : (0 : RlexIntVec r) < yBasis i := by
  rw [RlexIntVec.lt_def]
  change toColex (0 : Fin (2 * r) → ℤ) <
    toColex (Function.update (0 : Fin (2 * r) → ℤ) (ySlot i) 1)
  rw [Pi.lt_toColex_update_self_iff]; exact Int.zero_lt_one

theorem xBasis_lt_yBasis (i : Fin r) : xBasis i < yBasis i := by
  rw [RlexIntVec.lt_def]
  refine ⟨ySlot i, fun k hk ↦ ?_, by simp [xBasis, yBasis, (xSlot_ne_ySlot i i).symm]⟩
  have hkx : k ≠ xSlot i := fun hEq ↦ absurd (hEq ▸ hk) (not_lt_of_gt (xSlot_lt_ySlot i))
  simp [xBasis, yBasis, hkx, ne_of_gt hk]

/-- Every exponent vector decomposes into $(x_i, y_i)$ basis elements. -/
theorem sum_xExp_yExp_basis (α : RlexIntVec r) :
    ∑ i : Fin r, (xExp α i • xBasis i + yExp α i • yBasis i) = α := by ext j <;> simp

end RlexIntVec

/-! ### 2. Factor roots of unity and bicharacter 2-cocycle -/

section Cocycle

variable {k : Type u} [Field k] {r : ℕ}

/-- The $i$-th factor root of unity $\zeta_{n_i} = \zeta^{\mathrm{lcm}(n_1, \dots, n_r) / n_i}$
in $k^\times$. -/
def zetaFactor (n : Fin r → ℕ) (ζ : kˣ) (i : Fin r) : kˣ :=
  ζ ^ (Finset.univ.lcm n / n i)

theorem zetaFactor_def (n : Fin r → ℕ) (ζ : kˣ) (i : Fin r) :
    zetaFactor n ζ i = ζ ^ (Finset.univ.lcm n / n i) := rfl

@[simp, grind =]
theorem coe_zetaFactor (n : Fin r → ℕ) (ζ : kˣ) (i : Fin r) :
    (zetaFactor n ζ i : k) = (ζ : k) ^ (Finset.univ.lcm n / n i) := by simp [zetaFactor]

/-- When $n_j > 0$ for all $j$ and $\zeta$ is a primitive $\mathrm{lcm}(n_1, \dots, n_r)$-th root
of unity, $\zeta_{n_i}$ is a primitive $n_i$-th root of unity. -/
theorem isPrimitiveRoot_zetaFactor {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ j, 0 < n j) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) (i : Fin r) :
    IsPrimitiveRoot (zetaFactor n ζ i : k) (n i) := by
  have hdvd : n i ∣ Finset.univ.lcm n := Finset.dvd_lcm (Finset.mem_univ i)
  have hlcm_pos : 0 < Finset.univ.lcm n := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨j, -, hj⟩ := Finset.lcm_eq_zero_iff.mp h0; exact (hn j).ne' hj
  rw [coe_zetaFactor]
  exact hζ.pow hlcm_pos (Nat.div_mul_cancel hdvd).symm

/-- When $n_j \ge 2$ for all $j$ and $\zeta$ is a primitive $\mathrm{lcm}(n_1, \dots, n_r)$-th
root of unity, $\zeta_{n_i}$ is a primitive $n_i$-th root of unity. -/
theorem isPrimitiveRoot_zetaFactor_of_two_le {n : Fin r → ℕ} {ζ : kˣ}
    (hn : ∀ j, 2 ≤ n j) (hζ : IsPrimitiveRoot (ζ : k) (Finset.univ.lcm n)) (i : Fin r) :
    IsPrimitiveRoot (zetaFactor n ζ i : k) (n i) :=
  isPrimitiveRoot_zetaFactor (fun j ↦ by have := hn j; omega) hζ i

/-- The bicharacter 2-cocycle $\sigma(\alpha, \beta) = \prod_{i=1}^r \zeta_{n_i}^{-j_i i'_i}$. -/
def cocycleFactor (n : Fin r → ℕ) (ζ : kˣ) (α β : RlexIntVec r) : kˣ :=
  ∏ i : Fin r, zetaFactor n ζ i ^ (-(yExp α i * xExp β i))

theorem cocycleFactor_def (n : Fin r → ℕ) (ζ : kˣ) (α β : RlexIntVec r) :
    cocycleFactor n ζ α β = ∏ i : Fin r, zetaFactor n ζ i ^ (-(yExp α i * xExp β i)) := rfl

@[simp, grind =] theorem cocycleFactor_zero_left (n : Fin r → ℕ) (ζ : kˣ) (β : RlexIntVec r) :
    cocycleFactor n ζ 0 β = 1 := by simp [cocycleFactor]

@[simp, grind =] theorem cocycleFactor_zero_right (n : Fin r → ℕ) (ζ : kˣ) (α : RlexIntVec r) :
    cocycleFactor n ζ α 0 = 1 := by simp [cocycleFactor]

theorem cocycleFactor_add_left (n : Fin r → ℕ) (ζ : kˣ) (α α' β : RlexIntVec r) :
    cocycleFactor n ζ (α + α') β = cocycleFactor n ζ α β * cocycleFactor n ζ α' β := by
  simp only [cocycleFactor, yExp_add, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← zpow_add]; congr 1; ring

theorem cocycleFactor_add_right (n : Fin r → ℕ) (ζ : kˣ) (α β β' : RlexIntVec r) :
    cocycleFactor n ζ α (β + β') = cocycleFactor n ζ α β * cocycleFactor n ζ α β' := by
  simp only [cocycleFactor, xExp_add, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← zpow_add]; congr 1; ring

theorem cocycleFactor_neg_left (n : Fin r → ℕ) (ζ : kˣ) (α β : RlexIntVec r) :
    cocycleFactor n ζ (-α) β = (cocycleFactor n ζ α β)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← cocycleFactor_add_left, neg_add_cancel,
    cocycleFactor_zero_left])

theorem cocycleFactor_neg_right (n : Fin r → ℕ) (ζ : kˣ) (α β : RlexIntVec r) :
    cocycleFactor n ζ α (-β) = (cocycleFactor n ζ α β)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← cocycleFactor_add_right, neg_add_cancel,
    cocycleFactor_zero_right])

/-- The 2-cocycle associativity identity. -/
theorem cocycleFactor_assoc (n : Fin r → ℕ) (ζ : kˣ) (α β γ : RlexIntVec r) :
    cocycleFactor n ζ α β * cocycleFactor n ζ (α + β) γ =
      cocycleFactor n ζ α (β + γ) * cocycleFactor n ζ β γ := by
  rw [cocycleFactor_add_left, cocycleFactor_add_right]; ac_rfl

@[simp] theorem cocycleFactor_xBasis_left (n : Fin r → ℕ) (ζ : kˣ) (i : Fin r) (β : RlexIntVec r) :
    cocycleFactor n ζ (xBasis i) β = 1 := by simp [cocycleFactor]

@[simp] theorem cocycleFactor_yBasis_right (n : Fin r → ℕ) (ζ : kˣ) (α : RlexIntVec r) (i : Fin r) :
    cocycleFactor n ζ α (yBasis i) = 1 := by simp [cocycleFactor]

theorem cocycleFactor_yBasis_xBasis_of_ne (n : Fin r → ℕ) (ζ : kˣ) {i j : Fin r} (hij : i ≠ j) :
    cocycleFactor n ζ (yBasis i) (xBasis j) = 1 := by
  unfold cocycleFactor
  refine Finset.prod_eq_one fun l _ ↦ ?_
  by_cases hli : l = i
  · subst hli; simp [hij]
  · simp [hli]

@[simp]
theorem cocycleFactor_yBasis_xBasis_same (n : Fin r → ℕ) (ζ : kˣ) (i : Fin r) :
    cocycleFactor n ζ (yBasis i) (xBasis i) = (zetaFactor n ζ i)⁻¹ := by
  unfold cocycleFactor
  rw [Finset.prod_eq_single i]
  · simp
  · intro l _ hli; simp [hli]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem cocycleFactor_xBasis_right (n : Fin r → ℕ) (ζ : kˣ) (α : RlexIntVec r) (i : Fin r) :
    cocycleFactor n ζ α (xBasis i) = zetaFactor n ζ i ^ (-yExp α i) := by
  unfold cocycleFactor
  rw [Finset.prod_eq_single i]
  · simp
  · intro l _ hli; simp [hli]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem cocycleFactor_yBasis_left (n : Fin r → ℕ) (ζ : kˣ) (i : Fin r) (α : RlexIntVec r) :
    cocycleFactor n ζ (yBasis i) α = zetaFactor n ζ i ^ (-xExp α i) := by
  unfold cocycleFactor
  rw [Finset.prod_eq_single i]
  · simp
  · intro l _ hli; simp [hli]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end Cocycle

/-! ### 3. Mal'cev–Neumann twisted Laurent series `IteratedLaurentDivAlg` -/

/-- The Mal'cev–Neumann iterated twisted Laurent series algebra
$\Delta_{2r}(k; n_1, \dots, n_r)$, consisting of formal series over `RlexIntVec r` with
coefficients in $k$ whose support is partially well-ordered. -/
@[ext]
structure IteratedLaurentDivAlg (k : Type u) [Field k] {r : ℕ} (n : Fin r → ℕ) (ζ : kˣ) :
    Type u where
  /-- Coefficient of the formal series at exponent $\alpha \in \bigoplus_{i=1}^{2r} \mathbb{Z}$. -/
  coeff : RlexIntVec r → k
  /-- Well-orderedness of the support of `coeff`. -/
  isPWO_support' : (Function.support coeff).IsPWO

namespace IteratedLaurentDivAlg

section RingAndAlgebra

variable {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ} {ζ : kˣ}

/-- Support $\mathrm{supp}(f) = \{\alpha \mid f_\alpha \neq 0\}$ of a series in
`IteratedLaurentDivAlg k n ζ`. -/
def support (f : IteratedLaurentDivAlg k n ζ) : Set (RlexIntVec r) := Function.support f.coeff

theorem support_def (f : IteratedLaurentDivAlg k n ζ) : f.support = Function.support f.coeff := rfl

@[simp, grind =] theorem mem_support (f : IteratedLaurentDivAlg k n ζ) (α : RlexIntVec r) :
    α ∈ f.support ↔ f.coeff α ≠ 0 := Iff.rfl

theorem isPWO_support (f : IteratedLaurentDivAlg k n ζ) : f.support.IsPWO := f.isPWO_support'
theorem isWF_support (f : IteratedLaurentDivAlg k n ζ) : f.support.IsWF := f.isPWO_support.isWF

instance instZero : Zero (IteratedLaurentDivAlg k n ζ) where zero := ⟨0, by simp⟩

@[simp, grind =] theorem zero_coeff (α : RlexIntVec r) :
    (0 : IteratedLaurentDivAlg k n ζ).coeff α = 0 := rfl

@[simp] theorem support_zero : (0 : IteratedLaurentDivAlg k n ζ).support = ∅ := by ext; simp

theorem support_nonempty_iff {f : IteratedLaurentDivAlg k n ζ} :
    f.support.Nonempty ↔ f ≠ 0 := by
  constructor
  · rintro ⟨α, hα⟩ rfl; exact hα rfl
  · intro hf; by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hf; ext α; by_contra hne
    have : α ∈ (∅ : Set (RlexIntVec r)) := hemp ▸ hne
    exact this

instance instAdd : Add (IteratedLaurentDivAlg k n ζ) where
  add f g := ⟨f.coeff + g.coeff,
    (f.isPWO_support.union g.isPWO_support).mono (Function.support_add f.coeff g.coeff)⟩

@[simp, grind =] theorem add_coeff (f g : IteratedLaurentDivAlg k n ζ) (α : RlexIntVec r) :
    (f + g).coeff α = f.coeff α + g.coeff α := rfl

theorem support_add_subset (f g : IteratedLaurentDivAlg k n ζ) :
    (f + g).support ⊆ f.support ∪ g.support := Function.support_add f.coeff g.coeff

instance instNeg : Neg (IteratedLaurentDivAlg k n ζ) where
  neg f := ⟨-f.coeff, by rw [Function.support_neg]; exact f.isPWO_support⟩

@[simp, grind =] theorem neg_coeff (f : IteratedLaurentDivAlg k n ζ) (α : RlexIntVec r) :
    (-f).coeff α = -f.coeff α := rfl

@[simp] theorem support_neg (f : IteratedLaurentDivAlg k n ζ) : (-f).support = f.support :=
  Function.support_neg f.coeff

instance instSub : Sub (IteratedLaurentDivAlg k n ζ) where
  sub f g := ⟨f.coeff - g.coeff,
    (f.isPWO_support.union g.isPWO_support).mono (Function.support_sub f.coeff g.coeff)⟩

@[simp, grind =] theorem sub_coeff (f g : IteratedLaurentDivAlg k n ζ) (α : RlexIntVec r) :
    (f - g).coeff α = f.coeff α - g.coeff α := rfl

theorem support_sub_subset (f g : IteratedLaurentDivAlg k n ζ) :
    (f - g).support ⊆ f.support ∪ g.support := Function.support_sub f.coeff g.coeff

instance instSMul {M : Type*} [SMulZeroClass M k] : SMul M (IteratedLaurentDivAlg k n ζ) where
  smul c f := ⟨c • f.coeff, f.isPWO_support.mono (Function.support_const_smul_subset c f.coeff)⟩

@[simp, grind =] theorem smul_coeff {M : Type*} [SMulZeroClass M k] (c : M)
    (f : IteratedLaurentDivAlg k n ζ) (α : RlexIntVec r) :
    (c • f).coeff α = c • f.coeff α := rfl

instance instAddCommGroup : AddCommGroup (IteratedLaurentDivAlg k n ζ) where
  add_assoc a b c := by ext α; exact add_assoc _ _ _
  zero_add a := by ext α; exact zero_add _
  add_zero a := by ext α; exact add_zero _
  add_comm a b := by ext α; exact add_comm _ _
  neg_add_cancel a := by ext α; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext α; exact sub_eq_add_neg _ _
  nsmul m a := m • a
  nsmul_zero a := by ext α; exact zero_nsmul _
  nsmul_succ m a := by ext α; exact succ_nsmul _ _
  zsmul m a := m • a
  zsmul_zero' a := by ext α; exact zero_zsmul _
  zsmul_succ' m a := by ext α; exact SubNegMonoid.zsmul_succ' m (a.coeff α)
  zsmul_neg' m a := by ext α; exact SubNegMonoid.zsmul_neg' m (a.coeff α)

/-- Single-term monomial $a x^\alpha$ in `IteratedLaurentDivAlg k n ζ`. -/
noncomputable def monomial (α : RlexIntVec r) (a : k) : IteratedLaurentDivAlg k n ζ where
  coeff β := @ite _ (β = α) (Classical.propDecidable _) a 0
  isPWO_support' := (Set.isPWO_singleton α).mono fun β hβ ↦ by
    rw [Set.mem_singleton_iff]; by_contra hne; exact hβ (by classical simp [hne])

theorem monomial_coeff (α β : RlexIntVec r) (a : k) [Decidable (β = α)] :
    (monomial α a : IteratedLaurentDivAlg k n ζ).coeff β = if β = α then a else 0 := by
  change @ite _ (β = α) (Classical.propDecidable _) a 0 = if β = α then a else 0; congr

@[simp, grind =] theorem monomial_coeff_same (α : RlexIntVec r) (a : k) :
    (monomial α a : IteratedLaurentDivAlg k n ζ).coeff α = a := by classical simp [monomial_coeff]

@[simp, grind =] theorem monomial_coeff_of_ne {α β : RlexIntVec r} (h : β ≠ α) (a : k) :
    (monomial α a : IteratedLaurentDivAlg k n ζ).coeff β = 0 := by
  classical simp [monomial_coeff, h]

theorem monomial_injective (α : RlexIntVec r) :
    Function.Injective (monomial α : k → IteratedLaurentDivAlg k n ζ) :=
  fun a b h ↦ by rw [← monomial_coeff_same (n := n) (ζ := ζ) α a, h, monomial_coeff_same]

@[simp, grind =] theorem monomial_zero_right (α : RlexIntVec r) :
    (monomial α 0 : IteratedLaurentDivAlg k n ζ) = 0 := by ext β; classical simp [monomial_coeff]

@[simp, grind =] theorem monomial_eq_zero_iff {α : RlexIntVec r} {a : k} :
    (monomial α a : IteratedLaurentDivAlg k n ζ) = 0 ↔ a = 0 :=
  ⟨fun h ↦ monomial_injective α (h.trans (monomial_zero_right α).symm),
    fun h ↦ h ▸ monomial_zero_right α⟩

theorem monomial_add (α : RlexIntVec r) (a b : k) :
    (monomial α (a + b) : IteratedLaurentDivAlg k n ζ) = monomial α a + monomial α b := by
  ext β; classical by_cases h : β = α <;> simp [h]

theorem monomial_neg (α : RlexIntVec r) (a : k) :
    (monomial α (-a) : IteratedLaurentDivAlg k n ζ) = -monomial α a := by
  ext β; classical by_cases h : β = α <;> simp [h]

theorem support_monomial_subset (α : RlexIntVec r) (a : k) :
    (monomial α a : IteratedLaurentDivAlg k n ζ).support ⊆ {α} := fun β hβ ↦ by
  rw [Set.mem_singleton_iff]; by_contra hne; exact hβ (monomial_coeff_of_ne hne a)

@[simp] theorem support_monomial_of_ne_zero (α : RlexIntVec r) {a : k} (ha : a ≠ 0) :
    (monomial α a : IteratedLaurentDivAlg k n ζ).support = {α} :=
  Set.Subset.antisymm (support_monomial_subset α a) (by simp [ha])

/-- Monic monomial $x^\alpha = 1 \cdot x^\alpha$ in `IteratedLaurentDivAlg k n ζ`. -/
noncomputable def monomialOne (α : RlexIntVec r) : IteratedLaurentDivAlg k n ζ := monomial α 1

theorem monomialOne_def (α : RlexIntVec r) :
    (monomialOne α : IteratedLaurentDivAlg k n ζ) = monomial α 1 := rfl

@[simp] theorem monomialOne_ne_zero (α : RlexIntVec r) :
    (monomialOne α : IteratedLaurentDivAlg k n ζ) ≠ 0 := by
  rw [monomialOne_def, ne_eq, monomial_eq_zero_iff]; exact one_ne_zero

@[simp] theorem support_monomialOne (α : RlexIntVec r) :
    (monomialOne α : IteratedLaurentDivAlg k n ζ).support = {α} :=
  support_monomial_of_ne_zero α one_ne_zero

noncomputable instance instOne : One (IteratedLaurentDivAlg k n ζ) where one := monomial 0 1
theorem one_def : (1 : IteratedLaurentDivAlg k n ζ) = monomial 0 1 := rfl

@[simp] theorem monomialOne_zero : (monomialOne 0 : IteratedLaurentDivAlg k n ζ) = 1 := rfl
@[simp, grind =] theorem one_coeff_zero : (1 : IteratedLaurentDivAlg k n ζ).coeff 0 = 1 :=
  monomial_coeff_same 0 1
@[simp, grind =] theorem one_coeff_of_ne {α : RlexIntVec r} (h : α ≠ 0) :
    (1 : IteratedLaurentDivAlg k n ζ).coeff α = 0 := monomial_coeff_of_ne h 1
@[simp] theorem support_one : (1 : IteratedLaurentDivAlg k n ζ).support = {0} :=
  support_monomial_of_ne_zero 0 one_ne_zero

noncomputable instance instNatCast : NatCast (IteratedLaurentDivAlg k n ζ) where
  natCast m := monomial 0 (m : k)
noncomputable instance instIntCast : IntCast (IteratedLaurentDivAlg k n ζ) where
  intCast m := monomial 0 (m : k)

noncomputable instance instAddCommGroupWithOne :
    AddCommGroupWithOne (IteratedLaurentDivAlg k n ζ) where
  natCast_zero := by change monomial 0 ((0 : ℕ) : k) = 0; rw [Nat.cast_zero, monomial_zero_right]
  natCast_succ m := by
    change monomial 0 ((m + 1 : ℕ) : k) = monomial 0 (m : k) + 1
    rw [Nat.cast_succ, monomial_add, one_def]
  intCast_ofNat m := by
    change monomial 0 ((Int.ofNat m : ℤ) : k) = monomial 0 (m : k)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  intCast_negSucc m := by
    change monomial 0 (Int.negSucc m : k) = -monomial 0 ((m + 1 : ℕ) : k)
    rw [Int.cast_negSucc, monomial_neg]

noncomputable instance instMul : Mul (IteratedLaurentDivAlg k n ζ) where
  mul f g :=
    { coeff := fun γ ↦
        ∑ uv ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support γ,
          f.coeff uv.1 * g.coeff uv.2 * (cocycleFactor n ζ uv.1 uv.2 : k)
      isPWO_support' :=
        (Finset.isPWO_support_antidiagonal
          (hs := f.isPWO_support) (ht := g.isPWO_support)).mono fun γ hγ ↦ by
          rw [Function.mem_support] at hγ
          rw [Set.mem_ofPred_eq, Finset.nonempty_iff_ne_empty]
          rintro hemp; rw [hemp, Finset.sum_empty] at hγ; exact hγ rfl }

theorem mul_coeff (f g : IteratedLaurentDivAlg k n ζ) (γ : RlexIntVec r) :
    (f * g).coeff γ =
      ∑ uv ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support γ,
        f.coeff uv.1 * g.coeff uv.2 * (cocycleFactor n ζ uv.1 uv.2 : k) := rfl

theorem mul_coeff_of_subset {f g : IteratedLaurentDivAlg k n ζ} {s t : Set (RlexIntVec r)}
    (hs : s.IsPWO) (ht : t.IsPWO) (hfs : f.support ⊆ s) (hgt : g.support ⊆ t)
    (γ : RlexIntVec r) :
    (f * g).coeff γ =
      ∑ uv ∈ Finset.antidiagonal hs ht γ,
        f.coeff uv.1 * g.coeff uv.2 * (cocycleFactor n ζ uv.1 uv.2 : k) := by
  rw [mul_coeff]
  refine Finset.sum_subset
    ((Finset.antidiagonal_mono_left hfs).trans (Finset.antidiagonal_mono_right hgt)) ?_
  rintro ⟨u, v⟩ huv hnot
  rw [Finset.mem_antidiagonal] at huv hnot
  by_cases hu : f.coeff u = 0
  · simp [hu]
  · have hv : g.coeff v = 0 := by by_contra hv; exact hnot ⟨hu, hv, huv.2.2⟩
    simp [hv]

theorem support_mul_subset (f g : IteratedLaurentDivAlg k n ζ) :
    (f * g).support ⊆ f.support + g.support := fun γ hγ ↦ by
  rw [mem_support, mul_coeff] at hγ
  obtain ⟨⟨u, v⟩, huv, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  rw [Finset.mem_antidiagonal] at huv
  exact ⟨u, huv.1, v, huv.2.1, huv.2.2⟩

@[simp, grind =]
theorem monomial_mul_monomial (α β : RlexIntVec r) (a b : k) :
    (monomial α a : IteratedLaurentDivAlg k n ζ) * monomial β b =
      monomial (α + β) (a * b * (cocycleFactor n ζ α β : k)) := by
  ext γ
  rw [mul_coeff_of_subset (Set.isPWO_singleton α) (Set.isPWO_singleton β)
    (support_monomial_subset α a) (support_monomial_subset β b) γ]
  classical
  by_cases hγ : γ = α + β
  · subst hγ
    have hset : Finset.antidiagonal (Set.isPWO_singleton α) (Set.isPWO_singleton β) (α + β) =
        {(α, β)} := by
      ext ⟨u, v⟩; simp only [Finset.mem_antidiagonal, Set.mem_singleton_iff, Finset.mem_singleton,
        Prod.ext_iff]
      exact ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, by rw [hu, hv]⟩⟩
    rw [hset, Finset.sum_singleton, monomial_coeff_same, monomial_coeff_same, monomial_coeff_same]
  · rw [monomial_coeff_of_ne hγ]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal, Set.mem_singleton_iff, Set.mem_singleton_iff] at huv
    rcases huv with ⟨rfl, rfl, hsum⟩; exact absurd hsum.symm hγ

@[simp]
theorem monomialOne_mul_monomialOne (α β : RlexIntVec r) :
    (monomialOne α : IteratedLaurentDivAlg k n ζ) * monomialOne β =
      monomial (α + β) (cocycleFactor n ζ α β : k) := by
  rw [monomialOne_def, monomialOne_def, monomial_mul_monomial, one_mul, one_mul]

private lemma coeff_monomial_zero_mul (a : k) (f : IteratedLaurentDivAlg k n ζ)
    (γ : RlexIntVec r) :
    ((monomial 0 a : IteratedLaurentDivAlg k n ζ) * f).coeff γ = a * f.coeff γ := by
  rw [mul_coeff_of_subset (Set.isPWO_singleton 0) f.isPWO_support
    (support_monomial_subset 0 a) Set.Subset.rfl γ]
  by_cases hf : f.coeff γ = 0
  · rw [hf, mul_zero]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal, Set.mem_singleton_iff, mem_support] at huv
    rcases huv with ⟨rfl, hv, hsum⟩; rw [zero_add] at hsum; exact absurd (hsum ▸ hf) hv
  · have hset : Finset.antidiagonal (Set.isPWO_singleton (0 : RlexIntVec r)) f.isPWO_support γ =
        {(0, γ)} := by
      ext ⟨u, v⟩; simp only [Finset.mem_antidiagonal, Set.mem_singleton_iff, mem_support,
        Finset.mem_singleton, Prod.ext_iff]
      exact ⟨fun ⟨hu, _, hsum⟩ ↦ ⟨hu, by simpa [hu] using hsum⟩,
        by rintro ⟨rfl, rfl⟩; exact ⟨rfl, hf, zero_add _⟩⟩
    rw [hset, Finset.sum_singleton, monomial_coeff_same, cocycleFactor_zero_left, Units.val_one,
      mul_one]

private lemma coeff_mul_monomial_zero (f : IteratedLaurentDivAlg k n ζ) (a : k)
    (γ : RlexIntVec r) :
    (f * (monomial 0 a : IteratedLaurentDivAlg k n ζ)).coeff γ = f.coeff γ * a := by
  rw [mul_coeff_of_subset f.isPWO_support (Set.isPWO_singleton 0)
    Set.Subset.rfl (support_monomial_subset 0 a) γ]
  by_cases hf : f.coeff γ = 0
  · rw [hf, zero_mul]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_antidiagonal, Set.mem_singleton_iff, mem_support] at huv
    rcases huv with ⟨hu, rfl, hsum⟩; rw [add_zero] at hsum; exact absurd (hsum ▸ hf) hu
  · have hset : Finset.antidiagonal f.isPWO_support (Set.isPWO_singleton (0 : RlexIntVec r)) γ =
        {(γ, 0)} := by
      ext ⟨u, v⟩; simp only [Finset.mem_antidiagonal, Set.mem_singleton_iff, mem_support,
        Finset.mem_singleton, Prod.ext_iff]
      exact ⟨fun ⟨_, hv, hsum⟩ ↦ ⟨by simpa [hv] using hsum, hv⟩,
        by rintro ⟨rfl, rfl⟩; exact ⟨hf, rfl, add_zero _⟩⟩
    rw [hset, Finset.sum_singleton, monomial_coeff_same, cocycleFactor_zero_right, Units.val_one,
      mul_one]

private lemma left_distrib_aux (f g h : IteratedLaurentDivAlg k n ζ) :
    f * (g + h) = f * g + f * h := by
  ext γ; have hGH := g.isPWO_support.union h.isPWO_support
  rw [mul_coeff_of_subset f.isPWO_support hGH Set.Subset.rfl (support_add_subset g h) γ, add_coeff,
    mul_coeff_of_subset f.isPWO_support hGH Set.Subset.rfl Set.subset_union_left γ,
    mul_coeff_of_subset f.isPWO_support hGH Set.Subset.rfl Set.subset_union_right γ,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun uv _ ↦ by rw [add_coeff]; ring

private lemma right_distrib_aux (f g h : IteratedLaurentDivAlg k n ζ) :
    (f + g) * h = f * h + g * h := by
  ext γ; have hFG := f.isPWO_support.union g.isPWO_support
  rw [mul_coeff_of_subset hFG h.isPWO_support (support_add_subset f g) Set.Subset.rfl γ, add_coeff,
    mul_coeff_of_subset hFG h.isPWO_support Set.subset_union_left Set.Subset.rfl γ,
    mul_coeff_of_subset hFG h.isPWO_support Set.subset_union_right Set.Subset.rfl γ,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun uv _ ↦ by rw [add_coeff]; ring

private lemma zero_mul_aux (f : IteratedLaurentDivAlg k n ζ) : 0 * f = 0 := by
  ext γ
  rw [zero_coeff, mul_coeff_of_subset Set.isPWO_empty f.isPWO_support (by simp) Set.Subset.rfl γ]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp

private lemma mul_zero_aux (f : IteratedLaurentDivAlg k n ζ) : f * 0 = 0 := by
  ext γ
  rw [zero_coeff, mul_coeff_of_subset f.isPWO_support Set.isPWO_empty Set.Subset.rfl (by simp) γ]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp

private lemma mul_assoc_aux (f g h : IteratedLaurentDivAlg k n ζ) :
    f * g * h = f * (g * h) := by
  ext δ
  have hUV : (f.support + g.support).IsPWO := f.isPWO_support.add g.isPWO_support
  have hVW : (g.support + h.support).IsPWO := g.isPWO_support.add h.isPWO_support
  rw [mul_coeff_of_subset hUV h.isPWO_support (support_mul_subset f g) Set.Subset.rfl δ,
    mul_coeff_of_subset f.isPWO_support hVW Set.Subset.rfl (support_mul_subset g h) δ]
  have hL :
      (∑ pq ∈ Finset.antidiagonal hUV h.isPWO_support δ,
        (f * g).coeff pq.1 * h.coeff pq.2 * (cocycleFactor n ζ pq.1 pq.2 : k)) =
      ∑ x ∈ (Finset.antidiagonal hUV h.isPWO_support δ).sigma
        (fun pq ↦ Finset.antidiagonal f.isPWO_support g.isPWO_support pq.1),
        f.coeff x.2.1 * g.coeff x.2.2 * (cocycleFactor n ζ x.2.1 x.2.2 : k) * h.coeff x.1.2 *
          (cocycleFactor n ζ x.1.1 x.1.2 : k) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun pq _ ↦ by rw [mul_coeff f g pq.1, Finset.sum_mul, Finset.sum_mul]
  have hR :
      (∑ uq ∈ Finset.antidiagonal f.isPWO_support hVW δ,
        f.coeff uq.1 * (g * h).coeff uq.2 * (cocycleFactor n ζ uq.1 uq.2 : k)) =
      ∑ y ∈ (Finset.antidiagonal f.isPWO_support hVW δ).sigma
        (fun uq ↦ Finset.antidiagonal g.isPWO_support h.isPWO_support uq.2),
        f.coeff y.1.1 * (g.coeff y.2.1 * h.coeff y.2.2 * (cocycleFactor n ζ y.2.1 y.2.2 : k)) *
          (cocycleFactor n ζ y.1.1 y.1.2 : k) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun uq _ ↦ by rw [mul_coeff g h uq.2, Finset.mul_sum, Finset.sum_mul]
  rw [hL, hR]
  refine Finset.sum_nbij'
    (fun ⟨⟨_p, w⟩, ⟨u, v⟩⟩ ↦ ⟨(u, v + w), (v, w)⟩)
    (fun ⟨⟨u, _q⟩, ⟨v, w⟩⟩ ↦ ⟨(u + v, w), (u, v)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p, w⟩, ⟨u, v⟩⟩ hpuv
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hpuv ⊢
    rcases hpuv with ⟨⟨_, hw, hpw⟩, ⟨hu, hv, huv⟩⟩
    exact ⟨⟨hu, ⟨v, hv, w, hw, rfl⟩, by rw [← add_assoc, huv, hpw]⟩, ⟨hv, hw, trivial⟩⟩
  · rintro ⟨⟨u, q⟩, ⟨v, w⟩⟩ huqw
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at huqw ⊢
    rcases huqw with ⟨⟨hu, _, huq⟩, ⟨hv, hw, hvw⟩⟩
    exact ⟨⟨⟨u, hu, v, hv, rfl⟩, hw, by rw [add_assoc, hvw, huq]⟩, ⟨hu, hv, trivial⟩⟩
  · rintro ⟨⟨p, w⟩, ⟨u, v⟩⟩ hpuv
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hpuv
    rcases hpuv with ⟨_, _, _, huv⟩; simp [huv]
  · rintro ⟨⟨u, q⟩, ⟨v, w⟩⟩ huqw
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at huqw
    rcases huqw with ⟨_, _, _, hvw⟩; simp [hvw]
  · rintro ⟨⟨p, w⟩, ⟨u, v⟩⟩ hpuv
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hpuv
    rcases hpuv with ⟨_, _, _, rfl⟩
    have hc : (cocycleFactor n ζ u v : k) * (cocycleFactor n ζ (u + v) w : k) =
        (cocycleFactor n ζ u (v + w) : k) * (cocycleFactor n ζ v w : k) := by
      exact_mod_cast cocycleFactor_assoc n ζ u v w
    dsimp only
    calc
      f.coeff u * g.coeff v * (cocycleFactor n ζ u v : k) * h.coeff w *
          (cocycleFactor n ζ (u + v) w : k)
        = f.coeff u * g.coeff v * h.coeff w *
            ((cocycleFactor n ζ u v : k) * (cocycleFactor n ζ (u + v) w : k)) := by ring
      _ = f.coeff u * g.coeff v * h.coeff w *
            ((cocycleFactor n ζ u (v + w) : k) * (cocycleFactor n ζ v w : k)) := by rw [hc]
      _ = f.coeff u * (g.coeff v * h.coeff w * (cocycleFactor n ζ v w : k)) *
            (cocycleFactor n ζ u (v + w) : k) := by ring

noncomputable instance instRing : Ring (IteratedLaurentDivAlg k n ζ) where
  left_distrib := by exact left_distrib_aux
  right_distrib := by exact right_distrib_aux
  zero_mul := by exact zero_mul_aux
  mul_zero := by exact mul_zero_aux
  mul_assoc := by exact mul_assoc_aux
  one_mul := by intro f; ext γ; rw [one_def, coeff_monomial_zero_mul, one_mul]
  mul_one := by intro f; ext γ; rw [one_def, coeff_mul_monomial_zero, mul_one]

instance instNontrivial : Nontrivial (IteratedLaurentDivAlg k n ζ) :=
  ⟨⟨1, 0, fun h ↦ (one_ne_zero (α := k))
    (by simpa using congrArg (fun f : IteratedLaurentDivAlg k n ζ ↦ f.coeff 0) h)⟩⟩

noncomputable instance instModule : Module k (IteratedLaurentDivAlg k n ζ) where
  one_smul f := by ext α; exact one_mul (f.coeff α)
  mul_smul a b f := by ext α; exact mul_assoc a b (f.coeff α)
  smul_zero a := by ext α; exact mul_zero a
  smul_add a f g := by ext α; exact mul_add a (f.coeff α) (g.coeff α)
  add_smul a b f := by ext α; exact add_mul a b (f.coeff α)
  zero_smul f := by ext α; exact zero_mul (f.coeff α)

/-- Canonical central embedding $k \hookrightarrow \Delta_{2r}(k; n_1, \dots, n_r)$ sending
$a \mapsto a x^0$. -/
noncomputable def constHom : k →+* IteratedLaurentDivAlg k n ζ where
  toFun a := monomial 0 a
  map_one' := rfl
  map_mul' a b := by
    change monomial 0 (a * b) = monomial 0 a * monomial 0 b
    rw [monomial_mul_monomial, zero_add, cocycleFactor_zero_left, Units.val_one, mul_one]
  map_zero' := monomial_zero_right 0
  map_add' := monomial_add 0

@[simp] theorem constHom_apply (a : k) :
    (constHom a : IteratedLaurentDivAlg k n ζ) = monomial 0 a := rfl

noncomputable instance instAlgebra : Algebra k (IteratedLaurentDivAlg k n ζ) where
  algebraMap := constHom
  commutes' := by
    intro a f; ext γ
    rw [constHom_apply, coeff_monomial_zero_mul, coeff_mul_monomial_zero, mul_comm]
  smul_def' := by
    intro a f; ext γ; rw [smul_coeff, smul_eq_mul, constHom_apply, coeff_monomial_zero_mul]

theorem algebraMap_apply (a : k) :
    algebraMap k (IteratedLaurentDivAlg k n ζ) a = monomial 0 a := rfl

@[simp, grind =] theorem algebraMap_coeff_zero (a : k) :
    (algebraMap k (IteratedLaurentDivAlg k n ζ) a).coeff 0 = a := monomial_coeff_same 0 a

theorem algebraMap_coeff_of_ne {α : RlexIntVec r} (h : α ≠ 0) (a : k) :
    (algebraMap k (IteratedLaurentDivAlg k n ζ) a).coeff α = 0 := monomial_coeff_of_ne h a

@[simp] theorem smul_monomial (c : k) (α : RlexIntVec r) (a : k) :
    c • (monomial α a : IteratedLaurentDivAlg k n ζ) = monomial α (c * a) := by
  rw [Algebra.smul_def, algebraMap_apply, monomial_mul_monomial, zero_add, cocycleFactor_zero_left,
    Units.val_one, mul_one]

theorem algebraMap_mul_monomialOne (a : k) (α : RlexIntVec r) :
    algebraMap k (IteratedLaurentDivAlg k n ζ) a * monomialOne α = monomial α a := by
  rw [← Algebra.smul_def, monomialOne_def, smul_monomial, mul_one]

theorem monomialOne_mul_algebraMap (α : RlexIntVec r) (a : k) :
    (monomialOne α : IteratedLaurentDivAlg k n ζ) * algebraMap k _ a = monomial α a := by
  rw [← Algebra.commutes, algebraMap_mul_monomialOne]

/-- Invertibility of $x^\alpha$ as a bundled unit of `IteratedLaurentDivAlg k n ζ`. -/
noncomputable def monomialOneUnit (α : RlexIntVec r) : (IteratedLaurentDivAlg k n ζ)ˣ where
  val := monomialOne α
  inv := monomial (-α) ((cocycleFactor n ζ α (-α))⁻¹ : kˣ)
  val_inv := by
    rw [monomialOne_def, monomial_mul_monomial, add_neg_cancel, one_mul, Units.inv_mul, one_def]
  inv_val := by
    have hsymm : cocycleFactor n ζ (-α) α = cocycleFactor n ζ α (-α) := by
      rw [cocycleFactor_neg_left, cocycleFactor_neg_right]
    rw [monomialOne_def, monomial_mul_monomial, neg_add_cancel, mul_one, hsymm, Units.inv_mul,
      one_def]

@[simp] theorem coe_monomialOneUnit (α : RlexIntVec r) :
    ((monomialOneUnit α : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ) =
      monomialOne α := rfl

theorem isUnit_monomialOne (α : RlexIntVec r) :
    IsUnit (monomialOne α : IteratedLaurentDivAlg k n ζ) := (monomialOneUnit α).isUnit

/-- The $i$-th indeterminate $x_i \in \Delta_{2r}(k; n_1, \dots, n_r)$. -/
noncomputable def xGen (i : Fin r) : IteratedLaurentDivAlg k n ζ := monomialOne (xBasis i)

/-- The $i$-th indeterminate $y_i \in \Delta_{2r}(k; n_1, \dots, n_r)$. -/
noncomputable def yGen (i : Fin r) : IteratedLaurentDivAlg k n ζ := monomialOne (yBasis i)

/-- Bundled unit $x_i \in \Delta_{2r}(k; n_1, \dots, n_r)^\times$. -/
noncomputable def xGenUnit (i : Fin r) : (IteratedLaurentDivAlg k n ζ)ˣ :=
  monomialOneUnit (xBasis i)

/-- Bundled unit $y_i \in \Delta_{2r}(k; n_1, \dots, n_r)^\times$. -/
noncomputable def yGenUnit (i : Fin r) : (IteratedLaurentDivAlg k n ζ)ˣ :=
  monomialOneUnit (yBasis i)

theorem xGen_def (i : Fin r) : (xGen i : IteratedLaurentDivAlg k n ζ) = monomialOne (xBasis i) :=
  rfl
theorem yGen_def (i : Fin r) : (yGen i : IteratedLaurentDivAlg k n ζ) = monomialOne (yBasis i) :=
  rfl

@[simp] theorem coe_xGenUnit (i : Fin r) :
    ((xGenUnit i : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ) = xGen i := rfl
@[simp] theorem coe_yGenUnit (i : Fin r) :
    ((yGenUnit i : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ) = yGen i := rfl

/-- Defining relation $x_i a = a x_i$ for $a \in k$. -/
theorem xGen_mul_algebraMap (i : Fin r) (a : k) :
    (xGen i : IteratedLaurentDivAlg k n ζ) * algebraMap k _ a = algebraMap k _ a * xGen i :=
  (Algebra.commutes a (xGen i)).symm

/-- Defining relation $y_i a = a y_i$ for $a \in k$. -/
theorem yGen_mul_algebraMap (i : Fin r) (a : k) :
    (yGen i : IteratedLaurentDivAlg k n ζ) * algebraMap k _ a = algebraMap k _ a * yGen i :=
  (Algebra.commutes a (yGen i)).symm

/-- Defining relation $x_i x_j = x_j x_i$. -/
theorem xGen_mul_xGen (i j : Fin r) :
    (xGen i : IteratedLaurentDivAlg k n ζ) * xGen j = xGen j * xGen i := by
  simp [xGen_def, add_comm]

/-- Defining relation $y_i y_j = y_j y_i$. -/
theorem yGen_mul_yGen (i j : Fin r) :
    (yGen i : IteratedLaurentDivAlg k n ζ) * yGen j = yGen j * yGen i := by
  simp [yGen_def, add_comm]

/-- Defining relation $x_i y_j = y_j x_i$ for $i \neq j$. -/
theorem xGen_mul_yGen_of_ne {i j : Fin r} (hij : i ≠ j) :
    (xGen i : IteratedLaurentDivAlg k n ζ) * yGen j = yGen j * xGen i := by
  rw [xGen_def, yGen_def, monomialOne_mul_monomialOne, monomialOne_mul_monomialOne,
    cocycleFactor_xBasis_left, cocycleFactor_yBasis_xBasis_of_ne n ζ hij.symm, add_comm]

/-- Defining skew commutation relation $x_i y_i = \zeta_{n_i} y_i x_i$. -/
theorem xGen_mul_yGen_same (i : Fin r) :
    (xGen i : IteratedLaurentDivAlg k n ζ) * yGen i =
      algebraMap k _ (zetaFactor n ζ i : k) * (yGen i * xGen i) := by
  rw [xGen_def, yGen_def, monomialOne_mul_monomialOne, monomialOne_mul_monomialOne,
    cocycleFactor_xBasis_left, cocycleFactor_yBasis_xBasis_same, algebraMap_apply,
    monomial_mul_monomial, zero_add, cocycleFactor_zero_left, Units.val_one, mul_one,
    Units.mul_inv, add_comm]

private theorem coe_xGenUnit_zpow (i : Fin r) (m : ℤ) :
    (((xGenUnit i ^ m : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ)) =
      monomialOne (m • xBasis i) := by
  have hx_pow : ∀ d : ℕ,
      (((xGenUnit i ^ d : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ)) =
        monomialOne ((d : ℤ) • xBasis i) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hc : cocycleFactor n ζ ((d : ℤ) • xBasis i) (xBasis i) = 1 := by simp [cocycleFactor]
      rw [pow_succ, Units.val_mul, ih, coe_xGenUnit, xGen_def, monomialOne_mul_monomialOne, hc,
        Units.val_one, ← monomialOne_def, Nat.cast_succ, add_smul, one_smul]
  cases m with
  | ofNat d => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hx_pow d
  | negSucc d =>
    rw [zpow_negSucc]
    let u : (IteratedLaurentDivAlg k n ζ)ˣ := xGenUnit i ^ (d + 1)
    have hmul : (u : IteratedLaurentDivAlg k n ζ) * monomialOne (Int.negSucc d • xBasis i) = 1 := by
      have hc : cocycleFactor n ζ (((d + 1 : ℕ) : ℤ) • xBasis i)
          (Int.negSucc d • xBasis i) = 1 := by
        simp [cocycleFactor]
      have hadd : (((d + 1 : ℕ) : ℤ) • xBasis i) + Int.negSucc d • xBasis i = 0 := by
        rw [← add_smul, show ((d + 1 : ℕ) : ℤ) + Int.negSucc d = 0 by omega, zero_smul]
      rw [show (u : IteratedLaurentDivAlg k n ζ) = monomialOne (((d + 1 : ℕ) : ℤ) • xBasis i) from
        hx_pow (d + 1), monomialOne_mul_monomialOne, hc, hadd, Units.val_one, one_def]
    calc
      (((u⁻¹ : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ))
        = ((u⁻¹ : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ) *
            ((u : IteratedLaurentDivAlg k n ζ) * monomialOne (Int.negSucc d • xBasis i)) := by
          rw [hmul, mul_one]
      _ = ((u⁻¹ : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ) *
            (u : IteratedLaurentDivAlg k n ζ) * monomialOne (Int.negSucc d • xBasis i) := by
          rw [← mul_assoc]
      _ = (((u⁻¹ * u : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ)) *
            monomialOne (Int.negSucc d • xBasis i) := by rw [Units.val_mul]
      _ = monomialOne (Int.negSucc d • xBasis i) := by rw [inv_mul_cancel, Units.val_one, one_mul]

private theorem coe_yGenUnit_zpow (i : Fin r) (m : ℤ) :
    (((yGenUnit i ^ m : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ)) =
      monomialOne (m • yBasis i) := by
  have hy_pow : ∀ d : ℕ,
      (((yGenUnit i ^ d : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ)) =
        monomialOne ((d : ℤ) • yBasis i) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hc : cocycleFactor n ζ ((d : ℤ) • yBasis i) (yBasis i) = 1 := by simp [cocycleFactor]
      rw [pow_succ, Units.val_mul, ih, coe_yGenUnit, yGen_def, monomialOne_mul_monomialOne, hc,
        Units.val_one, ← monomialOne_def, Nat.cast_succ, add_smul, one_smul]
  cases m with
  | ofNat d => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hy_pow d
  | negSucc d =>
    rw [zpow_negSucc]
    let u : (IteratedLaurentDivAlg k n ζ)ˣ := yGenUnit i ^ (d + 1)
    have hmul : (u : IteratedLaurentDivAlg k n ζ) * monomialOne (Int.negSucc d • yBasis i) = 1 := by
      have hc : cocycleFactor n ζ (((d + 1 : ℕ) : ℤ) • yBasis i)
          (Int.negSucc d • yBasis i) = 1 := by
        simp [cocycleFactor]
      have hadd : (((d + 1 : ℕ) : ℤ) • yBasis i) + Int.negSucc d • yBasis i = 0 := by
        rw [← add_smul, show ((d + 1 : ℕ) : ℤ) + Int.negSucc d = 0 by omega, zero_smul]
      rw [show (u : IteratedLaurentDivAlg k n ζ) = monomialOne (((d + 1 : ℕ) : ℤ) • yBasis i) from
        hy_pow (d + 1), monomialOne_mul_monomialOne, hc, hadd, Units.val_one, one_def]
    calc
      (((u⁻¹ : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ))
        = ((u⁻¹ : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ) *
            ((u : IteratedLaurentDivAlg k n ζ) * monomialOne (Int.negSucc d • yBasis i)) := by
          rw [hmul, mul_one]
      _ = ((u⁻¹ : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ) *
            (u : IteratedLaurentDivAlg k n ζ) * monomialOne (Int.negSucc d • yBasis i) := by
          rw [← mul_assoc]
      _ = (((u⁻¹ * u : (IteratedLaurentDivAlg k n ζ)ˣ) : IteratedLaurentDivAlg k n ζ)) *
            monomialOne (Int.negSucc d • yBasis i) := by rw [Units.val_mul]
      _ = monomialOne (Int.negSucc d • yBasis i) := by rw [inv_mul_cancel, Units.val_one, one_mul]

/-- Ordered monomial presentation $x^\alpha = \prod_{i=1}^r x_i^{i_l} y_i^{j_l}$ matching
`\eqref{e1-1}` and line 211. -/
theorem monomialOne_eq_prod (α : RlexIntVec r) :
    (monomialOne α : IteratedLaurentDivAlg k n ζ) =
      (List.finRange r).foldr
        (fun (i : Fin r) (acc : IteratedLaurentDivAlg k n ζ) ↦
          (((xGenUnit i ^ xExp α i : (IteratedLaurentDivAlg k n ζ)ˣ) :
              IteratedLaurentDivAlg k n ζ) *
            ((yGenUnit i ^ yExp α i : (IteratedLaurentDivAlg k n ζ)ˣ) :
              IteratedLaurentDivAlg k n ζ)) * acc)
        (1 : IteratedLaurentDivAlg k n ζ) := by
  have hpair : ∀ i : Fin r,
      (((xGenUnit i ^ xExp α i : (IteratedLaurentDivAlg k n ζ)ˣ) :
          IteratedLaurentDivAlg k n ζ) *
        ((yGenUnit i ^ yExp α i : (IteratedLaurentDivAlg k n ζ)ˣ) :
          IteratedLaurentDivAlg k n ζ)) =
      monomialOne (xExp α i • xBasis i + yExp α i • yBasis i) := fun i ↦ by
    rw [coe_xGenUnit_zpow, coe_yGenUnit_zpow, monomialOne_mul_monomialOne]
    have hc : cocycleFactor n ζ (xExp α i • xBasis i) (yExp α i • yBasis i) = 1 := by
      simp [cocycleFactor]
    rw [hc, Units.val_one, ← monomialOne_def]
  have hfold : ∀ (l : List (Fin r)),
      l.Pairwise (· < ·) →
      l.foldr
        (fun (i : Fin r) (acc : IteratedLaurentDivAlg k n ζ) ↦
          (((xGenUnit i ^ xExp α i : (IteratedLaurentDivAlg k n ζ)ˣ) :
              IteratedLaurentDivAlg k n ζ) *
            ((yGenUnit i ^ yExp α i : (IteratedLaurentDivAlg k n ζ)ˣ) :
              IteratedLaurentDivAlg k n ζ)) * acc)
        (1 : IteratedLaurentDivAlg k n ζ) =
      monomialOne (l.foldr (fun i s ↦ (xExp α i • xBasis i + yExp α i • yBasis i) + s) 0) := by
    intro l hl
    induction l with
    | nil => simp
    | cons i tl ih =>
      rw [List.pairwise_cons] at hl
      simp only [List.foldr_cons]
      rw [hpair i, ih hl.2, monomialOne_mul_monomialOne]
      set β := tl.foldr (fun j s ↦ (xExp α j • xBasis j + yExp α j • yBasis j) + s) 0
      have hxβ : xExp β i = 0 := by
        have hzero : ∀ (m : List (Fin r)), (∀ j ∈ m, i < j) →
            xExp (m.foldr (fun j s ↦ (xExp α j • xBasis j + yExp α j • yBasis j) + s) 0) i = 0 := by
          intro m hm; induction m with
          | nil => simp
          | cons j m' ihm =>
            have hij : i ≠ j := (hm j List.mem_cons_self).ne
            simp [hij, ihm (fun l hl' ↦ hm l (List.mem_cons_of_mem j hl'))]
        exact hzero tl hl.1
      have hc : cocycleFactor n ζ (xExp α i • xBasis i + yExp α i • yBasis i) β = 1 := by
        unfold cocycleFactor
        refine Finset.prod_eq_one fun l _ ↦ ?_
        by_cases hli : l = i
        · subst hli; simp [hxβ]
        · simp [hli]
      rw [hc, Units.val_one, ← monomialOne_def]
  rw [hfold (List.finRange r) (List.pairwise_lt_finRange r)]
  congr 1; symm; ext j
  · have hfj : ∀ l : List (Fin r),
        xExp (l.foldr (fun i s ↦ (xExp α i • xBasis i + yExp α i • yBasis i) + s) 0) j =
          (l.map fun i ↦ xExp (xExp α i • xBasis i + yExp α i • yBasis i) j).sum := fun l ↦ by
      induction l with | nil => simp | cons _ _ ih => simp [ih]
    rw [hfj, ← Fin.sum_univ_def]; simp
  · have hfj : ∀ l : List (Fin r),
        yExp (l.foldr (fun i s ↦ (xExp α i • xBasis i + yExp α i • yBasis i) + s) 0) j =
          (l.map fun i ↦ yExp (xExp α i • xBasis i + yExp α i • yBasis i) j).sum := fun l ↦ by
      induction l with | nil => simp | cons _ _ ih => simp [ih]
    rw [hfj, ← Fin.sum_univ_def]; simp

end RingAndAlgebra

/-! ### 4. Canonical Valuation and DivisionRing Structure -/

section ValuationAndDivisionRing

variable {k : Type u} [Field k] {r : ℕ} {n : Fin r → ℕ} {ζ : kˣ}

/-- Minimum exponent $\min \mathrm{supp}(f)$ of a nonzero series $f$ (junk `0` at `f = 0`). -/
noncomputable def minSupp (f : IteratedLaurentDivAlg k n ζ) : RlexIntVec r :=
  @dite _ (f = 0) (Classical.propDecidable _) (fun _ ↦ 0)
    (fun hf ↦ f.isWF_support.min (support_nonempty_iff.mpr hf))

theorem minSupp_of_ne_zero {f : IteratedLaurentDivAlg k n ζ} (hf : f ≠ 0) :
    f.minSupp = f.isWF_support.min (support_nonempty_iff.mpr hf) := by
  dsimp [minSupp]; exact dite_eq_right hf

@[simp] theorem minSupp_zero : (0 : IteratedLaurentDivAlg k n ζ).minSupp = 0 := by
  dsimp [minSupp]; exact dite_eq_left rfl

theorem minSupp_mem_support {f : IteratedLaurentDivAlg k n ζ} (hf : f ≠ 0) :
    f.minSupp ∈ f.support := by
  rw [minSupp_of_ne_zero hf]; exact f.isWF_support.min_mem (support_nonempty_iff.mpr hf)

theorem coeff_minSupp_ne_zero {f : IteratedLaurentDivAlg k n ζ} (hf : f ≠ 0) :
    f.coeff f.minSupp ≠ 0 := minSupp_mem_support hf

theorem minSupp_le_of_mem_support {f : IteratedLaurentDivAlg k n ζ} {α : RlexIntVec r}
    (hα : α ∈ f.support) : f.minSupp ≤ α := by
  have hf : f ≠ 0 := support_nonempty_iff.mp ⟨α, hα⟩
  rw [minSupp_of_ne_zero hf]; exact f.isWF_support.min_le (support_nonempty_iff.mpr hf) hα

theorem coeff_eq_zero_of_lt_minSupp {f : IteratedLaurentDivAlg k n ζ} {α : RlexIntVec r}
    (hα : α < f.minSupp) : f.coeff α = 0 := by
  by_contra hne; exact not_le_of_gt hα (minSupp_le_of_mem_support hne)

theorem coeff_mul_minSupp {f g : IteratedLaurentDivAlg k n ζ} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).coeff (f.minSupp + g.minSupp) =
      f.coeff f.minSupp * g.coeff g.minSupp * (cocycleFactor n ζ f.minSupp g.minSupp : k) := by
  have hfn := support_nonempty_iff.mpr hf
  have hgn := support_nonempty_iff.mpr hg
  rw [mul_coeff, minSupp_of_ne_zero hf, minSupp_of_ne_zero hg,
    Finset.antidiagonal_min_add_min f.isWF_support g.isWF_support hfn hgn, Finset.sum_singleton]

theorem mul_ne_zero_of_ne_zero {f g : IteratedLaurentDivAlg k n ζ} (hf : f ≠ 0) (hg : g ≠ 0) :
    f * g ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun x ↦ x.coeff (f.minSupp + g.minSupp)) h0
  rw [zero_coeff, coeff_mul_minSupp hf hg] at hc
  exact mul_ne_zero (mul_ne_zero (coeff_minSupp_ne_zero hf) (coeff_minSupp_ne_zero hg))
    (Units.ne_zero _) hc

theorem minSupp_mul {f g : IteratedLaurentDivAlg k n ζ} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).minSupp = f.minSupp + g.minSupp := by
  have hfg : f * g ≠ 0 := mul_ne_zero_of_ne_zero hf hg
  refine le_antisymm ?_ ?_
  · apply minSupp_le_of_mem_support
    rw [mem_support, coeff_mul_minSupp hf hg]
    exact mul_ne_zero (mul_ne_zero (coeff_minSupp_ne_zero hf) (coeff_minSupp_ne_zero hg))
      (Units.ne_zero _)
  · obtain ⟨u, hu, v, hv, huv⟩ := support_mul_subset f g (minSupp_mem_support hfg)
    rw [← huv]; exact add_le_add (minSupp_le_of_mem_support hu) (minSupp_le_of_mem_support hv)

/-- Canonical valuation $v : \Delta_{2r}(k; n_1, \dots, n_r) \to \Gamma \cup \{\infty\}$ sending
$0 \mapsto \top$ and $f \neq 0 \mapsto \min \mathrm{supp}(f)$. -/
noncomputable def minSuppVal :
    AddValuation (IteratedLaurentDivAlg k n ζ) (WithTop (RlexIntVec r)) :=
  AddValuation.of
    (fun f : IteratedLaurentDivAlg k n ζ ↦
      @ite _ (f = 0) (Classical.propDecidable _) ⊤ (f.minSupp : WithTop (RlexIntVec r)))
    (by
      classical
      change (if (0 : IteratedLaurentDivAlg k n ζ) = 0 then ⊤ else _) = ⊤
      simp)
    (by
      classical
      have h1 : (1 : IteratedLaurentDivAlg k n ζ) ≠ 0 := one_ne_zero
      change (if (1 : IteratedLaurentDivAlg k n ζ) = 0 then ⊤
        else ((1 : IteratedLaurentDivAlg k n ζ).minSupp : WithTop (RlexIntVec r))) = 0
      rw [ite_eq_right h1, ← WithTop.coe_zero, WithTop.coe_eq_coe]
      refine le_antisymm (minSupp_le_of_mem_support (by simp)) ?_
      have hmem := minSupp_mem_support h1
      rw [support_one, Set.mem_singleton_iff] at hmem
      exact hmem.ge)
    (fun f g ↦ by
      classical
      by_cases hfg : f + g = 0
      · rw [ite_eq_left hfg]; exact le_top
      by_cases hf : f = 0
      · subst hf; simp
      by_cases hg : g = 0
      · subst hg; simp
      rw [ite_eq_right hf, ite_eq_right hg, ite_eq_right hfg, ← WithTop.coe_min, WithTop.coe_le_coe]
      rcases support_add_subset f g (minSupp_mem_support hfg) with hmf | hmg
      · exact (min_le_left _ _).trans (minSupp_le_of_mem_support hmf)
      · exact (min_le_right _ _).trans (minSupp_le_of_mem_support hmg))
    (fun f g ↦ by
      classical
      by_cases hf : f = 0
      · subst hf; simp
      by_cases hg : g = 0
      · subst hg; simp
      have hfg : f * g ≠ 0 := mul_ne_zero_of_ne_zero hf hg
      rw [ite_eq_right hf, ite_eq_right hg, ite_eq_right hfg, ← WithTop.coe_add, WithTop.coe_eq_coe]
      exact minSupp_mul hf hg)

theorem minSuppVal_def (f : IteratedLaurentDivAlg k n ζ) [Decidable (f = 0)] :
    minSuppVal f = if f = 0 then ⊤ else (f.minSupp : WithTop (RlexIntVec r)) := by
  change @ite _ (f = 0) (Classical.propDecidable _) ⊤ (f.minSupp : WithTop (RlexIntVec r)) = _
  congr

/-- `minSuppVal f = ⊤` if and only if `f = 0`. -/
theorem minSuppVal_eq_top_iff {f : IteratedLaurentDivAlg k n ζ} :
    minSuppVal f = ⊤ ↔ f = 0 := by
  classical rw [minSuppVal_def]; split_ifs with hf <;> simp [hf]

theorem minSuppVal_of_ne_zero {f : IteratedLaurentDivAlg k n ζ} (hf : f ≠ 0) :
    minSuppVal f = (f.minSupp : WithTop (RlexIntVec r)) := by
  classical rw [minSuppVal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hf]

@[simp, grind =]
theorem minSuppVal_monomial_of_ne_zero (α : RlexIntVec r) {a : k} (ha : a ≠ 0) :
    minSuppVal (monomial α a : IteratedLaurentDivAlg k n ζ) = (α : WithTop (RlexIntVec r)) := by
  have hne : (monomial α a : IteratedLaurentDivAlg k n ζ) ≠ 0 := by simp [ha]
  rw [minSuppVal_of_ne_zero hne, WithTop.coe_eq_coe]
  have hm := minSupp_mem_support hne
  rwa [support_monomial_of_ne_zero α ha, Set.mem_singleton_iff] at hm

@[simp, grind =]
theorem minSuppVal_monomialOne (α : RlexIntVec r) :
    minSuppVal (monomialOne α : IteratedLaurentDivAlg k n ζ) = (α : WithTop (RlexIntVec r)) :=
  minSuppVal_monomial_of_ne_zero α (one_ne_zero (α := k))

@[simp]
theorem minSuppVal_algebraMap_of_ne_zero {a : k} (ha : a ≠ 0) :
    minSuppVal (algebraMap k (IteratedLaurentDivAlg k n ζ) a) = 0 := by
  rw [algebraMap_apply, minSuppVal_monomial_of_ne_zero 0 ha, WithTop.coe_zero]

theorem coeff_eq_zero_of_lt_minSuppVal {f : IteratedLaurentDivAlg k n ζ} {α : RlexIntVec r}
    (h : (α : WithTop (RlexIntVec r)) < minSuppVal f) : f.coeff α = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [minSuppVal_of_ne_zero hf, WithTop.coe_lt_coe] at h
    exact coeff_eq_zero_of_lt_minSupp h

theorem zero_lt_minSuppVal_iff {f : IteratedLaurentDivAlg k n ζ} :
    0 < minSuppVal f ↔ ∀ α ∈ f.support, 0 < α := by
  constructor
  · intro h α hα
    have hf : f ≠ 0 := support_nonempty_iff.mp ⟨α, hα⟩
    rw [minSuppVal_of_ne_zero hf, ← WithTop.coe_zero, WithTop.coe_lt_coe] at h
    exact h.trans_le (minSupp_le_of_mem_support hα)
  · intro h
    by_cases hf : f = 0
    · rw [hf, AddValuation.map_zero, ← WithTop.coe_zero]
      exact WithTop.coe_lt_top (0 : RlexIntVec r)
    · rw [minSuppVal_of_ne_zero hf, ← WithTop.coe_zero, WithTop.coe_lt_coe]
      exact h f.minSupp (minSupp_mem_support hf)

/-! #### Neumann geometric series and `DivisionRing` structure -/

private lemma support_pow_subset_closure (u : IteratedLaurentDivAlg k n ζ) (m : ℕ) :
    (u ^ m).support ⊆ AddSubmonoid.closure u.support := by
  induction m with
  | zero => rw [pow_zero, support_one, Set.singleton_subset_iff]; exact AddSubmonoid.zero_mem _
  | succ m ih =>
    rw [pow_succ']
    refine (support_mul_subset u (u ^ m)).trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure ha) (ih hb)

lemma isPWO_iUnion_support_powers {u : IteratedLaurentDivAlg k n ζ}
    (hu : 0 < minSuppVal u) : (⋃ m : ℕ, (u ^ m).support).IsPWO :=
  (u.isPWO_support.addSubmonoid_closure fun α hα ↦ (zero_lt_minSuppVal_iff.mp hu α hα).le).mono
    (Set.iUnion_subset fun m ↦ support_pow_subset_closure u m)

private lemma finite_pow_support_at {u : IteratedLaurentDivAlg k n ζ}
    (hu : 0 < minSuppVal u) (γ : RlexIntVec r) :
    {m : ℕ | (u ^ m).coeff γ ≠ 0}.Finite := by
  have hpwo : (⋃ m : ℕ, (u ^ m).support).IsPWO := isPWO_iUnion_support_powers hu
  by_cases hmem : γ ∈ ⋃ m : ℕ, (u ^ m).support
  · refine Set.WellFoundedOn.induction (P := fun y ↦ {m : ℕ | (u ^ m).coeff y ≠ 0}.Finite)
      hpwo.isWF hmem fun y _ ih ↦ ?_
    let A := Finset.antidiagonal u.isPWO_support hpwo y
    refine ((A.finite_toSet.biUnion fun pq hpq ↦
        ih pq.2 (Finset.mem_antidiagonal.mp (Finset.mem_coe.mp hpq)).2.1 ?_).image Nat.succ).union
          (Set.finite_singleton 0) |>.subset ?_
    · obtain ⟨hp, _, rfl⟩ := Finset.mem_antidiagonal.mp (Finset.mem_coe.mp hpq)
      exact lt_add_of_pos_left pq.2 (zero_lt_minSuppVal_iff.mp hu pq.1 hp)
    · rintro (_ | m) hm
      · exact Set.mem_union_right _ (Set.mem_singleton 0)
      · rw [Set.mem_ofPred_eq, pow_succ'] at hm
        obtain ⟨a, ha, b, hb, rfl⟩ := support_mul_subset u (u ^ m) hm
        refine Set.mem_union_left _ ⟨m, Set.mem_iUnion₂.mpr ⟨(a, b), ?_, hb⟩, rfl⟩
        rw [Finset.mem_coe, Finset.mem_antidiagonal]
        exact ⟨ha, Set.mem_iUnion.mpr ⟨m, hb⟩, rfl⟩
  · exact Set.finite_empty.subset fun m hm ↦ absurd (Set.mem_iUnion.mpr ⟨m, hm⟩) hmem

/-- Formal Neumann geometric series $\sum_{m=0}^\infty u^m$ for $u$ with $v(u) > 0$. -/
noncomputable def neumannSum (u : IteratedLaurentDivAlg k n ζ)
    (hu : 0 < minSuppVal u) : IteratedLaurentDivAlg k n ζ where
  coeff γ := ∑ᶠ m : ℕ, (u ^ m).coeff γ
  isPWO_support' := (isPWO_iUnion_support_powers hu).mono fun γ hγ ↦ by
    rw [Function.mem_support, finsum_eq_sum _ (finite_pow_support_at hu γ)] at hγ
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
    exact Set.mem_iUnion.mpr ⟨m, hm⟩

theorem neumannSum_coeff (u : IteratedLaurentDivAlg k n ζ) (hu : 0 < minSuppVal u)
    (γ : RlexIntVec r) :
    (neumannSum u hu).coeff γ = ∑ᶠ m : ℕ, (u ^ m).coeff γ := rfl

theorem one_sub_mul_neumannSum {u : IteratedLaurentDivAlg k n ζ} (hu : 0 < minSuppVal u) :
    (1 - u) * neumannSum u hu = 1 := by
  classical
  suffices hmul : u * neumannSum u hu = neumannSum u hu - 1 by
    rw [sub_mul, one_mul, hmul, sub_sub_cancel]
  ext γ
  have hU := isPWO_iUnion_support_powers hu
  have hsub : (neumannSum u hu).support ⊆ ⋃ m : ℕ, (u ^ m).support := fun α hα ↦ by
    rw [mem_support, neumannSum_coeff, finsum_eq_sum _ (finite_pow_support_at hu α)] at hα
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    exact Set.mem_iUnion.mpr ⟨m, hm⟩
  rw [mul_coeff_of_subset u.isPWO_support hU Set.Subset.rfl hsub γ, sub_coeff, neumannSum_coeff]
  let A := Finset.antidiagonal u.isPWO_support hU γ
  let M : Finset ℕ := (finite_pow_support_at hu γ).toFinset ∪
    A.biUnion fun pq ↦ (finite_pow_support_at hu pq.2).toFinset
  have hsum_pq : ∀ pq ∈ A, (neumannSum u hu).coeff pq.2 = ∑ m ∈ M, (u ^ m).coeff pq.2 := by
    intro pq hpq
    rw [neumannSum_coeff, finsum_eq_sum_of_support_subset]
    intro m hm
    rw [Function.mem_support] at hm
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨pq, hpq, (Set.Finite.mem_toFinset _).mpr hm⟩)
  have hLHS :
      (∑ pq ∈ A, u.coeff pq.1 * (neumannSum u hu).coeff pq.2 * (cocycleFactor n ζ pq.1 pq.2 : k)) =
        ∑ m ∈ M, (u ^ (m + 1)).coeff γ := by
    calc
      (∑ pq ∈ A, u.coeff pq.1 * (neumannSum u hu).coeff pq.2 * (cocycleFactor n ζ pq.1 pq.2 : k))
        = ∑ pq ∈ A, ∑ m ∈ M,
            u.coeff pq.1 * (u ^ m).coeff pq.2 * (cocycleFactor n ζ pq.1 pq.2 : k) :=
          Finset.sum_congr rfl fun pq hpq ↦ by rw [hsum_pq pq hpq, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ m ∈ M, ∑ pq ∈ A,
            u.coeff pq.1 * (u ^ m).coeff pq.2 * (cocycleFactor n ζ pq.1 pq.2 : k) :=
          Finset.sum_comm
      _ = ∑ m ∈ M, (u ^ (m + 1)).coeff γ :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [pow_succ', ← mul_coeff_of_subset u.isPWO_support hU Set.Subset.rfl
              (Set.subset_iUnion (fun l : ℕ ↦ (u ^ l).support) m) γ]
  rw [hLHS]
  let M' : Finset ℕ := insert 0 (M.image Nat.succ)
  have hRHS : (∑ᶠ m : ℕ, (u ^ m).coeff γ) = ∑ m ∈ M', (u ^ m).coeff γ := by
    rw [finsum_eq_sum_of_support_subset]
    intro m hm
    rw [Function.mem_support] at hm
    cases m with
    | zero => exact Finset.mem_insert_self 0 _
    | succ m =>
      rw [Finset.mem_coe, Finset.mem_insert]; right; rw [Finset.mem_image]
      refine ⟨m, ?_, rfl⟩
      have hγsup : γ ∈ (u ^ (m + 1)).support := hm
      rw [pow_succ'] at hγsup
      obtain ⟨a, ha, b, hb, hab⟩ := support_mul_subset u (u ^ m) hγsup
      have hpq : (a, b) ∈ A := Finset.mem_antidiagonal.mpr ⟨ha, Set.mem_iUnion.mpr ⟨m, hb⟩, hab⟩
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨(a, b), hpq, (Set.Finite.mem_toFinset _).mpr hb⟩)
  have h0_notMem : (0 : ℕ) ∉ M.image Nat.succ := by
    rw [Finset.mem_image]; rintro ⟨m, _, hm⟩; exact Nat.succ_ne_zero m hm
  rw [hRHS, Finset.sum_insert h0_notMem, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h),
    pow_zero]
  ring

lemma seriesInv_sub_pos {f : IteratedLaurentDivAlg k n ζ} (hf : f ≠ 0) :
    0 < minSuppVal (1 - f * monomial (-f.minSupp)
      ((f.coeff f.minSupp)⁻¹ * ((cocycleFactor n ζ f.minSupp (-f.minSupp))⁻¹ : kˣ))) := by
  let α₀ := f.minSupp
  let g : IteratedLaurentDivAlg k n ζ :=
    monomial (-α₀) ((f.coeff α₀)⁻¹ * ((cocycleFactor n ζ α₀ (-α₀))⁻¹ : kˣ))
  refine zero_lt_minSuppVal_iff.mpr fun γ hγ ↦ ?_
  have hfg_supp : ∀ β ∈ (f * g).support, 0 ≤ β := fun β hβ ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := support_mul_subset f g hβ
    have hv_eq : v = -α₀ := support_monomial_subset (-α₀) _ hv
    subst hv_eq; exact sub_nonneg.mpr (minSupp_le_of_mem_support hu)
  by_cases hγ0 : γ = 0
  · subst hγ0; exfalso; apply hγ; rw [sub_coeff, one_coeff_zero]
    have hfg0 : (f * g).coeff 0 = 1 := by
      have hset : Finset.antidiagonal f.isPWO_support g.isPWO_support 0 = {(α₀, -α₀)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_antidiagonal, mem_support, Finset.mem_singleton, Prod.ext_iff]
        constructor
        · rintro ⟨_, hv, huv⟩
          have hv_eq : v = -α₀ := support_monomial_subset (-α₀) _ hv
          subst hv_eq; exact ⟨eq_of_sub_eq_zero huv, rfl⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨coeff_minSupp_ne_zero hf, ?_, add_neg_cancel α₀⟩
          simp only [g, monomial_coeff_same]
          exact mul_ne_zero (inv_ne_zero (coeff_minSupp_ne_zero hf)) (Units.ne_zero _)
      rw [mul_coeff, hset, Finset.sum_singleton]
      simp only [g, monomial_coeff_same]
      calc
        f.coeff α₀ * ((f.coeff α₀)⁻¹ * ↑(cocycleFactor n ζ α₀ (-α₀))⁻¹) *
            ↑(cocycleFactor n ζ α₀ (-α₀))
          = (f.coeff α₀ * (f.coeff α₀)⁻¹) *
              (↑(cocycleFactor n ζ α₀ (-α₀))⁻¹ * ↑(cocycleFactor n ζ α₀ (-α₀))) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ (coeff_minSupp_ne_zero hf), Units.inv_mul, mul_one]
    rw [hfg0, sub_self]
  · rcases support_sub_subset 1 (f * g) hγ with h1 | hfg
    · rw [support_one, Set.mem_singleton_iff] at h1; exact absurd h1 hγ0
    · exact lt_of_le_of_ne (hfg_supp γ hfg) (Ne.symm hγ0)

/-- Multiplicative inverse on `IteratedLaurentDivAlg k n ζ` via leading-term normalization and
formal Neumann geometric series. -/
noncomputable def seriesInv (f : IteratedLaurentDivAlg k n ζ) : IteratedLaurentDivAlg k n ζ :=
  @dite _ (f = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hf ↦
    let g : IteratedLaurentDivAlg k n ζ :=
      monomial (-f.minSupp)
        ((f.coeff f.minSupp)⁻¹ * ((cocycleFactor n ζ f.minSupp (-f.minSupp))⁻¹ : kˣ))
    g * neumannSum (1 - f * g) (seriesInv_sub_pos hf)

noncomputable instance instInv : Inv (IteratedLaurentDivAlg k n ζ) where inv := seriesInv
theorem inv_def (f : IteratedLaurentDivAlg k n ζ) : f⁻¹ = seriesInv f := rfl

theorem inv_eq_of_ne_zero {f : IteratedLaurentDivAlg k n ζ} (hf : f ≠ 0) :
    f⁻¹ =
      monomial (-f.minSupp)
          ((f.coeff f.minSupp)⁻¹ * ((cocycleFactor n ζ f.minSupp (-f.minSupp))⁻¹ : kˣ)) *
        neumannSum
          (1 - f * monomial (-f.minSupp)
            ((f.coeff f.minSupp)⁻¹ * ((cocycleFactor n ζ f.minSupp (-f.minSupp))⁻¹ : kˣ)))
          (seriesInv_sub_pos hf) := by
  rw [inv_def]; dsimp [seriesInv]; exact dite_eq_right hf

private lemma mul_seriesInv_cancel {f : IteratedLaurentDivAlg k n ζ} (hf : f ≠ 0) :
    f * f⁻¹ = 1 := by
  rw [inv_def]; dsimp [seriesInv]; rw [dite_eq_right hf]
  let g : IteratedLaurentDivAlg k n ζ :=
    monomial (-f.minSupp)
      ((f.coeff f.minSupp)⁻¹ * ((cocycleFactor n ζ f.minSupp (-f.minSupp))⁻¹ : kˣ))
  have hsub : f * g = 1 - (1 - f * g) := (sub_sub_cancel 1 (f * g)).symm
  have h1 := one_sub_mul_neumannSum (seriesInv_sub_pos hf)
  rw [← mul_assoc]
  change (f * g) * neumannSum (1 - f * g) (seriesInv_sub_pos hf) = 1
  rwa [← hsub] at h1

noncomputable instance instDivisionRing : DivisionRing (IteratedLaurentDivAlg k n ζ) where
  inv := Inv.inv
  mul_inv_cancel := by intro a ha; exact mul_seriesInv_cancel ha
  inv_zero := by rw [inv_def]; dsimp [seriesInv]; exact dite_eq_left rfl
  nnqsmul := _
  qsmul := _

/-- Valuation unit-kernel decomposition `\eqref{e1-2}`: a unit $u \in D^\times$ satisfies
$v(u) = 0$ if and only if $u = c \cdot w$ for some $c \in k^\times$ and $w \in D^\times$ with
$v(w - 1) > 0$. -/
theorem exists_unit_minSuppVal_eq_zero_iff (u : (IteratedLaurentDivAlg k n ζ)ˣ) :
    minSuppVal (u : IteratedLaurentDivAlg k n ζ) = 0 ↔
      ∃ (c : kˣ) (w : (IteratedLaurentDivAlg k n ζ)ˣ),
        0 < minSuppVal ((w : IteratedLaurentDivAlg k n ζ) - 1) ∧
          (u : IteratedLaurentDivAlg k n ζ) =
            algebraMap k (IteratedLaurentDivAlg k n ζ) (c : k) *
              (w : IteratedLaurentDivAlg k n ζ) := by
  constructor
  · intro hv0
    have hu_ne : (u : IteratedLaurentDivAlg k n ζ) ≠ 0 := u.ne_zero
    have hmin : (u : IteratedLaurentDivAlg k n ζ).minSupp = 0 := by
      rw [minSuppVal_of_ne_zero hu_ne, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hv0
      exact hv0
    have hc0 : (u : IteratedLaurentDivAlg k n ζ).coeff 0 ≠ 0 :=
      hmin ▸ coeff_minSupp_ne_zero hu_ne
    let c : kˣ := Units.mk0 ((u : IteratedLaurentDivAlg k n ζ).coeff 0) hc0
    let cU : (IteratedLaurentDivAlg k n ζ)ˣ :=
      Units.map (algebraMap k (IteratedLaurentDivAlg k n ζ)).toMonoidHom c
    let w : (IteratedLaurentDivAlg k n ζ)ˣ := cU⁻¹ * u
    refine ⟨c, w, ?_, ?_⟩
    · have hw_val : (w : IteratedLaurentDivAlg k n ζ) =
          algebraMap k _ ((c⁻¹ : kˣ) : k) * (u : IteratedLaurentDivAlg k n ζ) := by
        rw [show (w : IteratedLaurentDivAlg k n ζ) = (cU⁻¹ : _) * (u : _) from Units.val_mul _ _,
          Units.coe_map_inv]; rfl
      refine zero_lt_minSuppVal_iff.mpr fun α hα ↦ ?_
      have hα_ne : α ≠ 0 := by
        rintro rfl; apply hα
        rw [hw_val, sub_coeff, one_coeff_zero, algebraMap_apply, coeff_monomial_zero_mul]
        change (c : k)⁻¹ * (u : IteratedLaurentDivAlg k n ζ).coeff 0 - 1 = 0
        have hcc : (u : IteratedLaurentDivAlg k n ζ).coeff 0 = (c : k) := rfl
        rw [hcc, inv_mul_cancel₀ c.ne_zero, sub_self]
      rcases support_sub_subset (w : IteratedLaurentDivAlg k n ζ) 1 hα with hwα | h1α
      · rw [hw_val, ← Algebra.smul_def] at hwα
        have huα : α ∈ (u : IteratedLaurentDivAlg k n ζ).support := by
          rw [mem_support] at hwα ⊢
          intro h0; rw [smul_coeff, h0, smul_zero] at hwα; exact hwα rfl
        have hle : 0 ≤ α := hmin ▸ minSupp_le_of_mem_support huα
        exact lt_of_le_of_ne hle hα_ne.symm
      · rw [support_one, Set.mem_singleton_iff] at h1α
        exact absurd h1α hα_ne
    · have hmul : (cU : IteratedLaurentDivAlg k n ζ) * (w : IteratedLaurentDivAlg k n ζ) = u := by
        rw [← Units.val_mul, show cU * w = u from mul_inv_cancel_left cU u]
      exact hmul.symm
  · rintro ⟨c, w, hw, hu_eq⟩
    rw [hu_eq, AddValuation.map_mul, minSuppVal_algebraMap_of_ne_zero c.ne_zero, zero_add]
    have hlt : minSuppVal (1 : IteratedLaurentDivAlg k n ζ) <
        minSuppVal ((w : IteratedLaurentDivAlg k n ζ) - 1) := by
      rwa [AddValuation.map_one]
    have heq := AddValuation.map_eq_of_lt_sub minSuppVal hlt
    rwa [AddValuation.map_one] at heq

/-- Surjectivity of `minSuppVal` onto `RlexIntVec r` on units. -/
theorem exists_unit_minSuppVal_eq (α : RlexIntVec r) :
    ∃ u : (IteratedLaurentDivAlg k n ζ)ˣ,
      minSuppVal (u : IteratedLaurentDivAlg k n ζ) = (α : WithTop (RlexIntVec r)) :=
  ⟨monomialOneUnit α, minSuppVal_monomialOne α⟩

end ValuationAndDivisionRing

end IteratedLaurentDivAlg

end Papers.arxiv_2408_12711

