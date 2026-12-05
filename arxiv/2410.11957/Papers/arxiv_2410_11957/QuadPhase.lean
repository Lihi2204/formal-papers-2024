module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Wadhwa, Laura Lewis, Elham Kashefi,
   Mina Doosti, "Agnostic Process Tomography", arXiv:2410.11957,
   https://arxiv.org/abs/2410.11957, DOI: https://doi.org/10.1103/q2nb-zg9m. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Quadratic `ZMod 4` Phases for Stabilizer States

This module provides the `ZMod 2` / `ZMod 4` phase arithmetic (`boolVecEquivZ2`, `z2Lift`,
`z2Double`, `halfZ2`, `iPow`) and the canonical `AddCommGroup` of quadratic `ZMod 4` phases
`QuadPhase W` on a binary subspace `W ≤ (Fin n → ZMod 2)`, together with the exact count
`QuadPhase.card_quadPhase : Fintype.card (QuadPhase W) = 4^k · 2^{k(k-1)/2}`.

## Main definitions

* `boolVecEquivZ2`, `z2Lift`, `z2Double`, `halfZ2`, `iPow`: bitstring and fourth-root-of-unity
  phase arithmetic.
* `QuadPhase`: canonical quadratic `ZMod 4` phases on a subspace `W ≤ (Fin n → ZMod 2)`.

## Main results

* `QuadPhase.card_quadPhase`: exact cardinality `4^k · 2^{k(k-1)/2}`.
-/

public section

namespace Papers.arxiv_2410_11957

open Finset
open scoped BigOperators

/-! ### Bitstring, `ZMod 2`, `ZMod 4`, and `i^a` arithmetic -/

/-- Exhaustive case split for `ZMod 2`. -/
theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exhaustive case split for `ZMod 4`. -/
theorem zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Convert a `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZ2 : Bool → ZMod 2
  | false => 0
  | true => 1

@[simp] theorem boolToZ2_false : boolToZ2 false = 0 := by rfl
@[simp] theorem boolToZ2_true : boolToZ2 true = 1 := by rfl

/-- Convert a `ZMod 2` element to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def z2ToBool (x : ZMod 2) : Bool := decide (x = 1)

@[simp] theorem z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> decide

@[simp] theorem boolToZ2_z2ToBool (x : ZMod 2) : boolToZ2 (z2ToBool x) = x := by
  rcases zmod2_cases x with rfl | rfl <;> decide

/-- Coordinatewise equivalence `(Fin n → Bool) ≃ (Fin n → ZMod 2)`. -/
def boolVecEquivZ2 (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) where
  toFun b i := boolToZ2 (b i)
  invFun x i := z2ToBool (x i)
  left_inv b := funext fun i => z2ToBool_boolToZ2 (b i)
  right_inv x := funext fun i => boolToZ2_z2ToBool (x i)

@[simp] theorem boolVecEquivZ2_apply {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    boolVecEquivZ2 n b i = boolToZ2 (b i) := by rfl

@[simp] theorem boolVecEquivZ2_symm_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    (boolVecEquivZ2 n).symm x i = z2ToBool (x i) := by rfl

/-- Canonical lift `ZMod 2 → ZMod 4` sending `0 ↦ 0` and `1 ↦ 1`. -/
def z2Lift (x : ZMod 2) : ZMod 4 := if x = 0 then 0 else 1

/-- Additive group embedding `ZMod 2 → ZMod 4` sending `0 ↦ 0` and `1 ↦ 2`. -/
def z2Double (x : ZMod 2) : ZMod 4 := 2 * z2Lift x

/-- Partial inverse `ZMod 4 → ZMod 2` of `z2Double` (`2 ↦ 1`, all others `↦ 0`). -/
def halfZ2 (x : ZMod 4) : ZMod 2 := if x = 2 then 1 else 0

/-- Fourth-root-of-unity phase `i^a ∈ {1, i, -1, -i}` for `a : ZMod 4`. -/
noncomputable def iPow (a : ZMod 4) : ℂ :=
  if a = 0 then 1 else if a = 1 then Complex.I else if a = 2 then -1 else -Complex.I

@[simp] theorem z2Lift_zero : z2Lift 0 = 0 := by decide
@[simp] theorem z2Lift_one : z2Lift 1 = 1 := by decide
@[simp] theorem z2Double_zero : z2Double 0 = 0 := by decide
@[simp] theorem z2Double_one : z2Double 1 = 2 := by decide
@[simp] theorem halfZ2_zero : halfZ2 0 = 0 := by decide
@[simp] theorem halfZ2_two : halfZ2 2 = 1 := by decide

theorem z2Lift_add (a b : ZMod 2) :
    z2Lift (a + b) = z2Lift a + z2Lift b + z2Double (a * b) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

theorem z2Double_add (a b : ZMod 2) :
    z2Double (a + b) = z2Double a + z2Double b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

theorem two_mul_z2Double (a : ZMod 2) : 2 * z2Double a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem z2Double_mul_eq (a b : ZMod 2) : z2Double (a * b) = 2 * z2Lift a * z2Lift b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

theorem halfZ2_z2Double (a : ZMod 2) : halfZ2 (z2Double a) = a := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem z2Double_halfZ2 {x : ZMod 4} (hx : 2 * x = 0) : z2Double (halfZ2 x) = x := by
  rcases zmod4_cases x with rfl | rfl | rfl | rfl
  · decide
  · exact absurd hx (by decide)
  · decide
  · exact absurd hx (by decide)

theorem halfZ2_add {x y : ZMod 4} (hx : 2 * x = 0) (hy : 2 * y = 0) :
    halfZ2 (x + y) = halfZ2 x + halfZ2 y := by
  rcases zmod4_cases x with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases y with rfl | rfl | rfl | rfl <;>
    first | decide | exact absurd hx (by decide) | exact absurd hy (by decide)

@[simp] theorem iPow_zero : iPow 0 = 1 := by simp [iPow]
@[simp] theorem iPow_one : iPow 1 = Complex.I := by
  simp only [iPow, show (1 : ZMod 4) ≠ 0 by decide, ↓reduceIte]
@[simp] theorem iPow_two : iPow 2 = -1 := by
  simp only [iPow, show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide, ↓reduceIte]
@[simp] theorem iPow_three : iPow 3 = -Complex.I := by
  simp only [iPow, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
    show (3 : ZMod 4) ≠ 2 by decide, ↓reduceIte]

theorem iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases b with rfl | rfl | rfl | rfl <;>
    simp only [add_zero, zero_add,
      show (1 : ZMod 4) + 1 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide,
      show (1 : ZMod 4) + 3 = 0 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
      show (2 : ZMod 4) + 2 = 0 by decide, show (2 : ZMod 4) + 3 = 1 by decide,
      show (3 : ZMod 4) + 1 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide,
      show (3 : ZMod 4) + 3 = 2 by decide,
      iPow_zero, iPow_one, iPow_two, iPow_three] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring

theorem star_iPow (a : ZMod 4) : star (iPow a) = iPow (-a) := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
    simp only [neg_zero,
      show -(1 : ZMod 4) = 3 by decide, show -(2 : ZMod 4) = 2 by decide,
      show -(3 : ZMod 4) = 1 by decide,
      iPow_zero, iPow_one, iPow_two, iPow_three,
      star_one, star_neg, Complex.star_def, Complex.conj_I, neg_neg]

theorem iPow_sub (a b : ZMod 4) : iPow (a - b) = iPow a * star (iPow b) := by
  rw [sub_eq_add_neg, iPow_add, star_iPow]

theorem iPow_mul_star_self (a : ZMod 4) : iPow a * star (iPow a) = 1 := by
  rw [← iPow_sub, sub_self, iPow_zero]

theorem norm_iPow (a : ZMod 4) : ‖iPow a‖ = 1 := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;> simp

theorem iPow_injective : Function.Injective iPow := by
  intro a b h
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases b with rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (simp only [iPow_zero, iPow_one, iPow_two, iPow_three] at h
       have hre := congrArg Complex.re h
       have him := congrArg Complex.im h
       simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
         Complex.neg_re, Complex.neg_im] at hre him
       linarith)

theorem iPow_z2Double (a : ZMod 2) : iPow (z2Double a) = if a = 0 then 1 else -1 := by
  rcases zmod2_cases a with rfl | rfl
  · simp
  · simp [show (1 : ZMod 2) ≠ 0 by decide]

/-! ### Quadratic `ZMod 4` phases on binary subspaces -/

/-- A quadratic `ZMod 4`-valued phase function on a binary subspace `W ≤ (Fin n → ZMod 2)`
satisfying `φ(0) = 0`, `2 · β(u, v) = 0`, and bilinearity of
`β(u, v) := φ(u + v) - φ(u) - φ(v)`. -/
@[ext]
structure QuadPhase {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : Type where
  /-- Underlying phase map `W → ZMod 4`. -/
  toFun : W → ZMod 4
  /-- Normalization `φ(0) = 0`. -/
  map_zero : toFun 0 = 0
  /-- The polarization `φ(u + v) - φ(u) - φ(v)` takes values in `{0, 2}`. -/
  two_mul_bilin : ∀ u v : W, 2 * (toFun (u + v) - toFun u - toFun v) = 0
  /-- Left additivity of the polarization `β(u, v) = φ(u + v) - φ(u) - φ(v)`. -/
  bilin_add_left : ∀ u v w : W,
    toFun (u + v + w) - toFun (u + v) - toFun w =
      (toFun (u + w) - toFun u - toFun w) + (toFun (v + w) - toFun v - toFun w)

namespace QuadPhase

variable {n : ℕ} {W W' : Submodule (ZMod 2) (Fin n → ZMod 2)}

/-- The associated symmetric bilinear form `β(u, v) = φ(u + v) - φ(u) - φ(v) ∈ {0, 2}`. -/
def bilin (φ : QuadPhase W) (u v : W) : ZMod 4 :=
  φ.toFun (u + v) - φ.toFun u - φ.toFun v

theorem bilin_eq (φ : QuadPhase W) (u v : W) :
    φ.bilin u v = φ.toFun (u + v) - φ.toFun u - φ.toFun v := by rfl

theorem bilin_comm (φ : QuadPhase W) (u v : W) : φ.bilin u v = φ.bilin v u := by
  simp only [bilin, add_comm]
  ring

theorem bilin_zero_left (φ : QuadPhase W) (v : W) : φ.bilin 0 v = 0 := by
  simp [bilin, φ.map_zero]

theorem bilin_zero_right (φ : QuadPhase W) (u : W) : φ.bilin u 0 = 0 := by
  rw [bilin_comm, bilin_zero_left]

theorem bilin_add_right (φ : QuadPhase W) (u v w : W) :
    φ.bilin u (v + w) = φ.bilin u v + φ.bilin u w := by
  rw [φ.bilin_comm, φ.bilin_comm u v, φ.bilin_comm u w]
  exact φ.bilin_add_left v w u

theorem bilin_self (φ : QuadPhase W) (u : W) : φ.bilin u u = 2 * φ.toFun u := by
  have huu : u + u = 0 := by
    ext i
    have h2 : (u.1 i : ZMod 2) + u.1 i = 0 := by
      rcases zmod2_cases (u.1 i) with h | h <;> rw [h] <;> decide
    exact h2
  simp only [bilin, huu, φ.map_zero, zero_sub]
  rcases zmod4_cases (φ.toFun u) with h | h | h | h <;> rw [h] <;> decide

theorem bilin_smul_left (φ : QuadPhase W) (c : ZMod 2) (u v : W) :
    φ.bilin (c • u) v = z2Lift c * φ.bilin u v := by
  rcases zmod2_cases c with rfl | rfl
  · simp [bilin_zero_left]
  · simp

theorem bilin_smul_right (φ : QuadPhase W) (u : W) (c : ZMod 2) (v : W) :
    φ.bilin u (c • v) = z2Lift c * φ.bilin u v := by
  rw [bilin_comm, bilin_smul_left, bilin_comm]

/-- Zero quadratic phase. -/
def zero (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : QuadPhase W where
  toFun _ := 0
  map_zero := rfl
  two_mul_bilin _ _ := by simp
  bilin_add_left _ _ _ := by simp

/-- Pointwise sum of two quadratic phases. -/
def add (φ ψ : QuadPhase W) : QuadPhase W where
  toFun u := φ.toFun u + ψ.toFun u
  map_zero := by simp [φ.map_zero, ψ.map_zero]
  two_mul_bilin u v := by
    have h1 := φ.two_mul_bilin u v
    have h2 := ψ.two_mul_bilin u v
    linear_combination h1 + h2
  bilin_add_left u v w := by
    have h1 := φ.bilin_add_left u v w
    have h2 := ψ.bilin_add_left u v w
    linear_combination h1 + h2

/-- Pointwise negation of a quadratic phase. -/
def neg (φ : QuadPhase W) : QuadPhase W where
  toFun u := -φ.toFun u
  map_zero := by simp [φ.map_zero]
  two_mul_bilin u v := by
    have h1 := φ.two_mul_bilin u v
    linear_combination -h1
  bilin_add_left u v w := by
    have h1 := φ.bilin_add_left u v w
    linear_combination -h1

/-- Scalar multiplication of a quadratic phase by `c : ZMod 4`. -/
def smul (c : ZMod 4) (φ : QuadPhase W) : QuadPhase W where
  toFun u := c * φ.toFun u
  map_zero := by simp [φ.map_zero]
  two_mul_bilin u v := by
    have h1 := φ.two_mul_bilin u v
    linear_combination c * h1
  bilin_add_left u v w := by
    have h1 := φ.bilin_add_left u v w
    linear_combination c * h1

instance instZeroQuadPhase : Zero (QuadPhase W) := ⟨QuadPhase.zero W⟩
instance instAddQuadPhase : Add (QuadPhase W) := ⟨QuadPhase.add⟩
instance instNegQuadPhase : Neg (QuadPhase W) := ⟨QuadPhase.neg⟩
instance instSubQuadPhase : Sub (QuadPhase W) := ⟨fun φ ψ => QuadPhase.add φ (QuadPhase.neg ψ)⟩

instance instAddCommGroupQuadPhase : AddCommGroup (QuadPhase W) where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl
  add_assoc a b c := by ext u; exact add_assoc _ _ _
  zero_add a := by ext u; exact zero_add _
  add_zero a := by ext u; exact add_zero _
  add_comm a b := by ext u; exact add_comm _ _
  neg_add_cancel a := by ext u; exact neg_add_cancel _

@[simp] theorem zero_toFun (u : W) : (0 : QuadPhase W).toFun u = 0 := by rfl
@[simp] theorem add_toFun (φ ψ : QuadPhase W) (u : W) :
    (φ + ψ).toFun u = φ.toFun u + ψ.toFun u := by rfl
@[simp] theorem neg_toFun (φ : QuadPhase W) (u : W) : (-φ).toFun u = -φ.toFun u := by rfl
@[simp] theorem sub_toFun (φ ψ : QuadPhase W) (u : W) :
    (φ - ψ).toFun u = φ.toFun u - ψ.toFun u := by
  rw [sub_eq_add_neg, add_toFun, neg_toFun, sub_eq_add_neg]
@[simp] theorem smul_toFun (c : ZMod 4) (φ : QuadPhase W) (u : W) :
    (φ.smul c).toFun u = c * φ.toFun u := by rfl

theorem sum_toFun {ι : Type*} (s : Finset ι) (f : ι → QuadPhase W) (u : W) :
    (∑ i ∈ s, f i).toFun u = ∑ i ∈ s, (f i).toFun u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_toFun, ih]

/-- Quadratic phase `w ↦ z2Lift (ℓ w)` from any linear functional `ℓ : W →ₗ[ZMod 2] ZMod 2`. -/
def ofLinear (ℓ : W →ₗ[ZMod 2] ZMod 2) : QuadPhase W where
  toFun u := z2Lift (ℓ u)
  map_zero := by simp
  two_mul_bilin u v := by
    rw [map_add, z2Lift_add]
    have h : z2Lift (ℓ u) + z2Lift (ℓ v) + z2Double (ℓ u * ℓ v) -
        z2Lift (ℓ u) - z2Lift (ℓ v) = z2Double (ℓ u * ℓ v) := by ring
    rw [h, two_mul_z2Double]
  bilin_add_left u v w := by
    have h1 : ∀ a b : ZMod 2,
        z2Lift (a + b) - z2Lift a - z2Lift b = z2Double (a * b) := fun a b => by
      rw [z2Lift_add]; ring
    rw [map_add ℓ (u + v) w, h1 (ℓ (u + v)) (ℓ w), map_add ℓ u w, h1 (ℓ u) (ℓ w),
      map_add ℓ v w, h1 (ℓ v) (ℓ w), map_add ℓ u v, add_mul, z2Double_add]

@[simp] theorem ofLinear_toFun (ℓ : W →ₗ[ZMod 2] ZMod 2) (u : W) :
    (ofLinear ℓ).toFun u = z2Lift (ℓ u) := by rfl

theorem bilin_ofLinear (ℓ : W →ₗ[ZMod 2] ZMod 2) (u v : W) :
    (ofLinear ℓ).bilin u v = z2Double (ℓ u * ℓ v) := by
  simp only [bilin, ofLinear_toFun, map_add, z2Lift_add]
  ring

/-- Additive `{0, 2}`-valued phase `w ↦ z2Double (ℓ w)` from a linear functional `ℓ`. -/
def ofLinearDouble (ℓ : W →ₗ[ZMod 2] ZMod 2) : QuadPhase W where
  toFun u := z2Double (ℓ u)
  map_zero := by simp
  two_mul_bilin u v := by
    rw [map_add, z2Double_add]
    ring
  bilin_add_left u v w := by
    simp only [map_add, z2Double_add]
    ring

@[simp] theorem ofLinearDouble_toFun (ℓ : W →ₗ[ZMod 2] ZMod 2) (u : W) :
    (ofLinearDouble ℓ).toFun u = z2Double (ℓ u) := by rfl

/-- Pure bilinear `{0, 2}`-valued quadratic phase `w ↦ z2Double (ℓ₁ w * ℓ₂ w)`. -/
def ofBilinDouble (ℓ₁ ℓ₂ : W →ₗ[ZMod 2] ZMod 2) : QuadPhase W where
  toFun u := z2Double (ℓ₁ u * ℓ₂ u)
  map_zero := by simp
  two_mul_bilin u v := by
    have h : z2Double (ℓ₁ (u + v) * ℓ₂ (u + v)) - z2Double (ℓ₁ u * ℓ₂ u) -
        z2Double (ℓ₁ v * ℓ₂ v) = z2Double (ℓ₁ u * ℓ₂ v + ℓ₁ v * ℓ₂ u) := by
      rw [map_add, map_add, show (ℓ₁ u + ℓ₁ v) * (ℓ₂ u + ℓ₂ v) =
        ℓ₁ u * ℓ₂ u + ℓ₁ v * ℓ₂ v + (ℓ₁ u * ℓ₂ v + ℓ₁ v * ℓ₂ u) by ring,
        z2Double_add, z2Double_add]
      ring
    rw [h, two_mul_z2Double]
  bilin_add_left u v w := by
    have h : ∀ x y : W,
        z2Double (ℓ₁ (x + y) * ℓ₂ (x + y)) - z2Double (ℓ₁ x * ℓ₂ x) - z2Double (ℓ₁ y * ℓ₂ y) =
          z2Double (ℓ₁ x * ℓ₂ y + ℓ₁ y * ℓ₂ x) := by
      intro x y
      rw [map_add, map_add, show (ℓ₁ x + ℓ₁ y) * (ℓ₂ x + ℓ₂ y) =
        ℓ₁ x * ℓ₂ x + ℓ₁ y * ℓ₂ y + (ℓ₁ x * ℓ₂ y + ℓ₁ y * ℓ₂ x) by ring,
        z2Double_add, z2Double_add]
      ring
    rw [h (u + v) w, h u w, h v w, map_add, map_add,
      show (ℓ₁ u + ℓ₁ v) * ℓ₂ w + ℓ₁ w * (ℓ₂ u + ℓ₂ v) =
        (ℓ₁ u * ℓ₂ w + ℓ₁ w * ℓ₂ u) + (ℓ₁ v * ℓ₂ w + ℓ₁ w * ℓ₂ v) by ring,
      z2Double_add]

@[simp] theorem ofBilinDouble_toFun (ℓ₁ ℓ₂ : W →ₗ[ZMod 2] ZMod 2) (u : W) :
    (ofBilinDouble ℓ₁ ℓ₂).toFun u = z2Double (ℓ₁ u * ℓ₂ u) := by rfl

theorem bilin_ofBilinDouble (ℓ₁ ℓ₂ : W →ₗ[ZMod 2] ZMod 2) (u v : W) :
    (ofBilinDouble ℓ₁ ℓ₂).bilin u v = z2Double (ℓ₁ u * ℓ₂ v + ℓ₁ v * ℓ₂ u) := by
  simp only [bilin, ofBilinDouble_toFun, map_add]
  rw [show (ℓ₁ u + ℓ₁ v) * (ℓ₂ u + ℓ₂ v) =
      ℓ₁ u * ℓ₂ u + ℓ₁ v * ℓ₂ v + (ℓ₁ u * ℓ₂ v + ℓ₁ v * ℓ₂ u) by ring,
    z2Double_add, z2Double_add]
  ring

/-- Basepoint shift `w ↦ φ(u + w) - φ(u)` of a quadratic phase by `u ∈ W`. -/
def shift (φ : QuadPhase W) (u : W) : QuadPhase W where
  toFun w := φ.toFun (u + w) - φ.toFun u
  map_zero := by simp
  two_mul_bilin v w := by
    have hpol : (φ.toFun (u + (v + w)) - φ.toFun u) - (φ.toFun (u + v) - φ.toFun u) -
        (φ.toFun (u + w) - φ.toFun u) = φ.toFun (v + w) - φ.toFun v - φ.toFun w := by
      have h1 := φ.bilin_add_left u v w
      rw [add_assoc] at h1
      linear_combination h1
    rw [hpol]
    exact φ.two_mul_bilin v w
  bilin_add_left v w z := by
    have hpol : ∀ x y : W,
        (φ.toFun (u + (x + y)) - φ.toFun u) - (φ.toFun (u + x) - φ.toFun u) -
          (φ.toFun (u + y) - φ.toFun u) = φ.toFun (x + y) - φ.toFun x - φ.toFun y := by
      intro x y
      have h1 := φ.bilin_add_left u x y
      rw [add_assoc] at h1
      linear_combination h1
    rw [hpol (v + w) z, hpol v z, hpol w z]
    exact φ.bilin_add_left v w z

@[simp] theorem shift_toFun (φ : QuadPhase W) (u w : W) :
    (φ.shift u).toFun w = φ.toFun (u + w) - φ.toFun u := by rfl

/-- Pullback of a quadratic phase along any `ZMod 2`-linear map `f : W →ₗ[ZMod 2] W'`. -/
def comap (φ : QuadPhase W') (f : W →ₗ[ZMod 2] W') : QuadPhase W where
  toFun u := φ.toFun (f u)
  map_zero := by simp [φ.map_zero]
  two_mul_bilin u v := by
    rw [map_add]
    exact φ.two_mul_bilin (f u) (f v)
  bilin_add_left u v w := by
    simp only [map_add]
    exact φ.bilin_add_left (f u) (f v) (f w)

@[simp] theorem comap_toFun (φ : QuadPhase W') (f : W →ₗ[ZMod 2] W') (u : W) :
    (φ.comap f).toFun u = φ.toFun (f u) := by rfl

/-- The half-bilinear functional `w ↦ halfZ2 (φ.bilin u w)` is `ZMod 2`-linear. -/
def halfBilinLin (φ : QuadPhase W) (u : W) : W →ₗ[ZMod 2] ZMod 2 where
  toFun w := halfZ2 (φ.bilin u w)
  map_add' v w := by
    rw [φ.bilin_add_right]
    exact halfZ2_add (φ.two_mul_bilin u v) (φ.two_mul_bilin u w)
  map_smul' c w := by
    rcases zmod2_cases c with rfl | rfl
    · simp [bilin_zero_right, halfZ2, show (0 : ZMod 4) ≠ 2 by decide]
    · simp

@[simp] theorem halfBilinLin_apply (φ : QuadPhase W) (u w : W) :
    φ.halfBilinLin u w = halfZ2 (φ.bilin u w) := by rfl

theorem z2Double_halfBilinLin (φ : QuadPhase W) (u w : W) :
    z2Double (φ.halfBilinLin u w) = φ.bilin u w :=
  z2Double_halfZ2 (φ.two_mul_bilin u w)

noncomputable instance instFintypeQuadPhase : Fintype (QuadPhase W) := by
  classical
  let e : QuadPhase W ≃ {f : W → ZMod 4 // f 0 = 0 ∧
      (∀ u v : W, 2 * (f (u + v) - f u - f v) = 0) ∧
      (∀ u v w : W, f (u + v + w) - f (u + v) - f w =
        (f (u + w) - f u - f w) + (f (v + w) - f v - f w))} :=
    { toFun := fun φ => ⟨φ.toFun, φ.map_zero, φ.two_mul_bilin, φ.bilin_add_left⟩
      invFun := fun f => ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Cardinality of the strict upper triangle `{p : Fin k × Fin k // p.1 < p.2}`. -/
private theorem card_strictUpper (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} = k * (k - 1) / 2 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let e : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} ≃
        ({p : Fin k × Fin k // p.1 < p.2} ⊕ Fin k) :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ =>
          if hj : j.1 < k then
            Sum.inl ⟨⟨⟨i.1, lt_trans hij hj⟩, ⟨j.1, hj⟩⟩, hij⟩
          else
            Sum.inr ⟨i.1, by have h1 : i.1 < j.1 := hij; have h2 : j.1 < k + 1 := j.2; omega⟩
        invFun := fun s => match s with
          | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨⟨i.castSucc, j.castSucc⟩, hij⟩
          | Sum.inr i => ⟨⟨i.castSucc, Fin.last k⟩, i.2⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
          by_cases hj : j.1 < k
          · simp [hj]
          · have h2 : j.1 < k + 1 := j.2
            have hjk : j = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
            simp [hjk]
        right_inv := fun s => by
          cases s with
          | inl p =>
            rcases p with ⟨⟨i, j⟩, hij⟩
            simp [j.2]
          | inr i =>
            simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
    have hmul : k * (k - 1) + 2 * k = (k + 1) * k := by
      cases k with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel]
    omega

/-- Two quadratic phases on `W` that agree on a basis `b` and on the upper-triangular pairings
`halfZ2 (φ.bilin (b r) (b s))` (`r < s`) are equal. -/
private theorem eq_of_basis_eq {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) W)
    (φ₁ φ₂ : QuadPhase W)
    (hval : ∀ j : Fin k, φ₁.toFun (b j) = φ₂.toFun (b j))
    (hbil : ∀ r s : Fin k, r < s →
      halfZ2 (φ₁.bilin (b r) (b s)) = halfZ2 (φ₂.bilin (b r) (b s))) :
    φ₁ = φ₂ := by
  set ψ : QuadPhase W := φ₁ - φ₂
  have hψ_basis : ∀ j : Fin k, ψ.toFun (b j) = 0 := by
    intro j
    simp [ψ, hval j]
  have hψ_bilin_add_left : ∀ u v w : W, ψ.bilin (u + v) w = ψ.bilin u w + ψ.bilin v w :=
    fun u v w => ψ.bilin_add_left u v w
  have hψ_bilin_basis : ∀ r s : Fin k, ψ.bilin (b r) (b s) = 0 := by
    intro r s
    rcases lt_trichotomy r s with hrs | rfl | hsr
    · have hbil_eq : φ₁.bilin (b r) (b s) = φ₂.bilin (b r) (b s) := by
        rw [← φ₁.z2Double_halfBilinLin (b r) (b s), ← φ₂.z2Double_halfBilinLin (b r) (b s),
          halfBilinLin_apply, halfBilinLin_apply, hbil r s hrs]
      simp only [ψ, bilin, sub_toFun]
      have heq : (φ₁.toFun (b r + b s) - φ₂.toFun (b r + b s)) -
          (φ₁.toFun (b r) - φ₂.toFun (b r)) - (φ₁.toFun (b s) - φ₂.toFun (b s)) =
          φ₁.bilin (b r) (b s) - φ₂.bilin (b r) (b s) := by
        simp only [bilin]; ring
      rw [heq, hbil_eq, sub_self]
    · rw [ψ.bilin_self, hψ_basis r, mul_zero]
    · rw [ψ.bilin_comm]
      have hbil_eq : φ₁.bilin (b s) (b r) = φ₂.bilin (b s) (b r) := by
        rw [← φ₁.z2Double_halfBilinLin (b s) (b r), ← φ₂.z2Double_halfBilinLin (b s) (b r),
          halfBilinLin_apply, halfBilinLin_apply, hbil s r hsr]
      simp only [ψ, bilin, sub_toFun]
      have heq : (φ₁.toFun (b s + b r) - φ₂.toFun (b s + b r)) -
          (φ₁.toFun (b s) - φ₂.toFun (b s)) - (φ₁.toFun (b r) - φ₂.toFun (b r)) =
          φ₁.bilin (b s) (b r) - φ₂.bilin (b s) (b r) := by
        simp only [bilin]; ring
      rw [heq, hbil_eq, sub_self]
  have hψ_bilin : ∀ u v : W, ψ.bilin u v = 0 := by
    have hleft_sum : ∀ (S : Finset (Fin k)) (c : Fin k → ZMod 2) (v : W),
        ψ.bilin (∑ j ∈ S, c j • b j) v = ∑ j ∈ S, z2Lift (c j) * ψ.bilin (b j) v := by
      intro S c v
      induction S using Finset.induction_on with
      | empty => simp [bilin_zero_left]
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hψ_bilin_add_left,
          ψ.bilin_smul_left, ih]
    have hright_sum : ∀ (u : W) (S : Finset (Fin k)) (c : Fin k → ZMod 2),
        ψ.bilin u (∑ j ∈ S, c j • b j) = ∑ j ∈ S, z2Lift (c j) * ψ.bilin u (b j) := by
      intro u S c
      rw [ψ.bilin_comm, hleft_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [ψ.bilin_comm]
    intro u v
    rw [← b.sum_repr u, ← b.sum_repr v, hleft_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hright_sum]
    have h0 : ∑ j : Fin k, z2Lift ((b.repr v) j) * ψ.bilin (b r) (b j) = 0 := by
      refine Finset.sum_eq_zero fun s _ => by rw [hψ_bilin_basis r s, mul_zero]
    rw [h0, mul_zero]
  have hψ_add : ∀ u v : W, ψ.toFun (u + v) = ψ.toFun u + ψ.toFun v := by
    intro u v
    have h := hψ_bilin u v
    simp only [bilin] at h
    linear_combination h
  have hψ_zero : ψ = 0 := by
    ext u
    rw [← b.sum_repr u, zero_toFun]
    have hsum : ∀ (S : Finset (Fin k)) (c : Fin k → ZMod 2),
        ψ.toFun (∑ j ∈ S, c j • b j) = 0 := by
      intro S c
      induction S using Finset.induction_on with
      | empty => simp [ψ.map_zero]
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, hψ_add, ih, add_zero]
        rcases zmod2_cases (c a) with hc | hc <;> rw [hc]
        · simp [ψ.map_zero]
        · simp [hψ_basis a]
    exact hsum Finset.univ (fun j => b.repr u j)
  exact sub_eq_zero.mp hψ_zero

private noncomputable def toParams {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) W)
    (φ : QuadPhase W) :
    (Fin k → ZMod 4) × ({p : Fin k × Fin k // p.1 < p.2} → ZMod 2) :=
  (fun j => φ.toFun (b j), fun p => halfZ2 (φ.bilin (b p.1.1) (b p.1.2)))

private theorem toParams_fst {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) W)
    (φ : QuadPhase W) (j : Fin k) :
    (toParams b φ).1 j = φ.toFun (b j) := rfl

private theorem toParams_snd {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) W)
    (φ : QuadPhase W) (p : {p : Fin k × Fin k // p.1 < p.2}) :
    (toParams b φ).2 p = halfZ2 (φ.bilin (b p.1.1) (b p.1.2)) := rfl

private noncomputable def ofParams {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) W)
    (x : (Fin k → ZMod 4) × ({p : Fin k × Fin k // p.1 < p.2} → ZMod 2)) : QuadPhase W :=
  (∑ j : Fin k, (ofLinear (b.coord j)).smul (x.1 j)) +
  (∑ p : {p : Fin k × Fin k // p.1 < p.2},
    (ofBilinDouble (b.coord p.1.1) (b.coord p.1.2)).smul (z2Lift (x.2 p)))

private theorem ofParams_toFun {k : ℕ} (b : Module.Basis (Fin k) (ZMod 2) W)
    (ℓ : Fin k → ZMod 4) (B : {p : Fin k × Fin k // p.1 < p.2} → ZMod 2) (u : W) :
    (ofParams b (ℓ, B)).toFun u =
      (∑ j : Fin k, ℓ j * z2Lift (b.coord j u)) +
      (∑ p : {p : Fin k × Fin k // p.1 < p.2},
        z2Lift (B p) * z2Double (b.coord p.1.1 u * b.coord p.1.2 u)) := by
  simp only [ofParams, add_toFun, sum_toFun, smul_toFun, ofLinear_toFun, ofBilinDouble_toFun]

/-- Exact count of quadratic `ZMod 4` phases on any `k`-dimensional binary subspace `W`:
`|QuadPhase W| = 4^k · 2^{k(k-1)/2}`. -/
theorem card_quadPhase (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    let k := Module.finrank (ZMod 2) W
    Fintype.card (QuadPhase W) = 4 ^ k * 2 ^ (k * (k - 1) / 2) := by
  intro k
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let b : Module.Basis (Fin k) (ZMod 2) W := Module.finBasis (ZMod 2) W
  let U := {p : Fin k × Fin k // p.1 < p.2}
  have hcoord : ∀ x y : Fin k, b.coord x (b y) = if x = y then 1 else 0 := by
    intro x y
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : x = y <;> simp [h, eq_comm]
  have hright : Function.RightInverse (ofParams b) (toParams b) := by
    intro ⟨ℓ, B⟩
    ext1
    · funext r
      change (ofParams b (ℓ, B)).toFun (b r) = ℓ r
      rw [ofParams_toFun]
      have h1 : ∑ j : Fin k, ℓ j * z2Lift (b.coord j (b r)) = ℓ r := by
        trans ∑ j : Fin k, if j = r then ℓ r else 0
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcoord]
          by_cases hjr : j = r
          · subst hjr; simp
          · simp [hjr]
        · simp
      have h2 : ∑ p : U, z2Lift (B p) * z2Double (b.coord p.1.1 (b r) * b.coord p.1.2 (b r)) =
          0 := by
        refine Finset.sum_eq_zero fun ⟨⟨i, j⟩, hij⟩ _ => ?_
        rw [hcoord, hcoord]
        by_cases hir : i = r
        · subst hir
          simp [ne_of_gt hij]
        · simp [hir]
      rw [h1, h2, add_zero]
    · funext ⟨⟨r, s⟩, hrs⟩
      change halfZ2 ((ofParams b (ℓ, B)).bilin (b r) (b s)) = B ⟨⟨r, s⟩, hrs⟩
      have hbil : (ofParams b (ℓ, B)).bilin (b r) (b s) = z2Double (B ⟨⟨r, s⟩, hrs⟩) := by
        simp only [bilin, ofParams_toFun, map_add]
        have hlin : ∑ j : Fin k, ℓ j * z2Lift (b.coord j (b r) + b.coord j (b s)) -
            ∑ j : Fin k, ℓ j * z2Lift (b.coord j (b r)) -
            ∑ j : Fin k, ℓ j * z2Lift (b.coord j (b s)) = 0 := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [z2Lift_add]
          have hprod0 : b.coord j (b r) * b.coord j (b s) = 0 := by
            rw [hcoord, hcoord]
            by_cases hjr : j = r
            · subst hjr
              simp [ne_of_lt hrs]
            · simp [hjr]
          rw [hprod0, z2Double_zero]
          ring
        have hquad : ∑ p : U, z2Lift (B p) * z2Double
              ((b.coord p.1.1 (b r) + b.coord p.1.1 (b s)) *
                (b.coord p.1.2 (b r) + b.coord p.1.2 (b s))) -
            ∑ p : U, z2Lift (B p) * z2Double (b.coord p.1.1 (b r) * b.coord p.1.2 (b r)) -
            ∑ p : U, z2Lift (B p) * z2Double (b.coord p.1.1 (b s) * b.coord p.1.2 (b s)) =
            z2Double (B ⟨⟨r, s⟩, hrs⟩) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          trans ∑ p : U, if p = ⟨⟨r, s⟩, hrs⟩ then z2Double (B ⟨⟨r, s⟩, hrs⟩) else 0
          · refine Finset.sum_congr rfl fun p _ => ?_
            rcases p with ⟨⟨i, j⟩, hij⟩
            have hcross : z2Lift (B ⟨⟨i, j⟩, hij⟩) * z2Double
                  ((b.coord i (b r) + b.coord i (b s)) *
                    (b.coord j (b r) + b.coord j (b s))) -
                z2Lift (B ⟨⟨i, j⟩, hij⟩) * z2Double (b.coord i (b r) * b.coord j (b r)) -
                z2Lift (B ⟨⟨i, j⟩, hij⟩) * z2Double (b.coord i (b s) * b.coord j (b s)) =
                z2Lift (B ⟨⟨i, j⟩, hij⟩) * z2Double
                  (b.coord i (b r) * b.coord j (b s) + b.coord i (b s) * b.coord j (b r)) := by
              rw [show (b.coord i (b r) + b.coord i (b s)) * (b.coord j (b r) + b.coord j (b s)) =
                  b.coord i (b r) * b.coord j (b r) + b.coord i (b s) * b.coord j (b s) +
                  (b.coord i (b r) * b.coord j (b s) + b.coord i (b s) * b.coord j (b r)) by ring,
                z2Double_add, z2Double_add]
              ring
            rw [hcross]
            rw [hcoord i r, hcoord j s, hcoord i s, hcoord j r]
            have himp : ¬(i = s ∧ j = r) := by
              rintro ⟨rfl, rfl⟩
              exact lt_asymm hij hrs
            by_cases hmatch : i = r ∧ j = s
            · rcases hmatch with ⟨rfl, rfl⟩
              simp only [↓reduceIte, ne_of_lt hij, ne_of_gt hij, mul_one, mul_zero, add_zero]
              rcases zmod2_cases (B ⟨⟨i, j⟩, hij⟩) with hB | hB <;> rw [hB] <;> simp
            · have hne : (⟨⟨i, j⟩, hij⟩ : U) ≠ ⟨⟨r, s⟩, hrs⟩ := by
                intro heq
                exact hmatch ⟨congrArg (fun x : U => x.1.1) heq,
                  congrArg (fun x : U => x.1.2) heq⟩
              rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)]
              have h0 : (if i = r then (1 : ZMod 2) else 0) * (if j = s then 1 else 0) +
                  (if i = s then 1 else 0) * (if j = r then 1 else 0) = 0 := by
                split_ifs with h1 h2 h3 h4 <;> simp_all
              rw [h0, z2Double_zero, mul_zero]
          · simp
        linear_combination hlin + hquad
      rw [hbil, halfZ2_z2Double]
  have hleft : Function.LeftInverse (ofParams b) (toParams b) := fun φ => by
    have h : toParams b (ofParams b (toParams b φ)) = toParams b φ := hright (toParams b φ)
    refine eq_of_basis_eq b (ofParams b (toParams b φ)) φ (fun j => ?_) (fun r s hrs => ?_)
    · rw [← toParams_fst, ← toParams_fst, h]
    · rw [← toParams_snd b _ ⟨⟨r, s⟩, hrs⟩, ← toParams_snd b _ ⟨⟨r, s⟩, hrs⟩, h]
  let e : QuadPhase W ≃ (Fin k → ZMod 4) × (U → ZMod 2) :=
    ⟨toParams b, ofParams b, hleft, hright⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
    ZMod.card, ZMod.card, Fintype.card_fin, card_strictUpper]

end QuadPhase

end Papers.arxiv_2410_11957
