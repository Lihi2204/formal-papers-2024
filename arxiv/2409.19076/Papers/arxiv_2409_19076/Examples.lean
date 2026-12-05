module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier García-Martínez, Andrea Montoli,
   Diana Rodelo, Tim Van der Linden, "A comparison between weakly protomodular and protomodular
   objects in unital categories", arXiv:2409.19076, https://arxiv.org/abs/2409.19076. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19076.LPMCategory

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Left Pseudocancellative Magmas on `ℕ` and `ℤ` (`arXiv:2409.19076`, §2)

Formalization of the explicit algebraic examples of Section 2 of `arXiv:2409.19076`:
1. `NatLPM`: LPM on `ℕ` with `0 \ y = y` and `(x + 1) \ y = y + 1`, admitting no
   finite `ldiv`-chain reducing any nonzero element to `0`.
2. `IntWProtLPM`: six-branch piecewise-linear LPM on `ℤ`
   admitting `ldiv`-chains for all elements and containing `NatLPM` as an isomorphic subalgebra on
   non-negative integers.
3. `GenIntWProtLPM` (`Remark`, L466–508): three-parameter generalization on `ℤ` indexed by
   `1 ≤ i`, `2 ≤ k`, `1 ≤ j ≤ k - 1`, using the literal `(c')` formula `if 0 < y.val then y.val - i
   else y.val` and admitting `ldiv`-chains for all elements.
4. `NatProtLPM`: LPM on `ℕ` satisfying `x \ x = 0` everywhere while
   violating left cancellation `1 \ (1 * 2) = 0 ≠ 2`.

## Main declarations

- `Papers.arxiv_2409_19076.NatLPM`, `Papers.arxiv_2409_19076.NatLPM.not_exists_ldiv_chain`.
- `Papers.arxiv_2409_19076.IntWProtLPM`,
  `Papers.arxiv_2409_19076.IntWProtLPM.exists_ldiv_chain`,
  `Papers.arxiv_2409_19076.NatLPM.toIntWProtLPM`,
  `Papers.arxiv_2409_19076.NatLPM.subalgebra`,
  `Papers.arxiv_2409_19076.NatLPM.subalgebraIso`.
- `Papers.arxiv_2409_19076.GenIntWProtLPM`,
  `Papers.arxiv_2409_19076.GenIntWProtLPM.instLeftPseudocancellativeMagma`,
  `Papers.arxiv_2409_19076.GenIntWProtLPM.exists_ldiv_chain`.
- `Papers.arxiv_2409_19076.NatProtLPM`, `Papers.arxiv_2409_19076.NatProtLPM.ldiv_self`,
  `Papers.arxiv_2409_19076.NatProtLPM.not_leftLoop_witness`.

## Source correspondence

`Weakly_protomodular.tex` (`arXiv:2409.19076`):
- `\label{E:nwp}` (L332–359): `NatLPM`, `NatLPM.val_le_ldiv`, `NatLPM.val_le_foldr_ldiv`,
  `NatLPM.not_exists_ldiv_chain`.
- `\label{E: wproto, not proto}` (L416–464): `IntWProtLPM`, `IntWProtLPM.exists_ldiv_chain`,
  `NatLPM.toIntWProtLPM`, `NatLPM.subalgebra`, `NatLPM.subalgebraIso`,
  `NatLPM.subalgebra_not_exists_ldiv_chain`.
- `Remark` (L466–508): `GenIntWProtLPM`, `GenIntWProtLPM.instLeftPseudocancellativeMagma`,
  `GenIntWProtLPM.exists_ldiv_chain`.
- `\label{E:protnonloop}` (L511–532): `NatProtLPM`, `NatProtLPM.ldiv_self`,
  `NatProtLPM.not_leftLoop_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19076

open CategoryTheory
open scoped _root_.Papers.arxiv_2409_19076.LPMHom

/-! ### Non-Weakly-Protomodular LPM on `ℕ` -/

/-- The left pseudocancellative magma `(ℕ, *, \, 0)` with `0 \ y = y` and `(x + 1) \ y = y + 1`. -/
@[ext]
structure NatLPM where
  /-- Underlying natural number. -/
  val : ℕ
  deriving DecidableEq

namespace NatLPM

/-- Left division operation on `NatLPM`. -/
@[reducible] def ldivOp (x y : NatLPM) : NatLPM :=
  ⟨if x.val = 0 then y.val else y.val + 1⟩

/-- Multiplication operation on `NatLPM`. -/
@[reducible] def mulOp (x y : NatLPM) : NatLPM :=
  ⟨if y.val = 0 then x.val else if x.val = 0 then y.val else y.val - 1⟩

/-- Canonical `LeftPseudocancellativeMagma` instance on `NatLPM`. -/
instance instLeftPseudocancellativeMagma : LeftPseudocancellativeMagma NatLPM where
  one := ⟨0⟩
  mul := mulOp
  ldiv := ldivOp
  one_mul x := by
    apply NatLPM.ext
    change (mulOp ⟨0⟩ x).val = x.val
    dsimp only [mulOp]
    split_ifs <;> omega
  mul_one x := by
    apply NatLPM.ext
    change (mulOp x ⟨0⟩).val = x.val
    dsimp only [mulOp]
    split_ifs <;> omega
  mul_ldiv_cancel x y := by
    apply NatLPM.ext
    change (mulOp x (ldivOp x y)).val = y.val
    dsimp only [mulOp, ldivOp]
    by_cases hx : x.val = 0
    · simp only [hx, ↓reduceIte]
      split_ifs <;> omega
    · simp only [eq_false hx, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]

/-- The identity element of `NatLPM` has underlying value `0`. -/
@[simp, grind =] theorem one_val : (1 : NatLPM).val = 0 := rfl

/-- Left division in `NatLPM` in terms of underlying natural numbers. -/
@[simp, grind =] theorem ldiv_val (x y : NatLPM) :
    (LeftPseudocancellativeMagma.ldiv x y).val =
      if x.val = 0 then y.val else y.val + 1 := rfl

/-- Multiplication in `NatLPM` in terms of underlying natural numbers. -/
@[simp, grind =] theorem mul_val (x y : NatLPM) :
    (x * y).val = if y.val = 0 then x.val else if x.val = 0 then y.val else y.val - 1 := rfl

/-- Nontriviality witness for `NatLPM`. -/
instance instNontrivial : Nontrivial NatLPM :=
  ⟨⟨1, ⟨1⟩, by decide⟩⟩

/-- Left division by any element in `NatLPM` never decreases the underlying natural number. -/
theorem val_le_ldiv (x y : NatLPM) :
    y.val ≤ (LeftPseudocancellativeMagma.ldiv x y).val := by
  simp only [ldiv_val]
  split_ifs <;> omega

/-- Right-folding left division along any list in `NatLPM` is non-decreasing. -/
theorem val_le_foldr_ldiv (xs : List NatLPM) (x : NatLPM) :
    x.val ≤ (xs.foldr LeftPseudocancellativeMagma.ldiv x).val := by
  induction xs with
  | nil => exact le_rfl
  | cons a tl ih =>
    simp only [List.foldr_cons]
    exact ih.trans (val_le_ldiv a _)

/-- No non-identity element of `NatLPM` can be reduced to `1` by a finite chain of left
divisions. -/
theorem not_exists_ldiv_chain {x : NatLPM} (hx : x ≠ 1) :
    ¬ ∃ xs : List NatLPM, xs.foldr LeftPseudocancellativeMagma.ldiv x = 1 := by
  rintro ⟨xs, hxs⟩
  have hle := val_le_foldr_ldiv xs x
  rw [hxs, one_val] at hle
  have hx0 : x.val = 0 := Nat.le_zero.mp hle
  exact hx (NatLPM.ext hx0)

end NatLPM

/-! ### Weakly Protomodular LPM on `ℤ` Containing `NatLPM` -/

/-- The piecewise-linear left pseudocancellative magma `(ℤ, *, \, 0)` with unit `0`. -/
@[ext]
structure IntWProtLPM where
  /-- Underlying integer. -/
  val : ℤ
  deriving DecidableEq

namespace IntWProtLPM

/-- Left division operation on `IntWProtLPM`. -/
@[reducible] def ldivOp (x y : IntWProtLPM) : IntWProtLPM :=
  ⟨if x.val = 0 then y.val
   else if 0 < x.val then (if 0 ≤ y.val then y.val + 1 else y.val)
   else if 0 ≤ y.val then -2 * y.val - 1
   else if x.val ≠ y.val then 2 * y.val
   else 0⟩

/-- Multiplication operation on `IntWProtLPM`. -/
@[reducible] def mulOp (x y : IntWProtLPM) : IntWProtLPM :=
  ⟨if y.val = 0 then x.val
   else if x.val = 0 then y.val
   else if 0 < x.val then (if 0 < y.val then y.val - 1 else y.val)
   else if y.val % 2 ≠ 0 then (-y.val - 1) / 2
   else y.val / 2⟩

/-- Canonical `LeftPseudocancellativeMagma` instance on `IntWProtLPM`. -/
instance instLeftPseudocancellativeMagma : LeftPseudocancellativeMagma IntWProtLPM where
  one := ⟨0⟩
  mul := mulOp
  ldiv := ldivOp
  one_mul x := by
    apply IntWProtLPM.ext
    change (mulOp ⟨0⟩ x).val = x.val
    dsimp only [mulOp]
    split_ifs <;> omega
  mul_one x := by
    apply IntWProtLPM.ext
    change (mulOp x ⟨0⟩).val = x.val
    dsimp only [mulOp]
    split_ifs <;> omega
  mul_ldiv_cancel x y := by
    apply IntWProtLPM.ext
    change (mulOp x (ldivOp x y)).val = y.val
    dsimp only [mulOp, ldivOp]
    split_ifs <;> omega

/-- The identity element of `IntWProtLPM` has underlying value `0`. -/
@[simp, grind =] theorem one_val : (1 : IntWProtLPM).val = 0 := rfl

/-- Left division in `IntWProtLPM` in terms of underlying integers. -/
@[simp, grind =] theorem ldiv_val (x y : IntWProtLPM) :
    (LeftPseudocancellativeMagma.ldiv x y).val =
      if x.val = 0 then y.val
      else if 0 < x.val then (if 0 ≤ y.val then y.val + 1 else y.val)
      else if 0 ≤ y.val then -2 * y.val - 1
      else if x.val ≠ y.val then 2 * y.val
      else 0 := rfl

/-- Multiplication in `IntWProtLPM` in terms of underlying integers. -/
@[simp, grind =] theorem mul_val (x y : IntWProtLPM) :
    (x * y).val =
      if y.val = 0 then x.val
      else if x.val = 0 then y.val
      else if 0 < x.val then (if 0 < y.val then y.val - 1 else y.val)
      else if y.val % 2 ≠ 0 then (-y.val - 1) / 2
      else y.val / 2 := rfl

/-- Nontriviality witness for `IntWProtLPM`. -/
instance instNontrivial : Nontrivial IntWProtLPM :=
  ⟨⟨1, ⟨1⟩, by decide⟩⟩

/-- Every element of `IntWProtLPM` admits a finite chain of left divisions reducing it to `1`. -/
theorem exists_ldiv_chain (x : IntWProtLPM) :
    ∃ xs : List IntWProtLPM, xs.foldr LeftPseudocancellativeMagma.ldiv x = 1 := by
  by_cases hx : x.val ≤ 0
  · refine ⟨[x], ?_⟩
    apply IntWProtLPM.ext
    simp only [List.foldr_cons, List.foldr_nil, ldiv_val, one_val]
    split_ifs <;> omega
  · have hneg1 : (-1 : ℤ) ≠ 0 := by omega
    have hnotpos1 : ¬ (0 : ℤ) < -1 := by omega
    have hxge0 : 0 ≤ x.val := by omega
    have h1 : LeftPseudocancellativeMagma.ldiv (⟨-1⟩ : IntWProtLPM) x = ⟨-2 * x.val - 1⟩ := by
      apply IntWProtLPM.ext
      simp only [ldiv_val, hneg1, ↓reduceIte, hnotpos1, hxge0]
    refine ⟨[⟨-2 * x.val - 1⟩, ⟨-1⟩], ?_⟩
    simp only [List.foldr_cons, List.foldr_nil, h1]
    apply IntWProtLPM.ext
    simp only [ldiv_val, one_val]
    split_ifs <;> omega

end IntWProtLPM

namespace NatLPM

/-- Canonical LPM embedding of `NatLPM` into `IntWProtLPM` via `ℕ → ℤ`. -/
def toIntWProtLPM : NatLPM →ₗₚₘ IntWProtLPM where
  toFun n := ⟨(n.val : ℤ)⟩
  map_one' := rfl
  map_mul' x y := by
    apply IntWProtLPM.ext
    simp only [IntWProtLPM.mul_val, mul_val]
    split_ifs <;> omega
  map_ldiv' x y := by
    apply IntWProtLPM.ext
    simp only [IntWProtLPM.ldiv_val, ldiv_val]
    split_ifs <;> omega

/-- Applying `NatLPM.toIntWProtLPM` to `n` yields `⟨(n.val : ℤ)⟩`. -/
@[simp, grind =] theorem toIntWProtLPM_apply (n : NatLPM) :
    toIntWProtLPM n = ⟨(n.val : ℤ)⟩ := rfl

/-- The LPM homomorphism `NatLPM.toIntWProtLPM` is injective. -/
theorem toIntWProtLPM_injective : Function.Injective toIntWProtLPM := by
  intro x y h
  apply NatLPM.ext
  exact Int.ofNat.inj (congrArg IntWProtLPM.val h)

/-- `NatLPM` realized as an `LPMSubalgebra` of `IntWProtLPM`. -/
def subalgebra : LPMSubalgebra IntWProtLPM :=
  toIntWProtLPM.range

/-- Membership in `NatLPM.subalgebra` is non-negativity of the underlying integer. -/
@[simp] theorem mem_subalgebra_iff {z : IntWProtLPM} :
    z ∈ subalgebra ↔ 0 ≤ z.val := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, rfl⟩
    exact Int.natCast_nonneg n.val
  · intro hz
    refine ⟨⟨z.val.toNat⟩, ?_⟩
    apply IntWProtLPM.ext
    exact Int.toNat_of_nonneg hz

/-- Explicit isomorphism in `LPMCat` between `NatLPM` and `NatLPM.subalgebra`. -/
def subalgebraIso : LPMCat.of NatLPM ≅ LPMCat.of subalgebra where
  hom := LPMCat.ofHom
    { toFun := fun n ↦ ⟨toIntWProtLPM n, ⟨n, rfl⟩⟩
      map_one' := Subtype.ext (map_one toIntWProtLPM)
      map_mul' := fun x y ↦ Subtype.ext (map_mul toIntWProtLPM x y)
      map_ldiv' := fun x y ↦ Subtype.ext (LPMHom.map_ldiv toIntWProtLPM x y) }
  inv := LPMCat.ofHom
    { toFun := fun z ↦ ⟨z.1.val.toNat⟩
      map_one' := rfl
      map_mul' := fun x y ↦ by
        have hx : 0 ≤ x.1.val := mem_subalgebra_iff.mp x.2
        have hy : 0 ≤ y.1.val := mem_subalgebra_iff.mp y.2
        apply NatLPM.ext
        simp only [mul_val, LPMSubalgebra.coe_mul, IntWProtLPM.mul_val]
        split_ifs <;> omega
      map_ldiv' := fun x y ↦ by
        have hx : 0 ≤ x.1.val := mem_subalgebra_iff.mp x.2
        have hy : 0 ≤ y.1.val := mem_subalgebra_iff.mp y.2
        apply NatLPM.ext
        simp only [ldiv_val, LPMSubalgebra.coe_ldiv, IntWProtLPM.ldiv_val]
        split_ifs <;> omega }
  hom_inv_id := LPMCat.hom_ext fun n ↦ NatLPM.ext (Int.toNat_natCast n.val)
  inv_hom_id := LPMCat.hom_ext fun z ↦
    Subtype.ext (IntWProtLPM.ext (Int.toNat_of_nonneg (mem_subalgebra_iff.mp z.2)))

/-- No non-identity element of `NatLPM.subalgebra` admits a finite chain of left divisions in
`NatLPM.subalgebra` reducing it to `1`. -/
theorem subalgebra_not_exists_ldiv_chain {z : subalgebra} (hz : z ≠ 1) :
    ¬ ∃ xs : List subalgebra, xs.foldr LeftPseudocancellativeMagma.ldiv z = 1 := by
  have hfold : ∀ ys : List subalgebra,
      (ys.map subalgebraIso.inv.hom).foldr LeftPseudocancellativeMagma.ldiv
        (subalgebraIso.inv.hom z) =
        subalgebraIso.inv.hom (ys.foldr LeftPseudocancellativeMagma.ldiv z) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.map_cons, List.foldr_cons, ih, LPMHom.map_ldiv]
  rintro ⟨xs, hxs⟩
  have hval : subalgebraIso.inv.hom z ≠ 1 := by
    intro h1
    apply hz
    apply Subtype.ext
    apply IntWProtLPM.ext
    have h1' : z.1.val.toNat = 0 := congrArg NatLPM.val h1
    have hz0 : 0 ≤ z.1.val := mem_subalgebra_iff.mp z.2
    have hval0 : z.1.val = 0 := by omega
    exact hval0
  refine not_exists_ldiv_chain hval ⟨xs.map subalgebraIso.inv.hom, ?_⟩
  rw [hfold xs, hxs, map_one]

end NatLPM

/-! ### Three-Parameter Family of Weakly Protomodular LPMs on `ℤ` (`Remark`, L466–508) -/

/-- Three-parameter generalization `(ℤ, *, \, 0)` indexed by integers `i ≥ 1`, `k ≥ 2`, and
`1 ≤ j ≤ k - 1`. -/
@[ext]
structure GenIntWProtLPM (i k j : ℤ) where
  /-- Underlying integer. -/
  val : ℤ
  deriving DecidableEq

namespace GenIntWProtLPM

/-- Left division operation on `GenIntWProtLPM i k j`. -/
@[reducible] def ldivOp (i k j : ℤ) (x y : GenIntWProtLPM i k j) : GenIntWProtLPM i k j :=
  ⟨if x.val = 0 then y.val
   else if 0 < x.val then (if 0 ≤ y.val then y.val + i else y.val)
   else if 0 ≤ y.val then -k * y.val - j
   else if x.val ≠ y.val then k * y.val
   else 0⟩

/-- Multiplication operation on `GenIntWProtLPM i k j` using the exact `(c')` formula
`if 0 < y.val then y.val - i else y.val`. -/
@[reducible] def mulOp (i k j : ℤ) (x y : GenIntWProtLPM i k j) : GenIntWProtLPM i k j :=
  ⟨if y.val = 0 then x.val
   else if x.val = 0 then y.val
   else if 0 < x.val then (if 0 < y.val then y.val - i else y.val)
   else if y.val % k = 0 then y.val / k
   else (-y.val - (k - y.val % k)) / k⟩

/-- Canonical `LeftPseudocancellativeMagma` structure on `GenIntWProtLPM i k j` whenever
`1 ≤ i`, `2 ≤ k`, `1 ≤ j`, and `j ≤ k - 1`. -/
@[instance_reducible]
def instLeftPseudocancellativeMagma {i k j : ℤ} (hi : 1 ≤ i) (hk : 2 ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    LeftPseudocancellativeMagma (GenIntWProtLPM i k j) where
  one := ⟨0⟩
  mul := mulOp i k j
  ldiv := ldivOp i k j
  one_mul x := by
    apply GenIntWProtLPM.ext
    change (mulOp i k j ⟨0⟩ x).val = x.val
    dsimp only [mulOp]
    split_ifs <;> omega
  mul_one x := by
    apply GenIntWProtLPM.ext
    change (mulOp i k j x ⟨0⟩).val = x.val
    dsimp only [mulOp]
    split_ifs <;> omega
  mul_ldiv_cancel x y := by
    apply GenIntWProtLPM.ext
    change (mulOp i k j x (ldivOp i k j x y)).val = y.val
    dsimp only [mulOp, ldivOp]
    by_cases hx0 : x.val = 0
    · simp only [hx0, ↓reduceIte]
      split_ifs <;> omega
    · by_cases hxpos : 0 < x.val
      · simp only [hx0, ↓reduceIte, hxpos]
        split_ifs <;> omega
      · have hxneg : x.val < 0 := by omega
        by_cases hy0 : 0 ≤ y.val
        · have hne : -k * y.val - j ≠ 0 := by nlinarith
          have hdecomp : -k * y.val - j = (k - j) + k * (-y.val - 1) := by ring
          have hmod : (-k * y.val - j) % k = k - j := by
            rw [hdecomp, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          have hmod0 : (-k * y.val - j) % k ≠ 0 := by omega
          have hnum : -(-k * y.val - j) - (k - (-k * y.val - j) % k) = y.val * k := by
            rw [hmod]; ring
          simp only [hx0, ↓reduceIte, hxpos, hy0, hne, hmod0, hnum]
          exact Int.mul_ediv_cancel y.val (by omega)
        · by_cases hxy : x.val ≠ y.val
          · have hval : (if x.val ≠ y.val then k * y.val else 0) = y.val * k := by
              split_ifs
              exact mul_comm k y.val
            have hne : y.val * k ≠ 0 := by nlinarith
            have hmod : (y.val * k) % k = 0 := Int.mul_emod_left y.val k
            simp only [hx0, ↓reduceIte, hxpos, hy0, hval, hne, hmod]
            exact Int.mul_ediv_cancel y.val (by omega)
          · obtain rfl : x = y := GenIntWProtLPM.ext (not_ne_iff.mp hxy)
            simp only [hx0, ↓reduceIte, hxpos, hy0, ne_self_iff_false]

/-- Nontriviality witness for `GenIntWProtLPM i k j`. -/
instance instNontrivial (i k j : ℤ) : Nontrivial (GenIntWProtLPM i k j) :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases congrArg GenIntWProtLPM.val h⟩⟩

/-- Every element of `GenIntWProtLPM i k j` admits a finite chain of left divisions reducing it
to `1`. -/
theorem exists_ldiv_chain {i k j : ℤ} (hi : 1 ≤ i) (hk : 2 ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) (x : GenIntWProtLPM i k j) :
    have _inst := instLeftPseudocancellativeMagma hi hk hj1 hjk
    ∃ xs : List (GenIntWProtLPM i k j),
      xs.foldr LeftPseudocancellativeMagma.ldiv x = 1 := by
  intro _inst
  by_cases hx : x.val ≤ 0
  · refine ⟨[x], ?_⟩
    apply GenIntWProtLPM.ext
    change (ldivOp i k j x x).val = 0
    dsimp only [ldivOp]
    split_ifs <;> omega
  · refine ⟨[⟨-k * x.val - j⟩, ⟨-1⟩], ?_⟩
    apply GenIntWProtLPM.ext
    change (ldivOp i k j ⟨-k * x.val - j⟩ (ldivOp i k j ⟨-1⟩ x)).val = 0
    dsimp only [ldivOp]
    have hneg1 : (-1 : ℤ) ≠ 0 := by omega
    have hnotpos1 : ¬ (0 : ℤ) < -1 := by omega
    have hxge0 : 0 ≤ x.val := by omega
    simp only [hneg1, ↓reduceIte, hnotpos1, hxge0]
    have hprod_neg : -k * x.val - j < 0 := by nlinarith
    have hprod_ne : -k * x.val - j ≠ 0 := by omega
    have hprod_notpos : ¬ (0 < -k * x.val - j) := by omega
    have hprod_notge : ¬ (0 ≤ -k * x.val - j) := by omega
    simp only [hprod_ne, ↓reduceIte, hprod_notpos, hprod_notge, ne_self_iff_false]

end GenIntWProtLPM

/-! ### Diagonal-Zero LPM on `ℕ` That Is Not a Left Loop -/

/-- The left pseudocancellative magma `(ℕ, *, \, 0)` with `(x + 1) \ (x + 1) = 0` and
`(x + 1) \ y = y + 1` for `x + 1 ≠ y`. -/
@[ext]
structure NatProtLPM where
  /-- Underlying natural number. -/
  val : ℕ
  deriving DecidableEq

namespace NatProtLPM

/-- Left division operation on `NatProtLPM`. -/
@[reducible] def ldivOp (x y : NatProtLPM) : NatProtLPM :=
  ⟨if x.val = 0 then y.val else if x.val = y.val then 0 else y.val + 1⟩

/-- Multiplication operation on `NatProtLPM`. -/
@[reducible] def mulOp (x y : NatProtLPM) : NatProtLPM :=
  ⟨if y.val = 0 then x.val else if x.val = 0 then y.val else y.val - 1⟩

/-- Canonical `LeftPseudocancellativeMagma` instance on `NatProtLPM`. -/
instance instLeftPseudocancellativeMagma : LeftPseudocancellativeMagma NatProtLPM where
  one := ⟨0⟩
  mul := mulOp
  ldiv := ldivOp
  one_mul x := by
    apply NatProtLPM.ext
    change (mulOp ⟨0⟩ x).val = x.val
    dsimp only [mulOp]
    split_ifs <;> omega
  mul_one x := by
    apply NatProtLPM.ext
    change (mulOp x ⟨0⟩).val = x.val
    dsimp only [mulOp]
    split_ifs <;> omega
  mul_ldiv_cancel x y := by
    apply NatProtLPM.ext
    change (mulOp x (ldivOp x y)).val = y.val
    by_cases hx : x.val = 0
    · simp only [hx, ↓reduceIte]
      split_ifs <;> omega
    · by_cases hxy : x.val = y.val
      · obtain rfl : x = y := NatProtLPM.ext hxy
        simp only [eq_false hx, ↓reduceIte]
      · simp only [eq_false hx, eq_false hxy, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.add_sub_cancel]

/-- The identity element of `NatProtLPM` has underlying value `0`. -/
@[simp, grind =] theorem one_val : (1 : NatProtLPM).val = 0 := rfl

/-- Left division in `NatProtLPM` in terms of underlying natural numbers. -/
@[simp, grind =] theorem ldiv_val (x y : NatProtLPM) :
    (LeftPseudocancellativeMagma.ldiv x y).val =
      if x.val = 0 then y.val else if x.val = y.val then 0 else y.val + 1 := rfl

/-- Multiplication in `NatProtLPM` in terms of underlying natural numbers. -/
@[simp, grind =] theorem mul_val (x y : NatProtLPM) :
    (x * y).val = if y.val = 0 then x.val else if x.val = 0 then y.val else y.val - 1 := rfl

/-- Nontriviality witness for `NatProtLPM`. -/
instance instNontrivial : Nontrivial NatProtLPM :=
  ⟨⟨1, ⟨1⟩, by decide⟩⟩

/-- Every element of `NatProtLPM` satisfies `x \ x = 1`. -/
@[simp, grind =] theorem ldiv_self (x : NatProtLPM) :
    LeftPseudocancellativeMagma.ldiv x x = 1 := by
  apply NatProtLPM.ext
  simp only [ldiv_val, one_val]
  split_ifs with hx
  · exact hx
  · rfl

/-- `NatProtLPM` fails left cancellation `ldiv x (x * y) = y`, witnessed by `x = 1, y = 2`. -/
theorem not_leftLoop_witness :
    LeftPseudocancellativeMagma.ldiv (⟨1⟩ : NatProtLPM) (⟨1⟩ * ⟨2⟩) ≠ ⟨2⟩ := by
  decide

end NatProtLPM

end Papers.arxiv_2409_19076
