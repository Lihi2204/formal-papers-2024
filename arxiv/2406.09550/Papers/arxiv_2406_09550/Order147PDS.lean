module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew C. Brady, "New Strongly Regular
   Graphs Found via Local Search for Partial Difference Sets", arXiv:2406.09550 (v2),
   https://arxiv.org/abs/2406.09550 (DOI: https://doi.org/10.37236/13296). Dedicated to the
   public domain (2024) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.StronglyRegular
public import Papers.arxiv_2406_09550.Group147
public import Papers.arxiv_2406_09550.PcgsOrder

import Papers.arxiv_2406_09550.GridCert

/-!
# Order-147 Partial Difference Sets and Strongly Regular Cayley Graphs

This module constructs and certifies the explicit `(147, 66, 25, 33)` regular partial difference
sets and strongly regular Cayley graphs in `SmallGroup147Three` (`SmallGrp(147, 3)`) and
`SmallGroup147Four` (`SmallGrp(147, 4)`) from Andrew C. Brady, *New Strongly Regular Graphs Found
via Local Search for Partial Difference Sets* (`arXiv:2406.09550v2`), under standard Lean axioms:

1. **GAP polycyclic `shortlex` enumeration and coordinate group laws**:
   Defines `Coord147 := Fin 3 × Fin 7 × Fin 7`, the `147`-element GAP `shortlex` normal-form
   table `allCoord147` (`length_allCoord147`, `isPcgsShortLexSorted_allCoord147`), and the
   normal-form bijections `coordEquiv147Three` and `coordEquiv147Four` together with
   their symbolic coordinate group operations (`mulCoord147Three`, `invCoord147Three`,
   `mulCoord147Four`, `invCoord147Four`) and homomorphism identities.
2. **Explicit `(147, 66, 25, 33)` partial difference sets and strongly regular graphs**:
   Defines the verbatim 1-indexed GAP subsets `pds147ThreeIndices` and `pds147FourIndices`,
   validates their indices (`checkValidOneIndexed_pds147ThreeIndices`,
   `checkValidOneIndexed_pds147FourIndices`), lifts them to `pds147Three : Finset
   SmallGroup147Three` and `pds147Four : Finset SmallGroup147Four`, certifies both via
   `isRegularMulPDS_of_checkCoordRegularPDS` (`isRegularMulPDS_pds147Three`,
   `isRegularMulPDS_pds147Four`), and derives the `(147, 66, 25, 33)` strongly regular Cayley
   graphs (`isSRGWith_mulCayley_pds147Three`, `isSRGWith_mulCayley_pds147Four`,
   `exists_isSRGWith_147_66_25_33`).

## Main declarations

- `Coord147`, `oneCoord147`, `oneCoord147_def`, `allCoord147`, `length_allCoord147`,
  `isPcgsShortLexSorted_allCoord147`.
- `coordEquiv147Three`, `coordEquiv147Three_def`, `coordEquiv147Three_apply`,
  `coordEquiv147Three_symm_apply`, `mulCoord147Three`, `mulCoord147Three_def`, `invCoord147Three`,
  `invCoord147Three_def`, `coordEquiv147Three_one`, `coordEquiv147Three_mul`,
  `coordEquiv147Three_inv`.
- `coordEquiv147Four`, `coordEquiv147Four_def`, `coordEquiv147Four_apply`,
  `coordEquiv147Four_symm_apply`, `mulCoord147Four`, `mulCoord147Four_def`, `invCoord147Four`,
  `invCoord147Four_def`, `coordEquiv147Four_one`, `coordEquiv147Four_mul`,
  `coordEquiv147Four_inv`.
- `pds147ThreeIndices`, `pds147FourIndices`, `checkValidOneIndexed_pds147ThreeIndices`,
  `checkValidOneIndexed_pds147FourIndices`, `pds147ThreeCoords`, `pds147ThreeCoords_def`,
  `pds147FourCoords`, `pds147FourCoords_def`, `pds147Three`, `pds147Three_def`, `pds147Four`,
  `pds147Four_def`, `isRegularMulPDS_pds147Three`, `isRegularMulPDS_pds147Four`,
  `card_pds147Three`, `card_pds147Four`, `isSRGWith_mulCayley_pds147Three`,
  `isSRGWith_mulCayley_pds147Four`, `exists_isSRGWith_147_66_25_33`.

## Source correspondence

- `SRG_paper_tex.tex` (`arXiv:2406.09550v2`):
  - Main existence theorem (order-`147` component, lines 91–96) and Table `\label{newSRG}` (lines
    164–165, `SmallGrp(147, 3)` and `SmallGrp(147, 4)`): `allCoord147`,
    `isPcgsShortLexSorted_allCoord147`, `pds147ThreeIndices`, `pds147FourIndices`, `pds147Three`,
    `pds147Four`, `isRegularMulPDS_pds147Three`, `isRegularMulPDS_pds147Four`,
    `isSRGWith_mulCayley_pds147Three`, `isSRGWith_mulCayley_pds147Four`,
    `exists_isSRGWith_147_66_25_33`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09550

private lemma pow_four_zmod_seven_natCast_val (n : ℕ) :
    (4 : ZMod 7) ^ (n : ZMod 3).val = (4 : ZMod 7) ^ n := by
  have h3 : (4 : ZMod 7) ^ 3 = 1 := by decide
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, h3, one_pow, one_mul]

/-- Polycyclic normal-form exponent coordinate space `Fin 3 × Fin 7 × Fin 7` for
`SmallGroup147Three` and `SmallGroup147Four`. -/
abbrev Coord147 : Type := Fin 3 × Fin 7 × Fin 7

/-- Identity polycyclic exponent triple `(0, 0, 0)` in `Coord147`. -/
def oneCoord147 : Coord147 := (0, 0, 0)

lemma oneCoord147_def : oneCoord147 = (0, 0, 0) := rfl

/-- All `147` polycyclic normal-form triples `(a, b, c) : Coord147` ordered by GAP's `shortlex`
order on expanded generator words `0^a 1^b 2^c`. -/
def allCoord147 : List Coord147 :=
  [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (1, 1, 0), (1, 0, 1), (0, 2, 0),
   (0, 1, 1), (0, 0, 2), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1), (1, 0, 2), (0, 3, 0),
   (0, 2, 1), (0, 1, 2), (0, 0, 3), (2, 2, 0), (2, 1, 1), (2, 0, 2), (1, 3, 0), (1, 2, 1),
   (1, 1, 2), (1, 0, 3), (0, 4, 0), (0, 3, 1), (0, 2, 2), (0, 1, 3), (0, 0, 4), (2, 3, 0),
   (2, 2, 1), (2, 1, 2), (2, 0, 3), (1, 4, 0), (1, 3, 1), (1, 2, 2), (1, 1, 3), (1, 0, 4),
   (0, 5, 0), (0, 4, 1), (0, 3, 2), (0, 2, 3), (0, 1, 4), (0, 0, 5), (2, 4, 0), (2, 3, 1),
   (2, 2, 2), (2, 1, 3), (2, 0, 4), (1, 5, 0), (1, 4, 1), (1, 3, 2), (1, 2, 3), (1, 1, 4),
   (1, 0, 5), (0, 6, 0), (0, 5, 1), (0, 4, 2), (0, 3, 3), (0, 2, 4), (0, 1, 5), (0, 0, 6),
   (2, 5, 0), (2, 4, 1), (2, 3, 2), (2, 2, 3), (2, 1, 4), (2, 0, 5), (1, 6, 0), (1, 5, 1),
   (1, 4, 2), (1, 3, 3), (1, 2, 4), (1, 1, 5), (1, 0, 6), (0, 6, 1), (0, 5, 2), (0, 4, 3),
   (0, 3, 4), (0, 2, 5), (0, 1, 6), (2, 6, 0), (2, 5, 1), (2, 4, 2), (2, 3, 3), (2, 2, 4),
   (2, 1, 5), (2, 0, 6), (1, 6, 1), (1, 5, 2), (1, 4, 3), (1, 3, 4), (1, 2, 5), (1, 1, 6),
   (0, 6, 2), (0, 5, 3), (0, 4, 4), (0, 3, 5), (0, 2, 6), (2, 6, 1), (2, 5, 2), (2, 4, 3),
   (2, 3, 4), (2, 2, 5), (2, 1, 6), (1, 6, 2), (1, 5, 3), (1, 4, 4), (1, 3, 5), (1, 2, 6),
   (0, 6, 3), (0, 5, 4), (0, 4, 5), (0, 3, 6), (2, 6, 2), (2, 5, 3), (2, 4, 4), (2, 3, 5),
   (2, 2, 6), (1, 6, 3), (1, 5, 4), (1, 4, 5), (1, 3, 6), (0, 6, 4), (0, 5, 5), (0, 4, 6),
   (2, 6, 3), (2, 5, 4), (2, 4, 5), (2, 3, 6), (1, 6, 4), (1, 5, 5), (1, 4, 6), (0, 6, 5),
   (0, 5, 6), (2, 6, 4), (2, 5, 5), (2, 4, 6), (1, 6, 5), (1, 5, 6), (0, 6, 6), (2, 6, 5),
   (2, 5, 6), (1, 6, 6), (2, 6, 6)]

/-- `allCoord147` has length `147`. -/
theorem length_allCoord147 : allCoord147.length = 147 :=
  checkLengthEq_eq_true_iff.mp (by decide)

/-- `allCoord147` is strictly sorted under GAP's polycyclic `shortlex` ordering. -/
theorem isPcgsShortLexSorted_allCoord147 :
    isPcgsShortLexSorted (allCoord147.map fun x ↦ [x.1.1, x.2.1.1, x.2.2.1]) = true := by
  decide

private lemma coordSemidirect_left_inv
    (φ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7 × ZMod 7))) (x : Coord147) :
    (let g : Multiplicative (ZMod 7 × ZMod 7) ⋊[φ] Multiplicative (ZMod 3) :=
        ⟨φ (Multiplicative.ofAdd (x.1.1 : ZMod 3))
          (Multiplicative.ofAdd ((x.2.1.1 : ZMod 7), (x.2.2.1 : ZMod 7))),
         Multiplicative.ofAdd (x.1.1 : ZMod 3)⟩
      let a := Multiplicative.toAdd g.right
      let p := Multiplicative.toAdd (φ g.right⁻¹ g.left)
      ((⟨a.val, a.val_lt⟩, ⟨p.1.val, p.1.val_lt⟩, ⟨p.2.val, p.2.val_lt⟩) : Coord147)) = x := by
  dsimp only
  have hinv : φ (Multiplicative.ofAdd (x.1.1 : ZMod 3))⁻¹
      (φ (Multiplicative.ofAdd (x.1.1 : ZMod 3))
        (Multiplicative.ofAdd ((x.2.1.1 : ZMod 7), (x.2.2.1 : ZMod 7)))) =
      Multiplicative.ofAdd ((x.2.1.1 : ZMod 7), (x.2.2.1 : ZMod 7)) := by
    rw [map_inv]
    exact (φ (Multiplicative.ofAdd (x.1.1 : ZMod 3))).symm_apply_apply _
  rw [hinv, toAdd_ofAdd, toAdd_ofAdd]
  refine Prod.ext (Fin.ext (ZMod.val_natCast_of_lt x.1.2))
    (Prod.ext (Fin.ext (ZMod.val_natCast_of_lt x.2.1.2))
      (Fin.ext (ZMod.val_natCast_of_lt x.2.2.2)))

private lemma coordSemidirect_right_inv
    (φ : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7 × ZMod 7)))
    (g : Multiplicative (ZMod 7 × ZMod 7) ⋊[φ] Multiplicative (ZMod 3)) :
    (let a := Multiplicative.toAdd g.right
      let p := Multiplicative.toAdd (φ g.right⁻¹ g.left)
      let x : Coord147 := (⟨a.val, a.val_lt⟩, ⟨p.1.val, p.1.val_lt⟩, ⟨p.2.val, p.2.val_lt⟩)
      (⟨φ (Multiplicative.ofAdd (x.1.1 : ZMod 3))
          (Multiplicative.ofAdd ((x.2.1.1 : ZMod 7), (x.2.2.1 : ZMod 7))),
        Multiplicative.ofAdd (x.1.1 : ZMod 3)⟩ :
          Multiplicative (ZMod 7 × ZMod 7) ⋊[φ] Multiplicative (ZMod 3))) = g := by
  dsimp only
  have hright : Multiplicative.ofAdd (((Multiplicative.toAdd g.right).val : ℕ) : ZMod 3) =
      g.right := by
    rw [ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hp : Multiplicative.ofAdd
      ((((Multiplicative.toAdd (φ g.right⁻¹ g.left)).1.val : ℕ) : ZMod 7),
       (((Multiplicative.toAdd (φ g.right⁻¹ g.left)).2.val : ℕ) : ZMod 7)) =
      φ g.right⁻¹ g.left := by
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Prod.mk.eta, ofAdd_toAdd]
  refine SemidirectProduct.ext ?_ hright
  dsimp only
  rw [hright, hp, map_inv]
  exact (φ g.right).apply_symm_apply g.left

/-- Polycyclic normal-form bijection `Coord147 ≃ SmallGroup147Three` sending `(a, b, c)` to
`inr a * inl (b, c)`. -/
def coordEquiv147Three : Coord147 ≃ SmallGroup147Three where
  toFun x :=
    ⟨phi147Three (Multiplicative.ofAdd (x.1.1 : ZMod 3))
      (Multiplicative.ofAdd ((x.2.1.1 : ZMod 7), (x.2.2.1 : ZMod 7))),
     Multiplicative.ofAdd (x.1.1 : ZMod 3)⟩
  invFun g :=
    let a := Multiplicative.toAdd g.right
    let p := Multiplicative.toAdd (phi147Three g.right⁻¹ g.left)
    (⟨a.val, a.val_lt⟩, ⟨p.1.val, p.1.val_lt⟩, ⟨p.2.val, p.2.val_lt⟩)
  left_inv x := by exact coordSemidirect_left_inv phi147Three x
  right_inv g := by exact coordSemidirect_right_inv phi147Three g

lemma coordEquiv147Three_def (x : Coord147) :
    coordEquiv147Three x =
      ⟨phi147Three (Multiplicative.ofAdd (x.1.1 : ZMod 3))
        (Multiplicative.ofAdd ((x.2.1.1 : ZMod 7), (x.2.2.1 : ZMod 7))),
       Multiplicative.ofAdd (x.1.1 : ZMod 3)⟩ := rfl

@[simp, grind =]
lemma coordEquiv147Three_apply (x : Coord147) :
    coordEquiv147Three x =
      ⟨Multiplicative.ofAdd ((x.2.1.1 : ZMod 7),
        (4 : ZMod 7) ^ (x.1.1 : ZMod 3).val * (x.2.2.1 : ZMod 7)),
       Multiplicative.ofAdd (x.1.1 : ZMod 3)⟩ := rfl

@[simp, grind =]
lemma coordEquiv147Three_symm_apply (g : SmallGroup147Three) :
    coordEquiv147Three.symm g =
      let a := Multiplicative.toAdd g.right
      let p := Multiplicative.toAdd (phi147Three g.right⁻¹ g.left)
      (⟨a.val, a.val_lt⟩, ⟨p.1.val, p.1.val_lt⟩, ⟨p.2.val, p.2.val_lt⟩) := rfl

/-- Polycyclic coordinate multiplication law on `Coord147` for `SmallGroup147Three`. -/
def mulCoord147Three (x y : Coord147) : Coord147 :=
  (⟨(x.1.1 + y.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(x.2.1.1 + y.2.1.1) % 7, Nat.mod_lt _ (by decide)⟩,
   ⟨(2 ^ y.1.1 * x.2.2.1 + y.2.2.1) % 7, Nat.mod_lt _ (by decide)⟩)

lemma mulCoord147Three_def (x y : Coord147) :
    mulCoord147Three x y =
      (⟨(x.1.1 + y.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
       ⟨(x.2.1.1 + y.2.1.1) % 7, Nat.mod_lt _ (by decide)⟩,
       ⟨(2 ^ y.1.1 * x.2.2.1 + y.2.2.1) % 7, Nat.mod_lt _ (by decide)⟩) := rfl

/-- Polycyclic coordinate inversion law on `Coord147` for `SmallGroup147Three`. -/
def invCoord147Three (x : Coord147) : Coord147 :=
  (⟨(3 - x.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(7 - x.2.1.1) % 7, Nat.mod_lt _ (by decide)⟩,
   ⟨(7 - (4 ^ x.1.1 * x.2.2.1) % 7) % 7, Nat.mod_lt _ (by decide)⟩)

lemma invCoord147Three_def (x : Coord147) :
    invCoord147Three x =
      (⟨(3 - x.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
       ⟨(7 - x.2.1.1) % 7, Nat.mod_lt _ (by decide)⟩,
       ⟨(7 - (4 ^ x.1.1 * x.2.2.1) % 7) % 7, Nat.mod_lt _ (by decide)⟩) := rfl

private lemma four_mul_two_pow_zmod_seven (k : ℕ) :
    (4 : ZMod 7) ^ k * (2 : ZMod 7) ^ k = 1 := by
  rw [← mul_pow]
  have h42 : (4 : ZMod 7) * 2 = 1 := by decide
  rw [h42, one_pow]

private lemma natCast_sub_zmod (p : ℕ) {r : ℕ} (hr : r < p) :
    ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, Nat.sub_add_cancel (Nat.le_of_lt hr),
    ZMod.natCast_self]

private lemma scale_coord_mul_zmod_seven (a₁ a₂ u₁ u₂ : ℕ) :
    (4 : ZMod 7) ^ (a₁ + a₂) * ((2 : ZMod 7) ^ a₂ * u₁ + u₂) =
      (4 : ZMod 7) ^ a₁ * u₁ + (4 : ZMod 7) ^ a₁ * ((4 : ZMod 7) ^ a₂ * u₂) := by
  rw [pow_add]
  calc
    (4 : ZMod 7) ^ a₁ * (4 : ZMod 7) ^ a₂ * ((2 : ZMod 7) ^ a₂ * u₁ + u₂) =
        (4 : ZMod 7) ^ a₁ * ((4 : ZMod 7) ^ a₂ * (2 : ZMod 7) ^ a₂) * u₁ +
          (4 : ZMod 7) ^ a₁ * ((4 : ZMod 7) ^ a₂ * u₂) := by ring
    _ = (4 : ZMod 7) ^ a₁ * u₁ + (4 : ZMod 7) ^ a₁ * ((4 : ZMod 7) ^ a₂ * u₂) := by
      rw [four_mul_two_pow_zmod_seven, mul_one]

private lemma scale_coord_inv_zmod_seven (a u : ℕ) :
    (((2 ^ a * ((7 - (4 ^ a * u) % 7) % 7) + u) % 7 : ℕ) : ZMod 7) = 0 := by
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_mod, natCast_sub_zmod 7 (Nat.mod_lt _ (by decide)), ZMod.natCast_mod]
  push_cast
  calc
    (2 : ZMod 7) ^ a * -((4 : ZMod 7) ^ a * u) + u =
        -(((4 : ZMod 7) ^ a * (2 : ZMod 7) ^ a) * u) + u := by ring
    _ = 0 := by rw [four_mul_two_pow_zmod_seven, one_mul, neg_add_cancel]

/-- `coordEquiv147Three` sends `oneCoord147` to `1`. -/
theorem coordEquiv147Three_one : coordEquiv147Three oneCoord147 = 1 := by
  refine SemidirectProduct.ext ?_ ?_ <;> simp [oneCoord147]

/-- `coordEquiv147Three` intertwines `mulCoord147Three` with multiplication in
`SmallGroup147Three`. -/
theorem coordEquiv147Three_mul (x y : Coord147) :
    coordEquiv147Three (mulCoord147Three x y) = coordEquiv147Three x * coordEquiv147Three y := by
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    simp only [coordEquiv147Three_apply, mulCoord147Three_def, SemidirectProduct.mul_left,
      phi147Three_ofAdd_apply, ← ofAdd_add, toAdd_ofAdd, ZMod.natCast_mod,
      pow_four_zmod_seven_natCast_val, Prod.mk_add_mk]
    refine Prod.ext (by push_cast; rfl) ?_
    push_cast
    exact scale_coord_mul_zmod_seven _ _ _ _
  · apply Multiplicative.toAdd.injective
    simp [mulCoord147Three_def, ← ofAdd_add, ZMod.natCast_mod]

/-- `coordEquiv147Three` intertwines `invCoord147Three` with group inversion in
`SmallGroup147Three`. -/
theorem coordEquiv147Three_inv (x : Coord147) :
    coordEquiv147Three (invCoord147Three x) = (coordEquiv147Three x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← coordEquiv147Three_mul]
  refine SemidirectProduct.ext ?_ ?_
  · rw [coordEquiv147Three_apply, SemidirectProduct.one_left]
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0, 0)
    congr 1
    refine Prod.ext ?_ ?_
    · rw [mulCoord147Three_def, invCoord147Three_def, ZMod.natCast_mod, Nat.cast_add,
        ZMod.natCast_mod, natCast_sub_zmod 7 x.2.1.2, neg_add_cancel]
    · apply mul_eq_zero_of_right
      rw [mulCoord147Three_def, invCoord147Three_def]
      exact scale_coord_inv_zmod_seven x.1.1 x.2.2.1
  · rw [coordEquiv147Three_apply, SemidirectProduct.one_right]
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1
    rw [mulCoord147Three_def, invCoord147Three_def, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_mod, natCast_sub_zmod 3 x.1.2, neg_add_cancel]

/-- Polycyclic normal-form bijection `Coord147 ≃ SmallGroup147Four` sending `(a, b, c)` to
`inr a * inl (b, c)`. -/
def coordEquiv147Four : Coord147 ≃ SmallGroup147Four where
  toFun x :=
    ⟨phi147Four (Multiplicative.ofAdd (x.1.1 : ZMod 3))
      (Multiplicative.ofAdd ((x.2.1.1 : ZMod 7), (x.2.2.1 : ZMod 7))),
     Multiplicative.ofAdd (x.1.1 : ZMod 3)⟩
  invFun g :=
    let a := Multiplicative.toAdd g.right
    let p := Multiplicative.toAdd (phi147Four g.right⁻¹ g.left)
    (⟨a.val, a.val_lt⟩, ⟨p.1.val, p.1.val_lt⟩, ⟨p.2.val, p.2.val_lt⟩)
  left_inv x := by exact coordSemidirect_left_inv phi147Four x
  right_inv g := by exact coordSemidirect_right_inv phi147Four g

lemma coordEquiv147Four_def (x : Coord147) :
    coordEquiv147Four x =
      ⟨phi147Four (Multiplicative.ofAdd (x.1.1 : ZMod 3))
        (Multiplicative.ofAdd ((x.2.1.1 : ZMod 7), (x.2.2.1 : ZMod 7))),
       Multiplicative.ofAdd (x.1.1 : ZMod 3)⟩ := rfl

@[simp, grind =]
lemma coordEquiv147Four_apply (x : Coord147) :
    coordEquiv147Four x =
      ⟨Multiplicative.ofAdd ((4 : ZMod 7) ^ (x.1.1 : ZMod 3).val * (x.2.1.1 : ZMod 7),
        (4 : ZMod 7) ^ (x.1.1 : ZMod 3).val * (x.2.2.1 : ZMod 7)),
       Multiplicative.ofAdd (x.1.1 : ZMod 3)⟩ := rfl

@[simp, grind =]
lemma coordEquiv147Four_symm_apply (g : SmallGroup147Four) :
    coordEquiv147Four.symm g =
      let a := Multiplicative.toAdd g.right
      let p := Multiplicative.toAdd (phi147Four g.right⁻¹ g.left)
      (⟨a.val, a.val_lt⟩, ⟨p.1.val, p.1.val_lt⟩, ⟨p.2.val, p.2.val_lt⟩) := rfl

/-- Polycyclic coordinate multiplication law on `Coord147` for `SmallGroup147Four`. -/
def mulCoord147Four (x y : Coord147) : Coord147 :=
  (⟨(x.1.1 + y.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(2 ^ y.1.1 * x.2.1.1 + y.2.1.1) % 7, Nat.mod_lt _ (by decide)⟩,
   ⟨(2 ^ y.1.1 * x.2.2.1 + y.2.2.1) % 7, Nat.mod_lt _ (by decide)⟩)

lemma mulCoord147Four_def (x y : Coord147) :
    mulCoord147Four x y =
      (⟨(x.1.1 + y.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
       ⟨(2 ^ y.1.1 * x.2.1.1 + y.2.1.1) % 7, Nat.mod_lt _ (by decide)⟩,
       ⟨(2 ^ y.1.1 * x.2.2.1 + y.2.2.1) % 7, Nat.mod_lt _ (by decide)⟩) := rfl

/-- Polycyclic coordinate inversion law on `Coord147` for `SmallGroup147Four`. -/
def invCoord147Four (x : Coord147) : Coord147 :=
  (⟨(3 - x.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
   ⟨(7 - (4 ^ x.1.1 * x.2.1.1) % 7) % 7, Nat.mod_lt _ (by decide)⟩,
   ⟨(7 - (4 ^ x.1.1 * x.2.2.1) % 7) % 7, Nat.mod_lt _ (by decide)⟩)

lemma invCoord147Four_def (x : Coord147) :
    invCoord147Four x =
      (⟨(3 - x.1.1) % 3, Nat.mod_lt _ (by decide)⟩,
       ⟨(7 - (4 ^ x.1.1 * x.2.1.1) % 7) % 7, Nat.mod_lt _ (by decide)⟩,
       ⟨(7 - (4 ^ x.1.1 * x.2.2.1) % 7) % 7, Nat.mod_lt _ (by decide)⟩) := rfl

/-- `coordEquiv147Four` sends `oneCoord147` to `1`. -/
theorem coordEquiv147Four_one : coordEquiv147Four oneCoord147 = 1 := by
  refine SemidirectProduct.ext ?_ ?_ <;> simp [oneCoord147]

/-- `coordEquiv147Four` intertwines `mulCoord147Four` with multiplication in
`SmallGroup147Four`. -/
theorem coordEquiv147Four_mul (x y : Coord147) :
    coordEquiv147Four (mulCoord147Four x y) = coordEquiv147Four x * coordEquiv147Four y := by
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    simp only [coordEquiv147Four_apply, mulCoord147Four_def, SemidirectProduct.mul_left,
      phi147Four_ofAdd_apply, ← ofAdd_add, toAdd_ofAdd, ZMod.natCast_mod,
      pow_four_zmod_seven_natCast_val, Prod.mk_add_mk]
    refine Prod.ext ?_ ?_ <;> (push_cast; exact scale_coord_mul_zmod_seven _ _ _ _)
  · apply Multiplicative.toAdd.injective
    simp [mulCoord147Four_def, ← ofAdd_add, ZMod.natCast_mod]

/-- `coordEquiv147Four` intertwines `invCoord147Four` with group inversion in
`SmallGroup147Four`. -/
theorem coordEquiv147Four_inv (x : Coord147) :
    coordEquiv147Four (invCoord147Four x) = (coordEquiv147Four x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← coordEquiv147Four_mul]
  refine SemidirectProduct.ext ?_ ?_
  · rw [coordEquiv147Four_apply, SemidirectProduct.one_left]
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd (0, 0)
    congr 1
    refine Prod.ext ?_ ?_ <;>
      (apply mul_eq_zero_of_right; rw [mulCoord147Four_def, invCoord147Four_def];
        exact scale_coord_inv_zmod_seven _ _)
  · rw [coordEquiv147Four_apply, SemidirectProduct.one_right]
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1
    rw [mulCoord147Four_def, invCoord147Four_def, ZMod.natCast_mod, Nat.cast_add,
      ZMod.natCast_mod, natCast_sub_zmod 3 x.1.2, neg_add_cancel]

/-- Verbatim 1-indexed GAP `Elements(SmallGroup(147, 3))` index list of the `(147, 66, 25, 33)`
partial difference set in `SmallGroup147Three`. -/
def pds147ThreeIndices : List ℕ :=
  [2, 3, 4, 5, 8, 10, 11, 12, 14, 16, 19, 20, 25, 27, 28, 29, 30, 31, 33, 37, 38, 39, 40, 41,
   42, 45, 46, 52, 53, 55, 57, 58, 64, 66, 67, 70, 71, 79, 82, 87, 88, 89, 93, 94, 103, 104,
   105, 107, 108, 111, 112, 113, 116, 117, 126, 127, 128, 129, 130, 131, 133, 134, 135, 142,
   145, 147]

/-- Verbatim 1-indexed GAP `Elements(SmallGroup(147, 4))` index list of the `(147, 66, 25, 33)`
partial difference set in `SmallGroup147Four`. -/
def pds147FourIndices : List ℕ :=
  [3, 4, 6, 7, 8, 9, 11, 15, 16, 18, 20, 22, 23, 25, 26, 27, 32, 33, 35, 41, 42, 43, 45, 49,
   50, 51, 52, 54, 56, 58, 62, 63, 64, 66, 72, 74, 77, 80, 81, 85, 86, 88, 89, 90, 91, 97, 98,
   104, 111, 112, 113, 115, 116, 120, 121, 122, 123, 124, 125, 131, 132, 133, 136, 138, 141,
   143]

/-- Every index in `pds147ThreeIndices` lies in the valid 1-indexed range `1 … 147`. -/
theorem checkValidOneIndexed_pds147ThreeIndices :
    checkValidOneIndexed 147 pds147ThreeIndices = true := by
  decide

/-- Every index in `pds147FourIndices` lies in the valid 1-indexed range `1 … 147`. -/
theorem checkValidOneIndexed_pds147FourIndices :
    checkValidOneIndexed 147 pds147FourIndices = true := by
  decide

/-- Polycyclic coordinate list of the `(147, 66, 25, 33)` partial difference set in
`SmallGroup147Three`, extracted via 1-indexed lookup in `allCoord147`. -/
def pds147ThreeCoords : List Coord147 :=
  selectOneIndexed allCoord147 pds147ThreeIndices

lemma pds147ThreeCoords_def :
    pds147ThreeCoords = selectOneIndexed allCoord147 pds147ThreeIndices := rfl

/-- Polycyclic coordinate list of the `(147, 66, 25, 33)` partial difference set in
`SmallGroup147Four`, extracted via 1-indexed lookup in `allCoord147`. -/
def pds147FourCoords : List Coord147 :=
  selectOneIndexed allCoord147 pds147FourIndices

lemma pds147FourCoords_def :
    pds147FourCoords = selectOneIndexed allCoord147 pds147FourIndices := rfl

/-- The explicit `66`-element subset `pds147Three ⊆ SmallGroup147Three` constructed from
`pds147ThreeCoords` along `coordEquiv147Three`. -/
def pds147Three : Finset SmallGroup147Three :=
  pds147ThreeCoords.toFinset.map coordEquiv147Three.toEmbedding

lemma pds147Three_def :
    pds147Three = pds147ThreeCoords.toFinset.map coordEquiv147Three.toEmbedding := rfl

/-- The explicit `66`-element subset `pds147Four ⊆ SmallGroup147Four` constructed from
`pds147FourCoords` along `coordEquiv147Four`. -/
def pds147Four : Finset SmallGroup147Four :=
  pds147FourCoords.toFinset.map coordEquiv147Four.toEmbedding

lemma pds147Four_def :
    pds147Four = pds147FourCoords.toFinset.map coordEquiv147Four.toEmbedding := rfl

private def rowCoord147 (x : Coord147) : Fin 21 :=
  ⟨x.1.1 * 7 + x.2.1.1, by omega⟩

private def colCoord147 (x : Coord147) : Fin 7 :=
  x.2.2

private lemma rowColCoord147_injective (x y : Coord147) (hr : rowCoord147 x = rowCoord147 y)
    (hc : colCoord147 x = colCoord147 y) : x = y := by
  have hrval : x.1.1 * 7 + x.2.1.1 = y.1.1 * 7 + y.2.1.1 := Fin.ext_iff.mp hr
  have hx2 : x.2.1.1 < 7 := x.2.1.2
  have hy2 : y.2.1.1 < 7 := y.2.1.2
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) hc)

/-- `pds147Three` is a regular `(147, 66, 25, 33)`-partial difference set in
`SmallGroup147Three`. -/
theorem isRegularMulPDS_pds147Three : pds147Three.IsRegularMulPDS 147 66 25 33 := by
  have hlen : pds147ThreeCoords.length = 66 := checkLengthEq_eq_true_iff.mp (by decide)
  have hcert := isRegularMulPDS_of_checkCoordRegularPDS coordEquiv147Three oneCoord147
    mulCoord147Three invCoord147Three 21 7 rowCoord147 colCoord147 allCoord147 pds147ThreeCoords
    25 33 coordEquiv147Three_one coordEquiv147Three_mul coordEquiv147Three_inv
    rowColCoord147_injective (by decide)
  rwa [hlen, ← pds147Three_def] at hcert

/-- `pds147Four` is a regular `(147, 66, 25, 33)`-partial difference set in
`SmallGroup147Four`. -/
theorem isRegularMulPDS_pds147Four : pds147Four.IsRegularMulPDS 147 66 25 33 := by
  have hlen : pds147FourCoords.length = 66 := checkLengthEq_eq_true_iff.mp (by decide)
  have hcert := isRegularMulPDS_of_checkCoordRegularPDS coordEquiv147Four oneCoord147
    mulCoord147Four invCoord147Four 21 7 rowCoord147 colCoord147 allCoord147 pds147FourCoords
    25 33 coordEquiv147Four_one coordEquiv147Four_mul coordEquiv147Four_inv
    rowColCoord147_injective (by decide)
  rwa [hlen, ← pds147Four_def] at hcert

/-- `pds147Three` has cardinality `66`. -/
theorem card_pds147Three : pds147Three.card = 66 :=
  isRegularMulPDS_pds147Three.isMulPartialDifferenceSet.card

/-- `pds147Four` has cardinality `66`. -/
theorem card_pds147Four : pds147Four.card = 66 :=
  isRegularMulPDS_pds147Four.isMulPartialDifferenceSet.card

/-- The undirected Cayley graph `SimpleGraph.mulCayley (pds147Three : Set SmallGroup147Three)` is
a strongly regular graph with parameters `(147, 66, 25, 33)`. -/
theorem isSRGWith_mulCayley_pds147Three :
    (SimpleGraph.mulCayley (pds147Three : Set SmallGroup147Three)).IsSRGWith 147 66 25 33 :=
  isRegularMulPDS_pds147Three.isSRGWith_mulCayley

/-- The undirected Cayley graph `SimpleGraph.mulCayley (pds147Four : Set SmallGroup147Four)` is a
strongly regular graph with parameters `(147, 66, 25, 33)`. -/
theorem isSRGWith_mulCayley_pds147Four :
    (SimpleGraph.mulCayley (pds147Four : Set SmallGroup147Four)).IsSRGWith 147 66 25 33 :=
  isRegularMulPDS_pds147Four.isSRGWith_mulCayley

/-- Existence of a `(147, 66, 25, 33)` strongly regular graph. -/
theorem exists_isSRGWith_147_66_25_33 :
    ∃ (V : Type) (_ : Fintype V) (Γ : SimpleGraph V) (_ : DecidableRel Γ.Adj),
      Γ.IsSRGWith 147 66 25 33 :=
  ⟨SmallGroup147Three, inferInstance,
    SimpleGraph.mulCayley (pds147Three : Set SmallGroup147Three), inferInstance,
    isSRGWith_mulCayley_pds147Three⟩

end Papers.arxiv_2406_09550

end
