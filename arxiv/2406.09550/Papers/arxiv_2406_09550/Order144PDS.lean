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

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import PaperLib.Combinatorics.DifferenceSet.StronglyRegular
public import Papers.arxiv_2406_09550.Group144
public import Papers.arxiv_2406_09550.PcgsOrder

import Papers.arxiv_2406_09550.GridCert

/-!
# Order-144 Partial Difference Sets and Strongly Regular Cayley Graphs

This module constructs and certifies the two `(144, 52, 16, 20)` regular partial difference sets
and strongly regular Cayley graphs in Andrew C. Brady, *New Strongly Regular Graphs Found via Local
Search for Partial Difference Sets* (`arXiv:2406.09550v2`), in Lean with standard Lean axioms:

1. **GAP polycyclic `shortlex` enumeration for `SmallGroup144SixtyEight` and
   `SmallGroup144OneTwentySix`**:
   - Polycyclic normal-form coordinate bijections `coordEquiv144SixtyEight` and
     `coordEquiv144OneTwentySix`, together with `shortlex`-verified `144`-element enumerations
     `allCoord144SixtyEight` and `allCoord144OneTwentySix`.
2. **Certified `(144, 52, 16, 20)` partial difference sets and strongly regular graphs**:
   - Verbatim 1-indexed GAP subsets `pds144SixtyEight` (`pds144SixtyEightIndices`) and
     `pds144OneTwentySix` (`pds144OneTwentySixIndices`), certified as `52`-element regular
     `(144, 52, 16, 20)` partial difference sets (`isRegularMulPDS_pds144SixtyEight`,
     `isRegularMulPDS_pds144OneTwentySix`) whose Cayley graphs are strongly regular with parameters
     `(144, 52, 16, 20)` (`isSRGWith_mulCayley_pds144SixtyEight`,
     `isSRGWith_mulCayley_pds144OneTwentySix`, `exists_srg_144_52_16_20`).

## Main declarations

- `Coord144SixtyEight`, `coordToWord144SixtyEight`, `allCoord144SixtyEight`,
  `length_allCoord144SixtyEight`, `isPcgsShortLexSorted_allCoord144SixtyEight`,
  `coordEquiv144SixtyEight`, `pds144SixtyEightIndices`,
  `checkValidOneIndexed_pds144SixtyEightIndices`, `pds144SixtyEight`,
  `isRegularMulPDS_pds144SixtyEight`, `card_pds144SixtyEight`,
  `isSRGWith_mulCayley_pds144SixtyEight`.
- `Coord144OneTwentySix`, `coordToWord144OneTwentySix`, `allCoord144OneTwentySix`,
  `length_allCoord144OneTwentySix`, `isPcgsShortLexSorted_allCoord144OneTwentySix`,
  `coordEquiv144OneTwentySix`, `pds144OneTwentySixIndices`,
  `checkValidOneIndexed_pds144OneTwentySixIndices`, `pds144OneTwentySix`,
  `isRegularMulPDS_pds144OneTwentySix`, `card_pds144OneTwentySix`,
  `isSRGWith_mulCayley_pds144OneTwentySix`, `exists_srg_144_52_16_20`.

## Source correspondence

- `SRG_paper_tex.tex` (`arXiv:2406.09550v2`):
  - Theorem 1 (order-`144` SRG existence): `isSRGWith_mulCayley_pds144SixtyEight`,
    `isSRGWith_mulCayley_pds144OneTwentySix`, `exists_srg_144_52_16_20`.
  - Table `\label{newSRG}`, lines 161–162 (`SmallGrp(144, 68)` and `SmallGrp(144, 126)` rows):
    `allCoord144SixtyEight`, `coordEquiv144SixtyEight`, `pds144SixtyEightIndices`,
    `pds144SixtyEight`, `isRegularMulPDS_pds144SixtyEight`, `allCoord144OneTwentySix`,
    `coordEquiv144OneTwentySix`, `pds144OneTwentySixIndices`, `pds144OneTwentySix`,
    `isRegularMulPDS_pds144OneTwentySix`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09550

/-! ### GAP Polycyclic `shortlex` Enumeration for `SmallGroup144SixtyEight` -/

/-- Polycyclic normal-form coordinate tuple `(a, b, e₀, e₁, e₂, e₃)` of relative orders
`(3, 3, 2, 2, 2, 2)` for `SmallGroup144SixtyEight`. -/
abbrev Coord144SixtyEight : Type :=
  Fin 3 × Fin 3 × Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- Converts a polycyclic coordinate tuple in `Coord144SixtyEight` to its `6`-element exponent
list for `isPcgsShortLexSorted`. -/
def coordToWord144SixtyEight (c : Coord144SixtyEight) : List ℕ :=
  let ⟨a, b, e₀, e₁, e₂, e₃⟩ := c
  [a.1, b.1, e₀.1, e₁.1, e₂.1, e₃.1]

lemma coordToWord144SixtyEight_def (c : Coord144SixtyEight) :
    coordToWord144SixtyEight c =
      [c.1.1, c.2.1.1, c.2.2.1.1, c.2.2.2.1.1, c.2.2.2.2.1.1, c.2.2.2.2.2.1] := rfl

/-- Complete `144`-element list of polycyclic coordinates for `SmallGroup144SixtyEight` ordered
strictly according to GAP's `shortlex` convention. -/
def allCoord144SixtyEight : List Coord144SixtyEight :=
  [ (0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0),
    (0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1), (2, 0, 0, 0, 0, 0),
    (1, 1, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0), (1, 0, 0, 1, 0, 0), (1, 0, 0, 0, 1, 0),
    (1, 0, 0, 0, 0, 1), (0, 2, 0, 0, 0, 0), (0, 1, 1, 0, 0, 0), (0, 1, 0, 1, 0, 0),
    (0, 1, 0, 0, 1, 0), (0, 1, 0, 0, 0, 1), (0, 0, 1, 1, 0, 0), (0, 0, 1, 0, 1, 0),
    (0, 0, 1, 0, 0, 1), (0, 0, 0, 1, 1, 0), (0, 0, 0, 1, 0, 1), (0, 0, 0, 0, 1, 1),
    (2, 1, 0, 0, 0, 0), (2, 0, 1, 0, 0, 0), (2, 0, 0, 1, 0, 0), (2, 0, 0, 0, 1, 0),
    (2, 0, 0, 0, 0, 1), (1, 2, 0, 0, 0, 0), (1, 1, 1, 0, 0, 0), (1, 1, 0, 1, 0, 0),
    (1, 1, 0, 0, 1, 0), (1, 1, 0, 0, 0, 1), (1, 0, 1, 1, 0, 0), (1, 0, 1, 0, 1, 0),
    (1, 0, 1, 0, 0, 1), (1, 0, 0, 1, 1, 0), (1, 0, 0, 1, 0, 1), (1, 0, 0, 0, 1, 1),
    (0, 2, 1, 0, 0, 0), (0, 2, 0, 1, 0, 0), (0, 2, 0, 0, 1, 0), (0, 2, 0, 0, 0, 1),
    (0, 1, 1, 1, 0, 0), (0, 1, 1, 0, 1, 0), (0, 1, 1, 0, 0, 1), (0, 1, 0, 1, 1, 0),
    (0, 1, 0, 1, 0, 1), (0, 1, 0, 0, 1, 1), (0, 0, 1, 1, 1, 0), (0, 0, 1, 1, 0, 1),
    (0, 0, 1, 0, 1, 1), (0, 0, 0, 1, 1, 1), (2, 2, 0, 0, 0, 0), (2, 1, 1, 0, 0, 0),
    (2, 1, 0, 1, 0, 0), (2, 1, 0, 0, 1, 0), (2, 1, 0, 0, 0, 1), (2, 0, 1, 1, 0, 0),
    (2, 0, 1, 0, 1, 0), (2, 0, 1, 0, 0, 1), (2, 0, 0, 1, 1, 0), (2, 0, 0, 1, 0, 1),
    (2, 0, 0, 0, 1, 1), (1, 2, 1, 0, 0, 0), (1, 2, 0, 1, 0, 0), (1, 2, 0, 0, 1, 0),
    (1, 2, 0, 0, 0, 1), (1, 1, 1, 1, 0, 0), (1, 1, 1, 0, 1, 0), (1, 1, 1, 0, 0, 1),
    (1, 1, 0, 1, 1, 0), (1, 1, 0, 1, 0, 1), (1, 1, 0, 0, 1, 1), (1, 0, 1, 1, 1, 0),
    (1, 0, 1, 1, 0, 1), (1, 0, 1, 0, 1, 1), (1, 0, 0, 1, 1, 1), (0, 2, 1, 1, 0, 0),
    (0, 2, 1, 0, 1, 0), (0, 2, 1, 0, 0, 1), (0, 2, 0, 1, 1, 0), (0, 2, 0, 1, 0, 1),
    (0, 2, 0, 0, 1, 1), (0, 1, 1, 1, 1, 0), (0, 1, 1, 1, 0, 1), (0, 1, 1, 0, 1, 1),
    (0, 1, 0, 1, 1, 1), (0, 0, 1, 1, 1, 1), (2, 2, 1, 0, 0, 0), (2, 2, 0, 1, 0, 0),
    (2, 2, 0, 0, 1, 0), (2, 2, 0, 0, 0, 1), (2, 1, 1, 1, 0, 0), (2, 1, 1, 0, 1, 0),
    (2, 1, 1, 0, 0, 1), (2, 1, 0, 1, 1, 0), (2, 1, 0, 1, 0, 1), (2, 1, 0, 0, 1, 1),
    (2, 0, 1, 1, 1, 0), (2, 0, 1, 1, 0, 1), (2, 0, 1, 0, 1, 1), (2, 0, 0, 1, 1, 1),
    (1, 2, 1, 1, 0, 0), (1, 2, 1, 0, 1, 0), (1, 2, 1, 0, 0, 1), (1, 2, 0, 1, 1, 0),
    (1, 2, 0, 1, 0, 1), (1, 2, 0, 0, 1, 1), (1, 1, 1, 1, 1, 0), (1, 1, 1, 1, 0, 1),
    (1, 1, 1, 0, 1, 1), (1, 1, 0, 1, 1, 1), (1, 0, 1, 1, 1, 1), (0, 2, 1, 1, 1, 0),
    (0, 2, 1, 1, 0, 1), (0, 2, 1, 0, 1, 1), (0, 2, 0, 1, 1, 1), (0, 1, 1, 1, 1, 1),
    (2, 2, 1, 1, 0, 0), (2, 2, 1, 0, 1, 0), (2, 2, 1, 0, 0, 1), (2, 2, 0, 1, 1, 0),
    (2, 2, 0, 1, 0, 1), (2, 2, 0, 0, 1, 1), (2, 1, 1, 1, 1, 0), (2, 1, 1, 1, 0, 1),
    (2, 1, 1, 0, 1, 1), (2, 1, 0, 1, 1, 1), (2, 0, 1, 1, 1, 1), (1, 2, 1, 1, 1, 0),
    (1, 2, 1, 1, 0, 1), (1, 2, 1, 0, 1, 1), (1, 2, 0, 1, 1, 1), (1, 1, 1, 1, 1, 1),
    (0, 2, 1, 1, 1, 1), (2, 2, 1, 1, 1, 0), (2, 2, 1, 1, 0, 1), (2, 2, 1, 0, 1, 1),
    (2, 2, 0, 1, 1, 1), (2, 1, 1, 1, 1, 1), (1, 2, 1, 1, 1, 1), (2, 2, 1, 1, 1, 1) ]

/-- `allCoord144SixtyEight` has length `144`. -/
theorem length_allCoord144SixtyEight : allCoord144SixtyEight.length = 144 :=
  checkLengthEq_eq_true_iff.mp (by decide)

/-- `allCoord144SixtyEight` is strictly sorted in GAP polycyclic `shortlex` order. -/
theorem isPcgsShortLexSorted_allCoord144SixtyEight :
    isPcgsShortLexSorted (allCoord144SixtyEight.map coordToWord144SixtyEight) = true := by
  decide

private def zmod4PairOfBits (e₀ e₁ e₂ e₃ : Fin 2) : ZMod 4 × ZMod 4 :=
  (((e₀.1 + 2 * e₃.1 : ℕ) : ZMod 4), ((e₁.1 + 2 * e₂.1 + 2 * e₃.1 : ℕ) : ZMod 4))

private def bitsOfZMod4Pair (p : ZMod 4 × ZMod 4) : Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
  let e₀ : Fin 2 := ⟨p.1.val % 2, Nat.mod_lt _ (by decide)⟩
  let e₃ : Fin 2 := ⟨p.1.val / 2, by have := p.1.val_lt; omega⟩
  let y' : ZMod 4 := p.2 - (2 * e₃.1 : ℕ)
  let e₁ : Fin 2 := ⟨y'.val % 2, Nat.mod_lt _ (by decide)⟩
  let e₂ : Fin 2 := ⟨y'.val / 2, by have := y'.val_lt; omega⟩
  (e₀, e₁, e₂, e₃)

private lemma bitsOfZMod4Pair_zmod4PairOfBits :
    ∀ e₀ e₁ e₂ e₃ : Fin 2, bitsOfZMod4Pair (zmod4PairOfBits e₀ e₁ e₂ e₃) = (e₀, e₁, e₂, e₃) := by
  decide

private lemma zmod4PairOfBits_bitsOfZMod4Pair :
    ∀ p : ZMod 4 × ZMod 4,
      let (e₀, e₁, e₂, e₃) := bitsOfZMod4Pair p
      zmod4PairOfBits e₀ e₁ e₂ e₃ = p := by
  decide

private lemma fin3_of_zmod3_cast :
    ∀ a : Fin 3, (⟨((a.1 : ZMod 3)).val, ((a.1 : ZMod 3)).val_lt⟩ : Fin 3) = a := by
  decide

private lemma zmod3_cast_val_eq : ∀ x : ZMod 3, (x.val : ZMod 3) = x := by
  decide

/-- Bijection between GAP polycyclic coordinates `Coord144SixtyEight` and
`SmallGroup144SixtyEight`. -/
def coordEquiv144SixtyEight : Coord144SixtyEight ≃ SmallGroup144SixtyEight where
  toFun c :=
    let ⟨a, b, e₀, e₁, e₂, e₃⟩ := c
    let q : Multiplicative (ZMod 3 × ZMod 3) :=
      Multiplicative.ofAdd ((a.1 : ZMod 3), (b.1 : ZMod 3))
    let p₀ : Multiplicative (ZMod 4 × ZMod 4) :=
      Multiplicative.ofAdd
        (((e₀.1 + 2 * e₃.1 : ℕ) : ZMod 4), ((e₁.1 + 2 * e₂.1 + 2 * e₃.1 : ℕ) : ZMod 4))
    ⟨phi144SixtyEight q p₀, q⟩
  invFun g :=
    let pq := Multiplicative.toAdd g.right
    let p₀ := Multiplicative.toAdd ((phi144SixtyEight g.right)⁻¹ g.left)
    let e₀ : Fin 2 := ⟨p₀.1.val % 2, Nat.mod_lt _ (by decide)⟩
    let e₃ : Fin 2 := ⟨p₀.1.val / 2, by have := p₀.1.val_lt; omega⟩
    let y' : ZMod 4 := p₀.2 - (2 * e₃.1 : ℕ)
    let e₁ : Fin 2 := ⟨y'.val % 2, Nat.mod_lt _ (by decide)⟩
    let e₂ : Fin 2 := ⟨y'.val / 2, by have := y'.val_lt; omega⟩
    (⟨pq.1.val, pq.1.val_lt⟩, ⟨pq.2.val, pq.2.val_lt⟩, e₀, e₁, e₂, e₃)
  left_inv c := by
    rcases c with ⟨a, b, e₀, e₁, e₂, e₃⟩
    dsimp only
    simp only [MulAut.inv_def, MulEquiv.symm_apply_apply]
    change (⟨((a.1 : ZMod 3)).val, _⟩, ⟨((b.1 : ZMod 3)).val, _⟩,
      bitsOfZMod4Pair (zmod4PairOfBits e₀ e₁ e₂ e₃)) = (a, b, e₀, e₁, e₂, e₃)
    rw [fin3_of_zmod3_cast, fin3_of_zmod3_cast, bitsOfZMod4Pair_zmod4PairOfBits]
  right_inv g := by
    apply SemidirectProduct.ext
    · dsimp only
      have hq : Multiplicative.ofAdd
          ((((Multiplicative.toAdd g.right).1.val : ℕ) : ZMod 3),
           (((Multiplicative.toAdd g.right).2.val : ℕ) : ZMod 3)) = g.right := by
        apply Multiplicative.toAdd.injective
        ext <;> exact zmod3_cast_val_eq _
      have hp : Multiplicative.ofAdd
          (let (e₀, e₁, e₂, e₃) :=
            bitsOfZMod4Pair (Multiplicative.toAdd ((phi144SixtyEight g.right)⁻¹ g.left))
           zmod4PairOfBits e₀ e₁ e₂ e₃) = (phi144SixtyEight g.right)⁻¹ g.left := by
        apply Multiplicative.toAdd.injective
        exact zmod4PairOfBits_bitsOfZMod4Pair _
      change (phi144SixtyEight (Multiplicative.ofAdd
          ((((Multiplicative.toAdd g.right).1.val : ℕ) : ZMod 3),
           (((Multiplicative.toAdd g.right).2.val : ℕ) : ZMod 3))))
        (Multiplicative.ofAdd
          (let (e₀, e₁, e₂, e₃) :=
            bitsOfZMod4Pair (Multiplicative.toAdd ((phi144SixtyEight g.right)⁻¹ g.left))
           zmod4PairOfBits e₀ e₁ e₂ e₃)) = g.left
      rw [hq, hp, MulAut.inv_def, MulEquiv.apply_symm_apply]
    · dsimp only
      apply Multiplicative.toAdd.injective
      ext <;> exact zmod3_cast_val_eq _

@[simp, grind =]
lemma coordEquiv144SixtyEight_apply (a b : Fin 3) (e₀ e₁ e₂ e₃ : Fin 2) :
    coordEquiv144SixtyEight (a, b, e₀, e₁, e₂, e₃) =
      let q : Multiplicative (ZMod 3 × ZMod 3) :=
        Multiplicative.ofAdd ((a.1 : ZMod 3), (b.1 : ZMod 3))
      let p₀ : Multiplicative (ZMod 4 × ZMod 4) :=
        Multiplicative.ofAdd
          (((e₀.1 + 2 * e₃.1 : ℕ) : ZMod 4), ((e₁.1 + 2 * e₂.1 + 2 * e₃.1 : ℕ) : ZMod 4))
      ⟨phi144SixtyEight q p₀, q⟩ := rfl

@[simp, grind =]
lemma coordEquiv144SixtyEight_symm_apply (g : SmallGroup144SixtyEight) :
    coordEquiv144SixtyEight.symm g =
      let pq := Multiplicative.toAdd g.right
      let p₀ := Multiplicative.toAdd ((phi144SixtyEight g.right)⁻¹ g.left)
      let e₀ : Fin 2 := ⟨p₀.1.val % 2, Nat.mod_lt _ (by decide)⟩
      let e₃ : Fin 2 := ⟨p₀.1.val / 2, by have := p₀.1.val_lt; omega⟩
      let y' : ZMod 4 := p₀.2 - (2 * e₃.1 : ℕ)
      let e₁ : Fin 2 := ⟨y'.val % 2, Nat.mod_lt _ (by decide)⟩
      let e₂ : Fin 2 := ⟨y'.val / 2, by have := y'.val_lt; omega⟩
      (⟨pq.1.val, pq.1.val_lt⟩, ⟨pq.2.val, pq.2.val_lt⟩, e₀, e₁, e₂, e₃) := rfl

/-- The `52` 1-indexed GAP `Elements(SmallGroup(144, 68))` positions specifying a regular
`(144, 52, 16, 20)` partial difference set. -/
def pds144SixtyEightIndices : List ℕ :=
  [2, 3, 5, 8, 10, 14, 17, 18, 22, 23, 32, 33, 43, 44, 45, 46, 47, 50, 54, 56, 57, 60, 61, 63,
   68, 70, 71, 73, 75, 77, 79, 80, 81, 82, 85, 87, 91, 92, 94, 100, 105, 106, 108, 111, 113, 117,
   126, 139, 140, 141, 142, 144]

/-- Every index in `pds144SixtyEightIndices` lies in the valid 1-indexed range `1 … 144`. -/
theorem checkValidOneIndexed_pds144SixtyEightIndices :
    checkValidOneIndexed 144 pds144SixtyEightIndices = true := by
  decide

/-- Explicit `52`-element subset of `SmallGroup144SixtyEight` corresponding to
`pds144SixtyEightIndices` under GAP polycyclic `shortlex` indexing. -/
def pds144SixtyEight : Finset SmallGroup144SixtyEight :=
  (selectOneIndexed allCoord144SixtyEight pds144SixtyEightIndices).toFinset.map
    coordEquiv144SixtyEight.toEmbedding

lemma pds144SixtyEight_def :
    pds144SixtyEight =
      (selectOneIndexed allCoord144SixtyEight pds144SixtyEightIndices).toFinset.map
        coordEquiv144SixtyEight.toEmbedding := rfl

private def row144SixtyEight (c : Coord144SixtyEight) : Fin 12 :=
  let ⟨a, _, e₀, e₁, _, _⟩ := c
  ⟨4 * a.1 + 2 * e₀.1 + e₁.1, by omega⟩

private def col144SixtyEight (c : Coord144SixtyEight) : Fin 12 :=
  let ⟨_, b, _, _, e₂, e₃⟩ := c
  ⟨4 * b.1 + 2 * e₂.1 + e₃.1, by omega⟩

private lemma row_col_144SixtyEight_injective :
    ∀ x y : Coord144SixtyEight,
      row144SixtyEight x = row144SixtyEight y →
      col144SixtyEight x = col144SixtyEight y → x = y := by
  rintro ⟨a₁, b₁, e₀₁, e₁₁, e₂₁, e₃₁⟩ ⟨a₂, b₂, e₀₂, e₁₂, e₂₂, e₃₂⟩ hr hc
  have hr' : 4 * a₁.1 + 2 * e₀₁.1 + e₁₁.1 = 4 * a₂.1 + 2 * e₀₂.1 + e₁₂.1 :=
    Fin.ext_iff.mp hr
  have hc' : 4 * b₁.1 + 2 * e₂₁.1 + e₃₁.1 = 4 * b₂.1 + 2 * e₂₂.1 + e₃₂.1 :=
    Fin.ext_iff.mp hc
  ext <;> dsimp <;> omega

/-- `pds144SixtyEight` is a regular `(144, 52, 16, 20)` partial difference set in
`SmallGroup144SixtyEight`. -/
theorem isRegularMulPDS_pds144SixtyEight :
    pds144SixtyEight.IsRegularMulPDS 144 52 16 20 := by
  have hlen :
      (selectOneIndexed allCoord144SixtyEight pds144SixtyEightIndices).length = 52 :=
    checkLengthEq_eq_true_iff.mp (by decide)
  have hcert := isRegularMulPDS_of_checkCoordRegularPDS
    coordEquiv144SixtyEight (0, 0, 0, 0, 0, 0)
    (fun x y ↦ coordEquiv144SixtyEight.symm
      (coordEquiv144SixtyEight x * coordEquiv144SixtyEight y))
    (fun x ↦ coordEquiv144SixtyEight.symm (coordEquiv144SixtyEight x)⁻¹)
    12 12 row144SixtyEight col144SixtyEight allCoord144SixtyEight
    (selectOneIndexed allCoord144SixtyEight pds144SixtyEightIndices)
    16 20 rfl
    (fun x y ↦ coordEquiv144SixtyEight.apply_symm_apply _)
    (fun x ↦ coordEquiv144SixtyEight.apply_symm_apply _)
    row_col_144SixtyEight_injective (by decide)
  rwa [show 12 * 12 = 144 from rfl, hlen, ← pds144SixtyEight_def] at hcert

/-- `pds144SixtyEight` has cardinality `52`. -/
theorem card_pds144SixtyEight : pds144SixtyEight.card = 52 :=
  isRegularMulPDS_pds144SixtyEight.isMulPartialDifferenceSet.card

/-- The multiplicative Cayley graph of `pds144SixtyEight` on `SmallGroup144SixtyEight` is strongly
regular with parameters `(144, 52, 16, 20)`. -/
theorem isSRGWith_mulCayley_pds144SixtyEight :
    (SimpleGraph.mulCayley (pds144SixtyEight : Set SmallGroup144SixtyEight)).IsSRGWith
      144 52 16 20 := by
  let _ : DecidableEq SmallGroup144SixtyEight := inferInstance
  convert isRegularMulPDS_pds144SixtyEight.isSRGWith_mulCayley

/-! ### GAP Polycyclic `shortlex` Enumeration for `SmallGroup144OneTwentySix` -/

/-- Polycyclic normal-form coordinate tuple `(e₀, e₁, a, b, x, y)` of relative orders
`(2, 2, 3, 3, 2, 2)` for `SmallGroup144OneTwentySix`. -/
abbrev Coord144OneTwentySix : Type :=
  Fin 2 × Fin 2 × Fin 3 × Fin 3 × Fin 2 × Fin 2

/-- Converts a polycyclic coordinate tuple in `Coord144OneTwentySix` to its `6`-element exponent
list for `isPcgsShortLexSorted`. -/
def coordToWord144OneTwentySix (c : Coord144OneTwentySix) : List ℕ :=
  let ⟨e₀, e₁, a, b, x, y⟩ := c
  [e₀.1, e₁.1, a.1, b.1, x.1, y.1]

lemma coordToWord144OneTwentySix_def (c : Coord144OneTwentySix) :
    coordToWord144OneTwentySix c =
      [c.1.1, c.2.1.1, c.2.2.1.1, c.2.2.2.1.1, c.2.2.2.2.1.1, c.2.2.2.2.2.1] := rfl

/-- Complete `144`-element list of polycyclic coordinates for `SmallGroup144OneTwentySix` ordered
strictly according to GAP's `shortlex` convention. -/
def allCoord144OneTwentySix : List Coord144OneTwentySix :=
  [ (0, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0),
    (0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1), (1, 1, 0, 0, 0, 0),
    (1, 0, 1, 0, 0, 0), (1, 0, 0, 1, 0, 0), (1, 0, 0, 0, 1, 0), (1, 0, 0, 0, 0, 1),
    (0, 1, 1, 0, 0, 0), (0, 1, 0, 1, 0, 0), (0, 1, 0, 0, 1, 0), (0, 1, 0, 0, 0, 1),
    (0, 0, 2, 0, 0, 0), (0, 0, 1, 1, 0, 0), (0, 0, 1, 0, 1, 0), (0, 0, 1, 0, 0, 1),
    (0, 0, 0, 2, 0, 0), (0, 0, 0, 1, 1, 0), (0, 0, 0, 1, 0, 1), (0, 0, 0, 0, 1, 1),
    (1, 1, 1, 0, 0, 0), (1, 1, 0, 1, 0, 0), (1, 1, 0, 0, 1, 0), (1, 1, 0, 0, 0, 1),
    (1, 0, 2, 0, 0, 0), (1, 0, 1, 1, 0, 0), (1, 0, 1, 0, 1, 0), (1, 0, 1, 0, 0, 1),
    (1, 0, 0, 2, 0, 0), (1, 0, 0, 1, 1, 0), (1, 0, 0, 1, 0, 1), (1, 0, 0, 0, 1, 1),
    (0, 1, 2, 0, 0, 0), (0, 1, 1, 1, 0, 0), (0, 1, 1, 0, 1, 0), (0, 1, 1, 0, 0, 1),
    (0, 1, 0, 2, 0, 0), (0, 1, 0, 1, 1, 0), (0, 1, 0, 1, 0, 1), (0, 1, 0, 0, 1, 1),
    (0, 0, 2, 1, 0, 0), (0, 0, 2, 0, 1, 0), (0, 0, 2, 0, 0, 1), (0, 0, 1, 2, 0, 0),
    (0, 0, 1, 1, 1, 0), (0, 0, 1, 1, 0, 1), (0, 0, 1, 0, 1, 1), (0, 0, 0, 2, 1, 0),
    (0, 0, 0, 2, 0, 1), (0, 0, 0, 1, 1, 1), (1, 1, 2, 0, 0, 0), (1, 1, 1, 1, 0, 0),
    (1, 1, 1, 0, 1, 0), (1, 1, 1, 0, 0, 1), (1, 1, 0, 2, 0, 0), (1, 1, 0, 1, 1, 0),
    (1, 1, 0, 1, 0, 1), (1, 1, 0, 0, 1, 1), (1, 0, 2, 1, 0, 0), (1, 0, 2, 0, 1, 0),
    (1, 0, 2, 0, 0, 1), (1, 0, 1, 2, 0, 0), (1, 0, 1, 1, 1, 0), (1, 0, 1, 1, 0, 1),
    (1, 0, 1, 0, 1, 1), (1, 0, 0, 2, 1, 0), (1, 0, 0, 2, 0, 1), (1, 0, 0, 1, 1, 1),
    (0, 1, 2, 1, 0, 0), (0, 1, 2, 0, 1, 0), (0, 1, 2, 0, 0, 1), (0, 1, 1, 2, 0, 0),
    (0, 1, 1, 1, 1, 0), (0, 1, 1, 1, 0, 1), (0, 1, 1, 0, 1, 1), (0, 1, 0, 2, 1, 0),
    (0, 1, 0, 2, 0, 1), (0, 1, 0, 1, 1, 1), (0, 0, 2, 2, 0, 0), (0, 0, 2, 1, 1, 0),
    (0, 0, 2, 1, 0, 1), (0, 0, 2, 0, 1, 1), (0, 0, 1, 2, 1, 0), (0, 0, 1, 2, 0, 1),
    (0, 0, 1, 1, 1, 1), (0, 0, 0, 2, 1, 1), (1, 1, 2, 1, 0, 0), (1, 1, 2, 0, 1, 0),
    (1, 1, 2, 0, 0, 1), (1, 1, 1, 2, 0, 0), (1, 1, 1, 1, 1, 0), (1, 1, 1, 1, 0, 1),
    (1, 1, 1, 0, 1, 1), (1, 1, 0, 2, 1, 0), (1, 1, 0, 2, 0, 1), (1, 1, 0, 1, 1, 1),
    (1, 0, 2, 2, 0, 0), (1, 0, 2, 1, 1, 0), (1, 0, 2, 1, 0, 1), (1, 0, 2, 0, 1, 1),
    (1, 0, 1, 2, 1, 0), (1, 0, 1, 2, 0, 1), (1, 0, 1, 1, 1, 1), (1, 0, 0, 2, 1, 1),
    (0, 1, 2, 2, 0, 0), (0, 1, 2, 1, 1, 0), (0, 1, 2, 1, 0, 1), (0, 1, 2, 0, 1, 1),
    (0, 1, 1, 2, 1, 0), (0, 1, 1, 2, 0, 1), (0, 1, 1, 1, 1, 1), (0, 1, 0, 2, 1, 1),
    (0, 0, 2, 2, 1, 0), (0, 0, 2, 2, 0, 1), (0, 0, 2, 1, 1, 1), (0, 0, 1, 2, 1, 1),
    (1, 1, 2, 2, 0, 0), (1, 1, 2, 1, 1, 0), (1, 1, 2, 1, 0, 1), (1, 1, 2, 0, 1, 1),
    (1, 1, 1, 2, 1, 0), (1, 1, 1, 2, 0, 1), (1, 1, 1, 1, 1, 1), (1, 1, 0, 2, 1, 1),
    (1, 0, 2, 2, 1, 0), (1, 0, 2, 2, 0, 1), (1, 0, 2, 1, 1, 1), (1, 0, 1, 2, 1, 1),
    (0, 1, 2, 2, 1, 0), (0, 1, 2, 2, 0, 1), (0, 1, 2, 1, 1, 1), (0, 1, 1, 2, 1, 1),
    (0, 0, 2, 2, 1, 1), (1, 1, 2, 2, 1, 0), (1, 1, 2, 2, 0, 1), (1, 1, 2, 1, 1, 1),
    (1, 1, 1, 2, 1, 1), (1, 0, 2, 2, 1, 1), (0, 1, 2, 2, 1, 1), (1, 1, 2, 2, 1, 1) ]

/-- `allCoord144OneTwentySix` has length `144`. -/
theorem length_allCoord144OneTwentySix : allCoord144OneTwentySix.length = 144 :=
  checkLengthEq_eq_true_iff.mp (by decide)

/-- `allCoord144OneTwentySix` is strictly sorted in GAP polycyclic `shortlex` order. -/
theorem isPcgsShortLexSorted_allCoord144OneTwentySix :
    isPcgsShortLexSorted (allCoord144OneTwentySix.map coordToWord144OneTwentySix) = true := by
  decide

private lemma bits_zmod4_left_inv :
    ∀ e₀ e₁ : Fin 2,
      let t : ZMod 4 := ((e₀.1 + 2 * e₁.1 : ℕ) : ZMod 4)
      ((⟨t.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2),
       (⟨t.val / 2, by have := t.val_lt; omega⟩ : Fin 2)) = (e₀, e₁) := by
  decide

private lemma bits_zmod4_right_inv :
    ∀ t : ZMod 4, (((t.val % 2 + 2 * (t.val / 2) : ℕ) : ZMod 4)) = t := by
  decide

private lemma fin2_of_zmod2_cast :
    ∀ x : Fin 2, (⟨((x.1 : ZMod 2)).val, ((x.1 : ZMod 2)).val_lt⟩ : Fin 2) = x := by
  decide

private lemma zmod2_cast_val_eq : ∀ x : ZMod 2, (x.val : ZMod 2) = x := by
  decide

/-- Bijection between GAP polycyclic coordinates `Coord144OneTwentySix` and
`SmallGroup144OneTwentySix`. -/
def coordEquiv144OneTwentySix : Coord144OneTwentySix ≃ SmallGroup144OneTwentySix where
  toFun c :=
    let ⟨e₀, e₁, a, b, x, y⟩ := c
    let t : Multiplicative (ZMod 4) := Multiplicative.ofAdd ((e₀.1 + 2 * e₁.1 : ℕ) : ZMod 4)
    let q : Multiplicative (ZMod 3 × ZMod 3) :=
      Multiplicative.ofAdd ((a.1 : ZMod 3), (b.1 : ZMod 3))
    let p₀ : Multiplicative (ZMod 2 × ZMod 2) :=
      Multiplicative.ofAdd ((x.1 : ZMod 2), (y.1 : ZMod 2))
    let h : SmallGroup144Base36 := ⟨alpha144OneTwentySix q p₀, q⟩
    ⟨beta144OneTwentySix t h, t⟩
  invFun g :=
    let t := Multiplicative.toAdd g.right
    let e₀ : Fin 2 := ⟨t.val % 2, Nat.mod_lt _ (by decide)⟩
    let e₁ : Fin 2 := ⟨t.val / 2, by have := t.val_lt; omega⟩
    let h : SmallGroup144Base36 := (beta144OneTwentySix g.right)⁻¹ g.left
    let pq := Multiplicative.toAdd h.right
    let p₀ := Multiplicative.toAdd ((alpha144OneTwentySix h.right)⁻¹ h.left)
    (e₀, e₁, ⟨pq.1.val, pq.1.val_lt⟩, ⟨pq.2.val, pq.2.val_lt⟩,
      ⟨p₀.1.val, p₀.1.val_lt⟩, ⟨p₀.2.val, p₀.2.val_lt⟩)
  left_inv c := by
    rcases c with ⟨e₀, e₁, a, b, x, y⟩
    dsimp only
    rw [MulAut.inv_def, MulEquiv.symm_apply_apply]
    dsimp only
    rw [MulAut.inv_def, MulEquiv.symm_apply_apply]
    have ht := bits_zmod4_left_inv e₀ e₁
    ext
    · exact congrArg (fun p ↦ p.1.val) ht
    · exact congrArg (fun p ↦ p.2.val) ht
    · exact congrArg Fin.val (fin3_of_zmod3_cast a)
    · exact congrArg Fin.val (fin3_of_zmod3_cast b)
    · exact congrArg Fin.val (fin2_of_zmod2_cast x)
    · exact congrArg Fin.val (fin2_of_zmod2_cast y)
  right_inv g := by
    dsimp only
    have ht : Multiplicative.ofAdd
        ((((Multiplicative.toAdd g.right).val % 2 +
          2 * ((Multiplicative.toAdd g.right).val / 2) : ℕ) : ZMod 4)) = g.right := by
      apply Multiplicative.toAdd.injective
      exact bits_zmod4_right_inv _
    let h : SmallGroup144Base36 := (beta144OneTwentySix g.right)⁻¹ g.left
    have hq : Multiplicative.ofAdd
        ((((Multiplicative.toAdd h.right).1.val : ℕ) : ZMod 3),
         (((Multiplicative.toAdd h.right).2.val : ℕ) : ZMod 3)) = h.right := by
      apply Multiplicative.toAdd.injective
      ext <;> exact zmod3_cast_val_eq _
    have hp : Multiplicative.ofAdd
        ((((Multiplicative.toAdd
            ((alpha144OneTwentySix h.right)⁻¹ h.left)).1.val : ℕ) : ZMod 2),
         (((Multiplicative.toAdd
            ((alpha144OneTwentySix h.right)⁻¹ h.left)).2.val : ℕ) : ZMod 2)) =
        (alpha144OneTwentySix h.right)⁻¹ h.left := by
      apply Multiplicative.toAdd.injective
      ext <;> exact zmod2_cast_val_eq _
    have hh : (⟨alpha144OneTwentySix h.right ((alpha144OneTwentySix h.right)⁻¹ h.left), h.right⟩ :
        SmallGroup144Base36) = h := by
      apply SemidirectProduct.ext
      · rw [MulAut.inv_def, MulEquiv.apply_symm_apply]
      · rfl
    apply SemidirectProduct.ext
    · dsimp only
      rw [ht, hq, hp, hh]
      change (beta144OneTwentySix g.right) ((beta144OneTwentySix g.right)⁻¹ g.left) = g.left
      rw [MulAut.inv_def, MulEquiv.apply_symm_apply]
    · exact ht

@[simp, grind =]
lemma coordEquiv144OneTwentySix_apply (e₀ e₁ : Fin 2) (a b : Fin 3) (x y : Fin 2) :
    coordEquiv144OneTwentySix (e₀, e₁, a, b, x, y) =
      let t : Multiplicative (ZMod 4) := Multiplicative.ofAdd ((e₀.1 + 2 * e₁.1 : ℕ) : ZMod 4)
      let q : Multiplicative (ZMod 3 × ZMod 3) :=
        Multiplicative.ofAdd ((a.1 : ZMod 3), (b.1 : ZMod 3))
      let p₀ : Multiplicative (ZMod 2 × ZMod 2) :=
        Multiplicative.ofAdd ((x.1 : ZMod 2), (y.1 : ZMod 2))
      let h : SmallGroup144Base36 := ⟨alpha144OneTwentySix q p₀, q⟩
      ⟨beta144OneTwentySix t h, t⟩ := rfl

@[simp, grind =]
lemma coordEquiv144OneTwentySix_symm_apply (g : SmallGroup144OneTwentySix) :
    coordEquiv144OneTwentySix.symm g =
      let t := Multiplicative.toAdd g.right
      let e₀ : Fin 2 := ⟨t.val % 2, Nat.mod_lt _ (by decide)⟩
      let e₁ : Fin 2 := ⟨t.val / 2, by have := t.val_lt; omega⟩
      let h : SmallGroup144Base36 := (beta144OneTwentySix g.right)⁻¹ g.left
      let pq := Multiplicative.toAdd h.right
      let p₀ := Multiplicative.toAdd ((alpha144OneTwentySix h.right)⁻¹ h.left)
      (e₀, e₁, ⟨pq.1.val, pq.1.val_lt⟩, ⟨pq.2.val, pq.2.val_lt⟩,
        ⟨p₀.1.val, p₀.1.val_lt⟩, ⟨p₀.2.val, p₀.2.val_lt⟩) := rfl

/-- The `52` 1-indexed GAP `Elements(SmallGroup(144, 126))` positions specifying a regular
`(144, 52, 16, 20)` partial difference set. -/
def pds144OneTwentySixIndices : List ℕ :=
  [2, 3, 5, 8, 9, 15, 16, 19, 21, 22, 23, 25, 29, 30, 31, 35, 39, 40, 44, 45, 47, 48, 51, 52, 53,
   54, 55, 56, 60, 67, 71, 74, 77, 86, 89, 90, 97, 98, 101, 103, 108, 111, 112, 118, 121, 127,
   128, 136, 139, 140, 142, 143]

/-- Every index in `pds144OneTwentySixIndices` lies in the valid 1-indexed range `1 … 144`. -/
theorem checkValidOneIndexed_pds144OneTwentySixIndices :
    checkValidOneIndexed 144 pds144OneTwentySixIndices = true := by
  decide

/-- Explicit `52`-element subset of `SmallGroup144OneTwentySix` corresponding to
`pds144OneTwentySixIndices` under GAP polycyclic `shortlex` indexing. -/
def pds144OneTwentySix : Finset SmallGroup144OneTwentySix :=
  (selectOneIndexed allCoord144OneTwentySix pds144OneTwentySixIndices).toFinset.map
    coordEquiv144OneTwentySix.toEmbedding

lemma pds144OneTwentySix_def :
    pds144OneTwentySix =
      (selectOneIndexed allCoord144OneTwentySix pds144OneTwentySixIndices).toFinset.map
        coordEquiv144OneTwentySix.toEmbedding := rfl

private def row144OneTwentySix (c : Coord144OneTwentySix) : Fin 12 :=
  let ⟨e₀, e₁, a, _, _, _⟩ := c
  ⟨4 * a.1 + 2 * e₀.1 + e₁.1, by omega⟩

private def col144OneTwentySix (c : Coord144OneTwentySix) : Fin 12 :=
  let ⟨_, _, _, b, x, y⟩ := c
  ⟨4 * b.1 + 2 * x.1 + y.1, by omega⟩

private lemma row_col_144OneTwentySix_injective :
    ∀ u v : Coord144OneTwentySix,
      row144OneTwentySix u = row144OneTwentySix v →
      col144OneTwentySix u = col144OneTwentySix v → u = v := by
  rintro ⟨e₀₁, e₁₁, a₁, b₁, x₁, y₁⟩ ⟨e₀₂, e₁₂, a₂, b₂, x₂, y₂⟩ hr hc
  have hr' : 4 * a₁.1 + 2 * e₀₁.1 + e₁₁.1 = 4 * a₂.1 + 2 * e₀₂.1 + e₁₂.1 :=
    Fin.ext_iff.mp hr
  have hc' : 4 * b₁.1 + 2 * x₁.1 + y₁.1 = 4 * b₂.1 + 2 * x₂.1 + y₂.1 :=
    Fin.ext_iff.mp hc
  ext <;> dsimp <;> omega

/-- `pds144OneTwentySix` is a regular `(144, 52, 16, 20)` partial difference set in
`SmallGroup144OneTwentySix`. -/
theorem isRegularMulPDS_pds144OneTwentySix :
    pds144OneTwentySix.IsRegularMulPDS 144 52 16 20 := by
  have hlen :
      (selectOneIndexed allCoord144OneTwentySix pds144OneTwentySixIndices).length = 52 :=
    checkLengthEq_eq_true_iff.mp (by decide)
  have hcert := isRegularMulPDS_of_checkCoordRegularPDS
    coordEquiv144OneTwentySix (0, 0, 0, 0, 0, 0)
    (fun x y ↦ coordEquiv144OneTwentySix.symm
      (coordEquiv144OneTwentySix x * coordEquiv144OneTwentySix y))
    (fun x ↦ coordEquiv144OneTwentySix.symm (coordEquiv144OneTwentySix x)⁻¹)
    12 12 row144OneTwentySix col144OneTwentySix allCoord144OneTwentySix
    (selectOneIndexed allCoord144OneTwentySix pds144OneTwentySixIndices)
    16 20 rfl
    (fun x y ↦ coordEquiv144OneTwentySix.apply_symm_apply _)
    (fun x ↦ coordEquiv144OneTwentySix.apply_symm_apply _)
    row_col_144OneTwentySix_injective (by decide)
  rwa [show 12 * 12 = 144 from rfl, hlen, ← pds144OneTwentySix_def] at hcert

/-- `pds144OneTwentySix` has cardinality `52`. -/
theorem card_pds144OneTwentySix : pds144OneTwentySix.card = 52 :=
  isRegularMulPDS_pds144OneTwentySix.isMulPartialDifferenceSet.card

/-- Local `DecidableEq` cache for `SmallGroup144OneTwentySix` avoiding typeclass depth overflow. -/
local instance instDecidableEqSmallGroup144OneTwentySix :
    DecidableEq SmallGroup144OneTwentySix :=
  inferInstance

/-- The multiplicative Cayley graph of `pds144OneTwentySix` on `SmallGroup144OneTwentySix` is
strongly regular with parameters `(144, 52, 16, 20)`. -/
theorem isSRGWith_mulCayley_pds144OneTwentySix :
    (SimpleGraph.mulCayley (pds144OneTwentySix : Set SmallGroup144OneTwentySix)).IsSRGWith
      144 52 16 20 := by
  exact isRegularMulPDS_pds144OneTwentySix.isSRGWith_mulCayley

/-- There exists a strongly regular graph with parameters `(144, 52, 16, 20)`. -/
theorem exists_srg_144_52_16_20 :
    ∃ (V : Type) (_ : Fintype V) (Γ : SimpleGraph V) (_ : DecidableRel Γ.Adj),
      Γ.IsSRGWith 144 52 16 20 :=
  ⟨SmallGroup144SixtyEight, inferInstance,
    SimpleGraph.mulCayley (pds144SixtyEight : Set SmallGroup144SixtyEight),
    inferInstance, isSRGWith_mulCayley_pds144SixtyEight⟩

end Papers.arxiv_2406_09550
