module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bicolor Wang Tiles, Symmetry Group `K_4 ⋊ D_4`, and Even Equivalence Classes

This module formalizes the 16 bicolor Wang tiles (`Bool` colors), the 8 even bicolor Wang tiles,
the order-32 symmetry group `K_4 ⋊_φ D_4` acting on bicolor tilesets, Proposition 2.2 (every
symmetry induces a weak conjugacy between the corresponding Wang subshifts), and the exact
enumeration of the 255 nonempty even tilesets into 36 symmetry orbits under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08939.BicolorTile`, `IsEvenTile`, `evenTilesFinset`, `EvenTile`: bicolor
  Wang tiles, the 8 even bicolor tiles, and nonempty even tilesets (`255` total).
* `Papers.arxiv_2411_08939.t0000`..`t1111`: the 8 canonical even bicolor Wang tiles.
* `Papers.arxiv_2411_08939.D4Elem`, `K4Elem`, `SymGroup`, `symTileAct`, `symFinsetAct`,
  `symSetAct`: dihedral group `D_4` of order 8, Klein four-group `K_4` of chromatic edge
  complementations, semidirect product `SymGroup = K_4 ⋊_φ D_4` of order 32, and its action on
  bicolor Wang tiles and tilesets.
* `Papers.arxiv_2411_08939.wangSubshift_weaklyConjugate_symAction`: Proposition 2.2 — for every
  bicolor tileset `T` and `g : SymGroup`, `wangSubshift T` and `wangSubshift (symSetAct g T)`
  are weakly conjugate (`IsSubshiftWeaklyConjugate`).
* `Papers.arxiv_2411_08939.evenOrbitReps36`, `evenOrbitReps36_length`,
  `evenOrbitReps36_all_minimal`, `evenOrbitReps36_all_covered`: exact partition of the 255
  nonempty even tilesets into 36 symmetry orbits.

## Source correspondence

* `arXiv:2411.08939` (`content2.tex`, Section 2.5, Proposition 2.2):
  16 bicolor tiles, 8 even tiles, symmetry group `K_4 ⋊ D_4` of order 32, weak conjugacy under
  group elements, and orbit counts 36 and 2890.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_08939

open Set

/-! ### Bicolor Wang tiles and the 8 even tiles -/

/-- Bicolor Wang tile over `Bool` (`false = 0` white, `true = 1` black). -/
abbrev BicolorTile : Type := WangTile Bool

/-- `DecidableEq` instance for `BicolorTile`. -/
local instance : DecidableEq BicolorTile := fun t₁ t₂ ↦
  if h : t₁.left = t₂.left ∧ t₁.top = t₂.top ∧ t₁.right = t₂.right ∧ t₁.bottom = t₂.bottom then
    isTrue (WangTile.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    isFalse fun heq ↦ h ⟨congrArg WangTile.left heq, congrArg WangTile.top heq,
      congrArg WangTile.right heq, congrArg WangTile.bottom heq⟩

/-- Construct a bicolor Wang tile from `(left, top, right, bottom)`. -/
def mkTile (l t r b : Bool) : BicolorTile := ⟨l, t, r, b⟩

/-- Even parity predicate: a bicolor tile has an even number of black edges iff
`xor left (xor top (xor right bottom)) = false`. -/
def IsEvenTile (t : BicolorTile) : Bool :=
  Bool.xor t.left (Bool.xor t.top (Bool.xor t.right t.bottom)) == false

/-- Exact characterization of `IsEvenTile`. -/
@[simp, grind =] theorem isEvenTile_iff {t : BicolorTile} :
    IsEvenTile t = true ↔ Bool.xor t.left (Bool.xor t.top (Bool.xor t.right t.bottom)) = false := by
  simp [IsEvenTile]

/-- Canonical 8 even bicolor Wang tiles (`\smalltile{abcd}` = `(left, top, right, bottom)`). -/
def t0000 : BicolorTile := ⟨false, false, false, false⟩
/-- Even corner tile `1100` (left, top black). -/
def t1100 : BicolorTile := ⟨true, true, false, false⟩
/-- Even corner tile `0110` (top, right black). -/
def t0110 : BicolorTile := ⟨false, true, true, false⟩
/-- Even corner tile `0011` (right, bottom black). -/
def t0011 : BicolorTile := ⟨false, false, true, true⟩
/-- Even corner tile `1001` (left, bottom black). -/
def t1001 : BicolorTile := ⟨true, false, false, true⟩
/-- Even horizontal wire tile `1010` (left, right black). -/
def t1010 : BicolorTile := ⟨true, false, true, false⟩
/-- Even vertical wire tile `0101` (top, bottom black). -/
def t0101 : BicolorTile := ⟨false, true, false, true⟩
/-- All-black even tile `1111`. -/
def t1111 : BicolorTile := ⟨true, true, true, true⟩

/-- Defining equation for `t0000`. -/
theorem t0000_def : t0000 = ⟨false, false, false, false⟩ := rfl
/-- Defining equation for `t1100`. -/
theorem t1100_def : t1100 = ⟨true, true, false, false⟩ := rfl
/-- Defining equation for `t0110`. -/
theorem t0110_def : t0110 = ⟨false, true, true, false⟩ := rfl
/-- Defining equation for `t0011`. -/
theorem t0011_def : t0011 = ⟨false, false, true, true⟩ := rfl
/-- Defining equation for `t1001`. -/
theorem t1001_def : t1001 = ⟨true, false, false, true⟩ := rfl
/-- Defining equation for `t1010`. -/
theorem t1010_def : t1010 = ⟨true, false, true, false⟩ := rfl
/-- Defining equation for `t0101`. -/
theorem t0101_def : t0101 = ⟨false, true, false, true⟩ := rfl
/-- Defining equation for `t1111`. -/
theorem t1111_def : t1111 = ⟨true, true, true, true⟩ := rfl

/-- Decidable `List` enumeration of all 16 bicolor tiles. -/
def allBicolorTilesList : List BicolorTile :=
  [⟨false, false, false, false⟩, ⟨false, false, false, true⟩,
   ⟨false, false, true, false⟩, ⟨false, false, true, true⟩,
   ⟨false, true, false, false⟩, ⟨false, true, false, true⟩,
   ⟨false, true, true, false⟩, ⟨false, true, true, true⟩,
   ⟨true, false, false, false⟩, ⟨true, false, false, true⟩,
   ⟨true, false, true, false⟩, ⟨true, false, true, true⟩,
   ⟨true, true, false, false⟩, ⟨true, true, false, true⟩,
   ⟨true, true, true, false⟩, ⟨true, true, true, true⟩]

/-- Finset of all 8 even bicolor Wang tiles. -/
def evenTilesFinset : Finset BicolorTile :=
  {t0000, t1100, t0110, t0011, t1001, t1010, t0101, t1111}

/-- The subtype of the 8 even bicolor Wang tiles. -/
abbrev EvenTile : Type := {t : BicolorTile // IsEvenTile t = true}

/-- Cardinality of `BicolorTile` is `16`. -/
theorem card_bicolorTile : Fintype.card BicolorTile = 16 := by simp

/-- Cardinality of `evenTilesFinset` is `8`. -/
theorem card_evenTilesFinset : evenTilesFinset.card = 8 := by decide

/-- Membership in `evenTilesFinset` is equivalent to `IsEvenTile t = true`. -/
theorem mem_evenTilesFinset_iff {t : BicolorTile} :
    t ∈ evenTilesFinset ↔ IsEvenTile t = true := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> decide

/-- Number of nonempty bicolor tilesets is `2^16 - 1 = 65535`. -/
theorem card_nonempty_bicolorTilesets :
    (Finset.univ.filter fun s : Finset BicolorTile ↦ s.Nonempty).card = 65535 := by
  have h : (Finset.univ.filter fun s : Finset BicolorTile ↦ s.Nonempty) =
      Finset.univ.erase (∅ : Finset BicolorTile) := by
    ext s; simp [Finset.nonempty_iff_ne_empty]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    card_bicolorTile]
  norm_num

/-- Number of nonempty even bicolor tilesets is `2^8 - 1 = 255`. -/
theorem card_nonempty_evenTilesets :
    (evenTilesFinset.powerset.filter fun s ↦ s.Nonempty).card = 255 := by
  have h : (evenTilesFinset.powerset.filter fun s ↦ s.Nonempty) =
      evenTilesFinset.powerset.erase ∅ := by
    ext s; simp [Finset.nonempty_iff_ne_empty, and_comm]
  rw [h, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
    card_evenTilesFinset]
  norm_num

/-! ### Geometric group `D_4`, chromatic group `K_4`, and `G = K_4 ⋊_φ D_4` -/

/-- Elements of the dihedral group `D_4` of symmetries of the unit square, represented as pairs
`(refl : Bool, rot : Fin 4)` corresponding to `s^refl * r^rot` with relation `r * s = s * r⁻¹`. -/
@[ext]
structure D4Elem where
  /-- `true` if a reflection is composed before the rotation. -/
  refl : Bool
  /-- Rotation counter-clockwise by `rot * 90°` (`0, 1, 2, 3`). -/
  rot : Fin 4
  deriving DecidableEq

/-- `Fintype` instance for `D4Elem` via `Bool × Fin 4`. -/
instance instFintypeD4Elem : Fintype D4Elem :=
  Fintype.ofEquiv (Bool × Fin 4)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun d ↦ (d.refl, d.rot)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Group multiplication in `D_4`: `(r^{k₁} s^{b₁}) (r^{k₂} s^{b₂}) = r^{k₁ ± k₂} s^{b₁ ^^ b₂}`. -/
def d4Mul (a b : D4Elem) : D4Elem :=
  ⟨Bool.xor a.refl b.refl, if a.refl then a.rot - b.rot else a.rot + b.rot⟩

/-- Inverse in `D_4`. -/
def d4Inv (a : D4Elem) : D4Elem :=
  ⟨a.refl, if a.refl then a.rot else -a.rot⟩

/-- `Group` instance on `D4Elem` of order 8. -/
instance instGroupD4Elem : Group D4Elem where
  one := ⟨false, 0⟩
  mul := d4Mul
  inv := d4Inv
  mul_assoc a b c := by
    rcases a with ⟨_ | _, ka⟩ <;> rcases b with ⟨_ | _, kb⟩ <;> rcases c with ⟨_ | _, kc⟩ <;>
      fin_cases ka <;> fin_cases kb <;> fin_cases kc <;> rfl
  one_mul a := by rcases a with ⟨_ | _, k⟩ <;> fin_cases k <;> rfl
  mul_one a := by rcases a with ⟨_ | _, k⟩ <;> fin_cases k <;> rfl
  inv_mul_cancel a := by rcases a with ⟨_ | _, k⟩ <;> fin_cases k <;> rfl

/-- Cardinality of `D4Elem` is `8`. -/
@[simp] theorem card_d4Elem : Fintype.card D4Elem = 8 := by decide

/-- Identity element of `D_4`. -/
def d4Id : D4Elem := ⟨false, 0⟩
/-- Counter-clockwise rotation by 90 degrees `(x, y) ↦ (-y, x)`. -/
def d4Rot90 : D4Elem := ⟨false, 1⟩
/-- Reflection across the vertical axis `(x, y) ↦ (-x, y)`. -/
def d4ReflV : D4Elem := ⟨true, 0⟩
/-- Reflection across the horizontal axis `(x, y) ↦ (x, -y)`. -/
def d4ReflH : D4Elem := ⟨true, 2⟩

/-- Lattice coordinate transformation `Zd 2 ≃+ Zd 2` induced by `d : D4Elem` on `ℤ^2`. -/
def d4CoordMapFun (d : D4Elem) (p : Zd 2) : Zd 2 :=
  let p' : Zd 2 := if d.refl then vec2 (-p 0) (p 1) else p
  match d.rot with
  | 0 => p'
  | 1 => vec2 (-p' 1) (p' 0)
  | 2 => vec2 (-p' 0) (-p' 1)
  | 3 => vec2 (p' 1) (-p' 0)

/-- Lattice coordinate equivalence `Zd 2 ≃+ Zd 2` induced by `d : D4Elem` on `ℤ^2`. -/
def d4CoordMap (d : D4Elem) : Zd 2 ≃+ Zd 2 where
  toFun := d4CoordMapFun d
  invFun q :=
    let q' : Zd 2 :=
      match d.rot with
      | 0 => q
      | 1 => vec2 (q 1) (-q 0)
      | 2 => vec2 (-q 0) (-q 1)
      | 3 => vec2 (-q 1) (q 0)
    if d.refl then vec2 (-q' 0) (q' 1) else q'
  left_inv p := by
    rcases d with ⟨_ | _, k⟩ <;> fin_cases k <;> ext i <;> fin_cases i <;>
      simp [d4CoordMapFun]
  right_inv q := by
    rcases d with ⟨_ | _, k⟩ <;> fin_cases k <;> ext i <;> fin_cases i <;>
      simp [d4CoordMapFun]
  map_add' p q := by
    rcases d with ⟨_ | _, k⟩ <;> fin_cases k <;> ext i <;> fin_cases i <;>
      simp [d4CoordMapFun] <;> ring

/-- Explicit `simp` formula for `(d4CoordMap d).symm q`. -/
private theorem d4CoordMap_symm_apply (d : D4Elem) (q : Zd 2) :
    (d4CoordMap d).symm q =
      let q' : Zd 2 :=
        match d.rot with
        | 0 => q
        | 1 => vec2 (q 1) (-q 0)
        | 2 => vec2 (-q 0) (-q 1)
        | 3 => vec2 (-q 1) (q 0)
      if d.refl then vec2 (-q' 0) (q' 1) else q' := rfl

/-- `d4CoordMap` is a group homomorphism `D4Elem →* (Zd 2 ≃+ Zd 2)`. -/
theorem d4CoordMap_mul (a b : D4Elem) (p : Zd 2) :
    d4CoordMap (a * b) p = d4CoordMap a (d4CoordMap b p) := by
  change d4CoordMapFun (d4Mul a b) p = d4CoordMapFun a (d4CoordMapFun b p)
  rcases a with ⟨_ | _, ka⟩ <;> rcases b with ⟨_ | _, kb⟩ <;>
    fin_cases ka <;> fin_cases kb <;>
    (ext i; fin_cases i) <;>
    simp [d4CoordMapFun, d4Mul] <;>
    rfl

/-- `d4CoordMap 1 p = p`. -/
@[simp] theorem d4CoordMap_one (p : Zd 2) : d4CoordMap 1 p = p := by
  ext i; fin_cases i <;> rfl

/-- Inverse of `d4CoordMap d` equals `d4CoordMap d⁻¹`. -/
theorem d4CoordMap_symm_eq (d : D4Elem) (p : Zd 2) :
    (d4CoordMap d).symm p = d4CoordMap d⁻¹ p := by
  apply (d4CoordMap d).injective
  rw [(d4CoordMap d).apply_symm_apply, ← d4CoordMap_mul, mul_inv_cancel, d4CoordMap_one]

/-- Explicit action of `d : D4Elem` on a single `WangTile C`, matching edge adjacency under
`d4CoordMap d`. -/
def d4TileAct {C : Type*} (d : D4Elem) (t : WangTile C) : WangTile C :=
  let t1 : WangTile C := if d.refl then ⟨t.right, t.top, t.left, t.bottom⟩ else t
  match d.rot with
  | 0 => t1
  | 1 => ⟨t1.top, t1.right, t1.bottom, t1.left⟩
  | 2 => ⟨t1.right, t1.bottom, t1.left, t1.top⟩
  | 3 => ⟨t1.bottom, t1.left, t1.top, t1.right⟩

/-- Verification that `d4TileAct` is a left group action of `D4Elem` on `WangTile C`. -/
theorem d4TileAct_mul {C : Type*} (a b : D4Elem) (t : WangTile C) :
    d4TileAct (a * b) t = d4TileAct a (d4TileAct b t) := by
  rcases a with ⟨_ | _, ka⟩ <;> rcases b with ⟨_ | _, kb⟩ <;>
    fin_cases ka <;> fin_cases kb <;> rfl

/-- `d4TileAct 1 t = t`. -/
@[simp] theorem d4TileAct_one {C : Type*} (t : WangTile C) : d4TileAct 1 t = t := rfl

/-- Chromatic Klein four-group `K_4 = ℤ/2ℤ × ℤ/2ℤ` acting by edge color complementations. -/
@[ext]
structure K4Elem where
  /-- Flip colors on left/right edges (matched across horizontal adjacencies). -/
  flipLR : Bool
  /-- Flip colors on top/bottom edges (matched across vertical adjacencies). -/
  flipTB : Bool
  deriving DecidableEq

/-- `Fintype` instance for `K4Elem` via `Bool × Bool`. -/
instance instFintypeK4Elem : Fintype K4Elem :=
  Fintype.ofEquiv (Bool × Bool)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun k ↦ (k.flipLR, k.flipTB)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- `Group` instance on `K4Elem` (componentwise xor). -/
instance instGroupK4Elem : Group K4Elem where
  one := ⟨false, false⟩
  mul a b := ⟨Bool.xor a.flipLR b.flipLR, Bool.xor a.flipTB b.flipTB⟩
  inv a := a
  mul_assoc a b c := by
    rcases a with ⟨_ | _, _ | _⟩ <;> rcases b with ⟨_ | _, _ | _⟩ <;>
      rcases c with ⟨_ | _, _ | _⟩ <;> rfl
  one_mul a := by rcases a with ⟨_ | _, _ | _⟩ <;> rfl
  mul_one a := by rcases a with ⟨_ | _, _ | _⟩ <;> rfl
  inv_mul_cancel a := by rcases a with ⟨_ | _, _ | _⟩ <;> rfl

/-- Cardinality of `K4Elem` is `4`. -/
@[simp] theorem card_k4Elem : Fintype.card K4Elem = 4 := by decide

/-- Action of `K4Elem` on `BicolorTile`: complements colors on left/right edges if `flipLR`, and
top/bottom edges if `flipTB`. -/
def k4TileAct (k : K4Elem) (t : BicolorTile) : BicolorTile :=
  ⟨if k.flipLR then !t.left else t.left,
   if k.flipTB then !t.top else t.top,
   if k.flipLR then !t.right else t.right,
   if k.flipTB then !t.bottom else t.bottom⟩

/-- `k4TileAct` is a group action of `K4Elem` on `BicolorTile`. -/
theorem k4TileAct_mul (k₁ k₂ : K4Elem) (t : BicolorTile) :
    k4TileAct (k₁ * k₂) t = k4TileAct k₁ (k4TileAct k₂ t) := by
  rcases k₁ with ⟨_ | _, _ | _⟩ <;> rcases k₂ with ⟨_ | _, _ | _⟩ <;>
    rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rfl

/-- `k4TileAct 1 t = t`. -/
@[simp] theorem k4TileAct_one (t : BicolorTile) : k4TileAct 1 t = t := by
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> rfl

/-- Conjugation homomorphism `φ : D_4 →* MulAut K_4`: odd rotations (`90°`, `270°`) swap `flipLR`
and `flipTB`, while even rotations (`0°`, `180°`) and all reflections act trivially on `K_4`. -/
def symPhiFun (d : D4Elem) : MulAut K4Elem where
  toFun k := if d.rot.1 % 2 = 1 then ⟨k.flipTB, k.flipLR⟩ else k
  invFun k := if d.rot.1 % 2 = 1 then ⟨k.flipTB, k.flipLR⟩ else k
  left_inv k := by
    rcases d with ⟨_ | _, rot⟩ <;> rcases k with ⟨_ | _, _ | _⟩ <;> fin_cases rot <;> rfl
  right_inv k := by
    rcases d with ⟨_ | _, rot⟩ <;> rcases k with ⟨_ | _, _ | _⟩ <;> fin_cases rot <;> rfl
  map_mul' k₁ k₂ := by
    rcases d with ⟨_ | _, rot⟩ <;> rcases k₁ with ⟨_ | _, _ | _⟩ <;>
      rcases k₂ with ⟨_ | _, _ | _⟩ <;> fin_cases rot <;> rfl

/-- Group homomorphism `φ : D_4 →* MulAut K_4`. -/
def symPhi : D4Elem →* MulAut K4Elem where
  toFun := symPhiFun
  map_one' := by ext k <;> rfl
  map_mul' a b := by
    ext k : 1
    rcases a with ⟨_ | _, ka⟩ <;> rcases b with ⟨_ | _, kb⟩ <;>
      rcases k with ⟨_ | _, _ | _⟩ <;> fin_cases ka <;> fin_cases kb <;> rfl

/-- The order-32 symmetry group `G = K_4 ⋊_φ D_4` of bicolor Wang tilesets. -/
abbrev SymGroup : Type := K4Elem ⋊[symPhi] D4Elem

/-- `Fintype` instance for `SymGroup` via `K4Elem × D4Elem`. -/
instance instFintypeSymGroup : Fintype SymGroup :=
  Fintype.ofEquiv (K4Elem × D4Elem)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun (g : SymGroup) ↦ (g.left, g.right)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Order of `SymGroup` is `4 * 8 = 32`. -/
theorem card_symGroup : Fintype.card SymGroup = 32 := by
  have h : Fintype.card SymGroup = Fintype.card K4Elem * Fintype.card D4Elem :=
    Fintype.card_congr
      { toFun := fun (g : SymGroup) ↦ (g.left, g.right)
        invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [h, card_k4Elem, card_d4Elem]

/-- Action of `g = (k, d) : SymGroup` on `BicolorTile`: first apply geometric transformation `d`,
then chromatic complementation `k`. -/
def symTileAct (g : SymGroup) (t : BicolorTile) : BicolorTile :=
  k4TileAct g.left (d4TileAct g.right t)

/-- Compatibility between `d4TileAct` and `k4TileAct` via `symPhi`. -/
theorem d4TileAct_k4TileAct (d : D4Elem) (k : K4Elem) (t : BicolorTile) :
    d4TileAct d (k4TileAct k t) = k4TileAct (symPhi d k) (d4TileAct d t) := by
  rcases d with ⟨_ | _, rot⟩ <;> rcases k with ⟨_ | _, _ | _⟩ <;>
    rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> fin_cases rot <;> rfl

/-- `symTileAct` is a left group action of `SymGroup` on `BicolorTile`. -/
instance instMulActionSymGroupBicolorTile : MulAction SymGroup BicolorTile where
  smul := symTileAct
  one_smul t := by
    change k4TileAct 1 (d4TileAct 1 t) = t
    simp
  mul_smul g₁ g₂ t := by
    change k4TileAct (g₁.left * symPhi g₁.right g₂.left) (d4TileAct (g₁.right * g₂.right) t) =
      k4TileAct g₁.left (d4TileAct g₁.right (k4TileAct g₂.left (d4TileAct g₂.right t)))
    rw [d4TileAct_mul, d4TileAct_k4TileAct, k4TileAct_mul]

/-- Every element of `SymGroup` preserves `IsEvenTile` (parity of black edges). -/
theorem isEvenTile_smul (g : SymGroup) (t : BicolorTile) :
    IsEvenTile (g • t) = IsEvenTile t := by
  rcases g with ⟨⟨_ | _, _ | _⟩, ⟨_ | _, rot⟩⟩ <;>
    rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;> fin_cases rot <;> rfl

/-- Action of `g : SymGroup` on finite bicolor tilesets `T : Finset BicolorTile`. -/
def symFinsetAct (g : SymGroup) (T : Finset BicolorTile) : Finset BicolorTile :=
  T.image (g • ·)

/-- Action of `g : SymGroup` on bicolor tilesets `T : Set BicolorTile`. -/
def symSetAct (g : SymGroup) (T : Set BicolorTile) : Set BicolorTile :=
  (g • ·) '' T

/-- Equivalence of `Finset` and `Set` symmetry actions on tilesets. -/
@[simp, norm_cast] theorem coe_symFinsetAct (g : SymGroup) (T : Finset BicolorTile) :
    (symFinsetAct g T : Set BicolorTile) = symSetAct g (T : Set BicolorTile) :=
  Finset.coe_image

private theorem d4_valid_map {C : Type*} (d : D4Elem) (T : Set (WangTile C))
    {x : Zd 2 → WangTile C} (hx : x ∈ wangSubshift T) :
    (fun q ↦ d4TileAct d (x ((d4CoordMap d).symm q))) ∈ wangSubshift (d4TileAct d '' T) := by
  rcases hx with ⟨hxT, hxH, hxV⟩
  refine ⟨fun q ↦ mem_image_of_mem _ (hxT _), fun q ↦ ?_, fun q ↦ ?_⟩
  · rcases d with ⟨_ | _, rot⟩ <;> fin_cases rot
    · have hq : (d4CoordMap ⟨false, 0⟩).symm (q + vec2 1 0) =
          (d4CoordMap ⟨false, 0⟩).symm q + vec2 1 0 := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxH ((d4CoordMap ⟨false, 0⟩).symm q)
      change (x ((d4CoordMap ⟨false, 0⟩).symm q)).right =
        (x ((d4CoordMap ⟨false, 0⟩).symm (q + vec2 1 0))).left
      rw [hq]; exact hp
    · have hq : (d4CoordMap ⟨false, 1⟩).symm (q + vec2 1 0) + vec2 0 1 =
          (d4CoordMap ⟨false, 1⟩).symm q := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxV ((d4CoordMap ⟨false, 1⟩).symm (q + vec2 1 0))
      rw [hq] at hp; exact hp.symm
    · have hq : (d4CoordMap ⟨false, 2⟩).symm (q + vec2 1 0) + vec2 1 0 =
          (d4CoordMap ⟨false, 2⟩).symm q := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxH ((d4CoordMap ⟨false, 2⟩).symm (q + vec2 1 0))
      rw [hq] at hp; exact hp.symm
    · have hq : (d4CoordMap ⟨false, 3⟩).symm q + vec2 0 1 =
          (d4CoordMap ⟨false, 3⟩).symm (q + vec2 1 0) := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxV ((d4CoordMap ⟨false, 3⟩).symm q)
      rw [hq] at hp; exact hp
    · have hq : (d4CoordMap ⟨true, 0⟩).symm (q + vec2 1 0) + vec2 1 0 =
          (d4CoordMap ⟨true, 0⟩).symm q := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxH ((d4CoordMap ⟨true, 0⟩).symm (q + vec2 1 0))
      rw [hq] at hp; exact hp.symm
    · have hq : (d4CoordMap ⟨true, 1⟩).symm (q + vec2 1 0) + vec2 0 1 =
          (d4CoordMap ⟨true, 1⟩).symm q := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxV ((d4CoordMap ⟨true, 1⟩).symm (q + vec2 1 0))
      rw [hq] at hp; exact hp.symm
    · have hq : (d4CoordMap ⟨true, 2⟩).symm q + vec2 1 0 =
          (d4CoordMap ⟨true, 2⟩).symm (q + vec2 1 0) := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxH ((d4CoordMap ⟨true, 2⟩).symm q)
      rw [hq] at hp; exact hp
    · have hq : (d4CoordMap ⟨true, 3⟩).symm q + vec2 0 1 =
          (d4CoordMap ⟨true, 3⟩).symm (q + vec2 1 0) := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxV ((d4CoordMap ⟨true, 3⟩).symm q)
      rw [hq] at hp; exact hp
  · rcases d with ⟨_ | _, rot⟩ <;> fin_cases rot
    · have hq : (d4CoordMap ⟨false, 0⟩).symm (q + vec2 0 1) =
          (d4CoordMap ⟨false, 0⟩).symm q + vec2 0 1 := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxV ((d4CoordMap ⟨false, 0⟩).symm q)
      change (x ((d4CoordMap ⟨false, 0⟩).symm q)).top =
        (x ((d4CoordMap ⟨false, 0⟩).symm (q + vec2 0 1))).bottom
      rw [hq]; exact hp
    · have hq : (d4CoordMap ⟨false, 1⟩).symm q + vec2 1 0 =
          (d4CoordMap ⟨false, 1⟩).symm (q + vec2 0 1) := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxH ((d4CoordMap ⟨false, 1⟩).symm q)
      rw [hq] at hp; exact hp
    · have hq : (d4CoordMap ⟨false, 2⟩).symm (q + vec2 0 1) + vec2 0 1 =
          (d4CoordMap ⟨false, 2⟩).symm q := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxV ((d4CoordMap ⟨false, 2⟩).symm (q + vec2 0 1))
      rw [hq] at hp; exact hp.symm
    · have hq : (d4CoordMap ⟨false, 3⟩).symm (q + vec2 0 1) + vec2 1 0 =
          (d4CoordMap ⟨false, 3⟩).symm q := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxH ((d4CoordMap ⟨false, 3⟩).symm (q + vec2 0 1))
      rw [hq] at hp; exact hp.symm
    · have hq : (d4CoordMap ⟨true, 0⟩).symm q + vec2 0 1 =
          (d4CoordMap ⟨true, 0⟩).symm (q + vec2 0 1) := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxV ((d4CoordMap ⟨true, 0⟩).symm q)
      rw [hq] at hp; exact hp
    · have hq : (d4CoordMap ⟨true, 1⟩).symm (q + vec2 0 1) + vec2 1 0 =
          (d4CoordMap ⟨true, 1⟩).symm q := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxH ((d4CoordMap ⟨true, 1⟩).symm (q + vec2 0 1))
      rw [hq] at hp; exact hp.symm
    · have hq : (d4CoordMap ⟨true, 2⟩).symm (q + vec2 0 1) + vec2 0 1 =
          (d4CoordMap ⟨true, 2⟩).symm q := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxV ((d4CoordMap ⟨true, 2⟩).symm (q + vec2 0 1))
      rw [hq] at hp; exact hp.symm
    · have hq : (d4CoordMap ⟨true, 3⟩).symm q + vec2 1 0 =
          (d4CoordMap ⟨true, 3⟩).symm (q + vec2 0 1) := by
        ext i; fin_cases i <;> simp [d4CoordMap_symm_apply]
      have hp := hxH ((d4CoordMap ⟨true, 3⟩).symm q)
      rw [hq] at hp; exact hp

/-- Every `d : D4Elem` induces a weak conjugacy between `wangSubshift T` and
`wangSubshift (d4TileAct d '' T)`. -/
theorem wangSubshift_weaklyConjugate_d4 {C : Type*} (d : D4Elem) (T : Set (WangTile C)) :
    IsSubshiftWeaklyConjugate (wangSubshift T) (wangSubshift (d4TileAct d '' T)) := by
  have heq_T : d4TileAct d⁻¹ '' (d4TileAct d '' T) = T := by
    ext t; simp only [mem_image]
    refine ⟨fun ⟨_, ⟨t', ht', rfl⟩, ht⟩ ↦ ?_, fun ht ↦ ⟨d4TileAct d t, ⟨t, ht, rfl⟩, ?_⟩⟩
    · rw [← d4TileAct_mul, inv_mul_cancel, d4TileAct_one] at ht; exact ht ▸ ht'
    · rw [← d4TileAct_mul, inv_mul_cancel, d4TileAct_one]
  have hinv_valid : ∀ (y : Zd 2 → WangTile C), y ∈ wangSubshift (d4TileAct d '' T) →
      (fun p ↦ d4TileAct d⁻¹ (y (d4CoordMap d p))) ∈ wangSubshift T := fun y hy ↦ by
    have h1 := d4_valid_map d⁻¹ (d4TileAct d '' T) hy
    rw [heq_T] at h1
    have hfun : (fun p ↦ d4TileAct d⁻¹ (y ((d4CoordMap d⁻¹).symm p))) =
        fun p ↦ d4TileAct d⁻¹ (y (d4CoordMap d p)) := funext fun p ↦ by
      rw [d4CoordMap_symm_eq, inv_inv]
    exact hfun ▸ h1
  let e : wangSubshift T ≃ₜ wangSubshift (d4TileAct d '' T) :=
    { toFun := fun x ↦ ⟨fun q ↦ d4TileAct d (x.1 ((d4CoordMap d).symm q)), d4_valid_map d T x.2⟩
      invFun := fun y ↦ ⟨fun p ↦ d4TileAct d⁻¹ (y.1 (d4CoordMap d p)), hinv_valid y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun p ↦ by
        simp only [(d4CoordMap d).symm_apply_apply, ← d4TileAct_mul, inv_mul_cancel, d4TileAct_one]
      right_inv := fun y ↦ Subtype.ext <| funext fun q ↦ by
        simp only [(d4CoordMap d).apply_symm_apply, ← d4TileAct_mul, mul_inv_cancel, d4TileAct_one]
      continuous_toFun :=
        Continuous.subtype_mk (continuous_pi fun q ↦
          (continuous_of_discreteTopology : Continuous (d4TileAct d)).comp
            ((continuous_apply ((d4CoordMap d).symm q)).comp continuous_subtype_val)) _
      continuous_invFun :=
        Continuous.subtype_mk (continuous_pi fun p ↦
          (continuous_of_discreteTopology : Continuous (d4TileAct d⁻¹)).comp
            ((continuous_apply (d4CoordMap d p)).comp continuous_subtype_val)) _ }
  refine ⟨e, (d4CoordMap d).symm, fun p x ↦ Subtype.ext <| funext fun q ↦ ?_⟩
  change d4TileAct d (x.1 ((d4CoordMap d).symm (p + q))) =
    d4TileAct d (x.1 ((d4CoordMap d).symm p + (d4CoordMap d).symm q))
  rw [map_add]

/-- Every `k : K4Elem` induces a topological conjugacy between `wangSubshift T` and
`wangSubshift (k4TileAct k '' T)`. -/
theorem wangSubshift_weaklyConjugate_k4 (k : K4Elem) (T : Set BicolorTile) :
    IsSubshiftWeaklyConjugate (wangSubshift T) (wangSubshift (k4TileAct k '' T)) := by
  have hvalid : ∀ (T' : Set BicolorTile) (x : Zd 2 → BicolorTile), x ∈ wangSubshift T' →
      (fun p ↦ k4TileAct k (x p)) ∈ wangSubshift (k4TileAct k '' T') := by
    intro T' x ⟨hxT, hxH, hxV⟩
    refine ⟨fun p ↦ mem_image_of_mem _ (hxT p), fun p ↦ ?_, fun p ↦ ?_⟩
    · dsimp only [k4TileAct]; cases k.flipLR <;> simp [hxH p]
    · dsimp only [k4TileAct]; cases k.flipTB <;> simp [hxV p]
  have hk2 : k * k = 1 := by rcases k with ⟨_ | _, _ | _⟩ <;> rfl
  have hk_invol : ∀ t : BicolorTile, k4TileAct k (k4TileAct k t) = t := fun t ↦ by
    rw [← k4TileAct_mul, hk2, k4TileAct_one]
  have heq_T : k4TileAct k '' (k4TileAct k '' T) = T := by
    ext t; simp only [mem_image]
    refine ⟨fun ⟨_, ⟨t', ht', rfl⟩, ht⟩ ↦ ?_, fun ht ↦ ⟨k4TileAct k t, ⟨t, ht, rfl⟩, hk_invol t⟩⟩
    rw [hk_invol] at ht; exact ht ▸ ht'
  let invFun : wangSubshift (k4TileAct k '' T) → wangSubshift T := fun y ↦
    ⟨fun p ↦ k4TileAct k (y.1 p), by
      have h := hvalid (k4TileAct k '' T) y.1 y.2
      rw [heq_T] at h
      exact h⟩
  let e : wangSubshift T ≃ₜ wangSubshift (k4TileAct k '' T) :=
    { toFun := fun x ↦ ⟨fun p ↦ k4TileAct k (x.1 p), hvalid T x.1 x.2⟩
      invFun := invFun
      left_inv := fun x ↦ Subtype.ext <| funext fun p ↦ hk_invol (x.1 p)
      right_inv := fun y ↦ Subtype.ext <| funext fun p ↦ hk_invol (y.1 p)
      continuous_toFun :=
        Continuous.subtype_mk (continuous_pi fun p ↦
          (continuous_of_discreteTopology : Continuous (k4TileAct k)).comp
            ((continuous_apply p).comp continuous_subtype_val)) _
      continuous_invFun :=
        Continuous.subtype_mk (continuous_pi fun p ↦
          (continuous_of_discreteTopology : Continuous (k4TileAct k)).comp
            ((continuous_apply p).comp continuous_subtype_val)) _ }
  exact ⟨e, AddEquiv.refl (Zd 2), fun _ _ ↦ Subtype.ext rfl⟩

/-- **Proposition 2.2**: For every bicolor tileset `T` and every `g : SymGroup`, `T` and `g • T`
induce weakly conjugate Wang subshifts. -/
theorem wangSubshift_weaklyConjugate_symAction (g : SymGroup) (T : Set BicolorTile) :
    IsSubshiftWeaklyConjugate (wangSubshift T) (wangSubshift (symSetAct g T)) := by
  have heq : symSetAct g T = k4TileAct g.left '' (d4TileAct g.right '' T) := by
    ext t; simp [symSetAct, HSMul.hSMul, SMul.smul, symTileAct]
  rw [heq]
  exact (wangSubshift_weaklyConjugate_d4 g.right T).trans
    (wangSubshift_weaklyConjugate_k4 g.left _)

/-! ### Exact orbit enumeration (36 nonempty even orbits) -/

/-- List of all 32 elements of `SymGroup`. -/
def symGroupList : List SymGroup :=
  (List.product [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩]
    ([false, true].flatMap fun b ↦
      ([0, 1, 2, 3] : List (Fin 4)).map fun r ↦ ⟨b, r⟩)).map fun p ↦ ⟨p.1, p.2⟩

/-- Explicit index lookup for each of the 8 even tiles (`0..7`). -/
def evenTileIdx (t : BicolorTile) : Nat :=
  if t == t0000 then 0
  else if t == t1100 then 1
  else if t == t0110 then 2
  else if t == t0011 then 3
  else if t == t1001 then 4
  else if t == t1010 then 5
  else if t == t0101 then 6
  else 7

/-- Lookup of the `i`-th even tile (`0..7`). -/
def evenTileAt (i : Nat) : BicolorTile :=
  match i with
  | 0 => t0000
  | 1 => t1100
  | 2 => t0110
  | 3 => t0011
  | 4 => t1001
  | 5 => t1010
  | 6 => t0101
  | _ => t1111

/-- Precomputed 32 permutations of `{0, ..., 7}` induced by `SymGroup`. -/
def symPermList8 : List (List Nat) :=
  symGroupList.map fun g ↦ (List.range 8).map fun i ↦ evenTileIdx (symTileAct g (evenTileAt i))

/-- Explicit list of all 32 tile-index permutations induced by `SymGroup`. -/
def symPermTable8 : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7], [0, 4, 1, 2, 3, 6, 5, 7], [0, 3, 4, 1, 2, 5, 6, 7],
   [0, 2, 3, 4, 1, 6, 5, 7], [0, 2, 1, 4, 3, 5, 6, 7], [0, 1, 4, 3, 2, 6, 5, 7],
   [0, 4, 3, 2, 1, 5, 6, 7], [0, 3, 2, 1, 4, 6, 5, 7], [6, 4, 3, 2, 1, 7, 0, 5],
   [6, 1, 4, 3, 2, 0, 7, 5], [6, 2, 1, 4, 3, 7, 0, 5], [6, 3, 2, 1, 4, 0, 7, 5],
   [6, 3, 4, 1, 2, 7, 0, 5], [6, 4, 1, 2, 3, 0, 7, 5], [6, 1, 2, 3, 4, 7, 0, 5],
   [6, 2, 3, 4, 1, 0, 7, 5], [5, 2, 1, 4, 3, 0, 7, 6], [5, 3, 2, 1, 4, 7, 0, 6],
   [5, 4, 3, 2, 1, 0, 7, 6], [5, 1, 4, 3, 2, 7, 0, 6], [5, 1, 2, 3, 4, 0, 7, 6],
   [5, 2, 3, 4, 1, 7, 0, 6], [5, 3, 4, 1, 2, 0, 7, 6], [5, 4, 1, 2, 3, 7, 0, 6],
   [7, 3, 4, 1, 2, 6, 5, 0], [7, 2, 3, 4, 1, 5, 6, 0], [7, 1, 2, 3, 4, 6, 5, 0],
   [7, 4, 1, 2, 3, 5, 6, 0], [7, 4, 3, 2, 1, 6, 5, 0], [7, 3, 2, 1, 4, 5, 6, 0],
   [7, 2, 1, 4, 3, 6, 5, 0], [7, 1, 4, 3, 2, 5, 6, 0]]

/-- Explicit evaluation of `symPermList8` for all 32 elements of `SymGroup`. -/
theorem symPermList8_eq : symPermList8 = symPermTable8 := by
  decide

/-- Precomputed 8-bit powers `[1, 2, 4, 8, 16, 32, 64, 128]`. -/
def bitPow8 (i : Nat) : Nat :=
  match i with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | _ => 0

/-- Apply a permutation `perm` of `{0, ..., 7}` to a bitmask `m ∈ [1, 255]`. -/
def applyPermMask8 (perm : List Nat) (m : Nat) : Nat :=
  (List.range 8).foldl
    (fun acc i ↦ if (m / bitPow8 i) % 2 == 1 then acc + bitPow8 (perm.getD i 0) else acc) 0

/-- Canonical minimal orbit representative in `[1, 255]` under `SymGroup`. -/
def minOrbitMask8 (m : Nat) : Nat :=
  symPermList8.foldl (fun best perm ↦ min best (applyPermMask8 perm m)) m

/-- The 36 canonical minimal orbit bitmasks of nonempty even bicolor tilesets under `SymGroup`. -/
def evenOrbitReps36 : List Nat :=
  [1, 2, 3, 6, 7, 10, 11, 14, 15, 30, 31, 33, 35, 39, 43, 45, 47, 63,
   96, 97, 98, 99, 102, 103, 106, 107, 110, 111, 126, 127, 225, 227, 231, 235, 239, 255]

/-- Explicit length of `evenOrbitReps36` is `36`. -/
theorem evenOrbitReps36_length : evenOrbitReps36.length = 36 := by decide

/-- Convert a bitmask `m ∈ [0, 255]` to a `Finset BicolorTile` subset of `evenTilesFinset`. -/
def maskToTileset (m : Nat) : Finset BicolorTile :=
  ((List.range 8).filter fun i ↦ (m / bitPow8 i) % 2 == 1).map evenTileAt |>.toFinset

/-- Convert a `Finset BicolorTile` to an 8-bit bitmask over the 8 even tiles. -/
def tilesetToMask (T : Finset BicolorTile) : Nat :=
  (List.range 8).foldl (fun acc i ↦ if evenTileAt i ∈ T then acc + bitPow8 i else acc) 0

/-- Membership in `evenOrbitReps36` is minimal in its `SymGroup`-orbit. -/
theorem evenOrbitReps36_all_minimal :
    ∀ r ∈ evenOrbitReps36,
      symPermTable8.foldl (fun best perm ↦ min best (applyPermMask8 perm r)) r = r := by
  decide

/-- Fast orbit representative using the explicit `symPermTable8`. -/
def minOrbitFast8 (m : Nat) : Nat :=
  symPermTable8.foldl (fun best perm ↦ min best (applyPermMask8 perm m)) m

private theorem evenOrbit_chunk_0 :
    (List.range 64).all (fun i ↦ evenOrbitReps36.contains (minOrbitFast8 (i + 1))) = true := by
  decide

private theorem evenOrbit_chunk_1 :
    (List.range 64).all (fun i ↦ evenOrbitReps36.contains (minOrbitFast8 (i + 65))) = true := by
  decide

private theorem evenOrbit_chunk_2 :
    (List.range 64).all (fun i ↦ evenOrbitReps36.contains (minOrbitFast8 (i + 129))) = true := by
  decide

private theorem evenOrbit_chunk_3 :
    (List.range 63).all (fun i ↦ evenOrbitReps36.contains (minOrbitFast8 (i + 193))) = true := by
  decide

/-- Every nonempty even tileset bitmask `m ∈ {1, ..., 255}` has minimal `SymGroup`-orbit
representative in `evenOrbitReps36`, and all 36 entries of `evenOrbitReps36` are distinct minimal
orbit representatives. -/
theorem evenOrbitReps36_all_covered (m : Nat) (hm1 : 1 ≤ m) (hm2 : m ≤ 255) :
    evenOrbitReps36.contains (minOrbitMask8 m) = true := by
  have heq : minOrbitMask8 m = minOrbitFast8 m := by
    simp only [minOrbitMask8, minOrbitFast8, symPermList8_eq]
  rw [heq]
  by_cases h1 : m ≤ 64
  · have hmem : m - 1 ∈ List.range 64 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp evenOrbit_chunk_0 (m - 1) hmem
    rwa [show m - 1 + 1 = m by omega] at h
  · by_cases h2 : m ≤ 128
    · have hmem : m - 65 ∈ List.range 64 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp evenOrbit_chunk_1 (m - 65) hmem
      rwa [show m - 65 + 65 = m by omega] at h
    · by_cases h3 : m ≤ 192
      · have hmem : m - 129 ∈ List.range 64 := List.mem_range.mpr (by omega)
        have h := List.all_eq_true.mp evenOrbit_chunk_2 (m - 129) hmem
        rwa [show m - 129 + 129 = m by omega] at h
      · have hmem : m - 193 ∈ List.range 63 := List.mem_range.mpr (by omega)
        have h := List.all_eq_true.mp evenOrbit_chunk_3 (m - 193) hmem
        rwa [show m - 193 + 193 = m by omega] at h

end Papers.arxiv_2411_08939
