module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Bohr
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Corner.Defs

/-!
# Core Definitions for Skew Corners, Chordal Bohr Sets, and Grid/Vertical-Segments Norms

This module establishes the foundational mathematical objects for Luka Milićević's paper
*Good bounds for sets lacking skew corners* (`arXiv:2404.07180v2`):

1. **Skew corners (`IsSkewCorner`, `IsSkewCornerFree`)**: triples `(x, y), (x, y + a), (x + a, y')`
   in `G × G` for an additive commutative group `G`, non-trivial when `a ≠ 0`, together with
   translation, Freiman-2 / short-interval modular transfer, and comparison with standard corners
   (`IsCorner`).
2. **Six-point 1D linear configurations (`HasSixPointConfig`, `IsSixPointConfigFree`)**:
   configurations `(x, x + y, x + 2y, x + y + a, x + 2y + 2a, x + a)` in `B ⊆ G`, non-trivial when
   `y ≠ 0` and `a ≠ 0`, which cannot be realized as affine binary systems of linear forms.
3. **Bundled chordal Bohr sets (`BohrSet N`)**: frequency sets `Γ ⊆ ZMod N` paired with a
   nonnegative radius `ρ ≥ 0`, wrapping `AddChar.bohrFinset` via `BohrSet.freqCharEmb`, together
   with rank `B.rank = #B.freqs`, `δ`-dilates `B.dilate δ`, and Bourgain regularity `B.IsRegular`.
4. **Finite expectations (`finAvg`), grid norms (`gridNorm`), vertical segments Gowers inner
   products (`vsInner`), and vertical segments norms (`vsNorm`)**: normalized multilinear averages
   over finite subsets and Bohr sets, plus the structural grid-norm identity `vsNorm_eq_gridNorm`.

## Main declarations

* `Papers.arxiv_2404_07180.IsSkewCorner`, `Papers.arxiv_2404_07180.IsSkewCornerFree`
* `Papers.arxiv_2404_07180.HasSixPointConfig`, `Papers.arxiv_2404_07180.IsSixPointConfigFree`
* `Papers.arxiv_2404_07180.BohrSet`, `Papers.arxiv_2404_07180.BohrSet.carrier`,
  `Papers.arxiv_2404_07180.BohrSet.rank`, `Papers.arxiv_2404_07180.BohrSet.dilate`,
  `Papers.arxiv_2404_07180.BohrSet.IsRegular`
* `Papers.arxiv_2404_07180.finAvg`, `Papers.arxiv_2404_07180.gridNorm`,
  `Papers.arxiv_2404_07180.vsInner`, `Papers.arxiv_2404_07180.vsNorm`,
  `Papers.arxiv_2404_07180.vsNorm_eq_gridNorm`

## Source correspondence

* Section 1 (`main.tex` lines 180–187, 266–271): `IsSkewCorner`, `IsSkewCornerFree`,
  `HasSixPointConfig`, `IsSixPointConfigFree`.
* Section 2.1, Definition of Bohr sets, dilates, rank, and regularity (`main.tex` lines 292–299):
  `BohrSet`, `BohrSet.carrier`, `BohrSet.rank`, `BohrSet.dilate`, `BohrSet.IsRegular`.
* Section 2.3 (`main.tex` lines 392–403): `finAvg`, `gridNorm`, `vsInner`, `vsNorm`,
  `vsNorm_eq_gridNorm`.

## Formalization Notes

None in this file (see `README.md#formalization-notes` for statement notes on Corollary 2 and
Lemma 10).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

/-! ### 1. Skew Corners -/

section SkewCorners

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A **skew corner** in `A ⊆ G × G` with base `(x, y)`, shift `a`, and third vertical coordinate
`y'` is the configuration `(x, y) ∈ A`, `(x, y + a) ∈ A`, and `(x + a, y') ∈ A`. It is
non-trivial when `a ≠ 0`. -/
@[mk_iff]
structure IsSkewCorner (A : Set (G × G)) (x y y' a : G) : Prop where
  /-- The base point `(x, y)` belongs to `A`. -/
  base_mem : (x, y) ∈ A
  /-- The vertically shifted point `(x, y + a)` belongs to `A`. -/
  vert_mem : (x, y + a) ∈ A
  /-- The horizontally shifted point `(x + a, y')` belongs to `A`. -/
  horiz_mem : (x + a, y') ∈ A

/-- A subset `A ⊆ G × G` is **skew-corner-free** if every skew corner `(x, y), (x, y + a),
(x + a, y')` in `A` is trivial (`a = 0`). -/
def IsSkewCornerFree (A : Set (G × G)) : Prop :=
  ∀ ⦃x y y' a : G⦄, IsSkewCorner A x y y' a → a = 0

/-- Definitional unfolding of `IsSkewCornerFree`. -/
theorem isSkewCornerFree_def (A : Set (G × G)) :
    IsSkewCornerFree A = ∀ ⦃x y y' a : G⦄, IsSkewCorner A x y y' a → a = 0 :=
  rfl

@[simp, grind =]
theorem isSkewCornerFree_iff {A : Set (G × G)} :
    IsSkewCornerFree A ↔
      ∀ x y y' a : G, (x, y) ∈ A → (x, y + a) ∈ A → (x + a, y') ∈ A → a = 0 := by
  constructor
  · intro h x y y' a h1 h2 h3
    exact h ⟨h1, h2, h3⟩
  · intro h x y y' a hsc
    exact h x y y' a hsc.base_mem hsc.vert_mem hsc.horiz_mem

/-- Monotonicity of `IsSkewCorner` in the ambient set. -/
theorem IsSkewCorner.mono {A B : Set (G × G)} (hAB : A ⊆ B) {x y y' a : G}
    (h : IsSkewCorner A x y y' a) : IsSkewCorner B x y y' a :=
  ⟨hAB h.base_mem, hAB h.vert_mem, hAB h.horiz_mem⟩

/-- Subsets of skew-corner-free sets are skew-corner-free. -/
theorem IsSkewCornerFree.mono {A B : Set (G × G)} (hAB : A ⊆ B) (hB : IsSkewCornerFree B) :
    IsSkewCornerFree A :=
  fun _ _ _ _ h ↦ hB (h.mono hAB)

/-- The empty subset of `G × G` is skew-corner-free. -/
theorem isSkewCornerFree_empty : IsSkewCornerFree (∅ : Set (G × G)) := by
  simp

/-- Any subsingleton subset of `G × G` is skew-corner-free. -/
theorem isSkewCornerFree_of_subsingleton {A : Set (G × G)} (hA : A.Subsingleton) :
    IsSkewCornerFree A := by
  rw [isSkewCornerFree_iff]
  intro x y _ a h1 h2 _
  have heq : (x, y + a) = (x, y) := hA h2 h1
  simpa using congrArg Prod.snd heq

/-- Any singleton subset of `G × G` is skew-corner-free. -/
theorem isSkewCornerFree_singleton (p : G × G) : IsSkewCornerFree ({p} : Set (G × G)) :=
  isSkewCornerFree_of_subsingleton Set.subsingleton_singleton

/-- Every skew-corner-free set is corner-free (`IsCornerFree`), corresponding to `y' = y`. -/
theorem IsSkewCornerFree.isCornerFree {A : Set (G × G)} (hA : IsSkewCornerFree A) :
    IsCornerFree A := by
  intro x₁ y₁ x₂ y₂ hc
  have ha : x₂ - x₁ = 0 := by
    refine isSkewCornerFree_iff.mp hA x₁ y₁ y₁ (x₂ - x₁) hc.fst_fst_mem ?_ ?_
    · have hy : y₁ + (x₂ - x₁) = y₂ :=
        eq_of_sub_eq_zero (by
          calc
            y₁ + (x₂ - x₁) - y₂ = x₂ + y₁ - (x₁ + y₂) := by abel
            _ = 0 := sub_eq_zero.mpr hc.add_eq_add.symm)
      simpa [hy] using hc.fst_snd_mem
    · simpa using hc.snd_fst_mem
  exact (sub_eq_zero.mp ha).symm

/-- Skew-corner-freeness is preserved under translation of `A ⊆ G × G` by any `p : G × G`. -/
theorem IsSkewCornerFree.image_add_left {A : Set (G × G)} (hA : IsSkewCornerFree A) (p : G × G) :
    IsSkewCornerFree ((fun q ↦ p + q) '' A) := by
  rw [isSkewCornerFree_iff]
  rintro x y y' a ⟨⟨x₁, y₁⟩, h1, hp1⟩ ⟨⟨x₂, y₂⟩, h2, hp2⟩ ⟨⟨x₃, y₃⟩, h3, hp3⟩
  have h1p : p.1 + x₁ = x ∧ p.2 + y₁ = y := Prod.mk.inj hp1
  have h2p : p.1 + x₂ = x ∧ p.2 + y₂ = y + a := Prod.mk.inj hp2
  have h3p : p.1 + x₃ = x + a ∧ p.2 + y₃ = y' := Prod.mk.inj hp3
  have hx2 : x₂ = x₁ := add_left_cancel (h2p.1.trans h1p.1.symm)
  have hy2 : y₂ = y₁ + a := add_left_cancel (a := p.2) (by rw [← add_assoc, h1p.2, h2p.2])
  have hx3 : x₃ = x₁ + a := add_left_cancel (a := p.1) (by rw [← add_assoc, h1p.1, h3p.1])
  rw [hx2, hy2] at h2
  rw [hx3] at h3
  exact isSkewCornerFree_iff.mp hA x₁ y₁ y₃ a h1 h2 h3

/-- Preimage under translation `(s, t) + ·` preserves skew-corner-freeness. -/
theorem IsSkewCornerFree.preimage_add_left {A : Set (G × G)} (hA : IsSkewCornerFree A)
    (p : G × G) : IsSkewCornerFree ((fun q ↦ p + q) ⁻¹' A) := by
  rcases p with ⟨px, py⟩
  rw [isSkewCornerFree_iff]
  intro x y y' a h1 h2 h3
  have h1' : (px + x, py + y) ∈ A := h1
  have h2' : (px + x, py + y + a) ∈ A := by
    simpa only [Set.mem_preimage, Prod.mk_add_mk, add_assoc] using h2
  have h3' : (px + x + a, py + y') ∈ A := by
    simpa only [Set.mem_preimage, Prod.mk_add_mk, add_assoc] using h3
  exact isSkewCornerFree_iff.mp hA (px + x) (py + y) (py + y') a h1' h2' h3'

/-- If `φ : G →+ H` is an injective additive homomorphism, mapping `A ⊆ G × G` by `Prod.map φ φ`
preserves skew-corner-freeness. -/
theorem IsSkewCornerFree.image_addMonoidHom_of_injective {A : Set (G × G)} (φ : G →+ H)
    (hφ : Function.Injective φ) (hA : IsSkewCornerFree A) :
    IsSkewCornerFree (Prod.map φ φ '' A) := by
  rw [isSkewCornerFree_iff]
  rintro x y y' b ⟨⟨x₁, y₁⟩, h1, heq1⟩ ⟨⟨x₂, y₂⟩, h2, heq2⟩ ⟨⟨x₃, y₃⟩, h3, heq3⟩
  simp only [Prod.map_apply, Prod.mk.injEq] at heq1 heq2 heq3
  have hx2 : x₂ = x₁ := hφ (heq2.1.trans heq1.1.symm)
  have hb : b = φ (y₂ - y₁) := by
    rw [map_sub, heq1.2, heq2.2, add_sub_cancel_left]
  have hx3 : x₃ = x₁ + (y₂ - y₁) := hφ (by rw [map_add, ← hb, heq1.1, heq3.1])
  rw [hx2] at h2
  rw [hx3] at h3
  have hy2 : y₁ + (y₂ - y₁) = y₂ := add_sub_cancel _ _
  have ha0 : y₂ - y₁ = 0 :=
    isSkewCornerFree_iff.mp hA x₁ y₁ y₃ (y₂ - y₁) h1 (by simpa [hy2] using h2) h3
  rw [hb, ha0, map_zero]

/-- **Freiman-2 / short-interval modular transfer**: if `A ⊆ s ×ˢ s` is skew-corner-free and
`φ : G →+ H` satisfies `φ u + φ z = φ v + φ w → u + z = v + w` for all `u, v, w, z ∈ s` (in
particular, for `ℤ →+ ZMod N` on an interval of length at most `N / 3` when `3 ∣ N`, or any
interval `[c, c + L)` with `2 * L ≤ N`), then `Prod.map φ φ '' A` is skew-corner-free in `H × H`. -/
theorem IsSkewCornerFree.image_of_add_eq_add_on {A : Set (G × G)} {s : Set G}
    (hAs : A ⊆ s ×ˢ s) (φ : G →+ H)
    (hfreiman : ∀ ⦃u v w z : G⦄, u ∈ s → v ∈ s → w ∈ s → z ∈ s →
      φ u + φ z = φ v + φ w → u + z = v + w)
    (hA : IsSkewCornerFree A) :
    IsSkewCornerFree (Prod.map φ φ '' A) := by
  rw [isSkewCornerFree_iff]
  rintro x y y' b ⟨⟨x₁, y₁⟩, h1, heq1⟩ ⟨⟨x₂, y₂⟩, h2, heq2⟩ ⟨⟨x₃, y₃⟩, h3, heq3⟩
  simp only [Prod.map_apply, Prod.mk.injEq] at heq1 heq2 heq3
  have h1s := hAs h1
  have h2s := hAs h2
  have h3s := hAs h3
  have hx2 : x₂ = x₁ :=
    add_right_cancel (hfreiman h2s.1 h1s.1 h1s.1 h1s.1 (by rw [heq2.1, heq1.1]))
  have hb : b = φ y₂ - φ y₁ := by rw [heq1.2, heq2.2, add_sub_cancel_left]
  have hrel_mod : φ x₁ + φ y₂ = φ x₃ + φ y₁ := by
    rw [heq1.1, heq3.1, hb]
    abel
  have hrel : x₁ + y₂ = x₃ + y₁ := hfreiman h1s.1 h3s.1 h1s.2 h2s.2 hrel_mod
  have hx3 : x₃ = x₁ + (y₂ - y₁) :=
    eq_of_sub_eq_zero (by
      calc
        x₃ - (x₁ + (y₂ - y₁)) = (x₃ + y₁) - (x₁ + y₂) := by abel
        _ = 0 := sub_eq_zero.mpr hrel.symm)
  rw [hx2] at h2
  rw [hx3] at h3
  have hy2 : y₁ + (y₂ - y₁) = y₂ := add_sub_cancel _ _
  have ha0 : y₂ - y₁ = 0 :=
    isSkewCornerFree_iff.mp hA x₁ y₁ y₃ (y₂ - y₁) h1 (by simpa [hy2] using h2) h3
  rw [hb, ← map_sub, ha0, map_zero]

end SkewCorners

/-! ### 2. Six-Point 1D Linear Configurations (Corollary 2) -/

section SixPointConfig

variable {G : Type*} [AddCommGroup G]

/-- `HasSixPointConfig B x y a` holds when all six points
`(x, x + y, x + 2y, x + y + a, x + 2y + 2a, x + a)` belong to `B ⊆ G`. -/
@[mk_iff]
structure HasSixPointConfig (B : Set G) (x y a : G) : Prop where
  /-- `x ∈ B`. -/
  base_mem : x ∈ B
  /-- `x + y ∈ B`. -/
  step_mem : x + y ∈ B
  /-- `x + 2 • y ∈ B`. -/
  two_step_mem : x + 2 • y ∈ B
  /-- `x + y + a ∈ B`. -/
  shift_step_mem : x + y + a ∈ B
  /-- `x + 2 • y + 2 • a ∈ B`. -/
  two_shift_step_mem : x + 2 • y + 2 • a ∈ B
  /-- `x + a ∈ B`. -/
  shift_mem : x + a ∈ B

/-- A set `B ⊆ G` is **six-point-configuration-free** (`IsSixPointConfigFree B`) if it contains no
configuration `(x, x + y, x + 2y, x + y + a, x + 2y + 2a, x + a)` with non-zero parameters `y ≠ 0`
and `a ≠ 0`. -/
def IsSixPointConfigFree (B : Set G) : Prop :=
  ∀ ⦃x y a : G⦄, HasSixPointConfig B x y a → y = 0 ∨ a = 0

/-- Definitional unfolding of `IsSixPointConfigFree`. -/
theorem isSixPointConfigFree_def (B : Set G) :
    IsSixPointConfigFree B = ∀ ⦃x y a : G⦄, HasSixPointConfig B x y a → y = 0 ∨ a = 0 :=
  rfl

@[simp, grind =]
theorem isSixPointConfigFree_iff {B : Set G} :
    IsSixPointConfigFree B ↔
      ∀ x y a : G, x ∈ B → x + y ∈ B → x + 2 • y ∈ B →
        x + y + a ∈ B → x + 2 • y + 2 • a ∈ B → x + a ∈ B → y = 0 ∨ a = 0 := by
  constructor
  · intro h x y a h1 h2 h3 h4 h5 h6
    exact h ⟨h1, h2, h3, h4, h5, h6⟩
  · intro h x y a hc
    exact h x y a hc.base_mem hc.step_mem hc.two_step_mem hc.shift_step_mem
      hc.two_shift_step_mem hc.shift_mem

/-- Subsets of six-point-configuration-free sets remain six-point-configuration-free. -/
theorem IsSixPointConfigFree.mono {B₁ B₂ : Set G} (h : B₁ ⊆ B₂) (hB₂ : IsSixPointConfigFree B₂) :
    IsSixPointConfigFree B₁ :=
  fun _ _ _ hc ↦ hB₂ ⟨h hc.1, h hc.2, h hc.3, h hc.4, h hc.5, h hc.6⟩

end SixPointConfig

/-! ### 3. Chordal Bohr Sets, Rank, Dilates, and Regularity on `ZMod N` -/

section BohrSets

/-- A bundled **chordal Bohr set** on `ZMod N`, consisting of a frequency set `freqs ⊆ ZMod N`
and a nonnegative radius `radius ≥ 0`. Its underlying point set is
`{x : ZMod N | ∀ r ∈ freqs, ‖stdAddChar (r * x) - 1‖ ≤ radius}`, realized via
`AddChar.bohrFinset` and `BohrSet.freqCharEmb`. -/
@[ext]
structure BohrSet (N : ℕ) [NeZero N] where
  /-- The frequency set `Γ ⊆ ZMod N`. -/
  freqs : Finset (ZMod N)
  /-- The chordal radius `ρ : ℝ`. -/
  radius : ℝ
  /-- Nonnegativity of the radius `0 ≤ ρ`. -/
  radius_nonneg : 0 ≤ radius

namespace BohrSet

section BasicAPI

variable {N : ℕ} [NeZero N]

/-- Embedding `r ↦ (ZMod.stdAddChar (N := N)).mulShift r` of frequencies `ZMod N` into
`AddChar (ZMod N) ℂ`, sending `r` to `x ↦ stdAddChar (r * x)`. -/
noncomputable def freqCharEmb : ZMod N ↪ AddChar (ZMod N) ℂ where
  toFun r := (ZMod.stdAddChar (N := N)).mulShift r
  inj' r₁ r₂ h := by
    have h1 : (ZMod.stdAddChar (N := N)).mulShift r₁ 1 =
        (ZMod.stdAddChar (N := N)).mulShift r₂ 1 := congr($h 1)
    simp only [AddChar.mulShift_apply, mul_one] at h1
    exact ZMod.injective_stdAddChar h1

@[simp]
theorem freqCharEmb_apply (r x : ZMod N) :
    (freqCharEmb r) x = ZMod.stdAddChar (r * x) :=
  rfl

/-- The image of `B.freqs ⊆ ZMod N` in `AddChar (ZMod N) ℂ` under `freqCharEmb`. -/
noncomputable def charFreqs (B : BohrSet N) : Finset (AddChar (ZMod N) ℂ) :=
  B.freqs.map freqCharEmb

theorem charFreqs_def (B : BohrSet N) :
    B.charFreqs = B.freqs.map freqCharEmb :=
  rfl

@[simp]
theorem card_charFreqs (B : BohrSet N) : #B.charFreqs = #B.freqs :=
  Finset.card_map _

@[simp, grind =]
theorem mem_charFreqs_iff {B : BohrSet N} {ψ : AddChar (ZMod N) ℂ} :
    ψ ∈ B.charFreqs ↔ ∃ r ∈ B.freqs, freqCharEmb r = ψ := by
  simp [charFreqs]

/-- The underlying `Finset (ZMod N)` of elements belonging to the chordal Bohr set
`Bohr(Γ, ρ) = {x : ZMod N | ∀ r ∈ Γ, ‖stdAddChar (r * x) - 1‖ ≤ ρ}`. -/
noncomputable def carrier (B : BohrSet N) : Finset (ZMod N) :=
  AddChar.bohrFinset B.charFreqs B.radius

theorem carrier_def (B : BohrSet N) :
    B.carrier = AddChar.bohrFinset B.charFreqs B.radius :=
  rfl

/-- Membership of `x : ZMod N` in `B : BohrSet N` via `x ∈ B.carrier`. -/
instance instMembership : Membership (ZMod N) (BohrSet N) where
  mem B x := x ∈ B.carrier

@[simp, grind =]
theorem mem_carrier_iff {B : BohrSet N} {x : ZMod N} :
    x ∈ B.carrier ↔ ∀ r ∈ B.freqs, ‖(ZMod.stdAddChar (r * x) : ℂ) - 1‖ ≤ B.radius := by
  rw [carrier_def, AddChar.mem_bohrFinset_iff]
  constructor
  · intro h r hr
    exact h (freqCharEmb r) (Finset.mem_map_of_mem freqCharEmb hr)
  · intro h ψ hψ
    rcases Finset.mem_map.mp hψ with ⟨r, hr, rfl⟩
    exact h r hr

@[simp, grind =]
theorem mem_iff {B : BohrSet N} {x : ZMod N} :
    x ∈ B ↔ ∀ r ∈ B.freqs, ‖(ZMod.stdAddChar (r * x) : ℂ) - 1‖ ≤ B.radius :=
  mem_carrier_iff

/-- Zero always belongs to `B.carrier`, so every Bohr set is nonempty. -/
theorem zero_mem_carrier (B : BohrSet N) : (0 : ZMod N) ∈ B.carrier :=
  AddChar.zero_mem_bohrFinset B.radius_nonneg

/-- Every Bohr set is nonempty (`0 ∈ B.carrier`). -/
theorem carrier_nonempty (B : BohrSet N) : B.carrier.Nonempty :=
  ⟨0, B.zero_mem_carrier⟩

/-- Cardinality of a Bohr set's carrier is strictly positive. -/
theorem card_carrier_pos (B : BohrSet N) : 0 < #B.carrier :=
  B.carrier_nonempty.card_pos

/-- Negation symmetry `-B.carrier = B.carrier`. -/
@[simp]
theorem neg_carrier (B : BohrSet N) : -B.carrier = B.carrier :=
  AddChar.neg_bohrFinset B.charFreqs B.radius

/-- Membership in `B.carrier` is invariant under negation. -/
theorem neg_mem_carrier_iff {B : BohrSet N} {x : ZMod N} :
    -x ∈ B.carrier ↔ x ∈ B.carrier := by
  have hset : ((-B.carrier : Finset (ZMod N)) : Set (ZMod N)) = B.carrier := by
    rw [B.neg_carrier]
  rw [← Finset.mem_coe, ← hset, Finset.coe_neg, Set.mem_neg, neg_neg, Finset.mem_coe]

/-- The **rank** `#B.freqs` of a Bohr set `B = Bohr(Γ, ρ)`. -/
def rank (B : BohrSet N) : ℕ :=
  #B.freqs

theorem rank_def (B : BohrSet N) : B.rank = #B.freqs :=
  rfl

/-- The **`δ`-dilate** `B_δ = Bohr(Γ, max 0 δ · ρ)` of a Bohr set `B = Bohr(Γ, ρ)`. For `0 ≤ δ`
this has radius `δ * B.radius` and the same frequency set `B.freqs`. -/
def dilate (B : BohrSet N) (δ : ℝ) : BohrSet N where
  freqs := B.freqs
  radius := max 0 δ * B.radius
  radius_nonneg := mul_nonneg (le_max_left 0 δ) B.radius_nonneg

theorem dilate_def (B : BohrSet N) (δ : ℝ) :
    B.dilate δ = ⟨B.freqs, max 0 δ * B.radius, mul_nonneg (le_max_left 0 δ) B.radius_nonneg⟩ :=
  rfl

@[simp]
theorem freqs_dilate (B : BohrSet N) (δ : ℝ) : (B.dilate δ).freqs = B.freqs :=
  rfl

@[simp]
theorem charFreqs_dilate (B : BohrSet N) (δ : ℝ) : (B.dilate δ).charFreqs = B.charFreqs :=
  rfl

@[simp]
theorem rank_dilate (B : BohrSet N) (δ : ℝ) : (B.dilate δ).rank = B.rank :=
  rfl

@[simp]
theorem radius_dilate_of_nonneg (B : BohrSet N) {δ : ℝ} (hδ : 0 ≤ δ) :
    (B.dilate δ).radius = δ * B.radius := by
  simp [dilate, max_eq_right hδ]

@[simp]
theorem dilate_one (B : BohrSet N) : B.dilate 1 = B := by
  ext <;> simp [dilate]

/-- Iterated dilation `(B.dilate δ₁).dilate δ₂ = B.dilate (δ₂ * δ₁)` for `0 ≤ δ₁` and `0 ≤ δ₂`. -/
theorem dilate_dilate (B : BohrSet N) {δ₁ δ₂ : ℝ} (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂) :
    (B.dilate δ₁).dilate δ₂ = B.dilate (δ₂ * δ₁) := by
  ext
  · rfl
  · simp [dilate, max_eq_right h₁, max_eq_right h₂, max_eq_right (mul_nonneg h₂ h₁), mul_assoc]

/-- Monotonicity of dilates: if `δ₁ ≤ δ₂`, then `(B.dilate δ₁).carrier ⊆ (B.dilate δ₂).carrier`. -/
theorem carrier_dilate_mono (B : BohrSet N) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    (B.dilate δ₁).carrier ⊆ (B.dilate δ₂).carrier := by
  refine AddChar.bohrFinset_mono Subset.rfl ?_
  exact mul_le_mul_of_nonneg_right (max_le_max_left 0 h) B.radius_nonneg

/-- A Bohr set `B` of rank `d = B.rank` is **regular** (in the sense of Bourgain) if for every
`δ : ℝ` with `|δ| ≤ 1` and `12 * d * |δ| ≤ 1`,
`(1 - 12 * d * |δ|) * #B.carrier ≤ #(B.dilate (1 + δ)).carrier ≤ (1 + 12 * d * |δ|) * #B.carrier`.
When `1 ≤ d`, `12 * d * |δ| ≤ 1` implies `|δ| ≤ 1 / 12 ≤ 1`; when `d = 0`, requiring `|δ| ≤ 1`
ensures `0 ≤ 1 + δ` and avoids division-by-zero artifacts. -/
def IsRegular (B : BohrSet N) : Prop :=
  ∀ δ : ℝ, |δ| ≤ 1 → 12 * (B.rank : ℝ) * |δ| ≤ 1 →
    (1 - 12 * (B.rank : ℝ) * |δ|) * (#B.carrier : ℝ) ≤
        (#(B.dilate (1 + δ)).carrier : ℝ) ∧
      (#(B.dilate (1 + δ)).carrier : ℝ) ≤
        (1 + 12 * (B.rank : ℝ) * |δ|) * (#B.carrier : ℝ)

theorem isRegular_def (B : BohrSet N) :
    B.IsRegular = ∀ δ : ℝ, |δ| ≤ 1 → 12 * (B.rank : ℝ) * |δ| ≤ 1 →
      (1 - 12 * (B.rank : ℝ) * |δ|) * (#B.carrier : ℝ) ≤
          (#(B.dilate (1 + δ)).carrier : ℝ) ∧
        (#(B.dilate (1 + δ)).carrier : ℝ) ≤
          (1 + 12 * (B.rank : ℝ) * |δ|) * (#B.carrier : ℝ) :=
  rfl

/-- Equivalent division form of `BohrSet.IsRegular` for `1 ≤ B.rank`, matching
`1 - 12 d |δ| ≤ |B_{1+δ}| / |B| ≤ 1 + 12 d |δ|` whenever `|δ| ≤ 1 / (12 d)`. -/
theorem isRegular_iff_div {B : BohrSet N} (hd : 1 ≤ B.rank) :
    B.IsRegular ↔
      ∀ δ : ℝ, |δ| ≤ 1 / (12 * (B.rank : ℝ)) →
        1 - 12 * (B.rank : ℝ) * |δ| ≤ (#(B.dilate (1 + δ)).carrier : ℝ) / (#B.carrier : ℝ) ∧
          (#(B.dilate (1 + δ)).carrier : ℝ) / (#B.carrier : ℝ) ≤
            1 + 12 * (B.rank : ℝ) * |δ| := by
  have hd_pos : (0 : ℝ) < B.rank := Nat.cast_pos.mpr hd
  have h12d_pos : (0 : ℝ) < 12 * (B.rank : ℝ) := by positivity
  have hcard_pos : (0 : ℝ) < #B.carrier := Nat.cast_pos.mpr B.card_carrier_pos
  constructor
  · intro hreg δ hδ
    have hmul : 12 * (B.rank : ℝ) * |δ| ≤ 1 := by
      rwa [le_div_iff₀' h12d_pos] at hδ
    have habs1 : |δ| ≤ 1 := by
      have hd1 : (1 : ℝ) ≤ B.rank := Nat.one_le_cast.mpr hd
      nlinarith [abs_nonneg δ]
    obtain ⟨hl, hu⟩ := hreg δ habs1 hmul
    exact ⟨(le_div_iff₀ hcard_pos).mpr hl, (div_le_iff₀ hcard_pos).mpr hu⟩
  · intro hreg δ _ hmul
    have hδ : |δ| ≤ 1 / (12 * (B.rank : ℝ)) := (le_div_iff₀' h12d_pos).mpr hmul
    obtain ⟨hl, hu⟩ := hreg δ hδ
    exact ⟨(le_div_iff₀ hcard_pos).mp hl, (div_le_iff₀ hcard_pos).mp hu⟩

end BasicAPI

/-- The full group `ZMod N` realized as the rank-`1` Bohr set `Bohr({0}, 1)` (`freqs = {0}`,
`radius = 1`). Having rank `1` (rather than `0`) avoids zero denominators in `1 / (2 d)` while
keeping `(univBohr N).carrier = Finset.univ` and `IsRegular`. -/
def univBohr (N : ℕ) [NeZero N] : BohrSet N where
  freqs := {0}
  radius := 1
  radius_nonneg := zero_le_one

@[simp]
theorem rank_univBohr (N : ℕ) [NeZero N] : (univBohr N).rank = 1 := by
  simp [univBohr, rank]

@[simp]
theorem radius_univBohr (N : ℕ) [NeZero N] : (univBohr N).radius = 1 :=
  rfl

@[simp]
theorem carrier_dilate_univBohr (N : ℕ) [NeZero N] (δ : ℝ) :
    ((univBohr N).dilate δ).carrier = Finset.univ := by
  ext x
  simp [univBohr, dilate]

@[simp]
theorem carrier_univBohr (N : ℕ) [NeZero N] : (univBohr N).carrier = Finset.univ := by
  simpa using carrier_dilate_univBohr N 1

/-- `univBohr N = Bohr({0}, 1)` is unconditionally regular on every `ZMod N`. -/
theorem isRegular_univBohr (N : ℕ) [NeZero N] : (univBohr N).IsRegular := by
  intro δ _ _
  rw [carrier_dilate_univBohr, carrier_univBohr]
  have hnn : 0 ≤ 12 * ((univBohr N).rank : ℝ) * |δ| * (#(Finset.univ : Finset (ZMod N)) : ℝ) := by
    positivity
  constructor <;> linarith

end BohrSet

end BohrSets

/-! ### 4. Finite Averaging, Grid Norms, and Vertical Segments Norms -/

section Norms

/-- Normalized finite expectation `𝔼_{x ∈ S} f(x) = (#S)⁻¹ * ∑ x ∈ S, f x` of a real-valued
function over a `Finset α` (equal to `0` if `S = ∅`). -/
noncomputable def finAvg {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (#S : ℝ)⁻¹ * ∑ x ∈ S, f x

theorem finAvg_def {α : Type*} (S : Finset α) (f : α → ℝ) :
    finAvg S f = (#S : ℝ)⁻¹ * ∑ x ∈ S, f x :=
  rfl

@[simp]
theorem finAvg_empty {α : Type*} (f : α → ℝ) : finAvg (∅ : Finset α) f = 0 := by
  simp [finAvg]

@[simp]
theorem finAvg_const {α : Type*} {S : Finset α} (hS : S.Nonempty) (c : ℝ) :
    finAvg S (fun _ ↦ c) = c := by
  have hpos : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  simp [finAvg, mul_comm, hpos]

/-- The `(k, ℓ)` **grid norm** of a real-valued function `f : α × β → ℝ` over finite sets
`X : Finset α` and `Y : Finset β`:
`(|𝔼_{x ∈ X^k, y ∈ Y^ℓ} ∏_{i < k, j < ℓ} f(x_i, y_j)|) ^ (1 / (k * ℓ))`. -/
noncomputable def gridNorm {α β : Type*} (X : Finset α) (Y : Finset β) (k ℓ : ℕ)
    (f : α × β → ℝ) : ℝ :=
  |finAvg (Fintype.piFinset fun _ : Fin k ↦ X) fun x ↦
    finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y) fun y ↦
      ∏ i : Fin k, ∏ j : Fin ℓ, f (x i, y j)| ^ (1 / ((k : ℝ) * (ℓ : ℝ)))

theorem gridNorm_def {α β : Type*} (X : Finset α) (Y : Finset β) (k ℓ : ℕ) (f : α × β → ℝ) :
    gridNorm X Y k ℓ f =
      |finAvg (Fintype.piFinset fun _ : Fin k ↦ X) fun x ↦
        finAvg (Fintype.piFinset fun _ : Fin ℓ ↦ Y) fun y ↦
          ∏ i : Fin k, ∏ j : Fin ℓ, f (x i, y j)| ^ (1 / ((k : ℝ) * (ℓ : ℝ))) :=
  rfl

theorem gridNorm_nonneg {α β : Type*} (X : Finset α) (Y : Finset β) (k ℓ : ℕ) (f : α × β → ℝ) :
    0 ≤ gridNorm X Y k ℓ f :=
  Real.rpow_nonneg (abs_nonneg _) _

/-- The **vertical segments Gowers inner product** over finite subsets `B, B'` of an additive
commutative group `G`:
`𝔼_{y ∈ B^r, a ∈ B'^r, s, s' ∈ B'} ∏_{i < r} f_i(a_i, y_i + s) g_i(a_i, y_i + s')`. -/
noncomputable def vsInner {G : Type*} [AddCommGroup G] (B B' : Finset G) (r : ℕ)
    (f g : Fin r → G × G → ℝ) : ℝ :=
  finAvg (Fintype.piFinset fun _ : Fin r ↦ B) fun y ↦
    finAvg (Fintype.piFinset fun _ : Fin r ↦ B') fun a ↦
      finAvg B' fun s ↦
        finAvg B' fun s' ↦
          ∏ i : Fin r, f i (a i, y i + s) * g i (a i, y i + s')

theorem vsInner_def {G : Type*} [AddCommGroup G] (B B' : Finset G) (r : ℕ)
    (f g : Fin r → G × G → ℝ) :
    vsInner B B' r f g =
      finAvg (Fintype.piFinset fun _ : Fin r ↦ B) fun y ↦
        finAvg (Fintype.piFinset fun _ : Fin r ↦ B') fun a ↦
          finAvg B' fun s ↦
            finAvg B' fun s' ↦
              ∏ i : Fin r, f i (a i, y i + s) * g i (a i, y i + s') :=
  rfl

/-- The **vertical segments norm** `|vsInner B B' r (fun _ ↦ f) (fun _ ↦ f)| ^ (1 / (2 * r))`
of a real-valued function `f : G × G → ℝ` over finite subsets `B, B' ⊆ G`. -/
noncomputable def vsNorm {G : Type*} [AddCommGroup G] (B B' : Finset G) (r : ℕ)
    (f : G × G → ℝ) : ℝ :=
  |vsInner B B' r (fun _ ↦ f) (fun _ ↦ f)| ^ (1 / (2 * (r : ℝ)))

theorem vsNorm_def {G : Type*} [AddCommGroup G] (B B' : Finset G) (r : ℕ) (f : G × G → ℝ) :
    vsNorm B B' r f = |vsInner B B' r (fun _ ↦ f) (fun _ ↦ f)| ^ (1 / (2 * (r : ℝ))) :=
  rfl

theorem vsNorm_nonneg {G : Type*} [AddCommGroup G] (B B' : Finset G) (r : ℕ) (f : G × G → ℝ) :
    0 ≤ vsNorm B B' r f :=
  Real.rpow_nonneg (abs_nonneg _) _

/-- `vsInner B B' r f f` is always nonnegative, as it equals the average over `y ∈ B^r, a ∈ B'^r`
of `(𝔼_{s ∈ B'} ∏ i, f_i(a_i, y_i + s)) ^ 2`. -/
theorem vsInner_self_nonneg {G : Type*} [AddCommGroup G] (B B' : Finset G) (r : ℕ)
    (f : Fin r → G × G → ℝ) :
    0 ≤ vsInner B B' r f f := by
  rw [vsInner_def]
  unfold finAvg
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun y _ ↦ ?_)
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun a _ ↦ ?_)
  have hsq :
      (#B' : ℝ)⁻¹ * ∑ s ∈ B', (#B' : ℝ)⁻¹ * ∑ s' ∈ B',
          ∏ i : Fin r, f i (a i, y i + s) * f i (a i, y i + s') =
        ((#B' : ℝ)⁻¹ * ∑ s ∈ B', ∏ i : Fin r, f i (a i, y i + s)) ^ 2 := by
    simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum]
    rw [← Finset.sum_mul]
    ring
  rw [hsq]
  exact sq_nonneg _

/-- Exact `2r`-th power identity
`vsNorm B B' r f ^ (2 * r) = vsInner B B' r (fun _ ↦ f) (fun _ ↦ f)` for `1 ≤ r`. -/
theorem vsNorm_pow_two_mul {G : Type*} [AddCommGroup G] (B B' : Finset G) {r : ℕ} (hr : 1 ≤ r)
    (f : G × G → ℝ) :
    vsNorm B B' r f ^ (2 * r) = vsInner B B' r (fun _ ↦ f) (fun _ ↦ f) := by
  have hnn := vsInner_self_nonneg B B' r (fun _ ↦ f)
  have hr0 : (2 * (r : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    linarith
  rw [vsNorm_def, abs_of_nonneg hnn, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  push_cast
  rw [one_div_mul_cancel hr0, Real.rpow_one]

/-- For `X = B' ×ˢ B`, `Y = B'`, and `F((a, y), z) = f(a, y + z)`, the vertical segments norm
`vsNorm B B' r f` coincides with the `(r, 2)` grid norm `gridNorm (B' ×ˢ B) B' r 2 F`. -/
theorem vsNorm_eq_gridNorm {G : Type*} [AddCommGroup G] (B B' : Finset G) (r : ℕ)
    (f : G × G → ℝ) :
    vsNorm B B' r f =
      gridNorm (B' ×ˢ B) B' r 2 (fun p ↦ f (p.1.1, p.1.2 + p.2)) := by
  classical
  rw [vsNorm_def, gridNorm_def]
  have hexp : (1 : ℝ) / (2 * (r : ℝ)) = 1 / ((r : ℝ) * (2 : ℝ)) := by ring
  rw [hexp]
  congr 2
  rw [vsInner_def]
  unfold finAvg
  have hY : ∀ (a y : Fin r → G),
      (#B' : ℝ)⁻¹ * ∑ s ∈ B', (#B' : ℝ)⁻¹ * ∑ s' ∈ B',
          ∏ i : Fin r, f (a i, y i + s) * f (a i, y i + s') =
        (#(Fintype.piFinset fun _ : Fin 2 ↦ B') : ℝ)⁻¹ *
          ∑ z ∈ Fintype.piFinset (fun _ : Fin 2 ↦ B'),
            ∏ i : Fin r, ∏ j : Fin 2, f (a i, y i + z j) := by
    intro a y
    have hcard2 : (#(Fintype.piFinset fun _ : Fin 2 ↦ B') : ℝ) = (#B' : ℝ) * (#B' : ℝ) := by
      simp [sq]
    have hsum2 :
        ∑ s ∈ B', ∑ s' ∈ B', ∏ i : Fin r, f (a i, y i + s) * f (a i, y i + s') =
          ∑ z ∈ Fintype.piFinset (fun _ : Fin 2 ↦ B'),
            ∏ i : Fin r, ∏ j : Fin 2, f (a i, y i + z j) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ ![p.1, p.2]) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_product] at hp
        rw [Fintype.mem_piFinset]
        intro j
        fin_cases j <;> simp [hp.1, hp.2]
      · intro p₁ _ p₂ _ h
        ext
        · exact congrFun h 0
        · exact congrFun h 1
      · intro z hz
        rw [Fintype.mem_piFinset] at hz
        refine ⟨(z 0, z 1), Finset.mem_product.mpr ⟨hz 0, hz 1⟩, ?_⟩
        ext j
        fin_cases j <;> rfl
      · intro p _
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fin.prod_univ_two]
        rfl
    simp_rw [← Finset.mul_sum]
    rw [hsum2, hcard2, mul_inv, mul_assoc]
  simp_rw [hY]
  have hcardX :
      (#(Fintype.piFinset fun _ : Fin r ↦ B' ×ˢ B) : ℝ) =
        (#(Fintype.piFinset fun _ : Fin r ↦ B) : ℝ) *
          (#(Fintype.piFinset fun _ : Fin r ↦ B') : ℝ) := by
    simp [Finset.card_product, mul_pow, mul_comm]
  have hsumX :
      ∑ y ∈ Fintype.piFinset (fun _ : Fin r ↦ B),
        ∑ a ∈ Fintype.piFinset (fun _ : Fin r ↦ B'),
          (#(Fintype.piFinset fun _ : Fin 2 ↦ B') : ℝ)⁻¹ *
            ∑ z ∈ Fintype.piFinset (fun _ : Fin 2 ↦ B'),
              ∏ i : Fin r, ∏ j : Fin 2, f (a i, y i + z j) =
        ∑ x ∈ Fintype.piFinset (fun _ : Fin r ↦ B' ×ˢ B),
          (#(Fintype.piFinset fun _ : Fin 2 ↦ B') : ℝ)⁻¹ *
            ∑ z ∈ Fintype.piFinset (fun _ : Fin 2 ↦ B'),
              ∏ i : Fin r, ∏ j : Fin 2, f ((x i).1, (x i).2 + z j) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ i ↦ (p.2 i, p.1 i)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_product.mpr ⟨hp.2 i, hp.1 i⟩
    · intro p₁ _ p₂ _ h
      ext i
      · exact (Prod.mk.inj (congrFun h i)).2
      · exact (Prod.mk.inj (congrFun h i)).1
    · intro x hx
      rw [Fintype.mem_piFinset] at hx
      refine ⟨(fun i ↦ (x i).2, fun i ↦ (x i).1), ?_, ?_⟩
      · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
        exact ⟨fun i ↦ (Finset.mem_product.mp (hx i)).2,
          fun i ↦ (Finset.mem_product.mp (hx i)).1⟩
      · ext i <;> rfl
    · intro p _
      rfl
  rw [← Finset.mul_sum, hsumX, hcardX, mul_inv, mul_assoc]

end Norms

end Papers.arxiv_2404_07180
