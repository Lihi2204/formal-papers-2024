module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v1, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Hierarchical Dyadic Cubes and Tree Structure

This module defines the nonnegative orthant `[0, ∞)^d`, the family `HierCube d` of admissible
hierarchical dyadic cubes in `[0, ∞)^d` realized via `TauCeti.dyadicCube`, the inclusion partial
order (in positive dimension `[NeZero d]`), and the $2^d$-ary dyadic tree operations (`parent`,
`iterParent`, `children`).

## Main declarations

* `Papers.arxiv_2406_06249.nonnegOrthant`: the nonnegative orthant `[0, ∞)^d`.
* `Papers.arxiv_2406_06249.HierCube`: hierarchical dyadic cubes indexed by `scale : ℤ` and
  `coord : Fin d → ℕ`, with `Countable`, `Infinite`, and discrete `MeasurableSpace` instances.
* `Papers.arxiv_2406_06249.HierCube.toSet`: realization via `TauCeti.dyadicCube`, with
  `toSet_eq_pi`, `toSet_nonempty`, `toSet_subset_nonnegOrthant`, `measurableSet_toSet`,
  `volume_toSet`, and `toSet_injective`.
* `Papers.arxiv_2406_06249.scaleBlocks`, `Papers.arxiv_2406_06249.unitCube`,
  `Papers.arxiv_2406_06249.originCube`, `Papers.arxiv_2406_06249.iUnion_originCube_toSet`:
  scale slices and exhausting origin cubes.
* `Papers.arxiv_2406_06249.instPartialOrderHierCube`: inclusion partial order on `HierCube d`
  (`le_iff_scale_div`, `le_or_disjoint`, `not_disjoint_iff_comparable`, `comparable_of_le`).
* `Papers.arxiv_2406_06249.HierCube.parent`, `Papers.arxiv_2406_06249.HierCube.iterParent`,
  `Papers.arxiv_2406_06249.HierCube.children`: dyadic tree operations and `2 ^ d`-ary
  subdivision.

## Source correspondence

Formalizes the admissible cube setup and dyadic tree structure of Sabine Jansen and Jan Philipp
Neumann, *Hierarchical cubes: Gibbs measures and decay of correlations* (`arXiv:2406.06249`),
Sections 1 and 2.1 ($\mathbb{B}$, $\mathbb{B}_j$, $\mathbb{R}_+^d$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open MeasureTheory Set
open scoped ENNReal

section OrthantAndCubes

/-- The nonnegative orthant `[0, ∞)^d` in `Fin d → ℝ`. -/
def nonnegOrthant (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem nonnegOrthant_def (d : ℕ) : nonnegOrthant d = {x | ∀ i, 0 ≤ x i} := by rw [nonnegOrthant]

@[simp, grind =]
theorem mem_nonnegOrthant (d : ℕ) (x : Fin d → ℝ) : x ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- An admissible hierarchical dyadic cube in `[0, ∞)^d`, specified by its dyadic scale `j : ℤ`
(side length `2 ^ j`) and nonnegative integer grid coordinates `k : Fin d → ℕ`. -/
@[ext]
structure HierCube (d : ℕ) where
  /-- The dyadic scale `j ∈ ℤ` of the cube (side length `2 ^ j`). -/
  scale : ℤ
  /-- The nonnegative integer grid coordinates `k ∈ ℕ^d` of the cube. -/
  coord : Fin d → ℕ
  deriving DecidableEq

/-- `HierCube d` is countable, as it embeds into `ℤ × (Fin d → ℕ)`. -/
instance instCountableHierCube (d : ℕ) : Countable (HierCube d) := by
  refine Function.Injective.countable (f := fun B : HierCube d ↦ (B.scale, B.coord)) ?_
  intro B₁ B₂ h
  ext i
  · exact congrArg Prod.fst h
  · exact congrFun (congrArg Prod.snd h) i

/-- `HierCube d` is infinite for every dimension `d` (varying the scale along `ℤ`). -/
instance instInfiniteHierCube (d : ℕ) : Infinite (HierCube d) :=
  Infinite.of_injective (fun j : ℤ ↦ (⟨j, fun _ ↦ 0⟩ : HierCube d)) fun _ _ h ↦
    congrArg HierCube.scale h

/-- Equip `HierCube d` with the discrete measurable space. -/
instance instMeasurableSpaceHierCube (d : ℕ) : MeasurableSpace (HierCube d) := ⊤

/-- All subsets of `HierCube d` are measurable. -/
instance instDiscreteMeasurableSpaceHierCube (d : ℕ) : DiscreteMeasurableSpace (HierCube d) :=
  ⟨fun _ ↦ trivial⟩

namespace HierCube

/-- Realize a hierarchical dyadic cube as a subset of `Fin d → ℝ` via `TauCeti.dyadicCube`. -/
def toSet {d : ℕ} (B : HierCube d) : Set (Fin d → ℝ) :=
  TauCeti.dyadicCube B.scale (fun i ↦ (B.coord i : ℤ))

theorem toSet_def {d : ℕ} (B : HierCube d) :
    B.toSet = TauCeti.dyadicCube B.scale (fun i ↦ (B.coord i : ℤ)) := by rw [toSet]

/-- Explicit box description of a hierarchical dyadic cube. -/
theorem toSet_eq_pi {d : ℕ} (B : HierCube d) :
    B.toSet = Set.univ.pi fun i ↦
      Set.Ico ((B.coord i : ℝ) * 2 ^ B.scale) (((B.coord i : ℝ) + 1) * 2 ^ B.scale) := by
  rw [toSet_def]
  simpa using TauCeti.dyadicCube_eq_pi B.scale (fun i ↦ (B.coord i : ℤ))

/-- Membership characterization for `HierCube.toSet`. -/
theorem mem_toSet {d : ℕ} {B : HierCube d} {x : Fin d → ℝ} :
    x ∈ B.toSet ↔
      ∀ i, (B.coord i : ℝ) * 2 ^ B.scale ≤ x i ∧ x i < ((B.coord i : ℝ) + 1) * 2 ^ B.scale := by
  rw [toSet_eq_pi]; simp only [Set.mem_univ_pi, Set.mem_Ico]

/-- Every hierarchical dyadic cube is nonempty as a subset of `Fin d → ℝ`. -/
theorem toSet_nonempty {d : ℕ} (B : HierCube d) : B.toSet.Nonempty :=
  TauCeti.dyadicCube_nonempty B.scale _

/-- Every hierarchical dyadic cube lies in the nonnegative orthant `[0, ∞)^d`. -/
theorem toSet_subset_nonnegOrthant {d : ℕ} (B : HierCube d) : B.toSet ⊆ nonnegOrthant d := by
  intro x hx i
  exact (by positivity : (0 : ℝ) ≤ (B.coord i : ℝ) * 2 ^ B.scale).trans (mem_toSet.1 hx i).1

/-- Every hierarchical dyadic cube is Lebesgue measurable. -/
theorem measurableSet_toSet {d : ℕ} (B : HierCube d) : MeasurableSet B.toSet :=
  TauCeti.measurableSet_dyadicCube B.scale _

/-- The Lebesgue volume of a scale-`j` hierarchical dyadic cube is `(2 ^ j) ^ d`. -/
theorem volume_toSet {d : ℕ} (B : HierCube d) :
    volume B.toSet = ENNReal.ofReal (((2 : ℝ) ^ B.scale) ^ d) := by
  rw [toSet_def]
  simpa [Fintype.card_fin] using TauCeti.volume_dyadicCube B.scale (fun i ↦ (B.coord i : ℤ))

/-- In positive dimension, `HierCube.toSet` is injective. -/
theorem toSet_injective {d : ℕ} [NeZero d] : Function.Injective (toSet (d := d)) := by
  intro B₁ B₂ h
  have hvol : volume B₁.toSet = volume B₂.toSet := congrArg volume h
  rw [volume_toSet, volume_toSet] at hvol
  have hp₁ : (0 : ℝ) < ((2 : ℝ) ^ B₁.scale) ^ d := by positivity
  have hp₂ : (0 : ℝ) < ((2 : ℝ) ^ B₂.scale) ^ d := by positivity
  have hpow : ((2 : ℝ) ^ B₁.scale) ^ d = ((2 : ℝ) ^ B₂.scale) ^ d :=
    (ENNReal.ofReal_eq_ofReal_iff hp₁.le hp₂.le).1 hvol
  have hbase : (2 : ℝ) ^ B₁.scale = (2 : ℝ) ^ B₂.scale :=
    (pow_left_inj₀ (by positivity) (by positivity) (NeZero.ne d)).1 hpow
  have hscale : B₁.scale = B₂.scale := (zpow_right_strictMono₀ one_lt_two).injective hbase
  have hnotdisj : ¬Disjoint B₁.toSet B₂.toSet := by
    intro hd; rw [h] at hd; exact B₂.toSet_nonempty.ne_empty (disjoint_self.1 hd)
  have hcoordZ : (fun i ↦ (B₁.coord i : ℤ)) = (fun i ↦ (B₂.coord i : ℤ)) := by
    by_contra hne; apply hnotdisj
    rw [toSet_def, toSet_def, hscale]; exact TauCeti.disjoint_dyadicCube.2 hne
  ext i
  · exact hscale
  · exact Int.ofNat.inj (congrFun hcoordZ i)

@[simp, grind =]
theorem toSet_eq_iff {d : ℕ} [NeZero d] {B₁ B₂ : HierCube d} : B₁.toSet = B₂.toSet ↔ B₁ = B₂ :=
  toSet_injective.eq_iff

end HierCube

/-- The set of hierarchical dyadic cubes at scale `j : ℤ`. -/
def scaleBlocks (d : ℕ) (j : ℤ) : Set (HierCube d) := {B | B.scale = j}

theorem scaleBlocks_def (d : ℕ) (j : ℤ) : scaleBlocks d j = {B | B.scale = j} := by
  rw [scaleBlocks]

@[simp, grind =]
theorem mem_scaleBlocks {d : ℕ} {j : ℤ} {B : HierCube d} : B ∈ scaleBlocks d j ↔ B.scale = j :=
  Iff.rfl

/-- The unit dyadic cube `[0, 1)^d` at scale `0` and origin coordinates. -/
def unitCube (d : ℕ) : HierCube d := ⟨0, fun _ ↦ 0⟩

@[simp] theorem unitCube_scale (d : ℕ) : (unitCube d).scale = 0 := by rw [unitCube]
@[simp] theorem unitCube_coord (d : ℕ) : (unitCube d).coord = fun _ ↦ 0 := by rw [unitCube]

/-- The origin dyadic cube `[0, 2 ^ j)^d` at scale `j : ℤ`. -/
def originCube (d : ℕ) (j : ℤ) : HierCube d := ⟨j, fun _ ↦ 0⟩

@[simp] theorem originCube_scale (d : ℕ) (j : ℤ) : (originCube d j).scale = j := by rw [originCube]
@[simp] theorem originCube_coord (d : ℕ) (j : ℤ) : (originCube d j).coord = fun _ ↦ 0 := by
  rw [originCube]
@[simp] theorem originCube_zero (d : ℕ) : originCube d 0 = unitCube d := by
  rw [originCube, unitCube]

/-- The origin cubes `[0, 2 ^ n)^d` for `n : ℕ` exhaust the nonnegative orthant `[0, ∞)^d`. -/
theorem iUnion_originCube_toSet (d : ℕ) :
    (⋃ n : ℕ, (originCube d (n : ℤ)).toSet) = nonnegOrthant d := by
  refine Subset.antisymm (iUnion_subset fun n ↦ (originCube d n).toSet_subset_nonnegOrthant) ?_
  intro x hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ i : Fin d, x i) one_lt_two
  refine mem_iUnion.2 ⟨n, HierCube.mem_toSet.2 fun i ↦ ?_⟩
  simp only [originCube_coord, Nat.cast_zero, zero_mul, zero_add, one_mul]
  exact ⟨hx i, lt_of_le_of_lt (Finset.single_le_sum (fun j _ ↦ hx j) (Finset.mem_univ i)) hn⟩

end OrthantAndCubes

section PartialOrder

private lemma dyadicIndex_add_nat {d : ℕ} (k : ℤ) (n : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    TauCeti.dyadicIndex (k + n) x i = TauCeti.dyadicIndex k x i / (2 ^ n : ℤ) := by
  rw [TauCeti.dyadicIndex_apply, TauCeti.dyadicIndex_apply, zpow_add₀ two_ne_zero, zpow_natCast,
    ← div_div]
  exact_mod_cast Int.floor_div_natCast (x i / 2 ^ k) (2 ^ n)

/-- Two cubes at the same scale with distinct identifiers have disjoint realizations. -/
theorem HierCube.disjoint_of_scale_eq_ne {d : ℕ} {B B' : HierCube d}
    (hs : B.scale = B'.scale) (hne : B ≠ B') : Disjoint B.toSet B'.toSet := by
  rw [HierCube.toSet_def, HierCube.toSet_def, hs]
  refine TauCeti.disjoint_dyadicCube.2 fun h ↦ hne ?_
  ext i
  · exact hs
  · exact Int.ofNat.inj (congrFun h i)

section PosDim

variable {d : ℕ} [NeZero d]

/-- In positive dimension, inclusion of cube sets defines a partial order on `HierCube d`. -/
instance instPartialOrderHierCube : PartialOrder (HierCube d) where
  le B B' := B.toSet ⊆ B'.toSet
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁ h₂ := Subset.trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := HierCube.toSet_injective (Subset.antisymm h₁ h₂)

theorem le_iff_toSet_subset {B B' : HierCube d} : B ≤ B' ↔ B.toSet ⊆ B'.toSet := Iff.rfl
theorem lt_iff_toSet_ssubset {B B' : HierCube d} : B < B' ↔ B.toSet ⊂ B'.toSet := Iff.rfl

/-- Containment of cubes implies monotonicity of scales. -/
theorem scale_le_of_le {B B' : HierCube d} (h : B ≤ B') : B.scale ≤ B'.scale := by
  have hvol : volume B.toSet ≤ volume B'.toSet := measure_mono h
  rw [HierCube.volume_toSet, HierCube.volume_toSet] at hvol
  have hp₂ : (0 : ℝ) < ((2 : ℝ) ^ B'.scale) ^ d := by positivity
  have hpow := (ENNReal.ofReal_le_ofReal_iff hp₂.le).1 hvol
  have hbase := le_of_pow_le_pow_left₀ (NeZero.ne d) (by positivity) hpow
  exact (zpow_right_strictMono₀ one_lt_two).le_iff_le.1 hbase

/-- Two cubes at the same scale with one contained in the other are equal. -/
theorem eq_of_le_of_scale_eq {B B' : HierCube d} (h : B ≤ B') (hs : B.scale = B'.scale) :
    B = B' := by
  by_contra hne
  exact B.toSet_nonempty.ne_empty ((HierCube.disjoint_of_scale_eq_ne hs hne).eq_bot_of_le h)

/-- Strict containment of cubes implies strict inequality of scales. -/
theorem scale_lt_of_lt {B B' : HierCube d} (h : B < B') : B.scale < B'.scale :=
  lt_of_le_of_ne (scale_le_of_le h.le) fun hs ↦ h.ne (eq_of_le_of_scale_eq h.le hs)

/-- Coordinate characterization of dyadic containment. -/
theorem le_iff_scale_div {B B' : HierCube d} :
    B ≤ B' ↔
      B.scale ≤ B'.scale ∧ ∀ i, B.coord i / 2 ^ (B'.scale - B.scale).toNat = B'.coord i := by
  constructor
  · intro hle
    have hs : B.scale ≤ B'.scale := scale_le_of_le hle
    refine ⟨hs, fun i ↦ ?_⟩
    obtain ⟨x, hx⟩ := B.toSet_nonempty
    have hx' : x ∈ B'.toSet := hle hx
    rw [HierCube.toSet_def, TauCeti.mem_dyadicCube] at hx hx'
    have hs' : B.scale + ((B'.scale - B.scale).toNat : ℤ) = B'.scale := by omega
    have hidx := dyadicIndex_add_nat B.scale (B'.scale - B.scale).toNat x i
    rw [hs', hx, hx'] at hidx
    dsimp only at hidx
    exact_mod_cast hidx.symm
  · rintro ⟨hs, hdiv⟩ x hx
    rw [HierCube.toSet_def, TauCeti.mem_dyadicCube] at hx ⊢
    ext i
    have hs' : B.scale + ((B'.scale - B.scale).toNat : ℤ) = B'.scale := by omega
    rw [← hs', dyadicIndex_add_nat, congrFun hx i]
    exact_mod_cast hdiv i

/-- Decidable ordering on `HierCube d` via `le_iff_scale_div`. -/
instance instDecidableLEHierCube : DecidableLE (HierCube d) :=
  fun _ _ ↦ decidable_of_iff' _ le_iff_scale_div

/-- Decidable strict ordering on `HierCube d`. -/
instance instDecidableLTHierCube : DecidableLT (HierCube d) :=
  fun _ _ ↦ decidable_of_iff' _ lt_iff_le_not_ge

/-- If `B.scale ≤ B'.scale`, then either `B ≤ B'` or `B` and `B'` are disjoint. -/
theorem subset_or_disjoint_of_scale_le {B B' : HierCube d} (h : B.scale ≤ B'.scale) :
    B ≤ B' ∨ Disjoint B.toSet B'.toSet :=
  TauCeti.dyadicCube_subset_or_disjoint h _ _

/-- Any two hierarchical dyadic cubes are either comparable or disjoint. -/
theorem le_or_disjoint (B B' : HierCube d) : B ≤ B' ∨ B' ≤ B ∨ Disjoint B.toSet B'.toSet := by
  rcases le_total B.scale B'.scale with h | h
  · rcases subset_or_disjoint_of_scale_le h with hle | hdisj
    · exact Or.inl hle
    · exact Or.inr (Or.inr hdisj)
  · rcases subset_or_disjoint_of_scale_le h with hle | hdisj
    · exact Or.inr (Or.inl hle)
    · exact Or.inr (Or.inr hdisj.symm)

/-- Two cubes overlap if and only if they are comparable in `HierCube d`. -/
theorem not_disjoint_iff_comparable {B B' : HierCube d} :
    ¬Disjoint B.toSet B'.toSet ↔ B ≤ B' ∨ B' ≤ B := by
  constructor
  · intro h
    rcases le_or_disjoint B B' with h₁ | h₂ | h₃
    · exact Or.inl h₁
    · exact Or.inr h₂
    · exact absurd h₃ h
  · rintro (h | h) hdisj
    · exact B.toSet_nonempty.ne_empty (hdisj.eq_bot_of_le h)
    · exact B'.toSet_nonempty.ne_empty (hdisj.symm.eq_bot_of_le h)

/-- Two cubes containing a common subcube are comparable. -/
theorem comparable_of_le {A B C : HierCube d} (hCA : C ≤ A) (hCB : C ≤ B) : A ≤ B ∨ B ≤ A := by
  rw [← not_disjoint_iff_comparable]
  intro hdisj
  obtain ⟨x, hx⟩ := C.toSet_nonempty
  exact Set.disjoint_left.1 hdisj (hCA hx) (hCB hx)

end PosDim

end PartialOrder

section TreeStructure

namespace HierCube

/-- The unique parent of a hierarchical dyadic cube, one scale higher. -/
def parent {d : ℕ} (B : HierCube d) : HierCube d := ⟨B.scale + 1, fun i ↦ B.coord i / 2⟩

theorem parent_def {d : ℕ} (B : HierCube d) :
    B.parent = ⟨B.scale + 1, fun i ↦ B.coord i / 2⟩ := by rw [parent]

@[simp] theorem parent_scale {d : ℕ} (B : HierCube d) : B.parent.scale = B.scale + 1 := by
  rw [parent]
@[simp] theorem parent_coord {d : ℕ} (B : HierCube d) (i : Fin d) :
    B.parent.coord i = B.coord i / 2 := by rw [parent]

/-- The `n`-th iterated parent of a hierarchical dyadic cube, `n` scales higher. -/
def iterParent {d : ℕ} (B : HierCube d) (n : ℕ) : HierCube d :=
  ⟨B.scale + n, fun i ↦ B.coord i / 2 ^ n⟩

theorem iterParent_def {d : ℕ} (B : HierCube d) (n : ℕ) :
    B.iterParent n = ⟨B.scale + n, fun i ↦ B.coord i / 2 ^ n⟩ := by rw [iterParent]

@[simp] theorem iterParent_scale {d : ℕ} (B : HierCube d) (n : ℕ) :
    (B.iterParent n).scale = B.scale + n := by rw [iterParent]

@[simp] theorem iterParent_coord {d : ℕ} (B : HierCube d) (n : ℕ) (i : Fin d) :
    (B.iterParent n).coord i = B.coord i / 2 ^ n := by rw [iterParent]

@[simp] theorem iterParent_zero {d : ℕ} (B : HierCube d) : B.iterParent 0 = B := by
  ext i <;> simp

@[simp] theorem iterParent_one {d : ℕ} (B : HierCube d) : B.iterParent 1 = B.parent := by
  ext i <;> simp

/-- Composing iterated parents adds their step counts. -/
theorem iterParent_add {d : ℕ} (B : HierCube d) (m n : ℕ) :
    B.iterParent (m + n) = (B.iterParent m).iterParent n := by
  ext i
  · simp [add_assoc]
  · simp [pow_add, Nat.div_div_eq_div_mul]

/-- The `2 ^ d` dyadic subcubes of `B` one scale below `B`. -/
def children {d : ℕ} (B : HierCube d) : Finset (HierCube d) :=
  Finset.univ.image fun c : Fin d → Fin 2 ↦ ⟨B.scale - 1, fun i ↦ 2 * B.coord i + c i⟩

theorem children_def {d : ℕ} (B : HierCube d) :
    B.children =
      Finset.univ.image fun c : Fin d → Fin 2 ↦ ⟨B.scale - 1, fun i ↦ 2 * B.coord i + c i⟩ := by
  rw [children]

@[simp, grind =]
theorem mem_children {d : ℕ} {B C : HierCube d} : C ∈ B.children ↔ C.parent = B := by
  constructor
  · intro hC
    rw [children_def, Finset.mem_image] at hC
    obtain ⟨c, _, rfl⟩ := hC
    ext i
    · simp
    · simp only [parent_coord]; have hci : (c i : ℕ) < 2 := (c i).isLt; omega
  · intro hCB
    rw [children_def, Finset.mem_image]
    refine ⟨fun i ↦ ⟨C.coord i % 2, Nat.mod_lt _ two_pos⟩, Finset.mem_univ _, ?_⟩
    have hscale : C.scale + 1 = B.scale := congrArg scale hCB
    have hcoord : ∀ i, C.coord i / 2 = B.coord i := fun i ↦ congrFun (congrArg coord hCB) i
    ext i
    · simp only; omega
    · simp only; have hi := hcoord i; omega

/-- Every cube has exactly `2 ^ d` children one scale below it. -/
theorem card_children {d : ℕ} (B : HierCube d) : B.children.card = 2 ^ d := by
  rw [children_def, Finset.card_image_of_injective]
  · simp
  · intro c₁ c₂ h; ext i; have hi := congrFun (congrArg coord h) i; dsimp only at hi; omega

/-- Distinct children of a cube are pairwise disjoint. -/
theorem children_pairwiseDisjoint {d : ℕ} (B : HierCube d) :
    (B.children : Set (HierCube d)).PairwiseDisjoint toSet := by
  intro C₁ hC₁ C₂ hC₂ hne
  have hs₁ : C₁.scale = B.scale - 1 := by
    have := congrArg scale (mem_children.1 (Finset.mem_coe.1 hC₁))
    simp only [parent_scale] at this; omega
  have hs₂ : C₂.scale = B.scale - 1 := by
    have := congrArg scale (mem_children.1 (Finset.mem_coe.1 hC₂))
    simp only [parent_scale] at this; omega
  exact disjoint_of_scale_eq_ne (hs₁.trans hs₂.symm) hne

/-- The union of the children of `B` equals `B`. -/
theorem biUnion_children_toSet {d : ℕ} (B : HierCube d) :
    (⋃ C ∈ B.children, C.toSet) = B.toSet := by
  ext x
  simp only [mem_iUnion, mem_children, exists_prop]
  constructor
  · rintro ⟨C, rfl, hxC⟩
    rw [toSet_def, TauCeti.mem_dyadicCube] at hxC ⊢
    rw [parent_scale, TauCeti.dyadicIndex_add_one, hxC]
    rfl
  · intro hxB
    rw [toSet_def, TauCeti.mem_dyadicCube] at hxB
    have hstep : ∀ i, TauCeti.dyadicIndex (B.scale - 1) x i / 2 = (B.coord i : ℤ) := by
      intro i
      have hadd := congrFun (TauCeti.dyadicIndex_add_one (B.scale - 1) x) i
      have hs : B.scale - 1 + 1 = B.scale := by ring
      rw [hs, hxB] at hadd; exact hadd.symm
    let C : HierCube d := ⟨B.scale - 1, fun i ↦ (TauCeti.dyadicIndex (B.scale - 1) x i).toNat⟩
    refine ⟨C, ?_, ?_⟩
    · ext i
      · simp [C]
      · have hi := hstep i; simp only [parent_coord, C]; omega
    · rw [toSet_def, TauCeti.mem_dyadicCube]; ext i; have hi := hstep i; simp only [C]; omega

section PosDim

variable {d : ℕ} [NeZero d]

/-- Every cube is contained in its parent. -/
theorem le_parent (B : HierCube d) : B ≤ B.parent := by
  rw [le_iff_scale_div]; exact ⟨by simp, fun _ ↦ by simp⟩

/-- Every cube is strictly contained in its parent. -/
theorem lt_parent (B : HierCube d) : B < B.parent := by
  refine lt_of_le_of_ne B.le_parent fun h ↦ ?_
  have hs := congrArg scale h; simp only [parent_scale] at hs; omega

/-- Any cube strictly containing `B` contains `B.parent`. -/
theorem parent_le_of_lt {B B' : HierCube d} (h : B < B') : B.parent ≤ B' := by
  have hs : B.scale + 1 ≤ B'.scale := scale_lt_of_lt h
  rcases comparable_of_le B.le_parent h.le with hle | hge
  · exact hle
  · exact (eq_of_le_of_scale_eq hge (le_antisymm (scale_le_of_le hge) hs)).symm.le

/-- Above `B`, having scale `B.scale + 1` characterizes `B.parent`. -/
theorem scale_eq_add_one_iff {B B' : HierCube d} (h : B ≤ B') :
    B'.scale = B.scale + 1 ↔ B' = B.parent := by
  constructor
  · intro hs
    have hlt : B < B' := lt_of_le_of_ne h fun heq ↦ by rw [heq] at hs; omega
    exact (eq_of_le_of_scale_eq (parent_le_of_lt hlt) (by simp [hs])).symm
  · rintro rfl; simp

/-- Every cube is contained in every iterated parent. -/
theorem le_iterParent (B : HierCube d) (n : ℕ) : B ≤ B.iterParent n := by
  rw [le_iff_scale_div]; exact ⟨by simp, fun _ ↦ by simp⟩

/-- Any cube `B'` above `B` equals the iterated parent of `B` at step `B'.scale - B.scale`. -/
theorem iterParent_eq_of_le {B B' : HierCube d} (h : B ≤ B') :
    B.iterParent (B'.scale - B.scale).toNat = B' := by
  have hs := scale_le_of_le h
  have hdiv := (le_iff_scale_div.1 h).2
  ext i
  · simp only [iterParent_scale]; omega
  · exact hdiv i

/-- For any scale `j ≥ B.scale`, there is a unique cube at scale `j` containing `B`. -/
theorem existsUnique_le_of_scale_le {B : HierCube d} {j : ℤ} (hj : B.scale ≤ j) :
    ∃! B' : HierCube d, B ≤ B' ∧ B'.scale = j := by
  refine ⟨B.iterParent (j - B.scale).toNat, ⟨B.le_iterParent _, by simp; omega⟩, ?_⟩
  rintro B' ⟨hBB', rfl⟩; exact (iterParent_eq_of_le hBB').symm

/-- For any `B < B'`, there is a unique child of `B'` containing `B`. -/
theorem existsUnique_mem_children_ge_of_lt {B B' : HierCube d} (h : B < B') :
    ∃! C ∈ B'.children, B ≤ C := by
  have hs : B.scale ≤ B'.scale - 1 := by have := scale_lt_of_lt h; omega
  obtain ⟨C, ⟨hBC, hCs⟩, huniq⟩ := existsUnique_le_of_scale_le hs
  have hCB' : C ≤ B' := by
    rcases comparable_of_le hBC h.le with h₁ | h₂
    · exact h₁
    · exact absurd (scale_le_of_le h₂) (by omega)
  have hCmem : C ∈ B'.children := by
    rw [mem_children]
    have hlt : C < B' := lt_of_le_of_ne hCB' fun heq ↦ by rw [heq] at hCs; omega
    exact eq_of_le_of_scale_eq (parent_le_of_lt hlt) (by simp [hCs])
  refine ⟨C, ⟨hCmem, hBC⟩, ?_⟩
  rintro C' ⟨hC'mem, hBC'⟩
  have hC's : C'.scale = B'.scale - 1 := by
    have := congrArg scale (mem_children.1 hC'mem); simp only [parent_scale] at this; omega
  exact huniq C' ⟨hBC', hC's⟩

end PosDim

end HierCube

end TreeStructure

end Papers.arxiv_2406_06249
