module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengning Zhang, "On the Elementary Proof
   of the Inverse Erd\H{o}s-Heilbronn Problem", arXiv:2408.13755,
   https://arxiv.org/abs/2408.13755. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ErdosHeilbronn
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.Lattice.Nat

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring

/-!
# Restricted Sumsets, Critical Pairs, Gaps, and Direct Lower Bounds

This module develops the foundational definitions and direct sumset lower bounds for Shengning
Zhang's elementary proof of the inverse Erdős–Heilbronn problem (`arXiv:2408.13755`), reusing
`Finset.restrictedAdd` and `ZMod.erdos_heilbronn_two` from
`PaperLib.Combinatorics.Additive.ErdosHeilbronn` and `ZMod.cauchy_davenport` from Mathlib,
all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_13755.restrictedAdd_eq_add_of_disjoint`,
  `Papers.arxiv_2408_13755.restrictedAdd_singleton_left`,
  `Papers.arxiv_2408_13755.restrictedAdd_singleton_right`,
  `Papers.arxiv_2408_13755.card_restrictedAdd_singleton_left`,
  `Papers.arxiv_2408_13755.card_restrictedAdd_singleton_right`,
  `Papers.arxiv_2408_13755.card_restrictedAdd_singleton_left_of_mem`,
  `Papers.arxiv_2408_13755.card_restrictedAdd_singleton_left_of_notMem`,
  `Papers.arxiv_2408_13755.card_restrictedAdd_singleton_right_of_mem`,
  `Papers.arxiv_2408_13755.card_restrictedAdd_singleton_right_of_notMem`,
  `Papers.arxiv_2408_13755.restrictedAdd_image_add_const`,
  `Papers.arxiv_2408_13755.card_restrictedAdd_image_add_const`,
  `Papers.arxiv_2408_13755.restrictedAdd_image_mul_left`,
  `Papers.arxiv_2408_13755.restrictedAdd_image_mul_sub`,
  `Papers.arxiv_2408_13755.card_restrictedAdd_image_mul_sub`: disjointness, singleton, and
  affine-transformation identities for `Finset.restrictedAdd`.
- `Papers.arxiv_2408_13755.IsCriticalPair`: predicate stating `2 ≤ #A`, `2 ≤ #B`, and
  `(#(A.restrictedAdd B) : ℤ) = (#A : ℤ) + (#B : ℤ) - 3`, along with
  `isCriticalPair_iff_card_eq_of_nonempty` and affine-invariance equivalences.
- `Papers.arxiv_2408_13755.IsStandardSet`, `Papers.arxiv_2408_13755.IsStandardPair`:
  arithmetic progressions of length `#A ≥ 2` with nonzero step and equal pairs thereof, including
  the positive-step characterization `isStandardSet_int_iff_pos_step` over `ℤ`.
- `Papers.arxiv_2408_13755.IsAddGenerator`, `Papers.arxiv_2408_13755.IsGap`,
  `Papers.arxiv_2408_13755.gapLength`, `Papers.arxiv_2408_13755.gapLengths`,
  `Papers.arxiv_2408_13755.longestGapLength`,
  `Papers.arxiv_2408_13755.le_longestGapLength_iff_exists_isGap`: additive generators and gaps
  with respect to a step `d` in `ZMod p`, together with boundedness, nonemptiness, attainment,
  periodicity, and affine-invariance properties of the longest gap length.
- `Papers.arxiv_2408_13755.card_add_ge_of_nonempty`,
  `Papers.arxiv_2408_13755.card_add_ge_nat_of_nonempty`,
  `Papers.arxiv_2408_13755.card_restrictedAdd_ge_of_nonempty`,
  `Papers.arxiv_2408_13755.card_restrictedAdd_ge_nat_of_nonempty`,
  `Papers.arxiv_2408_13755.example_int_sumset_lower_bounds`: lower bounds on `#(A + B)` and
  `#(A.restrictedAdd B)` for nonempty finite subsets of `ℤ`, with a concrete witness.

## Source correspondence

- Section 1 (`main.tex`, line 82): Alon–Nathanson–Ruzsa restricted sumset inequality in `ℤ/pℤ`,
  reused directly via `ZMod.erdos_heilbronn_ne_card` and `ZMod.erdos_heilbronn_two`.
- Section 2, Item 2 (`main.tex`, line 115): `Finset.restrictedAdd` and auxiliary singleton/affine
  API lemmas.
- Section 2, Item 3 (`main.tex`, line 119): `IsCriticalPair` and its equivalences.
- Section 2, Items 4–5 (`main.tex`, lines 122–125): `IsStandardSet`,
  `isStandardSet_int_iff_pos_step`, and `IsStandardPair`.
- Section 2, Item 6 (`main.tex`, line 128): `IsAddGenerator`, `IsGap`, `gapLength`, `gapLengths`,
  and `longestGapLength`.
- Section 4, Lemma 1 (`main.tex`, lines 235–242): `card_add_ge_of_nonempty` and
  `card_add_ge_nat_of_nonempty`.
- Section 4, Lemma 2 (`main.tex`, lines 244–251): `card_restrictedAdd_ge_of_nonempty` and
  `card_restrictedAdd_ge_nat_of_nonempty`.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2408_13755

/-! ### Auxiliary restricted sumset API -/

section RestrictedSumset

/-- When `A` and `B` are disjoint, the restricted sumset coincides with `A + B`. -/
lemma restrictedAdd_eq_add_of_disjoint {G : Type*} [DecidableEq G] [Add G] {A B : Finset G}
    (h : Disjoint A B) : A.restrictedAdd B = A + B := by
  ext x; simp only [Finset.mem_restrictedAdd, Finset.mem_add]
  exact ⟨fun ⟨a, ha, b, hb, _, hx⟩ ↦ ⟨a, ha, b, hb, hx⟩,
    fun ⟨a, ha, b, hb, hx⟩ ↦ ⟨a, ha, b, hb, fun hab ↦ Finset.disjoint_left.mp h ha (hab ▸ hb), hx⟩⟩

/-- Explicit image description of `({a} : Finset G).restrictedAdd B`. -/
lemma restrictedAdd_singleton_left {G : Type*} [DecidableEq G] [Add G] (a : G) (B : Finset G) :
    ({a} : Finset G).restrictedAdd B = (B.erase a).image (a + ·) := by
  ext x; simp only [Finset.mem_restrictedAdd, Finset.mem_singleton, exists_eq_left,
    Finset.mem_image, Finset.mem_erase, ne_comm]; tauto

/-- Explicit image description of `A.restrictedAdd {b}`. -/
lemma restrictedAdd_singleton_right {G : Type*} [DecidableEq G] [Add G] (A : Finset G) (b : G) :
    A.restrictedAdd {b} = (A.erase b).image (· + b) := by
  ext x; simp only [Finset.mem_restrictedAdd, Finset.mem_singleton, exists_eq_left,
    Finset.mem_image, Finset.mem_erase]; tauto

/-- Cardinality of `({a} : Finset G).restrictedAdd B` under left additive cancellation. -/
lemma card_restrictedAdd_singleton_left {G : Type*} [DecidableEq G] [Add G] [IsLeftCancelAdd G]
    (a : G) (B : Finset G) : #(({a} : Finset G).restrictedAdd B) = #(B.erase a) := by
  rw [restrictedAdd_singleton_left, Finset.card_image_of_injective _ (add_right_injective a)]

/-- Cardinality of `A.restrictedAdd {b}` under right additive cancellation. -/
lemma card_restrictedAdd_singleton_right {G : Type*} [DecidableEq G] [Add G] [IsRightCancelAdd G]
    (A : Finset G) (b : G) : #(A.restrictedAdd {b}) = #(A.erase b) := by
  rw [restrictedAdd_singleton_right, Finset.card_image_of_injective _ (add_left_injective b)]

/-- Cardinality of `({a} : Finset G).restrictedAdd B` when `a ∈ B`. -/
lemma card_restrictedAdd_singleton_left_of_mem {G : Type*} [DecidableEq G] [Add G]
    [IsLeftCancelAdd G] {a : G} {B : Finset G} (ha : a ∈ B) :
    #(({a} : Finset G).restrictedAdd B) = #B - 1 := by
  rw [card_restrictedAdd_singleton_left, Finset.card_erase_of_mem ha]

/-- Cardinality of `({a} : Finset G).restrictedAdd B` when `a ∉ B`. -/
lemma card_restrictedAdd_singleton_left_of_notMem {G : Type*} [DecidableEq G] [Add G]
    [IsLeftCancelAdd G] {a : G} {B : Finset G} (ha : a ∉ B) :
    #(({a} : Finset G).restrictedAdd B) = #B := by
  rw [card_restrictedAdd_singleton_left, Finset.erase_eq_of_notMem ha]

/-- Cardinality of `A.restrictedAdd {b}` when `b ∈ A`. -/
lemma card_restrictedAdd_singleton_right_of_mem {G : Type*} [DecidableEq G] [Add G]
    [IsRightCancelAdd G] {A : Finset G} {b : G} (hb : b ∈ A) :
    #(A.restrictedAdd {b}) = #A - 1 := by
  rw [card_restrictedAdd_singleton_right, Finset.card_erase_of_mem hb]

/-- Cardinality of `A.restrictedAdd {b}` when `b ∉ A`. -/
lemma card_restrictedAdd_singleton_right_of_notMem {G : Type*} [DecidableEq G] [Add G]
    [IsRightCancelAdd G] {A : Finset G} {b : G} (hb : b ∉ A) :
    #(A.restrictedAdd {b}) = #A := by
  rw [card_restrictedAdd_singleton_right, Finset.erase_eq_of_notMem hb]

/-- Translating both `A` and `B` by `c` shifts `A.restrictedAdd B` by `c + c`. -/
lemma restrictedAdd_image_add_const {G : Type*} [DecidableEq G] [AddCommGroup G]
    (A B : Finset G) (c : G) :
    (A.image (· + c)).restrictedAdd (B.image (· + c)) =
      (A.restrictedAdd B).image (· + (c + c)) := by
  ext x; simp only [Finset.mem_restrictedAdd, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hne, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, fun h ↦ hne (congrArg (· + c) h), rfl⟩, add_add_add_comm a b c c⟩
  · rintro ⟨_, ⟨a, ha, b, hb, hne, rfl⟩, rfl⟩
    exact ⟨a + c, ⟨a, ha, rfl⟩, b + c, ⟨b, hb, rfl⟩, fun h ↦ hne (add_right_cancel h),
      (add_add_add_comm a b c c).symm⟩

/-- Translating both `A` and `B` by `c` preserves `#(A.restrictedAdd B)`. -/
lemma card_restrictedAdd_image_add_const {G : Type*} [DecidableEq G] [AddCommGroup G]
    (A B : Finset G) (c : G) :
    #((A.image (· + c)).restrictedAdd (B.image (· + c))) = #(A.restrictedAdd B) := by
  rw [restrictedAdd_image_add_const,
    Finset.card_image_of_injective _ (add_left_injective (c + c))]

private lemma mul_left_injective_of_ne_zero {R : Type*} [Ring R] [NoZeroDivisors R] {d : R}
    (hd : d ≠ 0) : Function.Injective (d * ·) := fun x y hxy ↦ by
  change d * x = d * y at hxy
  have hsub : d * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hd)

/-- Left-scaling both `A` and `B` by a nonzero element `d` in a ring with no zero divisors scales
`A.restrictedAdd B` by `d`. -/
lemma restrictedAdd_image_mul_left {R : Type*} [DecidableEq R] [Ring R] [NoZeroDivisors R]
    (A B : Finset R) {d : R} (hd : d ≠ 0) :
    (A.image (d * ·)).restrictedAdd (B.image (d * ·)) =
      (A.restrictedAdd B).image (d * ·) := by
  have hinj := mul_left_injective_of_ne_zero hd
  ext x; simp only [Finset.mem_restrictedAdd, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hne, h⟩ ↦
      ⟨a + b, ⟨a, ha, b, hb, fun hab ↦ hne (congrArg (d * ·) hab), rfl⟩, (mul_add d a b).trans h⟩,
    fun ⟨_, ⟨a, ha, b, hb, hne, rfl⟩, h⟩ ↦
      ⟨d * a, ⟨a, ha, rfl⟩, d * b, ⟨b, hb, rfl⟩, fun hab ↦ hne (hinj hab),
        (mul_add d a b).symm.trans h⟩⟩

/-- Applying `x ↦ d * (x - τ)` (`d ≠ 0`) to both `A` and `B` maps `A.restrictedAdd B` by
`s ↦ d * (s - (τ + τ))`. -/
lemma restrictedAdd_image_mul_sub {R : Type*} [DecidableEq R] [Ring R] [NoZeroDivisors R]
    (A B : Finset R) {d : R} (hd : d ≠ 0) (τ : R) :
    (A.image (fun x ↦ d * (x - τ))).restrictedAdd (B.image (fun x ↦ d * (x - τ))) =
      (A.restrictedAdd B).image (fun s ↦ d * (s - (τ + τ))) := by
  have hcomp : ∀ S : Finset R, S.image (fun x ↦ d * (x - τ)) = (S.image (· - τ)).image (d * ·) :=
    fun S ↦ by rw [Finset.image_image]; rfl
  rw [hcomp A, hcomp B, restrictedAdd_image_mul_left _ _ hd]
  have hsub : (A.image (· - τ)).restrictedAdd (B.image (· - τ)) =
      (A.restrictedAdd B).image (· - (τ + τ)) := by
    simpa only [sub_eq_add_neg, neg_add_rev] using restrictedAdd_image_add_const A B (-τ)
  rw [hsub, Finset.image_image]
  rfl

/-- Applying `x ↦ d * (x - τ)` (`d ≠ 0`) to both `A` and `B` preserves `#(A.restrictedAdd B)`. -/
lemma card_restrictedAdd_image_mul_sub {R : Type*} [DecidableEq R] [Ring R] [NoZeroDivisors R]
    (A B : Finset R) {d : R} (hd : d ≠ 0) (τ : R) :
    #((A.image (fun x ↦ d * (x - τ))).restrictedAdd (B.image (fun x ↦ d * (x - τ)))) =
      #(A.restrictedAdd B) := by
  have hinj : Function.Injective (fun s : R ↦ d * (s - (τ + τ))) :=
    (mul_left_injective_of_ne_zero hd).comp sub_left_injective
  rw [restrictedAdd_image_mul_sub A B hd τ, Finset.card_image_of_injective _ hinj]

end RestrictedSumset

/-! ### Critical pairs -/

section CriticalPair

/-- Two finite sets `A` and `B` form a *critical pair* if `2 ≤ #A`, `2 ≤ #B`, and
`(#(A.restrictedAdd B) : ℤ) = (#A : ℤ) + (#B : ℤ) - 3`. -/
def IsCriticalPair {G : Type*} [DecidableEq G] [Add G] (A B : Finset G) : Prop :=
  2 ≤ #A ∧ 2 ≤ #B ∧ (#(A.restrictedAdd B) : ℤ) = (#A : ℤ) + (#B : ℤ) - 3

/-- Definitional unfolding of `IsCriticalPair`. -/
lemma isCriticalPair_def {G : Type*} [DecidableEq G] [Add G] (A B : Finset G) :
    IsCriticalPair A B ↔
      2 ≤ #A ∧ 2 ≤ #B ∧ (#(A.restrictedAdd B) : ℤ) = (#A : ℤ) + (#B : ℤ) - 3 := Iff.rfl

/-- Characterization of `IsCriticalPair`. -/
@[simp, grind =]
lemma isCriticalPair_iff {G : Type*} [DecidableEq G] [Add G] {A B : Finset G} :
    IsCriticalPair A B ↔
      2 ≤ #A ∧ 2 ≤ #B ∧ (#(A.restrictedAdd B) : ℤ) = (#A : ℤ) + (#B : ℤ) - 3 := Iff.rfl

/-- The left set of a critical pair has cardinality at least `2`. -/
lemma IsCriticalPair.two_le_card_left {G : Type*} [DecidableEq G] [Add G] {A B : Finset G}
    (h : IsCriticalPair A B) : 2 ≤ #A := h.1

/-- The right set of a critical pair has cardinality at least `2`. -/
lemma IsCriticalPair.two_le_card_right {G : Type*} [DecidableEq G] [Add G] {A B : Finset G}
    (h : IsCriticalPair A B) : 2 ≤ #B := h.2.1

/-- Restricted-sumset cardinality identity in `ℤ` for a critical pair. -/
lemma IsCriticalPair.card_restrictedAdd_eq {G : Type*} [DecidableEq G] [Add G] {A B : Finset G}
    (h : IsCriticalPair A B) : (#(A.restrictedAdd B) : ℤ) = (#A : ℤ) + (#B : ℤ) - 3 := h.2.2

/-- Restricted-sumset cardinality identity in `ℕ` for a critical pair. -/
lemma IsCriticalPair.card_restrictedAdd_eq_nat {G : Type*} [DecidableEq G] [Add G]
    {A B : Finset G} (h : IsCriticalPair A B) : #(A.restrictedAdd B) = #A + #B - 3 := by
  have := h.two_le_card_left; have := h.two_le_card_right; have := h.card_restrictedAdd_eq; omega

/-- The left set of a critical pair is nonempty. -/
lemma IsCriticalPair.nonempty_left {G : Type*} [DecidableEq G] [Add G] {A B : Finset G}
    (h : IsCriticalPair A B) : A.Nonempty :=
  Finset.card_pos.mp (by have := h.two_le_card_left; omega)

/-- The right set of a critical pair is nonempty. -/
lemma IsCriticalPair.nonempty_right {G : Type*} [DecidableEq G] [Add G] {A B : Finset G}
    (h : IsCriticalPair A B) : B.Nonempty :=
  Finset.card_pos.mp (by have := h.two_le_card_right; omega)

/-- Symmetry of `IsCriticalPair` in an additive commutative magma. -/
lemma IsCriticalPair.symm {G : Type*} [DecidableEq G] [AddCommMagma G] {A B : Finset G}
    (h : IsCriticalPair A B) : IsCriticalPair B A :=
  ⟨h.two_le_card_right, h.two_le_card_left, by
    rw [Finset.restrictedAdd_comm, h.card_restrictedAdd_eq]; ring⟩

/-- Symmetry equivalence for `IsCriticalPair` in an additive commutative magma. -/
lemma isCriticalPair_comm {G : Type*} [DecidableEq G] [AddCommMagma G] {A B : Finset G} :
    IsCriticalPair A B ↔ IsCriticalPair B A :=
  ⟨IsCriticalPair.symm, IsCriticalPair.symm⟩

/-- For nonempty subsets `A` and `B` of an additive group, the lower bounds `2 ≤ #A` and `2 ≤ #B`
follow automatically from `(#(A.restrictedAdd B) : ℤ) = (#A : ℤ) + (#B : ℤ) - 3`. -/
theorem isCriticalPair_iff_card_eq_of_nonempty {G : Type*} [DecidableEq G] [AddGroup G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    IsCriticalPair A B ↔ (#(A.restrictedAdd B) : ℤ) = (#A : ℤ) + (#B : ℤ) - 3 := by
  refine ⟨IsCriticalPair.card_restrictedAdd_eq, fun hcard ↦ ?_⟩
  have hA_pos : 1 ≤ #A := hA.card_pos
  have hB_pos : 1 ≤ #B := hB.card_pos
  have hA2 : 2 ≤ #A := by
    by_contra hlt
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : #A = 1)
    have := card_restrictedAdd_singleton_left a B
    have : #B - 1 ≤ #(B.erase a) := Finset.pred_card_le_card_erase
    simp only [Finset.card_singleton] at hcard; omega
  have hB2 : 2 ≤ #B := by
    by_contra hlt
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (by omega : #B = 1)
    have := card_restrictedAdd_singleton_right A b
    have : #A - 1 ≤ #(A.erase b) := Finset.pred_card_le_card_erase
    simp only [Finset.card_singleton] at hcard; omega
  exact ⟨hA2, hB2, hcard⟩

/-- Affine invariance of `IsCriticalPair` under `x ↦ d * (x - τ)` (`d ≠ 0`) in any ring with no
zero divisors (such as `ℤ` or `ZMod p` for prime `p`). -/
theorem isCriticalPair_image_mul_sub_iff {R : Type*} [DecidableEq R] [Ring R] [NoZeroDivisors R]
    {A B : Finset R} {d : R} (hd : d ≠ 0) (τ : R) :
    IsCriticalPair (A.image (fun x ↦ d * (x - τ))) (B.image (fun x ↦ d * (x - τ))) ↔
      IsCriticalPair A B := by
  have hinj : Function.Injective (fun x : R ↦ d * (x - τ)) :=
    (mul_left_injective_of_ne_zero hd).comp sub_left_injective
  simp only [isCriticalPair_iff, card_restrictedAdd_image_mul_sub A B hd τ,
    Finset.card_image_of_injective _ hinj]

/-- Affine invariance of `IsCriticalPair` under `x ↦ d * (x - τ)` (`d ≠ 0`) in `ZMod p` for prime
`p`. -/
theorem isCriticalPair_zmod_image_mul_sub_iff {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
    {d : ZMod p} (hd : d ≠ 0) (τ : ZMod p) :
    IsCriticalPair (A.image (fun x ↦ d * (x - τ))) (B.image (fun x ↦ d * (x - τ))) ↔
      IsCriticalPair A B :=
  isCriticalPair_image_mul_sub_iff hd τ

end CriticalPair

/-! ### Standard sets and standard pairs -/

section StandardSet

/-- A finite subset `A` of an additive commutative monoid is a *standard set* if `2 ≤ #A` and `A`
is an arithmetic progression `{τ + i • d : 0 ≤ i < #A}` with nonzero step `d ≠ 0`. -/
def IsStandardSet {G : Type*} [DecidableEq G] [AddCommMonoid G] (A : Finset G) : Prop :=
  2 ≤ #A ∧ ∃ τ d : G, d ≠ 0 ∧ A = (Finset.range #A).image (fun i ↦ τ + i • d)

/-- Definitional unfolding of `IsStandardSet`. -/
lemma isStandardSet_def {G : Type*} [DecidableEq G] [AddCommMonoid G] (A : Finset G) :
    IsStandardSet A ↔
      2 ≤ #A ∧ ∃ τ d : G, d ≠ 0 ∧ A = (Finset.range #A).image (fun i ↦ τ + i • d) := Iff.rfl

/-- Characterization of `IsStandardSet`. -/
@[simp, grind =]
lemma isStandardSet_iff {G : Type*} [DecidableEq G] [AddCommMonoid G] {A : Finset G} :
    IsStandardSet A ↔
      2 ≤ #A ∧ ∃ τ d : G, d ≠ 0 ∧ A = (Finset.range #A).image (fun i ↦ τ + i • d) := Iff.rfl

/-- A standard set has cardinality at least `2`. -/
lemma IsStandardSet.two_le_card {G : Type*} [DecidableEq G] [AddCommMonoid G] {A : Finset G}
    (h : IsStandardSet A) : 2 ≤ #A := h.1

/-- Every standard set is nonempty. -/
lemma IsStandardSet.nonempty {G : Type*} [DecidableEq G] [AddCommMonoid G] {A : Finset G}
    (h : IsStandardSet A) : A.Nonempty :=
  Finset.card_pos.mp (by have := h.two_le_card; omega)

/-- Over `ℤ`, a finite set `A` is a standard set if and only if `2 ≤ #A` and `A` can be written as
an arithmetic progression `{τ + i * d : 0 ≤ i < #A}` with strictly positive step `0 < d`. -/
theorem isStandardSet_int_iff_pos_step {A : Finset ℤ} :
    IsStandardSet A ↔
      2 ≤ #A ∧ ∃ τ d : ℤ, 0 < d ∧ A = (Finset.range #A).image (fun i : ℕ ↦ τ + (i : ℤ) * d) := by
  refine ⟨fun ⟨hcard, τ, d, hd, hA⟩ ↦ ⟨hcard, ?_⟩, fun ⟨hcard, τ, d, hd, hA⟩ ↦
    ⟨hcard, τ, d, ne_of_gt hd, by simpa only [nsmul_eq_mul] using hA⟩⟩
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · let m : ℕ := #A
    have hm_eq : #A = m := rfl
    have hA_m : A = (Finset.range m).image (fun i : ℕ ↦ τ + (i : ℤ) * d) := by
      simpa only [nsmul_eq_mul, hm_eq] using hA
    refine ⟨τ + ((m - 1 : ℕ) : ℤ) * d, -d, by omega, ?_⟩
    rw [hm_eq, hA_m]; ext x; simp only [Finset.mem_image, Finset.mem_range]
    have hrev : ∀ k < m, τ + ((m - 1 : ℕ) : ℤ) * d + ((m - 1 - k : ℕ) : ℤ) * (-d) =
        τ + (k : ℤ) * d := fun k hk ↦ by
      have hsub : ((m - 1 - k : ℕ) : ℤ) = ((m - 1 : ℕ) : ℤ) - (k : ℤ) := by omega
      rw [hsub]; ring
    refine ⟨fun ⟨i, hi, hx⟩ ↦ ⟨m - 1 - i, by omega, (hrev i hi).trans hx⟩,
      fun ⟨j, hj, hx⟩ ↦ ⟨m - 1 - j, by omega, ?_⟩⟩
    have hinv : m - 1 - (m - 1 - j) = j := by omega
    rw [← hx, ← hrev (m - 1 - j) (by omega), hinv]
  · exact ⟨τ, d, hpos, by simpa only [nsmul_eq_mul] using hA⟩

/-- Two finite sets `A` and `B` form a *standard pair* if both are standard sets and `A = B`. -/
def IsStandardPair {G : Type*} [DecidableEq G] [AddCommMonoid G] (A B : Finset G) : Prop :=
  IsStandardSet A ∧ IsStandardSet B ∧ A = B

/-- Definitional unfolding of `IsStandardPair`. -/
lemma isStandardPair_def {G : Type*} [DecidableEq G] [AddCommMonoid G] (A B : Finset G) :
    IsStandardPair A B ↔ IsStandardSet A ∧ IsStandardSet B ∧ A = B := Iff.rfl

/-- Simplified characterization of `IsStandardPair`. -/
@[simp, grind =]
lemma isStandardPair_iff {G : Type*} [DecidableEq G] [AddCommMonoid G] {A B : Finset G} :
    IsStandardPair A B ↔ IsStandardSet A ∧ A = B :=
  ⟨fun ⟨hA, _, hAB⟩ ↦ ⟨hA, hAB⟩, fun ⟨hA, hAB⟩ ↦ ⟨hA, hAB ▸ hA, hAB⟩⟩

/-- Symmetry of `IsStandardPair`. -/
lemma IsStandardPair.symm {G : Type*} [DecidableEq G] [AddCommMonoid G] {A B : Finset G}
    (h : IsStandardPair A B) : IsStandardPair B A :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Symmetry equivalence for `IsStandardPair`. -/
lemma isStandardPair_comm {G : Type*} [DecidableEq G] [AddCommMonoid G] {A B : Finset G} :
    IsStandardPair A B ↔ IsStandardPair B A :=
  ⟨IsStandardPair.symm, IsStandardPair.symm⟩

end StandardSet

/-! ### Additive generators and gaps in `ZMod p` -/

section Gaps

/-- An element `d` of an additive group `G` is an *additive generator* if the cyclic subgroup
`AddSubgroup.zmultiples d` equals `⊤`. -/
def IsAddGenerator {G : Type*} [AddGroup G] (d : G) : Prop :=
  AddSubgroup.zmultiples d = ⊤

/-- Definitional unfolding of `IsAddGenerator`. -/
lemma isAddGenerator_def {G : Type*} [AddGroup G] (d : G) :
    IsAddGenerator d ↔ AddSubgroup.zmultiples d = ⊤ := Iff.rfl

/-- Subgroup characterization of `IsAddGenerator`. -/
@[grind =]
lemma isAddGenerator_iff {G : Type*} [AddGroup G] {d : G} :
    IsAddGenerator d ↔ AddSubgroup.zmultiples d = ⊤ := Iff.rfl

/-- In `ZMod p` for prime `p`, `d` is an additive generator if and only if `d ≠ 0`. -/
@[simp, grind =]
theorem isAddGenerator_zmod_iff {p : ℕ} [Fact p.Prime] {d : ZMod p} :
    IsAddGenerator d ↔ d ≠ 0 := by
  rw [isAddGenerator_def]
  refine ⟨fun htop h0 ↦ ?_, fun hd ↦ eq_top_iff.mpr fun x _ ↦ AddSubgroup.mem_zmultiples_iff.mpr
    ⟨((x * d⁻¹).val : ℤ), by
      rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hd]⟩⟩
  subst h0
  have hmem : (1 : ZMod p) ∈ AddSubgroup.zmultiples (0 : ZMod p) := by rw [htop]; trivial
  rw [AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at hmem
  exact one_ne_zero hmem

/-- The interval `[m, n]` is a *gap* in `X ⊆ ZMod p` with respect to `d` if `m ≤ n` and
`r • d ∉ X` for every integer `r ∈ [m, n]`. -/
def IsGap {p : ℕ} (X : Finset (ZMod p)) (d : ZMod p) (m n : ℕ) : Prop :=
  m ≤ n ∧ ∀ r ∈ Finset.Icc m n, r • d ∉ X

/-- Definitional unfolding of `IsGap`. -/
lemma isGap_def {p : ℕ} (X : Finset (ZMod p)) (d : ZMod p) (m n : ℕ) :
    IsGap X d m n ↔ m ≤ n ∧ ∀ r ∈ Finset.Icc m n, r • d ∉ X := Iff.rfl

/-- Characterization of `IsGap`. -/
@[simp, grind =]
lemma isGap_iff {p : ℕ} {X : Finset (ZMod p)} {d : ZMod p} {m n : ℕ} :
    IsGap X d m n ↔ m ≤ n ∧ ∀ r ∈ Finset.Icc m n, r • d ∉ X := Iff.rfl

/-- The length `n + 1 - m` of an index interval `[m, n]`. -/
@[expose] def gapLength (m n : ℕ) : ℕ := n + 1 - m

/-- Definitional unfolding of `gapLength`. -/
lemma gapLength_def (m n : ℕ) : gapLength m n = n + 1 - m := rfl

/-- Evaluation of `gapLength`. -/
@[simp, grind =]
lemma gapLength_apply (m n : ℕ) : gapLength m n = n + 1 - m := rfl

/-- When `m ≤ n`, `gapLength m n` equals `n - m + 1`. -/
lemma gapLength_eq_sub_add_one {m n : ℕ} (h : m ≤ n) : gapLength m n = n - m + 1 := by
  rw [gapLength_apply]; omega

/-- The set of lengths of all gaps in `X ⊆ ZMod p` with respect to `d`. -/
@[expose] def gapLengths {p : ℕ} (X : Finset (ZMod p)) (d : ZMod p) : Set ℕ :=
  {k : ℕ | ∃ m n : ℕ, IsGap X d m n ∧ gapLength m n = k}

/-- Definitional unfolding of `gapLengths`. -/
lemma gapLengths_def {p : ℕ} (X : Finset (ZMod p)) (d : ZMod p) :
    gapLengths X d = {k : ℕ | ∃ m n : ℕ, IsGap X d m n ∧ gapLength m n = k} := rfl

/-- Membership characterization for `gapLengths`. -/
@[simp, grind =]
lemma mem_gapLengths {p : ℕ} {X : Finset (ZMod p)} {d : ZMod p} {k : ℕ} :
    k ∈ gapLengths X d ↔ ∃ m n : ℕ, IsGap X d m n ∧ gapLength m n = k := Iff.rfl

/-- The supremum of lengths of gaps in `X ⊆ ZMod p` with respect to `d`. -/
@[expose] noncomputable def longestGapLength {p : ℕ} (X : Finset (ZMod p)) (d : ZMod p) : ℕ :=
  sSup (gapLengths X d)

/-- Definitional unfolding of `longestGapLength`. -/
lemma longestGapLength_def {p : ℕ} (X : Finset (ZMod p)) (d : ZMod p) :
    longestGapLength X d = sSup (gapLengths X d) := rfl

private lemma injOn_nsmul_Icc_of_le_prime {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {a b : ℕ} (hlen : b + 1 - a ≤ p) :
    Set.InjOn (fun r : ℕ ↦ r • d) (Finset.Icc a b : Set ℕ) := by
  intro r₁ hr₁ r₂ hr₂ heq
  simp only [Finset.coe_Icc, Set.mem_Icc] at hr₁ hr₂
  simp only [nsmul_eq_mul] at heq
  have hcast : (r₁ : ZMod p) = (r₂ : ZMod p) := mul_right_cancel₀ hd heq
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · exact (this hr₂ hr₁ heq.symm hcast.symm (by omega)).symm
  have hsub : ((r₂ - r₁ : ℕ) : ZMod p) = 0 := add_left_cancel (a := (r₁ : ZMod p)) <| by
    rw [← Nat.cast_add, Nat.add_sub_of_le hle, add_zero, hcast]
  have hzero := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp hsub) (by omega)
  omega

/-- Every gap with respect to a nonzero step `d` in a nonempty subset `X ⊆ ZMod p` has length at
most `p - #X`. -/
theorem gapLength_le_sub_card_of_isGap {p : ℕ} [Fact p.Prime] {X : Finset (ZMod p)}
    (hX : X.Nonempty) {d : ZMod p} (hd : d ≠ 0) {m n : ℕ} (hgap : IsGap X d m n) :
    gapLength m n ≤ p - #X := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rcases hgap with ⟨hmn, hnotMem⟩
  have hlt_p : n + 1 - m < p := by
    by_contra hge
    let I : Finset ℕ := Finset.Icc m (m + p - 1)
    have hI_sub : I ⊆ Finset.Icc m n := fun r hr ↦ by simp only [I, Finset.mem_Icc] at hr ⊢; omega
    have hinj := injOn_nsmul_Icc_of_le_prime hd (a := m) (b := m + p - 1) (by omega)
    have hcard_img : #(I.image (fun r : ℕ ↦ r • d)) = p := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
    have huniv : I.image (fun r : ℕ ↦ r • d) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [ZMod.card p] using hcard_img)
    obtain ⟨x, hx⟩ := hX
    rcases Finset.mem_image.mp (huniv.symm ▸ Finset.mem_univ x) with ⟨r, hr, rfl⟩
    exact hnotMem r (hI_sub hr) hx
  let Y : Finset (ZMod p) := (Finset.Icc m n).image (fun r : ℕ ↦ r • d)
  have hcard_Y : #Y = n + 1 - m := by
    rw [Finset.card_image_of_injOn (injOn_nsmul_Icc_of_le_prime hd (Nat.le_of_lt hlt_p)),
      Nat.card_Icc]
  have hdisj : Disjoint Y X := Finset.disjoint_left.mpr fun _ hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩; exact hnotMem r hr
  have hsum : #Y + #X ≤ p := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [ZMod.card p] using Finset.card_le_univ (Y ∪ X)
  rw [gapLength_apply]; omega

/-- For a nonempty subset `X ⊆ ZMod p` and `d ≠ 0`, the set `gapLengths X d` is bounded above. -/
theorem bddAbove_gapLengths {p : ℕ} [Fact p.Prime] {X : Finset (ZMod p)} (hX : X.Nonempty)
    {d : ZMod p} (hd : d ≠ 0) : BddAbove (gapLengths X d) :=
  ⟨p - #X, fun _ ⟨_, _, hgap, hk⟩ ↦ hk ▸ gapLength_le_sub_card_of_isGap hX hd hgap⟩

/-- For a proper subset `X ⊆ ZMod p` (`#X < p`) and `d ≠ 0`, `gapLengths X d` is nonempty. -/
theorem nonempty_gapLengths {p : ℕ} [Fact p.Prime] {X : Finset (ZMod p)} (hX : #X < p)
    {d : ZMod p} (hd : d ≠ 0) : (gapLengths X d).Nonempty := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let I : Finset ℕ := Finset.Icc 0 (p - 1)
  have hcard_img : #(I.image (fun r : ℕ ↦ r • d)) = p := by
    rw [Finset.card_image_of_injOn (injOn_nsmul_Icc_of_le_prime hd (by omega)), Nat.card_Icc]; omega
  have hex : ∃ y ∈ I.image (fun r : ℕ ↦ r • d), y ∉ X := by
    by_contra! hsub; have := Finset.card_le_card hsub; omega
  rcases hex with ⟨_, hy_img, hy_notMem⟩
  rcases Finset.mem_image.mp hy_img with ⟨r, _, rfl⟩
  refine ⟨1, r, r, ⟨le_rfl, fun u hu ↦ ?_⟩, by simp⟩
  rw [Finset.Icc_self, Finset.mem_singleton] at hu; rwa [hu]

/-- Every gap length in a nonempty subset `X ⊆ ZMod p` (`d ≠ 0`) is at most
`longestGapLength X d`. -/
theorem gapLength_le_longestGapLength {p : ℕ} [Fact p.Prime] {X : Finset (ZMod p)}
    (hX : X.Nonempty) {d : ZMod p} (hd : d ≠ 0) {m n : ℕ} (hgap : IsGap X d m n) :
    gapLength m n ≤ longestGapLength X d :=
  le_csSup (bddAbove_gapLengths hX hd) ⟨m, n, hgap, rfl⟩

/-- When `X ⊆ ZMod p` is nonempty and `#X < p`, `longestGapLength X d` (`d ≠ 0`) is attained by an
actual gap `[m, n]`. -/
theorem exists_isGap_gapLength_eq_longestGapLength {p : ℕ} [Fact p.Prime] {X : Finset (ZMod p)}
    (hX : X.Nonempty) (hlt : #X < p) {d : ZMod p} (hd : d ≠ 0) :
    ∃ m n : ℕ, IsGap X d m n ∧ gapLength m n = longestGapLength X d :=
  Nat.sSup_mem (nonempty_gapLengths hlt hd) (bddAbove_gapLengths hX hd)

/-- Periodicity of `IsGap` under shifting both endpoints by `p`. -/
theorem isGap_add_period {p : ℕ} (X : Finset (ZMod p)) (d : ZMod p) (m n : ℕ) :
    IsGap X d (m + p) (n + p) ↔ IsGap X d m n := by
  have hperiod : ∀ r : ℕ, (r + p) • d = r • d := fun r ↦ by simp [nsmul_eq_mul]
  simp only [isGap_iff]
  refine ⟨fun ⟨hmn, h⟩ ↦ ⟨by omega, fun r hr ↦ ?_⟩, fun ⟨hmn, h⟩ ↦ ⟨by omega, fun u hu ↦ ?_⟩⟩
  · rw [← hperiod r]; refine h (r + p) ?_; simp only [Finset.mem_Icc] at hr ⊢; omega
  · simp only [Finset.mem_Icc] at hu
    have hu_eq : u = (u - p) + p := by omega
    rw [hu_eq, hperiod]; refine h (u - p) ?_; simp only [Finset.mem_Icc]; omega

/-- Applying the affine normalization `x ↦ d⁻¹ * (x - τ)` (`d ≠ 0`) transforms gaps with respect to
`d` in `X` into gaps of the exact same lengths with respect to `1`. -/
theorem gapLengths_image_inv_mul_sub {p : ℕ} [Fact p.Prime] (X : Finset (ZMod p)) {d : ZMod p}
    (hd : d ≠ 0) (τ : ZMod p) :
    gapLengths (X.image (fun x ↦ d⁻¹ * (x - τ))) 1 = gapLengths X d := by
  let X' : Finset (ZMod p) := X.image (fun x ↦ d⁻¹ * (x - τ))
  have hmem_iff : ∀ r : ℕ, r • (1 : ZMod p) ∈ X' ↔ τ + r • d ∈ X := fun r ↦ by
    simp only [X', Finset.mem_image, nsmul_eq_mul, mul_one]
    refine ⟨fun ⟨x, hx, heq⟩ ↦ ?_, fun hmem ↦ ⟨τ + (r : ZMod p) * d, hmem, ?_⟩⟩
    · have hsub : x - τ = (r : ZMod p) * d := by
        rw [← mul_inv_cancel_left₀ hd (x - τ), heq, mul_comm]
      have hx_eq : x = τ + (r : ZMod p) * d := by rw [← hsub]; ring
      rwa [← hx_eq]
    · calc
        d⁻¹ * (τ + (r : ZMod p) * d - τ) = d⁻¹ * (d * (r : ZMod p)) := by ring
        _ = (r : ZMod p) := inv_mul_cancel_left₀ hd (r : ZMod p)
  ext k; simp only [mem_gapLengths, isGap_iff]
  constructor
  · rintro ⟨m, n, ⟨hmn, hnotMem⟩, rfl⟩
    let q : ℕ := (τ * d⁻¹).val
    have hq : q • d = τ := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hd]
    refine ⟨m + q, n + q, ⟨by omega, fun u hu ↦ ?_⟩, by simp [gapLength]; omega⟩
    simp only [Finset.mem_Icc] at hu
    have hu_eq : u • d = τ + (u - q) • d := by
      have hadd : u = q + (u - q) := by omega
      nth_rw 1 [hadd]; rw [add_nsmul, hq]
    rw [hu_eq, ← hmem_iff]; refine hnotMem (u - q) ?_; simp only [Finset.mem_Icc]; omega
  · rintro ⟨m, n, ⟨hmn, hnotMem⟩, rfl⟩
    let s : ℕ := ((-τ) * d⁻¹).val
    have hs : s • d = -τ := by rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ hd]
    refine ⟨m + s, n + s, ⟨by omega, fun u hu ↦ ?_⟩, by simp [gapLength]; omega⟩
    simp only [Finset.mem_Icc] at hu; rw [hmem_iff]
    have hu_eq : τ + u • d = (u - s) • d := by
      have hadd : u = s + (u - s) := by omega
      nth_rw 1 [hadd]; rw [add_nsmul, hs, add_neg_cancel_left]
    rw [hu_eq]; refine hnotMem (u - s) ?_; simp only [Finset.mem_Icc]; omega

/-- Affine invariance of `longestGapLength`: normalizing `X` by `x ↦ d⁻¹ * (x - τ)` (`d ≠ 0`) turns
the longest gap length with respect to `d` into the longest gap length with respect to `1`. -/
theorem longestGapLength_image_inv_mul_sub {p : ℕ} [Fact p.Prime] (X : Finset (ZMod p))
    {d : ZMod p} (hd : d ≠ 0) (τ : ZMod p) :
    longestGapLength (X.image (fun x ↦ d⁻¹ * (x - τ))) 1 = longestGapLength X d := by
  simp only [longestGapLength_def, gapLengths_image_inv_mul_sub X hd τ]

/-- For a proper nonempty subset `X ⊆ ZMod p` (`p` prime) and nonzero `d`,
`k ≤ longestGapLength X d` holds if and only if there exists an actual gap `[m, n]` in `X` with
respect to `d` of length at least `k`. -/
theorem le_longestGapLength_iff_exists_isGap {p : ℕ} [Fact p.Prime] {X : Finset (ZMod p)}
    (hX : X.Nonempty) (hlt : #X < p) {d : ZMod p} (hd : d ≠ 0) (k : ℕ) :
    k ≤ longestGapLength X d ↔ ∃ m n : ℕ, IsGap X d m n ∧ k ≤ gapLength m n := by
  refine ⟨fun hle ↦ ?_, fun ⟨m, n, hgap, hle⟩ ↦
    le_trans hle (gapLength_le_longestGapLength hX hd hgap)⟩
  obtain ⟨m, n, hgap, hlen⟩ := exists_isGap_gapLength_eq_longestGapLength hX hlt hd
  exact ⟨m, n, hgap, hlen ▸ hle⟩

end Gaps

/-! ### Direct Cauchy–Davenport and Erdős–Heilbronn lower bounds in `ℤ` -/

section LowerBounds

private lemma injOn_intCast_zmod_of_sup_lt {S : Finset ℤ} {p : ℕ}
    (hp : 2 * S.sup Int.natAbs < p) :
    Set.InjOn (Int.cast : ℤ → ZMod p) (S : Set ℤ) := fun x hx y hy heq ↦ by
  have hx_le : x.natAbs ≤ S.sup Int.natAbs := Finset.le_sup (Finset.mem_coe.mp hx)
  have hy_le : y.natAbs ≤ S.sup Int.natAbs := Finset.le_sup (Finset.mem_coe.mp hy)
  have hdvd : p ∣ (y - x).natAbs :=
    Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub x y p).mp heq)
  have htri : (y - x).natAbs ≤ y.natAbs + x.natAbs := by
    simpa [sub_eq_add_neg] using Int.natAbs_add_le y (-x)
  have hzero : (y - x).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  omega

/-- Lower bound in `ℕ` on the ordinary sumset of two nonempty finite subsets of `ℤ`:
`#A + #B - 1 ≤ #(A + B)`, proved by reducing modulo a sufficiently large prime `p`. -/
theorem card_add_ge_nat_of_nonempty {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B - 1 ≤ #(A + B) := by
  let M : ℕ := 2 * max (A.sup Int.natAbs) (B.sup Int.natAbs) + #A + #B + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes M
  let f : ℤ → ZMod p := Int.cast
  have hcardA : #(A.image f) = #A := Finset.card_image_of_injOn
    (injOn_intCast_zmod_of_sup_lt (by simp only [M] at hp_ge; omega))
  have hcardB : #(B.image f) = #B := Finset.card_image_of_injOn
    (injOn_intCast_zmod_of_sup_lt (by simp only [M] at hp_ge; omega))
  have hbound := ZMod.cauchy_davenport hp_prime (hA.image f) (hB.image f)
  rw [hcardA, hcardB] at hbound
  have hsub : A.image f + B.image f = (A + B).image f := by
    ext z; simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by simp [f]⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, by simp [f]⟩
  have hcard_le : #(A.image f + B.image f) ≤ #(A + B) := by
    rw [hsub]; exact Finset.card_image_le
  simp only [M] at hp_ge; omega

/-- Lower bound in `ℤ` on the ordinary sumset of two nonempty finite subsets of `ℤ`:
`(#A : ℤ) + (#B : ℤ) - 1 ≤ (#(A + B) : ℤ)`. -/
theorem card_add_ge_of_nonempty {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    (#A : ℤ) + (#B : ℤ) - 1 ≤ (#(A + B) : ℤ) := by
  have := hA.card_pos; have := card_add_ge_nat_of_nonempty hA hB; omega

/-- Lower bound in `ℤ` on the restricted sumset of two nonempty finite subsets of `ℤ`:
`(#A : ℤ) + (#B : ℤ) - 3 ≤ #(A.restrictedAdd B)`. -/
theorem card_restrictedAdd_ge_of_nonempty {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    (#A : ℤ) + (#B : ℤ) - 3 ≤ (#(A.restrictedAdd B) : ℤ) := by
  let M : ℕ := 2 * max (A.sup Int.natAbs) (B.sup Int.natAbs) + #A + #B + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes M
  let f : ℤ → ZMod p := Int.cast
  have hcardA : #(A.image f) = #A := Finset.card_image_of_injOn
    (injOn_intCast_zmod_of_sup_lt (by simp only [M] at hp_ge; omega))
  have hcardB : #(B.image f) = #B := Finset.card_image_of_injOn
    (injOn_intCast_zmod_of_sup_lt (by simp only [M] at hp_ge; omega))
  have hbound := ZMod.erdos_heilbronn_two hp_prime (hA.image f) (hB.image f)
  rw [hcardA, hcardB] at hbound
  have hsub : (A.image f).restrictedAdd (B.image f) ⊆ (A.restrictedAdd B).image f := by
    intro z hz
    rcases Finset.mem_restrictedAdd.mp hz with ⟨u, hu, v, hv, hne, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
    exact Finset.mem_image.mpr ⟨a + b,
      Finset.mem_restrictedAdd.mpr ⟨a, ha, b, hb, fun h ↦ hne (congrArg f h), rfl⟩, by simp [f]⟩
  have hcard_le : #((A.image f).restrictedAdd (B.image f)) ≤ #(A.restrictedAdd B) :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [M] at hp_ge; omega

/-- Lower bound in `ℕ` on the restricted sumset of two nonempty finite subsets of `ℤ`:
`#A + #B - 3 ≤ #(A.restrictedAdd B)`. -/
theorem card_restrictedAdd_ge_nat_of_nonempty {A B : Finset ℤ} (hA : A.Nonempty)
    (hB : B.Nonempty) : #A + #B - 3 ≤ #(A.restrictedAdd B) := by
  have := card_restrictedAdd_ge_of_nonempty hA hB; omega

/-- Concrete witness for Lemmas 1 and 2 on `A = {0, 1, 3}` and `B = {0, 2, 4}` in `ℤ`. -/
theorem example_int_sumset_lower_bounds :
    5 ≤ #(({0, 1, 3} : Finset ℤ) + {0, 2, 4}) ∧
      (3 : ℤ) ≤ (#(Finset.restrictedAdd ({0, 1, 3} : Finset ℤ) {0, 2, 4}) : ℤ) := by
  have hA_ne : ({0, 1, 3} : Finset ℤ).Nonempty := ⟨0, by decide⟩
  have hB_ne : ({0, 2, 4} : Finset ℤ).Nonempty := ⟨0, by decide⟩
  have h1 := card_add_ge_nat_of_nonempty hA_ne hB_ne
  have h2 := card_restrictedAdd_ge_of_nonempty hA_ne hB_ne
  have hA : #({0, 1, 3} : Finset ℤ) = 3 := by decide
  have hB : #({0, 2, 4} : Finset ℤ) = 3 := by decide
  rw [hA, hB] at h1 h2
  exact ⟨by omega, by omega⟩

end LowerBounds

end Papers.arxiv_2408_13755
