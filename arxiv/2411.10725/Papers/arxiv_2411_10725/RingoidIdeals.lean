module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Nasehpour, "Covering conditions for
   ideals in semirings", arXiv:2411.10725, https://arxiv.org/abs/2411.10725, DOI:
   https://doi.org/10.1142/s0219498826502555. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10725.Defs
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Ideals of Ringoids, Austere Ringoids, and Behrens' Lemma

This module formalizes Section 2, part 1 (`\label{sec:idealsofringoids}`, lines 238–420) of Peyman
Nasehpour's paper *"Covering conditions for ideals in semirings"* (`arXiv:2411.10725`), built on
`Papers.arxiv-2411.10725.Defs`.

## Main declarations

* `RingoidLeftIdeal.iInter`, `RingoidRightIdeal.iInter`, `RingoidIdeal.iInter`,
  `RingoidLeftIdeal.span`, `RingoidRightIdeal.span`: nonempty intersections and generated left,
  right, and two-sided ideals, plus automatic nonemptiness with a multiplicatively absorbing zero.
* `RingoidLeftIdeal.add`, `RingoidRightIdeal.add`, `RingoidIdeal.add`: sums of ideals in an
  additively medial ringoid (and when addition is a commutative semigroup).
* `mul_subset_inter_of_right_left`: `I * J ⊆ I ∩ J` for a right ideal `I` and a left ideal `J`.
* `RingoidLeftIdeal.iInter_isSubtractive`, `RingoidRightIdeal.iInter_isSubtractive`,
  `RingoidIdeal.iInter_isSubtractive`: nonempty intersections of subtractive ideals.
* `AustereExtension`: LaGrassa's nonassociative austere ringoid `M ∪ {z}` (`NonAssocSemiring`,
  `Semiring`, `CommSemiring`), proved to satisfy `IsZeroSumFree`, `NoZeroDivisors`, and
  `IsLeftAustere`/`IsRightAustere`.
* `AddTree`, `parenthesizedSums`, `general_subtractivity_left`, `general_subtractivity_right`,
  `general_subtractivity`, `general_subtractivity_fin`: parenthesized sums and general
  subtractivity.
* `avoidance_of_subtractive_leftIdeals`, `avoidance_of_subtractive_rightIdeals`,
  `avoidance_of_subtractive_ideals`: avoidance of two subtractive ideals.
* `leftAnnihilator`, `rightAnnihilator`, `IsLeftAnnihilatorIdeal`, `IsRightAnnihilatorIdeal`,
  `intersection_leftAnnihilatorIdeals`, `intersection_rightAnnihilatorIdeals`: annihilator ideals
  in semigroup ringoids with zero.
* `RingoidIdeal.IsPrime.exists_mul_notMem`, `RingoidIdeal.isPrime_tfae`, `behrens_lemma`: prime
  ideals of ringoids and Behrens' lemma.

## Formalization Notes formalized with counterexamples

1. **Lemma (`\label{primeidealringoid}`, line 379)**: prints `a'b' ∉ (a)(b)` instead of
   `a'b' ∉ P`. Formalized with repaired lemma `RingoidIdeal.IsPrime.exists_mul_notMem`,
   universal disproof `primeidealringoid_literal_absurd`, and counterexample
   `primeidealringoid_literal_false` on `ℤ` (`P = {0}`, `a = b = 1`).
2. **Theorem (`\label{Behrenlemma}`, line 410)**: requires `2 ≤ n`. Formalized with repaired
   theorem `behrens_lemma` and `n = 1` counterexample `behrens_lemma_n_one_false` on `ℤ`
   (`P 0 = I = 2ℤ`).
-/

public section

namespace Papers.arxiv_2411_10725

/-! ### Intersections, generated ideals, and absorbing elements -/

section IntersectionsAndSpan

variable {R : Type*} [Distrib R]

/-- The intersection of a family of left ideals of a ringoid whose intersection is nonempty. -/
def RingoidLeftIdeal.iInter {ι : Sort*} (I : ι → RingoidLeftIdeal R)
    (hne : (⋂ α, (I α : Set R)).Nonempty) : RingoidLeftIdeal R where
  carrier := ⋂ α, (I α : Set R)
  nonempty' := hne
  add_mem' _ _ ha hb :=
    Set.mem_iInter.mpr fun α ↦ (I α).add_mem (Set.mem_iInter.mp ha α) (Set.mem_iInter.mp hb α)
  mul_mem_left' r _ ha :=
    Set.mem_iInter.mpr fun α ↦ (I α).mul_mem_left r (Set.mem_iInter.mp ha α)

/-- Membership characterization for `RingoidLeftIdeal.iInter`. -/
@[simp, grind =]
theorem RingoidLeftIdeal.mem_iInter_iff {ι : Sort*} {I : ι → RingoidLeftIdeal R}
    {hne : (⋂ α, (I α : Set R)).Nonempty} {x : R} :
    x ∈ RingoidLeftIdeal.iInter I hne ↔ ∀ α, x ∈ I α := by
  change x ∈ ⋂ α, (I α : Set R) ↔ _; simp only [Set.mem_iInter, SetLike.mem_coe]

/-- The intersection of a family of right ideals of a ringoid whose intersection is nonempty. -/
def RingoidRightIdeal.iInter {ι : Sort*} (I : ι → RingoidRightIdeal R)
    (hne : (⋂ α, (I α : Set R)).Nonempty) : RingoidRightIdeal R where
  carrier := ⋂ α, (I α : Set R)
  nonempty' := hne
  add_mem' _ _ ha hb :=
    Set.mem_iInter.mpr fun α ↦ (I α).add_mem (Set.mem_iInter.mp ha α) (Set.mem_iInter.mp hb α)
  mul_mem_right' _ r ha :=
    Set.mem_iInter.mpr fun α ↦ (I α).mul_mem_right r (Set.mem_iInter.mp ha α)

/-- Membership characterization for `RingoidRightIdeal.iInter`. -/
@[simp, grind =]
theorem RingoidRightIdeal.mem_iInter_iff {ι : Sort*} {I : ι → RingoidRightIdeal R}
    {hne : (⋂ α, (I α : Set R)).Nonempty} {x : R} :
    x ∈ RingoidRightIdeal.iInter I hne ↔ ∀ α, x ∈ I α := by
  change x ∈ ⋂ α, (I α : Set R) ↔ _; simp only [Set.mem_iInter, SetLike.mem_coe]

/-- The intersection of a family of two-sided ideals of a ringoid whose intersection is
nonempty. -/
def RingoidIdeal.iInter {ι : Sort*} (I : ι → RingoidIdeal R)
    (hne : (⋂ α, (I α : Set R)).Nonempty) : RingoidIdeal R where
  carrier := ⋂ α, (I α : Set R)
  nonempty' := hne
  add_mem' _ _ ha hb :=
    Set.mem_iInter.mpr fun α ↦ (I α).add_mem (Set.mem_iInter.mp ha α) (Set.mem_iInter.mp hb α)
  mul_mem_left' r _ ha :=
    Set.mem_iInter.mpr fun α ↦ (I α).mul_mem_left r (Set.mem_iInter.mp ha α)
  mul_mem_right' _ r ha :=
    Set.mem_iInter.mpr fun α ↦ (I α).mul_mem_right r (Set.mem_iInter.mp ha α)

/-- Membership characterization for `RingoidIdeal.iInter`. -/
@[simp, grind =]
theorem RingoidIdeal.mem_iInter_iff {ι : Sort*} {I : ι → RingoidIdeal R}
    {hne : (⋂ α, (I α : Set R)).Nonempty} {x : R} :
    x ∈ RingoidIdeal.iInter I hne ↔ ∀ α, x ∈ I α := by
  change x ∈ ⋂ α, (I α : Set R) ↔ _; simp only [Set.mem_iInter, SetLike.mem_coe]

/-- The smallest left ideal `(X)_l` of a ringoid `R` containing a nonempty subset `X`. -/
def RingoidLeftIdeal.span (X : Set R) (hX : X.Nonempty) : RingoidLeftIdeal R where
  carrier := ⋂ (I : RingoidLeftIdeal R) (_ : X ⊆ (I : Set R)), (I : Set R)
  nonempty' := let ⟨x, hx⟩ := hX; ⟨x, Set.mem_iInter₂.mpr fun _ hXI ↦ hXI hx⟩
  add_mem' _ _ ha hb := Set.mem_iInter₂.mpr fun I hXI ↦
    I.add_mem (Set.mem_iInter₂.mp ha I hXI) (Set.mem_iInter₂.mp hb I hXI)
  mul_mem_left' r _ ha :=
    Set.mem_iInter₂.mpr fun I hXI ↦ I.mul_mem_left r (Set.mem_iInter₂.mp ha I hXI)

/-- Membership characterization for `RingoidLeftIdeal.span`. -/
@[simp, grind =]
theorem RingoidLeftIdeal.mem_span_iff {X : Set R} {hX : X.Nonempty} {x : R} :
    x ∈ RingoidLeftIdeal.span X hX ↔ ∀ I : RingoidLeftIdeal R, X ⊆ (I : Set R) → x ∈ I := by
  change x ∈ ⋂ (I : RingoidLeftIdeal R) (_ : X ⊆ (I : Set R)), (I : Set R) ↔ _
  simp only [Set.mem_iInter, SetLike.mem_coe]

/-- `X` is contained in `RingoidLeftIdeal.span X hX`. -/
theorem RingoidLeftIdeal.subset_span {X : Set R} (hX : X.Nonempty) :
    X ⊆ (RingoidLeftIdeal.span X hX : Set R) :=
  fun _ hx ↦ RingoidLeftIdeal.mem_span_iff.mpr fun _ hXI ↦ hXI hx

/-- `RingoidLeftIdeal.span X hX` is the smallest left ideal containing `X`. -/
theorem RingoidLeftIdeal.span_le_iff {X : Set R} {hX : X.Nonempty} {I : RingoidLeftIdeal R} :
    (RingoidLeftIdeal.span X hX : Set R) ⊆ (I : Set R) ↔ X ⊆ (I : Set R) :=
  ⟨fun h ↦ (RingoidLeftIdeal.subset_span hX).trans h,
   fun hXI _ hx ↦ RingoidLeftIdeal.mem_span_iff.mp hx I hXI⟩

/-- The smallest right ideal `(X)_r` of a ringoid `R` containing a nonempty subset `X`. -/
def RingoidRightIdeal.span (X : Set R) (hX : X.Nonempty) : RingoidRightIdeal R where
  carrier := ⋂ (I : RingoidRightIdeal R) (_ : X ⊆ (I : Set R)), (I : Set R)
  nonempty' := let ⟨x, hx⟩ := hX; ⟨x, Set.mem_iInter₂.mpr fun _ hXI ↦ hXI hx⟩
  add_mem' _ _ ha hb := Set.mem_iInter₂.mpr fun I hXI ↦
    I.add_mem (Set.mem_iInter₂.mp ha I hXI) (Set.mem_iInter₂.mp hb I hXI)
  mul_mem_right' _ r ha :=
    Set.mem_iInter₂.mpr fun I hXI ↦ I.mul_mem_right r (Set.mem_iInter₂.mp ha I hXI)

/-- Membership characterization for `RingoidRightIdeal.span`. -/
@[simp, grind =]
theorem RingoidRightIdeal.mem_span_iff {X : Set R} {hX : X.Nonempty} {x : R} :
    x ∈ RingoidRightIdeal.span X hX ↔ ∀ I : RingoidRightIdeal R, X ⊆ (I : Set R) → x ∈ I := by
  change x ∈ ⋂ (I : RingoidRightIdeal R) (_ : X ⊆ (I : Set R)), (I : Set R) ↔ _
  simp only [Set.mem_iInter, SetLike.mem_coe]

/-- `X` is contained in `RingoidRightIdeal.span X hX`. -/
theorem RingoidRightIdeal.subset_span {X : Set R} (hX : X.Nonempty) :
    X ⊆ (RingoidRightIdeal.span X hX : Set R) :=
  fun _ hx ↦ RingoidRightIdeal.mem_span_iff.mpr fun _ hXI ↦ hXI hx

/-- `RingoidRightIdeal.span X hX` is the smallest right ideal containing `X`. -/
theorem RingoidRightIdeal.span_le_iff {X : Set R} {hX : X.Nonempty} {I : RingoidRightIdeal R} :
    (RingoidRightIdeal.span X hX : Set R) ⊆ (I : Set R) ↔ X ⊆ (I : Set R) :=
  ⟨fun h ↦ (RingoidRightIdeal.subset_span hX).trans h,
   fun hXI _ hx ↦ RingoidRightIdeal.mem_span_iff.mp hx I hXI⟩

/-- Carrier of `RingoidIdeal.span` expressed as the intersection of all ideals containing `X`. -/
theorem RingoidIdeal.coe_span (X : Set R) (hX : X.Nonempty) :
    (RingoidIdeal.span X hX : Set R) =
      ⋂ (I : RingoidIdeal R) (_ : X ⊆ (I : Set R)), (I : Set R) := by
  ext x; simp only [SetLike.mem_coe, RingoidIdeal.mem_span_iff, Set.mem_iInter]

/-- Every left ideal of a ringoid contains any left multiplicatively absorbing element. -/
theorem ringoidLeftIdeal_mem_of_left_absorbing {z : R} (hz : ∀ r : R, z * r = z)
    (I : RingoidLeftIdeal R) : z ∈ I :=
  let ⟨a, ha⟩ := I.nonempty; hz a ▸ I.mul_mem_left z ha

/-- Every right ideal of a ringoid contains any right multiplicatively absorbing element. -/
theorem ringoidRightIdeal_mem_of_right_absorbing {z : R} (hz : ∀ r : R, r * z = z)
    (I : RingoidRightIdeal R) : z ∈ I :=
  let ⟨a, ha⟩ := I.nonempty; hz a ▸ I.mul_mem_right z ha

/-- Every two-sided ideal of a ringoid contains any left multiplicatively absorbing element. -/
theorem ringoidIdeal_mem_of_absorbing {z : R} (hzl : ∀ r : R, z * r = z)
    (I : RingoidIdeal R) : z ∈ I :=
  let ⟨a, ha⟩ := I.nonempty; hzl a ▸ I.mul_mem_left z ha

/-- Any intersection of ideals of a ringoid with a multiplicatively absorbing element is
nonempty. -/
theorem ringoidIdeal_iInter_nonempty_of_absorbing {z : R} (hzl : ∀ r : R, z * r = z)
    {ι : Sort*} (I : ι → RingoidIdeal R) : (⋂ α, (I α : Set R)).Nonempty :=
  ⟨z, Set.mem_iInter.mpr fun α ↦ ringoidIdeal_mem_of_absorbing hzl (I α)⟩

end IntersectionsAndSpan

section AbsorbingZero

variable {R : Type*} [RingoidWithZero R]

/-- Every left ideal of a ringoid with zero contains `0`. -/
theorem ringoidLeftIdeal_zero_mem (I : RingoidLeftIdeal R) : (0 : R) ∈ I :=
  ringoidLeftIdeal_mem_of_left_absorbing zero_mul I

/-- Every right ideal of a ringoid with zero contains `0`. -/
theorem ringoidRightIdeal_zero_mem (I : RingoidRightIdeal R) : (0 : R) ∈ I :=
  ringoidRightIdeal_mem_of_right_absorbing mul_zero I

/-- Every two-sided ideal of a ringoid with zero contains `0`. -/
theorem ringoidIdeal_zero_mem (I : RingoidIdeal R) : (0 : R) ∈ I :=
  ringoidIdeal_mem_of_absorbing zero_mul I

/-- Any intersection of left ideals of a ringoid with zero is nonempty. -/
theorem ringoidLeftIdeal_iInter_nonempty {ι : Sort*} (I : ι → RingoidLeftIdeal R) :
    (⋂ α, (I α : Set R)).Nonempty :=
  ⟨0, Set.mem_iInter.mpr fun α ↦ ringoidLeftIdeal_zero_mem (I α)⟩

/-- Any intersection of right ideals of a ringoid with zero is nonempty. -/
theorem ringoidRightIdeal_iInter_nonempty {ι : Sort*} (I : ι → RingoidRightIdeal R) :
    (⋂ α, (I α : Set R)).Nonempty :=
  ⟨0, Set.mem_iInter.mpr fun α ↦ ringoidRightIdeal_zero_mem (I α)⟩

/-- Any intersection of two-sided ideals of a ringoid with zero is nonempty. -/
theorem ringoidIdeal_iInter_nonempty {ι : Sort*} (I : ι → RingoidIdeal R) :
    (⋂ α, (I α : Set R)).Nonempty :=
  ⟨0, Set.mem_iInter.mpr fun α ↦ ringoidIdeal_zero_mem (I α)⟩

end AbsorbingZero

/-! ### Sums, products, and intersections of subtractive ideals -/

section SumsProductsSubtractive

variable {R : Type*} [Distrib R]

/-- The sum `I + J` of two left ideals in an additively medial ringoid is a left ideal. -/
def RingoidLeftIdeal.add (hM : IsAddMedial R) (I J : RingoidLeftIdeal R) :
    RingoidLeftIdeal R where
  carrier := Set.image2 (· + ·) (I : Set R) (J : Set R)
  nonempty' := I.nonempty.image2 J.nonempty
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, I.add_mem ha hc, b + d, J.add_mem hb hd, (isAddMedial_iff.mp hM a b c d).symm⟩
  mul_mem_left' := by
    rintro r _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨r * a, I.mul_mem_left r ha, r * b, J.mul_mem_left r hb, (left_distrib r a b).symm⟩

/-- Membership characterization for `RingoidLeftIdeal.add`. -/
@[simp, grind =]
theorem RingoidLeftIdeal.mem_add_iff {hM : IsAddMedial R} {I J : RingoidLeftIdeal R} {x : R} :
    x ∈ I.add hM J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x :=
  Iff.rfl

/-- The sum `I + J` of two right ideals in an additively medial ringoid is a right ideal. -/
def RingoidRightIdeal.add (hM : IsAddMedial R) (I J : RingoidRightIdeal R) :
    RingoidRightIdeal R where
  carrier := Set.image2 (· + ·) (I : Set R) (J : Set R)
  nonempty' := I.nonempty.image2 J.nonempty
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, I.add_mem ha hc, b + d, J.add_mem hb hd, (isAddMedial_iff.mp hM a b c d).symm⟩
  mul_mem_right' := by
    rintro _ r ⟨a, ha, b, hb, rfl⟩
    exact ⟨a * r, I.mul_mem_right r ha, b * r, J.mul_mem_right r hb, (right_distrib a b r).symm⟩

/-- Membership characterization for `RingoidRightIdeal.add`. -/
@[simp, grind =]
theorem RingoidRightIdeal.mem_add_iff {hM : IsAddMedial R} {I J : RingoidRightIdeal R} {x : R} :
    x ∈ I.add hM J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x :=
  Iff.rfl

/-- The sum `I + J` of two two-sided ideals in an additively medial ringoid is an ideal. -/
def RingoidIdeal.add (hM : IsAddMedial R) (I J : RingoidIdeal R) : RingoidIdeal R where
  carrier := Set.image2 (· + ·) (I : Set R) (J : Set R)
  nonempty' := I.nonempty.image2 J.nonempty
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, I.add_mem ha hc, b + d, J.add_mem hb hd, (isAddMedial_iff.mp hM a b c d).symm⟩
  mul_mem_left' := by
    rintro r _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨r * a, I.mul_mem_left r ha, r * b, J.mul_mem_left r hb, (left_distrib r a b).symm⟩
  mul_mem_right' := by
    rintro _ r ⟨a, ha, b, hb, rfl⟩
    exact ⟨a * r, I.mul_mem_right r ha, b * r, J.mul_mem_right r hb, (right_distrib a b r).symm⟩

/-- Membership characterization for `RingoidIdeal.add`. -/
@[simp, grind =]
theorem RingoidIdeal.mem_add_iff {hM : IsAddMedial R} {I J : RingoidIdeal R} {x : R} :
    x ∈ I.add hM J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x :=
  Iff.rfl

/-- Every additive commutative semigroup is medial. -/
theorem isAddMedial_of_assoc_comm {M : Type*} [Add M]
    [Std.Associative (α := M) (· + ·)] [Std.Commutative (α := M) (· + ·)] :
    IsAddMedial M :=
  isAddMedial_iff.mpr fun a b c d ↦ by
    rw [Std.Associative.assoc (op := (· + ·)) a b (c + d),
      ← Std.Associative.assoc (op := (· + ·)) b c d,
      Std.Commutative.comm (op := (· + ·)) b c,
      Std.Associative.assoc (op := (· + ·)) c b d,
      ← Std.Associative.assoc (op := (· + ·)) a c (b + d)]

/-- Sum of two left ideals in a ringoid whose additive magma is a commutative semigroup. -/
def RingoidLeftIdeal.addOfAddComm [Std.Associative (α := R) (· + ·)]
    [Std.Commutative (α := R) (· + ·)] (I J : RingoidLeftIdeal R) : RingoidLeftIdeal R :=
  I.add isAddMedial_of_assoc_comm J

/-- Membership characterization for `RingoidLeftIdeal.addOfAddComm`. -/
@[simp, grind =]
theorem RingoidLeftIdeal.mem_addOfAddComm_iff [Std.Associative (α := R) (· + ·)]
    [Std.Commutative (α := R) (· + ·)] {I J : RingoidLeftIdeal R} {x : R} :
    x ∈ I.addOfAddComm J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x :=
  Iff.rfl

/-- Sum of two right ideals in a ringoid whose additive magma is a commutative semigroup. -/
def RingoidRightIdeal.addOfAddComm [Std.Associative (α := R) (· + ·)]
    [Std.Commutative (α := R) (· + ·)] (I J : RingoidRightIdeal R) : RingoidRightIdeal R :=
  I.add isAddMedial_of_assoc_comm J

/-- Membership characterization for `RingoidRightIdeal.addOfAddComm`. -/
@[simp, grind =]
theorem RingoidRightIdeal.mem_addOfAddComm_iff [Std.Associative (α := R) (· + ·)]
    [Std.Commutative (α := R) (· + ·)] {I J : RingoidRightIdeal R} {x : R} :
    x ∈ I.addOfAddComm J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x :=
  Iff.rfl

/-- Sum of two two-sided ideals in a ringoid whose additive magma is a commutative semigroup. -/
def RingoidIdeal.addOfAddComm [Std.Associative (α := R) (· + ·)]
    [Std.Commutative (α := R) (· + ·)] (I J : RingoidIdeal R) : RingoidIdeal R :=
  I.add isAddMedial_of_assoc_comm J

/-- Membership characterization for `RingoidIdeal.addOfAddComm`. -/
@[simp, grind =]
theorem RingoidIdeal.mem_addOfAddComm_iff [Std.Associative (α := R) (· + ·)]
    [Std.Commutative (α := R) (· + ·)] {I J : RingoidIdeal R} {x : R} :
    x ∈ I.addOfAddComm J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x :=
  Iff.rfl

/-- For a right ideal `I` and a left ideal `J` of a ringoid `R`, `I * J ⊆ I ∩ J`. -/
theorem mul_subset_inter_of_right_left (I : RingoidRightIdeal R) (J : RingoidLeftIdeal R) :
    Set.image2 (· * ·) (I : Set R) (J : Set R) ⊆ (I : Set R) ∩ (J : Set R) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨I.mul_mem_right b ha, J.mul_mem_left a hb⟩

/-- For two-sided ideals `I` and `J` of a ringoid `R`, `I * J ⊆ I ∩ J`. -/
theorem RingoidIdeal.mul_subset_inter (I J : RingoidIdeal R) :
    Set.image2 (· * ·) (I : Set R) (J : Set R) ⊆ (I : Set R) ∩ (J : Set R) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨I.mul_mem_right b ha, J.mul_mem_left a hb⟩

/-- A nonempty intersection of subtractive left ideals of a ringoid is subtractive. -/
theorem RingoidLeftIdeal.iInter_isSubtractive {ι : Sort*} (I : ι → RingoidLeftIdeal R)
    (hne : (⋂ α, (I α : Set R)).Nonempty) (hsub : ∀ α, (I α).IsSubtractive) :
    (RingoidLeftIdeal.iInter I hne).IsSubtractive :=
  RingoidLeftIdeal.isSubtractive_iff.mpr
    ⟨fun _ _ hxy hx ↦ RingoidLeftIdeal.mem_iInter_iff.mpr fun α ↦
      (RingoidLeftIdeal.isSubtractive_iff.mp (hsub α)).1
        (RingoidLeftIdeal.mem_iInter_iff.mp hxy α) (RingoidLeftIdeal.mem_iInter_iff.mp hx α),
     fun _ _ hxy hy ↦ RingoidLeftIdeal.mem_iInter_iff.mpr fun α ↦
      (RingoidLeftIdeal.isSubtractive_iff.mp (hsub α)).2
        (RingoidLeftIdeal.mem_iInter_iff.mp hxy α) (RingoidLeftIdeal.mem_iInter_iff.mp hy α)⟩

/-- A nonempty intersection of subtractive right ideals of a ringoid is subtractive. -/
theorem RingoidRightIdeal.iInter_isSubtractive {ι : Sort*} (I : ι → RingoidRightIdeal R)
    (hne : (⋂ α, (I α : Set R)).Nonempty) (hsub : ∀ α, (I α).IsSubtractive) :
    (RingoidRightIdeal.iInter I hne).IsSubtractive :=
  RingoidRightIdeal.isSubtractive_iff.mpr
    ⟨fun _ _ hxy hx ↦ RingoidRightIdeal.mem_iInter_iff.mpr fun α ↦
      (RingoidRightIdeal.isSubtractive_iff.mp (hsub α)).1
        (RingoidRightIdeal.mem_iInter_iff.mp hxy α) (RingoidRightIdeal.mem_iInter_iff.mp hx α),
     fun _ _ hxy hy ↦ RingoidRightIdeal.mem_iInter_iff.mpr fun α ↦
      (RingoidRightIdeal.isSubtractive_iff.mp (hsub α)).2
        (RingoidRightIdeal.mem_iInter_iff.mp hxy α) (RingoidRightIdeal.mem_iInter_iff.mp hy α)⟩

/-- A nonempty intersection of subtractive two-sided ideals of a ringoid is subtractive. -/
theorem RingoidIdeal.iInter_isSubtractive {ι : Sort*} (I : ι → RingoidIdeal R)
    (hne : (⋂ α, (I α : Set R)).Nonempty) (hsub : ∀ α, (I α).IsSubtractive) :
    (RingoidIdeal.iInter I hne).IsSubtractive :=
  RingoidIdeal.isSubtractive_iff.mpr
    ⟨fun _ _ hxy hx ↦ RingoidIdeal.mem_iInter_iff.mpr fun α ↦
      (RingoidIdeal.isSubtractive_iff.mp (hsub α)).1
        (RingoidIdeal.mem_iInter_iff.mp hxy α) (RingoidIdeal.mem_iInter_iff.mp hx α),
     fun _ _ hxy hy ↦ RingoidIdeal.mem_iInter_iff.mpr fun α ↦
      (RingoidIdeal.isSubtractive_iff.mp (hsub α)).2
        (RingoidIdeal.mem_iInter_iff.mp hxy α) (RingoidIdeal.mem_iInter_iff.mp hy α)⟩

end SumsProductsSubtractive

/-! ### LaGrassa's nonassociative austere ringoid construction -/

/-- LaGrassa's austere extension `M ∪ {z}` of a unital magma `M` with absorbing `0`, where `none`
is the adjoined zero `z` and `some m` is `m ∈ M`. -/
@[ext]
structure AustereExtension (M : Type*) where
  /-- Underlying `Option M` value (`none` represents the adjoined zero `z`). -/
  toOption : Option M

section AustereExtensionAPI

variable {M : Type*}

/-- The newly adjoined zero element `z` of `AustereExtension M`. -/
def AustereExtension.z : AustereExtension M := ⟨none⟩

/-- Embedding of `M` into `AustereExtension M`. -/
def AustereExtension.of (m : M) : AustereExtension M := ⟨some m⟩

/-- Zero element of `AustereExtension M` (the adjoined element `z`). -/
instance instZeroAustereExtension : Zero (AustereExtension M) := ⟨⟨none⟩⟩

/-- Multiplicative identity of `AustereExtension M` (`of 1`). -/
instance instOneAustereExtension [One M] : One (AustereExtension M) := ⟨⟨some 1⟩⟩

/-- Addition on `AustereExtension M`: `z` is neutral and `of a + of b = of 0`. -/
instance instAddAustereExtension [Zero M] : Add (AustereExtension M) where
  add s t := match s.toOption, t.toOption with
    | none, _ => t
    | _, none => s
    | some _, some _ => ⟨some 0⟩

/-- Multiplication on `AustereExtension M`: `z` is absorbing and `of a * of b = of (a * b)`. -/
instance instMulAustereExtension [Mul M] : Mul (AustereExtension M) where
  mul s t := match s.toOption, t.toOption with
    | none, _ => ⟨none⟩
    | _, none => ⟨none⟩
    | some a, some b => ⟨some (a * b)⟩

/-- `AustereExtension.z` equals `0`. -/
@[simp, grind =]
theorem AustereExtension.z_eq_zero : (AustereExtension.z : AustereExtension M) = 0 := (rfl)

/-- `AustereExtension.of` is injective. -/
theorem AustereExtension.of_injective : Function.Injective (AustereExtension.of (M := M)) :=
  fun _ _ h ↦ Option.some_injective M (congrArg AustereExtension.toOption h)

/-- Injectivity characterization for `AustereExtension.of`. -/
@[simp, grind =]
theorem AustereExtension.of_inj {a b : M} :
    AustereExtension.of a = AustereExtension.of b ↔ a = b :=
  AustereExtension.of_injective.eq_iff

/-- Every embedded element `of a` is nonzero in `AustereExtension M`. -/
@[simp]
theorem AustereExtension.of_ne_zero (a : M) : AustereExtension.of a ≠ 0 :=
  fun h ↦ Option.some_ne_none a (congrArg AustereExtension.toOption h)

/-- `0` is distinct from every embedded element `of a`. -/
@[simp]
theorem AustereExtension.zero_ne_of (a : M) : (0 : AustereExtension M) ≠ AustereExtension.of a :=
  (AustereExtension.of_ne_zero a).symm

/-- `1` in `AustereExtension M` is `of 1`. -/
@[simp, grind =]
theorem AustereExtension.one_eq_of [One M] :
    (1 : AustereExtension M) = AustereExtension.of (1 : M) := (rfl)

/-- Addition of two embedded elements in `AustereExtension M` equals `of 0`. -/
@[simp, grind =]
theorem AustereExtension.of_add_of [Zero M] (a b : M) :
    AustereExtension.of a + AustereExtension.of b = AustereExtension.of (0 : M) := (rfl)

/-- Multiplication of two embedded elements in `AustereExtension M`. -/
@[simp, grind =]
theorem AustereExtension.of_mul_of [Mul M] (a b : M) :
    AustereExtension.of a * AustereExtension.of b = AustereExtension.of (a * b) := (rfl)

/-- Every element of `AustereExtension M` is either `0` or `of m`. -/
theorem AustereExtension.eq_zero_or_exists_of (s : AustereExtension M) :
    s = 0 ∨ ∃ m : M, s = AustereExtension.of m := by
  rcases s with ⟨_ | m⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨m, rfl⟩

/-- Case-split induction principle for `AustereExtension M`. -/
theorem AustereExtension.induction {P : AustereExtension M → Prop}
    (hz : P 0) (hof : ∀ m : M, P (AustereExtension.of m)) (s : AustereExtension M) : P s := by
  rcases AustereExtension.eq_zero_or_exists_of s with rfl | ⟨m, rfl⟩
  · exact hz
  · exact hof m

/-- `AustereExtension M` is nontrivial whenever `M` has `1`. -/
instance instNontrivialAustereExtension [One M] : Nontrivial (AustereExtension M) :=
  ⟨⟨0, 1, AustereExtension.zero_ne_of (1 : M)⟩⟩

/-- `AddCommMonoid` instance on `AustereExtension M`. -/
instance instAddCommMonoidAustereExtension [Zero M] : AddCommMonoid (AustereExtension M) where
  zero_add := by rintro ⟨_ | a⟩ <;> rfl
  add_zero := by rintro ⟨_ | a⟩ <;> rfl
  add_comm := by rintro ⟨_ | a⟩ ⟨_ | b⟩ <;> rfl
  add_assoc := by rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩ <;> rfl
  nsmul := nsmulRec

/-- `NonAssocSemiring` instance on `AustereExtension M` for any unital magma `M` with absorbing
`0`. -/
instance instNonAssocSemiringAustereExtension [MulZeroOneClass M] :
    NonAssocSemiring (AustereExtension M) where
  toAddCommMonoid := inferInstance
  zero_mul := by rintro ⟨_ | a⟩ <;> rfl
  mul_zero := by rintro ⟨_ | a⟩ <;> rfl
  one_mul := by
    rintro ⟨_ | a⟩; · rfl
    exact congrArg AustereExtension.of (one_mul a)
  mul_one := by
    rintro ⟨_ | a⟩; · rfl
    exact congrArg AustereExtension.of (mul_one a)
  left_distrib := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩
    all_goals try rfl
    exact congrArg AustereExtension.of (mul_zero a)
  right_distrib := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩
    all_goals try rfl
    exact congrArg AustereExtension.of (zero_mul c)

/-- `Semiring` instance on `AustereExtension M` when `M` is a `MonoidWithZero`. -/
instance instSemiringAustereExtension [MonoidWithZero M] : Semiring (AustereExtension M) where
  toNonAssocSemiring := inferInstance
  mul_assoc := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩ ⟨_ | c⟩
    all_goals try rfl
    exact congrArg AustereExtension.of (mul_assoc a b c)
  npow := npowRec

/-- `CommSemiring` instance on `AustereExtension M` when `M` is a `CommMonoidWithZero`. -/
instance instCommSemiringAustereExtension [CommMonoidWithZero M] :
    CommSemiring (AustereExtension M) where
  toSemiring := inferInstance
  mul_comm := by
    rintro ⟨_ | a⟩ ⟨_ | b⟩
    all_goals try rfl
    exact congrArg AustereExtension.of (mul_comm a b)

/-- `AustereExtension M` is zerosumfree (`IsZeroSumFree`). -/
instance instIsZeroSumFreeAustereExtension [Zero M] : IsZeroSumFree (AustereExtension M) :=
  IsZeroSumFree.of_comm fun {a b} hab ↦ by
    induction a using AustereExtension.induction with
    | hz => rfl
    | hof x =>
      induction b using AustereExtension.induction with
      | hz => simp at hab
      | hof y =>
        rw [AustereExtension.of_add_of] at hab
        exact absurd hab (AustereExtension.of_ne_zero 0)

/-- `AustereExtension M` is zerosumfree (`IsZeroSumFree`). -/
theorem austereExtension_isZeroSumFree [Zero M] : IsZeroSumFree (AustereExtension M) :=
  inferInstance

/-- `AustereExtension M` is entire (has no nonzero zero-divisors). -/
instance instNoZeroDivisorsAustereExtension [Mul M] : NoZeroDivisors (AustereExtension M) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    induction a using AustereExtension.induction with
    | hz => exact Or.inl rfl
    | hof x =>
      induction b using AustereExtension.induction with
      | hz => exact Or.inr rfl
      | hof y =>
        rw [AustereExtension.of_mul_of] at hab
        exact absurd hab (AustereExtension.of_ne_zero (x * y))

/-- `AustereExtension M` is entire (has no nonzero zero-divisors). -/
theorem austereExtension_noZeroDivisors [Mul M] : NoZeroDivisors (AustereExtension M) :=
  inferInstance

private theorem austere_carrier_dichotomy [Zero M] {S : Set (AustereExtension M)}
    (h0 : (0 : AustereExtension M) ∈ S)
    (hsub : ∀ ⦃x y : AustereExtension M⦄, x + y ∈ S → x ∈ S → y ∈ S)
    (hof0 : ∀ m : M, AustereExtension.of m ∈ S → AustereExtension.of (0 : M) ∈ S) :
    S = {0} ∨ S = Set.univ := by
  by_contra h
  push Not at h
  have hex_a : ∃ a ∈ S, a ≠ 0 := by
    by_contra hall; push Not at hall
    exact h.1 (Set.ext fun x ↦ ⟨hall x, fun hx ↦ hx ▸ h0⟩)
  have hex_s : ∃ s : AustereExtension M, s ∉ S := by
    by_contra hall; push Not at hall
    exact h.2 (Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩)
  obtain ⟨a, haS, ha0⟩ := hex_a
  obtain ⟨s, hsS⟩ := hex_s
  rcases AustereExtension.eq_zero_or_exists_of a with rfl | ⟨m, rfl⟩; · exact ha0 rfl
  rcases AustereExtension.eq_zero_or_exists_of s with rfl | ⟨t, rfl⟩; · exact hsS h0
  exact hsS (hsub (by rw [AustereExtension.of_add_of]; exact hof0 m haS) haS)

/-- `AustereExtension M` is left austere: its only subtractive left ideals are `{0}` and
`univ`. -/
theorem austereExtension_isLeftAustere [MulZeroOneClass M] :
    IsLeftAustere (AustereExtension M) :=
  isLeftAustere_iff.mpr fun I hsub ↦
    austere_carrier_dichotomy (ringoidLeftIdeal_zero_mem I)
      (RingoidLeftIdeal.isSubtractive_iff.mp hsub).1 fun m hm ↦ by
        have h := I.mul_mem_left (AustereExtension.of (0 : M)) hm
        rwa [AustereExtension.of_mul_of, zero_mul] at h

/-- `AustereExtension M` is right austere: its only subtractive right ideals are `{0}` and
`univ`. -/
theorem austereExtension_isRightAustere [MulZeroOneClass M] :
    IsRightAustere (AustereExtension M) :=
  isRightAustere_iff.mpr fun I hsub ↦
    austere_carrier_dichotomy (ringoidRightIdeal_zero_mem I)
      (RingoidRightIdeal.isSubtractive_iff.mp hsub).1 fun m hm ↦ by
        have h := I.mul_mem_right (AustereExtension.of (0 : M)) hm
        rwa [AustereExtension.of_mul_of, mul_zero] at h

/-- When `M` is nontrivial (`0 ≠ 1`), `{0, of 0}` is a proper nonzero non-subtractive left ideal
of `AustereExtension M`, witnessing non-vacuity of austerity. -/
theorem austereExtension_exists_nonSubtractive_leftIdeal [MulZeroOneClass M] [Nontrivial M] :
    ∃ I : RingoidLeftIdeal (AustereExtension M),
      (I : Set (AustereExtension M)) ≠ {0} ∧
      (I : Set (AustereExtension M)) ≠ Set.univ ∧ ¬ I.IsSubtractive := by
  let I : RingoidLeftIdeal (AustereExtension M) :=
    { carrier := {0, AustereExtension.of (0 : M)}
      nonempty' := ⟨0, Set.mem_insert _ _⟩
      add_mem' := by
        rintro a b (rfl | ha') (rfl | hb')
        · simp
        · simp [Set.mem_singleton_iff.mp hb']
        · simp [Set.mem_singleton_iff.mp ha']
        · rw [Set.mem_singleton_iff.mp ha', Set.mem_singleton_iff.mp hb',
            AustereExtension.of_add_of]
          exact Set.mem_insert_of_mem _ rfl
      mul_mem_left' := by
        rintro r a (rfl | ha')
        · rw [mul_zero]; exact Set.mem_insert _ _
        · rw [Set.mem_singleton_iff.mp ha']
          induction r using AustereExtension.induction with
          | hz => rw [zero_mul]; exact Set.mem_insert _ _
          | hof m =>
            rw [AustereExtension.of_mul_of, mul_zero]
            exact Set.mem_insert_of_mem _ rfl }
  have hne0 : (I : Set (AustereExtension M)) ≠ {0} := fun h ↦
    AustereExtension.of_ne_zero (0 : M)
      (Set.mem_singleton_iff.mp (h ▸ Set.mem_insert_of_mem _ rfl))
  have hneuniv : (I : Set (AustereExtension M)) ≠ Set.univ := fun h ↦ by
    have hmem : (1 : AustereExtension M) ∈ (I : Set (AustereExtension M)) := h ▸ trivial
    rcases Set.mem_insert_iff.mp hmem with h10 | h1of0
    · exact AustereExtension.of_ne_zero (1 : M) h10
    · exact one_ne_zero (AustereExtension.of_inj.mp (Set.mem_singleton_iff.mp h1of0))
  refine ⟨I, hne0, hneuniv, fun hsub ↦ ?_⟩
  rcases isLeftAustere_iff.mp (austereExtension_isLeftAustere (M := M)) I hsub with h0 | huniv
  · exact hne0 h0
  · exact hneuniv huniv

end AustereExtensionAPI

/-! ### Parenthesized non-associative sums and general subtractivity -/

/-- A binary parenthesization tree for non-associative addition over a type `R`. -/
inductive AddTree (R : Type*) where
  /-- A single element leaf. -/
  | leaf (x : R) : AddTree R
  /-- The sum of two parenthesized subexpressions. -/
  | node (l r : AddTree R) : AddTree R

section AddTreeAPI

variable {R : Type*}

/-- The list of leaves of an addition tree in left-to-right order. -/
def AddTree.leaves : AddTree R → List R
  | .leaf x => [x]
  | .node l r => l.leaves ++ r.leaves

/-- Leaves of a single leaf node. -/
@[simp, grind =]
theorem AddTree.leaves_leaf (x : R) : (AddTree.leaf x).leaves = [x] := (rfl)

/-- Leaves of an internal addition node. -/
@[simp, grind =]
theorem AddTree.leaves_node (l r : AddTree R) :
    (AddTree.node l r).leaves = l.leaves ++ r.leaves := (rfl)

/-- Every addition tree has a nonempty list of leaves. -/
theorem AddTree.leaves_ne_nil (t : AddTree R) : t.leaves ≠ [] := by
  induction t with
  | leaf x => simp
  | node l r ihl _ => simp [ihl]

/-- Build a right-associated addition tree from any nonempty list of elements. -/
def AddTree.ofList : (xs : List R) → xs ≠ [] → AddTree R
  | [x], _ => .leaf x
  | x :: y :: rest, _ => .node (.leaf x) (AddTree.ofList (y :: rest) (List.cons_ne_nil _ _))

/-- The leaves of `AddTree.ofList xs hxs` recover `xs`. -/
theorem AddTree.leaves_ofList (xs : List R) (hxs : xs ≠ []) :
    (AddTree.ofList xs hxs).leaves = xs := by
  match xs with
  | [] => exact absurd rfl hxs
  | [x] => rfl
  | x :: y :: rest =>
    change [x] ++ (AddTree.ofList (y :: rest) (List.cons_ne_nil _ _)).leaves = x :: y :: rest
    rw [AddTree.leaves_ofList (y :: rest) (List.cons_ne_nil _ _)]
    rfl

/-- Evaluation of an addition tree in an additive magma `(R, +)`. -/
def AddTree.eval [Add R] : AddTree R → R
  | .leaf x => x
  | .node l r => l.eval + r.eval

/-- Evaluation of a leaf node. -/
@[simp, grind =]
theorem AddTree.eval_leaf [Add R] (x : R) : (AddTree.leaf x).eval = x := (rfl)

/-- Evaluation of an internal addition node. -/
@[simp, grind =]
theorem AddTree.eval_node [Add R] (l r : AddTree R) :
    (AddTree.node l r).eval = l.eval + r.eval := (rfl)

/-- The set `A(x₁, …, xₙ)` of all values obtained by parenthesizing the non-associative sum of
the list `xs`. -/
def parenthesizedSums [Add R] (xs : List R) : Set R :=
  {x : R | ∃ t : AddTree R, t.leaves = xs ∧ t.eval = x}

/-- Unfolding lemma for `parenthesizedSums`. -/
theorem parenthesizedSums_def [Add R] (xs : List R) :
    parenthesizedSums xs = {x : R | ∃ t : AddTree R, t.leaves = xs ∧ t.eval = x} := (rfl)

/-- Membership characterization for `parenthesizedSums`. -/
@[simp, grind =]
theorem mem_parenthesizedSums_iff [Add R] {xs : List R} {x : R} :
    x ∈ parenthesizedSums xs ↔ ∃ t : AddTree R, t.leaves = xs ∧ t.eval = x := Iff.rfl

/-- Every nonempty list has at least one parenthesized sum. -/
theorem parenthesizedSums_nonempty [Add R] {xs : List R} (hxs : xs ≠ []) :
    (parenthesizedSums xs).Nonempty :=
  ⟨(AddTree.ofList xs hxs).eval, AddTree.ofList xs hxs, AddTree.leaves_ofList xs hxs, rfl⟩

private theorem addTree_eval_mem_aux [Add R] {P : R → Prop}
    (hadd : ∀ ⦃a b : R⦄, P a → P b → P (a + b)) (t : AddTree R)
    (h : ∀ x ∈ t.leaves, P x) : P t.eval := by
  induction t with
  | leaf x => exact h x (by simp)
  | node l r ihl ihr =>
    exact hadd (ihl fun x hx ↦ h x (by simp [hx])) (ihr fun x hx ↦ h x (by simp [hx]))

private theorem addTree_subtractive_aux [Add R] {P : R → Prop}
    (hadd : ∀ ⦃a b : R⦄, P a → P b → P (a + b))
    (hsub_r : ∀ ⦃a b : R⦄, P (a + b) → P a → P b)
    (hsub_l : ∀ ⦃a b : R⦄, P (a + b) → P b → P a)
    (t : AddTree R) (ht : P t.eval) (m : Fin t.leaves.length)
    (hothers : ∀ i : Fin t.leaves.length, i ≠ m → P t.leaves[i]) :
    P t.leaves[m] := by
  induction t with
  | leaf x =>
    have hm0 : m.val = 0 := Nat.lt_one_iff.mp m.isLt
    simpa [hm0] using ht
  | node l r ihl ihr =>
    have hlen : (AddTree.node l r).leaves.length = l.leaves.length + r.leaves.length := by simp
    by_cases hm : m.val < l.leaves.length
    · have hr_all : ∀ x ∈ r.leaves, P x := fun x hx ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hidx : l.leaves.length + j < (AddTree.node l r).leaves.length := by omega
        have hne : (⟨l.leaves.length + j, hidx⟩ : Fin (AddTree.node l r).leaves.length) ≠ m :=
          fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega
        simpa [AddTree.leaves_node, List.getElem_append_right (Nat.le_add_right _ _)] using
          hothers ⟨l.leaves.length + j, hidx⟩ hne
      have hl_others : ∀ i : Fin l.leaves.length, i ≠ ⟨m.val, hm⟩ → P l.leaves[i] := fun i hi ↦ by
        have hidx : i.val < (AddTree.node l r).leaves.length := by omega
        have hne : (⟨i.val, hidx⟩ : Fin (AddTree.node l r).leaves.length) ≠ m :=
          fun heq ↦ hi (Fin.ext (by simpa using congrArg Fin.val heq))
        simpa [AddTree.leaves_node, List.getElem_append_left i.isLt] using
          hothers ⟨i.val, hidx⟩ hne
      simpa [AddTree.leaves_node, List.getElem_append_left hm] using
        ihl (hsub_l ht (addTree_eval_mem_aux hadd r hr_all)) ⟨m.val, hm⟩ hl_others
    · have hle : l.leaves.length ≤ m.val := Nat.le_of_not_lt hm
      have hl_all : ∀ x ∈ l.leaves, P x := fun x hx ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hidx : j < (AddTree.node l r).leaves.length := by omega
        have hne : (⟨j, hidx⟩ : Fin (AddTree.node l r).leaves.length) ≠ m :=
          fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega
        simpa [AddTree.leaves_node, List.getElem_append_left hj] using
          hothers ⟨j, hidx⟩ hne
      have hm' : m.val - l.leaves.length < r.leaves.length := by omega
      have hr_others : ∀ i : Fin r.leaves.length,
          i ≠ ⟨m.val - l.leaves.length, hm'⟩ → P r.leaves[i] := fun i hi ↦ by
        have hidx : l.leaves.length + i.val < (AddTree.node l r).leaves.length := by omega
        have hne : (⟨l.leaves.length + i.val, hidx⟩ : Fin (AddTree.node l r).leaves.length) ≠ m :=
          fun heq ↦ hi (Fin.ext (by have := congrArg Fin.val heq; dsimp only at this ⊢; omega))
        simpa [AddTree.leaves_node, List.getElem_append_right (Nat.le_add_right _ _)] using
          hothers ⟨l.leaves.length + i.val, hidx⟩ hne
      simpa [AddTree.leaves_node, List.getElem_append_right hle] using
        ihr (hsub_r ht (addTree_eval_mem_aux hadd l hl_all)) ⟨m.val - l.leaves.length, hm'⟩
          hr_others

end AddTreeAPI

section GeneralSubtractivityAndAvoidance

variable {R : Type*} [Distrib R]

/-- If all leaves of an addition tree lie in a left ideal `I`, then its evaluation lies in `I`. -/
theorem AddTree.eval_mem_left {I : RingoidLeftIdeal R} (t : AddTree R)
    (h : ∀ x ∈ t.leaves, x ∈ I) : t.eval ∈ I :=
  addTree_eval_mem_aux (fun _ _ ha hb ↦ I.add_mem ha hb) t h

/-- If all leaves of an addition tree lie in a right ideal `I`, then its evaluation lies in
`I`. -/
theorem AddTree.eval_mem_right {I : RingoidRightIdeal R} (t : AddTree R)
    (h : ∀ x ∈ t.leaves, x ∈ I) : t.eval ∈ I :=
  addTree_eval_mem_aux (fun _ _ ha hb ↦ I.add_mem ha hb) t h

/-- If all leaves of an addition tree lie in a two-sided ideal `I`, then its evaluation lies in
`I`. -/
theorem AddTree.eval_mem {I : RingoidIdeal R} (t : AddTree R)
    (h : ∀ x ∈ t.leaves, x ∈ I) : t.eval ∈ I :=
  addTree_eval_mem_aux (fun _ _ ha hb ↦ I.add_mem ha hb) t h

/-- Every parenthesized sum of elements of a two-sided ideal `I` lies in `I`. -/
theorem mem_of_mem_parenthesizedSums {I : RingoidIdeal R} {xs : List R} {x : R}
    (hx : x ∈ parenthesizedSums xs) (hxs : ∀ y ∈ xs, y ∈ I) : x ∈ I :=
  let ⟨t, h1, h2⟩ := hx; h2 ▸ t.eval_mem (h1 ▸ hxs)

/-- General subtractivity for left ideals of a ringoid: if a parenthesized sum of `xs` lies in a
subtractive left ideal `I` and all entries except index `m` lie in `I`, then `xs[m] ∈ I`. -/
theorem general_subtractivity_left {I : RingoidLeftIdeal R} (hI : I.IsSubtractive)
    {xs : List R} {x : R} (hx : x ∈ parenthesizedSums xs) (hxI : x ∈ I)
    (m : Fin xs.length) (hothers : ∀ i : Fin xs.length, i ≠ m → xs[i] ∈ I) :
    xs[m] ∈ I := by
  obtain ⟨t, rfl, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := RingoidLeftIdeal.isSubtractive_iff.mp hI
  exact addTree_subtractive_aux (fun _ _ ha hb ↦ I.add_mem ha hb) h1 h2 t hxI m hothers

/-- General subtractivity for right ideals of a ringoid: if a parenthesized sum of `xs` lies in a
subtractive right ideal `I` and all entries except index `m` lie in `I`, then `xs[m] ∈ I`. -/
theorem general_subtractivity_right {I : RingoidRightIdeal R} (hI : I.IsSubtractive)
    {xs : List R} {x : R} (hx : x ∈ parenthesizedSums xs) (hxI : x ∈ I)
    (m : Fin xs.length) (hothers : ∀ i : Fin xs.length, i ≠ m → xs[i] ∈ I) :
    xs[m] ∈ I := by
  obtain ⟨t, rfl, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := RingoidRightIdeal.isSubtractive_iff.mp hI
  exact addTree_subtractive_aux (fun _ _ ha hb ↦ I.add_mem ha hb) h1 h2 t hxI m hothers

/-- General subtractivity for two-sided ideals of a ringoid: if a parenthesized sum of `xs` lies
in a subtractive ideal `I` and all entries except index `m` lie in `I`, then `xs[m] ∈ I`. -/
theorem general_subtractivity {I : RingoidIdeal R} (hI : I.IsSubtractive)
    {xs : List R} {x : R} (hx : x ∈ parenthesizedSums xs) (hxI : x ∈ I)
    (m : Fin xs.length) (hothers : ∀ i : Fin xs.length, i ≠ m → xs[i] ∈ I) :
    xs[m] ∈ I := by
  obtain ⟨t, rfl, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := RingoidIdeal.isSubtractive_iff.mp hI
  exact addTree_subtractive_aux (fun _ _ ha hb ↦ I.add_mem ha hb) h1 h2 t hxI m hothers

/-- General subtractivity for `Fin n`-indexed families in a two-sided ideal. -/
theorem general_subtractivity_fin {I : RingoidIdeal R} (hI : I.IsSubtractive)
    {n : ℕ} {f : Fin n → R} {x : R} (hx : x ∈ parenthesizedSums (List.ofFn f)) (hxI : x ∈ I)
    (m : Fin n) (hothers : ∀ i : Fin n, i ≠ m → f i ∈ I) : f m ∈ I := by
  let m' : Fin (List.ofFn f).length := ⟨m.val, by simp⟩
  have hres := general_subtractivity hI hx hxI m' fun i hi ↦ by
    have hlt : i.val < n := by simpa using i.isLt
    have hne : (⟨i.val, hlt⟩ : Fin n) ≠ m :=
      fun heq ↦ hi (Fin.ext (by simpa [m'] using congrArg Fin.val heq))
    simpa [List.getElem_ofFn] using hothers ⟨i.val, hlt⟩ hne
  simpa [m', List.getElem_ofFn] using hres

/-! ### Avoidance of two subtractive ideals -/

private theorem avoidance_subtractive_aux {A B C : Set R} (hC : C ⊆ A ∪ B)
    (hadd : ∀ ⦃x y : R⦄, x ∈ C → y ∈ C → x + y ∈ C)
    (hA : ∀ ⦃x y : R⦄, x + y ∈ A → y ∈ A → x ∈ A)
    (hB : ∀ ⦃x y : R⦄, x + y ∈ B → x ∈ B → y ∈ B) : C ⊆ A ∨ C ⊆ B := by
  by_contra h
  push Not at h
  obtain ⟨x, hxC, hxA⟩ := Set.not_subset.mp h.1
  obtain ⟨y, hyC, hyB⟩ := Set.not_subset.mp h.2
  rcases hC (hadd hxC hyC) with hxyA | hxyB
  · exact hxA (hA hxyA ((hC hyC).resolve_right hyB))
  · exact hyB (hB hxyB ((hC hxC).resolve_left hxA))

/-- If a left ideal `C` is contained in the union of two subtractive left ideals `A` and `B`,
then `C ⊆ A` or `C ⊆ B`. -/
theorem avoidance_of_subtractive_leftIdeals {A B C : RingoidLeftIdeal R}
    (hC : (C : Set R) ⊆ (A : Set R) ∪ (B : Set R))
    (hA : A.IsSubtractive) (hB : B.IsSubtractive) :
    (C : Set R) ⊆ (A : Set R) ∨ (C : Set R) ⊆ (B : Set R) :=
  avoidance_subtractive_aux hC (fun _ _ hx hy ↦ C.add_mem hx hy)
    (RingoidLeftIdeal.isSubtractive_iff.mp hA).2 (RingoidLeftIdeal.isSubtractive_iff.mp hB).1

/-- If a right ideal `C` is contained in the union of two subtractive right ideals `A` and `B`,
then `C ⊆ A` or `C ⊆ B`. -/
theorem avoidance_of_subtractive_rightIdeals {A B C : RingoidRightIdeal R}
    (hC : (C : Set R) ⊆ (A : Set R) ∪ (B : Set R))
    (hA : A.IsSubtractive) (hB : B.IsSubtractive) :
    (C : Set R) ⊆ (A : Set R) ∨ (C : Set R) ⊆ (B : Set R) :=
  avoidance_subtractive_aux hC (fun _ _ hx hy ↦ C.add_mem hx hy)
    (RingoidRightIdeal.isSubtractive_iff.mp hA).2 (RingoidRightIdeal.isSubtractive_iff.mp hB).1

/-- If a two-sided ideal `C` is contained in the union of two subtractive ideals `A` and `B`,
then `C ⊆ A` or `C ⊆ B`. -/
theorem avoidance_of_subtractive_ideals {A B C : RingoidIdeal R}
    (hC : (C : Set R) ⊆ (A : Set R) ∪ (B : Set R))
    (hA : A.IsSubtractive) (hB : B.IsSubtractive) :
    (C : Set R) ⊆ (A : Set R) ∨ (C : Set R) ⊆ (B : Set R) :=
  avoidance_subtractive_aux hC (fun _ _ hx hy ↦ C.add_mem hx hy)
    (RingoidIdeal.isSubtractive_iff.mp hA).2 (RingoidIdeal.isSubtractive_iff.mp hB).1

end GeneralSubtractivityAndAvoidance

/-! ### Annihilator ideals of semigroup ringoids with zero -/

section AnnihilatorIdeals

variable {R : Type*} [RingoidWithZero R] [Std.Associative (α := R) (· * ·)]

/-- The left annihilator ideal `Ann_l(X) = {r ∈ R | ∀ x ∈ X, r * x = 0}` in a ringoid with zero
and associative multiplication. -/
def leftAnnihilator (X : Set R) : RingoidLeftIdeal R where
  carrier := {r : R | ∀ x ∈ X, r * x = 0}
  nonempty' := ⟨0, fun x _ ↦ zero_mul x⟩
  add_mem' a b ha hb x hx := by rw [right_distrib, ha x hx, hb x hx, zero_add]
  mul_mem_left' r a ha x hx := by
    rw [Std.Associative.assoc (op := (· * ·)) r a x, ha x hx, mul_zero]

/-- Membership characterization for `leftAnnihilator`. -/
@[simp, grind =]
theorem mem_leftAnnihilator_iff {X : Set R} {r : R} :
    r ∈ leftAnnihilator X ↔ ∀ x ∈ X, r * x = 0 := Iff.rfl

/-- For nonempty `X`, membership in `leftAnnihilator X` is equivalent to `r X = {0}`. -/
theorem mem_leftAnnihilator_iff_image_eq_zero {X : Set R} (hX : X.Nonempty) {r : R} :
    r ∈ leftAnnihilator X ↔ (r * ·) '' X = {0} := by
  constructor
  · intro hr
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hr x hx, fun h ↦ let ⟨x, hx⟩ := hX; ⟨x, hx, h ▸ hr x hx⟩⟩
  · intro himg x hx
    exact Set.mem_singleton_iff.mp (himg ▸ ⟨x, hx, rfl⟩)

/-- Every left annihilator ideal of a semigroup ringoid with zero is subtractive. -/
theorem leftAnnihilator_isSubtractive (X : Set R) : (leftAnnihilator X).IsSubtractive :=
  RingoidLeftIdeal.isSubtractive_iff.mpr
    ⟨fun a b hab ha x hx ↦ by
      have h := hab x hx; rwa [right_distrib, ha x hx, zero_add] at h,
     fun a b hab hb x hx ↦ by
      have h := hab x hx; rwa [right_distrib, hb x hx, add_zero] at h⟩

/-- The right annihilator ideal `Ann_r(X) = {s ∈ R | ∀ x ∈ X, x * s = 0}` in a ringoid with zero
and associative multiplication. -/
def rightAnnihilator (X : Set R) : RingoidRightIdeal R where
  carrier := {s : R | ∀ x ∈ X, x * s = 0}
  nonempty' := ⟨0, fun x _ ↦ mul_zero x⟩
  add_mem' a b ha hb x hx := by rw [left_distrib, ha x hx, hb x hx, zero_add]
  mul_mem_right' a r ha x hx := by
    rw [← Std.Associative.assoc (op := (· * ·)) x a r, ha x hx, zero_mul]

/-- Membership characterization for `rightAnnihilator`. -/
@[simp, grind =]
theorem mem_rightAnnihilator_iff {X : Set R} {s : R} :
    s ∈ rightAnnihilator X ↔ ∀ x ∈ X, x * s = 0 := Iff.rfl

/-- For nonempty `X`, membership in `rightAnnihilator X` is equivalent to `X s = {0}`. -/
theorem mem_rightAnnihilator_iff_image_eq_zero {X : Set R} (hX : X.Nonempty) {s : R} :
    s ∈ rightAnnihilator X ↔ (· * s) '' X = {0} := by
  constructor
  · intro hs
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hs x hx, fun h ↦ let ⟨x, hx⟩ := hX; ⟨x, hx, h ▸ hs x hx⟩⟩
  · intro himg x hx
    exact Set.mem_singleton_iff.mp (himg ▸ ⟨x, hx, rfl⟩)

/-- Every right annihilator ideal of a semigroup ringoid with zero is subtractive. -/
theorem rightAnnihilator_isSubtractive (X : Set R) : (rightAnnihilator X).IsSubtractive :=
  RingoidRightIdeal.isSubtractive_iff.mpr
    ⟨fun a b hab ha x hx ↦ by
      have h := hab x hx; rwa [left_distrib, ha x hx, zero_add] at h,
     fun a b hab hb x hx ↦ by
      have h := hab x hx; rwa [left_distrib, hb x hx, add_zero] at h⟩

/-- A left ideal `I` is a left annihilator ideal if `I = Ann_l(X)` for some nonempty `X ⊆ R`. -/
def IsLeftAnnihilatorIdeal (I : RingoidLeftIdeal R) : Prop :=
  ∃ X : Set R, X.Nonempty ∧ I = leftAnnihilator X

/-- Unfolding lemma for `IsLeftAnnihilatorIdeal`. -/
theorem isLeftAnnihilatorIdeal_def (I : RingoidLeftIdeal R) :
    IsLeftAnnihilatorIdeal I = ∃ X : Set R, X.Nonempty ∧ I = leftAnnihilator X := (rfl)

/-- Characterization of `IsLeftAnnihilatorIdeal`. -/
@[simp, grind =]
theorem isLeftAnnihilatorIdeal_iff {I : RingoidLeftIdeal R} :
    IsLeftAnnihilatorIdeal I ↔ ∃ X : Set R, X.Nonempty ∧ I = leftAnnihilator X := Iff.rfl

/-- A right ideal `I` is a right annihilator ideal if `I = Ann_r(X)` for some nonempty `X ⊆ R`. -/
def IsRightAnnihilatorIdeal (I : RingoidRightIdeal R) : Prop :=
  ∃ X : Set R, X.Nonempty ∧ I = rightAnnihilator X

/-- Unfolding lemma for `IsRightAnnihilatorIdeal`. -/
theorem isRightAnnihilatorIdeal_def (I : RingoidRightIdeal R) :
    IsRightAnnihilatorIdeal I = ∃ X : Set R, X.Nonempty ∧ I = rightAnnihilator X := (rfl)

/-- Characterization of `IsRightAnnihilatorIdeal`. -/
@[simp, grind =]
theorem isRightAnnihilatorIdeal_iff {I : RingoidRightIdeal R} :
    IsRightAnnihilatorIdeal I ↔ ∃ X : Set R, X.Nonempty ∧ I = rightAnnihilator X := Iff.rfl

/-- The intersection of `Ann_l(X_α)` equals `Ann_l(⋃_α X_α)`. -/
theorem iInter_leftAnnihilator {ι : Sort*} (X : ι → Set R) :
    RingoidLeftIdeal.iInter (fun α ↦ leftAnnihilator (X α))
      (ringoidLeftIdeal_iInter_nonempty _) = leftAnnihilator (⋃ α, X α) := by
  ext r
  simp only [RingoidLeftIdeal.mem_iInter_iff, mem_leftAnnihilator_iff, Set.mem_iUnion,
    forall_exists_index]
  exact ⟨fun h x α hx ↦ h α x hx, fun h α x hx ↦ h x α hx⟩

/-- The intersection of `Ann_r(X_α)` equals `Ann_r(⋃_α X_α)`. -/
theorem iInter_rightAnnihilator {ι : Sort*} (X : ι → Set R) :
    RingoidRightIdeal.iInter (fun α ↦ rightAnnihilator (X α))
      (ringoidRightIdeal_iInter_nonempty _) = rightAnnihilator (⋃ α, X α) := by
  ext s
  simp only [RingoidRightIdeal.mem_iInter_iff, mem_rightAnnihilator_iff, Set.mem_iUnion,
    forall_exists_index]
  exact ⟨fun h x α hx ↦ h α x hx, fun h α x hx ↦ h x α hx⟩

/-- An arbitrary intersection of left annihilator ideals is a left annihilator ideal. -/
theorem intersection_leftAnnihilatorIdeals {ι : Sort*} (I : ι → RingoidLeftIdeal R)
    (hI : ∀ α, IsLeftAnnihilatorIdeal (I α)) :
    IsLeftAnnihilatorIdeal (RingoidLeftIdeal.iInter I (ringoidLeftIdeal_iInter_nonempty I)) := by
  by_cases hne : Nonempty ι
  · classical
    choose X hXne hXeq using hI
    obtain ⟨α₀⟩ := hne
    obtain ⟨x₀, hx₀⟩ := hXne α₀
    refine ⟨⋃ α, X α, ⟨x₀, Set.mem_iUnion.mpr ⟨α₀, hx₀⟩⟩, ?_⟩
    ext r
    simp only [RingoidLeftIdeal.mem_iInter_iff, mem_leftAnnihilator_iff, Set.mem_iUnion,
      forall_exists_index]
    refine ⟨fun h x α hx ↦ (hXeq α ▸ h α) x hx, fun h α ↦ ?_⟩
    rw [hXeq α]
    exact fun x hx ↦ h x α hx
  · refine ⟨{0}, Set.singleton_nonempty 0, ?_⟩
    ext r
    simp only [RingoidLeftIdeal.mem_iInter_iff, mem_leftAnnihilator_iff, Set.mem_singleton_iff]
    exact ⟨fun _ _ hx ↦ hx ▸ mul_zero r, fun _ α ↦ False.elim (hne ⟨α⟩)⟩

/-- An arbitrary intersection of right annihilator ideals is a right annihilator ideal. -/
theorem intersection_rightAnnihilatorIdeals {ι : Sort*} (I : ι → RingoidRightIdeal R)
    (hI : ∀ α, IsRightAnnihilatorIdeal (I α)) :
    IsRightAnnihilatorIdeal
      (RingoidRightIdeal.iInter I (ringoidRightIdeal_iInter_nonempty I)) := by
  by_cases hne : Nonempty ι
  · classical
    choose X hXne hXeq using hI
    obtain ⟨α₀⟩ := hne
    obtain ⟨x₀, hx₀⟩ := hXne α₀
    refine ⟨⋃ α, X α, ⟨x₀, Set.mem_iUnion.mpr ⟨α₀, hx₀⟩⟩, ?_⟩
    ext s
    simp only [RingoidRightIdeal.mem_iInter_iff, mem_rightAnnihilator_iff, Set.mem_iUnion,
      forall_exists_index]
    refine ⟨fun h x α hx ↦ (hXeq α ▸ h α) x hx, fun h α ↦ ?_⟩
    rw [hXeq α]
    exact fun x hx ↦ h x α hx
  · refine ⟨{0}, Set.singleton_nonempty 0, ?_⟩
    ext s
    simp only [RingoidRightIdeal.mem_iInter_iff, mem_rightAnnihilator_iff, Set.mem_singleton_iff]
    exact ⟨fun _ _ hx ↦ hx ▸ zero_mul s, fun _ α ↦ False.elim (hne ⟨α⟩)⟩

end AnnihilatorIdeals

/-! ### Prime ideals of ringoids and Behrens' lemma -/

section PrimeIdealsAndBehrens

variable {R : Type*} [Distrib R]

/-- If `P` is a prime ideal of a ringoid `R` and `a, b ∉ P`, then there exist `a' ∈ (a)` and
`b' ∈ (b)` such that `a' * b' ∉ P`. -/
theorem RingoidIdeal.IsPrime.exists_mul_notMem {P : RingoidIdeal R} (hP : P.IsPrime)
    {a b : R} (ha : a ∉ P) (hb : b ∉ P) :
    ∃ a' ∈ RingoidIdeal.principal a, ∃ b' ∈ RingoidIdeal.principal b, a' * b' ∉ P := by
  by_contra! h
  have hsub : Set.image2 (· * ·) (RingoidIdeal.principal a : Set R)
      (RingoidIdeal.principal b : Set R) ⊆ (P : Set R) := by
    rintro _ ⟨a', ha', b', hb', rfl⟩; exact h a' ha' b' hb'
  rcases (RingoidIdeal.isPrime_iff.mp hP).2 a b hsub with haP | hbP
  · exact ha haP
  · exact hb hbP

/-- Universal disproof of the literal misprint `a'b' ∉ (a)(b)` for products of elements from
principal ideals `(a)` and `(b)`. -/
theorem primeidealringoid_literal_absurd (a b : R) :
    ¬ ∃ a' ∈ RingoidIdeal.principal a, ∃ b' ∈ RingoidIdeal.principal b,
      a' * b' ∉ Set.image2 (· * ·) (RingoidIdeal.principal a : Set R)
        (RingoidIdeal.principal b : Set R) :=
  fun ⟨a', ha', b', hb', hnot⟩ ↦ hnot ⟨a', ha', b', hb', rfl⟩

/-- The product set `I * J` of two ringoid ideals is nonempty. -/
theorem RingoidIdeal.mul_nonempty (I J : RingoidIdeal R) :
    (Set.image2 (· * ·) (I : Set R) (J : Set R)).Nonempty :=
  I.nonempty.image2 J.nonempty

/-- Equivalent characterizations of primality for a proper ideal of a ringoid. -/
theorem RingoidIdeal.isPrime_tfae {P : RingoidIdeal R} (hP : P.IsProper) :
    List.TFAE
      [ P.IsPrime,
        ∀ I J : RingoidIdeal R,
          Set.image2 (· * ·) (I : Set R) (J : Set R) ⊆ (P : Set R) →
            (I : Set R) ⊆ (P : Set R) ∨ (J : Set R) ⊆ (P : Set R),
        ∀ I J : RingoidIdeal R,
          (RingoidIdeal.span (Set.image2 (· * ·) (I : Set R) (J : Set R))
            (I.mul_nonempty J) : Set R) ⊆ (P : Set R) →
            (I : Set R) ⊆ (P : Set R) ∨ (J : Set R) ⊆ (P : Set R) ] := by
  tfae_have 3 → 2 := fun h3 I J hIJ ↦ h3 I J (RingoidIdeal.span_le_iff.mpr hIJ)
  tfae_have 2 → 3 := fun h2 I J hspan ↦
    h2 I J ((RingoidIdeal.subset_span (I.mul_nonempty J)).trans hspan)
  tfae_have 2 → 1 := fun h2 ↦
    RingoidIdeal.isPrime_iff.mpr ⟨hP, fun a b hab ↦
      (h2 (RingoidIdeal.principal a) (RingoidIdeal.principal b) hab).imp
        (fun ha ↦ ha (RingoidIdeal.mem_principal_self a))
        (fun hb ↦ hb (RingoidIdeal.mem_principal_self b))⟩
  tfae_have 1 → 2 := fun h1 I J hIJ ↦ by
    by_contra h
    push Not at h
    obtain ⟨a, haI, haP⟩ := Set.not_subset.mp h.1
    obtain ⟨b, hbJ, hbP⟩ := Set.not_subset.mp h.2
    obtain ⟨a', ha', b', hb', hnotP⟩ := h1.exists_mul_notMem haP hbP
    exact hnotP (hIJ ⟨a', RingoidIdeal.principal_subset_iff.mpr haI ha',
      b', RingoidIdeal.principal_subset_iff.mpr hbJ hb', rfl⟩)
  tfae_finish

/-- A proper ideal `P` of a ringoid is prime iff `IJ ⊆ P → I ⊆ P ∨ J ⊆ P` for all ideals
`I, J`. -/
theorem RingoidIdeal.isPrime_iff_mul_subset {P : RingoidIdeal R} (hP : P.IsProper) :
    P.IsPrime ↔
      ∀ I J : RingoidIdeal R,
        Set.image2 (· * ·) (I : Set R) (J : Set R) ⊆ (P : Set R) →
          (I : Set R) ⊆ (P : Set R) ∨ (J : Set R) ⊆ (P : Set R) :=
  (RingoidIdeal.isPrime_tfae hP).out 1 2

/-- A proper ideal `P` of a ringoid is prime iff `(IJ) ⊆ P → I ⊆ P ∨ J ⊆ P` for all ideals
`I, J`. -/
theorem RingoidIdeal.isPrime_iff_span_mul_subset {P : RingoidIdeal R} (hP : P.IsProper) :
    P.IsPrime ↔
      ∀ I J : RingoidIdeal R,
        (RingoidIdeal.span (Set.image2 (· * ·) (I : Set R) (J : Set R))
          (I.mul_nonempty J) : Set R) ⊆ (P : Set R) →
          (I : Set R) ⊆ (P : Set R) ∨ (J : Set R) ⊆ (P : Set R) :=
  (RingoidIdeal.isPrime_tfae hP).out 1 3

/-- Behrens' lemma for ringoids: for `2 ≤ n` prime ideals `P₁, …, Pₙ` and an ideal `I` of a
ringoid `R`, if for each `i` there exists `aᵢ ∈ I` with `aᵢ ∈ Pᵢ` and `aᵢ ∉ Pₖ` (`k ≠ i`), then
for each `l` there exists `bₗ ∈ I` outside `Pₗ` and lying in `Pᵢ` for all `i ≠ l`. -/
theorem behrens_lemma {n : ℕ} (hn : 2 ≤ n) (P : Fin n → RingoidIdeal R)
    (hP : ∀ i : Fin n, (P i).IsPrime) (I : RingoidIdeal R)
    (ha : ∀ i : Fin n, ∃ a ∈ I, a ∈ P i ∧ ∀ k : Fin n, k ≠ i → a ∉ P k) :
    ∀ l : Fin n, ∃ b ∈ I, b ∉ P l ∧ ∀ i : Fin n, i ≠ l → b ∈ P i := by
  classical
  choose a haI haP haNotP using ha
  intro l
  have hclaim : ∀ (T : Finset (Fin n)), T.Nonempty → l ∉ T →
      ∃ b ∈ I, b ∉ P l ∧ ∀ i ∈ T, b ∈ P i := fun T hTne ↦ by
    refine Finset.Nonempty.cons_induction (s := T) ?_ ?_ hTne
    · intro j hlj
      have hlj' : l ≠ j := fun heq ↦ hlj (Finset.mem_singleton.mpr heq)
      exact ⟨a j, haI j, haNotP j l hlj', fun i hi ↦ Finset.mem_singleton.mp hi ▸ haP j⟩
    · intro j T' hjT' hT'ne ih hlcons
      have hlj : l ≠ j := fun heq ↦ hlcons (Finset.mem_cons.mpr (Or.inl heq))
      obtain ⟨c, hcI, hcPl, hcT'⟩ := ih fun hl ↦ hlcons (Finset.mem_cons.mpr (Or.inr hl))
      obtain ⟨c', hc', a', ha', hmul⟩ := (hP l).exists_mul_notMem hcPl (haNotP j l hlj)
      refine ⟨c' * a', I.mul_mem_right a' (RingoidIdeal.principal_subset_iff.mpr hcI hc'),
        hmul, fun i hi ↦ ?_⟩
      rcases Finset.mem_cons.mp hi with rfl | hiT'
      · exact (P i).mul_mem_left c' (RingoidIdeal.principal_subset_iff.mpr (haP i) ha')
      · exact (P i).mul_mem_right a' (RingoidIdeal.principal_subset_iff.mpr (hcT' i hiT') hc')
  let S : Finset (Fin n) := Finset.univ.erase l
  have hSne : S.Nonempty := Finset.card_pos.mp <| by
    simp only [S, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨b, hbI, hbPl, hbS⟩ := hclaim S hSne (Finset.notMem_erase l Finset.univ)
  exact ⟨b, hbI, hbPl, fun i hil ↦ hbS i (Finset.mem_erase.mpr ⟨hil, Finset.mem_univ i⟩)⟩

end PrimeIdealsAndBehrens

/-! ### Explicit counterexamples for the two Section 2 errata -/

section Section2ErrataCounterexamples

/-- Concrete non-vacuous counterexample to the literal misprint `a'b' ∉ (a)(b)` for prime ideals
of ringoids, witnessed in `ℤ` by `P = {0}` and `a = b = 1`. -/
theorem primeidealringoid_literal_false :
    ∃ (P : RingoidIdeal ℤ) (a b : ℤ), P.IsPrime ∧ a ∉ P ∧ b ∉ P ∧
      ¬ ∃ a' ∈ RingoidIdeal.principal a, ∃ b' ∈ RingoidIdeal.principal b,
        a' * b' ∉ Set.image2 (· * ·) (RingoidIdeal.principal a : Set ℤ)
          (RingoidIdeal.principal b : Set ℤ) := by
  let P : RingoidIdeal ℤ :=
    { carrier := {0}
      nonempty' := ⟨0, rfl⟩
      add_mem' := fun _ _ hx hy ↦ by
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, add_zero]; rfl
      mul_mem_left' := fun _ _ hx ↦ by rw [Set.mem_singleton_iff.mp hx, mul_zero]; rfl
      mul_mem_right' := fun _ _ hx ↦ by rw [Set.mem_singleton_iff.mp hx, zero_mul]; rfl }
  have hPprime : P.IsPrime := RingoidIdeal.isPrime_iff.mpr
    ⟨RingoidIdeal.isProper_iff.mpr fun huniv ↦
        one_ne_zero (Set.mem_singleton_iff.mp (show (1 : ℤ) ∈ (P : Set ℤ) from huniv ▸ trivial)),
     fun x y hxy ↦ by
      have hmul : x * y = 0 := Set.mem_singleton_iff.mp
        (hxy ⟨x, RingoidIdeal.mem_principal_self x, y, RingoidIdeal.mem_principal_self y, rfl⟩)
      exact (mul_eq_zero.mp hmul).imp (fun h ↦ h) (fun h ↦ h)⟩
  have h1notP : (1 : ℤ) ∉ P := fun h1 ↦ one_ne_zero (Set.mem_singleton_iff.mp h1)
  exact ⟨P, 1, 1, hPprime, h1notP, h1notP, primeidealringoid_literal_absurd (1 : ℤ) (1 : ℤ)⟩

/-- Counterexample showing that Behrens' lemma fails for `n = 1`, witnessed on `ℤ` with
`P 0 = I = 2ℤ`. -/
theorem behrens_lemma_n_one_false :
    ∃ (P : Fin 1 → RingoidIdeal ℤ) (I : RingoidIdeal ℤ),
      (∀ i : Fin 1, (P i).IsPrime) ∧
      (∀ i : Fin 1, ∃ a ∈ I, a ∈ P i ∧ ∀ k : Fin 1, k ≠ i → a ∉ P k) ∧
      ¬ (∀ l : Fin 1, ∃ b ∈ I, b ∉ P l ∧ ∀ i : Fin 1, i ≠ l → b ∈ P i) := by
  let twoZ : RingoidIdeal ℤ :=
    { carrier := {z : ℤ | 2 ∣ z}
      nonempty' := ⟨0, dvd_zero 2⟩
      add_mem' := fun _ _ ha hb ↦ dvd_add ha hb
      mul_mem_left' := fun r _ ha ↦ dvd_mul_of_dvd_right ha r
      mul_mem_right' := fun _ r ha ↦ dvd_mul_of_dvd_left ha r }
  have htwoZ_prime : twoZ.IsPrime := RingoidIdeal.isPrime_iff.mpr
    ⟨RingoidIdeal.isProper_iff.mpr fun huniv ↦ by
        have h1 : (1 : ℤ) ∈ (twoZ : Set ℤ) := huniv ▸ trivial
        change (2 : ℤ) ∣ 1 at h1
        omega,
     fun x y hxy ↦ by
      have hmul : (2 : ℤ) ∣ x * y :=
        hxy ⟨x, RingoidIdeal.mem_principal_self x, y, RingoidIdeal.mem_principal_self y, rfl⟩
      rcases Int.emod_two_eq_zero_or_one x with hx | hx
      · exact Or.inl (Int.dvd_of_emod_eq_zero hx)
      · rcases Int.emod_two_eq_zero_or_one y with hy | hy
        · exact Or.inr (Int.dvd_of_emod_eq_zero hy)
        · exfalso
          have hmod : (x * y) % 2 = 0 := Int.emod_eq_zero_of_dvd hmul
          rw [Int.mul_emod, hx, hy] at hmod
          norm_num at hmod⟩
  refine ⟨fun _ ↦ twoZ, twoZ, fun _ ↦ htwoZ_prime, fun i ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨0, dvd_zero 2, dvd_zero 2, fun k hk ↦ absurd (Subsingleton.elim k i) hk⟩
  · obtain ⟨b, hbI, hbnotP, _⟩ := h 0
    exact hbnotP hbI

end Section2ErrataCounterexamples

end Papers.arxiv_2411_10725
