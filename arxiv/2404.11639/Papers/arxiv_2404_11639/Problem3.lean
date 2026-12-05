module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 49th Annual
   United States of America Mathematical Olympiad", arXiv:2404.11639 (v1),
   https://arxiv.org/abs/2404.11639v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fintype.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.Ring

/-!
# Shifted Quadratic Non-Residues Modulo an Odd Prime

For an odd prime $p$, an integer $x$ is a *quadratic non-residue* modulo $p$ if $p$ does not divide
$x - t^2$ for any integer $t$. Let $A$ denote the set of integers $a$ with $1 \le a < p$ such that
both $a$ and $4 - a$ are quadratic non-residues modulo $p$. This module proves in Lean with standard
axioms that the remainder when $\prod_{a \in A} a$ is divided by $p$ is always $2$, following the
finite-field pairing argument in $\mathbb{F}_p = \mathrm{ZMod}\ p$ via the map $n \mapsto n(4 - n)$
between unordered pairs $\{n, 4 - n\}$ of $A_{\mathbb{F}_p} \cup B_{\mathbb{F}_p}$ and elements of
$B_{\mathbb{F}_p} = \{b \in \mathbb{F}_p \mid
\mathrm{IsSquare}\ b \wedge \mathrm{IsSquare}\ (4 - b)\}$.

## Main declarations

* `Papers.arxiv_2404_11639.IsQuadNonResidue`: integer quadratic non-residue predicate modulo $p$.
* `Papers.arxiv_2404_11639.nonResidueShiftedSet`,
  `Papers.arxiv_2404_11639.nonResidueShiftedSetInt`: the sets of $a \in [1, p)$ (in $\mathbb{N}$
  and $\mathbb{Z}$) with $a$ and $4 - a$ quadratic non-residues modulo $p$.
* `Papers.arxiv_2404_11639.zmodSetA`, `Papers.arxiv_2404_11639.zmodSetB`: the sets of elements
  $x \in \mathrm{ZMod}\ p$ for which $x, 4 - x$ are both non-squares or both squares, respectively.
* `Papers.arxiv_2404_11639.zmodPairEquiv`: the bijection `zmodShiftedPairs p ≃ zmodSetB p` sending
  each unordered pair `s(n, 4 - n)` in `Sym2 (ZMod p)` to `n * (4 - n)`.
* `Papers.arxiv_2404_11639.zmodSetA_prod_eq_two`: $\prod_{a \in A_{\mathbb{F}_p}} a = 2$ in
  $\mathrm{ZMod}\ p$ for every odd prime $p$.
* `Papers.arxiv_2404_11639.prod_nonResidueShiftedSet_mod_eq_two`,
  `Papers.arxiv_2404_11639.prod_nonResidueShiftedSetInt_emod_eq_two`,
  `Papers.arxiv_2404_11639.prod_nonResidueShiftedSetInt_zmod_eq_two`: the product of $A$ leaves
  remainder $2$ modulo $p$ in $\mathbb{N}$, $\mathbb{Z}$, and $\mathrm{ZMod}\ p$.

## Source correspondence

* Problem statement and solution: `USAMO2020toMathMag.tex`,
  lines 126–145 (`arXiv:2404.11639v1`, Problem 3). In the second case $2 \in B_{\mathbb{F}_p}$,
  since $2 \in B_{\mathbb{F}_p} \setminus \{0, 4\}$ for $p \ge 5$, the fiber product over
  $(A_{\mathbb{F}_p} \cup B_{\mathbb{F}_p}) \setminus \{0, 2, 4\}$ equals
  $\prod_{b \in B_{\mathbb{F}_p} \setminus \{0, 4\}} b
  = 2 \prod_{b \in B_{\mathbb{F}_p} \setminus \{0, 2, 4\}} b$, and canceling
  $\prod_{b \in B_{\mathbb{F}_p} \setminus \{0, 2, 4\}} b \ne 0$ gives
  $\prod_{a \in A_{\mathbb{F}_p}} a = 2$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_11639

/-! ### Quadratic non-residues and shifted non-residue sets -/

/-- An integer `x` is a quadratic non-residue modulo `p` if `p` does not divide `x - t ^ 2` for any
integer `t`. -/
def IsQuadNonResidue (p : ℕ) (x : ℤ) : Prop :=
  ∀ t : ℤ, ¬ ((p : ℤ) ∣ x - t ^ 2)

/-- Definitional unfolding of `IsQuadNonResidue`. -/
theorem isQuadNonResidue_def (p : ℕ) (x : ℤ) :
    IsQuadNonResidue p x = ∀ t : ℤ, ¬ ((p : ℤ) ∣ x - t ^ 2) := by
  rfl

/-- Characterization of `IsQuadNonResidue` by non-divisibility of `x - t ^ 2` by `p`. -/
@[simp, grind =]
theorem isQuadNonResidue_iff (p : ℕ) (x : ℤ) :
    IsQuadNonResidue p x ↔ ∀ t : ℤ, ¬ ((p : ℤ) ∣ x - t ^ 2) := by
  rfl

private theorem intCast_zmod_surjective (p : ℕ) :
    Function.Surjective (Int.cast : ℤ → ZMod p) := by
  cases p with
  | zero =>
    intro u
    exact ⟨u, Int.cast_id⟩
  | succ n =>
    intro u
    exact ⟨(u.val : ℕ), by simp⟩

/-- An integer `x` is a quadratic non-residue modulo `p` if and only if its residue class in
`ZMod p` is not a square. -/
theorem isQuadNonResidue_iff_not_isSquare_zmod (p : ℕ) (x : ℤ) :
    IsQuadNonResidue p x ↔ ¬ IsSquare (x : ZMod p) := by
  constructor
  · intro h ⟨u, hu⟩
    obtain ⟨t, rfl⟩ := intCast_zmod_surjective p u
    have h0 : ((x - t ^ 2 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hu, sq]
      exact sub_self _
    exact h t ((ZMod.intCast_zmod_eq_zero_iff_dvd (x - t ^ 2) p).mp h0)
  · intro hnsq t hdvd
    have h0 : ((x - t ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (x - t ^ 2) p).mpr hdvd
    apply hnsq
    refine ⟨(t : ZMod p), ?_⟩
    have hsq : (x : ZMod p) - (t : ZMod p) ^ 2 = 0 := by simpa using h0
    rw [← sq]
    exact sub_eq_zero.mp hsq

private theorem isQuadNonResidue_zero_iff (x : ℤ) :
    IsQuadNonResidue 0 x ↔ ¬ (0 ≤ x ∧ (Nat.sqrt x.natAbs : ℤ) ^ 2 = x) := by
  simp only [isQuadNonResidue_iff, Nat.cast_zero, zero_dvd_iff, sub_eq_zero]
  constructor
  · rintro h ⟨_, hsq⟩
    exact h (Nat.sqrt x.natAbs : ℤ) hsq.symm
  · intro h t hxt
    apply h
    refine ⟨?_, ?_⟩
    · rw [hxt]
      exact sq_nonneg t
    · have habs : x.natAbs = t.natAbs * t.natAbs := by
        rw [hxt, sq, Int.natAbs_mul]
      rw [habs, Nat.sqrt_eq, sq]
      have htsq : (t.natAbs : ℤ) * (t.natAbs : ℤ) = t * t := by simp
      rw [htsq, ← sq, ← hxt]

/-- Computable decidability of `IsQuadNonResidue p x`. -/
instance instDecidableIsQuadNonResidue (p : ℕ) (x : ℤ) : Decidable (IsQuadNonResidue p x) :=
  match p with
  | 0 => decidable_of_iff (¬ (0 ≤ x ∧ (Nat.sqrt x.natAbs : ℤ) ^ 2 = x))
      (by exact (isQuadNonResidue_zero_iff x).symm)
  | n + 1 => decidable_of_iff (¬ IsSquare (x : ZMod (n + 1)))
      (by exact (isQuadNonResidue_iff_not_isSquare_zmod (n + 1) x).symm)

/-- The finite set of integers `a` with `1 ≤ a < p` such that both `a` and `4 - a` are quadratic
non-residues modulo `p`. -/
def nonResidueShiftedSetInt (p : ℕ) : Finset ℤ :=
  Finset.filter (fun a ↦ IsQuadNonResidue p a ∧ IsQuadNonResidue p (4 - a))
    (Finset.Ico (1 : ℤ) p)

/-- Definitional unfolding of `nonResidueShiftedSetInt`. -/
theorem nonResidueShiftedSetInt_def (p : ℕ) :
    nonResidueShiftedSetInt p =
      Finset.filter (fun a ↦ IsQuadNonResidue p a ∧ IsQuadNonResidue p (4 - a))
        (Finset.Ico (1 : ℤ) p) := by
  rfl

/-- Membership characterization for `nonResidueShiftedSetInt`. -/
@[simp, grind =]
theorem mem_nonResidueShiftedSetInt {p : ℕ} {a : ℤ} :
    a ∈ nonResidueShiftedSetInt p ↔
      (1 ≤ a ∧ a < p) ∧ IsQuadNonResidue p a ∧ IsQuadNonResidue p (4 - a) := by
  simp only [nonResidueShiftedSetInt, Finset.mem_filter, Finset.mem_Ico]

/-- The finite set of natural numbers `a` with `1 ≤ a < p` such that both `a` and `4 - a` are
quadratic non-residues modulo `p`. -/
def nonResidueShiftedSet (p : ℕ) : Finset ℕ :=
  Finset.filter (fun a : ℕ ↦ IsQuadNonResidue p (a : ℤ) ∧ IsQuadNonResidue p (4 - (a : ℤ)))
    (Finset.Ico 1 p)

/-- Definitional unfolding of `nonResidueShiftedSet`. -/
theorem nonResidueShiftedSet_def (p : ℕ) :
    nonResidueShiftedSet p =
      Finset.filter (fun a : ℕ ↦ IsQuadNonResidue p (a : ℤ) ∧ IsQuadNonResidue p (4 - (a : ℤ)))
        (Finset.Ico 1 p) := by
  rfl

/-- Membership characterization for `nonResidueShiftedSet`. -/
@[simp, grind =]
theorem mem_nonResidueShiftedSet {p a : ℕ} :
    a ∈ nonResidueShiftedSet p ↔
      (1 ≤ a ∧ a < p) ∧ IsQuadNonResidue p (a : ℤ) ∧ IsQuadNonResidue p (4 - (a : ℤ)) := by
  simp only [nonResidueShiftedSet, Finset.mem_filter, Finset.mem_Ico]

/-- `nonResidueShiftedSetInt p` is the image of `nonResidueShiftedSet p` under `Nat.cast`. -/
theorem nonResidueShiftedSetInt_eq_map (p : ℕ) :
    nonResidueShiftedSetInt p = (nonResidueShiftedSet p).map ⟨Nat.cast, Nat.cast_injective⟩ := by
  ext x
  simp only [mem_nonResidueShiftedSetInt, Finset.mem_map, Function.Embedding.coeFn_mk,
    mem_nonResidueShiftedSet]
  constructor
  · rintro ⟨⟨hx1, hxp⟩, h1, h2⟩
    lift x to ℕ using (by omega)
    exact ⟨x, ⟨⟨by omega, by omega⟩, h1, h2⟩, rfl⟩
  · rintro ⟨a, ⟨⟨ha1, hap⟩, h1, h2⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, h1, h2⟩

/-- The product of `nonResidueShiftedSetInt p` equals the integer cast of the product of
`nonResidueShiftedSet p`. -/
theorem prod_nonResidueShiftedSetInt_eq_natCast (p : ℕ) :
    (∏ a ∈ nonResidueShiftedSetInt p, a) = ((∏ a ∈ nonResidueShiftedSet p, a : ℕ) : ℤ) := by
  rw [nonResidueShiftedSetInt_eq_map, Finset.prod_map]
  simp

/-! ### Finite-field residue and non-residue sets in `ZMod p` -/

/-- The subset `A` of `ZMod p` consisting of elements `a` such that neither `a` nor `4 - a` is a
square in `ZMod p`. -/
def zmodSetA (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun a ↦ ¬ IsSquare a ∧ ¬ IsSquare (4 - a))

/-- Definitional unfolding of `zmodSetA`. -/
theorem zmodSetA_def (p : ℕ) [NeZero p] :
    zmodSetA p = Finset.univ.filter (fun a ↦ ¬ IsSquare a ∧ ¬ IsSquare (4 - a)) := by
  rfl

/-- Membership characterization for `zmodSetA`. -/
@[simp, grind =]
theorem mem_zmodSetA {p : ℕ} [NeZero p] {a : ZMod p} :
    a ∈ zmodSetA p ↔ ¬ IsSquare a ∧ ¬ IsSquare (4 - a) := by
  simp [zmodSetA]

/-- The subset `B` of `ZMod p` consisting of elements `b` such that both `b` and `4 - b` are
squares in `ZMod p`. -/
def zmodSetB (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun b ↦ IsSquare b ∧ IsSquare (4 - b))

/-- Definitional unfolding of `zmodSetB`. -/
theorem zmodSetB_def (p : ℕ) [NeZero p] :
    zmodSetB p = Finset.univ.filter (fun b ↦ IsSquare b ∧ IsSquare (4 - b)) := by
  rfl

/-- Membership characterization for `zmodSetB`. -/
@[simp, grind =]
theorem mem_zmodSetB {p : ℕ} [NeZero p] {b : ZMod p} :
    b ∈ zmodSetB p ↔ IsSquare b ∧ IsSquare (4 - b) := by
  simp [zmodSetB]

/-- Casting from `ℕ` to `ZMod p` maps `nonResidueShiftedSet p` bijectively onto `zmodSetA p`. -/
theorem zmodSetA_eq_image_nonResidueShiftedSet (p : ℕ) [NeZero p] :
    zmodSetA p = (nonResidueShiftedSet p).image Nat.cast := by
  ext x
  simp only [mem_zmodSetA, Finset.mem_image, mem_nonResidueShiftedSet]
  constructor
  · rintro ⟨hx1, hx2⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx1 IsSquare.zero
    have hval_pos : 1 ≤ x.val := by
      have hne : x.val ≠ 0 := (ZMod.val_ne_zero x).mpr hx0
      omega
    refine ⟨x.val, ⟨⟨hval_pos, ZMod.val_lt x⟩, ?_, ?_⟩, ZMod.natCast_zmod_val x⟩
    · rw [isQuadNonResidue_iff_not_isSquare_zmod]
      simpa [ZMod.natCast_zmod_val] using hx1
    · rw [isQuadNonResidue_iff_not_isSquare_zmod]
      simpa [ZMod.natCast_zmod_val] using hx2
  · rintro ⟨a, ⟨_, ha1, ha2⟩, rfl⟩
    rw [isQuadNonResidue_iff_not_isSquare_zmod] at ha1 ha2
    exact ⟨by simpa using ha1, by simpa using ha2⟩

/-- The product of `nonResidueShiftedSet p` cast to `ZMod p` equals the product of `zmodSetA p`. -/
theorem prod_nonResidueShiftedSet_zmod (p : ℕ) [NeZero p] :
    ((∏ a ∈ nonResidueShiftedSet p, a : ℕ) : ZMod p) = ∏ a ∈ zmodSetA p, a := by
  rw [zmodSetA_eq_image_nonResidueShiftedSet, Finset.prod_image]
  · simp
  · intro a ha b hb hab
    simp only [Finset.mem_coe, mem_nonResidueShiftedSet] at ha hb
    have hval := congr_arg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha.1.2, ZMod.val_natCast_of_lt hb.1.2] at hval

/-- The product of `nonResidueShiftedSetInt p` cast to `ZMod p` equals the product of
`zmodSetA p`. -/
theorem prod_nonResidueShiftedSetInt_zmod (p : ℕ) [NeZero p] :
    ((∏ a ∈ nonResidueShiftedSetInt p, a : ℤ) : ZMod p) = ∏ a ∈ zmodSetA p, a := by
  rw [prod_nonResidueShiftedSetInt_eq_natCast, Int.cast_natCast, prod_nonResidueShiftedSet_zmod]

/-! ### Base case `p = 3` and small-prime checks -/

/-- At `p = 3`, the natural-number shifted non-residue set is `{2}`. -/
theorem nonResidueShiftedSet_three : nonResidueShiftedSet 3 = {2} := by
  decide

/-- At `p = 3`, the integer shifted non-residue set is `{2}`. -/
theorem nonResidueShiftedSetInt_three : nonResidueShiftedSetInt 3 = {2} := by
  decide

/-- At `p = 3`, the finite-field set `zmodSetA 3` is `{2}`. -/
theorem zmodSetA_three : zmodSetA 3 = {2} := by
  decide

/-- At `p = 5`, the natural-number shifted non-residue set is `{2}`. -/
theorem nonResidueShiftedSet_five : nonResidueShiftedSet 5 = {2} := by
  decide

/-- At `p = 5`, the integer shifted non-residue set is `{2}`. -/
theorem nonResidueShiftedSetInt_five : nonResidueShiftedSetInt 5 = {2} := by
  decide

/-- At `p = 7`, the natural-number shifted non-residue set is `{5, 6}`. -/
theorem nonResidueShiftedSet_seven : nonResidueShiftedSet 7 = {5, 6} := by
  decide

/-- At `p = 7`, the integer shifted non-residue set is `{5, 6}`. -/
theorem nonResidueShiftedSetInt_seven : nonResidueShiftedSetInt 7 = {5, 6} := by
  decide

/-- At `p = 7`, the finite-field non-square set `zmodSetA 7` is `{5, 6}`. -/
theorem zmodSetA_seven : zmodSetA 7 = {5, 6} := by
  decide

/-- At `p = 7`, the finite-field square set `zmodSetB 7` is `{0, 2, 4}`. -/
theorem zmodSetB_seven : zmodSetB 7 = {0, 2, 4} := by
  decide

/-! ### Quadratic residue and non-residue product laws in `ZMod p` -/

private theorem prime_ne_two_of_odd {p : ℕ} (hodd : Odd p) : p ≠ 2 := by
  rintro rfl
  obtain ⟨k, hk⟩ := hodd
  omega

private theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hp : p.Prime := Fact.out
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hp1 | hp2
  · exact hp.ne_one hp1
  · exact prime_ne_two_of_odd hodd hp2

private theorem two_ne_four_zmod {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    (2 : ZMod p) ≠ 4 := by
  intro h
  have h0 : (2 : ZMod p) = 0 := by
    have hsub : (4 : ZMod p) - 2 = 4 - 4 := congr_arg (fun x : ZMod p ↦ 4 - x) h
    have h42 : (4 : ZMod p) - 2 = 2 := by ring
    rw [h42, sub_self] at hsub
    exact hsub
  exact two_ne_zero_zmod hodd h0

/-- In `ZMod p`, the product of two squares is a square. -/
theorem isSquare_mul_of_isSquare {p : ℕ} {a b : ZMod p} (ha : IsSquare a) (hb : IsSquare b) :
    IsSquare (a * b) :=
  ha.mul hb

/-- In `ZMod p` for a prime `p`, the product of two non-squares is a square. -/
theorem isSquare_mul_of_not_isSquare {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha IsSquare.zero
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb IsSquare.zero
  have hqa : quadraticChar (ZMod p) a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have hqb : quadraticChar (ZMod p) b = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hb
  refine (quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0)).mp ?_
  rw [map_mul, hqa, hqb]
  norm_num

/-- In `ZMod p` for a prime `p`, the product of a nonzero square and a non-square is a
non-square. -/
theorem not_isSquare_mul_of_isSquare_of_not_isSquare {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha0 : a ≠ 0) (ha : IsSquare a) (hb : ¬ IsSquare b) : ¬ IsSquare (a * b) := by
  rcases ha with ⟨r, rfl⟩
  rintro ⟨s, hs⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact ha0 (mul_zero 0)
  apply hb
  refine ⟨s * r⁻¹, ?_⟩
  have hrr : (r * r)⁻¹ = r⁻¹ * r⁻¹ := by
    rw [mul_inv_rev]
  calc
    b = (r * r * b) * (r * r)⁻¹ := by
      rw [mul_right_comm, mul_inv_cancel₀ ha0, one_mul]
    _ = (s * s) * (r⁻¹ * r⁻¹) := by rw [hs, hrr]
    _ = (s * r⁻¹) * (s * r⁻¹) := by ring

/-! ### Basic properties of `zmodSetA` and `zmodSetB` -/

/-- `0` belongs to `zmodSetB p`. -/
theorem zero_mem_zmodSetB (p : ℕ) [NeZero p] : (0 : ZMod p) ∈ zmodSetB p := by
  rw [mem_zmodSetB]
  exact ⟨IsSquare.zero, ⟨2, by ring⟩⟩

/-- `4` belongs to `zmodSetB p`. -/
theorem four_mem_zmodSetB (p : ℕ) [NeZero p] : (4 : ZMod p) ∈ zmodSetB p := by
  rw [mem_zmodSetB]
  refine ⟨⟨2, by ring⟩, ?_⟩
  rw [sub_self]
  exact IsSquare.zero

/-- `2` belongs to `zmodSetA p ∪ zmodSetB p`. -/
theorem two_mem_zmodSetA_union_zmodSetB (p : ℕ) [NeZero p] :
    (2 : ZMod p) ∈ zmodSetA p ∪ zmodSetB p := by
  rw [Finset.mem_union, mem_zmodSetA, mem_zmodSetB]
  have h42 : (4 : ZMod p) - 2 = 2 := by ring
  rw [h42]
  by_cases h : IsSquare (2 : ZMod p)
  · exact Or.inr ⟨h, h⟩
  · exact Or.inl ⟨h, h⟩

/-- `zmodSetA p` and `zmodSetB p` are disjoint. -/
theorem disjoint_zmodSetA_zmodSetB (p : ℕ) [NeZero p] :
    Disjoint (zmodSetA p) (zmodSetB p) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  exact (mem_zmodSetA.mp hxA).1 (mem_zmodSetB.mp hxB).1

/-- `0` does not belong to `zmodSetA p`. -/
theorem zero_notMem_zmodSetA (p : ℕ) [NeZero p] : (0 : ZMod p) ∉ zmodSetA p := by
  rw [mem_zmodSetA]
  intro h
  exact h.1 IsSquare.zero

/-- `4` does not belong to `zmodSetA p`. -/
theorem four_notMem_zmodSetA (p : ℕ) [NeZero p] : (4 : ZMod p) ∉ zmodSetA p := by
  rw [mem_zmodSetA]
  intro h
  exact h.1 ⟨2, by ring⟩

/-- `zmodSetA p` is closed under `a ↦ 4 - a`. -/
theorem four_sub_mem_zmodSetA {p : ℕ} [NeZero p] {a : ZMod p} (ha : a ∈ zmodSetA p) :
    4 - a ∈ zmodSetA p := by
  rw [mem_zmodSetA] at ha ⊢
  have h4 : 4 - (4 - a) = a := by ring
  rw [h4]
  exact ⟨ha.2, ha.1⟩

/-- `zmodSetB p` is closed under `b ↦ 4 - b`. -/
theorem four_sub_mem_zmodSetB {p : ℕ} [NeZero p] {b : ZMod p} (hb : b ∈ zmodSetB p) :
    4 - b ∈ zmodSetB p := by
  rw [mem_zmodSetB] at hb ⊢
  have h4 : 4 - (4 - b) = b := by ring
  rw [h4]
  exact ⟨hb.2, hb.1⟩

/-! ### The map `n ↦ n * (4 - n)` and the unordered-pair bijection -/

/-- For a prime `p`, if `n ∈ zmodSetA p ∪ zmodSetB p`, then `n * (4 - n) ∈ zmodSetB p`. -/
theorem mul_four_sub_mem_zmodSetB {p : ℕ} [Fact p.Prime] {n : ZMod p}
    (hn : n ∈ zmodSetA p ∪ zmodSetB p) : n * (4 - n) ∈ zmodSetB p := by
  rw [mem_zmodSetB]
  refine ⟨?_, ⟨n - 2, by ring⟩⟩
  rcases Finset.mem_union.mp hn with hnA | hnB
  · rw [mem_zmodSetA] at hnA
    exact isSquare_mul_of_not_isSquare hnA.1 hnA.2
  · rw [mem_zmodSetB] at hnB
    exact isSquare_mul_of_isSquare hnB.1 hnB.2

/-- Conversely, for a prime `p`, every `b ∈ zmodSetB p` is of the form `n * (4 - n)` for some
`n ∈ zmodSetA p ∪ zmodSetB p`. -/
theorem exists_mem_zmodSetA_union_zmodSetB_mul_four_sub {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (hb : b ∈ zmodSetB p) :
    ∃ n ∈ zmodSetA p ∪ zmodSetB p, n * (4 - n) = b := by
  rw [mem_zmodSetB] at hb
  rcases hb with ⟨hb_sq, ⟨r, hr⟩⟩
  refine ⟨r + 2, ?_, ?_⟩
  · rw [Finset.mem_union, mem_zmodSetA, mem_zmodSetB]
    have hprod : (r + 2) * (4 - (r + 2)) = b := by
      calc
        (r + 2) * (4 - (r + 2)) = 4 - r * r := by ring
        _ = b := by rw [← hr]; ring
    by_cases h1 : IsSquare (r + 2)
    · right
      refine ⟨h1, ?_⟩
      by_contra h2
      by_cases hn0 : r + 2 = 0
      · apply h2
        rw [hn0, sub_zero]
        exact ⟨2, by ring⟩
      · exact not_isSquare_mul_of_isSquare_of_not_isSquare hn0 h1 h2 (hprod ▸ hb_sq)
    · left
      refine ⟨h1, ?_⟩
      by_contra h2
      by_cases hm0 : 4 - (r + 2) = 0
      · apply h1
        have hn4 : r + 2 = 4 := by
          calc
            r + 2 = 4 - (4 - (r + 2)) := by ring
            _ = 4 := by rw [hm0, sub_zero]
        rw [hn4]
        exact ⟨2, by ring⟩
      · have hprod' : (4 - (r + 2)) * (r + 2) = b := by rw [mul_comm, hprod]
        exact not_isSquare_mul_of_isSquare_of_not_isSquare hm0 h2 h1 (hprod' ▸ hb_sq)
  · calc
      (r + 2) * (4 - (r + 2)) = 4 - r * r := by ring
      _ = b := by rw [← hr]; ring

/-- In `ZMod p` for a prime `p`, `m * (4 - m) = n * (4 - n)` holds if and only if `m = n` or
`m = 4 - n`. -/
theorem mul_four_sub_eq_iff {p : ℕ} [Fact p.Prime] (m n : ZMod p) :
    m * (4 - m) = n * (4 - n) ↔ m = n ∨ m = 4 - n := by
  have hfac : m * (4 - m) - n * (4 - n) = -(m - n) * (m - (4 - n)) := by ring
  rw [← sub_eq_zero, hfac, mul_eq_zero, neg_eq_zero, sub_eq_zero, sub_eq_zero]

private theorem mul_four_sub_eq_zero_iff {p : ℕ} [Fact p.Prime] (n : ZMod p) :
    n * (4 - n) = 0 ↔ n = 0 ∨ n = 4 := by
  rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (4 : ZMod p))]

/-- In `ZMod p` for a prime `p`, `n * (4 - n) = 4` holds if and only if `n = 2`. -/
theorem mul_four_sub_eq_four_iff {p : ℕ} [Fact p.Prime] (n : ZMod p) :
    n * (4 - n) = 4 ↔ n = 2 := by
  have hsq : n * (4 - n) - 4 = -((n - 2) ^ 2) := by ring
  rw [← sub_eq_zero, hsq, neg_eq_zero, sq_eq_zero_iff, sub_eq_zero]

/-- For an odd prime `p`, `n = 4 - n` in `ZMod p` holds if and only if `n = 2`. -/
theorem eq_four_sub_iff {p : ℕ} [Fact p.Prime] (hodd : Odd p) (n : ZMod p) :
    n = 4 - n ↔ n = 2 := by
  constructor
  · intro h
    have h2 : 2 * (n - 2) = 0 := by
      calc
        2 * (n - 2) = n - (4 - n) := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp h2 with h20 | hn2
    · exact (two_ne_zero_zmod hodd h20).elim
    · exact sub_eq_zero.mp hn2
  · rintro rfl
    ring

/-- The product of the two entries of an unordered pair in `Sym2 (ZMod p)`. -/
def sym2Prod (p : ℕ) : Sym2 (ZMod p) → ZMod p :=
  Sym2.lift ⟨fun x y ↦ x * y, mul_comm⟩

/-- Evaluation of `sym2Prod` on an unordered pair `s(x, y)`. -/
@[simp, grind =]
theorem sym2Prod_mk (p : ℕ) (x y : ZMod p) : sym2Prod p s(x, y) = x * y := by
  rfl

/-- The finite set of unordered pairs `s(n, 4 - n)` in `Sym2 (ZMod p)` with
`n ∈ zmodSetA p ∪ zmodSetB p`. -/
def zmodShiftedPairs (p : ℕ) [NeZero p] : Finset (Sym2 (ZMod p)) :=
  (zmodSetA p ∪ zmodSetB p).image (fun n ↦ s(n, 4 - n))

/-- Membership characterization for `zmodShiftedPairs`. -/
@[simp, grind =]
theorem mem_zmodShiftedPairs {p : ℕ} [NeZero p] {u : Sym2 (ZMod p)} :
    u ∈ zmodShiftedPairs p ↔ ∃ n ∈ zmodSetA p ∪ zmodSetB p, s(n, 4 - n) = u := by
  simp [zmodShiftedPairs]

private theorem sym2Prod_mem_zmodSetB {p : ℕ} [Fact p.Prime]
    {u : Sym2 (ZMod p)} (hu : u ∈ zmodShiftedPairs p) :
    sym2Prod p u ∈ zmodSetB p := by
  rcases mem_zmodShiftedPairs.mp hu with ⟨n, hn, rfl⟩
  simpa using mul_four_sub_mem_zmodSetB hn

private theorem zmodPairMap_bijective {p : ℕ} [Fact p.Prime] :
    Function.Bijective
      (fun u : zmodShiftedPairs p ↦
        (⟨sym2Prod p u.1, sym2Prod_mem_zmodSetB u.2⟩ : zmodSetB p)) := by
  constructor
  · rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
    rcases mem_zmodShiftedPairs.mp hu₁ with ⟨m, _, rfl⟩
    rcases mem_zmodShiftedPairs.mp hu₂ with ⟨n, _, rfl⟩
    apply Subtype.ext
    change s(m, 4 - m) = s(n, 4 - n)
    have hprod : m * (4 - m) = n * (4 - n) := by
      simpa using congr_arg Subtype.val h
    rcases (mul_four_sub_eq_iff m n).mp hprod with rfl | rfl
    · rfl
    · have h4 : 4 - (4 - n) = n := by ring
      rw [h4, Sym2.eq_swap]
  · rintro ⟨b, hb⟩
    rcases exists_mem_zmodSetA_union_zmodSetB_mul_four_sub hb with ⟨n, hn, rfl⟩
    refine ⟨⟨s(n, 4 - n), mem_zmodShiftedPairs.mpr ⟨n, hn, rfl⟩⟩, ?_⟩
    rfl

/-- For a prime `p`, the map `s(n, 4 - n) ↦ n * (4 - n)` is a bijection between the unordered
pairs `zmodShiftedPairs p` of `zmodSetA p ∪ zmodSetB p` and the elements of `zmodSetB p`. -/
noncomputable def zmodPairEquiv (p : ℕ) [Fact p.Prime] :
    zmodShiftedPairs p ≃ zmodSetB p :=
  Equiv.ofBijective _ zmodPairMap_bijective

/-- Evaluation of `zmodPairEquiv` via `sym2Prod`. -/
@[simp, grind =]
theorem zmodPairEquiv_apply (p : ℕ) [Fact p.Prime] (u : zmodShiftedPairs p) :
    (zmodPairEquiv p u : ZMod p) = sym2Prod p u.1 := by
  rfl

/-- Evaluation of `zmodPairEquiv` on an explicit pair `s(n, 4 - n)`. -/
theorem zmodPairEquiv_mk (p : ℕ) [Fact p.Prime] {n : ZMod p}
    (hn : n ∈ zmodSetA p ∪ zmodSetB p) :
    (zmodPairEquiv p ⟨s(n, 4 - n), mem_zmodShiftedPairs.mpr ⟨n, hn, rfl⟩⟩ : ZMod p) =
      n * (4 - n) := by
  rfl

/-- Under `zmodPairEquiv`, the pair `{0, 4}` maps to `0`. -/
theorem zmodPairEquiv_zero_four (p : ℕ) [Fact p.Prime] :
    (zmodPairEquiv p
        ⟨s(0, 4), mem_zmodShiftedPairs.mpr
          ⟨0, Finset.mem_union_right _ (zero_mem_zmodSetB p), by ring_nf⟩⟩ : ZMod p) = 0 := by
  simp

/-- Under `zmodPairEquiv`, the pair `{2, 2}` maps to `4`. -/
theorem zmodPairEquiv_two_two (p : ℕ) [Fact p.Prime] :
    (zmodPairEquiv p
        ⟨s(2, 2), mem_zmodShiftedPairs.mpr
          ⟨2, two_mem_zmodSetA_union_zmodSetB p, by ring_nf⟩⟩ : ZMod p) = 4 := by
  simp only [zmodPairEquiv_apply, sym2Prod_mk]
  ring

/-- For an odd prime `p`, a shifted pair `u ∈ zmodShiftedPairs p` is diagonal (`{2, 2}`) if and
only if `zmodPairEquiv p u` equals `4`. -/
theorem zmodShiftedPairs_isDiag_iff {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (u : zmodShiftedPairs p) :
    u.1.IsDiag ↔ (zmodPairEquiv p u : ZMod p) = 4 := by
  rcases u with ⟨u, hu⟩
  rcases mem_zmodShiftedPairs.mp hu with ⟨n, _, rfl⟩
  rw [Sym2.mk_isDiag_iff, eq_four_sub_iff hodd, zmodPairEquiv_apply, sym2Prod_mk,
    mul_four_sub_eq_four_iff]

/-! ### Fiberwise product identity and evaluation of `∏ a ∈ zmodSetA p, a` -/

private theorem mem_sdiff_zero_two_four_iff {p : ℕ} {x : ZMod p} {s : Finset (ZMod p)} :
    x ∈ s \ {0, 2, 4} ↔ x ∈ s ∧ x ≠ 0 ∧ x ≠ 2 ∧ x ≠ 4 := by
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]

private theorem mem_sdiff_zero_four_iff {p : ℕ} {x : ZMod p} {s : Finset (ZMod p)} :
    x ∈ s \ {0, 4} ↔ x ∈ s ∧ x ≠ 0 ∧ x ≠ 4 := by
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]

/-- For an odd prime `p`, the product of `(zmodSetA p ∪ zmodSetB p) \ {0, 2, 4}` equals the
product of `zmodSetB p \ {0, 4}` via the two-to-one fibers `{n, 4 - n}` of `n ↦ n * (4 - n)`. -/
theorem zmodSetAB_sdiff_prod_eq_zmodSetB_sdiff_prod {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    ∏ n ∈ (zmodSetA p ∪ zmodSetB p) \ {0, 2, 4}, n = ∏ b ∈ zmodSetB p \ {0, 4}, b := by
  let S : Finset (ZMod p) := (zmodSetA p ∪ zmodSetB p) \ {0, 2, 4}
  let T : Finset (ZMod p) := zmodSetB p \ {0, 4}
  let g : ZMod p → ZMod p := fun n ↦ n * (4 - n)
  have hmaps : ∀ n ∈ S, g n ∈ T := by
    intro n hn
    rcases mem_sdiff_zero_two_four_iff.mp hn with ⟨hnAB, hn0, hn2, hn4⟩
    refine mem_sdiff_zero_four_iff.mpr ⟨mul_four_sub_mem_zmodSetB hnAB, ?_, ?_⟩
    · change ¬ (n * (4 - n) = 0)
      rw [mul_four_sub_eq_zero_iff]
      rintro (rfl | rfl)
      · exact hn0 rfl
      · exact hn4 rfl
    · change ¬ (n * (4 - n) = 4)
      rw [mul_four_sub_eq_four_iff]
      exact hn2
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun b hb ↦ ?_
  rcases mem_sdiff_zero_four_iff.mp hb with ⟨hbB, hb0, hb4⟩
  rcases exists_mem_zmodSetA_union_zmodSetB_mul_four_sub hbB with ⟨n₀, hn₀AB, rfl⟩
  have hn₀0 : n₀ ≠ 0 := by
    rintro rfl
    exact hb0 (zero_mul _)
  have hn₀4 : n₀ ≠ 4 := by
    rintro rfl
    exact hb0 (by ring)
  have hn₀2 : n₀ ≠ 2 := by
    rintro rfl
    exact hb4 (by ring)
  have hn₀S : n₀ ∈ S := mem_sdiff_zero_two_four_iff.mpr ⟨hn₀AB, hn₀0, hn₀2, hn₀4⟩
  have h4n₀AB : 4 - n₀ ∈ zmodSetA p ∪ zmodSetB p := by
    rcases Finset.mem_union.mp hn₀AB with hA | hB
    · exact Finset.mem_union_left _ (four_sub_mem_zmodSetA hA)
    · exact Finset.mem_union_right _ (four_sub_mem_zmodSetB hB)
  have h4n₀0 : 4 - n₀ ≠ 0 := by
    intro h
    exact hn₀4 (sub_eq_zero.mp h).symm
  have h4n₀2 : 4 - n₀ ≠ 2 := by
    intro h
    apply hn₀2
    calc
      n₀ = 4 - (4 - n₀) := by ring
      _ = 2 := by rw [h]; ring
  have h4n₀4 : 4 - n₀ ≠ 4 := by
    intro h
    apply hn₀0
    calc
      n₀ = 4 - (4 - n₀) := by ring
      _ = 0 := by rw [h, sub_self]
  have h4n₀S : 4 - n₀ ∈ S := mem_sdiff_zero_two_four_iff.mpr ⟨h4n₀AB, h4n₀0, h4n₀2, h4n₀4⟩
  have hfib : S.filter (fun m ↦ g m = g n₀) = {n₀, 4 - n₀} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, g,
      mul_four_sub_eq_iff]
    constructor
    · exact fun h ↦ h.2
    · rintro (rfl | rfl)
      · exact ⟨hn₀S, Or.inl rfl⟩
      · exact ⟨h4n₀S, Or.inr rfl⟩
  have hne : n₀ ≠ 4 - n₀ := by
    intro h
    exact hn₀2 ((eq_four_sub_iff hodd n₀).mp h)
  rw [hfib, Finset.prod_pair hne]

private theorem zmodSetB_sdiff_zero_four_prod_ne_zero {p : ℕ} [Fact p.Prime] :
    ∏ b ∈ zmodSetB p \ {0, 4}, b ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro b hb
  exact (mem_sdiff_zero_four_iff.mp hb).2.1

private theorem zmodSetB_sdiff_zero_two_four_prod_ne_zero {p : ℕ} [Fact p.Prime] :
    ∏ b ∈ zmodSetB p \ {0, 2, 4}, b ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro b hb
  exact (mem_sdiff_zero_two_four_iff.mp hb).2.1

/-- When `2 ∈ zmodSetA p` for an odd prime `p`, the product of `zmodSetA p \ {2}` is `1`. -/
theorem zmodSetA_sdiff_two_prod_eq_one {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (h2 : (2 : ZMod p) ∈ zmodSetA p) :
    ∏ a ∈ zmodSetA p \ {2}, a = 1 := by
  have h2notB : (2 : ZMod p) ∉ zmodSetB p :=
    Finset.disjoint_left.mp (disjoint_zmodSetA_zmodSetB p) h2
  have hdecomp :
      (zmodSetA p ∪ zmodSetB p) \ {0, 2, 4} = (zmodSetA p \ {2}) ∪ (zmodSetB p \ {0, 4}) := by
    ext x
    rw [mem_sdiff_zero_two_four_iff, Finset.mem_union, Finset.mem_union,
      mem_sdiff_zero_four_iff, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hxAB | hxAB, hx0, hx2, hx4⟩
      · exact Or.inl ⟨hxAB, hx2⟩
      · exact Or.inr ⟨hxAB, hx0, hx4⟩
    · rintro (⟨hxA, hx2⟩ | ⟨hxB, hx0, hx4⟩)
      · refine ⟨Or.inl hxA, ?_, hx2, ?_⟩
        · rintro rfl; exact zero_notMem_zmodSetA p hxA
        · rintro rfl; exact four_notMem_zmodSetA p hxA
      · refine ⟨Or.inr hxB, hx0, ?_, hx4⟩
        rintro rfl
        exact h2notB hxB
  have hdisj : Disjoint (zmodSetA p \ {2}) (zmodSetB p \ {0, 4}) :=
    (disjoint_zmodSetA_zmodSetB p).mono Finset.sdiff_subset Finset.sdiff_subset
  have hprod := zmodSetAB_sdiff_prod_eq_zmodSetB_sdiff_prod hodd
  rw [hdecomp, Finset.prod_union hdisj] at hprod
  exact mul_right_cancel₀ zmodSetB_sdiff_zero_four_prod_ne_zero (by simpa using hprod)

/-- When `2 ∈ zmodSetA p` for an odd prime `p`, the product of `zmodSetA p` is `2`. -/
theorem zmodSetA_prod_eq_two_of_two_mem_zmodSetA {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (h2 : (2 : ZMod p) ∈ zmodSetA p) :
    ∏ a ∈ zmodSetA p, a = 2 := by
  have herase : (zmodSetA p).erase 2 = zmodSetA p \ {2} := by
    ext x
    simp [and_comm]
  rw [← Finset.mul_prod_erase (zmodSetA p) (fun x ↦ x) h2, herase,
    zmodSetA_sdiff_two_prod_eq_one hodd h2, mul_one]

/-- When `2 ∈ zmodSetB p` for an odd prime `p`, the product of
`(zmodSetA p ∪ zmodSetB p) \ {0, 2, 4}` equals twice the product of `zmodSetB p \ {0, 2, 4}`. -/
theorem zmodSetAB_sdiff_prod_eq_two_mul_zmodSetB_sdiff {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (h2 : (2 : ZMod p) ∈ zmodSetB p) :
    ∏ n ∈ (zmodSetA p ∪ zmodSetB p) \ {0, 2, 4}, n = 2 * ∏ b ∈ zmodSetB p \ {0, 2, 4}, b := by
  rw [zmodSetAB_sdiff_prod_eq_zmodSetB_sdiff_prod hodd]
  have h2mem : (2 : ZMod p) ∈ zmodSetB p \ {0, 4} :=
    mem_sdiff_zero_four_iff.mpr ⟨h2, two_ne_zero_zmod hodd, two_ne_four_zmod hodd⟩
  have herase : (zmodSetB p \ {0, 4}).erase 2 = zmodSetB p \ {0, 2, 4} := by
    ext x
    simp only [Finset.mem_erase, mem_sdiff_zero_four_iff, mem_sdiff_zero_two_four_iff]
    tauto
  rw [← Finset.mul_prod_erase (zmodSetB p \ {0, 4}) (fun x ↦ x) h2mem, herase]

/-- When `2 ∈ zmodSetB p` for an odd prime `p`, the product of `zmodSetA p` is `2`. -/
theorem zmodSetA_prod_eq_two_of_two_mem_zmodSetB {p : ℕ} [Fact p.Prime] (hodd : Odd p)
    (h2 : (2 : ZMod p) ∈ zmodSetB p) :
    ∏ a ∈ zmodSetA p, a = 2 := by
  have h2notA : (2 : ZMod p) ∉ zmodSetA p :=
    Finset.disjoint_right.mp (disjoint_zmodSetA_zmodSetB p) h2
  have hdecomp :
      (zmodSetA p ∪ zmodSetB p) \ {0, 2, 4} = zmodSetA p ∪ (zmodSetB p \ {0, 2, 4}) := by
    ext x
    simp only [mem_sdiff_zero_two_four_iff, Finset.mem_union]
    constructor
    · rintro ⟨hxAB | hxAB, hx0, hx2, hx4⟩
      · exact Or.inl hxAB
      · exact Or.inr ⟨hxAB, hx0, hx2, hx4⟩
    · rintro (hxA | ⟨hxB, hx0, hx2, hx4⟩)
      · refine ⟨Or.inl hxA, ?_, ?_, ?_⟩
        · rintro rfl; exact zero_notMem_zmodSetA p hxA
        · rintro rfl; exact h2notA hxA
        · rintro rfl; exact four_notMem_zmodSetA p hxA
      · exact ⟨Or.inr hxB, hx0, hx2, hx4⟩
  have hdisj : Disjoint (zmodSetA p) (zmodSetB p \ {0, 2, 4}) :=
    (disjoint_zmodSetA_zmodSetB p).mono_right Finset.sdiff_subset
  have hprod := zmodSetAB_sdiff_prod_eq_two_mul_zmodSetB_sdiff hodd h2
  rw [hdecomp, Finset.prod_union hdisj] at hprod
  exact mul_right_cancel₀ zmodSetB_sdiff_zero_two_four_prod_ne_zero hprod

/-- For every odd prime `p`, the product of `zmodSetA p` in `ZMod p` equals `2`. -/
theorem zmodSetA_prod_eq_two {p : ℕ} [Fact p.Prime] (hodd : Odd p) :
    ∏ a ∈ zmodSetA p, a = 2 := by
  rcases Finset.mem_union.mp (two_mem_zmodSetA_union_zmodSetB p) with h2A | h2B
  · exact zmodSetA_prod_eq_two_of_two_mem_zmodSetA hodd h2A
  · exact zmodSetA_prod_eq_two_of_two_mem_zmodSetB hodd h2B

/-! ### Main remainder theorems -/

private theorem three_le_of_prime_of_odd {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) : 3 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hne2 : p ≠ 2 := prime_ne_two_of_odd hodd
  omega

/-- For any odd prime `p`, the remainder when the product of `nonResidueShiftedSet p` is divided by
`p` equals `2`. -/
theorem prod_nonResidueShiftedSet_mod_eq_two {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    (∏ a ∈ nonResidueShiftedSet p, a) % p = 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := three_le_of_prime_of_odd hp hodd
  have hzmod : ((∏ a ∈ nonResidueShiftedSet p, a : ℕ) : ZMod p) = ((2 : ℕ) : ZMod p) := by
    rw [prod_nonResidueShiftedSet_zmod, zmodSetA_prod_eq_two hodd]
    norm_cast
  have hval := congr_arg ZMod.val hzmod
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : 2 < p)] at hval
  exact hval

/-- For any odd prime `p`, the product of `nonResidueShiftedSetInt p` cast to `ZMod p` equals
`2`. -/
theorem prod_nonResidueShiftedSetInt_zmod_eq_two {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    ((∏ a ∈ nonResidueShiftedSetInt p, a : ℤ) : ZMod p) = 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [prod_nonResidueShiftedSetInt_zmod, zmodSetA_prod_eq_two hodd]

/-- For any odd prime `p`, the integer remainder when the product of `nonResidueShiftedSetInt p` is
divided by `p` equals `2`. -/
theorem prod_nonResidueShiftedSetInt_emod_eq_two {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    (∏ a ∈ nonResidueShiftedSetInt p, a) % (p : ℤ) = 2 := by
  rw [prod_nonResidueShiftedSetInt_eq_natCast, ← Int.natCast_emod,
    prod_nonResidueShiftedSet_mod_eq_two hp hodd]
  rfl

/-- Convenience form of `prod_nonResidueShiftedSet_mod_eq_two` assuming `p.Prime` and `p ≠ 2`. -/
theorem prod_nonResidueShiftedSet_mod_eq_two_of_ne_two {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    (∏ a ∈ nonResidueShiftedSet p, a) % p = 2 :=
  prod_nonResidueShiftedSet_mod_eq_two hp (hp.odd_of_ne_two hp2)

/-- Convenience form of `prod_nonResidueShiftedSetInt_zmod_eq_two` assuming `p.Prime` and
`p ≠ 2`. -/
theorem prod_nonResidueShiftedSetInt_zmod_eq_two_of_ne_two {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) :
    ((∏ a ∈ nonResidueShiftedSetInt p, a : ℤ) : ZMod p) = 2 :=
  prod_nonResidueShiftedSetInt_zmod_eq_two hp (hp.odd_of_ne_two hp2)

/-- Convenience form of `prod_nonResidueShiftedSetInt_emod_eq_two` assuming `p.Prime` and
`p ≠ 2`. -/
theorem prod_nonResidueShiftedSetInt_emod_eq_two_of_ne_two {p : ℕ} (hp : Nat.Prime p)
    (hp2 : p ≠ 2) :
    (∏ a ∈ nonResidueShiftedSetInt p, a) % (p : ℤ) = 2 :=
  prod_nonResidueShiftedSetInt_emod_eq_two hp (hp.odd_of_ne_two hp2)

end Papers.arxiv_2404_11639
