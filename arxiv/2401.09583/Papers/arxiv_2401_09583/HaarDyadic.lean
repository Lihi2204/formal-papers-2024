module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Unconditional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Dyadic Intervals, Haar Subspaces, and the Ordered Index Set `𝒟_ω`

This module formalizes dyadic-interval combinatorics, the finite-dimensional Haar subspaces of
`Lᵖ([0, 1])`, the ordered index set `𝒟_ω`, and Haar-diagonal operators, built on TauCeti's
unit-interval Haar basis `TauCeti.unitInterval.haarBasis`.

## Main declarations

* `Papers.arxiv_2401_09583.BRS.DyadicIdx`: index type for dyadic subintervals of `[0, 1]` with
  linear order and order-preserving breadth-first encoding `toBreadthFirst`.
* `Papers.arxiv_2401_09583.BRS.dyadicLevel`, `Papers.arxiv_2401_09583.BRS.dyadicUpTo`,
  `Papers.arxiv_2401_09583.BRS.dyadicDescendants`: finite collections `𝒟ᵏ`,
  `𝒟ₙ = ⋃_{j ≤ n} 𝒟ʲ`, and level-`k` descendants of a dyadic interval.
* `Papers.arxiv_2401_09583.BRS.lpZero`, `Papers.arxiv_2401_09583.BRS.lpFin`,
  `Papers.arxiv_2401_09583.BRS.lpFinZero`: the mean-zero subspace `L_p⁰` and the
  finite-dimensional Haar subspaces `L_pⁿ` and `L_pⁿ'⁰`, along with `extendFromFinZero`.
* `Papers.arxiv_2401_09583.BRS.DOmegaIdx`: the ordered index set
  `𝒟_ω = {(n, I) : n ≥ 1, I ∈ 𝒟_{n-1}}` and its order isomorphism `DOmegaIdx.toNatEquiv`.
* `Papers.arxiv_2401_09583.BRS.IsHaarDiagonal`, `Papers.arxiv_2401_09583.BRS.haarDiagEntry`,
  `Papers.arxiv_2401_09583.BRS.IsHaarDiagonalFin`,
  `Papers.arxiv_2401_09583.BRS.haarDiagEntryFin`: Haar-diagonal operators on `L_p⁰` and `L_pᴹ'⁰`
  and their diagonal entries.

## Source correspondence

Formalizes Section 3.1 (Notations 3.1–3.2) and the index set `𝒟_ω` with its linear order
(Notation 3.4) of arXiv:2401.09583.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset TauCeti.unitInterval
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2401_09583.BRS

/-! ### Dyadic intervals and breadth-first indexing -/

/-- Index of a dyadic subinterval `[pos / 2 ^ level, (pos + 1) / 2 ^ level)` of `[0, 1]`, with
`0 ≤ pos < 2 ^ level`. Ordered lexicographically by `(level, pos)`. -/
@[ext]
structure DyadicIdx where
  /-- The dyadic level `k ≥ 0` (interval length `2 ^ (-k)`). -/
  level : ℕ
  /-- The horizontal index `i` with `0 ≤ i < 2 ^ level`. -/
  pos : ℕ
  /-- Bound ensuring the interval lies inside `[0, 1]`. -/
  pos_lt : pos < 2 ^ level
  deriving DecidableEq

namespace DyadicIdx

/-- Breadth-first natural-number encoding `2 ^ level + pos` of a dyadic interval index. -/
def toBreadthFirst (I : DyadicIdx) : ℕ := 2 ^ I.level + I.pos

theorem toBreadthFirst_def (I : DyadicIdx) : I.toBreadthFirst = 2 ^ I.level + I.pos := rfl
theorem one_le_toBreadthFirst (I : DyadicIdx) : 1 ≤ I.toBreadthFirst := by
  have : 1 ≤ 2 ^ I.level := Nat.one_le_two_pow; rw [toBreadthFirst_def]; omega
theorem toBreadthFirst_lt_two_pow_succ (I : DyadicIdx) : I.toBreadthFirst < 2 ^ (I.level + 1) := by
  have := I.pos_lt; rw [toBreadthFirst_def, pow_succ]; omega
@[simp, grind =] theorem log_toBreadthFirst (I : DyadicIdx) :
    Nat.log 2 I.toBreadthFirst = I.level :=
  Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) I.toBreadthFirst_lt_two_pow_succ

theorem toBreadthFirst_injective : Function.Injective toBreadthFirst := fun I J h ↦ by
  have hl : I.level = J.level := by rw [← I.log_toBreadthFirst, ← J.log_toBreadthFirst, h]
  exact DyadicIdx.ext hl (by rw [toBreadthFirst_def, toBreadthFirst_def, hl] at h; omega)

/-- Linear order on `DyadicIdx` pulled back along `toBreadthFirst` (lexicographic). -/
instance : LinearOrder DyadicIdx := LinearOrder.lift' toBreadthFirst toBreadthFirst_injective

/-- Lexicographic characterization of `<` on `DyadicIdx`. -/
theorem lt_iff_lex (I J : DyadicIdx) :
    I < J ↔ I.level < J.level ∨ (I.level = J.level ∧ I.pos < J.pos) := by
  change I.toBreadthFirst < J.toBreadthFirst ↔ _; constructor
  · intro h; rcases lt_trichotomy I.level J.level with hlt | heq | hgt
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩; rw [toBreadthFirst_def, toBreadthFirst_def, heq] at h; omega
    · exfalso; have := J.toBreadthFirst_lt_two_pow_succ
      have : 2 ^ (J.level + 1) ≤ 2 ^ I.level := Nat.pow_le_pow_right two_pos hgt
      have : 2 ^ I.level ≤ I.toBreadthFirst := Nat.le_add_right _ _; omega
  · rintro (hlt | ⟨heq, hpos⟩)
    · have := I.toBreadthFirst_lt_two_pow_succ
      have : 2 ^ (I.level + 1) ≤ 2 ^ J.level := Nat.pow_le_pow_right two_pos hlt
      have : 2 ^ J.level ≤ J.toBreadthFirst := Nat.le_add_right _ _; omega
    · rw [toBreadthFirst_def, toBreadthFirst_def, heq]; omega

theorem strictMono_toBreadthFirst : StrictMono toBreadthFirst := fun _ _ h ↦ h

/-- Inverse of `toBreadthFirst` on positive natural numbers `n ≥ 1`. -/
def ofBreadthFirst (n : ℕ) (hn : 1 ≤ n) : DyadicIdx where
  level := Nat.log 2 n
  pos := n - 2 ^ Nat.log 2 n
  pos_lt := by
    have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h2 := Nat.lt_pow_succ_log_self one_lt_two n; rw [pow_succ] at h2; omega

@[simp, grind =] theorem ofBreadthFirst_level (n : ℕ) (hn : 1 ≤ n) :
    (ofBreadthFirst n hn).level = Nat.log 2 n := rfl
@[simp, grind =] theorem ofBreadthFirst_pos (n : ℕ) (hn : 1 ≤ n) :
    (ofBreadthFirst n hn).pos = n - 2 ^ Nat.log 2 n := rfl

@[simp, grind =] theorem toBreadthFirst_ofBreadthFirst (n : ℕ) (hn : 1 ≤ n) :
    (ofBreadthFirst n hn).toBreadthFirst = n := by
  have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  simp only [toBreadthFirst, ofBreadthFirst]; omega

@[simp, grind =] theorem ofBreadthFirst_toBreadthFirst (I : DyadicIdx) :
    ofBreadthFirst I.toBreadthFirst I.one_le_toBreadthFirst = I := by
  refine DyadicIdx.ext I.log_toBreadthFirst ?_
  change I.toBreadthFirst - 2 ^ Nat.log 2 I.toBreadthFirst = I.pos
  rw [I.log_toBreadthFirst, toBreadthFirst_def]; omega

/-- Order isomorphism between `DyadicIdx` and `{n : ℕ // 1 ≤ n}` given by `toBreadthFirst`. -/
def breadthFirstOrderIso : DyadicIdx ≃o {n : ℕ // 1 ≤ n} where
  toFun I := ⟨I.toBreadthFirst, I.one_le_toBreadthFirst⟩
  invFun n := ofBreadthFirst n.1 n.2
  left_inv := ofBreadthFirst_toBreadthFirst
  right_inv n := Subtype.ext (toBreadthFirst_ofBreadthFirst n.1 n.2)
  map_rel_iff' := Iff.rfl

/-- The root dyadic interval `[0, 1]`. -/
def root : DyadicIdx := ⟨0, 0, by norm_num⟩
/-- Left half `I⁺` of a dyadic interval `I`. -/
def left (I : DyadicIdx) : DyadicIdx :=
  ⟨I.level + 1, 2 * I.pos, by have := I.pos_lt; rw [pow_succ]; omega⟩
/-- Right half `I⁻` of a dyadic interval `I`. -/
def right (I : DyadicIdx) : DyadicIdx :=
  ⟨I.level + 1, 2 * I.pos + 1, by have := I.pos_lt; rw [pow_succ]; omega⟩

@[simp, grind =] theorem root_level : root.level = 0 := rfl
@[simp, grind =] theorem root_pos : root.pos = 0 := rfl
@[simp, grind =] theorem toBreadthFirst_root : root.toBreadthFirst = 1 := rfl
@[simp, grind =] theorem left_level (I : DyadicIdx) : I.left.level = I.level + 1 := rfl
@[simp, grind =] theorem left_pos (I : DyadicIdx) : I.left.pos = 2 * I.pos := rfl
@[simp, grind =] theorem right_level (I : DyadicIdx) : I.right.level = I.level + 1 := rfl
@[simp, grind =] theorem right_pos (I : DyadicIdx) : I.right.pos = 2 * I.pos + 1 := rfl
@[simp, grind =] theorem toBreadthFirst_left (I : DyadicIdx) :
    I.left.toBreadthFirst = 2 * I.toBreadthFirst := by
  simp only [toBreadthFirst, left, pow_succ]; omega
@[simp, grind =] theorem toBreadthFirst_right (I : DyadicIdx) :
    I.right.toBreadthFirst = 2 * I.toBreadthFirst + 1 := by
  simp only [toBreadthFirst, right, pow_succ]; omega

theorem left_ne_root (I : DyadicIdx) : I.left ≠ root := fun h ↦ by
  have := congrArg level h; simp at this
theorem right_ne_root (I : DyadicIdx) : I.right ≠ root := fun h ↦ by
  have := congrArg level h; simp at this

/-- Parent `π(I)` of a non-root dyadic interval `I`. -/
def parent (I : DyadicIdx) (hI : I ≠ root) : DyadicIdx where
  level := I.level - 1
  pos := I.pos / 2
  pos_lt := by
    have hpos : 0 < I.level := by
      by_contra h; push Not at h; have hl : I.level = 0 := Nat.eq_zero_of_le_zero h
      have hp : I.pos = 0 := by have := I.pos_lt; rw [hl, pow_zero] at this; omega
      exact hI (DyadicIdx.ext hl hp)
    have hlt := I.pos_lt
    have : 2 ^ I.level = 2 ^ (I.level - 1) * 2 := by
      conv_lhs => rw [show I.level = (I.level - 1) + 1 by omega, pow_succ]
    omega

@[simp, grind =] theorem parent_level (I : DyadicIdx) (hI : I ≠ root) :
    (I.parent hI).level = I.level - 1 := rfl
@[simp, grind =] theorem parent_pos (I : DyadicIdx) (hI : I ≠ root) :
    (I.parent hI).pos = I.pos / 2 := rfl

@[simp, grind =] theorem parent_left (I : DyadicIdx) : I.left.parent I.left_ne_root = I := by
  ext <;> simp [parent]
@[simp, grind =] theorem parent_right (I : DyadicIdx) : I.right.parent I.right_ne_root = I :=
  DyadicIdx.ext (by simp [parent]) (by change (2 * I.pos + 1) / 2 = I.pos; omega)

/-- Real Lebesgue length `|I| = 2 ^ (-level)` of a dyadic interval `I`. -/
def measure (I : DyadicIdx) : ℝ := (2 : ℝ) ^ (-(I.level : ℤ))
theorem measure_def (I : DyadicIdx) : I.measure = (2 : ℝ) ^ (-(I.level : ℤ)) := rfl
theorem measure_pos (I : DyadicIdx) : 0 < I.measure := by rw [measure_def]; positivity
theorem measure_eq_inv_pow (I : DyadicIdx) : I.measure = ((2 : ℝ) ^ I.level)⁻¹ := by
  rw [measure_def, zpow_neg, zpow_natCast]

/-- The subset of `unitInterval` corresponding to a dyadic interval index `I`. -/
def toSet (I : DyadicIdx) : Set unitInterval := dyadicCell I.toBreadthFirst
theorem toSet_def (I : DyadicIdx) : I.toSet = dyadicCell I.toBreadthFirst := rfl
@[measurability] theorem measurableSet_toSet (I : DyadicIdx) : MeasurableSet I.toSet :=
  measurableSet_dyadicCell I.toBreadthFirst

/-- The Haar function `h_I = χ_{I⁺} - χ_{I⁻}` associated with a dyadic interval `I`. -/
def haarFun (I : DyadicIdx) : unitInterval → ℝ := TauCeti.unitInterval.haarFun I.toBreadthFirst
theorem haarFun_def (I : DyadicIdx) :
    I.haarFun = TauCeti.unitInterval.haarFun I.toBreadthFirst := rfl
theorem haarFun_eq_indicator_sub (I : DyadicIdx) :
    I.haarFun = I.left.toSet.indicator 1 - I.right.toSet.indicator 1 := by
  have hne : I.toBreadthFirst ≠ 0 := by have := I.one_le_toBreadthFirst; omega
  rw [haarFun_def, haarFun_of_ne_zero hne, toSet_def, toSet_def,
    toBreadthFirst_left, toBreadthFirst_right]

/-- The Haar function `h_I` as an element of `Lᵖ(unitInterval)`. -/
def haarLp (p : ℝ≥0∞) (I : DyadicIdx) : Lp ℝ p (volume : Measure unitInterval) :=
  (memLp_haarFun p I.toBreadthFirst).toLp (TauCeti.unitInterval.haarFun I.toBreadthFirst)
theorem haarLp_def (p : ℝ≥0∞) (I : DyadicIdx) : I.haarLp p =
    (memLp_haarFun p I.toBreadthFirst).toLp (TauCeti.unitInterval.haarFun I.toBreadthFirst) := rfl
theorem coeFn_haarLp (p : ℝ≥0∞) (I : DyadicIdx) : ⇑(I.haarLp p) =ᵐ[volume] I.haarFun :=
  (memLp_haarFun p I.toBreadthFirst).coeFn_toLp

/-- `I.toSet` has volume `ENNReal.ofReal I.measure`. -/
theorem volume_toSet (I : DyadicIdx) : volume I.toSet = ENNReal.ofReal I.measure := by
  rw [toSet_def, volume_dyadicCell I.one_le_toBreadthFirst, log_toBreadthFirst,
    measure_eq_inv_pow, ENNReal.ofReal_inv_of_pos (by positivity)]; simp

theorem measureReal_toSet (I : DyadicIdx) : volume.real I.toSet = I.measure := by
  rw [measureReal_def, volume_toSet, ENNReal.toReal_ofReal I.measure_pos.le]

theorem toSet_eq_union (I : DyadicIdx) : I.toSet = I.left.toSet ∪ I.right.toSet := by
  rw [toSet_def, toSet_def, toSet_def, toBreadthFirst_left, toBreadthFirst_right]
  exact dyadicCell_eq_union I.one_le_toBreadthFirst

theorem disjoint_toSet_left_right (I : DyadicIdx) : Disjoint I.left.toSet I.right.toSet := by
  rw [toSet_def, toSet_def, toBreadthFirst_left, toBreadthFirst_right]
  exact disjoint_dyadicCell_two_mul

theorem toSet_left_subset (I : DyadicIdx) : I.left.toSet ⊆ I.toSet :=
  fun _ hx ↦ (toSet_eq_union I).symm ▸ Or.inl hx
theorem toSet_right_subset (I : DyadicIdx) : I.right.toSet ⊆ I.toSet :=
  fun _ hx ↦ (toSet_eq_union I).symm ▸ Or.inr hx

theorem disjoint_toSet_of_level_eq {I J : DyadicIdx} (hl : I.level = J.level) (hIJ : I ≠ J) :
    Disjoint I.toSet J.toSet :=
  disjoint_dyadicCell (by rw [log_toBreadthFirst, log_toBreadthFirst, hl])
    (fun h ↦ hIJ (toBreadthFirst_injective h))

/-- `I.toSet` is nonempty (it has strictly positive volume). -/
theorem toSet_nonempty (I : DyadicIdx) : I.toSet.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  have hvol : volume I.toSet = 0 := by rw [h, measure_empty]
  rw [volume_toSet, ENNReal.ofReal_eq_zero] at hvol; linarith [I.measure_pos]

theorem mem_toSet_iff_cellIdx {I : DyadicIdx} {x : unitInterval} :
    x ∈ I.toSet ↔ cellIdx (2 ^ I.level) x = I.pos := by
  rw [toSet_def, dyadicCell_eq_preimage_cellIdx I.one_le_toBreadthFirst, log_toBreadthFirst,
    Set.mem_preimage, Set.mem_singleton_iff, toBreadthFirst_def, Nat.add_sub_cancel_left]

/-- Ancestor-descendant relation: `I` is a descendant of `J` iff `J.level ≤ I.level` and
`I.pos / 2 ^ (I.level - J.level) = J.pos`. -/
def IsDescendantOf (I J : DyadicIdx) : Prop :=
  J.level ≤ I.level ∧ I.pos / 2 ^ (I.level - J.level) = J.pos

instance : DecidableRel IsDescendantOf := fun I J ↦
  inferInstanceAs (Decidable (J.level ≤ I.level ∧ I.pos / 2 ^ (I.level - J.level) = J.pos))

/-- A dyadic interval `I` is contained in `J` as a subset of `[0, 1]` iff `I` is a descendant of
`J`. -/
theorem toSet_subset_iff {I J : DyadicIdx} : I.toSet ⊆ J.toSet ↔ I.IsDescendantOf J := by
  constructor
  · intro hsub
    have hvol : I.measure ≤ J.measure := by
      have hv : volume I.toSet ≤ volume J.toSet := measure_mono hsub
      rwa [volume_toSet, volume_toSet, ENNReal.ofReal_le_ofReal_iff J.measure_pos.le] at hv
    have hlev : J.level ≤ I.level := by
      by_contra hlt; push Not at hlt
      rw [measure_eq_inv_pow, measure_eq_inv_pow,
        inv_le_inv₀ (by positivity) (by positivity)] at hvol
      have := pow_lt_pow_right₀ (a := (2 : ℝ)) one_lt_two hlt; linarith
    refine ⟨hlev, ?_⟩; obtain ⟨x, hx⟩ := I.toSet_nonempty
    have hdiv := cellIdx_mul_div (m := 2 ^ J.level) (n := 2 ^ (I.level - J.level))
      (Nat.two_pow_pos _) x
    rw [← pow_add, Nat.add_sub_cancel' hlev, mem_toSet_iff_cellIdx.1 hx,
      mem_toSet_iff_cellIdx.1 (hsub hx)] at hdiv; exact hdiv
  · rintro ⟨hlev, hdiv⟩ x hx; rw [mem_toSet_iff_cellIdx] at hx ⊢
    have h := cellIdx_mul_div (m := 2 ^ J.level) (n := 2 ^ (I.level - J.level))
      (Nat.two_pow_pos _) x
    rw [← pow_add, Nat.add_sub_cancel' hlev, hx] at h; exact h.symm.trans hdiv

theorem haarFun_eq_one_of_mem_left {I : DyadicIdx} {x : unitInterval} (hx : x ∈ I.left.toSet) :
    I.haarFun x = 1 :=
  TauCeti.unitInterval.haarFun_eq_one I.one_le_toBreadthFirst (by rwa [← toBreadthFirst_left])
theorem haarFun_eq_neg_one_of_mem_right {I : DyadicIdx} {x : unitInterval}
    (hx : x ∈ I.right.toSet) : I.haarFun x = -1 :=
  TauCeti.unitInterval.haarFun_eq_neg_one I.one_le_toBreadthFirst (by rwa [← toBreadthFirst_right])
theorem haarFun_eq_zero_of_notMem {I : DyadicIdx} {x : unitInterval} (hx : x ∉ I.toSet) :
    I.haarFun x = 0 := TauCeti.unitInterval.haarFun_eq_zero I.one_le_toBreadthFirst hx

theorem abs_haarFun (I : DyadicIdx) (x : unitInterval) :
    |I.haarFun x| = I.toSet.indicator (1 : unitInterval → ℝ) x := by
  by_cases hx : x ∈ I.toSet
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    rcases (toSet_eq_union I).subset hx with hl | hr
    · rw [haarFun_eq_one_of_mem_left hl, abs_one]
    · rw [haarFun_eq_neg_one_of_mem_right hr, abs_neg, abs_one]
  · rw [Set.indicator_of_notMem hx, haarFun_eq_zero_of_notMem hx, abs_zero]

theorem haarFun_sq (I : DyadicIdx) (x : unitInterval) :
    I.haarFun x ^ 2 = I.toSet.indicator (1 : unitInterval → ℝ) x := by
  rw [← sq_abs, abs_haarFun]; by_cases hx : x ∈ I.toSet <;> simp [hx]

/-- Every Haar function `h_I` has integral `0`. -/
theorem integral_haarFun_eq_zero (I : DyadicIdx) : ∫ t, I.haarFun t = 0 :=
  TauCeti.unitInterval.integral_haarFun I.one_le_toBreadthFirst

/-- For `1 ≤ p < ∞`, the `Lᵖ` norm of `h_I` is `|I| ^ (1 / p.toReal)`. -/
theorem haarLp_norm {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (I : DyadicIdx) :
    ‖I.haarLp p‖ = I.measure ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hnorm_eq : ‖I.haarLp p‖ =
      ‖indicatorConstLp p I.measurableSet_toSet (measure_ne_top volume _) (1 : ℝ)‖ := by
    rw [haarLp_def, Lp.norm_toLp, Lp.norm_def]; congr 1
    refine eLpNorm_congr_norm_ae
      (memLp_haarFun p I.toBreadthFirst).aestronglyMeasurable (Lp.aestronglyMeasurable _) ?_
    filter_upwards [indicatorConstLp_coeFn (p := p) (hs := I.measurableSet_toSet)
      (hμs := measure_ne_top volume _) (c := (1 : ℝ))] with x hx
    rw [hx, Real.norm_eq_abs, ← haarFun_def, abs_haarFun, Real.norm_eq_abs]
    by_cases hmem : x ∈ I.toSet <;> simp [hmem]
  rw [hnorm_eq, norm_indicatorConstLp hp0 hp, norm_one, one_mul, measureReal_toSet]

/-- `I.haarFun` is constant on any dyadic interval `J` with `I.level < J.level`. -/
theorem haarFun_eq_const_on_strict_level {I J : DyadicIdx} (hlt : I.level < J.level) :
    ∃ c : ℝ, ∀ t ∈ J.toSet, I.haarFun t = c := by
  by_cases hL : J.toSet ⊆ I.left.toSet
  · exact ⟨1, fun t ht ↦ haarFun_eq_one_of_mem_left (hL ht)⟩
  · by_cases hR : J.toSet ⊆ I.right.toSet
    · exact ⟨-1, fun t ht ↦ haarFun_eq_neg_one_of_mem_right (hR ht)⟩
    · refine ⟨0, fun t ht ↦ haarFun_eq_zero_of_notMem fun htI ↦ ?_⟩
      rw [toSet_eq_union] at htI
      have hdiv := cellIdx_mul_div (m := 2 ^ (I.level + 1))
        (n := 2 ^ (J.level - (I.level + 1))) (Nat.two_pow_pos _) t
      rw [← pow_add, Nat.add_sub_cancel' (Nat.succ_le_of_lt hlt),
        mem_toSet_iff_cellIdx.1 ht] at hdiv
      rcases htI with htL | htR
      · refine hL (toSet_subset_iff.2 ⟨Nat.succ_le_of_lt hlt, ?_⟩)
        rw [left_level, left_pos, hdiv]; exact mem_toSet_iff_cellIdx.1 htL
      · refine hR (toSet_subset_iff.2 ⟨Nat.succ_le_of_lt hlt, ?_⟩)
        rw [right_level, right_pos, hdiv]; exact mem_toSet_iff_cellIdx.1 htR

/-- Orthogonality of the Haar system in `L²([0, 1])`:
`∫ t, h_I(t) * h_J(t) = if I = J then |I| else 0`. -/
theorem integral_haarFun_mul_haarFun (I J : DyadicIdx) :
    ∫ t, I.haarFun t * J.haarFun t = if I = J then I.measure else 0 := by
  by_cases hIJ : I = J
  · subst hIJ; simp only [↓reduceIte, ← sq, haarFun_sq]
    rw [integral_indicator_one I.measurableSet_toSet, measureReal_toSet]
  · simp only [hIJ, ↓reduceIte]; rcases lt_trichotomy I.level J.level with hlt | heq | hgt
    · obtain ⟨c, hc⟩ := haarFun_eq_const_on_strict_level hlt
      have hfun : (fun t ↦ I.haarFun t * J.haarFun t) = fun t ↦ c * J.haarFun t := funext fun t ↦ by
        by_cases ht : t ∈ J.toSet
        · rw [hc t ht]
        · rw [haarFun_eq_zero_of_notMem ht, mul_zero, mul_zero]
      rw [hfun, integral_const_mul, integral_haarFun_eq_zero, mul_zero]
    · have hdisj := disjoint_toSet_of_level_eq heq hIJ
      have hfun : (fun t ↦ I.haarFun t * J.haarFun t) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
        by_cases ht : t ∈ I.toSet
        · simp [haarFun_eq_zero_of_notMem (Set.disjoint_left.1 hdisj ht)]
        · simp [haarFun_eq_zero_of_notMem ht]
      rw [hfun, integral_zero]
    · obtain ⟨c, hc⟩ := haarFun_eq_const_on_strict_level hgt
      have hfun : (fun t ↦ I.haarFun t * J.haarFun t) = fun t ↦ c * I.haarFun t := funext fun t ↦ by
        by_cases ht : t ∈ I.toSet
        · rw [hc t ht, mul_comm]
        · rw [haarFun_eq_zero_of_notMem ht, zero_mul, mul_zero]
      rw [hfun, integral_const_mul, integral_haarFun_eq_zero, mul_zero]

end DyadicIdx

/-! ### Finite collections `𝒟ᵏ` and `𝒟ₙ` -/

/-- The `k`-th dyadic level `𝒟ᵏ = {I ∈ 𝒟 : I.level = k}`, of cardinality `2 ^ k`. -/
def dyadicLevel (k : ℕ) : Finset DyadicIdx :=
  (Finset.range (2 ^ k)).attach.image fun i ↦ ⟨k, i.1, Finset.mem_range.1 i.2⟩

theorem mem_dyadicLevel {k : ℕ} {I : DyadicIdx} : I ∈ dyadicLevel k ↔ I.level = k := by
  simp only [dyadicLevel, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  exact ⟨fun ⟨_, _, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨I.pos, h ▸ I.pos_lt, by ext <;> simp [h]⟩⟩

@[simp, grind =] theorem card_dyadicLevel (k : ℕ) : (dyadicLevel k).card = 2 ^ k := by
  rw [dyadicLevel, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro ⟨_, _⟩ ⟨_, _⟩ h; exact Subtype.ext (congrArg DyadicIdx.pos h)

/-- The finite collection `𝒟ₙ = ⋃_{k ≤ n} 𝒟ᵏ` of dyadic intervals up to level `n`, of cardinality
`2 ^ (n + 1) - 1`. -/
def dyadicUpTo (n : ℕ) : Finset DyadicIdx := (Finset.range (n + 1)).biUnion dyadicLevel

theorem mem_dyadicUpTo {n : ℕ} {I : DyadicIdx} : I ∈ dyadicUpTo n ↔ I.level ≤ n := by
  simp only [dyadicUpTo, Finset.mem_biUnion, Finset.mem_range, mem_dyadicLevel]
  exact ⟨fun ⟨_, hk, h⟩ ↦ by omega, fun h ↦ ⟨I.level, by omega, rfl⟩⟩

theorem mem_dyadicUpTo_iff_toBreadthFirst_lt {n : ℕ} {I : DyadicIdx} :
    I ∈ dyadicUpTo n ↔ I.toBreadthFirst < 2 ^ (n + 1) := by
  rw [mem_dyadicUpTo]; constructor
  · intro h; exact lt_of_lt_of_le I.toBreadthFirst_lt_two_pow_succ
      (Nat.pow_le_pow_right two_pos (by omega))
  · intro h; by_contra hlt; push Not at hlt
    have : 2 ^ (n + 1) ≤ 2 ^ I.level := Nat.pow_le_pow_right two_pos hlt
    have : 2 ^ I.level ≤ I.toBreadthFirst := Nat.le_add_right _ _; omega

@[simp, grind =] theorem card_dyadicUpTo (n : ℕ) : (dyadicUpTo n).card = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => simp [dyadicUpTo]
  | succ n ih =>
    have hsplit : dyadicUpTo (n + 1) = dyadicUpTo n ∪ dyadicLevel (n + 1) := by
      ext I; simp only [Finset.mem_union, mem_dyadicUpTo, mem_dyadicLevel]; omega
    have hdisj : Disjoint (dyadicUpTo n) (dyadicLevel (n + 1)) := by
      rw [Finset.disjoint_left]; intro I h1 h2
      rw [mem_dyadicUpTo] at h1; rw [mem_dyadicLevel] at h2; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, card_dyadicLevel]
    have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow; rw [pow_succ]; omega

/-- Descendants of `J` at level `k` (for `J.level ≤ k`). -/
def dyadicDescendants (J : DyadicIdx) (k : ℕ) : Finset DyadicIdx :=
  (dyadicLevel k).filter fun I ↦ I.IsDescendantOf J

theorem mem_dyadicDescendants {J I : DyadicIdx} {k : ℕ} :
    I ∈ dyadicDescendants J k ↔ I.level = k ∧ I.toSet ⊆ J.toSet := by
  simp only [dyadicDescendants, Finset.mem_filter, mem_dyadicLevel, DyadicIdx.toSet_subset_iff]

/-- Cardinality of `{I ∈ 𝒟ᵏ : I ⊆ J}` equals `2 ^ (k - J.level)` whenever `J.level ≤ k`. -/
theorem card_dyadicDescendants {J : DyadicIdx} {k : ℕ} (hk : J.level ≤ k) :
    (dyadicDescendants J k).card = 2 ^ (k - J.level) := by
  let f : Fin (2 ^ (k - J.level)) → DyadicIdx := fun r ↦
    ⟨k, J.pos * 2 ^ (k - J.level) + r.1, by
      have hJ := J.pos_lt; have hr := r.2
      have hpow : 2 ^ k = 2 ^ J.level * 2 ^ (k - J.level) := by
        rw [← pow_add, Nat.add_sub_cancel' hk]
      nlinarith⟩
  have hbij : dyadicDescendants J k = Finset.univ.image f := by
    ext I; rw [Finset.mem_image, mem_dyadicDescendants]; constructor
    · rintro ⟨rfl, hsub⟩; obtain ⟨_, hdiv⟩ := DyadicIdx.toSet_subset_iff.1 hsub
      refine ⟨⟨I.pos % 2 ^ (I.level - J.level), Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
        Finset.mem_univ _, DyadicIdx.ext rfl ?_⟩
      dsimp only [f]; have hdm := Nat.div_add_mod I.pos (2 ^ (I.level - J.level))
      rw [hdiv, mul_comm] at hdm; exact hdm
    · rintro ⟨r, _, rfl⟩; refine ⟨rfl, DyadicIdx.toSet_subset_iff.2 ⟨hk, ?_⟩⟩; dsimp only [f]
      rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt r.2, add_zero]
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro r₁ r₂ h; have hp := congrArg DyadicIdx.pos h; dsimp only [f] at hp
    exact Fin.ext (by omega)

/-- For `J ∈ 𝒟ᵐ` and `m < k`, the level-`k` descendants of `J.left` and `J.right` are disjoint,
partition the level-`k` descendants of `J`, and each have cardinality `2 ^ (k - m - 1)`. -/
theorem card_descendants_at_level {m k : ℕ} {J : DyadicIdx} (hJ : J ∈ dyadicLevel m)
    (hmk : m < k) :
    (dyadicDescendants J.left k).card = 2 ^ (k - m - 1) ∧
    (dyadicDescendants J.right k).card = 2 ^ (k - m - 1) ∧
    Disjoint (dyadicDescendants J.left k) (dyadicDescendants J.right k) ∧
    dyadicDescendants J.left k ∪ dyadicDescendants J.right k = dyadicDescendants J k := by
  have hJm : J.level = m := mem_dyadicLevel.1 hJ
  have hdisj : Disjoint (dyadicDescendants J.left k) (dyadicDescendants J.right k) := by
    rw [Finset.disjoint_left]; intro I h1 h2; obtain ⟨x, hx⟩ := I.toSet_nonempty
    exact Set.disjoint_left.1 J.disjoint_toSet_left_right
      ((mem_dyadicDescendants.1 h1).2 hx) ((mem_dyadicDescendants.1 h2).2 hx)
  have hunion : dyadicDescendants J.left k ∪ dyadicDescendants J.right k =
      dyadicDescendants J k := by
    ext I; simp only [Finset.mem_union, mem_dyadicDescendants]; constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨rfl, h.trans J.toSet_left_subset⟩
      · exact ⟨rfl, h.trans J.toSet_right_subset⟩
    · rintro ⟨rfl, hsub⟩; obtain ⟨x, hx⟩ := I.toSet_nonempty
      have hxJ := hsub hx; rw [DyadicIdx.toSet_eq_union] at hxJ
      have hdiv := cellIdx_mul_div (m := 2 ^ (J.level + 1))
        (n := 2 ^ (I.level - (J.level + 1))) (Nat.two_pow_pos _) x
      rw [← pow_add, Nat.add_sub_cancel' (by omega), DyadicIdx.mem_toSet_iff_cellIdx.1 hx] at hdiv
      rcases hxJ with hxL | hxR
      · left; refine ⟨rfl, DyadicIdx.toSet_subset_iff.2 ⟨by simp; omega, ?_⟩⟩
        rw [DyadicIdx.left_level, DyadicIdx.left_pos, hdiv]
        exact DyadicIdx.mem_toSet_iff_cellIdx.1 hxL
      · right; refine ⟨rfl, DyadicIdx.toSet_subset_iff.2 ⟨by simp; omega, ?_⟩⟩
        rw [DyadicIdx.right_level, DyadicIdx.right_pos, hdiv]
        exact DyadicIdx.mem_toSet_iff_cellIdx.1 hxR
  refine ⟨?_, ?_, hdisj, hunion⟩
  · rw [card_dyadicDescendants (by simp [hJm]; omega), DyadicIdx.left_level, hJm, Nat.sub_sub]
  · rw [card_dyadicDescendants (by simp [hJm]; omega), DyadicIdx.right_level, hJm, Nat.sub_sub]

theorem disjoint_dyadicDescendants_of_level_eq {J₁ J₂ : DyadicIdx} {k : ℕ}
    (hl : J₁.level = J₂.level) (hne : J₁ ≠ J₂) :
    Disjoint (dyadicDescendants J₁ k) (dyadicDescendants J₂ k) := by
  rw [Finset.disjoint_left]; intro I h1 h2; obtain ⟨x, hx⟩ := I.toSet_nonempty
  exact Set.disjoint_left.1 (DyadicIdx.disjoint_toSet_of_level_eq hl hne)
    ((mem_dyadicDescendants.1 h1).2 hx) ((mem_dyadicDescendants.1 h2).2 hx)

/-- The union of `I.toSet` over `I ∈ B` (for `B ⊆ 𝒟ᵐ`) has real volume `B.card * 2 ^ (-m)`. -/
theorem measureReal_biUnion_toSet {m : ℕ} {B : Finset DyadicIdx} (hB : B ⊆ dyadicLevel m) :
    volume.real (⋃ J ∈ B, J.toSet) = (B.card : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
  have hmeas : volume (⋃ J ∈ B, J.toSet) = ∑ J ∈ B, volume J.toSet := by
    rw [measure_biUnion_finset]
    · intro J₁ h₁ J₂ h₂ hne; exact DyadicIdx.disjoint_toSet_of_level_eq
        ((mem_dyadicLevel.1 (hB h₁)).trans (mem_dyadicLevel.1 (hB h₂)).symm) hne
    · exact fun J _ ↦ J.measurableSet_toSet
  rw [measureReal_def, hmeas, ENNReal.toReal_sum (fun J _ ↦ measure_ne_top _ _)]
  calc ∑ J ∈ B, (volume J.toSet).toReal
      = ∑ _J ∈ B, (2 : ℝ) ^ (-(m : ℤ)) := Finset.sum_congr rfl fun J hJ ↦ by
        rw [← measureReal_def, DyadicIdx.measureReal_toSet, DyadicIdx.measure_def,
          mem_dyadicLevel.1 (hB hJ)]
    _ = (B.card : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### Mean-zero and finite-dimensional Haar subspaces `L_p⁰`, `L_pⁿ`, `L_pⁿ'⁰` -/

section HaarSpaces

variable (p : ℝ≥0∞)

/-- The constant function `1 = χ_{[0, 1]}` as an element of `Lᵖ(unitInterval)`. -/
def haarConstLp : Lp ℝ p (volume : Measure unitInterval) :=
  (memLp_haarFun p 0).toLp (TauCeti.unitInterval.haarFun 0)

private theorem haarConstLp_ne_zero : haarConstLp p ≠ 0 := by
  intro h; have h0 : (TauCeti.unitInterval.haarFun 0 : unitInterval → ℝ) =ᵐ[volume] 0 :=
    (memLp_haarFun p 0).coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 h)
  obtain ⟨x, hx⟩ := h0.exists; simp at hx

/-- Integration `f ↦ ∫ f` as a continuous linear functional on `Lᵖ([0, 1])` for `1 ≤ p`. -/
def integralLpCLM [Fact (1 ≤ p)] : Lp ℝ p (volume : Measure unitInterval) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ t, f t
      map_add' := fun f g ↦ by
        have hfg : (⇑(f + g) : unitInterval → ℝ) =ᵐ[volume] fun t ↦ f t + g t := Lp.coeFn_add f g
        rw [integral_congr_ae hfg,
          integral_add ((Lp.memLp f).integrable Fact.out) ((Lp.memLp g).integrable Fact.out)]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hcf : (⇑(c • f) : unitInterval → ℝ) =ᵐ[volume] fun t ↦ c * f t :=
          (Lp.coeFn_smul c f).trans (ae_of_all _ fun _ ↦ rfl)
        rw [integral_congr_ae hcf, integral_const_mul] }
    1
    (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have h1 : ‖∫ t, f t‖ ≤ ∫ t, ‖f t‖ := norm_integral_le_integral_norm _
      have h2 : ∫ t, ‖f t‖ = (eLpNorm f 1 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
            (Lp.aestronglyMeasurable f).norm]
        congr 1; refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
        change ENNReal.ofReal ‖f x‖ = ‖f x‖ₑ; rw [ofReal_norm]
      have h3 : eLpNorm f 1 volume ≤ eLpNorm f p volume := by
        simpa using eLpNorm_le_eLpNorm_of_exponent_le (μ := (volume : Measure unitInterval))
          (f := f) (Fact.out : 1 ≤ p)
      rw [Lp.norm_def]
      exact h1.trans (h2.le.trans (ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top h3)))

@[simp, grind =] theorem integralLpCLM_apply [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure unitInterval)) : integralLpCLM p f = ∫ t, f t := rfl

/-- The mean-zero subspace `L_p⁰ = {f ∈ Lᵖ([0, 1]) : ∫ f = 0}`. -/
def lpZero [Fact (1 ≤ p)] : Submodule ℝ (Lp ℝ p (volume : Measure unitInterval)) :=
  LinearMap.ker (integralLpCLM p).toLinearMap

theorem mem_lpZero [Fact (1 ≤ p)] {f : Lp ℝ p (volume : Measure unitInterval)} :
    f ∈ lpZero p ↔ ∫ t, f t = 0 := Iff.rfl

/-- `lpZero p` is a closed subspace of `Lᵖ([0, 1])`. -/
theorem isClosed_lpZero [Fact (1 ≤ p)] :
    IsClosed (lpZero p : Set (Lp ℝ p (volume : Measure unitInterval))) :=
  isClosed_singleton.preimage (integralLpCLM p).continuous

instance [Fact (1 ≤ p)] : CompleteSpace (lpZero p) := (isClosed_lpZero p).completeSpace_coe

/-- Every Haar function `h_I` lies in `L_p⁰`. -/
theorem haarLp_mem_lpZero [Fact (1 ≤ p)] (I : DyadicIdx) : I.haarLp p ∈ lpZero p := by
  rw [mem_lpZero, integral_congr_ae (I.coeFn_haarLp p), I.integral_haarFun_eq_zero]

/-- The Haar function `h_I` as an element of `L_p⁰`. -/
def haarLpZero [Fact (1 ≤ p)] (I : DyadicIdx) : lpZero p := ⟨I.haarLp p, haarLp_mem_lpZero p I⟩

@[simp, grind =] theorem coe_haarLpZero [Fact (1 ≤ p)] (I : DyadicIdx) :
    ((haarLpZero p I : lpZero p) : Lp ℝ p (volume : Measure unitInterval)) = I.haarLp p := rfl

/-- `dyadicProj ℝ p 1 f` is the constant function `∫ f` in `Lᵖ([0, 1])`. -/
theorem dyadicProj_one_eq_integral_smul [Fact (1 ≤ p)]
    (f : Lp ℝ p (volume : Measure unitInterval)) :
    dyadicProj ℝ p 1 f = (∫ t, f t) • haarConstLp p := by
  refine Lp.ext ?_
  have h1 : dyadicProj ℝ p 1 f =ᵐ[volume] fun x ↦ ⨍ y in dyadicCell (dyadicAtom 1 x), f y :=
    (dyadicProj_ae_eq one_ne_zero f).trans
      (condExp_dyadicFiltration_ae_eq 1 ((Lp.memLp f).integrable Fact.out))
  have hatom : ∀ x : unitInterval, dyadicAtom 1 x = 1 := fun x ↦ by
    have h := dyadicAtom_mem_Ico one_pos x; rw [Set.mem_Ico] at h; omega
  have hcell : dyadicCell 1 = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true]
    have h := mem_dyadicCell_dyadicAtom 1 x; rwa [hatom x] at h
  have h2 : (⇑((∫ t, f t) • haarConstLp p) : unitInterval → ℝ) =ᵐ[volume]
      fun _ : unitInterval ↦ ∫ t, f t := by
    have hconst : (⇑(haarConstLp p) : unitInterval → ℝ) =ᵐ[volume]
        TauCeti.unitInterval.haarFun 0 := (memLp_haarFun p 0).coeFn_toLp
    filter_upwards [Lp.coeFn_smul (∫ t, f t) (haarConstLp p), hconst] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, TauCeti.unitInterval.haarFun_zero, Pi.one_apply, smul_eq_mul,
      mul_one]
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, hatom x, hcell, Measure.restrict_univ, average_eq_integral]

theorem dyadicProj_one_eq_zero_iff [Fact (1 ≤ p)] (f : Lp ℝ p (volume : Measure unitInterval)) :
    dyadicProj ℝ p 1 f = 0 ↔ f ∈ lpZero p := by
  rw [dyadicProj_one_eq_integral_smul, smul_eq_zero, mem_lpZero]
  exact ⟨fun h ↦ h.resolve_right (haarConstLp_ne_zero p), Or.inl⟩

theorem dyadicProj_mem_lpZero [Fact (1 ≤ p)] {N : ℕ} (hN : 1 ≤ N)
    {f : Lp ℝ p (volume : Measure unitInterval)} (hf : f ∈ lpZero p) :
    dyadicProj ℝ p N f ∈ lpZero p := by
  rw [← dyadicProj_one_eq_zero_iff, dyadicProj_dyadicProj, min_eq_left hN,
    (dyadicProj_one_eq_zero_iff p f).2 hf]

private theorem haarBasis_real_apply [Fact (1 ≤ p)] (hp : p ≠ ∞) (k : ℕ) :
    haarBasis ℝ p hp k = (memLp_haarFun p k).toLp (TauCeti.unitInterval.haarFun k) := by
  refine Lp.ext ((coeFn_haarBasis (𝕜 := ℝ) (p := p) hp k).trans ?_)
  simpa using (memLp_haarFun p k).coeFn_toLp.symm

private theorem haarBasis_coord_zero_eq_zero [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : Lp ℝ p (volume : Measure unitInterval)} (hf : f ∈ lpZero p) :
    (haarBasis ℝ p hp).coord 0 f = 0 := by
  have h1 := (dyadicProj_one_eq_zero_iff p f).2 hf
  rw [← haarBasis_proj (𝕜 := ℝ) (p := p) hp, SchauderBasis.proj_apply, Finset.range_one,
    Finset.sum_singleton, haarBasis_real_apply, smul_eq_zero] at h1
  exact h1.resolve_right (haarConstLp_ne_zero p)

/-- For `1 ≤ p < ∞`, `L_p⁰` is the closed linear span of `{h_I : I ∈ 𝒟}`. -/
theorem lpZero_eq_topologicalClosure_span_haar [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    lpZero p =
      (Submodule.span ℝ (Set.range fun I : DyadicIdx ↦ I.haarLp p)).topologicalClosure := by
  apply le_antisymm
  · intro f hf
    change f ∈ closure (Submodule.span ℝ (Set.range fun I : DyadicIdx ↦ I.haarLp p) : Set _)
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_dyadicProj hp f) ε hε
    refine ⟨dyadicProj ℝ p (max N 1) f, ?_,
      by rw [dist_comm]; exact hN (max N 1) (le_max_left _ _)⟩
    rw [← haarBasis_proj (𝕜 := ℝ) (p := p) hp, SchauderBasis.proj_apply]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [haarBasis_coord_zero_eq_zero p hp hf, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨DyadicIdx.ofBreadthFirst k hkpos, ?_⟩)
      dsimp only
      rw [haarBasis_real_apply, DyadicIdx.haarLp_def, DyadicIdx.toBreadthFirst_ofBreadthFirst]
  · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_lpZero p)
    rw [Submodule.span_le]; rintro _ ⟨I, rfl⟩; exact haarLp_mem_lpZero p I

/-- The finite-dimensional Haar space `L_pⁿ` (`n = 0`: span of `χ_{[0,1]}`; `n ≥ 1`: span of
`χ_{[0,1]}` and `{h_I : I ∈ 𝒟_{n-1}}`). -/
def lpFin (n : ℕ) : Submodule ℝ (Lp ℝ p (volume : Measure unitInterval)) :=
  if n = 0 then Submodule.span ℝ {haarConstLp p}
  else Submodule.span ℝ ({haarConstLp p} ∪
    (fun I : DyadicIdx ↦ I.haarLp p) '' (dyadicUpTo (n - 1) : Set DyadicIdx))

/-- The finite-dimensional mean-zero Haar space `L_pⁿ'⁰` (`n = 0`: `⊥`; `n ≥ 1`: span of
`{h_I : I ∈ 𝒟_{n-1}}`). -/
def lpFinZero (n : ℕ) : Submodule ℝ (Lp ℝ p (volume : Measure unitInterval)) :=
  if n = 0 then ⊥
  else Submodule.span ℝ ((fun I : DyadicIdx ↦ I.haarLp p) '' (dyadicUpTo (n - 1) : Set DyadicIdx))

theorem lpFin_zero : lpFin p 0 = Submodule.span ℝ {haarConstLp p} := ite_eq_left rfl
theorem lpFin_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    lpFin p n = Submodule.span ℝ ({haarConstLp p} ∪
      (fun I : DyadicIdx ↦ I.haarLp p) '' (dyadicUpTo (n - 1) : Set DyadicIdx)) := ite_eq_right hn
theorem lpFinZero_zero : lpFinZero p 0 = ⊥ := ite_eq_left rfl
theorem lpFinZero_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    lpFinZero p n = Submodule.span ℝ
      ((fun I : DyadicIdx ↦ I.haarLp p) '' (dyadicUpTo (n - 1) : Set DyadicIdx)) := ite_eq_right hn

/-- For `1 ≤ p < ∞`, `L_pⁿ` coincides with the range of `dyadicProj ℝ p (2 ^ n)`. -/
theorem lpFin_eq_range_dyadicProj [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    lpFin p n = (dyadicProj ℝ p (2 ^ n)).toLinearMap.range := by
  rw [← haarBasis_proj (𝕜 := ℝ) (p := p) hp, SchauderBasis.range_proj_eq_span]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [lpFin_zero, pow_zero, Finset.range_one, Finset.coe_singleton, Set.image_singleton,
      haarBasis_real_apply]; rfl
  · rw [lpFin_of_ne_zero p hn.ne']; congr 1; ext f
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Finset.mem_coe,
      Finset.mem_range]; constructor
    · rintro (rfl | ⟨I, hI, rfl⟩)
      · exact ⟨0, Nat.two_pow_pos n, by rw [haarBasis_real_apply]; rfl⟩
      · refine ⟨I.toBreadthFirst, ?_, by rw [haarBasis_real_apply, DyadicIdx.haarLp_def]⟩
        rwa [mem_dyadicUpTo_iff_toBreadthFirst_lt, Nat.sub_add_cancel hn] at hI
    · rintro ⟨k, hk, rfl⟩; rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · left; rw [haarBasis_real_apply]; rfl
      · right; refine ⟨DyadicIdx.ofBreadthFirst k hkpos, ?_, ?_⟩
        · rwa [mem_dyadicUpTo_iff_toBreadthFirst_lt, DyadicIdx.toBreadthFirst_ofBreadthFirst,
            Nat.sub_add_cancel hn]
        · rw [haarBasis_real_apply, DyadicIdx.haarLp_def, DyadicIdx.toBreadthFirst_ofBreadthFirst]

/-- For `1 ≤ p < ∞`, `dim L_pⁿ = 2 ^ n`. -/
theorem finrank_lpFin [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    Module.finrank ℝ (lpFin p n) = 2 ^ n := by
  rw [lpFin_eq_range_dyadicProj p hp n, finrank_range_dyadicProj]

/-- For `1 ≤ p < ∞`, `L_pⁿ'⁰ = L_pⁿ ∩ L_p⁰`. -/
theorem lpFinZero_eq_lpFin_inf_lpZero [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    lpFinZero p n = lpFin p n ⊓ lpZero p := by
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [lpFinZero_zero]; exact bot_le
    · rw [lpFinZero_of_ne_zero p hn.ne', le_inf_iff]; refine ⟨?_, ?_⟩
      · rw [lpFin_of_ne_zero p hn.ne']; exact Submodule.span_mono Set.subset_union_right
      · rw [Submodule.span_le]; rintro _ ⟨I, _, rfl⟩; exact haarLp_mem_lpZero p I
  · intro f ⟨hfFin, hfZero⟩
    rw [lpFin_eq_range_dyadicProj p hp n] at hfFin; obtain ⟨g, rfl⟩ := hfFin
    set y := dyadicProj ℝ p (2 ^ n) g; have hy0 : y ∈ lpZero p := hfZero
    have hfix : dyadicProj ℝ p (2 ^ n) y = y := by rw [dyadicProj_dyadicProj, min_self]
    have hcoord0 : (haarBasis ℝ p hp).coord 0 y = 0 := haarBasis_coord_zero_eq_zero p hp hy0
    have hexp : y =
        ∑ k ∈ Finset.range (2 ^ n), ((haarBasis ℝ p hp).coord k y) • (haarBasis ℝ p hp) k := by
      conv_lhs => rw [← hfix, ← haarBasis_proj (𝕜 := ℝ) (p := p) hp, SchauderBasis.proj_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [lpFinZero_zero, Submodule.mem_bot]; change y = 0
      rw [hexp, pow_zero, Finset.range_one, Finset.sum_singleton, hcoord0, zero_smul]
    · rw [lpFinZero_of_ne_zero p hn.ne']; change y ∈ _; rw [hexp]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hcoord0, zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨DyadicIdx.ofBreadthFirst k hkpos, ?_,
          ?_⟩)
        · rw [Finset.mem_coe, mem_dyadicUpTo_iff_toBreadthFirst_lt,
            DyadicIdx.toBreadthFirst_ofBreadthFirst, Nat.sub_add_cancel hn]
          exact Finset.mem_range.1 hk
        · dsimp only
          rw [haarBasis_real_apply, DyadicIdx.haarLp_def, DyadicIdx.toBreadthFirst_ofBreadthFirst]

/-- For `1 ≤ p < ∞`, the Haar functions `{h_I : I ∈ 𝒟}` are linearly independent in `Lᵖ([0, 1])`. -/
theorem linearIndependent_haarLp [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    LinearIndependent ℝ (fun I : DyadicIdx ↦ I.haarLp p) := by
  have hcomp := (haarBasis ℝ p hp).linearIndependent.comp
    DyadicIdx.toBreadthFirst DyadicIdx.toBreadthFirst_injective
  convert hcomp using 1
  funext I
  rw [Function.comp_apply, haarBasis_real_apply, DyadicIdx.haarLp_def]

/-- For `1 ≤ p < ∞`, `dim L_pⁿ'⁰ = 2 ^ n - 1`. -/
theorem finrank_lpFinZero [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    Module.finrank ℝ (lpFinZero p n) = 2 ^ n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [lpFinZero_zero, finrank_bot]; norm_num
  · rw [lpFinZero_of_ne_zero p hn.ne']
    have himg : (fun I : DyadicIdx ↦ I.haarLp p) '' (dyadicUpTo (n - 1) : Set DyadicIdx) =
        Set.range (fun I : dyadicUpTo (n - 1) ↦ I.1.haarLp p) := by ext x; simp
    rw [himg, finrank_span_eq_card]
    · rw [Fintype.card_coe, card_dyadicUpTo, Nat.sub_add_cancel hn]
    · exact (linearIndependent_haarLp p hp).comp (fun I : dyadicUpTo (n - 1) ↦ I.1)
        Subtype.val_injective

theorem haarLp_mem_lpFinZero {n : ℕ} (hn : 1 ≤ n) {I : DyadicIdx} (hI : I ∈ dyadicUpTo (n - 1)) :
    I.haarLp p ∈ lpFinZero p n := by
  rw [lpFinZero_of_ne_zero p (by omega)]; exact Submodule.subset_span ⟨I, Finset.mem_coe.2 hI, rfl⟩

/-- The Haar function `h_I` (`I ∈ 𝒟_{n-1}`) as an element of `L_pⁿ'⁰`. -/
def haarLpFinZero {n : ℕ} (hn : 1 ≤ n) (I : DyadicIdx) (hI : I ∈ dyadicUpTo (n - 1)) :
    lpFinZero p n := ⟨I.haarLp p, haarLp_mem_lpFinZero p hn hI⟩

@[simp, grind =] theorem coe_haarLpFinZero {n : ℕ} (hn : 1 ≤ n) (I : DyadicIdx)
    (hI : I ∈ dyadicUpTo (n - 1)) :
    ((haarLpFinZero p hn I hI : lpFinZero p n) : Lp ℝ p (volume : Measure unitInterval)) =
      I.haarLp p := rfl

/-- The projection `dyadicProj ℝ p (2 ^ n) - dyadicProj ℝ p 1` onto `L_pⁿ'⁰` on `Lᵖ([0, 1])`. -/
def dyadicProjZero [Fact (1 ≤ p)] (n : ℕ) :
    Lp ℝ p (volume : Measure unitInterval) →L[ℝ] Lp ℝ p (volume : Measure unitInterval) :=
  dyadicProj ℝ p (2 ^ n) - dyadicProj ℝ p 1

theorem dyadicProjZero_def [Fact (1 ≤ p)] (n : ℕ) :
    dyadicProjZero p n = dyadicProj ℝ p (2 ^ n) - dyadicProj ℝ p 1 := rfl

theorem norm_dyadicProjZero_le [Fact (1 ≤ p)] (n : ℕ) : ‖dyadicProjZero p n‖ ≤ 2 := by
  rw [dyadicProjZero_def]
  exact (norm_sub_le _ _).trans (by
    linarith [norm_dyadicProj_le ℝ p (2 ^ n), norm_dyadicProj_le ℝ p 1])

/-- For `1 ≤ p < ∞`, the range of `dyadicProjZero p n` is `L_pⁿ'⁰`. -/
theorem range_dyadicProjZero [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    (dyadicProjZero p n).toLinearMap.range = lpFinZero p n := by
  rw [lpFinZero_eq_lpFin_inf_lpZero p hp n, lpFin_eq_range_dyadicProj p hp n]; apply le_antisymm
  · rintro _ ⟨f, rfl⟩; refine ⟨⟨dyadicProjZero p n f, ?_⟩, ?_⟩
    · simp only [ContinuousLinearMap.coe_coe, dyadicProjZero_def, sub_apply, map_sub,
        dyadicProj_dyadicProj, min_self, min_eq_right (Nat.one_le_two_pow)]
    · change dyadicProjZero p n f ∈ lpZero p; rw [← dyadicProj_one_eq_zero_iff]
      simp only [dyadicProjZero_def, sub_apply, map_sub, dyadicProj_dyadicProj,
        min_eq_left (Nat.one_le_two_pow), min_self, sub_self]
  · rintro f ⟨⟨g, rfl⟩, hf0⟩; have hf0' : dyadicProj ℝ p (2 ^ n) g ∈ lpZero p := hf0
    refine ⟨dyadicProj ℝ p (2 ^ n) g, ?_⟩
    change dyadicProjZero p n (dyadicProj ℝ p (2 ^ n) g) = dyadicProj ℝ p (2 ^ n) g
    rw [dyadicProjZero_def, sub_apply, (dyadicProj_one_eq_zero_iff p _).2 hf0', sub_zero,
      dyadicProj_dyadicProj, min_self]

/-- The norm-1 conditional-expectation projection from `L_p⁰` onto `L_pⁿ'⁰`. -/
def lpZeroToFinProj [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) : lpZero p →L[ℝ] lpFinZero p n :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨dyadicProj ℝ p (2 ^ n) f.1, by
        rw [lpFinZero_eq_lpFin_inf_lpZero p hp n, lpFin_eq_range_dyadicProj p hp n]
        exact ⟨⟨f.1, rfl⟩, dyadicProj_mem_lpZero p Nat.one_le_two_pow f.2⟩⟩
      map_add' := fun f g ↦ Subtype.ext (map_add _ f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext (map_smul _ c f.1) }
    1
    (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      change ‖dyadicProj ℝ p (2 ^ n) f.1‖ ≤ ‖f.1‖
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_dyadicProj_le ℝ p (2 ^ n))))

theorem norm_lpZeroToFinProj_le [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    ‖lpZeroToFinProj p hp n‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Inclusion of `L_pⁿ'⁰` into `L_p⁰` as a linear isometry. -/
def lpFinZeroIncl [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) : lpFinZero p n →L[ℝ] lpZero p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f.1, by
        have hf : f.1 ∈ (lpFin p n ⊓ lpZero p : Submodule ℝ _) := by
          rw [← lpFinZero_eq_lpFin_inf_lpZero p hp n]; exact f.2
        exact hf.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun _ ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]; exact le_rfl)

theorem lpZeroToFinProj_comp_incl [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) (f : lpFinZero p n) :
    lpZeroToFinProj p hp n (lpFinZeroIncl p hp n f) = f := by
  ext1
  have hf : f.1 ∈ (lpFin p n ⊓ lpZero p : Submodule ℝ _) := by
    rw [← lpFinZero_eq_lpFin_inf_lpZero p hp n]; exact f.2
  obtain ⟨g, hg⟩ := (lpFin_eq_range_dyadicProj p hp n) ▸ hf.1
  change dyadicProj ℝ p (2 ^ n) f.1 = f.1
  rw [← hg, ContinuousLinearMap.coe_coe, dyadicProj_dyadicProj, min_self]

/-- Extending an operator `T : L_pᴹ'⁰ →L[ℝ] L_pᴹ'⁰` to `L_p⁰ →L[ℝ] L_p⁰` via `lpZeroToFinProj`
preserves operator norm. -/
def extendFromFinZero [Fact (1 ≤ p)] (hp : p ≠ ∞) {M : ℕ}
    (T : lpFinZero p M →L[ℝ] lpFinZero p M) : lpZero p →L[ℝ] lpZero p :=
  (lpFinZeroIncl p hp M).comp (T.comp (lpZeroToFinProj p hp M))

theorem norm_extendFromFinZero_eq [Fact (1 ≤ p)] (hp : p ≠ ∞) {M : ℕ}
    (T : lpFinZero p M →L[ℝ] lpFinZero p M) : ‖extendFromFinZero p hp T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · rw [extendFromFinZero]
    calc ‖(lpFinZeroIncl p hp M).comp (T.comp (lpZeroToFinProj p hp M))‖
        ≤ ‖lpFinZeroIncl p hp M‖ * (‖T‖ * ‖lpZeroToFinProj p hp M‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖T‖ * 1) := by
          gcongr
          · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
          · exact norm_lpZeroToFinProj_le p hp M
      _ = ‖T‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
    have h1 : ‖T f‖ = ‖extendFromFinZero p hp T (lpFinZeroIncl p hp M f)‖ := by
      simp only [extendFromFinZero, ContinuousLinearMap.comp_apply, lpZeroToFinProj_comp_incl]; rfl
    rw [h1]; exact ContinuousLinearMap.le_opNorm _ _

end HaarSpaces

/-! ### The ordered index set `𝒟_ω` -/

/-- Element `(level, interval)` of the index set `𝒟_ω = {(n, I) : n ≥ 1, I ∈ 𝒟_{n-1}}` used to
enumerate the basis of `R_ω^{p,0}`. -/
@[ext]
structure DOmegaIdx where
  /-- The block level `n ≥ 1`. -/
  level : ℕ
  /-- Positivity proof `1 ≤ level`. -/
  level_pos : 1 ≤ level
  /-- The dyadic interval `I ∈ 𝒟_{level - 1}`. -/
  interval : DyadicIdx
  /-- Membership `I ∈ 𝒟_{level - 1}`. -/
  interval_mem : interval ∈ dyadicUpTo (level - 1)
  deriving DecidableEq

namespace DOmegaIdx

/-- Cumulative block offset `∑_{j=1}^{m-1} (2 ^ j - 1) = 2 ^ m - m - 1` for `m ≥ 1`. -/
def blockOffset (m : ℕ) : ℕ := 2 ^ m - m - 1

theorem blockOffset_succ {m : ℕ} (hm : 1 ≤ m) :
    blockOffset (m + 1) = blockOffset m + (2 ^ m - 1) := by
  have h1 : m + 1 ≤ 2 ^ m := by
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have := ih hk; rw [pow_succ]; omega
  simp only [blockOffset, pow_succ]; omega

theorem blockOffset_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : blockOffset m ≤ blockOffset n := by
  induction h with | refl => exact le_rfl | @step k hmk ih =>
    rw [blockOffset_succ (le_trans hm hmk)]; omega

/-- Explicit natural-number encoding `toNat (m, I) = blockOffset m + (I.toBreadthFirst - 1)`. -/
def toNat (x : DOmegaIdx) : ℕ := blockOffset x.level + (x.interval.toBreadthFirst - 1)
theorem toNat_def (x : DOmegaIdx) :
    x.toNat = blockOffset x.level + (x.interval.toBreadthFirst - 1) := rfl

theorem toNat_lt_blockOffset_succ (x : DOmegaIdx) : x.toNat < blockOffset (x.level + 1) := by
  have hmem := mem_dyadicUpTo_iff_toBreadthFirst_lt.1 x.interval_mem
  rw [Nat.sub_add_cancel x.level_pos] at hmem; have := x.interval.one_le_toBreadthFirst
  rw [toNat_def, blockOffset_succ x.level_pos]; omega

theorem toNat_injective : Function.Injective toNat := fun x y h ↦ by
  have hl : x.level = y.level := by
    rcases lt_trichotomy x.level y.level with hlt | heq | hgt
    · have := x.toNat_lt_blockOffset_succ
      have := blockOffset_mono (by omega : 1 ≤ x.level + 1) hlt
      have : blockOffset y.level ≤ y.toNat := Nat.le_add_right _ _; omega
    · exact heq
    · have := y.toNat_lt_blockOffset_succ
      have := blockOffset_mono (by omega : 1 ≤ y.level + 1) hgt
      have : blockOffset x.level ≤ x.toNat := Nat.le_add_right _ _; omega
  have hi : x.interval = y.interval := by
    apply DyadicIdx.toBreadthFirst_injective
    have := x.interval.one_le_toBreadthFirst; have := y.interval.one_le_toBreadthFirst
    rw [toNat_def, toNat_def, hl] at h; omega
  exact DOmegaIdx.ext hl hi

/-- Linear order on `𝒟_ω` pulled back along `toNat` (lexicographic in `(level, interval)`). -/
instance : LinearOrder DOmegaIdx := LinearOrder.lift' toNat toNat_injective

theorem lt_iff_lex (x y : DOmegaIdx) :
    x < y ↔ x.level < y.level ∨ (x.level = y.level ∧ x.interval < y.interval) := by
  change x.toNat < y.toNat ↔ _; constructor
  · intro h; rcases lt_trichotomy x.level y.level with hlt | heq | hgt
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩; change x.interval.toBreadthFirst < y.interval.toBreadthFirst
      have := x.interval.one_le_toBreadthFirst; have := y.interval.one_le_toBreadthFirst
      rw [toNat_def, toNat_def, heq] at h; omega
    · exfalso; have := y.toNat_lt_blockOffset_succ
      have := blockOffset_mono (by omega : 1 ≤ y.level + 1) hgt
      have : blockOffset x.level ≤ x.toNat := Nat.le_add_right _ _; omega
  · rintro (hlt | ⟨heq, hi⟩)
    · have := x.toNat_lt_blockOffset_succ
      have := blockOffset_mono (by omega : 1 ≤ x.level + 1) hlt
      have : blockOffset y.level ≤ y.toNat := Nat.le_add_right _ _; omega
    · have hbf := DyadicIdx.strictMono_toBreadthFirst hi
      have := x.interval.one_le_toBreadthFirst; have := y.interval.one_le_toBreadthFirst
      rw [toNat_def, toNat_def, heq]; omega

theorem strictMono_toNat : StrictMono toNat := fun _ _ h ↦ h

/-- `DOmegaIdx.toNat` is surjective onto `ℕ`. -/
theorem surjective_toNat : Function.Surjective toNat := by
  intro k; let P : ℕ → Prop := fun m ↦ 1 ≤ m ∧ k < blockOffset (m + 1)
  have hP : ∃ m, P m := by
    refine ⟨k + 2, by omega, ?_⟩
    have hpow : 2 * k + 4 < 2 ^ (k + 3) := by
      clear * -; induction k with | zero => norm_num | succ n ih => rw [pow_succ]; omega
    change k < 2 ^ (k + 3) - (k + 3) - 1; omega
  let m := Nat.find hP; have hm : P m := Nat.find_spec hP
  have hlow : blockOffset m ≤ k := by
    rcases eq_or_lt_of_le hm.1 with h1 | hgt
    · rw [← h1]; simp [blockOffset]
    · have hnot : ¬ P (m - 1) := Nat.find_min hP (by omega)
      simp only [P, not_and, not_lt] at hnot
      have hres := hnot (by omega); rwa [Nat.sub_add_cancel hm.1] at hres
  set bf := (k - blockOffset m) + 1; have hbf1 : 1 ≤ bf := by omega
  have hbf_lt : bf < 2 ^ m := by have hlt := hm.2; rw [blockOffset_succ hm.1] at hlt; omega
  let I := DyadicIdx.ofBreadthFirst bf hbf1
  have hImem : I ∈ dyadicUpTo (m - 1) := by
    rwa [mem_dyadicUpTo_iff_toBreadthFirst_lt, DyadicIdx.toBreadthFirst_ofBreadthFirst,
      Nat.sub_add_cancel hm.1]
  refine ⟨⟨m, hm.1, I, hImem⟩, ?_⟩
  simp only [toNat, I, DyadicIdx.toBreadthFirst_ofBreadthFirst, bf]; omega

/-- Order isomorphism `DOmegaIdx ≃o ℕ` realizing the linear order on `𝒟_ω`. -/
def toNatEquiv : DOmegaIdx ≃o ℕ := strictMono_toNat.orderIsoOfSurjective toNat surjective_toNat
@[simp, grind =] theorem toNatEquiv_apply (x : DOmegaIdx) : toNatEquiv x = x.toNat := rfl

/-- The finite set of strict predecessors `{x : DOmegaIdx | x < y}` of `y ∈ 𝒟_ω`. -/
def predecessors (y : DOmegaIdx) : Finset DOmegaIdx := (Finset.range y.toNat).image toNatEquiv.symm

theorem mem_predecessors {x y : DOmegaIdx} : x ∈ predecessors y ↔ x < y := by
  simp only [predecessors, Finset.mem_image, Finset.mem_range]; constructor
  · rintro ⟨k, hk, rfl⟩; rw [← toNatEquiv.lt_iff_lt, toNatEquiv.apply_symm_apply]; exact hk
  · intro hxy; exact ⟨x.toNat, strictMono_toNat hxy, toNatEquiv.symm_apply_apply x⟩

@[simp, grind =] theorem card_predecessors (y : DOmegaIdx) : (predecessors y).card = y.toNat := by
  rw [predecessors, Finset.card_image_of_injective _ toNatEquiv.symm.injective, Finset.card_range]

/-- Explicit upper bound `#{x < y} ≤ 2 ^ (y.level + 1)` on predecessors of `y ∈ 𝒟_ω`. -/
theorem card_predecessors_le (y : DOmegaIdx) : (predecessors y).card ≤ 2 ^ (y.level + 1) := by
  rw [card_predecessors]; have h := y.toNat_lt_blockOffset_succ; simp only [blockOffset] at h; omega

end DOmegaIdx

/-! ### Haar-diagonal operators -/

section HaarDiagonal

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- A bounded linear operator `T : L_p⁰ → L_p⁰` is Haar-diagonal if every Haar function `h_I` is
an eigenvector of `T`. -/
def IsHaarDiagonal (T : lpZero p →L[ℝ] lpZero p) : Prop :=
  ∀ I : DyadicIdx, ∃ d : ℝ, T (haarLpZero p I) = d • haarLpZero p I

/-- The `I`-th Haar diagonal entry `|I|⁻¹ ∫ h_I · T(h_I)` of an operator `T : L_p⁰ → L_p⁰`. -/
def haarDiagEntry (T : lpZero p →L[ℝ] lpZero p) (I : DyadicIdx) : ℝ :=
  I.measure⁻¹ * ∫ t, I.haarFun t *
    ((T (haarLpZero p I) : lpZero p) : Lp ℝ p (volume : Measure unitInterval)) t

theorem haarDiagEntry_def (T : lpZero p →L[ℝ] lpZero p) (I : DyadicIdx) :
    haarDiagEntry p T I = I.measure⁻¹ * ∫ t, I.haarFun t *
      ((T (haarLpZero p I) : lpZero p) : Lp ℝ p (volume : Measure unitInterval)) t := rfl

omit [Fact (1 ≤ p)] in
private theorem haarDiag_recover (I : DyadicIdx) (d : ℝ) :
    I.measure⁻¹ * ∫ t, I.haarFun t *
      ((d • I.haarLp p : Lp ℝ p (volume : Measure unitInterval)) t) = d := by
  have hae : (fun t ↦ I.haarFun t *
      ((d • I.haarLp p : Lp ℝ p (volume : Measure unitInterval)) t)) =ᵐ[volume]
      fun t ↦ d * (I.haarFun t * I.haarFun t) := by
    filter_upwards [Lp.coeFn_smul d (I.haarLp p), I.coeFn_haarLp p] with t ht1 ht2
    rw [ht1, Pi.smul_apply, smul_eq_mul, ht2]; ring
  rw [integral_congr_ae hae, integral_const_mul, DyadicIdx.integral_haarFun_mul_haarFun,
    ite_eq_left rfl, mul_left_comm, inv_mul_cancel₀ I.measure_pos.ne', mul_one]

/-- For a Haar-diagonal operator `T`, `T (h_I) = haarDiagEntry p T I • h_I`. -/
theorem IsHaarDiagonal.apply_haarLpZero {T : lpZero p →L[ℝ] lpZero p}
    (hT : IsHaarDiagonal p T) (I : DyadicIdx) :
    T (haarLpZero p I) = haarDiagEntry p T I • haarLpZero p I := by
  obtain ⟨d, hd⟩ := hT I
  have hd_eq : haarDiagEntry p T I = d := by
    rw [haarDiagEntry_def, hd]; exact haarDiag_recover p I d
  rwa [hd_eq]

/-- Every diagonal entry of a Haar-diagonal operator `T : L_p⁰ → L_p⁰` (`1 ≤ p < ∞`) satisfies
`|d_I| ≤ ‖T‖`. -/
theorem abs_haarDiagEntry_le_opNorm {T : lpZero p →L[ℝ] lpZero p}
    (hT : IsHaarDiagonal p T) (hp : p ≠ ∞) (I : DyadicIdx) : |haarDiagEntry p T I| ≤ ‖T‖ := by
  have hpos : 0 < ‖haarLpZero p I‖ := by
    change 0 < ‖I.haarLp p‖; rw [DyadicIdx.haarLp_norm Fact.out hp I]
    exact Real.rpow_pos_of_pos I.measure_pos _
  refine le_of_mul_le_mul_right ?_ hpos
  calc |haarDiagEntry p T I| * ‖haarLpZero p I‖
      = ‖haarDiagEntry p T I • haarLpZero p I‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖T (haarLpZero p I)‖ := by rw [← hT.apply_haarLpZero p I]
    _ ≤ ‖T‖ * ‖haarLpZero p I‖ := ContinuousLinearMap.le_opNorm T _

/-- Finite-dimensional Haar-diagonal operator `T : L_pᴹ'⁰ → L_pᴹ'⁰` (`M ≥ 1`). -/
def IsHaarDiagonalFin {M : ℕ} (hM : 1 ≤ M) (T : lpFinZero p M →L[ℝ] lpFinZero p M) : Prop :=
  ∀ (I : DyadicIdx) (hI : I ∈ dyadicUpTo (M - 1)),
    ∃ d : ℝ, T (haarLpFinZero p hM I hI) = d • haarLpFinZero p hM I hI

/-- The `I`-th diagonal entry of an operator `T : L_pᴹ'⁰ → L_pᴹ'⁰` (`I ∈ 𝒟_{M-1}`). -/
def haarDiagEntryFin {M : ℕ} (hM : 1 ≤ M) (T : lpFinZero p M →L[ℝ] lpFinZero p M)
    (I : DyadicIdx) (hI : I ∈ dyadicUpTo (M - 1)) : ℝ :=
  I.measure⁻¹ * ∫ t, I.haarFun t *
    ((T (haarLpFinZero p hM I hI) : lpFinZero p M) : Lp ℝ p (volume : Measure unitInterval)) t

theorem IsHaarDiagonalFin.apply_haarLpFinZero {M : ℕ} (hM : 1 ≤ M)
    {T : lpFinZero p M →L[ℝ] lpFinZero p M} (hT : IsHaarDiagonalFin p hM T)
    (I : DyadicIdx) (hI : I ∈ dyadicUpTo (M - 1)) :
    T (haarLpFinZero p hM I hI) = haarDiagEntryFin p hM T I hI • haarLpFinZero p hM I hI := by
  obtain ⟨d, hd⟩ := hT I hI
  have hd_eq : haarDiagEntryFin p hM T I hI = d := by
    rw [haarDiagEntryFin, hd]; exact haarDiag_recover p I d
  rwa [hd_eq]

/-- Every diagonal entry of a Haar-diagonal operator `T : L_pᴹ'⁰ → L_pᴹ'⁰` (`1 ≤ p < ∞`) satisfies
`|d_I| ≤ ‖T‖`. -/
theorem abs_haarDiagEntryFin_le_opNorm {M : ℕ} (hM : 1 ≤ M)
    {T : lpFinZero p M →L[ℝ] lpFinZero p M} (hT : IsHaarDiagonalFin p hM T) (hp : p ≠ ∞)
    (I : DyadicIdx) (hI : I ∈ dyadicUpTo (M - 1)) : |haarDiagEntryFin p hM T I hI| ≤ ‖T‖ := by
  have hpos : 0 < ‖haarLpFinZero p hM I hI‖ := by
    change 0 < ‖I.haarLp p‖; rw [DyadicIdx.haarLp_norm Fact.out hp I]
    exact Real.rpow_pos_of_pos I.measure_pos _
  refine le_of_mul_le_mul_right ?_ hpos
  calc |haarDiagEntryFin p hM T I hI| * ‖haarLpFinZero p hM I hI‖
      = ‖haarDiagEntryFin p hM T I hI • haarLpFinZero p hM I hI‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ = ‖T (haarLpFinZero p hM I hI)‖ := by rw [← hT.apply_haarLpFinZero p hM I hI]
    _ ≤ ‖T‖ * ‖haarLpFinZero p hM I hI‖ := ContinuousLinearMap.le_opNorm T _

/-- Extending a Haar-diagonal operator `T` from `L_pᴹ'⁰` to `L_p⁰` via `extendFromFinZero` yields a
Haar-diagonal operator on `L_p⁰` with identical entries on `𝒟_{M-1}` and zero outside. -/
theorem isHaarDiagonal_extendFromFinZero {M : ℕ} (hM : 1 ≤ M) (hp : p ≠ ∞)
    {T : lpFinZero p M →L[ℝ] lpFinZero p M} (hT : IsHaarDiagonalFin p hM T) :
    IsHaarDiagonal p (extendFromFinZero p hp T) := by
  intro I; by_cases hI : I ∈ dyadicUpTo (M - 1)
  · refine ⟨haarDiagEntryFin p hM T I hI, ?_⟩
    have hincl : haarLpZero p I = lpFinZeroIncl p hp M (haarLpFinZero p hM I hI) := rfl
    rw [hincl, extendFromFinZero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      lpZeroToFinProj_comp_incl, hT.apply_haarLpFinZero p hM I hI, map_smul]
  · refine ⟨0, ?_⟩
    rw [zero_smul, extendFromFinZero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    have hproj : lpZeroToFinProj p hp M (haarLpZero p I) = 0 := by
      ext1; change dyadicProj ℝ p (2 ^ M) (I.haarLp p) = 0
      have hge : 2 ^ M ≤ I.toBreadthFirst := by
        by_contra hlt; push Not at hlt
        exact hI (by rwa [mem_dyadicUpTo_iff_toBreadthFirst_lt, Nat.sub_add_cancel hM])
      have hb : I.haarLp p = haarBasis ℝ p hp I.toBreadthFirst := by
        rw [haarBasis_real_apply, DyadicIdx.haarLp_def]
      rw [hb, ← haarBasis_proj (𝕜 := ℝ) (p := p) hp, SchauderBasis.proj_apply_basis_mem,
        ite_eq_right (not_lt.2 hge)]
    rw [hproj, map_zero, map_zero]

end HaarDiagonal

end Papers.arxiv_2401_09583.BRS
