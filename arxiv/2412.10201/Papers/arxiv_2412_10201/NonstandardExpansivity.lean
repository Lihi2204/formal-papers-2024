module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, Luis Ferrari, and Jorge
   Groisman, "Nonstandard analysis of asymptotic points of expansive systems", arXiv:2412.10201,
   https://arxiv.org/abs/2412.10201. Dedicated to the public domain (2024) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10201.AsymptoticNSA
public import Papers.arxiv_2412_10201.IETSubshift
public import Mathlib.Data.List.TFAE

import Papers.arxiv_2412_10201.IETNoAsymptotic
import Papers.arxiv_2412_10201.IETCounterexample
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.TFAE

/-!
# Nonstandard Expansivity and Characterization via Doubly Asymptotic Points

This module formalizes nonstandard expansivity from Section 1 and Section 4 of Alfonso Artigue,
Luis Ferrari, and Jorge Groisman, *Nonstandard analysis of asymptotic points of expansive systems*
(`arXiv:2412.10201v1`, CC0 1.0), together with its characterization in terms of infinite separation
sets and the absence of doubly asymptotic points:

1. **Nonstandard expansivity definitions and core API**:
   `IsNonstandardExpansiveWith` and `IsNonstandardExpansive`, definitional unfoldings and
   `@[simp, grind =]` characterizations, inversion symmetry under `f.symm`, upgrade to two-sided
   expansivity (`IsTwoSidedExpansiveWith` / `IsTwoSidedExpansive`), and exclusion of doubly
   asymptotic points (`HasDoublyAsymptoticPts`).
2. **Characterization theorem (Theorem 4.1)**:
   - `(1 → 2)`: `IsNonstandardExpansiveWith.infinite_setOf_lt_dist` (preserving the exact constant
     `c` on arbitrary pseudometric spaces).
   - `(2 → 3)`: `isTwoSidedExpansive_and_not_hasDoublyAsymptoticPts_of_infinite_setOf_lt_dist`.
   - `(3 → 1)`: `isNonstandardExpansiveWith_half` (obtaining nonstandard expansivity constant
     `c / 2` on compact metric spaces) and
     `isNonstandardExpansive_of_isTwoSidedExpansive_of_not_hasDoublyAsymptoticPts`.
   - Combined `List.TFAE` theorem `nonstandardExpansive_tfae` and direct equivalence
     `isNonstandardExpansive_iff_isTwoSidedExpansive_and_not_hasDoublyAsymptoticPts`.
3. **Separation witnesses & IET subshift bridge (Example 4.2)**:
   - `isNonstandardExpansive_ietShift`: under `{1, a, b}` rational independence, `ietShift` is
     nonstandard expansive.
   - `exists_isNonstandardExpansive_ietShift`: unconditional non-vacuity witness at `a = √2 / 4`,
     `b = √3 / 4` showing `ietSubshift` is nontrivial and `ietShift` is nonstandard expansive.
   - `not_isNonstandardExpansive_ietShift_of_pair_indep`: for `a = √2 / 4, b = 1 / 2`, `{a, b}` is
     rationally independent over `ℚ` while `{1, a, b}` is dependent, and `ietShift` fails
     nonstandard expansivity.
   - `not_isNonstandardExpansive_twoSidedShift_bool`: `twoSidedShift Bool` is two-sided expansive
     yet not nonstandard expansive because it admits doubly asymptotic points.
   - `not_isNonstandardExpansive_refl_real`: `Homeomorph.refl ℝ` is not nonstandard expansive.

## Main declarations

- `Papers.arxiv_2412_10201.IsNonstandardExpansiveWith`, `isNonstandardExpansiveWith_def`,
  `isNonstandardExpansiveWith_iff`, `IsNonstandardExpansiveWith.symm`,
  `isNonstandardExpansiveWith_symm_iff`, `IsNonstandardExpansiveWith.isTwoSidedExpansiveWith`,
  `IsNonstandardExpansiveWith.isTwoSidedExpansive`,
  `IsNonstandardExpansiveWith.not_hasDoublyAsymptoticPts`.
- `Papers.arxiv_2412_10201.IsNonstandardExpansive`, `isNonstandardExpansive_def`,
  `isNonstandardExpansive_iff`, `IsNonstandardExpansive.symm`, `isNonstandardExpansive_symm_iff`,
  `IsNonstandardExpansive.isTwoSidedExpansive`, `IsNonstandardExpansive.not_hasDoublyAsymptoticPts`.
- `Papers.arxiv_2412_10201.IsNonstandardExpansiveWith.infinite_setOf_lt_dist`,
  `isTwoSidedExpansive_and_not_hasDoublyAsymptoticPts_of_infinite_setOf_lt_dist`,
  `isNonstandardExpansiveWith_half`,
  `isNonstandardExpansive_of_isTwoSidedExpansive_of_not_hasDoublyAsymptoticPts`,
  `nonstandardExpansive_tfae`,
  `isNonstandardExpansive_iff_isTwoSidedExpansive_and_not_hasDoublyAsymptoticPts`.
- `Papers.arxiv_2412_10201.isNonstandardExpansive_ietShift`,
  `exists_isNonstandardExpansive_ietShift`,
  `not_isNonstandardExpansive_ietShift_of_pair_indep`,
  `not_isNonstandardExpansive_twoSidedShift_bool`, `not_isNonstandardExpansive_refl_real`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.10201v1`):
- §1 (lines 205–209) and §4 (lines 519–522): `IsNonstandardExpansiveWith`,
  `IsNonstandardExpansive`.
- §4 Theorem 4.1 (lines 524–619):
  `IsNonstandardExpansiveWith.infinite_setOf_lt_dist`,
  `isTwoSidedExpansive_and_not_hasDoublyAsymptoticPts_of_infinite_setOf_lt_dist`,
  `isNonstandardExpansiveWith_half`,
  `isNonstandardExpansive_of_isTwoSidedExpansive_of_not_hasDoublyAsymptoticPts`,
  `nonstandardExpansive_tfae`,
  `isNonstandardExpansive_iff_isTwoSidedExpansive_and_not_hasDoublyAsymptoticPts`.
- §4 Example 4.2 (lines 722–750):
  `isNonstandardExpansive_ietShift`, `exists_isNonstandardExpansive_ietShift`,
  `not_isNonstandardExpansive_ietShift_of_pair_indep`.
-/

public section

namespace Papers.arxiv_2412_10201

open Filter Dynamics Hyperreal Metric

/-! ### 1. Nonstandard expansivity definitions and core API -/

section NonstandardExpansivityDefs

/-- A homeomorphism `f : X ≃ₜ X` on a pseudometric space is *nonstandard expansive with constant
`c`* if `0 < c` and for all distinct standard points `x ≠ y` in `X`, there exists an infinite
nonstandard integer `n : StarInt` at which `starDist (starZPow f n x) (starZPow f n y)` strictly
exceeds `(c : ℝ*)`. -/
@[expose]
def IsNonstandardExpansiveWith {X : Type*} [PseudoMetricSpace X] (c : ℝ) (f : X ≃ₜ X) : Prop :=
  0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y →
    ∃ n : StarInt, IsInfiniteInt n ∧
      (c : ℝ*) < starDist (starZPow f n (x : StarSpace X)) (starZPow f n (y : StarSpace X))

/-- Definitional unfolding of `IsNonstandardExpansiveWith`. -/
lemma isNonstandardExpansiveWith_def {X : Type*} [PseudoMetricSpace X] (c : ℝ) (f : X ≃ₜ X) :
    IsNonstandardExpansiveWith c f =
      (0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y →
        ∃ n : StarInt, IsInfiniteInt n ∧
          (c : ℝ*) < starDist (starZPow f n (x : StarSpace X))
            (starZPow f n (y : StarSpace X))) := rfl

/-- Characterization of `IsNonstandardExpansiveWith`. -/
@[simp, grind =]
lemma isNonstandardExpansiveWith_iff {X : Type*} [PseudoMetricSpace X] {c : ℝ} {f : X ≃ₜ X} :
    IsNonstandardExpansiveWith c f ↔
      0 < c ∧ ∀ ⦃x y : X⦄, x ≠ y →
        ∃ n : StarInt, IsInfiniteInt n ∧
          (c : ℝ*) < starDist (starZPow f n (x : StarSpace X))
            (starZPow f n (y : StarSpace X)) := Iff.rfl

private lemma starZPow_symm_neg {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (m : StarInt)
    (x : StarSpace X) :
    starZPow f.symm (-m) x = starZPow f m x := by
  induction m using Germ.inductionOn with | h fm =>
  induction x using Germ.inductionOn with | h fx =>
  change starZPow f.symm ((fun i ↦ -(fm i)) : StarInt) (fx : StarSpace X) = _
  rw [starZPow_coe, starZPow_coe]
  exact congrArg Germ.ofFun (funext fun i ↦ by rw [homeomorph_symm_zpow_apply, neg_neg])

/-- Inversion symmetry of `IsNonstandardExpansiveWith`. -/
theorem IsNonstandardExpansiveWith.symm {X : Type*} [PseudoMetricSpace X] {c : ℝ} {f : X ≃ₜ X}
    (hf : IsNonstandardExpansiveWith c f) : IsNonstandardExpansiveWith c f.symm := by
  rw [isNonstandardExpansiveWith_iff] at hf ⊢
  refine ⟨hf.1, fun x y hxy ↦ ?_⟩
  obtain ⟨n, hn_inf, hn_dist⟩ := hf.2 hxy
  refine ⟨-n, IsInfiniteInt.neg_iff.mpr hn_inf, ?_⟩
  rwa [starZPow_symm_neg, starZPow_symm_neg]

/-- `IsNonstandardExpansiveWith` is invariant under inversion `f.symm`. -/
theorem isNonstandardExpansiveWith_symm_iff {X : Type*} [PseudoMetricSpace X] {c : ℝ}
    {f : X ≃ₜ X} :
    IsNonstandardExpansiveWith c f.symm ↔ IsNonstandardExpansiveWith c f :=
  ⟨fun h ↦ h.symm, IsNonstandardExpansiveWith.symm⟩

/-- Every nonstandard expansive homeomorphism with constant `c` on a pseudometric space is
two-sided expansive with the same constant `c`. -/
theorem IsNonstandardExpansiveWith.isTwoSidedExpansiveWith {X : Type*} [PseudoMetricSpace X]
    {c : ℝ} {f : X ≃ₜ X} (hf : IsNonstandardExpansiveWith c f) :
    IsTwoSidedExpansiveWith c f := by
  rw [isNonstandardExpansiveWith_iff] at hf
  rw [isTwoSidedExpansiveWith_iff_exists_gt]
  refine ⟨hf.1, fun x y hxy ↦ ?_⟩
  obtain ⟨n, -, hn⟩ := hf.2 hxy
  induction n using Germ.inductionOn with | h fn =>
  rw [starZPow_const_right, starZPow_const_right] at hn
  change (c : ℝ*) < starDist ((fun i ↦ (f ^ fn i) x) : StarSpace X)
    ((fun i ↦ (f ^ fn i) y) : StarSpace X) at hn
  rw [starDist_coe] at hn
  obtain ⟨i, hi⟩ := (ofSeq_lt_ofSeq.mp hn).exists
  exact ⟨fn i, hi⟩

/-- Every nonstandard expansive homeomorphism with constant `c` on a pseudometric space is
two-sided expansive. -/
theorem IsNonstandardExpansiveWith.isTwoSidedExpansive {X : Type*} [PseudoMetricSpace X]
    {c : ℝ} {f : X ≃ₜ X} (hf : IsNonstandardExpansiveWith c f) :
    IsTwoSidedExpansive f :=
  ⟨c, hf.isTwoSidedExpansiveWith⟩

/-- Every nonstandard expansive homeomorphism with constant `c` on a pseudometric space admits no
doubly asymptotic points. -/
theorem IsNonstandardExpansiveWith.not_hasDoublyAsymptoticPts {X : Type*} [PseudoMetricSpace X]
    {c : ℝ} {f : X ≃ₜ X} (hf : IsNonstandardExpansiveWith c f) :
    ¬ HasDoublyAsymptoticPts f := by
  rw [isNonstandardExpansiveWith_iff] at hf
  rw [hasDoublyAsymptoticPts_iff]
  rintro ⟨x, y, hne, hs, hu⟩
  obtain ⟨m, hm_inf, hm_dist⟩ := hf.2 hne
  have hclose := mem_stableSet_and_unstableSet_iff_forall_isInfiniteInt_starInfClose.mp
    ⟨hs, hu⟩ m hm_inf
  exact (hm_dist.trans (starInfClose_iff_forall_lt.mp hclose c hf.1)).false

/-- A homeomorphism `f : X ≃ₜ X` on a pseudometric space is *nonstandard expansive* if there
exists a standard real constant `c > 0` witnessing `IsNonstandardExpansiveWith c f`. -/
@[expose]
def IsNonstandardExpansive {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) : Prop :=
  ∃ c : ℝ, IsNonstandardExpansiveWith c f

/-- Definitional unfolding of `IsNonstandardExpansive`. -/
lemma isNonstandardExpansive_def {X : Type*} [PseudoMetricSpace X] (f : X ≃ₜ X) :
    IsNonstandardExpansive f = ∃ c : ℝ, IsNonstandardExpansiveWith c f := rfl

/-- Characterization of `IsNonstandardExpansive`. -/
@[simp, grind =]
lemma isNonstandardExpansive_iff {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} :
    IsNonstandardExpansive f ↔ ∃ c : ℝ, IsNonstandardExpansiveWith c f := Iff.rfl

/-- Inversion symmetry of `IsNonstandardExpansive`. -/
theorem IsNonstandardExpansive.symm {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X}
    (hf : IsNonstandardExpansive f) : IsNonstandardExpansive f.symm :=
  let ⟨c, hc⟩ := isNonstandardExpansive_iff.mp hf
  isNonstandardExpansive_iff.mpr ⟨c, hc.symm⟩

/-- `IsNonstandardExpansive` is invariant under inversion `f.symm`. -/
theorem isNonstandardExpansive_symm_iff {X : Type*} [PseudoMetricSpace X] {f : X ≃ₜ X} :
    IsNonstandardExpansive f.symm ↔ IsNonstandardExpansive f :=
  ⟨fun h ↦ h.symm, IsNonstandardExpansive.symm⟩

/-- Every nonstandard expansive homeomorphism on a pseudometric space is two-sided expansive. -/
theorem IsNonstandardExpansive.isTwoSidedExpansive {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} (hf : IsNonstandardExpansive f) : IsTwoSidedExpansive f :=
  let ⟨_, hc⟩ := isNonstandardExpansive_iff.mp hf
  hc.isTwoSidedExpansive

/-- Every nonstandard expansive homeomorphism on a pseudometric space admits no doubly asymptotic
points. -/
theorem IsNonstandardExpansive.not_hasDoublyAsymptoticPts {X : Type*} [PseudoMetricSpace X]
    {f : X ≃ₜ X} (hf : IsNonstandardExpansive f) : ¬ HasDoublyAsymptoticPts f :=
  let ⟨_, hc⟩ := isNonstandardExpansive_iff.mp hf
  hc.not_hasDoublyAsymptoticPts

end NonstandardExpansivityDefs

/-! ### 2. Equivalence with infinite separation sets and absence of doubly asymptotic points -/

section NonstandardExpansivityEquivalence

private lemma starInt_abs_coe (fn : ℕ → ℤ) :
    |(fn : StarInt)| = ((fun i ↦ |fn i|) : StarInt) := by
  change max (fn : StarInt) (-(fn : StarInt)) = ((fun i ↦ |fn i|) : StarInt)
  exact congrArg Germ.ofFun (funext fun _ ↦ rfl)

/-- On any pseudometric space, if `f : X ≃ₜ X` is nonstandard expansive with constant `c`, then
for every pair of distinct points `x ≠ y`, the set `{n : ℤ | c < dist ((f ^ n) x) ((f ^ n) y)}`
is infinite. -/
theorem IsNonstandardExpansiveWith.infinite_setOf_lt_dist
    {X : Type*} [PseudoMetricSpace X] {c : ℝ} {f : X ≃ₜ X}
    (hf : IsNonstandardExpansiveWith c f) {x y : X} (hxy : x ≠ y) :
    {n : ℤ | c < dist ((f ^ n) x) ((f ^ n) y)}.Infinite := by
  rw [isNonstandardExpansiveWith_iff] at hf
  obtain ⟨n, hn_inf, hn_dist⟩ := hf.2 hxy
  intro hfin
  let M : ℕ := hfin.toFinset.sup Int.natAbs
  have hM_lt : (M : StarInt) < |n| := isInfiniteInt_iff.mp hn_inf M
  induction n using Germ.inductionOn with | h fn =>
  rw [starInt_abs_coe] at hM_lt
  have hM_ev : ∀ᶠ i in hyperfilter ℕ, (M : ℤ) < |fn i| := Germ.coe_lt.mp hM_lt
  rw [starZPow_const_right, starZPow_const_right] at hn_dist
  change (c : ℝ*) < starDist ((fun i ↦ (f ^ fn i) x) : StarSpace X)
    ((fun i ↦ (f ^ fn i) y) : StarSpace X) at hn_dist
  rw [starDist_coe] at hn_dist
  have hd_ev : ∀ᶠ i in hyperfilter ℕ, c < dist ((f ^ fn i) x) ((f ^ fn i) y) :=
    ofSeq_lt_ofSeq.mp hn_dist
  obtain ⟨i, hiM, hid⟩ := (hM_ev.and hd_ev).exists
  have hmem : fn i ∈ hfin.toFinset := hfin.mem_toFinset.mpr hid
  have hle : (fn i).natAbs ≤ M := Finset.le_sup hmem
  have habs : |fn i| ≤ (M : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hle
  exact (habs.trans_lt hiM).false

/-- On any pseudometric space, if `0 < c` and for all `x ≠ y` the set
`{n : ℤ | c < dist ((f ^ n) x) ((f ^ n) y)}` is infinite, then `f` is two-sided expansive and
admits no doubly asymptotic points. -/
theorem isTwoSidedExpansive_and_not_hasDoublyAsymptoticPts_of_infinite_setOf_lt_dist
    {X : Type*} [PseudoMetricSpace X] {c : ℝ} {f : X ≃ₜ X} (hc : 0 < c)
    (hinf : ∀ ⦃x y : X⦄, x ≠ y → {n : ℤ | c < dist ((f ^ n) x) ((f ^ n) y)}.Infinite) :
    IsTwoSidedExpansive f ∧ ¬ HasDoublyAsymptoticPts f := by
  refine ⟨⟨c, isTwoSidedExpansiveWith_iff_exists_gt.mpr ⟨hc, fun x y hxy ↦ (hinf hxy).nonempty⟩⟩,
    ?_⟩
  rw [hasDoublyAsymptoticPts_iff]
  rintro ⟨x, y, hxy, hs, hu⟩
  rw [mem_stableSet_iff, Metric.tendsto_atTop] at hs
  rw [mem_unstableSet_iff, Metric.tendsto_atTop] at hu
  obtain ⟨N₁, hN₁⟩ := hs c hc
  obtain ⟨N₂, hN₂⟩ := hu c hc
  let N : ℕ := max N₁ N₂
  have hsub : {n : ℤ | c < dist ((f ^ n) x) ((f ^ n) y)} ⊆ Set.Icc (-(N : ℤ)) (N : ℤ) := by
    intro n hn
    change c < dist ((f ^ n) x) ((f ^ n) y) at hn
    rcases le_total 0 n with hn0 | hn0
    · have hnat_lt : n.toNat < N₁ := by
        by_contra! hge
        have hlt := hN₁ n.toNat hge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Int.toNat_of_nonneg hn0] at hlt
        linarith
      have hn_lt : n < (N : ℤ) := by omega
      exact ⟨by omega, hn_lt.le⟩
    · have hneg_lt : (-n).toNat < N₂ := by
        by_contra! hge
        have hlt := hN₂ (-n).toNat hge
        rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
          show -((-n).toNat : ℤ) = n by linarith [Int.toNat_of_nonneg (neg_nonneg.mpr hn0)]] at hlt
        linarith
      have hneg_n_lt : -n < (N : ℤ) := by omega
      exact ⟨by omega, by omega⟩
  exact hinf hxy ((Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset hsub)

/-- On a compact metric space, if `f : X ≃ₜ X` is two-sided expansive with constant `c` and admits
no doubly asymptotic points, then `f` is nonstandard expansive with constant `c / 2`. -/
theorem isNonstandardExpansiveWith_half
    {X : Type*} [MetricSpace X] [CompactSpace X] {c : ℝ} {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansiveWith c f) (hno : ¬ HasDoublyAsymptoticPts f) :
    IsNonstandardExpansiveWith (c / 2) f := by
  have hc_pos : 0 < c := (isTwoSidedExpansiveWith_iff.mp hf).1
  rw [isNonstandardExpansiveWith_iff]
  refine ⟨half_pos hc_pos, fun x y hxy ↦ ?_⟩
  have hnot_asymp : ¬ (y ∈ stableSet f x ∧ y ∈ unstableSet f x) := fun ⟨hs, hu⟩ ↦
    hno (hasDoublyAsymptoticPts_iff.mpr ⟨x, y, hxy, hs, hu⟩)
  rw [mem_stableSet_and_unstableSet_iff_forall_isInfiniteInt_starInfClose] at hnot_asymp
  push Not at hnot_asymp
  obtain ⟨m, hm_inf, hm_nclose⟩ := hnot_asymp
  rw [starInfClose_iff_forall_lt] at hm_nclose
  push Not at hm_nclose
  obtain ⟨α, hα_pos, hα_le⟩ := hm_nclose
  obtain ⟨x', hx'⟩ := robinson_isCompact_iff.mp inferInstance (starZPow f m (x : StarSpace X))
  obtain ⟨y', hy'⟩ := robinson_isCompact_iff.mp inferInstance (starZPow f m (y : StarSpace X))
  have hx'y'_dist : α ≤ dist x' y' :=
    le_dist_of_starInfClose (starInfClose_symm hx') (starInfClose_symm hy') hα_le
  have hx'y'_ne : x' ≠ y' := fun h ↦ by
    rw [h, dist_self] at hx'y'_dist
    linarith
  obtain ⟨n, hn_dist⟩ := (isTwoSidedExpansiveWith_iff_exists_gt.mp hf).2 hx'y'_ne
  refine ⟨(n : StarInt) + m, hm_inf.const_add n, ?_⟩
  have hxn : starInfClose (starZPow f ((n : StarInt) + m) (x : StarSpace X))
      (((f ^ n) x') : StarSpace X) := by
    rw [starZPow_add]
    exact continuous_starZPow_const_infClose f n (starInfClose_symm hx')
  have hyn : starInfClose (starZPow f ((n : StarInt) + m) (y : StarSpace X))
      (((f ^ n) y') : StarSpace X) := by
    rw [starZPow_add]
    exact continuous_starZPow_const_infClose f n (starInfClose_symm hy')
  have hx_lt : starDist (((f ^ n) x') : StarSpace X)
      (starZPow f ((n : StarInt) + m) (x : StarSpace X)) < ((c / 4 : ℝ) : ℝ*) := by
    rw [starDist_comm]
    exact starInfClose_iff_forall_lt.mp hxn (c / 4) (by positivity)
  have hy_lt : starDist (starZPow f ((n : StarInt) + m) (y : StarSpace X))
      (((f ^ n) y') : StarSpace X) < ((c / 4 : ℝ) : ℝ*) :=
    starInfClose_iff_forall_lt.mp hyn (c / 4) (by positivity)
  have htri1 := starDist_triangle (((f ^ n) x') : StarSpace X)
    (starZPow f ((n : StarInt) + m) (x : StarSpace X)) (((f ^ n) y') : StarSpace X)
  have htri2 := starDist_triangle (starZPow f ((n : StarInt) + m) (x : StarSpace X))
    (starZPow f ((n : StarInt) + m) (y : StarSpace X)) (((f ^ n) y') : StarSpace X)
  have hdist_star : (c : ℝ*) < starDist (((f ^ n) x') : StarSpace X)
      (((f ^ n) y') : StarSpace X) := by
    rw [starDist_const]
    exact coe_lt_coe.mpr hn_dist
  have hc_sum : ((c / 2 : ℝ) : ℝ*) + ((c / 4 : ℝ) : ℝ*) + ((c / 4 : ℝ) : ℝ*) = (c : ℝ*) := by
    rw [← coe_add, ← coe_add]
    congr 1
    ring
  linarith

/-- On a compact metric space, every two-sided expansive homeomorphism without doubly asymptotic
points is nonstandard expansive. -/
theorem isNonstandardExpansive_of_isTwoSidedExpansive_of_not_hasDoublyAsymptoticPts
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X}
    (hf : IsTwoSidedExpansive f) (hno : ¬ HasDoublyAsymptoticPts f) :
    IsNonstandardExpansive f := by
  obtain ⟨c, hc⟩ := isTwoSidedExpansive_iff.mp hf
  exact ⟨c / 2, isNonstandardExpansiveWith_half hc hno⟩

/-- On a compact metric space, for a homeomorphism `f : X ≃ₜ X`, the following are equivalent:
1. `f` is nonstandard expansive;
2. there exists `c > 0` such that `{n : ℤ | c < dist ((f ^ n) x) ((f ^ n) y)}` is infinite for
   all `x ≠ y`;
3. `f` is two-sided expansive and has no doubly asymptotic points. -/
theorem nonstandardExpansive_tfae {X : Type*} [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X) :
    [IsNonstandardExpansive f,
      ∃ c : ℝ, 0 < c ∧
        ∀ ⦃x y : X⦄, x ≠ y → {n : ℤ | c < dist ((f ^ n) x) ((f ^ n) y)}.Infinite,
      IsTwoSidedExpansive f ∧ ¬ HasDoublyAsymptoticPts f].TFAE := by
  tfae_have 1 → 2 := fun ⟨c, hc⟩ ↦
    ⟨c, (isNonstandardExpansiveWith_iff.mp hc).1, fun _ _ ↦ hc.infinite_setOf_lt_dist⟩
  tfae_have 2 → 3 := fun ⟨_, hc, hinf⟩ ↦
    isTwoSidedExpansive_and_not_hasDoublyAsymptoticPts_of_infinite_setOf_lt_dist hc hinf
  tfae_have 3 → 1 := fun ⟨hf, hno⟩ ↦
    isNonstandardExpansive_of_isTwoSidedExpansive_of_not_hasDoublyAsymptoticPts hf hno
  tfae_finish

/-- On a compact metric space, a homeomorphism `f : X ≃ₜ X` is nonstandard expansive if and only
if it is two-sided expansive and admits no doubly asymptotic points. -/
theorem isNonstandardExpansive_iff_isTwoSidedExpansive_and_not_hasDoublyAsymptoticPts
    {X : Type*} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X} :
    IsNonstandardExpansive f ↔ IsTwoSidedExpansive f ∧ ¬ HasDoublyAsymptoticPts f :=
  (nonstandardExpansive_tfae f).out 1 3

end NonstandardExpansivityEquivalence

/-! ### 3. Separation witnesses -/

section SeparationWitnesses

section TwoSidedShiftWitness

attribute [local instance] twoSidedShiftMetricSpace

/-- The two-sided full shift over `Bool` is two-sided expansive (by
`Dynamics.isTwoSidedExpansive_twoSidedShift`), yet it is not nonstandard expansive because it
admits doubly asymptotic points. -/
theorem not_isNonstandardExpansive_twoSidedShift_bool :
    ¬ IsNonstandardExpansive (twoSidedShift Bool) :=
  fun h ↦ h.not_hasDoublyAsymptoticPts hasDoublyAsymptoticPts_twoSidedShift_bool

end TwoSidedShiftWitness

/-- The identity homeomorphism `Homeomorph.refl ℝ` on `ℝ` is not nonstandard expansive. -/
theorem not_isNonstandardExpansive_refl_real :
    ¬ IsNonstandardExpansive (Homeomorph.refl ℝ) :=
  fun h ↦ not_isTwoSidedExpansive_refl_real h.isTwoSidedExpansive

section IETShiftWitness

attribute [local instance] twoSidedShiftMetricSpace ietSubshiftMetricSpace

/-- Under `{1, a, b}` rational independence over `ℤ`, the 3-interval exchange subshift `ietShift`
is nonstandard expansive (`Example 4.2`). -/
theorem isNonstandardExpansive_ietShift {a b : ℝ} (h0a : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hindep : ∀ k₀ k₁ k₂ : ℤ,
      (k₀ : ℝ) + (k₁ : ℝ) * a + (k₂ : ℝ) * b = 0 → k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0) :
    IsNonstandardExpansive (ietShift a b h0a hab hb1) := by
  refine isNonstandardExpansive_of_isTwoSidedExpansive_of_not_hasDoublyAsymptoticPts
    (isTwoSidedExpansive_ietSubshift a b h0a hab hb1) ?_
  rw [hasDoublyAsymptoticPts_iff]
  rintro ⟨p, q, hpq, hs, hu⟩
  exact no_doublyAsymptotic_ietSubshift h0a hab hb1 hindep p q hpq ⟨hs, hu⟩

private lemma int_comb_sqrt_eq_zero {n : ℕ} (hirr : Irrational (Real.sqrt n)) (a b : ℤ)
    (h : (a : ℝ) + (b : ℝ) * Real.sqrt n = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have hb_ne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hq : Real.sqrt n = (((-a : ℚ) / (b : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact eq_div_of_mul_eq hb_ne (by linarith)
    exact hirr ⟨(-a : ℚ) / (b : ℚ), hq.symm⟩

/-- Unconditional non-vacuity witness for `IsNonstandardExpansive` and
`isNonstandardExpansive_ietShift`: for `a = √2 / 4` and `b = √3 / 4`, `{1, a, b}` is linearly
independent over `ℤ`, `ietSubshift` is nontrivial, and `ietShift` is nonstandard expansive. -/
theorem exists_isNonstandardExpansive_ietShift :
    ∃ (h0a : 0 < Real.sqrt 2 / 4) (hab : Real.sqrt 2 / 4 < Real.sqrt 3 / 4)
      (hb1 : Real.sqrt 3 / 4 < 1),
      Nontrivial (ietSubshift (Real.sqrt 2 / 4) (Real.sqrt 3 / 4) h0a hab hb1) ∧
      IsNonstandardExpansive (ietShift (Real.sqrt 2 / 4) (Real.sqrt 3 / 4) h0a hab hb1) := by
  have h0a : 0 < Real.sqrt 2 / 4 := by positivity
  have hab : Real.sqrt 2 / 4 < Real.sqrt 3 / 4 :=
    div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) (by norm_num)
  have hb1 : Real.sqrt 3 / 4 < 1 := by
    have hs3 : Real.sqrt 3 < 4 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    linarith
  have hirr2 : Irrational (Real.sqrt ((2 : ℕ) : ℝ)) := irrational_sqrt_two
  have hirr3 : Irrational (Real.sqrt ((3 : ℕ) : ℝ)) :=
    irrational_sqrt_ofNat_iff.mpr (by
      rintro ⟨k, hk⟩
      have : k ≤ 2 := by nlinarith
      interval_cases k <;> norm_num at hk)
  have hirr6 : Irrational (Real.sqrt ((6 : ℕ) : ℝ)) :=
    irrational_sqrt_ofNat_iff.mpr (by
      rintro ⟨k, hk⟩
      have : k ≤ 3 := by nlinarith
      interval_cases k <;> norm_num at hk)
  have hindep : ∀ k₀ k₁ k₂ : ℤ,
      (k₀ : ℝ) + (k₁ : ℝ) * (Real.sqrt 2 / 4) + (k₂ : ℝ) * (Real.sqrt 3 / 4) = 0 →
      k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0 := by
    intro k₀ k₁ k₂ h
    have h4 : (k₁ : ℝ) * Real.sqrt 2 + (k₂ : ℝ) * Real.sqrt 3 = -((4 * k₀ : ℤ) : ℝ) := by
      push_cast
      linarith
    have hsq_eq : ((k₁ : ℝ) * Real.sqrt 2 + (k₂ : ℝ) * Real.sqrt 3) ^ 2 =
        (-((4 * k₀ : ℤ) : ℝ)) ^ 2 := by rw [h4]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt ((6 : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h6 : ((2 * k₁ ^ 2 + 3 * k₂ ^ 2 - 16 * k₀ ^ 2 : ℤ) : ℝ) +
        ((2 * k₁ * k₂ : ℤ) : ℝ) * Real.sqrt ((6 : ℕ) : ℝ) = 0 := by
      have hexp : ((k₁ : ℝ) * Real.sqrt 2 + (k₂ : ℝ) * Real.sqrt 3) ^ 2 =
          (k₁ : ℝ) ^ 2 * Real.sqrt 2 ^ 2 + (k₂ : ℝ) ^ 2 * Real.sqrt 3 ^ 2 +
            2 * (k₁ : ℝ) * (k₂ : ℝ) * (Real.sqrt 2 * Real.sqrt 3) := by ring
      rw [hexp, hs2, hs3, hs6] at hsq_eq
      push_cast at hsq_eq ⊢
      linear_combination hsq_eq
    have h12 := (int_comb_sqrt_eq_zero hirr6 _ _ h6).2
    have hmul : k₁ = 0 ∨ k₂ = 0 := by
      rcases mul_eq_zero.mp h12 with h2k1 | rfl
      · rcases mul_eq_zero.mp h2k1 with h2 | rfl
        · norm_num at h2
        · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hmul with rfl | rfl
    · have h3' : ((4 * k₀ : ℤ) : ℝ) + (k₂ : ℝ) * Real.sqrt ((3 : ℕ) : ℝ) = 0 := by
        push_cast; linarith
      obtain ⟨hk0, hk2⟩ := int_comb_sqrt_eq_zero hirr3 _ _ h3'
      exact ⟨by omega, rfl, hk2⟩
    · have h2' : ((4 * k₀ : ℤ) : ℝ) + (k₁ : ℝ) * Real.sqrt ((2 : ℕ) : ℝ) = 0 := by
        push_cast; linarith
      obtain ⟨hk0, hk1⟩ := int_comb_sqrt_eq_zero hirr2 _ _ h2'
      exact ⟨by omega, hk1, rfl⟩
  refine ⟨h0a, hab, hb1, ?_, isNonstandardExpansive_ietShift h0a hab hb1 hindep⟩
  refine ⟨⟨⟨ietItinerary (Real.sqrt 2 / 4) (Real.sqrt 3 / 4) h0a hab hb1
      ⟨0, le_rfl, zero_lt_one⟩,
      ietItinerary_mem_ietSubshift _ _ h0a hab hb1 _⟩,
    ⟨ietItinerary (Real.sqrt 2 / 4) (Real.sqrt 3 / 4) h0a hab hb1
      ⟨Real.sqrt 2 / 4, h0a.le, hab.trans hb1⟩,
      ietItinerary_mem_ietSubshift _ _ h0a hab hb1 _⟩, fun heq ↦ ?_⟩⟩
  have h0 := congrFun (congrArg Subtype.val heq) 0
  simp only [ietItinerary_zero] at h0
  rw [ietSymbol_of_lt_left h0a, ietSymbol_of_le_of_lt le_rfl hab] at h0
  exact absurd h0 (by decide)

/-- For `a = √2 / 4` and `b = 1 / 2`, `{a, b}` is linearly independent over `ℚ`, yet `ietShift`
admits doubly asymptotic points and hence is not nonstandard expansive. -/
theorem not_isNonstandardExpansive_ietShift_of_pair_indep :
    ∃ (h0a : 0 < Real.sqrt 2 / 4) (hab : Real.sqrt 2 / 4 < (1 / 2 : ℝ))
      (hb1 : (1 / 2 : ℝ) < 1),
      (∀ q₁ q₂ : ℚ, (q₁ : ℝ) * (Real.sqrt 2 / 4) + (q₂ : ℝ) * (1 / 2) = 0 →
        q₁ = 0 ∧ q₂ = 0) ∧
      ¬ IsNonstandardExpansive (ietShift (Real.sqrt 2 / 4) (1 / 2) h0a hab hb1) := by
  obtain ⟨h0a, hab, hb1, hind, p, q, hpq, hs, hu⟩ :=
    exists_doublyAsymptotic_ietSubshift_of_pair_indep
  refine ⟨h0a, hab, hb1, hind, fun hnse ↦ ?_⟩
  exact hnse.not_hasDoublyAsymptoticPts (hasDoublyAsymptoticPts_iff.mpr ⟨p, q, hpq, hs, hu⟩)

end IETShiftWitness

end SeparationWitnesses

end Papers.arxiv_2412_10201
