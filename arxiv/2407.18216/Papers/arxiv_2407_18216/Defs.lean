module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Lecroq, Francesco Pio Marino,
   "Efficient Computation of Periods and Covers Using Sampling", arXiv:2407.18216,
   https://arxiv.org/abs/2407.18216. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Basic
public import CslibFrontier.Algorithms.Lean.KMP.Search
public import Mathlib.Data.List.PeriodicityLemma

/-!
# Core Definitions for Sampling-Based Period and Cover Computation

This module defines the string-combinatorial primitives and Characters-Distance-Sampling (`CDS`)
representations from Sections 2–3 of Thierry Lecroq and Francesco Pio Marino,
*Efficient Computation of Periods and Covers Using Sampling* (`arXiv:2407.18216`,
`main.tex`, Sections `\ref{sect-pre}` and `\ref{sec:cds}`).

We directly reuse upstream border, period, KMP prefix-table, and exact string-matching definitions
from `CslibFrontier.Algorithms.Lean.KMP` and Mathlib's `List.HasPeriod`
(`Mathlib.Data.List.PeriodicityLemma`).

## Main definitions

* `IsBorder`, `longestBorder`, `iterBorder`, `borderArray`: proper borders, longest border
  $\mathrm{Border}(x)$, iterated border sequence $\mathrm{Border}^i(x)$, and classical border array
  $\mathrm{border}_x$ (`main.tex:809-816, 877, 954`).
* `occPositions`, `IsCover`, `IsSuperprimitive`, `IsQuasiperiodic`, `IsShortestCover`,
  `coverReach`, `isCovering`, `shortestCover`: occurrence positions $\mathrm{pos}(u, x)$ (via
  upstream `kmpMatchesList`), string covers, superprimitivity, quasiperiodicity, and shortest
  covers (`main.tex:832-842, 961`).
* `posSample`, `posSampleChar`, `cds`, `cdsChar`, `trailingNonPivot`, `prefixSums`:
  position-sampled sequence $\dot{x}$, Characters-Distance-Sampling representation $\bar{x}$,
  trailing non-pivot suffix length $k$, and cumulative sum array (`main.tex:852-858, 1167-1172`).

## Main results

* `isPeriod_iff_hasPeriod`: equivalence between `Cslib.Algorithms.Lean.KMP.IsPeriod` and
  `Mathlib`'s `List.HasPeriod`.
* `isBorder_iff_isProperBorderLen`, `isPeriod_iff_exists_border`,
  `length_eq_minPeriod_add_longestBorder`: border-period duality (`main.tex:811-814`).
* `borderArray_getElem_zero`, `borderArray_getElem_succ`, `minPeriod_eq_length_sub_borderArray`:
  classical border array specification (`main.tex:877-882`).
* `isCovering_occPositions_iff`, `IsCover.prefix_and_suffix`, `isShortestCover_unique`,
  `shortestCover_spec`: cover decision procedure and uniqueness/specification of shortest covers
  (`main.tex:838, 842, 1025`).
* `posSample` and `cds` structural API: strict monotonicity, pivot membership, completeness,
  length, elementwise difference formula, positivity, and cumulative-sum identity.
-/

public section

namespace Papers.arxiv_2407_18216

open Cslib.Algorithms.Lean.KMP

/-! ## Upstream KMP and Periodicity Re-Exports -/

/-- Proper border length predicate (`k < w.length` and `w.take k <:+ w`), reusing
`Cslib.Algorithms.Lean.KMP.IsProperBorderLen`. -/
public abbrev IsProperBorderLen {α : Type*} (w : List α) (k : ℕ) : Prop :=
  Cslib.Algorithms.Lean.KMP.IsProperBorderLen w k

/-- Period predicate (`w[i] = w[i + d]` whenever `i + d < w.length`), reusing
`Cslib.Algorithms.Lean.KMP.IsPeriod`. -/
public abbrev IsPeriod {α : Type*} (w : List α) (d : ℕ) : Prop :=
  Cslib.Algorithms.Lean.KMP.IsPeriod w d

/-- Maximum proper border length of `w`, reusing `Cslib.Algorithms.Lean.KMP.maxBorderLen`. -/
public abbrev maxBorderLen {α : Type*} [DecidableEq α] (w : List α) : ℕ :=
  Cslib.Algorithms.Lean.KMP.maxBorderLen w

/-- Minimum positive period of a non-empty string `w` (`0` on `[]`), reusing
`Cslib.Algorithms.Lean.KMP.minPeriod`. -/
public abbrev minPeriod {α : Type*} [DecidableEq α] (w : List α) : ℕ :=
  Cslib.Algorithms.Lean.KMP.minPeriod w

/-- Length of the longest proper border of `p.take q`, reusing
`Cslib.Algorithms.Lean.KMP.borderLen`. -/
public abbrev borderLen {α : Type*} [DecidableEq α] (p : List α) (q : ℕ) : ℕ :=
  Cslib.Algorithms.Lean.KMP.borderLen p q

/-- Strictly decreasing list of all proper border lengths of `p.take q`, reusing
`Cslib.Algorithms.Lean.KMP.borderChain`. -/
public abbrev borderChain {α : Type*} [DecidableEq α] (p : List α) (q : ℕ) : List ℕ :=
  Cslib.Algorithms.Lean.KMP.borderChain p q

/-- Ordered list $\mathrm{pos}(u, x)$ of all `0`-indexed starting positions where `u` occurs in `x`,
computed via `Cslib.Algorithms.Lean.KMP.kmpMatchesList` (`main.tex:835`). -/
public abbrev occPositions {α : Type*} [DecidableEq α] (u x : List α) : List ℕ :=
  Cslib.Algorithms.Lean.KMP.kmpMatchesList u x

/-- Explicit filter-range equation for `occPositions u x` via upstream
`kmpMatchesList_eq_filter_range`. -/
theorem occPositions_eq_filter_range {α : Type*} [DecidableEq α] (u x : List α) :
    occPositions u x = (List.range (x.length + 1)).filter fun s => decide (u <+: x.drop s) :=
  kmpMatchesList_eq_filter_range u x

/-- Equivalence between `Cslib.Algorithms.Lean.KMP.IsPeriod` and Mathlib's `List.HasPeriod`. -/
theorem isPeriod_iff_hasPeriod {α : Type*} {w : List α} {p : ℕ} :
    IsPeriod w p ↔ w.HasPeriod p := by
  rw [List.hasPeriod_iff_getElem?]
  constructor
  · intro h i hi
    have h1 : i < w.length := by omega
    have h2 : i + p < w.length := by omega
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    exact congrArg some (h i h2)
  · intro h i hi
    have hi' : i < w.length - p := by omega
    have h1 : i < w.length := by omega
    have hget := h i hi'
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem hi] at hget
    exact Option.some.inj hget

/-! ## Borders, Longest Border, Iterated Borders, and Classical Border Array -/

/-- A string `u` is a proper border of `x` if `u` is both a prefix and a suffix of `x` with
`u ≠ x` (`main.tex:809`). -/
@[expose] def IsBorder {α : Type*} (u x : List α) : Prop :=
  u <+: x ∧ u <:+ x ∧ u ≠ x

/-- Computable decidability of `IsBorder u x`. -/
instance instDecidableIsBorder {α : Type*} [DecidableEq α] (u x : List α) :
    Decidable (IsBorder u x) :=
  inferInstanceAs (Decidable (u <+: x ∧ u <:+ x ∧ u ≠ x))

/-- Characterization of `IsBorder u x` via `IsProperBorderLen x u.length` and `u = x.take u.length`.
-/
theorem isBorder_iff_isProperBorderLen {α : Type*} {u x : List α} :
    IsBorder u x ↔ IsProperBorderLen x u.length ∧ u = x.take u.length := by
  constructor
  · rintro ⟨hpref, hsuf, hne⟩
    have hu : u = x.take u.length := List.prefix_iff_eq_take.mp hpref
    have hlt : u.length < x.length := by
      rcases Nat.lt_or_eq_of_le hpref.length_le with hlt | heq
      · exact hlt
      · exact absurd (hu.trans (heq ▸ List.take_length)) hne
    exact ⟨⟨hlt, hu ▸ hsuf⟩, hu⟩
  · rintro ⟨⟨hlt, hsuf⟩, hu⟩
    refine ⟨hu ▸ List.take_prefix u.length x, hu ▸ hsuf, fun heq => ?_⟩
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt

/-- The empty string is a border of any non-empty string (`main.tex:809`). -/
theorem isBorder_nil {α : Type*} {x : List α} (hx : x ≠ []) : IsBorder [] x :=
  ⟨List.nil_prefix, List.nil_suffix, hx.symm⟩

/-- Border-period duality (`main.tex:811`): for `1 ≤ p ≤ x.length`, `p` is a period of `x` iff
`x` has a border of length `x.length - p`. -/
theorem isPeriod_iff_exists_border {α : Type*} {x : List α} {p : ℕ}
    (hp1 : 1 ≤ p) (hpx : p ≤ x.length) :
    IsPeriod x p ↔ ∃ u, IsBorder u x ∧ u.length = x.length - p := by
  have hlt : x.length - p < x.length := by omega
  have hsub : x.length - (x.length - p) = p := by omega
  constructor
  · intro hper
    have hpb : IsProperBorderLen x (x.length - p) :=
      isProperBorderLen_iff_isPeriod.mpr ⟨hlt, hsub.symm ▸ hper⟩
    refine ⟨x.take (x.length - p), ?_, List.length_take_of_le hlt.le⟩
    exact isBorder_iff_isProperBorderLen.mpr
      ⟨by simpa only [List.length_take_of_le hlt.le] using hpb,
        by rw [List.length_take_of_le hlt.le]⟩
  · rintro ⟨u, hu, hlen⟩
    have hpb : IsProperBorderLen x (x.length - p) :=
      hlen ▸ (isBorder_iff_isProperBorderLen.mp hu).1
    exact hsub ▸ (isProperBorderLen_iff_isPeriod.mp hpb).2

/-- The longest border $\mathrm{Border}(x)$ of `x` (`[]` when `x = []`, `main.tex:809`). -/
@[expose] def longestBorder {α : Type*} [DecidableEq α] (x : List α) : List α :=
  x.take (maxBorderLen x)

/-- Length of `longestBorder x` equals `maxBorderLen x`. -/
@[simp] theorem length_longestBorder {α : Type*} [DecidableEq α] (x : List α) :
    (longestBorder x).length = maxBorderLen x :=
  List.length_take_of_le ((maxBorderLen_le_pred x).trans (Nat.sub_le _ _))

/-- For non-empty `x`, `longestBorder x` is a proper border of `x`. -/
theorem isBorder_longestBorder {α : Type*} [DecidableEq α] {x : List α} (hx : x ≠ []) :
    IsBorder (longestBorder x) x := by
  have hpos : 0 < x.length := List.length_pos_iff.mpr hx
  have hpb := isProperBorderLen_maxBorderLen hpos
  refine isBorder_iff_isProperBorderLen.mpr ⟨?_, ?_⟩
  · simpa only [length_longestBorder] using hpb
  · rw [length_longestBorder, longestBorder]

/-- Every border of `x` has length at most `(longestBorder x).length`. -/
theorem length_le_longestBorder {α : Type*} [DecidableEq α] {u x : List α} (hu : IsBorder u x) :
    u.length ≤ (longestBorder x).length := by
  rw [length_longestBorder]
  exact le_maxBorderLen_of_isProperBorderLen (isBorder_iff_isProperBorderLen.mp hu).1

/-- Fundamental period-border identity (`main.tex:813`): $|x| = \mathrm{per}(x) +
|\mathrm{Border}(x)|$. -/
theorem length_eq_minPeriod_add_longestBorder {α : Type*} [DecidableEq α] (x : List α) :
    x.length = minPeriod x + (longestBorder x).length := by
  rw [length_longestBorder, minPeriod_add_maxBorderLen]

/-- Iterated border sequence $\mathrm{Border}^0(x) = x$,
$\mathrm{Border}^{i+1}(x) = \mathrm{Border}(\mathrm{Border}^i(x))$ (`main.tex:954`). -/
@[expose] def iterBorder {α : Type*} [DecidableEq α] (x : List α) : ℕ → List α
  | 0 => x
  | n + 1 => longestBorder (iterBorder x n)

/-- Base case $\mathrm{Border}^0(x) = x$. -/
@[simp] theorem iterBorder_zero {α : Type*} [DecidableEq α] (x : List α) :
    iterBorder x 0 = x := rfl

/-- Step equation $\mathrm{Border}^{n+1}(x) = \mathrm{Border}(\mathrm{Border}^n(x))$. -/
@[simp] theorem iterBorder_succ {α : Type*} [DecidableEq α] (x : List α) (n : ℕ) :
    iterBorder x (n + 1) = longestBorder (iterBorder x n) := rfl

/-- Every iterated border `iterBorder x n` is a prefix of `x` equal to
`x.take (iterBorder x n).length`. -/
theorem iterBorder_eq_take {α : Type*} [DecidableEq α] (x : List α) (n : ℕ) :
    iterBorder x n = x.take (iterBorder x n).length := by
  induction n with
  | zero => exact List.take_length.symm
  | succ n ih =>
    have hle : maxBorderLen (iterBorder x n) ≤ (iterBorder x n).length :=
      (maxBorderLen_le_pred _).trans (Nat.sub_le _ _)
    have htake : (iterBorder x n).take (maxBorderLen (iterBorder x n)) =
        (x.take (iterBorder x n).length).take (maxBorderLen (iterBorder x n)) :=
      congrArg (List.take _) ih
    rw [iterBorder_succ, length_longestBorder, longestBorder, htake, List.take_take,
      Nat.min_eq_left hle]

/-- Length of `iterBorder x (n + 1)` equals `borderLen x (iterBorder x n).length`. -/
theorem length_iterBorder_succ {α : Type*} [DecidableEq α] (x : List α) (n : ℕ) :
    (iterBorder x (n + 1)).length = borderLen x (iterBorder x n).length := by
  rw [iterBorder_succ, length_longestBorder]
  change maxBorderLen (iterBorder x n) = maxBorderLen (x.take (iterBorder x n).length)
  rw [← iterBorder_eq_take]

/-- Classical border array (`main.tex:877`): `borderArray x` has length `x.length + 1`, with entry
`0` equal to `-1` and entry `i` (`1 ≤ i ≤ x.length`) equal to `|\mathrm{Border}(x[0..i-1])|`. -/
@[expose] def borderArray {α : Type*} [DecidableEq α] (x : List α) : List ℤ :=
  (-1 : ℤ) :: ((computePrefix x.toArray).toList.map Int.ofNat)

/-- Length of `borderArray x` is `x.length + 1`. -/
@[simp] theorem length_borderArray {α : Type*} [DecidableEq α] (x : List α) :
    (borderArray x).length = x.length + 1 := by
  simp only [borderArray, List.length_cons, List.length_map, Array.length_toList,
    computePrefix_size, List.size_toArray]

/-- Entry `0` of `borderArray x` is `-1` (`main.tex:877`). -/
@[simp] theorem borderArray_getElem_zero {α : Type*} [DecidableEq α] (x : List α) :
    (borderArray x)[0]'(by rw [length_borderArray]; omega) = -1 := rfl

/-- Entry `i` (`1 ≤ i ≤ x.length`) of `borderArray x` equals `borderLen x i`, i.e.,
`|(longestBorder (x.take i))|` (`main.tex:877`). -/
theorem borderArray_getElem_of_pos {α : Type*} [DecidableEq α] (x : List α) {i : ℕ}
    (hi1 : 1 ≤ i) (hix : i ≤ x.length) :
    (borderArray x)[i]'(by rw [length_borderArray]; omega) =
      ((longestBorder (x.take i)).length : ℤ) := by
  obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
  have hq : q < (computePrefix x.toArray).size := by
    rw [computePrefix_size, List.size_toArray]; omega
  simp only [borderArray, List.getElem_cons_succ, List.getElem_map, Array.getElem_toList,
    getElem_computePrefix x.toArray q hq, length_longestBorder]
  rfl

/-- Classical period formula from the border array (`main.tex:882`): for non-empty `x`,
`per(x) = |x| - border_x[|x|]`. -/
theorem minPeriod_eq_length_sub_borderArray {α : Type*} [DecidableEq α] {x : List α}
    (hx : x ≠ []) :
    (minPeriod x : ℤ) =
      (x.length : ℤ) - (borderArray x)[x.length]'(by rw [length_borderArray]; omega) := by
  have hpos : 1 ≤ x.length := List.length_pos_iff.mpr hx
  rw [borderArray_getElem_of_pos x hpos le_rfl, List.take_length, length_longestBorder]
  have hsum : minPeriod x + maxBorderLen x = x.length := minPeriod_add_maxBorderLen x
  omega

/-- Kernel-reducible characterization of `borderArray x` via `borderLen`. -/
theorem borderArray_eq_cons_map_range {α : Type*} [DecidableEq α] (x : List α) :
    borderArray x =
      (-1 : ℤ) :: (List.range x.length).map (fun q => Int.ofNat (borderLen x (q + 1))) := by
  refine List.ext_getElem (by simp only [length_borderArray, List.length_cons, List.length_map,
    List.length_range]) fun i h1 h2 => ?_
  cases i with
  | zero => rfl
  | succ q =>
    have hq : q < x.length := by rw [length_borderArray] at h1; omega
    rw [borderArray_getElem_of_pos x (by omega) (by omega)]
    simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range, length_longestBorder]
    rfl

/-! ## Covers, Occurrence Positions, Superprimitivity, and Shortest Covers -/

/-- A string `w` is a cover (quasiperiod) of `x` if `w.length ≤ x.length` and every position
`j < x.length` is contained in some occurrence of `w` in `x` (`main.tex:832`). -/
@[expose] def IsCover {α : Type*} (w x : List α) : Prop :=
  w.length ≤ x.length ∧
    ∀ j < x.length, ∃ i, i + w.length ≤ x.length ∧ w <+: x.drop i ∧ i ≤ j ∧ j < i + w.length

/-- For non-empty `x`, `IsCover w x` holds iff every position `j < x.length` is covered by an
occurrence of `w` in `x`. -/
theorem isCover_iff_of_ne_nil {α : Type*} {w x : List α} (hx : x ≠ []) :
    IsCover w x ↔
      ∀ j < x.length, ∃ i, i + w.length ≤ x.length ∧ w <+: x.drop i ∧ i ≤ j ∧ j < i + w.length := by
  constructor
  · exact And.right
  · intro h
    obtain ⟨i, hi_le, _, _, _⟩ := h 0 (List.length_pos_iff.mpr hx)
    exact ⟨by omega, h⟩

/-- Every string covers itself (`main.tex:842`). -/
theorem isCover_self {α : Type*} (x : List α) : IsCover x x :=
  ⟨le_rfl, fun j hj => ⟨0, by omega, by simpa only [List.drop_zero] using List.prefix_rfl,
    Nat.zero_le j, by omega⟩⟩

/-- Any cover of a non-empty string is non-empty. -/
theorem IsCover.ne_nil {α : Type*} {w x : List α} (hw : IsCover w x) (hx : x ≠ []) : w ≠ [] := by
  obtain ⟨i, _, _, hij, hlt⟩ := hw.2 0 (List.length_pos_iff.mpr hx)
  exact List.ne_nil_of_length_pos (by omega)

/-- A string `x` is superprimitive if its only cover is itself (`main.tex:842`). -/
@[expose] def IsSuperprimitive {α : Type*} (x : List α) : Prop :=
  ∀ w, IsCover w x → w = x

/-- A string `x` is quasiperiodic if it admits a proper cover `w ≠ x` (`main.tex:842`). -/
@[expose] def IsQuasiperiodic {α : Type*} (x : List α) : Prop :=
  ∃ w, IsCover w x ∧ w ≠ x

/-- Superprimitivity is the negation of quasiperiodicity. -/
theorem isSuperprimitive_iff_not_isQuasiperiodic {α : Type*} {x : List α} :
    IsSuperprimitive x ↔ ¬ IsQuasiperiodic x := by
  simp only [IsSuperprimitive, IsQuasiperiodic, not_exists, not_and, not_not]

/-- `w` is a shortest cover of `x` if `w` covers `x` and has minimal length among all covers of `x`
(`main.tex:842`). -/
@[expose] def IsShortestCover {α : Type*} (w x : List α) : Prop :=
  IsCover w x ∧ ∀ u, IsCover u x → w.length ≤ u.length

/-- Given a sorted list of occurrence starting positions of a length-`b` pattern, `coverReach b c l`
computes the largest prefix `[0, r)` covered by `[0, c)` together with the intervals `[i, i + b)`
for `i ∈ l`. -/
@[expose] def coverReach (b : ℕ) : ℕ → List ℕ → ℕ
  | c, [] => c
  | c, i :: rest => if i ≤ c then coverReach b (max c (i + b)) rest else c

/-- Monotonicity of `coverReach` in its initial covered prefix. -/
theorem le_coverReach (b c : ℕ) (l : List ℕ) : c ≤ coverReach b c l := by
  induction l generalizing c with
  | nil => exact le_rfl
  | cons i rest ih =>
    simp only [coverReach]
    split_ifs
    · exact le_trans (Nat.le_max_left c (i + b)) (ih _)
    · exact le_rfl

/-- Boolean test checking whether the sorted occurrence positions `positions` of a length-`b` factor
cover `[0, n)` (`main.tex:1025`). -/
@[expose] def isCovering (positions : List ℕ) (b n : ℕ) : Bool :=
  if n = 0 then decide (b = 0) else decide (0 < b ∧ n ≤ coverReach b 0 positions)

/-- Soundness of `coverReach`: every position in `[c, coverReach b c l)` is covered by some
`i ∈ l`. -/
theorem coverReach_sound {b c : ℕ} {l : List ℕ} {j : ℕ}
    (hcj : c ≤ j) (hj : j < coverReach b c l) :
    ∃ i ∈ l, i ≤ j ∧ j < i + b := by
  induction l generalizing c with
  | nil =>
    simp only [coverReach] at hj
    omega
  | cons i rest ih =>
    simp only [coverReach] at hj
    split_ifs at hj with hic
    · by_cases hj' : j < max c (i + b)
      · exact ⟨i, List.mem_cons_self, by omega, by omega⟩
      · obtain ⟨k, hk, hkj, hlt⟩ := ih (by omega) hj
        exact ⟨k, List.mem_cons_of_mem i hk, hkj, hlt⟩
    · omega

/-- Completeness of `coverReach` on sorted lists: if `l` is sorted (`Pairwise (· ≤ ·)`) and every
position in `[c, n)` is covered by `[0, c)` or some `i ∈ l`, then `n ≤ coverReach b c l`. -/
theorem coverReach_complete {b c n : ℕ} {l : List ℕ}
    (hsort : l.Pairwise (· ≤ ·))
    (hcov : ∀ j, c ≤ j → j < n → ∃ i ∈ l, i ≤ j ∧ j < i + b) :
    n ≤ coverReach b c l := by
  induction l generalizing c with
  | nil =>
    simp only [coverReach]
    by_contra hlt
    obtain ⟨i, hi, _, _⟩ := hcov c le_rfl (by omega)
    exact List.not_mem_nil hi
  | cons i rest ih =>
    by_cases hcn : n ≤ c
    · exact le_trans hcn (le_coverReach b c (i :: rest))
    · have hpair := List.pairwise_cons.mp hsort
      obtain ⟨k, hk, hkc, _⟩ := hcov c le_rfl (by omega)
      have hic : i ≤ c := by
        rcases List.mem_cons.mp hk with rfl | hmem
        · exact hkc
        · exact le_trans (hpair.1 k hmem) hkc
      simp only [coverReach, hic, ↓reduceIte]
      apply ih hpair.2
      intro j hjc hjn
      obtain ⟨k', hk', hk'j, hk'lt⟩ := hcov j (le_trans (Nat.le_max_left c (i + b)) hjc) hjn
      rcases List.mem_cons.mp hk' with rfl | hmem
      · omega
      · exact ⟨k', hmem, hk'j, hk'lt⟩

/-- Characterization of `isCovering` on `occPositions w x`: `isCovering (occPositions w x) w.length
x.length = true` iff `IsCover w x`. -/
theorem isCovering_occPositions_iff {α : Type*} [DecidableEq α] {w x : List α} :
    isCovering (occPositions w x) w.length x.length = true ↔ IsCover w x := by
  unfold isCovering
  by_cases hx0 : x.length = 0
  · obtain rfl : x = [] := List.eq_nil_of_length_eq_zero hx0
    simp only [List.length_nil, ↓reduceIte, decide_eq_true_eq, IsCover, Nat.le_zero,
      Nat.not_lt_zero, false_implies, implies_true, and_true]
  · simp only [hx0, ↓reduceIte, decide_eq_true_eq]
    have hsort : (occPositions w x).Pairwise (· ≤ ·) :=
      (pairwise_lt_kmpMatchesList w x).imp Nat.le_of_lt
    constructor
    · rintro ⟨hwpos, hreach⟩
      have hcov : ∀ j < x.length, ∃ i, i + w.length ≤ x.length ∧ w <+: x.drop i ∧
          i ≤ j ∧ j < i + w.length := by
        intro j hj
        obtain ⟨i, hi_mem, hij, hjlt⟩ :=
          coverReach_sound (Nat.zero_le j) (Nat.lt_of_lt_of_le hj hreach)
        have hmatch := (mem_kmpMatchesList_iff w x i).mp hi_mem
        have hlen : i + w.length ≤ x.length := by
          have := hmatch.2.length_le
          rw [List.length_drop] at this
          omega
        exact ⟨i, hlen, hmatch.2, hij, hjlt⟩
      exact (isCover_iff_of_ne_nil (List.ne_nil_of_length_pos (by omega))).mpr hcov
    · intro hcov
      have hwpos : 0 < w.length :=
        List.length_pos_iff.mpr (hcov.ne_nil (List.ne_nil_of_length_pos (by omega)))
      refine ⟨hwpos, coverReach_complete hsort fun j _ hj => ?_⟩
      obtain ⟨i, hi_le, hpref, hij, hjlt⟩ := hcov.2 j hj
      exact ⟨i, (mem_kmpMatchesList_iff w x i).mpr ⟨by omega, hpref⟩, hij, hjlt⟩

/-- Specification-level computable shortest cover of `x` (`[]` when `x = []`): the shortest prefix
of `x` that covers `x`. -/
@[expose] def shortestCover {α : Type*} [DecidableEq α] (x : List α) : List α :=
  match (List.range (x.length + 1)).find? (fun k =>
    isCovering (occPositions (x.take k) x) k x.length) with
  | some k => x.take k
  | none => x

/-- Shortest cover of the empty string is empty. -/
@[simp] theorem shortestCover_nil {α : Type*} [DecidableEq α] :
    shortestCover ([] : List α) = [] := by
  simp only [shortestCover, List.length_nil, Nat.zero_add, List.range_one, List.find?_cons,
    List.take_zero, isCovering, ↓reduceIte, decide_true]

/-- Prefix and suffix consequences of `IsCover w x` (without requiring `[DecidableEq α]`). -/
theorem IsCover.prefix_and_suffix {α : Type*} {w x : List α} (hw : IsCover w x) :
    w <+: x ∧ w <:+ x := by
  cases x with
  | nil =>
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw.1)
    exact ⟨List.nil_prefix, List.nil_suffix⟩
  | cons a tl =>
    have hxpos : 0 < (a :: tl).length := by simp
    obtain ⟨i0, _, hi0_pref, hi0_le0, _⟩ := hw.2 0 hxpos
    obtain rfl : i0 = 0 := by omega
    have hpref : w <+: a :: tl := by simpa only [List.drop_zero] using hi0_pref
    obtain ⟨il, hil_le, hil_pref, hil_le_last, hlast_lt⟩ := hw.2 ((a :: tl).length - 1) (by omega)
    have hil_eq : il = (a :: tl).length - w.length := by omega
    subst hil_eq
    have hsuf : w <:+ a :: tl := by
      rw [List.suffix_iff_eq_drop]
      rcases hil_pref with ⟨t, ht⟩
      have ht0 : t.length = 0 := by
        have := congrArg List.length ht
        rw [List.length_append, List.length_drop] at this
        omega
      rw [List.eq_nil_of_length_eq_zero ht0, List.append_nil] at ht
      exact ht
    exact ⟨hpref, hsuf⟩

/-- Uniqueness of the shortest cover (`main.tex:842`): any two shortest covers of `x` are equal. -/
theorem isShortestCover_unique {α : Type*} {w₁ w₂ x : List α}
    (h1 : IsShortestCover w₁ x) (h2 : IsShortestCover w₂ x) : w₁ = w₂ := by
  have hlen : w₁.length = w₂.length := le_antisymm (h1.2 w₂ h2.1) (h2.2 w₁ h1.1)
  have hp1 : w₁ = x.take w₁.length := List.prefix_iff_eq_take.mp h1.1.prefix_and_suffix.1
  have hp2 : w₂ = x.take w₂.length := List.prefix_iff_eq_take.mp h2.1.prefix_and_suffix.1
  rw [hp1, hp2, hlen]

/-- Specification of the computable `shortestCover x`: it satisfies
`IsShortestCover (shortestCover x) x`. -/
theorem shortestCover_spec {α : Type*} [DecidableEq α] (x : List α) :
    IsShortestCover (shortestCover x) x := by
  unfold shortestCover
  have hex : ∃ k ∈ List.range (x.length + 1),
      isCovering (occPositions (x.take k) x) k x.length = true := by
    refine ⟨x.length, List.mem_range.mpr (Nat.lt_add_one _), ?_⟩
    have h1 : isCovering (occPositions x x) x.length x.length = true :=
      isCovering_occPositions_iff.mpr (isCover_self x)
    simpa only [List.take_length] using h1
  obtain ⟨k, hk_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hk_find]
  obtain ⟨hk_pred, hk_min⟩ :=
    (List.find?_eq_some_iff_getElem (p := fun k =>
      isCovering (occPositions (x.take k) x) k x.length)).mp hk_find
  obtain ⟨i, hi, hi_eq, hmin_i⟩ := hk_min
  have hk_le : k ≤ x.length := by
    have := List.mem_range.mp (hi_eq ▸ List.getElem_mem hi)
    omega
  have htake_k : (x.take k).length = k := List.length_take_of_le hk_le
  have hcov_k : IsCover (x.take k) x := by
    rw [← isCovering_occPositions_iff, htake_k]
    exact hk_pred
  refine ⟨hcov_k, fun u hu => ?_⟩
  rw [htake_k]
  by_contra hlt
  have hul : u.length < k := Nat.lt_of_not_ge hlt
  have hulen_range : u.length < (List.range (x.length + 1)).length := by
    rw [List.length_range]; omega
  have hi_eq_k : i = k := by
    have := List.getElem_range hi
    omega
  have hnot := hmin_i u.length (by omega)
  have hget : (List.range (x.length + 1))[u.length]'hulen_range = u.length := List.getElem_range _
  rw [hget] at hnot
  have hu_take : x.take u.length = u := (List.prefix_iff_eq_take.mp hu.prefix_and_suffix.1).symm
  have htrue : isCovering (occPositions (x.take u.length) x) u.length x.length = true := by
    rw [hu_take]
    exact isCovering_occPositions_iff.mpr hu
  rw [htrue] at hnot
  exact Bool.false_ne_true hnot

/-! ## Characters-Distance-Sampling (`CDS`) Primitives -/

/-- Position-sampled version $\dot{x}$ of a string `x` with respect to a pivot predicate `P`:
the strictly increasing list of all `0`-indexed positions `i < x.length` with `P x[i] = true`
(`main.tex:852-853`). -/
@[expose] def posSample {α : Type*} (P : α → Bool) (x : List α) : List ℕ :=
  (List.range x.length).filter fun i =>
    match x[i]? with
    | some c => P c
    | none => false

/-- Position-sampled version $\dot{x}$ of `x` with a single pivot character `a`
(`main.tex:860, 1048`). -/
public abbrev posSampleChar {α : Type*} [DecidableEq α] (a : α) (x : List α) : List ℕ :=
  posSample (fun c => decide (c = a)) x

/-- Characters-Distance-Sampling (`CDS`) representation $\bar{x}$ of `x` with respect to a pivot
predicate `P`: consecutive differences $\delta(i+1) - \delta(i)$ of `posSample P x`
(`main.tex:856-857`). -/
@[expose] def cds {α : Type*} (P : α → Bool) (x : List α) : List ℕ :=
  let d := posSample P x
  List.zipWith (fun p q => q - p) d d.tail

/-- `CDS` representation $\bar{x}$ of `x` with a single pivot character `a` (`main.tex:1049`). -/
public abbrev cdsChar {α : Type*} [DecidableEq α] (a : α) (x : List α) : List ℕ :=
  cds (fun c => decide (c = a)) x

/-- Length `k` of the longest suffix of `x` containing no occurrence of pivot character `a`
(`main.tex:1167-1168, 1206`). -/
@[expose] def trailingNonPivot {α : Type*} [DecidableEq α] (a : α) (x : List α) : ℕ :=
  match (posSampleChar a x).getLast? with
  | some p => x.length - 1 - p
  | none => x.length

/-- Cumulative sum array of a list of natural numbers: entry `j` (`0 ≤ j < l.length`) equals
`∑_{t=0}^j l[t]` (`main.tex:1170-1172`). -/
@[expose] def prefixSums (l : List ℕ) : List ℕ :=
  (l.scanl (· + ·) 0).tail

/-! ## Semantic API for `posSample`, `cds`, `trailingNonPivot`, and `prefixSums` -/

/-- Membership characterization of `posSample P x`. -/
theorem mem_posSample_iff {α : Type*} {P : α → Bool} {x : List α} {p : ℕ} :
    p ∈ posSample P x ↔ ∃ h : p < x.length, P (x[p]'h) = true := by
  simp only [posSample, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hP⟩
    rw [List.getElem?_eq_getElem hp] at hP
    exact ⟨hp, hP⟩
  · rintro ⟨hp, hP⟩
    refine ⟨hp, ?_⟩
    rw [List.getElem?_eq_getElem hp]
    exact hP

/-- Membership characterization of `posSampleChar a x`. -/
theorem mem_posSampleChar_iff {α : Type*} [DecidableEq α] {a : α} {x : List α} {p : ℕ} :
    p ∈ posSampleChar a x ↔ ∃ h : p < x.length, x[p]'h = a := by
  simp only [posSampleChar, mem_posSample_iff, decide_eq_true_eq]

/-- `posSample P x` is strictly increasing. -/
theorem pairwise_lt_posSample {α : Type*} (P : α → Bool) (x : List α) :
    (posSample P x).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- Every entry of `posSample P x` is strictly less than `x.length`. -/
theorem posSample_getElem_lt {α : Type*} {P : α → Bool} {x : List α} {i : ℕ}
    (hi : i < (posSample P x).length) :
    (posSample P x)[i]'hi < x.length :=
  (mem_posSample_iff.mp (List.getElem_mem hi)).1

/-- At every sampled position `δ(i)` in `posSample P x`, the pivot predicate `P` holds. -/
theorem getElem_posSample_pivot {α : Type*} {P : α → Bool} {x : List α} {i : ℕ}
    (hi : i < (posSample P x).length) :
    P (x[(posSample P x)[i]'hi]'(posSample_getElem_lt hi)) = true :=
  (mem_posSample_iff.mp (List.getElem_mem hi)).2

/-- At every sampled position `δ(i)` in `posSampleChar a x`, `x[δ(i)] = a`. -/
theorem getElem_posSampleChar_eq {α : Type*} [DecidableEq α] {a : α} {x : List α} {i : ℕ}
    (hi : i < (posSampleChar a x).length) :
    x[(posSampleChar a x)[i]'hi]'(posSample_getElem_lt hi) = a :=
  of_decide_eq_true (getElem_posSample_pivot hi)

/-- Strict monotonicity of indexing into `posSample P x`. -/
theorem posSample_strictMono {α : Type*} {P : α → Bool} {x : List α} {i j : ℕ}
    (hij : i < j) (hj : j < (posSample P x).length) :
    (posSample P x)[i]'(Nat.lt_trans hij hj) < (posSample P x)[j]'hj :=
  List.pairwise_iff_getElem.mp (pairwise_lt_posSample P x) i j (Nat.lt_trans hij hj) hj hij

/-- Monotonicity of indexing into `posSample P x`. -/
theorem posSample_mono {α : Type*} {P : α → Bool} {x : List α} {i j : ℕ}
    (hij : i ≤ j) (hj : j < (posSample P x).length) :
    (posSample P x)[i]'(Nat.lt_of_le_of_lt hij hj) ≤ (posSample P x)[j]'hj := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact Nat.le_of_lt (posSample_strictMono hlt hj)

/-- Injectivity of indexing into `posSample P x`. -/
theorem posSample_getElem_inj {α : Type*} {P : α → Bool} {x : List α} {i j : ℕ}
    (hi : i < (posSample P x).length) (hj : j < (posSample P x).length)
    (heq : (posSample P x)[i]'hi = (posSample P x)[j]'hj) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (Nat.ne_of_lt (posSample_strictMono hlt hj))
  · rfl
  · exact absurd heq (Nat.ne_of_gt (posSample_strictMono hgt hi))

/-- No position strictly between consecutive entries `δ(i)` and `δ(i+1)` satisfies `P`. -/
theorem posSample_no_pivot_between {α : Type*} {P : α → Bool} {x : List α} {i p : ℕ}
    (hi : i + 1 < (posSample P x).length) (hlo : (posSample P x)[i]'(by omega) < p)
    (hhi : p < (posSample P x)[i + 1]'hi) (hpx : p < x.length) :
    P (x[p]'hpx) = false := by
  by_contra hne
  have htrue : P (x[p]'hpx) = true := by
    cases h : P (x[p]'hpx)
    · exact absurd h hne
    · rfl
  have hmem : p ∈ posSample P x := mem_posSample_iff.mpr ⟨hpx, htrue⟩
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hmem
  have h1 : i < r := by
    by_contra hle
    have := posSample_mono (Nat.le_of_not_lt hle) (by omega : i < (posSample P x).length)
    omega
  have h2 : r < i + 1 := by
    by_contra hle
    have := posSample_mono (Nat.le_of_not_lt hle) hr
    omega
  omega

/-- If `x[0] = a`, then `posSampleChar a x` is non-empty and its first entry is `0`. -/
theorem posSampleChar_head_zero {α : Type*} [DecidableEq α] {a : α} {x : List α}
    (hx : 0 < x.length) (h0 : x[0]'hx = a) :
    0 < (posSampleChar a x).length ∧
      ∀ h : 0 < (posSampleChar a x).length, (posSampleChar a x)[0]'h = 0 := by
  have hmem : 0 ∈ posSampleChar a x := mem_posSampleChar_iff.mpr ⟨hx, h0⟩
  have hpos : 0 < (posSampleChar a x).length := List.length_pos_of_mem hmem
  refine ⟨hpos, fun h => ?_⟩
  obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
  have hle : (posSampleChar a x)[0]'h ≤ (posSampleChar a x)[r]'hr :=
    posSample_mono (Nat.zero_le r) hr
  omega

/-- Length of `cds P x` is `(posSample P x).length - 1` (`main.tex:856`). -/
@[simp] theorem length_cds {α : Type*} (P : α → Bool) (x : List α) :
    (cds P x).length = (posSample P x).length - 1 := by
  simp only [cds, List.length_zipWith, List.length_tail]
  omega

/-- Elementwise formula for `cds P x` (`main.tex:856-857`):
`(cds P x)[i] = δ(i + 1) - δ(i)`. -/
theorem getElem_cds {α : Type*} {P : α → Bool} {x : List α} {i : ℕ}
    (hi : i < (cds P x).length) :
    (cds P x)[i]'hi =
      (posSample P x)[i + 1]'(by rw [length_cds] at hi; omega) -
        (posSample P x)[i]'(by rw [length_cds] at hi; omega) := by
  have hi' : i + 1 < (posSample P x).length := by rw [length_cds] at hi; omega
  simp only [cds, List.getElem_zipWith, List.getElem_tail]

/-- Every entry of `cds P x` is strictly positive (`≥ 1`). -/
theorem cds_getElem_pos {α : Type*} {P : α → Bool} {x : List α} {i : ℕ}
    (hi : i < (cds P x).length) :
    0 < (cds P x)[i]'hi := by
  rw [getElem_cds hi]
  have hi' : i + 1 < (posSample P x).length := by rw [length_cds] at hi; omega
  have hlt := posSample_strictMono (Nat.lt_add_one i) hi'
  omega

/-- Specification of `trailingNonPivot a x` when `posSampleChar a x` is non-empty:
the last pivot position is `x.length - 1 - trailingNonPivot a x`, and no position after it equals
`a`. -/
theorem trailingNonPivot_eq_sub_last {α : Type*} [DecidableEq α] {a : α} {x : List α}
    (hne : 0 < (posSampleChar a x).length) :
    trailingNonPivot a x =
      x.length - 1 - (posSampleChar a x)[(posSampleChar a x).length - 1]'(by omega) := by
  unfold trailingNonPivot
  rw [List.getLast?_eq_getElem?]
  rw [List.getElem?_eq_getElem (by omega)]

/-- No position strictly after `x.length - 1 - trailingNonPivot a x` contains `a`. -/
theorem getElem_ne_of_gt_last_posSampleChar {α : Type*} [DecidableEq α] {a : α} {x : List α}
    {p : ℕ} (hne : 0 < (posSampleChar a x).length) (hp : p < x.length)
    (hgt : (posSampleChar a x)[(posSampleChar a x).length - 1]'(by omega) < p) :
    x[p]'hp ≠ a := by
  intro heq
  have hmem : p ∈ posSampleChar a x := mem_posSampleChar_iff.mpr ⟨hp, heq⟩
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hmem
  have hlast_lt : (posSampleChar a x).length - 1 < (posSampleChar a x).length :=
    Nat.sub_lt hne Nat.one_pos
  have hle : (posSampleChar a x)[r]'hr ≤
      (posSampleChar a x)[(posSampleChar a x).length - 1]'hlast_lt :=
    posSample_mono (Nat.le_sub_one_of_lt hr) hlast_lt
  omega

/-- When `x[0] = a` and `x[x.length - 1] = a`, `trailingNonPivot a x = 0`. -/
theorem trailingNonPivot_eq_zero_of_last {α : Type*} [DecidableEq α] {a : α} {x : List α}
    (hx : 0 < x.length) (hlast : x[x.length - 1]'(by omega) = a) :
    trailingNonPivot a x = 0 := by
  have hmem : x.length - 1 ∈ posSampleChar a x :=
    mem_posSampleChar_iff.mpr ⟨by omega, hlast⟩
  have hne : 0 < (posSampleChar a x).length := List.length_pos_of_mem hmem
  have hlast_lt : (posSampleChar a x).length - 1 < (posSampleChar a x).length :=
    Nat.sub_lt hne Nat.one_pos
  rw [trailingNonPivot_eq_sub_last hne]
  obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
  have hle : (posSampleChar a x)[r]'hr ≤
      (posSampleChar a x)[(posSampleChar a x).length - 1]'hlast_lt :=
    posSample_mono (Nat.le_sub_one_of_lt hr) hlast_lt
  have hlt : (posSampleChar a x)[(posSampleChar a x).length - 1]'hlast_lt < x.length :=
    posSample_getElem_lt hlast_lt
  omega

/-- Helper lemma for `List.scanl (· + ·)` indexing. -/
private theorem getElem_scanl_add (l : List ℕ) (acc : ℕ) (i : ℕ)
    (hi : i < (l.scanl (· + ·) acc).length) :
    (l.scanl (· + ·) acc)[i]'hi = acc + (l.take i).sum := by
  induction l generalizing acc i with
  | nil =>
    simp only [List.scanl_nil, List.length_singleton] at hi ⊢
    obtain rfl : i = 0 := by omega
    simp only [List.getElem_singleton, List.take_nil, List.sum_nil, Nat.add_zero]
  | cons hd tl ih =>
    cases i with
    | zero =>
      simp only [List.scanl_cons, List.getElem_cons_zero, List.take_zero, List.sum_nil,
        Nat.add_zero]
    | succ i =>
      simp only [List.scanl_cons, List.length_cons] at hi ⊢
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [ih (acc + hd) i (by omega)]
      omega

/-- Length of `prefixSums l` equals `l.length`. -/
@[simp] theorem length_prefixSums (l : List ℕ) : (prefixSums l).length = l.length := by
  simp only [prefixSums, List.length_tail, List.length_scanl, Nat.add_sub_cancel]

/-- Entry `j` of `prefixSums l` equals `(l.take (j + 1)).sum`. -/
theorem getElem_prefixSums {l : List ℕ} {j : ℕ} (hj : j < (prefixSums l).length) :
    (prefixSums l)[j]'hj = (l.take (j + 1)).sum := by
  have hj' : j + 1 < (l.scanl (· + ·) 0).length := by
    simp only [List.length_scanl]
    rw [length_prefixSums] at hj
    omega
  simp only [prefixSums, List.getElem_tail]
  rw [getElem_scanl_add l 0 (j + 1) hj', Nat.zero_add]

/-- Explicit formula for `prefixSums l` as a mapped range of prefix sums. -/
theorem prefixSums_eq_map_range (l : List ℕ) :
    prefixSums l = (List.range l.length).map fun j => (l.take (j + 1)).sum := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
  rw [getElem_prefixSums hj1, List.getElem_map, List.getElem_range]

/-- Telescoping sum of a prefix of `cds P x`: `(cds P x).take r` sums to `δ(r) - δ(0)`. -/
theorem sum_take_cds {α : Type*} {P : α → Bool} {x : List α} {r : ℕ}
    (hr : r < (posSample P x).length) :
    ((cds P x).take r).sum =
      (posSample P x)[r]'hr - (posSample P x)[0]'(by omega) := by
  induction r with
  | zero =>
    simp only [List.take_zero, List.sum_nil, Nat.sub_self]
  | succ r ih =>
    have hrcds : r < (cds P x).length := by rw [length_cds]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hrcds, Option.toList_some, List.sum_append,
      List.sum_singleton, ih (by omega), getElem_cds hrcds]
    have h0r := posSample_mono (Nat.zero_le r) (by omega : r < (posSample P x).length)
    have hrr := posSample_strictMono (Nat.lt_add_one r) hr
    omega

/-- When `x[0] = a`, entry `j` of `prefixSums (cdsChar a x)` equals `δ(j + 1)`. -/
theorem getElem_prefixSums_cdsChar {α : Type*} [DecidableEq α] {a : α} {x : List α}
    (hx : 0 < x.length) (h0 : x[0]'hx = a) {j : ℕ}
    (hj : j < (prefixSums (cdsChar a x)).length) :
    (prefixSums (cdsChar a x))[j]'hj =
      (posSampleChar a x)[j + 1]'(by
        have hlen : (cdsChar a x).length = (posSampleChar a x).length - 1 := length_cds _ _
        rw [length_prefixSums] at hj; omega) := by
  rw [getElem_prefixSums hj]
  have hj' : j + 1 < (posSampleChar a x).length := by
    have hlen : (cdsChar a x).length = (posSampleChar a x).length - 1 := length_cds _ _
    rw [length_prefixSums] at hj; omega
  rw [sum_take_cds hj', (posSampleChar_head_zero hx h0).2 (by omega), Nat.sub_zero]

/-- Prefix sampling lemma: `posSample P (x.take n)` equals `(posSample P x).filter (· < n)`. -/
theorem posSample_take {α : Type*} (P : α → Bool) (x : List α) {n : ℕ} (hn : n ≤ x.length) :
    posSample P (x.take n) = (posSample P x).filter (fun p => decide (p < n)) := by
  refine (pairwise_lt_posSample P (x.take n)).eq_of_mem_iff
    ((pairwise_lt_posSample P x).filter _) fun p => ?_
  simp only [mem_posSample_iff, List.mem_filter, decide_eq_true_eq, List.length_take,
    Nat.min_eq_left hn]
  constructor
  · rintro ⟨hpn, hP⟩
    rw [List.getElem_take] at hP
    exact ⟨⟨Nat.lt_of_lt_of_le hpn hn, hP⟩, hpn⟩
  · rintro ⟨⟨_, hP⟩, hpn⟩
    exact ⟨hpn, by rwa [List.getElem_take]⟩

/-- Single-pivot specialization of `posSample_getElem_lt`. -/
theorem posSampleChar_getElem_lt {α : Type*} [DecidableEq α] {a : α} {x : List α} {i : ℕ}
    (hi : i < (posSampleChar a x).length) :
    (posSampleChar a x)[i]'hi < x.length :=
  posSample_getElem_lt hi

/-- Single-pivot specialization of `posSample_strictMono`. -/
theorem posSampleChar_strictMono {α : Type*} [DecidableEq α] {a : α} {x : List α} {i j : ℕ}
    (hij : i < j) (hj : j < (posSampleChar a x).length) :
    (posSampleChar a x)[i]'(Nat.lt_trans hij hj) < (posSampleChar a x)[j]'hj :=
  posSample_strictMono hij hj

/-- Single-pivot specialization of `posSample_mono`. -/
theorem posSampleChar_mono {α : Type*} [DecidableEq α] {a : α} {x : List α} {i j : ℕ}
    (hij : i ≤ j) (hj : j < (posSampleChar a x).length) :
    (posSampleChar a x)[i]'(Nat.lt_of_le_of_lt hij hj) ≤ (posSampleChar a x)[j]'hj :=
  posSample_mono hij hj

/-- Single-pivot specialization of `length_cds`. -/
theorem length_cdsChar {α : Type*} [DecidableEq α] (a : α) (x : List α) :
    (cdsChar a x).length = (posSampleChar a x).length - 1 :=
  length_cds _ x

/-- Single-pivot specialization of `getElem_cds`. -/
theorem getElem_cdsChar {α : Type*} [DecidableEq α] {a : α} {x : List α} {i : ℕ}
    (hi : i < (cdsChar a x).length) :
    (cdsChar a x)[i]'hi =
      (posSampleChar a x)[i + 1]'(by rw [length_cdsChar] at hi; omega) -
        (posSampleChar a x)[i]'(by rw [length_cdsChar] at hi; omega) :=
  getElem_cds hi

/-- Single-pivot specialization of `cds_getElem_pos`. -/
theorem cdsChar_getElem_pos {α : Type*} [DecidableEq α] {a : α} {x : List α} {i : ℕ}
    (hi : i < (cdsChar a x).length) :
    0 < (cdsChar a x)[i]'hi :=
  cds_getElem_pos hi

/-- Single-pivot specialization of `sum_take_cds`. -/
theorem sum_take_cdsChar {α : Type*} [DecidableEq α] {a : α} {x : List α} {r : ℕ}
    (hr : r < (posSampleChar a x).length) :
    ((cdsChar a x).take r).sum =
      (posSampleChar a x)[r]'hr - (posSampleChar a x)[0]'(by omega) :=
  sum_take_cds hr

end Papers.arxiv_2407_18216
