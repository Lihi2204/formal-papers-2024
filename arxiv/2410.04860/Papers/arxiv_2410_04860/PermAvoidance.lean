module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.TableauDefs
public import PaperLib.Combinatorics.Enumerative.Krattenthaler
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# 321-Avoiding Permutations, Inner Valleys/Peaks, and Dyck-Path Catalan Bijection

This module formalizes the permutation-pattern and carrier prerequisites for Section 2 of
`arXiv:2410.04860`:
1. `Is321Avoiding`, `IsRightToLeftMin`, `rightToLeftMinPositions`, `rightToLeftMinValues`, and
   MacMahon's characterization (`strictMonoOn_rightToLeftMinPositions`,
   `is321Avoiding_iff_strictMonoOn_compl_rightToLeftMinPositions`).
2. `IsInnerValley`, `innerValleys`, `IsInnerPeak`, `innerPeaks`, and the reversal-complement
   involution `revCompPerm` proving equidistribution of inner peaks and inner valleys across
   $321$-avoiding permutations.
3. `TwoRowRectIndex n` and `TwoRowRectFixedTotal n`: the disjoint union
   $\bigsqcup_{1 \le b,\, 2b + k = n} \mathrm{SYT}^{+k}(2 \times b)$ (canonically equivalent to
   the unrestricted disjoint union over $2b + k = n$ for $n \ge 1$), the Krattenthaler-reverse
   Dyck-path bijection `avoids321DyckWordEquiv`, `card_is321Avoiding_eq_catalan`, and Example
   `\label{321Ex}` (`example2Perm`).

## Main declarations

- `Papers.arxiv_2410_04860.Is321Avoiding`,
  `Papers.arxiv_2410_04860.IsRightToLeftMin`,
  `Papers.arxiv_2410_04860.rightToLeftMinPositions`,
  `Papers.arxiv_2410_04860.rightToLeftMinValues`,
  `Papers.arxiv_2410_04860.is321Avoiding_iff_strictMonoOn_compl_rightToLeftMinPositions`.
- `Papers.arxiv_2410_04860.IsInnerValley`, `Papers.arxiv_2410_04860.innerValleys`,
  `Papers.arxiv_2410_04860.IsInnerPeak`, `Papers.arxiv_2410_04860.innerPeaks`,
  `Papers.arxiv_2410_04860.revCompPerm`, `Papers.arxiv_2410_04860.TwoRowRectIndex`,
  `Papers.arxiv_2410_04860.TwoRowRectFixedTotal`.
- `Papers.arxiv_2410_04860.avoids321DyckWordEquiv`,
  `Papers.arxiv_2410_04860.card_peakFinset_avoids321DyckWordEquiv`,
  `Papers.arxiv_2410_04860.card_is321Avoiding_eq_catalan`,
  `Papers.arxiv_2410_04860.example2Perm`.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`,
Section 2, lines 205–222 and 273–286).

## Formalization Notes

None in this module (refinement errata are treated in `PermRefinements.lean`).
-/

public section

namespace Papers.arxiv_2410_04860

open Finset Order TauCeti

/-! ### 321-avoiding permutations and right-to-left minima -/

/-- A permutation $\pi \in S_m$ is $321$-avoiding if there are no indices $i < j < k$ with
$\pi(i) > \pi(j) > \pi(k)$. -/
def Is321Avoiding {m : ℕ} (π : Equiv.Perm (Fin m)) : Prop :=
  ¬ ∃ i j k : Fin m, i < j ∧ j < k ∧ π k < π j ∧ π j < π i

instance instDecidableIs321Avoiding {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Decidable (Is321Avoiding π) :=
  inferInstanceAs (Decidable (¬ ∃ i j k : Fin m, i < j ∧ j < k ∧ π k < π j ∧ π j < π i))

theorem is321Avoiding_def {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Is321Avoiding π ↔ ¬ ∃ i j k : Fin m, i < j ∧ j < k ∧ π k < π j ∧ π j < π i := Iff.rfl

/-- Right-multiplying by `Fin.revPerm` exchanges $321$-avoidance and $123$-avoidance. -/
theorem avoids123_mul_revPerm_iff {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (π * Fin.revPerm).Avoids123 ↔ Is321Avoiding π := by
  rw [Equiv.Perm.avoids123_def, is321Avoiding_def]
  refine ⟨fun h ⟨i, j, k, hij, hjk, hkj, hji⟩ ↦ h ⟨k.rev, j.rev, i.rev,
    Fin.rev_lt_rev.mpr hjk, Fin.rev_lt_rev.mpr hij, by simpa using hkj, by simpa using hji⟩,
    fun h ⟨i, j, k, hij, hjk, h1, h2⟩ ↦ ?_⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply] at h1 h2
  exact h ⟨k.rev, j.rev, i.rev, Fin.rev_lt_rev.mpr hjk, Fin.rev_lt_rev.mpr hij, h1, h2⟩

/-- Position $i \in \mathrm{Fin}\,m$ is a right-to-left minimum of $\pi$ if $\pi(i) < \pi(j)$ for
all $j > i$. -/
def IsRightToLeftMin {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) : Prop :=
  ∀ j : Fin m, i < j → π i < π j

instance instDecidableIsRightToLeftMin {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    Decidable (IsRightToLeftMin π i) :=
  inferInstanceAs (Decidable (∀ j : Fin m, i < j → π i < π j))

theorem isRightToLeftMin_def {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    IsRightToLeftMin π i ↔ ∀ j : Fin m, i < j → π i < π j := Iff.rfl

/-- Right-multiplication by `Fin.revPerm` maps right-to-left minima of $\pi$ to left-to-right
minima at the reversed index. -/
theorem isLRMin_mul_revPerm_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    (π * Fin.revPerm).IsLRMin i ↔ IsRightToLeftMin π i.rev := by
  rw [Equiv.Perm.isLRMin_def, isRightToLeftMin_def]
  exact ⟨fun h j hj ↦ by simpa using h j.rev (by simpa using Fin.rev_lt_rev.mpr hj),
    fun h j hj ↦ by simpa using h j.rev (Fin.rev_lt_rev.mpr hj)⟩

/-- The finset of positions of right-to-left minima of $\pi$. -/
def rightToLeftMinPositions {m : ℕ} (π : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (IsRightToLeftMin π)

theorem rightToLeftMinPositions_def {m : ℕ} (π : Equiv.Perm (Fin m)) :
    rightToLeftMinPositions π = Finset.univ.filter (IsRightToLeftMin π) := (rfl)

@[simp, grind =]
theorem mem_rightToLeftMinPositions {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    i ∈ rightToLeftMinPositions π ↔ IsRightToLeftMin π i := by simp [rightToLeftMinPositions]

/-- The finset of values of right-to-left minima of $\pi$. -/
def rightToLeftMinValues {m : ℕ} (π : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  (rightToLeftMinPositions π).map π.toEmbedding

theorem rightToLeftMinValues_def {m : ℕ} (π : Equiv.Perm (Fin m)) :
    rightToLeftMinValues π = (rightToLeftMinPositions π).map π.toEmbedding := (rfl)

@[simp, grind =]
theorem mem_rightToLeftMinValues {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m) :
    x ∈ rightToLeftMinValues π ↔ IsRightToLeftMin π (π⁻¹ x) := by
  rw [rightToLeftMinValues, Finset.mem_map]
  exact ⟨by rintro ⟨i, hi, rfl⟩; simpa using (mem_rightToLeftMinPositions π i).mp hi,
    fun h ↦ ⟨π⁻¹ x, (mem_rightToLeftMinPositions π _).mpr h, by simp⟩⟩

/-- Position `i` is a right-to-left minimum iff `π i ∈ rightToLeftMinValues π`. -/
theorem apply_mem_rightToLeftMinValues {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    π i ∈ rightToLeftMinValues π ↔ IsRightToLeftMin π i := by simp [mem_rightToLeftMinValues]

@[simp] theorem card_rightToLeftMinValues {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (rightToLeftMinValues π).card = (rightToLeftMinPositions π).card := Finset.card_map _

/-- The last position `⟨m - 1, _⟩` is always a right-to-left minimum when $1 \le m$. -/
theorem isRightToLeftMin_last {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m)) :
    IsRightToLeftMin π ⟨m - 1, by omega⟩ :=
  fun j hj ↦ absurd (Fin.lt_def.mp hj) (by have := j.isLt; dsimp; omega)

/-- The position of the minimum value `0` is always a right-to-left minimum when $1 \le m$. -/
theorem isRightToLeftMin_inv_zero {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m)) :
    IsRightToLeftMin π (π⁻¹ ⟨0, hm⟩) := fun j hj ↦ by
  have hne : (π j).val ≠ 0 := fun h0v ↦ hj.ne ((Equiv.symm_apply_eq π).mpr (Fin.ext h0v).symm)
  rw [show π (π⁻¹ ⟨0, hm⟩) = ⟨0, hm⟩ from Equiv.apply_symm_apply _ _]
  exact Fin.lt_def.mpr (Nat.pos_of_ne_zero hne)

/-- Thus `0` always belongs to `rightToLeftMinValues π` when $1 \le m$. -/
theorem zero_mem_rightToLeftMinValues {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m)) :
    (⟨0, hm⟩ : Fin m) ∈ rightToLeftMinValues π :=
  (mem_rightToLeftMinValues π _).mpr (isRightToLeftMin_inv_zero hm π)

/-- `lrMinFinset (π * Fin.revPerm)` is the `Fin.revPerm` image of `rightToLeftMinPositions π`. -/
theorem lrMinFinset_mul_revPerm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Equiv.Perm.lrMinFinset (π * Fin.revPerm) =
      (rightToLeftMinPositions π).map Fin.revPerm.toEmbedding := by
  ext i
  simp only [Equiv.Perm.mem_lrMinFinset, isLRMin_mul_revPerm_iff, Finset.mem_map,
    mem_rightToLeftMinPositions, Equiv.coe_toEmbedding, Fin.revPerm_apply]
  exact ⟨fun h ↦ ⟨i.rev, h, Fin.rev_rev i⟩, by rintro ⟨j, hj, rfl⟩; simpa using hj⟩

/-- The `(π * Fin.revPerm)`-image of `lrMinFinset (π * Fin.revPerm)` is `rightToLeftMinValues π`.
-/
theorem image_lrMinFinset_mul_revPerm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (Equiv.Perm.lrMinFinset (π * Fin.revPerm)).image (fun i : Fin m ↦ π i.rev) =
      rightToLeftMinValues π := by
  ext x; simp only [Finset.mem_image, Equiv.Perm.mem_lrMinFinset, isLRMin_mul_revPerm_iff,
    mem_rightToLeftMinValues]
  exact ⟨by rintro ⟨j, hj, rfl⟩; simpa using hj, fun h ↦ ⟨(π⁻¹ x).rev, by simpa using h, by simp⟩⟩

/-- The right-to-left minima of any permutation form a strictly increasing subsequence. -/
theorem strictMonoOn_rightToLeftMinPositions {m : ℕ} (π : Equiv.Perm (Fin m)) :
    StrictMonoOn π (rightToLeftMinPositions π : Set (Fin m)) :=
  fun i hi _ _ hij ↦ (mem_rightToLeftMinPositions π i).mp hi _ hij

/-- MacMahon's characterization: a permutation is $321$-avoiding if and only if the elements that
are not right-to-left minima form a strictly increasing subsequence. -/
theorem is321Avoiding_iff_strictMonoOn_compl_rightToLeftMinPositions {m : ℕ}
    (π : Equiv.Perm (Fin m)) :
    Is321Avoiding π ↔ StrictMonoOn π (↑(rightToLeftMinPositions π)ᶜ : Set (Fin m)) := by
  rw [← avoids123_mul_revPerm_iff, Equiv.Perm.avoids123_iff_strictAntiOn_compl_lrMinFinset]
  have hmem : ∀ i : Fin m, i.rev ∈ (Equiv.Perm.lrMinFinset (π * Fin.revPerm) : Set (Fin m))ᶜ ↔
      i ∈ (↑(rightToLeftMinPositions π)ᶜ : Set (Fin m)) := fun i ↦ by
    simp [Equiv.Perm.mem_lrMinFinset, isLRMin_mul_revPerm_iff]
  exact ⟨fun h i hi j hj hij ↦
      by simpa using h ((hmem j).mpr hj) ((hmem i).mpr hi) (Fin.rev_lt_rev.mpr hij),
    fun h i hi j hj hij ↦ by
      simpa using h ((hmem j.rev).mp (by simpa using hj))
        ((hmem i.rev).mp (by simpa using hi)) (Fin.rev_lt_rev.mpr hij)⟩

/-! ### Inner valleys, inner peaks, and reversal-complement equidistribution -/

/-- Position $j \in \mathrm{Fin}\,m$ is an inner valley of $\pi$ if $0 < j < m - 1$ and
$\pi(j - 1) > \pi(j) < \pi(j + 1)$. -/
def IsInnerValley {m : ℕ} (π : Equiv.Perm (Fin m)) (j : Fin m) : Prop :=
  ∃ (h0 : 0 < j.val) (h1 : j.val + 1 < m), π j < π ⟨j.val - 1, by omega⟩ ∧ π j < π ⟨j.val + 1, h1⟩

instance instDecidableIsInnerValley {m : ℕ} (π : Equiv.Perm (Fin m)) (j : Fin m) :
    Decidable (IsInnerValley π j) :=
  inferInstanceAs (Decidable (∃ (h0 : 0 < j.val) (h1 : j.val + 1 < m),
    π j < π ⟨j.val - 1, by omega⟩ ∧ π j < π ⟨j.val + 1, h1⟩))

theorem isInnerValley_def {m : ℕ} (π : Equiv.Perm (Fin m)) (j : Fin m) :
    IsInnerValley π j ↔ ∃ (h0 : 0 < j.val) (h1 : j.val + 1 < m),
      π j < π ⟨j.val - 1, by omega⟩ ∧ π j < π ⟨j.val + 1, h1⟩ := Iff.rfl

/-- Finset of inner-valley positions of $\pi$. -/
def innerValleys {m : ℕ} (π : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (IsInnerValley π)

theorem innerValleys_def {m : ℕ} (π : Equiv.Perm (Fin m)) :
    innerValleys π = Finset.univ.filter (IsInnerValley π) := (rfl)

@[simp, grind =] theorem mem_innerValleys {m : ℕ} (π : Equiv.Perm (Fin m)) (j : Fin m) :
    j ∈ innerValleys π ↔ IsInnerValley π j := by simp [innerValleys]

/-- Position $j \in \mathrm{Fin}\,m$ is an inner peak of $\pi$ if $0 < j < m - 1$ and
$\pi(j - 1) < \pi(j) > \pi(j + 1)$. -/
def IsInnerPeak {m : ℕ} (π : Equiv.Perm (Fin m)) (j : Fin m) : Prop :=
  ∃ (h0 : 0 < j.val) (h1 : j.val + 1 < m), π ⟨j.val - 1, by omega⟩ < π j ∧ π ⟨j.val + 1, h1⟩ < π j

instance instDecidableIsInnerPeak {m : ℕ} (π : Equiv.Perm (Fin m)) (j : Fin m) :
    Decidable (IsInnerPeak π j) :=
  inferInstanceAs (Decidable (∃ (h0 : 0 < j.val) (h1 : j.val + 1 < m),
    π ⟨j.val - 1, by omega⟩ < π j ∧ π ⟨j.val + 1, h1⟩ < π j))

theorem isInnerPeak_def {m : ℕ} (π : Equiv.Perm (Fin m)) (j : Fin m) :
    IsInnerPeak π j ↔ ∃ (h0 : 0 < j.val) (h1 : j.val + 1 < m),
      π ⟨j.val - 1, by omega⟩ < π j ∧ π ⟨j.val + 1, h1⟩ < π j := Iff.rfl

/-- Finset of inner-peak positions of $\pi$. -/
def innerPeaks {m : ℕ} (π : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (IsInnerPeak π)

theorem innerPeaks_def {m : ℕ} (π : Equiv.Perm (Fin m)) :
    innerPeaks π = Finset.univ.filter (IsInnerPeak π) := (rfl)

@[simp, grind =] theorem mem_innerPeaks {m : ℕ} (π : Equiv.Perm (Fin m)) (j : Fin m) :
    j ∈ innerPeaks π ↔ IsInnerPeak π j := by simp [innerPeaks]

/-- In any $321$-avoiding permutation, $j$ is an inner valley iff $0 < j < m - 1$, $j$ is a
right-to-left minimum, and $j - 1$ is not a right-to-left minimum. -/
theorem Is321Avoiding.isInnerValley_iff {m : ℕ} {π : Equiv.Perm (Fin m)} (hπ : Is321Avoiding π)
    (j : Fin m) :
    IsInnerValley π j ↔ ∃ (h0 : 0 < j.val) (_ : j.val + 1 < m),
      IsRightToLeftMin π j ∧ ¬ IsRightToLeftMin π ⟨j.val - 1, by omega⟩ := by
  refine ⟨fun ⟨h0, h1, hprev, _⟩ ↦ ⟨h0, h1, fun k hjk ↦ ?_,
    fun hmin ↦ lt_asymm hprev (hmin j (Fin.lt_def.mpr (by dsimp; omega)))⟩,
    fun ⟨h0, h1, hjmin, hnprev⟩ ↦ ⟨h0, h1, ?_, hjmin ⟨j.val + 1, h1⟩
      (Fin.lt_def.mpr (by dsimp; omega))⟩⟩
  · by_contra hnk
    have hkj : π k < π j := lt_of_le_of_ne (not_lt.mp hnk) fun heq ↦ hjk.ne (π.injective heq.symm)
    exact hπ ⟨⟨j.val - 1, by omega⟩, j, k, Fin.mk_lt_mk.mpr (by omega), hjk, hkj, hprev⟩
  · by_contra hle
    have hlt : π ⟨j.val - 1, by omega⟩ < π j := lt_of_le_of_ne (not_lt.mp hle) fun heq ↦ by
      have hv := congrArg Fin.val (π.injective heq); dsimp at hv; omega
    refine hnprev fun k hk ↦ ?_
    have hk_val : j.val - 1 < k.val := Fin.lt_def.mp hk
    rcases eq_or_lt_of_le (show j.val ≤ k.val by omega) with heq | hgt
    · exact Fin.ext heq.symm ▸ hlt
    · exact hlt.trans (hjmin k (Fin.lt_def.mpr hgt))

/-- Reversal-complement involution $\pi \mapsto \mathrm{rev} \circ \pi \circ \mathrm{rev}$ on
`Equiv.Perm (Fin m)`. -/
def revCompPerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) :=
  Fin.revPerm * π * Fin.revPerm

theorem revCompPerm_def {m : ℕ} (π : Equiv.Perm (Fin m)) :
    revCompPerm π = Fin.revPerm * π * Fin.revPerm := (rfl)

@[simp] theorem revCompPerm_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    revCompPerm π i = (π i.rev).rev := (rfl)

@[simp] theorem revCompPerm_involutive {m : ℕ} (π : Equiv.Perm (Fin m)) :
    revCompPerm (revCompPerm π) = π := by ext i; simp

@[simp] theorem is321Avoiding_revCompPerm_iff {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Is321Avoiding (revCompPerm π) ↔ Is321Avoiding π := by
  rw [← avoids123_mul_revPerm_iff, ← avoids123_mul_revPerm_iff]
  have hEq : revCompPerm π * Fin.revPerm = Fin.revPerm * (π * Fin.revPerm) * Fin.revPerm := by
    ext i; simp [revCompPerm]
  rw [hEq, Equiv.Perm.avoids123_revPerm_conj_iff]

@[simp] theorem isInnerPeak_revCompPerm_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (j : Fin m) :
    IsInnerPeak (revCompPerm π) j ↔ IsInnerValley π j.rev := by
  rw [isInnerPeak_def, isInnerValley_def]; constructor
  · rintro ⟨h0, h1, hl, hr⟩; simp only [revCompPerm_apply, Fin.rev_lt_rev] at hl hr
    refine ⟨by rw [Fin.val_rev]; omega, by rw [Fin.val_rev]; omega, ?_, ?_⟩
    · convert hr using 2; ext; simp [Fin.val_rev]; omega
    · convert hl using 2; ext; simp [Fin.val_rev]; omega
  · rintro ⟨hr0, hr1, hl, hr⟩
    have h0 : 0 < j.val := by rw [Fin.val_rev] at hr1; omega
    have h1 : j.val + 1 < m := by rw [Fin.val_rev] at hr0; omega
    have hl_eq : (⟨j.val + 1, h1⟩ : Fin m).rev = ⟨j.rev.val - 1, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have hr_eq : (⟨j.val - 1, by omega⟩ : Fin m).rev = ⟨j.rev.val + 1, hr1⟩ := by
      ext; simp [Fin.val_rev]; omega
    exact ⟨h0, h1, by simp only [revCompPerm_apply, Fin.rev_lt_rev, hr_eq]; exact hr,
      by simp only [revCompPerm_apply, Fin.rev_lt_rev, hl_eq]; exact hl⟩

/-- `innerPeaks (revCompPerm π)` is the `Fin.revPerm` image of `innerValleys π`. -/
theorem innerPeaks_revCompPerm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    innerPeaks (revCompPerm π) = (innerValleys π).map Fin.revPerm.toEmbedding := by
  ext j; simp only [mem_innerPeaks, isInnerPeak_revCompPerm_iff, Finset.mem_map, mem_innerValleys,
    Equiv.coe_toEmbedding, Fin.revPerm_apply]
  exact ⟨fun h ↦ ⟨j.rev, h, Fin.rev_rev j⟩, by rintro ⟨i, hi, rfl⟩; simpa using hi⟩

@[simp] theorem card_innerPeaks_revCompPerm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (innerPeaks (revCompPerm π)).card = (innerValleys π).card := by
  rw [innerPeaks_revCompPerm, Finset.card_map]

/-- Reversal-complement induces a self-inverse bijection on $321$-avoiding permutations sending
`#innerValleys` to `#innerPeaks`. -/
def revCompAvoids321Equiv (m : ℕ) :
    {π : Equiv.Perm (Fin m) // Is321Avoiding π} ≃ {π : Equiv.Perm (Fin m) // Is321Avoiding π} where
  toFun π := ⟨revCompPerm π.1, (is321Avoiding_revCompPerm_iff π.1).mpr π.2⟩
  invFun π := ⟨revCompPerm π.1, (is321Avoiding_revCompPerm_iff π.1).mpr π.2⟩
  left_inv π := Subtype.ext (revCompPerm_involutive π.1)
  right_inv π := Subtype.ext (revCompPerm_involutive π.1)

@[simp] theorem coe_revCompAvoids321Equiv (m : ℕ)
    (π : {π : Equiv.Perm (Fin m) // Is321Avoiding π}) :
    (revCompAvoids321Equiv m π).1 = revCompPerm π.1 := (rfl)

/-! ### Disjoint union carrier `TwoRowRectFixedTotal` -/

/-- Index `(b, k)` satisfying `1 ≤ b ∧ 2 * b + k = n` for `TwoRowRectFixedTotal n`. -/
@[ext]
structure TwoRowRectIndex (n : ℕ) where
  /-- Number of columns $b$ of the $2 \times b$ rectangular diagram. -/
  b : ℕ
  /-- Number of extra entries $k$ in the set-valued tableau. -/
  k : ℕ
  /-- Minimum column condition `1 ≤ b`. -/
  one_le_b : 1 ≤ b
  /-- Total-entry constraint `2 * b + k = n`. -/
  two_mul_add : 2 * b + k = n
  deriving DecidableEq

instance TwoRowRectIndex.instFintype (n : ℕ) : Fintype (TwoRowRectIndex n) :=
  Fintype.ofEquiv {p : Fin (n + 1) × Fin (n + 1) // 1 ≤ p.1.1 ∧ 2 * p.1.1 + p.2.1 = n}
    ⟨fun p ↦ ⟨p.1.1.1, p.1.2.1, p.2.1, p.2.2⟩,
     fun p ↦ ⟨(⟨p.b, by have := p.two_mul_add; omega⟩,
                ⟨p.k, by have := p.two_mul_add; omega⟩), p.one_le_b, p.two_mul_add⟩,
     fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, _⟩ ↦ rfl,
     fun ⟨_, _, _, _⟩ ↦ rfl⟩

/-- The disjoint union $\bigsqcup_{1 \le b,\, 2b + k = n} \mathrm{SYT}^{+k}(2 \times b)$ of two-row
rectangular set-valued standard Young tableaux with $n$ total entries. -/
abbrev TwoRowRectFixedTotal (n : ℕ) : Type :=
  Σ p : TwoRowRectIndex n, SetValuedSYT (twoRowRect p.b) p.k

namespace TwoRowRectFixedTotal

/-- Number of columns $b \ge 1$ of `T : TwoRowRectFixedTotal n`. -/
abbrev numCols {n : ℕ} (T : TwoRowRectFixedTotal n) : ℕ := T.1.b
theorem numCols_def {n : ℕ} (T : TwoRowRectFixedTotal n) : T.numCols = T.1.b := (rfl)
theorem one_le_numCols {n : ℕ} (T : TwoRowRectFixedTotal n) : 1 ≤ T.numCols := T.1.one_le_b

/-- Number of extra entries $k$ of `T : TwoRowRectFixedTotal n`. -/
abbrev extraCount {n : ℕ} (T : TwoRowRectFixedTotal n) : ℕ := T.1.k
theorem extraCount_def {n : ℕ} (T : TwoRowRectFixedTotal n) : T.extraCount = T.1.k := (rfl)
theorem two_mul_numCols_add_extraCount {n : ℕ} (T : TwoRowRectFixedTotal n) :
    2 * T.numCols + T.extraCount = n := T.1.two_mul_add

/-- For $1 \le n$, `TwoRowRectFixedTotal n` is canonically equivalent to the unrestricted disjoint
union $\bigsqcup_{2b + k = n} \mathrm{SYT}^{+k}(2 \times b)$ because $\mathrm{SYT}^{+n}(2 \times 0)$
is empty. -/
def equivUnrestricted {n : ℕ} (hn : 1 ≤ n) :
    TwoRowRectFixedTotal n ≃
      Σ p : TwoRowRectUnrestrictedIndex n, SetValuedSYT (twoRowRect p.b) p.k where
  toFun T := ⟨⟨T.1.b, T.1.k, T.1.two_mul_add⟩, T.2⟩
  invFun T :=
    have hb : 1 ≤ T.1.b := by
      by_contra hnb
      rcases T with ⟨⟨b, k, hbk⟩, S⟩
      change ¬ 1 ≤ b at hnb; change 2 * b + k = n at hbk
      obtain rfl : b = 0 := by omega
      have hk : 0 < k := by omega
      exact (SetValuedSYT.isEmpty_twoRowRect_zero hk).false S
    ⟨⟨T.1.b, T.1.k, hb, T.1.two_mul_add⟩, T.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end TwoRowRectFixedTotal


/-! ### Bijection to Dyck paths, Catalan count, and Example 2 -/

/-- Right-multiplication by `Fin.revPerm` bijects $321$-avoiding permutations onto $123$-avoiding
permutations of `Fin m`. -/
def avoids321EquivAvoids123 (m : ℕ) :
    {π : Equiv.Perm (Fin m) // Is321Avoiding π} ≃ {w : Equiv.Perm (Fin m) // w.Avoids123} where
  toFun π := ⟨π.1 * Fin.revPerm, (avoids123_mul_revPerm_iff π.1).mpr π.2⟩
  invFun w := ⟨w.1 * Fin.revPerm, (avoids123_mul_revPerm_iff (w.1 * Fin.revPerm)).mp
    (by rw [mul_assoc, show Fin.revPerm * Fin.revPerm = (1 : Equiv.Perm (Fin m)) by ext; simp,
      mul_one]; exact w.2)⟩
  left_inv π := Subtype.ext (by ext i; simp)
  right_inv w := Subtype.ext (by ext i; simp)

@[simp] theorem avoids321EquivAvoids123_apply (m : ℕ)
    (π : {π : Equiv.Perm (Fin m) // Is321Avoiding π}) :
    (avoids321EquivAvoids123 m π).1 = π.1 * Fin.revPerm := (rfl)

/-- Bijection from $321$-avoiding permutations of `Fin m` to Dyck words of semilength $m$. -/
def avoids321DyckWordEquiv (m : ℕ) :
    {π : Equiv.Perm (Fin m) // Is321Avoiding π} ≃ {p : DyckWord // p.semilength = m} :=
  (avoids321EquivAvoids123 m).trans (Equiv.Perm.krattenthalerDyckWordEquiv m)

@[simp] theorem avoids321DyckWordEquiv_apply (m : ℕ)
    (π : {π : Equiv.Perm (Fin m) // Is321Avoiding π}) :
    avoids321DyckWordEquiv m π = Equiv.Perm.krattenthalerDyckWord (π.1 * Fin.revPerm) := by
  simp [avoids321DyckWordEquiv, avoids321EquivAvoids123]

/-- `avoids321DyckWordEquiv` maps right-to-left minima of $\pi$ to peaks of the Dyck word. -/
theorem card_peakFinset_avoids321DyckWordEquiv (m : ℕ)
    (π : {π : Equiv.Perm (Fin m) // Is321Avoiding π}) :
    ((avoids321DyckWordEquiv m π).1.peakFinset).card = (rightToLeftMinValues π.1).card := by
  rw [avoids321DyckWordEquiv_apply, ← Fintype.card_coe,
    ← Fintype.card_congr (Equiv.Perm.krattenthalerPeakEquiv (π.1 * Fin.revPerm)),
    Fintype.card_coe, lrMinFinset_mul_revPerm, Finset.card_map, card_rightToLeftMinValues]

/-- The number of $321$-avoiding permutations of `Fin m` is `catalan m`. -/
theorem card_is321Avoiding_eq_catalan (m : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin m) // Is321Avoiding π} = catalan m := by
  rw [Fintype.card_congr (avoids321DyckWordEquiv m), DyckWord.card_dyckWord_semilength_eq_catalan]

/-- Worked $321$-avoiding permutation $3\ 5\ 1\ 2\ 7\ 8\ 4\ 10\ 11\ 6\ 9$ (`Fin 11`). -/
def example2Perm : Equiv.Perm (Fin 11) where
  toFun := ![2, 4, 0, 1, 6, 7, 3, 9, 10, 5, 8]
  invFun := ![2, 3, 0, 6, 1, 9, 4, 5, 10, 7, 8]
  left_inv := by decide
  right_inv := by decide

@[simp] theorem example2Perm_apply (i : Fin 11) :
    example2Perm i = ![2, 4, 0, 1, 6, 7, 3, 9, 10, 5, 8] i := (rfl)

theorem is321Avoiding_example2Perm :
    Is321Avoiding example2Perm ∧ rightToLeftMinValues example2Perm = {0, 1, 3, 5, 8} ∧
      innerValleys example2Perm = {2, 6, 9} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [is321Avoiding_def]; simp only [example2Perm_apply]; decide
  · ext x; rw [mem_rightToLeftMinValues, isRightToLeftMin_def]
    have hinv : ∀ y : Fin 11,
        example2Perm⁻¹ y = ![2, 3, 0, 6, 1, 9, 4, 5, 10, 7, 8] y := fun _ ↦ rfl
    simp only [hinv, example2Perm_apply]; fin_cases x <;> decide
  · ext x; rw [mem_innerValleys, isInnerValley_def]
    simp only [example2Perm_apply]; fin_cases x <;> decide


end Papers.arxiv_2410_04860
