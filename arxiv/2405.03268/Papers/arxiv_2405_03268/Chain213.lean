module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin D. P. Zhou, Yongchun Zang, "On the
   enumeration of permutations avoiding chains of patterns", arXiv:2405.03268 (v1),
   https://arxiv.org/abs/2405.03268v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03268.Defs
public import PaperLib.Order.Monotone.UnimodalSequence

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum

/-!
# Enumeration of Permutations Avoiding the Chain `(213, 312 : 213̄)`

Unimodal structure of permutations avoiding `213` and `312`, boundary minimum decomposition into
`Q1Finset` and `Q2Finset`, direct-sum characterization of `Q1Finset`, peak-localization of
consecutive `213` occurrences in squares of unimodal permutations, explicit structural
classification and subset bijection for `Q2Finset`, and the closed-form enumeration
`|S_n(213, 312 : 213̄)| = 2 ^ (n - 2) + n - 1` for `2 ≤ n` under standard Lean axioms.

## Main declarations

- `eq_symm_max_of_isModeOfFin`, `isModeOfFin_perm_iff_strict`,
  `avoidsPattern_perm213_and_perm312_iff_isUnimodalFin`,
  `avoidsPattern_perm213_and_perm312_iff_exists_peak`,
  `first_eq_zero_or_last_eq_zero_of_isUnimodalFin`: unimodality of `S_n(213, 312)`, uniqueness of
  the peak at the maximum entry, and the boundary minimum dichotomy (`π(0) = 0` or `π(n - 1) = 0`).
- `Q1Finset`, `Q2Finset`, `disjoint_Q1Finset_Q2Finset`, `chain213And312ToConsec213_eq_union_Q`,
  `card_chain213And312ToConsec213_eq_add_Q`: disjoint partition of `S_n(213, 312 : 213̄)` for
  `2 ≤ n` according to whether `π` starts or ends with the minimum element.
- `mem_Q1Finset_iff`, `q1Equiv`, `card_Q1Finset`: direct-sum bijection `Q_n^1 ≃ S_{n-1}(213, 312 :
  213̄)` via `σ ↦ 1 ⊕ σ` for `3 ≤ n`.
- `apply_succ_eq_max_of_hasConsecutivePatternAt_sq_perm213`,
  `eq_max_of_hasConsecutivePatternAt_sq_perm213`: any consecutive `213` occurrence in `π ^ 2` for
  unimodal `π` must be centered at the index of the maximum element.
- `shiftCyclePerm`, `val_shiftCyclePerm_sq`, `IsSigmaTopTwoTauOne`, `mem_Q2Finset_iff`,
  `Q2Finset_eq`: structural classification of `Q_n^2` as `23⋯n1` together with permutations of the
  form `σ n (n - 1) τ 1` (`σ` strictly increasing, `τ` strictly decreasing).
- `sigmaTopTwoTauOneEquiv`, `card_isSigmaTopTwoTauOne_eq_sum_choose`, `card_isSigmaTopTwoTauOne`,
  `card_Q2Finset`, `card_chain213And312ToConsec213_rec`, `card_chain213And312ToConsec213`,
  `natCast_card_chain213And312ToConsec213`: explicit subset bijection with `Finset (Fin (n - 3))`,
  binomial-sum and power-of-two counts, linear nonhomogeneous recurrence, and main closed-form
  enumeration theorem, supplemented by concrete checks at `n = 3` and `n = 4`.

## Source correspondence

Corresponds to Conjecture 1.2 and Section 3 of `main.tex`
(`arXiv:2405.03268v1`):
- Section 3 preliminaries (lines 434–446, 584):
  `avoidsPattern_perm213_and_perm312_iff_isUnimodalFin`,
  `avoidsPattern_perm213_and_perm312_iff_exists_peak`,
  `first_eq_zero_or_last_eq_zero_of_isUnimodalFin`, `Q1Finset`, `Q2Finset`,
  `disjoint_Q1Finset_Q2Finset`, `chain213And312ToConsec213_eq_union_Q`,
  `card_chain213And312ToConsec213_eq_add_Q`.
-  (lines 451–481, 585): `mem_Q1Finset_iff`, `q1Equiv`, `card_Q1Finset`.
-  (lines 488–514): `apply_succ_eq_max_of_hasConsecutivePatternAt_sq_perm213`,
  `eq_max_of_hasConsecutivePatternAt_sq_perm213`.
-  (lines 522–578): `shiftCyclePerm`, `val_shiftCyclePerm`,
  `val_shiftCyclePerm_sq`, `IsSigmaTopTwoTauOne`, `mem_Q2Finset_iff`, `Q2Finset_eq`.
-  and its proof (lines 159–161, 581–601): `sigmaTopTwoTauOneEquiv`,
  `card_isSigmaTopTwoTauOne_eq_sum_choose`, `card_isSigmaTopTwoTauOne`,
  `not_isSigmaTopTwoTauOne_shiftCyclePerm`, `card_Q2Finset`,
  `card_chain213And312ToConsec213_two`, `card_chain213And312ToConsec213_rec`,
  `card_chain213And312ToConsec213`, `natCast_card_chain213And312ToConsec213`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_03268

/-! ### 1. Unimodal characterization of `S_n(213, 312)` and boundary minimum dichotomy -/

section UnimodalCharacterization

/-- Strict peak characterization of `IsModeOfFin` for permutations: because a permutation is
injective, `k` is a mode of `π` if and only if `π` is strictly increasing up to `k` and strictly
decreasing from `k` onwards. -/
theorem isModeOfFin_perm_iff_strict {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) :
    IsModeOfFin π k ↔
      (∀ i j : Fin n, i < j → j ≤ k → π i < π j) ∧
        (∀ i j : Fin n, k ≤ i → i < j → π j < π i) := by
  rw [isModeOfFin_iff]
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨fun i j hij hjk ↦ lt_of_le_of_ne (hl i j hij.le hjk)
      (fun h ↦ hij.ne (π.injective h)),
    fun i j hki hij ↦ lt_of_le_of_ne (hr i j hki hij.le)
      (fun h ↦ hij.ne' (π.injective h))⟩,
    fun ⟨hl, hr⟩ ↦ ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hl i j hlt hjk).le
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (hr i j hki hlt).le

/-- For `1 ≤ n`, the unique mode of a unimodal permutation `π : Equiv.Perm (Fin n)` is the index
`π.symm ⟨n - 1, _⟩` attaining the maximum value `n - 1`. -/
theorem eq_symm_max_of_isModeOfFin {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)} {k : Fin n}
    (hk : IsModeOfFin π k) : k = π.symm ⟨n - 1, by omega⟩ := by
  have hle := hk.le_mode (π.symm ⟨n - 1, by omega⟩)
  rw [Equiv.apply_symm_apply, Fin.le_def] at hle
  have hlt := (π k).isLt
  have hmax : π k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp at hle ⊢; omega)
  exact ((Equiv.symm_apply_eq π).mpr hmax.symm).symm

/-- Every unimodal permutation on `Fin n` avoids both `213` and `312`. -/
theorem avoidsPattern_perm213_and_perm312_of_isUnimodalFin {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : IsUnimodalFin π) :
    π.AvoidsPattern PatternPerm.perm213 ∧ π.AvoidsPattern PatternPerm.perm312 := by
  obtain ⟨k, hk⟩ := isUnimodalFin_iff.mp h
  obtain ⟨hl, hr⟩ := (isModeOfFin_perm_iff_strict π k).mp hk
  refine ⟨(Equiv.Perm.avoidsPattern_perm213_iff π).mpr fun i j l hij hjl ⟨hji, hil⟩ ↦ ?_,
    (Equiv.Perm.avoidsPattern_perm312_iff π).mpr fun i j l hij hjl ⟨hjl_val, hli⟩ ↦ ?_⟩
  · rcases le_or_gt j k with hjk | hkj
    · exact lt_asymm (hl i j hij hjk) hji
    · exact lt_asymm (hr j l hkj.le hjl) (hji.trans hil)
  · rcases le_or_gt j k with hjk | hkj
    · exact lt_asymm (hl i j hij hjk) (hjl_val.trans hli)
    · exact lt_asymm (hr j l hkj.le hjl) hjl_val

/-- For `1 ≤ n`, if `π : Equiv.Perm (Fin n)` avoids both `213` and `312`, then the index
`π.symm ⟨n - 1, _⟩` of the maximum element is a mode of `π`. -/
theorem isModeOfFin_symm_max_of_avoidsPattern_perm213_and_perm312 {n : ℕ} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n)} (h213 : π.AvoidsPattern PatternPerm.perm213)
    (h312 : π.AvoidsPattern PatternPerm.perm312) :
    IsModeOfFin π (π.symm ⟨n - 1, by omega⟩) := by
  let k : Fin n := π.symm ⟨n - 1, by omega⟩
  have hk_max : π k = ⟨n - 1, by omega⟩ := Equiv.apply_symm_apply π ⟨n - 1, by omega⟩
  have hlt_max : ∀ x : Fin n, x ≠ k → π x < π k := fun x hx ↦ by
    have hne : π x ≠ π k := fun h ↦ hx (π.injective h)
    have hlt := (π x).isLt
    rw [Fin.lt_def, hk_max]
    have hval : (π x).val ≠ n - 1 := fun hv ↦ hne (Fin.ext (by rw [hk_max]; exact hv))
    dsimp; omega
  rw [isModeOfFin_perm_iff_strict]
  refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
  · rcases eq_or_lt_of_le hjk with rfl | hjk'
    · exact hlt_max i hij.ne
    · by_contra hni
      have hji : π j < π i := lt_of_le_of_ne (le_of_not_gt hni) (fun h ↦ hij.ne' (π.injective h))
      exact (Equiv.Perm.avoidsPattern_perm213_iff π).mp h213 i j k hij hjk'
        ⟨hji, hlt_max i (hij.trans hjk').ne⟩
  · rcases eq_or_lt_of_le hki with rfl | hki'
    · exact hlt_max j hij.ne'
    · by_contra hni
      have hij_v : π i < π j := lt_of_le_of_ne (le_of_not_gt hni) (fun h ↦ hij.ne (π.injective h))
      exact (Equiv.Perm.avoidsPattern_perm312_iff π).mp h312 k i j hki' hij
        ⟨hij_v, hlt_max j (hki'.trans hij).ne'⟩

/-- For `1 ≤ n`, a permutation `π : Equiv.Perm (Fin n)` avoids both `213` and `312` if and only if
`π` is unimodal. -/
theorem avoidsPattern_perm213_and_perm312_iff_isUnimodalFin {n : ℕ} (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    (π.AvoidsPattern PatternPerm.perm213 ∧ π.AvoidsPattern PatternPerm.perm312) ↔
      IsUnimodalFin π :=
  ⟨fun ⟨h213, h312⟩ ↦ isUnimodalFin_iff.mpr
    ⟨π.symm ⟨n - 1, by omega⟩,
      isModeOfFin_symm_max_of_avoidsPattern_perm213_and_perm312 hn h213 h312⟩,
    avoidsPattern_perm213_and_perm312_of_isUnimodalFin⟩

/-- Strict peak-index characterization of `S_n(213, 312)` for `1 ≤ n`: `π` avoids `213` and `312`
if and only if there exists a peak index `k` up to which `π` is strictly increasing and from which
`π` is strictly decreasing. -/
theorem avoidsPattern_perm213_and_perm312_iff_exists_peak {n : ℕ} (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    (π.AvoidsPattern PatternPerm.perm213 ∧ π.AvoidsPattern PatternPerm.perm312) ↔
      ∃ k : Fin n, (∀ i j : Fin n, i < j → j ≤ k → π i < π j) ∧
        (∀ i j : Fin n, k ≤ i → i < j → π j < π i) := by
  rw [avoidsPattern_perm213_and_perm312_iff_isUnimodalFin hn π, isUnimodalFin_iff]
  exact exists_congr fun k ↦ isModeOfFin_perm_iff_strict π k

/-- Every unimodal permutation on `Fin n` (`1 ≤ n`) attains the minimum value `0` at either the
first index `0` or the last index `n - 1`. -/
theorem first_eq_zero_or_last_eq_zero_of_isUnimodalFin {n : ℕ} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin n)} (h : IsUnimodalFin π) :
    π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∨ π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  obtain ⟨k, hk⟩ := isUnimodalFin_iff.mp h
  let i₀ : Fin n := π.symm ⟨0, by omega⟩
  have hi₀ : π i₀ = ⟨0, by omega⟩ := Equiv.apply_symm_apply π ⟨0, by omega⟩
  rcases le_total i₀ k with hik | hki
  · have hle := hk.mono_left (Fin.le_def.mpr (Nat.zero_le i₀.val) : ⟨0, by omega⟩ ≤ i₀) hik
    rw [hi₀, Fin.le_def] at hle
    exact Or.inl (Fin.ext (by dsimp at hle ⊢; omega))
  · have hilast : i₀ ≤ ⟨n - 1, by omega⟩ := Fin.le_def.mpr (by have := i₀.isLt; dsimp; omega)
    have hle := hk.anti_right hki hilast
    rw [hi₀, Fin.le_def] at hle
    exact Or.inr (Fin.ext (by dsimp at hle ⊢; omega))

private theorem add_sub_le_of_isModeOfFin_left {n : ℕ} {π : Equiv.Perm (Fin n)} {k : Fin n}
    (hk : IsModeOfFin π k) {a b : Fin n} (hab : a ≤ b) (hbk : b ≤ k) :
    (π a).val + (b.val - a.val) ≤ (π b).val := by
  obtain ⟨hl, _⟩ := (isModeOfFin_perm_iff_strict π k).mp hk
  obtain ⟨av, ha⟩ := a; obtain ⟨bv, hb⟩ := b
  have habv : av ≤ bv := Fin.le_def.mp hab; clear hab
  change (π ⟨av, ha⟩).val + (bv - av) ≤ (π ⟨bv, hb⟩).val
  induction bv, habv using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm_lt : m < n := Nat.lt_of_succ_lt hb
    have hmk : (⟨m, hm_lt⟩ : Fin n) < ⟨m + 1, hb⟩ := Fin.lt_def.mpr (Nat.lt_succ_self m)
    have hstep : (π ⟨m, hm_lt⟩).val < (π ⟨m + 1, hb⟩).val := hl ⟨m, hm_lt⟩ ⟨m + 1, hb⟩ hmk hbk
    have hprev := ih hm_lt (hmk.le.trans hbk)
    omega

private theorem add_one_le_val_of_isModeOfFin_of_last_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {π : Equiv.Perm (Fin n)} {k : Fin n} (hk : IsModeOfFin π k)
    (hlast : π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩) {i : Fin n} (hik : i ≤ k) :
    i.val + 1 ≤ (π i).val := by
  have h0pos : 1 ≤ (π ⟨0, by omega⟩).val := by
    have hne : π ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := fun h ↦ by
      have heq := π.injective (h.trans hlast.symm)
      have hv := congrArg Fin.val heq; dsimp at hv; omega
    have : (π ⟨0, by omega⟩).val ≠ 0 := fun hv ↦ hne (Fin.ext hv)
    omega
  have hdiff := add_sub_le_of_isModeOfFin_left hk
    (Fin.le_def.mpr (Nat.zero_le i.val) : ⟨0, by omega⟩ ≤ i) hik
  dsimp only at hdiff; omega

end UnimodalCharacterization

/-! ### 2. Partition into `Q1Finset` and `Q2Finset` -/

section PartitionQ1Q2

/-- The subset `Q_n^1` of `S_n(213, 312 : 213̄)` consisting of permutations starting with `0`. -/
def Q1Finset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (chain213And312ToConsec213 n).filter fun π ↦ ∃ hn : 1 ≤ n, π ⟨0, by omega⟩ = ⟨0, by omega⟩

theorem Q1Finset_def (n : ℕ) :
    Q1Finset n = (chain213And312ToConsec213 n).filter
      fun π ↦ ∃ hn : 1 ≤ n, π ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl

/-- The subset `Q_n^2` of `S_n(213, 312 : 213̄)` consisting of permutations ending with `0`. -/
def Q2Finset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (chain213And312ToConsec213 n).filter fun π ↦ ∃ hn : 1 ≤ n, π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩

theorem Q2Finset_def (n : ℕ) :
    Q2Finset n = (chain213And312ToConsec213 n).filter
      fun π ↦ ∃ hn : 1 ≤ n, π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := rfl

/-- Membership in `Q1Finset n` for `1 ≤ n`. -/
@[simp, grind =] theorem mem_Q1Finset {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)} :
    π ∈ Q1Finset n ↔
      π ∈ chain213And312ToConsec213 n ∧ π ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  simp only [Q1Finset_def, Finset.mem_filter]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hn, h2⟩⟩

/-- Membership in `Q2Finset n` for `1 ≤ n`. -/
@[simp, grind =] theorem mem_Q2Finset {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)} :
    π ∈ Q2Finset n ↔
      π ∈ chain213And312ToConsec213 n ∧ π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  simp only [Q2Finset_def, Finset.mem_filter]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hn, h2⟩⟩

/-- For `2 ≤ n`, `Q1Finset n` and `Q2Finset n` are disjoint. -/
theorem disjoint_Q1Finset_Q2Finset {n : ℕ} (hn : 2 ≤ n) :
    Disjoint (Q1Finset n) (Q2Finset n) := by
  rw [Finset.disjoint_left]
  intro π h1 h2
  rw [mem_Q1Finset (by omega)] at h1; rw [mem_Q2Finset (by omega)] at h2
  have heq : (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := π.injective (h1.2.trans h2.2.symm)
  have hval := congrArg Fin.val heq; dsimp at hval; omega

/-- For `2 ≤ n`, `chain213And312ToConsec213 n` decomposes as `Q1Finset n ∪ Q2Finset n`. -/
theorem chain213And312ToConsec213_eq_union_Q {n : ℕ} (hn : 2 ≤ n) :
    chain213And312ToConsec213 n = Q1Finset n ∪ Q2Finset n := by
  ext π
  rw [Finset.mem_union, mem_Q1Finset (by omega), mem_Q2Finset (by omega)]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  obtain ⟨h213, h312, _⟩ := mem_chain213And312ToConsec213.mp h
  have huni := (avoidsPattern_perm213_and_perm312_iff_isUnimodalFin (by omega) π).mp ⟨h213, h312⟩
  rcases first_eq_zero_or_last_eq_zero_of_isUnimodalFin (by omega) huni with h0 | hn1
  · exact Or.inl ⟨h, h0⟩
  · exact Or.inr ⟨h, hn1⟩

/-- For `2 ≤ n`, `|S_n(213, 312 : 213̄)| = |Q_n^1| + |Q_n^2|`. -/
theorem card_chain213And312ToConsec213_eq_add_Q {n : ℕ} (hn : 2 ≤ n) :
    (chain213And312ToConsec213 n).card = (Q1Finset n).card + (Q2Finset n).card := by
  rw [chain213And312ToConsec213_eq_union_Q hn,
    Finset.card_union_of_disjoint (disjoint_Q1Finset_Q2Finset hn)]

end PartitionQ1Q2

/-! ### 3. Direct-sum characterization of `Q1Finset` -/

section DirectSumQ1

/-- Prepending a fixed minimum `1 ⊕ σ` preserves avoidance of `(213, 312 : 213̄)`. -/
theorem one_permDirectSumCast_mem_chain213And312ToConsec213_iff {m n : ℕ} (hm : 1 + m = n)
    (σ : Equiv.Perm (Fin m)) :
    permDirectSumCast hm (1 : Equiv.Perm (Fin 1)) σ ∈ chain213And312ToConsec213 n ↔
      σ ∈ chain213And312ToConsec213 m := by
  rw [mem_chain213And312ToConsec213, mem_chain213And312ToConsec213,
    avoidsPattern_perm213_one_permDirectSumCast_iff hm σ,
    avoidsPattern_perm312_one_permDirectSumCast_iff hm σ,
    permDirectSumCast_sq hm (1 : Equiv.Perm (Fin 1)) σ, one_pow,
    avoidsConsecutive_perm213_one_permDirectSumCast_iff hm (σ ^ 2)]

private theorem one_permDirectSumCast_apply_zero {m n : ℕ} (hm : 1 + m = n)
    (σ : Equiv.Perm (Fin m)) :
    permDirectSumCast hm (1 : Equiv.Perm (Fin 1)) σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [val_permDirectSumCast_lt hm (1 : Equiv.Perm (Fin 1)) σ (by simp)]; rfl

/-- For `3 ≤ n`, `π ∈ Q1Finset n` if and only if `π = 1 ⊕ σ` for some
`σ ∈ chain213And312ToConsec213 (n - 1)`. -/
theorem mem_Q1Finset_iff {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    π ∈ Q1Finset n ↔
      ∃ σ ∈ chain213And312ToConsec213 (n - 1),
        π = permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) σ := by
  have hm : 1 + (n - 1) = n := by omega
  rw [mem_Q1Finset (by omega)]
  constructor
  · rintro ⟨hmem, h0⟩
    obtain ⟨σ, rfl⟩ := exists_eq_one_permDirectSumCast hm π h0
    exact ⟨σ, (one_permDirectSumCast_mem_chain213And312ToConsec213_iff hm σ).mp hmem, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨(one_permDirectSumCast_mem_chain213And312ToConsec213_iff hm σ).mpr hσ,
      one_permDirectSumCast_apply_zero hm σ⟩

/-- Unique direct-sum summand `σ` for any element of `Q1Finset n` (`3 ≤ n`). -/
theorem existsUnique_one_permDirectSumCast_of_mem_Q1Finset {n : ℕ} (hn : 3 ≤ n)
    (π : Q1Finset n) :
    ∃! σ : Equiv.Perm (Fin (n - 1)),
      π.val = permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) σ := by
  obtain ⟨σ, _, hπ⟩ := (mem_Q1Finset_iff hn π.val).mp π.property
  exact ⟨σ, hπ, fun τ hτ ↦ permDirectSumCast_injective_right (by omega : 1 + (n - 1) = n)
    (1 : Equiv.Perm (Fin 1)) (hτ.symm.trans hπ)⟩

/-- Explicit equivalence `Q1Finset n ≃ chain213And312ToConsec213 (n - 1)` (`3 ≤ n`) induced by
`σ ↦ 1 ⊕ σ`. -/
def q1Equiv {n : ℕ} (hn : 3 ≤ n) :
    Q1Finset n ≃ chain213And312ToConsec213 (n - 1) where
  toFun π :=
    let σ := Fintype.choose
      (fun τ : Equiv.Perm (Fin (n - 1)) ↦
        π.val = permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) τ)
      (existsUnique_one_permDirectSumCast_of_mem_Q1Finset hn π)
    ⟨σ, by
      have hspec : π.val = permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) σ :=
        Fintype.choose_spec
          (fun τ : Equiv.Perm (Fin (n - 1)) ↦
            π.val = permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) τ)
          (existsUnique_one_permDirectSumCast_of_mem_Q1Finset hn π)
      have hmem := ((mem_Q1Finset (by omega)).mp π.property).1
      rw [hspec] at hmem
      exact (one_permDirectSumCast_mem_chain213And312ToConsec213_iff (by omega) σ).mp hmem⟩
  invFun σ :=
    ⟨permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) σ.val,
      (mem_Q1Finset_iff hn _).mpr ⟨σ.val, σ.property, rfl⟩⟩
  left_inv π := Subtype.ext <| (Fintype.choose_spec
    (fun τ : Equiv.Perm (Fin (n - 1)) ↦
      π.val = permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) τ)
    (existsUnique_one_permDirectSumCast_of_mem_Q1Finset hn π)).symm
  right_inv σ := Subtype.ext <| permDirectSumCast_injective_right
    (by omega : 1 + (n - 1) = n) (1 : Equiv.Perm (Fin 1))
    (Fintype.choose_spec
      (fun τ : Equiv.Perm (Fin (n - 1)) ↦
        permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) σ.val =
          permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) τ)
      (existsUnique_one_permDirectSumCast_of_mem_Q1Finset hn
        ⟨permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) σ.val,
          (mem_Q1Finset_iff hn _).mpr ⟨σ.val, σ.property, rfl⟩⟩)).symm

/-- Inverse evaluation of `q1Equiv hn` via direct sum `1 ⊕ _`. -/
@[simp, grind =] theorem coe_q1Equiv_symm_apply {n : ℕ} (hn : 3 ≤ n)
    (σ : chain213And312ToConsec213 (n - 1)) :
    ((q1Equiv hn).symm σ : Equiv.Perm (Fin n)) =
      permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) σ.val := rfl

/-- Reconstructing `π ∈ Q1Finset n` from `q1Equiv hn π` via `1 ⊕ _`. -/
@[simp, grind =] theorem permDirectSumCast_q1Equiv_apply {n : ℕ} (hn : 3 ≤ n)
    (π : Q1Finset n) :
    permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) (q1Equiv hn π).val = π.val := by
  simpa only [coe_q1Equiv_symm_apply] using
    congrArg Subtype.val ((q1Equiv hn).symm_apply_apply π)

/-- Forward evaluation of `q1Equiv hn` on a direct sum `1 ⊕ σ`. -/
@[simp, grind =] theorem coe_q1Equiv_permDirectSumCast {n : ℕ} (hn : 3 ≤ n)
    (σ : Equiv.Perm (Fin (n - 1)))
    (hπ : permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) σ ∈ Q1Finset n) :
    (q1Equiv hn ⟨permDirectSumCast (by omega) (1 : Equiv.Perm (Fin 1)) σ, hπ⟩ :
      Equiv.Perm (Fin (n - 1))) = σ := by
  have hσ : σ ∈ chain213And312ToConsec213 (n - 1) := by
    obtain ⟨τ, hτ, heq⟩ := (mem_Q1Finset_iff hn _).mp hπ
    exact (permDirectSumCast_injective_right (by omega : 1 + (n - 1) = n)
      (1 : Equiv.Perm (Fin 1)) heq) ▸ hτ
  exact congrArg Subtype.val ((q1Equiv hn).apply_symm_apply ⟨σ, hσ⟩)

/-- For `3 ≤ n`, `|Q_n^1| = |S_{n-1}(213, 312 : 213̄)|`. -/
theorem card_Q1Finset {n : ℕ} (hn : 3 ≤ n) :
    (Q1Finset n).card = (chain213And312ToConsec213 (n - 1)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (q1Equiv hn)

end DirectSumQ1

/-! ### 4. Peak localization of consecutive `213` occurrences in `π ^ 2` -/

section PeakLocalization

/-- Window-start form of peak localization: if `π` avoids `213` and `312` (`3 ≤ n`) and `π ^ 2`
has a consecutive `213` occurrence starting at index `m`, then `π(m + 1) = n - 1`. -/
theorem apply_succ_eq_max_of_hasConsecutivePatternAt_sq_perm213 {n : ℕ} (hn : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} (h213 : π.AvoidsPattern PatternPerm.perm213)
    (h312 : π.AvoidsPattern PatternPerm.perm312) {m : ℕ}
    (hocc : (π ^ 2).HasConsecutivePatternAt PatternPerm.perm213.perm m) :
    π ⟨m + 1, by have := (hasConsecutivePatternAt_perm213_iff (π ^ 2) m).mp hocc |>.1; omega⟩ =
      ⟨n - 1, by omega⟩ := by
  obtain ⟨hm, h10, h02⟩ := (hasConsecutivePatternAt_perm213_iff (π ^ 2) m).mp hocc
  let i₀ : Fin n := ⟨m, by omega⟩
  let i₁ : Fin n := ⟨m + 1, by omega⟩
  let i₂ : Fin n := ⟨m + 2, by omega⟩
  have hsq10 : π (π i₁) < π (π i₀) := by simpa only [sq, Equiv.Perm.mul_apply] using h10
  have hsq02 : π (π i₀) < π (π i₂) := by simpa only [sq, Equiv.Perm.mul_apply] using h02
  let k : Fin n := π.symm ⟨n - 1, by omega⟩
  have hk_mode := isModeOfFin_symm_max_of_avoidsPattern_perm213_and_perm312 (by omega) h213 h312
  obtain ⟨hl, hr⟩ := (isModeOfFin_perm_iff_strict π k).mp hk_mode
  by_cases hi₁k : i₁ = k
  · change π i₁ = ⟨n - 1, by omega⟩
    rw [hi₁k]; exact Equiv.apply_symm_apply π ⟨n - 1, by omega⟩
  · exfalso
    have hi₀₁ : i₀ < i₁ := Fin.lt_def.mpr (by dsimp [i₀, i₁]; omega)
    have hi₁₂ : i₁ < i₂ := Fin.lt_def.mpr (by dsimp [i₁, i₂]; omega)
    rcases lt_or_gt_of_ne hi₁k with hlt | hgt
    · have hi₂k : i₂ ≤ k :=
        Fin.le_def.mpr (by have : i₁.val < k.val := hlt; dsimp [i₁, i₂] at *; omega)
      exact (Equiv.Perm.avoidsPattern_perm213_iff π).mp h213 (π i₀) (π i₁) (π i₂)
        (hl i₀ i₁ hi₀₁ hlt.le) (hl i₁ i₂ hi₁₂ hi₂k) ⟨hsq10, hsq02⟩
    · have hki₀ : k ≤ i₀ :=
        Fin.le_def.mpr (by have : k.val < i₁.val := hgt; dsimp [i₀, i₁] at *; omega)
      exact (Equiv.Perm.avoidsPattern_perm312_iff π).mp h312 (π i₂) (π i₁) (π i₀)
        (hr i₁ i₂ hgt.le hi₁₂) (hr i₀ i₁ hki₀ hi₀₁) ⟨hsq10, hsq02⟩

/-- Center-index form of peak localization: if `π` avoids `213` and `312` (`3 ≤ n`), `1 ≤ i.val`,
and `π ^ 2` has a consecutive `213` occurrence at `(i - 1, i, i + 1)`, then `π i = n - 1`. -/
theorem eq_max_of_hasConsecutivePatternAt_sq_perm213 {n : ℕ} (hn : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} (h213 : π.AvoidsPattern PatternPerm.perm213)
    (h312 : π.AvoidsPattern PatternPerm.perm312) {i : Fin n} (hi : 1 ≤ i.val)
    (hocc : (π ^ 2).HasConsecutivePatternAt PatternPerm.perm213.perm (i.val - 1)) :
    π i = ⟨n - 1, by omega⟩ := by
  have heq := apply_succ_eq_max_of_hasConsecutivePatternAt_sq_perm213 hn h213 h312 hocc
  have hidx : (⟨i.val - 1 + 1,
      by have := (hasConsecutivePatternAt_perm213_iff (π ^ 2) (i.val - 1)).mp hocc |>.1; omega⟩ :
        Fin n) = i := Fin.ext (by dsimp; omega)
  rwa [hidx] at heq

end PeakLocalization

/-! ### 5. Structural characterization of `Q2Finset` -/

section CharacterizationQ2

/-- The cyclic left-shift permutation `23⋯n1` on `Fin n`, sending `i` to `i + 1` for `i + 1 < n`
and `n - 1` to `0`. -/
def shiftCyclePerm (n : ℕ) : Equiv.Perm (Fin n) :=
  let toF (i : Fin n) : Fin n :=
    if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  let invF (j : Fin n) : Fin n :=
    if j.val = 0 then ⟨n - 1, by have := j.isLt; omega⟩ else ⟨j.val - 1, by have := j.isLt; omega⟩
  { toFun := toF
    invFun := invF
    left_inv := fun i ↦ by
      have hilt := i.isLt
      dsimp only [toF]
      split_ifs with h1
      · apply Fin.ext; dsimp only [invF]; rw [ite_eq_right (by omega)]; dsimp only; omega
      · apply Fin.ext; dsimp only [invF]; rw [ite_eq_left rfl]; dsimp only; omega
    right_inv := fun j ↦ by
      have hjlt := j.isLt
      dsimp only [invF]
      split_ifs with hj
      · apply Fin.ext; dsimp only [toF]; rw [dite_eq_right (by omega)]; exact hj.symm
      · apply Fin.ext; dsimp only [toF]; rw [dite_eq_left (by omega)]; dsimp only; omega }

theorem shiftCyclePerm_def (n : ℕ) :
    shiftCyclePerm n =
      { toFun := fun i ↦
          if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩
        invFun := fun j ↦ if j.val = 0 then ⟨n - 1, by have := j.isLt; omega⟩
          else ⟨j.val - 1, by have := j.isLt; omega⟩
        left_inv := (shiftCyclePerm n).left_inv
        right_inv := (shiftCyclePerm n).right_inv } := rfl

/-- Pointwise value formula for `shiftCyclePerm n`. -/
@[simp, grind =] theorem val_shiftCyclePerm (n : ℕ) (i : Fin n) :
    (shiftCyclePerm n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  change (if h : i.val + 1 < n then (⟨i.val + 1, h⟩ : Fin n)
    else ⟨0, Nat.zero_lt_of_lt i.isLt⟩).val = _
  split_ifs <;> rfl

/-- Pointwise value formula for `(shiftCyclePerm n) ^ 2` (`34⋯n12`) when `2 ≤ n`. -/
theorem val_shiftCyclePerm_sq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((shiftCyclePerm n ^ 2) i).val = if i.val + 2 < n then i.val + 2 else i.val + 2 - n := by
  have hilt := i.isLt
  simp only [sq, Equiv.Perm.mul_apply, val_shiftCyclePerm]
  split_ifs <;> omega

/-- For `1 ≤ n`, `shiftCyclePerm n` sends the last index `n - 1` to `0`. -/
theorem shiftCyclePerm_last {n : ℕ} (hn : 1 ≤ n) :
    shiftCyclePerm n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext; rw [val_shiftCyclePerm]; dsimp; split_ifs <;> omega

/-- For `2 ≤ n`, `⟨n - 2, _⟩` is a mode of `shiftCyclePerm n`. -/
theorem isModeOfFin_shiftCyclePerm {n : ℕ} (hn : 2 ≤ n) :
    IsModeOfFin (shiftCyclePerm n) ⟨n - 2, by omega⟩ := by
  rw [isModeOfFin_perm_iff_strict]
  refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
  · have hi : i.val + 1 < n := by have : j.val ≤ n - 2 := hjk; have : i.val < j.val := hij; omega
    have hj : j.val + 1 < n := by have : j.val ≤ n - 2 := hjk; omega
    rw [Fin.lt_def, val_shiftCyclePerm, val_shiftCyclePerm, ite_eq_left hi, ite_eq_left hj]
    exact Nat.add_lt_add_right hij 1
  · have hi_ge : n - 2 ≤ i.val := hki
    have hij_lt : i.val < j.val := hij
    have hj_lt : j.val < n := j.isLt
    rw [Fin.lt_def, val_shiftCyclePerm, val_shiftCyclePerm,
      ite_eq_right (by omega), ite_eq_left (by omega)]
    omega

/-- For `2 ≤ n`, `shiftCyclePerm n` belongs to `Q2Finset n`. -/
theorem shiftCyclePerm_mem_Q2Finset {n : ℕ} (hn : 2 ≤ n) :
    shiftCyclePerm n ∈ Q2Finset n := by
  rw [mem_Q2Finset (by omega), mem_chain213And312ToConsec213]
  have huni : IsUnimodalFin (shiftCyclePerm n) :=
    isUnimodalFin_iff.mpr ⟨⟨n - 2, by omega⟩, isModeOfFin_shiftCyclePerm hn⟩
  obtain ⟨h213, h312⟩ := avoidsPattern_perm213_and_perm312_of_isUnimodalFin huni
  refine ⟨⟨h213, h312, ?_⟩, shiftCyclePerm_last (by omega)⟩
  rw [avoidsConsecutive_perm213_iff]
  intro m hm ⟨h1, h2⟩
  rw [Fin.lt_def, val_shiftCyclePerm_sq hn, val_shiftCyclePerm_sq hn] at h1 h2
  dsimp at h1 h2; split_ifs at h1 h2 <;> omega

/-- Structural predicate for permutations of the form `π = σ n (n - 1) τ 1` on `Fin n` (`3 ≤ n`),
where `σ` (of length `r`, possibly `0`) is strictly increasing, `π(r) = n - 1`, `π(r + 1) = n - 2`,
`τ` (on `r + 2 .. n - 2`, possibly empty) is strictly decreasing, and `π(n - 1) = 0`. -/
def IsSigmaTopTwoTauOne {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ (r : ℕ) (hr : r + 3 ≤ n),
    (∀ i j : Fin n, i < j → j.val < r → π i < π j) ∧
    π ⟨r, by omega⟩ = ⟨n - 1, by omega⟩ ∧
    π ⟨r + 1, by omega⟩ = ⟨n - 2, by omega⟩ ∧
    (∀ i j : Fin n, r + 2 ≤ i.val → i < j → j.val < n - 1 → π j < π i) ∧
    π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩

theorem isSigmaTopTwoTauOne_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSigmaTopTwoTauOne π ↔
      ∃ (r : ℕ) (hr : r + 3 ≤ n),
        (∀ i j : Fin n, i < j → j.val < r → π i < π j) ∧
        π ⟨r, by omega⟩ = ⟨n - 1, by omega⟩ ∧
        π ⟨r + 1, by omega⟩ = ⟨n - 2, by omega⟩ ∧
        (∀ i j : Fin n, r + 2 ≤ i.val → i < j → j.val < n - 1 → π j < π i) ∧
        π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := Iff.rfl

@[simp, grind =] theorem isSigmaTopTwoTauOne_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsSigmaTopTwoTauOne π ↔
      ∃ (r : ℕ) (hr : r + 3 ≤ n),
        (∀ i j : Fin n, i < j → j.val < r → π i < π j) ∧
        π ⟨r, by omega⟩ = ⟨n - 1, by omega⟩ ∧
        π ⟨r + 1, by omega⟩ = ⟨n - 2, by omega⟩ ∧
        (∀ i j : Fin n, r + 2 ≤ i.val → i < j → j.val < n - 1 → π j < π i) ∧
        π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := Iff.rfl

/-- Computable decidability of `IsSigmaTopTwoTauOne`. -/
instance instDecidableIsSigmaTopTwoTauOne {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Decidable (IsSigmaTopTwoTauOne π) :=
  if hn : 3 ≤ n then
    let P (r : Fin (n - 2)) : Prop :=
      (∀ i j : Fin n, i < j → j.val < r.val → π i < π j) ∧
      π ⟨r.val, by omega⟩ = ⟨n - 1, by omega⟩ ∧
      π ⟨r.val + 1, by omega⟩ = ⟨n - 2, by omega⟩ ∧
      (∀ i j : Fin n, r.val + 2 ≤ i.val → i < j → j.val < n - 1 → π j < π i) ∧
      π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩
    decidable_of_iff (∃ r : Fin (n - 2), P r)
      (by
        rw [isSigmaTopTwoTauOne_iff]
        exact ⟨fun ⟨r, h⟩ ↦ ⟨r.val, by omega, h⟩,
          fun ⟨r, hr3, h⟩ ↦ ⟨⟨r, by omega⟩, h⟩⟩)
  else
    isFalse fun ⟨_, hr3, _⟩ ↦ hn (by omega)

private theorem val_bounds_of_ne_special {n : ℕ} {π : Equiv.Perm (Fin n)} {r : ℕ}
    (hr3 : r + 3 ≤ n) (hr_max : π ⟨r, by omega⟩ = ⟨n - 1, by omega⟩)
    (hr1_max2 : π ⟨r + 1, by omega⟩ = ⟨n - 2, by omega⟩)
    (hlast : π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩) {x : Fin n}
    (hxr : x.val ≠ r) (hxr1 : x.val ≠ r + 1) (hxlast : x.val ≠ n - 1) :
    1 ≤ (π x).val ∧ (π x).val ≤ n - 3 := by
  have h1 : (π x).val ≠ n - 1 := fun hv ↦ hxr <| congrArg Fin.val <|
    π.injective (Fin.ext (hv.trans (congrArg Fin.val hr_max).symm))
  have h2 : (π x).val ≠ n - 2 := fun hv ↦ hxr1 <| congrArg Fin.val <|
    π.injective (Fin.ext (hv.trans (congrArg Fin.val hr1_max2).symm))
  have h0 : (π x).val ≠ 0 := fun hv ↦ hxlast <| congrArg Fin.val <|
    π.injective (Fin.ext (hv.trans (congrArg Fin.val hlast).symm))
  have := (π x).isLt; omega

private theorem isModeOfFin_of_isSigmaTopTwoTauOne_aux {n : ℕ} {π : Equiv.Perm (Fin n)} {r : ℕ}
    (hr3 : r + 3 ≤ n) (hσ : ∀ i j : Fin n, i < j → j.val < r → π i < π j)
    (hr_max : π ⟨r, by omega⟩ = ⟨n - 1, by omega⟩)
    (hr1_max2 : π ⟨r + 1, by omega⟩ = ⟨n - 2, by omega⟩)
    (hτ : ∀ i j : Fin n, r + 2 ≤ i.val → i < j → j.val < n - 1 → π j < π i)
    (hlast : π ⟨n - 1, by omega⟩ = ⟨0, by omega⟩) :
    IsModeOfFin π ⟨r, by omega⟩ := by
  rw [isModeOfFin_perm_iff_strict]
  refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
  · have hjle : j.val ≤ r := hjk
    rcases eq_or_lt_of_le hjle with hjr | hjlt
    · have hj_eq : j = ⟨r, by omega⟩ := Fin.ext hjr
      rw [hj_eq, hr_max, Fin.lt_def]
      have hne : (π i).val ≠ n - 1 := fun hv ↦ hij.ne <|
        π.injective (Fin.ext (hv.trans (congrArg Fin.val ((congrArg π hj_eq).trans hr_max)).symm))
      have := (π i).isLt; dsimp; omega
    · exact hσ i j hij hjlt
  · have hri : r ≤ i.val := hki; have hij_lt : i.val < j.val := hij; have hj_lt := j.isLt
    by_cases hjlast : j.val = n - 1
    · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext hjlast
      rw [hj_eq, hlast, Fin.lt_def]
      have hne : (π i).val ≠ 0 := fun hv ↦ (by omega : i.val ≠ n - 1) <| congrArg Fin.val <|
        π.injective (Fin.ext (hv.trans (congrArg Fin.val hlast).symm))
      dsimp; omega
    · by_cases hir : i.val = r
      · have hi_eq : i = ⟨r, by omega⟩ := Fin.ext hir
        rw [hi_eq, hr_max, Fin.lt_def]
        have hne : (π j).val ≠ n - 1 := fun hv ↦ (by omega : j.val ≠ r) <| congrArg Fin.val <|
          π.injective (Fin.ext (hv.trans (congrArg Fin.val hr_max).symm))
        have := (π j).isLt; dsimp; omega
      · by_cases hir1 : i.val = r + 1
        · have hi_eq : i = ⟨r + 1, by omega⟩ := Fin.ext hir1
          have hb := val_bounds_of_ne_special hr3 hr_max hr1_max2 hlast
            (x := j) (by omega) (by omega) hjlast
          rw [hi_eq, hr1_max2, Fin.lt_def]; dsimp; omega
        · exact hτ i j (by omega) hij (by omega)

/-- Every permutation satisfying `IsSigmaTopTwoTauOne` belongs to `Q2Finset n`. -/
theorem mem_Q2Finset_of_isSigmaTopTwoTauOne {n : ℕ} {π : Equiv.Perm (Fin n)}
    (h : IsSigmaTopTwoTauOne π) : π ∈ Q2Finset n := by
  obtain ⟨r, hr3, hσ, hr_max, hr1_max2, hτ, hlast⟩ := h
  have hk_mode := isModeOfFin_of_isSigmaTopTwoTauOne_aux hr3 hσ hr_max hr1_max2 hτ hlast
  obtain ⟨h213, h312⟩ := avoidsPattern_perm213_and_perm312_of_isUnimodalFin
    (isUnimodalFin_iff.mpr ⟨⟨r, by omega⟩, hk_mode⟩)
  rw [mem_Q2Finset (by omega), mem_chain213And312ToConsec213]
  refine ⟨⟨h213, h312, ?_⟩, hlast⟩
  rw [avoidsConsecutive_iff, Equiv.Perm.containsConsecutive_def]
  rintro ⟨m, hocc⟩
  have hm_eq := apply_succ_eq_max_of_hasConsecutivePatternAt_sq_perm213 (by omega) h213 h312 hocc
  have hmr : m + 1 = r := congrArg Fin.val (π.injective (hm_eq.trans hr_max.symm))
  obtain ⟨hm3, _, h02⟩ := (hasConsecutivePatternAt_perm213_iff (π ^ 2) m).mp hocc
  have hsq02 : π (π ⟨m, by omega⟩) < π (π ⟨m + 2, by omega⟩) := by
    simpa only [sq, Equiv.Perm.mul_apply] using h02
  rw [show (⟨m + 2, by omega⟩ : Fin n) = ⟨r + 1, by omega⟩ from Fin.ext (by dsimp; omega),
    hr1_max2] at hsq02
  have hm_ge : r ≤ (π ⟨m, by omega⟩).val := by
    have h1 := add_one_le_val_of_isModeOfFin_of_last_eq_zero (by omega) hk_mode hlast
      (i := ⟨m, by omega⟩) (Fin.le_def.mpr (by dsimp; omega))
    dsimp at h1; omega
  have hm_ub := (val_bounds_of_ne_special hr3 hr_max hr1_max2 hlast
    (x := ⟨m, by omega⟩) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)).2
  have hanti := ((isModeOfFin_perm_iff_strict π ⟨r, by omega⟩).mp hk_mode).2
    (π ⟨m, by omega⟩) ⟨n - 2, by omega⟩ (Fin.le_def.mpr hm_ge) (Fin.lt_def.mpr (by dsimp; omega))
  exact lt_asymm hsq02 hanti

/-- Structural classification of `Q_n^2` (`3 ≤ n`): `π ∈ Q2Finset n` if and only if either
`π = shiftCyclePerm n` (`23⋯n1`) or `IsSigmaTopTwoTauOne π` (`σ n (n - 1) τ 1`). -/
theorem mem_Q2Finset_iff {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    π ∈ Q2Finset n ↔ π = shiftCyclePerm n ∨ IsSigmaTopTwoTauOne π := by
  refine ⟨fun hπ ↦ ?_, ?_⟩
  · obtain ⟨hmem, hlast⟩ := (mem_Q2Finset (by omega)).mp hπ
    obtain ⟨h213, h312, hconsec⟩ := mem_chain213And312ToConsec213.mp hmem
    let k : Fin n := π.symm ⟨n - 1, by omega⟩
    have hk_max : π k = ⟨n - 1, by omega⟩ := Equiv.apply_symm_apply π ⟨n - 1, by omega⟩
    have hk_mode := isModeOfFin_symm_max_of_avoidsPattern_perm213_and_perm312 (by omega) h213 h312
    obtain ⟨hl, hr⟩ := (isModeOfFin_perm_iff_strict π k).mp hk_mode
    have hk_lt_last : k.val < n - 1 := by
      have hne : k ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
        have hv := congrArg (fun x ↦ (π x).val) h; rw [hk_max, hlast] at hv; dsimp at hv; omega
      have := k.isLt; have : k.val ≠ n - 1 := fun hv ↦ hne (Fin.ext hv); omega
    let j₂ : Fin n := π.symm ⟨n - 2, by omega⟩
    have hj₂_val : π j₂ = ⟨n - 2, by omega⟩ := Equiv.apply_symm_apply π ⟨n - 2, by omega⟩
    have hj₂_ne_k : j₂ ≠ k := fun h ↦ by
      have hv := congrArg (fun x ↦ (π x).val) h; rw [hj₂_val, hk_max] at hv; dsimp at hv; omega
    rcases lt_or_gt_of_ne hj₂_ne_k with hj₂_lt | hj₂_gt
    · have hj₂_adj : j₂.val + 1 = k.val := by
        have hle : j₂.val + 1 ≤ k.val := hj₂_lt
        by_contra hne
        let mid : Fin n := ⟨j₂.val + 1, by omega⟩
        have h1 : (π j₂).val < (π mid).val := hl j₂ mid
          (Fin.lt_def.mpr (by dsimp [mid]; omega)) (Fin.le_def.mpr (by dsimp [mid]; omega))
        have h2 : (π mid).val < (π k).val := hl mid k
          (Fin.lt_def.mpr (by dsimp [mid]; omega)) le_rfl
        rw [hj₂_val] at h1; rw [hk_max] at h2; dsimp at h1 h2; omega
      rcases eq_or_lt_of_le (by omega : k.val ≤ n - 2) with hk_eq | hk_lt2
      · refine Or.inl ?_; ext i; rw [val_shiftCyclePerm]
        by_cases hi : i.val + 1 < n
        · rw [ite_eq_left hi]
          have hik : i ≤ k := Fin.le_def.mpr (by omega)
          have hlow := add_one_le_val_of_isModeOfFin_of_last_eq_zero (by omega) hk_mode hlast hik
          have hup := add_sub_le_of_isModeOfFin_left hk_mode hik le_rfl
          rw [hk_max, hk_eq] at hup; dsimp at hup; omega
        · rw [ite_eq_right hi]
          rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by have := i.isLt; dsimp; omega), hlast]
      · exfalso
        let m : ℕ := k.val - 1
        have hm3 : m + 3 ≤ n := by omega
        have hm_j₂ : (⟨m, by omega⟩ : Fin n) = j₂ := Fin.ext (by dsimp [m]; omega)
        have hm1_k : (⟨m + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp [m]; omega)
        let k₁ : Fin n := ⟨m + 2, by omega⟩
        have hk₁_val : k₁.val = k.val + 1 := by dsimp [k₁, m]; omega
        have hsq_m1 : (π ^ 2) ⟨m + 1, by omega⟩ = ⟨0, by omega⟩ := by
          rw [hm1_k, sq, Equiv.Perm.mul_apply, hk_max, hlast]
        have hsq_m : (π ^ 2) ⟨m, by omega⟩ = π ⟨n - 2, by omega⟩ := by
          rw [hm_j₂, sq, Equiv.Perm.mul_apply, hj₂_val]
        have h10 : (π ^ 2) ⟨m + 1, by omega⟩ < (π ^ 2) ⟨m, by omega⟩ := by
          rw [hsq_m1, hsq_m]
          have hne : π ⟨n - 2, by omega⟩ ≠ ⟨0, by omega⟩ := fun h ↦ by
            have hv := congrArg Fin.val (π.injective (h.trans hlast.symm)); dsimp at hv; omega
          exact Fin.lt_def.mpr (by
            have : (π ⟨n - 2, by omega⟩).val ≠ 0 := fun hv ↦ hne (Fin.ext hv); dsimp; omega)
        have hk₁_ge : π ⟨n - 2, by omega⟩ ≤ π k₁ :=
          hk_mode.anti_right (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by dsimp; omega))
        have hk₁_ub : (π k₁).val < n - 2 := by
          have hne1 : (π k₁).val ≠ n - 1 := fun hv ↦ (by omega : k₁.val ≠ k.val) <|
            congrArg Fin.val <| π.injective (Fin.ext (hv.trans (congrArg Fin.val hk_max).symm))
          have hne2 : (π k₁).val ≠ n - 2 := fun hv ↦ (by omega : k₁.val ≠ j₂.val) <|
            congrArg Fin.val <| π.injective (Fin.ext (hv.trans (congrArg Fin.val hj₂_val).symm))
          have := (π k₁).isLt; omega
        have h02_val : π ⟨n - 2, by omega⟩ < π (π k₁) := by
          rcases le_or_gt (π k₁) k with hle | hgt
          · exact lt_of_le_of_lt hk₁_ge (Fin.lt_def.mpr
              (add_one_le_val_of_isModeOfFin_of_last_eq_zero (by omega) hk_mode hlast hle))
          · exact hr (π k₁) ⟨n - 2, by omega⟩ hgt.le (Fin.lt_def.mpr hk₁_ub)
        have h02 : (π ^ 2) ⟨m, by omega⟩ < (π ^ 2) ⟨m + 2, by omega⟩ := by
          rw [hsq_m]; simpa only [sq, Equiv.Perm.mul_apply] using h02_val
        exact (avoidsConsecutive_perm213_iff (π ^ 2)).mp hconsec m hm3 ⟨h10, h02⟩
    · have hj₂_adj : j₂.val = k.val + 1 := by
        have hle : k.val + 1 ≤ j₂.val := hj₂_gt
        by_contra hne
        let mid : Fin n := ⟨k.val + 1, by omega⟩
        have h1 : (π mid).val < (π k).val := hr k mid le_rfl
          (Fin.lt_def.mpr (by dsimp [mid]; omega))
        have h2 : (π j₂).val < (π mid).val := hr mid j₂
          (Fin.le_def.mpr (by dsimp [mid]; omega)) (Fin.lt_def.mpr (by dsimp [mid]; omega))
        rw [hk_max] at h1; rw [hj₂_val] at h2; dsimp at h1 h2; omega
      have hj₂_lt_last : j₂.val < n - 1 := by
        have hne : j₂ ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
          have hv := congrArg (fun x ↦ (π x).val) h; rw [hj₂_val, hlast] at hv; dsimp at hv; omega
        have := j₂.isLt; have : j₂.val ≠ n - 1 := fun hv ↦ hne (Fin.ext hv); omega
      refine Or.inr ⟨k.val, by omega,
        fun i j hij hjk ↦ hl i j hij (Fin.le_def.mpr (by omega)),
        (congrArg π (Fin.ext rfl : (⟨k.val, by omega⟩ : Fin n) = k)).trans hk_max,
        (congrArg π (Fin.ext hj₂_adj.symm : (⟨k.val + 1, by omega⟩ : Fin n) = j₂)).trans hj₂_val,
        fun i j hri hij _ ↦ hr i j (Fin.le_def.mpr (by omega)) hij, hlast⟩
  · rintro (rfl | hsig)
    · exact shiftCyclePerm_mem_Q2Finset (by omega)
    · exact mem_Q2Finset_of_isSigmaTopTwoTauOne hsig

/-- Finset form of the characterization of `Q2Finset n` for `3 ≤ n`. -/
theorem Q2Finset_eq {n : ℕ} (hn : 3 ≤ n) :
    Q2Finset n = Finset.univ.filter (fun π ↦ π = shiftCyclePerm n ∨ IsSigmaTopTwoTauOne π) := by
  ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_Q2Finset_iff hn]

end CharacterizationQ2

/-! ### 6. Subset bijection, recurrence, and proof of the main enumeration formula -/

section Enumeration

private lemma card_add_card_compl_sub_three {n : ℕ} (S : Finset (Fin (n - 3))) :
    S.card + Sᶜ.card = n - 3 := by
  simpa only [Fintype.card_fin] using Finset.card_add_card_compl S

/-- Extract the subset of `Fin (n - 3)` (`{2, …, n - 2}` in 1-based values) whose corresponding
entry `x + 1` precedes the maximum `n - 1` in `π`. -/
def sigmaSubsetOfPerm {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) : Finset (Fin (n - 3)) :=
  Finset.univ.filter fun x ↦ π.symm ⟨x.val + 1, by omega⟩ < π.symm ⟨n - 1, by omega⟩

/-- Membership in `sigmaSubsetOfPerm hn π` holds iff entry `x + 1` precedes `n - 1` in `π`. -/
@[simp, grind =] theorem mem_sigmaSubsetOfPerm {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n))
    (x : Fin (n - 3)) :
    x ∈ sigmaSubsetOfPerm hn π ↔
      π.symm ⟨x.val + 1, by omega⟩ < π.symm ⟨n - 1, by omega⟩ := by
  simp only [sigmaSubsetOfPerm, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Underlying map `Fin n → Fin n` of `permOfSigmaSubset`. -/
def permOfSigmaSubsetToFun {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin (n - 3))) (i : Fin n) : Fin n :=
  if h1 : i.val < S.card then
    ⟨(S.orderEmbOfFin rfl ⟨i.val, h1⟩).val + 1,
      by have := (S.orderEmbOfFin rfl ⟨i.val, h1⟩).isLt; omega⟩
  else if h2 : i.val = S.card then ⟨n - 1, by omega⟩
  else if h3 : i.val = S.card + 1 then ⟨n - 2, by omega⟩
  else if h4 : i.val < n - 1 then
    have hidx : n - 2 - i.val < Sᶜ.card := by
      have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega
    ⟨(Sᶜ.orderEmbOfFin rfl ⟨n - 2 - i.val, hidx⟩).val + 1,
      by have := (Sᶜ.orderEmbOfFin rfl ⟨n - 2 - i.val, hidx⟩).isLt; omega⟩
  else ⟨0, by omega⟩

/-- Inverse map `Fin n → Fin n` of `permOfSigmaSubset`. -/
def permOfSigmaSubsetInvFun {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin (n - 3))) (v : Fin n) : Fin n :=
  if hv0 : v.val = 0 then ⟨n - 1, by omega⟩
  else if hv2 : v.val = n - 2 then
    ⟨S.card + 1, by have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega⟩
  else if hv1 : v.val = n - 1 then
    ⟨S.card, by have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega⟩
  else
    let x : Fin (n - 3) := ⟨v.val - 1, by have := v.isLt; omega⟩
    if hx : x ∈ S then
      ⟨((S.orderIsoOfFin rfl).symm ⟨x, hx⟩).val,
        by
          have := ((S.orderIsoOfFin rfl).symm ⟨x, hx⟩).isLt
          have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega⟩
    else
      ⟨n - 2 - ((Sᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩).val,
        by have := ((Sᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩).isLt; omega⟩

/-- Construct the permutation `π = σ n (n - 1) τ 1` associated to `S ⊆ Fin (n - 3)` (`3 ≤ n`). -/
def permOfSigmaSubset {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin (n - 3))) : Equiv.Perm (Fin n) where
  toFun := permOfSigmaSubsetToFun hn S
  invFun := permOfSigmaSubsetInvFun hn S
  left_inv i := by
    have hsum := card_add_card_compl_sub_three S
    have hilt := i.isLt
    dsimp only [permOfSigmaSubsetToFun]
    split_ifs with h1 h2 h3 h4
    · let y := S.orderIsoOfFin rfl ⟨i.val, h1⟩
      have hlt_x := y.val.isLt
      apply Fin.ext; dsimp only [permOfSigmaSubsetInvFun]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      have hx_eq : (⟨(S.orderEmbOfFin rfl ⟨i.val, h1⟩).val + 1 - 1, by omega⟩ : Fin (n - 3)) =
          y.val := Fin.ext (by rw [Finset.coe_orderIsoOfFin_apply]; dsimp only; omega)
      have hmem : (⟨(S.orderEmbOfFin rfl ⟨i.val, h1⟩).val + 1 - 1, by omega⟩ : Fin (n - 3)) ∈ S :=
        by rw [hx_eq]; exact y.property
      rw [dite_eq_left hmem]; dsimp only
      have hsub : (⟨⟨(S.orderEmbOfFin rfl ⟨i.val, h1⟩).val + 1 - 1, by omega⟩, hmem⟩ : ↥S) = y :=
        Subtype.ext hx_eq
      rw [hsub, OrderIso.symm_apply_apply]
    · apply Fin.ext; dsimp only [permOfSigmaSubsetInvFun]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]; exact h2.symm
    · apply Fin.ext; dsimp only [permOfSigmaSubsetInvFun]
      rw [dite_eq_right (by omega), dite_eq_left rfl]; exact h3.symm
    · let idx : Fin Sᶜ.card := ⟨n - 2 - i.val, by omega⟩
      let y := Sᶜ.orderIsoOfFin rfl idx
      have hlt_x := y.val.isLt
      apply Fin.ext; dsimp only [permOfSigmaSubsetInvFun]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      have hx_eq : (⟨(Sᶜ.orderEmbOfFin rfl idx).val + 1 - 1, by omega⟩ : Fin (n - 3)) = y.val :=
        Fin.ext (by rw [Finset.coe_orderIsoOfFin_apply]; dsimp only; omega)
      have hnot : (⟨(Sᶜ.orderEmbOfFin rfl idx).val + 1 - 1, by omega⟩ : Fin (n - 3)) ∉ S := by
        rw [hx_eq]; exact Finset.mem_compl.mp y.property
      rw [dite_eq_right hnot]; dsimp only
      have hsub : (⟨⟨(Sᶜ.orderEmbOfFin rfl idx).val + 1 - 1, by omega⟩,
          Finset.mem_compl.mpr hnot⟩ : ↥(Sᶜ)) = y := Subtype.ext hx_eq
      rw [hsub, OrderIso.symm_apply_apply]; dsimp only [idx]; omega
    · apply Fin.ext; dsimp only [permOfSigmaSubsetInvFun]
      rw [dite_eq_left rfl]; dsimp only; omega
  right_inv v := by
    have hsum := card_add_card_compl_sub_three S
    have hvlt := v.isLt
    dsimp only [permOfSigmaSubsetInvFun]
    split_ifs with hv0 hv2 hv1 hx
    · apply Fin.ext; dsimp only [permOfSigmaSubsetToFun]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
      exact hv0.symm
    · apply Fin.ext; dsimp only [permOfSigmaSubsetToFun]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl]; exact hv2.symm
    · apply Fin.ext; dsimp only [permOfSigmaSubsetToFun]
      rw [dite_eq_right (by omega), dite_eq_left rfl]; exact hv1.symm
    · let x : Fin (n - 3) := ⟨v.val - 1, by omega⟩
      let a := (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
      have halt := a.isLt
      apply Fin.ext; dsimp only [permOfSigmaSubsetToFun]
      rw [dite_eq_left halt]; dsimp only
      have ha : S.orderEmbOfFin rfl a = x :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
      rw [Fin.eta, ha]; dsimp only [x]; omega
    · let x : Fin (n - 3) := ⟨v.val - 1, by omega⟩
      let b := (Sᶜ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_compl.mpr hx⟩
      have hblt := b.isLt
      apply Fin.ext; dsimp only [permOfSigmaSubsetToFun]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
      dsimp only
      have hb : Sᶜ.orderEmbOfFin rfl b = x :=
        congrArg Subtype.val
          ((Sᶜ.orderIsoOfFin rfl).apply_symm_apply ⟨x, Finset.mem_compl.mpr hx⟩)
      have hidx : (⟨n - 2 - (n - 2 - b.val), by omega⟩ : Fin Sᶜ.card) = b :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, hb]; dsimp only [x]; omega

/-- Pointwise value formula for `permOfSigmaSubset hn S`. -/
theorem val_permOfSigmaSubset {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin (n - 3))) (i : Fin n) :
    (permOfSigmaSubset hn S i).val =
      if h1 : i.val < S.card then (S.orderEmbOfFin rfl ⟨i.val, h1⟩).val + 1
      else if h2 : i.val = S.card then n - 1
      else if h3 : i.val = S.card + 1 then n - 2
      else if h4 : i.val < n - 1 then
        (Sᶜ.orderEmbOfFin rfl ⟨n - 2 - i.val, by
          have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega⟩).val + 1
      else 0 := by
  change (permOfSigmaSubsetToFun hn S i).val = _
  dsimp only [permOfSigmaSubsetToFun]
  split_ifs <;> rfl

/-- For every `S : Finset (Fin (n - 3))`, `permOfSigmaSubset hn S` satisfies `IsSigmaTopTwoTauOne`
with prefix length `r = S.card`. -/
theorem isSigmaTopTwoTauOne_permOfSigmaSubset {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin (n - 3))) :
    IsSigmaTopTwoTauOne (permOfSigmaSubset hn S) := by
  have hsum := card_add_card_compl_sub_three S
  refine ⟨S.card, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hjr
    have hir : i.val < S.card := lt_trans hij hjr
    rw [Fin.lt_def, val_permOfSigmaSubset hn S i, val_permOfSigmaSubset hn S j,
      dite_eq_left hir, dite_eq_left hjr]
    exact Nat.add_lt_add_right ((S.orderEmbOfFin rfl).strictMono hij) 1
  · apply Fin.ext
    rw [val_permOfSigmaSubset hn S ⟨S.card, by omega⟩, dite_eq_right (by simp), dite_eq_left rfl]
  · apply Fin.ext
    rw [val_permOfSigmaSubset hn S ⟨S.card + 1, by omega⟩, dite_eq_right (by dsimp; omega),
      dite_eq_right (by dsimp; omega), dite_eq_left rfl]
  · intro i j hri hij hjlast
    have hij_val : i.val < j.val := hij
    rw [Fin.lt_def, val_permOfSigmaSubset hn S j, val_permOfSigmaSubset hn S i,
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_left hjlast, dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left (by omega)]
    have hlt_idx : (⟨n - 2 - j.val, by omega⟩ : Fin Sᶜ.card) < ⟨n - 2 - i.val, by omega⟩ :=
      Fin.lt_def.mpr (by dsimp; omega)
    exact Nat.add_lt_add_right ((Sᶜ.orderEmbOfFin rfl).strictMono hlt_idx) 1
  · apply Fin.ext
    rw [val_permOfSigmaSubset hn S ⟨n - 1, by omega⟩, dite_eq_right (by dsimp; omega),
      dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega), dite_eq_right (by simp)]

/-- Extracting the prefix subset from `permOfSigmaSubset hn S` recovers `S`. -/
@[simp, grind =] theorem sigmaSubsetOfPerm_permOfSigmaSubset {n : ℕ} (hn : 3 ≤ n)
    (S : Finset (Fin (n - 3))) :
    sigmaSubsetOfPerm hn (permOfSigmaSubset hn S) = S := by
  have hsum := card_add_card_compl_sub_three S
  have hsymm_max : (permOfSigmaSubset hn S).symm ⟨n - 1, by omega⟩ = ⟨S.card, by omega⟩ := by
    apply (Equiv.symm_apply_eq _).mpr; apply Fin.ext
    rw [val_permOfSigmaSubset hn S ⟨S.card, by omega⟩, dite_eq_right (by simp), dite_eq_left rfl]
  ext x
  rw [mem_sigmaSubsetOfPerm, hsymm_max]
  constructor
  · intro hlt
    let idx := (permOfSigmaSubset hn S).symm ⟨x.val + 1, by omega⟩
    have hidx_lt : idx.val < S.card := hlt
    have hval := congrArg Fin.val (Equiv.apply_symm_apply (permOfSigmaSubset hn S)
      ⟨x.val + 1, by omega⟩)
    rw [val_permOfSigmaSubset hn S idx, dite_eq_left hidx_lt] at hval; dsimp at hval
    rw [show x = S.orderEmbOfFin rfl ⟨idx.val, hidx_lt⟩ from Fin.ext (by omega)]
    exact Finset.orderEmbOfFin_mem S rfl ⟨idx.val, hidx_lt⟩
  · intro hx
    let a : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
    have ha_eq : S.orderEmbOfFin rfl a = x :=
      congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
    have happ : permOfSigmaSubset hn S ⟨a.val, by omega⟩ = ⟨x.val + 1, by omega⟩ := by
      apply Fin.ext
      rw [val_permOfSigmaSubset hn S ⟨a.val, by omega⟩, dite_eq_left a.isLt]; dsimp; rw [ha_eq]
    rw [(Equiv.symm_apply_eq _).mpr happ.symm]
    exact Fin.lt_def.mpr a.isLt

/-- Reconstructing from `sigmaSubsetOfPerm hn π` recovers `π` when `IsSigmaTopTwoTauOne π`. -/
@[grind =] theorem permOfSigmaSubset_sigmaSubsetOfPerm {n : ℕ} (hn : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} (hπ : IsSigmaTopTwoTauOne π) :
    permOfSigmaSubset hn (sigmaSubsetOfPerm hn π) = π := by
  obtain ⟨r, hr3, hσ, hr_max, hr1_max2, hτ, hlast⟩ := hπ
  let S := sigmaSubsetOfPerm hn π
  have hsymm_max : π.symm ⟨n - 1, by omega⟩ = ⟨r, by omega⟩ :=
    (Equiv.symm_apply_eq π).mpr hr_max.symm
  let f : Fin r → Fin (n - 3) := fun a ↦
    ⟨(π ⟨a.val, by omega⟩).val - 1,
      by have := val_bounds_of_ne_special hr3 hr_max hr1_max2 hlast
           (x := ⟨a.val, by omega⟩) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega); omega⟩
  have hf_val : ∀ a : Fin r, (f a).val + 1 = (π ⟨a.val, by omega⟩).val := fun a ↦ by
    have := val_bounds_of_ne_special hr3 hr_max hr1_max2 hlast
      (x := ⟨a.val, by omega⟩) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    dsimp [f]; omega
  have hf_mem : ∀ a : Fin r, f a ∈ S := fun a ↦ by
    rw [mem_sigmaSubsetOfPerm, hsymm_max,
      show (⟨(f a).val + 1, by omega⟩ : Fin n) = π ⟨a.val, by omega⟩ from Fin.ext (hf_val a),
      Equiv.symm_apply_apply]
    exact Fin.lt_def.mpr a.isLt
  have hf_mono : StrictMono f := fun a b hab ↦ by
    have hlt : (π ⟨a.val, by omega⟩).val < (π ⟨b.val, by omega⟩).val :=
      hσ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab b.isLt
    exact Fin.lt_def.mpr (by have := hf_val a; have := hf_val b; omega)
  have hS_eq : S = Finset.univ.image f := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ hf_mem a⟩
    rw [mem_sigmaSubsetOfPerm, hsymm_max] at hx
    let j := π.symm ⟨x.val + 1, by omega⟩
    have hj_lt : j.val < r := hx
    refine ⟨⟨j.val, hj_lt⟩, Fin.ext ?_⟩
    have happ : (π ⟨j.val, by omega⟩).val = x.val + 1 := by
      rw [Fin.eta]
      exact congrArg Fin.val (Equiv.apply_symm_apply π ⟨x.val + 1, by omega⟩)
    dsimp [f]; rw [happ]; omega
  have hScard : S.card = r := by
    rw [hS_eq, Finset.card_image_of_injective _ hf_mono.injective, Finset.card_univ,
      Fintype.card_fin]
  have hf_emb : f = S.orderEmbOfFin hScard := Finset.orderEmbOfFin_unique hScard hf_mem hf_mono
  have hsum := card_add_card_compl_sub_three S
  have hSccard : Sᶜ.card = n - 3 - r := by omega
  let g : Fin (n - 3 - r) → Fin (n - 3) := fun b ↦
    ⟨(π ⟨n - 2 - b.val, by omega⟩).val - 1,
      by have := val_bounds_of_ne_special hr3 hr_max hr1_max2 hlast
           (x := ⟨n - 2 - b.val, by omega⟩) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
         omega⟩
  have hg_val : ∀ b : Fin (n - 3 - r), (g b).val + 1 = (π ⟨n - 2 - b.val, by omega⟩).val :=
    fun b ↦ by
      have := val_bounds_of_ne_special hr3 hr_max hr1_max2 hlast
        (x := ⟨n - 2 - b.val, by omega⟩) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      dsimp [g]; omega
  have hg_mem : ∀ b : Fin (n - 3 - r), g b ∈ Sᶜ := fun b ↦ by
    rw [Finset.mem_compl, mem_sigmaSubsetOfPerm, hsymm_max,
      show (⟨(g b).val + 1, by omega⟩ : Fin n) = π ⟨n - 2 - b.val, by omega⟩ from
        Fin.ext (hg_val b),
      Equiv.symm_apply_apply, Fin.lt_def]
    dsimp; omega
  have hg_mono : StrictMono g := fun a b hab ↦ by
    have hab_val : a.val < b.val := hab
    have hlt : (π ⟨n - 2 - a.val, by omega⟩).val < (π ⟨n - 2 - b.val, by omega⟩).val :=
      hτ ⟨n - 2 - b.val, by omega⟩ ⟨n - 2 - a.val, by omega⟩
        (by dsimp; omega) (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)
    exact Fin.lt_def.mpr (by have := hg_val a; have := hg_val b; omega)
  have hg_emb : g = Sᶜ.orderEmbOfFin hSccard := Finset.orderEmbOfFin_unique hSccard hg_mem hg_mono
  ext i; rw [val_permOfSigmaSubset hn S i]
  split_ifs with h1 h2 h3 h4
  · have ha : (S.orderEmbOfFin rfl ⟨i.val, h1⟩).val = (f ⟨i.val, by omega⟩).val := by
      rw [hf_emb]; exact congrArg Fin.val (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl :
        S.orderEmbOfFin rfl ⟨i.val, h1⟩ = S.orderEmbOfFin hScard ⟨i.val, by omega⟩)
    rw [ha, hf_val ⟨i.val, by omega⟩]
  · rw [show i = ⟨r, by omega⟩ from Fin.ext (by dsimp; omega), hr_max]
  · rw [show i = ⟨r + 1, by omega⟩ from Fin.ext (by dsimp; omega), hr1_max2]
  · have hb : (Sᶜ.orderEmbOfFin rfl ⟨n - 2 - i.val, by omega⟩).val =
        (g ⟨n - 2 - i.val, by omega⟩).val := by
      rw [hg_emb]; exact congrArg Fin.val (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl :
        Sᶜ.orderEmbOfFin rfl ⟨n - 2 - i.val, by omega⟩ =
          Sᶜ.orderEmbOfFin hSccard ⟨n - 2 - i.val, by omega⟩)
    rw [hb, hg_val ⟨n - 2 - i.val, by omega⟩]
    exact congrArg (fun x ↦ (π x).val) (Fin.ext (by dsimp; omega))
  · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by have := i.isLt; dsimp; omega), hlast]

/-- Explicit computable bijection `{π : Equiv.Perm (Fin n) // IsSigmaTopTwoTauOne π} ≃
Finset (Fin (n - 3))` for `3 ≤ n`, determining `π = σ n (n - 1) τ 1` by the subset of
`{2, …, n - 2}` appearing in the increasing prefix `σ`. -/
def sigmaTopTwoTauOneEquiv {n : ℕ} (hn : 3 ≤ n) :
    {π : Equiv.Perm (Fin n) // IsSigmaTopTwoTauOne π} ≃ Finset (Fin (n - 3)) where
  toFun π := sigmaSubsetOfPerm hn π.val
  invFun S := ⟨permOfSigmaSubset hn S, isSigmaTopTwoTauOne_permOfSigmaSubset hn S⟩
  left_inv π := Subtype.ext (permOfSigmaSubset_sigmaSubsetOfPerm hn π.property)
  right_inv S := sigmaSubsetOfPerm_permOfSigmaSubset hn S

/-- Forward evaluation of `sigmaTopTwoTauOneEquiv hn` via `sigmaSubsetOfPerm`. -/
@[simp, grind =] theorem sigmaTopTwoTauOneEquiv_apply {n : ℕ} (hn : 3 ≤ n)
    (π : {π : Equiv.Perm (Fin n) // IsSigmaTopTwoTauOne π}) :
    sigmaTopTwoTauOneEquiv hn π = sigmaSubsetOfPerm hn π.val := rfl

/-- Inverse evaluation of `sigmaTopTwoTauOneEquiv hn` via `permOfSigmaSubset`. -/
@[simp, grind =] theorem coe_sigmaTopTwoTauOneEquiv_symm_apply {n : ℕ} (hn : 3 ≤ n)
    (S : Finset (Fin (n - 3))) :
    ((sigmaTopTwoTauOneEquiv hn).symm S : Equiv.Perm (Fin n)) = permOfSigmaSubset hn S := rfl

/-- Reconstructing `π.val` from `sigmaSubsetOfPerm hn π.val` on `{π // IsSigmaTopTwoTauOne π}`. -/
@[simp, grind =] theorem permOfSigmaSubset_sigmaSubsetOfPerm_coe {n : ℕ} (hn : 3 ≤ n)
    (π : {π : Equiv.Perm (Fin n) // IsSigmaTopTwoTauOne π}) :
    permOfSigmaSubset hn (sigmaSubsetOfPerm hn π.val) = π.val :=
  permOfSigmaSubset_sigmaSubsetOfPerm hn π.property

/-- Under `sigmaTopTwoTauOneEquiv hn`, the subset size equals the peak index `(π.symm ⟨n - 1, _⟩)`.
-/
theorem card_sigmaTopTwoTauOneEquiv_eq_peak {n : ℕ} (hn : 3 ≤ n)
    (π : {π : Equiv.Perm (Fin n) // IsSigmaTopTwoTauOne π}) :
    (sigmaTopTwoTauOneEquiv hn π).card = (π.val.symm ⟨n - 1, by omega⟩).val := by
  let S := sigmaTopTwoTauOneEquiv hn π
  have hrec : permOfSigmaSubset hn S = π.val :=
    congrArg Subtype.val ((sigmaTopTwoTauOneEquiv hn).left_inv π)
  have hsum := card_add_card_compl_sub_three S
  have happ : π.val ⟨S.card, by omega⟩ = ⟨n - 1, by omega⟩ := by
    rw [← hrec]; apply Fin.ext
    rw [val_permOfSigmaSubset hn S ⟨S.card, by omega⟩, dite_eq_right (by simp), dite_eq_left rfl]
  exact congrArg Fin.val ((Equiv.symm_apply_eq π.val).mpr happ.symm).symm

/-- For `3 ≤ n`, the number of permutations of the form `σ n (n - 1) τ 1` equals `2 ^ (n - 3)`. -/
theorem card_isSigmaTopTwoTauOne {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter (IsSigmaTopTwoTauOne (n := n))).card = 2 ^ (n - 3) := by
  rw [← Fintype.card_of_subtype (p := IsSigmaTopTwoTauOne (n := n))
      (Finset.univ.filter (IsSigmaTopTwoTauOne (n := n)))
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]),
    Fintype.card_congr (sigmaTopTwoTauOneEquiv hn), Fintype.card_finset, Fintype.card_fin]

/-- Binomial-sum enumeration of `IsSigmaTopTwoTauOne` (`3 ≤ n`), grouping by the length `r`
(`0 ≤ r ≤ n - 3`) of the increasing prefix `σ`. -/
theorem card_isSigmaTopTwoTauOne_eq_sum_choose {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter (IsSigmaTopTwoTauOne (n := n))).card =
      ∑ r ∈ Finset.range (n - 2), (n - 3).choose r := by
  rw [card_isSigmaTopTwoTauOne hn, show n - 2 = (n - 3) + 1 by omega, Nat.sum_range_choose]

/-- For `r + 3 ≤ n`, the number of `IsSigmaTopTwoTauOne` permutations with prefix length `r`
equals `(n - 3).choose r`. -/
theorem card_isSigmaTopTwoTauOne_with_peak_eq_choose {n r : ℕ} (hr : r + 3 ≤ n) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
        IsSigmaTopTwoTauOne π ∧ (π.symm ⟨n - 1, by omega⟩).val = r)).card =
      (n - 3).choose r := by
  have hn : 3 ≤ n := by omega
  have hbij : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦
        IsSigmaTopTwoTauOne π ∧ (π.symm ⟨n - 1, by omega⟩).val = r)).card =
      (Finset.powersetCard r (Finset.univ : Finset (Fin (n - 3)))).card := Finset.card_bij
    (fun π _ ↦ sigmaSubsetOfPerm hn π)
    (fun π hπ ↦ by
      obtain ⟨hsig, hpeak⟩ := (Finset.mem_filter.mp hπ).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (card_sigmaTopTwoTauOneEquiv_eq_peak hn ⟨π, hsig⟩).trans hpeak⟩)
    (fun π₁ hπ₁ π₂ hπ₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hπ₁).2.1; have h2 := (Finset.mem_filter.mp hπ₂).2.1
      calc π₁ = permOfSigmaSubset hn (sigmaSubsetOfPerm hn π₁) :=
            (permOfSigmaSubset_sigmaSubsetOfPerm hn h1).symm
        _ = permOfSigmaSubset hn (sigmaSubsetOfPerm hn π₂) := congrArg (permOfSigmaSubset hn) heq
        _ = π₂ := permOfSigmaSubset_sigmaSubsetOfPerm hn h2)
    (fun S hS ↦ by
      have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
      let π := permOfSigmaSubset hn S
      have hsig := isSigmaTopTwoTauOne_permOfSigmaSubset hn S
      have hsub := sigmaSubsetOfPerm_permOfSigmaSubset hn S
      refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsig, ?_⟩, hsub⟩
      have hpeak := card_sigmaTopTwoTauOneEquiv_eq_peak hn ⟨π, hsig⟩
      change (sigmaSubsetOfPerm hn π).card = (π.symm ⟨n - 1, by omega⟩).val at hpeak
      rw [hsub] at hpeak; exact hpeak.symm.trans hScard)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `3 ≤ n`, `shiftCyclePerm n` (`23⋯n1`) does not satisfy `IsSigmaTopTwoTauOne`. -/
theorem not_isSigmaTopTwoTauOne_shiftCyclePerm {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsSigmaTopTwoTauOne (shiftCyclePerm n) := by
  rintro ⟨r, hr3, _, hr_max, _, _, _⟩
  have hval := congrArg Fin.val hr_max
  rw [val_shiftCyclePerm, ite_eq_left (by dsimp; omega)] at hval; dsimp at hval; omega

/-- For `3 ≤ n`, `|Q_n^2| = 2 ^ (n - 3) + 1`. -/
theorem card_Q2Finset {n : ℕ} (hn : 3 ≤ n) :
    (Q2Finset n).card = 2 ^ (n - 3) + 1 := by
  have hins : Q2Finset n =
      insert (shiftCyclePerm n) (Finset.univ.filter (IsSigmaTopTwoTauOne (n := n))) := by
    ext π; rw [Q2Finset_eq hn, Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hnot : shiftCyclePerm n ∉ Finset.univ.filter (IsSigmaTopTwoTauOne (n := n)) := by
    rw [Finset.mem_filter]; exact fun ⟨_, h⟩ ↦ not_isSigmaTopTwoTauOne_shiftCyclePerm hn h
  rw [hins, Finset.card_insert_of_notMem hnot, card_isSigmaTopTwoTauOne hn, Nat.add_comm]

/-- Initial condition at `n = 0`: `|S_0(213, 312 : 213̄)| = 1`. -/
theorem card_chain213And312ToConsec213_zero :
    (chain213And312ToConsec213 0).card = 1 := by decide

/-- Initial condition at `n = 1`: `|S_1(213, 312 : 213̄)| = 1`. -/
theorem card_chain213And312ToConsec213_one :
    (chain213And312ToConsec213 1).card = 1 := by decide

/-- Base case at `n = 2`: `|S_2(213, 312 : 213̄)| = 2`. -/
theorem card_chain213And312ToConsec213_two :
    (chain213And312ToConsec213 2).card = 2 := by decide

/-- Recurrence for `|S_n(213, 312 : 213̄)|` (`3 ≤ n`): `g(n) = g(n - 1) + 2 ^ (n - 3) + 1`. -/
theorem card_chain213And312ToConsec213_rec {n : ℕ} (hn : 3 ≤ n) :
    (chain213And312ToConsec213 n).card =
      (chain213And312ToConsec213 (n - 1)).card + 2 ^ (n - 3) + 1 := by
  rw [card_chain213And312ToConsec213_eq_add_Q (by omega), card_Q1Finset hn, card_Q2Finset hn,
    Nat.add_assoc]

/-- Closed-form enumeration of permutations avoiding the chain `(213, 312 : 213̄)`:
for every `2 ≤ n`, `|S_n(213, 312 : 213̄)| = 2 ^ (n - 2) + n - 1`. -/
theorem card_chain213And312ToConsec213 {n : ℕ} (hn : 2 ≤ n) :
    (chain213And312ToConsec213 n).card = 2 ^ (n - 2) + n - 1 := by
  induction n, hn using Nat.le_induction with
  | base => rw [card_chain213And312ToConsec213_two]; rfl
  | succ m hm ih =>
    rw [card_chain213And312ToConsec213_rec (by omega), show m + 1 - 1 = m by omega, ih,
      show m + 1 - 3 = m - 2 by omega, show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
    omega

/-- Subtraction-free `ℤ`-cast formulation of the enumeration formula for `2 ≤ n`:
`(|S_n(213, 312 : 213̄)| : ℤ) = 2 ^ (n - 2) + n - 1`. -/
theorem natCast_card_chain213And312ToConsec213 {n : ℕ} (hn : 2 ≤ n) :
    ((chain213And312ToConsec213 n).card : ℤ) = (2 : ℤ) ^ (n - 2) + (n : ℤ) - 1 := by
  have hle : 1 ≤ 2 ^ (n - 2) + n := le_trans (by omega : 1 ≤ n) (Nat.le_add_left n (2 ^ (n - 2)))
  rw [card_chain213And312ToConsec213 hn, Nat.cast_sub hle]
  push_cast
  rfl

end Enumeration

/-! ### 7. Concrete non-degenerate checks at `n = 3` and `n = 4` -/

section ConcreteChecks

/-- The unimodal permutation `3421` in `Equiv.Perm (Fin 4)`, whose square `2143` contains
consecutive `213` at index `0` centered on the peak `4`. -/
def perm3421Fin4 : Equiv.Perm (Fin 4) := PatternPerm.perm3421.perm

/-- The unimodal permutation `2341` (`shiftCyclePerm 4`) in `Equiv.Perm (Fin 4)`. -/
def perm2341Fin4 : Equiv.Perm (Fin 4) := PatternPerm.perm2341.perm

/-- The unimodal permutation `2431` in `Equiv.Perm (Fin 4)` (`σ = 2`, `4`, `3`, `τ = ∅`, `1`). -/
def perm2431Fin4 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [2, 4, 3, 1] (by decide) (by decide) (by decide)).perm

/-- The decreasing permutation `4321` in `Equiv.Perm (Fin 4)` (`σ = ∅`, `4`, `3`, `τ = 2`, `1`). -/
def perm4321Fin4 : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [4, 3, 2, 1] (by decide) (by decide) (by decide)).perm

/-- Concrete check at `n = 3`: `|Q_3^1| = 2`, `|Q_3^2| = 2`, and `|S_3(213, 312 : 213̄)| = 4`. -/
theorem example_card_three :
    (Q1Finset 3).card = 2 ∧ (Q2Finset 3).card = 2 ∧
      (chain213And312ToConsec213 3).card = 4 := by decide

/-- Concrete separation check at `n = 4`: `3421` avoids `213` and `312` and ends with `1`, yet its
square contains consecutive `213` at index `0` so `3421 ∉ Q2Finset 4`, whereas
`Q2Finset 4 = {2341, 2431, 4321}`, `|Q_4^1| = 4`, `|Q_4^2| = 3`, and
`|S_4(213, 312 : 213̄)| = 7`. -/
theorem example_q2_and_card_four :
    perm3421Fin4.AvoidsPattern PatternPerm.perm213 ∧
      perm3421Fin4.AvoidsPattern PatternPerm.perm312 ∧
      (perm3421Fin4 ^ 2).HasConsecutivePatternAt PatternPerm.perm213.perm 0 ∧
      perm3421Fin4 ∉ Q2Finset 4 ∧
      perm2341Fin4 = shiftCyclePerm 4 ∧
      IsSigmaTopTwoTauOne perm2431Fin4 ∧
      IsSigmaTopTwoTauOne perm4321Fin4 ∧
      Q2Finset 4 = {perm2341Fin4, perm2431Fin4, perm4321Fin4} ∧
      (Q1Finset 4).card = 4 ∧
      (Q2Finset 4).card = 3 ∧
      (chain213And312ToConsec213 4).card = 7 := by decide

end ConcreteChecks

end Papers.arxiv_2405_03268
