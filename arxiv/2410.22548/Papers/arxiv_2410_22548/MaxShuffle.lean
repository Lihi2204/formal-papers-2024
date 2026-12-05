module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Parlett, "Fixed Point Homing
   Shuffles", arXiv:2410.22548, https://arxiv.org/abs/2410.22548, DOI:
   https://doi.org/10.46298/dmtcs.14653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2410_22548.Unsortables

/-!
# Max Shuffles, Completeness on Sortables, and Minimality of `U_n`

This module formalizes Section 6 intro and Section 6.1 (`main.tex`, lines 627--724) of Jonathan
Parlett, *Fixed Point Homing Shuffles* (`arXiv:2410.22548`, DMTCS vol. 27:1, 2025, DOI
`10.46298/dmtcs.14653`; offline staged source lacks `arxiv_metadata.json` and a `vN` suffix) in
Lean under standard Lean axioms.

## Main declarations

- `IsMaxShuffle`, `isMaxShuffle_iff`, `isMaxShuffle_iff_spec`, `isMaxShuffle_iff_oneLine`,
  `IsMaxShuffle.apply_zero_eq_sup'`, `IsMaxShuffle.apply_zero_eq_max'`,
  `IsMaxShuffle.apply_zero_mem_image_Ioc`, `IsMaxShuffle.exists_mem_Ioc_apply_eq_apply_zero`,
  `IsMaxShuffle.le_apply_zero_of_mem_Ioc`, `IsMaxShuffle.le_apply_zero`,
  `IsMaxShuffle.apply_zero_le_iff`, `IsMaxShuffle.apply_zero_lt_iff`,
  `IsMaxShuffle.apply_zero_ne_of_ne_zero`: max shuffles and front-card extremality.
- `canonicalMaxShuffle`, `isMaxShuffle_canonicalMaxShuffle`,
  `instIsMaxShuffleCanonicalMaxShuffle`, `canonicalMaxShuffle_eq_cycle`: explicit canonical max
  shuffle using at most a transposition or 3-cycle.
- `maxShuffle_eq_of_apply_zero_le_two`, `maxShuffle_eq_of_oneLine_zero_le_three`,
  `maxShuffle_unique_of_le_three`, `altMaxShuffleFour`, `altMaxShuffleFour_isMaxShuffle`,
  `maxShuffle_nonunique_four`, `altMaxShuffle`, `altMaxShuffle_isMaxShuffle`,
  `exists_distinct_maxShuffles_of_four_le`: small-front uniqueness (`w 0 ≤ 2`, `n ≤ 3`) and
  explicit non-uniqueness witnesses for every `n ≥ 4`.
- `apply_zero_le_prefixStabilizedSize`, `prefixMinCut_eq_of_apply_zero_lt`,
  `prefixStabilizedSize_eq_of_lt`, `prefixMinCut_eq_sub_one_of_eq`,
  `prefixStabilizedSize_eq_sub_one_of_eq`, `prefixStabilizedSize_eq_sub_one_of_eq'`,
  `imw_lem_c_counterexample_one`, `imw_lem_c_counterexample_three`: prefix-stabilization evolution
  under max shuffles (`imw-lem`) together with `w 0 = 0` counterexamples and the repaired `w 0 ≠ 0`
  condition.
- `not_mem_homingUnsortables_apply`, `maxShuffle_homingSorts`,
  `not_exists_homingSorts_iff_mem_homingUnsortables`,
  `forall_not_homingSorts_iff_mem_homingUnsortables`: invariance of `S_n \ U_n`, completeness of
  every max shuffle (`mshufSorts`), and minimality of `homingUnsortables n`.

## Source correspondence

- Section 6, Definition `mShuf` and small-front uniqueness (`main.tex`, lines 630--640):
  `IsMaxShuffle`, `isMaxShuffle_iff_spec`, `isMaxShuffle_iff_oneLine`,
  `canonicalMaxShuffle`, `maxShuffle_eq_of_apply_zero_le_two`, `maxShuffle_unique_of_le_three`,
  `maxShuffle_nonunique_four`, `exists_distinct_maxShuffles_of_four_le`.
- Section 6.1, Lemma `imw-lem` (`main.tex`, lines 651--659):
  `apply_zero_le_prefixStabilizedSize`, `prefixMinCut_eq_of_apply_zero_lt`,
  `prefixStabilizedSize_eq_of_lt`, `prefixMinCut_eq_sub_one_of_eq`,
  `prefixStabilizedSize_eq_sub_one_of_eq`, `prefixStabilizedSize_eq_sub_one_of_eq'`,
  `imw_lem_c_counterexample_one`, `imw_lem_c_counterexample_three`.
- Section 6.1, Lemma `nonUn-lem`, Theorem `mshufSorts`, and Corollary (`main.tex`, lines
  646--721): `not_mem_homingUnsortables_apply`, `maxShuffle_homingSorts`,
  `not_exists_homingSorts_iff_mem_homingUnsortables`,
  `forall_not_homingSorts_iff_mem_homingUnsortables`.

## Formalization Notes

- Section 6.1, Lemma `imw-lem` (c) (`arXiv:2410.22548`, `main.tex`, line 657): states "If
  `i_w = k` then `i_{M_w} = k - 1`" without assuming `k > 1` (`w 0 ≠ 0`). Whenever `w 0 = 0`
  (`k = 1`), `i_w = 1 = k` and `M w = w`, so `i_{M_w} = 1 ≠ 0 = k - 1` (not in `[n]`). This
  fails on `n = 1` (`w = 1`, `imw_lem_c_counterexample_one`) and nontrivially on `n = 3`
  (`w = Equiv.swap 1 2`, `imw_lem_c_counterexample_three`). Adding `w 0 ≠ 0` repairs the identity
  (`prefixMinCut_eq_sub_one_of_eq`, `prefixStabilizedSize_eq_sub_one_of_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2410_22548

open Equiv Equiv.Perm Finset Function

/-! ### Section 6: Max shuffles and small-front uniqueness -/

section Section6Def

/-- A fixed-point homing shuffle `M : Perm (Fin n) → Perm (Fin n)` is a *max shuffle* if whenever
`w 0 ≠ 0`, `M w 0` equals the maximum of `w` over the positive prefix `(0, w 0]`. -/
class IsMaxShuffle {n : ℕ} [NeZero n] (M : Perm (Fin n) → Perm (Fin n)) : Prop
    extends IsHomingShuffle M where
  /-- For every non-terminal `w`, `M w 0` is the supremum of `w` on `(0, w 0]`. -/
  apply_zero_eq_sup (w : Perm (Fin n)) (hw : w 0 ≠ 0) :
    M w 0 = (Finset.Ioc 0 (w 0)).sup w

/-- Characterization of `IsMaxShuffle` via the homing-shuffle laws and the front-card maximum. -/
theorem isMaxShuffle_iff {n : ℕ} [NeZero n] (M : Perm (Fin n) → Perm (Fin n)) :
    IsMaxShuffle M ↔
      IsHomingShuffle M ∧
        ∀ w : Perm (Fin n), w 0 ≠ 0 → M w 0 = (Finset.Ioc 0 (w 0)).sup w :=
  ⟨fun h ↦ ⟨h.toIsHomingShuffle, h.apply_zero_eq_sup⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsHomingShuffle := h₁, apply_zero_eq_sup := h₂ }⟩

namespace IsMaxShuffle

variable {n : ℕ} [NeZero n] {M : Perm (Fin n) → Perm (Fin n)}

/-- For every `w` (including `w 0 = 0`), `M w 0 = (Finset.Ioc 0 (w 0)).sup w`. -/
theorem apply_zero_eq_sup' (hM : IsMaxShuffle M) (w : Perm (Fin n)) :
    M w 0 = (Finset.Ioc 0 (w 0)).sup w := by
  by_cases hw : w 0 = 0
  · rw [hM.toIsHomingShuffle.apply_eq_self_of_apply_zero hw, hw]
    rw [Finset.Ioc_self, Finset.sup_empty]
    rfl
  · exact hM.apply_zero_eq_sup w hw

/-- Characterization of `M w 0` as `Finset.max'` over `(Finset.Ioc 0 (w 0)).image w`. -/
theorem apply_zero_eq_max' (hM : IsMaxShuffle M) {w : Perm (Fin n)} (hw : w 0 ≠ 0)
    (hne : ((Finset.Ioc 0 (w 0)).image w).Nonempty :=
      Finset.Nonempty.image
        ⟨w 0, Finset.mem_Ioc.mpr ⟨Fin.pos_iff_ne_zero.mpr hw, le_rfl⟩⟩ w) :
    M w 0 = ((Finset.Ioc 0 (w 0)).image w).max' hne := by
  rw [hM.apply_zero_eq_sup w hw, Finset.max'_eq_sup', Finset.sup'_eq_sup,
    Finset.sup_image, Function.id_comp]

/-- When `w 0 ≠ 0`, `M w 0` lies in the image of `(0, w 0]` under `w`. -/
theorem apply_zero_mem_image_Ioc (hM : IsMaxShuffle M) {w : Perm (Fin n)} (hw : w 0 ≠ 0) :
    M w 0 ∈ (Finset.Ioc 0 (w 0)).image w := by
  rw [hM.apply_zero_eq_max' hw]
  exact Finset.max'_mem _ _

/-- When `w 0 ≠ 0`, `M w 0` is attained by `w i` for some `i ∈ Finset.Ioc 0 (w 0)`. -/
theorem exists_mem_Ioc_apply_eq_apply_zero (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hw : w 0 ≠ 0) : ∃ i ∈ Finset.Ioc 0 (w 0), w i = M w 0 :=
  Finset.mem_image.mp (hM.apply_zero_mem_image_Ioc hw)

/-- Every `i ∈ Finset.Ioc 0 (w 0)` satisfies `w i ≤ M w 0`. -/
theorem le_apply_zero_of_mem_Ioc (hM : IsMaxShuffle M) {w : Perm (Fin n)} {i : Fin n}
    (hi : i ∈ Finset.Ioc 0 (w 0)) : w i ≤ M w 0 := by
  rw [hM.apply_zero_eq_sup' w]
  exact Finset.le_sup hi

/-- Every `0 < i ≤ w 0` satisfies `w i ≤ M w 0`. -/
theorem le_apply_zero (hM : IsMaxShuffle M) {w : Perm (Fin n)} {i : Fin n}
    (hi0 : 0 < i) (hiw : i ≤ w 0) : w i ≤ M w 0 :=
  hM.le_apply_zero_of_mem_Ioc (Finset.mem_Ioc.mpr ⟨hi0, hiw⟩)

/-- Upper-bound characterization of `M w 0`. -/
theorem apply_zero_le_iff (hM : IsMaxShuffle M) (w : Perm (Fin n)) (x : Fin n) :
    M w 0 ≤ x ↔ ∀ i ∈ Finset.Ioc 0 (w 0), w i ≤ x := by
  rw [hM.apply_zero_eq_sup' w, Finset.sup_le_iff]

/-- Strict upper-bound characterization of `M w 0` when `w 0 ≠ 0`. -/
theorem apply_zero_lt_iff (hM : IsMaxShuffle M) {w : Perm (Fin n)} (hw : w 0 ≠ 0) (x : Fin n) :
    M w 0 < x ↔ ∀ i ∈ Finset.Ioc 0 (w 0), w i < x := by
  rw [hM.apply_zero_eq_max' hw, Finset.max'_lt_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- A max shuffle never keeps a nonzero front card at position `0`. -/
theorem apply_zero_ne_of_ne_zero (hM : IsMaxShuffle M) {w : Perm (Fin n)} (hw : w 0 ≠ 0) :
    M w 0 ≠ w 0 := by
  obtain ⟨i, hi, hwi⟩ := hM.exists_mem_Ioc_apply_eq_apply_zero hw
  intro heq
  have hi0 : i = 0 := w.injective (hwi.trans heq)
  exact (Finset.mem_Ioc.mp hi).1.ne' hi0

end IsMaxShuffle

/-- Equivalence between `IsMaxShuffle M` and the paper's front-card `Finset.max'` definition over
`(0, w 0]`. -/
theorem isMaxShuffle_iff_spec {n : ℕ} [NeZero n] (M : Perm (Fin n) → Perm (Fin n)) :
    IsMaxShuffle M ↔
      IsHomingShuffle M ∧
        ∀ (w : Perm (Fin n)) (hw : w 0 ≠ 0),
          M w 0 =
            ((Finset.Ioc 0 (w 0)).image w).max'
              (Finset.Nonempty.image
                ⟨w 0, Finset.mem_Ioc.mpr ⟨Fin.pos_iff_ne_zero.mpr hw, le_rfl⟩⟩ w) := by
  rw [isMaxShuffle_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun w ↦ forall_congr' fun hw ↦ ?_
  have hsup :
      ((Finset.Ioc 0 (w 0)).image w).max'
          (Finset.Nonempty.image
            ⟨w 0, Finset.mem_Ioc.mpr ⟨Fin.pos_iff_ne_zero.mpr hw, le_rfl⟩⟩ w) =
        (Finset.Ioc 0 (w 0)).sup w := by
    rw [Finset.max'_eq_sup', Finset.sup'_eq_sup, Finset.sup_image, Function.id_comp]
  rw [hsup]

/-- 1-based one-line characterization of `IsMaxShuffle M` using the `[2, k]` prefix image maximum
where `k = w 0 + 1`. -/
theorem isMaxShuffle_iff_oneLine {n : ℕ} [NeZero n] (M : Perm (Fin n) → Perm (Fin n)) :
    IsMaxShuffle M ↔
      IsHomingShuffle M ∧
        ∀ (w : Perm (Fin n)) (hw : w 0 ≠ 0),
          oneLine (M w) 0 =
            ((Finset.univ.filter fun i : Fin n ↦
                i.1 + 1 ∈ Finset.Icc 2 ((w 0 : ℕ) + 1)).image (oneLine w)).max'
              (Finset.Nonempty.image ⟨w 0, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
                have hpos : 1 ≤ (w 0 : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw)
                omega⟩ (oneLine w)) := by
  rw [isMaxShuffle_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun w ↦ forall_congr' fun hw ↦ ?_
  have hfilt : (Finset.univ.filter fun i : Fin n ↦
      i.1 + 1 ∈ Finset.Icc 2 ((w 0 : ℕ) + 1)) = Finset.Ioc 0 (w 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_Ioc,
      Fin.lt_def, Fin.le_iff_val_le_val, Fin.val_zero]
    omega
  have hsup : ((Finset.univ.filter fun i : Fin n ↦
        i.1 + 1 ∈ Finset.Icc 2 ((w 0 : ℕ) + 1)).image (oneLine w)).max'
      (Finset.Nonempty.image ⟨w 0, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
        have hpos : 1 ≤ (w 0 : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw)
        omega⟩ (oneLine w)) = (((Finset.Ioc 0 (w 0)).sup w : Fin n) : ℕ) + 1 := by
    rw [Finset.max'_eq_sup', Finset.sup'_eq_sup, Finset.sup_image]
    simp_rw [hfilt]
    change (Finset.Ioc 0 (w 0)).sup (fun i ↦ (w i : ℕ) + 1) =
      (((Finset.Ioc 0 (w 0)).sup w : Fin n) : ℕ) + 1
    have hne : (Finset.Ioc 0 (w 0)).Nonempty :=
      ⟨w 0, Finset.mem_Ioc.mpr ⟨Fin.pos_iff_ne_zero.mpr hw, le_rfl⟩⟩
    obtain ⟨j, hj, hsup_w⟩ := Finset.exists_mem_eq_sup (Finset.Ioc 0 (w 0)) hne w
    refine le_antisymm (Finset.sup_le fun i hi ↦ ?_) ?_
    · have hle : w i ≤ (Finset.Ioc 0 (w 0)).sup w := Finset.le_sup hi
      exact Nat.succ_le_succ (Fin.le_iff_val_le_val.mp hle)
    · have hle : (w j : ℕ) + 1 ≤ (Finset.Ioc 0 (w 0)).sup (fun i ↦ (w i : ℕ) + 1) :=
        Finset.le_sup (f := fun i ↦ (w i : ℕ) + 1) hj
      rw [← hsup_w] at hle
      exact hle
  rw [hsup, oneLine_apply]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext (Nat.succ.inj h)⟩

/-- The *canonical max shuffle* `canonicalMaxShuffle w` fixes `w` if `w 0 = 0`; otherwise, setting
`k := w 0` and `k' := (Finset.Ioc 0 k).sup w`, it left-multiplies `w` by the transposition
`Equiv.swap k k'` if `k' = w k` and by the 3-cycle `Equiv.swap (w k) k * Equiv.swap k k'`
sending `w k ↦ k ↦ k' ↦ w k` otherwise. -/
def canonicalMaxShuffle {n : ℕ} [NeZero n] (w : Perm (Fin n)) : Perm (Fin n) :=
  if w 0 = 0 then w
  else
    let k := w 0
    let k' := (Finset.Ioc 0 k).sup w
    if k' = w k then Equiv.swap k k' * w
    else (Equiv.swap (w k) k * Equiv.swap k k') * w

theorem canonicalMaxShuffle_def {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    canonicalMaxShuffle w =
      if w 0 = 0 then w
      else
        let k := w 0
        let k' := (Finset.Ioc 0 k).sup w
        if k' = w k then Equiv.swap k k' * w
        else (Equiv.swap (w k) k * Equiv.swap k k') * w := rfl

/-- When `w 0 = 0`, `canonicalMaxShuffle w = w`. -/
theorem canonicalMaxShuffle_apply_of_apply_zero {n : ℕ} [NeZero n] {w : Perm (Fin n)}
    (hw : w 0 = 0) : canonicalMaxShuffle w = w := by
  rw [canonicalMaxShuffle_def, ite_eq_left hw]

private lemma mem_Ioc_zero_apply_sup {n : ℕ} [NeZero n] {w : Perm (Fin n)} (hw : w 0 ≠ 0) :
    ∃ j ∈ Finset.Ioc 0 (w 0), (Finset.Ioc 0 (w 0)).sup w = w j := by
  have hne : (Finset.Ioc 0 (w 0)).Nonempty :=
    ⟨w 0, Finset.mem_Ioc.mpr ⟨Fin.pos_iff_ne_zero.mpr hw, le_rfl⟩⟩
  exact Finset.exists_mem_eq_sup (Finset.Ioc 0 (w 0)) hne w

/-- The front card after one step of `canonicalMaxShuffle` equals `(Finset.Ioc 0 (w 0)).sup w`. -/
@[simp] theorem canonicalMaxShuffle_apply_zero {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    canonicalMaxShuffle w 0 = (Finset.Ioc 0 (w 0)).sup w := by
  by_cases hw : w 0 = 0
  · rw [canonicalMaxShuffle_apply_of_apply_zero hw, hw]
    rw [Finset.Ioc_self, Finset.sup_empty]
    rfl
  · rw [canonicalMaxShuffle_def, ite_eq_right hw]
    dsimp only
    set k := w 0
    set k' := (Finset.Ioc 0 k).sup w
    obtain ⟨j, hj, hkj⟩ := mem_Ioc_zero_apply_sup hw
    have hj0 : j ≠ 0 := (Finset.mem_Ioc.mp hj).1.ne'
    have hkk' : k ≠ k' := fun h ↦ hj0 (w.injective (hkj.symm.trans h.symm))
    split_ifs with hwk
    · rw [Perm.mul_apply]
      change Equiv.swap k k' k = k'
      exact Equiv.swap_apply_left k k'
    · rw [Perm.mul_apply]
      change Equiv.swap (w k) k (Equiv.swap k k' k) = k'
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwk hkk'.symm]

/-- `canonicalMaxShuffle w` places `w 0` at position `w 0`. -/
@[simp] theorem canonicalMaxShuffle_apply_apply_zero {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    canonicalMaxShuffle w (w 0) = w 0 := by
  by_cases hw : w 0 = 0
  · rw [canonicalMaxShuffle_apply_of_apply_zero hw, hw]
    exact hw
  · rw [canonicalMaxShuffle_def, ite_eq_right hw]
    dsimp only
    set k := w 0
    set k' := (Finset.Ioc 0 k).sup w
    have hwk_ne_k : w k ≠ k := fun h ↦ hw (w.injective h)
    split_ifs with hwk
    · simp [Perm.mul_apply, ← hwk]
    · simp only [Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hwk_ne_k (Ne.symm hwk), Equiv.swap_apply_left]

private lemma canonicalMaxShuffle_apply_of_gt {n : ℕ} [NeZero n] (w : Perm (Fin n)) {i : Fin n}
    (hi : w 0 < i) : canonicalMaxShuffle w i = w i := by
  by_cases hw : w 0 = 0
  · rw [canonicalMaxShuffle_apply_of_apply_zero hw]
  · rw [canonicalMaxShuffle_def, ite_eq_right hw]
    dsimp only
    set k := w 0
    set k' := (Finset.Ioc 0 k).sup w
    obtain ⟨j, hj, hkj⟩ := mem_Ioc_zero_apply_sup hw
    have hi0 : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le k) hi).ne'
    have hik : i ≠ k := hi.ne'
    have hij : i ≠ j := fun h ↦ (Finset.mem_Ioc.mp (h ▸ hj)).2.not_gt hi
    have hwi_ne_k : w i ≠ k := fun h ↦ hi0 (w.injective h)
    have hwi_ne_wk : w i ≠ w k := fun h ↦ hik (w.injective h)
    have hwi_ne_k' : w i ≠ k' := fun h ↦ hij (w.injective (h.trans hkj))
    split_ifs with hwk
    · simp only [Perm.mul_apply]
      exact Equiv.swap_apply_of_ne_of_ne hwi_ne_k hwi_ne_k'
    · simp only [Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hwi_ne_k hwi_ne_k',
        Equiv.swap_apply_of_ne_of_ne hwi_ne_wk hwi_ne_k]

/-- `canonicalMaxShuffle` is a max shuffle on `Perm (Fin n)`. -/
theorem isMaxShuffle_canonicalMaxShuffle {n : ℕ} [NeZero n] :
    IsMaxShuffle (canonicalMaxShuffle (n := n)) where
  apply_apply_zero := canonicalMaxShuffle_apply_apply_zero
  apply_of_gt w {_} hi := canonicalMaxShuffle_apply_of_gt w hi
  apply_zero_eq_sup w _ := canonicalMaxShuffle_apply_zero w

instance instIsMaxShuffleCanonicalMaxShuffle {n : ℕ} [NeZero n] :
    IsMaxShuffle (canonicalMaxShuffle (n := n)) :=
  isMaxShuffle_canonicalMaxShuffle

/-- Explicit transposition/3-cycle product characterization of `canonicalMaxShuffle`. -/
theorem canonicalMaxShuffle_eq_cycle {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    canonicalMaxShuffle w =
      if w 0 = 0 then w
      else
        let k := w 0
        let k' := (Finset.Ioc 0 k).sup w
        if k' = w k then Equiv.swap (w k) k * w
        else (Equiv.swap (w k) k * Equiv.swap k k') * w := by
  rw [canonicalMaxShuffle_def]
  by_cases hw : w 0 = 0
  · rw [ite_eq_left hw, ite_eq_left hw]
  · rw [ite_eq_right hw, ite_eq_right hw]
    dsimp only
    by_cases hwk : (Finset.Ioc 0 (w 0)).sup w = w (w 0)
    · rw [ite_eq_left hwk, ite_eq_left hwk, hwk, Equiv.swap_comm]
    · rw [ite_eq_right hwk, ite_eq_right hwk]

private lemma perm_eq_of_forall_ne_eq {n : ℕ} (f g : Perm (Fin n)) (a : Fin n)
    (h : ∀ j : Fin n, j ≠ a → f j = g j) : f = g := by
  refine Perm.ext fun i ↦ ?_
  by_cases hi : i = a
  · subst hi
    have hgj : g.symm (f i) = i := by
      by_contra hne
      have h1 := h (g.symm (f i)) hne
      rw [g.apply_symm_apply] at h1
      exact hne (f.injective h1)
    calc
      f i = g (g.symm (f i)) := (g.apply_symm_apply _).symm
      _ = g i := congrArg g hgj
  · exact h i hi

/-- Any two max shuffles agree on every permutation with `w 0 ≤ 2` (1-based `w(1) ∈ {1, 2, 3}`). -/
theorem maxShuffle_eq_of_apply_zero_le_two {n : ℕ} [NeZero n]
    {M₁ M₂ : Perm (Fin n) → Perm (Fin n)} (hM₁ : IsMaxShuffle M₁) (hM₂ : IsMaxShuffle M₂)
    {w : Perm (Fin n)} (hw : (w 0 : ℕ) ≤ 2) : M₁ w = M₂ w := by
  by_cases hw0 : w 0 = 0
  · rw [hM₁.toIsHomingShuffle.apply_eq_self_of_apply_zero hw0,
      hM₂.toIsHomingShuffle.apply_eq_self_of_apply_zero hw0]
  · have hpos : 1 ≤ (w 0 : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw0)
    rcases Nat.lt_or_eq_of_le hw with hlt2 | heq2
    · have h1 : (w 0 : ℕ) = 1 := by omega
      refine Perm.ext fun i ↦ ?_
      rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hi0
      · rw [hM₁.apply_zero_eq_sup' w, hM₂.apply_zero_eq_sup' w]
      · by_cases hik : w 0 < i
        · rw [hM₁.toIsHomingShuffle.apply_of_gt w hik, hM₂.toIsHomingShuffle.apply_of_gt w hik]
        · have hi_le : i ≤ w 0 := not_lt.mp hik
          have hi_eq : i = w 0 := Fin.ext (by
            have h1' := Fin.lt_def.mp hi0
            have h2' := Fin.le_iff_val_le_val.mp hi_le
            change 0 < i.1 at h1'
            omega)
          rw [hi_eq, hM₁.toIsHomingShuffle.apply_apply_zero w,
            hM₂.toIsHomingShuffle.apply_apply_zero w]
    · have h1lt : 1 < n := lt_of_lt_of_le (by omega) (heq2 ▸ (w 0).isLt)
      let one : Fin n := ⟨1, h1lt⟩
      refine perm_eq_of_forall_ne_eq (M₁ w) (M₂ w) one fun j hj ↦ ?_
      rcases eq_or_lt_of_le (Fin.zero_le j) with rfl | hj0
      · rw [hM₁.apply_zero_eq_sup' w, hM₂.apply_zero_eq_sup' w]
      · rcases lt_trichotomy j (w 0) with hjlt | rfl | hjgt
        · exfalso
          apply hj
          ext
          have hj0' := Fin.lt_def.mp hj0
          have hjlt' := Fin.lt_def.mp hjlt
          dsimp [one]
          omega
        · rw [hM₁.toIsHomingShuffle.apply_apply_zero w, hM₂.toIsHomingShuffle.apply_apply_zero w]
        · rw [hM₁.toIsHomingShuffle.apply_of_gt w hjgt, hM₂.toIsHomingShuffle.apply_of_gt w hjgt]

/-- 1-based formulation of small-front uniqueness: max shuffles agree whenever `oneLine w 0 ≤ 3`. -/
theorem maxShuffle_eq_of_oneLine_zero_le_three {n : ℕ} [NeZero n]
    {M₁ M₂ : Perm (Fin n) → Perm (Fin n)} (hM₁ : IsMaxShuffle M₁) (hM₂ : IsMaxShuffle M₂)
    {w : Perm (Fin n)} (hw : oneLine w 0 ≤ 3) : M₁ w = M₂ w :=
  maxShuffle_eq_of_apply_zero_le_two hM₁ hM₂ (by rw [oneLine_apply] at hw; omega)

/-- For `n ≤ 3`, every permutation satisfies `w 0 ≤ 2`, so the max shuffle on `Perm (Fin n)` is
unique. -/
theorem maxShuffle_unique_of_le_three {n : ℕ} [NeZero n] (hn : n ≤ 3)
    {M₁ M₂ : Perm (Fin n) → Perm (Fin n)} (hM₁ : IsMaxShuffle M₁) (hM₂ : IsMaxShuffle M₂) :
    M₁ = M₂ := by
  funext w
  exact maxShuffle_eq_of_apply_zero_le_two hM₁ hM₂ (by have := (w 0).isLt; omega)

/-- An alternative max shuffle on `Perm (Fin 4)` that agrees with `canonicalMaxShuffle` everywhere
except on `Equiv.swap 0 3 * Equiv.swap 2 3` (1-based `(4, 2, 1, 3)`), where it swaps positions
`1` and `2` of the output. -/
def altMaxShuffleFour (w : Perm (Fin 4)) : Perm (Fin 4) :=
  if w = Equiv.swap 0 3 * Equiv.swap 2 3 then canonicalMaxShuffle w * Equiv.swap 1 2
  else canonicalMaxShuffle w

theorem altMaxShuffleFour_def (w : Perm (Fin 4)) :
    altMaxShuffleFour w =
      if w = Equiv.swap 0 3 * Equiv.swap 2 3 then canonicalMaxShuffle w * Equiv.swap 1 2
      else canonicalMaxShuffle w := rfl

/-- `altMaxShuffleFour` is a max shuffle on `Perm (Fin 4)`. -/
theorem altMaxShuffleFour_isMaxShuffle : IsMaxShuffle altMaxShuffleFour := by
  let w₀ : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 2 3
  refine
    { apply_apply_zero := fun w ↦ ?_
      apply_of_gt := fun w {i} hi ↦ ?_
      apply_zero_eq_sup := fun w hw ↦ ?_ }
  · by_cases hw : w = w₀
    · subst hw
      rw [altMaxShuffleFour_def, ite_eq_left rfl]
      decide
    · rw [altMaxShuffleFour_def, ite_eq_right hw]
      exact isMaxShuffle_canonicalMaxShuffle.apply_apply_zero w
  · by_cases hw : w = w₀
    · subst hw
      have hw0 : w₀ 0 = 3 := by decide
      rw [hw0] at hi
      exfalso
      omega
    · rw [altMaxShuffleFour_def, ite_eq_right hw]
      exact isMaxShuffle_canonicalMaxShuffle.apply_of_gt w hi
  · by_cases hweq : w = w₀
    · subst hweq
      rw [altMaxShuffleFour_def, ite_eq_left rfl, Perm.mul_apply,
        show Equiv.swap (1 : Fin 4) 2 0 = 0 from rfl]
      exact isMaxShuffle_canonicalMaxShuffle.apply_zero_eq_sup w₀ hw
    · rw [altMaxShuffleFour_def, ite_eq_right hweq]
      exact isMaxShuffle_canonicalMaxShuffle.apply_zero_eq_sup w hw

/-- Concrete `S_4` non-uniqueness witness when `w 0 = 3` (1-based `w(1) = 4`): on
`w₀ = (4, 2, 1, 3)`, `canonicalMaxShuffle` yields `(3, 2, 1, 4)` while `altMaxShuffleFour` yields
`(3, 1, 2, 4)`. -/
theorem maxShuffle_nonunique_four :
    let w₀ : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 2 3
    IsMaxShuffle altMaxShuffleFour ∧
      oneLineList w₀ = [4, 2, 1, 3] ∧
      oneLineList (canonicalMaxShuffle w₀) = [3, 2, 1, 4] ∧
      oneLineList (altMaxShuffleFour w₀) = [3, 1, 2, 4] ∧
      altMaxShuffleFour w₀ ≠ canonicalMaxShuffle w₀ ∧
      altMaxShuffleFour ≠ canonicalMaxShuffle := by
  let w₀ : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 2 3
  have h1 : oneLineList w₀ = [4, 2, 1, 3] := by decide
  have h2 : oneLineList (canonicalMaxShuffle w₀) = [3, 2, 1, 4] := by decide
  have h3 : oneLineList (altMaxShuffleFour w₀) = [3, 1, 2, 4] := by
    rw [altMaxShuffleFour_def, ite_eq_left rfl]
    decide
  have h4 : altMaxShuffleFour w₀ ≠ canonicalMaxShuffle w₀ := by
    intro heq
    have hl := congrArg oneLineList heq
    rw [h3, h2] at hl
    contradiction
  have h5 : altMaxShuffleFour ≠ canonicalMaxShuffle := fun heq ↦ h4 (congrFun heq w₀)
  exact ⟨altMaxShuffleFour_isMaxShuffle, h1, h2, h3, h4, h5⟩

/-- For any `n ≥ 4`, an explicit alternative max shuffle differing from `canonicalMaxShuffle`
on the permutation sending `0 ↦ 3`, `1 ↦ 1`, `2 ↦ 0`, `3 ↦ 2`, and fixing `i ≥ 4`. -/
def altMaxShuffle {n : ℕ} [NeZero n] (hn : 4 ≤ n) (w : Perm (Fin n)) : Perm (Fin n) :=
  let w₀ : Perm (Fin n) :=
    Equiv.swap 0 ⟨3, by omega⟩ * Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩
  if w = w₀ then canonicalMaxShuffle w * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  else canonicalMaxShuffle w

theorem altMaxShuffle_def {n : ℕ} [NeZero n] (hn : 4 ≤ n) (w : Perm (Fin n)) :
    altMaxShuffle hn w =
      let w₀ : Perm (Fin n) :=
        Equiv.swap 0 ⟨3, by omega⟩ * Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩
      if w = w₀ then canonicalMaxShuffle w * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
      else canonicalMaxShuffle w := rfl

private lemma swap_witness_apply_zero {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    (Equiv.swap (0 : Fin n) ⟨3, by omega⟩ *
        Equiv.swap (⟨2, by omega⟩ : Fin n) ⟨3, by omega⟩) 0 =
      (⟨3, by omega⟩ : Fin n) := by
  have h02 : (0 : Fin n) ≠ ⟨2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h03 : (0 : Fin n) ≠ ⟨3, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02 h03, Equiv.swap_apply_left]

/-- For every `n ≥ 4`, `altMaxShuffle hn` is a max shuffle on `Perm (Fin n)`. -/
theorem altMaxShuffle_isMaxShuffle {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    IsMaxShuffle (altMaxShuffle hn) := by
  let w₀ : Perm (Fin n) :=
    Equiv.swap 0 ⟨3, by omega⟩ * Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩
  let s : Perm (Fin n) := Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩
  have hs0 : s 0 = 0 := Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  have hs3 : s ⟨3, by omega⟩ = ⟨3, by omega⟩ := Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  have hs_gt : ∀ {i : Fin n}, (⟨3, by omega⟩ : Fin n) < i → s i = i := fun {i} hi ↦ by
    have hi' := Fin.lt_def.mp hi
    dsimp at hi'
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  refine
    { apply_apply_zero := fun w ↦ ?_
      apply_of_gt := fun w {i} hi ↦ ?_
      apply_zero_eq_sup := fun w hw ↦ ?_ }
  · by_cases hweq : w = w₀
    · subst hweq
      have hw0 : w₀ 0 = ⟨3, by omega⟩ := swap_witness_apply_zero hn
      rw [altMaxShuffle_def, ite_eq_left rfl, Perm.mul_apply, hw0, hs3, ← hw0,
        canonicalMaxShuffle_apply_apply_zero]
    · rw [altMaxShuffle_def, ite_eq_right hweq]
      exact isMaxShuffle_canonicalMaxShuffle.apply_apply_zero w
  · by_cases hweq : w = w₀
    · subst hweq
      have hw0 : w₀ 0 = ⟨3, by omega⟩ := swap_witness_apply_zero hn
      have hi' : (⟨3, by omega⟩ : Fin n) < i := by rw [← hw0]; exact hi
      rw [altMaxShuffle_def, ite_eq_left rfl, Perm.mul_apply, hs_gt hi']
      exact isMaxShuffle_canonicalMaxShuffle.apply_of_gt w₀ hi
    · rw [altMaxShuffle_def, ite_eq_right hweq]
      exact isMaxShuffle_canonicalMaxShuffle.apply_of_gt w hi
  · by_cases hweq : w = w₀
    · subst hweq
      rw [altMaxShuffle_def, ite_eq_left rfl, Perm.mul_apply, hs0]
      exact isMaxShuffle_canonicalMaxShuffle.apply_zero_eq_sup w₀ hw
    · rw [altMaxShuffle_def, ite_eq_right hweq]
      exact isMaxShuffle_canonicalMaxShuffle.apply_zero_eq_sup w hw

/-- For every `n ≥ 4`, there exist at least two distinct max shuffles on `Perm (Fin n)`. -/
theorem exists_distinct_maxShuffles_of_four_le {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ∃ M₁ M₂ : Perm (Fin n) → Perm (Fin n),
      IsMaxShuffle M₁ ∧ IsMaxShuffle M₂ ∧ M₁ ≠ M₂ := by
  refine ⟨altMaxShuffle hn, canonicalMaxShuffle, altMaxShuffle_isMaxShuffle hn,
    isMaxShuffle_canonicalMaxShuffle, fun heq ↦ ?_⟩
  let w₀ : Perm (Fin n) :=
    Equiv.swap 0 ⟨3, by omega⟩ * Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩
  have h1 := congrArg (fun M ↦ M w₀ ⟨1, by omega⟩) heq
  rw [altMaxShuffle_def, ite_eq_left rfl, Perm.mul_apply, Equiv.swap_apply_left] at h1
  have h12 : (⟨2, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
    (canonicalMaxShuffle w₀).injective h1
  have := congrArg Fin.val h12
  dsimp at this
  omega

end Section6Def

/-! ### Section 6.1: Max shuffles sort everything outside `homingUnsortables n` -/

section Section61Completeness

/-- 1-based prefix-stabilization lower bound: `(w 0 : ℕ) + 1 ≤ w.prefixStabilizedSize`. -/
theorem apply_zero_le_prefixStabilizedSize {n : ℕ} [NeZero n] (w : Perm (Fin n)) :
    (w 0 : ℕ) + 1 ≤ w.prefixStabilizedSize := by
  rw [prefixStabilizedSize_def]
  exact Nat.succ_le_succ (Fin.le_iff_val_le_val.mp (apply_zero_le_prefixMinCut w))

/-- When `w 0 < w.prefixMinCut`, any max shuffle preserves `w.prefixMinCut`. -/
theorem prefixMinCut_eq_of_apply_zero_lt {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hw : w 0 < w.prefixMinCut) : (M w).prefixMinCut = w.prefixMinCut := by
  refine le_antisymm (prefixMinCut_apply_le hM.toIsHomingShuffle w) ?_
  by_contra hlt
  set m := (M w).prefixMinCut
  have hm_lt : m < w.prefixMinCut := not_le.mp hlt
  rcases le_or_gt (w 0) m with hwm | hmw
  · have himg : (Finset.Iic m).image w = Finset.Iic m := by
      rw [← prop1_prefix_closed hM.toIsHomingShuffle w hwm, image_Iic_prefixMinCut (M w)]
    have hle : w.prefixMinCut ≤ m :=
      prefixMinCut_le_of_forall ((image_Iic_eq_iff_forall_le w m).mp himg)
    exact hm_lt.not_ge hle
  · have hm0 : M w 0 ≤ m := apply_zero_le_prefixMinCut (M w)
    have hlt_k : M w 0 < w 0 := lt_of_le_of_lt hm0 hmw
    have hstab : ∀ x ≤ w 0, w x ≤ w 0 := by
      intro x hx
      rcases eq_or_lt_of_le (Fin.zero_le x) with rfl | hx0
      · exact le_rfl
      · have hmem : x ∈ Finset.Ioc 0 (w 0) := Finset.mem_Ioc.mpr ⟨hx0, hx⟩
        exact le_of_lt (lt_of_le_of_lt (hM.le_apply_zero_of_mem_Ioc hmem) hlt_k)
    exact hw.not_ge (prefixMinCut_le_of_forall hstab)

/-- 1-based prefix-stabilization invariance when `(w 0 : ℕ) + 1 < w.prefixStabilizedSize`. -/
theorem prefixStabilizedSize_eq_of_lt {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hw : (w 0 : ℕ) + 1 < w.prefixStabilizedSize) :
    (M w).prefixStabilizedSize = w.prefixStabilizedSize := by
  rw [prefixStabilizedSize_def] at hw
  simp only [prefixStabilizedSize_def,
    prefixMinCut_eq_of_apply_zero_lt hM (w := w) (Fin.lt_def.mpr (by omega))]

/-- When `w.prefixMinCut = w 0` and `w 0 ≠ 0`, a max shuffle drops `prefixMinCut` by `1`
(and moves `w 0 - 1` to the front). -/
theorem prefixMinCut_eq_sub_one_of_eq {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hcut : w.prefixMinCut = w 0) (hw0 : w 0 ≠ 0) :
    (M w).prefixMinCut = w 0 - 1 := by
  set k := w 0
  have hik : (Finset.Iic k).image w = Finset.Iic k := by
    rw [← hcut, image_Iic_prefixMinCut w]
  have hsub1 : (M w).prefixMinCut ≤ k - 1 := by
    refine prefixMinCut_le_of_forall ((image_Iic_eq_iff_forall_le (M w) (k - 1)).mp ?_)
    rw [Fin.Iic_sub_one_eq_Iio (Fin.pos_iff_ne_zero.mpr hw0),
      prop1_prefix_open hM.toIsHomingShuffle w, hik]
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_Iic, Finset.mem_singleton,
      lt_iff_le_and_ne]
    rfl
  have hk_sub_lt : k - 1 < k := by
    rw [Fin.lt_def, Fin.val_sub_one_of_ne_zero hw0]
    have := Fin.pos_iff_ne_zero.mpr hw0
    omega
  have hk_sub_mem : k - 1 ∈ (Finset.Iic k).image w := by
    rw [hik, Finset.mem_Iic]
    exact hk_sub_lt.le
  obtain ⟨x, hx, hwx⟩ := Finset.mem_image.mp hk_sub_mem
  have hx0 : x ≠ 0 := fun h0 ↦ hk_sub_lt.ne (hwx.symm.trans (h0 ▸ rfl))
  have hmem : x ∈ Finset.Ioc 0 k :=
    Finset.mem_Ioc.mpr ⟨Fin.pos_iff_ne_zero.mpr hx0, Finset.mem_Iic.mp hx⟩
  have hle_M0 : k - 1 ≤ M w 0 := hwx ▸ hM.le_apply_zero_of_mem_Ioc hmem
  exact le_antisymm hsub1 (le_trans hle_M0 (apply_zero_le_prefixMinCut (M w)))

/-- When `w.prefixStabilizedSize = (w 0 : ℕ) + 1` and `w 0 ≠ 0` (i.e. `1 < (w 0 : ℕ) + 1`),
a max shuffle gives `(M w).prefixStabilizedSize = (w 0 : ℕ)`. -/
theorem prefixStabilizedSize_eq_sub_one_of_eq {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hcut : w.prefixStabilizedSize = (w 0 : ℕ) + 1) (hw0 : w 0 ≠ 0) :
    (M w).prefixStabilizedSize = (w 0 : ℕ) := by
  have hmin : w.prefixMinCut = w 0 := by
    ext
    rw [prefixStabilizedSize_def] at hcut
    omega
  rw [prefixStabilizedSize_def, prefixMinCut_eq_sub_one_of_eq hM hmin hw0,
    Fin.val_sub_one_of_ne_zero hw0]
  have hpos : 1 ≤ (w 0 : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw0)
  omega

/-- Equivalent subtraction form of `prefixStabilizedSize_eq_sub_one_of_eq`. -/
theorem prefixStabilizedSize_eq_sub_one_of_eq' {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hcut : w.prefixStabilizedSize = (w 0 : ℕ) + 1) (hw0 : w 0 ≠ 0) :
    (M w).prefixStabilizedSize = w.prefixStabilizedSize - 1 := by
  rw [prefixStabilizedSize_eq_sub_one_of_eq hM hcut hw0, hcut, Nat.add_sub_cancel]

/-- Counterexample in `S_1` (`w = 1`) showing that the prefix-stabilization drop requires
`w 0 ≠ 0`: `w.prefixStabilizedSize = (w 0 : ℕ) + 1 = 1`, yet `(M w).prefixStabilizedSize = 1 ≠ 0`
for every max shuffle `M` (including `canonicalMaxShuffle`). -/
theorem imw_lem_c_counterexample_one :
    let w : Perm (Fin 1) := 1
    w.prefixStabilizedSize = (w 0 : ℕ) + 1 ∧
      (canonicalMaxShuffle w).prefixStabilizedSize = 1 ∧
      (w 0 : ℕ) = 0 ∧
      (canonicalMaxShuffle w).prefixStabilizedSize ≠ (w 0 : ℕ) ∧
      ∀ (M : Perm (Fin 1) → Perm (Fin 1)), IsMaxShuffle M →
        (M w).prefixStabilizedSize ≠ w.prefixStabilizedSize - 1 ∧
        ¬ ∃ m : ℕ, (M w).prefixStabilizedSize = m ∧ m + 1 = w.prefixStabilizedSize := by
  let w : Perm (Fin 1) := 1
  have hwcut : w.prefixStabilizedSize = (w 0 : ℕ) + 1 := rfl
  have hcan : (canonicalMaxShuffle w).prefixStabilizedSize = 1 := by
    rw [canonicalMaxShuffle_apply_of_apply_zero rfl]
    exact prefixStabilizedSize_one
  have hne_can : (canonicalMaxShuffle w).prefixStabilizedSize ≠ (w 0 : ℕ) := by
    rw [hcan]
    decide
  refine ⟨hwcut, hcan, rfl, hne_can, fun M hM ↦ ?_⟩
  have hMw : M w = w := hM.toIsHomingShuffle.apply_eq_self_of_apply_zero rfl
  rw [hMw]
  refine ⟨by rw [hwcut]; decide, ?_⟩
  rintro ⟨m, hm, hsucc⟩
  rw [hwcut] at hsucc hm
  omega

/-- Nontrivial (`w ≠ 1`) counterexample in `S_3` (`w = Equiv.swap 1 2`, 1-based `(1, 3, 2)`)
showing that `i_w = k` without `w 0 ≠ 0` fails for every max shuffle `M`: `w.prefixStabilizedSize
= 1 = (w 0 : ℕ) + 1`, whereas `(M w).prefixStabilizedSize = 1 ≠ 0`. -/
theorem imw_lem_c_counterexample_three :
    let w : Perm (Fin 3) := Equiv.swap 1 2
    w ≠ 1 ∧
      oneLineList w = [1, 3, 2] ∧
      w.prefixStabilizedSize = (w 0 : ℕ) + 1 ∧
      (canonicalMaxShuffle w).prefixStabilizedSize = 1 ∧
      (w 0 : ℕ) = 0 ∧
      (canonicalMaxShuffle w).prefixStabilizedSize ≠ (w 0 : ℕ) ∧
      ∀ (M : Perm (Fin 3) → Perm (Fin 3)), IsMaxShuffle M →
        (M w).prefixStabilizedSize ≠ w.prefixStabilizedSize - 1 ∧
        ¬ ∃ m : ℕ, (M w).prefixStabilizedSize = m ∧ m + 1 = w.prefixStabilizedSize := by
  let w : Perm (Fin 3) := Equiv.swap 1 2
  have hne : w ≠ 1 := by decide
  have hol : oneLineList w = [1, 3, 2] := by decide
  have hw0 : w 0 = 0 := by decide
  have hw0_val : (w 0 : ℕ) = 0 := by decide
  have hmin : w.prefixMinCut = 0 := (prefixMinCut_eq_zero_iff w).mpr hw0
  have hwcut : w.prefixStabilizedSize = (w 0 : ℕ) + 1 := by
    rw [prefixStabilizedSize_def, hmin, hw0_val]
    rfl
  have hcan : (canonicalMaxShuffle w).prefixStabilizedSize = 1 := by
    rw [canonicalMaxShuffle_apply_of_apply_zero hw0, prefixStabilizedSize_def, hmin]
    rfl
  have hne_can : (canonicalMaxShuffle w).prefixStabilizedSize ≠ (w 0 : ℕ) := by
    rw [hcan, hw0_val]
    decide
  refine ⟨hne, hol, hwcut, hcan, hw0_val, hne_can, fun M hM ↦ ?_⟩
  have hMw : M w = w := hM.toIsHomingShuffle.apply_eq_self_of_apply_zero hw0
  rw [hMw]
  refine ⟨by rw [hwcut, hw0_val]; omega, ?_⟩
  rintro ⟨m, hm, hsucc⟩
  rw [hwcut, hw0_val] at hsucc hm
  omega

/-- The complement of `homingUnsortables n` is invariant under every max shuffle. -/
theorem not_mem_homingUnsortables_apply {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hw : w ∉ homingUnsortables n) : M w ∉ homingUnsortables n := by
  rw [mem_homingUnsortables, isHomingUnsortable_iff] at hw ⊢
  push Not at hw ⊢
  intro i hi
  rcases eq_or_lt_of_le (apply_zero_le_prefixMinCut w) with heq | hlt
  · by_cases hw0 : w 0 = 0
    · rw [hM.toIsHomingShuffle.apply_eq_self_of_apply_zero hw0] at hi ⊢
      exact hw i hi
    · rw [prefixMinCut_eq_sub_one_of_eq hM heq.symm hw0] at hi
      have hwi : w 0 ≤ i := by
        rw [Fin.le_iff_val_le_val]
        have hi' := Fin.lt_def.mp hi
        rw [Fin.val_sub_one_of_ne_zero hw0] at hi'
        have hpos : 1 ≤ (w 0).1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw0)
        omega
      rcases eq_or_lt_of_le hwi with rfl | hwi_lt
      · exact hM.toIsHomingShuffle.apply_apply_zero w
      · rw [hM.toIsHomingShuffle.apply_of_gt w hwi_lt]
        exact hw i (heq.symm ▸ hwi_lt)
  · rw [prefixMinCut_eq_of_apply_zero_lt hM hlt] at hi
    rw [hM.toIsHomingShuffle.apply_of_gt w (lt_trans hlt hi)]
    exact hw i hi

private lemma not_mem_homingUnsortables_iterate {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hw : w ∉ homingUnsortables n) (m : ℕ) : M^[m] w ∉ homingUnsortables n := by
  induction m with
  | zero => exact hw
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact not_mem_homingUnsortables_apply hM ih

/-- For any `w ∉ homingUnsortables n` and `m ≥ terminationNumber M`, `M^[m] w = 1`. -/
theorem iterate_eq_one_of_not_mem_homingUnsortables {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hw : w ∉ homingUnsortables n) {m : ℕ} (hm : terminationNumber M ≤ m) : M^[m] w = 1 := by
  have hterm : HomingTerminates M w m :=
    hM.toIsHomingShuffle.homingTerminates_of_le
      (homingTerminates_terminationNumber hM.toIsHomingShuffle w) hm
  have hcut : (M^[m] w).prefixMinCut = 0 :=
    (prefixMinCut_eq_zero_iff (M^[m] w)).mpr hterm
  have hnot := not_mem_homingUnsortables_iterate hM hw m
  rw [mem_homingUnsortables, isHomingUnsortable_iff] at hnot
  push Not at hnot
  refine Perm.ext fun i ↦ ?_
  rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hi
  · exact hterm
  · exact hnot i (hcut.symm ▸ hi)

/-- Every max shuffle sorts every permutation outside `homingUnsortables n`. -/
theorem maxShuffle_homingSorts {n : ℕ} [NeZero n]
    {M : Perm (Fin n) → Perm (Fin n)} (hM : IsMaxShuffle M) {w : Perm (Fin n)}
    (hw : w ∉ homingUnsortables n) : HomingSorts M w :=
  ⟨terminationNumber M, iterate_eq_one_of_not_mem_homingUnsortables hM hw le_rfl⟩

/-- Minimality of `homingUnsortables n`: no fixed-point homing shuffle sorts `w` if and only if
`w ∈ homingUnsortables n`. -/
theorem not_exists_homingSorts_iff_mem_homingUnsortables {n : ℕ} [NeZero n]
    (w : Perm (Fin n)) :
    (¬ ∃ F : Perm (Fin n) → Perm (Fin n), IsHomingShuffle F ∧ HomingSorts F w) ↔
      w ∈ homingUnsortables n := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra hw
    exact hnot ⟨canonicalMaxShuffle, isMaxShuffle_canonicalMaxShuffle.toIsHomingShuffle,
      maxShuffle_homingSorts isMaxShuffle_canonicalMaxShuffle hw⟩
  · rintro hw ⟨F, hF, hs⟩
    exact homingUnsortable_not_homingSorts hw hF hs

/-- Universal-quantifier form of `not_exists_homingSorts_iff_mem_homingUnsortables`. -/
theorem forall_not_homingSorts_iff_mem_homingUnsortables {n : ℕ} [NeZero n]
    (w : Perm (Fin n)) :
    (∀ F : Perm (Fin n) → Perm (Fin n), IsHomingShuffle F → ¬ HomingSorts F w) ↔
      w ∈ homingUnsortables n := by
  simpa only [not_exists, not_and] using not_exists_homingSorts_iff_mem_homingUnsortables w

end Section61Completeness

end Papers.arxiv_2410_22548
