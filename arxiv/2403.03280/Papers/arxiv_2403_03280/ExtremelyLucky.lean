module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Colmenarejo, Aleyah Dawkins, Jennifer
   Elder, Pamela E. Harris, Kimberly J. Harry, Selvi Kara, Dorian Smith, Bridget Eileen Tenner,
   "On the Lucky and Displacement Statistics of Stirling Permutations", arXiv:2403.03280,
   https://arxiv.org/abs/2403.03280. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03280.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Count
import Mathlib.Tactic.FinCases

/-!
# Extremely Lucky Stirling Permutations and Catalan Enumeration

This module formalizes Section 2.2 of Colmenarejo, Dawkins, Elder, Harris, Harry, Kara, Smith,
and Tenner, *On the Lucky and Displacement Statistics of Stirling Permutations*
(`arXiv:2403.03280`).

We characterize extremely lucky Stirling permutations (`IsExtremelyLucky w`, i.e., `lucky w = n`)
as those in which every first occurrence is lucky, and equivalently as those whose second
occurrences appear in strictly decreasing order (`StrictAnti w.secondPos`, equivalently
`Antitone w.secondPos`). We then construct an explicit bijection `extremelyLuckyEquivDyckWord n`
between extremely lucky Stirling permutations of order `n` and Dyck words of semilength `n`
(matching valid parenthesizations of `n` pairs of parentheses), deduce the Catalan enumeration
`Fintype.card { w : StirlingPermutation n // IsExtremelyLucky w } = catalan n`, and verify the
order-`6` and order-`3` examples from the paper.

## Main declarations

* `Papers.arxiv_2403_03280.isExtremelyLucky_iff_firstPos_mem_luckySet`,
  `Papers.arxiv_2403_03280.isExtremelyLucky_iff_forall_mem_luckySet_isFirstOcc`:
  characterizations of extreme luck via first occurrences being lucky.
* `Papers.arxiv_2403_03280.isExtremelyLucky_iff_secondPos_strictAnti`,
  `Papers.arxiv_2403_03280.isExtremelyLucky_iff_secondPos_antitone`,
  `Papers.arxiv_2403_03280.isExtremelyLucky_iff_secondPos_succ_lt`:
  decreasing-order characterizations of second occurrences for extremely lucky permutations.
* `Papers.arxiv_2403_03280.toDyckWord`, `Papers.arxiv_2403_03280.ofDyckList`,
  `Papers.arxiv_2403_03280.ofDyckWord`,
  `Papers.arxiv_2403_03280.extremelyLuckyEquivDyckWord`:
  the Dyck-word encoding of any Stirling permutation, its inverse decoding on Dyck words, and the
  bijection with extremely lucky Stirling permutations.
* `Papers.arxiv_2403_03280.card_extremelyLucky`:
  Catalan enumeration of extremely lucky Stirling permutations for every `n : ℕ`.
* `Papers.arxiv_2403_03280.p_exLucky`, `Papers.arxiv_2403_03280.w₆₆₅₅₁₄₄₂₃₃₂₁`,
  `Papers.arxiv_2403_03280.extremelyLuckyEquivDyckWord_symm_p_exLucky`,
  `Papers.arxiv_2403_03280.toDyckWord_w₁₁₂₂₃₅₅₄₆₆₄₃`:
  concrete order-`6` and order-`3` witnesses and non-injectivity of `toDyckWord` on general
  Stirling permutations.

## Source correspondence

* `main.tex` (Section 2.2):
  - `prop:extremely lucky second cars in order`:
    `isExtremelyLucky_iff_firstPos_mem_luckySet`,
    `isExtremelyLucky_iff_forall_mem_luckySet_isFirstOcc`,
    `isExtremelyLucky_iff_secondPos_strictAnti`, `isExtremelyLucky_iff_secondPos_antitone`,
    `isExtremelyLucky_iff_secondPos_succ_lt`.
  - `thm:extremely lucky bijection with parentheses`:
    `toDyckWord`, `ofDyckList`, `ofDyckWord`, `extremelyLuckyEquivDyckWord`.
  - `ex:extremely lucky` and subsequent remark:
    `p_exLucky`, `w₆₆₅₅₁₄₄₂₃₃₂₁`, `w₆₆₅₅₁₄₄₂₃₃₂₁_toFun`, `isExtremelyLucky_w₆₆₅₅₁₄₄₂₃₃₂₁`,
    `toDyckWord_w₆₆₅₅₁₄₄₂₃₃₂₁`, `extremelyLuckyEquivDyckWord_symm_p_exLucky`,
    `toDyckWord_w₁₁₂₂₃₅₅₄₆₆₄₃`, `not_isExtremelyLucky_w₁₁₂₂₃₅₅₄₆₆₄₃`.
  - `cor:extremely lucky are catalan`: `card_extremelyLucky`, `catalan_three`,
    `card_extremelyLucky_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_03280

open Combinatorics

/-! ### Characterization of extremely lucky Stirling permutations -/

section Characterization

/-- A Stirling permutation `w` is extremely lucky if and only if the first occurrence
`w.firstPos v` of every value `v : Fin n` is lucky. -/
theorem isExtremelyLucky_iff_firstPos_mem_luckySet {n : ℕ} (w : StirlingPermutation n) :
    IsExtremelyLucky w ↔ ∀ v : Fin n, w.firstPos v ∈ luckySet w := by
  rw [isExtremelyLucky_iff, lucky_def]
  constructor
  · intro hw v
    let f : luckySet w → Fin n := fun i ↦ w i.1
    have hinj : Function.Injective f := fun i₁ i₂ h ↦
      Subtype.ext (injOn_of_mem_luckySet w i₁.2 i₂.2 h)
    have hcard : Fintype.card (luckySet w) = Fintype.card (Fin n) := by
      rw [Fintype.card_coe, Fintype.card_fin]; exact hw
    obtain ⟨⟨i, hi⟩, hfi⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2 v
    have hfirst := (w.isFirstOcc_iff i).mp (isFirstOcc_of_mem_luckySet hi)
    have hfv : w i = v := hfi
    rw [← hfv, ← hfirst]; exact hi
  · intro h
    have hsub : Finset.univ.image w.firstPos ⊆ luckySet w :=
      Finset.image_subset_iff.mpr fun v _ ↦ h v
    have hcard_le : n ≤ (luckySet w).card := by
      calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
        _ = (Finset.univ.image w.firstPos).card :=
          (Finset.card_image_of_injective Finset.univ w.firstPos_injective).symm
        _ ≤ (luckySet w).card := Finset.card_le_card hsub
    exact le_antisymm (lucky_le_n w) hcard_le

/-- A Stirling permutation `w` is extremely lucky if and only if every first-occurrence car
belongs to `luckySet w`. -/
theorem isExtremelyLucky_iff_forall_mem_luckySet_isFirstOcc {n : ℕ}
    (w : StirlingPermutation n) :
    IsExtremelyLucky w ↔ ∀ i : Fin (2 * n), w.IsFirstOcc i → i ∈ luckySet w := by
  rw [isExtremelyLucky_iff_firstPos_mem_luckySet]
  exact ⟨fun h i hi ↦ (w.isFirstOcc_iff i).mp hi ▸ h (w i),
    fun h v ↦ h (w.firstPos v) (w.isFirstOcc_firstPos v)⟩

private theorem secondPos_succ_lt_of_isExtremelyLucky {n : ℕ} {w : StirlingPermutation n}
    (hw : IsExtremelyLucky w) (v : Fin (n - 1)) :
    w.secondPos ⟨v.1 + 1, by omega⟩ < w.secondPos ⟨v.1, by omega⟩ := by
  have hfirst := (isExtremelyLucky_iff_firstPos_mem_luckySet w).mp hw
  let x : Fin n := ⟨v.1, by omega⟩
  let x' : Fin n := ⟨v.1 + 1, by omega⟩
  have hfx := hfirst x; have hfx' := hfirst x'
  by_contra hle
  have hsec_lt : w.secondPos x < w.secondPos x' :=
    lt_of_le_of_ne (not_lt.mp hle) (w.secondPos_injective.ne (by simp [Fin.ext_iff, x, x']))
  have hsec_lt_first : w.secondPos x < w.firstPos x' := by
    by_contra hnot
    have hne1 : w.firstPos x' ≠ w.secondPos x := fun heq ↦ by
      have hval := congrArg (fun j ↦ (w j).1) heq
      rw [w.apply_firstPos, w.apply_secondPos] at hval; simp [x, x'] at hval
    have hbet := w.lt_of_firstPos_lt_lt_secondPos (lt_of_le_of_ne (not_lt.mp hnot) hne1) hsec_lt
    rw [w.apply_secondPos] at hbet
    change x'.1 < x.1 at hbet; simp only [x, x'] at hbet; omega
  let p := parkingOutcome w.isParkingFunction_toParking (w.secondPos x)
  have hle_p : w.toParking (w.secondPos x) ≤ p :=
    le_parkingOutcome w.isParkingFunction_toParking (w.secondPos x)
  have hne_p : p ≠ w.toParking (w.firstPos x) := fun heq ↦ by
    have hfp := (mem_luckySet_iff_parkingOutcome_eq w _).mp hfx
    exact (w.firstPos_lt_secondPos x).ne
      ((parkingOutcome w.isParkingFunction_toParking).injective (heq.trans hfp.symm)).symm
  have hx_lt_p : x.1 < p.1 := by
    have hle_val : (w.toParking (w.secondPos x)).1 ≤ p.1 := hle_p
    rw [StirlingPermutation.toParking_apply, Fin.val_castLE, w.apply_secondPos] at hle_val
    have hne_val : p.1 ≠ x.1 := fun hval ↦ hne_p (Fin.ext (by
      simpa [StirlingPermutation.toParking_apply, x] using hval))
    omega
  have hx'_le_p : w.toParking (w.firstPos x') ≤ p := by
    change (w.toParking (w.firstPos x')).1 ≤ p.1
    rw [StirlingPermutation.toParking_apply, Fin.val_castLE, w.apply_firstPos]; exact hx_lt_p
  rcases eq_or_lt_of_le hx'_le_p with heq | hlt
  · exact ((mem_luckySet_iff_forall_lt_ne w (w.firstPos x')).mp hfx'
      (w.secondPos x) hsec_lt_first) heq.symm
  · have hpref_le : w.toParking (w.secondPos x) ≤ w.toParking (w.firstPos x') := by
      change (w.toParking (w.secondPos x)).1 ≤ (w.toParking (w.firstPos x')).1
      simp [StirlingPermutation.toParking_apply, x, x']
    have hsymm_lt := parkingOutcome_symm_lt_of_lt w.isParkingFunction_toParking hpref_le hlt
    exact ((mem_luckySet_iff_forall_lt_ne w (w.firstPos x')).mp hfx'
      ((parkingOutcome w.isParkingFunction_toParking).symm (w.toParking (w.firstPos x')))
      (lt_trans hsymm_lt hsec_lt_first))
      ((parkingOutcome w.isParkingFunction_toParking).apply_symm_apply _)

private theorem strictAnti_of_succ_lt {n : ℕ} {f : Fin n → Fin (2 * n)}
    (hsucc : ∀ v : Fin (n - 1), f ⟨v.1 + 1, by omega⟩ < f ⟨v.1, by omega⟩) : StrictAnti f := by
  intro a b hab
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  induction d generalizing b with
  | zero =>
    have hblt : b.1 < n := b.isLt; have h := hsucc ⟨a.1, by omega⟩
    rwa [← (Fin.ext (by omega) : b = ⟨a.1 + 1, by omega⟩)] at h
  | succ d ih =>
    have hblt : b.1 < n := b.isLt; let b' : Fin n := ⟨a.1 + d + 1, by omega⟩
    have hab' : a < b' := Fin.lt_def.mpr (by dsimp [b']; omega)
    have hbb' : f b < f b' := by
      have h := hsucc ⟨b'.1, by dsimp [b']; omega⟩
      rwa [← (Fin.ext (by dsimp [b']; omega) : b = ⟨b'.1 + 1, by dsimp [b']; omega⟩)] at h
    exact lt_trans hbb' (ih hab' rfl)

/-- A Stirling permutation `w` is extremely lucky if and only if `w.secondPos` is strictly
antitone (i.e., the second occurrences of `n - 1, ..., 1, 0` appear from left to right). -/
theorem isExtremelyLucky_iff_secondPos_strictAnti {n : ℕ} (w : StirlingPermutation n) :
    IsExtremelyLucky w ↔ StrictAnti w.secondPos := by
  constructor
  · exact fun hw ↦ strictAnti_of_succ_lt (secondPos_succ_lt_of_isExtremelyLucky hw)
  · intro hanti
    rw [isExtremelyLucky_iff_forall_mem_luckySet_isFirstOcc]
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi; by_contra hnot
      obtain ⟨k, hki, hpark⟩ := (not_mem_luckySet_iff_exists_lt_eq w i).mp hnot
      have hle_val : (w k).1 ≤ (w i).1 := by
        have hle := le_parkingOutcome w.isParkingFunction_toParking k
        rw [hpark] at hle; simpa [StirlingPermutation.toParking_apply] using hle
      have hne_val : w k ≠ w i := fun heq ↦ by
        have hle1 := w.firstPos_le_of_eq heq
        rw [← (w.isFirstOcc_iff i).mp hi] at hle1; exact not_le_of_gt hki hle1
      have hlt_val : w k < w i := lt_of_le_of_ne (Fin.le_def.mpr hle_val) hne_val
      have hk_lt_sec : k < w.secondPos (w k) := lt_trans hki (lt_trans
        (lt_of_eq_of_lt ((w.isFirstOcc_iff i).mp hi) (w.firstPos_lt_secondPos (w i)))
        (hanti hlt_val))
      have hk_first : w.IsFirstOcc k := by
        rw [w.isFirstOcc_iff]
        exact (w.eq_firstPos_or_secondPos rfl).resolve_right hk_lt_sec.ne
      have hk_park := (mem_luckySet_iff_parkingOutcome_eq w k).mp (ih k hki hk_first)
      have hval_eq : w k = w i := Fin.ext (by
        have h' := congrArg Fin.val (hk_park.symm.trans hpark)
        simpa [StirlingPermutation.toParking_apply] using h')
      exact hlt_val.ne hval_eq

/-- A Stirling permutation `w` is extremely lucky if and only if `w.secondPos` is antitone. -/
theorem isExtremelyLucky_iff_secondPos_antitone {n : ℕ} (w : StirlingPermutation n) :
    IsExtremelyLucky w ↔ Antitone w.secondPos := by
  rw [isExtremelyLucky_iff_secondPos_strictAnti]
  exact ⟨fun h ↦ h.antitone, fun h a b hab ↦
    lt_of_le_of_ne (h hab.le) (w.secondPos_injective.ne hab.ne')⟩

/-- A Stirling permutation `w` is extremely lucky if and only if each consecutive pair of second
occurrences satisfies `w.secondPos ⟨v + 1, _⟩ < w.secondPos ⟨v, _⟩`. -/
theorem isExtremelyLucky_iff_secondPos_succ_lt {n : ℕ} (w : StirlingPermutation n) :
    IsExtremelyLucky w ↔
      ∀ v : Fin (n - 1), w.secondPos ⟨v.1 + 1, by omega⟩ < w.secondPos ⟨v.1, by omega⟩ := by
  rw [isExtremelyLucky_iff_secondPos_strictAnti]
  exact ⟨fun h v ↦ h (Fin.lt_def.mpr (by dsimp; omega)), strictAnti_of_succ_lt⟩

end Characterization

/-! ### Dyck word correspondence and Catalan enumeration -/

section DyckBijection

private theorem ite_UD_eq_U_iff (P : Prop) [Decidable P] :
    (if P then DyckStep.U else DyckStep.D) = DyckStep.U ↔ P := by split_ifs <;> simp [*]

private theorem ite_UD_eq_D_iff (P : Prop) [Decidable P] :
    (if P then DyckStep.U else DyckStep.D) = DyckStep.D ↔ ¬ P := by split_ifs <;> simp [*]

private theorem count_take_ofFn {m : ℕ} (f : Fin m → DyckStep) (s : DyckStep) (k : ℕ) :
    ((List.ofFn f).take k).count s =
      (Finset.univ.filter fun i : Fin m ↦ i.1 < k ∧ f i = s).card := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hsucc := ih (fun i ↦ f i.succ) k
      rw [List.ofFn_succ, List.take_succ_cons, List.count_cons, hsucc]
      simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        Nat.zero_lt_succ, true_and, Nat.add_lt_add_iff_right]
      rw [add_comm]; congr 1; by_cases h0 : f 0 = s <;> simp [h0]

private theorem count_ofFn {m : ℕ} (f : Fin m → DyckStep) (s : DyckStep) :
    (List.ofFn f).count s = (Finset.univ.filter fun i : Fin m ↦ f i = s).card := by
  have htake := count_take_ofFn f s m
  rw [List.take_of_length_le (by simp)] at htake; rw [htake]; congr 1; ext i; simp

private theorem card_filter_getElem_eq_count {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (Finset.univ.filter fun i : Fin l.length ↦ l[i.1] = a).card = l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, ← ih]
    simp only [Finset.card_filter, List.length_cons, Fin.sum_univ_succ, List.getElem_cons_zero,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [add_comm]; congr 1; by_cases hx : x = a <;> simp [hx]

private theorem list_getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {k : ℕ} (h₁ : k < l₁.length) (h₂ : k < l₂.length) : l₁[k]'h₁ = l₂[k]'h₂ := by
  subst h; rfl

private theorem list_getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private theorem card_filter_firstOcc_lt {n : ℕ} (w : StirlingPermutation n) (k : ℕ) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦ i.1 < k ∧ w.IsFirstOcc i).card =
      (Finset.univ.filter fun u : Fin n ↦ (w.firstPos u).1 < k).card := by
  refine Finset.card_bij (fun i _ ↦ w i)
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [← (w.isFirstOcc_iff i).mp hi.2]; exact hi.1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rw [(w.isFirstOcc_iff i₁).mp hi₁.2, (w.isFirstOcc_iff i₂).mp hi₂.2, heq]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨w.firstPos u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, w.isFirstOcc_firstPos u⟩,
      w.apply_firstPos u⟩

private theorem card_filter_ge_fin (n : ℕ) (v₀ : Fin n) :
    (Finset.univ.filter fun u : Fin n ↦ v₀ ≤ u).card = n - v₀.1 := by
  rw [← Finset.card_range (n - v₀.1)]
  refine Finset.card_bij (fun u _ ↦ u.1 - v₀.1)
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have : v₀.1 ≤ u.1 := hu; exact Finset.mem_range.mpr (by have := u.isLt; omega))
    (fun u₁ hu₁ u₂ hu₂ h ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      have h1 : v₀.1 ≤ u₁.1 := hu₁; have h2 : v₀.1 ≤ u₂.1 := hu₂
      exact Fin.ext (by omega))
    (fun a ha ↦ ⟨⟨v₀.1 + a, by have := Finset.mem_range.mp ha; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (by dsimp; omega)⟩, by simp⟩)

/-- Map any Stirling permutation `w : StirlingPermutation n` to a Dyck word of semilength `n` by
sending first occurrences to `DyckStep.U` and second occurrences to `DyckStep.D`. -/
def toDyckWord {n : ℕ} (w : StirlingPermutation n) : { p : DyckWord // p.semilength = n } :=
  let f : Fin (2 * n) → DyckStep := fun i ↦ if w.IsFirstOcc i then DyckStep.U else DyckStep.D
  have hU : (List.ofFn f).count DyckStep.U = n := by
    rw [count_ofFn]
    have hset : (Finset.univ.filter fun i : Fin (2 * n) ↦ f i = DyckStep.U) =
        Finset.univ.image w.firstPos := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f,
        ite_UD_eq_U_iff]
      exact ⟨fun h ↦ ⟨w i, ((w.isFirstOcc_iff i).mp h).symm⟩,
        fun ⟨v, hv⟩ ↦ hv ▸ w.isFirstOcc_firstPos v⟩
    rw [hset, Finset.card_image_of_injective Finset.univ w.firstPos_injective, Finset.card_fin]
  have hD : (List.ofFn f).count DyckStep.D = n := by
    rw [count_ofFn]
    have hset : (Finset.univ.filter fun i : Fin (2 * n) ↦ f i = DyckStep.D) =
        Finset.univ.image w.secondPos := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f,
        ite_UD_eq_D_iff]
      exact ⟨fun h ↦ ⟨w i, ((w.isSecondOcc_iff i).mp ((w.not_isFirstOcc_iff i).mp h)).symm⟩,
        fun ⟨v, hv⟩ ↦ hv ▸ (w.not_isFirstOcc_iff _).mpr (w.isSecondOcc_secondPos v)⟩
    rw [hset, Finset.card_image_of_injective Finset.univ w.secondPos_injective, Finset.card_fin]
  have hbal : ∀ k : ℕ, ((List.ofFn f).take k).count DyckStep.D ≤
      ((List.ofFn f).take k).count DyckStep.U := fun k ↦ by
    rw [count_take_ofFn, count_take_ofFn]
    refine Finset.card_le_card_of_injOn (fun i ↦ w.firstPos (w i)) (fun i hi ↦ ?_)
      fun i₁ hi₁ i₂ hi₂ heq ↦ ?_
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, f,
        ite_UD_eq_D_iff, ite_UD_eq_U_iff] at hi ⊢
      have h2 := (w.isSecondOcc_iff i).mp ((w.not_isFirstOcc_iff i).mp hi.2)
      have hlt : (w.firstPos (w i)).1 < i.1 :=
        lt_of_lt_of_eq (Fin.lt_def.mp (w.firstPos_lt_secondPos (w i))) (congrArg Fin.val h2.symm)
      exact ⟨lt_trans hlt hi.1, w.isFirstOcc_firstPos (w i)⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, f,
        ite_UD_eq_D_iff] at hi₁ hi₂
      have hs₁ := (w.isSecondOcc_iff i₁).mp ((w.not_isFirstOcc_iff i₁).mp hi₁.2)
      have hs₂ := (w.isSecondOcc_iff i₂).mp ((w.not_isFirstOcc_iff i₂).mp hi₂.2)
      have hw_eq : w i₁ = w i₂ := by have h' := congrArg w heq; simpa [w.apply_firstPos] using h'
      rw [hs₁, hs₂, hw_eq]
  ⟨⟨List.ofFn f, hU.trans hD.symm, hbal⟩, hU⟩

/-- Underlying list of `toDyckWord w`. -/
@[simp, grind =]
theorem toDyckWord_toList {n : ℕ} (w : StirlingPermutation n) :
    (toDyckWord w).1.toList =
      List.ofFn fun i : Fin (2 * n) ↦ if w.IsFirstOcc i then DyckStep.U else DyckStep.D := by rfl

/-- Length of the underlying list of `toDyckWord w`. -/
theorem length_toDyckWord {n : ℕ} (w : StirlingPermutation n) :
    (toDyckWord w).1.toList.length = 2 * n := by rw [toDyckWord_toList, List.length_ofFn]

/-- Pointwise evaluation of `(toDyckWord w).1.toList`. -/
theorem toDyckWord_getElem {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    (toDyckWord w).1.toList[i.1]'(by rw [length_toDyckWord]; exact i.isLt) =
      if w.IsFirstOcc i then DyckStep.U else DyckStep.D := by simp [toDyckWord_toList]

/-- Recursively decode a Dyck word `p` into a `List ℕ` of length `2 * p.semilength` over
`{0, ..., p.semilength - 1}` whose second occurrences appear in decreasing order. -/
def ofDyckList (p : DyckWord) : List ℕ :=
  if p = 0 then []
  else
    let m := p.outsidePart.semilength
    m :: ((ofDyckList p.insidePart).map (· + (m + 1)) ++ m :: ofDyckList p.outsidePart)
termination_by p.semilength
decreasing_by
  · exact DyckWord.semilength_insidePart_lt ‹_›
  · exact DyckWord.semilength_outsidePart_lt ‹_›

/-- Value of `ofDyckList` on the empty Dyck word `0`. -/
@[simp] theorem ofDyckList_zero : ofDyckList 0 = [] := by rw [ofDyckList]; simp

/-- Recursive expansion of `ofDyckList` on a nonempty Dyck word `p ≠ 0`. -/
theorem ofDyckList_of_ne_zero {p : DyckWord} (hp : p ≠ 0) :
    ofDyckList p =
      let m := p.outsidePart.semilength
      m :: ((ofDyckList p.insidePart).map (· + (m + 1)) ++ m :: ofDyckList p.outsidePart) := by
  conv_lhs => rw [ofDyckList]; simp [hp]

/-- The decoded list `ofDyckList p` has length `2 * p.semilength`. -/
theorem length_ofDyckList (p : DyckWord) : (ofDyckList p).length = 2 * p.semilength := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [ofDyckList_of_ne_zero hp]; simp only [List.length_cons, List.length_append, List.length_map]
    rw [length_ofDyckList p.insidePart, length_ofDyckList p.outsidePart]
    have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp; omega
termination_by p.semilength
decreasing_by exacts [DyckWord.semilength_insidePart_lt hp, DyckWord.semilength_outsidePart_lt hp]

private theorem count_map_add (l : List ℕ) (k v : ℕ) :
    (l.map (· + k)).count v = if k ≤ v then l.count (v - k) else 0 := by
  split_ifs with hkv
  · conv_lhs => rw [(Nat.sub_add_cancel hkv).symm]
    exact List.count_map_of_injective l (· + k) (fun _ _ h ↦ Nat.add_right_cancel h) (v - k)
  · rw [List.count_eq_zero, List.mem_map]; rintro ⟨x, _, rfl⟩; omega

/-- Multiplicity of any `v : ℕ` in `ofDyckList p`: equals `2` for `v < p.semilength` and `0`
otherwise. -/
theorem count_ofDyckList (p : DyckWord) (v : ℕ) :
    (ofDyckList p).count v = if v < p.semilength then 2 else 0 := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [ofDyckList_of_ne_zero hp]; dsimp only
    rw [List.count_cons, List.count_append, List.count_cons, count_map_add,
      count_ofDyckList p.insidePart, count_ofDyckList p.outsidePart]
    simp only [beq_iff_eq]
    have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
    by_cases hvm : v < p.outsidePart.semilength
    · have h1 : ¬ p.outsidePart.semilength + 1 ≤ v := by omega
      have h2 : p.outsidePart.semilength ≠ v := by omega
      have h3 : v < p.semilength := by omega
      simp [hvm, h1, h2, h3]
    · by_cases heq : p.outsidePart.semilength = v
      · have h3 : v < p.semilength := by omega
        simp [heq, h3]
      · have h1 : p.outsidePart.semilength + 1 ≤ v := by omega
        simp only [hvm, h1, heq, ite_false, ite_true, add_zero]
        by_cases hvp : v < p.semilength
        · have hin : v - (p.outsidePart.semilength + 1) < p.insidePart.semilength := by omega
          simp [hvp, hin]
        · have hin : ¬ v - (p.outsidePart.semilength + 1) < p.insidePart.semilength := by omega
          simp [hvp, hin]
termination_by p.semilength
decreasing_by exacts [DyckWord.semilength_insidePart_lt hp, DyckWord.semilength_outsidePart_lt hp]

/-- Every entry occurring in `ofDyckList p` is strictly less than `p.semilength`. -/
theorem mem_ofDyckList_lt {p : DyckWord} {v : ℕ} (hv : v ∈ ofDyckList p) : v < p.semilength := by
  have hpos : 0 < (ofDyckList p).count v := List.count_pos_iff.mpr hv
  rw [count_ofDyckList] at hpos; by_contra hnot; simp [hnot] at hpos

private theorem ofDyckList_getElem_zero {p : DyckWord} (hp : p ≠ 0) :
    (ofDyckList p)[0]'(by
      rw [length_ofDyckList]
      have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp; omega) =
      p.outsidePart.semilength := by simp [ofDyckList_of_ne_zero hp]

private theorem ofDyckList_getElem_inside {p : DyckWord} (hp : p ≠ 0) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i < 2 * p.insidePart.semilength + 1) :
    (ofDyckList p)[i]'(by
      rw [length_ofDyckList]
      have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp; omega) =
      (ofDyckList p.insidePart)[i - 1]'(by rw [length_ofDyckList]; omega) +
        (p.outsidePart.semilength + 1) := by
  have hlen : ((ofDyckList p.insidePart).map (· + (p.outsidePart.semilength + 1))).length =
      2 * p.insidePart.semilength := by rw [List.length_map, length_ofDyckList]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [ofDyckList_of_ne_zero hp, List.getElem_cons_succ, Nat.add_sub_cancel]
  rw [List.getElem_append_left (by rw [hlen]; omega), List.getElem_map]

private theorem ofDyckList_getElem_mid {p : DyckWord} (hp : p ≠ 0) :
    (ofDyckList p)[2 * p.insidePart.semilength + 1]'(by
      rw [length_ofDyckList]
      have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp; omega) =
      p.outsidePart.semilength := by
  have hlen : ((ofDyckList p.insidePart).map (· + (p.outsidePart.semilength + 1))).length =
      2 * p.insidePart.semilength := by rw [List.length_map, length_ofDyckList]
  simp only [ofDyckList_of_ne_zero hp, List.getElem_cons_succ]
  rw [List.getElem_append_right (by rw [hlen])]; simp [hlen]

private theorem ofDyckList_getElem_outside {p : DyckWord} (hp : p ≠ 0) {i : ℕ}
    (hi₁ : 2 * p.insidePart.semilength + 2 ≤ i) (hi₂ : i < 2 * p.semilength) :
    (ofDyckList p)[i]'(by rw [length_ofDyckList]; exact hi₂) =
      (ofDyckList p.outsidePart)[i - (2 * p.insidePart.semilength + 2)]'(by
        rw [length_ofDyckList]
        have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp; omega) := by
  have hlen : ((ofDyckList p.insidePart).map (· + (p.outsidePart.semilength + 1))).length =
      2 * p.insidePart.semilength := by rw [List.length_map, length_ofDyckList]
  have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
  have hlen_out : (ofDyckList p.outsidePart).length = 2 * p.outsidePart.semilength :=
    length_ofDyckList p.outsidePart
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simp only [ofDyckList_of_ne_zero hp, List.getElem_cons_succ]
  rw [List.getElem_append_right (by rw [hlen]; omega),
    list_getElem_congr_idx (j := (k - (2 * p.insidePart.semilength + 1)) + 1)
      (by rw [hlen]; omega) (by simp only [List.length_cons, hlen, hlen_out]; omega)
      (by simp only [List.length_cons, hlen_out]; omega),
    List.getElem_cons_succ]
  exact list_getElem_congr_idx (by omega) _ _

private theorem ofDyckList_inside_region {p : DyckWord} (hp : p ≠ 0) {j : ℕ}
    (hj : j < 2 * p.semilength)
    (hgt : p.outsidePart.semilength < (ofDyckList p)[j]'(by rw [length_ofDyckList]; exact hj)) :
    1 ≤ j ∧ j < 2 * p.insidePart.semilength + 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [ofDyckList_getElem_zero hp] at hgt; omega
  · refine ⟨hjpos, ?_⟩; by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with hjmid | hjout
    · subst hjmid; rw [ofDyckList_getElem_mid hp] at hgt; omega
    · rw [ofDyckList_getElem_outside hp hjout hj] at hgt
      have hmem := mem_ofDyckList_lt (@List.getElem_mem _ (ofDyckList p.outsidePart)
        (j - (2 * p.insidePart.semilength + 2)) (by
          rw [length_ofDyckList]
          have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp; omega))
      omega

private theorem ofDyckList_outside_region {p : DyckWord} (hp : p ≠ 0) {j : ℕ}
    (hj : j < 2 * p.semilength)
    (hlt : (ofDyckList p)[j]'(by rw [length_ofDyckList]; exact hj) < p.outsidePart.semilength) :
    2 * p.insidePart.semilength + 2 ≤ j := by
  by_contra hnot
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [ofDyckList_getElem_zero hp] at hlt; omega
  · rcases lt_or_ge j (2 * p.insidePart.semilength + 1) with hjin | hjge
    · rw [ofDyckList_getElem_inside hp hjpos hjin] at hlt; omega
    · have hjmid : j = 2 * p.insidePart.semilength + 1 := by omega
      subst hjmid; rw [ofDyckList_getElem_mid hp] at hlt; omega

private theorem stirling_ofDyckList (p : DyckWord) ⦃i j k : ℕ⦄ (hij : i < j) (hjk : j < k)
    (hk : k < (ofDyckList p).length)
    (hik : (ofDyckList p)[i]'(by omega) = (ofDyckList p)[k]'hk) :
    (ofDyckList p)[i]'(by omega) < (ofDyckList p)[j]'(by omega) := by
  by_cases hp : p = 0
  · rw [hp, ofDyckList_zero, List.length_nil] at hk; omega
  · have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
    have hlen_p : (ofDyckList p).length = 2 * p.semilength := length_ofDyckList p
    let r := 2 * p.insidePart.semilength + 1; let m := p.outsidePart.semilength
    have hj_lt : j < 2 * p.semilength := by omega
    have hk_lt : k < 2 * p.semilength := by omega
    have hm_in : ∀ t (ht : 1 ≤ t) (ht2 : t < r), m < (ofDyckList p)[t]'(by omega) :=
      fun t ht ht2 ↦ by rw [ofDyckList_getElem_inside hp ht ht2]; omega
    have hm_out : ∀ t (ht : r + 1 ≤ t) (ht2 : t < 2 * p.semilength),
        (ofDyckList p)[t]'(by omega) < m := fun t ht ht2 ↦ by
      rw [ofDyckList_getElem_outside hp ht ht2]
      exact mem_ofDyckList_lt (@List.getElem_mem _ (ofDyckList p.outsidePart) _ _)
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [ofDyckList_getElem_zero hp] at hik ⊢
      rcases lt_trichotomy k r with hkr | rfl | hkr
      · have := hm_in k (by omega) hkr; omega
      · exact hm_in j hij hjk
      · have := hm_out k hkr hk_lt; omega
    · rcases lt_trichotomy i r with hir | rfl | hir
      · have hk_in := ofDyckList_inside_region hp hk_lt (hik ▸ hm_in i hi_pos hir)
        rw [ofDyckList_getElem_inside hp hi_pos hir] at hik ⊢
        rw [ofDyckList_getElem_inside hp hk_in.1 hk_in.2] at hik
        rw [ofDyckList_getElem_inside hp (by omega) (by omega)]
        have hst := stirling_ofDyckList p.insidePart (i := i - 1) (j := j - 1) (k := k - 1)
          (by omega) (by omega) (by rw [length_ofDyckList]; omega) (by omega)
        omega
      · rw [ofDyckList_getElem_mid hp] at hik; have := hm_out k (by omega) hk_lt; omega
      · rw [ofDyckList_getElem_outside hp hir (by omega)] at hik ⊢
        rw [ofDyckList_getElem_outside hp (by omega) hk_lt] at hik
        rw [ofDyckList_getElem_outside hp (by omega) hj_lt]
        exact stirling_ofDyckList p.outsidePart (i := i - (r + 1)) (j := j - (r + 1))
          (k := k - (r + 1)) (by omega) (by omega) (by rw [length_ofDyckList]; omega) hik
termination_by p.semilength
decreasing_by exacts [DyckWord.semilength_insidePart_lt hp, DyckWord.semilength_outsidePart_lt hp]

private def ofDyckPerm (p : DyckWord) {n : ℕ} (hp : p.semilength = n) :
    StirlingPermutation n where
  toFun i :=
    ⟨(ofDyckList p)[i.1]'(by rw [length_ofDyckList, hp]; exact i.isLt),
      by
        have hlt := mem_ofDyckList_lt (@List.getElem_mem _ (ofDyckList p) i.1
          (by rw [length_ofDyckList, hp]; exact i.isLt))
        omega⟩
  count_eq_two' v := by
    have hlen : (ofDyckList p).length = 2 * n := by rw [length_ofDyckList, hp]
    have hcnt : (Finset.univ.filter fun i : Fin (ofDyckList p).length ↦
        (ofDyckList p)[i.1] = v.1).card = (ofDyckList p).count v.1 :=
      card_filter_getElem_eq_count (ofDyckList p) v.1
    have hvlt : v.1 < p.semilength := hp ▸ v.isLt
    rw [count_ofDyckList, ite_eq_left_iff.mpr (fun h ↦ absurd hvlt h)] at hcnt
    refine Eq.trans ?_ hcnt
    refine Finset.card_bij (fun i _ ↦ ⟨i.1, by rw [hlen]; exact i.isLt⟩)
      (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext (by injection h)) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact congrArg Fin.val hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.1, by rw [← hlen]; exact j.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hj⟩, Fin.ext rfl⟩
  stirling' i j k hij hjk hik := Fin.lt_def.mpr (stirling_ofDyckList p hij hjk
    (by rw [length_ofDyckList, hp]; exact k.isLt) (congrArg Fin.val hik))

private theorem secondPos_eq_of_forall_le {n : ℕ} (w : StirlingPermutation n) (v : Fin n)
    (j₀ : Fin (2 * n)) (hw : w j₀ = v) (hle : ∀ j : Fin (2 * n), w j = v → j ≤ j₀) :
    w.secondPos v = j₀ :=
  le_antisymm (hle (w.secondPos v) (w.apply_secondPos v)) (w.le_secondPos_of_eq hw)

private theorem isFirstOcc_shift_iff {n m : ℕ} (w : StirlingPermutation n)
    (w' : StirlingPermutation m) (off sh : ℕ) (hbound : off + 2 * m ≤ 2 * n)
    (hval : ∀ j : Fin (2 * m), (w ⟨off + j.1, by omega⟩).1 = (w' j).1 + sh)
    (hmem : ∀ j : Fin (2 * m), ∀ i : Fin (2 * n),
      w i = w ⟨off + j.1, by omega⟩ → off ≤ i.1 ∧ i.1 < off + 2 * m)
    (j : Fin (2 * m)) :
    w'.IsFirstOcc j ↔ w.IsFirstOcc ⟨off + j.1, by omega⟩ := by
  rw [w'.isFirstOcc_iff_forall_le, w.isFirstOcc_iff_forall_le]
  constructor
  · intro h i hi; obtain ⟨_, _⟩ := hmem j i hi
    have hj : w' ⟨i.1 - off, by omega⟩ = w' j := Fin.ext (by
      have hvi := congrArg Fin.val hi
      have h1' := hval ⟨i.1 - off, by omega⟩; have h2' := hval j
      have hieq : (⟨off + (i.1 - off), by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp; omega)
      rw [hieq, hvi] at h1'; omega)
    have hle : j.1 ≤ i.1 - off := h ⟨i.1 - off, by omega⟩ hj
    exact Fin.le_def.mpr (by dsimp; omega)
  · intro h k hk
    have hwk : w ⟨off + k.1, by omega⟩ = w ⟨off + j.1, by omega⟩ :=
      Fin.ext (by rw [hval k, hval j, congrArg Fin.val hk])
    exact Fin.le_def.mpr (Nat.add_le_add_iff_left.mp (h ⟨off + k.1, by omega⟩ hwk))

private theorem toDyckWord_eq_of_shift {n m : ℕ} (w : StirlingPermutation n)
    (w' : StirlingPermutation m) (q : DyckWord) (hqlen : q.toList.length = 2 * m)
    (off sh : ℕ) (hbound : off + 2 * m ≤ 2 * n)
    (hval : ∀ j : Fin (2 * m), (w ⟨off + j.1, by omega⟩).1 = (w' j).1 + sh)
    (hmem : ∀ j : Fin (2 * m), ∀ i : Fin (2 * n),
      w i = w ⟨off + j.1, by omega⟩ → off ≤ i.1 ∧ i.1 < off + 2 * m)
    (hq : ∀ j : Fin (2 * m),
      q.toList[j.1]'(by rw [hqlen]; exact j.isLt) =
        (toDyckWord w).1.toList[off + j.1]'(by rw [length_toDyckWord]; omega)) :
    (toDyckWord w').1 = q := by
  refine DyckWord.ext (List.ext_getElem (by rw [length_toDyckWord, hqlen]) fun j hj _ ↦ ?_)
  have hj_len : j < 2 * m := by rwa [length_toDyckWord] at hj
  rw [toDyckWord_getElem w' ⟨j, hj_len⟩, hq ⟨j, hj_len⟩, toDyckWord_getElem w ⟨off + j, by omega⟩]
  simp only [isFirstOcc_shift_iff w w' off sh hbound hval hmem ⟨j, hj_len⟩]

private theorem ofDyckPerm_secondPos_lt (p : DyckWord) {v : Fin p.semilength}
    (hp : p ≠ 0) (hv : v.1 < p.outsidePart.semilength) :
    ((ofDyckPerm p rfl).secondPos v).1 =
      2 * p.insidePart.semilength + 2 +
        ((ofDyckPerm p.outsidePart rfl).secondPos ⟨v.1, hv⟩).1 := by
  let w := ofDyckPerm p rfl; let w₂ := ofDyckPerm p.outsidePart rfl
  have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
  let j₀ : Fin (2 * p.semilength) :=
    ⟨2 * p.insidePart.semilength + 2 + (w₂.secondPos ⟨v.1, hv⟩).1, by omega⟩
  have hw_j₀ : w j₀ = v := Fin.ext (by
    change (ofDyckList p)[2 * p.insidePart.semilength + 2 + (w₂.secondPos ⟨v.1, hv⟩).1]'_ = v.1
    rw [ofDyckList_getElem_outside hp (by omega) (by omega)]
    have hsec := congrArg Fin.val (w₂.apply_secondPos ⟨v.1, hv⟩)
    change (ofDyckList p.outsidePart)[(w₂.secondPos ⟨v.1, hv⟩).1]'_ = v.1 at hsec
    rw [list_getElem_congr_idx (j := (w₂.secondPos ⟨v.1, hv⟩).1) (by omega) _
      (by rw [length_ofDyckList]; exact (w₂.secondPos _).isLt)]
    exact hsec)
  have hle_j₀ : ∀ j : Fin (2 * p.semilength), w j = v → j ≤ j₀ := fun j hj ↦ by
    have hj_val : (ofDyckList p)[j.1]'_ = v.1 := congrArg Fin.val hj
    have hj_out := ofDyckList_outside_region hp j.isLt (by rw [hj_val]; exact hv)
    have hw₂_eq : w₂ ⟨j.1 - (2 * p.insidePart.semilength + 2), by omega⟩ = ⟨v.1, hv⟩ := Fin.ext (by
      change (ofDyckList p.outsidePart)[j.1 - (2 * p.insidePart.semilength + 2)]'_ = v.1
      rw [← ofDyckList_getElem_outside hp hj_out j.isLt]; exact hj_val)
    have hle₂ : j.1 - (2 * p.insidePart.semilength + 2) ≤ (w₂.secondPos ⟨v.1, hv⟩).1 :=
      w₂.le_secondPos_of_eq hw₂_eq
    exact Fin.le_def.mpr (by dsimp [j₀]; omega)
  exact congrArg Fin.val (secondPos_eq_of_forall_le w v j₀ hw_j₀ hle_j₀)

private theorem ofDyckPerm_secondPos_eq (p : DyckWord) {v : Fin p.semilength}
    (hp : p ≠ 0) (hv : v.1 = p.outsidePart.semilength) :
    ((ofDyckPerm p rfl).secondPos v).1 = 2 * p.insidePart.semilength + 1 := by
  let w := ofDyckPerm p rfl
  have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
  let j₀ : Fin (2 * p.semilength) := ⟨2 * p.insidePart.semilength + 1, by omega⟩
  have hw_j₀ : w j₀ = v := Fin.ext (by
    change (ofDyckList p)[2 * p.insidePart.semilength + 1]'_ = v.1
    rw [ofDyckList_getElem_mid hp, hv])
  have hle_j₀ : ∀ j : Fin (2 * p.semilength), w j = v → j ≤ j₀ := fun j hj ↦ by
    have hj_val : (ofDyckList p)[j.1]'_ = v.1 := congrArg Fin.val hj
    have hjlt := j.isLt; rw [hv] at hj_val
    refine Fin.le_def.mpr (not_lt.mp fun hlt ↦ ?_)
    have hlt' : 2 * p.insidePart.semilength + 2 ≤ j.1 := hlt
    rw [ofDyckList_getElem_outside hp hlt' hjlt] at hj_val
    have hmem := mem_ofDyckList_lt (@List.getElem_mem _ (ofDyckList p.outsidePart)
      (j.1 - (2 * p.insidePart.semilength + 2)) (by rw [length_ofDyckList]; omega))
    omega
  exact congrArg Fin.val (secondPos_eq_of_forall_le w v j₀ hw_j₀ hle_j₀)

private theorem ofDyckPerm_secondPos_gt (p : DyckWord) {v : Fin p.semilength}
    (hp : p ≠ 0) (hv : p.outsidePart.semilength < v.1) :
    ((ofDyckPerm p rfl).secondPos v).1 =
      1 + ((ofDyckPerm p.insidePart rfl).secondPos
        ⟨v.1 - (p.outsidePart.semilength + 1), by
          have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
          omega⟩).1 := by
  let w := ofDyckPerm p rfl; let w₁ := ofDyckPerm p.insidePart rfl
  have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
  let u : Fin p.insidePart.semilength := ⟨v.1 - (p.outsidePart.semilength + 1), by omega⟩
  let j₀ : Fin (2 * p.semilength) := ⟨1 + (w₁.secondPos u).1, by omega⟩
  have hw_j₀ : w j₀ = v := Fin.ext (by
    change (ofDyckList p)[1 + (w₁.secondPos u).1]'_ = v.1
    rw [ofDyckList_getElem_inside hp (by omega) (by omega)]
    have hval := congrArg Fin.val (w₁.apply_secondPos u)
    change (ofDyckList p.insidePart)[(w₁.secondPos u).1]'_ = u.1 at hval
    rw [list_getElem_congr_idx (j := (w₁.secondPos u).1) (by omega) _
      (by rw [length_ofDyckList]; exact (w₁.secondPos u).isLt)]
    have hu : u.1 = v.1 - (p.outsidePart.semilength + 1) := rfl; omega)
  have hle_j₀ : ∀ j : Fin (2 * p.semilength), w j = v → j ≤ j₀ := fun j hj ↦ by
    have hj_val : (ofDyckList p)[j.1]'_ = v.1 := congrArg Fin.val hj
    have hj_in := ofDyckList_inside_region hp j.isLt (by rw [hj_val]; exact hv)
    have hw₁_eq : w₁ ⟨j.1 - 1, by omega⟩ = u := Fin.ext (by
      change (ofDyckList p.insidePart)[j.1 - 1]'_ = u.1
      have hget := ofDyckList_getElem_inside hp hj_in.1 hj_in.2
      have hu : u.1 = v.1 - (p.outsidePart.semilength + 1) := rfl; omega)
    have hle₁ : j.1 - 1 ≤ (w₁.secondPos u).1 := w₁.le_secondPos_of_eq hw₁_eq
    exact Fin.le_def.mpr (by dsimp [j₀]; omega)
  exact congrArg Fin.val (secondPos_eq_of_forall_le w v j₀ hw_j₀ hle_j₀)

private theorem strictAnti_secondPos_ofDyckPerm (p : DyckWord) :
    StrictAnti (ofDyckPerm p rfl).secondPos := by
  by_cases hp : p = 0
  · subst hp; intro a; exact Fin.elim0 (by simpa using a)
  · have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
    have ih_in := strictAnti_secondPos_ofDyckPerm p.insidePart
    have ih_out := strictAnti_secondPos_ofDyckPerm p.outsidePart
    intro a b hab
    change ((ofDyckPerm p rfl).secondPos b).1 < ((ofDyckPerm p rfl).secondPos a).1
    have hab' : a.1 < b.1 := hab
    rcases lt_trichotomy b.1 p.outsidePart.semilength with hbm | hbm | hbm
    · have ham : a.1 < p.outsidePart.semilength := lt_trans hab' hbm
      rw [ofDyckPerm_secondPos_lt p hp hbm, ofDyckPerm_secondPos_lt p hp ham]
      exact Nat.add_lt_add_left (ih_out (Fin.lt_def.mpr hab')) _
    · have ham : a.1 < p.outsidePart.semilength := by omega
      rw [ofDyckPerm_secondPos_eq p hp hbm, ofDyckPerm_secondPos_lt p hp ham]; omega
    · rw [ofDyckPerm_secondPos_gt p hp hbm]
      rcases lt_trichotomy a.1 p.outsidePart.semilength with ham | ham | ham
      · rw [ofDyckPerm_secondPos_lt p hp ham]
        have := ((ofDyckPerm p.insidePart rfl).secondPos
          ⟨b.1 - (p.outsidePart.semilength + 1), by omega⟩).isLt; omega
      · rw [ofDyckPerm_secondPos_eq p hp ham]
        have := ((ofDyckPerm p.insidePart rfl).secondPos
          ⟨b.1 - (p.outsidePart.semilength + 1), by omega⟩).isLt; omega
      · rw [ofDyckPerm_secondPos_gt p hp ham]
        exact Nat.add_lt_add_left (ih_in (Fin.lt_def.mpr (by dsimp; omega))) 1
termination_by p.semilength
decreasing_by exacts [DyckWord.semilength_insidePart_lt hp, DyckWord.semilength_outsidePart_lt hp]

private theorem isExtremelyLucky_ofDyckPerm (p : DyckWord) {n : ℕ} (hp : p.semilength = n) :
    IsExtremelyLucky (ofDyckPerm p hp) := by
  subst hp
  exact (isExtremelyLucky_iff_secondPos_strictAnti (ofDyckPerm p rfl)).mpr
    (strictAnti_secondPos_ofDyckPerm p)

private theorem dyckWord_toList_split {p : DyckWord} (hp : p ≠ 0) :
    p.toList = DyckStep.U :: (p.insidePart.toList ++ DyckStep.D :: p.outsidePart.toList) := by
  have hnest := congrArg DyckWord.toList (DyckWord.nest_insidePart_add_outsidePart hp)
  rw [← hnest]
  change ([DyckStep.U] ++ p.insidePart.toList ++ [DyckStep.D]) ++ p.outsidePart.toList =
    DyckStep.U :: (p.insidePart.toList ++ DyckStep.D :: p.outsidePart.toList)
  simp [List.append_assoc]

private theorem dyckWord_getElem_inside {p : DyckWord} (hp : p ≠ 0) {j : ℕ}
    (hj : j < 2 * p.insidePart.semilength) :
    p.insidePart.toList[j]'(by rw [← DyckWord.two_mul_semilength_eq_length]; exact hj) =
      p.toList[1 + j]'(by
        have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
        rw [← DyckWord.two_mul_semilength_eq_length]; omega) := by
  have hsplit := dyckWord_toList_split hp
  have hlen_in : p.insidePart.toList.length = 2 * p.insidePart.semilength :=
    DyckWord.two_mul_semilength_eq_length.symm
  have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
  symm
  rw [list_getElem_congr_idx (j := j + 1) (by omega)
    (by rw [← DyckWord.two_mul_semilength_eq_length]; omega)
    (by rw [← DyckWord.two_mul_semilength_eq_length]; omega)]
  simp only [hsplit, List.getElem_cons_succ]
  exact List.getElem_append_left (by rw [hlen_in]; exact hj)

private theorem dyckWord_getElem_outside {p : DyckWord} (hp : p ≠ 0) {j : ℕ}
    (hj : j < 2 * p.outsidePart.semilength) :
    p.outsidePart.toList[j]'(by rw [← DyckWord.two_mul_semilength_eq_length]; exact hj) =
      p.toList[2 * p.insidePart.semilength + 2 + j]'(by
        have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
        rw [← DyckWord.two_mul_semilength_eq_length]; omega) := by
  have hsplit := dyckWord_toList_split hp
  have hlen_in : p.insidePart.toList.length = 2 * p.insidePart.semilength :=
    DyckWord.two_mul_semilength_eq_length.symm
  have hlen_out : p.outsidePart.toList.length = 2 * p.outsidePart.semilength :=
    DyckWord.two_mul_semilength_eq_length.symm
  have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
  symm
  rw [list_getElem_congr_idx (j := (2 * p.insidePart.semilength + 1 + j) + 1) (by omega)
    (by rw [← DyckWord.two_mul_semilength_eq_length]; omega)
    (by rw [← DyckWord.two_mul_semilength_eq_length]; omega)]
  simp only [hsplit, List.getElem_cons_succ]
  rw [List.getElem_append_right (by rw [hlen_in]; omega),
    list_getElem_congr_idx (j := j + 1) (by rw [hlen_in]; omega)
      (by simp only [List.length_cons, hlen_in, hlen_out]; omega)
      (by simp only [List.length_cons, hlen_out]; omega),
    List.getElem_cons_succ]

private theorem toDyckWord_ofDyckPerm (p : DyckWord) :
    (toDyckWord (ofDyckPerm p rfl)).1 = p := by
  by_cases hp : p = 0
  · subst hp; rw [DyckWord.ext_iff]; simp [toDyckWord_toList]; rfl
  · have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
    have hsplit := dyckWord_toList_split hp
    have hlen_in : p.insidePart.toList.length = 2 * p.insidePart.semilength :=
      DyckWord.two_mul_semilength_eq_length.symm
    have hlen_out : p.outsidePart.toList.length = 2 * p.outsidePart.semilength :=
      DyckWord.two_mul_semilength_eq_length.symm
    have ih_in := congrArg DyckWord.toList (toDyckWord_ofDyckPerm p.insidePart)
    have ih_out := congrArg DyckWord.toList (toDyckWord_ofDyckPerm p.outsidePart)
    let w := ofDyckPerm p rfl; let w₁ := ofDyckPerm p.insidePart rfl
    let w₂ := ofDyckPerm p.outsidePart rfl
    refine DyckWord.ext (List.ext_getElem (by
      rw [length_toDyckWord, DyckWord.two_mul_semilength_eq_length]) fun i hi _ ↦ ?_)
    have hi_len : i < 2 * p.semilength := by rwa [length_toDyckWord] at hi
    rw [toDyckWord_getElem w ⟨i, hi_len⟩]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · have h0 : w.IsFirstOcc ⟨0, hi_len⟩ :=
        (w.isFirstOcc_iff_forall_le ⟨0, hi_len⟩).mpr fun j _ ↦ Fin.le_def.mpr (Nat.zero_le j.1)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]; simp only [hsplit, List.getElem_cons_zero]
    · rcases lt_trichotomy i (2 * p.insidePart.semilength + 1) with hi_in | hi_mid | hi_out
      · have hfirst_iff := isFirstOcc_shift_iff w w₁ 1 (p.outsidePart.semilength + 1) (by omega)
          (fun j ↦ by
            have hj := j.isLt
            have hget := ofDyckList_getElem_inside hp (i := 1 + j.1) (by omega) (by omega)
            change (ofDyckList p)[1 + j.1]'_ = (ofDyckList p.insidePart)[j.1]'_ + _
            rw [hget]
            exact congrArg (· + (p.outsidePart.semilength + 1))
              (list_getElem_congr_idx (by omega) _ _))
          (fun j k hk ↦ by
            have hj := j.isLt
            have hkv : (ofDyckList p)[k.1]'_ = (ofDyckList p)[1 + j.1]'_ := congrArg Fin.val hk
            have hget := ofDyckList_getElem_inside hp (i := 1 + j.1) (by omega) (by omega)
            have hgt : p.outsidePart.semilength <
                (ofDyckList p)[1 + j.1]'(by rw [length_ofDyckList]; omega) :=
              lt_of_lt_of_eq (by omega) hget.symm
            have hreg := ofDyckList_inside_region hp k.isLt (by rw [hkv]; exact hgt)
            exact ⟨hreg.1, by omega⟩)
          ⟨i - 1, by omega⟩
        rw [(Fin.ext (by dsimp; omega) :
          (⟨1 + (i - 1), by omega⟩ : Fin (2 * p.semilength)) = ⟨i, hi_len⟩)] at hfirst_iff
        have hstep := toDyckWord_getElem w₁ ⟨i - 1, by omega⟩
        have hin_get := list_getElem_eq_of_eq ih_in (k := i - 1)
          (by rw [length_toDyckWord]; omega) (by rw [hlen_in]; omega)
        have hp_eq := dyckWord_getElem_inside hp (j := i - 1) (by omega)
        rw [list_getElem_congr_idx (l := p.toList) (i := i) (j := 1 + (i - 1)) (by omega) _
          (by rw [← DyckWord.two_mul_semilength_eq_length]; omega)]
        rw [← hp_eq, ← hin_get, hstep]; simp only [hfirst_iff]
      · subst hi_mid
        have hnot : ¬ w.IsFirstOcc ⟨2 * p.insidePart.semilength + 1, hi_len⟩ := by
          rw [w.isFirstOcc_iff_forall_le]; push Not
          refine ⟨⟨0, by omega⟩, Fin.ext ?_, Fin.lt_def.mpr hi_pos⟩
          change (ofDyckList p)[0]'_ = (ofDyckList p)[2 * p.insidePart.semilength + 1]'_
          rw [ofDyckList_getElem_zero hp, ofDyckList_getElem_mid hp]
        have hp_get : p.toList[2 * p.insidePart.semilength + 1]'(by
            rw [← DyckWord.two_mul_semilength_eq_length]; omega) = DyckStep.D := by
          simp only [hsplit, List.getElem_cons_succ]
          rw [List.getElem_append_right (by rw [hlen_in]),
            list_getElem_congr_idx (j := 0) (by rw [hlen_in]; omega)
              (by simp only [List.length_cons, hlen_in, hlen_out]; omega) (by simp),
            List.getElem_cons_zero]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hp_get]
      · have hfirst_iff := isFirstOcc_shift_iff w w₂ (2 * p.insidePart.semilength + 2) 0
          (by omega)
          (fun j ↦ by
            have hj := j.isLt
            have hget := ofDyckList_getElem_outside hp
              (i := 2 * p.insidePart.semilength + 2 + j.1) (by omega) (by omega)
            change (ofDyckList p)[2 * p.insidePart.semilength + 2 + j.1]'_ =
              (ofDyckList p.outsidePart)[j.1]'_ + 0
            rw [hget, add_zero]; exact list_getElem_congr_idx (by omega) _ _)
          (fun j k hk ↦ by
            have hj := j.isLt
            have hkv : (ofDyckList p)[k.1]'_ =
                (ofDyckList p)[2 * p.insidePart.semilength + 2 + j.1]'_ := congrArg Fin.val hk
            have hget := ofDyckList_getElem_outside hp
              (i := 2 * p.insidePart.semilength + 2 + j.1) (by omega) (by omega)
            have hlt : (ofDyckList p)[2 * p.insidePart.semilength + 2 + j.1]'(by
                rw [length_ofDyckList]; omega) < p.outsidePart.semilength :=
              lt_of_eq_of_lt hget (mem_ofDyckList_lt (@List.getElem_mem _
                (ofDyckList p.outsidePart) _ _))
            have hk_out := ofDyckList_outside_region hp k.isLt (by rw [hkv]; exact hlt)
            exact ⟨hk_out, by have := k.isLt; omega⟩)
          ⟨i - (2 * p.insidePart.semilength + 2), by omega⟩
        rw [(Fin.ext (by dsimp; omega) : (⟨2 * p.insidePart.semilength + 2 +
          (i - (2 * p.insidePart.semilength + 2)), by omega⟩ : Fin (2 * p.semilength)) =
            ⟨i, hi_len⟩)] at hfirst_iff
        have hstep := toDyckWord_getElem w₂ ⟨i - (2 * p.insidePart.semilength + 2), by omega⟩
        have hout_get := list_getElem_eq_of_eq ih_out
          (k := i - (2 * p.insidePart.semilength + 2))
          (by rw [length_toDyckWord]; omega) (by rw [hlen_out]; omega)
        have hp_eq := dyckWord_getElem_outside hp
          (j := i - (2 * p.insidePart.semilength + 2)) (by omega)
        rw [list_getElem_congr_idx (l := p.toList) (i := i)
          (j := 2 * p.insidePart.semilength + 2 + (i - (2 * p.insidePart.semilength + 2)))
          (by omega) _ (by rw [← DyckWord.two_mul_semilength_eq_length]; omega)]
        rw [← hp_eq, ← hout_get, hstep]; simp only [hfirst_iff]
termination_by p.semilength
decreasing_by exacts [DyckWord.semilength_insidePart_lt hp, DyckWord.semilength_outsidePart_lt hp]

/-- Decode a Dyck word of semilength `n` into an extremely lucky Stirling permutation of
order `n`. -/
def ofDyckWord {n : ℕ} (p : { p : DyckWord // p.semilength = n }) :
    { w : StirlingPermutation n // IsExtremelyLucky w } :=
  ⟨ofDyckPerm p.1 p.2, isExtremelyLucky_ofDyckPerm p.1 p.2⟩

/-- Pointwise evaluation of `ofDyckWord`. -/
theorem ofDyckWord_apply {n : ℕ} (p : { p : DyckWord // p.semilength = n }) (i : Fin (2 * n)) :
    ((ofDyckWord p).1 i).1 =
      (ofDyckList p.1)[i.1]'(by rw [length_ofDyckList, p.2]; exact i.isLt) := by rfl

private theorem firstPos_lt_succ_secondPos_iff {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n) :
    let v₀ := w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩
    let r := (w.secondPos v₀).1
    ∀ u : Fin n, (w.firstPos u).1 < r + 1 ↔ (w.secondPos u).1 < r + 1 := by
  intro v₀ r u
  have hfp0 : w.firstPos v₀ = ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ :=
    Fin.ext (Nat.eq_zero_of_le_zero (w.firstPos_le_of_eq rfl))
  constructor
  · intro hfu; rcases eq_or_ne u v₀ with rfl | huv
    · exact Nat.lt_succ_self r
    · have hne0 : (w.firstPos u).1 ≠ 0 := fun h0 ↦ huv (by
        have h := congrArg w (Fin.ext h0 : w.firstPos u = ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩)
        rwa [w.apply_firstPos] at h)
      have hner : (w.firstPos u).1 ≠ r := fun hr ↦ huv (by
        have h := congrArg w (Fin.ext hr : w.firstPos u = w.secondPos v₀)
        rwa [w.apply_firstPos, w.apply_secondPos] at h)
      have hv_lt : v₀ < u := by
        have hbet := w.lt_of_firstPos_lt_lt_secondPos
          (Fin.lt_def.mpr (by rw [hfp0]; exact Nat.pos_of_ne_zero hne0)) (Fin.lt_def.mpr (by omega))
        rwa [w.apply_firstPos] at hbet
      have hsec_ne : (w.secondPos u).1 ≠ r := fun hr ↦ huv (w.secondPos_injective (Fin.ext hr))
      have hsec_lt : (w.secondPos u).1 < r := by
        by_contra hge
        have hbet := w.lt_of_firstPos_lt_lt_secondPos (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr (by omega) : w.secondPos v₀ < w.secondPos u)
        rw [w.apply_secondPos] at hbet; exact absurd (lt_trans hv_lt hbet) (lt_irrefl v₀)
      exact Nat.lt_succ_of_lt hsec_lt
  · exact fun hsu ↦ lt_trans (w.firstPos_lt_secondPos u) hsu

private theorem firstReturn_toDyckWord_eq {n : ℕ} (hn : 0 < n) (w : StirlingPermutation n) :
    (toDyckWord w).1.firstReturn =
      (w.secondPos (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩)).1 := by
  let p := (toDyckWord w).1; let i₀ : Fin (2 * n) := ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩
  let v₀ := w i₀; let r := (w.secondPos v₀).1
  have hfp0 : w.firstPos v₀ = i₀ := Fin.ext (Nat.eq_zero_of_le_zero (w.firstPos_le_of_eq rfl))
  have hr_lt : r < 2 * n := (w.secondPos v₀).isLt
  have hlen : p.toList.length = 2 * n := length_toDyckWord w
  have htake_eq :
      (p.toList.take (r + 1)).count DyckStep.U = (p.toList.take (r + 1)).count DyckStep.D := by
    change ((toDyckWord w).1.toList.take (r + 1)).count DyckStep.U =
      ((toDyckWord w).1.toList.take (r + 1)).count DyckStep.D
    rw [toDyckWord_toList, count_take_ofFn, count_take_ofFn]
    have hcardU :
        (Finset.univ.filter fun i : Fin (2 * n) ↦
            i.1 < r + 1 ∧ (if w.IsFirstOcc i then DyckStep.U else DyckStep.D) =
              DyckStep.U).card =
          (Finset.univ.filter fun u : Fin n ↦ (w.firstPos u).1 < r + 1).card := by
      rw [← card_filter_firstOcc_lt w (r + 1)]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_UD_eq_U_iff]
    have hcardD :
        (Finset.univ.filter fun i : Fin (2 * n) ↦
            i.1 < r + 1 ∧ (if w.IsFirstOcc i then DyckStep.U else DyckStep.D) =
              DyckStep.D).card =
          (Finset.univ.filter fun u : Fin n ↦ (w.secondPos u).1 < r + 1).card := by
      refine Finset.card_bij (fun i _ ↦ w i)
        (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun u hu ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_UD_eq_D_iff] at hi ⊢
        rw [← (w.isSecondOcc_iff i).mp ((w.not_isFirstOcc_iff i).mp hi.2)]; exact hi.1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_UD_eq_D_iff] at hi₁ hi₂
        have hs1 := (w.isSecondOcc_iff i₁).mp ((w.not_isFirstOcc_iff i₁).mp hi₁.2)
        have hs2 := (w.isSecondOcc_iff i₂).mp ((w.not_isFirstOcc_iff i₂).mp hi₂.2)
        rw [hs1, hs2, heq]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨w.secondPos u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu,
          (ite_UD_eq_D_iff _).mpr ((w.not_isFirstOcc_iff _).mpr (w.isSecondOcc_secondPos u))⟩,
          w.apply_secondPos u⟩
    rw [hcardU, hcardD]; congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact firstPos_lt_succ_secondPos_iff hn w u
  have htake_ne : ∀ j < r,
      (p.toList.take (j + 1)).count DyckStep.U ≠ (p.toList.take (j + 1)).count DyckStep.D := by
    intro j hj
    change ((toDyckWord w).1.toList.take (j + 1)).count DyckStep.U ≠
      ((toDyckWord w).1.toList.take (j + 1)).count DyckStep.D
    rw [toDyckWord_toList, count_take_ofFn, count_take_ofFn]
    let f : Fin (2 * n) → DyckStep := fun i ↦ if w.IsFirstOcc i then DyckStep.U else DyckStep.D
    let Uset := Finset.univ.filter fun i : Fin (2 * n) ↦ i.1 < j + 1 ∧ f i = DyckStep.U
    let Dset := Finset.univ.filter fun i : Fin (2 * n) ↦ i.1 < j + 1 ∧ f i = DyckStep.D
    have hi₀_mem : i₀ ∈ Uset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_lt_succ j,
      (ite_UD_eq_U_iff _).mpr ((w.isFirstOcc_iff i₀).mpr hfp0.symm)⟩
    have hle_erase : Dset.card ≤ (Uset.erase i₀).card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ w.firstPos (w i)) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and, Dset, Uset, f, ite_UD_eq_D_iff, ite_UD_eq_U_iff] at hi ⊢
        have hsec := (w.isSecondOcc_iff i).mp ((w.not_isFirstOcc_iff i).mp hi.2)
        have hne0 : w.firstPos (w i) ≠ i₀ := fun h0 ↦ by
          have heq := congrArg w h0; rw [w.apply_firstPos] at heq
          have hir : i.1 = r := congrArg Fin.val (by rw [hsec, heq])
          have hij : i.1 < j + 1 := hi.1; omega
        have hlt : (w.firstPos (w i)).1 < i.1 := lt_of_lt_of_eq
          (Fin.lt_def.mp (w.firstPos_lt_secondPos (w i))) (congrArg Fin.val hsec.symm)
        exact ⟨hne0, lt_trans hlt hi.1, w.isFirstOcc_firstPos (w i)⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Dset, f,
          ite_UD_eq_D_iff] at hi₁ hi₂
        have hs₁ := (w.isSecondOcc_iff i₁).mp ((w.not_isFirstOcc_iff i₁).mp hi₁.2)
        have hs₂ := (w.isSecondOcc_iff i₂).mp ((w.not_isFirstOcc_iff i₂).mp hi₂.2)
        have hw_eq : w i₁ = w i₂ := by
          have h' := congrArg w heq; simpa [w.apply_firstPos] using h'
        rw [hs₁, hs₂, hw_eq]
    have hcard := Finset.card_erase_add_one hi₀_mem; change Uset.card ≠ Dset.card; omega
  rw [DyckWord.firstReturn, List.findIdx_eq (by rw [List.length_range, hlen]; exact hr_lt)]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, List.getElem_range]
  exact ⟨htake_eq, htake_ne⟩

private theorem splitInside_mem {n n₁ n₂ : ℕ} (w : StirlingPermutation n) (hn : 0 < n)
    (hm : (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 = n₂)
    (hr : (w.secondPos (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩)).1 = 2 * n₁ + 1)
    (hsum : n₁ + n₂ + 1 = n)
    (hlt : ∀ i : Fin (2 * n), 2 * n₁ + 1 < i.1 → (w i).1 < n₂)
    {i : Fin (2 * n)} {u : Fin n₁} (hi : w i = ⟨n₂ + 1 + u.1, by have := u.isLt; omega⟩) :
    1 ≤ i.1 ∧ i.1 < 2 * n₁ + 1 := by
  have hu : u.1 < n₁ := u.isLt
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [show i = ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ from Fin.ext hi0] at hi
    have hv := congrArg Fin.val hi
    change (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 = n₂ + 1 + u.1 at hv; omega
  · refine ⟨hipos, ?_⟩; by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with hir | hir
    · rw [show i = w.secondPos (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩) from
        Fin.ext (hir.symm.trans hr.symm), w.apply_secondPos] at hi
      have hv := congrArg Fin.val hi
      change (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 = n₂ + 1 + u.1 at hv; omega
    · have hlti := hlt i hir; have hv := congrArg Fin.val hi
      change (w i).1 = n₂ + 1 + u.1 at hv; omega

private theorem splitOutside_mem {n n₁ n₂ : ℕ} (w : StirlingPermutation n) (hn : 0 < n)
    (hm : (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 = n₂)
    (hr : (w.secondPos (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩)).1 = 2 * n₁ + 1)
    (hgt : ∀ i : Fin (2 * n), 0 < i.1 → i.1 < 2 * n₁ + 1 → n₂ < (w i).1)
    {i : Fin (2 * n)} {u : Fin n₂} (hi : (w i).1 = u.1) : 2 * n₁ + 2 ≤ i.1 := by
  have hu : u.1 < n₂ := u.isLt
  by_contra hlt
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [show i = ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩ from Fin.ext hi0] at hi; omega
  · rcases lt_or_ge i.1 (2 * n₁ + 1) with hir | hge
    · have := hgt i hipos hir; omega
    · have hir : i.1 = 2 * n₁ + 1 := by omega
      rw [show i = w.secondPos (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩) from
        Fin.ext (hir.trans hr.symm), w.apply_secondPos] at hi; omega

private def splitInside {n n₁ n₂ : ℕ} (w : StirlingPermutation n) (hn : 0 < n)
    (hm : (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 = n₂)
    (hr : (w.secondPos (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩)).1 = 2 * n₁ + 1)
    (hsum : n₁ + n₂ + 1 = n)
    (hgt : ∀ i : Fin (2 * n), 0 < i.1 → i.1 < 2 * n₁ + 1 → n₂ < (w i).1)
    (hlt : ∀ i : Fin (2 * n), 2 * n₁ + 1 < i.1 → (w i).1 < n₂) :
    StirlingPermutation n₁ where
  toFun j := ⟨(w ⟨1 + j.1, by omega⟩).1 - (n₂ + 1), by
    have hj : j.1 < 2 * n₁ := j.isLt
    have hgtj := hgt ⟨1 + j.1, by omega⟩ (by simp) (by simp; omega)
    have hltw := (w ⟨1 + j.1, by omega⟩).isLt; omega⟩
  count_eq_two' u := by
    have hu : u.1 < n₁ := u.isLt; let u' : Fin n := ⟨n₂ + 1 + u.1, by omega⟩
    refine Eq.trans ?_ (w.count_eq_two u')
    refine Finset.card_bij (fun j _ ↦ ⟨1 + j.1, by omega⟩)
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ Fin.ext (by
        have h := congrArg (Fin.val : Fin (2 * n) → ℕ) heq; dsimp at h; omega)) (fun i hi ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hjv := congrArg Fin.val hj
      have hgtj := hgt ⟨1 + j.1, by omega⟩ (by simp) (by simp; omega)
      change (w ⟨1 + j.1, by omega⟩).1 - (n₂ + 1) = u.1 at hjv
      change n₂ < (w ⟨1 + j.1, by omega⟩).1 at hgtj
      exact Fin.ext (by dsimp [u']; omega)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi_in := splitInside_mem w hn hm hr hsum hlt hi
      refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩,
        Fin.ext (by dsimp; omega)⟩
      have hiv := congrArg Fin.val hi
      have hieq : (⟨1 + (i.1 - 1), by omega⟩ : Fin (2 * n)) = i := Fin.ext (by dsimp; omega)
      change (w ⟨1 + (i.1 - 1), by omega⟩).1 - (n₂ + 1) = u.1; rw [hieq, hiv]; dsimp [u']; omega
  stirling' j₁ j₂ j₃ h₁₂ h₂₃ h₁₃ := by
    have hgt1 := hgt ⟨1 + j₁.1, by omega⟩ (by simp) (by simp; omega)
    have hgt2 := hgt ⟨1 + j₂.1, by omega⟩ (by simp) (by simp; omega)
    have hgt3 := hgt ⟨1 + j₃.1, by omega⟩ (by simp) (by simp; omega)
    have hw13 : w ⟨1 + j₁.1, by omega⟩ = w ⟨1 + j₃.1, by omega⟩ := Fin.ext (by
      have h := congrArg Fin.val h₁₃
      change (w ⟨1 + j₁.1, by omega⟩).1 - (n₂ + 1) = (w ⟨1 + j₃.1, by omega⟩).1 - (n₂ + 1) at h
      omega)
    have hst : (w ⟨1 + j₁.1, by omega⟩).1 < (w ⟨1 + j₂.1, by omega⟩).1 :=
      w.stirling (Fin.lt_def.mpr (by dsimp; exact Nat.add_lt_add_left (Fin.lt_def.mp h₁₂) 1))
        (Fin.lt_def.mpr (by dsimp; exact Nat.add_lt_add_left (Fin.lt_def.mp h₂₃) 1)) hw13
    exact Fin.lt_def.mpr (by dsimp; omega)

private def splitOutside {n n₁ n₂ : ℕ} (w : StirlingPermutation n) (hn : 0 < n)
    (hm : (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 = n₂)
    (hr : (w.secondPos (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩)).1 = 2 * n₁ + 1)
    (hsum : n₁ + n₂ + 1 = n)
    (hgt : ∀ i : Fin (2 * n), 0 < i.1 → i.1 < 2 * n₁ + 1 → n₂ < (w i).1)
    (hlt : ∀ i : Fin (2 * n), 2 * n₁ + 1 < i.1 → (w i).1 < n₂) :
    StirlingPermutation n₂ where
  toFun j := ⟨(w ⟨2 * n₁ + 2 + j.1, by omega⟩).1, hlt ⟨2 * n₁ + 2 + j.1, by omega⟩ (by
    change 2 * n₁ + 1 < 2 * n₁ + 2 + j.1; omega)⟩
  count_eq_two' u := by
    have hu : u.1 < n₂ := u.isLt; let u' : Fin n := ⟨u.1, by omega⟩
    refine Eq.trans ?_ (w.count_eq_two u')
    refine Finset.card_bij (fun j _ ↦ ⟨2 * n₁ + 2 + j.1, by omega⟩)
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ Fin.ext (by
        have h := congrArg (Fin.val : Fin (2 * n) → ℕ) heq; dsimp at h; omega)) (fun i hi ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Fin.ext (congrArg (Fin.val : Fin n₂ → ℕ) hj)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hiv := congrArg Fin.val hi
      have hi_out := splitOutside_mem w hn hm hr hgt hiv
      refine ⟨⟨i.1 - (2 * n₁ + 2), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.ext ?_⟩, Fin.ext (by dsimp; omega)⟩
      have hieq : (⟨2 * n₁ + 2 + (i.1 - (2 * n₁ + 2)), by omega⟩ : Fin (2 * n)) = i :=
        Fin.ext (by dsimp; omega)
      change (w ⟨2 * n₁ + 2 + (i.1 - (2 * n₁ + 2)), by omega⟩).1 = u.1; rw [hieq, hiv]
  stirling' j₁ j₂ j₃ h₁₂ h₂₃ h₁₃ := by
    have hw13 : w ⟨2 * n₁ + 2 + j₁.1, by omega⟩ = w ⟨2 * n₁ + 2 + j₃.1, by omega⟩ :=
      Fin.ext (congrArg (Fin.val : Fin n₂ → ℕ) h₁₃)
    exact Fin.lt_def.mpr (w.stirling
      (Fin.lt_def.mpr (by dsimp; exact Nat.add_lt_add_left (Fin.lt_def.mp h₁₂) _))
      (Fin.lt_def.mpr (by dsimp; exact Nat.add_lt_add_left (Fin.lt_def.mp h₂₃) _)) hw13)

private theorem isExtremelyLucky_splitInside {n n₁ n₂ : ℕ} (w : StirlingPermutation n)
    (hw : StrictAnti w.secondPos) (hn : 0 < n)
    (hm : (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 = n₂)
    (hr : (w.secondPos (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩)).1 = 2 * n₁ + 1)
    (hsum : n₁ + n₂ + 1 = n)
    (hgt : ∀ i : Fin (2 * n), 0 < i.1 → i.1 < 2 * n₁ + 1 → n₂ < (w i).1)
    (hlt : ∀ i : Fin (2 * n), 2 * n₁ + 1 < i.1 → (w i).1 < n₂) :
    IsExtremelyLucky (splitInside w hn hm hr hsum hgt hlt) := by
  let hw₁ := splitInside w hn hm hr hsum hgt hlt
  have hsec : ∀ u : Fin n₁, (hw₁.secondPos u).1 + 1 = (w.secondPos ⟨n₂ + 1 + u.1, by
      have := u.isLt; omega⟩).1 := fun u ↦ by
    have hu := u.isLt; let u' : Fin n := ⟨n₂ + 1 + u.1, by omega⟩
    have h2_in := splitInside_mem w hn hm hr hsum hlt (w.apply_secondPos u')
    have hpos : 1 ≤ (w.secondPos u').1 := h2_in.1
    let j₀ : Fin (2 * n₁) := ⟨(w.secondPos u').1 - 1, by omega⟩
    have hw₁_j₀ : hw₁ j₀ = u := Fin.ext (by
      have hieq : (⟨1 + ((w.secondPos u').1 - 1), by omega⟩ : Fin (2 * n)) =
          w.secondPos u' := Fin.ext (by dsimp; omega)
      change (w ⟨1 + ((w.secondPos u').1 - 1), by omega⟩).1 - (n₂ + 1) = u.1
      rw [hieq, w.apply_secondPos]; dsimp [u']; omega)
    have hle_j₀ : ∀ j : Fin (2 * n₁), hw₁ j = u → j ≤ j₀ := fun j hj ↦ by
      have hgtj := hgt ⟨1 + j.1, by omega⟩ (by simp) (by simp; omega)
      have hw_eq : w ⟨1 + j.1, by omega⟩ = u' := Fin.ext (by
        have hjv := congrArg Fin.val hj
        change (w ⟨1 + j.1, by omega⟩).1 - (n₂ + 1) = u.1 at hjv; dsimp [u']; omega)
      have hle : 1 + j.1 ≤ (w.secondPos u').1 := w.le_secondPos_of_eq hw_eq
      exact Fin.le_def.mpr (by dsimp [j₀]; omega)
    have hres := congrArg Fin.val (secondPos_eq_of_forall_le hw₁ u j₀ hw₁_j₀ hle_j₀)
    dsimp [j₀, u'] at hres hpos ⊢; omega
  rw [isExtremelyLucky_iff_secondPos_strictAnti]; intro a b hab
  have ha := a.isLt; have hb := b.isLt
  have hsec_w : (w.secondPos ⟨n₂ + 1 + b.1, by omega⟩).1 <
      (w.secondPos ⟨n₂ + 1 + a.1, by omega⟩).1 :=
    hw (Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hab) (n₂ + 1)))
  have h1 := hsec a; have h2 := hsec b
  exact Fin.lt_def.mpr (by change (hw₁.secondPos b).1 < (hw₁.secondPos a).1; omega)

private theorem isExtremelyLucky_splitOutside {n n₁ n₂ : ℕ} (w : StirlingPermutation n)
    (hw : StrictAnti w.secondPos) (hn : 0 < n)
    (hm : (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩).1 = n₂)
    (hr : (w.secondPos (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩)).1 = 2 * n₁ + 1)
    (hsum : n₁ + n₂ + 1 = n)
    (hgt : ∀ i : Fin (2 * n), 0 < i.1 → i.1 < 2 * n₁ + 1 → n₂ < (w i).1)
    (hlt : ∀ i : Fin (2 * n), 2 * n₁ + 1 < i.1 → (w i).1 < n₂) :
    IsExtremelyLucky (splitOutside w hn hm hr hsum hgt hlt) := by
  let hw₂ := splitOutside w hn hm hr hsum hgt hlt
  have hsec : ∀ u : Fin n₂, 2 * n₁ + 2 + (hw₂.secondPos u).1 = (w.secondPos ⟨u.1, by
      have := u.isLt; omega⟩).1 := fun u ↦ by
    have hu := u.isLt; let u' : Fin n := ⟨u.1, by omega⟩
    have hpos : 2 * n₁ + 2 ≤ (w.secondPos u').1 :=
      splitOutside_mem w hn hm hr hgt (congrArg Fin.val (w.apply_secondPos u'))
    let j₀ : Fin (2 * n₂) := ⟨(w.secondPos u').1 - (2 * n₁ + 2), by omega⟩
    have hw₂_j₀ : hw₂ j₀ = u := Fin.ext (by
      have hieq : (⟨2 * n₁ + 2 + ((w.secondPos u').1 - (2 * n₁ + 2)), by omega⟩ : Fin (2 * n)) =
          w.secondPos u' := Fin.ext (by dsimp; omega)
      change (w ⟨2 * n₁ + 2 + ((w.secondPos u').1 - (2 * n₁ + 2)), by omega⟩).1 = u.1
      rw [hieq, w.apply_secondPos])
    have hle_j₀ : ∀ j : Fin (2 * n₂), hw₂ j = u → j ≤ j₀ := fun j hj ↦ by
      have hw_eq : w ⟨2 * n₁ + 2 + j.1, by omega⟩ = u' :=
        Fin.ext (congrArg (Fin.val : Fin n₂ → ℕ) hj)
      have hle : 2 * n₁ + 2 + j.1 ≤ (w.secondPos u').1 := w.le_secondPos_of_eq hw_eq
      exact Fin.le_def.mpr (by dsimp [j₀]; omega)
    have hres := congrArg Fin.val (secondPos_eq_of_forall_le hw₂ u j₀ hw₂_j₀ hle_j₀)
    dsimp [j₀, u'] at hres hpos ⊢; omega
  rw [isExtremelyLucky_iff_secondPos_strictAnti]; intro a b hab
  have ha := a.isLt; have hb := b.isLt
  have hsec_w : (w.secondPos ⟨b.1, by omega⟩).1 < (w.secondPos ⟨a.1, by omega⟩).1 :=
    hw (Fin.lt_def.mpr (Fin.lt_def.mp hab))
  have h1 := hsec a; have h2 := hsec b
  exact Fin.lt_def.mpr (by change (hw₂.secondPos b).1 < (hw₂.secondPos a).1; omega)

private theorem ofDyckList_toDyckWord :
    ∀ (n : ℕ) (w : StirlingPermutation n), IsExtremelyLucky w →
      ofDyckList (toDyckWord w).1 = List.ofFn fun i : Fin (2 * n) ↦ (w i).1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hp0 : (toDyckWord w).1 = 0 := by
        rw [← DyckWord.toList_eq_nil]
        exact List.eq_nil_of_length_eq_zero (length_toDyckWord w)
      rw [hp0, ofDyckList_zero]; simp
    · have hanti : StrictAnti w.secondPos :=
        (isExtremelyLucky_iff_secondPos_strictAnti w).mp hw
      let p := (toDyckWord w).1
      have hp_semi : p.semilength = n := (toDyckWord w).2
      have hp0 : p ≠ 0 := fun h ↦ by rw [h, DyckWord.semilength_zero] at hp_semi; omega
      let i₀ : Fin (2 * n) := ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩
      let v₀ := w i₀; have hv₀_lt : v₀.1 < n := v₀.isLt
      let r := (w.secondPos v₀).1
      have hfp0 : w.firstPos v₀ = i₀ :=
        Fin.ext (Nat.eq_zero_of_le_zero (w.firstPos_le_of_eq rfl))
      have hfr : p.firstReturn = r := firstReturn_toDyckWord_eq hn w
      have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp0
      have hsplit := dyckWord_toList_split hp0
      have hfr_in : p.firstReturn = 2 * p.insidePart.semilength + 1 := by
        conv_lhs => rw [← DyckWord.nest_insidePart_add_outsidePart hp0]
        rw [DyckWord.firstReturn_add,
          ite_eq_right_iff.mpr (fun h ↦ absurd h DyckWord.nest_ne_zero),
          DyckWord.firstReturn_nest, DyckWord.two_mul_semilength_eq_length]
      have hr_eq : r = 2 * p.insidePart.semilength + 1 := by rw [← hfr, hfr_in]
      have hfirst_lt_iff : ∀ u : Fin n, (w.firstPos u).1 < r + 1 ↔ v₀ ≤ u := fun u ↦ by
        rcases lt_trichotomy u v₀ with huv | rfl | huv
        · have hsec_gt : (w.secondPos v₀).1 < (w.secondPos u).1 := hanti huv
          have hnot_sec : ¬ (w.secondPos u).1 < r + 1 := by omega
          exact ⟨fun hf ↦ absurd ((firstPos_lt_succ_secondPos_iff hn w u).mp hf) hnot_sec,
            fun hle ↦ absurd hle (not_le_of_gt huv)⟩
        · exact ⟨fun _ ↦ le_rfl, fun _ ↦ by rw [hfp0]; exact Nat.zero_lt_succ r⟩
        · have hsec_lt : (w.secondPos u).1 < (w.secondPos v₀).1 := hanti huv
          exact ⟨fun _ ↦ huv.le, fun _ ↦
            lt_trans (w.firstPos_lt_secondPos u) (Nat.lt_succ_of_lt hsec_lt)⟩
      have htake_count : (p.toList.take (r + 1)).count DyckStep.U =
          1 + p.insidePart.semilength := by
        have hlen_pre : (DyckStep.U :: p.insidePart.toList ++ [DyckStep.D]).length = r + 1 := by
          simp [DyckWord.two_mul_semilength_eq_length, hr_eq]
        have hsplit' : p.toList =
            (DyckStep.U :: p.insidePart.toList ++ [DyckStep.D]) ++ p.outsidePart.toList := by
          simpa [List.append_assoc] using hsplit
        rw [hsplit', List.take_left' hlen_pre]; simp [DyckWord.semilength, Nat.add_comm]
      have htake_val : (p.toList.take (r + 1)).count DyckStep.U = n - v₀.1 := by
        change ((toDyckWord w).1.toList.take (r + 1)).count DyckStep.U = n - v₀.1
        rw [toDyckWord_toList, count_take_ofFn]
        have h1 : (Finset.univ.filter fun i : Fin (2 * n) ↦
            i.1 < r + 1 ∧ (if w.IsFirstOcc i then DyckStep.U else DyckStep.D) =
              DyckStep.U) =
            Finset.univ.filter fun i : Fin (2 * n) ↦ i.1 < r + 1 ∧ w.IsFirstOcc i := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ite_UD_eq_U_iff]
        rw [h1, card_filter_firstOcc_lt, ← card_filter_ge_fin n v₀]
        congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hfirst_lt_iff u
      have hm_eq : p.outsidePart.semilength = v₀.1 := by omega
      have hsum' : p.insidePart.semilength + p.outsidePart.semilength + 1 = n := by omega
      have hr' : (w.secondPos (w ⟨0, Nat.mul_pos Nat.zero_lt_two hn⟩)).1 =
          2 * p.insidePart.semilength + 1 := hr_eq
      have hgt_in : ∀ i : Fin (2 * n), 0 < i.1 → i.1 < 2 * p.insidePart.semilength + 1 →
          p.outsidePart.semilength < (w i).1 := fun i hi0 hir ↦ by
        have hr_v₀ : (w.secondPos v₀).1 = 2 * p.insidePart.semilength + 1 := hr_eq
        have hlt : v₀.1 < (w i).1 := w.lt_of_firstPos_lt_lt_secondPos
          (Fin.lt_def.mpr (by rw [hfp0]; exact hi0)) (Fin.lt_def.mpr (by rw [hr_v₀]; exact hir))
        omega
      have hlt_out : ∀ i : Fin (2 * n), 2 * p.insidePart.semilength + 1 < i.1 →
          (w i).1 < p.outsidePart.semilength := fun i hir ↦ by
        have hne : w i ≠ v₀ := fun heq ↦ by
          rcases w.eq_firstPos_or_secondPos heq with h1 | h2
          · rw [hfp0] at h1; have : i.1 = 0 := congrArg Fin.val h1; omega
          · have : i.1 = r := congrArg Fin.val h2; omega
        by_contra hnot
        have hgt : v₀ < w i := lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hne.symm
        have hsec_lt : (w.secondPos (w i)).1 < (w.secondPos v₀).1 := hanti hgt
        have hle : i.1 ≤ (w.secondPos (w i)).1 := w.le_secondPos_of_eq rfl
        change (w.secondPos (w i)).1 < r at hsec_lt; omega
      let hw₁ := splitInside w hn hm_eq.symm hr' hsum' hgt_in hlt_out
      let hw₂ := splitOutside w hn hm_eq.symm hr' hsum' hgt_in hlt_out
      have hlucky₁ := isExtremelyLucky_splitInside w hanti hn hm_eq.symm hr' hsum' hgt_in hlt_out
      have hlucky₂ := isExtremelyLucky_splitOutside w hanti hn hm_eq.symm hr' hsum' hgt_in hlt_out
      have hdyck₁ : (toDyckWord hw₁).1 = p.insidePart := toDyckWord_eq_of_shift w hw₁ p.insidePart
        DyckWord.two_mul_semilength_eq_length.symm 1 (p.outsidePart.semilength + 1) (by omega)
        (fun k ↦ by
          have hk_lt := k.isLt
          have hk := hgt_in ⟨1 + k.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          change (w ⟨1 + k.1, by omega⟩).1 =
            ((w ⟨1 + k.1, by omega⟩).1 - (p.outsidePart.semilength + 1)) +
              (p.outsidePart.semilength + 1)
          omega)
        (fun k i hi ↦ by
          have hk_lt := k.isLt
          have hk := hgt_in ⟨1 + k.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hwk := (w ⟨1 + k.1, by omega⟩).isLt
          let u : Fin p.insidePart.semilength :=
            ⟨(w ⟨1 + k.1, by omega⟩).1 - (p.outsidePart.semilength + 1), by omega⟩
          have hi' : w i = ⟨p.outsidePart.semilength + 1 + u.1, by have := u.isLt; omega⟩ :=
            hi.trans (Fin.ext (by dsimp [u]; omega))
          have hm := splitInside_mem w hn hm_eq.symm hr' hsum' hlt_out hi'
          exact ⟨hm.1, by omega⟩)
        (fun j ↦ (dyckWord_getElem_inside hp0 j.isLt).trans (list_getElem_congr_idx rfl _ _))
      have hdyck₂ : (toDyckWord hw₂).1 = p.outsidePart := toDyckWord_eq_of_shift w hw₂ p.outsidePart
        DyckWord.two_mul_semilength_eq_length.symm (2 * p.insidePart.semilength + 2) 0 (by omega)
        (fun _ ↦ by change (w _).1 = (w _).1 + 0; omega)
        (fun k i hi ↦ by
          have hk_lt := k.isLt
          have hk := hlt_out ⟨2 * p.insidePart.semilength + 2 + k.1, by omega⟩
            (by dsimp; omega)
          have hk_out := splitOutside_mem w hn hm_eq.symm hr' hgt_in
            (u := ⟨(w ⟨2 * p.insidePart.semilength + 2 + k.1, by omega⟩).1, hk⟩)
            (congrArg Fin.val hi)
          exact ⟨hk_out, by have := i.isLt; omega⟩)
        (fun j ↦ (dyckWord_getElem_outside hp0 j.isLt).trans (list_getElem_congr_idx rfl _ _))
      have hih₁ := ih p.insidePart.semilength (by omega) hw₁ hlucky₁
      have hih₂ := ih p.outsidePart.semilength (by omega) hw₂ hlucky₂
      rw [hdyck₁] at hih₁; rw [hdyck₂] at hih₂
      refine List.ext_getElem (by
        rw [length_ofDyckList, hp_semi, List.length_ofFn]) fun i hi _ ↦ ?_
      have hi_len : i < 2 * n := by rwa [length_ofDyckList, hp_semi] at hi
      rw [List.getElem_ofFn]
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · rw [ofDyckList_getElem_zero hp0]; exact hm_eq
      · rcases lt_trichotomy i (2 * p.insidePart.semilength + 1) with hir | rfl | hir
        · rw [ofDyckList_getElem_inside hp0 hi_pos hir]
          have hget := list_getElem_eq_of_eq hih₁ (k := i - 1)
            (by rw [length_ofDyckList]; omega) (by rw [List.length_ofFn]; omega)
          rw [hget, List.getElem_ofFn]
          have hgt := hgt_in ⟨i, hi_len⟩ hi_pos hir
          have h1i : (⟨1 + (i - 1), by omega⟩ : Fin (2 * n)) = ⟨i, hi_len⟩ :=
            Fin.ext (by simp; omega)
          change (w ⟨1 + (i - 1), by omega⟩).1 - (p.outsidePart.semilength + 1) +
            (p.outsidePart.semilength + 1) = (w ⟨i, hi_len⟩).1
          rw [h1i]; omega
        · rw [ofDyckList_getElem_mid hp0]
          rw [show (⟨2 * p.insidePart.semilength + 1, hi_len⟩ : Fin (2 * n)) = w.secondPos v₀ from
            Fin.ext hr'.symm, w.apply_secondPos]
          exact hm_eq
        · have hi_p : i < 2 * p.semilength := by rw [hp_semi]; exact hi_len
          rw [ofDyckList_getElem_outside hp0 hir hi_p]
          have hget := list_getElem_eq_of_eq hih₂ (k := i - (2 * p.insidePart.semilength + 2))
            (by rw [length_ofDyckList]; omega) (by rw [List.length_ofFn]; omega)
          rw [hget, List.getElem_ofFn]
          change (w ⟨2 * p.insidePart.semilength + 2 +
            (i - (2 * p.insidePart.semilength + 2)), by omega⟩).1 = (w ⟨i, hi_len⟩).1
          congr 2; ext; dsimp; omega

/-- **Bijection with Dyck words / valid parenthesizations**: extremely lucky Stirling
permutations of order `n` are in bijection with Dyck words of semilength `n`. -/
def extremelyLuckyEquivDyckWord (n : ℕ) :
    { w : StirlingPermutation n // IsExtremelyLucky w } ≃ { p : DyckWord // p.semilength = n } where
  toFun w := toDyckWord w.1
  invFun p := ofDyckWord p
  left_inv w := by
    rcases w with ⟨w, hw⟩
    refine Subtype.ext (StirlingPermutation.ext (funext fun i ↦ Fin.ext ?_))
    change ((ofDyckWord (toDyckWord w)).1 i).1 = (w i).1
    rw [ofDyckWord_apply]
    have hget := list_getElem_eq_of_eq (ofDyckList_toDyckWord n w hw) (k := i.1)
      (by rw [length_ofDyckList, (toDyckWord w).2]; exact i.isLt)
      (by rw [List.length_ofFn]; exact i.isLt)
    rw [hget, List.getElem_ofFn]
  right_inv p := by rcases p with ⟨p, hp⟩; subst hp; exact Subtype.ext (toDyckWord_ofDyckPerm p)

/-- Forward evaluation of `extremelyLuckyEquivDyckWord`. -/
@[simp, grind =]
theorem extremelyLuckyEquivDyckWord_apply (n : ℕ)
    (w : { w : StirlingPermutation n // IsExtremelyLucky w }) :
    extremelyLuckyEquivDyckWord n w = toDyckWord w.1 := by
  change (extremelyLuckyEquivDyckWord n).toFun w = toDyckWord w.1; rfl

/-- Inverse evaluation of `extremelyLuckyEquivDyckWord`. -/
@[simp, grind =]
theorem extremelyLuckyEquivDyckWord_symm_apply (n : ℕ)
    (p : { p : DyckWord // p.semilength = n }) :
    (extremelyLuckyEquivDyckWord n).symm p = ofDyckWord p := by
  change (extremelyLuckyEquivDyckWord n).invFun p = ofDyckWord p; rfl

/-- **Catalan enumeration of extremely lucky Stirling permutations**: for every `n : ℕ`, the
number of extremely lucky Stirling permutations of order `n` equals `catalan n`. -/
theorem card_extremelyLucky (n : ℕ) :
    Fintype.card { w : StirlingPermutation n // IsExtremelyLucky w } = catalan n :=
  (Fintype.card_congr (extremelyLuckyEquivDyckWord n)).trans
    (DyckWord.card_dyckWord_semilength_eq_catalan n)

end DyckBijection

/-! ### Concrete examples from Section 2.2 -/

section Examples

private theorem isFirstOcc_iff_forall_lt_ne {n : ℕ} (w : StirlingPermutation n)
    (i : Fin (2 * n)) :
    w.IsFirstOcc i ↔ ∀ j : Fin (2 * n), j < i → w j ≠ w i := by
  rw [w.isFirstOcc_iff_forall_le]
  exact ⟨fun h j hj heq ↦ not_le_of_gt hj (h j heq),
    fun h j hj ↦ not_lt.mp fun hjlt ↦ h j hjlt hj⟩

private theorem secondPos_eq_of_forall_gt_ne {n : ℕ} (w : StirlingPermutation n)
    (v : Fin n) (j₀ : Fin (2 * n)) (hw : w j₀ = v)
    (hgt : ∀ j : Fin (2 * n), j₀ < j → w j ≠ v) :
    w.secondPos v = j₀ :=
  secondPos_eq_of_forall_le w v j₀ hw fun j hj ↦ not_lt.mp fun hlt ↦ hgt j hlt hj

/-- The Dyck word `()()(()(()))` of semilength `6` from Section 2.2. -/
@[expose] def p_exLucky : { p : DyckWord // p.semilength = 6 } :=
  let l : List DyckStep :=
    [DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.U,
     DyckStep.D, DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.D]
  have heq : l.count DyckStep.U = l.count DyckStep.D := by decide
  have hfin : ∀ i : Fin l.length,
      (l.take i.1).count DyckStep.D ≤ (l.take i.1).count DyckStep.U := by decide
  have hsemi : l.count DyckStep.U = 6 := by decide
  ⟨⟨l, heq, fun i ↦ by
    rcases lt_or_ge i l.length with hi | hi
    · exact hfin ⟨i, hi⟩
    · rw [List.take_of_length_le hi, heq]⟩, hsemi⟩

/-- The underlying `DyckStep` list of `p_exLucky`. -/
theorem p_exLucky_toList :
    p_exLucky.1.toList =
      [DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.U, DyckStep.U,
       DyckStep.D, DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.D] := rfl

/-- The order-`6` extremely lucky Stirling permutation `6 6 5 5 1 4 4 2 3 3 2 1`, represented
zero-indexed as `![5, 5, 4, 4, 0, 3, 3, 1, 2, 2, 1, 0]`. -/
@[expose] def w₆₆₅₅₁₄₄₂₃₃₂₁ : StirlingPermutation 6 :=
  let f : Fin (2 * 6) → Fin 6 := ![5, 5, 4, 4, 0, 3, 3, 1, 2, 2, 1, 0]
  have hf : IsStirlingPermutation f := by
    rw [isStirlingPermutation_iff]
    refine ⟨fun v ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
    · fin_cases v <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [f]
  ⟨f, (isStirlingPermutation_iff.mp hf).1, (isStirlingPermutation_iff.mp hf).2⟩

/-- The underlying zero-indexed word of `w₆₆₅₅₁₄₄₂₃₃₂₁` equals
`![5, 5, 4, 4, 0, 3, 3, 1, 2, 2, 1, 0]`. -/
theorem w₆₆₅₅₁₄₄₂₃₃₂₁_toFun :
    (w₆₆₅₅₁₄₄₂₃₃₂₁ : Fin (2 * 6) → Fin 6) = ![5, 5, 4, 4, 0, 3, 3, 1, 2, 2, 1, 0] := rfl

/-- `![5, 5, 4, 4, 0, 3, 3, 1, 2, 2, 1, 0]` (`6 6 5 5 1 4 4 2 3 3 2 1`) is a Stirling permutation
of order `6`. -/
theorem isStirlingPermutation_665514423321 :
    IsStirlingPermutation (n := 6) (![5, 5, 4, 4, 0, 3, 3, 1, 2, 2, 1, 0] : Fin (2 * 6) → Fin 6) :=
  w₆₆₅₅₁₄₄₂₃₃₂₁.isStirlingPermutation

/-- `w₆₆₅₅₁₄₄₂₃₃₂₁` (`6 6 5 5 1 4 4 2 3 3 2 1`) is extremely lucky. -/
theorem isExtremelyLucky_w₆₆₅₅₁₄₄₂₃₃₂₁ : IsExtremelyLucky w₆₆₅₅₁₄₄₂₃₃₂₁ := by
  have hsec : ∀ v : Fin 6,
      w₆₆₅₅₁₄₄₂₃₃₂₁.secondPos v = (![11, 10, 9, 6, 3, 1] : Fin 6 → Fin 12) v := by
    intro v; fin_cases v <;> exact secondPos_eq_of_forall_gt_ne _ _ _ (by decide) (by decide)
  rw [isExtremelyLucky_iff_secondPos_succ_lt]
  intro v; rw [hsec, hsec]; revert v; decide

/-- Applying `toDyckWord` to `w₆₆₅₅₁₄₄₂₃₃₂₁` produces `p_exLucky`. -/
theorem toDyckWord_w₆₆₅₅₁₄₄₂₃₃₂₁ : toDyckWord w₆₆₅₅₁₄₄₂₃₃₂₁ = p_exLucky := by
  refine Subtype.ext (DyckWord.ext ?_)
  rw [toDyckWord_toList, p_exLucky_toList]
  simp only [isFirstOcc_iff_forall_lt_ne]; decide

/-- The bijection `extremelyLuckyEquivDyckWord 6` matches `p_exLucky` (`()()(()(()))`) with
`6 6 5 5 1 4 4 2 3 3 2 1` (`![5, 5, 4, 4, 0, 3, 3, 1, 2, 2, 1, 0]`). -/
theorem extremelyLuckyEquivDyckWord_symm_p_exLucky :
    ((extremelyLuckyEquivDyckWord 6).symm p_exLucky).1.toFun =
      ![5, 5, 4, 4, 0, 3, 3, 1, 2, 2, 1, 0] := by
  have heq : (extremelyLuckyEquivDyckWord 6).symm p_exLucky =
      ⟨w₆₆₅₅₁₄₄₂₃₃₂₁, isExtremelyLucky_w₆₆₅₅₁₄₄₂₃₃₂₁⟩ :=
    ((extremelyLuckyEquivDyckWord 6).symm_apply_eq).mpr toDyckWord_w₆₆₅₅₁₄₄₂₃₃₂₁.symm
  rw [heq]; exact w₆₆₅₅₁₄₄₂₃₃₂₁_toFun

/-- The extremely unlucky permutation `w₁₁₂₂₃₅₅₄₆₆₄₃` (`112235546643`) maps to the same Dyck word
`p_exLucky` (`()()(()(()))`) under `toDyckWord`. -/
theorem toDyckWord_w₁₁₂₂₃₅₅₄₆₆₄₃ : toDyckWord w₁₁₂₂₃₅₅₄₆₆₄₃ = p_exLucky := by
  refine Subtype.ext (DyckWord.ext ?_)
  rw [toDyckWord_toList, p_exLucky_toList]
  simp only [isFirstOcc_iff_forall_lt_ne]; decide

/-- Unlike `w₆₆₅₅₁₄₄₂₃₃₂₁`, `w₁₁₂₂₃₅₅₄₆₆₄₃` is not extremely lucky. -/
theorem not_isExtremelyLucky_w₁₁₂₂₃₅₅₄₆₆₄₃ : ¬ IsExtremelyLucky w₁₁₂₂₃₅₅₄₆₆₄₃ := by
  intro h
  have hlucky : lucky w₁₁₂₂₃₅₅₄₆₆₄₃ = 6 := (isExtremelyLucky_iff w₁₁₂₂₃₅₅₄₆₆₄₃).mp h
  have hunlucky : lucky w₁₁₂₂₃₅₅₄₆₆₄₃ = 1 :=
    (isExtremelyUnlucky_iff_lucky_eq_one (by omega) w₁₁₂₂₃₅₅₄₆₆₄₃).mp
      isExtremelyUnlucky_w₁₁₂₂₃₅₅₄₆₆₄₃
  omega

/-- The third Catalan number equals `5`. -/
theorem catalan_three : catalan 3 = 5 := by
  have h2 : catalan 2 = 2 := by rw [catalan_succ, Fin.sum_univ_two]; simp [catalan_one]
  rw [catalan_succ, Fin.sum_univ_three]; simp [catalan_one, h2]

/-- There are `5` extremely lucky Stirling permutations of order `3`. -/
theorem card_extremelyLucky_three :
    Fintype.card { w : StirlingPermutation 3 // IsExtremelyLucky w } = 5 := by
  rw [card_extremelyLucky, catalan_three]

end Examples

end Papers.arxiv_2403_03280
