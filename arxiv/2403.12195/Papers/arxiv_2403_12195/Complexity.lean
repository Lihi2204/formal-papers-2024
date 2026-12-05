module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Marijn J. H. Heule,
   Bernardo Subercaseaux, "PackIt! Gamified Rectangle Packing", arXiv:2403.12195 (v1),
   https://arxiv.org/abs/2403.12195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.ThreePartitionNP
public import Papers.arxiv_2403_12195.ComplexityBackward

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of Gadget Reduction and NP-Completeness of Solitaire PackIt! (`arXiv:2403.12195v1`)

Completes Section 6 (`complexity.tex:249-369`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- `ProperTurn`, `properTurn_def`, and `proper_turn_of_perfectPacking` (`complexity.tex:272-312`,
  Definition and Claim 1).
- `packItReduction_mem_iff` (`complexity.tex:249-361`, Lemma 1): `(G_A, 1)` is in
  `solitairePackItLanguage` iff `A` is a yes-instance of `4-Restricted-3-Partition`.
- `polyTimeManyOneReducible_fourRestricted_solitairePackIt`,
  `solitairePackItLanguage_isNPHard`, `solitairePackItLanguage_isNPComplete` (`complexity.tex:11`,
  Theorem 5), `inP_solitairePackItLanguage_iff_eq`, and `packIt_yes_and_no_witnesses`.

## Source correspondence

- `complexity.tex` (lines 11--13): Theorem 5
  (`thm:np-completeness`).
- `complexity.tex` (lines 249--361): Lemma 1 (`lemma:reduction`),
  Definition of proper turn, and Claim 1 (`claim:proper`).

## Formalization Notes

1. `complexity.tex` (line 352, `arXiv:2403.12195v1`): typographically reverses inequality signs as
   `$T/2 < \alpha_t < T/4$` instead of $T/4 < \alpha_t < T/2$; formalized via
   `RestrictedThreePartition.IsWellFormed` (`T < 4 * a ∧ 2 * a < T`).
-/

public section

namespace Papers.arxiv_2403_12195

open Combinatorics.Grid Computability

/-! ### Section 1: Forward Direction (`ProperTurn`, Claim 1, and Lemma 1) -/

/-- Definition of a *proper turn* (`complexity.tex:272-281`): turn `t` (`1`-indexed, corresponding
to `moves[t - 1]`) places a forced gadget rectangle in `S(1)`, `S(t + 1)`, `D(t)`, an `E`-gadget,
or `D(t + 1)` according to the parity of `t` and membership in `xs`. -/
@[expose] def ProperTurn (xs : List ℕ) (t : ℕ) (R : GenIntRect 2) : Prop :=
  let k0 := xs.length / 3
  (t = 1 ∧ R = gadgetRect k0 0 1 le_rfl) ∨
  (∃ _ : 1 < t, t % 2 = 1 ∧ t - 1 ∈ xs ∧
    R = gadgetRect (k0 + 1 + (t - 3) / 2) 0 (t + 1) (Nat.le_add_left 1 t)) ∨
  (∃ h : 1 < t, t % 2 = 1 ∧ t - 1 ∉ xs ∧
    (R = gadgetRect (k0 + 1 + (t - 3) / 2) 0 t (Nat.le_of_lt h) ∨
     R = gadgetRect (k0 + 1 + (t - 3) / 2) (t + 1) t (Nat.le_of_lt h))) ∨
  (t ∈ xs ∧ ∃ g < k0, ∃ y h : ℕ, ∃ hh : 1 ≤ h,
    (h = t ∨ h = t + 1) ∧ y + h ≤ RestrictedThreePartition.targetSum xs ∧
    R = gadgetRect g y h hh) ∨
  (t % 2 = 0 ∧ t ∉ xs ∧
    (R = gadgetRect (k0 + 1 + (t - 2) / 2) 0 (t + 1) (Nat.le_add_left 1 t) ∨
     R = gadgetRect (k0 + 1 + (t - 2) / 2) (t + 2) (t + 1) (Nat.le_add_left 1 t)))

lemma properTurn_def (xs : List ℕ) (t : ℕ) (R : GenIntRect 2) :
    ProperTurn xs t R =
      let k0 := xs.length / 3
      (t = 1 ∧ R = gadgetRect k0 0 1 le_rfl) ∨
      (∃ _ : 1 < t, t % 2 = 1 ∧ t - 1 ∈ xs ∧
        R = gadgetRect (k0 + 1 + (t - 3) / 2) 0 (t + 1) (Nat.le_add_left 1 t)) ∨
      (∃ h : 1 < t, t % 2 = 1 ∧ t - 1 ∉ xs ∧
        (R = gadgetRect (k0 + 1 + (t - 3) / 2) 0 t (Nat.le_of_lt h) ∨
         R = gadgetRect (k0 + 1 + (t - 3) / 2) (t + 1) t (Nat.le_of_lt h))) ∨
      (t ∈ xs ∧ ∃ g < k0, ∃ y h : ℕ, ∃ hh : 1 ≤ h,
        (h = t ∨ h = t + 1) ∧ y + h ≤ RestrictedThreePartition.targetSum xs ∧
        R = gadgetRect g y h hh) ∨
      (t % 2 = 0 ∧ t ∉ xs ∧
        (R = gadgetRect (k0 + 1 + (t - 2) / 2) 0 (t + 1) (Nat.le_add_left 1 t) ∨
         R = gadgetRect (k0 + 1 + (t - 2) / 2) (t + 2) (t + 1) (Nat.le_add_left 1 t))) := rfl

private lemma moves_length_eq_max_of_perfect {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) {moves : List (GenIntRect 2)}
    (hperf : IsPerfectPackingFrom (packItGridDim xs) (packItGridDim xs) (packItGadgetGrid xs) 1
      moves) :
    moves.length = xs.foldl max 0 := by
  obtain ⟨hval, hcov⟩ := hperf
  obtain ⟨_, hM12⟩ := max_dvd_four h4
  have hcard := card_usedAfter_of_valid hval
  rw [hcov, card_gridBoxFinset] at hcard
  have hemp := emptyCells_card_eq h4
  have hsum_eq : (∑ i : Fin moves.length, (moves[i.1]).toFinset.card) =
      tri (xs.foldl max 0) + (xs.foldl max 0 / 2 - 1) := by omega
  have hlo : tri moves.length ≤ ∑ i : Fin moves.length, (moves[i.1]).toFinset.card := by
    rw [tri_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun i ↦ i + 1)]
    exact Finset.sum_le_sum fun i _ ↦ by rcases (hval i.1 i.2).2.2.1 with h | h <;> omega
  have hhi : ∑ i : Fin moves.length, (moves[i.1]).toFinset.card < tri (moves.length + 1) := by
    calc ∑ i : Fin moves.length, (moves[i.1]).toFinset.card
        ≤ ∑ i : Fin moves.length, ((i.1 + 1) + 1) :=
          Finset.sum_le_sum fun i _ ↦ by rcases (hval i.1 i.2).2.2.1 with h | h <;> omega
      _ = tri moves.length + moves.length := by
          rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i ↦ i + 1),
            ← tri_eq_sum_range, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      _ < tri moves.length + (moves.length + 1) := Nat.lt_succ_self _
      _ = tri (moves.length + 1) := (tri_succ _).symm
  rw [hsum_eq] at hlo hhi
  have htau1 := (tau_eq_iff (tri (xs.foldl max 0) + (xs.foldl max 0 / 2 - 1)) moves.length).mpr
    ⟨hlo, hhi⟩
  have htau2 := (tau_eq_iff (tri (xs.foldl max 0) + (xs.foldl max 0 / 2 - 1))
    (xs.foldl max 0)).mpr ⟨by omega, by rw [tri_succ]; omega⟩
  omega

private lemma move_cover_of_empty_cell {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) {moves : List (GenIntRect 2)}
    (hperf : IsPerfectPackingFrom (packItGridDim xs) (packItGridDim xs) (packItGadgetGrid xs) 1
      moves)
    {g r : ℕ} (hg : g < xs.length / 3 + xs.foldl max 0 / 2)
    (hempty : gadgetCellBool xs (RestrictedThreePartition.targetSum xs) xs.length r (3 * g + 1) =
      false) :
    ∃ idx : Fin moves.length, ∃ y h : ℕ, ∃ hh : 1 ≤ h,
      moves[idx.1] = gadgetRect g y h hh ∧ y ≤ r ∧ r < y + h ∧
      (h = idx.1 + 1 ∨ h = idx.1 + 2) ∧
      ∀ r', y ≤ r' → r' < y + h →
        gadgetCellBool xs (RestrictedThreePartition.targetSum xs) xs.length r' (3 * g + 1) =
          false := by
  obtain ⟨hval, hcov⟩ := hperf
  have hb := packItGadget_bounds h4
  have hrT := ((gadgetCellBool_false_iff h4).mp hempty).1
  have hrN : r < packItGridDim xs := by
    rw [packItGridDim_def]; exact lt_of_lt_of_le hrT (Nat.le_add_right _ _)
  have hcN : 3 * g + 1 < packItGridDim xs := by
    have := hb.2.2.2.2.2; rw [packItGridDim_def]; omega
  have hmem_box : (![(r : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈
      usedAfter (packItGadgetGrid xs) moves := by
    rw [hcov, mem_gridBoxFinset_iff]
    exact ⟨Int.natCast_nonneg r, Int.ofNat_lt.mpr hrN, Int.natCast_nonneg _, Int.ofNat_lt.mpr hcN⟩
  rcases (mem_usedAfter_iff _ _ _).mp hmem_box with hG | ⟨R, hRm, hpR⟩
  · exfalso
    have htrue := (mem_matrixUsedCells_iff (packItGadgetGrid xs) ⟨r, hrN⟩ ⟨3 * g + 1, hcN⟩).mp hG
    rw [packItGadgetGrid_apply, hempty] at htrue; simp at htrue
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hRm
    have hvi := hval i hi
    have hdisjG : Disjoint (moves[i]).toFinset (matrixUsedCells (packItGadgetGrid xs)) :=
      Finset.disjoint_left.mpr fun x hxR hxG ↦
        Finset.disjoint_left.mp hvi.2.2.2 hxR ((mem_usedAfter_iff _ _ _).mpr (Or.inl hxG))
    obtain ⟨g', y, h, hh, hReq, hyh⟩ := eq_gadgetRect_of_disjoint h4 hvi.2.1 hdisjG
    have hpR' : (![(r : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈ (gadgetRect g' y h hh).toFinset :=
      hReq ▸ hpR
    rw [mem_toFinset_gadgetRect] at hpR'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj] at hpR'
    have hg_eq : g' = g := by omega
    subst hg_eq
    have harea := hvi.2.2.1
    rw [hReq, card_toFinset_gadgetRect] at harea
    have harea' : h = i + 1 ∨ h = i + 2 := by
      rcases harea with h1 | h1 <;> [left; right] <;> omega
    have hyr : y ≤ r := by omega
    have hryh : r < y + h := by omega
    refine ⟨⟨i, hi⟩, y, h, hh, hReq, hyr, hryh, harea', fun r' hr0 hr1 ↦ ?_⟩
    have hr'N : r' < packItGridDim xs := by
      rw [packItGridDim_def]; exact lt_of_lt_of_le (by omega) (Nat.le_add_right _ _)
    by_contra hnf
    have htrue : packItGadgetGrid xs ⟨r', hr'N⟩ ⟨3 * g' + 1, hcN⟩ = true := by
      rw [packItGadgetGrid_apply]; exact Bool.eq_true_of_not_eq_false hnf
    exact Finset.disjoint_left.mp hdisjG
      (hReq ▸ (mem_toFinset_gadgetRect hh).mpr ⟨by simp; omega, by simp; omega, rfl⟩)
      ((mem_matrixUsedCells_iff (packItGadgetGrid xs) ⟨r', hr'N⟩ ⟨3 * g' + 1, hcN⟩).mpr htrue)

private lemma gadgetRect_congr {g₁ g₂ y₁ y₂ h₁ h₂ : ℕ} {hh₁ : 1 ≤ h₁} {hh₂ : 1 ≤ h₂}
    (hg : g₁ = g₂) (hy : y₁ = y₂) (hh : h₁ = h₂) :
    gadgetRect g₁ y₁ h₁ hh₁ = gadgetRect g₂ y₂ h₂ hh₂ := by
  subst hg hy hh; rfl

private lemma mem_toFinset_gadgetRect_cast {g y h : ℕ} (hh : 1 ≤ h) {r c : ℕ} :
    (![(r : ℤ), (c : ℤ)] : Fin 2 → ℤ) ∈ (gadgetRect g y h hh).toFinset ↔
      y ≤ r ∧ r < y + h ∧ c = 3 * g + 1 := by
  rw [mem_toFinset_gadgetRect]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.ofNat_le, Int.ofNat_lt,
    Int.natCast_inj]

private lemma mem_toFinset_gadgetRect_int {g y h : ℕ} (hh : 1 ≤ h) {r : ℤ} {c : ℕ} :
    (![r, (c : ℤ)] : Fin 2 → ℤ) ∈ (gadgetRect g y h hh).toFinset ↔
      (y : ℤ) ≤ r ∧ r < (y + h : ℕ) ∧ c = 3 * g + 1 := by
  rw [mem_toFinset_gadgetRect]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.natCast_inj]

private lemma properTurn_even_nmem_eq {xs : List ℕ} {t : ℕ} {R : GenIntRect 2}
    (hp : ProperTurn xs t R) (heven : t % 2 = 0) (hnmem : t ∉ xs)
    {g y₁ y₂ h : ℕ} {hh : 1 ≤ h}
    (hg : xs.length / 3 + 1 + (t - 2) / 2 = g) (hy₁ : y₁ = 0) (hy₂ : y₂ = t + 2)
    (hh_eq : t + 1 = h) :
    R = gadgetRect g y₁ h hh ∨ R = gadgetRect g y₂ h hh := by
  rcases hp with ⟨rfl, _⟩ | ⟨_, hodd, _⟩ | ⟨_, hodd, _⟩ | ⟨hm, _⟩ | ⟨_, _, hR | hR⟩
  · omega
  · omega
  · omega
  · exact absurd hm hnmem
  · left; exact hR.trans (gadgetRect_congr hg hy₁.symm hh_eq)
  · right; exact hR.trans (gadgetRect_congr hg hy₂.symm hh_eq)

private lemma properTurn_odd_nmem_eq {xs : List ℕ} {t : ℕ} {R : GenIntRect 2}
    (hp : ProperTurn xs t R) (h1 : 1 < t) (hodd : t % 2 = 1) (hnmem : t - 1 ∉ xs)
    (h4 : ∀ a ∈ xs, 4 ∣ a) {g y₁ y₂ h : ℕ} {hh : 1 ≤ h}
    (hg : xs.length / 3 + 1 + (t - 3) / 2 = g) (hy₁ : y₁ = 0) (hy₂ : y₂ = t + 1)
    (hh_eq : t = h) :
    R = gadgetRect g y₁ h hh ∨ R = gadgetRect g y₂ h hh := by
  rcases hp with ⟨rfl, _⟩ | ⟨_, _, hm, _⟩ | ⟨_, _, _, hR | hR⟩ | ⟨hm, _⟩ | ⟨heven, _⟩
  · omega
  · exact absurd hm hnmem
  · left; exact hR.trans (gadgetRect_congr hg hy₁.symm hh_eq)
  · right; exact hR.trans (gadgetRect_congr hg hy₂.symm hh_eq)
  · rcases h4 t hm with ⟨k, hk⟩; omega
  · omega

private lemma properTurn_odd_mem_eq {xs : List ℕ} {t : ℕ} {R : GenIntRect 2}
    (hp : ProperTurn xs t R) (h1 : 1 < t) (hodd : t % 2 = 1) (hmem : t - 1 ∈ xs)
    (h4 : ∀ a ∈ xs, 4 ∣ a) {g y h : ℕ} {hh : 1 ≤ h}
    (hg : xs.length / 3 + 1 + (t - 3) / 2 = g) (hy : y = 0) (hh_eq : t + 1 = h) :
    R = gadgetRect g y h hh := by
  rcases hp with ⟨rfl, _⟩ | ⟨_, _, _, hR⟩ | ⟨_, _, hnm, _⟩ | ⟨hm, _⟩ | ⟨heven, _⟩
  · omega
  · exact hR.trans (gadgetRect_congr hg hy.symm hh_eq)
  · exact absurd hmem hnm
  · rcases h4 t hm with ⟨k, hk⟩; omega
  · omega

private lemma subcase4_contradict_earlier_SD {xs : List ℕ} {moves : List (GenIntRect 2)}
    (hdisj : ∀ i j (hi : i < moves.length) (hj : j < moves.length), i ≠ j →
      Disjoint (moves[i]'hi).toFinset (moves[j]'hj).toFinset)
    (h4 : ∀ a ∈ xs, 4 ∣ a) {i g y h : ℕ} {hh : 1 ≤ h} (hi : i < moves.length)
    (hReq : moves[i]'hi = gadgetRect g y h hh) (_hj' : xs.length / 3 + 1 ≤ g)
    (hi_gt : 2 * (g - xs.length / 3 - 1) + 2 < i)
    (hp_pre : ∀ j (_ : j < i) (hjm : j < moves.length), ProperTurn xs (j + 1) (moves[j]'hjm))
    (hy_bd : let m' := 2 * (g - xs.length / 3 - 1) + 3
      (m' - 1 ∈ xs ∧ y < m' + 1) ∨ (m' - 1 ∉ xs ∧ y < 2 * m' + 1 ∧ y ≠ m')) : False := by
  let k0 := xs.length / 3
  let j' := g - k0 - 1
  let m' := 2 * j' + 3
  have hm1_lt : m' - 1 < i := by dsimp [m', j', k0] at *; omega
  have hm1_len : m' - 1 < moves.length := lt_trans hm1_lt hi
  have hmi : (![(y : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈ (moves[i]'hi).toFinset := by
    rw [hReq, mem_toFinset_gadgetRect_cast]; omega
  rcases hy_bd with ⟨hm'_mem, hy_lt⟩ | ⟨hm'_nmem, _, _⟩
  · have hm_xs : m' - 1 ∈ xs := hm'_mem
    have hps := hp_pre (m' - 1) hm1_lt hm1_len
    have h1_lt : 1 < m' := by dsimp [m']; omega
    have hodd : m' % 2 = 1 := by dsimp [m']; omega
    have hg_eq : xs.length / 3 + 1 + (m' - 3) / 2 = g := by dsimp [k0, m', j'] at *; omega
    have hs_eq : moves[m' - 1]'hm1_len =
        gadgetRect g 0 (m' + 1) (Nat.le_add_left 1 m') :=
      properTurn_odd_mem_eq hps h1_lt hodd hm_xs h4 hg_eq rfl rfl
    have hms : (![(y : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈ (moves[m' - 1]'hm1_len).toFinset := by
      rw [hs_eq, mem_toFinset_gadgetRect_cast]; omega
    exact Finset.disjoint_left.mp (hdisj (m' - 1) i hm1_len hi (by omega)) hms hmi
  · have hm_nxs : m' - 1 ∉ xs := hm'_nmem
    have hm2_lt : m' - 2 < i := by dsimp [m'] at *; omega
    have hm2_len : m' - 2 < moves.length := lt_trans hm2_lt hi
    have hp1 := hp_pre (m' - 2) hm2_lt hm2_len
    have hp2 := hp_pre (m' - 1) hm1_lt hm1_len
    have h1m : 1 ≤ m' := by dsimp [m']; omega
    have h1_lt : 1 < m' := by dsimp [m']; omega
    have hodd : m' % 2 = 1 := by dsimp [m']; omega
    have heven1 : (m' - 2 + 1) % 2 = 0 := by dsimp [m']; omega
    have hnm1 : m' - 2 + 1 ∉ xs := by
      have heq : m' - 2 + 1 = m' - 1 := by dsimp [m']; omega
      exact heq ▸ hm_nxs
    have hg1 : xs.length / 3 + 1 + (m' - 2 + 1 - 2) / 2 = g := by
      dsimp [k0, m', j'] at *; omega
    have hg2 : xs.length / 3 + 1 + (m' - 3) / 2 = g := by
      dsimp [k0, m', j'] at *; omega
    have hy2_eq : m' + 1 = m' - 2 + 1 + 2 := by dsimp [m']; omega
    have hh1_eq : m' - 2 + 1 + 1 = m' := by dsimp [m']; omega
    have h1_D : moves[m' - 2]'hm2_len = gadgetRect g 0 m' h1m ∨
        moves[m' - 2]'hm2_len = gadgetRect g (m' + 1) m' h1m :=
      properTurn_even_nmem_eq hp1 heven1 hnm1 hg1 rfl hy2_eq hh1_eq
    have h2_D : moves[m' - 1]'hm1_len = gadgetRect g 0 m' h1m ∨
        moves[m' - 1]'hm1_len = gadgetRect g (m' + 1) m' h1m :=
      properTurn_odd_nmem_eq hp2 h1_lt hodd hm_nxs h4 hg2 rfl rfl rfl
    have h0_mem1 : ∀ hR : moves[m' - 2]'hm2_len = gadgetRect g 0 m' h1m,
        (![((0 : ℕ) : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈ (moves[m' - 2]'hm2_len).toFinset :=
      fun hR ↦ by rw [hR, mem_toFinset_gadgetRect_cast]; omega
    have h0_mem2 : ∀ hR : moves[m' - 1]'hm1_len = gadgetRect g 0 m' h1m,
        (![((0 : ℕ) : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈ (moves[m' - 1]'hm1_len).toFinset :=
      fun hR ↦ by rw [hR, mem_toFinset_gadgetRect_cast]; omega
    have hb_mem1 : ∀ hR : moves[m' - 2]'hm2_len = gadgetRect g (m' + 1) m' h1m,
        (![((m' + 1 : ℕ) : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈
          (moves[m' - 2]'hm2_len).toFinset :=
      fun hR ↦ by rw [hR, mem_toFinset_gadgetRect_cast]; omega
    have hb_mem2 : ∀ hR : moves[m' - 1]'hm1_len = gadgetRect g (m' + 1) m' h1m,
        (![((m' + 1 : ℕ) : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈
          (moves[m' - 1]'hm1_len).toFinset :=
      fun hR ↦ by rw [hR, mem_toFinset_gadgetRect_cast]; omega
    rcases h1_D with h1t | h1b <;> rcases h2_D with h2t | h2b
    · exact Finset.disjoint_left.mp (hdisj _ _ hm2_len hm1_len (by omega))
        (h0_mem1 h1t) (h0_mem2 h2t)
    · by_cases hy_top : y < m'
      · have hmem : (![(y : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈
            (moves[m' - 2]'hm2_len).toFinset := by
          rw [h1t, mem_toFinset_gadgetRect_cast]; omega
        exact Finset.disjoint_left.mp (hdisj _ _ hm2_len hi (by omega)) hmem hmi
      · have hmem : (![(y : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈
            (moves[m' - 1]'hm1_len).toFinset := by
          rw [h2b, mem_toFinset_gadgetRect_cast]; omega
        exact Finset.disjoint_left.mp (hdisj _ _ hm1_len hi (by omega)) hmem hmi
    · by_cases hy_top : y < m'
      · have hmem : (![(y : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈
            (moves[m' - 1]'hm1_len).toFinset := by
          rw [h2t, mem_toFinset_gadgetRect_cast]; omega
        exact Finset.disjoint_left.mp (hdisj _ _ hm1_len hi (by omega)) hmem hmi
      · have hmem : (![(y : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈
            (moves[m' - 2]'hm2_len).toFinset := by
          rw [h1b, mem_toFinset_gadgetRect_cast]; omega
        exact Finset.disjoint_left.mp (hdisj _ _ hm2_len hi (by omega)) hmem hmi
    · exact Finset.disjoint_left.mp (hdisj _ _ hm2_len hm1_len (by omega))
        (hb_mem1 h1b) (hb_mem2 h2b)

private lemma gadgetRect_disjoint_col_of_proper {xs : List ℕ} {t g : ℕ}
    {R : GenIntRect 2} (hp : ProperTurn xs t R)
    (hR_in : ∃ r, (![(r : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈ R.toFinset) :
    let k0 := xs.length / 3
    (t = 1 ∧ g = k0 ∧ R = gadgetRect k0 0 1 le_rfl) ∨
    (1 < t ∧ t % 2 = 1 ∧ t - 1 ∈ xs ∧ g = k0 + 1 + (t - 3) / 2 ∧
      R = gadgetRect g 0 (t + 1) (Nat.le_add_left 1 t)) ∨
    (∃ h1 : 1 < t, t % 2 = 1 ∧ t - 1 ∉ xs ∧ g = k0 + 1 + (t - 3) / 2 ∧
      (R = gadgetRect g 0 t (Nat.le_of_lt h1) ∨ R = gadgetRect g (t + 1) t (Nat.le_of_lt h1))) ∨
    (t ∈ xs ∧ g < k0) ∨
    (t % 2 = 0 ∧ t ∉ xs ∧ g = k0 + 1 + (t - 2) / 2 ∧
      (R = gadgetRect g 0 (t + 1) (Nat.le_add_left 1 t) ∨
       R = gadgetRect g (t + 2) (t + 1) (Nat.le_add_left 1 t))) := by
  obtain ⟨r, hr⟩ := hR_in
  have col_eq {g' y' h' : ℕ} {hh' : 1 ≤ h'} (heq : R = gadgetRect g' y' h' hh') : g' = g := by
    rw [heq, mem_toFinset_gadgetRect_int] at hr; omega
  rcases hp with ⟨rfl, hR⟩ | ⟨h1, h2, h3, hR⟩ | ⟨h1, h2, h3, hR | hR⟩ |
      ⟨h1, g', hg', y', h', hh', _, _, hR⟩ | ⟨h1, h2, hR | hR⟩
  · have hg := col_eq hR; subst hg; exact Or.inl ⟨rfl, rfl, hR⟩
  · have hg := col_eq hR; subst hg; exact Or.inr (Or.inl ⟨h1, h2, h3, rfl, hR⟩)
  · have hg := col_eq hR; subst hg
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl, Or.inl hR⟩))
  · have hg := col_eq hR; subst hg
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl, Or.inr hR⟩))
  · have hg := col_eq hR; subst hg; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hg'⟩)))
  · have hg := col_eq hR; subst hg
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, rfl, Or.inl hR⟩)))
  · have hg := col_eq hR; subst hg
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, rfl, Or.inr hR⟩)))

private lemma disjoint_moves_of_perfect {m n : ℕ} {G : Matrix (Fin m) (Fin n) Bool}
    {startTurn : ℕ} {moves : List (GenIntRect 2)}
    (hperf : IsPerfectPackingFrom m n G startTurn moves)
    {i j : ℕ} (hi : i < moves.length) (hj : j < moves.length) (hne : i ≠ j) :
    Disjoint (moves[i]'hi).toFinset (moves[j]'hj).toFinset := by
  wlog hlt : i < j generalizing i j
  · exact (this hj hi hne.symm (by omega)).symm
  have hvj := hperf.1 j hj
  exact Finset.disjoint_left.mpr fun x hxi hxj ↦
    Finset.disjoint_left.mp hvj.2.2.2 hxj
      ((mem_usedAfter_iff _ _ _).mpr (Or.inr ⟨moves[i]'hi,
        by rw [List.mem_take_iff_getElem]; exact ⟨i, by simp [hlt, hi], rfl⟩, hxi⟩))

private lemma sdGadget_empty_iff {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs)
    (j0 : ℕ) (hj0 : j0 < xs.foldl max 0 / 2 - 1) (r : ℕ) :
    gadgetCellBool xs (RestrictedThreePartition.targetSum xs) xs.length r
        (3 * (xs.length / 3 + 1 + j0) + 1) = false ↔
      let m := 2 * j0 + 3
      (m - 1 ∈ xs ∧ r < m + 1) ∨ (m - 1 ∉ xs ∧ r < 2 * m + 1 ∧ r ≠ m) := by
  have hb := packItGadget_bounds h4
  obtain ⟨hdvdM, _⟩ := max_dvd_four h4
  let T := RestrictedThreePartition.targetSum xs
  let n := xs.length; let k0 := n / 3; let M := xs.foldl max 0
  have hm_lt : 2 * j0 + 3 < M := by rcases hdvdM with ⟨q, hq⟩; dsimp [M] at *; omega
  have h2m1_lt : 2 * (2 * j0 + 3) + 1 < T := hb.2.2.2.2.1 _ hm_lt
  rw [gadgetCellBool_false_iff h4]
  have hcmod : (3 * (k0 + 1 + j0) + 1) % 3 = 1 := by omega
  have hcdiv : (3 * (k0 + 1 + j0) + 1) / 3 = k0 + 1 + j0 := by omega
  have hsubm : 2 * (k0 + 1 + j0 - n / 3 - 1) + 3 = 2 * j0 + 3 := by dsimp [k0]; omega
  rw [hcmod, hcdiv, hsubm]
  have hnotlt : ¬k0 + 1 + j0 < xs.length / 3 := by dsimp [k0, n]; omega
  have hne_k0 : k0 + 1 + j0 ≠ xs.length / 3 := by dsimp [k0, n]; omega
  have hk0_lt : xs.length / 3 < k0 + 1 + j0 := by dsimp [k0, n]; omega
  constructor
  · rintro ⟨_, _, h1 | ⟨h2, _⟩ | ⟨_, _, h3⟩⟩
    · exact absurd h1 hnotlt
    · exact absurd h2 hne_k0
    · exact h3
  · intro h
    have hrT : r < T := by rcases h with ⟨_, hr⟩ | ⟨_, hr, _⟩ <;> omega
    exact ⟨hrT, rfl, Or.inr (Or.inr ⟨hk0_lt, hm_lt, h⟩)⟩

private lemma untouched_SD_of_proper {xs : List ℕ} {moves : List (GenIntRect 2)}
    {i : ℕ} (ih : ∀ j (_ : j < i) (hjm : j < moves.length),
      ProperTurn xs (j + 1) (moves[j]'hjm))
    (j0 : ℕ) (idx : Fin moves.length) {y h : ℕ} {hh : 1 ≤ h}
    (hReq : moves[idx.1] = gadgetRect (xs.length / 3 + 1 + j0) y h hh) :
    ((2 * j0 + 2 ∈ xs ∧ i ≤ 2 * j0 + 2) → i ≤ idx.1) ∧
    ((2 * j0 + 2 ∉ xs ∧ i ≤ 2 * j0 + 1) → i ≤ idx.1) := by
  let k0 := xs.length / 3
  have hpt : idx.1 < i →
      (2 * j0 + 2 ∈ xs ∧ idx.1 = 2 * j0 + 2) ∨
      (2 * j0 + 2 ∉ xs ∧ (idx.1 = 2 * j0 + 1 ∨ idx.1 = 2 * j0 + 2)) := by
    intro hlt
    have hp := ih idx.1 hlt idx.2
    have hmem_y : (![(y : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈
        (moves[idx.1]).toFinset := by
      rw [hReq, mem_toFinset_gadgetRect_cast]; omega
    rcases gadgetRect_disjoint_col_of_proper hp ⟨y, hmem_y⟩ with
      ⟨_, hg, _⟩ | ⟨hgt, hodd, hmem, hg, _⟩ | ⟨hgt, hodd, hnmem, hg, _⟩ |
      ⟨_, hg⟩ | ⟨hev, hnmem, hg, _⟩
    · dsimp [k0] at hg; omega
    · left
      have heq_mem : idx.1 = 2 * j0 + 2 := by dsimp [k0] at hg; omega
      exact ⟨heq_mem ▸ hmem, heq_mem⟩
    · right
      have heq_mem : idx.1 = 2 * j0 + 2 := by dsimp [k0] at hg; omega
      exact ⟨heq_mem ▸ hnmem, Or.inr heq_mem⟩
    · dsimp [k0] at hg; omega
    · right
      have hpos_idx : 0 < idx.1 := by
        by_contra hz
        have h0 : idx.1 = 0 := by omega
        rw [h0] at hev; omega
      have heq_mem : idx.1 + 1 = 2 * j0 + 2 := by dsimp [k0] at hg; omega
      exact ⟨heq_mem ▸ hnmem, Or.inl (by omega)⟩
  refine ⟨fun ⟨hm, hi_le⟩ ↦ ?_, fun ⟨hnm, hi_le⟩ ↦ ?_⟩
  · by_contra hlt
    rcases hpt (Nat.lt_of_not_le hlt) with ⟨_, heq⟩ | ⟨hnm, _⟩
    · omega
    · exact hnm hm
  · by_contra hlt
    rcases hpt (Nat.lt_of_not_le hlt) with ⟨hm, _⟩ | ⟨_, h1 | h2⟩
    · exact hnm hm
    · omega
    · omega

private lemma properTurn_step_setup {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) {moves : List (GenIntRect 2)}
    (hperf : IsPerfectPackingFrom (packItGridDim xs) (packItGridDim xs) (packItGadgetGrid xs) 1
      moves) :
    4 ∣ xs.foldl max 0 ∧ moves.length = xs.foldl max 0 :=
  ⟨(max_dvd_four h4).1, moves_length_eq_max_of_perfect h4 hperf⟩

private lemma properTurn_step_odd_mem {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) {moves : List (GenIntRect 2)}
    (hperf : IsPerfectPackingFrom (packItGridDim xs) (packItGridDim xs) (packItGadgetGrid xs) 1
      moves)
    {i : ℕ} (hi : i < moves.length) (hi0 : 0 < i) (hodd : (i + 1) % 2 = 1)
    (hmem_prev : i ∈ xs)
    (ih : ∀ j (_ : j < i) (hjm : j < moves.length), ProperTurn xs (j + 1) (moves[j]'hjm)) :
    ProperTurn xs (i + 1) (moves[i]'hi) := by
  obtain ⟨hdvdM, hlenM⟩ := properTurn_step_setup h4 hperf
  let T := RestrictedThreePartition.targetSum xs
  let n := xs.length; let k0 := n / 3; let M := xs.foldl max 0
  let t := i + 1
  have ht_gt1 : 1 < t := by dsimp [t]; omega
  let j0 := (t - 3) / 2
  have ht_eq : t = 2 * j0 + 3 := by dsimp [j0, t]; omega
  have hj0_lt : j0 < M / 2 - 1 := by rcases hdvdM with ⟨q, hq⟩; dsimp [M] at *; omega
  have h4_prev : 4 ∣ (t - 1) := h4.2 _ (by simpa [t] using hmem_prev)
  have hj1_lt : j0 + 1 < M / 2 - 1 := by
    rcases h4_prev with ⟨q1, hq1⟩; rcases hdvdM with ⟨qM, hqM⟩; dsimp [M] at *; omega
  have hnmem_next : 2 * (j0 + 1) + 2 ∉ xs := fun hin ↦ by
    rcases h4_prev with ⟨q1, hq1⟩; rcases h4.2 _ hin with ⟨q2, hq2⟩; omega
  have hemp0 : gadgetCellBool xs T n 0 (3 * (k0 + 1 + j0) + 1) = false :=
    (sdGadget_empty_iff h4 j0 hj0_lt 0).mpr (Or.inl ⟨by convert hmem_prev using 1; omega, by omega⟩)
  have hemp1 : gadgetCellBool xs T n 0 (3 * (k0 + 1 + (j0 + 1)) + 1) = false :=
    (sdGadget_empty_iff h4 (j0 + 1) hj1_lt 0).mpr (Or.inr ⟨hnmem_next, by omega, by omega⟩)
  have hemp2 : gadgetCellBool xs T n (t + 3) (3 * (k0 + 1 + (j0 + 1)) + 1) = false :=
    (sdGadget_empty_iff h4 (j0 + 1) hj1_lt (t + 3)).mpr (Or.inr ⟨hnmem_next, by omega, by omega⟩)
  obtain ⟨idx0, y0, h0, hh0, hR0, hy0_le, _, _, hall0⟩ :=
    move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp0
  obtain ⟨idx1, y1, h1, hh1, hR1, hy1_le, _, _, hall1⟩ :=
    move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp1
  obtain ⟨idx2, y2, h2, hh2, hR2, hy2_le, hy2_gt, _, hall2⟩ :=
    move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp2
  have hi_le0 : i ≤ idx0.1 := (untouched_SD_of_proper ih j0 idx0 hR0).1
    ⟨by convert hmem_prev using 1; omega, by omega⟩
  have hi_le1 : i ≤ idx1.1 := (untouched_SD_of_proper ih (j0 + 1) idx1 hR1).2
    ⟨hnmem_next, by omega⟩
  have hi_le2 : i ≤ idx2.1 := (untouched_SD_of_proper ih (j0 + 1) idx2 hR2).2
    ⟨hnmem_next, by omega⟩
  have hh0_le : y0 + h0 ≤ t + 1 := by
    by_contra hgt
    have hf := (sdGadget_empty_iff h4 j0 hj0_lt (t + 1)).mp (hall0 (t + 1) (by omega) (by omega))
    rcases hf with ⟨_, hlt⟩ | ⟨hnm, _⟩
    · omega
    · exact hnm (by convert hmem_prev using 1; omega)
  have hh1_le : y1 + h1 ≤ t + 2 := by
    by_contra hgt
    have hf := (sdGadget_empty_iff h4 (j0 + 1) hj1_lt (t + 2)).mp
      (hall1 (t + 2) (by omega) (by omega))
    rcases hf with ⟨hm, _⟩ | ⟨_, _, hne⟩
    · exact hnmem_next hm
    · omega
  have hy2_ge : t + 3 ≤ y2 := by
    by_contra hlt
    have hf := (sdGadget_empty_iff h4 (j0 + 1) hj1_lt (t + 2)).mp
      (hall2 (t + 2) (by omega) (by omega))
    rcases hf with ⟨hm, _⟩ | ⟨_, _, hne⟩
    · exact hnmem_next hm
    · omega
  have hh2_le : y2 + h2 ≤ 2 * t + 5 := by
    by_contra hgt
    have hf := (sdGadget_empty_iff h4 (j0 + 1) hj1_lt (2 * t + 5)).mp
      (hall2 (2 * t + 5) (by omega) (by omega))
    rcases hf with ⟨hm, _⟩ | ⟨_, hlt, _⟩
    · exact hnmem_next hm
    · omega
  have hne01 : idx0.1 ≠ idx1.1 := fun heq ↦ by
    have hR : gadgetRect (k0 + 1 + j0) y0 h0 hh0 =
        gadgetRect (k0 + 1 + (j0 + 1)) y1 h1 hh1 := by
      rw [← hR0, ← hR1]; congr 1
    have hp : (![(y0 : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈
        (gadgetRect (k0 + 1 + (j0 + 1)) y1 h1 hh1).toFinset := by
      rw [← hR, mem_toFinset_gadgetRect_cast]; omega
    rw [mem_toFinset_gadgetRect_cast] at hp; omega
  have hne02 : idx0.1 ≠ idx2.1 := fun heq ↦ by
    have hR : gadgetRect (k0 + 1 + j0) y0 h0 hh0 =
        gadgetRect (k0 + 1 + (j0 + 1)) y2 h2 hh2 := by
      rw [← hR0, ← hR2]; congr 1
    have hp : (![(y0 : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈
        (gadgetRect (k0 + 1 + (j0 + 1)) y2 h2 hh2).toFinset := by
      rw [← hR, mem_toFinset_gadgetRect_cast]; omega
    rw [mem_toFinset_gadgetRect_cast] at hp; omega
  have hne12 : idx1.1 ≠ idx2.1 := fun heq ↦ by
    have hR : gadgetRect (k0 + 1 + (j0 + 1)) y1 h1 hh1 =
        gadgetRect (k0 + 1 + (j0 + 1)) y2 h2 hh2 := by
      rw [← hR1, ← hR2]; congr 1
    have hp : (![(y1 : ℤ), (3 * (k0 + 1 + (j0 + 1)) + 1 : ℕ)] : Fin 2 → ℤ) ∈
        (gadgetRect (k0 + 1 + (j0 + 1)) y2 h2 hh2).toFinset := by
      rw [← hR, mem_toFinset_gadgetRect_cast]; omega
    rw [mem_toFinset_gadgetRect_cast] at hp; omega
  have hidx1_gt : idx1.1 ≠ i := fun heq ↦ by
    have hr_rem : y1 + h1 < t + 2 := by dsimp [t] at *; omega
    have hemp_r : gadgetCellBool xs T n (y1 + h1) (3 * (k0 + 1 + (j0 + 1)) + 1) = false :=
      (sdGadget_empty_iff h4 (j0 + 1) hj1_lt (y1 + h1)).mpr
        (Or.inr ⟨hnmem_next, by omega, by omega⟩)
    obtain ⟨idx', y', h', hh', hR', hy'_le, hy'_gt, harea', hall'⟩ :=
      move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp_r
    have hi_le' : i ≤ idx'.1 := (untouched_SD_of_proper ih (j0 + 1) idx' hR').2
      ⟨hnmem_next, by omega⟩
    have hne' : idx'.1 ≠ idx1.1 := fun hsame ↦ by
      have hp : (![(y1 + h1 : ℕ), (3 * (k0 + 1 + (j0 + 1)) + 1 : ℕ)] : Fin 2 → ℤ) ∈
          (moves[idx1.1]).toFinset := by
        have : moves[idx1.1]'idx1.2 = moves[idx'.1]'idx'.2 := by congr 1; omega
        rw [this, hR', mem_toFinset_gadgetRect_cast]; omega
      rw [hR1, mem_toFinset_gadgetRect_cast] at hp; omega
    have hy'_ge : y1 + h1 ≤ y' := by
      by_contra hlt_y
      have hdisj' := disjoint_moves_of_perfect hperf idx1.2 idx'.2 hne'.symm
      exact Finset.disjoint_left.mp hdisj'
        (hR1 ▸ (mem_toFinset_gadgetRect_cast hh1).mpr ⟨by omega, by omega, rfl⟩ :
          (![((y1 + h1 - 1 : ℕ) : ℤ), (3 * (k0 + 1 + (j0 + 1)) + 1 : ℕ)] : Fin 2 → ℤ) ∈ _)
        (hR' ▸ (mem_toFinset_gadgetRect_cast hh').mpr ⟨by omega, by omega, rfl⟩)
    have hh'_le : y' + h' ≤ t + 2 := by
      by_contra hgt
      have hf := (sdGadget_empty_iff h4 (j0 + 1) hj1_lt (t + 2)).mp
        (hall' (t + 2) (by omega) (by omega))
      rcases hf with ⟨hm, _⟩ | ⟨_, _, hne⟩
      · exact hnmem_next hm
      · omega
    dsimp [t] at *; omega
  have hidx2_gt : idx2.1 ≠ i := fun heq ↦ by
    let r_rem := if y2 = t + 3 then y2 + h2 else t + 3
    have hr_rem : r_rem < 2 * t + 5 := by dsimp [r_rem, t] at *; split_ifs <;> omega
    have hr_ne : r_rem ≠ 2 * (j0 + 1) + 3 := by dsimp [r_rem, t] at *; split_ifs <;> omega
    have hr_bd : r_rem < 2 * (2 * (j0 + 1) + 3) + 1 := by omega
    have hemp_r : gadgetCellBool xs T n r_rem (3 * (k0 + 1 + (j0 + 1)) + 1) = false :=
      (sdGadget_empty_iff h4 (j0 + 1) hj1_lt r_rem).mpr (Or.inr ⟨hnmem_next, hr_bd, hr_ne⟩)
    obtain ⟨idx', y', h', hh', hR', hy'_le, hy'_gt, harea', hall'⟩ :=
      move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp_r
    have hi_le' : i ≤ idx'.1 := (untouched_SD_of_proper ih (j0 + 1) idx' hR').2
      ⟨hnmem_next, by omega⟩
    have hne' : idx'.1 ≠ idx2.1 := fun hsame ↦ by
      have hp : (![(r_rem : ℤ), (3 * (k0 + 1 + (j0 + 1)) + 1 : ℕ)] : Fin 2 → ℤ) ∈
          (moves[idx2.1]).toFinset := by
        have : moves[idx2.1]'idx2.2 = moves[idx'.1]'idx'.2 := by congr 1; omega
        rw [this, hR', mem_toFinset_gadgetRect_cast]; omega
      rw [hR2, mem_toFinset_gadgetRect_cast] at hp
      dsimp [r_rem] at hp; split_ifs at hp <;> omega
    have hy'_ge : t + 3 ≤ y' := by
      by_contra hlt
      have hf := (sdGadget_empty_iff h4 (j0 + 1) hj1_lt (t + 2)).mp
        (hall' (t + 2) (by omega) (by dsimp [r_rem] at *; split_ifs at hy'_gt <;> omega))
      rcases hf with ⟨hm, _⟩ | ⟨_, _, hne⟩
      · exact hnmem_next hm
      · exact absurd (by dsimp [t] at *; omega : t + 2 = 2 * (j0 + 1) + 3) hne
    have hh'_le : y' + h' ≤ 2 * t + 5 := by
      by_contra hgt
      have hf := (sdGadget_empty_iff h4 (j0 + 1) hj1_lt (2 * t + 5)).mp
        (hall' (2 * t + 5) (by omega) (by omega))
      rcases hf with ⟨hm, _⟩ | ⟨_, hlt, _⟩
      · exact hnmem_next hm
      · omega
    have hdisj' := disjoint_moves_of_perfect hperf idx2.2 idx'.2 hne'.symm
    have hno_ov : y2 + h2 ≤ y' ∨ y' + h' ≤ y2 := by
      by_contra hov
      let z := max y2 y'
      have hz1 : y2 ≤ z ∧ z < y2 + h2 := by dsimp [z]; omega
      have hz2 : y' ≤ z ∧ z < y' + h' := by dsimp [z]; omega
      exact Finset.disjoint_left.mp hdisj'
        (hR2 ▸ (mem_toFinset_gadgetRect_cast hh2).mpr ⟨hz1.1, hz1.2, rfl⟩ :
          (![(z : ℤ), (3 * (k0 + 1 + (j0 + 1)) + 1 : ℕ)] : Fin 2 → ℤ) ∈ _)
        (hR' ▸ (mem_toFinset_gadgetRect_cast hh').mpr ⟨hz2.1, hz2.2, rfl⟩)
    dsimp [t] at *; omega
  have hidx0_eq : idx0.1 = i := by dsimp [t] at *; omega
  have hy0_eq : y0 = 0 := by omega
  subst hy0_eq
  have hh0_eq : h0 = t + 1 := by
    by_contra hne_h0
    have hh0_t : h0 = t := by dsimp [t] at *; omega
    have hemp_t : gadgetCellBool xs T n t (3 * (k0 + 1 + j0) + 1) = false :=
      (sdGadget_empty_iff h4 j0 hj0_lt t).mpr
        (Or.inl ⟨by convert hmem_prev using 1; omega, by omega⟩)
    obtain ⟨idx', y', h', hh', hR', hy'_le, hy'_gt, harea', hall'⟩ :=
      move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp_t
    have hi_le' : i ≤ idx'.1 := (untouched_SD_of_proper ih j0 idx' hR').1
      ⟨by convert hmem_prev using 1; omega, by omega⟩
    have hne' : idx'.1 ≠ idx0.1 := fun hsame ↦ by
      have hp : (![(t : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈
          (moves[idx0.1]).toFinset := by
        have : moves[idx0.1]'idx0.2 = moves[idx'.1]'idx'.2 := by congr 1; omega
        rw [this, hR', mem_toFinset_gadgetRect_cast]; omega
      rw [hR0, mem_toFinset_gadgetRect_cast] at hp; omega
    have hh'_le : y' + h' ≤ t + 1 := by
      by_contra hgt
      have hf := (sdGadget_empty_iff h4 j0 hj0_lt (t + 1)).mp
        (hall' (t + 1) (by omega) (by omega))
      rcases hf with ⟨_, hlt⟩ | ⟨hnm, _⟩
      · omega
      · exact hnm (by convert hmem_prev using 1; omega)
    have hy'_ge : t ≤ y' := by
      by_contra hlt_y
      have hdisj' := disjoint_moves_of_perfect hperf idx0.2 idx'.2 hne'.symm
      exact Finset.disjoint_left.mp hdisj'
        (hR0 ▸ (mem_toFinset_gadgetRect_cast hh0).mpr ⟨by omega, by omega, rfl⟩ :
          (![((t - 1 : ℕ) : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈ _)
        (hR' ▸ (mem_toFinset_gadgetRect_cast hh').mpr ⟨by omega, by omega, rfl⟩)
    dsimp [t] at *; omega
  right; left
  refine ⟨ht_gt1, hodd, by simpa [t] using hmem_prev, ?_⟩
  have hget_eq : moves[i]'hi = moves[idx0.1]'idx0.2 := by congr 1; exact hidx0_eq.symm
  rw [hget_eq, hR0]
  exact gadgetRect_congr rfl rfl hh0_eq

private lemma properTurn_step_odd_nmem {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) {moves : List (GenIntRect 2)}
    (hperf : IsPerfectPackingFrom (packItGridDim xs) (packItGridDim xs) (packItGadgetGrid xs) 1
      moves)
    {i : ℕ} (hi : i < moves.length) (hi0 : 0 < i) (hodd : (i + 1) % 2 = 1)
    (hnmem_prev : i ∉ xs)
    (ih : ∀ j (_ : j < i) (hjm : j < moves.length), ProperTurn xs (j + 1) (moves[j]'hjm)) :
    ProperTurn xs (i + 1) (moves[i]'hi) := by
  obtain ⟨hdvdM, hlenM⟩ := properTurn_step_setup h4 hperf
  let T := RestrictedThreePartition.targetSum xs
  let n := xs.length; let k0 := n / 3; let M := xs.foldl max 0
  let t := i + 1
  have ht_gt1 : 1 < t := by dsimp [t]; omega
  let j0 := (t - 3) / 2
  have ht_eq : t = 2 * j0 + 3 := by dsimp [j0, t]; omega
  have hj0_lt : j0 < M / 2 - 1 := by rcases hdvdM with ⟨q, hq⟩; dsimp [M] at *; omega
  have hmem_prev : t - 1 ∉ xs := by simpa [t] using hnmem_prev
  have hiprev : i - 1 < i := by omega
  have hprev := ih (i - 1) hiprev (by omega)
  have hprev_even : (i - 1 + 1) % 2 = 0 := by dsimp [t] at *; omega
  have hprev_nmem : i - 1 + 1 ∉ xs := by
    have heq : i - 1 + 1 = t - 1 := by dsimp [t]; omega
    exact heq ▸ hmem_prev
  have hprev_D : moves[i - 1]'(by omega) =
      gadgetRect (k0 + 1 + j0) 0 t (Nat.le_of_lt ht_gt1) ∨
      moves[i - 1]'(by omega) =
      gadgetRect (k0 + 1 + j0) (t + 1) t (Nat.le_of_lt ht_gt1) :=
    properTurn_even_nmem_eq hprev hprev_even hprev_nmem
      (by dsimp [k0, n, j0, t]; omega) rfl (by dsimp [t]; omega) (by dsimp [t]; omega)
  have hm_nmem : 2 * j0 + 2 ∉ xs := by
    have heq : 2 * j0 + 2 = t - 1 := by omega
    exact heq ▸ hmem_prev
  rcases hprev_D with htop | hbot
  · have hemp_bot : gadgetCellBool xs T n (t + 1) (3 * (k0 + 1 + j0) + 1) = false :=
      (sdGadget_empty_iff h4 j0 hj0_lt (t + 1)).mpr (Or.inr ⟨hm_nmem, by omega, by omega⟩)
    obtain ⟨idx, y, h, hh, hReq, hy_le, hy_gt, harea, hall⟩ :=
      move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp_bot
    have hy_ge : t + 1 ≤ y := by
      by_contra hlt
      have hf := (sdGadget_empty_iff h4 j0 hj0_lt t).mp (hall t (by omega) (by omega))
      rcases hf with ⟨hm, _⟩ | ⟨_, _, hne⟩
      · exact hm_nmem hm
      · omega
    have hh_le : y + h ≤ 2 * t + 1 := by
      by_contra hgt
      have hf := (sdGadget_empty_iff h4 j0 hj0_lt (2 * t + 1)).mp
        (hall (2 * t + 1) (by omega) (by omega))
      rcases hf with ⟨hm, _⟩ | ⟨_, hlt, _⟩
      · exact hm_nmem hm
      · omega
    have hge_prev : i - 1 ≤ idx.1 := (untouched_SD_of_proper
      (fun j hj hjm ↦ ih j (by omega) hjm) j0 idx hReq).2
      ⟨hm_nmem, by dsimp [t] at *; omega⟩
    have hne_prev : idx.1 ≠ i - 1 := fun heq ↦ by
      have hR : gadgetRect (k0 + 1 + j0) 0 t (Nat.le_of_lt ht_gt1) =
          gadgetRect (k0 + 1 + j0) y h hh := by
        rw [← htop, ← hReq]; congr 1; omega
      have hp : (![((0 : ℕ) : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈
          (gadgetRect (k0 + 1 + j0) y h hh).toFinset := by
        rw [← hR, mem_toFinset_gadgetRect_cast]; omega
      rw [mem_toFinset_gadgetRect_cast] at hp; omega
    have hidx_eq : idx.1 = i := by dsimp [t] at *; omega
    have hy_eq : y = t + 1 := by dsimp [t] at *; omega
    have hh_eq : h = t := by dsimp [t] at *; omega
    right; right; left
    refine ⟨ht_gt1, hodd, hmem_prev, Or.inr ?_⟩
    have hget_eq : moves[i]'hi = moves[idx.1]'idx.2 := by congr 1; exact hidx_eq.symm
    rw [hget_eq, hReq]
    exact gadgetRect_congr rfl hy_eq hh_eq
  · have hemp_top : gadgetCellBool xs T n 0 (3 * (k0 + 1 + j0) + 1) = false :=
      (sdGadget_empty_iff h4 j0 hj0_lt 0).mpr (Or.inr ⟨hm_nmem, by omega, by omega⟩)
    obtain ⟨idx, y, h, hh, hReq, hy_le, _, harea, hall⟩ :=
      move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp_top
    have hh_le : y + h ≤ t := by
      by_contra hgt
      have hf := (sdGadget_empty_iff h4 j0 hj0_lt t).mp (hall t (by omega) (by omega))
      rcases hf with ⟨hm, _⟩ | ⟨_, _, hne⟩
      · exact hm_nmem hm
      · omega
    have hge_prev : i - 1 ≤ idx.1 := (untouched_SD_of_proper
      (fun j hj hjm ↦ ih j (by omega) hjm) j0 idx hReq).2
      ⟨hm_nmem, by dsimp [t] at *; omega⟩
    have hne_prev : idx.1 ≠ i - 1 := fun heq ↦ by
      have hR : gadgetRect (k0 + 1 + j0) (t + 1) t (Nat.le_of_lt ht_gt1) =
          gadgetRect (k0 + 1 + j0) y h hh := by
        rw [← hbot, ← hReq]; congr 1; omega
      have hp : (![((t + 1 : ℕ) : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈
          (gadgetRect (k0 + 1 + j0) y h hh).toFinset := by
        rw [← hR, mem_toFinset_gadgetRect_cast]; omega
      rw [mem_toFinset_gadgetRect_cast] at hp; omega
    have hidx_eq : idx.1 = i := by dsimp [t] at *; omega
    have hy_eq : y = 0 := by omega
    have hh_eq : h = t := by dsimp [t] at *; omega
    right; right; left
    refine ⟨ht_gt1, hodd, hmem_prev, Or.inl ?_⟩
    have hget_eq : moves[i]'hi = moves[idx.1]'idx.2 := by congr 1; exact hidx_eq.symm
    rw [hget_eq, hReq]
    exact gadgetRect_congr rfl hy_eq hh_eq

private lemma properTurn_step_even_mem {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) {moves : List (GenIntRect 2)}
    (hperf : IsPerfectPackingFrom (packItGridDim xs) (packItGridDim xs) (packItGadgetGrid xs) 1
      moves)
    {i : ℕ} (hi : i < moves.length) (heven : (i + 1) % 2 = 0) (ht_in_xs : i + 1 ∈ xs)
    (ih : ∀ j (_ : j < i) (hjm : j < moves.length), ProperTurn xs (j + 1) (moves[j]'hjm)) :
    ProperTurn xs (i + 1) (moves[i]'hi) := by
  have hwf := h4.1
  have hb := packItGadget_bounds h4
  obtain ⟨hdvdM, hlenM⟩ := properTurn_step_setup h4 hperf
  let T := RestrictedThreePartition.targetSum xs
  let n := xs.length; let k0 := n / 3; let M := xs.foldl max 0
  let t := i + 1
  have hvi := hperf.1 i hi
  have hdisjG : Disjoint (moves[i]).toFinset (matrixUsedCells (packItGadgetGrid xs)) :=
    Finset.disjoint_left.mpr fun x hxR hxG ↦
      Finset.disjoint_left.mp hvi.2.2.2 hxR ((mem_usedAfter_iff _ _ _).mpr (Or.inl hxG))
  obtain ⟨g, y, h, hh, hReq, hyh⟩ := eq_gadgetRect_of_disjoint h4 hvi.2.1 hdisjG
  have harea := hvi.2.2.1
  rw [hReq, card_toFinset_gadgetRect] at harea
  suffices hg_lt : g < k0 by
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht_in_xs, g, hg_lt, y, h, hh,
      by omega, hyh, hReq⟩)))
  by_contra hg_ge
  have hyN : y < packItGridDim xs := by rw [packItGridDim_def]; omega
  have hcN : 3 * g + 1 < packItGridDim xs := by
    have hfb := rectFits_iff_bounds.mp hvi.2.1
    rw [hReq, gadgetRect_def] at hfb
    simp only [mkGridRect_upper_one] at hfb; omega
  have hemp_y : gadgetCellBool xs T n y (3 * g + 1) = false := by
    by_contra hnf
    have htrue : packItGadgetGrid xs ⟨y, hyN⟩ ⟨3 * g + 1, hcN⟩ = true := by
      rw [packItGadgetGrid_apply]; exact Bool.eq_true_of_not_eq_false hnf
    have hmem1 : (![(y : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈ (moves[i]).toFinset := by
      rw [hReq, mem_toFinset_gadgetRect_cast]; omega
    exact Finset.disjoint_left.mp hdisjG hmem1
      ((mem_matrixUsedCells_iff (packItGadgetGrid xs) ⟨y, hyN⟩ ⟨3 * g + 1, hcN⟩).mpr htrue)
  have hg_ne_k0 : g ≠ k0 := fun heq ↦ by
    subst heq
    have hy0 : y = 0 := by
      have hf := ((gadgetCellBool_false_iff h4).mp hemp_y).2.2
      rcases hf with hlt | ⟨_, hr0⟩ | ⟨hgt, _⟩ <;> omega
    subst hy0
    have hp0 := ih 0 (by omega) (by omega)
    have h0_eq : moves[0]'(by omega) = gadgetRect k0 0 1 le_rfl := by
      rcases hp0 with ⟨_, hR⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hm, _⟩ | ⟨hev, _⟩
      · exact hR
      · omega
      · omega
      · exact absurd (h4.2 _ hm) (by omega)
      · omega
    have hm0 : (![((0 : ℕ) : ℤ), (3 * k0 + 1 : ℕ)] : Fin 2 → ℤ) ∈
        (moves[0]'(by omega)).toFinset := by
      rw [h0_eq, mem_toFinset_gadgetRect_cast]; omega
    have hmi : (![((0 : ℕ) : ℤ), (3 * k0 + 1 : ℕ)] : Fin 2 → ℤ) ∈
        (moves[i]'hi).toFinset := by
      rw [hReq, mem_toFinset_gadgetRect_cast]; omega
    exact Finset.disjoint_left.mp (disjoint_moves_of_perfect hperf (by omega) hi (by omega))
      hm0 hmi
  let j' := g - k0 - 1
  have hg_eq : g = k0 + 1 + j' := by omega
  have hj'_lt : j' < M / 2 - 1 := by
    have hf := ((gadgetCellBool_false_iff h4).mp hemp_y).2.2
    rcases hf with hlt | ⟨heq, _⟩ | ⟨_, hm_lt, _⟩
    · dsimp [k0, n] at *; omega
    · dsimp [k0, n] at *; omega
    · rcases hdvdM with ⟨q, hq⟩; dsimp [j', k0, n, M] at *; omega
  let m' := 2 * j' + 3
  have hm'_gt_t : t < m' := by
    by_contra hle
    have hy_bd := (sdGadget_empty_iff h4 j' hj'_lt y).mp (hg_eq ▸ hemp_y)
    exact subcase4_contradict_earlier_SD
      (fun a b ha hb hne ↦ disjoint_moves_of_perfect hperf ha hb hne)
      h4.2 hi hReq (by dsimp [k0] at *; omega) (by dsimp [m', j', k0, n, t] at *; omega)
      ih (by dsimp [m', j', k0, n] at hy_bd ⊢; exact hy_bd)
  have hall_i : ∀ r', y ≤ r' → r' < y + h →
      gadgetCellBool xs T n r' (3 * (k0 + 1 + j') + 1) = false := by
    intro r' hr0 hr1
    have hr'N : r' < packItGridDim xs := by rw [packItGridDim_def]; omega
    by_contra hnf
    have hnf' : gadgetCellBool xs (RestrictedThreePartition.targetSum xs) xs.length
        r' (3 * g + 1) ≠ false := by
      rw [hg_eq]; exact hnf
    have htrue : packItGadgetGrid xs ⟨r', hr'N⟩ ⟨3 * g + 1, hcN⟩ = true := by
      rw [packItGadgetGrid_apply]; exact Bool.eq_true_of_not_eq_false hnf'
    have hmi' : (![(r' : ℤ), (3 * g + 1 : ℕ)] : Fin 2 → ℤ) ∈ (moves[i]'hi).toFinset := by
      rw [hReq, mem_toFinset_gadgetRect_cast]; omega
    exact Finset.disjoint_left.mp hdisjG hmi'
      ((mem_matrixUsedCells_iff (packItGadgetGrid xs) ⟨r', hr'N⟩ ⟨3 * g + 1, hcN⟩).mpr htrue)
  have hcomp : ∃ y_lo t' : ℕ, t + 2 ≤ t' ∧ t' < M ∧ y_lo ≤ y ∧ y + h ≤ y_lo + t' ∧
      (∀ r', y_lo ≤ r' → r' < y_lo + t' →
        gadgetCellBool xs T n r' (3 * (k0 + 1 + j') + 1) = false) ∧
      (y_lo = 0 ∨ gadgetCellBool xs T n (y_lo - 1) (3 * (k0 + 1 + j') + 1) = true) ∧
      gadgetCellBool xs T n (y_lo + t') (3 * (k0 + 1 + j') + 1) = true := by
    by_cases hm'_in : m' - 1 ∈ xs
    · have h4_m : 4 ∣ (m' - 1) := h4.2 _ hm'_in
      have ht'_ge : t + 2 ≤ m' + 1 := by dsimp [m', t] at *; omega
      have ht'_lt_M : m' + 1 < M := by
        rcases h4_m with ⟨qm, hqm⟩; rcases hdvdM with ⟨qM, hqM⟩
        dsimp [m', M] at *; omega
      have hyh_le : y + h ≤ m' + 1 := by
        by_contra hgt
        have hf := (sdGadget_empty_iff h4 j' hj'_lt (m' + 1)).mp
          (hall_i (m' + 1) (by
            have := (sdGadget_empty_iff h4 j' hj'_lt y).mp (hg_eq ▸ hemp_y)
            rcases this with ⟨_, hr⟩ | ⟨hnm, _⟩
            · dsimp [m'] at *; omega
            · exact absurd hm'_in hnm) (by omega))
        rcases hf with ⟨_, hlt⟩ | ⟨hnm, _⟩
        · dsimp [m'] at *; omega
        · exact hnm hm'_in
      refine ⟨0, m' + 1, ht'_ge, ht'_lt_M, Nat.zero_le y, ?_, ?_, Or.inl rfl, ?_⟩
      · rw [Nat.zero_add]; exact hyh_le
      · intro r' _ hr'
        rw [Nat.zero_add] at hr'
        exact (sdGadget_empty_iff h4 j' hj'_lt r').mpr (Or.inl ⟨hm'_in, hr'⟩)
      · rw [Nat.zero_add]
        refine Bool.eq_true_of_not_eq_false fun hf ↦ ?_
        rcases (sdGadget_empty_iff h4 j' hj'_lt (m' + 1)).mp hf with ⟨_, hlt⟩ | ⟨hnm, _⟩
        · dsimp [m'] at *; omega
        · exact hnm hm'_in
    · have hm'_ge : t + 3 ≤ m' := by
        by_contra hlt
        have hm'_eq : m' = t + 1 := by dsimp [m', t] at *; omega
        exact hm'_in (by rw [hm'_eq]; simpa [t] using ht_in_xs)
      have hm'_lt_M : m' < M := by rcases hdvdM with ⟨qM, hqM⟩; dsimp [m', M] at *; omega
      by_cases hy_top : y < m'
      · have hyh_le : y + h ≤ m' := by
          by_contra hgt
          rcases (sdGadget_empty_iff h4 j' hj'_lt m').mp (hall_i m' (by omega) (by omega)) with
            ⟨hm, _⟩ | ⟨_, _, hne⟩
          · exact hm'_in hm
          · exact hne rfl
        refine ⟨0, m', by omega, hm'_lt_M, Nat.zero_le y, ?_, ?_, Or.inl rfl, ?_⟩
        · rw [Nat.zero_add]; exact hyh_le
        · intro r' _ hr'
          rw [Nat.zero_add] at hr'
          exact (sdGadget_empty_iff h4 j' hj'_lt r').mpr
            (Or.inr ⟨hm'_in, by dsimp [m'] at *; omega, by dsimp [m'] at *; omega⟩)
        · rw [Nat.zero_add]
          refine Bool.eq_true_of_not_eq_false fun hf ↦ ?_
          rcases (sdGadget_empty_iff h4 j' hj'_lt m').mp hf with ⟨hm, _⟩ | ⟨_, _, hne⟩
          · exact hm'_in hm
          · exact hne rfl
      · have hy_ge : m' + 1 ≤ y := by
          rcases (sdGadget_empty_iff h4 j' hj'_lt y).mp (hall_i y le_rfl (by omega)) with
            ⟨hm, _⟩ | ⟨_, _, hne⟩
          · exact absurd hm hm'_in
          · omega
        have hy_lt2 : y < 2 * m' + 1 := by
          rcases (sdGadget_empty_iff h4 j' hj'_lt y).mp (hg_eq ▸ hemp_y) with
            ⟨hm, _⟩ | ⟨_, hlt, _⟩
          · exact absurd hm hm'_in
          · exact hlt
        have hyh_le : y + h ≤ 2 * m' + 1 := by
          by_contra hgt
          rcases (sdGadget_empty_iff h4 j' hj'_lt (2 * m' + 1)).mp
              (hall_i (2 * m' + 1) (by omega) (by omega)) with
            ⟨hm, _⟩ | ⟨_, hlt, _⟩
          · exact hm'_in hm
          · dsimp [m'] at *; omega
        refine ⟨m' + 1, m', by omega, hm'_lt_M, hy_ge, by omega,
          fun r' hr0 hr1 ↦ (sdGadget_empty_iff h4 j' hj'_lt r').mpr
            (Or.inr ⟨hm'_in, by omega, by omega⟩),
          Or.inr (Bool.eq_true_of_not_eq_false fun hf ↦ ?_),
          Bool.eq_true_of_not_eq_false fun hf ↦ ?_⟩
        · have hf' : gadgetCellBool xs T n m' (3 * (k0 + 1 + j') + 1) = false := by
            simpa [Nat.add_sub_cancel] using hf
          rcases (sdGadget_empty_iff h4 j' hj'_lt m').mp hf' with ⟨hm, _⟩ | ⟨_, _, hne⟩
          · exact hm'_in hm
          · exact hne rfl
        · have hf' : gadgetCellBool xs T n (2 * m' + 1) (3 * (k0 + 1 + j') + 1) = false := by
            have heq2 : m' + 1 + m' = 2 * m' + 1 := by omega
            exact heq2 ▸ hf
          rcases (sdGadget_empty_iff h4 j' hj'_lt (2 * m' + 1)).mp hf' with ⟨hm, _⟩ | ⟨_, hlt, _⟩
          · exact hm'_in hm
          · omega
  obtain ⟨y_lo, t', ht'_ge, ht'_lt_M, hy_lo, hyh_hi, hcomp_emp, hlo_wall, hhi_wall⟩ := hcomp
  let r_rem := if y = y_lo then y + h else y_lo
  have hr_in_comp : y_lo ≤ r_rem ∧ r_rem < y_lo + t' := by
    by_cases hy_eq : y = y_lo
    · simp only [r_rem, hy_eq, ↓reduceIte]
      exact ⟨Nat.le_add_right _ _, by dsimp [t] at ht'_ge harea; omega⟩
    · simp only [r_rem, hy_eq, ↓reduceIte]
      exact ⟨le_rfl, by dsimp [t] at ht'_ge; omega⟩
  obtain ⟨idx', y', h', hh', hR', hy'_le, hy'_gt, harea', hall'⟩ :=
    move_cover_of_empty_cell h4 hperf (g := k0 + 1 + j') (by dsimp [k0, n, M] at *; omega)
      (hcomp_emp r_rem hr_in_comp.1 hr_in_comp.2)
  have him1_lt : i ≤ 2 * j' + 1 := by
    have : t < 2 * j' + 3 := hm'_gt_t
    dsimp [t] at this; omega
  have him2_lt : i ≤ 2 * j' + 2 := Nat.le_succ_of_le him1_lt
  have hi_le' : i ≤ idx'.1 := by
    by_cases hm'_in : 2 * j' + 2 ∈ xs
    · exact (untouched_SD_of_proper ih j' idx' hR').1 ⟨hm'_in, him2_lt⟩
    · exact (untouched_SD_of_proper ih j' idx' hR').2 ⟨hm'_in, him1_lt⟩
  have hne_i : idx'.1 ≠ i := fun heq ↦ by
    have hget : moves[i]'hi = moves[idx'.1]'idx'.2 := by congr 1; exact heq.symm
    have hrect_eq := hR'.symm.trans (hget.symm.trans hReq)
    have hy_eq : y' = y := by
      have h0 := congrArg (fun R : GenIntRect 2 ↦ R.lower 0) hrect_eq
      simp only [gadgetRect_def, mkGridRect_lower_zero, Int.natCast_inj] at h0
      exact h0
    have hh_eq : h' = h := by
      have h1 := congrArg (fun R : GenIntRect 2 ↦ R.sideCard 0) hrect_eq
      simp only [gadgetRect_def, mkGridRect_sideCard_zero] at h1
      exact h1
    dsimp [r_rem] at hy'_le hy'_gt
    split_ifs at hy'_le hy'_gt <;> omega
  have hy'_ge_lo : y_lo ≤ y' := by
    rcases hlo_wall with rfl | hwall
    · exact Nat.zero_le _
    · by_contra hlt_lo
      have hylt : y' < y_lo := Nat.lt_of_not_le hlt_lo
      have h1 : y' ≤ y_lo - 1 := Nat.le_pred_of_lt hylt
      have h2 : y_lo - 1 < y' + h' :=
        lt_of_le_of_lt (Nat.sub_le y_lo 1) (lt_of_le_of_lt hr_in_comp.1 hy'_gt)
      have hf := hall' (y_lo - 1) h1 h2
      dsimp only [T, n] at hwall
      have hcontr : true = false := hwall.symm.trans hf
      cases hcontr
  have hyh'_le_hi : y' + h' ≤ y_lo + t' := by
    by_contra hgt_hi
    have hlt_hi : y_lo + t' < y' + h' := Nat.lt_of_not_le hgt_hi
    have h1 : y' ≤ y_lo + t' := le_trans hy'_le (Nat.le_of_lt hr_in_comp.2)
    have hf := hall' (y_lo + t') h1 hlt_hi
    dsimp only [T, n] at hhi_wall
    have hcontr : true = false := hhi_wall.symm.trans hf
    cases hcontr
  have hno_ov : y + h ≤ y' ∨ y' + h' ≤ y := by
    by_contra hov
    have hlt1 : y < y' + h' := Nat.lt_of_not_le fun hle ↦ hov (Or.inr hle)
    have hlt2 : y' < y + h := Nat.lt_of_not_le fun hle ↦ hov (Or.inl hle)
    let z := max y y'
    have hz_i1 : y ≤ z := le_max_left _ _
    have hz_i2 : z < y + h := max_lt (Nat.lt_add_of_pos_right hh) hlt2
    have hz_idx1 : y' ≤ z := le_max_right _ _
    have hz_idx2 : z < y' + h' := max_lt hlt1 (Nat.lt_add_of_pos_right hh')
    have hm_i : (![(z : ℤ), (3 * (k0 + 1 + j') + 1 : ℕ)] : Fin 2 → ℤ) ∈
        (moves[i]'hi).toFinset := by
      rw [hReq, hg_eq, mem_toFinset_gadgetRect_cast]; exact ⟨hz_i1, hz_i2, rfl⟩
    have hm_idx' : (![(z : ℤ), (3 * (k0 + 1 + j') + 1 : ℕ)] : Fin 2 → ℤ) ∈
        (moves[idx'.1]'idx'.2).toFinset := by
      rw [hR', mem_toFinset_gadgetRect_cast]; exact ⟨hz_idx1, hz_idx2, rfl⟩
    exact Finset.disjoint_left.mp (disjoint_moves_of_perfect hperf hi idx'.2 hne_i.symm)
      hm_i hm_idx'
  have hh_ge : i + 1 ≤ h := by rcases harea with h1 | h1 <;> omega
  have hh'_ge : i + 2 ≤ h' := by rcases harea' with h1 | h1 <;> omega
  have hsum_h : h + h' ≤ t' := by rcases hno_ov with hleft | hright <;> omega
  have ht'_ge_2i : 2 * i + 3 ≤ t' := le_trans (by omega) hsum_h
  have ht'_lt_M' : 2 * i + 3 < M := lt_of_le_of_lt ht'_ge_2i ht'_lt_M
  have h2t_lt_M : 2 * t < M := by dsimp [t]; omega
  have ht_bounds := hwf.2.2.2.2 t ht_in_xs
  have hM_bounds := hb.2.2.1
  dsimp [T, M, t] at h2t_lt_M ht_bounds hM_bounds
  omega

private lemma properTurn_step_even_nmem {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) {moves : List (GenIntRect 2)}
    (hperf : IsPerfectPackingFrom (packItGridDim xs) (packItGridDim xs) (packItGadgetGrid xs) 1
      moves)
    {i : ℕ} (hi : i < moves.length) (heven : (i + 1) % 2 = 0) (ht_nmem : i + 1 ∉ xs)
    (ih : ∀ j (_ : j < i) (hjm : j < moves.length), ProperTurn xs (j + 1) (moves[j]'hjm)) :
    ProperTurn xs (i + 1) (moves[i]'hi) := by
  have hb := packItGadget_bounds h4
  obtain ⟨hdvdM, hlenM⟩ := properTurn_step_setup h4 hperf
  let T := RestrictedThreePartition.targetSum xs
  let n := xs.length; let k0 := n / 3; let M := xs.foldl max 0
  let t := i + 1
  let j0 := (t - 2) / 2
  have ht_eq : t = 2 * j0 + 2 := by dsimp [j0, t]; omega
  have hj0_lt : j0 < M / 2 - 1 := by
    rcases hdvdM with ⟨qM, hqM⟩
    have hneM : t ≠ M := fun heq ↦ ht_nmem (by dsimp [t, M] at heq; exact heq ▸ hb.2.1)
    dsimp [t, M] at *; omega
  have hm_nmem : 2 * j0 + 2 ∉ xs := by
    have heq : 2 * j0 + 2 = t := ht_eq.symm
    exact heq ▸ ht_nmem
  have hemp1 : gadgetCellBool xs T n 0 (3 * (k0 + 1 + j0) + 1) = false :=
    (sdGadget_empty_iff h4 j0 hj0_lt 0).mpr (Or.inr ⟨hm_nmem, by omega, by omega⟩)
  have hemp2 : gadgetCellBool xs T n (t + 2) (3 * (k0 + 1 + j0) + 1) = false :=
    (sdGadget_empty_iff h4 j0 hj0_lt (t + 2)).mpr (Or.inr ⟨hm_nmem, by omega, by omega⟩)
  obtain ⟨idx1, y1, h1, hh1, hR1, hy1_le, _, harea1, hall1⟩ :=
    move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp1
  obtain ⟨idx2, y2, h2, hh2, hR2, hy2_le, hy2_gt, harea2, hall2⟩ :=
    move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp2
  have hi_le1 : i ≤ idx1.1 := (untouched_SD_of_proper ih j0 idx1 hR1).2
    ⟨hm_nmem, by dsimp [t] at *; omega⟩
  have hi_le2 : i ≤ idx2.1 := (untouched_SD_of_proper ih j0 idx2 hR2).2
    ⟨hm_nmem, by dsimp [t] at *; omega⟩
  have hh1_le : y1 + h1 ≤ t + 1 := by
    by_contra hgt
    rcases (sdGadget_empty_iff h4 j0 hj0_lt (t + 1)).mp (hall1 (t + 1) (by omega) (by omega)) with
      ⟨hm, _⟩ | ⟨_, _, hne⟩
    · exact hm_nmem hm
    · omega
  have hy2_ge : t + 2 ≤ y2 := by
    by_contra hlt
    rcases (sdGadget_empty_iff h4 j0 hj0_lt (t + 1)).mp (hall2 (t + 1) (by omega) (by omega)) with
      ⟨hm, _⟩ | ⟨_, _, hne⟩
    · exact hm_nmem hm
    · omega
  have hh2_le : y2 + h2 ≤ 2 * t + 3 := by
    by_contra hgt
    rcases (sdGadget_empty_iff h4 j0 hj0_lt (2 * t + 3)).mp
        (hall2 (2 * t + 3) (by omega) (by omega)) with
      ⟨hm, _⟩ | ⟨_, hlt, _⟩
    · exact hm_nmem hm
    · omega
  have hne12 : idx1.1 ≠ idx2.1 := fun heq ↦ by
    have hR : gadgetRect (k0 + 1 + j0) y1 h1 hh1 = gadgetRect (k0 + 1 + j0) y2 h2 hh2 := by
      rw [← hR1, ← hR2]; congr 1
    have hp : (![(y1 : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈
        (gadgetRect (k0 + 1 + j0) y2 h2 hh2).toFinset := by
      rw [← hR, mem_toFinset_gadgetRect_cast]; omega
    rw [mem_toFinset_gadgetRect_cast] at hp; omega
  have hor_i : idx1.1 = i ∨ idx2.1 = i := by dsimp [t] at *; omega
  right; right; right; right
  refine ⟨heven, ht_nmem, ?_⟩
  rcases hor_i with h1_eq | h2_eq
  · left
    have hy1_eq : y1 = 0 := by omega
    subst hy1_eq
    have hh1_eq : h1 = t + 1 := by
      by_contra hne_h
      have hh1_t : h1 = t := by dsimp [t] at *; omega
      have hemp_t : gadgetCellBool xs T n t (3 * (k0 + 1 + j0) + 1) = false :=
        (sdGadget_empty_iff h4 j0 hj0_lt t).mpr (Or.inr ⟨hm_nmem, by omega, by omega⟩)
      obtain ⟨idx', y', h', hh', hR', hy'_le, hy'_gt, harea', hall'⟩ :=
        move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp_t
      have hi_le' : i ≤ idx'.1 := (untouched_SD_of_proper ih j0 idx' hR').2
        ⟨hm_nmem, by dsimp [t] at *; omega⟩
      have hne' : idx'.1 ≠ idx1.1 := fun hsame ↦ by
        have hp : (![(t : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈
            (moves[idx1.1]).toFinset := by
          have : moves[idx1.1]'idx1.2 = moves[idx'.1]'idx'.2 := by congr 1; omega
          rw [this, hR', mem_toFinset_gadgetRect_cast]; omega
        rw [hR1, mem_toFinset_gadgetRect_cast] at hp; omega
      have hh'_le : y' + h' ≤ t + 1 := by
        by_contra hgt
        rcases (sdGadget_empty_iff h4 j0 hj0_lt (t + 1)).mp
            (hall' (t + 1) (by omega) (by omega)) with ⟨hm, _⟩ | ⟨_, _, hne⟩
        · exact hm_nmem hm
        · omega
      have hy'_ge : t ≤ y' := by
        by_contra hlt_y
        exact Finset.disjoint_left.mp (disjoint_moves_of_perfect hperf idx1.2 idx'.2 hne'.symm)
          (hR1 ▸ (mem_toFinset_gadgetRect_cast hh1).mpr ⟨by omega, by omega, rfl⟩ :
            (![((t - 1 : ℕ) : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈ _)
          (hR' ▸ (mem_toFinset_gadgetRect_cast hh').mpr ⟨by omega, by omega, rfl⟩)
      dsimp [t] at *; omega
    have hget_eq : moves[i]'hi = moves[idx1.1]'idx1.2 := by congr 1; exact h1_eq.symm
    rw [hget_eq, hR1]
    exact gadgetRect_congr rfl rfl hh1_eq
  · right
    have hh2_eq : y2 = t + 2 ∧ h2 = t + 1 := by
      by_contra hnot
      let r_rem := if y2 = t + 2 then y2 + h2 else t + 2
      have hr_ge : t + 2 ≤ r_rem := by dsimp [r_rem]; split_ifs <;> omega
      have hr_lt_t : r_rem < 2 * t + 3 := by dsimp [r_rem]; split_ifs <;> dsimp [t] at * <;> omega
      have hr_lt : r_rem < 2 * (2 * j0 + 3) + 1 := by omega
      have hr_ne : r_rem ≠ 2 * j0 + 3 := by omega
      have hemp_r : gadgetCellBool xs T n r_rem (3 * (k0 + 1 + j0) + 1) = false :=
        (sdGadget_empty_iff h4 j0 hj0_lt r_rem).mpr (Or.inr ⟨hm_nmem, hr_lt, hr_ne⟩)
      obtain ⟨idx', y', h', hh', hR', hy'_le, hy'_gt, harea', hall'⟩ :=
        move_cover_of_empty_cell h4 hperf (by dsimp [k0, n, M] at *; omega) hemp_r
      have hi_le' : i ≤ idx'.1 := (untouched_SD_of_proper ih j0 idx' hR').2
        ⟨hm_nmem, by dsimp [t] at *; omega⟩
      have hne' : idx'.1 ≠ idx2.1 := fun hsame ↦ by
        have hp : (![(r_rem : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈
            (moves[idx2.1]).toFinset := by
          have : moves[idx2.1]'idx2.2 = moves[idx'.1]'idx'.2 := by congr 1; omega
          rw [this, hR', mem_toFinset_gadgetRect_cast]; omega
        rw [hR2, mem_toFinset_gadgetRect_cast] at hp
        dsimp [r_rem] at hp; split_ifs at hp <;> omega
      have hy'_ge : t + 2 ≤ y' := by
        by_contra hlt
        rcases (sdGadget_empty_iff h4 j0 hj0_lt (t + 1)).mp
            (hall' (t + 1) (by omega) (by omega)) with
          ⟨hm, _⟩ | ⟨_, _, hne⟩
        · exact hm_nmem hm
        · omega
      have hh'_le : y' + h' ≤ 2 * t + 3 := by
        by_contra hgt
        rcases (sdGadget_empty_iff h4 j0 hj0_lt (2 * t + 3)).mp
            (hall' (2 * t + 3) (by omega) (by omega)) with
          ⟨hm, _⟩ | ⟨_, hlt, _⟩
        · exact hm_nmem hm
        · omega
      have hno_ov : y2 + h2 ≤ y' ∨ y' + h' ≤ y2 := by
        by_contra hov
        let z := max y2 y'
        exact Finset.disjoint_left.mp (disjoint_moves_of_perfect hperf idx2.2 idx'.2 hne'.symm)
          (hR2 ▸ (mem_toFinset_gadgetRect_cast hh2).mpr
            ⟨by dsimp [z]; omega, by dsimp [z]; omega, rfl⟩ :
            (![(z : ℤ), (3 * (k0 + 1 + j0) + 1 : ℕ)] : Fin 2 → ℤ) ∈ _)
          (hR' ▸ (mem_toFinset_gadgetRect_cast hh').mpr
            ⟨by dsimp [z]; omega, by dsimp [z]; omega, rfl⟩)
      have hh2_ge : i + 1 ≤ h2 := by rcases harea2 with h | h <;> omega
      have hh'_ge : i + 1 ≤ h' := by rcases harea' with h | h <;> omega
      have hsum_h : h2 + h' ≤ t + 1 := by rcases hno_ov with hleft | hright <;> omega
      dsimp [t] at *; omega
    have hget_eq : moves[i]'hi = moves[idx2.1]'idx2.2 := by congr 1; exact h2_eq.symm
    rw [hget_eq, hR2]
    exact gadgetRect_congr rfl hh2_eq.1 hh2_eq.2

/-- **Claim 1** (`complexity.tex:283-312`, `claim:proper`): in any perfect packing `moves` of
`packItGadgetGrid xs` from turn `1`, every turn `t = i + 1` (`i < moves.length`) is proper. -/
theorem proper_turn_of_perfectPacking {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) {moves : List (GenIntRect 2)}
    (hperf : IsPerfectPackingFrom (packItGridDim xs) (packItGridDim xs) (packItGadgetGrid xs) 1
      moves) :
    ∀ i (hi : i < moves.length), ProperTurn xs (i + 1) (moves[i]'hi) := by
  have hb := packItGadget_bounds h4
  obtain ⟨hdvdM, _⟩ := max_dvd_four h4
  let T := RestrictedThreePartition.targetSum xs
  let n := xs.length; let k0 := n / 3
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hi0 : i = 0
    · subst hi0
      have hs1_empty : gadgetCellBool xs T n 0 (3 * k0 + 1) = false := by
        rw [gadgetCellBool_false_iff h4]
        exact ⟨by have := hb.2.2.2.1; omega, by omega, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
      obtain ⟨idx, y, h, hh, hReq, hy0, _, harea, hempty_all⟩ :=
        move_cover_of_empty_cell h4 hperf (g := k0) (r := 0)
          (by rcases hdvdM with ⟨q, hq⟩; dsimp [k0, n] at *; omega) hs1_empty
      have hy_eq : y = 0 := by omega
      subst hy_eq
      have hh_eq : h = 1 := by
        by_contra hne
        have h1_emp := hempty_all 1 (by omega) (by omega)
        have h1_iff := ((gadgetCellBool_false_iff h4).mp h1_emp).2.2
        rcases h1_iff with hlt | ⟨_, h01⟩ | ⟨hgt, _⟩ <;> omega
      subst hh_eq
      have hidx0 : 0 = idx.1 := by omega
      left; refine ⟨rfl, ?_⟩
      have hget : moves[0]'hi = moves[idx.1]'idx.2 := by congr 1
      rw [hget, hReq]
    · by_cases hodd : (i + 1) % 2 = 1
      · by_cases hmem : i ∈ xs
        · exact properTurn_step_odd_mem h4 hperf hi (Nat.pos_of_ne_zero hi0) hodd hmem
            (fun j hj hjm ↦ ih j hj hjm)
        · exact properTurn_step_odd_nmem h4 hperf hi (Nat.pos_of_ne_zero hi0) hodd hmem
            (fun j hj hjm ↦ ih j hj hjm)
      · have heven : (i + 1) % 2 = 0 := by omega
        by_cases hmem : i + 1 ∈ xs
        · exact properTurn_step_even_mem h4 hperf hi heven hmem (fun j hj hjm ↦ ih j hj hjm)
        · exact properTurn_step_even_nmem h4 hperf hi heven hmem (fun j hj hjm ↦ ih j hj hjm)

private theorem mem_fourRestricted_of_packItReduction {xs : List ℕ}
    (hmem : packItReduction xs ∈ solitairePackItLanguage) :
    xs ∈ fourRestrictedThreePartitionLanguage := by
  by_cases h4 : RestrictedThreePartition.IsFourRestricted xs
  · rw [packItReduction_of_isFourRestricted h4, mem_solitairePackItLanguage_iff] at hmem
    obtain ⟨_, moves, hperf⟩ := hmem
    rw [mem_fourRestrictedThreePartitionLanguage_iff]
    refine ⟨h4, ?_⟩
    have hwf := h4.1
    have hb := packItGadget_bounds h4
    have hlenM := moves_length_eq_max_of_perfect h4 hperf
    have hprop := proper_turn_of_perfectPacking h4 hperf
    let T := RestrictedThreePartition.targetSum xs
    let k0 := xs.length / 3; let M := xs.foldl max 0
    -- For every `a ∈ xs`, `1 ≤ a ≤ M`, so turn `a` (`i = a - 1`) is proper and in an `E`-gadget!
    have hxs_E : ∀ a ∈ xs, ∃ (g : Fin k0) (y h : ℕ) (hh : 1 ≤ h),
        (h = a ∨ h = a + 1) ∧ y + h ≤ T ∧
        ∃ ha_len : a - 1 < moves.length, moves[a - 1]'ha_len = gadgetRect g.1 y h hh := by
      intro a ha
      have ha_pos := RestrictedThreePartition.pos_of_mem_of_isWellFormed hwf ha
      have ha_dvd := h4.2 a ha
      have ha_le : a ≤ M := by
        by_contra hgt; exact (lt_irrefl M) ((exists_gt_iff_lt_max h4 M).mp ⟨a, ha, by omega⟩)
      have hi : a - 1 < moves.length := by omega
      have hp := hprop (a - 1) hi
      rw [show a - 1 + 1 = a by omega] at hp
      rcases hp with ⟨rfl, _⟩ | ⟨_, hodd, _⟩ | ⟨_, hodd, _⟩ |
          ⟨_, g, hg, y, h, hh, harea, hyh, hR⟩ | ⟨_, hnm, _⟩
      · rcases ha_dvd with ⟨k, hk⟩; omega
      · rcases ha_dvd with ⟨k, hk⟩; omega
      · rcases ha_dvd with ⟨k, hk⟩; omega
      · exact ⟨⟨g, hg⟩, y, h, hh, harea, hyh, hi, hR⟩
      · exact absurd ha hnm
    have ha_idx_lt : ∀ a ∈ xs, a - 1 < moves.length := fun a ha ↦ by
      have ha_pos := RestrictedThreePartition.pos_of_mem_of_isWellFormed hwf ha
      have ha_le : a ≤ M := by
        by_contra hgt; exact (lt_irrefl M) ((exists_gt_iff_lt_max h4 M).mp ⟨a, ha, by omega⟩)
      omega
    classical
    choose gOf yOf hOf hhOf hareaOf hyhOf hidxOf hROf using fun (a : {x // x ∈ xs}) ↦ hxs_E a.1 a.2
    -- Define the set of all cells in `E`-gadgets: `E_cells` of cardinality `k0 * T = xs.sum`
    let eColCells (g : Fin k0) : Finset (Fin 2 → ℤ) :=
      (Finset.range T).image fun r : ℕ ↦ (![(r : ℤ), ((3 * g.1 + 1 : ℕ) : ℤ)] : Fin 2 → ℤ)
    have heCol_card : ∀ g : Fin k0, (eColCells g).card = T := fun g ↦ by
      rw [Finset.card_image_of_injective _ fun r₁ r₂ h ↦ by
        have := congrFun h 0; simp only [Matrix.cons_val_zero, Int.natCast_inj] at this; exact this,
        Finset.card_range]
    -- Every `moves[a - 1]` for `a : {x // x ∈ xs}` has `toFinset ⊆ eColCells (gOf a)`
    have hsub_eCol : ∀ a : {x // x ∈ xs},
        (moves[a.1 - 1]'(hidxOf a)).toFinset ⊆ eColCells (gOf a) := by
      intro a x hx
      rw [hROf a, mem_toFinset_gadgetRect] at hx
      obtain ⟨hx0, hx1, hxc⟩ := hx
      lift x 0 to ℕ using le_trans (Int.natCast_nonneg _) hx0 with r hr
      have hrT : r < T := by have := hyhOf a; omega
      refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrT, ?_⟩
      ext k; fin_cases k <;> simp [← hr, hxc]
    -- Conversely, every cell in `eColCells g` is covered by some `a` with `gOf a = g`
    have hcov_eCol : ∀ g : Fin k0, eColCells g =
        (xs.toFinset.attach.filter fun a ↦
          gOf ⟨a.1, List.mem_toFinset.mp a.2⟩ = g).biUnion fun a ↦
          (moves[a.1 - 1]'(hidxOf ⟨a.1, List.mem_toFinset.mp a.2⟩)).toFinset := by
      intro g
      refine Finset.Subset.antisymm (fun p hp ↦ ?_)
        (Finset.biUnion_subset.mpr fun a ha ↦ by
          have hg_eq := (Finset.mem_filter.mp ha).2
          exact hg_eq ▸ hsub_eCol ⟨a.1, List.mem_toFinset.mp a.2⟩)
      obtain ⟨r, hrT, rfl⟩ := Finset.mem_image.mp hp
      have hemp : gadgetCellBool xs T xs.length r (3 * g.1 + 1) = false := by
        rw [gadgetCellBool_false_iff h4]
        exact ⟨Finset.mem_range.mp hrT, by omega, Or.inl (by have := g.2; omega)⟩
      obtain ⟨idx, y, h, hh, hReq, hy_le, hy_gt, _, _⟩ :=
        move_cover_of_empty_cell h4 hperf (g := g.1) (by have := g.2; omega) hemp
      -- Since `moves[idx.1]` is in `g < k0`, `ProperTurn` forces `idx.1 + 1 ∈ xs`!
      have hp_idx := hprop idx.1 idx.2
      have hmem_xs : idx.1 + 1 ∈ xs := by
        have hmem_r : (![(r : ℤ), (3 * g.1 + 1 : ℕ)] : Fin 2 → ℤ) ∈ (moves[idx.1]).toFinset := by
          rw [hReq, mem_toFinset_gadgetRect_cast]; omega
        rcases gadgetRect_disjoint_col_of_proper hp_idx ⟨r, hmem_r⟩ with
          ⟨_, hg_eq, _⟩ | ⟨_, _, _, hg_eq, _⟩ | ⟨_, _, _, hg_eq, _⟩ | ⟨hm, _⟩ | ⟨_, _, hg_eq, _⟩
        · have := g.2; omega
        · have := g.2; omega
        · have := g.2; omega
        · exact hm
        · have := g.2; omega
      let a : {x // x ∈ xs.toFinset} := ⟨idx.1 + 1, List.mem_toFinset.mpr hmem_xs⟩
      have hg_a : gOf ⟨a.1, hmem_xs⟩ = g := by
        refine Fin.ext ?_
        have hR2 := hROf ⟨a.1, hmem_xs⟩
        have hidx_eq : a.1 - 1 = idx.1 := rfl
        have hR2' : moves[idx.1]'idx.2 = gadgetRect (gOf ⟨a.1, hmem_xs⟩).1
            (yOf ⟨a.1, hmem_xs⟩) (hOf ⟨a.1, hmem_xs⟩) (hhOf ⟨a.1, hmem_xs⟩) := by
          simpa only [hidx_eq] using hR2
        have hcol := congrArg (fun R : GenIntRect 2 ↦ R.lower 1) (hReq.symm.trans hR2')
        simp only [gadgetRect_def, mkGridRect_lower_one, Int.natCast_inj] at hcol
        omega
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hg_a⟩, ?_⟩
      simp only [a, Nat.add_sub_cancel]
      rw [hReq, mem_toFinset_gadgetRect_cast]; omega
    -- Pairwise disjointness of `moves[a - 1]` across distinct `a ∈ xs.toFinset.attach`:
    have hdisj_moves_xs : ∀ a₁ a₂ : {x // x ∈ xs.toFinset}, a₁ ≠ a₂ →
        Disjoint
          (moves[a₁.1 - 1]'(hidxOf ⟨a₁.1, List.mem_toFinset.mp a₁.2⟩)).toFinset
          (moves[a₂.1 - 1]'(hidxOf ⟨a₂.1, List.mem_toFinset.mp a₂.2⟩)).toFinset := by
      intro a₁ a₂ hne
      have hp1 := RestrictedThreePartition.pos_of_mem_of_isWellFormed hwf
        (List.mem_toFinset.mp a₁.2)
      have hp2 := RestrictedThreePartition.pos_of_mem_of_isWellFormed hwf
        (List.mem_toFinset.mp a₂.2)
      have hidx_ne : a₁.1 - 1 ≠ a₂.1 - 1 := fun heq ↦ hne (Subtype.ext (by omega))
      wlog hlt : a₁.1 - 1 < a₂.1 - 1 generalizing a₁ a₂
      · exact (this a₂ a₁ hne.symm hp2 hp1 hidx_ne.symm (by omega)).symm
      have hv2 := hperf.1 (a₂.1 - 1) (hidxOf ⟨a₂.1, List.mem_toFinset.mp a₂.2⟩)
      have hlt_len : a₁.1 - 1 < moves.length :=
        lt_trans hlt (hidxOf ⟨a₂.1, List.mem_toFinset.mp a₂.2⟩)
      exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        Finset.disjoint_left.mp hv2.2.2.2 hx2
          ((mem_usedAfter_iff _ _ _).mpr (Or.inr ⟨moves[a₁.1 - 1]'hlt_len,
            by rw [List.mem_take_iff_getElem]; exact ⟨a₁.1 - 1, by simp [hlt, hlt_len], rfl⟩, hx1⟩))
    -- Therefore for each `g : Fin k0`, `∑_{gOf a = g} hOf a = T`!
    have hbucket_h_sum : ∀ g : Fin k0,
        (∑ a ∈ xs.toFinset.attach.filter (fun a ↦ gOf ⟨a.1, List.mem_toFinset.mp a.2⟩ = g),
          hOf ⟨a.1, List.mem_toFinset.mp a.2⟩) = T := by
      intro g
      have hc := heCol_card g
      rw [hcov_eCol g, Finset.card_biUnion (fun a₁ _ a₂ _ hne ↦ hdisj_moves_xs a₁ a₂ hne)] at hc
      rw [← hc]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hR := hROf ⟨a.1, List.mem_toFinset.mp a.2⟩
      rw [hR, card_toFinset_gadgetRect]
    -- Sum over all `g : Fin k0`: `∑_{a ∈ xs.toFinset.attach} hOf a = k0 * T = xs.sum = ∑ a.1`!
    have htotal_h_sum : (∑ a ∈ xs.toFinset.attach, hOf ⟨a.1, List.mem_toFinset.mp a.2⟩) =
        ∑ a ∈ xs.toFinset.attach, a.1 := by
      have hattach : (∑ a ∈ xs.toFinset.attach, a.1) = xs.sum := by
        calc (∑ a ∈ xs.toFinset.attach, a.1)
            = ∑ a ∈ xs.toFinset, id a := Finset.sum_attach xs.toFinset id
          _ = (xs.map id).sum := List.sum_toFinset id hwf.2.2.1
          _ = xs.sum := by simp
      rw [hattach,
        ← Finset.sum_fiberwise_of_maps_to (s := xs.toFinset.attach)
          (t := (Finset.univ : Finset (Fin k0)))
          (g := fun a ↦ gOf ⟨a.1, List.mem_toFinset.mp a.2⟩) (fun _ _ ↦ Finset.mem_univ _),
        Finset.sum_congr rfl (fun g _ ↦ hbucket_h_sum g),
        Finset.sum_const, Finset.card_fin, smul_eq_mul,
        RestrictedThreePartition.groups_mul_targetSum_eq hwf]
    -- Since `a.1 ≤ hOf a` for all `a`, equality of sums forces `hOf a = a.1` for ALL `a`!
    have hh_eq_a : ∀ a : {x // x ∈ xs.toFinset}, hOf ⟨a.1, List.mem_toFinset.mp a.2⟩ = a.1 := by
      intro a₀
      have hle_all : ∀ a ∈ xs.toFinset.attach, a.1 ≤ hOf ⟨a.1, List.mem_toFinset.mp a.2⟩ := by
        intro a _
        rcases hareaOf ⟨a.1, List.mem_toFinset.mp a.2⟩ with h | h
        · exact h.ge
        · dsimp only at h; omega
      by_contra hne
      have hgt : a₀.1 < hOf ⟨a₀.1, List.mem_toFinset.mp a₀.2⟩ :=
        lt_of_le_of_ne (hle_all a₀ (Finset.mem_attach _ _)) (Ne.symm hne)
      have hlt_sum := Finset.sum_lt_sum hle_all ⟨a₀, Finset.mem_attach _ _, hgt⟩
      omega
    -- Define the 3-partition buckets `S g` from the fibers of `gOf`
    let S : Fin k0 → Finset ℕ := fun g ↦
      (xs.toFinset.attach.filter fun a ↦ gOf ⟨a.1, List.mem_toFinset.mp a.2⟩ = g).image Subtype.val
    have hS_sum : ∀ g : Fin k0, (S g).sum id = T := by
      intro g
      rw [Finset.sum_image (fun x _ y _ h ↦ Subtype.ext h), ← hbucket_h_sum g]
      exact Finset.sum_congr rfl fun a _ ↦ (hh_eq_a a).symm
    have hS_card : ∀ g : Fin k0, (S g).card = 3 := by
      intro g
      have hsum := hS_sum g
      have hmem_bounds : ∀ a ∈ S g, T < 4 * a ∧ 2 * a < T := by
        intro a ha
        obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
        exact hwf.2.2.2.2 a'.1 (List.mem_toFinset.mp a'.2)
      have hT_pos : 0 < T := by have := hb.2.2.2.1; omega
      have hle4 : (S g).card * (T + 1) ≤ 4 * T := by
        calc (S g).card * (T + 1)
            = ∑ _a ∈ S g, (T + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ a ∈ S g, 4 * a := Finset.sum_le_sum fun a ha ↦ (hmem_bounds a ha).1
          _ = 4 * (S g).sum id := (Finset.mul_sum ..).symm
          _ = 4 * T := by rw [hsum]
      have hge2 : 2 * T ≤ (S g).card * (T - 1) := by
        calc 2 * T = 2 * (S g).sum id := by rw [hsum]
          _ = ∑ a ∈ S g, 2 * a := Finset.mul_sum ..
          _ ≤ ∑ _a ∈ S g, (T - 1) := Finset.sum_le_sum fun a ha ↦ by
              have := (hmem_bounds a ha).2; omega
          _ = (S g).card * (T - 1) := by rw [Finset.sum_const, smul_eq_mul]
      have hcard_lt : (S g).card < 4 := by nlinarith
      have hcard_gt : 2 < (S g).card := by
        by_contra hle
        have hle2 : (S g).card ≤ 2 := Nat.not_lt.mp hle
        have h1 : (S g).card * (T - 1) ≤ 2 * (T - 1) := Nat.mul_le_mul_right _ hle2
        omega
      omega
    have hS_disj : Pairwise fun g₁ g₂ ↦ Disjoint (S g₁) (S g₂) := by
      intro g₁ g₂ hne
      refine Finset.disjoint_left.mpr fun a ha1 ha2 ↦ hne ?_
      obtain ⟨a₁, ha1', rfl⟩ := Finset.mem_image.mp ha1
      obtain ⟨a₂, ha2', heq⟩ := Finset.mem_image.mp ha2
      have ha_eq : a₁ = a₂ := Subtype.ext heq.symm
      subst ha_eq
      exact (Finset.mem_filter.mp ha1').2.symm.trans (Finset.mem_filter.mp ha2').2
    refine ⟨S, hS_disj, fun g ↦ ⟨hS_card g, hS_sum g⟩, fun a ↦ ⟨fun ha ↦ ?_, fun ⟨g, haS⟩ ↦ ?_⟩⟩
    · let a' : {x // x ∈ xs.toFinset} := ⟨a, List.mem_toFinset.mpr ha⟩
      exact ⟨gOf ⟨a, ha⟩, Finset.mem_image.mpr
        ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩, rfl⟩⟩
    · obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp haS
      exact List.mem_toFinset.mp a'.2
  · rw [packItReduction_of_not_isFourRestricted h4] at hmem
    exact False.elim (not_mem_solitairePackIt_noInstance hmem)

/-- **Lemma 1** (`complexity.tex:250`, `lemma:reduction`): `(G_A, 1)` (extended by `packItReduction`
to all `List ℕ` inputs) belongs to `solitairePackItLanguage` iff `A` belongs to
`fourRestrictedThreePartitionLanguage`. -/
theorem packItReduction_mem_iff (xs : List ℕ) :
    packItReduction xs ∈ solitairePackItLanguage ↔
      xs ∈ fourRestrictedThreePartitionLanguage :=
  ⟨mem_fourRestricted_of_packItReduction, packItReduction_of_mem_fourRestricted⟩

/-! ### Section 4: Unconditional NP-Completeness of `SolitairePackIt!` (Theorem 5) -/

/-- Polynomial-time many-one (Karp) reduction from `fourRestrictedThreePartitionLanguage` to
`solitairePackItLanguage`. -/
theorem polyTimeManyOneReducible_fourRestricted_solitairePackIt :
    PolyTimeManyOneReducible encodeRestrictedThreePartition encodeSolitairePackIt
      fourRestrictedThreePartitionLanguage solitairePackItLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨packItReduction, computableInPolyTime_packItReduction,
     fun xs ↦ (packItReduction_mem_iff xs).symm⟩

/-- `SolitairePackIt!` is unconditionally $\mathrm{NP}$-hard under `encodeSolitairePackIt`. -/
theorem solitairePackItLanguage_isNPHard :
    IsNPHard encodeSolitairePackIt solitairePackItLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_fourRestrictedThreePartition.trans
      polyTimeManyOneReducible_fourRestricted_solitairePackIt)

/-- **Theorem 5** (`complexity.tex:11`, `thm:np-completeness`): `SolitairePackIt!` is
unconditionally $\mathrm{NP}$-complete under `encodeSolitairePackIt`. -/
theorem solitairePackItLanguage_isNPComplete :
    IsNPComplete encodeSolitairePackIt solitairePackItLanguage :=
  isNPComplete_iff.mpr ⟨solitairePackItLanguage_inNP, solitairePackItLanguage_isNPHard⟩

/-- $\mathrm{P} = \mathrm{NP}$ collapse characterization for `solitairePackItLanguage`. -/
theorem inP_solitairePackItLanguage_iff_eq :
    InP encodeSolitairePackIt solitairePackItLanguage ↔
      {S : Set SolitairePackItInstance | InP encodeSolitairePackIt S} =
        {S : Set SolitairePackItInstance | InNP encodeSolitairePackIt S} :=
  solitairePackItLanguage_isNPComplete.inP_iff_eq

/-- Non-vacuity witness theorem: both positive (`packItReduction yesWitnessFourRestricted`) and
negative (`packItReduction noWitnessFourRestricted`) reduced `4-Restricted-3-Partition` gadget
instances inhabit `SolitairePackItInstance`. -/
theorem packIt_yes_and_no_witnesses :
    packItReduction yesWitnessFourRestricted ∈ solitairePackItLanguage ∧
      packItReduction noWitnessFourRestricted ∉ solitairePackItLanguage :=
  ⟨(packItReduction_mem_iff yesWitnessFourRestricted).mpr yesWitnessFourRestricted_mem,
   fun h ↦ noWitnessFourRestricted_wellFormed_and_not_mem.2
     ((packItReduction_mem_iff noWitnessFourRestricted).mp h)⟩

end Papers.arxiv_2403_12195
