module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hausmann, "Faster Game Solving by
   Fixpoint Acceleration", arXiv:2404.13687, https://arxiv.org/abs/2404.13687, DOI:
   https://doi.org/10.4204/EPTCS.435.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2404_13687.AcceleratedSolver
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Filter.Cofinite
import TauCeti.GroupTheory.Perm.Fin

/-!
# Economic Later-Appearance-Record (LAR) Reduction for Emerson-Lei Games

This module formalizes Section 5 (`sec:el`, `main.tex:778-915`) of Daniel Hausmann,
*Faster Game Solving by Fixpoint Acceleration* (`arXiv:2404.13687`), proving every result
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2404_13687.LARPerm`, `Papers.arxiv_2404_13687.rightmostPos`,
  `Papers.arxiv_2404_13687.prefixColors`, `Papers.arxiv_2404_13687.larUpdate`: permutations
  over a finite color set `C` and the economic single-color move-to-front update `π @ D`.
* `Papers.arxiv_2404_13687.larParityGame`: Definition 3 (`defn:lar`, `main.tex:810-828`),
  the parity game `P(G)` associated to an Emerson-Lei game `G`.

## Main results

* `Papers.arxiv_2404_13687.card_larUpdate_range_le`: for each permutation `π` over a nonempty
  finite color set `C`, there are at most `|C|` distinct updated permutations `π @ D`
  (`main.tex:800-802`).
* `Papers.arxiv_2404_13687.larUpdate_injective_iff`: `π ↦ π @ D` is injective iff
  `D = ∅ ∨ D = Set.univ`.
* `Papers.arxiv_2404_13687.mem_winningRegion_iff_lar`: Lemma 4 (`lem:LAR`, `main.tex:830-833`),
  proving `v ∈ G.winningRegion ↔ (v, π₀) ∈ (larParityGame G).winningRegion` for arbitrary
  strategies.
* `Papers.arxiv_2404_13687.emersonLei_determined`,
  `Papers.arxiv_2404_13687.exists_memory_winningStrategy_emersonLei`: determinacy and
  `LARPerm C` (`|C|!`) finite-memory winning strategies for finite serial Emerson-Lei games.
* `Papers.arxiv_2404_13687.isDAG_larParityGame`: unconditional DAG preservation
  `IsDAG G.arena W → IsDAG (larParityGame G).arena (W ×ˢ Set.univ)`.
* `Papers.arxiv_2404_13687.lar_positional_dag_counterexample`: counterexample showing that the
  literal statement of Lemma 5 (`main.tex:907-911`) for `IsPositionalDAG` fails when a non-trivial
  color set is visited along an edge entering `W`.
* `Papers.arxiv_2404_13687.isPositionalDAG_larParityGame`: sharp repair preserving
  `IsPositionalDAG` when edges entering `W` carry the empty color set.
* `Papers.arxiv_2404_13687.emersonLei_accelerated_solving`: unconditional accelerated solving of
  Emerson-Lei games with any DAG `W` via `larParityGame`, `shiftPrio 2`, and Lemma 3.
-/

public section

namespace Papers.arxiv_2404_13687

open Cslib Cslib.Logic.PL Filter

universe u v

/-! ### Permutations and the Economic LAR Update (`main.tex:791-808`) -/

/-- The type `Π(C)` of permutations (linear orderings) of a finite color set `C`. -/
abbrev LARPerm (C : Type v) [Fintype C] : Type v :=
  Fin (Fintype.card C) ≃ C

section LARPermAPI

variable {C : Type v} [Fintype C]

/-- `rightmostPos π D` is the 1-based rightmost position `p ∈ {0, ..., |C|}` in `π` containing
a color from `D` (`0` iff `D = ∅`). -/
noncomputable def rightmostPos (π : LARPerm C) (D : Set C) : ℕ :=
  (@Finset.filter _ (fun i : Fin (Fintype.card C) ↦ π i ∈ D) (Classical.decPred _) Finset.univ).sup
    fun i ↦ i.val + 1

/-- `prefixColors π p` is the set `π[p]` of colors occurring in the first `p` positions of `π`
(0-based indices `< p`). -/
def prefixColors (π : LARPerm C) (p : ℕ) : Set C :=
  { c : C | (π.symm c).val < p }

theorem mem_prefixColors_iff (π : LARPerm C) (p : ℕ) (c : C) :
    c ∈ prefixColors π p ↔ (π.symm c).val < p := Iff.rfl

@[simp]
theorem prefixColors_zero (π : LARPerm C) : prefixColors π 0 = ∅ := by
  ext c
  simp [prefixColors]

theorem rightmostPos_le_card (π : LARPerm C) (D : Set C) :
    rightmostPos π D ≤ Fintype.card C := by
  classical
  unfold rightmostPos
  refine Finset.sup_le fun i _ ↦ ?_
  exact i.isLt

theorem rightmostPos_le_iff (π : LARPerm C) (D : Set C) (k : ℕ) :
    rightmostPos π D ≤ k ↔ ∀ c ∈ D, (π.symm c).val < k := by
  classical
  unfold rightmostPos
  rw [Finset.sup_le_iff]
  constructor
  · intro h c hc
    have h1 := h (π.symm c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hc⟩)
    omega
  · intro h i hi
    have hc : π i ∈ D := (Finset.mem_filter.mp hi).2
    have h1 := h (π i) hc
    simp only [Equiv.symm_apply_apply] at h1
    omega

theorem rightmostPos_eq_zero_iff (π : LARPerm C) (D : Set C) :
    rightmostPos π D = 0 ↔ D = ∅ := by
  rw [← Nat.le_zero, rightmostPos_le_iff]
  constructor
  · intro h
    ext c
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hc
    have := h c hc
    omega
  · intro h c hc
    rw [h] at hc
    exact False.elim hc

theorem rightmostPos_pos_spec {π : LARPerm C} {D : Set C} {r : ℕ}
    (h : rightmostPos π D = r + 1) :
    ∃ hr : r < Fintype.card C, π ⟨r, hr⟩ ∈ D ∧ ∀ c ∈ D, (π.symm c).val ≤ r := by
  classical
  have hle_card : r + 1 ≤ Fintype.card C := h ▸ rightmostPos_le_card π D
  have hr : r < Fintype.card C := by omega
  have hbound : ∀ c ∈ D, (π.symm c).val ≤ r := by
    intro c hc
    have h1 := (rightmostPos_le_iff π D (r + 1)).mp h.le c hc
    omega
  have hne : (Finset.univ.filter fun i : Fin (Fintype.card C) ↦ π i ∈ D).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : rightmostPos π D = 0 := by
      unfold rightmostPos
      convert Finset.sup_empty
    omega
  obtain ⟨i, hi_mem, hi_max⟩ :=
    Finset.exists_mem_eq_sup _ hne (fun i : Fin (Fintype.card C) ↦ i.val + 1)
  have hval : i.val + 1 = r + 1 := by
    have hsup : rightmostPos π D =
        (Finset.univ.filter fun i : Fin (Fintype.card C) ↦ π i ∈ D).sup
          (fun i ↦ i.val + 1) := by
      unfold rightmostPos
      congr 1
    rw [← hsup, h] at hi_max
    exact hi_max.symm
  have hieq : i = ⟨r, hr⟩ := Fin.ext (by dsimp; omega)
  refine ⟨hr, ?_, hbound⟩
  rw [← hieq]
  exact (Finset.mem_filter.mp hi_mem).2

theorem rightmostPos_of_mem_max {π : LARPerm C} {D : Set C} {r : Fin (Fintype.card C)}
    (hmem : π r ∈ D) (hmax : ∀ c ∈ D, (π.symm c).val ≤ r.val) :
    rightmostPos π D = r.val + 1 := by
  apply le_antisymm
  · exact (rightmostPos_le_iff π D (r.val + 1)).mpr fun c hc ↦ Nat.lt_succ_of_le (hmax c hc)
  · by_contra hlt
    have hle : rightmostPos π D ≤ r.val := by omega
    have h1 := (rightmostPos_le_iff π D r.val).mp hle (π r) hmem
    simp only [Equiv.symm_apply_apply] at h1
    omega

/-- Economic LAR update `π @ D`: moves the rightmost color of `D` in `π` to position `0`
(leaving `π` unchanged if `D = ∅`). -/
noncomputable def larUpdate (π : LARPerm C) (D : Set C) : LARPerm C :=
  if h : rightmostPos π D = 0 then
    π
  else
    let hr : rightmostPos π D - 1 < Fintype.card C := by
      have := rightmostPos_le_card π D
      omega
    (Fin.cycleRange (⟨rightmostPos π D - 1, hr⟩ : Fin (Fintype.card C))).symm.trans π

theorem larUpdate_empty (π : LARPerm C) : larUpdate π ∅ = π := by
  have h0 : rightmostPos π ∅ = 0 := (rightmostPos_eq_zero_iff π ∅).mpr rfl
  simp only [larUpdate, h0, ↓reduceDIte]

theorem larUpdate_of_rightmostPos_succ {π : LARPerm C} {D : Set C} {r : ℕ}
    (hp : rightmostPos π D = r + 1) (hr : r < Fintype.card C) :
    larUpdate π D = (Fin.cycleRange (⟨r, hr⟩ : Fin (Fintype.card C))).symm.trans π := by
  have hne : rightmostPos π D ≠ 0 := by omega
  simp only [larUpdate, hne, ↓reduceDIte]
  have hidx : (⟨rightmostPos π D - 1, by
      have := rightmostPos_le_card π D; omega⟩ : Fin (Fintype.card C)) = ⟨r, hr⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx]

theorem larUpdate_symm_val_of_succ {π : LARPerm C} {D : Set C} {r : ℕ}
    (hp : rightmostPos π D = r + 1) (c : C) :
    ((larUpdate π D).symm c).val =
      if (π.symm c).val < r then (π.symm c).val + 1
      else if (π.symm c).val = r then 0
      else (π.symm c).val := by
  have hr : r < Fintype.card C := by
    have := rightmostPos_le_card π D
    omega
  rw [larUpdate_of_rightmostPos_succ hp hr]
  change (Fin.cycleRange (⟨r, hr⟩ : Fin (Fintype.card C)) (π.symm c)).val = _
  rw [Fin.coe_cycleRange]

/-- A color's position under `larUpdate` can decrease only if it moves to position `0`. -/
theorem larUpdate_pos_le_or_zero (π : LARPerm C) (D : Set C) (c : C) :
    (π.symm c).val ≤ ((larUpdate π D).symm c).val ∨ ((larUpdate π D).symm c).val = 0 := by
  cases hp : rightmostPos π D with
  | zero =>
    have hD : D = ∅ := (rightmostPos_eq_zero_iff π D).mp hp
    rw [hD, larUpdate_empty]
    exact Or.inl le_rfl
  | succ r =>
    rw [larUpdate_symm_val_of_succ hp c]
    split_ifs <;> omega

/-- **Linear branching bound (`main.tex:800-802`)**: for any permutation `π` over a nonempty finite
color set `C`, at most `|C|` distinct permutations arise as `π @ D` as `D` varies over `Set C`. -/
theorem card_larUpdate_range_le [Nonempty C] (π : LARPerm C) :
    ∃ S : Finset (LARPerm C), S.card ≤ Fintype.card C ∧ ∀ D : Set C, larUpdate π D ∈ S := by
  classical
  let S : Finset (LARPerm C) :=
    Finset.univ.image fun r : Fin (Fintype.card C) ↦ (Fin.cycleRange r).symm.trans π
  refine ⟨S, Finset.card_image_le.trans (by simp), fun D ↦ ?_⟩
  cases hp : rightmostPos π D with
  | zero =>
    have hD : D = ∅ := (rightmostPos_eq_zero_iff π D).mp hp
    rw [hD, larUpdate_empty]
    have hpos : 0 < Fintype.card C := Fintype.card_pos
    refine Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, ?_⟩
    rw [Fin.cycleRange_mk_zero hpos]
    ext i
    change π (((Equiv.refl (Fin (Fintype.card C))).symm) i) = π i
    rfl
  | succ r =>
    have hr : r < Fintype.card C := by
      have := rightmostPos_le_card π D
      omega
    rw [larUpdate_of_rightmostPos_succ hp hr]
    exact Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩

/-- **Exact injectivity characterization of `larUpdate · D`**: moving the rightmost element of `D`
to front is injective on `LARPerm C` if and only if `D = ∅` or `D = Set.univ`. -/
theorem larUpdate_injective_iff (D : Set C) :
    Function.Injective (fun π : LARPerm C ↦ larUpdate π D) ↔ D = ∅ ∨ D = Set.univ := by
  classical
  constructor
  · intro hinj
    by_contra hnot
    push Not at hnot
    obtain ⟨hDne, hDnu⟩ := hnot
    obtain ⟨a, ha⟩ := hDne
    obtain ⟨b, hb⟩ : ∃ b, b ∉ D := by
      by_contra hall
      push Not at hall
      exact hDnu (Set.eq_univ_iff_forall.mpr hall)
    let fD : Finset C := Finset.univ.filter (· ∈ D)
    let fDc : Finset C := Finset.univ.filter (· ∉ D)
    have hdisj : Disjoint fD fDc := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : fD ∪ fDc = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, fD, fDc]
      exact em (x ∈ D)
    have hsum : fD.card + fDc.card = Fintype.card C := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hk_pos : 1 ≤ fD.card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    have hkc_pos : 1 ≤ fDc.card :=
      Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
    let k := fD.card
    have hk_lt : k < Fintype.card C := by omega
    have hkm1_lt : k - 1 < Fintype.card C := by omega
    let eD : Fin k ≃ { c : C // c ∈ fD } := (Fintype.equivFinOfCardEq (Fintype.card_coe fD)).symm
    let eDc : Fin fDc.card ≃ { c : C // c ∈ fDc } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe fDc)).symm
    let fπ₁ : Fin (Fintype.card C) → C := fun i ↦
      if hi : i.val < k then (eD ⟨i.val, hi⟩).1
      else (eDc ⟨i.val - k, by omega⟩).1
    have hfπ₁_bij : Function.Bijective fπ₁ := by
      constructor
      · intro i j hij
        dsimp only [fπ₁] at hij
        by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
          simp only [hi, hj, ↓reduceDIte] at hij
        · have heq := eD.injective (Subtype.ext hij)
          have hval : i.val = j.val := congrArg (Fin.val (n := k)) heq
          exact Fin.ext hval
        · have h1 : (eD ⟨i.val, hi⟩).1 ∈ D := (Finset.mem_filter.mp (eD ⟨i.val, hi⟩).2).2
          have h2 : (eDc ⟨j.val - k, by omega⟩).1 ∉ D :=
            (Finset.mem_filter.mp (eDc ⟨j.val - k, by omega⟩).2).2
          exact absurd (hij ▸ h1) h2
        · have h1 : (eD ⟨j.val, hj⟩).1 ∈ D := (Finset.mem_filter.mp (eD ⟨j.val, hj⟩).2).2
          have h2 : (eDc ⟨i.val - k, by omega⟩).1 ∉ D :=
            (Finset.mem_filter.mp (eDc ⟨i.val - k, by omega⟩).2).2
          exact absurd (hij.symm ▸ h1) h2
        · have heq := eDc.injective (Subtype.ext hij)
          have hval : i.val - k = j.val - k := congrArg Fin.val heq
          exact Fin.ext (by omega)
      · intro c
        by_cases hc : c ∈ D
        · let hc' : c ∈ fD := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
          let idx := eD.symm ⟨c, hc'⟩
          refine ⟨⟨idx.val, lt_trans idx.isLt hk_lt⟩, ?_⟩
          simp only [fπ₁, idx.isLt, ↓reduceDIte, Fin.eta]
          exact congrArg Subtype.val (eD.apply_symm_apply ⟨c, hc'⟩)
        · let hc' : c ∈ fDc := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
          let idx := eDc.symm ⟨c, hc'⟩
          refine ⟨⟨k + idx.val, by omega⟩, ?_⟩
          have hnot : ¬ k + idx.val < k := by omega
          simp only [fπ₁, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
          exact congrArg Subtype.val (eDc.apply_symm_apply ⟨c, hc'⟩)
    let π₁ : LARPerm C := Equiv.ofBijective fπ₁ hfπ₁_bij
    have hπ₁_mem : ∀ i : Fin (Fintype.card C), π₁ i ∈ D ↔ i.val < k := by
      intro i
      change fπ₁ i ∈ D ↔ i.val < k
      dsimp only [fπ₁]
      split_ifs with hi
      · exact ⟨fun _ ↦ hi, fun _ ↦ (Finset.mem_filter.mp (eD ⟨i.val, hi⟩).2).2⟩
      · exact ⟨fun hD ↦ absurd hD (Finset.mem_filter.mp (eDc ⟨i.val - k, by omega⟩).2).2,
          fun hlt ↦ absurd hlt hi⟩
    let i₁ : Fin (Fintype.card C) := ⟨k - 1, hkm1_lt⟩
    let i₂ : Fin (Fintype.card C) := ⟨k, hk_lt⟩
    let π₂ : LARPerm C := (Equiv.swap i₁ i₂).trans π₁
    have hne : π₁ ≠ π₂ := by
      intro heq
      have h1 : π₁ i₁ = π₂ i₁ := congrArg (fun e : LARPerm C ↦ e i₁) heq
      have h2 : π₂ i₁ = π₁ i₂ := by simp [π₂]
      rw [h2] at h1
      have h3 := π₁.injective h1
      have : i₁.val = i₂.val := congrArg Fin.val h3
      dsimp [i₁, i₂] at this
      omega
    have hp1 : rightmostPos π₁ D = (k - 1) + 1 := by
      refine rightmostPos_of_mem_max (r := i₁) ?_ ?_
      · exact (hπ₁_mem i₁).mpr (by dsimp [i₁]; omega)
      · intro c hc
        have hlt := (hπ₁_mem (π₁.symm c)).mp (by simpa using hc)
        dsimp [i₁]
        omega
    have hp2 : rightmostPos π₂ D = k + 1 := by
      refine rightmostPos_of_mem_max (r := i₂) ?_ ?_
      · change π₁ (Equiv.swap i₁ i₂ i₂) ∈ D
        rw [Equiv.swap_apply_right]
        exact (hπ₁_mem i₁).mpr (by dsimp [i₁]; omega)
      · intro c hc
        have hlt := (hπ₁_mem (π₁.symm c)).mp (by simpa using hc)
        change (Equiv.swap i₁ i₂ (π₁.symm c)).val ≤ k
        by_cases h_eq : π₁.symm c = i₁
        · rw [h_eq, Equiv.swap_apply_left]
        · have hne2 : π₁.symm c ≠ i₂ := by
            intro heq
            have : (π₁.symm c).val = k := congrArg Fin.val heq
            omega
          rw [Equiv.swap_apply_of_ne_of_ne h_eq hne2]
          omega
    have heq_upd : larUpdate π₁ D = larUpdate π₂ D := by
      apply Equiv.symm_bijective.injective
      refine Equiv.ext fun c ↦ Fin.ext ?_
      rw [larUpdate_symm_val_of_succ hp1 c, larUpdate_symm_val_of_succ hp2 c]
      have hsym2 : (π₂.symm c).val = (Equiv.swap i₁ i₂ (π₁.symm c)).val := rfl
      rw [hsym2]
      by_cases h1 : π₁.symm c = i₁
      · rw [h1, Equiv.swap_apply_left]
        simp only [i₁, i₂]
        split_ifs <;> omega
      · by_cases h2 : π₁.symm c = i₂
        · rw [h2, Equiv.swap_apply_right]
          simp only [i₁, i₂]
          split_ifs <;> omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hv1 : (π₁.symm c).val ≠ k - 1 := fun hv ↦ h1 (Fin.ext hv)
          have hv2 : (π₁.symm c).val ≠ k := fun hv ↦ h2 (Fin.ext hv)
          split_ifs <;> omega
    exact hne (hinj heq_upd)
  · rintro (rfl | rfl)
    · intro π₁ π₂ h
      simpa [larUpdate_empty] using h
    · by_cases hC : IsEmpty C
      · intro π₁ π₂ _
        ext i
        exact (hC.false (π₁ i)).elim
      · rw [not_isEmpty_iff] at hC
        have hpos : 0 < Fintype.card C := Fintype.card_pos
        have hr : Fintype.card C - 1 < Fintype.card C := by omega
        have htop : ∀ π : LARPerm C, rightmostPos π Set.univ = (Fintype.card C - 1) + 1 :=
          fun π ↦ rightmostPos_of_mem_max (r := ⟨Fintype.card C - 1, hr⟩) trivial
            (fun c _ ↦ by
              have hlt := (π.symm c).isLt
              change (π.symm c).val ≤ Fintype.card C - 1
              omega)
        intro π₁ π₂ h
        dsimp only at h
        rw [larUpdate_of_rightmostPos_succ (htop π₁) hr,
          larUpdate_of_rightmostPos_succ (htop π₂) hr] at h
        ext i
        have h1 := congrArg (fun e : LARPerm C ↦ e (Fin.cycleRange ⟨Fintype.card C - 1, hr⟩ i)) h
        simpa using h1

end LARPermAPI

/-! ### Definition 3 (`defn:lar`): The LAR Parity Game `P(G)` (`main.tex:810-828`) -/

section LARGame

variable {V : Type u} {C : Type v} [Fintype C]

/-- **Definition 3 (`defn:lar`, `main.tex:810-828`)**: The parity game `P(G)` produced by the
economic LAR reduction of an Emerson-Lei game `G` with finite color set `C`. -/
noncomputable def larParityGame (G : EmersonLeiGame V C) : ParityGame (V × LARPerm C) where
  arena := {
    owner := fun p ↦ G.arena.owner p.1
    edge := fun p q ↦ G.arena.edge p.1 q.1 ∧ q.2 = larUpdate p.2 (G.color p.1)
  }
  prio := fun p ↦
    let pos := rightmostPos p.2 (G.color p.1)
    @ite _ (G.formula.eval (· ∈ prefixColors p.2 pos)) (Classical.propDecidable _)
      (2 * pos) (2 * pos + 1)

@[simp]
theorem larParityGame_owner (G : EmersonLeiGame V C) (p : V × LARPerm C) :
    (larParityGame G).arena.owner p = G.arena.owner p.1 := by rfl

theorem larParityGame_edge_iff (G : EmersonLeiGame V C) (p q : V × LARPerm C) :
    (larParityGame G).arena.edge p q ↔
      G.arena.edge p.1 q.1 ∧ q.2 = larUpdate p.2 (G.color p.1) := Iff.rfl

theorem larParityGame_prio_of_eval (G : EmersonLeiGame V C) (v : V) (π : LARPerm C)
    (h : G.formula.eval (· ∈ prefixColors π (rightmostPos π (G.color v)))) :
    (larParityGame G).prio (v, π) = 2 * rightmostPos π (G.color v) := by
  change @ite _ _ (Classical.propDecidable _) _ _ = _
  simp only [h, ↓reduceIte]

theorem larParityGame_prio_of_not_eval (G : EmersonLeiGame V C) (v : V) (π : LARPerm C)
    (h : ¬ G.formula.eval (· ∈ prefixColors π (rightmostPos π (G.color v)))) :
    (larParityGame G).prio (v, π) = 2 * rightmostPos π (G.color v) + 1 := by
  change @ite _ _ (Classical.propDecidable _) _ _ = _
  simp only [h, ↓reduceIte]

theorem larParityGame_prio_le (G : EmersonLeiGame V C) (p : V × LARPerm C) :
    (larParityGame G).prio p ≤ 2 * Fintype.card C + 1 := by
  have hle := rightmostPos_le_card p.2 (G.color p.1)
  by_cases h : G.formula.eval (· ∈ prefixColors p.2 (rightmostPos p.2 (G.color p.1)))
  · rw [larParityGame_prio_of_eval G p.1 p.2 h]; omega
  · rw [larParityGame_prio_of_not_eval G p.1 p.2 h]; omega

theorem larParityGame_isSerial (G : EmersonLeiGame V C) (hser : G.arena.IsSerial) :
    (larParityGame G).arena.IsSerial := by
  rw [Arena.isSerial_iff] at hser ⊢
  rintro ⟨v, π⟩
  obtain ⟨w, hw⟩ := hser v
  exact ⟨(w, larUpdate π (G.color v)), hw, rfl⟩

/-! ### Play Lifting and Exact Objective Equivalence -/

/-- Unique sequence of LAR permutations tracked along an infinite play `θ` from `π₀`. -/
noncomputable def larTrace (G : EmersonLeiGame V C) (θ : ωSequence V) (π₀ : LARPerm C) :
    ℕ → LARPerm C
  | 0 => π₀
  | t + 1 => larUpdate (larTrace G θ π₀ t) (G.color (θ t))

/-- The unique lifted play `τ = (θ_t, π_t)` in `P(G)` induced by a play `θ` in `G` and initial
permutation `π₀`. -/
noncomputable def liftPlay (G : EmersonLeiGame V C) (θ : ωSequence V) (π₀ : LARPerm C) :
    ωSequence (V × LARPerm C) :=
  fun t ↦ (θ t, larTrace G θ π₀ t)

theorem isPlay_liftPlay (G : EmersonLeiGame V C) {θ : ωSequence V} (hplay : G.arena.IsPlay θ)
    (π₀ : LARPerm C) :
    (larParityGame G).arena.IsPlay (liftPlay G θ π₀) := by
  rw [Arena.isPlay_iff] at hplay ⊢
  intro t
  exact ⟨hplay t, rfl⟩

theorem eq_liftPlay_of_isPlay (G : EmersonLeiGame V C) {τ : ωSequence (V × LARPerm C)}
    (hplay : (larParityGame G).arena.IsPlay τ) :
    G.arena.IsPlay (fun t ↦ (τ t).1) ∧ τ = liftPlay G (fun t ↦ (τ t).1) (τ 0).2 := by
  rw [Arena.isPlay_iff] at hplay
  refine ⟨Arena.isPlay_iff.mpr fun t ↦ (hplay t).1, ?_⟩
  cases τ with
  | mk f =>
    change ωSequence.mk f = ωSequence.mk (fun t ↦ ((f t).1, larTrace G (fun t ↦ (f t).1) (f 0).2 t))
    congr 1
    funext t
    refine Prod.ext rfl ?_
    induction t with
    | zero => rfl
    | succ t ih =>
      dsimp only at ih
      change (f (t + 1)).2 = larUpdate (larTrace G (fun t ↦ (f t).1) (f 0).2 t) (G.color (f t).1)
      rw [← ih]
      exact (hplay t).2

/-- Helper: a bounded monotone sequence of natural numbers eventually stabilizes. -/
private theorem exists_eventually_const_of_monotone_bdd {f : ℕ → ℕ} {B : ℕ}
    (hmono : ∀ n, f n ≤ f (n + 1)) (hbdd : ∀ n, f n ≤ B) :
    ∃ N, ∀ n ≥ N, f n = f N := by
  have haux : ∀ k (n₀ : ℕ), B - f n₀ ≤ k → ∃ N ≥ n₀, ∀ n ≥ N, f n = f N := by
    intro k
    induction k with
    | zero =>
      intro n₀ h0
      refine ⟨n₀, le_rfl, fun n hn ↦ ?_⟩
      have hge : f n₀ ≤ f n := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        clear hn
        induction d with
        | zero => exact le_rfl
        | succ d ih => exact ih.trans (hmono _)
      have hle := hbdd n
      omega
    | succ k ih =>
      intro n₀ hk
      by_cases hconst : ∀ n ≥ n₀, f n = f n₀
      · exact ⟨n₀, le_rfl, hconst⟩
      · push Not at hconst
        obtain ⟨n₁, hn₁, hne⟩ := hconst
        have hge : f n₀ ≤ f n₁ := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn₁
          clear hn₁ hne
          induction d with
          | zero => exact le_rfl
          | succ d ihd => exact ihd.trans (hmono _)
        have hgt : f n₀ < f n₁ := lt_of_le_of_ne hge hne.symm
        obtain ⟨N, hN1, hNconst⟩ := ih n₁ (by omega)
        exact ⟨N, hn₁.trans hN1, hNconst⟩
  obtain ⟨N, _, hN⟩ := haux B 0 (by omega)
  exact ⟨N, hN⟩

/-- **Core LAR invariant**: for every infinite sequence `θ` and every initial permutation `π₀`,
the lifted play `liftPlay G θ π₀` satisfies the parity objective of `larParityGame G` if and only
if `θ` satisfies the Emerson-Lei objective of `G`. -/
theorem lar_play_parity_iff_el (G : EmersonLeiGame V C) (θ : ωSequence V) (π₀ : LARPerm C) :
    (larParityGame G).objective (liftPlay G θ π₀) ↔ G.objective θ := by
  classical
  let I : Set C := G.infColors θ
  let π : ℕ → LARPerm C := larTrace G θ π₀
  let r : ℕ := (Finset.univ.filter (· ∈ I)).card
  -- Step A: After some `i₀`, only colors in `I` ever appear.
  have hA : ∃ i₀ : ℕ, ∀ t ≥ i₀, ∀ c ∈ G.color (θ t), c ∈ I := by
    have hall : ∀ c ∈ Finset.univ.filter (· ∉ I), ∀ᶠ t in atTop, c ∉ G.color (θ t) := by
      intro c hc
      have hnot : c ∉ I := (Finset.mem_filter.mp hc).2
      rw [EmersonLeiGame.mem_infColors_iff] at hnot
      exact Filter.not_frequently.mp hnot
    have hev := Filter.eventually_all_finset (Finset.univ.filter (· ∉ I)) |>.mpr hall
    rw [Filter.eventually_atTop] at hev
    obtain ⟨i₀, hi₀⟩ := hev
    refine ⟨i₀, fun t ht c hc ↦ ?_⟩
    by_contra hnot
    exact hi₀ t ht c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnot⟩) hc
  obtain ⟨i₀, hi₀⟩ := hA
  -- Step B: Every color in `I` reaches position `0` at some step `t + 1` with `t ≥ i₀`.
  have hB : ∀ c ∈ I, ∃ t ≥ i₀, ((π (t + 1)).symm c).val = 0 := by
    intro c hcI
    by_contra hnever
    push Not at hnever
    have hmono : ∀ n, ((π (i₀ + n)).symm c).val ≤ ((π (i₀ + (n + 1))).symm c).val := by
      intro n
      have hstep := larUpdate_pos_le_or_zero (π (i₀ + n)) (G.color (θ (i₀ + n))) c
      have hnz : ((π (i₀ + n + 1)).symm c).val ≠ 0 := hnever (i₀ + n) (by omega)
      rcases hstep with hle | hz
      · exact hle
      · exact absurd hz hnz
    have hbdd : ∀ n, ((π (i₀ + n)).symm c).val ≤ Fintype.card C := fun n ↦
      ((π (i₀ + n)).symm c).isLt.le
    obtain ⟨N, hN⟩ := exists_eventually_const_of_monotone_bdd hmono hbdd
    have hcFreq : ∃ᶠ t in atTop, c ∈ G.color (θ t) :=
      (EmersonLeiGame.mem_infColors_iff G θ c).mp hcI
    obtain ⟨t₂, ht₂, hc₂⟩ := Filter.frequently_atTop.mp hcFreq (i₀ + N)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht₂
    have heq_pos : ((π (i₀ + N + d)).symm c).val = ((π (i₀ + N + d + 1)).symm c).val := by
      have h1 := hN (N + d) (by omega)
      have h2 := hN (N + d + 1) (by omega)
      have ha1 : i₀ + (N + d) = i₀ + N + d := by omega
      have ha2 : i₀ + (N + d + 1) = i₀ + N + d + 1 := by omega
      rw [ha1] at h1
      rw [ha2] at h2
      omega
    cases hp : rightmostPos (π (i₀ + N + d)) (G.color (θ (i₀ + N + d))) with
    | zero =>
      have hemp := (rightmostPos_eq_zero_iff _ _).mp hp
      rw [hemp] at hc₂
      exact False.elim hc₂
    | succ q =>
      have hle_q : ((π (i₀ + N + d)).symm c).val ≤ q :=
        (rightmostPos_pos_spec hp).2.2 c hc₂
      have hupd := larUpdate_symm_val_of_succ hp c
      change ((π (i₀ + N + d + 1)).symm c).val = _ at hupd
      rw [hupd] at heq_pos
      have hnz : ((π (i₀ + N + d + 1)).symm c).val ≠ 0 := hnever (i₀ + N + d) (by omega)
      rw [hupd] at hnz
      split_ifs at heq_pos hnz <;> omega
  -- Step C: Any `x ∈ I` that has hit position `0` after `i₀` stays strictly left of all `y ∉ I`.
  let MovedAfter (t : ℕ) (x : C) : Prop :=
    ∃ s, i₀ ≤ s ∧ s < t ∧ ((π (s + 1)).symm x).val = 0
  have hC : ∀ d (x y : C), x ∈ I → y ∉ I → MovedAfter (i₀ + d) x →
      ((π (i₀ + d)).symm x).val < ((π (i₀ + d)).symm y).val := by
    intro d
    induction d with
    | zero =>
      rintro x _ _ _ ⟨s, hs1, hs2, _⟩
      omega
    | succ d ih =>
      intro x y hxI hyI hmov
      have hxy : x ≠ y := fun heq ↦ hyI (heq ▸ hxI)
      by_cases hx0 : ((π (i₀ + d + 1)).symm x).val = 0
      · have hyne : ((π (i₀ + d + 1)).symm y).val ≠ 0 := by
          intro hy0
          have heq : (π (i₀ + d + 1)).symm x = (π (i₀ + d + 1)).symm y :=
            Fin.ext (hx0.trans hy0.symm)
          exact hxy ((π (i₀ + d + 1)).symm.injective heq)
        have : i₀ + (d + 1) = i₀ + d + 1 := by omega
        rw [this, hx0]
        omega
      · have hmov_prev : MovedAfter (i₀ + d) x := by
          obtain ⟨s, hs1, hs2, hs0⟩ := hmov
          have hne : s ≠ i₀ + d := fun heq ↦ hx0 (heq ▸ hs0)
          exact ⟨s, hs1, by omega, hs0⟩
        have hlt_prev : ((π (i₀ + d)).symm x).val < ((π (i₀ + d)).symm y).val :=
          ih x y hxI hyI hmov_prev
        have hadd : i₀ + (d + 1) = i₀ + d + 1 := by omega
        rw [hadd]
        cases hp : rightmostPos (π (i₀ + d)) (G.color (θ (i₀ + d))) with
        | zero =>
          have hemp := (rightmostPos_eq_zero_iff _ _).mp hp
          have heq_π : π (i₀ + d + 1) = π (i₀ + d) := by
            change larUpdate (π (i₀ + d)) (G.color (θ (i₀ + d))) = π (i₀ + d)
            rw [hemp, larUpdate_empty]
          rwa [heq_π]
        | succ q =>
          obtain ⟨hq_lt, hq_mem, _⟩ := rightmostPos_pos_spec hp
          have hqI : π (i₀ + d) ⟨q, hq_lt⟩ ∈ I := hi₀ (i₀ + d) (by omega) _ hq_mem
          have hy_neq : ((π (i₀ + d)).symm y).val ≠ q := by
            intro hyq
            have heq : (π (i₀ + d)).symm y = ⟨q, hq_lt⟩ := Fin.ext hyq
            have : y = π (i₀ + d) ⟨q, hq_lt⟩ := by
              rw [← heq, Equiv.apply_symm_apply]
            exact hyI (this ▸ hqI)
          have hx_upd := larUpdate_symm_val_of_succ hp x
          have hy_upd := larUpdate_symm_val_of_succ hp y
          change ((π (i₀ + d + 1)).symm x).val = _ at hx_upd
          change ((π (i₀ + d + 1)).symm y).val = _ at hy_upd
          rw [hx_upd] at hx0 ⊢
          rw [hy_upd]
          split_ifs at hx0 ⊢ <;> omega
  -- Step D: Choose `j ≥ i₀` after every `c ∈ I` has reached position `0`.
  let finI : Finset C := Finset.univ.filter (· ∈ I)
  have hD : ∃ j ≥ i₀, ∀ t ≥ j, prefixColors (π t) r = I ∧
      rightmostPos (π t) (G.color (θ t)) ≤ r := by
    let hitTime : C → ℕ := fun c ↦
      if hc : c ∈ I then Classical.choose (hB c hc) + 1 else i₀
    let j : ℕ := max i₀ (finI.sup hitTime)
    refine ⟨j, le_max_left _ _, fun t ht ↦ ?_⟩
    have hlt_all : ∀ x ∈ I, ∀ y ∉ I, ((π t).symm x).val < ((π t).symm y).val := by
      intro x hxI y hyI
      have htx : hitTime x ≤ t :=
        (Finset.le_sup (f := hitTime) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxI⟩)).trans
          ((le_max_right i₀ _).trans ht)
      have hmov : MovedAfter t x := by
        refine ⟨Classical.choose (hB x hxI), (Classical.choose_spec (hB x hxI)).1, ?_,
          (Classical.choose_spec (hB x hxI)).2⟩
        simp only [hitTime, hxI, ↓reduceDIte] at htx
        omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_left i₀ _).trans ht)
      exact hC d x y hxI hyI hmov
    have hpref : prefixColors (π t) r = I := by
      have hsub : Finset.univ.filter (fun c ↦ c ∈ prefixColors (π t) r) ⊆ finI := by
        intro y hy
        have hylt : ((π t).symm y).val < r := (Finset.mem_filter.mp hy).2
        by_contra hy_not
        have hyI : y ∉ I := fun h ↦ hy_not (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
        have hIsub : finI ⊆ (Finset.univ.filter (fun c ↦ c ∈ prefixColors (π t) r)).erase y := by
          intro x hx
          have hxI : x ∈ I := (Finset.mem_filter.mp hx).2
          have hxy : x ≠ y := fun heq ↦ hyI (heq ▸ hxI)
          refine Finset.mem_erase.mpr ⟨hxy, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩⟩
          exact (hlt_all x hxI y hyI).trans hylt
        have hcard_pref : (Finset.univ.filter (fun c ↦ c ∈ prefixColors (π t) r)).card = r := by
          have hr_le : r ≤ Fintype.card C := by
            have := Finset.card_filter_le (Finset.univ : Finset C) (· ∈ I)
            simpa [r] using this
          have hbij : (Finset.univ.filter (fun c ↦ c ∈ prefixColors (π t) r)) =
              (Finset.univ.filter (fun i : Fin (Fintype.card C) ↦ i.val < r)).image (π t) := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              mem_prefixColors_iff]
            constructor
            · intro hlt
              exact ⟨(π t).symm c, hlt, Equiv.apply_symm_apply _ _⟩
            · rintro ⟨i, hi, rfl⟩
              simpa using hi
          rw [hbij, Finset.card_image_of_injective _ (π t).injective]
          have hfin : (Finset.univ.filter (fun i : Fin (Fintype.card C) ↦ i.val < r)).card =
              (Finset.range r).card := by
            refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
            · intro i hi
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            · intro i₁ _ i₂ _ h
              exact Fin.ext h
            · intro k hk
              have hkr : k < r := Finset.mem_range.mp hk
              exact ⟨⟨k, lt_of_lt_of_le hkr hr_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
          rw [hfin, Finset.card_range]
        have hle := Finset.card_le_card hIsub
        rw [Finset.card_erase_of_mem hy, hcard_pref] at hle
        have hr_pos : 1 ≤ r := by
          have hpos : 0 < (Finset.univ.filter (fun c ↦ c ∈ prefixColors (π t) r)).card :=
            Finset.card_pos.mpr ⟨y, hy⟩
          omega
        change r ≤ r - 1 at hle
        omega
      have hcard_pref : (Finset.univ.filter (fun c ↦ c ∈ prefixColors (π t) r)).card = r := by
        have hr_le : r ≤ Fintype.card C := by
          have := Finset.card_filter_le (Finset.univ : Finset C) (· ∈ I)
          simpa [r] using this
        have hbij : (Finset.univ.filter (fun c ↦ c ∈ prefixColors (π t) r)) =
            (Finset.univ.filter (fun i : Fin (Fintype.card C) ↦ i.val < r)).image (π t) := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            mem_prefixColors_iff]
          constructor
          · intro hlt
            exact ⟨(π t).symm c, hlt, Equiv.apply_symm_apply _ _⟩
          · rintro ⟨i, hi, rfl⟩
            simpa using hi
        rw [hbij, Finset.card_image_of_injective _ (π t).injective]
        have hfin : (Finset.univ.filter (fun i : Fin (Fintype.card C) ↦ i.val < r)).card =
            (Finset.range r).card := by
          refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h
            exact Fin.ext h
          · intro k hk
            have hkr : k < r := Finset.mem_range.mp hk
            exact ⟨⟨k, lt_of_lt_of_le hkr hr_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkr⟩, rfl⟩
        rw [hfin, Finset.card_range]
      have heq_fin : Finset.univ.filter (fun c ↦ c ∈ prefixColors (π t) r) = finI :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_pref])
      ext c
      have hmem : c ∈ Finset.univ.filter (fun c ↦ c ∈ prefixColors (π t) r) ↔ c ∈ finI := by
        rw [heq_fin]
      simpa [finI] using hmem
    refine ⟨hpref, (rightmostPos_le_iff (π t) (G.color (θ t)) r).mpr fun c hc ↦ ?_⟩
    have hcI : c ∈ I := hi₀ t ((le_max_left i₀ _).trans ht) c hc
    rw [← hpref] at hcI
    exact hcI
  obtain ⟨j, hj_ge, hj_spec⟩ := hD
  -- Step E: `rightmostPos (π t) (G.color (θ t)) = r` occurs infinitely often.
  have hE : ∃ᶠ t in atTop, rightmostPos (π t) (G.color (θ t)) = r := by
    rw [Filter.frequently_atTop]
    intro N
    let j₁ := max j N
    by_cases hr0 : r = 0
    · refine ⟨j₁, le_max_right j N, ?_⟩
      have hle := (hj_spec j₁ (le_max_left j N)).2
      omega
    · by_contra hno
      push Not at hno
      have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hr_le : r ≤ Fintype.card C := by
        have := Finset.card_filter_le (Finset.univ : Finset C) (· ∈ I)
        simpa [r] using this
      let idx : Fin (Fintype.card C) := ⟨r - 1, by omega⟩
      let z : C := π j₁ idx
      have hzI : z ∈ I := by
        rw [← (hj_spec j₁ (le_max_left j N)).1]
        change ((π j₁).symm (π j₁ idx)).val < r
        simp only [Equiv.symm_apply_apply, idx]
        omega
      have hz_fixed : ∀ d, ((π (j₁ + d)).symm z).val = r - 1 := by
        intro d
        induction d with
        | zero =>
          simp only [add_zero, z, Equiv.symm_apply_apply, idx]
        | succ d ih =>
          have hlt_r : rightmostPos (π (j₁ + d)) (G.color (θ (j₁ + d))) < r := by
            have hle := (hj_spec (j₁ + d) (by omega)).2
            have hne := hno (j₁ + d) (by omega)
            omega
          cases hp : rightmostPos (π (j₁ + d)) (G.color (θ (j₁ + d))) with
          | zero =>
            have hemp := (rightmostPos_eq_zero_iff _ _).mp hp
            change ((larUpdate (π (j₁ + d)) (G.color (θ (j₁ + d)))).symm z).val = r - 1
            rw [hemp, larUpdate_empty]
            exact ih
          | succ q =>
            have hq_lt : q < r - 1 := by omega
            have hupd := larUpdate_symm_val_of_succ hp z
            change ((π (j₁ + d + 1)).symm z).val = _ at hupd
            have hadd : j₁ + (d + 1) = j₁ + d + 1 := by omega
            rw [hadd, hupd, ih]
            split_ifs <;> omega
      have hzFreq : ∃ᶠ t in atTop, z ∈ G.color (θ t) :=
        (EmersonLeiGame.mem_infColors_iff G θ z).mp hzI
      obtain ⟨t₂, ht₂, hz₂⟩ := Filter.frequently_atTop.mp hzFreq j₁
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht₂
      have hlt_r : rightmostPos (π (j₁ + d)) (G.color (θ (j₁ + d))) < r := by
        have hle := (hj_spec (j₁ + d) (by omega)).2
        have hne := hno (j₁ + d) (by omega)
        omega
      have hpos_lt :=
        (rightmostPos_le_iff (π (j₁ + d)) (G.color (θ (j₁ + d))) (r - 1)).mp (by omega) z hz₂
      rw [hz_fixed d] at hpos_lt
      omega
  -- Step F: The unique max infinitely recurring priority is `2 * r` if `I ⊨ φ`, else `2 * r + 1`.
  let pStar : ℕ := if G.formula.eval (· ∈ I) then 2 * r else 2 * r + 1
  have hle_pStar : ∀ t ≥ j, (larParityGame G).prio (liftPlay G θ π₀ t) ≤ pStar := by
    intro t ht
    change (larParityGame G).prio (θ t, π t) ≤ pStar
    have ⟨hpref, hpos_le⟩ := hj_spec t ht
    rcases lt_or_eq_of_le hpos_le with hlt | heq
    · by_cases hev : G.formula.eval (· ∈ prefixColors (π t) (rightmostPos (π t) (G.color (θ t))))
      · rw [larParityGame_prio_of_eval G (θ t) (π t) hev]
        dsimp only [pStar]; split_ifs <;> omega
      · rw [larParityGame_prio_of_not_eval G (θ t) (π t) hev]
        dsimp only [pStar]; split_ifs <;> omega
    · by_cases hev : G.formula.eval (· ∈ I)
      · have hev' :
            G.formula.eval (· ∈ prefixColors (π t) (rightmostPos (π t) (G.color (θ t)))) := by
          rwa [heq, hpref]
        rw [larParityGame_prio_of_eval G (θ t) (π t) hev', heq]
        simp only [pStar, hev, ↓reduceIte, le_rfl]
      · have hev' :
            ¬ G.formula.eval (· ∈ prefixColors (π t) (rightmostPos (π t) (G.color (θ t)))) := by
          rwa [heq, hpref]
        rw [larParityGame_prio_of_not_eval G (θ t) (π t) hev', heq]
        simp only [pStar, hev, ↓reduceIte, le_rfl]
  have hfreq_pStar : ∃ᶠ t in atTop, (larParityGame G).prio (liftPlay G θ π₀ t) = pStar := by
    rw [Filter.frequently_atTop] at hE ⊢
    intro N
    obtain ⟨t, ht, hreq⟩ := hE (max j N)
    refine ⟨t, (le_max_right j N).trans ht, ?_⟩
    change (larParityGame G).prio (θ t, π t) = pStar
    have hpref := (hj_spec t ((le_max_left j N).trans ht)).1
    by_cases hev : G.formula.eval (· ∈ I)
    · have hev' :
          G.formula.eval (· ∈ prefixColors (π t) (rightmostPos (π t) (G.color (θ t)))) := by
        rwa [hreq, hpref]
      rw [larParityGame_prio_of_eval G (θ t) (π t) hev', hreq]
      simp only [pStar, hev, ↓reduceIte]
    · have hev' :
          ¬ G.formula.eval (· ∈ prefixColors (π t) (rightmostPos (π t) (G.color (θ t)))) := by
        rwa [hreq, hpref]
      rw [larParityGame_prio_of_not_eval G (θ t) (π t) hev', hreq]
      simp only [pStar, hev, ↓reduceIte]
  have hmax_pStar : ∀ q, pStar < q →
      ¬ ∃ᶠ t in atTop, (larParityGame G).prio (liftPlay G θ π₀ t) = q := by
    intro q hq hfq
    obtain ⟨t, ht, htq⟩ := Filter.frequently_atTop.mp hfq j
    have hle := hle_pStar t ht
    omega
  rw [ParityGame.objective_iff, EmersonLeiGame.objective_iff]
  constructor
  · rintro ⟨p, hp_ev, hp_inf, hp_max⟩
    have hpeq : p = pStar := by
      rcases lt_trichotomy p pStar with hlt | heq | hgt
      · exact absurd hfreq_pStar (hp_max pStar hlt)
      · exact heq
      · exact absurd hp_inf (hmax_pStar p hgt)
    subst hpeq
    dsimp only [pStar] at hp_ev
    by_contra hnot
    change ¬ G.formula.eval (· ∈ I) at hnot
    simp only [hnot, ↓reduceIte] at hp_ev
    obtain ⟨a, ha⟩ := hp_ev
    omega
  · intro heval
    change G.formula.eval (· ∈ I) at heval
    have hpStar_ev : Even pStar := by
      dsimp only [pStar]
      simp only [heval, ↓reduceIte]
      exact ⟨r, by omega⟩
    exact ⟨pStar, hpStar_ev, hfreq_pStar, hmax_pStar⟩

/-! ### Lemma 4 (`lem:LAR`, `main.tex:830-905`), Determinacy, and `|C|!`-Memory Strategies -/

/-- Lift a finite vertex history `hist : List V` along LAR updates starting from `π₀`, returning
both the lifted history in `V × LARPerm C` and the resulting current permutation. -/
private noncomputable def liftHistPair (G : EmersonLeiGame V C) :
    LARPerm C → List V → List (V × LARPerm C) × LARPerm C
  | π, [] => ([], π)
  | π, u :: rest =>
    let res := liftHistPair G (larUpdate π (G.color u)) rest
    ((u, π) :: res.1, res.2)

private theorem liftHistPair_append_singleton (G : EmersonLeiGame V C) (π : LARPerm C)
    (l : List V) (u : V) :
    liftHistPair G π (l ++ [u]) =
      ((liftHistPair G π l).1 ++ [(u, (liftHistPair G π l).2)],
        larUpdate (liftHistPair G π l).2 (G.color u)) := by
  induction l generalizing π with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, liftHistPair]
    rw [ih (larUpdate π (G.color a))]

private theorem liftHistPair_take (G : EmersonLeiGame V C) (θ : ωSequence V) (π₀ : LARPerm C)
    (t : ℕ) :
    liftHistPair G π₀ (θ.take t) = ((liftPlay G θ π₀).take t, larTrace G θ π₀ t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [omegaSequence_take_succ, omegaSequence_take_succ, liftHistPair_append_singleton, ih]
    rfl

private theorem map_fst_take (τ : ωSequence (V × LARPerm C)) (n : ℕ) :
    (τ.take n).map Prod.fst = (ωSequence.mk (fun t ↦ (τ t).1)).take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [omegaSequence_take_succ, omegaSequence_take_succ, List.map_append, List.map_singleton, ih]
    rfl

/-- General player-symmetric winning-region correspondence between `G` and `larParityGame G` for
any objective `obj` preserved by `liftPlay`. -/
private theorem mem_arena_winningRegion_iff_lar (G : EmersonLeiGame V C) (p : Player)
    (obj : ωSequence V → Prop) (objP : ωSequence (V × LARPerm C) → Prop)
    (π₀ : LARPerm C) (hobj : ∀ θ, objP (liftPlay G θ π₀) ↔ obj θ) (v₀ : V) :
    v₀ ∈ G.arena.winningRegion p obj ↔ (v₀, π₀) ∈ (larParityGame G).arena.winningRegion p objP := by
  rw [Arena.mem_winningRegion_iff, Arena.mem_winningRegion_iff]
  constructor
  · rintro ⟨σ, hwin⟩
    rw [Arena.isWinningStrategy_iff, Arena.isValidFrom_iff] at hwin
    let ρ : List (V × LARPerm C) → (V × LARPerm C) → (V × LARPerm C) :=
      fun hist q ↦ (σ (hist.map Prod.fst) q.1, larUpdate q.2 (G.color q.1))
    refine ⟨ρ, Arena.isWinningStrategy_iff.mpr ⟨?_, ?_⟩⟩
    · rw [Arena.isValidFrom_iff]
      intro hist q hpref hown
      have hproj : G.arena.CompatiblePrefix p σ v₀ (hist.map Prod.fst) q.1 := by
        clear hown
        induction hpref with
        | start => exact Arena.CompatiblePrefix.start
        | @step h' a b _ he hc ih =>
          rw [List.map_append, List.map_singleton]
          refine Arena.CompatiblePrefix.step ih he.1 fun hown_a ↦ ?_
          have hc' := hc hown_a
          exact congrArg Prod.fst hc'
      exact ⟨hwin.1 (hist.map Prod.fst) q.1 hproj hown, rfl⟩
    · intro τ hplay h0 hcomp
      obtain ⟨hplay_θ, hτ_eq⟩ := eq_liftPlay_of_isPlay G hplay
      let θ : ωSequence V := fun t ↦ (τ t).1
      have hθ0 : θ 0 = v₀ := congrArg Prod.fst h0
      have hτ0 : (τ 0).2 = π₀ := congrArg Prod.snd h0
      have hτ_lift : τ = liftPlay G θ π₀ := hτ0 ▸ hτ_eq
      rw [hτ_lift, hobj θ]
      refine hwin.2 θ hplay_θ hθ0 (Arena.isCompatible_iff.mpr fun n hown ↦ ?_)
      rw [Arena.isCompatible_iff] at hcomp
      have hc := hcomp n hown
      have h1 := congrArg Prod.fst hc
      have hmap : (τ.take n).map Prod.fst = θ.take n := map_fst_take τ n
      dsimp only [ρ] at h1
      rw [hmap] at h1
      exact h1
  · rintro ⟨ρ, hwin⟩
    rw [Arena.isWinningStrategy_iff, Arena.isValidFrom_iff] at hwin
    let σ : List V → V → V := fun hist u ↦
      let l := liftHistPair G π₀ hist
      (ρ l.1 (u, l.2)).1
    refine ⟨σ, Arena.isWinningStrategy_iff.mpr ⟨?_, ?_⟩⟩
    · rw [Arena.isValidFrom_iff]
      intro hist u hpref hown
      have hlift : (larParityGame G).arena.CompatiblePrefix p ρ (v₀, π₀)
          (liftHistPair G π₀ hist).1 (u, (liftHistPair G π₀ hist).2) := by
        clear hown
        induction hpref with
        | start => exact Arena.CompatiblePrefix.start
        | @step h' a b _ he hc ih =>
          rw [liftHistPair_append_singleton]
          refine Arena.CompatiblePrefix.step ih ⟨he, rfl⟩ fun hown_a ↦ ?_
          have hvalid := hwin.1 (liftHistPair G π₀ h').1 (a, (liftHistPair G π₀ h').2) ih hown_a
          exact Prod.ext (hc hown_a) hvalid.2.symm
      exact (hwin.1 _ _ hlift hown).1
    · intro θ hplay h0 hcomp
      rw [← hobj θ]
      refine hwin.2 (liftPlay G θ π₀) (isPlay_liftPlay G hplay π₀)
        (Prod.ext h0 rfl) (Arena.isCompatible_iff.mpr fun n hown ↦ ?_)
      rw [Arena.isCompatible_iff] at hcomp
      have hpref_θ : G.arena.CompatiblePrefix p σ v₀ (θ.take n) (θ n) := by
        clear hown
        induction n with
        | zero =>
          change G.arena.CompatiblePrefix p σ v₀ [] (θ 0)
          rw [h0]
          exact Arena.CompatiblePrefix.start
        | succ m ih =>
          rw [omegaSequence_take_succ]
          exact Arena.CompatiblePrefix.step ih (Arena.isPlay_iff.mp hplay m)
            (fun hm ↦ hcomp m hm)
      have hlift : (larParityGame G).arena.CompatiblePrefix p ρ (v₀, π₀)
          ((liftPlay G θ π₀).take n) (liftPlay G θ π₀ n) := by
        have haux : ∀ hist u, G.arena.CompatiblePrefix p σ v₀ hist u →
            (larParityGame G).arena.CompatiblePrefix p ρ (v₀, π₀)
              (liftHistPair G π₀ hist).1 (u, (liftHistPair G π₀ hist).2) := by
          intro hist u hp
          induction hp with
          | start => exact Arena.CompatiblePrefix.start
          | @step h' a b _ he hc ih =>
            rw [liftHistPair_append_singleton]
            refine Arena.CompatiblePrefix.step ih ⟨he, rfl⟩ fun hown_a ↦ ?_
            have hval := hwin.1 (liftHistPair G π₀ h').1 (a, (liftHistPair G π₀ h').2) ih hown_a
            exact Prod.ext (hc hown_a) hval.2.symm
        have h1 := haux _ _ hpref_θ
        rwa [liftHistPair_take] at h1
      have hvalid := hwin.1 _ _ hlift hown
      have hc := hcomp n hown
      apply Prod.ext
      · change θ (n + 1) = (ρ ((liftPlay G θ π₀).take n) (θ n, larTrace G θ π₀ n)).1
        simpa only [σ, liftHistPair_take] using hc
      · exact hvalid.2.symm

/-- **Lemma 4 (`lem:LAR`, `main.tex:830-833`)**: For any Emerson-Lei game `G` with finite color set
`C`, any node `v : V`, and any initial permutation `π₀ : LARPerm C`,
`v ∈ Win_G ↔ (v, π₀) ∈ Win_{P(G)}`. -/
theorem mem_winningRegion_iff_lar (G : EmersonLeiGame V C) (v : V) (π₀ : LARPerm C) :
    v ∈ G.winningRegion ↔ (v, π₀) ∈ (larParityGame G).winningRegion := by
  rw [EmersonLeiGame.mem_winningRegion_iff, ParityGame.mem_winningRegion_iff]
  exact mem_arena_winningRegion_iff_lar G .exists G.objective (larParityGame G).objective π₀
    (fun θ ↦ lar_play_parity_iff_el G θ π₀) v

/-- Dual of Lemma 4 for player `∀`: `v ∈ Win_∀(G) ↔ (v, π₀) ∈ Win_∀(P(G))`. -/
theorem mem_winningRegionForall_iff_lar (G : EmersonLeiGame V C) (v : V) (π₀ : LARPerm C) :
    v ∈ G.winningRegionForall ↔ (v, π₀) ∈ (larParityGame G).winningRegionForall := by
  rw [EmersonLeiGame.mem_winningRegionForall_iff, ParityGame.mem_winningRegionForall_iff]
  exact mem_arena_winningRegion_iff_lar G .forall (fun θ ↦ ¬ G.objective θ)
    (fun τ ↦ ¬ (larParityGame G).objective τ) π₀
    (fun θ ↦ not_congr (lar_play_parity_iff_el G θ π₀)) v

/-- **Finite-memory (`|C|!`) uniform winning strategy for serial Emerson-Lei games
(`main.tex:507, 847`)**: player `∃` has a single uniform `LARPerm C`-memory strategy winning from
every node in `G.winningRegion`. -/
theorem exists_memory_winningStrategy_emersonLei (G : EmersonLeiGame V C)
    (hser : G.arena.IsSerial) (π₀ : LARPerm C) :
    ∃ σ : MemoryStrategy G.arena .exists (LARPerm C),
      ∀ v ∈ G.winningRegion, G.arena.IsWinningStrategy .exists G.objective σ.toStrategy v := by
  classical
  obtain ⟨s, hs_win⟩ :=
    exists_uniform_positional_winningStrategy (larParityGame G) (larParityGame_prio_le G)
  have hser' : ∀ u : V, ∃ w : V, G.arena.edge u w := Arena.isSerial_iff.mp hser
  let σ : MemoryStrategy G.arena .exists (LARPerm C) := {
    init := π₀
    update := fun π u _ ↦ larUpdate π (G.color u)
    move := fun u π ↦
      if G.arena.edge u (s (u, π)).1 ∧ (s (u, π)).2 = larUpdate π (G.color u) then
        (s (u, π)).1
      else Classical.choose (hser' u)
    move_edge := fun u π _ ↦ by
      split_ifs with h
      · exact h.1
      · exact Classical.choose_spec (hser' u)
  }
  refine ⟨σ, fun v hv ↦ ?_⟩
  have hvP : (v, π₀) ∈ (larParityGame G).winningRegion := (mem_winningRegion_iff_lar G v π₀).mp hv
  have hwinP := hs_win (v, π₀) hvP
  rw [Arena.isPositionalWinning_iff, Arena.isWinningStrategy_iff, Arena.isValidFrom_iff] at hwinP
  rw [Arena.isWinningStrategy_iff]
  refine ⟨σ.isValidFrom_toStrategy v, fun θ hplay h0 hcomp ↦ ?_⟩
  rw [← lar_play_parity_iff_el G θ π₀]
  have hupd_eq : ∀ n, σ.updatePlay π₀ (θ.take n) (θ n) = larTrace G θ π₀ n := by
    intro n
    induction n with
    | zero =>
      change σ.updatePlay π₀ [] (θ 0) = π₀
      exact MemoryStrategy.updatePlay_nil σ π₀ (θ 0)
    | succ m ih =>
      rw [omegaSequence_take_succ, MemoryStrategy.updatePlay_append_singleton, ih]
      rfl
  rw [Arena.isCompatible_iff] at hcomp
  have hpref_and_step : ∀ n,
      (larParityGame G).arena.CompatiblePrefix .exists (Arena.positionalToStrategy s) (v, π₀)
        ((liftPlay G θ π₀).take n) (liftPlay G θ π₀ n) := by
    intro n
    induction n with
    | zero =>
      change (larParityGame G).arena.CompatiblePrefix .exists (Arena.positionalToStrategy s)
        (v, π₀) [] (θ 0, π₀)
      rw [h0]
      exact Arena.CompatiblePrefix.start
    | succ m ih =>
      rw [omegaSequence_take_succ]
      refine Arena.CompatiblePrefix.step ih (Arena.isPlay_iff.mp (isPlay_liftPlay G hplay π₀) m) ?_
      intro hown
      have hvalid := hwinP.1 _ _ ih hown
      rw [Arena.positionalToStrategy_apply, larParityGame_edge_iff] at hvalid
      have hvalid' : G.arena.edge (θ m) (s (liftPlay G θ π₀ m)).1 ∧
          (s (liftPlay G θ π₀ m)).2 = larUpdate (larTrace G θ π₀ m) (G.color (θ m)) := hvalid
      have hc := hcomp m hown
      rw [MemoryStrategy.toStrategy_apply] at hc
      have hupd_m : σ.updatePlay σ.init (θ.take m) (θ m) = larTrace G θ π₀ m := hupd_eq m
      rw [hupd_m] at hc
      have hmove : σ.move (θ m) (larTrace G θ π₀ m) = (s (liftPlay G θ π₀ m)).1 := by
        change (if G.arena.edge (θ m) (s (liftPlay G θ π₀ m)).1 ∧
            (s (liftPlay G θ π₀ m)).2 = larUpdate (larTrace G θ π₀ m) (G.color (θ m)) then
          (s (liftPlay G θ π₀ m)).1 else Classical.choose (hser' (θ m))) = _
        simp only [hvalid', and_self, ↓reduceIte]
      rw [Arena.positionalToStrategy_apply]
      exact Prod.ext (hc.trans hmove) hvalid'.2.symm
  refine hwinP.2 (liftPlay G θ π₀) (isPlay_liftPlay G hplay π₀) (Prod.ext h0 rfl)
    (Arena.isCompatible_iff.mpr fun n hown ↦ ?_)
  have hvalid := hwinP.1 _ _ (hpref_and_step n) hown
  rw [Arena.positionalToStrategy_apply, larParityGame_edge_iff] at hvalid
  have hvalid' : G.arena.edge (θ n) (s (liftPlay G θ π₀ n)).1 ∧
      (s (liftPlay G θ π₀ n)).2 = larUpdate (larTrace G θ π₀ n) (G.color (θ n)) := hvalid
  have hc := hcomp n hown
  rw [MemoryStrategy.toStrategy_apply] at hc
  have hupd_n : σ.updatePlay σ.init (θ.take n) (θ n) = larTrace G θ π₀ n := hupd_eq n
  rw [hupd_n] at hc
  have hmove : σ.move (θ n) (larTrace G θ π₀ n) = (s (liftPlay G θ π₀ n)).1 := by
    change (if G.arena.edge (θ n) (s (liftPlay G θ π₀ n)).1 ∧
        (s (liftPlay G θ π₀ n)).2 = larUpdate (larTrace G θ π₀ n) (G.color (θ n)) then
      (s (liftPlay G θ π₀ n)).1 else Classical.choose (hser' (θ n))) = _
    simp only [hvalid', and_self, ↓reduceIte]
  rw [Arena.positionalToStrategy_apply]
  exact Prod.ext (hc.trans hmove) hvalid'.2.symm

/-! ### Lemma 5 (`main.tex:907-915`): DAG Preservation, Counterexample, and Repairs -/

/-- **Unconditional DAG preservation (`main.tex:912-915`)**: if `W` is a DAG in `G`, then
`W ×ˢ Set.univ` (`W × Π(C)`) is a DAG in `larParityGame G`. -/
theorem isDAG_larParityGame (G : EmersonLeiGame V C) {W : Set V} (hW : IsDAG G.arena W) :
    IsDAG (larParityGame G).arena (W ×ˢ (Set.univ : Set (LARPerm C))) := by
  rw [isDAG_iff] at hW ⊢
  rintro ⟨w, π⟩ ⟨hwW, _⟩ hcyc
  have hproj : ∀ {p q : V × LARPerm C},
      Relation.TransGen (dagEdge (larParityGame G).arena (W ×ˢ Set.univ)) p q →
      Relation.TransGen (dagEdge G.arena W) p.1 q.1 := by
    intro p q hpq
    induction hpq with
    | single h =>
      rw [dagEdge_iff] at h
      exact Relation.TransGen.single ((dagEdge_iff _ _ _ _).mpr ⟨h.1.1, h.2.1.1, h.2.2.1⟩)
    | tail _ h ih =>
      rw [dagEdge_iff] at h
      exact Relation.TransGen.tail ih ((dagEdge_iff _ _ _ _).mpr ⟨h.1.1, h.2.1.1, h.2.2.1⟩)
  exact hW w hwW (hproj hcyc)

/-- Explicit 2-node, 2-color serial Emerson-Lei game witnessing that the literal statement of
Lemma 5 (`main.tex:907-911`) fails for `IsPositionalDAG`: `false ∈ V_∀` has color `{false}` and
edges `false ↔ true`, with `W = {true}` (`true ∈ V_∃`). -/
def larCounterexampleGame : EmersonLeiGame Bool Bool where
  arena := {
    owner := fun b ↦ if b then .exists else .forall
    edge := fun a b ↦ a ≠ b
  }
  color := fun b ↦ if b then ∅ else {false}
  formula := Proposition.atom false

theorem larCounterexampleGame_edge_iff (a b : Bool) :
    larCounterexampleGame.arena.edge a b ↔ a ≠ b := Iff.rfl

theorem larCounterexampleGame_color (b : Bool) :
    larCounterexampleGame.color b = if b then ∅ else {false} := by rfl

theorem larCounterexampleGame_formula :
    larCounterexampleGame.formula = Proposition.atom false := by rfl

theorem larCounterexampleGame_isSerial : larCounterexampleGame.arena.IsSerial := by
  rw [Arena.isSerial_iff]
  intro b
  refine ⟨!b, ?_⟩
  change b ≠ !b
  cases b <;> decide

/-- **Refutation of the literal statement of Lemma 5 (`main.tex:907-911`)**:
`W = {true}` is a positional DAG in the serial 2-node, 2-color Emerson-Lei game
`larCounterexampleGame`, yet `W ×ˢ Set.univ` is NOT a positional DAG in
`larParityGame larCounterexampleGame` (both `(false, π₁)` and `(false, π₂)` collapse to the same
updated permutation upon entering `true`, violating uniqueness and existence). -/
theorem lar_positional_dag_counterexample :
    larCounterexampleGame.arena.IsSerial ∧
    IsPositionalDAG larCounterexampleGame.arena ({true} : Set Bool) ∧
    ¬ IsPositionalDAG (larParityGame larCounterexampleGame).arena
        (({true} : Set Bool) ×ˢ (Set.univ : Set (LARPerm Bool))) := by
  refine ⟨larCounterexampleGame_isSerial, ?_, ?_⟩
  · rw [isPositionalDAG_iff, isDAG_iff]
    refine ⟨?_, ?_⟩
    · intro w hw hcyc
      obtain rfl : w = true := hw
      cases hcyc with
      | single h =>
        rw [dagEdge_iff] at h
        exact h.2.2 rfl
      | tail _ h =>
        rw [dagEdge_iff] at h
        obtain rfl : _ = true := h.1
        exact h.2.2 rfl
    · intro w hw _
      obtain rfl : w = true := hw
      refine ⟨false, ?_, ?_⟩
      · dsimp only
        rw [reachableViaDAG_iff]
        refine ⟨by simp, rfl, true, rfl, ?_, Relation.ReflTransGen.refl⟩
        change false ≠ true
        decide
      · intro v hv
        rw [reachableViaDAG_iff] at hv
        cases v with
        | false => rfl
        | true => exact False.elim (hv.1 rfl)
  · intro hpos
    rw [isPositionalDAG_iff] at hpos
    have hnot_inj :
        ¬ Function.Injective (fun π : LARPerm Bool ↦ larUpdate π ({false} : Set Bool)) := by
      rw [larUpdate_injective_iff]
      rintro (hemp | huniv)
      · have : false ∈ (∅ : Set Bool) := hemp ▸ Set.mem_singleton false
        exact this
      · have : true ∈ ({false} : Set Bool) := huniv ▸ Set.mem_univ true
        cases this
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨π₁, π₂, heq_upd, hne⟩ := hnot_inj
    let πT : LARPerm Bool := larUpdate π₁ ({false} : Set Bool)
    have hreach1 : ReachableViaDAG (larParityGame larCounterexampleGame).arena
        (({true} : Set Bool) ×ˢ Set.univ) (false, π₁) (true, πT) := by
      rw [reachableViaDAG_iff]
      refine ⟨by simp, ⟨rfl, trivial⟩, (true, πT), ⟨rfl, trivial⟩,
        ?_, Relation.ReflTransGen.refl⟩
      rw [larParityGame_edge_iff]
      refine ⟨?_, rfl⟩
      change false ≠ true
      decide
    have hreach2 : ReachableViaDAG (larParityGame larCounterexampleGame).arena
        (({true} : Set Bool) ×ˢ Set.univ) (false, π₂) (true, πT) := by
      rw [reachableViaDAG_iff]
      refine ⟨by simp, ⟨rfl, trivial⟩, (true, πT), ⟨rfl, trivial⟩,
        ?_, Relation.ReflTransGen.refl⟩
      rw [larParityGame_edge_iff]
      refine ⟨?_, heq_upd⟩
      change false ≠ true
      decide
    obtain ⟨q, _, huniq⟩ := hpos.2 (true, πT) ⟨rfl, trivial⟩ rfl
    have hq1 : (false, π₁) = q := huniq (false, π₁) hreach1
    have hq2 : (false, π₂) = q := huniq (false, π₂) hreach2
    exact hne (congrArg Prod.snd (hq1.trans hq2.symm))

/-- **Sharp repair of Lemma 5**: if `W` is a positional DAG in `G` and every node with an edge
into `W` carries the empty color set (`G.color u = ∅`), then `W ×ˢ Set.univ` is a positional DAG
in `larParityGame G` (nodes exiting `W` may still carry arbitrary color sets). -/
theorem isPositionalDAG_larParityGame (G : EmersonLeiGame V C) {W : Set V}
    (hW : IsPositionalDAG G.arena W)
    (hcolor : ∀ u : V, (∃ w ∈ W, G.arena.edge u w) → G.color u = ∅) :
    IsPositionalDAG (larParityGame G).arena (W ×ˢ (Set.univ : Set (LARPerm C))) := by
  rw [isPositionalDAG_iff] at hW ⊢
  refine ⟨isDAG_larParityGame G hW.1, ?_⟩
  rintro ⟨w, πw⟩ ⟨hwW, _⟩ hown
  obtain ⟨v, hv_reach, hv_uniq⟩ := hW.2 w hwW hown
  have hchain_const : ∀ {a b : V × LARPerm C},
      Relation.ReflTransGen (dagEdge (larParityGame G).arena (W ×ˢ Set.univ)) a b →
      a.2 = b.2 ∧ Relation.ReflTransGen (dagEdge G.arena W) a.1 b.1 := by
    intro a b hab
    induction hab with
    | refl => exact ⟨rfl, Relation.ReflTransGen.refl⟩
    | @tail b c _ hbc ih =>
      rw [dagEdge_iff] at hbc
      have hc_empty : G.color b.1 = ∅ := hcolor b.1 ⟨c.1, hbc.2.1.1, hbc.2.2.1⟩
      have hπ : c.2 = b.2 := by
        have h1 := hbc.2.2.2
        rw [hc_empty, larUpdate_empty] at h1
        exact h1
      exact ⟨ih.1.trans hπ.symm,
        Relation.ReflTransGen.tail ih.2 ((dagEdge_iff _ _ _ _).mpr ⟨hbc.1.1, hbc.2.1.1, hbc.2.2.1⟩)⟩
  have hchain_lift : ∀ {a b : V} (π : LARPerm C),
      Relation.ReflTransGen (dagEdge G.arena W) a b →
      Relation.ReflTransGen (dagEdge (larParityGame G).arena (W ×ˢ Set.univ)) (a, π) (b, π) := by
    intro a b π hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      rw [dagEdge_iff] at hbc
      have hc_empty : G.color b = ∅ := hcolor b ⟨c, hbc.2.1, hbc.2.2⟩
      refine Relation.ReflTransGen.tail ih ((dagEdge_iff _ _ _ _).mpr
        ⟨⟨hbc.1, trivial⟩, ⟨hbc.2.1, trivial⟩, hbc.2.2, ?_⟩)
      rw [hc_empty, larUpdate_empty]
  refine ⟨(v, πw), ?_, ?_⟩
  · dsimp only
    rw [reachableViaDAG_iff] at hv_reach ⊢
    obtain ⟨hv_not, hw, u, huW, hvu, huw⟩ := hv_reach
    have hv_empty : G.color v = ∅ := hcolor v ⟨u, huW, hvu⟩
    refine ⟨fun h ↦ hv_not h.1, ⟨hw, trivial⟩, (u, πw), ⟨huW, trivial⟩,
      ⟨hvu, by rw [hv_empty, larUpdate_empty]⟩, hchain_lift πw huw⟩
  · rintro ⟨v', π'⟩ hv'
    rw [reachableViaDAG_iff] at hv'
    obtain ⟨hv'_not, _, ⟨u, πu⟩, ⟨huW, _⟩, ⟨hvu, hπu⟩, huw⟩ := hv'
    have ⟨hπu_eq, huw_proj⟩ := hchain_const huw
    have hv'_empty : G.color v' = ∅ := hcolor v' ⟨u, huW, hvu⟩
    rw [hv'_empty, larUpdate_empty] at hπu
    have hv'_reach : ReachableViaDAG G.arena W v' w :=
      (reachableViaDAG_iff _ _ _ _).mpr ⟨fun h ↦ hv'_not ⟨h, trivial⟩, hwW, u, huW, hvu, huw_proj⟩
    exact Prod.ext (hv_uniq v' hv'_reach) (hπu.symm.trans hπu_eq)

/-! ### Unconditional Accelerated Emerson-Lei Solving (`main.tex:780-783, 925-928`) -/

/-- **Unconditional accelerated Emerson-Lei game solving**: for ANY finite serial Emerson-Lei game
`G` with color set `C` and ANY DAG `W` (without requiring `IsPositionalDAG` or color restrictions),
shifting `larParityGame G` by `+2` yields a parity game `PG` with priorities in
`{1, ..., 2|C| + 4}` and DAG `W' = W ×ˢ Set.univ`, whose `parityGameDAGOracleSolver` computes
`G.winningRegion` on real nodes exactly within the Lemma 3 quasipolynomial query bound. -/
theorem emersonLei_accelerated_solving [Finite V] (G : EmersonLeiGame V C)
    (hser : G.arena.IsSerial) (W : Set V)
    [Fintype (RealNode (W ×ˢ (Set.univ : Set (LARPerm C))))]
    (hW : IsDAG G.arena W) :
    let PG := (larParityGame G).shiftPrio 2
    let W' := W ×ˢ (Set.univ : Set (LARPerm C))
    let k := 2 * Fintype.card C + 4
    IsDAG PG.arena W' ∧
    (∀ q, 1 ≤ PG.prio q ∧ PG.prio q ≤ k) ∧
    (parityGameDAGOracleSolver W' k).run (dagAttractor PG W' (2 * ((k + 1) / 2))) =
      { q : RealNode W' | q.val.1 ∈ G.winningRegion } ∧
    (1 ≤ Fintype.card (RealNode W') →
      ((parityGameDAGOracleSolver W' k).queries (dagAttractor PG W' (2 * ((k + 1) / 2))) : ℝ) ≤
        2 * (Fintype.card (RealNode W') : ℝ) ^ (Real.logb 2 (k : ℝ) + 3)) := by
  intro PG W' k
  have hdag' : IsDAG PG.arena W' := by
    rw [ParityGame.shiftPrio_arena]
    exact isDAG_larParityGame G hW
  have hser' : PG.arena.IsSerial := by
    rw [ParityGame.shiftPrio_arena]
    exact larParityGame_isSerial G hser
  have hprio : ∀ q, 1 ≤ PG.prio q ∧ PG.prio q ≤ k := fun q ↦ by
    have hle := larParityGame_prio_le G q
    simp only [PG, ParityGame.shiftPrio_prio, k]
    omega
  refine ⟨hdag', hprio, ?_, fun hm ↦ ?_⟩
  · rw [solveParityGameViaDAG_eq PG W' k hser' hdag' hprio]
    ext ⟨⟨v, π⟩, _⟩
    simp only [Set.mem_ofPred_eq, PG, ParityGame.winningRegion_shiftPrio_even _ ⟨1, rfl⟩]
    exact (mem_winningRegion_iff_lar G v π).symm
  · exact (solveParityGameViaDAG_queries_quasipoly PG W' k hm (by dsimp [k]; omega)).1

end LARGame

/-- **Determinacy of Emerson-Lei games with finite color sets (`main.tex:499`)**: every node
belongs to either player `∃`'s or player `∀`'s winning region (requiring only `[Finite C]`, on
arbitrary arenas). -/
theorem emersonLei_determined {V : Type u} {C : Type v} [Finite C] (G : EmersonLeiGame V C) :
    G.winningRegion ∪ G.winningRegionForall = Set.univ := by
  have : Fintype C := Fintype.ofFinite C
  let π₀ : LARPerm C := (Fintype.equivFin C).symm
  have hdet := parityGame_determined (larParityGame G) (larParityGame_prio_le G)
  ext v
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  have hv : (v, π₀) ∈ (larParityGame G).winningRegion ∪ (larParityGame G).winningRegionForall := by
    rw [hdet]
    trivial
  rcases hv with hE | hA
  · exact Or.inl ((mem_winningRegion_iff_lar G v π₀).mpr hE)
  · exact Or.inr ((mem_winningRegionForall_iff_lar G v π₀).mpr hA)

end Papers.arxiv_2404_13687
