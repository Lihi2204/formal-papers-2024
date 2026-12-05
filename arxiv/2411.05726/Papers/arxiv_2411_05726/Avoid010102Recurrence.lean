module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05726.Avoid010102Cases

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Case 2.3 Bijection and Lemma 10 Recurrence for `I(010, 102)`

Formalization of Case 2.3 and Lemma 10 (`lem010+102`) in Section 4.2 of Benjamin Testart,
*Generating trees growing on the left for pattern-avoiding inversion sequences*
(`arXiv:2411.05726`, DMTCS 27:1, 2025), proved under standard Lean axioms.

## Main declarations

- Case 2.3: `case23_three_le_sites`, `case23_empty_of_lt_three`, `case23Equiv`, `card_case23`.
- Support and summation identities: `bZerosCard_eq_zero_of_not_mem`,
  `bZerosCard_eq_sum_bCardTriple`, `bCard_eq_sum_bZerosCard`.
- Lemma 10 (`lem010+102`): `lem010_102`, `lem010_102_of_three_le`,
  `lem010_102_of_three_le_extended`.

## Source correspondence

Corresponds to `main.tex` (lines 408–420, 435–440, 449–451).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open Finset

private theorem card_filter_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  rw [← Fintype.card_coe]
  let e : {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ i.val < k} ≃ Fin k :=
    { toFun := fun i ↦ ⟨i.1.val, (Finset.mem_filter.mp i.2).2⟩
      invFun := fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  simpa using Fintype.card_congr e

private theorem card_filter_interval (n a k : ℕ) (hak : a + k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + k).card = k := by
  rw [← Fintype.card_coe]
  let e : {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < a + k} ≃
      Fin k :=
    { toFun := fun i ↦ ⟨i.1.val - a, by have := (Finset.mem_filter.mp i.2).2; omega⟩
      invFun := fun t ↦ ⟨⟨a + t.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩⟩
      left_inv := fun i ↦ Subtype.ext (Fin.ext (by
        have := (Finset.mem_filter.mp i.2).2; dsimp; omega))
      right_inv := fun t ↦ Fin.ext (by dsimp; omega) }
  simpa using Fintype.card_congr e

private theorem card_filter_le_orderIsoOfFin (S : Finset ℕ) (idx : Fin S.card) :
    (S.filter (· ≤ (S.orderIsoOfFin rfl idx).1)).card = idx.val + 1 := by
  let e := S.orderIsoOfFin rfl
  have heq : S.filter (· ≤ (e idx).1) =
      (Finset.univ.filter fun j : Fin S.card ↦ j ≤ idx).image fun j ↦ (e j).1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hle⟩
      refine ⟨e.symm ⟨x, hx⟩, ?_, by simp⟩
      rw [← e.le_iff_le]
      simpa using show (⟨x, hx⟩ : S) ≤ e idx from hle
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(e j).2, e.monotone hj⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ e.injective (Subtype.ext h))]
  have hIic : (Finset.univ.filter fun j : Fin S.card ↦ j ≤ idx) = Finset.Iic idx := by
    ext j; simp
  rw [hIic, Fin.card_Iic]

private theorem orderIsoOfFin_eq_of_card_filter_le (S : Finset ℕ) {a : ℕ} (ha : a ∈ S)
    {k : ℕ} (hk : k < S.card) (hcard : (S.filter (· ≤ a)).card = k + 1) :
    (S.orderIsoOfFin rfl ⟨k, hk⟩).1 = a := by
  let e := S.orderIsoOfFin rfl
  let idx := e.symm ⟨a, ha⟩
  have hc := card_filter_le_orderIsoOfFin S idx
  have he : (e idx).1 = a := by simp [idx]
  rw [he, hcard] at hc
  have hidx : idx = ⟨k, hk⟩ := Fin.ext (Nat.succ.inj hc.symm)
  rw [← hidx]
  exact he

private theorem orderIsoOfFin_sites_bounds {n' z s' s : ℕ} {τ : InversionSeq n'}
    (hτB : IsNonConstNoOne τ) (hzτ : (zeros τ).card = z - 1)
    (hsτ : (sites τ).card = s') (hs3 : 3 ≤ s) (hss' : s ≤ s') :
    let a := ((sites τ).orderIsoOfFin rfl ⟨s - 2, by omega⟩).1
    a ∈ sites τ ∧ z ≤ a ∧ a < n' ∧ ((sites τ).filter (· ≤ a)).card = s - 1 := by
  have hb := bounds_of_isNonConstNoOne hτB
  have hτA := ((isNonConstNoOne_iff τ).mp hτB).1
  have hn'1 : 1 ≤ n' := by omega
  let S := sites τ
  have hS_card : S.card = s' := hsτ
  let e := S.orderIsoOfFin rfl
  have hz_mem : z - 1 ∈ S := hzτ ▸ card_zeros_mem_sites hn'1 hτA
  have hn'_mem : n' ∈ S := length_mem_sites hn'1 hτA
  have hsub := sites_subset_Icc hn'1 hτA
  rw [hzτ] at hsub
  let i₀ := e.symm ⟨z - 1, hz_mem⟩
  let i₁ := e.symm ⟨n', hn'_mem⟩
  have hi₀_eq : i₀.val = 0 := by
    have h0 : z - 1 ≤ (e ⟨0, by omega⟩).1 := (Finset.mem_Icc.mp (hsub (e ⟨0, by omega⟩).2)).1
    have hle : i₀ ≤ ⟨0, by omega⟩ := by
      rw [← e.le_iff_le]
      simpa [i₀] using Subtype.mk_le_mk.mpr h0
    exact Nat.le_zero.mp hle
  have hi₁_eq : i₁.val = S.card - 1 := by
    have hlast : (e ⟨S.card - 1, by omega⟩).1 ≤ n' :=
      (Finset.mem_Icc.mp (hsub (e ⟨S.card - 1, by omega⟩).2)).2
    have hle : ⟨S.card - 1, by omega⟩ ≤ i₁ := by
      rw [← e.le_iff_le]
      change (e ⟨S.card - 1, by omega⟩).1 ≤ (e i₁).1
      simpa [i₁] using hlast
    have hlt := i₁.isLt
    change S.card - 1 ≤ i₁.val at hle
    omega
  let idx : Fin S.card := ⟨s - 2, by omega⟩
  have hlt1 : i₀ < idx := by change i₀.val < idx.val; dsimp [idx]; omega
  have hlt2 : idx < i₁ := by change idx.val < i₁.val; dsimp [idx]; omega
  have ha_gt : z - 1 < (e idx).1 :=
    Subtype.coe_lt_coe.mpr (by simpa [i₀] using e.strictMono hlt1)
  have ha_lt : (e idx).1 < n' :=
    Subtype.coe_lt_coe.mpr (by simpa [i₁] using e.strictMono hlt2)
  have hcard : (S.filter (· ≤ (e idx).1)).card = s - 1 := by
    rw [card_filter_le_orderIsoOfFin S idx]
    dsimp [idx]; omega
  change (e idx).1 ∈ S ∧ z ≤ (e idx).1 ∧ (e idx).1 < n' ∧ (S.filter (· ≤ (e idx).1)).card = s - 1
  exact ⟨(e idx).2, by omega, ha_lt, hcard⟩

/-! ### 1. Case 2.3 bijection and cardinality (`main.tex:435-440, 449`) -/

section Case23

private def shiftDown {n n' k a : ℕ} (hn'k : n' + k = n - 1) (han' : a < n')
    (c : Fin (n - 1)) (_hnot : ¬ (a ≤ c.val ∧ c.val < a + k)) : Fin n' :=
  if hlt : c.val < a then ⟨c.val, lt_trans hlt han'⟩
  else ⟨c.val - k, by omega⟩

private theorem shiftDown_lt {n n' k a : ℕ} (hn'k : n' + k = n - 1) (han' : a < n')
    (c : Fin (n - 1)) (_hnot : ¬ (a ≤ c.val ∧ c.val < a + k)) (hlt : c.val < a) :
    shiftDown hn'k han' c _hnot = ⟨c.val, lt_trans hlt han'⟩ :=
  dite_eq_left hlt

private theorem shiftDown_ge {n n' k a : ℕ} (hn'k : n' + k = n - 1) (han' : a < n')
    (c : Fin (n - 1)) (_hnot : ¬ (a ≤ c.val ∧ c.val < a + k)) (hge : a + k ≤ c.val) :
    shiftDown hn'k han' c _hnot = ⟨c.val - k, by omega⟩ :=
  dite_eq_right (by omega : ¬ c.val < a)

private theorem val_shiftDown {n n' k a : ℕ} (hn'k : n' + k = n - 1) (han' : a < n')
    (c : Fin (n - 1)) (hnot : ¬ (a ≤ c.val ∧ c.val < a + k)) :
    (shiftDown hn'k han' c hnot).val = if c.val < a then c.val else c.val - k := by
  by_cases h : c.val < a
  · rw [shiftDown_lt hn'k han' c hnot h, ite_eq_left h]
  · rw [shiftDown_ge hn'k han' c hnot (by omega), ite_eq_right (by omega)]

private theorem shiftDown_strictMono {n n' k a : ℕ} (hn'k : n' + k = n - 1) (han' : a < n')
    {c₁ c₂ : Fin (n - 1)} (hnot1 : ¬ (a ≤ c₁.val ∧ c₁.val < a + k))
    (hnot2 : ¬ (a ≤ c₂.val ∧ c₂.val < a + k)) (h12 : c₁ < c₂) :
    shiftDown hn'k han' c₁ hnot1 < shiftDown hn'k han' c₂ hnot2 := by
  change (shiftDown hn'k han' c₁ hnot1).val < (shiftDown hn'k han' c₂ hnot2).val
  rw [val_shiftDown, val_shiftDown]
  have h12' : c₁.val < c₂.val := h12
  split_ifs <;> omega

private theorem case23_common_props {n z n' k a : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z)
    (hzn : z ≤ n - 1) (hk1 : 1 ≤ k) (hn'k : n' + k = n - 1) (hza : z ≤ a) (han' : a < n')
    {τ : InversionSeq n'} (hτB : IsNonConstNoOne τ) (hzτ : (zeros τ).card = z - 1)
    (ha_site : a ∈ sites τ) {σ' : InversionSeq (n - 1)}
    (hpref : ∀ i : Fin n', i.val < a → (σ' ⟨i.val, by omega⟩).val = (τ i).val)
    (hmid : ∀ j : Fin (n - 1), a ≤ j.val → j.val < a + k → (σ' j).val = 1)
    (hsuf : ∀ i : Fin n', a ≤ i.val → (σ' ⟨i.val + k, by omega⟩).val = (τ i).val) :
    Avoids σ' pat010 ∧ Avoids σ' pat102 ∧
      IsNonConstNoOne (pushCast (by omega : 1 ≤ n) σ') ∧
      (zeros (pushCast (by omega : 1 ≤ n) σ')).card = z ∧
      sites (pushCast (by omega : 1 ≤ n) σ') =
        ((sites τ).filter (· ≤ a)).image (· + 1) ∪ {n} ∧
      Disjoint (((sites τ).filter (· ≤ a)).image (· + 1)) {n} ∧
      (sites (pushCast (by omega : 1 ≤ n) σ')).card =
        ((sites τ).filter (· ≤ a)).card + 1 ∧
      onesCount σ' = k ∧
      IsCase23 hn hz2 hzn (pushCast (by omega : 1 ≤ n) σ') := by
  have hb := bounds_of_isNonConstNoOne hτB
  have hτA_pred := ((isNonConstNoOne_iff τ).mp hτB).1
  have hτA := (isAvoid010102NoOne_iff τ).mp hτA_pred
  have hτ_ge2 : ∀ i : Fin n', z - 1 ≤ i.val → 2 ≤ (τ i).val := fun i hi ↦ by
    have hp := pos_of_card_zeros_le hτA.1 (hzτ ▸ hi)
    have hne1 : (τ i).val ≠ 1 := fun h ↦ hτA.2.2 (mem_vals.mpr ⟨i, h⟩)
    omega
  have hz3 : 3 ≤ z := by omega
  have hpref' : ∀ (j : Fin (n - 1)) (hj : j.val < a),
      (σ' j).val = (τ ⟨j.val, lt_trans hj han'⟩).val := fun j hj ↦
    hpref ⟨j.val, lt_trans hj han'⟩ hj
  have hsuf' : ∀ (j : Fin (n - 1)) (hj : a + k ≤ j.val),
      (σ' j).val = (τ ⟨j.val - k, by omega⟩).val := fun j hj ↦ by
    have hs := hsuf ⟨j.val - k, by omega⟩ (by dsimp; omega)
    have heq : (⟨(⟨j.val - k, by omega⟩ : Fin n').val + k, by omega⟩ : Fin (n - 1)) = j :=
      Fin.ext (by dsimp; omega)
    rwa [heq] at hs
  have hval_shift : ∀ (c : Fin (n - 1)) (hc : ¬ (a ≤ c.val ∧ c.val < a + k)),
      (τ (shiftDown hn'k han' c hc)).val = (σ' c).val := fun c hc ↦ by
    by_cases hlt : c.val < a
    · rw [shiftDown_lt hn'k han' c hc hlt]; exact (hpref' c hlt).symm
    · rw [shiftDown_ge hn'k han' c hc (by omega)]; exact (hsuf' c (by omega)).symm
  have hlt_a_zero : ∀ j : Fin (n - 1), j.val < z - 1 → (σ' j).val = 0 := fun j hj ↦ by
    rw [hpref' j (by omega)]
    exact (val_eq_zero_iff_lt_card_zeros hτA.1 ⟨j.val, by omega⟩).mpr (by dsimp; omega)
  have hge_ak_pos : ∀ j : Fin (n - 1), a + k ≤ j.val → 2 ≤ (σ' j).val := fun j hj ↦ by
    rw [hsuf' j hj]
    exact hτ_ge2 ⟨j.val - k, by omega⟩ (by dsimp; omega)
  have h010 : Avoids σ' pat010 := by
    rw [avoids_iff, hasOccurrence_pat010_iff]
    rintro ⟨c₁, c₂, c₃, h12, h23, h13v, h12v⟩
    by_cases hc1 : a ≤ c₁.val ∧ c₁.val < a + k
    · have hv1 := hmid c₁ hc1.1 hc1.2
      have hc3 : a ≤ c₃.val ∧ c₃.val < a + k := by
        by_contra hno
        rcases lt_or_ge c₃.val a with hlt | hge
        · have : c₁.val < c₃.val := lt_trans h12 h23; omega
        · have hge' : a + k ≤ c₃.val := by omega
          have := hsuf' c₃ hge'
          exact hτA.2.2 (mem_vals.mpr ⟨⟨c₃.val - k, by omega⟩, by omega⟩)
      have hv2 := hmid c₂ (by have : c₁.val < c₂.val := h12; omega)
        (by have : c₂.val < c₃.val := h23; omega)
      omega
    · by_cases hc3 : a ≤ c₃.val ∧ c₃.val < a + k
      · have hv3 := hmid c₃ hc3.1 hc3.2
        rcases lt_or_ge c₁.val a with hlt | hge
        · have := hpref' c₁ hlt
          exact hτA.2.2 (mem_vals.mpr ⟨⟨c₁.val, by omega⟩, by omega⟩)
        · have hge' : a + k ≤ c₁.val := by omega
          have : c₁.val < c₃.val := lt_trans h12 h23; omega
      · by_cases hc2 : a ≤ c₂.val ∧ c₂.val < a + k
        · have hv2 := hmid c₂ hc2.1 hc2.2
          have hc1_lt : c₁.val < a := by
            have : c₁.val < c₂.val := h12; omega
          have hc3_ge : a + k ≤ c₃.val := by
            have : c₂.val < c₃.val := h23; omega
          have := hge_ak_pos c₃ hc3_ge
          omega
        · have hu₁ := hval_shift c₁ hc1
          have hu₂ := hval_shift c₂ hc2
          have hu₃ := hval_shift c₃ hc3
          exact hτA.1 ((hasOccurrence_pat010_iff τ).mpr
            ⟨shiftDown hn'k han' c₁ hc1, shiftDown hn'k han' c₂ hc2,
              shiftDown hn'k han' c₃ hc3,
              shiftDown_strictMono hn'k han' hc1 hc2 h12,
              shiftDown_strictMono hn'k han' hc2 hc3 h23,
              by omega, by omega⟩)
  have h102 : Avoids σ' pat102 := by
    rw [avoids_iff, hasOccurrence_pat102_iff]
    rintro ⟨c₁, c₂, c₃, h12, h23, h21v, h13v⟩
    by_cases hc1 : a ≤ c₁.val ∧ c₁.val < a + k
    · have hv1 := hmid c₁ hc1.1 hc1.2
      have hc2_ge : a + k ≤ c₂.val := by
        by_contra hlt
        have hc2_mid : a ≤ c₂.val ∧ c₂.val < a + k := by
          have : c₁.val < c₂.val := h12; omega
        have := hmid c₂ hc2_mid.1 hc2_mid.2; omega
      have := hge_ak_pos c₂ hc2_ge; omega
    · by_cases hc3 : a ≤ c₃.val ∧ c₃.val < a + k
      · have := hmid c₃ hc3.1 hc3.2; omega
      · by_cases hc2 : a ≤ c₂.val ∧ c₂.val < a + k
        · have hv2 := hmid c₂ hc2.1 hc2.2
          have hc1_lt : c₁.val < a := by
            have : c₁.val < c₂.val := h12; omega
          have hc3_ge : a + k ≤ c₃.val := by
            have : c₂.val < c₃.val := h23; omega
          have hv1 := hpref' c₁ hc1_lt
          have hv3 := hsuf' c₃ hc3_ge
          have hc1z : z - 1 ≤ c₁.val := by
            by_contra hlt
            have := hlt_a_zero c₁ (by omega); omega
          have hord := ((propSitesA (by omega : 1 ≤ n') hτA_pred a).mp ha_site).2.2
            ⟨c₁.val, by omega⟩ ⟨c₃.val - k, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega)
          omega
        · have hu₁ := hval_shift c₁ hc1
          have hu₂ := hval_shift c₂ hc2
          have hu₃ := hval_shift c₃ hc3
          exact hτA.2.1 ((hasOccurrence_pat102_iff τ).mpr
            ⟨shiftDown hn'k han' c₁ hc1, shiftDown hn'k han' c₂ hc2,
              shiftDown hn'k han' c₃ hc3,
              shiftDown_strictMono hn'k han' hc1 hc2 h12,
              shiftDown_strictMono hn'k han' hc2 hc3 h23,
              by omega, by omega⟩)
  let σ := pushCast (by omega : 1 ≤ n) σ'
  have hσA : IsAvoid010102NoOne σ := by
    dsimp only [σ]; rw [pushCast_def, isAvoid010102NoOne_castSeq]
    exact isAvoid010102NoOne_push h010 h102
  have hz' : (zeros σ').card = z - 1 := by
    have heq : zeros σ' = Finset.univ.filter fun j : Fin (n - 1) ↦ j.val < z - 1 := by
      ext j; simp only [mem_zeros, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj; by_contra hge
        by_cases hjlt : j.val < a
        · rw [hpref' j hjlt] at hj
          have h0 := (val_eq_zero_iff_lt_card_zeros hτA.1 ⟨j.val, by omega⟩).mp hj
          change j.val < (zeros τ).card at h0; omega
        · by_cases hjmid : j.val < a + k
          · have := hmid j (by omega) hjmid; omega
          · have := hge_ak_pos j (by omega); omega
      · exact hlt_a_zero j
    rw [heq, card_filter_lt (n - 1) (z - 1) (by omega)]
  have hzσ : (zeros σ).card = z := by rw [card_zeros_pushCast, hz']; omega
  have hσB : IsNonConstNoOne σ := (isNonConstNoOne_iff σ).mpr ⟨hσA, by omega⟩
  have hσA' := (isAvoid010102NoOne_iff σ).mp hσA
  have hσ_succ : ∀ j : Fin n, z ≤ j.val → (σ j).val = (σ' ⟨j.val - 1, by omega⟩).val + 1 := by
    intro j hj
    have hj_lt := j.isLt
    have hnz : (σ j).val ≠ 0 := by
      rw [ne_eq, val_eq_zero_iff_lt_card_zeros hσA'.1 j, hzσ]; omega
    have hu := val_unpushPred (by omega : 1 ≤ n) σ ⟨j.val - 1, by omega⟩
    rw [unpushPred_pushCast] at hu
    have heq : (⟨(⟨j.val - 1, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) = j :=
      Fin.ext (by dsimp; omega)
    rw [heq] at hu
    omega
  have hσ_pref : ∀ (j : Fin n) (hj1 : z ≤ j.val) (hj2 : j.val ≤ a),
      (σ j).val = (τ ⟨j.val - 1, by omega⟩).val + 1 := fun j hj1 hj2 ↦ by
    have hj_lt := j.isLt
    rw [hσ_succ j hj1, hpref' ⟨j.val - 1, by omega⟩ (by dsimp; omega)]
  have hσ_mid : ∀ (j : Fin n) (hj1 : a + 1 ≤ j.val) (hj2 : j.val ≤ a + k),
      (σ j).val = 2 := fun j hj1 hj2 ↦ by
    have hj_lt := j.isLt
    rw [hσ_succ j (by omega), hmid ⟨j.val - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
  have hσ_suf : ∀ (j : Fin n) (hj : a + k + 1 ≤ j.val),
      (σ j).val = (τ ⟨j.val - 1 - k, by omega⟩).val + 1 := fun j hj ↦ by
    have hj_lt := j.isLt
    rw [hσ_succ j (by omega), hsuf' ⟨j.val - 1, by omega⟩ (by dsimp; omega)]
  have hσ_succ_mk : ∀ (m : ℕ) (hmz : z ≤ m) (hmn : m < n),
      (σ ⟨m, hmn⟩).val = (σ' ⟨m - 1, by omega⟩).val + 1 := fun m hmz hmn ↦ by
    have h1 := hσ_succ ⟨m, hmn⟩ hmz
    have heq : (⟨(⟨m, hmn⟩ : Fin n).val - 1, by omega⟩ : Fin (n - 1)) = ⟨m - 1, by omega⟩ :=
      Fin.ext rfl
    rwa [heq] at h1
  have hσ_pref_idx : ∀ (u : Fin n') (hu1 : z - 1 ≤ u.val) (hu2 : u.val < a),
      (σ ⟨u.val + 1, by omega⟩).val = (τ u).val + 1 := fun u hu1 hu2 ↦ by
    rw [hσ_succ_mk (u.val + 1) (by omega) (by omega)]
    have heq : (⟨u.val + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨u.val, by omega⟩ := Fin.ext rfl
    rw [heq, hpref u hu2]
  have hσ_suf_idx : ∀ (u : Fin n') (hu : a ≤ u.val),
      (σ ⟨u.val + k + 1, by omega⟩).val = (τ u).val + 1 := fun u hu ↦ by
    rw [hσ_succ_mk (u.val + k + 1) (by omega) (by omega)]
    have heq : (⟨u.val + k + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨u.val + k, by omega⟩ := Fin.ext rfl
    rw [heq, hsuf u hu]
  have hsites : sites σ = ((sites τ).filter (· ≤ a)).image (· + 1) ∪ {n} := by
    have hmem_pref : ∀ q : ℕ, q ≤ a → (q ∈ sites τ ↔ q + 1 ∈ sites σ) := fun q hqa ↦ by
      rw [propSitesA (by omega : 1 ≤ n') hτA_pred q,
        propSitesA (by omega : 1 ≤ n) hσA (q + 1), hzτ, hzσ]
      simp only [show q ≤ n' by omega, true_and, show q + 1 ≤ n by omega]
      refine and_congr (by omega) ⟨fun h j₁ j₂ hj₁z hj₁p hj₂p ↦ ?_,
        fun h u₁ u₂ hu₁z hu₁q hu₂q ↦ ?_⟩
      · have hj₁_eq := hσ_pref j₁ hj₁z (by omega)
        by_cases hj₂1 : j₂.val ≤ a
        · have hj₂_eq := hσ_pref j₂ (by omega) hj₂1
          have hle := h ⟨j₁.val - 1, by omega⟩ ⟨j₂.val - 1, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          dsimp at hle; omega
        · by_cases hj₂2 : j₂.val ≤ a + k
          · have hj₂_eq := hσ_mid j₂ (by omega) hj₂2
            have := hτ_ge2 ⟨j₁.val - 1, by omega⟩ (by dsimp; omega); omega
          · have hj₂_eq := hσ_suf j₂ (by omega)
            have hle := h ⟨j₁.val - 1, by omega⟩ ⟨j₂.val - 1 - k, by omega⟩
              (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            dsimp at hle; omega
      · have hj₁_eq := hσ_pref_idx u₁ hu₁z (by omega)
        by_cases hu₂a : u₂.val < a
        · have hj₂_eq := hσ_pref_idx u₂ (by omega) hu₂a
          have hle := h ⟨u₁.val + 1, by omega⟩ ⟨u₂.val + 1, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          omega
        · have hj₂_eq := hσ_suf_idx u₂ (by omega)
          have hle := h ⟨u₁.val + 1, by omega⟩ ⟨u₂.val + k + 1, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          omega
    ext p
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hp
      have hp_bnd := (propSitesA (by omega : 1 ≤ n) hσA p).mp hp
      rw [hzσ] at hp_bnd
      by_cases hpn : p = n
      · exact Or.inr hpn
      · have hpa : p ≤ a + 1 := by
          by_contra hgt
          have hm := hσ_mid ⟨a + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hs := hσ_suf ⟨n - 1, by omega⟩ (by dsimp; omega)
          have hfin : (⟨(⟨n - 1, by omega⟩ : Fin n).val - 1 - k, by omega⟩ : Fin n') =
              ⟨n - 1 - 1 - k, by omega⟩ := Fin.ext rfl
          rw [hfin] at hs
          have hge2 := hτ_ge2 ⟨n - 1 - 1 - k, by omega⟩ (by dsimp; omega)
          have hle := hp_bnd.2.2 ⟨a + 1, by omega⟩ ⟨n - 1, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          omega
        left
        refine ⟨p - 1, ⟨(hmem_pref (p - 1) (by omega)).mpr
          (by rwa [Nat.sub_add_cancel (by omega)]), by omega⟩, by omega⟩
    · rintro (⟨q, ⟨hq, hqa⟩, rfl⟩ | rfl)
      · exact (hmem_pref q hqa).mp hq
      · exact length_mem_sites (by omega) hσA
  have hdisj : Disjoint (((sites τ).filter (· ≤ a)).image (· + 1)) {n} := by
    rw [Finset.disjoint_left]
    rintro p hp hpn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton] at hp hpn
    obtain ⟨q, ⟨_, hqa⟩, hqn⟩ := hp
    omega
  have hscard : (sites σ).card = ((sites τ).filter (· ≤ a)).card + 1 := by
    rw [hsites, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_singleton]
  have hones : onesCount σ' = k := by
    rw [onesCount_def]
    have heq : (Finset.univ.filter fun j : Fin (n - 1) ↦ (σ' j).val = 1) =
        Finset.univ.filter fun j : Fin (n - 1) ↦ a ≤ j.val ∧ j.val < a + k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        by_contra hno
        rcases lt_or_ge j.val a with hlt | hge
        · rw [hpref' j hlt] at hj
          exact hτA.2.2 (mem_vals.mpr ⟨⟨j.val, by omega⟩, hj⟩)
        · have := hge_ak_pos j (by omega); omega
      · intro ⟨h1, h2⟩; exact hmid j h1 h2
    rw [heq, card_filter_interval (n - 1) a k (by omega)]
  have h23 : IsCase23 hn hz2 hzn σ := by
    rw [isCase23_iff, unpushPred_pushCast]
    have h1a := hmid ⟨a, by omega⟩ le_rfl (by dsimp; omega)
    have hzv : 1 < (σ' ⟨z - 1, by omega⟩).val := by
      rw [hpref' ⟨z - 1, by omega⟩ (by dsimp; omega)]
      have hfin : (⟨(⟨z - 1, by omega⟩ : Fin (n - 1)).val,
          lt_trans (by dsimp; omega) han'⟩ : Fin n') = ⟨z - 1, by omega⟩ := Fin.ext rfl
      rw [hfin]
      have := hτ_ge2 ⟨z - 1, by omega⟩ le_rfl
      omega
    have hnv : 1 < (σ' ⟨n - 2, by omega⟩).val := by
      have := hge_ak_pos ⟨n - 2, by omega⟩ (by dsimp; omega)
      omega
    exact ⟨mem_vals.mpr ⟨⟨a, by omega⟩, h1a⟩, hzv, hnv⟩
  exact ⟨h010, h102, hσB, hzσ, hsites, hdisj, hscard, hones, h23⟩

private def firstOneIdx {n : ℕ} (hn : 1 ≤ n) (σ : InversionSeq n) : ℕ :=
  let S1 : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ (unpushPred hn σ j).val = 1
  if h : S1.Nonempty then (S1.min' h).val else 0

private theorem firstOneIdx_eq_of_block {n k a : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hak : a + k ≤ n - 1) {σ' : InversionSeq (n - 1)}
    (hpref : ∀ j : Fin (n - 1), j.val < a → (σ' j).val ≠ 1)
    (hmid : ∀ j : Fin (n - 1), a ≤ j.val → j.val < a + k → (σ' j).val = 1) :
    firstOneIdx hn (pushCast hn σ') = a := by
  dsimp [firstOneIdx]
  rw [unpushPred_pushCast]
  let S1 : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ (σ' j).val = 1
  have ha_mem : ⟨a, by omega⟩ ∈ S1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid ⟨a, by omega⟩ le_rfl (by dsimp; omega)⟩
  have hne : S1.Nonempty := ⟨⟨a, by omega⟩, ha_mem⟩
  rw [dite_eq_left hne]
  have hle : (S1.min' hne).val ≤ a := Finset.min'_le S1 ⟨a, by omega⟩ ha_mem
  have hge : a ≤ (S1.min' hne).val := by
    by_contra hlt
    exact hpref (S1.min' hne) (by omega) (Finset.mem_filter.mp (S1.min'_mem hne)).2
  change (S1.min' hne).val = a
  exact le_antisymm hle hge

private def case23Tau {n : ℕ} (hn : 1 ≤ n) (σ : InversionSeq n) :
    InversionSeq (n - onesCount (unpushPred hn σ) - 1) :=
  fun i ↦
    if i.val < firstOneIdx hn σ then
      ⟨(unpushPred hn σ ⟨i.val, by omega⟩).val, by
        have := val_le_coe (unpushPred hn σ) ⟨i.val, by omega⟩; dsimp at this; omega⟩
    else
      ⟨min (unpushPred hn σ ⟨i.val + onesCount (unpushPred hn σ), by omega⟩).val i.val,
        Nat.lt_succ_of_le (min_le_right _ _)⟩

private def case23Insert {n n' k : ℕ} (hk : n' + k = n - 1) (a : ℕ) (ha1 : 1 ≤ a)
    (han' : a < n') (τ : InversionSeq n') : InversionSeq (n - 1) :=
  fun j ↦
    if hlt : j.val < a then
      ⟨(τ ⟨j.val, lt_trans hlt han'⟩).val,
        by have := val_le_coe τ ⟨j.val, lt_trans hlt han'⟩; dsimp at this; omega⟩
    else if hlt2 : j.val < a + k then
      ⟨1, by omega⟩
    else
      ⟨(τ ⟨j.val - k, by omega⟩).val,
        by have := val_le_coe τ ⟨j.val - k, by omega⟩; dsimp at this; omega⟩

private theorem case23Insert_pref {n n' k : ℕ} (hk : n' + k = n - 1) (a : ℕ) (ha1 : 1 ≤ a)
    (han' : a < n') (τ : InversionSeq n') (i : Fin n') (hi : i.val < a) :
    (case23Insert hk a ha1 han' τ ⟨i.val, by omega⟩).val = (τ i).val := by
  dsimp [case23Insert]
  rw [dite_eq_left (by exact hi)]

private theorem case23Insert_mid {n n' k : ℕ} (hk : n' + k = n - 1) (a : ℕ) (ha1 : 1 ≤ a)
    (han' : a < n') (τ : InversionSeq n') (j : Fin (n - 1)) (hja : a ≤ j.val)
    (hjak : j.val < a + k) :
    (case23Insert hk a ha1 han' τ j).val = 1 := by
  dsimp [case23Insert]
  rw [dite_eq_right (by omega : ¬ j.val < a), dite_eq_left hjak]

private theorem case23Insert_suf {n n' k : ℕ} (hk : n' + k = n - 1) (a : ℕ) (ha1 : 1 ≤ a)
    (han' : a < n') (τ : InversionSeq n') (i : Fin n') (hi : a ≤ i.val) :
    (case23Insert hk a ha1 han' τ ⟨i.val + k, by omega⟩).val = (τ i).val := by
  dsimp [case23Insert]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have heq : (⟨(⟨i.val + k, by omega⟩ : Fin (n - 1)).val - k, by omega⟩ : Fin n') = i :=
    Fin.ext (by dsimp; omega)
  exact congrArg (fun x ↦ (τ x).val) heq

private theorem case23_forward_props {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    {σ : InversionSeq n} (hmem : σ ∈ nonConstNoOneZerosSitesFinset n z s)
    (h23 : IsCase23 hn hz2 hzn σ) :
    let hn1 : 1 ≤ n := by omega
    let σ' := unpushPred hn1 σ
    let k := onesCount σ'
    let n' := n - k - 1
    let a := firstOneIdx hn1 σ
    let τ := case23Tau hn1 σ
    1 ≤ k ∧ 3 ≤ n' ∧ n' ≤ n - 2 ∧ n' + k = n - 1 ∧ z ≤ a ∧ a < n' ∧
      (∀ i : Fin n', i.val < a → (σ' ⟨i.val, by omega⟩).val = (τ i).val) ∧
      (∀ j : Fin (n - 1), a ≤ j.val → j.val < a + k → (σ' j).val = 1) ∧
      (∀ i : Fin n', a ≤ i.val → (σ' ⟨i.val + k, by omega⟩).val = (τ i).val) ∧
      τ ∈ nonConstNoOneZerosSitesFinset n' (z - 1) (sites τ).card ∧
      3 ≤ s ∧ s ≤ (sites τ).card ∧ (sites τ).card ≤ n' + 1 ∧
      ∀ hlt : s - 2 < (sites τ).card, ((sites τ).orderIsoOfFin rfl ⟨s - 2, hlt⟩).1 = a := by
  have hx := mem_nonConstNoOneZerosSitesFinset.mp hmem
  have hσA_pred := ((isNonConstNoOne_iff σ).mp hx.1).1
  have hA := (isAvoid010102NoOne_iff σ).mp hσA_pred
  let σ' := unpushPred (by omega : 1 ≤ n) σ
  have hσ'010 : Avoids σ' pat010 := unpushPred_avoids (by omega) hA.2.2 hA.1
  have hσ'102 : Avoids σ' pat102 := unpushPred_avoids (by omega) hA.2.2 hA.2.1
  obtain ⟨h1_vals, hz_gt, hn_gt⟩ := (isCase23_iff hn hz2 hzn σ).mp h23
  have hz_gt' : 1 < (σ' ⟨z - 1, by omega⟩).val := hz_gt
  let S1 : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ (σ' j).val = 1
  have hne : S1.Nonempty := by
    obtain ⟨j, hj⟩ := mem_vals.mp h1_vals
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let m₁ := S1.min' hne
  let m₂ := S1.max' hne
  have hm₁_mem : (σ' m₁).val = 1 := (Finset.mem_filter.mp (S1.min'_mem hne)).2
  have hm₂_mem : (σ' m₂).val = 1 := (Finset.mem_filter.mp (S1.max'_mem hne)).2
  have hfirst : firstOneIdx (by omega : 1 ≤ n) σ = m₁.val := by
    dsimp [firstOneIdx]; rw [dite_eq_left hne]
  have hm₁_le : m₁ ≤ m₂ := Finset.min'_le S1 m₂ (S1.max'_mem hne)
  have hm_bounds : ∀ j ∈ S1, z ≤ j.val ∧ j.val ≤ n - 3 := fun j hj ↦ by
    have hj1 : (σ' j).val = 1 := (Finset.mem_filter.mp hj).2
    have hge : z - 1 ≤ j.val := by
      by_contra hlt
      have h0 := (val_unpushPred_eq_zero_iff (by omega) hσA_pred hx.2.1 j).mpr
        (Nat.lt_of_not_le hlt)
      change (σ' j).val = 0 at h0; omega
    have hnez : j.val ≠ z - 1 := fun heq ↦ by
      have : j = ⟨z - 1, by omega⟩ := Fin.ext heq
      rw [this] at hj1; omega
    have hnen : j.val ≠ n - 2 := fun heq ↦ by
      have : j = ⟨n - 2, by omega⟩ := Fin.ext heq
      have hn_gt' : 1 < (σ' ⟨n - 2, by omega⟩).val := hn_gt
      rw [this] at hj1; omega
    have hjlt := j.isLt
    omega
  have hm₁_bnd := hm_bounds m₁ (S1.min'_mem hne)
  have hm₂_bnd := hm_bounds m₂ (S1.max'_mem hne)
  have hS1_eq : S1 = Finset.univ.filter fun j : Fin (n - 1) ↦
      m₁.val ≤ j.val ∧ j.val < m₂.val + 1 := by
    ext j
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      have h1 := Finset.min'_le S1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have h2 := Finset.le_max' S1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      change m₁.val ≤ j.val at h1
      change j.val ≤ m₂.val at h2
      omega
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with heq1 | hlt1
      · have : j = m₁ := Fin.ext heq1.symm; rw [this]; exact hm₁_mem
      · rcases eq_or_lt_of_le (by omega : j.val ≤ m₂.val) with heq2 | hlt2
        · have : j = m₂ := Fin.ext heq2; rw [this]; exact hm₂_mem
        · exact prop010_ones hσ'010 hlt1 hlt2 hm₁_mem hm₂_mem
  have hk_eq : onesCount σ' = m₂.val - m₁.val + 1 := by
    rw [onesCount_def]
    change S1.card = m₂.val - m₁.val + 1
    have hsub : m₁.val + (m₂.val - m₁.val + 1) = m₂.val + 1 := by
      have : m₁.val ≤ m₂.val := hm₁_le; omega
    rw [hS1_eq, ← hsub, card_filter_interval (n - 1) m₁.val (m₂.val - m₁.val + 1) (by omega)]
  let k := onesCount σ'
  let a := m₁.val
  let n' := n - k - 1
  have hk1 : 1 ≤ k := by omega
  have hmk : a + k = m₂.val + 1 := by have : m₁.val ≤ m₂.val := hm₁_le; omega
  have hza : z ≤ a := hm₁_bnd.1
  have han' : a < n' := by omega
  have hn'k : n' + k = n - 1 := by omega
  have hn'2 : n' ≤ n - 2 := by omega
  have hz3 : 3 ≤ z := by
    have hle := val_le_coe σ' ⟨z - 1, by omega⟩
    change (σ' ⟨z - 1, by omega⟩).val ≤ z - 1 at hle
    omega
  have hn'3 : 3 ≤ n' := by omega
  have hpref_ne1 : ∀ j : Fin (n - 1), j.val < a → (σ' j).val ≠ 1 := fun j hj h1 ↦ by
    have hm : j ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
    rw [hS1_eq, Finset.mem_filter] at hm
    omega
  have hmid_eq1 : ∀ j : Fin (n - 1), a ≤ j.val → j.val < a + k → (σ' j).val = 1 :=
    fun j h1 h2 ↦ by
      have hm : j ∈ Finset.univ.filter fun u : Fin (n - 1) ↦
          m₁.val ≤ u.val ∧ u.val < m₂.val + 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1, by omega⟩
      rw [← hS1_eq, Finset.mem_filter] at hm
      exact hm.2
  have hsuf_ne1 : ∀ j : Fin (n - 1), a + k ≤ j.val → (σ' j).val ≠ 1 := fun j hj h1 ↦ by
    have hm : j ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩
    rw [hS1_eq, Finset.mem_filter] at hm
    omega
  have hsuf_le_z : ∀ j : Fin (n - 1), a + k ≤ j.val → (σ' j).val ≤ z - 1 := fun j hj ↦ by
    by_contra hgt
    have hz_lt_m1 : (⟨z - 1, by omega⟩ : Fin (n - 1)) < m₁ := by
      change z - 1 < m₁.val; omega
    have hm1_lt_j : m₁ < j := by change m₁.val < j.val; omega
    have hle := val_le_coe σ' ⟨z - 1, by omega⟩
    change (σ' ⟨z - 1, by omega⟩).val ≤ z - 1 at hle
    exact hσ'102 ((hasOccurrence_pat102_iff σ').mpr ⟨⟨z - 1, by omega⟩, m₁, j,
      hz_lt_m1, hm1_lt_j, by omega, by omega⟩)
  let τ : InversionSeq n' := case23Tau (by omega : 1 ≤ n) σ
  have hpref : ∀ i : Fin n', i.val < a → (σ' ⟨i.val, by omega⟩).val = (τ i).val :=
    fun i hi ↦ by
      have hi' : i.val < firstOneIdx (by omega : 1 ≤ n) σ := hfirst ▸ hi
      dsimp [τ, case23Tau]
      rw [ite_eq_left hi']
  have hsuf : ∀ i : Fin n', a ≤ i.val → (σ' ⟨i.val + k, by omega⟩).val = (τ i).val :=
    fun i hi ↦ by
      have hle_z := hsuf_le_z ⟨i.val + k, by omega⟩ (by dsimp; omega)
      have hmin : min (σ' ⟨i.val + k, by omega⟩).val i.val = (σ' ⟨i.val + k, by omega⟩).val :=
        min_eq_left (by omega)
      have hi' : ¬ i.val < firstOneIdx (by omega : 1 ≤ n) σ := by rw [hfirst]; omega
      dsimp [τ, case23Tau]
      rw [ite_eq_right hi']
      change (σ' ⟨i.val + k, by omega⟩).val = min (σ' ⟨i.val + k, by omega⟩).val i.val
      exact hmin.symm
  let shiftUp (u : Fin n') : Fin (n - 1) :=
    if hlt : u.val < a then ⟨u.val, by omega⟩ else ⟨u.val + k, by omega⟩
  have hval_up : ∀ u : Fin n', (σ' (shiftUp u)).val = (τ u).val := fun u ↦ by
    by_cases hlt : u.val < a
    · rw [show shiftUp u = ⟨u.val, by omega⟩ from dite_eq_left hlt]; exact hpref u hlt
    · rw [show shiftUp u = ⟨u.val + k, by omega⟩ from dite_eq_right hlt]; exact hsuf u (by omega)
  have hmono_up : ∀ {u₁ u₂ : Fin n'}, u₁ < u₂ → shiftUp u₁ < shiftUp u₂ := fun {u₁ u₂} h12 ↦ by
    have hval_shiftUp : ∀ u : Fin n',
        (shiftUp u).val = if u.val < a then u.val else u.val + k := fun u ↦ by
      by_cases hlt : u.val < a
      · rw [show shiftUp u = ⟨u.val, by omega⟩ from dite_eq_left hlt, ite_eq_left hlt]
      · rw [show shiftUp u = ⟨u.val + k, by omega⟩ from dite_eq_right hlt, ite_eq_right hlt]
    change (shiftUp u₁).val < (shiftUp u₂).val
    rw [hval_shiftUp, hval_shiftUp]
    have h12' : u₁.val < u₂.val := h12
    split_ifs <;> omega
  have hτ010 : Avoids τ pat010 := by
    rw [avoids_iff, hasOccurrence_pat010_iff]
    rintro ⟨u₁, u₂, u₃, h12, h23, h13v, h12v⟩
    have hc₁ := hval_up u₁
    have hc₂ := hval_up u₂
    have hc₃ := hval_up u₃
    exact hσ'010 ((hasOccurrence_pat010_iff σ').mpr
      ⟨shiftUp u₁, shiftUp u₂, shiftUp u₃, hmono_up h12, hmono_up h23, by omega, by omega⟩)
  have hτ102 : Avoids τ pat102 := by
    rw [avoids_iff, hasOccurrence_pat102_iff]
    rintro ⟨u₁, u₂, u₃, h12, h23, h21v, h13v⟩
    have hc₁ := hval_up u₁
    have hc₂ := hval_up u₂
    have hc₃ := hval_up u₃
    exact hσ'102 ((hasOccurrence_pat102_iff σ').mpr
      ⟨shiftUp u₁, shiftUp u₂, shiftUp u₃, hmono_up h12, hmono_up h23, by omega, by omega⟩)
  have hτ1 : 1 ∉ vals τ := fun hm ↦ by
    obtain ⟨i, hi⟩ := mem_vals.mp hm
    by_cases hia : i.val < a
    · exact hpref_ne1 ⟨i.val, by omega⟩ hia (by rw [hpref i hia, hi])
    · exact hsuf_ne1 ⟨i.val + k, by omega⟩ (by dsimp; omega) (by rw [hsuf i (by omega), hi])
  have hτA : IsAvoid010102NoOne τ := (isAvoid010102NoOne_iff τ).mpr ⟨hτ010, hτ102, hτ1⟩
  have hτA_un := (isAvoid010102NoOne_iff τ).mp hτA
  have hzeros_τ : (zeros τ).card = z - 1 := by
    have heq : zeros τ = Finset.univ.filter fun i : Fin n' ↦ i.val < z - 1 := by
      ext i; simp only [mem_zeros, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hia : i.val < a
      · rw [← hpref i hia]
        exact val_unpushPred_eq_zero_iff (by omega) hσA_pred hx.2.1 ⟨i.val, by omega⟩
      · rw [← hsuf i (by omega)]
        constructor
        · intro h0
          have := (val_unpushPred_eq_zero_iff (by omega) hσA_pred hx.2.1
            ⟨i.val + k, by omega⟩).mp h0
          dsimp at this; omega
        · intro hlt; omega
    rw [heq, card_filter_lt n' (z - 1) (by omega)]
  have hτB : IsNonConstNoOne τ := (isNonConstNoOne_iff τ).mpr ⟨hτA, by rw [hzeros_τ]; omega⟩
  have ha_site : a ∈ sites τ := by
    rw [propSitesA (by omega : 1 ≤ n') hτA a, hzeros_τ]
    refine ⟨by omega, by omega, fun j₁ j₂ hj₁z hj₁a hj₂a ↦ ?_⟩
    rw [← hpref j₁ hj₁a, ← hsuf j₂ hj₂a]
    have hj₁_gt : 1 < (σ' ⟨j₁.val, by omega⟩).val := by
      rw [hpref j₁ hj₁a]
      have h0 : (τ j₁).val ≠ 0 := fun h0 ↦ by
        rw [val_eq_zero_iff_lt_card_zeros hτA_un.1 j₁, hzeros_τ] at h0; omega
      have h1 : (τ j₁).val ≠ 1 := fun h1 ↦ hτ1 (mem_vals.mpr ⟨j₁, h1⟩)
      omega
    have hj₁_lt_m₁ : (⟨j₁.val, by omega⟩ : Fin (n - 1)) < m₁ := by
      change j₁.val < m₁.val; exact hj₁a
    have hm₁_lt_j₂ : m₁ < (⟨j₂.val + k, by omega⟩ : Fin (n - 1)) := by
      change m₁.val < j₂.val + k; omega
    by_contra hlt
    exact hσ'102 ((hasOccurrence_pat102_iff σ').mpr ⟨⟨j₁.val, by omega⟩, m₁,
      ⟨j₂.val + k, by omega⟩, hj₁_lt_m₁, hm₁_lt_j₂, by omega, by omega⟩)
  have hcomm := case23_common_props hn hz2 hzn hk1 hn'k hza han' hτB hzeros_τ ha_site
    (fun i hi ↦ hpref i hi) hmid_eq1 (fun i hi ↦ hsuf i hi)
  rw [pushCast_unpushPred (by omega) hA.2.2] at hcomm
  have hz_mem : z - 1 ∈ (sites τ).filter (· ≤ a) :=
    Finset.mem_filter.mpr ⟨hzeros_τ ▸ card_zeros_mem_sites (by omega) hτA, by omega⟩
  have ha_mem : a ∈ (sites τ).filter (· ≤ a) := Finset.mem_filter.mpr ⟨ha_site, le_rfl⟩
  have h2_le_filt : 2 ≤ ((sites τ).filter (· ≤ a)).card := by
    have hsub : ({z - 1, a} : Finset ℕ) ⊆ (sites τ).filter (· ≤ a) := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair (by omega)] at hc
  have hs_eq : s = ((sites τ).filter (· ≤ a)).card + 1 :=
    hx.2.2.symm.trans hcomm.2.2.2.2.2.2.1
  have hs3 : 3 ≤ s := by omega
  have hn'_mem : n' ∈ sites τ := length_mem_sites (by omega) hτA
  have hss' : s ≤ (sites τ).card := by
    have hsub : insert n' ((sites τ).filter (· ≤ a)) ⊆ sites τ := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_filter] at hx
      rcases hx with rfl | ⟨hx, _⟩ <;> assumption
    have hnot : n' ∉ (sites τ).filter (· ≤ a) := fun h ↦ by
      have := (Finset.mem_filter.mp h).2; omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hc
    omega
  have hs'_ub : (sites τ).card ≤ n' + 1 := by
    have hbτ := bounds_of_isNonConstNoOne hτB
    omega
  have ha_iso : ∀ hlt : s - 2 < (sites τ).card,
      ((sites τ).orderIsoOfFin rfl ⟨s - 2, hlt⟩).1 = a := fun hlt ↦
    orderIsoOfFin_eq_of_card_filter_le (sites τ) ha_site hlt
      (by omega : ((sites τ).filter (· ≤ a)).card = s - 2 + 1)
  refine ⟨hk1, hn'3, hn'2, hn'k, ?_, ?_, ?_, ?_, ?_, ?_, hs3, hss', hs'_ub, ?_⟩
  · simpa only [a, hfirst] using hza
  · simpa only [a, hfirst] using han'
  · intro i hi; rw [hfirst] at hi; exact hpref i hi
  · intro j hj1 hj2; rw [hfirst] at hj1 hj2; exact hmid_eq1 j hj1 hj2
  · intro i hi; rw [hfirst] at hi; exact hsuf i hi
  · exact mem_nonConstNoOneZerosSitesFinset.mpr ⟨hτB, hzeros_τ, rfl⟩
  · intro hlt; exact (ha_iso hlt).trans hfirst.symm

/-- In Case 2.3, every sequence has at least `3` active sites (`main.tex:435`). -/
theorem case23_three_le_sites {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    {σ : InversionSeq n} (hmem : σ ∈ nonConstNoOneZerosSitesFinset n z s)
    (h23 : IsCase23 hn hz2 hzn σ) : 3 ≤ s :=
  (case23_forward_props hn hz2 hzn hmem h23).2.2.2.2.2.2.2.2.2.2.1

/-- When `s < 3`, Case 2.3 is empty. -/
theorem case23_empty_of_lt_three {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (hs : s < 3) :
    IsEmpty {σ : InversionSeq n //
      σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase23 hn hz2 hzn σ} :=
  ⟨fun ⟨_, hmem, h23⟩ ↦ by
    have := case23_three_le_sites hn hz2 hzn hmem h23; omega⟩

private theorem sigma_eq_case23 {n z s : ℕ}
    {n₁ n₂ : {n' : ℕ // n' ≤ n - 2}} (hn_eq : n₁ = n₂)
    {s₁ : {s' : ℕ // s ≤ s' ∧ s' ≤ n₁.1 + 1}}
    {s₂ : {s' : ℕ // s ≤ s' ∧ s' ≤ n₂.1 + 1}} (hs_eq : s₁.1 = s₂.1)
    {τ₁ : {τ : InversionSeq n₁.1 // τ ∈ nonConstNoOneZerosSitesFinset n₁.1 (z - 1) s₁.1}}
    {τ₂ : {τ : InversionSeq n₂.1 // τ ∈ nonConstNoOneZerosSitesFinset n₂.1 (z - 1) s₂.1}}
    (hτ : ∀ i : Fin n₂.1,
      (τ₁.1 ⟨i.val, by rw [hn_eq]; exact i.isLt⟩).val = (τ₂.1 i).val) :
    (⟨n₁, s₁, τ₁⟩ : Σ n' : {n' : ℕ // n' ≤ n - 2},
      Σ s' : {s' : ℕ // s ≤ s' ∧ s' ≤ n'.1 + 1},
      {τ : InversionSeq n'.1 // τ ∈ nonConstNoOneZerosSitesFinset n'.1 (z - 1) s'.1}) =
      ⟨n₂, s₂, τ₂⟩ := by
  cases hn_eq
  have hs' : s₁ = s₂ := Subtype.ext hs_eq
  cases hs'
  refine congrArg (Sigma.mk _) (congrArg (Sigma.mk _) (Subtype.ext ?_))
  ext i
  exact hτ i

/-- Case 2.3 bijection (`main.tex:435-440, 449`). -/
def case23Equiv {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) (hs3 : 3 ≤ s) :
    {σ : InversionSeq n // σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase23 hn hz2 hzn σ} ≃
      Σ n' : {n' : ℕ // n' ≤ n - 2}, Σ s' : {s' : ℕ // s ≤ s' ∧ s' ≤ n'.1 + 1},
        {τ : InversionSeq n'.1 // τ ∈ nonConstNoOneZerosSitesFinset n'.1 (z - 1) s'.1} where
  toFun x :=
    have hp := case23_forward_props hn hz2 hzn x.2.1 x.2.2
    ⟨⟨n - onesCount (unpushPred (by omega) x.1) - 1, hp.2.2.1⟩,
     ⟨(sites (case23Tau (by omega) x.1)).card, hp.2.2.2.2.2.2.2.2.2.2.2.1,
       hp.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
     ⟨case23Tau (by omega) x.1, hp.2.2.2.2.2.2.2.2.2.1⟩⟩
  invFun y :=
    let n' := y.1.1
    let s' := y.2.1.1
    let τ := y.2.2.1
    have hy := mem_nonConstNoOneZerosSitesFinset.mp y.2.2.2
    have hb := bounds_of_isNonConstNoOne hy.1
    have hn'3 : 3 ≤ n' := hb.1
    have hn'2 : n' ≤ n - 2 := y.1.2
    let k := n - n' - 1
    have hk1 : 1 ≤ k := by omega
    have hn'k : n' + k = n - 1 := by omega
    have hss' : s ≤ s' := y.2.1.2.1
    have hidx_lt : s - 2 < (sites τ).card := by rw [hy.2.2]; omega
    let a := ((sites τ).orderIsoOfFin rfl ⟨s - 2, hidx_lt⟩).1
    have hoa := orderIsoOfFin_sites_bounds hy.1 hy.2.1 hy.2.2 hs3 hss'
    have hza : z ≤ a := hoa.2.1
    have han' : a < n' := hoa.2.2.1
    have ha1 : 1 ≤ a := by omega
    let σ' := case23Insert hn'k a ha1 han' τ
    have hpref := case23Insert_pref hn'k a ha1 han' τ
    have hmid := case23Insert_mid hn'k a ha1 han' τ
    have hsuf := case23Insert_suf hn'k a ha1 han' τ
    have hcomm := case23_common_props hn hz2 hzn hk1 hn'k hza han' hy.1 hy.2.1 hoa.1
      hpref hmid hsuf
    ⟨pushCast (by omega) σ',
      mem_nonConstNoOneZerosSitesFinset.mpr ⟨hcomm.2.2.1, hcomm.2.2.2.1, by
        rw [hcomm.2.2.2.2.2.2.1, hoa.2.2.2]; omega⟩,
      hcomm.2.2.2.2.2.2.2.2⟩
  left_inv x := by
    have hx := mem_nonConstNoOneZerosSitesFinset.mp x.2.1
    have hA := (isAvoid010102NoOne_iff x.1).mp ((isNonConstNoOne_iff x.1).mp hx.1).1
    have hp := case23_forward_props hn hz2 hzn x.2.1 x.2.2
    refine Subtype.ext ?_
    let σ' := unpushPred (by omega : 1 ≤ n) x.1
    let k := onesCount σ'
    let n' := n - k - 1
    let a := firstOneIdx (by omega : 1 ≤ n) x.1
    let τ := case23Tau (by omega : 1 ≤ n) x.1
    have hk1 : 1 ≤ k := hp.1
    have hn'2 : n' ≤ n - 2 := hp.2.2.1
    have hn'k : n' + k = n - 1 := hp.2.2.2.1
    let k' := n - n' - 1
    have hk'_eq : k' = k := by omega
    have hn'k' : n' + k' = n - 1 := by omega
    have hza : z ≤ a := hp.2.2.2.2.1
    have han' : a < n' := hp.2.2.2.2.2.1
    have ha1 : 1 ≤ a := by omega
    have hpref_hp : ∀ i : Fin n', i.val < a → (σ' ⟨i.val, by omega⟩).val = (τ i).val :=
      hp.2.2.2.2.2.2.1
    have hmid_hp : ∀ j : Fin (n - 1), a ≤ j.val → j.val < a + k → (σ' j).val = 1 :=
      hp.2.2.2.2.2.2.2.1
    have hsuf_hp : ∀ i : Fin n', a ≤ i.val → (σ' ⟨i.val + k, by omega⟩).val = (τ i).val :=
      hp.2.2.2.2.2.2.2.2.1
    have hss'_hp : s ≤ (sites τ).card := hp.2.2.2.2.2.2.2.2.2.2.2.1
    have hs_lt : s - 2 < (sites τ).card := by omega
    have ha_eq : ∀ hlt : s - 2 < (sites τ).card,
        ((sites τ).orderIsoOfFin rfl ⟨s - 2, hlt⟩).1 = a :=
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2
    have h_ins : ∀ {b : ℕ} (hb1 : 1 ≤ b) (hbn' : b < n') (hb : b = a),
        case23Insert hn'k' b hb1 hbn' τ = case23Insert hn'k' a ha1 han' τ := by
      rintro _ _ _ rfl; rfl
    have hσ' : ∀ {b : ℕ} (hb1 : 1 ≤ b) (hbn' : b < n') (hb : b = a),
        case23Insert hn'k' b hb1 hbn' τ = σ' := fun hb1 hbn' hb ↦ by
      rw [h_ins hb1 hbn' hb]
      ext j
      have hjlt := j.isLt
      by_cases h1 : j.val < a
      · have hj := case23Insert_pref hn'k' a ha1 han' τ ⟨j.val, by omega⟩ h1
        have hfp := hpref_hp ⟨j.val, by omega⟩ h1
        change (case23Insert hn'k' a ha1 han' τ j).val = (σ' j).val
        rw [hj]; exact hfp.symm
      · by_cases h2 : j.val < a + k'
        · rw [case23Insert_mid hn'k' a ha1 han' τ j (by omega) h2]
          exact (hmid_hp j (by omega) (by omega)).symm
        · let i' : Fin n' := ⟨j.val - k', by omega⟩
          have hj := case23Insert_suf hn'k' a ha1 han' τ i' (by dsimp [i']; omega)
          have hfs := hsuf_hp i' (by dsimp [i']; omega)
          have heq1 : (⟨i'.val + k', by omega⟩ : Fin (n - 1)) = j :=
            Fin.ext (by dsimp [i']; omega)
          have heq2 : (⟨i'.val + k, by omega⟩ : Fin (n - 1)) = j :=
            Fin.ext (by dsimp [i']; omega)
          rw [heq1] at hj
          rw [heq2] at hfs
          rw [hj]; exact hfs.symm
    change pushCast (by omega) (case23Insert hn'k' _ _ _ τ) = x.1
    rw [hσ' _ _ (ha_eq _), pushCast_unpushPred (by omega) hA.2.2]
  right_inv y := by
    rcases y with ⟨⟨n', hn'⟩, ⟨s', hs'⟩, ⟨τ, hτ⟩⟩
    dsimp only at hτ
    have hy := mem_nonConstNoOneZerosSitesFinset.mp hτ
    have hτA := (isAvoid010102NoOne_iff τ).mp ((isNonConstNoOne_iff τ).mp hy.1).1
    have hb := bounds_of_isNonConstNoOne hy.1
    have hn'3 : 3 ≤ n' := hb.1
    let k := n - n' - 1
    have hk1 : 1 ≤ k := by omega
    have hn'k : n' + k = n - 1 := by omega
    have hs'_card : (sites τ).card = s' := hy.2.2
    have hidx_lt : s - 2 < (sites τ).card := by rw [hs'_card]; have := hs'.1; omega
    let a := ((sites τ).orderIsoOfFin rfl ⟨s - 2, hidx_lt⟩).1
    have hoa := orderIsoOfFin_sites_bounds hy.1 hy.2.1 hs'_card hs3 hs'.1
    have hza : z ≤ a := hoa.2.1
    have han' : a < n' := hoa.2.2.1
    have ha1 : 1 ≤ a := by omega
    let σ' := case23Insert hn'k a ha1 han' τ
    have hpref := case23Insert_pref hn'k a ha1 han' τ
    have hmid := case23Insert_mid hn'k a ha1 han' τ
    have hsuf := case23Insert_suf hn'k a ha1 han' τ
    have hcomm := case23_common_props hn hz2 hzn hk1 hn'k hza han' hy.1 hy.2.1 hoa.1
      hpref hmid hsuf
    let σ := pushCast (by omega : 1 ≤ n) σ'
    have hones : onesCount (unpushPred (by omega : 1 ≤ n) σ) = k := by
      dsimp only [σ]; rw [unpushPred_pushCast]; exact hcomm.2.2.2.2.2.2.2.1
    have hn'_eq : n - onesCount (unpushPred (by omega : 1 ≤ n) σ) - 1 = n' := by
      rw [hones]; omega
    have hfirst : firstOneIdx (by omega : 1 ≤ n) σ = a := by
      refine firstOneIdx_eq_of_block (by omega) hk1 (by omega) (fun j hj ↦ ?_) hmid
      let j' : Fin n' := ⟨j.val, lt_trans hj han'⟩
      rw [hpref j' hj]
      exact fun h1 ↦ hτA.2.2 (mem_vals.mpr ⟨j', h1⟩)
    have hunp : unpushPred (by omega : 1 ≤ n) σ = σ' := unpushPred_pushCast _ _
    have hunp_val : ∀ j : Fin (n - 1),
        (unpushPred (by omega : 1 ≤ n) σ j).val = (σ' j).val :=
      fun j ↦ congrArg (fun f : InversionSeq (n - 1) ↦ (f j).val) hunp
    have hτ_val : ∀ i : Fin n',
        (case23Tau (by omega : 1 ≤ n) σ ⟨i.val, by rw [hn'_eq]; exact i.isLt⟩).val =
          (τ i).val := fun i ↦ by
      dsimp [case23Tau]
      rw [hfirst]
      split_ifs with hlt
      · have hpi := hpref i hlt
        have heqi : (⟨(⟨i.val, by rw [hn'_eq]; exact i.isLt⟩ :
            Fin (n - onesCount (unpushPred (by omega) σ) - 1)).val, by omega⟩ :
            Fin (n - 1)) = ⟨i.val, by omega⟩ := Fin.ext rfl
        change (unpushPred (by omega : 1 ≤ n) σ _).val = (τ i).val
        rw [heqi, hunp_val ⟨i.val, by omega⟩, hpi]
      · have hs := hsuf i (by omega)
        have heq : (⟨(⟨i.val, by rw [hn'_eq]; exact i.isLt⟩ :
            Fin (n - onesCount (unpushPred (by omega) σ) - 1)).val +
            onesCount (unpushPred (by omega) σ), by omega⟩ : Fin (n - 1)) =
            ⟨i.val + k, by omega⟩ := Fin.ext (by dsimp; rw [hones])
        change min (unpushPred (by omega : 1 ≤ n) σ _).val i.val = (τ i).val
        rw [heq, hunp_val ⟨i.val + k, by omega⟩, hs, min_eq_left (val_le_coe τ i)]
    have hτ_eq : case23Tau (by omega : 1 ≤ n) σ = castSeq hn'_eq.symm τ := by
      ext i
      have h1 := hτ_val (i.cast hn'_eq)
      simpa [val_castSeq] using h1
    have hs'_eq : (sites (case23Tau (by omega : 1 ≤ n) σ)).card = s' := by
      rw [hτ_eq, sites_castSeq, hs'_card]
    exact sigma_eq_case23 (Subtype.ext hn'_eq) hs'_eq hτ_val

/-- Cardinality of Case 2.3 (`\chi(s ≥ 3) ∑_{n' ≤ n-2} ∑_{s' ≥ s} \mathfrak b_{n', z-1, s'}`). -/
theorem card_case23 {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    Fintype.card {σ : InversionSeq n //
      σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase23 hn hz2 hzn σ} =
      if 3 ≤ s then
        ∑ n' ∈ Finset.Icc 0 (n - 2), ∑ s' ∈ Finset.Icc s (n' + 1),
          bCardTriple n' (z - 1) s'
      else 0 := by
  split_ifs with hs3
  · let eIcc : (Σ n' : {n' : ℕ // n' ≤ n - 2}, Σ s' : {s' : ℕ // s ≤ s' ∧ s' ≤ n'.1 + 1},
        {τ : InversionSeq n'.1 // τ ∈ nonConstNoOneZerosSitesFinset n'.1 (z - 1) s'.1}) ≃
        Σ n' : Finset.Icc 0 (n - 2), Σ s' : Finset.Icc s (n'.1 + 1),
          {τ : InversionSeq n'.1 // τ ∈ nonConstNoOneZerosSitesFinset n'.1 (z - 1) s'.1} :=
      { toFun := fun x ↦ ⟨⟨x.1.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, x.1.2⟩⟩,
          ⟨x.2.1.1, Finset.mem_Icc.mpr x.2.1.2⟩, x.2.2⟩
        invFun := fun y ↦ ⟨⟨y.1.1, (Finset.mem_Icc.mp y.1.2).2⟩,
          ⟨y.2.1.1, Finset.mem_Icc.mp y.2.1.2⟩, y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard : ∀ (n' s' : ℕ) (inst : Fintype {τ : InversionSeq n' //
        τ ∈ nonConstNoOneZerosSitesFinset n' (z - 1) s'}),
        @Fintype.card _ inst = bCardTriple n' (z - 1) s' := fun n' s' inst ↦ by
      rw [bCardTriple_def, ← Fintype.card_coe]
    have hinner : ∀ (n' : ℕ) (inst : Fintype (Σ s' : Finset.Icc s (n' + 1),
        {τ : InversionSeq n' // τ ∈ nonConstNoOneZerosSitesFinset n' (z - 1) s'.1})),
        @Fintype.card _ inst =
          ∑ s' ∈ Finset.Icc s (n' + 1), bCardTriple n' (z - 1) s' := fun n' inst ↦ by
      let instF : ∀ s' : Finset.Icc s (n' + 1), Fintype {τ : InversionSeq n' //
          τ ∈ nonConstNoOneZerosSitesFinset n' (z - 1) s'.1} :=
        fun s' ↦ Finset.Subtype.fintype (nonConstNoOneZerosSitesFinset n' (z - 1) s'.1)
      calc
        @Fintype.card _ inst
          = @Fintype.card _ (@Sigma.instFintype _ _ instF _) :=
            @Fintype.card_congr _ _ inst (@Sigma.instFintype _ _ instF _) (Equiv.refl _)
        _ = ∑ s' : Finset.Icc s (n' + 1), @Fintype.card _ (instF s') :=
            @Fintype.card_sigma _ _ _ instF
        _ = ∑ s' : Finset.Icc s (n' + 1), bCardTriple n' (z - 1) s'.1 :=
            Finset.sum_congr rfl fun s' _ ↦ hcard n' s'.1 (instF s')
        _ = ∑ s' ∈ Finset.Icc s (n' + 1), bCardTriple n' (z - 1) s' :=
            Finset.sum_coe_sort (Finset.Icc s (n' + 1)) (fun s' ↦ bCardTriple n' (z - 1) s')
    let instN : ∀ n' : Finset.Icc 0 (n - 2), Fintype (Σ s' : Finset.Icc s (n'.1 + 1),
        {τ : InversionSeq n'.1 // τ ∈ nonConstNoOneZerosSitesFinset n'.1 (z - 1) s'.1}) :=
      fun n' ↦ @Sigma.instFintype _ _
        (fun s' ↦ Finset.Subtype.fintype (nonConstNoOneZerosSitesFinset n'.1 (z - 1) s'.1)) _
    calc
      Fintype.card {σ : InversionSeq n //
          σ ∈ nonConstNoOneZerosSitesFinset n z s ∧ IsCase23 hn hz2 hzn σ}
        = @Fintype.card _ (@Sigma.instFintype _ _ instN _) :=
          @Fintype.card_congr _ _ _ (@Sigma.instFintype _ _ instN _)
            ((case23Equiv hn hz2 hzn hs3).trans eIcc)
      _ = ∑ n' : Finset.Icc 0 (n - 2), @Fintype.card _ (instN n') :=
          @Fintype.card_sigma _ _ _ instN
      _ = ∑ n' : Finset.Icc 0 (n - 2),
            ∑ s' ∈ Finset.Icc s (n'.1 + 1), bCardTriple n'.1 (z - 1) s' :=
          Finset.sum_congr rfl fun n' _ ↦ hinner n'.1 (instN n')
      _ = ∑ n' ∈ Finset.Icc 0 (n - 2),
            ∑ s' ∈ Finset.Icc s (n' + 1), bCardTriple n' (z - 1) s' :=
          Finset.sum_coe_sort (Finset.Icc 0 (n - 2))
            (fun n' ↦ ∑ s' ∈ Finset.Icc s (n' + 1), bCardTriple n' (z - 1) s')
  · exact @Fintype.card_eq_zero _ _ (case23_empty_of_lt_three hn hz2 hzn (by omega))

end Case23

/-! ### 2. Support identities and Lemma 10 (`lem010+102`, `main.tex:408-418`) -/

section Lemma10

/-- Outside `3 ≤ n`, `2 ≤ z ≤ n - 1`, we have `\mathfrak b_{n,z} = 0`. -/
theorem bZerosCard_eq_zero_of_not_mem {n z : ℕ} (h : ¬ (3 ≤ n ∧ 2 ≤ z ∧ z ≤ n - 1)) :
    bZerosCard n z = 0 := by
  rw [bZerosCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hmem
  rw [mem_nonConstNoOneZerosFinset] at hmem
  obtain ⟨hn3, hz2, hzn, _, _⟩ := bounds_of_isNonConstNoOne hmem.1
  rw [hmem.2] at hz2 hzn
  exact h ⟨hn3, hz2, hzn⟩

/-- Expresses `\mathfrak b_{n,z}` as the sum of `\mathfrak b_{n,z,s}` over `s < n + 2`. -/
theorem bZerosCard_eq_sum_bCardTriple (n z : ℕ) :
    bZerosCard n z = ∑ s ∈ Finset.range (n + 2), bCardTriple n z s := by
  rw [bZerosCard_def, Finset.card_eq_sum_card_fiberwise
    (f := fun σ : InversionSeq n ↦ (sites σ).card)
    (t := Finset.range (n + 2)) (fun σ hσ ↦ by
      rw [Finset.mem_coe, mem_nonConstNoOneZerosFinset] at hσ
      have hb := bounds_of_isNonConstNoOne hσ.1
      rw [Finset.mem_coe, Finset.mem_range]; dsimp; omega)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [bCardTriple_def]
  congr 1
  ext σ
  simp only [Finset.mem_filter, mem_nonConstNoOneZerosFinset, mem_nonConstNoOneZerosSitesFinset]
  tauto

/-- Expresses `\mathfrak b_{n,z}` as the sum of `\mathfrak b_{n,z,s}` over `s ∈ [0, n + 1]`. -/
theorem bZerosCard_eq_sum_bCardTriple_Icc (n z : ℕ) :
    bZerosCard n z = ∑ s ∈ Finset.Icc 0 (n + 1), bCardTriple n z s := by
  rw [bZerosCard_eq_sum_bCardTriple]
  congr 1
  ext s
  simp only [Finset.mem_range, Finset.mem_Icc]
  omega

/-- Expresses `\mathfrak b_n` as the sum of `\mathfrak b_{n,z}` over `z < n + 1`. -/
theorem bCard_eq_sum_bZerosCard (n : ℕ) :
    bCard n = ∑ z ∈ Finset.range (n + 1), bZerosCard n z := by
  rw [bCard_def, Finset.card_eq_sum_card_fiberwise
    (f := fun σ : InversionSeq n ↦ (zeros σ).card)
    (t := Finset.range (n + 1)) (fun σ hσ ↦ by
      rw [Finset.mem_coe, mem_nonConstNoOneFinset] at hσ
      have hb := bounds_of_isNonConstNoOne hσ
      rw [Finset.mem_coe, Finset.mem_range]; dsimp; omega)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [bZerosCard_def]
  congr 1
  ext σ
  simp only [Finset.mem_filter, mem_nonConstNoOneFinset, mem_nonConstNoOneZerosFinset]

/-- Lemma 10 (`lem010+102`, `main.tex:408-418`): recurrence for `\mathfrak b_{n,z,s}`. -/
theorem lem010_102 (n z s : ℕ) :
    bCardTriple n z s =
      if 3 ≤ n ∧ 2 ≤ z ∧ z ≤ n - 1 ∧ 2 ≤ s ∧ s ≤ n - z + 1 then
        bCardTriple (n - 1) (z - 1) s +
          (if z + s = n + 1 then 1 else 0) +
          (if s = 2 then ∑ z' ∈ Finset.Icc z (n - 1), bZerosCard (n - 1) z' else 0) +
          (∑ k ∈ Finset.Icc 1 (n - 1), bCardTriple (n - k - 1) (z - 1) (s - k)) +
          (if 3 ≤ s then
            ∑ n' ∈ Finset.Icc 0 (n - 2), ∑ s' ∈ Finset.Icc s (n' + 1),
              bCardTriple n' (z - 1) s'
           else 0)
      else 0 := by
  by_cases h : 3 ≤ n ∧ 2 ≤ z ∧ z ≤ n - 1 ∧ 2 ≤ s ∧ s ≤ n - z + 1
  · rw [ite_eq_left h]
    obtain ⟨hn, hz2, hzn, _, _⟩ := h
    rw [bCardTriple_eq_sum_cases hn hz2 hzn, card_case1 hn hz2 hzn, card_case211 hn hz2 hzn,
      card_case212 hn hz2 hzn, card_case22 hn hz2 hzn, card_case23 hn hz2 hzn]
    have hsum22 :
        ∑ k ∈ Finset.Icc 1 (min (n - 1) s), bCardTriple (n - k - 1) (z - 1) (s - k) =
          ∑ k ∈ Finset.Icc 1 (n - 1), bCardTriple (n - k - 1) (z - 1) (s - k) := by
      refine Finset.sum_subset (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk ⊢; omega) (fun k hk1 hk2 ↦ ?_)
      simp only [Finset.mem_Icc, not_and, not_le] at hk1 hk2
      have hsk : s < k := by omega
      exact bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega)
    rw [hsum22]
  · rw [ite_eq_right h]
    exact bCardTriple_eq_zero_of_not_mem h

/-- Unwrapped Lemma 10 recurrence inside the support `3 ≤ n`, `2 ≤ z ≤ n - 1`,
`2 ≤ s ≤ n - z + 1`. -/
theorem lem010_102_of_bounds {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1)
    (hs2 : 2 ≤ s) (hsn : s ≤ n - z + 1) :
    bCardTriple n z s =
      bCardTriple (n - 1) (z - 1) s +
        (if z + s = n + 1 then 1 else 0) +
        (if s = 2 then ∑ z' ∈ Finset.Icc z (n - 1), bZerosCard (n - 1) z' else 0) +
        (∑ k ∈ Finset.Icc 1 (n - 1), bCardTriple (n - k - 1) (z - 1) (s - k)) +
        (if 3 ≤ s then
          ∑ n' ∈ Finset.Icc 0 (n - 2), ∑ s' ∈ Finset.Icc s (n' + 1),
            bCardTriple n' (z - 1) s'
         else 0) := by
  rw [lem010_102 n z s, ite_eq_left ⟨hn, hz2, hzn, hs2, hsn⟩]

/-- Lemma 10 recurrence for all `n ≥ 3`, `z ≥ 2`, `s ≥ 2` without requiring `z ≤ n - 1` or
`s ≤ n - z + 1` (terms outside the support vanish automatically). -/
theorem lem010_102_of_three_le {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hs2 : 2 ≤ s) :
    bCardTriple n z s =
      bCardTriple (n - 1) (z - 1) s +
        (if z + s = n + 1 then 1 else 0) +
        (if s = 2 then ∑ z' ∈ Finset.Icc z (n - 1), bZerosCard (n - 1) z' else 0) +
        (∑ k ∈ Finset.Icc 1 (n - 1), bCardTriple (n - k - 1) (z - 1) (s - k)) +
        (if 3 ≤ s then
          ∑ n' ∈ Finset.Icc 0 (n - 2), ∑ s' ∈ Finset.Icc s (n' + 1),
            bCardTriple n' (z - 1) s'
         else 0) := by
  by_cases h : z ≤ n - 1 ∧ s ≤ n - z + 1
  · exact lem010_102_of_bounds hn hz2 h.1 hs2 h.2
  · have hlhs : bCardTriple n z s = 0 :=
      bCardTriple_eq_zero_of_not_mem (fun hc ↦ h ⟨hc.2.2.1, hc.2.2.2.2⟩)
    have ht1 : bCardTriple (n - 1) (z - 1) s = 0 :=
      bCardTriple_eq_zero_of_not_mem (fun hc ↦ h ⟨by omega, by omega⟩)
    have ht2 : (if z + s = n + 1 then 1 else 0) = 0 :=
      ite_eq_right_iff.mpr fun heq ↦ absurd (show z ≤ n - 1 ∧ s ≤ n - z + 1 by omega) h
    have ht3 : (if s = 2 then ∑ z' ∈ Finset.Icc z (n - 1), bZerosCard (n - 1) z' else 0) = 0 := by
      split_ifs with hs
      · refine Finset.sum_eq_zero fun z' hz' ↦ ?_
        rw [Finset.mem_Icc] at hz'
        exact bZerosCard_eq_zero_of_not_mem (fun hc ↦ h ⟨by omega, by omega⟩)
      · rfl
    have ht4 : ∑ k ∈ Finset.Icc 1 (n - 1), bCardTriple (n - k - 1) (z - 1) (s - k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact bCardTriple_eq_zero_of_not_mem (fun hc ↦ h ⟨by omega, by omega⟩)
    have ht5 : (if 3 ≤ s then
        ∑ n' ∈ Finset.Icc 0 (n - 2), ∑ s' ∈ Finset.Icc s (n' + 1),
          bCardTriple n' (z - 1) s' else 0) = 0 := by
      split_ifs with hs3
      · refine Finset.sum_eq_zero fun n' hn' ↦ Finset.sum_eq_zero fun s' hs' ↦ ?_
        rw [Finset.mem_Icc] at hn' hs'
        exact bCardTriple_eq_zero_of_not_mem (fun hc ↦ h ⟨by omega, by omega⟩)
      · rfl
    rw [hlhs, ht1, ht2, ht3, ht4, ht5]

/-- Support-extended variant of Lemma 10 extending `z'` to `n`, `k` to `min (n - 1) s` or `n`,
and `s'` to `n + 1` for term-by-term generating-function extraction. -/
theorem lem010_102_of_three_le_extended {n z s : ℕ} (hn : 3 ≤ n) (hz2 : 2 ≤ z) (hs2 : 2 ≤ s) :
    bCardTriple n z s =
      bCardTriple (n - 1) (z - 1) s +
        (if z + s = n + 1 then 1 else 0) +
        (if s = 2 then ∑ z' ∈ Finset.Icc z n, bZerosCard (n - 1) z' else 0) +
        (∑ k ∈ Finset.Icc 1 n, bCardTriple (n - k - 1) (z - 1) (s - k)) +
        (if 3 ≤ s then
          ∑ n' ∈ Finset.Icc 0 (n - 2), ∑ s' ∈ Finset.Icc s (n + 1),
            bCardTriple n' (z - 1) s'
         else 0) := by
  rw [lem010_102_of_three_le hn hz2 hs2]
  have h3 : (if s = 2 then ∑ z' ∈ Finset.Icc z (n - 1), bZerosCard (n - 1) z' else 0) =
      if s = 2 then ∑ z' ∈ Finset.Icc z n, bZerosCard (n - 1) z' else 0 := by
    split_ifs with hs
    · refine Finset.sum_subset (fun z' hz' ↦ by
        simp only [Finset.mem_Icc] at hz' ⊢; omega) (fun z' hz1 hz2' ↦ ?_)
      simp only [Finset.mem_Icc, not_and, not_le] at hz1 hz2'
      exact bZerosCard_eq_zero_of_not_mem (fun hc ↦ by omega)
    · rfl
  have h4 : ∑ k ∈ Finset.Icc 1 (n - 1), bCardTriple (n - k - 1) (z - 1) (s - k) =
      ∑ k ∈ Finset.Icc 1 n, bCardTriple (n - k - 1) (z - 1) (s - k) := by
    refine Finset.sum_subset (fun k hk ↦ by
      simp only [Finset.mem_Icc] at hk ⊢; omega) (fun k hk1 hk2 ↦ ?_)
    simp only [Finset.mem_Icc, not_and, not_le] at hk1 hk2
    exact bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega)
  have h5 : (if 3 ≤ s then
        ∑ n' ∈ Finset.Icc 0 (n - 2), ∑ s' ∈ Finset.Icc s (n' + 1),
          bCardTriple n' (z - 1) s' else 0) =
      if 3 ≤ s then
        ∑ n' ∈ Finset.Icc 0 (n - 2), ∑ s' ∈ Finset.Icc s (n + 1),
          bCardTriple n' (z - 1) s' else 0 := by
    split_ifs with hs3
    · refine Finset.sum_congr rfl fun n' hn' ↦ ?_
      rw [Finset.mem_Icc] at hn'
      refine Finset.sum_subset (fun s' hs' ↦ by
        simp only [Finset.mem_Icc] at hs' ⊢; omega) (fun s' hs1 hs2' ↦ ?_)
      simp only [Finset.mem_Icc, not_and, not_le] at hs1 hs2'
      exact bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega)
    · rfl
  rw [h3, h4, h5]

end Lemma10

end Papers.arxiv_2411_05726
