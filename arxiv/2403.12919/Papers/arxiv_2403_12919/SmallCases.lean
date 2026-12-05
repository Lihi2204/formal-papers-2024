/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Suyun Jiang, Hong Liu and Maya
   Sankar, "Generalized Ramsey--Tur\'an density for cliques", arXiv:2403.12919 (v1),
   https://arxiv.org/abs/2403.12919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12919.WeightedBasic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Parameter Cases for Extremal Weighted Graphs

Formalization of Section 4.2 ("The Remaining Positive Results") of Gao–Jiang–Liu–Sankar,
*Generalized Ramsey–Turán density for cliques*: characterizing the optimal $(b, a)$-partition
parameters for $t = s + 2$, $s = 3$ ($t \ge 6$), and $s = 4$ ($t \ge 7$).

## Main declarations

- `RamseyTuran.admitsWeightedPartition_of_eq_add_two`: for $s \ge 3$ and $t = s + 2$, a
  $(b, a)$-partition with $a + b = t - 1$ forces $a = 1$ and $b = s$.
- `RamseyTuran.b_eq_max_of_s_eq_three`: for $s = 3$ and $t \ge 6$, a minimum-order extremal
  $\mathcal{K}_t$-free weighted graph with a $(b, a)$-partition and $a + b = t - 1$ satisfies
  $b = \max(3, \lfloor t / 2 \rfloor)$ and $a = t - 1 - b$.
- `RamseyTuran.b_eq_max_of_s_eq_four`: for $s = 4$ and $t \ge 7$, an extremal
  $\mathcal{K}_t$-free weighted graph with a $(b, a)$-partition and $a + b = t - 1$ satisfies
  $b = \max(4, \lfloor t / 2 \rfloor)$ and $a = t - 1 - b$.

## Source correspondence

Corresponds to `main.tex`, Section 4.2 (`\label{sec:case 2}`,
lines 1395–1646):
- Lemma 4.2 (lines 1400–1406): `RamseyTuran.admitsWeightedPartition_of_eq_add_two`.
- Lemma 4.3 (lines 1411–1433): `RamseyTuran.b_eq_max_of_s_eq_three`.
- Lemma 4.4 (lines 1435–1646): `RamseyTuran.b_eq_max_of_s_eq_four`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2403_12919

namespace RamseyTuran

/-! ### 1. Case $t = s + 2$ -/

/-- For $s \ge 3$ and $t = s + 2$, any weighted graph admitting a $(b, a)$-partition with
$a + b = t - 1$ has $a = 1$ and $b = s$. -/
theorem admitsWeightedPartition_of_eq_add_two {V : Type*} [Fintype V] {R : WeightedGraph V}
    {s t b a : ℕ} (hs : 3 ≤ s) (ht : t = s + 2)
    (hpart : R.AdmitsWeightedPartition s b a) (hab : a + b = t - 1) :
    a = 1 ∧ b = s ∧ R.AdmitsWeightedPartition s s 1 := by
  have hpart' := (WeightedGraph.admitsWeightedPartition_iff R s b a).mp hpart
  have hsb : s ≤ b := hpart'.2.1
  have ha1 : 1 ≤ a := hpart'.2.2.1
  have ha_eq : a = 1 := by omega
  have hb_eq : b = s := by omega
  refine ⟨ha_eq, hb_eq, ?_⟩
  subst ha_eq; subst hb_eq; exact hpart

/-! ### 2. Case $s = 3$ and $t \ge 6$ -/

section CaseThree

private noncomputable def flipPairGraph {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (u v x y : V) (hxy : x ≠ y) : WeightedGraph V where
  vWeight := R.vWeight
  eWeight p q :=
    if (p = u ∧ q = v) ∨ (p = v ∧ q = u) then 0
    else if (p = x ∧ q = y) ∨ (p = y ∧ q = x) then 1
    else R.eWeight p q
  vWeight_nonneg := R.vWeight_nonneg
  sum_vWeight := R.sum_vWeight
  eWeight_nonneg p q := by
    split_ifs <;> first | exact R.eWeight_nonneg p q | norm_num
  eWeight_le_one p q := by
    split_ifs <;> first | exact R.eWeight_le_one p q | norm_num
  eWeight_symm p q := by
    have huv : ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) ↔ ((q = u ∧ p = v) ∨ (q = v ∧ p = u)) := by
      tauto
    have hxy_iff :
        ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) ↔ ((q = x ∧ p = y) ∨ (q = y ∧ p = x)) := by
      tauto
    by_cases h1 : (p = u ∧ q = v) ∨ (p = v ∧ q = u)
    · have h1' := huv.mp h1; simp [h1, h1']
    · have h1' := mt huv.mpr h1
      by_cases h2 : (p = x ∧ q = y) ∨ (p = y ∧ q = x)
      · have h2' := hxy_iff.mp h2; simp [h1, h1', h2, h2']
      · have h2' := mt hxy_iff.mpr h2; simp [h1, h1', h2, h2', R.eWeight_symm]
  eWeight_self p := by
    split_ifs with h1 h2
    · rfl
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hxy
    · exact R.eWeight_self p

private lemma flipPairGraph_eWeight_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {R : WeightedGraph V} {u v x y p q : V} (hxy_ne : x ≠ y)
    (huv : ¬ ((p = u ∧ q = v) ∨ (p = v ∧ q = u)))
    (hxy : ¬ ((p = x ∧ q = y) ∨ (p = y ∧ q = x))) :
    (flipPairGraph R u v x y hxy_ne).eWeight p q = R.eWeight p q := by
  simp [flipPairGraph, huv, hxy]

private lemma edgeProdOn_flipPairGraph {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {u v x y : V} (huv_ne : u ≠ v) (hxy_ne : x ≠ y)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (hxy_ew : R.eWeight x y = 1 / 2) {A : Finset V} :
    (flipPairGraph R u v x y hxy_ne).edgeProdOn A =
      if ({u, v} : Finset V) ⊆ A then 0
      else if ({x, y} : Finset V) ⊆ A then 2 * R.edgeProdOn A
      else R.edgeProdOn A := by
  let R' := flipPairGraph R u v x y hxy_ne
  by_cases hAuv : ({u, v} : Finset V) ⊆ A
  · simp only [hAuv, ↓reduceIte, WeightedGraph.edgeProdOn_def]
    refine prod_eq_zero (i := s(u, v)) ?_ ?_
    · exact mem_image.mpr ⟨(u, v),
        mem_offDiag.mpr ⟨hAuv (by simp), hAuv (by simp), huv_ne⟩, rfl⟩
    · simp [flipPairGraph]
  · simp only [hAuv, ↓reduceIte]
    have hnot_uv : ∀ p ∈ A, ∀ q ∈ A, ¬ ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) := by
      intro p hp q hq h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hAuv (insert_subset hp (singleton_subset_iff.mpr hq))
      · exact hAuv (insert_subset hq (singleton_subset_iff.mpr hp))
    by_cases hAxy : ({x, y} : Finset V) ⊆ A
    · simp only [hAxy, ↓reduceIte, WeightedGraph.edgeProdOn_def]
      set E := A.offDiag.image (fun p ↦ s(p.1, p.2))
      have hxyE : s(x, y) ∈ E := mem_image.mpr
        ⟨(x, y), mem_offDiag.mpr ⟨hAxy (by simp), hAxy (by simp), hxy_ne⟩, rfl⟩
      rw [← mul_prod_erase E _ hxyE, ← mul_prod_erase E _ hxyE]
      have h1 : Sym2.lift ⟨R'.eWeight, R'.eWeight_symm⟩ s(x, y) = 1 := by
        change R'.eWeight x y = 1
        simp [R', flipPairGraph, hux.symm, huy.symm, hvx.symm, hvy.symm]
      have h2 : Sym2.lift ⟨R.eWeight, R.eWeight_symm⟩ s(x, y) = 1 / 2 := hxy_ew
      have hrest : ∏ e ∈ E.erase s(x, y), Sym2.lift ⟨R'.eWeight, R'.eWeight_symm⟩ e =
          ∏ e ∈ E.erase s(x, y), Sym2.lift ⟨R.eWeight, R.eWeight_symm⟩ e := by
        refine prod_congr rfl fun e he ↦ ?_
        have hne_xy : e ≠ s(x, y) := ne_of_mem_erase he
        rcases mem_image.mp (mem_of_mem_erase he) with ⟨⟨p, q⟩, hpq, rfl⟩
        rw [mem_offDiag] at hpq
        change R'.eWeight p q = R.eWeight p q
        refine flipPairGraph_eWeight_of_ne hxy_ne (hnot_uv p hpq.1 q hpq.2.1) ?_
        intro h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_xy rfl
        · exact hne_xy Sym2.eq_swap
      rw [h1, h2, hrest]; ring
    · simp only [hAxy, ↓reduceIte, WeightedGraph.edgeProdOn_def]
      refine prod_congr rfl fun e he ↦ ?_
      rcases mem_image.mp he with ⟨⟨p, q⟩, hpq, rfl⟩
      rw [mem_offDiag] at hpq
      change R'.eWeight p q = R.eWeight p q
      refine flipPairGraph_eWeight_of_ne hxy_ne (hnot_uv p hpq.1 q hpq.2.1) ?_
      intro h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hAxy (insert_subset hpq.1 (singleton_subset_iff.mpr hpq.2.1))
      · exact hAxy (insert_subset hpq.2.1 (singleton_subset_iff.mpr hpq.1))

private lemma s_eq_three_contradiction {t b a : ℕ} (R : WeightedGraph (Fin b))
    (hmin : IsMinOrderExtremal R 3 t) (hab : a + b = t - 1) (hb3 : 3 ≤ b)
    {B : Fin a → Finset (Fin b)} (hB : R.HasBlockPartition a B)
    {i j : Fin a} (hij : i ≠ j) {u v x y : Fin b} (huv : u ≠ v) (hxy : x ≠ y)
    (hBi : B i = {u, v}) (hBj : B j = {x, y})
    (hcle : R.cliqueDensityContaining 3 {u, v} ≤ R.cliqueDensityContaining 3 {x, y}) : False := by
  classical
  have hdisj : Disjoint ({u, v} : Finset (Fin b)) {x, y} := hBi ▸ hBj ▸ hB.2.1 i j hij
  have hux : u ≠ x := fun h ↦ by
    subst h; exact disjoint_left.mp hdisj (mem_insert_self _ _) (mem_insert_self _ _)
  have huy : u ≠ y := fun h ↦ by
    subst h
    exact disjoint_left.mp hdisj (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
  have hvx : v ≠ x := fun h ↦ by
    subst h
    exact disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
  have hvy : v ≠ y := fun h ↦ by
    subst h
    exact disjoint_left.mp hdisj
      (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
  have hxy_ew : R.eWeight x y = 1 / 2 :=
    hB.2.2.2.2.1 j x (hBj ▸ by simp) y (hBj ▸ by simp) hxy
  let R' := flipPairGraph R u v x y hxy
  have hdens : R.cliqueDensity 3 ≤ R'.cliqueDensity 3 := by
    have hsub : R'.cliqueDensity 3 - R.cliqueDensity 3 =
        R.cliqueDensityContaining 3 {x, y} - R.cliqueDensityContaining 3 {u, v} := by
      rw [R'.cliqueDensity_eq_factorial_mul_sum_powersetCard 3,
        R.cliqueDensity_eq_factorial_mul_sum_powersetCard 3,
        R.cliqueDensityContaining_eq_factorial_mul_sum_powersetCard 3 {x, y},
        R.cliqueDensityContaining_eq_factorial_mul_sum_powersetCard 3 {u, v},
        ← mul_sub, ← mul_sub, ← sum_sub_distrib]
      congr 1
      rw [sum_filter, sum_filter, ← sum_sub_distrib]
      refine sum_congr rfl fun A hA ↦ ?_
      have hAc : A.card = 3 := (mem_powersetCard.mp hA).2
      have hv_eq : ∏ p ∈ A, R'.vWeight p = ∏ p ∈ A, R.vWeight p := rfl
      rw [hv_eq, edgeProdOn_flipPairGraph R huv hxy hux huy hvx hvy hxy_ew]
      by_cases h1 : ({u, v} : Finset (Fin b)) ⊆ A
      · have h2 : ¬ ({x, y} : Finset (Fin b)) ⊆ A := fun h2 ↦ by
          have hunion : ({u, v} ∪ {x, y} : Finset (Fin b)) ⊆ A := union_subset h1 h2
          have hc4 : ({u, v} ∪ {x, y} : Finset (Fin b)).card = 4 := by
            rw [card_union_of_disjoint hdisj, card_pair huv, card_pair hxy]
          have := card_le_card hunion
          omega
        simp [h1, h2]
      · by_cases h2 : ({x, y} : Finset (Fin b)) ⊆ A
        · simp [h1, h2]; ring
        · simp [h1, h2]
    linarith
  have hfree' : R'.IsWeightedCliqueFree t := by
    intro S₁ S₂ hwc
    have hS₁ : S₁.card ≤ b - 1 := by
      by_cases hu : u ∈ S₁
      · have hv : v ∉ S₁ := fun hv ↦ by
          have hgt := (hwc.2.2.2.2.1 hu hv huv).2
          simp [R', flipPairGraph] at hgt
        exact (card_le_card (subset_erase.mpr ⟨subset_univ S₁, hv⟩)).trans_eq
          (by rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin])
      · exact (card_le_card (subset_erase.mpr ⟨subset_univ S₁, hu⟩)).trans_eq
          (by rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin])
    have hS₂ : S₂.card ≤ a + 1 := by
      choose part hpart using fun z : Fin b ↦ hB.2.2.1 z
      have hinj : ∀ z₁ ∈ S₂.erase x, ∀ z₂ ∈ S₂.erase x, part z₁ = part z₂ → z₁ = z₂ := by
        intro z₁ hz₁ z₂ hz₂ hpeq
        by_contra hne
        have hgt := (hwc.2.2.2.2.2 (mem_of_mem_erase hz₁) (mem_of_mem_erase hz₂) hne).2
        have hew : R.eWeight z₁ z₂ = 1 / 2 :=
          hB.2.2.2.2.1 (part z₁) z₁ (hpart z₁) z₂ (hpeq ▸ hpart z₂) hne
        have hnot1 : ¬ ((z₁ = u ∧ z₂ = v) ∨ (z₁ = v ∧ z₂ = u)) := by
          intro h
          have hz_ne : R'.eWeight z₁ z₂ = 0 := by simp [R', flipPairGraph, h]
          have hgt0 := (hwc.2.2.2.2.1 (hwc.1 (mem_of_mem_erase hz₁))
            (hwc.1 (mem_of_mem_erase hz₂)) hne).2
          linarith
        have hnot2 : ¬ ((z₁ = x ∧ z₂ = y) ∨ (z₁ = y ∧ z₂ = x)) := by
          intro h
          rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact (ne_of_mem_erase hz₁) rfl
          · exact (ne_of_mem_erase hz₂) rfl
        rw [flipPairGraph_eWeight_of_ne hxy hnot1 hnot2, hew] at hgt
        linarith
      have hcard_er : (S₂.erase x).card ≤ a := by
        simpa [Fintype.card_fin] using card_le_card_of_injOn part
          (fun _ _ ↦ mem_coe.mpr (mem_univ _)) (fun z₁ hz₁ z₂ hz₂ h ↦ hinj z₁ hz₁ z₂ hz₂ h)
      by_cases hx : x ∈ S₂
      · have := card_erase_add_one hx; omega
      · rw [erase_eq_of_notMem hx] at hcard_er; omega
    have hsum := hwc.2.2.2.1
    omega
  have hmin' : IsMinOrderExtremal R' 3 t := by
    have hext' : R'.cliqueDensity 3 = weightedTuranDensity 3 t :=
      le_antisymm (cliqueDensity_le_weightedTuranDensity R' hfree')
        (hmin.2.1 ▸ hdens)
    exact ⟨hfree', hext', hmin.2.2⟩
  have hpos := hmin'.eWeight_pos huv
  simp [R', flipPairGraph] at hpos

/-- For $s = 3$ and $t \ge 6$, any minimum-order extremal $\mathcal{K}_t$-free weighted graph $R$
admitting a $(b, a)$-partition with $a + b = t - 1$ satisfies $b = \max(3, \lfloor t / 2 \rfloor)$
and $a = t - 1 - b$. -/
theorem b_eq_max_of_s_eq_three {t b a : ℕ} (ht : 6 ≤ t) (R : WeightedGraph (Fin b))
    (hmin : IsMinOrderExtremal R 3 t) (hpart : R.AdmitsWeightedPartition 3 b a)
    (hab : a + b = t - 1) :
    b = max 3 (t / 2) ∧ a = t - 1 - b := by
  classical
  rcases (WeightedGraph.admitsWeightedPartition_iff R 3 b a).mp hpart with
    ⟨_, hb3, _, _, _, B, hB, _, _, hA5⟩
  have ha2_le2 : 2 ≤ a ∧ ∀ i : Fin a, (B i).card ≤ 2 := by
    rcases (WeightedGraph.satisfiesA5_iff B 3).mp hA5 with ⟨rfl, hsz⟩ | ⟨ha2, hsz⟩
    · have := hB.sum_card_eq; rw [Fin.sum_univ_one, Fintype.card_fin, hsz 0] at this
      omega
    · exact ⟨ha2, fun i ↦ by simpa using hsz i⟩
  have hmax : max 3 (t / 2) = t / 2 := Nat.max_eq_right (by omega)
  suffices hb_eq : b = t / 2 by exact ⟨hb_eq.trans hmax.symm, by omega⟩
  by_contra hb_ne
  have hex_two : ∃ i j : Fin a, i ≠ j ∧ (B i).card = 2 ∧ (B j).card = 2 := by
    by_contra hno; push Not at hno
    by_cases hex1 : ∃ k : Fin a, (B k).card = 2
    · rcases hex1 with ⟨k, hk⟩
      have hrest : ∀ i : Fin a, i ≠ k → (B i).card = 1 := fun i hik ↦ by
        have h1 : 1 ≤ (B i).card := (hB.1 i).card_pos
        have h2 : (B i).card ≤ 2 := ha2_le2.2 i
        have hne : (B i).card ≠ 2 := fun hi2 ↦ hno i k hik hi2 hk
        omega
      have hsum := hB.sum_card_eq
      rw [Fintype.card_fin, ← add_sum_erase univ (fun i ↦ (B i).card) (mem_univ k),
        sum_congr rfl fun i hi ↦ hrest i (ne_of_mem_erase hi), sum_const,
        card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hk]
        at hsum
      have ha1 : 1 ≤ a := by omega
      omega
    · push Not at hex1
      have hall1 : ∀ i : Fin a, (B i).card = 1 := fun i ↦ by
        have h1 : 1 ≤ (B i).card := (hB.1 i).card_pos
        have h2 : (B i).card ≤ 2 := ha2_le2.2 i
        have hne : (B i).card ≠ 2 := hex1 i
        omega
      have hsum := hB.sum_card_eq
      rw [Fintype.card_fin, sum_congr rfl fun i _ ↦ hall1 i, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hsum
      omega
  rcases hex_two with ⟨i, j, hij, hBi_c, hBj_c⟩
  rcases card_eq_two.mp hBi_c with ⟨u, v, huv, hBi⟩
  rcases card_eq_two.mp hBj_c with ⟨x, y, hxy, hBj⟩
  rcases le_total (R.cliqueDensityContaining 3 {u, v})
      (R.cliqueDensityContaining 3 {x, y}) with hle | hle
  · exact s_eq_three_contradiction R hmin hab hb3 hB hij huv hxy hBi hBj hle
  · exact s_eq_three_contradiction R hmin hab hb3 hB hij.symm hxy huv hBj hBi hle

end CaseThree

/-! ### 3. Replacing a Block Union with a Complete Balanced Gadget -/

section ReplaceSubset

private noncomputable def replaceSubsetWithComplete {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (S : Finset V) (k : ℕ) (hk : 1 ≤ k) :
    WeightedGraph (Fin k ⊕ {v : V // v ∉ S}) where
  vWeight
    | Sum.inl _ => (∑ v ∈ S, R.vWeight v) / (k : ℝ)
    | Sum.inr v => R.vWeight v.1
  eWeight x y := match x, y with
    | Sum.inl c₁, Sum.inl c₂ => if c₁ = c₂ then 0 else 1
    | Sum.inl _, Sum.inr _ => 1
    | Sum.inr _, Sum.inl _ => 1
    | Sum.inr u, Sum.inr v => R.eWeight u.1 v.1
  vWeight_nonneg
    | Sum.inl _ => div_nonneg (sum_nonneg fun v _ ↦ R.vWeight_nonneg v) (Nat.cast_nonneg k)
    | Sum.inr v => R.vWeight_nonneg v.1
  sum_vWeight := by
    rw [Fintype.sum_sum_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hk0, show ∑ v : {v : V // v ∉ S}, R.vWeight v.1 =
        ∑ v ∈ Sᶜ, R.vWeight v from
      sum_bij (fun v _ ↦ v.1) (fun v _ ↦ mem_compl.mpr v.2) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, mem_compl.mp hv⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl),
      sum_add_sum_compl, R.sum_vWeight]
  eWeight_nonneg x y := by
    rcases x with c₁ | u <;> rcases y with c₂ | v
    · dsimp only; split_ifs <;> norm_num
    · norm_num
    · norm_num
    · exact R.eWeight_nonneg u.1 v.1
  eWeight_le_one x y := by
    rcases x with c₁ | u <;> rcases y with c₂ | v
    · dsimp only; split_ifs <;> norm_num
    · norm_num
    · norm_num
    · exact R.eWeight_le_one u.1 v.1
  eWeight_symm x y := by
    rcases x with c₁ | u <;> rcases y with c₂ | v
    · by_cases h : c₁ = c₂ <;> simp [h, Ne.symm]
    · rfl
    · rfl
    · exact R.eWeight_symm u.1 v.1
  eWeight_self x := by
    rcases x with c | u
    · simp
    · exact R.eWeight_self u.1

private lemma replaceSubsetWithComplete_isWeightedCliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    {R : WeightedGraph V} {a t : ℕ} {B : Fin a → Finset V} (hB : R.HasBlockPartition a B)
    (I : Finset (Fin a)) (k : ℕ) (hk : 1 ≤ k)
    (hbound : k + (Fintype.card V - (I.biUnion B).card) + (k + (a - I.card)) < t) :
    (replaceSubsetWithComplete R (I.biUnion B) k hk).IsWeightedCliqueFree t := by
  intro S₁ S₂ hwc
  have hS₁ : S₁.card ≤ k + (Fintype.card V - (I.biUnion B).card) := by
    have hle := card_le_univ S₁
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe] at hle
    exact hle
  let S := I.biUnion B
  let isInl : Fin k ⊕ {v : V // v ∉ S} → Bool := Sum.elim (fun _ ↦ true) (fun _ ↦ false)
  let C₂ := S₂.filter (fun x ↦ isInl x = true)
  let R₂ := S₂.filter (fun x ↦ isInl x = false)
  have hS₂_sum : S₂.card = C₂.card + R₂.card := by
    have h := card_filter_add_card_filter_not (fun x ↦ isInl x = true) (s := S₂)
    rw [show S₂.filter (fun x ↦ ¬ isInl x = true) = R₂ by
      ext x; simp [R₂, Bool.not_eq_true]] at h
    exact h.symm
  have hC₂ : C₂.card ≤ k := by
    have hsub : C₂ ⊆ (univ : Finset (Fin k)).image Sum.inl := fun x hx ↦ by
      rcases x with c | v
      · exact mem_image.mpr ⟨c, mem_univ c, rfl⟩
      · simp [C₂, isInl] at hx
    exact (card_le_card hsub).trans
      (by rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin])
  have hR₂ : R₂.card ≤ a - I.card := by
    choose part hpart using fun v : V ↦ hB.2.2.1 v
    let i₀ : Fin a := part R.nonempty_of_weightedGraph.some
    let f : Fin k ⊕ {v : V // v ∉ S} → Fin a := Sum.elim (fun _ ↦ i₀) (fun v ↦ part v.1)
    have hmaps : ∀ x ∈ R₂, f x ∈ (univ \ I : Finset (Fin a)) := fun x hx ↦ by
      rcases x with c | v
      · simp [R₂, isInl] at hx
      · refine mem_sdiff.mpr ⟨mem_univ _, fun hi ↦ v.2 ?_⟩
        exact mem_biUnion.mpr ⟨part v.1, hi, hpart v.1⟩
    have hinj : ∀ x ∈ R₂, ∀ y ∈ R₂, f x = f y → x = y := fun x hx y hy hxy ↦ by
      rcases x with c₁ | u; · simp [R₂, isInl] at hx
      rcases y with c₂ | v; · simp [R₂, isInl] at hy
      by_contra hne
      have hne' : u.1 ≠ v.1 := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
      have hgt := (hwc.2.2.2.2.2 (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne).2
      have hpeq : part u.1 = part v.1 := hxy
      have hew : R.eWeight u.1 v.1 = 1 / 2 :=
        hB.2.2.2.2.1 (part u.1) u.1 (hpart u.1) v.1 (hpeq ▸ hpart v.1) hne'
      change R.eWeight u.1 v.1 > 1 / 2 at hgt
      linarith
    have hle := card_le_card_of_injOn f (fun x hx ↦ mem_coe.mpr (hmaps x hx))
      (fun x hx y hy h ↦ hinj x hx y hy h)
    rwa [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin] at hle
  have hsum := hwc.2.2.2.1
  omega

private lemma cliqueDensitySub_replace_C {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (S : Finset V) (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    (replaceSubsetWithComplete R S k hk).cliqueDensitySub m
        ((univ : Finset (Fin k)).image Sum.inl) =
      (k.descFactorial m : ℝ) * ((∑ v ∈ S, R.vWeight v) / (k : ℝ)) ^ m := by
  let R' := replaceSubsetWithComplete R S k hk
  let C : Finset (Fin k ⊕ {v : V // v ∉ S}) := (univ : Finset (Fin k)).image Sum.inl
  rw [R'.cliqueDensitySub_eq_factorial_mul_sum_powersetCard m C]
  have hterm : ∀ A ∈ C.powersetCard m,
      (∏ x ∈ A, R'.vWeight x) * R'.edgeProdOn A = ((∑ v ∈ S, R.vWeight v) / (k : ℝ)) ^ m := by
    intro A hA
    obtain ⟨hAC, hAcard⟩ := mem_powersetCard.mp hA
    have hv : ∏ x ∈ A, R'.vWeight x = ((∑ v ∈ S, R.vWeight v) / (k : ℝ)) ^ m := by
      rw [prod_congr rfl fun x hx ↦ ?_, prod_const, hAcard]
      rcases mem_image.mp (hAC hx) with ⟨c, _, rfl⟩; rfl
    have he : R'.edgeProdOn A = 1 := by
      rw [R'.edgeProdOn_def]
      refine prod_eq_one fun e he ↦ ?_
      rcases mem_image.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
      rw [mem_offDiag] at hxy
      rcases mem_image.mp (hAC hxy.1) with ⟨c₁, _, rfl⟩
      rcases mem_image.mp (hAC hxy.2.1) with ⟨c₂, _, rfl⟩
      have hne : c₁ ≠ c₂ := fun h ↦ hxy.2.2 (congrArg Sum.inl h)
      change R'.eWeight (Sum.inl c₁) (Sum.inl c₂) = 1
      simp [R', replaceSubsetWithComplete, hne]
    rw [hv, he, mul_one]
  rw [sum_congr rfl hterm, sum_const, card_powersetCard,
    card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, show (m.factorial : ℝ) * (Nat.choose k m : ℝ) = (k.descFactorial m : ℝ) by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose k m).symm]

private lemma cliqueDensitySub_congr_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    {R₁ : WeightedGraph V₁} {R₂ : WeightedGraph V₂} {S₁ : Finset V₁} {S₂ : Finset V₂}
    (e : S₁ ≃ S₂)
    (hv : ∀ x : S₁, R₁.vWeight x.1 = R₂.vWeight (e x).1)
    (he : ∀ x y : S₁, R₁.eWeight x.1 y.1 = R₂.eWeight (e x).1 (e y).1) (m : ℕ) :
    R₁.cliqueDensitySub m S₁ = R₂.cliqueDensitySub m S₂ := by
  rw [R₁.cliqueDensitySub_def, R₂.cliqueDensitySub_def]
  refine sum_bij (fun σ hσ i ↦ (e ⟨σ i, (mem_filter.mp hσ).2 i⟩).1)
    (fun σ hσ ↦ mem_filter.mpr ⟨mem_univ _, fun i ↦ (e ⟨σ i, (mem_filter.mp hσ).2 i⟩).2⟩)
    (fun σ₁ h₁ σ₂ h₂ heq ↦ funext fun i ↦ by
      have h := congrFun heq i
      exact congrArg Subtype.val (e.injective (Subtype.ext h)))
    (fun τ hτ ↦ ⟨fun i ↦ (e.symm ⟨τ i, (mem_filter.mp hτ).2 i⟩).1,
      mem_filter.mpr ⟨mem_univ _, fun i ↦ (e.symm ⟨τ i, (mem_filter.mp hτ).2 i⟩).2⟩,
      funext fun i ↦ by simp⟩)
    (fun σ hσ ↦ ?_)
  simp only [WeightedGraph.cliqueTupleWeight_def]
  congr 1
  · exact prod_congr rfl fun i _ ↦ hv ⟨σ i, (mem_filter.mp hσ).2 i⟩
  · exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦
      he ⟨σ i, (mem_filter.mp hσ).2 i⟩ ⟨σ j, (mem_filter.mp hσ).2 j⟩

private lemma replaceSubsetWithComplete_cliqueDensity_four_lt
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (S T : Finset V) (k : ℕ) (hk : 1 ≤ k)
    (hedgeS : ∀ u ∈ S, ∀ v ∉ S, R.eWeight u v = 1)
    (hedgeT : ∀ u ∈ T, ∀ v ∉ S ∪ T, R.eWeight u v = 1)
    (hle : ∀ m ≤ 3, R.cliqueDensitySub m (S ∪ T) ≤
      (replaceSubsetWithComplete R S k hk).cliqueDensitySub m
        ((univ : Finset (Fin k)).image Sum.inl ∪ (T.subtype (fun v ↦ v ∉ S)).image Sum.inr))
    (hlt : R.cliqueDensitySub 4 (S ∪ T) <
      (replaceSubsetWithComplete R S k hk).cliqueDensitySub 4
        ((univ : Finset (Fin k)).image Sum.inl ∪ (T.subtype (fun v ↦ v ∉ S)).image Sum.inr)) :
    R.cliqueDensity 4 < (replaceSubsetWithComplete R S k hk).cliqueDensity 4 := by
  let R' := replaceSubsetWithComplete R S k hk
  let C : Finset (Fin k ⊕ {v : V // v ∉ S}) := (univ : Finset (Fin k)).image Sum.inl
  let T' : Finset (Fin k ⊕ {v : V // v ∉ S}) := (T.subtype (fun v ↦ v ∉ S)).image Sum.inr
  have hedgeST : ∀ u ∈ S ∪ T, ∀ v ∈ univ \ (S ∪ T), R.eWeight u v = 1 := fun u hu v hv ↦ by
    have hv' : v ∉ S ∪ T := (mem_sdiff.mp hv).2
    rcases mem_union.mp hu with huS | huT
    · exact hedgeS u huS v (fun h ↦ hv' (mem_union_left T h))
    · exact hedgeT u huT v hv'
  have hedge' : ∀ u ∈ C ∪ T', ∀ v ∈ univ \ (C ∪ T'), R'.eWeight u v = 1 := fun u hu v hv ↦ by
    have hv' : v ∉ C ∪ T' := (mem_sdiff.mp hv).2
    rcases v with c | w
    · exfalso; exact hv' (mem_union_left T' (mem_image.mpr ⟨c, mem_univ c, rfl⟩))
    · rcases mem_union.mp hu with huC | huT'
      · rcases mem_image.mp huC with ⟨c, _, rfl⟩; rfl
      · rcases mem_image.mp huT' with ⟨z, hz, rfl⟩
        have hzT : z.1 ∈ T := mem_subtype.mp hz
        have hw_notT : w.1 ∉ T := fun hwT ↦ hv' (mem_union_right C
          (mem_image.mpr ⟨w, mem_subtype.mpr hwT, rfl⟩))
        exact hedgeT z.1 hzT w.1 (fun h ↦ (mem_union.mp h).elim w.2 hw_notT)
  let eAv : (univ \ (S ∪ T) : Finset V) ≃ (univ \ (C ∪ T') : Finset (Fin k ⊕ {v : V // v ∉ S})) :=
    { toFun := fun v ↦ ⟨Sum.inr ⟨v.1, fun h ↦ (mem_sdiff.mp v.2).2 (mem_union_left T h)⟩,
        mem_sdiff.mpr ⟨mem_univ _, fun h ↦ (mem_union.mp h).elim
          (fun hC ↦ by rcases mem_image.mp hC with ⟨_, _, hc⟩; cases hc)
          (fun hT' ↦ by
            rcases mem_image.mp hT' with ⟨z, hz, hzw⟩
            have hzv : z.1 = v.1 := congrArg Subtype.val (Sum.inr.inj hzw)
            exact (mem_sdiff.mp v.2).2 (mem_union_right S (hzv ▸ mem_subtype.mp hz)))⟩⟩
      invFun := fun x ↦ match hx : x.1 with
        | Sum.inl c => False.elim ((mem_sdiff.mp x.2).2
            (mem_union_left T' (hx ▸ mem_image.mpr ⟨c, mem_univ c, rfl⟩)))
        | Sum.inr w => ⟨w.1, mem_sdiff.mpr ⟨mem_univ _, fun h ↦ (mem_union.mp h).elim w.2
            (fun hwT ↦ (mem_sdiff.mp x.2).2 (mem_union_right C
              (hx ▸ mem_image.mpr ⟨w, mem_subtype.mpr hwT, rfl⟩)))⟩⟩
      left_inv := fun ⟨v, _⟩ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with c | w
        · exact False.elim ((mem_sdiff.mp hx).2
            (mem_union_left T' (mem_image.mpr ⟨c, mem_univ c, rfl⟩)))
        · rfl }
  have havoid : ∀ j, R.cliqueDensityAvoid j (S ∪ T) = R'.cliqueDensityAvoid j (C ∪ T') :=
    fun j ↦ cliqueDensitySub_congr_equiv eAv (fun _ ↦ rfl) (fun _ _ ↦ rfl) j
  rw [R.cliqueDensity_eq_sum_choose_mul_sub_avoid 4 (S ∪ T) hedgeST,
    R'.cliqueDensity_eq_sum_choose_mul_sub_avoid 4 (C ∪ T') hedge']
  refine sum_lt_sum (fun m hm ↦ ?_) ⟨4, mem_range.mpr (by omega), ?_⟩
  · have hm4 : m ≤ 4 := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hsub_le : R.cliqueDensitySub m (S ∪ T) ≤ R'.cliqueDensitySub m (C ∪ T') := by
      rcases lt_or_eq_of_le hm4 with h3 | rfl
      · exact hle m (by omega)
      · exact hlt.le
    rw [← havoid (4 - m)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _))
      (R.cliqueDensityAvoid_nonneg (4 - m) (S ∪ T))
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      WeightedGraph.cliqueDensityAvoid_zero, mul_one]
    exact hlt

private lemma replaceSubsetWithComplete_sub_union {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) (S T : Finset V) (k : ℕ) (hk : 1 ≤ k) (hST : Disjoint S T) (m : ℕ) :
    (replaceSubsetWithComplete R S k hk).cliqueDensitySub m
        ((univ : Finset (Fin k)).image Sum.inl ∪ (T.subtype (fun v ↦ v ∉ S)).image Sum.inr) =
      ∑ r ∈ range (m + 1), (Nat.choose m r : ℝ) *
        (k.descFactorial r : ℝ) * ((∑ v ∈ S, R.vWeight v) / (k : ℝ)) ^ r *
        R.cliqueDensitySub (m - r) T := by
  let R' := replaceSubsetWithComplete R S k hk
  let C : Finset (Fin k ⊕ {v : V // v ∉ S}) := (univ : Finset (Fin k)).image Sum.inl
  let T' : Finset (Fin k ⊕ {v : V // v ∉ S}) := (T.subtype (fun v ↦ v ∉ S)).image Sum.inr
  have hdisj : Disjoint C T' := disjoint_left.mpr fun x hxC hxT' ↦ by
    rcases mem_image.mp hxC with ⟨_, _, rfl⟩
    rcases mem_image.mp hxT' with ⟨_, _, hc⟩
    cases hc
  have hedge : ∀ u ∈ C, ∀ v ∈ T', R'.eWeight u v = 1 := fun u hu v hv ↦ by
    rcases mem_image.mp hu with ⟨_, _, rfl⟩
    rcases mem_image.mp hv with ⟨_, _, rfl⟩
    rfl
  let eT : T ≃ T' :=
    { toFun := fun v ↦ ⟨Sum.inr ⟨v.1, disjoint_right.mp hST v.2⟩,
        mem_image.mpr ⟨⟨v.1, disjoint_right.mp hST v.2⟩, mem_subtype.mpr v.2, rfl⟩⟩
      invFun := fun y ↦ match hy : y.1 with
        | Sum.inl _ => False.elim (by
            rcases mem_image.mp y.2 with ⟨_, _, h⟩; rw [hy] at h; cases h)
        | Sum.inr w => ⟨w.1, by
            rcases mem_image.mp y.2 with ⟨z, hz, hzw⟩
            rw [hy] at hzw
            have hzw' : z = w := Sum.inr.inj hzw
            exact hzw' ▸ mem_subtype.mp hz⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨y, hy⟩ ↦ by
        rcases y with c | w
        · rcases mem_image.mp hy with ⟨_, _, h⟩; cases h
        · rfl }
  have hT_eq : ∀ j, R'.cliqueDensitySub j T' = R.cliqueDensitySub j T := fun j ↦
    (cliqueDensitySub_congr_equiv eT (fun _ ↦ rfl) (fun _ _ ↦ rfl) j).symm
  rw [R'.cliqueDensitySub_union_eq_sum_choose m hdisj hedge]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [cliqueDensitySub_replace_C R S k hk r, hT_eq (m - r)]; ring

end ReplaceSubset

/-! ### 4. Case $s = 4$ and $t \ge 7$ -/

section CaseFour

private lemma edgeProdOn_pair {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {x y : V} (hxy : x ≠ y) :
    R.edgeProdOn ({x, y} : Finset V) = R.eWeight x y := by
  rw [R.edgeProdOn_insert (by simp [hxy]), R.edgeProdOn_singleton, prod_singleton, one_mul]

private lemma edgeProdOn_triple {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    R.edgeProdOn ({x, y, z} : Finset V) = R.eWeight x y * R.eWeight x z * R.eWeight y z := by
  rw [R.edgeProdOn_insert (by simp [hxy, hxz]), R.edgeProdOn_insert (by simp [hyz]),
    R.edgeProdOn_singleton, prod_singleton, prod_insert (by simp [hyz]), prod_singleton]
  ring

private lemma cliqueDensitySub_block_one {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {A : Finset V} {p : ℝ} (hv : ∀ v ∈ A, R.vWeight v = p) :
    R.cliqueDensitySub 1 A = (A.card : ℝ) * p := by
  rw [R.cliqueDensitySub_one, sum_congr rfl hv, sum_const, nsmul_eq_mul]

private lemma cliqueDensitySub_block_two {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {A : Finset V} {p : ℝ}
    (hv : ∀ v ∈ A, R.vWeight v = p)
    (he : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → R.eWeight u v = 1 / 2) :
    R.cliqueDensitySub 2 A = (Nat.choose A.card 2 : ℝ) * p ^ 2 := by
  rw [R.cliqueDensitySub_eq_factorial_mul_sum_powersetCard 2 A]
  have hterm : ∀ P ∈ A.powersetCard 2, (∏ v ∈ P, R.vWeight v) * R.edgeProdOn P = p ^ 2 / 2 := by
    intro P hP
    obtain ⟨hPA, hPc⟩ := mem_powersetCard.mp hP
    rcases card_eq_two.mp hPc with ⟨x, y, hxy, rfl⟩
    rw [prod_pair hxy, hv x (hPA (by simp)), hv y (hPA (by simp)),
      edgeProdOn_pair R hxy, he x (hPA (by simp)) y (hPA (by simp)) hxy]
    ring
  rw [sum_congr rfl hterm, sum_const, card_powersetCard, nsmul_eq_mul]
  norm_num [Nat.factorial]; ring

private lemma cliqueDensitySub_block_three {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {A : Finset V} {p : ℝ}
    (hv : ∀ v ∈ A, R.vWeight v = p)
    (he : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → R.eWeight u v = 1 / 2)
    (hAc : A.card = 3) :
    R.cliqueDensitySub 3 A = 3 / 4 * p ^ 3 := by
  rw [R.cliqueDensitySub_eq_factorial_mul_sum_powersetCard 3 A,
    show A.powersetCard 3 = {A} from powersetCard_self A |> fun h ↦ hAc ▸ h, sum_singleton]
  rcases card_eq_three.mp hAc with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  rw [prod_insert (by simp [hxy, hxz]), prod_insert (by simp [hyz]), prod_singleton,
    hv x (by simp), hv y (by simp), hv z (by simp), edgeProdOn_triple R hxy hxz hyz,
    he x (by simp) y (by simp) hxy, he x (by simp) z (by simp) hxz,
    he y (by simp) z (by simp) hyz]
  norm_num [Nat.factorial]; ring

private lemma cliqueDensitySub_eq_zero_of_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    (R : WeightedGraph V) {A : Finset V} {m : ℕ} (hm : A.card < m) :
    R.cliqueDensitySub m A = 0 := by
  rw [R.cliqueDensitySub_eq_factorial_mul_sum_powersetCard m A,
    powersetCard_eq_empty.mpr hm, sum_empty, mul_zero]

private lemma block_union_density_three_three {V : Type*} [Fintype V] [DecidableEq V]
    {R : WeightedGraph V} {a : ℕ} {B : Fin a → Finset V} (hB : R.HasBlockPartition a B)
    {i₁ i₂ : Fin a} (hne : i₁ ≠ i₂) (hc₁ : (B i₁).card = 3) (hc₂ : (B i₂).card = 3)
    {p : ℝ} (hp₁ : ∀ v ∈ B i₁, R.vWeight v = p) (hp₂ : ∀ v ∈ B i₂, R.vWeight v = p) :
    R.cliqueDensitySub 0 (B i₁ ∪ B i₂) = 1 ∧
    R.cliqueDensitySub 1 (B i₁ ∪ B i₂) = 6 * p ∧
    R.cliqueDensitySub 2 (B i₁ ∪ B i₂) = 24 * p ^ 2 ∧
    R.cliqueDensitySub 3 (B i₁ ∪ B i₂) = 111 / 2 * p ^ 3 ∧
    R.cliqueDensitySub 4 (B i₁ ∪ B i₂) = 72 * p ^ 4 := by
  have h1 := fun m ↦ R.cliqueDensitySub_union_eq_sum_choose m (hB.2.1 i₁ i₂ hne)
    (hB.2.2.2.2.2 i₁ i₂ hne)
  have d₁₀ : R.cliqueDensitySub 0 (B i₁) = 1 := R.cliqueDensitySub_zero _
  have d₂₀ : R.cliqueDensitySub 0 (B i₂) = 1 := R.cliqueDensitySub_zero _
  have d₁₁ : R.cliqueDensitySub 1 (B i₁) = 3 * p := by
    rw [cliqueDensitySub_block_one R hp₁, hc₁]; norm_num
  have d₂₁ : R.cliqueDensitySub 1 (B i₂) = 3 * p := by
    rw [cliqueDensitySub_block_one R hp₂, hc₂]; norm_num
  have d₁₂ : R.cliqueDensitySub 2 (B i₁) = 3 * p ^ 2 := by
    rw [cliqueDensitySub_block_two R hp₁ (hB.2.2.2.2.1 i₁), hc₁]; norm_num [Nat.choose]
  have d₂₂ : R.cliqueDensitySub 2 (B i₂) = 3 * p ^ 2 := by
    rw [cliqueDensitySub_block_two R hp₂ (hB.2.2.2.2.1 i₂), hc₂]; norm_num [Nat.choose]
  have d₁₃ : R.cliqueDensitySub 3 (B i₁) = 3 / 4 * p ^ 3 :=
    cliqueDensitySub_block_three R hp₁ (hB.2.2.2.2.1 i₁) hc₁
  have d₂₃ : R.cliqueDensitySub 3 (B i₂) = 3 / 4 * p ^ 3 :=
    cliqueDensitySub_block_three R hp₂ (hB.2.2.2.2.1 i₂) hc₂
  have d₁₄ : R.cliqueDensitySub 4 (B i₁) = 0 :=
    cliqueDensitySub_eq_zero_of_card_lt R (by omega)
  have d₂₄ : R.cliqueDensitySub 4 (B i₂) = 0 :=
    cliqueDensitySub_eq_zero_of_card_lt R (by omega)
  refine ⟨R.cliqueDensitySub_zero _, ?_, ?_, ?_, ?_⟩
  · rw [h1 1, sum_range_succ, sum_range_one]; simp [d₁₀, d₂₀, d₁₁, d₂₁]; ring
  · rw [h1 2, sum_range_succ, sum_range_succ, sum_range_one]
    simp [d₁₀, d₂₀, d₁₁, d₂₁, d₁₂, d₂₂]; ring
  · rw [h1 3, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp [d₁₀, d₂₀, d₁₁, d₂₁, d₁₂, d₂₂, d₁₃, d₂₃]; norm_num [Nat.choose]; ring
  · rw [h1 4, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp [d₁₀, d₂₀, d₁₁, d₂₁, d₁₂, d₂₂, d₁₃, d₂₃, d₁₄, d₂₄]; norm_num [Nat.choose]; ring

private lemma s_eq_four_case1 {t b a : ℕ} {R : WeightedGraph (Fin b)}
    {B : Fin a → Finset (Fin b)}
    (hext : R.cliqueDensity 4 = weightedTuranDensity 4 t)
    (hB : R.HasBlockPartition a B) (hA4 : R.SatisfiesA4 B) (hvpos : ∀ v, 0 < R.vWeight v)
    (hab : a + b = t - 1) {i₁ i₂ : Fin a} (hne : i₁ ≠ i₂)
    (hc₁ : (B i₁).card = 3) (hc₂ : (B i₂).card = 3) : False := by
  classical
  obtain ⟨u₁, hu₁⟩ := hB.1 i₁
  let p := R.vWeight u₁
  have hp : 0 < p := hvpos u₁
  have hp₁ : ∀ v ∈ B i₁, R.vWeight v = p := fun v hv ↦ hB.2.2.2.1 i₁ v hv u₁ hu₁
  have hp₂ : ∀ v ∈ B i₂, R.vWeight v = p := fun v hv ↦
    le_antisymm (hA4 i₂ i₁ (by omega) v hv u₁ hu₁) (hA4 i₁ i₂ (by omega) u₁ hu₁ v hv)
  let I : Finset (Fin a) := {i₁, i₂}
  let S := I.biUnion B
  have hS_eq : S = B i₁ ∪ B i₂ := by ext v; simp [S, I]
  have hS_card : S.card = 6 := by
    rw [hS_eq, card_union_of_disjoint (hB.2.1 i₁ i₂ hne), hc₁, hc₂]
  have hI_card : I.card = 2 := card_pair hne
  have hW : ∑ v ∈ S, R.vWeight v = 6 * p := by
    rw [hS_eq, sum_union (hB.2.1 i₁ i₂ hne), sum_congr rfl hp₁, sum_congr rfl hp₂,
      sum_const, sum_const, hc₁, hc₂]
    simp only [nsmul_eq_mul]; norm_num; ring
  let R₁ := replaceSubsetWithComplete R S 4 (by norm_num)
  have hfree₁ : R₁.IsWeightedCliqueFree t := by
    refine replaceSubsetWithComplete_isWeightedCliqueFree hB I 4 (by norm_num) ?_
    have hSb : S.card ≤ Fintype.card (Fin b) := card_le_univ S
    have hIa : I.card ≤ a := by simpa using card_le_univ I
    rw [Fintype.card_fin] at hSb ⊢
    change 4 + (b - S.card) + (4 + (a - I.card)) < t
    omega
  have hdens_R := block_union_density_three_three hB hne hc₁ hc₂ hp₁ hp₂
  have hhedge : ∀ u ∈ S, ∀ v ∉ S, R.eWeight u v = 1 := fun u hu v hv ↦ by
    obtain ⟨j, hvj⟩ := hB.2.2.1 v
    rw [hS_eq, mem_union] at hu
    have hji₁ : i₁ ≠ j := fun h ↦ hv (hS_eq ▸ mem_union_left _ (h ▸ hvj))
    have hji₂ : i₂ ≠ j := fun h ↦ hv (hS_eq ▸ mem_union_right _ (h ▸ hvj))
    rcases hu with hu1 | hu2
    · exact hB.2.2.2.2.2 i₁ j hji₁ u hu1 v hvj
    · exact hB.2.2.2.2.2 i₂ j hji₂ u hu2 v hvj
  have hT_disj : Disjoint S ∅ := disjoint_empty_right S
  have hR₁_sub : ∀ m ≤ 4, R₁.cliqueDensitySub m ((univ : Finset (Fin 4)).image Sum.inl ∪
      ((∅ : Finset (Fin b)).subtype (fun v ↦ v ∉ S)).image Sum.inr) =
      (Nat.descFactorial 4 m : ℝ) * (6 * p / 4) ^ m := fun m _ ↦ by
    have hsub := replaceSubsetWithComplete_sub_union R S ∅ 4 (by norm_num) hT_disj m
    rw [hW] at hsub
    simp only [Nat.cast_ofNat] at hsub
    have hfin : ∑ r ∈ range (m + 1), (Nat.choose m r : ℝ) * (Nat.descFactorial 4 r : ℝ) *
        (6 * p / 4) ^ r * R.cliqueDensitySub (m - r) ∅ =
        (Nat.descFactorial 4 m : ℝ) * (6 * p / 4) ^ m := by
      have hterm : ∀ r ∈ range (m + 1), r ≠ m →
          (Nat.choose m r : ℝ) * (Nat.descFactorial 4 r : ℝ) * (6 * p / 4) ^ r *
            R.cliqueDensitySub (m - r) ∅ = 0 := fun r hr hrm ↦ by
        have hm' : r < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hr)) hrm
        rw [cliqueDensitySub_eq_zero_of_card_lt R (by simp; omega), mul_zero]
      rw [sum_eq_single m hterm (fun hm ↦ absurd (mem_range.mpr (Nat.lt_succ_self m)) hm)]
      simp
    exact hsub.trans hfin
  have hlt₁ : R.cliqueDensity 4 < R₁.cliqueDensity 4 := by
    rw [← hS_eq] at hdens_R
    have hle : ∀ m ≤ 3, R.cliqueDensitySub m (S ∪ ∅) ≤ R₁.cliqueDensitySub m
        ((univ : Finset (Fin 4)).image Sum.inl ∪
          ((∅ : Finset (Fin b)).subtype (fun v ↦ v ∉ S)).image Sum.inr) := fun m hm ↦ by
      rw [union_empty, hR₁_sub m (by omega)]
      interval_cases m
      · rw [hdens_R.1]; norm_num
      · rw [hdens_R.2.1]; norm_num [Nat.descFactorial]; linarith
      · rw [hdens_R.2.2.1]; norm_num [Nat.descFactorial]; nlinarith
      · rw [hdens_R.2.2.2.1]; norm_num [Nat.descFactorial]; nlinarith [sq_nonneg p]
    have hlt4 : R.cliqueDensitySub 4 (S ∪ ∅) < R₁.cliqueDensitySub 4
        ((univ : Finset (Fin 4)).image Sum.inl ∪
          ((∅ : Finset (Fin b)).subtype (fun v ↦ v ∉ S)).image Sum.inr) := by
      rw [union_empty, hR₁_sub 4 le_rfl, hdens_R.2.2.2.2]
      norm_num [Nat.descFactorial]; nlinarith [sq_nonneg p, sq_pos_of_pos hp]
    exact replaceSubsetWithComplete_cliqueDensity_four_lt R S ∅ 4 (by norm_num)
      hhedge (fun _ h ↦ (notMem_empty _ h).elim) hle hlt4
  linarith [cliqueDensity_le_weightedTuranDensity (s := 4) R₁ hfree₁]

private lemma s_eq_four_case2 {t b a : ℕ} {R : WeightedGraph (Fin b)}
    {B : Fin a → Finset (Fin b)}
    (hext : R.cliqueDensity 4 = weightedTuranDensity 4 t)
    (hB : R.HasBlockPartition a B) (hA4 : R.SatisfiesA4 B) (hvpos : ∀ v, 0 < R.vWeight v)
    (hab : a + b = t - 1) {i₁ i₂ : Fin a} (hne : i₁ ≠ i₂)
    (hc₁ : (B i₁).card = 3) (hc₂ : (B i₂).card = 2) : False := by
  classical
  obtain ⟨u₁, hu₁⟩ := hB.1 i₁
  obtain ⟨u₂, hu₂⟩ := hB.1 i₂
  let p := R.vWeight u₁
  let q := R.vWeight u₂
  have hp : 0 < p := hvpos u₁
  have hpq : p ≤ q := hA4 i₁ i₂ (by omega) u₁ hu₁ u₂ hu₂
  have hp₁ : ∀ v ∈ B i₁, R.vWeight v = p := fun v hv ↦ hB.2.2.2.1 i₁ v hv u₁ hu₁
  have hq₂ : ∀ v ∈ B i₂, R.vWeight v = q := fun v hv ↦ hB.2.2.2.1 i₂ v hv u₂ hu₂
  let I : Finset (Fin a) := {i₁}
  let S := I.biUnion B
  have hS_eq : S = B i₁ := by ext v; simp [S, I]
  have hS_card : S.card = 3 := hS_eq ▸ hc₁
  have hI_card : I.card = 1 := card_singleton i₁
  have hW : ∑ v ∈ S, R.vWeight v = 3 * p := by
    rw [hS_eq, sum_congr rfl hp₁, sum_const, hc₁, nsmul_eq_mul]; norm_num
  let R₂ := replaceSubsetWithComplete R S 2 (by norm_num)
  have hfree₂ : R₂.IsWeightedCliqueFree t := by
    refine replaceSubsetWithComplete_isWeightedCliqueFree hB I 2 (by norm_num) ?_
    have hSb : S.card ≤ Fintype.card (Fin b) := card_le_univ S
    have hIa : I.card ≤ a := by simpa using card_le_univ I
    rw [Fintype.card_fin] at hSb ⊢
    change 2 + (b - S.card) + (2 + (a - I.card)) < t
    omega
  have hST_disj : Disjoint S (B i₂) := hS_eq ▸ hB.2.1 i₁ i₂ hne
  have hedgeS : ∀ u ∈ S, ∀ v ∉ S, R.eWeight u v = 1 := fun u hu v hv ↦ by
    obtain ⟨j, hvj⟩ := hB.2.2.1 v
    rw [hS_eq] at hu
    have hji : i₁ ≠ j := fun h ↦ hv (hS_eq ▸ h ▸ hvj)
    exact hB.2.2.2.2.2 i₁ j hji u hu v hvj
  have hedgeT : ∀ u ∈ B i₂, ∀ v ∉ S ∪ B i₂, R.eWeight u v = 1 := fun u hu v hv ↦ by
    obtain ⟨j, hvj⟩ := hB.2.2.1 v
    have hji : i₂ ≠ j := fun h ↦ hv (mem_union_right S (h ▸ hvj))
    exact hB.2.2.2.2.2 i₂ j hji u hu v hvj
  have hR_sub : ∀ m, R.cliqueDensitySub m (S ∪ B i₂) = ∑ r ∈ range (m + 1),
      (Nat.choose m r : ℝ) * R.cliqueDensitySub r S * R.cliqueDensitySub (m - r) (B i₂) :=
    fun m ↦ R.cliqueDensitySub_union_eq_sum_choose m hST_disj (hS_eq ▸ hB.2.2.2.2.2 i₁ i₂ hne)
  have hR₂_sub : ∀ m, R₂.cliqueDensitySub m ((univ : Finset (Fin 2)).image Sum.inl ∪
      ((B i₂).subtype (fun v ↦ v ∉ S)).image Sum.inr) =
      ∑ r ∈ range (m + 1), (Nat.choose m r : ℝ) * (Nat.descFactorial 2 r : ℝ) *
        (3 * p / 2) ^ r * R.cliqueDensitySub (m - r) (B i₂) := fun m ↦ by
    have h := replaceSubsetWithComplete_sub_union R S (B i₂) 2 (by norm_num) hST_disj m
    rw [hW] at h
    simpa only [Nat.cast_ofNat] using h
  have d₁₀ : R.cliqueDensitySub 0 S = 1 := R.cliqueDensitySub_zero _
  have d₁₁ : R.cliqueDensitySub 1 S = 3 * p := by
    rw [hS_eq, cliqueDensitySub_block_one R hp₁, hc₁]; norm_num
  have d₁₂ : R.cliqueDensitySub 2 S = 3 * p ^ 2 := by
    rw [hS_eq, cliqueDensitySub_block_two R hp₁ (hB.2.2.2.2.1 i₁), hc₁]; norm_num [Nat.choose]
  have d₁₃ : R.cliqueDensitySub 3 S = 3 / 4 * p ^ 3 :=
    hS_eq ▸ cliqueDensitySub_block_three R hp₁ (hB.2.2.2.2.1 i₁) hc₁
  have d₁₄ : R.cliqueDensitySub 4 S = 0 := cliqueDensitySub_eq_zero_of_card_lt R (by omega)
  have d₂₀ : R.cliqueDensitySub 0 (B i₂) = 1 := R.cliqueDensitySub_zero _
  have d₂₁ : R.cliqueDensitySub 1 (B i₂) = 2 * q := by
    rw [cliqueDensitySub_block_one R hq₂, hc₂]; norm_num
  have d₂₂ : R.cliqueDensitySub 2 (B i₂) = q ^ 2 := by
    rw [cliqueDensitySub_block_two R hq₂ (hB.2.2.2.2.1 i₂), hc₂]; norm_num [Nat.choose]
  have d₂₃ : R.cliqueDensitySub 3 (B i₂) = 0 := cliqueDensitySub_eq_zero_of_card_lt R (by omega)
  have d₂₄ : R.cliqueDensitySub 4 (B i₂) = 0 := cliqueDensitySub_eq_zero_of_card_lt R (by omega)
  have hle : ∀ m ≤ 3, R.cliqueDensitySub m (S ∪ B i₂) ≤ R₂.cliqueDensitySub m
      ((univ : Finset (Fin 2)).image Sum.inl ∪
        ((B i₂).subtype (fun v ↦ v ∉ S)).image Sum.inr) := fun m hm ↦ by
    rw [hR_sub m, hR₂_sub m]
    interval_cases m
    · simp [d₁₀, d₂₀]
    · rw [sum_range_succ, sum_range_one, sum_range_succ, sum_range_one]
      simp [d₁₀, d₁₁, d₂₀, d₂₁]; linarith
    · rw [sum_range_succ, sum_range_succ, sum_range_one,
        sum_range_succ, sum_range_succ, sum_range_one]
      simp [d₁₀, d₁₁, d₁₂, d₂₀, d₂₁, d₂₂]; norm_num [Nat.choose, Nat.descFactorial]
      nlinarith [sq_nonneg p]
    · rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
        sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
      simp [d₁₀, d₁₁, d₁₂, d₁₃, d₂₀, d₂₁, d₂₂, d₂₃]; norm_num [Nat.choose, Nat.descFactorial]
      nlinarith [sq_pos_of_pos hp]
  have hlt4 : R.cliqueDensitySub 4 (S ∪ B i₂) < R₂.cliqueDensitySub 4
      ((univ : Finset (Fin 2)).image Sum.inl ∪
        ((B i₂).subtype (fun v ↦ v ∉ S)).image Sum.inr) := by
    rw [hR_sub 4, hR₂_sub 4,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp [d₁₀, d₁₁, d₁₂, d₁₃, d₁₄, d₂₀, d₂₁, d₂₂, d₂₃, d₂₄]
    norm_num [Nat.choose, Nat.descFactorial]
    have hq_pos : 0 < q := hp.trans_le hpq
    nlinarith [mul_pos (sq_pos_of_pos hp) hq_pos]
  have hlt₂ := replaceSubsetWithComplete_cliqueDensity_four_lt R S (B i₂) 2 (by norm_num)
    hedgeS hedgeT hle hlt4
  linarith [cliqueDensity_le_weightedTuranDensity (s := 4) R₂ hfree₂]

private lemma s_eq_four_case3 {t b a : ℕ} {R : WeightedGraph (Fin b)}
    {B : Fin a → Finset (Fin b)}
    (hext : R.cliqueDensity 4 = weightedTuranDensity 4 t)
    (hB : R.HasBlockPartition a B) (hA4 : R.SatisfiesA4 B) (hvpos : ∀ v, 0 < R.vWeight v)
    (ht8 : 8 ≤ t) (hab : a + b = t - 1) {i₁ i₂ : Fin a} (hne : i₁ ≠ i₂)
    (hmax : ∀ k : Fin a, (B k).card ≤ (B i₁).card)
    (hc₁ : (B i₁).card = 2) (hc₂ : (B i₂).card = 2) : False := by
  classical
  have ha3 : 3 ≤ a := by
    have hb_le : b ≤ 2 * a := by
      have hsum := hB.sum_card_eq; rw [Fintype.card_fin] at hsum
      calc b = ∑ k : Fin a, (B k).card := hsum.symm
        _ ≤ ∑ _k : Fin a, 2 := sum_le_sum fun k _ ↦ (hmax k).trans_eq hc₁
        _ = 2 * a := by simp [mul_comm]
    omega
  obtain ⟨i₃, hi₃_mem⟩ : ∃ i₃ : Fin a, i₃ ∈ (univ.erase i₁).erase i₂ :=
    card_pos.mp (by rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ i₁), card_univ, Fintype.card_fin]; omega)
  have hi₃_2 : i₃ ≠ i₂ := (mem_erase.mp hi₃_mem).1
  have hi₃_1 : i₃ ≠ i₁ := (mem_erase.mp (mem_erase.mp hi₃_mem).2).1
  obtain ⟨u₁, hu₁⟩ := hB.1 i₁
  let p := R.vWeight u₁
  have hp : 0 < p := hvpos u₁
  have hp₁ : ∀ v ∈ B i₁, R.vWeight v = p := fun v hv ↦ hB.2.2.2.1 i₁ v hv u₁ hu₁
  have hp₂ : ∀ v ∈ B i₂, R.vWeight v = p := fun v hv ↦
    le_antisymm (hA4 i₂ i₁ (by omega) v hv u₁ hu₁) (hA4 i₁ i₂ (by omega) u₁ hu₁ v hv)
  have hp₃ : p ≤ ∑ v ∈ B i₃, R.vWeight v := by
    obtain ⟨u₃, hu₃⟩ := hB.1 i₃
    calc p ≤ R.vWeight u₃ := hA4 i₁ i₃ (hmax i₃) u₁ hu₁ u₃ hu₃
      _ ≤ ∑ v ∈ B i₃, R.vWeight v := single_le_sum (fun v _ ↦ R.vWeight_nonneg v) hu₃
  let I : Finset (Fin a) := {i₁, i₂}
  let S := I.biUnion B
  have hS_eq : S = B i₁ ∪ B i₂ := by ext v; simp [S, I]
  have hS_card : S.card = 4 := by
    rw [hS_eq, card_union_of_disjoint (hB.2.1 i₁ i₂ hne), hc₁, hc₂]
  have hI_card : I.card = 2 := card_pair hne
  have hW : ∑ v ∈ S, R.vWeight v = 4 * p := by
    rw [hS_eq, sum_union (hB.2.1 i₁ i₂ hne), sum_congr rfl hp₁, sum_congr rfl hp₂,
      sum_const, sum_const, hc₁, hc₂]
    simp only [nsmul_eq_mul]; norm_num; ring
  let R₃ := replaceSubsetWithComplete R S 3 (by norm_num)
  have hfree₃ : R₃.IsWeightedCliqueFree t := by
    refine replaceSubsetWithComplete_isWeightedCliqueFree hB I 3 (by norm_num) ?_
    have hSb : S.card ≤ Fintype.card (Fin b) := card_le_univ S
    have hIa : I.card ≤ a := by simpa using card_le_univ I
    rw [Fintype.card_fin] at hSb ⊢
    change 3 + (b - S.card) + (3 + (a - I.card)) < t
    omega
  have hST_disj : Disjoint S (B i₃) := by
    rw [hS_eq, disjoint_union_left]
    exact ⟨hB.2.1 i₁ i₃ hi₃_1.symm, hB.2.1 i₂ i₃ hi₃_2.symm⟩
  have hedgeS : ∀ u ∈ S, ∀ v ∉ S, R.eWeight u v = 1 := fun u hu v hv ↦ by
    obtain ⟨j, hvj⟩ := hB.2.2.1 v
    rw [hS_eq, mem_union] at hu
    have hji₁ : i₁ ≠ j := fun h ↦ hv (hS_eq ▸ mem_union_left _ (h ▸ hvj))
    have hji₂ : i₂ ≠ j := fun h ↦ hv (hS_eq ▸ mem_union_right _ (h ▸ hvj))
    rcases hu with hu1 | hu2
    · exact hB.2.2.2.2.2 i₁ j hji₁ u hu1 v hvj
    · exact hB.2.2.2.2.2 i₂ j hji₂ u hu2 v hvj
  have hedgeT : ∀ u ∈ B i₃, ∀ v ∉ S ∪ B i₃, R.eWeight u v = 1 := fun u hu v hv ↦ by
    obtain ⟨j, hvj⟩ := hB.2.2.1 v
    have hji : i₃ ≠ j := fun h ↦ hv (mem_union_right S (h ▸ hvj))
    exact hB.2.2.2.2.2 i₃ j hji u hu v hvj
  have hedgeST : ∀ u ∈ S, ∀ v ∈ B i₃, R.eWeight u v = 1 := fun u hu v hv ↦
    hedgeS u hu v (disjoint_right.mp hST_disj hv)
  have hR_sub : ∀ m, R.cliqueDensitySub m (S ∪ B i₃) = ∑ r ∈ range (m + 1),
      (Nat.choose m r : ℝ) * R.cliqueDensitySub r S * R.cliqueDensitySub (m - r) (B i₃) :=
    fun m ↦ R.cliqueDensitySub_union_eq_sum_choose m hST_disj hedgeST
  have hR₃_sub : ∀ m, R₃.cliqueDensitySub m ((univ : Finset (Fin 3)).image Sum.inl ∪
      ((B i₃).subtype (fun v ↦ v ∉ S)).image Sum.inr) =
      ∑ r ∈ range (m + 1), (Nat.choose m r : ℝ) * (Nat.descFactorial 3 r : ℝ) *
        (4 * p / 3) ^ r * R.cliqueDensitySub (m - r) (B i₃) := fun m ↦ by
    have h := replaceSubsetWithComplete_sub_union R S (B i₃) 3 (by norm_num) hST_disj m
    rw [hW] at h
    simpa only [Nat.cast_ofNat] using h
  have hS_sub : ∀ m, R.cliqueDensitySub m S = ∑ r ∈ range (m + 1),
      (Nat.choose m r : ℝ) * R.cliqueDensitySub r (B i₁) * R.cliqueDensitySub (m - r) (B i₂) :=
    fun m ↦ hS_eq ▸ R.cliqueDensitySub_union_eq_sum_choose m
      (hB.2.1 i₁ i₂ hne) (hB.2.2.2.2.2 i₁ i₂ hne)
  have d₁₀ : R.cliqueDensitySub 0 (B i₁) = 1 := R.cliqueDensitySub_zero _
  have d₂₀ : R.cliqueDensitySub 0 (B i₂) = 1 := R.cliqueDensitySub_zero _
  have d₁₁ : R.cliqueDensitySub 1 (B i₁) = 2 * p := by
    rw [cliqueDensitySub_block_one R hp₁, hc₁]; norm_num
  have d₂₁ : R.cliqueDensitySub 1 (B i₂) = 2 * p := by
    rw [cliqueDensitySub_block_one R hp₂, hc₂]; norm_num
  have d₁₂ : R.cliqueDensitySub 2 (B i₁) = p ^ 2 := by
    rw [cliqueDensitySub_block_two R hp₁ (hB.2.2.2.2.1 i₁), hc₁]; norm_num [Nat.choose]
  have d₂₂ : R.cliqueDensitySub 2 (B i₂) = p ^ 2 := by
    rw [cliqueDensitySub_block_two R hp₂ (hB.2.2.2.2.1 i₂), hc₂]; norm_num [Nat.choose]
  have d₁₃ : R.cliqueDensitySub 3 (B i₁) = 0 := cliqueDensitySub_eq_zero_of_card_lt R (by omega)
  have d₂₃ : R.cliqueDensitySub 3 (B i₂) = 0 := cliqueDensitySub_eq_zero_of_card_lt R (by omega)
  have d₁₄ : R.cliqueDensitySub 4 (B i₁) = 0 := cliqueDensitySub_eq_zero_of_card_lt R (by omega)
  have d₂₄ : R.cliqueDensitySub 4 (B i₂) = 0 := cliqueDensitySub_eq_zero_of_card_lt R (by omega)
  have s₀ : R.cliqueDensitySub 0 S = 1 := R.cliqueDensitySub_zero _
  have s₁ : R.cliqueDensitySub 1 S = 4 * p := by
    rw [hS_sub 1, sum_range_succ, sum_range_one]; simp [d₁₀, d₁₁, d₂₀, d₂₁]; ring
  have s₂ : R.cliqueDensitySub 2 S = 10 * p ^ 2 := by
    rw [hS_sub 2, sum_range_succ, sum_range_succ, sum_range_one]
    simp [d₁₀, d₁₁, d₁₂, d₂₀, d₂₁, d₂₂]; ring
  have s₃ : R.cliqueDensitySub 3 S = 12 * p ^ 3 := by
    rw [hS_sub 3, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp [d₁₀, d₁₁, d₁₂, d₁₃, d₂₀, d₂₁, d₂₂, d₂₃]; ring
  have s₄ : R.cliqueDensitySub 4 S = 6 * p ^ 4 := by
    rw [hS_sub 4, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp [d₁₀, d₁₁, d₁₂, d₁₃, d₁₄, d₂₀, d₂₁, d₂₂, d₂₃, d₂₄]; norm_num [Nat.choose]; ring
  have hB₃₀ : R.cliqueDensitySub 0 (B i₃) = 1 := R.cliqueDensitySub_zero _
  have hB₃₂ : 0 ≤ R.cliqueDensitySub 2 (B i₃) := R.cliqueDensitySub_nonneg 2 (B i₃)
  have hB₃₃ : 0 ≤ R.cliqueDensitySub 3 (B i₃) := R.cliqueDensitySub_nonneg 3 (B i₃)
  have hle : ∀ m ≤ 3, R.cliqueDensitySub m (S ∪ B i₃) ≤ R₃.cliqueDensitySub m
      ((univ : Finset (Fin 3)).image Sum.inl ∪
        ((B i₃).subtype (fun v ↦ v ∉ S)).image Sum.inr) := fun m hm ↦ by
    rw [hR_sub m, hR₃_sub m]
    interval_cases m
    · simp [s₀]
    · rw [sum_range_succ, sum_range_one, sum_range_succ, sum_range_one]
      simp [s₀, s₁]; linarith
    · rw [sum_range_succ, sum_range_succ, sum_range_one,
        sum_range_succ, sum_range_succ, sum_range_one]
      simp [s₀, s₁, s₂, hB₃₀]; norm_num [Nat.choose, Nat.descFactorial]
      nlinarith [sq_nonneg p]
    · rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
        sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
      simp [s₀, s₁, s₂, s₃, hB₃₀]; norm_num [Nat.choose, Nat.descFactorial]
      nlinarith [sq_nonneg p]
  have hlt4 : R.cliqueDensitySub 4 (S ∪ B i₃) < R₃.cliqueDensitySub 4
      ((univ : Finset (Fin 3)).image Sum.inl ∪
        ((B i₃).subtype (fun v ↦ v ∉ S)).image Sum.inr) := by
    rw [hR_sub 4, hR₃_sub 4,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one,
      sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
    simp only [s₀, s₁, s₂, s₃, s₄, hB₃₀, Nat.choose_zero_right, Nat.cast_one,
      mul_one, tsub_zero, one_mul, Nat.choose_one_right,
      Nat.cast_ofNat, WeightedGraph.cliqueDensitySub_one, Nat.add_one_sub_one, Nat.reduceSub,
      Nat.choose_succ_self_right, Nat.reduceAdd, Nat.choose_self, tsub_self,
      Nat.descFactorial_zero, pow_zero, Nat.descFactorial_succ, pow_one, Nat.reduceMul,
      zero_mul, CharP.cast_eq_zero, mul_zero, add_zero]
    norm_num [Nat.choose, Nat.descFactorial]
    have hp3 : 0 < p ^ 3 := pow_pos hp 3
    have hp4 : 0 < p ^ 4 := pow_pos hp 4
    have hmul : p ^ 4 ≤ p ^ 3 * ∑ v ∈ B i₃, R.vWeight v := by nlinarith
    nlinarith [mul_nonneg hp.le hB₃₃, mul_nonneg (sq_nonneg p) hB₃₂]
  have hlt₃ := replaceSubsetWithComplete_cliqueDensity_four_lt R S (B i₃) 3 (by norm_num)
    hedgeS hedgeT hle hlt4
  linarith [cliqueDensity_le_weightedTuranDensity (s := 4) R₃ hfree₃]

/-- For $s = 4$ and $t \ge 7$, any extremal $\mathcal{K}_t$-free weighted graph $R$ admitting a
$(b, a)$-partition with $a + b = t - 1$ satisfies $b = \max(4, \lfloor t / 2 \rfloor)$ and
$a = t - 1 - b$. -/
theorem b_eq_max_of_s_eq_four {t b a : ℕ} (ht : 7 ≤ t) (R : WeightedGraph (Fin b))
    (hfree : R.IsWeightedCliqueFree t) (hext : R.cliqueDensity 4 = weightedTuranDensity 4 t)
    (hpart : R.AdmitsWeightedPartition 4 b a) (hab : a + b = t - 1) :
    b = max 4 (t / 2) ∧ a = t - 1 - b := by
  classical
  rcases (WeightedGraph.admitsWeightedPartition_iff R 4 b a).mp hpart with
    ⟨_, hb4, _, _, hA1, B, hB, hA3, hA4, hA5⟩
  have ha2_le3 : 2 ≤ a ∧ ∀ i : Fin a, (B i).card ≤ 3 := by
    rcases (WeightedGraph.satisfiesA5_iff B 4).mp hA5 with ⟨rfl, hsz⟩ | ⟨ha2, hsz⟩
    · have := hB.sum_card_eq; rw [Fin.sum_univ_one, Fintype.card_fin, hsz 0] at this; omega
    · exact ⟨ha2, fun i ↦ by simpa using hsz i⟩
  by_cases ht7 : t = 7
  · subst ht7
    have hb_eq : b = 4 := by omega
    have hmax : max 4 (7 / 2) = 4 := by norm_num
    exact ⟨hb_eq.trans hmax.symm, by omega⟩
  · have ht8 : 8 ≤ t := by omega
    have hmax : max 4 (t / 2) = t / 2 := Nat.max_eq_right (by omega)
    suffices hb_eq : b = t / 2 by exact ⟨hb_eq.trans hmax.symm, by omega⟩
    by_contra hb_ne
    have hex_two : ∃ i₁ i₂ : Fin a, i₁ ≠ i₂ ∧ (∀ k : Fin a, (B k).card ≤ (B i₁).card) ∧
        (B i₂).card ≤ (B i₁).card ∧ 2 ≤ (B i₂).card := by
      have hex_pair : ∃ j₁ j₂ : Fin a, j₁ ≠ j₂ ∧ 2 ≤ (B j₁).card ∧ 2 ≤ (B j₂).card := by
        by_contra hno; push Not at hno
        by_cases hex1 : ∃ k : Fin a, 2 ≤ (B k).card
        · rcases hex1 with ⟨k, hk⟩
          have hrest : ∀ i : Fin a, i ≠ k → (B i).card = 1 := fun i hik ↦ by
            have h1 : 1 ≤ (B i).card := (hB.1 i).card_pos
            have hlt2 : (B i).card < 2 := by
              by_contra hge
              have := hno i k hik (Nat.not_lt.mp hge)
              omega
            omega
          obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin a, i₀ ≠ k := by
            by_cases hk0 : k = ⟨0, by omega⟩
            · exact ⟨⟨1, by omega⟩, fun h ↦ absurd (congrArg Fin.val (h.trans hk0)) (by norm_num)⟩
            · exact ⟨⟨0, by omega⟩, fun h ↦ hk0 h.symm⟩
          have hk2 : (B k).card = 2 := by
            have := hA3 k i₀; have := hrest i₀ hi₀; omega
          have hsum := hB.sum_card_eq
          rw [Fintype.card_fin, ← add_sum_erase univ (fun i ↦ (B i).card) (mem_univ k),
            sum_congr rfl fun i hi ↦ hrest i (ne_of_mem_erase hi), sum_const,
            card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
            hk2] at hsum
          omega
        · push Not at hex1
          have hall1 : ∀ i : Fin a, (B i).card = 1 := fun i ↦ by
            have h1 : 1 ≤ (B i).card := (hB.1 i).card_pos
            have hlt2 : (B i).card < 2 := hex1 i
            omega
          have hsum := hB.sum_card_eq
          rw [Fintype.card_fin, sum_congr rfl fun i _ ↦ hall1 i, sum_const, card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one] at hsum
          omega
      obtain ⟨i₁, _, hmax₁⟩ := exists_max_image univ (fun i : Fin a ↦ (B i).card)
        ⟨⟨0, by omega⟩, mem_univ _⟩
      obtain ⟨i₂, hi₂_mem, hmax₂⟩ := exists_max_image (univ.erase i₁)
        (fun i : Fin a ↦ (B i).card) (card_pos.mp (by
          rw [card_erase_of_mem (mem_univ i₁), card_univ, Fintype.card_fin]; omega))
      have hne : i₁ ≠ i₂ := (mem_erase.mp hi₂_mem).1.symm
      rcases hex_pair with ⟨j₁, j₂, hjne, hj₁, hj₂⟩
      have hi₂_ge2 : 2 ≤ (B i₂).card := by
        by_cases hj : j₁ = i₁
        · exact hj₂.trans (hmax₂ j₂ (mem_erase.mpr ⟨hj ▸ hjne.symm, mem_univ _⟩))
        · exact hj₁.trans (hmax₂ j₁ (mem_erase.mpr ⟨hj, mem_univ _⟩))
      exact ⟨i₁, i₂, hne, fun k ↦ hmax₁ k (mem_univ k), hmax₁ i₂ (mem_univ i₂), hi₂_ge2⟩
    rcases hex_two with ⟨i₁, i₂, hne, hmax, hle21, hi₂_ge2⟩
    have hvpos : ∀ v : Fin b, 0 < R.vWeight v :=
      vWeight_pos_of_extremal_satisfiesA1 (by omega) (by omega) hfree hext hA1
    have hc₁_le3 : (B i₁).card ≤ 3 := ha2_le3.2 i₁
    rcases Nat.eq_or_lt_of_le hc₁_le3 with hc₁_3 | hc₁_lt3
    · rcases Nat.eq_or_lt_of_le hle21 with hc₂_3 | hc₂_lt3
      · exact s_eq_four_case1 hext hB hA4 hvpos hab hne hc₁_3 (hc₂_3.trans hc₁_3)
      · have hc₂_2 : (B i₂).card = 2 := by omega
        exact s_eq_four_case2 hext hB hA4 hvpos hab hne hc₁_3 hc₂_2
    · have hc₁_2 : (B i₁).card = 2 := by omega
      have hc₂_2 : (B i₂).card = 2 := by omega
      exact s_eq_four_case3 hext hB hA4 hvpos ht8 hab hne hmax hc₁_2 hc₂_2

end CaseFour

end RamseyTuran

end Papers.arxiv_2403_12919
