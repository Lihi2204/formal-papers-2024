module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Zheng, "Rainbow Combinatorial Lines
   in Hypercubes", arXiv:2410.12192, https://arxiv.org/abs/2410.12192. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12192.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Bounds and Exact 2-Hypercube Values

This module formalizes Section 2 (Theorems 2.1 and 2.2, Corollaries 2.3 and 2.5) and Section 3
(Theorem 3.1) of Michael Zheng's preprint *"Rainbow Combinatorial Lines in Hypercubes"*
(`arXiv:2410.12192`), together with the counterexample showing that the Theorems 2.1--2.2 hypothesis
`k > 2` is necessary in Corollary 2.5.

## Main declarations

- `Papers.arxiv_2410_12192.recursive_lower_bound`,
  `Papers.arxiv_2410_12192.recursive_upper_bound`, and
  `Papers.arxiv_2410_12192.recursive_bounds`: Theorem 2.1, proving
  `(k - 2) * ah(k, n - 1) - k + 3 < ah(k, n) ≤ k * ah(k, n - 1) - k - 1` for `k > 2, n > 1`.
- `Papers.arxiv_2410_12192.nonrecursive_lower_bound`,
  `Papers.arxiv_2410_12192.nonrecursive_upper_bound`, and
  `Papers.arxiv_2410_12192.nonrecursive_bounds`: Theorem 2.2, proving
  `(k - 1) ^ n < ah(k, n) ≤ ((k - 1)^2 - 2) / (k - 1) * k^(n - 1) + (k + 1) / (k - 1)`
  for `k, n > 2` (and in fact for all `k > 2, n ≥ 1`).
- `Papers.arxiv_2410_12192.three_hypercube_bounds`: Corollary 2.3,
  `2 ^ n < ah(3, n) ≤ 3 ^ (n - 1) + 2` for `n ≥ 1`.
- `Papers.arxiv_2410_12192.improved_nonrecursive_upper_bound` and
  `Papers.arxiv_2410_12192.erratum_corollary_2_5_counterexample_k_two`: Corollary 2.5
  propagating `ah(k, m) ≤ a_m` to all `n > m` under `k > 2`, and counterexample at `k = 2`.
- `Papers.arxiv_2410_12192.two_hypercube_exact`: Theorem 3.1, `ah(2, n) = 2` for `n ≥ 1`.

## Source correspondence

Corresponds to `Anti_Hales_Jewett_Hypercubes.tex`
(`arXiv:2410.12192`):
- Theorem 2.1 (`Anti_Hales_Jewett_Hypercubes.tex:57-59, 83-95`): `recursive_lower_bound`,
  `recursive_upper_bound`, `recursive_bounds`.
- Theorem 2.2 (`Anti_Hales_Jewett_Hypercubes.tex:60-62, 97-110`): `nonrecursive_lower_bound`,
  `nonrecursive_upper_bound`, `nonrecursive_bounds`.
- Corollary 2.3 (`Anti_Hales_Jewett_Hypercubes.tex:64-66, 127-129`): `three_hypercube_bounds`.
- Corollary 2.5 (`Anti_Hales_Jewett_Hypercubes.tex:111-113`): `improved_nonrecursive_upper_bound`.
- Theorem 3.1 (`Anti_Hales_Jewett_Hypercubes.tex:117-124`): `two_hypercube_exact`.

## Formalization Notes

- Corollary 2.5 (`Anti_Hales_Jewett_Hypercubes.tex:111-113`) omits repeating the Theorems 2.1--2.2
  hypothesis `k > 2`; `erratum_corollary_2_5_counterexample_k_two` records the counterexample at
  `k = 2, m = 1, a_1 = 2, n = 2`.
-/

public section

namespace Papers.arxiv_2410_12192

open Combinatorics

/-! ### 1. Theorem 2.1: Recursive Bounds for `ah(k, n)` -/

/-- Exact arithmetic simplification for the recursive lower bound expression when `k > 2` and
`n > 1`. -/
private lemma recursive_lower_expr_eq {k n : ℕ} (hk : 2 < k) (hn : 1 < n) :
    (k - 2) * antiHalesJewett k (n - 1) - k + 3 =
      (k - 2) * (antiHalesJewett k (n - 1) - 1) + 1 := by
  have hle : k ≤ antiHalesJewett k (n - 1) := le_antiHalesJewett (by omega)
  have hmul : k ≤ (k - 2) * antiHalesJewett k (n - 1) := by
    calc k = 1 * k := (one_mul k).symm
      _ ≤ (k - 2) * k := Nat.mul_le_mul_right k (by omega)
      _ ≤ (k - 2) * antiHalesJewett k (n - 1) := Nat.mul_le_mul_left (k - 2) hle
  have hmul2 : (k - 2) * antiHalesJewett k (n - 1) =
      (k - 2) * (antiHalesJewett k (n - 1) - 1) + (k - 2) := by
    have h1 : antiHalesJewett k (n - 1) = (antiHalesJewett k (n - 1) - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.mul_add, Nat.mul_one]
  omega

/-- Lower bound of Theorem 2.1: `(k - 2) * ah(k, n - 1) - k + 3 < ah(k, n)` for `k > 2` and
`n > 1`. -/
theorem recursive_lower_bound {k n : ℕ} (hk : 2 < k) (hn : 1 < n) :
    (k - 2) * antiHalesJewett k (n - 1) - k + 3 < antiHalesJewett k n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  have hah : k ≤ antiHalesJewett k m := le_antiHalesJewett hm
  set r : ℕ := antiHalesJewett k m - 1
  have hr : 2 ≤ r := by omega
  have hnot : ¬ IsAntiHalesJewett k m r :=
    (lt_antiHalesJewett_iff (by omega)).mp (by omega)
  rw [not_isAntiHalesJewett_iff] at hnot
  obtain ⟨C₀, hC₀surj, hC₀rf⟩ := hnot
  set R : ℕ := (k - 2) * r + 1
  have hR_pos : 1 ≤ R := by omega
  let C : (Fin (m + 1) → Fin k) → Fin R := fun v ↦
    if hv : (v 0).1 < k - 2 then
      ⟨(v 0).1 * r + (C₀ (Fin.removeNth 0 v)).1, by
        have h1 : (v 0).1 + 1 ≤ k - 2 := hv
        have h2 : (C₀ (Fin.removeNth 0 v)).1 < r := (C₀ _).2
        have h3 : ((v 0).1 + 1) * r ≤ (k - 2) * r := Nat.mul_le_mul_right r h1
        rw [Nat.add_mul, Nat.one_mul] at h3
        omega⟩
    else
      ⟨(k - 2) * r, by omega⟩
  have hCsurj : Function.Surjective C := by
    intro y
    by_cases hy : y.1 < (k - 2) * r
    · have hrpos : 0 < r := by omega
      let q : ℕ := y.1 / r
      let s : ℕ := y.1 % r
      have hq : q < k - 2 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hs : s < r := Nat.mod_lt y.1 hrpos
      obtain ⟨v₀, hv₀⟩ := hC₀surj ⟨s, hs⟩
      let qf : Fin k := ⟨q, by omega⟩
      refine ⟨Fin.insertNth (α := fun _ ↦ Fin k) 0 qf v₀, ?_⟩
      apply Fin.ext
      have hv0 : (Fin.insertNth (α := fun _ ↦ Fin k) 0 qf v₀ 0).1 = q := by
        simp [qf]
      have hrem : Fin.removeNth 0 (Fin.insertNth (α := fun _ ↦ Fin k) 0 qf v₀) = v₀ :=
        Fin.removeNth_insertNth (α := fun _ ↦ Fin k) 0 qf v₀
      simp only [C, hv0, hq, ↓reduceDIte, hrem, hv₀, Fin.val_mk]
      rw [Nat.mul_comm q r]
      exact Nat.div_add_mod y.1 r
    · refine ⟨fun _ ↦ ⟨k - 2, by omega⟩, ?_⟩
      apply Fin.ext
      have hnotlt : ¬ (k - 2 < k - 2) := Nat.lt_irrefl _
      simp only [C, Fin.val_mk, hnotlt, ↓reduceDIte]
      omega
  have hCrf : IsRainbowFree C := by
    intro l hl
    cases h0 : l.idxFun 0 with
    | none =>
      let a₁ : Fin k := ⟨k - 2, by omega⟩
      let a₂ : Fin k := ⟨k - 1, by omega⟩
      have ha_ne : a₁ ≠ a₂ := Fin.ne_of_val_ne (by dsimp [a₁, a₂]; omega)
      have hl1 : l a₁ 0 = a₁ := l.apply_none a₁ 0 h0
      have hl2 : l a₂ 0 = a₂ := l.apply_none a₂ 0 h0
      have hEq : C (l a₁) = C (l a₂) := by
        simp only [C, hl1, hl2, a₁, a₂, Fin.val_mk, Nat.lt_irrefl, ↓reduceDIte,
          show ¬ k - 1 < k - 2 by omega]
      exact ha_ne (hl hEq)
    | some a =>
      by_cases ha : a.1 < k - 2
      · obtain ⟨j, hj⟩ := l.proper
        have hj0 : j ≠ 0 := fun hjz ↦ by subst hjz; rw [h0] at hj; cases hj
        obtain ⟨j₀, rfl⟩ := Fin.exists_succ_eq.mpr hj0
        let l' : Line (Fin k) (Fin m) :=
          { idxFun := fun i ↦ l.idxFun i.succ
            proper := ⟨j₀, hj⟩ }
        have hrem : ∀ x : Fin k, Fin.removeNth 0 (l x) = l' x := by
          intro x
          ext i
          simp [Fin.removeNth, l', Line.coe_apply]
        have hnotr : ¬ l'.IsRainbow C₀ := hC₀rf l'
        rw [Line.not_isRainbow_iff] at hnotr
        obtain ⟨x₁, x₂, hC₀eq, hne⟩ := hnotr
        apply hne
        apply hl
        apply Fin.ext
        have hx1 : l x₁ 0 = a := l.apply_some h0
        have hx2 : l x₂ 0 = a := l.apply_some h0
        simp only [C, hx1, hx2, ha, ↓reduceDIte, hrem, hC₀eq]
      · let x₀ : Fin k := ⟨0, by omega⟩
        let x₁ : Fin k := ⟨1, by omega⟩
        have hne : x₀ ≠ x₁ := Fin.ne_of_val_ne (by dsimp [x₀, x₁]; omega)
        have hx₀ : l x₀ 0 = a := l.apply_some h0
        have hx₁ : l x₁ 0 = a := l.apply_some h0
        have hEq : C (l x₀) = C (l x₁) := by
          simp only [C, hx₀, hx₁, ha, ↓reduceDIte]
        exact hne (hl hEq)
  have hlt : R < antiHalesJewett k (m + 1) :=
    (lt_antiHalesJewett_iff hR_pos).mpr (not_isAntiHalesJewett_iff.mpr ⟨C, hCsurj, hCrf⟩)
  have hexpr : (k - 2) * antiHalesJewett k ((m + 1) - 1) - k + 3 = R := by
    simpa [R, r] using recursive_lower_expr_eq hk hn
  omega

/-- Upper bound of Theorem 2.1: `ah(k, n) ≤ k * ah(k, n - 1) - k - 1` for `k > 2` and `n > 1`.
-/
theorem recursive_upper_bound {k n : ℕ} (hk : 2 < k) (hn : 1 < n) :
    antiHalesJewett k n ≤ k * antiHalesJewett k (n - 1) - k - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  set M : ℕ := antiHalesJewett k m
  have hM : k ≤ M := le_antiHalesJewett hm
  set R : ℕ := k * M - k - 1
  have hk3 : 3 ≤ k := hk
  have hM3 : 3 ≤ M := by omega
  have hkm : 9 ≤ k * M := Nat.mul_le_mul hk3 hM3
  have hmul_sub : k * M = k * (M - 1) + k := by
    have h1 : M = (M - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.mul_add, Nat.mul_one]
  have hkM : k + 2 ≤ k * M := by
    have h3 : k * 3 ≤ k * M := Nat.mul_le_mul_left k hM3
    omega
  have hR_pos : 1 ≤ R := by omega
  have hR_succ : R + 1 = k * (M - 1) := by dsimp [R]; omega
  rw [show m + 1 - 1 = m from rfl]
  change antiHalesJewett k (m + 1) ≤ R
  rw [antiHalesJewett_le_iff hR_pos]
  by_contra hnot
  rw [not_isAntiHalesJewett_iff] at hnot
  obtain ⟨C, hCsurj, hCrf⟩ := hnot
  let A : Fin k → Finset (Fin R) := fun i ↦ layerColors C 0 i
  have hAi_le : ∀ i : Fin k, (A i).card ≤ M - 1 := by
    intro i
    have hlt := layerColors_card_lt_antiHalesJewett hCrf 0 i
    change (A i).card < M at hlt
    omega
  have himg : Finset.univ.image C = Finset.univ :=
    Finset.eq_univ_of_forall fun c ↦
      let ⟨v, hv⟩ := hCsurj c
      Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩
  have hbiUnion : Finset.univ.biUnion A = Finset.univ := by
    change Finset.univ.biUnion (fun i ↦ layerColors C 0 i) = Finset.univ
    rw [layerColors_biUnion_eq_image, himg]
  let mult : Fin R → ℕ := fun c ↦ (Finset.univ.filter (fun i : Fin k ↦ c ∈ A i)).card
  have hmult_ge_one : ∀ c : Fin R, 1 ≤ mult c := by
    intro c
    have hc : c ∈ Finset.univ.biUnion A := hbiUnion.symm ▸ Finset.mem_univ c
    rw [Finset.mem_biUnion] at hc
    obtain ⟨i, _, hci⟩ := hc
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
  have hsum_eq : ∑ i : Fin k, (A i).card = ∑ c : Fin R, mult c := by
    calc ∑ i : Fin k, (A i).card
        = ∑ i : Fin k, ∑ c : Fin R, (if c ∈ A i then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Finset.sum_ite_mem]
      _ = ∑ c : Fin R, ∑ i : Fin k, (if c ∈ A i then 1 else 0) := Finset.sum_comm
      _ = ∑ c : Fin R, mult c := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp [mult, Finset.card_filter]
  have hsum_le : ∑ i : Fin k, (A i).card ≤ R + 1 := by
    calc ∑ i : Fin k, (A i).card
        ≤ ∑ _ : Fin k, (M - 1) := Finset.sum_le_sum fun i _ ↦ hAi_le i
      _ = k * (M - 1) := by simp
      _ = R + 1 := hR_succ.symm
  have hsum_mult : ∑ c : Fin R, mult c = ∑ c : Fin R, (mult c - 1) + R := by
    calc ∑ c : Fin R, mult c
        = ∑ c : Fin R, ((mult c - 1) + 1) :=
          Finset.sum_congr rfl fun c _ ↦ by have := hmult_ge_one c; omega
      _ = ∑ c : Fin R, (mult c - 1) + ∑ _ : Fin R, 1 := Finset.sum_add_distrib
      _ = ∑ c : Fin R, (mult c - 1) + R := by simp
  have hslack : ∑ c : Fin R, (mult c - 1) ≤ 1 := by omega
  let z0 : Fin k := ⟨0, by omega⟩
  have hzero_pillar : ¬ (Line.pillar 0 (fun _ : Fin m ↦ z0)).IsRainbow C := hCrf _
  rw [Line.isRainbow_pillar] at hzero_pillar
  unfold Function.Injective at hzero_pillar
  push Not at hzero_pillar
  obtain ⟨i₀, j₀, hceq₀, hij₀⟩ := hzero_pillar
  let c₀ : Fin R := C (Fin.insertNth 0 i₀ (fun _ ↦ z0))
  have hc₀_i₀ : c₀ ∈ A i₀ := layerSlice_mem_layerColors C 0 i₀ _
  have hc₀_j₀ : c₀ ∈ A j₀ := mem_layerColors_iff.mpr ⟨_, hceq₀.symm⟩
  have hmult_c₀_ge : 2 ≤ mult c₀ := by
    refine Finset.one_lt_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_i₀⟩,
      j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_j₀⟩, hij₀⟩
  have hterm_c₀_le : mult c₀ - 1 ≤ ∑ c : Fin R, (mult c - 1) :=
    Finset.single_le_sum (f := fun c ↦ mult c - 1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c₀)
  have hmult_c₀_eq : mult c₀ = 2 := by omega
  have hslack_eq : ∑ c : Fin R, (mult c - 1) = 1 := by omega
  have hmult_other : ∀ c : Fin R, c ≠ c₀ → mult c = 1 := by
    intro c hne
    have hpair : (mult c - 1) + (mult c₀ - 1) ≤ ∑ x : Fin R, (mult x - 1) := by
      have hsub : ({c, c₀} : Finset (Fin R)) ⊆ Finset.univ := Finset.subset_univ _
      have hle : ∑ x ∈ ({c, c₀} : Finset (Fin R)), (mult x - 1) ≤
          ∑ x : Fin R, (mult x - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
      rwa [Finset.sum_pair hne] at hle
    have := hmult_ge_one c
    omega
  have hfilter_c₀ : Finset.univ.filter (fun i : Fin k ↦ c₀ ∈ A i) = {i₀, j₀} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnotmem
      have h3 : 3 ≤ mult c₀ := by
        have hsub : ({i, i₀, j₀} : Finset (Fin k)) ⊆
            Finset.univ.filter (fun x ↦ c₀ ∈ A x) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hi
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_i₀⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₀_j₀⟩
        have hcard := Finset.card_le_card hsub
        have h3eq : ({i, i₀, j₀} : Finset (Fin k)).card = 3 := by
          have hi1 : i ≠ i₀ := fun h ↦ hnotmem (Or.inl h)
          have hi2 : i ≠ j₀ := fun h ↦ hnotmem (Or.inr h)
          rw [Finset.card_insert_of_notMem (by simp [hi1, hi2]), Finset.card_pair hij₀]
        exact h3eq ▸ hcard
      omega
    · rw [Finset.card_pair hij₀]
      change 2 ≤ mult c₀
      omega
  have hsum_full : ∑ i : Fin k, (A i).card = k * (M - 1) := by omega
  have hAi₀_card : (A i₀).card = M - 1 := by
    by_contra hne
    have hlt : (A i₀).card < M - 1 := lt_of_le_of_ne (hAi_le i₀) hne
    have hsum_lt : ∑ i : Fin k, (A i).card < ∑ _ : Fin k, (M - 1) :=
      Finset.sum_lt_sum (fun i _ ↦ hAi_le i) ⟨i₀, Finset.mem_univ _, hlt⟩
    have hconst : ∑ _ : Fin k, (M - 1) = k * (M - 1) := by simp
    rw [hconst] at hsum_lt
    omega
  have hAi₀_ge2 : 2 ≤ (A i₀).card := by omega
  have hAi₀_const : ∀ v : Fin m → Fin k, C (Fin.insertNth 0 i₀ v) = c₀ := by
    intro v
    have hpil : ¬ (Line.pillar 0 v).IsRainbow C := hCrf _
    rw [Line.isRainbow_pillar] at hpil
    unfold Function.Injective at hpil
    push Not at hpil
    obtain ⟨p, q, hpq, hne⟩ := hpil
    let cv : Fin R := C (Fin.insertNth 0 p v)
    have hcv_p : cv ∈ A p := layerSlice_mem_layerColors C 0 p v
    have hcv_q : cv ∈ A q := mem_layerColors_iff.mpr ⟨v, hpq.symm⟩
    have hcv_mult : 2 ≤ mult cv :=
      Finset.one_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv_p⟩,
        q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv_q⟩, hne⟩
    have hcv_eq : cv = c₀ := by
      by_contra hneq
      have := hmult_other cv hneq
      omega
    have hpin : p ∈ Finset.univ.filter (fun i : Fin k ↦ c₀ ∈ A i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv_eq ▸ hcv_p⟩
    have hqin : q ∈ Finset.univ.filter (fun i : Fin k ↦ c₀ ∈ A i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv_eq ▸ hcv_q⟩
    rw [hfilter_c₀, Finset.mem_insert, Finset.mem_singleton] at hpin hqin
    rcases hpin with rfl | rfl
    · exact hcv_eq
    · rcases hqin with rfl | rfl
      · exact hpq.symm.trans hcv_eq
      · exact absurd rfl hne
  have hsub : A i₀ ⊆ {c₀} := by
    intro c hc
    obtain ⟨v, rfl⟩ := mem_layerColors_iff.mp hc
    rw [Finset.mem_singleton]
    exact hAi₀_const v
  have hle1 : (A i₀).card ≤ 1 := by
    calc (A i₀).card ≤ ({c₀} : Finset (Fin R)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton c₀
  omega

/-- Combined recursive bounds of Theorem 2.1. -/
theorem recursive_bounds {k n : ℕ} (hk : 2 < k) (hn : 1 < n) :
    (k - 2) * antiHalesJewett k (n - 1) - k + 3 < antiHalesJewett k n ∧
      antiHalesJewett k n ≤ k * antiHalesJewett k (n - 1) - k - 1 :=
  ⟨recursive_lower_bound hk hn, recursive_upper_bound hk hn⟩

/-! ### 2. Theorem 2.2, Corollary 2.3, and Corollary 2.5: Non-Recursive Bounds -/

/-- Lower bound of Theorem 2.2: `(k - 1) ^ n < ah(k, n)` for all `k ≥ 2` and `n : ℕ` (in
particular for `k, n > 2`). -/
theorem nonrecursive_lower_bound {k n : ℕ} (hk : 2 ≤ k) :
    (k - 1) ^ n < antiHalesJewett k n := by
  let C : (Fin n → Fin k) → (Fin n → Fin (k - 1)) :=
    fun v r ↦ ⟨min (v r).1 (k - 2), by omega⟩
  have hCsurj : Function.Surjective C := by
    intro y
    refine ⟨fun r ↦ ⟨(y r).1, by have := (y r).2; omega⟩, ?_⟩
    ext r
    have hy := (y r).2
    simp only [C]
    omega
  have hCrf : IsRainbowFree C := by
    intro l hl
    let x₁ : Fin k := ⟨k - 2, by omega⟩
    let x₂ : Fin k := ⟨k - 1, by omega⟩
    have hne : x₁ ≠ x₂ := Fin.ne_of_val_ne (by dsimp [x₁, x₂]; omega)
    have hEq : C (l x₁) = C (l x₂) := by
      ext r
      cases hr : l.idxFun r with
      | none =>
        have hl1 : l x₁ r = x₁ := l.apply_none x₁ r hr
        have hl2 : l x₂ r = x₂ := l.apply_none x₂ r hr
        simp only [C, hl1, hl2, x₁, x₂, Fin.val_mk]
        omega
      | some a =>
        simp only [C, Line.coe_apply, hr, Option.getD_some]
    exact hne (hl hEq)
  have hcard : (Finset.univ.image C).card = (k - 1) ^ n := by
    have himg : Finset.univ.image C = Finset.univ :=
      Finset.eq_univ_of_forall fun y ↦
        let ⟨v, hv⟩ := hCsurj y
        Finset.mem_image.mpr ⟨v, Finset.mem_univ v, hv⟩
    rw [himg, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hpow_pos : 1 ≤ (k - 1) ^ n := Nat.one_le_pow n (k - 1) (by omega)
  rw [lt_antiHalesJewett_iff hpow_pos, isAntiHalesJewett_iff_forall_range_card]
  push Not
  exact ⟨Fin n → Fin (k - 1), inferInstance, C, hcard, hCrf⟩

/-- General closed-form solution of the linear recurrence `f(j + 1) ≤ k * f(j) - k - 1` starting
from `f(m) ≤ a_m` (`k > 2, m ≥ 1`). -/
theorem recurrence_closed_form {k m aₘ : ℕ} (hk : 2 < k)
    {f : ℕ → ℕ} (hinit : f m ≤ aₘ)
    (hstep : ∀ j : ℕ, m ≤ j → f (j + 1) ≤ k * f j - k - 1 ∧ k + 1 ≤ k * f j) :
    ∀ n : ℕ, m ≤ n →
      (f n : ℚ) ≤
        (((aₘ : ℚ) - 1) * ((k : ℚ) - 1) - 2) / ((k : ℚ) - 1) * (k : ℚ) ^ (n - m) +
          ((k : ℚ) + 1) / ((k : ℚ) - 1) := by
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + d := ⟨n - m, by omega⟩
  rw [show m + d - m = d from Nat.add_sub_cancel_left m d]
  have hk1_ne : ((k : ℚ) - 1) ≠ 0 := by
    have hk_q : (2 : ℚ) < (k : ℚ) := by exact_mod_cast hk
    linarith
  induction d with
  | zero =>
    simp only [Nat.add_zero, pow_zero, mul_one]
    have hinit_q : (f m : ℚ) ≤ (aₘ : ℚ) := by exact_mod_cast hinit
    have hid :
        (((aₘ : ℚ) - 1) * ((k : ℚ) - 1) - 2) / ((k : ℚ) - 1) + ((k : ℚ) + 1) / ((k : ℚ) - 1) =
          (aₘ : ℚ) := by
      field_simp [hk1_ne]
      ring
    linarith
  | succ d ih =>
    have hmd : m ≤ m + d := Nat.le_add_right m d
    have ih' := ih hmd
    obtain ⟨hle, hsub⟩ := hstep (m + d) hmd
    have hle_add : f (m + d + 1) + (k + 1) ≤ k * f (m + d) := by omega
    have hle_q : (f (m + (d + 1)) : ℚ) ≤ (k : ℚ) * (f (m + d) : ℚ) - (k : ℚ) - 1 := by
      have hq : (f (m + d + 1) : ℚ) + ((k : ℚ) + 1) ≤ (k : ℚ) * (f (m + d) : ℚ) := by
        exact_mod_cast hle_add
      rw [← Nat.add_assoc]
      linarith
    have hk_nonneg : (0 : ℚ) ≤ (k : ℚ) := by positivity
    have hmul : (k : ℚ) * (f (m + d) : ℚ) ≤
        (k : ℚ) * ((((aₘ : ℚ) - 1) * ((k : ℚ) - 1) - 2) / ((k : ℚ) - 1) * (k : ℚ) ^ d +
          ((k : ℚ) + 1) / ((k : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_left ih' hk_nonneg
    have halg : (k : ℚ) *
        ((((aₘ : ℚ) - 1) * ((k : ℚ) - 1) - 2) / ((k : ℚ) - 1) * (k : ℚ) ^ d +
          ((k : ℚ) + 1) / ((k : ℚ) - 1)) - (k : ℚ) - 1 =
        (((aₘ : ℚ) - 1) * ((k : ℚ) - 1) - 2) / ((k : ℚ) - 1) * (k : ℚ) ^ (d + 1) +
          ((k : ℚ) + 1) / ((k : ℚ) - 1) := by
      rw [pow_succ']
      field_simp [hk1_ne]
      ring
    linarith

/-- Upper bound of Theorem 2.2 (valid for all `k > 2` and `n ≥ 1`, and in particular `k, n > 2`).
-/
theorem nonrecursive_upper_bound {k n : ℕ} (hk : 2 < k) (hn : 1 ≤ n) :
    (antiHalesJewett k n : ℚ) ≤
      (((k : ℚ) - 1) ^ 2 - 2) / ((k : ℚ) - 1) * (k : ℚ) ^ (n - 1) +
        ((k : ℚ) + 1) / ((k : ℚ) - 1) := by
  have hbase : antiHalesJewett k 1 ≤ k := (antiHalesJewett_one_right (by omega)).le
  have hstep : ∀ j : ℕ, 1 ≤ j →
      antiHalesJewett k (j + 1) ≤ k * antiHalesJewett k j - k - 1 ∧
        k + 1 ≤ k * antiHalesJewett k j := by
    intro j hj
    have hrec := recursive_upper_bound hk (by omega : 1 < j + 1)
    have hle := le_antiHalesJewett (k := k) hj
    have hk_le : 3 ≤ k := hk
    have hM_ge : 3 ≤ antiHalesJewett k j := by omega
    have hmul : 9 ≤ k * antiHalesJewett k j := Nat.mul_le_mul hk_le hM_ge
    have h3 : k * 3 ≤ k * antiHalesJewett k j := Nat.mul_le_mul_left k hM_ge
    exact ⟨by simpa using hrec, by omega⟩
  have hres := recurrence_closed_form hk hbase hstep n hn
  simpa only [sq] using hres

/-- Combined Theorem 2.2: `(k - 1) ^ n < ah(k, n) ≤ ((k - 1)^2 - 2)/(k - 1) * k^(n - 1) +
(k + 1)/(k - 1)` for `k, n > 2`. -/
theorem nonrecursive_bounds {k n : ℕ} (hk : 2 < k) (hn : 2 < n) :
    (k - 1) ^ n < antiHalesJewett k n ∧
      (antiHalesJewett k n : ℚ) ≤
        (((k : ℚ) - 1) ^ 2 - 2) / ((k : ℚ) - 1) * (k : ℚ) ^ (n - 1) +
          ((k : ℚ) + 1) / ((k : ℚ) - 1) :=
  ⟨nonrecursive_lower_bound (by omega), nonrecursive_upper_bound hk (by omega)⟩

/-- Corollary 2.3: for all `n ≥ 1`, `2 ^ n < ah(3, n) ≤ 3 ^ (n - 1) + 2`. -/
theorem three_hypercube_bounds {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n < antiHalesJewett 3 n ∧ antiHalesJewett 3 n ≤ 3 ^ (n - 1) + 2 := by
  refine ⟨?_, ?_⟩
  · simpa using nonrecursive_lower_bound (k := 3) (n := n) (by omega)
  · have hq := nonrecursive_upper_bound (k := 3) (n := n) (by omega) hn
    have hq' : (antiHalesJewett 3 n : ℚ) ≤ ((3 ^ (n - 1) + 2 : ℕ) : ℚ) := by
      push_cast
      linarith [hq]
    exact Nat.cast_le.mp hq'

/-- Corollary 2.5: if `k > 2`, `1 ≤ m < n`, and `ah(k, m) ≤ a_m`, then
`ah(k, n) ≤ ((a_m - 1)(k - 1) - 2)/(k - 1) * k^(n - m) + (k + 1)/(k - 1)`. -/
theorem improved_nonrecursive_upper_bound {k m n aₘ : ℕ} (hk : 2 < k) (hm : 1 ≤ m)
    (hmn : m < n) (ham : antiHalesJewett k m ≤ aₘ) :
    (antiHalesJewett k n : ℚ) ≤
      (((aₘ : ℚ) - 1) * ((k : ℚ) - 1) - 2) / ((k : ℚ) - 1) * (k : ℚ) ^ (n - m) +
        ((k : ℚ) + 1) / ((k : ℚ) - 1) := by
  have hstep : ∀ j : ℕ, m ≤ j →
      antiHalesJewett k (j + 1) ≤ k * antiHalesJewett k j - k - 1 ∧
        k + 1 ≤ k * antiHalesJewett k j := by
    intro j hj
    have hrec := recursive_upper_bound hk (by omega : 1 < j + 1)
    have hle := le_antiHalesJewett (k := k) (by omega : 1 ≤ j)
    have hM_ge : 3 ≤ antiHalesJewett k j := by omega
    have h3 : k * 3 ≤ k * antiHalesJewett k j := Nat.mul_le_mul_left k hM_ge
    exact ⟨by simpa using hrec, by omega⟩
  exact recurrence_closed_form hk ham hstep n (by omega)

/-! ### 3. Section 3: Exact Anti-Hales--Jewett Number for 2-Hypercubes -/

/-- Theorem 3.1: for all `n ≥ 1`, `ah(2, n) = 2`. -/
theorem two_hypercube_exact {n : ℕ} (hn : 1 ≤ n) : antiHalesJewett 2 n = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => exact antiHalesJewett_one_right (by omega)
  | succ m ih =>
    have hm : 1 ≤ m + 1 := by omega
    have hprev : antiHalesJewett 2 (m + 1) = 2 := ih hm
    have hle2 : antiHalesJewett 2 (m + 2) ≤ 2 := by
      rw [antiHalesJewett_le_iff (by omega)]
      intro C hCsurj
      by_contra hnot
      rw [not_exists] at hnot
      have hCrf : IsRainbowFree C := hnot
      have hlayer : ∀ i : Fin 2, (layerColors C 0 i).card = 1 := by
        intro i
        have hlt := layerColors_card_lt_antiHalesJewett hCrf 0 i
        rw [hprev] at hlt
        have hpos : 1 ≤ (layerColors C 0 i).card :=
          Nat.succ_le_of_lt (Finset.card_pos.mpr
            ⟨C (Fin.insertNth 0 i (fun _ ↦ 0)), layerSlice_mem_layerColors C 0 i _⟩)
        omega
      have hcard_c0 : ∀ i : Fin 2, ∀ v w : Fin (m + 1) → Fin 2,
          C (Fin.insertNth 0 i v) = C (Fin.insertNth 0 i w) := by
        intro i v w
        have heq1 : (layerColors C 0 i).card = 1 := hlayer i
        rw [Finset.card_eq_one] at heq1
        obtain ⟨c, hc⟩ := heq1
        have hv : C (Fin.insertNth 0 i v) ∈ ({c} : Finset (Fin 2)) :=
          hc ▸ layerSlice_mem_layerColors C 0 i v
        have hw : C (Fin.insertNth 0 i w) ∈ ({c} : Finset (Fin 2)) :=
          hc ▸ layerSlice_mem_layerColors C 0 i w
        rw [Finset.mem_singleton] at hv hw
        exact hv.trans hw.symm
      have hcross : ∀ v : Fin (m + 1) → Fin 2,
          C (Fin.insertNth 0 0 v) = C (Fin.insertNth 0 1 v) := by
        intro v
        have hpil := hCrf (Line.pillar 0 v)
        rw [Line.isRainbow_pillar] at hpil
        unfold Function.Injective at hpil
        push Not at hpil
        obtain ⟨x₁, x₂, hx, hne⟩ := hpil
        rcases x₁ with ⟨_ | _ | _, _⟩ <;> rcases x₂ with ⟨_ | _ | _, _⟩
        · exact absurd rfl hne
        · exact hx
        · omega
        · exact hx.symm
        · exact absurd rfl hne
        · omega
        · omega
        · omega
        · omega
      let c₀ : Fin 2 := C (fun _ ↦ 0)
      have hzero_ins : Fin.insertNth (α := fun _ ↦ Fin 2) 0 0 (fun _ : Fin (m + 1) ↦ 0) =
          fun _ ↦ 0 := by
        ext i
        cases i using Fin.cases <;> simp
      have hall : ∀ u : Fin (m + 2) → Fin 2, C u = c₀ := by
        intro u
        have hu : u = Fin.insertNth 0 (u 0) (Fin.removeNth 0 u) :=
          (Fin.insertNth_self_removeNth (α := fun _ ↦ Fin 2) 0 u).symm
        rw [hu]
        have hbase : C (Fin.insertNth (α := fun _ ↦ Fin 2) 0 0
            (fun _ : Fin (m + 1) ↦ 0)) = c₀ := by
          rw [hzero_ins]
        rcases u 0 with ⟨_ | _ | _, _⟩
        · exact (hcard_c0 0 (Fin.removeNth 0 u) (fun _ ↦ 0)).trans hbase
        · exact (hcross (Fin.removeNth 0 u)).symm.trans
            ((hcard_c0 0 (Fin.removeNth 0 u) (fun _ ↦ 0)).trans hbase)
        · omega
      let c₁ : Fin 2 := if c₀ = 0 then 1 else 0
      obtain ⟨u, hu⟩ := hCsurj c₁
      have h01 : c₁ = c₀ := hu.symm.trans (hall u)
      by_cases hc₀ : c₀ = 0
      · simp [c₁, hc₀] at h01
      · have hc₀1 : c₀ = 1 := Fin.ext (by omega)
        simp [c₁, hc₀1] at h01
    have hge2 : 2 ≤ antiHalesJewett 2 (m + 2) := le_antiHalesJewett (by omega)
    exact le_antisymm hle2 hge2

/-! ### 4. Erratum Counterexample for Corollary 2.5 when `k = 2` -/

/-- Counterexample showing that Corollary 2.5 requires the Theorems 2.1--2.2 hypothesis `k > 2`:
for `k = 2`, `m = 1`, `a_1 = 2`, and `n = 2`, one has `ah(2, 1) ≤ 2` and `1 < 2`, yet
`ah(2, 2) = 2 > 1 = ((2 - 1)(2 - 1) - 2)/(2 - 1) * 2^(2 - 1) + (2 + 1)/(2 - 1)`. -/
theorem erratum_corollary_2_5_counterexample_k_two :
    antiHalesJewett 2 1 ≤ 2 ∧ (1 : ℕ) < 2 ∧
      ¬ ((antiHalesJewett 2 2 : ℚ) ≤
        (((2 : ℚ) - 1) * ((2 : ℚ) - 1) - 2) / ((2 : ℚ) - 1) * (2 : ℚ) ^ (2 - 1) +
          ((2 : ℚ) + 1) / ((2 : ℚ) - 1)) := by
  have h1 : antiHalesJewett 2 1 = 2 := antiHalesJewett_one_right (by omega)
  have h2 : antiHalesJewett 2 2 = 2 := two_hypercube_exact (by omega)
  refine ⟨by omega, by omega, ?_⟩
  rw [h2]
  norm_num

end Papers.arxiv_2410_12192
