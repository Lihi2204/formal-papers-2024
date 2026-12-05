module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Howard Skogman, Rebecca
   Smith, "Sorting inversion sequences", arXiv:2401.06662 (v2), https://arxiv.org/abs/2401.06662v2,
   DOI: https://doi.org/10.46298/dmtcs.14010. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06662.GeneralizedPopStack
public import Papers.arxiv_2401_06662.GeneratingTree210
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Enumeration of Permutations and Words Sortable by a `(2, 1)`-Pop Stack of Depth `2`

Formalizes the permutation and `k`-ary word enumeration results at the end of Section 3.2 of
Mansour, Skogman, and Smith, *Sorting inversion sequences* (`arXiv:2401.06662v2`), under standard
Lean axioms:
1. The Simion–Schmidt Fibonacci enumeration `F_{n+1}` for permutations of length `n` sortable by a
   `(2, 1)`-pop stack of depth `2` (equivalently avoiding `231`, `312`, and `321`).
2. Burstein's bivariate rational generating function `F(x, y)` for words of length `n` over an
   alphabet `[k]` sortable by a `(2, 1)`-pop stack of depth `2` (equivalently avoiding `120`, `201`,
   and `210`).

## Main declarations

- **Fibonacci enumeration of sortable permutations**:
  `card_perm_genPopStackSortable_two_two_eq_fib`, `card_perm_avoids_231_312_321_eq_fib`.
- **Burstein's bivariate generating function and word-avoidance bridges**:
  `genPopStackTwoTwoWords`, `genPopStackTwoTwoWords_eq_exactOccSetWords`,
  `card_exactOccSetWords_Icc_eq_card_genPopStackTwoTwoWords`, `bursteinRowGF`, `bursteinWordGF`,
  `bursteinNum`, `bursteinDen`, `isUnit_bursteinDen`, `bursteinDen_mul_bursteinWordGF`,
  `bursteinWordGF_eq_mul_inv`, `bursteinWordGF_unique`.

## Source correspondence

Corresponds to `InvSeqFinal.tex` (arXiv:2401.06662v2), Section 3.2:
- Simion–Schmidt Corollary (lines 714–717): `card_perm_genPopStackSortable_two_two_eq_fib`,
  `card_perm_avoids_231_312_321_eq_fib`.
- Burstein Theorem (lines 719–723): `genPopStackTwoTwoWords`,
  `genPopStackTwoTwoWords_eq_exactOccSetWords`,
  `card_exactOccSetWords_Icc_eq_card_genPopStackTwoTwoWords`, `bursteinRowGF`, `bursteinWordGF`,
  `bursteinNum`, `bursteinDen`, `isUnit_bursteinDen`, `bursteinDen_mul_bursteinWordGF`,
  `bursteinWordGF_eq_mul_inv`, `bursteinWordGF_unique`.

Because `PowerSeries ℚ` is a `CommRing` rather than a `Field`, Mathlib's field-coefficient
`PowerSeries.inv` (`⁻¹`) is unavailable on `(ℚ⟦x⟧)⟦y⟧`; accordingly,
`bursteinWordGF_eq_mul_inv` expresses the rational fraction on line 722 via
`Ring.inverse bursteinDen`, which agrees with the unit inverse of `isUnit_bursteinDen`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_06662

open scoped List

/-! ### 1. Shared pattern-avoidance helpers for `{120, 201, 210}` -/

private lemma pat210_three_distinct {p : List ℕ} (hp : p ∈ pat210) :
    ∃ hlen : p.length = 3, p[2]'(by omega) < p[0]'(by omega) ∧
      p[0]'(by omega) ≠ p[1]'(by omega) ∧ p[1]'(by omega) ≠ p[2]'(by omega) ∧
      p[0]'(by omega) ≠ p[2]'(by omega) := by
  rcases mem_pat210_iff.mp hp with rfl | rfl | rfl <;> exact ⟨rfl, by decide⟩

private lemma avoids_pat210_iff_genPopStackTwoTwo {α : Type*} [LinearOrder α] {w : List α} :
    IsGenPopStackSortableWord 2 2 w ↔ ∀ p ∈ pat210, WordAvoids w p := by
  simp [isGenPopStackSortableWord_two_two_iff_avoids, pat210_def]

private lemma avoids_pat210_cons_zero_iff {u : List ℕ} :
    (∀ p ∈ pat210, WordAvoids (0 :: u) p) ↔ (∀ p ∈ pat210, WordAvoids u p) := by
  refine ⟨fun h p hp ↦ (h p hp).sublist (List.sublist_cons_self 0 u), fun h p hp ⟨f, hf, hord⟩ ↦ ?_⟩
  obtain ⟨hlen, h20, _, _, _⟩ := pat210_three_distinct hp
  have hf0_ne : (f ⟨0, by omega⟩).1 ≠ 0 := fun h0 ↦ by
    have hlt := (hord ⟨2, by omega⟩ ⟨0, by omega⟩).mpr h20
    have hw0 : (0 :: u)[(f ⟨0, by omega⟩).1] = 0 := by simp [h0]
    omega
  have hpos : ∀ i : Fin p.length, 1 ≤ (f i).1 := fun i ↦ by
    have := Fin.le_def.mp (hf.monotone (Fin.le_def.mpr (Nat.zero_le i.1) :
      (⟨0, by omega⟩ : Fin p.length) ≤ i))
    omega
  have hsub_lt : ∀ i : Fin p.length, (f i).1 - 1 < u.length := fun i ↦ by
    have hlt_i := (f i).isLt; have hp_i := hpos i; simp at hlt_i; omega
  apply h p hp
  refine ⟨fun i ↦ ⟨(f i).1 - 1, hsub_lt i⟩,
    fun i j hij ↦ by
      have := Fin.lt_def.mp (hf hij); have := hpos i; have := hpos j
      simp only [Fin.lt_def]; omega,
    fun i j ↦ ?_⟩
  have hget_pos : ∀ {t : ℕ} (ht1 : 1 ≤ t) (ht : t < (0 :: u).length),
      (0 :: u)[t] = u[t - 1]'(by simp at ht; omega) := by
    intro t ht1 ht; rcases t with _ | k <;> [omega; simp]
  have hget : ∀ r : Fin p.length, (0 :: u)[(f r).1] = u[(f r).1 - 1]'(hsub_lt r) :=
    fun r ↦ hget_pos (hpos r) (f r).isLt
  rw [← hget i, ← hget j]; exact hord i j

private lemma getElem_cons_cons_mem_of_ge {a b : ℕ} {u : List ℕ} :
    ∀ {n : ℕ}, 2 ≤ n → (hn : n < (a :: b :: u).length) → (a :: b :: u)[n] ∈ u
  | 0, h2, _ => by omega
  | 1, h2, _ => by omega
  | k + 2, _, hn => List.getElem_mem (by simp at hn; omega)

private lemma avoids_pat210_one_zero_cons_iff {u : List ℕ} (hu : ∀ z ∈ u, 2 ≤ z) :
    (∀ p ∈ pat210, WordAvoids (1 :: 0 :: u) p) ↔ (∀ p ∈ pat210, WordAvoids u p) := by
  refine ⟨fun h p hp ↦ (h p hp).sublist (List.Sublist.cons _ (List.sublist_cons_self 0 u)),
    fun h p hp ⟨f, hf, hord⟩ ↦ ?_⟩
  obtain ⟨hlen, h20, _, _, _⟩ := pat210_three_distinct hp
  have h01 := Fin.lt_def.mp (hf (by simp : (⟨0, by omega⟩ : Fin p.length) < ⟨1, by omega⟩))
  have h12 := Fin.lt_def.mp (hf (by simp : (⟨1, by omega⟩ : Fin p.length) < ⟨2, by omega⟩))
  have hf2_ge : 2 ≤ (f ⟨2, by omega⟩).1 := by omega
  have hz_mem : (1 :: 0 :: u)[(f ⟨2, by omega⟩).1] ∈ u :=
    getElem_cons_cons_mem_of_ge hf2_ge (f ⟨2, by omega⟩).isLt
  have hz_ge : 2 ≤ (1 :: 0 :: u)[(f ⟨2, by omega⟩).1] := hu _ hz_mem
  have hlt20 := (hord ⟨2, by omega⟩ ⟨0, by omega⟩).mpr h20
  have hf0_ge : 2 ≤ (f ⟨0, by omega⟩).1 := by
    by_contra hlt2
    rcases (by omega : (f ⟨0, by omega⟩).1 = 0 ∨ (f ⟨0, by omega⟩).1 = 1) with h0 | h1
    · have hw0 : (1 :: 0 :: u)[(f ⟨0, by omega⟩).1] = 1 := by simp [h0]
      omega
    · have hw0 : (1 :: 0 :: u)[(f ⟨0, by omega⟩).1] = 0 := by simp [h1]
      omega
  have hge2 : ∀ i : Fin p.length, 2 ≤ (f i).1 := fun i ↦ by
    have := Fin.le_def.mp (hf.monotone (Fin.le_def.mpr (Nat.zero_le i.1) :
      (⟨0, by omega⟩ : Fin p.length) ≤ i))
    omega
  have hsub2_lt : ∀ i : Fin p.length, (f i).1 - 2 < u.length := fun i ↦ by
    have hlt_i := (f i).isLt; have hg_i := hge2 i; simp at hlt_i; omega
  apply h p hp
  refine ⟨fun i ↦ ⟨(f i).1 - 2, hsub2_lt i⟩,
    fun i j hij ↦ by
      have := Fin.lt_def.mp (hf hij); have := hge2 i; have := hge2 j
      simp only [Fin.lt_def]; omega,
    fun i j ↦ ?_⟩
  have hget_ge2 : ∀ {t : ℕ} (ht2 : 2 ≤ t) (ht : t < (1 :: 0 :: u).length),
      (1 :: 0 :: u)[t] = u[t - 2]'(by simp at ht; omega) := by
    intro t ht2 ht; rcases t with _ | ⟨_ | k⟩ <;> [omega; omega; simp]
  have hget : ∀ r : Fin p.length, (1 :: 0 :: u)[(f r).1] = u[(f r).1 - 2]'(hsub2_lt r) :=
    fun r ↦ hget_ge2 (hge2 r) (f r).isLt
  rw [← hget i, ← hget j]; exact hord i j

/-! ### 2. Simion–Schmidt Fibonacci enumeration for `(2, 1)`-pop stacks of depth `2` -/

private def permLiftZero {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
  invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ)
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by cases i using Fin.cases <;> simp

@[simp] private lemma permLiftZero_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permLiftZero σ 0 = 0 := rfl

@[simp] private lemma permLiftZero_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    permLiftZero σ i.succ = (σ i).succ := rfl

private lemma permLiftZero_injective {m : ℕ} :
    Function.Injective (permLiftZero (m := m)) := fun σ₁ σ₂ heq ↦ by
  ext i
  exact congrArg Fin.val (Fin.succ_inj.mp (by simpa using congrArg (· i.succ) heq))

private lemma exists_permLiftZero_of_apply_zero {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    (h0 : π 0 = 0) : ∃ σ : Equiv.Perm (Fin m), permLiftZero σ = π := by
  have hsymm0 : π.symm 0 = 0 := by simpa using congrArg π.symm h0.symm
  have hpos : ∀ i : Fin m, 1 ≤ (π i.succ).1 := fun i ↦ Nat.pos_of_ne_zero fun hz ↦ by
    have heq : π i.succ = π 0 := Fin.ext (by rw [hz, h0]; rfl)
    exact Fin.succ_ne_zero i (π.injective heq)
  have hpos_symm : ∀ j : Fin m, 1 ≤ (π.symm j.succ).1 := fun j ↦ Nat.pos_of_ne_zero fun hz ↦ by
    have heq : π.symm j.succ = π.symm 0 := Fin.ext (by rw [hz, hsymm0]; rfl)
    exact Fin.succ_ne_zero j (π.symm.injective heq)
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun i ↦ ⟨(π i.succ).1 - 1, by have := (π i.succ).isLt; have := hpos i; omega⟩
      invFun := fun j ↦
        ⟨(π.symm j.succ).1 - 1, by have := (π.symm j.succ).isLt; have := hpos_symm j; omega⟩
      left_inv := fun i ↦ by
        have hsucc : (⟨(π i.succ).1 - 1, by have := (π i.succ).isLt; have := hpos i; omega⟩ :
            Fin m).succ = π i.succ := Fin.ext (by have := hpos i; simp; omega)
        ext; simp [hsucc]
      right_inv := fun j ↦ by
        have hsucc : (⟨(π.symm j.succ).1 - 1,
            by have := (π.symm j.succ).isLt; have := hpos_symm j; omega⟩ : Fin m).succ =
            π.symm j.succ := Fin.ext (by have := hpos_symm j; simp; omega)
        ext; simp [hsucc] }
  refine ⟨σ, ?_⟩
  ext k; cases k using Fin.cases with
  | zero => simp [h0]
  | succ i => simp [σ]; have := hpos i; omega

private lemma ofFn_val_permLiftZero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (List.ofFn (permLiftZero σ)).map Fin.val =
      0 :: ((List.ofFn σ).map Fin.val).map (· + 1) := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    have hk_m : k < m := by simp at hk₁; omega
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_succ]
    exact (congrArg Fin.val (permLiftZero_succ σ ⟨k, hk_m⟩)).trans (Fin.val_succ _)

private lemma ofFn_val_swap_permLiftZero2 {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (List.ofFn (Equiv.swap (0 : Fin (n + 2)) 1 * permLiftZero (permLiftZero τ))).map Fin.val =
      1 :: 0 :: ((List.ofFn τ).map Fin.val).map (· + 2) := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rcases k with _ | ⟨_ | k⟩
  · simp
  · simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero,
      Equiv.Perm.mul_apply]
    have h1_eq : (⟨0 + 1, by omega⟩ : Fin (n + 2)) = (0 : Fin (n + 1)).succ := rfl
    rw [h1_eq, permLiftZero_succ, permLiftZero_zero]
    change (Equiv.swap (0 : Fin (n + 2)) 1 1).1 = 0
    rw [Equiv.swap_apply_right]; rfl
  · have hk_n : k < n := by simp at hk₁; omega
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_cons_succ, Equiv.Perm.mul_apply]
    have h2_eq : (⟨k + 1 + 1, by omega⟩ : Fin (n + 2)) = (⟨k, hk_n⟩ : Fin n).succ.succ := rfl
    rw [h2_eq, permLiftZero_succ, permLiftZero_succ]
    have hne0 : (τ ⟨k, hk_n⟩).succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have hne1 : (τ ⟨k, hk_n⟩).succ.succ ≠ (1 : Fin (n + 2)) := fun h ↦
      Fin.succ_ne_zero _ (Fin.succ_inj.mp h)
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
    simp [Fin.val_succ, add_assoc]

private lemma avoids_pat210_ofFn_iff_val {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (∀ p ∈ pat210, WordAvoids (List.ofFn π) p) ↔
      (∀ p ∈ pat210, WordAvoids ((List.ofFn π).map Fin.val) p) :=
  ⟨fun h p hp ↦ (wordAvoids_map_iff_of_strictMonoOn (g := Fin.val)
      (fun _ _ _ _ hab ↦ hab) p).mpr (h p hp),
   fun h p hp ↦ (wordAvoids_map_iff_of_strictMonoOn (g := Fin.val)
      (fun _ _ _ _ hab ↦ hab) p).mp (h p hp)⟩

private lemma sortable_permLiftZero_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsGenPopStackSortableWord 2 2 (List.ofFn (permLiftZero σ)) ↔
      IsGenPopStackSortableWord 2 2 (List.ofFn σ) := by
  rw [avoids_pat210_iff_genPopStackTwoTwo, avoids_pat210_iff_genPopStackTwoTwo,
    avoids_pat210_ofFn_iff_val, avoids_pat210_ofFn_iff_val, ofFn_val_permLiftZero,
    avoids_pat210_cons_zero_iff]
  exact ⟨fun h p hp ↦
      (wordAvoids_map_iff_of_strictMonoOn (fun _ _ _ _ hab ↦ by omega) p).mp (h p hp),
    fun h p hp ↦
      (wordAvoids_map_iff_of_strictMonoOn (fun _ _ _ _ hab ↦ by omega) p).mpr (h p hp)⟩

private lemma sortable_swap_permLiftZero2_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    IsGenPopStackSortableWord 2 2
        (List.ofFn (Equiv.swap (0 : Fin (n + 2)) 1 * permLiftZero (permLiftZero τ))) ↔
      IsGenPopStackSortableWord 2 2 (List.ofFn τ) := by
  rw [avoids_pat210_iff_genPopStackTwoTwo, avoids_pat210_iff_genPopStackTwoTwo,
    avoids_pat210_ofFn_iff_val, avoids_pat210_ofFn_iff_val, ofFn_val_swap_permLiftZero2,
    avoids_pat210_one_zero_cons_iff (fun z hz ↦ by
      rcases List.mem_map.mp hz with ⟨x, _, rfl⟩; omega)]
  exact ⟨fun h p hp ↦
      (wordAvoids_map_iff_of_strictMonoOn (fun _ _ _ _ hab ↦ by omega) p).mp (h p hp),
    fun h p hp ↦
      (wordAvoids_map_iff_of_strictMonoOn (fun _ _ _ _ hab ↦ by omega) p).mpr (h p hp)⟩

private lemma perm_head_constraints_of_sortable {n : ℕ} {π : Equiv.Perm (Fin (n + 2))}
    (hsort : IsGenPopStackSortableWord 2 2 (List.ofFn π)) :
    π 0 = 0 ∨ (π 0 = 1 ∧ π 1 = 0) := by
  obtain ⟨h120, h201, h210⟩ := isGenPopStackSortableWord_two_two_iff_avoids.mp hsort
  have h01_lt : (0 : Fin (n + 2)) < 1 := Fin.lt_def.mpr (by simp)
  have h01_ne : (0 : Fin (n + 2)) ≠ 1 := h01_lt.ne
  have hget_ofFn : ∀ (r : ℕ) (hr : r < n + 2),
      (List.ofFn π)[r]'(by rw [List.length_ofFn]; exact hr) = π ⟨r, hr⟩ :=
    fun r hr ↦ List.getElem_ofFn _
  have hle1 : (π 0).1 ≤ 1 := by
    by_contra hgt
    let j := (π.symm 0).1
    let k := (π.symm 1).1
    have hj_lt : j < n + 2 := (π.symm 0).isLt
    have hk_lt : k < n + 2 := (π.symm 1).isLt
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun hz ↦ by
      have heq : π 0 = 0 := by
        simpa using (congrArg π (Fin.ext hz : π.symm 0 = 0)).symm
      rw [heq] at hgt; simp at hgt
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun hz ↦ by
      have heq : π 0 = 1 := by
        simpa using (congrArg π (Fin.ext hz : π.symm 1 = 0)).symm
      rw [heq] at hgt; simp at hgt
    have hjk_ne : j ≠ k := fun heq ↦ h01_ne (π.symm.injective (Fin.ext heq))
    have hval_j : (List.ofFn π)[j]'(by rw [List.length_ofFn]; exact hj_lt) = 0 := by
      rw [hget_ofFn j hj_lt, Fin.eta, Equiv.apply_symm_apply]
    have hval_k : (List.ofFn π)[k]'(by rw [List.length_ofFn]; exact hk_lt) = 1 := by
      rw [hget_ofFn k hk_lt, Fin.eta, Equiv.apply_symm_apply]
    have hval_0 : (List.ofFn π)[0]'(by rw [List.length_ofFn]; omega) = π 0 := by
      rw [hget_ofFn 0 (by omega)]; rfl
    rcases lt_or_gt_of_ne hjk_ne with hlt | hgt_jk
    · apply wordAvoids_201_iff.mp h201 0 j k hj0 hlt (by rw [List.length_ofFn]; exact hk_lt)
      rw [hval_0, hval_j, hval_k]
      exact ⟨h01_lt, Fin.lt_def.mpr (by simp; omega)⟩
    · apply wordAvoids_210_iff.mp h210 0 k j hk0 hgt_jk (by rw [List.length_ofFn]; exact hj_lt)
      rw [hval_0, hval_k, hval_j]
      exact ⟨h01_lt, Fin.lt_def.mpr (by simp; omega)⟩
  rcases (by omega : (π 0).1 = 0 ∨ (π 0).1 = 1) with h0 | h1
  · exact Or.inl (Fin.ext h0)
  · have hπ0 : π 0 = 1 := Fin.ext h1
    refine Or.inr ⟨hπ0, ?_⟩
    by_contra hne0
    have hne1 : π 1 ≠ 1 := fun heq ↦ h01_ne.symm (π.injective (heq.trans hπ0.symm))
    have hge2 : 2 ≤ (π 1).1 := by
      have h0' : (π 1).1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have h1' : (π 1).1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
      omega
    let k := (π.symm 0).1
    have hk_lt : k < n + 2 := (π.symm 0).isLt
    have hk_gt1 : 1 < k := by
      have hk0 : k ≠ 0 := fun hz ↦ by
        have heq : π 0 = 0 := by simpa using (congrArg π (Fin.ext hz : π.symm 0 = 0)).symm
        exact h01_ne.symm (hπ0.symm.trans heq)
      have hk1 : k ≠ 1 := fun hz ↦
        hne0 (by simpa using (congrArg π (Fin.ext hz : π.symm 0 = 1)).symm)
      omega
    apply wordAvoids_120_iff.mp h120 0 1 k (by omega) hk_gt1
      (by rw [List.length_ofFn]; exact hk_lt)
    have hv0 : (List.ofFn π)[0]'(by rw [List.length_ofFn]; omega) = 1 := by
      rw [hget_ofFn 0 (by omega)]; exact hπ0
    have hv1 : (List.ofFn π)[1]'(by rw [List.length_ofFn]; omega) = π 1 := by
      rw [hget_ofFn 1 (by omega)]; rfl
    have hvk : (List.ofFn π)[k]'(by rw [List.length_ofFn]; exact hk_lt) = 0 := by
      rw [hget_ofFn k hk_lt, Fin.eta, Equiv.apply_symm_apply]
    rw [hv0, hv1, hvk]
    exact ⟨h01_lt, Fin.lt_def.mpr (by simp; omega)⟩

/-- The number of permutations `π : Equiv.Perm (Fin n)` sortable by a `(2, 1)`-pop stack of
depth `2` equals the `(n + 1)`-st Fibonacci number `Nat.fib (n + 1)`. -/
theorem card_perm_genPopStackSortable_two_two_eq_fib (n : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      IsGenPopStackSortableWord 2 2 (List.ofFn π)).card = Nat.fib (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | ⟨_ | m⟩
    · decide
    · decide
    · let S := Finset.univ.filter fun π : Equiv.Perm (Fin (m + 2)) ↦
        IsGenPopStackSortableWord 2 2 (List.ofFn π)
      let S₁ := Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦
        IsGenPopStackSortableWord 2 2 (List.ofFn σ)
      let S₀ := Finset.univ.filter fun τ : Equiv.Perm (Fin m) ↦
        IsGenPopStackSortableWord 2 2 (List.ofFn τ)
      let f₁ : Equiv.Perm (Fin (m + 1)) ↪ Equiv.Perm (Fin (m + 2)) :=
        ⟨permLiftZero, permLiftZero_injective⟩
      let f₀ : Equiv.Perm (Fin m) ↪ Equiv.Perm (Fin (m + 2)) :=
        ⟨fun τ ↦ Equiv.swap 0 1 * permLiftZero (permLiftZero τ), fun τ₁ τ₂ h ↦
          permLiftZero_injective (permLiftZero_injective (mul_left_cancel h))⟩
      have hdisj : Disjoint (S₁.map f₁) (S₀.map f₀) := by
        rw [Finset.disjoint_left]
        intro π h1 h2
        rcases Finset.mem_map.mp h1 with ⟨σ, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨τ, _, heq⟩
        have h0 : (f₀ τ 0).1 = (f₁ σ 0).1 := congrArg (fun p ↦ (p 0).1) heq
        have hf1 : (f₁ σ 0).1 = 0 := rfl
        have hf0 : (f₀ τ 0).1 = 1 := by
          simp [f₀, Equiv.Perm.mul_apply, permLiftZero]
        omega
      have heq_S : S = S₁.map f₁ ∪ S₀.map f₀ := by
        ext π
        simp only [S, S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, Function.Embedding.coeFn_mk, f₁, f₀]
        constructor
        · intro hsort
          rcases perm_head_constraints_of_sortable hsort with h0 | ⟨h01, h10⟩
          · obtain ⟨σ, rfl⟩ := exists_permLiftZero_of_apply_zero h0
            exact Or.inl ⟨σ, (sortable_permLiftZero_iff σ).mp hsort, rfl⟩
          · let π' := Equiv.swap (0 : Fin (m + 2)) 1 * π
            have hπ'0 : π' 0 = 0 := by simp [π', h01]
            obtain ⟨σ, hσ⟩ := exists_permLiftZero_of_apply_zero hπ'0
            have hσ0 : σ 0 = 0 := by
              have h1 : permLiftZero σ (0 : Fin (m + 1)).succ = π' 1 := congrArg (· 1) hσ
              rw [permLiftZero_succ] at h1
              have hπ'1 : π' 1 = (0 : Fin (m + 1)).succ :=
                Fin.ext (by simp [π', Equiv.Perm.mul_apply, h10])
              exact Fin.succ_inj.mp (h1.trans hπ'1)
            obtain ⟨τ, rfl⟩ := exists_permLiftZero_of_apply_zero hσ0
            have hπ_eq : Equiv.swap (0 : Fin (m + 2)) 1 * permLiftZero (permLiftZero τ) = π := by
              rw [hσ]; ext i; simp [π']
            exact Or.inr ⟨τ, (sortable_swap_permLiftZero2_iff τ).mp (hπ_eq ▸ hsort), hπ_eq⟩
        · rintro (⟨σ, hσ, rfl⟩ | ⟨τ, hτ, rfl⟩)
          · exact (sortable_permLiftZero_iff σ).mpr hσ
          · exact (sortable_swap_permLiftZero2_iff τ).mpr hτ
      change S.card = Nat.fib (m + 3)
      rw [heq_S, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      have ih1 : S₁.card = Nat.fib (m + 2) := ih (m + 1) (by omega)
      have ih0 : S₀.card = Nat.fib (m + 1) := ih m (by omega)
      rw [ih1, ih0, add_comm, ← Nat.fib_add_two]

/-- Equivalently, the number of permutations in `Equiv.Perm (Fin n)` simultaneously avoiding
`231`, `312`, and `321` equals `Nat.fib (n + 1)`. -/
theorem card_perm_avoids_231_312_321_eq_fib (n : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      π.AvoidsPattern PatternPerm.perm231 ∧
        π.AvoidsPattern PatternPerm.perm312 ∧
        π.AvoidsPattern PatternPerm.perm321).card = Nat.fib (n + 1) := by
  rw [← card_perm_genPopStackSortable_two_two_eq_fib n]
  congr 1; ext π
  simp [perm_isGenPopStackSortableWord_two_two_iff]

/-! ### 3. Burstein's bivariate rational generating function for `k`-ary words -/

/-- Words of length `n` over `{0, ..., k - 1}` sortable by a `(2, 1)`-pop stack of depth `2`. -/
def genPopStackTwoTwoWords (n k : ℕ) : Finset (List ℕ) :=
  (List.wordsOn (Finset.range k) n).filter (IsGenPopStackSortableWord 2 2)

theorem genPopStackTwoTwoWords_def (n k : ℕ) :
    genPopStackTwoTwoWords n k =
      (List.wordsOn (Finset.range k) n).filter (IsGenPopStackSortableWord 2 2) := rfl

@[simp, grind =] theorem mem_genPopStackTwoTwoWords {n k : ℕ} {w : List ℕ} :
    w ∈ genPopStackTwoTwoWords n k ↔
      w.length = n ∧ (∀ x ∈ w, x < k) ∧ IsGenPopStackSortableWord 2 2 w := by
  simp only [genPopStackTwoTwoWords, Finset.mem_filter, List.mem_wordsOn, Finset.mem_range,
    and_assoc]

/-- Canonical pattern-avoidance expression for `genPopStackTwoTwoWords n k` as zero-occurrence
words over `Finset.range k` avoiding `{120, 201, 210}`. -/
theorem genPopStackTwoTwoWords_eq_exactOccSetWords (n k : ℕ) :
    genPopStackTwoTwoWords n k =
      List.exactOccSetWords ({[1, 2, 0], [2, 0, 1], [2, 1, 0]} : Finset (List ℕ)) 0
        (Finset.range k) n := by
  ext w
  simp only [genPopStackTwoTwoWords_def, Finset.mem_filter, List.mem_exactOccSetWords,
    List.patternSetOccCount_eq_zero_iff, ← forall_wordAvoids_iff_avoidsWordPatternSet,
    isGenPopStackSortableWord_two_two_iff_avoids, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]

/-- Over the 1-based alphabet `{1, ..., k}` (`Finset.Icc 1 k`), the number of length-`n` words
avoiding `{120, 201, 210}` equals `(genPopStackTwoTwoWords n k).card`. -/
theorem card_exactOccSetWords_Icc_eq_card_genPopStackTwoTwoWords (n k : ℕ) :
    (List.exactOccSetWords ({[1, 2, 0], [2, 0, 1], [2, 1, 0]} : Finset (List ℕ)) 0
        (Finset.Icc 1 k) n).card =
      (genPopStackTwoTwoWords n k).card := by
  rw [genPopStackTwoTwoWords_eq_exactOccSetWords]
  refine List.card_exactOccSetWords_eq_of_card_eq _ 0 ?_ n
  rw [Nat.card_Icc, Finset.card_range]
  omega

private lemma card_genPopStackTwoTwoWords_zero_left (k : ℕ) :
    (genPopStackTwoTwoWords 0 k).card = 1 := by
  have heq : genPopStackTwoTwoWords 0 k = {[]} := by
    ext w
    simp only [mem_genPopStackTwoTwoWords, List.length_eq_zero_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h], ?_⟩⟩
    subst h
    rw [isGenPopStackSortableWord_two_two_iff_avoids]
    exact ⟨wordAvoids_of_length_lt (by decide), wordAvoids_of_length_lt (by decide),
      wordAvoids_of_length_lt (by decide)⟩
  rw [heq, Finset.card_singleton]

private lemma card_genPopStackTwoTwoWords_zero_right (n : ℕ) :
    (genPopStackTwoTwoWords (n + 1) 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  obtain ⟨hlen, hlt, _⟩ := mem_genPopStackTwoTwoWords.mp hw
  cases w with
  | nil => simp at hlen
  | cons a _ => exact Nat.not_lt_zero a (hlt a List.mem_cons_self)

private lemma card_genPopStackTwoTwoWords_one_right (n : ℕ) :
    (genPopStackTwoTwoWords n 1).card = 1 := by
  have heq : genPopStackTwoTwoWords n 1 = {List.replicate n 0} := by
    ext w
    simp only [mem_genPopStackTwoTwoWords, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, hlt, _⟩
      refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
      have := hlt w[i] (List.getElem_mem hi); simp; omega
    · rintro rfl
      refine ⟨by simp, fun x hx ↦ by rw [(List.mem_replicate.mp hx).2]; decide, ?_⟩
      rw [avoids_pat210_iff_genPopStackTwoTwo]
      exact gtA_avoids_pat210 n
  rw [heq, Finset.card_singleton]

private lemma split_last_zero {w : List ℕ} (h0 : 0 ∈ w) :
    ∃ p s : List ℕ, w = p ++ 0 :: s ∧ 0 ∉ s := by
  induction w with
  | nil => simp at h0
  | cons x u ih =>
    by_cases hu0 : 0 ∈ u
    · obtain ⟨p, s, rfl, hs⟩ := ih hu0
      exact ⟨x :: p, s, rfl, hs⟩
    · rcases List.mem_cons.mp h0 with rfl | h
      · exact ⟨[], u, rfl, hu0⟩
      · exact absurd h hu0

private lemma split_last_zero_unique {p₁ s₁ p₂ s₂ : List ℕ}
    (hs₁ : 0 ∉ s₁) (hs₂ : 0 ∉ s₂) (heq : p₁ ++ 0 :: s₁ = p₂ ++ 0 :: s₂) :
    p₁ = p₂ ∧ s₁ = s₂ := by
  have hlen : p₁.length = p₂.length := by
    by_contra hne
    have hcons_pos : ∀ (s : List ℕ) {t : ℕ} (ht1 : 1 ≤ t) (ht : t < (0 :: s).length),
        (0 :: s)[t] = s[t - 1]'(by simp at ht; omega) := by
      intro s t ht1 ht; rcases t with _ | k <;> [omega; simp]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget2 : (p₁ ++ 0 :: s₁)[p₂.length]'(by
          have := congrArg List.length heq; simp at this ⊢; omega) = 0 := by
        have hq := congrArg (·[p₂.length]?) heq
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hq
        simp only [List.getElem?_cons_zero] at hq
        rw [List.getElem?_eq_getElem (by
          have := congrArg List.length heq; simp at this ⊢; omega)] at hq
        exact Option.some.inj hq
      rw [List.getElem_append_right (by omega), hcons_pos s₁ (by omega)] at hget2
      exact hs₁ (hget2 ▸ List.getElem_mem _)
    · have hget1 : (p₂ ++ 0 :: s₂)[p₁.length]'(by
          have := congrArg List.length heq; simp at this ⊢; omega) = 0 := by
        have hq := congrArg (·[p₁.length]?) heq.symm
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hq
        simp only [List.getElem?_cons_zero] at hq
        rw [List.getElem?_eq_getElem (by
          have := congrArg List.length heq; simp at this ⊢; omega)] at hq
        exact Option.some.inj hq
      rw [List.getElem_append_right (by omega), hcons_pos s₂ (by omega)] at hget1
      exact hs₂ (hget1 ▸ List.getElem_mem _)
  obtain ⟨hp, hcons⟩ := List.append_inj heq hlen
  exact ⟨hp, (List.cons.inj hcons).2⟩

private lemma avoids_pat210_split_zero_iff {p s : List ℕ} (hs0 : ∀ z ∈ s, 1 ≤ z) :
    (∀ q ∈ pat210, WordAvoids (p ++ 0 :: s) q) ↔
      (∀ q ∈ pat210, WordAvoids s q) ∧
        ((∀ x ∈ p, x = 0) ∨ ∃ a : ℕ, 1 ≤ a ∧ (∀ x ∈ p, x = 0 ∨ x = a) ∧ (∀ z ∈ s, a ≤ z)) := by
  constructor
  · intro hav
    have hs_av : ∀ q ∈ pat210, WordAvoids s q := fun q hq ↦
      (hav q hq).sublist ((List.sublist_cons_self 0 s).trans (List.sublist_append_right p _))
    refine ⟨hs_av, ?_⟩
    by_cases hall0 : ∀ x ∈ p, x = 0
    · exact Or.inl hall0
    · push Not at hall0
      rcases hall0 with ⟨a, ha_mem, ha_ne⟩
      refine Or.inr ⟨a, Nat.pos_of_ne_zero ha_ne, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
      · by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right
          by_contra hxa
          obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha_mem
          obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
          have hw_len : (p ++ 0 :: s).length = p.length + 1 + s.length := by simp; omega
          have hget_p : ∀ r (hr : r < p.length),
              (p ++ 0 :: s)[r]'(by simp; omega) = p[r] := fun r hr ↦
            List.getElem_append_left hr
          have hget_0 : (p ++ 0 :: s)[p.length]'(by simp) = 0 := by simp
          rcases lt_trichotomy ix ia with hlt | rfl | hgt
          · rcases lt_or_gt_of_ne hxa with hval | hval
            · apply wordAvoids_120_iff.mp (hav [1, 2, 0] (by simp)) ix ia p.length
                hlt hia (by simp)
              rw [hget_p ix hix, hget_p ia hia, hget_0]
              exact ⟨Nat.pos_of_ne_zero hx0, hval⟩
            · apply wordAvoids_210_iff.mp (hav [2, 1, 0] (by simp)) ix ia p.length
                hlt hia (by simp)
              rw [hget_p ix hix, hget_p ia hia, hget_0]
              exact ⟨Nat.pos_of_ne_zero ha_ne, hval⟩
          · exact hxa rfl
          · rcases lt_or_gt_of_ne hxa with hval | hval
            · apply wordAvoids_210_iff.mp (hav [2, 1, 0] (by simp)) ia ix p.length
                hgt hix (by simp)
              rw [hget_p ia hia, hget_p ix hix, hget_0]
              exact ⟨Nat.pos_of_ne_zero hx0, hval⟩
            · apply wordAvoids_120_iff.mp (hav [1, 2, 0] (by simp)) ia ix p.length
                hgt hix (by simp)
              rw [hget_p ia hia, hget_p ix hix, hget_0]
              exact ⟨Nat.pos_of_ne_zero ha_ne, hval⟩
      · by_contra hlt_za
        obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha_mem
        obtain ⟨iz, hiz, rfl⟩ := List.mem_iff_getElem.mp hz
        have hz_pos : 1 ≤ s[iz] := hs0 s[iz] (List.getElem_mem hiz)
        apply wordAvoids_201_iff.mp (hav [2, 0, 1] (by simp)) ia p.length (p.length + 1 + iz)
          hia (by omega) (by simp; omega)
        have h1 : (p ++ 0 :: s)[ia]'(by simp; omega) = p[ia] := List.getElem_append_left hia
        have h2 : (p ++ 0 :: s)[p.length]'(by simp) = 0 := by simp
        have h3 : (p ++ 0 :: s)[p.length + 1 + iz]'(by simp; omega) = s[iz] := by
          rw [List.getElem_append_right (by omega)]
          simp [show p.length + 1 + iz - p.length = iz + 1 by omega]
        rw [h1, h2, h3]; exact ⟨by omega, by omega⟩
  · rintro ⟨hs_av, hall0 | ⟨a, ha1, hp_0a, hs_ge⟩⟩
    · have hp_rep : p = List.replicate p.length 0 :=
        List.ext_getElem (by simp) fun i hi _ ↦ by
          rw [List.getElem_replicate]; exact hall0 p[i] (List.getElem_mem hi)
      rw [hp_rep]
      have h0s : ∀ q ∈ pat210, WordAvoids (0 :: s) q := avoids_pat210_cons_zero_iff.mpr hs_av
      clear hp_rep hall0
      generalize p.length = m
      induction m with
      | zero => simpa using h0s
      | succ m ih =>
        intro q hq
        rw [List.replicate_succ, List.cons_append]
        exact (avoids_pat210_cons_zero_iff.mpr ih) q hq
    · intro q hq ⟨f, hf, hord⟩
      obtain ⟨hlen, h20, h01_ne, h12_ne, h02_ne⟩ := pat210_three_distinct hq
      have hw_left : ∀ idx (hidx : idx < p.length + 1),
          (p ++ 0 :: s)[idx]'(by simp; omega) = 0 ∨
            (p ++ 0 :: s)[idx]'(by simp; omega) = a := by
        intro idx hidx
        by_cases hlt : idx < p.length
        · have hget : (p ++ 0 :: s)[idx]'(by simp; omega) = p[idx] :=
            List.getElem_append_left hlt
          rw [hget]; exact hp_0a p[idx] (List.getElem_mem hlt)
        · have heq : idx = p.length := by omega
          left; subst heq; simp
      have hw_right : ∀ idx (hidx : p.length + 1 ≤ idx) (hlt : idx < (p ++ 0 :: s).length),
          a ≤ (p ++ 0 :: s)[idx] := by
        intro idx hidx hlt
        have hs_idx : idx - (p.length + 1) < s.length := by simp at hlt; omega
        have hget : (p ++ 0 :: s)[idx] = s[idx - (p.length + 1)] := by
          rw [List.getElem_append_right (by omega)]
          simp [show idx - p.length = (idx - (p.length + 1)) + 1 by omega]
        rw [hget]; exact hs_ge _ (List.getElem_mem hs_idx)
      have hf01 := Fin.lt_def.mp (hf (by simp : (⟨0, by omega⟩ : Fin q.length) < ⟨1, by omega⟩))
      have hf12 := Fin.lt_def.mp (hf (by simp : (⟨1, by omega⟩ : Fin q.length) < ⟨2, by omega⟩))
      have hne_val : ∀ (u v : Fin q.length), q[u.1] ≠ q[v.1] →
          (p ++ 0 :: s)[(f u).1] ≠ (p ++ 0 :: s)[(f v).1] := by
        intro u v huv heq
        rcases lt_or_gt_of_ne huv with hlt | hlt
        · have := (hord u v).mpr hlt; omega
        · have := (hord v u).mpr hlt; omega
      have hf2_right : p.length + 1 ≤ (f ⟨2, by omega⟩).1 := by
        by_contra hlt
        push Not at hlt
        have v0 := hw_left (f ⟨0, by omega⟩).1 (by omega)
        have v1 := hw_left (f ⟨1, by omega⟩).1 (by omega)
        have v2 := hw_left (f ⟨2, by omega⟩).1 hlt
        have d01 := hne_val ⟨0, by omega⟩ ⟨1, by omega⟩ h01_ne
        have d12 := hne_val ⟨1, by omega⟩ ⟨2, by omega⟩ h12_ne
        have d02 := hne_val ⟨0, by omega⟩ ⟨2, by omega⟩ h02_ne
        rcases v0 with h0 | h0 <;> rcases v1 with h1 | h1 <;> rcases v2 with h2 | h2 <;> omega
      have hz_ge_a : a ≤ (p ++ 0 :: s)[(f ⟨2, by omega⟩).1] :=
        hw_right _ hf2_right (f ⟨2, by omega⟩).isLt
      have hlt20 := (hord ⟨2, by omega⟩ ⟨0, by omega⟩).mpr h20
      have hf0_right : p.length + 1 ≤ (f ⟨0, by omega⟩).1 := by
        by_contra hlt
        push Not at hlt
        rcases hw_left (f ⟨0, by omega⟩).1 hlt with h0 | h0 <;> omega
      have hall_right : ∀ r : Fin q.length, p.length + 1 ≤ (f r).1 := fun r ↦ by
        have := Fin.le_def.mp (hf.monotone (Fin.le_def.mpr (Nat.zero_le r.1) :
          (⟨0, by omega⟩ : Fin q.length) ≤ r))
        omega
      have hsub_s : ∀ r : Fin q.length, (f r).1 - (p.length + 1) < s.length := fun r ↦ by
        have hlt_r := (f r).isLt; have hr_ge := hall_right r; simp at hlt_r; omega
      apply hs_av q hq
      refine ⟨fun r ↦ ⟨(f r).1 - (p.length + 1), hsub_s r⟩,
        fun u v huv ↦ by
          have := Fin.lt_def.mp (hf huv); have := hall_right u; have := hall_right v
          simp only [Fin.lt_def]; omega,
        fun u v ↦ ?_⟩
      have hget_s : ∀ r : Fin q.length,
          (p ++ 0 :: s)[(f r).1] = s[(f r).1 - (p.length + 1)]'(hsub_s r) := fun r ↦ by
        have hr_ge := hall_right r
        rw [List.getElem_append_right (by omega)]
        simp [show (f r).1 - p.length = ((f r).1 - (p.length + 1)) + 1 by omega]
      rw [← hget_s u, ← hget_s v]; exact hord u v

private def wordOfSupport (m a : ℕ) (S : Finset ℕ) : List ℕ :=
  List.ofFn fun i : Fin m ↦ if i.1 ∈ S then a else 0

private lemma wordOfSupport_inj {m a : ℕ} (ha : 1 ≤ a) {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ Finset.range m) (hS₂ : S₂ ⊆ Finset.range m)
    (heq : wordOfSupport m a S₁ = wordOfSupport m a S₂) : S₁ = S₂ := by
  ext i
  by_cases hi : i < m
  · have hg : (wordOfSupport m a S₁)[i]'(by simp [wordOfSupport, hi]) =
        (wordOfSupport m a S₂)[i]'(by simp [wordOfSupport, hi]) := by
      have hq := congrArg (·[i]?) heq
      rwa [List.getElem?_eq_getElem (by simp [wordOfSupport, hi]),
        List.getElem?_eq_getElem (by simp [wordOfSupport, hi]), Option.some.injEq] at hq
    simp only [wordOfSupport, List.getElem_ofFn] at hg
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂ <;> simp_all
    omega
  · exact ⟨fun h ↦ absurd (Finset.mem_range.mp (hS₁ h)) hi,
      fun h ↦ absurd (Finset.mem_range.mp (hS₂ h)) hi⟩

private def nonZeroBinaryWords (m a : ℕ) : Finset (List ℕ) :=
  ((Finset.range m).powerset.erase ∅).image (wordOfSupport m a)

private lemma card_nonZeroBinaryWords (m : ℕ) {a : ℕ} (ha : 1 ≤ a) :
    (nonZeroBinaryWords m a).card = 2 ^ m - 1 := by
  rw [nonZeroBinaryWords, Finset.card_image_of_injOn]
  · rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_powerset, Finset.card_range]
  · intro S₁ h₁ S₂ h₂ heq
    exact wordOfSupport_inj ha
      (Finset.mem_powerset.mp (Finset.mem_of_mem_erase h₁))
      (Finset.mem_powerset.mp (Finset.mem_of_mem_erase h₂)) heq

private lemma mem_nonZeroBinaryWords_iff {m a : ℕ} {p : List ℕ} :
    p ∈ nonZeroBinaryWords m a ↔
      p.length = m ∧ (∀ x ∈ p, x = 0 ∨ x = a) ∧ a ∈ p := by
  simp only [nonZeroBinaryWords, Finset.mem_image, Finset.mem_erase, Finset.mem_powerset]
  constructor
  · rintro ⟨S, ⟨hne, hsub⟩, rfl⟩
    refine ⟨by simp [wordOfSupport], fun x hx ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      simp only [wordOfSupport, List.getElem_ofFn]
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    · obtain ⟨i, hiS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have him : i < m := Finset.mem_range.mp (hsub hiS)
      have hget : (wordOfSupport m a S)[i]'(by simp [wordOfSupport, him]) = a := by
        simp [wordOfSupport, hiS]
      have hmem : (wordOfSupport m a S)[i]'(by simp [wordOfSupport, him]) ∈
          wordOfSupport m a S := List.getElem_mem _
      rwa [hget] at hmem
  · rintro ⟨hlen, h0a, ha_mem⟩
    let S := (Finset.range m).filter fun i ↦ p[i]? = some a
    have hne : S ≠ ∅ := by
      rw [← Finset.nonempty_iff_ne_empty]
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ha_mem
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        (List.getElem?_eq_getElem hi).trans (congrArg some heq)⟩⟩
    refine ⟨S, ⟨hne, fun i hi ↦ (Finset.mem_filter.mp hi).1⟩, ?_⟩
    refine List.ext_getElem (by simp [wordOfSupport, hlen]) fun i hi₁ hi₂ ↦ ?_
    simp only [wordOfSupport, List.getElem_ofFn, S, Finset.mem_filter, Finset.mem_range,
      show i < m by omega, true_and, List.getElem?_eq_getElem hi₂, Option.some.injEq]
    rcases h0a p[i] (List.getElem_mem hi₂) with h0 | ha'
    · rw [h0]; split_ifs with h <;> [exact h.symm; rfl]
    · simp [ha']

private def shiftWords (n d b : ℕ) : Finset (List ℕ) :=
  (genPopStackTwoTwoWords n d).image (fun u : List ℕ ↦ u.map (· + b))

private lemma card_shiftWords (n d b : ℕ) :
    (shiftWords n d b).card = (genPopStackTwoTwoWords n d).card :=
  Finset.card_image_of_injective _ fun u₁ u₂ h ↦
    List.map_injective_iff.mpr (fun _ _ heq ↦ by omega) h

private lemma mem_shiftWords {n d b : ℕ} {s : List ℕ} :
    s ∈ shiftWords n d b ↔
      s.length = n ∧ (∀ z ∈ s, b ≤ z ∧ z < d + b) ∧ IsGenPopStackSortableWord 2 2 s := by
  simp only [shiftWords, Finset.mem_image, mem_genPopStackTwoTwoWords]
  constructor
  · rintro ⟨u, ⟨hlen, hlt, hsort⟩, rfl⟩
    refine ⟨by simp [hlen], fun z hz ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact ⟨by omega, by have := hlt x hx; omega⟩
    · rw [avoids_pat210_iff_genPopStackTwoTwo] at hsort ⊢
      exact fun q hq ↦
        (wordAvoids_map_iff_of_strictMonoOn (fun _ _ _ _ hab ↦ by omega) q).mpr (hsort q hq)
  · rintro ⟨hlen, hbnd, hsort⟩
    refine ⟨s.map (· - b), ⟨by simp [hlen], fun x hx ↦ ?_, ?_⟩, ?_⟩
    · rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      have := hbnd z hz; omega
    · rw [avoids_pat210_iff_genPopStackTwoTwo] at hsort ⊢
      intro q hq
      have hmap_back : (s.map (· - b)).map (· + b) = s :=
        List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by
          simp only [List.getElem_map]
          have := (hbnd s[i] (List.getElem_mem hi₂)).1; omega
      have hsort' : WordAvoids ((s.map (· - b)).map (· + b)) q := by
        rw [hmap_back]; exact hsort q hq
      exact (wordAvoids_map_iff_of_strictMonoOn (g := (· + b))
        (fun _ _ _ _ hab ↦ by omega) q).mp hsort'
    · refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map]
      have := (hbnd s[i] (List.getElem_mem hi₂)).1; omega

private lemma card_genPopStackTwoTwoWords_succ_right (n k : ℕ) :
    (genPopStackTwoTwoWords n (k + 1)).card =
      (genPopStackTwoTwoWords n k).card +
        (∑ m ∈ Finset.range n, (genPopStackTwoTwoWords (n - 1 - m) k).card) +
        (∑ m ∈ Finset.range n, (2 ^ m - 1) *
          ∑ j ∈ Finset.Icc 1 k, (genPopStackTwoTwoWords (n - 1 - m) j).card) := by
  let W_no0 := shiftWords n k 1
  let W_all0 := (Finset.range n).biUnion fun m ↦
    (shiftWords (n - 1 - m) k 1).image (fun s ↦ List.replicate m 0 ++ 0 :: s)
  let W_pos := (Finset.range n).biUnion fun m ↦
    (Finset.Icc 1 k).biUnion fun a ↦
      ((nonZeroBinaryWords m a) ×ˢ (shiftWords (n - 1 - m) (k + 1 - a) a)).image
        (fun ps ↦ ps.1 ++ 0 :: ps.2)
  have hmem_no0 : ∀ w, w ∈ W_no0 ↔ w ∈ genPopStackTwoTwoWords n (k + 1) ∧ 0 ∉ w := by
    intro w
    rw [mem_shiftWords, mem_genPopStackTwoTwoWords]
    refine ⟨fun ⟨hl, hb, hs⟩ ↦ ⟨⟨hl, fun x hx ↦ (hb x hx).2, hs⟩,
        fun h0 ↦ by have := (hb 0 h0).1; omega⟩,
      fun ⟨⟨hl, hb, hs⟩, h0⟩ ↦ ⟨hl, fun x hx ↦ ⟨Nat.pos_of_ne_zero fun hz ↦ h0 (hz ▸ hx), hb x hx⟩,
        hs⟩⟩
  have hmem_all0 : ∀ w, w ∈ W_all0 ↔
      w ∈ genPopStackTwoTwoWords n (k + 1) ∧
        ∃ p s, w = p ++ 0 :: s ∧ 0 ∉ s ∧ ∀ x ∈ p, x = 0 := by
    intro w
    simp only [W_all0, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨m, hm, s, hs_mem, rfl⟩
      obtain ⟨hs_len, hs_bnd, hs_sort⟩ := mem_shiftWords.mp hs_mem
      refine ⟨mem_genPopStackTwoTwoWords.mpr ⟨by simp [hs_len]; omega, fun x hx ↦ ?_, ?_⟩,
        List.replicate m 0, s, rfl, fun h0 ↦ by have := (hs_bnd 0 h0).1; omega,
        fun x hx ↦ (List.mem_replicate.mp hx).2⟩
      · rcases List.mem_append.mp hx with h1 | h2
        · rw [(List.mem_replicate.mp h1).2]; omega
        · rcases List.mem_cons.mp h2 with rfl | h3
          · omega
          · exact (hs_bnd x h3).2
      · rw [avoids_pat210_iff_genPopStackTwoTwo] at hs_sort ⊢
        exact (avoids_pat210_split_zero_iff (fun z hz ↦ (hs_bnd z hz).1)).mpr
          ⟨hs_sort, Or.inl fun x hx ↦ (List.mem_replicate.mp hx).2⟩
    · rintro ⟨hw_mem, p, s, rfl, hs0, hp0⟩
      obtain ⟨hlen, hbnd, hsort⟩ := mem_genPopStackTwoTwoWords.mp hw_mem
      have hm_lt : p.length < n := by simp at hlen; omega
      have hp_eq : p = List.replicate p.length 0 :=
        List.ext_getElem (by simp) fun i hi _ ↦ by
          rw [List.getElem_replicate]; exact hp0 p[i] (List.getElem_mem hi)
      refine ⟨p.length, hm_lt, s, mem_shiftWords.mpr ⟨by simp at hlen; omega,
        fun z hz ↦ ⟨Nat.pos_of_ne_zero fun h ↦ hs0 (h ▸ hz),
          hbnd z (List.mem_append_right _ (List.mem_cons_of_mem 0 hz))⟩, ?_⟩,
        by rw [← hp_eq]⟩
      rw [avoids_pat210_iff_genPopStackTwoTwo] at hsort ⊢
      exact fun q hq ↦ (hsort q hq).sublist
        ((List.sublist_cons_self 0 s).trans (List.sublist_append_right p _))
  have hmem_pos : ∀ w, w ∈ W_pos ↔
      w ∈ genPopStackTwoTwoWords n (k + 1) ∧
        ∃ p s, w = p ++ 0 :: s ∧ 0 ∉ s ∧ ∃ x ∈ p, x ≠ 0 := by
    intro w
    simp only [W_pos, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc, Finset.mem_image,
      Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨m, hm, a, ⟨ha1, hak⟩, p, s, ⟨hp_mem, hs_mem⟩, rfl⟩
      obtain ⟨hp_len, hp_0a, ha_in_p⟩ := mem_nonZeroBinaryWords_iff.mp hp_mem
      obtain ⟨hs_len, hs_bnd, hs_sort⟩ := mem_shiftWords.mp hs_mem
      have hs0 : 0 ∉ s := fun h0 ↦ by have := (hs_bnd 0 h0).1; omega
      refine ⟨mem_genPopStackTwoTwoWords.mpr ⟨by simp [hp_len, hs_len]; omega, fun x hx ↦ ?_, ?_⟩,
        p, s, rfl, hs0, a, ha_in_p, by omega⟩
      · rcases List.mem_append.mp hx with h1 | h2
        · rcases hp_0a x h1 with rfl | rfl <;> omega
        · rcases List.mem_cons.mp h2 with rfl | h3
          · omega
          · have := (hs_bnd x h3).2; omega
      · rw [avoids_pat210_iff_genPopStackTwoTwo] at hs_sort ⊢
        exact (avoids_pat210_split_zero_iff (fun z hz ↦ by have := (hs_bnd z hz).1; omega)).mpr
          ⟨hs_sort, Or.inr ⟨a, ha1, hp_0a, fun z hz ↦ (hs_bnd z hz).1⟩⟩
    · rintro ⟨hw_mem, p, s, rfl, hs0, x₀, hx₀_mem, hx₀_ne⟩
      obtain ⟨hlen, hbnd, hsort⟩ := mem_genPopStackTwoTwoWords.mp hw_mem
      have hs_pos : ∀ z ∈ s, 1 ≤ z := fun z hz ↦ Nat.pos_of_ne_zero fun h ↦ hs0 (h ▸ hz)
      rw [avoids_pat210_iff_genPopStackTwoTwo] at hsort
      obtain ⟨hs_av, hcases⟩ := (avoids_pat210_split_zero_iff hs_pos).mp hsort
      rcases hcases with hall0 | ⟨a, ha1, hp_0a, hs_ge⟩
      · exact absurd (hall0 x₀ hx₀_mem) hx₀_ne
      · have ha_in_p : a ∈ p := by
          rcases hp_0a x₀ hx₀_mem with h0 | rfl
          · exact absurd h0 hx₀_ne
          · exact hx₀_mem
        have hak : a ≤ k := by
          have := hbnd a (List.mem_append_left _ ha_in_p); omega
        refine ⟨p.length, by simp at hlen; omega, a, ⟨ha1, hak⟩, p, s,
          ⟨mem_nonZeroBinaryWords_iff.mpr ⟨rfl, hp_0a, ha_in_p⟩,
           mem_shiftWords.mpr ⟨by simp at hlen; omega,
             fun z hz ↦ ⟨hs_ge z hz, by
               have := hbnd z (List.mem_append_right _ (List.mem_cons_of_mem 0 hz)); omega⟩,
             avoids_pat210_iff_genPopStackTwoTwo.mpr hs_av⟩⟩, rfl⟩
  have hpart : genPopStackTwoTwoWords n (k + 1) = W_no0 ∪ W_all0 ∪ W_pos := by
    ext w; simp only [Finset.mem_union, hmem_no0, hmem_all0, hmem_pos]
    constructor
    · intro hw
      by_cases h0 : 0 ∈ w
      · obtain ⟨p, s, rfl, hs0⟩ := split_last_zero h0
        by_cases hall0 : ∀ x ∈ p, x = 0
        · exact Or.inl (Or.inr ⟨hw, p, s, rfl, hs0, hall0⟩)
        · push Not at hall0
          rcases hall0 with ⟨x, hx, hne⟩
          exact Or.inr ⟨hw, p, s, rfl, hs0, x, hx, hne⟩
      · exact Or.inl (Or.inl ⟨hw, h0⟩)
    · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
  have hdisj12 : Disjoint W_no0 W_all0 := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
    obtain ⟨_, hno0⟩ := (hmem_no0 w).mp h1
    obtain ⟨_, p, s, rfl, _, _⟩ := (hmem_all0 w).mp h2
    exact hno0 (List.mem_append_right p List.mem_cons_self)
  have hdisj12_3 : Disjoint (W_no0 ∪ W_all0) W_pos := Finset.disjoint_left.mpr fun w h12 h3 ↦ by
    obtain ⟨_, p₂, s₂, rfl, hs₂, x, hx, hne⟩ := (hmem_pos w).mp h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact ((hmem_no0 _).mp h1).2 (List.mem_append_right p₂ List.mem_cons_self)
    · obtain ⟨_, p₁, s₁, heq, hs₁, hall0⟩ := (hmem_all0 _).mp h2
      obtain ⟨rfl, _⟩ := split_last_zero_unique hs₂ hs₁ heq
      exact hne (hall0 x hx)
  have hc1 : W_no0.card = (genPopStackTwoTwoWords n k).card := card_shiftWords n k 1
  have hc2 : W_all0.card = ∑ m ∈ Finset.range n, (genPopStackTwoTwoWords (n - 1 - m) k).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.card_image_of_injective _ fun s₁ s₂ h ↦
        (List.cons.inj (List.append_cancel_left h)).2, card_shiftWords]
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_image] at hw₁ hw₂
      rcases hw₁ with ⟨s₁, hs₁, rfl⟩
      rcases hw₂ with ⟨s₂, hs₂, heq⟩
      have hs₁0 : 0 ∉ s₁ := fun h0 ↦ by
        have := ((mem_shiftWords.mp hs₁).2.1 0 h0).1; omega
      have hs₂0 : 0 ∉ s₂ := fun h0 ↦ by
        have := ((mem_shiftWords.mp hs₂).2.1 0 h0).1; omega
      obtain ⟨hp, _⟩ := split_last_zero_unique hs₂0 hs₁0 heq
      have := congrArg List.length hp; simp at this; exact hne this.symm
  have hc3 : W_pos.card = ∑ m ∈ Finset.range n, (2 ^ m - 1) *
      ∑ j ∈ Finset.Icc 1 k, (genPopStackTwoTwoWords (n - 1 - m) j).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.card_biUnion]
      · have hsum_a : ∑ a ∈ Finset.Icc 1 k,
            (((nonZeroBinaryWords m a) ×ˢ
              (shiftWords (n - 1 - m) (k + 1 - a) a)).image
              (fun ps ↦ ps.1 ++ 0 :: ps.2)).card =
            ∑ a ∈ Finset.Icc 1 k,
              (2 ^ m - 1) * (genPopStackTwoTwoWords (n - 1 - m) (k + 1 - a)).card := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha1 := (Finset.mem_Icc.mp ha).1
          rw [Finset.card_image_of_injOn]
          · rw [Finset.card_product, card_nonZeroBinaryWords m ha1, card_shiftWords]
          · rintro ⟨p₁, s₁⟩ h₁ ⟨p₂, s₂⟩ h₂ heq
            simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
            have hs₁0 : 0 ∉ s₁ := fun h0 ↦ by
              have := ((mem_shiftWords.mp h₁.2).2.1 0 h0).1; omega
            have hs₂0 : 0 ∉ s₂ := fun h0 ↦ by
              have := ((mem_shiftWords.mp h₂.2).2.1 0 h0).1; omega
            obtain ⟨rfl, rfl⟩ := split_last_zero_unique hs₁0 hs₂0 heq; rfl
        rw [hsum_a, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_nbij' (fun a ↦ k + 1 - a) (fun j ↦ k + 1 - j)
          (fun a ha ↦ by rw [Finset.mem_Icc] at ha ⊢; omega)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
          (fun a ha ↦ by rw [Finset.mem_Icc] at ha; omega)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega)
          (fun _ _ ↦ rfl)
      · intro a₁ ha₁ a₂ ha₂ hne
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at hw₁ hw₂
        rcases hw₁ with ⟨p₁, s₁, ⟨hp₁, hs₁⟩, rfl⟩
        rcases hw₂ with ⟨p₂, s₂, ⟨hp₂, hs₂⟩, heq⟩
        have hs₁0 : 0 ∉ s₁ := fun h0 ↦ by
          have := ((mem_shiftWords.mp hs₁).2.1 0 h0).1; omega
        have hs₂0 : 0 ∉ s₂ := fun h0 ↦ by
          have := ((mem_shiftWords.mp hs₂).2.1 0 h0).1; omega
        obtain ⟨rfl, _⟩ := split_last_zero_unique hs₂0 hs₁0 heq
        obtain ⟨_, hp₁_0a, ha₁_in⟩ := mem_nonZeroBinaryWords_iff.mp hp₁
        obtain ⟨_, hp₂_0a, _⟩ := mem_nonZeroBinaryWords_iff.mp hp₂
        rcases hp₂_0a a₁ ha₁_in with h0 | heq_a
        · omega
        · exact hne heq_a
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_product,
        Prod.exists] at hw₁ hw₂
      rcases hw₁ with ⟨a₁, _, p₁, s₁, ⟨hp₁, hs₁⟩, rfl⟩
      rcases hw₂ with ⟨a₂, _, p₂, s₂, ⟨hp₂, hs₂⟩, heq⟩
      have hs₁0 : 0 ∉ s₁ := fun h0 ↦ by
        have := ((mem_shiftWords.mp hs₁).2.1 0 h0).1; omega
      have hs₂0 : 0 ∉ s₂ := fun h0 ↦ by
        have := ((mem_shiftWords.mp hs₂).2.1 0 h0).1; omega
      obtain ⟨rfl, _⟩ := split_last_zero_unique hs₂0 hs₁0 heq
      have hl₁ := (mem_nonZeroBinaryWords_iff.mp hp₁).1
      have hl₂ := (mem_nonZeroBinaryWords_iff.mp hp₂).1
      exact hne (hl₁.symm.trans hl₂)
  rw [hpart, Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
    hc1, hc2, hc3]

/-- Generating function `f_k(x) = ∑_{n ≥ 0} |genPopStackTwoTwoWords n k| x^n` in `ℚ⟦x⟧` for a fixed
alphabet size `k`. -/
noncomputable def bursteinRowGF (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ((genPopStackTwoTwoWords n k).card : ℚ)

theorem bursteinRowGF_def (k : ℕ) :
    bursteinRowGF k = PowerSeries.mk fun n ↦ ((genPopStackTwoTwoWords n k).card : ℚ) := rfl

@[simp, grind =] theorem coeff_bursteinRowGF (n k : ℕ) :
    PowerSeries.coeff n (bursteinRowGF k) = ((genPopStackTwoTwoWords n k).card : ℚ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =] theorem constantCoeff_bursteinRowGF (k : ℕ) :
    PowerSeries.constantCoeff (bursteinRowGF k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bursteinRowGF,
    card_genPopStackTwoTwoWords_zero_left]
  simp

theorem bursteinRowGF_zero : bursteinRowGF 0 = 1 := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [card_genPopStackTwoTwoWords_zero_left]
  | succ n => simp [card_genPopStackTwoTwoWords_zero_right]

private lemma coeff_mul_range_ps {R : Type*} [Semiring R] (n : ℕ) (f g : PowerSeries R) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]; rfl

private lemma bursteinRowGF_step (k : ℕ) :
    (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * bursteinRowGF (k + 1) =
      (1 - 2 * PowerSeries.X) * bursteinRowGF k +
        PowerSeries.X ^ 2 * ∑ j ∈ Finset.Icc 1 k, bursteinRowGF j := by
  let geom1 : PowerSeries ℚ := PowerSeries.mk fun _ ↦ 1
  let geom2 : PowerSeries ℚ := PowerSeries.mk fun m ↦ (2 : ℚ) ^ m
  have hg1 : (1 - PowerSeries.X) * geom1 = 1 := by
    apply PowerSeries.ext; intro n
    rw [sub_mul, one_mul, map_sub]
    cases n <;> simp [geom1, PowerSeries.coeff_succ_X_mul]
  have hg2 : (1 - 2 * PowerSeries.X) * geom2 = 1 := by
    apply PowerSeries.ext; intro n
    rw [sub_mul, one_mul, map_sub, mul_assoc]
    cases n with
    | zero => simp [geom2]
    | succ n =>
      rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul]
      simp [geom2, pow_succ']
  have hrel : bursteinRowGF (k + 1) =
      (1 + PowerSeries.X * geom1) * bursteinRowGF k +
        PowerSeries.X * (geom2 - geom1) * ∑ j ∈ Finset.Icc 1 k, bursteinRowGF j := by
    apply PowerSeries.ext; intro n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp
    | succ n =>
      rw [coeff_bursteinRowGF, card_genPopStackTwoTwoWords_succ_right (n + 1) k]
      push_cast
      have hterm1 : PowerSeries.coeff (n + 1) ((1 + PowerSeries.X * geom1) * bursteinRowGF k) =
          ((genPopStackTwoTwoWords (n + 1) k).card : ℚ) +
            ∑ m ∈ Finset.range (n + 1), ((genPopStackTwoTwoWords (n - m) k).card : ℚ) := by
        rw [add_mul, one_mul, map_add, coeff_bursteinRowGF]
        congr 1
        rw [mul_assoc, PowerSeries.coeff_succ_X_mul, coeff_mul_range_ps]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [geom1]
      have hterm2 : PowerSeries.coeff (n + 1)
          (PowerSeries.X * (geom2 - geom1) * ∑ j ∈ Finset.Icc 1 k, bursteinRowGF j) =
          ∑ m ∈ Finset.range (n + 1), ((2 : ℚ) ^ m - 1) *
            ∑ j ∈ Finset.Icc 1 k, ((genPopStackTwoTwoWords (n - m) j).card : ℚ) := by
        rw [mul_assoc, PowerSeries.coeff_succ_X_mul, coeff_mul_range_ps]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [geom1, geom2, map_sum]
      rw [map_add, hterm1, hterm2]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun m _ ↦ by simp))
        (Finset.sum_congr rfl fun m _ ↦ ?_)
      have h2m : (1 : ℕ) ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.cast_sub h2m, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hrel]
  linear_combination
    (PowerSeries.X * (1 - 2 * PowerSeries.X) * bursteinRowGF k -
      PowerSeries.X * (1 - 2 * PowerSeries.X) * ∑ j ∈ Finset.Icc 1 k, bursteinRowGF j) * hg1 +
    (PowerSeries.X * (1 - PowerSeries.X) * ∑ j ∈ Finset.Icc 1 k, bursteinRowGF j) * hg2

private lemma bursteinRowGF_three_term_rec (k : ℕ) :
    (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) * bursteinRowGF (k + 2) -
      (1 - PowerSeries.X) * (2 - 3 * PowerSeries.X) * bursteinRowGF (k + 1) +
      (1 - 2 * PowerSeries.X) * bursteinRowGF k = 0 := by
  have hs1 := bursteinRowGF_step (k + 1)
  have hs0 := bursteinRowGF_step k
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)] at hs1
  linear_combination hs1 - hs0

/-- Bivariate formal power series `F(x, y) ∈ (ℚ⟦x⟧)⟦y⟧` (inner indeterminate `x`, outer
indeterminate `y`) whose `x^n y^k` coefficient counts words of length `n` over `{0, ..., k - 1}`
sortable by a `(2, 1)`-pop stack of depth `2`. -/
noncomputable def bursteinWordGF : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk bursteinRowGF

theorem bursteinWordGF_def : bursteinWordGF = PowerSeries.mk bursteinRowGF := rfl

@[simp, grind =] theorem coeff_bursteinWordGF (n k : ℕ) :
    PowerSeries.coeff n (PowerSeries.coeff k bursteinWordGF) =
      ((genPopStackTwoTwoWords n k).card : ℚ) := by
  simp [bursteinWordGF]

/-- Numerator `(1 - x)(1 - 2x) - ((1 - x)(1 - 2x) + x^2) y` of Burstein's rational generating
function in `(ℚ⟦x⟧)⟦y⟧`. -/
noncomputable def bursteinNum : PowerSeries (PowerSeries ℚ) :=
  let x : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
  let y : PowerSeries (PowerSeries ℚ) := PowerSeries.X
  (1 - x) * (1 - 2 * x) - ((1 - x) * (1 - 2 * x) + x ^ 2) * y

theorem bursteinNum_def : bursteinNum =
    let x : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
    let y : PowerSeries (PowerSeries ℚ) := PowerSeries.X
    (1 - x) * (1 - 2 * x) - ((1 - x) * (1 - 2 * x) + x ^ 2) * y := rfl

/-- Denominator `(1 - x)(1 - 2x) - (1 - x)(2 - 3x) y + (1 - 2x) y^2` of Burstein's rational
generating function in `(ℚ⟦x⟧)⟦y⟧`. -/
noncomputable def bursteinDen : PowerSeries (PowerSeries ℚ) :=
  let x : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
  let y : PowerSeries (PowerSeries ℚ) := PowerSeries.X
  (1 - x) * (1 - 2 * x) - (1 - x) * (2 - 3 * x) * y + (1 - 2 * x) * y ^ 2

theorem bursteinDen_def : bursteinDen =
    let x : PowerSeries (PowerSeries ℚ) := PowerSeries.C PowerSeries.X
    let y : PowerSeries (PowerSeries ℚ) := PowerSeries.X
    (1 - x) * (1 - 2 * x) - (1 - x) * (2 - 3 * x) * y + (1 - 2 * x) * y ^ 2 := rfl

private noncomputable def seqInvOneSub {R : Type*} [CommRing R] (q : PowerSeries R) : ℕ → R
  | 0 => 1
  | n + 1 => ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i q * seqInvOneSub q (n - i)

private lemma mul_mk_seqInvOneSub {R : Type*} [CommRing R] (q : PowerSeries R) :
    (1 - PowerSeries.X * q) * PowerSeries.mk (seqInvOneSub q) = 1 := by
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub, mul_assoc]
  cases n with
  | zero => simp [seqInvOneSub]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_mul_range_ps, PowerSeries.coeff_mk, seqInvOneSub,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)]
    simp only [PowerSeries.coeff_mk, sub_self]

/-- The denominator `bursteinDen` is a unit in `(ℚ⟦x⟧)⟦y⟧` (its constant term at `x = y = 0` is
`1`). -/
theorem isUnit_bursteinDen : IsUnit bursteinDen := by
  let geom1 : PowerSeries ℚ := PowerSeries.mk fun _ ↦ 1
  let geom2 : PowerSeries ℚ := PowerSeries.mk fun m ↦ (2 : ℚ) ^ m
  have hg1 : (1 - PowerSeries.X) * geom1 = 1 := by
    apply PowerSeries.ext; intro n; rw [sub_mul, one_mul, map_sub]
    cases n <;> simp [geom1, PowerSeries.coeff_succ_X_mul]
  have hg2 : (1 - 2 * PowerSeries.X) * geom2 = 1 := by
    apply PowerSeries.ext; intro n; rw [sub_mul, one_mul, map_sub, mul_assoc]
    cases n with
    | zero => simp [geom2]
    | succ n =>
      rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul]; simp [geom2, pow_succ']
  let inv0 : PowerSeries ℚ := geom1 * geom2
  let c0 : PowerSeries ℚ := (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X)
  let c1 : PowerSeries ℚ := (1 - PowerSeries.X) * (2 - 3 * PowerSeries.X)
  let c2 : PowerSeries ℚ := 1 - 2 * PowerSeries.X
  have hd0 : c0 * inv0 = 1 := by
    dsimp [c0, inv0]; linear_combination (1 - PowerSeries.X) * geom1 * hg2 + hg1
  let q : PowerSeries (PowerSeries ℚ) :=
    PowerSeries.C (inv0 * c1) - PowerSeries.C (inv0 * c2) * PowerSeries.X
  have hfac : bursteinDen = PowerSeries.C c0 * (1 - PowerSeries.X * q) := by
    have hd_eq : bursteinDen =
        PowerSeries.C c0 - PowerSeries.C c1 * PowerSeries.X +
          PowerSeries.C c2 * PowerSeries.X ^ 2 := by
      dsimp [bursteinDen, c0, c1, c2]
      simp only [map_sub, map_mul, map_one, map_ofNat]
    have hC0 : PowerSeries.C c0 * PowerSeries.C inv0 = 1 := by rw [← map_mul, hd0, map_one]
    rw [hd_eq]; dsimp [q]; simp only [map_mul]
    linear_combination (PowerSeries.C c1 * PowerSeries.X - PowerSeries.C c2 * PowerSeries.X ^ 2) *
      hC0
  refine isUnit_iff_exists_inv.mpr ⟨PowerSeries.C inv0 * PowerSeries.mk (seqInvOneSub q), ?_⟩
  rw [hfac]
  calc PowerSeries.C c0 * (1 - PowerSeries.X * q) *
        (PowerSeries.C inv0 * PowerSeries.mk (seqInvOneSub q))
      = (PowerSeries.C c0 * PowerSeries.C inv0) *
          ((1 - PowerSeries.X * q) * PowerSeries.mk (seqInvOneSub q)) := by ring
    _ = 1 := by rw [← map_mul, hd0, map_one, one_mul, mul_mk_seqInvOneSub]

/-- Burstein's bivariate rational generating function identity
`bursteinDen * bursteinWordGF = bursteinNum` in `(ℚ⟦x⟧)⟦y⟧` for words of length `n` over an
alphabet `[k]` sortable by a `(2, 1)`-pop stack of depth `2`. -/
theorem bursteinDen_mul_bursteinWordGF :
    bursteinDen * bursteinWordGF = bursteinNum := by
  let c0 : PowerSeries ℚ := (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X)
  let c1 : PowerSeries ℚ := (1 - PowerSeries.X) * (2 - 3 * PowerSeries.X)
  let c2 : PowerSeries ℚ := 1 - 2 * PowerSeries.X
  let n1 : PowerSeries ℚ := c0 + PowerSeries.X ^ 2
  have hd_eq : bursteinDen =
      PowerSeries.C c0 - PowerSeries.C c1 * PowerSeries.X +
        PowerSeries.C c2 * PowerSeries.X ^ 2 := by
    dsimp [bursteinDen, c0, c1, c2]
    simp only [map_sub, map_mul, map_one, map_ofNat]
  have hn_eq : bursteinNum = PowerSeries.C c0 - PowerSeries.C n1 * PowerSeries.X := by
    dsimp [bursteinNum, c0, n1]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  rw [hd_eq, hn_eq]
  apply PowerSeries.ext; intro k
  have hc_mul (p : PowerSeries ℚ) (r : ℕ) :
      PowerSeries.coeff r (PowerSeries.C p * bursteinWordGF) = p * bursteinRowGF r := by
    rw [PowerSeries.coeff_C_mul, bursteinWordGF, PowerSeries.coeff_mk]
  rcases k with _ | ⟨_ | m⟩
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [bursteinWordGF, bursteinRowGF_zero]
  · have hL1 := hc_mul c0 1
    have hL2 : PowerSeries.coeff 1 (PowerSeries.C c1 * PowerSeries.X * bursteinWordGF) =
        c1 * bursteinRowGF 0 := by
      rw [mul_comm (PowerSeries.C c1) PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
        hc_mul]
    have hL3 : PowerSeries.coeff 1 (PowerSeries.C c2 * PowerSeries.X ^ 2 * bursteinWordGF) = 0 := by
      rw [sq, mul_comm (PowerSeries.C c2) (PowerSeries.X * PowerSeries.X), mul_assoc, mul_assoc,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        PowerSeries.constantCoeff_X, zero_mul]
    have hR : PowerSeries.coeff 1 (PowerSeries.C c0 - PowerSeries.C n1 * PowerSeries.X) = -n1 := by
      rw [map_sub, PowerSeries.coeff_succ_C, zero_sub, neg_inj,
        mul_comm (PowerSeries.C n1) PowerSeries.X, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
    rw [add_mul, sub_mul, map_add, map_sub, hL1, hL2, hL3, hR, add_zero, bursteinRowGF_zero,
      mul_one]
    have hs0 := bursteinRowGF_step 0
    simp only [Nat.zero_add, bursteinRowGF_zero, mul_one, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0),
      Finset.sum_empty, mul_zero, add_zero] at hs0
    dsimp [c0, c1, n1]; linear_combination hs0
  · have h1 := hc_mul c0 (m + 2)
    have h2 : PowerSeries.coeff (m + 2) (PowerSeries.C c1 * PowerSeries.X * bursteinWordGF) =
        c1 * bursteinRowGF (m + 1) := by
      rw [mul_comm (PowerSeries.C c1) PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
        hc_mul]
    have h3 : PowerSeries.coeff (m + 2) (PowerSeries.C c2 * PowerSeries.X ^ 2 * bursteinWordGF) =
        c2 * bursteinRowGF m := by
      rw [sq, mul_comm (PowerSeries.C c2) (PowerSeries.X * PowerSeries.X), mul_assoc, mul_assoc,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, hc_mul]
    have hrhs : PowerSeries.coeff (m + 2)
        (PowerSeries.C c0 - PowerSeries.C n1 * PowerSeries.X) = 0 := by
      rw [map_sub, PowerSeries.coeff_succ_C, zero_sub, neg_eq_zero,
        mul_comm (PowerSeries.C n1) PowerSeries.X, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_C]
    rw [add_mul, sub_mul, map_add, map_sub, h1, h2, h3, hrhs]
    exact bursteinRowGF_three_term_rec m

/-- Explicit multiplicative-inverse form of Burstein's bivariate rational generating function
`F(x, y) = bursteinNum * Ring.inverse bursteinDen` in `(ℚ⟦x⟧)⟦y⟧`. -/
theorem bursteinWordGF_eq_mul_inv :
    bursteinWordGF = bursteinNum * Ring.inverse bursteinDen :=
  (Ring.eq_mul_inverse_iff_mul_eq bursteinWordGF bursteinNum bursteinDen
    isUnit_bursteinDen).mpr (by rw [mul_comm, bursteinDen_mul_bursteinWordGF])

/-- Uniqueness of `bursteinWordGF` as the solution `G ∈ (ℚ⟦x⟧)⟦y⟧` to
`bursteinDen * G = bursteinNum`. -/
theorem bursteinWordGF_unique (G : PowerSeries (PowerSeries ℚ)) :
    bursteinDen * G = bursteinNum ↔ G = bursteinWordGF := by
  rw [← bursteinDen_mul_bursteinWordGF, isUnit_bursteinDen.mul_right_inj]

end Papers.arxiv_2401_06662
