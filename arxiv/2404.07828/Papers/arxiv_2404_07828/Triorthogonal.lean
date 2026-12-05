module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triorthogonal Matrices, Boolean Fourier Transform, and Phase-Gadget Unitaries

This module formalizes the Boolean Fourier transform, phase-gadget unitaries, and
triorthogonal / semi-triorthogonal matrices from Section 1.1 (`sec:triortho-bg`) of
Kissinger and van de Wetering (`arXiv:2404.07828`):

* The Boolean Fourier transform (Eq. `eq:Boolean-IFourier`) over `ℤ` and modulo `8`.
* Diagonal quantum gates `diagGate`, phase-gadget unitaries `phaseGadgetUnitary M` (`U_M`),
  and the `CCZ` phase-polynomial decomposition (`eq:ccz`).
* Triorthogonal (`IsTriorthogonal`) and semi-triorthogonal (`IsSemiTriorthogonal`) matrices.
* Identity half of **Theorem 1.2 (`thm:gadget-triortho`)**: `U_M = I ↔ IsTriorthogonal M`.
* **Example 1.1 (`eq:sn-1-4-matrix`)**: the `15 × 4` matrix of all nonzero `4`-bitstrings is
  triorthogonal and induces the identity unitary.
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

/-! ### 1. Bit conversions between `Bool` and `ZMod 2` -/

/-- Equivalence between `Bool` (`false = 0`, `true = 1`) and `ZMod 2`. -/
def boolToZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x ≠ 0)
  left_inv b := by cases b <;> decide
  right_inv x := by fin_cases x <;> rfl

@[simp]
theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl

@[simp]
theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl

@[simp]
theorem boolToZMod2_symm_zero : boolToZMod2.symm 0 = false := by decide

@[simp]
theorem boolToZMod2_symm_one : boolToZMod2.symm 1 = true := by decide

theorem boolToZMod2_symm_eq (x : ZMod 2) : boolToZMod2.symm x = decide (x ≠ 0) := by rfl

theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- Coordinatewise equivalence between `Fin n → Bool` and `Fin n → ZMod 2`. -/
def vecToZMod2 {n : ℕ} : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl (Fin n)) boolToZMod2

@[simp]
theorem vecToZMod2_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    vecToZMod2 x i = boolToZMod2 (x i) := by rfl

@[simp]
theorem vecToZMod2_symm_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    vecToZMod2.symm x i = boolToZMod2.symm (x i) := by rfl

theorem vecToZMod2_zero {n : ℕ} :
    vecToZMod2 (fun _ : Fin n ↦ false) = 0 := by
  ext i; rfl

theorem zmod2_val_add_int (a b : ZMod 2) :
    ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) - 2 * (a.val : ℤ) * (b.val : ℤ) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem zmod2_val_mul (a b : ZMod 2) : (a * b).val = a.val * b.val := by
  fin_cases a <;> fin_cases b <;> rfl

theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

/-! ### 2. Boolean Fourier Transform (Eq. `eq:Boolean-IFourier`) -/

/-- **Boolean Fourier transform** (XOR-to-AND expansion, Eq. `eq:Boolean-IFourier`):
`x_1 ⊕ ⋯ ⊕ x_n = ∑_{∅ ≠ S ⊆ [n]} (-2)^{|S| - 1} ∏_{i ∈ S} x_i` over `ℤ`. -/
theorem xor_val_eq_sum_nonempty_powerset :
    ∀ {n : ℕ} (x : Fin n → ZMod 2),
      ((∑ i : Fin n, x i).val : ℤ) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset.filter (·.Nonempty),
          (-2 : ℤ) ^ (S.card - 1) * ∏ i ∈ S, ((x i).val : ℤ)
  | 0, x => by
    have hemp : ((Finset.univ : Finset (Fin 0)).powerset.filter (·.Nonempty)) = ∅ := by
      ext S; simp [Finset.eq_empty_of_isEmpty S]
    rw [hemp, Finset.sum_empty]
    simp
  | n + 1, x => by
    rw [Fin.sum_univ_castSucc, zmod2_val_add_int]
    have ih := xor_val_eq_sum_nonempty_powerset (fun i : Fin n ↦ x (Fin.castSucc i))
    rw [ih]
    let P := (Finset.univ : Finset (Fin n)).powerset.filter (·.Nonempty)
    let Q := (Finset.univ : Finset (Fin (n + 1))).powerset.filter (·.Nonempty)
    have hQ : Q = (Q.filter (fun S ↦ Fin.last n ∉ S)) ∪
        ({({Fin.last n} : Finset (Fin (n + 1)))} ∪
          (Q.filter (fun S ↦ Fin.last n ∈ S ∧ S ≠ {Fin.last n}))) := by
      ext S
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro hS
        by_cases hmem : Fin.last n ∈ S
        · right
          by_cases hsing : S = {Fin.last n}
          · left; exact hsing
          · right; exact ⟨hS, hmem, hsing⟩
        · left; exact ⟨hS, hmem⟩
      · rintro (⟨hS, _⟩ | rfl | ⟨hS, _, _⟩)
        · exact hS
        · simp [Q]
        · exact hS
    have hdisj1 : Disjoint (Q.filter (fun S ↦ Fin.last n ∉ S))
        ({({Fin.last n} : Finset (Fin (n + 1)))} ∪
          (Q.filter (fun S ↦ Fin.last n ∈ S ∧ S ≠ {Fin.last n}))) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at h1 h2
      rcases h2 with rfl | ⟨_, hmem, _⟩
      · exact h1.2 (Finset.mem_singleton_self _)
      · exact h1.2 hmem
    have hdisj2 : Disjoint ({({Fin.last n} : Finset (Fin (n + 1)))} : Finset (Finset (Fin (n + 1))))
        (Q.filter (fun S ↦ Fin.last n ∈ S ∧ S ≠ {Fin.last n})) := by
      rw [Finset.disjoint_singleton_left]
      simp
    change (∑ S ∈ P, (-2 : ℤ) ^ (S.card - 1) * ∏ i ∈ S, ((x (Fin.castSucc i)).val : ℤ)) +
      ((x (Fin.last n)).val : ℤ) -
      2 * (∑ S ∈ P, (-2 : ℤ) ^ (S.card - 1) * ∏ i ∈ S, ((x (Fin.castSucc i)).val : ℤ)) *
        ((x (Fin.last n)).val : ℤ) =
      ∑ S ∈ Q, (-2 : ℤ) ^ (S.card - 1) * ∏ i ∈ S, ((x i).val : ℤ)
    rw [hQ, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    have hterm_sing : (-2 : ℤ) ^ (({Fin.last n} : Finset (Fin (n + 1))).card - 1) *
        ∏ i ∈ ({Fin.last n} : Finset (Fin (n + 1))), ((x i).val : ℤ) =
          ((x (Fin.last n)).val : ℤ) := by
      simp
    have hsum_no :
        (∑ S ∈ Q.filter (fun S ↦ Fin.last n ∉ S),
            (-2 : ℤ) ^ (S.card - 1) * ∏ i ∈ S, ((x i).val : ℤ)) =
          ∑ S ∈ P, (-2 : ℤ) ^ (S.card - 1) * ∏ i ∈ S, ((x (Fin.castSucc i)).val : ℤ) := by
      symm
      refine Finset.sum_nbij (fun S ↦ S.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [P, Q, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
          true_and] at hS ⊢
        refine ⟨hS.map, ?_⟩
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro j _; exact Fin.castSucc_ne_last j
      · intro S₁ _ S₂ _ h; exact Finset.map_injective Fin.castSuccEmb h
      · intro T hT
        rw [Finset.mem_coe] at hT
        simp only [Q, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hT
        refine ⟨T.preimage Fin.castSucc (Fin.castSucc_injective n).injOn, ?_, ?_⟩
        · rw [Finset.mem_coe]
          simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
          obtain ⟨j, hj⟩ := hT.1
          have hjne : j ≠ Fin.last n := fun heq ↦ hT.2 (heq ▸ hj)
          obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjne
          exact ⟨k, Finset.mem_preimage.mpr hj⟩
        · ext j
          simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨k, hk, rfl⟩; exact hk
          · intro hj
            have hjne : j ≠ Fin.last n := fun heq ↦ hT.2 (heq ▸ hj)
            obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjne
            exact ⟨k, hj, rfl⟩
      · intro S _
        rw [Finset.card_map, Finset.prod_map]
        rfl
    have hsum_yes :
        (∑ S ∈ Q.filter (fun S ↦ Fin.last n ∈ S ∧ S ≠ {Fin.last n}),
            (-2 : ℤ) ^ (S.card - 1) * ∏ i ∈ S, ((x i).val : ℤ)) =
          -(2 * (∑ S ∈ P, (-2 : ℤ) ^ (S.card - 1) * ∏ i ∈ S, ((x (Fin.castSucc i)).val : ℤ)) *
            ((x (Fin.last n)).val : ℤ)) := by
      have hrewrite :
          -(2 * (∑ S ∈ P, (-2 : ℤ) ^ (S.card - 1) * ∏ i ∈ S, ((x (Fin.castSucc i)).val : ℤ)) *
            ((x (Fin.last n)).val : ℤ)) =
          ∑ S ∈ P, (-2 : ℤ) ^ S.card *
            (((x (Fin.last n)).val : ℤ) * ∏ i ∈ S, ((x (Fin.castSucc i)).val : ℤ)) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hpos : 1 ≤ S.card := Finset.Nonempty.card_pos (Finset.mem_filter.mp hS).2
        have hpow : (-2 : ℤ) ^ S.card = (-2 : ℤ) * (-2 : ℤ) ^ (S.card - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
        rw [hpow]; ring
      rw [hrewrite]
      symm
      refine Finset.sum_nbij (fun S ↦ insert (Fin.last n) (S.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [P, Q, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
          true_and] at hS ⊢
        refine ⟨⟨Fin.last n, Finset.mem_insert_self _ _⟩, Finset.mem_insert_self _ _, ?_⟩
        intro heq
        obtain ⟨k, hk⟩ := hS
        have hmem : Fin.castSucc k ∈ ({Fin.last n} : Finset (Fin (n + 1))) := by
          rw [← heq]
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
        exact Fin.castSucc_ne_last k (Finset.mem_singleton.mp hmem)
      · intro S₁ _ S₂ _ h
        dsimp only at h
        ext k
        have hmem : Fin.castSucc k ∈ insert (Fin.last n) (S₁.map Fin.castSuccEmb) ↔
            Fin.castSucc k ∈ insert (Fin.last n) (S₂.map Fin.castSuccEmb) := by rw [h]
        simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
          Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right] at hmem
        exact hmem
      · intro T hT
        rw [Finset.mem_coe] at hT
        simp only [Q, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hT
        let T' := T.erase (Fin.last n)
        refine ⟨T'.preimage Fin.castSucc (Fin.castSucc_injective n).injOn, ?_, ?_⟩
        · rw [Finset.mem_coe]
          simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
          have hne : T'.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have : T = {Fin.last n} := by
              ext j
              by_cases hj : j = Fin.last n
              · subst hj; simp [hT.2.1]
              · have hnot : j ∉ T' := by simp [hemp]
                simp only [T', Finset.mem_erase, hj, ne_eq, not_false_eq_true, true_and] at hnot
                simp [hj, hnot]
            exact hT.2.2 this
          obtain ⟨j, hj⟩ := hne
          have hjne : j ≠ Fin.last n := (Finset.mem_erase.mp hj).1
          obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hjne
          exact ⟨k, Finset.mem_preimage.mpr hj⟩
        · ext j
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage,
            Fin.castSuccEmb_apply, T', Finset.mem_erase]
          by_cases hj : j = Fin.last n
          · subst hj; simp [hT.2.1]
          · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
            simp [Fin.castSucc_ne_last]
      · intro S _
        have hnot : Fin.last n ∉ S.map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro k _; exact Fin.castSucc_ne_last k
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Nat.add_sub_cancel,
          Finset.prod_insert hnot, Finset.prod_map]
        rfl
    rw [hterm_sing, hsum_no, hsum_yes]
    ring

/-- Sum over all nonempty subsets of size `1`, `2`, or `3` determines `((∑ x_i).val : ℤ)`
modulo `8`. -/
theorem xor_val_mod_eight {n : ℕ} (x : Fin n → ZMod 2) :
    (((∑ i : Fin n, x i).val : ℤ) : ZMod 8) =
      (∑ i : Fin n, ((x i).val : ZMod 8)) -
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ((x i * x j).val : ZMod 8)) +
      4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            ∑ r ∈ Finset.univ.filter (j < ·), ((x i * x j * x r).val : ZMod 8)) := by
  have hF := congrArg (Int.cast : ℤ → ZMod 8) (xor_val_eq_sum_nonempty_powerset x)
  rw [Int.cast_sum] at hF
  rw [hF]
  let Q := (Finset.univ : Finset (Fin n)).powerset.filter (·.Nonempty)
  have hcast : ∀ S : Finset (Fin n),
      (((-2 : ℤ) ^ (S.card - 1) * ∏ i ∈ S, ((x i).val : ℤ) : ℤ) : ZMod 8) =
        (-2 : ZMod 8) ^ (S.card - 1) * ∏ i ∈ S, ((x i).val : ZMod 8) := by
    intro S; push_cast; rfl
  simp_rw [hcast]
  have hge4 : ∀ S ∈ Q, 4 ≤ S.card →
      (-2 : ZMod 8) ^ (S.card - 1) * ∏ i ∈ S, ((x i).val : ZMod 8) = 0 := by
    intro S _ h4
    have hpow : (-2 : ZMod 8) ^ (S.card - 1) = 0 := by
      have h3 : 3 ≤ S.card - 1 := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h3
      rw [hd, pow_add]
      have hzero : (-2 : ZMod 8) ^ 3 = 0 := by decide
      rw [hzero, zero_mul]
    rw [hpow, zero_mul]
  rw [← Finset.sum_filter_of_ne (p := fun S ↦ S.card ≤ 3) (fun S hS hne ↦ by
    by_contra hlt; exact hne (hge4 S hS (by omega)))]
  have hsplit : Q.filter (fun S ↦ S.card ≤ 3) =
      Q.filter (fun S ↦ S.card = 1) ∪ (Q.filter (fun S ↦ S.card = 2) ∪
        Q.filter (fun S ↦ S.card = 3)) := by
    ext S
    simp only [Q, Finset.mem_filter, Finset.mem_union, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hpos, hle⟩
      have hc : 1 ≤ S.card := hpos.card_pos
      rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ S.card = 3) with h | h | h
      · exact Or.inl ⟨hpos, h⟩
      · exact Or.inr (Or.inl ⟨hpos, h⟩)
      · exact Or.inr (Or.inr ⟨hpos, h⟩)
    · rintro (⟨hpos, hc⟩ | ⟨hpos, hc⟩ | ⟨hpos, hc⟩) <;> exact ⟨hpos, by omega⟩
  have hd1 : Disjoint (Q.filter (fun S ↦ S.card = 1))
      (Q.filter (fun S ↦ S.card = 2) ∪ Q.filter (fun S ↦ S.card = 3)) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [Finset.mem_filter, Finset.mem_union] at h1 h2
    rcases h2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hd2 : Disjoint (Q.filter (fun S ↦ S.card = 2)) (Q.filter (fun S ↦ S.card = 3)) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hd1, Finset.sum_union hd2]
  have h1 : (∑ S ∈ Q.filter (fun S ↦ S.card = 1),
      (-2 : ZMod 8) ^ (S.card - 1) * ∏ i ∈ S, ((x i).val : ZMod 8)) =
      ∑ i : Fin n, ((x i).val : ZMod 8) := by
    symm
    refine Finset.sum_nbij (fun i : Fin n ↦ ({i} : Finset (Fin n))) ?_ ?_ ?_ ?_
    · intro i _; simp [Q]
    · intro i _ j _ h; exact Finset.singleton_injective h
    · intro S hS
      rw [Finset.mem_coe] at hS
      have hcard : S.card = 1 := (Finset.mem_filter.mp hS).2
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
    · intro i _; simp
  have h2 : (∑ S ∈ Q.filter (fun S ↦ S.card = 2),
      (-2 : ZMod 8) ^ (S.card - 1) * ∏ i ∈ S, ((x i).val : ZMod 8)) =
      -(2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), ((x i * x j).val : ZMod 8)) := by
    symm
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun p : Σ _ : Fin n, Fin n ↦ ({p.1, p.2} : Finset (Fin n)))
      ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      simp only [Q, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      exact ⟨⟨i, Finset.mem_insert_self _ _⟩, Finset.card_pair hp.ne⟩
    · rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
      dsimp only at heq
      rw [Finset.mem_coe] at h1 h2
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h1 h2
      have hmem1 : i₁ ∈ ({i₂, j₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i₁ _
      have hmem2 : j₁ ∈ ({i₂, j₂} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
      have hmem3 : i₂ ∈ ({i₁, j₁} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self i₂ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2 hmem3
      have hi : i₁ = i₂ := by rcases hmem1 with rfl | rfl <;> rcases hmem3 with h | h <;> omega
      subst hi
      have hj : j₁ = j₂ := by rcases hmem2 with rfl | rfl <;> omega
      subst hj; rfl
    · intro S hS
      rw [Finset.mem_coe] at hS
      have hcard : S.card = 2 := (Finset.mem_filter.mp hS).2
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨⟨a, b⟩, ?_, rfl⟩
        rw [Finset.mem_coe]; simp [hlt]
      · refine ⟨⟨b, a⟩, ?_, Finset.pair_comm b a⟩
        rw [Finset.mem_coe]; simp [hgt]
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      rw [Finset.card_pair hp.ne, Finset.prod_pair hp.ne, zmod2_val_mul, Nat.cast_mul]
      ring
  have h3 : (∑ S ∈ Q.filter (fun S ↦ S.card = 3),
      (-2 : ZMod 8) ^ (S.card - 1) * ∏ i ∈ S, ((x i).val : ZMod 8)) =
      4 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ r ∈ Finset.univ.filter (j < ·), ((x i * x j * x r).val : ZMod 8) := by
    symm
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij
      (fun p : Σ (q : Σ _ : Fin n, Fin n), Fin n ↦ ({p.1.1, p.1.2, p.2} : Finset (Fin n)))
      ?_ ?_ ?_ ?_
    · rintro ⟨⟨i, j⟩, r⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      have hij : i ≠ j := hp.1.ne
      have hir : i ≠ r := (lt_trans hp.1 hp.2).ne
      have hjr : j ≠ r := hp.2.ne
      simp only [Q, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
      refine ⟨⟨i, Finset.mem_insert_self _ _⟩, ?_⟩
      rw [Finset.card_insert_of_notMem (by simp [hij, hir]), Finset.card_pair hjr]
    · rintro ⟨⟨i₁, j₁⟩, r₁⟩ h1 ⟨⟨i₂, j₂⟩, r₂⟩ h2 heq
      dsimp only at heq
      rw [Finset.mem_coe] at h1 h2
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h1 h2
      have hlt1 : i₁ < r₁ := lt_trans h1.1 h1.2
      have hlt2 : i₂ < r₂ := lt_trans h2.1 h2.2
      have hm1 : i₁ ∈ ({i₂, j₂, r₂} : Finset (Fin n)) := heq ▸ by simp
      have hm2 : i₂ ∈ ({i₁, j₁, r₁} : Finset (Fin n)) := heq.symm ▸ by simp
      have hr1 : r₁ ∈ ({i₂, j₂, r₂} : Finset (Fin n)) := heq ▸ by simp
      have hr2 : r₂ ∈ ({i₁, j₁, r₁} : Finset (Fin n)) := heq.symm ▸ by simp
      have hj1 : j₁ ∈ ({i₂, j₂, r₂} : Finset (Fin n)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hr1 hr2 hj1
      have hi : i₁ = i₂ := by
        rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with h | h | h <;> omega
      have hr : r₁ = r₂ := by
        rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with h | h | h <;> omega
      subst hi; subst hr
      have hj : j₁ = j₂ := by rcases hj1 with rfl | rfl | rfl <;> omega
      subst hj; rfl
    · intro S hS
      rw [Finset.mem_coe] at hS
      have hcard : S.card = 3 := (Finset.mem_filter.mp hS).2
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
      have hsort : ∃ u v w : Fin n, u < v ∧ v < w ∧
          ({u, v, w} : Finset (Fin n)) = {a, b, c} := by
        rcases lt_or_gt_of_ne hab with h1 | h1 <;>
          rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
          rcases lt_or_gt_of_ne hac with h3 | h3
        · exact ⟨a, b, c, h1, h2, rfl⟩
        · omega
        · exact ⟨a, c, b, h3, h2, by ext z; simp; tauto⟩
        · exact ⟨c, a, b, h3, h1, by ext z; simp; tauto⟩
        · exact ⟨b, a, c, h1, h3, by ext z; simp; tauto⟩
        · exact ⟨b, c, a, h2, h3, by ext z; simp; tauto⟩
        · omega
        · exact ⟨c, b, a, h2, h1, by ext z; simp; tauto⟩
      obtain ⟨u, v, w, huv, hvw, hset⟩ := hsort
      refine ⟨⟨⟨u, v⟩, w⟩, ?_, hset⟩
      rw [Finset.mem_coe]; simp [huv, hvw]
    · rintro ⟨⟨i, j⟩, r⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      have hij : i ≠ j := hp.1.ne
      have hir : i ≠ r := (lt_trans hp.1 hp.2).ne
      have hjr : j ≠ r := hp.2.ne
      rw [Finset.card_insert_of_notMem (by simp [hij, hir]), Finset.card_pair hjr,
        Finset.prod_insert (by simp [hij, hir]), Finset.prod_pair hjr,
        zmod2_val_mul, zmod2_val_mul, Nat.cast_mul, Nat.cast_mul]
      ring
  rw [h1, h2, h3]
  ring

/-! ### 3. Diagonal unitaries, phase gadgets, and `CCZ` -/

/-- A diagonal quantum gate `diag(e^{i θ(x)})` on `n` qubits. -/
noncomputable def diagGate {n : ℕ} (θ : (Fin n → Bool) → ℝ) : Cslib.Quantum.Gate n :=
  ⟨Matrix.diagonal (fun x ↦ Complex.exp (Complex.I * (θ x : ℂ))), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have h0 : Complex.I * (θ y : ℂ) + (starRingEnd ℂ) (Complex.I * (θ y : ℂ)) = 0 := by
          simp [Complex.conj_I, Complex.conj_ofReal]
        rw [h0, Complex.exp_zero]
      · simp [hyx, Ne.symm hyx]
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro hy; exact absurd (Finset.mem_univ y) hy⟩

@[simp]
theorem diagGate_apply {n : ℕ} (θ : (Fin n → Bool) → ℝ) (y x : Fin n → Bool) :
    (diagGate θ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      if y = x then Complex.exp (Complex.I * (θ x : ℂ)) else 0 := by
  change Matrix.diagonal (fun z ↦ Complex.exp (Complex.I * (θ z : ℂ))) y x = _
  rw [Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

theorem diagGate_mul {n : ℕ} (θ₁ θ₂ : (Fin n → Bool) → ℝ) :
    diagGate θ₁ * diagGate θ₂ = diagGate (fun x ↦ θ₁ x + θ₂ x) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, diagGate_apply]
  rw [Finset.sum_eq_single y]
  · simp only [diagGate_apply, ↓reduceIte]
    by_cases hyx : y = x
    · subst hyx
      simp [← Complex.exp_add, mul_add]
    · simp [hyx]
  · intro z _ hzy; simp [diagGate_apply, Ne.symm hzy]
  · intro hy; exact absurd (Finset.mem_univ y) hy

theorem diagGate_inv {n : ℕ} (θ : (Fin n → Bool) → ℝ) :
    (diagGate θ)⁻¹ = diagGate (fun x ↦ -θ x) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [diagGate_mul]
  apply Subtype.ext
  ext y x
  simp [diagGate_apply, Matrix.one_apply]

theorem diagGate_eq_iff {n : ℕ} (θ₁ θ₂ : (Fin n → Bool) → ℝ) :
    diagGate θ₁ = diagGate θ₂ ↔
      ∀ x : Fin n → Bool, Complex.exp (Complex.I * (θ₁ x : ℂ)) =
        Complex.exp (Complex.I * (θ₂ x : ℂ)) := by
  constructor
  · intro h x
    have hxx := congrFun (congrFun (congrArg Subtype.val h) x) x
    simpa [diagGate_apply] using hxx
  · intro h
    apply Subtype.ext
    ext y x
    simp only [diagGate_apply]
    by_cases hyx : y = x
    · subst hyx; simp [h y]
    · simp [hyx]

/-- Integer parity weight `∑_l (M_l · x).val` of a binary phase-gadget matrix `M` on `x ∈ 𝔽₂ⁿ`. -/
def phasePolyWeight {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) : ℕ :=
  ∑ l : Fin k, (M l ⬝ᵥ x).val

theorem phasePolyWeight_eq_sum {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) :
    phasePolyWeight M x = ∑ l : Fin k, (M l ⬝ᵥ x).val := by rfl

/-- Diagonal unitary `U_M(α)` consisting of `k` phase gadgets of angle `α` specified by the rows
of `M`. -/
noncomputable def phaseGadgetUnitaryWithAngle {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (α : ℝ) : Cslib.Quantum.Gate n :=
  diagGate (fun x ↦ α * (phasePolyWeight M (vecToZMod2 x) : ℝ))

theorem phaseGadgetUnitaryWithAngle_eq_diagGate {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (α : ℝ) :
    phaseGadgetUnitaryWithAngle M α =
      diagGate (fun x ↦ α * (phasePolyWeight M (vecToZMod2 x) : ℝ)) := by rfl

/-- Diagonal unitary `U_M` (Theorem 1.2) consisting of `k` `π / 4` phase gadgets whose supports
are the rows of `M`. -/
noncomputable def phaseGadgetUnitary {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) : Cslib.Quantum.Gate n :=
  phaseGadgetUnitaryWithAngle M (π / 4)

theorem phaseGadgetUnitary_eq_withAngle {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    phaseGadgetUnitary M = phaseGadgetUnitaryWithAngle M (π / 4) := by rfl

theorem phaseGadgetUnitary_eq_diagGate {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    phaseGadgetUnitary M =
      diagGate (fun x ↦ (π / 4) * (phasePolyWeight M (vecToZMod2 x) : ℝ)) := by rfl

theorem phaseGadgetUnitary_apply {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (y x : Fin n → Bool) :
    (phaseGadgetUnitary M : Matrix _ _ ℂ) y x =
      if y = x then
        Complex.exp (Complex.I * ((π / 4 : ℝ) * (phasePolyWeight M (vecToZMod2 x) : ℝ) : ℂ))
      else 0 := by
  simp [phaseGadgetUnitary, phaseGadgetUnitaryWithAngle, diagGate_apply]

/-- Helper lemma: `exp (I * (π / 4) * a) = exp (I * (π / 4) * b)` iff `a ≡ b (mod 8)` in `ℤ`. -/
theorem exp_pi_div_four_eq_iff (a b : ℤ) :
    Complex.exp (Complex.I * ((π / 4 : ℝ) * (a : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((π / 4 : ℝ) * (b : ℝ) : ℂ)) ↔ (a : ZMod 8) = (b : ZMod 8) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨m, hm⟩
    have hcoeff : ((π / 4 : ℝ) * (a : ℝ) : ℂ) =
        ((π / 4 : ℝ) * (b : ℝ) : ℂ) + (m : ℂ) * (2 * (π : ℂ)) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      calc
        Complex.I * ((π / 4 : ℝ) * (a : ℝ) : ℂ) =
            Complex.I * ((π / 4 : ℝ) * (b : ℝ) : ℂ) + (m : ℂ) * (2 * ↑π * Complex.I) := hm
        _ = Complex.I * (((π / 4 : ℝ) * (b : ℝ) : ℂ) + (m : ℂ) * (2 * (π : ℂ))) := by ring
    have hreal : (π / 4) * (a : ℝ) = (π / 4) * (b : ℝ) + (m : ℝ) * (2 * π) := by
      exact_mod_cast hcoeff
    have hab : (a : ℝ) - (b : ℝ) = ((8 * m : ℤ) : ℝ) := by
      push_cast
      nlinarith [Real.pi_pos]
    have hab_int : a - b = 8 * m := by exact_mod_cast hab
    rw [← sub_eq_zero, ← Int.cast_sub, hab_int]
    push_cast
    have h8 : (8 : ZMod 8) = 0 := by decide
    simp [h8]
  · intro hmod
    have hdvd : ((8 : ℕ) : ℤ) ∣ (a - b) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using sub_eq_zero.mpr hmod
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m, ?_⟩
    have ha : (a : ℂ) = (b : ℂ) + 8 * (m : ℂ) := by
      have : a = b + 8 * m := by norm_num at hm; omega
      exact_mod_cast this
    have h1 : ((π / 4 : ℝ) * (a : ℝ) : ℂ) = (π : ℂ) / 4 * (a : ℂ) := by push_cast; rfl
    have h2 : ((π / 4 : ℝ) * (b : ℝ) : ℂ) = (π : ℂ) / 4 * (b : ℂ) := by push_cast; rfl
    rw [h1, h2, ha]
    ring

theorem exp_pi_div_four_eq_one_iff (a : ℤ) :
    Complex.exp (Complex.I * ((π / 4 : ℝ) * (a : ℝ) : ℂ)) = 1 ↔ (a : ZMod 8) = 0 := by
  have h := exp_pi_div_four_eq_iff a 0
  simpa using h

/-- The three-qubit `CCZ` gate `|x₁ x₂ x₃⟩ ↦ (-1)^{x₁ x₂ x₃} |x₁ x₂ x₃⟩`. -/
noncomputable def cczGate : Cslib.Quantum.Gate 3 :=
  diagGate (fun x ↦ if x 0 && x 1 && x 2 then π else 0)

/-- The `CCZ` phase-polynomial expansion (Eq. `eq:ccz`):
`ϕ(x₁, x₂, x₃) = (π/4)(x₁ + x₂ + x₃ - (x₁⊕x₂) - (x₂⊕x₃) - (x₁⊕x₃) + (x₁⊕x₂⊕x₃))`. -/
theorem cczGate_eq_phasePoly :
    cczGate = diagGate (fun x ↦
      let b0 := boolToZMod2 (x 0)
      let b1 := boolToZMod2 (x 1)
      let b2 := boolToZMod2 (x 2)
      (π / 4) * ((b0.val : ℝ) + (b1.val : ℝ) + (b2.val : ℝ) -
        ((b0 + b1).val : ℝ) - ((b1 + b2).val : ℝ) - ((b0 + b2).val : ℝ) +
        ((b0 + b1 + b2).val : ℝ))) := by
  rw [cczGate, diagGate_eq_iff]
  intro x
  have harg : ∀ a b c : Bool,
      (if a && b && c then π else 0) =
      let b0 := boolToZMod2 a
      let b1 := boolToZMod2 b
      let b2 := boolToZMod2 c
      (π / 4) * ((b0.val : ℝ) + (b1.val : ℝ) + (b2.val : ℝ) -
        ((b0 + b1).val : ℝ) - ((b1 + b2).val : ℝ) - ((b0 + b2).val : ℝ) +
        ((b0 + b1 + b2).val : ℝ)) := by
    intro a b c
    have h2 : ((1 : ZMod 2) + 1 : ZMod 2) = 0 := by decide
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hval : ∀ (u v : ZMod 2), (u + v).val = if u = v then 0 else 1 := by
      intro u v; fin_cases u <;> fin_cases v <;> rfl
    have hval3 : ∀ (u v w : ZMod 2), (u + v + w).val =
        if u + v = w then 0 else 1 := by
      intro u v w; fin_cases u <;> fin_cases v <;> fin_cases w <;> rfl
    cases a <;> cases b <;> cases c <;>
      norm_num [boolToZMod2, h2, hv0, hv1, hval, hval3]
  rw [harg (x 0) (x 1) (x 2)]

/-! ### 4. Triorthogonal and semi-triorthogonal matrices -/

/-- A binary matrix `M` with `k` rows and `n` columns is **triorthogonal** (Section 1.1) if
each column has Hamming weight `≡ 0 (mod 8)`, each product of two distinct columns has weight
`≡ 0 (mod 4)`, and each product of three distinct columns has weight `≡ 0 (mod 2)`. -/
def IsTriorthogonal {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) : Prop :=
  (∀ i : Fin n, 8 ∣ ∑ l : Fin k, (M l i).val) ∧
  (∀ i j : Fin n, i < j → 4 ∣ ∑ l : Fin k, (M l i * M l j).val) ∧
  (∀ i j r : Fin n, i < j → j < r → 2 ∣ ∑ l : Fin k, (M l i * M l j * M l r).val)

theorem isTriorthogonal_iff {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    IsTriorthogonal M ↔
      (∀ i : Fin n, 8 ∣ ∑ l : Fin k, (M l i).val) ∧
      (∀ i j : Fin n, i < j → 4 ∣ ∑ l : Fin k, (M l i * M l j).val) ∧
      (∀ i j r : Fin n, i < j → j < r → 2 ∣ ∑ l : Fin k, (M l i * M l j * M l r).val) := by
  rfl

/-- A binary matrix `M` with `k` rows and `n` columns is **semi-triorthogonal** (Eq.
`eq:semi-triortho`) if every triple (not necessarily distinct) product of columns has even
Hamming weight: `∀ i j r, ∑_l M_{l, i} M_{l, j} M_{l, r} ≡ 0 (mod 2)`. -/
def IsSemiTriorthogonal {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) : Prop :=
  ∀ i j r : Fin n, 2 ∣ ∑ l : Fin k, (M l i * M l j * M l r).val

theorem isSemiTriorthogonal_iff {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    IsSemiTriorthogonal M ↔
      ∀ i j r : Fin n, 2 ∣ ∑ l : Fin k, (M l i * M l j * M l r).val := by
  rfl

theorem isSemiTriorthogonal_iff_zmod2 {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    IsSemiTriorthogonal M ↔ ∀ i j r : Fin n, (∑ l : Fin k, M l i * M l j * M l r) = 0 := by
  constructor <;> intro h i j r
  · have h2 := h i j r
    rw [← ZMod.natCast_eq_zero_iff] at h2
    simpa only [Nat.cast_sum, ZMod.natCast_zmod_val] using h2
  · rw [← ZMod.natCast_eq_zero_iff]
    simpa only [Nat.cast_sum, ZMod.natCast_zmod_val] using h i j r

theorem IsTriorthogonal.isSemiTriorthogonal {k n : ℕ} {M : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hM : IsTriorthogonal M) : IsSemiTriorthogonal M := by
  rcases hM with ⟨h1, h2, h3⟩
  have h2_ne : ∀ i j : Fin n, i ≠ j → 2 ∣ ∑ l : Fin k, (M l i * M l j).val := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact dvd_trans (by decide : 2 ∣ 4) (h2 i j hlt)
    · have hcomm : (∑ l : Fin k, (M l i * M l j).val) = ∑ l : Fin k, (M l j * M l i).val :=
        Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm]
      rw [hcomm]
      exact dvd_trans (by decide : 2 ∣ 4) (h2 j i hgt)
  intro i j r
  by_cases hij : i = j
  · subst hij
    simp_rw [zmod2_mul_self]
    by_cases hir : i = r
    · subst hir
      simp_rw [zmod2_mul_self]
      exact dvd_trans (by decide : 2 ∣ 8) (h1 i)
    · exact h2_ne i r hir
  · by_cases hir : i = r
    · subst hir
      have hsq : ∀ l : Fin k, M l i * M l j * M l i = M l i * M l j := fun l ↦ by
        rw [mul_right_comm, zmod2_mul_self]
      simp_rw [hsq]
      exact h2_ne i j hij
    · by_cases hjr : j = r
      · subst hjr
        have hsq : ∀ l : Fin k, M l i * M l j * M l j = M l i * M l j := fun l ↦ by
          rw [mul_assoc, zmod2_mul_self]
        simp_rw [hsq]
        exact h2_ne i j hij
      · have hsort : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
            2 ∣ ∑ l : Fin k, (M l a * M l b * M l c).val := by
          intro a b c hab hac hbc
          rcases lt_or_gt_of_ne hab with h1' | h1' <;>
            rcases lt_or_gt_of_ne hbc with h2' | h2' <;>
            rcases lt_or_gt_of_ne hac with h3' | h3'
          · exact h3 a b c h1' h2'
          · omega
          · convert h3 a c b h3' h2' using 2 with l; ring_nf
          · convert h3 c a b h3' h1' using 2 with l; ring_nf
          · convert h3 b a c h1' h3' using 2 with l; ring_nf
          · convert h3 b c a h2' h3' using 2 with l; ring_nf
          · omega
          · convert h3 c b a h2' h1' using 2 with l; ring_nf
        exact hsort i j r hij hir hjr

/-! ### 5. Exact mod-8 expansion of `phasePolyWeight` and identity half of Theorem 1.2 -/

/-- Exact mod-8 expansion of `phasePolyWeight M x` in terms of column, pair, and triple weights. -/
theorem phasePolyWeight_mod_eight {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) :
    (phasePolyWeight M x : ZMod 8) =
      (∑ i : Fin n, ((∑ l : Fin k, (M l i).val : ℕ) : ZMod 8) * ((x i).val : ZMod 8)) -
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            ((∑ l : Fin k, (M l i * M l j).val : ℕ) : ZMod 8) * ((x i * x j).val : ZMod 8)) +
      4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            ∑ r ∈ Finset.univ.filter (j < ·),
              ((∑ l : Fin k, (M l i * M l j * M l r).val : ℕ) : ZMod 8) *
                ((x i * x j * x r).val : ZMod 8)) := by
  unfold phasePolyWeight
  rw [Nat.cast_sum]
  have hterm : ∀ l : Fin k, ((M l ⬝ᵥ x).val : ZMod 8) =
      (∑ i : Fin n, ((M l i).val : ZMod 8) * ((x i).val : ZMod 8)) -
      2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            ((M l i * M l j).val : ZMod 8) * ((x i * x j).val : ZMod 8)) +
      4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            ∑ r ∈ Finset.univ.filter (j < ·),
              ((M l i * M l j * M l r).val : ZMod 8) * ((x i * x j * x r).val : ZMod 8)) := by
    intro l
    have h := xor_val_mod_eight (fun i ↦ M l i * x i)
    have hdot : (∑ i : Fin n, M l i * x i) = M l ⬝ᵥ x := rfl
    rw [hdot] at h
    have hcast : (((M l ⬝ᵥ x).val : ℤ) : ZMod 8) = ((M l ⬝ᵥ x).val : ZMod 8) := by push_cast; rfl
    rw [hcast] at h
    rw [h]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [zmod2_val_mul, Nat.cast_mul]
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul : M l i * x i * (M l j * x j) = (M l i * M l j) * (x i * x j) := by ring
        rw [hmul, zmod2_val_mul, Nat.cast_mul]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun r _ ↦ ?_
      have hmul : M l i * x i * (M l j * x j) * (M l r * x r) =
          (M l i * M l j * M l r) * (x i * x j * x r) := by ring
      rw [hmul, zmod2_val_mul, Nat.cast_mul]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_sum, Finset.sum_mul]
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_sum, Finset.sum_mul]
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Nat.cast_sum, Finset.sum_mul]

private theorem phasePolyWeight_single {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (i : Fin n) :
    phasePolyWeight M (Pi.single i 1) = ∑ l : Fin k, (M l i).val := by
  unfold phasePolyWeight
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [dotProduct_single]

private theorem phasePolyWeight_pair_mod_eight {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (i j : Fin n) :
    (phasePolyWeight M (Pi.single i 1 + Pi.single j 1) : ZMod 8) =
      ((∑ l : Fin k, (M l i).val : ℕ) : ZMod 8) +
      ((∑ l : Fin k, (M l j).val : ℕ) : ZMod 8) -
      2 * ((∑ l : Fin k, (M l i * M l j).val : ℕ) : ZMod 8) := by
  unfold phasePolyWeight
  rw [Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hdot : M l ⬝ᵥ (Pi.single i 1 + Pi.single j 1) = M l i + M l j := by
    simp [dotProduct_add]
  rw [hdot]
  have h := congrArg (Int.cast : ℤ → ZMod 8) (zmod2_val_add_int (M l i) (M l j))
  push_cast at h
  rw [zmod2_val_mul, Nat.cast_mul]
  linear_combination h

private theorem phasePolyWeight_triple_mod_eight {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (i j r : Fin n) :
    (phasePolyWeight M (Pi.single i 1 + Pi.single j 1 + Pi.single r 1) : ZMod 8) =
      ((∑ l : Fin k, (M l i).val : ℕ) : ZMod 8) +
      ((∑ l : Fin k, (M l j).val : ℕ) : ZMod 8) +
      ((∑ l : Fin k, (M l r).val : ℕ) : ZMod 8) -
      2 * ((∑ l : Fin k, (M l i * M l j).val : ℕ) : ZMod 8) -
      2 * ((∑ l : Fin k, (M l i * M l r).val : ℕ) : ZMod 8) -
      2 * ((∑ l : Fin k, (M l j * M l r).val : ℕ) : ZMod 8) +
      4 * ((∑ l : Fin k, (M l i * M l j * M l r).val : ℕ) : ZMod 8) := by
  unfold phasePolyWeight
  rw [Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum,
    Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hdot : M l ⬝ᵥ (Pi.single i 1 + Pi.single j 1 + Pi.single r 1) = M l i + M l j + M l r := by
    simp [dotProduct_add]
  rw [hdot]
  have h3 : ∀ a b c : ZMod 2,
      ((a + b + c).val : ZMod 8) =
        (a.val : ZMod 8) + (b.val : ZMod 8) + (c.val : ZMod 8) -
        2 * ((a * b).val : ZMod 8) - 2 * ((a * c).val : ZMod 8) -
        2 * ((b * c).val : ZMod 8) + 4 * ((a * b * c).val : ZMod 8) := by
    intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  exact h3 (M l i) (M l j) (M l r)

/-- Characterization of `phaseGadgetUnitary M = 1` (identity half of Theorem 1.2):
`U_M = I` if and only if `M` is triorthogonal. -/
theorem phaseGadgetUnitary_eq_one_iff {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    phaseGadgetUnitary M = 1 ↔ IsTriorthogonal M := by
  have hone : (1 : Cslib.Quantum.Gate n) = diagGate (fun _ ↦ 0) := by
    apply Subtype.ext; ext y x
    simp [diagGate_apply, Matrix.one_apply]
  rw [hone, phaseGadgetUnitary, phaseGadgetUnitaryWithAngle, diagGate_eq_iff]
  have hmod_iff :
      (∀ x : Fin n → Bool,
        Complex.exp (Complex.I * (((π / 4) * (phasePolyWeight M (vecToZMod2 x) : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) ↔
      ∀ x : Fin n → ZMod 2, (phasePolyWeight M x : ZMod 8) = 0 := by
    constructor
    · intro h x
      have hx := h (vecToZMod2.symm x)
      simp only [Equiv.apply_symm_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hx
      have h0 := (exp_pi_div_four_eq_one_iff (phasePolyWeight M x : ℤ)).mp (by
        simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using hx)
      exact_mod_cast h0
    · intro h x
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      have h0 := (exp_pi_div_four_eq_one_iff (phasePolyWeight M (vecToZMod2 x) : ℤ)).mpr
        (by exact_mod_cast h (vecToZMod2 x))
      simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using h0
  rw [hmod_iff]
  constructor
  · intro h
    have h1 : ∀ i : Fin n, ((∑ l : Fin k, (M l i).val : ℕ) : ZMod 8) = 0 := fun i ↦ by
      simpa [phasePolyWeight_single] using h (Pi.single i 1)
    have h2 : ∀ i j : Fin n, i < j →
        2 * ((∑ l : Fin k, (M l i * M l j).val : ℕ) : ZMod 8) = 0 := by
      intro i j hij
      have hij0 := h (Pi.single i 1 + Pi.single j 1)
      rw [phasePolyWeight_pair_mod_eight M i j, h1 i, h1 j] at hij0
      linear_combination -hij0
    refine ⟨fun i ↦ (ZMod.natCast_eq_zero_iff _ 8).mp (h1 i),
      fun i j hij ↦ ?_, fun i j r hij hjr ↦ ?_⟩
    · have hdvd8 : 8 ∣ 2 * ∑ l : Fin k, (M l i * M l j).val := by
        rw [← ZMod.natCast_eq_zero_iff]; simpa using h2 i j hij
      omega
    · have h30 := h (Pi.single i 1 + Pi.single j 1 + Pi.single r 1)
      rw [phasePolyWeight_triple_mod_eight M i j r, h1 i, h1 j, h1 r,
        h2 i j hij, h2 i r (lt_trans hij hjr), h2 j r hjr] at h30
      have hdvd8 : 8 ∣ 4 * ∑ l : Fin k, (M l i * M l j * M l r).val := by
        rw [← ZMod.natCast_eq_zero_iff]; simpa using h30
      omega
  · rintro ⟨h1, h2, h3⟩ x
    rw [phasePolyWeight_mod_eight]
    have hs1 : (∑ i : Fin n,
        ((∑ l : Fin k, (M l i).val : ℕ) : ZMod 8) * ((x i).val : ZMod 8)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [(ZMod.natCast_eq_zero_iff _ 8).mpr (h1 i), zero_mul]
    have hs2 : 2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ((∑ l : Fin k, (M l i * M l j).val : ℕ) : ZMod 8) * ((x i * x j).val : ZMod 8)) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      obtain ⟨q, hq⟩ := h2 i j (Finset.mem_filter.mp hj).2
      rw [← mul_assoc, hq, Nat.cast_mul]
      have h8 : (2 : ZMod 8) * (4 : ZMod 8) = 0 := by decide
      calc
        (2 : ZMod 8) * ((4 : ℕ) * (q : ZMod 8)) * ((x i * x j).val : ZMod 8) =
            ((2 : ZMod 8) * 4) * (q : ZMod 8) * ((x i * x j).val : ZMod 8) := by
              push_cast; ring
        _ = 0 := by rw [h8, zero_mul, zero_mul]
    have hs3 : 4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ r ∈ Finset.univ.filter (j < ·),
          ((∑ l : Fin k, (M l i * M l j * M l r).val : ℕ) : ZMod 8) *
            ((x i * x j * x r).val : ZMod 8)) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      obtain ⟨q, hq⟩ := h3 i j r (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hr).2
      rw [← mul_assoc, hq, Nat.cast_mul]
      have h8 : (4 : ZMod 8) * (2 : ZMod 8) = 0 := by decide
      calc
        (4 : ZMod 8) * ((2 : ℕ) * (q : ZMod 8)) * ((x i * x j * x r).val : ZMod 8) =
            ((4 : ZMod 8) * 2) * (q : ZMod 8) * ((x i * x j * x r).val : ZMod 8) := by
              push_cast; ring
        _ = 0 := by rw [h8, zero_mul, zero_mul]
    rw [hs1, hs2, hs3]; ring

/-! ### 6. Example 1.1 (`eq:sn-1-4-matrix`) -/

/-- The `15 × 4` binary matrix whose rows are all `15` nonzero `4`-bitstrings (Example 1.1,
Eq. `eq:sn-1-4-matrix`). -/
def sn14Matrix : Matrix (Fin 15) (Fin 4) (ZMod 2) :=
  Matrix.of fun l i ↦ if Nat.testBit (l.val + 1) (3 - i.val) then 1 else 0

/-- **Example 1.1 (`eq:sn-1-4-matrix`)**: the `15 × 4` matrix of all nonzero `4`-bitstrings is
triorthogonal. -/
theorem isTriorthogonal_sn14Matrix : IsTriorthogonal sn14Matrix := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | (exfalso; revert hij; decide) | decide
  · intro i j r hij hjr
    fin_cases i <;> fin_cases j <;> fin_cases r
    all_goals first | (exfalso; revert hij hjr; decide) | decide

/-- The `15`-gadget spider-nest unitary on `4` qubits (Eq. `eq:sn-1-4`) equals the identity. -/
theorem phaseGadgetUnitary_sn14Matrix : phaseGadgetUnitary sn14Matrix = 1 :=
  (phaseGadgetUnitary_eq_one_iff sn14Matrix).mpr isTriorthogonal_sn14Matrix

end Papers.arxiv_2404_07828
