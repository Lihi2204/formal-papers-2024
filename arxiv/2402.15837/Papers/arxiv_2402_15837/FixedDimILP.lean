module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Jie Xue, "An $O(n \log
   n)$-Time Approximation Scheme for Geometric Many-to-Many Matching", arXiv:2402.15837,
   https://arxiv.org/abs/2402.15837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Simplex.LinearProgram
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Fixed-Dimension Bounded Integer Linear Programming in `O_{m,s}(1)` Time

This module provides a self-contained, unconditional exact solver (under standard Lean axioms) for
bounded integer linear programs of the form
```
  minimize   c ⬝ᵥ x
  subject to A *ᵥ x ≥ b,   0 ≤ x ≤ u,   x ∈ ℕ^s
```
where `A : Matrix (Fin m) (Fin s) ℤ` has entries in `{-1, 0, 1}` (`|A i j| ≤ 1`) and the upper
corner `u` is feasible (`A *ᵥ u ≥ b`), which covers the ILP formulated in Section 3.3
(`main.tex:660-709`).

The algorithm combines two ingredients:
1. **LP relaxation via Bland's Simplex** (`CslibFrontier.Algorithms.Lean.Simplex.LinearProgram`):
   substituting `x' = u - x` gives `0 ≤ x' ≤ u` and `A *ᵥ x' ≤ A *ᵥ u - b` with nonnegative RHS,
   so `slackDictionary` is immediately feasible and bounded, yielding an exact rational LP optimum
   `x* : Fin s → ℚ` in at most `((2s + m).choose (m + s))` pivots (`O_{m,s}(1)` ticks).
2. **Cook–Gerards–Schrijver–Tardos (1986) proximity** (proved via
   `CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution.exists_int_nonneg_mulVec_eq`):
   there exists a globally optimal integer solution `z*` satisfying `‖z* - x*‖_∞ ≤ proxBound m s`,
   where `proxBound m s` depends solely on `m` and `s`. Searching the constant-size integer box
   around `x*` finds a globally optimal integer solution in `ilpTimeConst m s = O_{m,s}(1)` ticks.

## Main definitions

- `proxBound`, `ilpTimeConst`: explicit `O_{m,s}(1)` proximity and running-time bounds.
- `solveBoundedILP`: exact `O_{m,s}(1)`-time solver in `TimeM ℕ (Fin s → ℕ)`.

## Main results

- `exists_int_opt_close_to_lp_opt`: Cook–Gerards–Schrijver–Tardos proximity theorem.
- `solveBoundedILP_spec`: exact global optimality and `O_{m,s}(1)` running time of
  `solveBoundedILP`.
-/

public section

namespace Papers.arxiv_2402_15837

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Simplex
open scoped Nat Matrix

/-! ### Proximity bound via `Matrix.exists_int_nonneg_mulVec_eq` -/

/-- Determinant bound `D(m, N) = N! * (m + 2)^N` for homogeneous `{-1, 0, 1}` systems. -/
private def homogDetBound (m N : ℕ) : ℕ :=
  N ! * (m + 2) ^ N

/-- Cook–Gerards–Schrijver–Tardos proximity radius `B(m, s)` depending only on `m` and `s`. -/
public def proxBound (m s : ℕ) : ℕ :=
  (s + m) * homogDetBound m (s + m)

/-- Key conic extraction lemma: if `M : Matrix (Fin m) (Fin N) ℤ` has entries in `{-1, 0, 1}`,
`u : Fin N → ℚ` satisfies `0 ≤ u` and `M *ᵥ u = 0`, and some coordinate exceeds
`|supp(u)| * D(m, N)`, then there is a nonzero integer vector `0 ≤ p ≤ u` with `M *ᵥ p = 0`. -/
private theorem exists_int_le_of_mulVec_eq_zero {m N : ℕ}
    (M : Matrix (Fin m) (Fin N) ℤ) (hM : ∀ i j, |M i j| ≤ 1)
    (u : Fin N → ℚ) (hu_nn : ∀ k, 0 ≤ u k)
    (hMu : M.map (Int.cast : ℤ → ℚ) *ᵥ u = 0)
    (j₀ : Fin N)
    (hbig : ((Finset.univ.filter fun k : Fin N => u k ≠ 0).card : ℚ) *
      (homogDetBound m N : ℚ) < u j₀) :
    ∃ p : Fin N → ℤ, p ≠ 0 ∧ (∀ k, 0 ≤ p k) ∧ M *ᵥ p = 0 ∧ ∀ k, (p k : ℚ) ≤ u k := by
  classical
  have hmain : ∀ s_card : ℕ, ∀ u : Fin N → ℚ,
      (Finset.univ.filter fun k : Fin N => u k ≠ 0).card ≤ s_card →
      (∀ k, 0 ≤ u k) →
      M.map (Int.cast : ℤ → ℚ) *ᵥ u = 0 →
      ((Finset.univ.filter fun k : Fin N => u k ≠ 0).card : ℚ) *
        (homogDetBound m N : ℚ) < u j₀ →
      ∃ p : Fin N → ℤ, p ≠ 0 ∧ (∀ k, 0 ≤ p k) ∧ M *ᵥ p = 0 ∧ ∀ k, (p k : ℚ) ≤ u k := by
    intro s_card
    induction s_card with
    | zero =>
      intro u hle hu_nn _ hbig'
      have hcard0 : (Finset.univ.filter fun k : Fin N => u k ≠ 0).card = 0 := by omega
      have hpos : 0 < u j₀ := by
        rw [hcard0] at hbig'
        simpa using hbig'
      have hmem : j₀ ∈ Finset.univ.filter fun k : Fin N => u k ≠ 0 := by
        simp [hpos.ne']
      have := Finset.card_pos.mpr ⟨j₀, hmem⟩
      omega
    | succ s_card ih =>
      intro u hle hu_nn hMu' hbig'
      let S : Finset (Fin N) := Finset.univ.filter fun k : Fin N => u k ≠ 0
      have hD_pos : (0 : ℚ) < (homogDetBound m N : ℚ) := by
        unfold homogDetBound
        positivity
      have hu0_pos : 0 < u j₀ := by
        have hnn : (0 : ℚ) ≤ (S.card : ℚ) * (homogDetBound m N : ℚ) := by positivity
        linarith
      have hj₀S : j₀ ∈ S := by simp [S, hu0_pos.ne']
      have hS_card_le : S.card ≤ N := by
        calc S.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ S
          _ = N := Fintype.card_fin N
      -- Build the `(m + 1) × S` integer system: `M|_S *ᵥ y = 0` and `y j₀ = 1`.
      let M' : Matrix (Fin (m + 1)) S ℤ := fun i k =>
        if hi : i.1 < m then M ⟨i.1, hi⟩ k.1
        else if k.1 = j₀ then 1 else 0
      let b' : Fin (m + 1) → ℤ := fun i => if i.1 < m then 0 else 1
      have hM'_bd : ∀ i k, |M' i k| ≤ (1 : ℕ) := by
        intro i k
        simp only [M']
        split_ifs with hi hk
        · exact hM ⟨i.1, hi⟩ k.1
        · norm_num
        · norm_num
      have hb'_bd : ∀ i, |b' i| ≤ (1 : ℕ) := by
        intro i
        simp only [b']
        split_ifs <;> norm_num
      let uS : S → ℚ := fun k => u k.1 / u j₀
      have huS_nn : 0 ≤ uS := fun k => div_nonneg (hu_nn k.1) hu0_pos.le
      have hM'uS : M'.map (Int.cast : ℤ → ℚ) *ᵥ uS = fun i => (b' i : ℚ) := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        by_cases hi : i.1 < m
        · have hb0 : (b' i : ℚ) = 0 := by simp [b', hi]
          have hM'i : ∀ k : S, (M' i k : ℚ) = (M ⟨i.1, hi⟩ k.1 : ℚ) := fun k => by simp [M', hi]
          rw [hb0]
          simp only [hM'i, uS]
          have hrow := congrFun hMu' ⟨i.1, hi⟩
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hrow
          have hsum_S : ∑ k : S, (M ⟨i.1, hi⟩ k.1 : ℚ) * u k.1 =
              ∑ k : Fin N, (M ⟨i.1, hi⟩ k : ℚ) * u k := by
            rw [Finset.sum_coe_sort S (fun k => (M ⟨i.1, hi⟩ k : ℚ) * u k)]
            refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
            simp [hk]
          calc ∑ k : S, (M ⟨i.1, hi⟩ k.1 : ℚ) * (u k.1 / u j₀)
              = (∑ k : S, (M ⟨i.1, hi⟩ k.1 : ℚ) * u k.1) * (u j₀)⁻¹ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by ring
            _ = (∑ k : Fin N, (M ⟨i.1, hi⟩ k : ℚ) * u k) * (u j₀)⁻¹ := by rw [hsum_S]
            _ = 0 * (u j₀)⁻¹ := by rw [hrow]
            _ = 0 := zero_mul _
        · have hb1 : (b' i : ℚ) = 1 := by simp [b', hi]
          have hM'i : ∀ k : S, (M' i k : ℚ) = if k.1 = j₀ then 1 else 0 := fun k => by
            simp only [M', dite_eq_right hi]
            split_ifs <;> simp
          rw [hb1]
          simp only [hM'i]
          have h1 : ∑ k : S, (if k.1 = j₀ then (1 : ℚ) else 0) * uS k = uS ⟨j₀, hj₀S⟩ := by
            rw [Finset.sum_eq_single ⟨j₀, hj₀S⟩]
            · simp
            · intro k _ hne
              have hk : k.1 ≠ j₀ := fun h => hne (Subtype.ext h)
              simp [hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1]
          simp [uS, div_self hu0_pos.ne']
      obtain ⟨d, pS, hd_pos, hpS_nn, hM'pS, hd_bd, hpS_bd⟩ :=
        Matrix.exists_int_nonneg_mulVec_eq (K := ℚ) hM'_bd hb'_bd huS_nn hM'uS
      have hcard_S : Fintype.card S = S.card := Fintype.card_coe S
      have hbd_le : (Fintype.card S)! * (Fintype.card (Fin (m + 1)) * 1 ^ 2 + 1) ^ Fintype.card S ≤
          homogDetBound m N := by
        rw [hcard_S, Fintype.card_fin]
        unfold homogDetBound
        have h1 : S.card ! ≤ N ! := Nat.factorial_le hS_card_le
        have h2 : ((m + 1) * 1 ^ 2 + 1) ^ S.card ≤ (m + 2) ^ N := by
          have heq : (m + 1) * 1 ^ 2 + 1 = m + 2 := by ring
          rw [heq]
          exact Nat.pow_le_pow_right (by omega) hS_card_le
        exact Nat.mul_le_mul h1 h2
      -- Extend `pS` to `p : Fin N → ℤ` by `0` outside `S`.
      let p : Fin N → ℤ := fun k => if hk : k ∈ S then pS ⟨k, hk⟩ else 0
      have hp_nn : ∀ k, 0 ≤ p k := fun k => by
        simp only [p]
        split_ifs with hk
        · exact hpS_nn ⟨k, hk⟩
        · exact le_rfl
      have hp_le_D : ∀ k, p k ≤ (homogDetBound m N : ℤ) := fun k => by
        simp only [p]
        split_ifs with hk
        · exact (hpS_bd ⟨k, hk⟩).trans (by exact_mod_cast hbd_le)
        · exact Nat.cast_nonneg _
      have hp_j₀ : p j₀ = d := by
        have hlast := congrFun hM'pS ⟨m, Nat.lt_succ_self m⟩
        simp only [Matrix.mulVec, dotProduct, M', b', Pi.smul_apply, smul_eq_mul,
          lt_irrefl, ↓reduceDIte, ↓reduceIte, mul_one] at hlast
        have h1 : ∑ k : S, (if k.1 = j₀ then (1 : ℤ) else 0) * pS k = pS ⟨j₀, hj₀S⟩ := by
          rw [Finset.sum_eq_single ⟨j₀, hj₀S⟩]
          · simp
          · intro k _ hne
            have hk : k.1 ≠ j₀ := fun h => hne (Subtype.ext h)
            simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1] at hlast
        simp [p, hj₀S, hlast]
      have hp_ne : p ≠ 0 := fun h => by
        have h0 := congrFun h j₀
        simp only [Pi.zero_apply, hp_j₀] at h0
        omega
      have hMp : M *ᵥ p = 0 := by
        funext i
        have hrow := congrFun hM'pS ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        simp only [Matrix.mulVec, dotProduct, M', b', Pi.smul_apply, smul_eq_mul,
          i.2, ↓reduceDIte, ↓reduceIte, mul_zero] at hrow
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have hsum_eq : ∑ k : Fin N, M i k * p k = ∑ k : S, M i k.1 * pS k := by
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => by simp [p, hk])]
          rw [← Finset.sum_coe_sort S (fun k => M i k * p k)]
          refine Finset.sum_congr rfl fun k _ => by simp [p, k.2]
        rw [hsum_eq]
        exact hrow
      by_cases hle_u : ∀ k, (p k : ℚ) ≤ u k
      · exact ⟨p, hp_ne, hp_nn, hMp, hle_u⟩
      · -- Some coordinate has `u k < p k`; subtract `t • p` to shrink support!
        push Not at hle_u
        obtain ⟨k_bad, hk_bad⟩ := hle_u
        let P : Finset (Fin N) := S.filter fun k => 0 < p k
        have hk_bad_P : k_bad ∈ P := by
          have hp_pos : (0 : ℚ) < (p k_bad : ℚ) := (hu_nn k_bad).trans_lt hk_bad
          have hp_pos_z : 0 < p k_bad := by exact_mod_cast hp_pos
          have hkS : k_bad ∈ S := by
            by_contra hnot
            simp [p, hnot] at hp_pos_z
          exact Finset.mem_filter.mpr ⟨hkS, hp_pos_z⟩
        have hP_ne : P.Nonempty := ⟨k_bad, hk_bad_P⟩
        let t : ℚ := P.inf' hP_ne fun k => u k / (p k : ℚ)
        obtain ⟨k_star, hk_star_P, ht_eq⟩ :=
          Finset.exists_mem_eq_inf' hP_ne fun k => u k / (p k : ℚ)
        have ht_le : ∀ k ∈ P, t ≤ u k / (p k : ℚ) := fun k hk => Finset.inf'_le _ hk
        have ht_lt_one : t < 1 := by
          have hp_pos : (0 : ℚ) < (p k_bad : ℚ) := by
            exact_mod_cast (Finset.mem_filter.mp hk_bad_P).2
          have h1 : u k_bad / (p k_bad : ℚ) < 1 := (div_lt_one hp_pos).mpr hk_bad
          exact (ht_le k_bad hk_bad_P).trans_lt h1
        have ht_pos : 0 < t := by
          change 0 < P.inf' hP_ne fun k => u k / (p k : ℚ)
          rw [ht_eq]
          have hks_S := (Finset.mem_filter.mp hk_star_P).1
          have hks_p := (Finset.mem_filter.mp hk_star_P).2
          have hu_ne : u k_star ≠ 0 := (Finset.mem_filter.mp hks_S).2
          have hu_pos : 0 < u k_star := lt_of_le_of_ne (hu_nn k_star) (Ne.symm hu_ne)
          exact div_pos hu_pos (by exact_mod_cast hks_p)
        let u' : Fin N → ℚ := fun k => u k - t * (p k : ℚ)
        have hu'_le_u : ∀ k, u' k ≤ u k := fun k => by
          have hp_nn_q : (0 : ℚ) ≤ (p k : ℚ) := by exact_mod_cast hp_nn k
          have : 0 ≤ t * (p k : ℚ) := mul_nonneg ht_pos.le hp_nn_q
          simp only [u']; linarith
        have hu'_nn : ∀ k, 0 ≤ u' k := fun k => by
          simp only [u']
          by_cases hkP : k ∈ P
          · have hp_pos : (0 : ℚ) < (p k : ℚ) := by
              exact_mod_cast (Finset.mem_filter.mp hkP).2
            have hle' := (le_div_iff₀ hp_pos).mp (ht_le k hkP)
            linarith
          · have hp0 : p k = 0 := by
              by_cases hkS : k ∈ S
              · have hnotpos : ¬(0 < p k) := fun h => hkP (Finset.mem_filter.mpr ⟨hkS, h⟩)
                have hnn := hp_nn k
                omega
              · simp [p, hkS]
            simp [hp0, hu_nn k]
        have hMu'_new : M.map (Int.cast : ℤ → ℚ) *ᵥ u' = 0 := by
          have hMp_q : M.map (Int.cast : ℤ → ℚ) *ᵥ (fun k => (p k : ℚ)) = 0 := by
            funext i
            have hrow := congrFun hMp i
            have hmap := (Int.castRingHom ℚ).map_mulVec M p i
            simpa [Function.comp_def, hrow] using hmap.symm
          have hu'_eq : u' = u - t • (fun k => (p k : ℚ)) := by
            funext k; simp [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [hu'_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hMu', hMp_q, smul_zero, sub_zero]
        let S' : Finset (Fin N) := Finset.univ.filter fun k : Fin N => u' k ≠ 0
        have hS'_sub : S' ⊆ S.erase k_star := by
          intro k hk
          rw [Finset.mem_filter] at hk
          rw [Finset.mem_erase]
          refine ⟨?_, ?_⟩
          · intro hkeq
            subst hkeq
            apply hk.2
            have hks_p : (0 : ℚ) < (p k : ℚ) := by
              exact_mod_cast (Finset.mem_filter.mp hk_star_P).2
            change u k - (P.inf' hP_ne fun j => u j / (p j : ℚ)) * (p k : ℚ) = 0
            rw [ht_eq, div_mul_cancel₀ _ hks_p.ne', sub_self]
          · by_contra hkS
            apply hk.2
            have hu0 : u k = 0 := by
              simpa [S] using hkS
            have hp0 : p k = 0 := by simp [p, hkS]
            simp [u', hu0, hp0]
        have hk_star_S : k_star ∈ S := (Finset.mem_filter.mp hk_star_P).1
        have hS'_card : S'.card + 1 ≤ S.card := by
          have h1 : S'.card ≤ (S.erase k_star).card := Finset.card_le_card hS'_sub
          have h2 := Finset.card_erase_add_one hk_star_S
          omega
        have hbig_new : (S'.card : ℚ) * (homogDetBound m N : ℚ) < u' j₀ := by
          have hp_j₀_le : (p j₀ : ℚ) ≤ (homogDetBound m N : ℚ) := by
            exact_mod_cast hp_le_D j₀
          have hp_j₀_pos : (0 : ℚ) < (p j₀ : ℚ) := by
            rw [hp_j₀]; exact_mod_cast hd_pos
          have htp : t * (p j₀ : ℚ) < (homogDetBound m N : ℚ) := by
            calc t * (p j₀ : ℚ) < 1 * (p j₀ : ℚ) := mul_lt_mul_of_pos_right ht_lt_one hp_j₀_pos
              _ = (p j₀ : ℚ) := one_mul _
              _ ≤ (homogDetBound m N : ℚ) := hp_j₀_le
          have hS'_cast : (S'.card : ℚ) + 1 ≤ (S.card : ℚ) := by exact_mod_cast hS'_card
          have h1 : ((S'.card : ℚ) + 1) * (homogDetBound m N : ℚ) ≤
              (S.card : ℚ) * (homogDetBound m N : ℚ) :=
            mul_le_mul_of_nonneg_right hS'_cast hD_pos.le
          simp only [u']
          linarith
        have hS'_le_sc : (Finset.univ.filter fun k : Fin N => u' k ≠ 0).card ≤ s_card := by
          have h1 : S'.card = (Finset.univ.filter fun k : Fin N => u' k ≠ 0).card := rfl
          have h2 : S.card = (Finset.univ.filter fun k : Fin N => u k ≠ 0).card := rfl
          omega
        obtain ⟨q, hq_ne, hq_nn, hMq, hq_le⟩ := ih u' hS'_le_sc hu'_nn hMu'_new hbig_new
        exact ⟨q, hq_ne, hq_nn, hMq, fun k => (hq_le k).trans (hu'_le_u k)⟩
  exact hmain (Finset.univ.filter fun k : Fin N => u k ≠ 0).card u le_rfl hu_nn hMu hbig

/-- **Cook–Gerards–Schrijver–Tardos (1986) proximity theorem** for bounded `{-1, 0, 1}` ILPs:
if `x* : Fin s → ℚ` minimizes `c ⬝ᵥ x` over `{0 ≤ x ≤ u, A *ᵥ x ≥ b}` and `u` is feasible, then
there exists a globally optimal integer solution `z* : Fin s → ℕ` within `L_∞`-distance
`proxBound m s` of `x*`. -/
theorem exists_int_opt_close_to_lp_opt {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) ℤ) (hA : ∀ i j, |A i j| ≤ 1)
    (b : Fin m → ℤ) (u : Fin s → ℕ) (c : Fin s → ℤ)
    (hu_feas : ∀ i : Fin m, b i ≤ ∑ j : Fin s, A i j * (u j : ℤ))
    (xstar : Fin s → ℚ)
    (hx_nn : ∀ j : Fin s, 0 ≤ xstar j)
    (hx_le : ∀ j : Fin s, xstar j ≤ (u j : ℚ))
    (hx_feas : ∀ i : Fin m, (b i : ℚ) ≤ ∑ j : Fin s, (A i j : ℚ) * xstar j)
    (hx_opt : ∀ x : Fin s → ℚ, (∀ j, 0 ≤ x j) → (∀ j, x j ≤ (u j : ℚ)) →
      (∀ i, (b i : ℚ) ≤ ∑ j, (A i j : ℚ) * x j) →
      ∑ j : Fin s, (c j : ℚ) * xstar j ≤ ∑ j : Fin s, (c j : ℚ) * x j) :
    ∃ zstar : Fin s → ℕ,
      (∀ j, zstar j ≤ u j) ∧
      (∀ i, b i ≤ ∑ j, A i j * (zstar j : ℤ)) ∧
      (∀ z : Fin s → ℕ, (∀ j, z j ≤ u j) → (∀ i, b i ≤ ∑ j, A i j * (z j : ℤ)) →
        ∑ j, c j * (zstar j : ℤ) ≤ ∑ j, c j * (z j : ℤ)) ∧
      ∀ j : Fin s, |(zstar j : ℚ) - xstar j| ≤ (proxBound m s : ℚ) := by
  classical
  -- Finite set of all feasible integer solutions in `∏_j {0, ..., u j}`.
  let box : Finset (Fin s → ℕ) := Fintype.piFinset fun j => Finset.range (u j + 1)
  let feas : Finset (Fin s → ℕ) := box.filter fun z =>
    ∀ i : Fin m, b i ≤ ∑ j : Fin s, A i j * (z j : ℤ)
  have hu_mem : u ∈ feas := by
    rw [Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (Nat.lt_succ_self _), hu_feas⟩
  have hfeas_ne : feas.Nonempty := ⟨u, hu_mem⟩
  let optVal : ℤ := feas.inf' hfeas_ne fun z => ∑ j : Fin s, c j * (z j : ℤ)
  let optSet : Finset (Fin s → ℕ) := feas.filter fun z => ∑ j : Fin s, c j * (z j : ℤ) = optVal
  have hoptSet_ne : optSet.Nonempty := by
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := Finset.exists_mem_eq_inf' hfeas_ne fun z =>
      ∑ j : Fin s, c j * (z j : ℤ)
    exact ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, hz₀_eq.symm⟩⟩
  -- Pick an optimal integer solution `zstar` minimizing `L_1`-distance to `xstar`.
  obtain ⟨zstar, hzstar_mem, hzstar_min⟩ :=
    Finset.exists_min_image optSet (fun z => ∑ j : Fin s, |(z j : ℚ) - xstar j|) hoptSet_ne
  have hzstar_feas := Finset.mem_filter.mp hzstar_mem
  have hzstar_box := Finset.mem_filter.mp hzstar_feas.1
  have hzstar_le_u : ∀ j, zstar j ≤ u j := fun j =>
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hzstar_box.1 j))
  have hzstar_row : ∀ i, b i ≤ ∑ j, A i j * (zstar j : ℤ) := hzstar_box.2
  have hzstar_opt : ∀ z : Fin s → ℕ, (∀ j, z j ≤ u j) →
      (∀ i, b i ≤ ∑ j, A i j * (z j : ℤ)) →
      ∑ j, c j * (zstar j : ℤ) ≤ ∑ j, c j * (z j : ℤ) := by
    intro z hzu hzrow
    have hz_mem : z ∈ feas := by
      rw [Finset.mem_filter]
      exact ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (Nat.lt_succ_of_le (hzu j)),
        hzrow⟩
    rw [hzstar_feas.2]
    exact Finset.inf'_le (fun z' => ∑ j, c j * (z' j : ℤ)) hz_mem
  refine ⟨zstar, hzstar_le_u, hzstar_row, hzstar_opt, ?_⟩
  by_contra hfar
  push Not at hfar
  obtain ⟨j₀, hj₀_far⟩ := hfar
  -- Sign vectors `σ` (variables) and `τ` (rows).
  let σ : Fin s → ℤ := fun j => if xstar j ≤ (zstar j : ℚ) then 1 else -1
  let w : Fin s → ℚ := fun j => (σ j : ℚ) * ((zstar j : ℚ) - xstar j)
  let diffRow : Fin m → ℚ := fun i =>
    ∑ j : Fin s, (A i j : ℚ) * ((zstar j : ℚ) - xstar j)
  let τ : Fin m → ℤ := fun i => if 0 ≤ diffRow i then 1 else -1
  let r : Fin m → ℚ := fun i => (τ i : ℚ) * diffRow i
  have hσ_sq : ∀ j, (σ j : ℚ) * (σ j : ℚ) = 1 := fun j => by
    simp only [σ]; split_ifs <;> norm_num
  have hτ_sq : ∀ i, (τ i : ℚ) * (τ i : ℚ) = 1 := fun i => by
    simp only [τ]; split_ifs <;> norm_num
  have hw_eq_abs : ∀ j, w j = |(zstar j : ℚ) - xstar j| := fun j => by
    simp only [w, σ]
    split_ifs with h
    · rw [Int.cast_one, one_mul, abs_of_nonneg (by linarith)]
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, abs_of_neg (by linarith)]
  have hr_eq_abs : ∀ i, r i = |diffRow i| := fun i => by
    simp only [r, τ]
    split_ifs with h
    · rw [Int.cast_one, one_mul, abs_of_nonneg h]
    · rw [Int.cast_neg, Int.cast_one, neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  -- Homogeneous `m × (s + m)` matrix `M` with entries in `{-1, 0, 1}`.
  let M : Matrix (Fin m) (Fin (s + m)) ℤ := fun i =>
    Fin.addCases (fun j => A i j * σ j) (fun k => if i = k then -τ i else 0)
  have hM_bd : ∀ i k, |M i k| ≤ (1 : ℕ) := by
    intro i k
    refine Fin.addCases (fun j => ?_) (fun l => ?_) k
    · simp only [M, Fin.addCases_left, abs_mul]
      have h1 : |σ j| = 1 := by simp only [σ]; split_ifs <;> norm_num
      rw [h1, mul_one]
      exact hA i j
    · simp only [M, Fin.addCases_right]
      split_ifs
      · simp only [abs_neg, τ]; split_ifs <;> norm_num
      · norm_num
  let wr : Fin (s + m) → ℚ := Fin.append w r
  have hwr_nn : ∀ k, 0 ≤ wr k := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun l => ?_) k
    · simp [wr, hw_eq_abs]
    · simp [wr, hr_eq_abs]
  have hMwr : M.map (Int.cast : ℤ → ℚ) *ᵥ wr = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [Fin.sum_univ_add]
    have hleft : ∑ j : Fin s, (M i (Fin.castAdd m j) : ℚ) * wr (Fin.castAdd m j) = diffRow i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [M, wr, Fin.addCases_left, Fin.append_left, Int.cast_mul, w]
      calc (A i j : ℚ) * (σ j : ℚ) * ((σ j : ℚ) * ((zstar j : ℚ) - xstar j))
          = (A i j : ℚ) * ((σ j : ℚ) * (σ j : ℚ)) * ((zstar j : ℚ) - xstar j) := by ring
        _ = (A i j : ℚ) * ((zstar j : ℚ) - xstar j) := by rw [hσ_sq j, mul_one]
    have hright : ∑ l : Fin m, (M i (Fin.natAdd s l) : ℚ) * wr (Fin.natAdd s l) = -diffRow i := by
      rw [Finset.sum_eq_single i]
      · simp only [M, wr, Fin.addCases_right, Fin.append_right, ↓reduceIte, Int.cast_neg, r]
        calc -(τ i : ℚ) * ((τ i : ℚ) * diffRow i)
            = -((τ i : ℚ) * (τ i : ℚ)) * diffRow i := by ring
          _ = -diffRow i := by rw [hτ_sq i]; ring
      · intro l _ hli
        simp [M, Ne.symm hli]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hleft, hright, add_neg_cancel]
  have hbig : ((Finset.univ.filter fun k : Fin (s + m) => wr k ≠ 0).card : ℚ) *
      (homogDetBound m (s + m) : ℚ) < wr (Fin.castAdd m j₀) := by
    have hc : (Finset.univ.filter fun k : Fin (s + m) => wr k ≠ 0).card ≤ s + m := by
      calc (Finset.univ.filter fun k : Fin (s + m) => wr k ≠ 0).card
          ≤ (Finset.univ : Finset (Fin (s + m))).card := Finset.card_le_univ _
        _ = s + m := Fintype.card_fin (s + m)
    have hD_nn : (0 : ℚ) ≤ (homogDetBound m (s + m) : ℚ) := Nat.cast_nonneg _
    have h1 : ((Finset.univ.filter fun k : Fin (s + m) => wr k ≠ 0).card : ℚ) *
        (homogDetBound m (s + m) : ℚ) ≤ (proxBound m s : ℚ) := by
      unfold proxBound
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD_nn
    have h2 : wr (Fin.castAdd m j₀) = |(zstar j₀ : ℚ) - xstar j₀| := by
      simp [wr, hw_eq_abs]
    linarith
  obtain ⟨p, hp_ne, hp_nn, hMp, hp_le⟩ :=
    exists_int_le_of_mulVec_eq_zero M hM_bd wr hwr_nn hMwr (Fin.castAdd m j₀) hbig
  -- Extract nonzero sign-consistent integer step `v : Fin s → ℤ`.
  let v : Fin s → ℤ := fun j => σ j * p (Fin.castAdd m j)
  let pr : Fin m → ℤ := fun i => p (Fin.natAdd s i)
  have hAv_eq : ∀ i : Fin m, ∑ j : Fin s, A i j * v j = τ i * pr i := by
    intro i
    have hrow := congrFun hMp i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [Fin.sum_univ_add] at hrow
    have hleft : ∑ j : Fin s, M i (Fin.castAdd m j) * p (Fin.castAdd m j) =
        ∑ j : Fin s, A i j * v j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [M, v, mul_assoc]
    have hright : ∑ l : Fin m, M i (Fin.natAdd s l) * p (Fin.natAdd s l) = -(τ i * pr i) := by
      rw [Finset.sum_eq_single i]
      · simp [M, pr]
      · intro l _ hli; simp [M, Ne.symm hli]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hleft, hright] at hrow
    linarith
  have hv_ne : ∃ j : Fin s, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hp_ne
    funext k
    refine Fin.addCases (fun j => ?_) (fun i => ?_) k
    · have hj := hall j
      simp only [v] at hj
      have hσ_ne : σ j ≠ 0 := by simp only [σ]; split_ifs <;> norm_num
      exact (mul_eq_zero.mp hj).resolve_left hσ_ne
    · have hrow := hAv_eq i
      have hsum0 : ∑ j : Fin s, A i j * v j = 0 := by
        refine Finset.sum_eq_zero fun j _ => by simp [hall j]
      rw [hsum0] at hrow
      have hτ_ne : τ i ≠ 0 := by simp only [τ]; split_ifs <;> norm_num
      exact (mul_eq_zero.mp hrow.symm).resolve_left hτ_ne
  -- Coordinate bracket: `v j` moves monotonically from `xstar j` toward `zstar j`.
  have hv_coord_bracket : ∀ j : Fin s,
      0 ≤ xstar j + (v j : ℚ) ∧ xstar j + (v j : ℚ) ≤ (u j : ℚ) ∧
      0 ≤ (zstar j : ℤ) - v j ∧ (zstar j : ℤ) - v j ≤ (u j : ℤ) ∧
      |((zstar j : ℚ) - (v j : ℚ)) - xstar j| = |(zstar j : ℚ) - xstar j| - |(v j : ℚ)| := by
    intro j
    have hp_j_nn : (0 : ℚ) ≤ (p (Fin.castAdd m j) : ℚ) := by exact_mod_cast hp_nn (Fin.castAdd m j)
    have hp_j_le : (p (Fin.castAdd m j) : ℚ) ≤ w j := by
      simpa [wr] using hp_le (Fin.castAdd m j)
    have hzu_q : (zstar j : ℚ) ≤ (u j : ℚ) := by exact_mod_cast hzstar_le_u j
    have hz_nn_q : (0 : ℚ) ≤ (zstar j : ℚ) := Nat.cast_nonneg _
    by_cases hxz : xstar j ≤ (zstar j : ℚ)
    · have hv_eq : (v j : ℚ) = (p (Fin.castAdd m j) : ℚ) := by simp [v, σ, hxz]
      have hw_val : w j = (zstar j : ℚ) - xstar j := by simp [w, σ, hxz]
      have hv_nn : 0 ≤ (v j : ℚ) := by linarith
      have hv_le : (v j : ℚ) ≤ (zstar j : ℚ) - xstar j := by linarith
      have hzv_nn_q : (0 : ℚ) ≤ ((zstar j : ℤ) - v j : ℤ) := by push_cast; linarith [hx_nn j]
      have hzv_le_q : (((zstar j : ℤ) - v j : ℤ) : ℚ) ≤ (u j : ℚ) := by push_cast; linarith
      refine ⟨by linarith [hx_nn j], by linarith, by exact_mod_cast hzv_nn_q,
        by exact_mod_cast hzv_le_q, ?_⟩
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg hv_nn]
      ring
    · have hv_eq : (v j : ℚ) = -(p (Fin.castAdd m j) : ℚ) := by simp [v, σ, hxz]
      have hw_val : w j = xstar j - (zstar j : ℚ) := by simp [w, σ, hxz]
      have hv_np : (v j : ℚ) ≤ 0 := by linarith
      have hv_ge : (zstar j : ℚ) - xstar j ≤ (v j : ℚ) := by linarith
      have hzv_nn_q : (0 : ℚ) ≤ ((zstar j : ℤ) - v j : ℤ) := by push_cast; linarith
      have hzv_le_q : (((zstar j : ℤ) - v j : ℤ) : ℚ) ≤ (u j : ℚ) := by
        push_cast; linarith [hx_le j]
      refine ⟨by linarith, by linarith [hx_le j], by exact_mod_cast hzv_nn_q,
        by exact_mod_cast hzv_le_q, ?_⟩
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos hv_np]
      ring
  -- Row bracket: `(A *ᵥ v) i` moves monotonically from `(A *ᵥ xstar) i` toward `(A *ᵥ zstar) i`.
  have hv_row_bracket : ∀ i : Fin m,
      (b i : ℚ) ≤ ∑ j : Fin s, (A i j : ℚ) * (xstar j + (v j : ℚ)) ∧
      b i ≤ ∑ j : Fin s, A i j * ((zstar j : ℤ) - v j) := by
    intro i
    have hpr_nn : (0 : ℚ) ≤ (pr i : ℚ) := by exact_mod_cast hp_nn (Fin.natAdd s i)
    have hpr_le : (pr i : ℚ) ≤ r i := by simpa [wr, pr] using hp_le (Fin.natAdd s i)
    have hAv_q : ∑ j : Fin s, (A i j : ℚ) * (v j : ℚ) = (τ i : ℚ) * (pr i : ℚ) := by
      have h := congrArg (Int.cast (R := ℚ)) (hAv_eq i)
      push_cast at h
      exact h
    have hsum_plus : ∑ j : Fin s, (A i j : ℚ) * (xstar j + (v j : ℚ)) =
        (∑ j : Fin s, (A i j : ℚ) * xstar j) + ∑ j : Fin s, (A i j : ℚ) * (v j : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_minus_q : (∑ j : Fin s, (A i j : ℚ) * ((zstar j : ℚ) - (v j : ℚ))) =
        (∑ j : Fin s, (A i j : ℚ) * (zstar j : ℚ)) - ∑ j : Fin s, (A i j : ℚ) * (v j : ℚ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hdiff_split : diffRow i =
        (∑ j : Fin s, (A i j : ℚ) * (zstar j : ℚ)) - ∑ j : Fin s, (A i j : ℚ) * xstar j := by
      simp only [diffRow, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hz_row_q : (b i : ℚ) ≤ ∑ j : Fin s, (A i j : ℚ) * (zstar j : ℚ) := by
      have h := hzstar_row i
      exact_mod_cast h
    have hx_row_q : (b i : ℚ) ≤ ∑ j : Fin s, (A i j : ℚ) * xstar j := hx_feas i
    have hboth : (b i : ℚ) ≤ ∑ j : Fin s, (A i j : ℚ) * (xstar j + (v j : ℚ)) ∧
        (b i : ℚ) ≤ ∑ j : Fin s, (A i j : ℚ) * ((zstar j : ℚ) - (v j : ℚ)) := by
      by_cases h0 : 0 ≤ diffRow i
      · have hτ1 : (τ i : ℚ) = 1 := by simp [τ, h0]
        have hr_val : r i = diffRow i := by simp [r, τ, h0]
        rw [hsum_plus, hsum_minus_q, hAv_q, hτ1, one_mul]
        constructor <;> linarith
      · have hτm : (τ i : ℚ) = -1 := by simp [τ, h0]
        have hr_val : r i = -diffRow i := by simp [r, τ, h0]
        rw [hsum_plus, hsum_minus_q, hAv_q, hτm, neg_one_mul]
        constructor <;> linarith
    refine ⟨hboth.1, ?_⟩
    have hcast : ((b i : ℤ) : ℚ) ≤ ((∑ j : Fin s, A i j * ((zstar j : ℤ) - v j) : ℤ) : ℚ) := by
      push_cast
      exact hboth.2
    exact_mod_cast hcast
  -- LP optimality of `xstar` forces `c ⬝ᵥ v ≥ 0`.
  have hcv_nn : 0 ≤ ∑ j : Fin s, c j * v j := by
    have hlp := hx_opt (fun j => xstar j + (v j : ℚ))
      (fun j => (hv_coord_bracket j).1)
      (fun j => (hv_coord_bracket j).2.1)
      (fun i => (hv_row_bracket i).1)
    have hsum : ∑ j : Fin s, (c j : ℚ) * (xstar j + (v j : ℚ)) =
        (∑ j : Fin s, (c j : ℚ) * xstar j) + ∑ j : Fin s, (c j : ℚ) * (v j : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum] at hlp
    have hq : (0 : ℚ) ≤ ((∑ j : Fin s, c j * v j : ℤ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hq
  -- Construct `z' = zstar - v ∈ optSet` strictly closer to `xstar` than `zstar`!
  let z' : Fin s → ℕ := fun j => ((zstar j : ℤ) - v j).toNat
  have hz'_cast : ∀ j : Fin s, (z' j : ℤ) = (zstar j : ℤ) - v j := fun j =>
    Int.toNat_of_nonneg (hv_coord_bracket j).2.2.1
  have hz'_le_u : ∀ j : Fin s, z' j ≤ u j := fun j => by
    have h1 : (z' j : ℤ) ≤ (u j : ℤ) := by
      rw [hz'_cast j]; exact (hv_coord_bracket j).2.2.2.1
    exact_mod_cast h1
  have hz'_row : ∀ i : Fin m, b i ≤ ∑ j : Fin s, A i j * (z' j : ℤ) := fun i => by
    have h1 := (hv_row_bracket i).2
    simpa only [hz'_cast] using h1
  have hz'_feas : z' ∈ feas := by
    rw [Finset.mem_filter]
    exact ⟨Fintype.mem_piFinset.mpr fun j => Finset.mem_range.mpr (Nat.lt_succ_of_le (hz'_le_u j)),
      hz'_row⟩
  have hz'_obj : ∑ j : Fin s, c j * (z' j : ℤ) = optVal := by
    apply le_antisymm
    · rw [← hzstar_feas.2]
      have hdiff : ∑ j : Fin s, c j * (z' j : ℤ) =
          (∑ j : Fin s, c j * (zstar j : ℤ)) - ∑ j : Fin s, c j * v j := by
        simp only [hz'_cast, mul_sub, Finset.sum_sub_distrib]
      linarith
    · exact Finset.inf'_le (fun z => ∑ j, c j * (z j : ℤ)) hz'_feas
  have hz'_optSet : z' ∈ optSet := Finset.mem_filter.mpr ⟨hz'_feas, hz'_obj⟩
  have hdist_le : ∑ j : Fin s, |(zstar j : ℚ) - xstar j| ≤ ∑ j : Fin s, |(z' j : ℚ) - xstar j| :=
    hzstar_min z' hz'_optSet
  have hdist_eq : ∑ j : Fin s, |(z' j : ℚ) - xstar j| =
      (∑ j : Fin s, |(zstar j : ℚ) - xstar j|) - ∑ j : Fin s, |(v j : ℚ)| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz'_q : (z' j : ℚ) = (zstar j : ℚ) - (v j : ℚ) := by
      have h := congrArg (Int.cast (R := ℚ)) (hz'_cast j)
      simpa using h
    rw [hz'_q]
    exact (hv_coord_bracket j).2.2.2.2
  obtain ⟨j₁, hj₁_ne⟩ := hv_ne
  have hv_sum_pos : (0 : ℚ) < ∑ j : Fin s, |(v j : ℚ)| := by
    have hpos : (0 : ℚ) < |(v j₁ : ℚ)| := abs_pos.mpr (by exact_mod_cast hj₁_ne)
    have hle := Finset.single_le_sum (f := fun j : Fin s => |(v j : ℚ)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j₁)
    linarith
  linarith

/-! ### Exact `O_{m,s}(1)`-time bounded ILP solver in `TimeM ℕ` -/

/-- Explicit `O_{m,s}(1)` time constant for `solveBoundedILP` (independent of `b`, `u`, `c`). -/
public def ilpTimeConst (m s : ℕ) : ℕ :=
  ((s + (m + s)).choose (m + s) + 1) * (2 * s + m + 1) ^ 2 +
    (2 * proxBound m s + 3) ^ s * (s * m + s + 1)

/-- `ilpTimeConst m s` is monotone in both `m` and `s`. -/
theorem ilpTimeConst_mono {m₁ m₂ s₁ s₂ : ℕ} (hm : m₁ ≤ m₂) (hs : s₁ ≤ s₂) :
    ilpTimeConst m₁ s₁ ≤ ilpTimeConst m₂ s₂ := by
  unfold ilpTimeConst
  have hch : (s₁ + (m₁ + s₁)).choose (m₁ + s₁) ≤ (s₂ + (m₂ + s₂)).choose (m₂ + s₂) := by
    calc (s₁ + (m₁ + s₁)).choose (m₁ + s₁)
        ≤ (s₂ + (m₁ + s₁)).choose (m₁ + s₁) := Nat.choose_le_choose _ (by omega)
      _ = (s₂ + (m₁ + s₁)).choose s₂ := by
          rw [Nat.add_comm s₂ (m₁ + s₁), Nat.choose_symm_add]
      _ ≤ (s₂ + (m₂ + s₂)).choose s₂ := Nat.choose_le_choose _ (by omega)
      _ = (s₂ + (m₂ + s₂)).choose (m₂ + s₂) := by
          rw [Nat.add_comm s₂ (m₂ + s₂), Nat.choose_symm_add]
  have hsq : (2 * s₁ + m₁ + 1) ^ 2 ≤ (2 * s₂ + m₂ + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hprox : proxBound m₁ s₁ ≤ proxBound m₂ s₂ := by
    unfold proxBound
    refine Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.factorial_le (by omega)) ?_)
    calc (m₁ + 2) ^ (s₁ + m₁)
        ≤ (m₂ + 2) ^ (s₁ + m₁) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (m₂ + 2) ^ (s₂ + m₂) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : (2 * proxBound m₁ s₁ + 3) ^ s₁ ≤ (2 * proxBound m₂ s₂ + 3) ^ s₂ :=
    calc (2 * proxBound m₁ s₁ + 3) ^ s₁
        ≤ (2 * proxBound m₂ s₂ + 3) ^ s₁ := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * proxBound m₂ s₂ + 3) ^ s₂ := Nat.pow_le_pow_right (by omega) hs
  have hlin : s₁ * m₁ + s₁ + 1 ≤ s₂ * m₂ + s₂ + 1 := by
    have := Nat.mul_le_mul hs hm
    omega
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) hsq) (Nat.mul_le_mul hpow hlin)

/-- Build the LP relaxation matrix `A_lp = [A; I_s]` for `x' = u - x`. -/
private def lpMatrix {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℤ) :
    Matrix (Fin (m + s)) (Fin s) ℚ :=
  Fin.addCases (fun i j => (A i j : ℚ)) (fun k j => if k = j then 1 else 0)

/-- Build the LP relaxation RHS `b_lp = [A *ᵥ u - b; u]` for `x' = u - x`. -/
private def lpRhs {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℤ) (b : Fin m → ℤ) (u : Fin s → ℕ) :
    Fin (m + s) → ℚ :=
  Fin.append (fun i => (∑ j : Fin s, (A i j : ℚ) * (u j : ℚ)) - (b i : ℚ)) (fun j => (u j : ℚ))

/-- Pure constant-size integer box enumeration around `xstar` for `solveBoundedILP`. -/
private noncomputable def searchBox {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) ℤ) (b : Fin m → ℤ) (u : Fin s → ℕ) (c : Fin s → ℤ)
    (xstar : Fin s → ℚ) : Fin s → ℕ :=
  let B := proxBound m s
  let width := 2 * B + 3
  let offsets : List (Fin s → Fin width) := (Finset.univ : Finset (Fin s → Fin width)).toList
  let isFeas (y : Fin s → ℕ) : Bool :=
    decide ((∀ j : Fin s, y j ≤ u j) ∧ (∀ i : Fin m, b i ≤ ∑ j : Fin s, A i j * (y j : ℤ)))
  let obj (y : Fin s → ℕ) : ℤ := ∑ j : Fin s, c j * (y j : ℤ)
  offsets.foldl (fun (cur : Fin s → ℕ) (δ : Fin s → Fin width) =>
    let y : Fin s → ℕ := fun j => (⌊xstar j⌋ - (B : ℤ) - 1 + ((δ j).1 : ℤ)).toNat
    if isFeas y && decide (obj y < obj cur) then y else cur) u

/-- **Exact fixed-dimension bounded ILP solver in `O_{m,s}(1)` ticks**:
solves `min {c ⬝ᵥ x | A *ᵥ x ≥ b, 0 ≤ x ≤ u, x ∈ ℕ^s}` via Bland's Simplex on `x' = u - x`
followed by constant-size integer box enumeration within `proxBound m s` of the LP optimum. -/
public noncomputable def solveBoundedILP {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) ℤ) (b : Fin m → ℤ) (u : Fin s → ℕ) (c : Fin s → ℤ) :
    TimeM ℕ (Fin s → ℕ) := do
  -- Phase 1: Bland's Simplex (`≤ (2s + m choose (m + s))` pivots, each `O((2s + m)^2)` work).
  TimeM.tick (((s + (m + s)).choose (m + s) + 1) * (2 * s + m + 1) ^ 2)
  let A_lp := lpMatrix A
  let b_lp := lpRhs A b u
  let c_q : Fin s → ℚ := fun j => (c j : ℚ)
  let xstar : Fin s → ℚ :=
    match (slackDictionary A_lp b_lp c_q).simplex with
    | .optimal D => fun j => (u j : ℚ) - D.basicSolution (Fin.castAdd (m + s) j)
    | _ => fun j => (u j : ℚ)
  -- Phase 2: Enumerate the constant-size integer box `‖y - xstar‖_∞ ≤ proxBound m s`.
  TimeM.tick ((2 * proxBound m s + 3) ^ s * (s * m + s + 1))
  pure (searchBox A b u c xstar)

private theorem foldl_best_spec {α : Type*} (eval : α → ℤ) (isFeas : α → Bool)
    (cand : List α) (init : α) (hinit : isFeas init = true) :
    let best := cand.foldl (fun cur y => if isFeas y && decide (eval y < eval cur) then y else cur)
      init
    isFeas best = true ∧
    eval best ≤ eval init ∧
    ∀ y ∈ cand, isFeas y = true → eval best ≤ eval y := by
  induction cand generalizing init with
  | nil => exact ⟨hinit, le_rfl, fun _ h => by cases h⟩
  | cons y rest ih =>
    let next := if isFeas y && decide (eval y < eval init) then y else init
    have hnext_feas : isFeas next = true := by
      simp only [next]
      split_ifs with h
      · exact (Bool.and_eq_true _ _ |>.mp h).1
      · exact hinit
    have hnext_le_init : eval next ≤ eval init := by
      simp only [next]
      split_ifs with h
      · have hlt : eval y < eval init := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
        exact hlt.le
      · exact le_rfl
    have hnext_le_y : isFeas y = true → eval next ≤ eval y := by
      intro hy
      simp only [next, hy, Bool.true_and]
      split_ifs with h
      · exact le_rfl
      · have hnot : ¬(eval y < eval init) := fun hlt => h (decide_eq_true hlt)
        omega
    obtain ⟨h1, h2, h3⟩ := ih next hnext_feas
    refine ⟨h1, h2.trans hnext_le_init, fun z hz hzf => ?_⟩
    rw [List.mem_cons] at hz
    rcases hz with rfl | hzr
    · exact h2.trans (hnext_le_y hzf)
    · exact h3 z hzr hzf

/-- **Global optimality and `O_{m,s}(1)` running time of `solveBoundedILP`**:
whenever `|A i j| ≤ 1` and `u` is feasible, `solveBoundedILP A b u c` returns a globally optimal
integer solution in `ilpTimeConst m s` ticks (independent of `b`, `u`, `c`). -/
theorem solveBoundedILP_spec {m s : ℕ}
    (A : Matrix (Fin m) (Fin s) ℤ) (hA : ∀ i j, |A i j| ≤ 1)
    (b : Fin m → ℤ) (u : Fin s → ℕ) (c : Fin s → ℤ)
    (hu_feas : ∀ i : Fin m, b i ≤ ∑ j : Fin s, A i j * (u j : ℤ)) :
    let res := solveBoundedILP A b u c
    res.time = ilpTimeConst m s ∧
    (∀ j : Fin s, res.ret j ≤ u j) ∧
    (∀ i : Fin m, b i ≤ ∑ j : Fin s, A i j * (res.ret j : ℤ)) ∧
    ∀ z : Fin s → ℕ, (∀ j, z j ≤ u j) → (∀ i, b i ≤ ∑ j, A i j * (z j : ℤ)) →
      ∑ j : Fin s, c j * (res.ret j : ℤ) ≤ ∑ j : Fin s, c j * (z j : ℤ) := by
  classical
  let A_lp := lpMatrix A
  let b_lp := lpRhs A b u
  let c_q : Fin s → ℚ := fun j => (c j : ℚ)
  have hb_nn : 0 ≤ b_lp := by
    intro row
    refine Fin.addCases (fun i => ?_) (fun j => ?_) row
    · simp only [b_lp, lpRhs, Fin.append_left, Pi.zero_apply, sub_nonneg]
      have h := hu_feas i
      exact_mod_cast h
    · simp only [b_lp, lpRhs, Fin.append_right, Pi.zero_apply]
      exact Nat.cast_nonneg _
  have hmul_lp : ∀ x' : Fin s → ℚ,
      (A_lp *ᵥ x' ≤ b_lp) ↔
        (∀ i : Fin m, ∑ j : Fin s, (A i j : ℚ) * x' j ≤
          (∑ j : Fin s, (A i j : ℚ) * (u j : ℚ)) - (b i : ℚ)) ∧
        (∀ j : Fin s, x' j ≤ (u j : ℚ)) := by
    intro x'
    constructor
    · intro h
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hi := h (Fin.castAdd s i)
        simpa [A_lp, lpMatrix, b_lp, lpRhs, Matrix.mulVec, dotProduct] using hi
      · have hj := h (Fin.natAdd m j)
        have hsum : ∑ k : Fin s, (if j = k then (1 : ℚ) else 0) * x' k = x' j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        simpa [A_lp, lpMatrix, b_lp, lpRhs, Matrix.mulVec, dotProduct, hsum] using hj
    · rintro ⟨h1, h2⟩ row
      refine Fin.addCases (fun i => ?_) (fun j => ?_) row
      · simpa [A_lp, lpMatrix, b_lp, lpRhs, Matrix.mulVec, dotProduct] using h1 i
      · have hsum : ∑ k : Fin s, (if j = k then (1 : ℚ) else 0) * x' k = x' j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        simpa [A_lp, lpMatrix, b_lp, lpRhs, Matrix.mulVec, dotProduct, hsum] using h2 j
  have hbdd : BddAbove ((c_q ⬝ᵥ ·) '' {x' | 0 ≤ x' ∧ A_lp *ᵥ x' ≤ b_lp}) := by
    refine ⟨∑ j : Fin s, |c_q j| * (u j : ℚ), ?_⟩
    rintro _ ⟨x', ⟨hx'_nn, hx'_le⟩, rfl⟩
    have hx'_u := (hmul_lp x').mp hx'_le |>.2
    simp only [dotProduct]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : c_q j * x' j ≤ |c_q j| * x' j :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (hx'_nn j)
    have h2 : |c_q j| * x' j ≤ |c_q j| * (u j : ℚ) :=
      mul_le_mul_of_nonneg_left (hx'_u j) (abs_nonneg _)
    exact h1.trans h2
  have hsimp := simplex_slackDictionary_spec (A := A_lp) (b := b_lp) (c := c_q) hb_nn
  rcases hsimp with ⟨D, hD_eq, hD_great, hD_nn, hD_le, hD_val⟩ | ⟨_, hunb⟩
  · let xstar : Fin s → ℚ := fun j => (u j : ℚ) - D.basicSolution (Fin.castAdd (m + s) j)
    have hD_rows := (hmul_lp (fun j => D.basicSolution (Fin.castAdd (m + s) j))).mp hD_le
    have hx_nn : ∀ j : Fin s, 0 ≤ xstar j := fun j => by
      simp only [xstar]; linarith [hD_rows.2 j]
    have hx_le : ∀ j : Fin s, xstar j ≤ (u j : ℚ) := fun j => by
      have hnn : (0 : ℚ) ≤ D.basicSolution (Fin.castAdd (m + s) j) := hD_nn j
      simp only [xstar]; linarith
    have hx_feas : ∀ i : Fin m, (b i : ℚ) ≤ ∑ j : Fin s, (A i j : ℚ) * xstar j := fun i => by
      have h1 := hD_rows.1 i
      have hsplit : ∑ j : Fin s, (A i j : ℚ) * xstar j =
          (∑ j : Fin s, (A i j : ℚ) * (u j : ℚ)) -
            ∑ j : Fin s, (A i j : ℚ) * D.basicSolution (Fin.castAdd (m + s) j) := by
        simp only [xstar, mul_sub, Finset.sum_sub_distrib]
      linarith
    have hx_opt : ∀ x : Fin s → ℚ, (∀ j, 0 ≤ x j) → (∀ j, x j ≤ (u j : ℚ)) →
        (∀ i, (b i : ℚ) ≤ ∑ j, (A i j : ℚ) * x j) →
        ∑ j : Fin s, (c j : ℚ) * xstar j ≤ ∑ j : Fin s, (c j : ℚ) * x j := by
      intro x hxn hxu hxr
      let x' : Fin s → ℚ := fun j => (u j : ℚ) - x j
      have hx'_mem : x' ∈ {y | 0 ≤ y ∧ A_lp *ᵥ y ≤ b_lp} := by
        refine ⟨fun j => by change (0 : ℚ) ≤ (u j : ℚ) - x j; linarith [hxu j],
          (hmul_lp x').mpr ⟨fun i => ?_, fun j => by simp only [x']; linarith [hxn j]⟩⟩
        have hsplit : ∑ j : Fin s, (A i j : ℚ) * x' j =
            (∑ j : Fin s, (A i j : ℚ) * (u j : ℚ)) - ∑ j : Fin s, (A i j : ℚ) * x j := by
          simp only [x', mul_sub, Finset.sum_sub_distrib]
        linarith [hxr i]
      have hle_obj : c_q ⬝ᵥ x' ≤ D.objConst := hD_great.2 ⟨x', hx'_mem, rfl⟩
      rw [← hD_val] at hle_obj
      simp only [dotProduct, c_q] at hle_obj
      have hsplit1 : ∑ j : Fin s, (c j : ℚ) * x' j =
          (∑ j : Fin s, (c j : ℚ) * (u j : ℚ)) - ∑ j : Fin s, (c j : ℚ) * x j := by
        simp only [x', mul_sub, Finset.sum_sub_distrib]
      have hsplit2 : ∑ j : Fin s, (c j : ℚ) * xstar j =
          (∑ j : Fin s, (c j : ℚ) * (u j : ℚ)) -
            ∑ j : Fin s, (c j : ℚ) * D.basicSolution (Fin.castAdd (m + s) j) := by
        simp only [xstar, mul_sub, Finset.sum_sub_distrib]
      linarith
    obtain ⟨zstar, hz_u, hz_row, hz_opt, hz_close⟩ :=
      exists_int_opt_close_to_lp_opt A hA b u c hu_feas xstar hx_nn hx_le hx_feas hx_opt
    -- Show `zstar` is produced by some offset `δ : Fin s → Fin (2 * proxBound m s + 3)`!
    let B := proxBound m s
    let width := 2 * B + 3
    have hδ_ex : ∃ δ : Fin s → Fin width,
        ∀ j : Fin s, (⌊xstar j⌋ - (B : ℤ) - 1 + ((δ j).1 : ℤ)).toNat = zstar j := by
      have hcoord : ∀ j : Fin s, ∃ d : Fin width,
          (⌊xstar j⌋ - (B : ℤ) - 1 + (d.1 : ℤ)).toNat = zstar j := by
        intro j
        have hcl := abs_le.mp (hz_close j)
        have hfl_le : (⌊xstar j⌋ : ℚ) ≤ xstar j := Int.floor_le (xstar j)
        have hfl_gt : xstar j < (⌊xstar j⌋ : ℚ) + 1 := Int.lt_floor_add_one (xstar j)
        have hlo_q : ((⌊xstar j⌋ - (B : ℤ) - 1 : ℤ) : ℚ) < (zstar j : ℚ) := by
          push_cast; linarith
        have hhi_q : (zstar j : ℚ) < ((⌊xstar j⌋ + (B : ℤ) + 2 : ℤ) : ℚ) := by
          push_cast; linarith
        have hlo : ⌊xstar j⌋ - (B : ℤ) - 1 < (zstar j : ℤ) := by exact_mod_cast hlo_q
        have hhi : (zstar j : ℤ) < ⌊xstar j⌋ + (B : ℤ) + 2 := by exact_mod_cast hhi_q
        let diff : ℤ := (zstar j : ℤ) - (⌊xstar j⌋ - (B : ℤ) - 1)
        have hdiff_nn : 0 ≤ diff := by omega
        have hdiff_lt : diff.toNat < width := by omega
        refine ⟨⟨diff.toNat, hdiff_lt⟩, ?_⟩
        have hcast : (diff.toNat : ℤ) = diff := Int.toNat_of_nonneg hdiff_nn
        have hsum : ⌊xstar j⌋ - (B : ℤ) - 1 + (diff.toNat : ℤ) = (zstar j : ℤ) := by
          rw [hcast]; omega
        rw [hsum]
        exact Int.toNat_natCast (zstar j)
      exact ⟨fun j => (hcoord j).choose, fun j => (hcoord j).choose_spec⟩
    obtain ⟨δstar, hδstar⟩ := hδ_ex
    let offsets : List (Fin s → Fin width) := (Finset.univ : Finset (Fin s → Fin width)).toList
    let candFn (δ : Fin s → Fin width) : Fin s → ℕ :=
      fun j => (⌊xstar j⌋ - (B : ℤ) - 1 + ((δ j).1 : ℤ)).toNat
    let isFeas (y : Fin s → ℕ) : Bool :=
      decide ((∀ j : Fin s, y j ≤ u j) ∧ (∀ i : Fin m, b i ≤ ∑ j : Fin s, A i j * (y j : ℤ)))
    let obj (y : Fin s → ℕ) : ℤ := ∑ j : Fin s, c j * (y j : ℤ)
    have hu_feas_b : isFeas u = true := decide_eq_true ⟨fun _ => le_rfl, hu_feas⟩
    have hfold_eq : (offsets.foldl (fun (cur : Fin s → ℕ) (δ : Fin s → Fin width) =>
        let y := candFn δ
        if isFeas y && decide (obj y < obj cur) then y else cur) u) =
        (offsets.map candFn).foldl (fun cur y =>
          if isFeas y && decide (obj y < obj cur) then y else cur) u := by
      rw [List.foldl_map]
    have hret_eq : (solveBoundedILP A b u c).ret = searchBox A b u c xstar := by
      simp only [solveBoundedILP, TimeM.ret_bind, TimeM.ret_pure]
      change searchBox A b u c (match (slackDictionary A_lp b_lp c_q).simplex with
        | .optimal D' => fun j => (u j : ℚ) - D'.basicSolution (Fin.castAdd (m + s) j)
        | _ => fun j => (u j : ℚ)) = searchBox A b u c xstar
      rw [hD_eq]
    have hsearch_eq : searchBox A b u c xstar =
        (offsets.map candFn).foldl (fun cur y =>
          if isFeas y && decide (obj y < obj cur) then y else cur) u := by
      unfold searchBox
      exact hfold_eq
    have hfb := foldl_best_spec obj isFeas (offsets.map candFn) u hu_feas_b
    have hbest_feas : (∀ j, (solveBoundedILP A b u c).ret j ≤ u j) ∧
        (∀ i, b i ≤ ∑ j, A i j * ((solveBoundedILP A b u c).ret j : ℤ)) := by
      have h := hfb.1
      rw [← hsearch_eq, ← hret_eq] at h
      exact of_decide_eq_true h
    refine ⟨?_, hbest_feas.1, hbest_feas.2, ?_⟩
    · simp [solveBoundedILP, ilpTimeConst]
    · intro z hzu hzrow
      have hzstar_mem_cand : zstar ∈ offsets.map candFn := by
        rw [List.mem_map]
        refine ⟨δstar, Finset.mem_toList.mpr (Finset.mem_univ δstar), ?_⟩
        funext j
        exact hδstar j
      have hzstar_feas_b : isFeas zstar = true := decide_eq_true ⟨hz_u, hz_row⟩
      have hle_zstar : obj (solveBoundedILP A b u c).ret ≤ obj zstar := by
        rw [hret_eq, hsearch_eq]
        exact hfb.2.2 zstar hzstar_mem_cand hzstar_feas_b
      exact hle_zstar.trans (hz_opt z hzu hzrow)
  · exact absurd hbdd hunb

end Papers.arxiv_2402_15837
