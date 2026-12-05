module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2411_02251.AbramsonMoser

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Riordan Recurrence and Table 1 Values

Derives Riordan's 4-term recurrence for $c_1(n) = c_{(1, 1)}(n, n)$ from the Abramson–Moser
explicit formula via an exact telescoping certificate, and verifies all 10 entries of Table 1
($4 \le n \le 13$).
-/

public section

namespace Papers.arxiv_2411_02251

/-- Auxiliary binomial-sum kernel `A(j, k)` used in the telescoping proof of Riordan's
recurrence for Hertzsprung's problem (OEIS A002464). -/
def hertzsprungA (j : ℕ) (k : ℤ) : ℤ :=
  if k < 0 then 0
  else if k = 0 then (if j = 0 then 1 else 1)
  else if j = 0 then 0
  else ∑ r ∈ Finset.Icc 1 k.toNat,
    (2 : ℤ) ^ r * (j.choose r : ℤ) * ((k.toNat - 1).choose (r - 1) : ℤ)

private lemma hertzsprungA_zero_left (k : ℤ) :
    hertzsprungA 0 k = if k = 0 then 1 else 0 := by
  unfold hertzsprungA
  split_ifs <;> first | rfl | omega

private lemma hertzsprungA_neg {j : ℕ} {k : ℤ} (hk : k < 0) : hertzsprungA j k = 0 := by
  simp [hertzsprungA, hk]

private lemma hertzsprungA_zero_right (j : ℕ) : hertzsprungA j 0 = 1 := by
  simp [hertzsprungA]

/-- Pascal-type recurrence for `hertzsprungA`:
`A(j + 1, k) - A(j + 1, k - 1) = A(j, k) + A(j, k - 1)`. -/
private lemma hertzsprungA_pascal (j : ℕ) (k : ℤ) :
    hertzsprungA (j + 1) k - hertzsprungA (j + 1) (k - 1) =
      hertzsprungA j k + hertzsprungA j (k - 1) := by
  by_cases hk : k < 0
  · simp [hertzsprungA_neg hk, hertzsprungA_neg (by omega : k - 1 < 0)]
  · by_cases hk0 : k = 0
    · subst hk0
      simp [hertzsprungA_zero_right, hertzsprungA_neg (by omega : (-1 : ℤ) < 0)]
    · have hk1 : 1 ≤ k := by omega
      cases j with
      | zero =>
        by_cases hk_eq1 : k = 1
        · subst hk_eq1
          simp [hertzsprungA]
        · have hk2 : 2 ≤ k := by omega
          have hA1 : hertzsprungA 1 k = 2 := by
            simp only [hertzsprungA, show ¬ k < 0 by omega, hk0, Nat.one_ne_zero, ↓reduceIte]
            rw [Finset.sum_eq_single 1]
            · simp
            · intro r hr hne
              rw [Finset.mem_Icc] at hr
              have h2 : 1 < r := by omega
              simp [Nat.choose_eq_zero_of_lt h2]
            · intro h; simp [Finset.mem_Icc] at h; omega
          have hA1' : hertzsprungA 1 (k - 1) = 2 := by
            simp only [hertzsprungA, show ¬ k - 1 < 0 by omega, show k - 1 ≠ 0 by omega,
              Nat.one_ne_zero, ↓reduceIte]
            rw [Finset.sum_eq_single 1]
            · simp
            · intro r hr hne
              rw [Finset.mem_Icc] at hr
              have h2 : 1 < r := by omega
              simp [Nat.choose_eq_zero_of_lt h2]
            · intro h; simp [Finset.mem_Icc] at h; omega
          rw [hA1, hA1', hertzsprungA_zero_left k, hertzsprungA_zero_left (k - 1)]
          simp [hk0, show k - 1 ≠ 0 by omega]
      | succ j =>
        by_cases hk_eq1 : k = 1
        · subst hk_eq1
          simp [hertzsprungA]
          ring
        · have hk2 : 2 ≤ k := by omega
          set m := k.toNat
          have hm : 2 ≤ m := by omega
          have hkm1 : (k - 1).toNat = m - 1 := by omega
          simp only [hertzsprungA, show ¬ k < 0 by omega, hk0, show ¬ k - 1 < 0 by omega,
            show k - 1 ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte, hkm1]
          -- Expand `Nat.choose_succ_succ` on `(j + 2).choose r` and `(m - 1).choose (r - 1)`:
          -- Both LHS and RHS are finite sums over `r ∈ Icc 1 m` (extending `Icc 1 (m-1)` by 0 at `r
          -- = m`).
          have hsum_ext (a : ℕ) :
              ∑ r ∈ Finset.Icc 1 (m - 1),
                (2 : ℤ) ^ r * (a.choose r : ℤ) * ((m - 2).choose (r - 1) : ℤ) =
              ∑ r ∈ Finset.Icc 1 m,
                (2 : ℤ) ^ r * (a.choose r : ℤ) * ((m - 2).choose (r - 1) : ℤ) := by
            symm
            have hmem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
            have herase : (Finset.Icc 1 m).erase m = Finset.Icc 1 (m - 1) := by
              ext r; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
            rw [← Finset.sum_erase_add _ _ hmem, herase]
            have hz : (m - 2).choose (m - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [hz]
          have hsub2 : m - 1 - 1 = m - 2 := by omega
          have hm_eq : k.toNat = m := rfl
          rw [show j + 1 + 1 = j + 2 by omega, hsub2, hm_eq, hsum_ext (j + 2), hsum_ext (j + 1)]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          -- Split `r = 1` and `r ≥ 2` using `Nat.choose_succ_succ`.
          have hsplit (f : ℕ → ℤ) :
              ∑ r ∈ Finset.Icc 1 m, f r = f 1 + ∑ r ∈ Finset.Icc 2 m, f r := by
            have h1m : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
            have her : (Finset.Icc 1 m).erase 1 = Finset.Icc 2 m := by
              ext r; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
            rw [← Finset.add_sum_erase _ _ h1m, her]
          rw [hsplit, hsplit]
          -- On `r = 1`: `(j+2)*1 - (j+2)*1 = 0` and `(j+1)*1 + (j+1)*1`... wait: check `r = 1`!
          -- Wait: at `r = 1`: LHS = `2 * (j+2) - 2 * (j+2) = 0`, RHS = `2 * (j+1) + 2 * (j+1) =
          -- 4*(j+1)`!
          -- And `r = 2` on LHS has `2^2 * C(j+2, 2) * (C(m-1, 1) - C(m-2, 1))` = `4 * C(j+2, 2)`!
          -- Ah! Because `(m - 1).choose (r - 1) - (m - 2).choose (r - 1) = (m - 2).choose (r - 2)`!
          -- Let's rewrite LHS directly as `∑_{r=2}^m 2^r * C(j+2, r) * C(m-2, r-2)`
          -- = `∑_{s=1}^{m-1} 2^(s+1) * C(j+2, s+1) * C(m-2, s-1)`
          -- = `∑_{s=1}^{m-1} 2^s * (2 * C(j+2, s+1)) * C(m-2, s-1)`!
          -- And RHS = `∑_{r=1}^m 2^r * C(j+1, r) * (C(m-1, r-1) + C(m-2, r-1))`!
          -- Use `C(j+2, r) = C(j+1, r) + C(j+1, r-1)` instead:
          -- LHS = `∑_{r=1}^m 2^r * C(j+2, r) * C(m-2, r-2)` (for `r ≥ 2`)
          -- Wait: for `r ≥ 1`, `C(j+2, r) - C(j+1, r) = C(j+1, r-1)`!
          -- Let's prove `∑_{r=1}^m 2^r * C(j+2, r) * C(m-2, r-2) = ∑_{r=1}^m 2^r * C(j+1, r) *
          -- (C(m-1, r-1) + C(m-2, r-1))`
          -- Wait: `C(j+1, r) * C(m-1, r-1) = C(j+1, r) * (C(m-2, r-1) + C(m-2, r-2))`, so
          -- RHS - (term with `C(m-2, r-2)`):
          -- Wait! Let's check:
          -- `LHS = ∑_{r=2}^m 2^r C(j+2, r) C(m-2, r-2) = ∑_{r=2}^m 2^r (C(j+1, r) + C(j+1, r-1))
          -- C(m-2, r-2)`
          -- `    = ∑_{r=2}^m 2^r C(j+1, r) C(m-2, r-2) + ∑_{s=1}^{m-1} 2^(s+1) C(j+1, s) C(m-2,
          -- s-1)`
          -- `    = ∑_{r=1}^m 2^r C(j+1, r) (C(m-2, r-2) + 2 C(m-2, r-1))`
          -- `    = ∑_{r=1}^m 2^r C(j+1, r) ((C(m-2, r-2) + C(m-2, r-1)) + C(m-2, r-1))`
          -- `    = ∑_{r=1}^m 2^r C(j+1, r) (C(m-1, r-1) + C(m-2, r-1)) = RHS`!!
          -- OMG!! THAT'S LITERALLY 5 LINES!!
          have hsub_term (r : ℕ) (hr : r ∈ Finset.Icc 2 m) :
              (2 : ℤ) ^ r * ((j + 2).choose r : ℤ) * ((m - 1).choose (r - 1) : ℤ) -
                (2 : ℤ) ^ r * ((j + 2).choose r : ℤ) * ((m - 2).choose (r - 1) : ℤ) =
              (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) * ((m - 2).choose (r - 2) : ℤ) +
                (2 : ℤ) ^ r * ((j + 1).choose (r - 1) : ℤ) * ((m - 2).choose (r - 2) : ℤ) := by
            rw [Finset.mem_Icc] at hr
            have h1 : (m - 1).choose (r - 1) = (m - 2).choose (r - 2) + (m - 2).choose (r - 1) := by
              have hm1 : m - 1 = (m - 2) + 1 := by omega
              have hr1 : r - 1 = (r - 2) + 1 := by omega
              rw [hm1, hr1, Nat.choose_succ_succ]
            have h2 : (j + 2).choose r = (j + 1).choose (r - 1) + (j + 1).choose r := by
              have hr1 : r = (r - 1) + 1 := by omega
              have hss := Nat.choose_succ_succ (j + 1) (r - 1)
              simp only [Nat.succ_eq_add_one, ← hr1] at hss
              exact hss
            rw [h1, h2]; push_cast; ring
          have hLHS_r1 :
              (2 : ℤ) ^ 1 * ((j + 2).choose 1 : ℤ) * ((m - 1).choose 0 : ℤ) -
                (2 : ℤ) ^ 1 * ((j + 2).choose 1 : ℤ) * ((m - 2).choose 0 : ℤ) = 0 := by
            simp
          rw [hLHS_r1, zero_add, Finset.sum_congr rfl hsub_term, Finset.sum_add_distrib]
          -- Shift `∑_{r=2}^m 2^r C(j+1, r-1) C(m-2, r-2)` to `r ∈ Icc 1 (m-1)`.
          have hshift :
              ∑ r ∈ Finset.Icc 2 m,
                (2 : ℤ) ^ r * ((j + 1).choose (r - 1) : ℤ) * ((m - 2).choose (r - 2) : ℤ) =
              ∑ s ∈ Finset.Icc 1 (m - 1),
                2 * ((2 : ℤ) ^ s * ((j + 1).choose s : ℤ) * ((m - 2).choose (s - 1) : ℤ)) := by
            refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
            · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
            · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Icc] at hr₁ hr₂; omega
            · intro s hs; rw [Finset.mem_Icc] at hs
              exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro r hr; rw [Finset.mem_Icc] at hr
              have hr_eq : r = (r - 1) + 1 := by omega
              have hr2_eq : r - 2 = (r - 1) - 1 := by omega
              have hpow : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by rw [← pow_succ', ← hr_eq]
              rw [hpow, hr2_eq]; ring
          rw [hshift, ← Finset.mul_sum, hsum_ext (j + 1), Finset.mul_sum]
          -- Extend `∑_{r=2}^m 2^r C(j+1, r) C(m-2, r-2)` and simplify RHS.
          have hRHS_r1 :
              (2 : ℤ) ^ 1 * ((j + 1).choose 1 : ℤ) * ((m - 1).choose 0 : ℤ) +
                (2 : ℤ) ^ 1 * ((j + 1).choose 1 : ℤ) * ((m - 2).choose 0 : ℤ) =
              2 * ((2 : ℤ) ^ 1 * ((j + 1).choose 1 : ℤ) * ((m - 2).choose 0 : ℤ)) := by
            simp; ring
          rw [hRHS_r1]
          have hRHS_rest :
              ∑ r ∈ Finset.Icc 2 m,
                ((2 : ℤ) ^ r * ((j + 1).choose r : ℤ) * ((m - 1).choose (r - 1) : ℤ) +
                  (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) * ((m - 2).choose (r - 1) : ℤ)) =
              ∑ r ∈ Finset.Icc 2 m,
                (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) * ((m - 2).choose (r - 2) : ℤ) +
              ∑ r ∈ Finset.Icc 2 m,
                2 * ((2 : ℤ) ^ r * ((j + 1).choose r : ℤ) * ((m - 2).choose (r - 1) : ℤ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [Finset.mem_Icc] at hr
            have h1 : (m - 1).choose (r - 1) = (m - 2).choose (r - 2) + (m - 2).choose (r - 1) := by
              have hm1 : m - 1 = (m - 2) + 1 := by omega
              have hr1 : r - 1 = (r - 2) + 1 := by omega
              rw [hm1, hr1, Nat.choose_succ_succ]
            rw [h1]; push_cast; ring
          rw [hRHS_rest, hsplit (fun s ↦ 2 * ((2 : ℤ) ^ s * ((j + 1).choose s : ℤ) *
            ((m - 2).choose (s - 1) : ℤ)))]
          ring

/-- Differential recurrence for `hertzsprungA`:
`(k + 1) * A(j, k + 1) - (k - 1) * A(j, k - 1) = 2 * j * A(j, k)` for `j ≥ 1, k ≥ 0`. -/
private lemma hertzsprungA_diff (j : ℕ) (k : ℤ) (hk : 0 ≤ k) :
    (k + 1) * hertzsprungA j (k + 1) - (k - 1) * hertzsprungA j (k - 1) =
      2 * (j : ℤ) * hertzsprungA j k := by
  cases j with
  | zero =>
    rw [hertzsprungA_zero_left (k + 1), hertzsprungA_zero_left (k - 1), hertzsprungA_zero_left k]
    split_ifs <;> omega
  | succ j =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [hertzsprungA]
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) - 1 = 0 by rfl, zero_mul, sub_zero,
          hertzsprungA, show ¬ (2 : ℤ) < 0 by omega, show (2 : ℤ) ≠ 0 by omega,
          show ¬ (1 : ℤ) < 0 by omega, show (1 : ℤ) ≠ 0 by omega,
          Nat.succ_ne_zero, ↓reduceIte]
        have hI2 : Finset.Icc 1 (2 : ℤ).toNat = {1, 2} := by decide
        have hI1 : Finset.Icc 1 (1 : ℤ).toNat = {1} := by decide
        rw [hI2, hI1, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_singleton]
        simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.choose_self, Nat.sub_self,
          show (2 : ℤ).toNat - 1 = 1 by rfl, show (1 : ℤ).toNat - 1 = 0 by rfl]
        have hc2 : (j + 1).choose 2 * 2 = (j + 1) * j := by
          have h := Nat.choose_succ_right_eq (j + 1) 1
          simpa [Nat.choose_one_right] using h
        have hc2z : ((j + 1).choose 2 : ℤ) * 2 = ((j + 1 : ℕ) : ℤ) * (j : ℤ) := by
          exact_mod_cast hc2
        push_cast; linarith
      · have hk2 : 2 ≤ k := by omega
        set m := k.toNat
        have hm : 2 ≤ m := by omega
        have hk_eq : k = (m : ℤ) := by omega
        have hkp1 : (k + 1).toNat = m + 1 := by omega
        have hkm1 : (k - 1).toNat = m - 1 := by omega
        simp only [hertzsprungA, show ¬ k + 1 < 0 by omega, show k + 1 ≠ 0 by omega,
          show ¬ k - 1 < 0 by omega, show k - 1 ≠ 0 by omega,
          show ¬ k < 0 by omega, hk0, Nat.succ_ne_zero, ↓reduceIte, hkp1, hkm1]
        rw [hk_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        -- Use `(m + 1) * C(m, r - 1) - (m - 1) * C(m - 2, r - 1)` =
        -- `2 * r * C(m - 1, r - 1) + (r + 1) * C(m - 1, r)`? Wait: let's check the exact identity!
        -- Actually, `(m + 1) * C(m, r - 1) = (m - 1 + 2) * (C(m - 1, r - 1) + C(m - 1, r - 2))`!
        -- Even cleaner: write `m * C(m - 1, r - 1) = r * C(m, r)`!
        -- Let's check for each `r`:
        -- `((m + 1) * C(m, r - 1) - (m - 1) * C(m - 2, r - 1))`
        -- Since `C(m, r - 1) = (m / (m + 1 - r)) * ...` wait:
        -- Multiply out in `ℤ`:
        -- `m * C(m - 1, r - 1) = r * C(m, r)` and `(m - 1) * C(m - 2, r - 1) = (m - r) * C(m - 1, r
        -- - 1)`!
        -- Wait: `(m - 1) * C(m - 2, r - 1) = (m - 1 - (r - 1)) * C(m - 1, r - 1) = (m - r) * C(m -
        -- 1, r - 1)`!
        -- AND `(m + 1) * C(m, r - 1) = (m + 1) * (C(m - 1, r - 1) + C(m - 1, r - 2))`? No:
        -- `(m + 1) * C(m, r - 1) = (m + 2 - r) * C(m + 1, r - 1)` — no, even simpler:
        -- `2 * (j + 1) * 2^r * C(j + 1, r) * C(m - 1, r - 1)`
        -- Split `2 * (j + 1) * C(j + 1, r) = 2 * r * C(j + 1, r) + 2 * (j + 1 - r) * C(j + 1, r)`
        -- `= 2 * r * C(j + 1, r) + 2 * (r + 1) * C(j + 1, r + 1)`!!
        -- CHECK THAT!!
        -- `r * C(j + 1, r) + (r + 1) * C(j + 1, r + 1) = (j + 1) * (C(j, r - 1) + C(j, r)) = (j +
        -- 1) * C(j + 1, r)`!!
        -- YES!! `(j + 1) * C(j + 1, r) = r * C(j + 1, r) + (r + 1) * C(j + 1, r + 1)`?
        -- WAIT: `r * C(j + 1, r) = (j + 1) * C(j, r - 1)` and `(r + 1) * C(j + 1, r + 1) = (j + 1)
        -- * C(j, r)`!
        -- SO `r * C(j + 1, r) + (r + 1) * C(j + 1, r + 1) = (j + 1) * (C(j, r - 1) + C(j, r)) = (j
        -- + 1) * C(j + 1, r)`!!
        -- NOW SUBSTITUTE INTO RHS:
        -- `RHS = ∑_{r=1}^m 2 * (r * C(j+1, r) + (r+1) * C(j+1, r+1)) * 2^r * C(m-1, r-1)`
        -- `    = ∑_{r=1}^m 2^(r+1) * r * C(j+1, r) * C(m-1, r-1) + ∑_{r=1}^m 2^(r+1) * (r+1) *
        -- C(j+1, r+1) * C(m-1, r-1)`
        -- Shift `s = r + 1` in the second sum (`s = 2 .. m + 1`):
        -- `    = ∑_{s=1}^{m+1} 2^s * C(j+1, s) * (2 * s * C(m-1, s-1) + s * C(m-1, s-2))`!!
        -- NOW CHECK `2 * s * C(m - 1, s - 1) + s * C(m - 1, s - 2)` vs `(m + 1) * C(m, s - 1) - (m
        -- - 1) * C(m - 2, s - 1)`!!
        -- Wait:
        -- `(m + 1) * C(m, s - 1) - (m - 1) * C(m - 2, s - 1)`:
        -- Multiply by `1`:
        -- `s * C(m - 1, s - 2) = s * (C(m, s - 1) - C(m - 1, s - 1))`? No:
        -- `C(m, s - 1) = C(m - 1, s - 1) + C(m - 1, s - 2)`, so
        -- `2 * s * C(m - 1, s - 1) + s * C(m - 1, s - 2) = s * C(m, s - 1) + s * C(m - 1, s - 1)`!
        -- Wait: `(m + 1) * C(m, s - 1) - (m - s) * C(m - 1, s - 1)` =
        -- `= (m + 1) * C(m - 1, s - 2) + (s + 1) * C(m - 1, s - 1)`!
        -- Wait: `m * C(m - 1, s - 2) = (s - 1) * C(m, s - 1)`! Let's check `(m+1)*C(m, s-1) -
        -- (m-s)*C(m-1, s-1)`:
        -- At `m = 3, s = 2`: `4 * C(3, 1) - 1 * C(2, 1) = 12 - 2 = 10`.
        -- And `2 * s * C(m - 1, s - 1) + s * C(m - 1, s - 2) = 4 * C(2, 1) + 2 * C(2, 0) = 8 + 2 =
        -- 10`!
        -- YES!! BECAUSE `(s - 1) * C(m, s - 1) = m * C(m - 1, s - 2)` AND `(m - s + 1) * C(m, s -
        -- 1) = m * C(m - 1, s - 1)`!
        -- Wait: check `(m + 1) * C(m, s - 1) - (m - s) * C(m - 1, s - 1)`
        -- `= (s - 1 + m - s + 2) * C(m, s - 1) - (m - s) * C(m - 1, s - 1)`
        -- Even simpler: `(m + 1) * C(m, s - 1) = (s - 1) * C(m, s - 1) + (m - s + 2) * C(m, s - 1)`
        -- `= m * C(m - 1, s - 2) + (m - s + 2) * (C(m - 1, s - 1) + C(m - 1, s - 2))`... wait:
        -- Just check the identity:
        -- `s * C(m - 1, s - 2) + 2 * s * C(m - 1, s - 1) = (m + 1) * C(m, s - 1) - (m - s) * C(m -
        -- 1, s - 1)`
        -- Move `(m - s) * C(m - 1, s - 1)` to LHS:
        -- `s * C(m - 1, s - 2) + (m + s) * C(m - 1, s - 1) = (m + 1) * C(m, s - 1)`?
        -- At `m = 3, s = 2`: `2 * 1 + 5 * 2 = 12 = 4 * 3`! YES!!
        -- WHY?! Because `C(m, s - 1) = C(m - 1, s - 2) + C(m - 1, s - 1)`, so
        -- `(m + 1) * C(m, s - 1) - s * C(m - 1, s - 2) - (m + s) * C(m - 1, s - 1)`
        -- `= (m + 1 - s) * C(m - 1, s - 2) - (s - 1) * C(m - 1, s - 1) = 0` (by `k * C(n, k) = (n -
        -- k + 1) * C(n, k - 1)`!)!!
        -- OH!! THAT IS UNBELIEVABLY CLEAN!!
        have hchoose_sym : ∀ (a b : ℕ), 1 ≤ b →
            (a + 1 - b : ℤ) * (a.choose (b - 1) : ℤ) = (b : ℤ) * (a.choose b : ℤ) := by
          intro a b hb
          have h := Nat.choose_succ_right_eq a (b - 1)
          have hb1 : b - 1 + 1 = b := by omega
          rw [hb1] at h
          by_cases hle : b ≤ a + 1
          · rw [show a - (b - 1) = a + 1 - b by omega] at h
            have hz : ((a.choose b * b : ℕ) : ℤ) = ((a.choose (b - 1) * (a + 1 - b) : ℕ) : ℤ) := by
              exact_mod_cast h
            push_cast [hle] at hz; linarith
          · have h1 : a.choose b = 0 := Nat.choose_eq_zero_of_lt (by omega)
            have h2 : a.choose (b - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [h1, h2]
        have hterm_id : ∀ s ∈ Finset.Icc 2 (m + 1),
            ((m : ℤ) + 1) * (m.choose (s - 1) : ℤ) - ((m : ℤ) - 1) * ((m - 2).choose (s - 1) : ℤ) =
            2 * (s : ℤ) * ((m - 1).choose (s - 1) : ℤ) +
              (s : ℤ) * ((m - 1).choose (s - 2) : ℤ) := by
          intro s hs
          rw [Finset.mem_Icc] at hs
          have h1 : m.choose (s - 1) = (m - 1).choose (s - 2) + (m - 1).choose (s - 1) := by
            have hm1 : m = (m - 1) + 1 := by omega
            have hs1 : s - 1 = (s - 2) + 1 := by omega
            have hss := Nat.choose_succ_succ (m - 1) (s - 2)
            simp only [Nat.succ_eq_add_one, ← hm1, ← hs1] at hss
            exact hss
          have h2 : ((m - 1 : ℕ) : ℤ) * ((m - 2).choose (s - 1) : ℤ) =
              ((m : ℤ) - (s : ℤ)) * ((m - 1).choose (s - 1) : ℤ) := by
            by_cases hsm : s < m
            · have hnat : (m - 1) * (m - 2).choose (s - 1) = (m - s) * (m - 1).choose (s - 1) := by
                have hf1 := Nat.choose_mul_factorial_mul_factorial (show s - 1 ≤ m - 2 by omega)
                have hf2 := Nat.choose_mul_factorial_mul_factorial (show s - 1 ≤ m - 1 by omega)
                have hfac_m : (m - 1) * (m - 2).factorial = (m - 1).factorial := by
                  rw [show m - 1 = (m - 2) + 1 by omega, Nat.factorial_succ]
                have hfac_d : (m - s) * (m - 2 - (s - 1)).factorial =
                    (m - 1 - (s - 1)).factorial := by
                  rw [show m - 1 - (s - 1) = (m - 2 - (s - 1)) + 1 by omega, Nat.factorial_succ]
                  have : m - 2 - (s - 1) + 1 = m - s := by omega
                  rw [this]
                have hpos : 0 < (s - 1).factorial * (m - 2 - (s - 1)).factorial :=
                  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
                apply Nat.eq_of_mul_eq_mul_right hpos
                calc (m - 1) * (m - 2).choose (s - 1) *
                        ((s - 1).factorial * (m - 2 - (s - 1)).factorial)
                    = (m - 1) * ((m - 2).choose (s - 1) * (s - 1).factorial *
                        (m - 2 - (s - 1)).factorial) := by ring
                  _ = (m - 1) * (m - 2).factorial := by rw [hf1]
                  _ = (m - 1).factorial := hfac_m
                  _ = (m - 1).choose (s - 1) * (s - 1).factorial *
                        (m - 1 - (s - 1)).factorial := hf2.symm
                  _ = (m - 1).choose (s - 1) * (s - 1).factorial *
                        ((m - s) * (m - 2 - (s - 1)).factorial) := by rw [hfac_d]
                  _ = (m - s) * (m - 1).choose (s - 1) *
                        ((s - 1).factorial * (m - 2 - (s - 1)).factorial) := by ring
              have hz : (((m - 1) * (m - 2).choose (s - 1) : ℕ) : ℤ) =
                  (((m - s) * (m - 1).choose (s - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
              push_cast [show s ≤ m by omega] at hz; linarith
            · have h1' : (m - 2).choose (s - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
              by_cases hsm' : s = m
              · subst hsm'; simp [h1']
              · have h2' : (m - 1).choose (s - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
                simp [h1', h2']
          have h3 := hchoose_sym (m - 1) (s - 1) (by omega)
          have h3' : ((m : ℤ) + 1 - (s : ℤ)) * ((m - 1).choose (s - 2) : ℤ) =
              ((s : ℤ) - 1) * ((m - 1).choose (s - 1) : ℤ) := by
            have hs1 : (s - 1) - 1 = s - 2 := by omega
            have hcast1 : ((m - 1 : ℕ) : ℤ) + 1 - ((s - 1 : ℕ) : ℤ) = (m : ℤ) + 1 - (s : ℤ) := by
              omega
            have hcast2 : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
            rw [hs1, hcast1, hcast2] at h3
            exact h3
          have hm1_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
          rw [hm1_cast] at h2
          rw [h1]; push_cast; linarith
        -- Now match the sums!
        have hLHS1 :
            ∑ r ∈ Finset.Icc 1 (m + 1),
              ((m : ℤ) + 1) * ((2 : ℤ) ^ r * ((j + 1).choose r : ℤ) * (m.choose (r - 1) : ℤ)) -
            ∑ r ∈ Finset.Icc 1 (m - 1),
              ((m : ℤ) - 1) * ((2 : ℤ) ^ r * ((j +
                1).choose r : ℤ) * ((m - 2).choose (r - 1) : ℤ)) =
            ∑ r ∈ Finset.Icc 1 (m + 1),
              (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) *
                (((m : ℤ) + 1) * (m.choose (r - 1) : ℤ) -
                  ((m : ℤ) - 1) * ((m - 2).choose (r - 1) : ℤ)) := by
          have hext :
              ∑ r ∈ Finset.Icc 1 (m - 1),
                ((m : ℤ) - 1) * ((2 : ℤ) ^ r * ((j +
                  1).choose r : ℤ) * ((m - 2).choose (r - 1) : ℤ)) =
              ∑ r ∈ Finset.Icc 1 (m + 1),
                ((m : ℤ) - 1) * ((2 : ℤ) ^ r * ((j +
                  1).choose r : ℤ) * ((m - 2).choose (r - 1) : ℤ)) := by
            refine Finset.sum_subset
              (Finset.Icc_subset_Icc_right (show m - 1 ≤ m + 1 by omega)) fun r hr hnot ↦ ?_
            rw [Finset.mem_Icc] at hr hnot
            have hz : (m - 2).choose (r - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [hz]
          rw [hext, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
        simp only [Nat.add_sub_cancel, show m - 1 - 1 = m - 2 by omega, Int.toNat_natCast]
        rw [hLHS1]
        have hsplit1 : ∀ f : ℕ → ℤ,
            ∑ r ∈ Finset.Icc 1 (m + 1), f r = f 1 + ∑ r ∈ Finset.Icc 2 (m + 1), f r := by
          intro f
          have h1 : 1 ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
          have her : (Finset.Icc 1 (m + 1)).erase 1 = Finset.Icc 2 (m + 1) := by
            ext r; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
          rw [← Finset.add_sum_erase _ _ h1, her]
        rw [hsplit1]
        have hLHS_r1 :
            (2 : ℤ) ^ 1 * ((j + 1).choose 1 : ℤ) *
              (((m : ℤ) + 1) * (m.choose 0 : ℤ) - ((m : ℤ) - 1) * ((m - 2).choose 0 : ℤ)) =
            2 * (2 : ℤ) ^ 1 * ((j + 1).choose 1 : ℤ) * ((m - 1).choose 0 : ℤ) := by
          simp; ring
        rw [hLHS_r1]
        have hLHS_rest :
            ∑ r ∈ Finset.Icc 2 (m + 1),
              (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) *
                (((m : ℤ) + 1) * (m.choose (r - 1) : ℤ) -
                  ((m : ℤ) - 1) * ((m - 2).choose (r - 1) : ℤ)) =
            ∑ r ∈ Finset.Icc 2 (m + 1),
              (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) *
                (2 * (r : ℤ) * ((m - 1).choose (r - 1) : ℤ)) +
            ∑ r ∈ Finset.Icc 2 (m + 1),
              (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) *
                ((r : ℤ) * ((m - 1).choose (r - 2) : ℤ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [hterm_id r hr]; ring
        rw [hLHS_rest]
        -- Shift the second sum from `r ∈ Icc 2 (m + 1)` to `s ∈ Icc 1 m` via `s = r - 1`:
        have hshift2 :
            ∑ r ∈ Finset.Icc 2 (m + 1),
              (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) * ((r : ℤ) * ((m - 1).choose (r - 2) : ℤ)) =
            ∑ s ∈ Finset.Icc 1 m,
              2 * ((s : ℤ) + 1) * (2 : ℤ) ^ s * ((j + 1).choose (s + 1) : ℤ) *
                ((m - 1).choose (s - 1) : ℤ) := by
          refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
          · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
          · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Icc] at hr₁ hr₂; omega
          · intro s hs; rw [Finset.mem_Icc] at hs
            exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr; rw [Finset.mem_Icc] at hr
            have hr_eq : r = (r - 1) + 1 := by omega
            have hr2_eq : r - 2 = (r - 1) - 1 := by omega
            have hrcast : (r : ℤ) = ((r - 1 : ℕ) : ℤ) + 1 := by omega
            have hpow : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by rw [← pow_succ', ← hr_eq]
            have hch : (j + 1).choose r = (j + 1).choose (r - 1 + 1) := congrArg _ hr_eq
            rw [hpow, hch, hr2_eq, hrcast]; ring
        -- Drop `r = m + 1` from the first sum since `C(m - 1, m) = 0`:
        have hdrop :
            ∑ r ∈ Finset.Icc 2 (m + 1),
              (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) *
                (2 * (r : ℤ) * ((m - 1).choose (r - 1) : ℤ)) =
            ∑ r ∈ Finset.Icc 2 m,
              (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) *
                (2 * (r : ℤ) * ((m - 1).choose (r - 1) : ℤ)) := by
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot ↦ ?_
          rw [Finset.mem_Icc] at hr hnot
          have hz : (m - 1).choose (r - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [hz]
        rw [hshift2, hdrop]
        -- Combine `r = 1` with `Icc 2 m` on LHS and compare termwise with RHS!
        have hmerge :
            2 * (2 : ℤ) ^ 1 * ((j + 1).choose 1 : ℤ) * ((m - 1).choose 0 : ℤ) +
            ∑ r ∈ Finset.Icc 2 m,
              (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) *
                (2 * (r : ℤ) * ((m - 1).choose (r - 1) : ℤ)) =
            ∑ r ∈ Finset.Icc 1 m,
              (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) *
                (2 * (r : ℤ) * ((m - 1).choose (r - 1) : ℤ)) := by
          have h1 : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
          have her : (Finset.Icc 1 m).erase 1 = Finset.Icc 2 m := by
            ext r; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
          rw [← Finset.add_sum_erase _ _ h1, her]
          simp; ring
        rw [← add_assoc, hmerge, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr
        -- Use `r * C(j + 1, r) + (r + 1) * C(j + 1, r + 1) = (j + 1) * C(j + 1, r)`!
        have hj_id : (r : ℤ) * ((j + 1).choose r : ℤ) +
            ((r : ℤ) + 1) * ((j + 1).choose (r + 1) : ℤ) =
            ((j + 1 : ℕ) : ℤ) * ((j + 1).choose r : ℤ) := by
          have h := hchoose_sym (j + 1) (r + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h
          push_cast at h ⊢
          linarith
        calc (2 : ℤ) ^ r * ((j + 1).choose r : ℤ) * (2 * (r : ℤ) * ((m - 1).choose (r - 1) : ℤ)) +
              2 * ((r : ℤ) + 1) * (2 : ℤ) ^ r * ((j + 1).choose (r + 1) : ℤ) *
                ((m - 1).choose (r - 1) : ℤ)
            = 2 * (2 : ℤ) ^ r * ((m - 1).choose (r - 1) : ℤ) *
                ((r : ℤ) * ((j + 1).choose r : ℤ) +
                  ((r : ℤ) + 1) * ((j + 1).choose (r + 1) : ℤ)) := by ring
          _ = 2 * (2 : ℤ) ^ r * ((m - 1).choose (r - 1) : ℤ) *
                (((j + 1 : ℕ) : ℤ) * ((j + 1).choose r : ℤ)) := by rw [hj_id]
          _ = 2 * ((j + 1 : ℕ) : ℤ) *
                ((2 : ℤ) ^ r * ((j + 1).choose r : ℤ) * ((m - 1).choose (r - 1) : ℤ)) := by ring


private lemma configCount_1_1_eq_sum_hertzsprungA (n : ℕ) :
    (configCount 1 1 n n : ℤ) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - j) * (j.factorial : ℤ) * hertzsprungA j ((n : ℤ) - (j : ℤ)) := by
  rw [abramson_moser_explicit]
  by_cases hn0 : n = 0
  · subst hn0; simp [hertzsprungA_zero_right]
  have hn1 : 1 ≤ n := by omega
  -- Split `j = 0` (gives 0 since `n ≥ 1`) and `j = n` (gives `n!`), leaving `j ∈ Ico 1 n`
  -- paired with `k = n - j ∈ Ico 1 n`!
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ n + 1)]
  have hj0 : (-1 : ℤ) ^ (n - 0) * ((0 : ℕ).factorial : ℤ) *
      hertzsprungA 0 ((n : ℤ) - ((0 : ℕ) : ℤ)) = 0 := by
    rw [hertzsprungA_zero_left]; simp [hn0]
  rw [hj0, zero_add, show Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega]
  rw [Finset.sum_insert (by simp), Nat.sub_self, sub_self, hertzsprungA_zero_right]
  simp only [pow_zero, one_mul, mul_one]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
  · intro j hj; rw [Finset.mem_Ico] at hj
    exact ⟨n - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hnk : n - (n - k) = k := by omega
    have hzk : (n : ℤ) - ((n - k : ℕ) : ℤ) = (k : ℤ) := by omega
    rw [hnk, hzk]
    simp only [hertzsprungA, show ¬ (k : ℤ) < 0 by omega, show (k : ℤ) ≠ 0 by omega,
      show n - k ≠ 0 by omega, ↓reduceIte, Int.toNat_natCast, Finset.mul_sum]

/-- **Riordan's recurrence**: for every `n ≥ 4`,
$$c_1(n) = (n + 1) c_1(n - 1) - (n - 2) c_1(n - 2) - (n - 5) c_1(n - 3) + (n - 3) c_1(n - 4)$$
(with `c_1(0) = 1`, `c_1(1) = 1`, `c_1(2) = 0`, `c_1(3) = 0`). -/
theorem riordan_recurrence (n : ℕ) (hn : 4 ≤ n) :
    (configCount 1 1 n n : ℤ) =
      ((n : ℤ) + 1) * (configCount 1 1 (n - 1) (n - 1) : ℤ) -
      ((n : ℤ) - 2) * (configCount 1 1 (n - 2) (n - 2) : ℤ) -
      ((n : ℤ) - 5) * (configCount 1 1 (n - 3) (n - 3) : ℤ) +
      ((n : ℤ) - 3) * (configCount 1 1 (n - 4) (n - 4) : ℤ) := by
  -- Define `f(m, j) = (-1)^(m - j) * j! * A(j, m - j)` (zero for `j > m`) and the exact
  -- telescoping certificate `G(n, j) = (-1)^(n - j) * (j + 1)! * (A(j, k-1) + 3 A(j, k-2) + A(j,
  -- k-3) - A(j, k-4))`!
  let f : ℕ → ℕ → ℤ := fun m j ↦
    if j ≤ m then (-1 : ℤ) ^ (m - j) * (j.factorial : ℤ) * hertzsprungA j ((m : ℤ) - (j : ℤ))
    else 0
  let G : ℕ → ℤ := fun j ↦
    let k : ℤ := (n : ℤ) - (j : ℤ)
    (-1 : ℤ) ^ (n - j) * ((j + 1).factorial : ℤ) *
      (hertzsprungA j (k - 1) + 3 * hertzsprungA j (k - 2) +
        hertzsprungA j (k - 3) - hertzsprungA j (k - 4))
  have hc_eq (m : ℕ) (hm : m ≤ n) : (configCount 1 1 m m : ℤ) =
      ∑ j ∈ Finset.range (n + 1), f m j := by
    rw [configCount_1_1_eq_sum_hertzsprungA]
    symm
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [f, show j ≤ m by omega]
    · intro j _ hnot
      rw [Finset.mem_range] at hnot
      simp [f, show ¬ j ≤ m by omega]
  have htel (j : ℕ) (hj : j ≤ n) :
      f n j - ((n : ℤ) + 1) * f (n - 1) j + ((n : ℤ) - 2) * f (n - 2) j +
        ((n : ℤ) - 5) * f (n - 3) j - ((n : ℤ) - 3) * f (n - 4) j =
      G j - (if j = 0 then 0 else G (j - 1)) := by
    set k : ℤ := (n : ℤ) - (j : ℤ)
    have hf_eq (s : ℕ) (hs : s ≤ 4) :
        f (n - s) j = (-1 : ℤ) ^ (n - j) * (j.factorial : ℤ) *
          ((-1 : ℤ) ^ s * hertzsprungA j (k - (s : ℤ))) := by
      by_cases hle : j ≤ n - s
      · simp only [f, hle, ↓reduceIte]
        have hsub : ((n - s : ℕ) : ℤ) - (j : ℤ) = k - (s : ℤ) := by omega
        have hpow : (-1 : ℤ) ^ (n - s - j) = (-1 : ℤ) ^ (n - j) * (-1 : ℤ) ^ s := by
          have h1 : n - j = (n - s - j) + s := by omega
          rw [h1, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
          simp
        rw [hsub, hpow]; ring
      · simp only [f, hle, ↓reduceIte]
        rw [hertzsprungA_neg (by omega : k - (s : ℤ) < 0)]; ring
    have hf0 : f n j = (-1 : ℤ) ^ (n - j) * (j.factorial : ℤ) *
        ((-1 : ℤ) ^ 0 * hertzsprungA j (k - (0 : ℕ))) := by
      simpa using hf_eq 0 (by omega)
    rw [hf0, hf_eq 1 (by omega), hf_eq 2 (by omega),
      hf_eq 3 (by omega), hf_eq 4 (by omega)]
    simp only [Nat.cast_zero, sub_zero, pow_zero, one_mul, Nat.cast_one, pow_one,
      Nat.cast_ofNat]
    cases j with
    | zero =>
      simp only [↓reduceIte, sub_zero, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one, G]
      have hk_eq : k = (n : ℤ) := by simp [k]
      simp only [hertzsprungA_zero_left, show k ≠ 0 by omega, show k - 1 ≠ 0 by omega,
        show k - 2 ≠ 0 by omega, show k - 3 ≠ 0 by omega, ↓reduceIte]
      by_cases hn4 : n = 4
      · subst hn4; simp [k]
      · split_ifs <;> omega
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, G]
      have hfac : (((j + 1) + 1).factorial : ℤ) = ((j : ℤ) + 2) * ((j + 1).factorial : ℤ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac' : ((j + 1).factorial : ℤ) = ((j : ℤ) + 1) * (j.factorial : ℤ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hpow : (-1 : ℤ) ^ (n - j) = -((-1 : ℤ) ^ (n - (j + 1))) := by
        have h1 : n - j = (n - (j + 1)) + 1 := by omega
        rw [h1, pow_succ]; ring
      have hkp : (n : ℤ) - (j : ℤ) = k + 1 := by simp [k]; omega
      rw [hpow, hkp]
      -- Apply the Pascal recurrence 3 times to eliminate `A(j, k + ...)` in favor of `A(j + 1,
      -- ...)`!
      have hp0 := hertzsprungA_pascal j (k + 1)
      have hp1 := hertzsprungA_pascal j k
      have hp2 := hertzsprungA_pascal j (k - 1)
      have hp3 := hertzsprungA_pascal j (k - 2)
      -- Apply the differential recurrence twice to `A(j + 1, *)`:
      have hd1 : ((k - 1) + 1) * hertzsprungA (j + 1) ((k - 1) + 1) -
          ((k - 1) - 1) * hertzsprungA (j + 1) ((k - 1) - 1) =
          2 * ((j + 1 : ℕ) : ℤ) * hertzsprungA (j + 1) (k - 1) := by
        by_cases hk1 : 1 ≤ k
        · exact hertzsprungA_diff (j + 1) (k - 1) (by omega)
        · have hk0 : k = 0 := by omega
          rw [hk0]
          simp [hertzsprungA_zero_right, hertzsprungA_neg (by omega : (-1 : ℤ) < 0),
            hertzsprungA_neg (by omega : (-2 : ℤ) < 0)]
      have hd2 : ((k - 2) + 1) * hertzsprungA (j + 1) ((k - 2) + 1) -
          ((k - 2) - 1) * hertzsprungA (j + 1) ((k - 2) - 1) =
          2 * ((j + 1 : ℕ) : ℤ) * hertzsprungA (j + 1) (k - 2) := by
        by_cases hk2 : 2 ≤ k
        · exact hertzsprungA_diff (j + 1) (k - 2) (by omega)
        · by_cases hk1 : k = 1
          · rw [hk1]
            simp [hertzsprungA_zero_right, hertzsprungA_neg (by omega : (-1 : ℤ) < 0),
              hertzsprungA_neg (by omega : (-2 : ℤ) < 0)]
          · have hk0 : k = 0 := by omega
            rw [hk0]
            simp [hertzsprungA_neg (by omega : (-1 : ℤ) < 0),
              hertzsprungA_neg (by omega : (-2 : ℤ) < 0),
              hertzsprungA_neg (by omega : (-3 : ℤ) < 0)]
      have hd3 : ((k - 3) + 1) * hertzsprungA (j + 1) ((k - 3) + 1) -
          ((k - 3) - 1) * hertzsprungA (j + 1) ((k - 3) - 1) =
          2 * ((j + 1 : ℕ) : ℤ) * hertzsprungA (j + 1) (k - 3) := by
        by_cases hk3 : 3 ≤ k
        · exact hertzsprungA_diff (j + 1) (k - 3) (by omega)
        · by_cases hk2 : k = 2
          · rw [hk2]
            simp [hertzsprungA_zero_right, hertzsprungA_neg (by omega : (-1 : ℤ) < 0),
              hertzsprungA_neg (by omega : (-2 : ℤ) < 0)]
          · by_cases hk1 : k = 1
            · rw [hk1]
              simp [hertzsprungA_neg (by omega : (-1 : ℤ) < 0),
                hertzsprungA_neg (by omega : (-2 : ℤ) < 0),
                hertzsprungA_neg (by omega : (-3 : ℤ) < 0)]
            · have hk0 : k = 0 := by omega
              rw [hk0]
              simp [hertzsprungA_neg (by omega : (-2 : ℤ) < 0),
                hertzsprungA_neg (by omega : (-3 : ℤ) < 0),
                hertzsprungA_neg (by omega : (-4 : ℤ) < 0)]
      have hnk : (n : ℤ) = ((j + 1 : ℕ) : ℤ) + k := by simp [k]
      have hfac2 : ((j + 2).factorial : ℤ) = (((j + 1 : ℕ) : ℤ) + 1) * ((j + 1).factorial : ℤ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hA_norm1 : (k + 1 - 1) = k := by ring
      have hA_norm2 : (k + 1 - 2) = k - 1 := by ring
      have hA_norm3 : (k + 1 - 3) = k - 2 := by ring
      have hA_norm4 : (k + 1 - 4) = k - 3 := by ring
      rw [hA_norm1, hA_norm2, hA_norm3, hA_norm4]
      rw [show (k - 1 + 1 : ℤ) = k by ring, show (k - 1 - 1 : ℤ) = k - 2 by ring] at hd1
      rw [show (k - 2 + 1 : ℤ) = k - 1 by ring, show (k - 2 - 1 : ℤ) = k - 3 by ring] at hd2
      rw [show (k - 3 + 1 : ℤ) = k - 2 by ring, show (k - 3 - 1 : ℤ) = k - 4 by ring] at hd3
      rw [show (k - 1 - 1 : ℤ) = k - 2 by ring] at hp2
      rw [show (k - 2 - 1 : ℤ) = k - 3 by ring] at hp3
      rw [hfac2, hnk]
      push_cast at hp1 hp2 hp3 hd1 hd2 hd3 ⊢
      rw [show (j : ℤ) + 1 + k - ((j : ℤ) + 1) = k by ring]
      -- Pure linear combination of `hp1, hp2, hp3, hd2, hd3`!
      have hcomb :
          (hertzsprungA (j + 1) k + ((j : ℤ) + 1 + k + 1) * hertzsprungA (j + 1) (k - 1) +
            ((j : ℤ) + 1 + k - 2) * hertzsprungA (j + 1) (k - 2) -
            ((j : ℤ) + 1 + k - 5) * hertzsprungA (j + 1) (k - 3) -
            ((j : ℤ) + 1 + k - 3) * hertzsprungA (j + 1) (k - 4)) -
          (((j : ℤ) + 1 + 1) * (hertzsprungA (j + 1) (k - 1) + 3 * hertzsprungA (j + 1) (k - 2) +
            hertzsprungA (j + 1) (k - 3) - hertzsprungA (j + 1) (k - 4)) +
           (hertzsprungA j k + 3 * hertzsprungA j (k - 1) + hertzsprungA j (k - 2) -
            hertzsprungA j (k - 3))) = 0 := by linarith
      have hmul := congrArg (fun x ↦ (-1 : ℤ) ^ (n - (j + 1)) * ((j + 1).factorial : ℤ) * x) hcomb
      simp only [mul_zero] at hmul
      linarith
  -- Sum `htel` over `j ∈ Finset.range (n + 1)` and telescope!
  have hsum_lhs :
      (configCount 1 1 n n : ℤ) -
      ((n : ℤ) + 1) * (configCount 1 1 (n - 1) (n - 1) : ℤ) +
      ((n : ℤ) - 2) * (configCount 1 1 (n - 2) (n - 2) : ℤ) +
      ((n : ℤ) - 5) * (configCount 1 1 (n - 3) (n - 3) : ℤ) -
      ((n : ℤ) - 3) * (configCount 1 1 (n - 4) (n - 4) : ℤ) =
      ∑ j ∈ Finset.range (n + 1), (G j - if j = 0 then 0 else G (j - 1)) := by
    rw [hc_eq n (le_refl _), hc_eq (n - 1) (by omega), hc_eq (n - 2) (by omega),
      hc_eq (n - 3) (by omega), hc_eq (n - 4) (by omega)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact htel j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have htel_sum :
      ∑ j ∈ Finset.range (n + 1), (G j - if j = 0 then 0 else G (j - 1)) = G n := by
    have aux : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (G j - if j = 0 then 0 else G (j - 1)) =
      G m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        simp
    exact aux n
  have hGn : G n = 0 := by
    simp [G, hertzsprungA_neg (by omega : (-1 : ℤ) < 0),
      hertzsprungA_neg (by omega : (-2 : ℤ) < 0),
      hertzsprungA_neg (by omega : (-3 : ℤ) < 0),
      hertzsprungA_neg (by omega : (-4 : ℤ) < 0)]
  linarith

/-! ### Table 1 Values -/

private lemma configCount_1_1_2 : configCount 1 1 2 2 = 0 := by
  have h := configCount_reduced_eq_zero (c := 1) (r := 1) (i := 2) (by omega) (by omega)
    (by omega) (by decide) (by omega)
  simpa using h

private lemma configCount_1_1_3 : configCount 1 1 3 3 = 0 := by
  have h := configCount_reduced_eq_zero (c := 1) (r := 1) (i := 3) (by omega) (by omega)
    (by omega) (by decide) (by omega)
  simpa using h

/-- Table 1: exact values of $c_1(n) = c_{(1, 1)}(n, n)$
for all $4 \le n \le 13$. -/
theorem table1_values :
    configCount 1 1 4 4 = 2 ∧
    configCount 1 1 5 5 = 14 ∧
    configCount 1 1 6 6 = 90 ∧
    configCount 1 1 7 7 = 646 ∧
    configCount 1 1 8 8 = 5242 ∧
    configCount 1 1 9 9 = 47622 ∧
    configCount 1 1 10 10 = 479306 ∧
    configCount 1 1 11 11 = 5296790 ∧
    configCount 1 1 12 12 = 63779034 ∧
    configCount 1 1 13 13 = 831283558 := by
  have h0 : (configCount 1 1 0 0 : ℤ) = 1 := by exact_mod_cast configCount_zero_zero 1 1
  have h1 : (configCount 1 1 1 1 : ℤ) = 1 := by exact_mod_cast configCount_1_1_1_1
  have h2 : (configCount 1 1 2 2 : ℤ) = 0 := by exact_mod_cast configCount_1_1_2
  have h3 : (configCount 1 1 3 3 : ℤ) = 0 := by exact_mod_cast configCount_1_1_3
  have h4 : (configCount 1 1 4 4 : ℤ) = 2 := by
    exact_mod_cast configCount_4c_4r (c := 1) (r := 1) (by omega) (by omega)
  have h5 : (configCount 1 1 5 5 : ℤ) = 14 := by
    have := riordan_recurrence 5 (by omega); norm_num at this; linarith
  have h6 : (configCount 1 1 6 6 : ℤ) = 90 := by
    have := riordan_recurrence 6 (by omega); norm_num at this; linarith
  have h7 : (configCount 1 1 7 7 : ℤ) = 646 := by
    have := riordan_recurrence 7 (by omega); norm_num at this; linarith
  have h8 : (configCount 1 1 8 8 : ℤ) = 5242 := by
    have := riordan_recurrence 8 (by omega); norm_num at this; linarith
  have h9 : (configCount 1 1 9 9 : ℤ) = 47622 := by
    have := riordan_recurrence 9 (by omega); norm_num at this; linarith
  have h10 : (configCount 1 1 10 10 : ℤ) = 479306 := by
    have := riordan_recurrence 10 (by omega); norm_num at this; linarith
  have h11 : (configCount 1 1 11 11 : ℤ) = 5296790 := by
    have := riordan_recurrence 11 (by omega); norm_num at this; linarith
  have h12 : (configCount 1 1 12 12 : ℤ) = 63779034 := by
    have := riordan_recurrence 12 (by omega); norm_num at this; linarith
  have h13 : (configCount 1 1 13 13 : ℤ) = 831283558 := by
    have := riordan_recurrence 13 (by omega); norm_num at this; linarith
  refine ⟨by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩

end Papers.arxiv_2411_02251
