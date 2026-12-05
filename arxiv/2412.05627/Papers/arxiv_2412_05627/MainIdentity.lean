module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Furusawa, Tomo Narahara, "On a
   certain identity for the cotangent zeta finite Dirichlet series and its application to the
   Berndt--Arakawa formula", arXiv:2412.05627, https://arxiv.org/abs/2412.05627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05627.InnerSums
public import Papers.arxiv_2412_05627.SecondDeformation

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotics of `T_m^{(1)}(k)` and `T_m^{(2)}(k)` and Main Asymptotic Identity

This module formalizes Subsubsection 2.2.4 and Theorem `\ref{main theorem}`
(`\eqref{main identity2}`) of Furusawa and Narahara under the standard Lean axioms. Combining the
inner-sum bounds for `T_m^{(1)}(k)` and `T_m^{(2)}(k)`, the boundary fractional-part rewrite, the
first deformation expansion (`\eqref{e: first m=2}`), and the `U_m(k)` asymptotic
(`\eqref{u-0}`), it proves the `O(k⁻¹)` asymptotic identity relating `ξ_K(2m - 1, α)` and
`ξ_k(2m - 1, V α)`.

## Main declarations

* `Papers.arxiv_2412_05627.t2_boundary_denom_eq`,
  `Papers.arxiv_2412_05627.c_inv_mul_one_sub_fract_le`: exact boundary denominator rewrite and
  positivity lower bound `c⁻¹ (1 - {k / η}) ≤ 1 - {(K - a u)/c} - c⁻¹ {k / η}`.
* `Papers.arxiv_2412_05627.t1Sum_asymptotic`: asymptotic formula `\eqref{t_m^1-1}` for
  `T_m^{(1)}(k)`.
* `Papers.arxiv_2412_05627.t2Sum_asymptotic`: asymptotic formula `\eqref{t_m^2-1}` for
  `T_m^{(2)}(k)`.
* `Papers.arxiv_2412_05627.main_theorem`: the main asymptotic identity
  `\eqref{main identity2}` for `ξ_K(2m - 1, α) - η^{2m - 2} ξ_k(2m - 1, V α)`.

## Source correspondence

* Subsection 1.2, Theorem `\ref{main theorem}`, Equation `\eqref{main identity2}`:
  `main_theorem`.
* Subsubsection 2.2.4, Equations `\eqref{t_m^1-0}`, `\eqref{second term}`, `\eqref{t_m^1-1}`:
  `t1Sum_asymptotic`.
* Subsubsection 2.2.4, Equations `\eqref{t_m^2-0}`, `\eqref{t_m^2-1}`, `\eqref{s_m(k)-2}`:
  `t2_boundary_denom_eq`, `c_inv_mul_one_sub_fract_le`, `t2Sum_asymptotic`, `main_theorem`.

## Formalization Notes

None (minor typographical index misprints `v^{2m-2}` at line 801 and `K - a u` at line 826 are
corrected silently to `u^{2m-2}` and `K - a k`).
-/

public section

noncomputable section

open Asymptotics Filter

open scoped MatrixGroups Real

namespace Papers.arxiv_2412_05627

/-! ### Elementary partial-fraction sum bounds and `finiteCotZeta` indexing -/

private lemma sum_Icc_one_sq_inv_le (N : ℤ) :
    ∑ v ∈ Finset.Icc (1 : ℤ) N, (1 : ℝ) / (v : ℝ) ^ 2 ≤ 2 := by
  rcases le_or_gt N 0 with hN0 | hN1
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]; norm_num
  · by_cases hN_eq : N = 1
    · subst hN_eq; rw [Finset.Icc_self, Finset.sum_singleton]; norm_num
    · have hN2 : 2 ≤ N := by omega
      have hsplit : Finset.Icc (1 : ℤ) N = insert 1 (Finset.Icc (2 : ℤ) N) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hterm : ∀ v ∈ Finset.Icc (2 : ℤ) N,
          (1 : ℝ) / (v : ℝ) ^ 2 ≤ 1 / ((v : ℝ) - 1) - 1 / (v : ℝ) := fun v hv ↦ by
        rw [Finset.mem_Icc] at hv
        have hv2 : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv.1
        have hv1 : (0 : ℝ) < (v : ℝ) - 1 := by linarith
        have hv0 : (0 : ℝ) < (v : ℝ) := by linarith
        rw [show 1 / ((v : ℝ) - 1) - 1 / (v : ℝ) = 1 / (((v : ℝ) - 1) * (v : ℝ)) by
          field_simp [hv1.ne', hv0.ne']; ring]
        exact div_le_div_of_nonneg_left zero_le_one (mul_pos hv1 hv0) (by nlinarith)
      have htel : ∑ v ∈ Finset.Icc (2 : ℤ) N, (1 / ((v : ℝ) - 1) - 1 / (v : ℝ)) =
          1 - 1 / (N : ℝ) := by
        rw [Finset.sum_sub_distrib]
        have hshift : ∑ v ∈ Finset.Icc (2 : ℤ) N, (1 : ℝ) / ((v : ℝ) - 1) =
            ∑ v ∈ Finset.Icc (1 : ℤ) (N - 1), (1 : ℝ) / (v : ℝ) := by
          refine Finset.sum_bij (fun v _ ↦ v - 1)
            (fun v hv ↦ by simp only [Finset.mem_Icc] at hv ⊢; omega)
            (fun _ _ _ _ h ↦ by omega)
            (fun v hv ↦ by
              simp only [Finset.mem_Icc] at hv
              exact ⟨v + 1, Finset.mem_Icc.mpr (by omega), by omega⟩)
            (fun v _ ↦ by push_cast; rfl)
        rw [hshift]
        have hs1 : Finset.Icc (1 : ℤ) (N - 1) = insert 1 (Finset.Icc (2 : ℤ) (N - 1)) := by
          ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hs2 : Finset.Icc (2 : ℤ) N = insert N (Finset.Icc (2 : ℤ) (N - 1)) := by
          ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hs1, hs2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        simp only [Int.cast_one, div_one]; ring
      have hN_pos : (0 : ℝ) < (N : ℝ) := Int.cast_pos.mpr (by omega)
      have hle := (Finset.sum_le_sum hterm).trans_eq htel
      have h1 : (1 : ℝ) / ((1 : ℤ) : ℝ) ^ 2 = 1 := by norm_num
      linarith [div_nonneg zero_le_one hN_pos.le]

private lemma sum_Icc_sq_mul_sub_le (K : ℤ) (hK : 1 ≤ K) :
    ∑ v ∈ Finset.Icc (1 : ℤ) (K - 1), (1 : ℝ) / ((v : ℝ) ^ 2 * ((K : ℝ) - (v : ℝ))) ≤
      4 / (K : ℝ) := by
  have hKR : (0 : ℝ) < (K : ℝ) := Int.cast_pos.mpr hK
  have hsplit : ∀ v ∈ Finset.Icc (1 : ℤ) (K - 1),
      (1 : ℝ) / ((v : ℝ) ^ 2 * ((K : ℝ) - (v : ℝ))) =
        (1 / (K : ℝ)) * (1 / (v : ℝ) ^ 2) +
          (1 / (K : ℝ) ^ 2) * (1 / (v : ℝ) + 1 / ((K : ℝ) - (v : ℝ))) := fun v hv ↦ by
    rw [Finset.mem_Icc] at hv
    have hv0 : (v : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hkv0 : (K : ℝ) - (v : ℝ) ≠ 0 := by
      have : (v : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : v < K)
      linarith
    field_simp [hKR.ne', hv0, hkv0]; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpart1 : (1 / (K : ℝ)) * ∑ v ∈ Finset.Icc (1 : ℤ) (K - 1), (1 : ℝ) / (v : ℝ) ^ 2 ≤
      2 / (K : ℝ) := by
    calc (1 / (K : ℝ)) * ∑ v ∈ Finset.Icc (1 : ℤ) (K - 1), (1 : ℝ) / (v : ℝ) ^ 2
        ≤ (1 / (K : ℝ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_sq_inv_le (K - 1)) (by positivity)
      _ = 2 / (K : ℝ) := by ring
  have hterm2 : ∀ v ∈ Finset.Icc (1 : ℤ) (K - 1),
      1 / (v : ℝ) + 1 / ((K : ℝ) - (v : ℝ)) ≤ 2 := fun v hv ↦ by
    rw [Finset.mem_Icc] at hv
    have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv.1
    have hkv1 : (1 : ℝ) ≤ (K : ℝ) - (v : ℝ) := by exact_mod_cast (by omega : 1 ≤ K - v)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hv1,
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hkv1]
  have hcard : ((Finset.Icc (1 : ℤ) (K - 1)).card : ℝ) ≤ (K : ℝ) := by
    rw [Int.card_Icc]; exact_mod_cast (by omega : ((K - 1 + 1 - 1).toNat : ℤ) ≤ K)
  have hsum2 : ∑ v ∈ Finset.Icc (1 : ℤ) (K - 1), (1 / (v : ℝ) + 1 / ((K : ℝ) - (v : ℝ))) ≤
      2 * (K : ℝ) := by
    calc ∑ v ∈ Finset.Icc (1 : ℤ) (K - 1), (1 / (v : ℝ) + 1 / ((K : ℝ) - (v : ℝ)))
        ≤ (Finset.Icc (1 : ℤ) (K - 1)).card • (2 : ℝ) :=
          Finset.sum_le_card_nsmul _ _ _ hterm2
      _ = ((Finset.Icc (1 : ℤ) (K - 1)).card : ℝ) * 2 := nsmul_eq_mul _ _
      _ ≤ (K : ℝ) * 2 := by linarith
      _ = 2 * (K : ℝ) := by ring
  have hpart2 : (1 / (K : ℝ) ^ 2) *
      ∑ v ∈ Finset.Icc (1 : ℤ) (K - 1), (1 / (v : ℝ) + 1 / ((K : ℝ) - (v : ℝ))) ≤
      2 / (K : ℝ) := by
    calc (1 / (K : ℝ) ^ 2) *
          ∑ v ∈ Finset.Icc (1 : ℤ) (K - 1), (1 / (v : ℝ) + 1 / ((K : ℝ) - (v : ℝ)))
        ≤ (1 / (K : ℝ) ^ 2) * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = 2 / (K : ℝ) := by field_simp [hKR.ne']
  exact (add_le_add hpart1 hpart2).trans_eq (by ring)

private lemma finiteCotZeta_eq_sum_Icc_int (K : ℕ) (m : ℕ) (α : ℝ) :
    finiteCotZeta K m α =
      ∑ n ∈ Finset.Icc (1 : ℤ) (K : ℤ),
        (1 / (n : ℝ) ^ (2 * m - 1)) * Real.cot (Real.pi * (α * (n : ℝ))) := by
  rw [finiteCotZeta_def]
  refine Finset.sum_bij (fun n _ ↦ (n : ℤ))
    (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
    (fun _ _ _ _ h ↦ by exact_mod_cast h)
    (fun z hz ↦ by
      rw [Finset.mem_Icc] at hz
      exact ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg (by omega)⟩)
    (fun n _ ↦ by push_cast; ring)

/-! ### Asymptotics of `T_m^{(1)}(k)` and `T_m^{(2)}(k)` -/

/-- Asymptotic expansion (`\eqref{t_m^1-1}`) of `T_m^{(1)}(k)` for irrational `α`, `c > 0`,
`η = c α + d > 0`, and `m ≥ 2`. -/
theorem t1Sum_asymptotic {α : ℝ} (hα : Irrational α) {c d : ℤ}
    (hc : 0 < c) (hη : 0 < (c : ℝ) * α + (d : ℝ)) {m : ℕ} (hm : 2 ≤ m) :
    let η : ℝ := (c : ℝ) * α + (d : ℝ);
    (fun k : ℕ ↦
      t1Sum k m c d α η - Real.pi * finiteCotZeta ⌊(k : ℝ) / η⌋.toNat m α) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ))⁻¹) := by
  intro η
  have hη' : 0 < η := hη
  obtain ⟨k₀, C, hC, hk_bd⟩ := t1InnerSum_asymp_bound hα hc hη
  have hK_bigO : (fun k : ℕ ↦
      t1Sum k m c d α η - Real.pi * finiteCotZeta ⌊(k : ℝ) / η⌋.toNat m α) =O[atTop]
      (fun k : ℕ ↦ ((⌊(k : ℝ) / η⌋.toNat : ℝ))⁻¹) := by
    rw [isBigO_iff]
    refine ⟨C * (1 + 4 / η),
      Filter.eventually_atTop.mpr ⟨max k₀ (Nat.ceil η + 1), fun k hk ↦ ?_⟩⟩
    have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) hk
    have hk_ceil : η ≤ (k : ℝ) := by
      have h1 : η ≤ (Nat.ceil η : ℝ) := Nat.le_ceil η
      have h2 : (Nat.ceil η + 1 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hk
      linarith
    set K : ℤ := ⌊(k : ℝ) / η⌋
    have hK1 : 1 ≤ K := Int.le_floor.mpr (by simpa using (one_le_div hη').mpr hk_ceil)
    have hK_toNat : (K.toNat : ℤ) = K := Int.toNat_of_nonneg (by omega)
    have hK_cast : (K.toNat : ℝ) = (K : ℝ) := by exact_mod_cast hK_toNat
    have hK_pos : (0 : ℝ) < (K : ℝ) := Int.cast_pos.mpr hK1
    have hdiff_eq : t1Sum k m c d α η - Real.pi * finiteCotZeta K.toNat m α =
        ∑ v ∈ Finset.Icc (1 : ℤ) K,
          (1 / (v : ℝ) ^ (2 * m - 1)) *
            (t1InnerSum k c d α v - Real.pi * Real.cot (Real.pi * (α * (v : ℝ)))) := by
      rw [t1Sum_eq_sum_t1InnerSum, finiteCotZeta_eq_sum_Icc_int, hK_toNat, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    have hterm_le : ∀ v ∈ Finset.Icc (1 : ℤ) K,
        |(1 / (v : ℝ) ^ (2 * m - 1)) *
            (t1InnerSum k c d α v - Real.pi * Real.cot (Real.pi * (α * (v : ℝ))))| ≤
          C * (1 / ((v : ℝ) ^ (2 * m - 2) * ((k : ℝ) - η * (v : ℝ) + 1))) := fun v hv ↦ by
      have hv_mem := Finset.mem_Icc.mp hv
      have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_mem.1
      have hv0 : (v : ℝ) ≠ 0 := by linarith
      have hden_pos : 0 < (k : ℝ) - η * (v : ℝ) + 1 := by
        linarith [(le_div_iff₀ hη').mp (Int.le_floor.mp hv_mem.2)]
      have h2m : 2 * m - 1 = (2 * m - 2) + 1 := by omega
      have hinner := hk_bd k hk0 v hv
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (v : ℝ) ^ (2 * m - 1)) *
              |t1InnerSum k c d α v - Real.pi * Real.cot (Real.pi * (α * (v : ℝ)))|
          ≤ (1 / (v : ℝ) ^ (2 * m - 1)) *
              (C * ((v : ℝ) / ((k : ℝ) - η * (v : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hinner (by positivity)
        _ = C * (1 / ((v : ℝ) ^ (2 * m - 2) * ((k : ℝ) - η * (v : ℝ) + 1))) := by
            rw [h2m, pow_succ]; field_simp [hv0, hden_pos.ne']
    have hsplit_K : Finset.Icc (1 : ℤ) K = insert K (Finset.Icc (1 : ℤ) (K - 1)) := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have htop_le : 1 / ((K : ℝ) ^ (2 * m - 2) * ((k : ℝ) - η * (K : ℝ) + 1)) ≤ 1 / (K : ℝ) := by
      have hK_le : (K : ℝ) ≤ (k : ℝ) / η := Int.floor_le ((k : ℝ) / η)
      have hden1 : 1 ≤ (k : ℝ) - η * (K : ℝ) + 1 := by
        linarith [(le_div_iff₀ hη').mp hK_le]
      have hK_pow : (K : ℝ) ≤ (K : ℝ) ^ (2 * m - 2) := by
        have h1 : (K : ℝ) ^ 1 ≤ (K : ℝ) ^ (2 * m - 2) :=
          pow_le_pow_right₀ (by exact_mod_cast hK1) (by omega)
        simpa using h1
      exact one_div_le_one_div_of_le hK_pos (by nlinarith)
    have hsub_le : ∀ v ∈ Finset.Icc (1 : ℤ) (K - 1),
        1 / ((v : ℝ) ^ (2 * m - 2) * ((k : ℝ) - η * (v : ℝ) + 1)) ≤
          η⁻¹ * (1 / ((v : ℝ) ^ 2 * ((K : ℝ) - (v : ℝ)))) := fun v hv ↦ by
      rw [Finset.mem_Icc] at hv
      have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv.1
      have hKv_pos : 0 < (K : ℝ) - (v : ℝ) := by exact_mod_cast (by omega : 0 < K - v)
      have hK_le : η * (K : ℝ) ≤ (k : ℝ) := by
        linarith [(le_div_iff₀ hη').mp (Int.floor_le ((k : ℝ) / η))]
      have hden_ge : η * ((K : ℝ) - (v : ℝ)) ≤ (k : ℝ) - η * (v : ℝ) + 1 := by linarith
      have hv_pow : (v : ℝ) ^ 2 ≤ (v : ℝ) ^ (2 * m - 2) := pow_le_pow_right₀ hv1 (by omega)
      calc 1 / ((v : ℝ) ^ (2 * m - 2) * ((k : ℝ) - η * (v : ℝ) + 1))
          ≤ 1 / ((v : ℝ) ^ 2 * (η * ((K : ℝ) - (v : ℝ)))) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul hv_pow hden_ge (by positivity) (by positivity))
        _ = η⁻¹ * (1 / ((v : ℝ) ^ 2 * ((K : ℝ) - (v : ℝ)))) := by
            field_simp [hη'.ne']
    have hsum_le :
        ∑ v ∈ Finset.Icc (1 : ℤ) K,
            1 / ((v : ℝ) ^ (2 * m - 2) * ((k : ℝ) - η * (v : ℝ) + 1)) ≤
          (1 + 4 / η) / (K : ℝ) := by
      rw [hsplit_K, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hpart := (Finset.sum_le_sum hsub_le).trans_eq (Finset.mul_sum _ _ _).symm
      have hpart' := hpart.trans (mul_le_mul_of_nonneg_left (sum_Icc_sq_mul_sub_le K hK1)
        (inv_nonneg.mpr hη'.le))
      linarith [show η⁻¹ * (4 / (K : ℝ)) = (4 / η) / (K : ℝ) by ring,
        show (1 + 4 / η) / (K : ℝ) = 1 / (K : ℝ) + (4 / η) / (K : ℝ) by ring]
    have hnorm_rhs : ‖((K.toNat : ℝ))⁻¹‖ = (K.toNat : ℝ)⁻¹ :=
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs, hnorm_rhs, hdiff_eq]
    calc |∑ v ∈ Finset.Icc (1 : ℤ) K,
            (1 / (v : ℝ) ^ (2 * m - 1)) *
              (t1InnerSum k c d α v - Real.pi * Real.cot (Real.pi * (α * (v : ℝ))))|
        ≤ ∑ v ∈ Finset.Icc (1 : ℤ) K,
            |(1 / (v : ℝ) ^ (2 * m - 1)) *
              (t1InnerSum k c d α v - Real.pi * Real.cot (Real.pi * (α * (v : ℝ))))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Finset.Icc (1 : ℤ) K,
            C * (1 / ((v : ℝ) ^ (2 * m - 2) * ((k : ℝ) - η * (v : ℝ) + 1))) :=
          Finset.sum_le_sum hterm_le
      _ = C * ∑ v ∈ Finset.Icc (1 : ℤ) K,
            1 / ((v : ℝ) ^ (2 * m - 2) * ((k : ℝ) - η * (v : ℝ) + 1)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C * ((1 + 4 / η) / (K : ℝ)) := mul_le_mul_of_nonneg_left hsum_le hC.le
      _ = C * (1 + 4 / η) * (K.toNat : ℝ)⁻¹ := by rw [hK_cast]; ring
  exact hK_bigO.trans (inv_floor_div_isBigO hη)

/-- Exact identity for the shifted denominator `V α u + ⌊(K - a u) / c⌋ + 1` in terms of
`(k - u) / (c η)` and fractional parts. -/
lemma t2_boundary_denom_eq (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hc : 0 < V.1 1 0)
    {α : ℝ} (hη : 0 < (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ)) (k : ℕ) (u : ℤ) :
    let a : ℤ := V.1 0 0;
    let c : ℤ := V.1 1 0;
    let η : ℝ := (c : ℝ) * α + (V.1 1 1 : ℝ);
    let K : ℤ := ⌊(k : ℝ) / η⌋;
    mobiusAction V α * (u : ℝ) + (⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ : ℝ) + 1 =
      ((k : ℝ) - (u : ℝ)) / ((c : ℝ) * η) +
        (1 - Int.fract (((K - a * u : ℤ) : ℝ) / (c : ℝ)) -
          (c : ℝ)⁻¹ * Int.fract ((k : ℝ) / η)) := by
  intro a c η K
  have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hdetR : (V.1 0 0 : ℝ) * (V.1 1 1 : ℝ) - (V.1 0 1 : ℝ) * (V.1 1 0 : ℝ) = 1 := by
    exact_mod_cast sl2_det_coord V
  have hmob1 : (c : ℝ) * mobiusAction V α = (a : ℝ) - 1 / η := by
    rw [mobiusAction_def]; dsimp only [a, c, η]; field_simp [hη.ne']; linear_combination -hdetR
  have hmob : (c : ℝ) * (mobiusAction V α * (u : ℝ)) = (a : ℝ) * (u : ℝ) - (u : ℝ) / η := by
    calc (c : ℝ) * (mobiusAction V α * (u : ℝ))
        = ((c : ℝ) * mobiusAction V α) * (u : ℝ) := by ring
      _ = ((a : ℝ) - 1 / η) * (u : ℝ) := by rw [hmob1]
      _ = (a : ℝ) * (u : ℝ) - (u : ℝ) / η := by ring
  have hfl_K : (K : ℝ) = (k : ℝ) / η - Int.fract ((k : ℝ) / η) := by
    linarith [Int.floor_add_fract ((k : ℝ) / η)]
  have hfl_u : (⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ : ℝ) =
      ((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ) -
        Int.fract (((K - a * u : ℤ) : ℝ) / (c : ℝ)) := by
    have hcast : (((K - a * u : ℤ) : ℝ) / (c : ℝ)) = ((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ) := by
      push_cast; ring
    rw [hcast]
    linarith [Int.floor_add_fract (((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ))]
  rw [hfl_u]
  have hmul : (c : ℝ) * (mobiusAction V α * (u : ℝ)) + ((K : ℝ) - (a : ℝ) * (u : ℝ)) =
      ((k : ℝ) - (u : ℝ)) / η - Int.fract ((k : ℝ) / η) := by
    rw [hmob, hfl_K]; ring
  calc mobiusAction V α * (u : ℝ) +
          (((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ) -
            Int.fract (((K - a * u : ℤ) : ℝ) / (c : ℝ))) + 1
      = ((c : ℝ) * (mobiusAction V α * (u : ℝ)) + ((K : ℝ) - (a : ℝ) * (u : ℝ))) / (c : ℝ) +
          1 - Int.fract (((K - a * u : ℤ) : ℝ) / (c : ℝ)) := by
        field_simp [hcR]; ring
    _ = (((k : ℝ) - (u : ℝ)) / η - Int.fract ((k : ℝ) / η)) / (c : ℝ) +
          1 - Int.fract (((K - a * u : ℤ) : ℝ) / (c : ℝ)) := by rw [hmul]
    _ = ((k : ℝ) - (u : ℝ)) / ((c : ℝ) * η) +
          (1 - Int.fract (((K - a * u : ℤ) : ℝ) / (c : ℝ)) -
            (c : ℝ)⁻¹ * Int.fract ((k : ℝ) / η)) := by
        field_simp [hcR, hη.ne']; ring

/-- Lower bound `c⁻¹ (1 - {x}) ≤ 1 - {n / c} - c⁻¹ {x}` for `0 < c` and `n : ℤ`. -/
lemma c_inv_mul_one_sub_fract_le {c : ℤ} (hc : 0 < c) (n : ℤ) (x : ℝ) :
    (c : ℝ)⁻¹ * (1 - Int.fract x) ≤
      1 - Int.fract ((n : ℝ) / (c : ℝ)) - (c : ℝ)⁻¹ * Int.fract x := by
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have hdiv : (n : ℝ) / (c : ℝ) = ((n % c : ℤ) : ℝ) / (c : ℝ) + ((n / c : ℤ) : ℝ) := by
    have hmod : c * (n / c) + n % c = n := Int.mul_ediv_add_emod n c
    have hmodR := congrArg (Int.cast (R := ℝ)) hmod
    push_cast at hmodR
    field_simp [hcR.ne']
    linarith [hmodR]
  have hmod_nn : 0 ≤ ((n % c : ℤ) : ℝ) / (c : ℝ) := by
    have h0 : (0 : ℝ) ≤ ((n % c : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg n hc.ne'
    exact div_nonneg h0 hcR.le
  have hmod_lt : ((n % c : ℤ) : ℝ) / (c : ℝ) < 1 := by
    rw [div_lt_one hcR]
    exact_mod_cast Int.emod_lt_of_pos n hc
  have hfract : Int.fract ((n : ℝ) / (c : ℝ)) = ((n % c : ℤ) : ℝ) / (c : ℝ) := by
    rw [hdiv, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hmod_nn, hmod_lt⟩]
  have hlt : n % c < c := Int.emod_lt_of_pos n hc
  have hmod_le : ((n % c : ℤ) : ℝ) ≤ (c : ℝ) - 1 := by exact_mod_cast (by omega : n % c ≤ c - 1)
  have hfr_le : Int.fract ((n : ℝ) / (c : ℝ)) ≤ 1 - (c : ℝ)⁻¹ := by
    rw [hfract]
    calc ((n % c : ℤ) : ℝ) / (c : ℝ) ≤ ((c : ℝ) - 1) / (c : ℝ) :=
          div_le_div_of_nonneg_right hmod_le hcR.le
      _ = 1 - (c : ℝ)⁻¹ := by field_simp [hcR.ne']
  linarith [show (c : ℝ)⁻¹ * (1 - Int.fract x) = (c : ℝ)⁻¹ - (c : ℝ)⁻¹ * Int.fract x by ring]

/-- Asymptotic expansion (`\eqref{t_m^2-1}`) of `T_m^{(2)}(k)` for irrational `α`, `c > 0`,
`η = c α + d > 0`, and `m ≥ 2`. -/
theorem t2Sum_asymptotic {α : ℝ} (hα : Irrational α)
    (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hc : 0 < V.1 1 0)
    (hη : 0 < (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ)) {m : ℕ} (hm : 2 ≤ m) :
    let a : ℤ := V.1 0 0;
    let c : ℤ := V.1 1 0;
    let η : ℝ := (c : ℝ) * α + (V.1 1 1 : ℝ);
    (fun k : ℕ ↦
      t2Sum k m V α η -
        (Real.pi * finiteCotZeta k m (mobiusAction V α) -
          (1 / (k : ℝ) ^ (2 * m - 1)) *
            (1 / (1 - Int.fract (((⌊(k : ℝ) / η⌋ - a * (k : ℤ) : ℤ) : ℝ) / (c : ℝ)) -
              (c : ℝ)⁻¹ * Int.fract ((k : ℝ) / η))))) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ))⁻¹) := by
  intro a c η
  have hcR : (0 : ℝ) < (c : ℝ) := Int.cast_pos.mpr hc
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  obtain ⟨k₀, C, hC, hk_bd⟩ := t2InnerSum_asymp_bound hα V hc hη
  rw [isBigO_iff]
  refine ⟨C * (1 + 4 * η) + 4 * (c : ℝ) * η,
    Filter.eventually_atTop.mpr ⟨max k₀ 1, fun k hk ↦ ?_⟩⟩
  have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkR_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hkR1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  set K : ℤ := ⌊(k : ℝ) / η⌋
  let den : ℤ → ℝ := fun u ↦
    mobiusAction V α * (u : ℝ) + (⌊((K : ℝ) - (a : ℝ) * (u : ℝ)) / (c : ℝ)⌋ : ℝ) + 1
  have hden_pos : ∀ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
      ((k : ℝ) - (u : ℝ)) / ((c : ℝ) * η) < den u := fun u hu ↦ by
    rw [Finset.mem_Icc] at hu
    have hfr := c_inv_mul_one_sub_fract_le hc (K - a * u) ((k : ℝ) / η)
    have hfr_pos : 0 < (c : ℝ)⁻¹ * (1 - Int.fract ((k : ℝ) / η)) :=
      mul_pos (inv_pos.mpr hcR) (sub_pos.mpr (Int.fract_lt_one _))
    have hdeq := t2_boundary_denom_eq V hc hη k u
    dsimp only [den] at hdeq ⊢
    linarith [hdeq, hfr, hfr_pos]
  have hden_k : den (k : ℤ) =
      1 - Int.fract (((K - a * (k : ℤ) : ℤ) : ℝ) / (c : ℝ)) -
        (c : ℝ)⁻¹ * Int.fract ((k : ℝ) / η) := by
    have hdeq := t2_boundary_denom_eq V hc hη k (k : ℤ)
    dsimp only [den] at hdeq ⊢
    simpa using hdeq
  have hsplit_k : Finset.Icc (1 : ℤ) (k : ℤ) =
      insert (k : ℤ) (Finset.Icc (1 : ℤ) ((k : ℤ) - 1)) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hdiff_eq :
      t2Sum k m V α η -
          (Real.pi * finiteCotZeta k m (mobiusAction V α) -
            (1 / (k : ℝ) ^ (2 * m - 1)) * (1 / den (k : ℤ))) =
        (∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
          (1 / (u : ℝ) ^ (2 * m - 1)) *
            (t2InnerSum K V α u -
              (Real.pi * Real.cot (Real.pi * (mobiusAction V α * (u : ℝ))) - 1 / den u))) -
          ∑ u ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
            (1 / (u : ℝ) ^ (2 * m - 1)) * (1 / den u) := by
    rw [t2Sum_eq_sum_t2InnerSum, finiteCotZeta_eq_sum_Icc_int, Finset.mul_sum]
    have hsub1 :
        (∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
            (1 / (u : ℝ) ^ (2 * m - 1)) * t2InnerSum K V α u) -
          (∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
            Real.pi * ((1 / (u : ℝ) ^ (2 * m - 1)) *
              Real.cot (Real.pi * (mobiusAction V α * (u : ℝ))))) =
        (∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
          (1 / (u : ℝ) ^ (2 * m - 1)) *
            (t2InnerSum K V α u -
              (Real.pi * Real.cot (Real.pi * (mobiusAction V α * (u : ℝ))) - 1 / den u))) -
          ∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ), (1 / (u : ℝ) ^ (2 * m - 1)) * (1 / den u) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    have hboundary :
        (∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ), (1 / (u : ℝ) ^ (2 * m - 1)) * (1 / den u)) =
          (1 / (k : ℝ) ^ (2 * m - 1)) * (1 / den (k : ℤ)) +
            ∑ u ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
              (1 / (u : ℝ) ^ (2 * m - 1)) * (1 / den u) := by
      rw [hsplit_k, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      push_cast; rfl
    linarith
  have hmain_term_le : ∀ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
      |(1 / (u : ℝ) ^ (2 * m - 1)) *
          (t2InnerSum K V α u -
            (Real.pi * Real.cot (Real.pi * (mobiusAction V α * (u : ℝ))) - 1 / den u))| ≤
        C * (1 / ((u : ℝ) ^ (2 * m - 2) * ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ)))) :=
      fun u hu ↦ by
    have hu_mem := Finset.mem_Icc.mp hu
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_mem.1
    have hu0 : (u : ℝ) ≠ 0 := by linarith
    have hK_gt : (k : ℝ) / η - 1 < (K : ℝ) := Int.sub_one_lt_floor _
    have hu_le : (u : ℝ) / η ≤ (k : ℝ) / η :=
      div_le_div_of_nonneg_right (by exact_mod_cast hu_mem.2) hη.le
    have hden_pos' : 0 < (K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ) := by linarith
    have h2m : 2 * m - 1 = (2 * m - 2) + 1 := by omega
    have hinner := hk_bd k hk0 u hu
    dsimp only at hinner
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (u : ℝ) ^ (2 * m - 1)) *
            |t2InnerSum K V α u -
              (Real.pi * Real.cot (Real.pi * (mobiusAction V α * (u : ℝ))) - 1 / den u)|
        ≤ (1 / (u : ℝ) ^ (2 * m - 1)) *
            (C * ((u : ℝ) / ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ)))) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C * (1 / ((u : ℝ) ^ (2 * m - 2) * ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ)))) := by
          rw [h2m, pow_succ]; field_simp [hu0, hden_pos'.ne']
  have hsum1_le :
      |∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
          (1 / (u : ℝ) ^ (2 * m - 1)) *
            (t2InnerSum K V α u -
              (Real.pi * Real.cot (Real.pi * (mobiusAction V α * (u : ℝ))) - 1 / den u))| ≤
        C * (1 + 4 * η) / (k : ℝ) := by
    have htop_le : 1 / (((k : ℤ) : ℝ) ^ (2 * m - 2) *
        ((K : ℝ) - ((k : ℤ) : ℝ) / η + 1 + (c : ℝ))) ≤ 1 / (k : ℝ) := by
      have hK_gt : (k : ℝ) / η - 1 < (K : ℝ) := Int.sub_one_lt_floor _
      have hden1 : 1 ≤ (K : ℝ) - ((k : ℤ) : ℝ) / η + 1 + (c : ℝ) := by
        push_cast; linarith
      have hk_pow : (k : ℝ) ≤ ((k : ℤ) : ℝ) ^ (2 * m - 2) := by
        have h1 : (k : ℝ) ^ 1 ≤ (k : ℝ) ^ (2 * m - 2) := pow_le_pow_right₀ hkR1 (by omega)
        simpa using h1
      exact one_div_le_one_div_of_le hkR_pos (by nlinarith)
    have hsub_le : ∀ u ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
        1 / ((u : ℝ) ^ (2 * m - 2) * ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ))) ≤
          η * (1 / ((u : ℝ) ^ 2 * ((k : ℝ) - (u : ℝ)))) := fun u hu ↦ by
      rw [Finset.mem_Icc] at hu
      have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu.1
      have hku_pos : 0 < (k : ℝ) - (u : ℝ) := by exact_mod_cast (by omega : 0 < (k : ℤ) - u)
      have hK_gt : (k : ℝ) / η < (K : ℝ) + 1 := Int.lt_floor_add_one _
      have hden_ge : ((k : ℝ) - (u : ℝ)) / η ≤ (K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ) := by
        rw [sub_div]; linarith
      have hu_pow : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ (2 * m - 2) := pow_le_pow_right₀ hu1 (by omega)
      calc 1 / ((u : ℝ) ^ (2 * m - 2) * ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ)))
          ≤ 1 / ((u : ℝ) ^ 2 * (((k : ℝ) - (u : ℝ)) / η)) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul hu_pow hden_ge (by positivity) (by positivity))
        _ = η * (1 / ((u : ℝ) ^ 2 * ((k : ℝ) - (u : ℝ)))) := by
            field_simp [hη.ne']
    have hsum_inner :
        ∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
            1 / ((u : ℝ) ^ (2 * m - 2) * ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ))) ≤
          (1 + 4 * η) / (k : ℝ) := by
      rw [hsplit_k, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hpart := (Finset.sum_le_sum hsub_le).trans_eq (Finset.mul_sum _ _ _).symm
      have hpart' := hpart.trans (mul_le_mul_of_nonneg_left
        (sum_Icc_sq_mul_sub_le (k : ℤ) (by omega)) hη.le)
      have hcast : (((k : ℤ) : ℝ)) = (k : ℝ) := by simp
      rw [hcast] at hpart'
      calc 1 / (((k : ℤ) : ℝ) ^ (2 * m - 2) *
              ((K : ℝ) - ((k : ℤ) : ℝ) / η + 1 + (c : ℝ))) +
            ∑ u ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
              1 / ((u : ℝ) ^ (2 * m - 2) * ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ)))
          ≤ 1 / (k : ℝ) + η * (4 / (k : ℝ)) := add_le_add htop_le hpart'
        _ = (1 + 4 * η) / (k : ℝ) := by ring
    calc |∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
            (1 / (u : ℝ) ^ (2 * m - 1)) *
              (t2InnerSum K V α u -
                (Real.pi * Real.cot (Real.pi * (mobiusAction V α * (u : ℝ))) - 1 / den u))|
        ≤ ∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
            |(1 / (u : ℝ) ^ (2 * m - 1)) *
              (t2InnerSum K V α u -
                (Real.pi * Real.cot (Real.pi * (mobiusAction V α * (u : ℝ))) - 1 / den u))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
            C * (1 / ((u : ℝ) ^ (2 * m - 2) * ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ)))) :=
          Finset.sum_le_sum hmain_term_le
      _ = C * ∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
            1 / ((u : ℝ) ^ (2 * m - 2) * ((K : ℝ) - (u : ℝ) / η + 1 + (c : ℝ))) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C * ((1 + 4 * η) / (k : ℝ)) := mul_le_mul_of_nonneg_left hsum_inner hC.le
      _ = C * (1 + 4 * η) / (k : ℝ) := by ring
  have hsum2_le :
      |∑ u ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
          (1 / (u : ℝ) ^ (2 * m - 1)) * (1 / den u)| ≤
        4 * (c : ℝ) * η / (k : ℝ) := by
    have hterm2 : ∀ u ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
        0 ≤ (1 / (u : ℝ) ^ (2 * m - 1)) * (1 / den u) ∧
          (1 / (u : ℝ) ^ (2 * m - 1)) * (1 / den u) ≤
            (c : ℝ) * η * (1 / ((u : ℝ) ^ 2 * ((k : ℝ) - (u : ℝ)))) := fun u hu ↦ by
      have hu_mem := Finset.mem_Icc.mp hu
      have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_mem.1
      have hku_pos : 0 < (k : ℝ) - (u : ℝ) := by exact_mod_cast (by omega : 0 < (k : ℤ) - u)
      have hden_u := hden_pos u (Finset.mem_Icc.mpr ⟨hu_mem.1, by omega⟩)
      have hden_pos_u : 0 < den u := lt_trans (by positivity) hden_u
      have hu_pow : (u : ℝ) ^ 2 ≤ (u : ℝ) ^ (2 * m - 1) := pow_le_pow_right₀ hu1 (by omega)
      refine ⟨by positivity, ?_⟩
      calc (1 / (u : ℝ) ^ (2 * m - 1)) * (1 / den u)
          = 1 / ((u : ℝ) ^ (2 * m - 1) * den u) := by ring
        _ ≤ 1 / ((u : ℝ) ^ 2 * (((k : ℝ) - (u : ℝ)) / ((c : ℝ) * η))) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul hu_pow hden_u.le (by positivity) (by positivity))
        _ = (c : ℝ) * η * (1 / ((u : ℝ) ^ 2 * ((k : ℝ) - (u : ℝ)))) := by
            field_simp [hcR.ne', hη.ne']
    rw [abs_of_nonneg (Finset.sum_nonneg fun u hu ↦ (hterm2 u hu).1)]
    calc ∑ u ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
            (1 / (u : ℝ) ^ (2 * m - 1)) * (1 / den u)
        ≤ ∑ u ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
            (c : ℝ) * η * (1 / ((u : ℝ) ^ 2 * ((k : ℝ) - (u : ℝ)))) :=
          Finset.sum_le_sum fun u hu ↦ (hterm2 u hu).2
      _ = (c : ℝ) * η * ∑ u ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
            1 / ((u : ℝ) ^ 2 * ((k : ℝ) - (u : ℝ))) := (Finset.mul_sum _ _ _).symm
      _ ≤ (c : ℝ) * η * (4 / (k : ℝ)) := by
          have hbd := sum_Icc_sq_mul_sub_le (k : ℤ) (by omega)
          have hcast : (((k : ℤ) : ℝ)) = (k : ℝ) := by simp
          rw [hcast] at hbd
          exact mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 4 * (c : ℝ) * η / (k : ℝ) := by ring
  have hnorm_rhs : ‖((k : ℝ))⁻¹‖ = (k : ℝ)⁻¹ :=
    Real.norm_of_nonneg (inv_nonneg.mpr hkR_pos.le)
  rw [Real.norm_eq_abs, hnorm_rhs, ← hden_k, hdiff_eq]
  calc |∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
            (1 / (u : ℝ) ^ (2 * m - 1)) *
              (t2InnerSum K V α u -
                (Real.pi * Real.cot (Real.pi * (mobiusAction V α * (u : ℝ))) - 1 / den u)) -
          ∑ u ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
            (1 / (u : ℝ) ^ (2 * m - 1)) * (1 / den u)|
      ≤ |∑ u ∈ Finset.Icc (1 : ℤ) (k : ℤ),
            (1 / (u : ℝ) ^ (2 * m - 1)) *
              (t2InnerSum K V α u -
                (Real.pi * Real.cot (Real.pi * (mobiusAction V α * (u : ℝ))) - 1 / den u))| +
          |∑ u ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1),
            (1 / (u : ℝ) ^ (2 * m - 1)) * (1 / den u)| := abs_sub _ _
    _ ≤ C * (1 + 4 * η) / (k : ℝ) + 4 * (c : ℝ) * η / (k : ℝ) := add_le_add hsum1_le hsum2_le
    _ = (C * (1 + 4 * η) + 4 * (c : ℝ) * η) * ((k : ℝ))⁻¹ := by ring

/-! ### Main Asymptotic Identity -/

private lemma isBigO_re_of_complex {f : ℕ → ℂ} {c₀ : ℝ} {g : ℕ → ℝ}
    (h : (fun k : ℕ ↦ f k - (c₀ : ℂ)) =O[atTop] g) :
    (fun k : ℕ ↦ (f k).re - c₀) =O[atTop] g := by
  rw [isBigO_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨C, hC.mono fun k hk ↦ ?_⟩
  rw [Real.norm_eq_abs, show (f k).re - c₀ = (f k - (c₀ : ℂ)).re by simp]
  exact (Complex.abs_re_le_norm _).trans hk

private lemma two_pi_mul_berndtArakawaSum_eq {m : ℕ} (hm : 1 ≤ m) (c d : ℤ) (η : ℝ) :
    2 * Real.pi * berndtArakawaSum m c d η =
      (-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m) *
        ∑ l ∈ Finset.range (2 * m - 1),
          ∑ j ∈ Finset.range c.natAbs,
            (bernoulliFun (l + 1) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
              bernoulliFun (2 * m - (l + 1)) (Int.fract ((j : ℝ) / (c : ℝ)))) /
              (((l + 1).factorial : ℝ) * ((2 * m - (l + 1)).factorial : ℝ)) *
              η ^ (2 * m - 1 - (l + 1)) -
      (-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) *
        (∑ j ∈ Finset.range c.natAbs,
          (bernoulliFun 0 (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
            bernoulliFun (2 * m) (Int.fract ((j : ℝ) / (c : ℝ)))) /
            (((0 : ℕ).factorial : ℝ) * ((2 * m).factorial : ℝ)) *
            η ^ ((2 * m : ℤ) - 1) +
         ∑ j ∈ Finset.range c.natAbs,
          (bernoulliFun (2 * m) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
            bernoulliFun 0 (Int.fract ((j : ℝ) / (c : ℝ)))) /
            (((2 * m).factorial : ℝ) * ((0 : ℕ).factorial : ℝ)) *
            η ^ (-1 : ℤ)) := by
  have hm_succ : 2 * m = (2 * m - 1) + 1 := by omega
  have hpi : 2 * Real.pi * ((-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m - 1)) =
      (-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m) := by
    conv_rhs => rw [hm_succ, pow_succ]
    ring
  have hsign : -((-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m)) =
      (-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ]; ring
  rw [berndtArakawaSum_def, ← mul_assoc, hpi, Finset.sum_range_succ]
  have hrange_bot : Finset.range (2 * m) = insert 0 (Finset.Ico 1 (2 * m)) := by
    ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hrange_bot, Finset.sum_insert (by simp)]
  have hmid :
      (∑ l ∈ Finset.Ico 1 (2 * m), ∑ j ∈ Finset.range c.natAbs,
        (bernoulliFun l (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
          bernoulliFun (2 * m - l) (Int.fract (((j : ℤ) : ℝ) / (c : ℝ)))) /
          ((l.factorial : ℝ) * ((2 * m - l).factorial : ℝ)) *
          η ^ ((2 * m : ℤ) - (l : ℤ) - 1)) =
      ∑ l ∈ Finset.range (2 * m - 1), ∑ j ∈ Finset.range c.natAbs,
        (bernoulliFun (l + 1) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
          bernoulliFun (2 * m - (l + 1)) (Int.fract ((j : ℝ) / (c : ℝ)))) /
          (((l + 1).factorial : ℝ) * ((2 * m - (l + 1)).factorial : ℝ)) *
          η ^ (2 * m - 1 - (l + 1)) := by
    refine Finset.sum_bij (fun l _ ↦ l - 1)
      (fun l hl ↦ by rw [Finset.mem_Ico] at hl; rw [Finset.mem_range]; omega)
      (fun l₁ hl₁ l₂ hl₂ heq ↦ by rw [Finset.mem_Ico] at hl₁ hl₂; omega)
      (fun l hl ↦ by
        rw [Finset.mem_range] at hl
        exact ⟨l + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun l hl ↦ by
        rw [Finset.mem_Ico] at hl
        have hl_eq : l - 1 + 1 = l := by omega
        have hexp : (2 * m : ℤ) - (l : ℤ) - 1 = ((2 * m - 1 - l : ℕ) : ℤ) := by omega
        rw [hl_eq, hexp, zpow_natCast]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Int.cast_natCast])
  have h0_eq :
      (∑ j ∈ Finset.range c.natAbs,
        (bernoulliFun 0 (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
          bernoulliFun (2 * m - 0) (Int.fract (((j : ℤ) : ℝ) / (c : ℝ)))) /
          (((0 : ℕ).factorial : ℝ) * ((2 * m - 0).factorial : ℝ)) *
          η ^ ((2 * m : ℤ) - ((0 : ℕ) : ℤ) - 1)) =
      ∑ j ∈ Finset.range c.natAbs,
        (bernoulliFun 0 (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
          bernoulliFun (2 * m) (Int.fract ((j : ℝ) / (c : ℝ)))) /
          (((0 : ℕ).factorial : ℝ) * ((2 * m).factorial : ℝ)) *
          η ^ ((2 * m : ℤ) - 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ by
      simp only [Nat.sub_zero, Int.cast_natCast, Nat.cast_zero, sub_zero]
  have h2m_eq :
      (∑ j ∈ Finset.range c.natAbs,
        (bernoulliFun (2 * m) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
          bernoulliFun (2 * m - 2 * m) (Int.fract (((j : ℤ) : ℝ) / (c : ℝ)))) /
          (((2 * m).factorial : ℝ) * ((2 * m - 2 * m).factorial : ℝ)) *
          η ^ ((2 * m : ℤ) - ((2 * m : ℕ) : ℤ) - 1)) =
      ∑ j ∈ Finset.range c.natAbs,
        (bernoulliFun (2 * m) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
          bernoulliFun 0 (Int.fract ((j : ℝ) / (c : ℝ)))) /
          (((2 * m).factorial : ℝ) * ((0 : ℕ).factorial : ℝ)) *
          η ^ (-1 : ℤ) := by
    refine Finset.sum_congr rfl fun j _ ↦ by
      simp only [Nat.sub_self, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, sub_self, zero_sub]
  rw [hmid, h0_eq, h2m_eq, ← hsign]
  ring

/-- The main asymptotic identity (`\eqref{main identity2}`): for an irrational real number `α`,
`V = !![a, b; c, d] ∈ SL₂(ℤ)` with `c > 0` and `η = c α + d > 0`, and `m ≥ 2`, letting
`K = ⌊k / η⌋`,
`ξ_K(2m - 1, α) - η^{2m - 2} ξ_k(2m - 1, V α) + mainIdentityErrorTerm k m a c η
  = berndtArakawaSum m c d η + O(k⁻¹)` as `k → ∞`. -/
theorem main_theorem {α : ℝ} (hα : Irrational α)
    (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hc : 0 < V.1 1 0)
    (hη : 0 < (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ)) {m : ℕ} (hm : 2 ≤ m) :
    let a : ℤ := V.1 0 0;
    let c : ℤ := V.1 1 0;
    let d : ℤ := V.1 1 1;
    let η : ℝ := (c : ℝ) * α + (d : ℝ);
    (fun k : ℕ ↦
      finiteCotZeta ⌊(k : ℝ) / η⌋.toNat m α -
        η ^ (2 * m - 2) * finiteCotZeta k m (mobiusAction V α) +
        mainIdentityErrorTerm k m a c η -
        berndtArakawaSum m c d η) =O[atTop]
      (fun k : ℕ ↦ ((k : ℝ))⁻¹) := by
  intro a c d η
  have hS := doubleLatticeSum_first_asymptotic hm V hc hα hη
  dsimp only at hS
  have hU := isBigO_re_of_complex (uSum_asymptotic (by omega : 1 ≤ m) c d hc hη)
  have hT1 := t1Sum_asymptotic hα hc hη hm
  dsimp only at hT1
  have hT2 := t2Sum_asymptotic hα V hc hη hm
  dsimp only at hT2
  have hcomb :
      (fun k : ℕ ↦
        (2 * Real.pi) *
          (finiteCotZeta ⌊(k : ℝ) / η⌋.toNat m α -
            η ^ (2 * m - 2) * finiteCotZeta k m (mobiusAction V α) +
            mainIdentityErrorTerm k m a c η -
            berndtArakawaSum m c d η)) =O[atTop]
        (fun k : ℕ ↦ ((k : ℝ))⁻¹) := by
    have hlin := ((hS.sub hU).sub (hT1.const_mul_left 2)).add
      (hT2.const_mul_left (2 * η ^ (2 * m - 2)))
    refine hlin.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      (Eventually.of_forall fun _ ↦ rfl)
    have hreC : (doubleLatticeSum k m c d η : ℂ) =
        2 * (t1Sum k m c d α η : ℂ) -
          2 * (η : ℂ) ^ (2 * m - 2) * (t2Sum k m V α η : ℂ) + uSum k m c d η :=
      doubleLatticeSum_eq_t1_t2_u k (by omega : 1 ≤ m) V hc hα hη
    have hre := congrArg Complex.re hreC
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.add_re, Complex.ofReal_re] at hre
    have hba := two_pi_mul_berndtArakawaSum_eq (by omega : 1 ≤ m) c d η
    have herr : 2 * Real.pi * mainIdentityErrorTerm k m a c η =
        2 * η ^ (2 * m - 2) * ((1 / (k : ℝ) ^ (2 * m - 1)) *
          (1 / (1 - Int.fract (((⌊(k : ℝ) / η⌋ - a * (k : ℤ) : ℤ) : ℝ) / (c : ℝ)) -
            (c : ℝ)⁻¹ * Int.fract ((k : ℝ) / η)))) := by
      rw [mainIdentityErrorTerm_def]
      dsimp only
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi_ne]
    linear_combination hre + hba - herr
  simpa [mul_assoc, inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)] using
    hcomb.const_mul_left (2 * Real.pi)⁻¹

end Papers.arxiv_2412_05627
