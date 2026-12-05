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

public import Papers.arxiv_2412_05627.BernoulliAsymptotics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two Deformations of the Double Lattice Sum `S_m(k)`

This module formalizes Subsections 2.2.1 and 2.2.2 of Furusawa and Narahara, decomposing the
double lattice sum `S_m(k)` in two ways:
1. Expanding the kernel `f_m(u, v)` as a finite geometric series (`\eqref{e:1-0}`) and applying
   character orthogonality modulo `c` to rewrite `S_m(k)` in terms of `A_{n,q}` (`\eqref{e:1-1}`),
   yielding the first asymptotic expansion (`\eqref{e: first m=2}`) for `m ≥ 2`.
2. Splitting `f_m(u, v)` into partial fractions and grouping by `v` and `u` (`\eqref{s_m^1}` and
   `\eqref{s_m^2}`) to obtain `S_m(k) = 2 T_m^{(1)}(k) - 2 η^{2m - 2} T_m^{(2)}(k) + U_m(k)`
   together with the asymptotic formula (`\eqref{u-0}`) for `U_m(k)`.

## Main declarations

* `Papers.arxiv_2412_05627.doubleLatticeKernel_eq_sum`: geometric expansion `\eqref{e:1-0}`.
* `Papers.arxiv_2412_05627.doubleLatticeKernel_partial_fractions`: partial-fraction split of
  `f_m(u, v)`.
* `Papers.arxiv_2412_05627.doubleLatticeSum_eq_sum_bernoulliExpSum`: first deformation
  `\eqref{e:1-1}`.
* `Papers.arxiv_2412_05627.doubleLatticeSum_first_asymptotic`: asymptotic
  `\eqref{e: first m=2}`.
* `Papers.arxiv_2412_05627.doubleLatticeSum_eq_t1_t2_u`: second deformation
  `S_m(k) = 2 T_m^{(1)}(k) - 2 η^{2m - 2} T_m^{(2)}(k) + U_m(k)`.
* `Papers.arxiv_2412_05627.uSum_asymptotic`: asymptotic `\eqref{u-0}` for `U_m(k)`.

## Source correspondence

* Equations `\eqref{e:1-0}`, `\eqref{e:1-1}`, `\eqref{e: first m=2}` (Subsection 2.2.1):
  `doubleLatticeKernel_eq_sum`, `doubleLatticeSum_eq_sum_bernoulliExpSum`,
  `doubleLatticeSum_first_asymptotic`.
* Equations `\eqref{s_m^1}`, `\eqref{s_m^2}`, `\eqref{u-0}` (Subsection 2.2.2):
  `doubleLatticeKernel_partial_fractions`, `doubleLatticeSum_eq_t1_t2_u`, `uSum_asymptotic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Real

open Asymptotics Filter

namespace Papers.arxiv_2412_05627

/-- Geometric series expansion (`\eqref{e:1-0}`) of the kernel `f_m(u, v)` for `m ≥ 1`. -/
theorem doubleLatticeKernel_eq_sum {m : ℕ} (hm : 1 ≤ m) (η : ℝ) {u v : ℤ}
    (hu : (u : ℝ) ≠ 0) (hv : (v : ℝ) ≠ 0) (huv : (u : ℝ) - η * (v : ℝ) ≠ 0) :
    doubleLatticeKernel m η u v =
      ∑ l ∈ Finset.range (2 * m - 1),
        η ^ (2 * m - 1 - (l + 1)) *
          ((u : ℝ) ^ (2 * m - (l + 1)))⁻¹ * ((v : ℝ) ^ (l + 1))⁻¹ := by
  have hden : (u : ℝ) ^ (2 * m - 1) * (v : ℝ) ^ (2 * m - 1) * ((u : ℝ) - η * (v : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)) huv
  rw [doubleLatticeKernel_def, div_eq_iff hden, Finset.sum_mul]
  have hterm : ∀ l ∈ Finset.range (2 * m - 1),
      η ^ (2 * m - 1 - (l + 1)) * ((u : ℝ) ^ (2 * m - (l + 1)))⁻¹ * ((v : ℝ) ^ (l + 1))⁻¹ *
        ((u : ℝ) ^ (2 * m - 1) * (v : ℝ) ^ (2 * m - 1) * ((u : ℝ) - η * (v : ℝ))) =
      η ^ (2 * m - 2 - l) * (u : ℝ) ^ (l + 1) * (v : ℝ) ^ (2 * m - 2 - l) -
        η ^ (2 * m - 1 - l) * (u : ℝ) ^ l * (v : ℝ) ^ (2 * m - 1 - l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    have hu_pow : (u : ℝ) ^ (2 * m - 1) * ((u : ℝ) ^ (2 * m - (l + 1)))⁻¹ = (u : ℝ) ^ l := by
      have hsplit : 2 * m - 1 = (2 * m - (l + 1)) + l := by omega
      rw [hsplit, pow_add, mul_comm ((u : ℝ) ^ (2 * m - (l + 1))), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hu), mul_one]
    have hv_pow : (v : ℝ) ^ (2 * m - 1) * ((v : ℝ) ^ (l + 1))⁻¹ =
        (v : ℝ) ^ (2 * m - 2 - l) := by
      have hsplit : 2 * m - 1 = (l + 1) + (2 * m - 2 - l) := by omega
      rw [hsplit, pow_add, mul_comm ((v : ℝ) ^ (l + 1)), mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hv), mul_one]
    have hexp1 : 2 * m - 1 - (l + 1) = 2 * m - 2 - l := by omega
    have hexp2 : (2 * m - 2 - l) + 1 = 2 * m - 1 - l := by omega
    calc η ^ (2 * m - 1 - (l + 1)) * ((u : ℝ) ^ (2 * m - (l + 1)))⁻¹ * ((v : ℝ) ^ (l + 1))⁻¹ *
          ((u : ℝ) ^ (2 * m - 1) * (v : ℝ) ^ (2 * m - 1) * ((u : ℝ) - η * (v : ℝ)))
        = η ^ (2 * m - 2 - l) * ((u : ℝ) ^ (2 * m - 1) * ((u : ℝ) ^ (2 * m - (l + 1)))⁻¹) *
            ((v : ℝ) ^ (2 * m - 1) * ((v : ℝ) ^ (l + 1))⁻¹) * ((u : ℝ) - η * (v : ℝ)) := by
          rw [hexp1]; ring
      _ = η ^ (2 * m - 2 - l) * (u : ℝ) ^ l * (v : ℝ) ^ (2 * m - 2 - l) *
            ((u : ℝ) - η * (v : ℝ)) := by
          rw [hu_pow, hv_pow]
      _ = η ^ (2 * m - 2 - l) * ((u : ℝ) ^ l * (u : ℝ)) * (v : ℝ) ^ (2 * m - 2 - l) -
            (η ^ (2 * m - 2 - l) * η) * (u : ℝ) ^ l * ((v : ℝ) ^ (2 * m - 2 - l) * (v : ℝ)) := by
          ring
      _ = η ^ (2 * m - 2 - l) * (u : ℝ) ^ (l + 1) * (v : ℝ) ^ (2 * m - 2 - l) -
            η ^ (2 * m - 1 - l) * (u : ℝ) ^ l * (v : ℝ) ^ (2 * m - 1 - l) := by
          rw [← pow_succ, ← pow_succ, ← pow_succ, hexp2]
  rw [Finset.sum_congr rfl hterm]
  have htel := Finset.sum_range_sub
    (fun l => η ^ (2 * m - 1 - l) * (u : ℝ) ^ l * (v : ℝ) ^ (2 * m - 1 - l)) (2 * m - 1)
  have htel' : (∑ l ∈ Finset.range (2 * m - 1),
      (η ^ (2 * m - 2 - l) * (u : ℝ) ^ (l + 1) * (v : ℝ) ^ (2 * m - 2 - l) -
        η ^ (2 * m - 1 - l) * (u : ℝ) ^ l * (v : ℝ) ^ (2 * m - 1 - l))) =
      η ^ (2 * m - 1 - (2 * m - 1)) * (u : ℝ) ^ (2 * m - 1) *
        (v : ℝ) ^ (2 * m - 1 - (2 * m - 1)) -
        η ^ (2 * m - 1 - 0) * (u : ℝ) ^ 0 * (v : ℝ) ^ (2 * m - 1 - 0) := by
    convert htel using 2 with l hl
    rw [Finset.mem_range] at hl
    have hexp : 2 * m - 1 - (l + 1) = 2 * m - 2 - l := by omega
    rw [hexp]
  rw [htel']
  simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.sub_zero]

/-- Partial-fraction decomposition of `f_m(u, v)` used in Subsection 2.2.2. -/
theorem doubleLatticeKernel_partial_fractions {m : ℕ} (hm : 1 ≤ m) {η : ℝ} (hη : η ≠ 0)
    {u v : ℤ} (hu : (u : ℝ) ≠ 0) (hv : (v : ℝ) ≠ 0) (huv : (u : ℝ) - η * (v : ℝ) ≠ 0) :
    doubleLatticeKernel m η u v =
      -1 / ((v : ℝ) ^ (2 * m - 1) * (η * (v : ℝ) - (u : ℝ))) +
        η ^ (2 * m - 2) / ((u : ℝ) ^ (2 * m - 1) * ((v : ℝ) - η⁻¹ * (u : ℝ))) := by
  have h1 : η * (v : ℝ) - (u : ℝ) ≠ 0 := by
    intro h; apply huv; linarith
  have h2 : (v : ℝ) - η⁻¹ * (u : ℝ) ≠ 0 := by
    intro h
    apply huv
    have hmul := congrArg (η * ·) h
    simp only [mul_sub, mul_zero, ← mul_assoc, mul_inv_cancel₀ hη, one_mul] at hmul
    linarith
  rw [doubleLatticeKernel_def]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have he1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have he2 : 2 * (k + 1) - 2 = 2 * k := by omega
  rw [he1, he2]
  field_simp [hu, hv, huv, h1, h2]
  rw [pow_succ]
  ring

/-- For an irrational `α` and `η = c α + d` with `c ≠ 0`, `u - η v ≠ 0` whenever `v ≠ 0`. -/
lemma sub_eta_mul_ne_zero_of_irrational {α : ℝ} (hα : Irrational α) {c d : ℤ} (hc : c ≠ 0)
    {u v : ℤ} (hv : v ≠ 0) :
    (u : ℝ) - ((c : ℝ) * α + (d : ℝ)) * (v : ℝ) ≠ 0 := by
  intro h0
  refine hα.ne_rat ((u - d * v : ℚ) / (c * v : ℚ)) ?_
  have hcvR : (c : ℝ) * (v : ℝ) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hc) (Int.cast_ne_zero.mpr hv)
  push_cast
  rw [eq_div_iff hcvR]
  linarith

/-- First deformation (`\eqref{e:1-1}`): expressing `S_m(k)` in terms of `A_{k, 2m - ℓ}` and
`A_{K, ℓ}`. -/
theorem doubleLatticeSum_eq_sum_bernoulliExpSum (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hc : 0 < V.1 1 0)
    {α : ℝ} (hα : Irrational α)
    (hη_pos : 0 < (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ)) :
    let c : ℤ := V.1 1 0;
    let d : ℤ := V.1 1 1;
    let η : ℝ := (c : ℝ) * α + (d : ℝ);
    let K : ℕ := ⌊(k : ℝ) / η⌋.toNat;
    (doubleLatticeSum k m c d η : ℂ) =
      -(∑ l ∈ Finset.range (2 * m - 1),
        (η : ℂ) ^ (2 * m - 1 - (l + 1)) *
          ∑ j ∈ Finset.range c.natAbs,
            bernoulliExpSum k (2 * m - (l + 1)) ((j : ℝ) / (c : ℝ)) *
              bernoulliExpSum K (l + 1) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) := by
  intro c d η K
  have hc0 : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hK_nonneg : 0 ≤ ⌊(k : ℝ) / η⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (Nat.cast_nonneg k) hη_pos.le)
  have hK_eq : (K : ℤ) = ⌊(k : ℝ) / η⌋ := Int.toNat_of_nonneg hK_nonneg
  let U : Finset ℤ := (Finset.Icc (-(k : ℤ)) k).erase 0
  let W : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
  rw [doubleLatticeSum_def]
  dsimp only
  rw [← hK_eq, Complex.ofReal_neg, Complex.ofReal_sum]
  congr 1
  have hsum_filter :
      (∑ p ∈ (U ×ˢ W).filter (fun p => c ∣ (p.1 - d * p.2)),
        (((c : ℝ) * doubleLatticeKernel m η p.1 p.2 : ℝ) : ℂ)) =
      ∑ p ∈ U ×ˢ W,
        (doubleLatticeKernel m η p.1 p.2 : ℂ) *
          ∑ j ∈ Finset.range c.natAbs,
            eChar (((p.1 - d * p.2 : ℤ) : ℝ) * (j : ℤ) / (c : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsz := sum_eChar_zmod hc (p.1 - d * p.2)
    change (∑ j ∈ Finset.range c.natAbs,
      eChar (((p.1 - d * p.2 : ℤ) : ℝ) * (j : ℤ) / (c : ℝ))) =
      if c ∣ (p.1 - d * p.2) then (c : ℂ) else 0 at hsz
    rw [hsz]
    split_ifs
    · rw [Complex.ofReal_mul, Complex.ofReal_intCast, mul_comm]
    · simp
  rw [show (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0 = U from rfl,
    show (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 = W from rfl, hsum_filter]
  have hterm_expand : ∀ p ∈ U ×ˢ W,
      (doubleLatticeKernel m η p.1 p.2 : ℂ) *
        (∑ j ∈ Finset.range c.natAbs,
          eChar (((p.1 - d * p.2 : ℤ) : ℝ) * (j : ℤ) / (c : ℝ))) =
      ∑ l ∈ Finset.range (2 * m - 1),
        (η : ℂ) ^ (2 * m - 1 - (l + 1)) *
          ∑ j ∈ Finset.range c.natAbs,
            (eChar ((p.1 : ℝ) * ((j : ℝ) / (c : ℝ))) *
              ((p.1 : ℂ) ^ ((2 * m - (l + 1) : ℕ) : ℤ))⁻¹) *
            (eChar ((p.2 : ℝ) * ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) *
              ((p.2 : ℂ) ^ ((l + 1 : ℕ) : ℤ))⁻¹) := by
    intro p hp
    rw [Finset.mem_product] at hp
    have hu0_Z : p.1 ≠ 0 := (Finset.mem_erase.mp hp.1).1
    have hv0_Z : p.2 ≠ 0 := (Finset.mem_erase.mp hp.2).1
    have hu0 : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu0_Z
    have hv0 : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hv0_Z
    have huv0 : (p.1 : ℝ) - η * (p.2 : ℝ) ≠ 0 :=
      sub_eta_mul_ne_zero_of_irrational hα hc.ne' hv0_Z
    rw [doubleLatticeKernel_eq_sum hm η hu0 hv0 huv0, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he_split : eChar (((p.1 - d * p.2 : ℤ) : ℝ) * (j : ℤ) / (c : ℝ)) =
        eChar ((p.1 : ℝ) * ((j : ℝ) / (c : ℝ))) *
          eChar ((p.2 : ℝ) * ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) := by
      rw [← eChar_add]
      congr 1
      push_cast
      ring
    rw [he_split]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_intCast,
      zpow_natCast]
    ring
  rw [Finset.sum_congr rfl hterm_expand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_product]
  dsimp only [U, W]
  rw [bernoulliExpSum_def, bernoulliExpSum_def, Finset.sum_mul_sum]

/-- Inverse of `K = ⌊k / η⌋` is `O(1 / k)` as `k → ∞` for `η > 0`. -/
lemma inv_floor_div_isBigO {η : ℝ} (hη : 0 < η) :
    (fun k : ℕ => ((⌊(k : ℝ) / η⌋.toNat : ℝ))⁻¹) =O[atTop] (fun k : ℕ => ((k : ℝ))⁻¹) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * η)
  rw [isBigO_iff]
  refine ⟨2 * η, Filter.eventually_atTop.mpr ⟨max N₀ 1, fun k hk => ?_⟩⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hk
  have hkN₀ : 2 * η < (k : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hk)
  have hK_nn : 0 ≤ ⌊(k : ℝ) / η⌋ := Int.floor_nonneg.mpr (div_nonneg (by positivity) hη.le)
  have hK_cast : (⌊(k : ℝ) / η⌋.toNat : ℝ) = (⌊(k : ℝ) / η⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hK_nn
  have hK_gt : (k : ℝ) / (2 * η) ≤ (⌊(k : ℝ) / η⌋.toNat : ℝ) := by
    rw [hK_cast]
    have hfl : (k : ℝ) / η - 1 < (⌊(k : ℝ) / η⌋ : ℝ) := Int.sub_one_lt_floor _
    have hhalf : (k : ℝ) / (2 * η) ≤ (k : ℝ) / η - 1 := by
      rw [div_le_iff₀ (by positivity)]
      have hdiv : ((k : ℝ) / η - 1) * (2 * η) = 2 * (k : ℝ) - 2 * η := by
        field_simp [hη.ne']
      linarith
    linarith
  have hK_pos : 0 < (⌊(k : ℝ) / η⌋.toNat : ℝ) := lt_of_lt_of_le (by positivity) hK_gt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK_pos),
    abs_of_pos (inv_pos.mpr (by positivity))]
  have hinv_le : ((⌊(k : ℝ) / η⌋.toNat : ℝ))⁻¹ ≤ ((k : ℝ) / (2 * η))⁻¹ :=
    inv_anti₀ (by positivity) hK_gt
  calc ((⌊(k : ℝ) / η⌋.toNat : ℝ))⁻¹ ≤ ((k : ℝ) / (2 * η))⁻¹ := hinv_le
    _ = 2 * η * ((k : ℝ))⁻¹ := by field_simp [hη.ne']

private lemma tendsto_toNat_floor_div_atTop {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k : ℕ => ⌊(k : ℝ) / η⌋.toNat) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (η * (b : ℝ))
  refine ⟨k₀, fun k hk => ?_⟩
  have hk_nn : 0 ≤ ⌊(k : ℝ) / η⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (Nat.cast_nonneg k) hη.le)
  rw [Int.le_toNat hk_nn, Int.le_floor, Int.cast_natCast, le_div_iff₀ hη, mul_comm]
  have hle : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

/-- Asymptotic formula (`\eqref{u-0}`) for `U_m(k)` when `m ≥ 1` and `c > 0`. -/
theorem uSum_asymptotic {m : ℕ} (hm : 1 ≤ m)
    (c d : ℤ) (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    (fun k : ℕ =>
      uSum k m c d η -
        (((-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) *
          (∑ j ∈ Finset.range c.natAbs,
            (bernoulliFun 0 (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
              bernoulliFun (2 * m) (Int.fract ((j : ℝ) / (c : ℝ)))) /
              (((0 : ℕ).factorial : ℝ) * ((2 * m).factorial : ℝ)) *
              η ^ ((2 * m : ℤ) - 1) +
           ∑ j ∈ Finset.range c.natAbs,
            (bernoulliFun (2 * m) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
              bernoulliFun 0 (Int.fract ((j : ℝ) / (c : ℝ)))) /
              (((2 * m).factorial : ℝ) * ((0 : ℕ).factorial : ℝ)) *
              η ^ (-1 : ℤ)) : ℝ) : ℂ)) =O[atTop]
      (fun k : ℕ => ((k : ℝ))⁻¹) := by
  have h2m : 2 ≤ 2 * m := by omega
  have hK_bigO : (fun k : ℕ => ((⌊(k : ℝ) / η⌋.toNat : ℝ))⁻¹) =O[atTop]
      (fun k : ℕ => ((k : ℝ))⁻¹) := inv_floor_div_isBigO hη
  have hB0 : ∀ x : ℝ, bernoulliFun 0 x = 1 := fun x => by simp [bernoulliFun_zero]
  have hBeven : ∀ x : ℝ, bernoulliFun (2 * m) (1 - x) = bernoulliFun (2 * m) x := by
    intro x
    rw [bernoulliFun_eval_one_sub]
    simp
  have hipow : (2 * Real.pi * Complex.I) ^ (2 * m) =
      (((-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) : ℝ) : ℂ) := by
    rw [mul_pow, pow_mul Complex.I 2 m, Complex.I_sq]
    push_cast
    ring
  have hfract_neg : ∀ j : ℕ,
      bernoulliFun (2 * m) (Int.fract ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) =
        bernoulliFun (2 * m) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) := by
    intro j
    by_cases hdvd : c ∣ (d * (j : ℤ))
    · obtain ⟨q, hq⟩ := hdvd
      have harg1 : (-(d : ℝ) * (j : ℝ)) / (c : ℝ) = ((-q : ℤ) : ℝ) := by
        have hqR : (d : ℝ) * (j : ℝ) = (c : ℝ) * (q : ℝ) := by exact_mod_cast hq
        push_cast; field_simp [Int.cast_ne_zero.mpr hc.ne']; linarith
      have harg2 : (d * (j : ℤ) : ℝ) / (c : ℝ) = (q : ℝ) := by
        have hqR : (d * (j : ℤ) : ℝ) = (c : ℝ) * (q : ℝ) := by exact_mod_cast hq
        rw [hqR]; field_simp [Int.cast_ne_zero.mpr hc.ne']
      rw [harg1, harg2, Int.fract_intCast, Int.fract_intCast, hBeven]
    · have hneg_eq : (-(d : ℝ) * (j : ℝ)) / (c : ℝ) = -((d * (j : ℤ) : ℝ) / (c : ℝ)) := by
        push_cast; ring
      have hnot_int : ∀ z : ℤ, (d * (j : ℤ) : ℝ) / (c : ℝ) ≠ (z : ℝ) := by
        intro z hz
        rw [div_eq_iff (Int.cast_ne_zero.mpr hc.ne')] at hz
        have hdiv : d * (j : ℤ) = c * z := by exact_mod_cast hz.trans (mul_comm _ _)
        exact hdvd ⟨z, hdiv⟩
      rw [hneg_eq, Int.fract_neg (by
        intro hfl
        apply hnot_int ⌊(d * (j : ℤ) : ℝ) / (c : ℝ)⌋
        have := Int.fract_add_floor ((d * (j : ℤ) : ℝ) / (c : ℝ))
        linarith)]
  have hterm1 : (fun k : ℕ =>
      -((η : ℂ)⁻¹) * (∑ j ∈ Finset.range c.natAbs,
        bernoulliExpSum ⌊(k : ℝ) / η⌋.toNat (2 * m) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) -
      (((-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) *
        ∑ j ∈ Finset.range c.natAbs,
          (bernoulliFun (2 * m) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
            bernoulliFun 0 (Int.fract ((j : ℝ) / (c : ℝ)))) /
            (((2 * m).factorial : ℝ) * ((0 : ℕ).factorial : ℝ)) *
            η ^ (-1 : ℤ) : ℝ) : ℂ)) =O[atTop]
      (fun k : ℕ => ((k : ℝ))⁻¹) := by
    have hterm_j : ∀ j ∈ Finset.range c.natAbs,
        (fun k : ℕ =>
          bernoulliExpSum ⌊(k : ℝ) / η⌋.toNat (2 * m) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)) -
            (-(2 * Real.pi * Complex.I) ^ (2 * m) / ((2 * m).factorial : ℂ) *
              (bernoulliFun (2 * m)
                (Int.fract ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) : ℂ))) =O[atTop]
          (fun k : ℕ => ((k : ℝ))⁻¹) := by
      intro j _
      have hj0 : (fun n : ℕ =>
          bernoulliExpSum n (2 * m) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)) -
            (-(2 * Real.pi * Complex.I) ^ (2 * m) / ((2 * m).factorial : ℂ) *
              (bernoulliFun (2 * m)
                (Int.fract ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) : ℂ))) =O[atTop]
          (fun n : ℕ => ((n : ℝ))⁻¹) := by
        simpa [one_div] using
          bernoulliExpSum_isBigO (q := 2 * m) (by omega)
            (x := (-(d : ℝ) * (j : ℝ)) / (c : ℝ)) (Or.inl h2m)
      exact (hj0.comp_tendsto (tendsto_toNat_floor_div_atTop hη)).trans hK_bigO
    have hsum_j : (fun k : ℕ =>
        ∑ j ∈ Finset.range c.natAbs,
          (bernoulliExpSum ⌊(k : ℝ) / η⌋.toNat (2 * m) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)) -
            (-(2 * Real.pi * Complex.I) ^ (2 * m) / ((2 * m).factorial : ℂ) *
              (bernoulliFun (2 * m)
                (Int.fract ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) : ℂ)))) =O[atTop]
        (fun k : ℕ => ((k : ℝ))⁻¹) := by
      convert IsBigO.sum hterm_j using 1
      ext k
      simp [Finset.sum_apply]
    convert hsum_j.const_mul_left (-((η : ℂ)⁻¹)) using 1
    ext k
    simp only [hB0, hfract_neg, Nat.factorial_zero, Nat.cast_one, mul_one, zpow_neg_one,
      Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_inv, Complex.ofReal_natCast, hipow, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hterm2 : (fun k : ℕ =>
      -((η : ℂ) ^ ((2 * m : ℤ) - 1) * (∑ j ∈ Finset.range c.natAbs,
        bernoulliExpSum k (2 * m) ((j : ℝ) / (c : ℝ)))) -
      (((-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) *
        ∑ j ∈ Finset.range c.natAbs,
          (bernoulliFun 0 (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
            bernoulliFun (2 * m) (Int.fract ((j : ℝ) / (c : ℝ)))) /
            (((0 : ℕ).factorial : ℝ) * ((2 * m).factorial : ℝ)) *
            η ^ ((2 * m : ℤ) - 1) : ℝ) : ℂ)) =O[atTop]
      (fun k : ℕ => ((k : ℝ))⁻¹) := by
    have hterm_j : ∀ j ∈ Finset.range c.natAbs,
        (fun k : ℕ =>
          bernoulliExpSum k (2 * m) ((j : ℝ) / (c : ℝ)) -
            (-(2 * Real.pi * Complex.I) ^ (2 * m) / ((2 * m).factorial : ℂ) *
              (bernoulliFun (2 * m) (Int.fract ((j : ℝ) / (c : ℝ))) : ℂ))) =O[atTop]
          (fun k : ℕ => ((k : ℝ))⁻¹) := by
      intro j _
      simpa [one_div] using
        bernoulliExpSum_isBigO (q := 2 * m) (by omega)
          (x := (j : ℝ) / (c : ℝ)) (Or.inl h2m)
    have hsum_j : (fun k : ℕ =>
        ∑ j ∈ Finset.range c.natAbs,
          (bernoulliExpSum k (2 * m) ((j : ℝ) / (c : ℝ)) -
            (-(2 * Real.pi * Complex.I) ^ (2 * m) / ((2 * m).factorial : ℂ) *
              (bernoulliFun (2 * m) (Int.fract ((j : ℝ) / (c : ℝ))) : ℂ)))) =O[atTop]
        (fun k : ℕ => ((k : ℝ))⁻¹) := by
      convert IsBigO.sum hterm_j using 1
      ext k
      simp [Finset.sum_apply]
    convert hsum_j.const_mul_left (-((η : ℂ) ^ ((2 * m : ℤ) - 1))) using 1
    ext k
    simp only [hB0, Nat.factorial_zero, Nat.cast_one, one_mul, Complex.ofReal_mul,
      Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_zpow,
      Complex.ofReal_natCast, hipow, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  convert hterm1.add hterm2 using 1
  ext k
  rw [uSum_def]
  dsimp only
  push_cast
  ring

private lemma isBigO_ofReal_left {f : ℕ → ℝ} {g : ℕ → ℝ}
    (h : (fun k : ℕ => (f k : ℂ)) =O[atTop] g) : f =O[atTop] g := by
  rw [isBigO_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun k hk => by simpa [Complex.norm_real] using hk⟩

private lemma bernoulliExpSum_isBigO_one {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    (fun n : ℕ => bernoulliExpSum n q x) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  by_cases hcase : 2 ≤ q ∨ ∀ m : ℤ, x ≠ m
  · have h1 : (fun n : ℕ =>
        bernoulliExpSum n q x -
          -(2 * Real.pi * Complex.I) ^ q / (q.factorial : ℂ) *
            (bernoulliFun q (Int.fract x) : ℂ)) =O[atTop] (fun n : ℕ => ((n : ℝ))⁻¹) := by
      simpa [one_div] using bernoulliExpSum_isBigO (q := q) hq (x := x) hcase
    have hinv_one : (fun n : ℕ => ((n : ℝ))⁻¹) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
      rw [isBigO_iff]
      refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), norm_one, mul_one]
      exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
    have hconst : (fun _ : ℕ =>
        -(2 * Real.pi * Complex.I) ^ q / (q.factorial : ℂ) *
          (bernoulliFun q (Int.fract x) : ℂ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
      isBigO_const_one ℝ _ _
    simpa using (h1.trans hinv_one).add hconst
  · push Not at hcase
    obtain ⟨hq1, m, rfl⟩ := hcase
    have hq_eq : q = 1 := by omega
    subst q
    simp_rw [bernoulliExpSum_eq_zero_of_one_of_int]
    exact isBigO_zero _ _

private lemma isBigO_mul_sub_const {f g : ℕ → ℂ} {a b : ℂ}
    (hf : (fun k : ℕ => f k - a) =O[atTop] (fun k : ℕ => ((k : ℝ))⁻¹))
    (hg : (fun k : ℕ => g k - b) =O[atTop] (fun k : ℕ => ((k : ℝ))⁻¹))
    (hg_bdd : g =O[atTop] (fun _ : ℕ => (1 : ℝ))) :
    (fun k : ℕ => f k * g k - a * b) =O[atTop] (fun k : ℕ => ((k : ℝ))⁻¹) := by
  have h1 : (fun k : ℕ => (f k - a) * g k) =O[atTop] (fun k : ℕ => ((k : ℝ))⁻¹) := by
    simpa using hf.mul hg_bdd
  have h2 : (fun k : ℕ => a * (g k - b)) =O[atTop] (fun k : ℕ => ((k : ℝ))⁻¹) :=
    hg.const_mul_left a
  convert h1.add h2 using 1
  ext k
  ring

private lemma bernoulliFun_odd_one_sub {r : ℕ} (hr : Odd r) (x : ℝ) :
    bernoulliFun r (1 - x) = -bernoulliFun r x := by
  rw [bernoulliFun_eval_one_sub, hr.neg_one_pow]
  ring

private lemma bernoulliFun_odd_zero {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    bernoulliFun r 0 = 0 := by
  have h1 : bernoulliFun r 1 = bernoulliFun r 0 := by
    rw [bernoulliFun_eval_one]
    simp [show r ≠ 1 by omega]
  have h2 : bernoulliFun r (1 - 0) = -bernoulliFun r 0 := bernoulliFun_odd_one_sub hr 0
  rw [sub_zero, h1] at h2
  linarith

private lemma sum_bernoulliFun_odd_fract_eq_zero {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r)
    {c d : ℤ} (hc : 0 < c) :
    (∑ j ∈ (Finset.range c.natAbs).filter (fun j : ℕ => c ∣ d * (j : ℤ)),
      bernoulliFun r (Int.fract ((j : ℝ) / (c : ℝ)))) = 0 := by
  have hc0 : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hc_abs : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc.le
  have hc_absR : (c.natAbs : ℝ) = (c : ℝ) := by rw [← Int.cast_natCast, hc_abs]
  set s := (Finset.range c.natAbs).filter (fun j : ℕ => c ∣ d * (j : ℤ))
  have hsym : (∑ j ∈ s, bernoulliFun r (Int.fract ((j : ℝ) / (c : ℝ)))) =
      ∑ j ∈ s, (-bernoulliFun r (Int.fract ((j : ℝ) / (c : ℝ)))) := by
    refine Finset.sum_bij (fun j _ => if j = 0 then 0 else c.natAbs - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
      split_ifs with hj0
      · exact ⟨by omega, ⟨0, by simp⟩⟩
      · refine ⟨by omega, ?_⟩
        obtain ⟨q, hq⟩ := hj.2
        refine ⟨d - q, ?_⟩
        have hcast : ((c.natAbs - j : ℕ) : ℤ) = c - (j : ℤ) := by
          rw [Nat.cast_sub (by omega), hc_abs]
        rw [hcast]
        calc d * (c - (j : ℤ)) = c * d - d * (j : ℤ) := by ring
          _ = c * d - c * q := by rw [hq]
          _ = c * (d - q) := by ring
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      split_ifs at heq with h1 h2 h2 <;> omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      by_cases hj0 : j = 0
      · subst j
        refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨0, by simp⟩⟩, by simp⟩
      · refine ⟨c.natAbs - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · obtain ⟨q, hq⟩ := hj.2
          refine ⟨d - q, ?_⟩
          have hcast : ((c.natAbs - j : ℕ) : ℤ) = c - (j : ℤ) := by
            rw [Nat.cast_sub (by omega), hc_abs]
          rw [hcast]
          calc d * (c - (j : ℤ)) = c * d - d * (j : ℤ) := by ring
            _ = c * d - c * q := by rw [hq]
            _ = c * (d - q) := by ring
        · simp [show c.natAbs - j ≠ 0 by omega, Nat.sub_sub_self (by omega : j ≤ c.natAbs)]
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      split_ifs with hj0
      · subst j
        simp [bernoulliFun_odd_zero hr hr3]
      · have hj_pos : (0 : ℝ) < (j : ℝ) / (c : ℝ) := div_pos (Nat.cast_pos.mpr (by omega))
          (Int.cast_pos.mpr hc)
        have hj_lt : (j : ℝ) / (c : ℝ) < 1 := by
          rw [div_lt_one (Int.cast_pos.mpr hc), ← hc_absR]
          exact_mod_cast hj.1
        have hfract_j : Int.fract ((j : ℝ) / (c : ℝ)) = (j : ℝ) / (c : ℝ) :=
          Int.fract_eq_self.mpr ⟨hj_pos.le, hj_lt⟩
        have harg : ((c.natAbs - j : ℕ) : ℝ) / (c : ℝ) = 1 - (j : ℝ) / (c : ℝ) := by
          rw [Nat.cast_sub (by omega), hc_absR]
          field_simp [hc0]
        have hfract_sym : Int.fract (((c.natAbs - j : ℕ) : ℝ) / (c : ℝ)) =
            1 - (j : ℝ) / (c : ℝ) := by
          rw [harg]
          exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hfract_sym, hfract_j, bernoulliFun_odd_one_sub hr, neg_neg]
  rw [Finset.sum_neg_distrib] at hsym
  linarith

/-- First asymptotic expansion (`\eqref{e: first m=2}`) of `S_m(k)` for `m ≥ 2`. -/
theorem doubleLatticeSum_first_asymptotic {m : ℕ} (hm : 2 ≤ m)
    (V : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hc : 0 < V.1 1 0)
    {α : ℝ} (hα : Irrational α)
    (hη_pos : 0 < (V.1 1 0 : ℝ) * α + (V.1 1 1 : ℝ)) :
    let c : ℤ := V.1 1 0;
    let d : ℤ := V.1 1 1;
    let η : ℝ := (c : ℝ) * α + (d : ℝ);
    (fun k : ℕ =>
      doubleLatticeSum k m c d η -
        (-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m) *
          ∑ l ∈ Finset.range (2 * m - 1),
            ∑ j ∈ Finset.range c.natAbs,
              (bernoulliFun (l + 1) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
                bernoulliFun (2 * m - (l + 1)) (Int.fract ((j : ℝ) / (c : ℝ)))) /
                (((l + 1).factorial : ℝ) * ((2 * m - (l + 1)).factorial : ℝ)) *
                η ^ (2 * m - 1 - (l + 1))) =O[atTop]
      (fun k : ℕ => ((k : ℝ))⁻¹) := by
  intro c d η
  refine isBigO_ofReal_left ?_
  have hc0 : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hc_abs : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc.le
  have hc_absR : (c.natAbs : ℝ) = (c : ℝ) := by rw [← Int.cast_natCast, hc_abs]
  have hK_bigO : (fun k : ℕ => ((⌊(k : ℝ) / η⌋.toNat : ℝ))⁻¹) =O[atTop]
      (fun k : ℕ => ((k : ℝ))⁻¹) := inv_floor_div_isBigO hη_pos
  have hK_tend : Tendsto (fun k : ℕ => ⌊(k : ℝ) / η⌋.toNat) atTop atTop :=
    tendsto_toNat_floor_div_atTop hη_pos
  let B : ℕ → ℝ → ℂ := fun q x =>
    -(2 * Real.pi * Complex.I) ^ q / (q.factorial : ℂ) * (bernoulliFun q (Int.fract x) : ℂ)
  have hipow : (2 * Real.pi * Complex.I) ^ (2 * m) =
      ((-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) : ℂ) := by
    rw [mul_pow, pow_mul Complex.I 2 m, Complex.I_sq]
    push_cast
    ring
  have hsign : -((-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) : ℂ) =
      ((-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m) : ℂ) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ]
    push_cast
    ring
  have hB_prod : ∀ l ∈ Finset.range (2 * m - 1), ∀ j : ℕ,
      -(B (2 * m - (l + 1)) ((j : ℝ) / (c : ℝ)) *
        B (l + 1) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) =
      (((-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m) : ℝ) : ℂ) *
        ((bernoulliFun (l + 1) (Int.fract ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) *
          bernoulliFun (2 * m - (l + 1)) (Int.fract ((j : ℝ) / (c : ℝ))) : ℝ) : ℂ) /
        (((l + 1).factorial : ℂ) * ((2 * m - (l + 1)).factorial : ℂ)) := by
    intro l hl j
    rw [Finset.mem_range] at hl
    dsimp only [B]
    have hexp : (2 * m - (l + 1)) + (l + 1) = 2 * m := by omega
    calc -((-(2 * Real.pi * Complex.I) ^ (2 * m - (l + 1)) /
              ((2 * m - (l + 1)).factorial : ℂ) *
            (bernoulliFun (2 * m - (l + 1)) (Int.fract ((j : ℝ) / (c : ℝ))) : ℂ)) *
          (-(2 * Real.pi * Complex.I) ^ (l + 1) / ((l + 1).factorial : ℂ) *
            (bernoulliFun (l + 1) (Int.fract ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) : ℂ)))
        = -((2 * Real.pi * Complex.I) ^ ((2 * m - (l + 1)) + (l + 1))) *
            ((bernoulliFun (l + 1) (Int.fract ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) *
              bernoulliFun (2 * m - (l + 1)) (Int.fract ((j : ℝ) / (c : ℝ))) : ℝ) : ℂ) /
            (((l + 1).factorial : ℂ) * ((2 * m - (l + 1)).factorial : ℂ)) := by
          rw [pow_add, Complex.ofReal_mul]
          ring
      _ = (((-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m) : ℝ) : ℂ) *
            ((bernoulliFun (l + 1) (Int.fract ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) *
              bernoulliFun (2 * m - (l + 1)) (Int.fract ((j : ℝ) / (c : ℝ))) : ℝ) : ℂ) /
            (((l + 1).factorial : ℂ) * ((2 * m - (l + 1)).factorial : ℂ)) := by
          rw [hexp, hipow, hsign]
          push_cast
          ring
  have hinner_l : ∀ l ∈ Finset.range (2 * m - 1),
      (fun k : ℕ =>
        -(∑ j ∈ Finset.range c.natAbs,
          bernoulliExpSum k (2 * m - (l + 1)) ((j : ℝ) / (c : ℝ)) *
            bernoulliExpSum ⌊(k : ℝ) / η⌋.toNat (l + 1)
              ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) -
        (((-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m) : ℝ) : ℂ) *
          ∑ j ∈ Finset.range c.natAbs,
            ((bernoulliFun (l + 1) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
              bernoulliFun (2 * m - (l + 1)) (Int.fract ((j : ℝ) / (c : ℝ))) : ℝ) : ℂ) /
              (((l + 1).factorial : ℂ) * ((2 * m - (l + 1)).factorial : ℂ))) =O[atTop]
        (fun k : ℕ => ((k : ℝ))⁻¹) := by
    intro l hl
    rw [Finset.mem_range] at hl
    have hq1 : 1 ≤ 2 * m - (l + 1) := by omega
    have hq2 : 1 ≤ l + 1 := by omega
    have hj_not_int : ∀ j ∈ Finset.range c.natAbs, j ≠ 0 →
        ∀ z : ℤ, (j : ℝ) / (c : ℝ) ≠ (z : ℝ) := by
      intro j hj hj0 z hz
      rw [Finset.mem_range] at hj
      rw [div_eq_iff hc0] at hz
      have hzc : z * c = (j : ℤ) := by exact_mod_cast hz.symm
      have hj_pos : (0 : ℤ) < (j : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hj0)
      have hj_lt : (j : ℤ) < c := by rw [← hc_abs]; exact_mod_cast hj
      rcases le_or_gt z 0 with hz0 | hz1
      · nlinarith
      · have : 1 ≤ z := by omega
        nlinarith
    have hdj_not_int : ∀ j : ℕ, ¬ (c ∣ d * (j : ℤ)) →
        ∀ z : ℤ, (-(d : ℝ) * (j : ℝ)) / (c : ℝ) ≠ (z : ℝ) := by
      intro j hdvd z hz
      rw [div_eq_iff hc0] at hz
      have hdiv : d * (j : ℤ) = c * (-z) := by
        have : (-(d : ℝ) * (j : ℝ)) = (z : ℝ) * (c : ℝ) := hz
        exact_mod_cast (show ((d * (j : ℤ) : ℤ) : ℝ) = ((c * (-z) : ℤ) : ℝ) by
          push_cast; linarith)
      exact hdvd ⟨-z, hdiv⟩
    by_cases hl0 : l = 0
    · subst l
      have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
      have hge3 : 3 ≤ 2 * m - 1 := by omega
      have hterm_j :
          ∀ j ∈ (Finset.range c.natAbs).filter (fun j : ℕ => ¬ c ∣ d * (j : ℤ)),
            (fun k : ℕ =>
              -(bernoulliExpSum k (2 * m - (0 + 1)) ((j : ℝ) / (c : ℝ)) *
                bernoulliExpSum ⌊(k : ℝ) / η⌋.toNat (0 + 1)
                  ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) -
              -(B (2 * m - (0 + 1)) ((j : ℝ) / (c : ℝ)) *
                B (0 + 1) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)))) =O[atTop]
              (fun k : ℕ => ((k : ℝ))⁻¹) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have hcase1 : 2 ≤ 2 * m - (0 + 1) ∨ ∀ z : ℤ, (j : ℝ) / (c : ℝ) ≠ (z : ℝ) :=
          Or.inl (by omega)
        have hcase2 : 2 ≤ (0 : ℕ) + 1 ∨ ∀ z : ℤ, (-(d : ℝ) * (j : ℝ)) / (c : ℝ) ≠ (z : ℝ) :=
          Or.inr (hdj_not_int j hj.2)
        have hf : (fun k : ℕ =>
            bernoulliExpSum k (2 * m - (0 + 1)) ((j : ℝ) / (c : ℝ)) -
              B (2 * m - (0 + 1)) ((j : ℝ) / (c : ℝ))) =O[atTop]
            (fun k : ℕ => ((k : ℝ))⁻¹) := by
          simpa [B, one_div] using
            bernoulliExpSum_isBigO (q := 2 * m - (0 + 1)) hq1
              (x := (j : ℝ) / (c : ℝ)) hcase1
        have hg0 : (fun n : ℕ =>
            bernoulliExpSum n (0 + 1) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)) -
              B (0 + 1) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) =O[atTop]
            (fun n : ℕ => ((n : ℝ))⁻¹) := by
          simpa [B, one_div] using
            bernoulliExpSum_isBigO (q := 0 + 1) hq2
              (x := (-(d : ℝ) * (j : ℝ)) / (c : ℝ)) hcase2
        have hg := (hg0.comp_tendsto hK_tend).trans hK_bigO
        have hgbdd := (bernoulliExpSum_isBigO_one hq2
          ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))).comp_tendsto hK_tend
        convert (isBigO_mul_sub_const hf hg hgbdd).neg_left using 1
        ext k
        dsimp only
        ring
      have hsum_j := IsBigO.sum hterm_j
      convert hsum_j using 1
      ext k
      rw [Finset.sum_apply]
      have hA_split :
          (∑ j ∈ Finset.range c.natAbs,
            bernoulliExpSum k (2 * m - (0 + 1)) ((j : ℝ) / (c : ℝ)) *
              bernoulliExpSum ⌊(k : ℝ) / η⌋.toNat (0 + 1)
                ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) =
          ∑ j ∈ (Finset.range c.natAbs).filter (fun j : ℕ => ¬ c ∣ d * (j : ℤ)),
            bernoulliExpSum k (2 * m - (0 + 1)) ((j : ℝ) / (c : ℝ)) *
              bernoulliExpSum ⌊(k : ℝ) / η⌋.toNat (0 + 1)
                ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range c.natAbs)
          (fun j : ℕ => c ∣ d * (j : ℤ))]
        have hzero :
            (∑ j ∈ (Finset.range c.natAbs).filter (fun j : ℕ => c ∣ d * (j : ℤ)),
              bernoulliExpSum k (2 * m - (0 + 1)) ((j : ℝ) / (c : ℝ)) *
                bernoulliExpSum ⌊(k : ℝ) / η⌋.toNat (0 + 1)
                  ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_filter] at hj
          obtain ⟨q, hq⟩ := hj.2
          have harg : (-(d : ℝ) * (j : ℝ)) / (c : ℝ) = ((-q : ℤ) : ℝ) := by
            have hqR : (d : ℝ) * (j : ℝ) = (c : ℝ) * (q : ℝ) := by exact_mod_cast hq
            push_cast; field_simp [hc0]; linarith
          rw [Nat.zero_add, harg, bernoulliExpSum_eq_zero_of_one_of_int, mul_zero]
        rw [hzero, zero_add]
      have hsplit2 :
          (∑ j ∈ Finset.range c.natAbs,
            ((bernoulliFun (0 + 1) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
              bernoulliFun (2 * m - (0 + 1)) (Int.fract ((j : ℝ) / (c : ℝ))) : ℝ) : ℂ) /
            (((0 + 1 : ℕ).factorial : ℂ) * ((2 * m - (0 + 1)).factorial : ℂ))) =
          (∑ j ∈ (Finset.range c.natAbs).filter (fun j : ℕ => ¬ c ∣ d * (j : ℤ)),
            ((bernoulliFun (0 + 1) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
              bernoulliFun (2 * m - (0 + 1)) (Int.fract ((j : ℝ) / (c : ℝ))) : ℝ) : ℂ) /
            (((0 + 1 : ℕ).factorial : ℂ) * ((2 * m - (0 + 1)).factorial : ℂ))) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range c.natAbs)
          (fun j : ℕ => c ∣ d * (j : ℤ))]
        have hzero :
            (∑ j ∈ (Finset.range c.natAbs).filter (fun j : ℕ => c ∣ d * (j : ℤ)),
              ((bernoulliFun (0 + 1) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
                bernoulliFun (2 * m - (0 + 1))
                  (Int.fract ((j : ℝ) / (c : ℝ))) : ℝ) : ℂ) /
              (((0 + 1 : ℕ).factorial : ℂ) * ((2 * m - (0 + 1)).factorial : ℂ))) = 0 := by
          have hconst :
              ∀ j ∈ (Finset.range c.natAbs).filter (fun j : ℕ => c ∣ d * (j : ℤ)),
                ((bernoulliFun (0 + 1) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
                  bernoulliFun (2 * m - (0 + 1))
                    (Int.fract ((j : ℝ) / (c : ℝ))) : ℝ) : ℂ) /
                (((0 + 1 : ℕ).factorial : ℂ) * ((2 * m - (0 + 1)).factorial : ℂ)) =
                (1 / 2 : ℂ) /
                  (((1 : ℕ).factorial : ℂ) * ((2 * m - 1).factorial : ℂ)) *
                  (bernoulliFun (2 * m - 1) (Int.fract ((j : ℝ) / (c : ℝ))) : ℂ) := by
            intro j hj
            rw [Finset.mem_filter] at hj
            obtain ⟨q, hq⟩ := hj.2
            have harg : (d * (j : ℤ) : ℝ) / (c : ℝ) = (q : ℝ) := by
              have hqR : (d * (j : ℤ) : ℝ) = (c : ℝ) * (q : ℝ) := by exact_mod_cast hq
              rw [hqR]; field_simp [hc0]
            rw [Nat.zero_add, harg, Int.fract_intCast, bernoulliFun_one]
            push_cast
            ring
          rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, ← Complex.ofReal_sum,
            sum_bernoulliFun_odd_fract_eq_zero hodd hge3 hc, Complex.ofReal_zero, mul_zero]
        rw [hzero, zero_add]
      have hmatch :
          ∀ j ∈ (Finset.range c.natAbs).filter (fun j : ℕ => ¬ c ∣ d * (j : ℤ)),
            -(B (2 * m - (0 + 1)) ((j : ℝ) / (c : ℝ)) *
                B (0 + 1) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) =
              (((-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m) : ℝ) : ℂ) *
                (((bernoulliFun (0 + 1) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
                  bernoulliFun (2 * m - (0 + 1)) (Int.fract ((j : ℝ) / (c : ℝ))) : ℝ) : ℂ) /
                (((0 + 1 : ℕ).factorial : ℂ) * ((2 * m - (0 + 1)).factorial : ℂ))) := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [hB_prod 0 (Finset.mem_range.mpr hl) j]
        have hneg_eq : (-(d : ℝ) * (j : ℝ)) / (c : ℝ) = -((d * (j : ℤ) : ℝ) / (c : ℝ)) := by
          push_cast; ring
        have hfract_eq :
            Int.fract ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)) =
              1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ)) := by
          rw [hneg_eq]
          exact Int.fract_neg (by
            intro hfl
            apply hj.2
            refine ⟨⌊(d * (j : ℤ) : ℝ) / (c : ℝ)⌋, ?_⟩
            have hfl' :
                (d * (j : ℤ) : ℝ) / (c : ℝ) = (⌊(d * (j : ℤ) : ℝ) / (c : ℝ)⌋ : ℝ) := by
              have := Int.fract_add_floor ((d * (j : ℤ) : ℝ) / (c : ℝ))
              linarith
            rw [div_eq_iff hc0] at hfl'
            exact_mod_cast hfl'.trans (mul_comm _ _))
        rw [hfract_eq, mul_div_assoc]
      rw [hA_split, hsplit2, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hmatch j hj, sub_eq_add_neg]
    · have hq2' : 2 ≤ l + 1 := by omega
      have hterm_j : ∀ j ∈ Finset.range c.natAbs,
          (fun k : ℕ =>
            -(bernoulliExpSum k (2 * m - (l + 1)) ((j : ℝ) / (c : ℝ)) *
              bernoulliExpSum ⌊(k : ℝ) / η⌋.toNat (l + 1)
                ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) -
            -(B (2 * m - (l + 1)) ((j : ℝ) / (c : ℝ)) *
              B (l + 1) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)))) =O[atTop]
            (fun k : ℕ => ((k : ℝ))⁻¹) := by
        intro j hj
        by_cases h1 : 2 ≤ 2 * m - (l + 1) ∨ j ≠ 0
        · have hcase1 : 2 ≤ 2 * m - (l + 1) ∨ ∀ z : ℤ, (j : ℝ) / (c : ℝ) ≠ (z : ℝ) :=
            h1.imp_right (hj_not_int j hj)
          have hcase2 : 2 ≤ l + 1 ∨ ∀ z : ℤ, (-(d : ℝ) * (j : ℝ)) / (c : ℝ) ≠ (z : ℝ) :=
            Or.inl hq2'
          have hf : (fun k : ℕ =>
              bernoulliExpSum k (2 * m - (l + 1)) ((j : ℝ) / (c : ℝ)) -
                B (2 * m - (l + 1)) ((j : ℝ) / (c : ℝ))) =O[atTop]
              (fun k : ℕ => ((k : ℝ))⁻¹) := by
            simpa [B, one_div] using
              bernoulliExpSum_isBigO (q := 2 * m - (l + 1)) hq1
                (x := (j : ℝ) / (c : ℝ)) hcase1
          have hg0 : (fun n : ℕ =>
              bernoulliExpSum n (l + 1) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)) -
                B (l + 1) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) =O[atTop]
              (fun n : ℕ => ((n : ℝ))⁻¹) := by
            simpa [B, one_div] using
              bernoulliExpSum_isBigO (q := l + 1) hq2
                (x := (-(d : ℝ) * (j : ℝ)) / (c : ℝ)) hcase2
          have hg := (hg0.comp_tendsto hK_tend).trans hK_bigO
          have hgbdd := (bernoulliExpSum_isBigO_one hq2
            ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))).comp_tendsto hK_tend
          convert (isBigO_mul_sub_const hf hg hgbdd).neg_left using 1
          ext k
          dsimp only
          ring
        · push Not at h1
          obtain ⟨hq_le, rfl⟩ := h1
          have hq_eq : 2 * m - (l + 1) = 1 := by omega
          have hl_eq : l + 1 = 2 * m - 1 := by omega
          have hodd_l : Odd (l + 1) := ⟨m - 1, by omega⟩
          have h3_l : 3 ≤ l + 1 := by omega
          have hA0 : ∀ k : ℕ,
              bernoulliExpSum k (2 * m - (l + 1)) ((0 : ℕ) / (c : ℝ)) = 0 := by
            intro k
            rw [hq_eq, Nat.cast_zero, zero_div]
            simpa using bernoulliExpSum_eq_zero_of_one_of_int k 0
          have hB0 : B (l + 1) ((-(d : ℝ) * ((0 : ℕ) : ℝ)) / (c : ℝ)) = 0 := by
            dsimp only [B]
            simp [bernoulliFun_odd_zero hodd_l h3_l]
          simp only [hA0, hB0, zero_mul, mul_zero, neg_zero, sub_self]
          exact isBigO_zero _ _
      have hsum_j := IsBigO.sum hterm_j
      convert hsum_j using 1
      ext k
      rw [Finset.sum_apply]
      have hRHS_eq :
          (∑ j ∈ Finset.range c.natAbs,
            -(B (2 * m - (l + 1)) ((j : ℝ) / (c : ℝ)) *
                B (l + 1) ((-(d : ℝ) * (j : ℝ)) / (c : ℝ)))) =
          (((-1 : ℝ) ^ (m - 1) * (2 * Real.pi) ^ (2 * m) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range c.natAbs,
              ((bernoulliFun (l + 1) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) *
                bernoulliFun (2 * m - (l + 1)) (Int.fract ((j : ℝ) / (c : ℝ))) : ℝ) : ℂ) /
                (((l + 1).factorial : ℂ) * ((2 * m - (l + 1)).factorial : ℂ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hB_prod l (Finset.mem_range.mpr hl) j]
        have hb_eq : bernoulliFun (l + 1) (Int.fract ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) =
            bernoulliFun (l + 1) (1 - Int.fract ((d * (j : ℤ) : ℝ) / (c : ℝ))) := by
          by_cases hdvd : c ∣ d * (j : ℤ)
          · obtain ⟨q, hq⟩ := hdvd
            have harg1 : (-(d : ℝ) * (j : ℝ)) / (c : ℝ) = ((-q : ℤ) : ℝ) := by
              have hqR : (d : ℝ) * (j : ℝ) = (c : ℝ) * (q : ℝ) := by exact_mod_cast hq
              push_cast; field_simp [hc0]; linarith
            have harg2 : (d * (j : ℤ) : ℝ) / (c : ℝ) = (q : ℝ) := by
              have hqR : (d * (j : ℤ) : ℝ) = (c : ℝ) * (q : ℝ) := by exact_mod_cast hq
              rw [hqR]; field_simp [hc0]
            rw [harg1, harg2, Int.fract_intCast, Int.fract_intCast, sub_zero]
            rcases Nat.even_or_odd (l + 1) with hev | hodd
            · rw [← sub_zero (1 : ℝ), bernoulliFun_eval_one_sub, hev.neg_one_pow, one_mul]
            · obtain ⟨t, ht⟩ := hodd
              rw [← sub_zero (1 : ℝ), bernoulliFun_odd_one_sub ⟨t, ht⟩,
                bernoulliFun_odd_zero ⟨t, ht⟩ (by omega : 3 ≤ l + 1), neg_zero]
          · have hneg_eq :
                (-(d : ℝ) * (j : ℝ)) / (c : ℝ) = -((d * (j : ℤ) : ℝ) / (c : ℝ)) := by
              push_cast; ring
            rw [hneg_eq, Int.fract_neg (by
              intro hfl
              apply hdvd
              refine ⟨⌊(d * (j : ℤ) : ℝ) / (c : ℝ)⌋, ?_⟩
              have hfl' :
                  (d * (j : ℤ) : ℝ) / (c : ℝ) = (⌊(d * (j : ℤ) : ℝ) / (c : ℝ)⌋ : ℝ) := by
                have := Int.fract_add_floor ((d * (j : ℤ) : ℝ) / (c : ℝ))
                linarith
              rw [div_eq_iff hc0] at hfl'
              exact_mod_cast hfl'.trans (mul_comm _ _))]
        rw [hb_eq, mul_div_assoc]
      rw [← hRHS_eq, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  have houter := IsBigO.sum fun l (hl : l ∈ Finset.range (2 * m - 1)) =>
    (hinner_l l hl).const_mul_left ((η : ℂ) ^ (2 * m - 1 - (l + 1)))
  convert houter using 1
  ext k
  rw [Finset.sum_apply]
  have hS := doubleLatticeSum_eq_sum_bernoulliExpSum k (by omega : 1 ≤ m) V hc hα hη_pos
  dsimp only at hS
  change (doubleLatticeSum k m c d η : ℂ) =
    -(∑ l ∈ Finset.range (2 * m - 1),
      (η : ℂ) ^ (2 * m - 1 - (l + 1)) *
        ∑ j ∈ Finset.range c.natAbs,
          bernoulliExpSum k (2 * m - (l + 1)) ((j : ℝ) / (c : ℝ)) *
            bernoulliExpSum ⌊(k : ℝ) / η⌋.toNat (l + 1)
              ((-(d : ℝ) * (j : ℝ)) / (c : ℝ))) at hS
  rw [Complex.ofReal_sub, hS]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_sub, mul_neg, sub_right_inj]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Papers.arxiv_2412_05627
