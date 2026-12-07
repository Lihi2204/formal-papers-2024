module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "On Widmer’s
   criteria for the Northcott property", arXiv:2401.03730v2, https://arxiv.org/abs/2401.03730v2,
   DOI: https://doi.org/10.1090/proc/16926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Height.LocalDegreeNorthcott
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

import PaperLib.NumberTheory.NumberField.RootDiscriminant
import PaperLib.NumberTheory.Sieve.ProgressionReciprocal
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# Cyclic Prime-Degree Northcott Tower with Bounded Root-Discriminant Ratios

This module constructs, in `AlgebraicClosure ℚ`, the sequence of cyclic prime-degree Galois
extensions `(F_i)_{i ∈ ℕ}` over `ℚ` invoked in the proof of Theorem 2 of
Checcoli and Fehm (`arXiv:2401.03730v2`, §3, lines 305–329, adapting §3, Proof of Theorem 1.6 of
Checcoli–Fehm 2021).

Specifically, we construct a strictly increasing sequence of rational primes `cyclicTowerPrime`
and a sequence of subfields `cyclicTowerField : ℕ → IntermediateField ℚ (AlgebraicClosure ℚ)` such
that:
1. Each `cyclicTowerField i / ℚ` is a cyclic Galois extension of prime degree
   `cyclicTowerPrime i`.
2. The discriminants `NumberField.discr (cyclicTowerField i)` are pairwise coprime.
3. Every constituent satisfies
   `|(NumberField.discr (cyclicTowerField i) : ℝ)| ^ (1 / (cyclicTowerPrime i : ℝ) ^ 2) ≤ 3`.
4. The infinite Galois compositum `⨆ i, cyclicTowerField i` satisfies the Northcott property
   `Northcott (NumberField.absLogHeight₁ (K := ↥(⨆ i, cyclicTowerField i)))` via the
   Bombieri–Zannier prime-splitting criterion.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_03730

open Finset Ideal IntermediateField IsDedekindDomain Module
open scoped NumberField

/-! ### Analytic supply of primes in arithmetic progressions `≡ 1 (mod Q)` -/

private lemma exists_finset_primesCongrOne_sum_ge (Q M₀ : ℕ) (hQ : 1 ≤ Q) :
    ∃ S : Finset ℕ,
      (∀ ℓ ∈ S, ℓ.Prime) ∧
      (∀ ℓ ∈ S, M₀ < ℓ) ∧
      (∀ ℓ ∈ S, ℓ ≡ 1 [MOD Q]) ∧
      1 ≤ ∑ ℓ ∈ S, Real.log (ℓ : ℝ) / ((ℓ : ℝ) + 1) := by
  obtain ⟨C, hC_pos, hSW⟩ :=
    Nat.exists_abs_sum_inv_primesCongrOne_filter_gt_sub_le 1 1 zero_lt_one
  let y : ℝ := max (max 3 (Real.exp 1)) (max (M₀ : ℝ) (Real.exp (Q : ℝ)))
  have hy3 : 3 ≤ y := (le_max_left _ _).trans (le_max_left _ _)
  have he1 : Real.exp 1 ≤ y := (le_max_right _ _).trans (le_max_left _ _)
  have hyM : (M₀ : ℝ) ≤ y := (le_max_left _ _).trans (le_max_right _ _)
  have hyQ : Real.exp (Q : ℝ) ≤ y := (le_max_right _ _).trans (le_max_right _ _)
  have hlogy_ge1 : 1 ≤ Real.log y := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he1
  have hlogy_pos : 0 < Real.log y := zero_lt_one.trans_le hlogy_ge1
  have hQ_le_logy : (Q : ℝ) ≤ (Real.log y) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hyQ
  have hφ_pos_nat : 0 < Q.totient := Nat.totient_pos.mpr hQ
  have hφ_pos : (0 : ℝ) < Q.totient := by exact_mod_cast hφ_pos_nat
  let Δ : ℝ := C + 2 * (Q.totient : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  let x : ℝ := Real.exp (Real.exp (Real.log (Real.log y) + Δ))
  have hy_eq : y = Real.exp (Real.exp (Real.log (Real.log y))) := by
    rw [Real.exp_log hlogy_pos, Real.exp_log (by positivity)]
  have hyx : y ≤ x := by
    rw [hy_eq]
    exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by linarith))
  have hloglog_x : Real.log (Real.log x) = Real.log (Real.log y) + Δ := by
    dsimp only [x]
    rw [Real.log_exp, Real.log_exp]
  let S : Finset ℕ := (Nat.primesCongrOne Q x).filter (fun ℓ : ℕ ↦ y < (ℓ : ℝ))
  have hbd := hSW Q hQ y x hy3 hyx hQ_le_logy
  rw [hloglog_x, add_sub_cancel_left, Real.rpow_one] at hbd
  have herr_le : C / ((Q.totient : ℝ) * Real.log y) ≤ C / (Q.totient : ℝ) := by
    refine div_le_div_of_nonneg_left hC_pos.le hφ_pos ?_
    nlinarith
  have hsum_inv_ge : 2 ≤ ∑ ℓ ∈ S, (1 / (ℓ : ℝ)) := by
    have hlow : Δ / (Q.totient : ℝ) - C / ((Q.totient : ℝ) * Real.log y) ≤
        ∑ ℓ ∈ S, (1 / (ℓ : ℝ)) := by
      have h1 := (abs_sub_le_iff.mp hbd).2
      linarith
    have hmain : Δ / (Q.totient : ℝ) - C / (Q.totient : ℝ) = 2 := by
      dsimp only [Δ]
      field_simp [hφ_pos.ne']
      ring
    linarith
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    exact (Nat.mem_primesCongrOne_iff.mp (Finset.mem_of_mem_filter ℓ hℓ)).1
  · intro ℓ hℓ
    have hyℓ : y < (ℓ : ℝ) := (Finset.mem_filter.mp hℓ).2
    exact_mod_cast hyM.trans_lt hyℓ
  · intro ℓ hℓ
    exact (Nat.mem_primesCongrOne_iff.mp (Finset.mem_of_mem_filter ℓ hℓ)).2.2
  · have hterm : ∀ ℓ ∈ S, (1 / 2 : ℝ) * (1 / (ℓ : ℝ)) ≤
        Real.log (ℓ : ℝ) / ((ℓ : ℝ) + 1) := by
      intro ℓ hℓ
      have hyℓ : y < (ℓ : ℝ) := (Finset.mem_filter.mp hℓ).2
      have hℓ3 : (3 : ℝ) < (ℓ : ℝ) := hy3.trans_lt hyℓ
      have hlogℓ : 1 ≤ Real.log (ℓ : ℝ) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he1.trans hyℓ.le)
      calc (1 / 2 : ℝ) * (1 / (ℓ : ℝ))
          = 1 / (2 * (ℓ : ℝ)) := by ring
        _ ≤ Real.log (ℓ : ℝ) / ((ℓ : ℝ) + 1) :=
            div_le_div₀ (by linarith) hlogℓ (by linarith) (by linarith)
    calc (1 : ℝ) = (1 / 2 : ℝ) * 2 := by norm_num
      _ ≤ (1 / 2 : ℝ) * ∑ ℓ ∈ S, (1 / (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_inv_ge (by norm_num)
      _ = ∑ ℓ ∈ S, (1 / 2 : ℝ) * (1 / (ℓ : ℝ)) := Finset.mul_sum _ _ _
      _ ≤ ∑ ℓ ∈ S, Real.log (ℓ : ℝ) / ((ℓ : ℝ) + 1) := Finset.sum_le_sum hterm

private lemma cube_succ_le_three_pow {k : ℕ} (hk : 5 ≤ k) : (k + 1) ^ 3 ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn2 : 2 * (n + 1) ^ 3 ≥ 3 * (n + 1) ^ 2 + 3 * (n + 1) + 1 := by
      nlinarith
    calc (n + 2) ^ 3
        = (n + 1) ^ 3 + (3 * (n + 1) ^ 2 + 3 * (n + 1) + 1) := by ring
      _ ≤ (n + 1) ^ 3 + 2 * (n + 1) ^ 3 := Nat.add_le_add_left hn2 _
      _ = 3 * (n + 1) ^ 3 := by ring
      _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (n + 1) := by rw [pow_succ']

private lemma exists_prime_and_primes_mod_one_prod_le (m B₀ : ℕ) (hm : 1 ≤ m) :
    ∃ (p : ℕ) (q : Fin m → ℕ),
      p.Prime ∧ p ≠ 2 ∧ B₀ < p ∧
      Function.Injective q ∧
      (∀ j, (q j).Prime ∧ q j ≠ 2 ∧ max B₀ p < q j ∧ p ∣ q j - 1) ∧
      (∏ j, q j) ≤ 3 ^ p := by
  obtain ⟨C, hC_pos, hSW⟩ :=
    Chebyshev.exists_siegel_walfisz_thetaIntMod 2 2 (by norm_num)
  let C_nat : ℕ := ⌈C⌉₊ + 1
  let K₀ : ℕ := max 6 (max (B₀ + 3) (max (4 * m ^ 2 + 1) (2 * C_nat * m ^ 2 + 1)))
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (m * K₀)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hK₀_ge6 : 6 ≤ K₀ := le_max_left _ _
  have hp_gt_B₀ : B₀ < p := by
    have hB : B₀ + 3 ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
    have hmK : K₀ ≤ m * K₀ := Nat.le_mul_of_pos_left K₀ hm
    omega
  have hp_ne2 : p ≠ 2 := by
    have hmK : 6 ≤ m * K₀ := le_trans hK₀_ge6 (Nat.le_mul_of_pos_left K₀ hm)
    omega
  let k : ℕ := p / m
  have hk_ge_K₀ : K₀ ≤ k := (Nat.le_div_iff_mul_le hm).mpr (by rwa [mul_comm])
  have hk_ge5 : 5 ≤ k := by omega
  have hp_lt_mk1 : p < m * (k + 1) := by
    have hdiv := Nat.div_add_mod p m
    have hmod : p % m < m := Nat.mod_lt p hm
    calc p = m * k + p % m := hdiv.symm
      _ < m * k + m := Nat.add_lt_add_left hmod _
      _ = m * (k + 1) := by ring
  let x : ℝ := (3 : ℝ) ^ ((p : ℝ) / (m : ℝ))
  have hpm_ge_k : (k : ℝ) ≤ (p : ℝ) / (m : ℝ) := by
    have hmk : (m * k : ℕ) ≤ p := Nat.mul_div_le p m
    have hmk_r : (m : ℝ) * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmk
    exact (le_div_iff₀ hm_pos).mpr (by linarith)
  have hx_ge_3k : ((3 ^ k : ℕ) : ℝ) ≤ x := by
    dsimp only [x]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hpm_ge_k
  have hx3 : 3 ≤ x := by
    have h35 : (3 : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) := by
      have : 3 ≤ 3 ^ k :=
        le_trans (by norm_num : 3 ≤ 3 ^ 5) (Nat.pow_le_pow_right (by omega) hk_ge5)
      exact_mod_cast this
    exact h35.trans hx_ge_3k
  have hlog3_gt1 : 1 < Real.log 3 := by
    have h56 : Real.log (5 / 6 : ℝ) ≤ -1 / 6 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6)]
    have hpow : Real.log ((5 / 6 : ℝ) ^ 6) ≤ -1 := by
      rw [Real.log_pow]
      push_cast
      linarith
    have hlt : Real.log ((3 : ℝ)⁻¹) < Real.log ((5 / 6 : ℝ) ^ 6) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_inv] at hlt
    linarith
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlogx : Real.log x = ((p : ℝ) / (m : ℝ)) * Real.log 3 := by
    dsimp only [x]
    rw [Real.log_rpow (by norm_num)]
  have hlogx_ge : (p : ℝ) / (m : ℝ) ≤ Real.log x := by
    rw [hlogx]
    nlinarith [div_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) hm_pos]
  have hlogx_pos : 0 < Real.log x :=
    (div_pos (by exact_mod_cast hp.pos) hm_pos).trans_le hlogx_ge
  have hp_le_logx_sq : (p : ℝ) ≤ (Real.log x) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have hpm_sq : ((p : ℝ) / (m : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogx_ge 2
    have hpm_ge_m : (m : ℝ) ^ 2 ≤ (p : ℝ) := by
      have h4m : 4 * m ^ 2 + 1 ≤ K₀ :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hm2_p : m ^ 2 ≤ p := by nlinarith [Nat.le_mul_of_pos_left K₀ hm]
      exact_mod_cast hm2_p
    have hp_le_pmsq : (p : ℝ) ≤ ((p : ℝ) / (m : ℝ)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (pow_pos hm_pos 2)]
      have hp_nn : (0 : ℝ) ≤ p := by positivity
      calc (p : ℝ) * (m : ℝ) ^ 2 ≤ (p : ℝ) * (p : ℝ) :=
            mul_le_mul_of_nonneg_left hpm_ge_m hp_nn
        _ = (p : ℝ) ^ 2 := (sq _).symm
    exact hp_le_pmsq.trans hpm_sq
  have htheta_bd := hSW x hx3 p hp.one_lt.le hp_le_logx_sq 1 isCoprime_one_left
  rw [Real.rpow_two] at htheta_bd
  have hx_pos : 0 < x := by linarith
  have hp_pos_r : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hφ_le_p : (p.totient : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.totient_le p
  have hφ_pos_r : (0 : ℝ) < p.totient := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hmain_ge : x / (p : ℝ) ≤ x / (p.totient : ℝ) :=
    div_le_div_of_nonneg_left hx_pos.le hφ_pos_r hφ_le_p
  have herr_le_half : C * x / (Real.log x) ^ 2 ≤ x / (2 * (p : ℝ)) := by
    have hlog_sq_ge : ((p : ℝ) / (m : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogx_ge 2
    have h1 : C * x / (Real.log x) ^ 2 ≤ C * x / ((p : ℝ) / (m : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_sq_ge
    have hCm : 2 * C * (m : ℝ) ^ 2 ≤ (p : ℝ) := by
      have hCK : 2 * C_nat * m ^ 2 + 1 ≤ K₀ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hCp : 2 * C_nat * m ^ 2 ≤ p := by nlinarith [Nat.le_mul_of_pos_left K₀ hm]
      have hC_le : C ≤ (C_nat : ℝ) := by
        dsimp only [C_nat]
        push_cast
        linarith [Nat.le_ceil C]
      have hCp_r : 2 * (C_nat : ℝ) * (m : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hCp
      nlinarith
    have h2 : C * x / ((p : ℝ) / (m : ℝ)) ^ 2 ≤ x / (2 * (p : ℝ)) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : C * x * (2 * (p : ℝ)) = x * (2 * C * (m : ℝ) ^ 2) * ((p : ℝ) / (m : ℝ) ^ 2) := by
        field_simp [hm_pos.ne']
      rw [this, show x * ((p : ℝ) ^ 2 / (m : ℝ) ^ 2) =
        x * (p : ℝ) * ((p : ℝ) / (m : ℝ) ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCm hx_pos.le) (by positivity)
    exact h1.trans h2
  have htheta_ge : x / (2 * (p : ℝ)) ≤ Chebyshev.thetaIntMod x p 1 := by
    have hlow := (abs_sub_le_iff.mp htheta_bd).2
    have hhalf : x / (2 * (p : ℝ)) = (1 / 2) * (x / (p : ℝ)) := by ring
    linarith
  let U : Finset ℕ := (Finset.Ioc 0 ⌊x⌋₊).filter (fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ 1 [ZMOD p])
  have htheta_le_card : Chebyshev.thetaIntMod x p 1 ≤ (U.card : ℝ) * Real.log x := by
    rw [Chebyshev.thetaIntMod_def]
    calc ∑ q ∈ U, Real.log (q : ℝ)
        ≤ ∑ _q ∈ U, Real.log x := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hqIoc := (Finset.mem_filter.mp hq).1
          have hq_prime := (Finset.mem_filter.mp hq).2.1
          have hqx : (q : ℝ) ≤ x :=
            (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqIoc).2).trans (Nat.floor_le hx_pos.le)
          exact Real.log_le_log (by exact_mod_cast hq_prime.pos) hqx
      _ = (U.card : ℝ) * Real.log x := by simp
  have hm_log_lt : (m : ℝ) * Real.log x < x / (2 * (p : ℝ)) := by
    have hmlog : (m : ℝ) * Real.log x ≤ 2 * (p : ℝ) := by
      have h1 : (m : ℝ) * Real.log x = (p : ℝ) * Real.log 3 := by
        rw [hlogx]
        field_simp [hm_pos.ne']
      nlinarith
    have h4p2_lt_x : 4 * (p : ℝ) ^ 2 < x := by
      have hcube : (k + 1) ^ 3 ≤ 3 ^ k := cube_succ_le_three_pow hk_ge5
      have hk_gt : 4 * m ^ 2 + 1 ≤ k := by
        have h4m : 4 * m ^ 2 + 1 ≤ K₀ :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        omega
      have hnat_lt : 4 * p ^ 2 < (k + 1) ^ 3 := by
        have hp2 : p ^ 2 < m ^ 2 * (k + 1) ^ 2 := by
          calc p ^ 2 < (m * (k + 1)) ^ 2 := Nat.pow_lt_pow_left hp_lt_mk1 (by norm_num)
            _ = m ^ 2 * (k + 1) ^ 2 := by ring
        calc 4 * p ^ 2 < 4 * (m ^ 2 * (k + 1) ^ 2) := by omega
          _ = (4 * m ^ 2) * (k + 1) ^ 2 := by ring
          _ < (k + 1) * (k + 1) ^ 2 := by
              refine Nat.mul_lt_mul_of_pos_right ?_ (by positivity)
              omega
          _ = (k + 1) ^ 3 := by ring
      have hr_lt : 4 * (p : ℝ) ^ 2 < ((3 ^ k : ℕ) : ℝ) := by
        exact_mod_cast hnat_lt.trans_le hcube
      exact hr_lt.trans_le hx_ge_3k
    rw [lt_div_iff₀ (by positivity)]
    calc (m : ℝ) * Real.log x * (2 * (p : ℝ))
        ≤ (2 * (p : ℝ)) * (2 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hmlog (by positivity)
      _ = 4 * (p : ℝ) ^ 2 := by ring
      _ < x := h4p2_lt_x
  have hm_lt_card : m < U.card := by
    have hr : (m : ℝ) * Real.log x < (U.card : ℝ) * Real.log x :=
      hm_log_lt.trans_le (htheta_ge.trans htheta_le_card)
    have hm_r : (m : ℝ) < (U.card : ℝ) := lt_of_mul_lt_mul_right hr hlogx_pos.le
    exact_mod_cast hm_r
  obtain ⟨V, hVU, hVcard⟩ := Finset.exists_subset_card_eq hm_lt_card.le
  let q : Fin m → ℕ := fun j ↦ V.orderEmbOfFin hVcard j
  have hq_inj : Function.Injective q := (V.orderEmbOfFin hVcard).injective
  refine ⟨p, q, hp, hp_ne2, hp_gt_B₀, hq_inj, ?_, ?_⟩
  · intro j
    have hqU : q j ∈ U := hVU (V.orderEmbOfFin_mem hVcard j)
    obtain ⟨_, hq_prime, hq_mod⟩ := Finset.mem_filter.mp hqU
    have hdvd_int : (p : ℤ) ∣ (q j : ℤ) - 1 := Int.ModEq.dvd hq_mod.symm
    have hq_ge1 : 1 ≤ q j := hq_prime.one_lt.le
    have hdvd_nat : p ∣ q j - 1 := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub hq_ge1, Nat.cast_one]
      exact hdvd_int
    have hq_sub_pos : 0 < q j - 1 := Nat.sub_pos_of_lt hq_prime.one_lt
    have hp_le_sub : p ≤ q j - 1 := Nat.le_of_dvd hq_sub_pos hdvd_nat
    have hmax_lt : max B₀ p < q j := by omega
    have hp2 : 2 ≤ p := hp.two_le
    have hq_ne2 : q j ≠ 2 := by omega
    exact ⟨hq_prime, hq_ne2, hmax_lt, hdvd_nat⟩
  · have hprod_r : ((∏ j : Fin m, q j : ℕ) : ℝ) ≤ ((3 ^ p : ℕ) : ℝ) := by
      push_cast
      calc (∏ j : Fin m, (q j : ℝ))
          ≤ ∏ _j : Fin m, x := by
            refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
            have hqU : q j ∈ U := hVU (V.orderEmbOfFin_mem hVcard j)
            have hqIoc := (Finset.mem_filter.mp hqU).1
            exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp hqIoc).2).trans (Nat.floor_le hx_pos.le)
        _ = x ^ m := by simp
        _ = (3 : ℝ) ^ p := by
            dsimp only [x]
            rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num),
              div_mul_cancel₀ _ hm_pos.ne', Real.rpow_natCast]
    exact_mod_cast hprod_r

/-! ### Cyclic prime-degree subfields of cyclotomic composita -/

private lemma exists_surjective_hom_zmod_of_isCyclic {G : Type*} [CommGroup G] [Finite G]
    [IsCyclic G] {p : ℕ} [Fact p.Prime] (hdvd : p ∣ Nat.card G) :
    ∃ α : G →* Multiplicative (ZMod p), Function.Surjective α := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let n : ℕ := Fintype.card G
  have hn_eq : Nat.card G = n := Nat.card_eq_fintype_card
  have hdvd_n : p ∣ n := hn_eq ▸ hdvd
  have hn_pos : 0 < n := Fintype.card_pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg_gen, hn_eq]
  have huniq : ∀ x : G, ∃! k : ZMod n, x = g ^ k.val := IsCyclic.unique_zpow_zmod hg_gen
  let efun : Multiplicative (ZMod n) → G := fun k ↦ g ^ (Multiplicative.toAdd k).val
  have he_bij : Function.Bijective efun := by
    refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨k₀, _, hk₀⟩ := huniq (efun a)
      have h1 := hk₀ (Multiplicative.toAdd a) rfl
      have h2 := hk₀ (Multiplicative.toAdd b) hab
      exact Multiplicative.toAdd.injective (h1.trans h2.symm)
    · obtain ⟨k, hk, _⟩ := huniq x
      exact ⟨Multiplicative.ofAdd k, hk.symm⟩
  have he_mul : ∀ a b : Multiplicative (ZMod n), efun (a * b) = efun a * efun b := by
    intro a b
    let ka : ℕ := (Multiplicative.toAdd a).val
    let kb : ℕ := (Multiplicative.toAdd b).val
    change g ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b).val) = g ^ ka * g ^ kb
    rw [ZMod.val_add]
    change g ^ ((ka + kb) % n) = g ^ ka * g ^ kb
    rw [← hord, pow_mod_orderOf, pow_add]
  let hom : Multiplicative (ZMod n) →* G :=
    { toFun := efun, map_one' := by simp [efun], map_mul' := he_mul }
  let e : Multiplicative (ZMod n) ≃* G := MulEquiv.ofBijective hom he_bij
  let proj : Multiplicative (ZMod n) →* Multiplicative (ZMod p) :=
    (ZMod.castHom hdvd_n (ZMod p)).toAddMonoidHom.toMultiplicative
  have hproj_surj : Function.Surjective proj := by
    intro y
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective hdvd_n (Multiplicative.toAdd y)
    refine ⟨Multiplicative.ofAdd x, ?_⟩
    change Multiplicative.ofAdd (ZMod.castHom hdvd_n (ZMod p) x) = y
    rw [hx, ofAdd_toAdd]
  exact ⟨proj.comp e.symm.toMonoidHom, hproj_surj.comp e.symm.surjective⟩

private lemma natAbs_discr_dvd_prime_pow_of_cyclotomic {q p : ℕ} (hq : q.Prime)
    (hp : p.Prime) (hpq : p < q) (hdvd : p ∣ q - 1)
    {C : Type*} [Field C] [NumberField C] [IsCyclotomicExtension {q} ℚ C]
    (E : IntermediateField ℚ C) (hdeg : finrank ℚ E = p) :
    (NumberField.discr E).natAbs ∣ q ^ (p - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hC_deg : finrank ℚ C = q - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank q C, Nat.totient_prime hq]
  have htower_deg : finrank ℚ E * finrank E C = finrank ℚ C :=
    Module.finrank_mul_finrank ℚ E C
  let k : ℕ := (q - 1) / p
  have hkp : p * k = q - 1 := Nat.mul_div_cancel' hdvd
  have hEC_deg : finrank E C = k := by
    rw [hdeg, hC_deg, ← hkp] at htower_deg
    exact Nat.eq_of_mul_eq_mul_left hp.pos htower_deg
  have hk_pos : 1 ≤ k := by
    by_contra! hk0
    have hk_eq0 : k = 0 := by omega
    rw [hk_eq0, mul_zero] at hkp
    have hp2 : 2 ≤ p := hp.two_le
    omega
  have hdiscr_C : (NumberField.discr C).natAbs = q ^ (q - 2) := by
    rw [IsCyclotomicExtension.Rat.discr_prime q C, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have htower_discr :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) C (𝓞 C)
  rw [hdiscr_C, hEC_deg] at htower_discr
  have hζ := IsCyclotomicExtension.zeta_spec q ℚ C
  have hq1 : q ^ (0 + 1) = q := by simp
  have : IsCyclotomicExtension {q ^ (0 + 1)} ℚ C := by rwa [hq1]
  have hζ' : IsPrimitiveRoot (IsCyclotomicExtension.zeta q ℚ C) (q ^ (0 + 1)) := by
    rwa [hq1]
  let 𝔔 : Ideal (𝓞 C) := Ideal.span {hζ.toInteger - 1}
  have h𝔔_prime : 𝔔.IsPrime := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' q hζ
  have h𝔔_ne_top : 𝔔 ≠ ⊤ := h𝔔_prime.ne_top
  have h𝔔_norm : Ideal.absNorm 𝔔 = q :=
    IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one q 0 hζ'
  have h𝔔_ram_Z : 𝔔.ramificationIdx ℤ = q - 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_span_zeta_sub_one' q hζ
  let 𝔓 : Ideal (𝓞 E) := 𝔔.under (𝓞 E)
  have : 𝔓.IsPrime := Ideal.IsPrime.under (𝓞 E) 𝔔
  have : 𝔔.LiesOver 𝔓 := ⟨rfl⟩
  have : IsScalarTower ℤ (𝓞 E) (𝓞 C) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hram_tower : 𝔔.ramificationIdx ℤ =
      𝔓.ramificationIdx ℤ * 𝔔.ramificationIdx (𝓞 E) :=
    Ideal.ramificationIdx_tower (R := ℤ) 𝔓 𝔔
  have h𝔓_ram_le : 𝔓.ramificationIdx ℤ ≤ p := by
    let pZ : Ideal ℤ := 𝔓.under ℤ
    have : pZ.IsPrime := Ideal.IsPrime.under ℤ 𝔓
    have : 𝔓.LiesOver pZ := ⟨rfl⟩
    have hpZ_ne_bot : pZ ≠ ⊥ := by
      intro hbot
      have hmem : (q : ℤ) ∈ pZ := by
        change algebraMap (𝓞 E) (𝓞 C) (algebraMap ℤ (𝓞 E) (q : ℤ)) ∈ 𝔔
        rw [← IsScalarTower.algebraMap_apply ℤ (𝓞 E) (𝓞 C), map_natCast]
        exact IsCyclotomicExtension.Rat.p_mem_span_zeta_sub_one q 0 hζ'
      rw [hbot, Ideal.mem_bot] at hmem
      exact hq.ne_zero (Int.ofNat_eq_zero.mp hmem)
    let _ : Fintype (pZ.primesOver (𝓞 E)) :=
      (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 E) pZ).fintype
    have hsum := Ideal.sum_ramification_inertia_eq_finrank (S := 𝓞 E) pZ
    rw [NumberField.RingOfIntegers.rank E, hdeg] at hsum
    have hle_prod : 𝔓.ramificationIdx ℤ * 𝔓.inertiaDeg ℤ ≤ p := by
      rw [← hsum]
      exact Finset.single_le_sum
        (f := fun P : pZ.primesOver (𝓞 E) ↦ P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ)
        (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨𝔓, inferInstance, inferInstance⟩ : pZ.primesOver (𝓞 E)))
    have hf_pos : 1 ≤ 𝔓.inertiaDeg ℤ := Ideal.inertiaDeg_pos 𝔓 ℤ
    nlinarith
  have hk_le_ram : k ≤ 𝔔.ramificationIdx (𝓞 E) := by
    have hp_pos : 0 < p := hp.pos
    rw [h𝔔_ram_Z, ← hkp] at hram_tower
    nlinarith
  have hdvd_diff : 𝔔 ^ (k - 1) ∣ differentIdeal (𝓞 E) (𝓞 C) := by
    rw [TauCeti.pow_dvd_differentIdeal_iff_le_multiplicity (𝓞 E) h𝔔_ne_top]
    have h1 := TauCeti.ramificationIdx_sub_one_le_multiplicity_differentIdeal (𝓞 E) 𝔔
    exact (Nat.sub_le_sub_right hk_le_ram 1).trans h1
  have hnorm_dvd : q ^ (k - 1) ∣ Ideal.absNorm (differentIdeal (𝓞 E) (𝓞 C)) := by
    have h := map_dvd Ideal.absNorm hdvd_diff
    rwa [map_pow, h𝔔_norm] at h
  obtain ⟨u, hu⟩ := hnorm_dvd
  have heq : q ^ (q - 2) = q ^ (k - 1) * (u * (NumberField.discr E).natAbs ^ k) := by
    rw [htower_discr, hu, mul_assoc]
  have hexp_split : q - 2 = (k - 1) + k * (p - 1) := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hq_ge1 : 1 ≤ q := hq.one_lt.le
    have hq_ge2 : 2 ≤ q := hq.two_le
    zify [hk_pos, hp1, hq_ge1, hq_ge2] at hkp ⊢
    linarith
  rw [hexp_split, pow_add] at heq
  have hcancel := Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos (k - 1)) heq.symm
  rw [mul_comm, pow_mul'] at hcancel
  have hdvd_pow : (NumberField.discr E).natAbs ^ k ∣ (q ^ (p - 1)) ^ k := ⟨u, hcancel.symm⟩
  exact (Nat.pow_dvd_pow_iff (by omega : k ≠ 0)).mp hdvd_pow

private lemma finrank_and_discr_sup_of_coprime {M : Type*} [Field M] [NumberField M]
    (A B : IntermediateField ℚ M) [IsGalois ℚ A]
    (hcop : IsCoprime (NumberField.discr A) (NumberField.discr B)) :
    finrank ℚ ↥(A ⊔ B) = finrank ℚ A * finrank ℚ B ∧
      (NumberField.discr ↥(A ⊔ B)).natAbs =
        (NumberField.discr A).natAbs ^ finrank ℚ B *
          (NumberField.discr B).natAbs ^ finrank ℚ A := by
  have hLD : A.LinearDisjoint B :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr M A B hcop
  refine ⟨hLD.finrank_sup, ?_⟩
  let S := ↥(A ⊔ B)
  let A' : IntermediateField ℚ S := A.restrict le_sup_left
  let B' : IntermediateField ℚ S := B.restrict le_sup_right
  have eA : A ≃ₐ[ℚ] A' := IntermediateField.restrictAlgEquiv le_sup_left
  have eB : B ≃ₐ[ℚ] B' := IntermediateField.restrictAlgEquiv le_sup_right
  have : IsGalois ℚ A' := IsGalois.of_algEquiv eA
  have hdA : NumberField.discr A' = NumberField.discr A :=
    (NumberField.discr_eq_discr_of_algEquiv A eA).symm
  have hdB : NumberField.discr B' = NumberField.discr B :=
    (NumberField.discr_eq_discr_of_algEquiv B eB).symm
  have hcop' : IsCoprime (NumberField.discr A') (NumberField.discr B') := by
    rwa [hdA, hdB]
  have htop : A' ⊔ B' = ⊤ := by
    rw [← IntermediateField.lift_inj, IntermediateField.lift_top, IntermediateField.lift_sup,
      IntermediateField.lift_restrict le_sup_left, IntermediateField.lift_restrict le_sup_right]
  have hLD' : A'.LinearDisjoint B' :=
    NumberField.linearDisjoint_of_isGalois_isCoprime_discr S A' B' hcop'
  have hdiff_cop := NumberField.isCoprime_differentIdeal_of_isCoprime_discr S hcop'
  rw [NumberField.natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow S A' B' hLD' htop
      hdiff_cop,
    hdA, hdB, eA.symm.toLinearEquiv.finrank_eq, eB.symm.toLinearEquiv.finrank_eq]

private lemma finrank_and_discr_iSup_finset {M : Type*} [Field M] [NumberField M]
    {m p : ℕ} (hp : p.Prime) (q : Fin m → ℕ) (hq_inj : Function.Injective q)
    (hq_prime : ∀ j, (q j).Prime)
    (E : Fin m → IntermediateField ℚ M) [∀ j, IsGalois ℚ (E j)]
    (hdeg : ∀ j, finrank ℚ (E j) = p)
    (hdiscr : ∀ j, (NumberField.discr (E j)).natAbs ∣ (q j) ^ (p - 1))
    (s : Finset (Fin m)) :
    finrank ℚ ↥(⨆ j ∈ s, E j) = p ^ s.card ∧
      ((NumberField.discr ↥(⨆ j ∈ s, E j)).natAbs) ^ p ∣
        ((∏ j ∈ s, q j) ^ (p - 1)) ^ (p ^ s.card) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hbot : (⨆ j ∈ (∅ : Finset (Fin m)), E j) = ⊥ := by simp
    let e0 : ↥(⨆ j ∈ (∅ : Finset (Fin m)), E j) ≃ₐ[ℚ] ℚ :=
      (IntermediateField.equivOfEq hbot).trans (Algebra.botEquiv ℚ M)
    have hfr : finrank ℚ ↥(⨆ j ∈ (∅ : Finset (Fin m)), E j) = 1 := by
      rw [e0.toLinearEquiv.finrank_eq, Module.finrank_self]
    have hd1 : (NumberField.discr ↥(⨆ j ∈ (∅ : Finset (Fin m)), E j)).natAbs = 1 :=
      (NumberField.natAbs_discr_eq_one_iff_finrank_eq_one).mpr hfr
    simp [hfr, hd1]
  | @insert a s ha ih =>
    obtain ⟨ih_deg, ih_discr⟩ := ih
    have hsup_eq : (⨆ j ∈ insert a s, E j) = E a ⊔ ⨆ j ∈ s, E j := Finset.iSup_insert a s E
    have hqa_cop : ((q a) ^ (p - 1)).Coprime (((∏ j ∈ s, q j) ^ (p - 1)) ^ (p ^ s.card)) := by
      refine Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (Nat.Coprime.pow_right _ ?_))
      refine Nat.Coprime.prod_right fun b hb ↦ ?_
      have hab : q a ≠ q b := fun hEq ↦ ha (hq_inj hEq ▸ hb)
      exact (Nat.coprime_primes (hq_prime a) (hq_prime b)).mpr hab
    have hcop_discr : IsCoprime (NumberField.discr (E a))
        (NumberField.discr ↥(⨆ j ∈ s, E j)) := by
      rw [Int.isCoprime_iff_nat_coprime]
      have hd_s : (NumberField.discr ↥(⨆ j ∈ s, E j)).natAbs ∣
          ((NumberField.discr ↥(⨆ j ∈ s, E j)).natAbs) ^ p :=
        dvd_pow_self _ hp.ne_zero
      exact (hqa_cop.coprime_dvd_left (hdiscr a)).coprime_dvd_right (hd_s.trans ih_discr)
    obtain ⟨hfr_sup, hdiscr_sup⟩ :=
      finrank_and_discr_sup_of_coprime (E a) (⨆ j ∈ s, E j) hcop_discr
    let eSup : ↥(⨆ j ∈ insert a s, E j) ≃ₐ[ℚ] ↥(E a ⊔ ⨆ j ∈ s, E j) :=
      IntermediateField.equivOfEq hsup_eq
    refine ⟨?_, ?_⟩
    · rw [eSup.toLinearEquiv.finrank_eq, hfr_sup, hdeg a, ih_deg,
        Finset.card_insert_of_notMem ha, pow_succ']
    · rw [NumberField.discr_eq_discr_of_algEquiv _ eSup, hdiscr_sup, hdeg a, ih_deg, mul_pow,
        Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ, pow_mul, mul_pow,
        mul_pow, mul_pow]
      exact mul_dvd_mul
        (pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd (hdiscr a) (p ^ s.card)) p)
        (pow_dvd_pow_of_dvd ih_discr p)

private lemma natAbs_discr_pow_dvd_of_le {M : Type*} [Field M] [NumberField M]
    (F₀ E : IntermediateField ℚ M) (h : F₀ ≤ E) :
    (NumberField.discr F₀).natAbs ^ (finrank ℚ E / finrank ℚ F₀) ∣
      (NumberField.discr E).natAbs := by
  let F₀' : IntermediateField ℚ E := F₀.restrict h
  let eF₀ : F₀ ≃ₐ[ℚ] F₀' := IntermediateField.restrictAlgEquiv h
  have hmul : finrank ℚ F₀' * finrank F₀' E = finrank ℚ E :=
    Module.finrank_mul_finrank ℚ F₀' E
  have hpos : 0 < finrank ℚ F₀' := Module.finrank_pos
  have hdiv : finrank ℚ E / finrank ℚ F₀ = finrank F₀' E := by
    rw [eF₀.toLinearEquiv.finrank_eq, ← hmul, Nat.mul_div_right _ hpos]
  rw [hdiv, NumberField.discr_eq_discr_of_algEquiv F₀ eF₀]
  exact ⟨Ideal.absNorm (TauCeti.relDiscr (𝓞 F₀') (𝓞 E)),
    NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr (K := F₀') (L := E)⟩

private lemma exists_cyclic_subfield_splitting_finset {p r : ℕ} (hp : p.Prime)
    (T : Finset ℕ) (hT_prime : ∀ ℓ ∈ T, ℓ.Prime) (hT_card : T.card ≤ r)
    (q : Fin (r + 1) → ℕ) (hq_inj : Function.Injective q)
    (hq_props : ∀ j, (q j).Prime ∧ q j ≠ 2 ∧ p < q j ∧ (∀ ℓ ∈ T, ℓ < q j) ∧ p ∣ q j - 1) :
    let Q := ∏ j : Fin (r + 1), q j
    ∃ (F : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : FiniteDimensional ℚ F),
      IsGalois ℚ F ∧
      IsCyclic (F ≃ₐ[ℚ] F) ∧
      finrank ℚ F = p ∧
      (have : NumberField F := ⟨⟩; (NumberField.discr F).natAbs ∣ Q ^ (p - 1)) ∧
      (∀ ℓ ∈ T, NumberField.IsTotallySplitPrime F ℓ) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≡ 1 [MOD Q] → NumberField.IsTotallySplitPrime F ℓ) := by
  classical
  let m : ℕ := r + 1
  let Q : ℕ := ∏ j : Fin m, q j
  have hQ_pos : 0 < Q := Finset.prod_pos fun j _ ↦ (hq_props j).1.pos
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  have : NeZero (Q : ℚ) := ⟨Nat.cast_ne_zero.mpr hQ_pos.ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  let Ω := AlgebraicClosure ℚ
  let CQ := CyclotomicField Q ℚ
  have : IsCyclotomicExtension ({Q} : Set ℕ) ℚ CQ := CyclotomicField.isCyclotomicExtension Q ℚ
  have : NumberField CQ := IsCyclotomicExtension.numberField {Q} ℚ CQ
  have : IsGalois ℚ CQ := IsCyclotomicExtension.isGalois {Q} ℚ CQ
  have hζQ : IsPrimitiveRoot (IsCyclotomicExtension.zeta Q ℚ CQ) Q :=
    IsCyclotomicExtension.zeta_spec Q ℚ CQ
  have hgal_comm : ∀ a b : CQ ≃ₐ[ℚ] CQ, a * b = b * a := fun a b ↦
    (IsCyclotomicExtension.Rat.galEquivZMod Q CQ).injective (by simp [mul_comm])
  have hCQ_norm : ∀ H : Subgroup (CQ ≃ₐ[ℚ] CQ), H.Normal := fun H ↦
    ⟨fun n hn g ↦ by rwa [hgal_comm g n, mul_inv_cancel_right]⟩
  have hdvd_Q : ∀ j : Fin m, q j ∣ Q := fun j ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hζ_sub : ∀ j : Fin m, ∃ ζj : CQ, IsPrimitiveRoot ζj (q j) := by
    intro j
    obtain ⟨d, hd⟩ := hdvd_Q j
    exact ⟨_, IsPrimitiveRoot.pow hQ_pos hζQ (by rw [mul_comm]; exact hd)⟩
  choose ζj hζj using hζ_sub
  let CSub : Fin m → IntermediateField ℚ CQ := fun j ↦ ℚ⟮ζj j⟯
  have hCSub_cyc : ∀ j : Fin m, IsCyclotomicExtension {q j} ℚ (CSub j) := fun j ↦ by
    have : NeZero (q j) := ⟨(hq_props j).1.ne_zero⟩
    exact (hζj j).intermediateField_adjoin_isCyclotomicExtension ℚ
  have hα_ex : ∀ j : Fin m,
      ∃ α : (ZMod (q j))ˣ →* Multiplicative (ZMod p), Function.Surjective α := by
    intro j
    have : Fact (q j).Prime := ⟨(hq_props j).1⟩
    have hcard_u : Nat.card (ZMod (q j))ˣ = q j - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime (hq_props j).1]
    exact exists_surjective_hom_zmod_of_isCyclic (hcard_u ▸ (hq_props j).2.2.2.2)
  choose α hα_surj using hα_ex
  let ψ : ∀ _j : Fin m, (CQ ≃ₐ[ℚ] CQ) →* Multiplicative (ZMod p) := fun j ↦
    (α j).comp ((ZMod.unitsMap (hdvd_Q j)).comp
      (IsCyclotomicExtension.Rat.galEquivZMod Q CQ).toMonoidHom)
  let Ej : Fin m → IntermediateField ℚ CQ := fun j ↦ IntermediateField.fixedField (ψ j).ker
  have hEj_gal : ∀ j, IsGalois ℚ (Ej j) := fun j ↦ by
    have : (ψ j).ker.Normal := hCQ_norm (ψ j).ker
    exact IsGalois.of_fixedField_normal_subgroup (ψ j).ker
  have hEj_props : ∀ j : Fin m,
      finrank ℚ (Ej j) = p ∧ (NumberField.discr (Ej j)).natAbs ∣ (q j) ^ (p - 1) := by
    intro j
    have : NeZero (q j) := ⟨(hq_props j).1.ne_zero⟩
    have : IsCyclotomicExtension {q j} ℚ (CSub j) := hCSub_cyc j
    have : NumberField (CSub j) := IsCyclotomicExtension.numberField {q j} ℚ (CSub j)
    have : IsGalois ℚ (CSub j) := IsCyclotomicExtension.isGalois {q j} ℚ (CSub j)
    let ψSub : ((CSub j) ≃ₐ[ℚ] (CSub j)) →* Multiplicative (ZMod p) :=
      (α j).comp (IsCyclotomicExtension.Rat.galEquivZMod (q j) (CSub j)).toMonoidHom
    have hψSub_surj : Function.Surjective ψSub :=
      (hα_surj j).comp (IsCyclotomicExtension.Rat.galEquivZMod (q j) (CSub j)).surjective
    let Ej0 : IntermediateField ℚ (CSub j) := IntermediateField.fixedField ψSub.ker
    have hCSub_comm : ∀ a b : (CSub j) ≃ₐ[ℚ] (CSub j), a * b = b * a := fun a b ↦
      (IsCyclotomicExtension.Rat.galEquivZMod (q j) (CSub j)).injective (by simp [mul_comm])
    have : ψSub.ker.Normal :=
      ⟨fun n hn g ↦ by rwa [hCSub_comm g n, mul_inv_cancel_right]⟩
    have : IsGalois ℚ Ej0 := IsGalois.of_fixedField_normal_subgroup ψSub.ker
    have hEj0_deg : finrank ℚ Ej0 = p := by
      have hmul := Module.finrank_mul_finrank ℚ Ej0 (CSub j)
      rw [IntermediateField.finrank_fixedField_eq_card ψSub.ker,
        ← IsGalois.card_aut_eq_finrank (F := ℚ) (E := CSub j)] at hmul
      have hlag := Subgroup.card_mul_index ψSub.ker
      have hind : ψSub.ker.index = p := by
        rw [Subgroup.index_eq_card]
        have heq := QuotientGroup.quotientKerEquivOfSurjective ψSub hψSub_surj
        rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
          ZMod.card p]
      rw [← hlag, hind, mul_comm _ p] at hmul
      have hker_pos : 0 < Nat.card ψSub.ker := Nat.card_pos
      exact Nat.eq_of_mul_eq_mul_right hker_pos hmul
    have hEj0_discr : (NumberField.discr Ej0).natAbs ∣ (q j) ^ (p - 1) :=
      natAbs_discr_dvd_prime_pow_of_cyclotomic (hq_props j).1 hp
        (hq_props j).2.2.1 (hq_props j).2.2.2.2 Ej0 hEj0_deg
    have hmap_eq : Ej0.map (CSub j).val = Ej j := by
      have hfix : (Ej0.map (CSub j).val).fixingSubgroup = (ψ j).ker := by
        ext σ
        simp only [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_map,
          forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, MonoidHom.mem_ker]
        have hcomm_σ : ∀ x : CSub j, σ (x : CQ) = ((σ.restrictNormal (CSub j)) x : CQ) :=
          fun x ↦ (AlgEquiv.restrictNormal_commutes σ (CSub j) x).symm
        have hψ_eq : ψ j σ = ψSub (σ.restrictNormal (CSub j)) := by
          dsimp only [ψ, ψSub, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
          rw [← IsCyclotomicExtension.Rat.galEquivZMod_restrictNormal_apply
            Q CQ (CSub j) (hdvd_Q j) σ]
        rw [hψ_eq, ← MonoidHom.mem_ker, ← IntermediateField.fixingSubgroup_fixedField ψSub.ker]
        change (∀ x ∈ Ej0, σ (x : CQ) = (x : CQ)) ↔ σ.restrictNormal (CSub j) ∈ Ej0.fixingSubgroup
        rw [IntermediateField.mem_fixingSubgroup_iff]
        refine forall₂_congr fun x _ ↦ ?_
        rw [hcomm_σ ⟨x, x.2⟩]
        exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [← IsGalois.fixedField_fixingSubgroup (Ej0.map (CSub j).val), hfix]
    let eEj : Ej0 ≃ₐ[ℚ] Ej j :=
      (IntermediateField.equivMap Ej0 (CSub j).val).trans (IntermediateField.equivOfEq hmap_eq)
    exact ⟨eEj.toLinearEquiv.finrank_eq.symm.trans hEj0_deg,
      (NumberField.discr_eq_discr_of_algEquiv _ eEj) ▸ hEj0_discr⟩
  let Ψ : (CQ ≃ₐ[ℚ] CQ) →* Multiplicative (Fin m → ZMod p) :=
    { toFun := fun σ ↦ Multiplicative.ofAdd (fun j ↦ Multiplicative.toAdd (ψ j σ))
      map_one' := by simp; rfl
      map_mul' := fun a b ↦ by
        rw [← ofAdd_add]
        congr 1
        ext j
        simp [map_mul, toAdd_mul] }
  have hΨ_ker : Ψ.ker = ⨅ j : Fin m, (ψ j).ker := by
    ext σ
    simp only [MonoidHom.mem_ker, Subgroup.mem_iInf, Ψ, MonoidHom.coe_mk, OneHom.coe_mk,
      ofAdd_eq_one, funext_iff, Pi.zero_apply, toAdd_eq_zero]
  let E : IntermediateField ℚ CQ := IntermediateField.fixedField Ψ.ker
  have hE_eq_iSup : E = ⨆ j : Fin m, Ej j := by
    dsimp only [E, Ej]
    rw [hΨ_ker, Subgroup.fixedField_iInf]
  have hE_eq_univ : E = ⨆ j ∈ (Finset.univ : Finset (Fin m)), Ej j := by
    rw [hE_eq_iSup]
    simp
  have : ∀ j, IsGalois ℚ (Ej j) := hEj_gal
  obtain ⟨hE_deg_univ, hE_discr_univ⟩ := finrank_and_discr_iSup_finset hp q hq_inj
    (fun j ↦ (hq_props j).1) Ej (fun j ↦ (hEj_props j).1) (fun j ↦ (hEj_props j).2) Finset.univ
  have hcard_univ : (Finset.univ : Finset (Fin m)).card = m := Finset.card_fin m
  have hQ_univ : (∏ j ∈ (Finset.univ : Finset (Fin m)), q j) = Q := rfl
  let eE : E ≃ₐ[ℚ] ↥(⨆ j ∈ (Finset.univ : Finset (Fin m)), Ej j) :=
    IntermediateField.equivOfEq hE_eq_univ
  have hE_deg : finrank ℚ E = p ^ m := by
    rw [eE.toLinearEquiv.finrank_eq, hE_deg_univ, hcard_univ]
  have hE_discr : ((NumberField.discr E).natAbs) ^ p ∣ (Q ^ (p - 1)) ^ (p ^ m) := by
    rw [NumberField.discr_eq_discr_of_algEquiv _ eE]
    simpa only [hcard_univ, hQ_univ] using hE_discr_univ
  have hΨ_surj : Function.Surjective Ψ := by
    rw [← MonoidHom.range_eq_top]
    apply Subgroup.eq_top_of_card_eq
    have heq := QuotientGroup.quotientKerEquivRange Ψ
    rw [← Nat.card_congr heq.toEquiv, ← Subgroup.index_eq_card]
    have hmul := Module.finrank_mul_finrank ℚ E CQ
    rw [IntermediateField.finrank_fixedField_eq_card Ψ.ker,
      ← IsGalois.card_aut_eq_finrank (F := ℚ) (E := CQ)] at hmul
    have hlag := Subgroup.card_mul_index Ψ.ker
    rw [← hlag, hE_deg, mul_comm (p ^ m)] at hmul
    have hidx : Ψ.ker.index = p ^ m := Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul.symm
    rw [hidx, Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fun,
      ZMod.card p, Fintype.card_fin]
  let frobVec : {ℓ : ℕ // ℓ ∈ T} → (Fin m → ZMod p) := fun ℓ ↦ by
    have hcop : ℓ.1.Coprime Q :=
      Nat.Coprime.prod_right fun j _ ↦
        (Nat.coprime_primes (hT_prime ℓ.1 ℓ.2) (hq_props j).1).mpr
          ((hq_props j).2.2.2.1 ℓ.1 ℓ.2).ne
    exact fun j ↦
      Multiplicative.toAdd (α j (ZMod.unitsMap (hdvd_Q j) (ZMod.unitOfCoprime ℓ.1 hcop)))
  let W : Submodule (ZMod p) (Fin m → ZMod p) :=
    Submodule.span (ZMod p) (T.attach.image frobVec : Set (Fin m → ZMod p))
  have hW_dim : finrank (ZMod p) W < m := by
    have hle1 : finrank (ZMod p) W ≤ T.attach.card :=
      (finrank_span_finset_le_card (R := ZMod p) (T.attach.image frobVec)).trans
        Finset.card_image_le
    rw [Finset.card_attach] at hle1
    omega
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_pi (R := ZMod p), Fintype.card_fin] at hW_dim
    exact lt_irrefl m hW_dim
  have : Nontrivial ((Fin m → ZMod p) ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hW_ne_top
  have hQmod_pos : 0 < finrank (ZMod p) ((Fin m → ZMod p) ⧸ W) := Module.finrank_pos
  let bQ := Module.finBasis (ZMod p) ((Fin m → ZMod p) ⧸ W)
  let φ : (Fin m → ZMod p) →ₗ[ZMod p] ZMod p := (bQ.coord ⟨0, hQmod_pos⟩).comp W.mkQ
  have hφ_surj : Function.Surjective φ := by
    intro c
    obtain ⟨u₀, hu₀⟩ := Submodule.mkQ_surjective W (bQ ⟨0, hQmod_pos⟩)
    refine ⟨c • u₀, ?_⟩
    simp [φ, hu₀]
  let χ : (CQ ≃ₐ[ℚ] CQ) →* Multiplicative (ZMod p) :=
    φ.toAddMonoidHom.toMultiplicative.comp Ψ
  have hχ_surj : Function.Surjective χ := by
    intro y
    obtain ⟨v, hv⟩ := hφ_surj (Multiplicative.toAdd y)
    obtain ⟨σ, hσ⟩ := hΨ_surj (Multiplicative.ofAdd v)
    refine ⟨σ, ?_⟩
    dsimp only [χ, MonoidHom.comp_apply]
    rw [hσ]
    change Multiplicative.ofAdd (φ v) = y
    rw [hv, ofAdd_toAdd]
  let F₀ : IntermediateField ℚ CQ := IntermediateField.fixedField χ.ker
  have : χ.ker.Normal := hCQ_norm χ.ker
  have : IsGalois ℚ F₀ := IsGalois.of_fixedField_normal_subgroup χ.ker
  have hF₀_deg : finrank ℚ F₀ = p := by
    have hmul := Module.finrank_mul_finrank ℚ F₀ CQ
    rw [IntermediateField.finrank_fixedField_eq_card χ.ker,
      ← IsGalois.card_aut_eq_finrank (F := ℚ) (E := CQ)] at hmul
    have hlag := Subgroup.card_mul_index χ.ker
    have hind : χ.ker.index = p := by
      rw [Subgroup.index_eq_card]
      have heq := QuotientGroup.quotientKerEquivOfSurjective χ hχ_surj
      rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
        ZMod.card p]
    rw [← hlag, hind, mul_comm _ p] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  have hF₀_le_E : F₀ ≤ E := by
    refine IntermediateField.fixedField_le fun σ hσ ↦ ?_
    rw [MonoidHom.mem_ker] at hσ ⊢
    dsimp only [χ, MonoidHom.comp_apply]
    rw [hσ, map_one]
  have hF₀_discr : (NumberField.discr F₀).natAbs ∣ Q ^ (p - 1) := by
    have hdvd1 := natAbs_discr_pow_dvd_of_le F₀ E hF₀_le_E
    rw [hE_deg, hF₀_deg] at hdvd1
    have hdiv_eq : p ^ m / p = p ^ r := by
      dsimp only [m]
      rw [pow_succ', Nat.mul_div_right _ hp.pos]
    rw [hdiv_eq] at hdvd1
    have hdvd2 : ((NumberField.discr F₀).natAbs) ^ (p ^ m) ∣ (Q ^ (p - 1)) ^ (p ^ m) := by
      have hpow_eq : (NumberField.discr F₀).natAbs ^ (p ^ m) =
          ((NumberField.discr F₀).natAbs ^ (p ^ r)) ^ p := by
        dsimp only [m]
        rw [pow_succ, pow_mul]
      rw [hpow_eq]
      exact (pow_dvd_pow_of_dvd hdvd1 p).trans hE_discr
    exact (Nat.pow_dvd_pow_iff (pow_ne_zero m hp.ne_zero)).mp hdvd2
  have hF₀_split_T : ∀ ℓ ∈ T, NumberField.IsTotallySplitPrime F₀ ℓ := by
    intro ℓ hℓT
    have hℓp : ℓ.Prime := hT_prime ℓ hℓT
    have : Fact ℓ.Prime := ⟨hℓp⟩
    have hcop : ℓ.Coprime Q :=
      Nat.Coprime.prod_right fun j _ ↦
        (Nat.coprime_primes hℓp (hq_props j).1).mpr ((hq_props j).2.2.2.1 ℓ hℓT).ne
    rw [NumberField.isTotallySplitPrime_def]
    refine ⟨hℓp, ?_⟩
    have hp_rat_prime : (Ideal.span {(ℓ : 𝓞 ℚ)}).IsPrime := by
      have hp_int : (Ideal.span {(ℓ : ℤ)}).IsPrime :=
        (Ideal.span_singleton_prime (by exact_mod_cast hℓp.ne_zero)).mpr
          (Nat.prime_iff_prime_int.mp hℓp)
      have hspan : Ideal.span {(ℓ : 𝓞 ℚ)} =
          (Ideal.span {(ℓ : ℤ)}).comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) := by
        ext x
        simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
        change (ℓ : 𝓞 ℚ) ∣ x ↔ (ℓ : ℤ) ∣ Rat.ringOfIntegersEquiv x
        rw [← map_natCast Rat.ringOfIntegersEquiv ℓ]
        exact (map_dvd_iff Rat.ringOfIntegersEquiv).symm
      rw [hspan]
      exact Ideal.comap_isPrime _ _
    have hover_eq : ∀ (R : Type) [CommRing R] [Algebra (𝓞 ℚ) R],
        (Ideal.span {(ℓ : 𝓞 ℚ)}).primesOver R = (Ideal.span {(ℓ : ℤ)}).primesOver R := by
      intro R _ _
      ext P
      simp only [Ideal.primesOver, Set.mem_ofPred_eq, and_congr_right_iff]
      intro _
      let e := Rat.ringOfIntegersEquiv
      have hcomp : (algebraMap (𝓞 ℚ) R).comp e.symm.toRingHom = algebraMap ℤ R :=
        Subsingleton.elim _ _
      have hcomp' : (algebraMap ℤ R).comp e.toRingHom = algebraMap (𝓞 ℚ) R := by
        apply RingHom.ext
        intro x
        change (algebraMap ℤ R) (e x) = (algebraMap (𝓞 ℚ) R) x
        have h1 : (algebraMap ℤ R) (e x) = (algebraMap (𝓞 ℚ) R) (e.symm (e x)) :=
          (RingHom.congr_fun hcomp (e x)).symm
        rw [h1, e.symm_apply_apply]
      have hs1 : (Ideal.span {(ℓ : 𝓞 ℚ)}).comap e.symm.toRingHom = Ideal.span {(ℓ : ℤ)} := by
        ext z
        simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
        change (ℓ : 𝓞 ℚ) ∣ e.symm z ↔ (ℓ : ℤ) ∣ z
        rw [← map_natCast e.symm ℓ]
        exact map_dvd_iff e.symm
      have hs2 : (Ideal.span {(ℓ : ℤ)}).comap e.toRingHom = Ideal.span {(ℓ : 𝓞 ℚ)} := by
        ext x
        simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
        change (ℓ : ℤ) ∣ e x ↔ (ℓ : 𝓞 ℚ) ∣ x
        rw [← map_natCast e ℓ]
        exact map_dvd_iff e
      constructor <;> intro ⟨ho⟩ <;> refine ⟨?_⟩
      · rw [← hs1, ho, Ideal.under, Ideal.comap_comap, hcomp]
      · rw [← hs2, ho, Ideal.under, Ideal.comap_comap, hcomp']
    rw [← hover_eq (𝓞 F₀),
      Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le (Ideal.span {(ℓ : 𝓞 ℚ)}) F₀]
    intro P hP
    rw [hover_eq (𝓞 CQ)] at hP
    obtain ⟨hPp, hPover⟩ := hP
    have : P.IsPrime := hPp
    have : P.LiesOver (Ideal.span {(ℓ : ℤ)}) := hPover
    have hpZ_ne : (Ideal.span {(ℓ : ℤ)} : Ideal ℤ) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast hℓp.ne_zero
    have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hpZ_ne P
    have : P.IsMaximal := hPp.isMaximal hP_ne_bot
    rw [IntermediateField.fixingSubgroup_fixedField χ.ker]
    intro σ hσ
    obtain ⟨k_exp, hk_exp⟩ :=
      IsCyclotomicExtension.Rat.mem_zpowers_galEquivZMod_of_mem_stabilizer Q CQ ℓ P hcop hσ
    let σ₀ : CQ ≃ₐ[ℚ] CQ :=
      (IsCyclotomicExtension.Rat.galEquivZMod Q CQ).symm (ZMod.unitOfCoprime ℓ hcop)
    have hσ_pow : σ = σ₀ ^ k_exp := by
      apply (IsCyclotomicExtension.Rat.galEquivZMod Q CQ).injective
      simpa only [σ₀, map_zpow, MulEquiv.apply_symm_apply] using hk_exp.symm
    have hσ₀_ker : σ₀ ∈ χ.ker := by
      rw [MonoidHom.mem_ker]
      have hΨ_σ₀ : Ψ σ₀ = Multiplicative.ofAdd (frobVec ⟨ℓ, hℓT⟩) := by
        change Multiplicative.ofAdd (fun j ↦ Multiplicative.toAdd (ψ j σ₀)) =
          Multiplicative.ofAdd (frobVec ⟨ℓ, hℓT⟩)
        congr 1
        ext j
        dsimp only [ψ, σ₀, frobVec, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        rw [MulEquiv.apply_symm_apply]
      dsimp only [χ, MonoidHom.comp_apply]
      rw [hΨ_σ₀]
      change Multiplicative.ofAdd (φ (frobVec ⟨ℓ, hℓT⟩)) = 1
      have hmemW : frobVec ⟨ℓ, hℓT⟩ ∈ W :=
        Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem frobVec (Finset.mem_attach T ⟨ℓ, hℓT⟩)))
      have hmk0 : W.mkQ (frobVec ⟨ℓ, hℓT⟩) = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
        exact hmemW
      have hφ0 : φ (frobVec ⟨ℓ, hℓT⟩) = 0 := by
        dsimp only [φ, LinearMap.comp_apply]
        rw [hmk0, map_zero]
      rw [hφ0, ofAdd_zero]
    rw [hσ_pow]
    exact Subgroup.zpow_mem _ hσ₀_ker k_exp
  have hQ_odd : Odd Q := by
    have hrec : ∀ s : Finset (Fin m), Odd (∏ j ∈ s, q j) := fun s ↦
      Finset.induction_on s (by simp) fun j s hj ih ↦ by
        rw [Finset.prod_insert hj]
        exact ((hq_props j).1.odd_of_ne_two (hq_props j).2.1).mul ih
    exact hrec Finset.univ
  have hQ_mod4 : Q % 4 ≠ 2 := by
    obtain ⟨t, ht⟩ := hQ_odd
    omega
  have hF₀_split_mod : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≡ 1 [MOD Q] →
      NumberField.IsTotallySplitPrime F₀ ℓ := by
    intro ℓ hℓp hℓmod
    have : Fact ℓ.Prime := ⟨hℓp⟩
    have hCQ_split : NumberField.IsTotallySplitPrime CQ ℓ := by
      rw [NumberField.isTotallySplitPrime_def, IsCyclotomicExtension.Rat.finrank Q CQ,
        TauCeti.NumberField.ncard_primesOver_eq_totient_iff hQ_mod4]
      refine ⟨hℓp, ?_⟩
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ℓ 1 Q).mpr hℓmod
    exact NumberField.IsTotallySplitPrime.of_algebra F₀ CQ hCQ_split
  let ιCQ : CQ →ₐ[ℚ] Ω := IsAlgClosed.lift
  let F : IntermediateField ℚ Ω := F₀.map ιCQ
  let eF : F₀ ≃ₐ[ℚ] F := IntermediateField.equivMap F₀ ιCQ
  have hF_fin : FiniteDimensional ℚ F := LinearEquiv.finiteDimensional eF.toLinearEquiv
  have : NumberField F := ⟨⟩
  have : IsGalois ℚ F := IsGalois.of_algEquiv eF
  have hF_deg : finrank ℚ F = p := eF.toLinearEquiv.finrank_eq.symm.trans hF₀_deg
  have hF_cyc : IsCyclic (F ≃ₐ[ℚ] F) := by
    have hcard_gal : Nat.card (F ≃ₐ[ℚ] F) = p := by
      rw [IsGalois.card_aut_eq_finrank, hF_deg]
    exact isCyclic_of_prime_card hcard_gal
  have hF_discr : (NumberField.discr F).natAbs ∣ Q ^ (p - 1) := by
    rwa [← NumberField.discr_eq_discr_of_algEquiv F₀ eF]
  exact ⟨F, hF_fin, inferInstance, hF_cyc, hF_deg, hF_discr,
    fun ℓ hℓT ↦ (hF₀_split_T ℓ hℓT).of_algEquiv eF,
    fun ℓ hℓp hℓmod ↦ (hF₀_split_mod ℓ hℓp hℓmod).of_algEquiv eF⟩

/-! ### Recursive construction of the cyclic Northcott tower -/

private structure CyclicTowerStage where
  p : ℕ
  Q : ℕ
  D : ℤ
  S : Finset ℕ
  F : IntermediateField ℚ (AlgebraicClosure ℚ)
  hp : p.Prime
  hQ_pos : 1 ≤ Q
  hQ_le : Q ≤ 3 ^ p
  hF_fin : FiniteDimensional ℚ F
  hF_gal : IsGalois ℚ F
  hF_cyc : IsCyclic (F ≃ₐ[ℚ] F)
  hF_deg : finrank ℚ F = p
  hD_eq : (have := hF_fin; have : NumberField F := ⟨⟩; NumberField.discr F = D)
  hD_ne_zero : D ≠ 0
  hD_dvd : D.natAbs ∣ Q ^ (p - 1)
  hF_split_S : ∀ ℓ ∈ S, NumberField.IsTotallySplitPrime F ℓ
  hF_split_mod : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≡ 1 [MOD Q] → NumberField.IsTotallySplitPrime F ℓ
  hS_prime : ∀ ℓ ∈ S, ℓ.Prime
  hS_sum : 1 ≤ ∑ ℓ ∈ S, Real.log (ℓ : ℝ) / ((ℓ : ℝ) + 1)

private def CyclicTowerStageRel (n : ℕ) (hist : Fin n → CyclicTowerStage)
    (st : CyclicTowerStage) : Prop :=
  (∀ k : Fin n, (hist k).p < st.p) ∧
  (∀ k : Fin n, ∀ ℓ ∈ st.S, ∀ m ∈ (hist k).S, m < ℓ) ∧
  (∀ k : Fin n, ∀ ℓ ∈ st.S, ℓ ≡ 1 [MOD (hist k).Q]) ∧
  (∀ k : Fin n, ∀ ℓ ∈ (hist k).S, NumberField.IsTotallySplitPrime st.F ℓ) ∧
  (∀ k : Fin n, IsCoprime (hist k).D st.D)

private lemma exists_nextTowerStage (n : ℕ) (hist : Fin n → CyclicTowerStage) :
    ∃ st : CyclicTowerStage, CyclicTowerStageRel n hist st := by
  classical
  let Qprev : ℕ := ∏ k : Fin n, (hist k).Q
  have hQprev_pos : 1 ≤ Qprev := Finset.one_le_prod fun k _ ↦ (hist k).hQ_pos
  let Sprev : Finset ℕ := Finset.univ.biUnion fun k : Fin n ↦ (hist k).S
  let Mprev : ℕ := Sprev.sup id
  obtain ⟨Sn, hSn_prime, hSn_gt, hSn_mod, hSn_sum⟩ :=
    exists_finset_primesCongrOne_sum_ge Qprev Mprev hQprev_pos
  let Tn : Finset ℕ := Sn ∪ Sprev
  have hTn_prime : ∀ ℓ ∈ Tn, ℓ.Prime := by
    intro ℓ hℓ
    rcases Finset.mem_union.mp hℓ with h1 | h2
    · exact hSn_prime ℓ h1
    · obtain ⟨k, _, hkS⟩ := Finset.mem_biUnion.mp h2
      exact (hist k).hS_prime ℓ hkS
  let rn : ℕ := Tn.card
  let Bn : ℕ := max (Tn.sup id)
    (max (Finset.univ.sup fun k : Fin n ↦ (hist k).p)
      (Finset.univ.sup fun k : Fin n ↦ (hist k).Q ^ ((hist k).p - 1)))
  obtain ⟨pn, qn, hpn, hpn_ne2, hpn_gt, hqn_inj, hqn_props, hqn_prod⟩ :=
    exists_prime_and_primes_mod_one_prod_le (rn + 1) Bn (Nat.succ_pos rn)
  have hqn_for_T : ∀ j : Fin (rn + 1),
      (qn j).Prime ∧ qn j ≠ 2 ∧ pn < qn j ∧ (∀ ℓ ∈ Tn, ℓ < qn j) ∧ pn ∣ qn j - 1 := by
    intro j
    obtain ⟨hq1, hq2, hq_max, hq_dvd⟩ := hqn_props j
    refine ⟨hq1, hq2, (le_max_right Bn pn).trans_lt hq_max, fun ℓ hℓ ↦ ?_, hq_dvd⟩
    have hℓ_le : ℓ ≤ Tn.sup id := Finset.le_sup (f := id) hℓ
    exact (hℓ_le.trans (le_max_left _ _)).trans_lt ((le_max_left Bn pn).trans_lt hq_max)
  obtain ⟨Fn, hFn_fin, hFn_gal, hFn_cyc, hFn_deg, hFn_discr, hFn_split_T, hFn_split_mod⟩ :=
    exists_cyclic_subfield_splitting_finset hpn Tn hTn_prime le_rfl qn hqn_inj hqn_for_T
  let Qn : ℕ := ∏ j : Fin (rn + 1), qn j
  have hQn_pos : 1 ≤ Qn := Finset.one_le_prod fun j _ ↦ (hqn_props j).1.one_lt.le
  let _ : NumberField Fn := ⟨⟩
  let st : CyclicTowerStage :=
    { p := pn
      Q := Qn
      D := NumberField.discr Fn
      S := Sn
      F := Fn
      hp := hpn
      hQ_pos := hQn_pos
      hQ_le := hqn_prod
      hF_fin := hFn_fin
      hF_gal := hFn_gal
      hF_cyc := hFn_cyc
      hF_deg := hFn_deg
      hD_eq := rfl
      hD_ne_zero := NumberField.discr_ne_zero Fn
      hD_dvd := hFn_discr
      hF_split_S := fun ℓ hℓ ↦ hFn_split_T ℓ (Finset.mem_union_left _ hℓ)
      hF_split_mod := hFn_split_mod
      hS_prime := hSn_prime
      hS_sum := hSn_sum }
  refine ⟨st, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hk_le : (hist k).p ≤ Finset.univ.sup fun j : Fin n ↦ (hist j).p :=
      Finset.le_sup (f := fun j : Fin n ↦ (hist j).p) (Finset.mem_univ k)
    exact (hk_le.trans ((le_max_left _ _).trans (le_max_right _ _))).trans_lt hpn_gt
  · intro k ℓ hℓ m hm
    have hm_Sprev : m ∈ Sprev := Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hm⟩
    exact (Finset.le_sup (f := id) hm_Sprev).trans_lt (hSn_gt ℓ hℓ)
  · intro k ℓ hℓ
    exact Nat.ModEq.of_dvd
      (Finset.dvd_prod_of_mem (fun j : Fin n ↦ (hist j).Q) (Finset.mem_univ k))
      (hSn_mod ℓ hℓ)
  · intro k ℓ hℓ
    exact hFn_split_T ℓ
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hℓ⟩))
  · intro k
    change IsCoprime (hist k).D (NumberField.discr Fn)
    rw [Int.isCoprime_iff_nat_coprime]
    have hdk_pos : 0 < (hist k).D.natAbs :=
      Int.natAbs_pos.mpr (hist k).hD_ne_zero
    have hdk_le : (hist k).D.natAbs ≤ (hist k).Q ^ ((hist k).p - 1) :=
      Nat.le_of_dvd (pow_pos (hist k).hQ_pos _) (hist k).hD_dvd
    have hQ_le_sup : (hist k).Q ^ ((hist k).p - 1) ≤
        Finset.univ.sup fun j : Fin n ↦ (hist j).Q ^ ((hist j).p - 1) :=
      Finset.le_sup (f := fun j : Fin n ↦ (hist j).Q ^ ((hist j).p - 1)) (Finset.mem_univ k)
    have hdk_le_Bn : (hist k).D.natAbs ≤ Bn :=
      hdk_le.trans (hQ_le_sup.trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hcop_Q : ((hist k).D.natAbs).Coprime (Qn ^ (pn - 1)) := by
      refine Nat.Coprime.pow_right _ (Nat.Coprime.prod_right fun j _ ↦ ?_)
      rw [Nat.coprime_comm, (hqn_for_T j).1.coprime_iff_not_dvd]
      intro hdvd
      have hle := Nat.le_of_dvd hdk_pos hdvd
      have hgt : Bn < qn j := (le_max_left Bn pn).trans_lt (hqn_props j).2.2.1
      omega
    exact hcop_Q.coprime_dvd_right hFn_discr

private noncomputable def nextTowerStage (n : ℕ) (hist : Fin n → CyclicTowerStage) :
    CyclicTowerStage :=
  Classical.choose (exists_nextTowerStage n hist)

private noncomputable def towerHistory : (n : ℕ) → (Fin n → CyclicTowerStage)
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (towerHistory n) (nextTowerStage n (towerHistory n))

private noncomputable def towerStage (i : ℕ) : CyclicTowerStage :=
  nextTowerStage i (towerHistory i)

private lemma towerHistory_apply {n i : ℕ} (hi : i < n) :
    towerHistory n ⟨i, hi⟩ = towerStage i := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hcast : (⟨i, hi⟩ : Fin (m + 1)) = Fin.castSucc ⟨i, hlt⟩ := rfl
      rw [towerHistory, hcast, Fin.snoc_castSucc, ih hlt]
    · have hlast : (⟨i, hi⟩ : Fin (i + 1)) = Fin.last i := rfl
      rw [towerHistory, hlast, Fin.snoc_last, towerStage]

private lemma towerStage_rel_prev {i k : ℕ} (hk : k < i) :
    ((towerStage k).p < (towerStage i).p) ∧
    (∀ ℓ ∈ (towerStage i).S, ∀ m ∈ (towerStage k).S, m < ℓ) ∧
    (∀ ℓ ∈ (towerStage i).S, ℓ ≡ 1 [MOD (towerStage k).Q]) ∧
    (∀ ℓ ∈ (towerStage k).S, NumberField.IsTotallySplitPrime (towerStage i).F ℓ) ∧
    IsCoprime (towerStage k).D (towerStage i).D := by
  have hrel : CyclicTowerStageRel i (towerHistory i) (towerStage i) :=
    Classical.choose_spec (exists_nextTowerStage i (towerHistory i))
  obtain ⟨h1, h2, h3, h4, h5⟩ := hrel
  have hhist : towerHistory i ⟨k, hk⟩ = towerStage k := towerHistory_apply hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hhist] using h1 ⟨k, hk⟩
  · simpa only [hhist] using h2 ⟨k, hk⟩
  · simpa only [hhist] using h3 ⟨k, hk⟩
  · simpa only [hhist] using h4 ⟨k, hk⟩
  · simpa only [hhist] using h5 ⟨k, hk⟩

/-! ### Public sequence and main existence theorem -/

/-- Sequence of strictly increasing primes `(p_i)_{i ∈ ℕ}` serving as the degrees of the cyclic
number fields `cyclicTowerField i` in the Checcoli–Fehm Northcott tower. -/
noncomputable def cyclicTowerPrime (i : ℕ) : ℕ :=
  (towerStage i).p

/-- Sequence of cyclic prime-degree Galois extensions `(F_i)_{i ∈ ℕ}` of `ℚ` inside
`AlgebraicClosure ℚ` whose compositum `⨆ i, cyclicTowerField i` has the Northcott property while
satisfying `|discr (F_i)| ^ (1 / p_i ^ 2) ≤ 3` and pairwise discriminant coprimality. -/
noncomputable def cyclicTowerField (i : ℕ) : IntermediateField ℚ (AlgebraicClosure ℚ) :=
  (towerStage i).F

instance instFiniteDimensionalCyclicTowerField (i : ℕ) :
    FiniteDimensional ℚ (cyclicTowerField i) :=
  (towerStage i).hF_fin

instance instNumberFieldCyclicTowerField (i : ℕ) : NumberField (cyclicTowerField i) :=
  ⟨⟩

instance instIsGaloisCyclicTowerField (i : ℕ) : IsGalois ℚ (cyclicTowerField i) :=
  (towerStage i).hF_gal

instance instIsCyclicGalCyclicTowerField (i : ℕ) :
    IsCyclic ((cyclicTowerField i) ≃ₐ[ℚ] (cyclicTowerField i)) :=
  (towerStage i).hF_cyc

/-- The prime sequence `cyclicTowerPrime` is strictly monotone. -/
theorem strictMono_cyclicTowerPrime : StrictMono cyclicTowerPrime :=
  fun _ _ hk ↦ (towerStage_rel_prev hk).1

/-- Every term `cyclicTowerPrime i` is a rational prime. -/
theorem prime_cyclicTowerPrime (i : ℕ) : (cyclicTowerPrime i).Prime :=
  (towerStage i).hp

/-- Each field `cyclicTowerField i` has degree `cyclicTowerPrime i` over `ℚ`. -/
theorem finrank_cyclicTowerField (i : ℕ) :
    finrank ℚ (cyclicTowerField i) = cyclicTowerPrime i :=
  (towerStage i).hF_deg

/-- The discriminants of `cyclicTowerField i` (`i ∈ ℕ`) are pairwise coprime. -/
theorem pairwise_isCoprime_discr_cyclicTowerField :
    Pairwise (fun i j ↦
      IsCoprime (NumberField.discr (cyclicTowerField i))
        (NumberField.discr (cyclicTowerField j))) := by
  intro i j hij
  have hDi : NumberField.discr (cyclicTowerField i) = (towerStage i).D := (towerStage i).hD_eq
  have hDj : NumberField.discr (cyclicTowerField j) = (towerStage j).D := (towerStage j).hD_eq
  rw [hDi, hDj]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (towerStage_rel_prev hlt).2.2.2.2
  · exact (hij rfl).elim
  · exact (towerStage_rel_prev hgt).2.2.2.2.symm

/-- Every field `cyclicTowerField i` satisfies the root-discriminant bound
`|(discr (cyclicTowerField i) : ℝ)| ^ (1 / (cyclicTowerPrime i : ℝ) ^ 2) ≤ 3`. -/
theorem abs_discr_rpow_le_three_cyclicTowerField (i : ℕ) :
    |(NumberField.discr (cyclicTowerField i) : ℝ)| ^
      (1 / ((cyclicTowerPrime i : ℝ) ^ 2)) ≤ 3 := by
  let p := cyclicTowerPrime i
  have hp : p.Prime := prime_cyclicTowerPrime i
  have hDi : NumberField.discr (cyclicTowerField i) = (towerStage i).D := (towerStage i).hD_eq
  have hdvd : (NumberField.discr (cyclicTowerField i)).natAbs ∣
      (towerStage i).Q ^ (p - 1) := hDi ▸ (towerStage i).hD_dvd
  have hQ_pos : 0 < (towerStage i).Q ^ (p - 1) := pow_pos (towerStage i).hQ_pos _
  have hle_Q : (NumberField.discr (cyclicTowerField i)).natAbs ≤
      (towerStage i).Q ^ (p - 1) := Nat.le_of_dvd hQ_pos hdvd
  have hle_3 : (NumberField.discr (cyclicTowerField i)).natAbs ≤ 3 ^ (p ^ 2) := by
    calc (NumberField.discr (cyclicTowerField i)).natAbs
        ≤ (towerStage i).Q ^ (p - 1) := hle_Q
      _ ≤ (3 ^ p) ^ (p - 1) := Nat.pow_le_pow_left (towerStage i).hQ_le (p - 1)
      _ = 3 ^ (p * (p - 1)) := (pow_mul 3 p (p - 1)).symm
      _ ≤ 3 ^ (p ^ 2) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          rw [sq]
          exact Nat.mul_le_mul_left p (Nat.sub_le p 1)
  have habs_eq : |(NumberField.discr (cyclicTowerField i) : ℝ)| =
      ((NumberField.discr (cyclicTowerField i)).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs_le : |(NumberField.discr (cyclicTowerField i) : ℝ)| ≤ (3 : ℝ) ^ ((p : ℝ) ^ 2) := by
    rw [habs_eq, ← Nat.cast_pow (p : ℕ) 2, Real.rpow_natCast]
    exact_mod_cast hle_3
  have hp2_pos : 0 < (p : ℝ) ^ 2 := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  calc |(NumberField.discr (cyclicTowerField i) : ℝ)| ^ (1 / ((p : ℝ) ^ 2))
      ≤ ((3 : ℝ) ^ ((p : ℝ) ^ 2)) ^ (1 / ((p : ℝ) ^ 2)) :=
        Real.rpow_le_rpow (abs_nonneg _) habs_le (by positivity)
    _ = (3 : ℝ) ^ (((p : ℝ) ^ 2) * (1 / ((p : ℝ) ^ 2))) :=
        (Real.rpow_mul (by norm_num) _ _).symm
    _ = 3 := by rw [mul_one_div_cancel hp2_pos.ne', Real.rpow_one]

/-- The compositum `⨆ i, cyclicTowerField i` satisfies the Northcott property for the absolute
logarithmic Weil height `NumberField.absLogHeight₁`. -/
theorem northcott_iSup_cyclicTowerField :
    Northcott (NumberField.absLogHeight₁ (K := ↥(⨆ i, cyclicTowerField i))) := by
  classical
  let S : Set ℕ := ⋃ n : ℕ, ((towerStage n).S : Set ℕ)
  have hS_prime : ∀ ℓ ∈ S, ℓ.Prime := by
    rintro ℓ ⟨_, ⟨n, rfl⟩, hℓ⟩
    exact (towerStage n).hS_prime ℓ hℓ
  have hS_split : ∀ ℓ ∈ S, ∀ i : ℕ,
      NumberField.IsTotallySplitPrime (cyclicTowerField i) ℓ := by
    rintro ℓ ⟨_, ⟨n, rfl⟩, hℓ⟩ i
    rcases lt_trichotomy i n with hin | rfl | hni
    · exact (towerStage i).hF_split_mod ℓ ((towerStage n).hS_prime ℓ hℓ)
        ((towerStage_rel_prev hin).2.2.1 ℓ hℓ)
    · exact (towerStage i).hF_split_S ℓ hℓ
    · exact (towerStage_rel_prev hni).2.2.2.1 ℓ hℓ
  have hS_div : ¬ Summable (fun ℓ : S ↦ Real.log (ℓ.1 : ℝ) / ((ℓ.1 : ℝ) + 1)) := by
    intro hsum
    let K : ℕ := ⌈∑' ℓ : S, Real.log (ℓ.1 : ℝ) / ((ℓ.1 : ℝ) + 1)⌉₊ + 1
    let U : Finset ℕ := (Finset.range K).biUnion fun n ↦ (towerStage n).S
    have hdisj : ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun n ↦ (towerStage n).S) := by
      intro a _ b _ hab
      change Disjoint (towerStage a).S (towerStage b).S
      rw [Finset.disjoint_left]
      intro ℓ hℓa hℓb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact (lt_irrefl ℓ ((towerStage_rel_prev hlt).2.1 ℓ hℓb ℓ hℓa)).elim
      · exact (hab rfl).elim
      · exact (lt_irrefl ℓ ((towerStage_rel_prev hgt).2.1 ℓ hℓa ℓ hℓb)).elim
    have hU_ge : (K : ℝ) ≤ ∑ ℓ ∈ U, Real.log (ℓ : ℝ) / ((ℓ : ℝ) + 1) := by
      rw [Finset.sum_biUnion hdisj]
      calc (K : ℝ) = ∑ _n ∈ Finset.range K, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ Finset.range K, ∑ ℓ ∈ (towerStage n).S,
              Real.log (ℓ : ℝ) / ((ℓ : ℝ) + 1) :=
            Finset.sum_le_sum fun n _ ↦ (towerStage n).hS_sum
    let liftU : {ℓ : ℕ // ℓ ∈ U} → S := fun ℓ ↦ by
      refine ⟨ℓ.1, ?_⟩
      obtain ⟨n, _, hnS⟩ := Finset.mem_biUnion.mp ℓ.2
      exact Set.mem_iUnion.mpr ⟨n, hnS⟩
    have hliftU_inj : Function.Injective liftU :=
      fun x₁ x₂ hEq ↦ Subtype.ext (congrArg (Subtype.val : S → ℕ) hEq)
    let U' : Finset S := U.attach.map ⟨liftU, hliftU_inj⟩
    have hsum_le : ∑ x ∈ U', Real.log (x.1 : ℝ) / ((x.1 : ℝ) + 1) ≤
        ∑' ℓ : S, Real.log (ℓ.1 : ℝ) / ((ℓ.1 : ℝ) + 1) := by
      refine hsum.sum_le_tsum U' fun x _ ↦ ?_
      have hx_p : x.1.Prime := hS_prime x.1 x.2
      have hlog : 0 ≤ Real.log (x.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hx_p.one_lt.le)
      positivity
    have hsum_eq : ∑ x ∈ U', Real.log (x.1 : ℝ) / ((x.1 : ℝ) + 1) =
        ∑ ℓ ∈ U, Real.log (ℓ : ℝ) / ((ℓ : ℝ) + 1) := by
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, liftU]
      exact Finset.sum_attach U (fun ℓ ↦ Real.log (ℓ : ℝ) / ((ℓ : ℝ) + 1))
    have hK_gt : ∑' ℓ : S, Real.log (ℓ.1 : ℝ) / ((ℓ.1 : ℝ) + 1) < (K : ℝ) := by
      dsimp only [K]
      push_cast
      linarith [Nat.le_ceil (∑' ℓ : S, Real.log (ℓ.1 : ℝ) / ((ℓ.1 : ℝ) + 1))]
    linarith
  exact NumberField.northcott_absLogHeight₁_iSup_of_not_summable_totallySplit
    cyclicTowerField S hS_prime hS_split hS_div

/-- The compositum `⨆ i, cyclicTowerField i` is Galois over `ℚ`. -/
instance instIsGaloisISupCyclicTowerField :
    IsGalois ℚ ↥(⨆ i, cyclicTowerField i) := by
  have : ∀ i, Normal ℚ (cyclicTowerField i) := fun i ↦ IsGalois.to_normal
  exact IsGalois.mk

/-- The compositum `⨆ i, cyclicTowerField i` is infinite-dimensional over `ℚ`. -/
theorem not_finiteDimensional_iSup_cyclicTowerField :
    ¬ FiniteDimensional ℚ ↥(⨆ i, cyclicTowerField i) := by
  intro hfin
  let L := ⨆ i, cyclicTowerField i
  let d : ℕ := finrank ℚ L
  have hle_L : cyclicTowerField (d + 1) ≤ L := le_iSup cyclicTowerField (d + 1)
  let F' : IntermediateField ℚ L := (cyclicTowerField (d + 1)).restrict hle_L
  let eF' : cyclicTowerField (d + 1) ≃ₐ[ℚ] F' := IntermediateField.restrictAlgEquiv hle_L
  have hmul : finrank ℚ F' * finrank F' L = d := Module.finrank_mul_finrank ℚ F' L
  have hpos : 0 < finrank F' L := Module.finrank_pos
  have hd_ge : finrank ℚ (cyclicTowerField (d + 1)) ≤ d := by
    rw [eF'.toLinearEquiv.finrank_eq, ← hmul]
    exact Nat.le_mul_of_pos_right _ hpos
  rw [finrank_cyclicTowerField] at hd_ge
  have hp_ge : d + 1 ≤ cyclicTowerPrime (d + 1) := strictMono_cyclicTowerPrime.id_le (d + 1)
  omega

/-- **Existence of the Checcoli–Fehm cyclic prime-degree Northcott tower.**
There exist a strictly increasing sequence of primes `p : ℕ → ℕ` and a sequence of intermediate
fields `F_seq : ℕ → IntermediateField ℚ (AlgebraicClosure ℚ)` such that each `F_seq i / ℚ` is a
cyclic Galois number field of degree `p i`, the discriminants `discr (F_seq i)` are pairwise
coprime with `|(discr (F_seq i) : ℝ)| ^ (1 / (p i : ℝ) ^ 2) ≤ 3`, and the infinite Galois
compositum `⨆ i, F_seq i` has the Northcott property for `NumberField.absLogHeight₁`. -/
theorem exists_cyclic_prime_degree_northcott_tower :
    ∃ (p : ℕ → ℕ) (F_seq : ℕ → IntermediateField ℚ (AlgebraicClosure ℚ))
      (_ : ∀ i, NumberField (F_seq i)),
      StrictMono p ∧
      (∀ i, (p i).Prime) ∧
      (∀ i, FiniteDimensional ℚ (F_seq i) ∧ IsGalois ℚ (F_seq i) ∧
        IsCyclic ((F_seq i) ≃ₐ[ℚ] (F_seq i)) ∧ finrank ℚ (F_seq i) = p i) ∧
      Pairwise (fun i j ↦
        IsCoprime (NumberField.discr (F_seq i)) (NumberField.discr (F_seq j))) ∧
      (∀ i, |(NumberField.discr (F_seq i) : ℝ)| ^ (1 / ((p i : ℝ) ^ 2)) ≤ 3) ∧
      Northcott (NumberField.absLogHeight₁ (K := ↥(⨆ i, F_seq i))) :=
  ⟨cyclicTowerPrime, cyclicTowerField, instNumberFieldCyclicTowerField,
    strictMono_cyclicTowerPrime, prime_cyclicTowerPrime,
    fun i ↦ ⟨inferInstance, inferInstance, inferInstance, finrank_cyclicTowerField i⟩,
    pairwise_isCoprime_discr_cyclicTowerField,
    abs_discr_rpow_le_three_cyclicTowerField,
    northcott_iSup_cyclicTowerField⟩

end Papers.arxiv_2401_03730
