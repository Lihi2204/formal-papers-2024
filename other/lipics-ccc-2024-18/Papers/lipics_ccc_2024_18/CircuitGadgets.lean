module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, Symmetry, Smoothing: I", lipics-ccc-2024-18, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2024.18. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2024_18.Defs
public import PaperLib.Computability.Circuit.ReadOnceCoin
public import PaperLib.Computability.Circuit.DepthReduction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Small-Bias Modular Construction, Binomial Tail, ROBP, and AC⁰ Gadgets

This module provides four self-contained constructions for Derksen, Ivanov, Lee, and Viola
(LIPIcs CCC 2024): Claim 35 (`exists_mod_symmetric_smallBias_lower_bound`), the binomial tail
lower bound (`binomial_tail_lower_bound`), the width-`(B+1)(m+1)` ROBP gadget for
`blockThresholdOfThresholds`, and the constant-depth `AC⁰` circuit and Chebyshev amplification
gadgets (`exists_dnf_circuit`, `exists_ac0_circuit_blockThresholdOfThresholds`,
`blockThresholdOfThresholds_chebyshev`), all proved under standard Lean axioms.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean
open Finset PaperLib.BooleanCircuit PaperLib.BooleanFunction
open scoped BigOperators ENNReal

private lemma hammingWeight_eq {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (univ.filter fun i : Fin n ↦ x i = true).card := rfl

private lemma expect_eq {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma prob_eq_expect {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] : prob D P = expect D (fun x ↦ if P x then 1 else 0) := rfl

private lemma prob_eq {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] :
    prob D P = ∑ x : Fin n → Bool, (D x).toReal * if P x then 1 else 0 := rfl

/-! ### 1. Claim 35: Symmetric Exponentially Small-Bias Modular Construction -/

private noncomputable def rootU (m' : ℕ) (k : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / (m' : ℂ))

private lemma cos_le_exp_neg_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  have hsin : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), t * Real.cos t ≤ Real.sin t := by
    let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
    have hd : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := fun t ↦ by
      have heq : g = Real.sin - id * Real.cos := rfl
      rw [heq]
      convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)) using 1
      simp only [id_eq]; ring
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) (Real.pi / 2))
      (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hd t).deriv]; rw [interior_Icc] at ht
        exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2]))
    intro t ht
    have h0 := hm ⟨le_rfl, by positivity⟩ ht ht.1
    dsimp only [g] at h0; simp only [Real.sin_zero, zero_mul, sub_zero] at h0; linarith
  let h : ℝ → ℝ := fun t ↦ Real.cos t * Real.exp (t ^ 2 / 2)
  have hd : ∀ t : ℝ, HasDerivAt h ((t * Real.cos t - Real.sin t) * Real.exp (t ^ 2 / 2)) t :=
    fun t ↦ by
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      convert (Real.hasDerivAt_cos t).mul h2.exp using 1; ring
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) (Real.pi / 2))
    (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hd t).deriv]; rw [interior_Icc] at ht
      exact mul_nonpos_of_nonpos_of_nonneg
        (by linarith [hsin t ⟨ht.1.le, ht.2.le⟩]) (Real.exp_pos _).le
  have hh := ha ⟨le_rfl, by positivity⟩ ⟨hx0, hx1⟩ hx0
  dsimp only [h] at hh
  simp only [Real.cos_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at hh
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact hh

private lemma rootU_indicator_sum {m' : ℕ} (hm' : 0 < m') (a r : ℕ) (hr : r < m') :
    ∑ j ∈ range m', rootU m' ((j : ℂ) * ((a : ℂ) - (r : ℂ))) =
      if a % m' = r then (m' : ℂ) else 0 := by
  let z : ℂ := rootU m' ((a : ℂ) - (r : ℂ))
  have hterm : ∀ j : ℕ, rootU m' ((j : ℂ) * ((a : ℂ) - (r : ℂ))) = z ^ j := fun j ↦ by
    dsimp only [rootU, z]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm]
  have hm'_ne : (m' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm'.ne'
  split_ifs with hmod
  · have hdivZ : (a : ℤ) - (r : ℤ) = (m' : ℤ) * (a / m' : ℕ) := by
      have := Nat.div_add_mod a m'; omega
    have hdivC : (a : ℂ) - (r : ℂ) = (m' : ℂ) * ((a / m' : ℕ) : ℂ) := by
      have h := congrArg (Int.cast (R := ℂ)) hdivZ; push_cast at h; exact h
    have hz : z = 1 := by
      dsimp only [z, rootU]
      rw [show 2 * Real.pi * Complex.I * ((a : ℂ) - (r : ℂ)) / (m' : ℂ) =
          (((a / m' : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            rw [hdivC, Int.cast_natCast]; field_simp [hm'_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [hz]
  · have hzne : z ≠ 1 := fun hz1 ↦ by
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : ((a : ℂ) - (r : ℂ)) / (m' : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi <| by
        calc _ = 2 * Real.pi * Complex.I * ((a : ℂ) - (r : ℂ)) / (m' : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = _ := by ring
      have h2 : ((a : ℤ) : ℂ) - ((r : ℤ) : ℂ) = (k : ℂ) * ((m' : ℤ) : ℂ) := by
        simpa using (div_eq_iff hm'_ne).mp h1
      have h3 : (a : ℤ) - (r : ℤ) = k * (m' : ℤ) := by exact_mod_cast h2
      have h4 : (a : ℤ) % (m' : ℤ) = (r : ℤ) % (m' : ℤ) := by
        rw [show (a : ℤ) = (r : ℤ) + k * (m' : ℤ) by omega, Int.add_mul_emod_self_right]
      have : a % m' = r % m' := by exact_mod_cast h4
      rw [Nat.mod_eq_of_lt hr] at this; exact hmod this
    rw [geom_sum_eq hzne]
    have hzpow : z ^ m' = 1 := by
      dsimp only [z, rootU]; rw [← Complex.exp_nat_mul]
      rw [show (m' : ℂ) * (2 * Real.pi * Complex.I * ((a : ℂ) - (r : ℂ)) / (m' : ℂ)) =
          (((a : ℤ) - (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            field_simp [hm'_ne]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp [hzpow]

private lemma sum_chi_filter_mod {n m' r : ℕ} (hm' : 0 < m') (hr : r < m') (S : Finset (Fin n)) :
    ((((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → Bool, if hammingWeight x % m' = r then chi ℝ S x else 0 : ℝ) : ℂ) =
      (m' : ℂ)⁻¹ * ∑ j ∈ range m',
        rootU m' (-((j : ℂ) * (r : ℂ))) *
          ((1 - rootU m' (j : ℂ)) / 2) ^ S.card *
          ((1 + rootU m' (j : ℂ)) / 2) ^ (n - S.card) := by
  have hm'_ne : (m' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm'.ne'
  have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hgen : ∀ w : ℂ, ∑ x : Fin n → Bool, (chi ℝ S x : ℂ) * w ^ hammingWeight x =
      (1 - w) ^ S.card * (1 + w) ^ (n - S.card) := fun w ↦ by
    let g : Fin n → Bool → ℂ := fun i b ↦ if b = true then (if i ∈ S then -w else w) else 1
    have hp : ∀ x : Fin n → Bool,
        ∏ i : Fin n, g i (x i) = (chi ℝ S x : ℂ) * w ^ hammingWeight x := fun x ↦ by
      rw [chi_eq_prod_signVal, Complex.ofReal_prod]
      have hw : w ^ hammingWeight x = ∏ i : Fin n, if x i = true then w else 1 := by
        rw [hammingWeight_eq, ← Finset.prod_filter, Finset.prod_const]
      have hc : (∏ i ∈ S, (signVal (x i) : ℂ)) =
          ∏ i : Fin n, if i ∈ S then (signVal (x i) : ℂ) else 1 := by
        rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl
      rw [hw, hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases x i <;> by_cases hi : i ∈ S <;> simp [g, hi, signVal]
    simp_rw [← hp, ← Fintype.prod_sum]
    have hsi : ∀ i : Fin n, ∑ b : Bool, g i b = if i ∈ S then 1 - w else 1 + w := fun i ↦ by
      rw [Fintype.sum_bool]; by_cases hi : i ∈ S <;> simp [g, hi, sub_eq_add_neg, add_comm]
    simp_rw [hsi, ← Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin n ↦ i ∈ S)]
    have h1 : (∏ i ∈ univ.filter (· ∈ S), if i ∈ S then 1 - w else 1 + w) = (1 - w) ^ S.card := by
      rw [Finset.prod_congr rfl (fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2),
        Finset.prod_const]; simp
    have h2 : (∏ i ∈ univ.filter (· ∉ S), if i ∈ S then 1 - w else 1 + w) =
        (1 + w) ^ (n - S.card) := by
      rw [Finset.prod_congr rfl (fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2),
        Finset.prod_const]
      congr 1
      have hcard := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (· ∈ S)
      have hS : (univ.filter (· ∈ S)).card = S.card := by simp
      simp only [Finset.card_univ, Fintype.card_fin, hS] at hcard; omega
    rw [h1, h2]
  have hstep1 : ∀ x : Fin n → Bool,
      (if hammingWeight x % m' = r then (chi ℝ S x : ℂ) else 0) =
        (m' : ℂ)⁻¹ * ∑ j ∈ range m', rootU m' (-((j : ℂ) * (r : ℂ))) *
          ((chi ℝ S x : ℂ) * (rootU m' (j : ℂ)) ^ hammingWeight x) := fun x ↦ by
    have hrew : ∀ j : ℕ, rootU m' (-((j : ℂ) * (r : ℂ))) *
        ((chi ℝ S x : ℂ) * (rootU m' (j : ℂ)) ^ hammingWeight x) =
        (chi ℝ S x : ℂ) * rootU m' ((j : ℂ) * ((hammingWeight x : ℂ) - (r : ℂ))) := fun j ↦ by
      dsimp only [rootU]; rw [← Complex.exp_nat_mul]
      calc _ = (chi ℝ S x : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * -((j : ℂ) * (r : ℂ)) / (m' : ℂ)) *
             Complex.exp ((hammingWeight x : ℂ) *
               (2 * Real.pi * Complex.I * (j : ℂ) / (m' : ℂ)))) := by ring
        _ = (chi ℝ S x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * -((j : ℂ) * (r : ℂ)) / (m' : ℂ) +
              (hammingWeight x : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (m' : ℂ))) := by
            rw [← Complex.exp_add]
        _ = _ := by congr 2; ring
    simp_rw [hrew, ← Finset.mul_sum, rootU_indicator_sum hm' (hammingWeight x) r hr]
    split_ifs
    · rw [mul_comm _ (m' : ℂ), inv_mul_cancel_left₀ hm'_ne]
    · simp
  have hite : (∑ x : Fin n → Bool, (if hammingWeight x % m' = r then chi ℝ S x else 0 : ℝ) : ℂ) =
      ∑ x : Fin n → Bool, if hammingWeight x % m' = r then (chi ℝ S x : ℂ) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  push_cast; rw [hite]
  simp_rw [hstep1, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum : ∀ j ∈ range m',
      ∑ x : Fin n → Bool, rootU m' (-((j : ℂ) * (r : ℂ))) *
        ((chi ℝ S x : ℂ) * (rootU m' (j : ℂ)) ^ hammingWeight x) =
      rootU m' (-((j : ℂ) * (r : ℂ))) *
        ((1 - rootU m' (j : ℂ)) ^ S.card * (1 + rootU m' (j : ℂ)) ^ (n - S.card)) :=
    fun j _ ↦ by rw [← Finset.mul_sum, hgen]
  rw [Finset.sum_congr rfl hsum, ← mul_assoc, mul_comm (((2 : ℂ) ^ n)⁻¹), mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow2 : (2 : ℂ) ^ n = (2 : ℂ) ^ S.card * (2 : ℂ) ^ (n - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hS_le]
  rw [div_pow, div_pow, hpow2]; field_simp

private lemma norm_one_pm_rootU {m' j : ℕ} :
    ‖(1 + rootU m' (j : ℂ)) / 2‖ = |Real.cos (Real.pi * (j : ℝ) / (m' : ℝ))| ∧
    ‖(1 - rootU m' (j : ℂ)) / 2‖ = |Real.sin (Real.pi * (j : ℝ) / (m' : ℝ))| := by
  set θ : ℝ := Real.pi * (j : ℝ) / (m' : ℝ)
  have harg : rootU m' (j : ℂ) = Complex.exp (2 * (θ : ℂ) * Complex.I) := by
    dsimp only [rootU, θ]; congr 1; push_cast; ring
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
      Complex.exp (2 * (θ : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero]
  rw [harg]
  constructor
  · have heq : (1 + Complex.exp (2 * (θ : ℂ) * Complex.I)) / 2 =
        Complex.exp ((θ : ℂ) * Complex.I) * (Real.cos θ : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos, ← h1, ← h2]; ring
    rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  · have heq : (1 - Complex.exp (2 * (θ : ℂ) * Complex.I)) / 2 =
        (-Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) * (Real.sin θ : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin, ← h1, ← h2]
      ring_nf; rw [Complex.I_sq]; ring
    rw [heq, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

private lemma sum_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ t ∈ range k, r ^ t ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne, show (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) by
    rw [← neg_div_neg_eq]; congr 1 <;> ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 k]) (sub_pos.mpr hr1).le

private lemma sum_cos_sin_pow_bounds {m' n : ℕ} (hm' : 3 ≤ m') (hodd : m' % 2 = 1)
    {q : ℝ} (hq : q = Real.exp (-((n : ℝ) * Real.pi ^ 2 / (8 * (m' : ℝ) ^ 2)))) (hq1 : q < 1) :
    (∑ j ∈ Ico 1 m', |Real.cos (Real.pi * (j : ℝ) / (m' : ℝ))| ^ n ≤ 2 * q ^ 4 / (1 - q ^ 4)) ∧
    (∑ j ∈ Ico 1 m', |Real.sin (Real.pi * (j : ℝ) / (m' : ℝ))| ^ n ≤ 2 * q / (1 - q ^ 4)) := by
  let k := m' / 2
  have hm'_eq : m' = 2 * k + 1 := by omega
  have hq0 : 0 < q := by rw [hq]; exact Real.exp_pos _
  have hq4_lt : q ^ 4 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hhalf : ∀ g : ℝ → ℝ, (∀ θ, g (Real.pi - θ) = g θ) →
      ∑ j ∈ Ico 1 m', g (Real.pi * (j : ℝ) / (m' : ℝ)) =
        2 * ∑ j ∈ Ico 1 (k + 1), g (Real.pi * (j : ℝ) / (m' : ℝ)) := fun g hg ↦ by
    have hsplit : Ico 1 m' = Ico 1 (k + 1) ∪ Ico (k + 1) m' := by
      ext j; simp only [mem_Ico, mem_union]; omega
    have hdisj : Disjoint (Ico 1 (k + 1)) (Ico (k + 1) m') :=
      Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp only [mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, two_mul]; congr 1
    refine Finset.sum_nbij (fun j ↦ m' - j)
      (fun j hj ↦ by simp only [mem_Ico] at hj ⊢; omega)
      (fun a ha b hb hab ↦ by
        simp only [Finset.mem_coe, mem_Ico] at ha hb; dsimp only at hab; omega)
      (fun y hy ↦ ⟨m' - y, by simp only [Finset.mem_coe, mem_Ico] at hy ⊢; omega,
        by simp only [Finset.mem_coe, mem_Ico] at hy; dsimp only; omega⟩) fun j hj ↦ by
      simp only [mem_Ico] at hj
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by positivity
      rw [show Real.pi * ((m' - j : ℕ) : ℝ) / (m' : ℝ) = Real.pi - Real.pi * (j : ℝ) / (m' : ℝ) by
        rw [Nat.cast_sub (by omega)]; field_simp [hm'_pos.ne'], hg]
  constructor
  · rw [hhalf (fun θ ↦ |Real.cos θ| ^ n) (fun θ ↦ by rw [Real.cos_pi_sub, abs_neg])]
    have hterm : ∀ j ∈ Ico 1 (k + 1),
        |Real.cos (Real.pi * (j : ℝ) / (m' : ℝ))| ^ n ≤ q ^ 4 * (q ^ 4) ^ (j - 1) := fun j hj ↦ by
      simp only [mem_Ico] at hj
      have hx0 : 0 ≤ Real.pi * (j : ℝ) / (m' : ℝ) := by positivity
      have hx1 : Real.pi * (j : ℝ) / (m' : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        have : (2 * j : ℝ) ≤ (m' : ℝ) := by exact_mod_cast (show 2 * j ≤ m' by omega)
        nlinarith [Real.pi_pos]
      have hnn : 0 ≤ Real.cos (Real.pi * (j : ℝ) / (m' : ℝ)) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx1⟩
      rw [abs_of_nonneg hnn, ← pow_succ', Nat.sub_add_cancel hj.1]
      calc Real.cos (Real.pi * (j : ℝ) / (m' : ℝ)) ^ n
          ≤ Real.exp (-((Real.pi * (j : ℝ) / (m' : ℝ)) ^ 2 / 2)) ^ n :=
            pow_le_pow_left₀ hnn (cos_le_exp_neg_sq_div_two hx0 hx1) n
        _ = Real.exp (-((n : ℝ) * Real.pi ^ 2 * (j : ℝ) ^ 2 / (2 * (m' : ℝ) ^ 2))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-((n : ℝ) * Real.pi ^ 2 * (j : ℝ) / (2 * (m' : ℝ) ^ 2))) := by
            apply Real.exp_le_exp.mpr; apply neg_le_neg
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
            exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = (q ^ 4) ^ j := by
            rw [hq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hshift : ∑ j ∈ Ico 1 (k + 1), q ^ 4 * (q ^ 4) ^ (j - 1) =
        q ^ 4 * ∑ t ∈ range k, (q ^ 4) ^ t := by
      rw [Finset.mul_sum]
      exact Finset.sum_nbij (fun j ↦ j - 1)
        (fun j hj ↦ by simp only [mem_Ico, mem_range] at hj ⊢; omega)
        (fun a ha b hb hab ↦ by
          simp only [Finset.mem_coe, mem_Ico] at ha hb; dsimp only at hab; omega)
        (fun t ht ↦ ⟨t + 1, by simp only [Finset.mem_coe, mem_Ico, mem_range] at ht ⊢; omega,
          Nat.add_sub_cancel t 1⟩) fun _ _ ↦ rfl
    have h1 := (Finset.sum_le_sum hterm).trans_eq hshift
    have h2 := mul_le_mul_of_nonneg_left (sum_geom_le (pow_nonneg hq0.le 4) hq4_lt k)
      (pow_nonneg hq0.le 4)
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) zero_le_two).trans_eq (by ring)
  · rw [hhalf (fun θ ↦ |Real.sin θ| ^ n) (fun θ ↦ by rw [Real.sin_pi_sub])]
    have hbij : ∑ j ∈ Ico 1 (k + 1), |Real.sin (Real.pi * (j : ℝ) / (m' : ℝ))| ^ n =
        ∑ t ∈ range k, |Real.cos (Real.pi * (2 * (t : ℝ) + 1) / (2 * (m' : ℝ)))| ^ n :=
      Finset.sum_nbij (fun j ↦ k - j)
        (fun j hj ↦ by simp only [mem_Ico, mem_range] at hj ⊢; omega)
        (fun a ha b hb hab ↦ by
          simp only [Finset.mem_coe, mem_Ico] at ha hb; dsimp only at hab; omega)
        (fun t ht ↦ ⟨k - t, by simp only [Finset.mem_coe, mem_Ico, mem_range] at ht ⊢; omega,
          by simp only [Finset.mem_coe, mem_range] at ht; dsimp only; omega⟩) fun j hj ↦ by
        simp only [mem_Ico] at hj
        have hm'_cast : (m' : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hm'_eq
        have hm'_pos : (0 : ℝ) < (m' : ℝ) := by positivity
        rw [show Real.pi * (j : ℝ) / (m' : ℝ) =
            Real.pi / 2 - Real.pi * (2 * ((k - j : ℕ) : ℝ) + 1) / (2 * (m' : ℝ)) by
              rw [Nat.cast_sub (by omega), hm'_cast]; field_simp [hm'_pos.ne']; ring,
          Real.sin_pi_div_two_sub]
    rw [hbij]
    have hterm : ∀ t ∈ range k,
        |Real.cos (Real.pi * (2 * (t : ℝ) + 1) / (2 * (m' : ℝ)))| ^ n ≤ q * (q ^ 4) ^ t :=
      fun t ht ↦ by
        simp only [mem_range] at ht
        have hx0 : 0 ≤ Real.pi * (2 * (t : ℝ) + 1) / (2 * (m' : ℝ)) := by positivity
        have hx1 : Real.pi * (2 * (t : ℝ) + 1) / (2 * (m' : ℝ)) ≤ Real.pi / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          have : 2 * (t : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast (show 2 * t + 1 ≤ m' by omega)
          nlinarith [Real.pi_pos]
        have hnn : 0 ≤ Real.cos (Real.pi * (2 * (t : ℝ) + 1) / (2 * (m' : ℝ))) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx1⟩
        rw [abs_of_nonneg hnn]
        calc Real.cos (Real.pi * (2 * (t : ℝ) + 1) / (2 * (m' : ℝ))) ^ n
            ≤ Real.exp (-((Real.pi * (2 * (t : ℝ) + 1) / (2 * (m' : ℝ))) ^ 2 / 2)) ^ n :=
              pow_le_pow_left₀ hnn (cos_le_exp_neg_sq_div_two hx0 hx1) n
          _ = Real.exp (-((n : ℝ) * Real.pi ^ 2 * (2 * (t : ℝ) + 1) ^ 2 / (8 * (m' : ℝ) ^ 2))) :=
              by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-((n : ℝ) * Real.pi ^ 2 * (1 + 4 * (t : ℝ)) / (8 * (m' : ℝ) ^ 2))) := by
              apply Real.exp_le_exp.mpr; apply neg_le_neg
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (2 * (t : ℝ))])
                (by positivity)
          _ = q * (q ^ 4) ^ t := by
              rw [hq, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
              congr 1; push_cast; ring
    have h1 := (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
    have h2 := mul_le_mul_of_nonneg_left (sum_geom_le (pow_nonneg hq0.le 4) hq4_lt k) hq0.le
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) zero_le_two).trans_eq (by ring)

private lemma hammingWeight_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    hammingWeight (x ∘ σ) = hammingWeight x := by
  rw [hammingWeight_eq, hammingWeight_eq]
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ by simpa [Function.comp_apply] using hi) (fun _ _ _ _ h ↦ σ.injective h)
    fun j hj ↦ ⟨σ.symm j,
      by simpa only [Function.comp_apply, mem_filter, mem_univ, Equiv.apply_symm_apply,
        true_and] using hj, σ.apply_symm_apply j⟩

private lemma hammingWeight_add_mod_ne {n m' r : ℕ} {x z : Fin n → Bool}
    (hx : hammingWeight x % m' = 0) (hr1 : hammingWeight z < r)
    (hr2 : r + hammingWeight z < m') : hammingWeight (x + z) % m' ≠ r := by
  have hadd : ∀ a b : Fin n → Bool, hammingWeight (a + b) ≤ hammingWeight a + hammingWeight b := by
    intro a b; simp only [hammingWeight_eq]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at hi ⊢
    cases ha : a i <;> cases hb : b i <;> simp_all [Bool.add_eq_xor]
  have hle1 := hadd x z
  have hle2 : hammingWeight x ≤ hammingWeight (x + z) + hammingWeight z := by
    have : (x + z) + z = x := by
      ext i; simp only [Pi.add_apply]; cases x i <;> cases z i <;> decide
    simpa [this] using hadd (x + z) z
  intro heq
  have h1 := Nat.div_add_mod (hammingWeight x) m'
  have h2 := Nat.div_add_mod (hammingWeight (x + z)) m'
  set qx := hammingWeight x / m'; set qy := hammingWeight (x + z) / m'
  by_cases hq : qx ≤ qy
  · have := Nat.mul_le_mul_left m' hq; omega
  · have := Nat.mul_le_mul_left m' (show qy + 1 ≤ qx by omega); rw [mul_add, mul_one] at this; omega

private lemma exists_mod_symmetric_smallBias_lower_bound_large {m n : ℕ} (hm : 3 ≤ m)
    (hn : (n : ℝ) ≥ (m : ℝ) ^ 2 * Real.log (4 * (m : ℝ))) :
    ∃ D : PMF (Fin n → Bool),
      IsSymmetricDist D ∧
      IsEpsBiased D (Real.exp (-(1 / 5 : ℝ) * n / (m : ℝ) ^ 2)) ∧
      ∀ z : Fin n → Bool, hammingWeight z ≤ m / 2 - 1 →
        ∃ f : (Fin n → Bool) → Bool,
          BooleanFunction.IsSymmetric f ∧
          (∀ x : Fin n → Bool, 0 < (D x).toReal → f (x + z) = false) ∧
          prob (uniformPMF n) (fun x ↦ f x = true) ≥
            1 / (m : ℝ) - Real.exp (-(1 / 5 : ℝ) * n / (m : ℝ) ^ 2) := by
  let m' : ℕ := if m % 2 = 1 then m else m + 1
  have hm'3 : 3 ≤ m' := by dsimp [m']; split_ifs <;> omega
  have hodd : m' % 2 = 1 := by dsimp [m']; split_ifs <;> omega
  have hm'_pos : 0 < m' := by omega
  have hm'_le : (m' : ℝ) ≤ (5 / 4 : ℝ) * (m : ℝ) := by
    have : (4 * m' : ℝ) ≤ (5 * m : ℝ) := by
      exact_mod_cast (by dsimp [m']; split_ifs <;> omega : 4 * m' ≤ 5 * m)
    linarith
  have hx_ge : (2.4 : ℝ) ≤ (n : ℝ) / (m : ℝ) ^ 2 := by
    have hlog12 : (2.4 : ℝ) ≤ Real.log 12 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h5 : (Real.exp 2.4) ^ 5 ≤ (12 : ℝ) ^ 5 := by
        rw [← Real.exp_nat_mul, show ((5 : ℕ) : ℝ) * 2.4 = ((12 : ℕ) : ℝ) * 1 by norm_num,
          Real.exp_nat_mul]
        exact (pow_le_pow_left₀ (Real.exp_pos 1).le
          (lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (2.72 : ℝ))).le 12).trans (by norm_num)
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h5
    have hlog4m : Real.log 12 ≤ Real.log (4 * (m : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith [show (3 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)]; nlinarith
  set q : ℝ := Real.exp (-((n : ℝ) * Real.pi ^ 2 / (8 * (m' : ℝ) ^ 2)))
  have hq0 : 0 < q := Real.exp_pos _
  have hq_exp : q ≤ Real.exp (-(0.72 : ℝ) * ((n : ℝ) / (m : ℝ) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hpi3 : (3 : ℝ) < Real.pi := by
      have h := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
      rw [Real.sin_pi_div_six] at h; linarith
    have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    have hfrac : (0.72 : ℝ) / (m : ℝ) ^ 2 ≤ Real.pi ^ 2 / (8 * (m' : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg n)
    linarith [show (n : ℝ) * (0.72 / (m : ℝ) ^ 2) = 0.72 * ((n : ℝ) / (m : ℝ) ^ 2) by ring,
      show (n : ℝ) * (Real.pi ^ 2 / (8 * (m' : ℝ) ^ 2)) =
        (n : ℝ) * Real.pi ^ 2 / (8 * (m' : ℝ) ^ 2) by ring]
  have hq_le_fifth : q ≤ 1 / 5 := by
    have hexp5 : (5 : ℝ) ≤ Real.exp 1.7 := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.7 by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h ⊢; linarith
    calc q ≤ Real.exp (-1.7) := hq_exp.trans (Real.exp_le_exp.mpr (by linarith))
      _ = (Real.exp 1.7)⁻¹ := Real.exp_neg 1.7
      _ ≤ 1 / 5 := by rw [one_div]; exact inv_anti₀ (by norm_num) hexp5
  have hq1 : q < 1 := by linarith
  have hq3 : q ^ 3 ≤ 1 / 125 := by
    have := pow_le_pow_left₀ hq0.le hq_le_fifth 3; norm_num at this; exact this
  have hq4 : q ^ 4 ≤ 1 / 625 := by
    have := pow_le_pow_left₀ hq0.le hq_le_fifth 4; norm_num at this; exact this
  have h3q_le : 3 * q ≤ Real.exp (-(1 / 5 : ℝ) * n / (m : ℝ) ^ 2) := by
    have hexp3 : (3 : ℝ) ≤ Real.exp 1.2 := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.2 by norm_num) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      norm_num at h ⊢; linarith
    have h3 : (3 : ℝ) ≤ Real.exp ((0.52 : ℝ) * ((n : ℝ) / (m : ℝ) ^ 2)) :=
      hexp3.trans (Real.exp_le_exp.mpr (by linarith))
    calc 3 * q ≤ Real.exp ((0.52 : ℝ) * ((n : ℝ) / (m : ℝ) ^ 2)) *
            Real.exp (-(0.72 : ℝ) * ((n : ℝ) / (m : ℝ) ^ 2)) :=
          mul_le_mul h3 hq_exp hq0.le (Real.exp_pos _).le
      _ = Real.exp (-(1 / 5 : ℝ) * n / (m : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨hcos_sum, hsin_sum⟩ := sum_cos_sin_pow_bounds hm'3 hodd rfl hq1
  have hcos_num : 2 * q ^ 4 / (1 - q ^ 4) ≤ 1 / 300 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hprob_r : ∀ r : ℕ, r < m' →
      |prob (uniformPMF n) (fun x ↦ hammingWeight x % m' = r) - 1 / (m' : ℝ)| ≤
        (m' : ℝ)⁻¹ * (2 * q ^ 4 / (1 - q ^ 4)) := fun r hr ↦ by
    have hprob_eq : prob (uniformPMF n) (fun x ↦ hammingWeight x % m' = r) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
          if hammingWeight x % m' = r then chi ℝ ∅ x else 0 := by
      rw [prob_eq]; simp only [uniformPMF_apply_toReal, ← Finset.mul_sum]; congr 1
    have hC := sum_chi_filter_mod hm'_pos hr (∅ : Finset (Fin n))
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hm'_pos] at hC
    simp only [Finset.card_empty, pow_zero, Nat.sub_zero, Nat.cast_zero, rootU, mul_zero, zero_mul,
      zero_div, neg_zero, Complex.exp_zero, one_mul, mul_one] at hC
    have hdiff : ((prob (uniformPMF n) (fun x ↦ hammingWeight x % m' = r) - 1 / (m' : ℝ) : ℝ) : ℂ) =
        (m' : ℂ)⁻¹ * ∑ j ∈ Ico 1 m',
          rootU m' (-((j : ℂ) * (r : ℂ))) * ((1 + rootU m' (j : ℂ)) / 2) ^ n := by
      push_cast; rw [hprob_eq, hC]; dsimp only [rootU]; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans hcos_sum)) (by positivity)
    rw [norm_mul, norm_pow, norm_one_pm_rootU.1]
    have h1 : ‖rootU m' (-((j : ℂ) * (r : ℂ)))‖ = 1 := by
      dsimp only [rootU]
      rw [show 2 * Real.pi * Complex.I * -((j : ℂ) * (r : ℂ)) / (m' : ℂ) =
          ((-(2 * Real.pi * (j : ℝ) * (r : ℝ) / (m' : ℝ)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  let G : Finset (Fin n → Bool) := univ.filter fun x ↦ hammingWeight x % m' = 0
  have hpG_eq : prob (uniformPMF n) (· ∈ G) =
      prob (uniformPMF n) (fun x ↦ hammingWeight x % m' = 0) := by
    rw [prob_eq, prob_eq]; exact Finset.sum_congr rfl fun x _ ↦ by simp [G]
  have hpG_lb : (m' : ℝ)⁻¹ * (299 / 300 : ℝ) ≤ prob (uniformPMF n) (· ∈ G) := by
    rw [hpG_eq]
    have h0 := (abs_le.mp (hprob_r 0 hm'_pos)).1
    have : (0 : ℝ) ≤ (m' : ℝ)⁻¹ := by positivity
    rw [one_div] at h0; nlinarith
  have hpG_pos : 0 < prob (uniformPMF n) (· ∈ G) := lt_of_lt_of_le (by positivity) hpG_lb
  let D : PMF (Fin n → Bool) :=
    PMF.ofFintype (fun x ↦ ENNReal.ofReal
      (if x ∈ G then ((2 : ℝ) ^ n)⁻¹ / prob (uniformPMF n) (· ∈ G) else 0)) <| by
      have hnn : ∀ x, 0 ≤ if x ∈ G then ((2 : ℝ) ^ n)⁻¹ / prob (uniformPMF n) (· ∈ G) else 0 :=
        fun x ↦ by split_ifs <;> [exact div_nonneg (by positivity) hpG_pos.le; exact le_rfl]
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
      have hprob : prob (uniformPMF n) (· ∈ G) =
          ∑ x : Fin n → Bool, if x ∈ G then ((2 : ℝ) ^ n)⁻¹ else 0 := by
        rw [prob_eq]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ G <;> simp [hx, uniformPMF_apply_toReal]
      rw [show (∑ x, if x ∈ G then ((2 : ℝ) ^ n)⁻¹ / prob (uniformPMF n) (· ∈ G) else 0) =
          (∑ x, if x ∈ G then ((2 : ℝ) ^ n)⁻¹ else 0) / prob (uniformPMF n) (· ∈ G) by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp,
        ← hprob, div_self hpG_pos.ne', ENNReal.ofReal_one]
  have hD_val : ∀ x : Fin n → Bool,
      (D x).toReal = if x ∈ G then ((2 : ℝ) ^ n)⁻¹ / prob (uniformPMF n) (· ∈ G) else 0 :=
    fun x ↦ by
      simp only [D, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal
        (by split_ifs <;> [exact div_nonneg (by positivity) hpG_pos.le; exact le_rfl])
  refine ⟨D, ?_, ?_, ?_⟩
  · intro σ x
    have hmem : (x ∘ σ ∈ G) ↔ (x ∈ G) := by simp [G, hammingWeight_comp_perm]
    simp only [D, PMF.ofFintype_apply, hmem]
  · intro S hSpos _
    have hexp_eq : expect D (chi ℝ S) =
        (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
          if hammingWeight x % m' = 0 then chi ℝ S x else 0) / prob (uniformPMF n) (· ∈ G) := by
      rw [expect_eq]; simp_rw [hD_val]
      rw [show (∑ x : Fin n → Bool,
          (if x ∈ G then ((2 : ℝ) ^ n)⁻¹ / prob (uniformPMF n) (· ∈ G) else 0) * chi ℝ S x) =
          (∑ x : Fin n → Bool,
            if hammingWeight x % m' = 0 then ((2 : ℝ) ^ n)⁻¹ * chi ℝ S x else 0) /
            prob (uniformPMF n) (· ∈ G) by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : hammingWeight x % m' = 0 <;> simp [G, h]; ring]
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    rw [hexp_eq, abs_div, abs_of_pos hpG_pos]
    have hnum_le : |((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool,
        if hammingWeight x % m' = 0 then chi ℝ S x else 0| ≤
        (m' : ℝ)⁻¹ * (2 * q / (1 - q ^ 4) + 2 * q ^ 4 / (1 - q ^ 4)) := by
      have hC := sum_chi_filter_mod hm'_pos hm'_pos S
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hC, norm_mul, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hm'_pos]
      have hzero : rootU m' (-(((0 : ℕ) : ℂ) * ((0 : ℕ) : ℂ))) *
          ((1 - rootU m' ((0 : ℕ) : ℂ)) / 2) ^ S.card *
          ((1 + rootU m' ((0 : ℕ) : ℂ)) / 2) ^ (n - S.card) = 0 := by
        simp [rootU, zero_pow hSpos.ne']
      rw [hzero, zero_add]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
        (by rw [Finset.sum_add_distrib]; exact add_le_add hsin_sum hcos_sum))
      rw [norm_mul, norm_mul, norm_pow, norm_pow,
        show ‖rootU m' (-((j : ℂ) * ((0 : ℕ) : ℂ)))‖ = 1 by simp [rootU], one_mul,
        norm_one_pm_rootU.1, norm_one_pm_rootU.2]
      set a := |Real.sin (Real.pi * (j : ℝ) / (m' : ℝ))|
      set b := |Real.cos (Real.pi * (j : ℝ) / (m' : ℝ))|
      have hS_le : S.card ≤ n := by simpa using Finset.card_le_univ S
      calc a ^ S.card * b ^ (n - S.card)
          ≤ (max a b) ^ S.card * (max a b) ^ (n - S.card) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
              (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity)
        _ = (max a b) ^ n := by rw [← pow_add, Nat.add_sub_of_le hS_le]
        _ ≤ a ^ n + b ^ n := by
            rcases le_total a b with hab | hba
            · rw [max_eq_right hab]; linarith [show 0 ≤ a ^ n by positivity]
            · rw [max_eq_left hba]; linarith [show 0 ≤ b ^ n by positivity]
    have hratio : ((m' : ℝ)⁻¹ * (2 * q / (1 - q ^ 4) + 2 * q ^ 4 / (1 - q ^ 4))) /
        ((m' : ℝ)⁻¹ * (299 / 300 : ℝ)) ≤ 3 * q := by
      rw [mul_div_mul_left _ _ (by positivity : (m' : ℝ)⁻¹ ≠ 0), div_le_iff₀ (by norm_num),
        show 2 * q / (1 - q ^ 4) + 2 * q ^ 4 / (1 - q ^ 4) =
          2 * q * (1 + q ^ 3) / (1 - q ^ 4) by ring, div_le_iff₀ (by linarith)]
      nlinarith
    have hden_pos : (0 : ℝ) < (m' : ℝ)⁻¹ * (299 / 300 : ℝ) := by positivity
    have hnum_nn : 0 ≤ (m' : ℝ)⁻¹ * (2 * q / (1 - q ^ 4) + 2 * q ^ 4 / (1 - q ^ 4)) := by
      have : 0 ≤ 1 - q ^ 4 := by linarith
      positivity
    exact (div_le_div₀ hnum_nn hnum_le hden_pos hpG_lb).trans (hratio.trans h3q_le)
  · intro z hz
    have hxG : ∀ x : Fin n → Bool, 0 < (D x).toReal → hammingWeight x % m' = 0 := fun x hx ↦ by
      rw [hD_val] at hx
      have : x ∈ G := by by_contra h; simp [h] at hx
      exact (Finset.mem_filter.mp this).2
    let R : Finset ℕ := if m % 2 = 1 then {(m + 1) / 2} else {m / 2, m / 2 + 1}
    let f : (Fin n → Bool) → Bool := fun x ↦ decide (hammingWeight x % m' ∈ R)
    refine ⟨f, fun σ x ↦ by simp [f, hammingWeight_comp_perm], fun x hx ↦ ?_, ?_⟩
    · have hnot : hammingWeight (x + z) % m' ∉ R := fun hmem ↦ by
        have hx0 := hxG x hx
        dsimp only [R, m'] at hmem hx0 ⊢
        split_ifs at hmem hx0 with hmod <;>
          simp only [Finset.mem_singleton, Finset.mem_insert] at hmem
        · exact hammingWeight_add_mod_ne hx0 (by omega) (by omega) hmem
        · rcases hmem with h1 | h2
          · exact hammingWeight_add_mod_ne hx0 (by omega) (by omega) h1
          · exact hammingWeight_add_mod_ne hx0 (by omega) (by omega) h2
      simp [f, hnot]
    · have hsum_R : prob (uniformPMF n) (fun x ↦ f x = true) =
          ∑ r ∈ R, prob (uniformPMF n) (fun x ↦ hammingWeight x % m' = r) := by
        simp only [prob_eq]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.mul_sum]; congr 1
        by_cases hmem : hammingWeight x % m' ∈ R
        · rw [Finset.sum_eq_single (hammingWeight x % m')
            (fun r _ hne ↦ ite_eq_right (Ne.symm hne)) (fun h ↦ absurd hmem h)]
          simp [f, hmem]
        · rw [Finset.sum_eq_zero fun r hr ↦ by
            simp [show hammingWeight x % m' ≠ r from fun h ↦ hmem (h ▸ hr)]]
          simp [f, hmem]
      rw [hsum_R]
      have hR_lt : ∀ r ∈ R, r < m' := fun r hr ↦ by
        dsimp only [R, m'] at hr ⊢; split_ifs at hr ⊢ <;> simp at hr <;> omega
      have hlb : ∑ r ∈ R, (1 / (m' : ℝ) - (m' : ℝ)⁻¹ * (2 * q ^ 4 / (1 - q ^ 4))) ≤
          ∑ r ∈ R, prob (uniformPMF n) (fun x ↦ hammingWeight x % m' = r) :=
        Finset.sum_le_sum fun r hr ↦ by linarith [(abs_le.mp (hprob_r r (hR_lt r hr))).1]
      rw [Finset.sum_const, nsmul_eq_mul] at hlb
      have hR_card : (R.card : ℝ) / (m' : ℝ) ≥ 1 / (m : ℝ) ∧ R.card ≤ 2 := by
        by_cases hmod : m % 2 = 1
        · simp [R, m', hmod]
        · have hpair : R = {m / 2, m / 2 + 1} := ite_eq_right hmod
          have hm'_eq : m' = m + 1 := ite_eq_right hmod
          rw [hpair, Finset.card_pair (by omega), hm'_eq]
          refine ⟨?_, le_rfl⟩
          rw [ge_iff_le, div_le_div_iff₀ (by positivity) (by positivity)]
          simpa using (by exact_mod_cast (by omega : m + 1 ≤ 2 * m) : (m : ℝ) + 1 ≤ 2 * (m : ℝ))
      have herr_base : 2 * q ^ 4 / (1 - q ^ 4) ≤ 3 * q := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hRc_le : (R.card : ℝ) * (m' : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact_mod_cast (by omega : R.card ≤ m')
      have herr : (R.card : ℝ) * ((m' : ℝ)⁻¹ * (2 * q ^ 4 / (1 - q ^ 4))) ≤ 3 * q := by
        have hnn : 0 ≤ 2 * q ^ 4 / (1 - q ^ 4) := div_nonneg (by positivity) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right hRc_le hnn]
      linarith [show (R.card : ℝ) * (1 / (m' : ℝ) - (m' : ℝ)⁻¹ * (2 * q ^ 4 / (1 - q ^ 4))) =
        (R.card : ℝ) / (m' : ℝ) - (R.card : ℝ) * ((m' : ℝ)⁻¹ * (2 * q ^ 4 / (1 - q ^ 4))) by ring]

/-- **Claim 35** (Derksen–Ivanov–Lee–Viola, CCC 2024): for every `m ≥ 3` and `n : ℕ`, there exists
a symmetric `exp(-c n / m²)`-biased distribution `D` on `Fin n → Bool` such that every shift
`D + z` with `hammingWeight z ≤ m / 2 - 1` avoids some symmetric Boolean test `f` of uniform
density at least `1 / m - exp(-c n / m²)`. -/
theorem exists_mod_symmetric_smallBias_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 3 ≤ m → ∀ n : ℕ,
      ∃ D : PMF (Fin n → Bool),
        IsSymmetricDist D ∧
        IsEpsBiased D (Real.exp (-c * n / (m : ℝ) ^ 2)) ∧
        ∀ z : Fin n → Bool, hammingWeight z ≤ m / 2 - 1 →
          ∃ f : (Fin n → Bool) → Bool,
            BooleanFunction.IsSymmetric f ∧
            (∀ x : Fin n → Bool, 0 < (D x).toReal → f (x + z) = false) ∧
            prob (uniformPMF n) (fun x ↦ f x = true) ≥
              1 / (m : ℝ) - Real.exp (-c * n / (m : ℝ) ^ 2) := by
  refine ⟨1 / 5, by norm_num, fun m hm n ↦ ?_⟩
  by_cases hn : (n : ℝ) ≥ (m : ℝ) ^ 2 * Real.log (4 * (m : ℝ))
  · exact exists_mod_symmetric_smallBias_lower_bound_large hm hn
  · push Not at hn
    refine ⟨uniformPMF n, fun σ x ↦ ?_, fun S hS _ ↦ ?_, fun _ _ ↦
        ⟨fun _ ↦ false, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩⟩
    · rw [← ENNReal.toReal_eq_toReal_iff' ((uniformPMF n).apply_ne_top _)
        ((uniformPMF n).apply_ne_top _), uniformPMF_apply_toReal, uniformPMF_apply_toReal]
    · rw [expect_uniformPMF, expect_chi,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.card_pos.mp hS).ne_empty, abs_zero]
      exact (Real.exp_pos _).le
    · have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
      have hlog4m : Real.log (4 * (m : ℝ)) ≤ 3 * Real.log (m : ℝ) := by
        rw [show (3 : ℝ) * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ 3) by rw [Real.log_pow]; norm_num]
        exact Real.log_le_log (by positivity) (by nlinarith)
      have hn_div : (n : ℝ) / (m : ℝ) ^ 2 ≤ 3 * Real.log (m : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_left hlog4m (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2)]
      have hexp : 1 / (m : ℝ) ≤ Real.exp (-(1 / 5 : ℝ) * n / (m : ℝ) ^ 2) := by
        calc 1 / (m : ℝ) = Real.exp (-Real.log (m : ℝ)) := by
              rw [Real.exp_neg, Real.exp_log hm_pos, one_div]
          _ ≤ Real.exp (-(1 / 5 : ℝ) * n / (m : ℝ) ^ 2) := Real.exp_le_exp.mpr <| by
              linarith [show -(1 / 5 : ℝ) * n / (m : ℝ) ^ 2 =
                -(1 / 5 : ℝ) * ((n : ℝ) / (m : ℝ) ^ 2) by ring]
      have hprob0 : prob (uniformPMF n) (fun _ : Fin n → Bool ↦ false = true) = 0 := by
        rw [prob_eq]; simp
      linarith

/-! ### 2. Binomial Tail Lower Bound -/

private lemma central_choose_sq_bound (m : ℕ) :
    16 ^ m ≤ (4 * m + 1) * ((2 * m).choose m) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
      have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]; congr 1; omega
      have h1 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose (m + 1) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ, ← hsym,
          Nat.succ_eq_add_one, ← two_mul]
      have h2 := Nat.choose_succ_succ (2 * m) m
      have h3 := Nat.choose_succ_right_eq (2 * m) m
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at h3
      have h4 : (2 * m + 1).choose (m + 1) * (m + 1) = (2 * m + 1) * (2 * m).choose m := by
        calc (2 * m + 1).choose (m + 1) * (m + 1)
            = ((2 * m).choose m + (2 * m).choose (m + 1)) * (m + 1) := by rw [h2]
          _ = (2 * m).choose m * (m + 1) + (2 * m).choose (m + 1) * (m + 1) := by ring
          _ = (2 * m).choose m * (m + 1) + (2 * m).choose m * m := by rw [h3]
          _ = (2 * m + 1) * (2 * m).choose m := by ring
      rw [h1]; linarith
    have hsq : (m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2 =
        4 * (2 * m + 1) ^ 2 * ((2 * m).choose m) ^ 2 := by
      calc _ = ((m + 1) * (2 * (m + 1)).choose (m + 1)) ^ 2 := by ring
        _ = (2 * (2 * m + 1) * (2 * m).choose m) ^ 2 := by rw [hstep]
        _ = _ := by ring
    have hmul : (m + 1) ^ 2 * 16 ^ (m + 1) ≤
        (m + 1) ^ 2 * ((4 * (m + 1) + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by
      calc (m + 1) ^ 2 * 16 ^ (m + 1)
          = 16 * (m + 1) ^ 2 * 16 ^ m := by rw [pow_succ]; ring
        _ ≤ 16 * (m + 1) ^ 2 * ((4 * m + 1) * ((2 * m).choose m) ^ 2) := Nat.mul_le_mul_left _ ih
        _ ≤ ((4 * (m + 1) + 1) * (4 * (2 * m + 1) ^ 2)) * ((2 * m).choose m) ^ 2 := by nlinarith
        _ = (4 * (m + 1) + 1) * ((m + 1) ^ 2 * ((2 * (m + 1)).choose (m + 1)) ^ 2) := by
            rw [hsq]; ring
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma central_choose_div_two_pow {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 * Real.sqrt (n : ℝ)) ≤ (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n := by
  let m := n / 2
  have hcb : (16 : ℝ) ^ m ≤ (4 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) ^ 2 := by
    exact_mod_cast central_choose_sq_bound m
  have hle : ((2 * m).choose m : ℝ) ≤ (n.choose m : ℝ) := by
    exact_mod_cast Nat.choose_le_choose m (by omega : 2 * m ≤ n)
  have h4m : 4 * (m : ℝ) + 1 ≤ 4 * (n : ℝ) := by exact_mod_cast (by omega : 4 * m + 1 ≤ 4 * n)
  have h2n : (2 : ℝ) ^ n ≤ 2 * (4 : ℝ) ^ m := by
    exact_mod_cast (show 2 ^ n ≤ 2 * 4 ^ m by
      rw [show 2 * 4 ^ m = 2 ^ (2 * m + 1) by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']]
      exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsq : (4 : ℝ) ^ m ≤ 2 * Real.sqrt (n : ℝ) * (n.choose m : ℝ) :=
    le_of_sq_le_sq (by
      calc ((4 : ℝ) ^ m) ^ 2 = (16 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (4 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) ^ 2 := hcb
        _ ≤ 4 * (n : ℝ) * (n.choose m : ℝ) ^ 2 :=
            mul_le_mul h4m (pow_le_pow_left₀ (by positivity) hle 2) (by positivity) (by positivity)
        _ = (2 * Real.sqrt (n : ℝ) * (n.choose m : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

private lemma choose_ratio_ge_exp {n : ℕ} (r : ℕ) (hn : 1 ≤ n) (hr : r ≤ n / 2)
    (hlow : n ≤ 32 * (n / 2 - r)) :
    Real.exp (-(32 * (r : ℝ) * ((r : ℝ) + 1) / (n : ℝ))) ≤
      (n.choose (n / 2 - r) : ℝ) / (n.choose (n / 2) : ℝ) := by
  let m := n / 2
  have hcm_pos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hprod : (n.choose (m - r) : ℝ) / (n.choose m : ℝ) =
      ∏ j ∈ range r, ((m - j : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ) := by
    induction r with
    | zero => simp [div_self hcm_pos.ne']
    | succ r ih =>
      rw [Finset.prod_range_succ, ← ih (by omega) (by omega)]
      have hrec := Nat.choose_succ_right_eq n (m - (r + 1))
      rw [show m - (r + 1) + 1 = m - r by omega,
        show n - (m - (r + 1)) = n - m + r + 1 by omega] at hrec
      have hrecR : (n.choose (m - r) : ℝ) * ((m - r : ℕ) : ℝ) =
          (n.choose (m - (r + 1)) : ℝ) * ((n - m + r + 1 : ℕ) : ℝ) := by exact_mod_cast hrec
      have hden : ((n - m + r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hcm_pos.ne', hden]; linarith
  rw [hprod]
  have hterm : ∀ j ∈ range r,
      Real.exp (-(64 * ((j : ℝ) + 1) / (n : ℝ))) ≤
        ((m - j : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ) := fun j hj ↦ by
    have hjr : j < r := Finset.mem_range.mp hj
    have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmj_lb : (n : ℝ) / 32 ≤ ((m - j : ℕ) : ℝ) := by
      have hR : (n : ℝ) ≤ 32 * ((m - j : ℕ) : ℝ) :=
        by exact_mod_cast hlow.trans (Nat.mul_le_mul_left 32 (by omega))
      linarith
    have hdiff_le : ((n - m + j + 1 : ℕ) : ℝ) ≤ ((m - j : ℕ) : ℝ) + 2 * ((j : ℝ) + 1) := by
      exact_mod_cast (show n - m + j + 1 ≤ (m - j) + 2 * (j + 1) by omega)
    have hrecip : ((n - m + j + 1 : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) ≤
        Real.exp (64 * ((j : ℝ) + 1) / (n : ℝ)) := by
      have h1 : ((n - m + j + 1 : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) ≤
          1 + 64 * ((j : ℝ) + 1) / (n : ℝ) := by
        rw [div_le_iff₀ hmj_pos]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hmul : 2 * ((j : ℝ) + 1) ≤ (64 * ((j : ℝ) + 1) / (n : ℝ)) * ((m - j : ℕ) : ℝ) := by
          have : (64 * ((j : ℝ) + 1) / (n : ℝ)) * ((n : ℝ) / 32) = 2 * ((j : ℝ) + 1) := by
            field_simp [hn_pos.ne']; ring
          nlinarith [mul_le_mul_of_nonneg_left hmj_lb
            (show 0 ≤ 64 * ((j : ℝ) + 1) / (n : ℝ) by positivity)]
        linarith
      exact h1.trans (by linarith [Real.add_one_le_exp (64 * ((j : ℝ) + 1) / (n : ℝ))])
    calc Real.exp (-(64 * ((j : ℝ) + 1) / (n : ℝ)))
        = (Real.exp (64 * ((j : ℝ) + 1) / (n : ℝ)))⁻¹ := Real.exp_neg _
      _ ≤ (((n - m + j + 1 : ℕ) : ℝ) / ((m - j : ℕ) : ℝ))⁻¹ := inv_anti₀ (by positivity) hrecip
      _ = ((m - j : ℕ) : ℝ) / ((n - m + j + 1 : ℕ) : ℝ) := inv_div _ _
  calc Real.exp (-(32 * (r : ℝ) * ((r : ℝ) + 1) / (n : ℝ)))
      = Real.exp (∑ j ∈ range r, -(64 * ((j : ℝ) + 1) / (n : ℝ))) := by
        congr 1
        have hsum : ∀ t : ℕ, ∑ j ∈ range t, ((j : ℝ) + 1) = (t : ℝ) * ((t : ℝ) + 1) / 2 := by
          intro t; induction t with
          | zero => simp
          | succ t ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, hsum r]; ring
    _ = ∏ j ∈ range r, Real.exp (-(64 * ((j : ℝ) + 1) / (n : ℝ))) := Real.exp_sum _ _
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hterm

private lemma card_hammingWeight_eq (n w : ℕ) :
    (univ.filter fun x : Fin n → Bool ↦ hammingWeight x = w).card = n.choose w := by
  have hbij : (univ.filter fun x : Fin n → Bool ↦ hammingWeight x = w).card =
      ((univ : Finset (Fin n)).powersetCard w).card :=
    Finset.card_bij (fun x _ ↦ univ.filter fun i ↦ x i = true)
      (fun x hx ↦ by
        simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ] at hx ⊢; exact hx)
      (fun x _ y _ hxy ↦ by
        ext i; exact Bool.eq_iff_iff.mpr (by simpa using Finset.ext_iff.mp hxy i))
      fun S hS ↦ ⟨fun i ↦ decide (i ∈ S), by
        rw [mem_powersetCard] at hS
        rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
        rw [hammingWeight_eq]; convert hS.2; ext i; simp, by ext i; simp⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Binomial tail lower bound** (for Theorem 9): there exists a universal constant `c > 0` such
that for all `1 ≤ k` and `16 * k ≤ n`, `Pr[signSum U ≥ 2 √(2kn)] ≥ 2^(-c k)`. -/
theorem binomial_tail_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 1 ≤ k → 16 * k ≤ n →
      prob (uniformPMF n) (fun x ↦ 2 * Real.sqrt (2 * (k : ℝ) * n) ≤ signSum x) ≥
        (2 : ℝ) ^ (-(c * (k : ℝ))) := by
  refine ⟨400, by norm_num, fun n k hk hkn ↦ ?_⟩
  have hn16 : 16 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let m := n / 2
  let d := Nat.ceil (Real.sqrt (2 * (k : ℝ) * (n : ℝ)))
  let s := Nat.floor (Real.sqrt (n : ℝ) / 8)
  have hsqrt_kn : (4 : ℝ) ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    exact_mod_cast (show 16 ≤ k * n by nlinarith)
  have hd_lt : (d : ℝ) < Real.sqrt (2 * (k : ℝ) * (n : ℝ)) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hs_le : (s : ℝ) ≤ Real.sqrt (n : ℝ) / 8 := Nat.floor_le (by positivity)
  have hs_gt : Real.sqrt (n : ℝ) / 8 < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsqrt_n_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk])
  have hsqrt_2kn : Real.sqrt (2 * (k : ℝ) * (n : ℝ)) ≤
      (3 / 2 : ℝ) * Real.sqrt ((k : ℝ) * (n : ℝ)) := by
    rw [show 2 * (k : ℝ) * (n : ℝ) = 2 * ((k : ℝ) * (n : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
    nlinarith [show Real.sqrt 2 ≤ 3 / 2 by rw [Real.sqrt_le_left (by norm_num)]; norm_num,
      Real.sqrt_nonneg ((k : ℝ) * (n : ℝ))]
  have hds_le : ((d + s : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) * (n : ℝ)) := by push_cast; linarith
  have hlow_all : n ≤ 32 * (m - (d + s)) ∧ d + s ≤ m := by
    by_cases hn24 : n < 24
    · have hk1 : k = 1 := by omega
      subst hk1
      have hs0 : s = 0 := Nat.floor_eq_zero.mpr (by
        rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
        linarith [show (n : ℝ) < 24 by exact_mod_cast hn24])
      have hd7 : d ≤ 7 := Nat.ceil_le.mpr (by
        rw [Real.sqrt_le_left (by norm_num)]
        have h46 : 2 * (1 : ℝ) * (n : ℝ) ≤ 46 := by exact_mod_cast (by omega : 2 * 1 * n ≤ 46)
        norm_num; linarith)
      by_cases hn18 : n ≤ 18
      · have hd6 : d ≤ 6 := Nat.ceil_le.mpr (by
          rw [Real.sqrt_le_left (by norm_num)]
          have h36 : 2 * (1 : ℝ) * (n : ℝ) ≤ 36 := by exact_mod_cast (by omega : 2 * 1 * n ≤ 36)
          norm_num; linarith)
        omega
      · omega
    · have hsq_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 4 := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [show (16 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn16]
      have hsq_2kn : Real.sqrt (2 * (k : ℝ) * (n : ℝ)) ≤ (3 / 8 : ℝ) * (n : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [show (16 * k : ℝ) ≤ (n : ℝ) by exact_mod_cast hkn]
      have hm_R : ((n : ℝ) - 1) / 2 ≤ (m : ℝ) := by
        linarith [show (n : ℝ) ≤ 2 * (m : ℝ) + 1 by exact_mod_cast (show n ≤ 2 * m + 1 by omega)]
      have hn24R : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 24 ≤ n by omega)
      have hle_m : d + s ≤ m := by
        exact_mod_cast (show ((d + s : ℕ) : ℝ) ≤ (m : ℝ) by push_cast; linarith)
      exact ⟨by exact_mod_cast (show (n : ℝ) ≤ 32 * ((m - (d + s) : ℕ) : ℝ) by
        rw [Nat.cast_sub hle_m]; push_cast; linarith), hle_m⟩
  have hge_sum :
      ∑ t ∈ range (s + 1), (n.choose (m - (d + t)) : ℝ) / (2 : ℝ) ^ n ≤
        prob (uniformPMF n) (fun x ↦ 2 * Real.sqrt (2 * (k : ℝ) * n) ≤ signSum x) := by
    have hdisj : ∑ t ∈ range (s + 1), (n.choose (m - (d + t)) : ℝ) / (2 : ℝ) ^ n =
        ∑ t ∈ range (s + 1), prob (uniformPMF n) (fun x ↦ hammingWeight x = m - (d + t)) :=
      Finset.sum_congr rfl fun t _ ↦ by
        rw [prob_eq]
        simp only [uniformPMF_apply_toReal, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, card_hammingWeight_eq]; ring
    rw [hdisj]; simp only [prob_eq]; rw [← Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hex : ∃ t ∈ range (s + 1), hammingWeight x = m - (d + t)
    · obtain ⟨t0, ht0, hwx⟩ := hex
      rw [Finset.sum_eq_single t0 (fun t ht hne ↦ by
            simp only [mem_range] at ht ht0; simp [show hammingWeight x ≠ m - (d + t) by omega])
          (fun h ↦ absurd ht0 h)]
      have hsign : 2 * Real.sqrt (2 * (k : ℝ) * n) ≤ signSum x := by
        rw [signSum_eq_sub_two_mul_hammingWeight, hwx]
        have hdt_le : d + t0 ≤ m := by simp only [mem_range] at ht0; omega
        rw [Nat.cast_sub hdt_le]; push_cast
        linarith [show 2 * (m : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 2 * m ≤ n by omega),
          Nat.le_ceil (Real.sqrt (2 * (k : ℝ) * (n : ℝ))), Nat.cast_nonneg (α := ℝ) t0]
      rw [ite_eq_left hwx, ite_eq_left hsign]
    · push Not at hex
      rw [Finset.sum_eq_zero fun t ht ↦ by simp [hex t ht]]
      split_ifs <;> simp [ENNReal.toReal_nonneg]
  have hterm_lb : ∀ t ∈ range (s + 1),
      (1 / (4 * Real.sqrt (n : ℝ))) * Real.exp (-(192 * (k : ℝ))) ≤
        (n.choose (m - (d + t)) : ℝ) / (2 : ℝ) ^ n := fun t ht ↦ by
    have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hratio := choose_ratio_ge_exp (d + t) (by omega) (by omega)
      (hlow_all.1.trans (Nat.mul_le_mul_left 32 (by omega)))
    have hdt_le : ((d + t : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) * (n : ℝ)) :=
      (by exact_mod_cast (show d + t ≤ d + s by omega) :
        ((d + t : ℕ) : ℝ) ≤ ((d + s : ℕ) : ℝ)).trans hds_le
    have hexp_le : 32 * ((d + t : ℕ) : ℝ) * (((d + t : ℕ) : ℝ) + 1) / (n : ℝ) ≤ 192 * (k : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have hprod_le : ((d + t : ℕ) : ℝ) * (((d + t : ℕ) : ℝ) + 1) ≤
          (2 * Real.sqrt ((k : ℝ) * (n : ℝ))) * (3 * Real.sqrt ((k : ℝ) * (n : ℝ))) :=
        mul_le_mul hdt_le (by linarith) (by positivity) (by positivity)
      nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) * (n : ℝ))]
    have hcm_pos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    calc _ ≤ ((n.choose m : ℝ) / (2 : ℝ) ^ n) *
            Real.exp (-(32 * ((d + t : ℕ) : ℝ) * (((d + t : ℕ) : ℝ) + 1) / (n : ℝ))) :=
          mul_le_mul (central_choose_div_two_pow (by omega)) (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_pos _).le (by positivity)
      _ ≤ ((n.choose m : ℝ) / (2 : ℝ) ^ n) * ((n.choose (m - (d + t)) : ℝ) / (n.choose m : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = _ := by field_simp [hcm_pos.ne']
  have hsum_lb : (1 / 32 : ℝ) * Real.exp (-(192 * (k : ℝ))) ≤
      ∑ t ∈ range (s + 1), (n.choose (m - (d + t)) : ℝ) / (2 : ℝ) ^ n := by
    calc (1 / 32 : ℝ) * Real.exp (-(192 * (k : ℝ)))
        = (Real.sqrt (n : ℝ) / 8) *
            ((1 / (4 * Real.sqrt (n : ℝ))) * Real.exp (-(192 * (k : ℝ)))) := by
          have : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
          field_simp [this.ne']; ring
      _ ≤ ((s + 1 : ℕ) : ℝ) * ((1 / (4 * Real.sqrt (n : ℝ))) * Real.exp (-(192 * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
      _ = ∑ _t ∈ range (s + 1), (1 / (4 * Real.sqrt (n : ℝ))) * Real.exp (-(192 * (k : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hterm_lb
  have h2pow : (2 : ℝ) ^ (-(400 * (k : ℝ))) ≤ (1 / 32 : ℝ) * Real.exp (-(192 * (k : ℝ))) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      by_contra hlt; push Not at hlt
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hlt.le 2]
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have h32 : (1 / 32 : ℝ) = Real.exp (-(5 * Real.log 2)) := by
      rw [Real.exp_neg, show (5 : ℝ) * Real.log 2 = ((5 : ℕ) : ℝ) * Real.log 2 by norm_num,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_num
    rw [Real.rpow_def_of_pos (by norm_num), h32, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
  exact h2pow.trans (hsum_lb.trans hge_sum)

/-! ### 3. Block Threshold-of-Thresholds, Block Product PMF, and ROBP Gadget -/

/-- Extract the `j`-th contiguous `m`-bit block of `x : Fin n → Bool`. -/
@[expose]
def blockSlice {n B m : ℕ} (hBm : B * m ≤ n) (x : Fin n → Bool) (j : Fin B) : Fin m → Bool :=
  fun i ↦ x ⟨j.val * m + i.val, by have := j.isLt; have := i.isLt; nlinarith⟩

/-- Number of `false` (`+1`) bits in a block `y : Fin m → Bool`. -/
@[expose]
def falseCount {m : ℕ} (y : Fin m → Bool) : ℕ :=
  (univ.filter fun i : Fin m ↦ y i = false).card

theorem signSum_eq_two_mul_falseCount_sub {m : ℕ} (y : Fin m → Bool) :
    signSum y = 2 * (falseCount y : ℝ) - (m : ℝ) := by
  rw [signSum_eq_sub_two_mul_hammingWeight]
  have hcard : hammingWeight y + falseCount y = m := by
    rw [hammingWeight_eq]; unfold falseCount
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin m))) (fun i ↦ y i = true)
    rw [show univ.filter (fun i : Fin m ↦ ¬ y i = true) =
        univ.filter (fun i : Fin m ↦ y i = false) by
      ext i; simp only [mem_filter, mem_univ, true_and]; cases y i <;> simp,
      Finset.card_univ, Fintype.card_fin] at hpart
    exact hpart
  linarith [show (hammingWeight y : ℝ) + (falseCount y : ℝ) = (m : ℝ) by exact_mod_cast hcard]

/-- Threshold-of-thresholds on `B` contiguous `m`-bit blocks: returns `true` iff at least `τ_out`
of the `B` blocks have at least `τ_in` coordinates equal to `false` (`+1`). -/
@[expose]
def blockThresholdOfThresholds (n B m : ℕ) (hBm : B * m ≤ n) (τ_in τ_out : ℕ)
    (x : Fin n → Bool) : Bool :=
  decide (τ_out ≤ (univ.filter fun j : Fin B ↦ τ_in ≤ falseCount (blockSlice hBm x j)).card)

private def blockDecompEquiv {n B m : ℕ} (hBm : B * m ≤ n) :
    (Fin n → Bool) ≃ (Fin B → Fin m → Bool) × (Fin (n - B * m) → Bool) where
  toFun x := (blockSlice hBm x, fun i ↦ x ⟨B * m + i.val, by omega⟩)
  invFun p i :=
    if h : i.val < B * m then
      have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at h
      p.1 ⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr h⟩ ⟨i.val % m, Nat.mod_lt _ hm⟩
    else p.2 ⟨i.val - B * m, by omega⟩
  left_inv x := by
    ext i; dsimp only; split_ifs with h
    · simp only [blockSlice]; congr 1; exact Fin.ext (Nat.div_add_mod' i.val m)
    · congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := Prod.ext (funext fun j ↦ funext fun i ↦ by
    have hlt : j.val * m + i.val < B * m := by have := j.isLt; have := i.isLt; nlinarith
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    simp only [blockSlice, dite_eq_left hlt]
    have h1 : (⟨(j.val * m + i.val) / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩ : Fin B) = j :=
      Fin.ext (by dsimp only; rw [mul_comm j.val m, Nat.mul_add_div hm,
        Nat.div_eq_of_lt i.isLt, add_zero])
    have h2 : (⟨(j.val * m + i.val) % m, Nat.mod_lt _ hm⟩ : Fin m) = i :=
      Fin.ext (by dsimp only; rw [mul_comm j.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt])
    rw [h1, h2])
    (funext fun i ↦ by
      dsimp only; rw [dite_eq_right (by omega)]
      rw [show (⟨B * m + i.val - B * m, by omega⟩ : Fin (n - B * m)) = i from
        Fin.ext (Nat.add_sub_cancel_left _ _)])

/-- Product distribution on `Fin n → Bool` drawing `B` independent `m`-bit blocks from `D₀` and
independent uniform padding on the remaining `n - B * m` bits. -/
noncomputable def blockProductPMF (n B m : ℕ) (hBm : B * m ≤ n) (D₀ : PMF (Fin m → Bool)) :
    PMF (Fin n → Bool) :=
  PMF.ofFintype
    (fun x ↦ (∏ j : Fin B, D₀ (blockSlice hBm x j)) * ((2 : ℝ≥0∞) ^ (n - B * m))⁻¹) <| by
    rw [← (blockDecompEquiv hBm).symm.sum_comp, Fintype.sum_prod_type]
    have hrew : ∀ (y : Fin B → Fin m → Bool) (z : Fin (n - B * m) → Bool),
        (∏ j : Fin B, D₀ (blockSlice hBm ((blockDecompEquiv hBm).symm (y, z)) j)) =
          ∏ j : Fin B, D₀ (y j) := fun y z ↦ Finset.prod_congr rfl fun j _ ↦
      congrArg D₀ (congrFun (congrArg Prod.fst ((blockDecompEquiv hBm).apply_symm_apply (y, z))) j)
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpad : ((2 : ℕ) ^ (n - B * m)) • ((2 : ℝ≥0∞) ^ (n - B * m))⁻¹ = 1 := by
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)
    simp_rw [hpad, mul_one, ← Fintype.prod_sum]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]; exact D₀.tsum_coe

theorem blockProductPMF_apply_toReal {n B m : ℕ} (hBm : B * m ≤ n) (D₀ : PMF (Fin m → Bool))
    (x : Fin n → Bool) :
    (blockProductPMF n B m hBm D₀ x).toReal =
      (∏ j : Fin B, (D₀ (blockSlice hBm x j)).toReal) * ((2 : ℝ) ^ (n - B * m))⁻¹ := by
  simp only [blockProductPMF, PMF.ofFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

theorem blockProductPMF_uniformPMF {n B m : ℕ} (hBm : B * m ≤ n) :
    blockProductPMF n B m hBm (uniformPMF m) = uniformPMF n := by
  ext x
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (blockProductPMF n B m hBm (uniformPMF m)) x),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (uniformPMF n) x)]
  congr 1
  rw [blockProductPMF_apply_toReal, uniformPMF_apply_toReal]
  simp only [uniformPMF_apply_toReal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [inv_pow, ← mul_inv, ← pow_mul, ← pow_add, mul_comm m B, Nat.add_sub_of_le hBm]

private lemma card_filter_lt_succ {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (r : ℕ)
    (hr : r < N) :
    (univ.filter fun i : Fin N ↦ i.val < r + 1 ∧ P i).card =
      (univ.filter fun i : Fin N ↦ i.val < r ∧ P i).card + if P ⟨r, hr⟩ then 1 else 0 := by
  set S0 := univ.filter fun i : Fin N ↦ i.val < r ∧ P i
  set S1 := univ.filter fun i : Fin N ↦ i.val < r + 1 ∧ P i
  by_cases hP : P ⟨r, hr⟩
  · have hins : S1 = insert ⟨r, hr⟩ S0 := by
      ext i; simp only [S1, S0, mem_filter, mem_univ, true_and, mem_insert]
      exact ⟨fun ⟨_h1, h2⟩ ↦
          if heq : i.val = r then Or.inl (Fin.ext heq) else Or.inr ⟨by omega, h2⟩,
        fun h ↦ h.elim (fun h ↦ h ▸ ⟨Nat.lt_succ_self _, hP⟩)
          fun ⟨_h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    rw [ite_eq_left hP, hins, Finset.card_insert_of_notMem (by simp [S0])]
  · have heq : S1 = S0 := by
      ext i; simp only [S1, S0, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_h1, h2⟩ ↦ ⟨by
        have hne : i.val ≠ r := fun h ↦ hP ((Fin.ext h : i = ⟨r, hr⟩) ▸ h2); omega, h2⟩,
        fun ⟨_h1, h2⟩ ↦ ⟨by omega, h2⟩⟩
    rw [ite_eq_right hP, add_zero, heq]

/-- **ROBP gadget** (for Corollary 11): `blockThresholdOfThresholds` is computable in sign
semantics by a read-once branching program of width `(B + 1) * (m + 1)`. -/
theorem computableByReadOnceBP_blockThresholdOfThresholds (n B m : ℕ) (hBm : B * m ≤ n)
    (τ_in τ_out : ℕ) :
    ComputableByReadOnceBP ((B + 1) * (m + 1))
      (fun x ↦ signVal (blockThresholdOfThresholds n B m hBm τ_in τ_out x)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hconst : (fun x : Fin n → Bool ↦
        signVal (blockThresholdOfThresholds n B 0 hBm τ_in τ_out x)) =
        fun _ ↦ signVal (decide (τ_out ≤ if τ_in ≤ 0 then B else 0)) := by
      ext x; congr 1; unfold blockThresholdOfThresholds falseCount
      have h0 : ∀ j : Fin B, (univ.filter fun i : Fin 0 ↦ blockSlice hBm x j i = false).card = 0 :=
        fun _ ↦ by simp
      simp only [h0]; by_cases hτ : τ_in ≤ 0 <;> simp [hτ]
    rw [hconst]; exact (computableByReadOnceBP_const n _).mono (by omega)
  · let e := finProdFinEquiv (m := B + 1) (n := m + 1)
    let step : Fin n → Fin ((B + 1) * (m + 1)) → Bool → Fin ((B + 1) * (m + 1)) :=
      fun t s b ↦
        if t.val < B * m then
          let p := (e.symm s).1.val; let c := (e.symm s).2.val
          let c' := c + if b = false then 1 else 0
          if t.val % m + 1 = m then
            e (⟨min B (p + if τ_in ≤ c' then 1 else 0), Nat.lt_succ_of_le (min_le_left _ _)⟩,
              ⟨0, Nat.succ_pos m⟩)
          else e (⟨p, (e.symm s).1.isLt⟩, ⟨min m c', Nat.lt_succ_of_le (min_le_left _ _)⟩)
        else s
    let P : ReadOnceProgram n (Fin ((B + 1) * (m + 1))) Bool :=
      ⟨e (⟨0, Nat.succ_pos B⟩, ⟨0, Nat.succ_pos m⟩), step,
        fun s ↦ decide (τ_out ≤ (e.symm s).1.val)⟩
    refine ⟨Equiv.refl _, P, fun x ↦ ?_⟩
    have hfold : ∀ (k : ℕ) (hk : k ≤ n),
        let st := Fin.foldl k
          (fun q (j : Fin k) ↦ P.step (j.castLE hk) q (x (j.castLE hk))) P.start
        let k' := min k (B * m)
        (e.symm st).1.val = (univ.filter fun j : Fin B ↦
          j.val < k' / m ∧ τ_in ≤ falseCount (blockSlice hBm x j)).card ∧
        (e.symm st).2.val = if hq : k' / m < B then (univ.filter fun i : Fin m ↦
          i.val < k' % m ∧ blockSlice hBm x ⟨k' / m, hq⟩ i = false).card else 0 := by
      intro k hk; induction k with
      | zero => simp [P, e]
      | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
        rw [Fin.foldl_succ_last]
        set st₀ := Fin.foldl k (fun q (j : Fin k) ↦
          P.step (j.castLE (Nat.le_of_succ_le hk)) q (x (j.castLE (Nat.le_of_succ_le hk)))) P.start
        change (e.symm (step ⟨k, hk⟩ st₀ (x ⟨k, hk⟩))).1.val = _ ∧
          (e.symm (step ⟨k, hk⟩ st₀ (x ⟨k, hk⟩))).2.val = _
        by_cases hlt : k < B * m
        · rw [Nat.min_eq_left hlt.le] at ih1 ih2; rw [Nat.min_eq_left hlt]
          have hqB : k / m < B := (Nat.div_lt_iff_lt_mul hm_pos).mpr hlt
          have hrm : k % m < m := Nat.mod_lt k hm_pos
          simp only [hqB, ↓reduceDIte] at ih2
          have hb_eq : blockSlice hBm x ⟨k / m, hqB⟩ ⟨k % m, hrm⟩ = x ⟨k, hk⟩ := by
            simp only [blockSlice]; congr 1; exact Fin.ext (Nat.div_add_mod' k m)
          have hc'_eq : (e.symm st₀).2.val + (if x ⟨k, hk⟩ = false then 1 else 0) =
              (univ.filter fun i : Fin m ↦
                i.val < k % m + 1 ∧ blockSlice hBm x ⟨k / m, hqB⟩ i = false).card := by
            rw [ih2, card_filter_lt_succ _ (k % m) hrm, hb_eq]
          have hc'_le : (e.symm st₀).2.val + (if x ⟨k, hk⟩ = false then 1 else 0) ≤ m := by
            rw [hc'_eq]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
          dsimp only [step]; rw [ite_eq_left hlt]
          by_cases hend : k % m + 1 = m
          · rw [ite_eq_left hend]
            have hdiv1 : (k + 1) / m = k / m + 1 := by
              rw [show k + 1 = m * (k / m + 1) by linarith [Nat.div_add_mod k m],
                Nat.mul_div_right _ hm_pos]
            have hmod1 : (k + 1) % m = 0 := by
              rw [show k + 1 = m * (k / m + 1) by linarith [Nat.div_add_mod k m], Nat.mul_mod_right]
            have hfull : (e.symm st₀).2.val + (if x ⟨k, hk⟩ = false then 1 else 0) =
                falseCount (blockSlice hBm x ⟨k / m, hqB⟩) := by
              rw [hc'_eq, hend]; unfold falseCount; congr 1; ext i; simp
            have hp'_eq : (e.symm st₀).1.val +
                (if τ_in ≤ (e.symm st₀).2.val + (if x ⟨k, hk⟩ = false then 1 else 0)
                  then 1 else 0) =
                (univ.filter fun j : Fin B ↦
                  j.val < k / m + 1 ∧ τ_in ≤ falseCount (blockSlice hBm x j)).card := by
              rw [ih1, hfull, card_filter_lt_succ _ (k / m) hqB]
            have hp'_le : (e.symm st₀).1.val +
                (if τ_in ≤ (e.symm st₀).2.val + (if x ⟨k, hk⟩ = false then 1 else 0)
                  then 1 else 0) ≤ B := by
              rw [hp'_eq]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin B)
            simp only [e.symm_apply_apply, hdiv1, hmod1, Nat.not_lt_zero, false_and,
              Finset.filter_false, Finset.card_empty, dite_eq_ite, ite_self, and_true]
            rw [min_eq_right hp'_le, hp'_eq]
          · rw [ite_eq_right hend]
            have hrm1 : k % m + 1 < m := by omega
            have hkm_eq : k + 1 = m * (k / m) + (k % m + 1) := by
              have := Nat.div_add_mod k m; omega
            have hdiv1 : (k + 1) / m = k / m := by
              rw [hkm_eq, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hrm1, add_zero]
            have hmod1 : (k + 1) % m = k % m + 1 := by
              rw [hkm_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm1]
            simp only [e.symm_apply_apply, hdiv1, hmod1, hqB, ↓reduceDIte]
            exact ⟨ih1, by rw [min_eq_right hc'_le, hc'_eq]⟩
        · rw [Nat.min_eq_right (by omega)] at ih1 ih2
          rw [Nat.min_eq_right (by omega)]; dsimp only [step]; rw [ite_eq_right hlt]; exact ⟨ih1,
            ih2⟩
    have hfinal := (hfold n le_rfl).1
    rw [Nat.min_eq_right hBm, Nat.mul_div_left B hm_pos, show (univ.filter fun j : Fin B ↦
      j.val < B ∧ τ_in ≤ falseCount (blockSlice hBm x j)) =
      univ.filter fun j : Fin B ↦ τ_in ≤ falseCount (blockSlice hBm x j) by ext j; simp] at hfinal
    have hfin : (e.symm (P.finalState x)).1.val =
        (univ.filter fun j : Fin B ↦ τ_in ≤ falseCount (blockSlice hBm x j)).card := hfinal
    simp only [ReadOnceProgram.eval, Equiv.coe_refl, Function.comp_id]
    change signVal (decide (τ_out ≤ (e.symm (P.finalState x)).1.val)) =
      signVal (blockThresholdOfThresholds n B m hBm τ_in τ_out x)
    rw [hfin]; rfl

/-! ### 4. Constant-Depth Unbounded-Fan-In Circuit (`AC⁰`) Gadget & Chebyshev Amplification -/

/-- Every Boolean function `g : (Fin m → Bool) → Bool` is computed by a depth-`≤ 3` unbounded-fan-in
DNF circuit of size at most `2 * m + 2 ^ m + 2`. -/
theorem exists_dnf_circuit {m : ℕ} (g : (Fin m → Bool) → Bool) :
    ∃ cir : Circuit Unbounded.signature m 1,
      cir.Computes Unbounded.interpretation (single g) ∧
      cir.depth ≤ 3 ∧
      cir.size ≤ 2 * m + 2 ^ m + 2 := by
  let φ := Signature.Hom.id Unbounded.signature
  let litCirc : Fin (2 * m) → Circuit Unbounded.signature m 1 := fun idx ↦
    if h : idx.val < m then Circuit.wiring Unbounded.signature fun _ ↦ ⟨idx.val, h⟩
    else Unbounded.notCircuit φ (Circuit.wiring Unbounded.signature fun _ ↦ ⟨idx.val - m, by omega⟩)
  let litLayer : Circuit Unbounded.signature m (2 * m) := Circuit.pi litCirc
  have hpos : ∀ (x : BitString m) (i : Fin m),
      litLayer.eval Unbounded.interpretation x ⟨i.val, by omega⟩ = x i := fun x i ↦ by
    simp [litLayer, litCirc, i.isLt]
  have hneg : ∀ (x : BitString m) (i : Fin m),
      litLayer.eval Unbounded.interpretation x ⟨m + i.val, by omega⟩ = !(x i) := fun x i ↦ by
    simp only [litLayer, Circuit.eval_pi, litCirc, show ¬ (m + i.val < m) by omega, ↓reduceDIte,
      Unbounded.eval_notCircuit, Circuit.eval_wiring]
    rw [show (⟨m + i.val - m, by omega⟩ : Fin m) = i from
      Fin.ext (Nat.add_sub_cancel_left m i.val)]; rfl
  let truthList : List (Fin m → Bool) := (univ.filter fun a : Fin m → Bool ↦ g a = true).toList
  have hlen : truthList.length ≤ 2 ^ m := by
    rw [Finset.length_toList]; exact (Finset.card_le_univ _).trans_eq (by simp)
  let termCirc : Fin truthList.length → Circuit Unbounded.signature (2 * m) 1 := fun k ↦
    Circuit.oneGate (Unbounded.Op.and m) fun i : Fin m ↦
      if truthList[k] i then ⟨i.val, by omega⟩ else ⟨m + i.val, by omega⟩
  let orLayer : Circuit Unbounded.signature (2 * m) 1 :=
    (Circuit.oneGate (Unbounded.Op.or truthList.length) id).comp (Circuit.pi termCirc)
  refine ⟨orLayer.comp litLayer, fun x ↦ funext fun j ↦ ?_, ?_, ?_⟩
  · rw [Subsingleton.elim j 0, single_apply]; apply Bool.eq_iff_iff.mpr
    simp only [orLayer, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.interpretation_or,
      Circuit.eval_pi, termCirc, Unbounded.interpretation_and, id_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk⟩
      have hx : x = truthList[k] := by
        ext i; have hi := hk i
        by_cases ha : truthList[k] i = true
        · rw [ite_eq_left ha, hpos] at hi; rw [hi, ha]
        · rw [ite_eq_right ha, hneg] at hi; cases hx_i : x i <;> simp_all
      have hmem : x ∈ truthList := hx ▸ List.getElem_mem _
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    · intro hg
      have hmem : x ∈ truthList := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨mem_univ _, hg⟩)
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨idx, hidx⟩, fun i ↦ ?_⟩
      have hxi : (truthList[idx]'hidx) i = x i := congrFun hget i
      dsimp only [Fin.getElem_fin]
      by_cases hx : x i = true
      · simp [hxi, hx, hpos]
      · simp [hxi, hx, hneg]
  · have hlit_d : litLayer.depth ≤ 1 := Circuit.depth_pi_le _ fun idx ↦ by
      dsimp only [litCirc]; split_ifs
      · simp
      · exact (Unbounded.depth_notCircuit_le _).trans (by simp)
    have hor_d : orLayer.depth ≤ 2 := (Circuit.depth_comp_le _ _).trans <| by
      rw [Circuit.depth_oneGate]
      exact Nat.add_le_add_left (Circuit.depth_pi_le _ fun _ ↦ (Circuit.depth_oneGate _ _).le) 1
    exact (Circuit.depth_comp_le _ _).trans (by omega)
  · have hlit_s : litLayer.size ≤ 2 * m := by
      rw [Circuit.size_pi]
      calc ∑ idx : Fin (2 * m), (litCirc idx).size
          ≤ ∑ _idx : Fin (2 * m), 1 := Finset.sum_le_sum fun idx _ ↦ by
            dsimp only [litCirc]; split_ifs <;>
              simp [Unbounded.size_notCircuit, Circuit.size_wiring]
        _ = 2 * m := by simp
    have hor_s : orLayer.size ≤ 2 ^ m + 1 := by
      dsimp only [orLayer]
      rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
      simp only [termCirc, Circuit.size_oneGate, Unbounded.Op.arity, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]; omega
    rw [Circuit.size_comp]; omega

/-- **Constant-depth `AC⁰` gadget** (for Corollary 12): `blockThresholdOfThresholds` is computed
by an unbounded-fan-in circuit of constant depth `≤ 6` and size at most
`3 * (B * (2 ^ m + m) + 2 ^ B + B)`. -/
theorem exists_ac0_circuit_blockThresholdOfThresholds (n B m : ℕ) (hBm : B * m ≤ n)
    (τ_in τ_out : ℕ) :
    ∃ cir : Circuit Unbounded.signature n 1,
      cir.Computes Unbounded.interpretation
        (single (blockThresholdOfThresholds n B m hBm τ_in τ_out)) ∧
      cir.depth ≤ 6 ∧
      cir.size ≤ 3 * (B * (2 ^ m + m) + 2 ^ B + B) := by
  let g_in : (Fin m → Bool) → Bool := fun y ↦ decide (τ_in ≤ falseCount y)
  let g_out : (Fin B → Bool) → Bool :=
    fun z ↦ decide (τ_out ≤ (univ.filter fun j ↦ z j = true).card)
  obtain ⟨c_in, hcin_comp, hcin_d, hcin_s⟩ := exists_dnf_circuit g_in
  obtain ⟨c_out, hcout_comp, hcout_d, hcout_s⟩ := exists_dnf_circuit g_out
  let proj : Fin B → Circuit Unbounded.signature n m := fun j ↦
    Circuit.wiring Unbounded.signature fun i : Fin m ↦
      ⟨j.val * m + i.val, by have := j.isLt; have := i.isLt; nlinarith⟩
  let blockLayer : Circuit Unbounded.signature n B := Circuit.pi fun j ↦ c_in.comp (proj j)
  refine ⟨c_out.comp blockLayer, fun x ↦ funext fun idx ↦ ?_, ?_, ?_⟩
  · rw [Subsingleton.elim idx 0, single_apply, Circuit.eval_comp, hcout_comp, single_apply]
    have hblk : blockLayer.eval Unbounded.interpretation x =
        fun j : Fin B ↦ g_in (blockSlice hBm x j) := by
      ext j
      rw [Circuit.eval_pi]; dsimp only; rw [Circuit.eval_comp, hcin_comp, single_apply]
      rfl
    rw [hblk]; dsimp only [g_in, g_out]; simp [blockThresholdOfThresholds]
  · have hblk_d : blockLayer.depth ≤ 3 := Circuit.depth_pi_le _ fun j ↦
      (Circuit.depth_comp_le c_in (proj j)).trans (by simp [proj, hcin_d])
    exact (Circuit.depth_comp_le c_out blockLayer).trans (by omega)
  · have hblk_s : blockLayer.size ≤ B * (2 * m + 2 ^ m + 2) := by
      rw [Circuit.size_pi]
      calc ∑ j : Fin B, (c_in.comp (proj j)).size = B * c_in.size := by simp [proj]
        _ ≤ B * (2 * m + 2 ^ m + 2) := Nat.mul_le_mul_left B hcin_s
    rw [Circuit.size_comp]
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2B : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    nlinarith

private lemma expect_blockProductPMF_prod {n B m : ℕ} (hBm : B * m ≤ n) (D₀ : PMF (Fin m → Bool))
    (f : Fin B → (Fin m → Bool) → ℝ) :
    expect (blockProductPMF n B m hBm D₀) (fun x ↦ ∏ j : Fin B, f j (blockSlice hBm x j)) =
      ∏ j : Fin B, expect D₀ (f j) := by
  simp only [expect_eq, blockProductPMF_apply_toReal]
  rw [← (blockDecompEquiv hBm).symm.sum_comp, Fintype.sum_prod_type]
  have hslice : ∀ (y : Fin B → Fin m → Bool) (z : Fin (n - B * m) → Bool) (j : Fin B),
      blockSlice hBm ((blockDecompEquiv hBm).symm (y, z)) j = y j := fun y z j ↦
    congrFun (congrArg Prod.fst ((blockDecompEquiv hBm).apply_symm_apply (y, z))) j
  simp_rw [hslice]
  have hinner : ∀ y : Fin B → Fin m → Bool,
      ∑ _z : Fin (n - B * m) → Bool,
        ((∏ j : Fin B, (D₀ (y j)).toReal) * ((2 : ℝ) ^ (n - B * m))⁻¹) *
          (∏ j : Fin B, f j (y j)) = ∏ j : Fin B, (D₀ (y j)).toReal * f j (y j) := fun y ↦ by
    have hrearr :
        ((∏ j : Fin B, (D₀ (y j)).toReal) * ((2 : ℝ) ^ (n - B * m))⁻¹) *
          (∏ j : Fin B, f j (y j)) =
        (∏ j : Fin B, (D₀ (y j)).toReal * f j (y j)) * ((2 : ℝ) ^ (n - B * m))⁻¹ := by
      rw [Finset.prod_mul_distrib]; ring
    rw [Finset.sum_congr rfl fun _ _ ↦ hrearr]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ (n - B * m) ≠ 0 := by positivity
    field_simp [h2]
  simp_rw [hinner]; rw [Fintype.prod_sum]

private lemma expect_blockSum_sq_dev_le {n B m : ℕ} (hBm : B * m ≤ n) (D₀ : PMF (Fin m → Bool))
    (P : (Fin m → Bool) → Bool) :
    let p := prob D₀ (fun y ↦ P y = true)
    expect (blockProductPMF n B m hBm D₀)
      (fun x ↦ ((∑ j : Fin B, if P (blockSlice hBm x j) = true then (1 : ℝ) else 0) -
        (B : ℝ) * p) ^ 2) ≤ (B : ℝ) / 4 := by
  intro p
  let ind : (Fin m → Bool) → ℝ := fun y ↦ (if P y = true then (1 : ℝ) else 0) - p
  have hmean : expect D₀ ind = 0 := by
    change expect D₀ (fun y ↦ (if P y = true then (1 : ℝ) else 0) - p) = 0
    rw [expect_sub, expect_const]; exact sub_self p
  have hvar : expect D₀ (fun y ↦ ind y * ind y) ≤ 1 / 4 := by
    have hcongr : expect D₀ (fun y ↦ ind y * ind y) =
        expect D₀ (fun y ↦ (1 - 2 * p) * (if P y = true then (1 : ℝ) else 0) + p ^ 2) := by
      rw [expect_eq, expect_eq]; refine Finset.sum_congr rfl fun y _ ↦ congrArg _ ?_
      dsimp only [ind]; by_cases h : P y = true <;> simp [h] <;> ring
    rw [hcongr, expect_add, expect_const_mul, expect_const]
    change (1 - 2 * p) * p + p ^ 2 ≤ 1 / 4; nlinarith [sq_nonneg (p - 1 / 2)]
  have hexpand : ∀ x : Fin n → Bool,
      ((∑ j : Fin B, if P (blockSlice hBm x j) = true then (1 : ℝ) else 0) - (B : ℝ) * p) ^ 2 =
        ∑ j : Fin B, ∑ k : Fin B, ind (blockSlice hBm x j) * ind (blockSlice hBm x k) := fun x ↦ by
    have hsub : (∑ j : Fin B, if P (blockSlice hBm x j) = true then (1 : ℝ) else 0) - (B : ℝ) * p =
        ∑ j : Fin B, ind (blockSlice hBm x j) := by
      simp only [ind, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsub, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hlin : expect (blockProductPMF n B m hBm D₀)
      (fun x ↦ ((∑ j : Fin B, if P (blockSlice hBm x j) = true then (1 : ℝ) else 0) -
        (B : ℝ) * p) ^ 2) =
      ∑ j : Fin B, ∑ k : Fin B, expect (blockProductPMF n B m hBm D₀)
        (fun x ↦ ind (blockSlice hBm x j) * ind (blockSlice hBm x k)) := by
    simp only [expect_eq, hexpand, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hlin]
  have hpair : ∀ j k : Fin B,
      expect (blockProductPMF n B m hBm D₀)
        (fun x ↦ ind (blockSlice hBm x j) * ind (blockSlice hBm x k)) =
      if j = k then expect D₀ (fun y ↦ ind y * ind y) else 0 := fun j k ↦ by
    by_cases hjk : j = k
    · subst hjk; rw [ite_eq_left rfl]
      let f : Fin B → (Fin m → Bool) → ℝ := fun r y ↦ if r = j then ind y * ind y else 1
      have heq : expect (blockProductPMF n B m hBm D₀)
          (fun x ↦ ind (blockSlice hBm x j) * ind (blockSlice hBm x j)) =
          expect (blockProductPMF n B m hBm D₀)
            (fun x ↦ ∏ r : Fin B, f r (blockSlice hBm x r)) := by
        rw [expect_eq, expect_eq]; refine Finset.sum_congr rfl fun x _ ↦ congrArg _ ?_
        rw [Finset.prod_eq_single j (fun r _ hr ↦ by simp [f, hr]) (fun h ↦ absurd (mem_univ j) h)]
        simp [f]
      rw [heq, expect_blockProductPMF_prod, Finset.prod_eq_single j
        (fun r _ hr ↦ by simp [f, hr, expect_const]) (fun h ↦ absurd (mem_univ j) h)]
      simp [f]
    · rw [ite_eq_right hjk]
      let f : Fin B → (Fin m → Bool) → ℝ := fun r y ↦
        if r = j then ind y else if r = k then ind y else 1
      have heq : expect (blockProductPMF n B m hBm D₀)
          (fun x ↦ ind (blockSlice hBm x j) * ind (blockSlice hBm x k)) =
          expect (blockProductPMF n B m hBm D₀)
            (fun x ↦ ∏ r : Fin B, f r (blockSlice hBm x r)) := by
        rw [expect_eq, expect_eq]; refine Finset.sum_congr rfl fun x _ ↦ congrArg _ ?_
        rw [show ind (blockSlice hBm x j) * ind (blockSlice hBm x k) =
          ∏ r ∈ ({j, k} : Finset (Fin B)), f r (blockSlice hBm x r) by
            rw [Finset.prod_pair hjk]; simp [f, Ne.symm hjk]]
        refine Finset.prod_subset (subset_univ _) fun r _ hr ↦ ?_
        simp only [mem_insert, mem_singleton, not_or] at hr; simp [f, hr.1, hr.2]
      rw [heq, expect_blockProductPMF_prod]
      exact Finset.prod_eq_zero (mem_univ j) (by simp [f, hmean])
  simp only [hpair, Finset.sum_ite_eq, mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [Nat.cast_nonneg (α := ℝ) B]

private lemma chebyshev_tail_le {n B m : ℕ} (hBm : B * m ≤ n) (D₀ : PMF (Fin m → Bool))
    (P : (Fin m → Bool) → Bool) (E : (Fin n → Bool) → Prop) [DecidablePred E] {δ : ℝ}
    (hδ : 0 < δ) (hB : (B : ℝ) * δ ^ 2 ≥ 12)
    (hdev : ∀ x, E x → (B : ℝ) * δ / 2 ≤
      |(∑ j : Fin B, if P (blockSlice hBm x j) = true then (1 : ℝ) else 0) -
        (B : ℝ) * prob D₀ (fun y ↦ P y = true)|) :
    prob (blockProductPMF n B m hBm D₀) E ≤ 1 / 12 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by nlinarith
  have hhalf_pos : 0 < (B : ℝ) * δ / 2 := by positivity
  have hmarkov : ((B : ℝ) * δ / 2) ^ 2 * prob (blockProductPMF n B m hBm D₀) E ≤
      expect (blockProductPMF n B m hBm D₀)
        (fun x ↦ ((∑ j : Fin B, if P (blockSlice hBm x j) = true then (1 : ℝ) else 0) -
          (B : ℝ) * prob D₀ (fun y ↦ P y = true)) ^ 2) := by
    rw [prob_eq_expect, ← expect_const_mul]
    refine expect_mono _ fun x ↦ ?_
    by_cases hE : E x
    · rw [ite_eq_left hE, mul_one]
      calc ((B : ℝ) * δ / 2) ^ 2
          ≤ |(∑ j : Fin B, if P (blockSlice hBm x j) = true then (1 : ℝ) else 0) -
              (B : ℝ) * prob D₀ (fun y ↦ P y = true)| ^ 2 :=
            pow_le_pow_left₀ hhalf_pos.le (hdev x hE) 2
        _ = _ := sq_abs _
    · rw [ite_eq_right hE, mul_zero]; positivity
  have h1 := hmarkov.trans (expect_blockSum_sq_dev_le hBm D₀ P)
  have h2 : (B : ℝ) / 4 ≤ (1 / 12 : ℝ) * ((B : ℝ) * δ / 2) ^ 2 := by
    have : ((B : ℝ) * δ / 2) ^ 2 = (B : ℝ) * ((B : ℝ) * δ ^ 2) / 4 := by ring
    nlinarith
  nlinarith

/-- **Chebyshev amplification for block threshold-of-thresholds**: if a block distribution `D₀`
passes the inner threshold `τ_in` with probability `q` exceeding the uniform pass probability `p`
by at least `δ > 0`, and `B * δ² ≥ 12`, then there exists `τ_out` such that
`blockThresholdOfThresholds` distinguishes `blockProductPMF n B m hBm D₀` from `uniformPMF n`
by at least `1 / 3`. -/
theorem blockThresholdOfThresholds_chebyshev {n B m : ℕ} (hBm : B * m ≤ n) (τ_in : ℕ)
    (D₀ : PMF (Fin m → Bool)) {δ : ℝ} (hδ : 0 < δ)
    (hgap : prob D₀ (fun y ↦ τ_in ≤ falseCount y) -
      prob (uniformPMF m) (fun y ↦ τ_in ≤ falseCount y) ≥ δ)
    (hB : (B : ℝ) * δ ^ 2 ≥ 12) :
    ∃ τ_out : ℕ,
      prob (blockProductPMF n B m hBm D₀)
          (fun x ↦ blockThresholdOfThresholds n B m hBm τ_in τ_out x = true) -
        prob (uniformPMF n)
          (fun x ↦ blockThresholdOfThresholds n B m hBm τ_in τ_out x = true) ≥ 1 / 3 := by
  let P : (Fin m → Bool) → Bool := fun y ↦ decide (τ_in ≤ falseCount y)
  let p := prob (uniformPMF m) (fun y ↦ P y = true)
  let q := prob D₀ (fun y ↦ P y = true)
  have hp_eq : p = prob (uniformPMF m) (fun y ↦ τ_in ≤ falseCount y) := by
    dsimp only [p]; rw [prob_eq, prob_eq]; exact Finset.sum_congr rfl fun y _ ↦ by simp [P]
  have hq_eq : q = prob D₀ (fun y ↦ τ_in ≤ falseCount y) := by
    dsimp only [q]; rw [prob_eq, prob_eq]; exact Finset.sum_congr rfl fun y _ ↦ by simp [P]
  let mid : ℝ := (B : ℝ) * (p + q) / 2
  let τ_out : ℕ := Nat.ceil mid
  refine ⟨τ_out, ?_⟩
  let S : (Fin n → Bool) → ℝ := fun x ↦
    ∑ j : Fin B, if P (blockSlice hBm x j) = true then (1 : ℝ) else 0
  have hT_iff : ∀ x : Fin n → Bool,
      blockThresholdOfThresholds n B m hBm τ_in τ_out x = true ↔ mid ≤ S x := fun x ↦ by
    rw [blockThresholdOfThresholds, decide_eq_true_eq,
      show S x = ((univ.filter fun j : Fin B ↦ τ_in ≤ falseCount (blockSlice hBm x j)).card : ℝ)
        by simp [S, P, Finset.sum_boole]]
    exact Nat.ceil_le
  have hU_tail : prob (uniformPMF n)
      (fun x ↦ blockThresholdOfThresholds n B m hBm τ_in τ_out x = true) ≤ 1 / 12 := by
    rw [← blockProductPMF_uniformPMF hBm]
    refine chebyshev_tail_le hBm (uniformPMF m) P _ hδ hB fun x hT ↦ ?_
    have hge : mid ≤ S x := (hT_iff x).mp hT
    exact (show (B : ℝ) * δ / 2 ≤ S x - (B : ℝ) * p by
      have : mid - (B : ℝ) * p = (B : ℝ) * (q - p) / 2 := by dsimp [mid]; ring
      nlinarith).trans (le_abs_self _)
  have hD_tail : prob (blockProductPMF n B m hBm D₀)
      (fun x ↦ ¬ blockThresholdOfThresholds n B m hBm τ_in τ_out x = true) ≤ 1 / 12 := by
    refine chebyshev_tail_le hBm D₀ P _ hδ hB fun x hT ↦ ?_
    have hlt : S x < mid := lt_of_not_ge (mt (hT_iff x).mpr hT)
    exact (show (B : ℝ) * δ / 2 ≤ (B : ℝ) * q - S x by
      have : (B : ℝ) * q - mid = (B : ℝ) * (q - p) / 2 := by dsimp [mid]; ring
      nlinarith).trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  have hcomp : prob (blockProductPMF n B m hBm D₀)
      (fun x ↦ blockThresholdOfThresholds n B m hBm τ_in τ_out x = true) +
      prob (blockProductPMF n B m hBm D₀)
        (fun x ↦ ¬ blockThresholdOfThresholds n B m hBm τ_in τ_out x = true) = 1 := by
    rw [prob_eq_expect, prob_eq_expect, ← expect_add]
    rw [show (fun x : Fin n → Bool ↦
        (if blockThresholdOfThresholds n B m hBm τ_in τ_out x = true then (1 : ℝ) else 0) +
        (if ¬ blockThresholdOfThresholds n B m hBm τ_in τ_out x = true then (1 : ℝ) else 0)) =
        fun _ ↦ 1 by
          ext x; by_cases h : blockThresholdOfThresholds n B m hBm τ_in τ_out x = true <;> simp [h],
      expect_const]
  linarith

/-- Sign-expectation form of `blockThresholdOfThresholds_chebyshev`: under the same hypotheses,
`expect (uniformPMF n) (signVal ∘ T) - expect (blockProductPMF n B m hBm D₀) (signVal ∘ T) ≥
  1 / 3`. -/
theorem expect_signVal_blockThresholdOfThresholds_chebyshev {n B m : ℕ} (hBm : B * m ≤ n)
    (τ_in : ℕ) (D₀ : PMF (Fin m → Bool)) {δ : ℝ} (hδ : 0 < δ)
    (hgap : prob D₀ (fun y ↦ τ_in ≤ falseCount y) -
      prob (uniformPMF m) (fun y ↦ τ_in ≤ falseCount y) ≥ δ)
    (hB : (B : ℝ) * δ ^ 2 ≥ 12) :
    ∃ τ_out : ℕ,
      expect (uniformPMF n)
          (fun x ↦ signVal (blockThresholdOfThresholds n B m hBm τ_in τ_out x)) -
        expect (blockProductPMF n B m hBm D₀)
          (fun x ↦ signVal (blockThresholdOfThresholds n B m hBm τ_in τ_out x)) ≥ 1 / 3 := by
  obtain ⟨τ_out, hprob⟩ := blockThresholdOfThresholds_chebyshev hBm τ_in D₀ hδ hgap hB
  refine ⟨τ_out, ?_⟩
  have hsign : ∀ (D : PMF (Fin n → Bool)) (g : (Fin n → Bool) → Bool),
      expect D (fun x ↦ signVal (g x)) = 1 - 2 * prob D (fun x ↦ g x = true) := fun D g ↦ by
    rw [show (fun x : Fin n → Bool ↦ signVal (g x)) =
        fun x ↦ 1 - 2 * (if g x = true then (1 : ℝ) else 0) by
          ext x; cases g x <;> norm_num [signVal],
      expect_sub, expect_const, expect_const_mul]; rfl
  rw [hsign, hsign]; linarith

end Papers.lipics_ccc_2024_18
