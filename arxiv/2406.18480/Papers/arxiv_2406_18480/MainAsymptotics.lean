module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.WrightCircleMethod.Theorem
public import Papers.arxiv_2406_18480.BetaBounds
public import Papers.arxiv_2406_18480.GeneratingAsymptotics
public import Papers.arxiv_2406_18480.MinorArcBounds
public import Papers.arxiv_2406_18480.XiModularBounds

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Asymptotic Theorems and Resolution of the Hook-Length Bias Conjecture

This module applies Wright's circle method (`Asymptotics.wrightCircleMethod` and
`Asymptotics.wrightCircleMethod_orderZero`) with the Stolz-sector major-arc and minor-arc
estimates for $\Delta = 1$ from `XiModularBounds`, `GeneratingAsymptotics`, and `MinorArcBounds`
to establish the main asymptotic formulas for partition counts, total $t$-hook counts, and
average $t$-hook counts, and to resolve the Ballantine--Burson--Craig--Folsom--Wen and
Craig--Dawsey--Han hook-length bias conjecture.

## Main declarations

- **Total partition count asymptotics**: `card_oddDistincts_isBigO`,
  `card_oddDistincts_isEquivalent`, `card_selfConjugates_isEquivalent`.
- **Self-conjugate hook count asymptotics**: `scHookCount_isBigO`, `scHookCount_isEquivalent`.
- **Odd-distinct hook count asymptotics and $\beta_t^*$ properties**:
  `oddDistinctHookCount_isBigO`, `oddDistinctHookCount_isEquivalent`, `theorem2_part2`,
  `theorem2_part3`, `theorem2`.
- **Hook-length bias ratio and resolution of the conjecture**: `tendsto_hookCount_ratio`,
  `one_lt_gammaStar`, `eventually_oddDistinctHookCount_le_selfConjugateHookCount`, `theorem1`.
- **Average $t$-hook count asymptotics**: `avgSCHookCount_isEquivalent`,
  `avgOddDistinctHookCount_isEquivalent`.

## Source correspondence

Source file: `main.tex`:
- `\label{totalasymp}` (L809): `card_oddDistincts_isBigO`, `card_oddDistincts_isEquivalent`,
  `card_selfConjugates_isEquivalent`.
- `\label{theorem2}`(1) (L197, proof L795–796): `scHookCount_isBigO`, `scHookCount_isEquivalent`.
- `\label{theorem2}`(2)–(3) (L198–203, proof L796): `oddDistinctHookCount_isBigO`,
  `oddDistinctHookCount_isEquivalent`, `theorem2_part2`, `theorem2_part3`, `theorem2`.
- `\label{conj}` and `\label{theorem1}` (L179–191, L205): `tendsto_hookCount_ratio`,
  `one_lt_gammaStar`, `eventually_oddDistinctHookCount_le_selfConjugateHookCount`, `theorem1`.
- `\label{avgcor}` (L802–805, proof L807–812): `avgSCHookCount_isEquivalent`,
  `avgOddDistinctHookCount_isEquivalent`.

## Formalization Notes

- In Section 4.1 (`\label{circlemethod}`, L579–599), Ngo and Rhoades's formulation of Wright's
  circle method requires $N \ge 1$ so the main-term sum is nonempty and relies on the repaired
  Stolz-sector ($R_\Delta$ for $\Delta = 1$) and minor-arc bounds from `XiModularBounds`,
  `GeneratingAsymptotics`, and `MinorArcBounds`.
- In L205, the text writes $a_t^*(n) / b_t^*(n) \to 1 / (2 \beta_t^*)$ as $t \to \infty$ (a
  typographical slip for $n \to \infty$); `tendsto_hookCount_ratio` proves the $n \to \infty$
  limit $a_t^*(n) / b_t^*(n) \to \gamma_t^* = 1 / (2 \beta_t^*)$ for every $t \ge 1$.
- All main statements (`\label{totalasymp}`, and
  `\label{avgcor}`) hold verbatim as stated in the source.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_2406_18480

/-! ### Auxiliary Algebraic and Circle-Method Helpers -/

private lemma pi_sq_div_24_quarter_rpow :
    (Real.pi ^ 2 / 24) ^ (1 / 4 : ℝ) =
      Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ) / (2 * (3 : ℝ) ^ (1 / 4 : ℝ)) := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hpi2 : (Real.pi ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpi, Real.sqrt_eq_rpow]
    norm_num
  have h24 : (24 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = 2 * (3 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 24) (by norm_num : (0 : ℝ) ≤ 2),
      show (24 * 2 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * 3 by norm_num,
      Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h24_eq : (24 : ℝ) ^ (1 / 4 : ℝ) = 2 * (3 : ℝ) ^ (1 / 4 : ℝ) / (2 : ℝ) ^ (1 / 4 : ℝ) :=
    eq_div_of_mul_eq (Real.rpow_pos_of_pos two_pos _).ne' h24
  rw [Real.div_rpow (sq_nonneg Real.pi) (by norm_num : (0 : ℝ) ≤ 24), hpi2, h24_eq,
    div_div_eq_mul_div]

private lemma wrightCoeff_pi_sq_div_24_one_zero :
    Asymptotics.wrightCoeff (Real.pi ^ 2 / 24) 1 0 =
      (2 : ℝ) ^ (1 / 4 : ℝ) / (4 * (3 : ℝ) ^ (1 / 4 : ℝ)) := by
  have hA : 0 ≤ Real.pi ^ 2 / 24 := by positivity
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos three_pos _).ne'
  rw [Asymptotics.wrightCoeff_zero_right, Real.sqrt_eq_rpow, ← Real.rpow_mul hA,
    show (1 / 2 : ℝ) * ((1 : ℕ) - 1 / 2) = 1 / 4 by norm_num, pi_sq_div_24_quarter_rpow]
  field_simp [hspi, h3]
  ring

private lemma orderZero_prefactor_pi_sq_div_24 :
    1 / (2 * Real.sqrt Real.pi * (Real.pi ^ 2 / 24) ^ (1 / 4 : ℝ)) =
      (3 : ℝ) ^ (1 / 4 : ℝ) / (Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
  rw [pi_sq_div_24_quarter_rpow,
    show 2 * Real.sqrt Real.pi *
        (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ) / (2 * (3 : ℝ) ^ (1 / 4 : ℝ))) =
      (Real.sqrt Real.pi * Real.sqrt Real.pi) * (2 : ℝ) ^ (1 / 4 : ℝ) / (3 : ℝ) ^ (1 / 4 : ℝ)
      by ring,
    Real.mul_self_sqrt Real.pi_pos.le, one_div_div]

private lemma two_mul_sqrt_pi_sq_div_24_mul (n : ℕ) :
    2 * Real.sqrt ((Real.pi ^ 2 / 24) * (n : ℝ)) = Real.pi * Real.sqrt ((n : ℝ) / 6) := by
  have h1 : (Real.pi ^ 2 / 24) * (n : ℝ) = (Real.pi / 2) ^ 2 * ((n : ℝ) / 6) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

private lemma cexp_two_mul_sqrt_pi_sq_div_24_mul (n : ℕ) :
    Complex.exp (2 * (Real.sqrt ((Real.pi ^ 2 / 24) * (n : ℝ)) : ℂ)) =
      (Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) : ℂ) := by
  rw [show (2 : ℂ) * (Real.sqrt ((Real.pi ^ 2 / 24) * (n : ℝ)) : ℂ) =
      ((2 * Real.sqrt ((Real.pi ^ 2 / 24) * (n : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp, two_mul_sqrt_pi_sq_div_24_mul]

private lemma norm_cexp_neg_lt_one {z : ℂ} (hz : 0 < z.re) : ‖Complex.exp (-z)‖ < 1 := by
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)

private lemma cexp_neg_nat_mul (n : ℕ) (z : ℂ) :
    Complex.exp (-z) ^ n = Complex.exp (-(n : ℂ) * z) := by
  rw [← Complex.exp_nat_mul]; congr 1; ring

private lemma inv_mul_cexp_mul_cexp_neg_div_mul_inv_xiPsi {z : ℂ} (hz : z ≠ 0) :
    z⁻¹ * Complex.exp (((Real.pi ^ 2 / 24 : ℝ) : ℂ) / z) *
      (z * Complex.exp (-z / 24)) * (xiPsi z)⁻¹ = 1 := by
  have hexp :
      Complex.exp (((Real.pi ^ 2 / 24 : ℝ) : ℂ) / z) * Complex.exp (-z / 24) = xiPsi z := by
    rw [xiPsi_def, ← Complex.exp_add]
    congr 1; push_cast; ring
  calc z⁻¹ * Complex.exp (((Real.pi ^ 2 / 24 : ℝ) : ℂ) / z) *
        (z * Complex.exp (-z / 24)) * (xiPsi z)⁻¹
      = (z⁻¹ * z) * (Complex.exp (((Real.pi ^ 2 / 24 : ℝ) : ℂ) / z) *
          Complex.exp (-z / 24)) * (xiPsi z)⁻¹ := by ring
    _ = 1 * xiPsi z * (xiPsi z)⁻¹ := by rw [inv_mul_cancel₀ hz, hexp]
    _ = 1 := by rw [one_mul, mul_inv_cancel₀ (xiPsi_ne_zero z)]

private lemma cexp_neg_div_24_sub_one_isBigO (s : Set ℂ) :
    (fun z : ℂ ↦ Complex.exp (-z / 24) - 1) =O[𝓝[s] 0] fun z : ℂ ↦ ‖z‖ := by
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z / 24)) (-1 / 24 : ℂ) 0 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (-1 / 24 : ℂ) * z) (-1 / 24 : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (-1 / 24 : ℂ)
    simpa [show ∀ z : ℂ, (-1 / 24 : ℂ) * z = -z / 24 from fun z ↦ by ring] using hlin.cexp
  have hO : (fun z : ℂ ↦ Complex.exp (-z / 24) - 1) =O[𝓝 (0 : ℂ)] fun z : ℂ ↦ ‖z‖ :=
    (hd.isBigO_sub.trans (Asymptotics.IsBigO.of_bound 1
      (Filter.Eventually.of_forall fun _ ↦ by simp))).congr_left fun _ ↦ by simp
  exact hO.mono nhdsWithin_le_nhds

private lemma mul_cexp_neg_div_24_sub_isBigO {s : Set ℂ} {W : ℂ → ℂ} {a₀ : ℂ}
    (hW : (fun z : ℂ ↦ W z - a₀) =O[𝓝[s] 0] fun z : ℂ ↦ ‖z‖) :
    (fun z : ℂ ↦ W z * Complex.exp (-z / 24) - a₀) =O[𝓝[s] 0] fun z : ℂ ↦ ‖z‖ := by
  have hE1 : (fun z : ℂ ↦ Complex.exp (-z / 24) - 1) =O[𝓝[s] 0] fun z : ℂ ↦ ‖z‖ :=
    cexp_neg_div_24_sub_one_isBigO s
  have hE_bdd : (fun z : ℂ ↦ Complex.exp (-z / 24)) =O[𝓝[s] 0] fun _ : ℂ ↦ (1 : ℝ) :=
    ((Continuous.continuousAt (by fun_prop) :
      ContinuousAt (fun z : ℂ ↦ Complex.exp (-z / 24)) 0).isBigO_one ℝ).mono nhdsWithin_le_nhds
  have h1 : (fun z : ℂ ↦ (W z - a₀) * Complex.exp (-z / 24)) =O[𝓝[s] 0] fun z : ℂ ↦ ‖z‖ := by
    simpa using hW.mul hE_bdd
  have h2 : (fun z : ℂ ↦ a₀ * (Complex.exp (-z / 24) - 1)) =O[𝓝[s] 0] fun z : ℂ ↦ ‖z‖ :=
    hE1.const_mul_left a₀
  exact (h1.add h2).congr_left fun _ ↦ by ring

private lemma inv_xiPsi_mul_xi_sub_one_isBigO {Δ : ℝ} (hΔ : 0 < Δ) (R : ℕ) :
    (fun z : ℂ ↦ (xiPsi z)⁻¹ * xi (Complex.exp (-z)) - 1)
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ Δ * z.re}] 0]
      fun z : ℂ ↦ ‖z‖ ^ R := by
  refine (xi_major_arc_isBigO hΔ R).congr_left fun z ↦ ?_
  rw [xiPsi_def, ← Complex.exp_neg, xi_def]
  congr 3; ring

private lemma minor_arc_mul_xi_bound {F R : ℂ → ℂ}
    (hFR : ∀ z : ℂ, 0 < z.re → F (Complex.exp (-z)) = R z * xi (Complex.exp (-z)))
    (hR : ∃ C > 0, ∃ k : ℕ, ∀ z : ℂ, 0 < z.re → z.re ≤ 1 → ‖R z‖ ≤ C / z.re ^ k) :
    ∃ C_min ≥ 0, ∃ c_min > 0, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      1 * y ≤ |t| →
        ‖F (Complex.exp (-((y : ℂ) + (t : ℂ) * Complex.I)))‖ ≤
          C_min * Real.exp ((Real.pi ^ 2 / 24 - c_min) / y) := by
  obtain ⟨C_R, hCR, k, hR_bd⟩ := hR
  obtain ⟨C_ξ, hCξ, ε, hε, hξ_bd⟩ := xi_minor_arc_exp_bound zero_lt_one
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  set C_min : ℝ := C_R * C_ξ * ((k.factorial : ℝ) / δ ^ k)
  refine ⟨C_min, by positivity, δ, hδ, ?_⟩
  filter_upwards [hξ_bd, Ioc_mem_nhdsGT zero_lt_one] with y hy_ξ ⟨hy_pos, hy_le1⟩ t ht hΔy
  set z : ℂ := (y : ℂ) + (t : ℂ) * Complex.I
  have hz_re : z.re = y := by simp [z]
  have hR_z : ‖R z‖ ≤ C_R / y ^ k := by
    simpa only [hz_re] using hR_bd z (by rwa [hz_re]) (by rwa [hz_re])
  have hξ_z : ‖xi (Complex.exp (-z))‖ ≤ C_ξ * Real.exp ((Real.pi ^ 2 / 24 - ε) / y) := by
    simpa only [z, xi_def] using hy_ξ t ht hΔy
  have hpow_exp : (1 / y ^ k) * Real.exp (-δ / y) ≤ (k.factorial : ℝ) / δ ^ k := by
    have hpow := Real.pow_div_factorial_le_exp (δ / y) (by positivity) k
    rw [div_pow] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-δ / y)).le
    have hexp1 : Real.exp (δ / y) * Real.exp (-δ / y) = 1 := by
      rw [← Real.exp_add, show δ / y + -δ / y = 0 by ring, Real.exp_zero]
    rw [hexp1] at hmul
    have hfac_pos : 0 < δ ^ k / (k.factorial : ℝ) := by positivity
    have hrew : δ ^ k / y ^ k / (k.factorial : ℝ) * Real.exp (-δ / y) =
        (δ ^ k / (k.factorial : ℝ)) * ((1 / y ^ k) * Real.exp (-δ / y)) := by ring
    rw [hrew] at hmul
    have hdiv : (1 / y ^ k) * Real.exp (-δ / y) ≤ 1 / (δ ^ k / (k.factorial : ℝ)) := by
      rw [le_div_iff₀' hfac_pos]; exact hmul
    rwa [one_div_div] at hdiv
  have hexp_split :
      Real.exp ((Real.pi ^ 2 / 24 - ε) / y) =
        Real.exp (-δ / y) * Real.exp ((Real.pi ^ 2 / 24 - δ) / y) := by
    rw [← Real.exp_add]
    congr 1; dsimp only [δ]; ring
  rw [hFR z (by rwa [hz_re]), norm_mul]
  calc ‖R z‖ * ‖xi (Complex.exp (-z))‖
      ≤ (C_R / y ^ k) * (C_ξ * Real.exp ((Real.pi ^ 2 / 24 - ε) / y)) :=
        mul_le_mul hR_z hξ_z (norm_nonneg _) (by positivity)
    _ = C_R * C_ξ * ((1 / y ^ k) * Real.exp (-δ / y)) *
          Real.exp ((Real.pi ^ 2 / 24 - δ) / y) := by
        rw [hexp_split]; ring
    _ ≤ C_R * C_ξ * ((k.factorial : ℝ) / δ ^ k) *
          Real.exp ((Real.pi ^ 2 / 24 - δ) / y) := by
        gcongr
    _ = C_min * Real.exp ((Real.pi ^ 2 / 24 - δ) / y) := rfl

private lemma isBigO_real_of_complex {f g : ℕ → ℝ}
    (h : (fun n : ℕ ↦ (f n : ℂ)) =O[Filter.atTop] g) :
    f =O[Filter.atTop] g := by
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun n hn ↦ by simpa only [Complex.norm_real] using hn⟩

private lemma isEquivalent_of_isBigO_rpow_sub_half {f : ℕ → ℝ} {c₀ p B : ℝ} (hc₀ : c₀ ≠ 0)
    (hO : (fun n : ℕ ↦ f n - c₀ * (n : ℝ) ^ p * Real.exp (B * Real.sqrt ((n : ℝ) / 6)))
      =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (p - 1 / 2) * Real.exp (B * Real.sqrt ((n : ℝ) / 6)))) :
    Asymptotics.IsEquivalent Filter.atTop f
      (fun n : ℕ ↦ c₀ * (n : ℝ) ^ p * Real.exp (B * Real.sqrt ((n : ℝ) / 6))) := by
  refine hO.trans_isLittleO ((Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hne : c₀ * (n : ℝ) ^ p * Real.exp (B * Real.sqrt ((n : ℝ) / 6)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc₀ (Real.rpow_pos_of_pos hn_pos p).ne')
        (Real.exp_ne_zero _)
    exact absurd h0 hne
  · have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    refine (by simpa using hlim.const_mul c₀⁻¹ :
      Filter.Tendsto (fun n : ℕ ↦ c₀⁻¹ * (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hrpow : (n : ℝ) ^ (p - 1 / 2) = (n : ℝ) ^ p * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1
    have hexp_ne : Real.exp (B * Real.sqrt ((n : ℝ) / 6)) ≠ 0 := Real.exp_ne_zero _
    have hp_ne : (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hn_pos p).ne'
    rw [hrpow]
    field_simp [hc₀, hp_ne, hexp_ne]

/-! ### Total Partition Count Asymptotics -/

/-- Quantitative Wright circle-method asymptotic expansion for the number of partitions of `n`
into distinct odd parts:
`#(oddDistincts n) = (2^(1/4) / (4 * 3^(1/4))) * n^(-3/4) * exp(π * sqrt(n / 6)) +
O(n^(-5/4) * exp(π * sqrt(n / 6)))`. -/
theorem card_oddDistincts_isBigO :
    (fun n : ℕ ↦ ((Nat.Partition.oddDistincts n).card : ℝ) -
      ((2 : ℝ) ^ (1 / 4 : ℝ) / (4 * (3 : ℝ) ^ (1 / 4 : ℝ))) *
        (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)))
      =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(5 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) := by
  have hA : 0 < Real.pi ^ 2 / 24 := by positivity
  let a : ℕ → ℂ := fun j ↦ if j = 1 then 1 else 0
  let L : ℂ → ℂ := fun z ↦ z * Complex.exp (-z / 24)
  let ξ : ℂ → ℂ := fun z ↦ (xiPsi z)⁻¹ * xi (Complex.exp (-z))
  have hc_sum : ∀ q : ℂ, ‖q‖ < 1 →
      Summable fun n : ℕ ↦ ((Nat.Partition.oddDistincts n).card : ℂ) * q ^ n :=
    fun _ hq ↦ summable_oddDistincts_card_mul_pow hq
  have hF_eq : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0,
      (∑' n : ℕ, ((Nat.Partition.oddDistincts n).card : ℂ) * Complex.exp (-(n : ℂ) * z)) =
        z⁻¹ * Complex.exp (((Real.pi ^ 2 / 24 : ℝ) : ℂ) / z) * L z * ξ z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
    have hq : ‖Complex.exp (-z)‖ < 1 := norm_cexp_neg_lt_one hz.1
    have hts : (∑' n : ℕ, ((Nat.Partition.oddDistincts n).card : ℂ) *
        Complex.exp (-(n : ℂ) * z)) = xi (Complex.exp (-z)) := by
      simp_rw [← cexp_neg_nat_mul]
      exact (hasSum_oddDistincts_card_eq_xi hq).tsum_eq
    rw [hts]
    dsimp only [L, ξ]
    rw [← mul_assoc, inv_mul_cexp_mul_cexp_neg_div_mul_inv_xiPsi hz_ne, one_mul]
  have hL_taylor : (fun z : ℂ ↦ L z - ∑ j ∈ Finset.range 2, a j * z ^ j)
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0] fun z : ℂ ↦ ‖z‖ ^ 2 := by
    have hz_id : (fun z : ℂ ↦ z) =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0]
        fun z : ℂ ↦ ‖z‖ :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hmul := (hz_id.mul (cexp_neg_div_24_sub_one_isBigO _)).congr_right
      fun z ↦ (sq ‖z‖).symm
    refine hmul.congr_left fun z ↦ ?_
    dsimp only [L, a]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp [mul_sub]
  have hξ_taylor : (fun z : ℂ ↦ ξ z - 1)
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0] fun z : ℂ ↦ ‖z‖ ^ 2 :=
    inv_xiPsi_mul_xi_sub_one_isBigO zero_lt_one 2
  have hF_minor : ∃ C_min ≥ 0, ∃ c_min > 0, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ t ∈ Icc (-Real.pi) Real.pi,
      1 * y ≤ |t| →
        ‖∑' n : ℕ, ((Nat.Partition.oddDistincts n).card : ℂ) *
          Complex.exp (-(n : ℂ) * ((y : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C_min * Real.exp ((Real.pi ^ 2 / 24 - c_min) / y) := by
    obtain ⟨C_min, hC_min, c_min, hc_min, hbd⟩ := xi_minor_arc_exp_bound zero_lt_one
    refine ⟨C_min, hC_min, c_min, hc_min, ?_⟩
    filter_upwards [hbd, self_mem_nhdsWithin] with y hy hy_pos t ht hΔy
    set z : ℂ := (y : ℂ) + (t : ℂ) * Complex.I
    have hz_re : 0 < z.re := by simpa [z] using hy_pos
    have hts : (∑' n : ℕ, ((Nat.Partition.oddDistincts n).card : ℂ) *
        Complex.exp (-(n : ℂ) * z)) = xi (Complex.exp (-z)) := by
      simp_rw [← cexp_neg_nat_mul]
      exact (hasSum_oddDistincts_card_eq_xi (norm_cexp_neg_lt_one hz_re)).tsum_eq
    rw [hts]
    simpa only [z, xi_def] using hy t ht hΔy
  have hw := Asymptotics.wrightCircleMethod hA zero_lt_one 2
    (fun n : ℕ ↦ ((Nat.Partition.oddDistincts n).card : ℂ)) a L ξ
    hc_sum hF_eq hL_taylor hξ_taylor hF_minor
  have hw0 : Asymptotics.wrightPolyCoeff (Real.pi ^ 2 / 24) a 0 = 0 := by
    simp [Asymptotics.wrightPolyCoeff_zero, a]
  have hw1 : Asymptotics.wrightPolyCoeff (Real.pi ^ 2 / 24) a 1 =
      (((2 : ℝ) ^ (1 / 4 : ℝ) / (4 * (3 : ℝ) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) := by
    rw [Asymptotics.wrightPolyCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp only [a, zero_add, Nat.zero_ne_one, ↓reduceIte, zero_mul, Nat.sub_self, one_mul,
      wrightCoeff_pi_sq_div_24_one_zero]
  refine isBigO_real_of_complex (hw.congr' ?_ ?_)
  · filter_upwards with n
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hw0, hw1, zero_mul, zero_add, cexp_two_mul_sqrt_pi_sq_div_24_mul]
    rw [show -(1 / 4 : ℝ) - ((1 : ℕ) : ℝ) / 2 = -(3 / 4 : ℝ) by norm_num]
    push_cast; ring
  · filter_upwards with n
    rw [two_mul_sqrt_pi_sq_div_24_mul,
      show -(1 / 4 : ℝ) - ((2 : ℕ) : ℝ) / 2 = -(5 / 4 : ℝ) by norm_num, mul_comm]

/-- Hardy--Ramanujan-type asymptotic formula for `#(oddDistincts n)`:
`#(oddDistincts n) ~ (2^(1/4) / (4 * 3^(1/4))) * n^(-3/4) * exp(π * sqrt(n / 6))`. -/
theorem card_oddDistincts_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ ((Nat.Partition.oddDistincts n).card : ℝ))
      (fun n : ℕ ↦ ((2 : ℝ) ^ (1 / 4 : ℝ) / (4 * (3 : ℝ) ^ (1 / 4 : ℝ))) *
        (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))) := by
  have hc₀ : (2 : ℝ) ^ (1 / 4 : ℝ) / (4 * (3 : ℝ) ^ (1 / 4 : ℝ)) ≠ 0 := by positivity
  refine isEquivalent_of_isBigO_rpow_sub_half hc₀ ?_
  simpa only [show -(3 / 4 : ℝ) - 1 / 2 = -(5 / 4 : ℝ) by norm_num] using card_oddDistincts_isBigO

/-- Asymptotic formula for `#(selfConjugates n)`:
`#(selfConjugates n) ~ (2^(1/4) / (4 * 3^(1/4))) * n^(-3/4) * exp(π * sqrt(n / 6))`. -/
theorem card_selfConjugates_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ ((Nat.Partition.selfConjugates n).card : ℝ))
      (fun n : ℕ ↦ ((2 : ℝ) ^ (1 / 4 : ℝ) / (4 * (3 : ℝ) ^ (1 / 4 : ℝ))) *
        (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))) := by
  simpa only [Nat.Partition.card_selfConjugates_eq_card_oddDistincts] using
    card_oddDistincts_isEquivalent

/-! ### Self-Conjugate Hook Count Asymptotics -/

/-- Quantitative Wright circle-method asymptotic expansion for `a*_t(n)` (`1 ≤ t`):
`a*_t(n) = (3^(1/4) / (2 * π * 2^(1/4))) * n^(-1/4) * exp(π * sqrt(n / 6)) +
O(n^(-3/4) * exp(π * sqrt(n / 6)))`. -/
theorem scHookCount_isBigO {t : ℕ} (ht : 1 ≤ t) :
    (fun n : ℕ ↦ (Nat.Partition.selfConjugateHookCount t n : ℝ) -
      ((3 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
        (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)))
      =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) := by
  have hA : 0 < Real.pi ^ 2 / 24 := by positivity
  let L : ℂ → ℂ := fun z ↦ z * scHookRatio t (Complex.exp (-z)) * Complex.exp (-z / 24)
  let ξ : ℂ → ℂ := fun z ↦ (xiPsi z)⁻¹ * xi (Complex.exp (-z))
  have hc_sum : ∀ q : ℂ, ‖q‖ < 1 →
      Summable fun n : ℕ ↦ (Nat.Partition.selfConjugateHookCount t n : ℂ) * q ^ n :=
    fun _ hq ↦ summable_selfConjugateHookCount_mul_pow t hq
  have hF_eq : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0,
      (∑' n : ℕ, (Nat.Partition.selfConjugateHookCount t n : ℂ) * Complex.exp (-(n : ℂ) * z)) =
        z⁻¹ * Complex.exp (((Real.pi ^ 2 / 24 : ℝ) : ℂ) / z) * L z * ξ z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
    have hq : ‖Complex.exp (-z)‖ < 1 := norm_cexp_neg_lt_one hz.1
    have hts : (∑' n : ℕ, (Nat.Partition.selfConjugateHookCount t n : ℂ) *
        Complex.exp (-(n : ℂ) * z)) = scHookGenFun t (Complex.exp (-z)) := by
      simp_rw [← cexp_neg_nat_mul]
      exact (summable_selfConjugateHookCount_mul_pow t hq).hasSum.tsum_eq
    rw [hts]
    dsimp only [L, ξ]
    have hrat : scHookRatio t (Complex.exp (-z)) * xi (Complex.exp (-z)) =
        scHookGenFun t (Complex.exp (-z)) := by
      rw [scHookRatio_def, div_mul_cancel₀ _ (xi_ne_zero hq)]
    calc scHookGenFun t (Complex.exp (-z))
        = (z⁻¹ * Complex.exp (((Real.pi ^ 2 / 24 : ℝ) : ℂ) / z) *
            (z * Complex.exp (-z / 24)) * (xiPsi z)⁻¹) *
            (scHookRatio t (Complex.exp (-z)) * xi (Complex.exp (-z))) := by
          rw [inv_mul_cexp_mul_cexp_neg_div_mul_inv_xiPsi hz_ne, hrat, one_mul]
      _ = _ := by ring
  have hL_taylor : (fun z : ℂ ↦ L z - (1 / 2 : ℂ))
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0] fun z : ℂ ↦ ‖z‖ :=
    mul_cexp_neg_div_24_sub_isBigO
      ((scHookRatio_sub_half_inv_isBigO ht).mono (nhdsWithin_mono 0 fun _ hz ↦ hz.1))
  have hξ_taylor : (fun z : ℂ ↦ ξ z - 1)
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0] fun z : ℂ ↦ ‖z‖ :=
    (inv_xiPsi_mul_xi_sub_one_isBigO zero_lt_one 1).congr_right fun z ↦ pow_one ‖z‖
  have hF_minor : ∃ C_min ≥ 0, ∃ c_min > 0, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ t_im ∈ Icc (-Real.pi) Real.pi,
      1 * y ≤ |t_im| →
        ‖∑' n : ℕ, (Nat.Partition.selfConjugateHookCount t n : ℂ) *
          Complex.exp (-(n : ℂ) * ((y : ℂ) + (t_im : ℂ) * Complex.I))‖ ≤
          C_min * Real.exp ((Real.pi ^ 2 / 24 - c_min) / y) := by
    obtain ⟨C_min, hC_min, c_min, hc_min, hbd⟩ := minor_arc_mul_xi_bound
      (F := scHookGenFun t) (R := fun z ↦ scHookRatio t (Complex.exp (-z)))
      (fun z hz ↦ by
        rw [scHookRatio_def, div_mul_cancel₀ _ (xi_ne_zero (norm_cexp_neg_lt_one hz))])
      (by
        obtain ⟨C, hC, hR⟩ := scHookRatio_minor_arc_bound ht
        exact ⟨C, hC, 2, hR⟩)
    refine ⟨C_min, hC_min, c_min, hc_min, ?_⟩
    filter_upwards [hbd, self_mem_nhdsWithin] with y hy hy_pos t_im ht_im hΔy
    set z : ℂ := (y : ℂ) + (t_im : ℂ) * Complex.I
    have hz_re : 0 < z.re := by simpa [z] using hy_pos
    have hts : (∑' n : ℕ, (Nat.Partition.selfConjugateHookCount t n : ℂ) *
        Complex.exp (-(n : ℂ) * z)) = scHookGenFun t (Complex.exp (-z)) := by
      simp_rw [← cexp_neg_nat_mul]
      exact (summable_selfConjugateHookCount_mul_pow t
        (norm_cexp_neg_lt_one hz_re)).hasSum.tsum_eq
    rw [hts]
    exact hy t_im ht_im hΔy
  have hw := Asymptotics.wrightCircleMethod_orderZero hA zero_lt_one
    (fun n : ℕ ↦ (Nat.Partition.selfConjugateHookCount t n : ℂ)) (1 / 2 : ℂ) L ξ
    hc_sum hF_eq hL_taylor hξ_taylor hF_minor
  have hpref :
      ((1 / 2 : ℂ) / ((2 * Real.sqrt Real.pi * (Real.pi ^ 2 / 24) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) =
        (((3 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ)) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div]
    congr 1
    rw [div_eq_mul_one_div, orderZero_prefactor_pi_sq_div_24]
    ring
  refine isBigO_real_of_complex (hw.congr' ?_ ?_)
  · filter_upwards with n
    rw [hpref, cexp_two_mul_sqrt_pi_sq_div_24_mul]
    push_cast; ring
  · filter_upwards with n
    rw [two_mul_sqrt_pi_sq_div_24_mul, mul_comm]

/-- Leading asymptotic formula for the total `t`-hook count across self-conjugate partitions
(`1 ≤ t`):
`a*_t(n) ~ (3^(1/4) / (2 * π * 2^(1/4))) * n^(-1/4) * exp(π * sqrt(n / 6))`. -/
theorem scHookCount_isEquivalent {t : ℕ} (ht : 1 ≤ t) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (Nat.Partition.selfConjugateHookCount t n : ℝ))
      (fun n : ℕ ↦ ((3 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
        (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))) := by
  have hc₀ : (3 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ)) ≠ 0 := by positivity
  refine isEquivalent_of_isBigO_rpow_sub_half hc₀ ?_
  simpa only [show -(1 / 4 : ℝ) - 1 / 2 = -(3 / 4 : ℝ) by norm_num] using scHookCount_isBigO ht

/-! ### Odd-Distinct Hook Count Asymptotics and Properties of $\beta_t^*$ -/

/-- Quantitative Wright circle-method asymptotic expansion for `b*_t(n)` (`1 ≤ t`):
`b*_t(n) = β*_t * (3^(1/4) / (π * 2^(1/4))) * n^(-1/4) * exp(π * sqrt(n / 6)) +
O(n^(-3/4) * exp(π * sqrt(n / 6)))`. -/
theorem oddDistinctHookCount_isBigO {t : ℕ} (ht : 1 ≤ t) :
    (fun n : ℕ ↦ (oddDistinctHookCount t n : ℝ) -
      betaStar t * ((3 : ℝ) ^ (1 / 4 : ℝ) / (Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
        (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)))
      =O[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) := by
  have hA : 0 < Real.pi ^ 2 / 24 := by positivity
  let L : ℂ → ℂ := fun z ↦ z * oddDistinctHookRatio t (Complex.exp (-z)) * Complex.exp (-z / 24)
  let ξ : ℂ → ℂ := fun z ↦ (xiPsi z)⁻¹ * xi (Complex.exp (-z))
  have hc_sum : ∀ q : ℂ, ‖q‖ < 1 →
      Summable fun n : ℕ ↦ (oddDistinctHookCount t n : ℂ) * q ^ n :=
    fun _ hq ↦ summable_oddDistinctHookCount_mul_pow t hq
  have hF_eq : ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0,
      (∑' n : ℕ, (oddDistinctHookCount t n : ℂ) * Complex.exp (-(n : ℂ) * z)) =
        z⁻¹ * Complex.exp (((Real.pi ^ 2 / 24 : ℝ) : ℂ) / z) * L z * ξ z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
    have hq : ‖Complex.exp (-z)‖ < 1 := norm_cexp_neg_lt_one hz.1
    have hts : (∑' n : ℕ, (oddDistinctHookCount t n : ℂ) *
        Complex.exp (-(n : ℂ) * z)) = oddDistinctHookGenFun t (Complex.exp (-z)) := by
      simp_rw [← cexp_neg_nat_mul]
      exact (summable_oddDistinctHookCount_mul_pow t hq).hasSum.tsum_eq
    rw [hts]
    dsimp only [L, ξ]
    have hrat : oddDistinctHookRatio t (Complex.exp (-z)) * xi (Complex.exp (-z)) =
        oddDistinctHookGenFun t (Complex.exp (-z)) := by
      rw [oddDistinctHookRatio_def, div_mul_cancel₀ _ (xi_ne_zero hq)]
    calc oddDistinctHookGenFun t (Complex.exp (-z))
        = (z⁻¹ * Complex.exp (((Real.pi ^ 2 / 24 : ℝ) : ℂ) / z) *
            (z * Complex.exp (-z / 24)) * (xiPsi z)⁻¹) *
            (oddDistinctHookRatio t (Complex.exp (-z)) * xi (Complex.exp (-z))) := by
          rw [inv_mul_cexp_mul_cexp_neg_div_mul_inv_xiPsi hz_ne, hrat, one_mul]
      _ = _ := by ring
  have hL_taylor : (fun z : ℂ ↦ L z - (betaStar t : ℂ))
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0] fun z : ℂ ↦ ‖z‖ :=
    mul_cexp_neg_div_24_sub_isBigO (z_mul_oddDistinctHookRatio_sub_betaStar_isBigO ht zero_lt_one)
  have hξ_taylor : (fun z : ℂ ↦ ξ z - 1)
      =O[𝓝[{z : ℂ | 0 < z.re ∧ |z.im| ≤ 1 * z.re}] 0] fun z : ℂ ↦ ‖z‖ :=
    (inv_xiPsi_mul_xi_sub_one_isBigO zero_lt_one 1).congr_right fun z ↦ pow_one ‖z‖
  have hF_minor : ∃ C_min ≥ 0, ∃ c_min > 0, ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ t_im ∈ Icc (-Real.pi) Real.pi,
      1 * y ≤ |t_im| →
        ‖∑' n : ℕ, (oddDistinctHookCount t n : ℂ) *
          Complex.exp (-(n : ℂ) * ((y : ℂ) + (t_im : ℂ) * Complex.I))‖ ≤
          C_min * Real.exp ((Real.pi ^ 2 / 24 - c_min) / y) := by
    obtain ⟨C_min, hC_min, c_min, hc_min, hbd⟩ := minor_arc_mul_xi_bound
      (F := oddDistinctHookGenFun t) (R := fun z ↦ oddDistinctHookRatio t (Complex.exp (-z)))
      (fun z hz ↦ by
        rw [oddDistinctHookRatio_def, div_mul_cancel₀ _ (xi_ne_zero (norm_cexp_neg_lt_one hz))])
      (oddDistinctHookRatio_minor_arc_bound ht)
    refine ⟨C_min, hC_min, c_min, hc_min, ?_⟩
    filter_upwards [hbd, self_mem_nhdsWithin] with y hy hy_pos t_im ht_im hΔy
    set z : ℂ := (y : ℂ) + (t_im : ℂ) * Complex.I
    have hz_re : 0 < z.re := by simpa [z] using hy_pos
    have hts : (∑' n : ℕ, (oddDistinctHookCount t n : ℂ) *
        Complex.exp (-(n : ℂ) * z)) = oddDistinctHookGenFun t (Complex.exp (-z)) := by
      simp_rw [← cexp_neg_nat_mul]
      exact (summable_oddDistinctHookCount_mul_pow t
        (norm_cexp_neg_lt_one hz_re)).hasSum.tsum_eq
    rw [hts]
    exact hy t_im ht_im hΔy
  have hw := Asymptotics.wrightCircleMethod_orderZero hA zero_lt_one
    (fun n : ℕ ↦ (oddDistinctHookCount t n : ℂ)) (betaStar t : ℂ) L ξ
    hc_sum hF_eq hL_taylor hξ_taylor hF_minor
  have hpref :
      ((betaStar t : ℂ) / ((2 * Real.sqrt Real.pi * (Real.pi ^ 2 / 24) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) =
        ((betaStar t * ((3 : ℝ) ^ (1 / 4 : ℝ) / (Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div]
    congr 1
    rw [div_eq_mul_one_div, orderZero_prefactor_pi_sq_div_24]
  refine isBigO_real_of_complex (hw.congr' ?_ ?_)
  · filter_upwards with n
    rw [hpref, cexp_two_mul_sqrt_pi_sq_div_24_mul]
    push_cast; ring
  · filter_upwards with n
    rw [two_mul_sqrt_pi_sq_div_24_mul, mul_comm]

/-- Leading asymptotic formula for the total `t`-hook count across partitions into distinct odd
parts (`1 ≤ t`):
`b*_t(n) ~ β*_t * (3^(1/4) / (π * 2^(1/4))) * n^(-1/4) * exp(π * sqrt(n / 6))`. -/
theorem oddDistinctHookCount_isEquivalent {t : ℕ} (ht : 1 ≤ t) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (oddDistinctHookCount t n : ℝ))
      (fun n : ℕ ↦ betaStar t * ((3 : ℝ) ^ (1 / 4 : ℝ) / (Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
        (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))) := by
  have hbeta : 0 < betaStar t := betaStar_pos ht
  have hc₀ : betaStar t * ((3 : ℝ) ^ (1 / 4 : ℝ) / (Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) ≠ 0 := by
    positivity
  refine isEquivalent_of_isBigO_rpow_sub_half hc₀ ?_
  simpa only [show -(1 / 4 : ℝ) - 1 / 2 = -(3 / 4 : ℝ) by norm_num] using
    oddDistinctHookCount_isBigO ht

/-- Second part of the main asymptotic theorem (`1 ≤ t`): `b*_t(n)` satisfies the leading
asymptotic with constant `β*_t ∈ ℚ(log 2)`, and `β*_t ∈ ℚ ↔ 3 ∣ t`. -/
theorem theorem2_part2 {t : ℕ} (ht : 1 ≤ t) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (oddDistinctHookCount t n : ℝ))
      (fun n : ℕ ↦ betaStar t * ((3 : ℝ) ^ (1 / 4 : ℝ) / (Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
        (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))) ∧
    betaStar t ∈ IntermediateField.adjoin ℚ ({Real.log 2} : Set ℝ) ∧
    ((∃ q : ℚ, (q : ℝ) = betaStar t) ↔ 3 ∣ t) :=
  ⟨oddDistinctHookCount_isEquivalent ht, betaStar_mem_adjoin_log_two ht, betaStar_mem_rat_iff ht⟩

/-- Third part of the main asymptotic theorem (`2 ≤ t`): `β*_t < 1 / 2`. -/
theorem theorem2_part3 {t : ℕ} (ht : 2 ≤ t) : betaStar t < 1 / 2 :=
  betaStar_lt_half (by omega)

/-- Complete statement of the main asymptotic theorem combining parts (1), (2), and (3). -/
theorem theorem2 :
    (∀ t : ℕ, 1 ≤ t →
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (Nat.Partition.selfConjugateHookCount t n : ℝ))
        (fun n : ℕ ↦ ((3 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
          (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)))) ∧
    (∀ t : ℕ, 1 ≤ t →
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (oddDistinctHookCount t n : ℝ))
        (fun n : ℕ ↦ betaStar t * ((3 : ℝ) ^ (1 / 4 : ℝ) / (Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
          (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))) ∧
      betaStar t ∈ IntermediateField.adjoin ℚ ({Real.log 2} : Set ℝ) ∧
      ((∃ q : ℚ, (q : ℝ) = betaStar t) ↔ 3 ∣ t)) ∧
    (∀ t : ℕ, 2 ≤ t → betaStar t < 1 / 2) :=
  ⟨fun _ ht ↦ scHookCount_isEquivalent ht, fun _ ht ↦ theorem2_part2 ht,
    fun _ ht ↦ theorem2_part3 ht⟩

/-! ### Hook-Length Bias Ratio and Resolution of the Conjecture -/

/-- Convergence of the hook-length ratio `a*_t(n) / b*_t(n) → γ*_t = 1 / (2 β*_t)` as `n → ∞`
for every `1 ≤ t`. -/
theorem tendsto_hookCount_ratio {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Nat.Partition.selfConjugateHookCount t n : ℝ) /
        (oddDistinctHookCount t n : ℝ))
      Filter.atTop (nhds (gammaStar t)) := by
  have hdiv := (scHookCount_isEquivalent ht).div (oddDistinctHookCount_isEquivalent ht)
  have hbeta : betaStar t ≠ 0 := (betaStar_pos ht).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos three_pos _).ne'
  refine (hdiv.trans_eventuallyEq ?_).tendsto_const
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnp : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hexp : Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) ≠ 0 := Real.exp_ne_zero _
  change (((3 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
      (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))) /
    (betaStar t * ((3 : ℝ) ^ (1 / 4 : ℝ) / (Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
      (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))) = gammaStar t
  rw [gammaStar_def]
  field_simp [hbeta, hpi, h2, h3, hnp, hexp]

/-- Strict inequality `1 < γ*_t` for every `2 ≤ t`. -/
theorem one_lt_gammaStar {t : ℕ} (ht : 2 ≤ t) : 1 < gammaStar t := by
  rw [gammaStar_def]
  have hpos : 0 < betaStar t := betaStar_pos (by omega)
  have hlt : betaStar t < 1 / 2 := betaStar_lt_half (by omega)
  exact one_lt_one_div (by positivity) (by linarith)

/-- For every `2 ≤ t`, self-conjugate partitions of `n` eventually contain at least as many
`t`-hooks as partitions of `n` into distinct odd parts. -/
theorem eventually_oddDistinctHookCount_le_selfConjugateHookCount {t : ℕ} (ht : 2 ≤ t) :
    ∃ N : ℕ, ∀ n : ℕ, N < n →
      oddDistinctHookCount t n ≤ Nat.Partition.selfConjugateHookCount t n := by
  have hev := (tendsto_hookCount_ratio (by omega : 1 ≤ t)).eventually
    (Ioi_mem_nhds (one_lt_gammaStar ht))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hgt : (1 : ℝ) < (Nat.Partition.selfConjugateHookCount t n : ℝ) /
      (oddDistinctHookCount t n : ℝ) := hN n hn.le
  have hb_ne : oddDistinctHookCount t n ≠ 0 := by
    intro hb0
    rw [hb0, Nat.cast_zero, div_zero] at hgt
    linarith
  have hb_pos : (0 : ℝ) < (oddDistinctHookCount t n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb_ne)
  exact Nat.cast_le.mp ((one_lt_div hb_pos).mp hgt).le

/-- Proof of the Ballantine--Burson--Craig--Folsom--Wen and Craig--Dawsey--Han hook-length bias
conjecture (`HookBiasConjecture`). -/
theorem theorem1 : HookBiasConjecture := fun t ht ↦
  ⟨eventually_oddDistinctHookCount_le_selfConjugateHookCount ht,
    ⟨gammaStar t, one_lt_gammaStar ht, tendsto_hookCount_ratio (by omega)⟩⟩

/-! ### Average Hook Count Asymptotics -/

private lemma ratio_asymptotic_sqrt_three_div_two (c : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (c * ((3 : ℝ) ^ (1 / 4 : ℝ) / (Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
          (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))) /
        (((2 : ℝ) ^ (1 / 4 : ℝ) / (4 * (3 : ℝ) ^ (1 / 4 : ℝ))) *
          (n : ℝ) ^ (-(3 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6))) =
      (4 * c / Real.pi) * Real.sqrt (3 * (n : ℝ) / 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos three_pos _).ne'
  have h2_sq : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, Real.sqrt_eq_rpow]; norm_num
  have h3_sq : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul three_pos.le, Real.sqrt_eq_rpow]; norm_num
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hexp : Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) ≠ 0 := Real.exp_ne_zero _
  have hnp : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hsqrt_n : (n : ℝ) ^ (-(1 / 4 : ℝ)) = Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]; congr 1; norm_num
  have hsqrt_3n2 : Real.sqrt (3 * (n : ℝ) / 2) =
      Real.sqrt 3 * Real.sqrt (n : ℝ) / Real.sqrt 2 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [hsqrt_n, hsqrt_3n2]
  field_simp [hpi, h2, h3, hexp, hnp, hs2]
  simp only [h2_sq, h3_sq]
  ring

/-- Asymptotic formula for the average number of `t`-hooks across self-conjugate partitions of `n`
(`1 ≤ t`):
`avgSCHookCount t n ~ (2 / π) * sqrt(3 n / 2)`. -/
theorem avgSCHookCount_isEquivalent {t : ℕ} (ht : 1 ≤ t) :
    Asymptotics.IsEquivalent Filter.atTop (avgSCHookCount t)
      (fun n : ℕ ↦ (2 / Real.pi) * Real.sqrt (3 * (n : ℝ) / 2)) := by
  have hdiv := (scHookCount_isEquivalent ht).div card_selfConjugates_isEquivalent
  refine (hdiv.congr_left (Filter.Eventually.of_forall fun n ↦
    (avgSCHookCount_def t n).symm)).trans_eventuallyEq ?_
  filter_upwards [ratio_asymptotic_sqrt_three_div_two (1 / 2)] with n hn
  have hrew : ((3 : ℝ) ^ (1 / 4 : ℝ) / (2 * Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
      (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) =
    (1 / 2 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) / (Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))) *
      (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (Real.pi * Real.sqrt ((n : ℝ) / 6)) := by ring
  dsimp only [Pi.div_apply]
  rw [hrew, hn]
  ring

/-- Asymptotic formula for the average number of `t`-hooks across partitions of `n` into distinct
odd parts (`1 ≤ t`):
`avgOddDistinctHookCount t n ~ (4 * β*_t / π) * sqrt(3 n / 2)`. -/
theorem avgOddDistinctHookCount_isEquivalent {t : ℕ} (ht : 1 ≤ t) :
    Asymptotics.IsEquivalent Filter.atTop (avgOddDistinctHookCount t)
      (fun n : ℕ ↦ (4 * betaStar t / Real.pi) * Real.sqrt (3 * (n : ℝ) / 2)) := by
  have hdiv := (oddDistinctHookCount_isEquivalent ht).div card_oddDistincts_isEquivalent
  exact (hdiv.congr_left (Filter.Eventually.of_forall fun n ↦
    (avgOddDistinctHookCount_def t n).symm)).trans_eventuallyEq
    (ratio_asymptotic_sqrt_three_div_two (betaStar t))

end Papers.arxiv_2406_18480

end
