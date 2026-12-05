module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Joseph Cooper, Kareem Jaber,
   Raul Marquez, Steven J. Miller, "Variants of Conway Checkers and k-nacci Jumping",
   arXiv:2408.08856, https://arxiv.org/abs/2408.08856. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2408_08856.Defs
public import Papers.arxiv_2408_08856.Knacci
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.Pi

/-!
# Asymptotic Density, Lucas Numbers, and 2D 13-Checker Constructions

This module establishes three technical ingredients used in Sections 3 and 4 of Bruda, Cooper,
Jaber, Marquez, and Miller, *Variants of Conway Checkers and $k$-nacci Jumping*
(`arXiv:2408.08856`), proved under standard Lean axioms:

* `hasAsymptoticDensity_zero_fract_logb_lt` and `lowerAsymptoticDensity_zero_fract_logb_lt`:
  for any real base $\varphi > 1$, scale $A > 0$, and error sequence $E(m) \to 0$, the set of
  positive integers $m$ with $\{\log_\varphi(A m)\} < E(m)$ has asymptotic density $0$ (and hence
  lower asymptotic density $0$).
* `lucas_binet` and `lucas_32_eq`: Binet's formula
  $L_n = \varphi^n + (-\varphi^{-1})^n$ for the Lucas numbers `Nat.lucas` and the explicit
  evaluation $L_{32} = 4870847$.
* `MoveInSet`, `ReachableInSet`, `quadrant_add_three_2d`, `rot90`, `box2d_pile_thirteen`, and
  `exists_reachable_last_two_pile_thirteen`: a localized 11-move sequence in one quadrant of
  $[-4, 4]^2$ that adds $3$ checkers to the origin, its $90^\circ$-rotation assembly into a
  $13$-checker pile at the origin inside $[-4, 4]^2$, and the fiberwise lifting into $\mathbb{Z}^d$
  ($d \ge 3$) placing at least $13$ checkers on every square of an arbitrary box in the
  $(d - 2)$-dimensional slice $x_{d-2} = x_{d-1} = 0$, $x_0 \le 0$.
-/

public section

namespace Papers.arxiv_2408_08856

open Finset Filter Topology

/-! ### 1. Asymptotic Density Zero of Small-Fractional-Part Logarithms -/

private lemma card_Icc_ceil_floor_le {x y : ℝ} (hxy : x ≤ y) (hx : 0 ≤ x) :
    ((Finset.Icc ⌈x⌉₊ ⌊y⌋₊).card : ℝ) ≤ y - x + 1 := by
  rw [Nat.card_Icc]
  by_cases h : ⌈x⌉₊ ≤ ⌊y⌋₊
  · have hle : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1 := Nat.le_succ_of_le h
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (le_trans hx hxy)
    linarith
  · have hzero : ⌊y⌋₊ + 1 - ⌈x⌉₊ = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hzero, Nat.cast_zero]
    linarith

private lemma tendsto_logb_div_nat_atTop (φ : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun N : ℕ => Real.logb φ (A * (N : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (Real.log A / Real.log φ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => Real.logb φ (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_logb_id_atTop (b := φ)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.logb, Real.logb, Real.log_mul (ne_of_gt hA) (ne_of_gt hNpos)]
  ring

/-- For any real base $\varphi > 1$, scale $A > 0$, and sequence $E(m) \to 0$, the set of positive
integers $m$ satisfying $\{\log_\varphi(A m)\} < E(m)$ has asymptotic density $0$. -/
theorem hasAsymptoticDensity_zero_fract_logb_lt {φ A : ℝ} (hφ : 1 < φ) (hA : 0 < A)
    {E : ℕ → ℝ} (hE : Tendsto E atTop (𝓝 0)) :
    ProbabilityTheory.HasAsymptoticDensity
      {m : ℕ | 0 < m ∧ Int.fract (Real.logb φ (A * (m : ℝ))) < E m} 0 := by
  classical
  set T : Set ℕ := {m : ℕ | 0 < m ∧ Int.fract (Real.logb φ (A * (m : ℝ))) < E m}
  rw [ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_Iic_div]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hφ_pos : 0 < φ := by linarith
  have hφ_sub_pos : 0 < φ - 1 := by linarith
  have hcont : ContinuousAt (fun t : ℝ => φ * (φ ^ t - 1) / (φ - 1)) 0 := by
    have hrpow : ContinuousAt (fun t : ℝ => φ ^ t) 0 :=
      ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl (ne_of_gt hφ_pos))
    exact ((continuousAt_const.mul (hrpow.sub continuousAt_const)).div_const (φ - 1))
  have hval0 : φ * (φ ^ (0 : ℝ) - 1) / (φ - 1) = 0 := by simp
  have htend0 : Tendsto (fun t : ℝ => φ * (φ ^ t - 1) / (φ - 1)) (𝓝 0) (𝓝 0) := by
    simpa [hval0] using hcont.tendsto
  obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.mp htend0 (δ / 2) (by linarith)
  set ε : ℝ := min (1 / 2) (r / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_bound : φ * (φ ^ ε - 1) / (φ - 1) < δ / 2 := by
    have hdist : dist ε 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have h := hr hdist
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hE ε hε_pos
  set M : ℕ := max M₀ (max 1 ⌈A⁻¹⌉₊)
  have hM_ge_one : 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hAM_ge_one : 1 ≤ A * (M : ℝ) := by
    have hceil : A⁻¹ ≤ (M : ℝ) := by
      calc A⁻¹ ≤ (⌈A⁻¹⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right 1 _) (le_max_right M₀ _)
    calc (1 : ℝ) = A * A⁻¹ := (mul_inv_cancel₀ (ne_of_gt hA)).symm
      _ ≤ A * (M : ℝ) := mul_le_mul_of_nonneg_left hceil (le_of_lt hA)
  have hE_lt : ∀ m : ℕ, M < m → E m < ε := by
    intro m hm
    have hge : M₀ ≤ m := le_trans (le_max_left _ _) (Nat.le_of_lt hm)
    have h := hM₀ m hge
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  have hfirst_tend : Tendsto
      (fun N : ℕ => ((M : ℝ) + 2 + Real.logb φ (A * (N : ℝ))) / (N : ℝ)) atTop (𝓝 0) := by
    have ha : Tendsto (fun N : ℕ => ((M : ℝ) + 2) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hb := tendsto_logb_div_nat_atTop φ hA
    have hsum := ha.add hb
    rw [add_zero] at hsum
    refine hsum.congr fun N => ?_
    ring
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hfirst_tend (δ / 2) (by linarith)
  refine ⟨max M N₀, fun N hN => ?_⟩
  have hNM : M ≤ N := le_trans (le_max_left _ _) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hNM)
  have hAN_ge_one : 1 ≤ A * (N : ℝ) := by
    calc (1 : ℝ) ≤ A * (M : ℝ) := hAM_ge_one
      _ ≤ A * (N : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNM) (le_of_lt hA)
  set K : ℕ := ⌊Real.logb φ (A * (N : ℝ))⌋₊
  let cover : Finset ℕ :=
    Finset.Iic M ∪ (Finset.range (K + 1)).biUnion
      (fun c => Finset.Icc ⌈φ ^ c / A⌉₊ ⌊φ ^ c * φ ^ ε / A⌋₊)
  have hsub : Set.Iic N ∩ T ⊆ (cover : Set ℕ) := by
    intro m ⟨hmN, _, hfract⟩
    rw [Finset.mem_coe, Finset.mem_union]
    by_cases hmM : m ≤ M
    · left
      exact Finset.mem_Iic.mpr hmM
    · right
      have hmM' : M < m := Nat.lt_of_not_ge hmM
      have hAm_ge_one : 1 ≤ A * (m : ℝ) := by
        calc (1 : ℝ) ≤ A * (M : ℝ) := hAM_ge_one
          _ ≤ A * (m : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt hmM')) (le_of_lt hA)
      have hlog_nonneg : 0 ≤ Real.logb φ (A * (m : ℝ)) := Real.logb_nonneg hφ hAm_ge_one
      have hlog_le : Real.logb φ (A * (m : ℝ)) ≤ Real.logb φ (A * (N : ℝ)) := by
        refine Real.logb_le_logb_of_le hφ (by linarith) ?_
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmN) (le_of_lt hA)
      set c : ℕ := ⌊Real.logb φ (A * (m : ℝ))⌋₊
      have hc_le_K : c ≤ K := Nat.floor_mono hlog_le
      have hc_int : (⌊Real.logb φ (A * (m : ℝ))⌋ : ℝ) = (c : ℝ) := by
        have hfl := Int.floor_eq_iff.mpr
          ⟨Nat.floor_le hlog_nonneg, Nat.lt_floor_add_one _⟩
        have hfl' : ⌊Real.logb φ (A * (m : ℝ))⌋ = (c : ℤ) := by
          simpa [c] using hfl
        exact_mod_cast hfl'
      have hlog_ge_c : (c : ℝ) ≤ Real.logb φ (A * (m : ℝ)) := Nat.floor_le hlog_nonneg
      have hlog_lt : Real.logb φ (A * (m : ℝ)) < (c : ℝ) + ε := by
        have hfr : Int.fract (Real.logb φ (A * (m : ℝ))) =
            Real.logb φ (A * (m : ℝ)) - (c : ℝ) := by
          rw [Int.fract, hc_int]
        have hEm : E m < ε := hE_lt m hmM'
        linarith
      have hpow_lo : φ ^ c ≤ A * (m : ℝ) := by
        have h1 : φ ^ (c : ℝ) ≤ φ ^ Real.logb φ (A * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hφ) hlog_ge_c
        rwa [Real.rpow_natCast, Real.rpow_logb hφ_pos (ne_of_gt hφ) (by linarith)] at h1
      have hpow_hi : A * (m : ℝ) ≤ φ ^ c * φ ^ ε := by
        have h1 : φ ^ Real.logb φ (A * (m : ℝ)) ≤ φ ^ ((c : ℝ) + ε) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hφ) (le_of_lt hlog_lt)
        rw [Real.rpow_logb hφ_pos (ne_of_gt hφ) (by linarith),
          Real.rpow_add hφ_pos, Real.rpow_natCast] at h1
        exact h1
      rw [Finset.mem_biUnion]
      refine ⟨c, Finset.mem_range.mpr (Nat.lt_succ_of_le hc_le_K), Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · exact Nat.ceil_le.mpr ((div_le_iff₀ hA).mpr (by linarith))
      · exact Nat.le_floor ((le_div_iff₀ hA).mpr (by linarith))
  have hncard_le : (Set.Iic N ∩ T).ncard ≤ cover.card := by
    calc (Set.Iic N ∩ T).ncard
        ≤ (cover : Set ℕ).ncard := Set.ncard_le_ncard hsub cover.finite_toSet
      _ = cover.card := Set.ncard_coe_finset cover
  have hcover_le : cover.card ≤ (Finset.Iic M).card +
      ∑ c ∈ Finset.range (K + 1), (Finset.Icc ⌈φ ^ c / A⌉₊ ⌊φ ^ c * φ ^ ε / A⌋₊).card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hφ_eps_ge_one : 1 ≤ φ ^ ε := Real.one_le_rpow (le_of_lt hφ) (le_of_lt hε_pos)
  have hcard_real : ((Set.Iic N ∩ T).ncard : ℝ) ≤
      (M : ℝ) + 1 + (K : ℝ) + 1 +
        ((φ ^ ε - 1) / A) * ∑ c ∈ Finset.range (K + 1), φ ^ c := by
    have hcast : ((Set.Iic N ∩ T).ncard : ℝ) ≤ ((Finset.Iic M).card : ℝ) +
        ∑ c ∈ Finset.range (K + 1),
          ((Finset.Icc ⌈φ ^ c / A⌉₊ ⌊φ ^ c * φ ^ ε / A⌋₊).card : ℝ) := by
      exact_mod_cast le_trans hncard_le hcover_le
    have hIic : ((Finset.Iic M).card : ℝ) = (M : ℝ) + 1 := by
      rw [Nat.card_Iic]
      push_cast
      rfl
    have hsum_bound : ∑ c ∈ Finset.range (K + 1),
        ((Finset.Icc ⌈φ ^ c / A⌉₊ ⌊φ ^ c * φ ^ ε / A⌋₊).card : ℝ) ≤
        ∑ c ∈ Finset.range (K + 1), (φ ^ c * φ ^ ε / A - φ ^ c / A + 1) := by
      refine Finset.sum_le_sum fun c _ => card_Icc_ceil_floor_le ?_ ?_
      · refine div_le_div_of_nonneg_right ?_ (le_of_lt hA)
        exact le_mul_of_one_le_right (pow_nonneg (le_of_lt hφ_pos) c) hφ_eps_ge_one
      · exact div_nonneg (pow_nonneg (le_of_lt hφ_pos) c) (le_of_lt hA)
    have hsum_simp : ∑ c ∈ Finset.range (K + 1), (φ ^ c * φ ^ ε / A - φ ^ c / A + 1) =
        ((φ ^ ε - 1) / A) * (∑ c ∈ Finset.range (K + 1), φ ^ c) + ((K : ℝ) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    linarith
  have hgeom : ∑ c ∈ Finset.range (K + 1), φ ^ c ≤ φ * (A * (N : ℝ)) / (φ - 1) := by
    rw [geom_sum_eq (ne_of_gt hφ)]
    have hK_le : (K : ℝ) ≤ Real.logb φ (A * (N : ℝ)) :=
      Nat.floor_le (Real.logb_nonneg hφ hAN_ge_one)
    have hpowK : φ ^ K ≤ A * (N : ℝ) := by
      have h1 : φ ^ (K : ℝ) ≤ φ ^ Real.logb φ (A * (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hφ) hK_le
      rwa [Real.rpow_natCast, Real.rpow_logb hφ_pos (ne_of_gt hφ) (by linarith)] at h1
    have hnum : φ ^ (K + 1) - 1 ≤ φ * (A * (N : ℝ)) := by
      rw [pow_succ']
      nlinarith
    exact div_le_div_of_nonneg_right hnum (le_of_lt hφ_sub_pos)
  have hgeom_mul : ((φ ^ ε - 1) / A) * (∑ c ∈ Finset.range (K + 1), φ ^ c) ≤
      (φ * (φ ^ ε - 1) / (φ - 1)) * (N : ℝ) := by
    have hfac_nonneg : 0 ≤ (φ ^ ε - 1) / A := div_nonneg (by linarith) (le_of_lt hA)
    calc ((φ ^ ε - 1) / A) * (∑ c ∈ Finset.range (K + 1), φ ^ c)
        ≤ ((φ ^ ε - 1) / A) * (φ * (A * (N : ℝ)) / (φ - 1)) :=
          mul_le_mul_of_nonneg_left hgeom hfac_nonneg
      _ = (φ * (φ ^ ε - 1) / (φ - 1)) * (N : ℝ) := by
          field_simp [ne_of_gt hA, ne_of_gt hφ_sub_pos]
  have hK_le_log : (K : ℝ) ≤ Real.logb φ (A * (N : ℝ)) :=
    Nat.floor_le (Real.logb_nonneg hφ hAN_ge_one)
  have hdiv_le : ((Set.Iic N ∩ T).ncard : ℝ) / (N : ℝ) ≤
      ((M : ℝ) + 2 + Real.logb φ (A * (N : ℝ))) / (N : ℝ) +
        φ * (φ ^ ε - 1) / (φ - 1) := by
    rw [div_le_iff₀ hNpos]
    have hmul : (((M : ℝ) + 2 + Real.logb φ (A * (N : ℝ))) / (N : ℝ) +
        φ * (φ ^ ε - 1) / (φ - 1)) * (N : ℝ) =
        (M : ℝ) + 2 + Real.logb φ (A * (N : ℝ)) +
          (φ * (φ ^ ε - 1) / (φ - 1)) * (N : ℝ) := by
      field_simp [ne_of_gt hNpos]
    linarith
  have hfirst_lt : ((M : ℝ) + 2 + Real.logb φ (A * (N : ℝ))) / (N : ℝ) < δ / 2 := by
    have h := hN₀ N hNN₀
    rw [Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  linarith

/-- Corollary of `hasAsymptoticDensity_zero_fract_logb_lt`: the lower asymptotic density of
$\{m > 0 : \{\log_\varphi(A m)\} < E(m)\}$ is $0$. -/
theorem lowerAsymptoticDensity_zero_fract_logb_lt {φ A : ℝ} (hφ : 1 < φ) (hA : 0 < A)
    {E : ℕ → ℝ} (hE : Tendsto E atTop (𝓝 0)) :
    ProbabilityTheory.lowerAsymptoticDensity
      {m : ℕ | 0 < m ∧ Int.fract (Real.logb φ (A * (m : ℝ))) < E m} = 0 :=
  (hasAsymptoticDensity_zero_fract_logb_lt hφ hA hE).lowerAsymptoticDensity_eq

/-! ### 2. Lucas Numbers Binet Formula -/

/-- Binet's formula for the Lucas numbers `Nat.lucas`:
$L_n = \varphi^n + (-\varphi^{-1})^n$ for all $n \in \mathbb{N}$. -/
theorem lucas_binet (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + (-Real.goldenRatio⁻¹) ^ n := by
  have hφ_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hψ_add : Real.goldenRatio + (-Real.goldenRatio⁻¹) = 1 := by
    have h : (Real.goldenRatio + (-Real.goldenRatio⁻¹)) * Real.goldenRatio =
        1 * Real.goldenRatio := by
      rw [add_mul, neg_mul, inv_mul_cancel₀ hφ_ne, ← sq, hφ_sq]
      ring
    exact mul_right_cancel₀ hφ_ne h
  have hψ_sq : (-Real.goldenRatio⁻¹) ^ 2 = (-Real.goldenRatio⁻¹) + 1 := by
    have h : ((-Real.goldenRatio⁻¹) ^ 2 - ((-Real.goldenRatio⁻¹) + 1)) *
        Real.goldenRatio ^ 2 = 0 := by
      have h1 : (-Real.goldenRatio⁻¹) ^ 2 * Real.goldenRatio ^ 2 = 1 := by
        rw [← mul_pow, neg_mul, inv_mul_cancel₀ hφ_ne]
        norm_num
      have h2 : (-Real.goldenRatio⁻¹) * Real.goldenRatio ^ 2 = -Real.goldenRatio := by
        rw [sq, ← mul_assoc, neg_mul, inv_mul_cancel₀ hφ_ne]
        ring
      rw [sub_mul, add_mul, one_mul, h1, h2, hφ_sq]
      ring
    have h0 := (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hφ_ne)
    linarith
  suffices h : ∀ k : ℕ,
      (Nat.lucas k : ℝ) = Real.goldenRatio ^ k + (-Real.goldenRatio⁻¹) ^ k ∧
      (Nat.lucas (k + 1) : ℝ) = Real.goldenRatio ^ (k + 1) + (-Real.goldenRatio⁻¹) ^ (k + 1) from
    (h n).1
  intro k
  induction k with
  | zero =>
    constructor
    · rw [Nat.lucas_zero]
      norm_num
    · rw [Nat.lucas_one]
      simpa using hψ_add.symm
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [Nat.lucas_add_two, Nat.cast_add, ih.1, ih.2]
    have hp1 : Real.goldenRatio ^ (k + 2) =
        Real.goldenRatio ^ k * Real.goldenRatio ^ 2 := by ring
    have hp2 : (-Real.goldenRatio⁻¹) ^ (k + 2) =
        (-Real.goldenRatio⁻¹) ^ k * (-Real.goldenRatio⁻¹) ^ 2 := by ring
    rw [hp1, hp2, hφ_sq, hψ_sq]
    ring

/-- Explicit evaluation of the $32$nd Lucas number: $L_{32} = 4870847$. -/
theorem lucas_32_eq : Nat.lucas 32 = 4870847 := by
  have h2 : (Nat.lucas 2 : ℤ) = 3 := by exact_mod_cast Nat.lucas_two
  have h4 : (Nat.lucas 4 : ℤ) = 7 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, Nat.lucas_two_mul_intCast, h2]; norm_num
  have h8 : (Nat.lucas 8 : ℤ) = 47 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, Nat.lucas_two_mul_intCast, h4]; norm_num
  have h16 : (Nat.lucas 16 : ℤ) = 2207 := by
    rw [show (16 : ℕ) = 2 * 8 by rfl, Nat.lucas_two_mul_intCast, h8]; norm_num
  have h32 : (Nat.lucas 32 : ℤ) = 4870847 := by
    rw [show (32 : ℕ) = 2 * 16 by rfl, Nat.lucas_two_mul_intCast, h16]; norm_num
  exact_mod_cast h32

/-! ### 3. Localized Moves, 2D 13-Checker Quadrant Lemma, and Higher-Dimensional Lifting -/

/-- A single legal $k$-nacci jump whose $k + 1$ involved squares $x + j v$ ($0 \le j \le k$) all
lie in the set $S \subseteq \mathbb{Z}^d$. -/
def MoveInSet {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (S : Set (Fin d → ℤ))
    (B B' : Board d) : Prop :=
  2 ≤ k ∧ ∃ (x v : Fin d → ℤ), IsAxialUnitVec v ∧
    (∀ j ≤ k, x + (j : ℤ) • v ∈ S) ∧
    (∀ j < k, 1 ≤ B (x + (j : ℤ) • v)) ∧
    B' = moveBoard k B x v

theorem moveInSet_iff {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (S : Set (Fin d → ℤ))
    (B B' : Board d) :
    MoveInSet k S B B' ↔
      2 ≤ k ∧ ∃ (x v : Fin d → ℤ), IsAxialUnitVec v ∧
        (∀ j ≤ k, x + (j : ℤ) • v ∈ S) ∧
        (∀ j < k, 1 ≤ B (x + (j : ℤ) • v)) ∧
        B' = moveBoard k B x v := by rfl

theorem MoveInSet.move {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {S : Set (Fin d → ℤ)}
    {B B' : Board d} (h : MoveInSet k S B B') : Move k B B' := by
  rcases h with ⟨hk, x, v, hv, _, hB, rfl⟩
  exact (move_iff k B _).mpr ⟨hk, x, v, hv, hB, rfl⟩

theorem MoveInSet.mono {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {S T : Set (Fin d → ℤ)}
    (hST : S ⊆ T) {B B' : Board d} (h : MoveInSet k S B B') : MoveInSet k T B B' := by
  rcases h with ⟨hk, x, v, hv, hS, hB, rfl⟩
  exact ⟨hk, x, v, hv, fun j hj => hST (hS j hj), hB, rfl⟩

theorem MoveInSet.add_right {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {S : Set (Fin d → ℤ)}
    {B B' : Board d} (h : MoveInSet k S B B') (C : Board d) :
    MoveInSet k S (B + C) (B' + C) := by
  rcases h with ⟨hk, x, v, hv, hS, hB, rfl⟩
  refine ⟨hk, x, v, hv, hS, fun j hj => le_trans (hB j hj) (Nat.le_add_right _ _), ?_⟩
  ext y
  simp only [Pi.add_apply, moveBoard_def]
  split_ifs with h1 h2
  · omega
  · rcases h2 with ⟨j, hj, rfl⟩
    have hpos := hB j hj
    omega
  · rfl

theorem MoveInSet.eq_outside {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {S : Set (Fin d → ℤ)}
    {B B' : Board d} (h : MoveInSet k S B B') {y : Fin d → ℤ} (hy : y ∉ S) :
    B' y = B y := by
  rcases h with ⟨_, x, v, _, hS, _, rfl⟩
  refine moveBoard_other k B x v y fun j hj hEq => hy ?_
  rw [hEq]
  exact hS j hj

/-- Reflexive-transitive closure of `MoveInSet k S`: finite sequences of $k$-nacci jumps all of
whose involved squares lie inside $S$. -/
def ReachableInSet {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (S : Set (Fin d → ℤ))
    (B₀ B : Board d) : Prop :=
  Relation.ReflTransGen (MoveInSet k S) B₀ B

theorem reachableInSet_def {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (S : Set (Fin d → ℤ))
    (B₀ B : Board d) :
    ReachableInSet k S B₀ B = Relation.ReflTransGen (MoveInSet k S) B₀ B := by rfl

@[simp]
theorem reachableInSet_refl {d : ℕ} [DecidableEq (Fin d)] (k : ℕ) (S : Set (Fin d → ℤ))
    (B : Board d) : ReachableInSet k S B B :=
  Relation.ReflTransGen.refl

theorem ReachableInSet.trans {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {S : Set (Fin d → ℤ)}
    {B₀ B₁ B₂ : Board d} (h1 : ReachableInSet k S B₀ B₁)
    (h2 : ReachableInSet k S B₁ B₂) : ReachableInSet k S B₀ B₂ :=
  Relation.ReflTransGen.trans h1 h2

theorem MoveInSet.reachableInSet {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {S : Set (Fin d → ℤ)}
    {B B' : Board d} (h : MoveInSet k S B B') : ReachableInSet k S B B' :=
  Relation.ReflTransGen.single h

theorem ReachableInSet.mono {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {S T : Set (Fin d → ℤ)}
    (hST : S ⊆ T) {B₀ B : Board d} (h : ReachableInSet k S B₀ B) :
    ReachableInSet k T B₀ B := by
  induction h with
  | refl => exact reachableInSet_refl k T B₀
  | tail _ hstep ih => exact ih.trans (hstep.mono hST).reachableInSet

theorem ReachableInSet.reachable {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {S : Set (Fin d → ℤ)}
    {B₀ B : Board d} (h : ReachableInSet k S B₀ B) : Reachable k B₀ B := by
  induction h with
  | refl => exact reachable_refl k B₀
  | tail _ hstep ih => exact ih.trans hstep.move.reachable

theorem ReachableInSet.add_right {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {S : Set (Fin d → ℤ)}
    {B₀ B : Board d} (h : ReachableInSet k S B₀ B) (C : Board d) :
    ReachableInSet k S (B₀ + C) (B + C) := by
  induction h with
  | refl => exact reachableInSet_refl k S (B₀ + C)
  | tail _ hstep ih => exact ih.trans (hstep.add_right C).reachableInSet

theorem ReachableInSet.eq_outside {d : ℕ} [DecidableEq (Fin d)] {k : ℕ} {S : Set (Fin d → ℤ)}
    {B₀ B : Board d} (h : ReachableInSet k S B₀ B) {y : Fin d → ℤ} (hy : y ∉ S) :
    B y = B₀ y := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [hstep.eq_outside hy, ih]

private def step2 (B : Board 2) (x v : Fin 2 → ℤ) (y : Fin 2 → ℤ) : ℕ :=
  if y = x + (2 : ℤ) • v then B y + 1
  else if y = x ∨ y = x + v then B y - 1
  else B y

private lemma step2_eq_moveBoard (B : Board 2) (x v : Fin 2 → ℤ) :
    step2 B x v = moveBoard 2 B x v := by
  ext y
  rw [step2, moveBoard_def]
  have hiff : (y = x ∨ y = x + v) ↔ ∃ j : ℕ, j < 2 ∧ y = x + (j : ℤ) • v := by
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      have hcases : j = 0 ∨ j = 1 := by omega
      rcases hcases with rfl | rfl
      · left; simp
      · right; simp
  simp only [Nat.cast_ofNat, hiff]

private def quad1Board : Board 2 :=
  fun y => if 1 ≤ y 0 ∧ y 0 ≤ 4 ∧ 0 ≤ y 1 ∧ y 1 ≤ 4 then 1 else 0

private def isQuad1Pt (y : Fin 2 → ℤ) : Bool :=
  (1 ≤ y 0 && y 0 ≤ 4 && 0 ≤ y 1 && y 1 ≤ 4) || (y 0 == 0 && y 1 == 0)

private lemma mem_quad1_of_isQuad1Pt {y : Fin 2 → ℤ} (h : isQuad1Pt y = true) :
    y ∈ ({z : Fin 2 → ℤ | 1 ≤ z 0 ∧ z 0 ≤ 4 ∧ 0 ≤ z 1 ∧ z 1 ≤ 4} ∪ {0}) := by
  simp only [isQuad1Pt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨h0, h1⟩
  · left; exact ⟨h1, h2, h3, h4⟩
  · right
    ext i
    fin_cases i <;> simp [h0, h1]

private def isAxial2Bool (v : Fin 2 → ℤ) : Bool :=
  (v 0 == 1 && v 1 == 0) || (v 0 == -1 && v 1 == 0) ||
  (v 0 == 0 && v 1 == 1) || (v 0 == 0 && v 1 == -1)

private lemma isAxialUnitVec_of_isAxial2Bool {v : Fin 2 → ℤ} (h : isAxial2Bool v = true) :
    IsAxialUnitVec v := by
  simp only [isAxial2Bool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rw [isAxialUnitVec_iff]
  rcases h with (((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | ⟨h0, h1⟩)
  · refine ⟨0, 1, Or.inl rfl, ?_⟩; ext i; fin_cases i <;> simp [h0, h1]
  · refine ⟨0, -1, Or.inr rfl, ?_⟩; ext i; fin_cases i <;> simp [h0, h1]
  · refine ⟨1, 1, Or.inl rfl, ?_⟩; ext i; fin_cases i <;> simp [h0, h1]
  · refine ⟨1, -1, Or.inr rfl, ?_⟩; ext i; fin_cases i <;> simp [h0, h1]

private def checkMoves2 (B : Board 2) : List ((Fin 2 → ℤ) × (Fin 2 → ℤ)) → Bool
  | [] => true
  | (x, v) :: rest =>
    isAxial2Bool v &&
    isQuad1Pt x && isQuad1Pt (x + v) && isQuad1Pt (x + (2 : ℤ) • v) &&
    decide (1 ≤ B x) && decide (1 ≤ B (x + v)) &&
    checkMoves2 (step2 B x v) rest

private def runMoves2 (B : Board 2) : List ((Fin 2 → ℤ) × (Fin 2 → ℤ)) → Board 2
  | [] => B
  | (x, v) :: rest => runMoves2 (step2 B x v) rest

private lemma reachableInSet_of_checkMoves2 (B : Board 2)
    (ms : List ((Fin 2 → ℤ) × (Fin 2 → ℤ))) (h : checkMoves2 B ms = true) :
    ReachableInSet 2 ({y : Fin 2 → ℤ | 1 ≤ y 0 ∧ y 0 ≤ 4 ∧ 0 ≤ y 1 ∧ y 1 ≤ 4} ∪ {0})
      B (runMoves2 B ms) := by
  induction ms generalizing B with
  | nil => exact reachableInSet_refl 2 _ B
  | cons m rest ih =>
    rcases m with ⟨x, v⟩
    simp only [checkMoves2, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hv, hq0⟩, hq1⟩, hq2⟩, hB0⟩, hB1⟩, hrest⟩
    have hstep : MoveInSet 2
        ({y : Fin 2 → ℤ | 1 ≤ y 0 ∧ y 0 ≤ 4 ∧ 0 ≤ y 1 ∧ y 1 ≤ 4} ∪ {0})
        B (step2 B x v) := by
      refine ⟨le_rfl, x, v, isAxialUnitVec_of_isAxial2Bool hv, ?_, ?_,
        step2_eq_moveBoard B x v⟩
      · intro j hj
        have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases hcases with rfl | rfl | rfl
        · simpa using mem_quad1_of_isQuad1Pt hq0
        · simpa using mem_quad1_of_isQuad1Pt hq1
        · exact mem_quad1_of_isQuad1Pt hq2
      · intro j hj
        have hcases : j = 0 ∨ j = 1 := by omega
        rcases hcases with rfl | rfl
        · simpa using hB0
        · simpa using hB1
    exact hstep.reachableInSet.trans (ih (step2 B x v) hrest)

private def quad1Moves : List ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
  [ (![2, 0], ![-1, 0]),
    (![1, 2], ![0, -1]),
    (![2, 2], ![0, -1]),
    (![2, 0], ![-1, 0]),
    (![4, 0], ![-1, 0]),
    (![1, 4], ![0, -1]),
    (![4, 2], ![-1, 0]),
    (![2, 3], ![0, -1]),
    (![3, 1], ![-1, 0]),
    (![1, 2], ![0, -1]),
    (![2, 0], ![-1, 0]) ]

/-- **2D Quadrant 1 Lemma**: Starting from any boardstate on $\mathbb{Z}^2$ with at least one
checker on every square of $[1, 4] \times [0, 4]$, an explicit $11$-move sequence confined to
$([1, 4] \times [0, 4]) \cup \{(0, 0)\}$ increases the checker count at the origin by $3$. -/
theorem quadrant_add_three_2d (B₀ : Board 2)
    (hB₀ : ∀ y : Fin 2 → ℤ, 1 ≤ y 0 → y 0 ≤ 4 → 0 ≤ y 1 → y 1 ≤ 4 → 1 ≤ B₀ y) :
    ∃ B : Board 2,
      ReachableInSet 2 ({y : Fin 2 → ℤ | 1 ≤ y 0 ∧ y 0 ≤ 4 ∧ 0 ≤ y 1 ∧ y 1 ≤ 4} ∪ {0})
        B₀ B ∧ B 0 = B₀ 0 + 3 := by
  have hcheck : checkMoves2 quad1Board quad1Moves = true := by decide
  have hval0 : runMoves2 quad1Board quad1Moves 0 = 3 := by decide
  have hreach := reachableInSet_of_checkMoves2 quad1Board quad1Moves hcheck
  let C : Board 2 := fun y => B₀ y - quad1Board y
  have hdecomp : quad1Board + C = B₀ := by
    ext y
    simp only [Pi.add_apply, C, quad1Board]
    split_ifs with h
    · have := hB₀ y h.1 h.2.1 h.2.2.1 h.2.2.2
      omega
    · omega
  refine ⟨runMoves2 quad1Board quad1Moves + C, ?_, ?_⟩
  · simpa [hdecomp] using hreach.add_right C
  · simp only [Pi.add_apply, hval0, C, quad1Board]
    have h0 : ¬ (1 ≤ (0 : Fin 2 → ℤ) 0 ∧ (0 : Fin 2 → ℤ) 0 ≤ 4 ∧
        0 ≤ (0 : Fin 2 → ℤ) 1 ∧ (0 : Fin 2 → ℤ) 1 ≤ 4) := by simp
    simp only [h0, ↓reduceIte, Nat.sub_zero]
    omega

/-- Counterclockwise $90^\circ$ rotation on $\mathbb{Z}^2$: $(a, b) \mapsto (-b, a)$. -/
def rot90 (y : Fin 2 → ℤ) : Fin 2 → ℤ := ![-y 1, y 0]

theorem rot90_def (y : Fin 2 → ℤ) : rot90 y = ![-y 1, y 0] := by rfl

@[simp]
theorem rot90_zero : rot90 0 = 0 := by
  ext i
  fin_cases i <;> simp [rot90]

@[simp]
theorem rot90_apply_zero (y : Fin 2 → ℤ) : rot90 y 0 = -y 1 := by rfl

@[simp]
theorem rot90_apply_one (y : Fin 2 → ℤ) : rot90 y 1 = y 0 := by rfl

private def rot270 (y : Fin 2 → ℤ) : Fin 2 → ℤ := ![y 1, -y 0]

private lemma rot270_rot90 (y : Fin 2 → ℤ) : rot270 (rot90 y) = y := by
  ext i
  fin_cases i <;> simp [rot270, rot90]

private lemma rot90_rot270 (y : Fin 2 → ℤ) : rot90 (rot270 y) = y := by
  ext i
  fin_cases i <;> simp [rot270, rot90]

private lemma rot90_add (x y : Fin 2 → ℤ) : rot90 (x + y) = rot90 x + rot90 y := by
  ext i
  fin_cases i
  · simp [rot90]; ring
  · simp [rot90]

private lemma rot90_zsmul (c : ℤ) (v : Fin 2 → ℤ) : rot90 (c • v) = c • rot90 v := by
  ext i
  fin_cases i <;> simp [rot90]

private lemma isAxialUnitVec_rot90 {v : Fin 2 → ℤ} (hv : IsAxialUnitVec v) :
    IsAxialUnitVec (rot90 v) := by
  rw [isAxialUnitVec_iff] at hv ⊢
  rcases hv with ⟨i, s, hs, rfl⟩
  fin_cases i
  · refine ⟨1, s, hs, ?_⟩
    ext j
    fin_cases j <;> simp [rot90]
  · refine ⟨0, -s, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> simp
    · ext j
      fin_cases j <;> simp [rot90]

private lemma moveInSet_map_rot90 {k : ℕ} {S : Set (Fin 2 → ℤ)} {B B' : Board 2}
    (h : MoveInSet k S B B') :
    MoveInSet k (rot90 '' S) (B ∘ rot270) (B' ∘ rot270) := by
  rcases h with ⟨hk, x, v, hv, hS, hB, rfl⟩
  refine ⟨hk, rot90 x, rot90 v, isAxialUnitVec_rot90 hv, ?_, ?_, ?_⟩
  · intro j hj
    refine ⟨x + (j : ℤ) • v, hS j hj, ?_⟩
    rw [rot90_add, rot90_zsmul]
  · intro j hj
    simp only [Function.comp_apply]
    rw [← rot90_zsmul, ← rot90_add, rot270_rot90]
    exact hB j hj
  · ext y
    simp only [Function.comp_apply, moveBoard_def]
    have heq : ∀ j : ℕ, (y = rot90 x + (j : ℤ) • rot90 v) ↔
        rot270 y = x + (j : ℤ) • v := by
      intro j
      rw [← rot90_zsmul, ← rot90_add]
      constructor
      · intro hy; rw [hy, rot270_rot90]
      · intro hy; rw [← hy, rot90_rot270]
    have hex : (∃ j < k, y = rot90 x + (j : ℤ) • rot90 v) ↔
        (∃ j < k, rot270 y = x + (j : ℤ) • v) := by
      constructor
      · rintro ⟨j, hj, hy⟩; exact ⟨j, hj, (heq j).mp hy⟩
      · rintro ⟨j, hj, hy⟩; exact ⟨j, hj, (heq j).mpr hy⟩
    simp only [heq k, hex]

/-- Rotation invariance of localized reachability on $\mathbb{Z}^2$ under `rot90`. -/
theorem ReachableInSet.map_rot90 {k : ℕ} {S : Set (Fin 2 → ℤ)} {B₀ B : Board 2}
    (h : ReachableInSet k S B₀ B) :
    ReachableInSet k (rot90 '' S) (fun y => B₀ ![y 1, -y 0]) (fun y => B ![y 1, -y 0]) := by
  induction h with
  | refl => exact reachableInSet_refl k _ _
  | tail _ hstep ih => exact ih.trans (moveInSet_map_rot90 hstep).reachableInSet

private lemma quadrant_rot_add_three (r : ℕ) (B₀ : Board 2)
    (hB₀ : ∀ y : Fin 2 → ℤ, 1 ≤ y 0 → y 0 ≤ 4 → 0 ≤ y 1 → y 1 ≤ 4 →
      1 ≤ B₀ (rot90^[r] y)) :
    ∃ B : Board 2,
      ReachableInSet 2
        (rot90^[r] '' ({y : Fin 2 → ℤ | 1 ≤ y 0 ∧ y 0 ≤ 4 ∧ 0 ≤ y 1 ∧ y 1 ≤ 4} ∪ {0}))
        B₀ B ∧ B 0 = B₀ 0 + 3 := by
  induction r generalizing B₀ with
  | zero =>
    simpa using quadrant_add_three_2d B₀ hB₀
  | succ r ih =>
    have hB₀' : ∀ y : Fin 2 → ℤ, 1 ≤ y 0 → y 0 ≤ 4 → 0 ≤ y 1 → y 1 ≤ 4 →
        1 ≤ (B₀ ∘ rot90) (rot90^[r] y) := by
      intro y h1 h2 h3 h4
      simpa [Function.comp_apply, Function.iterate_succ_apply'] using hB₀ y h1 h2 h3 h4
    obtain ⟨B₁, hreach1, hval1⟩ := ih (B₀ ∘ rot90) hB₀'
    have hmap := hreach1.map_rot90
    have hinit : (fun y => (B₀ ∘ rot90) ![y 1, -y 0]) = B₀ := by
      ext y
      exact congrArg B₀ (rot90_rot270 y)
    have hset : rot90 '' (rot90^[r] ''
        ({y : Fin 2 → ℤ | 1 ≤ y 0 ∧ y 0 ≤ 4 ∧ 0 ≤ y 1 ∧ y 1 ≤ 4} ∪ {0})) =
        rot90^[r + 1] ''
        ({y : Fin 2 → ℤ | 1 ≤ y 0 ∧ y 0 ≤ 4 ∧ 0 ≤ y 1 ∧ y 1 ≤ 4} ∪ {0}) := by
      rw [← Set.image_comp, ← Function.iterate_succ']
    rw [hinit, hset] at hmap
    refine ⟨fun y => B₁ ![y 1, -y 0], hmap, ?_⟩
    have h0 : ![(0 : Fin 2 → ℤ) 1, -(0 : Fin 2 → ℤ) 0] = (0 : Fin 2 → ℤ) := by
      ext i; fin_cases i <;> simp
    dsimp only
    rw [h0, hval1]
    simp [Function.comp_apply]

/-- **2D 13-Checker Box Lemma**: Starting from any boardstate on $\mathbb{Z}^2$ with at least one
checker on every square of $[-4, 4]^2$, there is a finite sequence of $2$-jumping moves confined to
$[-4, 4]^2$ that increases the checker count at the origin by $12$ (producing at least $13$
checkers at the origin). -/
theorem box2d_pile_thirteen (B₀ : Board 2)
    (hB₀ : ∀ y : Fin 2 → ℤ, |y 0| ≤ 4 → |y 1| ≤ 4 → 1 ≤ B₀ y) :
    ∃ B : Board 2,
      ReachableInSet 2 {y : Fin 2 → ℤ | |y 0| ≤ 4 ∧ |y 1| ≤ 4} B₀ B ∧
      B 0 = B₀ 0 + 12 := by
  let Q₁ : Set (Fin 2 → ℤ) :=
    {y : Fin 2 → ℤ | 1 ≤ y 0 ∧ y 0 ≤ 4 ∧ 0 ≤ y 1 ∧ y 1 ≤ 4} ∪ {0}
  let Box4 : Set (Fin 2 → ℤ) := {y : Fin 2 → ℤ | |y 0| ≤ 4 ∧ |y 1| ≤ 4}
  have hrot_box : ∀ r y, y ∈ Q₁ → rot90^[r] y ∈ Box4 := by
    have hQ1 : ∀ y ∈ Q₁, y ∈ Box4 := by
      intro y hy
      rcases hy with ⟨h1, h2, h3, h4⟩ | rfl
      · exact ⟨abs_le.mpr ⟨by omega, h2⟩, abs_le.mpr ⟨by omega, h4⟩⟩
      · simp [Box4]
    intro r
    induction r with
    | zero => exact hQ1
    | succ r ih =>
      intro y hy
      have hprev := ih y hy
      simp only [Function.iterate_succ_apply', Box4, Set.mem_ofPred_eq,
        rot90_apply_zero, rot90_apply_one, abs_neg]
      exact ⟨hprev.2, hprev.1⟩
  have hsub_box : ∀ r, rot90^[r] '' Q₁ ⊆ Box4 := by
    rintro r _ ⟨y, hy, rfl⟩
    exact hrot_box r y hy
  have hdisj : ∀ s r : ℕ, s < r → r < 4 → ∀ y : Fin 2 → ℤ,
      1 ≤ y 0 → y 0 ≤ 4 → 0 ≤ y 1 → y 1 ≤ 4 → rot90^[r] y ∉ rot90^[s] '' Q₁ := by
    intro s r hsr hr y h1 h2 h3 h4 ⟨z, hz, hEq⟩
    have hEq0 := congrFun hEq 0
    have hEq1 := congrFun hEq 1
    have hcases : (s = 0 ∧ (r = 1 ∨ r = 2 ∨ r = 3)) ∨
        (s = 1 ∧ (r = 2 ∨ r = 3)) ∨ (s = 2 ∧ r = 3) := by omega
    rcases hcases with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        rot90_apply_zero, rot90_apply_one, neg_neg] at hEq0 hEq1
      rcases hz with ⟨z1, z2, z3, z4⟩ | rfl
      · omega
      · simp only [Pi.zero_apply] at hEq0 hEq1
        omega
  have hB₀_rot : ∀ r y, 1 ≤ y 0 → y 0 ≤ 4 → 0 ≤ y 1 → y 1 ≤ 4 → 1 ≤ B₀ (rot90^[r] y) := by
    intro r y h1 h2 h3 h4
    have hmem := hrot_box r y (Or.inl ⟨h1, h2, h3, h4⟩)
    exact hB₀ _ hmem.1 hmem.2
  obtain ⟨B₁, hreach1, hval1⟩ := quadrant_rot_add_three 0 B₀ (hB₀_rot 0)
  have hB₁_ge : ∀ r, 1 ≤ r → r < 4 → ∀ y : Fin 2 → ℤ,
      1 ≤ y 0 → y 0 ≤ 4 → 0 ≤ y 1 → y 1 ≤ 4 → 1 ≤ B₁ (rot90^[r] y) := by
    intro r hr1 hr4 y h1 h2 h3 h4
    rw [hreach1.eq_outside (hdisj 0 r (by omega) hr4 y h1 h2 h3 h4)]
    exact hB₀_rot r y h1 h2 h3 h4
  obtain ⟨B₂, hreach2, hval2⟩ := quadrant_rot_add_three 1 B₁ (hB₁_ge 1 le_rfl (by omega))
  have hB₂_ge : ∀ r, 2 ≤ r → r < 4 → ∀ y : Fin 2 → ℤ,
      1 ≤ y 0 → y 0 ≤ 4 → 0 ≤ y 1 → y 1 ≤ 4 → 1 ≤ B₂ (rot90^[r] y) := by
    intro r hr2 hr4 y h1 h2 h3 h4
    rw [hreach2.eq_outside (hdisj 1 r (by omega) hr4 y h1 h2 h3 h4)]
    exact hB₁_ge r (by omega) hr4 y h1 h2 h3 h4
  obtain ⟨B₃, hreach3, hval3⟩ := quadrant_rot_add_three 2 B₂ (hB₂_ge 2 le_rfl (by omega))
  have hB₃_ge : ∀ y : Fin 2 → ℤ,
      1 ≤ y 0 → y 0 ≤ 4 → 0 ≤ y 1 → y 1 ≤ 4 → 1 ≤ B₃ (rot90^[3] y) := by
    intro y h1 h2 h3 h4
    rw [hreach3.eq_outside (hdisj 2 3 (by omega) (by omega) y h1 h2 h3 h4)]
    exact hB₂_ge 3 (by omega) (by omega) y h1 h2 h3 h4
  obtain ⟨B₄, hreach4, hval4⟩ := quadrant_rot_add_three 3 B₃ hB₃_ge
  refine ⟨B₄, ?_, by omega⟩
  exact (((hreach1.mono (hsub_box 0)).trans (hreach2.mono (hsub_box 1))).trans
    (hreach3.mono (hsub_box 2))).trans (hreach4.mono (hsub_box 3))

private def embedLastTwo {d : ℕ} (p : Fin d → ℤ) (y : Fin 2 → ℤ) : Fin d → ℤ :=
  fun i => if i.1 = d - 2 then y 0 else if i.1 = d - 1 then y 1 else p i

private def liftLastTwo {d : ℕ} (hd3 : 3 ≤ d) (p : Fin d → ℤ) (B₀ : Board d)
    (B₂ : Board 2) : Board d :=
  fun x =>
    if ∀ i : Fin d, i.1 < d - 2 → x i = p i then
      B₂ ![x ⟨d - 2, by omega⟩, x ⟨d - 1, by omega⟩]
    else B₀ x

private lemma embedLastTwo_injective {d : ℕ} (hd3 : 3 ≤ d) (p : Fin d → ℤ) :
    Function.Injective (embedLastTwo p) := by
  intro y₁ y₂ hEq
  ext j
  fin_cases j
  · have h := congrFun hEq ⟨d - 2, by omega⟩
    simpa [embedLastTwo] using h
  · have h := congrFun hEq ⟨d - 1, by omega⟩
    have hne : d - 1 ≠ d - 2 := by omega
    simpa [embedLastTwo, hne] using h

private lemma liftLastTwo_embed {d : ℕ} (hd3 : 3 ≤ d) (p : Fin d → ℤ) (B₀ : Board d)
    (B₂ : Board 2) (y : Fin 2 → ℤ) :
    liftLastTwo hd3 p B₀ B₂ (embedLastTwo p y) = B₂ y := by
  have hcond : ∀ i : Fin d, i.1 < d - 2 → embedLastTwo p y i = p i := by
    intro i hi
    have h1 : i.1 ≠ d - 2 := by omega
    have h2 : i.1 ≠ d - 1 := by omega
    simp [embedLastTwo, h1, h2]
  unfold liftLastTwo
  rw [ite_eq_left_iff.mpr fun h => (h hcond).elim]
  congr 1
  ext j
  fin_cases j
  · simp [embedLastTwo]
  · have hne : d - 1 ≠ d - 2 := by omega
    simp [embedLastTwo, hne]

private lemma liftLastTwo_pullback {d : ℕ} (hd3 : 3 ≤ d) (p : Fin d → ℤ) (B₀ : Board d) :
    liftLastTwo hd3 p B₀ (fun y => B₀ (embedLastTwo p y)) = B₀ := by
  ext x
  dsimp only [liftLastTwo]
  split_ifs with h
  · congr 1
    ext i
    simp only [embedLastTwo]
    split_ifs with h1 h2
    · exact congrArg x (Fin.ext h1.symm)
    · exact congrArg x (Fin.ext h2.symm)
    · exact (h i (by omega)).symm
  · rfl

private lemma move_liftLastTwo {d : ℕ} (hd3 : 3 ≤ d) (p : Fin d → ℤ) (B₀ : Board d)
    {k : ℕ} {S : Set (Fin 2 → ℤ)} {A A' : Board 2} (h : MoveInSet k S A A') :
    Move k (liftLastTwo hd3 p B₀ A) (liftLastTwo hd3 p B₀ A') := by
  rcases h with ⟨hk, x₂, v₂, hv₂, _, hA, rfl⟩
  let v : Fin d → ℤ := fun i => if i.1 = d - 2 then v₂ 0 else if i.1 = d - 1 then v₂ 1 else 0
  have hv : IsAxialUnitVec v := by
    rw [isAxialUnitVec_iff] at hv₂ ⊢
    rcases hv₂ with ⟨j, s, hs, rfl⟩
    fin_cases j
    · refine ⟨⟨d - 2, by omega⟩, s, hs, ?_⟩
      ext i
      simp only [v]
      by_cases hi : i.1 = d - 2
      · have hfin : i = ⟨d - 2, by omega⟩ := Fin.ext hi
        simp [hfin]
      · have hfin : i ≠ ⟨d - 2, by omega⟩ := fun h => hi (congrArg Fin.val h)
        by_cases hi2 : i.1 = d - 1
        · have hne : d - 1 ≠ d - 2 := by omega
          simp [hi2, Pi.single_eq_of_ne hfin, hne]
        · simp [hi, hi2, Pi.single_eq_of_ne hfin]
    · refine ⟨⟨d - 1, by omega⟩, s, hs, ?_⟩
      ext i
      simp only [v]
      by_cases hi : i.1 = d - 1
      · have hfin : i = ⟨d - 1, by omega⟩ := Fin.ext hi
        have hne : d - 1 ≠ d - 2 := by omega
        simp [hfin, hne]
      · have hfin : i ≠ ⟨d - 1, by omega⟩ := fun h => hi (congrArg Fin.val h)
        by_cases hi2 : i.1 = d - 2
        · simp [hi2, Pi.single_eq_of_ne hfin]
        · simp [hi, hi2, Pi.single_eq_of_ne hfin]
  have hemb_add : ∀ j : ℕ,
      embedLastTwo p x₂ + (j : ℤ) • v = embedLastTwo p (x₂ + (j : ℤ) • v₂) := by
    intro j
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, embedLastTwo, v]
    split_ifs <;> ring
  refine (move_iff k _ _).mpr ⟨hk, embedLastTwo p x₂, v, hv, ?_, ?_⟩
  · intro j hj
    rw [hemb_add j, liftLastTwo_embed]
    exact hA j hj
  · ext w
    rw [moveBoard_def]
    by_cases hpre : ∀ i : Fin d, i.1 < d - 2 → w i = p i
    · let y : Fin 2 → ℤ := ![w ⟨d - 2, by omega⟩, w ⟨d - 1, by omega⟩]
      have hw : w = embedLastTwo p y := by
        ext i
        simp only [embedLastTwo, y]
        split_ifs with h1 h2
        · exact congrArg w (Fin.ext h1)
        · exact congrArg w (Fin.ext h2)
        · exact hpre i (by omega)
      have heq : ∀ j : ℕ, (w = embedLastTwo p x₂ + (j : ℤ) • v) ↔
          y = x₂ + (j : ℤ) • v₂ := by
        intro j
        rw [hemb_add j, hw]
        exact (embedLastTwo_injective hd3 p).eq_iff
      have hex : (∃ j < k, w = embedLastTwo p x₂ + (j : ℤ) • v) ↔
          (∃ j < k, y = x₂ + (j : ℤ) • v₂) := by
        constructor
        · rintro ⟨j, hj, hEq⟩; exact ⟨j, hj, (heq j).mp hEq⟩
        · rintro ⟨j, hj, hEq⟩; exact ⟨j, hj, (heq j).mpr hEq⟩
      have hleft : liftLastTwo hd3 p B₀ (moveBoard k A x₂ v₂) w = moveBoard k A x₂ v₂ y := by
        rw [hw, liftLastTwo_embed]
      have hcur : liftLastTwo hd3 p B₀ A w = A y := by
        rw [hw, liftLastTwo_embed]
      rw [hleft, hcur, moveBoard_def]
      simp only [heq k, hex]
    · have hne : ∀ j : ℕ, w ≠ embedLastTwo p x₂ + (j : ℤ) • v := by
        intro j hEq
        apply hpre
        intro i hi
        have h1 : i.1 ≠ d - 2 := by omega
        have h2 : i.1 ≠ d - 1 := by omega
        have hc := congrFun hEq i
        simpa [embedLastTwo, v, h1, h2] using hc
      have hne_k : w ≠ embedLastTwo p x₂ + (k : ℤ) • v := hne k
      have hnex : ¬ ∃ j < k, w = embedLastTwo p x₂ + (j : ℤ) • v := by
        rintro ⟨j, _, hEq⟩
        exact hne j hEq
      dsimp only [liftLastTwo]
      simp only [hpre, hne_k, hnex, ↓reduceIte]

private lemma reachable_liftLastTwo {d : ℕ} (hd3 : 3 ≤ d) (p : Fin d → ℤ) (B₀ : Board d)
    {k : ℕ} {S : Set (Fin 2 → ℤ)} {A A' : Board 2} (h : ReachableInSet k S A A') :
    Reachable k (liftLastTwo hd3 p B₀ A) (liftLastTwo hd3 p B₀ A') := by
  induction h with
  | refl => exact reachable_refl k _
  | tail _ hstep ih => exact ih.trans (move_liftLastTwo hd3 p B₀ hstep).reachable

/-- **Higher-Dimensional 13-Checker Slice Lemma**: In dimension $d \ge 3$, for every box radius
$R \in \mathbb{N}$ there is a boardstate reachable from `initialBoard 1 d` in the $k = 2$ game
that has at least $13$ checkers on every square $x \in \mathbb{Z}^d$ with $-R \le x_0 \le 0$,
$|x_i| \le R$ for $0 < i < d - 2$, and $x_{d-2} = x_{d-1} = 0$. -/
theorem exists_reachable_last_two_pile_thirteen {d : ℕ} (hd3 : 3 ≤ d) (R : ℕ) :
    ∃ B : Board d, Reachable 2 (initialBoard 1 d) B ∧
      ∀ x : Fin d → ℤ,
        -(R : ℤ) ≤ x ⟨0, by omega⟩ → x ⟨0, by omega⟩ ≤ 0 →
        (∀ i : Fin d, 0 < i.1 → i.1 < d - 2 → |x i| ≤ (R : ℤ)) →
        x ⟨d - 2, by omega⟩ = 0 → x ⟨d - 1, by omega⟩ = 0 →
        13 ≤ B x := by
  let coordBox : Fin d → Finset ℤ := fun i =>
    if i.1 = 0 then Finset.Icc (-(R : ℤ)) 0
    else if i.1 < d - 2 then Finset.Icc (-(R : ℤ)) (R : ℤ)
    else {0}
  let P : Finset (Fin d → ℤ) := Fintype.piFinset coordBox
  have hmemP : ∀ x : Fin d → ℤ, x ∈ P ↔
      -(R : ℤ) ≤ x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ ≤ 0 ∧
      (∀ i : Fin d, 0 < i.1 → i.1 < d - 2 → |x i| ≤ (R : ℤ)) ∧
      x ⟨d - 2, by omega⟩ = 0 ∧ x ⟨d - 1, by omega⟩ = 0 := by
    intro x
    rw [Fintype.mem_piFinset]
    constructor
    · intro hx
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h0 := hx ⟨0, by omega⟩
        simp only [coordBox, ↓reduceIte, Finset.mem_Icc] at h0
        exact h0.1
      · have h0 := hx ⟨0, by omega⟩
        simp only [coordBox, ↓reduceIte, Finset.mem_Icc] at h0
        exact h0.2
      · intro i hi0 hid
        have hi := hx i
        have hne : i.1 ≠ 0 := by omega
        simp only [coordBox, hne, hid, ↓reduceIte, Finset.mem_Icc] at hi
        exact abs_le.mpr hi
      · have hd2 := hx ⟨d - 2, by omega⟩
        have hne0 : d - 2 ≠ 0 := by omega
        have hnlt : ¬ (d - 2 < d - 2) := Nat.lt_irrefl _
        simpa [coordBox, hne0, hnlt] using hd2
      · have hd1 := hx ⟨d - 1, by omega⟩
        have hne0 : d - 1 ≠ 0 := by omega
        have hnlt : ¬ (d - 1 < d - 2) := by omega
        simpa [coordBox, hne0, hnlt] using hd1
    · rintro ⟨hx0l, hx0u, hmid, hxd2, hxd1⟩ i
      simp only [coordBox]
      split_ifs with h0 hlt
      · have hfin : i = ⟨0, by omega⟩ := Fin.ext h0
        rw [hfin]
        exact Finset.mem_Icc.mpr ⟨hx0l, hx0u⟩
      · exact Finset.mem_Icc.mpr (abs_le.mp (hmid i (by omega) hlt))
      · rw [Finset.mem_singleton]
        have hcases : i.1 = d - 2 ∨ i.1 = d - 1 := by omega
        rcases hcases with heq | heq
        · have hfin : i = ⟨d - 2, by omega⟩ := Fin.ext heq
          rw [hfin]; exact hxd2
        · have hfin : i = ⟨d - 1, by omega⟩ := Fin.ext heq
          rw [hfin]; exact hxd1
  have hind : ∀ S : Finset (Fin d → ℤ), S ⊆ P →
      ∃ B : Board d, Reachable 2 (initialBoard 1 d) B ∧
        (∀ p ∈ S, 13 ≤ B p) ∧
        (∀ q ∈ P, q ∉ S → ∀ y : Fin 2 → ℤ, B (embedLastTwo q y) = 1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨initialBoard 1 d, reachable_refl 2 _, by simp, ?_⟩
      intro q hq _ y
      have hq0 : q ⟨0, by omega⟩ ≤ 0 := ((hmemP q).mp hq).2.1
      have hemb0 : embedLastTwo q y ⟨0, by omega⟩ = q ⟨0, by omega⟩ := by
        have h1 : (0 : ℕ) ≠ d - 2 := by omega
        have h2 : (0 : ℕ) ≠ d - 1 := by omega
        simp [embedLastTwo, h1, h2]
      rw [initialBoard_of_le_zero (by omega : 0 < d) (by rw [hemb0]; exact hq0)]
    | @insert p S hpS ih =>
      intro hsub
      have hpP : p ∈ P := hsub (Finset.mem_insert_self p S)
      have hSP : S ⊆ P := Finset.Subset.trans (Finset.subset_insert p S) hsub
      obtain ⟨B₁, hreach1, hge1, hfree1⟩ := ih hSP
      have hfiber_one : ∀ y : Fin 2 → ℤ, B₁ (embedLastTwo p y) = 1 := hfree1 p hpP hpS
      obtain ⟨B₂, hreach2, hval2⟩ := box2d_pile_thirteen (fun y => B₁ (embedLastTwo p y))
        (fun y _ _ => by rw [hfiber_one y])
      let B : Board d := liftLastTwo hd3 p B₁ B₂
      have hstep : Reachable 2 B₁ B := by
        have h := reachable_liftLastTwo hd3 p B₁ hreach2
        rwa [liftLastTwo_pullback] at h
      have hdiff_prefix : ∀ q ∈ P, q ≠ p → ∃ i : Fin d, i.1 < d - 2 ∧ q i ≠ p i := by
        intro q hq hqp
        by_contra hall
        push Not at hall
        apply hqp
        ext i
        by_cases hi : i.1 < d - 2
        · exact hall i hi
        · have hp_end := ((hmemP p).mp hpP).2.2.2
          have hq_end := ((hmemP q).mp hq).2.2.2
          have hcases : i.1 = d - 2 ∨ i.1 = d - 1 := by omega
          rcases hcases with heq | heq
          · have hfin : i = ⟨d - 2, by omega⟩ := Fin.ext heq
            rw [hfin, hq_end.1, hp_end.1]
          · have hfin : i = ⟨d - 1, by omega⟩ := Fin.ext heq
            rw [hfin, hq_end.2, hp_end.2]
      refine ⟨B, hreach1.trans hstep, ?_, ?_⟩
      · intro q hq
        rw [Finset.mem_insert] at hq
        rcases hq with hqp | hqS
        · subst hqp
          have hp_emb : q = embedLastTwo q 0 := by
            have hp_end := ((hmemP q).mp hpP).2.2.2
            ext i
            simp only [embedLastTwo]
            split_ifs with h1 h2
            · have hfin : i = ⟨d - 2, by omega⟩ := Fin.ext h1
              rw [hfin, hp_end.1]; rfl
            · have hfin : i = ⟨d - 1, by omega⟩ := Fin.ext h2
              rw [hfin, hp_end.2]; rfl
            · rfl
          have hBq : B q = B₂ 0 := by
            rw [hp_emb]
            exact liftLastTwo_embed hd3 q B₁ B₂ 0
          rw [hBq, hval2, hfiber_one 0]
        · have hqp : q ≠ p := fun hEq => hpS (hEq ▸ hqS)
          obtain ⟨i, hi, hne⟩ := hdiff_prefix q (hSP hqS) hqp
          have hnot : ¬ (∀ j : Fin d, j.1 < d - 2 → q j = p j) := fun h => hne (h i hi)
          have hBq : B q = B₁ q := by simp [B, liftLastTwo, hnot]
          rw [hBq]
          exact hge1 q hqS
      · intro q hqP hqnot y
        have hqp : q ≠ p := fun hEq => hqnot (hEq ▸ Finset.mem_insert_self p S)
        have hqS : q ∉ S := fun hmem => hqnot (Finset.mem_insert_of_mem hmem)
        obtain ⟨i, hi, hne⟩ := hdiff_prefix q hqP hqp
        have hnot : ¬ (∀ j : Fin d, j.1 < d - 2 → embedLastTwo q y j = p j) := by
          intro h
          have h1 : i.1 ≠ d - 2 := by omega
          have h2 : i.1 ≠ d - 1 := by omega
          have hiEq := h i hi
          exact hne (by simpa [embedLastTwo, h1, h2] using hiEq)
        have hBq : B (embedLastTwo q y) = B₁ (embedLastTwo q y) := by
          simp [B, liftLastTwo, hnot]
        rw [hBq]
        exact hfree1 q hqP hqS y
  obtain ⟨B, hreach, hge, _⟩ := hind P (Finset.Subset.refl P)
  exact ⟨B, hreach, fun x h1 h2 h3 h4 h5 => hge x ((hmemP x).mpr ⟨h1, h2, h3, h4, h5⟩)⟩

end Papers.arxiv_2408_08856
