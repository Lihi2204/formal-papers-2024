module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Logachov, O. Logachova, A. Yambartsev,
   "Moderate, large and super large deviations principles for Poisson process with uniform
   catastrophes", arXiv:2411.19255, https://arxiv.org/abs/2411.19255, DOI:
   https://doi.org/10.46298/cm.14900. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19255.CatastropheBlock

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Theorems 2.4, 2.5, and 2.7: Law of Large Numbers, Linear LDP, and Superlinear SLDP

This module formalizes three of the four main theorems of Logachov, Logachova, and Yambartsev
(`arXiv:2411.19255`, `cimart.tex:238-260, 275-293, 709-760`):

1. **Theorem 2.4 (`\label{t2.1}`, Law of Large Numbers, `cimart.tex:238-243`)**:
   Under condition (\ref{1.3}) (`ExistsPowerGrowthScaling φ`), `sup_{t ∈ [0, 1]} ξ_T(t) → 0`
   almost surely (`theorem_2_1_lln_ae`), and in particular
   `P (limsup_{T → ∞} sup_{t ∈ [0, 1]} ξ_T(t) > ε) = 0` (`theorem_2_1_lln`) and
   `P (lim_{T → ∞} sup_{t ∈ [0, 1]} ξ_T(t) > ε) = 0` (`theorem_2_1_lln_limUnder`) for every
   `ε > 0`.
2. **Theorem 2.5 (`\label{t1.1}`, Linear Regime LDP, `cimart.tex:247-260, 291-293`)**:
   Under condition (\ref{15.11.2024-1}) (`IsLinearScaling φ k`), `ξ_T(1)` satisfies the LDP with
   normalization `φ(T)` and good rate function `J_k = linearRate alpha lam mu k`
   (`theorem_1_1_linear_ldp`, `theorem_1_1_linear_hasLDP`).
3. **Theorem 2.7 (`\label{t2.3}`, Superlinear Regime SLDP, `cimart.tex:275-286, 709-760`)**:
   Under condition (\ref{1.4}) (`IsSuperlinearScaling φ`), `ξ_T(1)` satisfies the SLDP with
   normalization `ψ(T) = φ(T) ln(φ(T) / T)` and good rate function `I_2 = superRate`
   (`theorem_2_3_superlinear_ldp`, `theorem_2_3_superlinear_hasLDP`).

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19255

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

variable {Ω : Type*}

/-- Scaling helper: if `p ≤ ENNReal.ofReal (Real.exp (ψ T * y))` and `0 < ψ T`, then
`invNormSpeed ψ T * ENNReal.log p ≤ y`. -/
private theorem invNormSpeed_mul_log_le_of_le_exp {ψ : ℝ → ℝ} {T y : ℝ}
    (hψT : 0 < ψ T) {p : ℝ≥0∞} (hp : p ≤ ENNReal.ofReal (Real.exp (ψ T * y))) :
    ((invNormSpeed ψ T : ℝ) : EReal) * ENNReal.log p ≤ (y : EReal) := by
  have hlog : ENNReal.log p ≤ ((ψ T * y : ℝ) : EReal) := by
    refine (ENNReal.log_monotone hp).trans_eq ?_
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  refine (mul_le_mul_of_nonneg_left hlog
    (by exact_mod_cast (invNormSpeed ψ T).coe_nonneg)).trans_eq ?_
  rw [← EReal.coe_mul]
  congr 1
  simp only [invNormSpeed_apply, NNReal.coe_inv, Real.coe_toNNReal _ hψT.le]
  field_simp [hψT.ne']

/-! ### Section 1: Theorem 2.4 (`\label{t2.1}`, Law of Large Numbers) -/

/-- Supremum `\sup_{t \in [0, 1]} \xi_T(t)` of the scaled process over `[0, 1]`
(`cimart.tex:241`). -/
def xiScaledSup [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) (φ : ℝ → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  sSup ((fun t : ℝ ↦ M.xiScaled φ T t ω) '' Icc 0 1)

/-- Unapplied definitional equality for `xiScaledSup`. -/
theorem xiScaledSup_def [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) (φ : ℝ → ℝ) (T : ℝ) (ω : Ω) :
    xiScaledSup M φ T ω = sSup ((fun t : ℝ ↦ M.xiScaled φ T t ω) '' Icc 0 1) := by
  rfl

private theorem xiScaledSup_bddAbove [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hφ : 0 ≤ φ T) (ω : Ω) :
    BddAbove ((fun t : ℝ ↦ M.xiScaled φ T t ω) '' Icc 0 1) := by
  refine ⟨((M.ν₁ T ω + 1 : ℕ) : ℝ) / φ T, ?_⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  dsimp only
  rw [M.xiScaled_apply]
  refine div_le_div_of_nonneg_right ?_ hφ
  have hTt0 : 0 ≤ T * t := mul_nonneg hT ht0
  have hTt1 : T * t ≤ T := by nlinarith
  have hle : M.xi (T * t) ω ≤ M.ν₁ T ω + 1 :=
    (M.xi_le_nu1_add_one hTt0 ω).trans (Nat.add_le_add_right (M.ν₁_mono ω hTt1) 1)
  rw [M.xi_eq_xiFrom_zero] at hle
  exact_mod_cast hle

/-- The supremum `xiScaledSup M φ T ω` is nonnegative whenever `0 ≤ T` and `0 ≤ φ T`. -/
theorem xiScaledSup_nonneg [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hφ : 0 ≤ φ T) (ω : Ω) :
    0 ≤ xiScaledSup M φ T ω := by
  rw [xiScaledSup_def]
  have h0 : (0 : ℝ) ≤ M.xiScaled φ T 0 ω := M.xiScaled_nonneg hφ 0 ω
  exact h0.trans (le_csSup (xiScaledSup_bddAbove M hT hφ ω) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

private theorem xiScaledSup_le [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ} {T B : ℝ} {ω : Ω}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, M.xiScaled φ T t ω ≤ B) :
    xiScaledSup M φ T ω ≤ B := by
  rw [xiScaledSup_def]
  refine csSup_le ⟨M.xiScaled φ T 0 ω, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hB t ht

/-- Summability of `n ↦ C * n * exp (-κ * n^a)` for `a > 0`, `κ > 0`, `C ≥ 0`. -/
private theorem summable_nat_mul_exp_neg_rpow {a κ C : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hC : 0 ≤ C) :
    Summable (fun n : ℕ ↦ C * (n : ℝ) * Real.exp (-κ * (n : ℝ) ^ a)) := by
  let p : ℕ := ⌈3 / a⌉₊
  have hpa : (3 : ℝ) ≤ (p : ℝ) * a := (div_le_iff₀ ha).mp (Nat.le_ceil (3 / a))
  let B : ℝ := C * ((p.factorial : ℝ) / κ ^ p)
  have hsum : Summable (fun n : ℕ ↦ B * (1 / (n : ℝ) ^ (2 : ℕ))) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left B
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    set x : ℝ := κ * (n : ℝ) ^ a
    have hx_pos : 0 < x := by positivity
    have hfac : x ^ p / (p.factorial : ℝ) ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x hx_pos.le p
    have hexp_le : Real.exp (-x) ≤ (p.factorial : ℝ) / x ^ p := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hx_pos p), inv_mul_eq_div,
        div_le_iff₀ (Real.exp_pos x)]
      have h2 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))).mp hfac
      linarith
    have hpow_ge : (n : ℝ) ^ (3 : ℕ) ≤ ((n : ℝ) ^ a) ^ p := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ a) p, ← Real.rpow_mul hn_pos.le, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
      simpa [mul_comm] using hpa
    have hxpow_ge : κ ^ p * (n : ℝ) ^ (3 : ℕ) ≤ x ^ p := by
      dsimp only [x]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg hκ.le p)
    have hbound1 : Real.exp (-x) ≤ ((p.factorial : ℝ) / κ ^ p) / (n : ℝ) ^ (3 : ℕ) := by
      refine hexp_le.trans ?_
      rw [div_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (mul_pos (pow_pos hκ p) (pow_pos hn_pos 3)) hxpow_ge
    have hmul : C * (n : ℝ) * Real.exp (-κ * (n : ℝ) ^ a) ≤
        C * (n : ℝ) * (((p.factorial : ℝ) / κ ^ p) / (n : ℝ) ^ (3 : ℕ)) := by
      have hx_eq : -κ * (n : ℝ) ^ a = -x := by dsimp [x]; ring
      rw [hx_eq]
      exact mul_le_mul_of_nonneg_left hbound1 (by positivity)
    refine hmul.trans_eq ?_
    dsimp only [B]
    field_simp [hn_pos.ne']

/-- Exponential tail bound for `sup_{s ∈ [0, n]} ξ(s) > n^a` via block partitioning and
`prob_stay_above_block_le`. -/
private theorem eventually_prob_exists_xi_gt_rpow_le [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ κ > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop,
      P.real {ω | ∃ s ∈ Icc (0 : ℝ) (n : ℝ), (n : ℝ) ^ a < (M.xi s ω : ℝ)} ≤
        C * (n : ℝ) * Real.exp (-κ * (n : ℝ) ^ a) := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  have hlm : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  let r₁ : ℝ := alpha * lam / (lam + mu)
  let r₂ : ℝ := alpha * mu / (lam + mu)
  have hr₁ : 0 < r₁ := div_pos (mul_pos M.alpha_pos M.lam_pos) hlm
  have hr₂ : 0 < r₂ := div_pos (mul_pos M.alpha_pos M.mu_pos) hlm
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  let L₀ : ℝ := min 1 (1 / (8 * r₁ * (Real.exp 1 - 1)))
  have hL₀_pos : 0 < L₀ := lt_min zero_lt_one (by positivity)
  have hL₀_bound : 2 * r₁ * L₀ * (Real.exp 1 - 1) ≤ 1 / 4 := by
    have h1 : L₀ * (8 * r₁ * (Real.exp 1 - 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  let v₀ : ℝ := r₂ * L₀ / (4 * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hv₀_pos : 0 < v₀ := by positivity
  let κ : ℝ := min (1 / 4) (r₂ * L₀ / 4)
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  let C : ℝ := 4 * (1 / L₀ + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨κ, hκ_pos, C, hC_pos, ?_⟩
  have hrpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha.1).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hrpow_top.eventually_ge_atTop 4,
    hrpow_top.eventually_ge_atTop (2 / v₀),
    hrpow_top.eventually_ge_atTop (2 * (Real.exp (2 / v₀) + 1))] with n hn1 hn4 hnv hne
  classical
  let na : ℝ := (n : ℝ) ^ a
  have hna_pos : 0 < na := by linarith
  let L : ℝ := L₀ * na
  have hL_pos : 0 < L := mul_pos hL₀_pos hna_pos
  let K : ℕ := ⌊(n : ℝ) / L⌋₊ + 1
  let m : ℕ := ⌊na / 2⌋₊
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by dsimp [na]; linarith)
  have hm_le : (m : ℝ) ≤ na / 2 := Nat.floor_le (by positivity)
  have hm_ge_exp : Real.exp (2 / v₀) ≤ (m : ℝ) := by
    linarith [Nat.lt_floor_add_one (na / 2)]
  let N : ℕ := ⌊v₀ * na⌋₊
  have hN_le : (N : ℝ) ≤ v₀ * na := Nat.floor_le (by positivity)
  have hN_ge : (v₀ / 2) * na ≤ (N : ℝ) := by
    have hvna : 2 ≤ v₀ * na := (div_le_iff₀' hv₀_pos).mp hnv
    linarith [Nat.lt_floor_add_one (v₀ * na)]
  let A : ℕ → Set Ω := fun i ↦
    {ω | na / 2 ≤ ((M.ν₁ (((i + 2 : ℕ) : ℝ) * L) ω - M.ν₁ ((i : ℝ) * L) ω : ℕ) : ℝ)}
  let B : ℕ → Set Ω := fun i ↦
    {ω | (∃ t ∈ Icc ((i : ℝ) * L) (((i + 1 : ℕ) : ℝ) * L), M.xi t ω ≤ m) ∧
      (∀ t ∈ Icc (((i + 1 : ℕ) : ℝ) * L) (((i + 2 : ℕ) : ℝ) * L), m < M.xi t ω)}
  have hsub : {ω | ∃ s ∈ Icc (0 : ℝ) (n : ℝ), na < (M.xi s ω : ℝ)} ⊆
      ⋃ i ∈ Finset.range K, (A i ∪ B i) := by
    rintro ω ⟨s, ⟨hs0, hsn⟩, hsgt⟩
    let j : ℕ := ⌊s / L⌋₊
    have hjK : j < K :=
      Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hsn hL_pos.le))
    have hjs_lo : (j : ℝ) * L ≤ s :=
      (le_div_iff₀ hL_pos).mp (Nat.floor_le (div_nonneg hs0 hL_pos.le))
    have hjs_hi : s ≤ ((j + 1 : ℕ) : ℝ) * L := by
      have h1 := (div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one (s / L))
      push_cast; linarith
    let S : Finset ℕ := (Finset.range (j + 1)).filter fun i ↦
      ∃ u ∈ Icc ((i : ℝ) * L) (min (((i + 1 : ℕ) : ℝ) * L) s), M.xi u ω ≤ m
    have h0S : 0 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ j), 0, ?_, by simp⟩
      simp only [Nat.cast_zero, zero_mul, mem_Icc, le_rfl, true_and, le_min_iff]
      exact ⟨by positivity, hs0⟩
    let i : ℕ := S.max' ⟨0, h0S⟩
    have hiS : i ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hi_le_j : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hiS).1)
    obtain ⟨u, ⟨hu_lo, hu_hi⟩, hxi_u⟩ := (Finset.mem_filter.mp hiS).2
    have hu_le_s : u ≤ s := (le_min_iff.mp hu_hi).2
    have hu_le_i1 : u ≤ ((i + 1 : ℕ) : ℝ) * L := (le_min_iff.mp hu_hi).1
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (lt_of_le_of_lt hi_le_j hjK), ?_⟩
    by_cases hji : j ≤ i + 1
    · left
      change na / 2 ≤ ((M.ν₁ (((i + 2 : ℕ) : ℝ) * L) ω - M.ν₁ ((i : ℝ) * L) ω : ℕ) : ℝ)
      have hs_le_i2 : s ≤ ((i + 2 : ℕ) : ℝ) * L := by
        have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j + 1 ≤ i + 2)
        exact hjs_hi.trans (mul_le_mul_of_nonneg_right h1 hL_pos.le)
      have hgrowth := M.xiFrom_le_max_add_nu1_sub 0 (le_trans (by positivity) hu_lo) hu_le_s ω
      have hν1 : M.ν₁ ((i : ℝ) * L) ω ≤ M.ν₁ u ω := M.ν₁_mono ω hu_lo
      have hν2 : M.ν₁ s ω ≤ M.ν₁ (((i + 2 : ℕ) : ℝ) * L) ω := M.ν₁_mono ω hs_le_i2
      simp only [M.xi_eq_xiFrom_zero] at hxi_u hsgt
      have hle_nat : M.xiFrom 0 s ω ≤
          m + (M.ν₁ (((i + 2 : ℕ) : ℝ) * L) ω - M.ν₁ ((i : ℝ) * L) ω) := by omega
      have hle_real : (M.xiFrom 0 s ω : ℝ) ≤
          (m : ℝ) + ((M.ν₁ (((i + 2 : ℕ) : ℝ) * L) ω - M.ν₁ ((i : ℝ) * L) ω : ℕ) : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    · right
      refine ⟨⟨u, ⟨hu_lo, hu_le_i1⟩, hxi_u⟩, ?_⟩
      have hi2_le_s : ((i + 2 : ℕ) : ℝ) * L ≤ s := by
        have h1 : ((i + 2 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ j)
        exact (mul_le_mul_of_nonneg_right h1 hL_pos.le).trans hjs_lo
      have hi1_not : i + 1 ∉ S := fun hmem ↦ by
        have hle := Finset.le_max' S (i + 1) hmem; omega
      intro t ⟨ht1, ht2⟩
      by_contra hle
      push Not at hle
      exact hi1_not (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), t, ⟨ht1, le_min ht2 (ht2.trans hi2_le_s)⟩, hle⟩)
  have hκ1_na : κ * na ≤ (1 / 4) * na := mul_le_mul_of_nonneg_right (min_le_left _ _) hna_pos.le
  have hκ2_na : κ * na ≤ (r₂ * L₀ / 4) * na :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hna_pos.le
  have hr1_na : (2 * r₁ * L₀ * (Real.exp 1 - 1)) * na ≤ (1 / 4) * na :=
    mul_le_mul_of_nonneg_right hL₀_bound hna_pos.le
  have hA_bound : ∀ i : ℕ, P.real (A i) ≤ Real.exp (-κ * na) := by
    intro i
    have hs0 : 0 ≤ (i : ℝ) * L := by positivity
    have hs02 : (i : ℝ) * L ≤ ((i + 2 : ℕ) : ℝ) * L := by
      have h1 : (i : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right i 2
      exact mul_le_mul_of_nonneg_right h1 hL_pos.le
    have h := poisson_upper_tail_le_exp (M.hasLaw_ν₁_sub hs0 hs02) zero_lt_one (na / 2)
    have hdiff : ((i + 2 : ℕ) : ℝ) * L - (i : ℝ) * L = 2 * L := by push_cast; ring
    have hnn : 0 ≤ alpha * lam / (lam + mu) * (((i + 2 : ℕ) : ℝ) * L - (i : ℝ) * L) := by
      rw [hdiff]; exact mul_nonneg hr₁.le (by positivity)
    rw [Real.coe_toNNReal _ hnn, hdiff] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have h1 : alpha * lam / (lam + mu) * (2 * L) * (Real.exp 1 - 1) =
        (2 * r₁ * L₀ * (Real.exp 1 - 1)) * na := by
      dsimp only [r₁, L]; ring
    rw [h1]
    linarith [hr1_na, hκ1_na]
  have hB_bound : ∀ i : ℕ, P.real (B i) ≤ 3 * Real.exp (-κ * na) := by
    intro i
    have hs0 : 0 ≤ (i : ℝ) * L := by positivity
    have hs01 : (i : ℝ) * L ≤ ((i + 1 : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hL_pos.le
    have hs12 : ((i + 1 : ℕ) : ℝ) * L ≤ ((i + 2 : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (i + 1)) hL_pos.le
    have h := prob_stay_above_block_le M hs0 hs01 hs12 hm_ge1 N (na / 2)
      (u := 1 / 2) ⟨by norm_num, by norm_num⟩ zero_lt_one
    have hdiff2 : ((i + 2 : ℕ) : ℝ) * L - (i : ℝ) * L = 2 * L := by push_cast; ring
    have hdiff1 : ((i + 2 : ℕ) : ℝ) * L - ((i + 1 : ℕ) : ℝ) * L = L := by push_cast; ring
    rw [hdiff2, hdiff1] at h
    have hterm1 :
        Real.exp ((alpha * lam / (lam + mu) * (2 * L)) * (Real.exp 1 - 1) - 1 * (na / 2)) ≤
          Real.exp (-κ * na) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : alpha * lam / (lam + mu) * (2 * L) * (Real.exp 1 - 1) =
          (2 * r₁ * L₀ * (Real.exp 1 - 1)) * na := by
        dsimp only [r₁, L]; ring
      rw [h1]
      linarith [hr1_na, hκ1_na]
    have hterm2 :
        Real.exp (-(alpha * mu / (lam + mu) * L) * (1 - (1 / 2 : ℝ)) -
            (N : ℝ) * Real.log (1 / 2 : ℝ)) ≤
          Real.exp (-κ * na) := by
      refine Real.exp_le_exp.mpr ?_
      have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have hv_eq : v₀ * Real.log 2 = r₂ * L₀ / 4 := by dsimp only [v₀]; field_simp [hlog2.ne']
      have hNlog : (N : ℝ) * Real.log 2 ≤ (r₂ * L₀ / 4) * na := by
        calc (N : ℝ) * Real.log 2 ≤ (v₀ * na) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hN_le hlog2.le
          _ = (v₀ * Real.log 2) * na := by ring
          _ = (r₂ * L₀ / 4) * na := by rw [hv_eq]
      have hL_eq : alpha * mu / (lam + mu) * L * (1 - (1 / 2 : ℝ)) = (r₂ * L₀ / 2) * na := by
        dsimp only [r₂, L]; ring
      rw [hlog_half, neg_mul, hL_eq]
      linarith [hNlog, hκ2_na]
    have hterm3 : (1 / (m : ℝ)) ^ N * Real.exp (na / 2) ≤ Real.exp (-κ * na) := by
      have hinv : 1 / (m : ℝ) ≤ Real.exp (-(2 / v₀)) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) hm_ge_exp
      have hpow : (1 / (m : ℝ)) ^ N ≤ Real.exp (-(2 / v₀) * (N : ℝ)) := by
        calc (1 / (m : ℝ)) ^ N ≤ (Real.exp (-(2 / v₀))) ^ N :=
              pow_le_pow_left₀ (by positivity) hinv N
          _ = Real.exp ((N : ℝ) * (-(2 / v₀))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-(2 / v₀) * (N : ℝ)) := by ring_nf
      have hprod : (1 / (m : ℝ)) ^ N * Real.exp (na / 2) ≤
          Real.exp (-(2 / v₀) * (N : ℝ) + na / 2) := by
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      refine hprod.trans (Real.exp_le_exp.mpr ?_)
      have hmulN : na ≤ (2 / v₀) * (N : ℝ) := by
        have h1 : (2 / v₀) * ((v₀ / 2) * na) ≤ (2 / v₀) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hN_ge (by positivity)
        have h2 : (2 / v₀) * ((v₀ / 2) * na) = na := by field_simp [hv₀_pos.ne']
        linarith
      linarith [hmulN, hκ1_na]
    linarith
  have hunion : P.real {ω | ∃ s ∈ Icc (0 : ℝ) (n : ℝ), na < (M.xi s ω : ℝ)} ≤
      ∑ i ∈ Finset.range K, (P.real (A i) + P.real (B i)) :=
    (measureReal_mono hsub (measure_ne_top P _)).trans
      ((measureReal_biUnion_finset_le (Finset.range K) (fun i ↦ A i ∪ B i)).trans
        (Finset.sum_le_sum fun i _ ↦ measureReal_union_le (A i) (B i)))
  have hsum_le : ∑ i ∈ Finset.range K, (P.real (A i) + P.real (B i)) ≤
      (K : ℝ) * (4 * Real.exp (-κ * na)) := by
    calc ∑ i ∈ Finset.range K, (P.real (A i) + P.real (B i))
        ≤ ∑ _i ∈ Finset.range K, (4 * Real.exp (-κ * na)) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [hA_bound i, hB_bound i]
      _ = (K : ℝ) * (4 * Real.exp (-κ * na)) := by simp
  have hK_le : (K : ℝ) ≤ (1 / L₀ + 1) * (n : ℝ) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hL_ge : L₀ ≤ L := by dsimp only [L]; nlinarith
    have hfl : (⌊(n : ℝ) / L⌋₊ : ℝ) ≤ (n : ℝ) / L := Nat.floor_le (by positivity)
    have hdiv : (n : ℝ) / L ≤ (n : ℝ) / L₀ :=
      div_le_div_of_nonneg_left (by positivity) hL₀_pos hL_ge
    have hK_cast : (K : ℝ) = (⌊(n : ℝ) / L⌋₊ : ℝ) + 1 := by dsimp only [K]; push_cast; rfl
    rw [hK_cast]
    have heq : (1 / L₀ + 1) * (n : ℝ) = (n : ℝ) / L₀ + (n : ℝ) := by ring
    linarith
  calc P.real {ω | ∃ s ∈ Icc (0 : ℝ) (n : ℝ), na < (M.xi s ω : ℝ)}
      ≤ (K : ℝ) * (4 * Real.exp (-κ * na)) := hunion.trans hsum_le
    _ ≤ ((1 / L₀ + 1) * (n : ℝ)) * (4 * Real.exp (-κ * na)) :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = C * (n : ℝ) * Real.exp (-κ * na) := by dsimp only [C]; ring

/-- Almost-sure polynomial growth bound `sup_{s ∈ [0, n]} ξ(s) ≤ n^a` eventually in `n : ℕ`. -/
private theorem ae_eventually_forall_xi_le_rpow [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) (n : ℝ), (M.xi s ω : ℝ) ≤ (n : ℝ) ^ a := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  let E : ℕ → Set Ω := fun n ↦ {ω | ∃ s ∈ Icc (0 : ℝ) (n : ℝ), (n : ℝ) ^ a < (M.xi s ω : ℝ)}
  obtain ⟨κ, hκ, C, hC, hev⟩ := eventually_prob_exists_xi_gt_rpow_le M ha
  have hsum_real : Summable (fun n : ℕ ↦ P.real (E n)) := by
    have hbound_sum := summable_nat_mul_exp_neg_rpow ha.1 hκ hC.le
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    rw [← summable_nat_add_iff N₀] at hbound_sum ⊢
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)) hbound_sum
  have htsum_ne_top : (∑' n : ℕ, P (E n)) ≠ ∞ := by
    have heq : (fun n : ℕ ↦ P (E n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (E n)) := by
      funext n; exact (ofReal_measureReal (μ := P) (s := E n)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
    exact ENNReal.ofReal_ne_top
  have hbc : P (limsup E atTop) = 0 := MeasureTheory.measure_limsup_atTop_eq_zero htsum_ne_top
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup E atTop := by
    rw [ae_iff]
    simpa using hbc
  filter_upwards [hae] with ω hω
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
  filter_upwards [hω] with n hn s hs
  exact not_lt.mp fun hlt ↦ hn ⟨s, hs, hlt⟩

/-- **Theorem 2.4 (`\label{t2.1}`, strong LLN form, `cimart.tex:238-243`)**: Under condition
(\ref{1.3}) (`ExistsPowerGrowthScaling φ`), `sup_{t ∈ [0, 1]} ξ_T(t) → 0` almost surely as
`T → ∞`. -/
theorem theorem_2_1_lln_ae [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hφ : ExistsPowerGrowthScaling φ) :
    ∀ᵐ ω ∂P, Tendsto (fun T : ℝ ↦ xiScaledSup M φ T ω) atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := (existsPowerGrowthScaling_def φ).mp hφ
  obtain ⟨ha_mem, ha_tend⟩ := (hasPowerGrowthScaling_def φ a).mp ha
  have hφ_top : Tendsto φ atTop atTop := ha.tendsto_atTop
  have hratio_zero : Tendsto (fun T : ℝ ↦ (2 : ℝ) ^ a * (T ^ a / φ T)) atTop (𝓝 0) := by
    have hcongr : Tendsto (fun T : ℝ ↦ T ^ a / φ T) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp ha_tend).congr (fun T ↦ inv_div (φ T) (T ^ a))
    simpa using hcongr.const_mul ((2 : ℝ) ^ a)
  filter_upwards [ae_eventually_forall_xi_le_rpow M ha_mem] with ω hω
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ), hφ_top.eventually_ge_atTop 0] with T hT hφT
    exact xiScaledSup_nonneg M hT hφT ω
  · filter_upwards [eventually_ge_atTop (max 1 (N₀ : ℝ)), hφ_top.eventually_gt_atTop 0]
      with T hT hφT
    have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
    have hTN : (N₀ : ℝ) ≤ T := (le_max_right _ _).trans hT
    let n : ℕ := ⌊T⌋₊ + 1
    have hTn : T ≤ (n : ℝ) := by dsimp only [n]; push_cast; exact (Nat.lt_floor_add_one T).le
    have hn_ge : N₀ ≤ n := by exact_mod_cast (hTN.trans hTn)
    have hn_le : (n : ℝ) ≤ 2 * T := by
      have hfl : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le (by linarith)
      dsimp only [n]; push_cast; linarith
    refine xiScaledSup_le M fun t ⟨ht0, ht1⟩ ↦ ?_
    rw [M.xiScaled_apply]
    have hTt_mem : T * t ∈ Icc (0 : ℝ) (n : ℝ) :=
      ⟨by nlinarith, (by nlinarith : T * t ≤ T).trans hTn⟩
    have hxi_le : (M.xiFrom 0 (T * t) ω : ℝ) ≤ (n : ℝ) ^ a := by
      simpa only [M.xi_eq_xiFrom_zero] using hN₀ n hn_ge (T * t) hTt_mem
    have hpow_le : (n : ℝ) ^ a ≤ (2 * T) ^ a :=
      Real.rpow_le_rpow (by positivity) hn_le ha_mem.1.le
    calc (M.xiFrom 0 (T * t) ω : ℝ) / φ T
        ≤ (n : ℝ) ^ a / φ T := div_le_div_of_nonneg_right hxi_le hφT.le
      _ ≤ (2 * T) ^ a / φ T := div_le_div_of_nonneg_right hpow_le hφT.le
      _ = (2 : ℝ) ^ a * (T ^ a / φ T) := by
          rw [Real.mul_rpow (by norm_num) (by linarith), mul_div_assoc]

/-- **Theorem 2.4 (`\label{t2.1}`, exact compiled statement with `limsup`, `cimart.tex:238-243`)**:
Under condition (\ref{1.3}) (`ExistsPowerGrowthScaling φ`), for every `ε > 0`,
`P (limsup_{T → ∞} sup_{t ∈ [0, 1]} ξ_T(t) > ε) = 0`. -/
theorem theorem_2_1_lln [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hφ : ExistsPowerGrowthScaling φ) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε < limsup (fun T : ℝ ↦ xiScaledSup M φ T ω) atTop} = 0 := by
  have hae := theorem_2_1_lln_ae M hφ
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
  intro htend
  have hlt : ε < 0 := htend.limsup_eq ▸ hω
  linarith

/-- **Theorem 2.4 (`\label{t2.1}`, `Filter.limUnder` form, `cimart.tex:238-243`)**:
Under condition (\ref{1.3}) (`ExistsPowerGrowthScaling φ`), for every `ε > 0`,
`P (lim_{T → ∞} sup_{t ∈ [0, 1]} ξ_T(t) > ε) = 0`. -/
theorem theorem_2_1_lln_limUnder [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hφ : ExistsPowerGrowthScaling φ) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε < Filter.limUnder atTop (fun T : ℝ ↦ xiScaledSup M φ T ω)} = 0 := by
  have hae := theorem_2_1_lln_ae M hφ
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
  intro htend
  have hlt : ε < 0 := htend.limUnder_eq ▸ hω
  linarith

/-! ### Section 2: Theorem 2.5 (`\label{t1.1}`, Linear Regime LDP) -/

/-- Monotonicity of `linearRateReal` in the linear scaling parameter `k > 0`. -/
private theorem linearRateReal_mono_k {alpha lam mu k₁ k₂ y : ℝ}
    (halpha : 0 < alpha) (hlam : 0 < lam) (hmu : 0 < mu)
    (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) (hy : 0 < y) :
    linearRateReal alpha lam mu k₁ y ≤ linearRateReal alpha lam mu k₂ y := by
  have hk₂ : 0 < k₂ := hk₁.trans_le hk₁₂
  by_cases hlt : y < alpha / k₂
  · have hlt₁ : y < alpha / k₁ := hlt.trans_le (div_le_div_of_nonneg_left halpha.le hk₁ hk₁₂)
    simp only [linearRateReal_def, hlt₁, hlt, ↓reduceIte, le_rfl]
  · have hc : (1 / k₂) ∈ Ioc (0 : ℝ) (1 / k₁) := ⟨by positivity, one_div_le_one_div_of_le hk₁ hk₁₂⟩
    have hvar := linearRateReal_le_variational_of_mem_Ioc halpha hlam hmu hk₁ hy hc
    refine hvar.trans_eq ?_
    simp only [linearRateReal_def, hlt, ↓reduceIte]
    have h1 : alpha * (1 / k₂) = alpha / k₂ := mul_one_div alpha k₂
    have h2 : y * (lam + mu) / (alpha * lam * (1 / k₂)) =
        k₂ * y * (lam + mu) / (alpha * lam) := by field_simp [hk₂.ne']
    rw [h1, h2]

/-- Right-tail lower bound for `linearRate` in the linear regime (`cimart.tex:251-260, 291-293`). -/
private theorem linear_tail_lower_bound [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ} {k : ℝ}
    (hφ : IsLinearScaling φ k) {x : ℝ} (hx : 0 < x) :
    -(linearRate alpha lam mu k x : EReal) ≤
      liminf (fun T : ℝ ↦
        ((invNormSpeed φ T : ℝ) : EReal) *
          ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop := by
  obtain ⟨hk, hφ_lim⟩ := (isLinearScaling_def φ k).mp hφ
  have hlm : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  have hstep : ∀ c : ℝ, c ∈ Ioo (0 : ℝ) (1 / k) →
      -(ENNReal.ofReal
          (x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x + alpha * c) : EReal) ≤
        liminf (fun T : ℝ ↦
          ((invNormSpeed φ T : ℝ) : EReal) *
            ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop := by
    intro c ⟨hc0, hck⟩
    have hck_lt : c * k < 1 := (lt_div_iff₀ hk).mp hck
    have hcφ : ∀ᶠ T : ℝ in atTop, c * φ T ≤ T := by
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_order.mp (hφ_lim.const_mul c)).2 1 hck_lt] with T hT hlt
      have h1 : c * (φ T / T) = (c * φ T) / T := by ring
      rw [h1, div_lt_one hT] at hlt
      exact hlt.le
    exact liminf_xi_tail_ge_variational M hc0 hφ.tendsto_atTop hcφ hx
  by_cases hxlt : x < alpha / k
  · have hc_mem : (x / alpha) ∈ Ioo (0 : ℝ) (1 / k) := by
      refine ⟨div_pos hx M.alpha_pos, ?_⟩
      rw [div_lt_div_iff₀ M.alpha_pos hk, one_mul]
      exact (lt_div_iff₀ hk).mp hxlt
    have h := hstep (x / alpha) hc_mem
    rw [linearRate_variational_eq_of_le M.alpha_pos hx] at h
    simpa only [linearRate_of_mem_Ico alpha lam mu k hx.le hxlt] using h
  · have hxge : alpha / k ≤ x := not_lt.mp hxlt
    let g : ℝ → ℝ := fun c ↦
      x * Real.log (x * (lam + mu) / (alpha * lam * c)) - x + alpha * c
    have hg_nonneg : ∀ c ∈ Ioc (0 : ℝ) (1 / k), 0 ≤ g c := by
      intro c hc
      have h1 : 0 ≤ linearRateReal alpha lam mu k x :=
        (mul_nonneg hx.le
          (Real.log_pos ((one_lt_div M.lam_pos).mpr (by linarith [M.mu_pos]))).le).trans
          (mul_log_le_linearRateReal M.alpha_pos M.lam_pos M.mu_pos hk hx.le)
      exact h1.trans (linearRateReal_le_variational_of_mem_Ioc M.alpha_pos M.lam_pos M.mu_pos
        hk hx hc)
    have hg_cont : ContinuousAt g (1 / k) := by
      have hk_inv : (0 : ℝ) < 1 / k := one_div_pos.mpr hk
      have hdiv : ContinuousAt (fun c : ℝ ↦ x * (lam + mu) / (alpha * lam * c)) (1 / k) :=
        continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_pos (mul_pos M.alpha_pos M.lam_pos) hk_inv).ne'
      refine ((continuousAt_const.mul (hdiv.log ?_)).sub continuousAt_const).add
        (continuousAt_const.mul continuousAt_id)
      exact (div_pos (mul_pos hx hlm) (mul_pos (mul_pos M.alpha_pos M.lam_pos) hk_inv)).ne'
    have htend : Tendsto (fun c : ℝ ↦ ((-g c : ℝ) : EReal))
        (𝓝[<] (1 / k)) (𝓝 ((-g (1 / k) : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr (hg_cont.tendsto.neg.mono_left nhdsWithin_le_nhds)
    have hle_lim : ((-g (1 / k) : ℝ) : EReal) ≤
        liminf (fun T : ℝ ↦
          ((invNormSpeed φ T : ℝ) : EReal) *
            ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop := by
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT (one_div_pos.mpr hk)] with c hc
      have hgn : 0 ≤ g c := hg_nonneg c ⟨hc.1, hc.2.le⟩
      have hEq : -(ENNReal.ofReal (g c) : EReal) = ((-g c : ℝ) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hgn, EReal.coe_neg]
      exact hEq ▸ hstep c hc
    have hEq_end : -(linearRate alpha lam mu k x : EReal) = ((-g (1 / k) : ℝ) : EReal) := by
      rw [← linearRate_variational_eq_of_ge M.alpha_pos hk hxge,
        EReal.coe_ennreal_ofReal, max_eq_left (hg_nonneg (1 / k) ⟨one_div_pos.mpr hk, le_rfl⟩),
        EReal.coe_neg]
    exact hEq_end.symm ▸ hle_lim

/-- Deterministic partition bound for the linear-regime upper tail at a single time `T`. -/
private theorem linear_partition_measure_le [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu)
    {φ : ℝ → ℝ} {x δ a v T : ℝ} {n : ℕ}
    (hδ : δ ∈ Ioo (0 : ℝ) (x / 2)) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hn_ge1 : 1 ≤ n) (hT : 0 < T) (hφT : 0 < φ T) (hδφT : 1 ≤ δ * φ T) :
    P {ω | x ≤ M.xiScaled φ T 1 ω} ≤
      P {ω | 2 * a * φ T ≤ (M.ν₁ T ω : ℝ)} +
        (∑ r ∈ Finset.Icc 1 n,
          (P {ω | (∀ s ∈ Icc (T * ((r : ℝ) / (n : ℝ))) T, ⌊δ * φ T⌋₊ < M.xi s ω) ∧
              ⌊v * φ T⌋₊ ≤ M.ν₂ T ω - M.ν₂ (T * ((r : ℝ) / (n : ℝ))) ω ∧
              (∑ j ∈ Finset.Ioc (M.ν₂ (T * ((r : ℝ) / (n : ℝ))) ω) (M.ν₂ T ω),
                M.ζ j (M.preState 0 j ω) ω : ℝ) ≤ 2 * a * φ T} +
           P {ω | δ * φ T ≤
              ((M.ν₁ (T * ((r : ℝ) / (n : ℝ))) ω -
                M.ν₁ (T * (((r - 1 : ℕ) : ℝ) / (n : ℝ))) ω : ℕ) : ℝ)})) +
        ∑ r ∈ Finset.Ico 1 n,
          P ({ω | (x - 2 * δ) * φ T ≤
              (M.ν₁ T ω - M.ν₁ (T * ((r : ℝ) / (n : ℝ))) ω : ℝ)} ∩
            {ω | (M.ν₂ T ω - M.ν₂ (T * ((r : ℝ) / (n : ℝ))) ω : ℝ) ≤ v * φ T}) := by
  classical
  have hy : 0 < x - 2 * δ := by linarith [hδ.2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let t : ℕ → ℝ := fun r ↦ (r : ℝ) / (n : ℝ)
  let E₁ : Set Ω := {ω | 2 * a * φ T ≤ (M.ν₁ T ω : ℝ)}
  let E₂ : ℕ → Set Ω := fun r ↦
    {ω | (∀ s ∈ Icc (T * t r) T, ⌊δ * φ T⌋₊ < M.xi s ω) ∧
      ⌊v * φ T⌋₊ ≤ M.ν₂ T ω - M.ν₂ (T * t r) ω ∧
      (∑ j ∈ Finset.Ioc (M.ν₂ (T * t r) ω) (M.ν₂ T ω), M.ζ j (M.preState 0 j ω) ω : ℝ) ≤
        2 * a * φ T}
  let E₃ : ℕ → Set Ω := fun r ↦
    {ω | δ * φ T ≤ ((M.ν₁ (T * t r) ω - M.ν₁ (T * t (r - 1)) ω : ℕ) : ℝ)}
  let E₄ : ℕ → Set Ω := fun r ↦
    {ω | (x - 2 * δ) * φ T ≤ (M.ν₁ T ω - M.ν₁ (T * t r) ω : ℝ)} ∩
      {ω | (M.ν₂ T ω - M.ν₂ (T * t r) ω : ℝ) ≤ v * φ T}
  have hm_ge1 : 1 ≤ ⌊δ * φ T⌋₊ := Nat.le_floor (by simpa using hδφT)
  have hsub : {ω | x ≤ M.xiScaled φ T 1 ω} ⊆
      (E₁ ∪ ⋃ r ∈ Finset.Icc 1 n, (E₂ r ∪ E₃ r)) ∪ ⋃ r ∈ Finset.Ico 1 n, E₄ r := by
    intro ω hω
    change x ≤ M.xiScaled φ T 1 ω at hω
    by_cases h1 : 2 * a * φ T ≤ (M.ν₁ T ω : ℝ)
    · exact Or.inl (Or.inl h1)
    · let S : Finset ℕ := (Finset.Icc 1 n).filter fun r ↦
        ∃ u ∈ Icc (t (r - 1)) (t r), M.xiScaled φ T u ω ≤ δ
      have h1S : 1 ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hn_ge1⟩, 0, ?_, ?_⟩
        · dsimp only [t]; simp [hn_pos.le]
        · simp [hδ.1.le]
      let r : ℕ := S.max' ⟨1, h1S⟩
      have hrS : r ∈ S := Finset.max'_mem S ⟨1, h1S⟩
      have hr_mem : r ∈ Finset.Icc 1 n := (Finset.mem_filter.mp hrS).1
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_mem).1
      have hrn : r ≤ n := (Finset.mem_Icc.mp hr_mem).2
      obtain ⟨u, ⟨hu0, hu1⟩, hxi_u⟩ := (Finset.mem_filter.mp hrS).2
      have ht_r1_nonneg : 0 ≤ T * t (r - 1) := by dsimp only [t]; positivity
      have ht_r1_le_r : T * t (r - 1) ≤ T * t r := by
        dsimp only [t]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hn_pos.le) hT.le
        exact_mod_cast Nat.sub_le r 1
      have ht_r_le_T : T * t r ≤ T := by
        dsimp only [t]
        have hle1 : (r : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hrn)
        nlinarith
      have hlo : ∃ s ∈ Icc (T * t (r - 1)) (T * t r), M.xi s ω ≤ ⌊δ * φ T⌋₊ := by
        refine ⟨T * u, ⟨mul_le_mul_of_nonneg_left hu0 hT.le,
          mul_le_mul_of_nonneg_left hu1 hT.le⟩, Nat.le_floor ?_⟩
        rw [M.xiScaled_apply, ← M.xi_eq_xiFrom_zero] at hxi_u
        exact (div_le_iff₀ hφT).mp hxi_u
      have hhi : ∀ s ∈ Icc (T * t r) T, ⌊δ * φ T⌋₊ < M.xi s ω := by
        intro s ⟨hs1, hs2⟩
        by_cases hsT : s = T
        · rw [hsT]
          have hfl : (⌊δ * φ T⌋₊ : ℝ) ≤ δ * φ T := Nat.floor_le (by linarith)
          have hxiT : x * φ T ≤ (M.xi T ω : ℝ) := by
            rw [M.xiScaled_one, ← M.xi_eq_xiFrom_zero] at hω
            exact (le_div_iff₀ hφT).mp hω
          have hlt : (⌊δ * φ T⌋₊ : ℝ) < (M.xi T ω : ℝ) := by nlinarith [hδ.1, hδ.2, hφT]
          exact_mod_cast hlt
        · have hs_lt : s < T := lt_of_le_of_ne hs2 hsT
          let q : ℝ := s / T
          have hq_lo : t r ≤ q := (le_div_iff₀' hT).mpr hs1
          have hq_nn : 0 ≤ q := (by dsimp only [t]; positivity : 0 ≤ t r).trans hq_lo
          have hq_lt : q < 1 := (div_lt_one hT).mpr hs_lt
          let j : ℕ := ⌊q * (n : ℝ)⌋₊ + 1
          have hj_gt : r < j := by
            have h1 : (r : ℝ) ≤ q * (n : ℝ) := by linarith [(div_le_iff₀ hn_pos).mp hq_lo]
            exact Nat.lt_succ_of_le (Nat.le_floor h1)
          have hj_le : j ≤ n := by
            have h1 : q * (n : ℝ) < (n : ℝ) := by nlinarith
            exact Nat.succ_le_of_lt ((Nat.floor_lt (mul_nonneg hq_nn hn_pos.le)).mpr h1)
          have hj_not : j ∉ S := fun hmem ↦ by
            have := Finset.le_max' S j hmem; omega
          have hq_mem : q ∈ Icc (t (j - 1)) (t j) := by
            refine ⟨?_, ?_⟩
            · dsimp only [t, j]
              rw [Nat.add_sub_cancel, div_le_iff₀ hn_pos]
              exact Nat.floor_le (mul_nonneg hq_nn hn_pos.le)
            · dsimp only [t, j]
              rw [le_div_iff₀ hn_pos]; push_cast
              exact (Nat.lt_floor_add_one (q * (n : ℝ))).le
          have hgt : δ < M.xiScaled φ T q ω := by
            by_contra hle; push Not at hle
            exact hj_not (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, hj_le⟩, q, hq_mem, hle⟩)
          have hTq : T * q = s := mul_div_cancel₀ s hT.ne'
          rw [M.xiScaled_apply, hTq, ← M.xi_eq_xiFrom_zero] at hgt
          have hlt_real : δ * φ T < (M.xi s ω : ℝ) := (lt_div_iff₀ hφT).mp hgt
          have hfl : (⌊δ * φ T⌋₊ : ℝ) ≤ δ * φ T := Nat.floor_le (by linarith)
          exact_mod_cast (lt_of_le_of_lt hfl hlt_real)
      by_cases h2 : ⌊v * φ T⌋₊ ≤ M.ν₂ T ω - M.ν₂ (T * t r) ω
      · refine Or.inl (Or.inr (mem_iUnion₂.mpr ⟨r, hr_mem, Or.inl ⟨hhi, h2, ?_⟩⟩))
        have hsum_lt := sum_zeta_Ioc_lt_of_exists_le_and_forall_gt M ht_r1_nonneg ht_r1_le_r
          ht_r_le_T hm_ge1 hlo hhi
        have hsum_real :
            (∑ j ∈ Finset.Ioc (M.ν₂ (T * t r) ω) (M.ν₂ T ω), M.ζ j (M.preState 0 j ω) ω : ℝ) <
              ((M.ν₁ T ω - M.ν₁ (T * t (r - 1)) ω : ℕ) : ℝ) := by exact_mod_cast hsum_lt
        have hle_nu1 : ((M.ν₁ T ω - M.ν₁ (T * t (r - 1)) ω : ℕ) : ℝ) ≤ (M.ν₁ T ω : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
        linarith [not_le.mp h1]
      · by_cases h3 : δ * φ T ≤ ((M.ν₁ (T * t r) ω - M.ν₁ (T * t (r - 1)) ω : ℕ) : ℝ)
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨r, hr_mem, Or.inr h3⟩))
        · obtain ⟨s, ⟨hs1, hs2⟩, hxi_s⟩ := hlo
          have hgrowth := M.xiFrom_le_max_add_nu1_sub 0 (ht_r1_nonneg.trans hs1)
            (hs2.trans ht_r_le_T) ω
          have hν_a : M.ν₁ (T * t (r - 1)) ω ≤ M.ν₁ s ω := M.ν₁_mono ω hs1
          have hν_b : M.ν₁ s ω ≤ M.ν₁ (T * t r) ω := M.ν₁_mono ω hs2
          have hν_c : M.ν₁ (T * t r) ω ≤ M.ν₁ T ω := M.ν₁_mono ω ht_r_le_T
          have hle_nat : M.xiFrom 0 T ω ≤
              ⌊δ * φ T⌋₊ + (M.ν₁ T ω - M.ν₁ (T * t r) ω) +
                (M.ν₁ (T * t r) ω - M.ν₁ (T * t (r - 1)) ω) := by
            simp only [M.xi_eq_xiFrom_zero] at hxi_s; omega
          have hle_real : (M.xiFrom 0 T ω : ℝ) ≤
              (⌊δ * φ T⌋₊ : ℝ) + ((M.ν₁ T ω - M.ν₁ (T * t r) ω : ℕ) : ℝ) +
                ((M.ν₁ (T * t r) ω - M.ν₁ (T * t (r - 1)) ω : ℕ) : ℝ) := by
            exact_mod_cast hle_nat
          rw [M.xiScaled_one] at hω
          have hxiT : x * φ T ≤ (M.xiFrom 0 T ω : ℝ) := (le_div_iff₀ hφT).mp hω
          have hfl : (⌊δ * φ T⌋₊ : ℝ) ≤ δ * φ T := Nat.floor_le (by linarith)
          have hdiff_gt : (x - 2 * δ) * φ T < ((M.ν₁ T ω - M.ν₁ (T * t r) ω : ℕ) : ℝ) := by
            linarith [not_le.mp h3]
          have hr_lt_n : r < n := by
            by_contra hge
            have hr_eq : r = n := by omega
            have htn : T * t r = T := by
              rw [hr_eq]; dsimp only [t]; field_simp [hn_pos.ne']
            rw [htn, tsub_self, Nat.cast_zero] at hdiff_gt
            nlinarith [hy, hφT]
          refine Or.inr (mem_iUnion₂.mpr ⟨r, Finset.mem_Ico.mpr ⟨hr1, hr_lt_n⟩, ?_, ?_⟩)
          · change (x - 2 * δ) * φ T ≤ (M.ν₁ T ω : ℝ) - (M.ν₁ (T * t r) ω : ℝ)
            rw [← Nat.cast_sub hν_c]; exact hdiff_gt.le
          · have hν₂_le : M.ν₂ (T * t r) ω ≤ M.ν₂ T ω := M.ν₂_mono ω ht_r_le_T
            change (M.ν₂ T ω : ℝ) - (M.ν₂ (T * t r) ω : ℝ) ≤ v * φ T
            rw [← Nat.cast_sub hν₂_le]
            have h1 : ((M.ν₂ T ω - M.ν₂ (T * t r) ω : ℕ) : ℝ) ≤ (⌊v * φ T⌋₊ : ℝ) := by
              exact_mod_cast (not_le.mp h2).le
            exact h1.trans (Nat.floor_le (mul_pos hv.1 hφT).le)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_
    (measure_biUnion_finset_le _ _)))
  refine (measure_union_le _ _).trans (add_le_add le_rfl ?_)
  exact (measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun r _ ↦ measure_union_le (E₂ r) (E₃ r))

/-- Pointwise `(δ, ε)` upper-tail bound in the linear regime. -/
private theorem linear_tail_upper_bound_aux [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ} {k : ℝ}
    (hφ : IsLinearScaling φ k) {x δ ε : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (x / 2)) (hε : 0 < ε) :
    limsup (fun T : ℝ ↦
      ((invNormSpeed φ T : ℝ) : EReal) *
        ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop ≤
      ((-linearRateReal alpha lam mu k (x - 2 * δ) + ε : ℝ) : EReal) := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  obtain ⟨hk, hφ_lim⟩ := (isLinearScaling_def φ k).mp hφ
  have hlm : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  let y : ℝ := x - 2 * δ
  have hy : 0 < y := by dsimp only [y]; linarith [hδ.2]
  let r₁ : ℝ := alpha * lam / (lam + mu)
  let r₂ : ℝ := alpha * mu / (lam + mu)
  have hr₁ : 0 < r₁ := div_pos (mul_pos M.alpha_pos M.lam_pos) hlm
  have hr₂ : 0 < r₂ := div_pos (mul_pos M.alpha_pos M.mu_pos) hlm
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  let a : ℝ := max (linearRateReal alpha lam mu k y) (2 * (r₁ / k) * (Real.exp 1 - 1)) + 1
  have ha_pos : 0 < a := by
    have h1 : 0 < 2 * (r₁ / k) * (Real.exp 1 - 1) := by positivity
    have h2 : 2 * (r₁ / k) * (Real.exp 1 - 1) ≤
        max (linearRateReal alpha lam mu k y) (2 * (r₁ / k) * (Real.exp 1 - 1)) := le_max_right _ _
    dsimp only [a]; linarith
  have ha_rate : linearRateReal alpha lam mu k y ≤ a :=
    (le_max_left _ _).trans (by dsimp only [a]; linarith)
  have ha_e1 : (r₁ / k) * (Real.exp 1 - 1) - 2 * a ≤ -a := by
    have hle : 2 * (r₁ / k) * (Real.exp 1 - 1) ≤ a - 1 := by
      dsimp only [a]; linarith [le_max_right (linearRateReal alpha lam mu k y)
        (2 * (r₁ / k) * (Real.exp 1 - 1))]
    linarith
  have hv_exists : ∃ v ∈ Ioo (0 : ℝ) 1, (r₂ / k) * v - v * Real.log v < ε := by
    have hcont : Continuous (fun v : ℝ ↦ (r₂ / k) * v - v * Real.log v) :=
      (continuous_const.mul continuous_id).sub Real.continuous_mul_log
    have h0 : Tendsto (fun v : ℝ ↦ (r₂ / k) * v - v * Real.log v) (𝓝[>] 0) (𝓝 0) := by
      have h := hcont.tendsto 0
      simp only [mul_zero, Real.log_zero, sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨v, hv_lt, hv_mem⟩ :=
      (((tendsto_order.mp h0).2 ε hε).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ⟨v, hv_mem, hv_lt⟩
  obtain ⟨v, hv, hv_eps⟩ := hv_exists
  let θ : ℝ := 2 * a / δ
  have hθ : 0 < θ := div_pos (by linarith) hδ.1
  let n : ℕ := ⌊r₁ * (Real.exp θ - 1) / (k * a)⌋₊ + 1
  have hn_ge1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hn_bound : (r₁ / ((n : ℝ) * k)) * (Real.exp θ - 1) ≤ a := by
    have hlt : r₁ * (Real.exp θ - 1) / (k * a) < (n : ℝ) := by
      simpa only [n, Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one (r₁ * (Real.exp θ - 1) / (k * a))
    have h1 : r₁ * (Real.exp θ - 1) ≤ (n : ℝ) * (k * a) :=
      ((div_lt_iff₀ (mul_pos hk ha_pos)).mp hlt).le
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hn_pos hk)]
    linarith
  let t : ℕ → ℝ := fun r ↦ (r : ℝ) / (n : ℝ)
  let B : ℝ := -linearRateReal alpha lam mu k y + ε
  let E₁ : ℝ → Set Ω := fun T ↦ {ω | 2 * a * φ T ≤ (M.ν₁ T ω : ℝ)}
  let E₂ : ℕ → ℝ → Set Ω := fun r T ↦
    {ω | (∀ s ∈ Icc (T * t r) T, ⌊δ * φ T⌋₊ < M.xi s ω) ∧
      ⌊v * φ T⌋₊ ≤ M.ν₂ T ω - M.ν₂ (T * t r) ω ∧
      (∑ j ∈ Finset.Ioc (M.ν₂ (T * t r) ω) (M.ν₂ T ω), M.ζ j (M.preState 0 j ω) ω : ℝ) ≤
        2 * a * φ T}
  let E₃ : ℕ → ℝ → Set Ω := fun r T ↦
    {ω | δ * φ T ≤ ((M.ν₁ (T * t r) ω - M.ν₁ (T * t (r - 1)) ω : ℕ) : ℝ)}
  let E₄ : ℕ → ℝ → Set Ω := fun r T ↦
    {ω | y * φ T ≤ (M.ν₁ T ω - M.ν₁ (T * t r) ω : ℝ)} ∩
      {ω | (M.ν₂ T ω - M.ν₂ (T * t r) ω : ℝ) ≤ v * φ T}
  have hT_div_φ : Tendsto (fun T : ℝ ↦ T / φ T) atTop (𝓝 (1 / k)) := by
    have hinv : Tendsto (fun T : ℝ ↦ (φ T / T)⁻¹) atTop (𝓝 k⁻¹) := hφ_lim.inv₀ hk.ne'
    simpa only [inv_div, one_div] using hinv
  have hδφ_top : Tendsto (fun T : ℝ ↦ δ * φ T) atTop atTop :=
    hφ.tendsto_atTop.const_mul_atTop hδ.1
  have hmeas_le : ∀ᶠ T : ℝ in atTop,
      P {ω | x ≤ M.xiScaled φ T 1 ω} ≤
        P (E₁ T) + (∑ r ∈ Finset.Icc 1 n, (P (E₂ r T) + P (E₃ r T))) +
          ∑ r ∈ Finset.Ico 1 n, P (E₄ r T) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hφ.tendsto_atTop.eventually_gt_atTop 0,
      hδφ_top.eventually_ge_atTop 1] with T hT hφT hδφT
    exact linear_partition_measure_le M hδ hv hn_ge1 hT hφT hδφT
  have hE1_lim : limsup (fun T : ℝ ↦
      ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P (E₁ T))) atTop ≤ (B : EReal) := by
    let f : ℝ → ℝ := fun T ↦ r₁ * (T / φ T) * (Real.exp 1 - 1) - 2 * a
    have hf_tend : Tendsto f atTop (𝓝 ((r₁ / k) * (Real.exp 1 - 1) - 2 * a)) := by
      have h := ((hT_div_φ.const_mul r₁).mul_const (Real.exp 1 - 1)).sub_const (2 * a)
      have heq : r₁ * (1 / k) = r₁ / k := by ring
      simpa only [f, heq] using h
    have hpt : ∀ᶠ T : ℝ in atTop,
        ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P (E₁ T)) ≤ (f T : EReal) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hφ.tendsto_atTop.eventually_gt_atTop 0]
        with T hT hφT
      have hnn : 0 ≤ r₁ * (T - 0) := by linarith [mul_pos hr₁ hT]
      have hE1_eq : E₁ T = {ω | 2 * a * φ T ≤ ((M.ν₁ T ω - M.ν₁ 0 ω : ℕ) : ℝ)} := by
        ext ω; simp [E₁, M.ν₁_zero]
      rw [hE1_eq]
      refine invNormSpeed_mul_log_le_of_le_exp hφT ?_
      refine (poisson_upper_tail_le_exp_ennreal (M.hasLaw_ν₁_sub le_rfl hT.le) zero_lt_one
        (2 * a * φ T)).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_eq ?_)))
      change (Real.toNNReal (r₁ * (T - 0)) : ℝ) * (Real.exp 1 - 1) - 1 * (2 * a * φ T) =
        φ T * f T
      rw [Real.coe_toNNReal _ hnn]; dsimp only [f]; field_simp [hφT.ne']; ring
    refine (limsup_le_limsup hpt).trans ?_
    rw [(EReal.tendsto_coe.mpr hf_tend).limsup_eq, EReal.coe_le_coe_iff]
    dsimp only [B]; linarith [ha_e1, ha_rate, hε]
  have hE2_lim : ∀ r ∈ Finset.Icc 1 n,
      limsup (fun T : ℝ ↦
        ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P (E₂ r T))) atTop ≤ (B : EReal) := by
    intro r _
    have hvφ_top : Tendsto (fun T : ℝ ↦ v * φ T) atTop atTop :=
      hφ.tendsto_atTop.const_mul_atTop hv.1
    have hlog_top : Tendsto (fun T : ℝ ↦ Real.log (⌊δ * φ T⌋₊ : ℝ)) atTop atTop := by
      refine Real.tendsto_log_atTop.comp ?_
      refine tendsto_atTop_mono' atTop ?_
        (Tendsto.atTop_add hδφ_top (tendsto_const_nhds (x := (-1 : ℝ))))
      filter_upwards [hδφ_top.eventually_ge_atTop 1] with T _
      linarith [Nat.lt_floor_add_one (δ * φ T)]
    have hpt : ∀ᶠ T : ℝ in atTop,
        ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P (E₂ r T)) ≤ (B : EReal) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hφ.tendsto_atTop.eventually_gt_atTop 0,
        hδφ_top.eventually_ge_atTop 1, hvφ_top.eventually_ge_atTop 2,
        hlog_top.eventually_ge_atTop ((2 * a - B) / (v / 2))] with T hT hφT hδφT hvφT hlogT
      have hm_ge1 : 1 ≤ ⌊δ * φ T⌋₊ := Nat.le_floor (by simpa using hδφT)
      have hm_pos : (0 : ℝ) < (⌊δ * φ T⌋₊ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      have hblock := prob_catastrophe_block_le M (t := T)
        (by dsimp only [t]; positivity : 0 ≤ T * t r) hm_ge1 ⌊v * φ T⌋₊ (2 * a * φ T)
      refine invNormSpeed_mul_log_le_of_le_exp hφT ?_
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal (hblock.trans ?_)
      have hpos_lhs : 0 < (1 / (⌊δ * φ T⌋₊ : ℝ)) ^ ⌊v * φ T⌋₊ * Real.exp (2 * a * φ T) := by
        positivity
      rw [← Real.exp_log hpos_lhs]
      refine Real.exp_le_exp.mpr ?_
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, one_div, Real.log_inv,
        Real.log_exp]
      have hN_ge : (v / 2) * φ T ≤ (⌊v * φ T⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (v * φ T)]
      have hlog_nn : 0 ≤ Real.log (⌊δ * φ T⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hm_ge1)
      have h1 : (2 * a - B) ≤ (v / 2) * Real.log (⌊δ * φ T⌋₊ : ℝ) :=
        (div_le_iff₀' (half_pos hv.1)).mp hlogT
      have h2 : (v / 2) * φ T * Real.log (⌊δ * φ T⌋₊ : ℝ) ≤
          (⌊v * φ T⌋₊ : ℝ) * Real.log (⌊δ * φ T⌋₊ : ℝ) :=
        mul_le_mul_of_nonneg_right hN_ge hlog_nn
      nlinarith [h1, h2, hφT]
    exact (limsup_le_limsup hpt).trans_eq (limsup_const (B : EReal))
  have hE3_lim : ∀ r ∈ Finset.Icc 1 n,
      limsup (fun T : ℝ ↦
        ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P (E₃ r T))) atTop ≤ (B : EReal) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    let f : ℝ → ℝ := fun T ↦ r₁ * ((T / φ T) / (n : ℝ)) * (Real.exp θ - 1) - 2 * a
    have hf_tend : Tendsto f atTop (𝓝 ((r₁ / ((n : ℝ) * k)) * (Real.exp θ - 1) - 2 * a)) := by
      have h := (((hT_div_φ.div_const (n : ℝ)).const_mul r₁).mul_const (Real.exp θ - 1)).sub_const
        (2 * a)
      have heq : r₁ * (1 / k / (n : ℝ)) = r₁ / ((n : ℝ) * k) := by field_simp [hn_pos.ne', hk.ne']
      simpa only [f, heq] using h
    have hpt : ∀ᶠ T : ℝ in atTop,
        ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P (E₃ r T)) ≤ (f T : EReal) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hφ.tendsto_atTop.eventually_gt_atTop 0]
        with T hT hφT
      have hs0 : 0 ≤ T * t (r - 1) := by dsimp only [t]; positivity
      have hs01 : T * t (r - 1) ≤ T * t r := by
        dsimp only [t]
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hn_pos.le) hT.le
        exact_mod_cast Nat.sub_le r 1
      have hdiff : T * t r - T * t (r - 1) = T / (n : ℝ) := by
        dsimp only [t]
        have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub hr1
        rw [hr_cast]; field_simp [hn_pos.ne']; ring
      have hnn : 0 ≤ r₁ * (T * t r - T * t (r - 1)) := by rw [hdiff]; positivity
      refine invNormSpeed_mul_log_le_of_le_exp hφT ?_
      refine (poisson_upper_tail_le_exp_ennreal (M.hasLaw_ν₁_sub hs0 hs01) hθ (δ * φ T)).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_eq ?_)))
      change (Real.toNNReal (r₁ * (T * t r - T * t (r - 1))) : ℝ) * (Real.exp θ - 1) -
          θ * (δ * φ T) = φ T * f T
      rw [Real.coe_toNNReal _ hnn, hdiff]; dsimp only [f, θ]
      field_simp [hφT.ne', hδ.1.ne', hn_pos.ne']
    refine (limsup_le_limsup hpt).trans ?_
    rw [(EReal.tendsto_coe.mpr hf_tend).limsup_eq, EReal.coe_le_coe_iff]
    dsimp only [B]; linarith [hn_bound, ha_rate, hε]
  have hE4_lim : ∀ r ∈ Finset.Ico 1 n,
      limsup (fun T : ℝ ↦
        ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P (E₄ r T))) atTop ≤ (B : EReal) := by
    intro r hr
    have htr_lt : t r < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (Finset.mem_Ico.mp hr).2)
    have h1tr_pos : 0 < 1 - t r := sub_pos.mpr htr_lt
    have h1tr_le1 : 1 - t r ≤ 1 := by
      have htr0 : 0 ≤ t r := by dsimp only [t]; positivity
      linarith
    let c_r : ℝ := (1 - t r) / k
    have hc_r : 0 < c_r := div_pos h1tr_pos hk
    have hs_ev : ∀ᶠ T : ℝ in atTop, 0 ≤ T * t r ∧ T * t r ≤ T := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact ⟨by dsimp only [t]; positivity, by nlinarith⟩
    have hsc : Tendsto (fun T : ℝ ↦ (T - T * t r) / φ T) atTop (𝓝 c_r) := by
      have h := hT_div_φ.const_mul (1 - t r)
      have heq1 : (fun T : ℝ ↦ (1 - t r) * (T / φ T)) = fun T : ℝ ↦ (T - T * t r) / φ T := by
        funext T; ring
      have heq2 : (1 - t r) * (1 / k) = c_r := by dsimp only [c_r]; ring
      simpa only [heq1, heq2] using h
    have hbound :=
      limsup_poisson_upper_and_lower_tail_le M hc_r y hφ.tendsto_atTop hs_ev hsc v hv
    refine hbound.trans ?_
    rw [EReal.coe_le_coe_iff]
    have hk_le : k ≤ 1 / c_r := by
      dsimp only [c_r]; rw [one_div_div, le_div_iff₀ h1tr_pos]; nlinarith [hk, h1tr_le1]
    have hrate_le : linearRateReal alpha lam mu k y ≤ linearRateReal alpha lam mu (1 / c_r) y :=
      linearRateReal_mono_k M.alpha_pos M.lam_pos M.mu_pos hk hk_le hy
    have hcr_le : c_r ≤ 1 / k := div_le_div_of_nonneg_right h1tr_le1 hk.le
    have herr_le : alpha * mu * c_r / (lam + mu) * v ≤ (r₂ / k) * v := by
      have h1 : alpha * mu * c_r / (lam + mu) = r₂ * c_r := by dsimp only [r₂]; ring
      have h2 : r₂ / k = r₂ * (1 / k) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcr_le hr₂.le) hv.1.le
    dsimp only [B]; linarith [hrate_le, herr_le, hv_eps]
  have hε0 := tendsto_invNormSpeed_zero hφ.tendsto_atTop
  have hεp := eventually_invNormSpeed_pos hφ.tendsto_atTop
  have hstep1 :
      limsup (fun T : ℝ ↦
        ((invNormSpeed φ T : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop ≤
      limsup (fun T : ℝ ↦
        ((invNormSpeed φ T : ℝ) : EReal) *
          ENNReal.log (P (E₁ T) + (∑ r ∈ Finset.Icc 1 n, (P (E₂ r T) + P (E₃ r T))) +
            ∑ r ∈ Finset.Ico 1 n, P (E₄ r T))) atTop := by
    refine limsup_le_limsup ?_
    filter_upwards [hmeas_le] with T hT
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hT)
      (by exact_mod_cast (invNormSpeed φ T).coe_nonneg)
  refine hstep1.trans ?_
  rw [TauCeti.Probability.limsup_mul_log_add hε0, TauCeti.Probability.limsup_mul_log_add hε0,
    TauCeti.Probability.limsup_mul_log_finset_sum hε0 hεp,
    TauCeti.Probability.limsup_mul_log_finset_sum hε0 hεp]
  refine max_le (max_le hE1_lim (Finset.sup_le fun r hr ↦ ?_)) (Finset.sup_le hE4_lim)
  rw [TauCeti.Probability.limsup_mul_log_add hε0]
  exact max_le (hE2_lim r hr) (hE3_lim r hr)

/-- Right-tail upper bound for `linearRate` in the linear regime (`cimart.tex:251-260, 291-293`). -/
private theorem linear_tail_upper_bound [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ} {k : ℝ}
    (hφ : IsLinearScaling φ k) {x : ℝ} (hx : 0 < x) :
    limsup (fun T : ℝ ↦
      ((invNormSpeed φ T : ℝ) : EReal) *
        ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop ≤
      -(linearRate alpha lam mu k x : EReal) := by
  obtain ⟨hk, _⟩ := (isLinearScaling_def φ k).mp hφ
  have hstep_δ : ∀ δ ∈ Ioo (0 : ℝ) (x / 2),
      limsup (fun T : ℝ ↦
        ((invNormSpeed φ T : ℝ) : EReal) *
          ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop ≤
        ((-linearRateReal alpha lam mu k (x - 2 * δ) : ℝ) : EReal) := by
    intro δ hδ
    have htend :
        Tendsto (fun ε : ℝ ↦ ((-linearRateReal alpha lam mu k (x - 2 * δ) + ε : ℝ) : EReal))
          (𝓝[>] 0) (𝓝 ((-linearRateReal alpha lam mu k (x - 2 * δ) : ℝ) : EReal)) := by
      refine EReal.tendsto_coe.mpr ?_
      have hc : Continuous (fun ε : ℝ ↦ -linearRateReal alpha lam mu k (x - 2 * δ) + ε) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact linear_tail_upper_bound_aux M hφ hδ hε
  have hcont_x : ContinuousAt (linearRateReal alpha lam mu k) x :=
    (continuousOn_linearRateReal M.alpha_pos M.lam_pos M.mu_pos hk x hx.le).continuousAt
      (Ici_mem_nhds hx)
  have htend_δ : Tendsto (fun δ : ℝ ↦ ((-linearRateReal alpha lam mu k (x - 2 * δ) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((-linearRateReal alpha lam mu k x : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr (Tendsto.neg ?_)
    have hc : Continuous (fun δ : ℝ ↦ x - 2 * δ) := by fun_prop
    exact (hcont_x.tendsto.comp (by simpa using hc.tendsto 0)).mono_left nhdsWithin_le_nhds
  have hle : limsup (fun T : ℝ ↦
      ((invNormSpeed φ T : ℝ) : EReal) *
        ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop ≤
      ((-linearRateReal alpha lam mu k x : ℝ) : EReal) := by
    refine ge_of_tendsto htend_δ ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hx)] with δ hδ
    exact hstep_δ δ hδ
  have hrate_nn : 0 ≤ linearRateReal alpha lam mu k x :=
    (mul_nonneg hx.le
      (Real.log_pos ((one_lt_div M.lam_pos).mpr (by linarith [M.mu_pos]))).le).trans
      (mul_log_le_linearRateReal M.alpha_pos M.lam_pos M.mu_pos hk hx.le)
  have hEq : -(linearRate alpha lam mu k x : EReal) =
      ((-linearRateReal alpha lam mu k x : ℝ) : EReal) := by
    rw [linearRate_eq_ofReal_linearRateReal alpha lam mu k hx.le, EReal.coe_ennreal_ofReal,
      max_eq_left hrate_nn, EReal.coe_neg]
  exact hEq.symm ▸ hle

/-- **Theorem 2.5 (`\label{t1.1}`, Linear Regime LDP, `cimart.tex:247-260, 291-293`)**:
If `φ(T)` satisfies the linear scaling condition (\ref{15.11.2024-1}) (`IsLinearScaling φ k`),
then `ξ_T(1)` satisfies the large deviation principle (`SatisfiesLDP`) with normalization function
`φ(T)` and rate function `J_k = linearRate alpha lam mu k`. -/
theorem theorem_1_1_linear_ldp [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ} {k : ℝ}
    (hφ : IsLinearScaling φ k) :
    SatisfiesLDP P (fun T ω ↦ M.xiScaled φ T 1 ω) φ (linearRate alpha lam mu k) := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  obtain ⟨hk, _⟩ := (isLinearScaling_def φ k).mp hφ
  refine satisfiesLDP_linearRate_of_tail_bounds M.alpha_pos M.lam_pos M.mu_pos hk
    (fun T ↦ M.measurable_xiScaled φ T 1) hφ.tendsto_atTop ?_
    (fun _ hx ↦ linear_tail_upper_bound M hφ hx)
    (fun _ hx ↦ linear_tail_lower_bound M hφ hx)
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop 0] with T hφT ω
  exact M.xiScaled_nonneg hφT 1 ω

/-- Canonical `TauCeti.Probability.HasLDP` form of **Theorem 2.5 (`\label{t1.1}`,
`cimart.tex:247-260, 291-293`)**. -/
theorem theorem_1_1_linear_hasLDP [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ} {k : ℝ}
    (hφ : IsLinearScaling φ k) :
    TauCeti.Probability.HasLDP atTop (invNormSpeed φ)
      (fun T : ℝ ↦ P.map (fun ω ↦ M.xiScaled φ T 1 ω)) (linearRate alpha lam mu k) :=
  (theorem_1_1_linear_ldp M hφ).hasLDP (fun T ↦ M.measurable_xiScaled φ T 1)

/-! ### Section 3: Theorem 2.7 (`\label{t2.3}`, Superlinear Regime SLDP) -/

/-- Right-tail upper bound for `superRate` in the superlinear regime (`cimart.tex:714-735`). -/
private theorem superlinear_tail_upper_bound [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hφ : IsSuperlinearScaling φ) {x : ℝ} (hx : 0 < x) :
    limsup (fun T : ℝ ↦
      ((invNormSpeed (superlinearNorm φ) T : ℝ) : EReal) *
        ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop ≤
      -(superRate x : EReal) := by
  have hφ_lim : Tendsto (fun T : ℝ ↦ φ T / T) atTop atTop := (isSuperlinearScaling_def φ).mp hφ
  have hlm : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  let r₁ : ℝ := alpha * lam / (lam + mu)
  have hr₁ : 0 < r₁ := div_pos (mul_pos M.alpha_pos M.lam_pos) hlm
  let f : ℝ → ℝ := fun T ↦
    r₁ / Real.log (φ T / T) - r₁ * (T / φ T) / Real.log (φ T / T) - x + 1 / φ T
  have hlog_top : Tendsto (fun T : ℝ ↦ Real.log (φ T / T)) atTop atTop :=
    Real.tendsto_log_atTop.comp hφ_lim
  have hinv_log : Tendsto (fun T : ℝ ↦ (Real.log (φ T / T))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  have hT_div_φ : Tendsto (fun T : ℝ ↦ T / φ T) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hφ_lim).congr (fun T ↦ inv_div (φ T) T)
  have hinv_φ : Tendsto (fun T : ℝ ↦ 1 / φ T) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hφ.tendsto_atTop).congr (fun T ↦ (one_div (φ T)).symm)
  have hf_tend : Tendsto f atTop (𝓝 (-x)) := by
    have h1 : Tendsto (fun T : ℝ ↦ r₁ / Real.log (φ T / T)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv_log.const_mul r₁
    have h2 : Tendsto (fun T : ℝ ↦ r₁ * (T / φ T) / Real.log (φ T / T)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using (hT_div_φ.const_mul r₁).mul hinv_log
    have h3 := ((h1.sub h2).sub_const x).add hinv_φ
    simpa only [f, sub_zero, zero_sub, add_zero] using h3
  have hpt : ∀ᶠ T : ℝ in atTop,
      ((invNormSpeed (superlinearNorm φ) T : ℝ) : EReal) *
        ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω}) ≤ (f T : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hφ_lim.eventually_gt_atTop 1,
      hφ.tendsto_atTop.eventually_gt_atTop 0] with T hT hratio hφT
    have hlog_pos : 0 < Real.log (φ T / T) := Real.log_pos hratio
    have hψ_pos : 0 < superlinearNorm φ T := by
      rw [superlinearNorm_apply]; exact mul_pos hφT hlog_pos
    have hsub : {ω | x ≤ M.xiScaled φ T 1 ω} ⊆
        {ω | x * φ T - 1 ≤ ((M.ν₁ T ω - M.ν₁ 0 ω : ℕ) : ℝ)} := by
      intro ω hω
      change x ≤ M.xiScaled φ T 1 ω at hω
      rw [M.xiScaled_one, ← M.xi_eq_xiFrom_zero] at hω
      have h1 : x * φ T ≤ (M.xi T ω : ℝ) := (le_div_iff₀ hφT).mp hω
      have h2 : (M.xi T ω : ℝ) ≤ (M.ν₁ T ω : ℝ) + 1 := by
        exact_mod_cast M.xi_le_nu1_add_one hT.le ω
      simp only [mem_ofPred_eq, M.ν₁_zero, tsub_zero]
      linarith
    have hnn : 0 ≤ r₁ * (T - 0) := by linarith [mul_pos hr₁ hT]
    refine invNormSpeed_mul_log_le_of_le_exp hψ_pos ?_
    refine (measure_mono hsub).trans ((poisson_upper_tail_le_exp_ennreal
      (M.hasLaw_ν₁_sub le_rfl hT.le) hlog_pos (x * φ T - 1)).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_eq ?_))))
    change (Real.toNNReal (r₁ * (T - 0)) : ℝ) * (Real.exp (Real.log (φ T / T)) - 1) -
        Real.log (φ T / T) * (x * φ T - 1) = superlinearNorm φ T * f T
    rw [Real.coe_toNNReal _ hnn, Real.exp_log (zero_lt_one.trans hratio), superlinearNorm_apply]
    dsimp only [f]
    field_simp [hT.ne', hφT.ne', hlog_pos.ne']
    ring
  have hEq : -(superRate x : EReal) = ((-x : ℝ) : EReal) := by
    rw [superRate_of_nonneg hx.le, EReal.coe_ennreal_ofReal, max_eq_left hx.le, EReal.coe_neg]
  rw [hEq]
  exact (limsup_le_limsup hpt).trans_eq (EReal.tendsto_coe.mpr hf_tend).limsup_eq

/-- Right-tail lower bound for `superRate` in the superlinear regime (`cimart.tex:737-759`). -/
private theorem superlinear_tail_lower_bound [MeasurableSpace Ω] {P : Measure Ω}
    {alpha lam mu : ℝ} (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hφ : IsSuperlinearScaling φ) {x : ℝ} (hx : 0 < x) :
    -(superRate x : EReal) ≤
      liminf (fun T : ℝ ↦
        ((invNormSpeed (superlinearNorm φ) T : ℝ) : EReal) *
          ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω})) atTop := by
  have hφ_lim : Tendsto (fun T : ℝ ↦ φ T / T) atTop atTop := (isSuperlinearScaling_def φ).mp hφ
  have hlm : 0 < lam + mu := by linarith [M.lam_pos, M.mu_pos]
  let r₁ : ℝ := alpha * lam / (lam + mu)
  let r₂ : ℝ := alpha * mu / (lam + mu)
  have hr₁ : 0 < r₁ := div_pos (mul_pos M.alpha_pos M.lam_pos) hlm
  have hr₂ : 0 < r₂ := div_pos (mul_pos M.alpha_pos M.mu_pos) hlm
  let kT : ℝ → ℕ := fun T ↦ ⌊x * φ T⌋₊ + 1
  let g : ℝ → ℝ := fun T ↦
    -alpha * (T / φ T) / Real.log (φ T / T) +
      ((kT T : ℝ) / φ T) * (Real.log r₁ - Real.log ((kT T : ℝ) / φ T)) / Real.log (φ T / T) -
      (kT T : ℝ) / φ T
  have hlog_top : Tendsto (fun T : ℝ ↦ Real.log (φ T / T)) atTop atTop :=
    Real.tendsto_log_atTop.comp hφ_lim
  have hinv_log : Tendsto (fun T : ℝ ↦ (Real.log (φ T / T))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  have hT_div_φ : Tendsto (fun T : ℝ ↦ T / φ T) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hφ_lim).congr (fun T ↦ inv_div (φ T) T)
  have hinv_φ : Tendsto (fun T : ℝ ↦ 1 / φ T) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hφ.tendsto_atTop).congr (fun T ↦ (one_div (φ T)).symm)
  have hkT_tend : Tendsto (fun T : ℝ ↦ (kT T : ℝ) / φ T) atTop (𝓝 x) := by
    have h_add : Tendsto (fun T : ℝ ↦ x + 1 / φ T) atTop (𝓝 x) := by
      simpa only [add_zero] using hinv_φ.const_add x
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_add ?_ ?_
    · filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop 0] with T hφT
      rw [le_div_iff₀ hφT]; dsimp only [kT]; push_cast
      exact (Nat.lt_floor_add_one (x * φ T)).le
    · filter_upwards [hφ.tendsto_atTop.eventually_gt_atTop 0] with T hφT
      have hfl : (⌊x * φ T⌋₊ : ℝ) ≤ x * φ T := Nat.floor_le (mul_pos hx hφT).le
      have h1 : (kT T : ℝ) ≤ x * φ T + 1 := by dsimp only [kT]; push_cast; linarith
      calc (kT T : ℝ) / φ T ≤ (x * φ T + 1) / φ T := div_le_div_of_nonneg_right h1 hφT.le
        _ = x + 1 / φ T := by field_simp [hφT.ne']
  have hg_tend : Tendsto g atTop (𝓝 (-x)) := by
    have h1 : Tendsto (fun T : ℝ ↦ -alpha * (T / φ T) / Real.log (φ T / T)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using (hT_div_φ.const_mul (-alpha)).mul hinv_log
    have hlog_kT : Tendsto (fun T : ℝ ↦ Real.log ((kT T : ℝ) / φ T)) atTop (𝓝 (Real.log x)) :=
      (Real.continuousAt_log hx.ne').tendsto.comp hkT_tend
    have h2 : Tendsto (fun T : ℝ ↦
        ((kT T : ℝ) / φ T) * (Real.log r₁ - Real.log ((kT T : ℝ) / φ T)) / Real.log (φ T / T))
        atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        (hkT_tend.mul (tendsto_const_nhds.sub hlog_kT)).mul hinv_log
    have h3 := (h1.add h2).sub hkT_tend
    simpa only [g, zero_add, zero_sub] using h3
  have hpt : ∀ᶠ T : ℝ in atTop,
      (g T : EReal) ≤
        ((invNormSpeed (superlinearNorm φ) T : ℝ) : EReal) *
          ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω}) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hφ_lim.eventually_gt_atTop 1,
      hφ.tendsto_atTop.eventually_gt_atTop 0] with T hT hratio hφT
    have hlog_pos : 0 < Real.log (φ T / T) := Real.log_pos hratio
    have hψ_pos : 0 < superlinearNorm φ T := by
      rw [superlinearNorm_apply]; exact mul_pos hφT hlog_pos
    have hkT_pos : (0 : ℝ) < (kT T : ℝ) := by dsimp only [kT]; positivity
    have hsub : {ω | M.ν₁ T ω - M.ν₁ 0 ω = kT T} ∩ {ω | M.ν₂ T ω - M.ν₂ 0 ω = 0} ⊆
        {ω | x ≤ M.xiScaled φ T 1 ω} := by
      intro ω ⟨h1, h2⟩
      have hν₂_eq : M.ν₂ T ω = M.ν₂ 0 ω := by
        simp only [mem_ofPred_eq, M.ν₂_zero, tsub_zero] at h2 ⊢; exact h2
      have hxi := M.xiFrom_eq_add_nu1_sub_of_nu2_eq 0 le_rfl hT.le ω hν₂_eq
      rw [M.xiFrom_zero, zero_add] at hxi
      have h1' : M.ν₁ T ω - M.ν₁ 0 ω = kT T := h1
      change x ≤ M.xiScaled φ T 1 ω
      rw [M.xiScaled_one, hxi, h1', le_div_iff₀ hφT]
      dsimp only [kT]; push_cast
      exact (Nat.lt_floor_add_one (x * φ T)).le
    have hind := M.indepFun_ν₁_sub_ν₂_sub le_rfl hT.le
    have hA_meas : MeasurableSet[MeasurableSpace.comap (fun ω ↦ M.ν₁ T ω - M.ν₁ 0 ω) inferInstance]
        {ω | M.ν₁ T ω - M.ν₁ 0 ω = kT T} := ⟨{kT T}, measurableSet_singleton _, rfl⟩
    have hB_meas : MeasurableSet[MeasurableSpace.comap (fun ω ↦ M.ν₂ T ω - M.ν₂ 0 ω) inferInstance]
        {ω | M.ν₂ T ω - M.ν₂ 0 ω = 0} := ⟨{0}, measurableSet_singleton _, rfl⟩
    have hfac := hind.meas_inter hA_meas hB_meas
    let β₁ : ℝ≥0 := Real.toNNReal (r₁ * (T - 0))
    let β₂ : ℝ≥0 := Real.toNNReal (r₂ * (T - 0))
    have hβ₁_coe : (β₁ : ℝ) = r₁ * T := by
      dsimp only [β₁]; rw [sub_zero, Real.coe_toNNReal _ (mul_pos hr₁ hT).le]
    have hβ₂_coe : (β₂ : ℝ) = r₂ * T := by
      dsimp only [β₂]; rw [sub_zero, Real.coe_toNNReal _ (mul_pos hr₂ hT).le]
    have hlaw₁ := M.hasLaw_ν₁_sub le_rfl hT.le
    have hlaw₂ := M.hasLaw_ν₂_sub le_rfl hT.le
    have hP1 : P {ω | M.ν₁ T ω - M.ν₁ 0 ω = kT T} =
        ENNReal.ofReal (Real.exp (-(r₁ * T)) * (r₁ * T) ^ kT T / ((kT T).factorial : ℝ)) := by
      have hm : Measurable (fun ω ↦ M.ν₁ T ω - M.ν₁ 0 ω) :=
        (M.measurable_ν₁ T).sub (M.measurable_ν₁ 0)
      have hmap : P {ω | M.ν₁ T ω - M.ν₁ 0 ω = kT T} = poissonMeasure β₁ {kT T} := by
        rw [← hlaw₁.map_eq, Measure.map_apply hm (measurableSet_singleton _)]; rfl
      rw [hmap, poissonMeasure_singleton, hβ₁_coe]
    have hP2 : P {ω | M.ν₂ T ω - M.ν₂ 0 ω = 0} = ENNReal.ofReal (Real.exp (-(r₂ * T))) := by
      have hm : Measurable (fun ω ↦ M.ν₂ T ω - M.ν₂ 0 ω) :=
        (M.measurable_ν₂ T).sub (M.measurable_ν₂ 0)
      have hmap : P {ω | M.ν₂ T ω - M.ν₂ 0 ω = 0} = poissonMeasure β₂ {0} := by
        rw [← hlaw₂.map_eq, Measure.map_apply hm (measurableSet_singleton _)]; rfl
      rw [hmap, poissonMeasure_singleton, hβ₂_coe]
      simp
    have hr12 : r₁ + r₂ = alpha := by dsimp only [r₁, r₂]; field_simp [hlm.ne']
    have hprod_ge : ENNReal.ofReal (Real.exp (superlinearNorm φ T * g T)) ≤
        P ({ω | M.ν₁ T ω - M.ν₁ 0 ω = kT T} ∩ {ω | M.ν₂ T ω - M.ν₂ 0 ω = 0}) := by
      rw [hfac, hP1, hP2, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfac_le : ((kT T).factorial : ℝ) ≤ (kT T : ℝ) ^ kT T := by
        exact_mod_cast Nat.factorial_le_pow (kT T)
      have hge1 : Real.exp (-(alpha * T)) * (r₁ * T / (kT T : ℝ)) ^ kT T ≤
          Real.exp (-(r₁ * T)) * (r₁ * T) ^ kT T / ((kT T).factorial : ℝ) *
            Real.exp (-(r₂ * T)) := by
        have hre : Real.exp (-(r₁ * T)) * (r₁ * T) ^ kT T / ((kT T).factorial : ℝ) *
            Real.exp (-(r₂ * T)) =
            Real.exp (-(alpha * T)) * ((r₁ * T) ^ kT T / ((kT T).factorial : ℝ)) := by
          have hexp : Real.exp (-(r₁ * T)) * Real.exp (-(r₂ * T)) = Real.exp (-(alpha * T)) := by
            rw [← Real.exp_add]; congr 1; nlinarith [hr12]
          rw [← hexp]; ring
        rw [hre, div_pow]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity)
            (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac_le)
          (Real.exp_pos _).le
      refine le_trans ?_ hge1
      have harg_pos : 0 < r₁ * T / (kT T : ℝ) := by positivity
      have hpow_exp : (r₁ * T / (kT T : ℝ)) ^ kT T =
          Real.exp ((kT T : ℝ) * Real.log (r₁ * T / (kT T : ℝ))) := by
        conv_lhs => rw [← Real.exp_log harg_pos, ← Real.exp_nat_mul]
      rw [hpow_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr (le_of_eq ?_)
      have hlog_decomp : Real.log (r₁ * T / (kT T : ℝ)) =
          Real.log r₁ - Real.log ((kT T : ℝ) / φ T) - Real.log (φ T / T) := by
        have hid : r₁ * T / (kT T : ℝ) = r₁ / (((kT T : ℝ) / φ T) * (φ T / T)) := by
          field_simp [hT.ne', hφT.ne', hkT_pos.ne']
        rw [hid, Real.log_div hr₁.ne' (by positivity),
          Real.log_mul (div_pos hkT_pos hφT).ne' (div_pos hφT hT).ne']
        ring
      rw [hlog_decomp, superlinearNorm_apply]
      dsimp only [g]
      field_simp [hT.ne', hφT.ne', hlog_pos.ne']
      ring
    have hlog : ((superlinearNorm φ T * g T : ℝ) : EReal) ≤
        ENNReal.log (P {ω | x ≤ M.xiScaled φ T 1 ω}) := by
      have h1 := ENNReal.log_monotone (hprod_ge.trans (measure_mono hsub))
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at h1
      exact h1
    have hmul := mul_le_mul_of_nonneg_left hlog
      (EReal.coe_nonneg.mpr (invNormSpeed (superlinearNorm φ) T).coe_nonneg)
    refine le_trans (le_of_eq ?_) hmul
    rw [← EReal.coe_mul]
    congr 1
    simp only [invNormSpeed_apply, NNReal.coe_inv, Real.coe_toNNReal _ hψ_pos.le]
    field_simp [hψ_pos.ne']
  have hEq : -(superRate x : EReal) = ((-x : ℝ) : EReal) := by
    rw [superRate_of_nonneg hx.le, EReal.coe_ennreal_ofReal, max_eq_left hx.le, EReal.coe_neg]
  rw [hEq]
  exact (EReal.tendsto_coe.mpr hg_tend).liminf_eq.symm.trans_le (liminf_le_liminf hpt)

/-- **Theorem 2.7 (`\label{t2.3}`, Superlinear Regime SLDP, `cimart.tex:275-286, 709-760`)**:
If `φ(T)` satisfies the superlinear scaling condition (\ref{1.4}) (`IsSuperlinearScaling φ`),
then `ξ_T(1)` satisfies the large deviation principle (`SatisfiesLDP`) with normalization function
`ψ(T) = φ(T) ln(φ(T) / T)` (`superlinearNorm φ`) and rate function `I_2 = superRate`. -/
theorem theorem_2_3_superlinear_ldp [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hφ : IsSuperlinearScaling φ) :
    SatisfiesLDP P (fun T ω ↦ M.xiScaled φ T 1 ω) (superlinearNorm φ) superRate := by
  have : IsProbabilityMeasure P := M.isProbabilityMeasure
  refine satisfiesLDP_superRate_of_tail_bounds
    (fun T ↦ M.measurable_xiScaled φ T 1) hφ.tendsto_superlinearNorm_atTop ?_
    (fun _ hx ↦ superlinear_tail_upper_bound M hφ hx)
    (fun _ hx ↦ superlinear_tail_lower_bound M hφ hx)
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop 0] with T hφT ω
  exact M.xiScaled_nonneg hφT 1 ω

/-- Canonical `TauCeti.Probability.HasLDP` form of **Theorem 2.7 (`\label{t2.3}`,
`cimart.tex:275-286, 709-760`)**. -/
theorem theorem_2_3_superlinear_hasLDP [MeasurableSpace Ω] {P : Measure Ω} {alpha lam mu : ℝ}
    (M : UniformCatastropheModel Ω P alpha lam mu) {φ : ℝ → ℝ}
    (hφ : IsSuperlinearScaling φ) :
    TauCeti.Probability.HasLDP atTop (invNormSpeed (superlinearNorm φ))
      (fun T : ℝ ↦ P.map (fun ω ↦ M.xiScaled φ T 1 ω)) superRate :=
  (theorem_2_3_superlinear_ldp M hφ).hasLDP (fun T ↦ M.measurable_xiScaled φ T 1)

end Papers.arxiv_2411_19255
