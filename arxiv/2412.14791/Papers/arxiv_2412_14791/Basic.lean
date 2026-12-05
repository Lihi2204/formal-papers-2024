module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Average case
   tractability of multivariate approximation with Gevrey type kernels", arXiv:2412.14791v1,
   https://arxiv.org/abs/2412.14791v1, DOI: https://doi.org/10.1016/j.jco.2025.101957. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import TauCeti.Topology.Order.DecreasingRearrangement
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Basic Definitions for Periodic Gevrey Kernels

Core definitions and basic spectral properties for the periodic Gevrey weights
`exp (-2 * β * |k|_p^α)`, their nonincreasing rearrangement `λ_{d,k}`, traces, and
spectral error sequences.

## Main declarations

- `lpPowSum`, `lpNorm`: the `ℓ_p^d` power sum `∑_j |k_j|^p` and norm `|k|_p` on `Fin d → ℤ`.
- `gevreyWeight`: the periodic Gevrey Fourier weight `exp (-2 * β * |k|_p^α)`.
- `gevreyEig`: the 0-indexed nonincreasing rearrangement `λ_{d, n+1}` via
  `TauCeti.decreasingRearrangement`.
- `gevreyTrace`, `gevreyHalfTrace`: the trace `Λ_d = ∑' k, λ_{d, k}` and half-power trace
  `∑' k, λ_{d, k}^{1/2}`.
- `spectralWorErr`, `spectralAvgErr`: spectral formulas `√(λ_{d, n+1})` and
  `(∑_{k ≥ n} λ_{d, k+1})^{1/2}`.
- `exists_equiv_gevreyEig`: enumerating `Fin d → ℤ` in nonincreasing order of `gevreyWeight`.

## Source correspondence

Section 2.1–2.2 (`main.tex`, `arXiv:2412.14791`), eqs. (2.1.1),
(2.2-0).
-/

public section

open Filter Finset Topology

namespace Papers.arxiv_2412_14791

/-- The `p`-th power sum `∑_{j=1}^d |k_j|^p` for a multi-index `k : Fin d → ℤ`. -/
noncomputable def lpPowSum {d : ℕ} (p : ℝ) (k : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, (|(k i : ℝ)|) ^ p

/-- The `ℓ_p^d` quasi-norm `|k|_p = (∑_{j=1}^d |k_j|^p)^{1/p}` on `Fin d → ℤ`. -/
noncomputable def lpNorm {d : ℕ} (p : ℝ) (k : Fin d → ℤ) : ℝ :=
  (lpPowSum p k) ^ (1 / p)

/-- The Gevrey Fourier eigenvalue `exp (-2 * β * |k|_p^α)` at multi-index `k : Fin d → ℤ`. -/
noncomputable def gevreyWeight {d : ℕ} (α β p : ℝ) (k : Fin d → ℤ) : ℝ :=
  Real.exp (-2 * β * (lpNorm p k) ^ α)

/-- The 0-indexed nonincreasing rearrangement `λ_{d, n+1}` of `gevreyWeight`. -/
noncomputable def gevreyEig (d : ℕ) (α β p : ℝ) (n : ℕ) : ℝ :=
  TauCeti.decreasingRearrangement (gevreyWeight (d := d) α β p) n

/-- The trace `Λ_d = ∑_{k ∈ ℤ^d} exp (-2 * β * |k|_p^α)` of the Gevrey covariance operator. -/
noncomputable def gevreyTrace (d : ℕ) (α β p : ℝ) : ℝ :=
  ∑' k : Fin d → ℤ, gevreyWeight α β p k

/-- The half-power trace `∑_{k ∈ ℤ^d} exp (-β * |k|_p^α)`. -/
noncomputable def gevreyHalfTrace (d : ℕ) (α β p : ℝ) : ℝ :=
  ∑' k : Fin d → ℤ, Real.exp (-β * (lpNorm p k) ^ α)

/-- Spectral worst-case error formula `√(λ_{d, n+1})`. -/
noncomputable def spectralWorErr (α β p : ℝ) (n d : ℕ) : ℝ :=
  Real.sqrt (gevreyEig d α β p n)

/-- Spectral average-case error formula `(∑_{j=0}^∞ λ_{d, n+j+1})^{1/2}`. -/
noncomputable def spectralAvgErr (α β p : ℝ) (n d : ℕ) : ℝ :=
  Real.sqrt (∑' j : ℕ, gevreyEig d α β p (n + j))

/-! ### Unfolding and basic lemmas -/

lemma lpPowSum_def {d : ℕ} (p : ℝ) (k : Fin d → ℤ) :
    lpPowSum p k = ∑ i : Fin d, (|(k i : ℝ)|) ^ p := by rfl

lemma lpNorm_def {d : ℕ} (p : ℝ) (k : Fin d → ℤ) :
    lpNorm p k = (lpPowSum p k) ^ (1 / p) := by rfl

lemma gevreyWeight_def {d : ℕ} (α β p : ℝ) (k : Fin d → ℤ) :
    gevreyWeight α β p k = Real.exp (-2 * β * (lpNorm p k) ^ α) := by rfl

lemma gevreyEig_def (d : ℕ) (α β p : ℝ) (n : ℕ) :
    gevreyEig d α β p n =
      TauCeti.decreasingRearrangement (gevreyWeight (d := d) α β p) n := by rfl

lemma gevreyTrace_def (d : ℕ) (α β p : ℝ) :
    gevreyTrace d α β p = ∑' k : Fin d → ℤ, gevreyWeight α β p k := by rfl

lemma gevreyHalfTrace_def (d : ℕ) (α β p : ℝ) :
    gevreyHalfTrace d α β p = ∑' k : Fin d → ℤ, Real.exp (-β * (lpNorm p k) ^ α) := by rfl

lemma spectralWorErr_def (α β p : ℝ) (n d : ℕ) :
    spectralWorErr α β p n d = Real.sqrt (gevreyEig d α β p n) := by rfl

lemma spectralAvgErr_def (α β p : ℝ) (n d : ℕ) :
    spectralAvgErr α β p n d = Real.sqrt (∑' j : ℕ, gevreyEig d α β p (n + j)) := by rfl

lemma lpPowSum_nonneg {d : ℕ} (p : ℝ) (k : Fin d → ℤ) : 0 ≤ lpPowSum p k :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

lemma lpNorm_nonneg {d : ℕ} (p : ℝ) (k : Fin d → ℤ) : 0 ≤ lpNorm p k :=
  Real.rpow_nonneg (lpPowSum_nonneg p k) _

@[simp]
lemma lpPowSum_zero {d : ℕ} {p : ℝ} (hp : p ≠ 0) : lpPowSum p (0 : Fin d → ℤ) = 0 := by
  simp [lpPowSum, Real.zero_rpow hp]

@[simp]
lemma lpNorm_zero {d : ℕ} {p : ℝ} (hp : 0 < p) : lpNorm p (0 : Fin d → ℤ) = 0 := by
  simp [lpNorm, lpPowSum_zero hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

@[simp]
lemma lpPowSum_neg {d : ℕ} (p : ℝ) (k : Fin d → ℤ) : lpPowSum p (-k) = lpPowSum p k := by
  simp [lpPowSum]

@[simp]
lemma lpNorm_neg {d : ℕ} (p : ℝ) (k : Fin d → ℤ) : lpNorm p (-k) = lpNorm p k := by
  simp [lpNorm]

lemma lpNorm_rpow_p {d : ℕ} {p : ℝ} (hp : 0 < p) (k : Fin d → ℤ) :
    (lpNorm p k) ^ p = lpPowSum p k := by
  rw [lpNorm, ← Real.rpow_mul (lpPowSum_nonneg p k), one_div_mul_cancel hp.ne', Real.rpow_one]

lemma lpNorm_rpow_eq_lpPowSum_rpow {d : ℕ} (p α : ℝ) (k : Fin d → ℤ) :
    (lpNorm p k) ^ α = (lpPowSum p k) ^ (α / p) := by
  rw [lpNorm, ← Real.rpow_mul (lpPowSum_nonneg p k), one_div_mul_eq_div]

lemma one_le_lpPowSum_of_ne_zero {d : ℕ} {p : ℝ} (hp : 0 < p) {k : Fin d → ℤ} (hk : k ≠ 0) :
    1 ≤ lpPowSum p k := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by
    have : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
    exact_mod_cast this
  rw [lpPowSum]
  calc (1 : ℝ) = (1 : ℝ) ^ p := (Real.one_rpow p).symm
    _ ≤ (|(k i : ℝ)|) ^ p := Real.rpow_le_rpow zero_le_one h1 hp.le
    _ ≤ ∑ j : Fin d, (|(k j : ℝ)|) ^ p :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (|(k j : ℝ)|) ^ p)
          (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)

lemma one_le_lpNorm_of_ne_zero {d : ℕ} {p : ℝ} (hp : 0 < p) {k : Fin d → ℤ} (hk : k ≠ 0) :
    1 ≤ lpNorm p k := by
  rw [lpNorm]
  exact Real.one_le_rpow (one_le_lpPowSum_of_ne_zero hp hk) (one_div_pos.mpr hp).le

lemma lpPowSum_le_lpNorm_rpow {d : ℕ} {α p : ℝ} (hp : 0 < p) (hpa : p ≤ α) (k : Fin d → ℤ) :
    lpPowSum p k ≤ (lpNorm p k) ^ α := by
  by_cases hk : k = 0
  · subst hk
    rw [lpPowSum_zero hp.ne', lpNorm_zero hp, Real.zero_rpow (lt_of_lt_of_le hp hpa).ne']
  · rw [← lpNorm_rpow_p hp k]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_lpNorm_of_ne_zero hp hk) hpa

lemma lpNorm_rpow_le_lpPowSum {d : ℕ} {α p : ℝ} (hα : 0 < α) (hap : α ≤ p) (k : Fin d → ℤ) :
    (lpNorm p k) ^ α ≤ lpPowSum p k := by
  have hp : 0 < p := lt_of_lt_of_le hα hap
  by_cases hk : k = 0
  · subst hk
    rw [lpPowSum_zero hp.ne', lpNorm_zero hp, Real.zero_rpow hα.ne']
  · rw [← lpNorm_rpow_p hp k]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_lpNorm_of_ne_zero hp hk) hap

lemma gevreyWeight_pos {d : ℕ} (α β p : ℝ) (k : Fin d → ℤ) : 0 < gevreyWeight α β p k :=
  Real.exp_pos _

lemma gevreyWeight_nonneg {d : ℕ} (α β p : ℝ) (k : Fin d → ℤ) : 0 ≤ gevreyWeight α β p k :=
  (gevreyWeight_pos α β p k).le

@[simp]
lemma gevreyWeight_zero {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    gevreyWeight α β p (0 : Fin d → ℤ) = 1 := by
  simp [gevreyWeight, lpNorm_zero hp, Real.zero_rpow hα.ne']

@[simp]
lemma gevreyWeight_neg {d : ℕ} (α β p : ℝ) (k : Fin d → ℤ) :
    gevreyWeight α β p (-k) = gevreyWeight α β p k := by
  simp [gevreyWeight]

lemma gevreyWeight_le_one {d : ℕ} {α β p : ℝ} (hβ : 0 ≤ β) (k : Fin d → ℤ) :
    gevreyWeight α β p k ≤ 1 := by
  rw [gevreyWeight]
  apply Real.exp_le_one_iff.mpr
  have h1 : 0 ≤ (lpNorm p k) ^ α := Real.rpow_nonneg (lpNorm_nonneg p k) α
  nlinarith

lemma gevreyWeight_rpow {d : ℕ} (α β p τ : ℝ) (k : Fin d → ℤ) :
    (gevreyWeight α β p k) ^ τ = Real.exp (-2 * β * τ * (lpNorm p k) ^ α) := by
  rw [gevreyWeight, ← Real.exp_mul]
  ring_nf

lemma sqrt_gevreyWeight {d : ℕ} (α β p : ℝ) (k : Fin d → ℤ) :
    Real.sqrt (gevreyWeight α β p k) = Real.exp (-β * (lpNorm p k) ^ α) := by
  rw [Real.sqrt_eq_rpow, gevreyWeight_rpow]
  ring_nf

/-! ### Finiteness of balls and summability -/

lemma abs_coord_le_of_lpPowSum_le {d : ℕ} {p R : ℝ} (hp : 0 < p)
    {k : Fin d → ℤ} (hk : lpPowSum p k ≤ R) (i : Fin d) :
    |(k i : ℝ)| ≤ R ^ (1 / p) := by
  have hi : (|(k i : ℝ)|) ^ p ≤ R := by
    calc (|(k i : ℝ)|) ^ p
        ≤ ∑ j : Fin d, (|(k j : ℝ)|) ^ p :=
          Finset.single_le_sum (f := fun j : Fin d ↦ (|(k j : ℝ)|) ^ p)
            (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
      _ = lpPowSum p k := rfl
      _ ≤ R := hk
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hi (one_div_pos.mpr hp).le
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at hpow

lemma finite_setOf_lpPowSum_le {d : ℕ} {p : ℝ} (hp : 0 < p) (R : ℝ) :
    {k : Fin d → ℤ | lpPowSum p k ≤ R}.Finite := by
  by_cases hR : R < 0
  · refine Set.Finite.subset Set.finite_empty fun k hk ↦ ?_
    exact absurd (lt_of_le_of_lt (lpPowSum_nonneg p k) (lt_of_le_of_lt hk hR)) (lt_irrefl _)
  · push Not at hR
    set M : ℤ := ⌈R ^ (1 / p)⌉
    have hsub : {k : Fin d → ℤ | lpPowSum p k ≤ R} ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (-M) M := by
      intro k hk i _
      have habs := abs_coord_le_of_lpPowSum_le hp hk i
      have hM : |(k i : ℝ)| ≤ (M : ℝ) := habs.trans (Int.le_ceil _)
      have hpair := abs_le.mp hM
      exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩
    exact (Set.Finite.pi fun _ ↦ Set.finite_Icc (-M) M).subset hsub

lemma tendsto_gevreyWeight_cofinite {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    Tendsto (gevreyWeight (d := d) α β p) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  set R : ℝ := max 0 ((Real.log (1 / ε) / (2 * β)) ^ (p / α))
  refine (finite_setOf_lpPowSum_le hp R).subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_pos (gevreyWeight_pos α β p k),
    not_lt] at hk
  change lpPowSum p k ≤ R
  by_contra hlt
  push Not at hlt
  have hpos : (Real.log (1 / ε) / (2 * β)) ^ (p / α) < lpPowSum p k :=
    lt_of_le_of_lt (le_max_right _ _) hlt
  have h1 : 0 < lpPowSum p k := lt_of_le_of_lt (le_max_left _ _) hlt
  have hlog : Real.log (1 / ε) / (2 * β) < (lpNorm p k) ^ α := by
    rw [lpNorm_rpow_eq_lpPowSum_rpow]
    by_cases hε1 : 1 ≤ ε
    · have hle : Real.log (1 / ε) ≤ 0 :=
        Real.log_nonpos (by positivity) (div_le_one_of_le₀ hε1 hε.le)
      exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg hle (by positivity))
        (Real.rpow_pos_of_pos h1 _)
    · push Not at hε1
      have hlogpos : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε hε1)
      have hdpos : 0 < Real.log (1 / ε) / (2 * β) := by positivity
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hdpos.le _) hpos (div_pos hα hp)
      have hexp : (p / α) * (α / p) = 1 := by field_simp [hα.ne', hp.ne']
      rwa [← Real.rpow_mul hdpos.le, hexp, Real.rpow_one] at hpow
  have hexp : Real.log (1 / ε) < 2 * β * (lpNorm p k) ^ α := by
    rwa [div_lt_iff₀ (by positivity), mul_comm] at hlog
  have hlt2 : gevreyWeight α β p k < ε := by
    rw [gevreyWeight]
    have : -2 * β * (lpNorm p k) ^ α < Real.log ε := by
      have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
      linarith
    calc Real.exp (-2 * β * (lpNorm p k) ^ α) < Real.exp (Real.log ε) :=
          Real.exp_lt_exp.mpr this
      _ = ε := Real.exp_log hε
  linarith

private lemma summable_exp_neg_nat_rpow {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    Summable fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ γ) := by
  set m : ℕ := ⌈2 / γ⌉₊ + 1
  have hmγ : 2 < (m : ℝ) * γ := by
    have h1 : 2 / γ ≤ (⌈2 / γ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 2 / γ < (m : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      linarith
    rwa [div_lt_iff₀ hγ] at h2
  have hsum_p :
      Summable fun n : ℕ ↦ ((Nat.factorial m : ℝ) / c ^ m) * ((n : ℝ) ^ ((m : ℝ) * γ))⁻¹ :=
    ((Real.summable_nat_rpow_inv (p := (m : ℝ) * γ)).mpr (by linarith)).mul_left _
  refine Summable.of_norm_bounded_eventually hsum_p ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set x : ℝ := c * (n : ℝ) ^ γ
  have hx : 0 < x := by positivity
  have hfact : x ^ m / (Nat.factorial m : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le m
  have h1 : Real.exp (-x) ≤ (Nat.factorial m : ℝ) / x ^ m := by
    rw [Real.exp_neg, inv_eq_one_div]
    rw [div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx m)]
    have h2 := mul_le_mul_of_nonneg_right hfact (Nat.cast_nonneg (Nat.factorial m))
    rw [div_mul_cancel₀ _ (by positivity)] at h2
    linarith
  have hxpow : x ^ m = c ^ m * (n : ℝ) ^ ((m : ℝ) * γ) := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ γ) m, ← Real.rpow_mul hn_pos.le, mul_comm γ]
  calc Real.exp (-c * (n : ℝ) ^ γ) = Real.exp (-x) := by simp only [x, neg_mul]
    _ ≤ (Nat.factorial m : ℝ) / x ^ m := h1
    _ = ((Nat.factorial m : ℝ) / c ^ m) * ((n : ℝ) ^ ((m : ℝ) * γ))⁻¹ := by
        rw [hxpow, div_mul_eq_div_div, div_eq_mul_inv]

private lemma summable_exp_neg_int_rpow {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    Summable fun k : ℤ ↦ Real.exp (-c * (|(k : ℝ)|) ^ γ) := by
  have hnat : Summable fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ γ) :=
    summable_exp_neg_nat_rpow hc hγ
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hnat.congr fun n ↦ ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · refine hnat.congr fun n ↦ ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma summable_prod_fin_int {d : ℕ} {f : ℤ → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hf : Summable f) :
    Summable fun k : Fin d → ℤ ↦ ∏ i : Fin d, f (k i) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ℤ) p.1 p.2
        invFun := fun k ↦ (k 0, Fin.tail k)
        left_inv := fun p ↦ by ext <;> simp [Fin.tail]
        right_inv := fun k ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
    rw [← e.summable_iff]
    have hmul : Summable fun p : ℤ × (Fin d → ℤ) ↦ f p.1 * ∏ i : Fin d, f (p.2 i) :=
      Summable.mul_of_nonneg hf ih hf0 (fun k ↦ Finset.prod_nonneg fun i _ ↦ hf0 (k i))
    refine hmul.congr fun p ↦ ?_
    change f p.1 * ∏ i : Fin d, f (p.2 i) =
      ∏ i : Fin (d + 1), f (Fin.cons (α := fun _ ↦ ℤ) p.1 p.2 i)
    rw [Fin.prod_univ_succ]
    simp

/-- For any `α, c, p > 0`, the Gevrey exponential `exp (-c * |k|_p^α)` is summable over `ℤ^d`. -/
theorem summable_exp_neg_mul_lpNorm_rpow {d : ℕ} {α c p : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hp : 0 < p) :
    Summable fun k : Fin d → ℤ ↦ Real.exp (-c * (lpNorm p k) ^ α) := by
  by_cases hd : d = 0
  · subst hd
    exact Summable.of_finite
  · have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    set c' : ℝ := c / (d : ℝ)
    have hc' : 0 < c' := by positivity
    have h1d : Summable fun z : ℤ ↦ Real.exp (-c' * (|(z : ℝ)|) ^ α) :=
      summable_exp_neg_int_rpow hc' hα
    have hprod : Summable fun k : Fin d → ℤ ↦ ∏ i : Fin d, Real.exp (-c' * (|(k i : ℝ)|) ^ α) :=
      summable_prod_fin_int (f := fun z : ℤ ↦ Real.exp (-c' * (|(z : ℝ)|) ^ α))
        (fun _ ↦ (Real.exp_pos _).le) h1d
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) ?_ hprod
    intro k
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hle : ∀ i : Fin d, (|(k i : ℝ)|) ^ α ≤ (lpNorm p k) ^ α := by
      intro i
      have hcoord : (|(k i : ℝ)|) ^ p ≤ lpPowSum p k :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (|(k j : ℝ)|) ^ p)
          (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
      have hnorm : |(k i : ℝ)| ≤ lpNorm p k := by
        rw [lpNorm]
        have := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hcoord
          (one_div_pos.mpr hp).le
        rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at this
      exact Real.rpow_le_rpow (abs_nonneg _) hnorm hα.le
    calc -c * (lpNorm p k) ^ α
        = ∑ _ : Fin d, (-c' * (lpNorm p k) ^ α) := by
            simp only [c', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hd_pos.ne']
      _ ≤ ∑ i : Fin d, (-c' * (|(k i : ℝ)|) ^ α) := by
            apply Finset.sum_le_sum
            intro i _
            nlinarith [hle i]

theorem summable_gevreyWeight {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    Summable (gevreyWeight (d := d) α β p) := by
  refine (summable_exp_neg_mul_lpNorm_rpow (d := d) hα (by positivity : 0 < 2 * β) hp).congr ?_
  intro k
  rw [gevreyWeight]
  ring_nf

theorem summable_gevreyWeight_rpow {d : ℕ} {α β p τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hτ : 0 < τ) :
    Summable fun k : Fin d → ℤ ↦ (gevreyWeight α β p k) ^ τ := by
  have h := summable_exp_neg_mul_lpNorm_rpow (d := d) hα (by positivity : 0 < 2 * β * τ) hp
  refine h.congr fun k ↦ ?_
  rw [gevreyWeight_rpow]
  ring_nf

theorem summable_gevreyHalfWeight {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    Summable fun k : Fin d → ℤ ↦ Real.exp (-β * (lpNorm p k) ^ α) :=
  summable_exp_neg_mul_lpNorm_rpow hα hβ hp

/-! ### Nonincreasing rearrangement enumeration -/

/-- Any positive function `r : ι → ℝ` on a countably infinite type with `r → 0` along `cofinite`
admits a bijection `e : ℕ ≃ ι` enumerating `r` in nonincreasing order, matching
`TauCeti.decreasingRearrangement r`. -/
theorem exists_equiv_decreasingRearrangement {ι : Type*} [Countable ι] [Infinite ι]
    {r : ι → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_tend : Tendsto r cofinite (𝓝 0)) :
    ∃ e : ℕ ≃ ι, ∀ n, r (e n) = TauCeti.decreasingRearrangement r n := by
  classical
  let enc : ι → ℕ := (Countable.exists_injective_nat ι).choose
  have henc : Function.Injective enc := (Countable.exists_injective_nat ι).choose_spec
  let rel : ι → ι → Prop := fun i j ↦ r j < r i ∨ (r i = r j ∧ enc i < enc j)
  have hrel_irrefl : ∀ i, ¬ rel i i := by
    intro i h; rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have hrel_trans : ∀ {i j k}, rel i j → rel j k → rel i k := by
    intro i j k hij hjk
    rcases hij with h1 | ⟨he1, h1⟩ <;> rcases hjk with h2 | ⟨he2, h2⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, lt_trans h1 h2⟩
  have hrel_trichot : ∀ i j, i ≠ j → rel i j ∨ rel j i := by
    intro i j hij
    rcases lt_trichotomy (r i) (r j) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases lt_trichotomy (enc i) (enc j) with h' | h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact absurd (henc h') hij
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inl (Or.inl h)
  have hfin_pred : ∀ i : ι, {j : ι | rel j i}.Finite := by
    intro i
    have hge : {j : ι | r i ≤ r j}.Finite := by
      have hev := (Metric.tendsto_nhds.mp hr_tend) (r i) (hr_pos i)
      rw [Filter.eventually_cofinite] at hev
      refine hev.subset fun j hj ↦ ?_
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_pos (hr_pos j), not_lt]
      exact hj
    refine hge.subset fun j hj ↦ ?_
    rcases hj with h | ⟨h, _⟩
    · exact h.le
    · exact h.symm.le
  let idx : ι → ℕ := fun i ↦ (hfin_pred i).toFinset.card
  have hidx_lt : ∀ {i j}, rel i j → idx i < idx j := by
    intro i j hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, (hfin_pred j).mem_toFinset.mpr hij, ?_⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact hrel_irrefl i
    · intro k hk
      rw [Set.Finite.mem_toFinset] at hk ⊢
      exact hrel_trans hk hij
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    by_contra hne
    rcases hrel_trichot i j hne with h | h
    · exact (hidx_lt h).ne hij
    · exact (hidx_lt h).ne hij.symm
  have hidx_surj : Function.Surjective idx := by
    intro n
    have h_exists_ge : ∃ j : ι, n ≤ idx j := by
      obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (n + 1)
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj, hmax⟩ := s.exists_max_image idx hne
      have hsub : s.image idx ⊆ Finset.range (idx j + 1) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax k hk))
      have hcard : n + 1 ≤ idx j + 1 := by
        calc n + 1 = s.card := hs.symm
          _ = (s.image idx).card := (Finset.card_image_of_injective s hidx_inj).symm
          _ ≤ (Finset.range (idx j + 1)).card := Finset.card_le_card hsub
          _ = idx j + 1 := Finset.card_range _
      exact ⟨j, by omega⟩
    obtain ⟨j, hj⟩ := h_exists_ge
    by_cases hjeq : idx j = n
    · exact ⟨j, hjeq⟩
    · have hlt : n < idx j := lt_of_le_of_ne hj (Ne.symm hjeq)
      set S : Finset ι := (hfin_pred j).toFinset
      have hS_inj : ∀ k ∈ S, idx k < S.card := fun k hk ↦
        hidx_lt ((hfin_pred j).mem_toFinset.mp hk)
      have hS_img : S.image idx = Finset.range S.card := by
        apply Finset.eq_of_subset_of_card_le
        · intro m hm
          rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
          exact Finset.mem_range.mpr (hS_inj k hk)
        · rw [Finset.card_range, Finset.card_image_of_injective S hidx_inj]
      have hn_mem : n ∈ S.image idx := by
        rw [hS_img]
        exact Finset.mem_range.mpr hlt
      rcases Finset.mem_image.mp hn_mem with ⟨k, _, hk⟩
      exact ⟨k, hk⟩
  let e : ℕ ≃ ι := (Equiv.ofBijective idx ⟨hidx_inj, hidx_surj⟩).symm
  have he_idx : ∀ n, idx (e n) = n := fun n ↦ Equiv.ofBijective_apply_symm_apply _ _ n
  have hanti : Antitone (r ∘ e) := by
    intro m n hmn
    by_cases heq : m = n
    · subst heq; exact le_rfl
    · have hne : e m ≠ e n := fun h ↦ heq (e.injective h)
      rcases hrel_trichot (e m) (e n) hne with h | h
      · rcases h with h1 | ⟨h1, _⟩
        · exact h1.le
        · exact h1.symm.le
      · have := hidx_lt h
        rw [he_idx, he_idx] at this
        omega
  have hbdd : BddAbove (Set.range r) := by
    refine ⟨r (e 0), ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [← e.apply_symm_apply i]
    exact hanti (Nat.zero_le _)
  refine ⟨e, fun n ↦ le_antisymm ?_ ?_⟩
  · apply TauCeti.le_decreasingRearrangement hbdd (s := (Finset.range (n + 1)).map e.toEmbedding)
    · simp
    · intro i hi
      rcases Finset.mem_map.mp hi with ⟨m, hm, rfl⟩
      exact hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  · apply TauCeti.decreasingRearrangement_le_of_card_le (hr_pos (e n)).le
      (s := (Finset.range n).map e.toEmbedding)
    · simp
    · intro i hi
      have hge : n ≤ e.symm i := by
        by_contra hlt
        push Not at hlt
        apply hi
        exact Finset.mem_map.mpr ⟨e.symm i, Finset.mem_range.mpr hlt, by simp⟩
      have := hanti hge
      simpa using this

theorem exists_equiv_gevreyEig {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ∃ e : ℕ ≃ (Fin d → ℤ), ∀ n, gevreyWeight α β p (e n) = gevreyEig d α β p n := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Infinite (Fin d → ℤ) := Pi.infinite_of_right
  exact exists_equiv_decreasingRearrangement (gevreyWeight_pos α β p)
    (tendsto_gevreyWeight_cofinite hα hβ hp)

/-! ### Properties of `gevreyEig`, `gevreyTrace`, and `gevreyHalfTrace` -/

lemma bddAbove_range_gevreyWeight {d : ℕ} {α β p : ℝ} (hβ : 0 ≤ β) :
    BddAbove (Set.range (gevreyWeight (d := d) α β p)) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact gevreyWeight_le_one hβ k⟩

lemma gevreyEig_nonneg (d : ℕ) {α β p : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    0 ≤ gevreyEig d α β p n := by
  have _ := hβ
  exact TauCeti.decreasingRearrangement_nonneg n

lemma gevreyEig_antitone (d : ℕ) {α β p : ℝ} (hβ : 0 ≤ β) :
    Antitone (gevreyEig d α β p) := by
  have _ := hβ
  exact fun _ _ h ↦ TauCeti.antitone_decreasingRearrangement h

lemma gevreyEig_le_one (d : ℕ) {α β p : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    gevreyEig d α β p n ≤ 1 := by
  apply TauCeti.decreasingRearrangement_le_of_card_le zero_le_one (s := ∅) (by simp)
  intro k _
  exact gevreyWeight_le_one hβ k

lemma gevreyEig_zero (d : ℕ) {α β p : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hp : 0 < p) :
    gevreyEig d α β p 0 = 1 := by
  apply le_antisymm (gevreyEig_le_one d hβ 0)
  apply TauCeti.le_decreasingRearrangement (bddAbove_range_gevreyWeight hβ) (s := {0}) (by simp)
  intro k hk
  simp only [Finset.mem_singleton] at hk
  rw [hk, gevreyWeight_zero hα hp]

lemma gevreyEig_pos {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (n : ℕ) :
    0 < gevreyEig d α β p n := by
  obtain ⟨e, he⟩ := exists_equiv_gevreyEig hd hα hβ hp
  rw [← he n]
  exact gevreyWeight_pos α β p (e n)

lemma summable_gevreyEig {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    Summable (gevreyEig d α β p) := by
  obtain ⟨e, he⟩ := exists_equiv_gevreyEig hd hα hβ hp
  exact ((summable_gevreyWeight hα hβ hp).comp_injective e.injective).congr fun n ↦ he n

lemma summable_gevreyEig_rpow {d : ℕ} (hd : 1 ≤ d) {α β p τ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hτ : 0 < τ) :
    Summable fun n ↦ (gevreyEig d α β p n) ^ τ := by
  obtain ⟨e, he⟩ := exists_equiv_gevreyEig hd hα hβ hp
  exact ((summable_gevreyWeight_rpow hα hβ hp hτ).comp_injective e.injective).congr fun n ↦ by
    simp [he n]

lemma tsum_gevreyEig_eq_gevreyTrace {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    (∑' n : ℕ, gevreyEig d α β p n) = gevreyTrace d α β p := by
  obtain ⟨e, he⟩ := exists_equiv_gevreyEig hd hα hβ hp
  calc (∑' n : ℕ, gevreyEig d α β p n)
      = ∑' n : ℕ, gevreyWeight α β p (e n) := tsum_congr fun n ↦ (he n).symm
    _ = ∑' k : Fin d → ℤ, gevreyWeight α β p k := e.tsum_eq (gevreyWeight α β p)
    _ = gevreyTrace d α β p := rfl

lemma tsum_gevreyEig_rpow_half_eq {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    (∑' n : ℕ, (gevreyEig d α β p n) ^ (1 / 2 : ℝ)) = gevreyHalfTrace d α β p := by
  obtain ⟨e, he⟩ := exists_equiv_gevreyEig hd hα hβ hp
  calc (∑' n : ℕ, (gevreyEig d α β p n) ^ (1 / 2 : ℝ))
      = ∑' n : ℕ, Real.exp (-β * (lpNorm p (e n)) ^ α) := by
          refine tsum_congr fun n ↦ ?_
          rw [← he n, gevreyWeight_rpow]; ring_nf
    _ = ∑' k : Fin d → ℤ, Real.exp (-β * (lpNorm p k) ^ α) :=
          e.tsum_eq (fun k : Fin d → ℤ ↦ Real.exp (-β * (lpNorm p k) ^ α))
    _ = gevreyHalfTrace d α β p := rfl

lemma one_le_gevreyTrace {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    1 ≤ gevreyTrace d α β p := by
  rw [gevreyTrace]
  calc (1 : ℝ) = gevreyWeight α β p 0 := (gevreyWeight_zero hα hp).symm
    _ ≤ ∑' k : Fin d → ℤ, gevreyWeight α β p k :=
        (summable_gevreyWeight hα hβ hp).le_tsum 0 fun k _ ↦ gevreyWeight_nonneg α β p k

lemma one_le_gevreyHalfTrace {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    1 ≤ gevreyHalfTrace d α β p := by
  rw [gevreyHalfTrace]
  calc (1 : ℝ) = Real.exp (-β * (lpNorm p (0 : Fin d → ℤ)) ^ α) := by
          simp [lpNorm_zero hp, Real.zero_rpow hα.ne']
    _ ≤ ∑' k : Fin d → ℤ, Real.exp (-β * (lpNorm p k) ^ α) :=
        (summable_gevreyHalfWeight hα hβ hp).le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le

lemma gevreyTrace_le_gevreyHalfTrace {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    gevreyTrace d α β p ≤ gevreyHalfTrace d α β p := by
  rw [gevreyTrace, gevreyHalfTrace]
  apply (summable_gevreyWeight hα hβ hp).tsum_le_tsum _ (summable_gevreyHalfWeight hα hβ hp)
  intro k
  rw [gevreyWeight]
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ (lpNorm p k) ^ α := Real.rpow_nonneg (lpNorm_nonneg p k) α
  nlinarith

lemma spectralWorErr_zero {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hp : 0 < p) :
    spectralWorErr α β p 0 d = 1 := by
  simp [spectralWorErr, gevreyEig_zero d hα hβ hp]

lemma spectralAvgErr_zero_sq {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    (spectralAvgErr α β p 0 d) ^ 2 = gevreyTrace d α β p := by
  rw [spectralAvgErr]
  simp only [zero_add]
  rw [tsum_gevreyEig_eq_gevreyTrace hd hα hβ hp,
    Real.sq_sqrt (zero_le_one.trans (one_le_gevreyTrace hα hβ hp))]

lemma one_le_spectralAvgErr_zero {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    1 ≤ spectralAvgErr α β p 0 d := by
  rw [spectralAvgErr]
  simp only [zero_add]
  rw [tsum_gevreyEig_eq_gevreyTrace hd hα hβ hp]
  exact Real.one_le_sqrt.mpr (one_le_gevreyTrace hα hβ hp)

lemma spectralWorErr_le_spectralAvgErr {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (n : ℕ) :
    spectralWorErr α β p n d ≤ spectralAvgErr α β p n d := by
  rw [spectralWorErr, spectralAvgErr]
  apply Real.sqrt_le_sqrt
  have hsum : Summable fun j : ℕ ↦ gevreyEig d α β p (n + j) :=
    (summable_gevreyEig hd hα hβ hp).comp_injective (add_right_injective n)
  simpa using hsum.le_tsum 0 fun j _ ↦ gevreyEig_nonneg d hβ.le (n + j)

end Papers.arxiv_2412_14791
