module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel García Solla, "On the time
   complexity analysis of numerical percolation threshold estimation", arXiv:2410.11874,
   https://arxiv.org/abs/2410.11874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11874.Methodology
public import Papers.arxiv_2410_11874.Preliminaries
public import Papers.arxiv_2410_11874.TwoDimDuality

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analysis of 3-Dimensional Percolation Systems and Joint Non-Vacuity (§6 of `arXiv:2410.11874`)

This module proves all mathematical results of Section 6 (*3-dimensional systems*) of
`arXiv:2410.11874` under standard Lean axioms, together with unconditional non-degenerate joint
witnesses exercising Algorithm 1 and the grid-percolation carriers:

* **§6.1 3D traversal scalar field, estimators, and threshold intersections**:
  - Reflection and `x ↔ y` exchange symmetries of `dfsScalarField3D` (`main.tex:3653–3674`), plus
    explicit asymmetry under `x ↔ z` exchange (`f(1, 0, 0, 1/2) = 1/8 ≠ 1/2 = f(0, 0, 1, 1/2)`).
  - Exact continuous triple integral `∫_{ℝ^3} f(x, y, z, p) = c0Raw3D p = -4 / (3 ln^3 p)` and
    range normalization `c0Hat3D n p = 4 n^3 / (4 - 3 n^3 ln^3 p)` (`main.tex:3677–3685`).
  - Counterexample at `p = 1 / 2` separating the exact triple series (`201 / 35`) from the 7-region
    decomposition (`24503 / 7250`, `main.tex:3692–3696`; see `README.md` `## Formalization Notes`),
    exact evaluation of the full triple series
    `∑_{x, y, z ∈ ℤ} f(x, y, z, p) = c1Raw3DExact p = c1Raw2D p * (1 + p) / (1 - p)` with
    `lim_{p → 1⁻} c1Raw3DExact p / c0Raw3D p = 1`, AND exact algebraic evaluation of the 7-region
    series (`main.tex:3693–3695`) to `c1Raw3DPaper p` (`main.tex:3696`), together with range
    normalizations `c1Hat3DExact` and `c1Hat3DPaper` (`main.tex:3700–3703`).
  - Fixed-occupancy large-`n` limits (`main.tex:3727–3736`) and rigorous root enclosures for all
    four estimator-intersection equations (`≈ 0.426651`, `≈ 1.363901`, `≈ 0.394001`, and
    `≈ 0.355144`, `main.tex:3739–3751`).
* **§6.2 3D worst-case complexity**: exact continuous and discrete closed forms for `M = n^3`,
  asymptotic limits `T_worst(n) / n^6 → 1 / 2` and `T_worst(n) / (n^3 H_{n^3})^2 → 0`, and
  `T_worst(n) = Θ(n^6)` (`main.tex:3757–3829`).
* **§6.3 3D average-case complexity**: regime limits for `modelCluster (n^3)`, `c0Hat3D`,
  `c1Hat3DExact`, `c1Hat3DPaper`, and the 3D insertion probability `1 - E_{n^3}(i) / n^3`, exact
  equivalence `T_avg(n, I_n) / I_n → 1` for every horizon `I_n → ∞` with `I_n = O(n^3)` (yielding
  `Θ(n^3)`, hence `O(n^3)`, for `I_n = Θ(n^3)`), and 3D normalized occupancy-ratio limits
  `1 - e^(-ξ)` and `ξ` (`main.tex:3853–4004`).
* **Joint non-vacuity witnesses**: explicit non-degenerate `4 × 4` execution of Algorithm 1
  witnessing interior spanning-cluster merging, Moore–von Neumann duality, exact cluster count, and
  space bounds simultaneously.
-/

public section

namespace Papers.arxiv_2410_11874

open Asymptotics Filter Finset MeasureTheory PaperLib Topology

/-! ### §6.1 3D Traversal Scalar Field, Estimators, and Intersection Roots (`main.tex:3653–3751`) -/

/-- **Factorization, Symmetries, and `x ↔ z` Asymmetry of `dfsScalarField3D`**
(`main.tex:3653–3674`): `f(x, y, z, p) = f_2D(x, y, p) * p^|z|` is invariant under `x ↦ -x`,
`y ↦ -y`, `z ↦ -z`, and `(x, y) ↦ (y, x)`, whereas exchanging `x` and `z` is not a symmetry
(`f(1, 0, 0, 1/2) = 1/8 ≠ 1/2 = f(0, 0, 1, 1/2)`). -/
theorem dfsScalarField3D_factor_and_symmetries :
    (∀ p > 0, ∀ x y z : ℝ,
      dfsScalarField3D p x y z = dfsScalarField2D p x y * p ^ |z|) ∧
    (∀ p x y z : ℝ,
      dfsScalarField3D p (-x) y z = dfsScalarField3D p x y z ∧
      dfsScalarField3D p x (-y) z = dfsScalarField3D p x y z ∧
      dfsScalarField3D p x y (-z) = dfsScalarField3D p x y z ∧
      dfsScalarField3D p y x z = dfsScalarField3D p x y z ∧
      dfsScalarField3D p 0 0 0 = 1) ∧
    dfsScalarField3D (1 / 2) 1 0 0 ≠ dfsScalarField3D (1 / 2) 0 0 1 := by
  refine ⟨fun p hp x y z ↦ ?_, fun p x y z ↦ ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [dfsScalarField3D_eq_rpow, dfsScalarField2D_eq_rpow, ← Real.rpow_add hp]
    congr 1; ring
  · simp only [dfsScalarField3D_eq_rpow, abs_neg]
    congr 1
    rw [show -x - y = -(x + y) by ring, show -x + y = -(x - y) by ring, abs_neg, abs_neg]
    ring
  · simp only [dfsScalarField3D_eq_rpow, abs_neg]
    congr 1; rw [show x - -y = x + y by ring, show x + -y = x - y by ring]; ring
  · simp [dfsScalarField3D_eq_rpow, abs_neg]
  · simp only [dfsScalarField3D_eq_rpow]; congr 1; rw [abs_sub_comm y x, add_comm y x]; ring
  · simp [dfsScalarField3D_eq_rpow]
  · simp only [dfsScalarField3D_eq_rpow]; norm_num

/-- **3D Continuous Cluster-Size Estimator Integral and Range Normalization**
(`main.tex:3677–3685`): for every `p ∈ (0, 1)` and `n ≥ 1`,
`∫ w : (ℝ × ℝ) × ℝ, dfsScalarField3D p w.1.1 w.1.2 w.2 = c0Raw3D p = -4 / (3 * ln^3 p)` and
`rangeNormalize (n^3) (c0Raw3D p) = c0Hat3D n p = 4 n^3 / (4 - 3 n^3 ln^3 p)`. -/
theorem integral_dfsScalarField3D {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∫ w : (ℝ × ℝ) × ℝ, dfsScalarField3D p w.1.1 w.1.2 w.2) = c0Raw3D p ∧
      rangeNormalize ((n : ℝ) ^ 3) (c0Raw3D p) = c0Hat3D n p := by
  have hlog : Real.log p < 0 := Real.log_neg hp0 hp1
  have h2 := integral_dfsScalarField2D hp0 hp1
  have h1 := integral_rpow_mul_abs hp0 hp1 one_pos
  simp only [one_mul] at h1
  refine ⟨?_, ?_⟩
  · have hfac : ∀ w : (ℝ × ℝ) × ℝ,
        dfsScalarField3D p w.1.1 w.1.2 w.2 = dfsScalarField2D p w.1.1 w.1.2 * p ^ |w.2| :=
      fun w ↦ dfsScalarField3D_factor_and_symmetries.1 p hp0 w.1.1 w.1.2 w.2
    simp_rw [hfac]
    have hvol : (volume : Measure ((ℝ × ℝ) × ℝ)) = volume.prod volume := rfl
    rw [hvol, MeasureTheory.integral_prod_mul
      (fun u : ℝ × ℝ ↦ dfsScalarField2D p u.1 u.2) (fun z : ℝ ↦ p ^ |z|),
      h2.2.2, h1.2, c0Raw2D_eq_div, c0Raw3D_eq_div]
    have : Real.log p ≠ 0 := hlog.ne
    field_simp; ring
  · have hn3 : 0 < (n : ℝ) ^ 3 := by exact_mod_cast (show 0 < n ^ 3 by positivity)
    have hlog3 : Real.log p ^ 3 < 0 := Odd.pow_neg (by decide) hlog
    have hden : 4 - 3 * (n : ℝ) ^ 3 * Real.log p ^ 3 ≠ 0 := by nlinarith
    have hln : 3 * Real.log p ^ 3 ≠ 0 := mul_ne_zero (by norm_num) hlog3.ne
    have hd2 : -4 / (3 * Real.log p ^ 3) + (n : ℝ) ^ 3 ≠ 0 := by
      intro h; have := congrArg (· * (3 * Real.log p ^ 3)) h
      simp only [zero_mul, add_mul, div_mul_cancel₀ _ hln] at this; nlinarith
    have hlog_ne : Real.log p ≠ 0 := hlog.ne
    simp only [rangeNormalize_eq_mul_div, c0Raw3D_eq_div, c0Hat3D_eq_div]
    rw [← mul_div_assoc, div_eq_div_iff hd2 hden]
    field_simp; ring

/-- **Exact 3D Discrete Scalar-Field Series, Counterexample to Hyperoctahedral Reduction, and
7-Region Rational Identity** (`main.tex:3688–3704`, see `README.md` `## Formalization Notes`):
1. For every `p ∈ (0, 1)`, the full triple series evaluates exactly to
   `∑_{x, y, z ∈ ℤ} f(x, y, z, p) = c1Raw3DExact p = c1Raw2D p * (1 + p) / (1 - p)` and satisfies
   `lim_{p → 1⁻} c1Raw3DExact p / c0Raw3D p = 1`;
2. At `p = 1 / 2`, the full triple series equals `201 / 35 ≠ 24503 / 7250 = c1Raw3DPaper (1 / 2)`;
3. For every `p ∈ (0, 1)`, the 7-region series at `main.tex:3693–3695` evaluates identically to
   `c1Raw3DPaper p` (`main.tex:3696`), and range normalization yields `c1Hat3DExact` and
   `c1Hat3DPaper` (`main.tex:3700–3703`). -/
theorem tsum_dfsScalarField3D_exact_and_seven_region {n : ℕ} (hn : 1 ≤ n) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (∑' x : ℤ, ∑' y : ℤ, ∑' z : ℤ, dfsScalarField3D p (x : ℝ) (y : ℝ) (z : ℝ)) =
        c1Raw3DExact p ∧
      c1Raw3DExact p = c1Raw2D p * ((1 + p) / (1 - p)) ∧
      rangeNormalize ((n : ℝ) ^ 3) (c1Raw3DExact p) = c1Hat3DExact n p) ∧
    Tendsto (fun p : ℝ ↦ c1Raw3DExact p / c0Raw3D p) (𝓝[<] 1) (𝓝 1) ∧
    (∑' x : ℤ, ∑' y : ℤ, ∑' z : ℤ, dfsScalarField3D (1 / 2) (x : ℝ) (y : ℝ) (z : ℝ)) ≠
      c1Raw3DPaper (1 / 2) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      32 * (∑' m : ℕ, ∑ y ∈ Icc 1 (m + 1), ∑ z ∈ Icc 1 (m + 1), p ^ (3 * (m + 2) + y + z)) +
        16 * (∑' k : ℕ, ∑ y ∈ Icc 1 k, p ^ (4 * (k + 1) + y)) +
        24 * (∑' k : ℕ, ∑ z ∈ Icc 1 k, p ^ (3 * (k + 1) + z)) +
        16 * (∑' k : ℕ, ∑ z ∈ Icc 1 k, p ^ (4 * (k + 1) + z)) +
        6 * (∑' k : ℕ, p ^ (3 * (k + 1))) +
        12 * (∑' k : ℕ, p ^ (4 * (k + 1))) +
        8 * (∑' k : ℕ, p ^ (5 * (k + 1))) + 1 = c1Raw3DPaper p ∧
      rangeNormalize ((n : ℝ) ^ 3) (c1Raw3DPaper p) = c1Hat3DPaper n p) := by
  have h1d_tsum : ∀ p ∈ Set.Ioo (0 : ℝ) 1, (∑' z : ℤ, p ^ |(z : ℝ)|) = (1 + p) / (1 - p) := by
    intro p hp
    have hpos : HasSum (fun k : ℕ ↦ p ^ (k + 1)) (p / (1 - p)) := by
      simpa [pow_succ', div_eq_mul_inv] using
        (hasSum_geometric_of_lt_one hp.1.le hp.2).mul_left p
    have hsumm : Summable (fun z : ℤ ↦ p ^ |(z : ℝ)|) := by
      have hnat : Summable (fun k : ℕ ↦ p ^ |(k : ℝ)|) :=
        (summable_geometric_of_lt_one hp.1.le hp.2).congr fun k ↦ by
          rw [abs_of_nonneg (Nat.cast_nonneg k), Real.rpow_natCast]
      exact Summable.of_nat_of_neg (by simpa using hnat) (by simpa [Int.cast_neg,
        abs_neg] using hnat)
    rw [tsum_int_of_even hsumm fun z ↦ by simp [Int.cast_neg, abs_neg], Int.cast_zero, abs_zero,
      Real.rpow_zero]
    have ht : (∑' k : ℕ, p ^ |(((k : ℤ) + 1 : ℤ) : ℝ)|) = p / (1 - p) := by
      rw [← hpos.tsum_eq]; refine tsum_congr fun k ↦ ?_
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one, abs_of_nonneg (by positivity),
        ← Real.rpow_natCast]; push_cast; rfl
    rw [ht]; have : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'; field_simp; ring
  have hexact : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (∑' x : ℤ, ∑' y : ℤ, ∑' z : ℤ, dfsScalarField3D p (x : ℝ) (y : ℝ) (z : ℝ)) =
        c1Raw3DExact p ∧
      c1Raw3DExact p = c1Raw2D p * ((1 + p) / (1 - p)) ∧
      rangeNormalize ((n : ℝ) ^ 3) (c1Raw3DExact p) = c1Hat3DExact n p := by
    intro p hp
    have hp0 : 0 < p := hp.1
    have hcf : c1Raw3DExact p = c1Raw2D p * ((1 + p) / (1 - p)) := by
      simp only [c1Raw3DExact_eq_div, c1Raw2D_eq_div]
      have h1 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
      have h2 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.2.ne
      have h3 : p ^ 2 + 1 ≠ 0 := by positivity
      have h4 : p ^ 2 + p + 1 ≠ 0 := by positivity
      field_simp; ring
    have hts : (∑' x : ℤ, ∑' y : ℤ, ∑' z : ℤ, dfsScalarField3D p (x : ℝ) (y : ℝ) (z : ℝ)) =
        c1Raw3DExact p := by
      simp_rw [dfsScalarField3D_factor_and_symmetries.1 p hp.1, tsum_mul_left, h1d_tsum p hp,
        tsum_mul_right, (tsum_dfsScalarField2D hp.1 hp.2).2, hcf]
    have hnum_pos : 0 < p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1 := by
      have : p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1 =
          (1 - p) + p ^ 2 * (1 + 2 * p + p ^ 2 * (1 - p) + p ^ 4) := by ring
      rw [this]; have := sub_pos.mpr hp.2; have := hp.1; positivity
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hp0 : 0 < p := hp.1
    have hrn : rangeNormalize ((n : ℝ) ^ 3) (c1Raw3DExact p) = c1Hat3DExact n p := by
      simp only [rangeNormalize_eq_mul_div, c1Raw3DExact_eq_div, c1Hat3DExact_eq_div]
      have hd1 : (1 - p) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1) > 0 := by positivity
      have hn1 : (1 + p) * (p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1) > 0 := by
        positivity
      field_simp; ring
    exact ⟨hts, hcf, hrn⟩
  have hlim_ratio : Tendsto (fun p : ℝ ↦ c1Raw3DExact p / c0Raw3D p) (𝓝[<] 1) (𝓝 1) := by
    have h2 := tendsto_c1Raw2D_div_c0Raw2D_nhdsLT
    have h1p : Tendsto (fun p : ℝ ↦ ((1 + p) / 2) * (Real.log p / (p - 1))) (𝓝[<] 1) (𝓝 1) := by
      have hc : Tendsto (fun p : ℝ ↦ (1 + p) / 2) (𝓝[<] 1) (𝓝 1) := by
        have h : ContinuousAt (fun p : ℝ ↦ (1 + p) / 2) 1 := by fun_prop
        convert h.tendsto.mono_left nhdsWithin_le_nhds; norm_num
      simpa using hc.mul tendsto_log_div_sub_one_nhdsLT
    have hprod := h2.mul h1p; rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with p hp
    rw [(hexact p hp).2.1]
    simp only [c0Raw2D_eq_div, c0Raw3D_eq_div]
    have hln : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
    have h1 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
    have h2' : p - 1 ≠ 0 := sub_ne_zero.mpr hp.2.ne
    field_simp; ring
  have hne_half : (∑' x : ℤ, ∑' y : ℤ, ∑' z : ℤ,
      dfsScalarField3D (1 / 2) (x : ℝ) (y : ℝ) (z : ℝ)) ≠ c1Raw3DPaper (1 / 2) := by
    rw [(hexact (1 / 2) (by constructor <;> norm_num)).1]
    simp only [c1Raw3DExact_eq_div, c1Raw3DPaper_eq_div]
    norm_num
  have hseven : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      32 * (∑' m : ℕ, ∑ y ∈ Icc 1 (m + 1), ∑ z ∈ Icc 1 (m + 1), p ^ (3 * (m + 2) + y + z)) +
        16 * (∑' k : ℕ, ∑ y ∈ Icc 1 k, p ^ (4 * (k + 1) + y)) +
        24 * (∑' k : ℕ, ∑ z ∈ Icc 1 k, p ^ (3 * (k + 1) + z)) +
        16 * (∑' k : ℕ, ∑ z ∈ Icc 1 k, p ^ (4 * (k + 1) + z)) +
        6 * (∑' k : ℕ, p ^ (3 * (k + 1))) +
        12 * (∑' k : ℕ, p ^ (4 * (k + 1))) +
        8 * (∑' k : ℕ, p ^ (5 * (k + 1))) + 1 = c1Raw3DPaper p ∧
      rangeNormalize ((n : ℝ) ^ 3) (c1Raw3DPaper p) = c1Hat3DPaper n p := by
    intro p hp
    have hp0 := hp.1; have hp1 := hp.2
    have hgeom_c : ∀ c : ℕ, 1 ≤ c →
        (∑' k : ℕ, p ^ (c * (k + 1))) = p ^ c / (1 - p ^ c) := by
      intro c hc
      have hpc : p ^ c < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
      have hs := (hasSum_geometric_of_lt_one (by positivity) hpc).mul_left (p ^ c)
      exact ((by simpa [div_eq_mul_inv] using hs : HasSum _ _).congr_fun fun k ↦ by
        rw [← pow_mul, ← pow_add]; congr 1; ring).tsum_eq
    have hsum_Icc : ∀ r : ℕ, ∑ y ∈ Icc 1 r, p ^ y = p * (1 - p ^ r) / (1 - p) := by
      intro r
      have hb : ∑ y ∈ Icc 1 r, p ^ y = p * ∑ j ∈ range r, p ^ j := by
        rw [mul_sum]
        refine sum_bij (fun y _ ↦ y - 1)
          (fun y hy ↦ mem_range.mpr (by have := mem_Icc.mp hy; omega))
          (fun a ha b hb h ↦ by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
          (fun j hj ↦ ⟨j + 1, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩)
          fun y hy ↦ by
            have := (mem_Icc.mp hy).1
            rw [mul_comm, ← pow_succ]; congr 1; omega
      rw [hb, geom_sum_eq hp1.ne r]
      have : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
      have : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne
      field_simp; ring
    have h2d_c : ∀ c : ℕ, 1 ≤ c →
        (∑' k : ℕ, ∑ y ∈ Icc 1 k, p ^ (c * (k + 1) + y)) =
          (p ^ (c + 1) / (1 - p ^ c) - p ^ (c + 1) / (1 - p ^ (c + 1))) / (1 - p) := by
      intro c hc
      have hpc : p ^ c < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
      have hpc1 : p ^ (c + 1) < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
      have hs1 : HasSum (fun k : ℕ ↦ p ^ (c * (k + 1) + 1)) (p ^ (c + 1) / (1 - p ^ c)) := by
        have hg := (hasSum_geometric_of_lt_one (by positivity) hpc).mul_left (p ^ (c + 1))
        exact (by simpa [div_eq_mul_inv] using hg : HasSum _ _).congr_fun fun k ↦ by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      have hs2 : HasSum (fun k : ℕ ↦ p ^ ((c + 1) * (k + 1) - c + c))
          (p ^ (c + 1) / (1 - p ^ (c + 1))) := by
        have hg := (hasSum_geometric_of_lt_one (by positivity) hpc1).mul_left (p ^ (c + 1))
        exact (by simpa [div_eq_mul_inv] using hg : HasSum _ _).congr_fun fun k ↦ by
          rw [Nat.sub_add_cancel (by nlinarith), ← pow_mul, ← pow_add]; congr 1; ring
      refine ((hs1.sub hs2).div_const (1 - p)).congr_fun (fun k ↦ ?_) |>.tsum_eq
      simp_rw [pow_add (a := p) (c * (k + 1)), ← mul_sum, hsum_Icc k,
        Nat.sub_add_cancel (by nlinarith : c ≤ (c + 1) * (k + 1))]
      rw [← mul_div_assoc]; congr 1
      have ha1 : p ^ (c * (k + 1)) * (p * (1 - p ^ k)) =
          p ^ (c * (k + 1)) * p ^ 1 - p ^ (c * (k + 1) + 1 + k) := by
        rw [pow_one, ← mul_assoc, mul_sub, mul_one, ← pow_succ, ← pow_add]
      rw [ha1, show c * (k + 1) + 1 + k = (c + 1) * (k + 1) by ring]
    have h3d : (∑' m : ℕ, ∑ y ∈ Icc 1 (m + 1), ∑ z ∈ Icc 1 (m + 1), p ^ (3 * (m + 2) + y + z)) =
        (p ^ 8 / (1 - p ^ 3) - 2 * (p ^ 9 / (1 - p ^ 4)) + p ^ 10 / (1 - p ^ 5)) / (1 - p) ^ 2 := by
      have hp3 : p ^ 3 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
      have hp4 : p ^ 4 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
      have hp5 : p ^ 5 < 1 := pow_lt_one₀ hp0.le hp1 (by norm_num)
      have hs3 : HasSum (fun m : ℕ ↦ p ^ (3 * m + 8)) (p ^ 8 / (1 - p ^ 3)) := by
        have hg := (hasSum_geometric_of_lt_one (by positivity) hp3).mul_left (p ^ 8)
        exact (by simpa [div_eq_mul_inv] using hg : HasSum _ _).congr_fun fun m ↦ by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      have hs4 : HasSum (fun m : ℕ ↦ p ^ (4 * m + 9)) (p ^ 9 / (1 - p ^ 4)) := by
        have hg := (hasSum_geometric_of_lt_one (by positivity) hp4).mul_left (p ^ 9)
        exact (by simpa [div_eq_mul_inv] using hg : HasSum _ _).congr_fun fun m ↦ by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      have hs5 : HasSum (fun m : ℕ ↦ p ^ (5 * m + 10)) (p ^ 10 / (1 - p ^ 5)) := by
        have hg := (hasSum_geometric_of_lt_one (by positivity) hp5).mul_left (p ^ 10)
        exact (by simpa [div_eq_mul_inv] using hg : HasSum _ _).congr_fun fun m ↦ by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      refine (((hs3.sub (hs4.mul_left 2)).add hs5).div_const ((1 -
        p) ^ 2)).congr_fun (fun m ↦ ?_) |>.tsum_eq
      have hfac : ∑ y ∈ Icc 1 (m + 1), ∑ z ∈ Icc 1 (m + 1), p ^ (3 * (m + 2) + y + z) =
          p ^ (3 * (m + 2)) * (∑ y ∈ Icc 1 (m + 1), p ^ y) ^ 2 := by
        calc _ = ∑ y ∈ Icc 1 (m + 1), p ^ (3 * (m + 2)) * p ^ y * (∑ z ∈ Icc 1 (m + 1), p ^ z) :=
              sum_congr rfl fun y _ ↦ by simp_rw [pow_add, ← mul_sum]
          _ = p ^ (3 * (m + 2)) * (∑ y ∈ Icc 1 (m + 1), p ^ y) * (∑ z ∈ Icc 1 (m + 1), p ^ z) := by
              rw [← sum_mul]; simp_rw [← mul_sum]
          _ = _ := by ring
      rw [hfac, hsum_Icc (m + 1), div_pow, ← mul_div_assoc]; congr 1
      have h1 : p ^ (3 * m + 8) = p ^ (3 * (m + 2)) * p ^ 2 := by
        rw [← pow_add, show 3 * (m + 2) + 2 = 3 * m + 8 by omega]
      have h2 : p ^ (4 * m + 9) = p ^ (3 * (m + 2)) * p ^ 2 * p ^ (m + 1) := by
        rw [← pow_add, ← pow_add, show 3 * (m + 2) + 2 + (m + 1) = 4 * m + 9 by omega]
      have h3 : p ^ (5 * m + 10) = p ^ (3 * (m + 2)) * p ^ 2 * (p ^ (m + 1)) ^ 2 := by
        rw [← pow_mul, ← pow_add, ← pow_add,
          show 3 * (m + 2) + 2 + (m + 1) * 2 = 5 * m + 10 by omega]
      rw [h1, h2, h3]; ring
    refine ⟨?_, ?_⟩
    · rw [h3d, h2d_c 4 (by omega), h2d_c 3 (by omega), hgeom_c 3 (by omega),
        hgeom_c 4 (by omega), hgeom_c 5 (by omega), c1Raw3DPaper_eq_div]
      have f1 : 1 - p = -(p - 1) := by ring
      have f3 : 1 - p ^ 3 = -(p - 1) * (p ^ 2 + p + 1) := by ring
      have f4 : 1 - p ^ 4 = -(p - 1) * (p + 1) * (p ^ 2 + 1) := by ring
      have f5 : 1 - p ^ 5 = -(p - 1) * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) := by ring
      have n1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne
      have n2 : p + 1 ≠ 0 := by linarith
      have n3 : p ^ 2 + 1 ≠ 0 := by positivity
      have n4 : p ^ 2 + p + 1 ≠ 0 := by positivity
      have n5 : p ^ 4 + p ^ 3 + p ^ 2 + p + 1 ≠ 0 := by positivity
      simp only [show (3 : ℕ) + 1 = 4 from rfl, show (4 : ℕ) + 1 = 5 from rfl, f1, f3, f4, f5]
      field_simp; ring
    · simp only [rangeNormalize_eq_mul_div, c1Raw3DPaper_eq_div, c1Hat3DPaper_eq_div]
      set num := p ^ 11 - p ^ 10 + p ^ 9 + 12 * p ^ 8 + 7 * p ^ 7 + 7 * p ^ 4 +
        4 * p ^ 3 + p ^ 2 - p + 1
      have hnum : 0 < num := by
        have : num = (1 - p) + p ^ 2 + 4 * p ^ 3 + 7 * p ^ 4 + 7 * p ^ 7 + 12 * p ^ 8 +
            p ^ 9 * (1 - p) + p ^ 11 := by simp only [num]; ring
        rw [this]; have := sub_pos.mpr hp1; positivity
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      have hden1 : (p - 1) ^ 3 = -(1 - p) ^ 3 := by ring
      have hd : 0 < (1 - p) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1) *
          (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) := by positivity
      rw [hden1]
      have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
      have hd_ne : (-(1 - p) ^ 3) * (p ^ 2 + 1) * (p ^ 2 + p + 1) *
          (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) ≠ 0 := by
        have : (-(1 - p) ^ 3) * (p ^ 2 + 1) * (p ^ 2 + p + 1) *
            (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) =
          -((1 - p) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1) *
            (p ^ 4 + p ^ 3 + p ^ 2 + p + 1)) := by ring
        rw [this]; linarith
      field_simp; ring
  exact ⟨hexact, hlim_ratio, hne_half, hseven⟩

/-- Tight `artanh` Taylor enclosure on `Real.log ((1 - s) / (1 + s))` for `0 ≤ s < 1`:
`-2 * (s + s^3 / 3 + s^5 / 5 + s^7 / (7 * (1 - s^2))) ≤ log((1 - s)/(1 + s)) ≤
-2 * (s + s^3 / 3 + s^5 / 5 + s^7 / 7)`. -/
private lemma log_artanh_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    -2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / (7 * (1 - s ^ 2))) ≤
        Real.log ((1 - s) / (1 + s)) ∧
      Real.log ((1 - s) / (1 + s)) ≤ -2 * (s + s ^ 3 / 3 + s ^ 5 / 5 + s ^ 7 / 7) := by
  have hs2 : s ^ 2 < 1 := by nlinarith
  have hd_log : ∀ t ∈ Set.Icc (0 : ℝ) s,
      HasDerivAt (fun x : ℝ ↦ -Real.log ((1 - x) / (1 + x))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have ht2 : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).log ht1.ne'
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log ht2.ne'
    have hsub := (h1.sub h2).neg
    have hcongr : (fun x : ℝ ↦ -(Real.log (1 - x) - Real.log (1 + x))) =ᶠ[𝓝 t]
        (fun x : ℝ ↦ -Real.log ((1 - x) / (1 + x))) := by
      filter_upwards [Iio_mem_nhds (by linarith [ht.2] : t < 1),
        Ioi_mem_nhds (by linarith [ht.1] : -1 < t)] with x hx1 hx2
      rw [Set.mem_Iio] at hx1; rw [Set.mem_Ioi] at hx2
      rw [Real.log_div (by linarith) (by linarith)]
    convert hsub.congr_of_eventuallyEq hcongr.symm using 1
    have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [this]; field_simp; ring
  have hd_lo : ∀ t ∈ Set.Icc (0 : ℝ) s,
      HasDerivAt (fun x ↦ -Real.log ((1 - x) / (1 + x)) -
          2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7))
        (2 * t ^ 8 / (1 - t ^ 2)) t := by
    intro t ht
    have hp : HasDerivAt (fun x : ℝ ↦ 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6)) t := by
      have h1 := hasDerivAt_id' t
      have h3 := (hasDerivAt_pow 3 t).div_const 3
      have h5 := (hasDerivAt_pow 5 t).div_const 5
      have h7 := (hasDerivAt_pow 7 t).div_const 7
      convert (((h1.add h3).add h5).add h7).const_mul 2 using 1; ring
    convert (hd_log t ht).sub hp using 1
    have : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp; ring
  have hd_hi : ∀ t ∈ Set.Icc (0 : ℝ) s,
      HasDerivAt (fun x ↦ 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - s ^ 2))) -
          (-Real.log ((1 - x) / (1 + x))))
        (2 * t ^ 6 * (s ^ 2 - t ^ 2) / ((1 - s ^ 2) * (1 - t ^ 2))) t := by
    intro t ht
    have hp : HasDerivAt
        (fun x : ℝ ↦ 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - s ^ 2))))
        (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / (1 - s ^ 2))) t := by
      have h1 := hasDerivAt_id' t
      have h3 := (hasDerivAt_pow 3 t).div_const 3
      have h5 := (hasDerivAt_pow 5 t).div_const 5
      have h7 := (hasDerivAt_pow 7 t).div_const (7 * (1 - s ^ 2))
      convert (((h1.add h3).add h5).add h7).const_mul 2 using 1
      have : 1 - s ^ 2 ≠ 0 := by linarith
      field_simp; ring
    convert hp.sub (hd_log t ht) using 1
    have : 1 - s ^ 2 ≠ 0 := by linarith
    have : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp; ring
  have hm1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
    (fun t ht ↦ (hd_lo t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd_lo t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity)
    (Set.left_mem_Icc.mpr hs0) (Set.right_mem_Icc.mpr hs0) hs0
  have hm2 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 s)
    (fun t ht ↦ (hd_hi t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd_hi t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have : 0 ≤ s ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have : 0 < 1 - s ^ 2 := by linarith
      positivity)
    (Set.left_mem_Icc.mpr hs0) (Set.right_mem_Icc.mpr hs0) hs0
  have hz1 : -Real.log ((1 - 0) / (1 + 0)) -
      2 * ((0 : ℝ) + 0 ^ 3 / 3 + 0 ^ 5 / 5 + 0 ^ 7 / 7) = 0 := by norm_num
  have hz2 : 2 * ((0 : ℝ) + 0 ^ 3 / 3 + 0 ^ 5 / 5 + 0 ^ 7 / (7 * (1 - s ^ 2))) -
      (-Real.log ((1 - 0) / (1 + 0))) = 0 := by norm_num
  dsimp only at hm1 hm2
  exact ⟨by linarith, by linarith⟩

/-- **3D Large-`n` Fixed-Occupancy Limits and Intersection Root Enclosures**
(`main.tex:3727–3751`): at fixed `p ∈ (0, 1)`, `c0Hat3D n p → c0Raw3D p`,
`c1Hat3DPaper n p → c1Raw3DPaper p`, `c1Hat3DExact n p → c1Raw3DExact p`, and
`modelCluster (n^3) (p n^3) → 1 / (1 - p)`; moreover, the limiting equations have real roots
`p₁ ∈ (0.426, 0.428)` and `p₂ ∈ (1.363, 1.365)` solving `c0Raw3D p = c1Raw3DPaper p`,
`p₃ ∈ (0.393, 0.395)` solving `c0Raw3D p = 1 / (1 - p)`, and `p₄ ∈ (0.355143, 0.355145)` solving
`c1Raw3DPaper p = 1 / (1 - p)`. -/
theorem estimator_limits_and_intersections_3D :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦ c0Hat3D n p) atTop (𝓝 (c0Raw3D p)) ∧
      Tendsto (fun n : ℕ ↦ c1Hat3DPaper n p) atTop (𝓝 (c1Raw3DPaper p)) ∧
      Tendsto (fun n : ℕ ↦ c1Hat3DExact n p) atTop (𝓝 (c1Raw3DExact p)) ∧
      Tendsto (fun n : ℕ ↦ modelCluster (n ^ 3) (p * (n : ℝ) ^ 3)) atTop (𝓝 (1 / (1 - p)))) ∧
    (∃ p₁ ∈ Set.Ioo (0.426 : ℝ) 0.428, c0Raw3D p₁ = c1Raw3DPaper p₁) ∧
    (∃ p₂ ∈ Set.Ioo (1.363 : ℝ) 1.365, c0Raw3D p₂ = c1Raw3DPaper p₂) ∧
    (∃ p₃ ∈ Set.Ioo (0.393 : ℝ) 0.395, c0Raw3D p₃ = 1 / (1 - p₃)) ∧
    (∃ p₄ ∈ Set.Ioo (0.355143 : ℝ) 0.355145, c1Raw3DPaper p₄ = 1 / (1 - p₄)) := by
  have hn3_inv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hlog_p : ∀ p : ℝ, 0 < p → p < 1 →
      -2 * (((1 - p) / (1 + p)) + ((1 - p) / (1 + p)) ^ 3 / 3 +
          ((1 - p) / (1 + p)) ^ 5 / 5 +
          ((1 - p) / (1 + p)) ^ 7 / (7 * (1 - ((1 - p) / (1 + p)) ^ 2))) ≤ Real.log p ∧
        Real.log p ≤ -2 * (((1 - p) / (1 + p)) + ((1 - p) / (1 + p)) ^ 3 / 3 +
          ((1 - p) / (1 + p)) ^ 5 / 5 + ((1 - p) / (1 + p)) ^ 7 / 7) := by
    intro p hp0 hp1
    set s := (1 - p) / (1 + p)
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have heq : (1 - s) / (1 + s) = p := by simp only [s]; field_simp; ring
    simpa only [heq] using log_artanh_bounds hs0 hs1
  have hcube_mono : ∀ a b : ℝ, a ≤ b → a ^ 3 ≤ b ^ 3 :=
    fun _ _ h ↦ (Odd.strictMono_pow (n := 3) (by decide)).monotone h
  have hc1_cont : ∀ a b : ℝ, (a < b ∧ (b < 1 ∨ 1 < a) ∧ 0 < a) →
      ContinuousOn c1Raw3DPaper (Set.Icc a b) := by
    rintro a b ⟨_, h1, ha0⟩
    rw [show c1Raw3DPaper = _ from funext c1Raw3DPaper_eq_div]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_
    have hp0 : 0 < p := lt_of_lt_of_le ha0 hp.1
    have hp1 : p - 1 ≠ 0 := by rcases h1 with h | h <;> linarith [hp.1, hp.2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hp1) (by positivity))
      (by positivity)) (by positivity)
  have hc0_cont : ∀ a b : ℝ, (a < b ∧ (b < 1 ∨ 1 < a) ∧ 0 < a) →
      ContinuousOn c0Raw3D (Set.Icc a b) := by
    rintro a b ⟨_, h1, ha0⟩
    rw [show c0Raw3D = _ from funext c0Raw3D_eq_div]
    refine continuousOn_const.div (continuousOn_const.mul
      ((Real.continuousOn_log.mono fun p (hp : p ∈ Set.Icc a b) ↦
        (lt_of_lt_of_le ha0 hp.1).ne').pow 3)) fun p hp ↦ ?_
    have hp0 : 0 < p := lt_of_lt_of_le ha0 hp.1
    have hne1 : p ≠ 1 := by rcases h1 with h | h <;> linarith [hp.1, hp.2]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (Real.log_ne_zero_of_pos_of_ne_one hp0 hne1))
  refine ⟨fun p hp ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hlog : Real.log p ≠ 0 := (Real.log_neg hp.1 hp.2).ne
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hp0 := hp.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hd : Tendsto (fun n : ℕ ↦ 4 * (1 / (n : ℝ) ^ 3) - 3 * Real.log p ^ 3)
          atTop (𝓝 (-3 * Real.log p ^ 3)) := by
        simpa [neg_mul] using (hn3_inv.const_mul 4).sub
          (tendsto_const_nhds (x := 3 * Real.log p ^ 3))
      have h := (tendsto_const_nhds (x := (4 : ℝ))).div hd (by simp [hlog])
      have hc : 4 / (-3 * Real.log p ^ 3) = c0Raw3D p := by simp only [c0Raw3D_eq_div]; ring
      rw [hc] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
      simp only [Pi.div_apply, c0Hat3D_eq_div]; field_simp
    · set num := p ^ 11 - p ^ 10 + p ^ 9 + 12 * p ^ 8 + 7 * p ^ 7 + 7 * p ^ 4 +
        4 * p ^ 3 + p ^ 2 - p + 1
      set den := (1 - p) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1) *
        (p ^ 4 + p ^ 3 + p ^ 2 + p + 1)
      have hden : 0 < den := by simp only [den]; positivity
      have hd : Tendsto (fun n : ℕ ↦ den + num * (1 / (n : ℝ) ^ 3)) atTop (𝓝 den) := by
        simpa using (tendsto_const_nhds (x := den)).add (hn3_inv.const_mul num)
      have h := (tendsto_const_nhds (x := num)).div hd hden.ne'
      have hc : num / den = c1Raw3DPaper p := by
        have hd_ne : den ≠ 0 := hden.ne'
        have hp_ne : (p - 1) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1) *
            (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) ≠ 0 := by
          have : (p - 1) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1) *
              (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) = -den := by simp only [den]; ring
          rw [this]; linarith
        simp only [c1Raw3DPaper_eq_div, num]
        rw [div_eq_div_iff hd_ne hp_ne]; simp only [den]; ring
      rw [hc] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
      simp only [Pi.div_apply, c1Hat3DPaper_eq_div, num, den]; field_simp
    · set num := (1 + p) * (p * (p ^ 5 - p ^ 4 + p ^ 3 + 2 * p ^ 2 + p - 1) + 1)
      set den := (1 - p) ^ 3 * (p ^ 2 + 1) * (p ^ 2 + p + 1)
      have hden : 0 < den := by simp only [den]; positivity
      have hd : Tendsto (fun n : ℕ ↦ den + num * (1 / (n : ℝ) ^ 3)) atTop (𝓝 den) := by
        simpa using (tendsto_const_nhds (x := den)).add (hn3_inv.const_mul num)
      have h := (tendsto_const_nhds (x := num)).div hd hden.ne'
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
      simp only [Pi.div_apply, c1Hat3DExact_eq_div, num, den]; field_simp
    · have hd : Tendsto (fun n : ℕ ↦ (1 - p) + 1 / (n : ℝ) ^ 3) atTop (𝓝 (1 - p)) := by
        simpa using (tendsto_const_nhds (x := 1 - p)).add hn3_inv
      have h := hd.inv₀ h1p.ne'; rw [← one_div] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
      simp only [modelCluster_eq_div, Nat.cast_pow]; field_simp
  · -- Root 1: `p₁ ∈ (0.426, 0.428)` with `c0Raw3D p₁ = c1Raw3DPaper p₁`
    have h426 : c0Raw3D 0.426 < c1Raw3DPaper 0.426 := by
      have hl := (hlog_p 0.426 (by norm_num) (by norm_num)).2
      have hl_ub : Real.log 0.426 ≤ -0.8532 := hl.trans (by norm_num)
      have hc3 : Real.log 0.426 ^ 3 ≤ (-0.8532 : ℝ) ^ 3 := hcube_mono _ _ hl_ub
      have hneg : 0 < -3 * Real.log 0.426 ^ 3 := by nlinarith
      have hc0_ub : c0Raw3D 0.426 ≤ -4 / (3 * (-0.8532 : ℝ) ^ 3) := by
        simp only [c0Raw3D_eq_div, show -4 / (3 * Real.log 0.426 ^ 3) =
          4 / (-3 * Real.log 0.426 ^ 3) by ring,
          show -4 / (3 * (-0.8532 : ℝ) ^ 3) = 4 / (-3 * (-0.8532 : ℝ) ^ 3) by ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      refine lt_of_le_of_lt hc0_ub ?_
      simp only [c1Raw3DPaper_eq_div]; norm_num
    have h428 : c1Raw3DPaper 0.428 < c0Raw3D 0.428 := by
      have hl := (hlog_p 0.428 (by norm_num) (by norm_num)).1
      have hl_lb : (-0.8487 : ℝ) ≤ Real.log 0.428 := le_trans (by norm_num) hl
      have hl_neg : Real.log 0.428 < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hc3 : (-0.8487 : ℝ) ^ 3 ≤ Real.log 0.428 ^ 3 := hcube_mono _ _ hl_lb
      have hpos : 0 < -3 * Real.log 0.428 ^ 3 := by
        have : Real.log 0.428 ^ 3 < 0 := Odd.pow_neg (by decide) hl_neg; linarith
      have hc0_lb : -4 / (3 * (-0.8487 : ℝ) ^ 3) ≤ c0Raw3D 0.428 := by
        simp only [c0Raw3D_eq_div, show -4 / (3 * Real.log 0.428 ^ 3) =
          4 / (-3 * Real.log 0.428 ^ 3) by ring,
          show -4 / (3 * (-0.8487 : ℝ) ^ 3) = 4 / (-3 * (-0.8487 : ℝ) ^ 3) by ring]
        exact div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
      refine lt_of_lt_of_le ?_ hc0_lb
      simp only [c1Raw3DPaper_eq_div]; norm_num
    have hcont : ContinuousOn (fun p ↦ c0Raw3D p - c1Raw3DPaper p) (Set.Icc 0.426 0.428) :=
      (hc0_cont _ _ ⟨by norm_num, Or.inl (by norm_num), by norm_num⟩).sub
        (hc1_cont _ _ ⟨by norm_num, Or.inl (by norm_num), by norm_num⟩)
    obtain ⟨p₁, hp₁, h0⟩ := intermediate_value_Icc (by norm_num : (0.426 : ℝ) ≤ 0.428) hcont
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
    refine ⟨p₁, ⟨lt_of_le_of_ne hp₁.1 fun h ↦ by rw [← h] at h0; linarith,
      lt_of_le_of_ne hp₁.2 fun h ↦ by rw [h] at h0; linarith⟩, sub_eq_zero.mp h0⟩
  · -- Root 2: `p₂ ∈ (1.363, 1.365)` with `c0Raw3D p₂ = c1Raw3DPaper p₂`
    have hlog_gt1 : ∀ p : ℝ, 1 < p →
        2 * (((p - 1) / (p + 1)) + ((p - 1) / (p + 1)) ^ 3 / 3 +
            ((p - 1) / (p + 1)) ^ 5 / 5 + ((p - 1) / (p + 1)) ^ 7 / 7) ≤ Real.log p ∧
          Real.log p ≤ 2 * (((p - 1) / (p + 1)) + ((p - 1) / (p + 1)) ^ 3 / 3 +
            ((p - 1) / (p + 1)) ^ 5 / 5 +
            ((p - 1) / (p + 1)) ^ 7 / (7 * (1 - ((p - 1) / (p + 1)) ^ 2))) := by
      intro p hp1
      have hb := hlog_p p⁻¹ (by positivity) (inv_lt_one_of_one_lt₀ hp1)
      have hs_eq : (1 - p⁻¹) / (1 + p⁻¹) = (p - 1) / (p + 1) := by
        have : p ≠ 0 := by linarith
        field_simp
      rw [hs_eq, Real.log_inv] at hb
      exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    have h1363 : c0Raw3D 1.363 < c1Raw3DPaper 1.363 := by
      have hl := (hlog_gt1 1.363 (by norm_num)).2
      have hl_ub : Real.log 1.363 ≤ 0.3097 := hl.trans (by norm_num)
      have hl_pos : 0 < Real.log 1.363 := Real.log_pos (by norm_num)
      have hc3 : Real.log 1.363 ^ 3 ≤ (0.3097 : ℝ) ^ 3 := hcube_mono _ _ hl_ub
      have hpos : 0 < 3 * Real.log 1.363 ^ 3 := by positivity
      have hc0_ub : c0Raw3D 1.363 ≤ -4 / (3 * (0.3097 : ℝ) ^ 3) := by
        simp only [c0Raw3D_eq_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
      refine lt_of_le_of_lt hc0_ub ?_
      simp only [c1Raw3DPaper_eq_div]; norm_num
    have h1365 : c1Raw3DPaper 1.365 < c0Raw3D 1.365 := by
      have hl := (hlog_gt1 1.365 (by norm_num)).1
      have hl_lb : (0.3111 : ℝ) ≤ Real.log 1.365 := le_trans (by norm_num) hl
      have hc3 : (0.3111 : ℝ) ^ 3 ≤ Real.log 1.365 ^ 3 := hcube_mono _ _ hl_lb
      have hc0_lb : -4 / (3 * (0.3111 : ℝ) ^ 3) ≤ c0Raw3D 1.365 := by
        simp only [c0Raw3D_eq_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      refine lt_of_lt_of_le ?_ hc0_lb
      simp only [c1Raw3DPaper_eq_div]; norm_num
    have hcont : ContinuousOn (fun p ↦ c0Raw3D p - c1Raw3DPaper p) (Set.Icc 1.363 1.365) :=
      (hc0_cont _ _ ⟨by norm_num, Or.inr (by norm_num), by norm_num⟩).sub
        (hc1_cont _ _ ⟨by norm_num, Or.inr (by norm_num), by norm_num⟩)
    obtain ⟨p₂, hp₂, h0⟩ := intermediate_value_Icc (by norm_num : (1.363 : ℝ) ≤ 1.365) hcont
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
    refine ⟨p₂, ⟨lt_of_le_of_ne hp₂.1 fun h ↦ by rw [← h] at h0; linarith,
      lt_of_le_of_ne hp₂.2 fun h ↦ by rw [h] at h0; linarith⟩, sub_eq_zero.mp h0⟩
  · -- Root 3: `p₃ ∈ (0.393, 0.395)` with `c0Raw3D p₃ = 1 / (1 - p₃)`
    have h393 : c0Raw3D 0.393 < 1 / (1 - 0.393) := by
      have hl_ub : Real.log 0.393 ≤ -0.9337 :=
        (hlog_p 0.393 (by norm_num) (by norm_num)).2.trans (by norm_num)
      have hc3 := hcube_mono _ _ hl_ub
      have hc0_ub : c0Raw3D 0.393 ≤ 4 / (-3 * (-0.9337 : ℝ) ^ 3) := by
        rw [c0Raw3D_eq_div, show -4 / (3 * Real.log 0.393 ^ 3) =
          4 / (-3 * Real.log 0.393 ^ 3) by ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      exact lt_of_le_of_lt hc0_ub (by norm_num)
    have h395 : 1 / (1 - 0.395) < c0Raw3D 0.395 := by
      have hl_lb : (-0.9290 : ℝ) ≤ Real.log 0.395 :=
        le_trans (by norm_num) (hlog_p 0.395 (by norm_num) (by norm_num)).1
      have hl_neg : Real.log 0.395 < 0 := Real.log_neg (by norm_num) (by norm_num)
      have hc3 := hcube_mono _ _ hl_lb
      have hpos : 0 < -3 * Real.log 0.395 ^ 3 := by
        have := Odd.pow_neg (n := 3) (by decide) hl_neg; linarith
      have hc0_lb : 4 / (-3 * (-0.9290 : ℝ) ^ 3) ≤ c0Raw3D 0.395 := by
        rw [c0Raw3D_eq_div, show -4 / (3 * Real.log 0.395 ^ 3) =
          4 / (-3 * Real.log 0.395 ^ 3) by ring]
        exact div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
      exact lt_of_lt_of_le (by norm_num) hc0_lb
    have hcont : ContinuousOn (fun p ↦ c0Raw3D p - 1 / (1 - p)) (Set.Icc 0.393 0.395) :=
      (hc0_cont _ _ ⟨by norm_num, Or.inl (by norm_num), by norm_num⟩).sub
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun p hp ↦ by
          have h2 : p ≤ 0.395 := hp.2; linarith)
    obtain ⟨p₃, hp₃, h0⟩ := intermediate_value_Icc (by norm_num : (0.393 : ℝ) ≤ 0.395) hcont
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
    refine ⟨p₃, ⟨lt_of_le_of_ne hp₃.1 fun h ↦ by rw [← h] at h0; linarith,
      lt_of_le_of_ne hp₃.2 fun h ↦ by rw [h] at h0; linarith⟩, sub_eq_zero.mp h0⟩
  · -- Root 4: `p₄ ∈ (0.355143, 0.355145)` with `c1Raw3DPaper p₄ = 1 / (1 - p₄)`
    have hlo : c1Raw3DPaper 0.355143 < 1 / (1 - 0.355143) := by
      simp only [c1Raw3DPaper_eq_div]; norm_num
    have hhi : 1 / (1 - 0.355145) < c1Raw3DPaper 0.355145 := by
      simp only [c1Raw3DPaper_eq_div]; norm_num
    have hcont : ContinuousOn (fun p ↦ c1Raw3DPaper p - 1 / (1 - p))
        (Set.Icc 0.355143 0.355145) :=
      (hc1_cont _ _ ⟨by norm_num, Or.inl (by norm_num), by norm_num⟩).sub
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun p hp ↦ by
          have h2 : p ≤ 0.355145 := hp.2; linarith)
    obtain ⟨p₄, hp₄, h0⟩ := intermediate_value_Icc (by norm_num : (0.355143 : ℝ) ≤ 0.355145) hcont
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
    refine ⟨p₄, ⟨lt_of_le_of_ne hp₄.1 fun h ↦ by rw [← h] at h0; linarith,
      lt_of_le_of_ne hp₄.2 fun h ↦ by rw [h] at h0; linarith⟩, sub_eq_zero.mp h0⟩

/-! ### §6.2 3D Worst-Case Time Complexity (`main.tex:3757–3829`) -/

/-- **3D Worst-Case Continuous and Discrete Time Complexity** (`main.tex:3757–3829`): on an
`n × n × n` system (`M = n^3`), both the continuous integral `∫_0^{n^3 H_{n^3}}` and the discrete
sum `∑_{i=0}^{⌊n^3 H_{n^3}⌋}` have exact closed forms, satisfy
`lim_{n → ∞} T_worst(n) / n^6 = 1 / 2` and `lim_{n → ∞} T_worst(n) / (n^3 H_{n^3})^2 = 0`, and
have asymptotic order `Θ(n^6)`. -/
theorem worstCase_complexity_3D :
    (∀ n ≥ 2, ∀ I : ℝ,
      (∫ t in (0 : ℝ)..I, worstCaseIterCost (n ^ 3) t) = worstCaseClosedInt (n ^ 3) I) ∧
    (∀ n ≥ 2, ∀ L : ℕ,
      worstCaseDiscSum (n ^ 3) L = worstCaseClosedDisc (n ^ 3) (L : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ worstCaseClosedInt (n ^ 3) (fullExpectedIters (n ^ 3)) / (n : ℝ) ^ 6)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦
      worstCaseClosedInt (n ^ 3) (fullExpectedIters (n ^ 3)) / (fullExpectedIters (n ^ 3)) ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ worstCaseClosedDisc (n ^ 3) (fullExpectedIters (n ^ 3)) / (n : ℝ) ^ 6)
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n : ℕ ↦
      worstCaseClosedDisc (n ^ 3) (fullExpectedIters (n ^ 3)) / (fullExpectedIters (n ^ 3)) ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ worstCaseDiscSum (n ^ 3) ⌊fullExpectedIters (n ^ 3)⌋₊ / (n : ℝ) ^ 6)
      atTop (𝓝 (1 / 2)) ∧
    (fun n : ℕ ↦ worstCaseDiscSum (n ^ 3) ⌊fullExpectedIters (n ^ 3)⌋₊) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 6) := by
  have hw := worstCase_couponCollector_limits
  have hcb : Tendsto (fun n : ℕ ↦ n ^ 3) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 3 ≠ 0)
  have hpow6 : ∀ n : ℕ, ((n ^ 3 : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 6 := fun n ↦ by push_cast; ring
  have hsum6 : Tendsto
      (fun n : ℕ ↦ worstCaseDiscSum (n ^ 3) ⌊fullExpectedIters (n ^ 3)⌋₊ / (n : ℝ) ^ 6)
      atTop (𝓝 (1 / 2)) := by
    simpa only [Function.comp_def, hpow6] using hw.2.2.2.2.comp hcb
  have h2le : ∀ n ≥ 2, 2 ≤ n ^ 3 := fun n hn ↦ by
    calc 2 ≤ 2 ^ 3 := by norm_num
      _ ≤ n ^ 3 := _root_.Nat.pow_le_pow_left hn 3
  refine ⟨fun n hn ↦ (worstCase_closed_forms (h2le n hn)).1,
    fun n hn ↦ (worstCase_closed_forms (h2le n hn)).2,
    by simpa only [Function.comp_def, hpow6] using hw.1.comp hcb,
    by simpa only [Function.comp_def] using hw.2.1.comp hcb,
    by simpa only [Function.comp_def, hpow6] using hw.2.2.1.comp hcb,
    by simpa only [Function.comp_def] using hw.2.2.2.1.comp hcb,
    hsum6, Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound 4 ?_⟩
  · filter_upwards [hsum6.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 4 < 1 / 2)
      (by norm_num : (1 : ℝ) / 2 < 1)), eventually_ge_atTop 1] with n hm hn
    have hn6 : 0 < (n : ℝ) ^ 6 := by positivity
    have hle := ((div_lt_one hn6).mp hm.2).le
    have hge := ((lt_div_iff₀ hn6).mp hm.1).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hge),
      abs_of_pos hn6, one_mul]
    exact hle
  · filter_upwards [hsum6.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 4 < 1 / 2)),
      eventually_ge_atTop 1] with n hgt hn
    have hn6 : 0 < (n : ℝ) ^ 6 := by positivity
    have hge := ((lt_div_iff₀ hn6).mp hgt).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn6,
      abs_of_nonneg (le_trans (by positivity) hge)]
    linarith

/-! ### §6.3 3D Average-Case Complexity and Occupancy Ratios (`main.tex:3853–4004`) -/

/-- **3D Estimator Regime Limits, Average-Case Complexity, and Normalized Occupancy Limits**
(`main.tex:3853–4004`):
* When `k_n > 0` and `k_n = o(n^3)`: `modelCluster (n^3) (k_n) → 1`,
  `c0Hat3D n (k_n / n^3) → 0`, `c1Hat3DExact n (k_n / n^3) → 1`, and
  `c1Hat3DPaper n (k_n / n^3) → 1`; while at `p = 1` all four equal `n^3`.
* Insertion probability `1 - E_{n^3}(i_n) / n^3` tends to `1` (`i_n = o(n^3)`), `e^(-ξ)`
  (`i_n = ξ n^3`), and `0` (`i_n = n^3 H_{n^3}`).
* For every horizon `I : ℕ → ℝ` with `I n → ∞` and `I = O(n^3)`, both continuous and discrete
  `T_avg(n) / I(n) → 1`, giving `T_avg(n) = Θ(n^3)` (hence `O(n^3)`) whenever `I = Θ(n^3)`.
* Normalized 3D occupancy ratios satisfy `E(ξ n^3) / E(n^3 H_{n^3}) → 1 - e^(-ξ)` and
  `E(I(n^3, ⌊ξ n^3⌋)) / E(n^3 H_{n^3}) → ξ` (`ξ ∈ (0, 1)`). -/
theorem avgCase_complexity_3D :
    (∀ k : ℕ → ℝ, (∀ᶠ n in atTop, 0 < k n) → k =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) →
      Tendsto (fun n : ℕ ↦ modelCluster (n ^ 3) (k n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ c0Hat3D n (k n / (n : ℝ) ^ 3)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ c1Hat3DExact n (k n / (n : ℝ) ^ 3)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ c1Hat3DPaper n (k n / (n : ℝ) ^ 3)) atTop (𝓝 1)) ∧
    (∀ n ≥ 1, modelCluster (n ^ 3) ((n : ℝ) ^ 3) = (n : ℝ) ^ 3 ∧
      c0Hat3D n 1 = (n : ℝ) ^ 3 ∧ c1Hat3DExact n 1 = (n : ℝ) ^ 3 ∧
      c1Hat3DPaper n 1 = (n : ℝ) ^ 3) ∧
    (∀ ξ : ℝ,
      Tendsto (fun n : ℕ ↦ 1 - expectedElements (n ^ 3) (ξ * (n : ℝ) ^ 3) / (n : ℝ) ^ 3)
        atTop (𝓝 (Real.exp (-ξ)))) ∧
    (∀ I : ℕ → ℝ, Tendsto I atTop atTop → I =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) →
      Tendsto (fun n : ℕ ↦ avgCaseClosedInt (n ^ 3) (I n) / I n) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ avgCaseDiscSum (n ^ 3) ⌊I n⌋₊ / I n) atTop (𝓝 1)) ∧
    (∀ I : ℕ → ℝ, Tendsto I atTop atTop → I =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) →
      (fun n : ℕ ↦ avgCaseDiscSum (n ^ 3) ⌊I n⌋₊) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3)) ∧
    (∀ ξ ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n : ℕ ↦
        expectedElements (n ^ 3) (ξ * (n : ℝ) ^ 3) /
          expectedElements (n ^ 3) (fullExpectedIters (n ^ 3)))
        atTop (𝓝 (1 - Real.exp (-ξ))) ∧
      Tendsto (fun n : ℕ ↦
        expectedElements (n ^ 3) (partialExpectedIters (n ^ 3) ⌊ξ * (n : ℝ) ^ 3⌋₊) /
          expectedElements (n ^ 3) (fullExpectedIters (n ^ 3)))
        atTop (𝓝 ξ)) := by
  have hcb : Tendsto (fun n : ℕ ↦ n ^ 3) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 3 ≠ 0)
  have hn3_inv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hmlog : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * Real.log (1 - 1 / (n : ℝ) ^ 3))
      atTop (𝓝 (-1)) := by
    have harg : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ) ^ 3) atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hn3_inv,
         by filter_upwards [eventually_ge_atTop 1] with n _
            exact Set.mem_Iio.mpr (sub_lt_self 1 (by positivity))⟩
    refine (tendsto_log_div_sub_one_nhdsLT.comp harg).neg.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
    simp only [Function.comp_apply]; field_simp; ring
  have hins_lin : ∀ ξ : ℝ,
      Tendsto (fun n : ℕ ↦ 1 - expectedElements (n ^ 3) (ξ * (n : ℝ) ^ 3) / (n : ℝ) ^ 3)
        atTop (𝓝 (Real.exp (-ξ))) := fun ξ ↦ by
    have hl : Tendsto (fun n : ℕ ↦ ξ * ((n : ℝ) ^ 3 * Real.log (1 - 1 / (n : ℝ) ^ 3)))
        atTop (𝓝 (-ξ)) := by simpa using hmlog.const_mul ξ
    refine (Real.continuous_exp.continuousAt.tendsto.comp hl).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
    have hq : 0 < 1 - 1 / (n : ℝ) ^ 3 := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    simp only [Function.comp_apply, expectedElements_eq_expectedDistinct,
      UniformOccupancy.expectedDistinctCount_eq_mul_one_sub,
      Nat.cast_pow, mul_div_cancel_left₀ _ (by linarith : (n : ℝ) ^ 3 ≠ 0), sub_sub_cancel,
      Real.rpow_def_of_pos hq]
    congr 1; ring
  have hden1 : Tendsto
      (fun n : ℕ ↦ expectedElements (n ^ 3) (fullExpectedIters (n ^ 3)) / (n : ℝ) ^ 3)
      atTop (𝓝 1) := by
    have hm := (UniformOccupancy.tendsto_mul_one_sub_inv_pow_couponCollectorTime.div_atTop
      tendsto_natCast_atTop_atTop).comp hcb
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hm; rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
    simp only [Function.comp_apply, expectedElements_eq_expectedDistinct,
      UniformOccupancy.expectedDistinctCount_eq_mul_one_sub,
      fullExpectedIters_eq_coupon, Nat.cast_pow, mul_div_cancel_left₀ _ hne]
  refine ⟨fun k hk_pos hko ↦ ?_, fun n hn ↦ ?_, hins_lin,
    fun I hI hO ↦ avgCase_linear_horizon_limits hcb hI (by simpa [Nat.cast_pow] using hO),
    fun I hI hT ↦ ?_, fun ξ hξ ↦ ?_⟩
  · set p : ℕ → ℝ := fun n ↦ k n / (n : ℝ) ^ 3
    have hp0 : Tendsto p atTop (𝓝 0) := hko.tendsto_div_nhds_zero
    have hmod : Tendsto (fun n : ℕ ↦ modelCluster (n ^ 3) (k n)) atTop (𝓝 1) := by
      have hd : Tendsto (fun n : ℕ ↦ 1 - p n + 1 / (n : ℝ) ^ 3) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp0).add hn3_inv
      have h1 := hd.inv₀ one_ne_zero; rw [inv_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
      simp only [modelCluster_eq_div, Nat.cast_pow, p]; field_simp
    have hc0 : Tendsto (fun n : ℕ ↦ c0Hat3D n (p n)) atTop (𝓝 0) := by
      have hp_gt : Tendsto p atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨hp0, by filter_upwards [hk_pos, eventually_ge_atTop 1] with n hk hn
                 exact Set.mem_Ioi.mpr (div_pos hk (by positivity))⟩
      have hml3 : Tendsto (fun n : ℕ ↦ -Real.log (p n) ^ 3) atTop atTop :=
        (((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_neg_atBot_atTop).comp
          (Real.tendsto_log_nhdsGT_zero.comp hp_gt)).congr fun n ↦ by
          simp only [Function.comp_apply]; ring
      have hden := (hn3_inv.const_mul 4).add_atTop (hml3.const_mul_atTop (by norm_num : (0 : ℝ) <
        3))
      refine ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop hden).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
      simp only [c0Hat3D_eq_div]; field_simp; ring
    have hc1e : Tendsto (fun n : ℕ ↦ c1Hat3DExact n (p n)) atTop (𝓝 1) := by
      let num (x : ℝ) := (1 + x) * (x * (x ^ 5 - x ^ 4 + x ^ 3 + 2 * x ^ 2 + x - 1) + 1)
      let den (x : ℝ) := (1 - x) ^ 3 * (x ^ 2 + 1) * (x ^ 2 + x + 1)
      have hnum : Tendsto (fun n ↦ num (p n)) atTop (𝓝 1) := by
        have ht := (show Continuous num by unfold num; fun_prop).continuousAt.tendsto.comp hp0
        rwa [show num 0 = 1 by simp [num]] at ht
      have hden : Tendsto (fun n ↦ den (p n)) atTop (𝓝 1) := by
        have ht := (show Continuous den by unfold den; fun_prop).continuousAt.tendsto.comp hp0
        rwa [show den 0 = 1 by simp [den]] at ht
      have hdd : Tendsto (fun n ↦ den (p n) + num (p n) * (1 / (n : ℝ) ^ 3)) atTop (𝓝 1) := by
        simpa using hden.add (hnum.mul hn3_inv)
      have hq := hnum.div hdd one_ne_zero; rw [div_one] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
      simp only [Pi.div_apply, c1Hat3DExact_eq_div, num, den]; field_simp
    have hc1p : Tendsto (fun n : ℕ ↦ c1Hat3DPaper n (p n)) atTop (𝓝 1) := by
      let num (x : ℝ) := x ^ 11 - x ^ 10 + x ^ 9 + 12 * x ^ 8 + 7 * x ^ 7 + 7 * x ^ 4 +
        4 * x ^ 3 + x ^ 2 - x + 1
      let den (x : ℝ) := (1 - x) ^ 3 * (x ^ 2 + 1) * (x ^ 2 + x + 1) *
        (x ^ 4 + x ^ 3 + x ^ 2 + x + 1)
      have hnum : Tendsto (fun n ↦ num (p n)) atTop (𝓝 1) := by
        have ht := (show Continuous num by unfold num; fun_prop).continuousAt.tendsto.comp hp0
        rwa [show num 0 = 1 by simp [num]] at ht
      have hden : Tendsto (fun n ↦ den (p n)) atTop (𝓝 1) := by
        have ht := (show Continuous den by unfold den; fun_prop).continuousAt.tendsto.comp hp0
        rwa [show den 0 = 1 by simp [den]] at ht
      have hdd : Tendsto (fun n ↦ den (p n) + num (p n) * (1 / (n : ℝ) ^ 3)) atTop (𝓝 1) := by
        simpa using hden.add (hnum.mul hn3_inv)
      have hq := hnum.div hdd one_ne_zero; rw [div_one] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
      simp only [Pi.div_apply, c1Hat3DPaper_eq_div, num, den]; field_simp
    exact ⟨hmod, hc0, hc1e, hc1p⟩
  · have : 0 < n := by omega
    refine ⟨by simp [modelCluster_eq_div], by simp [c0Hat3D_eq_div], ?_, ?_⟩
    · simp only [c1Hat3DExact_eq_div]; norm_num
    · simp only [c1Hat3DPaper_eq_div]; norm_num
  · have hlim := (avgCase_linear_horizon_limits hcb hI (by simpa [Nat.cast_pow] using hT.1)).2
    have hTI : (fun n : ℕ ↦ avgCaseDiscSum (n ^ 3) ⌊I n⌋₊) =Θ[atTop] I := by
      refine ⟨Asymptotics.IsBigO.of_bound 2 ?_, Asymptotics.IsBigO.of_bound 2 ?_⟩
      · filter_upwards [hlim.eventually (Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)
          (by norm_num : (1 : ℝ) < 2)), hI.eventually (eventually_gt_atTop 0)] with n hm hi
        have hle := ((div_lt_iff₀ hi).mp hm.2).le
        have hge := ((lt_div_iff₀ hi).mp hm.1).le
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hi,
          abs_of_nonneg (le_trans (by positivity) hge)]; exact hle
      · filter_upwards [hlim.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
          hI.eventually (eventually_gt_atTop 0)] with n hgt hi
        have hge := ((lt_div_iff₀ hi).mp hgt).le
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hi,
          abs_of_nonneg (le_trans (by positivity) hge)]; linarith
    exact hTI.trans hT
  · refine ⟨?_, ?_⟩
    · have hnum := (tendsto_const_nhds (x := (1 : ℝ))).sub (hins_lin ξ)
      have hq := hnum.div hden1 one_ne_zero; rw [div_one] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
      simp only [Pi.div_apply]; field_simp; ring
    · have hp := (UniformOccupancy.tendsto_one_sub_inv_pow_partialCouponCollector_linear
        hξ.1.le hξ.2).comp hcb
      have hnum : Tendsto (fun n : ℕ ↦ 1 - (1 - 1 / ((n ^ 3 : ℕ) : ℝ)) ^
          UniformOccupancy.partialCouponCollectorTime (n ^ 3) ⌊ξ * ((n ^ 3 : ℕ) : ℝ)⌋₊)
          atTop (𝓝 ξ) := by
        simpa only [Function.comp_def, sub_sub_cancel] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub hp
      have hq := hnum.div hden1 one_ne_zero; rw [div_one] at hq
      refine hq.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : (n : ℝ) ^ 3 ≠ 0 := by positivity
      simp only [Pi.div_apply, expectedElements_eq_expectedDistinct,
        UniformOccupancy.expectedDistinctCount_eq_mul_one_sub,
        partialExpectedIters_eq_partial, Nat.cast_pow]
      field_simp

/-! ### Non-Degenerate Joint Witness Exercising Algorithm 1 and Percolation Carriers -/

/-- **Unconditional Non-Degenerate Joint Witness** on a `4 × 4` Moore grid: executes Algorithm 1
through three disjoint insertions `(0, 0)`, `(3, 2)`, `(2, 2)` keeping `percolate = false` (while
the complement retains a left-to-right von Neumann blocking path), then inserts the interior cell
`(1, 1)` to merge two distinct clusters into a spanning diagonal Moore path, setting
`percolate = true` and breaking every von Neumann blocking path, with `algSpaceUnits 4 = 40` and
exact `p(4, 4) = 68`. -/
theorem algorithm1_and_duality_joint_witness :
    let s1 := insertStep 4 (initState 4) (0, 0)
    let s2 := insertStep 4 s1 (3, 2)
    let s3 := insertStep 4 s2 (2, 2)
    let s4 := insertStep 4 s3 (1, 1)
    s3.occupied.card = 3 ∧
      s3.percolate = false ∧
      ¬ percolates 4 4 s3.occupied ∧
      vonNeumannBlocksLR 4 4 (univ \ s3.occupied) ∧
      s4.occupied.card = 4 ∧
      s4.percolate = true ∧
      percolates 4 4 s4.occupied ∧
      ¬ vonNeumannBlocksLR 4 4 (univ \ s4.occupied) ∧
      (∃ u₁ u₂ : {x // x ∈ s3.occupied}, u₁ ≠ u₂ ∧
        (mooreGridGraph 4 4).Adj (1, 1) u₁.1 ∧ (mooreGridGraph 4 4).Adj (1, 1) u₂.1 ∧
        reachesRow 4 4 s3.occupied u₁ 0 ∧ reachesRow 4 4 s3.occupied u₂ 3 ∧
        ¬ ((mooreGridGraph 4 4).induce (s3.occupied : Set _)).Reachable u₁ u₂) ∧
      algSpaceUnits 4 = 40 ∧
      terminalStates2D 4 4 = 68 := by
  dsimp only
  set S3 : Finset (Fin 4 × Fin 4) := {(2, 2), (3, 2), (0, 0)}
  have hs3_occ : (insertStep 4 (insertStep 4 (insertStep 4 (initState 4) (0, 0)) (3, 2))
      (2, 2)).occupied = S3 := by decide
  have hs3_blk : vonNeumannBlocksLR 4 4 (univ \ S3) := by
    have a1 : ((vonNeumannGridGraph 4 4).induce ((univ \ S3 : Finset _) : Set _)).Adj
        ⟨(1, 0), by decide⟩ ⟨(1, 1), by decide⟩ := by decide
    have a2 : ((vonNeumannGridGraph 4 4).induce ((univ \ S3 : Finset _) : Set _)).Adj
        ⟨(1, 1), by decide⟩ ⟨(1, 2), by decide⟩ := by decide
    have a3 : ((vonNeumannGridGraph 4 4).induce ((univ \ S3 : Finset _) : Set _)).Adj
        ⟨(1, 2), by decide⟩ ⟨(1, 3), by decide⟩ := by decide
    exact ⟨_, _, rfl, rfl, a1.reachable.trans (a2.reachable.trans a3.reachable)⟩
  have hs3_nperc : ¬ percolates 4 4 S3 := fun hp ↦
    (percolates_iff_not_vonNeumannBlocksLR (by omega) (by omega) S3).mp hp hs3_blk
  have hs3_flag : (insertStep 4 (insertStep 4 (insertStep 4 (initState 4) (0, 0)) (3, 2))
      (2, 2)).percolate = false := by
    set s2 := insertStep 4 (insertStep 4 (initState 4) (0, 0)) (3, 2)
    have hs2_sub : s2.occupied ⊆ S3 := by decide
    have hs2_np : ¬ percolates 4 4 s2.occupied := fun hp ↦ hs3_nperc (percolates_mono hs2_sub hp)
    have hs1_sub : (insertStep 4 (initState 4) (0, 0)).occupied ⊆ S3 := by decide
    have hs1_np : ¬ percolates 4 4 (insertStep 4 (initState 4) (0, 0)).occupied :=
      fun hp ↦ hs3_nperc (percolates_mono hs1_sub hp)
    have h0_np : ¬ percolates 4 4 (initState 4).occupied := by
      rintro ⟨⟨x, hx⟩, _⟩; exact notMem_empty x hx
    have hf1 : (insertStep 4 (initState 4) (0, 0)).percolate = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hs1_np ((insertStep_percolate_iff _ rfl h0_np _).mp ht)
    have hf2 : s2.percolate = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hs2_np ((insertStep_percolate_iff _ hf1 hs1_np _).mp ht)
    exact Bool.eq_false_iff.mpr fun ht ↦
      hs3_nperc (hs3_occ ▸ (insertStep_percolate_iff _ hf2 hs2_np _).mp ht)
  set S4 : Finset (Fin 4 × Fin 4) := insert (1, 1) S3
  have hs4_occ : (insertStep 4 (insertStep 4 (insertStep 4 (insertStep 4 (initState 4) (0, 0))
      (3, 2)) (2, 2)) (1, 1)).occupied = S4 := by decide
  have hs4_perc : percolates 4 4 S4 := by
    have a1 : ((mooreGridGraph 4 4).induce (S4 : Set _)).Adj
        ⟨(0, 0), by decide⟩ ⟨(1, 1), by decide⟩ := by decide
    have a2 : ((mooreGridGraph 4 4).induce (S4 : Set _)).Adj
        ⟨(1, 1), by decide⟩ ⟨(2, 2), by decide⟩ := by decide
    have a3 : ((mooreGridGraph 4 4).induce (S4 : Set _)).Adj
        ⟨(2, 2), by decide⟩ ⟨(3, 2), by decide⟩ := by decide
    exact ⟨_, _, rfl, rfl, a1.reachable.trans (a2.reachable.trans a3.reachable)⟩
  have hs4_flag : (insertStep 4 (insertStep 4 (insertStep 4 (insertStep 4 (initState 4) (0, 0))
      (3, 2)) (2, 2)) (1, 1)).percolate = true :=
    (insertStep_percolate_iff _ hs3_flag (hs3_occ ▸ hs3_nperc) (1, 1)).mpr (hs4_occ ▸ hs4_perc)
  have hs4_nblk : ¬ vonNeumannBlocksLR 4 4 (univ \ S4) :=
    (percolates_iff_not_vonNeumannBlocksLR (by omega) (by omega) S4).mp hs4_perc
  have hmerge := spanning_cluster_merge (n := 4) (by omega) hs3_nperc
    (by decide : ((1 : Fin 4), (1 : Fin 4)) ∉ S3) (by decide) (by decide) hs4_perc
  have hp44 : terminalStates2D 4 4 = 68 := by
    rw [(exact_terminalStates2D_square 4).2.1 (by omega)]
    simp [sum_range_succ, motzkinNum_eq_motzkin, PaperLib.BoundedKingPath.motzkin_zero,
      PaperLib.BoundedKingPath.motzkin_one]
  rw [hs3_occ, hs4_occ]
  exact ⟨by decide, hs3_flag, hs3_nperc, hs3_blk, by decide, hs4_flag, hs4_perc, hs4_nblk,
    hmerge, rfl, hp44⟩

end Papers.arxiv_2410_11874
