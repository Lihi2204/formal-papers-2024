module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeram Venkat, Milinda Fernando, Stefan
   Henneking, Omar Ghattas, "Fast and Scalable FFT-Based GPU-Accelerated Algorithms for
   Block-Triangular Toeplitz Matrices with Application to Linear Inverse Problems Governed by
   Autonomous Dynamical Systems", arXiv:2407.13066, https://arxiv.org/abs/2407.13066, DOI:
   https://doi.org/10.1137/24m1683172. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Communication-Aware Processor Grid Optimization, Weak Scaling, and Arithmetic Intensity

Formalization of the communication-aware 2D processor-grid partitioning theory, weak-scaling
local cost dichotomy, SBGEMV arithmetic intensity asymptotics, and concrete multi-GPU benchmark
predictions from Sreeram Venkat, Milinda Fernando, Stefan Henneking, and Omar Ghattas,
*Fast and Scalable FFT-Based GPU-Accelerated Algorithms for Block-Triangular Toeplitz Matrices
With Application to Linear Inverse Problems Governed by Autonomous Dynamical Systems*
(`arXiv:2407.13066`, `https://doi.org/10.1137/24m1683172`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_13066`:
- **Communication cost reductions**:
  - `commCost`, `commCost_def`, `modGridCost`, `modGridCost_def`, `modCommCost`,
    `modCommCost_def`, `commCost_eq_add_mul_modGridCost`, `modGridCost_eq_mul_modCommCost`,
    `modCommCost_zero_symm`.
- **Convexity, derivatives, and optimal grid shape**:
  - `modCommCostDeriv`, `modCommCostDeriv_def`, `hasDerivAt_modCommCost`,
    `hasDerivAt_modCommCostDeriv`, `deriv2_modCommCost_pos`, `strictConvexOn_modCommCost`,
    `existsUnique_isMinOn_modCommCost_Icc`, `modCommCostDeriv_sqrt`,
    `isMinOn_modCommCost_sqrt_of_zero`, `eq_sqrt_of_isMinOn_modCommCost_zero`,
    `sqrt_lt_of_isMinOn_modCommCost_pos`, `lt_sqrt_of_isMinOn_modCommCost_neg`,
    `div_lt_of_isMinOn_modCommCost_pos`, `lt_div_of_isMinOn_modCommCost_neg`,
    `div_le_of_isMinOn_modCommCost_nonneg`, `ne_sqrt_of_isMinOn_modCommCost_ne_zero`.
- **Weak-scaling local cost remark**:
  - `localModCommCost`, `localModCommCost_def`, `localGridCost_eq_mul_add_localModCommCost`,
    `isMinOn_localModCommCost_of_eq_one`, `strictAntiOn_localModCommCost`,
    `isMinOn_localModCommCost_right`, `eq_right_of_isMinOn_localModCommCost`,
    `existsUnique_isMinOn_localModCommCost_gt_one`, `strictMonoOn_localModCommCost`,
    `isMinOn_localModCommCost_one`, `eq_one_of_isMinOn_localModCommCost`,
    `existsUnique_isMinOn_localModCommCost_lt_one`.
- **SBGEMV arithmetic intensity & Table 1 complexity comparisons**:
  - `sbgemvFlops`, `sbgemvBytes`, `sbgemvArithIntensity`, `sbgemvArithIntensity_eq`,
    `sbgemvArithIntensity_pos`, `half_sub_sbgemvArithIntensity`, `sbgemvArithIntensity_lt_half`,
    `tendsto_sbgemvArithIntensity_atTop`.
  - `exists_fftVectorWork_le_sbgemv`, `tendsto_fftVectorWork_div_sbgemv_atTop`,
    `card_lowerTriangular_pairs`, `tendsto_fftTimeScale_div_denseTriangular_atTop`,
    `not_isMinOn_modCommCost_of_sq_grid`.
- **Multi-GPU benchmark & column-broadcast counterexample witnesses**:
  - `commCost_reduction_witness`, `modCommCost_eighty_witness`,
    `weakScaling_fortyEight_witness`, `localModCommCost_two_reversal_witness`,
    `commCost_four_one_pos_of_log_col_zero`.

## Source correspondence

- `methods.tex` lines 212–310.
- `numerical_results.tex` lines 38 and 47–73.

## Formalization Notes

See `README.md#formalization-notes`:
- `methods.tex` (Table 1, line 222): the
  forward-matvec "Broadcast Vector" row lists `(ℓ + 8 N_t b_c / β) log c` instead of `log r`
  for a broadcast down each processor column across `r` rows (whereas lines 230, 231, 239 match
  row reductions and row broadcasts, and line 257 uses `log r` for the `b_c` term while dropping
  the overall factor of `2` summing forward and adjoint passes). Witnessed on a `4 × 1` grid by
  `commCost_four_one_pos_of_log_col_zero`; `commCost` follows line 257.
-/

public section

namespace Papers.arxiv_2407_13066

open scoped Topology

/-! ### Communication cost reductions -/

/-- Total asymptotic communication cost `C(r, c)` for one forward and one adjoint block-Toeplitz
matvec on an `r × c` processor grid with `N_t` time steps, `N_m` global parameters, `N_d` global
observables, network latency `ell`, and inverse bandwidth factor `1 / beta`. -/
@[expose]
noncomputable def commCost (N_t N_m N_d ell beta r c : ℝ) : ℝ :=
  (ell + 8 * N_t * (N_m / c) / beta) * Real.log r +
    (ell + 8 * N_t * (N_d / r) / beta) * Real.log c

/-- Definitional expansion of `commCost`. -/
theorem commCost_def (N_t N_m N_d ell beta r c : ℝ) :
    commCost N_t N_m N_d ell beta r c =
      (ell + 8 * N_t * (N_m / c) / beta) * Real.log r +
        (ell + 8 * N_t * (N_d / r) / beta) * Real.log c := rfl

@[simp, grind =]
theorem commCost_one_one (N_t N_m N_d ell beta : ℝ) :
    commCost N_t N_m N_d ell beta 1 1 = 0 := by simp [commCost_def]

/-- Modified asymptotic grid communication cost `(N_m / c) * log r + (N_d / r) * log c`
after removing the constant latency shift and bandwidth scaling factor. -/
@[expose]
noncomputable def modGridCost (N_m N_d r c : ℝ) : ℝ :=
  (N_m / c) * Real.log r + (N_d / r) * Real.log c

/-- Definitional expansion of `modGridCost`. -/
theorem modGridCost_def (N_m N_d r c : ℝ) :
    modGridCost N_m N_d r c = (N_m / c) * Real.log r + (N_d / r) * Real.log c := rfl

@[simp, grind =]
theorem modGridCost_one_one (N_m N_d : ℝ) :
    modGridCost N_m N_d 1 1 = 0 := by simp [modGridCost_def]

/-- Dimensionless modified communication cost `(r / p) * log r + (10 ^ l / r) * log (p / r)`
as a function of the processor-grid row count `r`, parameterized by total processor count `p`
and base-10 log dimension ratio `l = log₁₀(N_d / N_m)`. -/
@[expose]
noncomputable def modCommCost (p l r : ℝ) : ℝ :=
  (r / p) * Real.log r + ((10 : ℝ) ^ l / r) * Real.log (p / r)

/-- Definitional expansion of `modCommCost`. -/
theorem modCommCost_def (p l r : ℝ) :
    modCommCost p l r = (r / p) * Real.log r + ((10 : ℝ) ^ l / r) * Real.log (p / r) := rfl

@[simp, grind =]
theorem modCommCost_one (p l : ℝ) :
    modCommCost p l 1 = (10 : ℝ) ^ l * Real.log p := by simp [modCommCost_def]

@[simp, grind =]
theorem modCommCost_self {p : ℝ} (hp : p ≠ 0) (l : ℝ) :
    modCommCost p l p = Real.log p := by simp [modCommCost_def, div_self hp]

/-- Decomposition of the total communication cost `commCost` into the constant latency term
`ell * log p` plus the bandwidth-scaled modified grid cost `modGridCost`. -/
theorem commCost_eq_add_mul_modGridCost (N_t N_m N_d ell : ℝ) {beta r c p : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hbeta : beta ≠ 0) (hrc : r * c = p) :
    commCost N_t N_m N_d ell beta r c =
      ell * Real.log p + (8 * N_t / beta) * modGridCost N_m N_d r c := by
  rw [commCost_def, modGridCost_def, ← hrc, Real.log_mul hr.ne' hc.ne']
  have hr_ne : r ≠ 0 := hr.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  field_simp; ring

/-- Reduction of the two-parameter modified grid cost `modGridCost` to the single-variable
function `N_m * modCommCost p l r` under `r * c = p` and `l = log₁₀(N_d / N_m)`. -/
theorem modGridCost_eq_mul_modCommCost {N_m N_d r c p l : ℝ}
    (hNm : 0 < N_m) (hNd : 0 < N_d) (hr : 0 < r) (hc : 0 < c)
    (hrc : r * c = p) (hl : l = Real.logb 10 (N_d / N_m)) :
    modGridCost N_m N_d r c = N_m * modCommCost p l r := by
  have hpow : (10 : ℝ) ^ l = N_d / N_m := by
    rw [hl]
    exact Real.rpow_logb (by norm_num) (by norm_num) (div_pos hNd hNm)
  have hc_eq : c = p / r := (eq_div_iff hr.ne').mpr (by rw [mul_comm, hrc])
  rw [modGridCost_def, modCommCost_def, hpow, ← hc_eq, ← hrc]
  have hr_ne : r ≠ 0 := hr.ne'
  have hc_ne : c ≠ 0 := hc.ne'
  have hNm_ne : N_m ≠ 0 := hNm.ne'
  field_simp

/-- Symmetry of the `l = 0` modified communication cost under exchanging positive grid rows `r`
and columns `p / r`. -/
theorem modCommCost_zero_symm {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    modCommCost p 0 r = modCommCost p 0 (p / r) := by
  have hp_ne : p ≠ 0 := hp.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  rw [modCommCost_def, modCommCost_def, Real.rpow_zero]
  have hdiv : p / (p / r) = r := by field_simp
  rw [hdiv]; field_simp; ring

/-! ### Derivatives, strict convexity, and optimal grid shape -/

/-- First derivative of `modCommCost p l` with respect to the row count `r`. -/
@[expose]
noncomputable def modCommCostDeriv (p l r : ℝ) : ℝ :=
  (Real.log r + 1) / p - (10 : ℝ) ^ l * (Real.log (p / r) + 1) / r ^ 2

/-- Definitional expansion of `modCommCostDeriv`. -/
theorem modCommCostDeriv_def (p l r : ℝ) :
    modCommCostDeriv p l r =
      (Real.log r + 1) / p - (10 : ℝ) ^ l * (Real.log (p / r) + 1) / r ^ 2 := rfl

@[simp, grind =]
theorem modCommCostDeriv_one (p l : ℝ) :
    modCommCostDeriv p l 1 = 1 / p - (10 : ℝ) ^ l * (Real.log p + 1) := by
  simp [modCommCostDeriv_def]

private lemma hasDerivAt_log_div {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ ↦ Real.log (p / x)) (-r⁻¹) r := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ p * x⁻¹) (p * (-(r ^ 2)⁻¹)) r :=
    (hasDerivAt_inv hr.ne').const_mul p
  have hlog := hdiv.log (by positivity : p * r⁻¹ ≠ 0)
  have heq : (fun x : ℝ ↦ Real.log (p / x)) = fun x : ℝ ↦ Real.log (p * x⁻¹) := rfl
  rw [heq]; convert hlog using 1; field_simp

/-- Exact first derivative of `modCommCost p l` on `0 < p` and `0 < r`. -/
theorem hasDerivAt_modCommCost {p : ℝ} (hp : 0 < p) (l : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (modCommCost p l)
      ((Real.log r + 1) / p - (10 : ℝ) ^ l * (Real.log (p / r) + 1) / r ^ 2) r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ (x / p) * Real.log x) ((Real.log r + 1) / p) r := by
    have heq : (fun x : ℝ ↦ (x / p) * Real.log x) = fun x : ℝ ↦ p⁻¹ * (x * Real.log x) := by
      ext x; ring
    rw [heq]; convert (Real.hasDerivAt_mul_log hr_ne).const_mul p⁻¹ using 1; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ ((10 : ℝ) ^ l / x) * Real.log (p / x))
      (-((10 : ℝ) ^ l * (Real.log (p / r) + 1) / r ^ 2)) r := by
    have heq2 : (fun x : ℝ ↦ ((10 : ℝ) ^ l / x) * Real.log (p / x)) =
        fun x : ℝ ↦ ((10 : ℝ) ^ l * x⁻¹) * Real.log (p / x) := by ext x; ring
    rw [heq2]
    convert ((hasDerivAt_inv hr_ne).const_mul ((10 : ℝ) ^ l)).mul
      (hasDerivAt_log_div hp hr) using 1
    field_simp; ring
  have hsum : modCommCost p l =
      fun x : ℝ ↦ (x / p) * Real.log x + ((10 : ℝ) ^ l / x) * Real.log (p / x) := by
    ext x; rw [modCommCost_def]
  rw [hsum]; exact (h1.add h2).congr_deriv (by ring)

/-- Exact second derivative formula for `modCommCostDeriv p l` on `0 < p` and `0 < r`. -/
theorem hasDerivAt_modCommCostDeriv {p : ℝ} (hp : 0 < p) (l : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (modCommCostDeriv p l)
      (1 / (p * r) + (10 : ℝ) ^ l * (2 * Real.log (p / r) + 3) / r ^ 3) r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hp_ne : p ≠ 0 := hp.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ (Real.log x + 1) / p) (1 / (p * r)) r := by
    have heq1 : (fun x : ℝ ↦ (Real.log x + 1) / p) = fun x : ℝ ↦ (Real.log x + 1) * p⁻¹ := rfl
    rw [heq1]; convert ((Real.hasDerivAt_log hr_ne).add_const 1).mul_const p⁻¹ using 1; field_simp
  have h2 : HasDerivAt (fun x : ℝ ↦ (10 : ℝ) ^ l * (Real.log (p / x) + 1) / x ^ 2)
      (-((10 : ℝ) ^ l * (2 * Real.log (p / r) + 3) / r ^ 3)) r := by
    have heq2 : (fun x : ℝ ↦ (10 : ℝ) ^ l * (Real.log (p / x) + 1) / x ^ 2) =
        fun x : ℝ ↦ ((10 : ℝ) ^ l * (Real.log (p / x) + 1)) * (x ^ 2)⁻¹ := by ext x; ring
    rw [heq2]
    convert (((hasDerivAt_log_div hp hr).add_const 1).const_mul ((10 : ℝ) ^ l)).mul
      ((hasDerivAt_pow 2 r).fun_inv (pow_ne_zero 2 hr_ne)) using 1
    field_simp; ring
  have hfun : modCommCostDeriv p l =
      fun x : ℝ ↦ (Real.log x + 1) / p - (10 : ℝ) ^ l * (Real.log (p / x) + 1) / x ^ 2 := by
    ext x; rw [modCommCostDeriv_def]
  rw [hfun]; exact (h1.sub h2).congr_deriv (by ring)

private lemma deriv2_modCommCost_eq {p : ℝ} (hp : 0 < p) (l : ℝ) {r : ℝ} (hr : 0 < r) :
    (deriv^[2] (modCommCost p l)) r =
      1 / (p * r) + (10 : ℝ) ^ l * (2 * Real.log (p / r) + 3) / r ^ 3 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp, Function.comp_apply]
  have hev : deriv (modCommCost p l) =ᶠ[𝓝 r] modCommCostDeriv p l := by
    filter_upwards [eventually_gt_nhds hr] with y hy
    exact (hasDerivAt_modCommCost hp l hy).deriv
  rw [hev.deriv_eq]; exact (hasDerivAt_modCommCostDeriv hp l hr).deriv

/-- Strict positivity of the second derivative of `modCommCost p l` on `Set.Ioc 0 p`. -/
theorem deriv2_modCommCost_pos {p : ℝ} (hp : 0 < p) (l : ℝ) {r : ℝ} (hr : r ∈ Set.Ioc 0 p) :
    0 < (deriv^[2] (modCommCost p l)) r := by
  rw [deriv2_modCommCost_eq hp l hr.1]
  have hlog : 0 ≤ Real.log (p / r) := Real.log_nonneg ((one_le_div hr.1).mpr hr.2)
  have hterm1 : 0 < 1 / (p * r) := div_pos one_pos (mul_pos hp hr.1)
  have hpow : 0 < (10 : ℝ) ^ l := Real.rpow_pos_of_pos (by norm_num) l
  have hterm2 : 0 ≤ (10 : ℝ) ^ l * (2 * Real.log (p / r) + 3) / r ^ 3 :=
    div_nonneg (mul_nonneg hpow.le (by linarith)) (pow_nonneg hr.1.le 3)
  linarith

/-- Continuity of `modCommCost p l` on `(0, ∞)`. -/
theorem continuousOn_modCommCost_Ioi {p : ℝ} (hp : 0 < p) (l : ℝ) :
    ContinuousOn (modCommCost p l) (Set.Ioi 0) := fun _ hr ↦
  (hasDerivAt_modCommCost hp l hr).continuousAt.continuousWithinAt

/-- Strict convexity of `modCommCost p l` on `Set.Ioc 0 p` for every `0 < p` and `l : ℝ`. -/
theorem strictConvexOn_modCommCost {p : ℝ} (hp : 0 < p) (l : ℝ) :
    StrictConvexOn ℝ (Set.Ioc 0 p) (modCommCost p l) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioc 0 p)
    ((continuousOn_modCommCost_Ioi hp l).mono Set.Ioc_subset_Ioi_self) ?_
  exact fun _ hr ↦ deriv2_modCommCost_pos hp l (interior_subset hr)

private lemma strictConvexOn_modCommCost_Icc {p : ℝ} (hp : 1 ≤ p) (l : ℝ) :
    StrictConvexOn ℝ (Set.Icc 1 p) (modCommCost p l) :=
  (strictConvexOn_modCommCost (zero_lt_one.trans_le hp) l).subset
    (Set.Icc_subset_Ioc_left zero_lt_one) (convex_Icc 1 p)

/-- Existence and uniqueness of a global minimizer `rStar ∈ Set.Icc 1 p` for `modCommCost p l`
whenever `1 ≤ p`. -/
theorem existsUnique_isMinOn_modCommCost_Icc {p : ℝ} (hp : 1 ≤ p) (l : ℝ) :
    ∃! rStar, rStar ∈ Set.Icc 1 p ∧ IsMinOn (modCommCost p l) (Set.Icc 1 p) rStar := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hcont : ContinuousOn (modCommCost p l) (Set.Icc 1 p) :=
    (continuousOn_modCommCost_Ioi hp_pos l).mono
      ((Set.Icc_subset_Ioc_left zero_lt_one).trans Set.Ioc_subset_Ioi_self)
  obtain ⟨rStar, hrStar, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hp) hcont
  exact ⟨rStar, ⟨hrStar, hmin⟩, fun _ ⟨hr', hmin'⟩ ↦
    (strictConvexOn_modCommCost_Icc hp l).eq_of_isMinOn hmin' hmin hr' hrStar⟩

/-- Closed-form evaluation of `modCommCostDeriv p l` at the square-grid point `√p`. -/
theorem modCommCostDeriv_sqrt {p : ℝ} (hp : 0 < p) (l : ℝ) :
    modCommCostDeriv p l (Real.sqrt p) = (1 - (10 : ℝ) ^ l) * (Real.log p / 2 + 1) / p := by
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hdiv : p / Real.sqrt p = Real.sqrt p := by rw [div_eq_iff hs_pos.ne', ← sq, hsq]
  rw [modCommCostDeriv_def, hdiv, Real.log_sqrt hp.le, hsq]; ring

private lemma sqrt_mem_Ioo_one {p : ℝ} (hp : 1 < p) : Real.sqrt p ∈ Set.Ioo 1 p := by
  have h1 : 1 < Real.sqrt p := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hp
  have h2 : Real.sqrt p < p := by
    have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (zero_lt_one.trans hp)
    calc Real.sqrt p = 1 * Real.sqrt p := (one_mul _).symm
      _ < Real.sqrt p * Real.sqrt p := mul_lt_mul_of_pos_right h1 hs_pos
      _ = p := Real.mul_self_sqrt (zero_lt_one.trans hp).le
  exact ⟨h1, h2⟩

/-- For `l = 0` and `1 < p`, the square-grid point `√p` minimizes `modCommCost p 0` on
`Set.Icc 1 p`. -/
theorem isMinOn_modCommCost_sqrt_of_zero {p : ℝ} (hp : 1 < p) :
    IsMinOn (modCommCost p 0) (Set.Icc 1 p) (Real.sqrt p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hs_int : Real.sqrt p ∈ interior (Set.Icc 1 p) := by
    rw [interior_Icc]; exact sqrt_mem_Ioo_one hp
  have hd : derivWithin (modCommCost p 0) (Set.Ioi (Real.sqrt p)) (Real.sqrt p) = 0 := by
    have hderiv := (hasDerivAt_modCommCost hp_pos 0 hs_pos).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ioi (Real.sqrt p))
    rw [hderiv]
    change modCommCostDeriv p 0 (Real.sqrt p) = 0
    rw [modCommCostDeriv_sqrt hp_pos 0, Real.rpow_zero]; ring
  exact (strictConvexOn_modCommCost_Icc hp.le 0).convexOn.isMinOn_of_rightDeriv_eq_zero hs_int hd

/-- For `l = 0` and `1 < p`, any minimizer `rStar ∈ Set.Icc 1 p` of `modCommCost p 0`
equals `√p`. -/
theorem eq_sqrt_of_isMinOn_modCommCost_zero {p : ℝ} (hp : 1 < p) {rStar : ℝ}
    (hr : rStar ∈ Set.Icc 1 p) (hmin : IsMinOn (modCommCost p 0) (Set.Icc 1 p) rStar) :
    rStar = Real.sqrt p :=
  (strictConvexOn_modCommCost_Icc hp.le 0).eq_of_isMinOn hmin
    (isMinOn_modCommCost_sqrt_of_zero hp) hr (Set.Ioo_subset_Icc_self (sqrt_mem_Ioo_one hp))

private lemma exists_lt_right_of_hasDerivAt_neg {f : ℝ → ℝ} {f' x b : ℝ}
    (hxb : x < b) (hf : HasDerivAt f f' x) (hf' : f' < 0) :
    ∃ y ∈ Set.Ioo x b, f y < f x := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsGT_le_nhdsNE x)
  obtain ⟨c, hxc, hc⟩ :=
    (nhdsGT_basis x).eventually_iff.mp (hslope.eventually (eventually_lt_nhds hf'))
  let y := (x + min b c) / 2
  have hxy : x < y := by dsimp [y]; linarith [lt_min hxb hxc]
  have hneg := hc ⟨hxy, by dsimp [y]; linarith [min_le_right b c]⟩
  rw [slope_def_field] at hneg
  refine ⟨y, ⟨hxy, by dsimp [y]; linarith [min_le_left b c]⟩, ?_⟩
  have hdiff : f y - f x < 0 := by
    simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')] using
      mul_neg_of_neg_of_pos hneg (sub_pos.mpr hxy)
  linarith

private lemma exists_lt_left_of_hasDerivAt_pos {f : ℝ → ℝ} {f' a x : ℝ}
    (hax : a < x) (hf : HasDerivAt f f' x) (hf' : 0 < f') :
    ∃ y ∈ Set.Ioo a x, f y < f x := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsLT_le_nhdsNE x)
  obtain ⟨c, hcx, hc⟩ :=
    (nhdsLT_basis x).eventually_iff.mp (hslope.eventually (eventually_gt_nhds hf'))
  let y := (max a c + x) / 2
  have hyx : y < x := by dsimp [y]; linarith [max_lt hax hcx]
  have hpos := hc ⟨by dsimp [y]; linarith [le_max_right a c], hyx⟩
  rw [slope_def_field] at hpos
  refine ⟨y, ⟨by dsimp [y]; linarith [le_max_left a c], hyx⟩, ?_⟩
  have hdiff : f y - f x < 0 := by
    simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne)] using
      mul_neg_of_pos_of_neg hpos (sub_neg.mpr hyx)
  linarith

/-- For `0 < l` and `1 < p`, any minimizer `rStar ∈ Set.Icc 1 p` of `modCommCost p l` satisfies
`√p < rStar`. -/
theorem sqrt_lt_of_isMinOn_modCommCost_pos {p l : ℝ} (hp : 1 < p) (hl : 0 < l) {rStar : ℝ}
    (hr : rStar ∈ Set.Icc 1 p) (hmin : IsMinOn (modCommCost p l) (Set.Icc 1 p) rStar) :
    Real.sqrt p < rStar := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hs_ioo : Real.sqrt p ∈ Set.Ioo 1 p := sqrt_mem_Ioo_one hp
  have hs_icc : Real.sqrt p ∈ Set.Icc 1 p := Set.Ioo_subset_Icc_self hs_ioo
  have hd_neg : modCommCostDeriv p l (Real.sqrt p) < 0 := by
    rw [modCommCostDeriv_sqrt hp_pos l]
    have hpow_gt : (1 : ℝ) < (10 : ℝ) ^ l := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) hl
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hpow_gt) (by linarith [Real.log_pos hp])) hp_pos
  have hd := hasDerivAt_modCommCost hp_pos l (Real.sqrt_pos.mpr hp_pos)
  by_contra hle; rw [not_lt] at hle
  rcases hle.lt_or_eq with hlt | rfl
  · have hslope := (strictConvexOn_modCommCost_Icc hp.le l).convexOn.slope_le_of_hasDerivAt
      hr hs_icc hlt hd
    change slope (modCommCost p l) rStar (Real.sqrt p) ≤
      modCommCostDeriv p l (Real.sqrt p) at hslope
    rw [slope_def_field] at hslope
    have hneg := hslope.trans_lt hd_neg
    have hdiff : modCommCost p l (Real.sqrt p) - modCommCost p l rStar < 0 := by
      simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] using
        mul_neg_of_neg_of_pos hneg (sub_pos.mpr hlt)
    exact (sub_neg.mp hdiff).not_ge (hmin hs_icc)
  · obtain ⟨y, hy, hy_lt⟩ := exists_lt_right_of_hasDerivAt_neg hs_ioo.2 hd hd_neg
    exact hy_lt.not_ge (hmin ⟨(hs_ioo.1.trans hy.1).le, hy.2.le⟩)

/-- For `l < 0` and `1 < p`, any minimizer `rStar ∈ Set.Icc 1 p` of `modCommCost p l` satisfies
`rStar < √p`. -/
theorem lt_sqrt_of_isMinOn_modCommCost_neg {p l : ℝ} (hp : 1 < p) (hl : l < 0) {rStar : ℝ}
    (hr : rStar ∈ Set.Icc 1 p) (hmin : IsMinOn (modCommCost p l) (Set.Icc 1 p) rStar) :
    rStar < Real.sqrt p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hs_ioo : Real.sqrt p ∈ Set.Ioo 1 p := sqrt_mem_Ioo_one hp
  have hs_icc : Real.sqrt p ∈ Set.Icc 1 p := Set.Ioo_subset_Icc_self hs_ioo
  have hd_pos : 0 < modCommCostDeriv p l (Real.sqrt p) := by
    rw [modCommCostDeriv_sqrt hp_pos l]
    have hpow_lt : (10 : ℝ) ^ l < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 10) hl
    exact div_pos (mul_pos (sub_pos.mpr hpow_lt) (by linarith [Real.log_pos hp])) hp_pos
  have hd := hasDerivAt_modCommCost hp_pos l (Real.sqrt_pos.mpr hp_pos)
  by_contra hle; rw [not_lt] at hle
  rcases hle.lt_or_eq with hlt | rfl
  · have hslope := (strictConvexOn_modCommCost_Icc hp.le l).convexOn.le_slope_of_hasDerivAt
      hs_icc hr hlt hd
    change modCommCostDeriv p l (Real.sqrt p) ≤
      slope (modCommCost p l) (Real.sqrt p) rStar at hslope
    rw [slope_def_field] at hslope
    have hpos := hd_pos.trans_le hslope
    have hdiff : 0 < modCommCost p l rStar - modCommCost p l (Real.sqrt p) := by
      simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] using mul_pos hpos (sub_pos.mpr hlt)
    exact (sub_pos.mp hdiff).not_ge (hmin hs_icc)
  · obtain ⟨y, hy, hy_lt⟩ := exists_lt_left_of_hasDerivAt_pos hs_ioo.1 hd hd_pos
    exact hy_lt.not_ge (hmin ⟨hy.1.le, (hy.2.trans hs_ioo.2).le⟩)

/-- For `0 < l` and `1 < p`, the optimal column count `p / rStar` is strictly smaller than
`rStar`. -/
theorem div_lt_of_isMinOn_modCommCost_pos {p l : ℝ} (hp : 1 < p) (hl : 0 < l) {rStar : ℝ}
    (hr : rStar ∈ Set.Icc 1 p) (hmin : IsMinOn (modCommCost p l) (Set.Icc 1 p) rStar) :
    p / rStar < rStar := by
  have hsqrt := sqrt_lt_of_isMinOn_modCommCost_pos hp hl hr hmin
  rw [div_lt_iff₀ (zero_lt_one.trans_le hr.1)]
  calc p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt (zero_lt_one.trans hp).le).symm
    _ < rStar * rStar := mul_self_lt_mul_self (Real.sqrt_nonneg p) hsqrt

/-- For `l < 0` and `1 < p`, the optimal row count `rStar` is strictly smaller than `p / rStar`. -/
theorem lt_div_of_isMinOn_modCommCost_neg {p l : ℝ} (hp : 1 < p) (hl : l < 0) {rStar : ℝ}
    (hr : rStar ∈ Set.Icc 1 p) (hmin : IsMinOn (modCommCost p l) (Set.Icc 1 p) rStar) :
    rStar < p / rStar := by
  have hr_pos : 0 < rStar := zero_lt_one.trans_le hr.1
  have hsqrt := lt_sqrt_of_isMinOn_modCommCost_neg hp hl hr hmin
  rw [lt_div_iff₀ hr_pos]
  calc rStar * rStar < Real.sqrt p * Real.sqrt p := mul_self_lt_mul_self hr_pos.le hsqrt
    _ = p := Real.mul_self_sqrt (zero_lt_one.trans hp).le

/-- For `0 ≤ l` and `1 < p`, the optimal grid satisfies `p / rStar ≤ rStar`, matching the
`l ≥ 0 ⇒ r ≥ c` branch of the grid selection algorithm. -/
theorem div_le_of_isMinOn_modCommCost_nonneg {p l : ℝ} (hp : 1 < p) (hl : 0 ≤ l) {rStar : ℝ}
    (hr : rStar ∈ Set.Icc 1 p) (hmin : IsMinOn (modCommCost p l) (Set.Icc 1 p) rStar) :
    p / rStar ≤ rStar := by
  rcases hl.eq_or_lt with rfl | hl_pos
  · rw [eq_sqrt_of_isMinOn_modCommCost_zero hp hr hmin,
      div_le_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans hp)), ← sq,
      Real.sq_sqrt (zero_lt_one.trans hp).le]
  · exact (div_lt_of_isMinOn_modCommCost_pos hp hl_pos hr hmin).le

/-- A square grid `rStar = √p` is never optimal for `1 < p` when `l ≠ 0`. -/
theorem ne_sqrt_of_isMinOn_modCommCost_ne_zero {p l : ℝ} (hp : 1 < p) (hl : l ≠ 0) {rStar : ℝ}
    (hr : rStar ∈ Set.Icc 1 p) (hmin : IsMinOn (modCommCost p l) (Set.Icc 1 p) rStar) :
    rStar ≠ Real.sqrt p := by
  rcases hl.lt_or_gt with hl_neg | hl_pos
  · exact (lt_sqrt_of_isMinOn_modCommCost_neg hp hl_neg hr hmin).ne
  · exact (sqrt_lt_of_isMinOn_modCommCost_pos hp hl_pos hr hmin).ne'

/-! ### Weak-scaling local cost remark -/

/-- Local-size modified communication cost `(1 - L) * log r` for weak scaling with constant
local sizes `b_r` and `b_c` and aspect ratio `L = b_r / b_c`. -/
@[expose]
noncomputable def localModCommCost (L r : ℝ) : ℝ :=
  (1 - L) * Real.log r

/-- Definitional expansion of `localModCommCost`. -/
theorem localModCommCost_def (L r : ℝ) :
    localModCommCost L r = (1 - L) * Real.log r := rfl

@[simp, grind =]
theorem localModCommCost_one (L : ℝ) : localModCommCost L 1 = 0 := by simp [localModCommCost_def]

@[simp, grind =]
theorem localModCommCost_one_left (r : ℝ) : localModCommCost 1 r = 0 := by
  simp [localModCommCost_def]

/-- Algebraic decomposition of the constant-local-size communication cost
`b_c * log r + b_r * log (p / r)` in terms of `L = b_r / b_c` and `localModCommCost L r`. -/
theorem localGridCost_eq_mul_add_localModCommCost {b_r b_c r p L : ℝ}
    (hb_c : 0 < b_c) (hr : 0 < r) (hp : 0 < p) (hL : L = b_r / b_c) :
    b_c * Real.log r + b_r * Real.log (p / r) =
      b_c * (L * Real.log p + localModCommCost L r) := by
  rw [localModCommCost_def, Real.log_div hp.ne' hr.ne', hL]
  have hb_c_ne : b_c ≠ 0 := hb_c.ne'
  field_simp; ring

/-- When `L = 1`, every row count `r ∈ Set.Icc 1 p` attains the constant minimum `0` of
`localModCommCost 1`. -/
theorem isMinOn_localModCommCost_of_eq_one {p r : ℝ} :
    IsMinOn (localModCommCost 1) (Set.Icc 1 p) r := fun _ _ ↦ by
  simp [localModCommCost_one_left]

/-- When `1 < L`, `localModCommCost L` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_localModCommCost {L : ℝ} (hL : 1 < L) :
    StrictAntiOn (localModCommCost L) (Set.Ioi 0) := fun _ hx _ hy hxy ↦ by
  rw [localModCommCost_def, localModCommCost_def]
  exact mul_lt_mul_of_neg_left (Real.strictMonoOn_log hx hy hxy) (sub_neg.mpr hL)

/-- When `1 < L` and `1 ≤ p`, the `p × 1` grid (`r = p`) minimizes `localModCommCost L` on
`Set.Icc 1 p`. -/
theorem isMinOn_localModCommCost_right {L p : ℝ} (hL : 1 < L) (hp : 1 ≤ p) :
    IsMinOn (localModCommCost L) (Set.Icc 1 p) p := fun _ hr ↦
  (strictAntiOn_localModCommCost hL).antitoneOn
    (zero_lt_one.trans_le hr.1) (zero_lt_one.trans_le hp) hr.2

/-- When `1 < L` and `1 ≤ p`, `p` is the unique minimizer of `localModCommCost L` on
`Set.Icc 1 p`. -/
theorem eq_right_of_isMinOn_localModCommCost {L p r : ℝ} (hL : 1 < L) (hp : 1 ≤ p)
    (hr : r ∈ Set.Icc 1 p) (hmin : IsMinOn (localModCommCost L) (Set.Icc 1 p) r) :
    r = p := by
  by_contra hne
  have hlt := strictAntiOn_localModCommCost hL
    (zero_lt_one.trans_le hr.1) (zero_lt_one.trans_le hp) (lt_of_le_of_ne hr.2 hne)
  exact hlt.not_ge (hmin (Set.right_mem_Icc.mpr hp))

/-- Existence and uniqueness of the `p × 1` minimizer of `localModCommCost L` on `Set.Icc 1 p`
for `1 < L` and `1 ≤ p`. -/
theorem existsUnique_isMinOn_localModCommCost_gt_one {L p : ℝ} (hL : 1 < L) (hp : 1 ≤ p) :
    ∃! r, r ∈ Set.Icc 1 p ∧ IsMinOn (localModCommCost L) (Set.Icc 1 p) r :=
  ⟨p, ⟨Set.right_mem_Icc.mpr hp, isMinOn_localModCommCost_right hL hp⟩,
    fun _ hr ↦ eq_right_of_isMinOn_localModCommCost hL hp hr.1 hr.2⟩

/-- When `L < 1`, `localModCommCost L` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_localModCommCost {L : ℝ} (hL : L < 1) :
    StrictMonoOn (localModCommCost L) (Set.Ioi 0) := fun _ hx _ hy hxy ↦ by
  rw [localModCommCost_def, localModCommCost_def]
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_log hx hy hxy) (sub_pos.mpr hL)

/-- When `L < 1`, the `1 × p` grid (`r = 1`) minimizes `localModCommCost L` on `Set.Icc 1 p`. -/
theorem isMinOn_localModCommCost_one {L p : ℝ} (hL : L < 1) :
    IsMinOn (localModCommCost L) (Set.Icc 1 p) 1 := fun _ hr ↦
  (strictMonoOn_localModCommCost hL).monotoneOn zero_lt_one (zero_lt_one.trans_le hr.1) hr.1

/-- When `L < 1` and `1 ≤ p`, `1` is the unique minimizer of `localModCommCost L` on
`Set.Icc 1 p`. -/
theorem eq_one_of_isMinOn_localModCommCost {L p r : ℝ} (hL : L < 1) (hp : 1 ≤ p)
    (hr : r ∈ Set.Icc 1 p) (hmin : IsMinOn (localModCommCost L) (Set.Icc 1 p) r) :
    r = 1 := by
  by_contra hne
  have h1 : 1 < r := lt_of_le_of_ne hr.1 (Ne.symm hne)
  have hlt := strictMonoOn_localModCommCost hL zero_lt_one (zero_lt_one.trans h1) h1
  exact hlt.not_ge (hmin (Set.left_mem_Icc.mpr hp))

/-- Existence and uniqueness of the `1 × p` minimizer of `localModCommCost L` on `Set.Icc 1 p`
for `L < 1` and `1 ≤ p`. -/
theorem existsUnique_isMinOn_localModCommCost_lt_one {L p : ℝ} (hL : L < 1) (hp : 1 ≤ p) :
    ∃! r, r ∈ Set.Icc 1 p ∧ IsMinOn (localModCommCost L) (Set.Icc 1 p) r :=
  ⟨1, ⟨Set.left_mem_Icc.mpr hp, isMinOn_localModCommCost_one hL⟩,
    fun _ hr ↦ eq_one_of_isMinOn_localModCommCost hL hp hr.1 hr.2⟩

/-! ### SBGEMV arithmetic intensity -/

/-- Floating-point operation count per time index of the complex SBGEMV kernel on a local block
of dimensions `b_r × b_c`. -/
@[expose]
noncomputable def sbgemvFlops (b_r b_c : ℝ) : ℝ := 8 * b_r * b_c

/-- Definitional expansion of `sbgemvFlops`. -/
theorem sbgemvFlops_def (b_r b_c : ℝ) : sbgemvFlops b_r b_c = 8 * b_r * b_c := rfl

@[simp, grind =]
theorem sbgemvFlops_zero_left (b_c : ℝ) : sbgemvFlops 0 b_c = 0 := by simp [sbgemvFlops_def]

@[simp, grind =]
theorem sbgemvFlops_zero_right (b_r : ℝ) : sbgemvFlops b_r 0 = 0 := by simp [sbgemvFlops_def]

/-- Bytes transferred per time index by the complex double-precision SBGEMV kernel on a local
block of dimensions `b_r × b_c`. -/
@[expose]
noncomputable def sbgemvBytes (b_r b_c : ℝ) : ℝ := 16 * (b_r * b_c + b_c + b_r)

/-- Definitional expansion of `sbgemvBytes`. -/
theorem sbgemvBytes_def (b_r b_c : ℝ) :
    sbgemvBytes b_r b_c = 16 * (b_r * b_c + b_c + b_r) := rfl

@[simp, grind =]
theorem sbgemvBytes_zero_zero : sbgemvBytes 0 0 = 0 := by simp [sbgemvBytes_def]

/-- Theoretical arithmetic intensity (FLOPs per byte) of the complex SBGEMV kernel on a local
block of dimensions `b_r × b_c`. -/
@[expose]
noncomputable def sbgemvArithIntensity (b_r b_c : ℝ) : ℝ :=
  sbgemvFlops b_r b_c / sbgemvBytes b_r b_c

/-- Definitional expansion of `sbgemvArithIntensity`. -/
theorem sbgemvArithIntensity_def (b_r b_c : ℝ) :
    sbgemvArithIntensity b_r b_c = sbgemvFlops b_r b_c / sbgemvBytes b_r b_c := rfl

/-- Simplified rational expression for the SBGEMV arithmetic intensity when `0 < b_r` and
`0 < b_c`. -/
theorem sbgemvArithIntensity_eq {b_r b_c : ℝ} (hb_r : 0 < b_r) (hb_c : 0 < b_c) :
    sbgemvArithIntensity b_r b_c = (b_r * b_c) / (2 * (b_r * b_c + b_c + b_r)) := by
  rw [sbgemvArithIntensity_def, sbgemvFlops_def, sbgemvBytes_def]
  have hden : b_r * b_c + b_c + b_r ≠ 0 := by positivity
  field_simp; ring

/-- Strict positivity of the SBGEMV arithmetic intensity for positive local dimensions. -/
theorem sbgemvArithIntensity_pos {b_r b_c : ℝ} (hb_r : 0 < b_r) (hb_c : 0 < b_c) :
    0 < sbgemvArithIntensity b_r b_c := by
  rw [sbgemvArithIntensity_eq hb_r hb_c]; positivity

/-- Exact gap between the asymptotic limit `1 / 2` and the finite-size SBGEMV arithmetic
intensity. -/
theorem half_sub_sbgemvArithIntensity {b_r b_c : ℝ} (hb_r : 0 < b_r) (hb_c : 0 < b_c) :
    1 / 2 - sbgemvArithIntensity b_r b_c = (b_c + b_r) / (2 * (b_r * b_c + b_c + b_r)) := by
  rw [sbgemvArithIntensity_eq hb_r hb_c]
  have hden : b_r * b_c + b_c + b_r ≠ 0 := by positivity
  field_simp; ring

/-- For all positive local dimensions `b_r` and `b_c`, the SBGEMV arithmetic intensity lies
strictly below `1 / 2`. -/
theorem sbgemvArithIntensity_lt_half {b_r b_c : ℝ} (hb_r : 0 < b_r) (hb_c : 0 < b_c) :
    sbgemvArithIntensity b_r b_c < 1 / 2 := by
  rw [← sub_pos, half_sub_sbgemvArithIntensity hb_r hb_c]; positivity

/-- As both local block dimensions `b_r` and `b_c` tend to infinity jointly (`atTop ×ˢ atTop`),
the SBGEMV arithmetic intensity converges to `1 / 2`. -/
theorem tendsto_sbgemvArithIntensity_atTop :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ sbgemvArithIntensity p.1 p.2)
      (Filter.atTop ×ˢ Filter.atTop) (nhds (1 / 2)) := by
  have hcoord : ∀ {f : ℝ × ℝ → ℝ}, Filter.Tendsto f (Filter.atTop ×ˢ Filter.atTop) Filter.atTop →
      Filter.Tendsto (fun p : ℝ × ℝ ↦ 1 / (2 * f p)) (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
    fun hf ↦ tendsto_const_nhds.div_atTop
      ((Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b / 2, fun _ hx ↦ by linarith⟩).comp hf)
  have hgap : Filter.Tendsto (fun p : ℝ × ℝ ↦ 1 / 2 - sbgemvArithIntensity p.1 p.2)
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
    have hupper : Filter.Tendsto (fun p : ℝ × ℝ ↦ 1 / (2 * p.1) + 1 / (2 * p.2))
        (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
      simpa using (hcoord Filter.tendsto_fst).add (hcoord Filter.tendsto_snd)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Filter.prod_mem_prod (Filter.eventually_ge_atTop (1 : ℝ))
        (Filter.eventually_ge_atTop (1 : ℝ))] with p hp
      exact (sub_pos.mpr (sbgemvArithIntensity_lt_half
        (zero_lt_one.trans_le hp.1) (zero_lt_one.trans_le hp.2))).le
    · filter_upwards [Filter.prod_mem_prod (Filter.eventually_ge_atTop (1 : ℝ))
        (Filter.eventually_ge_atTop (1 : ℝ))] with p hp
      rw [half_sub_sbgemvArithIntensity (zero_lt_one.trans_le hp.1) (zero_lt_one.trans_le hp.2)]
      have h1_pos : 0 < p.1 := zero_lt_one.trans_le hp.1
      have h2_pos : 0 < p.2 := zero_lt_one.trans_le hp.2
      have hle : (p.2 + p.1) / (2 * (p.1 * p.2 + p.2 + p.1)) ≤
          (p.2 + p.1) / (2 * (p.1 * p.2)) := by gcongr; linarith
      refine hle.trans_eq ?_; field_simp
  have heq : (fun p : ℝ × ℝ ↦ sbgemvArithIntensity p.1 p.2) =
      fun p : ℝ × ℝ ↦ 1 / 2 - (1 / 2 - sbgemvArithIntensity p.1 p.2) := by ext p; ring
  rw [heq]; simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hgap

/-! ### Table 1 work comparisons and square-grid impossibility (`methods.tex` §§3.6–3.7) -/

/-- Asymptotic dominance of SBGEMV matrix application over vector FFT/IFFT and padding/unpadding
steps for fixed `0 < N_t` as local block dimensions `b_r` and `b_c` grow: for any `ε > 0`, once
`b_r, b_c` exceed an explicit threshold, the sum of local vector padding/unpadding and FFT/IFFT
work is bounded by `ε` times the local SBGEMV work `b_r * b_c * (N_t + 1)`. -/
theorem exists_fftVectorWork_le_sbgemv {N_t ε : ℝ} (hNt : 0 < N_t) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ b_r b_c : ℝ, B ≤ b_r → B ≤ b_c →
      (2 * b_c * N_t * Real.log (2 * N_t) + 2 * b_r * N_t * Real.log (2 * N_t)) +
        (2 * b_c * N_t + 2 * b_r * N_t) ≤ ε * (b_r * b_c * (N_t + 1)) := by
  let c : ℝ := max 0 (4 * N_t * (|Real.log (2 * N_t)| + 1))
  let B : ℝ := max 1 (c / (ε * (N_t + 1)))
  have hc_nonneg : 0 ≤ c := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B, hB_pos, fun b_r b_c hbr hbc ↦ ?_⟩
  have hbr_pos : 0 < b_r := hB_pos.trans_le hbr
  have hbc_pos : 0 < b_c := hB_pos.trans_le hbc
  have hden_pos : 0 < ε * (N_t + 1) := mul_pos hε (by linarith)
  have hbr_c : c ≤ ε * (N_t + 1) * b_r := by
    have := (div_le_iff₀ hden_pos).mp ((le_max_right _ _).trans hbr)
    linarith
  have hbc_c : c ≤ ε * (N_t + 1) * b_c := by
    have := (div_le_iff₀ hden_pos).mp ((le_max_right _ _).trans hbc)
    linarith
  have hlog_le : Real.log (2 * N_t) ≤ |Real.log (2 * N_t)| := le_abs_self _
  have hterm_c : 2 * b_c * N_t * Real.log (2 * N_t) + 2 * b_c * N_t ≤
      (2 * N_t * (|Real.log (2 * N_t)| + 1)) * b_c := by
    have hmul : 2 * b_c * N_t * Real.log (2 * N_t) ≤ 2 * b_c * N_t * |Real.log (2 * N_t)| := by
      gcongr
    linarith
  have hterm_r : 2 * b_r * N_t * Real.log (2 * N_t) + 2 * b_r * N_t ≤
      (2 * N_t * (|Real.log (2 * N_t)| + 1)) * b_r := by
    have hmul : 2 * b_r * N_t * Real.log (2 * N_t) ≤ 2 * b_r * N_t * |Real.log (2 * N_t)| := by
      gcongr
    linarith
  have hc_bound : 4 * N_t * (|Real.log (2 * N_t)| + 1) ≤ c := le_max_right _ _
  have hbc_sum : (2 * N_t * (|Real.log (2 * N_t)| + 1)) * b_c +
      (2 * N_t * (|Real.log (2 * N_t)| + 1)) * b_r ≤
      (c / 2) * b_c + (c / 2) * b_r := by
    gcongr <;> linarith
  have hhalf_c : (c / 2) * b_c ≤ ((ε * (N_t + 1) * b_r) / 2) * b_c := by gcongr
  have hhalf_r : (c / 2) * b_r ≤ ((ε * (N_t + 1) * b_c) / 2) * b_r := by gcongr
  linarith

/-- For fixed `0 < N_t`, the ratio of vector FFT/IFFT and padding/unpadding work to local SBGEMV
work converges to `0` as `(b_r, b_c) → atTop ×ˢ atTop`. -/
theorem tendsto_fftVectorWork_div_sbgemv_atTop {N_t : ℝ} (hNt : 0 < N_t) :
    Filter.Tendsto
      (fun p : ℝ × ℝ ↦
        ((2 * p.2 * N_t * Real.log (2 * N_t) + 2 * p.1 * N_t * Real.log (2 * N_t)) +
          (2 * p.2 * N_t + 2 * p.1 * N_t)) / (p.1 * p.2 * (N_t + 1)))
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
  have hc_pos : 0 < 4 * N_t * (|Real.log (2 * N_t)| + 1) := by positivity
  have hupper : Filter.Tendsto
      (fun p : ℝ × ℝ ↦
        (2 * N_t * (|Real.log (2 * N_t)| + 1) / (N_t + 1)) * (1 / p.1 + 1 / p.2))
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
    have h1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ 1 / p.1) (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_fst
    have h2 : Filter.Tendsto (fun p : ℝ × ℝ ↦ 1 / p.2) (Filter.atTop ×ˢ Filter.atTop) (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_snd
    simpa using (tendsto_const_nhds (x := 2 * N_t * (|Real.log (2 * N_t)| + 1) / (N_t + 1))).mul
      (h1.add h2)
  have hlower : Filter.Tendsto
      (fun p : ℝ × ℝ ↦
        -(2 * N_t * (|Real.log (2 * N_t)| + 1) / (N_t + 1)) * (1 / p.1 + 1 / p.2))
      (Filter.atTop ×ˢ Filter.atTop) (nhds 0) := by
    simpa using hupper.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_ <;>
    filter_upwards [Filter.prod_mem_prod (Filter.eventually_ge_atTop (1 : ℝ))
      (Filter.eventually_ge_atTop (1 : ℝ))] with p hp
  · have hp1 : 0 < p.1 := zero_lt_one.trans_le hp.1
    have hp2 : 0 < p.2 := zero_lt_one.trans_le hp.2
    have hden_pos : 0 < p.1 * p.2 * (N_t + 1) := by positivity
    have hlog_ge : -|Real.log (2 * N_t)| ≤ Real.log (2 * N_t) := neg_abs_le _
    have hmul1 : -(2 * p.2 * N_t * |Real.log (2 * N_t)|) ≤ 2 * p.2 * N_t * Real.log (2 * N_t) := by
      have := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ 2 * p.2 * N_t)
      linarith
    have hmul2 : -(2 * p.1 * N_t * |Real.log (2 * N_t)|) ≤ 2 * p.1 * N_t * Real.log (2 * N_t) := by
      have := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ 2 * p.1 * N_t)
      linarith
    have hneg_add : -(2 * p.2 * N_t + 2 * p.1 * N_t) ≤ 2 * p.2 * N_t + 2 * p.1 * N_t := by
      have : 0 ≤ 2 * p.2 * N_t + 2 * p.1 * N_t := by positivity
      linarith
    have hnum_ge : -(2 * N_t * (|Real.log (2 * N_t)| + 1) * (p.1 + p.2)) ≤
        (2 * p.2 * N_t * Real.log (2 * N_t) + 2 * p.1 * N_t * Real.log (2 * N_t)) +
          (2 * p.2 * N_t + 2 * p.1 * N_t) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum_ge hden_pos.le
    refine le_trans ?_ hdiv
    have hp1_ne : p.1 ≠ 0 := hp1.ne'
    have hp2_ne : p.2 ≠ 0 := hp2.ne'
    have hnt1_ne : N_t + 1 ≠ 0 := by positivity
    apply le_of_eq
    field_simp
    ring
  · have hp1 : 0 < p.1 := zero_lt_one.trans_le hp.1
    have hp2 : 0 < p.2 := zero_lt_one.trans_le hp.2
    have hden_pos : 0 < p.1 * p.2 * (N_t + 1) := by positivity
    have hlog_le : Real.log (2 * N_t) ≤ |Real.log (2 * N_t)| := le_abs_self _
    have hnum_le : (2 * p.2 * N_t * Real.log (2 * N_t) + 2 * p.1 * N_t * Real.log (2 * N_t)) +
          (2 * p.2 * N_t + 2 * p.1 * N_t) ≤
        2 * N_t * (|Real.log (2 * N_t)| + 1) * (p.1 + p.2) := by
      have hmul1 : 2 * p.2 * N_t * Real.log (2 * N_t) ≤ 2 * p.2 * N_t * |Real.log (2 * N_t)| := by
        gcongr
      have hmul2 : 2 * p.1 * N_t * Real.log (2 * N_t) ≤ 2 * p.1 * N_t * |Real.log (2 * N_t)| := by
        gcongr
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum_le hden_pos.le
    refine hdiv.trans_eq ?_
    have hp1_ne : p.1 ≠ 0 := hp1.ne'
    have hp2_ne : p.2 ≠ 0 := hp2.ne'
    have hnt1_ne : N_t + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Exact nonzero block count in an `N_t × N_t` lower block-triangular matrix: there are
`N_t * (N_t + 1) / 2` index pairs `(i, j)` with `j ≤ i`, at least `N_t^2 / 2` in `ℝ`. -/
theorem card_lowerTriangular_pairs (N_t : ℕ) :
    (Finset.univ.filter (fun p : Fin N_t × Fin N_t ↦ p.2 ≤ p.1)).card * 2 = N_t * (N_t + 1) ∧
    (N_t : ℝ) ^ 2 / 2 ≤
      ((Finset.univ.filter (fun p : Fin N_t × Fin N_t ↦ p.2 ≤ p.1)).card : ℝ) := by
  let S₁ : Finset (Fin N_t × Fin N_t) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  let S₂ : Finset (Fin N_t × Fin N_t) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  have hS₂ : S₂.card = S₁.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun a _ b _ h ↦ Prod.swap_inj.mp h)
      (fun q hq ↦ ⟨q.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩,
        Prod.swap_swap q⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext p
    simp [S₁, S₂, le_total]
  have hinter : S₁ ∩ S₂ = Finset.univ.image (fun i : Fin N_t ↦ (i, i)) := by
    ext p
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨p.1, Prod.ext rfl (le_antisymm h2 h1)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨le_rfl, le_rfl⟩
  have hdiag : (S₁ ∩ S₂).card = N_t := by
    rw [hinter, Finset.card_image_of_injective _ fun i j h ↦ (Prod.ext_iff.mp h).1,
      Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_union_add_card_inter S₁ S₂
  rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag, hS₂] at hsum
  have hcard : S₁.card * 2 = N_t * (N_t + 1) := by nlinarith
  refine ⟨hcard, ?_⟩
  have hcast : (S₁.card : ℝ) * 2 = (N_t : ℝ) * ((N_t : ℝ) + 1) := by exact_mod_cast hcard
  nlinarith

/-- Along the time dimension `N_t → ∞`, the FFT-based matvec scaling `(2 * N_t * log (2 * N_t))`
is strictly asymptotically smaller than the dense block-lower-triangular scaling `(N_t^2 / 2)`. -/
theorem tendsto_fftTimeScale_div_denseTriangular_atTop :
    Filter.Tendsto (fun N_t : ℝ ↦ (2 * N_t * Real.log (2 * N_t)) / (N_t ^ 2 / 2))
      Filter.atTop (nhds 0) := by
  have hlog_div : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa [id_def] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2x : Filter.Tendsto (fun N_t : ℝ ↦ 2 * N_t) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop (by norm_num)
  have h8 : Filter.Tendsto (fun N_t : ℝ ↦ 8 * (Real.log (2 * N_t) / (2 * N_t)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul (hlog_div.comp h2x)
  refine h8.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with N_t hNt
  have hNt_ne : N_t ≠ 0 := hNt.ne'
  field_simp
  ring

/-- For any processor count `1 < p` (`p : ℕ`) and nonzero dimension ratio `l ≠ 0`, a square
integer grid `r * c = p` with `r = c` satisfies `p = r ^ 2` and never minimizes
`modCommCost p l` on `Set.Icc 1 p`. -/
theorem not_isMinOn_modCommCost_of_sq_grid {p r c : ℕ} (hp : 1 < p) (hrc : r * c = p)
    (hsq : r = c) {l : ℝ} (hl : l ≠ 0) :
    p = r ^ 2 ∧ ¬ IsMinOn (modCommCost (p : ℝ) l) (Set.Icc 1 (p : ℝ)) (r : ℝ) := by
  have hp_sq : p = r ^ 2 := by rw [← hrc, hsq, sq]
  refine ⟨hp_sq, fun hmin ↦ ?_⟩
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · simp at hp_sq
      omega
    · exact hpos
  have hr_le_p : r ≤ p := by rw [hp_sq, sq]; exact Nat.le_mul_self r
  have hr_mem : (r : ℝ) ∈ Set.Icc (1 : ℝ) (p : ℝ) :=
    ⟨by exact_mod_cast hr_pos, by exact_mod_cast hr_le_p⟩
  have hne : (r : ℝ) ≠ Real.sqrt (p : ℝ) :=
    ne_sqrt_of_isMinOn_modCommCost_ne_zero (by exact_mod_cast hp) hl hr_mem hmin
  have hsqrt : Real.sqrt (p : ℝ) = (r : ℝ) := by
    rw [show (p : ℝ) = ((r : ℝ) ^ 2) by exact_mod_cast hp_sq, Real.sqrt_sq (Nat.cast_nonneg r)]
  exact hne hsqrt.symm

/-! ### Multi-GPU benchmark witnesses and domain sharpness -/

/-- Active witness realizing the communication-cost reduction hypotheses on `p = 80` (`10 × 8`
grid) with `N_m = 10`, `N_d = 1000`, and `l = log₁₀(100) = 2`. -/
theorem commCost_reduction_witness :
    commCost 2000 10 1000 1 2 10 8 =
      1 * Real.log 80 + (8 * 2000 / 2) * modGridCost 10 1000 10 8 ∧
    modGridCost 10 1000 10 8 = 10 * modCommCost 80 2 10 := by
  have hl : (2 : ℝ) = Real.logb 10 (1000 / 10) := by
    have h100 : (1000 : ℝ) / 10 = (10 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h100, Real.logb_rpow (by norm_num) (by norm_num)]
  exact ⟨commCost_eq_add_mul_modGridCost 2000 10 1000 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    modGridCost_eq_mul_modCommCost (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hl⟩

/-- Concrete `p = 80` GPU grid benchmark witness contrasting `l = -2` (`rStar < √80`),
`l = 0` (`rStar = √80`), and `l = 2` (`√80 < rStar`). -/
theorem modCommCost_eighty_witness :
    ((∃! rStar, rStar ∈ Set.Icc (1 : ℝ) 80 ∧ IsMinOn (modCommCost 80 (-2)) (Set.Icc 1 80) rStar) ∧
      (∀ rStar ∈ Set.Icc (1 : ℝ) 80, IsMinOn (modCommCost 80 (-2)) (Set.Icc 1 80) rStar →
        rStar < Real.sqrt 80 ∧ rStar < 80 / rStar)) ∧
    ((∃! rStar, rStar ∈ Set.Icc (1 : ℝ) 80 ∧ IsMinOn (modCommCost 80 0) (Set.Icc 1 80) rStar) ∧
      IsMinOn (modCommCost 80 0) (Set.Icc 1 80) (Real.sqrt 80)) ∧
    ((∃! rStar, rStar ∈ Set.Icc (1 : ℝ) 80 ∧ IsMinOn (modCommCost 80 2) (Set.Icc 1 80) rStar) ∧
      (∀ rStar ∈ Set.Icc (1 : ℝ) 80, IsMinOn (modCommCost 80 2) (Set.Icc 1 80) rStar →
        Real.sqrt 80 < rStar ∧ 80 / rStar < rStar)) := by
  have hp1 : (1 : ℝ) ≤ 80 := by norm_num
  have hp_gt : (1 : ℝ) < 80 := by norm_num
  refine ⟨⟨existsUnique_isMinOn_modCommCost_Icc hp1 (-2), fun rStar hr hmin ↦
      ⟨lt_sqrt_of_isMinOn_modCommCost_neg hp_gt (by norm_num) hr hmin,
        lt_div_of_isMinOn_modCommCost_neg hp_gt (by norm_num) hr hmin⟩⟩,
    ⟨existsUnique_isMinOn_modCommCost_Icc hp1 0, isMinOn_modCommCost_sqrt_of_zero hp_gt⟩,
    ⟨existsUnique_isMinOn_modCommCost_Icc hp1 2, fun rStar hr hmin ↦
      ⟨sqrt_lt_of_isMinOn_modCommCost_pos hp_gt (by norm_num) hr hmin,
        div_lt_of_isMinOn_modCommCost_pos hp_gt (by norm_num) hr hmin⟩⟩⟩

/-- Concrete `p = 48` weak-scaling and SBGEMV witness (`b_r = 10`, `b_c = 20000`, `L < 1`):
`1 × 48` is the unique optimal weak-scaling grid and strictly beats `48 × 1` in both
normalized and unnormalized local communication cost, while the SBGEMV intensity equals
`10000 / 22001 < 1 / 2`. -/
theorem weakScaling_fortyEight_witness :
    (10 : ℝ) / 20000 < 1 ∧
    (∃! r, r ∈ Set.Icc (1 : ℝ) 48 ∧ IsMinOn (localModCommCost (10 / 20000)) (Set.Icc 1 48) r) ∧
    localModCommCost (10 / 20000) 1 < localModCommCost (10 / 20000) 48 ∧
    (20000 * Real.log 1 + 10 * Real.log (48 / 1) <
      20000 * Real.log 48 + 10 * Real.log (48 / 48)) ∧
    sbgemvArithIntensity 10 20000 = 10000 / 22001 ∧
    sbgemvArithIntensity 10 20000 < 1 / 2 := by
  have hL : (10 : ℝ) / 20000 < 1 := by norm_num
  have hp_gt : (1 : ℝ) < 48 := by norm_num
  have hlog : 0 < Real.log 48 := Real.log_pos hp_gt
  have hstrict : localModCommCost (10 / 20000) 1 < localModCommCost (10 / 20000) 48 :=
    strictMonoOn_localModCommCost hL zero_lt_one (zero_lt_one.trans hp_gt) hp_gt
  have hunnorm : 20000 * Real.log 1 + 10 * Real.log (48 / 1) <
      20000 * Real.log 48 + 10 * Real.log (48 / 48) := by
    simp only [Real.log_one, mul_zero, zero_add, div_one,
      div_self (by norm_num : (48 : ℝ) ≠ 0), add_zero]
    linarith
  have hai : sbgemvArithIntensity 10 20000 = 10000 / 22001 := by
    rw [sbgemvArithIntensity_eq (by norm_num) (by norm_num)]; norm_num
  exact ⟨hL, existsUnique_isMinOn_localModCommCost_lt_one hL (by norm_num), hstrict, hunnorm, hai,
    sbgemvArithIntensity_lt_half (by norm_num) (by norm_num)⟩

/-- Active non-tautology witness for the `L > 1` regime (`L = 2`) where `48 × 1` strictly beats
`1 × 48` (direction opposite to `L < 1`), together with an explicit positive finite-block
SBGEMV arithmetic intensity strictly between `0` and `1 / 2`. -/
theorem localModCommCost_two_reversal_witness :
    localModCommCost 2 48 < localModCommCost 2 1 ∧
    (0 < sbgemvArithIntensity 1 1 ∧ sbgemvArithIntensity 1 1 = 1 / 6 ∧
      sbgemvArithIntensity 1 1 < 1 / 2) := by
  have hrev : localModCommCost 2 48 < localModCommCost 2 1 :=
    strictAntiOn_localModCommCost (by norm_num) zero_lt_one (by norm_num) (by norm_num)
  have hai : sbgemvArithIntensity 1 1 = 1 / 6 := by
    rw [sbgemvArithIntensity_eq one_pos one_pos]; norm_num
  exact ⟨hrev, sbgemvArithIntensity_pos one_pos one_pos, hai,
    sbgemvArithIntensity_lt_half one_pos one_pos⟩

/-- Counterexample distinguishing column-wise from row-wise broadcast logarithms on a `4 × 1`
processor grid (`r = 4`, `c = 1`, `N_t = 1`, `N_m = 1`, `N_d = 4`, `ell = 1`, `beta = 1`, giving
local block dimensions `b_c = 1` and `b_r = 1`): using `Real.log c` in the forward broadcast term
vanishes identically (`= 0`), whereas `commCost 1 1 4 1 1 4 1 = 9 * Real.log 4 > 0`. -/
theorem commCost_four_one_pos_of_log_col_zero :
    ((1 : ℝ) + 8 * 1 * (1 / 1) / 1) * Real.log 1 +
        ((1 : ℝ) + 8 * 1 * (4 / 4) / 1) * Real.log 1 = 0 ∧
      commCost 1 1 4 1 1 4 1 = 9 * Real.log 4 ∧
      (0 : ℝ) < commCost 1 1 4 1 1 4 1 := by
  rw [commCost_def]
  have hlog : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨by simp, ?_, ?_⟩
  · simp only [Real.log_one, mul_zero, add_zero]
    norm_num
  · simp only [Real.log_one, mul_zero, add_zero]
    positivity

end Papers.arxiv_2407_13066
