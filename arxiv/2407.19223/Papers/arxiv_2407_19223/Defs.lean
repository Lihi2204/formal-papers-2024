module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iaroslav V. Blagouchine, "On a
   generalization of Watson's trigonometric sum (on Dowker's sum of order one half)",
   arXiv:2407.19223, https://arxiv.org/abs/2407.19223, DOI:
   https://doi.org/10.5281/zenodo.15091086. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Definitions and Core Algebraic API for Generalized Watson Trigonometric Sums

This module defines the finite cosecant and exponential sums, cotangent derivative terms,
asymptotic bound corrections, and harmonic approximation functions studied in Blagouchine's paper on
generalized Watson trigonometric sums (Dowker sums of order one half), together with their
same-file algebraic, boundary, symmetry, periodicity, and dyadic-splitting APIs.

## Main declarations

* `watsonSum`, `watsonSum_def`, `watsonSum_zero`,
  `watsonSum_one`, `watsonSum_two`, `sin_pi_mul_div_pos`,
  `watsonSum_nonneg`, `watsonSum_pos`: Watson's cosecant sum $S_n$.
* `genWatsonSum`, `genWatsonSum_def`,
  `genWatsonSum_natCast_apply`, `genWatsonSum_zero_left`,
  `genWatsonSum_one_left`, `genWatsonSum_two_one`,
  `genWatsonSum_zero`, `genWatsonSum_neg`,
  `genWatsonSum_add_int_mul`, `genWatsonSum_add_self`,
  `genWatsonSum_int_mul`, `genWatsonSum_emod`,
  `genWatsonSum_sub_self`, `genWatsonSum_nat_sub`,
  `abs_genWatsonSum_le_watsonSum`, `genWatsonSum_le_watsonSum`:
  generalized Watson sum $C_n(\nu)$, periodicity, reflection symmetry, and Watson domination.
* `altWatsonSum`, `altWatsonSum_def`, `altWatsonSum_zero`,
  `altWatsonSum_one`, `altWatsonSum_two`,
  `altWatsonSum_odd_eq_zero`, `altWatsonSum_two_mul_sub_one`,
  `genWatsonSum_two_mul_half`, `watsonSum_two_mul_sub_two_mul`:
  alternating Watson sum $C_n$, odd-$n$ vanishing, midpoint evaluation $C_{2m}(m) = -C_{2m}$, and
  dyadic identity $S_{2m} - 2 S_m = C_{2m}$.
* `polyaVinogradovTrigSum`, `polyaVinogradovTrigSum_def`,
  `polyaVinogradovTrigSum_zero_left`, `polyaVinogradovTrigSum_one_left`,
  `polyaVinogradovTrigSum_zero_right`, `polyaVinogradovTrigSum_indep_m`,
  `polyaVinogradovTrigSum_eq_sum_abs_sin_div_sin`,
  `polyaVinogradovTrigSum_add_nat_mul`: trigonometric Pólya–Vinogradov sum $f(n, k)$,
  shift invariance in $m$, closed inner geometric evaluation, and $n$-periodicity in $k$.
* `cotOddDeriv`, `cotOddDeriv_def`,
  `lowerBoundTermA`, `lowerBoundTermA_def`,
  `lowerBoundTermA_neg`, `lowerBoundTermA_sub_self`,
  `lowerBoundTermA_lt_zero`, `upperBoundTermB`,
  `upperBoundTermB_def`, `upperBoundTermB_sub_lowerBoundTermA`,
  `upperBoundTermB_neg`, `upperBoundTermB_sub_self`,
  `lowerBoundTermA_lt_upperBoundTermB`, `simpleApprox`,
  `simpleApprox_def`, `simpleApprox_eq_add_lowerBoundTermA`,
  `errApproxF`, `errApproxF_def`, `errApproxG`,
  `errApproxG_def`, `errApproxF_eq_errApproxG_add`: scaled odd cotangent
  derivatives $\mathscr{H}_{2r-1}(x)$, sharp bound terms $A(n, \nu)$ and $B(n, \nu)$, three-term
  approximation, and harmonic error coefficients $f(\nu)$ and $g(\nu)$.

## Source correspondence

* `article.tex`:
  - `\label{984ycbn492}`: `watsonSum`, `watsonSum_def`,
    `watsonSum_two`, `watsonSum_pos`.
  - `\label{984ycbn492v3}`, `\label{9348yb394y}`: `genWatsonSum`,
    `genWatsonSum_def`, `genWatsonSum_zero`,
    `genWatsonSum_add_int_mul`, `genWatsonSum_int_mul`,
    `genWatsonSum_emod`.
  - `\label{984ycbn492v4}`: `altWatsonSum`, `altWatsonSum_def`,
    `altWatsonSum_two`, `genWatsonSum_two_mul_half`,
    `watsonSum_two_mul_sub_two_mul`.
  - `\label{08undx3409}`: `polyaVinogradovTrigSum`,
    `polyaVinogradovTrigSum_def`, `polyaVinogradovTrigSum_indep_m`,
    `polyaVinogradovTrigSum_eq_sum_abs_sin_div_sin`,
    `polyaVinogradovTrigSum_add_nat_mul`.
  - `\label{39ufif}`: `genWatsonSum_sub_self`, `genWatsonSum_nat_sub`,
    `altWatsonSum_odd_eq_zero`, `altWatsonSum_two_mul_sub_one`.
  - `\label{98743cb38}`: `abs_genWatsonSum_le_watsonSum`,
    `genWatsonSum_le_watsonSum`.
  - `\label{93402s}`: `cotOddDeriv`, `cotOddDeriv_def`.
  - `\label{ejbhw082}`: `lowerBoundTermA`, `lowerBoundTermA_def`,
    `upperBoundTermB`, `upperBoundTermB_def`,
    `upperBoundTermB_sub_lowerBoundTermA`,
    `lowerBoundTermA_lt_upperBoundTermB`.
  - `\label{lk7d3mf4}`, `\label{lk7d3mf5v2}`: `simpleApprox`,
    `errApproxF`, `errApproxG`,
    `errApproxF_eq_errApproxG_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19223

/-! ### Watson's trigonometric sum `S_n` -/

/-- Watson's trigonometric sum `S_n = ∑_{l=1}^{n-1} csc (π l / n)`. -/
noncomputable def watsonSum (n : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (n - 1), (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹

/-- Definitional unfolding of `watsonSum`. -/
theorem watsonSum_def (n : ℕ) :
    watsonSum n = ∑ l ∈ Finset.Icc 1 (n - 1), (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ := by
  rfl

/-- At `n = 0`, `watsonSum 0 = 0` because the index range `Icc 1 0` is empty. -/
@[simp, grind =]
theorem watsonSum_zero : watsonSum 0 = 0 := by
  simp [watsonSum_def]

/-- At `n = 1`, `watsonSum 1 = 0` because the index range `Icc 1 0` is empty. -/
@[simp, grind =]
theorem watsonSum_one : watsonSum 1 = 0 := by
  simp [watsonSum_def]

/-- At `n = 2`, `watsonSum 2 = 1` (`csc (π / 2) = 1`). -/
@[simp, grind =]
theorem watsonSum_two : watsonSum 2 = 1 := by
  rw [watsonSum_def, show (2 : ℕ) - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton]
  norm_num [Real.sin_pi_div_two]

/-- For `1 ≤ l` and `l ≤ n - 1`, the cosecant denominator `sin (π l / n)` is strictly positive. -/
theorem sin_pi_mul_div_pos {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n - 1) :
    0 < Real.sin (Real.pi * (l : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega : 0 < n)
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega : 0 < l)
  have hln_lt : (l : ℝ) < n := by exact_mod_cast (by omega : l < n)
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hn_pos]
  exact mul_lt_mul_of_pos_left hln_lt Real.pi_pos

/-- `watsonSum n` is nonnegative for every `n : ℕ`. -/
theorem watsonSum_nonneg (n : ℕ) : 0 ≤ watsonSum n := by
  rw [watsonSum_def]
  refine Finset.sum_nonneg fun l hl ↦ ?_
  obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
  exact inv_nonneg.mpr (sin_pi_mul_div_pos hl1 hln).le

/-- For `n ≥ 2`, Watson's cosecant sum `S_n` is strictly positive. -/
theorem watsonSum_pos {n : ℕ} (hn : 2 ≤ n) : 0 < watsonSum n := by
  rw [watsonSum_def]
  refine Finset.sum_pos (fun l hl ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
  exact inv_pos.mpr (sin_pi_mul_div_pos hl1 hln)

/-! ### Generalized Watson / half-order Dowker sum `C_n(ν)` -/

/-- Generalized Watson / half-order Dowker trigonometric sum
`C_n(ν) = ∑_{l=1}^{n-1} cos (2 π ν l / n) csc (π l / n)` for `n : ℕ` and `ν : ℤ`. -/
noncomputable def genWatsonSum (n : ℕ) (ν : ℤ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (n - 1),
    Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
      (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹

/-- Definitional unfolding of `genWatsonSum`. -/
theorem genWatsonSum_def (n : ℕ) (ν : ℤ) :
    genWatsonSum n ν =
      ∑ l ∈ Finset.Icc 1 (n - 1),
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
          (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ := by
  rfl

/-- Cast specialization of `genWatsonSum` at a natural-number parameter `(ν : ℕ)`. -/
theorem genWatsonSum_natCast_apply (n ν : ℕ) :
    genWatsonSum n (ν : ℤ) =
      ∑ l ∈ Finset.Icc 1 (n - 1),
        Real.cos (2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) *
          (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ := by
  simp [genWatsonSum_def]

/-- At `n = 0`, `genWatsonSum 0 ν = 0` for every `ν : ℤ`. -/
@[simp, grind =]
theorem genWatsonSum_zero_left (ν : ℤ) : genWatsonSum 0 ν = 0 := by
  simp [genWatsonSum_def]

/-- At `n = 1`, `genWatsonSum 1 ν = 0` for every `ν : ℤ`. -/
@[simp, grind =]
theorem genWatsonSum_one_left (ν : ℤ) : genWatsonSum 1 ν = 0 := by
  simp [genWatsonSum_def]

/-- Concrete value `C_2(1) = -1`. -/
@[simp, grind =]
theorem genWatsonSum_two_one : genWatsonSum 2 1 = -1 := by
  rw [genWatsonSum_def, show (2 : ℕ) - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton]
  norm_num [Real.sin_pi_div_two, Real.cos_pi]

/-- At `ν = 0`, `C_n(0)` coincides with Watson's cosecant sum `S_n`. -/
@[simp, grind =]
theorem genWatsonSum_zero (n : ℕ) : genWatsonSum n 0 = watsonSum n := by
  simp [genWatsonSum_def, watsonSum_def]

/-- Even parity `C_n(-ν) = C_n(ν)` in the discrete frequency parameter `ν`. -/
@[simp, grind =]
theorem genWatsonSum_neg (n : ℕ) (ν : ℤ) : genWatsonSum n (-ν) = genWatsonSum n ν := by
  rw [genWatsonSum_def, genWatsonSum_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Int.cast_neg,
    show 2 * Real.pi * -(ν : ℝ) * (l : ℝ) / (n : ℝ) =
      -(2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ)) by ring,
    Real.cos_neg]

/-- Periodicity `C_n(ν + m n) = C_n(ν)` for all `n : ℕ` and `ν, m : ℤ`. -/
theorem genWatsonSum_add_int_mul (n : ℕ) (ν m : ℤ) :
    genWatsonSum n (ν + m * (n : ℤ)) = genWatsonSum n ν := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [genWatsonSum_def, genWatsonSum_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    rw [show 2 * Real.pi * (((ν + m * (n : ℤ) : ℤ) : ℝ)) * (l : ℝ) / (n : ℝ) =
        2 * Real.pi * (ν : ℝ) * (l : ℝ) / (n : ℝ) +
          ((m * (l : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; field_simp [hnR]]
    exact Real.cos_add_int_mul_two_pi _ (m * (l : ℤ))

/-- Single-period shift `C_n(ν + n) = C_n(ν)`. -/
theorem genWatsonSum_add_self (n : ℕ) (ν : ℤ) :
    genWatsonSum n (ν + (n : ℤ)) = genWatsonSum n ν := by
  simpa using genWatsonSum_add_int_mul n ν 1

/-- At integer multiples of `n`, `C_n(m n) = S_n`. -/
theorem genWatsonSum_int_mul (n : ℕ) (m : ℤ) :
    genWatsonSum n (m * (n : ℤ)) = watsonSum n := by
  simpa using genWatsonSum_add_int_mul n 0 m

/-- Modular reduction `C_n(ν % n) = C_n(ν)` for all `n : ℕ` and `ν : ℤ`. -/
theorem genWatsonSum_emod (n : ℕ) (ν : ℤ) :
    genWatsonSum n (ν % (n : ℤ)) = genWatsonSum n ν := by
  have hmod : ν % (n : ℤ) + (ν / (n : ℤ)) * (n : ℤ) = ν := by
    linarith [Int.emod_add_mul_ediv ν (n : ℤ), mul_comm (n : ℤ) (ν / (n : ℤ))]
  conv_rhs => rw [← hmod]
  exact (genWatsonSum_add_int_mul n (ν % (n : ℤ)) (ν / (n : ℤ))).symm

/-- Reflection symmetry `C_n(n - ν) = C_n(ν)` for all `n : ℕ` and `ν : ℤ`. -/
theorem genWatsonSum_sub_self (n : ℕ) (ν : ℤ) :
    genWatsonSum n ((n : ℤ) - ν) = genWatsonSum n ν := by
  rw [show (n : ℤ) - ν = -ν + 1 * (n : ℤ) by ring, genWatsonSum_add_int_mul, genWatsonSum_neg]

/-- Natural-subtraction reflection `C_n(n - ν) = C_n(ν)` when `ν ≤ n`. -/
theorem genWatsonSum_nat_sub {n ν : ℕ} (hν : ν ≤ n) :
    genWatsonSum n ((n - ν : ℕ) : ℤ) = genWatsonSum n (ν : ℤ) := by
  rw [Int.ofNat_sub hν, genWatsonSum_sub_self]

/-- Triangle-inequality bound `|C_n(ν)| ≤ S_n` for all `n : ℕ` and `ν : ℤ`. -/
theorem abs_genWatsonSum_le_watsonSum (n : ℕ) (ν : ℤ) :
    |genWatsonSum n ν| ≤ watsonSum n := by
  rw [genWatsonSum_def, watsonSum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl ↦ ?_)
  obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
  have hinv_pos : 0 < (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ :=
    inv_pos.mpr (sin_pi_mul_div_pos hl1 hln)
  rw [abs_mul, abs_of_pos hinv_pos]
  exact mul_le_of_le_one_left hinv_pos.le (Real.abs_cos_le_one _)

/-- Upper bound `C_n(ν) ≤ S_n` for all `n : ℕ` and `ν : ℤ`. -/
theorem genWatsonSum_le_watsonSum (n : ℕ) (ν : ℤ) :
    genWatsonSum n ν ≤ watsonSum n :=
  (le_abs_self _).trans (abs_genWatsonSum_le_watsonSum n ν)

/-! ### Alternating Watson sum `C_n` and dyadic identities -/

/-- The alternating Watson trigonometric sum `C_n = ∑_{l=1}^{n-1} (-1)^(l + 1) csc (π l / n)`. -/
noncomputable def altWatsonSum (n : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (n - 1), (-1 : ℝ) ^ (l + 1) * (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹

/-- Definitional unfolding of `altWatsonSum`. -/
theorem altWatsonSum_def (n : ℕ) :
    altWatsonSum n =
      ∑ l ∈ Finset.Icc 1 (n - 1),
        (-1 : ℝ) ^ (l + 1) * (Real.sin (Real.pi * (l : ℝ) / (n : ℝ)))⁻¹ := by
  rfl

/-- At `n = 0`, `altWatsonSum 0 = 0`. -/
@[simp, grind =]
theorem altWatsonSum_zero : altWatsonSum 0 = 0 := by
  simp [altWatsonSum_def]

/-- At `n = 1`, `altWatsonSum 1 = 0`. -/
@[simp, grind =]
theorem altWatsonSum_one : altWatsonSum 1 = 0 := by
  simp [altWatsonSum_def]

/-- At `n = 2`, `altWatsonSum 2 = 1` (`(-1)^2 csc (π / 2) = 1`). -/
@[simp, grind =]
theorem altWatsonSum_two : altWatsonSum 2 = 1 := by
  rw [altWatsonSum_def, show (2 : ℕ) - 1 = 1 from rfl, Finset.Icc_self, Finset.sum_singleton]
  norm_num [Real.sin_pi_div_two]

/-- For every odd `n`, the alternating cosecant sum `C_n` vanishes by reflection `l ↦ n - l`. -/
theorem altWatsonSum_odd_eq_zero {n : ℕ} (hn : Odd n) : altWatsonSum n = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hn_pos : (0 : ℝ) < (2 * k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have href : altWatsonSum (2 * k + 1) = -altWatsonSum (2 * k + 1) := by
      rw [altWatsonSum_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun l _ ↦ 2 * k + 1 - l)
        (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_) (fun l hl ↦ ?_) (fun l hl ↦ ?_)
      · obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · obtain ⟨_, h1⟩ := Finset.mem_Icc.mp hl₁
        obtain ⟨_, h2⟩ := Finset.mem_Icc.mp hl₂
        omega
      · obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
        exact ⟨2 * k + 1 - l, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
        have hle : l ≤ 2 * k + 1 := by omega
        have hsin : Real.sin (Real.pi * ((2 * k + 1 - l : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) =
            Real.sin (Real.pi * (l : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) := by
          rw [Nat.cast_sub hle,
            show Real.pi * (((2 * k + 1 : ℕ) : ℝ) - (l : ℝ)) / ((2 * k + 1 : ℕ) : ℝ) =
              Real.pi - Real.pi * (l : ℝ) / ((2 * k + 1 : ℕ) : ℝ) by
              field_simp [hn_pos.ne'],
            Real.sin_pi_sub]
        have hsign : (-1 : ℝ) ^ (2 * k + 1 - l + 1) = -((-1 : ℝ) ^ (l + 1)) := by
          have hsum : (2 * k + 1 - l + 1) + (l + 1) = 2 * (k + 1) + 1 := by omega
          have hprod : (-1 : ℝ) ^ (2 * k + 1 - l + 1) * (-1 : ℝ) ^ (l + 1) = -1 := by
            rw [← pow_add, hsum, pow_succ, pow_mul]; norm_num
          have hsq : (-1 : ℝ) ^ (l + 1) * (-1 : ℝ) ^ (l + 1) = 1 := by
            rw [← mul_pow]; norm_num
          calc
            (-1 : ℝ) ^ (2 * k + 1 - l + 1)
              = (-1 : ℝ) ^ (2 * k + 1 - l + 1) *
                  ((-1 : ℝ) ^ (l + 1) * (-1 : ℝ) ^ (l + 1)) := by rw [hsq, mul_one]
            _ = ((-1 : ℝ) ^ (2 * k + 1 - l + 1) * (-1 : ℝ) ^ (l + 1)) *
                  (-1 : ℝ) ^ (l + 1) := by ring
            _ = -((-1 : ℝ) ^ (l + 1)) := by rw [hprod, neg_one_mul]
        rw [hsin, hsign]; ring
    linarith

/-- Odd-index specialization `C_{2m - 1} = 0` for `m ≥ 1`. -/
theorem altWatsonSum_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) : altWatsonSum (2 * m - 1) = 0 :=
  altWatsonSum_odd_eq_zero ⟨m - 1, by omega⟩

/-- Midpoint evaluation `C_{2m}(m) = -C_{2m}` for all `m : ℕ`. -/
theorem genWatsonSum_two_mul_half (m : ℕ) :
    genWatsonSum (2 * m) (m : ℤ) = -altWatsonSum (2 * m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    rw [genWatsonSum_def, altWatsonSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have harg : 2 * Real.pi * ((m : ℤ) : ℝ) * (l : ℝ) / ((2 * m : ℕ) : ℝ) = (l : ℝ) * Real.pi := by
      push_cast; field_simp [hmR]
    rw [harg, Real.cos_nat_mul_pi, pow_succ (-1 : ℝ)]
    ring

/-- Dyadic splitting identity `S_{2m} - 2 S_m = C_{2m}` for every `m ≥ 1`. -/
theorem watsonSum_two_mul_sub_two_mul {m : ℕ} (hm : 1 ≤ m) :
    watsonSum (2 * m) - 2 * watsonSum m = altWatsonSum (2 * m) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  suffices hdiff : watsonSum (2 * m) - altWatsonSum (2 * m) = 2 * watsonSum m by linarith
  rw [watsonSum_def, altWatsonSum_def, watsonSum_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hterm (l : ℕ) :
      (Real.sin (Real.pi * (l : ℝ) / ((2 * m : ℕ) : ℝ)))⁻¹ -
        (-1 : ℝ) ^ (l + 1) * (Real.sin (Real.pi * (l : ℝ) / ((2 * m : ℕ) : ℝ)))⁻¹ =
      (1 - (-1 : ℝ) ^ (l + 1)) * (Real.sin (Real.pi * (l : ℝ) / ((2 * m : ℕ) : ℝ)))⁻¹ := by ring
  simp_rw [hterm]
  have hfilter :
      (∑ l ∈ Finset.Icc 1 (2 * m - 1),
          (1 - (-1 : ℝ) ^ (l + 1)) * (Real.sin (Real.pi * (l : ℝ) / ((2 * m : ℕ) : ℝ)))⁻¹) =
        ∑ l ∈ (Finset.Icc 1 (2 * m - 1)).filter Even,
          (1 - (-1 : ℝ) ^ (l + 1)) * (Real.sin (Real.pi * (l : ℝ) / ((2 * m : ℕ) : ℝ)))⁻¹ := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun l hl hneven ↦ ?_).symm
    rw [Finset.mem_filter] at hneven
    have hodd : Odd l := Nat.not_even_iff_odd.mp (fun he ↦ hneven ⟨hl, he⟩)
    obtain ⟨j, rfl⟩ := hodd
    have hpow : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]; norm_num
    rw [hpow, sub_self, zero_mul]
  rw [hfilter]
  symm
  refine Finset.sum_bij (fun j _ ↦ 2 * j)
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ by omega) (fun l hl ↦ ?_) (fun j _ ↦ ?_)
  · obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
  · obtain ⟨hl_mem, ⟨j, rfl⟩⟩ := Finset.mem_filter.mp hl
    obtain ⟨hl1, hlm⟩ := Finset.mem_Icc.mp hl_mem
    exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · have hpow : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hsin : Real.pi * ((2 * j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = Real.pi * (j : ℝ) / (m : ℝ) := by
      push_cast; field_simp [hmR]
    rw [hpow, hsin]; ring

/-! ### Trigonometric Pólya–Vinogradov sum `f(n, k)` -/

/-- The trigonometric Pólya–Vinogradov sum
`f(n, k) = ∑_{l=1}^{n-1} ‖∑_{r=m}^{m+k-1} exp (2 π i l r / n)‖`. -/
noncomputable def polyaVinogradovTrigSum (n m k : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 (n - 1),
    ‖∑ r ∈ Finset.Ico m (m + k),
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) / (n : ℂ))‖

/-- Definitional unfolding of `polyaVinogradovTrigSum`. -/
theorem polyaVinogradovTrigSum_def (n m k : ℕ) :
    polyaVinogradovTrigSum n m k =
      ∑ l ∈ Finset.Icc 1 (n - 1),
        ‖∑ r ∈ Finset.Ico m (m + k),
          Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (r : ℂ) / (n : ℂ))‖ := by
  rfl

/-- At `n = 0`, `polyaVinogradovTrigSum 0 m k = 0`. -/
@[simp, grind =]
theorem polyaVinogradovTrigSum_zero_left (m k : ℕ) : polyaVinogradovTrigSum 0 m k = 0 := by
  simp [polyaVinogradovTrigSum_def]

/-- At `n = 1`, `polyaVinogradovTrigSum 1 m k = 0`. -/
@[simp, grind =]
theorem polyaVinogradovTrigSum_one_left (m k : ℕ) : polyaVinogradovTrigSum 1 m k = 0 := by
  simp [polyaVinogradovTrigSum_def]

/-- At `k = 0`, `polyaVinogradovTrigSum n m 0 = 0`. -/
@[simp, grind =]
theorem polyaVinogradovTrigSum_zero_right (n m : ℕ) : polyaVinogradovTrigSum n m 0 = 0 := by
  simp [polyaVinogradovTrigSum_def]

/-- Independence of `polyaVinogradovTrigSum n m k` from the starting shift `m : ℕ`. -/
theorem polyaVinogradovTrigSum_indep_m (n m k : ℕ) :
    polyaVinogradovTrigSum n m k = polyaVinogradovTrigSum n 0 k := by
  rw [polyaVinogradovTrigSum_def, polyaVinogradovTrigSum_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    zero_add, Nat.sub_zero]
  have hsplit (j : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * ((m + j : ℕ) : ℂ) / (n : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (m : ℂ) / (n : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (j : ℂ) / (n : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hzero (j : ℕ) : ((0 + j : ℕ) : ℂ) = (j : ℂ) := by simp
  simp_rw [hsplit, hzero, ← Finset.mul_sum, norm_mul]
  have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (m : ℂ) / (n : ℂ))‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * (m : ℂ) / (n : ℂ) =
        (((2 * Real.pi * (l : ℝ) * (m : ℝ) / (n : ℝ) : ℝ)) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hunit, one_mul]

private lemma cexp_two_mul_I_sub_one (θ : ℝ) :
    Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin θ : ℂ)) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have h1 : (((2 * θ : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  rw [h1, Complex.exp_add]
  have hmul :
      Complex.exp ((θ : ℂ) * Complex.I) *
          (2 * Complex.I *
            ((Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.I / 2)) =
        (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) -
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) *
          Complex.I ^ 2 := by
    ring
  rw [hmul, mul_comm (Complex.exp (-(θ : ℂ) * Complex.I)), h2, Complex.I_sq]
  ring

/-- Closed evaluation of the inner geometric progression in `polyaVinogradovTrigSum`:
`f(n, k) = ∑_{l=1}^{n-1} |sin (π l k / n)| / sin (π l / n)`. -/
theorem polyaVinogradovTrigSum_eq_sum_abs_sin_div_sin (n m k : ℕ) :
    polyaVinogradovTrigSum n m k =
      ∑ l ∈ Finset.Icc 1 (n - 1),
        |Real.sin (Real.pi * (l : ℝ) * (k : ℝ) / (n : ℝ))| /
          Real.sin (Real.pi * (l : ℝ) / (n : ℝ)) := by
  rw [polyaVinogradovTrigSum_indep_m, polyaVinogradovTrigSum_def]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
  have hsin_pos : 0 < Real.sin (Real.pi * (l : ℝ) / (n : ℝ)) := sin_pi_mul_div_pos hl1 hln
  let α : ℝ := Real.pi * (l : ℝ) / (n : ℝ)
  let q : ℂ := Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I)
  rw [Finset.sum_Ico_eq_sum_range, zero_add, Nat.sub_zero]
  have hpow (j : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * ((0 + j : ℕ) : ℂ) / (n : ℂ)) = q ^ j := by
    dsimp only [q, α]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  have hq1_eq : q - 1 = Complex.exp ((α : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin α : ℂ)) :=
    cexp_two_mul_I_sub_one α
  have hqk_eq : q ^ k - 1 =
      Complex.exp (((k : ℝ) * α : ℝ) * Complex.I) *
        (2 * Complex.I * (Real.sin ((k : ℝ) * α) : ℂ)) := by
    have hqk : q ^ k = Complex.exp (((2 * ((k : ℝ) * α) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hqk, cexp_two_mul_I_sub_one ((k : ℝ) * α)]
  have hq_ne1 : q ≠ 1 := by
    intro hq1
    have h0 : q - 1 = 0 := sub_eq_zero.mpr hq1
    rw [hq1_eq] at h0
    rcases mul_eq_zero.mp h0 with hexp0 | hmul0
    · exact Complex.exp_ne_zero _ hexp0
    · rcases mul_eq_zero.mp hmul0 with h2I0 | hsin0
      · exact mul_ne_zero two_ne_zero Complex.I_ne_zero h2I0
      · exact hsin_pos.ne' (Complex.ofReal_eq_zero.mp hsin0)
  rw [geom_sum_eq hq_ne1, hqk_eq, hq1_eq, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsin_pos]
  dsimp only [α]
  rw [show (k : ℝ) * (Real.pi * (l : ℝ) / (n : ℝ)) = Real.pi * (l : ℝ) * (k : ℝ) / (n : ℝ) by ring]
  field_simp [hsin_pos.ne']

/-- Periodicity `f(n, k + q n) = f(n, k)` in the length parameter `k` modulo `n`. -/
theorem polyaVinogradovTrigSum_add_nat_mul (n m k q : ℕ) :
    polyaVinogradovTrigSum n m (k + q * n) = polyaVinogradovTrigSum n m k := by
  rw [polyaVinogradovTrigSum_eq_sum_abs_sin_div_sin, polyaVinogradovTrigSum_eq_sum_abs_sin_div_sin]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  rw [show Real.pi * (l : ℝ) * ((k + q * n : ℕ) : ℝ) / (n : ℝ) =
      Real.pi * (l : ℝ) * (k : ℝ) / (n : ℝ) + ((l * q : ℕ) : ℝ) * Real.pi by
      push_cast; field_simp [hn0],
    Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-! ### Cotangent derivative, asymptotic bound terms, and harmonic approximations -/

/-- Scaled odd cotangent derivative
`ℋ_{2 r - 1}(x) = (d^{2 r - 1} / dφ^{2 r - 1} cot φ)|_{φ = π x}`. -/
noncomputable def cotOddDeriv (r : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv (2 * r - 1) Real.cot (Real.pi * x)

/-- Definitional unfolding of `cotOddDeriv`. -/
theorem cotOddDeriv_def (r : ℕ) (x : ℝ) :
    cotOddDeriv r x = iteratedDeriv (2 * r - 1) Real.cot (Real.pi * x) := by
  rfl

/-- First-order lower asymptotic correction
`A(n, ν) = -(π / (12 n)) csc² (π ν / n)`. -/
noncomputable def lowerBoundTermA (n : ℕ) (ν : ℤ) : ℝ :=
  -Real.pi / (12 * (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹

/-- Definitional unfolding of `lowerBoundTermA`. -/
theorem lowerBoundTermA_def (n : ℕ) (ν : ℤ) :
    lowerBoundTermA n ν =
      -Real.pi / (12 * (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹ := by
  rfl

/-- Even parity `A(n, -ν) = A(n, ν)`. -/
@[simp, grind =]
theorem lowerBoundTermA_neg (n : ℕ) (ν : ℤ) :
    lowerBoundTermA n (-ν) = lowerBoundTermA n ν := by
  rw [lowerBoundTermA_def, lowerBoundTermA_def, Int.cast_neg,
    show Real.pi * -(ν : ℝ) / (n : ℝ) = -(Real.pi * (ν : ℝ) / (n : ℝ)) by ring,
    Real.sin_neg, neg_sq]

/-- Reflection symmetry `A(n, n - ν) = A(n, ν)`. -/
theorem lowerBoundTermA_sub_self (n : ℕ) (ν : ℤ) :
    lowerBoundTermA n ((n : ℤ) - ν) = lowerBoundTermA n ν := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [lowerBoundTermA_def]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [lowerBoundTermA_def, lowerBoundTermA_def, Int.cast_sub, Int.cast_natCast,
      show Real.pi * ((n : ℝ) - (ν : ℝ)) / (n : ℝ) =
        Real.pi - Real.pi * (ν : ℝ) / (n : ℝ) by field_simp [hnR],
      Real.sin_pi_sub]

/-- Strict negativity `A(n, ν) < 0` when `1 ≤ ν ≤ n - 1`. -/
theorem lowerBoundTermA_lt_zero {n ν : ℕ} (hν1 : 1 ≤ ν) (hνn : ν ≤ n - 1) :
    lowerBoundTermA n (ν : ℤ) < 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) := sin_pi_mul_div_pos hν1 hνn
  rw [lowerBoundTermA_def, Int.cast_natCast, neg_div, neg_mul]
  exact neg_lt_zero.mpr (by positivity)

/-- Third-order upper asymptotic correction
`B(n, ν) = A(n, ν) + (7 π³ / (1440 n³)) (1 + 2 cos² (π ν / n)) csc⁴ (π ν / n)`. -/
noncomputable def upperBoundTermB (n : ℕ) (ν : ℤ) : ℝ :=
  lowerBoundTermA n ν +
    7 * Real.pi ^ 3 / (1440 * (n : ℝ) ^ 3) *
      (1 + 2 * Real.cos (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2) *
      (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 4)⁻¹

/-- Definitional unfolding of `upperBoundTermB`. -/
theorem upperBoundTermB_def (n : ℕ) (ν : ℤ) :
    upperBoundTermB n ν =
      lowerBoundTermA n ν +
        7 * Real.pi ^ 3 / (1440 * (n : ℝ) ^ 3) *
          (1 + 2 * Real.cos (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2) *
          (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 4)⁻¹ := by
  rfl

/-- Exact gap `B(n, ν) - A(n, ν)` between the upper and lower asymptotic corrections. -/
theorem upperBoundTermB_sub_lowerBoundTermA (n : ℕ) (ν : ℤ) :
    upperBoundTermB n ν - lowerBoundTermA n ν =
      7 * Real.pi ^ 3 / (1440 * (n : ℝ) ^ 3) *
        (1 + 2 * Real.cos (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2) *
        (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 4)⁻¹ := by
  rw [upperBoundTermB_def]; ring

/-- Even parity `B(n, -ν) = B(n, ν)`. -/
@[simp, grind =]
theorem upperBoundTermB_neg (n : ℕ) (ν : ℤ) :
    upperBoundTermB n (-ν) = upperBoundTermB n ν := by
  rw [upperBoundTermB_def, upperBoundTermB_def, lowerBoundTermA_neg, Int.cast_neg,
    show Real.pi * -(ν : ℝ) / (n : ℝ) = -(Real.pi * (ν : ℝ) / (n : ℝ)) by ring,
    Real.cos_neg, Real.sin_neg,
    show (-Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) ^ 4 =
      Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 4 by ring]

/-- Reflection symmetry `B(n, n - ν) = B(n, ν)`. -/
theorem upperBoundTermB_sub_self (n : ℕ) (ν : ℤ) :
    upperBoundTermB n ((n : ℤ) - ν) = upperBoundTermB n ν := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [upperBoundTermB_def, lowerBoundTermA_def]
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [upperBoundTermB_def, upperBoundTermB_def, lowerBoundTermA_sub_self, Int.cast_sub,
      Int.cast_natCast,
      show Real.pi * ((n : ℝ) - (ν : ℝ)) / (n : ℝ) =
        Real.pi - Real.pi * (ν : ℝ) / (n : ℝ) by field_simp [hnR],
      Real.cos_pi_sub, neg_sq, Real.sin_pi_sub]

/-- Strict ordering `A(n, ν) < B(n, ν)` when `1 ≤ ν ≤ n - 1`. -/
theorem lowerBoundTermA_lt_upperBoundTermB {n ν : ℕ} (hν1 : 1 ≤ ν) (hνn : ν ≤ n - 1) :
    lowerBoundTermA n (ν : ℤ) < upperBoundTermB n (ν : ℤ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsin_pos : 0 < Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) := sin_pi_mul_div_pos hν1 hνn
  rw [← sub_pos, upperBoundTermB_sub_lowerBoundTermA, Int.cast_natCast]
  positivity

/-- Three-term closed approximation for `C_n(ν)`:
`-(2 n / π) log (2 sin (π ν / n)) - (π / (12 n)) csc² (π ν / n) + 7 n / (480 π ν⁴)`. -/
noncomputable def simpleApprox (n ν : ℕ) : ℝ :=
  -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
    Real.pi / (12 * (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹ +
    7 * (n : ℝ) / (480 * Real.pi * (ν : ℝ) ^ 4)

/-- Definitional unfolding of `simpleApprox`. -/
theorem simpleApprox_def (n ν : ℕ) :
    simpleApprox n ν =
      -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) -
        Real.pi / (12 * (n : ℝ)) * (Real.sin (Real.pi * (ν : ℝ) / (n : ℝ)) ^ 2)⁻¹ +
        7 * (n : ℝ) / (480 * Real.pi * (ν : ℝ) ^ 4) := by
  rfl

/-- Relation between `simpleApprox n ν` and `lowerBoundTermA n ν`. -/
theorem simpleApprox_eq_add_lowerBoundTermA (n ν : ℕ) :
    simpleApprox n ν =
      -(2 * (n : ℝ) / Real.pi) * Real.log (2 * Real.sin (Real.pi * (ν : ℝ) / (n : ℝ))) +
        lowerBoundTermA n (ν : ℤ) +
        7 * (n : ℝ) / (480 * Real.pi * (ν : ℝ) ^ 4) := by
  rw [simpleApprox_def, lowerBoundTermA_def, Int.cast_natCast]; ring

/-- Harmonic asymptotic coefficient
`f(ν) = -(1 / π) (4 H_{2ν} - 2 H_ν - 2 log ν - 4 log 2 - 2 γ - 1 / (12 ν²))`. -/
noncomputable def errApproxF (ν : ℕ) : ℝ :=
  -(1 / Real.pi) *
    (4 * (harmonic (2 * ν) : ℝ) - 2 * (harmonic ν : ℝ) - 2 * Real.log (ν : ℝ) -
      4 * Real.log 2 - 2 * Real.eulerMascheroniConstant - 1 / (12 * (ν : ℝ) ^ 2))

/-- Definitional unfolding of `errApproxF`. -/
theorem errApproxF_def (ν : ℕ) :
    errApproxF ν =
      -(1 / Real.pi) *
        (4 * (harmonic (2 * ν) : ℝ) - 2 * (harmonic ν : ℝ) - 2 * Real.log (ν : ℝ) -
          4 * Real.log 2 - 2 * Real.eulerMascheroniConstant - 1 / (12 * (ν : ℝ) ^ 2)) := by
  rfl

/-- Cosecant-free harmonic asymptotic coefficient
`g(ν) = -(1 / π) (4 H_{2ν} - 2 H_ν - 2 log ν - 4 log 2 - 2 γ)`. -/
noncomputable def errApproxG (ν : ℕ) : ℝ :=
  -(1 / Real.pi) *
    (4 * (harmonic (2 * ν) : ℝ) - 2 * (harmonic ν : ℝ) - 2 * Real.log (ν : ℝ) -
      4 * Real.log 2 - 2 * Real.eulerMascheroniConstant)

/-- Definitional unfolding of `errApproxG`. -/
theorem errApproxG_def (ν : ℕ) :
    errApproxG ν =
      -(1 / Real.pi) *
        (4 * (harmonic (2 * ν) : ℝ) - 2 * (harmonic ν : ℝ) - 2 * Real.log (ν : ℝ) -
          4 * Real.log 2 - 2 * Real.eulerMascheroniConstant) := by
  rfl

/-- Algebraic relation `f(ν) = g(ν) + 1 / (12 π ν²)` between `errApproxF` and `errApproxG`. -/
theorem errApproxF_eq_errApproxG_add (ν : ℕ) :
    errApproxF ν = errApproxG ν + 1 / (12 * Real.pi * (ν : ℝ) ^ 2) := by
  rw [errApproxF_def, errApproxG_def]
  field_simp [Real.pi_ne_zero]
  ring

end Papers.arxiv_2407_19223
