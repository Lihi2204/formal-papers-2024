module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maja Petrovic, Branko Malesevic, "The area
   of H\"ugelsch\"affer curves via Taylor series", arXiv:2403.04944,
   https://arxiv.org/abs/2403.04944. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Maja Petrović and Branko Malešević,
"The area of Hügelschäffer curves via Taylor series", arXiv:2403.04944 (v1),
https://arxiv.org/abs/2403.04944. Original paper copyright (c) 2024 Maja Petrović and Branko
Malešević (figures: (c) First Author), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_04944/README.md.
-/

public import Papers.arxiv_2403_04944.DoubleSidedTaylor
public import Papers.arxiv_2403_04944.EllipticSeries

import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative

/-!
# Double-Sided Taylor Bounds and Explicit Polynomials for Complete Elliptic Integrals

This module formalizes the first and second Taylor approximations at `α = 0` for the complete
elliptic integrals `K(x)`, `E(x)`, and `D(x)`, bridges them to `DoubleSidedTaylor`, establishes
their double-sided monotonicity chains, evaluates the explicit polynomials up to degree `10`, and
records concrete odd-degree counterexamples on `[-β, 0)` from Sections 3.1 and 3.2 of Maja Petrović
and Branko Malešević, *"The area of Hügelschäffer curves via Taylor series"*, `arXiv:2403.04944v1`.

## Main declarations

* `HugelschafferCurve.taylorPolyK`, `HugelschafferCurve.secondTaylorPolyK`,
  `HugelschafferCurve.taylorPolyE`, `HugelschafferCurve.secondTaylorPolyE`,
  `HugelschafferCurve.taylorPolyD`, `HugelschafferCurve.secondTaylorPolyD` and their bridges to
  `DoubleSidedTaylor.rightTaylorPoly` / `DoubleSidedTaylor.secondRightTaylorPoly`.
* `HugelschafferCurve.monotone_taylorPolyK`, `HugelschafferCurve.taylorPolyK_le_legendreK`,
  `HugelschafferCurve.antitone_secondTaylorPolyK_two_mul`,
  `HugelschafferCurve.legendreK_le_secondTaylorPolyK_two_mul`,
  `HugelschafferCurve.antitone_secondTaylorPolyK`,
  `HugelschafferCurve.legendreK_le_secondTaylorPolyK` (and analogous chains for `E(x)` and `D(x)`).
* `HugelschafferCurve.taylorPolyK_zero`..`HugelschafferCurve.taylorPolyK_ten`,
  `HugelschafferCurve.secondTaylorPolyK_zero_eq`..`HugelschafferCurve.secondTaylorPolyK_ten_eq`,
  `HugelschafferCurve.taylorPolyE_zero`..`HugelschafferCurve.taylorPolyE_ten`,
  `HugelschafferCurve.secondTaylorPolyE_one_zero`..`HugelschafferCurve.secondTaylorPolyE_one_ten`,
  `HugelschafferCurve.taylorPolyD_zero`..`HugelschafferCurve.taylorPolyD_ten`,
  `HugelschafferCurve.secondTaylorPolyD_zero_eq`..`HugelschafferCurve.secondTaylorPolyD_ten_eq`.
* `HugelschafferCurve.not_legendreK_le_secondTaylorPolyK_neg`,
  `HugelschafferCurve.not_secondTaylorPolyK_two_le_one_neg`,
  `HugelschafferCurve.not_secondTaylorPolyE_le_legendreEc_neg_one`,
  `HugelschafferCurve.not_secondTaylorPolyE_one_le_two_neg_one`,
  `HugelschafferCurve.not_secondTaylorPolyE_le_legendreEc_neg_half`,
  `HugelschafferCurve.not_ellipticD_le_secondTaylorPolyD_neg`,
  `HugelschafferCurve.not_secondTaylorPolyD_two_le_one_neg`.

## Source correspondence

* Section 3.1 (`\label{Nejednakosti_za_K}`, `\label{Nejednakosti_za_E}`, Tables 1–2, lines 769–940):
  `HugelschafferCurve.taylorPolyK`, `HugelschafferCurve.secondTaylorPolyK`,
  `HugelschafferCurve.taylorPolyE`, `HugelschafferCurve.secondTaylorPolyE`,
  `HugelschafferCurve.taylorPolyK_two_mul_eq_succ`, `HugelschafferCurve.monotone_taylorPolyK`,
  `HugelschafferCurve.taylorPolyK_le_legendreK`, `HugelschafferCurve.antitone_secondTaylorPolyK`,
  `HugelschafferCurve.legendreK_le_secondTaylorPolyK`, `HugelschafferCurve.antitone_taylorPolyE`,
  `HugelschafferCurve.legendreEc_le_taylorPolyE`, `HugelschafferCurve.monotone_secondTaylorPolyE`,
  `HugelschafferCurve.secondTaylorPolyE_le_legendreEc`, and explicit degree `0..10` evaluations.
* Section 3.2 (`\label{Nejednakosti_za_D}`, Table 3, lines 975–1064):
  `HugelschafferCurve.taylorPolyD`, `HugelschafferCurve.secondTaylorPolyD`,
  `HugelschafferCurve.taylorPolyD_two_mul_eq_succ`, `HugelschafferCurve.monotone_taylorPolyD`,
  `HugelschafferCurve.taylorPolyD_le_ellipticD`, `HugelschafferCurve.antitone_secondTaylorPolyD`,
  `HugelschafferCurve.ellipticD_le_secondTaylorPolyD`, and explicit degree `0..10` evaluations.
-/

public section

namespace Papers.arxiv_2403_04944.HugelschafferCurve

open scoped Nat Real

noncomputable section

/-! ### 1. First and second Taylor polynomials for `K`, `E`, `D` and `DoubleSidedTaylor` bridges -/

private def kSeriesCoeff (i : ℕ) : ℝ := π / 2 * ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2

private lemma kSeriesCoeff_nonneg (i : ℕ) : 0 ≤ kSeriesCoeff i := by unfold kSeriesCoeff; positivity

private lemma hasSum_kSeriesCoeff {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ kSeriesCoeff i * x ^ (2 * i)) (TauCeti.Real.legendreK x) :=
  hasSum_legendreK hx

private lemma hasSum_kSeriesCoeff_Icc {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ x ∈ Set.Icc (-β) β,
      HasSum (fun i : ℕ ↦ kSeriesCoeff i * x ^ (2 * i)) (TauCeti.Real.legendreK x) :=
  fun _ hx ↦ hasSum_kSeriesCoeff ⟨by linarith [hx.1, hβ.2], by linarith [hx.2, hβ.2]⟩

private lemma eSeriesCoeff_nonpos_of_one_le {i : ℕ} (hi : 1 ≤ i) : eSeriesCoeff i ≤ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact (eSeriesCoeff_succ_neg m).le

private lemma hasSum_eSeriesCoeff_Icc {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ x ∈ Set.Icc (-β) β,
      HasSum (fun i : ℕ ↦ eSeriesCoeff i * x ^ (2 * i)) (TauCeti.Real.legendreEc x) :=
  fun _ hx ↦ hasSum_legendreEc_even ⟨by linarith [hx.1, hβ.2], by linarith [hx.2, hβ.2]⟩

private def dSeriesCoeff (i : ℕ) : ℝ :=
  π * (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) * (((2 * i + 1)‼ : ℝ) / ((2 * i + 2)‼ : ℝ)) ^ 2

private lemma dSeriesCoeff_nonneg (i : ℕ) : 0 ≤ dSeriesCoeff i := by unfold dSeriesCoeff; positivity

private lemma hasSum_dSeriesCoeff {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun i : ℕ ↦ dSeriesCoeff i * x ^ (2 * i)) (ellipticD x) := hasSum_ellipticD hx

private lemma hasSum_dSeriesCoeff_Icc {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ x ∈ Set.Icc (-β) β, HasSum (fun i : ℕ ↦ dSeriesCoeff i * x ^ (2 * i)) (ellipticD x) :=
  fun _ hx ↦ hasSum_dSeriesCoeff ⟨by linarith [hx.1, hβ.2], by linarith [hx.2, hβ.2]⟩

/-- The first Taylor polynomial of degree `n` at `0` for the complete elliptic integral of the
first kind `K(x)`. -/
def taylorPolyK (n : ℕ) (x : ℝ) : ℝ :=
  π / 2 * ∑ i ∈ Finset.range (n / 2 + 1),
    ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2 * x ^ (2 * i)

/-- Defining equation for `taylorPolyK`. -/
theorem taylorPolyK_def (n : ℕ) (x : ℝ) :
    taylorPolyK n x = π / 2 * ∑ i ∈ Finset.range (n / 2 + 1),
      ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2 * x ^ (2 * i) := (rfl)

/-- `taylorPolyK n x` agrees with `DoubleSidedTaylor.rightTaylorPoly` of `K` at `0`. -/
theorem taylorPolyK_eq_rightTaylorPoly (n : ℕ) (x : ℝ) :
    taylorPolyK n x = DoubleSidedTaylor.rightTaylorPoly TauCeti.Real.legendreK 0 n x := by
  rw [DoubleSidedTaylor.rightTaylorPoly_zero_of_hasSum_even (fun _ ht ↦ hasSum_kSeriesCoeff ht),
    taylorPolyK_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by unfold kSeriesCoeff; ring

/-- The second Taylor approximation of degree `n` at `0` relative to `β` for `K(x)`. -/
def secondTaylorPolyK (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => TauCeti.Real.legendreK β
  | m + 1 =>
    taylorPolyK m x + x ^ (m + 1) / β ^ (m + 1) * (TauCeti.Real.legendreK β - taylorPolyK m β)

/-- Defining equation for `secondTaylorPolyK`. -/
theorem secondTaylorPolyK_def (β : ℝ) (n : ℕ) (x : ℝ) :
    secondTaylorPolyK β n x =
      match n with
      | 0 => TauCeti.Real.legendreK β
      | m + 1 =>
        taylorPolyK m x +
          x ^ (m + 1) / β ^ (m + 1) * (TauCeti.Real.legendreK β - taylorPolyK m β) := (rfl)

@[simp, grind =]
theorem secondTaylorPolyK_zero (β x : ℝ) :
    secondTaylorPolyK β 0 x = TauCeti.Real.legendreK β := (rfl)

/-- Explicit formula for `secondTaylorPolyK` at positive degree `m + 1`. -/
theorem secondTaylorPolyK_succ (β : ℝ) (m : ℕ) (x : ℝ) :
    secondTaylorPolyK β (m + 1) x =
      taylorPolyK m x +
        x ^ (m + 1) / β ^ (m + 1) * (TauCeti.Real.legendreK β - taylorPolyK m β) := (rfl)

/-- For `β ∈ (0, 1)`, `secondTaylorPolyK β n x` agrees with
`DoubleSidedTaylor.secondRightTaylorPoly` of `K` on `(0, β)`. -/
theorem secondTaylorPolyK_eq_secondRightTaylorPoly {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ)
    (x : ℝ) :
    secondTaylorPolyK β n x =
      DoubleSidedTaylor.secondRightTaylorPoly TauCeti.Real.legendreK 0 β n x := by
  cases n with
  | zero =>
    rw [secondTaylorPolyK_zero,
      DoubleSidedTaylor.secondRightTaylorPoly_zero_zero_of_hasSum_even_nonneg hβ.1
        (hasSum_kSeriesCoeff_Icc hβ) (fun i _ ↦ kSeriesCoeff_nonneg i)]
  | succ m =>
    rw [secondTaylorPolyK_succ,
      DoubleSidedTaylor.secondRightTaylorPoly_zero_succ_of_hasSum_even_nonneg hβ.1
        (hasSum_kSeriesCoeff_Icc hβ) (fun i _ ↦ kSeriesCoeff_nonneg i),
      div_pow, taylorPolyK_eq_rightTaylorPoly, taylorPolyK_eq_rightTaylorPoly]

/-- The first Taylor polynomial of degree `n` at `0` for the complete elliptic integral of the
second kind `E(x)`. -/
def taylorPolyE (n : ℕ) (x : ℝ) : ℝ :=
  π / 2 - π / 2 * ∑ i ∈ Finset.Icc 1 (n / 2),
    ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2 * (1 / (2 * (i : ℝ) - 1)) * x ^ (2 * i)

/-- Defining equation for `taylorPolyE`. -/
theorem taylorPolyE_def (n : ℕ) (x : ℝ) :
    taylorPolyE n x = π / 2 - π / 2 * ∑ i ∈ Finset.Icc 1 (n / 2),
      ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2 * (1 / (2 * (i : ℝ) - 1)) *
        x ^ (2 * i) := (rfl)

private lemma sum_eSeriesCoeff_eq (k : ℕ) (x : ℝ) :
    π / 2 - π / 2 * ∑ i ∈ Finset.Icc 1 k,
        ((oddDoubleFactorial i : ℝ) / ((2 * i)‼ : ℝ)) ^ 2 * (1 / (2 * (i : ℝ) - 1)) *
          x ^ (2 * i) =
      ∑ i ∈ Finset.range (k + 1), eSeriesCoeff i * x ^ (2 * i) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add, sub_add_eq_sub_sub, ih,
      Finset.sum_range_succ _ (m + 1), eSeriesCoeff_succ, oddDoubleFactorial_succ,
      show 2 * (m + 1) = 2 * m + 2 by ring]
    push_cast
    rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring]
    ring

/-- `taylorPolyE n x` agrees with `DoubleSidedTaylor.rightTaylorPoly` of `E` at `0`. -/
theorem taylorPolyE_eq_rightTaylorPoly (n : ℕ) (x : ℝ) :
    taylorPolyE n x = DoubleSidedTaylor.rightTaylorPoly TauCeti.Real.legendreEc 0 n x := by
  rw [DoubleSidedTaylor.rightTaylorPoly_zero_of_hasSum_even
      (fun _ ht ↦ hasSum_legendreEc_even (Set.Ioo_subset_Icc_self ht)),
    taylorPolyE_def, sum_eSeriesCoeff_eq]

/-- The second Taylor approximation of degree `n` at `0` relative to `β` for `E(x)`. -/
def secondTaylorPolyE (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => TauCeti.Real.legendreEc β
  | m + 1 =>
    taylorPolyE m x + x ^ (m + 1) / β ^ (m + 1) * (TauCeti.Real.legendreEc β - taylorPolyE m β)

/-- Defining equation for `secondTaylorPolyE`. -/
theorem secondTaylorPolyE_def (β : ℝ) (n : ℕ) (x : ℝ) :
    secondTaylorPolyE β n x =
      match n with
      | 0 => TauCeti.Real.legendreEc β
      | m + 1 =>
        taylorPolyE m x +
          x ^ (m + 1) / β ^ (m + 1) * (TauCeti.Real.legendreEc β - taylorPolyE m β) := (rfl)

@[simp, grind =]
theorem secondTaylorPolyE_zero (β x : ℝ) :
    secondTaylorPolyE β 0 x = TauCeti.Real.legendreEc β := (rfl)

/-- Explicit formula for `secondTaylorPolyE` at positive degree `m + 1`. -/
theorem secondTaylorPolyE_succ (β : ℝ) (m : ℕ) (x : ℝ) :
    secondTaylorPolyE β (m + 1) x =
      taylorPolyE m x +
        x ^ (m + 1) / β ^ (m + 1) * (TauCeti.Real.legendreEc β - taylorPolyE m β) := (rfl)

/-- For `β ∈ (0, 1]` (including `β = 1`), `secondTaylorPolyE β n x` agrees with
`DoubleSidedTaylor.secondRightTaylorPoly` of `E` on `(0, β)`. -/
theorem secondTaylorPolyE_eq_secondRightTaylorPoly {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ)
    (x : ℝ) :
    secondTaylorPolyE β n x =
      DoubleSidedTaylor.secondRightTaylorPoly TauCeti.Real.legendreEc 0 β n x := by
  cases n with
  | zero =>
    rw [secondTaylorPolyE_zero,
      DoubleSidedTaylor.secondRightTaylorPoly_zero_zero_of_hasSum_even_nonpos hβ.1
        (hasSum_eSeriesCoeff_Icc hβ) (fun _ hi ↦ eSeriesCoeff_nonpos_of_one_le hi)]
  | succ m =>
    rw [secondTaylorPolyE_succ,
      DoubleSidedTaylor.secondRightTaylorPoly_zero_succ_of_hasSum_even_nonpos hβ.1
        (hasSum_eSeriesCoeff_Icc hβ) (fun _ hi ↦ eSeriesCoeff_nonpos_of_one_le hi),
      div_pow, taylorPolyE_eq_rightTaylorPoly, taylorPolyE_eq_rightTaylorPoly]

/-- The first Taylor polynomial of degree `n` at `0` for the complete `D`-elliptic integral
`D(x)`. -/
def taylorPolyD (n : ℕ) (x : ℝ) : ℝ :=
  π * ∑ i ∈ Finset.range (n / 2 + 1),
    (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) * (((2 * i + 1)‼ : ℝ) / ((2 * i + 2)‼ : ℝ)) ^ 2 *
      x ^ (2 * i)

/-- Defining equation for `taylorPolyD`. -/
theorem taylorPolyD_def (n : ℕ) (x : ℝ) :
    taylorPolyD n x = π * ∑ i ∈ Finset.range (n / 2 + 1),
      (((i : ℝ) + 1) / (2 * (i : ℝ) + 1)) * (((2 * i + 1)‼ : ℝ) / ((2 * i + 2)‼ : ℝ)) ^ 2 *
        x ^ (2 * i) := (rfl)

/-- `taylorPolyD n x` agrees with `DoubleSidedTaylor.rightTaylorPoly` of `ellipticD` at `0`. -/
theorem taylorPolyD_eq_rightTaylorPoly (n : ℕ) (x : ℝ) :
    taylorPolyD n x = DoubleSidedTaylor.rightTaylorPoly ellipticD 0 n x := by
  rw [DoubleSidedTaylor.rightTaylorPoly_zero_of_hasSum_even (fun _ ht ↦ hasSum_dSeriesCoeff ht),
    taylorPolyD_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by unfold dSeriesCoeff; ring

/-- The second Taylor approximation of degree `n` at `0` relative to `β` for `D(x)`. -/
def secondTaylorPolyD (β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => ellipticD β
  | m + 1 =>
    taylorPolyD m x + x ^ (m + 1) / β ^ (m + 1) * (ellipticD β - taylorPolyD m β)

/-- Defining equation for `secondTaylorPolyD`. -/
theorem secondTaylorPolyD_def (β : ℝ) (n : ℕ) (x : ℝ) :
    secondTaylorPolyD β n x =
      match n with
      | 0 => ellipticD β
      | m + 1 =>
        taylorPolyD m x + x ^ (m + 1) / β ^ (m + 1) * (ellipticD β - taylorPolyD m β) := (rfl)

@[simp, grind =]
theorem secondTaylorPolyD_zero (β x : ℝ) :
    secondTaylorPolyD β 0 x = ellipticD β := (rfl)

/-- Explicit formula for `secondTaylorPolyD` at positive degree `m + 1`. -/
theorem secondTaylorPolyD_succ (β : ℝ) (m : ℕ) (x : ℝ) :
    secondTaylorPolyD β (m + 1) x =
      taylorPolyD m x + x ^ (m + 1) / β ^ (m + 1) * (ellipticD β - taylorPolyD m β) := (rfl)

/-- For `β ∈ (0, 1)`, `secondTaylorPolyD β n x` agrees with
`DoubleSidedTaylor.secondRightTaylorPoly` of `ellipticD` on `(0, β)`. -/
theorem secondTaylorPolyD_eq_secondRightTaylorPoly {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ)
    (x : ℝ) :
    secondTaylorPolyD β n x = DoubleSidedTaylor.secondRightTaylorPoly ellipticD 0 β n x := by
  cases n with
  | zero =>
    rw [secondTaylorPolyD_zero,
      DoubleSidedTaylor.secondRightTaylorPoly_zero_zero_of_hasSum_even_nonneg hβ.1
        (hasSum_dSeriesCoeff_Icc hβ) (fun i _ ↦ dSeriesCoeff_nonneg i)]
  | succ m =>
    rw [secondTaylorPolyD_succ,
      DoubleSidedTaylor.secondRightTaylorPoly_zero_succ_of_hasSum_even_nonneg hβ.1
        (hasSum_dSeriesCoeff_Icc hβ) (fun i _ ↦ dSeriesCoeff_nonneg i),
      div_pow, taylorPolyD_eq_rightTaylorPoly, taylorPolyD_eq_rightTaylorPoly]

/-! ### 2. Double-sided Taylor inequality chains for `K`, `E`, and `D` -/

/-- Pairwise equality `taylorPolyK (2 * i) x = taylorPolyK (2 * i + 1) x` of adjacent even and odd
degree Taylor polynomials of `K(x)`. -/
theorem taylorPolyK_two_mul_eq_succ (i : ℕ) (x : ℝ) :
    taylorPolyK (2 * i) x = taylorPolyK (2 * i + 1) x := by
  rw [taylorPolyK_def, taylorPolyK_def, show 2 * i / 2 = i by omega,
    show (2 * i + 1) / 2 = i by omega]

/-- For every `x : ℝ`, `taylorPolyK n x` is monotone nondecreasing in the degree `n`. -/
theorem monotone_taylorPolyK (x : ℝ) : Monotone (fun n ↦ taylorPolyK n x) := by
  have hβ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  simpa only [← taylorPolyK_eq_rightTaylorPoly] using
    DoubleSidedTaylor.monotone_rightTaylorPoly_zero_of_hasSum_even_nonneg hβ.1
      (hasSum_kSeriesCoeff_Icc hβ) (fun i _ ↦ kSeriesCoeff_nonneg i) x

/-- Lower bound `taylorPolyK n x ≤ K(x)` across the entire convergence interval `(-1, 1)`. -/
theorem taylorPolyK_le_legendreK (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    taylorPolyK n x ≤ TauCeti.Real.legendreK x := by
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have hβ : (|x| + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hx_mem : x ∈ Set.Icc (-((|x| + 1) / 2)) ((|x| + 1) / 2) :=
    abs_le.mp (by linarith)
  rw [taylorPolyK_eq_rightTaylorPoly]
  exact DoubleSidedTaylor.rightTaylorPoly_zero_le_of_hasSum_even_nonneg hβ.1
    (hasSum_kSeriesCoeff_Icc hβ) (fun i _ ↦ kSeriesCoeff_nonneg i) n hx_mem

/-- Lower bound `taylorPolyK n x ≤ K(x)` on `[-β, β]` for `β ∈ (0, 1)`. -/
theorem taylorPolyK_le_legendreK_of_mem_Icc {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-β) β) : taylorPolyK n x ≤ TauCeti.Real.legendreK x :=
  taylorPolyK_le_legendreK n ⟨by linarith [hx.1, hβ.2], by linarith [hx.2, hβ.2]⟩

/-- For `β ∈ (0, 1)` and `x ∈ [-β, β]`, the even-degree second Taylor polynomials
`secondTaylorPolyK β (2 * m) x` are antitone in `m`. -/
theorem antitone_secondTaylorPolyK_two_mul {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc (-β) β) : Antitone (fun m ↦ secondTaylorPolyK β (2 * m) x) := by
  simpa only [← secondTaylorPolyK_eq_secondRightTaylorPoly hβ] using
    DoubleSidedTaylor.antitone_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonneg hβ.1
      (hasSum_kSeriesCoeff_Icc hβ) (fun i _ ↦ kSeriesCoeff_nonneg i) hx

/-- Upper bound `K(x) ≤ secondTaylorPolyK β (2 * m) x` on the full symmetric interval `[-β, β]`
for `β ∈ (0, 1)`. -/
theorem legendreK_le_secondTaylorPolyK_two_mul {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-β) β) :
    TauCeti.Real.legendreK x ≤ secondTaylorPolyK β (2 * m) x := by
  rw [secondTaylorPolyK_eq_secondRightTaylorPoly hβ]
  exact DoubleSidedTaylor.le_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonneg hβ.1
    (hasSum_kSeriesCoeff_Icc hβ) (fun i _ ↦ kSeriesCoeff_nonneg i) m hx

/-- For `β ∈ (0, 1)` and `x ∈ [0, β]`, `secondTaylorPolyK β j x` is antitone across all degrees
`j : ℕ`. -/
theorem antitone_secondTaylorPolyK {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc 0 β) : Antitone (fun j ↦ secondTaylorPolyK β j x) := by
  simpa only [← secondTaylorPolyK_eq_secondRightTaylorPoly hβ] using
    DoubleSidedTaylor.antitone_secondRightTaylorPoly_zero_of_hasSum_even_nonneg hβ.1
      (hasSum_kSeriesCoeff_Icc hβ) (fun i _ ↦ kSeriesCoeff_nonneg i) hx

/-- Upper bound `K(x) ≤ secondTaylorPolyK β j x` across all degrees `j : ℕ` on `[0, β]` for
`β ∈ (0, 1)`. -/
theorem legendreK_le_secondTaylorPolyK {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 β) : TauCeti.Real.legendreK x ≤ secondTaylorPolyK β j x := by
  rw [secondTaylorPolyK_eq_secondRightTaylorPoly hβ]
  exact DoubleSidedTaylor.le_secondRightTaylorPoly_zero_of_hasSum_even_nonneg hβ.1
    (hasSum_kSeriesCoeff_Icc hβ) (fun i _ ↦ kSeriesCoeff_nonneg i) j hx

/-- Pairwise equality `taylorPolyE (2 * i) x = taylorPolyE (2 * i + 1) x` of adjacent even and odd
degree Taylor polynomials of `E(x)`. -/
theorem taylorPolyE_two_mul_eq_succ (i : ℕ) (x : ℝ) :
    taylorPolyE (2 * i) x = taylorPolyE (2 * i + 1) x := by
  rw [taylorPolyE_def, taylorPolyE_def, show 2 * i / 2 = i by omega,
    show (2 * i + 1) / 2 = i by omega]

/-- For every `x : ℝ`, `taylorPolyE n x` is antitone in the degree `n`. -/
theorem antitone_taylorPolyE (x : ℝ) : Antitone (fun n ↦ taylorPolyE n x) := by
  have hβ : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num
  simpa only [← taylorPolyE_eq_rightTaylorPoly] using
    DoubleSidedTaylor.antitone_rightTaylorPoly_zero_of_hasSum_even_nonpos hβ.1
      (hasSum_eSeriesCoeff_Icc hβ) (fun _ hi ↦ eSeriesCoeff_nonpos_of_one_le hi) x

/-- Upper bound `E(x) ≤ taylorPolyE n x` across the entire closed interval `[-1, 1]`. -/
theorem legendreEc_le_taylorPolyE (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    TauCeti.Real.legendreEc x ≤ taylorPolyE n x := by
  have hβ : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num
  rw [taylorPolyE_eq_rightTaylorPoly]
  exact DoubleSidedTaylor.le_rightTaylorPoly_zero_of_hasSum_even_nonpos hβ.1
    (hasSum_eSeriesCoeff_Icc hβ) (fun _ hi ↦ eSeriesCoeff_nonpos_of_one_le hi) n hx

/-- Upper bound `E(x) ≤ taylorPolyE n x` on `[-β, β]` for `β ∈ (0, 1]`. -/
theorem legendreEc_le_taylorPolyE_of_mem_Icc {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-β) β) : TauCeti.Real.legendreEc x ≤ taylorPolyE n x :=
  legendreEc_le_taylorPolyE n ⟨by linarith [hx.1, hβ.2], by linarith [hx.2, hβ.2]⟩

/-- For `β ∈ (0, 1]` and `x ∈ [-β, β]`, the even-degree second Taylor polynomials
`secondTaylorPolyE β (2 * m) x` are monotone nondecreasing in `m`. -/
theorem monotone_secondTaylorPolyE_two_mul {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc (-β) β) : Monotone (fun m ↦ secondTaylorPolyE β (2 * m) x) := by
  simpa only [← secondTaylorPolyE_eq_secondRightTaylorPoly hβ] using
    DoubleSidedTaylor.monotone_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonpos hβ.1
      (hasSum_eSeriesCoeff_Icc hβ) (fun _ hi ↦ eSeriesCoeff_nonpos_of_one_le hi) hx

/-- Lower bound `secondTaylorPolyE β (2 * m) x ≤ E(x)` on the full symmetric interval `[-β, β]`
for `β ∈ (0, 1]`. -/
theorem secondTaylorPolyE_two_mul_le_legendreEc {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (m : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-β) β) :
    secondTaylorPolyE β (2 * m) x ≤ TauCeti.Real.legendreEc x := by
  rw [secondTaylorPolyE_eq_secondRightTaylorPoly hβ]
  exact DoubleSidedTaylor.secondRightTaylorPoly_zero_two_mul_le_of_hasSum_even_nonpos hβ.1
    (hasSum_eSeriesCoeff_Icc hβ) (fun _ hi ↦ eSeriesCoeff_nonpos_of_one_le hi) m hx

/-- For `β ∈ (0, 1]` and `x ∈ [0, β]`, `secondTaylorPolyE β j x` is monotone nondecreasing across
all degrees `j : ℕ`. -/
theorem monotone_secondTaylorPolyE {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc 0 β) : Monotone (fun j ↦ secondTaylorPolyE β j x) := by
  simpa only [← secondTaylorPolyE_eq_secondRightTaylorPoly hβ] using
    DoubleSidedTaylor.monotone_secondRightTaylorPoly_zero_of_hasSum_even_nonpos hβ.1
      (hasSum_eSeriesCoeff_Icc hβ) (fun _ hi ↦ eSeriesCoeff_nonpos_of_one_le hi) hx

/-- Lower bound `secondTaylorPolyE β j x ≤ E(x)` across all degrees `j : ℕ` on `[0, β]` for
`β ∈ (0, 1]`. -/
theorem secondTaylorPolyE_le_legendreEc {β : ℝ} (hβ : β ∈ Set.Ioc (0 : ℝ) 1) (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 β) : secondTaylorPolyE β j x ≤ TauCeti.Real.legendreEc x := by
  rw [secondTaylorPolyE_eq_secondRightTaylorPoly hβ]
  exact DoubleSidedTaylor.secondRightTaylorPoly_zero_le_of_hasSum_even_nonpos hβ.1
    (hasSum_eSeriesCoeff_Icc hβ) (fun _ hi ↦ eSeriesCoeff_nonpos_of_one_le hi) j hx

/-- Pairwise equality `taylorPolyD (2 * i) x = taylorPolyD (2 * i + 1) x` of adjacent even and odd
degree Taylor polynomials of `D(x)`. -/
theorem taylorPolyD_two_mul_eq_succ (i : ℕ) (x : ℝ) :
    taylorPolyD (2 * i) x = taylorPolyD (2 * i + 1) x := by
  rw [taylorPolyD_def, taylorPolyD_def, show 2 * i / 2 = i by omega,
    show (2 * i + 1) / 2 = i by omega]

/-- For every `x : ℝ`, `taylorPolyD n x` is monotone nondecreasing in the degree `n`. -/
theorem monotone_taylorPolyD (x : ℝ) : Monotone (fun n ↦ taylorPolyD n x) := by
  have hβ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  simpa only [← taylorPolyD_eq_rightTaylorPoly] using
    DoubleSidedTaylor.monotone_rightTaylorPoly_zero_of_hasSum_even_nonneg hβ.1
      (hasSum_dSeriesCoeff_Icc hβ) (fun i _ ↦ dSeriesCoeff_nonneg i) x

/-- Lower bound `taylorPolyD n x ≤ D(x)` across the entire convergence interval `(-1, 1)`. -/
theorem taylorPolyD_le_ellipticD (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    taylorPolyD n x ≤ ellipticD x := by
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  have hβ : (|x| + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  have hx_mem : x ∈ Set.Icc (-((|x| + 1) / 2)) ((|x| + 1) / 2) :=
    abs_le.mp (by linarith)
  rw [taylorPolyD_eq_rightTaylorPoly]
  exact DoubleSidedTaylor.rightTaylorPoly_zero_le_of_hasSum_even_nonneg hβ.1
    (hasSum_dSeriesCoeff_Icc hβ) (fun i _ ↦ dSeriesCoeff_nonneg i) n hx_mem

/-- Lower bound `taylorPolyD n x ≤ D(x)` on `[-β, β]` for `β ∈ (0, 1)`. -/
theorem taylorPolyD_le_ellipticD_of_mem_Icc {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-β) β) : taylorPolyD n x ≤ ellipticD x :=
  taylorPolyD_le_ellipticD n ⟨by linarith [hx.1, hβ.2], by linarith [hx.2, hβ.2]⟩

/-- For `β ∈ (0, 1)` and `x ∈ [-β, β]`, the even-degree second Taylor polynomials
`secondTaylorPolyD β (2 * m) x` are antitone in `m`. -/
theorem antitone_secondTaylorPolyD_two_mul {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc (-β) β) : Antitone (fun m ↦ secondTaylorPolyD β (2 * m) x) := by
  simpa only [← secondTaylorPolyD_eq_secondRightTaylorPoly hβ] using
    DoubleSidedTaylor.antitone_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonneg hβ.1
      (hasSum_dSeriesCoeff_Icc hβ) (fun i _ ↦ dSeriesCoeff_nonneg i) hx

/-- Upper bound `D(x) ≤ secondTaylorPolyD β (2 * m) x` on the full symmetric interval `[-β, β]`
for `β ∈ (0, 1)`. -/
theorem ellipticD_le_secondTaylorPolyD_two_mul {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-β) β) : ellipticD x ≤ secondTaylorPolyD β (2 * m) x := by
  rw [secondTaylorPolyD_eq_secondRightTaylorPoly hβ]
  exact DoubleSidedTaylor.le_secondRightTaylorPoly_zero_two_mul_of_hasSum_even_nonneg hβ.1
    (hasSum_dSeriesCoeff_Icc hβ) (fun i _ ↦ dSeriesCoeff_nonneg i) m hx

/-- For `β ∈ (0, 1)` and `x ∈ [0, β]`, `secondTaylorPolyD β j x` is antitone across all degrees
`j : ℕ`. -/
theorem antitone_secondTaylorPolyD {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Set.Icc 0 β) : Antitone (fun j ↦ secondTaylorPolyD β j x) := by
  simpa only [← secondTaylorPolyD_eq_secondRightTaylorPoly hβ] using
    DoubleSidedTaylor.antitone_secondRightTaylorPoly_zero_of_hasSum_even_nonneg hβ.1
      (hasSum_dSeriesCoeff_Icc hβ) (fun i _ ↦ dSeriesCoeff_nonneg i) hx

/-- Upper bound `D(x) ≤ secondTaylorPolyD β j x` across all degrees `j : ℕ` on `[0, β]` for
`β ∈ (0, 1)`. -/
theorem ellipticD_le_secondTaylorPolyD {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 β) : ellipticD x ≤ secondTaylorPolyD β j x := by
  rw [secondTaylorPolyD_eq_secondRightTaylorPoly hβ]
  exact DoubleSidedTaylor.le_secondRightTaylorPoly_zero_of_hasSum_even_nonneg hβ.1
    (hasSum_dSeriesCoeff_Icc hβ) (fun i _ ↦ dSeriesCoeff_nonneg i) j hx

/-! ### 3. Explicit Taylor polynomials for `j = 0, 1, ..., 10` -/

private lemma cbh_three : Real.centralBinomHalf 3 = 5 / 16 := by
  rw [Real.centralBinomHalf_succ 2, Real.centralBinomHalf_two]; norm_num

private lemma cbh_four : Real.centralBinomHalf 4 = 35 / 128 := by
  rw [Real.centralBinomHalf_succ 3, cbh_three]; norm_num

private lemma cbh_five : Real.centralBinomHalf 5 = 63 / 256 := by
  rw [Real.centralBinomHalf_succ 4, cbh_four]; norm_num

private lemma cbh_six : Real.centralBinomHalf 6 = 231 / 1024 := by
  rw [Real.centralBinomHalf_succ 5, cbh_five]; norm_num

private lemma taylorPolyK_step {n m : ℕ} (hn : n = 2 * (m + 1)) (x : ℝ) :
    taylorPolyK n x =
      taylorPolyK (2 * m) x + π / 2 * Real.centralBinomHalf (m + 1) ^ 2 * x ^ n := by
  subst hn
  rw [taylorPolyK_def, taylorPolyK_def, show 2 * (m + 1) / 2 + 1 = (m + 1) + 1 by omega,
    show 2 * m / 2 + 1 = m + 1 by omega, Finset.sum_range_succ, mul_add,
    oddDoubleFactorial_div_evenDoubleFactorial, mul_assoc]

private lemma taylorPolyE_step {n m : ℕ} (hn : n = 2 * (m + 1)) (x : ℝ) :
    taylorPolyE n x =
      taylorPolyE (2 * m) x -
        π / 2 * Real.centralBinomHalf (m + 1) ^ 2 / (2 * (m : ℝ) + 1) * x ^ n := by
  subst hn
  rw [taylorPolyE_def, taylorPolyE_def, show 2 * (m + 1) / 2 = m + 1 by omega,
    show 2 * m / 2 = m by omega, Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), mul_add,
    sub_add_eq_sub_sub, oddDoubleFactorial_div_evenDoubleFactorial]
  push_cast; rw [show 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 by ring]; ring

private lemma taylorPolyD_step {n m : ℕ} (hn : n = 2 * (m + 1)) (x : ℝ) :
    taylorPolyD n x =
      taylorPolyD (2 * m) x +
        π * (((m : ℝ) + 2) / (2 * (m : ℝ) + 3)) * Real.centralBinomHalf (m + 2) ^ 2 * x ^ n := by
  subst hn
  rw [taylorPolyD_def, taylorPolyD_def, show 2 * (m + 1) / 2 + 1 = (m + 1) + 1 by omega,
    show 2 * m / 2 + 1 = m + 1 by omega, Finset.sum_range_succ, mul_add, doubleFactorial_succ_div]
  push_cast; ring

private lemma secondK_step {β x p q : ℝ} (m : ℕ) (hp : taylorPolyK m β = p)
    (hq : x ^ (m + 1) / β ^ (m + 1) * (TauCeti.Real.legendreK β - p) = q) :
    secondTaylorPolyK β (m + 1) x = taylorPolyK m x + q := by
  rw [secondTaylorPolyK_succ, hp, hq]

private lemma secondD_step {β x p q : ℝ} (m : ℕ) (hp : taylorPolyD m β = p)
    (hq : x ^ (m + 1) / β ^ (m + 1) * (ellipticD β - p) = q) :
    secondTaylorPolyD β (m + 1) x = taylorPolyD m x + q := by
  rw [secondTaylorPolyD_succ, hp, hq]

private lemma secondE_one_step {x p q : ℝ} (m : ℕ) (hp : taylorPolyE m 1 = p)
    (hq : x ^ (m + 1) / 1 ^ (m + 1) * (1 - p) = q) :
    secondTaylorPolyE 1 (m + 1) x = taylorPolyE m x + q := by
  rw [secondTaylorPolyE_succ, TauCeti.Real.legendreEc_one, hp, hq]

/-- Explicit degree-`0` first Taylor polynomial of `K(x)` at `0`. -/
@[simp, grind =]
theorem taylorPolyK_zero (x : ℝ) : taylorPolyK 0 x = π / 2 := by simp [taylorPolyK_def]

/-- Explicit degree-`1` first Taylor polynomial of `K(x)` at `0`. -/
theorem taylorPolyK_one (x : ℝ) : taylorPolyK 1 x = π / 2 :=
  (taylorPolyK_two_mul_eq_succ 0 x).symm.trans (taylorPolyK_zero x)

/-- Explicit degree-`2` first Taylor polynomial of `K(x)` at `0`. -/
theorem taylorPolyK_two (x : ℝ) : taylorPolyK 2 x = π / 2 + π / 8 * x ^ 2 := by
  rw [taylorPolyK_step (m := 0) rfl, Nat.mul_zero, taylorPolyK_zero, Real.centralBinomHalf_one]
  ring

/-- Explicit degree-`3` first Taylor polynomial of `K(x)` at `0`. -/
theorem taylorPolyK_three (x : ℝ) : taylorPolyK 3 x = π / 2 + π / 8 * x ^ 2 :=
  (taylorPolyK_two_mul_eq_succ 1 x).symm.trans (taylorPolyK_two x)

/-- Explicit degree-`4` first Taylor polynomial of `K(x)` at `0`. -/
theorem taylorPolyK_four (x : ℝ) :
    taylorPolyK 4 x = π / 2 + π / 8 * x ^ 2 + 9 * π / 128 * x ^ 4 := by
  rw [taylorPolyK_step (m := 1) rfl, taylorPolyK_two, Real.centralBinomHalf_two]; ring

/-- Explicit degree-`5` first Taylor polynomial of `K(x)` at `0`. -/
theorem taylorPolyK_five (x : ℝ) :
    taylorPolyK 5 x = π / 2 + π / 8 * x ^ 2 + 9 * π / 128 * x ^ 4 :=
  (taylorPolyK_two_mul_eq_succ 2 x).symm.trans (taylorPolyK_four x)

/-- Explicit degree-`6` first Taylor polynomial of `K(x)` at `0`. -/
theorem taylorPolyK_six (x : ℝ) :
    taylorPolyK 6 x = π / 2 + π / 8 * x ^ 2 + 9 * π / 128 * x ^ 4 + 25 * π / 512 * x ^ 6 := by
  rw [taylorPolyK_step (m := 2) rfl, taylorPolyK_four, cbh_three]; ring

/-- Explicit degree-`7` first Taylor polynomial of `K(x)` at `0`. -/
theorem taylorPolyK_seven (x : ℝ) :
    taylorPolyK 7 x = π / 2 + π / 8 * x ^ 2 + 9 * π / 128 * x ^ 4 + 25 * π / 512 * x ^ 6 :=
  (taylorPolyK_two_mul_eq_succ 3 x).symm.trans (taylorPolyK_six x)

/-- Explicit degree-`8` first Taylor polynomial of `K(x)` at `0`. -/
theorem taylorPolyK_eight (x : ℝ) :
    taylorPolyK 8 x = π / 2 + π / 8 * x ^ 2 + 9 * π / 128 * x ^ 4 + 25 * π / 512 * x ^ 6 +
      1225 * π / 32768 * x ^ 8 := by
  rw [taylorPolyK_step (m := 3) rfl, taylorPolyK_six, cbh_four]; ring

/-- Explicit degree-`9` first Taylor polynomial of `K(x)` at `0`. -/
theorem taylorPolyK_nine (x : ℝ) :
    taylorPolyK 9 x = π / 2 + π / 8 * x ^ 2 + 9 * π / 128 * x ^ 4 + 25 * π / 512 * x ^ 6 +
      1225 * π / 32768 * x ^ 8 :=
  (taylorPolyK_two_mul_eq_succ 4 x).symm.trans (taylorPolyK_eight x)

/-- Explicit degree-`10` first Taylor polynomial of `K(x)` at `0`. -/
theorem taylorPolyK_ten (x : ℝ) :
    taylorPolyK 10 x = π / 2 + π / 8 * x ^ 2 + 9 * π / 128 * x ^ 4 + 25 * π / 512 * x ^ 6 +
      1225 * π / 32768 * x ^ 8 + 3969 * π / 131072 * x ^ 10 := by
  rw [taylorPolyK_step (m := 4) rfl, taylorPolyK_eight, cbh_five]; ring

/-- Explicit degree-`0` second Taylor polynomial of `K(x)` at `0` relative to `β`. -/
theorem secondTaylorPolyK_zero_eq (β x : ℝ) : secondTaylorPolyK β 0 x = TauCeti.Real.legendreK β :=
  (rfl)

/-- Explicit degree-`1` second Taylor polynomial of `K(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyK_one_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyK β 1 x =
      taylorPolyK 0 x + (TauCeti.Real.legendreK β / β - π / (2 * β)) * x :=
  secondK_step 0 (taylorPolyK_zero β) (by field_simp [hβ]; ring)

/-- Explicit degree-`2` second Taylor polynomial of `K(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyK_two_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyK β 2 x =
      taylorPolyK 1 x + (TauCeti.Real.legendreK β / β ^ 2 - π / (2 * β ^ 2)) * x ^ 2 :=
  secondK_step 1 (taylorPolyK_one β) (by field_simp [hβ]; ring)

/-- Explicit degree-`3` second Taylor polynomial of `K(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyK_three_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyK β 3 x = taylorPolyK 2 x +
      (TauCeti.Real.legendreK β / β ^ 3 - π / (2 * β ^ 3) - π / (8 * β)) * x ^ 3 :=
  secondK_step 2 (taylorPolyK_two β) (by field_simp [hβ]; ring)

/-- Explicit degree-`4` second Taylor polynomial of `K(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyK_four_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyK β 4 x = taylorPolyK 3 x +
      (TauCeti.Real.legendreK β / β ^ 4 - π / (2 * β ^ 4) - π / (8 * β ^ 2)) * x ^ 4 :=
  secondK_step 3 (taylorPolyK_three β) (by field_simp [hβ]; ring)

/-- Explicit degree-`5` second Taylor polynomial of `K(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyK_five_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyK β 5 x = taylorPolyK 4 x +
      (TauCeti.Real.legendreK β / β ^ 5 - π / (2 * β ^ 5) - π / (8 * β ^ 3) -
        9 * π / (128 * β)) * x ^ 5 :=
  secondK_step 4 (taylorPolyK_four β) (by field_simp [hβ]; ring)

/-- Explicit degree-`6` second Taylor polynomial of `K(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyK_six_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyK β 6 x = taylorPolyK 5 x +
      (TauCeti.Real.legendreK β / β ^ 6 - π / (2 * β ^ 6) - π / (8 * β ^ 4) -
        9 * π / (128 * β ^ 2)) * x ^ 6 :=
  secondK_step 5 (taylorPolyK_five β) (by field_simp [hβ]; ring)

/-- Explicit degree-`7` second Taylor polynomial of `K(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyK_seven_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyK β 7 x = taylorPolyK 6 x +
      (TauCeti.Real.legendreK β / β ^ 7 - π / (2 * β ^ 7) - π / (8 * β ^ 5) -
        9 * π / (128 * β ^ 3) - 25 * π / (512 * β)) * x ^ 7 :=
  secondK_step 6 (taylorPolyK_six β) (by field_simp [hβ]; ring)

/-- Explicit degree-`8` second Taylor polynomial of `K(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyK_eight_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyK β 8 x = taylorPolyK 7 x +
      (TauCeti.Real.legendreK β / β ^ 8 - π / (2 * β ^ 8) - π / (8 * β ^ 6) -
        9 * π / (128 * β ^ 4) - 25 * π / (512 * β ^ 2)) * x ^ 8 :=
  secondK_step 7 (taylorPolyK_seven β) (by field_simp [hβ]; ring)

/-- Explicit degree-`9` second Taylor polynomial of `K(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyK_nine_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyK β 9 x = taylorPolyK 8 x +
      (TauCeti.Real.legendreK β / β ^ 9 - π / (2 * β ^ 9) - π / (8 * β ^ 7) -
        9 * π / (128 * β ^ 5) - 25 * π / (512 * β ^ 3) - 1225 * π / (32768 * β)) * x ^ 9 :=
  secondK_step 8 (taylorPolyK_eight β) (by field_simp [hβ]; ring)

/-- Explicit degree-`10` second Taylor polynomial of `K(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyK_ten_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyK β 10 x = taylorPolyK 9 x +
      (TauCeti.Real.legendreK β / β ^ 10 - π / (2 * β ^ 10) - π / (8 * β ^ 8) -
        9 * π / (128 * β ^ 6) - 25 * π / (512 * β ^ 4) - 1225 * π / (32768 * β ^ 2)) * x ^ 10 :=
  secondK_step 9 (taylorPolyK_nine β) (by field_simp [hβ]; ring)

/-- Explicit degree-`0` first Taylor polynomial of `E(x)` at `0`. -/
@[simp, grind =]
theorem taylorPolyE_zero (x : ℝ) : taylorPolyE 0 x = π / 2 := by simp [taylorPolyE_def]

/-- Explicit degree-`1` first Taylor polynomial of `E(x)` at `0`. -/
theorem taylorPolyE_one (x : ℝ) : taylorPolyE 1 x = π / 2 :=
  (taylorPolyE_two_mul_eq_succ 0 x).symm.trans (taylorPolyE_zero x)

/-- Explicit degree-`2` first Taylor polynomial of `E(x)` at `0`. -/
theorem taylorPolyE_two (x : ℝ) : taylorPolyE 2 x = π / 2 - π / 8 * x ^ 2 := by
  rw [taylorPolyE_step (m := 0) rfl, Nat.mul_zero, taylorPolyE_zero, Real.centralBinomHalf_one]
  field_simp; ring

/-- Explicit degree-`3` first Taylor polynomial of `E(x)` at `0`. -/
theorem taylorPolyE_three (x : ℝ) : taylorPolyE 3 x = π / 2 - π / 8 * x ^ 2 :=
  (taylorPolyE_two_mul_eq_succ 1 x).symm.trans (taylorPolyE_two x)

/-- Explicit degree-`4` first Taylor polynomial of `E(x)` at `0`. -/
theorem taylorPolyE_four (x : ℝ) :
    taylorPolyE 4 x = π / 2 - π / 8 * x ^ 2 - 3 * π / 128 * x ^ 4 := by
  rw [taylorPolyE_step (m := 1) rfl, taylorPolyE_two, Real.centralBinomHalf_two]; field_simp; ring

/-- Explicit degree-`5` first Taylor polynomial of `E(x)` at `0`. -/
theorem taylorPolyE_five (x : ℝ) :
    taylorPolyE 5 x = π / 2 - π / 8 * x ^ 2 - 3 * π / 128 * x ^ 4 :=
  (taylorPolyE_two_mul_eq_succ 2 x).symm.trans (taylorPolyE_four x)

/-- Explicit degree-`6` first Taylor polynomial of `E(x)` at `0`. -/
theorem taylorPolyE_six (x : ℝ) :
    taylorPolyE 6 x = π / 2 - π / 8 * x ^ 2 - 3 * π / 128 * x ^ 4 - 5 * π / 512 * x ^ 6 := by
  rw [taylorPolyE_step (m := 2) rfl, taylorPolyE_four, cbh_three]; field_simp; ring

/-- Explicit degree-`7` first Taylor polynomial of `E(x)` at `0`. -/
theorem taylorPolyE_seven (x : ℝ) :
    taylorPolyE 7 x = π / 2 - π / 8 * x ^ 2 - 3 * π / 128 * x ^ 4 - 5 * π / 512 * x ^ 6 :=
  (taylorPolyE_two_mul_eq_succ 3 x).symm.trans (taylorPolyE_six x)

/-- Explicit degree-`8` first Taylor polynomial of `E(x)` at `0`. -/
theorem taylorPolyE_eight (x : ℝ) :
    taylorPolyE 8 x = π / 2 - π / 8 * x ^ 2 - 3 * π / 128 * x ^ 4 - 5 * π / 512 * x ^ 6 -
      175 * π / 32768 * x ^ 8 := by
  rw [taylorPolyE_step (m := 3) rfl, taylorPolyE_six, cbh_four]; field_simp; ring

/-- Explicit degree-`9` first Taylor polynomial of `E(x)` at `0`. -/
theorem taylorPolyE_nine (x : ℝ) :
    taylorPolyE 9 x = π / 2 - π / 8 * x ^ 2 - 3 * π / 128 * x ^ 4 - 5 * π / 512 * x ^ 6 -
      175 * π / 32768 * x ^ 8 :=
  (taylorPolyE_two_mul_eq_succ 4 x).symm.trans (taylorPolyE_eight x)

/-- Explicit degree-`10` first Taylor polynomial of `E(x)` at `0`. -/
theorem taylorPolyE_ten (x : ℝ) :
    taylorPolyE 10 x = π / 2 - π / 8 * x ^ 2 - 3 * π / 128 * x ^ 4 - 5 * π / 512 * x ^ 6 -
      175 * π / 32768 * x ^ 8 - 441 * π / 131072 * x ^ 10 := by
  rw [taylorPolyE_step (m := 4) rfl, taylorPolyE_eight, cbh_five]; field_simp; ring

/-- Explicit degree-`0` second Taylor polynomial of `E(x)` at `0` for `β = 1`. -/
theorem secondTaylorPolyE_one_zero (x : ℝ) : secondTaylorPolyE 1 0 x = 1 :=
  (secondTaylorPolyE_zero 1 x).trans TauCeti.Real.legendreEc_one

/-- Explicit degree-`1` second Taylor polynomial of `E(x)` at `0` for `β = 1`. -/
theorem secondTaylorPolyE_one_one (x : ℝ) :
    secondTaylorPolyE 1 1 x = taylorPolyE 0 x + (1 - π / 2) * x :=
  secondE_one_step 0 (taylorPolyE_zero 1) (by ring)

/-- Explicit degree-`2` second Taylor polynomial of `E(x)` at `0` for `β = 1`. -/
theorem secondTaylorPolyE_one_two (x : ℝ) :
    secondTaylorPolyE 1 2 x = taylorPolyE 1 x + (1 - π / 2) * x ^ 2 :=
  secondE_one_step 1 (taylorPolyE_one 1) (by ring)

/-- Explicit degree-`3` second Taylor polynomial of `E(x)` at `0` for `β = 1`. -/
theorem secondTaylorPolyE_one_three (x : ℝ) :
    secondTaylorPolyE 1 3 x = taylorPolyE 2 x + (1 - 3 * π / 8) * x ^ 3 :=
  secondE_one_step 2 (taylorPolyE_two 1) (by ring)

/-- Explicit degree-`4` second Taylor polynomial of `E(x)` at `0` for `β = 1`. -/
theorem secondTaylorPolyE_one_four (x : ℝ) :
    secondTaylorPolyE 1 4 x = taylorPolyE 3 x + (1 - 3 * π / 8) * x ^ 4 :=
  secondE_one_step 3 (taylorPolyE_three 1) (by ring)

/-- Explicit degree-`5` second Taylor polynomial of `E(x)` at `0` for `β = 1`. -/
theorem secondTaylorPolyE_one_five (x : ℝ) :
    secondTaylorPolyE 1 5 x = taylorPolyE 4 x + (1 - 45 * π / 128) * x ^ 5 :=
  secondE_one_step 4 (taylorPolyE_four 1) (by ring)

/-- Explicit degree-`6` second Taylor polynomial of `E(x)` at `0` for `β = 1`. -/
theorem secondTaylorPolyE_one_six (x : ℝ) :
    secondTaylorPolyE 1 6 x = taylorPolyE 5 x + (1 - 45 * π / 128) * x ^ 6 :=
  secondE_one_step 5 (taylorPolyE_five 1) (by ring)

/-- Explicit degree-`7` second Taylor polynomial of `E(x)` at `0` for `β = 1`. -/
theorem secondTaylorPolyE_one_seven (x : ℝ) :
    secondTaylorPolyE 1 7 x = taylorPolyE 6 x + (1 - 175 * π / 512) * x ^ 7 :=
  secondE_one_step 6 (taylorPolyE_six 1) (by ring)

/-- Explicit degree-`8` second Taylor polynomial of `E(x)` at `0` for `β = 1`. -/
theorem secondTaylorPolyE_one_eight (x : ℝ) :
    secondTaylorPolyE 1 8 x = taylorPolyE 7 x + (1 - 175 * π / 512) * x ^ 8 :=
  secondE_one_step 7 (taylorPolyE_seven 1) (by ring)

/-- Explicit degree-`9` second Taylor polynomial of `E(x)` at `0` for `β = 1`. -/
theorem secondTaylorPolyE_one_nine (x : ℝ) :
    secondTaylorPolyE 1 9 x = taylorPolyE 8 x + (1 - 11025 * π / 32768) * x ^ 9 :=
  secondE_one_step 8 (taylorPolyE_eight 1) (by ring)

/-- Explicit degree-`10` second Taylor polynomial of `E(x)` at `0` for `β = 1`. -/
theorem secondTaylorPolyE_one_ten (x : ℝ) :
    secondTaylorPolyE 1 10 x = taylorPolyE 9 x + (1 - 11025 * π / 32768) * x ^ 10 :=
  secondE_one_step 9 (taylorPolyE_nine 1) (by ring)

/-- Explicit degree-`0` first Taylor polynomial of `D(x)` at `0`. -/
@[simp, grind =]
theorem taylorPolyD_zero (x : ℝ) : taylorPolyD 0 x = π / 4 := by
  rw [taylorPolyD_def]
  simp only [Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
    mul_zero, div_one, pow_zero, mul_one, doubleFactorial_succ_div 0, Real.centralBinomHalf_one]
  ring

/-- Explicit degree-`1` first Taylor polynomial of `D(x)` at `0`. -/
theorem taylorPolyD_one (x : ℝ) : taylorPolyD 1 x = π / 4 :=
  (taylorPolyD_two_mul_eq_succ 0 x).symm.trans (taylorPolyD_zero x)

/-- Explicit degree-`2` first Taylor polynomial of `D(x)` at `0`. -/
theorem taylorPolyD_two (x : ℝ) : taylorPolyD 2 x = π / 4 + 3 * π / 32 * x ^ 2 := by
  rw [taylorPolyD_step (m := 0) rfl, Nat.mul_zero, taylorPolyD_zero, Real.centralBinomHalf_two]
  field_simp; ring

/-- Explicit degree-`3` first Taylor polynomial of `D(x)` at `0`. -/
theorem taylorPolyD_three (x : ℝ) : taylorPolyD 3 x = π / 4 + 3 * π / 32 * x ^ 2 :=
  (taylorPolyD_two_mul_eq_succ 1 x).symm.trans (taylorPolyD_two x)

/-- Explicit degree-`4` first Taylor polynomial of `D(x)` at `0`. -/
theorem taylorPolyD_four (x : ℝ) :
    taylorPolyD 4 x = π / 4 + 3 * π / 32 * x ^ 2 + 15 * π / 256 * x ^ 4 := by
  rw [taylorPolyD_step (m := 1) rfl, taylorPolyD_two, cbh_three]; field_simp; ring

/-- Explicit degree-`5` first Taylor polynomial of `D(x)` at `0`. -/
theorem taylorPolyD_five (x : ℝ) :
    taylorPolyD 5 x = π / 4 + 3 * π / 32 * x ^ 2 + 15 * π / 256 * x ^ 4 :=
  (taylorPolyD_two_mul_eq_succ 2 x).symm.trans (taylorPolyD_four x)

/-- Explicit degree-`6` first Taylor polynomial of `D(x)` at `0`. -/
theorem taylorPolyD_six (x : ℝ) :
    taylorPolyD 6 x = π / 4 + 3 * π / 32 * x ^ 2 + 15 * π / 256 * x ^ 4 + 175 * π / 4096 * x ^ 6 :=
  by rw [taylorPolyD_step (m := 2) rfl, taylorPolyD_four, cbh_four]; field_simp; ring

/-- Explicit degree-`7` first Taylor polynomial of `D(x)` at `0`. -/
theorem taylorPolyD_seven (x : ℝ) :
    taylorPolyD 7 x = π / 4 + 3 * π / 32 * x ^ 2 + 15 * π / 256 * x ^ 4 + 175 * π / 4096 * x ^ 6 :=
  (taylorPolyD_two_mul_eq_succ 3 x).symm.trans (taylorPolyD_six x)

/-- Explicit degree-`8` first Taylor polynomial of `D(x)` at `0`. -/
theorem taylorPolyD_eight (x : ℝ) :
    taylorPolyD 8 x = π / 4 + 3 * π / 32 * x ^ 2 + 15 * π / 256 * x ^ 4 + 175 * π / 4096 * x ^ 6 +
      2205 * π / 65536 * x ^ 8 := by
  rw [taylorPolyD_step (m := 3) rfl, taylorPolyD_six, cbh_five]; field_simp; ring

/-- Explicit degree-`9` first Taylor polynomial of `D(x)` at `0`. -/
theorem taylorPolyD_nine (x : ℝ) :
    taylorPolyD 9 x = π / 4 + 3 * π / 32 * x ^ 2 + 15 * π / 256 * x ^ 4 + 175 * π / 4096 * x ^ 6 +
      2205 * π / 65536 * x ^ 8 :=
  (taylorPolyD_two_mul_eq_succ 4 x).symm.trans (taylorPolyD_eight x)

/-- Explicit degree-`10` first Taylor polynomial of `D(x)` at `0`. -/
theorem taylorPolyD_ten (x : ℝ) :
    taylorPolyD 10 x = π / 4 + 3 * π / 32 * x ^ 2 + 15 * π / 256 * x ^ 4 +
      175 * π / 4096 * x ^ 6 + 2205 * π / 65536 * x ^ 8 + 14553 * π / 524288 * x ^ 10 := by
  rw [taylorPolyD_step (m := 4) rfl, taylorPolyD_eight, cbh_six]; field_simp; ring

/-- Explicit degree-`0` second Taylor polynomial of `D(x)` at `0` relative to `β`. -/
theorem secondTaylorPolyD_zero_eq (β x : ℝ) : secondTaylorPolyD β 0 x = ellipticD β := (rfl)

/-- Explicit degree-`1` second Taylor polynomial of `D(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyD_one_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyD β 1 x = taylorPolyD 0 x + (ellipticD β / β - π / (4 * β)) * x :=
  secondD_step 0 (taylorPolyD_zero β) (by field_simp [hβ]; ring)

/-- Explicit degree-`2` second Taylor polynomial of `D(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyD_two_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyD β 2 x = taylorPolyD 1 x + (ellipticD β / β ^ 2 - π / (4 * β ^ 2)) * x ^ 2 :=
  secondD_step 1 (taylorPolyD_one β) (by field_simp [hβ]; ring)

/-- Explicit degree-`3` second Taylor polynomial of `D(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyD_three_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyD β 3 x = taylorPolyD 2 x +
      (ellipticD β / β ^ 3 - π / (4 * β ^ 3) - 3 * π / (32 * β)) * x ^ 3 :=
  secondD_step 2 (taylorPolyD_two β) (by field_simp [hβ]; ring)

/-- Explicit degree-`4` second Taylor polynomial of `D(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyD_four_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyD β 4 x = taylorPolyD 3 x +
      (ellipticD β / β ^ 4 - π / (4 * β ^ 4) - 3 * π / (32 * β ^ 2)) * x ^ 4 :=
  secondD_step 3 (taylorPolyD_three β) (by field_simp [hβ]; ring)

/-- Explicit degree-`5` second Taylor polynomial of `D(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyD_five_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyD β 5 x = taylorPolyD 4 x +
      (ellipticD β / β ^ 5 - π / (4 * β ^ 5) - 3 * π / (32 * β ^ 3) -
        15 * π / (256 * β)) * x ^ 5 :=
  secondD_step 4 (taylorPolyD_four β) (by field_simp [hβ]; ring)

/-- Explicit degree-`6` second Taylor polynomial of `D(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyD_six_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyD β 6 x = taylorPolyD 5 x +
      (ellipticD β / β ^ 6 - π / (4 * β ^ 6) - 3 * π / (32 * β ^ 4) -
        15 * π / (256 * β ^ 2)) * x ^ 6 :=
  secondD_step 5 (taylorPolyD_five β) (by field_simp [hβ]; ring)

/-- Explicit degree-`7` second Taylor polynomial of `D(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyD_seven_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyD β 7 x = taylorPolyD 6 x +
      (ellipticD β / β ^ 7 - π / (4 * β ^ 7) - 3 * π / (32 * β ^ 5) -
        15 * π / (256 * β ^ 3) - 175 * π / (4096 * β)) * x ^ 7 :=
  secondD_step 6 (taylorPolyD_six β) (by field_simp [hβ]; ring)

/-- Explicit degree-`8` second Taylor polynomial of `D(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyD_eight_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyD β 8 x = taylorPolyD 7 x +
      (ellipticD β / β ^ 8 - π / (4 * β ^ 8) - 3 * π / (32 * β ^ 6) -
        15 * π / (256 * β ^ 4) - 175 * π / (4096 * β ^ 2)) * x ^ 8 :=
  secondD_step 7 (taylorPolyD_seven β) (by field_simp [hβ]; ring)

/-- Explicit degree-`9` second Taylor polynomial of `D(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyD_nine_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyD β 9 x = taylorPolyD 8 x +
      (ellipticD β / β ^ 9 - π / (4 * β ^ 9) - 3 * π / (32 * β ^ 7) -
        15 * π / (256 * β ^ 5) - 175 * π / (4096 * β ^ 3) - 2205 * π / (65536 * β)) * x ^ 9 :=
  secondD_step 8 (taylorPolyD_eight β) (by field_simp [hβ]; ring)

/-- Explicit degree-`10` second Taylor polynomial of `D(x)` at `0` for `β ≠ 0`. -/
theorem secondTaylorPolyD_ten_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) :
    secondTaylorPolyD β 10 x = taylorPolyD 9 x +
      (ellipticD β / β ^ 10 - π / (4 * β ^ 10) - 3 * π / (32 * β ^ 8) -
        15 * π / (256 * β ^ 6) - 175 * π / (4096 * β ^ 4) -
        2205 * π / (65536 * β ^ 2)) * x ^ 10 :=
  secondD_step 9 (taylorPolyD_nine β) (by field_simp [hβ]; ring)

/-! ### 4. Odd-degree counterexamples on `[-β, 0)` -/

/-- At `β = 1 / 2 ∈ (0, 1)` and `x = -1 / 2 ∈ [-β, β]`, the odd-degree upper bound
`K(x) ≤ secondTaylorPolyK β 1 x` fails. -/
theorem not_legendreK_le_secondTaylorPolyK_neg :
    ¬ (TauCeti.Real.legendreK (-1 / 2) ≤ secondTaylorPolyK (1 / 2) 1 (-1 / 2)) := by
  have hK := taylorPolyK_le_legendreK 2 (x := 1 / 2) (by norm_num)
  rw [taylorPolyK_two] at hK
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, TauCeti.Real.legendreK_neg, secondTaylorPolyK_succ,
    taylorPolyK_zero, taylorPolyK_zero]
  linarith [Real.pi_pos]

/-- At `β = 1 / 2 ∈ (0, 1)` and `x = -1 / 2 ∈ [-β, β]`, the odd-degree monotonicity step
`secondTaylorPolyK β 2 x ≤ secondTaylorPolyK β 1 x` fails. -/
theorem not_secondTaylorPolyK_two_le_one_neg :
    ¬ (secondTaylorPolyK (1 / 2) 2 (-1 / 2) ≤ secondTaylorPolyK (1 / 2) 1 (-1 / 2)) := by
  have hK := taylorPolyK_le_legendreK 2 (x := 1 / 2) (by norm_num)
  rw [taylorPolyK_two] at hK
  simp only [secondTaylorPolyK_succ, taylorPolyK_zero, taylorPolyK_one]
  linarith [Real.pi_pos]

/-- At `β = 1 ∈ (0, 1]` and `x = -1 ∈ [-β, β]`, the odd-degree lower bound
`secondTaylorPolyE β 1 x ≤ E(x)` fails. -/
theorem not_secondTaylorPolyE_le_legendreEc_neg_one :
    ¬ (secondTaylorPolyE 1 1 (-1) ≤ TauCeti.Real.legendreEc (-1)) := by
  have hE := legendreEc_le_taylorPolyE 2 (x := 1) (by norm_num)
  rw [TauCeti.Real.legendreEc_one, taylorPolyE_two] at hE
  rw [secondTaylorPolyE_one_one, taylorPolyE_zero, TauCeti.Real.legendreEc_neg,
    TauCeti.Real.legendreEc_one]
  linarith

/-- At `β = 1 ∈ (0, 1]` and `x = -1 ∈ [-β, β]`, the odd-degree monotonicity step
`secondTaylorPolyE β 1 x ≤ secondTaylorPolyE β 2 x` fails. -/
theorem not_secondTaylorPolyE_one_le_two_neg_one :
    ¬ (secondTaylorPolyE 1 1 (-1) ≤ secondTaylorPolyE 1 2 (-1)) := by
  have hE := legendreEc_le_taylorPolyE 2 (x := 1) (by norm_num)
  rw [TauCeti.Real.legendreEc_one, taylorPolyE_two] at hE
  rw [secondTaylorPolyE_one_one, secondTaylorPolyE_one_two, taylorPolyE_zero, taylorPolyE_one]
  linarith

/-- At an interior parameter `β = 1 / 2 ∈ (0, 1)` and `x = -1 / 2 ∈ [-β, β]`, the odd-degree lower
bound `secondTaylorPolyE β 1 x ≤ E(x)` also fails. -/
theorem not_secondTaylorPolyE_le_legendreEc_neg_half :
    ¬ (secondTaylorPolyE (1 / 2) 1 (-1 / 2) ≤ TauCeti.Real.legendreEc (-1 / 2)) := by
  have hE := legendreEc_le_taylorPolyE 2 (x := 1 / 2) (by norm_num)
  rw [taylorPolyE_two] at hE
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, TauCeti.Real.legendreEc_neg,
    secondTaylorPolyE_succ, taylorPolyE_zero, taylorPolyE_zero]
  linarith [Real.pi_pos]

/-- At `β = 1 / 2 ∈ (0, 1)` and `x = -1 / 2 ∈ [-β, β]`, the odd-degree upper bound
`D(x) ≤ secondTaylorPolyD β 1 x` fails. -/
theorem not_ellipticD_le_secondTaylorPolyD_neg :
    ¬ (ellipticD (-1 / 2) ≤ secondTaylorPolyD (1 / 2) 1 (-1 / 2)) := by
  have hD := taylorPolyD_le_ellipticD 2 (x := 1 / 2) (by norm_num)
  rw [taylorPolyD_two] at hD
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, ellipticD_neg, secondTaylorPolyD_succ,
    taylorPolyD_zero, taylorPolyD_zero]
  linarith [Real.pi_pos]

/-- At `β = 1 / 2 ∈ (0, 1)` and `x = -1 / 2 ∈ [-β, β]`, the odd-degree monotonicity step
`secondTaylorPolyD β 2 x ≤ secondTaylorPolyD β 1 x` fails. -/
theorem not_secondTaylorPolyD_two_le_one_neg :
    ¬ (secondTaylorPolyD (1 / 2) 2 (-1 / 2) ≤ secondTaylorPolyD (1 / 2) 1 (-1 / 2)) := by
  have hD := taylorPolyD_le_ellipticD 2 (x := 1 / 2) (by norm_num)
  rw [taylorPolyD_two] at hD
  simp only [secondTaylorPolyD_succ, taylorPolyD_zero, taylorPolyD_one]
  linarith [Real.pi_pos]

end

end Papers.arxiv_2403_04944.HugelschafferCurve
