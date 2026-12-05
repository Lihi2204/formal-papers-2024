module

/- Source paper attribution (adapted work):
   Adapted from: Helmut Prodinger, "Prefixes of Stanley's Catalan paths with odd returns to the
   x-axis -- standard version and skew Catalan-Stanley paths", arXiv:2402.01429 (v1),
   https://arxiv.org/abs/2402.01429. Copyright (c) 2024 Helmut Prodinger, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.PowerSeries.Expand
public import Papers.arxiv_2402_01429.KernelMethod
public import Papers.arxiv_2402_01429.SkewPaths

/-!
# Skew Stanley--Dyck Prefix Generating Functions and Kernel Method Solution

Formalization of the generating-function and kernel-method derivations in Section 3 of Helmut
Prodinger, *Prefixes of Stanley's Catalan paths with odd returns to the $x$-axis -- standard
version and skew Catalan-Stanley paths* (`arXiv:2402.01429v1`, lines 649--757).

## Main declarations

- `Combinatorics.skewESeq`, `Combinatorics.skewFSeq`, `Combinatorics.skewGSeq`,
  `Combinatorics.skewHSeq`, `Combinatorics.skewKSeq`, `Combinatorics.skewPrefixGF`,
  `Combinatorics.skewWordGF`: univariate state, prefix, and word series in `ℚ⟦X⟧`.
- `Combinatorics.skewE`, `Combinatorics.skewF`, `Combinatorics.skewG`, `Combinatorics.skewH`,
  `Combinatorics.skewK`: bivariate generating series in `ℚ⟦X⟧⟦X⟧`.
- `Combinatorics.isTriangular_skewE`, `Combinatorics.isTriangular_skewF`,
  `Combinatorics.isTriangular_skewG`, `Combinatorics.isTriangular_skewH`,
  `Combinatorics.isTriangular_skewK`, `Combinatorics.evalTri_one_skewSum`,
  `Combinatorics.skewWordGF_eq`: triangularity and specialization at `u = 1` and `u = 0`.
- `Combinatorics.skewESeq_eq_z_mul_succ`, `Combinatorics.skewFSeq_eq_z_mul_succ`,
  `Combinatorics.skewGSeq_zero`, `Combinatorics.skewGSeq_one`,
  `Combinatorics.skewGSeq_succ_of_pos`, `Combinatorics.skewHSeq_eq_z_mul_succ`,
  `Combinatorics.skewKSeq_eq_z_mul_succ`: univariate state generating-series recurrences.
- `Combinatorics.skewE_functional_eq`, `Combinatorics.skewF_functional_eq_evenPartU`,
  `Combinatorics.skewF_functional_eq`, `Combinatorics.skewG_functional_eq`,
  `Combinatorics.skewH_functional_eq_oddPartU`, `Combinatorics.skewH_functional_eq`,
  `Combinatorics.skewK_functional_eq`: coupled bivariate functional equations.
- `Combinatorics.skewV`, `Combinatorics.skewS`, `Combinatorics.skewR2`,
  `Combinatorics.skewS_quadratic`, `Combinatorics.skewR2_quadratic`,
  `Combinatorics.two_mul_X_mul_skewR2`, `Combinatorics.skewKernel_factor`:
  small kernel root $r_2(z)$ via Lagrange inversion and kernel factorization.
- `Combinatorics.skewKernel_mul_skewG`, `Combinatorics.skewG_kernel_divided`,
  `Combinatorics.skewG_zero_kernel_rel`, `Combinatorics.skewE_kernel_divided`,
  `Combinatorics.skewF_kernel_divided`, `Combinatorics.skewH_kernel_divided`,
  `Combinatorics.skewK_kernel_divided`: kernel elimination and divided bivariate equations.
- `Combinatorics.one_add_X_sq_mul_skewESeq_one_add_skewFSeq_one`,
  `Combinatorics.one_add_X_sq_mul_skewHSeq_zero_add_skewKSeq_zero`,
  `Combinatorics.skewESeq_one_mul_eq`, `Combinatorics.skewFSeq_one_mul_eq`,
  `Combinatorics.skewHSeq_zero_mul_eq`, `Combinatorics.skewKSeq_zero_mul_eq`,
  `Combinatorics.skewE_rational_alt`, `Combinatorics.skewF_rational_alt`,
  `Combinatorics.skewG_rational_alt`, `Combinatorics.skewH_rational_alt`,
  `Combinatorics.skewK_rational_alt`: kernel solutions for `(e_1, f_1, h_0, k_0)` and rational
  forms.

## Source correspondence

- `main.tex` (`arXiv:2402.01429v1`, Section 3, lines 649--757,
  789--792):
  - Lines 649--655: `skewESeq_eq_z_mul_succ`, `skewFSeq_eq_z_mul_succ`, `skewGSeq_zero`,
    `skewGSeq_one`, `skewGSeq_succ_of_pos`, `skewHSeq_eq_z_mul_succ`, `skewKSeq_eq_z_mul_succ`.
  - Lines 656--687: `skewE_functional_eq`, `skewF_functional_eq_evenPartU`,
    `skewF_functional_eq`, `skewG_functional_eq`, `skewH_functional_eq_oddPartU`,
    `skewH_functional_eq`, `skewK_functional_eq`.
  - Lines 690--701 & 789--792: `skewV`, `skewS`, `skewR2`, `skewS_quadratic`,
    `skewR2_quadratic`, `two_mul_X_mul_skewR2`, `skewKernel_factor`, `skewKernel_mul_skewG`.
  - Lines 704--706: `skewG_kernel_divided`, `skewG_zero_kernel_rel`.
  - Lines 711--729: `skewE_kernel_divided`, `skewF_kernel_divided`, `skewH_kernel_divided`,
    `skewK_kernel_divided`.
  - Lines 732--742: `one_add_X_sq_mul_skewESeq_one_add_skewFSeq_one`,
    `one_add_X_sq_mul_skewHSeq_zero_add_skewKSeq_zero`, `skewESeq_one_mul_eq`,
    `skewFSeq_one_mul_eq`, `skewHSeq_zero_mul_eq`, `skewKSeq_zero_mul_eq`.
  - Lines 746--756: `skewE_rational_alt`, `skewF_rational_alt`, `skewG_rational_alt`,
    `skewH_rational_alt`, `skewK_rational_alt`.
-/

@[expose] public section

namespace Papers.arxiv_2402_01429

namespace Combinatorics

open PowerSeries

/-! ### Univariate and Bivariate Generating Functions -/

/-- Univariate generating series $e_i(z) = \sum_{n \ge 0} \mathrm{skewECount}(i, n) z^n$. -/
def skewESeq (i : ℕ) : ℚ⟦X⟧ := mk fun n ↦ (skewECount i n : ℚ)
theorem skewESeq_def (i : ℕ) : skewESeq i = mk fun n ↦ (skewECount i n : ℚ) := rfl
@[simp, grind =] theorem coeff_skewESeq (i n : ℕ) :
    coeff n (skewESeq i) = (skewECount i n : ℚ) := coeff_mk n _

/-- Univariate generating series $f_i(z) = \sum_{n \ge 0} \mathrm{skewFCount}(i, n) z^n$. -/
def skewFSeq (i : ℕ) : ℚ⟦X⟧ := mk fun n ↦ (skewFCount i n : ℚ)
theorem skewFSeq_def (i : ℕ) : skewFSeq i = mk fun n ↦ (skewFCount i n : ℚ) := rfl
@[simp, grind =] theorem coeff_skewFSeq (i n : ℕ) :
    coeff n (skewFSeq i) = (skewFCount i n : ℚ) := coeff_mk n _

/-- Univariate generating series $g_i(z) = \sum_{n \ge 0} \mathrm{skewGCount}(i, n) z^n$. -/
def skewGSeq (i : ℕ) : ℚ⟦X⟧ := mk fun n ↦ (skewGCount i n : ℚ)
theorem skewGSeq_def (i : ℕ) : skewGSeq i = mk fun n ↦ (skewGCount i n : ℚ) := rfl
@[simp, grind =] theorem coeff_skewGSeq (i n : ℕ) :
    coeff n (skewGSeq i) = (skewGCount i n : ℚ) := coeff_mk n _

/-- Univariate generating series $h_i(z) = \sum_{n \ge 0} \mathrm{skewHCount}(i, n) z^n$. -/
def skewHSeq (i : ℕ) : ℚ⟦X⟧ := mk fun n ↦ (skewHCount i n : ℚ)
theorem skewHSeq_def (i : ℕ) : skewHSeq i = mk fun n ↦ (skewHCount i n : ℚ) := rfl
@[simp, grind =] theorem coeff_skewHSeq (i n : ℕ) :
    coeff n (skewHSeq i) = (skewHCount i n : ℚ) := coeff_mk n _

/-- Univariate generating series $k_i(z) = \sum_{n \ge 0} \mathrm{skewKCount}(i, n) z^n$. -/
def skewKSeq (i : ℕ) : ℚ⟦X⟧ := mk fun n ↦ (skewKCount i n : ℚ)
theorem skewKSeq_def (i : ℕ) : skewKSeq i = mk fun n ↦ (skewKCount i n : ℚ) := rfl
@[simp, grind =] theorem coeff_skewKSeq (i n : ℕ) :
    coeff n (skewKSeq i) = (skewKCount i n : ℚ) := coeff_mk n _

/-- Total skew Stanley--Dyck prefix generating series
$\sum_{n \ge 0} \mathrm{skewStanleyPrefixCount}(n) z^n$. -/
def skewPrefixGF : ℚ⟦X⟧ := mk fun n ↦ (skewStanleyPrefixCount n : ℚ)
theorem skewPrefixGF_def : skewPrefixGF = mk fun n ↦ (skewStanleyPrefixCount n : ℚ) := rfl
@[simp, grind =] theorem coeff_skewPrefixGF (n : ℕ) :
    coeff n skewPrefixGF = (skewStanleyPrefixCount n : ℚ) := coeff_mk n _

/-- Total skew Stanley--Dyck word generating series
$\sum_{n \ge 0} \mathrm{skewStanleyWordCount}(n) z^n$. -/
def skewWordGF : ℚ⟦X⟧ := mk fun n ↦ (skewStanleyWordCount n : ℚ)
theorem skewWordGF_def : skewWordGF = mk fun n ↦ (skewStanleyWordCount n : ℚ) := rfl
@[simp, grind =] theorem coeff_skewWordGF (n : ℕ) :
    coeff n skewWordGF = (skewStanleyWordCount n : ℚ) := coeff_mk n _

/-- Bivariate generating series $E(u, z) = \sum_{i \ge 1} e_i(z) u^{i-1}$ in `ℚ⟦X⟧⟦X⟧`. -/
noncomputable def skewE : ℚ⟦X⟧⟦X⟧ := bivarOfSeq fun i ↦ skewESeq (i + 1)
theorem skewE_def : skewE = bivarOfSeq fun i ↦ skewESeq (i + 1) := rfl
@[simp, grind =] theorem coeff_skewE (i : ℕ) : coeff i skewE = skewESeq (i + 1) :=
  coeff_bivarOfSeq _ i

/-- Bivariate generating series $F(u, z) = \sum_{i \ge 1} f_i(z) u^{i-1}$ in `ℚ⟦X⟧⟦X⟧`. -/
noncomputable def skewF : ℚ⟦X⟧⟦X⟧ := bivarOfSeq fun i ↦ skewFSeq (i + 1)
theorem skewF_def : skewF = bivarOfSeq fun i ↦ skewFSeq (i + 1) := rfl
@[simp, grind =] theorem coeff_skewF (i : ℕ) : coeff i skewF = skewFSeq (i + 1) :=
  coeff_bivarOfSeq _ i

/-- Bivariate generating series $G(u, z) = \sum_{i \ge 0} g_i(z) u^i$ in `ℚ⟦X⟧⟦X⟧`. -/
noncomputable def skewG : ℚ⟦X⟧⟦X⟧ := bivarOfSeq skewGSeq
theorem skewG_def : skewG = bivarOfSeq skewGSeq := rfl
@[simp, grind =] theorem coeff_skewG (i : ℕ) : coeff i skewG = skewGSeq i := coeff_bivarOfSeq _ i

/-- Bivariate generating series $H(u, z) = \sum_{i \ge 0} h_i(z) u^i$ in `ℚ⟦X⟧⟦X⟧`. -/
noncomputable def skewH : ℚ⟦X⟧⟦X⟧ := bivarOfSeq skewHSeq
theorem skewH_def : skewH = bivarOfSeq skewHSeq := rfl
@[simp, grind =] theorem coeff_skewH (i : ℕ) : coeff i skewH = skewHSeq i := coeff_bivarOfSeq _ i

/-- Bivariate generating series $K(u, z) = \sum_{i \ge 0} k_i(z) u^i$ in `ℚ⟦X⟧⟦X⟧`. -/
noncomputable def skewK : ℚ⟦X⟧⟦X⟧ := bivarOfSeq skewKSeq
theorem skewK_def : skewK = bivarOfSeq skewKSeq := rfl
@[simp, grind =] theorem coeff_skewK (i : ℕ) : coeff i skewK = skewKSeq i := coeff_bivarOfSeq _ i

/-- The bivariate generating series `skewE` is triangular. -/
theorem isTriangular_skewE : IsTriangular skewE :=
  isTriangular_bivarOfSeq_succ fun i n h ↦ by simp [skewECount_eq_zero_of_lt h]

/-- The bivariate generating series `skewF` is triangular. -/
theorem isTriangular_skewF : IsTriangular skewF :=
  isTriangular_bivarOfSeq_succ fun i n h ↦ by simp [skewFCount_eq_zero_of_lt h]

/-- The bivariate generating series `skewG` is triangular. -/
theorem isTriangular_skewG : IsTriangular skewG :=
  isTriangular_bivarOfSeq fun i n h ↦ by simp [skewGCount_eq_zero_of_lt h]

/-- The bivariate generating series `skewH` is triangular. -/
theorem isTriangular_skewH : IsTriangular skewH :=
  isTriangular_bivarOfSeq fun i n h ↦ by simp [skewHCount_eq_zero_of_lt h]

/-- The bivariate generating series `skewK` is triangular. -/
theorem isTriangular_skewK : IsTriangular skewK :=
  isTriangular_bivarOfSeq fun i n h ↦ by simp [skewKCount_eq_zero_of_lt h]

/-- Evaluating $E(u) + F(u) + G(u) + H(u) + K(u)$ at $u = 1$ yields `skewPrefixGF`. -/
theorem evalTri_one_skewSum :
    evalTri 1 skewE + evalTri 1 skewF + evalTri 1 skewG + evalTri 1 skewH + evalTri 1 skewK =
      skewPrefixGF := by
  ext m
  simp only [map_add, coeff_evalTri, mul_one, one_pow, coeff_skewE, coeff_skewF, coeff_skewG,
    coeff_skewH, coeff_skewK, coeff_skewESeq, coeff_skewFSeq, coeff_skewGSeq, coeff_skewHSeq,
    coeff_skewKSeq, coeff_skewPrefixGF, skewStanleyPrefixCount_eq_sum m, Nat.cast_sum,
    Nat.cast_add, ← Finset.sum_add_distrib]

private lemma skewCount_zero_right {P : List SkewDyckStep → Prop} [DecidablePred P]
    (hP : ¬ P []) : ((skewWordsOfLength 0).filter P).card = 0 := by
  have hempty : (skewWordsOfLength 0).filter P = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
      rw [Finset.mem_filter, mem_skewWordsOfLength, List.length_eq_zero_iff] at hw
      exact hP (hw.1 ▸ hw.2)
  simp [hempty]

private lemma skewECount_zero_right (i : ℕ) : skewECount i 0 = 0 :=
  skewCount_zero_right fun h ↦ by simp [isSkewEState_def] at h
private lemma skewFCount_zero_right (i : ℕ) : skewFCount i 0 = 0 :=
  skewCount_zero_right fun h ↦ by simp [isSkewFState_def] at h
private lemma skewHCount_zero_right (i : ℕ) : skewHCount i 0 = 0 :=
  skewCount_zero_right fun h ↦ by simp [isSkewHState_def] at h
private lemma skewKCount_zero_right (i : ℕ) : skewKCount i 0 = 0 :=
  skewCount_zero_right fun h ↦ by simp [isSkewKState_def] at h

/-- Decomposition of the skew Stanley--Dyck word generating series as $1 + h_0(z) + k_0(z)$. -/
theorem skewWordGF_eq : skewWordGF = 1 + skewHSeq 0 + skewKSeq 0 := by
  ext (_ | n)
  · simp only [map_add, coeff_skewWordGF, coeff_one, ↓reduceIte, coeff_skewHSeq, coeff_skewKSeq,
      skewStanleyWordCount_zero, skewHCount_zero_right, skewKCount_zero_right, Nat.cast_one,
      Nat.cast_zero, add_zero]
  · simp [skewStanleyWordCount_eq_succ]

/-! ### State Recurrences and Bivariate Functional Equations -/

/-- State generating-series recurrence for `skewESeq i` when `1 ≤ i`. -/
theorem skewESeq_eq_z_mul_succ {i : ℕ} (hi : 1 ≤ i) :
    skewESeq i =
      (PowerSeries.X : ℚ⟦X⟧) * skewESeq (i + 1) + (PowerSeries.X : ℚ⟦X⟧) * skewFSeq (i + 1) := by
  ext (_ | n)
  · simp [skewECount_zero_right]
  · simp [skewECount_succ hi n]

/-- State generating-series recurrence for `skewFSeq i` when `1 ≤ i`. -/
theorem skewFSeq_eq_z_mul_succ {i : ℕ} (hi : 1 ≤ i) :
    skewFSeq i =
      (PowerSeries.X : ℚ⟦X⟧) * skewESeq (i + 1) + (PowerSeries.X : ℚ⟦X⟧) * skewFSeq (i + 1) +
        if Odd i then (PowerSeries.X : ℚ⟦X⟧) * skewGSeq (i + 1) else 0 := by
  ext (_ | n)
  · split_ifs <;> simp [skewFCount_zero_right]
  · simp only [coeff_skewFSeq, skewFCount_succ hi n, Nat.cast_add, map_add, coeff_succ_X_mul,
      coeff_skewESeq]
    split_ifs <;> simp

/-- At height `0`, `skewGSeq 0 = 1`. -/
@[simp] theorem skewGSeq_zero : skewGSeq 0 = 1 := by ext (_ | n) <;> simp [skewGCount_zero]

/-- At height `1`, `skewGSeq 1 = z + z * skewHSeq 0`. -/
theorem skewGSeq_one :
    skewGSeq 1 = (PowerSeries.X : ℚ⟦X⟧) + (PowerSeries.X : ℚ⟦X⟧) * skewHSeq 0 := by
  ext (_ | n)
  · simp [skewGCount_eq_zero_of_lt (by omega : 0 < 1)]
  · rcases n with _ | k
    · simp [skewGCount_one_succ, skewHCount_zero_right]
    · simp [skewGCount_one_succ, coeff_X]

/-- For `1 ≤ i`, `skewGSeq (i + 1) = z * skewFSeq i + z * skewGSeq i + z * skewHSeq i`. -/
theorem skewGSeq_succ_of_pos {i : ℕ} (hi : 1 ≤ i) :
    skewGSeq (i + 1) =
      (PowerSeries.X : ℚ⟦X⟧) * skewFSeq i + (PowerSeries.X : ℚ⟦X⟧) * skewGSeq i +
        (PowerSeries.X : ℚ⟦X⟧) * skewHSeq i := by
  ext (_ | n)
  · simp [skewGCount_eq_zero_of_lt (by omega : 0 < i + 1)]
  · simp [skewGCount_succ_succ hi n]

/-- State generating-series recurrence for `skewHSeq i`. -/
theorem skewHSeq_eq_z_mul_succ (i : ℕ) :
    skewHSeq i =
      (PowerSeries.X : ℚ⟦X⟧) * skewHSeq (i + 1) +
        (if Even i then (PowerSeries.X : ℚ⟦X⟧) * skewGSeq (i + 1) else 0) +
        (PowerSeries.X : ℚ⟦X⟧) * skewKSeq (i + 1) := by
  ext (_ | n)
  · split_ifs <;> simp [skewHCount_zero_right]
  · simp only [coeff_skewHSeq, skewHCount_succ i n, Nat.cast_add, map_add, coeff_succ_X_mul,
      coeff_skewKSeq]
    split_ifs <;> simp

/-- State generating-series recurrence for `skewKSeq i`. -/
theorem skewKSeq_eq_z_mul_succ (i : ℕ) :
    skewKSeq i =
      (PowerSeries.X : ℚ⟦X⟧) * skewHSeq (i + 1) + (PowerSeries.X : ℚ⟦X⟧) * skewKSeq (i + 1) := by
  ext (_ | n)
  · simp [skewKCount_zero_right]
  · simp [skewKCount_succ i n]

/-- Bivariate functional equation for `skewE`:
$u E(u) = z (E(u) - e_1 + F(u) - f_1)$. -/
theorem skewE_functional_eq :
    X * skewE =
      C (PowerSeries.X : ℚ⟦X⟧) * skewE - C ((PowerSeries.X : ℚ⟦X⟧) * skewESeq 1) +
        C (PowerSeries.X : ℚ⟦X⟧) * skewF - C ((PowerSeries.X : ℚ⟦X⟧) * skewFSeq 1) := by
  ext1 (_ | k)
  · have hE0 : constantCoeff skewE = skewESeq 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewE]
    have hF0 : constantCoeff skewF = skewFSeq 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewF]
    simp only [coeff_zero_eq_constantCoeff_apply, map_add, map_sub, map_mul, constantCoeff_X,
      zero_mul, constantCoeff_C, hE0, hF0]; ring
  · simp only [coeff_succ_X_mul, coeff_skewE, map_add, map_sub, coeff_C_mul, coeff_skewF,
      coeff_C, ite_eq_right (by omega : k + 1 ≠ 0), sub_zero]
    exact skewESeq_eq_z_mul_succ (by omega : 1 ≤ k + 1)

/-- Even-part form of the bivariate functional equation for `skewF`. -/
theorem skewF_functional_eq_evenPartU :
    X ^ 2 * skewF =
      C (PowerSeries.X : ℚ⟦X⟧) * X * skewE - C ((PowerSeries.X : ℚ⟦X⟧) * skewESeq 1) * X +
        C (PowerSeries.X : ℚ⟦X⟧) * X * skewF - C ((PowerSeries.X : ℚ⟦X⟧) * skewFSeq 1) * X +
        C (PowerSeries.X : ℚ⟦X⟧) * evenPartU skewG - C (PowerSeries.X : ℚ⟦X⟧) := by
  ext1 k
  rcases k with _ | _ | k
  · have hG0 : constantCoeff skewG = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewG, skewGSeq_zero]
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_add, map_mul, map_pow,
      constantCoeff_X, constantCoeff_C, constantCoeff_evenPartU, hG0]; ring
  · simp only [sq, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul, map_sub, map_add, coeff_C_mul,
      coeff_skewE, coeff_skewF, coeff_evenPartU, coeff_C, coeff_X, show ¬Even 1 by decide,
      ↓reduceIte]
    rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0)]; ring
  · have hodd : Even (k + 2) ↔ Odd (k + 1) := by rw [Nat.even_add_one, Nat.not_even_iff_odd]
    simp only [sq, mul_assoc, coeff_succ_X_mul, coeff_skewE, coeff_skewF, map_sub, map_add,
      coeff_C_mul, coeff_evenPartU, coeff_skewG, coeff_C, coeff_X,
      ite_eq_right (by omega : k + 2 ≠ 0), ite_eq_right (by omega : k + 2 ≠ 1), mul_zero,
      sub_zero]
    rw [skewFSeq_eq_z_mul_succ (by omega : 1 ≤ k + 1)]; simp only [hodd]
    by_cases hk : Odd (k + 1) <;> simp [hk]

/-- Bivariate functional equation for `skewF`:
$2 u^2 F(u) = 2 z u (E(u) - e_1 + F(u) - f_1) + z (G(u) + G(-u)) - 2 z$. -/
theorem skewF_functional_eq :
    2 * X ^ 2 * skewF =
      2 * C (PowerSeries.X : ℚ⟦X⟧) * X * skewE - 2 * C ((PowerSeries.X : ℚ⟦X⟧) * skewESeq 1) * X +
        2 * C (PowerSeries.X : ℚ⟦X⟧) * X * skewF -
        2 * C ((PowerSeries.X : ℚ⟦X⟧) * skewFSeq 1) * X +
        C (PowerSeries.X : ℚ⟦X⟧) * (skewG + rescale (-1) skewG) -
        2 * C (PowerSeries.X : ℚ⟦X⟧) := by
  linear_combination 2 * skewF_functional_eq_evenPartU +
    C (PowerSeries.X : ℚ⟦X⟧) * two_mul_evenPartU skewG

/-- Bivariate functional equation for `skewG`:
$G(u) - 1 = z u^2 F(u) + z u G(u) + z u H(u)$. -/
theorem skewG_functional_eq :
    skewG - 1 =
      C (PowerSeries.X : ℚ⟦X⟧) * X ^ 2 * skewF + C (PowerSeries.X : ℚ⟦X⟧) * X * skewG +
        C (PowerSeries.X : ℚ⟦X⟧) * X * skewH := by
  ext1 k
  rcases k with _ | _ | k
  · have hG0 : constantCoeff skewG = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewG, skewGSeq_zero]
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_add, map_mul, map_pow, hG0,
      constantCoeff_one, constantCoeff_C, constantCoeff_X]; ring
  · simp only [map_sub, map_add, mul_assoc, sq, coeff_skewG, coeff_one, one_ne_zero, ↓reduceIte,
      sub_zero, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, mul_zero, zero_add, coeff_skewH,
      skewGSeq_one, skewGSeq_zero, mul_one]
  · simp only [map_sub, coeff_skewG, coeff_one, ite_eq_right (by omega : k + 1 + 1 ≠ 0),
      sub_zero, map_add, mul_assoc, coeff_C_mul, sq, coeff_succ_X_mul, coeff_skewF, coeff_skewH]
    exact skewGSeq_succ_of_pos (by omega : 1 ≤ k + 1)

/-- Odd-part form of the bivariate functional equation for `skewH`. -/
theorem skewH_functional_eq_oddPartU :
    X * skewH =
      C (PowerSeries.X : ℚ⟦X⟧) * skewH - C ((PowerSeries.X : ℚ⟦X⟧) * skewHSeq 0) +
        C (PowerSeries.X : ℚ⟦X⟧) * oddPartU skewG +
        C (PowerSeries.X : ℚ⟦X⟧) * skewK - C ((PowerSeries.X : ℚ⟦X⟧) * skewKSeq 0) := by
  ext1 (_ | k)
  · have hH0 : constantCoeff skewH = skewHSeq 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewH]
    have hK0 : constantCoeff skewK = skewKSeq 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewK]
    simp only [coeff_zero_eq_constantCoeff_apply, map_add, map_sub, map_mul, constantCoeff_X,
      zero_mul, constantCoeff_C, constantCoeff_oddPartU, mul_zero, add_zero, hH0, hK0]; ring
  · have hev : Odd (k + 1) ↔ Even k := by rw [Nat.odd_add_one, Nat.not_odd_iff_even]
    simp only [coeff_succ_X_mul, coeff_skewH, coeff_skewK, map_add, map_sub, coeff_C_mul,
      coeff_C, ite_eq_right (by omega : k + 1 ≠ 0), sub_zero, coeff_oddPartU, coeff_skewG]
    rw [skewHSeq_eq_z_mul_succ k]; simp only [hev]
    by_cases hk : Even k <;> simp [hk]

/-- Bivariate functional equation for `skewH`:
$2 u H(u) = 2 z (H(u) - h_0 + K(u) - k_0) + z (G(u) - G(-u))$. -/
theorem skewH_functional_eq :
    2 * X * skewH =
      2 * C (PowerSeries.X : ℚ⟦X⟧) * skewH - 2 * C ((PowerSeries.X : ℚ⟦X⟧) * skewHSeq 0) +
        C (PowerSeries.X : ℚ⟦X⟧) * (skewG - rescale (-1) skewG) +
        2 * C (PowerSeries.X : ℚ⟦X⟧) * skewK - 2 * C ((PowerSeries.X : ℚ⟦X⟧) * skewKSeq 0) := by
  linear_combination 2 * skewH_functional_eq_oddPartU +
    C (PowerSeries.X : ℚ⟦X⟧) * two_mul_oddPartU skewG

/-- Bivariate functional equation for `skewK`:
$u K(u) = z (H(u) - h_0 + K(u) - k_0)$. -/
theorem skewK_functional_eq :
    X * skewK =
      C (PowerSeries.X : ℚ⟦X⟧) * skewH - C ((PowerSeries.X : ℚ⟦X⟧) * skewHSeq 0) +
        C (PowerSeries.X : ℚ⟦X⟧) * skewK - C ((PowerSeries.X : ℚ⟦X⟧) * skewKSeq 0) := by
  ext1 (_ | k)
  · have hH0 : constantCoeff skewH = skewHSeq 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewH]
    have hK0 : constantCoeff skewK = skewKSeq 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewK]
    simp only [coeff_zero_eq_constantCoeff_apply, map_add, map_sub, map_mul, constantCoeff_X,
      zero_mul, constantCoeff_C, hH0, hK0]; ring
  · simp only [coeff_succ_X_mul, coeff_skewK, map_add, map_sub, coeff_C_mul, coeff_skewH,
      coeff_C, ite_eq_right (by omega : k + 1 ≠ 0), sub_zero]
    exact skewKSeq_eq_z_mul_succ k

/-! ### The Kernel Root $r_2(z)$ via Lagrange Inversion and Kernel Factorization -/

/-- Auxiliary Lagrange series $v(Z) \in \mathbb{Q}\llbracket Z \rrbracket$ satisfying
$Z = \frac{v}{1 + 3v + v^2}$. -/
noncomputable def skewV : ℚ⟦X⟧ :=
  lagrangeSeries (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) (by simp)

theorem skewV_def :
    skewV = lagrangeSeries (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 : ℚ⟦X⟧) (by simp) := rfl

@[simp, grind =] theorem constantCoeff_skewV : constantCoeff skewV = 0 :=
  constantCoeff_lagrangeSeries _ _

/-- Quotient series $s(Z) = 2 + v(Z) = \frac{1 + Z - \sqrt{1 - 6Z + 5Z^2}}{2Z}$ (so that
$r_2(z) = z s(z^2)$). -/
noncomputable def skewS : ℚ⟦X⟧ := 2 + skewV

theorem skewS_def : skewS = 2 + skewV := rfl

@[simp, grind =] theorem constantCoeff_skewS : constantCoeff skewS = 2 := by
  rw [skewS_def, map_add, map_ofNat, constantCoeff_skewV, add_zero]

/-- Small kernel root $r_2(z) = z \cdot s(z^2) \in \mathbb{Q}\llbracket z \rrbracket$. -/
noncomputable def skewR2 : ℚ⟦X⟧ := PowerSeries.X * skewS.expand 2 two_ne_zero

theorem skewR2_def : skewR2 = PowerSeries.X * skewS.expand 2 two_ne_zero := rfl

@[simp, grind =] theorem constantCoeff_skewR2 : constantCoeff skewR2 = 0 := by
  rw [skewR2_def, map_mul, constantCoeff_X, zero_mul]

/-- The linear coefficient $[z^1] r_2(z)$ equals `2`. -/
@[simp] theorem coeff_one_skewR2 : coeff 1 skewR2 = 2 := by
  rw [skewR2_def, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_expand,
    constantCoeff_skewS]

/-- Quadratic identity $Z s(Z)^2 - (1 + Z) s(Z) + (2 - Z) = 0$. -/
theorem skewS_quadratic :
    PowerSeries.X * skewS ^ 2 - (1 + PowerSeries.X) * skewS + (2 - PowerSeries.X) = 0 := by
  let φ : ℚ⟦X⟧ := 1 + 3 * PowerSeries.X + PowerSeries.X ^ 2
  have hφ : IsUnit (constantCoeff φ) := by simp [φ]
  have hV : HasSubst skewV := hasSubst_lagrangeSeries φ hφ
  have hsub : φ.subst skewV = 1 + 3 * skewV + skewV ^ 2 := by
    rw [← coe_substAlgHom hV]
    simp only [φ, map_add, map_one, map_mul, map_ofNat, map_pow, coe_substAlgHom, subst_X hV]
  have hlag : skewV = PowerSeries.X * (1 + 3 * skewV + skewV ^ 2) := by
    rw [← hsub, skewV_def]; exact lagrangeSeries_eq_X_mul_subst φ hφ
  rw [skewS_def]; linear_combination -hlag

/-- Quadratic identity $z r_2(z)^2 - (1 + z^2) r_2(z) + z (2 - z^2) = 0$. -/
theorem skewR2_quadratic :
    PowerSeries.X * skewR2 ^ 2 - (1 + PowerSeries.X ^ 2) * skewR2 +
      PowerSeries.X * (2 - PowerSeries.X ^ 2) = 0 := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero) skewS_quadratic
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero, expand_X] at h
  rw [skewR2_def]; linear_combination PowerSeries.X * h

/-- Square-root formula $2 z r_2(z) = 1 + z^2 - \sqrt{1 - 6 z^2 + 5 z^4}$ (line 700). -/
theorem two_mul_X_mul_skewR2 :
    2 * PowerSeries.X * skewR2 =
      1 + PowerSeries.X ^ 2 - posSqrt (1 - 6 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 4) := by
  let S : ℚ⟦X⟧ := 1 + PowerSeries.X ^ 2 - 2 * PowerSeries.X * skewR2
  have hS0 : constantCoeff S = 1 := by simp [S]
  have hS2 : S ^ 2 = 1 - 6 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 4 := by
    dsimp [S]; linear_combination 4 * PowerSeries.X * skewR2_quadratic
  have hS : S = posSqrt (1 - 6 * PowerSeries.X ^ 2 + 5 * PowerSeries.X ^ 4) :=
    eq_posSqrt_of_sq_eq hS0 hS2
  dsimp [S] at hS; linear_combination -hS

/-- Factorization of the bivariate kernel
$z u^2 - (1 + z^2) u + z (2 - z^2) = (u - r_2)(z r_2 - 1 - z^2 + z u)$ (line 696). -/
theorem skewKernel_factor :
    C (PowerSeries.X : ℚ⟦X⟧) * X ^ 2 - C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * X +
        C ((PowerSeries.X : ℚ⟦X⟧) * (2 - PowerSeries.X ^ 2)) =
      (X - C skewR2) *
        (C ((PowerSeries.X : ℚ⟦X⟧) * skewR2 - 1 - PowerSeries.X ^ 2) +
          C (PowerSeries.X : ℚ⟦X⟧) * X) := by
  have hC := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) skewR2_quadratic
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] at hC
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; linear_combination hC

/-! ### Kernel Elimination and Divided Bivariate Equations -/

private lemma rescale_C_eq (a s : ℚ⟦X⟧) : rescale a (C s : ℚ⟦X⟧⟦X⟧) = C s := by
  ext1 (_ | k) <;> simp

private lemma ne_zero_of_constantCoeff_ne_zero {f : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) :
    f ≠ 0 := fun h0 ↦ hf (by rw [h0, map_zero])

private lemma two_mul_X_ne_zero : (2 * X : ℚ⟦X⟧⟦X⟧) ≠ 0 := fun h0 ↦ by
  have h1 : (2 : ℚ) = 0 := by
    simpa [map_ofNat] using congrArg (fun p : ℚ⟦X⟧⟦X⟧ ↦ constantCoeff (coeff 1 p)) h0
  norm_num at h1

private lemma two_mul_X_sq_ne_zero : (2 * X ^ 2 : ℚ⟦X⟧⟦X⟧) ≠ 0 := fun h0 ↦ by
  have h1 : (2 : ℚ) = 0 := by
    simpa [map_ofNat] using congrArg (fun p : ℚ⟦X⟧⟦X⟧ ↦ constantCoeff (coeff 2 p)) h0
  norm_num at h1

private lemma skewF_elim_skewE :
    (X - 2 * C (PowerSeries.X : ℚ⟦X⟧)) * (X ^ 2 * skewF) =
      (X - C (PowerSeries.X : ℚ⟦X⟧)) * (C (PowerSeries.X : ℚ⟦X⟧) * evenPartU skewG -
        C (PowerSeries.X : ℚ⟦X⟧)) -
        C (PowerSeries.X : ℚ⟦X⟧) * X ^ 2 * C (skewESeq 1 + skewFSeq 1) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hid :
      (X - C z) * (X ^ 2 * skewF - (C z * X * skewE - C (z * skewESeq 1) * X +
          C z * X * skewF - C (z * skewFSeq 1) * X + C z * evenPartU skewG - C z)) +
        C z * X * (X * skewE - (C z * skewE - C (z * skewESeq 1) +
          C z * skewF - C (z * skewFSeq 1))) =
      (X - 2 * C z) * (X ^ 2 * skewF) - ((X - C z) * (C z * evenPartU skewG - C z) -
        C z * X ^ 2 * C (skewESeq 1 + skewFSeq 1)) := by
    simp only [map_add, map_mul]; ring
  rw [sub_eq_zero.mpr skewF_functional_eq_evenPartU, sub_eq_zero.mpr skewE_functional_eq,
    mul_zero, mul_zero, add_zero] at hid
  exact sub_eq_zero.mp hid.symm

private lemma skewH_elim_skewK :
    (X - 2 * C (PowerSeries.X : ℚ⟦X⟧)) * (X * skewH) =
      (X - C (PowerSeries.X : ℚ⟦X⟧)) * (C (PowerSeries.X : ℚ⟦X⟧) * oddPartU skewG) -
        C (PowerSeries.X : ℚ⟦X⟧) * X * C (skewHSeq 0 + skewKSeq 0) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hid :
      (X - C z) * (X * skewH - (C z * skewH - C (z * skewHSeq 0) +
          C z * oddPartU skewG + C z * skewK - C (z * skewKSeq 0))) +
        C z * (X * skewK - (C z * skewH - C (z * skewHSeq 0) +
          C z * skewK - C (z * skewKSeq 0))) =
      (X - 2 * C z) * (X * skewH) -
        ((X - C z) * (C z * oddPartU skewG) - C z * X * C (skewHSeq 0 + skewKSeq 0)) := by
    simp only [map_add, map_mul]; ring
  rw [sub_eq_zero.mpr skewH_functional_eq_oddPartU, sub_eq_zero.mpr skewK_functional_eq,
    mul_zero, mul_zero, add_zero] at hid
  exact sub_eq_zero.mp hid.symm

/-- Eliminating $E(u)$, $F(u)$, $H(u)$, and $K(u)$ from the 5-equation system yields the kernel
equation for $G(u)$ (line 690). -/
theorem skewKernel_mul_skewG :
    (C (PowerSeries.X : ℚ⟦X⟧) * X ^ 2 - C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) * X +
        C ((PowerSeries.X : ℚ⟦X⟧) * (2 - PowerSeries.X ^ 2))) * skewG =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * (skewESeq 1 + skewFSeq 1)) * X ^ 2 +
        C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * (skewHSeq 0 + skewKSeq 0) +
          (PowerSeries.X : ℚ⟦X⟧) ^ 2 - 1) * X +
        C ((PowerSeries.X : ℚ⟦X⟧) * (2 - PowerSeries.X ^ 2)) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hid :
      C z * ((X - 2 * C z) * (X ^ 2 * skewF) -
          ((X - C z) * (C z * evenPartU skewG - C z) - C z * X ^ 2 * C (skewESeq 1 + skewFSeq 1))) +
        C z * ((X - 2 * C z) * (X * skewH) -
          ((X - C z) * (C z * oddPartU skewG) - C z * X * C (skewHSeq 0 + skewKSeq 0))) +
        (X - 2 * C z) * (skewG - 1 - (C z * X ^ 2 * skewF + C z * X * skewG + C z * X * skewH)) +
        C z ^ 2 * (X - C z) * (evenPartU skewG + oddPartU skewG - skewG) =
      -(C z * X ^ 2 - C (1 + z ^ 2) * X + C (z * (2 - z ^ 2))) * skewG +
        (C (z ^ 2 * (skewESeq 1 + skewFSeq 1)) * X ^ 2 +
          C (z ^ 2 * (skewHSeq 0 + skewKSeq 0) + z ^ 2 - 1) * X + C (z * (2 - z ^ 2))) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
  rw [sub_eq_zero.mpr skewF_elim_skewE, sub_eq_zero.mpr skewH_elim_skewK,
    sub_eq_zero.mpr skewG_functional_eq, sub_eq_zero.mpr (evenPartU_add_oddPartU skewG)] at hid
  simp only [mul_zero, add_zero] at hid
  linear_combination hid

/-- Dividing out the bad factor $u - r_2$ from the kernel equation for $G(u)$ (lines 704--706; note
the source prints a minor typo $f_0$ for $f_1$ in the numerator coefficient of $u$). -/
theorem skewG_kernel_divided :
    (C ((PowerSeries.X : ℚ⟦X⟧) * skewR2 - 1 - PowerSeries.X ^ 2) +
        C (PowerSeries.X : ℚ⟦X⟧) * X) * skewG =
      C (skewR2 * (PowerSeries.X : ℚ⟦X⟧) ^ 2 * (skewESeq 1 + skewFSeq 1) +
          (PowerSeries.X : ℚ⟦X⟧) ^ 2 * (skewHSeq 0 + skewKSeq 0) +
          (PowerSeries.X : ℚ⟦X⟧) ^ 2 - 1) +
        C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * (skewESeq 1 + skewFSeq 1)) * X := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hK := skewKernel_mul_skewG; rw [skewKernel_factor, mul_assoc] at hK
  have hev := congrArg (evalZeroConst skewR2 constantCoeff_skewR2) hK
  rw [map_mul, evalZeroConst_X_sub_C, zero_mul] at hev
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, evalZeroConst_C,
    evalZeroConst_X] at hev
  have hC := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) hev
  simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at hC
  have hRHS :
      C (z ^ 2 * (skewESeq 1 + skewFSeq 1)) * X ^ 2 +
          C (z ^ 2 * (skewHSeq 0 + skewKSeq 0) + z ^ 2 - 1) * X + C (z * (2 - z ^ 2)) =
        (X - C skewR2) *
          (C (skewR2 * z ^ 2 * (skewESeq 1 + skewFSeq 1) +
              z ^ 2 * (skewHSeq 0 + skewKSeq 0) + z ^ 2 - 1) +
            C (z ^ 2 * (skewESeq 1 + skewFSeq 1)) * X) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]; linear_combination -hC
  rw [hRHS] at hK; exact X_sub_C_mul_cancel_of_constantCoeff_eq_zero constantCoeff_skewR2 hK

/-- Specialization at $u = 0$ ($G(0) = 1$) from the divided kernel equation for $G(u)$. -/
theorem skewG_zero_kernel_rel :
    (PowerSeries.X : ℚ⟦X⟧) * skewR2 - 1 - PowerSeries.X ^ 2 =
      skewR2 * (PowerSeries.X : ℚ⟦X⟧) ^ 2 * (skewESeq 1 + skewFSeq 1) +
        (PowerSeries.X : ℚ⟦X⟧) ^ 2 * (skewHSeq 0 + skewKSeq 0) +
        (PowerSeries.X : ℚ⟦X⟧) ^ 2 - 1 := by
  have h0 := congrArg constantCoeff skewG_kernel_divided
  have hG0 : constantCoeff skewG = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewG, skewGSeq_zero]
  simpa [hG0] using h0

private lemma skewG_kernel_divided_simp :
    (C ((PowerSeries.X : ℚ⟦X⟧) * skewR2 - 1 - PowerSeries.X ^ 2) +
        C (PowerSeries.X : ℚ⟦X⟧) * X) * skewG =
      C ((PowerSeries.X : ℚ⟦X⟧) * skewR2 - 1 - PowerSeries.X ^ 2) +
        C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * (skewESeq 1 + skewFSeq 1)) * X := by
  rw [skewG_kernel_divided, ← skewG_zero_kernel_rel]

private lemma skewG_neg_kernel_divided_simp :
    (C ((PowerSeries.X : ℚ⟦X⟧) * skewR2 - 1 - PowerSeries.X ^ 2) -
        C (PowerSeries.X : ℚ⟦X⟧) * X) * rescale (-1) skewG =
      C ((PowerSeries.X : ℚ⟦X⟧) * skewR2 - 1 - PowerSeries.X ^ 2) -
        C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * (skewESeq 1 + skewFSeq 1)) * X := by
  have h := congrArg (rescale (-1 : ℚ⟦X⟧)) skewG_kernel_divided_simp
  simpa only [map_mul, map_add, rescale_C_eq, rescale_neg_one_X, mul_neg, ← sub_eq_add_neg] using h

private lemma skewA_sq_eq :
    ((PowerSeries.X : ℚ⟦X⟧) * skewR2 - 1 - PowerSeries.X ^ 2) ^ 2 =
      1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 -
        PowerSeries.X ^ 3 * skewR2 := by
  linear_combination PowerSeries.X * skewR2_quadratic

private lemma skewF_elim_boundary_rel :
    (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2 -
        3 * (PowerSeries.X : ℚ⟦X⟧) ^ 4) * (skewESeq 1 + skewFSeq 1) =
      (PowerSeries.X : ℚ⟦X⟧) ^ 3 ∧
    (C (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 -
          PowerSeries.X ^ 3 * skewR2) - C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * skewF =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 3) *
        (C (1 + PowerSeries.X * (skewESeq 1 + skewFSeq 1)) + C (skewESeq 1 + skewFSeq 1) * X) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let A : ℚ⟦X⟧ := z * skewR2 - 1 - z ^ 2
  let ef : ℚ⟦X⟧ := skewESeq 1 + skewFSeq 1
  have hA2 : A ^ 2 = 1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2 := skewA_sq_eq
  have hG_even : (C (A ^ 2) - C (z ^ 2) * X ^ 2) * (2 * evenPartU skewG) =
      2 * C (A ^ 2) - 2 * C (z ^ 3 * ef) * X ^ 2 := by
    have hid :
        (C A - C z * X) * ((C A + C z * X) * skewG - (C A + C (z ^ 2 * ef) * X)) +
          (C A + C z * X) *
            ((C A - C z * X) * rescale (-1) skewG - (C A - C (z ^ 2 * ef) * X)) +
          (C (A ^ 2) - C (z ^ 2) * X ^ 2) * (2 * evenPartU skewG - (skewG + rescale (-1) skewG)) =
        (C (A ^ 2) - C (z ^ 2) * X ^ 2) * (2 * evenPartU skewG) -
          (2 * C (A ^ 2) - 2 * C (z ^ 3 * ef) * X ^ 2) := by
      simp only [map_mul, map_pow]; ring
    rw [sub_eq_zero.mpr skewG_kernel_divided_simp, sub_eq_zero.mpr skewG_neg_kernel_divided_simp,
      sub_eq_zero.mpr (two_mul_evenPartU skewG), mul_zero, mul_zero, mul_zero, add_zero,
      add_zero] at hid
    exact sub_eq_zero.mp hid.symm
  have hstep : 2 * X ^ 2 * (X - 2 * C z) * (C (A ^ 2) - C (z ^ 2) * X ^ 2) * skewF =
      2 * X ^ 2 * ((X - C z) * C (z ^ 3) * (1 - C (z * ef)) -
        C (z * ef) * (C (A ^ 2) - C (z ^ 2) * X ^ 2)) := by
    have hid :
        2 * (C (A ^ 2) - C (z ^ 2) * X ^ 2) * ((X - 2 * C z) * (X ^ 2 * skewF) -
            ((X - C z) * (C z * evenPartU skewG - C z) - C z * X ^ 2 * C ef)) +
          C z * (X - C z) * ((C (A ^ 2) - C (z ^ 2) * X ^ 2) * (2 * evenPartU skewG) -
            (2 * C (A ^ 2) - 2 * C (z ^ 3 * ef) * X ^ 2)) =
        2 * X ^ 2 * (X - 2 * C z) * (C (A ^ 2) - C (z ^ 2) * X ^ 2) * skewF -
          2 * X ^ 2 * ((X - C z) * C (z ^ 3) * (1 - C (z * ef)) -
            C (z * ef) * (C (A ^ 2) - C (z ^ 2) * X ^ 2)) := by
      simp only [map_mul, map_pow]; ring
    rw [sub_eq_zero.mpr skewF_elim_skewE, sub_eq_zero.mpr hG_even, mul_zero, mul_zero,
      add_zero] at hid
    exact sub_eq_zero.mp hid.symm
  have hstep1 := mul_cancel_of_ne_zero two_mul_X_sq_ne_zero (by
    linear_combination hstep :
      (2 * X ^ 2) * ((X - 2 * C z) * ((C (A ^ 2) - C (z ^ 2) * X ^ 2) * skewF)) =
        (2 * X ^ 2) * ((X - C z) * C (z ^ 3) * (1 - C (z * ef)) -
          C (z * ef) * (C (A ^ 2) - C (z ^ 2) * X ^ 2)))
  have h2z0 : constantCoeff (2 * z) = 0 := by simp [z]
  have hev := congrArg (evalZeroConst (2 * z) h2z0) hstep1
  rw [← mul_assoc] at hev
  have h2z_kill : evalZeroConst (2 * z) h2z0 (X - 2 * C z) = 0 := by simp [map_ofNat]
  rw [map_mul, map_mul, h2z_kill, zero_mul, zero_mul] at hev
  simp only [map_sub, map_mul, map_pow, map_one, evalZeroConst_C, evalZeroConst_X] at hev
  have hef_rel : (A ^ 2 - 3 * z ^ 4) * ef = z ^ 3 := by
    have hz : z * (z ^ 3 - (A ^ 2 - 3 * z ^ 4) * ef) = 0 := by linear_combination -hev
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left X_ne_zero)).symm
  have hC := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) (congrArg (z * ·) hef_rel)
  simp only [map_sub, map_mul, map_pow, map_ofNat] at hC
  have hRHS :
      (X - C z) * C (z ^ 3) * (1 - C (z * ef)) - C (z * ef) * (C (A ^ 2) - C (z ^ 2) * X ^ 2) =
        (X - 2 * C z) * (C (z ^ 3) * (C (1 + z * ef) + C ef * X)) := by
    simp only [map_add, map_mul, map_pow, map_one]; linear_combination -hC
  rw [hRHS] at hstep1
  have h2z_eq : (2 : ℚ⟦X⟧⟦X⟧) * C z = C (2 * z) := by
    rw [map_mul, map_ofNat]
  rw [h2z_eq] at hstep1
  have hstep2 := X_sub_C_mul_cancel_of_constantCoeff_eq_zero h2z0 (by
    linear_combination hstep1 :
      (X - C (2 * z)) * ((C (A ^ 2) - C (z ^ 2) * X ^ 2) * skewF) =
        (X - C (2 * z)) * (C (z ^ 3) * (C (1 + z * ef) + C ef * X)))
  rw [hA2] at hef_rel hstep2
  exact ⟨hef_rel, hstep2⟩

/-- Divided kernel equation for `skewF` (line 716):
$(1 + 2 z^4 - z r_2 - z^3 r_2 - z^2 u^2) F(u) = z^3 (1 + z(e_1 + f_1) + (e_1 + f_1) u)$. -/
theorem skewF_kernel_divided :
    (C (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 -
          PowerSeries.X ^ 3 * skewR2) - C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * skewF =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 3) *
        (C (1 + PowerSeries.X * (skewESeq 1 + skewFSeq 1)) +
          C (skewESeq 1 + skewFSeq 1) * X) :=
  skewF_elim_boundary_rel.2

private lemma skewE_kernel_divided_aux {D ef : ℚ⟦X⟧} {E F : ℚ⟦X⟧⟦X⟧}
    (hE : (X - C (PowerSeries.X : ℚ⟦X⟧)) * E =
      C (PowerSeries.X : ℚ⟦X⟧) * F - C ((PowerSeries.X : ℚ⟦X⟧) * ef))
    (hF : (C D - C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * F =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 3) * (C (1 + PowerSeries.X * ef) + C ef * X))
    (hrel : (D - 3 * (PowerSeries.X : ℚ⟦X⟧) ^ 4) * ef = (PowerSeries.X : ℚ⟦X⟧) ^ 3) :
    (C D - C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * E =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 3 * ef) * (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have h1 : (X - C z) * ((C D - C (z ^ 2) * X ^ 2) * E) =
      C z * ((C D - C (z ^ 2) * X ^ 2) * F) - (C D - C (z ^ 2) * X ^ 2) * C (z * ef) := by
    calc (X - C z) * ((C D - C (z ^ 2) * X ^ 2) * E)
        = (C D - C (z ^ 2) * X ^ 2) * ((X - C z) * E) := by ring
      _ = (C D - C (z ^ 2) * X ^ 2) * (C z * F - C (z * ef)) := by rw [hE]
      _ = C z * ((C D - C (z ^ 2) * X ^ 2) * F) - (C D - C (z ^ 2) * X ^ 2) * C (z * ef) := by
          ring
  rw [hF] at h1
  have hCD : C D * C z * C ef = C z ^ 4 + 3 * C z ^ 5 * C ef := by
    have hc := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) (congrArg (z * ·) hrel)
    simp only [map_sub, map_mul, map_pow, map_ofNat] at hc
    linear_combination hc
  simp only [map_add, map_mul, map_pow, map_one] at h1 ⊢
  exact X_sub_C_mul_cancel_of_constantCoeff_eq_zero constantCoeff_X
    (by linear_combination h1 - hCD :
      (X - C z) * ((C D - C z ^ 2 * X ^ 2) * E) =
        (X - C z) * (C z ^ 3 * C ef * (X + 2 * C z)))

/-- Divided kernel equation for `skewE` (line 711):
$(1 + 2 z^4 - z r_2 - z^3 r_2 - z^2 u^2) E(u) = z^3 (e_1 + f_1)(u + 2z)$. -/
theorem skewE_kernel_divided :
    (C (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 -
          PowerSeries.X ^ 3 * skewR2) - C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * skewE =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 3 * (skewESeq 1 + skewFSeq 1)) *
        (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
  refine skewE_kernel_divided_aux ?_ skewF_kernel_divided skewF_elim_boundary_rel.1
  have h := skewE_functional_eq
  simp only [map_add, map_mul] at h ⊢; linear_combination h

private lemma skewH_elim_boundary_rel :
    (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2 -
        3 * (PowerSeries.X : ℚ⟦X⟧) ^ 4) * (skewHSeq 0 + skewKSeq 0) =
      (PowerSeries.X : ℚ⟦X⟧) ^ 2 * (1 - PowerSeries.X ^ 2 -
        PowerSeries.X * (1 + PowerSeries.X ^ 2) * (skewESeq 1 + skewFSeq 1)) ∧
    (C (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 -
          PowerSeries.X ^ 3 * skewR2) - C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * skewH =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) *
        (C (1 - (PowerSeries.X : ℚ⟦X⟧) ^ 2 -
            PowerSeries.X * (1 + PowerSeries.X ^ 2) * (skewESeq 1 + skewFSeq 1) +
            PowerSeries.X ^ 2 * (skewHSeq 0 + skewKSeq 0)) +
          C ((PowerSeries.X : ℚ⟦X⟧) * (skewHSeq 0 + skewKSeq 0)) * X) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let A : ℚ⟦X⟧ := z * skewR2 - 1 - z ^ 2
  let ef : ℚ⟦X⟧ := skewESeq 1 + skewFSeq 1
  let hk : ℚ⟦X⟧ := skewHSeq 0 + skewKSeq 0
  have hA2 : A ^ 2 = 1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2 := skewA_sq_eq
  have hG_odd : (C (A ^ 2) - C (z ^ 2) * X ^ 2) * (2 * oddPartU skewG) =
      2 * C (A * (z ^ 2 * ef - z)) * X := by
    have hid :
        (C A - C z * X) * ((C A + C z * X) * skewG - (C A + C (z ^ 2 * ef) * X)) -
          (C A + C z * X) *
            ((C A - C z * X) * rescale (-1) skewG - (C A - C (z ^ 2 * ef) * X)) +
          (C (A ^ 2) - C (z ^ 2) * X ^ 2) * (2 * oddPartU skewG - (skewG - rescale (-1) skewG)) =
        (C (A ^ 2) - C (z ^ 2) * X ^ 2) * (2 * oddPartU skewG) -
          2 * C (A * (z ^ 2 * ef - z)) * X := by
      simp only [map_sub, map_mul, map_pow]; ring
    rw [sub_eq_zero.mpr skewG_kernel_divided_simp, sub_eq_zero.mpr skewG_neg_kernel_divided_simp,
      sub_eq_zero.mpr (two_mul_oddPartU skewG), mul_zero, mul_zero, mul_zero, sub_zero,
      add_zero] at hid
    exact sub_eq_zero.mp hid.symm
  have hstep : 2 * X * (X - 2 * C z) * (C (A ^ 2) - C (z ^ 2) * X ^ 2) * skewH =
      2 * X * ((X - C z) * C (z * A * (z ^ 2 * ef - z)) -
        C (z * hk) * (C (A ^ 2) - C (z ^ 2) * X ^ 2)) := by
    have hid :
        2 * (C (A ^ 2) - C (z ^ 2) * X ^ 2) * ((X - 2 * C z) * (X * skewH) -
            ((X - C z) * (C z * oddPartU skewG) - C z * X * C hk)) +
          C z * (X - C z) * ((C (A ^ 2) - C (z ^ 2) * X ^ 2) * (2 * oddPartU skewG) -
            2 * C (A * (z ^ 2 * ef - z)) * X) =
        2 * X * (X - 2 * C z) * (C (A ^ 2) - C (z ^ 2) * X ^ 2) * skewH -
          2 * X * ((X - C z) * C (z * A * (z ^ 2 * ef - z)) -
            C (z * hk) * (C (A ^ 2) - C (z ^ 2) * X ^ 2)) := by
      simp only [map_sub, map_mul, map_pow]; ring
    rw [sub_eq_zero.mpr skewH_elim_skewK, sub_eq_zero.mpr hG_odd, mul_zero, mul_zero,
      add_zero] at hid
    exact sub_eq_zero.mp hid.symm
  have hstep1 := mul_cancel_of_ne_zero two_mul_X_ne_zero (by
    linear_combination hstep :
      (2 * X) * ((X - 2 * C z) * ((C (A ^ 2) - C (z ^ 2) * X ^ 2) * skewH)) =
        (2 * X) * ((X - C z) * C (z * A * (z ^ 2 * ef - z)) -
          C (z * hk) * (C (A ^ 2) - C (z ^ 2) * X ^ 2)))
  have hAef : A * (z * ef - 1) = 1 - z ^ 2 - z * (1 + z ^ 2) * ef - z ^ 2 * hk := by
    have hg0 := skewG_zero_kernel_rel
    change A = skewR2 * z ^ 2 * ef + z ^ 2 * hk + z ^ 2 - 1 at hg0
    dsimp [A]; linear_combination -hg0
  have h2z0 : constantCoeff (2 * z) = 0 := by simp [z]
  have hev := congrArg (evalZeroConst (2 * z) h2z0) hstep1
  rw [← mul_assoc] at hev
  have h2z_kill : evalZeroConst (2 * z) h2z0 (X - 2 * C z) = 0 := by simp [map_ofNat]
  rw [map_mul, map_mul, h2z_kill, zero_mul, zero_mul] at hev
  simp only [map_sub, map_mul, map_pow, evalZeroConst_C, evalZeroConst_X] at hev
  have hhk_rel : (A ^ 2 - 3 * z ^ 4) * hk = z ^ 2 * (1 - z ^ 2 - z * (1 + z ^ 2) * ef) := by
    have hz : z * (z ^ 2 * (1 - z ^ 2 - z * (1 + z ^ 2) * ef) - (A ^ 2 - 3 * z ^ 4) * hk) = 0 := by
      have hAef' := congrArg (z ^ 3 * ·) hAef
      linear_combination -hev - hAef'
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left X_ne_zero)).symm
  have hC1 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) hAef
  have hC2 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) (congrArg (z * ·) hhk_rel)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at hC1 hC2
  have hRHS :
      (X - C z) * C (z * A * (z ^ 2 * ef - z)) - C (z * hk) * (C (A ^ 2) - C (z ^ 2) * X ^ 2) =
        (X - 2 * C z) * (C (z ^ 2) * (C (1 - z ^ 2 - z * (1 + z ^ 2) * ef + z ^ 2 * hk) +
          C (z * hk) * X)) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one]
    linear_combination C z ^ 2 * X * hC1 - C z ^ 3 * hC1 - hC2
  rw [hRHS] at hstep1
  have h2z_eq : (2 : ℚ⟦X⟧⟦X⟧) * C z = C (2 * z) := by
    rw [map_mul, map_ofNat]
  rw [h2z_eq] at hstep1
  have hstep2 := X_sub_C_mul_cancel_of_constantCoeff_eq_zero h2z0 (by
    linear_combination hstep1 :
      (X - C (2 * z)) * ((C (A ^ 2) - C (z ^ 2) * X ^ 2) * skewH) =
        (X - C (2 * z)) * (C (z ^ 2) * (C (1 - z ^ 2 - z * (1 + z ^ 2) * ef + z ^ 2 * hk) +
          C (z * hk) * X)))
  rw [hA2] at hhk_rel hstep2
  exact ⟨hhk_rel, hstep2⟩

/-- Divided kernel equation for `skewH` (line 721):
$(1 + 2 z^4 - z r_2 - z^3 r_2 - z^2 u^2) H(u) = z^2 (1 - z^2 - z(1 + z^2)(e_1 + f_1) +
z^2(h_0 + k_0) + z(h_0 + k_0) u)$. -/
theorem skewH_kernel_divided :
    (C (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 -
          PowerSeries.X ^ 3 * skewR2) - C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * skewH =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) *
        (C (1 - (PowerSeries.X : ℚ⟦X⟧) ^ 2 -
            PowerSeries.X * (1 + PowerSeries.X ^ 2) * (skewESeq 1 + skewFSeq 1) +
            PowerSeries.X ^ 2 * (skewHSeq 0 + skewKSeq 0)) +
          C ((PowerSeries.X : ℚ⟦X⟧) * (skewHSeq 0 + skewKSeq 0)) * X) :=
  skewH_elim_boundary_rel.2

private lemma skewK_kernel_divided_aux {D ef hk : ℚ⟦X⟧} {H K : ℚ⟦X⟧⟦X⟧}
    (hK : (X - C (PowerSeries.X : ℚ⟦X⟧)) * K =
      C (PowerSeries.X : ℚ⟦X⟧) * H - C ((PowerSeries.X : ℚ⟦X⟧) * hk))
    (hH : (C D - C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * H =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) *
        (C (1 - (PowerSeries.X : ℚ⟦X⟧) ^ 2 -
            PowerSeries.X * (1 + PowerSeries.X ^ 2) * ef +
            PowerSeries.X ^ 2 * hk) +
          C ((PowerSeries.X : ℚ⟦X⟧) * hk) * X))
    (hrel : (D - 3 * (PowerSeries.X : ℚ⟦X⟧) ^ 4) * hk =
      (PowerSeries.X : ℚ⟦X⟧) ^ 2 *
        (1 - PowerSeries.X ^ 2 - PowerSeries.X * (1 + PowerSeries.X ^ 2) * ef)) :
    (C D - C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * K =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 3 * hk) * (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have h1 : (X - C z) * ((C D - C (z ^ 2) * X ^ 2) * K) =
      C z * ((C D - C (z ^ 2) * X ^ 2) * H) - (C D - C (z ^ 2) * X ^ 2) * C (z * hk) := by
    calc (X - C z) * ((C D - C (z ^ 2) * X ^ 2) * K)
        = (C D - C (z ^ 2) * X ^ 2) * ((X - C z) * K) := by ring
      _ = (C D - C (z ^ 2) * X ^ 2) * (C z * H - C (z * hk)) := by rw [hK]
      _ = C z * ((C D - C (z ^ 2) * X ^ 2) * H) - (C D - C (z ^ 2) * X ^ 2) * C (z * hk) := by
          ring
  rw [hH] at h1
  have hCD : C D * C z * C hk =
      C z ^ 3 * (1 - C z ^ 2 - C z * (1 + C z ^ 2) * C ef) + 3 * C z ^ 5 * C hk := by
    have hc := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) (congrArg (z * ·) hrel)
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat] at hc
    linear_combination hc
  simp only [map_add, map_sub, map_mul, map_pow, map_one] at h1 ⊢
  exact X_sub_C_mul_cancel_of_constantCoeff_eq_zero constantCoeff_X
    (by linear_combination h1 - hCD :
      (X - C z) * ((C D - C z ^ 2 * X ^ 2) * K) =
        (X - C z) * (C z ^ 3 * C hk * (X + 2 * C z)))

/-- Divided kernel equation for `skewK` (line 727):
$(1 + 2 z^4 - z r_2 - z^3 r_2 - z^2 u^2) K(u) = z^3 (h_0 + k_0)(u + 2z)$. -/
theorem skewK_kernel_divided :
    (C (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 -
          PowerSeries.X ^ 3 * skewR2) - C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * skewK =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 3 * (skewHSeq 0 + skewKSeq 0)) *
        (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
  refine skewK_kernel_divided_aux ?_ skewH_kernel_divided skewH_elim_boundary_rel.1
  have h := skewK_functional_eq
  simp only [map_add, map_mul] at h ⊢; linear_combination h

/-! ### Boundary Solutions $(e_1, f_1, h_0, k_0)$ and Rational Forms -/

private lemma one_sub_X_sq_sub_X_mul_skewR2_ne_zero :
    (1 - (PowerSeries.X : ℚ⟦X⟧) ^ 2 - PowerSeries.X * skewR2) ≠ 0 :=
  ne_zero_of_constantCoeff_ne_zero (by simp)

private lemma skewA_sq_ne_zero :
    (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 -
      PowerSeries.X ^ 3 * skewR2) ≠ 0 :=
  ne_zero_of_constantCoeff_ne_zero (by simp)

/-- Sum of boundary series $e_1 + f_1$: $(1 + z^2)(e_1 + f_1) = r_2 - 2z$. -/
theorem one_add_X_sq_mul_skewESeq_one_add_skewFSeq_one :
    (1 + PowerSeries.X ^ 2) * (skewESeq 1 + skewFSeq 1) = skewR2 - 2 * PowerSeries.X := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let Ff : ℚ⟦X⟧ := 1 - z ^ 2 - z * skewR2
  have h1 : Ff * ((1 + z ^ 2) * (skewESeq 1 + skewFSeq 1)) =
      (1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2 - 3 * z ^ 4) * (skewESeq 1 + skewFSeq 1) := by
    dsimp [Ff, z]; ring
  have h2 : Ff * (skewR2 - 2 * z) = z ^ 3 := by
    dsimp [Ff, z]; linear_combination -skewR2_quadratic
  exact mul_left_cancel₀ one_sub_X_sq_sub_X_mul_skewR2_ne_zero
    (h1.trans (skewF_elim_boundary_rel.1.trans h2.symm))

/-- Sum of boundary series $h_0 + k_0$: $(1 + z^2)(h_0 + k_0) = z(2 r_2 - 3z)$. -/
theorem one_add_X_sq_mul_skewHSeq_zero_add_skewKSeq_zero :
    (1 + PowerSeries.X ^ 2) * (skewHSeq 0 + skewKSeq 0) =
      PowerSeries.X * (2 * skewR2 - 3 * PowerSeries.X) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let Ff : ℚ⟦X⟧ := 1 - z ^ 2 - z * skewR2
  have hef := one_add_X_sq_mul_skewESeq_one_add_skewFSeq_one
  have hrel := skewH_elim_boundary_rel.1
  have h1 : Ff * ((1 + z ^ 2) * (skewHSeq 0 + skewKSeq 0)) =
      (1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2 - 3 * z ^ 4) * (skewHSeq 0 + skewKSeq 0) := by
    dsimp [Ff, z]; ring
  have h2 : Ff * (z * (2 * skewR2 - 3 * z)) =
      z ^ 2 * (1 - z ^ 2 - z * (1 + z ^ 2) * (skewESeq 1 + skewFSeq 1)) := by
    dsimp [Ff, z]; rw [mul_assoc z (1 + z ^ 2), hef]; linear_combination -2 * z * skewR2_quadratic
  exact mul_left_cancel₀ one_sub_X_sq_sub_X_mul_skewR2_ne_zero (h1.trans (hrel.trans h2.symm))

private lemma skewESeq_one_mul_Asq :
    (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) *
        skewESeq 1 = 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 * (skewESeq 1 + skewFSeq 1) := by
  have h0 := congrArg constantCoeff skewE_kernel_divided
  have hE0 : constantCoeff skewE = skewESeq 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewE]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, constantCoeff_C,
    constantCoeff_X, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, zero_add, hE0] at h0
  linear_combination h0

private lemma skewKSeq_zero_mul_Asq :
    (1 + 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) *
        skewKSeq 0 = 2 * (PowerSeries.X : ℚ⟦X⟧) ^ 4 * (skewHSeq 0 + skewKSeq 0) := by
  have h0 := congrArg constantCoeff skewK_kernel_divided
  have hK0 : constantCoeff skewK = skewKSeq 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_skewK]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, constantCoeff_C,
    constantCoeff_X, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, zero_add, hK0] at h0
  linear_combination h0

/-- Cleared-denominator kernel solution for $e_1(z)$ (lines 732--733):
$(1 + z^2)(z^2 - 2)^2 e_1 = -2(z^5 - 3z^3 + 2 r_2 z^2 + 2z - r_2)$. -/
theorem skewESeq_one_mul_eq :
    (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 - 2) ^ 2 * skewESeq 1 =
      -2 * (PowerSeries.X ^ 5 - 3 * PowerSeries.X ^ 3 + 2 * skewR2 * PowerSeries.X ^ 2 +
        2 * PowerSeries.X - skewR2) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let A2 : ℚ⟦X⟧ := 1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2
  refine mul_left_cancel₀ skewA_sq_ne_zero ?_
  have hL : A2 * ((1 + z ^ 2) * (z ^ 2 - 2) ^ 2 * skewESeq 1) =
      2 * z ^ 4 * (z ^ 2 - 2) ^ 2 * (skewR2 - 2 * z) := by
    calc A2 * ((1 + z ^ 2) * (z ^ 2 - 2) ^ 2 * skewESeq 1)
        = (z ^ 2 - 2) ^ 2 * (1 + z ^ 2) * (A2 * skewESeq 1) := by ring
      _ = (z ^ 2 - 2) ^ 2 * (1 + z ^ 2) * (2 * z ^ 4 * (skewESeq 1 + skewFSeq 1)) := by
          rw [skewESeq_one_mul_Asq]
      _ = 2 * z ^ 4 * (z ^ 2 - 2) ^ 2 * ((1 + z ^ 2) * (skewESeq 1 + skewFSeq 1)) := by ring
      _ = 2 * z ^ 4 * (z ^ 2 - 2) ^ 2 * (skewR2 - 2 * z) := by
          rw [one_add_X_sq_mul_skewESeq_one_add_skewFSeq_one]
  have hR : A2 * (-2 * (z ^ 5 - 3 * z ^ 3 + 2 * skewR2 * z ^ 2 + 2 * z - skewR2)) =
      2 * z ^ 4 * (z ^ 2 - 2) ^ 2 * (skewR2 - 2 * z) := by
    dsimp [A2, z]
    linear_combination -2 * (1 + PowerSeries.X ^ 2) * (1 - 2 * PowerSeries.X ^ 2) *
      skewR2_quadratic
  exact hL.trans hR.symm

/-- Cleared-denominator kernel solution for $f_1(z)$ (lines 734--735):
$(1 + z^2)(z^2 - 2)^2 f_1 = -4z + 2 r_2 + r_2 z^4 + 2 z^3$. -/
theorem skewFSeq_one_mul_eq :
    (1 + PowerSeries.X ^ 2) * (PowerSeries.X ^ 2 - 2) ^ 2 * skewFSeq 1 =
      -4 * PowerSeries.X + 2 * skewR2 + skewR2 * PowerSeries.X ^ 4 + 2 * PowerSeries.X ^ 3 := by
  have hef := one_add_X_sq_mul_skewESeq_one_add_skewFSeq_one
  linear_combination (PowerSeries.X ^ 2 - 2) ^ 2 * hef - skewESeq_one_mul_eq

/-- Cleared-denominator kernel solution for $k_0(z)$ (lines 740--741):
$(z^2 - 2)(1 + z^2) k_0 = 2(-z^3 + r_2 z^2 + 2z - r_2) z$. -/
theorem skewKSeq_zero_mul_eq :
    (PowerSeries.X ^ 2 - 2) * (1 + PowerSeries.X ^ 2) * skewKSeq 0 =
      2 * (-PowerSeries.X ^ 3 + skewR2 * PowerSeries.X ^ 2 + 2 * PowerSeries.X - skewR2) *
        PowerSeries.X := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let A2 : ℚ⟦X⟧ := 1 + 2 * z ^ 4 - z * skewR2 - z ^ 3 * skewR2
  refine mul_left_cancel₀ skewA_sq_ne_zero ?_
  have hL : A2 * ((z ^ 2 - 2) * (1 + z ^ 2) * skewKSeq 0) =
      2 * z ^ 5 * (z ^ 2 - 2) * (2 * skewR2 - 3 * z) := by
    calc A2 * ((z ^ 2 - 2) * (1 + z ^ 2) * skewKSeq 0)
        = (z ^ 2 - 2) * (1 + z ^ 2) * (A2 * skewKSeq 0) := by ring
      _ = (z ^ 2 - 2) * (1 + z ^ 2) * (2 * z ^ 4 * (skewHSeq 0 + skewKSeq 0)) := by
          rw [skewKSeq_zero_mul_Asq]
      _ = 2 * z ^ 4 * (z ^ 2 - 2) * ((1 + z ^ 2) * (skewHSeq 0 + skewKSeq 0)) := by ring
      _ = 2 * z ^ 5 * (z ^ 2 - 2) * (2 * skewR2 - 3 * z) := by
          rw [one_add_X_sq_mul_skewHSeq_zero_add_skewKSeq_zero]; ring
  have hR : A2 * (2 * (-z ^ 3 + skewR2 * z ^ 2 + 2 * z - skewR2) * z) =
      2 * z ^ 5 * (z ^ 2 - 2) * (2 * skewR2 - 3 * z) := by
    dsimp [A2, z]
    linear_combination -2 * PowerSeries.X * (1 + PowerSeries.X ^ 2) *
      (PowerSeries.X ^ 2 - 1) * skewR2_quadratic
  exact hL.trans hR.symm

/-- Cleared-denominator kernel solution for $h_0(z)$ (lines 737--738):
$(z^2 - 2)(1 + z^2) h_0 = -(z^3 - 2z + 2 r_2) z$. -/
theorem skewHSeq_zero_mul_eq :
    (PowerSeries.X ^ 2 - 2) * (1 + PowerSeries.X ^ 2) * skewHSeq 0 =
      -(PowerSeries.X ^ 3 - 2 * PowerSeries.X + 2 * skewR2) * PowerSeries.X := by
  have hhk := one_add_X_sq_mul_skewHSeq_zero_add_skewKSeq_zero
  linear_combination (PowerSeries.X ^ 2 - 2) * hhk - skewKSeq_zero_mul_eq

/-- Cleared-denominator rational form for `skewE` (lines 746--747):
$(1 + z^2)(1 + 2z^4 - r_2 z - z^3 r_2 - z^2 u^2) E(u) = (r_2 - 2z) z^3 (u + 2z)$. -/
theorem skewE_rational_alt :
    C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
        (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) -
          C (PowerSeries.X ^ 2) * X ^ 2) * skewE =
      C ((skewR2 - 2 * PowerSeries.X) * PowerSeries.X ^ 3) *
        (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
  have hC := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) one_add_X_sq_mul_skewESeq_one_add_skewFSeq_one
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat] at hC
  rw [mul_assoc, skewE_kernel_divided]
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat]
  linear_combination C PowerSeries.X ^ 3 * (X + 2 * C PowerSeries.X) * hC

/-- Cleared-denominator rational form for `skewF` (lines 748--749; note the source prints `{\it rw}`
for $r_2$ on line 749):
$(1 + z^2)(1 + 2z^4 - r_2 z - z^3 r_2 - z^2 u^2) F(u) =
-(r_2 - 2z)(r_2 z + z^3 r_2 - z^3 u - 1)$. -/
theorem skewF_rational_alt :
    C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
        (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) -
          C (PowerSeries.X ^ 2) * X ^ 2) * skewF =
      -C (skewR2 - 2 * PowerSeries.X) *
        (C (PowerSeries.X * skewR2 + PowerSeries.X ^ 3 * skewR2 - 1) -
          C (PowerSeries.X ^ 3) * X) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hC1 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) one_add_X_sq_mul_skewESeq_one_add_skewFSeq_one
  have hC2 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) skewR2_quadratic
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_zero] at hC1 hC2
  rw [mul_assoc, skewF_kernel_divided]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  linear_combination C z ^ 3 * (C z + X) * hC1 + (1 + C z ^ 2) * hC2

/-- Cleared-denominator rational form for `skewG` (lines 750--752):
$z^3(1 + z^2)(r_2 z - 1 - z^2 + z u) G(u) =
-(r_2 - 2z)(r_2 z^5 - 2z^4 - z^5 u - r_2 z - z^2 + 1)$. -/
theorem skewG_rational_alt :
    C ((PowerSeries.X : ℚ⟦X⟧) ^ 3 * (1 + PowerSeries.X ^ 2)) *
        (C (PowerSeries.X * skewR2 - 1 - PowerSeries.X ^ 2) +
          C (PowerSeries.X : ℚ⟦X⟧) * X) * skewG =
      -C (skewR2 - 2 * PowerSeries.X) *
        (C (skewR2 * PowerSeries.X ^ 5 - 2 * PowerSeries.X ^ 4 -
            skewR2 * PowerSeries.X - PowerSeries.X ^ 2 + 1) -
          C (PowerSeries.X ^ 5) * X) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hC1 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) one_add_X_sq_mul_skewESeq_one_add_skewFSeq_one
  have hC2 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) skewR2_quadratic
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_zero] at hC1 hC2
  rw [mul_assoc, skewG_kernel_divided_simp]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  linear_combination C z ^ 5 * X * hC1 - (1 - C z ^ 4) * hC2

/-- Cleared-denominator rational form for `skewH` (lines 753--754):
$(1 + z^2)(1 + 2z^4 - r_2 z - z^3 r_2 - z^2 u^2) H(u) =
-(r_2 z + z^3 r_2 - z^3 u - 1) z (-3z + 2 r_2)$. -/
theorem skewH_rational_alt :
    C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
        (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) -
          C (PowerSeries.X ^ 2) * X ^ 2) * skewH =
      -C ((PowerSeries.X : ℚ⟦X⟧) * (2 * skewR2 - 3 * PowerSeries.X)) *
        (C (PowerSeries.X * skewR2 + PowerSeries.X ^ 3 * skewR2 - 1) -
          C (PowerSeries.X ^ 3) * X) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hC1 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) one_add_X_sq_mul_skewESeq_one_add_skewFSeq_one
  have hC2 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) one_add_X_sq_mul_skewHSeq_zero_add_skewKSeq_zero
  have hC3 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) skewR2_quadratic
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_zero] at hC1 hC2 hC3
  rw [mul_assoc, skewH_kernel_divided]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
  linear_combination -C z ^ 3 * (1 + C z ^ 2) * hC1 + C z ^ 3 * (C z + X) * hC2 +
    2 * C z * (1 + C z ^ 2) * hC3

/-- Cleared-denominator rational form for `skewK` (lines 755--756):
$(1 + z^2)(1 + 2z^4 - r_2 z - z^3 r_2 - z^2 u^2) K(u) = (-3z + 2 r_2)(u + 2z) z^4$. -/
theorem skewK_rational_alt :
    C (1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) *
        (C (1 + 2 * PowerSeries.X ^ 4 - PowerSeries.X * skewR2 - PowerSeries.X ^ 3 * skewR2) -
          C (PowerSeries.X ^ 2) * X ^ 2) * skewK =
      C ((-3 * PowerSeries.X + 2 * skewR2) * PowerSeries.X ^ 4) *
        (X + 2 * C (PowerSeries.X : ℚ⟦X⟧)) := by
  have hC := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) one_add_X_sq_mul_skewHSeq_zero_add_skewKSeq_zero
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat] at hC
  rw [mul_assoc, skewK_kernel_divided]
  simp only [map_add, map_neg, map_mul, map_pow, map_one, map_ofNat]
  linear_combination C PowerSeries.X ^ 3 * (X + 2 * C PowerSeries.X) * hC

end Combinatorics

end Papers.arxiv_2402_01429
