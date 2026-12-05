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
public import Papers.arxiv_2402_01429.StandardPaths

/-!
# Standard Stanley--Dyck Prefix Generating Functions and Kernel Method Solution

Formalization of the generating-function and kernel-method derivations in Section 2 of Helmut
Prodinger, *Prefixes of Stanley's Catalan paths with odd returns to the $x$-axis -- standard
version and skew Catalan-Stanley paths* (`arXiv:2402.01429v1`).

## Main declarations

- `Combinatorics.stdFSeq`, `Combinatorics.stdGSeq`, `Combinatorics.stdHSeq`,
  `Combinatorics.stdPrefixGF`, `Combinatorics.stdF`, `Combinatorics.stdG`, `Combinatorics.stdH`:
  univariate state/prefix series over `ℚ⟦X⟧` and bivariate generating series in `ℚ⟦X⟧⟦X⟧`.
- `Combinatorics.isTriangular_stdF`, `Combinatorics.isTriangular_stdG`,
  `Combinatorics.isTriangular_stdH`, `Combinatorics.evalTri_one_stdF_add_stdG_add_stdH`:
  triangularity and specialization at `u = 1`.
- `Combinatorics.stdF_functional_eq`, `Combinatorics.stdF_functional_eq_evenPartU`,
  `Combinatorics.stdH_functional_eq`, `Combinatorics.stdH_functional_eq_oddPartU`,
  `Combinatorics.stdG_functional_eq`: coupled bivariate functional equations.
- `Combinatorics.stdR2`, `Combinatorics.constantCoeff_stdR2`, `Combinatorics.stdR2_quadratic`,
  `Combinatorics.two_mul_X_mul_stdR2`, `Combinatorics.stdR2_eq_lagrangeSeries`,
  `Combinatorics.stdKernel_factor`: kernel root $r_2(z)$, Lagrange form, and kernel factorization.
- `Combinatorics.stdKernel_mul_stdG`, `Combinatorics.stdG_kernel_divided`,
  `Combinatorics.stdF_xi_eq`, `Combinatorics.stdF_kernel_divided`, `Combinatorics.stdFSeq_one_eq`,
  `Combinatorics.stdFSeq_one_eq_mul_sq`, `Combinatorics.two_mul_X_mul_stdFSeq_one`,
  `Combinatorics.stdHSeq_zero_eq`, `Combinatorics.two_mul_stdHSeq_zero`,
  `Combinatorics.stdHCount_zero_even`, `Combinatorics.stdHCount_zero_odd`,
  `Combinatorics.card_stanleyDyckWord_length_succ_succ`: kernel solutions and Stanley's Ex. 26.
- `Combinatorics.stdF_rational_mid`, `Combinatorics.stdF_rational`,
  `Combinatorics.stdH_kernel_divided`, `Combinatorics.stdH_rational`, `Combinatorics.stdG_rational`,
  `Combinatorics.stdF_expansion`, `Combinatorics.stdG_expansion`, `Combinatorics.stdH_expansion`:
  rational forms and geometric expansions in $u$ and $u^2$.
- `Combinatorics.coeff_add_stdR2_pow`, `Combinatorics.stdFSeq_eq`, `Combinatorics.stdGSeq_eq`,
  `Combinatorics.stdHSeq_eq`: classical ballot formula for $r_2^j$ and state closed forms.
- `Combinatorics.one_sub_two_X_mul_stdPrefixGF`, `Combinatorics.stdPrefixGF_eq`,
  `Combinatorics.stdPrefixCount_values`: total prefix generating function and counts for $n \le 11$.

## Source correspondence

- `main.tex` (`arXiv:2402.01429v1`, Section 2, lines 327--420):
  - Lines 328--330: `stdFSeq`, `stdGSeq`, `stdHSeq`, `stdF`, `stdG`, `stdH`,
    `isTriangular_stdF`, `isTriangular_stdG`, `isTriangular_stdH`.
  - Lines 333--336: `stdFSeq_eq_z_mul_succ`, `stdF_functional_eq_evenPartU`, `stdF_functional_eq`.
  - Lines 340--342: `stdHSeq_eq_z_mul_succ`, `stdH_functional_eq_oddPartU`, `stdH_functional_eq`.
  - Lines 346--348: `stdGSeq_zero`, `stdGSeq_one`, `stdGSeq_succ_of_pos`, `stdG_functional_eq`.
  - Lines 352--356: `stdKernel_mul_stdG`, `stdR2`, `constantCoeff_stdR2`, `stdR2_quadratic`,
    `two_mul_X_mul_stdR2`, `stdR2_eq_lagrangeSeries`, `stdKernel_factor`.
  - Line 360: `stdG_kernel_divided`, `stdG_zero_kernel_rel`.
  - Lines 364--369: `stdF_xi_eq`, `stdF_kernel_divided`, `stdFSeq_one_eq`,
    `stdFSeq_one_eq_mul_sq`, `two_mul_X_mul_stdFSeq_one`.
  - Lines 373--374: `stdHSeq_zero_eq`, `two_mul_stdHSeq_zero`, `stdHCount_zero_even`,
    `stdHCount_zero_odd`, `card_stanleyDyckWord_length_succ_succ`.
  - Lines 377--385: `stdF_rational_mid`, `stdF_rational`, `stdH_kernel_divided`, `stdH_rational`,
    `stdG_rational`.
  - Lines 390--392: `stdF_expansion`, `stdG_expansion`, `stdH_expansion`.
  - Line 396: `coeff_add_stdR2_pow`.
  - Lines 400--413: `stdFSeq_eq`, `stdGSeq_eq`, `stdHSeq_eq`.
  - Lines 416--419: `evalTri_one_stdF_add_stdG_add_stdH`, `one_sub_two_X_mul_stdPrefixGF`,
    `stdPrefixGF_eq`, `stdPrefixCount_values`.
-/

@[expose] public section

namespace Papers.arxiv_2402_01429

namespace Combinatorics

open PowerSeries

/-! ### Univariate and Bivariate Generating Functions -/

/-- Univariate generating series $f_i(z) = \sum_{n \ge 0} \mathrm{stdFCount}(i, n) z^n$. -/
def stdFSeq (i : ℕ) : ℚ⟦X⟧ := mk fun n ↦ (stdFCount i n : ℚ)
theorem stdFSeq_def (i : ℕ) : stdFSeq i = mk fun n ↦ (stdFCount i n : ℚ) := rfl
@[simp, grind =] theorem coeff_stdFSeq (i n : ℕ) :
    coeff n (stdFSeq i) = (stdFCount i n : ℚ) := coeff_mk n _

/-- Univariate generating series $g_i(z) = \sum_{n \ge 0} \mathrm{stdGCount}(i, n) z^n$. -/
def stdGSeq (i : ℕ) : ℚ⟦X⟧ := mk fun n ↦ (stdGCount i n : ℚ)
theorem stdGSeq_def (i : ℕ) : stdGSeq i = mk fun n ↦ (stdGCount i n : ℚ) := rfl
@[simp, grind =] theorem coeff_stdGSeq (i n : ℕ) :
    coeff n (stdGSeq i) = (stdGCount i n : ℚ) := coeff_mk n _

/-- Univariate generating series $h_i(z) = \sum_{n \ge 0} \mathrm{stdHCount}(i, n) z^n$. -/
def stdHSeq (i : ℕ) : ℚ⟦X⟧ := mk fun n ↦ (stdHCount i n : ℚ)
theorem stdHSeq_def (i : ℕ) : stdHSeq i = mk fun n ↦ (stdHCount i n : ℚ) := rfl
@[simp, grind =] theorem coeff_stdHSeq (i n : ℕ) :
    coeff n (stdHSeq i) = (stdHCount i n : ℚ) := coeff_mk n _

/-- Total prefix generating series $\sum_{n \ge 0} \mathrm{stdPrefixCount}(n) z^n$. -/
def stdPrefixGF : ℚ⟦X⟧ := mk fun n ↦ (stdPrefixCount n : ℚ)
theorem stdPrefixGF_def : stdPrefixGF = mk fun n ↦ (stdPrefixCount n : ℚ) := rfl
@[simp, grind =] theorem coeff_stdPrefixGF (n : ℕ) :
    coeff n stdPrefixGF = (stdPrefixCount n : ℚ) := coeff_mk n _

/-- Bivariate generating series $F(u, z) = \sum_{i \ge 1} f_i(z) u^{i-1}$ in `ℚ⟦X⟧⟦X⟧`. -/
noncomputable def stdF : ℚ⟦X⟧⟦X⟧ := bivarOfSeq fun i ↦ stdFSeq (i + 1)
theorem stdF_def : stdF = bivarOfSeq fun i ↦ stdFSeq (i + 1) := rfl
@[simp, grind =] theorem coeff_stdF (i : ℕ) : coeff i stdF = stdFSeq (i + 1) :=
  coeff_bivarOfSeq _ i

/-- Bivariate generating series $G(u, z) = \sum_{i \ge 0} g_i(z) u^i$ in `ℚ⟦X⟧⟦X⟧`. -/
noncomputable def stdG : ℚ⟦X⟧⟦X⟧ := bivarOfSeq stdGSeq
theorem stdG_def : stdG = bivarOfSeq stdGSeq := rfl
@[simp, grind =] theorem coeff_stdG (i : ℕ) : coeff i stdG = stdGSeq i := coeff_bivarOfSeq _ i

/-- Bivariate generating series $H(u, z) = \sum_{i \ge 0} h_i(z) u^i$ in `ℚ⟦X⟧⟦X⟧`. -/
noncomputable def stdH : ℚ⟦X⟧⟦X⟧ := bivarOfSeq stdHSeq
theorem stdH_def : stdH = bivarOfSeq stdHSeq := rfl
@[simp, grind =] theorem coeff_stdH (i : ℕ) : coeff i stdH = stdHSeq i := coeff_bivarOfSeq _ i

/-- The bivariate generating series `stdF` is triangular. -/
theorem isTriangular_stdF : IsTriangular stdF :=
  isTriangular_bivarOfSeq_succ fun i n h ↦ by simp [stdFCount_eq_zero_of_lt h]

/-- The bivariate generating series `stdG` is triangular. -/
theorem isTriangular_stdG : IsTriangular stdG :=
  isTriangular_bivarOfSeq fun i n h ↦ by simp [stdGCount_eq_zero_of_lt h]

/-- The bivariate generating series `stdH` is triangular. -/
theorem isTriangular_stdH : IsTriangular stdH :=
  isTriangular_bivarOfSeq fun i n h ↦ by simp [stdHCount_eq_zero_of_lt h]

/-- Evaluating $F(u) + G(u) + H(u)$ at $u = 1$ yields `stdPrefixGF`. -/
theorem evalTri_one_stdF_add_stdG_add_stdH :
    evalTri 1 stdF + evalTri 1 stdG + evalTri 1 stdH = stdPrefixGF := by
  ext m
  simp only [map_add, coeff_evalTri, mul_one, one_pow, coeff_stdF, coeff_stdG, coeff_stdH,
    coeff_stdFSeq, coeff_stdGSeq, coeff_stdHSeq, coeff_stdPrefixGF, stdPrefixCount_eq_sum m,
    Nat.cast_sum, Nat.cast_add, ← Finset.sum_add_distrib]

/-! ### State Recurrences and Bivariate Functional Equations -/

/-- State generating-series recurrence for `stdFSeq i` when `1 ≤ i`. -/
theorem stdFSeq_eq_z_mul_succ {i : ℕ} (hi : 1 ≤ i) :
    stdFSeq i = (PowerSeries.X : ℚ⟦X⟧) * stdFSeq (i + 1) +
      if Odd i then (PowerSeries.X : ℚ⟦X⟧) * stdGSeq (i + 1) else 0 := by
  ext (_ | n)
  · split_ifs <;> simp [stdFCount_zero_right]
  · simp only [coeff_stdFSeq, stdFCount_succ hi n, map_add, coeff_succ_X_mul]; split_ifs <;> simp

/-- State generating-series recurrence for `stdHSeq i`. -/
theorem stdHSeq_eq_z_mul_succ (i : ℕ) :
    stdHSeq i = (PowerSeries.X : ℚ⟦X⟧) * stdHSeq (i + 1) +
      if Even i then (PowerSeries.X : ℚ⟦X⟧) * stdGSeq (i + 1) else 0 := by
  ext (_ | n)
  · split_ifs <;> simp [stdHCount_zero_right]
  · simp only [coeff_stdHSeq, stdHCount_succ i n, map_add, coeff_succ_X_mul]; split_ifs <;> simp

/-- At height `0`, `stdGSeq 0 = 1`. -/
@[simp] theorem stdGSeq_zero : stdGSeq 0 = 1 := by ext (_ | n) <;> simp [stdGCount_zero]

/-- At height `1`, `stdGSeq 1 = z + z * stdHSeq 0`. -/
theorem stdGSeq_one : stdGSeq 1 = (PowerSeries.X : ℚ⟦X⟧) + (PowerSeries.X : ℚ⟦X⟧) * stdHSeq 0 := by
  ext (_ | n)
  · simp [stdGCount_eq_zero_of_lt (by omega : 0 < 1)]
  · rcases n with _ | k
    · simp [stdGCount_one_succ, stdHCount_zero_right]
    · simp [stdGCount_one_succ, coeff_X]

/-- For `1 ≤ i`, `stdGSeq (i + 1) = z * stdFSeq i + z * stdGSeq i + z * stdHSeq i`. -/
theorem stdGSeq_succ_of_pos {i : ℕ} (hi : 1 ≤ i) :
    stdGSeq (i + 1) = (PowerSeries.X : ℚ⟦X⟧) * stdFSeq i +
      (PowerSeries.X : ℚ⟦X⟧) * stdGSeq i + (PowerSeries.X : ℚ⟦X⟧) * stdHSeq i := by
  ext (_ | n)
  · simp [stdGCount_eq_zero_of_lt (by omega : 0 < i + 1)]
  · simp [stdGCount_succ_succ hi n]

/-- Even-part form of the bivariate functional equation for `stdF`. -/
theorem stdF_functional_eq_evenPartU :
    X ^ 2 * stdF = C (PowerSeries.X : ℚ⟦X⟧) * X * stdF -
      C ((PowerSeries.X : ℚ⟦X⟧) * stdFSeq 1) * X +
      C (PowerSeries.X : ℚ⟦X⟧) * evenPartU stdG - C (PowerSeries.X : ℚ⟦X⟧) := by
  ext1 k
  rcases k with _ | _ | k
  · have hG0 : constantCoeff stdG = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_stdG, stdGSeq_zero]
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_add, map_mul, map_pow,
      constantCoeff_X, constantCoeff_C, constantCoeff_evenPartU, hG0]; ring
  · simp only [sq, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul, map_sub, map_add, coeff_C_mul,
      coeff_stdF, coeff_evenPartU, coeff_C, coeff_X, show ¬Even 1 by decide, ↓reduceIte]
    rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0)]; ring
  · have hodd : Even (k + 2) ↔ Odd (k + 1) := by rw [Nat.even_add_one, Nat.not_even_iff_odd]
    simp only [sq, mul_assoc, coeff_succ_X_mul, coeff_stdF, map_sub, map_add, coeff_C_mul,
      coeff_evenPartU, coeff_stdG, coeff_C, coeff_X, ite_eq_right (by omega : k + 2 ≠ 0),
      ite_eq_right (by omega : k + 2 ≠ 1), mul_zero, sub_zero]
    rw [stdFSeq_eq_z_mul_succ (by omega : 1 ≤ k + 1)]; simp only [hodd]
    by_cases hk : Odd (k + 1) <;> simp [hk]

/-- Bivariate functional equation for `stdF`:
$2 u^2 F(u) = 2 z u F(u) - 2 z f_1 u + z (G(u) + G(-u)) - 2 z$. -/
theorem stdF_functional_eq :
    2 * X ^ 2 * stdF = 2 * C (PowerSeries.X : ℚ⟦X⟧) * X * stdF -
      2 * C ((PowerSeries.X : ℚ⟦X⟧) * stdFSeq 1) * X +
      C (PowerSeries.X : ℚ⟦X⟧) * (stdG + rescale (-1) stdG) - 2 * C (PowerSeries.X : ℚ⟦X⟧) := by
  linear_combination 2 * stdF_functional_eq_evenPartU +
    C (PowerSeries.X : ℚ⟦X⟧) * two_mul_evenPartU stdG

/-- Odd-part form of the bivariate functional equation for `stdH`. -/
theorem stdH_functional_eq_oddPartU :
    X * stdH = C (PowerSeries.X : ℚ⟦X⟧) * stdH -
      C ((PowerSeries.X : ℚ⟦X⟧) * stdHSeq 0) +
      C (PowerSeries.X : ℚ⟦X⟧) * oddPartU stdG := by
  ext1 (_ | k)
  · have hH0 : constantCoeff stdH = stdHSeq 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_stdH]
    simp only [coeff_zero_eq_constantCoeff_apply, map_add, map_sub, map_mul, constantCoeff_X,
      zero_mul, constantCoeff_C, constantCoeff_oddPartU, mul_zero, add_zero, hH0, sub_self]
  · have hev : Odd (k + 1) ↔ Even k := by rw [Nat.odd_add_one, Nat.not_odd_iff_even]
    simp only [coeff_succ_X_mul, coeff_stdH, map_add, map_sub, coeff_C_mul, coeff_C,
      ite_eq_right (by omega : k + 1 ≠ 0), sub_zero, coeff_oddPartU, coeff_stdG]
    rw [stdHSeq_eq_z_mul_succ k]; simp only [hev]
    by_cases hk : Even k <;> simp [hk]

/-- Bivariate functional equation for `stdH`:
$2 u H(u) = 2 z H(u) - 2 z h_0 + z (G(u) - G(-u))$. -/
theorem stdH_functional_eq :
    2 * X * stdH = 2 * C (PowerSeries.X : ℚ⟦X⟧) * stdH -
      2 * C ((PowerSeries.X : ℚ⟦X⟧) * stdHSeq 0) +
      C (PowerSeries.X : ℚ⟦X⟧) * (stdG - rescale (-1) stdG) := by
  linear_combination 2 * stdH_functional_eq_oddPartU +
    C (PowerSeries.X : ℚ⟦X⟧) * two_mul_oddPartU stdG

/-- Bivariate functional equation for `stdG`:
$G(u) - 1 = z u^2 F(u) + z u G(u) + z u H(u)$. -/
theorem stdG_functional_eq :
    stdG - 1 = C (PowerSeries.X : ℚ⟦X⟧) * X ^ 2 * stdF +
      C (PowerSeries.X : ℚ⟦X⟧) * X * stdG + C (PowerSeries.X : ℚ⟦X⟧) * X * stdH := by
  ext1 k
  rcases k with _ | _ | k
  · have hG0 : constantCoeff stdG = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_stdG, stdGSeq_zero]
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_add, map_mul, map_pow, hG0,
      constantCoeff_one, constantCoeff_C, constantCoeff_X]; ring
  · simp only [map_sub, map_add, mul_assoc, sq, coeff_stdG, coeff_one, one_ne_zero, ↓reduceIte,
      sub_zero, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul, mul_zero, zero_add, coeff_stdH,
      stdGSeq_one, stdGSeq_zero, mul_one]
  · simp only [map_sub, coeff_stdG, coeff_one, ite_eq_right (by omega : k + 1 + 1 ≠ 0), sub_zero,
      map_add, mul_assoc, coeff_C_mul, sq, coeff_succ_X_mul, coeff_stdF, coeff_stdH]
    exact stdGSeq_succ_of_pos (by omega : 1 ≤ k + 1)

/-! ### The Kernel Root $r_2(z)$ and Kernel Factorization -/

/-- Small kernel root $r_2(z) = z \sum_{n \ge 0} \mathcal{C}_n z^{2n} \in \mathbb{Q}\llbracket z
\rrbracket$. -/
noncomputable def stdR2 : ℚ⟦X⟧ :=
  PowerSeries.X * (catalanSeries.map (Nat.castRingHom ℚ)).expand 2 two_ne_zero

theorem stdR2_def :
    stdR2 = PowerSeries.X * (catalanSeries.map (Nat.castRingHom ℚ)).expand 2 two_ne_zero := rfl

@[simp, grind =] theorem constantCoeff_stdR2 : constantCoeff stdR2 = 0 := by
  rw [stdR2_def, map_mul, constantCoeff_X, zero_mul]

/-- Quadratic identity $z r_2(z)^2 - r_2(z) + z = 0$. -/
theorem stdR2_quadratic : PowerSeries.X * stdR2 ^ 2 - stdR2 + PowerSeries.X = 0 := by
  have h1 : (catalanSeries.map (Nat.castRingHom ℚ)) ^ 2 * PowerSeries.X + 1 =
      catalanSeries.map (Nat.castRingHom ℚ) := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
    simpa only [map_add, map_mul, map_pow, map_one, map_X] using h
  have h2 := congrArg (PowerSeries.expand 2 two_ne_zero) h1
  simp only [map_add, map_mul, map_pow, map_one, expand_X] at h2
  rw [stdR2_def]; linear_combination PowerSeries.X * h2

/-- Square-root formula $2 z r_2(z) = 1 - \sqrt{1 - 4 z^2}$. -/
theorem two_mul_X_mul_stdR2 :
    2 * PowerSeries.X * stdR2 = 1 - posSqrt (1 - 4 * PowerSeries.X ^ 2) := by
  let S : ℚ⟦X⟧ := 1 - 2 * PowerSeries.X * stdR2
  have hS0 : constantCoeff S = 1 := by simp [S, constantCoeff_stdR2]
  have hS2 : S ^ 2 = 1 - 4 * PowerSeries.X ^ 2 := by
    dsimp [S]; linear_combination 4 * PowerSeries.X * stdR2_quadratic
  have hS : S = posSqrt (1 - 4 * PowerSeries.X ^ 2) := eq_posSqrt_of_sq_eq hS0 hS2
  dsimp [S] at hS; linear_combination -hS

/-- Lagrange inversion characterization $r_2(z) = T_{1 + z^2}(z)$. -/
theorem stdR2_eq_lagrangeSeries :
    stdR2 = lagrangeSeries (1 + PowerSeries.X ^ 2 : ℚ⟦X⟧) (by simp) := by
  let φ : ℚ⟦X⟧ := 1 + PowerSeries.X ^ 2
  have hφ : IsUnit (constantCoeff φ) := by simp [φ]
  refine (eq_lagrangeSeries_iff φ hφ).mpr ⟨constantCoeff_stdR2, ?_⟩
  have hs : HasSubst stdR2 := .of_constantCoeff_zero' constantCoeff_stdR2
  have hsub : φ.subst stdR2 = 1 + stdR2 ^ 2 := by
    rw [← coe_substAlgHom hs]; simp only [φ, map_add, map_one, map_pow, coe_substAlgHom, subst_X hs]
  rw [hsub]; linear_combination -stdR2_quadratic

/-- Factorization of the bivariate kernel $z - u + z u^2 = (u - r_2)(z r_2 - 1 + z u)$. -/
theorem stdKernel_factor :
    C (PowerSeries.X : ℚ⟦X⟧) - X + C (PowerSeries.X : ℚ⟦X⟧) * X ^ 2 =
      (X - C stdR2) * (C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 - 1) + C (PowerSeries.X : ℚ⟦X⟧) * X) := by
  have hC := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) stdR2_quadratic
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at hC
  simp only [map_sub, map_mul, map_one]; linear_combination hC

/-! ### Kernel Method Solution for $G(u)$, $F(u)$, $f_1$, and $h_0$ -/

private lemma rescale_C_eq (a s : ℚ⟦X⟧) : rescale a (C s : ℚ⟦X⟧⟦X⟧) = C s := by
  ext1 (_ | k) <;> simp

private lemma ne_zero_of_constantCoeff_C_ne_zero {f : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) :
    (C f : ℚ⟦X⟧⟦X⟧) ≠ 0 := by
  intro h0; have h1 := congrArg (PowerSeries.constantCoeff (R := ℚ⟦X⟧)) h0
  rw [constantCoeff_C, constantCoeff_zero] at h1; exact hf (by rw [h1, map_zero])

private lemma ne_zero_of_constantCoeff_ne_zero {f : ℚ⟦X⟧} (hf : constantCoeff f ≠ 0) :
    f ≠ 0 := fun h0 ↦ hf (by rw [h0, map_zero])

private lemma two_mul_X_sub_C_ne_zero (a : ℚ⟦X⟧) : (2 * (X - C a) : ℚ⟦X⟧⟦X⟧) ≠ 0 := fun h0 ↦ by
  have h1 : (2 : ℚ) = 0 := by
    simpa [map_ofNat] using congrArg (fun p : ℚ⟦X⟧⟦X⟧ ↦ constantCoeff (coeff 1 p)) h0
  norm_num at h1

/-- Eliminating $F(u)$ and $H(u)$ from the bivariate system gives the kernel equation for
$G(u)$. -/
theorem stdKernel_mul_stdG :
    (C (PowerSeries.X : ℚ⟦X⟧) - X + C (PowerSeries.X : ℚ⟦X⟧) * X ^ 2) * stdG =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdFSeq 1) * X ^ 2 +
        C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdHSeq 0 + (PowerSeries.X : ℚ⟦X⟧) ^ 2 - 1) * X +
        C (PowerSeries.X : ℚ⟦X⟧) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hid : (C z - X) * (stdG - 1 - (C z * X ^ 2 * stdF + C z * X * stdG + C z * X * stdH)) -
      C z * X * (X ^ 2 * stdF - (C z * X * stdF - C (z * stdFSeq 1) * X +
        C z * evenPartU stdG - C z)) -
      C z * X * (X * stdH - (C z * stdH - C (z * stdHSeq 0) + C z * oddPartU stdG)) -
      C z ^ 2 * X * (evenPartU stdG + oddPartU stdG - stdG) = (C z - X + C z * X ^ 2) * stdG -
        (C (z ^ 2 * stdFSeq 1) * X ^ 2 + C (z ^ 2 * stdHSeq 0 + z ^ 2 - 1) * X + C z) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one]; ring
  rw [sub_eq_zero.mpr stdG_functional_eq, sub_eq_zero.mpr stdF_functional_eq_evenPartU,
    sub_eq_zero.mpr stdH_functional_eq_oddPartU,
    sub_eq_zero.mpr (evenPartU_add_oddPartU stdG)] at hid
  simp only [mul_zero, sub_zero] at hid; exact sub_eq_zero.mp hid.symm

/-- Dividing out the bad factor $u - r_2$ from the kernel equation for $G(u)$. -/
theorem stdG_kernel_divided :
    (C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 - 1) + C (PowerSeries.X : ℚ⟦X⟧) * X) * stdG =
      C (stdR2 * (PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdFSeq 1 +
          (PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdHSeq 0 - 1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2) +
        C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdFSeq 1) * X := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hK := stdKernel_mul_stdG; rw [stdKernel_factor, mul_assoc] at hK
  have hev := congrArg (evalZeroConst stdR2 constantCoeff_stdR2) hK
  rw [map_mul, evalZeroConst_X_sub_C, zero_mul] at hev
  simp only [map_add, map_sub, map_mul, map_pow, map_one, evalZeroConst_C, evalZeroConst_X] at hev
  have hC := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) hev
  simp only [map_zero, map_add, map_sub, map_mul, map_pow, map_one] at hC
  have hRHS : C (z ^ 2 * stdFSeq 1) * X ^ 2 + C (z ^ 2 * stdHSeq 0 + z ^ 2 - 1) * X + C z =
      (X - C stdR2) * (C (stdR2 * z ^ 2 * stdFSeq 1 + z ^ 2 * stdHSeq 0 - 1 + z ^ 2) +
        C (z ^ 2 * stdFSeq 1) * X) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one]; linear_combination -hC
  rw [hRHS] at hK; exact X_sub_C_mul_cancel_of_constantCoeff_eq_zero constantCoeff_stdR2 hK

/-- Specialization at $u = 0$ ($G(0) = 1$) from the divided kernel equation for $G(u)$. -/
theorem stdG_zero_kernel_rel :
    (PowerSeries.X : ℚ⟦X⟧) * stdR2 - 1 =
      stdR2 * (PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdFSeq 1 +
        (PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdHSeq 0 - 1 + (PowerSeries.X : ℚ⟦X⟧) ^ 2 := by
  have h0 := congrArg constantCoeff stdG_kernel_divided
  have hG0 : constantCoeff stdG = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_stdG, stdGSeq_zero]
  simpa [hG0] using h0

private lemma stdG_kernel_divided_simp :
    (C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 - 1) + C (PowerSeries.X : ℚ⟦X⟧) * X) * stdG =
      C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 - 1) +
        C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdFSeq 1) * X := by
  rw [stdG_kernel_divided, ← stdG_zero_kernel_rel]

private lemma stdG_neg_kernel_divided_simp :
    (C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 - 1) - C (PowerSeries.X : ℚ⟦X⟧) * X) *
        rescale (-1) stdG =
      C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 - 1) -
        C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdFSeq 1) * X := by
  have h := congrArg (rescale (-1 : ℚ⟦X⟧)) stdG_kernel_divided_simp
  simpa only [map_mul, map_add, rescale_C_eq, rescale_neg_one_X, mul_neg, ← sub_eq_add_neg] using h

/-- Intermediate $\Xi$-expression for $F(u)$ before dividing out $u(u - z)(u - r_2)$. -/
theorem stdF_xi_eq :
    2 * X * (C (PowerSeries.X : ℚ⟦X⟧) - X + C (PowerSeries.X : ℚ⟦X⟧) * X ^ 2) *
        (X - C (PowerSeries.X : ℚ⟦X⟧)) * stdF =
      C (PowerSeries.X : ℚ⟦X⟧) *
        (-2 * C ((PowerSeries.X : ℚ⟦X⟧) * stdFSeq 1) * X ^ 3 +
          C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdFSeq 1) * X ^ 2 +
          C (PowerSeries.X : ℚ⟦X⟧) * X ^ 2 * rescale (-1) stdG -
          2 * C (PowerSeries.X : ℚ⟦X⟧) * X ^ 2 + 2 * C (stdFSeq 1) * X ^ 2 +
          C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdHSeq 0) * X + C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X -
          2 * C ((PowerSeries.X : ℚ⟦X⟧) * stdFSeq 1) * X - X * rescale (-1) stdG + X +
          C (PowerSeries.X : ℚ⟦X⟧) * rescale (-1) stdG - C (PowerSeries.X : ℚ⟦X⟧)) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hdiff : (C z - X + C z * X ^ 2) * (2 * X ^ 2 * stdF - (2 * C z * X * stdF -
        2 * C (z * stdFSeq 1) * X + C z * (stdG + rescale (-1) stdG) - 2 * C z)) +
      C z * ((C z - X + C z * X ^ 2) * stdG -
        (C (z ^ 2 * stdFSeq 1) * X ^ 2 + C (z ^ 2 * stdHSeq 0 + z ^ 2 - 1) * X + C z)) =
      2 * X * (C z - X + C z * X ^ 2) * (X - C z) * stdF - C z * (-2 * C (z * stdFSeq 1) * X ^ 3 +
        C (z ^ 2 * stdFSeq 1) * X ^ 2 + C z * X ^ 2 * rescale (-1) stdG - 2 * C z * X ^ 2 +
        2 * C (stdFSeq 1) * X ^ 2 + C (z ^ 2 * stdHSeq 0) * X + C (z ^ 2) * X -
        2 * C (z * stdFSeq 1) * X - X * rescale (-1) stdG + X + C z * rescale (-1) stdG - C z) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_one]; ring
  rw [sub_eq_zero.mpr stdF_functional_eq, sub_eq_zero.mpr stdKernel_mul_stdG,
    mul_zero, mul_zero, add_zero] at hdiff
  exact sub_eq_zero.mp hdiff.symm

/-- Divided kernel equation for `stdF`:
$(1 - z^2 - z r_2 - z^2 u^2) F(u) = z^3 (1 + u f_1)$. -/
theorem stdF_kernel_divided :
    (C (1 - (PowerSeries.X : ℚ⟦X⟧) ^ 2 - PowerSeries.X * stdR2) -
        C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * stdF =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 3) * (1 + C (stdFSeq 1) * X) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let A : ℚ⟦X⟧ := z * stdR2 - 1
  have hA2 : A ^ 2 = 1 - z ^ 2 - z * stdR2 := by dsimp [A]; linear_combination z * stdR2_quadratic
  have hstep : 2 * X * (X - C z) * (C (A ^ 2) - C (z ^ 2) * X ^ 2) * stdF = 2 * X *
      (C (z ^ 3 * stdFSeq 1) * X ^ 2 + C (z ^ 3 - z ^ 4 * stdFSeq 1) * X -
        C (z * stdFSeq 1 * A ^ 2)) := by
    have hmul :
        (C (A ^ 2) - C (z ^ 2) * X ^ 2) * (2 * X ^ 2 * stdF - (2 * C z * X * stdF -
            2 * C (z * stdFSeq 1) * X + C z * (stdG + rescale (-1) stdG) - 2 * C z)) +
          C z * (C A - C z * X) * ((C A + C z * X) * stdG - (C A + C (z ^ 2 * stdFSeq 1) * X)) +
          C z * (C A + C z * X) *
            ((C A - C z * X) * rescale (-1) stdG - (C A - C (z ^ 2 * stdFSeq 1) * X)) =
        2 * X * (X - C z) * (C (A ^ 2) - C (z ^ 2) * X ^ 2) * stdF - 2 * X *
          (C (z ^ 3 * stdFSeq 1) * X ^ 2 + C (z ^ 3 - z ^ 4 * stdFSeq 1) * X -
            C (z * stdFSeq 1 * A ^ 2)) := by simp only [map_sub, map_mul, map_pow]; ring
    rw [sub_eq_zero.mpr stdF_functional_eq, sub_eq_zero.mpr stdG_kernel_divided_simp,
      sub_eq_zero.mpr stdG_neg_kernel_divided_simp] at hmul
    simp only [mul_zero, add_zero] at hmul; exact sub_eq_zero.mp hmul.symm
  have hstep1 := mul_cancel_of_ne_zero (by simpa using two_mul_X_sub_C_ne_zero 0) (by
    linear_combination hstep :
      (2 * X) * ((X - C z) * (C (A ^ 2) - C (z ^ 2) * X ^ 2) * stdF) =
        (2 * X) * (C (z ^ 3 * stdFSeq 1) * X ^ 2 + C (z ^ 3 - z ^ 4 * stdFSeq 1) * X -
          C (z * stdFSeq 1 * A ^ 2)))
  have hev := congrArg (evalZeroConst z constantCoeff_X) hstep1
  simp only [mul_assoc, map_mul, map_sub, map_add, map_pow, evalZeroConst_C, evalZeroConst_X] at hev
  have hf1_eq : stdFSeq 1 * A ^ 2 = z ^ 3 := (sub_eq_zero.mp ((mul_eq_zero.mp
    (by linear_combination -hev : z * (z ^ 3 - stdFSeq 1 * A ^ 2) = 0)).resolve_left
    X_ne_zero)).symm
  have hRHS : C (z ^ 3 * stdFSeq 1) * X ^ 2 + C (z ^ 3 - z ^ 4 * stdFSeq 1) * X -
      C (z * stdFSeq 1 * A ^ 2) = (X - C z) * (C (z ^ 3) * (1 + C (stdFSeq 1) * X)) := by
    have hC := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) (congrArg (z * ·) hf1_eq)
    simp only [map_sub, map_mul, map_pow] at hC ⊢; linear_combination -hC
  rw [hRHS] at hstep1
  have hstep2 := X_sub_C_mul_cancel_of_constantCoeff_eq_zero constantCoeff_X
    (by
      linear_combination hstep1 :
        (X - C z) * ((C (A ^ 2) - C (z ^ 2) * X ^ 2) * stdF) =
          (X - C z) * (C (z ^ 3) * (1 + C (stdFSeq 1) * X)))
  simpa only [hA2] using hstep2

/-- Closed form $f_1(z) = r_2(z) - z$. -/
theorem stdFSeq_one_eq : stdFSeq 1 = stdR2 - PowerSeries.X := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have h0 := congrArg constantCoeff stdF_kernel_divided
  have hF0 : constantCoeff stdF = stdFSeq 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_stdF]
  simp only [map_mul, map_sub, map_add, map_pow, constantCoeff_C, constantCoeff_X,
    zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero, hF0, constantCoeff_one,
    add_zero, mul_one] at h0
  have hid : (1 - z ^ 2 - z * stdR2) * (stdR2 - z) = z ^ 3 := by
    dsimp [z]; linear_combination -stdR2_quadratic
  change stdFSeq 1 = stdR2 - z
  exact mul_left_cancel₀ (ne_zero_of_constantCoeff_ne_zero (by simp)) (h0.trans hid.symm)

/-- Alternate closed form $f_1(z) = z r_2(z)^2$. -/
theorem stdFSeq_one_eq_mul_sq : stdFSeq 1 = PowerSeries.X * stdR2 ^ 2 := by
  rw [stdFSeq_one_eq]; linear_combination -stdR2_quadratic

/-- Square-root formula $2 z f_1(z) = 1 - 2 z^2 - \sqrt{1 - 4 z^2}$. -/
theorem two_mul_X_mul_stdFSeq_one :
    2 * PowerSeries.X * stdFSeq 1 =
      1 - 2 * PowerSeries.X ^ 2 - posSqrt (1 - 4 * PowerSeries.X ^ 2) := by
  rw [stdFSeq_one_eq]; linear_combination two_mul_X_mul_stdR2

/-- Closed form $h_0(z) = z r_2(z)$ (Stanley's Exercise 26). -/
theorem stdHSeq_zero_eq : stdHSeq 0 = PowerSeries.X * stdR2 := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have hrel := stdG_zero_kernel_rel; rw [stdFSeq_one_eq] at hrel
  have hmul : z ^ 2 * stdHSeq 0 = z ^ 2 * (z * stdR2) := by
    dsimp [z]; linear_combination -hrel - PowerSeries.X * stdR2_quadratic
  exact mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) hmul

/-- Square-root formula $2 h_0(z) = 1 - \sqrt{1 - 4 z^2}$. -/
theorem two_mul_stdHSeq_zero :
    2 * stdHSeq 0 = 1 - posSqrt (1 - 4 * PowerSeries.X ^ 2) := by
  rw [stdHSeq_zero_eq, ← mul_assoc, two_mul_X_mul_stdR2]

/-- Stanley's Exercise 26 (even lengths): $\mathrm{stdHCount}(0, 2n + 2) = \mathcal{C}_n$. -/
theorem stdHCount_zero_even (n : ℕ) : stdHCount 0 (2 * n + 2) = catalan n := by
  have hc := congrArg (coeff (2 * n + 2)) stdHSeq_zero_eq
  rw [coeff_stdHSeq, stdR2_def, ← mul_assoc, ← sq, coeff_X_pow_mul, coeff_expand_mul,
    coeff_map, catalanSeries_coeff, Nat.coe_castRingHom] at hc
  exact Nat.cast_injective hc

/-- Stanley's Exercise 26 (odd lengths): $\mathrm{stdHCount}(0, 2n + 1) = 0$. -/
theorem stdHCount_zero_odd (n : ℕ) : stdHCount 0 (2 * n + 1) = 0 := by
  have hc := congrArg (coeff (2 * n + 1)) stdHSeq_zero_eq
  rw [coeff_stdHSeq, stdR2_def, ← mul_assoc, ← sq] at hc
  cases n with
  | zero => rw [coeff_X_pow_mul', ite_eq_right (by omega)] at hc; exact Nat.cast_injective hc
  | succ k =>
    rw [coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 2 * (k + 1) + 1),
      show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega,
      coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega : ¬2 ∣ 2 * k + 1)] at hc
    exact Nat.cast_injective hc

/-- Stanley's Exercise 26: the number of Stanley--Dyck words of length $2n + 2$ is the $n$-th
Catalan number $\mathcal{C}_n$. -/
theorem card_stanleyDyckWord_length_succ_succ (n : ℕ) :
    Fintype.card { d : DyckWord // IsStanleyDyckWord d ∧ d.toList.length = 2 * n + 2 } =
      catalan n := by
  have hcard :
      Fintype.card { d : DyckWord // IsStanleyDyckWord d ∧ d.toList.length = 2 * n + 2 } =
        Fintype.card { d : DyckWord //
          IsStanleyDyckWord d ∧ d.toList.length = 2 * n + 2 ∧ d ≠ 0 } :=
    Fintype.card_congr
      { toFun := fun d ↦ ⟨d.1, d.2.1, d.2.2, fun hd0 ↦ by
          have hlen := congrArg (fun x : DyckWord ↦ x.toList.length) hd0
          rw [d.2.2] at hlen; change 2 * n + 2 = ([] : List DyckStep).length at hlen; simp at hlen⟩
        invFun := fun d ↦ ⟨d.1, d.2.1, d.2.2.1⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard, card_nonempty_stanleyDyckWord_eq_stdHCount (2 * n + 2), stdHCount_zero_even n]

/-! ### Simplified Rational Forms and Series Expansions -/

private theorem catalan_expand_sub_one_eq :
    PowerSeries.expand 2 two_ne_zero (catalanSeries.map (Nat.castRingHom ℚ)) - 1 = stdR2 ^ 2 := by
  have hmul : PowerSeries.X *
      (PowerSeries.expand 2 two_ne_zero (catalanSeries.map (Nat.castRingHom ℚ)) - 1) =
      PowerSeries.X * stdR2 ^ 2 := by
    rw [mul_sub, mul_one, ← stdR2_def]; linear_combination -stdR2_quadratic
  exact mul_left_cancel₀ X_ne_zero hmul

private lemma one_sub_X_sq_sub_X_mul_stdR2_mul_stdR2_sq :
    (1 - (PowerSeries.X : ℚ⟦X⟧) ^ 2 - PowerSeries.X * stdR2) * stdR2 ^ 2 =
      (PowerSeries.X : ℚ⟦X⟧) ^ 2 := by
  linear_combination (-stdR2 - PowerSeries.X) * stdR2_quadratic

/-- Repaired rational form for `stdF` (line 377):
$(1 - r_2^2 u^2) F(u) = z r_2^2 (1 + z r_2^2 u)$. -/
theorem stdF_rational :
    (1 - C (stdR2 ^ 2) * X ^ 2) * stdF =
      C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 ^ 2) *
        (1 + C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 ^ 2) * X) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let D : ℚ⟦X⟧ := 1 - z ^ 2 - z * stdR2
  have hD_ne : (C D : ℚ⟦X⟧⟦X⟧) ≠ 0 := ne_zero_of_constantCoeff_C_ne_zero (by simp [D, z])
  have hC := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) one_sub_X_sq_sub_X_mul_stdR2_mul_stdR2_sq
  have hf1 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) stdFSeq_one_eq_mul_sq
  simp only [map_mul] at hC
  have hD_lhs : C D * ((1 - C (stdR2 ^ 2) * X ^ 2) * stdF) = (C D - C (z ^ 2) * X ^ 2) * stdF := by
    dsimp [D, z]; linear_combination -hC * X ^ 2 * stdF
  have hD_rhs : C D * (C (z * stdR2 ^ 2) * (1 + C (z * stdR2 ^ 2) * X)) =
      C (z ^ 3) * (1 + C (stdFSeq 1) * X) := by
    simp only [map_mul, map_pow] at hC hf1 ⊢; rw [hf1]
    linear_combination (C z + C z ^ 2 * C stdR2 ^ 2 * X) * hC
  refine mul_cancel_of_ne_zero hD_ne ?_; rw [hD_lhs, hD_rhs]; exact stdF_kernel_divided

/-- Middle rational form for `stdF` (line 377) in terms of $r_2 / z - 1$. -/
theorem stdF_rational_mid :
    (1 - C (PowerSeries.expand 2 two_ne_zero
          (catalanSeries.map (Nat.castRingHom ℚ)) - 1) * X ^ 2) * stdF =
      C ((PowerSeries.X : ℚ⟦X⟧) *
          (PowerSeries.expand 2 two_ne_zero (catalanSeries.map (Nat.castRingHom ℚ)) - 1)) *
        (1 + C ((PowerSeries.X : ℚ⟦X⟧) *
          (PowerSeries.expand 2 two_ne_zero (catalanSeries.map (Nat.castRingHom ℚ)) - 1)) * X) := by
  simpa only [catalan_expand_sub_one_eq] using stdF_rational

/-- Divided kernel equation for `stdH` (line 380):
$(1 - z^2 - z r_2 - z^2 u^2) H(u) = z^2 (1 - z^2 - z f_1 + z h_0 u)$. -/
theorem stdH_kernel_divided :
    (C (1 - (PowerSeries.X : ℚ⟦X⟧) ^ 2 - PowerSeries.X * stdR2) -
        C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) * X ^ 2) * stdH =
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 2) *
        (C (1 - (PowerSeries.X : ℚ⟦X⟧) ^ 2 - PowerSeries.X * stdFSeq 1) +
          C ((PowerSeries.X : ℚ⟦X⟧) * stdHSeq 0) * X) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let A : ℚ⟦X⟧ := z * stdR2 - 1
  have hA2 : A ^ 2 = 1 - z ^ 2 - z * stdR2 := by
    dsimp [A]; linear_combination z * stdR2_quadratic
  have hC1 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) (by rw [stdFSeq_one_eq]; ring :
    1 - z ^ 2 - z * stdFSeq 1 = 1 - z * stdR2)
  have hC2 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) (by
    dsimp [A]; rw [stdFSeq_one_eq]; linear_combination z ^ 2 * stdR2_quadratic :
    A * (z ^ 2 * stdFSeq 1 - z) = z * (1 - z * stdR2 - z ^ 3 * stdR2))
  have hC3 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) (by
    rw [stdHSeq_zero_eq, hA2]; linear_combination z ^ 2 * stdR2_quadratic :
    -z * stdHSeq 0 * A ^ 2 = -z ^ 3 * (1 - z * stdR2))
  have hC4 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) stdHSeq_zero_eq
  simp only [map_sub, map_mul, map_pow, map_neg, map_one] at hC1 hC2 hC3 hC4
  have hstep :
      2 * (X - C z) * (C (A ^ 2) - C (z ^ 2) * X ^ 2) * stdH =
        2 * (X - C z) * (C (z ^ 2) * (C (1 - z ^ 2 - z * stdFSeq 1) + C (z * stdHSeq 0) * X)) := by
    have hmul :
        (C (A ^ 2) - C (z ^ 2) * X ^ 2) *
            (2 * X * stdH - (2 * C z * stdH - 2 * C (z * stdHSeq 0) +
              C z * (stdG - rescale (-1) stdG))) +
          C z * (C A - C z * X) *
            ((C A + C z * X) * stdG - (C A + C (z ^ 2 * stdFSeq 1) * X)) -
          C z * (C A + C z * X) *
            ((C A - C z * X) * rescale (-1) stdG - (C A - C (z ^ 2 * stdFSeq 1) * X)) =
        2 * (X - C z) * (C (A ^ 2) - C (z ^ 2) * X ^ 2) * stdH - 2 * (X - C z) *
          (C (z ^ 2) * (C (1 - z ^ 2 - z * stdFSeq 1) + C (z * stdHSeq 0) * X)) := by
      simp only [map_sub, map_mul, map_pow, map_one]
      linear_combination -2 * hC3 - 2 * C z * X * hC2 - 2 * C z ^ 4 * X * hC4 +
        2 * (X - C z) * C z ^ 2 * hC1
    rw [sub_eq_zero.mpr stdH_functional_eq, sub_eq_zero.mpr stdG_kernel_divided_simp,
      sub_eq_zero.mpr stdG_neg_kernel_divided_simp] at hmul
    simp only [mul_zero, sub_zero, add_zero] at hmul; exact sub_eq_zero.mp hmul.symm
  have hstep' := mul_cancel_of_ne_zero (two_mul_X_sub_C_ne_zero z) (by linear_combination hstep :
    (2 * (X - C z)) * ((C (A ^ 2) - C (z ^ 2) * X ^ 2) * stdH) =
      (2 * (X - C z)) * (C (z ^ 2) * (C (1 - z ^ 2 - z * stdFSeq 1) + C (z * stdHSeq 0) * X)))
  simpa only [hA2] using hstep'

/-- Simplified rational form for `stdH` (line 381):
$(1 - r_2^2 u^2) H(u) = z r_2 (1 + z r_2^2 u)$. -/
theorem stdH_rational :
    (1 - C (stdR2 ^ 2) * X ^ 2) * stdH =
      C ((PowerSeries.X : ℚ⟦X⟧) * stdR2) *
        (1 + C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 ^ 2) * X) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  let D : ℚ⟦X⟧ := 1 - z ^ 2 - z * stdR2
  have hD_ne : (C D : ℚ⟦X⟧⟦X⟧) ≠ 0 := ne_zero_of_constantCoeff_C_ne_zero (by simp [D, z])
  have hD_r2 : D * stdR2 ^ 2 = z ^ 2 := one_sub_X_sq_sub_X_mul_stdR2_mul_stdR2_sq
  have hC2 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) hD_r2
  have hC1 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧)
    (by rw [stdFSeq_one_eq]; dsimp [D]; linear_combination -z * stdR2_quadratic :
      D * (z * stdR2) = z ^ 2 * (1 - z ^ 2 - z * stdFSeq 1))
  have hC3 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧)
    (by rw [stdHSeq_zero_eq]; linear_combination z ^ 2 * stdR2 * hD_r2 :
      D * (z ^ 2 * stdR2 ^ 3) = z ^ 2 * (z * stdHSeq 0))
  have hD_lhs : C D * ((1 - C (stdR2 ^ 2) * X ^ 2) * stdH) = (C D - C (z ^ 2) * X ^ 2) * stdH := by
    simp only [map_mul] at hC2; linear_combination -hC2 * X ^ 2 * stdH
  have hD_rhs : C D * (C (z * stdR2) * (1 + C (z * stdR2 ^ 2) * X)) =
      C (z ^ 2) * (C (1 - z ^ 2 - z * stdFSeq 1) + C (z * stdHSeq 0) * X) := by
    simp only [map_sub, map_mul, map_pow, map_one] at hC1 hC3 ⊢; linear_combination hC1 + hC3 * X
  refine mul_cancel_of_ne_zero hD_ne ?_; rw [hD_lhs, hD_rhs]; exact stdH_kernel_divided

/-- Simplified rational form for `stdG` (line 385): $(1 - r_2 u) G(u) = 1 - z^2 r_2^3 u$. -/
theorem stdG_rational :
    (1 - C stdR2 * X) * stdG = 1 - C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdR2 ^ 3) * X := by
  let z : ℚ⟦X⟧ := PowerSeries.X; let A : ℚ⟦X⟧ := z * stdR2 - 1
  have hA_ne : (C A : ℚ⟦X⟧⟦X⟧) ≠ 0 := ne_zero_of_constantCoeff_C_ne_zero (by simp [A, z])
  have hC1 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) (by
    dsimp [A]; linear_combination stdR2_quadratic : A * stdR2 = -z)
  have hC2 := congrArg (C : ℚ⟦X⟧ →+* ℚ⟦X⟧⟦X⟧) (by
    rw [stdFSeq_one_eq_mul_sq]; dsimp [A]; linear_combination z ^ 2 * stdR2 ^ 2 * stdR2_quadratic :
    A * (z ^ 2 * stdR2 ^ 3) = -(z ^ 2 * stdFSeq 1))
  refine mul_cancel_of_ne_zero hA_ne ?_
  have hLHS : C A * ((1 - C stdR2 * X) * stdG) = (C A + C z * X) * stdG := by
    simp only [map_mul, map_neg] at hC1; linear_combination -hC1 * X * stdG
  have hRHS : C A * (1 - C (z ^ 2 * stdR2 ^ 3) * X) = C A + C (z ^ 2 * stdFSeq 1) * X := by
    simp only [map_mul, map_neg] at hC2 ⊢; linear_combination -hC2 * X
  rw [hLHS, hRHS]; exact stdG_kernel_divided_simp

/-- Repaired expansion for `stdF` (line 390):
$F(u) = z \sum_{k \ge 0} r_2^{2k+2} u^{2k} + z^2 \sum_{k \ge 0} r_2^{2k+4} u^{2k+1}$. -/
theorem stdF_expansion :
    stdF = C ((PowerSeries.X : ℚ⟦X⟧) * stdR2 ^ 2) * evenGeomSeriesU (stdR2 ^ 2) +
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdR2 ^ 4) * X * evenGeomSeriesU (stdR2 ^ 2) := by
  rw [eq_evenGeomSeriesU_mul_of_mul_eq stdF_rational]; simp only [map_mul, map_pow]; ring

/-- Expansion for `stdG` (line 391):
$G(u) = \sum_{k \ge 0} r_2^k u^k - z^2 \sum_{k \ge 0} r_2^{k+3} u^{k+1}$. -/
theorem stdG_expansion :
    stdG = geomSeriesU stdR2 -
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdR2 ^ 3) * X * geomSeriesU stdR2 := by
  rw [eq_geomSeriesU_mul_of_mul_eq stdG_rational]; ring

/-- Expansion for `stdH` (line 392):
$H(u) = z \sum_{k \ge 0} r_2^{2k+1} u^{2k} + z^2 \sum_{k \ge 0} r_2^{2k+3} u^{2k+1}$. -/
theorem stdH_expansion :
    stdH = C ((PowerSeries.X : ℚ⟦X⟧) * stdR2) * evenGeomSeriesU (stdR2 ^ 2) +
      C ((PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdR2 ^ 3) * X * evenGeomSeriesU (stdR2 ^ 2) := by
  rw [eq_evenGeomSeriesU_mul_of_mul_eq stdH_rational]; simp only [map_mul, map_pow]; ring

/-! ### Ballot Formula and Closed-Form State Series -/

/-- Classical ballot formula for powers of $r_2(z)$:
for $j \ge 1$ and $n \ge 0$, $[z^{2n+j}] r_2(z)^j = \frac{j (2n + j - 1)!}{n! (n + j)!}$. -/
theorem coeff_add_stdR2_pow {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    coeff (2 * n + j) (stdR2 ^ j) =
      ((j * (2 * n + j - 1).factorial : ℕ) : ℚ) /
        ((n.factorial * (n + j).factorial : ℕ) : ℚ) := by
  let φ : ℚ⟦X⟧ := 1 + PowerSeries.X ^ 2
  have hφ : IsUnit (constantCoeff φ) := by simp [φ]
  have hm_succ : (2 * n + j - 1) + 1 = 2 * n + j := Nat.sub_add_cancel (by omega)
  have hm_q : ((2 * n + j - 1 : ℕ) : ℚ) + 1 = ((2 * n + j : ℕ) : ℚ) := by exact_mod_cast hm_succ
  have hlag := coeff_succ_lagrangeSeries_pow φ hφ hj (by omega : j ≤ (2 * n + j - 1) + 1)
  rw [← stdR2_eq_lagrangeSeries, hm_succ, Nat.add_sub_cancel, hm_q] at hlag
  have hφ_exp : φ ^ (2 * n + j) =
      PowerSeries.expand 2 two_ne_zero ((1 + PowerSeries.X : ℚ⟦X⟧) ^ (2 * n + j)) := by
    dsimp [φ]; rw [map_pow, map_add, map_one, expand_X]
  have hpoly : (((1 + Polynomial.X : Polynomial ℚ) ^ (2 * n + j) : Polynomial ℚ) : ℚ⟦X⟧) =
      (1 + PowerSeries.X : ℚ⟦X⟧) ^ (2 * n + j) := by simp
  have hcoeff : coeff (2 * n) (φ ^ (2 * n + j)) = (((2 * n + j).choose n : ℕ) : ℚ) := by
    rw [hφ_exp, coeff_expand_mul, ← hpoly, Polynomial.coeff_coe, add_comm (1 : Polynomial ℚ),
      Polynomial.coeff_X_add_one_pow]
  rw [hlag, Algebra.algebraMap_self, RingHom.id_apply, hcoeff]
  have hnat_choose : (2 * n + j).choose n * n.factorial * (n + j).factorial =
      (2 * n + j) * (2 * n + j - 1).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n + j)
    rw [show 2 * n + j - n = n + j by omega,
      ← Nat.mul_factorial_pred (by omega : 2 * n + j ≠ 0)] at h1; exact h1
  have hq : (((2 * n + j).choose n : ℕ) : ℚ) * (n.factorial : ℚ) * ((n + j).factorial : ℚ) =
      ((2 * n + j : ℕ) : ℚ) * ((2 * n + j - 1).factorial : ℚ) := by exact_mod_cast hnat_choose
  have hden1 : ((2 * n + j : ℕ) : ℚ) ≠ 0 := by positivity
  have hden2 : (n.factorial : ℚ) * ((n + j).factorial : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_mul]; field_simp; exact hq

private lemma coeff_two_mul_X_mul_evenGeomSeriesU (r : ℚ⟦X⟧) (k : ℕ) :
    coeff (2 * k) (X * evenGeomSeriesU r) = 0 := by
  rcases k with _ | m
  · simp
  · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_succ_X_mul,
      coeff_two_mul_add_one_evenGeomSeriesU]

private lemma coeff_two_mul_add_one_X_mul_evenGeomSeriesU (r : ℚ⟦X⟧) (k : ℕ) :
    coeff (2 * k + 1) (X * evenGeomSeriesU r) = r ^ k := by
  rw [coeff_succ_X_mul, coeff_two_mul_evenGeomSeriesU]

/-- Closed-form formula for $f_j(z)$ ($j \ge 1$):
$f_j = z r_2^{j+1}$ for odd $j$ and $f_j = z^2 r_2^{j+2}$ for even $j$. -/
theorem stdFSeq_eq {j : ℕ} (hj : 1 ≤ j) :
    stdFSeq j =
      if Odd j then (PowerSeries.X : ℚ⟦X⟧) * stdR2 ^ (j + 1)
      else (PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdR2 ^ (j + 2) := by
  have hc := congrArg (coeff (j - 1)) stdF_expansion
  rw [coeff_stdF, Nat.sub_add_cancel hj] at hc
  simp only [map_add, mul_assoc, coeff_C_mul] at hc
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, coeff_two_mul_add_one_evenGeomSeriesU,
      coeff_two_mul_add_one_X_mul_evenGeomSeriesU] at hc
    simp only [mul_zero, zero_add, ← pow_mul, ← pow_add] at hc
    rw [ite_eq_right (by simp : ¬Odd (2 * (m + 1))), hc,
      show 4 + 2 * m = 2 * (m + 1) + 2 by omega]
  · rw [show 2 * k + 1 - 1 = 2 * k by omega, coeff_two_mul_evenGeomSeriesU,
      coeff_two_mul_X_mul_evenGeomSeriesU] at hc
    simp only [mul_zero, add_zero, ← pow_mul, ← pow_add] at hc
    rw [ite_eq_left (odd_two_mul_add_one k), hc, show 2 + 2 * k = 2 * k + 1 + 1 by omega]

/-- Closed-form formula for $g_j(z)$ ($j \ge 1$): $g_j = r_2^j - z^2 r_2^{j+2}$. -/
theorem stdGSeq_eq {j : ℕ} (hj : 1 ≤ j) :
    stdGSeq j = stdR2 ^ j - (PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdR2 ^ (j + 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hc := congrArg (coeff (k + 1)) stdG_expansion
  rw [coeff_stdG, map_sub, coeff_geomSeriesU, mul_assoc, coeff_C_mul, coeff_succ_X_mul,
    coeff_geomSeriesU] at hc
  rw [hc, mul_assoc ((PowerSeries.X : ℚ⟦X⟧) ^ 2), ← pow_add, show 3 + k = k + 1 + 2 by omega]

/-- Closed-form formula for $h_j(z)$ ($j \ge 0$):
$h_j = z^2 r_2^{j+2}$ for odd $j$ and $h_j = z r_2^{j+1}$ for even $j$. -/
theorem stdHSeq_eq (j : ℕ) :
    stdHSeq j =
      if Odd j then (PowerSeries.X : ℚ⟦X⟧) ^ 2 * stdR2 ^ (j + 2)
      else (PowerSeries.X : ℚ⟦X⟧) * stdR2 ^ (j + 1) := by
  have hc := congrArg (coeff j) stdH_expansion
  rw [coeff_stdH] at hc; simp only [map_add, mul_assoc, coeff_C_mul] at hc
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rw [coeff_two_mul_evenGeomSeriesU, coeff_two_mul_X_mul_evenGeomSeriesU] at hc
    simp only [mul_zero, add_zero, ← pow_mul, ← pow_succ'] at hc
    rw [ite_eq_right (by simp : ¬Odd (2 * k)), hc]
  · rw [coeff_two_mul_add_one_evenGeomSeriesU, coeff_two_mul_add_one_X_mul_evenGeomSeriesU] at hc
    simp only [mul_zero, zero_add, ← pow_mul, ← pow_add] at hc
    rw [ite_eq_left (odd_two_mul_add_one k), hc, show 3 + 2 * k = 2 * k + 1 + 2 by omega]

/-! ### Total Prefix Generating Function $F(1) + G(1) + H(1)$ -/

private lemma coeff_lt_two_stdR2_sq {m : ℕ} (hm : m < 2) : coeff m (stdR2 ^ 2) = 0 :=
  coeff_of_lt_order m
    ((Nat.cast_lt.mpr hm).trans_le (le_order_pow_of_constantCoeff_eq_zero 2 constantCoeff_stdR2))

/-- Polynomial-denominator identity for the total prefix generating function:
$(1 - 2 z)(F(1) + G(1) + H(1)) = \frac{1}{2}(1 - 2 z)(1 - z) + \frac{1}{2}(1 + z)\sqrt{1 - 4 z^2}$.
-/
theorem one_sub_two_X_mul_stdPrefixGF :
    (1 - 2 * PowerSeries.X) * stdPrefixGF =
      (1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) * (C (2⁻¹ : ℚ)) +
        (1 + PowerSeries.X) * (C (2⁻¹ : ℚ)) * posSqrt (1 - 4 * PowerSeries.X ^ 2) := by
  let z : ℚ⟦X⟧ := PowerSeries.X
  have htri_den2 : IsTriangular (1 - C (stdR2 ^ 2) * X ^ 2 : ℚ⟦X⟧⟦X⟧) :=
    isTriangular_one.sub (isTriangular_C_mul_X_pow fun m hm ↦ coeff_lt_two_stdR2_sq hm)
  have htri_den1 : IsTriangular (1 - C stdR2 * X : ℚ⟦X⟧⟦X⟧) :=
    isTriangular_one.sub (isTriangular_C_mul_X constantCoeff_stdR2)
  have htri_numF : IsTriangular (1 + C (z * stdR2 ^ 2) * X : ℚ⟦X⟧⟦X⟧) :=
    isTriangular_one.add (isTriangular_C_mul_X (by simp))
  have hF1 : (1 - stdR2 ^ 2) * evalTri 1 stdF = (z * stdR2 ^ 2) * (1 + z * stdR2 ^ 2) := by
    have h := congrArg (evalTri 1) stdF_rational
    rwa [evalTri_mul 1 htri_den2 isTriangular_stdF, evalTri_sub, evalTri_one,
      evalTri_C_mul_X_pow 1 fun m hm ↦ coeff_lt_two_stdR2_sq hm, one_pow, mul_one,
      evalTri_C_mul 1 _ htri_numF, evalTri_add, evalTri_one, evalTri_C_mul_X 1 (by simp),
      mul_one] at h
  have hH1 : (1 - stdR2 ^ 2) * evalTri 1 stdH = (z * stdR2) * (1 + z * stdR2 ^ 2) := by
    have h := congrArg (evalTri 1) stdH_rational
    rwa [evalTri_mul 1 htri_den2 isTriangular_stdH, evalTri_sub, evalTri_one,
      evalTri_C_mul_X_pow 1 fun m hm ↦ coeff_lt_two_stdR2_sq hm, one_pow, mul_one,
      evalTri_C_mul 1 _ htri_numF, evalTri_add, evalTri_one, evalTri_C_mul_X 1 (by simp),
      mul_one] at h
  have hG1 : (1 - stdR2) * evalTri 1 stdG = 1 - z ^ 2 * stdR2 ^ 3 := by
    have h := congrArg (evalTri 1) stdG_rational
    rwa [evalTri_mul 1 htri_den1 isTriangular_stdG, evalTri_sub, evalTri_one,
      evalTri_C_mul_X 1 constantCoeff_stdR2, mul_one, evalTri_sub, evalTri_one,
      evalTri_C_mul_X 1 (by simp), mul_one] at h
  have h1r_ne : (1 + stdR2 : ℚ⟦X⟧) ≠ 0 := ne_zero_of_constantCoeff_ne_zero (by simp)
  have hFH1 : (1 - stdR2) * (evalTri 1 stdF + evalTri 1 stdH) =
      z * stdR2 * (1 + z * stdR2 ^ 2) := by
    refine mul_left_cancel₀ h1r_ne ?_; linear_combination hF1 + hH1
  have hsum : (1 - stdR2) * stdPrefixGF = 1 + z * stdR2 := by
    rw [← evalTri_one_stdF_add_stdG_add_stdH]; linear_combination hFH1 + hG1
  let S : ℚ⟦X⟧ := posSqrt (1 - 4 * z ^ 2)
  have hS_sq : S ^ 2 = 1 - 4 * z ^ 2 := posSqrt_sq (by simp [z])
  have hstep1 : (S + (2 * z - 1)) * stdPrefixGF = z * (3 - S) := by
    linear_combination 2 * z * hsum + (stdPrefixGF + z) * two_mul_X_mul_stdR2
  have hstep2 : 4 * z * (1 - 2 * z) * stdPrefixGF =
      2 * z * (1 - 2 * z) * (1 - z) + 2 * z * (1 + z) * S := by
    linear_combination (S - (2 * z - 1)) * hstep1 - stdPrefixGF * hS_sq - z * hS_sq
  have hC2 : (2 : ℚ⟦X⟧) * C (2⁻¹ : ℚ) = 1 := by
    rw [← map_ofNat (C : ℚ →+* ℚ⟦X⟧) 2, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have h4_ne : (4 : ℚ⟦X⟧) ≠ 0 := ne_zero_of_constantCoeff_ne_zero (by rw [map_ofNat]; norm_num)
  refine mul_left_cancel₀ (mul_ne_zero h4_ne X_ne_zero) ?_
  calc 4 * z * ((1 - 2 * z) * stdPrefixGF) = 4 * z * (1 - 2 * z) * stdPrefixGF := by ring
    _ = 2 * z * (1 - 2 * z) * (1 - z) + 2 * z * (1 + z) * S := hstep2
    _ = 2 * z * (1 - 2 * z) * (1 - z) * (2 * C (2⁻¹ : ℚ)) +
          2 * z * (1 + z) * (2 * C (2⁻¹ : ℚ)) * S := by rw [hC2]; ring
    _ = 4 * z * ((1 - 2 * z) * (1 - z) * C (2⁻¹ : ℚ) + (1 + z) * C (2⁻¹ : ℚ) * S) := by ring

/-- Explicit closed form for the total prefix generating function (line 418):
$F(1) + G(1) + H(1) = \frac{1 - z}{2} + \frac{1}{2} \frac{1 + z}{1 - 2 z} \sqrt{1 - 4 z^2}$. -/
theorem stdPrefixGF_eq :
    stdPrefixGF =
      (1 - PowerSeries.X) * (C (2⁻¹ : ℚ)) +
        (1 + PowerSeries.X) * (C (2⁻¹ : ℚ)) * (1 - 2 * PowerSeries.X)⁻¹ *
          posSqrt (1 - 4 * PowerSeries.X ^ 2) := by
  have hinv : (1 - 2 * PowerSeries.X : ℚ⟦X⟧)⁻¹ * (1 - 2 * PowerSeries.X) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  have h := congrArg ((1 - 2 * PowerSeries.X : ℚ⟦X⟧)⁻¹ * ·) one_sub_two_X_mul_stdPrefixGF
  rw [← mul_assoc, hinv, one_mul] at h; rw [h, mul_add]
  congr 1
  · rw [← mul_assoc (1 - 2 * PowerSeries.X)⁻¹, ← mul_assoc (1 - 2 * PowerSeries.X)⁻¹, hinv, one_mul]
  · ring

private lemma catalan_four_eq : catalan 4 = 14 := by
  rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, catalan_two, catalan_three]

private lemma posSqrt_one_sub_four_X_sq_eq :
    posSqrt (1 - 4 * (PowerSeries.X : ℚ⟦X⟧) ^ 2) =
      1 - 2 * PowerSeries.X ^ 2 *
        PowerSeries.expand 2 two_ne_zero (catalanSeries.map (Nat.castRingHom ℚ)) := by
  have h := two_mul_X_mul_stdR2; rw [stdR2_def] at h; linear_combination h

private lemma coeff_posSqrt_even (m : ℕ) :
    coeff (2 * m + 2) (posSqrt (1 - 4 * (PowerSeries.X : ℚ⟦X⟧) ^ 2)) = -2 * (catalan m : ℚ) := by
  rw [posSqrt_one_sub_four_X_sq_eq, map_sub, coeff_one, ite_eq_right (by omega), zero_sub,
    mul_assoc, coeff_ofNat_mul, coeff_X_pow_mul, coeff_expand_mul, coeff_map,
    catalanSeries_coeff, Nat.coe_castRingHom]; ring

private lemma coeff_posSqrt_odd (m : ℕ) :
    coeff (2 * m + 1) (posSqrt (1 - 4 * (PowerSeries.X : ℚ⟦X⟧) ^ 2)) = 0 := by
  rw [posSqrt_one_sub_four_X_sq_eq, map_sub, coeff_one, ite_eq_right (by omega), zero_sub,
    mul_assoc, coeff_ofNat_mul]
  rcases m with _ | k
  · rw [coeff_X_pow_mul', ite_eq_right (by omega), mul_zero, neg_zero]
  · rw [coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 2 * (k + 1) + 1),
      show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega,
      coeff_expand_of_not_dvd 2 two_ne_zero _ (by omega : ¬2 ∣ 2 * k + 1), mul_zero, neg_zero]

private lemma coeff_succ_prefix_step (k : ℕ) :
    (stdPrefixCount (k + 1) : ℚ) = 2 * (stdPrefixCount k : ℚ) +
      (coeff (k + 1) ((1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) * (C (2⁻¹ : ℚ))) +
        2⁻¹ * (coeff (k + 1) (posSqrt (1 - 4 * PowerSeries.X ^ 2)) +
          coeff k (posSqrt (1 - 4 * PowerSeries.X ^ 2)))) := by
  have hc := congrArg (coeff (k + 1)) one_sub_two_X_mul_stdPrefixGF
  have hL : coeff (k + 1) ((1 - 2 * PowerSeries.X) * stdPrefixGF) =
      (stdPrefixCount (k + 1) : ℚ) - 2 * (stdPrefixCount k : ℚ) := by
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_ofNat_mul, coeff_succ_X_mul,
      coeff_stdPrefixGF, coeff_stdPrefixGF]
  have heq : (1 + PowerSeries.X) * C (2⁻¹ : ℚ) * posSqrt (1 - 4 * PowerSeries.X ^ 2) =
      C (2⁻¹ : ℚ) * (posSqrt (1 - 4 * PowerSeries.X ^ 2) +
        PowerSeries.X * posSqrt (1 - 4 * PowerSeries.X ^ 2)) := by ring
  rw [hL, map_add, heq, coeff_C_mul, map_add, coeff_succ_X_mul] at hc; linear_combination hc

private lemma coeff_poly_part (k : ℕ) :
    coeff (k + 1) ((1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) * (C (2⁻¹ : ℚ))) =
      if k = 0 then -3 / 2 else if k = 1 then 1 else 0 := by
  have heq : (1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) * (C (2⁻¹ : ℚ)) =
      C (2⁻¹ : ℚ) * (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) := by ring
  rw [heq, coeff_C_mul, map_add, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero k),
    coeff_ofNat_mul, coeff_ofNat_mul, coeff_X, coeff_X_pow]
  rcases k with _ | _ | k
  · simp; norm_num
  · simp
  · rw [ite_eq_right (by omega : k + 3 ≠ 1), ite_eq_right (by omega : k + 3 ≠ 2),
      ite_eq_right (by omega : k + 2 ≠ 0), ite_eq_right (by omega : k + 2 ≠ 1)]; norm_num

private lemma stdPrefixCount_step_of_ge_two {k : ℕ} (hk : 2 ≤ k) :
    stdPrefixCount (k + 1) + catalan ((k - 1) / 2) = 2 * stdPrefixCount k := by
  have h := coeff_succ_prefix_step k
  rw [coeff_poly_part, ite_eq_right (by omega), ite_eq_right (by omega), zero_add] at h
  have hS : coeff (k + 1) (posSqrt (1 - 4 * (PowerSeries.X : ℚ⟦X⟧) ^ 2)) +
      coeff k (posSqrt (1 - 4 * (PowerSeries.X : ℚ⟦X⟧) ^ 2)) =
      -2 * (catalan ((k - 1) / 2) : ℚ) := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
      rw [show (2 * (j + 1) - 1) / 2 = j by omega,
        show 2 * (j + 1) + 1 = 2 * (j + 1) + 1 from rfl, coeff_posSqrt_odd,
        show 2 * (j + 1) = 2 * j + 2 by omega, coeff_posSqrt_even, zero_add]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
      rw [show (2 * (j + 1) + 1 - 1) / 2 = j + 1 by omega,
        show 2 * (j + 1) + 1 + 1 = 2 * (j + 1) + 2 by omega, coeff_posSqrt_even,
        coeff_posSqrt_odd, add_zero]
  rw [hS] at h
  exact Nat.cast_injective (by push_cast; linear_combination h :
    ((stdPrefixCount (k + 1) + catalan ((k - 1) / 2) : ℕ) : ℚ) = ((2 * stdPrefixCount k : ℕ) : ℚ))

private lemma stdPrefixCount_step_eq {k a m b c : ℕ} (hk : 2 ≤ k) (ha : stdPrefixCount k = a)
    (hm : (k - 1) / 2 = m) (hb : catalan m = b) (hc : 2 * a = c + b) :
    stdPrefixCount (k + 1) = c := by
  have h := stdPrefixCount_step_of_ge_two hk; rw [ha, hm, hb] at h; omega

/-- Exact counts of Stanley--Dyck path prefixes of lengths $n = 0, \dots, 11$ (line 419):
`1, 1, 2, 3, 5, 9, 16, 30, 55, 105, 196, 378`. -/
theorem stdPrefixCount_values :
    stdPrefixCount 0 = 1 ∧ stdPrefixCount 1 = 1 ∧ stdPrefixCount 2 = 2 ∧
      stdPrefixCount 3 = 3 ∧ stdPrefixCount 4 = 5 ∧ stdPrefixCount 5 = 9 ∧
      stdPrefixCount 6 = 16 ∧ stdPrefixCount 7 = 30 ∧ stdPrefixCount 8 = 55 ∧
      stdPrefixCount 9 = 105 ∧ stdPrefixCount 10 = 196 ∧ stdPrefixCount 11 = 378 := by
  have hs1 : coeff 1 (posSqrt (1 - 4 * (PowerSeries.X : ℚ⟦X⟧) ^ 2)) = 0 := by
    simpa using coeff_posSqrt_odd 0
  have hs2 : coeff 2 (posSqrt (1 - 4 * (PowerSeries.X : ℚ⟦X⟧) ^ 2)) = -2 := by
    simpa [catalan_zero] using coeff_posSqrt_even 0
  have h0 : stdPrefixCount 0 = 1 := by
    have hc := congrArg constantCoeff one_sub_two_X_mul_stdPrefixGF
    simp only [map_mul, map_add, map_sub, map_one, map_ofNat, constantCoeff_X, mul_zero,
      sub_zero, one_mul, constantCoeff_C, constantCoeff_posSqrt] at hc
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_stdPrefixGF] at hc
    exact_mod_cast (by linarith : (stdPrefixCount 0 : ℚ) = 1)
  have h1 : stdPrefixCount 1 = 1 := by
    have h := coeff_succ_prefix_step 0
    rw [coeff_poly_part, ite_eq_left rfl, hs1, coeff_zero_posSqrt, h0] at h
    exact_mod_cast (by push_cast at h; linarith : (stdPrefixCount 1 : ℚ) = 1)
  have h2 : stdPrefixCount 2 = 2 := by
    have h := coeff_succ_prefix_step 1
    rw [coeff_poly_part, ite_eq_right (by omega), ite_eq_left rfl, hs2, hs1, h1] at h
    exact_mod_cast (by push_cast at h; linarith : (stdPrefixCount 2 : ℚ) = 2)
  let step := @stdPrefixCount_step_eq
  have h3 : stdPrefixCount 3 = 3 := step (by omega) h2 rfl catalan_zero rfl
  have h4 : stdPrefixCount 4 = 5 := step (by omega) h3 rfl catalan_one rfl
  have h5 : stdPrefixCount 5 = 9 := step (by omega) h4 rfl catalan_one rfl
  have h6 : stdPrefixCount 6 = 16 := step (by omega) h5 rfl catalan_two rfl
  have h7 : stdPrefixCount 7 = 30 := step (by omega) h6 rfl catalan_two rfl
  have h8 : stdPrefixCount 8 = 55 := step (by omega) h7 rfl catalan_three rfl
  have h9 : stdPrefixCount 9 = 105 := step (by omega) h8 rfl catalan_three rfl
  have h10 : stdPrefixCount 10 = 196 := step (by omega) h9 rfl catalan_four_eq rfl
  have h11 : stdPrefixCount 11 = 378 := step (by omega) h10 rfl catalan_four_eq rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end Combinatorics

end Papers.arxiv_2402_01429
