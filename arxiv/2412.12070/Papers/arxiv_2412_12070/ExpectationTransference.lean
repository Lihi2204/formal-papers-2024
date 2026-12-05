module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.FourierDim
public import Papers.arxiv_2412_12070.MomentTransference
public import Papers.arxiv_2412_12070.BumpSetup
public import Papers.arxiv_2412_12070.AppendixBridge

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Expectation Transference Principle (§3)

This module formalizes Section 3 of Chow–Yu, *Simultaneous and
multiplicative Diophantine approximation on missing-digit fractals* (`arXiv:2412.12070`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Dyadic ETP discrepancy**: `dyadicETPErrorSubset`, `dyadicETPError`, and the prefix-moment
   identity `dyadicETPError_eq_momentEN`.
2. **Dyadic shell and divisor-multiplicity reduction**: finite dual boxes `dualRectBox`, dyadic
   frequency shells `dualRectShell`, conjugate symmetry `norm_measureFourierCoeff_neg`, and the
   shell-sum error bounds `abs_dyadicETPErrorSubset_le_shell_sum` and
   `abs_dyadicETPError_le_shell_sum`.
3. **Theorem 3.1 (`\label{thm: ETP}` — Dyadic split ETP)**: `dyadic_split_ETP_subset` and
   `dyadic_split_ETP` for product measures $\mu = \bigotimes_{j=1}^k \nu_j$ on $[0, 1]^k$.
4. **Theorem 3.2 (`\label{thm: ETP for general measure}` — Dyadic general ETP)**:
   `dyadic_general_ETP_subset`, `dyadic_general_ETP`, and the equal-side-length specializations
   `dyadic_general_ETP_cube_subset` and `dyadic_general_ETP_cube`.
5. **Summation bridges to `SatisfiesETP`**: `satisfiesETP_of_bounded_error`,
   `abs_momentEN_sub_lebesgue_le_of_dyadic`, `satisfiesETP_of_summable_dyadic_error`, and
   `satisfiesETP_of_dyadic_o`.

## Main declarations

- `Papers.arxiv_2412_12070.dyadicETPErrorSubset`,
  `Papers.arxiv_2412_12070.dyadicETPError`,
  `Papers.arxiv_2412_12070.dyadicETPError_eq_momentEN`.
- `Papers.arxiv_2412_12070.measureFourierCoeff_neg`,
  `Papers.arxiv_2412_12070.norm_measureFourierCoeff_neg`,
  `Papers.arxiv_2412_12070.dualRectBox`,
  `Papers.arxiv_2412_12070.dualRectShell`,
  `Papers.arxiv_2412_12070.abs_dyadicETPErrorSubset_le_shell_sum`,
  `Papers.arxiv_2412_12070.abs_dyadicETPError_le_shell_sum`.
- `Papers.arxiv_2412_12070.dyadic_split_ETP_subset`,
  `Papers.arxiv_2412_12070.dyadic_split_ETP`.
- `Papers.arxiv_2412_12070.dyadic_general_ETP_subset`,
  `Papers.arxiv_2412_12070.dyadic_general_ETP`,
  `Papers.arxiv_2412_12070.dyadic_general_ETP_cube_subset`,
  `Papers.arxiv_2412_12070.dyadic_general_ETP_cube`.
- `Papers.arxiv_2412_12070.satisfiesETP_of_bounded_error`,
  `Papers.arxiv_2412_12070.abs_momentEN_sub_lebesgue_le_of_dyadic`,
  `Papers.arxiv_2412_12070.satisfiesETP_of_summable_dyadic_error`,
  `Papers.arxiv_2412_12070.satisfiesETP_of_dyadic_o`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 1298–1396 (§3
`\label{sec: ETP}`, Theorem 3.1 `\label{thm: ETP}`, and Theorem 3.2
`\label{thm: ETP for general measure}`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Measure Set
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Dyadic ETP discrepancy and prefix-moment connection -/

/-- Subset expectation discrepancy
$\sum_{n \in S} (\mu(A^*_n(\cdot; \mathbf{d})) - \lambda_k(A^*_n(\cdot; \mathbf{d})))$. -/
noncomputable def dyadicETPErrorSubset {k : ℕ} (μ : Measure (Fin k → ℝ)) (w : ℝ → ℝ)
    (y : Fin k → ℝ) (d : Fin k → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ n ∈ S, (cubeIntegral μ (periodizedRectBump w y n d) -
    lebesgueCubeIntegral (periodizedRectBump w y n d))

/-- Definitional expansion of `dyadicETPErrorSubset`. -/
theorem dyadicETPErrorSubset_def {k : ℕ} (μ : Measure (Fin k → ℝ)) (w : ℝ → ℝ)
    (y : Fin k → ℝ) (d : Fin k → ℝ) (S : Finset ℕ) :
    dyadicETPErrorSubset μ w y d S =
      ∑ n ∈ S, (cubeIntegral μ (periodizedRectBump w y n d) -
        lebesgueCubeIntegral (periodizedRectBump w y n d)) := by
  rw [dyadicETPErrorSubset]

/-- Dyadic expectation discrepancy $\tilde{E}_N(\mu) =
\sum_{N \le n < 2N} (\mu(A^*_n(\cdot; \mathbf{d})) - \lambda_k(A^*_n(\cdot; \mathbf{d})))$. -/
noncomputable def dyadicETPError {k : ℕ} (μ : Measure (Fin k → ℝ)) (w : ℝ → ℝ)
    (y : Fin k → ℝ) (d : Fin k → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico N (2 * N), (cubeIntegral μ (periodizedRectBump w y n d) -
    lebesgueCubeIntegral (periodizedRectBump w y n d))

/-- Definitional expansion of `dyadicETPError`. -/
theorem dyadicETPError_def {k : ℕ} (μ : Measure (Fin k → ℝ)) (w : ℝ → ℝ)
    (y : Fin k → ℝ) (d : Fin k → ℝ) (N : ℕ) :
    dyadicETPError μ w y d N =
      ∑ n ∈ Finset.Ico N (2 * N), (cubeIntegral μ (periodizedRectBump w y n d) -
        lebesgueCubeIntegral (periodizedRectBump w y n d)) := by
  rw [dyadicETPError]

/-- `dyadicETPError` is `dyadicETPErrorSubset` on the full dyadic block $[N, 2N)$. -/
theorem dyadicETPError_eq_subset {k : ℕ} (μ : Measure (Fin k → ℝ)) (w : ℝ → ℝ)
    (y : Fin k → ℝ) (d : Fin k → ℝ) (N : ℕ) :
    dyadicETPError μ w y d N = dyadicETPErrorSubset μ w y d (Finset.Ico N (2 * N)) := by
  rw [dyadicETPError_def, dyadicETPErrorSubset_def]

/-- Connection between `dyadicETPError` and prefix moments `momentEN`:
$\tilde{E}_N(\mu) = (E_{2N-1}(\mu) - E_{N-1}(\mu)) - (E_{2N-1}(\lambda) - E_{N-1}(\lambda))$. -/
theorem dyadicETPError_eq_momentEN {k : ℕ} (μ : Measure (Fin k → ℝ)) (w : ℝ → ℝ)
    (y : Fin k → ℝ) (d : Fin k → ℝ) {N : ℕ} (hN : 1 ≤ N)
    (f : ℕ → (Fin k → ℝ) → ℝ)
    (hf : ∀ n ∈ Finset.Ico N (2 * N), f n = periodizedRectBump w y n d) :
    dyadicETPError μ w y d N =
      (momentEN μ f (2 * N - 1) - momentEN μ f (N - 1)) -
        (momentEN (unitCubeLebesgue k) f (2 * N - 1) -
          momentEN (unitCubeLebesgue k) f (N - 1)) := by
  have hdisj : Disjoint (Finset.Icc 1 (N - 1)) (Finset.Ico N (2 * N)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hn1 hn2
    omega
  have hunion : Finset.Icc 1 (2 * N - 1) = Finset.Icc 1 (N - 1) ∪ Finset.Ico N (2 * N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdiff : ∀ ν : Measure (Fin k → ℝ),
      momentEN ν f (2 * N - 1) - momentEN ν f (N - 1) =
        ∑ n ∈ Finset.Ico N (2 * N), cubeIntegral ν (f n) := fun ν ↦ by
    rw [momentEN_def, momentEN_def, hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hdiff μ, hdiff (unitCubeLebesgue k), ← Finset.sum_sub_distrib, dyadicETPError_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hf n hn, cubeIntegral_unitCubeLebesgue]

/-! ### Conjugate symmetry, dual boxes, dyadic shells, and shell reduction -/

/-- Conjugate symmetry of integer Fourier coefficients:
$\hat{\mu}(-\boldsymbol{\xi}) = \overline{\hat{\mu}(\boldsymbol{\xi})}$. -/
theorem measureFourierCoeff_neg {k : ℕ} (μ : Measure (Fin k → ℝ)) (ξ : Fin k → ℤ) :
    measureFourierCoeff μ (-ξ) = star (measureFourierCoeff μ ξ) := by
  rw [measureFourierCoeff_def, measureFourierCoeff_def]
  change _ = (starRingEnd ℂ) (∫ x in Set.Icc (0 : Fin k → ℝ) 1, stdAddChar (-dotIntReal ξ x) ∂μ)
  rw [← integral_conj]
  refine setIntegral_congr_fun isClosed_Icc.measurableSet fun x _ ↦ ?_
  have hdot : dotIntReal (-ξ) x = -dotIntReal ξ x := by simp [dotIntReal_def]
  change stdAddChar (-dotIntReal (-ξ) x) = star (stdAddChar (-dotIntReal ξ x))
  rw [hdot, stdAddChar_def, stdAddChar_def, CircleMethod.star_stdExp]

/-- Even modulus symmetry $|\hat{\mu}(-\boldsymbol{\xi})| = |\hat{\mu}(\boldsymbol{\xi})|$. -/
theorem norm_measureFourierCoeff_neg {k : ℕ} (μ : Measure (Fin k → ℝ)) (ξ : Fin k → ℤ) :
    ‖measureFourierCoeff μ (-ξ)‖ = ‖measureFourierCoeff μ ξ‖ := by
  rw [measureFourierCoeff_neg, norm_star]

/-- Finite integer dual box
$\{\boldsymbol{\xi} \in \mathbb{Z}^k : |\xi_j| \le t / d_j \text{ for all } j\}$. -/
noncomputable def dualRectBox {k : ℕ} (d : Fin k → ℝ) (t : ℝ) : Finset (Fin k → ℤ) :=
  if 0 ≤ t then
    Fintype.piFinset (fun j : Fin k ↦ Finset.Icc (-⌊t / d j⌋) ⌊t / d j⌋)
  else ∅

/-- Definitional expansion of `dualRectBox`. -/
theorem dualRectBox_def {k : ℕ} (d : Fin k → ℝ) (t : ℝ) :
    dualRectBox d t =
      if 0 ≤ t then
        Fintype.piFinset (fun j : Fin k ↦ Finset.Icc (-⌊t / d j⌋) ⌊t / d j⌋)
      else ∅ := by
  rw [dualRectBox]

/-- Membership characterization for `dualRectBox d t`. -/
@[simp, grind =]
theorem mem_dualRectBox_iff {k : ℕ} {d : Fin k → ℝ} {t : ℝ} {ξ : Fin k → ℤ} :
    ξ ∈ dualRectBox d t ↔ 0 ≤ t ∧ ∀ j, |(ξ j : ℝ)| ≤ t / d j := by
  rw [dualRectBox_def]
  split_ifs with ht
  · simp only [ht, true_and, Fintype.mem_piFinset, Finset.mem_Icc]
    refine forall_congr' fun j ↦ ?_
    rw [abs_le]
    constructor
    · rintro ⟨hlo, hhi⟩
      have h1 : (-(⌊t / d j⌋ : ℤ) : ℝ) ≤ (ξ j : ℝ) := by exact_mod_cast hlo
      have h2 : (ξ j : ℝ) ≤ (⌊t / d j⌋ : ℝ) := by exact_mod_cast hhi
      have hfl : (⌊t / d j⌋ : ℝ) ≤ t / d j := Int.floor_le (t / d j)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨?_, Int.le_floor.mpr hhi⟩
      have hneg : -(ξ j : ℝ) ≤ t / d j := by linarith
      have hle_fl : -(ξ j : ℤ) ≤ ⌊t / d j⌋ := Int.le_floor.mpr (by exact_mod_cast hneg)
      omega
  · simp [ht]

/-- For $t \ge 0$, `dualRectBox d t` has the same elements as `dualRect d t`. -/
theorem mem_dualRectBox_iff_mem_dualRect {k : ℕ} {d : Fin k → ℝ}
    {t : ℝ} (ht : 0 ≤ t) {ξ : Fin k → ℤ} :
    ξ ∈ dualRectBox d t ↔ ξ ∈ dualRect d t := by
  rw [mem_dualRectBox_iff, mem_dualRect_iff, and_iff_right ht]

/-- Monotonicity of `dualRectBox d t` in $t$ when $d_j > 0$. -/
theorem dualRectBox_mono {k : ℕ} {d : Fin k → ℝ} (hd : ∀ j, 0 < d j) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) : dualRectBox d t₁ ⊆ dualRectBox d t₂ := by
  intro ξ hξ
  rw [mem_dualRectBox_iff] at hξ ⊢
  exact ⟨hξ.1.trans ht, fun j ↦ (hξ.2 j).trans (div_le_div_of_nonneg_right ht (hd j).le)⟩

/-- Dyadic frequency shell: for $u = 0$, $\mathcal{R}^\vee \setminus \{\mathbf{0}\}$;
for $u \ge 1$, $2^u \mathcal{R}^\vee \setminus 2^{u-1} \mathcal{R}^\vee$. -/
noncomputable def dualRectShell {k : ℕ} (d : Fin k → ℝ) : ℕ → Finset (Fin k → ℤ)
  | 0 => (dualRectBox d 1).erase 0
  | u + 1 => dualRectBox d ((2 : ℝ) ^ (u + 1)) \ dualRectBox d ((2 : ℝ) ^ u)

/-- Definitional expansion of `dualRectShell` at $u = 0$. -/
theorem dualRectShell_zero {k : ℕ} (d : Fin k → ℝ) :
    dualRectShell d 0 = (dualRectBox d 1).erase 0 := by
  rw [dualRectShell]

/-- Definitional expansion of `dualRectShell` at $u + 1$. -/
theorem dualRectShell_succ {k : ℕ} (d : Fin k → ℝ) (u : ℕ) :
    dualRectShell d (u + 1) =
      dualRectBox d ((2 : ℝ) ^ (u + 1)) \ dualRectBox d ((2 : ℝ) ^ u) := by
  rw [dualRectShell]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_of_nonneg s (fun _ ↦ 1) f (fun _ _ ↦ zero_le_one) hf

private lemma dualRectShell_subset_box {k : ℕ} (d : Fin k → ℝ) (u : ℕ) :
    dualRectShell d u ⊆ dualRectBox d ((2 : ℝ) ^ u) := by
  cases u with
  | zero => simpa [dualRectShell_zero] using Finset.erase_subset (0 : Fin k → ℤ) (dualRectBox d 1)
  | succ v => rw [dualRectShell_succ]; exact Finset.sdiff_subset

private lemma ne_zero_of_mem_dualRectShell {k : ℕ} {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    {u : ℕ} {ξ : Fin k → ℤ} (hξ : ξ ∈ dualRectShell d u) : ξ ≠ 0 := by
  cases u with
  | zero => exact (Finset.mem_erase.mp hξ).1
  | succ v =>
      intro h0
      subst h0
      have hnot := (Finset.mem_sdiff.mp hξ).2
      apply hnot
      rw [mem_dualRectBox_iff]
      refine ⟨by positivity, fun j ↦ ?_⟩
      simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
      exact div_nonneg (by positivity) (hd j).le

private lemma exists_mem_dualRectBox_two_pow {k : ℕ} {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (ξ : Fin k → ℤ) : ∃ u : ℕ, ξ ∈ dualRectBox d ((2 : ℝ) ^ u) := by
  let M : ℝ := ∑ j : Fin k, |(ξ j : ℝ)| * d j
  obtain ⟨u, hu⟩ := pow_unbounded_of_one_lt M one_lt_two
  refine ⟨u, mem_dualRectBox_iff.mpr ⟨by positivity, fun j ↦ ?_⟩⟩
  rw [le_div_iff₀ (hd j)]
  have hle : |(ξ j : ℝ)| * d j ≤ M :=
    Finset.single_le_sum (f := fun i : Fin k ↦ |(ξ i : ℝ)| * d i)
      (fun i _ ↦ mul_nonneg (abs_nonneg _) (hd i).le) (Finset.mem_univ j)
  exact hle.trans hu.le

private noncomputable def shellIdx {k : ℕ} {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    (ξ : Fin k → ℤ) : ℕ :=
  Nat.find (exists_mem_dualRectBox_two_pow hd ξ)

private lemma mem_dualRectShell_iff_shellIdx {k : ℕ} {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    {u : ℕ} {ξ : Fin k → ℤ} (hξ : ξ ≠ 0) :
    ξ ∈ dualRectShell d u ↔ shellIdx hd ξ = u := by
  classical
  have hspec : ξ ∈ dualRectBox d ((2 : ℝ) ^ shellIdx hd ξ) :=
    Nat.find_spec (exists_mem_dualRectBox_two_pow hd ξ)
  have hmin : ∀ m < shellIdx hd ξ, ξ ∉ dualRectBox d ((2 : ℝ) ^ m) :=
    fun m hm ↦ Nat.find_min (exists_mem_dualRectBox_two_pow hd ξ) hm
  cases u with
  | zero =>
      rw [dualRectShell_zero, Finset.mem_erase, and_iff_right hξ]
      constructor
      · intro hmem
        have hle : shellIdx hd ξ ≤ 0 := Nat.find_min' _ (by simpa using hmem)
        omega
      · intro heq; simpa [heq] using hspec
  | succ v =>
      rw [dualRectShell_succ, Finset.mem_sdiff]
      constructor
      · rintro ⟨hmem, hnot⟩
        have hle : shellIdx hd ξ ≤ v + 1 := Nat.find_min' _ hmem
        have hgt : v < shellIdx hd ξ := by
          by_contra hle'
          push Not at hle'
          have hpow : (2 : ℝ) ^ shellIdx hd ξ ≤ (2 : ℝ) ^ v :=
            pow_le_pow_right₀ one_le_two hle'
          exact hnot (dualRectBox_mono hd hpow hspec)
        omega
      · intro heq
        exact ⟨heq ▸ hspec, hmin v (by omega)⟩

private noncomputable def shellSigmaEquiv {k : ℕ} {d : Fin k → ℝ} (hd : ∀ j, 0 < d j) :
    (Σ u : ℕ, {ξ : Fin k → ℤ // ξ ∈ dualRectShell d u}) ≃ {ξ : Fin k → ℤ // ξ ≠ 0} where
  toFun p := ⟨p.2.1, ne_zero_of_mem_dualRectShell hd p.2.2⟩
  invFun x := ⟨shellIdx hd x.1, ⟨x.1, (mem_dualRectShell_iff_shellIdx hd x.2).mpr rfl⟩⟩
  left_inv p := by
    rcases p with ⟨u, ⟨ξ, hξ⟩⟩
    have hidx : shellIdx hd ξ = u :=
      (mem_dualRectShell_iff_shellIdx hd (ne_zero_of_mem_dualRectShell hd hξ)).mp hξ
    subst hidx
    rfl
  right_inv x := rfl

private lemma norm_periodizedCoeff_le_uniform {k : ℕ} (w : ℝ → ℝ) (y : Fin k → ℝ) (n : ℕ)
    {d : Fin k → ℝ} (hd : ∀ j, 0 < d j) (ξ : Fin k → ℤ) :
    ‖periodizedCoeff w y n d ξ‖ ≤
      (max (∫ t : ℝ, |w t|) 1) ^ k * (n : ℝ) ^ k * (∏ j, d j) := by
  let C₀ : ℝ := max (∫ t : ℝ, |w t|) 1
  have hC₀_nn : 0 ≤ C₀ := le_trans zero_le_one (le_max_right _ _)
  have hprod_nn : 0 ≤ ∏ j : Fin k, d j := Finset.prod_nonneg fun j _ ↦ (hd j).le
  rw [periodizedCoeff_def]
  split_ifs with hdvd
  · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg n), norm_stdAddChar, mul_one, norm_prod]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd _).le]
    rw [Finset.prod_mul_distrib]
    have hprod_f : ∏ j : Fin k, ‖fourier1D w (d j * (ξ j : ℝ))‖ ≤ C₀ ^ k := by
      calc ∏ j : Fin k, ‖fourier1D w (d j * (ξ j : ℝ))‖
          ≤ ∏ _j : Fin k, C₀ := prod_le_prod_of_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _)
            fun j _ ↦ (norm_fourier1D_le w _).trans (le_max_left _ _)
        _ = C₀ ^ k := by simp
    calc (n : ℝ) ^ k * ((∏ j : Fin k, d j) * ∏ j : Fin k, ‖fourier1D w (d j * (ξ j : ℝ))‖)
        ≤ (n : ℝ) ^ k * ((∏ j : Fin k, d j) * C₀ ^ k) := by gcongr
      _ = C₀ ^ k * (n : ℝ) ^ k * (∏ j : Fin k, d j) := by ring
  · rw [norm_zero]
    positivity

private lemma card_filter_dvd_le_divisors {k : ℕ} {S : Finset ℕ}
    {ξ : Fin k → ℤ} (hξ : ξ ≠ 0) :
    let _ : DecidablePred (fun n : ℕ ↦ ∀ j : Fin k, (n : ℤ) ∣ ξ j) := Classical.decPred _
    ∃ j₀ : Fin k, ξ j₀ ≠ 0 ∧
      (S.filter fun n : ℕ ↦ ∀ j : Fin k, (n : ℤ) ∣ ξ j).card ≤
        (Nat.divisors (ξ j₀).natAbs).card := by
  classical
  intro dec
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hξ
  refine ⟨j₀, hj₀, Finset.card_le_card fun n hn ↦ ?_⟩
  rw [Finset.mem_filter] at hn
  have hm_ne : (ξ j₀).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hj₀
  exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (hn.2 j₀), hm_ne⟩

/-- **Core dyadic shell and divisor-multiplicity reduction** on any subset
$S \subseteq [N, 2N)$: bounds $|\sum_{n \in S} (\mu(A^*_n) - \lambda_k(A^*_n))|$ by a rapidly
decaying dyadic-shell sum of $|\hat{\mu}(\boldsymbol{\xi})|$ with uniform constant
$C = C(k, w, L, \varepsilon_0) > 0$. -/
theorem abs_dyadicETPErrorSubset_le_shell_sum {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (L : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C > (0 : ℝ), ∀ (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ],
      μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 →
      ∀ (N : ℕ), 1 ≤ N → ∀ (S : Finset ℕ), S ⊆ Finset.Ico N (2 * N) →
      ∀ (y : Fin k → ℝ) (d : Fin k → ℝ), (∀ j, 0 < d j) →
      ∀ (B : ℕ → ℝ), (∀ u, 0 ≤ B u) → (∀ u j, (2 : ℝ) ^ u / d j ≤ B u) →
      Summable (fun u : ℕ ↦ ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀ *
        ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖) →
      |dyadicETPErrorSubset μ w y d S| ≤
        C * (N : ℝ) ^ k * (∏ j, d j) *
          ∑' u : ℕ, ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀ *
            ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖ := by
  classical
  obtain ⟨CL, hCL, hdec⟩ := norm_periodizedCoeff_decay (k := k) hw_smooth hw_supp L
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := divisor_bound hε₀
  let C₀ : ℝ := max (∫ t : ℝ, |w t|) 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Ceff : ℝ := max (CL * (2 : ℝ) ^ L) (C₀ ^ k)
  have hCeff_pos : 0 < Ceff := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Ceff * (2 : ℝ) ^ k * Cdiv, by positivity, ?_⟩
  intro μ _ hμ N hN S hS y d hd B hB_nn hB hsum_rhs
  have hS_pos : ∀ n ∈ S, 1 ≤ n := fun n hn ↦ hN.trans (Finset.mem_Ico.mp (hS hn)).1
  have hS_lt : ∀ n ∈ S, (n : ℝ) ≤ 2 * (N : ℝ) := fun n hn ↦ by
    have hlt : n < 2 * N := (Finset.mem_Ico.mp (hS hn)).2
    exact_mod_cast hlt.le
  let g : ℕ → {ξ : Fin k → ℤ // ξ ≠ 0} → ℂ := fun n ξ ↦
    periodizedCoeff w y n d ξ.1 * measureFourierCoeff μ (-ξ.1)
  have hg_norm_sum : ∀ n ∈ S, Summable (fun ξ : {ξ : Fin k → ℤ // ξ ≠ 0} ↦ ‖g n ξ‖) := by
    intro n hn
    have hsub : Summable (fun ξ : {ξ : Fin k → ℤ // ξ ≠ 0} ↦ ‖periodizedCoeff w y n d ξ.1‖) :=
      (summable_norm_periodizedCoeff hw_smooth hw_supp (hS_pos n hn) hd y).subtype _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ ?_) hsub
    dsimp only [g]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_measureFourierCoeff_le_one μ (-ξ.1))
  have hg_sum : ∀ n ∈ S, Summable (g n) := fun n hn ↦ (hg_norm_sum n hn).of_norm
  have hH_sum : Summable (fun ξ : {ξ : Fin k → ℤ // ξ ≠ 0} ↦ ∑ n ∈ S, ‖g n ξ‖) :=
    summable_sum fun n hn ↦ hg_norm_sum n hn
  have hF_norm_sum : Summable (fun ξ : {ξ : Fin k → ℤ // ξ ≠ 0} ↦ ‖∑ n ∈ S, g n ξ‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ξ ↦ norm_sum_le S (fun n ↦ g n ξ)) hH_sum
  have herr_eq : ((dyadicETPErrorSubset μ w y d S : ℝ) : ℂ) =
      ∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0}, ∑ n ∈ S, g n ξ := by
    rw [dyadicETPErrorSubset_def, Complex.ofReal_sum]
    have hterm : ∀ n ∈ S,
        ((cubeIntegral μ (periodizedRectBump w y n d) -
            lebesgueCubeIntegral (periodizedRectBump w y n d) : ℝ) : ℂ) =
          ∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0}, g n ξ := fun n hn ↦ by
      rw [cubeIntegral_def, lebesgueCubeIntegral_def]
      exact integral_periodizedRectBump_sub_lebesgue hw_smooth hw_supp (hS_pos n hn) hd y μ hμ
    rw [Finset.sum_congr rfl hterm, ← Summable.tsum_finsetSum hg_sum]
  have habs_le_H : |dyadicETPErrorSubset μ w y d S| ≤
      ∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0}, ∑ n ∈ S, ‖g n ξ‖ := by
    calc |dyadicETPErrorSubset μ w y d S|
        = ‖((dyadicETPErrorSubset μ w y d S : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0}, ∑ n ∈ S, g n ξ‖ := by rw [herr_eq]
      _ ≤ ∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0}, ‖∑ n ∈ S, g n ξ‖ :=
          norm_tsum_le_tsum_norm hF_norm_sum
      _ ≤ ∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0}, ∑ n ∈ S, ‖g n ξ‖ :=
          hF_norm_sum.tsum_le_tsum (fun ξ ↦ norm_sum_le S (fun n ↦ g n ξ)) hH_sum
  let H : (Fin k → ℤ) → ℝ := fun ξ ↦
    (∑ n ∈ S, ‖periodizedCoeff w y n d ξ‖) * ‖measureFourierCoeff μ ξ‖
  have hH_eq : ∀ ξ : {ξ : Fin k → ℤ // ξ ≠ 0}, (∑ n ∈ S, ‖g n ξ‖) = H ξ.1 := fun ξ ↦ by
    dsimp only [g, H]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [norm_mul, norm_measureFourierCoeff_neg]
  have hH_sub : Summable (fun ξ : {ξ : Fin k → ℤ // ξ ≠ 0} ↦ H ξ.1) :=
    hH_sum.congr hH_eq
  let e := shellSigmaEquiv hd
  have hH_sigma : Summable (fun p : (Σ u : ℕ, {ξ : Fin k → ℤ // ξ ∈ dualRectShell d u}) ↦
      H (e p).1) := (e.summable_iff).mpr hH_sub
  have hH_shell_sum : Summable (fun u : ℕ ↦ ∑ ξ ∈ dualRectShell d u, H ξ) := by
    refine (hH_sigma.sigma' fun u ↦ Summable.of_finite).congr fun u ↦ ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort (dualRectShell d u)]
    rfl
  have hH_group : (∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0}, H ξ.1) =
      ∑' u : ℕ, ∑ ξ ∈ dualRectShell d u, H ξ := by
    rw [← e.tsum_eq]
    have hsigma := (hH_sigma.hasSum.sigma fun u ↦ (Summable.of_finite (f := fun c ↦
      H (e ⟨u, c⟩).1)).hasSum).tsum_eq
    rw [← hsigma]
    refine tsum_congr fun u ↦ ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort (dualRectShell d u)]
    rfl
  have hshell_bound : ∀ u : ℕ, ∑ ξ ∈ dualRectShell d u, H ξ ≤
      (Ceff * (2 : ℝ) ^ k * Cdiv * (N : ℝ) ^ k * (∏ j, d j)) *
        (((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀ *
          ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖) := by
    intro u
    have hprod_nn : 0 ≤ ∏ j : Fin k, d j := Finset.prod_nonneg fun j _ ↦ (hd j).le
    have hcoeff_shell : ∀ n ∈ S, ∀ ξ ∈ dualRectShell d u,
        ‖periodizedCoeff w y n d ξ‖ ≤
          Ceff * ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (2 * (N : ℝ)) ^ k * (∏ j, d j) := by
      intro n hn ξ hξ
      have hn_pow : (n : ℝ) ^ k ≤ (2 * (N : ℝ)) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) (hS_lt n hn) k
      cases u with
      | zero =>
          have h1 := norm_periodizedCoeff_le_uniform w y n hd ξ
          have hC₀_le : C₀ ^ k ≤ Ceff := le_max_right _ _
          simp only [pow_zero, Real.one_rpow, mul_one]
          calc ‖periodizedCoeff w y n d ξ‖
              ≤ C₀ ^ k * (n : ℝ) ^ k * (∏ j, d j) := h1
            _ ≤ Ceff * (2 * (N : ℝ)) ^ k * (∏ j, d j) := by gcongr
      | succ v =>
          have hnot_box : ξ ∉ dualRectBox d ((2 : ℝ) ^ v) := (Finset.mem_sdiff.mp hξ).2
          have hnot_rect : ξ ∉ dualRect d ((2 : ℝ) ^ v) := by
            rwa [← mem_dualRectBox_iff_mem_dualRect (by positivity)]
          have h1 := hdec n (hS_pos n hn) d hd y ((2 : ℝ) ^ v) (one_le_pow₀ one_le_two) ξ hnot_rect
          have hpow_eq : ((2 : ℝ) ^ v) ^ (-(L : ℝ)) =
              (2 : ℝ) ^ L * ((2 : ℝ) ^ (v + 1)) ^ (-(L : ℝ)) := by
            rw [pow_succ, Real.mul_rpow (by positivity) zero_le_two, ← mul_assoc,
              mul_comm ((2 : ℝ) ^ L), mul_assoc, ← Real.rpow_natCast (2 : ℝ) L,
              ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, mul_one]
          have hCL_le : CL * (2 : ℝ) ^ L ≤ Ceff := le_max_left _ _
          calc ‖periodizedCoeff w y n d ξ‖
              ≤ CL * ((2 : ℝ) ^ v) ^ (-(L : ℝ)) * (n : ℝ) ^ k * (∏ j, d j) := h1
            _ = (CL * (2 : ℝ) ^ L) * ((2 : ℝ) ^ (v + 1)) ^ (-(L : ℝ)) *
                  (n : ℝ) ^ k * (∏ j, d j) := by rw [hpow_eq]; ring
            _ ≤ Ceff * ((2 : ℝ) ^ (v + 1)) ^ (-(L : ℝ)) *
                  (2 * (N : ℝ)) ^ k * (∏ j, d j) := by gcongr
    have hinner : ∀ ξ ∈ dualRectShell d u,
        ∑ n ∈ S, ‖periodizedCoeff w y n d ξ‖ ≤
          Ceff * (2 : ℝ) ^ k * Cdiv * (N : ℝ) ^ k * (∏ j, d j) *
            (((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀) := by
      intro ξ hξ
      let Sdiv := S.filter fun n : ℕ ↦ ∀ j : Fin k, (n : ℤ) ∣ ξ j
      have hsum_eq : ∑ n ∈ S, ‖periodizedCoeff w y n d ξ‖ =
          ∑ n ∈ Sdiv, ‖periodizedCoeff w y n d ξ‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs with hdvd
        · rfl
        · simp [periodizedCoeff_def, hdvd]
      have hne0 : ξ ≠ 0 := ne_zero_of_mem_dualRectShell hd hξ
      obtain ⟨j₀, hj₀, hcard_le⟩ := card_filter_dvd_le_divisors (S := S) hne0
      have hcard_real : (Sdiv.card : ℝ) ≤ Cdiv * (B u) ^ ε₀ := by
        have hm1 : 1 ≤ (ξ j₀).natAbs := Int.natAbs_pos.mpr hj₀
        have hbox : ξ ∈ dualRectBox d ((2 : ℝ) ^ u) := dualRectShell_subset_box d u hξ
        have hcoord : ((ξ j₀).natAbs : ℝ) ≤ B u := by
          have habs : ((ξ j₀).natAbs : ℝ) = |(ξ j₀ : ℝ)| := by simp
          rw [habs]
          exact ((mem_dualRectBox_iff.mp hbox).2 j₀).trans (hB u j₀)
        have hSdiv_le : Sdiv.card ≤ (Nat.divisors (ξ j₀).natAbs).card := by
          convert hcard_le
        calc (Sdiv.card : ℝ)
            ≤ ((Nat.divisors (ξ j₀).natAbs).card : ℝ) := by exact_mod_cast hSdiv_le
          _ ≤ Cdiv * ((ξ j₀).natAbs : ℝ) ^ ε₀ := hdiv _ hm1
          _ ≤ Cdiv * (B u) ^ ε₀ :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hcoord hε₀.le) hCdiv.le
      rw [hsum_eq]
      calc ∑ n ∈ Sdiv, ‖periodizedCoeff w y n d ξ‖
          ≤ ∑ _n ∈ Sdiv, (Ceff * ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (2 * (N : ℝ)) ^ k * (∏ j, d j)) :=
            Finset.sum_le_sum fun n hn ↦ hcoeff_shell n (Finset.mem_filter.mp hn).1 ξ hξ
        _ = (Sdiv.card : ℝ) *
              (Ceff * ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (2 * (N : ℝ)) ^ k * (∏ j, d j)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Cdiv * (B u) ^ ε₀) *
              (Ceff * ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (2 * (N : ℝ)) ^ k * (∏ j, d j)) := by gcongr
        _ = Ceff * (2 : ℝ) ^ k * Cdiv * (N : ℝ) ^ k * (∏ j, d j) *
              (((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀) := by rw [mul_pow]; ring
    calc ∑ ξ ∈ dualRectShell d u, H ξ
        ≤ ∑ ξ ∈ dualRectShell d u,
            (Ceff * (2 : ℝ) ^ k * Cdiv * (N : ℝ) ^ k * (∏ j, d j) *
              (((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀)) * ‖measureFourierCoeff μ ξ‖ := by
          refine Finset.sum_le_sum fun ξ hξ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hinner ξ hξ) (norm_nonneg _)
      _ = (Ceff * (2 : ℝ) ^ k * Cdiv * (N : ℝ) ^ k * (∏ j, d j)) *
            (((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀ *
              ∑ ξ ∈ dualRectShell d u, ‖measureFourierCoeff μ ξ‖) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (Ceff * (2 : ℝ) ^ k * Cdiv * (N : ℝ) ^ k * (∏ j, d j)) *
            (((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀ *
              ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (dualRectShell_subset_box d u)
                fun _ _ _ ↦ norm_nonneg _)
              (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (hB_nn u) _)))
            (by positivity)
  calc |dyadicETPErrorSubset μ w y d S|
      ≤ ∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0}, ∑ n ∈ S, ‖g n ξ‖ := habs_le_H
    _ = ∑' ξ : {ξ : Fin k → ℤ // ξ ≠ 0}, H ξ.1 := tsum_congr hH_eq
    _ = ∑' u : ℕ, ∑ ξ ∈ dualRectShell d u, H ξ := hH_group
    _ ≤ ∑' u : ℕ, (Ceff * (2 : ℝ) ^ k * Cdiv * (N : ℝ) ^ k * (∏ j, d j)) *
          (((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀ *
            ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖) :=
        hH_shell_sum.tsum_le_tsum hshell_bound (hsum_rhs.mul_left _)
    _ = Ceff * (2 : ℝ) ^ k * Cdiv * (N : ℝ) ^ k * (∏ j, d j) *
          ∑' u : ℕ, ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀ *
            ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖ := by
        rw [tsum_mul_left]

/-- **Core dyadic shell and divisor-multiplicity reduction** for the full dyadic block
$[N, 2N)$. -/
theorem abs_dyadicETPError_le_shell_sum {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (L : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C > (0 : ℝ), ∀ (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ],
      μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 →
      ∀ (N : ℕ), 1 ≤ N →
      ∀ (y : Fin k → ℝ) (d : Fin k → ℝ), (∀ j, 0 < d j) →
      ∀ (B : ℕ → ℝ), (∀ u, 0 ≤ B u) → (∀ u j, (2 : ℝ) ^ u / d j ≤ B u) →
      Summable (fun u : ℕ ↦ ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀ *
        ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖) →
      |dyadicETPError μ w y d N| ≤
        C * (N : ℝ) ^ k * (∏ j, d j) *
          ∑' u : ℕ, ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ ε₀ *
            ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖ := by
  obtain ⟨C, hC, hbound⟩ := abs_dyadicETPErrorSubset_le_shell_sum (k := k) hw_smooth hw_supp L hε₀
  refine ⟨C, hC, fun μ _ hμ N hN y d hd B hB_nn hB hsum ↦ ?_⟩
  rw [dyadicETPError_eq_subset]
  exact hbound μ hμ N hN (Finset.Ico N (2 * N)) Finset.Subset.rfl y d hd B hB_nn hB hsum

/-! ### Theorem 3.1: Dyadic split ETP -/

private lemma isProbabilityMeasure_lift1D_aux (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (lift1D ν) where
  measure_univ := by
    have hmeas : Measurable (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [lift1D_def, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma lift1D_Icc_eq_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    lift1D ν (Set.Icc (0 : Fin 1 → ℝ) 1) = 1 := by
  have hmeas : Measurable (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have hpre : (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) ⁻¹' Set.Icc (0 : Fin 1 → ℝ) 1 =
      Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  rw [lift1D_def, Measure.map_apply hmeas isClosed_Icc.measurableSet, hpre]
  exact (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hν

private lemma sum_dualRectBox_pi_eq {k : ℕ} (ν : Fin k → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] {d : Fin k → ℝ} (hd : ∀ j, 0 < d j)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ ξ ∈ dualRectBox d t, ‖measureFourierCoeff (Measure.pi ν) ξ‖) =
      ∏ j : Fin k, ∑ m ∈ freqBox 1 (t / d j), ‖measureFourierCoeff (lift1D (ν j)) m‖ := by
  let I : Fin k → Finset ℤ := fun j ↦ Finset.Icc (-⌊t / d j⌋) ⌊t / d j⌋
  have hbox : dualRectBox d t = Fintype.piFinset I := by
    simp [dualRectBox_def, ht, I]
  rw [hbox]
  simp_rw [measureFourierCoeff_pi, norm_prod]
  rw [← Finset.prod_univ_sum I (fun (j : Fin k) (z : ℤ) ↦
    ‖measureFourierCoeff (lift1D (ν j)) (fun _ : Fin 1 ↦ z)‖)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have htd_nn : 0 ≤ t / d j := div_nonneg ht (hd j).le
  have hbox1 : freqBox 1 (t / d j) = Fintype.piFinset (fun _ : Fin 1 ↦ I j) := by
    simp [freqBox_def, htd_nn, I]
  rw [hbox1]
  let e : ℤ ≃ (Fin 1 → ℤ) :=
    { toFun := fun z _ ↦ z
      invFun := fun m ↦ m 0
      left_inv := fun _ ↦ rfl
      right_inv := fun m ↦ by ext i; fin_cases i; rfl }
  refine Finset.sum_equiv e (fun z ↦ ?_) (fun z _ ↦ rfl)
  simp [e]

private lemma pi_compl_Icc_eq_zero {k : ℕ} (ν : Fin k → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (hν : ∀ j, ν j (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    Measure.pi ν (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 := by
  rw [prob_compl_eq_zero_iff isClosed_Icc.measurableSet]
  have hcube : Set.Icc (0 : Fin k → ℝ) 1 = Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [hcube, Measure.pi_pi]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  exact (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp (hν j)

private lemma prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Theorem 3.1 (`\label{thm: ETP}`, subset form)**: for a product of probability measures
$\mu = \bigotimes_{j=1}^k \nu_j$ supported on $[0, 1]^k$ and any $\varepsilon > 0$, there exists
$C = C(k, w, \nu, \varepsilon) > 0$ such that for all $N \ge 1$, $S \subseteq [N, 2N)$,
$\mathbf{y} \in \mathbb{R}^k$, and $\mathbf{d} \in (0, 1/2]^k$,
$|\sum_{n \in S} (\mu(A^*_n) - \lambda_k(A^*_n))| \le
C N^{k + \varepsilon} \prod_{j=1}^k d_j^{\dim_{\ell^1}(\nu_j) - \varepsilon}$. -/
theorem dyadic_split_ETP_subset {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (ν : Fin k → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (hν : ∀ j, ν j (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Ico N (2 * N) →
      ∀ y : Fin k → ℝ, ∀ d : Fin k → ℝ, (∀ j, 0 < d j ∧ d j ≤ 1 / 2) →
        |dyadicETPErrorSubset (Measure.pi ν) w y d S| ≤
          C * (N : ℝ) ^ ((k : ℝ) + ε) * ∏ j : Fin k, (d j) ^ (fourierL1Dim1D (ν j) - ε) := by
  let L : ℕ := ⌈(k : ℝ) * (1 + ε)⌉₊ + 1
  obtain ⟨Csh, hCsh, hshell⟩ := abs_dyadicETPErrorSubset_le_shell_sum (k := k) hw_smooth hw_supp
    L (half_pos hε)
  have h1d : ∀ j : Fin k, ∃ Cj > (0 : ℝ), ∀ Q : ℝ, 1 ≤ Q →
      (∑ m ∈ freqBox 1 Q, ‖measureFourierCoeff (lift1D (ν j)) m‖) ≤
        Cj * Q ^ ((1 : ℝ) - (fourierL1Dim1D (ν j) - ε / 2)) := fun j ↦ by
    let _ : IsProbabilityMeasure (lift1D (ν j)) := isProbabilityMeasure_lift1D_aux (ν j)
    have hlt : fourierL1Dim1D (ν j) - ε / 2 < fourierLtDim 1 (lift1D (ν j)) := by
      rw [← fourierL1Dim_def, ← fourierL1Dim1D_def]; linarith
    obtain ⟨Cj, hCj, hbd⟩ := sum_freqBox_le_of_lt_fourierLtDim zero_le_one hlt
    exact ⟨Cj, hCj, fun Q hQ ↦ by simpa only [Real.rpow_one, Nat.cast_one] using hbd Q hQ⟩
  choose Cj hCj_pos hCj_bound using h1d
  have hκ_nn : ∀ j : Fin k, 0 ≤ fourierL1Dim1D (ν j) := fun j ↦ by
    let _ : IsProbabilityMeasure (lift1D (ν j)) := isProbabilityMeasure_lift1D_aux (ν j)
    rw [fourierL1Dim1D_def, fourierL1Dim_def]
    exact fourierLtDim_nonneg zero_le_one _ (by rw [lift1D_Icc_eq_one (hν j)]; exact zero_lt_one)
  let Cprod : ℝ := ∏ j : Fin k, Cj j
  have hCprod_pos : 0 < Cprod := Finset.prod_pos fun j _ ↦ hCj_pos j
  refine ⟨2 * Csh * Cprod, by positivity, fun N hN S hS y d hd ↦ ?_⟩
  have hd_pos : ∀ j, 0 < d j := fun j ↦ (hd j).1
  let B : ℕ → ℝ := fun u ↦ ∏ j : Fin k, ((2 : ℝ) ^ u / d j)
  have hQ_ge1 : ∀ u j, (1 : ℝ) ≤ (2 : ℝ) ^ u / d j := fun u j ↦ by
    rw [one_le_div (hd_pos j)]
    exact (hd j).2.trans (by linarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := u)])
  have hB_nn : ∀ u, 0 ≤ B u := fun u ↦
    Finset.prod_nonneg fun j _ ↦ le_trans zero_le_one (hQ_ge1 u j)
  have hB_ge : ∀ u j, (2 : ℝ) ^ u / d j ≤ B u := fun u j ↦ by
    dsimp only [B]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have h1 : 1 ≤ ∏ i ∈ Finset.univ.erase j, ((2 : ℝ) ^ u / d i) :=
      one_le_prod_of_one_le _ _ fun i _ ↦ hQ_ge1 u i
    exact le_mul_of_one_le_right (le_trans zero_le_one (hQ_ge1 u j)) h1
  let Dfac : ℝ := ∏ j : Fin k, (d j) ^ (-(1 - fourierL1Dim1D (ν j) + ε))
  have hDfac_nn : 0 ≤ Dfac := Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hd_pos j).le _
  have hterm_le : ∀ u : ℕ,
      ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ (ε / 2) *
        ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff (Measure.pi ν) ξ‖ ≤
      (Cprod * Dfac) * ((1 : ℝ) / 2) ^ u := by
    intro u
    have h2u_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ u := one_le_pow₀ one_le_two
    have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
    rw [sum_dualRectBox_pi_eq ν hd_pos (by positivity)]
    have hsum_le :
        (∏ j : Fin k, ∑ m ∈ freqBox 1 ((2 : ℝ) ^ u / d j),
          ‖measureFourierCoeff (lift1D (ν j)) m‖) ≤
        ∏ j : Fin k, Cj j * ((2 : ℝ) ^ u / d j) ^ ((1 : ℝ) - (fourierL1Dim1D (ν j) - ε / 2)) :=
      prod_le_prod_of_nonneg _ _ _ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        fun j _ ↦ hCj_bound j _ (hQ_ge1 u j)
    have hB_rpow : (B u) ^ (ε / 2) = ∏ j : Fin k, ((2 : ℝ) ^ u / d j) ^ (ε / 2) :=
      prod_rpow_eq_rpow_prod _ _ (fun j _ ↦ le_trans zero_le_one (hQ_ge1 u j)) (ε / 2)
    have hcombine :
        (B u) ^ (ε / 2) *
          (∏ j : Fin k, Cj j * ((2 : ℝ) ^ u / d j) ^ ((1 : ℝ) - (fourierL1Dim1D (ν j) - ε / 2))) =
        Cprod * ∏ j : Fin k, ((2 : ℝ) ^ u / d j) ^ (1 - fourierL1Dim1D (ν j) + ε) := by
      rw [hB_rpow, Finset.prod_mul_distrib, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one (hQ_ge1 u j))]
      congr 1; ring
    have hsplit_Q :
        (∏ j : Fin k, ((2 : ℝ) ^ u / d j) ^ (1 - fourierL1Dim1D (ν j) + ε)) ≤
        ((2 : ℝ) ^ u) ^ ((k : ℝ) * (1 + ε)) * Dfac := by
      have hfac : ∀ j : Fin k,
          ((2 : ℝ) ^ u / d j) ^ (1 - fourierL1Dim1D (ν j) + ε) ≤
            ((2 : ℝ) ^ u) ^ (1 + ε) * (d j) ^ (-(1 - fourierL1Dim1D (ν j) + ε)) := fun j ↦ by
        rw [div_eq_mul_inv, Real.mul_rpow h2u_pos.le (inv_nonneg.mpr (hd_pos j).le),
          Real.inv_rpow (hd_pos j).le, ← Real.rpow_neg (hd_pos j).le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hd_pos j).le _)
        exact Real.rpow_le_rpow_of_exponent_le h2u_ge1 (by linarith [hκ_nn j])
      calc ∏ j : Fin k, ((2 : ℝ) ^ u / d j) ^ (1 - fourierL1Dim1D (ν j) + ε)
          ≤ ∏ j : Fin k, (((2 : ℝ) ^ u) ^ (1 + ε) *
              (d j) ^ (-(1 - fourierL1Dim1D (ν j) + ε))) :=
            prod_le_prod_of_nonneg _ _ _
              (fun j _ ↦ Real.rpow_nonneg (le_trans zero_le_one (hQ_ge1 u j)) _)
              fun j _ ↦ hfac j
        _ = (∏ _j : Fin k, ((2 : ℝ) ^ u) ^ (1 + ε)) * Dfac := Finset.prod_mul_distrib
        _ = ((2 : ℝ) ^ u) ^ ((k : ℝ) * (1 + ε)) * Dfac := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
              ← Real.rpow_mul h2u_pos.le, mul_comm (1 + ε)]
    have h2u_decay : ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * ((2 : ℝ) ^ u) ^ ((k : ℝ) * (1 + ε)) ≤
        ((1 : ℝ) / 2) ^ u := by
      rw [← Real.rpow_add h2u_pos]
      have hexp : -(L : ℝ) + (k : ℝ) * (1 + ε) ≤ -1 := by
        have hceil : (k : ℝ) * (1 + ε) ≤ (⌈(k : ℝ) * (1 + ε)⌉₊ : ℝ) := Nat.le_ceil _
        have hL_cast : (L : ℝ) = (⌈(k : ℝ) * (1 + ε)⌉₊ : ℝ) + 1 := by simp [L]
        linarith
      calc ((2 : ℝ) ^ u) ^ (-(L : ℝ) + (k : ℝ) * (1 + ε))
          ≤ ((2 : ℝ) ^ u) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2u_ge1 hexp
        _ = ((1 : ℝ) / 2) ^ u := by
            rw [Real.rpow_neg_one, one_div, inv_pow]
    calc ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ (ε / 2) *
            ∏ j : Fin k, ∑ m ∈ freqBox 1 ((2 : ℝ) ^ u / d j),
              ‖measureFourierCoeff (lift1D (ν j)) m‖
        ≤ ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * ((B u) ^ (ε / 2) *
            ∏ j : Fin k,
              Cj j * ((2 : ℝ) ^ u / d j) ^ ((1 : ℝ) - (fourierL1Dim1D (ν j) - ε / 2))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg (hB_nn u) _))
            (Real.rpow_nonneg h2u_pos.le _)
      _ = ((2 : ℝ) ^ u) ^ (-(L : ℝ)) *
            (Cprod * ∏ j : Fin k, ((2 : ℝ) ^ u / d j) ^ (1 - fourierL1Dim1D (ν j) + ε)) := by
          rw [hcombine]
      _ ≤ ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (Cprod * (((2 : ℝ) ^ u) ^ ((k : ℝ) * (1 + ε)) * Dfac)) := by
          gcongr
      _ = (Cprod * Dfac) * (((2 : ℝ) ^ u) ^ (-(L : ℝ)) * ((2 : ℝ) ^ u) ^ ((k : ℝ) * (1 + ε))) := by
          ring
      _ ≤ (Cprod * Dfac) * ((1 : ℝ) / 2) ^ u := by gcongr
  have hsum_lhs : Summable (fun u : ℕ ↦ ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ (ε / 2) *
      ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff (Measure.pi ν) ξ‖) :=
    Summable.of_nonneg_of_le
      (fun u ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (hB_nn u) _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      hterm_le (summable_geometric_two.mul_left _)
  have htsum_le : (∑' u : ℕ, ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (B u) ^ (ε / 2) *
        ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff (Measure.pi ν) ξ‖) ≤
      2 * (Cprod * Dfac) := by
    calc _ ≤ ∑' u : ℕ, (Cprod * Dfac) * ((1 : ℝ) / 2) ^ u :=
          hsum_lhs.tsum_le_tsum hterm_le (summable_geometric_two.mul_left _)
      _ = (Cprod * Dfac) * 2 := by rw [tsum_mul_left, tsum_geometric_two]
      _ = 2 * (Cprod * Dfac) := by ring
  have hprod_d : (∏ j : Fin k, d j) * Dfac =
      ∏ j : Fin k, (d j) ^ (fourierL1Dim1D (ν j) - ε) := by
    dsimp only [Dfac]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    calc d j * (d j) ^ (-(1 - fourierL1Dim1D (ν j) + ε))
        = (d j) ^ (1 : ℝ) * (d j) ^ (-(1 - fourierL1Dim1D (ν j) + ε)) := by rw [Real.rpow_one]
      _ = (d j) ^ (fourierL1Dim1D (ν j) - ε) := by rw [← Real.rpow_add (hd_pos j)]; congr 1; ring
  have hN_pow : (N : ℝ) ^ k ≤ (N : ℝ) ^ ((k : ℝ) + ε) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith)
  have hbase := hshell (Measure.pi ν) (pi_compl_Icc_eq_zero ν hν) N hN S hS y d hd_pos
    B hB_nn hB_ge hsum_lhs
  calc |dyadicETPErrorSubset (Measure.pi ν) w y d S|
      ≤ Csh * (N : ℝ) ^ k * (∏ j, d j) * (2 * (Cprod * Dfac)) :=
        hbase.trans (mul_le_mul_of_nonneg_left htsum_le
          (mul_nonneg (mul_nonneg hCsh.le (by positivity))
            (Finset.prod_nonneg fun j _ ↦ (hd_pos j).le)))
    _ = 2 * Csh * Cprod * (N : ℝ) ^ k * ((∏ j, d j) * Dfac) := by ring
    _ = 2 * Csh * Cprod * (N : ℝ) ^ k * ∏ j : Fin k, (d j) ^ (fourierL1Dim1D (ν j) - ε) := by
        rw [hprod_d]
    _ ≤ 2 * Csh * Cprod * (N : ℝ) ^ ((k : ℝ) + ε) *
          ∏ j : Fin k, (d j) ^ (fourierL1Dim1D (ν j) - ε) := by
        have hprod_nn : 0 ≤ ∏ j : Fin k, (d j) ^ (fourierL1Dim1D (ν j) - ε) :=
          Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hd_pos j).le _
        gcongr

/-- **Theorem 3.1 (`\label{thm: ETP}` — Dyadic split ETP)**: for a product of probability
measures $\mu = \bigotimes_{j=1}^k \nu_j$ supported on $[0, 1]^k$ and any $\varepsilon > 0$,
there exists $C > 0$ such that for all $N \ge 1$ and $\mathbf{d} \in (0, 1/2]^k$,
$|\tilde{E}_N(\mu)| \le C N^{k + \varepsilon}
\prod_{j=1}^k d_j^{\dim_{\ell^1}(\nu_j) - \varepsilon}$. -/
theorem dyadic_split_ETP {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (y : Fin k → ℝ) (ν : Fin k → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (hν : ∀ j, ν j (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ d : Fin k → ℝ, (∀ j, 0 < d j ∧ d j ≤ 1 / 2) →
      |dyadicETPError (Measure.pi ν) w y d N| ≤
        C * (N : ℝ) ^ ((k : ℝ) + ε) * ∏ j : Fin k, (d j) ^ (fourierL1Dim1D (ν j) - ε) := by
  obtain ⟨C, hC, hbound⟩ := dyadic_split_ETP_subset hw_smooth hw_supp ν hν hε
  refine ⟨C, hC, fun N hN d hd ↦ ?_⟩
  rw [dyadicETPError_eq_subset]
  exact hbound N hN (Finset.Ico N (2 * N)) Finset.Subset.rfl y d hd

/-! ### Theorem 3.2: Dyadic general ETP -/

/-- **Theorem 3.2 (`\label{thm: ETP for general measure}`, subset form)**: for a Borel probability
measure $\mu$ supported on $[0, 1]^k$, $\tau \ge 0$, $c_1, C_2 > 0$, and $\varepsilon > 0$, there
exists $C = C(k, w, \mu, \tau, c_1, C_2, \varepsilon) > 0$ such that for all $N \ge 1$,
$S \subseteq [N, 2N)$, $\mathbf{y} \in \mathbb{R}^k$, $0 < d_0 \le 1/2$, and $\mathbf{d}$ with
$c_1 N^{-\tau} d_0 \le d_j \le C_2 N^\tau d_0$,
$|\sum_{n \in S} (\mu(A^*_n) - \lambda_k(A^*_n))| \le
C N^{k + (2k + \varepsilon)\tau + \varepsilon} d_0^{\dim_{\ell^1}(\mu) - \varepsilon}$. -/
theorem dyadic_general_ETP_subset {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) {τ c₁ C₂ : ℝ} (hτ : 0 ≤ τ)
    (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Ico N (2 * N) →
      ∀ y : Fin k → ℝ, ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ 1 / 2 → ∀ d : Fin k → ℝ,
        (∀ j, c₁ * (N : ℝ) ^ (-τ) * d₀ ≤ d j ∧ d j ≤ C₂ * (N : ℝ) ^ τ * d₀) →
        |dyadicETPErrorSubset μ w y d S| ≤
          C * (N : ℝ) ^ ((k : ℝ) + (2 * (k : ℝ) + ε) * τ + ε) * d₀ ^ (fourierL1Dim μ - ε) := by
  let L : ℕ := ⌈(k : ℝ) + ε⌉₊ + 1
  obtain ⟨Csh, hCsh, hshell⟩ := abs_dyadicETPErrorSubset_le_shell_sum (k := k) hw_smooth hw_supp
    L (half_pos hε)
  have hμ_Icc : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [(prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp hμ]; exact zero_lt_one
  have hκ_nn : 0 ≤ fourierL1Dim μ := by
    rw [fourierL1Dim_def]
    exact fourierLtDim_nonneg zero_le_one μ hμ_Icc
  have hlt : fourierL1Dim μ - ε / 2 < fourierLtDim 1 μ := by
    rw [← fourierL1Dim_def]; linarith
  obtain ⟨Cμ, hCμ, hμ_box⟩ := sum_freqBox_le_of_lt_fourierLtDim zero_le_one hlt
  let c₁' : ℝ := min c₁ 1
  have hc₁'_pos : 0 < c₁' := lt_min hc₁ zero_lt_one
  have hc₁'_le1 : c₁' ≤ 1 := min_le_right _ _
  have hc₁'_le : c₁' ≤ c₁ := min_le_left _ _
  let α : ℝ := (k : ℝ) - fourierL1Dim μ + ε
  refine ⟨2 * Csh * C₂ ^ k * Cμ * (c₁'⁻¹) ^ α, by positivity,
    fun N hN S hS y d₀ hd₀_pos hd₀_half d hd ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hd_pos : ∀ j, 0 < d j := fun j ↦ lt_of_lt_of_le (by positivity) (hd j).1
  let Q : ℕ → ℝ := fun u ↦ (2 : ℝ) ^ u * c₁'⁻¹ * (N : ℝ) ^ τ * d₀⁻¹
  have hQ_ge1 : ∀ u : ℕ, 1 ≤ Q u := fun u ↦ by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ u := one_le_pow₀ one_le_two
    have h2 : 1 ≤ c₁'⁻¹ := (one_le_inv₀ hc₁'_pos).mpr hc₁'_le1
    have h3 : 1 ≤ (N : ℝ) ^ τ := Real.one_le_rpow hN1 hτ
    have h4 : 1 ≤ d₀⁻¹ := (one_le_inv₀ hd₀_pos).mpr (by linarith)
    dsimp only [Q]
    have h12 : 1 ≤ (2 : ℝ) ^ u * c₁'⁻¹ := one_le_mul_of_one_le_of_one_le h1 h2
    have h123 : 1 ≤ (2 : ℝ) ^ u * c₁'⁻¹ * (N : ℝ) ^ τ := one_le_mul_of_one_le_of_one_le h12 h3
    exact one_le_mul_of_one_le_of_one_le h123 h4
  have hQ_nn : ∀ u : ℕ, 0 ≤ Q u := fun u ↦ le_trans zero_le_one (hQ_ge1 u)
  have hQ_ge_div : ∀ u j, (2 : ℝ) ^ u / d j ≤ Q u := fun u j ↦ by
    have hlo : c₁' * (N : ℝ) ^ (-τ) * d₀ ≤ d j :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁'_le (by positivity))
        hd₀_pos.le).trans (hd j).1
    have hinv_eq : (c₁' * (N : ℝ) ^ (-τ) * d₀)⁻¹ = c₁'⁻¹ * (N : ℝ) ^ τ * d₀⁻¹ := by
      rw [mul_inv, mul_inv, Real.rpow_neg hN_pos.le, inv_inv]
    calc (2 : ℝ) ^ u / d j
        = (2 : ℝ) ^ u * (d j)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 : ℝ) ^ u * (c₁' * (N : ℝ) ^ (-τ) * d₀)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hlo) (by positivity)
      _ = Q u := by rw [hinv_eq]; dsimp only [Q]; ring
  have hsub_box : ∀ u : ℕ, dualRectBox d ((2 : ℝ) ^ u) ⊆ freqBox k (Q u) := fun u ξ hξ ↦ by
    rw [mem_dualRectBox_iff] at hξ
    rw [mem_freqBox_iff]
    exact ⟨hQ_nn u, fun j ↦ (hξ.2 j).trans (hQ_ge_div u j)⟩
  let Rfac : ℝ := Cμ * (c₁'⁻¹) ^ α * (N : ℝ) ^ (τ * α) * d₀ ^ (-α)
  have hRfac_nn : 0 ≤ Rfac := by positivity
  have hterm_le : ∀ u : ℕ,
      ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (Q u) ^ (ε / 2) *
        ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖ ≤
      Rfac * ((1 : ℝ) / 2) ^ u := by
    intro u
    have h2u_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ u := one_le_pow₀ one_le_two
    have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
    have hQ_pos : 0 < Q u := lt_of_lt_of_le zero_lt_one (hQ_ge1 u)
    have hsum_le : ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖ ≤
        Cμ * (Q u) ^ ((k : ℝ) - (fourierL1Dim μ - ε / 2)) := by
      calc ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖
          ≤ ∑ ξ ∈ freqBox k (Q u), ‖measureFourierCoeff μ ξ‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (hsub_box u) fun _ _ _ ↦ norm_nonneg _
        _ ≤ Cμ * (Q u) ^ ((k : ℝ) - (fourierL1Dim μ - ε / 2)) := by
            simpa only [Real.rpow_one] using hμ_box (Q u) (hQ_ge1 u)
    have hQ_α : (Q u) ^ α =
        ((2 : ℝ) ^ u) ^ α * (c₁'⁻¹) ^ α * (N : ℝ) ^ (τ * α) * d₀ ^ (-α) := by
      dsimp only [Q]
      rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hd₀_pos.le),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow h2u_pos.le (inv_nonneg.mpr hc₁'_pos.le),
        ← Real.rpow_mul hN_pos.le, Real.inv_rpow hd₀_pos.le, ← Real.rpow_neg hd₀_pos.le]
    have h2u_decay : ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * ((2 : ℝ) ^ u) ^ α ≤ ((1 : ℝ) / 2) ^ u := by
      rw [← Real.rpow_add h2u_pos]
      have hexp : -(L : ℝ) + α ≤ -1 := by
        have hceil : (k : ℝ) + ε ≤ (⌈(k : ℝ) + ε⌉₊ : ℝ) := Nat.le_ceil _
        have hL_cast : (L : ℝ) = (⌈(k : ℝ) + ε⌉₊ : ℝ) + 1 := by simp [L]
        dsimp only [α]
        linarith
      calc ((2 : ℝ) ^ u) ^ (-(L : ℝ) + α)
          ≤ ((2 : ℝ) ^ u) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2u_ge1 hexp
        _ = ((1 : ℝ) / 2) ^ u := by rw [Real.rpow_neg_one, one_div, inv_pow]
    calc ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (Q u) ^ (ε / 2) *
            ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖
        ≤ ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (Q u) ^ (ε / 2) *
            (Cμ * (Q u) ^ ((k : ℝ) - (fourierL1Dim μ - ε / 2))) := by gcongr
      _ = ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * Cμ *
            ((Q u) ^ (ε / 2) * (Q u) ^ ((k : ℝ) - (fourierL1Dim μ - ε / 2))) := by ring
      _ = ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * Cμ * (Q u) ^ α := by
          rw [← Real.rpow_add hQ_pos]; congr 2; dsimp only [α]; ring
      _ = Rfac * (((2 : ℝ) ^ u) ^ (-(L : ℝ)) * ((2 : ℝ) ^ u) ^ α) := by
          rw [hQ_α]; dsimp only [Rfac]; ring
      _ ≤ Rfac * ((1 : ℝ) / 2) ^ u := by gcongr
  have hsum_lhs : Summable (fun u : ℕ ↦ ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (Q u) ^ (ε / 2) *
      ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖) :=
    Summable.of_nonneg_of_le
      (fun u ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (hQ_nn u) _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      hterm_le (summable_geometric_two.mul_left _)
  have htsum_le : (∑' u : ℕ, ((2 : ℝ) ^ u) ^ (-(L : ℝ)) * (Q u) ^ (ε / 2) *
        ∑ ξ ∈ dualRectBox d ((2 : ℝ) ^ u), ‖measureFourierCoeff μ ξ‖) ≤ 2 * Rfac := by
    calc _ ≤ ∑' u : ℕ, Rfac * ((1 : ℝ) / 2) ^ u :=
          hsum_lhs.tsum_le_tsum hterm_le (summable_geometric_two.mul_left _)
      _ = 2 * Rfac := by rw [tsum_mul_left, tsum_geometric_two]; ring
  have hprod_d : (∏ j : Fin k, d j) ≤ C₂ ^ k * (N : ℝ) ^ ((k : ℝ) * τ) * d₀ ^ (k : ℝ) := by
    calc ∏ j : Fin k, d j
        ≤ ∏ _j : Fin k, (C₂ * (N : ℝ) ^ τ * d₀) :=
          prod_le_prod_of_nonneg _ _ _ (fun j _ ↦ (hd_pos j).le) fun j _ ↦ (hd j).2
      _ = (C₂ * (N : ℝ) ^ τ * d₀) ^ k := by simp
      _ = C₂ ^ k * ((N : ℝ) ^ τ) ^ k * d₀ ^ k := by rw [mul_pow, mul_pow]
      _ = C₂ ^ k * (N : ℝ) ^ ((k : ℝ) * τ) * d₀ ^ (k : ℝ) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ τ), ← Real.rpow_mul hN_pos.le,
            mul_comm τ (k : ℝ), Real.rpow_natCast]
  have hN_pow : (N : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (τ * α) ≤
      (N : ℝ) ^ ((k : ℝ) + (2 * (k : ℝ) + ε) * τ + ε) := by
    rw [← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    dsimp only [α]
    nlinarith
  have hd₀_pow : d₀ ^ (k : ℝ) * d₀ ^ (-α) = d₀ ^ (fourierL1Dim μ - ε) := by
    rw [← Real.rpow_add hd₀_pos]; congr 1; dsimp only [α]; ring
  have hbase := hshell μ hμ N hN S hS y d hd_pos Q hQ_nn hQ_ge_div hsum_lhs
  calc |dyadicETPErrorSubset μ w y d S|
      ≤ Csh * (N : ℝ) ^ k * (∏ j, d j) * (2 * Rfac) :=
        hbase.trans (mul_le_mul_of_nonneg_left htsum_le
          (mul_nonneg (mul_nonneg hCsh.le (by positivity))
            (Finset.prod_nonneg fun j _ ↦ (hd_pos j).le)))
    _ ≤ Csh * (N : ℝ) ^ k * (C₂ ^ k * (N : ℝ) ^ ((k : ℝ) * τ) * d₀ ^ (k : ℝ)) * (2 * Rfac) := by
        gcongr
    _ = (2 * Csh * C₂ ^ k * Cμ * (c₁'⁻¹) ^ α) *
          ((N : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) * τ) * (N : ℝ) ^ (τ * α)) *
          (d₀ ^ (k : ℝ) * d₀ ^ (-α)) := by dsimp only [Rfac]; ring
    _ ≤ (2 * Csh * C₂ ^ k * Cμ * (c₁'⁻¹) ^ α) *
          (N : ℝ) ^ ((k : ℝ) + (2 * (k : ℝ) + ε) * τ + ε) *
          d₀ ^ (fourierL1Dim μ - ε) := by
        rw [hd₀_pow]
        gcongr

/-- **Theorem 3.2 (`\label{thm: ETP for general measure}` — Dyadic general ETP)**: for a Borel
probability measure $\mu$ supported on $[0, 1]^k$, $\tau \ge 0$, $c_1, C_2 > 0$, and
$\varepsilon > 0$, there exists $C > 0$ such that for all $N \ge 1$, $0 < d_0 \le 1/2$, and
$\mathbf{d}$ with $c_1 N^{-\tau} d_0 \le d_j \le C_2 N^\tau d_0$,
$|\tilde{E}_N(\mu)| \le C N^{k + (2k + \varepsilon)\tau + \varepsilon}
d_0^{\dim_{\ell^1}(\mu) - \varepsilon}$. -/
theorem dyadic_general_ETP {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (y : Fin k → ℝ) (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    {τ c₁ C₂ : ℝ} (hτ : 0 ≤ τ) (hc₁ : 0 < c₁) (hC₂ : 0 < C₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ 1 / 2 → ∀ d : Fin k → ℝ,
      (∀ j, c₁ * (N : ℝ) ^ (-τ) * d₀ ≤ d j ∧ d j ≤ C₂ * (N : ℝ) ^ τ * d₀) →
      |dyadicETPError μ w y d N| ≤
        C * (N : ℝ) ^ ((k : ℝ) + (2 * (k : ℝ) + ε) * τ + ε) * d₀ ^ (fourierL1Dim μ - ε) := by
  obtain ⟨C, hC, hbound⟩ := dyadic_general_ETP_subset hw_smooth hw_supp μ hμ hτ hc₁ hC₂ hε
  refine ⟨C, hC, fun N hN d₀ hd₀_pos hd₀_half d hd ↦ ?_⟩
  rw [dyadicETPError_eq_subset]
  exact hbound N hN (Finset.Ico N (2 * N)) Finset.Subset.rfl y d₀ hd₀_pos hd₀_half d hd

/-- Equal-side-length specialization of `dyadic_general_ETP_subset` ($\tau = 0$, $d_j = d_0$). -/
theorem dyadic_general_ETP_cube_subset {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Ico N (2 * N) →
      ∀ y : Fin k → ℝ, ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ 1 / 2 →
        |dyadicETPErrorSubset μ w y (fun _ ↦ d₀) S| ≤
          C * (N : ℝ) ^ ((k : ℝ) + ε) * d₀ ^ (fourierL1Dim μ - ε) := by
  obtain ⟨C, hC, hbound⟩ := dyadic_general_ETP_subset hw_smooth hw_supp μ hμ
    (τ := 0) (c₁ := 1) (C₂ := 1) le_rfl zero_lt_one zero_lt_one hε
  refine ⟨C, hC, fun N hN S hS y d₀ hd₀_pos hd₀_half ↦ ?_⟩
  have h := hbound N hN S hS y d₀ hd₀_pos hd₀_half (fun _ ↦ d₀) (fun _ ↦ by simp)
  simpa using h

/-- Equal-side-length specialization of `dyadic_general_ETP` ($\tau = 0$, $d_j = d_0$). -/
theorem dyadic_general_ETP_cube {k : ℕ} {w : ℝ → ℝ} (hw_smooth : ContDiff ℝ ∞ w)
    (hw_supp : HasCompactSupport w) (y : Fin k → ℝ) (μ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ d₀ : ℝ, 0 < d₀ → d₀ ≤ 1 / 2 →
      |dyadicETPError μ w y (fun _ ↦ d₀) N| ≤
        C * (N : ℝ) ^ ((k : ℝ) + ε) * d₀ ^ (fourierL1Dim μ - ε) := by
  obtain ⟨C, hC, hbound⟩ := dyadic_general_ETP_cube_subset hw_smooth hw_supp μ hμ hε
  refine ⟨C, hC, fun N hN d₀ hd₀_pos hd₀_half ↦ ?_⟩
  rw [dyadicETPError_eq_subset]
  exact hbound N hN (Finset.Ico N (2 * N)) Finset.Subset.rfl y d₀ hd₀_pos hd₀_half

/-! ### Summation bridges to `SatisfiesETP` -/

/-- A uniformly bounded discrepancy $|E_N(\mu) - E_N(\lambda)| \le B$ immediately implies
`SatisfiesETP μ f`. -/
theorem satisfiesETP_of_bounded_error {k : ℕ} {μ : Measure (Fin k → ℝ)}
    {f : ℕ → (Fin k → ℝ) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ N : ℕ, |momentEN μ f N - momentEN (unitCubeLebesgue k) f N| ≤ B) :
    SatisfiesETP μ f := by
  rw [satisfiesETP_def]
  exact ⟨fun N ↦ momentEN μ f N - momentEN (unitCubeLebesgue k) f N, B, hB, hbound,
    fun ε hε ↦ Eventually.of_forall fun N ↦ by simp only [sub_self, abs_zero]; positivity⟩

private lemma pairwiseDisjoint_dyadicBlocks :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (fun m ↦ Finset.Ico (2 ^ m) (2 * 2 ^ m)) := by
  intro m₁ _ m₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro n h1 h2
  rw [Finset.mem_Ico] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 * 2 ^ m₁ ≤ 2 ^ m₂ := by
      calc 2 * 2 ^ m₁ = 2 ^ (m₁ + 1) := by ring
        _ ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by omega) hlt
    omega
  · have hpow : 2 * 2 ^ m₂ ≤ 2 ^ m₁ := by
      calc 2 * 2 ^ m₂ = 2 ^ (m₂ + 1) := by ring
        _ ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by omega) hgt
    omega

private lemma Icc_one_eq_biUnion_dyadic (N K : ℕ) (hNK : N < 2 ^ K) :
    Finset.Icc 1 N =
      (Finset.range K).biUnion fun m ↦ (Finset.Ico (2 ^ m) (2 * 2 ^ m)).filter (· ≤ N) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
    Finset.mem_Ico]
  constructor
  · rintro ⟨hn1, hnN⟩
    let m := Nat.log 2 n
    have hlo : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hhi : n < 2 * 2 ^ m := by
      have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      simpa [m, pow_succ, mul_comm] using h
    have hmK : m < K := by
      by_contra hge
      push Not at hge
      have hpow : 2 ^ K ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hge
      omega
    exact ⟨m, hmK, ⟨hlo, hhi⟩, hnN⟩
  · rintro ⟨m, _, ⟨hlo, _⟩, hnN⟩
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

private lemma Icc_one_pow_sub_one_eq_biUnion (K : ℕ) :
    Finset.Icc 1 (2 ^ K - 1) =
      (Finset.range K).biUnion fun m ↦ Finset.Ico (2 ^ m) (2 * 2 ^ m) := by
  have hlt : 2 ^ K - 1 < 2 ^ K := by have := Nat.one_le_two_pow (n := K); omega
  rw [Icc_one_eq_biUnion_dyadic (2 ^ K - 1) K hlt]
  refine Finset.biUnion_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [Finset.filter_eq_self]
  intro n hn
  rw [Finset.mem_Ico] at hn
  have hpow : 2 * 2 ^ m ≤ 2 ^ K := by
    calc 2 * 2 ^ m = 2 ^ (m + 1) := by ring
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hm
  omega

/-- Dyadic-block summation bound: if every subset of each dyadic block $[2^m, 2^{m+1})$ has
expectation discrepancy bounded by $a_m$ with $\sum_{m=0}^\infty a_m < \infty$, then
$|E_N(\mu) - E_N(\lambda)| \le \sum_{m=0}^\infty a_m$ for all $N \in \mathbb{N}$. -/
theorem abs_momentEN_sub_lebesgue_le_of_dyadic {k : ℕ} {μ : Measure (Fin k → ℝ)}
    {f : ℕ → (Fin k → ℝ) → ℝ} {a : ℕ → ℝ} (ha_nn : ∀ m, 0 ≤ a m) (ha_sum : Summable a)
    (hblock : ∀ m : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Ico (2 ^ m) (2 * 2 ^ m) →
      |∑ n ∈ S, (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))| ≤ a m)
    (N : ℕ) :
    |momentEN μ f N - momentEN (unitCubeLebesgue k) f N| ≤ ∑' m : ℕ, a m := by
  let K : ℕ := N + 1
  have hNK : N < 2 ^ K := lt_trans (Nat.lt_succ_self N) (Nat.lt_two_pow_self (n := K))
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun m ↦ (Finset.Ico (2 ^ m) (2 * 2 ^ m)).filter (· ≤ N)) := by
    intro m₁ _ m₂ _ hne
    exact (pairwiseDisjoint_dyadicBlocks (Set.mem_univ m₁) (Set.mem_univ m₂) hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdiff : momentEN μ f N - momentEN (unitCubeLebesgue k) f N =
      ∑ n ∈ Finset.Icc 1 N, (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n)) := by
    rw [momentEN_def, momentEN_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [cubeIntegral_unitCubeLebesgue]
  rw [hdiff, Icc_one_eq_biUnion_dyadic N K hNK, Finset.sum_biUnion hdisj]
  calc |∑ m ∈ Finset.range K,
          ∑ n ∈ (Finset.Ico (2 ^ m) (2 * 2 ^ m)).filter (· ≤ N),
            (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))|
      ≤ ∑ m ∈ Finset.range K,
          |∑ n ∈ (Finset.Ico (2 ^ m) (2 * 2 ^ m)).filter (· ≤ N),
            (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range K, a m :=
        Finset.sum_le_sum fun m _ ↦ hblock m _ (Finset.filter_subset _ _)
    _ ≤ ∑' m : ℕ, a m := ha_sum.sum_le_tsum (Finset.range K) fun m _ ↦ ha_nn m

/-- **Summable dyadic-error criterion for `SatisfiesETP`**: if a summable nonnegative sequence
$(a_m)$ bounds the expectation discrepancy on every subset of every dyadic block
$[2^m, 2^{m+1})$ for $m \ge m_0$, then `SatisfiesETP μ f` holds. -/
theorem satisfiesETP_of_summable_dyadic_error {k : ℕ} {μ : Measure (Fin k → ℝ)}
    {f : ℕ → (Fin k → ℝ) → ℝ} {a : ℕ → ℝ} (ha_nn : ∀ m, 0 ≤ a m) (ha_sum : Summable a)
    {m₀ : ℕ} (hblock : ∀ m ≥ m₀, ∀ S : Finset ℕ, S ⊆ Finset.Ico (2 ^ m) (2 * 2 ^ m) →
      |∑ n ∈ S, (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))| ≤ a m) :
    SatisfiesETP μ f := by
  let a' : ℕ → ℝ := fun m ↦
    if m₀ ≤ m then a m
    else ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
      |cubeIntegral μ (f n) - lebesgueCubeIntegral (f n)|
  have ha'_nn : ∀ m, 0 ≤ a' m := fun m ↦ by
    dsimp only [a']; split_ifs
    · exact ha_nn m
    · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have ha'_sum : Summable a' := by
    refine ha_sum.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_lt_nat m₀).subset fun m hm ↦ ?_
    change m < m₀
    by_contra hge
    exact hm (by simp [a', not_lt.mp hge])
  have hblock' : ∀ m : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Ico (2 ^ m) (2 * 2 ^ m) →
      |∑ n ∈ S, (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))| ≤ a' m := by
    intro m S hS
    dsimp only [a']
    split_ifs with hm
    · exact hblock m hm S hS
    · calc |∑ n ∈ S, (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))|
          ≤ ∑ n ∈ S, |cubeIntegral μ (f n) - lebesgueCubeIntegral (f n)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
              |cubeIntegral μ (f n) - lebesgueCubeIntegral (f n)| :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ abs_nonneg _
  exact satisfiesETP_of_bounded_error (tsum_nonneg ha'_nn)
    (abs_momentEN_sub_lebesgue_le_of_dyadic ha'_nn ha'_sum hblock')

/-- **Little-$o$ dyadic-error criterion for `SatisfiesETP`**: if $f_n \ge 0$, every subset of
$[2^m, 2^{m+1})$ ($m \ge m_0$) has discrepancy at most $a_m \ge 0$, and $a_m$ is both
$o(\sum_{n \in [2^m, 2^{m+1})} \lambda_k(f_n))$ and $o(E_{2^m}(\lambda_k))$ as $m \to \infty$,
then `SatisfiesETP μ f` holds. -/
theorem satisfiesETP_of_dyadic_o {k : ℕ} {μ : Measure (Fin k → ℝ)}
    {f : ℕ → (Fin k → ℝ) → ℝ} (hf_nonneg : ∀ n x, 0 ≤ f n x)
    {a : ℕ → ℝ} (ha_nn : ∀ m, 0 ≤ a m) {m₀ : ℕ}
    (hblock : ∀ m ≥ m₀, ∀ S : Finset ℕ, S ⊆ Finset.Ico (2 ^ m) (2 * 2 ^ m) →
      |∑ n ∈ S, (cubeIntegral μ (f n) - lebesgueCubeIntegral (f n))| ≤ a m)
    (ho_block : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop,
      a m ≤ ε * ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), lebesgueCubeIntegral (f n))
    (ho_prefix : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop,
      a m ≤ ε * momentEN (unitCubeLebesgue k) f (2 ^ m)) :
    SatisfiesETP μ f := by
  have hlam_nn : ∀ n : ℕ, 0 ≤ lebesgueCubeIntegral (f n) := fun n ↦ by
    rw [lebesgueCubeIntegral_def]
    exact setIntegral_nonneg isClosed_Icc.measurableSet fun x _ ↦ hf_nonneg n x
  by_cases hbdd : ∃ M : ℝ, ∀ N : ℕ, momentEN (unitCubeLebesgue k) f N ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    let b : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), lebesgueCubeIntegral (f n)
    have hb_sum : Summable b := by
      refine summable_of_sum_range_le (c := M) (fun m ↦ Finset.sum_nonneg fun n _ ↦ hlam_nn n)
        fun K ↦ ?_
      have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
          (fun m ↦ Finset.Ico (2 ^ m) (2 * 2 ^ m)) := fun m₁ _ m₂ _ hne ↦
        pairwiseDisjoint_dyadicBlocks (Set.mem_univ m₁) (Set.mem_univ m₂) hne
      calc ∑ m ∈ Finset.range K, b m
          = ∑ n ∈ Finset.Icc 1 (2 ^ K - 1), lebesgueCubeIntegral (f n) := by
            rw [Icc_one_pow_sub_one_eq_biUnion K, Finset.sum_biUnion hdisj]
        _ = momentEN (unitCubeLebesgue k) f (2 ^ K - 1) := by
            rw [momentEN_def]
            exact Finset.sum_congr rfl fun n _ ↦ (cubeIntegral_unitCubeLebesgue (f n)).symm
        _ ≤ M := hM (2 ^ K - 1)
    obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (ho_block 1 one_pos)
    let a₁ : ℕ → ℝ := fun m ↦ if m₁ ≤ m then a m else 0
    have ha₁_sum : Summable a₁ := Summable.of_nonneg_of_le
      (fun m ↦ by
        dsimp only [a₁]
        split_ifs
        · exact ha_nn m
        · exact le_rfl)
      (fun m ↦ by
        dsimp only [a₁]; split_ifs with hm
        · simpa only [one_mul] using hm₁ m hm
        · exact Finset.sum_nonneg fun n _ ↦ hlam_nn n) hb_sum
    have ha_sum : Summable a := by
      refine ha₁_sum.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_lt_nat m₁).subset fun m hm ↦ ?_
      change m < m₁
      by_contra hge
      exact hm (by simp [a₁, not_lt.mp hge])
    exact satisfiesETP_of_summable_dyadic_error ha_nn ha_sum hblock
  · push Not at hbdd
    have htend : Filter.Tendsto (momentEN (unitCubeLebesgue k) f) atTop atTop :=
      (momentEN_mono (unitCubeLebesgue k) hf_nonneg).tendsto_atTop_atTop fun M ↦
        let ⟨n, hn⟩ := hbdd M; ⟨n, hn.le⟩
    rw [satisfiesETP_def]
    refine ⟨fun _ ↦ 0, 0, le_rfl, fun _ ↦ by simp, fun ε hε ↦ ?_⟩
    obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp
      ((ho_block (ε / 3) (by positivity)).and (ho_prefix (ε / 3) (by positivity)))
    let m₂ : ℕ := max m₀ m₁
    let C₀ : ℝ := ∑ n ∈ Finset.Icc 1 (2 ^ m₂ - 1),
      |cubeIntegral μ (f n) - lebesgueCubeIntegral (f n)|
    have hE_big := htend.eventually (Filter.eventually_ge_atTop (3 * C₀ / ε))
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hE_big
    refine Filter.eventually_atTop.mpr ⟨max N₁ (2 ^ m₂), fun N hN ↦ ?_⟩
    have hN_ge1 : N₁ ≤ N := (le_max_left _ _).trans hN
    have hN_pow : 2 ^ m₂ ≤ N := (le_max_right _ _).trans hN
    have hN_pos : 1 ≤ N := (Nat.one_le_two_pow (n := m₂)).trans hN_pow
    let M : ℕ := Nat.log 2 N
    have hM_ge : m₂ ≤ M := Nat.le_log_of_pow_le (by omega) hN_pow
    have h2M_le : 2 ^ M ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hN_lt : N < 2 * 2 ^ M := by
      have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) N
      simpa [M, pow_succ, mul_comm] using h
    have hElam_nn : 0 ≤ momentEN (unitCubeLebesgue k) f N :=
      momentEN_nonneg (unitCubeLebesgue k) hf_nonneg N
    rw [sub_zero, abs_of_nonneg hElam_nn]
    let d_fn : ℕ → ℝ := fun n ↦ cubeIntegral μ (f n) - lebesgueCubeIntegral (f n)
    have hdiff : momentEN μ f N - momentEN (unitCubeLebesgue k) f N =
        ∑ n ∈ Finset.Icc 1 N, d_fn n := by
      rw [momentEN_def, momentEN_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [cubeIntegral_unitCubeLebesgue]
    let B₁ : Finset ℕ := Finset.Icc 1 (2 ^ m₂ - 1)
    let B₂ : Finset ℕ := (Finset.Ico m₂ M).biUnion fun m ↦ Finset.Ico (2 ^ m) (2 * 2 ^ m)
    let B₃ : Finset ℕ := Finset.Icc (2 ^ M) N
    have hdisj_B₂ : Set.PairwiseDisjoint (Finset.Ico m₂ M : Set ℕ)
        (fun m ↦ Finset.Ico (2 ^ m) (2 * 2 ^ m)) := fun a _ b _ hne ↦
      pairwiseDisjoint_dyadicBlocks (Set.mem_univ a) (Set.mem_univ b) hne
    have hmem_B₂ : ∀ n, n ∈ B₂ ↔ 2 ^ m₂ ≤ n ∧ n < 2 ^ M := fun n ↦ by
      simp only [B₂, Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨m, ⟨hm1, hm2⟩, ⟨hn1, hn2⟩⟩
        have hlo : 2 ^ m₂ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm1
        have hhi : 2 * 2 ^ m ≤ 2 ^ M := by
          calc 2 * 2 ^ m = 2 ^ (m + 1) := by ring
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hm2
        omega
      · rintro ⟨hlo, hhi⟩
        have hn_pos : 1 ≤ n := (Nat.one_le_two_pow (n := m₂)).trans hlo
        let m := Nat.log 2 n
        have hm_lo : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
        have hm_hi : n < 2 * 2 ^ m := by
          have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
          simpa [m, pow_succ, mul_comm] using h
        have hm1 : m₂ ≤ m := Nat.le_log_of_pow_le (by omega) hlo
        have hm2 : m < M := by
          by_contra hge; push Not at hge
          have := Nat.pow_le_pow_right (by omega : 0 < 2) hge
          omega
        exact ⟨m, ⟨hm1, hm2⟩, ⟨hm_lo, hm_hi⟩⟩
    have hpart : Finset.Icc 1 N = B₁ ∪ B₂ ∪ B₃ := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union, B₁, B₃, hmem_B₂]
      have h1 : 1 ≤ 2 ^ m₂ := Nat.one_le_two_pow
      have h2 : 2 ^ m₂ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM_ge
      omega
    have hdisj12 : Disjoint B₁ B₂ := by
      rw [Finset.disjoint_left]; intro n h1 h2
      rw [Finset.mem_Icc] at h1; rw [hmem_B₂] at h2; omega
    have hdisj123 : Disjoint (B₁ ∪ B₂) B₃ := by
      rw [Finset.disjoint_left]; intro n h1 h2
      rw [Finset.mem_union, Finset.mem_Icc, hmem_B₂] at h1
      rw [Finset.mem_Icc] at h2
      have : 2 ^ m₂ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM_ge
      omega
    have hB₁_le : |∑ n ∈ B₁, d_fn n| ≤ (ε / 3) * momentEN (unitCubeLebesgue k) f N := by
      have h1 : |∑ n ∈ B₁, d_fn n| ≤ C₀ := Finset.abs_sum_le_sum_abs _ _
      have h2 : 3 * C₀ / ε ≤ momentEN (unitCubeLebesgue k) f N := hN₁ N hN_ge1
      have h3 : 3 * C₀ ≤ ε * momentEN (unitCubeLebesgue k) f N := by
        have := (div_le_iff₀ hε).mp h2
        linarith
      linarith
    have hB₂_le : |∑ n ∈ B₂, d_fn n| ≤ (ε / 3) * momentEN (unitCubeLebesgue k) f N := by
      rw [show B₂ = (Finset.Ico m₂ M).biUnion fun m ↦ Finset.Ico (2 ^ m) (2 * 2 ^ m) from rfl,
        Finset.sum_biUnion hdisj_B₂]
      calc |∑ m ∈ Finset.Ico m₂ M, ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), d_fn n|
          ≤ ∑ m ∈ Finset.Ico m₂ M, |∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), d_fn n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Ico m₂ M, a m := Finset.sum_le_sum fun m hm ↦
            hblock m ((le_max_left m₀ m₁).trans (Finset.mem_Ico.mp hm).1) _ Finset.Subset.rfl
        _ ≤ ∑ m ∈ Finset.Ico m₂ M,
              (ε / 3) * ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), lebesgueCubeIntegral (f n) :=
            Finset.sum_le_sum fun m hm ↦
              (hm₁ m ((le_max_right m₀ m₁).trans (Finset.mem_Ico.mp hm).1)).1
        _ = (ε / 3) * ∑ n ∈ B₂, lebesgueCubeIntegral (f n) := by
            rw [← Finset.mul_sum, Finset.sum_biUnion hdisj_B₂]
        _ ≤ (ε / 3) * momentEN (unitCubeLebesgue k) f N := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [momentEN_def]
            have hcongr : ∑ n ∈ Finset.Icc 1 N, cubeIntegral (unitCubeLebesgue k) (f n) =
                ∑ n ∈ Finset.Icc 1 N, lebesgueCubeIntegral (f n) :=
              Finset.sum_congr rfl fun n _ ↦ cubeIntegral_unitCubeLebesgue (f n)
            rw [hcongr]
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_) (fun n _ _ ↦ hlam_nn n)
            rw [hmem_B₂] at hn
            have h1 : 1 ≤ 2 ^ m₂ := Nat.one_le_two_pow
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hB₃_le : |∑ n ∈ B₃, d_fn n| ≤ (ε / 3) * momentEN (unitCubeLebesgue k) f N := by
      have hB₃_sub : B₃ ⊆ Finset.Ico (2 ^ M) (2 * 2 ^ M) := fun n hn ↦ by
        rw [Finset.mem_Icc] at hn; exact Finset.mem_Ico.mpr ⟨hn.1, by omega⟩
      have h1 : |∑ n ∈ B₃, d_fn n| ≤ a M :=
        hblock M ((le_max_left m₀ m₁).trans hM_ge) B₃ hB₃_sub
      have h2 : a M ≤ (ε / 3) * momentEN (unitCubeLebesgue k) f (2 ^ M) :=
        (hm₁ M ((le_max_right m₀ m₁).trans hM_ge)).2
      have h3 : momentEN (unitCubeLebesgue k) f (2 ^ M) ≤ momentEN (unitCubeLebesgue k) f N :=
        momentEN_mono (unitCubeLebesgue k) hf_nonneg h2M_le
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
    rw [hdiff, hpart, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
    have htri1 := abs_add_le ((∑ n ∈ B₁, d_fn n) + ∑ n ∈ B₂, d_fn n) (∑ n ∈ B₃, d_fn n)
    have htri2 := abs_add_le (∑ n ∈ B₁, d_fn n) (∑ n ∈ B₂, d_fn n)
    linarith

end Papers.arxiv_2412_12070
