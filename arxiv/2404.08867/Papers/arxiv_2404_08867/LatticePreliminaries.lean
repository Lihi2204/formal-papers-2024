module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huicong Zhong, Xiaobing Feng, "An efficient
   implementation algorithm for quasi-Monte Carlo approximations of high-dimensional integrals",
   arXiv:2404.08867, https://arxiv.org/abs/2404.08867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08867.CoordinateTransform
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.IntegrationLattice
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ShiftedLatticeSobolev
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.ShiftedLatticeError
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.SobolevQuadratureError
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.KorobovCBC
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Data.Int.GCD

/-!
# Quasi-Monte Carlo Lattice Preliminaries, Worst-Case Errors, and Examples

This module formalizes Sections 1 and 2 (including Examples 1–3 and Figures 1–2) of Huicong Zhong
and Xiaobing Feng, *An efficient implementation algorithm for quasi-Monte Carlo approximations of
high-dimensional integrals* (`arXiv:2404.08867v1`, `paper3_v5b.tex`),
under standard Lean axioms.

## Source correspondence

- Section 1 and Section 2.1:
  `latticeRule`, `origin_mem_latticeUnitPoints`, `rankOnePoint_eq_rankOneNode`,
  `rankOnePoint_injective_of_coprime`, `card_latticeUnitPoints_rankOneSubgroup`, and
  `rankOneRule_eq_latticeRule`.
- Fourier series and dual-lattice error (Eq. (2.2), Theorem 2.2, Theorem 2.3):
  `HasAbsConvFourierSeries`, `hasAbsConvFourierSeries_of_coeff`, `latticeRule_fourier_error`,
  `rankOneRule_fourier_error`, and `rankOneRule_fourier_error_real`.
- Korobov class `E_α(c)` and quality criterion `P_{α, n, d}(z)`:
  `InKorobovClass`, `korobovClass_error_le`, `exists_korobovClass_attains_bound`,
  `korobovQualityP_eq_prod`, `korobovQualityP_even_eq_bernoulli`, and the odd-`α` Bernoulli erratum
  counterexample `counterexample_korobovQualityP_odd_alpha`.
- General normed-space and RKHS worst-case error, random shifts, Remark 2.1, and Theorem 2.4
  (Eq. (2.12)): `normedWorstCaseError`, `normedSpace_abs_error_le`, `shiftedQmcRule`,
  `normedSpace_shifted_abs_error_le`, `normedShiftAvgWorstCaseErrorSq`,
  `normedShiftAvgWorstCaseError`, `normedSpace_rms_shifted_error_le`,
  `exists_good_shift_normedSpace`, `normedWorstCaseError_eq_rkhs`,
  `normedShiftAvgWorstCaseError_eq_rkhs`, `rkhs_abs_error_le`, `rkhs_shifted_abs_error_le`,
  `rkhs_rms_shifted_error_le`, `exists_good_shift`, `exists_good_shift_weightedAnchored`,
  `exists_good_shift_weightedUnanchored`, `anchoredSobolevInner_eq_and_props`,
  `unanchoredSobolevInner_eq_and_props`, `rankOneRule_error_le_anchoredSobolev`,
  `rankOneRule_error_le_unanchoredSobolev`, `dks13_shiftAvg_wce_rankOne_anchored`,
  `dks13_shiftAvg_wce_rankOne_unanchored`, `dks13_shiftAvg_wce_rankOne_productWeights`, and the
  non-product-weight counterexample `counterexample_eq212_non_product_weights`.
- Section 2.2:
  Fibonacci lattice (`fibonacciGenVec`, `fibonacciLattice_coprime`,
  `fibonacciLattice_card_and_inj`), Korobov lattice (`isCoprimeGenerator_korobovModVec`,
  `korobovLattice_card_and_inj`, `card_korobovParamChoices_le`, `korobov_search_eval_count_le`),
  CBC search space and greedy construction (`cbcSearchSet`, `card_cbcSearchSet`,
  `card_cbcSearchSet_eq_sub_one_iff`, `counterexample_cbc_search_space_card`, `greedyCbcVec`,
  `cbcSobolevAnchoredVec`, `cbcSobolevUnanchoredVec`, `cbcKorobovRule_bounds`), and Figures 1–2
  (`fig1_lattice_properties`, `fig2_lattice_properties`).

## Formalization Notes

1. In Eq. (2.8), the second equality expresses the non-constant Fourier mode sums using
   `((-1)^{α/2 + 1} (2π)^α / α!) B_α({k z_j / n})`. This formula holds for even integers
   `α = 2m` (`m ≥ 1`), whereas for odd integers `α > 1` (witnessed by `d = 1, n = 2, z = ![1],
   α = 3`), `B_3(1 / 2) = 0` forces every Bernoulli summand on the right-hand side to vanish,
   yielding `ζ(3)` regardless of the sign/prefactor, while the true value is `(1 / 4) * ζ(3) ≠
   ζ(3)` (`counterexample_korobovQualityP_odd_alpha`).
2. In Theorem 2.4, the second equality states the closed product form
   `-∏ (1 + γ_j β) + n⁻¹ ∑_k ∏ (1 + γ_j (B_2({k z_j / n}) + β))` without stating the
   product-weight hypothesis `γ_ν = ∏_{j ∈ ν} γ_j`. For non-product subset weights (for example
   `d = 2, n = 2, z = ![1, 1]` with `γ ∅ = γ {0} = γ {1} = 1` and `γ {0, 1} = 1 / 2`), the
   exact shift-averaged squared worst-case error equals `53 / 576` (unanchored) and `61 / 576`
   (anchored at `c = 0`), whereas the second line of Eq. (2.12) using `γ_j = γ {j} = 1`
   evaluates to `29 / 288` and `37 / 288`, respectively
   (`counterexample_eq212_non_product_weights`).
3. In Example 3 (and the following paragraph), the search space
   `ℕ_n = {z ∈ ℤ : 1 ≤ z ≤ n - 1 ∧ gcd(z, n) = 1}` has cardinality `φ(n)`, which equals `n - 1`
   (for `n ≥ 2`) if and only if `n` is prime (`card_cbcSearchSet_eq_sub_one_iff`). For composite
   `n ≥ 4` (including `n = 81` in Figures 1–2, where `φ(81) = 54 < 80`, and `n = 4`, where
   `φ(4) = 2 < 3`), the search space cardinality is strictly smaller than `n - 1`
   (`counterexample_cbc_search_space_card`).
-/

public section

open scoped BigOperators InnerProductSpace
open Finset MeasureTheory Set

namespace Papers.arxiv_2404_08867

/-! ### 1. Integration Lattices and Rank-One Lattice Rules -/

section LatticeRules

/-- Equal-weight lattice cubature rule averaging `f` over `QMC.latticeUnitPoints L = L ∩ [0, 1)^d`.
-/
noncomputable def latticeRule {d : ℕ} (L : AddSubgroup (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ((QMC.latticeUnitPoints L).card : ℝ)⁻¹ * ∑ x ∈ QMC.latticeUnitPoints L, f x

/-- Definitional unfolding of `latticeRule`. -/
lemma latticeRule_def {d : ℕ} (L : AddSubgroup (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ) :
    latticeRule L f =
      ((QMC.latticeUnitPoints L).card : ℝ)⁻¹ * ∑ x ∈ QMC.latticeUnitPoints L, f x := by
  rfl

/-- Every integration lattice node set `L ∩ [0, 1)^d` contains the origin `0`. -/
theorem origin_mem_latticeUnitPoints {d : ℕ} {L : AddSubgroup (Fin d → ℝ)}
    (hL : QMC.IsIntegrationLattice L) :
    (0 : Fin d → ℝ) ∈ QMC.latticeUnitPoints L :=
  QMC.zero_mem_latticeUnitPoints hL

/-- The local rank-one lattice point `rankOnePoint` coincides with `QMC.rankOneNode`. -/
lemma rankOnePoint_eq_rankOneNode {d : ℕ} (n : ℕ) (z : Fin d → ℤ) (j : ℕ) :
    rankOnePoint n z j = QMC.rankOneNode n z j := by
  ext i
  rw [rankOnePoint_apply, QMC.rankOneNode_apply]

/-- When `IsCoprimeGenerator n z` and `0 < n`, the `n` rank-one lattice points `{j z / n}`
(`0 ≤ j < n`) are pairwise distinct. -/
theorem rankOnePoint_injective_of_coprime {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hcop : IsCoprimeGenerator n z) :
    Function.Injective (fun j : Fin n ↦ rankOnePoint n z j.1) := by
  rw [isCoprimeGenerator_iff] at hcop
  simpa only [rankOnePoint_eq_rankOneNode] using QMC.injective_rankOneNode_of_coprime hn hcop

/-- When `IsCoprimeGenerator n z` and `0 < n`, the rank-one integration lattice
`QMC.rankOneSubgroup n z` contains exactly `n` nodes in `[0, 1)^d`. -/
theorem card_latticeUnitPoints_rankOneSubgroup {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hcop : IsCoprimeGenerator n z) :
    (QMC.latticeUnitPoints (QMC.rankOneSubgroup n z)).card = n := by
  rw [isCoprimeGenerator_iff] at hcop
  exact QMC.card_latticeUnitPoints_rankOneSubgroup hn hcop

/-- Under `IsCoprimeGenerator n z` (`0 < n`), the rank-one cubature rule `rankOneRule n z f`
coincides with the lattice cubature rule `latticeRule (QMC.rankOneSubgroup n z) f`. -/
theorem rankOneRule_eq_latticeRule {d n : ℕ} (hn : 0 < n) {z : Fin d → ℤ}
    (hcop : IsCoprimeGenerator n z) (f : (Fin d → ℝ) → ℝ) :
    rankOneRule n z f = latticeRule (QMC.rankOneSubgroup n z) f := by
  rw [rankOneRule_def, latticeRule_def, card_latticeUnitPoints_rankOneSubgroup hn hcop]
  congr 1
  have himg := QMC.image_rankOneNode_eq_latticeUnitPoints hn z
  have hinj : Function.Injective (fun j : Fin n ↦ QMC.rankOneNode n z j.1) := by
    simpa only [← rankOnePoint_eq_rankOneNode] using rankOnePoint_injective_of_coprime hn hcop
  simp_rw [rankOnePoint_eq_rankOneNode]
  rw [← himg, Finset.sum_image (fun i _ j _ hij ↦ hinj hij)]

end LatticeRules

/-! ### 2. Fourier Series Error Expansions (Eq. (2.2), Theorems 2.2–2.3)
-/

section FourierError

/-- A real-valued integrand `f : (Fin d → ℝ) → ℝ` has an absolutely convergent Fourier series on
`[0, 1]^d` if `∑' h, ‖f̂(h)‖ < ∞` and `f(x) = ∑' h, f̂(h) e^{2πi ⟨h, x⟩}` for
every `x ∈ [0, 1]^d`, where `f̂(h) = QMC.cubeFourierCoeff (fun y ↦ (f y : ℂ)) h`. -/
def HasAbsConvFourierSeries {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  Summable (fun h : Fin d → ℤ ↦ ‖QMC.cubeFourierCoeff (fun x ↦ (f x : ℂ)) h‖) ∧
    ∀ x ∈ QMC.unitCube d,
      (f x : ℂ) = ∑' h : Fin d → ℤ,
        QMC.cubeFourierCoeff (fun y ↦ (f y : ℂ)) h *
          UnitAddTorus.mFourier h (QMC.toUnitAddTorus x)

/-- Definitional unfolding of `HasAbsConvFourierSeries`. -/
lemma hasAbsConvFourierSeries_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    HasAbsConvFourierSeries f ↔
      Summable (fun h : Fin d → ℤ ↦ ‖QMC.cubeFourierCoeff (fun x ↦ (f x : ℂ)) h‖) ∧
        ∀ x ∈ QMC.unitCube d,
          (f x : ℂ) = ∑' h : Fin d → ℤ,
            QMC.cubeFourierCoeff (fun y ↦ (f y : ℂ)) h *
              UnitAddTorus.mFourier h (QMC.toUnitAddTorus x) :=
  Iff.rfl

/-- Any absolutely summable trigonometric expansion on `[0, 1]^d` recovers its coefficients as
`QMC.cubeFourierCoeff` and satisfies `HasAbsConvFourierSeries`. -/
theorem hasAbsConvFourierSeries_of_coeff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {coeff : (Fin d → ℤ) → ℂ} (hc : Summable fun h : Fin d → ℤ ↦ ‖coeff h‖)
    (hf : ∀ x ∈ QMC.unitCube d,
      (f x : ℂ) = ∑' h : Fin d → ℤ, coeff h * UnitAddTorus.mFourier h (QMC.toUnitAddTorus x)) :
    (∀ h : Fin d → ℤ, QMC.cubeFourierCoeff (fun y ↦ (f y : ℂ)) h = coeff h) ∧
      HasAbsConvFourierSeries f := by
  have hrec : ∀ h : Fin d → ℤ, QMC.cubeFourierCoeff (fun y ↦ (f y : ℂ)) h = coeff h :=
    QMC.cubeFourierCoeff_eq_of_tsum hc hf
  refine ⟨hrec, ?_, ?_⟩
  · simpa [hrec] using hc
  · intro x hx
    simpa [hrec] using hf x hx

/-- Theorem 2.2 (Sloan [Theorem 1], Dick–Kuo–Sloan [Theorem 5.2]): quadrature error of a general
integration lattice rule `latticeRule L f` as the dual-lattice sum over `L^⊥ \ {0}`. -/
theorem latticeRule_fourier_error {d : ℕ} {L : AddSubgroup (Fin d → ℝ)}
    (hL : QMC.IsIntegrationLattice L) {f : (Fin d → ℝ) → ℝ}
    (hf : HasAbsConvFourierSeries f) :
    ((latticeRule L f : ℝ) : ℂ) - (cubeIntegral d f : ℂ) =
      ∑' h : {h : Fin d → ℤ // h ∈ QMC.dualIntLattice L ∧ h ≠ 0},
        QMC.cubeFourierCoeff (fun y ↦ (f y : ℂ)) h.1 := by
  have herr := QMC.integrationLattice_fourier_error hL hf.1 hf.2
  have hcast : ((latticeRule L f : ℝ) : ℂ) - (cubeIntegral d f : ℂ) =
      ((QMC.latticeUnitPoints L).card : ℂ)⁻¹ *
          ∑ x ∈ QMC.latticeUnitPoints L, (f x : ℂ) -
        ∫ x in QMC.unitCube d, (f x : ℂ) := by
    rw [latticeRule_def, cubeIntegral_def, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum, integral_complex_ofReal]
  exact hcast.trans herr

/-- Theorem 2.3: Fourier dual-lattice quadrature error for a rank-one lattice
rule `rankOneRule n z f` (`0 < n`) over nonzero integer frequencies `h` satisfying `n ∣ ⟨h, z⟩`.
-/
theorem rankOneRule_fourier_error {d n : ℕ} (hn : 0 < n) (z : Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hf : HasAbsConvFourierSeries f) :
    ((rankOneRule n z f : ℝ) : ℂ) - (cubeIntegral d f : ℂ) =
      ∑' h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ QMC.intDot h z},
        QMC.cubeFourierCoeff (fun y ↦ (f y : ℂ)) h.1 := by
  have herr := (QMC.rankOneLattice_fourier_error_real hn z hf.1 hf.2).1
  simpa only [rankOneRule_def, cubeIntegral_def, rankOnePoint_eq_rankOneNode,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum] using herr

/-- Real-part form of Theorem 2.3 for real-valued integrands. -/
theorem rankOneRule_fourier_error_real {d n : ℕ} (hn : 0 < n) (z : Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hf : HasAbsConvFourierSeries f) :
    rankOneRule n z f - cubeIntegral d f =
      (∑' h : {h : Fin d → ℤ // h ≠ 0 ∧ (n : ℤ) ∣ QMC.intDot h z},
        QMC.cubeFourierCoeff (fun y ↦ (f y : ℂ)) h.1).re := by
  have h := rankOneRule_fourier_error hn z hf
  have hre := congr_arg Complex.re h
  simpa using hre

end FourierError

/-! ### 3. Korobov Class `E_α(c)`, `P_{α, n, d}(z)`, Expansion Eq. (2.8), and Erratum -/

section KorobovClass

/-- The Korobov smoothness class `E_α(c)`: functions with absolutely convergent Fourier series on
`[0, 1]^d` whose nonzero Fourier coefficients satisfy `‖f̂(h)‖ ≤ c / (∏ j, max 1 |h_j|)^α`. -/
def InKorobovClass {d : ℕ} (α c : ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  HasAbsConvFourierSeries f ∧
    ∀ h : Fin d → ℤ, h ≠ 0 →
      ‖QMC.cubeFourierCoeff (fun y ↦ (f y : ℂ)) h‖ ≤ c / QMC.prodBarInt h ^ α

/-- Definitional unfolding of `InKorobovClass`. -/
lemma inKorobovClass_def {d : ℕ} (α c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    InKorobovClass α c f ↔
      HasAbsConvFourierSeries f ∧
        ∀ h : Fin d → ℤ, h ≠ 0 →
          ‖QMC.cubeFourierCoeff (fun y ↦ (f y : ℂ)) h‖ ≤ c / QMC.prodBarInt h ^ α :=
  Iff.rfl

/-- Upper bound for rank-one lattice integration error on `E_α(c)` (`α > 1`, `c ≥ 0`, `n > 0`):
`|Q_{n, d}(f) - I_d(f)| ≤ c * P_{α, n, d}(z)`. -/
theorem korobovClass_error_le {d n : ℕ} {α c : ℝ} (hα : 1 < α) (hc : 0 ≤ c) (hn : 0 < n)
    (z : Fin d → ℤ) {f : (Fin d → ℝ) → ℝ} (hf : InKorobovClass α c f) :
    |rankOneRule n z f - cubeIntegral d f| ≤ c * QMC.korobovQualityP α n z := by
  simpa only [rankOneRule_def, cubeIntegral_def, rankOnePoint_eq_rankOneNode] using
    QMC.korobovClass_error_le hα hc hn z hf.1.2 hf.2

/-- Sharpness ("least upper bound") of `korobovClass_error_le`: there exists a continuous
function `f ∈ E_α(c)` attaining `Q_{n, d}(f) - I_d(f) = c * P_{α, n, d}(z)`. -/
theorem exists_korobovClass_attains_bound {d n : ℕ} {α c : ℝ} (hα : 1 < α) (hc : 0 ≤ c)
    (hn : 0 < n) (z : Fin d → ℤ) :
    ∃ f : (Fin d → ℝ) → ℝ,
      Continuous f ∧ InKorobovClass α c f ∧
        rankOneRule n z f - cubeIntegral d f = c * QMC.korobovQualityP α n z := by
  rcases QMC.exists_korobovClass_attains_bound hα hc hn z with
    ⟨f, coeff, hcont, hf_ser, hbd, heq⟩
  have hsum_bd : ∀ h : Fin d → ℤ,
      ‖coeff h‖ ≤ ‖coeff 0‖ * (if h = 0 then (1 : ℝ) else 0) +
        c * ((QMC.prodBarInt h) ^ α)⁻¹ := fun h ↦ by
    by_cases hh : h = 0
    · subst hh
      have hnn : 0 ≤ c * ((QMC.prodBarInt (0 : Fin d → ℤ)) ^ α)⁻¹ := by
        simp [hc]
      simp only [↓reduceIte, mul_one]
      exact le_add_of_nonneg_right hnn
    · simp only [hh, ↓reduceIte, mul_zero, zero_add, ← div_eq_mul_inv]
      exact hbd h hh
  have hsum_coeff : Summable fun h : Fin d → ℤ ↦ ‖coeff h‖ := by
    have h0 : Summable fun h : Fin d → ℤ ↦ ‖coeff 0‖ * (if h = 0 then (1 : ℝ) else 0) :=
      (summable_of_ne_finset_zero (s := {0}) fun h hh ↦ by
        simp [Finset.notMem_singleton.1 hh]).mul_left _
    have htail : Summable fun h : Fin d → ℤ ↦ c * ((QMC.prodBarInt h) ^ α)⁻¹ := by
      have hconv : ∀ h : Fin d → ℤ,
          ((QMC.prodBarInt h) ^ α)⁻¹ = (QMC.korobovWeight (α / 2) (fun _ ↦ 1) h)⁻¹ := fun h ↦ by
        have hbar_nn : ∀ j, 0 ≤ QMC.barInt (h j) := fun j ↦ by
          rw [QMC.barInt_def]
          exact le_trans zero_le_one (le_max_left _ _)
        rw [QMC.korobovWeight_def, inv_one, one_mul, show 2 * (α / 2) = α by ring,
          QMC.prodBarInt_def]
        congr 1
        rw [← Real.finsetProd_rpow Finset.univ (fun j ↦ QMC.barInt (h j)) (fun j _ ↦ hbar_nn j),
          ← Finset.prod_subset (Finset.subset_univ (QMC.intVecSupport h)) fun j _ hj ↦ by
            have h0j : h j = 0 := by simpa [QMC.mem_intVecSupport] using hj
            simp [h0j, QMC.barInt_zero]]
        exact Finset.prod_congr rfl fun j hj ↦ by
          rw [QMC.barInt_eq_abs_of_ne_zero (QMC.mem_intVecSupport.1 hj)]
      simp_rw [hconv]
      exact (QMC.summable_korobovWeight_inv (by linarith) (fun _ ↦ zero_lt_one)).mul_left c
    exact (h0.add htail).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hsum_bd
  obtain ⟨hrec, hconv⟩ := hasAbsConvFourierSeries_of_coeff hsum_coeff hf_ser
  refine ⟨f, hcont, ⟨hconv, fun h hh ↦ by rw [hrec h]; exact hbd h hh⟩, ?_⟩
  simpa only [rankOneRule_def, cubeIntegral_def, rankOnePoint_eq_rankOneNode] using heq

/-- First product expansion of `P_{α, n, d}(z)` in Eq. (2.8) for all `α > 1`, `n > 0`.
-/
theorem korobovQualityP_eq_prod {d n : ℕ} {α : ℝ} (hα : 1 < α) (hn : 0 < n) (z : Fin d → ℤ) :
    QMC.korobovQualityP α n z =
      -1 + (n : ℝ)⁻¹ * ∑ k : Fin n, ∏ j : Fin d,
        (1 + (∑' h : {h : ℤ // h ≠ 0},
          Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (h.1 : ℂ) * (z j : ℂ) / (n : ℂ)) /
            ((|(h.1 : ℝ)| ^ α : ℝ) : ℂ)).re) :=
  QMC.korobovQualityP_eq_prod hα hn z

/-- Bernoulli polynomial closed form in the second line of Eq. (2.8) for even integers
`α = 2m` (`m ≥ 1`, `n > 0`). -/
theorem korobovQualityP_even_eq_bernoulli {d m n : ℕ} (hm : 1 ≤ m) (hn : 0 < n)
    (z : Fin d → ℤ) :
    QMC.korobovQualityP ((2 * m : ℕ) : ℝ) n z =
      -1 + (n : ℝ)⁻¹ * (1 + 2 * QMC.realZeta ((2 * m : ℕ) : ℝ)) ^ d +
        (n : ℝ)⁻¹ * ∑ k ∈ (Finset.univ : Finset (Fin n)).erase ⟨0, hn⟩,
          ∏ j : Fin d,
            (1 + (-1 : ℝ) ^ (m + 1) * (2 * Real.pi) ^ (2 * m) / ((2 * m).factorial : ℝ) *
              bernoulliFun (2 * m) (Int.fract ((k.1 : ℝ) * (z j : ℝ) / (n : ℝ)))) :=
  QMC.korobovQualityP_even_eq_bernoulli hm hn z

/-- Counterexample showing the Bernoulli polynomial formula in the second line of Eq. (2.8)
fails for odd integers `α > 1` (at `d = 1, n = 2, z = ![1], α = 3`):
- the exact quality value is `QMC.korobovQualityP 3 2 ![1] = (1 / 4 : ℝ) * QMC.realZeta 3`;
- because `bernoulliFun 3 (1 / 2) = 0`, for EVERY real prefactor `coeff : ℝ` multiplying
  `bernoulliFun 3 ({1 / 2})`, the Bernoulli formula evaluates to `QMC.realZeta 3`, which strictly
  differs from `(1 / 4 : ℝ) * QMC.realZeta 3`. -/
theorem counterexample_korobovQualityP_odd_alpha :
    QMC.korobovQualityP 3 2 (![1] : Fin 1 → ℤ) = (1 / 4 : ℝ) * QMC.realZeta 3 ∧
      0 < QMC.realZeta 3 ∧
      (∀ coeff : ℝ,
        -1 + (2 : ℝ)⁻¹ * (1 + 2 * QMC.realZeta 3) ^ 1 +
            (2 : ℝ)⁻¹ * (1 + coeff *
              bernoulliFun 3 (Int.fract ((1 : ℝ) * ((![1] : Fin 1 → ℤ) 0 : ℝ) / (2 : ℝ)))) =
          QMC.realZeta 3) ∧
      QMC.korobovQualityP 3 2 (![1] : Fin 1 → ℤ) ≠ QMC.realZeta 3 := by
  have hz_pos : 0 < QMC.realZeta 3 := QMC.realZeta_pos (by norm_num)
  have hval : QMC.korobovQualityP 3 2 (![1] : Fin 1 → ℤ) = (1 / 4 : ℝ) * QMC.realZeta 3 := by
    rw [QMC.korobovQualityP_def]
    let e : {m : ℤ // m ≠ 0} ≃
        {h : Fin 1 → ℤ // h ≠ 0 ∧ ((2 : ℕ) : ℤ) ∣ QMC.intDot h ![1]} :=
      { toFun := fun m ↦ ⟨fun _ ↦ 2 * m.1,
          fun h0 ↦ m.2 (by
            have h00 := congr_fun h0 0
            simp only [Pi.zero_apply] at h00
            omega),
          by
            rw [QMC.intDot_def, Fin.sum_univ_one]
            exact ⟨m.1, by simp⟩⟩
        invFun := fun h ↦ ⟨h.1 0 / 2, fun hdiv ↦ by
          have hd : ((2 : ℕ) : ℤ) ∣ h.1 0 := by
            simpa [QMC.intDot_def, Fin.sum_univ_one] using h.2.2
          have hzero : h.1 0 = 0 := by
            have hmul := Int.mul_ediv_cancel' (by simpa using hd : (2 : ℤ) ∣ h.1 0)
            rw [hdiv, mul_zero] at hmul
            exact hmul.symm
          exact h.2.1 (funext fun i ↦ by fin_cases i; exact hzero)⟩
        left_inv := fun m ↦ Subtype.ext (by simp)
        right_inv := fun h ↦ by
          ext i
          fin_cases i
          have hd : ((2 : ℕ) : ℤ) ∣ h.1 0 := by
            simpa [QMC.intDot_def, Fin.sum_univ_one] using h.2.2
          exact Int.mul_ediv_cancel' (by simpa using hd : (2 : ℤ) ∣ h.1 0) }
    rw [← e.tsum_eq]
    have hterm : ∀ m : {m : ℤ // m ≠ 0},
        ((QMC.prodBarInt (e m).1) ^ (3 : ℝ))⁻¹ =
          (1 / 8 : ℝ) * (|(m.1 : ℝ)| ^ (3 : ℝ))⁻¹ := fun m ↦ by
      have hm_ne : (m.1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr m.2
      have h2m_ne : (2 * m.1 : ℤ) ≠ 0 := mul_ne_zero (by decide) m.2
      have hbar : QMC.prodBarInt (e m).1 = 2 * |(m.1 : ℝ)| := by
        rw [QMC.prodBarInt_def, Fin.prod_univ_one]
        change QMC.barInt (2 * m.1) = 2 * |(m.1 : ℝ)|
        rw [QMC.barInt_eq_abs_of_ne_zero h2m_ne, Int.cast_mul, Int.cast_ofNat, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hbar, Real.mul_rpow (by norm_num) (abs_nonneg _)]
      have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      rw [h23, mul_inv, ← one_div]
    simp_rw [hterm, tsum_mul_left]
    have hsub :
        (∑' m : {m : ℤ // m ≠ 0}, (|(m.1 : ℝ)| ^ (3 : ℝ))⁻¹) = 2 * QMC.realZeta 3 := by
      rw [← QMC.tsum_int_nonzero_abs_rpow_neg (by norm_num : (1 : ℝ) < 3)]
      exact (_root_.tsum_subtype {m : ℤ | m ≠ 0} (fun m : ℤ ↦ (|(m : ℝ)| ^ (3 : ℝ))⁻¹)).trans
        (tsum_congr fun m ↦ by by_cases hm : m = 0 <;> simp [hm])
    rw [hsub]
    ring
  have hber3 : bernoulliFun 3 (Int.fract ((1 : ℝ) * ((![1] : Fin 1 → ℤ) 0 : ℝ) / (2 : ℝ))) =
      0 := by
    have hfr : Int.fract ((1 : ℝ) * ((![1] : Fin 1 → ℤ) 0 : ℝ) / (2 : ℝ)) = 2⁻¹ := by
      have heq : (1 : ℝ) * ((![1] : Fin 1 → ℤ) 0 : ℝ) / (2 : ℝ) = 1 / 2 := by norm_num
      rw [heq, Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩, one_div]
    rw [hfr]
    exact bernoulliFun_eval_half_eq_zero 1
  refine ⟨hval, hz_pos, fun coeff ↦ ?_, ?_⟩
  · rw [hber3]
    ring
  · rw [hval]
    linarith

end KorobovClass

/-! ### 4. General Normed-Space and RKHS Worst-Case Error, Random Shifts, Remark 2.1, Eq. (2.12) -/

section ShiftAvgAndSobolev

/-- Randomly shifted equal-weight QMC cubature rule `Q^{(sh)}_{n, d}(f)` over `P + Δ`. -/
noncomputable def shiftedQmcRule {n d : ℕ} (P : Fin n → Fin d → ℝ) (Δ : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  qmcCubature (QMC.shiftedPointSet P Δ) f

/-- Definitional unfolding of `shiftedQmcRule`. -/
lemma shiftedQmcRule_def {n d : ℕ} (P : Fin n → Fin d → ℝ) (Δ : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    shiftedQmcRule P Δ f = (n : ℝ)⁻¹ * ∑ i : Fin n, f (QMC.shiftedPointSet P Δ i) := by
  rw [shiftedQmcRule, qmcCubature_apply]

/-- Worst-case error `E_{n, d}(P) := sup_{‖f‖ ≤ 1} |I_d(f) - Q_{n, d}(P; f)|` of an equal-weight
QMC cubature rule in an arbitrary real normed space `H` equipped with a linear realization
`eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ`. -/
noncomputable def normedWorstCaseError {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ) (P : Fin n → Fin d → ℝ) : ℝ :=
  sSup {t : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧ t = |cubeIntegral d (eval f) - qmcCubature P (eval f)|}

/-- Definitional unfolding of `normedWorstCaseError`. -/
lemma normedWorstCaseError_def {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ) (P : Fin n → Fin d → ℝ) :
    normedWorstCaseError eval P =
      sSup {t : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧
        t = |cubeIntegral d (eval f) - qmcCubature P (eval f)|} := by
  rfl

/-- Nonnegativity of `normedWorstCaseError`. -/
theorem normedWorstCaseError_nonneg {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ) (P : Fin n → Fin d → ℝ) :
    0 ≤ normedWorstCaseError eval P := by
  rw [normedWorstCaseError_def]
  exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _)

/-- General normed-space QMC quadrature error bound (Section 2.1):
`|I_d(f) - Q_{n, d}(P; f)| ≤ E_{n, d}(P) * ‖f‖` for any `f` in a normed space `H` whenever the
unit-ball error set is bounded above and `eval f` is integrable on `[0, 1]^d`. -/
theorem normedSpace_abs_error_le {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ) (P : Fin n → Fin d → ℝ)
    (hbdd : BddAbove {t : ℝ | ∃ g : H, ‖g‖ ≤ 1 ∧
      t = |cubeIntegral d (eval g) - qmcCubature P (eval g)|})
    {f : H} (_hfInt : IntegrableOn (eval f) (QMC.unitCube d) volume) :
    |cubeIntegral d (eval f) - qmcCubature P (eval f)| ≤
      normedWorstCaseError eval P * ‖f‖ := by
  by_cases hf : ‖f‖ = 0
  · obtain rfl := norm_eq_zero.mp hf
    simp [cubeIntegral_def]
  · have hpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf)
    let g : H := (‖f‖⁻¹ : ℝ) • f
    have hg_norm : ‖g‖ ≤ 1 := by
      simp [g, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hle : |cubeIntegral d (eval g) - qmcCubature P (eval g)| ≤
        normedWorstCaseError eval P := by
      rw [normedWorstCaseError_def]
      exact le_csSup hbdd ⟨g, hg_norm, rfl⟩
    have hscale : |cubeIntegral d (eval g) - qmcCubature P (eval g)| =
        ‖f‖⁻¹ * |cubeIntegral d (eval f) - qmcCubature P (eval f)| := by
      have hI : cubeIntegral d (eval g) = ‖f‖⁻¹ * cubeIntegral d (eval f) := by
        simp only [g, map_smul, cubeIntegral_def]
        exact MeasureTheory.integral_smul ‖f‖⁻¹ (eval f)
      have hQ : qmcCubature P (eval g) = ‖f‖⁻¹ * qmcCubature P (eval f) := by
        simp only [g, map_smul, qmcCubature_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        ring
      rw [hI, hQ, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    rw [hscale] at hle
    simpa [mul_comm] using (inv_mul_le_iff₀ hpos).mp hle

/-- Pointwise shifted QMC quadrature error bound in a general normed space `H` (Section 2.1):
`|I_d(f) - Q^{(sh)}_{n, d}(f)| ≤ E_{n, d}(P + Δ) * ‖f‖`. -/
theorem normedSpace_shifted_abs_error_le {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ) (P : Fin n → Fin d → ℝ)
    (Δ : Fin d → ℝ)
    (hbdd : BddAbove {t : ℝ | ∃ g : H, ‖g‖ ≤ 1 ∧
      t = |cubeIntegral d (eval g) - shiftedQmcRule P Δ (eval g)|})
    {f : H} (hfInt : IntegrableOn (eval f) (QMC.unitCube d) volume) :
    |cubeIntegral d (eval f) - shiftedQmcRule P Δ (eval f)| ≤
      normedWorstCaseError eval (QMC.shiftedPointSet P Δ) * ‖f‖ :=
  normedSpace_abs_error_le eval (QMC.shiftedPointSet P Δ) hbdd hfInt

/-- Shift-averaged squared worst-case error `∫_{Δ ∈ [0, 1]^d} E_{n, d}(P + Δ)^2 dΔ` in a
general normed space `H`. -/
noncomputable def normedShiftAvgWorstCaseErrorSq {n d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ)
    (P : Fin n → Fin d → ℝ) : ℝ :=
  ∫ Δ in QMC.unitCube d, normedWorstCaseError eval (QMC.shiftedPointSet P Δ) ^ 2

/-- Definitional unfolding of `normedShiftAvgWorstCaseErrorSq`. -/
lemma normedShiftAvgWorstCaseErrorSq_def {n d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ)
    (P : Fin n → Fin d → ℝ) :
    normedShiftAvgWorstCaseErrorSq eval P =
      ∫ Δ in QMC.unitCube d, normedWorstCaseError eval (QMC.shiftedPointSet P Δ) ^ 2 := by
  rfl

/-- Nonnegativity of `normedShiftAvgWorstCaseErrorSq`. -/
theorem normedShiftAvgWorstCaseErrorSq_nonneg {n d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ)
    (P : Fin n → Fin d → ℝ) :
    0 ≤ normedShiftAvgWorstCaseErrorSq eval P :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Root-mean-square shift-averaged worst-case error
`E^{(sh)}_{n, d}(P) := (∫_{[0, 1]^d} E_{n, d}(P + Δ)^2 dΔ)^{1/2}` in a general normed space `H`.
-/
noncomputable def normedShiftAvgWorstCaseError {n d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ)
    (P : Fin n → Fin d → ℝ) : ℝ :=
  Real.sqrt (normedShiftAvgWorstCaseErrorSq eval P)

/-- Definitional unfolding of `normedShiftAvgWorstCaseError`. -/
lemma normedShiftAvgWorstCaseError_def {n d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ)
    (P : Fin n → Fin d → ℝ) :
    normedShiftAvgWorstCaseError eval P = Real.sqrt (normedShiftAvgWorstCaseErrorSq eval P) := by
  rfl

/-- Nonnegativity of `normedShiftAvgWorstCaseError`. -/
theorem normedShiftAvgWorstCaseError_nonneg {n d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ)
    (P : Fin n → Fin d → ℝ) :
    0 ≤ normedShiftAvgWorstCaseError eval P :=
  Real.sqrt_nonneg _

/-- Squaring `normedShiftAvgWorstCaseError` recovers `normedShiftAvgWorstCaseErrorSq`. -/
@[simp, grind =]
theorem normedShiftAvgWorstCaseError_sq {n d : ℕ} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ)
    (P : Fin n → Fin d → ℝ) :
    normedShiftAvgWorstCaseError eval P ^ 2 = normedShiftAvgWorstCaseErrorSq eval P :=
  Real.sq_sqrt (normedShiftAvgWorstCaseErrorSq_nonneg eval P)

/-- General normed-space root-mean-square error bound for randomly shifted QMC rules (Section 2.1):
`(E[|I_d(f) - Q^{(sh)}_{n, d}(f)|^2])^{1/2} ≤ E^{(sh)}_{n, d}(P) * ‖f‖`. -/
theorem normedSpace_rms_shifted_error_le {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ) (P : Fin n → Fin d → ℝ)
    {f : H} (hfInt : IntegrableOn (eval f) (QMC.unitCube d) volume)
    (hbdd : ∀ Δ ∈ QMC.unitCube d, BddAbove {t : ℝ | ∃ g : H, ‖g‖ ≤ 1 ∧
      t = |cubeIntegral d (eval g) - shiftedQmcRule P Δ (eval g)|})
    (hIntW : IntegrableOn
      (fun Δ ↦ normedWorstCaseError eval (QMC.shiftedPointSet P Δ) ^ 2)
      (QMC.unitCube d) volume)
    (hIntF : IntegrableOn
      (fun Δ ↦ (cubeIntegral d (eval f) - shiftedQmcRule P Δ (eval f)) ^ 2)
      (QMC.unitCube d) volume) :
    Real.sqrt (∫ Δ in QMC.unitCube d,
      (cubeIntegral d (eval f) - shiftedQmcRule P Δ (eval f)) ^ 2) ≤
        normedShiftAvgWorstCaseError eval P * ‖f‖ := by
  have hpt : ∀ᵐ Δ ∂(volume.restrict (QMC.unitCube d)),
      (cubeIntegral d (eval f) - shiftedQmcRule P Δ (eval f)) ^ 2 ≤
        normedWorstCaseError eval (QMC.shiftedPointSet P Δ) ^ 2 * ‖f‖ ^ 2 := by
    refine (ae_restrict_mem (QMC.measurableSet_unitCube d)).mono fun Δ hΔ ↦ ?_
    rw [← mul_pow]
    exact sq_le_sq.2 (by
      rw [abs_of_nonneg (mul_nonneg (normedWorstCaseError_nonneg _ _) (norm_nonneg f))]
      exact normedSpace_shifted_abs_error_le eval P Δ (hbdd Δ hΔ) hfInt)
  have hint_le :
      ∫ Δ in QMC.unitCube d, (cubeIntegral d (eval f) - shiftedQmcRule P Δ (eval f)) ^ 2 ≤
        normedShiftAvgWorstCaseErrorSq eval P * ‖f‖ ^ 2 := by
    calc
      ∫ Δ in QMC.unitCube d, (cubeIntegral d (eval f) - shiftedQmcRule P Δ (eval f)) ^ 2
        ≤ ∫ Δ in QMC.unitCube d,
            normedWorstCaseError eval (QMC.shiftedPointSet P Δ) ^ 2 * ‖f‖ ^ 2 :=
          integral_mono_ae hIntF (hIntW.mul_const (‖f‖ ^ 2)) hpt
      _ = normedShiftAvgWorstCaseErrorSq eval P * ‖f‖ ^ 2 := integral_mul_const _ _
  calc
    Real.sqrt (∫ Δ in QMC.unitCube d,
        (cubeIntegral d (eval f) - shiftedQmcRule P Δ (eval f)) ^ 2)
      ≤ Real.sqrt (normedShiftAvgWorstCaseErrorSq eval P * ‖f‖ ^ 2) :=
        Real.sqrt_le_sqrt hint_le
    _ = normedShiftAvgWorstCaseError eval P * ‖f‖ := by
        rw [Real.sqrt_mul (normedShiftAvgWorstCaseErrorSq_nonneg eval P),
          Real.sqrt_sq (norm_nonneg f), normedShiftAvgWorstCaseError_def]

/-- Existence of a deterministic shift `Δ ∈ [0, 1]^d` attaining at most the shift-averaged
worst-case error `E_{n, d}(P + Δ) ≤ E^{(sh)}_{n, d}(P)` in a general normed space `H`
(Section 2.1). -/
theorem exists_good_shift_normedSpace {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (eval : H →ₗ[ℝ] (Fin d → ℝ) → ℝ) (P : Fin n → Fin d → ℝ)
    (_hbdd : ∀ Δ ∈ QMC.unitCube d, BddAbove {t : ℝ | ∃ g : H, ‖g‖ ≤ 1 ∧
      t = |cubeIntegral d (eval g) - shiftedQmcRule P Δ (eval g)|})
    (hIntW : IntegrableOn
      (fun Δ ↦ normedWorstCaseError eval (QMC.shiftedPointSet P Δ) ^ 2)
      (QMC.unitCube d) volume) :
    ∃ Δ ∈ QMC.unitCube d,
      normedWorstCaseError eval (QMC.shiftedPointSet P Δ) ≤
        normedShiftAvgWorstCaseError eval P := by
  by_contra h
  push Not at h
  let c : ℝ := normedShiftAvgWorstCaseErrorSq eval P
  let g : (Fin d → ℝ) → ℝ :=
    fun Δ ↦ normedWorstCaseError eval (QMC.shiftedPointSet P Δ) ^ 2 - c
  have hg_pos : ∀ Δ ∈ QMC.unitCube d, 0 < g Δ := fun Δ hΔ ↦ by
    have hlt := h Δ hΔ
    have hsq : normedShiftAvgWorstCaseError eval P ^ 2 <
        normedWorstCaseError eval (QMC.shiftedPointSet P Δ) ^ 2 :=
      sq_lt_sq.2 (by
        rwa [abs_of_nonneg (normedShiftAvgWorstCaseError_nonneg eval P),
          abs_of_nonneg (normedWorstCaseError_nonneg eval _)])
    rw [normedShiftAvgWorstCaseError_sq] at hsq
    exact sub_pos.2 hsq
  have hconst : IntegrableOn (fun _ : Fin d → ℝ ↦ c) (QMC.unitCube d) volume :=
    QMC.integrableOn_unitCube_of_continuousOn continuousOn_const
  have hg_int : Integrable g (volume.restrict (QMC.unitCube d)) := hIntW.sub hconst
  have hg_ae : 0 ≤ᵐ[volume.restrict (QMC.unitCube d)] g :=
    (ae_restrict_mem (QMC.measurableSet_unitCube d)).mono fun Δ hΔ ↦ (hg_pos Δ hΔ).le
  have hsupp : QMC.unitCube d ⊆ Function.support g := fun Δ hΔ ↦ (hg_pos Δ hΔ).ne'
  have hmeas_pos : 0 < (volume.restrict (QMC.unitCube d)) (Function.support g) := by
    calc
      (0 : ENNReal) < 1 := zero_lt_one
      _ = (volume.restrict (QMC.unitCube d)) (QMC.unitCube d) := by
          rw [Measure.restrict_apply_self, QMC.volume_unitCube]
      _ ≤ (volume.restrict (QMC.unitCube d)) (Function.support g) := measure_mono hsupp
  have hint_pos : 0 < ∫ Δ in QMC.unitCube d, g Δ :=
    (integral_pos_iff_support_of_nonneg_ae hg_ae hg_int).2 hmeas_pos
  have hint_zero : ∫ Δ in QMC.unitCube d, g Δ = 0 := by
    rw [integral_sub hIntW hconst, setIntegral_const, Measure.real, QMC.volume_unitCube,
      ENNReal.toReal_one, one_smul]
    exact sub_self c
  linarith

/-- Bridge from general normed-space worst-case error to RKHS operator norm when `cubeIntegral`
is Riesz-represented by `hμ` (e.g. weighted anchored/unanchored Sobolev spaces). -/
theorem normedWorstCaseError_eq_rkhs {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H (Fin d → ℝ) ℝ] (hμ : H)
    (hRep : ∀ f : H, ⟪f, hμ⟫_ℝ = cubeIntegral d f) (P : Fin n → Fin d → ℝ) :
    normedWorstCaseError ((RKHS.coeCLM ℝ (H := H)).toLinearMap) P =
      ‖QMC.equalWeightErrorCLM hμ P‖ := by
  have hset :
      {t : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧
        t = |cubeIntegral d ((RKHS.coeCLM ℝ (H := H)).toLinearMap f) -
          qmcCubature P ((RKHS.coeCLM ℝ (H := H)).toLinearMap f)|} =
      {t : ℝ | ∃ f : H, ‖f‖ ≤ 1 ∧
        t = ‖innerSL ℝ hμ f - (n : ℝ)⁻¹ * ∑ i : Fin n, f (P i)‖} := by
    ext t
    have hinner : ∀ f : H, (innerSL ℝ hμ) f = cubeIntegral d f :=
      fun f ↦ (real_inner_comm f hμ).trans (hRep f)
    simp only [Set.mem_ofPred_eq, ContinuousLinearMap.coe_coe, RKHS.coeCLM_apply,
      qmcCubature_apply, hinner, Real.norm_eq_abs]
  rw [normedWorstCaseError_def, hset, ← RKHS.worstCaseError_def,
    QMC.worstCaseError_eq_norm_equalWeightErrorCLM]

/-- Bridge from general normed-space shift-averaged worst-case error to RKHS
`QMC.shiftAvgWorstCaseError` when `cubeIntegral` is Riesz-represented by `hμ`. -/
theorem normedShiftAvgWorstCaseError_eq_rkhs {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H (Fin d → ℝ) ℝ] (hμ : H)
    (hRep : ∀ f : H, ⟪f, hμ⟫_ℝ = cubeIntegral d f) (P : Fin n → Fin d → ℝ) :
    normedShiftAvgWorstCaseError ((RKHS.coeCLM ℝ (H := H)).toLinearMap) P =
      QMC.shiftAvgWorstCaseError hμ P := by
  simp only [normedShiftAvgWorstCaseError_def, normedShiftAvgWorstCaseErrorSq_def,
    QMC.shiftAvgWorstCaseError_def, QMC.shiftAvgWorstCaseErrorSq_def,
    normedWorstCaseError_eq_rkhs hμ hRep]

/-- Tight RKHS quadrature error bound for an equal-weight cubature rule:
`|I(f) - Q_{n, d}(P; f)| ≤ E_{n, d}(P) * ‖f‖` where `E_{n, d}(P) = ‖QMC.equalWeightErrorCLM hμ P‖`.
-/
theorem rkhs_abs_error_le {n d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (Fin d → ℝ) ℝ] (hμ : H) (P : Fin n → Fin d → ℝ) (f : H) :
    |⟪f, hμ⟫_ℝ - qmcCubature P f| ≤
      RKHS.worstCaseError (innerSL ℝ hμ) (fun g ↦ qmcCubature P g) * ‖f‖ := by
  have hq : (fun g : H ↦ qmcCubature P g) =
      fun g : H ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g (P i) :=
    funext fun g ↦ qmcCubature_apply P ⇑g
  rw [hq, QMC.worstCaseError_eq_norm_equalWeightErrorCLM, qmcCubature_apply]
  exact QMC.abs_equalWeightError_le hμ P f

/-- Pointwise shifted RKHS quadrature error bound:
`|I(f) - Q^{(sh)}_{n, d}(f)| ≤ E_{n, d}(P + Δ) * ‖f‖`. -/
theorem rkhs_shifted_abs_error_le {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H (Fin d → ℝ) ℝ] (hμ : H) (P : Fin n → Fin d → ℝ)
    (Δ : Fin d → ℝ) (f : H) :
    |⟪f, hμ⟫_ℝ - shiftedQmcRule P Δ f| ≤
      ‖QMC.equalWeightErrorCLM hμ (QMC.shiftedPointSet P Δ)‖ * ‖f‖ := by
  rw [shiftedQmcRule_def]
  exact QMC.abs_shifted_equalWeightError_le hμ P Δ f

/-- Root-mean-square error bound for randomly shifted RKHS QMC rules:
`(E[|I(f) - Q^{(sh)}_{n, d}(f)|^2])^{1/2} ≤ E^{(sh)}_{n, d}(P) * ‖f‖`. -/
theorem rkhs_rms_shifted_error_le {n d : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H (Fin d → ℝ) ℝ] (hμ : H) (P : Fin n → Fin d → ℝ) (f : H)
    (hIntW : IntegrableOn (fun Δ ↦ ‖QMC.equalWeightErrorCLM hμ (QMC.shiftedPointSet P Δ)‖ ^ 2)
      (QMC.unitCube d) volume)
    (hIntF : IntegrableOn (fun Δ ↦ (QMC.equalWeightErrorCLM hμ (QMC.shiftedPointSet P Δ) f) ^ 2)
      (QMC.unitCube d) volume) :
    Real.sqrt (∫ Δ in QMC.unitCube d, (⟪f, hμ⟫_ℝ - shiftedQmcRule P Δ f) ^ 2) ≤
      QMC.shiftAvgWorstCaseError hμ P * ‖f‖ := by
  simp_rw [shiftedQmcRule_def]
  exact QMC.rms_shifted_error_le_shiftAvgWorstCaseError hμ P f hIntW hIntF

/-- Existence of a deterministic shift `Δ ∈ [0, 1]^d` attaining at most the shift-averaged
worst-case error `E_{n, d}(P + Δ) ≤ E^{(sh)}_{n, d}(P)` in an RKHS. -/
theorem exists_good_shift {n d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [RKHS ℝ H (Fin d → ℝ) ℝ] (hμ : H) (P : Fin n → Fin d → ℝ)
    (hIntW : IntegrableOn (fun Δ ↦ ‖QMC.equalWeightErrorCLM hμ (QMC.shiftedPointSet P Δ)‖ ^ 2)
      (QMC.unitCube d) volume) :
    ∃ Δ ∈ QMC.unitCube d,
      ‖QMC.equalWeightErrorCLM hμ (QMC.shiftedPointSet P Δ)‖ ≤ QMC.shiftAvgWorstCaseError hμ P :=
  QMC.exists_shift_worstCaseError_le hμ P hIntW

/-- Unconditional existence of a good shift `Δ ∈ [0, 1]^d` in the weighted anchored Sobolev
space (`γ ν ≥ 0`, `c ∈ [0, 1]`). -/
theorem exists_good_shift_weightedAnchored {n d : ℕ} {γ : Finset (Fin d) → ℝ}
    (hγ : ∀ ν, 0 ≤ γ ν) (c : ℝ) (P : Fin n → Fin d → ℝ) :
    let hk := QMC.posSemidef_weightedAnchoredKernel hγ c
    let _ : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (QMC.unitCube d))
    ∃ Δ ∈ QMC.unitCube d,
      ‖QMC.equalWeightErrorCLM hμ (QMC.shiftedPointSet P Δ)‖ ≤
        QMC.shiftAvgWorstCaseError hμ P := by
  intro hk _ hμ
  exact QMC.exists_shift_worstCaseError_le hμ P
    (QMC.integrableOn_norm_equalWeightErrorCLM_sq_weightedAnchored hk P)

/-- Unconditional existence of a good shift `Δ ∈ [0, 1]^d` in the weighted unanchored Sobolev
space (`γ ν ≥ 0`). -/
theorem exists_good_shift_weightedUnanchored {n d : ℕ} {γ : Finset (Fin d) → ℝ}
    (hγ : ∀ ν, 0 ≤ γ ν) (P : Fin n → Fin d → ℝ) :
    let hk := QMC.posSemidef_weightedUnanchoredKernel hγ
    let _ : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (QMC.unitCube d))
    ∃ Δ ∈ QMC.unitCube d,
      ‖QMC.equalWeightErrorCLM hμ (QMC.shiftedPointSet P Δ)‖ ≤
        QMC.shiftAvgWorstCaseError hμ P := by
  intro hk _ hμ
  exact QMC.exists_shift_worstCaseError_le hμ P
    (QMC.integrableOn_norm_equalWeightErrorCLM_sq_weightedUnanchored hk P)

/-- Remark 2.1(1): weighted anchored Sobolev inner product definition,
symmetry, and nonnegativity (`0 ≤ γ ν`). -/
theorem anchoredSobolevInner_eq_and_props {d : ℕ} (γ : Finset (Fin d) → ℝ)
    (hγ : ∀ ν, 0 ≤ γ ν) (c : ℝ) (f g : (Fin d → ℝ) → ℝ) :
    QMC.anchoredSobolevInner γ c f g =
        ∑ ν : Finset (Fin d), (γ ν)⁻¹ *
          ∫ x in QMC.unitCube d,
            QMC.mixedPartialDeriv (QMC.subsetMultiIndex ν) f (QMC.anchorPoint ν c x) *
              QMC.mixedPartialDeriv (QMC.subsetMultiIndex ν) g (QMC.anchorPoint ν c x) ∧
      QMC.anchoredSobolevInner γ c f g = QMC.anchoredSobolevInner γ c g f ∧
      0 ≤ QMC.anchoredSobolevInner γ c f f := by
  refine ⟨QMC.anchoredSobolevInner_def γ c f g, QMC.anchoredSobolevInner_comm γ c f g, ?_⟩
  rw [QMC.anchoredSobolevInner_def]
  exact Finset.sum_nonneg fun ν _ ↦
    mul_nonneg (inv_nonneg.2 (hγ ν)) (integral_nonneg fun x ↦ mul_self_nonneg _)

/-- Remark 2.1(2): weighted unanchored Sobolev inner product definition,
symmetry, and nonnegativity (`0 ≤ γ ν`). -/
theorem unanchoredSobolevInner_eq_and_props {d : ℕ} (γ : Finset (Fin d) → ℝ)
    (hγ : ∀ ν, 0 ≤ γ ν) (f g : (Fin d → ℝ) → ℝ) :
    QMC.unanchoredSobolevInner γ f g =
        ∑ ν : Finset (Fin d), (γ ν)⁻¹ *
          ∫ x in QMC.unitCube d,
            QMC.partialCubeIntegral ν (QMC.mixedPartialDeriv (QMC.subsetMultiIndex ν) f) x *
              QMC.partialCubeIntegral ν (QMC.mixedPartialDeriv (QMC.subsetMultiIndex ν) g) x ∧
      QMC.unanchoredSobolevInner γ f g = QMC.unanchoredSobolevInner γ g f ∧
      0 ≤ QMC.unanchoredSobolevInner γ f f := by
  refine ⟨QMC.unanchoredSobolevInner_def γ f g, QMC.unanchoredSobolevInner_comm γ f g, ?_⟩
  rw [QMC.unanchoredSobolevInner_def]
  exact Finset.sum_nonneg fun ν _ ↦
    mul_nonneg (inv_nonneg.2 (hγ ν)) (integral_nonneg fun x ↦ mul_self_nonneg _)

/-- Rank-one quadrature error bound in the weighted anchored Sobolev space (`c ∈ [0, 1]`,
`QMC.IsMixedSmooth 1 f`). -/
theorem rankOneRule_error_le_anchoredSobolev {n d : ℕ} (hn : 0 < n) {γ : Finset (Fin d) → ℝ}
    (hγ : ∀ ν, 0 < γ ν) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (z : Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hf : QMC.IsMixedSmooth 1 f) :
    let hk := QMC.posSemidef_weightedAnchoredKernel (fun ν ↦ (hγ ν).le) c
    let _ : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (QMC.unitCube d))
    |cubeIntegral d f - rankOneRule n z f| ≤
      ‖QMC.equalWeightErrorCLM hμ (fun i : Fin n ↦ rankOnePoint n z i.1)‖ *
        Real.sqrt (QMC.anchoredSobolevInner γ c f f) := by
  intro hk _ hμ
  rw [cubeIntegral_def, rankOneRule_def]
  exact QMC.abs_sub_equalWeight_le_anchoredSobolevInner hn hγ hc
    (fun i ↦ rankOnePoint_mem_unitCube n z i.1) hf

/-- Rank-one quadrature error bound in the weighted unanchored Sobolev space
(`QMC.IsMixedSmooth 1 f`). -/
theorem rankOneRule_error_le_unanchoredSobolev {n d : ℕ} (hn : 0 < n)
    {γ : Finset (Fin d) → ℝ} (hγ : ∀ ν, 0 < γ ν) (z : Fin d → ℤ)
    {f : (Fin d → ℝ) → ℝ} (hf : QMC.IsMixedSmooth 1 f) :
    let hk := QMC.posSemidef_weightedUnanchoredKernel (fun ν ↦ (hγ ν).le)
    let _ : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (QMC.unitCube d))
    |cubeIntegral d f - rankOneRule n z f| ≤
      ‖QMC.equalWeightErrorCLM hμ (fun i : Fin n ↦ rankOnePoint n z i.1)‖ *
        Real.sqrt (QMC.unanchoredSobolevInner γ f f) := by
  intro hk _ hμ
  rw [cubeIntegral_def, rankOneRule_def]
  exact QMC.abs_sub_equalWeight_le_unanchoredSobolevInner hn hγ
    (fun i ↦ rankOnePoint_mem_unitCube n z i.1) hf

/-- Theorem 2.4 (Eq. (2.12), first line — anchored case, general nonnegative weights):
Dick–Kuo–Sloan (2013, Lemma 5.5) shift-averaged squared worst-case error for a rank-one lattice
rule in the weighted anchored Sobolev space (`β = c^2 - c + 1 / 3`). -/
theorem dks13_shiftAvg_wce_rankOne_anchored {n d : ℕ} (hn : 0 < n) {γ : Finset (Fin d) → ℝ}
    (hγ : ∀ ν, 0 ≤ γ ν) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (z : Fin d → ℤ) :
    let hk := QMC.posSemidef_weightedAnchoredKernel hγ c
    let _ : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (QMC.unitCube d))
    let P : Fin n → Fin d → ℝ := fun i ↦ rankOnePoint n z i.1
    QMC.shiftAvgWorstCaseErrorSq hμ P =
      ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)),
        γ ν * ((n : ℝ)⁻¹ * ∑ k : Fin n,
          ∏ j ∈ ν, (bernoulliFun 2 (Int.fract ((k.1 : ℝ) * (z j : ℝ) / (n : ℝ))) +
            QMC.anchoredWceConst c) -
          QMC.anchoredWceConst c ^ ν.card) := by
  intro hk _ hμ P
  have hP : P = fun i : Fin n ↦ QMC.rankOneNode n z i.1 :=
    funext fun i ↦ rankOnePoint_eq_rankOneNode n z i.1
  rw [hP]
  exact QMC.shiftAvgWorstCaseErrorSq_rankOne_weightedAnchored hn hγ hc z

/-- Theorem 2.4 (Eq. (2.12), first line — unanchored case, general nonnegative weights):
Dick–Kuo–Sloan (2013, Lemma 5.5) shift-averaged squared worst-case error for a rank-one lattice
rule in the weighted unanchored Sobolev space (`β = 0`). -/
theorem dks13_shiftAvg_wce_rankOne_unanchored {n d : ℕ} (hn : 0 < n) {γ : Finset (Fin d) → ℝ}
    (hγ : ∀ ν, 0 ≤ γ ν) (z : Fin d → ℤ) :
    let hk := QMC.posSemidef_weightedUnanchoredKernel hγ
    let _ : RKHS ℝ hk.KolmogorovSpace (Fin d → ℝ) ℝ := hk.rkhs
    let hμ := hk.kernelMeanEmbedding (volume.restrict (QMC.unitCube d))
    let P : Fin n → Fin d → ℝ := fun i ↦ rankOnePoint n z i.1
    QMC.shiftAvgWorstCaseErrorSq hμ P =
      ∑ ν ∈ Finset.univ.erase (∅ : Finset (Fin d)),
        γ ν * ((n : ℝ)⁻¹ * ∑ k : Fin n,
          ∏ j ∈ ν, bernoulliFun 2 (Int.fract ((k.1 : ℝ) * (z j : ℝ) / (n : ℝ)))) := by
  intro hk _ hμ P
  have hP : P = fun i : Fin n ↦ QMC.rankOneNode n z i.1 :=
    funext fun i ↦ rankOnePoint_eq_rankOneNode n z i.1
  rw [hP]
  exact QMC.shiftAvgWorstCaseErrorSq_rankOne_weightedUnanchored hn hγ z

/-- Theorem 2.4 (Eq. (2.12), second line — product weights `γ_ν = ∏_{j ∈ ν} γ₁ j`):
both the anchored (`β = c^2 - c + 1 / 3`) and unanchored (`β = 0`, where `∏ (1 + γ₁ j · 0) = 1`)
closed product formulas hold when `γ` takes product-weight form. -/
theorem dks13_shiftAvg_wce_rankOne_productWeights {n d : ℕ} (hn : 0 < n) {γ₁ : Fin d → ℝ}
    (hγ₁ : ∀ j, 0 ≤ γ₁ j) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (z : Fin d → ℤ) :
    let γ : Finset (Fin d) → ℝ := fun ν ↦ ∏ j ∈ ν, γ₁ j
    let hk_anch := QMC.posSemidef_weightedAnchoredKernel
      (γ := γ) (fun _ ↦ Finset.prod_nonneg fun j _ ↦ hγ₁ j) c
    let hk_unanch := QMC.posSemidef_weightedUnanchoredKernel
      (γ := γ) (fun _ ↦ Finset.prod_nonneg fun j _ ↦ hγ₁ j)
    let _ : RKHS ℝ hk_anch.KolmogorovSpace (Fin d → ℝ) ℝ := hk_anch.rkhs
    let _ : RKHS ℝ hk_unanch.KolmogorovSpace (Fin d → ℝ) ℝ := hk_unanch.rkhs
    let hμ_anch := hk_anch.kernelMeanEmbedding (volume.restrict (QMC.unitCube d))
    let hμ_unanch := hk_unanch.kernelMeanEmbedding (volume.restrict (QMC.unitCube d))
    let P : Fin n → Fin d → ℝ := fun i ↦ rankOnePoint n z i.1
    QMC.shiftAvgWorstCaseErrorSq hμ_anch P =
        -(∏ j : Fin d, (1 + γ₁ j * QMC.anchoredWceConst c)) +
          (n : ℝ)⁻¹ * ∑ k : Fin n,
            ∏ j : Fin d, (1 + γ₁ j *
              (bernoulliFun 2 (Int.fract ((k.1 : ℝ) * (z j : ℝ) / (n : ℝ))) +
                QMC.anchoredWceConst c)) ∧
      QMC.shiftAvgWorstCaseErrorSq hμ_unanch P =
        -(∏ j : Fin d, (1 + γ₁ j * (0 : ℝ))) +
          (n : ℝ)⁻¹ * ∑ k : Fin n,
            ∏ j : Fin d, (1 + γ₁ j *
              (bernoulliFun 2 (Int.fract ((k.1 : ℝ) * (z j : ℝ) / (n : ℝ))) + 0)) := by
  intro γ hk_anch hk_unanch _ _ hμ_anch hμ_unanch P
  have hP : P = fun i : Fin n ↦ QMC.rankOneNode n z i.1 :=
    funext fun i ↦ rankOnePoint_eq_rankOneNode n z i.1
  have h := QMC.shiftAvgWorstCaseErrorSq_rankOne_productWeights hn hγ₁ hc z
  dsimp only at h
  rw [hP]
  simpa only [mul_zero, add_zero, Finset.prod_const_one] using h

/-- Counterexample showing the second line of Eq. (2.12) fails for non-product weights:
at `d = 2, n = 2, z = ![1, 1]` with `γ ∅ = γ {0} = γ {1} = 1` and `γ {0, 1} = 1 / 2`:
- in the unanchored space (`β = 0`), the true shift-averaged squared worst-case error is
  `53 / 576`, whereas the product-weight RHS with `γ_j = γ {j} = 1` equals `29 / 288 ≠ 53 / 576`;
- in the anchored space at `c = 0` (`β = 1 / 3`), the true value is `61 / 576`, whereas the
  product-weight RHS with `γ_j = γ {j} = 1` equals `37 / 288 ≠ 61 / 576`. -/
theorem counterexample_eq212_non_product_weights :
    let z : Fin 2 → ℤ := ![1, 1]
    let γ : Finset (Fin 2) → ℝ := fun ν ↦ if ν = Finset.univ then 1 / 2 else 1
    let hγ : ∀ ν, 0 ≤ γ ν := fun ν ↦ by dsimp [γ]; split_ifs <;> norm_num
    let hk_anch := QMC.posSemidef_weightedAnchoredKernel hγ 0
    let hk_unanch := QMC.posSemidef_weightedUnanchoredKernel hγ
    let _ : RKHS ℝ hk_anch.KolmogorovSpace (Fin 2 → ℝ) ℝ := hk_anch.rkhs
    let _ : RKHS ℝ hk_unanch.KolmogorovSpace (Fin 2 → ℝ) ℝ := hk_unanch.rkhs
    let hμ_anch := hk_anch.kernelMeanEmbedding (volume.restrict (QMC.unitCube 2))
    let hμ_unanch := hk_unanch.kernelMeanEmbedding (volume.restrict (QMC.unitCube 2))
    let P : Fin 2 → Fin 2 → ℝ := fun i ↦ rankOnePoint 2 z i.1
    (γ (Finset.univ : Finset (Fin 2)) ≠ γ {0} * γ {1}) ∧
      (QMC.shiftAvgWorstCaseErrorSq hμ_unanch P = 53 / 576 ∧
        -(∏ j : Fin 2, (1 + γ {j} * (0 : ℝ))) +
            (2 : ℝ)⁻¹ * ∑ k : Fin 2,
              ∏ j : Fin 2, (1 + γ {j} *
                (bernoulliFun 2 (Int.fract ((k.1 : ℝ) * (z j : ℝ) / (2 : ℝ))) + 0)) =
          29 / 288 ∧
        (53 / 576 : ℝ) ≠ 29 / 288) ∧
      (QMC.shiftAvgWorstCaseErrorSq hμ_anch P = 61 / 576 ∧
        -(∏ j : Fin 2, (1 + γ {j} * QMC.anchoredWceConst 0)) +
            (2 : ℝ)⁻¹ * ∑ k : Fin 2,
              ∏ j : Fin 2, (1 + γ {j} *
                (bernoulliFun 2 (Int.fract ((k.1 : ℝ) * (z j : ℝ) / (2 : ℝ))) +
                  QMC.anchoredWceConst 0)) =
          37 / 288 ∧
        (61 / 576 : ℝ) ≠ 37 / 288) := by
  intro z γ hγ hk_anch hk_unanch _ _ hμ_anch hμ_unanch P
  have hf0 : Int.fract ((0 : ℝ) * (1 : ℝ) / (2 : ℝ)) = 0 := by simp
  have hf1 : Int.fract ((1 : ℝ) * (1 : ℝ) / (2 : ℝ)) = 1 / 2 := by
    rw [one_mul, Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩]
  have hb0 : bernoulliFun 2 0 = 1 / 6 := by rw [bernoulliFun_two]; norm_num
  have hb1 : bernoulliFun 2 (1 / 2) = -(1 / 12) := by rw [bernoulliFun_two]; norm_num
  have hanc0 : QMC.anchoredWceConst 0 = 1 / 3 := by rw [QMC.anchoredWceConst_def]; norm_num
  have herase :
      (Finset.univ.erase (∅ : Finset (Fin 2))) = {({0} : Finset (Fin 2)), {1}, Finset.univ} := by
    decide
  have hγ_ne : γ (Finset.univ : Finset (Fin 2)) ≠ γ {0} * γ {1} := by
    have h0 : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
    have h1 : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
    simp only [γ, ↓reduceIte, h0, h1]
    norm_num
  have hmem0 : ({0} : Finset (Fin 2)) ∉ ({({1} : Finset (Fin 2)), Finset.univ} : Finset _) := by
    decide
  have hmem1 : ({1} : Finset (Fin 2)) ∉ ({(Finset.univ : Finset (Fin 2))} : Finset _) := by
    decide
  have hγ01 : γ ({0} : Finset (Fin 2)) = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have hγ11 : γ ({1} : Finset (Fin 2)) = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have hγu : γ (Finset.univ : Finset (Fin 2)) = 1 / 2 := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  refine ⟨hγ_ne, ⟨?_, ?_, by norm_num⟩, ⟨?_, ?_, by norm_num⟩⟩
  · rw [dks13_shiftAvg_wce_rankOne_unanchored (by decide) hγ z, herase,
      Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, Finset.prod_singleton, z, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_one, hf0, hf1, hb0, hb1, hγ01, hγ11, hγu]
    norm_num
  · simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, z, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, hf0, hf1, hb0,
      hb1, hγ01, hγ11]
    norm_num
  · rw [dks13_shiftAvg_wce_rankOne_anchored (by decide) hγ ⟨le_rfl, zero_le_one⟩ z, herase,
      Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, Finset.prod_singleton, Finset.card_singleton, show
        (Finset.univ : Finset (Fin 2)).card = 2 by decide, z, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_one, hf0, hf1, hb0, hb1, hanc0, hγ01, hγ11, hγu]
    norm_num
  · simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, z, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, hf0, hf1, hb0,
      hb1, hanc0, hγ01, hγ11]
    norm_num

end ShiftAvgAndSobolev

/-! ### 5. Section 2.2: Examples 1–3, CBC Erratum, and Figures 1–2 -/

section ExamplesAndFigures

/-- Example 1: Fibonacci generating vector `(1, F_k) ∈ ℤ^2` for `n = F_{k+1}`. -/
def fibonacciGenVec (k : ℕ) : Fin 2 → ℤ := ![1, (Nat.fib k : ℤ)]

/-- Definitional unfolding of `fibonacciGenVec`. -/
lemma fibonacciGenVec_def (k : ℕ) : fibonacciGenVec k = ![1, (Nat.fib k : ℤ)] := by rfl

/-- The Fibonacci generating vector `(1, F_k)` has `gcd = 1` with `F_{k+1}` and satisfies
`Nat.Coprime (Nat.fib k) (Nat.fib (k + 1))`. -/
theorem fibonacciLattice_coprime (k : ℕ) :
    IsCoprimeGenerator (Nat.fib (k + 1)) (fibonacciGenVec k) ∧
      Nat.Coprime (Nat.fib k) (Nat.fib (k + 1)) := by
  refine ⟨isCoprimeGenerator_of_eq_one (0 : Fin 2) rfl, Nat.fib_coprime_fib_succ k⟩

/-- Example 1: for every `k : ℕ`, `F_{k+1} > 0`, the `F_{k+1}` Fibonacci lattice
points in `[0, 1)^2` are pairwise distinct, and the integration lattice has cardinality `F_{k+1}`.
-/
theorem fibonacciLattice_card_and_inj (k : ℕ) :
    0 < Nat.fib (k + 1) ∧
      Function.Injective
        (fun j : Fin (Nat.fib (k + 1)) ↦ rankOnePoint (Nat.fib (k + 1)) (fibonacciGenVec k) j.1) ∧
      (QMC.latticeUnitPoints
        (QMC.rankOneSubgroup (Nat.fib (k + 1)) (fibonacciGenVec k))).card = Nat.fib (k + 1) := by
  have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.2 (Nat.succ_pos k)
  have hcop := (fibonacciLattice_coprime k).1
  exact ⟨hpos, rankOnePoint_injective_of_coprime hpos hcop,
    card_latticeUnitPoints_rankOneSubgroup hpos hcop⟩

/-- Example 2: modulo-`n` reduced Korobov generator `korobovModVec d n a`
satisfies `IsCoprimeGenerator n` whenever `0 < d` and `2 ≤ n`. -/
theorem isCoprimeGenerator_korobovModVec {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) (a : ℤ) :
    IsCoprimeGenerator n (korobovModVec d n a) := by
  refine isCoprimeGenerator_of_eq_one ⟨0, hd⟩ ?_
  rw [korobovModVec_apply, Fin.val_mk, pow_zero, Int.emod_eq_of_lt zero_le_one (by omega)]

/-- Example 2: for `1 ≤ a ≤ n - 1` with `gcd(a, n) = 1` (`0 < d`), every
component of `korobovModVec d n a` is coprime to `n`, all `n` Korobov points are distinct, and the
rank-one lattice has cardinality `n`. -/
theorem korobovLattice_card_and_inj {d n : ℕ} (hd : 0 < d) (hn : 2 ≤ n) {a : ℕ}
    (ha : a ∈ QMC.totientFinset n) :
    (∀ j : Fin d, Nat.Coprime ((korobovModVec d n (a : ℤ) j).natAbs) n) ∧
      Function.Injective
        (fun i : Fin n ↦ rankOnePoint n (korobovModVec d n (a : ℤ)) i.1) ∧
      (QMC.latticeUnitPoints (QMC.rankOneSubgroup n (korobovModVec d n (a : ℤ)))).card = n := by
  have hacop : Nat.Coprime a n := (QMC.mem_totientFinset.1 ha).2.2
  have hcomp : ∀ j : Fin d, Nat.Coprime ((korobovModVec d n (a : ℤ) j).natAbs) n := fun j ↦ by
    rw [korobovModVec_apply]
    have hpow : Nat.Coprime (a ^ (j : ℕ)) n := hacop.pow_left j.1
    have hn_pos : 0 < n := by omega
    have hmod_nonneg : 0 ≤ ((a : ℤ) ^ (j : ℕ)) % (n : ℤ) :=
      Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hn_pos.ne')
    have hcast : (((((a : ℤ) ^ (j : ℕ)) % (n : ℤ)).natAbs : ℕ) : ℤ) =
        ((a : ℤ) ^ (j : ℕ)) % (n : ℤ) := Int.natAbs_of_nonneg hmod_nonneg
    have hnat : ((a ^ (j : ℕ)) % n) = (((a : ℤ) ^ (j : ℕ)) % (n : ℤ)).natAbs := by
      exact_mod_cast (show (((a ^ (j : ℕ)) % n : ℕ) : ℤ) = ((a : ℤ) ^ (j : ℕ)) % (n : ℤ) by
        push_cast; rfl).trans hcast.symm
    rw [← hnat, Nat.Coprime, ← Nat.gcd_rec n (a ^ (j : ℕ))]
    exact hpow.symm.gcd_eq_one
  have hcop := isCoprimeGenerator_korobovModVec (d := d) hd hn (a : ℤ)
  exact ⟨hcomp, rankOnePoint_injective_of_coprime (by omega) hcop,
    card_latticeUnitPoints_rankOneSubgroup (by omega) hcop⟩

/-- Number of valid Korobov parameter choices `{a ∈ ℤ | 1 ≤ a ≤ n - 1 ∧ gcd(a, n) = 1}` is at
most `n - 1`, and for `2 ≤ n` equals `φ(n) ≤ n - 1`. -/
theorem card_korobovParamChoices_le (n d : ℕ) :
    (QMC.totientFinset n).card ≤ n - 1 ∧
      ((Finset.image (fun a : ℕ ↦ korobovModVec d n (a : ℤ)) (QMC.totientFinset n)).card ≤
        n - 1) ∧
      (2 ≤ n → (QMC.totientFinset n).card = Nat.totient n) := by
  have hsub : QMC.totientFinset n ⊆ Finset.Ico 1 n := by
    rw [QMC.totientFinset_def]
    exact Finset.filter_subset _ _
  have hle : (QMC.totientFinset n).card ≤ n - 1 := by
    calc
      (QMC.totientFinset n).card ≤ (Finset.Ico 1 n).card := Finset.card_le_card hsub
      _ = n - 1 := Nat.card_Ico 1 n
  refine ⟨hle, le_trans Finset.card_image_le hle, fun hn2 ↦ QMC.card_totientFinset hn2⟩

/-- Operation-count bound for searching over all valid Korobov parameters `a ∈ ℕ_n` via the
`(n - 1)`-term, `d`-factor formula Eq. (2.8): at most `(n - 1)^2 * d = O(d n^2)` factor
evaluations. -/
theorem korobov_search_eval_count_le (d n : ℕ) :
    (QMC.totientFinset n).card * ((n - 1) * d) ≤ (n - 1) ^ 2 * d := by
  have hle := (card_korobovParamChoices_le n d).1
  calc
    (QMC.totientFinset n).card * ((n - 1) * d)
        ≤ (n - 1) * ((n - 1) * d) := Nat.mul_le_mul_right _ hle
    _ = (n - 1) ^ 2 * d := by rw [sq, mul_assoc]

/-- The CBC search space `ℕ_n := {z ∈ ℤ : 1 ≤ z ≤ n - 1 ∧ gcd(z, n) = 1}`. -/
def cbcSearchSet (n : ℕ) : Finset ℤ :=
  (QMC.totientFinset n).image Nat.cast

/-- Definitional unfolding of `cbcSearchSet`. -/
lemma cbcSearchSet_def (n : ℕ) : cbcSearchSet n = (QMC.totientFinset n).image Nat.cast := by rfl

/-- Membership characterization of `cbcSearchSet n`. -/
@[simp, grind =]
lemma mem_cbcSearchSet {n : ℕ} {z : ℤ} :
    z ∈ cbcSearchSet n ↔ 1 ≤ z ∧ z ≤ (n : ℤ) - 1 ∧ Nat.Coprime z.natAbs n := by
  rw [cbcSearchSet_def, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h1, hlt, hcop⟩ := QMC.mem_totientFinset.1 ha
    refine ⟨by exact_mod_cast h1, by omega, by simpa using hcop⟩
  · rintro ⟨h1, hlt, hcop⟩
    refine ⟨z.toNat, QMC.mem_totientFinset.2 ⟨by omega, by omega, ?_⟩, ?_⟩
    · have hto : z.toNat = z.natAbs := by omega
      rwa [hto]
    · exact Int.toNat_of_nonneg (by omega)

/-- Exact cardinality of `cbcSearchSet n` for `2 ≤ n`: `(cbcSearchSet n).card = φ(n)`. -/
theorem card_cbcSearchSet {n : ℕ} (hn : 2 ≤ n) : (cbcSearchSet n).card = Nat.totient n := by
  rw [cbcSearchSet_def, Finset.card_image_of_injective _ Nat.cast_injective,
    QMC.card_totientFinset hn]

/-- Exact characterization of when `|ℕ_n| = n - 1` (`2 ≤ n`): this holds if and only if `n` is
prime (correcting the composite-`n` cardinality claim after Example 3). -/
theorem card_cbcSearchSet_eq_sub_one_iff {n : ℕ} (hn : 2 ≤ n) :
    (cbcSearchSet n).card = n - 1 ↔ Nat.Prime n := by
  rw [card_cbcSearchSet hn]
  exact Nat.totient_eq_iff_prime (by omega)

/-- Concrete composite counterexamples to `|ℕ_n| = n - 1`: `|ℕ_4| = 2 ≠ 3` and `|ℕ_81| = 54 ≠ 80`
(`n = 81` is the point count in Figures 1–2). -/
theorem counterexample_cbc_search_space_card :
    (cbcSearchSet 4).card = 2 ∧ (cbcSearchSet 4).card ≠ 4 - 1 ∧
      (cbcSearchSet 81).card = 54 ∧ (cbcSearchSet 81).card ≠ 81 - 1 := by
  have h4 : (cbcSearchSet 4).card = 2 := by decide
  have h81 : (cbcSearchSet 81).card = 54 := by decide
  exact ⟨h4, by omega, h81, by omega⟩

/-- Prefix projection of `z : Fin d → ℤ` onto `Fin m → ℤ` for `m ≤ d`. -/
def prefixVec {d : ℕ} (m : ℕ) (hm : m ≤ d) (z : Fin d → ℤ) : Fin m → ℤ :=
  fun j ↦ z ⟨j.1, lt_of_lt_of_le j.2 hm⟩

/-- Definitional unfolding of `prefixVec`. -/
lemma prefixVec_def {d : ℕ} (m : ℕ) (hm : m ≤ d) (z : Fin d → ℤ) :
    prefixVec m hm z = fun j ↦ z ⟨j.1, lt_of_lt_of_le j.2 hm⟩ := by
  rfl

/-- Component-by-component greedy generator prefix `greedyCbcVec n hn score m : Fin m → ℤ`
setting `z_0 = 1` and sequentially picking `z_{k+1} ∈ ℕ_n` minimizing `score (k + 2)` over all
candidates extending the `(k + 1)`-prefix. -/
noncomputable def greedyCbcVec (n : ℕ) (hn : 2 ≤ n)
    (score : ∀ s : ℕ, (Fin s → ℤ) → ℝ) : (m : ℕ) → Fin m → ℤ
  | 0 => Fin.elim0
  | 1 => fun _ ↦ 1
  | k + 2 =>
    let prev := greedyCbcVec n hn score (k + 1)
    let hmin := (QMC.totientFinset n).exists_min_image
      (fun c : ℕ ↦ score (k + 2) (Fin.snoc prev (c : ℤ)))
      (QMC.totientFinset_nonempty hn)
    Fin.snoc prev ((Classical.choose hmin : ℕ) : ℤ)

private lemma greedyCbcVec_snoc_step (n : ℕ) (hn : 2 ≤ n)
    (score : ∀ s : ℕ, (Fin s → ℤ) → ℝ) (k : ℕ) :
    greedyCbcVec n hn score (k + 2) =
      Fin.snoc (greedyCbcVec n hn score (k + 1))
        ((Classical.choose ((QMC.totientFinset n).exists_min_image
          (fun c : ℕ ↦ score (k + 2) (Fin.snoc (greedyCbcVec n hn score (k + 1)) (c : ℤ)))
          (QMC.totientFinset_nonempty hn)) : ℕ) : ℤ) := by
  rfl

private lemma prefixVec_snoc {m : ℕ} (v : Fin m → ℤ) (a : ℤ) :
    prefixVec m (Nat.le_succ m) (Fin.snoc v a) = v := by
  ext j
  rw [prefixVec_def]
  exact @Fin.snoc_castSucc m (fun _ ↦ ℤ) a v j

private lemma greedyCbcVec_prefix_stable (n : ℕ) (hn : 2 ≤ n)
    (score : ∀ s : ℕ, (Fin s → ℤ) → ℝ) :
    ∀ {m d : ℕ} (hm : m ≤ d), 1 ≤ m →
      prefixVec m hm (greedyCbcVec n hn score d) = greedyCbcVec n hn score m := by
  intro m d hm hm1
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · have hle : m ≤ d := Nat.lt_succ_iff.mp hlt
      have hd0 : d ≠ 0 := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
      have heq : prefixVec m hm (greedyCbcVec n hn score (k + 2)) =
          prefixVec m hle (prefixVec (k + 1) (Nat.le_succ (k + 1))
            (greedyCbcVec n hn score (k + 2))) := rfl
      rw [heq, greedyCbcVec_snoc_step, prefixVec_snoc]
      exact ih hle

/-- For `0 < d`, `greedyCbcVec` sets `z_0 = 1` (step `(i)` of Example 3). -/
theorem greedyCbcVec_zero {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (score : ∀ s : ℕ, (Fin s → ℤ) → ℝ) :
    greedyCbcVec n hn score d ⟨0, hd⟩ = 1 := by
  have h1 := greedyCbcVec_prefix_stable n hn score hd (le_refl 1)
  have hval := congr_fun h1 0
  simpa [prefixVec_def, greedyCbcVec] using hval

/-- Every entry of `greedyCbcVec` lies in `cbcSearchSet n`. -/
theorem greedyCbcVec_mem_cbcSearchSet (n : ℕ) (hn : 2 ≤ n)
    (score : ∀ s : ℕ, (Fin s → ℤ) → ℝ) :
    ∀ (d : ℕ) (j : Fin d), greedyCbcVec n hn score d j ∈ cbcSearchSet n := by
  intro d
  induction d with
  | zero => intro j; exact Fin.elim0 j
  | succ k ih =>
    rcases k with _ | m
    · intro j
      have hj : j = 0 := Fin.ext (by omega)
      subst hj
      simp only [greedyCbcVec, mem_cbcSearchSet]
      exact ⟨le_rfl, by omega, by simp⟩
    · intro j
      rw [greedyCbcVec_snoc_step]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_last]
        let hspec := Classical.choose_spec ((QMC.totientFinset n).exists_min_image
          (fun c : ℕ ↦ score (m + 2) (Fin.snoc (greedyCbcVec n hn score (m + 1)) (c : ℤ)))
          (QMC.totientFinset_nonempty hn))
        exact cbcSearchSet_def n ▸ Finset.mem_image_of_mem Nat.cast hspec.1
      · rw [Fin.snoc_castSucc]
        exact ih i

/-- Greedy step optimality of `greedyCbcVec`: at every step `k + 2 ≤ d`, the `(k + 2)`-prefix
minimizes `score (k + 2)` among all `c ∈ cbcSearchSet n`. -/
theorem greedyCbcVec_step_min {n d : ℕ} (hn : 2 ≤ n)
    (score : ∀ s : ℕ, (Fin s → ℤ) → ℝ) {k : ℕ} (hk : k + 2 ≤ d)
    {c : ℤ} (hc : c ∈ cbcSearchSet n) :
    score (k + 2) (prefixVec (k + 2) hk (greedyCbcVec n hn score d)) ≤
      score (k + 2) (Fin.snoc (prefixVec (k + 1) (by omega) (greedyCbcVec n hn score d)) c) := by
  rw [greedyCbcVec_prefix_stable n hn score hk (by omega),
    greedyCbcVec_prefix_stable n hn score (by omega) (by omega)]
  rw [greedyCbcVec_snoc_step]
  rw [cbcSearchSet_def, Finset.mem_image] at hc
  rcases hc with ⟨a, ha, rfl⟩
  exact (Classical.choose_spec ((QMC.totientFinset n).exists_min_image
    (fun c' : ℕ ↦ score (k + 2) (Fin.snoc (greedyCbcVec n hn score (k + 1)) (c' : ℤ)))
    (QMC.totientFinset_nonempty hn))).2 a ha

/-- Rank-one shift-averaged squared worst-case error objective in the `s`-dimensional weighted
anchored Sobolev space (`[E^{(sh)}_{n, s}(z)]^2`). -/
noncomputable def rankOneAnchoredWceSq (n s : ℕ) (γ : Finset (Fin s) → ℝ)
    (hγ : ∀ ν, 0 ≤ γ ν) (c : ℝ) (z : Fin s → ℤ) : ℝ :=
  let hk := QMC.posSemidef_weightedAnchoredKernel hγ c
  let _ : RKHS ℝ hk.KolmogorovSpace (Fin s → ℝ) ℝ := hk.rkhs
  let hμ := hk.kernelMeanEmbedding (volume.restrict (QMC.unitCube s))
  QMC.shiftAvgWorstCaseErrorSq hμ (fun i : Fin n ↦ rankOnePoint n z i.1)

/-- Rank-one shift-averaged squared worst-case error objective in the `s`-dimensional weighted
unanchored Sobolev space (`[E^{(sh)}_{n, s}(z)]^2`). -/
noncomputable def rankOneUnanchoredWceSq (n s : ℕ) (γ : Finset (Fin s) → ℝ)
    (hγ : ∀ ν, 0 ≤ γ ν) (z : Fin s → ℤ) : ℝ :=
  let hk := QMC.posSemidef_weightedUnanchoredKernel hγ
  let _ : RKHS ℝ hk.KolmogorovSpace (Fin s → ℝ) ℝ := hk.rkhs
  let hμ := hk.kernelMeanEmbedding (volume.restrict (QMC.unitCube s))
  QMC.shiftAvgWorstCaseErrorSq hμ (fun i : Fin n ↦ rankOnePoint n z i.1)

/-- Example 3: constructive greedy CBC generator in the weighted anchored Sobolev
space minimizing `[E^{(sh)}_{n, s}]^2` at each dimension step `s ≤ d`. -/
noncomputable def cbcSobolevAnchoredVec (n : ℕ) (hn : 2 ≤ n) (d : ℕ)
    (γ : ∀ s : ℕ, Finset (Fin s) → ℝ) (hγ : ∀ s ν, 0 ≤ γ s ν) (c : ℝ) : Fin d → ℤ :=
  greedyCbcVec n hn (fun s z ↦ rankOneAnchoredWceSq n s (γ s) (hγ s) c z) d

/-- Example 3: constructive greedy CBC generator in the weighted unanchored
Sobolev space minimizing `[E^{(sh)}_{n, s}]^2` at each dimension step `s ≤ d`. -/
noncomputable def cbcSobolevUnanchoredVec (n : ℕ) (hn : 2 ≤ n) (d : ℕ)
    (γ : ∀ s : ℕ, Finset (Fin s) → ℝ) (hγ : ∀ s ν, 0 ≤ γ s ν) : Fin d → ℤ :=
  greedyCbcVec n hn (fun s z ↦ rankOneUnanchoredWceSq n s (γ s) (hγ s) z) d

/-- Properties of `cbcSobolevAnchoredVec`: `z_0 = 1`, `z_j ∈ ℕ_n`, coprimality, and step-by-step
greedy minimization of `[E^{(sh)}_{n, k+2}]^2`. -/
theorem cbcSobolevAnchoredVec_spec {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (γ : ∀ s : ℕ, Finset (Fin s) → ℝ) (hγ : ∀ s ν, 0 ≤ γ s ν) (anchor : ℝ) :
    let z := cbcSobolevAnchoredVec n hn d γ hγ anchor
    z ⟨0, hd⟩ = 1 ∧
      (∀ j : Fin d, z j ∈ cbcSearchSet n) ∧
      IsCoprimeGenerator n z ∧
      (∀ {k : ℕ} (hk : k + 2 ≤ d) {c : ℤ}, c ∈ cbcSearchSet n →
        rankOneAnchoredWceSq n (k + 2) (γ (k + 2)) (hγ (k + 2)) anchor
          (prefixVec (k + 2) hk z) ≤
        rankOneAnchoredWceSq n (k + 2) (γ (k + 2)) (hγ (k + 2)) anchor
          (Fin.snoc (prefixVec (k + 1) (by omega) z) c)) := by
  intro z
  have hz0 : z ⟨0, hd⟩ = 1 := greedyCbcVec_zero hn hd _
  have hcop : IsCoprimeGenerator n z := isCoprimeGenerator_of_eq_one ⟨0, hd⟩ hz0
  exact ⟨hz0, greedyCbcVec_mem_cbcSearchSet n hn _ d, hcop, fun {k} hk {c} hc ↦
    greedyCbcVec_step_min hn _ hk hc⟩

/-- Properties of `cbcSobolevUnanchoredVec`: `z_0 = 1`, `z_j ∈ ℕ_n`, coprimality, and
step-by-step greedy minimization of `[E^{(sh)}_{n, k+2}]^2`. -/
theorem cbcSobolevUnanchoredVec_spec {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d)
    (γ : ∀ s : ℕ, Finset (Fin s) → ℝ) (hγ : ∀ s ν, 0 ≤ γ s ν) :
    let z := cbcSobolevUnanchoredVec n hn d γ hγ
    z ⟨0, hd⟩ = 1 ∧
      (∀ j : Fin d, z j ∈ cbcSearchSet n) ∧
      IsCoprimeGenerator n z ∧
      (∀ {k : ℕ} (hk : k + 2 ≤ d) {c : ℤ}, c ∈ cbcSearchSet n →
        rankOneUnanchoredWceSq n (k + 2) (γ (k + 2)) (hγ (k + 2))
          (prefixVec (k + 2) hk z) ≤
        rankOneUnanchoredWceSq n (k + 2) (γ (k + 2)) (hγ (k + 2))
          (Fin.snoc (prefixVec (k + 1) (by omega) z) c)) := by
  intro z
  have hz0 : z ⟨0, hd⟩ = 1 := greedyCbcVec_zero hn hd _
  have hcop : IsCoprimeGenerator n z := isCoprimeGenerator_of_eq_one ⟨0, hd⟩ hz0
  exact ⟨hz0, greedyCbcVec_mem_cbcSearchSet n hn _ d, hcop, fun {k} hk {c} hc ↦
    greedyCbcVec_step_min hn _ hk hc⟩

/-- Simultaneous lower and upper bounds on the Korobov lattice aliasing sum for the constructive
CBC vector `QMC.cbcKorobovGenVec n hn d α γ`. -/
theorem cbcKorobovRule_bounds {d n : ℕ} {α lam : ℝ} {γ : Finset (Fin d) → ℝ}
    (hd : 0 < d) (hn : 2 ≤ n) (hα : 1 / 2 < α) (hγ0 : γ ∅ = 1) (hγ : ∀ u, 0 < γ u)
    (hlam : lam ∈ Set.Ioc (1 / (2 * α)) 1) :
    let z := QMC.cbcKorobovGenVec n hn d α γ
    z ⟨0, hd⟩ = 1 ∧
      (∀ s : Fin d, z s ∈ cbcSearchSet n) ∧
      2 * QMC.realZeta (2 * α) * γ {⟨0, hd⟩} / (n : ℝ) ^ (2 * α) ≤
        QMC.latticeAliasingSum n (QMC.korobovWeight α γ) z ∧
      QMC.latticeAliasingSum n (QMC.korobovWeight α γ) z ≤
        (QMC.korobovTau α lam * (QMC.korobovC α γ lam) ^ 2 / (Nat.totient n : ℝ)) ^
          (1 / lam) := by
  intro z
  have hmem : ∀ s : Fin d, z s ∈ cbcSearchSet n := fun s ↦ by
    obtain ⟨c, hc, hcz⟩ := QMC.cbcKorobovGenVec_mem_totientFinset hn α γ s
    dsimp only [z]
    rw [hcz, cbcSearchSet_def]
    exact Finset.mem_image_of_mem Nat.cast hc
  have hb := QMC.korobov_cbc_bounds hd hn hα hγ0 hγ hlam
  exact ⟨QMC.cbcKorobovGenVec_zero hn hd α γ, hmem, hb.1, hb.2⟩

/-- Figure 1: the three 2D `81`-point lattices with generating vectors `(1, 2)`,
`(1, 4)`, and `(1, 7)` all have coprime generators and `81` distinct points in `[0, 1)^2`. -/
theorem fig1_lattice_properties :
    IsCoprimeGenerator 81 (![1, 2] : Fin 2 → ℤ) ∧
      IsCoprimeGenerator 81 (![1, 4] : Fin 2 → ℤ) ∧
      IsCoprimeGenerator 81 (![1, 7] : Fin 2 → ℤ) ∧
      ((Finset.univ : Finset (Fin 81)).image (fun j ↦ rankOnePoint 81 ![1, 2] j.1)).card = 81 ∧
      ((Finset.univ : Finset (Fin 81)).image (fun j ↦ rankOnePoint 81 ![1, 4] j.1)).card = 81 ∧
      ((Finset.univ : Finset (Fin 81)).image (fun j ↦ rankOnePoint 81 ![1, 7] j.1)).card = 81 ∧
      (QMC.latticeUnitPoints (QMC.rankOneSubgroup 81 (![1, 2] : Fin 2 → ℤ))).card = 81 ∧
      (QMC.latticeUnitPoints (QMC.rankOneSubgroup 81 (![1, 4] : Fin 2 → ℤ))).card = 81 ∧
      (QMC.latticeUnitPoints (QMC.rankOneSubgroup 81 (![1, 7] : Fin 2 → ℤ))).card = 81 := by
  have h2 := isCoprimeGenerator_korobovVec (d := 2) (n := 81) (by decide) 2
  have h4 := isCoprimeGenerator_korobovVec (d := 2) (n := 81) (by decide) 4
  have h7 := isCoprimeGenerator_korobovVec (d := 2) (n := 81) (by decide) 7
  have e2 : korobovVec 2 2 = ![1, 2] := by ext i; fin_cases i <;> simp [korobovVec_apply]
  have e4 : korobovVec 2 4 = ![1, 4] := by ext i; fin_cases i <;> simp [korobovVec_apply]
  have e7 : korobovVec 2 7 = ![1, 7] := by ext i; fin_cases i <;> simp [korobovVec_apply]
  rw [e2] at h2; rw [e4] at h4; rw [e7] at h7
  refine ⟨h2, h4, h7, ?_, ?_, ?_,
    card_latticeUnitPoints_rankOneSubgroup (by decide) h2,
    card_latticeUnitPoints_rankOneSubgroup (by decide) h4,
    card_latticeUnitPoints_rankOneSubgroup (by decide) h7⟩
  · rw [Finset.card_image_of_injective _ (rankOnePoint_injective_of_coprime (by decide) h2),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ (rankOnePoint_injective_of_coprime (by decide) h4),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ (rankOnePoint_injective_of_coprime (by decide) h7),
      Finset.card_univ, Fintype.card_fin]

/-- Figure 2: the three 3D `81`-point Korobov lattices with generating vectors
`(1, 2, 4)`, `(1, 4, 16)`, and `(1, 7, 49)` satisfy `Nat.Coprime a 81`, coprime generators, and
yield `81` distinct points in `[0, 1)^3`. -/
theorem fig2_lattice_properties :
    korobovVec 3 2 = ![1, 2, 4] ∧
      korobovVec 3 4 = ![1, 4, 16] ∧
      korobovVec 3 7 = ![1, 7, 49] ∧
      (2 ∈ QMC.totientFinset 81 ∧ 4 ∈ QMC.totientFinset 81 ∧ 7 ∈ QMC.totientFinset 81) ∧
      ((Finset.univ : Finset (Fin 81)).image
        (fun j ↦ rankOnePoint 81 ![1, 2, 4] j.1)).card = 81 ∧
      ((Finset.univ : Finset (Fin 81)).image
        (fun j ↦ rankOnePoint 81 ![1, 4, 16] j.1)).card = 81 ∧
      ((Finset.univ : Finset (Fin 81)).image
        (fun j ↦ rankOnePoint 81 ![1, 7, 49] j.1)).card = 81 ∧
      (QMC.latticeUnitPoints (QMC.rankOneSubgroup 81 (![1, 2, 4] : Fin 3 → ℤ))).card = 81 ∧
      (QMC.latticeUnitPoints (QMC.rankOneSubgroup 81 (![1, 4, 16] : Fin 3 → ℤ))).card = 81 ∧
      (QMC.latticeUnitPoints (QMC.rankOneSubgroup 81 (![1, 7, 49] : Fin 3 → ℤ))).card = 81 := by
  have e2 : korobovVec 3 2 = ![1, 2, 4] := by
    ext i; fin_cases i <;> simp [korobovVec_apply]
  have e4 : korobovVec 3 4 = ![1, 4, 16] := by
    ext i; fin_cases i <;> simp [korobovVec_apply]
  have e7 : korobovVec 3 7 = ![1, 7, 49] := by
    ext i; fin_cases i <;> simp [korobovVec_apply]
  have h2 := isCoprimeGenerator_korobovVec (d := 3) (n := 81) (by decide) 2
  have h4 := isCoprimeGenerator_korobovVec (d := 3) (n := 81) (by decide) 4
  have h7 := isCoprimeGenerator_korobovVec (d := 3) (n := 81) (by decide) 7
  rw [e2] at h2; rw [e4] at h4; rw [e7] at h7
  refine ⟨e2, e4, e7, ⟨by decide, by decide, by decide⟩, ?_, ?_, ?_,
    card_latticeUnitPoints_rankOneSubgroup (by decide) h2,
    card_latticeUnitPoints_rankOneSubgroup (by decide) h4,
    card_latticeUnitPoints_rankOneSubgroup (by decide) h7⟩
  · rw [Finset.card_image_of_injective _ (rankOnePoint_injective_of_coprime (by decide) h2),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ (rankOnePoint_injective_of_coprime (by decide) h4),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.card_image_of_injective _ (rankOnePoint_injective_of_coprime (by decide) h7),
      Finset.card_univ, Fintype.card_fin]

end ExamplesAndFigures

end Papers.arxiv_2404_08867
