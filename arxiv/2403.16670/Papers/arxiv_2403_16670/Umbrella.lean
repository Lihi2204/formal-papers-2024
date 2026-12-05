module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "Probabilistic
   bivariate Bell polynomials", arXiv:2403.16670, https://arxiv.org/abs/2403.16670. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RBell
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Papers.arxiv_2403_16670.AnalyticCalculus
public import Papers.arxiv_2403_16670.BivariateBell
public import Papers.arxiv_2403_16670.BivariateRBell
public import Papers.arxiv_2403_16670.ProbabilisticStirling

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Probabilistic Bivariate Bell Polynomials (`arXiv:2403.16670`)

Umbrella module exporting the formalization of Taekyun Kim and Dae San Kim,
*Probabilistic bivariate Bell polynomials* (`arXiv:2403.16670`, `2024-03-25`), together with
a non-degenerate intended-domain witness and compiling counterexamples for the typographical
discrepancies in the source preprint.

## Main declarations

- `Papers.arxiv_2403_16670.AnalyticCalculus`: iterated-derivative, formal-composition, falling
  Pochhammer, and `y → 0` limit tools.
- `Papers.arxiv_2403_16670.ProbabilisticStirling`: classical bivariate Bell and $r$-Bell
  polynomials, canonical `infinitePi` i.i.d. copy measure, probabilistic Stirling / $r$-Stirling
  numbers, probabilistic Bell / $r$-Bell polynomials, and MGF mixed-moment identities.
- `Papers.arxiv_2403_16670.BivariateBell`: `probBivarBell`, generating series, Theorem 2.1
  expansion, `Y = 1` / `y → 0` specializations, and Theorem 2.2 Spivey recurrence.
- `Papers.arxiv_2403_16670.BivariateRBell`: `probBivarRBell`, generating series, Theorem 2.3
  expansion, Theorems 2.4–2.5 bivariate $r$-Bell recurrences, and Theorems 2.6–2.7 univariate
  $r$-Bell limit recurrences with `Y = 1` reductions.
- `Papers.arxiv_2403_16670.uniformBoolMeasure`,
  `Papers.arxiv_2403_16670.scaledBernoulli`,
  `Papers.arxiv_2403_16670.exists_probBivarBell_intended_witness`: non-degenerate
  symmetric `{0, 2}` Bernoulli witness separating probabilistic bivariate Bell / $r$-Bell
  polynomials from their `Y = 1` classical counterparts and jointly inhabiting all paper hypotheses.
- `Papers.arxiv_2403_16670.erratum_rBell_limit_missing_sub_ne`,
  `Papers.arxiv_2403_16670.erratum_remark_after_thm27_lhs_ne`,
  `Papers.arxiv_2403_16670.erratum_remark_after_thm27_missing_multinomial_ne`:
  compiling counterexamples documenting the two source discrepancies in
  `README.md#formalization-notes`.

## Source correspondence

- `main.tex` (`arXiv:2403.16670`, `2024-03-25`).

## Formalization Notes

- Two typographical discrepancies in `main.tex` (lines 301 and 334–335) are documented in
  `README.md#formalization-notes` and refuted below; `rBellPoly_add_eq_sum_touchardBellPoly`
  proves the repaired `Y = 1` specialization of Theorem 2.7.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2403_16670

section NonVacuityWitness

/-- Uniform probability measure `(1/2) δ_true + (1/2) δ_false` on `Bool`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

/-- Definitional unfolding of `uniformBoolMeasure`. -/
theorem uniformBoolMeasure_def :
    uniformBoolMeasure = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false) := by
  unfold uniformBoolMeasure
  rfl

/-- `uniformBoolMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_uniformBoolMeasure : IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  rw [uniformBoolMeasure_def, smul_apply, add_apply, Measure.dirac_apply, Measure.dirac_apply]
  simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma integral_uniformBoolMeasure (f : Bool → ℝ) :
    ∫ b : Bool, f b ∂uniformBoolMeasure = (f true + f false) / 2 := by
  rw [uniformBoolMeasure_def, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Scaled Bernoulli random variable `Y : Bool → ℝ` taking values `2` (`true`) and `0` (`false`),
with mean `1` and second moment `2`. -/
def scaledBernoulli (b : Bool) : ℝ :=
  if b then 2 else 0

@[simp]
theorem scaledBernoulli_true : scaledBernoulli true = 2 := by
  unfold scaledBernoulli
  rfl

@[simp]
theorem scaledBernoulli_false : scaledBernoulli false = 0 := by
  unfold scaledBernoulli
  rfl

/-- Zero lies in the interior of `integrableExpSet scaledBernoulli uniformBoolMeasure`. -/
theorem zero_mem_interior_integrableExpSet_scaledBernoulli :
    0 ∈ interior (integrableExpSet scaledBernoulli uniformBoolMeasure) := by
  have huniv : integrableExpSet scaledBernoulli uniformBoolMeasure = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [uniformBoolMeasure_def]
    refine (Integrable.add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp))).smul_measure ?_
    simp
  simp [huniv]

/-- Evaluation of `probBivarBell` on `scaledBernoulli` at `(n, x, y) = (2, 1, 1)` equals `2`. -/
theorem probBivarBell_scaledBernoulli_two_one_one :
    probBivarBell scaledBernoulli uniformBoolMeasure 2 1 1 = 2 := by
  have hμ := isProbabilityMeasure_uniformBoolMeasure
  have heq : (fun t : ℝ ↦ (1 + (1 : ℝ) * (mgf scaledBernoulli uniformBoolMeasure t - 1)) ^
      (1 : ℝ)) = mgf scaledBernoulli uniformBoolMeasure := by
    ext t
    simp [Real.rpow_one]
  rw [probBivarBell_def, heq,
    iteratedDeriv_mgf_zero zero_mem_interior_integrableExpSet_scaledBernoulli]
  change ∫ b : Bool, scaledBernoulli b ^ 2 ∂uniformBoolMeasure = 2
  rw [integral_uniformBoolMeasure]
  norm_num

/-- Evaluation of `probBivarRBell` on `scaledBernoulli` at `(r, n, x, y) = (1, 2, 1, 1)` equals
`5`. -/
theorem probBivarRBell_scaledBernoulli_one_two_one_one :
    probBivarRBell scaledBernoulli uniformBoolMeasure 1 2 1 1 = 5 := by
  have hμ := isProbabilityMeasure_uniformBoolMeasure
  have hY := zero_mem_interior_integrableExpSet_scaledBernoulli
  have heq : (fun t : ℝ ↦ (1 + (1 : ℝ) * (mgf scaledBernoulli uniformBoolMeasure t - 1)) ^
      (1 : ℝ) * Real.exp ((1 : ℕ) * t)) =
      mgf scaledBernoulli uniformBoolMeasure * fun t : ℝ ↦ Real.exp ((1 : ℝ) * t) := by
    ext t
    simp [Real.rpow_one]
  rw [probBivarRBell_def, heq,
    iteratedDeriv_mul (analyticAt_mgf hY).contDiffAt (by fun_prop),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, iteratedDeriv_mgf_zero hY, iteratedDeriv_exp_const_mul_zero, one_pow, mul_one,
    pow_zero, pow_one]
  have hm0 : ∫ x : Bool, (1 : Bool → ℝ) x ∂uniformBoolMeasure = 1 := by
    rw [integral_uniformBoolMeasure]
    norm_num
  have hm1 : ∫ x : Bool, scaledBernoulli x ∂uniformBoolMeasure = 1 := by
    rw [integral_uniformBoolMeasure]
    norm_num
  have hm2 : ∫ x : Bool, (scaledBernoulli ^ 2) x ∂uniformBoolMeasure = 2 := by
    change ∫ x : Bool, scaledBernoulli x ^ 2 ∂uniformBoolMeasure = 2
    rw [integral_uniformBoolMeasure]
    norm_num
  rw [hm0, hm1, hm2]
  norm_num

/-- Non-degenerate intended-domain joint-satisfiability and separation witness: `scaledBernoulli`
on `(Bool, uniformBoolMeasure)` paired with the canonical i.i.d. copy sequence on
`(ℕ → ℝ, copyMeasure scaledBernoulli uniformBoolMeasure)` satisfies every standing hypothesis of
the paper and differs from the classical `Y = 1` bivariate Bell and $r$-Bell polynomials. -/
theorem exists_probBivarBell_intended_witness :
    IsProbabilityMeasure uniformBoolMeasure ∧
    0 ∈ interior (integrableExpSet scaledBernoulli uniformBoolMeasure) ∧
    iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j)
      (copyMeasure scaledBernoulli uniformBoolMeasure) ∧
    (∀ j : ℕ, IdentDistrib (fun ω : ℕ → ℝ ↦ ω j) scaledBernoulli
      (copyMeasure scaledBernoulli uniformBoolMeasure) uniformBoolMeasure) ∧
    probBivarBell scaledBernoulli uniformBoolMeasure 2 1 1 ≠ bivarBell 2 1 1 ∧
    probBivarRBell scaledBernoulli uniformBoolMeasure 1 2 1 1 ≠ bivarRBell 1 2 1 1 := by
  have hμ := isProbabilityMeasure_uniformBoolMeasure
  refine ⟨hμ, zero_mem_interior_integrableExpSet_scaledBernoulli,
    iIndepFun_eval_copyMeasure, ?_, ?_, ?_⟩
  · intro j
    exact identDistrib_eval_copyMeasure Measurable.of_discrete.aemeasurable j
  · rw [probBivarBell_scaledBernoulli_two_one_one, bivarBell_one_right]
    norm_num
  · rw [probBivarRBell_scaledBernoulli_one_two_one_one, bivarRBell_one_right]
    norm_num

end NonVacuityWitness

section ErrataCounterexamples

private lemma bell_two_eq : (2 : ℕ).bell = 2 := by
  rw [Nat.bell_succ]
  have hIic : Finset.Iic 1 = {0, 1} := by decide
  rw [hIic, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Nat.bell_zero, Nat.bell_one]

/-- Counterexample for the intermediate limit step in the derivation of the first univariate
$r$-Bell recurrence (`README.md#formalization-notes` §1): at `Y = 1`, `r = 1`, `m = 0`, `n = 1`,
`x = 1`,
`lim_{y → 0} \phi_{m+n}^Y(x/y, y) = 1`, whereas `\phi_{m+n, r}^Y(x) = 2 ≠ 1`. -/
theorem erratum_rBell_limit_missing_sub_ne :
    Tendsto (fun y : ℝ ↦
      probBivarBell (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) (0 + 1) (1 / y) y)
      (𝓝[≠] 0) (𝓝 1) ∧
    probRBell (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 1 (0 + 1) 1 = 2 ∧
    (1 : ℝ) ≠ 2 := by
  have hlim := tendsto_probBivarBell_div_zero
    (zero_mem_interior_integrableExpSet_const (1 : ℝ) (Measure.dirac ())) (0 + 1) 1
  have hbell : probBell (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) (0 + 1) 1 = 1 := by
    rw [probBell_const_one, zero_add, Combinatorics.touchardBellPoly_one]
    simp [Nat.bell_one]
  have hrbell : probRBell (fun _ : Unit ↦ (1 : ℝ)) (Measure.dirac ()) 1 (0 + 1) 1 = 2 := by
    rw [probRBell_const_one, zero_add, Combinatorics.rBellPoly_one, Nat.rBell_one_left, bell_two_eq]
    norm_num
  rw [hbell] at hlim
  exact ⟨hlim, hrbell, by norm_num⟩

/-- Counterexample for the missing `, r` subscript on the LHS of the `Y = 1` specialization of
the second univariate $r$-Bell recurrence (`README.md#formalization-notes` §2a): at `r = 1`,
`m = 0`, `n = 1`, `x = 1`,
`\phi_{m+n}(x) = 1 ≠ 2 = \phi_{m+n, r}(x)`. -/
theorem erratum_remark_after_thm27_lhs_ne :
    Combinatorics.touchardBellPoly (0 + 1) (1 : ℝ) ≠ Combinatorics.rBellPoly 1 (0 + 1) (1 : ℝ) := by
  rw [zero_add, Combinatorics.touchardBellPoly_one, Combinatorics.rBellPoly_one,
    Nat.rBell_one_left, Nat.bell_one, bell_two_eq]
  norm_num

/-- Counterexample for the omitted multinomial coefficient `\binom{j}{l_1, \dots, l_k}` in the
middle expression of the `Y = 1` specialization of the second univariate $r$-Bell recurrence
(`README.md#formalization-notes` §2b): even at `r = 0`, taking `m = 2`, `n = 0`, `x = 1` gives LHS
`2` versus `3 / 2`
when `\binom{j}{l_1, \dots, l_k}` is omitted. -/
theorem erratum_remark_after_thm27_missing_multinomial_ne :
    Combinatorics.rBellPoly 0 (2 + 0) (1 : ℝ) ≠
      ∑ i ∈ Finset.range (0 + 1), ∑ k ∈ Finset.range (2 + 1),
        (Nat.choose 0 i : ℝ) * (1 : ℝ) ^ k * Combinatorics.touchardBellPoly i 1 *
          (k ! : ℝ)⁻¹ *
          ∑ j ∈ Finset.Icc k 2,
            (Nat.choose 2 j : ℝ) *
              ∑ _l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                  (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
                (0 : ℝ) ^ (2 - j) * ((k : ℝ) + (0 : ℝ)) ^ (0 - i) := by
  have hLHS : Combinatorics.rBellPoly 0 (2 + 0) (1 : ℝ) = 2 := by
    rw [add_zero, Combinatorics.rBellPoly_zero_left, Combinatorics.touchardBellPoly_one,
      bell_two_eq]
    norm_num
  have hcard1 :
      ((Finset.piAntidiag (Finset.univ : Finset (Fin 1)) 2).filter
        (fun l ↦ ∀ a : Fin 1, 1 ≤ l a)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨fun _ ↦ 2, ?_⟩
    ext l
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true,
      and_true, Finset.mem_singleton, funext_iff, Fin.forall_fin_one]
    simp only [Fin.sum_univ_one]
    constructor
    · intro h; omega
    · intro h; exact ⟨h, by omega⟩
  have hcard2 :
      ((Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2).filter
        (fun l ↦ ∀ a : Fin 2, 1 ≤ l a)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨fun _ ↦ 1, ?_⟩
    ext l
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true,
      and_true, Finset.mem_singleton, funext_iff, Fin.forall_fin_two]
    simp only [Fin.sum_univ_two]
    constructor
    · rintro ⟨hsum, h0, h1⟩
      omega
    · rintro ⟨h0, h1⟩
      exact ⟨by omega, by omega, by omega⟩
  have hRHS :
      (∑ i ∈ Finset.range (0 + 1), ∑ k ∈ Finset.range (2 + 1),
        (Nat.choose 0 i : ℝ) * (1 : ℝ) ^ k * Combinatorics.touchardBellPoly i 1 *
          (k ! : ℝ)⁻¹ *
          ∑ j ∈ Finset.Icc k 2,
            (Nat.choose 2 j : ℝ) *
              ∑ _l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) j).filter
                  (fun l ↦ ∀ a : Fin k, 1 ≤ l a),
                (0 : ℝ) ^ (2 - j) * ((k : ℝ) + (0 : ℝ)) ^ (0 - i)) = 3 / 2 := by
    rw [Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Combinatorics.touchardBellPoly_zero,
      mul_one, tsub_zero, pow_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 :
        (∑ j ∈ Finset.Icc 0 2, (Nat.choose 2 j : ℝ) *
          ∑ _l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin 0)) j).filter
              (fun l ↦ ∀ a : Fin 0, 1 ≤ l a), (0 : ℝ) ^ (2 - j)) = 0 := by
      have hIcc : Finset.Icc 0 2 = {0, 1, 2} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [Finset.piAntidiag_empty_of_ne_zero]
    have h1 :
        (∑ j ∈ Finset.Icc 1 2, (Nat.choose 2 j : ℝ) *
          ∑ _l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin 1)) j).filter
              (fun l ↦ ∀ a : Fin 1, 1 ≤ l a), (0 : ℝ) ^ (2 - j)) = 1 := by
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Nat.choose_one_right, Nat.choose_self, Nat.cast_ofNat, Nat.cast_one, one_mul,
        show 2 - 1 = 1 by decide, pow_one, Finset.sum_const, nsmul_eq_mul, mul_zero,
        tsub_self, pow_zero, mul_one, zero_add]
      rw [hcard1, Nat.cast_one]
    have h2 :
        (∑ j ∈ Finset.Icc 2 2, (Nat.choose 2 j : ℝ) *
          ∑ _l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin 2)) j).filter
              (fun l ↦ ∀ a : Fin 2, 1 ≤ l a), (0 : ℝ) ^ (2 - j)) = 1 := by
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
        tsub_self, pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard2, Nat.cast_one]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, inv_one, one_pow, mul_one, h0, h1, h2]
    norm_num
  rw [hLHS, hRHS]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2403_16670
