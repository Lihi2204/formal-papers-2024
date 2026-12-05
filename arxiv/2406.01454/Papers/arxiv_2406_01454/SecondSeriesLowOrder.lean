module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Edery, "Two types of series
   expansions valid at strong coupling", arXiv:2406.01454 (v1),
   https://arxiv.org/abs/2406.01454, DOI: https://doi.org/10.1007/JHEP09(2024)063. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01454.HypergeometricGenerating
public import Papers.arxiv_2406_01454.SecondSeriesConvergence

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Low-Order Analytical Terms of the Second (Strong-Coupling) Series

Formalization of Sections 6.1, 6.2, 6.3, and eq. (`A1B2`) of Section 6.4.3 of Ariel Edery,
*Two types of series expansions valid at strong coupling* (`arXiv:2406.01454v1`), proven under
standard Lean axioms:

1. A general tuple-expansion and quartic-moment-ratio reduction connecting
   `opA_iter_opB_iter_generatingFunctional_zero_eq_integral` and `monomial_expectation_eq_prod`
   to finite sums over index tuples (`tupleExp`,
   `monomial_even_expectation_eq_generatingFunctional`,
   `opA_iter_opB_iter_generatingFunctional_zero_eq_tuple_sum`).
2. Section 6.1 (First Order): exact evaluation of `opA Z 0`, `opB Z 0`, `opQ Z 0`, the first-order
   partial sum `secondSeriesPartial_one`, and the numerical check
   `secondSeriesPartial_one_N4_unit` at `N = 4`, `m = ω = ħ = T = 1`.
3. Section 6.2 (Second Order): diagonal and off-diagonal sums `opA_sq_diag_sum`,
   `opA_sq_offdiag_sum`, the exact nearest-neighbor sum `opB_sq_sum_exact` together with
   `order2B_discrepancy_counterexample` documenting the factor-of-`4` typo in eq. (`Order2B`) of
   the source while confirming `opB_sq_generatingFunctional_zero`,
   `opQ_two_generatingFunctional_zero`, and `secondSeriesPartial_two`.
4. Section 6.3 (Third Order) and eq. (`A1B2`): individual `opA^3` and `opA opB^2` combinatorial
   case sums (`opA_cube_case1_sum`, `opA_cube_case2_sum`, `opA_cube_case3_sum`,
   `opA_opB_sq_case1`, `opA_opB_sq_case2`), combined operator evaluations
   (`opA_cube_generatingFunctional_zero`, `opA_opB_sq_generatingFunctional_zero`),
   `opQ_three_generatingFunctional_zero`, and `secondSeriesPartial_three`.
-/

public section

namespace Papers.arxiv_2406_01454

open MeasureTheory

/-! ### 1. Moment Ratios, Monomial Expectations, and Tuple-Sum Expansion -/

@[simp]
theorem quarticMomentRatio_zero : quarticMomentRatio 0 = 1 := by
  rw [quarticMomentRatio_def]; simp

theorem quarticMomentRatio_one :
    quarticMomentRatio 1 = Real.Gamma (3 / 4) / (4 * Real.Gamma (5 / 4)) := by
  rw [quarticMomentRatio_eq_div]; norm_num

theorem quarticMomentRatio_two : quarticMomentRatio 2 = 1 / 4 := by
  rw [quarticMomentRatio_eq_div]
  have hg : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  norm_num; field_simp

theorem quarticMomentRatio_three :
    quarticMomentRatio 3 = Real.Gamma (7 / 4) / (4 * Real.Gamma (5 / 4)) := by
  rw [quarticMomentRatio_eq_div]; norm_num

theorem generatingFunctional_zero_eq_pow (N : ℕ) (α : ℝ) :
    generatingFunctional N α 0 = (quarticGenIntegral α 0) ^ (N - 1) := by
  rw [generatingFunctional_eq_prod]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integrable_monomial_mul_exp_quartic {M : ℕ} {α : ℝ} (hα : 0 < α)
    (e : Fin M → ℕ) :
    Integrable (fun x : Fin M → ℝ ↦
      (∏ i : Fin M, (x i) ^ (e i)) * Real.exp (-α * ∑ i : Fin M, (x i) ^ 4)) := by
  have hfun : (fun x : Fin M → ℝ ↦
      (∏ i : Fin M, (x i) ^ (e i)) * Real.exp (-α * ∑ i : Fin M, (x i) ^ 4)) =
      fun x : Fin M → ℝ ↦ ∏ i : Fin M, ((x i) ^ (e i) * Real.exp (-α * (x i) ^ 4)) := by
    ext x; rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
  rw [hfun, MeasureTheory.volume_pi]
  refine Integrable.fintype_prod (μ := fun _ : Fin M ↦ (volume : Measure ℝ))
    (f := fun i t ↦ t ^ (e i) * Real.exp (-α * t ^ 4)) fun i ↦ ?_
  simpa using integrable_pow_mul_exp_neg_quartic_add_linear hα 0 (e i)

private lemma polyBound_prod_pow {M : ℕ} (e : Fin M → ℕ) :
    ∃ (C : ℝ) (d : ℕ), ∀ x : Fin M → ℝ,
      |∏ j : Fin M, (x j) ^ (e j)| ≤ C * ∏ j : Fin M, (1 + |x j|) ^ d := by
  refine ⟨1, ∑ j : Fin M, e j, fun x ↦ ?_⟩
  rw [one_mul, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦ ?_
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg (x j)])
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)))

private lemma partialCoord_iter_prod_exp_quartic {M : ℕ} {α : ℝ} (hα : 0 < α)
    (i : Fin M) (k : ℕ) (e : Fin M → ℕ) (J : Fin M → ℝ) :
    (partialCoord i)^[k]
      (fun K ↦ ∫ x : Fin M → ℝ,
        (∏ j : Fin M, (x j) ^ (e j)) *
          Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) + ∑ j : Fin M, K j * x j)) J =
      ∫ x : Fin M → ℝ,
        (∏ j : Fin M, (x j) ^ (Function.update e i (e i + k) j)) *
          Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) + ∑ j : Fin M, J j * x j) := by
  induction k generalizing e J with
  | zero => simp [Function.update_eq_self]
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show (partialCoord i)^[k] (fun K ↦ ∫ x : Fin M → ℝ, (∏ j : Fin M, (x j) ^ (e j)) *
        Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) + ∑ j : Fin M, K j * x j)) =
        fun K ↦ ∫ x : Fin M → ℝ, (∏ j : Fin M, (x j) ^ (Function.update e i (e i + k) j)) *
          Real.exp (-α * (∑ j : Fin M, (x j) ^ 4) + ∑ j : Fin M, K j * x j) from
        funext fun K ↦ ih e K,
      partialCoord_integral_exp_quartic hα (by fun_prop) (polyBound_prod_pow _) i J]
    congr 1; ext x; congr 1
    have hsplit : ∀ f : Fin M → ℕ,
        ∏ j : Fin M, (x j) ^ (f j) = (x i) ^ (f i) * ∏ j ∈ Finset.univ.erase i, (x j) ^ (f j) :=
      fun f ↦ (Finset.mul_prod_erase Finset.univ (fun j ↦ (x j) ^ (f j))
        (Finset.mem_univ i)).symm
    rw [hsplit (Function.update e i (e i + (k + 1))), hsplit (Function.update e i (e i + k))]
    simp only [Function.update_self]
    have hrest : ∏ j ∈ Finset.univ.erase i, (x j) ^ (Function.update e i (e i + (k + 1)) j) =
        ∏ j ∈ Finset.univ.erase i, (x j) ^ (Function.update e i (e i + k) j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
          Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, show e i + (k + 1) = (e i + k) + 1 by omega, pow_succ]; ring

private lemma partialCoord_iter_generatingFunctional_zero {N : ℕ} {α : ℝ} (hα : 0 < α)
    (i : Fin (N - 1)) (k : ℕ) :
    (partialCoord i)^[k] (generatingFunctional N α) 0 =
      ∫ x : Fin (N - 1) → ℝ,
        (x i) ^ k * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4) := by
  let e0 : Fin (N - 1) → ℕ := fun _ ↦ 0
  have hgen : generatingFunctional N α =
      fun K ↦ ∫ x : Fin (N - 1) → ℝ,
        (∏ j : Fin (N - 1), (x j) ^ (e0 j)) *
          Real.exp (-α * (∑ j : Fin (N - 1), (x j) ^ 4) + ∑ j : Fin (N - 1), K j * x j) := by
    ext K; simp [generatingFunctional_def, e0]
  rw [hgen, partialCoord_iter_prod_exp_quartic hα i k e0 0]
  simp only [e0, Pi.zero_apply, zero_add, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1; ext x; congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (x j) ^ (Function.update e0 i k j))
    (Finset.mem_univ i), Function.update_self,
    Finset.prod_eq_one fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), pow_zero],
    mul_one]

/-- Evaluation of an even-power monomial expectation in terms of `generatingFunctional` and
`quarticMomentRatio`. -/
theorem monomial_even_expectation_eq_generatingFunctional {N : ℕ} {α : ℝ} (hα : 0 < α)
    (c : Fin (N - 1) → ℕ) :
    ∫ x : Fin (N - 1) → ℝ,
        (∏ i : Fin (N - 1), (x i) ^ (2 * c i)) *
          Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4) =
      generatingFunctional N α 0 * α ^ (-(((∑ i : Fin (N - 1), c i : ℕ) : ℝ) / 2)) *
        ∏ i : Fin (N - 1), quarticMomentRatio (c i) := by
  rw [monomial_expectation_eq_prod hα (fun i ↦ 2 * c i)]
  have heven : ∀ i : Fin (N - 1),
      (if Even (2 * c i) then quarticMoment α (2 * c i / 2) else 0) =
        quarticGenIntegral α 0 * α ^ (-((c i : ℝ) / 2)) * quarticMomentRatio (c i) := by
    intro i
    rw [ite_eq_left (even_two_mul (c i)), show 2 * c i / 2 = c i by omega,
      quarticMoment_eq_ratio hα]
    ring
  simp_rw [heven, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← generatingFunctional_zero_eq_pow N α]
  have hrpow : ∏ i : Fin (N - 1), α ^ (-((c i : ℝ) / 2)) =
      α ^ (-(((∑ i : Fin (N - 1), c i : ℕ) : ℝ) / 2)) := by
    rw [← Real.rpow_sum_of_pos hα]
    congr 1
    simp only [Finset.sum_neg_distrib, ← Finset.sum_div]; push_cast; rfl
  rw [hrpow]

private lemma prod_quarticMomentRatio_subset {M : ℕ} {c : Fin M → ℕ} {s : Finset (Fin M)}
    (hs : ∀ k : Fin M, k ∉ s → c k = 0) :
    ∏ k : Fin M, quarticMomentRatio (c k) = ∏ k ∈ s, quarticMomentRatio (c k) :=
  (Finset.prod_subset (Finset.subset_univ s) fun k _ hks ↦ by
    rw [hs k hks, quarticMomentRatio_zero]).symm

private lemma prod_pow_two_mul_subset {M : ℕ} (x : Fin M → ℝ) {c : Fin M → ℕ} {s : Finset (Fin M)}
    (hs : ∀ k : Fin M, k ∉ s → c k = 0) :
    ∏ k : Fin M, (x k) ^ (2 * c k) = ∏ k ∈ s, (x k) ^ (2 * c k) :=
  (Finset.prod_subset (Finset.subset_univ s) fun k _ hks ↦ by
    rw [hs k hks, mul_zero, pow_zero]).symm

private lemma sum_subset_of_outside_zero {M : ℕ} {c : Fin M → ℕ} {s : Finset (Fin M)}
    (hs : ∀ k : Fin M, k ∉ s → c k = 0) :
    ∑ k : Fin M, c k = ∑ k ∈ s, c k :=
  (Finset.sum_subset (Finset.subset_univ s) fun k _ hks ↦ hs k hks).symm

/-- Left lattice endpoint `j` of the nearest-neighbor bond `(j, j + 1)` in `Fin (N - 1)`. -/
def leftAdj {N : ℕ} (j : Fin (N - 2)) : Fin (N - 1) :=
  ⟨j.val, by omega⟩

/-- Right lattice endpoint `j + 1` of the nearest-neighbor bond `(j, j + 1)` in `Fin (N - 1)`. -/
def rightAdj {N : ℕ} (j : Fin (N - 2)) : Fin (N - 1) :=
  ⟨j.val + 1, by omega⟩

private lemma rightAdj_ne_leftAdj {N : ℕ} (j : Fin (N - 2)) : rightAdj j ≠ leftAdj j := by
  intro h; have hv := congrArg Fin.val h; dsimp [rightAdj, leftAdj] at hv; omega

private lemma leftAdj_injective {N : ℕ} : Function.Injective (@leftAdj N) := by
  intro j₁ j₂ h; ext; have hv := congrArg Fin.val h; dsimp [leftAdj] at hv; exact hv

/-- The coordinate exponent vector induced by a tuple `f : Fin p → Fin (N - 1)` of diagonal
second-derivative positions from `opA^p` and a tuple `g : Fin q → Fin (N - 2)` of neighbor
cross-derivative positions from `opB^q`. -/
def tupleExp (N p q : ℕ) (f : Fin p → Fin (N - 1)) (g : Fin q → Fin (N - 2))
    (k : Fin (N - 1)) : ℕ :=
  2 * (Finset.univ.filter fun r : Fin p ↦ f r = k).card +
    (Finset.univ.filter fun s : Fin q ↦ rightAdj (g s) = k).card +
    (Finset.univ.filter fun s : Fin q ↦ leftAdj (g s) = k).card

/-- Unfolding lemma for `tupleExp`. -/
theorem tupleExp_def (N p q : ℕ) (f : Fin p → Fin (N - 1)) (g : Fin q → Fin (N - 2))
    (k : Fin (N - 1)) :
    tupleExp N p q f g k =
      2 * (Finset.univ.filter fun r : Fin p ↦ f r = k).card +
        (Finset.univ.filter fun s : Fin q ↦ rightAdj (g s) = k).card +
        (Finset.univ.filter fun s : Fin q ↦ leftAdj (g s) = k).card := by rfl

private lemma sum_tupleExp (N p q : ℕ) (f : Fin p → Fin (N - 1)) (g : Fin q → Fin (N - 2)) :
    ∑ k : Fin (N - 1), tupleExp N p q f g k = 2 * p + 2 * q := by
  simp_rw [tupleExp_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hf : ∑ k : Fin (N - 1), (Finset.univ.filter fun r : Fin p ↦ f r = k).card = p := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin p)))
        (t := (Finset.univ : Finset (Fin (N - 1)))) (f := f)
        (fun _ _ ↦ Finset.mem_univ _)).symm
  have hgR : ∑ k : Fin (N - 1),
      (Finset.univ.filter fun s : Fin q ↦ rightAdj (g s) = k).card = q := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin q)))
        (t := (Finset.univ : Finset (Fin (N - 1)))) (f := fun s ↦ rightAdj (g s))
        (fun _ _ ↦ Finset.mem_univ _)).symm
  have hgL : ∑ k : Fin (N - 1),
      (Finset.univ.filter fun s : Fin q ↦ leftAdj (g s) = k).card = q := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin q)))
        (t := (Finset.univ : Finset (Fin (N - 1)))) (f := fun s ↦ leftAdj (g s))
        (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [hf, hgR, hgL]; ring

private lemma prod_pow_tupleExp (N p q : ℕ) (f : Fin p → Fin (N - 1))
    (g : Fin q → Fin (N - 2)) (x : Fin (N - 1) → ℝ) :
    ∏ k : Fin (N - 1), (x k) ^ (tupleExp N p q f g k) =
      (∏ r : Fin p, (x (f r)) ^ 2) *
        (∏ s : Fin q, x (rightAdj (g s)) * x (leftAdj (g s))) := by
  simp_rw [tupleExp_def, pow_add, Finset.prod_mul_distrib]
  have hfib : ∀ {ι : Type} [Fintype ι] (φ : ι → Fin (N - 1)) (u : Fin (N - 1) → ℝ),
      ∏ k : Fin (N - 1), (u k) ^ (Finset.univ.filter fun r : ι ↦ φ r = k).card =
        ∏ r : ι, u (φ r) := by
    intro ι _ φ u
    have h1 : ∏ r : ι, u (φ r) =
        ∏ k : Fin (N - 1), ∏ _r ∈ Finset.univ.filter (fun r : ι ↦ φ r = k), u k := by
      simpa using (Finset.prod_fiberwise_of_maps_to' (s := (Finset.univ : Finset ι))
        (t := (Finset.univ : Finset (Fin (N - 1)))) (g := φ) (fun _ _ ↦ Finset.mem_univ _) u).symm
    rw [h1]; refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [Finset.prod_const]
  have hf := hfib f (fun k ↦ (x k) ^ 2)
  simp_rw [← pow_mul] at hf
  rw [hf, hfib (fun s ↦ rightAdj (g s)) x, hfib (fun s ↦ leftAdj (g s)) x,
    mul_assoc, ← Finset.prod_mul_distrib]

/-- Tuple-sum expansion of `((opA N ω ε)^[p] ((opB N)^[q] (generatingFunctional N α))) 0`
connecting `opA_iter_opB_iter_generatingFunctional_zero_eq_integral` and
`monomial_expectation_eq_prod` to finite sums over index tuples. -/
theorem opA_iter_opB_iter_generatingFunctional_zero_eq_tuple_sum
    (N : ℕ) {ω ε α : ℝ} (hα : 0 < α) (p q : ℕ) :
    ((opA N ω ε)^[p] ((opB N)^[q] (generatingFunctional N α))) 0 =
      (2 + ω ^ 2 * ε ^ 2) ^ p * (-2 : ℝ) ^ q *
        generatingFunctional N α 0 * α ^ (-(((p + q : ℕ) : ℝ) / 2)) *
        ∑ f : Fin p → Fin (N - 1), ∑ g : Fin q → Fin (N - 2),
          ∏ k : Fin (N - 1),
            (if Even (tupleExp N p q f g k) then
              quarticMomentRatio (tupleExp N p q f g k / 2)
            else 0) := by
  classical
  rw [opA_iter_opB_iter_generatingFunctional_zero_eq_integral N hα p q]
  have hexpand : ∀ x : Fin (N - 1) → ℝ,
      (∑ i : Fin (N - 1), (x i) ^ 2) ^ p *
        (∑ i : Fin (N - 2), x ⟨i.val + 1, by omega⟩ * x ⟨i.val, by omega⟩) ^ q *
        Real.exp (-α * ∑ i : Fin (N - 1), (x i) ^ 4) =
      ∑ f : Fin p → Fin (N - 1), ∑ g : Fin q → Fin (N - 2),
        (∏ k : Fin (N - 1), (x k) ^ (tupleExp N p q f g k)) *
          Real.exp (-α * ∑ k : Fin (N - 1), (x k) ^ 4) := by
    intro x
    rw [Finset.sum_pow', Fintype.piFinset_univ, Finset.sum_pow', Fintype.piFinset_univ,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
    rw [prod_pow_tupleExp]; rfl
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun f _ ↦
      integrable_finsetSum _ fun g _ ↦ integrable_monomial_mul_exp_quartic hα _]
  have hinner : ∀ f : Fin p → Fin (N - 1),
      ∫ x : Fin (N - 1) → ℝ,
        ∑ g : Fin q → Fin (N - 2),
          (∏ k : Fin (N - 1), (x k) ^ (tupleExp N p q f g k)) *
            Real.exp (-α * ∑ k : Fin (N - 1), (x k) ^ 4) =
      ∑ g : Fin q → Fin (N - 2),
        generatingFunctional N α 0 * α ^ (-(((p + q : ℕ) : ℝ) / 2)) *
          ∏ k : Fin (N - 1),
            (if Even (tupleExp N p q f g k) then
              quarticMomentRatio (tupleExp N p q f g k / 2)
            else 0) := by
    intro f
    rw [integral_finsetSum _ fun g _ ↦ integrable_monomial_mul_exp_quartic hα _]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [monomial_expectation_eq_prod hα (tupleExp N p q f g)]
    by_cases he : ∀ k : Fin (N - 1), Even (tupleExp N p q f g k)
    · have hhalf : 2 * ∑ k : Fin (N - 1), (tupleExp N p q f g k / 2) = 2 * p + 2 * q := by
        rw [Finset.mul_sum, ← sum_tupleExp N p q f g]
        exact Finset.sum_congr rfl fun k _ ↦ by rcases he k with ⟨m, hm⟩; omega
      have hsum_c : ∑ k : Fin (N - 1), (tupleExp N p q f g k / 2) = p + q := by omega
      have hsub := monomial_even_expectation_eq_generatingFunctional (N := N) hα
        (fun k ↦ tupleExp N p q f g k / 2)
      rw [monomial_expectation_eq_prod hα] at hsub
      have heq1 : (∏ i : Fin (N - 1),
          if Even (tupleExp N p q f g i) then
            quarticMoment α (tupleExp N p q f g i / 2) else 0) =
          ∏ i : Fin (N - 1),
            if Even (2 * (tupleExp N p q f g i / 2)) then
              quarticMoment α (2 * (tupleExp N p q f g i / 2) / 2) else 0 := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rcases he k with ⟨m, hm⟩; rw [hm, show 2 * ((m + m) / 2) = m + m by omega]
      have heq2 : (∏ i : Fin (N - 1),
          if Even (tupleExp N p q f g i) then
            quarticMomentRatio (tupleExp N p q f g i / 2) else 0) =
          ∏ i : Fin (N - 1), quarticMomentRatio (tupleExp N p q f g i / 2) :=
        Finset.prod_congr rfl fun k _ ↦ ite_eq_left (he k)
      rw [heq1, hsub, hsum_c, heq2]
    · push Not at he; rcases he with ⟨k₀, hk₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right (Nat.not_even_iff_odd.mpr hk₀)),
        Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right (Nat.not_even_iff_odd.mpr hk₀)),
        mul_zero]
  simp_rw [hinner, ← Finset.mul_sum]; ring

/-! ### 2. Cast, Monomial, Combinatorial, and Real-Power Helpers -/

private lemma nat_cast_sub_one {N : ℕ} (hN : 1 ≤ N) : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
  rw [Nat.cast_sub hN, Nat.cast_one]

private lemma nat_cast_sub_two {N : ℕ} (hN : 2 ≤ N) : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
  rw [Nat.cast_sub hN]; norm_num

private lemma nat_cast_mul_sub_two_three (N : ℕ) (hN : 2 ≤ N) :
    (((N - 2) * (N - 3) : ℕ) : ℝ) = ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
  rcases le_or_gt 3 N with hN3 | hN3
  · push_cast [Nat.cast_sub hN, Nat.cast_sub hN3]; norm_num
  · interval_cases N; norm_num

private lemma nat_cast_mul_sub_one_two_three (N : ℕ) (hN : 2 ≤ N) :
    (((N - 1) * (N - 2) * (N - 3) : ℕ) : ℝ) =
      ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
  rcases le_or_gt 3 N with hN3 | hN3
  · push_cast [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hN, Nat.cast_sub hN3]; norm_num
  · interval_cases N; norm_num

private lemma card_filter_ne_one {M : ℕ} (i : Fin M) :
    (Finset.univ.filter (· ≠ i)).card = M - 1 := by
  have h : Finset.univ.filter (· ≠ i) = Finset.univ.erase i := by ext j; simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

private lemma card_filter_ne_two {M : ℕ} {i₁ i₂ : Fin M} (h21 : i₂ ≠ i₁) :
    ((Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂)).card = M - 2 := by
  have h : (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂) =
      (Finset.univ.erase i₁).erase i₂ := by ext j; simp [and_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h21, Finset.mem_univ i₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
  omega

private lemma rpow_neg_half_div {ħ ε lam : ℝ} (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (lam * ε / ħ) ^ (-(1 / 2 : ℝ)) =
      (1 / lam ^ (1 / 2 : ℝ)) * (ħ ^ (1 / 2 : ℝ) / ε ^ (1 / 2 : ℝ)) := by
  have hα : 0 < lam * ε / ħ := by positivity
  rw [Real.rpow_neg hα.le, Real.div_rpow (by positivity) hħ.le, Real.mul_rpow hlam.le hε.le]
  field_simp

private lemma rpow_neg_three_halves_div {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (lam * ε / ħ) ^ (-((3 : ℕ) : ℝ) / 2) = (ħ / (ε * lam)) ^ (3 / 2 : ℝ) := by
  have h1 : -((3 : ℕ) : ℝ) / 2 = -(3 / 2 : ℝ) := by norm_num
  have hα : 0 < lam * ε / ħ := by positivity
  rw [h1, Real.rpow_neg hα.le, ← Real.inv_rpow hα.le, inv_div]
  congr 1; ring

private lemma rpow_three_halves_split {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (ħ / (ε * lam)) ^ (3 / 2 : ℝ) = (ħ / ε) ^ (3 / 2 : ℝ) * (1 / lam ^ (3 / 2 : ℝ)) := by
  rw [show ħ / (ε * lam) = (ħ / ε) * lam⁻¹ by ring, Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow hlam.le]
  ring

private lemma rpow_half_mul_self {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← Real.rpow_add hx]; norm_num

private lemma rpow_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]

private lemma rpow_nine_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (9 / 2 : ℝ) = x ^ 3 * x ^ (3 / 2 : ℝ) := by
  rw [show (9 / 2 : ℝ) = 3 + 3 / 2 by norm_num, Real.rpow_add hx,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma rpow_four_one_fourth : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
  have h1 : ((4 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (Real.sqrt 2) ^ 4 := by
    rw [← Real.rpow_natCast ((4 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  exact pow_left_inj₀ (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg 2)
    (by norm_num) |>.mp h1

private lemma rpow_quarter_three_halves : (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 := by
  have h1 : ((1 / 4 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (1 / 8 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((1 / 4 : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact pow_left_inj₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num) |>.mp h1

private lemma integrable_sq_mul_sq_exp {M : ℕ} {α : ℝ} (hα : 0 < α) (i₁ i₂ : Fin M) :
    Integrable (fun x : Fin M → ℝ ↦
      (x i₁) ^ 2 * (x i₂) ^ 2 * Real.exp (-α * ∑ j : Fin M, (x j) ^ 4)) := by
  refine (integrable_monomial_mul_exp_quartic hα
    (fun j ↦ (if j = i₁ then 2 else 0) + (if j = i₂ then 2 else 0))).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hprod : ∀ j : Fin M, (x j) ^ ((if j = i₁ then 2 else 0) + (if j = i₂ then 2 else 0)) =
      (x j) ^ (if j = i₁ then 2 else 0) * (x j) ^ (if j = i₂ then 2 else 0) :=
    fun j ↦ by simp [pow_add]
  have hsingle : ∀ a : Fin M, ∏ j : Fin M, (x j) ^ (if j = a then 2 else 0) = (x a) ^ 2 :=
    fun a ↦ by
      rw [Finset.prod_eq_single a (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ a) h)]; simp
  simp_rw [hprod, Finset.prod_mul_distrib, hsingle]

private lemma integrable_triple_sq_exp {M : ℕ} {α : ℝ} (hα : 0 < α) (i₁ i₂ i₃ : Fin M) :
    Integrable (fun x : Fin M → ℝ ↦
      (x i₁) ^ 2 * (x i₂) ^ 2 * (x i₃) ^ 2 * Real.exp (-α * ∑ j : Fin M, (x j) ^ 4)) := by
  refine (integrable_monomial_mul_exp_quartic hα
    (fun j ↦ (if j = i₁ then 2 else 0) + (if j = i₂ then 2 else 0) +
      (if j = i₃ then 2 else 0))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  have hprod : ∀ j : Fin M,
      (x j) ^ ((if j = i₁ then 2 else 0) + (if j = i₂ then 2 else 0) +
        (if j = i₃ then 2 else 0)) =
      (x j) ^ (if j = i₁ then 2 else 0) * (x j) ^ (if j = i₂ then 2 else 0) *
        (x j) ^ (if j = i₃ then 2 else 0) := fun j ↦ by simp [pow_add]
  simp_rw [hprod, Finset.prod_mul_distrib]
  have hsingle : ∀ a : Fin M, ∏ j : Fin M, (x j) ^ (if j = a then 2 else 0) = (x a) ^ 2 :=
    fun a ↦ by
      rw [Finset.prod_eq_single a (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ a) h)]; simp
  rw [hsingle i₁, hsingle i₂, hsingle i₃]

private lemma integral_single_pow_even_eq {N : ℕ} {α : ℝ} (hα : 0 < α) (i : Fin (N - 1)) (m : ℕ) :
    ∫ x : Fin (N - 1) → ℝ, (x i) ^ (2 * m) * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4) =
      generatingFunctional N α 0 * α ^ (-((m : ℝ) / 2)) * quarticMomentRatio m := by
  let c : Fin (N - 1) → ℕ := fun k ↦ if k = i then m else 0
  have hs : ∀ k : Fin (N - 1), k ∉ ({i} : Finset (Fin (N - 1))) → c k = 0 := fun k hk ↦ by
    rw [Finset.mem_singleton] at hk; simp [c, hk]
  have hint : (fun x : Fin (N - 1) → ℝ ↦
      (x i) ^ (2 * m) * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      fun x : Fin (N - 1) → ℝ ↦
        (∏ k : Fin (N - 1), (x k) ^ (2 * c k)) * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4) := by
    ext x; rw [prod_pow_two_mul_subset x hs, Finset.prod_singleton]; simp [c]
  rw [hint, monomial_even_expectation_eq_generatingFunctional hα c,
    sum_subset_of_outside_zero hs, Finset.sum_singleton,
    prod_quarticMomentRatio_subset hs, Finset.prod_singleton]
  simp [c]

private lemma integral_pair_pow_even_eq {N : ℕ} {α : ℝ} (hα : 0 < α)
    {i₁ i₂ : Fin (N - 1)} (hne : i₁ ≠ i₂) (m₁ m₂ : ℕ) :
    ∫ x : Fin (N - 1) → ℝ,
        (x i₁) ^ (2 * m₁) * (x i₂) ^ (2 * m₂) * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4) =
      generatingFunctional N α 0 * α ^ (-(((m₁ + m₂ : ℕ) : ℝ) / 2)) *
        quarticMomentRatio m₁ * quarticMomentRatio m₂ := by
  let c : Fin (N - 1) → ℕ := fun k ↦ if k = i₁ then m₁ else if k = i₂ then m₂ else 0
  have hs : ∀ k : Fin (N - 1), k ∉ ({i₁, i₂} : Finset (Fin (N - 1))) → c k = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [c, hk.1, hk.2]
  have hint : (fun x : Fin (N - 1) → ℝ ↦
      (x i₁) ^ (2 * m₁) * (x i₂) ^ (2 * m₂) * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      fun x : Fin (N - 1) → ℝ ↦
        (∏ k : Fin (N - 1), (x k) ^ (2 * c k)) * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4) := by
    ext x; rw [prod_pow_two_mul_subset x hs, Finset.prod_pair hne]; simp [c, hne.symm]
  rw [hint, monomial_even_expectation_eq_generatingFunctional hα c,
    sum_subset_of_outside_zero hs, Finset.sum_pair hne,
    prod_quarticMomentRatio_subset hs, Finset.prod_pair hne]
  simp only [c, ↓reduceIte, hne.symm]; ring

private lemma integral_pow_four_eq {N : ℕ} {α : ℝ} (hα : 0 < α) (i : Fin (N - 1)) :
    ∫ x : Fin (N - 1) → ℝ, (x i) ^ 4 * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4) =
      generatingFunctional N α 0 * (1 / (4 * α)) := by
  refine (integral_single_pow_even_eq hα i 2).trans ?_
  simp only [quarticMomentRatio_two]; norm_num; rw [Real.rpow_neg_one]; ring

private lemma integral_sq_mul_sq_eq {N : ℕ} {α : ℝ} (hα : 0 < α)
    {i₁ i₂ : Fin (N - 1)} (hne : i₁ ≠ i₂) :
    ∫ x : Fin (N - 1) → ℝ,
        (x i₁) ^ 2 * (x i₂) ^ 2 * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4) =
      generatingFunctional N α 0 * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 *
        (1 / (16 * α)) := by
  refine (integral_pair_pow_even_eq hα hne 1 1).trans ?_
  simp only [quarticMomentRatio_one]; norm_num; rw [Real.rpow_neg_one]; ring

private lemma integral_pow_six_eq {N : ℕ} {α : ℝ} (hα : 0 < α) (i : Fin (N - 1)) :
    ∫ x : Fin (N - 1) → ℝ, (x i) ^ 6 * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4) =
      generatingFunctional N α 0 * (1 / 4) *
        (Real.Gamma (7 / 4) / Real.Gamma (5 / 4)) * α ^ (-(3 / 2 : ℝ)) := by
  refine (integral_single_pow_even_eq hα i 3).trans ?_
  simp only [quarticMomentRatio_three]; norm_num; ring

private lemma integral_pow_four_mul_sq_eq {N : ℕ} {α : ℝ} (hα : 0 < α)
    {i₁ i₂ : Fin (N - 1)} (hne : i₁ ≠ i₂) :
    ∫ x : Fin (N - 1) → ℝ,
        (x i₁) ^ 4 * (x i₂) ^ 2 * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4) =
      generatingFunctional N α 0 * (1 / 16) *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) * α ^ (-(3 / 2 : ℝ)) := by
  refine (integral_pair_pow_even_eq hα hne 2 1).trans ?_
  simp only [quarticMomentRatio_two, quarticMomentRatio_one]; norm_num; ring

private lemma integral_sq_mul_sq_mul_sq_eq {N : ℕ} {α : ℝ} (hα : 0 < α)
    {i₁ i₂ i₃ : Fin (N - 1)} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    ∫ x : Fin (N - 1) → ℝ,
        (x i₁) ^ 2 * (x i₂) ^ 2 * (x i₃) ^ 2 * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4) =
      generatingFunctional N α 0 * (1 / 64) *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 3 * α ^ (-(3 / 2 : ℝ)) := by
  let c : Fin (N - 1) → ℕ :=
    fun k ↦ if k = i₁ then 1 else if k = i₂ then 1 else if k = i₃ then 1 else 0
  have hs : ∀ k : Fin (N - 1), k ∉ ({i₁, i₂, i₃} : Finset (Fin (N - 1))) → c k = 0 := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [c, hk.1, hk.2.1, hk.2.2]
  have h1_not_23 : i₁ ∉ ({i₂, i₃} : Finset (Fin (N - 1))) := by simp [h12, h13]
  have hint : (fun x : Fin (N - 1) → ℝ ↦
      (x i₁) ^ 2 * (x i₂) ^ 2 * (x i₃) ^ 2 * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      fun x : Fin (N - 1) → ℝ ↦
        (∏ k : Fin (N - 1), (x k) ^ (2 * c k)) * Real.exp (-α * ∑ j : Fin (N - 1), (x j) ^ 4) := by
    ext x
    rw [prod_pow_two_mul_subset x hs, Finset.prod_insert h1_not_23, Finset.prod_pair h23]
    simp [c, h12.symm, h13.symm, h23.symm]; ring
  rw [hint, monomial_even_expectation_eq_generatingFunctional hα c,
    sum_subset_of_outside_zero hs, Finset.sum_insert h1_not_23, Finset.sum_pair h23,
    prod_quarticMomentRatio_subset hs, Finset.prod_insert h1_not_23, Finset.prod_pair h23]
  simp only [c, ↓reduceIte, h12.symm, h13.symm, h23.symm, quarticMomentRatio_one]
  norm_num; ring

private lemma sum_cube_split {M : ℕ} (a : Fin M → ℝ) :
    (∑ i : Fin M, a i) ^ 3 =
      (∑ i : Fin M, a i ^ 3) +
      (∑ i₁ : Fin M, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁), 3 * (a i₁ ^ 2 * a i₂)) +
      (∑ i₁ : Fin M, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        ∑ i₃ ∈ (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂), a i₁ * a i₂ * a i₃) := by
  have h3 : (∑ i : Fin M, a i) ^ 3 =
      ∑ i₁ : Fin M, ∑ i₂ : Fin M, ∑ i₃ : Fin M, a i₁ * a i₂ * a i₃ := by
    rw [pow_succ, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [Finset.sum_comm]
  have hinner3 : ∀ (i₁ i₂ : Fin M),
      (∑ i₃ : Fin M, a i₁ * a i₂ * a i₃) =
      if i₁ = i₂ then
        a i₁ ^ 3 + ∑ i₃ ∈ Finset.univ.filter (· ≠ i₁), a i₁ ^ 2 * a i₃
      else
        a i₁ ^ 2 * a i₂ + a i₂ ^ 2 * a i₁ +
          ∑ i₃ ∈ (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂), a i₁ * a i₂ * a i₃ := by
    intro i₁ i₂
    split_ifs with h12
    · subst h12
      have herase1 : Finset.univ.erase i₁ = Finset.univ.filter (· ≠ i₁) := by ext j; simp
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), herase1]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · have herase2 : (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂) =
          (Finset.univ.erase i₁).erase i₂ := by ext j; simp [and_comm]
      have hmem2 : i₂ ∈ Finset.univ.erase i₁ :=
        Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ i₂⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ _ hmem2, herase2]
      ring
  rw [h3]; simp_rw [hinner3]
  have hinner2 : ∀ i₁ : Fin M,
      (∑ i₂ : Fin M, if i₁ = i₂ then
        a i₁ ^ 3 + ∑ i₃ ∈ Finset.univ.filter (· ≠ i₁), a i₁ ^ 2 * a i₃
      else
        a i₁ ^ 2 * a i₂ + a i₂ ^ 2 * a i₁ +
          ∑ i₃ ∈ (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂), a i₁ * a i₂ * a i₃) =
      a i₁ ^ 3 +
        (∑ i₂ ∈ Finset.univ.filter (· ≠ i₁), 2 * (a i₁ ^ 2 * a i₂)) +
        (∑ i₂ ∈ Finset.univ.filter (· ≠ i₁), a i₂ ^ 2 * a i₁) +
        (∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
          ∑ i₃ ∈ (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂), a i₁ * a i₂ * a i₃) := by
    intro i₁
    have herase : Finset.univ.erase i₁ = Finset.univ.filter (· ≠ i₁) := by ext j; simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), ite_eq_left rfl, herase]
    have hrest : (∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        if i₁ = i₂ then a i₁ ^ 3 + ∑ i₃ ∈ Finset.univ.filter (· ≠ i₁), a i₁ ^ 2 * a i₃
        else a i₁ ^ 2 * a i₂ + a i₂ ^ 2 * a i₁ +
          ∑ i₃ ∈ (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂), a i₁ * a i₂ * a i₃) =
        ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
          (a i₁ ^ 2 * a i₂ + a i₂ ^ 2 * a i₁ +
            ∑ i₃ ∈ (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂), a i₁ * a i₂ * a i₃) :=
      Finset.sum_congr rfl fun i₂ hi₂ ↦ ite_eq_right (Ne.symm (Finset.mem_filter.mp hi₂).2)
    rw [hrest, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h2x : (∑ i₃ ∈ Finset.univ.filter (· ≠ i₁), a i₁ ^ 2 * a i₃) +
        (∑ i₂ ∈ Finset.univ.filter (· ≠ i₁), a i₁ ^ 2 * a i₂) =
        ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁), 2 * (a i₁ ^ 2 * a i₂) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i₂ _ ↦ by ring
    linarith [h2x]
  simp_rw [hinner2, Finset.sum_add_distrib]
  have hswap : (∑ i₁ : Fin M, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁), a i₂ ^ 2 * a i₁) =
      ∑ i₁ : Fin M, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁), a i₁ ^ 2 * a i₂ := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    by_cases h12 : i₁ = i₂ <;> simp [h12, Ne.symm]
  rw [hswap]; congr 1
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i₂ _ ↦ by ring

private lemma sum_fin2_diag {M : ℕ} (f : Fin M → ℝ) :
    (∑ g : Fin 2 → Fin M, if g 0 = g 1 then f (g 0) else 0) = ∑ j : Fin M, f j := by
  have hpair : (∑ g : Fin 2 → Fin M, if g 0 = g 1 then f (g 0) else 0) =
      ∑ p : Fin M × Fin M, if p.1 = p.2 then f p.1 else 0 :=
    (Finset.sum_bij (fun p _ ↦ ![p.1, p.2]) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1))
      (fun g _ ↦ ⟨(g 0, g 1), Finset.mem_univ _, funext fun s ↦ by fin_cases s <;> rfl⟩)
      (fun _ _ ↦ by simp)).symm
  rw [hpair, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j (fun j' _ hj' ↦ ite_eq_right (Ne.symm hj'))
    (fun h ↦ absurd (Finset.mem_univ j) h), ite_eq_left rfl]

private lemma card_fin2_diag_eq {M : ℕ} (g : Fin 2 → Fin M) (hg : g 0 = g 1) (y : Fin M) :
    (Finset.univ.filter fun s : Fin 2 ↦ g s = y).card = if g 0 = y then 2 else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_two, ← hg]; split_ifs <;> norm_num

private lemma card_fin2_offdiag_left {M : ℕ} (g : Fin 2 → Fin M) (hg : g 0 ≠ g 1) :
    (Finset.univ.filter fun s : Fin 2 ↦ g s = g 0).card = 1 := by
  rw [Finset.card_filter, Fin.sum_univ_two, ite_eq_left rfl, ite_eq_right hg.symm]

private lemma card_fin2_offdiag_right {M : ℕ} (g : Fin 2 → Fin M) (hg : g 0 ≠ g 1) :
    (Finset.univ.filter fun s : Fin 2 ↦ g s = g 1).card = 1 := by
  rw [Finset.card_filter, Fin.sum_univ_two, ite_eq_right hg, ite_eq_left rfl]

private lemma card_fin2_offdiag_other {M : ℕ} (g : Fin 2 → Fin M) {y : Fin M}
    (hy0 : g 0 ≠ y) (hy1 : g 1 ≠ y) :
    (Finset.univ.filter fun s : Fin 2 ↦ g s = y).card = 0 := by
  rw [Finset.card_filter, Fin.sum_univ_two, ite_eq_right hy0, ite_eq_right hy1]

private lemma exists_odd_two_bonds {N : ℕ} (g : Fin 2 → Fin (N - 2)) (hg : g 0 ≠ g 1) :
    ∃ k₀ : Fin (N - 1),
      Odd ((Finset.univ.filter fun s : Fin 2 ↦ rightAdj (g s) = k₀).card +
        (Finset.univ.filter fun s : Fin 2 ↦ leftAdj (g s) = k₀).card) := by
  by_cases hlt : (g 0).val < (g 1).val
  · refine ⟨leftAdj (g 0), ?_⟩
    have h2 : rightAdj (g 1) ≠ leftAdj (g 0) :=
      fun h ↦ by have hv := congrArg Fin.val h; dsimp [rightAdj, leftAdj] at hv; omega
    have h3 : leftAdj (g 1) ≠ leftAdj (g 0) := fun h ↦ hg (leftAdj_injective h.symm)
    rw [card_fin2_offdiag_other (fun s ↦ rightAdj (g s)) (rightAdj_ne_leftAdj (g 0)) h2,
      card_fin2_offdiag_left (fun s ↦ leftAdj (g s)) (fun h ↦ h3 h.symm)]; decide
  · have hgt : (g 1).val < (g 0).val := by
      have hne : (g 0).val ≠ (g 1).val := fun hv ↦ hg (Fin.ext hv); omega
    refine ⟨leftAdj (g 1), ?_⟩
    have h1 : rightAdj (g 0) ≠ leftAdj (g 1) :=
      fun h ↦ by have hv := congrArg Fin.val h; dsimp [rightAdj, leftAdj] at hv; omega
    have h3 : leftAdj (g 0) ≠ leftAdj (g 1) := fun h ↦ hg (leftAdj_injective h)
    rw [card_fin2_offdiag_other (fun s ↦ rightAdj (g s)) h1 (rightAdj_ne_leftAdj (g 1)),
      card_fin2_offdiag_right (fun s ↦ leftAdj (g s)) h3]; decide

private lemma card_avoid_bond {N : ℕ} (j : Fin (N - 2)) :
    (Finset.univ.filter
      (fun i₁ : Fin (N - 1) ↦ i₁.val ≠ j.val + 1 ∧ i₁.val ≠ j.val)).card = N - 3 := by
  have hset : (Finset.univ.filter
      (fun i₁ : Fin (N - 1) ↦ i₁.val ≠ j.val + 1 ∧ i₁.val ≠ j.val)) =
      (Finset.univ.erase (rightAdj j)).erase (leftAdj j) := by
    ext i₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      rightAdj, leftAdj]
    exact ⟨fun ⟨hR, hL⟩ ↦ ⟨fun h ↦ hL (congrArg Fin.val h),
        fun h ↦ hR (congrArg Fin.val h), trivial⟩,
      fun ⟨hL, hR, _⟩ ↦ ⟨fun h ↦ hR (Fin.ext h), fun h ↦ hL (Fin.ext h)⟩⟩
  rw [hset, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨(rightAdj_ne_leftAdj j).symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-! ### 3. Section 6.1 — First-Order Result -/

/-- Exact evaluation of `Â Z[J]|_{J=0}` for `N ≥ 2` and `α > 0`. -/
theorem opA_generatingFunctional_zero (N : ℕ) (hN : 2 ≤ N) {ω ε α : ℝ} (hα : 0 < α) :
    opA N ω ε (generatingFunctional N α) 0 =
      (2 + ω ^ 2 * ε ^ 2) * ((N : ℝ) - 1) * generatingFunctional N α 0 *
        (Real.Gamma (3 / 4) / (4 * Real.Gamma (5 / 4))) * α ^ (-(1 / 2 : ℝ)) := by
  have hstep :=
    opA_iter_opB_iter_generatingFunctional_zero_eq_tuple_sum N hα 1 0 (ω := ω) (ε := ε)
  simp only [Function.iterate_one, Function.iterate_zero, id_eq, pow_one, pow_zero, mul_one,
    add_zero, Nat.cast_one] at hstep
  rw [hstep]
  have hf : ∀ f : Fin 1 → Fin (N - 1),
      (∑ g : Fin 0 → Fin (N - 2), ∏ k : Fin (N - 1),
        (if Even (tupleExp N 1 0 f g k) then
          quarticMomentRatio (tupleExp N 1 0 f g k / 2) else 0)) =
      Real.Gamma (3 / 4) / (4 * Real.Gamma (5 / 4)) := by
    intro f; rw [Fintype.sum_unique]
    have hte : ∀ k : Fin (N - 1), tupleExp N 1 0 f default k = if f 0 = k then 2 else 0 := by
      intro k; simp only [tupleExp_def, Finset.card_filter, Fin.sum_univ_one]
      split_ifs <;> norm_num
    have hterm : (∏ k : Fin (N - 1),
        (if Even (tupleExp N 1 0 f default k) then
          quarticMomentRatio (tupleExp N 1 0 f default k / 2) else 0)) =
        ∏ k : Fin (N - 1), quarticMomentRatio (if f 0 = k then 1 else 0) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [hte k]; by_cases hfk : f 0 = k <;> simp [hfk]
    rw [hterm, prod_quarticMomentRatio_subset (s := {f 0}) (fun k hk ↦ by
      rw [Finset.mem_singleton] at hk; simp [Ne.symm hk]), Finset.prod_singleton,
      ite_eq_left rfl, quarticMomentRatio_one]
  simp_rw [hf]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, pow_one, nsmul_eq_mul, nat_cast_sub_one (by omega : 1 ≤ N)]
  ring

/-- Vanishing of `B̂ Z[J]|_{J=0}` for all `α > 0`. -/
theorem opB_generatingFunctional_zero (N : ℕ) {α : ℝ} (hα : 0 < α) :
    opB N (generatingFunctional N α) 0 = 0 := by
  simpa using opA_iter_opB_iter_generatingFunctional_zero_odd N hα 0 0 (ω := 0) (ε := 0)

/-- Eq. (`Order1`): exact first-order contribution `Q̂ Z[J]|_{J=0}`. -/
theorem opQ_one_generatingFunctional_zero (N : ℕ) (hN : 2 ≤ N) {m ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    opQ N m ω ħ ε (generatingFunctional N (lam * ε / ħ)) 0 =
      -generatingFunctional N (lam * ε / ħ) 0 * ((N : ℝ) - 1) * (1 / lam ^ (1 / 2 : ℝ)) *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) * (2 + ω ^ 2 * ε ^ 2) *
        (m / (8 * ħ ^ (1 / 2 : ℝ) * ε ^ (3 / 2 : ℝ))) := by
  have hα : 0 < lam * ε / ħ := by positivity
  rw [opQ_apply, opA_generatingFunctional_zero N hN hα, opB_generatingFunctional_zero N hα,
    add_zero, rpow_neg_half_div hħ hε hlam, rpow_three_halves_eq hε]
  have hsħ : ħ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hħ _).ne'
  have hsε : ε ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hslam : lam ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hg54 : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  set sħ : ℝ := ħ ^ (1 / 2 : ℝ); set Z0 : ℝ := generatingFunctional N (lam * ε / ħ) 0
  rw [← rpow_half_mul_self hħ]; field_simp; ring

/-- Eq. (`FirstOrder`): analytical formula for the second series up to first order. -/
theorem secondSeriesPartial_one (N : ℕ) (hN : 2 ≤ N) {m ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    ∑ n ∈ Finset.range 2, secondSeriesTerm N m ω ħ ε lam n =
      pathPrefactor N m ħ ε * generatingFunctional N (lam * ε / ħ) 0 *
        (1 - (1 / lam ^ (1 / 2 : ℝ)) * ((N : ℝ) - 1) *
          (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
          (2 + ω ^ 2 * ε ^ 2) * (m / (8 * ħ ^ (1 / 2 : ℝ) * ε ^ (3 / 2 : ℝ)))) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [secondSeriesTerm_def, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    Function.iterate_zero, id_eq, Nat.factorial_one, Function.iterate_one,
    opQ_one_generatingFunctional_zero N hN hħ hε hlam]
  ring

/-- Eq. (`FirstOrderNumeric`): numerical check of `K_{E_{(1)}}` at `N = 4` and
`m = ω = ħ = T = 1` (`ε = 1 / 4`). -/
theorem secondSeriesPartial_one_N4_unit {lam : ℝ} (hlam : 0 < lam) :
    ∑ n ∈ Finset.range 2, secondSeriesTerm 4 1 1 1 (1 / 4) lam n =
      64 * Real.sqrt 2 * Real.Gamma (5 / 4) ^ 3 / (Real.pi ^ 2 * lam ^ (3 / 4 : ℝ)) -
        99 * Real.Gamma (1 / 4) / (2 * Real.pi * lam ^ (5 / 4 : ℝ)) := by
  rw [secondSeriesPartial_one 4 (by norm_num) (by norm_num) (by norm_num) hlam]
  have hα : 0 < lam * (1 / 4 : ℝ) / 1 := by positivity
  have hC : pathPrefactor 4 1 1 (1 / 4) = 4 / Real.pi ^ 2 := by
    rw [pathPrefactor_def, show ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  have hZ : generatingFunctional 4 (lam * (1 / 4) / 1) 0 =
      16 * Real.sqrt 2 * Real.Gamma (5 / 4) ^ 3 / lam ^ (3 / 4 : ℝ) := by
    rw [generatingFunctional_zero 4 hα]
    have hr : (lam * (1 / 4 : ℝ) / 1) ^ (-(1 / 4 : ℝ)) =
        Real.sqrt 2 * (lam ^ (1 / 4 : ℝ))⁻¹ := by
      rw [show lam * (1 / 4 : ℝ) / 1 = lam / 4 by ring, Real.div_rpow hlam.le (by norm_num),
        Real.rpow_neg hlam.le, Real.rpow_neg (by norm_num), div_inv_eq_mul, rpow_four_one_fourth]
      ring
    have hlam34 : (lam ^ (1 / 4 : ℝ))⁻¹ ^ 3 = (lam ^ (3 / 4 : ℝ))⁻¹ := by
      rw [inv_pow, ← Real.rpow_natCast (lam ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hlam.le]; norm_num
    rw [show 4 - 1 = 3 by norm_num, hr, mul_pow, mul_pow, mul_pow, hlam34,
      show (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 by rw [pow_succ, Real.sq_sqrt (by norm_num)]]
    ring
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  rw [show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at hrefl
  have hgamma34 : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    rw [hrefl]; have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h2 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    calc Real.pi / (Real.sqrt 2 / 2) = Real.pi / (Real.sqrt 2 / Real.sqrt 2 ^ 2) := by rw [← h2]
      _ = Real.pi * Real.sqrt 2 := by field_simp
  have hgamma54 : Real.Gamma (5 / 4) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
    have h := Real.Gamma_add_one (s := (1 / 4 : ℝ)) (by norm_num); norm_num at h; exact h
  have hlam54 : lam ^ (3 / 4 : ℝ) * lam ^ (1 / 2 : ℝ) = lam ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_add hlam]; norm_num
  have hlam34_ne : lam ^ (3 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hlam12_ne : lam ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hlam54_ne : lam ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hg54_ne : Real.Gamma (5 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hC, hZ, show (1 : ℝ) ^ (1 / 2 : ℝ) = 1 by simp, rpow_quarter_three_halves,
    Nat.cast_ofNat, mul_sub]
  refine congrArg₂ (· - ·) (by ring) ?_
  calc (4 / Real.pi ^ 2) * (16 * Real.sqrt 2 * Real.Gamma (5 / 4) ^ 3 / lam ^ (3 / 4 : ℝ)) *
        ((1 / lam ^ (1 / 2 : ℝ)) * ((4 : ℝ) - 1) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
          (2 + 1 ^ 2 * (1 / 4 : ℝ) ^ 2) * (1 / (8 * 1 * (1 / 8 : ℝ))))
      = (4 * 99 * Real.sqrt 2 * (Real.Gamma (5 / 4) ^ 2 * Real.Gamma (3 / 4))) /
          (Real.pi ^ 2 * (lam ^ (3 / 4 : ℝ) * lam ^ (1 / 2 : ℝ))) := by field_simp; ring
    _ = (4 * 99 * Real.sqrt 2 *
          ((1 / 16 : ℝ) * Real.Gamma (1 / 4) * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)))) /
          (Real.pi ^ 2 * lam ^ (5 / 4 : ℝ)) := by rw [hgamma54, hlam54]; ring
    _ = (4 * 99 * (1 / 16 : ℝ) * (Real.sqrt 2) ^ 2 * Real.pi * Real.Gamma (1 / 4)) /
          (Real.pi ^ 2 * lam ^ (5 / 4 : ℝ)) := by rw [hgamma34]; ring
    _ = 99 * Real.Gamma (1 / 4) / (2 * Real.pi * lam ^ (5 / 4 : ℝ)) := by
        rw [Real.sq_sqrt (by norm_num)]; field_simp; ring

/-! ### 4. Section 6.2 — Second-Order Result and Eq. (`Order2B`) Discrepancy -/

/-- Eq. (`Order2A1`): diagonal fourth-moment sum from `Â^2 Z[J]|_{J=0}`, matching
`∑_i (∂/∂J_i)^4 Z[J]|_{J=0}`. -/
theorem opA_sq_diag_sum (N : ℕ) (hN : 1 ≤ N) {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (∑ i : Fin (N - 1), (partialCoord i)^[4] (generatingFunctional N (lam * ε / ħ)) 0) =
      ((N : ℝ) - 1) * generatingFunctional N (lam * ε / ħ) 0 * (ħ / (4 * ε * lam)) ∧
    (∑ i : Fin (N - 1),
        ∫ x : Fin (N - 1) → ℝ,
          (x i) ^ 4 * Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      ((N : ℝ) - 1) * generatingFunctional N (lam * ε / ħ) 0 * (ħ / (4 * ε * lam)) := by
  have hα : 0 < lam * ε / ħ := by positivity
  have hval : (∑ i : Fin (N - 1),
      ∫ x : Fin (N - 1) → ℝ,
        (x i) ^ 4 * Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      ((N : ℝ) - 1) * generatingFunctional N (lam * ε / ħ) 0 * (ħ / (4 * ε * lam)) := by
    simp_rw [integral_pow_four_eq hα]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nat_cast_sub_one hN]
    have hlam : lam ≠ 0 := hlam.ne'; have hε : ε ≠ 0 := hε.ne'; have hħ : ħ ≠ 0 := hħ.ne'
    field_simp
  exact ⟨by simpa only [partialCoord_iter_generatingFunctional_zero hα] using hval, hval⟩

/-- Eq. (`Order2A2`): off-diagonal distinct-pair sum from `Â^2 Z[J]|_{J=0}`. -/
theorem opA_sq_offdiag_sum (N : ℕ) (hN : 2 ≤ N) {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (∑ i₁ : Fin (N - 1), ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        ∫ x : Fin (N - 1) → ℝ,
          (x i₁) ^ 2 * (x i₂) ^ 2 *
            Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      ((N : ℝ) - 1) * ((N : ℝ) - 2) * generatingFunctional N (lam * ε / ħ) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 * (ħ / (16 * ε * lam)) := by
  have hα : 0 < lam * ε / ħ := by positivity
  have hinner : ∀ i₁ : Fin (N - 1),
      (∑ i₂ ∈ Finset.univ.filter (· ≠ i₁), ∫ x : Fin (N - 1) → ℝ,
        (x i₁) ^ 2 * (x i₂) ^ 2 * Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      ((N - 2 : ℕ) : ℝ) * (generatingFunctional N (lam * ε / ħ) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 * (1 / (16 * (lam * ε / ħ)))) := fun i₁ ↦ by
    rw [Finset.sum_congr rfl (fun i₂ hi₂ ↦
        integral_sq_mul_sq_eq hα (Finset.mem_filter.mp hi₂).2.symm),
      Finset.sum_const, card_filter_ne_one, show N - 1 - 1 = N - 2 by omega, nsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nat_cast_sub_one (by omega : 1 ≤ N), nat_cast_sub_two hN]
  have hlam : lam ≠ 0 := hlam.ne'; have hε : ε ≠ 0 := hε.ne'; have hħ : ħ ≠ 0 := hħ.ne'
  field_simp

/-- Repaired eq. (`Order2B`): exact nearest-neighbor sum `∑_{i=2}^{N-1} (∂/∂J_i)^2 (∂/∂J_{i-1})^2
Z[J]|_{J=0}`. The prefactor is `1 / 16` (the source paper prints `1 / 4` in eq. (`Order2B`),
which is compensated by the `(-2)^2 = 4` prefactor of `B̂^2` in eqs. (`Order2`) and
(`SecondOrder`)). -/
theorem opB_sq_sum_exact (N : ℕ) (hN : 2 ≤ N) {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (∑ i : Fin (N - 2),
        ∫ x : Fin (N - 1) → ℝ,
          (x ⟨i.val + 1, by omega⟩) ^ 2 * (x ⟨i.val, by omega⟩) ^ 2 *
            Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      ((N : ℝ) - 2) * generatingFunctional N (lam * ε / ħ) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 * (ħ / (16 * ε * lam)) := by
  have hα : 0 < lam * ε / ħ := by positivity
  have hsum : (∑ i : Fin (N - 2),
      ∫ x : Fin (N - 1) → ℝ,
        (x ⟨i.val + 1, by omega⟩) ^ 2 * (x ⟨i.val, by omega⟩) ^ 2 *
          Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      ∑ _i : Fin (N - 2), generatingFunctional N (lam * ε / ħ) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 * (1 / (16 * (lam * ε / ħ))) :=
    Finset.sum_congr rfl fun i _ ↦ integral_sq_mul_sq_eq hα (rightAdj_ne_leftAdj i)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nat_cast_sub_two hN]
  have hlam : lam ≠ 0 := hlam.ne'; have hε : ε ≠ 0 := hε.ne'; have hħ : ħ ≠ 0 := hħ.ne'
  field_simp

/-- Evaluation of `Â^2 Z[J]|_{J=0}` combining eqs. (`Order2A1`) and (`Order2A2`). -/
theorem opA_sq_generatingFunctional_zero (N : ℕ) (hN : 2 ≤ N) {ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    ((opA N ω ε)^[2] (generatingFunctional N (lam * ε / ħ))) 0 =
      (2 + ω ^ 2 * ε ^ 2) ^ 2 * generatingFunctional N (lam * ε / ħ) 0 *
        (ħ / (16 * ε * lam)) *
        (4 * ((N : ℝ) - 1) +
          ((N : ℝ) - 1) * ((N : ℝ) - 2) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2) := by
  have hα : 0 < lam * ε / ħ := by positivity
  have hbase :=
    opA_iter_opB_iter_generatingFunctional_zero_eq_integral N hα 2 0 (ω := ω) (ε := ε)
  simp only [Function.iterate_zero, id_eq, pow_zero, mul_one] at hbase
  rw [hbase]
  have hint4 : ∀ i : Fin (N - 1), Integrable (fun x : Fin (N - 1) → ℝ ↦
      (x i) ^ 4 * Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) := fun i ↦
    (integrable_sq_mul_sq_exp hα i i).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hexp : ∀ x : Fin (N - 1) → ℝ,
      (∑ i : Fin (N - 1), (x i) ^ 2) ^ 2 *
        Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4) =
      (∑ i : Fin (N - 1), (x i) ^ 4 * Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) +
      (∑ i₁ : Fin (N - 1), ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        (x i₁) ^ 2 * (x i₂) ^ 2 * Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) := by
    intro x
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hsplit : ∀ i₁ : Fin (N - 1), (∑ i₂ : Fin (N - 1), (x i₁) ^ 2 * (x i₂) ^ 2) =
        (x i₁) ^ 4 + ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁), (x i₁) ^ 2 * (x i₂) ^ 2 := by
      intro i₁; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      congr 1; · ring
      · congr 1; ext j; simp
    simp_rw [hsplit, Finset.sum_add_distrib, add_mul, Finset.sum_mul]
  simp_rw [hexp]
  rw [integral_add
      (integrable_finsetSum Finset.univ fun (i : Fin (N - 1)) _ ↦ hint4 i)
      (integrable_finsetSum Finset.univ fun (i₁ : Fin (N - 1)) _ ↦
        integrable_finsetSum _ fun i₂ _ ↦ integrable_sq_mul_sq_exp hα i₁ i₂),
    integral_finsetSum _ fun i _ ↦ hint4 i,
    integral_finsetSum _ fun i₁ _ ↦
      integrable_finsetSum _ fun i₂ _ ↦ integrable_sq_mul_sq_exp hα i₁ i₂]
  simp_rw [integral_finsetSum _ fun i₂ _ ↦ integrable_sq_mul_sq_exp hα _ i₂]
  rw [(opA_sq_diag_sum N (by omega) hħ hε hlam).2, opA_sq_offdiag_sum N hN hħ hε hlam]
  ring

/-- Evaluation of `B̂^2 Z[J]|_{J=0}` for all `N ≥ 2`. -/
theorem opB_sq_generatingFunctional_zero (N : ℕ) (hN : 2 ≤ N) {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    ((opB N)^[2] (generatingFunctional N (lam * ε / ħ))) 0 =
      ((N : ℝ) - 2) * generatingFunctional N (lam * ε / ħ) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 * (ħ / (4 * ε * lam)) := by
  have hα : 0 < lam * ε / ħ := by positivity
  have hstep :=
    opA_iter_opB_iter_generatingFunctional_zero_eq_tuple_sum N hα 0 2 (ω := 0) (ε := 0)
  simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, zero_add] at hstep
  rw [hstep, Fintype.sum_unique]
  have hg : ∀ g : Fin 2 → Fin (N - 2),
      (∏ k : Fin (N - 1),
        (if Even (tupleExp N 0 2 default g k) then
          quarticMomentRatio (tupleExp N 0 2 default g k / 2) else 0)) =
      if g 0 = g 1 then (Real.Gamma (3 / 4) / (4 * Real.Gamma (5 / 4))) ^ 2 else 0 := by
    intro g
    by_cases hg01 : g 0 = g 1
    · rw [ite_eq_left hg01]
      have hte : ∀ k : Fin (N - 1), tupleExp N 0 2 default g k =
          (if rightAdj (g 0) = k then 2 else 0) + (if leftAdj (g 0) = k then 2 else 0) := by
        intro k
        have hR := card_fin2_diag_eq (fun s ↦ rightAdj (g s)) (congrArg rightAdj hg01) k
        have hL := card_fin2_diag_eq (fun s ↦ leftAdj (g s)) (congrArg leftAdj hg01) k
        simp [tupleExp_def, hR, hL]
      have hs : ∀ k : Fin (N - 1),
          k ∉ ({rightAdj (g 0), leftAdj (g 0)} : Finset (Fin (N - 1))) →
          tupleExp N 0 2 default g k / 2 = 0 := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hte k]; simp [Ne.symm hk.1, Ne.symm hk.2]
      have heven : ∀ k : Fin (N - 1), Even (tupleExp N 0 2 default g k) := fun k ↦ by
        rw [hte k]; split_ifs <;> decide
      rw [Finset.prod_congr rfl fun k _ ↦ ite_eq_left (heven k), prod_quarticMomentRatio_subset hs,
        Finset.prod_pair (rightAdj_ne_leftAdj (g 0)), hte, hte]
      simp only [↓reduceIte, rightAdj_ne_leftAdj (g 0), (rightAdj_ne_leftAdj (g 0)).symm,
        add_zero, zero_add, Nat.reduceDiv, quarticMomentRatio_one]
      ring
    · rw [ite_eq_right hg01]
      rcases exists_odd_two_bonds g hg01 with ⟨k₀, hk₀⟩
      have hnot : ¬ Even (tupleExp N 0 2 default g k₀) := by
        rw [Nat.not_even_iff_odd]; simpa [tupleExp_def] using hk₀
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hnot)
  simp_rw [hg]
  rw [sum_fin2_diag (fun _ ↦ (Real.Gamma (3 / 4) / (4 * Real.Gamma (5 / 4))) ^ 2),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nat_cast_sub_two hN]
  have hr : (lam * ε / ħ) ^ (-(((2 : ℕ) : ℝ) / 2)) = ħ / (ε * lam) := by
    norm_num; rw [Real.rpow_neg_one, inv_div]; ring
  rw [hr]; ring

/-- Concrete disproof at `N = 3, ħ = 1, ε = 1, lam = 1` of the literal factor `1 / 4` printed in
eq. (`Order2B`) of the source, together with verification that multiplying by `(-2)^2 = 4` in
`B̂^2 Z[J]|_{J=0}` yields `ħ / (4 ε lam)`, matching eqs. (`Order2`) and (`SecondOrder`). -/
theorem order2B_discrepancy_counterexample :
    (∑ i : Fin (3 - 2),
        ∫ x : Fin (3 - 1) → ℝ,
          (x ⟨i.val + 1, by omega⟩) ^ 2 * (x ⟨i.val, by omega⟩) ^ 2 *
            Real.exp (-(1 * 1 / 1) * ∑ j : Fin (3 - 1), (x j) ^ 4)) =
      (1 / 16) * generatingFunctional 3 (1 * 1 / 1) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 ∧
    (∑ i : Fin (3 - 2),
        ∫ x : Fin (3 - 1) → ℝ,
          (x ⟨i.val + 1, by omega⟩) ^ 2 * (x ⟨i.val, by omega⟩) ^ 2 *
            Real.exp (-(1 * 1 / 1) * ∑ j : Fin (3 - 1), (x j) ^ 4)) ≠
      (1 / 4) * generatingFunctional 3 (1 * 1 / 1) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 ∧
    ((opB 3)^[2] (generatingFunctional 3 (1 * 1 / 1))) 0 =
      (1 / 4) * generatingFunctional 3 (1 * 1 / 1) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 := by
  have hα : 0 < (1 * 1 / 1 : ℝ) := by norm_num
  have hval : (∑ i : Fin (3 - 2),
      ∫ x : Fin (3 - 1) → ℝ,
        (x ⟨i.val + 1, by omega⟩) ^ 2 * (x ⟨i.val, by omega⟩) ^ 2 *
          Real.exp (-(1 * 1 / 1) * ∑ j : Fin (3 - 1), (x j) ^ 4)) =
      (1 / 16) * generatingFunctional 3 (1 * 1 / 1) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 := by
    rw [opB_sq_sum_exact 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ħ := 1) (ε := 1) (lam := 1)]
    norm_num; ring
  have hZ_pos : 0 < generatingFunctional 3 (1 * 1 / 1) 0 := generatingFunctional_zero_pos 3 hα
  have hg34_pos : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hg54_pos : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hfac_pos : 0 < generatingFunctional 3 (1 * 1 / 1) 0 *
      (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 := by positivity
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]; linarith
  · rw [opB_sq_generatingFunctional_zero 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (ħ := 1) (ε := 1) (lam := 1)]
    norm_num; ring

/-- Eq. (`Order2`): exact second-order contribution `(1 / 2) Q̂^2 Z[J]|_{J=0}`. -/
theorem opQ_two_generatingFunctional_zero (N : ℕ) (hN : 2 ≤ N) {m ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (1 / 2 : ℝ) * (opQ N m ω ħ ε)^[2] (generatingFunctional N (lam * ε / ħ)) 0 =
      generatingFunctional N (lam * ε / ħ) 0 * (1 / lam) * (m ^ 2 / (32 * ε ^ 3 * ħ)) *
        ((2 + ω ^ 2 * ε ^ 2) ^ 2 *
          (((N : ℝ) - 1) +
            (1 / 4) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
              (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2) +
          ((N : ℝ) - 2) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2) := by
  have hα : 0 < lam * ε / ħ := by positivity
  rw [opQ_iter_generatingFunctional_zero_eq_sum_even N hα 2]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, mul_zero,
    Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Function.iterate_zero, id_eq, one_mul,
    mul_one, Nat.sub_self, Nat.choose_self]
  rw [opA_sq_generatingFunctional_zero N hN hħ hε hlam,
    opB_sq_generatingFunctional_zero N hN hħ hε hlam]
  have hlam : lam ≠ 0 := hlam.ne'; have hε : ε ≠ 0 := hε.ne'; have hħ : ħ ≠ 0 := hħ.ne'
  field_simp; ring

/-- Eq. (`SecondOrder`): analytical formula for the second series up to second order. -/
theorem secondSeriesPartial_two (N : ℕ) (hN : 2 ≤ N) {m ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    ∑ n ∈ Finset.range 3, secondSeriesTerm N m ω ħ ε lam n =
      pathPrefactor N m ħ ε * generatingFunctional N (lam * ε / ħ) 0 *
        (1 - (1 / lam ^ (1 / 2 : ℝ)) * ((N : ℝ) - 1) *
          (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
          (2 + ω ^ 2 * ε ^ 2) * (m / (8 * ħ ^ (1 / 2 : ℝ) * ε ^ (3 / 2 : ℝ))) +
        (1 / lam) * (m ^ 2 / (32 * ε ^ 3 * ħ)) *
          ((2 + ω ^ 2 * ε ^ 2) ^ 2 *
            (((N : ℝ) - 1) +
              (1 / 4) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
                (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2) +
            ((N : ℝ) - 2) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2)) := by
  rw [Finset.sum_range_succ, secondSeriesPartial_one N hN hħ hε hlam, secondSeriesTerm_def]
  have hfac2 : ((2 : ℕ).factorial : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [hfac2, opQ_two_generatingFunctional_zero N hN hħ hε hlam]
  ring

/-! ### 5. Section 6.3 — Third-Order Result and Eq. (`A1B2`) -/

/-- Eq. (`A31`): Case 1 (`i₁ = i₂ = i₃`) sum in `Â^3 Z[J]|_{J=0}`. -/
theorem opA_cube_case1_sum (N : ℕ) (hN : 2 ≤ N) {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (∑ i : Fin (N - 1),
        ∫ x : Fin (N - 1) → ℝ,
          (x i) ^ 6 * Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      ((N : ℝ) - 1) * generatingFunctional N (lam * ε / ħ) 0 * (1 / 4) *
        (Real.Gamma (7 / 4) / Real.Gamma (5 / 4)) * (ħ / (ε * lam)) ^ (3 / 2 : ℝ) := by
  have hα : 0 < lam * ε / ħ := by positivity
  simp_rw [integral_pow_six_eq hα]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nat_cast_sub_one (by omega : 1 ≤ N), show -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) / 2 by norm_num,
    rpow_neg_three_halves_div hħ hε hlam]
  ring

/-- Eq. (`A32`): Case 2 (two indices equal, third distinct) sum in `Â^3 Z[J]|_{J=0}`. -/
theorem opA_cube_case2_sum (N : ℕ) (hN : 2 ≤ N) {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (∑ i₁ : Fin (N - 1), ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        3 * ∫ x : Fin (N - 1) → ℝ,
          (x i₁) ^ 4 * (x i₂) ^ 2 *
            Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      (3 / 16) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * generatingFunctional N (lam * ε / ħ) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) * (ħ / (ε * lam)) ^ (3 / 2 : ℝ) := by
  have hα : 0 < lam * ε / ħ := by positivity
  have hinner : ∀ i₁ : Fin (N - 1),
      (∑ i₂ ∈ Finset.univ.filter (· ≠ i₁), 3 * ∫ x : Fin (N - 1) → ℝ,
        (x i₁) ^ 4 * (x i₂) ^ 2 * Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      ((N - 2 : ℕ) : ℝ) * (3 * (generatingFunctional N (lam * ε / ħ) 0 * (1 / 16) *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) * (lam * ε / ħ) ^ (-(3 / 2 : ℝ)))) := fun i₁ ↦ by
    rw [Finset.sum_congr rfl (fun i₂ hi₂ ↦
        congrArg (3 * ·) (integral_pow_four_mul_sq_eq hα (Finset.mem_filter.mp hi₂).2.symm)),
      Finset.sum_const, card_filter_ne_one, show N - 1 - 1 = N - 2 by omega, nsmul_eq_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nat_cast_sub_one (by omega : 1 ≤ N), nat_cast_sub_two hN,
    show -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) / 2 by norm_num, rpow_neg_three_halves_div hħ hε hlam]
  ring

/-- Eq. (`A33`): Case 3 (all three indices pairwise distinct) sum in `Â^3 Z[J]|_{J=0}`. -/
theorem opA_cube_case3_sum (N : ℕ) (hN : 2 ≤ N) {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (∑ i₁ : Fin (N - 1), ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        ∑ i₃ ∈ (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂),
          ∫ x : Fin (N - 1) → ℝ,
            (x i₁) ^ 2 * (x i₂) ^ 2 * (x i₃) ^ 2 *
              Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      (1 / 64) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) *
        generatingFunctional N (lam * ε / ħ) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 3 * (ħ / (ε * lam)) ^ (3 / 2 : ℝ) := by
  have hα : 0 < lam * ε / ħ := by positivity
  set V : ℝ := generatingFunctional N (lam * ε / ħ) 0 * (1 / 64) *
    (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 3 * (lam * ε / ħ) ^ (-(3 / 2 : ℝ))
  have h3 : ∀ (i₁ i₂ : Fin (N - 1)), i₂ ≠ i₁ →
      (∑ i₃ ∈ (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂),
        ∫ x : Fin (N - 1) → ℝ, (x i₁) ^ 2 * (x i₂) ^ 2 * (x i₃) ^ 2 *
          Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      ((N - 3 : ℕ) : ℝ) * V := by
    intro i₁ i₂ h21
    have hsum := Finset.sum_congr (s₁ := (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂))
      rfl fun i₃ hi₃ ↦ by
        simp only [Finset.mem_filter] at hi₃
        exact integral_sq_mul_sq_mul_sq_eq hα h21.symm hi₃.1.2.symm hi₃.2.symm
    rw [hsum, Finset.sum_const, card_filter_ne_two h21, show N - 1 - 2 = N - 3 by omega,
      nsmul_eq_mul]
  have h2 : ∀ i₁ : Fin (N - 1),
      (∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        ∑ i₃ ∈ (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂),
          ∫ x : Fin (N - 1) → ℝ, (x i₁) ^ 2 * (x i₂) ^ 2 * (x i₃) ^ 2 *
            Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      ((N - 2 : ℕ) : ℝ) * (((N - 3 : ℕ) : ℝ) * V) := by
    intro i₁
    have hsum := Finset.sum_congr (s₁ := Finset.univ.filter (· ≠ i₁)) rfl fun i₂ hi₂ ↦
      h3 i₁ i₂ (Finset.mem_filter.mp hi₂).2
    rw [hsum, Finset.sum_const, card_filter_ne_one, show N - 1 - 1 = N - 2 by omega, nsmul_eq_mul]
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((N - 1 : ℕ) : ℝ) * (((N - 2 : ℕ) : ℝ) * (((N - 3 : ℕ) : ℝ) * V)) =
      (((N - 1) * (N - 2) * (N - 3) : ℕ) : ℝ) * V := by push_cast; ring
  rw [hcast, nat_cast_mul_sub_one_two_three N hN]
  dsimp only [V]
  rw [show -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) / 2 by norm_num, rpow_neg_three_halves_div hħ hε hlam]
  ring

/-- Evaluation of `Â^3 Z[J]|_{J=0}` combining eqs. (`A31`), (`A32`), and (`A33`). -/
theorem opA_cube_generatingFunctional_zero (N : ℕ) (hN : 2 ≤ N) {ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    ((opA N ω ε)^[3] (generatingFunctional N (lam * ε / ħ))) 0 =
      (2 + ω ^ 2 * ε ^ 2) ^ 3 * generatingFunctional N (lam * ε / ħ) 0 *
        (ħ / (ε * lam)) ^ (3 / 2 : ℝ) *
        ((1 / 4) * ((N : ℝ) - 1) * (Real.Gamma (7 / 4) / Real.Gamma (5 / 4)) +
          (3 / 16) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
            (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) +
          (1 / 64) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) *
            (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 3) := by
  have hα : 0 < lam * ε / ħ := by positivity
  have hbase :=
    opA_iter_opB_iter_generatingFunctional_zero_eq_integral N hα 3 0 (ω := ω) (ε := ε)
  simp only [Function.iterate_zero, id_eq, pow_zero, mul_one] at hbase
  rw [hbase]
  have hint6 : ∀ i : Fin (N - 1), Integrable (fun x : Fin (N - 1) → ℝ ↦
      (x i) ^ 6 * Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) := fun i ↦
    (integrable_triple_sq_exp hα i i i).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hint42 : ∀ i₁ i₂ : Fin (N - 1), Integrable (fun x : Fin (N - 1) → ℝ ↦
      3 * ((x i₁) ^ 4 * (x i₂) ^ 2 *
        Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4))) := fun i₁ i₂ ↦
    ((integrable_triple_sq_exp hα i₁ i₁ i₂).const_mul 3).congr
      (Filter.Eventually.of_forall fun x ↦ by ring)
  have hexp : ∀ x : Fin (N - 1) → ℝ,
      (∑ i : Fin (N - 1), (x i) ^ 2) ^ 3 *
        Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4) =
      (∑ i : Fin (N - 1), (x i) ^ 6 * Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) +
      (∑ i₁ : Fin (N - 1), ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        3 * ((x i₁) ^ 4 * (x i₂) ^ 2 *
          Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4))) +
      (∑ i₁ : Fin (N - 1), ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        ∑ i₃ ∈ (Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂),
          (x i₁) ^ 2 * (x i₂) ^ 2 * (x i₃) ^ 2 *
            Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) := by
    intro x
    rw [sum_cube_split (fun i ↦ (x i) ^ 2), add_mul, add_mul]
    simp_rw [Finset.sum_mul, ← pow_mul]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ by ring
  have h1_int := integrable_finsetSum Finset.univ fun (i : Fin (N - 1)) _ ↦ hint6 i
  have h2_int := integrable_finsetSum Finset.univ fun (i₁ : Fin (N - 1)) _ ↦
    integrable_finsetSum (Finset.univ.filter (· ≠ i₁)) fun i₂ _ ↦ hint42 i₁ i₂
  have h3_int := integrable_finsetSum Finset.univ fun (i₁ : Fin (N - 1)) _ ↦
    integrable_finsetSum (Finset.univ.filter (· ≠ i₁)) fun i₂ _ ↦
      integrable_finsetSum ((Finset.univ.filter (· ≠ i₁)).filter (· ≠ i₂)) fun i₃ _ ↦
        integrable_triple_sq_exp hα i₁ i₂ i₃
  have h12_int : Integrable (fun a : Fin (N - 1) → ℝ ↦
      (∑ i : Fin (N - 1), (a i) ^ 6 * Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (a j) ^ 4)) +
      (∑ i₁ : Fin (N - 1), ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
        3 * ((a i₁) ^ 4 * (a i₂) ^ 2 *
          Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (a j) ^ 4)))) := h1_int.add h2_int
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
    integral_add h12_int h3_int, integral_add h1_int h2_int,
    integral_finsetSum _ fun i _ ↦ hint6 i,
    integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦ hint42 i₁ i₂,
    integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
      integrable_finsetSum _ fun i₃ _ ↦ integrable_triple_sq_exp hα i₁ i₂ i₃]
  simp_rw [integral_finsetSum _ fun i₂ _ ↦ hint42 _ i₂, integral_const_mul,
    integral_finsetSum _ fun i₂ _ ↦
      integrable_finsetSum _ fun i₃ _ ↦ integrable_triple_sq_exp hα _ i₂ i₃]
  simp_rw [integral_finsetSum _ fun i₃ _ ↦ integrable_triple_sq_exp hα _ _ i₃]
  rw [opA_cube_case1_sum N hN hħ hε hlam, opA_cube_case2_sum N hN hħ hε hlam,
    opA_cube_case3_sum N hN hħ hε hlam]
  ring

/-- Eq. (`B31`): Case I (`i₁ ≠ i₂` and `i₁ ≠ i₂ - 1`) in the cross term `3 Â B̂^2 Z[J]|_{J=0}`. -/
theorem opA_opB_sq_case1 (N : ℕ) (hN : 2 ≤ N) {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (∑ i₁ : Fin (N - 1), ∑ i₂ ∈ Finset.univ.filter
        (fun j : Fin (N - 2) ↦ i₁.val ≠ j.val + 1 ∧ i₁.val ≠ j.val),
        ∫ x : Fin (N - 1) → ℝ,
          (x i₁) ^ 2 * (x ⟨i₂.val + 1, by omega⟩) ^ 2 * (x ⟨i₂.val, by omega⟩) ^ 2 *
            Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      (1 / 64) * ((N : ℝ) - 2) * ((N : ℝ) - 3) * generatingFunctional N (lam * ε / ħ) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 3 * (ħ / (ε * lam)) ^ (3 / 2 : ℝ) := by
  have hα : 0 < lam * ε / ħ := by positivity
  set V : ℝ := generatingFunctional N (lam * ε / ħ) 0 * (1 / 64) *
    (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 3 * (lam * ε / ħ) ^ (-(3 / 2 : ℝ))
  have hinner : ∀ i₁ : Fin (N - 1),
      (∑ i₂ ∈ Finset.univ.filter
        (fun j : Fin (N - 2) ↦ i₁.val ≠ j.val + 1 ∧ i₁.val ≠ j.val),
        ∫ x : Fin (N - 1) → ℝ,
          (x i₁) ^ 2 * (x ⟨i₂.val + 1, by omega⟩) ^ 2 * (x ⟨i₂.val, by omega⟩) ^ 2 *
            Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) =
      (((Finset.univ.filter
        (fun j : Fin (N - 2) ↦ i₁.val ≠ j.val + 1 ∧ i₁.val ≠ j.val)).card : ℕ) : ℝ) * V := by
    intro i₁
    refine (Finset.sum_congr (g := fun _ ↦ V) rfl fun i₂ hi₂ ↦ ?_).trans ?_
    · rw [Finset.mem_filter] at hi₂
      exact integral_sq_mul_sq_mul_sq_eq hα (fun h ↦ hi₂.2.1 (congrArg Fin.val h))
        (fun h ↦ hi₂.2.2 (congrArg Fin.val h)) (rightAdj_ne_leftAdj i₂)
    · rw [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.sum_mul]
  have hsum_card : (∑ i₁ : Fin (N - 1),
      (Finset.univ.filter
        (fun j : Fin (N - 2) ↦ i₁.val ≠ j.val + 1 ∧ i₁.val ≠ j.val)).card) =
      (N - 2) * (N - 3) := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, card_avoid_bond]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Nat.cast_sum, hsum_card, nat_cast_mul_sub_two_three N hN]
  dsimp only [V]
  rw [show -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) / 2 by norm_num, rpow_neg_three_halves_div hħ hε hlam]
  ring

/-- Eq. (`B32`): Case II (`i₁ = i₂` or `i₁ = i₂ - 1`) in the cross term `3 Â B̂^2 Z[J]|_{J=0}`. -/
theorem opA_opB_sq_case2 (N : ℕ) (hN : 2 ≤ N) {ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (∑ i₂ : Fin (N - 2),
        ((∫ x : Fin (N - 1) → ℝ,
            (x ⟨i₂.val + 1, by omega⟩) ^ 4 * (x ⟨i₂.val, by omega⟩) ^ 2 *
              Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)) +
         (∫ x : Fin (N - 1) → ℝ,
            (x ⟨i₂.val, by omega⟩) ^ 4 * (x ⟨i₂.val + 1, by omega⟩) ^ 2 *
              Real.exp (-(lam * ε / ħ) * ∑ j : Fin (N - 1), (x j) ^ 4)))) =
      (1 / 8) * ((N : ℝ) - 2) * generatingFunctional N (lam * ε / ħ) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) * (ħ / (ε * lam)) ^ (3 / 2 : ℝ) := by
  have hα : 0 < lam * ε / ħ := by positivity
  refine (Finset.sum_congr rfl fun i₂ _ ↦
    congrArg₂ (· + ·) (integral_pow_four_mul_sq_eq hα (rightAdj_ne_leftAdj i₂))
      (integral_pow_four_mul_sq_eq hα (rightAdj_ne_leftAdj i₂).symm)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nat_cast_sub_two hN,
    show -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) / 2 by norm_num, rpow_neg_three_halves_div hħ hε hlam]
  ring

/-- Eq. (`A1B2`): exact evaluation of the third-order cross term `Â B̂^2 Z[J]|_{J=0}`. -/
theorem opA_opB_sq_generatingFunctional_zero (N : ℕ) (hN : 2 ≤ N) {ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    opA N ω ε ((opB N)^[2] (generatingFunctional N (lam * ε / ħ))) 0 =
      4 * (2 + ω ^ 2 * ε ^ 2) * generatingFunctional N (lam * ε / ħ) 0 *
        (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) * (ħ / ε) ^ (3 / 2 : ℝ) *
        (1 / lam ^ (3 / 2 : ℝ)) *
        ((1 / 64) * ((N : ℝ) - 2) * ((N : ℝ) - 3) *
          (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2 +
          (1 / 8) * ((N : ℝ) - 2)) := by
  have hα : 0 < lam * ε / ħ := by positivity
  have hstep :=
    opA_iter_opB_iter_generatingFunctional_zero_eq_tuple_sum N hα 1 2 (ω := ω) (ε := ε)
  simp only [Function.iterate_one, pow_one, Nat.reduceAdd, Nat.cast_ofNat] at hstep
  rw [hstep]
  set r1 : ℝ := Real.Gamma (3 / 4) / (4 * Real.Gamma (5 / 4))
  have hfg : ∀ (f : Fin 1 → Fin (N - 1)) (g : Fin 2 → Fin (N - 2)),
      (∏ k : Fin (N - 1),
        (if Even (tupleExp N 1 2 f g k) then
          quarticMomentRatio (tupleExp N 1 2 f g k / 2) else 0)) =
      if g 0 = g 1 then
        if (f 0).val ≠ (g 0).val + 1 ∧ (f 0).val ≠ (g 0).val then r1 ^ 3 else (1 / 4) * r1
      else 0 := by
    intro f g
    by_cases hg01 : g 0 = g 1
    · rw [ite_eq_left hg01]
      have hte : ∀ k : Fin (N - 1), tupleExp N 1 2 f g k =
          (if f 0 = k then 2 else 0) + (if rightAdj (g 0) = k then 2 else 0) +
            (if leftAdj (g 0) = k then 2 else 0) := by
        intro k
        have hR := card_fin2_diag_eq (fun s ↦ rightAdj (g s)) (congrArg rightAdj hg01) k
        have hL := card_fin2_diag_eq (fun s ↦ leftAdj (g s)) (congrArg leftAdj hg01) k
        simp only [tupleExp_def, Finset.card_filter, Fin.sum_univ_one, hR, hL]
        split_ifs <;> norm_num
      have heven : ∀ k : Fin (N - 1), Even (tupleExp N 1 2 f g k) := fun k ↦ by
        rw [hte k]; split_ifs <;> decide
      rw [Finset.prod_congr rfl fun k _ ↦ ite_eq_left (heven k)]
      by_cases hadj : (f 0).val ≠ (g 0).val + 1 ∧ (f 0).val ≠ (g 0).val
      · rw [ite_eq_left hadj]
        have h1R : f 0 ≠ rightAdj (g 0) := fun h ↦ hadj.1 (congrArg Fin.val h)
        have h1L : f 0 ≠ leftAdj (g 0) := fun h ↦ hadj.2 (congrArg Fin.val h)
        have h0_not : f 0 ∉ ({rightAdj (g 0), leftAdj (g 0)} : Finset (Fin (N - 1))) := by
          simp [h1R, h1L]
        have hs : ∀ k : Fin (N - 1),
            k ∉ ({f 0, rightAdj (g 0), leftAdj (g 0)} : Finset (Fin (N - 1))) →
            tupleExp N 1 2 f g k / 2 = 0 := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [hte k]; simp [Ne.symm hk.1, Ne.symm hk.2.1, Ne.symm hk.2.2]
        rw [prod_quarticMomentRatio_subset hs, Finset.prod_insert h0_not,
          Finset.prod_pair (rightAdj_ne_leftAdj (g 0)), hte, hte, hte]
        simp only [↓reduceIte, h1R, h1L, h1R.symm, h1L.symm, rightAdj_ne_leftAdj (g 0),
          (rightAdj_ne_leftAdj (g 0)).symm, add_zero, zero_add, Nat.reduceDiv,
          quarticMomentRatio_one]
        dsimp only [r1]; ring
      · rw [ite_eq_right hadj]
        have hpair : f 0 = rightAdj (g 0) ∨ f 0 = leftAdj (g 0) := by
          by_cases h1 : (f 0).val = (g 0).val + 1
          · left; exact Fin.ext h1
          · right; apply Fin.ext; tauto
        have hs : ∀ k : Fin (N - 1),
            k ∉ ({rightAdj (g 0), leftAdj (g 0)} : Finset (Fin (N - 1))) →
            tupleExp N 1 2 f g k / 2 = 0 := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rcases hpair with hp | hp <;> (rw [hte k, hp]; simp [Ne.symm hk.1, Ne.symm hk.2])
        rw [prod_quarticMomentRatio_subset hs, Finset.prod_pair (rightAdj_ne_leftAdj (g 0))]
        rcases hpair with hp | hp
        · rw [hte, hte, hp]; simp [rightAdj_ne_leftAdj (g 0), (rightAdj_ne_leftAdj (g 0)).symm,
            quarticMomentRatio_two, quarticMomentRatio_one, r1]
        · rw [hte, hte, hp]; simp [rightAdj_ne_leftAdj (g 0), (rightAdj_ne_leftAdj (g 0)).symm,
            quarticMomentRatio_two, quarticMomentRatio_one, r1]; ring
    · rw [ite_eq_right hg01]
      rcases exists_odd_two_bonds g hg01 with ⟨k₀, hk₀⟩
      have hnot : ¬ Even (tupleExp N 1 2 f g k₀) := by
        rw [Nat.not_even_iff_odd, tupleExp_def, add_assoc]
        exact Even.add_odd (even_two_mul _) hk₀
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hnot)
  simp_rw [hfg]
  have hsum_g : ∀ f : Fin 1 → Fin (N - 1),
      (∑ g : Fin 2 → Fin (N - 2), if g 0 = g 1 then
        if (f 0).val ≠ (g 0).val + 1 ∧ (f 0).val ≠ (g 0).val then r1 ^ 3 else (1 / 4) * r1
      else 0) =
      ∑ j : Fin (N - 2),
        if (f 0).val ≠ j.val + 1 ∧ (f 0).val ≠ j.val then r1 ^ 3 else (1 / 4) * r1 :=
    fun f ↦ sum_fin2_diag (fun j ↦
      if (f 0).val ≠ j.val + 1 ∧ (f 0).val ≠ j.val then r1 ^ 3 else (1 / 4) * r1)
  simp_rw [hsum_g]
  have hf_sum : (∑ f : Fin 1 → Fin (N - 1), ∑ j : Fin (N - 2),
      (if (f 0).val ≠ j.val + 1 ∧ (f 0).val ≠ j.val then r1 ^ 3 else (1 / 4) * r1)) =
      ∑ i₁ : Fin (N - 1), ∑ j : Fin (N - 2),
        (if i₁.val ≠ j.val + 1 ∧ i₁.val ≠ j.val then r1 ^ 3 else (1 / 4) * r1) :=
    Finset.sum_bij (fun f _ ↦ f 0) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ funext fun r ↦ by fin_cases r; exact h)
      (fun i₁ _ ↦ ⟨fun _ ↦ i₁, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hf_sum, Finset.sum_comm]
  have hj_term : ∀ j : Fin (N - 2), (∑ i₁ : Fin (N - 1),
      (if i₁.val ≠ j.val + 1 ∧ i₁.val ≠ j.val then r1 ^ 3 else (1 / 4) * r1)) =
      ((N - 3 : ℕ) : ℝ) * r1 ^ 3 + 2 * ((1 / 4) * r1) := by
    intro j
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hset2 : (Finset.univ.filter
        (fun i₁ : Fin (N - 1) ↦ ¬(i₁.val ≠ j.val + 1 ∧ i₁.val ≠ j.val))) =
        ({rightAdj j, leftAdj j} : Finset (Fin (N - 1))) := by
      ext i₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, rightAdj, leftAdj]
      refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
      by_cases h1 : i₁.val = j.val + 1
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext (by tauto))
    rw [card_avoid_bond j, hset2, Finset.card_pair (rightAdj_ne_leftAdj j), Nat.cast_ofNat]
  simp_rw [hj_term]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc]
  have hcast23 : ((N - 2 : ℕ) : ℝ) * ((N - 3 : ℕ) : ℝ) = (((N - 2) * (N - 3) : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast23, nat_cast_mul_sub_two_three N hN, nat_cast_sub_two hN,
    show -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) / 2 by norm_num,
    rpow_neg_three_halves_div hħ hε hlam, rpow_three_halves_split hħ hε hlam]
  dsimp only [r1]; norm_num; ring

/-- Eq. (`Order3`): exact third-order contribution `(1 / 6) Q̂^3 Z[J]|_{J=0}`. -/
theorem opQ_three_generatingFunctional_zero (N : ℕ) (hN : 2 ≤ N) {m ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    (1 / 6 : ℝ) * (opQ N m ω ħ ε)^[3] (generatingFunctional N (lam * ε / ħ)) 0 =
      -(m ^ 3 / (192 * ε ^ (9 / 2 : ℝ) * ħ ^ (3 / 2 : ℝ))) *
        generatingFunctional N (lam * ε / ħ) 0 * (1 / lam ^ (3 / 2 : ℝ)) *
        ((2 + ω ^ 2 * ε ^ 2) ^ 3 *
          (((N : ℝ) - 1) * (Real.Gamma (7 / 4) / Real.Gamma (5 / 4)) +
            (3 / 4) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
              (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) +
            (1 / 16) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) *
              (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 3) +
          (2 + ω ^ 2 * ε ^ 2) *
            ((3 / 4) * ((N : ℝ) - 2) * ((N : ℝ) - 3) *
              (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 3 +
              6 * ((N : ℝ) - 2) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)))) := by
  have hα : 0 < lam * ε / ħ := by positivity
  rw [opQ_iter_generatingFunctional_zero_eq_sum_even N hα 3]
  simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero, mul_zero,
    Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Function.iterate_zero, id_eq, one_mul,
    mul_one, show 3 - 2 * 1 = 1 by norm_num, Function.iterate_one,
    show (3 : ℕ).choose 2 = 3 by decide, Nat.cast_ofNat, zero_add]
  rw [opA_cube_generatingFunctional_zero N hN hħ hε hlam,
    opA_opB_sq_generatingFunctional_zero N hN hħ hε hlam,
    rpow_three_halves_split hħ hε hlam, Real.div_rpow hħ.le hε.le (3 / 2 : ℝ),
    rpow_nine_halves_eq hε]
  have hħ32 : ħ ^ (3 / 2 : ℝ) * ħ ^ (3 / 2 : ℝ) = ħ ^ 3 := by rw [← Real.rpow_add hħ]; norm_num
  have hħ32_ne : ħ ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hħ _).ne'
  have hε32_ne : ε ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hlam32_ne : lam ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hε_ne : ε ≠ 0 := hε.ne'; have hħ_ne : ħ ≠ 0 := hħ.ne'
  field_simp; rw [← hħ32]; ring

/-- Eq. (`ThirdOrder`): analytical formula for the second series up to third order. -/
theorem secondSeriesPartial_three (N : ℕ) (hN : 2 ≤ N) {m ω ħ ε lam : ℝ}
    (hħ : 0 < ħ) (hε : 0 < ε) (hlam : 0 < lam) :
    ∑ n ∈ Finset.range 4, secondSeriesTerm N m ω ħ ε lam n =
      pathPrefactor N m ħ ε * generatingFunctional N (lam * ε / ħ) 0 *
        (1 - (1 / lam ^ (1 / 2 : ℝ)) * ((N : ℝ) - 1) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) *
          (2 + ω ^ 2 * ε ^ 2) * (m / (8 * ħ ^ (1 / 2 : ℝ) * ε ^ (3 / 2 : ℝ))) +
        (1 / lam) * (m ^ 2 / (32 * ε ^ 3 * ħ)) *
          ((2 + ω ^ 2 * ε ^ 2) ^ 2 * (((N : ℝ) - 1) +
            (1 / 4) * ((N : ℝ) - 1) * ((N : ℝ) - 2) *
              (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2) +
            ((N : ℝ) - 2) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 2) -
        (1 / lam ^ (3 / 2 : ℝ)) * (m ^ 3 / (192 * ε ^ (9 / 2 : ℝ) * ħ ^ (3 / 2 : ℝ))) *
          ((2 + ω ^ 2 * ε ^ 2) ^ 3 *
            (((N : ℝ) - 1) * (Real.Gamma (7 / 4) / Real.Gamma (5 / 4)) +
              (3 / 4) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) +
              (1 / 16) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) *
                (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 3) +
            (2 + ω ^ 2 * ε ^ 2) *
              ((3 / 4) * ((N : ℝ) - 2) * ((N : ℝ) - 3) *
                (Real.Gamma (3 / 4) / Real.Gamma (5 / 4)) ^ 3 +
                6 * ((N : ℝ) - 2) * (Real.Gamma (3 / 4) / Real.Gamma (5 / 4))))) := by
  rw [Finset.sum_range_succ, secondSeriesPartial_two N hN hħ hε hlam, secondSeriesTerm_def,
    show ((3 : ℕ).factorial : ℝ)⁻¹ = 1 / 6 by norm_num,
    opQ_three_generatingFunctional_zero N hN hħ hε hlam]
  ring

end Papers.arxiv_2406_01454
