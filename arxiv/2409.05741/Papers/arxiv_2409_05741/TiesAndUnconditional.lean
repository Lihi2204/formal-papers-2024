module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew V. Sills, "On integer partitions and
   the Wilcoxon rank-sum statistic", arXiv:2409.05741, https://arxiv.org/abs/2409.05741, DOI:
   https://doi.org/10.1080/03610926.2024.2315297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.RankSum.Basic
public import PaperLib.Statistics.Nonparametric.RankSum.TiePatterns
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

/-!
# Ties, Generating Functions, Moments, and Unconditional Null Distributions for Rank-Sums

Formalizes Sections 3.2–5 and compiling source discrepancy counterexamples from Andrew V. Sills,
*On integer partitions and the Wilcoxon rank-sum statistic* (`arXiv:2409.05741`,
`main.tex` lines 315–563), using canonical midranks, Euler
generating polynomials, exact permutation null laws, tie-pattern encodings, and Riemann–Liouville
fractional derivatives.

## Main declarations

- **General tie-adjusted generating function extraction and moments**:
  `rankEulerPoly_midrankTwo_coeff_z_eq_smul_iterate_derivative_eval_zero`,
  `nullRankSumProb_half_eq_coeff_iterate_derivative_eval_zero`,
  `nullRankSumProb_half_eq_double_iterate_derivative_eval_zero`,
  `nullRankSumProb_half_eq_factorial_iterate_derivative_eval_zero`,
  `null_expectation_rankSum_eq`, `null_variance_rankSum_eq`.
- **Section 3.2 tied example ($N = 5$, $n_1 = 2$, ranks $(1, 2.5, 2.5, 4, 5)$)**:
  `ex32Sample`, `ex32Ranks`, `ex32RanksTwo`, `rankEulerPoly_ex32_expansion`,
  `rankEulerPoly_eq_of_pattern11`, `rankSumCount_ex32_eq_quasipartitionCount`,
  `nullRankSumProb_ex32_eq`, `nullRankSumProb_eq_of_pattern11`, `ex32_moments_of_pattern11`.
- **Section 5 tie-pattern table and unconditional null distribution ($N = 5$, $n_1 = 2$)**:
  `fin5_pattern0`–`fin5_pattern15`, `nullRankSumProb_fin5_of_patternOfTuple`,
  `unconditionalRankSumProb_fin5_two_symbolic`, `unconditionalRankSumProb_fin5_two_sum_eq_one`,
  `unconditionalRankSumProb_fin5_no_ties`, `unconditionalRankSumProb_fin5_uniform`.
- **Compiling errata counterexamples**:
  `erratum1_mannWhitneyU_eq1_counterexample`, `erratum1_repaired_identities`,
  `erratum2a_eval_zero_before_deriv_vanishes`, `erratum2a_ex32_witness`,
  `ex32RankPolyReal_iteratedDeriv_five_no_limit`,
  `ex32RankPolyReal_rlDeriv_fifteen_halves_no_limit`.

## Source correspondence

Anchored to `main.tex` (lines 315–563, plus the Mann–Whitney
relation in lines 102 and 202–204):

- Section 3.2 (`\label{rswt}`, `main.tex:315–395`): generalized Euler expansion, quasipartition
  pmf, doubled-weight bijection
  (`main.tex:384`), and null moments (`ex32_*`, `rankEulerPoly_ex32_expansion`,
  `rankSumCount_ex32_eq_quasipartitionCount`, `nullRankSumProb_ex32_eq`,
  `ex32_moments_of_pattern11`).
- Section 3.3 (`main.tex:397–441`): general tie-adjusted product, coefficient extraction
  (`rankEulerPoly_midrankTwo_coeff_z_eq_smul_iterate_derivative_eval_zero`,
  `nullRankSumProb_half_eq_double_iterate_derivative_eval_zero`), and tie-adjusted null moments
  (`null_expectation_rankSum_eq`, `null_variance_rankSum_eq`).
- Section 5 (`main.tex:457–563`): 16-row tie-pattern table (`fin5_pattern0`–`fin5_pattern15`),
  no-ties specialization (`unconditionalRankSumProb_fin5_no_ties`), uniform-pattern pmf
  (`unconditionalRankSumProb_fin5_uniform`), and symbolic unconditional pmf
  (`unconditionalRankSumProb_fin5_two_symbolic`).

## Formalization Notes

1. First-section Mann–Whitney relation (`main.tex:102` vs. `main.tex:202–204`): writes
   `U := n₁ n₂ + n₂(n₂ + 1)/2 - W` where `W` is the rank-sum of the sample of size `n₁`; for
   unequal sample sizes (`n₁ = 1, n₂ = 2`, `x = ![1]`, `y = ![2, 3]`), this yields `4`, matching
   neither `mannWhitneyU x y = 0` nor `mannWhitneyU y x = 2`
   (`erratum1_mannWhitneyU_eq1_counterexample`).
2. Section 3.3 unnumbered display (`main.tex:419–428`):
   (a) evaluates `E(z, q)` at `z = 0` prior to `n₁`-fold differentiation in `z`, yielding `0` for
   all `n₁ ≥ 1` (`erratum2a_eval_zero_before_deriv_vanishes`);
   (b) evaluates `w`-fold ordinary/fractional `q`-derivatives at `q = 0` after extracting the
   `z^{n₁}`-coefficient; on the Section 3.2 tied polynomial `ex32RankPolyReal`, both the
   5th ordinary derivative (`w = 5`) and the Riemann–Liouville derivative of order `15 / 2`
   (`w = 15 / 2`) diverge as `q → 0+` (`ex32RankPolyReal_iteratedDeriv_five_no_limit`,
   `ex32RankPolyReal_rlDeriv_fifteen_halves_no_limit`).
-/

@[expose] public section

open MeasureTheory Polynomial Filter ProbabilityTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2409_05741

/-! ### General Generating Function Extraction and Tie-Adjusted Null Moments -/

section GeneralTheory

variable {ι : Type*} [Fintype ι]

private lemma iterate_derivative_smul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (m : ℕ) (c : R) (p : A[X]) :
    Polynomial.derivative^[m] (c • p) = c • Polynomial.derivative^[m] p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_smul, ih, ← Function.iterate_succ_apply]

/-- Extracting the `z^{n₁}`-coefficient of `rankEulerPoly ℝ (midrankTwo z)` via `n₁`-fold
`z`-differentiation evaluated at `z = 0`. -/
theorem rankEulerPoly_midrankTwo_coeff_z_eq_smul_iterate_derivative_eval_zero
    (z : ι → ℝ) (n₁ : ℕ) :
    ((n₁.factorial : ℝ)⁻¹ •
        (Polynomial.derivative^[n₁] (rankEulerPoly ℝ (midrankTwo z))).eval 0) =
      (rankEulerPoly ℝ (midrankTwo z)).coeff n₁ :=
  rankEulerPoly_coeff_z_eq_smul_iterate_derivative_eval_zero ℝ (midrankTwo z) n₁

/-- Variant of `z^{n₁}`-coefficient extraction with scalar scaling inside `Polynomial.eval 0`. -/
theorem rankEulerPoly_midrankTwo_coeff_z_eq_eval_zero_smul_iterate_derivative
    (z : ι → ℝ) (n₁ : ℕ) :
    ((n₁.factorial : ℝ)⁻¹ •
        Polynomial.derivative^[n₁] (rankEulerPoly ℝ (midrankTwo z))).eval 0 =
      (rankEulerPoly ℝ (midrankTwo z)).coeff n₁ := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_zero_eq_eval_zero]
  exact rankEulerPoly_midrankTwo_coeff_z_eq_smul_iterate_derivative_eval_zero z n₁

/-- Extracting `nullRankSumProb z n₁ (m / 2)` as the `x^m`-coefficient of the `n₁`-fold
`z`-derivative evaluated at `z = 0`, divided by `Nat.choose (Fintype.card ι) n₁`. -/
theorem nullRankSumProb_half_eq_coeff_iterate_derivative_eval_zero
    (z : ι → ℝ) (n₁ m : ℕ) :
    nullRankSumProb z n₁ ((m : ℝ) / 2) =
      ((((n₁.factorial : ℝ)⁻¹ •
          Polynomial.derivative^[n₁] (rankEulerPoly ℝ (midrankTwo z))).eval 0).coeff m) /
        ((Fintype.card ι).choose n₁ : ℝ) := by
  rw [rankEulerPoly_midrankTwo_coeff_z_eq_eval_zero_smul_iterate_derivative,
    rankEulerPoly_midrankTwo_coeff_z_coeff_x, nullRankSumProb_def,
    rankSumCount_eq_quasipartitionCount_of_half]

/-- Extracting `nullRankSumProb z n₁ (m / 2)` by differentiating `n₁` times in `z` at `z = 0` and
then differentiating `m` times in the squared-weight variable `x` at `x = 0`. -/
theorem nullRankSumProb_half_eq_double_iterate_derivative_eval_zero
    (z : ι → ℝ) (n₁ m : ℕ) :
    nullRankSumProb z n₁ ((m : ℝ) / 2) =
      ((Fintype.card ι).choose n₁ : ℝ)⁻¹ * (m.factorial : ℝ)⁻¹ *
        (Polynomial.derivative^[m]
          (((n₁.factorial : ℝ)⁻¹ •
            Polynomial.derivative^[n₁] (rankEulerPoly ℝ (midrankTwo z))).eval 0)).eval 0 := by
  let q : ℝ[X] :=
    ((n₁.factorial : ℝ)⁻¹ • Polynomial.derivative^[n₁] (rankEulerPoly ℝ (midrankTwo z))).eval 0
  have hder : (Polynomial.derivative^[m] q).eval 0 = (m.factorial : ℝ) * q.coeff m := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [nullRankSumProb_half_eq_coeff_iterate_derivative_eval_zero, div_eq_inv_mul]
  change ((Fintype.card ι).choose n₁ : ℝ)⁻¹ * q.coeff m =
    ((Fintype.card ι).choose n₁ : ℝ)⁻¹ * (m.factorial : ℝ)⁻¹ * (Polynomial.derivative^[m] q).eval 0
  rw [hder, mul_assoc, inv_mul_cancel_left₀ hm, mul_comm]

/-- Repaired factorial form of the double-derivative extraction formula when `n₁ ≤ Fintype.card ι`,
written with `n₂ = Fintype.card ι - n₁`. -/
theorem nullRankSumProb_half_eq_factorial_iterate_derivative_eval_zero
    (z : ι → ℝ) {n₁ : ℕ} (hn : n₁ ≤ Fintype.card ι) (m : ℕ) :
    nullRankSumProb z n₁ ((m : ℝ) / 2) =
      (((Fintype.card ι - n₁).factorial : ℝ) /
          ((m.factorial : ℝ) * ((Fintype.card ι).factorial : ℝ))) *
        (Polynomial.derivative^[m]
          ((Polynomial.derivative^[n₁] (rankEulerPoly ℝ (midrankTwo z))).eval 0)).eval 0 := by
  have hev : (((n₁.factorial : ℝ)⁻¹ •
        Polynomial.derivative^[n₁] (rankEulerPoly ℝ (midrankTwo z))).eval 0) =
      (n₁.factorial : ℝ)⁻¹ •
        ((Polynomial.derivative^[n₁] (rankEulerPoly ℝ (midrankTwo z))).eval 0) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_zero_eq_eval_zero]
  rw [nullRankSumProb_half_eq_double_iterate_derivative_eval_zero, hev, iterate_derivative_smul,
    ← Polynomial.coeff_zero_eq_eval_zero, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_zero_eq_eval_zero, smul_eq_mul]
  have hnat := Nat.choose_mul_factorial_mul_factorial hn
  have hreal : ((Fintype.card ι).choose n₁ : ℝ) * (n₁.factorial : ℝ) *
      ((Fintype.card ι - n₁).factorial : ℝ) = ((Fintype.card ι).factorial : ℝ) := by
    exact_mod_cast hnat
  have hc : ((Fintype.card ι).choose n₁ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hn1 : (n₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n₁)
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hN : ((Fintype.card ι).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hreal]
  field_simp [hc, hn1, hm, hN]

/-- Fiberwise expectation/moment bridge expressing a sum over half-integer null probabilities as
the average over `n₁`-element subsets. -/
theorem sum_range_mul_nullRankSumProb_eq_div_choose (z : ι → ℝ) (n₁ : ℕ) (g : ℝ → ℝ) :
    ∑ m ∈ Finset.range (Fintype.card ι * (Fintype.card ι + 1) + 1),
        g ((m : ℝ) / 2) * nullRankSumProb z n₁ ((m : ℝ) / 2) =
      (∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁, g (subsetRankSum z s)) /
        ((Fintype.card ι).choose n₁ : ℝ) := by
  classical
  simp_rw [nullRankSumProb_def, rankSumCount_eq_quasipartitionCount_of_half,
    quasipartitionCount_def]
  have hterm : ∀ m : ℕ,
      g ((m : ℝ) / 2) *
          ((((Finset.univ.powersetCard n₁).filter fun s : Finset ι ↦
            ∑ i ∈ s, midrankTwo z i = m).card : ℝ) / ((Fintype.card ι).choose n₁ : ℝ)) =
        (∑ s ∈ (Finset.univ.powersetCard n₁).filter
            (fun s : Finset ι ↦ ∑ i ∈ s, midrankTwo z i = m), g (subsetRankSum z s)) /
          ((Fintype.card ι).choose n₁ : ℝ) := by
    intro m
    have hsum :
        ∑ s ∈ (Finset.univ.powersetCard n₁).filter
            (fun s : Finset ι ↦ ∑ i ∈ s, midrankTwo z i = m), g (subsetRankSum z s) =
          (((Finset.univ.powersetCard n₁).filter
            (fun s : Finset ι ↦ ∑ i ∈ s, midrankTwo z i = m)).card : ℝ) * g ((m : ℝ) / 2) := by
      calc ∑ s ∈ (Finset.univ.powersetCard n₁).filter
              (fun s : Finset ι ↦ ∑ i ∈ s, midrankTwo z i = m), g (subsetRankSum z s)
          = ∑ _s ∈ (Finset.univ.powersetCard n₁).filter
              (fun s : Finset ι ↦ ∑ i ∈ s, midrankTwo z i = m), g ((m : ℝ) / 2) := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            rw [subsetRankSum_eq_half_subsetRankSumTwo, subsetRankSumTwo_def,
              (Finset.mem_filter.mp hs).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum]; ring
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  refine Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι).powersetCard n₁)
    (t := Finset.range (Fintype.card ι * (Fintype.card ι + 1) + 1))
    (g := fun s ↦ ∑ i ∈ s, midrankTwo z i) ?_ (fun s ↦ g (subsetRankSum z s))
  intro s _
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans (sum_midrankTwo_univ z).le

/-- General tie-adjusted null expectation of the rank-sum statistic in terms of sample sizes
`n₁` and `n₂ = Fintype.card ι - n₁`. -/
theorem null_expectation_rankSum_eq (z : ι → ℝ) {n₁ : ℕ} (hn : n₁ ≤ Fintype.card ι) :
    let n₂ := Fintype.card ι - n₁
    ((∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁, subsetRankSum z s) /
        ((Fintype.card ι).choose n₁ : ℝ) =
      (n₁ : ℝ) * ((n₁ : ℝ) + (n₂ : ℝ) + 1) / 2) ∧
      (∑ m ∈ Finset.range (Fintype.card ι * (Fintype.card ι + 1) + 1),
          ((m : ℝ) / 2) * nullRankSumProb z n₁ ((m : ℝ) / 2) =
        (n₁ : ℝ) * ((n₁ : ℝ) + (n₂ : ℝ) + 1) / 2) := by
  intro n₂
  have hn2 : (n₁ : ℝ) + (n₂ : ℝ) = (Fintype.card ι : ℝ) := by
    dsimp [n₂]; rw [Nat.cast_sub hn]; ring
  have hmean := mean_subsetRankSum_powersetCard z hn
  rw [← hn2] at hmean
  exact ⟨hmean, (sum_range_mul_nullRankSumProb_eq_div_choose z n₁ id).trans hmean⟩

/-- General tie-adjusted null variance of the rank-sum statistic in terms of `n₁`,
`n₂ = Fintype.card ι - n₁`, and `∑ i, (midrank z i) ^ 2`. -/
theorem null_variance_rankSum_eq (z : ι → ℝ) {n₁ : ℕ}
    (hN2 : 2 ≤ Fintype.card ι) (hn : n₁ ≤ Fintype.card ι) :
    let n₂ := Fintype.card ι - n₁
    let μ := (n₁ : ℝ) * ((n₁ : ℝ) + (n₂ : ℝ) + 1) / 2
    ((∑ s ∈ (Finset.univ : Finset ι).powersetCard n₁, (subsetRankSum z s - μ) ^ 2) /
        ((Fintype.card ι).choose n₁ : ℝ) =
      (n₁ : ℝ) * (n₂ : ℝ) / ((n₁ : ℝ) + (n₂ : ℝ) - 1) *
        ((∑ i : ι, (midrank z i) ^ 2) / ((n₁ : ℝ) + (n₂ : ℝ)) -
          ((n₁ : ℝ) + (n₂ : ℝ) + 1) ^ 2 / 4)) ∧
      (∑ m ∈ Finset.range (Fintype.card ι * (Fintype.card ι + 1) + 1),
          (((m : ℝ) / 2) - μ) ^ 2 * nullRankSumProb z n₁ ((m : ℝ) / 2) =
        (n₁ : ℝ) * (n₂ : ℝ) / ((n₁ : ℝ) + (n₂ : ℝ) - 1) *
          ((∑ i : ι, (midrank z i) ^ 2) / ((n₁ : ℝ) + (n₂ : ℝ)) -
            ((n₁ : ℝ) + (n₂ : ℝ) + 1) ^ 2 / 4)) := by
  intro n₂ μ
  have hn2 : (n₁ : ℝ) + (n₂ : ℝ) = (Fintype.card ι : ℝ) := by
    dsimp [n₂]; rw [Nat.cast_sub hn]; ring
  have hvar := variance_subsetRankSum_powersetCard z hN2 hn
  have hμ : μ = (n₁ : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 := by dsimp [μ]; rw [hn2]
  rw [← hμ, ← hn2] at hvar
  refine ⟨hvar, ?_⟩
  rw [sum_range_mul_nullRankSumProb_eq_div_choose z n₁ (fun w ↦ (w - μ) ^ 2)]
  exact hvar

end GeneralTheory

/-! ### Worked Tied Example ($N = 5$, $n_1 = 2$, Ranks $(1, 2.5, 2.5, 4, 5)$) -/

section Section32Example

/-- Concrete `Fin 5` sample `![10, 20, 20, 40, 50]` realizing a single two-way tie at positions
`1` and `2`. -/
def ex32Sample : Fin 5 → ℝ := ![10, 20, 20, 40, 50]

/-- Midrank tuple `(1, 2.5, 2.5, 4, 5)` for the tied `Fin 5` example. -/
noncomputable def ex32Ranks : Fin 5 → ℝ := ![1, 5 / 2, 5 / 2, 4, 5]

/-- Doubled midrank tuple `(2, 5, 5, 8, 10)` for the tied `Fin 5` example. -/
def ex32RanksTwo : Fin 5 → ℕ := ![2, 5, 5, 8, 10]

/-- `ex32Sample` has midranks `ex32Ranks` and doubled midranks `ex32RanksTwo`. -/
theorem midrank_ex32Sample :
    midrankTwo ex32Sample = ex32RanksTwo ∧ midrank ex32Sample = ex32Ranks := by
  have hm := midrank_fin5_tied_witness
  change midrank ex32Sample 0 = 1 ∧ midrank ex32Sample 1 = 5 / 2 ∧
      midrank ex32Sample 2 = 5 / 2 ∧ midrank ex32Sample 3 = 4 ∧
      midrank ex32Sample 4 = 5 ∧ _ at hm
  have hr : midrank ex32Sample = ex32Ranks := by
    ext i
    fin_cases i
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2.1
    · exact hm.2.2.2.1
    · exact hm.2.2.2.2.1
  have hm_eq : ∀ i : Fin 5, (ex32RanksTwo i : ℝ) = 2 * ex32Ranks i := fun i ↦ by
    fin_cases i <;> simp [ex32RanksTwo, ex32Ranks] <;> norm_num
  have hr2 : midrankTwo ex32Sample = ex32RanksTwo := by
    ext i
    have hi : (midrankTwo ex32Sample i : ℝ) = (ex32RanksTwo i : ℝ) := by
      have h := congrFun hr i
      rw [midrank_def] at h
      rw [hm_eq i, ← h]; ring
    exact_mod_cast hi
  exact ⟨hr2, hr⟩

/-- `ex32Ranks` has doubled midranks `ex32RanksTwo` and is fixed by `midrank`. -/
theorem midrank_ex32Ranks :
    midrankTwo ex32Ranks = ex32RanksTwo ∧ midrank ex32Ranks = ex32Ranks := by
  have h1 : midrankTwo ex32Ranks = ex32RanksTwo := by
    ext i; rw [← midrank_ex32Sample.2, midrankTwo_midrank, midrank_ex32Sample.1]
  have h2 : midrank ex32Ranks = ex32Ranks := by
    ext i; rw [← midrank_ex32Sample.2, midrank_midrank]
  exact ⟨h1, h2⟩

/-- `ex32Sample` realizes tie pattern `11` (`1011` in binary). -/
theorem patternOfTuple_ex32Sample : patternOfTuple ex32Sample = patternOfFin 5 11 := by
  have hmono : Monotone (ex32Sample ∘ (Equiv.refl (Fin 5))) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [ex32Sample] at hij ⊢ <;> norm_num
  have hsort : ∀ i : Fin 5, ex32Sample (Tuple.sort ex32Sample i) = ex32Sample i :=
    fun i ↦ congrFun (Tuple.unique_monotone (Tuple.monotone_sort ex32Sample) hmono) i
  ext k
  rw [patternOfTuple_def, hsort, hsort, patternOfFin_def, patternEquivFin_symm_apply]
  fin_cases k
  · rw [show ex32Sample ⟨0, by decide⟩ = 10 by rfl, show ex32Sample ⟨1, by decide⟩ = 20 by rfl,
      decide_eq_true (by norm_num : (10 : ℝ) < 20)]
    decide
  · rw [show ex32Sample ⟨1, by decide⟩ = 20 by rfl, show ex32Sample ⟨2, by decide⟩ = 20 by rfl,
      decide_eq_false (by norm_num : ¬ (20 : ℝ) < 20)]
    decide
  · rw [show ex32Sample ⟨2, by decide⟩ = 20 by rfl, show ex32Sample ⟨3, by decide⟩ = 40 by rfl,
      decide_eq_true (by norm_num : (20 : ℝ) < 40)]
    decide
  · rw [show ex32Sample ⟨3, by decide⟩ = 40 by rfl, show ex32Sample ⟨4, by decide⟩ = 50 by rfl,
      decide_eq_true (by norm_num : (40 : ℝ) < 50)]
    decide

private def natSampleOfPattern (b : Fin 4 → Bool) (i : Fin 5) : ℕ :=
  ∑ j ∈ (Finset.univ : Finset (Fin 4)).filter (fun j ↦ j.1 < i.1), if b j then 1 else 0

private def natMidrankTwo (s : Fin 5 → ℕ) (i : Fin 5) : ℕ :=
  2 * (Finset.univ.filter fun j : Fin 5 ↦ s j < s i).card +
    (Finset.univ.filter fun j : Fin 5 ↦ s j = s i).card + 1

private lemma canonicalRankTwoOfPattern_fin5_eq_natMidrankTwo (k : Fin 16) (i : Fin 5) :
    canonicalRankTwoOfPattern 5 (patternOfFin 5 k) i =
      natMidrankTwo (natSampleOfPattern (natToPattern 4 k.1)) i := by
  have hs : ∀ j : Fin 5,
      canonicalSampleOfPattern 5 (patternOfFin 5 k) j =
        (natSampleOfPattern (natToPattern 4 k.1) j : ℝ) := fun j ↦ by
    rw [canonicalSampleOfPattern_def, natSampleOfPattern, patternOfFin_def,
      patternEquivFin_symm_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp
  rw [canonicalRankTwoOfPattern_def, midrankTwo_def, natMidrankTwo]
  have h1 : (Finset.univ.filter fun j : Fin 5 ↦
        canonicalSampleOfPattern 5 (patternOfFin 5 k) j <
          canonicalSampleOfPattern 5 (patternOfFin 5 k) i) =
      Finset.univ.filter fun j : Fin 5 ↦
        natSampleOfPattern (natToPattern 4 k.1) j < natSampleOfPattern (natToPattern 4 k.1) i := by
    ext j; simp [hs, Nat.cast_lt]
  have h2 : (Finset.univ.filter fun j : Fin 5 ↦
        canonicalSampleOfPattern 5 (patternOfFin 5 k) j =
          canonicalSampleOfPattern 5 (patternOfFin 5 k) i) =
      Finset.univ.filter fun j : Fin 5 ↦
        natSampleOfPattern (natToPattern 4 k.1) j = natSampleOfPattern (natToPattern 4 k.1) i := by
    ext j; simp [hs]
  rw [h1, h2]

/-- Canonical ranks for `Fin 5` tie pattern `11` coincide with `ex32Ranks` and `ex32RanksTwo`. -/
theorem canonicalRankOfPattern_fin5_11 :
    canonicalRankTwoOfPattern 5 (patternOfFin 5 11) = ex32RanksTwo ∧
      canonicalRankOfPattern 5 (patternOfFin 5 11) = ex32Ranks := by
  have h2 : canonicalRankTwoOfPattern 5 (patternOfFin 5 11) = ex32RanksTwo := by
    ext i
    rw [canonicalRankTwoOfPattern_fin5_eq_natMidrankTwo]
    revert i; decide
  have h1 : canonicalRankOfPattern 5 (patternOfFin 5 11) = ex32Ranks := by
    ext i
    rw [canonicalRankOfPattern_def, midrank_def, ← canonicalRankTwoOfPattern_def, h2]
    fin_cases i <;> simp [ex32RanksTwo, ex32Ranks] <;> norm_num
  exact ⟨h2, h1⟩

/-- Any `z : Fin 5 → ℝ` with tie pattern `11` has generalized Euler polynomial equal to that of
`ex32RanksTwo`. -/
theorem rankEulerPoly_eq_of_pattern11 (A : Type*) [CommSemiring A] {z : Fin 5 → ℝ}
    (hz : patternOfTuple z = patternOfFin 5 11) :
    rankEulerPoly A (midrankTwo z) = rankEulerPoly A ex32RanksTwo := by
  rw [rankEulerPoly_def, rankEulerPoly_def]
  rw [← Equiv.prod_comp (Tuple.sort z)
    (fun i : Fin 5 ↦ 1 + Polynomial.X * Polynomial.C ((Polynomial.X : A[X]) ^ midrankTwo z i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [midrankTwo_sort_eq_canonicalRankTwoOfPattern, hz, canonicalRankOfPattern_fin5_11.1]

/-- Exact bivariate polynomial expansion of `rankEulerPoly ℝ (midrankTwo ex32Ranks)` in `(ℝ[X])[X]`
with doubled `q`-exponents for the five-observation two-way-tie example. -/
theorem rankEulerPoly_ex32_expansion :
    let q : ℝ[X] := Polynomial.X
    let Z : (ℝ[X])[X] := Polynomial.X
    rankEulerPoly ℝ (midrankTwo ex32Ranks) =
      1 +
        Polynomial.C (q ^ 2 + 2 * q ^ 5 + q ^ 8 + q ^ 10) * Z +
        Polynomial.C (2 * q ^ 7 + 2 * q ^ 10 + q ^ 12 + 2 * q ^ 13 + 2 * q ^ 15 + q ^ 18) * Z ^ 2 +
        Polynomial.C (q ^ 12 + 2 * q ^ 15 + 2 * q ^ 17 + q ^ 18 + 2 * q ^ 20 + 2 * q ^ 23) *
          Z ^ 3 +
        Polynomial.C (q ^ 20 + q ^ 22 + 2 * q ^ 25 + q ^ 28) * Z ^ 4 +
        Polynomial.C (q ^ 30) * Z ^ 5 := by
  intro q Z
  rw [midrank_ex32Ranks.1, rankEulerPoly_def, Fin.prod_univ_five]
  simp only [ex32RanksTwo, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

/-- Exact bivariate expansion of `rankEulerPoly ℝ (midrankTwo z)` for any sample `z : Fin 5 → ℝ`
realizing tie pattern `11`. -/
theorem rankEulerPoly_expansion_of_pattern11 {z : Fin 5 → ℝ}
    (hz : patternOfTuple z = patternOfFin 5 11) :
    let q : ℝ[X] := Polynomial.X
    let Z : (ℝ[X])[X] := Polynomial.X
    rankEulerPoly ℝ (midrankTwo z) =
      1 +
        Polynomial.C (q ^ 2 + 2 * q ^ 5 + q ^ 8 + q ^ 10) * Z +
        Polynomial.C (2 * q ^ 7 + 2 * q ^ 10 + q ^ 12 + 2 * q ^ 13 + 2 * q ^ 15 + q ^ 18) * Z ^ 2 +
        Polynomial.C (q ^ 12 + 2 * q ^ 15 + 2 * q ^ 17 + q ^ 18 + 2 * q ^ 20 + 2 * q ^ 23) *
          Z ^ 3 +
        Polynomial.C (q ^ 20 + q ^ 22 + 2 * q ^ 25 + q ^ 28) * Z ^ 4 +
        Polynomial.C (q ^ 30) * Z ^ 5 := by
  rw [rankEulerPoly_eq_of_pattern11 ℝ hz, ← midrank_ex32Ranks.1]
  exact rankEulerPoly_ex32_expansion

/-- Quasipartition doubling identity for the worked example: real rank-sum counts on `ex32Ranks`
at half-integer `m / 2` (or integer `w`) equal doubled integer quasipartition counts on
`ex32RanksTwo`. -/
theorem rankSumCount_ex32_eq_quasipartitionCount (m : ℕ) :
    rankSumCount ((m : ℝ) / 2) 2 ex32Ranks = quasipartitionCount m 2 ex32RanksTwo ∧
      rankSumCount (m : ℝ) 2 ex32Ranks = quasipartitionCount (2 * m) 2 ex32RanksTwo := by
  refine ⟨?_, ?_⟩
  · rw [rankSumCount_eq_quasipartitionCount_of_half, midrank_ex32Ranks.1]
  · rw [← midrank_ex32Ranks.1, ← rankSumCount_eq_quasipartitionCount_of_half]
    simp

/-- General quasipartition doubling invariance for arbitrary doubled weights `2 * r`. -/
theorem quasipartitionCount_double_ranks {ι : Type*} [Fintype ι] (w k : ℕ) (r : ι → ℕ) :
    quasipartitionCount (2 * w) k (fun i ↦ 2 * r i) = quasipartitionCount w k r :=
  quasipartitionCount_double_eq w k r

/-- Exact conditional null probability mass function for any `z : Fin 5 → ℝ` with tie pattern
`11`, derived from `rankEulerPoly_expansion_of_pattern11`. -/
theorem nullRankSumProb_eq_of_pattern11 {z : Fin 5 → ℝ}
    (hz : patternOfTuple z = patternOfFin 5 11) (w : ℝ) :
    nullRankSumProb z 2 w =
      if w = 7 / 2 then 2 / 10 else if w = 5 then 2 / 10 else
      if w = 6 then 1 / 10 else if w = 13 / 2 then 2 / 10 else
      if w = 15 / 2 then 2 / 10 else if w = 9 then 1 / 10 else 0 := by
  have h52 : (Fintype.card (Fin 5)).choose 2 = 10 := by decide
  have hZ : (rankEulerPoly ℝ (midrankTwo z)).coeff 2 =
      2 * (Polynomial.X : ℝ[X]) ^ 7 + 2 * Polynomial.X ^ 10 + Polynomial.X ^ 12 +
        2 * Polynomial.X ^ 13 + 2 * Polynomial.X ^ 15 + Polynomial.X ^ 18 := by
    rw [rankEulerPoly_expansion_of_pattern11 hz]
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow]
    norm_num
  have hval : ∀ m : ℕ, nullRankSumProb z 2 ((m : ℝ) / 2) =
      ((2 * (Polynomial.X : ℝ[X]) ^ 7 + 2 * Polynomial.X ^ 10 + Polynomial.X ^ 12 +
        2 * Polynomial.X ^ 13 + 2 * Polynomial.X ^ 15 + Polynomial.X ^ 18).coeff m) / 10 := by
    intro m
    rw [nullRankSumProb_def, h52, ← rankEulerPoly_midrankTwo_coeff_z_coeff_x ℝ z 2 m, hZ]
    norm_num
  by_cases h35 : w = 7 / 2
  · subst h35; simpa [Polynomial.coeff_X_pow] using hval 7
  by_cases h5 : w = 5
  · subst h5
    have h := hval 10
    norm_num [Polynomial.coeff_X_pow] at h ⊢
    exact h
  by_cases h6 : w = 6
  · subst h6
    have h := hval 12
    norm_num [Polynomial.coeff_X_pow] at h ⊢
    exact h
  by_cases h65 : w = 13 / 2
  · subst h65
    have h := hval 13
    norm_num [Polynomial.coeff_X_pow] at h ⊢
    exact h
  by_cases h75 : w = 15 / 2
  · subst h75
    have h := hval 15
    norm_num [Polynomial.coeff_X_pow] at h ⊢
    exact h
  by_cases h9 : w = 9
  · subst h9
    have h := hval 18
    norm_num [Polynomial.coeff_X_pow] at h ⊢
    exact h
  rw [ite_eq_right h35, ite_eq_right h5, ite_eq_right h6, ite_eq_right h65,
    ite_eq_right h75, ite_eq_right h9]
  by_cases hm : ∃ m : ℕ, w = (m : ℝ) / 2
  · obtain ⟨m, rfl⟩ := hm
    have hm7 : m ≠ 7 := fun h ↦ h35 (by subst h; norm_num)
    have hm10 : m ≠ 10 := fun h ↦ h5 (by subst h; norm_num)
    have hm12 : m ≠ 12 := fun h ↦ h6 (by subst h; norm_num)
    have hm13 : m ≠ 13 := fun h ↦ h65 (by subst h; norm_num)
    have hm15 : m ≠ 15 := fun h ↦ h75 (by subst h; norm_num)
    have hm18 : m ≠ 18 := fun h ↦ h9 (by subst h; norm_num)
    rw [hval m]
    simp [Polynomial.coeff_X_pow, hm7, hm10, hm12, hm13, hm15, hm18]
  · push Not at hm
    rw [nullRankSumProb_def, rankSumCount_eq_zero_of_forall_ne hm, Nat.cast_zero, zero_div]

/-- Exact conditional null probability mass function for the concrete tied sample `ex32Sample`. -/
theorem nullRankSumProb_ex32_eq (w : ℝ) :
    nullRankSumProb ex32Sample 2 w =
      if w = 7 / 2 then 2 / 10 else if w = 5 then 2 / 10 else
      if w = 6 then 1 / 10 else if w = 13 / 2 then 2 / 10 else
      if w = 15 / 2 then 2 / 10 else if w = 9 then 1 / 10 else 0 :=
  nullRankSumProb_eq_of_pattern11 patternOfTuple_ex32Sample w

/-- Exact null expectation `6`, second moment `777 / 20` (`38.85`), and variance `57 / 20`
(`2.85`) for any `Fin 5` sample with tie pattern `11`. -/
theorem ex32_moments_of_pattern11 {z : Fin 5 → ℝ}
    (hz : patternOfTuple z = patternOfFin 5 11) :
    ((∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, subsetRankSum z s) /
        ((5 : ℕ).choose 2 : ℝ) = 6) ∧
      ((∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, (subsetRankSum z s) ^ 2) /
          ((5 : ℕ).choose 2 : ℝ) = 777 / 20) ∧
      ((∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, (subsetRankSum z s - 6) ^ 2) /
          ((5 : ℕ).choose 2 : ℝ) = 57 / 20) ∧
      (∑ m ∈ Finset.range 31, ((m : ℝ) / 2) * nullRankSumProb z 2 ((m : ℝ) / 2) = 6) ∧
      (∑ m ∈ Finset.range 31, ((m : ℝ) / 2) ^ 2 * nullRankSumProb z 2 ((m : ℝ) / 2) =
        777 / 20) := by
  have hmean : (∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, subsetRankSum z s) /
      ((5 : ℕ).choose 2 : ℝ) = 6 := by
    have hm := mean_subsetRankSum_powersetCard z (n₁ := 2) (by decide)
    simp only [Fintype.card_fin] at hm
    rw [hm]; norm_num
  have hsum_sq : ∑ i : Fin 5, (midrank z i) ^ 2 = 109 / 2 := by
    rw [← Equiv.sum_comp (Tuple.sort z) (fun i : Fin 5 ↦ (midrank z i) ^ 2)]
    have hmr : ∀ i : Fin 5, midrank z (Tuple.sort z i) = ex32Ranks i := fun i ↦ by
      rw [midrank_sort_eq_canonicalRankOfPattern, hz, canonicalRankOfPattern_fin5_11.2]
    simp_rw [hmr, Fin.sum_univ_five, ex32Ranks, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hvar : (∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, (subsetRankSum z s - 6) ^ 2) /
      ((5 : ℕ).choose 2 : ℝ) = 57 / 20 := by
    have hv := variance_subsetRankSum_powersetCard z (n₁ := 2) (by decide) (by decide)
    simp only [Fintype.card_fin, hsum_sq] at hv
    norm_num at hv
    exact hv
  have hpmf1 : ∑ m ∈ Finset.range 31, ((m : ℝ) / 2) * nullRankSumProb z 2 ((m : ℝ) / 2) = 6 := by
    simpa [Fintype.card_fin] using
      (sum_range_mul_nullRankSumProb_eq_div_choose z 2 id).trans hmean
  have hpmf2 :
      ∑ m ∈ Finset.range 31, ((m : ℝ) / 2) ^ 2 * nullRankSumProb z 2 ((m : ℝ) / 2) = 777 / 20 := by
    simp_rw [nullRankSumProb_eq_of_pattern11 hz]
    rw [Finset.sum_range_succ]
    simp [Finset.sum_range_succ]
    norm_num
  have hsq : (∑ s ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, (subsetRankSum z s) ^ 2) /
      ((5 : ℕ).choose 2 : ℝ) = 777 / 20 := by
    have hb := sum_range_mul_nullRankSumProb_eq_div_choose z 2 (fun w ↦ w ^ 2)
    simpa [Fintype.card_fin] using hb.symm.trans hpmf2
  exact ⟨hmean, hsq, hvar, hpmf1, hpmf2⟩

end Section32Example

/-! ### Complete 16-Pattern Table and Unconditional Null Distribution ($N = 5$, $n_1 = 2$) -/

section Section5Unconditional

private lemma fin5_powersetCard_two_eq :
    (Finset.univ : Finset (Finset (Fin 5))).filter (fun s ↦ s.card = 2) =
      {({0, 1} : Finset (Fin 5)), {0, 2}, {0, 3}, {0, 4},
       {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} := by
  ext s
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hs⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  · intro hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨Finset.mem_univ _, by decide⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨Finset.mem_univ _, by decide⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨Finset.mem_univ _, by decide⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨Finset.mem_univ _, by decide⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨Finset.mem_univ _, by decide⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨Finset.mem_univ _, by decide⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨Finset.mem_univ _, by decide⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨Finset.mem_univ _, by decide⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨Finset.mem_univ _, by decide⟩
    rw [Finset.mem_singleton] at hs; subst hs
    exact ⟨Finset.mem_univ _, by decide⟩

private lemma finset_sum_ten (f : Finset (Fin 5) → ℕ) :
    ∑ s ∈ {({0, 1} : Finset (Fin 5)), {0, 2}, {0, 3}, {0, 4},
        {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}}, f s =
      f {0, 1} + f {0, 2} + f {0, 3} + f {0, 4} + f {1, 2} +
        f {1, 3} + f {1, 4} + f {2, 3} + f {2, 4} + f {3, 4} := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma quasipartitionCount_fin5_vec (m a b c d e : ℕ) :
    quasipartitionCount m 2 (![a, b, c, d, e] : Fin 5 → ℕ) =
      (if a + b = m then 1 else 0) + (if a + c = m then 1 else 0) +
      (if a + d = m then 1 else 0) + (if a + e = m then 1 else 0) +
      (if b + c = m then 1 else 0) + (if b + d = m then 1 else 0) +
      (if b + e = m then 1 else 0) + (if c + d = m then 1 else 0) +
      (if c + e = m then 1 else 0) + (if d + e = m then 1 else 0) := by
  classical
  rw [quasipartitionCount_def, Finset.powersetCard_eq_filter]
  have hflt : ((Finset.univ : Finset (Fin 5)).powerset.filter (fun s ↦ s.card = 2)) =
      {({0, 1} : Finset (Fin 5)), {0, 2}, {0, 3}, {0, 4},
       {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} := by
    rw [← fin5_powersetCard_two_eq]
    ext s; simp
  rw [hflt, Finset.card_filter, finset_sum_ten]
  rw [Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1),
    Finset.sum_pair (by decide : (0 : Fin 5) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 5) ≠ 3),
    Finset.sum_pair (by decide : (0 : Fin 5) ≠ 4),
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 2),
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 3),
    Finset.sum_pair (by decide : (1 : Fin 5) ≠ 4),
    Finset.sum_pair (by decide : (2 : Fin 5) ≠ 3),
    Finset.sum_pair (by decide : (2 : Fin 5) ≠ 4),
    Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)]
  rfl

private lemma fin5_midrankTwo_pair_bounds (x : Fin 5 → ℝ) {i j : Fin 5} (hij : i ≠ j) :
    6 ≤ midrankTwo x i + midrankTwo x j ∧ midrankTwo x i + midrankTwo x j ≤ 18 := by
  have hlo : ∀ y : Fin 5 → ℝ, 6 ≤ midrankTwo y i + midrankTwo y j := fun y ↦ by
    rcases lt_trichotomy (y i) (y j) with hlt | heq | hgt
    · have hi2 := midrankTwo_ge_two y i
      have hj4 : 4 ≤ midrankTwo y j := by
        have hlt_card : 1 ≤ (Finset.univ.filter fun u : Fin 5 ↦ y u < y j).card :=
          Finset.card_pos.mpr ⟨i, by simp [hlt]⟩
        have heq_card : 1 ≤ (Finset.univ.filter fun u : Fin 5 ↦ y u = y j).card :=
          Finset.card_pos.mpr ⟨j, by simp⟩
        rw [midrankTwo_def]; omega
      omega
    · have hge3 : ∀ u : Fin 5, y u = y i → 3 ≤ midrankTwo y u := fun u hu ↦ by
        have hsub : ({i, j} : Finset (Fin 5)) ⊆
            Finset.univ.filter fun v : Fin 5 ↦ y v = y u := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> simp [hu, heq]
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hij] at hc
        rw [midrankTwo_def]; omega
      have := hge3 i rfl
      have := hge3 j heq.symm
      omega
    · have hj2 := midrankTwo_ge_two y j
      have hi4 : 4 ≤ midrankTwo y i := by
        have hlt_card : 1 ≤ (Finset.univ.filter fun u : Fin 5 ↦ y u < y i).card :=
          Finset.card_pos.mpr ⟨j, by simp [hgt]⟩
        have heq_card : 1 ≤ (Finset.univ.filter fun u : Fin 5 ↦ y u = y i).card :=
          Finset.card_pos.mpr ⟨i, by simp⟩
        rw [midrankTwo_def]; omega
      omega
  refine ⟨hlo x, ?_⟩
  have hanti := hlo (-x)
  have hri := midrankTwo_comp_strictAnti (f := Neg.neg) (fun _ _ h ↦ neg_lt_neg h) x i
  have hrj := midrankTwo_comp_strictAnti (f := Neg.neg) (fun _ _ h ↦ neg_lt_neg h) x j
  have hle_i : midrankTwo x i ≤ 10 := by
    simpa [Fintype.card_fin] using midrankTwo_le_two_mul_card x i
  have hle_j : midrankTwo x j ≤ 10 := by
    simpa [Fintype.card_fin] using midrankTwo_le_two_mul_card x j
  simp only [Fintype.card_fin] at hri hrj
  change midrankTwo (-x) i = 12 - midrankTwo x i at hri
  change midrankTwo (-x) j = 12 - midrankTwo x j at hrj
  rw [hri, hrj] at hanti
  omega

private lemma fin5_pattern_spec (k : Fin 16) (a b c d e : ℕ) (R : Fin 5 → ℝ)
    (hr : ∀ i : Fin 5, natMidrankTwo (natSampleOfPattern (natToPattern 4 k.1)) i =
      (![a, b, c, d, e] : Fin 5 → ℕ) i)
    (hR : ∀ i : Fin 5, ((![a, b, c, d, e] : Fin 5 → ℕ) i : ℝ) / 2 = R i)
    (p : ℝ → ℝ)
    (h0 : ∀ w : ℝ, w ≠ 3 → w ≠ 7 / 2 → w ≠ 4 → w ≠ 9 / 2 → w ≠ 5 → w ≠ 11 / 2 →
      w ≠ 6 → w ≠ 13 / 2 → w ≠ 7 → w ≠ 15 / 2 → w ≠ 8 → w ≠ 17 / 2 → w ≠ 9 → p w = 0)
    (h1 : ∀ m : Fin 13, (quasipartitionCount (m.1 + 6) 2 (![a, b, c, d, e] : Fin 5 → ℕ) : ℝ) /
      10 = p (((m.1 + 6 : ℕ) : ℝ) / 2)) :
    canonicalRankOfPattern 5 (patternOfFin 5 k) = R ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 k)) 2 w = p w := by
  have hrank2 : canonicalRankTwoOfPattern 5 (patternOfFin 5 k) = ![a, b, c, d, e] := by
    ext i; rw [canonicalRankTwoOfPattern_fin5_eq_natMidrankTwo, hr]
  have hrank : canonicalRankOfPattern 5 (patternOfFin 5 k) = R := by
    ext i; rw [canonicalRankOfPattern_def, midrank_def, ← canonicalRankTwoOfPattern_def, hrank2, hR]
  refine ⟨hrank, fun w ↦ ?_⟩
  have h52 : (Fintype.card (Fin 5)).choose 2 = 10 := by decide
  have hm2 : midrankTwo (canonicalRankOfPattern 5 (patternOfFin 5 k)) = ![a, b, c, d, e] := by
    ext i
    rw [canonicalRankOfPattern_def, midrankTwo_midrank, ← canonicalRankTwoOfPattern_def, hrank2]
  by_cases hm : ∃ m : Fin 13, w = ((m.1 + 6 : ℕ) : ℝ) / 2
  · obtain ⟨m, rfl⟩ := hm
    rw [nullRankSumProb_def, h52, rankSumCount_eq_quasipartitionCount_of_half, hm2]
    exact h1 m
  · push Not at hm
    have hne : ∀ m : ℕ, 6 ≤ m → m ≤ 18 → w ≠ (m : ℝ) / 2 := fun m hlo hhi heq ↦
      hm ⟨m - 6, by omega⟩ (by rw [heq]; congr 1; exact_mod_cast (by omega : m = m - 6 + 6))
    have hne' : ∀ m : ℕ, 6 ≤ m → m ≤ 18 → ∀ q : ℝ, (m : ℝ) / 2 = q → w ≠ q :=
      fun m hlo hhi q hq heq ↦ hne m hlo hhi (heq.trans hq.symm)
    have hRHS : p w = 0 := h0 w
      (hne' 6 (by omega) (by omega) 3 (by norm_num))
      (hne' 7 (by omega) (by omega) (7 / 2) (by norm_num))
      (hne' 8 (by omega) (by omega) 4 (by norm_num))
      (hne' 9 (by omega) (by omega) (9 / 2) (by norm_num))
      (hne' 10 (by omega) (by omega) 5 (by norm_num))
      (hne' 11 (by omega) (by omega) (11 / 2) (by norm_num))
      (hne' 12 (by omega) (by omega) 6 (by norm_num))
      (hne' 13 (by omega) (by omega) (13 / 2) (by norm_num))
      (hne' 14 (by omega) (by omega) 7 (by norm_num))
      (hne' 15 (by omega) (by omega) (15 / 2) (by norm_num))
      (hne' 16 (by omega) (by omega) 8 (by norm_num))
      (hne' 17 (by omega) (by omega) (17 / 2) (by norm_num))
      (hne' 18 (by omega) (by omega) 9 (by norm_num))
    rw [hRHS, nullRankSumProb_def, h52]
    have hcnt0 : rankSumCount w 2 (canonicalRankOfPattern 5 (patternOfFin 5 k)) = 0 := by
      classical
      rw [rankSumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs hsum
      have hs2 := (Finset.mem_powersetCard.mp hs).2
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs2
      have hbnd := fin5_midrankTwo_pair_bounds (canonicalRankOfPattern 5 (patternOfFin 5 k)) hij
      have hss : subsetRankSum (canonicalRankOfPattern 5 (patternOfFin 5 k)) {i, j} =
          ((midrankTwo (canonicalRankOfPattern 5 (patternOfFin 5 k)) i +
            midrankTwo (canonicalRankOfPattern 5 (patternOfFin 5 k)) j : ℕ) : ℝ) / 2 := by
        rw [subsetRankSum_eq_half_subsetRankSumTwo, subsetRankSumTwo_def, Finset.sum_pair hij]
      rw [hss] at hsum
      exact hne _ hbnd.1 hbnd.2 hsum.symm
    rw [hcnt0, Nat.cast_zero, zero_div]

/-- Pattern `0` (`0000`): canonical midranks `(3, 3, 3, 3, 3)` and conditional null PMF. -/
theorem fin5_pattern0 :
    canonicalRankOfPattern 5 (patternOfFin 5 0) = ![3, 3, 3, 3, 3] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 0)) 2 w =
        if w = 6 then 1 else 0 :=
  fin5_pattern_spec 0 6 6 6 6 6 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `1` (`0001`): canonical midranks `(2.5, 2.5, 2.5, 2.5, 5)` and conditional null PMF. -/
theorem fin5_pattern1 :
    canonicalRankOfPattern 5 (patternOfFin 5 1) = ![5 / 2, 5 / 2, 5 / 2, 5 / 2, 5] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 1)) 2 w =
        if w = 5 then 6 / 10 else if w = 15 / 2 then 4 / 10 else 0 :=
  fin5_pattern_spec 1 5 5 5 5 10 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `2` (`0010`): canonical midranks `(2, 2, 2, 4.5, 4.5)` and conditional null PMF. -/
theorem fin5_pattern2 :
    canonicalRankOfPattern 5 (patternOfFin 5 2) = ![2, 2, 2, 9 / 2, 9 / 2] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 2)) 2 w =
        if w = 4 then 3 / 10 else if w = 13 / 2 then 6 / 10 else
        if w = 9 then 1 / 10 else 0 :=
  fin5_pattern_spec 2 4 4 4 9 9 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `3` (`0011`): canonical midranks `(2, 2, 2, 4, 5)` and conditional null PMF. -/
theorem fin5_pattern3 :
    canonicalRankOfPattern 5 (patternOfFin 5 3) = ![2, 2, 2, 4, 5] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 3)) 2 w =
        if w = 4 then 3 / 10 else if w = 6 then 3 / 10 else
        if w = 7 then 3 / 10 else if w = 9 then 1 / 10 else 0 :=
  fin5_pattern_spec 3 4 4 4 8 10 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `4` (`0100`): canonical midranks `(1.5, 1.5, 4, 4, 4)` and conditional null PMF. -/
theorem fin5_pattern4 :
    canonicalRankOfPattern 5 (patternOfFin 5 4) = ![3 / 2, 3 / 2, 4, 4, 4] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 4)) 2 w =
        if w = 3 then 1 / 10 else if w = 11 / 2 then 6 / 10 else
        if w = 8 then 3 / 10 else 0 :=
  fin5_pattern_spec 4 3 3 8 8 8 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `5` (`0101`): canonical midranks `(1.5, 1.5, 3.5, 3.5, 5)` and conditional null PMF. -/
theorem fin5_pattern5 :
    canonicalRankOfPattern 5 (patternOfFin 5 5) = ![3 / 2, 3 / 2, 7 / 2, 7 / 2, 5] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 5)) 2 w =
        if w = 3 then 1 / 10 else if w = 5 then 4 / 10 else
        if w = 13 / 2 then 2 / 10 else if w = 7 then 1 / 10 else
        if w = 17 / 2 then 2 / 10 else 0 :=
  fin5_pattern_spec 5 3 3 7 7 10 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `6` (`0110`): canonical midranks `(1.5, 1.5, 3, 4.5, 4.5)` and conditional null PMF. -/
theorem fin5_pattern6 :
    canonicalRankOfPattern 5 (patternOfFin 5 6) = ![3 / 2, 3 / 2, 3, 9 / 2, 9 / 2] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 6)) 2 w =
        if w = 3 then 1 / 10 else if w = 9 / 2 then 2 / 10 else
        if w = 6 then 4 / 10 else if w = 15 / 2 then 2 / 10 else
        if w = 9 then 1 / 10 else 0 :=
  fin5_pattern_spec 6 3 3 6 9 9 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `7` (`0111`): canonical midranks `(1.5, 1.5, 3, 4, 5)` and conditional null PMF. -/
theorem fin5_pattern7 :
    canonicalRankOfPattern 5 (patternOfFin 5 7) = ![3 / 2, 3 / 2, 3, 4, 5] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 7)) 2 w =
        if w = 3 then 1 / 10 else if w = 9 / 2 then 2 / 10 else
        if w = 11 / 2 then 2 / 10 else if w = 13 / 2 then 2 / 10 else
        if w = 7 then 1 / 10 else if w = 8 then 1 / 10 else
        if w = 9 then 1 / 10 else 0 :=
  fin5_pattern_spec 7 3 3 6 8 10 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `8` (`1000`): canonical midranks `(1, 3.5, 3.5, 3.5, 3.5)` and conditional null PMF. -/
theorem fin5_pattern8 :
    canonicalRankOfPattern 5 (patternOfFin 5 8) = ![1, 7 / 2, 7 / 2, 7 / 2, 7 / 2] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 8)) 2 w =
        if w = 9 / 2 then 4 / 10 else if w = 7 then 6 / 10 else 0 :=
  fin5_pattern_spec 8 2 7 7 7 7 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `9` (`1001`): canonical midranks `(1, 3, 3, 3, 5)` and conditional null PMF. -/
theorem fin5_pattern9 :
    canonicalRankOfPattern 5 (patternOfFin 5 9) = ![1, 3, 3, 3, 5] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 9)) 2 w =
        if w = 4 then 3 / 10 else if w = 6 then 4 / 10 else
        if w = 8 then 3 / 10 else 0 :=
  fin5_pattern_spec 9 2 6 6 6 10 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `10` (`1010`): canonical midranks `(1, 2.5, 2.5, 4.5, 4.5)` and conditional null PMF. -/
theorem fin5_pattern10 :
    canonicalRankOfPattern 5 (patternOfFin 5 10) = ![1, 5 / 2, 5 / 2, 9 / 2, 9 / 2] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 10)) 2 w =
        if w = 7 / 2 then 2 / 10 else if w = 5 then 1 / 10 else
        if w = 11 / 2 then 2 / 10 else if w = 7 then 4 / 10 else
        if w = 9 then 1 / 10 else 0 :=
  fin5_pattern_spec 10 2 5 5 9 9 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `11` (`1011`): canonical midranks `(1, 2.5, 2.5, 4, 5)` and conditional null PMF. -/
theorem fin5_pattern11 :
    canonicalRankOfPattern 5 (patternOfFin 5 11) = ![1, 5 / 2, 5 / 2, 4, 5] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 11)) 2 w =
        if w = 7 / 2 then 2 / 10 else if w = 5 then 2 / 10 else
        if w = 6 then 1 / 10 else if w = 13 / 2 then 2 / 10 else
        if w = 15 / 2 then 2 / 10 else if w = 9 then 1 / 10 else 0 :=
  fin5_pattern_spec 11 2 5 5 8 10 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `12` (`1100`): canonical midranks `(1, 2, 4, 4, 4)` and conditional null PMF. -/
theorem fin5_pattern12 :
    canonicalRankOfPattern 5 (patternOfFin 5 12) = ![1, 2, 4, 4, 4] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 12)) 2 w =
        if w = 3 then 1 / 10 else if w = 5 then 3 / 10 else
        if w = 6 then 3 / 10 else if w = 8 then 3 / 10 else 0 :=
  fin5_pattern_spec 12 2 4 8 8 8 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `13` (`1101`): canonical midranks `(1, 2, 3.5, 3.5, 5)` and conditional null PMF. -/
theorem fin5_pattern13 :
    canonicalRankOfPattern 5 (patternOfFin 5 13) = ![1, 2, 7 / 2, 7 / 2, 5] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 13)) 2 w =
        if w = 3 then 1 / 10 else if w = 9 / 2 then 2 / 10 else
        if w = 11 / 2 then 2 / 10 else if w = 6 then 1 / 10 else
        if w = 7 then 2 / 10 else if w = 17 / 2 then 2 / 10 else 0 :=
  fin5_pattern_spec 13 2 4 7 7 10 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `14` (`1110`): canonical midranks `(1, 2, 3, 4.5, 4.5)` and conditional null PMF. -/
theorem fin5_pattern14 :
    canonicalRankOfPattern 5 (patternOfFin 5 14) = ![1, 2, 3, 9 / 2, 9 / 2] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 14)) 2 w =
        if w = 3 then 1 / 10 else if w = 4 then 1 / 10 else
        if w = 5 then 1 / 10 else if w = 11 / 2 then 2 / 10 else
        if w = 13 / 2 then 2 / 10 else if w = 15 / 2 then 2 / 10 else
        if w = 9 then 1 / 10 else 0 :=
  fin5_pattern_spec 14 2 4 6 9 9 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Pattern `15` (`1111`, no ties): canonical midranks `(1, 2, 3, 4, 5)` and conditional null PMF.
-/
theorem fin5_pattern15 :
    canonicalRankOfPattern 5 (patternOfFin 5 15) = ![1, 2, 3, 4, 5] ∧
      ∀ w : ℝ, nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 15)) 2 w =
        if w = 3 then 1 / 10 else if w = 4 then 1 / 10 else
        if w = 5 then 2 / 10 else if w = 6 then 2 / 10 else
        if w = 7 then 2 / 10 else if w = 8 then 1 / 10 else
        if w = 9 then 1 / 10 else 0 :=
  fin5_pattern_spec 15 2 4 6 8 10 _ (by decide) (fun i ↦ by fin_cases i <;> norm_num) _
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [*])
    (fun m ↦ by fin_cases m <;> norm_num [quasipartitionCount_fin5_vec])

/-- Any `Fin 5` sample `x` with tie pattern `k` has the same conditional null distribution as
`canonicalRankOfPattern 5 (patternOfFin 5 k)`. -/
theorem nullRankSumProb_fin5_of_patternOfTuple {x : Fin 5 → ℝ} {k : Fin 16}
    (hx : patternOfTuple x = patternOfFin 5 k) (w : ℝ) :
    nullRankSumProb x 2 w =
      nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 k)) 2 w := by
  rw [nullRankSumProb_eq_canonicalRankOfPattern, hx]

private lemma sum_univ_fin16 {α : Type*} [AddCommMonoid α] (f : Fin 16 → α) :
    (∑ k : Fin 16, f k) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
        f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
    (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + f 15)))))))))))))) = _
  abel

/-- Exact symbolic unconditional null PMF for `N = 5`, `n₁ = 2` over arbitrary pattern weights
`p : Fin 16 → ℝ`. -/
theorem unconditionalRankSumProb_fin5_two_symbolic (p : Fin 16 → ℝ) (w : ℝ) :
    unconditionalRankSumProb 5 2 p w =
      if w = 3 then 1 / 10 * (p 4 + p 5 + p 6 + p 7 + p 12 + p 13 + p 14 + p 15) else
      if w = 7 / 2 then 2 / 10 * (p 10 + p 11) else
      if w = 4 then 3 / 10 * (p 2 + p 3 + p 9) + 1 / 10 * (p 14 + p 15) else
      if w = 9 / 2 then 2 / 10 * (p 6 + p 7 + 2 * p 8 + p 13) else
      if w = 5 then 6 / 10 * p 1 + 4 / 10 * p 5 + 1 / 10 * p 10 + 2 / 10 * p 11 +
        3 / 10 * p 12 + 1 / 10 * p 14 + 2 / 10 * p 15 else
      if w = 11 / 2 then 6 / 10 * p 4 + 2 / 10 * (p 7 + p 10 + p 13 + p 14) else
      if w = 6 then p 0 + 3 / 10 * (p 3 + p 12) + 4 / 10 * (p 6 + p 9) +
        1 / 10 * (p 11 + p 13) + 2 / 10 * p 15 else
      if w = 13 / 2 then 6 / 10 * p 2 + 2 / 10 * (p 5 + p 7 + p 11 + p 14) else
      if w = 7 then 3 / 10 * p 3 + 1 / 10 * (p 5 + p 7) + 6 / 10 * p 8 + 4 / 10 * p 10 +
        2 / 10 * (p 13 + p 15) else
      if w = 15 / 2 then 4 / 10 * p 1 + 2 / 10 * (p 6 + p 11 + p 14) else
      if w = 8 then 3 / 10 * (p 4 + p 9 + p 12) + 1 / 10 * (p 7 + p 15) else
      if w = 17 / 2 then 2 / 10 * (p 5 + p 13) else
      if w = 9 then 1 / 10 * (p 2 + p 3 + p 6 + p 7 + p 10 + p 11 + p 14 + p 15) else 0 := by
  rw [unconditionalRankSumProb_def]
  change (∑ k : Fin 16, p k *
      nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 k)) 2 w) = _
  rw [sum_univ_fin16, fin5_pattern0.2 w, fin5_pattern1.2 w, fin5_pattern2.2 w,
    fin5_pattern3.2 w, fin5_pattern4.2 w, fin5_pattern5.2 w, fin5_pattern6.2 w,
    fin5_pattern7.2 w, fin5_pattern8.2 w, fin5_pattern9.2 w, fin5_pattern10.2 w,
    fin5_pattern11.2 w, fin5_pattern12.2 w, fin5_pattern13.2 w, fin5_pattern14.2 w,
    fin5_pattern15.2 w]
  by_cases h3 : w = 3
  · subst h3; norm_num; ring
  by_cases h35 : w = 7 / 2
  · subst h35; norm_num; ring
  by_cases h4 : w = 4
  · subst h4; norm_num; ring
  by_cases h45 : w = 9 / 2
  · subst h45; norm_num; ring
  by_cases h5 : w = 5
  · subst h5; norm_num; ring
  by_cases h55 : w = 11 / 2
  · subst h55; norm_num; ring
  by_cases h6 : w = 6
  · subst h6; norm_num; ring
  by_cases h65 : w = 13 / 2
  · subst h65; norm_num; ring
  by_cases h7 : w = 7
  · subst h7; norm_num; ring
  by_cases h75 : w = 15 / 2
  · subst h75; norm_num; ring
  by_cases h8 : w = 8
  · subst h8; norm_num; ring
  by_cases h85 : w = 17 / 2
  · subst h85; norm_num; ring
  by_cases h9 : w = 9
  · subst h9; norm_num; ring
  simp [h3, h35, h4, h45, h5, h55, h6, h65, h7, h75, h8, h85, h9]

/-- Under valid tie-pattern probabilities (`0 ≤ p k` and `∑ k, p k = 1`), the unconditional
rank-sum PMF is nonnegative, bounded by `1`, and sums to `1` over all half-integers `m / 2` with
`m ≤ 30`. -/
theorem unconditionalRankSumProb_fin5_two_sum_eq_one {p : Fin 16 → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : Fin 16, p k = 1) :
    (∀ w : ℝ, 0 ≤ unconditionalRankSumProb 5 2 p w ∧
        unconditionalRankSumProb 5 2 p w ≤ 1) ∧
      (∑ m ∈ Finset.range 31, unconditionalRankSumProb 5 2 p ((m : ℝ) / 2) = 1) := by
  refine ⟨fun w ↦ ⟨unconditionalRankSumProb_nonneg hp0 w, ?_⟩, ?_⟩
  · rw [unconditionalRankSumProb_def]
    calc ∑ k : Fin 16, p k * nullRankSumProb (canonicalRankOfPattern 5 (patternOfFin 5 k)) 2 w
        ≤ ∑ k : Fin 16, p k * 1 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (nullRankSumProb_le_one _ _ _) (hp0 k)
      _ = 1 := by simp [hp1]
  · simpa using sum_range_unconditionalRankSumProb_eq_one (N := 5) (n₁ := 2) (by decide) hp1

/-- Specializing the unconditional PMF to the no-ties regime (`p 15 = 1`, all other weights `0`). -/
theorem unconditionalRankSumProb_fin5_no_ties (w : ℝ) :
    unconditionalRankSumProb 5 2 (fun k : Fin 16 ↦ if k = 15 then (1 : ℝ) else 0) w =
      if w = 3 then 1 / 10 else if w = 4 then 1 / 10 else
      if w = 5 then 2 / 10 else if w = 6 then 2 / 10 else
      if w = 7 then 2 / 10 else if w = 8 then 1 / 10 else
      if w = 9 then 1 / 10 else 0 := by
  simpa using (unconditionalRankSumProb_single_pattern 5 2 15 w).trans (fin5_pattern15.2 w)

/-- Specializing the unconditional PMF to uniform tie-pattern weights `p k = 1 / 16`. -/
theorem unconditionalRankSumProb_fin5_uniform (w : ℝ) :
    unconditionalRankSumProb 5 2 (fun _ : Fin 16 ↦ (1 / 16 : ℝ)) w =
      if w = 3 then 1 / 20 else if w = 7 / 2 then 1 / 40 else
      if w = 4 then 11 / 160 else if w = 9 / 2 then 1 / 16 else
      if w = 5 then 19 / 160 else if w = 11 / 2 then 7 / 80 else
      if w = 6 then 7 / 40 else if w = 13 / 2 then 7 / 80 else
      if w = 7 then 19 / 160 else if w = 15 / 2 then 1 / 16 else
      if w = 8 then 11 / 160 else if w = 17 / 2 then 1 / 40 else
      if w = 9 then 1 / 20 else 0 := by
  rw [unconditionalRankSumProb_fin5_two_symbolic]
  rcases eq_or_ne w 3 with rfl | h3; · norm_num
  rcases eq_or_ne w (7 / 2) with rfl | h35; · norm_num
  rcases eq_or_ne w 4 with rfl | h4; · norm_num
  rcases eq_or_ne w (9 / 2) with rfl | h45; · norm_num
  rcases eq_or_ne w 5 with rfl | h5; · norm_num
  rcases eq_or_ne w (11 / 2) with rfl | h55; · norm_num
  rcases eq_or_ne w 6 with rfl | h6; · norm_num
  rcases eq_or_ne w (13 / 2) with rfl | h65; · norm_num
  rcases eq_or_ne w 7 with rfl | h7; · norm_num
  rcases eq_or_ne w (15 / 2) with rfl | h75; · norm_num
  rcases eq_or_ne w 8 with rfl | h8; · norm_num
  rcases eq_or_ne w (17 / 2) with rfl | h85; · norm_num
  rcases eq_or_ne w 9 with rfl | h9; · norm_num
  simp [h3, h35, h4, h45, h5, h55, h6, h65, h7, h75, h8, h85, h9]

end Section5Unconditional

/-! ### Compiling Source Discrepancy Counterexamples -/

section SourceErrata

/-- Counterexample for the first-sample rank-sum relation written with `n₂(n₂ + 1)/2` and `W₁`:
for the continuous (tie-free) samples `x = ![1]` (`n₁ = 1`) and `y = ![2, 3]` (`n₂ = 2`),
`mannWhitneyU x y = 0` and `mannWhitneyU y x = 2`, whereas `n₁ n₂ + n₂(n₂ + 1)/2 - W₁ = 4`. -/
theorem erratum1_mannWhitneyU_eq1_counterexample :
    let x : Fin 1 → ℝ := ![1]
    let y : Fin 2 → ℝ := ![2, 3]
    Function.Injective (Sum.elim x y) ∧
      wilcoxonRankSum x y = 1 ∧ wilcoxonRankSum y x = 5 ∧
      mannWhitneyU x y = 0 ∧ mannWhitneyU y x = 2 ∧
      ((1 : ℝ) * 2 + 2 * (2 + 1) / 2 - wilcoxonRankSum x y = 4) ∧
      mannWhitneyU x y ≠ (1 : ℝ) * 2 + 2 * (2 + 1) / 2 - wilcoxonRankSum x y ∧
      mannWhitneyU y x ≠ (1 : ℝ) * 2 + 2 * (2 + 1) / 2 - wilcoxonRankSum x y := by
  intro x y
  have hinj : Function.Injective (Sum.elim x y) := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · fin_cases a; fin_cases b; rfl
    · fin_cases a; fin_cases b <;> simp [x, y] at hab
    · fin_cases a <;> fin_cases b <;> simp [x, y] at hab
    · fin_cases a <;> fin_cases b <;> simp [y] at hab ⊢
  have hUxy : mannWhitneyU x y = 0 := by
    rw [mannWhitneyU_def, Fin.sum_univ_one, Fin.sum_univ_two]
    change rocIndicator 1 2 + rocIndicator 1 3 = 0
    rw [rocIndicator_of_gt (by norm_num), rocIndicator_of_gt (by norm_num)]; norm_num
  have hUyx : mannWhitneyU y x = 2 := by
    have hswap := mannWhitneyU_add_swap x y
    rw [hUxy, Fintype.card_fin, Fintype.card_fin] at hswap
    norm_num at hswap
    linarith
  have hWxy : wilcoxonRankSum x y = 1 := by
    rw [wilcoxonRankSum_eq_mannWhitneyU_add, hUxy, Fintype.card_fin]; norm_num
  have hWyx : wilcoxonRankSum y x = 5 := by
    have hcons := wilcoxonRankSum_add_swap x y
    rw [hWxy, Fintype.card_fin, Fintype.card_fin] at hcons
    norm_num at hcons
    linarith
  have h4 : (1 : ℝ) * 2 + 2 * (2 + 1) / 2 - wilcoxonRankSum x y = 4 := by rw [hWxy]; norm_num
  refine ⟨hinj, hWxy, hWyx, hUxy, hUyx, h4, ?_, ?_⟩
  · rw [hUxy, h4]; norm_num
  · rw [hUyx, h4]; norm_num

/-- Repaired Mann–Whitney–Wilcoxon relations on the unequal-sample witness. -/
theorem erratum1_repaired_identities :
    let x : Fin 1 → ℝ := ![1]
    let y : Fin 2 → ℝ := ![2, 3]
    mannWhitneyU x y = (1 : ℝ) * 2 + 2 * (2 + 1) / 2 - wilcoxonRankSum y x ∧
      mannWhitneyU x y = wilcoxonRankSum x y - (1 : ℝ) * (1 + 1) / 2 ∧
      mannWhitneyU y x = (1 : ℝ) * 2 + 1 * (1 + 1) / 2 - wilcoxonRankSum x y := by
  intro x y
  refine ⟨?_, ?_, ?_⟩
  · simpa [Fintype.card_fin] using mannWhitneyU_eq_sub_wilcoxonRankSum_swap x y
  · simpa [Fintype.card_fin] using mannWhitneyU_eq_wilcoxonRankSum_sub x y
  · simpa [Fintype.card_fin] using mannWhitneyU_eq_sub_wilcoxonRankSum_swap y x

/-- Evaluating `rankEulerPoly ℝ (midrankTwo z)` at `z = 0` before differentiating `n₁ ≥ 1` times
in `z` always yields `0`. -/
theorem erratum2a_eval_zero_before_deriv_vanishes {ι : Type*} [Fintype ι] (z : ι → ℝ)
    {n₁ : ℕ} (hn : 1 ≤ n₁) :
    (rankEulerPoly ℝ (midrankTwo z)).eval 0 = 1 ∧
      Polynomial.derivative^[n₁]
          (Polynomial.C ((rankEulerPoly ℝ (midrankTwo z)).eval 0)) = 0 ∧
      ∀ q₀ u : ℝ,
        iteratedDeriv n₁ (fun _ : ℝ ↦ ((rankEulerPoly ℝ (midrankTwo z)).eval 0).eval q₀) u =
          0 := by
  have hev : (rankEulerPoly ℝ (midrankTwo z)).eval 0 = 1 := by
    rw [rankEulerPoly_def, Polynomial.eval_prod]
    exact Finset.prod_eq_one fun i _ ↦ by simp
  have hd : Polynomial.derivative^[n₁] (1 : (ℝ[X])[X]) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    rw [Function.iterate_succ_apply, Polynomial.derivative_one, iterate_derivative_zero]
  have hid : ∀ u : ℝ, iteratedDeriv n₁ (fun _ : ℝ ↦ (1 : ℝ)) u = 0 := by
    intro u
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
    rw [iteratedDeriv_succ']
    have hconst : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := funext fun _ ↦ deriv_const _ _
    rw [hconst, iteratedDeriv_const_zero]
  refine ⟨hev, ?_, fun q₀ u ↦ ?_⟩
  · rw [hev, map_one, hd]
  · simp only [hev, Polynomial.eval_one]; exact hid u

/-- On `ex32Sample` with `n₁ = 2` and `w = 5` (`m = 10`), evaluating at `z = 0` prior to
differentiation gives `0`, whereas differentiating before setting `z = 0` recovers
`nullRankSumProb ex32Sample 2 5 = 1 / 5`. -/
theorem erratum2a_ex32_witness :
    (((Polynomial.derivative^[2]
        (Polynomial.C ((rankEulerPoly ℝ (midrankTwo ex32Sample)).eval 0))).eval 0).coeff 10 /
        ((5 : ℕ).choose 2 : ℝ) = 0) ∧
      ((((2 : ℕ).factorial : ℝ)⁻¹ •
          Polynomial.derivative^[2]
            (rankEulerPoly ℝ (midrankTwo ex32Sample))).eval 0).coeff 10 /
        ((5 : ℕ).choose 2 : ℝ) = 1 / 5 ∧
      nullRankSumProb ex32Sample 2 5 = 1 / 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(erratum2a_eval_zero_before_deriv_vanishes ex32Sample (n₁ := 2) (by decide)).2.1]; simp
  · have h1 := nullRankSumProb_half_eq_coeff_iterate_derivative_eval_zero ex32Sample 2 10
    have h2 : nullRankSumProb ex32Sample 2 ((10 : ℕ) / 2 : ℝ) = 1 / 5 := by
      have h := nullRankSumProb_ex32_eq 5
      norm_num at h ⊢
      exact h
    simpa [Fintype.card_fin] using h1.symm.trans h2
  · have h := nullRankSumProb_ex32_eq 5
    norm_num at h ⊢
    exact h

/-- Real-variable `q`-function (`q : ℝ`, intended for `q > 0`) obtained as the `z^2`-coefficient
in the Section 3.2 tied example, with exponents `{7/2, 5, 6, 13/2, 15/2, 9}`. -/
noncomputable def ex32RankPolyReal (q : ℝ) : ℝ :=
  2 * q ^ (7 / 2 : ℝ) + 2 * q ^ (5 : ℝ) + q ^ (6 : ℝ) +
    2 * q ^ (13 / 2 : ℝ) + 2 * q ^ (15 / 2 : ℝ) + q ^ (9 : ℝ)

private lemma ex32RankPolyReal_eq_sum (q : ℝ) :
    ex32RankPolyReal q =
      ∑ i : Fin 6,
        (![2, 2, 1, 2, 2, 1] : Fin 6 → ℝ) i *
          (q - 0) ^ ((![7 / 2, 5, 6, 13 / 2, 15 / 2, 9] : Fin 6 → ℝ) i) := by
  rw [Fin.sum_univ_six]
  simp [ex32RankPolyReal]

private lemma tendsto_rpow_neg_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun q : ℝ ↦ q ^ (-α)) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  set B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set δ : ℝ := B ^ (-α⁻¹)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hB _
  filter_upwards [Ioo_mem_nhdsGT hδ] with q hq
  have hle : δ ^ (-α) ≤ q ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hq.1 hq.2.le (by linarith)
  have hpow : δ ^ (-α) = B := by
    dsimp [δ]
    rw [← Real.rpow_mul hB.le]
    have hmul : -α⁻¹ * -α = 1 := by field_simp [hα.ne']
    rw [hmul, Real.rpow_one]
  rw [hpow] at hle
  exact (le_max_left M 1).trans hle

private lemma not_exists_tendsto_nhds_of_tendsto_atTop {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) atTop) : ¬ ∃ L : ℝ, Tendsto f (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), f q < L + 1 :=
    hL.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ q in 𝓝[>] (0 : ℝ), L + 1 ≤ f q :=
    hf.eventually (eventually_ge_atTop (L + 1))
  obtain ⟨q, hq1, hq2⟩ := (h1.and h2).exists
  linarith

private lemma not_exists_tendsto_nhds_of_tendsto_atBot {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) atBot) : ¬ ∃ L : ℝ, Tendsto f (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), L - 1 < f q :=
    hL.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ q in 𝓝[>] (0 : ℝ), f q ≤ L - 1 :=
    hf.eventually (eventually_le_atBot (L - 1))
  obtain ⟨q, hq1, hq2⟩ := (h1.and h2).exists
  linarith

/-- Exact closed form of the 5th ordinary derivative of `ex32RankPolyReal` on `q > 0`. -/
theorem ex32RankPolyReal_iteratedDeriv_five_eq {q : ℝ} (hq : 0 < q) :
    iteratedDeriv 5 ex32RankPolyReal q =
      -(105 / 16) * q ^ (-3 / 2 : ℝ) + 240 + 720 * q ^ (1 : ℝ) +
        (45045 / 16) * q ^ (3 / 2 : ℝ) + (135135 / 16) * q ^ (5 / 2 : ℝ) +
        15120 * q ^ (4 : ℝ) := by
  have hfun : ex32RankPolyReal = fun t : ℝ ↦ ∑ i : Fin 6,
      (![2, 2, 1, 2, 2, 1] : Fin 6 → ℝ) i *
        (t - 0) ^ ((![7 / 2, 5, 6, 13 / 2, 15 / 2, 9] : Fin 6 → ℝ) i) :=
    funext ex32RankPolyReal_eq_sum
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin 6)), ContDiffAt ℝ 5
      (fun t : ℝ ↦ (![2, 2, 1, 2, 2, 1] : Fin 6 → ℝ) i *
        (t - 0) ^ ((![7 / 2, 5, 6, 13 / 2, 15 / 2, 9] : Fin 6 → ℝ) i)) q := fun i _ ↦
    contDiffAt_const.mul (contDiffAt_sub_rpow hq)
  rw [hfun, iteratedDeriv_fun_sum hcd, Fin.sum_univ_six]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_sub_rpow 5 _ hq, sub_zero]
  norm_num [Finset.prod_range_succ]
  ring

/-- The scaled 5th ordinary derivative of `ex32RankPolyReal` diverges to `-∞` as `q → 0+` and
therefore has no finite limit at `q = 0`. -/
theorem ex32RankPolyReal_iteratedDeriv_five_no_limit :
    Tendsto (fun q : ℝ ↦ (Real.Gamma (5 + 1))⁻¹ * iteratedDeriv 5 ex32RankPolyReal q)
        (𝓝[>] 0) atBot ∧
      ¬ ∃ L : ℝ, Tendsto
        (fun q : ℝ ↦ (Real.Gamma (5 + 1))⁻¹ * iteratedDeriv 5 ex32RankPolyReal q)
        (𝓝[>] 0) (𝓝 L) := by
  have hGpos : 0 < Real.Gamma (5 + 1 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hten : Tendsto
      (fun q : ℝ ↦ (Real.Gamma (5 + 1))⁻¹ * iteratedDeriv 5 ex32RankPolyReal q)
      (𝓝[>] 0) atBot := by
    rw [tendsto_atBot]
    intro M
    set B : ℝ := (Real.Gamma (5 + 1))⁻¹ * (240 + 720 + 45045 / 16 + 135135 / 16 + 15120)
    set c : ℝ := (Real.Gamma (5 + 1))⁻¹ * (105 / 16)
    have hc : 0 < c := by positivity
    have htop := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).eventually
      (eventually_ge_atTop ((B - M) / c))
    filter_upwards [htop, Ioo_mem_nhdsGT zero_lt_one] with q hq_top hq
    rw [ex32RankPolyReal_iteratedDeriv_five_eq hq.1]
    have hle1 : q ^ (1 : ℝ) ≤ 1 := Real.rpow_le_one hq.1.le hq.2.le (by norm_num)
    have hle2 : q ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hq.1.le hq.2.le (by norm_num)
    have hle3 : q ^ (5 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hq.1.le hq.2.le (by norm_num)
    have hle4 : q ^ (4 : ℝ) ≤ 1 := Real.rpow_le_one hq.1.le hq.2.le (by norm_num)
    have hrest :
        240 + 720 * q ^ (1 : ℝ) + (45045 / 16) * q ^ (3 / 2 : ℝ) +
          (135135 / 16) * q ^ (5 / 2 : ℝ) + 15120 * q ^ (4 : ℝ) ≤
          240 + 720 + 45045 / 16 + 135135 / 16 + 15120 := by
      linarith
    have hq_top' : (B - M) / c ≤ q ^ (-3 / 2 : ℝ) := by
      simpa [show (-(3 / 2) : ℝ) = -3 / 2 by norm_num] using hq_top
    have hmain : (B - M) ≤ c * q ^ (-3 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq_top' hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    calc (Real.Gamma (5 + 1))⁻¹ *
          (-(105 / 16) * q ^ (-3 / 2 : ℝ) + 240 + 720 * q ^ (1 : ℝ) +
            (45045 / 16) * q ^ (3 / 2 : ℝ) + (135135 / 16) * q ^ (5 / 2 : ℝ) +
            15120 * q ^ (4 : ℝ))
        ≤ -c * q ^ (-3 / 2 : ℝ) + B := by
          have h1 : (Real.Gamma (5 + 1))⁻¹ *
              (240 + 720 * q ^ (1 : ℝ) + (45045 / 16) * q ^ (3 / 2 : ℝ) +
                (135135 / 16) * q ^ (5 / 2 : ℝ) + 15120 * q ^ (4 : ℝ)) ≤ B :=
            mul_le_mul_of_nonneg_left hrest (inv_nonneg.mpr hGpos.le)
          dsimp [c, B] at h1 ⊢
          linarith
      _ ≤ M := by linarith
  exact ⟨hten, not_exists_tendsto_nhds_of_tendsto_atBot hten⟩

private lemma gamma_neg_half_values :
    Real.Gamma (1 / 2 : ℝ) = (-1 / 2) * Real.Gamma (-1 / 2) ∧
      Real.Gamma (1 / 2 : ℝ) = (3 / 4) * Real.Gamma (-3 / 2) ∧
      Real.Gamma (-1 / 2) ≠ 0 ∧ 0 < Real.Gamma (-3 / 2) := by
  have hg1 : Real.Gamma (1 / 2 : ℝ) = (-1 / 2) * Real.Gamma (-1 / 2) := by
    have h := Real.Gamma_add_one (s := -1 / 2) (by norm_num)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
    exact h
  have hg2 : Real.Gamma (-1 / 2 : ℝ) = (-3 / 2) * Real.Gamma (-3 / 2) := by
    have h := Real.Gamma_add_one (s := -3 / 2) (by norm_num)
    rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num] at h
    exact h
  have hg3 : Real.Gamma (1 / 2 : ℝ) = (3 / 4) * Real.Gamma (-3 / 2) := by
    rw [hg1, hg2]; ring
  have hpos_half : 0 < Real.Gamma (1 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hne1 : Real.Gamma (-1 / 2 : ℝ) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hg1; linarith
  have hpos3 : 0 < Real.Gamma (-3 / 2 : ℝ) := by linarith
  exact ⟨hg1, hg3, hne1, hpos3⟩

/-- Exact closed form of the Riemann–Liouville derivative of order `15 / 2` (ceiling `8`, anchored
at `0`) of `ex32RankPolyReal` on `q > 0`. -/
theorem ex32RankPolyReal_rlDeriv_fifteen_halves_eq {q : ℝ} (hq : 0 < q) :
    riemannLiouvilleDerivOrder 8 (15 / 2) 0 ex32RankPolyReal q =
      (2 * Real.Gamma 6 / Real.Gamma (-3 / 2)) * q ^ (-5 / 2 : ℝ) +
        (Real.Gamma 7 / Real.Gamma (-1 / 2)) * q ^ (-3 / 2 : ℝ) +
        2 * Real.Gamma (17 / 2) +
        (Real.Gamma 10 / Real.Gamma (5 / 2)) * q ^ (3 / 2 : ℝ) := by
  let c : Fin 6 → ℝ := ![2, 2, 1, 2, 2, 1]
  let β : Fin 6 → ℝ := ![7 / 2, 5, 6, 13 / 2, 15 / 2, 9]
  let f : Fin 6 → ℝ → ℝ := fun i u ↦ (u - 0) ^ β i
  have hβ : ∀ i : Fin 6, -1 < β i := fun i ↦ by fin_cases i <;> norm_num [β]
  have hfun : ex32RankPolyReal = fun t : ℝ ↦ ∑ i : Fin 6, (c i • f i) t := by
    ext t
    exact (ex32RankPolyReal_eq_sum t).trans (Finset.sum_congr rfl fun i _ ↦ rfl)
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 6)), ∀ᶠ y in 𝓝 q,
      RiemannLiouvilleIntegrable ((8 : ℝ) - 15 / 2) 0 (c i • f i) y :=
    fun i _ ↦ Filter.Eventually.of_forall fun y ↦
      (riemannLiouvilleIntegrable_sub_rpow (by norm_num) (hβ i) 0 y).smul (c i)
  have hcd : ∀ i ∈ (Finset.univ : Finset (Fin 6)), ContDiffAt ℝ 8
      (riemannLiouvilleIntegral ((8 : ℝ) - 15 / 2) 0 (c i • f i)) q :=
    fun i _ ↦ by
      have heq : riemannLiouvilleIntegral ((8 : ℝ) - 15 / 2) 0 (c i • f i) =
          fun y ↦ c i • riemannLiouvilleIntegral ((8 : ℝ) - 15 / 2) 0 (f i) y :=
        funext fun y ↦ riemannLiouvilleIntegral_const_smul _ _ _ _ _
      rw [heq]
      exact (contDiffAt_riemannLiouvilleIntegral_sub_rpow (by norm_num) (hβ i) hq).const_smul _
  rw [hfun, riemannLiouvilleDerivOrder_sum Finset.univ hint hcd, Fin.sum_univ_six]
  simp_rw [riemannLiouvilleDerivOrder_smul]
  dsimp [c, f, β]
  have h0 : riemannLiouvilleDerivOrder 8 (15 / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (7 / 2 : ℝ)) q = 0 := by
    have h := riemannLiouvilleDerivOrder_sub_rpow_eq_zero (m := 3) (n := 8) (ν := 15 / 2)
      (a := 0) (x := q) (by omega) (by norm_num) (by norm_num) hq
    rwa [show (15 / 2 : ℝ) - ((3 : ℕ) + 1) = 7 / 2 by norm_num] at h
  have h1 : riemannLiouvilleDerivOrder 8 (15 / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (5 : ℝ)) q =
      Real.Gamma 6 / Real.Gamma (-3 / 2) * q ^ (-5 / 2 : ℝ) := by
    have hG : ∀ k : ℕ, (5 : ℝ) + 1 - 15 / 2 ≠ -(k : ℝ) := fun k hk ↦ by
      have : 2 * k = 3 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 3)
      omega
    have h := riemannLiouvilleDerivOrder_sub_rpow (n := 8) (ν := 15 / 2) (β := 5) (a := 0) (x := q)
      hq (by norm_num) (by norm_num) hG
    rwa [show (5 : ℝ) + 1 = 6 by norm_num, show (6 : ℝ) - 15 / 2 = -3 / 2 by norm_num,
      show (5 : ℝ) - 15 / 2 = -5 / 2 by norm_num, sub_zero] at h
  have h2 : riemannLiouvilleDerivOrder 8 (15 / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (6 : ℝ)) q =
      Real.Gamma 7 / Real.Gamma (-1 / 2) * q ^ (-3 / 2 : ℝ) := by
    have hG : ∀ k : ℕ, (6 : ℝ) + 1 - 15 / 2 ≠ -(k : ℝ) := fun k hk ↦ by
      have : 2 * k = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
      omega
    have h := riemannLiouvilleDerivOrder_sub_rpow (n := 8) (ν := 15 / 2) (β := 6) (a := 0) (x := q)
      hq (by norm_num) (by norm_num) hG
    rwa [show (6 : ℝ) + 1 = 7 by norm_num, show (7 : ℝ) - 15 / 2 = -1 / 2 by norm_num,
      show (6 : ℝ) - 15 / 2 = -3 / 2 by norm_num, sub_zero] at h
  have h3 : riemannLiouvilleDerivOrder 8 (15 / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (13 / 2 : ℝ)) q = 0 := by
    have h := riemannLiouvilleDerivOrder_sub_rpow_eq_zero (m := 0) (n := 8) (ν := 15 / 2)
      (a := 0) (x := q) (by omega) (by norm_num) (by norm_num) hq
    rwa [show (15 / 2 : ℝ) - ((0 : ℕ) + 1) = 13 / 2 by norm_num] at h
  have h4 : riemannLiouvilleDerivOrder 8 (15 / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (15 / 2 : ℝ)) q =
      Real.Gamma (17 / 2) := by
    have h := riemannLiouvilleDerivOrder_sub_rpow_of_pos (n := 8) (ν := 15 / 2) (β := 15 / 2)
      (a := 0) (x := q) hq (by norm_num) (by norm_num) (by norm_num)
    rwa [show (15 / 2 : ℝ) + 1 = 17 / 2 by norm_num, show (17 / 2 : ℝ) - 15 / 2 = 1 by norm_num,
      Real.Gamma_one, div_one, show (15 / 2 : ℝ) - 15 / 2 = 0 by norm_num, Real.rpow_zero,
      mul_one] at h
  have h5 : riemannLiouvilleDerivOrder 8 (15 / 2) 0 (fun t : ℝ ↦ (t - 0) ^ (9 : ℝ)) q =
      Real.Gamma 10 / Real.Gamma (5 / 2) * q ^ (3 / 2 : ℝ) := by
    have h := riemannLiouvilleDerivOrder_sub_rpow_of_pos (n := 8) (ν := 15 / 2) (β := 9)
      (a := 0) (x := q) hq (by norm_num) (by norm_num) (by norm_num)
    rwa [show (9 : ℝ) + 1 = 10 by norm_num, show (10 : ℝ) - 15 / 2 = 5 / 2 by norm_num,
      show (9 : ℝ) - 15 / 2 = 3 / 2 by norm_num, sub_zero] at h
  rw [h0, h1, h2, h3, h4, h5]
  ring

/-- The scaled Riemann–Liouville derivative of order `15 / 2` of `ex32RankPolyReal` diverges to
`+∞` as `q → 0+` and therefore has no finite limit at `q = 0`. -/
theorem ex32RankPolyReal_rlDeriv_fifteen_halves_no_limit :
    Tendsto
        (fun q : ℝ ↦ (Real.Gamma (15 / 2 + 1))⁻¹ *
          riemannLiouvilleDerivOrder 8 (15 / 2) 0 ex32RankPolyReal q)
        (𝓝[>] 0) atTop ∧
      ¬ ∃ L : ℝ, Tendsto
        (fun q : ℝ ↦ (Real.Gamma (15 / 2 + 1))⁻¹ *
          riemannLiouvilleDerivOrder 8 (15 / 2) 0 ex32RankPolyReal q)
        (𝓝[>] 0) (𝓝 L) := by
  have hg : 0 < Real.Gamma (15 / 2 + 1 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg6 : 0 < Real.Gamma (6 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg17 : 0 < Real.Gamma (17 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg10 : 0 < Real.Gamma (10 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hg52 : 0 < Real.Gamma (5 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hgm32 := gamma_neg_half_values.2.2.2
  set c₁ : ℝ := 2 * Real.Gamma 6 / Real.Gamma (-3 / 2)
  set c₂ : ℝ := Real.Gamma 7 / Real.Gamma (-1 / 2)
  have hc₁ : 0 < c₁ := by positivity
  set δ : ℝ := c₁ / (2 * (|c₂| + 1))
  have hδ : 0 < δ := by positivity
  have hten : Tendsto
      (fun q : ℝ ↦ (Real.Gamma (15 / 2 + 1))⁻¹ *
        riemannLiouvilleDerivOrder 8 (15 / 2) 0 ex32RankPolyReal q)
      (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro M
    have hcoeff : 0 < (Real.Gamma (15 / 2 + 1))⁻¹ * (c₁ / 2) := by positivity
    have htop := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 2)).eventually
      (eventually_ge_atTop (M / ((Real.Gamma (15 / 2 + 1))⁻¹ * (c₁ / 2))))
    filter_upwards [htop, Ioo_mem_nhdsGT hδ] with q hq_top hq
    rw [ex32RankPolyReal_rlDeriv_fifteen_halves_eq hq.1]
    have hpow_mul : q ^ (-5 / 2 : ℝ) * q = q ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_add_one hq.1.ne']
      norm_num
    have hcomb : c₁ * q ^ (-5 / 2 : ℝ) + c₂ * q ^ (-3 / 2 : ℝ) =
        q ^ (-5 / 2 : ℝ) * (c₁ + c₂ * q) := by
      rw [← hpow_mul]; ring
    have hbound_c₂ : -(c₁ / 2) ≤ c₂ * q := by
      have h1 : -|c₂| ≤ c₂ := neg_abs_le c₂
      have h2 : -(|c₂| + 1) ≤ c₂ := by linarith
      have h3 : -(|c₂| + 1) * q ≤ c₂ * q := mul_le_mul_of_nonneg_right h2 hq.1.le
      have h4 : (|c₂| + 1) * q ≤ c₁ / 2 := by
        have hle := mul_le_mul_of_nonneg_left hq.2.le (by positivity : 0 ≤ |c₂| + 1)
        have hne : |c₂| + 1 ≠ 0 := by positivity
        have heq : (|c₂| + 1) * δ = c₁ / 2 := by dsimp [δ]; field_simp [hne]
        linarith
      linarith
    have hq_rpow : 0 < q ^ (-5 / 2 : ℝ) := Real.rpow_pos_of_pos hq.1 _
    have hmain : (c₁ / 2) * q ^ (-5 / 2 : ℝ) ≤
        c₁ * q ^ (-5 / 2 : ℝ) + c₂ * q ^ (-3 / 2 : ℝ) := by
      rw [hcomb]
      have : c₁ / 2 ≤ c₁ + c₂ * q := by linarith
      nlinarith
    have htail : 0 ≤ 2 * Real.Gamma (17 / 2) +
        (Real.Gamma 10 / Real.Gamma (5 / 2)) * q ^ (3 / 2 : ℝ) := by
      have : 0 ≤ q ^ (3 / 2 : ℝ) := (Real.rpow_pos_of_pos hq.1 _).le
      positivity
    have hle_rl : (c₁ / 2) * q ^ (-5 / 2 : ℝ) ≤
        c₁ * q ^ (-5 / 2 : ℝ) + c₂ * q ^ (-3 / 2 : ℝ) + 2 * Real.Gamma (17 / 2) +
          (Real.Gamma 10 / Real.Gamma (5 / 2)) * q ^ (3 / 2 : ℝ) := by
      linarith
    have hq_top' : M / ((Real.Gamma (15 / 2 + 1))⁻¹ * (c₁ / 2)) ≤ q ^ (-5 / 2 : ℝ) := by
      simpa [show (-(5 / 2) : ℝ) = -5 / 2 by norm_num] using hq_top
    have hM : M ≤ ((Real.Gamma (15 / 2 + 1))⁻¹ * (c₁ / 2)) * q ^ (-5 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq_top' hcoeff.le
      rwa [mul_div_cancel₀ _ hcoeff.ne'] at this
    calc M ≤ ((Real.Gamma (15 / 2 + 1))⁻¹ * (c₁ / 2)) * q ^ (-5 / 2 : ℝ) := hM
      _ = (Real.Gamma (15 / 2 + 1))⁻¹ * ((c₁ / 2) * q ^ (-5 / 2 : ℝ)) := by ring
      _ ≤ (Real.Gamma (15 / 2 + 1))⁻¹ *
          (c₁ * q ^ (-5 / 2 : ℝ) + c₂ * q ^ (-3 / 2 : ℝ) + 2 * Real.Gamma (17 / 2) +
            (Real.Gamma 10 / Real.Gamma (5 / 2)) * q ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hle_rl (inv_nonneg.mpr hg.le)
  exact ⟨hten, not_exists_tendsto_nhds_of_tendsto_atTop hten⟩

end SourceErrata

end Papers.arxiv_2409_05741
