module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Q. Erickson, "Expected value and a
   Cayley-Menger type formula for the generalized earth mover's distance", arXiv:2406.07972,
   https://arxiv.org/abs/2406.07972v2, DOI: https://doi.org/10.2140/astat.2025.16.55. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2406_07972.GeneralizedEMD
public import TauCeti.Probability.Distributions.Dirichlet.Density

import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Expected Value of the Generalized Earth Mover's Distance

Formalization under standard Lean axioms of the uniform distribution on the standard $n$-simplex,
Dirichlet and beta cumulative marginals, order-statistic cumulative distribution functions, and the
nonrecursive polynomial-integral formula for the expected generalized earth mover's distance from
Sections 2.2 and 4 of William Q. Erickson, *Expected value and a Cayley--Menger type formula for
the generalized earth mover's distance*, *Algebraic Statistics* **16** (2025), 55--75
(`main.tex`, `arXiv:2406.07972v2`).

## Main declarations

* `ProbabilityTheory.flatDirichletMeasure`: uniform probability law on `probSimplex n`, realized as
  `TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ 1)`, with probability-measure
  instance `ProbabilityTheory.instIsProbabilityMeasureFlatDirichletMeasure`, almost-everywhere
  simplex support (`ProbabilityTheory.ae_mem_probSimplex_flatDirichletMeasure`,
  `ProbabilityTheory.ae_mem_probSimplex_pi_flatDirichletMeasure`), and constant simplex-chart
  Lebesgue density `n!` (`ProbabilityTheory.dirichletChartPDFReal_flat`).
* `ProbabilityTheory.map_cumulDist_dirichletMeasure`,
  `ProbabilityTheory.map_cumulDist_flatDirichletMeasure`: beta marginal laws of cumulative
  simplex coordinates under general and flat Dirichlet distributions.
* `ProbabilityTheory.cumulBetaPoly`, `ProbabilityTheory.eval_cumulBetaPoly`,
  `ProbabilityTheory.coeff_cumulBetaPoly_top`, `ProbabilityTheory.cumulBetaPoly_ne_zero`,
  `ProbabilityTheory.degree_cumulBetaPoly`,
  `ProbabilityTheory.cdf_map_cumulDist_flatDirichletMeasure`,
  `ProbabilityTheory.cdf_map_cumulDist_flatDirichletMeasure_eq_eval`: explicit degree-$n$
  polynomial formula for the cumulative distribution function $F_j(z)$ on $[0, 1]$ (Lemma 4.1).
* `ProbabilityTheory.cdf_map_cumulOrderStat_pi_flatDirichletMeasure`,
  `ProbabilityTheory.integral_eq_one_sub_integral_cdf_of_ae_mem_Icc`,
  `ProbabilityTheory.integral_cumulOrderStat_pi_flatDirichletMeasure`: order-statistic cumulative
  distribution function $F_j^{(i)}(z)$ and unit-interval tail-integral expectation formula.
* `ProbabilityTheory.integrable_genEMD_pi_flatDirichletMeasure`,
  `ProbabilityTheory.expectedEMDIntegrandPoly`,
  `ProbabilityTheory.degree_expectedEMDIntegrandPoly_le`,
  `ProbabilityTheory.integral_genEMD_pi_flatDirichletMeasure`,
  `ProbabilityTheory.integral_genEMD_pi_flatDirichletMeasure_eq_poly`: nonrecursive expected-value
  formula for `genEMD` on $(\mathcal{P}_n)^d$ as the unit-interval integral of a polynomial of
  degree at most $dn$ (Theorem 4.2), together with concrete evaluations
  `ProbabilityTheory.integral_genEMD_pi_flatDirichletMeasure_one_two` and
  `ProbabilityTheory.integral_genEMD_pi_flatDirichletMeasure_one_three`.

## Source correspondence

* `\label{beta}` — `ProbabilityTheory.betaPDFReal`, `ProbabilityTheory.betaMeasure`.
* `\label{lambda i beta}` — `TauCeti.Probability.map_eval_dirichletMeasure`.
* `\label{pre Xj}` — `TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure`.
* `\label{Lambda j Beta}` — `ProbabilityTheory.map_cumulDist_dirichletMeasure`.
* `\label{Xj sim Beta flat}` — `ProbabilityTheory.flatDirichletMeasure`,
  `ProbabilityTheory.dirichletChartPDFReal_flat`,
  `ProbabilityTheory.map_cumulDist_flatDirichletMeasure`.
* `\label{F order stat}` — `TauCeti.Probability.cdf_map_orderStatistic_pi`.
* `\label{lemma:Fjz}` — `ProbabilityTheory.cumulBetaPoly`,
  `ProbabilityTheory.degree_cumulBetaPoly`,
  `ProbabilityTheory.cdf_map_cumulDist_flatDirichletMeasure`,
  `ProbabilityTheory.cdf_map_cumulDist_flatDirichletMeasure_eq_eval`.
* `\label{thm:expected value}`, `\label{main result preview}` —
  `ProbabilityTheory.expectedEMDIntegrandPoly`,
  `ProbabilityTheory.degree_expectedEMDIntegrandPoly_le`,
  `ProbabilityTheory.integral_genEMD_pi_flatDirichletMeasure`,
  `ProbabilityTheory.integral_genEMD_pi_flatDirichletMeasure_eq_poly`.
* `\label{last line proof}`, `\label{last line proof 2}` —
  `ProbabilityTheory.cdf_map_cumulOrderStat_pi_flatDirichletMeasure`,
  `ProbabilityTheory.integral_eq_one_sub_integral_cdf_of_ae_mem_Icc`,
  `ProbabilityTheory.integral_cumulOrderStat_pi_flatDirichletMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Uniform distribution on the standard $n$-simplex and Dirichlet marginals -/

/-- The uniform probability measure on the standard $n$-simplex `probSimplex n`, realized as the
flat Dirichlet distribution `TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ 1)`. -/
def flatDirichletMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  TauCeti.Probability.dirichletMeasure (fun _ : Fin (n + 1) ↦ (1 : ℝ))

/-- Definitional expansion of `flatDirichletMeasure`. -/
theorem flatDirichletMeasure_def (n : ℕ) :
    flatDirichletMeasure n =
      TauCeti.Probability.dirichletMeasure (fun _ ↦ (1 : ℝ)) := by rfl

/-- The flat Dirichlet measure on `EuclideanSpace ℝ (Fin (n + 1))` is a probability measure. -/
instance instIsProbabilityMeasureFlatDirichletMeasure (n : ℕ) :
    IsProbabilityMeasure (flatDirichletMeasure n) := by
  rw [flatDirichletMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ one_pos)

/-- Almost every sample from `flatDirichletMeasure n` belongs to `probSimplex n`. -/
theorem ae_mem_probSimplex_flatDirichletMeasure (n : ℕ) :
    ∀ᵐ x ∂flatDirichletMeasure n, x ∈ probSimplex n := by
  rw [flatDirichletMeasure_def]
  filter_upwards [TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure] with x hx
  exact mem_probSimplex_iff_mem_range_weights.mpr hx

/-- Almost every $d$-tuple sampled from the product of `flatDirichletMeasure n` has all entries in
`probSimplex n`. -/
theorem ae_mem_probSimplex_pi_flatDirichletMeasure (n d : ℕ) :
    ∀ᵐ x : Fin d → EuclideanSpace ℝ (Fin (n + 1)) ∂Measure.pi (fun _ ↦ flatDirichletMeasure n),
      ∀ i, x i ∈ probSimplex n :=
  ae_all_iff.mpr fun _ ↦
    Measure.tendsto_eval_ae_ae.eventually (ae_mem_probSimplex_flatDirichletMeasure n)

/-- Uniformity check for `flatDirichletMeasure n`: in every dropped-coordinate simplex chart
`TauCeti.Probability.dirichletChartRegion i₀`, the Lebesgue chart density of the flat Dirichlet
distribution is the constant `n!`. -/
theorem dirichletChartPDFReal_flat {n : ℕ} (i₀ : Fin (n + 1))
    {z : {i : Fin (n + 1) // i ≠ i₀} → ℝ}
    (hz : z ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    TauCeti.Probability.dirichletChartPDFReal (fun _ ↦ (1 : ℝ)) i₀ z =
      (n.factorial : ℝ) := by
  rw [TauCeti.Probability.dirichletChartPDFReal_of_mem _ hz]
  simp only [sub_self, Real.rpow_zero, Finset.prod_const_one, mul_one, Real.Gamma_one, div_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]

/-- Under a Dirichlet distribution with positive concentration vector `a : Fin (n + 1) → ℝ`, the
$j$-th cumulative coordinate `cumulDist x j` has the beta law whose shape parameters are the prefix
sum `∑ k ≤ j.castSucc, a k` and the complementary suffix sum. -/
theorem map_cumulDist_dirichletMeasure {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : ∀ k, 0 < a k) (j : Fin n) :
    (TauCeti.Probability.dirichletMeasure a).map (fun x ↦ cumulDist x j) =
      betaMeasure (∑ k ∈ Finset.Iic j.castSucc, a k)
        (∑ k ∈ (Finset.Iic j.castSucc)ᶜ, a k) := by
  simp_rw [cumulDist_def]
  exact TauCeti.Probability.map_sum_dirichletMeasure ha
    ⟨0, Finset.mem_Iic.mpr (Fin.zero_le _)⟩
    ⟨Fin.last n,
      Finset.mem_compl.mpr (Finset.mem_Iic.not.mpr (not_le.mpr (Fin.castSucc_lt_last j)))⟩

/-- Under the uniform distribution `flatDirichletMeasure n` on `probSimplex n`, the $j$-th
cumulative coordinate `cumulDist x j` ($0$-indexed by `j : Fin n`) has the law
`betaMeasure ((j : ℝ) + 1) ((n : ℝ) - j)`. -/
theorem map_cumulDist_flatDirichletMeasure {n : ℕ} (j : Fin n) :
    (flatDirichletMeasure n).map (fun x ↦ cumulDist x j) =
      betaMeasure ((j : ℝ) + 1) ((n : ℝ) - j) := by
  rw [flatDirichletMeasure_def, map_cumulDist_dirichletMeasure (fun _ ↦ one_pos) j]
  have hcard : #(Finset.Iic j.castSucc) = j.1 + 1 := by
    rw [← Nat.card_Iic j.1]
    refine Finset.card_bij (fun k _ ↦ k.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro k hk
      exact Finset.mem_Iic.mpr (Fin.le_def.mp (Finset.mem_Iic.mp hk))
    · intro m hm
      have hle : m ≤ j.1 := Finset.mem_Iic.mp hm
      have hmn : m < n + 1 := lt_of_le_of_lt hle (Nat.lt_succ_of_lt j.2)
      exact ⟨⟨m, hmn⟩, Finset.mem_Iic.mpr (Fin.le_def.mpr hle), rfl⟩
  have hcompl : #((Finset.Iic j.castSucc)ᶜ) = n - j.1 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
    omega
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, hcompl]
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub j.2.le]

/-! ### 2. Explicit polynomial formula for $F_j(z)$ (Lemma 4.1) -/

/-- The polynomial $F_j(X) = \sum_{m=j}^n (-1)^{m-j} \binom{n}{m} \binom{m-1}{j-1} X^m$ giving the
cumulative distribution function on $[0, 1]$ of the $j$-th ($1$-indexed, $1 \le j \le n$)
cumulative coordinate under the uniform distribution on the standard $n$-simplex (set to $0$ when
$j = 0$). -/
def cumulBetaPoly (n j : ℕ) : Polynomial ℝ :=
  if 1 ≤ j then
    ∑ m ∈ Finset.Icc j n,
      Polynomial.C ((-1 : ℝ) ^ (m - j) * (n.choose m : ℝ) * ((m - 1).choose (j - 1) : ℝ)) *
        Polynomial.X ^ m
  else 0

/-- Definitional expansion of `cumulBetaPoly`. -/
theorem cumulBetaPoly_def (n j : ℕ) :
    cumulBetaPoly n j =
      if 1 ≤ j then
        ∑ m ∈ Finset.Icc j n,
          Polynomial.C ((-1 : ℝ) ^ (m - j) * (n.choose m : ℝ) * ((m - 1).choose (j - 1) : ℝ)) *
            Polynomial.X ^ m
      else 0 := by rfl

@[simp]
theorem cumulBetaPoly_zero_right (n : ℕ) : cumulBetaPoly n 0 = 0 := by
  simp [cumulBetaPoly_def]

@[simp, grind =]
theorem eval_cumulBetaPoly_of_one_le {n j : ℕ} (hj : 1 ≤ j) (z : ℝ) :
    (cumulBetaPoly n j).eval z =
      ∑ m ∈ Finset.Icc j n,
        (-1 : ℝ) ^ (m - j) * (n.choose m : ℝ) * ((m - 1).choose (j - 1) : ℝ) * z ^ m := by
  rw [cumulBetaPoly_def, ite_eq_left hj, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Polynomial.eval_mul, Polynomial.eval_pow]

/-- Evaluation of `cumulBetaPoly n j` at any `z : ℝ`. -/
theorem eval_cumulBetaPoly (n j : ℕ) (z : ℝ) :
    (cumulBetaPoly n j).eval z =
      if 1 ≤ j then
        ∑ m ∈ Finset.Icc j n,
          (-1 : ℝ) ^ (m - j) * (n.choose m : ℝ) * ((m - 1).choose (j - 1) : ℝ) * z ^ m
      else 0 := by
  by_cases hj : 1 ≤ j
  · rw [ite_eq_left hj, eval_cumulBetaPoly_of_one_le hj]
  · rw [ite_eq_right hj, cumulBetaPoly_def, ite_eq_right hj, Polynomial.eval_zero]

/-- Degree upper bound `(cumulBetaPoly n j).degree ≤ n` for all `n, j : ℕ`. -/
theorem degree_cumulBetaPoly_le (n j : ℕ) :
    (cumulBetaPoly n j).degree ≤ (n : WithBot ℕ) := by
  rw [cumulBetaPoly_def]
  split_ifs with hj
  · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun m hm ↦ ?_)
    have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans ?_
    exact WithBot.coe_le_coe.mpr hmn
  · simp

/-- For `1 ≤ j` and `j ≤ n`, the degree-$n$ coefficient of `cumulBetaPoly n j` equals
`(-1) ^ (n - j) * (n - 1).choose (j - 1)`. -/
theorem coeff_cumulBetaPoly_top {n j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ n) :
    (cumulBetaPoly n j).coeff n = (-1 : ℝ) ^ (n - j) * ((n - 1).choose (j - 1) : ℝ) := by
  rw [cumulBetaPoly_def, ite_eq_left hj₁, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.Icc j n) n, ite_eq_left (Finset.mem_Icc.mpr ⟨hj₂, le_rfl⟩),
    Nat.choose_self, Nat.cast_one, mul_one]

/-- For `1 ≤ j` and `j ≤ n`, the polynomial `cumulBetaPoly n j` is nonzero. -/
theorem cumulBetaPoly_ne_zero {n j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ n) : cumulBetaPoly n j ≠ 0 := by
  intro h0
  have htop := coeff_cumulBetaPoly_top hj₁ hj₂
  rw [h0, Polynomial.coeff_zero] at htop
  have hchoose_pos : 0 < (n - 1).choose (j - 1) := Nat.choose_pos (Nat.sub_le_sub_right hj₂ 1)
  have hne : (-1 : ℝ) ^ (n - j) * ((n - 1).choose (j - 1) : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hchoose_pos.ne')
  exact hne htop.symm

/-- For `1 ≤ j` and `j ≤ n`, `cumulBetaPoly n j` has exact degree `n`. -/
theorem degree_cumulBetaPoly {n j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ n) :
    (cumulBetaPoly n j).degree = (n : WithBot ℕ) := by
  refine le_antisymm (degree_cumulBetaPoly_le n j) (Polynomial.le_degree_of_ne_zero ?_)
  rw [coeff_cumulBetaPoly_top hj₁ hj₂]
  have hchoose_pos : 0 < (n - 1).choose (j - 1) := Nat.choose_pos (Nat.sub_le_sub_right hj₂ 1)
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hchoose_pos.ne')

private lemma factorial_mul_choose_identity {n j m : ℕ} (hjm : j + 1 ≤ m) (hmn : m ≤ n) :
    n.factorial * (n - 1 - j).choose (m - (j + 1)) =
      n.choose m * (m - 1).choose j * m * j.factorial * (n - 1 - j).factorial := by
  have hpos : 0 < (m - (j + 1)).factorial * (n - m).factorial :=
     Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hsub₁ : n - 1 - j - (m - (j + 1)) = n - m := by omega
  have hle₁ : m - (j + 1) ≤ n - 1 - j := by omega
  have hchoose₁ := Nat.choose_mul_factorial_mul_factorial hle₁
  rw [hsub₁] at hchoose₁
  have hsub₂ : m - 1 - j = m - (j + 1) := by omega
  have hle₂ : j ≤ m - 1 := by omega
  have hchoose₂ := Nat.choose_mul_factorial_mul_factorial hle₂
  rw [hsub₂] at hchoose₂
  have hm_fac : m * (m - 1).factorial = m.factorial := by
    rcases m with _ | m'
    · omega
    · exact (Nat.factorial_succ m').symm
  have hchoose₃ := Nat.choose_mul_factorial_mul_factorial hmn
  calc
    n.factorial * (n - 1 - j).choose (m - (j + 1)) *
        ((m - (j + 1)).factorial * (n - m).factorial) =
      n.factorial *
        ((n - 1 - j).choose (m - (j + 1)) * (m - (j + 1)).factorial * (n - m).factorial) := by
      ring
    _ = n.factorial * (n - 1 - j).factorial := by rw [hchoose₁]
    _ = (n.choose m * m.factorial * (n - m).factorial) * (n - 1 - j).factorial := by
      rw [hchoose₃]
    _ = n.choose m * (m * ((m - 1).choose j * j.factorial * (m - (j + 1)).factorial)) *
        (n - m).factorial * (n - 1 - j).factorial := by
      rw [← hm_fac, ← hchoose₂]
    _ = n.choose m * (m - 1).choose j * m * j.factorial * (n - 1 - j).factorial *
        ((m - (j + 1)).factorial * (n - m).factorial) := by
      ring

/-- **Explicit Polynomial Formula for Cumulative Simplex Marginals.** Under the uniform distribution
`flatDirichletMeasure n` on the standard $n$-simplex, the cumulative distribution function of the
$j$-th cumulative coordinate `cumulDist x j` ($0$-indexed by `j : Fin n`) at `z ∈ [0, 1]` equals
$\sum_{m = j+1}^n (-1)^{m - (j+1)} \binom{n}{m} \binom{m-1}{j} z^m$. -/
theorem cdf_map_cumulDist_flatDirichletMeasure {n : ℕ} (j : Fin n) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    cdf ((flatDirichletMeasure n).map (fun x ↦ cumulDist x j)) z =
      ∑ m ∈ Finset.Icc (j.1 + 1) n,
        (-1 : ℝ) ^ (m - (j.1 + 1)) * (n.choose m : ℝ) *
          ((m - 1).choose j.1 : ℝ) * z ^ m := by
  have ha : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - j := sub_pos.mpr (Nat.cast_lt.mpr j.2)
  rw [map_cumulDist_flatDirichletMeasure j, TauCeti.Probability.cdf_betaMeasure_eq ha hb,
    TauCeti.regularizedIncompleteBeta_def_of_mem_Icc ha hb hz]
  let k : ℕ := n - 1 - j.1
  have hk_cast : (n : ℝ) - j - 1 = (k : ℝ) := by
    have hk_nat : k + j.1 + 1 = n := by dsimp [k]; omega
    have hk_real : (k : ℝ) + (j : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hk_nat
    linarith
  have hint_eq :
      (∫ t in (0 : ℝ)..z, t ^ ((j : ℝ) + 1 - 1) * (1 - t) ^ ((n : ℝ) - j - 1)) =
        ∫ t in (0 : ℝ)..z,
          ∑ l ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ l * (k.choose l : ℝ)) * t ^ (l + j.1) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [add_sub_cancel_right, Real.rpow_natCast, hk_cast, Real.rpow_natCast]
    have hpow : (1 - t) ^ k =
        ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l * (k.choose l : ℝ) * t ^ l := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hpow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show t ^ j.1 * ((-1 : ℝ) ^ l * (k.choose l : ℝ) * t ^ l) =
      ((-1 : ℝ) ^ l * (k.choose l : ℝ)) * (t ^ l * t ^ j.1) by ring, ← pow_add]
  have hsum_int :
      (∫ t in (0 : ℝ)..z,
          ∑ l ∈ Finset.range (k + 1),
            ((-1 : ℝ) ^ l * (k.choose l : ℝ)) * t ^ (l + j.1)) =
        ∑ l ∈ Finset.range (k + 1),
          ((-1 : ℝ) ^ l * (k.choose l : ℝ)) *
            (z ^ (l + j.1 + 1) / (((l + j.1 : ℕ) : ℝ) + 1)) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
    · intro l _
      exact Continuous.intervalIntegrable (by fun_prop) 0 z
  have hbeta : beta ((j : ℝ) + 1) ((n : ℝ) - j) =
      (j.1.factorial : ℝ) * (k.factorial : ℝ) / (n.factorial : ℝ) := by
    rw [ProbabilityTheory.beta, show (j : ℝ) + 1 + ((n : ℝ) - j) = (n : ℝ) + 1 by ring,
      show (n : ℝ) - j = (k : ℝ) + 1 by linarith [hk_cast],
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  rw [hint_eq, hsum_int, hbeta, Finset.sum_div]
  refine Finset.sum_bij (fun l _ ↦ l + (j.1 + 1)) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_range] at hl
    rw [Finset.mem_Icc]
    exact ⟨by omega, by dsimp [k] at hl; omega⟩
  · intro l₁ _ l₂ _ h
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨m - (j.1 + 1), Finset.mem_range.mpr (by dsimp [k]; omega), by omega⟩
  · intro l hl
    rw [Finset.mem_range] at hl
    generalize hm_def : l + (j.1 + 1) = m
    have hm_eq : l + j.1 + 1 = m := by omega
    have hm_cast : ((l + j.1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      rw [← hm_eq]
      push_cast
      ring
    have hml : m - (j.1 + 1) = l := by omega
    have hjm : j.1 + 1 ≤ m := by omega
    have hmn : m ≤ n := by dsimp [k] at hl; omega
    have hfac_real : (n.factorial : ℝ) * (k.choose l : ℝ) =
        (n.choose m : ℝ) * ((m - 1).choose j.1 : ℝ) * (m : ℝ) *
          (j.1.factorial : ℝ) * (k.factorial : ℝ) := by
      have hid := factorial_mul_choose_identity hjm hmn
      rw [hml] at hid
      exact_mod_cast hid
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hjf : (j.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.1.factorial_ne_zero
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [hm_cast, hml]
    field_simp [hm0, hjf, hkf, hnf]
    linear_combination z ^ m * hfac_real

/-- On `[0, 1]`, the cumulative distribution function of `cumulDist x j` under
`flatDirichletMeasure n` agrees with `(cumulBetaPoly n (j.1 + 1)).eval z`. -/
theorem cdf_map_cumulDist_flatDirichletMeasure_eq_eval {n : ℕ} (j : Fin n) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    cdf ((flatDirichletMeasure n).map (fun x ↦ cumulDist x j)) z =
      (cumulBetaPoly n (j.1 + 1)).eval z := by
  rw [cdf_map_cumulDist_flatDirichletMeasure j hz,
    eval_cumulBetaPoly_of_one_le (Nat.le_add_left 1 j.1), add_tsub_cancel_right]

/-! ### 3. Order-statistic CDF and unit-interval expectation -/

/-- Cumulative distribution function $F_j^{(i)}(z)$ of the order statistic `cumulOrderStat x j i`
on `[0, 1]` under the product of `flatDirichletMeasure n`. -/
theorem cdf_map_cumulOrderStat_pi_flatDirichletMeasure {n d : ℕ}
    (j : Fin n) (i : Fin d) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    cdf ((Measure.pi fun _ ↦ flatDirichletMeasure n).map
      (fun x ↦ cumulOrderStat x j i)) z =
      ∑ k ∈ Finset.Icc (i.1 + 1) d,
        (d.choose k : ℝ) * (cumulBetaPoly n (j.1 + 1)).eval z ^ k *
          (1 - (cumulBetaPoly n (j.1 + 1)).eval z) ^ (d - k) := by
  let μ_j : Measure ℝ := (flatDirichletMeasure n).map (fun y ↦ cumulDist y j)
  have _ : IsProbabilityMeasure μ_j :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cumulDist j).aemeasurable).mpr inferInstance
  have hmap :
      (Measure.pi fun _ : Fin d ↦ flatDirichletMeasure n).map (fun x ↦ cumulOrderStat x j i) =
        (Measure.pi fun _ : Fin d ↦ μ_j).map (TauCeti.orderStatistic i) := by
    have hcomp :
        (fun x : Fin d → EuclideanSpace ℝ (Fin (n + 1)) ↦ cumulOrderStat x j i) =
          TauCeti.orderStatistic i ∘ fun x ↦ cumulSlice x j := by
      ext x
      exact cumulOrderStat_def x j i
    rw [hcomp, ← Measure.map_map (TauCeti.measurable_orderStatistic i) (measurable_cumulSlice j)]
    congr 1
    dsimp only [μ_j]
    simp_rw [cumulSlice_def]
    exact Measure.pi_map_pi (μ := fun _ : Fin d ↦ flatDirichletMeasure n)
      (f := fun _ y ↦ cumulDist y j) fun _ ↦ (measurable_cumulDist j).aemeasurable
  rw [hmap, TauCeti.Probability.cdf_map_orderStatistic_pi,
    cdf_map_cumulDist_flatDirichletMeasure_eq_eval j hz]

/-- For any probability measure `ν` on `ℝ` supported almost everywhere on `[0, 1]`, the mean
`∫ y, y ∂ν` equals `1 - ∫ z in (0 : ℝ)..1, cdf ν z`. -/
theorem integral_eq_one_sub_integral_cdf_of_ae_mem_Icc {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1) :
    ∫ y, y ∂ν = 1 - ∫ z in (0 : ℝ)..1, cdf ν z := by
  have hint : Integrable (fun y : ℝ ↦ y) ν := Integrable.of_mem_Icc 0 1 aemeasurable_id hν
  have hnn : 0 ≤ᵐ[ν] (fun y : ℝ ↦ y) := hν.mono fun _ hy ↦ hy.1
  rw [hint.integral_eq_integral_meas_lt hnn]
  have htrunc :
      (∫ z in Set.Ioi (0 : ℝ), ν.real {y | z < y}) =
        ∫ z in Set.Ioc (0 : ℝ) 1, ν.real (Set.Ioi z) := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      nullMeasurableSet_Ioi Ioc_subset_Ioi_self (Filter.Eventually.of_forall fun z hz ↦ ?_)
    have hz1 : 1 < z := not_le.mp fun hle ↦ hz.2 ⟨hz.1, hle⟩
    have hnull : ν {y : ℝ | z < y} = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hν.mono fun y hy hzy ↦ not_lt.mpr hy.2 (hz1.trans hzy))
    simp [measureReal_def, hnull]
  rw [htrunc, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (monotone_cdf ν).intervalIntegrable,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Expected value of the cumulative order statistic `cumulOrderStat x j i` under the product of
`flatDirichletMeasure n`, expressed via the unit-interval integral of its binomial-tail CDF. -/
theorem integral_cumulOrderStat_pi_flatDirichletMeasure {n d : ℕ}
    (j : Fin n) (i : Fin d) :
    ∫ x, cumulOrderStat x j i ∂(Measure.pi fun _ ↦ flatDirichletMeasure n) =
      1 - ∫ z in (0 : ℝ)..1,
        ∑ k ∈ Finset.Icc (i.1 + 1) d,
          (d.choose k : ℝ) * (cumulBetaPoly n (j.1 + 1)).eval z ^ k *
            (1 - (cumulBetaPoly n (j.1 + 1)).eval z) ^ (d - k) := by
  let μ := Measure.pi fun _ : Fin d ↦ flatDirichletMeasure n
  let ν := μ.map (fun x ↦ cumulOrderStat x j i)
  have hmeas : Measurable (fun x : Fin d → EuclideanSpace ℝ (Fin (n + 1)) ↦ cumulOrderStat x j i) :=
    measurable_cumulOrderStat j i
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  have hae : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [ν]
    rw [ae_map_iff hmeas.aemeasurable (p := fun y ↦ y ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc]
    filter_upwards [ae_mem_probSimplex_pi_flatDirichletMeasure n d] with x hx
    exact cumulOrderStat_mem_Icc_of_mem_probSimplex hx j i
  calc
    ∫ x, cumulOrderStat x j i ∂μ = ∫ y, y ∂ν :=
      (integral_map hmeas.aemeasurable aestronglyMeasurable_id).symm
    _ = 1 - ∫ z in (0 : ℝ)..1, cdf ν z := integral_eq_one_sub_integral_cdf_of_ae_mem_Icc hae
    _ = 1 - ∫ z in (0 : ℝ)..1,
          ∑ k ∈ Finset.Icc (i.1 + 1) d,
            (d.choose k : ℝ) * (cumulBetaPoly n (j.1 + 1)).eval z ^ k *
              (1 - (cumulBetaPoly n (j.1 + 1)).eval z) ^ (d - k) := by
      congr 1
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hz
      exact cdf_map_cumulOrderStat_pi_flatDirichletMeasure j i hz

/-! ### 4. Main result: nonrecursive expected value formula (Theorem 4.2) -/

/-- The generalized earth mover's distance `genEMD` is integrable with respect to the product of
`flatDirichletMeasure n`. -/
theorem integrable_genEMD_pi_flatDirichletMeasure (n d : ℕ) :
    Integrable (genEMD (n := n) (d := d)) (Measure.pi fun _ ↦ flatDirichletMeasure n) :=
  integrable_genEMD_of_ae_mem_probSimplex (ae_mem_probSimplex_pi_flatDirichletMeasure n d)

/-- The integrand polynomial
$\sum_{j=1}^n \sum_{k=1}^{d-1} \mathrm{wt}_{\mathrm{L}}(k) \binom{d}{k} F_j(X)^k (1 - F_j(X))^{d-k}$
of degree at most $dn$ whose unit-interval integral equals the expected generalized earth mover's
distance on $(\mathcal{P}_n)^d$. -/
def expectedEMDIntegrandPoly (n d : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 d,
    Polynomial.C ((leeWeight d k : ℝ) * (d.choose k : ℝ)) *
      cumulBetaPoly n j ^ k * (1 - cumulBetaPoly n j) ^ (d - k)

/-- Definitional expansion of `expectedEMDIntegrandPoly`. -/
theorem expectedEMDIntegrandPoly_def (n d : ℕ) :
    expectedEMDIntegrandPoly n d =
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 d,
        Polynomial.C ((leeWeight d k : ℝ) * (d.choose k : ℝ)) *
          cumulBetaPoly n j ^ k * (1 - cumulBetaPoly n j) ^ (d - k) := by rfl

@[simp, grind =]
theorem eval_expectedEMDIntegrandPoly (n d : ℕ) (z : ℝ) :
    (expectedEMDIntegrandPoly n d).eval z =
      ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 d,
        (leeWeight d k : ℝ) * (d.choose k : ℝ) *
          (cumulBetaPoly n j).eval z ^ k * (1 - (cumulBetaPoly n j).eval z) ^ (d - k) := by
  rw [expectedEMDIntegrandPoly_def]
  simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C]

/-- The integrand polynomial `expectedEMDIntegrandPoly n d` has degree at most `d * n`. -/
theorem degree_expectedEMDIntegrandPoly_le (n d : ℕ) :
    (expectedEMDIntegrandPoly n d).degree ≤ ((d * n : ℕ) : WithBot ℕ) := by
  rw [expectedEMDIntegrandPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkd : k ≤ d := (Finset.mem_Ico.mp hk).2.le
  have hp : (cumulBetaPoly n j).degree ≤ (n : WithBot ℕ) := degree_cumulBetaPoly_le n j
  have h1p : (1 - cumulBetaPoly n j).degree ≤ (n : WithBot ℕ) := by
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ hp)
    exact Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))
  have hpk : (cumulBetaPoly n j ^ k).degree ≤ ((k * n : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_pow_le _ k).trans (by simpa [nsmul_eq_mul] using nsmul_le_nsmul_right hp k)
  have h1pk : ((1 - cumulBetaPoly n j) ^ (d - k)).degree ≤ (((d - k) * n : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_pow_le _ (d - k)).trans
      (by simpa [nsmul_eq_mul] using nsmul_le_nsmul_right h1p (d - k))
  have hcpk :
      (Polynomial.C ((leeWeight d k : ℝ) * (d.choose k : ℝ)) * cumulBetaPoly n j ^ k).degree ≤
        ((k * n : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    simpa using
      add_le_add (Polynomial.degree_C_le (a := (leeWeight d k : ℝ) * (d.choose k : ℝ))) hpk
  refine (Polynomial.degree_mul_le _ _).trans ?_
  refine (add_le_add hcpk h1pk).trans ?_
  rw [← Nat.cast_add, ← add_mul, Nat.add_sub_of_le hkd]

/-- **Nonrecursive Expected Value of the Generalized Earth Mover's Distance.** For $d$ independent
uniformly distributed points in the standard $n$-simplex `probSimplex n`, the expected value of
`genEMD` equals
$$\int_0^1 \sum_{j=1}^n \sum_{k=1}^{d-1} \mathrm{wt}_{\mathrm{L}}(k) \binom{d}{k}
  F_j(z)^k \bigl(1 - F_j(z)\bigr)^{d-k} \, dz.$$ -/
theorem integral_genEMD_pi_flatDirichletMeasure (n d : ℕ) :
    ∫ x : Fin d → EuclideanSpace ℝ (Fin (n + 1)),
        genEMD x ∂(Measure.pi fun _ ↦ flatDirichletMeasure n) =
      ∫ z in (0 : ℝ)..1,
        ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Ico 1 d,
          (leeWeight d k : ℝ) * (d.choose k : ℝ) *
            (cumulBetaPoly n j).eval z ^ k * (1 - (cumulBetaPoly n j).eval z) ^ (d - k) := by
  let μ := Measure.pi fun _ : Fin d ↦ flatDirichletMeasure n
  let B (j k : ℕ) (z : ℝ) : ℝ :=
    (d.choose k : ℝ) * (cumulBetaPoly n j).eval z ^ k *
      (1 - (cumulBetaPoly n j).eval z) ^ (d - k)
  have hB_cont (j k : ℕ) : Continuous (B j k) := by
    dsimp [B]
    fun_prop
  have hae_simplex := ae_mem_probSimplex_pi_flatDirichletMeasure n d
  have hint_ord (j : Fin n) (i : Fin d) : Integrable (fun x ↦ cumulOrderStat x j i) μ := by
    refine Integrable.of_mem_Icc 0 1 (measurable_cumulOrderStat j i).aemeasurable ?_
    filter_upwards [hae_simplex] with x hx
    exact cumulOrderStat_mem_Icc_of_mem_probSimplex hx j i
  have hstep1 :
      ∫ x, genEMD x ∂μ =
        ∑ j : Fin n, ∑ i : Fin d, (medianSign d i : ℝ) * ∫ x, cumulOrderStat x j i ∂μ := by
    rw [integral_congr_ae (ae_eq_sum_l1Dispersion_of_ae_mem_probSimplex hae_simplex)]
    have hslice_eq (j : Fin n) (x : Fin d → EuclideanSpace ℝ (Fin (n + 1))) :
        Real.l1Dispersion (cumulSlice x j) =
          ∑ i : Fin d, (medianSign d i : ℝ) * cumulOrderStat x j i := by
      rw [l1Dispersion_eq_sum_medianSign_mul]
      simp_rw [← cumulOrderStat_def]
    simp_rw [hslice_eq]
    rw [integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun i _ ↦ (hint_ord j i).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ (hint_ord j i).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  change ∫ x, genEMD x ∂μ = _
  rw [hstep1]
  have hslice_j (j : Fin n) :
      (∑ i : Fin d, (medianSign d i : ℝ) * ∫ x, cumulOrderStat x j i ∂μ) =
        ∫ z in (0 : ℝ)..1,
          ∑ k ∈ Finset.Ico 1 d, (leeWeight d k : ℝ) * B (j.1 + 1) k z := by
    dsimp only [μ]
    simp_rw [integral_cumulOrderStat_pi_flatDirichletMeasure j, mul_sub, mul_one,
      Finset.sum_sub_distrib]
    have hsum0 : ∑ i : Fin d, (medianSign d i : ℝ) = 0 := by
      rw [← Int.cast_sum, sum_medianSign_eq_zero, Int.cast_zero]
    rw [hsum0, zero_sub, ← Finset.sum_neg_distrib]
    have hpull :
        (∑ i : Fin d,
            -((medianSign d i : ℝ) *
              ∫ z in (0 : ℝ)..1, ∑ k ∈ Finset.Icc (i.1 + 1) d, B (j.1 + 1) k z)) =
          ∫ z in (0 : ℝ)..1,
            ∑ i : Fin d, ∑ k ∈ Finset.Icc (i.1 + 1) d,
              (-(medianSign d i : ℝ)) * B (j.1 + 1) k z := by
      have hterm (i : Fin d) :
          -((medianSign d i : ℝ) *
              ∫ z in (0 : ℝ)..1, ∑ k ∈ Finset.Icc (i.1 + 1) d, B (j.1 + 1) k z) =
            ∫ z in (0 : ℝ)..1,
              ∑ k ∈ Finset.Icc (i.1 + 1) d, (-(medianSign d i : ℝ)) * B (j.1 + 1) k z := by
        rw [neg_mul_eq_neg_mul, ← intervalIntegral.integral_const_mul]
        congr 1
        ext z
        rw [Finset.mul_sum]
      simp_rw [hterm]
      rw [← intervalIntegral.integral_finsetSum]
      intro i _
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [hpull]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    have hswap :
        (∑ i : Fin d, ∑ k ∈ Finset.Icc (i.1 + 1) d,
            (-(medianSign d i : ℝ)) * B (j.1 + 1) k z) =
          ∑ k ∈ Finset.Icc 1 d,
            (-(∑ i : Fin d with i.1 < k, (medianSign d i : ℝ))) * B (j.1 + 1) k z := by
      calc
        (∑ i : Fin d, ∑ k ∈ Finset.Icc (i.1 + 1) d,
            (-(medianSign d i : ℝ)) * B (j.1 + 1) k z) =
          ∑ i : Fin d, ∑ k ∈ Finset.Icc 1 d,
            if i.1 < k then (-(medianSign d i : ℝ)) * B (j.1 + 1) k z else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext k
          simp only [Finset.mem_Icc, Finset.mem_filter]
          omega
        _ = ∑ k ∈ Finset.Icc 1 d, ∑ i : Fin d,
              if i.1 < k then (-(medianSign d i : ℝ)) * B (j.1 + 1) k z else 0 :=
          Finset.sum_comm
        _ = ∑ k ∈ Finset.Icc 1 d,
              (-(∑ i : Fin d with i.1 < k, (medianSign d i : ℝ))) * B (j.1 + 1) k z := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_filter, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [hswap]
    have hlee :
        (∑ k ∈ Finset.Icc 1 d,
            (-(∑ i : Fin d with i.1 < k, (medianSign d i : ℝ))) * B (j.1 + 1) k z) =
          ∑ k ∈ Finset.Icc 1 d, (leeWeight d k : ℝ) * B (j.1 + 1) k z := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      have hms : (leeWeight d k : ℝ) = -∑ i : Fin d with i.1 < k, (medianSign d i : ℝ) := by
        exact_mod_cast leeWeight_eq_neg_sum_medianSign hkd
      rw [← hms]
    rw [hlee]
    exact (Finset.sum_subset Finset.Ico_subset_Icc_self fun k hk hnot ↦ by
      have hkeq : k = d := by
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_Ico] at hnot
        omega
      rw [hkeq, leeWeight_self, Nat.cast_zero, zero_mul]).symm
  simp_rw [hslice_j]
  have hreindex :
      (∑ j : Fin n,
          ∫ z in (0 : ℝ)..1, ∑ k ∈ Finset.Ico 1 d, (leeWeight d k : ℝ) * B (j.1 + 1) k z) =
        ∑ j ∈ Finset.Icc 1 n,
          ∫ z in (0 : ℝ)..1, ∑ k ∈ Finset.Ico 1 d, (leeWeight d k : ℝ) * B j k z := by
    refine Finset.sum_bij (fun j _ ↦ j.1 + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j _
      exact Finset.mem_Icc.mpr ⟨by omega, j.2⟩
    · intro j₁ _ j₂ _ h
      exact Fin.ext (by omega)
    · intro m hm
      rw [Finset.mem_Icc] at hm
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  rw [hreindex, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun z _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [B]
    ring
  · intro j _
    exact Continuous.intervalIntegrable (by fun_prop) 0 1

/-- Polynomial-integrand form of the expected generalized earth mover's distance on
$(\mathcal{P}_n)^d$: it equals `∫ z in (0 : ℝ)..1, (expectedEMDIntegrandPoly n d).eval z`. -/
theorem integral_genEMD_pi_flatDirichletMeasure_eq_poly (n d : ℕ) :
    ∫ x : Fin d → EuclideanSpace ℝ (Fin (n + 1)),
        genEMD x ∂(Measure.pi fun _ ↦ flatDirichletMeasure n) =
      ∫ z in (0 : ℝ)..1, (expectedEMDIntegrandPoly n d).eval z := by
  rw [integral_genEMD_pi_flatDirichletMeasure]
  simp_rw [eval_expectedEMDIntegrandPoly]

/-- Concrete evaluation on $(\mathcal{P}_1)^2$: the expected classical EMD between two independent
uniformly distributed points on the $1$-simplex equals $1 / 3$. -/
theorem integral_genEMD_pi_flatDirichletMeasure_one_two :
    ∫ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
        genEMD x ∂(Measure.pi fun _ ↦ flatDirichletMeasure 1) = 1 / 3 := by
  rw [integral_genEMD_pi_flatDirichletMeasure]
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  have hIco : Finset.Ico 1 2 = {1} := by decide
  have hpoly : ∀ z : ℝ,
      (∑ j ∈ Finset.Icc 1 1, ∑ k ∈ Finset.Ico 1 2,
        (leeWeight 2 k : ℝ) * ((2 : ℕ).choose k : ℝ) *
          (cumulBetaPoly 1 j).eval z ^ k * (1 - (cumulBetaPoly 1 j).eval z) ^ (2 - k)) =
        2 * z ^ 1 - 2 * z ^ 2 := by
    intro z
    rw [hIcc, hIco, Finset.sum_singleton, Finset.sum_singleton,
      eval_cumulBetaPoly_of_one_le le_rfl, hIcc, Finset.sum_singleton, leeWeight_def]
    norm_num
    ring
  simp_rw [hpoly]
  rw [intervalIntegral.integral_sub
      ((continuous_pow 1).intervalIntegrable 0 1 |>.const_mul 2)
      ((continuous_pow 2).intervalIntegrable 0 1 |>.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num

/-- Concrete evaluation on $(\mathcal{P}_1)^3$: the expected generalized EMD among three
independent uniformly distributed points on the $1$-simplex equals $1 / 2$. -/
theorem integral_genEMD_pi_flatDirichletMeasure_one_three :
    ∫ x : Fin 3 → EuclideanSpace ℝ (Fin 2),
        genEMD x ∂(Measure.pi fun _ ↦ flatDirichletMeasure 1) = 1 / 2 := by
  rw [integral_genEMD_pi_flatDirichletMeasure]
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  have hIco : Finset.Ico 1 3 = {1, 2} := by decide
  have hpoly : ∀ z : ℝ,
      (∑ j ∈ Finset.Icc 1 1, ∑ k ∈ Finset.Ico 1 3,
        (leeWeight 3 k : ℝ) * ((3 : ℕ).choose k : ℝ) *
          (cumulBetaPoly 1 j).eval z ^ k * (1 - (cumulBetaPoly 1 j).eval z) ^ (3 - k)) =
        3 * z ^ 1 - 3 * z ^ 2 := by
    intro z
    rw [hIcc, hIco, Finset.sum_singleton, Finset.sum_pair (by decide),
      eval_cumulBetaPoly_of_one_le le_rfl, hIcc, Finset.sum_singleton, leeWeight_def,
      leeWeight_def]
    norm_num
    ring
  simp_rw [hpoly]
  rw [intervalIntegral.integral_sub
      ((continuous_pow 1).intervalIntegrable 0 1 |>.const_mul 3)
      ((continuous_pow 2).intervalIntegrable 0 1 |>.const_mul 3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  norm_num

end ProbabilityTheory

end
