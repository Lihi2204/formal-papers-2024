module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Poisson
   Distribution", arXiv:2410.15914, https://arxiv.org/abs/2410.15914v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2410_15914.Defs
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Moments, Recurrence Relation, and MGF of the Wright-Type Poisson Distribution

Formalizes the remaining parts of Section 2 of Dharmendra Kumar Singh, *On Poisson Distribution*
(`arXiv:2410.15914`):

- **Mean (Method I and Method II, equations (2.1), (2.2), (2.3))**:
  `wrightPoisson_mean_method1`, `wrightPoisson_mean_method2_prabhakar`,
  `wrightPoisson_mean_method2_wright`, and the $\alpha = \beta = 1$ reduction
  `wrightPoisson_mean_one_one`.
- **Second Moment and Variance (Method I and Method II, equations (2.4), (2.5), (2.6))**:
  `wrightPoisson_secondMoment_method1`, `wrightPoisson_secondMoment_method2_prabhakar`,
  `wrightPoisson_secondMoment_method2_wright`, `wrightPoisson_secondMoment_one_one`, and
  `wrightPoisson_variance_one_one`.
- **Recurrence Relation (equations (2.7), (2.8), (2.9))**:
  `wrightPoissonProb_succ` and `wrightPoissonProb_succ_one_one`.
- **Moment Generating Function (equations (2.10), (2.11))**:
  `wrightPoisson_mgf_mittagLeffler`, `wrightPoisson_mgf_wright`, and `wrightPoisson_mgf_one_one`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2410_15914

/-! ### 1. Gamma Recurrence and Expectation Helpers -/

private lemma self_div_Gamma_add_one (x : ℝ) :
    x / Real.Gamma (x + 1) = 1 / Real.Gamma x := by
  by_cases hx : x = 0
  · subst hx; simp [Real.Gamma_zero]
  · rw [Real.Gamma_add_one hx]; field_simp [hx]

private lemma self_mul_sub_one_div_Gamma_add_one (x : ℝ) :
    x * (x - 1) / Real.Gamma (x + 1) = 1 / Real.Gamma (x - 1) := by
  calc x * (x - 1) / Real.Gamma (x + 1)
      = (x / Real.Gamma (x + 1)) * (x - 1) := by ring
    _ = (1 / Real.Gamma x) * (x - 1) := by rw [self_div_Gamma_add_one]
    _ = (x - 1) / Real.Gamma ((x - 1) + 1) := by ring_nf
    _ = 1 / Real.Gamma (x - 1) := self_div_Gamma_add_one (x - 1)

private lemma wrightPoissonPMF_toMeasure_eq_sum {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hm : 0 < m) :
    (wrightPoissonPMF hα hβ hm).toMeasure =
      Measure.sum (fun r : ℕ ↦ wrightPoissonPMF hα hβ hm r • Measure.dirac r) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [PMF.toMeasure_apply _ hs, Measure.sum_apply _ hs]
  refine tsum_congr fun r ↦ ?_
  by_cases hr : r ∈ s <;> simp [hr]

/-- Characterization of integrability against the Wright-type Poisson measure. -/
theorem integrable_wrightPoissonPMF_iff {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m)
    {f : ℕ → ℝ} :
    Integrable f (wrightPoissonPMF hα hβ hm).toMeasure ↔
      Summable (fun r : ℕ ↦ wrightPoissonProb α β m r * ‖f r‖) := by
  rw [wrightPoissonPMF_toMeasure_eq_sum,
    integrable_sum_dirac_iff (fun r ↦ (wrightPoissonPMF hα hβ hm).apply_ne_top r)]
  congrm Summable (fun r ↦ ?_ * _)
  exact wrightPoissonPMF_apply hα hβ hm r

/-- Expectation with respect to `wrightPoissonPMF` as an infinite series over `ℕ`. -/
theorem integral_wrightPoissonPMF_eq_tsum {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m)
    {f : ℕ → ℝ} (hf : Integrable f (wrightPoissonPMF hα hβ hm).toMeasure) :
    ∫ r, f r ∂(wrightPoissonPMF hα hβ hm).toMeasure =
      ∑' r : ℕ, wrightPoissonProb α β m r * f r := by
  rw [PMF.integral_eq_tsum _ _ hf]
  refine tsum_congr fun r ↦ ?_
  rw [wrightPoissonPMF_apply, smul_eq_mul]

/-! ### 2. First Moment / Mean (Method I and Method II, Equations (2.1)–(2.3)) -/

private lemma hasSum_genWright_one_one {α : ℝ} (a : ℝ) (hα : 0 < α) (β m : ℝ) :
    HasSum (fun r : ℕ ↦
      (Real.Gamma (a + 1 * (r : ℝ)) / Real.Gamma (β + α * (r : ℝ))) * (m ^ r / (r.factorial : ℝ)))
      (Real.genWright 1 1 ![a] ![1] ![β] ![α] m) := by
  have h := Real.hasSum_genWright (![a] : Fin 1 → ℝ) (α := (![1] : Fin 1 → ℝ))
    (fun i ↦ by fin_cases i; exact zero_le_one) (![β] : Fin 1 → ℝ) (β := (![α] : Fin 1 → ℝ))
    (by simp; linarith) m
  refine h.congr_fun fun r ↦ ?_
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero]

private lemma hasSum_mul_wrightPoissonProb {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    HasSum (fun r : ℕ ↦ (r : ℝ) * wrightPoissonProb α β m r)
      ((Real.genWright 1 1 ![2] ![1] ![β] ![α] m - wrightDenom α β m) /
        wrightDenom α β m) := by
  have h1 := hasSum_genWright_one_one 2 hα β m
  have h2 := hasSum_genWright_one_one 1 hα β m
  have hsub := (h1.sub h2).div_const (wrightDenom α β m)
  refine hsub.congr_fun fun r ↦ ?_
  have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hG1 : Real.Gamma (1 + 1 * (r : ℝ)) = (r.factorial : ℝ) := by
    rw [one_mul, add_comm]; exact Real.Gamma_nat_eq_factorial r
  have hG2 : Real.Gamma (2 + 1 * (r : ℝ)) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
    rw [one_mul, show (2 : ℝ) + (r : ℝ) = ((r : ℝ) + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_nat_eq_factorial r]
  unfold wrightPoissonProb
  rw [hG1, hG2, add_comm β (α * _)]
  field_simp [hfac]
  ring

/-- Summability of $r \cdot P(\alpha, \beta, 1, m, r)$ for $\alpha, \beta, m > 0$. -/
theorem summable_mul_wrightPoissonProb {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    Summable (fun r : ℕ ↦ (r : ℝ) * wrightPoissonProb α β m r) :=
  (hasSum_mul_wrightPoissonProb hα hβ hm).summable

/-- Equation (2.1) (Mean, Method I):
$$\mathbb{E}[X] = \sum_{r=0}^\infty r P(\alpha, \beta, 1, m, r) =
\frac{1}{{}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]}
\left({}_1\Psi_1[m \mid (2,1); (\beta,\alpha)] -
{}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]\right).$$ -/
theorem wrightPoisson_mean_method1 {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    ∫ r, (r : ℝ) ∂(wrightPoissonPMF hα hβ hm).toMeasure =
      (Real.genWright 1 1 ![2] ![1] ![β] ![α] m - wrightDenom α β m) /
        wrightDenom α β m := by
  have hint : Integrable (fun r : ℕ ↦ (r : ℝ)) (wrightPoissonPMF hα hβ hm).toMeasure := by
    rw [integrable_wrightPoissonPMF_iff]
    refine (summable_mul_wrightPoissonProb hα hβ hm).congr fun r ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg r), mul_comm]
  rw [integral_wrightPoissonPMF_eq_tsum hα hβ hm hint]
  simpa [mul_comm] using (hasSum_mul_wrightPoissonProb hα hβ hm).tsum_eq

/-- Equation (2.2) (Mean, Method II, Prabhakar form):
$$\mathbb{E}[X] = \frac{1}{\alpha\, {}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]}
\bigl(E_{\alpha, \beta - 1}^1(m) + (1 - \beta) E_{\alpha, \beta}^1(m)\bigr).$$ -/
theorem wrightPoisson_mean_method2_prabhakar {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    ∫ r, (r : ℝ) ∂(wrightPoissonPMF hα hβ hm).toMeasure =
      (Real.prabhakar α (β - 1) 1 m + (1 - β) * Real.prabhakar α β 1 m) /
        (α * wrightDenom α β m) := by
  have hint : Integrable (fun r : ℕ ↦ (r : ℝ)) (wrightPoissonPMF hα hβ hm).toMeasure := by
    rw [integrable_wrightPoissonPMF_iff]
    refine (summable_mul_wrightPoissonProb hα hβ hm).congr fun r ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg r), mul_comm]
  rw [integral_wrightPoissonPMF_eq_tsum hα hβ hm hint]
  have hs1 : HasSum (fun r : ℕ ↦ m ^ r / Real.Gamma (α * r + (β - 1)))
      (Real.prabhakar α (β - 1) 1 m) := by
    rw [Real.prabhakar_one_gamma]; exact Real.hasSum_mittagLeffler hα (β - 1) m
  have hs2 : HasSum (fun r : ℕ ↦ (1 - β) * (m ^ r / Real.Gamma (α * r + β)))
      ((1 - β) * Real.prabhakar α β 1 m) := by
    rw [Real.prabhakar_one_gamma]; exact (Real.hasSum_mittagLeffler hα β m).mul_left (1 - β)
  have hsum := (hs1.add hs2).div_const (α * wrightDenom α β m)
  rw [← hsum.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  have hrec : (α * (r : ℝ) + β - 1) / Real.Gamma (α * (r : ℝ) + β) =
      1 / Real.Gamma (α * (r : ℝ) + (β - 1)) := by
    have h := self_div_Gamma_add_one (α * (r : ℝ) + β - 1)
    rw [show α * (r : ℝ) + β - 1 + 1 = α * (r : ℝ) + β by ring] at h
    rwa [show α * (r : ℝ) + (β - 1) = α * (r : ℝ) + β - 1 by ring]
  calc wrightPoissonProb α β m r * (r : ℝ)
      = m ^ r * ((α * (r : ℝ) + β - 1) / Real.Gamma (α * r + β) +
          (1 - β) / Real.Gamma (α * r + β)) / (α * wrightDenom α β m) := by
          unfold wrightPoissonProb; field_simp [hα.ne']; ring
    _ = m ^ r * (1 / Real.Gamma (α * r + (β - 1)) + (1 - β) / Real.Gamma (α * r + β)) /
          (α * wrightDenom α β m) := by rw [hrec]
    _ = (m ^ r / Real.Gamma (α * r + (β - 1)) +
          (1 - β) * (m ^ r / Real.Gamma (α * r + β))) / (α * wrightDenom α β m) := by ring

/-- Equation (2.3) (Mean, Method II, generalized Wright form):
$$\mathbb{E}[X] = \frac{1}{\alpha\, {}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]}
\left({}_1\Psi_1[m \mid (1,1); (\beta - 1,\alpha)]
+ (1 - \beta)\, {}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]\right).$$ -/
theorem wrightPoisson_mean_method2_wright {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    ∫ r, (r : ℝ) ∂(wrightPoissonPMF hα hβ hm).toMeasure =
      (Real.genWright 1 1 ![1] ![1] ![β - 1] ![α] m +
        (1 - β) * wrightDenom α β m) / (α * wrightDenom α β m) := by
  rw [wrightPoisson_mean_method2_prabhakar hα hβ hm, ← wrightDenom_eq_prabhakar α (β - 1) m,
    ← wrightDenom_eq_prabhakar α β m]
  rfl

/-- Specialization of the mean to $\alpha = \beta = 1$: $\mathbb{E}[X] = m$. -/
theorem wrightPoisson_mean_one_one {m : ℝ} (hm : 0 < m) :
    ∫ r, (r : ℝ) ∂(wrightPoissonPMF zero_lt_one zero_lt_one hm).toMeasure = m := by
  rw [wrightPoisson_mean_method2_prabhakar zero_lt_one zero_lt_one hm]
  have hden : wrightDenom 1 1 m = Real.exp m := by
    rw [wrightDenom_eq_mittagLeffler, Real.mittagLeffler_one_one]
  have hp0 : Real.prabhakar 1 0 1 m = m * Real.exp m := by
    rw [Real.prabhakar_one_gamma]
    have hshift := Real.mul_mittagLeffler_add_left zero_lt_one 0 m
    rw [add_zero, Real.mittagLeffler_one_one, Real.Gamma_zero, inv_zero, sub_zero] at hshift
    exact hshift.symm
  have hexp : Real.exp m ≠ 0 := Real.exp_ne_zero m
  rw [sub_self, zero_mul, add_zero, one_mul, hden, hp0]
  field_simp [hexp]

/-! ### 3. Second Moment and Variance (Method I and Method II, Equations (2.4)–(2.6)) -/

private lemma hasSum_genWright_two_two (α β m : ℝ) (hα : 0 < α) :
    HasSum (fun r : ℕ ↦
      ((Real.Gamma (1 + 1 * (r : ℝ)) * Real.Gamma (1 + 1 * (r : ℝ))) /
        (Real.Gamma (-1 + 1 * (r : ℝ)) * Real.Gamma (β + α * (r : ℝ)))) *
        (m ^ r / (r.factorial : ℝ)))
      (Real.genWright 2 2 ![1, 1] ![1, 1] ![(-1 : ℝ), β] ![1, α] m) := by
  have h := Real.hasSum_genWright (![1, 1] : Fin 2 → ℝ) (α := (![1, 1] : Fin 2 → ℝ))
    (fun i ↦ by fin_cases i <;> exact zero_le_one)
    (![(-1 : ℝ), β] : Fin 2 → ℝ) (β := (![1, α] : Fin 2 → ℝ))
    (by simp [Fin.sum_univ_two]; linarith) m
  refine h.congr_fun fun r ↦ ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma hasSum_sq_mul_wrightPoissonProb {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    HasSum (fun r : ℕ ↦ (r : ℝ) ^ 2 * wrightPoissonProb α β m r)
      ((Real.genWright 2 2 ![1, 1] ![1, 1] ![(-1 : ℝ), β] ![1, α] m +
        Real.genWright 1 1 ![2] ![1] ![β] ![α] m -
        wrightDenom α β m) / wrightDenom α β m) := by
  have h22 := (hasSum_genWright_two_two α β m hα).div_const (wrightDenom α β m)
  have hmean := hasSum_mul_wrightPoissonProb hα hβ hm
  have htot := h22.add hmean
  rw [← add_div, ← add_sub_assoc] at htot
  refine htot.congr_fun fun r ↦ ?_
  have hfalling : ((Real.Gamma (1 + 1 * (r : ℝ)) * Real.Gamma (1 + 1 * (r : ℝ))) /
      (Real.Gamma (-1 + 1 * (r : ℝ)) * Real.Gamma (β + α * (r : ℝ)))) *
      (m ^ r / (r.factorial : ℝ)) / wrightDenom α β m =
      (r : ℝ) * ((r : ℝ) - 1) * wrightPoissonProb α β m r := by
    rcases r with _ | _ | k
    · have hGm1 : Real.Gamma (-1 : ℝ) = 0 := by
        simpa using Real.Gamma_neg_nat_eq_zero 1
      simp [hGm1]
    · simp [Real.Gamma_zero]
    · have hfac_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hfac_k2 : ((k + 2).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (k + 2).factorial_ne_zero
      have hG1 : Real.Gamma (1 + 1 * ((k + 2 : ℕ) : ℝ)) = ((k + 2).factorial : ℝ) := by
        rw [one_mul, add_comm]; exact Real.Gamma_nat_eq_factorial (k + 2)
      have hGm1 : Real.Gamma (-1 + 1 * ((k + 2 : ℕ) : ℝ)) = (k.factorial : ℝ) := by
        rw [one_mul, show (-1 : ℝ) + ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
        exact Real.Gamma_nat_eq_factorial k
      have hfac_rel : ((k + 2).factorial : ℝ) =
          ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      unfold wrightPoissonProb
      rw [hG1, hGm1, hfac_rel, add_comm β (α * _)]
      field_simp [hfac_k, hfac_k2]
      push_cast; ring
  rw [hfalling]
  ring

/-- Summability of $r^2 \cdot P(\alpha, \beta, 1, m, r)$ for $\alpha, \beta, m > 0$. -/
theorem summable_sq_mul_wrightPoissonProb {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    Summable (fun r : ℕ ↦ (r : ℝ) ^ 2 * wrightPoissonProb α β m r) :=
  (hasSum_sq_mul_wrightPoissonProb hα hβ hm).summable

/-- Equation (2.4) (Second Moment, Method I):
$$\mathbb{E}[X^2] = \sum_{r=0}^\infty r^2 P(\alpha, \beta, 1, m, r) =
\frac{1}{{}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]}
\left({}_2\Psi_2[m \mid (1,1), (1,1); (-1,1), (\beta,\alpha)]
+ {}_1\Psi_1[m \mid (2,1); (\beta,\alpha)]
- {}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]\right).$$ -/
theorem wrightPoisson_secondMoment_method1 {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    ∫ r, (r : ℝ) ^ 2 ∂(wrightPoissonPMF hα hβ hm).toMeasure =
      (Real.genWright 2 2 ![1, 1] ![1, 1] ![(-1 : ℝ), β] ![1, α] m +
        Real.genWright 1 1 ![2] ![1] ![β] ![α] m -
        wrightDenom α β m) / wrightDenom α β m := by
  have hint : Integrable (fun r : ℕ ↦ (r : ℝ) ^ 2) (wrightPoissonPMF hα hβ hm).toMeasure := by
    rw [integrable_wrightPoissonPMF_iff]
    refine (summable_sq_mul_wrightPoissonProb hα hβ hm).congr fun r ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  rw [integral_wrightPoissonPMF_eq_tsum hα hβ hm hint]
  simpa [mul_comm] using (hasSum_sq_mul_wrightPoissonProb hα hβ hm).tsum_eq

/-- Equation (2.5) (Second Moment, Method II, Prabhakar form):
$$\mathbb{E}[X^2] = \frac{1}{\alpha^2\, {}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]}
\bigl(E_{\alpha, \beta - 2}^1(m) + (3 - 2\beta) E_{\alpha, \beta - 1}^1(m) +
(1 - \beta)^2 E_{\alpha, \beta}^1(m)\bigr).$$ -/
theorem wrightPoisson_secondMoment_method2_prabhakar {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hm : 0 < m) :
    ∫ r, (r : ℝ) ^ 2 ∂(wrightPoissonPMF hα hβ hm).toMeasure =
      (Real.prabhakar α (β - 2) 1 m + (3 - 2 * β) * Real.prabhakar α (β - 1) 1 m +
        (1 - β) ^ 2 * Real.prabhakar α β 1 m) / (α ^ 2 * wrightDenom α β m) := by
  have hint : Integrable (fun r : ℕ ↦ (r : ℝ) ^ 2) (wrightPoissonPMF hα hβ hm).toMeasure := by
    rw [integrable_wrightPoissonPMF_iff]
    refine (summable_sq_mul_wrightPoissonProb hα hβ hm).congr fun r ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  rw [integral_wrightPoissonPMF_eq_tsum hα hβ hm hint]
  have hs1 : HasSum (fun r : ℕ ↦ m ^ r / Real.Gamma (α * r + (β - 2)))
      (Real.prabhakar α (β - 2) 1 m) := by
    rw [Real.prabhakar_one_gamma]; exact Real.hasSum_mittagLeffler hα (β - 2) m
  have hs2 : HasSum (fun r : ℕ ↦ (3 - 2 * β) * (m ^ r / Real.Gamma (α * r + (β - 1))))
      ((3 - 2 * β) * Real.prabhakar α (β - 1) 1 m) := by
    rw [Real.prabhakar_one_gamma]; exact (Real.hasSum_mittagLeffler hα (β - 1) m).mul_left _
  have hs3 : HasSum (fun r : ℕ ↦ (1 - β) ^ 2 * (m ^ r / Real.Gamma (α * r + β)))
      ((1 - β) ^ 2 * Real.prabhakar α β 1 m) := by
    rw [Real.prabhakar_one_gamma]; exact (Real.hasSum_mittagLeffler hα β m).mul_left _
  have hsum := ((hs1.add hs2).add hs3).div_const (α ^ 2 * wrightDenom α β m)
  rw [← hsum.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  have hrec2 : (α * (r : ℝ) + β - 1) * (α * (r : ℝ) + β - 2) / Real.Gamma (α * (r : ℝ) + β) =
      1 / Real.Gamma (α * (r : ℝ) + (β - 2)) := by
    have h := self_mul_sub_one_div_Gamma_add_one (α * (r : ℝ) + β - 1)
    rw [show α * (r : ℝ) + β - 1 + 1 = α * (r : ℝ) + β by ring,
      show α * (r : ℝ) + β - 1 - 1 = α * (r : ℝ) + β - 2 by ring] at h
    rwa [show α * (r : ℝ) + (β - 2) = α * (r : ℝ) + β - 2 by ring]
  have hrec1 : (α * (r : ℝ) + β - 1) / Real.Gamma (α * (r : ℝ) + β) =
      1 / Real.Gamma (α * (r : ℝ) + (β - 1)) := by
    have h := self_div_Gamma_add_one (α * (r : ℝ) + β - 1)
    rw [show α * (r : ℝ) + β - 1 + 1 = α * (r : ℝ) + β by ring] at h
    rwa [show α * (r : ℝ) + (β - 1) = α * (r : ℝ) + β - 1 by ring]
  calc wrightPoissonProb α β m r * (r : ℝ) ^ 2
      = m ^ r * ((α * (r : ℝ) + β - 1) * (α * (r : ℝ) + β - 2) / Real.Gamma (α * r + β) +
          (3 - 2 * β) * ((α * (r : ℝ) + β - 1) / Real.Gamma (α * r + β)) +
          (1 - β) ^ 2 / Real.Gamma (α * r + β)) / (α ^ 2 * wrightDenom α β m) := by
          unfold wrightPoissonProb; field_simp [hα.ne']; ring
    _ = m ^ r * (1 / Real.Gamma (α * r + (β - 2)) +
          (3 - 2 * β) * (1 / Real.Gamma (α * r + (β - 1))) +
          (1 - β) ^ 2 / Real.Gamma (α * r + β)) / (α ^ 2 * wrightDenom α β m) := by
          rw [hrec2, hrec1]
    _ = (m ^ r / Real.Gamma (α * r + (β - 2)) +
          (3 - 2 * β) * (m ^ r / Real.Gamma (α * r + (β - 1))) +
          (1 - β) ^ 2 * (m ^ r / Real.Gamma (α * r + β))) / (α ^ 2 * wrightDenom α β m) := by ring

/-- Equation (2.6) (Second Moment, Method II, generalized Wright form):
$$\mathbb{E}[X^2] = \frac{1}{\alpha^2\, {}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]}
\left({}_1\Psi_1[m \mid (1,1); (\beta - 2,\alpha)]
+ (3 - 2\beta)\, {}_1\Psi_1[m \mid (1,1); (\beta - 1,\alpha)]
+ (1 - \beta)^2\, {}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]\right).$$ -/
theorem wrightPoisson_secondMoment_method2_wright {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hm : 0 < m) :
    ∫ r, (r : ℝ) ^ 2 ∂(wrightPoissonPMF hα hβ hm).toMeasure =
      (Real.genWright 1 1 ![1] ![1] ![β - 2] ![α] m +
        (3 - 2 * β) * Real.genWright 1 1 ![1] ![1] ![β - 1] ![α] m +
        (1 - β) ^ 2 * wrightDenom α β m) / (α ^ 2 * wrightDenom α β m) := by
  rw [wrightPoisson_secondMoment_method2_prabhakar hα hβ hm,
    ← wrightDenom_eq_prabhakar α (β - 2) m, ← wrightDenom_eq_prabhakar α (β - 1) m,
    ← wrightDenom_eq_prabhakar α β m]
  rfl

/-- Specialization of the second moment to $\alpha = \beta = 1$: $\mathbb{E}[X^2] = m^2 + m$. -/
theorem wrightPoisson_secondMoment_one_one {m : ℝ} (hm : 0 < m) :
    ∫ r, (r : ℝ) ^ 2 ∂(wrightPoissonPMF zero_lt_one zero_lt_one hm).toMeasure = m ^ 2 + m := by
  rw [wrightPoisson_secondMoment_method2_prabhakar zero_lt_one zero_lt_one hm]
  have hden : wrightDenom 1 1 m = Real.exp m := by
    rw [wrightDenom_eq_mittagLeffler, Real.mittagLeffler_one_one]
  have hp0 : Real.prabhakar 1 0 1 m = m * Real.exp m := by
    rw [Real.prabhakar_one_gamma]
    have hshift := Real.mul_mittagLeffler_add_left zero_lt_one 0 m
    rw [add_zero, Real.mittagLeffler_one_one, Real.Gamma_zero, inv_zero, sub_zero] at hshift
    exact hshift.symm
  have hpm1 : Real.prabhakar 1 (-1) 1 m = m ^ 2 * Real.exp m := by
    rw [Real.prabhakar_one_gamma]
    have hshift := Real.mul_mittagLeffler_add_left zero_lt_one (-1) m
    have hGm1 : Real.Gamma (-1 : ℝ) = 0 := by simpa using Real.Gamma_neg_nat_eq_zero 1
    rw [add_neg_cancel, ← Real.prabhakar_one_gamma, hp0, hGm1, inv_zero, sub_zero] at hshift
    calc Real.mittagLeffler 1 (-1) m = m * (m * Real.exp m) := hshift.symm
      _ = m ^ 2 * Real.exp m := by ring
  have hexp : Real.exp m ≠ 0 := Real.exp_ne_zero m
  rw [show (1 : ℝ) - 2 = -1 by ring, sub_self, zero_pow two_ne_zero, zero_mul, add_zero,
    one_pow, one_mul, hden, hpm1, hp0]
  field_simp [hexp]
  ring

/-- True variance $\mathrm{Var}(X) = \mathbb{E}[X^2] - \mathbb{E}[X]^2 = m$ when
$\alpha = \beta = 1$. -/
theorem wrightPoisson_variance_one_one {m : ℝ} (hm : 0 < m) :
    ProbabilityTheory.variance (fun r : ℕ ↦ (r : ℝ))
      (wrightPoissonPMF zero_lt_one zero_lt_one hm).toMeasure = m := by
  have hmem : MemLp (fun r : ℕ ↦ (r : ℝ)) 2
      (wrightPoissonPMF zero_lt_one zero_lt_one hm).toMeasure := by
    rw [memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))]
    rw [integrable_wrightPoissonPMF_iff]
    refine (summable_sq_mul_wrightPoissonProb zero_lt_one zero_lt_one hm).congr fun r ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm]
  rw [ProbabilityTheory.variance_eq_sub hmem]
  dsimp only [Pi.pow_apply]
  rw [wrightPoisson_secondMoment_one_one hm, wrightPoisson_mean_one_one hm]
  ring

/-! ### 4. Recurrence Relation (Equations (2.7)–(2.9)) -/

/-- Equation (2.9) (Recurrence Relation): for all $\alpha, \beta > 0$, $m \ge 0$, and
$r \in \mathbb{N}$,
$$P(\alpha, \beta, 1, m, r + 1) = \frac{m\,\Gamma(\alpha r + \beta)}{\Gamma(\alpha(r + 1) + \beta)}
P(\alpha, \beta, 1, m, r).$$ -/
theorem wrightPoissonProb_succ {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 ≤ m) (r : ℕ) :
    wrightPoissonProb α β m (r + 1) =
      (m * Real.Gamma (α * r + β) / Real.Gamma (α * ((r + 1 : ℕ) : ℝ) + β)) *
        wrightPoissonProb α β m r := by
  have hden : wrightDenom α β m ≠ 0 := (wrightDenom_pos hα hβ hm).ne'
  have hG1 : Real.Gamma (α * (r : ℝ) + β) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Real.Gamma (α * ((r + 1 : ℕ) : ℝ) + β) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  unfold wrightPoissonProb
  rw [pow_succ']
  field_simp [hden, hG1, hG2]

/-- Specialization of the recurrence relation (2.9) to $\alpha = \beta = 1$:
$P(1, 1, 1, m, r + 1) = \frac{m}{r + 1} P(1, 1, 1, m, r)$. -/
theorem wrightPoissonProb_succ_one_one (m : ℝ) (r : ℕ) :
    wrightPoissonProb 1 1 m (r + 1) = (m / ((r + 1 : ℕ) : ℝ)) * wrightPoissonProb 1 1 m r := by
  have hG1 : Real.Gamma (1 * (r : ℝ) + 1) = (r.factorial : ℝ) := by
    rw [one_mul]; exact Real.Gamma_nat_eq_factorial r
  have hG2 : Real.Gamma (1 * ((r + 1 : ℕ) : ℝ) + 1) = ((r + 1).factorial : ℝ) := by
    rw [one_mul]; exact Real.Gamma_nat_eq_factorial (r + 1)
  have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  unfold wrightPoissonProb
  rw [pow_succ', hG1, hG2, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hfac, hr1]

/-! ### 5. Moment Generating Function (Equations (2.10)–(2.11)) -/

private lemma hasSum_exp_mul_wrightPoissonProb {α : ℝ} (hα : 0 < α) (β m t : ℝ) :
    HasSum (fun r : ℕ ↦ wrightPoissonProb α β m r * Real.exp (t * (r : ℝ)))
      (Real.mittagLeffler α β (Real.exp t * m) / wrightDenom α β m) := by
  have hml := (Real.hasSum_mittagLeffler hα β (Real.exp t * m)).div_const (wrightDenom α β m)
  refine hml.congr_fun fun r ↦ ?_
  have hexp : Real.exp (t * (r : ℝ)) = (Real.exp t) ^ r := by
    rw [mul_comm, Real.exp_nat_mul]
  unfold wrightPoissonProb
  rw [hexp, mul_pow]
  ring

/-- Equation (2.11) (Moment Generating Function, Prabhakar denominator form):
$$M_X(t) = \mathbb{E}[e^{tX}] = \frac{E_{\alpha, \beta}(e^t m)}{E_{\alpha, \beta}^1(m)}.$$ -/
theorem wrightPoisson_mgf_mittagLeffler {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m)
    (t : ℝ) :
    ProbabilityTheory.mgf (fun r : ℕ ↦ (r : ℝ)) (wrightPoissonPMF hα hβ hm).toMeasure t =
      Real.mittagLeffler α β (Real.exp t * m) / Real.prabhakar α β 1 m := by
  have hint : Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ)))
      (wrightPoissonPMF hα hβ hm).toMeasure := by
    rw [integrable_wrightPoissonPMF_iff]
    refine (hasSum_exp_mul_wrightPoissonProb hα β m t).summable.congr fun r ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [ProbabilityTheory.mgf, integral_wrightPoissonPMF_eq_tsum hα hβ hm hint,
    (hasSum_exp_mul_wrightPoissonProb hα β m t).tsum_eq, wrightDenom_eq_prabhakar]

/-- Equation (2.11) (Moment Generating Function, generalized Wright denominator form):
$$M_X(t) = \frac{E_{\alpha, \beta}(e^t m)}{{}_1\Psi_1[m \mid (1,1); (\beta,\alpha)]}.$$ -/
theorem wrightPoisson_mgf_wright {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) (t : ℝ) :
    ProbabilityTheory.mgf (fun r : ℕ ↦ (r : ℝ)) (wrightPoissonPMF hα hβ hm).toMeasure t =
      Real.mittagLeffler α β (Real.exp t * m) / wrightDenom α β m := by
  rw [wrightPoisson_mgf_mittagLeffler hα hβ hm t, wrightDenom_eq_prabhakar]

/-- Specialization of the moment generating function (2.11) to $\alpha = \beta = 1$:
$M_X(t) = \exp(m(e^t - 1))$. -/
theorem wrightPoisson_mgf_one_one {m : ℝ} (hm : 0 < m) (t : ℝ) :
    ProbabilityTheory.mgf (fun r : ℕ ↦ (r : ℝ))
      (wrightPoissonPMF zero_lt_one zero_lt_one hm).toMeasure t =
      Real.exp (m * (Real.exp t - 1)) := by
  rw [wrightPoisson_mgf_mittagLeffler zero_lt_one zero_lt_one hm t,
    Real.mittagLeffler_one_one, Real.prabhakar_one_gamma, Real.mittagLeffler_one_one,
    ← Real.exp_sub]
  congr 1
  ring

end Papers.arxiv_2410_15914
