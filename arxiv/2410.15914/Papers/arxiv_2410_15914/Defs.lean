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

public import PaperLib.Analysis.FoxWright.GeneralizedWright
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Wright-Type Poisson Distribution: Definitions and Normalization

Formalizes Section 1 and the Probability Density Function result of Section 2 of
Dharmendra Kumar Singh, *On Poisson Distribution* (`arXiv:2410.15914`).

## Main declarations

- `Papers.arxiv_2410_15914.wrightDenom`: the normalizing generalized Wright series
  ${}_1\Psi_1[m \mid (1, 1); (\beta, \alpha)]$.
- `Papers.arxiv_2410_15914.wrightPoissonProb`: the Wright-type Poisson probability mass
  $P(\alpha, \beta, 1, m, r)$ from equations (1.9)–(1.10).
- `Papers.arxiv_2410_15914.hasSum_wrightPoissonProb`: proof that
  $\sum_{r=0}^\infty P(\alpha, \beta, 1, m, r) = 1$ for $\alpha, \beta, m > 0$.
- `Papers.arxiv_2410_15914.wrightPoissonPMF`: canonical `PMF ℕ` for the Wright-type Poisson
  distribution.
- `Papers.arxiv_2410_15914.wrightPoissonPMF_one_one_toMeasure`: identification of the
  $\alpha = \beta = 1$ specialization with `ProbabilityTheory.poissonMeasure`.
- `Papers.arxiv_2410_15914.pochhammer_eq_gamma_div`: the Pochhammer-Gamma ratio identity (1.6).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2410_15914

/-! ### 1. Pochhammer-Gamma Identity and Normalizing Denominator -/

/-- Equation (1.6): for any $\gamma \in \mathbb{R}$ with $\gamma + k \ne 0$ for all
$k \in \mathbb{N}$, the rising Pochhammer symbol $(\gamma)_n$ satisfies
$(\gamma)_n = \Gamma(\gamma + n) / \Gamma(\gamma)$. -/
theorem pochhammer_eq_gamma_div (γ : ℝ) (n : ℕ) (hγ : ∀ k : ℕ, γ + (k : ℝ) ≠ 0) :
    (ascPochhammer ℝ n).eval γ = Real.Gamma (γ + n) / Real.Gamma γ := by
  have hG0 : Real.Gamma γ ≠ 0 :=
    Real.Gamma_ne_zero fun m hm ↦ hγ m (by linarith)
  induction n with
  | zero => simp [div_self hG0]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih,
      show γ + ((n + 1 : ℕ) : ℝ) = (γ + (n : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one (hγ n)]
    field_simp [hG0]

/-- The normalizing generalized Wright hypergeometric series
${}_1\Psi_1[m \mid (1, 1); (\beta, \alpha)]$ appearing in equation (1.9). -/
noncomputable def wrightDenom (α β m : ℝ) : ℝ :=
  Real.genWright 1 1 ![1] ![1] ![β] ![α] m

/-- Equivalence of the normalizing denominator with the Prabhakar function $E_{\alpha, \beta}^1(m)$
(comparing equations (1.9) and (1.10)). -/
theorem wrightDenom_eq_prabhakar (α β m : ℝ) :
    wrightDenom α β m = Real.prabhakar α β 1 m := by
  have h1 : ∀ k : ℕ, (1 : ℝ) + (k : ℝ) ≠ 0 := fun k ↦ by positivity
  simpa [wrightDenom] using Real.genWright_one_one_eq_mul_prabhakar α β h1 m

/-- Equivalence of the normalizing denominator with the two-parameter Mittag-Leffler function
$E_{\alpha, \beta}(m)$. -/
theorem wrightDenom_eq_mittagLeffler (α β m : ℝ) :
    wrightDenom α β m = Real.mittagLeffler α β m := by
  rw [wrightDenom_eq_prabhakar, Real.prabhakar_one_gamma]

/-- Strict positivity of the normalizing denominator for $\alpha, \beta > 0$ and $m \ge 0$. -/
theorem wrightDenom_pos {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 ≤ m) :
    0 < wrightDenom α β m := by
  rw [wrightDenom_eq_prabhakar]
  exact Real.prabhakar_pos hα hβ zero_lt_one hm

/-! ### 2. Wright-Type Poisson Probability Mass Function -/

/-- Equation (1.9): the Wright-type Poisson probability mass $P(\alpha, \beta, 1, m, r)$ for
$r \in \mathbb{N}$. -/
noncomputable def wrightPoissonProb (α β m : ℝ) (r : ℕ) : ℝ :=
  m ^ r / (wrightDenom α β m * Real.Gamma (α * r + β))

/-- Equation (1.10): Prabhakar-function representation of the Wright-type Poisson probability
mass. -/
theorem wrightPoissonProb_eq_prabhakar (α β m : ℝ) (r : ℕ) :
    wrightPoissonProb α β m r = m ^ r / (Real.prabhakar α β 1 m * Real.Gamma (α * r + β)) := by
  rw [wrightPoissonProb, wrightDenom_eq_prabhakar]

/-- Nonnegativity of $P(\alpha, \beta, 1, m, r)$ for $\alpha, \beta > 0$ and $m \ge 0$. -/
theorem wrightPoissonProb_nonneg {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 ≤ m) (r : ℕ) :
    0 ≤ wrightPoissonProb α β m r := by
  unfold wrightPoissonProb
  have hden := wrightDenom_pos hα hβ hm
  have hG : 0 < Real.Gamma (α * r + β) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Strict positivity of $P(\alpha, \beta, 1, m, r)$ for $\alpha, \beta, m > 0$. -/
theorem wrightPoissonProb_pos {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) (r : ℕ) :
    0 < wrightPoissonProb α β m r := by
  unfold wrightPoissonProb
  have hden := wrightDenom_pos hα hβ hm.le
  have hG : 0 < Real.Gamma (α * r + β) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Section 2 (Probability Density Function): for $\alpha, \beta, m > 0$, the Wright-type Poisson
probabilities sum to $1$. -/
theorem hasSum_wrightPoissonProb {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    HasSum (wrightPoissonProb α β m) 1 := by
  have hden_pos := wrightDenom_pos hα hβ hm.le
  have hml : HasSum (fun r : ℕ ↦ m ^ r / Real.Gamma (α * r + β)) (wrightDenom α β m) := by
    rw [wrightDenom_eq_mittagLeffler]
    exact Real.hasSum_mittagLeffler hα β m
  have hdiv : HasSum (fun r : ℕ ↦ (m ^ r / Real.Gamma (α * r + β)) / wrightDenom α β m)
      (wrightDenom α β m / wrightDenom α β m) := hml.div_const (wrightDenom α β m)
  rw [div_self hden_pos.ne'] at hdiv
  refine hdiv.congr_fun fun r ↦ ?_
  unfold wrightPoissonProb
  ring

/-- Canonical `PMF ℕ` representing the Wright-type Poisson distribution with parameters
$\alpha, \beta, m > 0$. -/
noncomputable def wrightPoissonPMF {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) :
    PMF ℕ :=
  ⟨fun r ↦ ENNReal.ofReal (wrightPoissonProb α β m r), by
    have htsum : ∑' r : ℕ, ENNReal.ofReal (wrightPoissonProb α β m r) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun r ↦ wrightPoissonProb_nonneg hα hβ hm.le r)
        (hasSum_wrightPoissonProb hα hβ hm).summable,
        (hasSum_wrightPoissonProb hα hβ hm).tsum_eq, ENNReal.ofReal_one]
    exact htsum ▸ CompleteLattice.summable.hasSum⟩

@[simp]
theorem wrightPoissonPMF_apply {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m) (r : ℕ) :
    (wrightPoissonPMF hα hβ hm r).toReal = wrightPoissonProb α β m r :=
  ENNReal.toReal_ofReal (wrightPoissonProb_nonneg hα hβ hm.le r)

/-! ### 3. Reduction to Classical Poisson Distribution ($\alpha = \beta = 1$) -/

/-- When $\alpha = \beta = 1$, $P(1, 1, 1, m, r)$ reduces to the classical Poisson probability mass
$m^r e^{-m} / r!$ of equation (1.7). -/
theorem wrightPoissonProb_one_one (m : ℝ) (r : ℕ) :
    wrightPoissonProb 1 1 m r = m ^ r * Real.exp (-m) / (r.factorial : ℝ) := by
  have hden : wrightDenom 1 1 m = Real.exp m := by
    rw [wrightDenom_eq_mittagLeffler, Real.mittagLeffler_one_one]
  have hG : Real.Gamma (1 * (r : ℝ) + 1) = (r.factorial : ℝ) := by
    rw [one_mul]; exact Real.Gamma_nat_eq_factorial r
  have hexp : Real.exp m ≠ 0 := Real.exp_ne_zero m
  rw [wrightPoissonProb, hden, hG, Real.exp_neg]
  field_simp [hexp]

/-- When $\alpha = \beta = 1$ and $m > 0$, the measure associated to `wrightPoissonPMF` equals
Mathlib's canonical `ProbabilityTheory.poissonMeasure`. -/
theorem wrightPoissonPMF_one_one_toMeasure {m : ℝ} (hm : 0 < m) :
    (wrightPoissonPMF zero_lt_one zero_lt_one hm).toMeasure =
      ProbabilityTheory.poissonMeasure ⟨m, hm.le⟩ := by
  let r₀ : ℝ≥0 := ⟨m, hm.le⟩
  change (wrightPoissonPMF zero_lt_one zero_lt_one hm).toMeasure =
    ProbabilityTheory.poissonMeasure r₀
  rw [PMF.toMeasure_eq_iff_eq_toPMF]
  ext r
  rw [Measure.toPMF_apply, ProbabilityTheory.poissonMeasure_singleton]
  change ENNReal.ofReal (wrightPoissonProb 1 1 m r) =
    ENNReal.ofReal (Real.exp (-↑r₀) * ↑r₀ ^ r / ↑r !)
  rw [wrightPoissonProb_one_one]
  congr 1
  change m ^ r * Real.exp (-m) / ↑r ! = Real.exp (-m) * m ^ r / ↑r !
  ring

/-- Joint non-vacuity witness on a genuinely non-classical parameter triple
$(\alpha, \beta, m) = (1/2, 3/2, 1)$ with $\alpha \ne 1$ and $\beta \ne 1$: the Wright-type
Poisson PMF is strictly positive at every $r \in \mathbb{N}$ and sums to $1$. -/
theorem wrightPoisson_nondegenerate_example :
    ∃ (α β m : ℝ) (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m),
      α ≠ 1 ∧ β ≠ 1 ∧
      (∀ r : ℕ, 0 < (wrightPoissonPMF hα hβ hm r).toReal) ∧
      HasSum (wrightPoissonProb α β m) 1 := by
  refine ⟨1 / 2, 3 / 2, 1, by norm_num, by norm_num, zero_lt_one,
    by norm_num, by norm_num, fun r ↦ ?_,
    hasSum_wrightPoissonProb (by norm_num) (by norm_num) zero_lt_one⟩
  rw [wrightPoissonPMF_apply]
  exact wrightPoissonProb_pos (by norm_num) (by norm_num) zero_lt_one r

end Papers.arxiv_2410_15914
