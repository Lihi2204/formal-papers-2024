module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yehonatan Fridman,
   "A Random-Player Game and Derangement Numbers", arXiv:2402.10246v4,
   https://arxiv.org/abs/2402.10246v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Cycles
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2402_10246.Game

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.Derangements.Exponential

/-!
# Generating Function Solution and Derangement Law for the Alternating Pile Game

This file solves the winning-probability recurrence of the alternating random-player pile game
analytically via ordinary generating functions on the open unit interval $|x| < 1$, establishing the
closed-form alternating-sum and derangement-number formulas for $R_n$ and $D_n$, the equivalence
with the fixed-point-free event under the uniform probability measure on symmetric groups, and the
asymptotic winning probabilities as $n \to \infty$.

Starting from the ordinary generating function $\mathcal{R}(x) = \sum_{n=0}^{\infty} R_n x^n$
(`randomWinGenFun`), we prove convergence and termwise differentiability for $|x| < 1$, translate
the polynomial-coefficient recurrence $n R_n = R_{n-2} + (n - 1) R_{n-1}$ into the first-order
linear differential equation $(x - 1) \mathcal{R}'(x) = -1 - x \mathcal{R}(x)$, and apply the
integrating factor $e^x (x - 1)$ on $(-1, 1)$ together with the initial value $\mathcal{R}(0) = 0$
to obtain
$$\mathcal{R}(x) = \frac{e^{-x} - 1}{x - 1} = \mathcal{F}(x) \mathcal{G}(x), \qquad
  \mathcal{F}(x) = \frac{1}{x - 1}, \quad \mathcal{G}(x) = e^{-x} - 1.$$
Expanding $\mathcal{F}(x)$ and $\mathcal{G}(x)$ into absolutely convergent power series and taking
their Cauchy product yields the power-series representation
$$\mathcal{R}(x) = \sum_{k=0}^{\infty} \left(1 - \sum_{l=0}^{k} \frac{(-1)^l}{l!}\right) x^k
  \qquad (|x| < 1).$$
By uniqueness of bounded convergent power-series coefficients on $|x| < 1$, we deduce
$$R_n = 1 - \sum_{k=0}^{n} \frac{(-1)^k}{k!}, \qquad
  D_n = \sum_{k=0}^{n} \frac{(-1)^k}{k!} = \frac{d_n}{n!},$$
identify $D_n$ with the probability of selecting a derangement uniformly at random from
$\mathrm{Perm}(\alpha)$ ($|\alpha| = n$), prove $\lim_{n \to \infty} D_n = e^{-1}$ and
$\lim_{n \to \infty} R_n = 1 - e^{-1}$, and record divergence of $\sum_{n=0}^{\infty} R_n$ at the
boundary $x = 1$.

## Main declarations

* `Papers.arxiv_2402_10246.randomWinGenFun`, `Papers.arxiv_2402_10246.invSubOneGenFun`,
  `Papers.arxiv_2402_10246.expNegSubOneGenFun`: the generating functions $\mathcal{R}(x)$,
  $\mathcal{F}(x) = 1 / (x - 1)$, and $\mathcal{G}(x) = e^{-x} - 1$.
* `Papers.arxiv_2402_10246.summable_randomWinProb_mul_pow`,
  `Papers.arxiv_2402_10246.summable_mul_randomWinProb_mul_pow_pred`,
  `Papers.arxiv_2402_10246.summable_mul_randomWinProb_mul_pow`: summability of $\sum R_n x^n$,
  $\sum (n + 1) R_{n+1} x^n$, and $\sum n R_n x^n$ on $|x| < 1$.
* `Papers.arxiv_2402_10246.hasDerivAt_randomWinGenFun`,
  `Papers.arxiv_2402_10246.deriv_randomWinGenFun`,
  `Papers.arxiv_2402_10246.deriv_randomWinGenFun_eq_tsum_sub_one`,
  `Papers.arxiv_2402_10246.mul_deriv_randomWinGenFun`: termwise differentiation of $\mathcal{R}(x)$
  on $|x| < 1$.
* `Papers.arxiv_2402_10246.tsum_add_two_mul_randomWinProb`,
  `Papers.arxiv_2402_10246.tsum_mul_randomWinProb_sub_linear`,
  `Papers.arxiv_2402_10246.mul_deriv_randomWinGenFun_sub`,
  `Papers.arxiv_2402_10246.deriv_randomWinGenFun_sub_one`,
  `Papers.arxiv_2402_10246.sub_one_mul_deriv_randomWinGenFun`,
  `Papers.arxiv_2402_10246.deriv_randomWinGenFun_add_div`: recurrence-to-ODE derivation on
  $|x| < 1$.
* `Papers.arxiv_2402_10246.exp_mul_sub_one_deriv_randomWinGenFun_add`,
  `Papers.arxiv_2402_10246.hasDerivAt_exp_mul_sub_one_mul_randomWinGenFun`,
  `Papers.arxiv_2402_10246.exp_mul_sub_one_mul_randomWinGenFun_eq`,
  `Papers.arxiv_2402_10246.randomWinGenFun_eq_div`,
  `Papers.arxiv_2402_10246.randomWinGenFun_eq_mul`: integrating-factor solution
  $\mathcal{R}(x) = (e^{-x} - 1) / (x - 1)$ and factorization
  $\mathcal{R}(x) = \mathcal{F}(x)\mathcal{G}(x)$ on $|x| < 1$.
* `Papers.arxiv_2402_10246.invSubOneGenFun_eq_neg_tsum`,
  `Papers.arxiv_2402_10246.expNegSubOneGenFun_eq_tsum_sub_one`,
  `Papers.arxiv_2402_10246.randomWinGenFun_eq_cauchy_tsum`: power-series expansions of
  $\mathcal{F}(x)$, $\mathcal{G}(x)$, and their Cauchy product on $|x| < 1$.
* `Papers.arxiv_2402_10246.randomWinProb_eq_one_sub_altSum`,
  `Papers.arxiv_2402_10246.deterministicWinProb_eq_altSum`,
  `Papers.arxiv_2402_10246.deterministicWinProb_eq_numDerangements_div_factorial`,
  `Papers.arxiv_2402_10246.randomWinProb_eq_one_sub_numDerangements_div_factorial`: closed-form
  alternating-sum and derangement-number formulas for $R_n$ and $D_n$.
* `Papers.arxiv_2402_10246.deterministicWinProb_card_eq_uniformMeasure_derangements`,
  `Papers.arxiv_2402_10246.deterministicWinProb_eq_uniformMeasure_derangements_fin`,
  `Papers.arxiv_2402_10246.tendsto_deterministicWinProb_atTop`,
  `Papers.arxiv_2402_10246.tendsto_randomWinProb_atTop`,
  `Papers.arxiv_2402_10246.not_summable_randomWinProb`: uniform random permutation interpretation,
  asymptotic limits $e^{-1}$ and $1 - e^{-1}$, and divergence at $x = 1$.

## Source correspondence

* `main.tex` (`arXiv:2402.10246v4`), Equation `\label{eq3}`:
  `randomWinGenFun`, `randomWinGenFun_def`, `randomWinGenFun_zero`,
  `summable_randomWinProb_mul_pow`, `summable_mul_randomWinProb_mul_pow_pred`,
  `summable_mul_randomWinProb_mul_pow`, `hasDerivAt_randomWinGenFun`, `deriv_randomWinGenFun`,
  `deriv_randomWinGenFun_eq_tsum_sub_one`, `mul_deriv_randomWinGenFun`.
* `main.tex` (`arXiv:2402.10246v4`), Equation `\label{eq4}`:
  `tsum_add_two_mul_randomWinProb`, `tsum_mul_randomWinProb_sub_linear`.
* `main.tex` (`arXiv:2402.10246v4`), Equation `\label{eq5}`:
  `mul_deriv_randomWinGenFun_sub`, `deriv_randomWinGenFun_sub_one`,
  `sub_one_mul_deriv_randomWinGenFun`, `deriv_randomWinGenFun_add_div`.
* `main.tex` (`arXiv:2402.10246v4`), Equations `\label{eq6}` and
  `\label{eq7}`: `invSubOneGenFun`, `invSubOneGenFun_def`, `invSubOneGenFun_zero`,
  `expNegSubOneGenFun`, `expNegSubOneGenFun_def`, `expNegSubOneGenFun_zero`,
  `exp_mul_sub_one_deriv_randomWinGenFun_add`,
  `hasDerivAt_exp_mul_sub_one_mul_randomWinGenFun`,
  `exp_mul_sub_one_mul_randomWinGenFun_eq`, `randomWinGenFun_eq_div`, `randomWinGenFun_eq_mul`.
* `main.tex` (`arXiv:2402.10246v4`), Equations `\label{eq8}` and
  `\label{eq9}`: `invSubOneGenFun_eq_neg_tsum`, `expNegSubOneGenFun_eq_tsum_sub_one`,
  `randomWinGenFun_eq_cauchy_tsum`.
* `main.tex` (`arXiv:2402.10246v4`), Equation `\label{eq10}`,
  Section 2 derangement and limit results, and Section 3 conclusion:
  `randomWinProb_eq_one_sub_altSum`, `deterministicWinProb_eq_altSum`,
  `deterministicWinProb_eq_numDerangements_div_factorial`,
  `randomWinProb_eq_one_sub_numDerangements_div_factorial`,
  `deterministicWinProb_card_eq_uniformMeasure_derangements`,
  `deterministicWinProb_eq_uniformMeasure_derangements_fin`,
  `tendsto_deterministicWinProb_atTop`, `tendsto_randomWinProb_atTop`,
  `not_summable_randomWinProb`.
-/

public section

open ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2402_10246

/-! ### Generating functions and summability on the open unit interval -/

/-- Ordinary generating function $\mathcal{R}(x) = \sum_{n=0}^{\infty} R_n x^n$ of the random
player's winning probabilities $R_n$. -/
noncomputable def randomWinGenFun (x : ℝ) : ℝ :=
  ∑' n : ℕ, randomWinProb n * x ^ n

/-- Unfolding equation for `randomWinGenFun`. -/
theorem randomWinGenFun_def (x : ℝ) :
    randomWinGenFun x = ∑' n : ℕ, randomWinProb n * x ^ n := by rfl

/-- At $x = 0$, the generating function $\mathcal{R}(x)$ vanishes because $R_0 = 0$. -/
@[simp, grind =]
theorem randomWinGenFun_zero : randomWinGenFun 0 = 0 := by
  rw [randomWinGenFun_def]
  have hzero : ∀ n : ℕ, randomWinProb n * (0 : ℝ) ^ n = 0 := by
    rintro (_ | n)
    · simp
    · simp
  simp [hzero]

/-- Auxiliary rational generating function $\mathcal{F}(x) = 1 / (x - 1)$. -/
noncomputable def invSubOneGenFun (x : ℝ) : ℝ :=
  1 / (x - 1)

/-- Unfolding equation for `invSubOneGenFun`. -/
theorem invSubOneGenFun_def (x : ℝ) : invSubOneGenFun x = 1 / (x - 1) := by rfl

/-- At $x = 0$, $\mathcal{F}(0) = -1$. -/
@[simp, grind =]
theorem invSubOneGenFun_zero : invSubOneGenFun 0 = -1 := by
  rw [invSubOneGenFun_def]
  norm_num

/-- Auxiliary exponential generating function $\mathcal{G}(x) = e^{-x} - 1$. -/
noncomputable def expNegSubOneGenFun (x : ℝ) : ℝ :=
  Real.exp (-x) - 1

/-- Unfolding equation for `expNegSubOneGenFun`. -/
theorem expNegSubOneGenFun_def (x : ℝ) : expNegSubOneGenFun x = Real.exp (-x) - 1 := by rfl

/-- At $x = 0$, $\mathcal{G}(0) = 0$. -/
@[simp, grind =]
theorem expNegSubOneGenFun_zero : expNegSubOneGenFun 0 = 0 := by
  rw [expNegSubOneGenFun_def]
  simp

private lemma norm_randomWinProb_le_one (n : ℕ) : ‖randomWinProb n‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (randomWinProb_nonneg n)]
  exact randomWinProb_le_one n

private lemma summable_succ_mul_pow_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h2 : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_norm_lt_one hr
  refine (h1.add h2).congr fun n ↦ ?_
  push_cast
  ring

/-- For $|x| < 1$, the power series $\sum_{n=0}^{\infty} R_n x^n$ is summable. -/
theorem summable_randomWinProb_mul_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ randomWinProb n * x ^ n) := by
  have hgeom : Summable (fun n : ℕ ↦ |x| ^ n) :=
    summable_geometric_of_abs_lt_one (by rwa [abs_abs])
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) n) (norm_randomWinProb_le_one n)

/-- For $|x| < 1$, the derived power series $\sum_{n=0}^{\infty} (n + 1) R_{n+1} x^n$ is summable.
-/
theorem summable_mul_randomWinProb_mul_pow_pred {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * randomWinProb (n + 1) * x ^ n) := by
  have hdom : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |x| ^ n) :=
    summable_succ_mul_pow_of_lt_one (abs_nonneg x) hx
  refine Summable.of_norm_bounded hdom fun n ↦ ?_
  rw [norm_mul, norm_mul, Real.norm_natCast, norm_pow, Real.norm_eq_abs]
  calc
    ((n + 1 : ℕ) : ℝ) * ‖randomWinProb (n + 1)‖ * |x| ^ n
        ≤ ((n + 1 : ℕ) : ℝ) * 1 * |x| ^ n := by
          gcongr
          exact norm_randomWinProb_le_one (n + 1)
    _ = ((n + 1 : ℕ) : ℝ) * |x| ^ n := by ring

/-- For $|x| < 1$, the weighted power series $\sum_{n=0}^{\infty} n R_n x^n$ is summable. -/
theorem summable_mul_randomWinProb_mul_pow {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ (n : ℝ) * randomWinProb n * x ^ n) := by
  rw [← summable_nat_add_iff 1]
  have h := (summable_mul_randomWinProb_mul_pow_pred hx).mul_right x
  refine h.congr fun n ↦ ?_
  rw [pow_succ]
  ring

/-! ### Termwise differentiation of the generating function -/

/-- For $|x| < 1$, $\mathcal{R}(x)$ has derivative $\sum_{n=0}^{\infty} (n + 1) R_{n+1} x^n$ at $x$.
-/
theorem hasDerivAt_randomWinGenFun {x : ℝ} (hx : |x| < 1) :
    HasDerivAt randomWinGenFun
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * randomWinProb (n + 1) * x ^ n) x := by
  let r : ℝ := (|x| + 1) / 2
  have hx_nonneg : 0 ≤ |x| := abs_nonneg x
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    dsimp [r]
    linarith
  have hxr : |x| < r := by
    dsimp [r]
    linarith
  let g : ℕ → ℝ → ℝ := fun n z ↦ randomWinProb n * z ^ n
  let g' : ℕ → ℝ → ℝ := fun n z ↦ (n : ℝ) * randomWinProb n * z ^ (n - 1)
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * r ^ (n - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_succ_mul_pow_of_lt_one hr_pos.le hr_lt).congr fun n ↦ rfl
  have hg : ∀ n y, y ∈ Set.Ioo (-r) r → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    have hpow := (hasDerivAt_pow n y).const_mul (randomWinProb n)
    refine hpow.congr_deriv ?_
    dsimp [g']
    ring
  have hg' : ∀ n y, y ∈ Set.Ioo (-r) r → ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hyr : |y| ≤ r := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs]
    dsimp [g', u]
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, ← Real.norm_eq_abs]
    calc
      (n : ℝ) * ‖randomWinProb n‖ * |y| ^ (n - 1)
          ≤ (n : ℝ) * 1 * r ^ (n - 1) := by
            gcongr
            exact norm_randomWinProb_le_one n
      _ = (n : ℝ) * r ^ (n - 1) := by ring
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, hr_pos⟩
  have hx_mem : x ∈ Set.Ioo (-r) r := abs_lt.mp hxr
  have hg0 : Summable (fun n ↦ g n 0) :=
    summable_randomWinProb_mul_pow (by norm_num)
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg hg' h0_mem hg0 hx_mem
  have hfun : (fun z ↦ ∑' n, g n z) = randomWinGenFun := by
    ext z
    exact (randomWinGenFun_def z).symm
  rw [hfun] at hderiv
  have hsum_g' : Summable (fun n : ℕ ↦ g' n x) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_mul_randomWinProb_mul_pow_pred hx).congr fun n ↦ rfl
  have htsum : (∑' n : ℕ, g' n x) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * randomWinProb (n + 1) * x ^ n := by
    rw [hsum_g'.tsum_eq_zero_add]
    simp [g']
  rwa [htsum] at hderiv

/-- For $|x| < 1$, the derivative $\mathcal{R}'(x)$ equals
$\sum_{n=0}^{\infty} (n + 1) R_{n+1} x^n$. -/
theorem deriv_randomWinGenFun {x : ℝ} (hx : |x| < 1) :
    deriv randomWinGenFun x =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * randomWinProb (n + 1) * x ^ n :=
  (hasDerivAt_randomWinGenFun hx).deriv

/-- For $|x| < 1$, $\mathcal{R}'(x) = \sum_{n=0}^{\infty} n R_n x^{n-1}$ (where the $n = 0$ summand
vanishes). -/
theorem deriv_randomWinGenFun_eq_tsum_sub_one {x : ℝ} (hx : |x| < 1) :
    deriv randomWinGenFun x = ∑' n : ℕ, (n : ℝ) * randomWinProb n * x ^ (n - 1) := by
  have hsum : Summable (fun n : ℕ ↦ (n : ℝ) * randomWinProb n * x ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]
    exact (summable_mul_randomWinProb_mul_pow_pred hx).congr fun _ ↦ rfl
  rw [deriv_randomWinGenFun hx, hsum.tsum_eq_zero_add]
  simp

/-- For $|x| < 1$, $x \mathcal{R}'(x) = \sum_{n=0}^{\infty} n R_n x^n$ is the ordinary generating
function of $(n R_n)_{n \ge 0}$. -/
theorem mul_deriv_randomWinGenFun {x : ℝ} (hx : |x| < 1) :
    x * deriv randomWinGenFun x = ∑' n : ℕ, (n : ℝ) * randomWinProb n * x ^ n := by
  rw [deriv_randomWinGenFun hx, ← tsum_mul_left,
    (summable_mul_randomWinProb_mul_pow hx).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [pow_succ]
  ring

/-! ### Translating the recurrence into a first-order linear differential equation -/

/-- Summing the polynomial recurrence $(n + 2) R_{n+2} = R_n + (n + 1) R_{n+1}$ against $x^{n+2}$
for $|x| < 1$. -/
theorem tsum_add_two_mul_randomWinProb {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * randomWinProb (n + 2) * x ^ (n + 2)) =
      (∑' n : ℕ, randomWinProb n * x ^ (n + 2)) +
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * randomWinProb (n + 1) * x ^ (n + 2) := by
  have h1 : Summable (fun n : ℕ ↦ randomWinProb n * x ^ (n + 2)) := by
    refine ((summable_randomWinProb_mul_pow hx).mul_right (x ^ 2)).congr fun n ↦ ?_
    rw [pow_add]
    ring
  have h2 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * randomWinProb (n + 1) * x ^ (n + 2)) := by
    refine ((summable_mul_randomWinProb_mul_pow_pred hx).mul_right (x ^ 2)).congr fun n ↦ ?_
    rw [pow_add]
    ring
  rw [← h1.tsum_add h2]
  refine tsum_congr fun n ↦ ?_
  have hrec := natCast_mul_randomWinProb_eq (n := n + 2) (by omega)
  have hsub1 : n + 2 - 2 = n := by omega
  have hsub2 : n + 2 - 1 = n + 1 := by omega
  have hcast : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hsub1, hsub2, hcast] at hrec
  rw [hrec, add_mul]

/-- Series identity $\sum_{n=0}^{\infty} n R_n x^n - R_1 x = x^2 \sum_{n=0}^{\infty} R_n x^n +
x \sum_{n=0}^{\infty} n R_n x^n$ for $|x| < 1$. -/
theorem tsum_mul_randomWinProb_sub_linear {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, (n : ℝ) * randomWinProb n * x ^ n) - randomWinProb 1 * x =
      x ^ 2 * (∑' n : ℕ, randomWinProb n * x ^ n) +
        x * ∑' n : ℕ, (n : ℝ) * randomWinProb n * x ^ n := by
  have hsum := summable_mul_randomWinProb_mul_pow hx
  have hsum1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * randomWinProb (n + 1) * x ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hlhs : (∑' n : ℕ, (n : ℝ) * randomWinProb n * x ^ n) - randomWinProb 1 * x =
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * randomWinProb (n + 2) * x ^ (n + 2) := by
    rw [hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, pow_one]
    ring
  have hrhs1 : (∑' n : ℕ, randomWinProb n * x ^ (n + 2)) =
      x ^ 2 * ∑' n : ℕ, randomWinProb n * x ^ n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_add]
    ring
  have hrhs2 : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * randomWinProb (n + 1) * x ^ (n + 2)) =
      x * ∑' n : ℕ, (n : ℝ) * randomWinProb n * x ^ n := by
    rw [hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ]
    ring
  rw [hlhs, tsum_add_two_mul_randomWinProb hx, hrhs1, hrhs2]

/-- Differential relation $x \mathcal{R}'(x) - x = x^2 \mathcal{R}(x) + x^2 \mathcal{R}'(x)$ on
$|x| < 1$. -/
theorem mul_deriv_randomWinGenFun_sub {x : ℝ} (hx : |x| < 1) :
    x * deriv randomWinGenFun x - x =
      x ^ 2 * randomWinGenFun x + x ^ 2 * deriv randomWinGenFun x := by
  have h := tsum_mul_randomWinProb_sub_linear hx
  rw [← mul_deriv_randomWinGenFun hx, randomWinProb_one, one_mul, ← randomWinGenFun_def] at h
  linear_combination h

/-- Differential relation $\mathcal{R}'(x) - 1 = x \mathcal{R}(x) + x \mathcal{R}'(x)$ on
$|x| < 1$. -/
theorem deriv_randomWinGenFun_sub_one {x : ℝ} (hx : |x| < 1) :
    deriv randomWinGenFun x - 1 =
      x * randomWinGenFun x + x * deriv randomWinGenFun x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_mul, zero_add, deriv_randomWinGenFun hx,
      (summable_mul_randomWinProb_mul_pow_pred hx).tsum_eq_zero_add]
    simp
  · apply mul_left_cancel₀ hx0
    linear_combination mul_deriv_randomWinGenFun_sub hx

/-- Linear differential equation $(x - 1) \mathcal{R}'(x) = -1 - x \mathcal{R}(x)$ on $|x| < 1$. -/
theorem sub_one_mul_deriv_randomWinGenFun {x : ℝ} (hx : |x| < 1) :
    (x - 1) * deriv randomWinGenFun x = -1 - x * randomWinGenFun x := by
  linear_combination -deriv_randomWinGenFun_sub_one hx

/-- Normalized first-order linear ODE $\mathcal{R}'(x) + \frac{x \mathcal{R}(x)}{x - 1} =
\frac{-1}{x - 1}$ on $|x| < 1$. -/
theorem deriv_randomWinGenFun_add_div {x : ℝ} (hx : |x| < 1) :
    deriv randomWinGenFun x + x * randomWinGenFun x / (x - 1) = -1 / (x - 1) := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hx).2.ne
  apply mul_right_cancel₀ hx1
  rw [add_mul, div_mul_cancel₀ _ hx1, div_mul_cancel₀ _ hx1, mul_comm (deriv randomWinGenFun x)]
  linear_combination sub_one_mul_deriv_randomWinGenFun hx

/-! ### Integrating factor and closed-form generating function -/

/-- Multiplying the linear ODE by the integrating factor $e^x (x - 1)$ gives
$e^x (x - 1) \mathcal{R}'(x) + x e^x \mathcal{R}(x) = -e^x$ for $|x| < 1$. -/
theorem exp_mul_sub_one_deriv_randomWinGenFun_add {x : ℝ} (hx : |x| < 1) :
    Real.exp x * (x - 1) * deriv randomWinGenFun x + x * Real.exp x * randomWinGenFun x =
      -Real.exp x := by
  rw [mul_assoc (Real.exp x) (x - 1) (deriv randomWinGenFun x),
    sub_one_mul_deriv_randomWinGenFun hx]
  ring

/-- Product-rule derivative $\frac{d}{dx}(e^x (x - 1) \mathcal{R}(x)) = -e^x$ on $|x| < 1$. -/
theorem hasDerivAt_exp_mul_sub_one_mul_randomWinGenFun {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun y ↦ Real.exp y * (y - 1) * randomWinGenFun y) (-Real.exp x) x := by
  have hfactor : HasDerivAt (fun y ↦ Real.exp y * (y - 1)) (x * Real.exp x) x := by
    refine ((Real.hasDerivAt_exp x).mul ((hasDerivAt_id' x).sub_const 1)).congr_deriv ?_
    ring
  have hR : HasDerivAt randomWinGenFun (deriv randomWinGenFun x) x := by
    rw [deriv_randomWinGenFun hx]
    exact hasDerivAt_randomWinGenFun hx
  refine (hfactor.mul hR).congr_deriv ?_
  rw [← exp_mul_sub_one_deriv_randomWinGenFun_add hx]
  ring

/-- Integrating $\frac{d}{dx}(e^x (x - 1) \mathcal{R}(x)) = -e^x$ on $(-1, 1)$ with initial
condition $\mathcal{R}(0) = 0$ yields $e^x (x - 1) \mathcal{R}(x) = -e^x + 1$ for $|x| < 1$. -/
theorem exp_mul_sub_one_mul_randomWinGenFun_eq {x : ℝ} (hx : |x| < 1) :
    Real.exp x * (x - 1) * randomWinGenFun x = -Real.exp x + 1 := by
  let φ : ℝ → ℝ := fun y ↦ Real.exp y * (y - 1) * randomWinGenFun y + Real.exp y
  have hφ_deriv : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt φ 0 y := by
    intro y hy
    exact ((hasDerivAt_exp_mul_sub_one_mul_randomWinGenFun (abs_lt.mpr hy)).fun_add
      (Real.hasDerivAt_exp y)).congr_deriv (neg_add_cancel _)
  have hdiff : DifferentiableOn ℝ φ (Set.Ioo (-1 : ℝ) 1) :=
    fun y hy ↦ (hφ_deriv y hy).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv φ) 0 (Set.Ioo (-1 : ℝ) 1) :=
    fun y hy ↦ (hφ_deriv y hy).deriv
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
    hdiff hzero (abs_lt.mp hx) h0_mem
  have hφ0 : φ 0 = 1 := by simp [φ]
  rw [hφ0] at hconst
  dsimp [φ] at hconst
  linarith

/-- Closed-form expression $\mathcal{R}(x) = (e^{-x} - 1) / (x - 1)$ on $|x| < 1$. -/
theorem randomWinGenFun_eq_div {x : ℝ} (hx : |x| < 1) :
    randomWinGenFun x = (Real.exp (-x) - 1) / (x - 1) := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hx).2.ne
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  apply mul_left_cancel₀ (mul_ne_zero hexp hx1)
  calc
    (Real.exp x * (x - 1)) * randomWinGenFun x = -Real.exp x + 1 :=
      exp_mul_sub_one_mul_randomWinGenFun_eq hx
    _ = Real.exp x * Real.exp (-x) - Real.exp x := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      ring
    _ = (Real.exp x * (x - 1)) * ((Real.exp (-x) - 1) / (x - 1)) := by
      rw [mul_assoc, mul_div_cancel₀ _ hx1, mul_sub, mul_one]

/-- Product factorization $\mathcal{R}(x) = \mathcal{F}(x) \mathcal{G}(x)$ on $|x| < 1$. -/
theorem randomWinGenFun_eq_mul {x : ℝ} (hx : |x| < 1) :
    randomWinGenFun x = invSubOneGenFun x * expNegSubOneGenFun x := by
  rw [randomWinGenFun_eq_div hx, invSubOneGenFun_def, expNegSubOneGenFun_def, one_div_mul_eq_div]

/-! ### Power-series expansions and Cauchy product -/

/-- Geometric power-series expansion $\mathcal{F}(x) = -\sum_{n=0}^{\infty} x^n$ on $|x| < 1$. -/
theorem invSubOneGenFun_eq_neg_tsum {x : ℝ} (hx : |x| < 1) :
    invSubOneGenFun x = -∑' n : ℕ, x ^ n := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hx).2.ne
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hx).2.ne'
  rw [invSubOneGenFun_def, tsum_geometric_of_abs_lt_one hx]
  field_simp
  ring

/-- Exponential power-series expansion $\mathcal{G}(x) = \sum_{n=0}^{\infty} \frac{(-x)^n}{n!} - 1$
for every $x \in \mathbb{R}$. -/
theorem expNegSubOneGenFun_eq_tsum_sub_one (x : ℝ) :
    expNegSubOneGenFun x = (∑' n : ℕ, (-x) ^ n / (n.factorial : ℝ)) - 1 := by
  rw [expNegSubOneGenFun_def, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Cauchy-product power-series representation
$\mathcal{R}(x) = \sum_{k=0}^{\infty} \left(1 - \sum_{l=0}^{k} \frac{(-1)^l}{l!}\right) x^k$ on
$|x| < 1$. -/
theorem randomWinGenFun_eq_cauchy_tsum {x : ℝ} (hx : |x| < 1) :
    randomWinGenFun x =
      ∑' k : ℕ, (1 - ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ)) * x ^ k := by
  have hf_norm : Summable (fun n : ℕ ↦ ‖(-x) ^ n / (n.factorial : ℝ)‖) := by
    refine (NormedSpace.expSeries_div_hasSum_exp |x|).summable.congr fun n ↦ ?_
    rw [norm_div, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_natCast]
  have hg_norm : Summable (fun n : ℕ ↦ ‖x ^ n‖) := by
    refine (summable_geometric_of_abs_lt_one (by rwa [abs_abs])).congr fun n ↦ ?_
    rw [norm_pow, Real.norm_eq_abs]
  have hcauchy_eq := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm
  have hcauchy_sum := (hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm).summable
  have hterm : ∀ k : ℕ,
      (∑ l ∈ Finset.range (k + 1), ((-x) ^ l / (l.factorial : ℝ)) * x ^ (k - l)) =
        (∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ)) * x ^ k := by
    intro k
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Finset.mem_range_succ_iff.mp hl
    have hnx : (-x) ^ l = (-1 : ℝ) ^ l * x ^ l := by
      rw [← mul_pow, neg_one_mul]
    rw [hnx, mul_div_right_comm, mul_assoc, ← pow_add, Nat.add_sub_of_le hlk]
  have hgeom_sum : Summable (fun k : ℕ ↦ x ^ k) := summable_geometric_of_abs_lt_one hx
  have hprod_sum :
      Summable (fun k : ℕ ↦
        (∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ)) * x ^ k) :=
    hcauchy_sum.congr hterm
  calc
    randomWinGenFun x = invSubOneGenFun x * expNegSubOneGenFun x :=
      randomWinGenFun_eq_mul hx
    _ = (-∑' n : ℕ, x ^ n) * ((∑' n : ℕ, (-x) ^ n / (n.factorial : ℝ)) - 1) := by
      rw [invSubOneGenFun_eq_neg_tsum hx, expNegSubOneGenFun_eq_tsum_sub_one x]
    _ = (∑' k : ℕ, x ^ k) -
          (∑' n : ℕ, (-x) ^ n / (n.factorial : ℝ)) * (∑' n : ℕ, x ^ n) := by
      ring
    _ = (∑' k : ℕ, x ^ k) -
          ∑' k : ℕ, (∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ)) * x ^ k := by
      rw [hcauchy_eq, tsum_congr hterm]
    _ = ∑' k : ℕ, (1 - ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ)) * x ^ k := by
      rw [← hgeom_sum.tsum_sub hprod_sum]
      refine tsum_congr fun k ↦ ?_
      ring

/-! ### Coefficient extraction, derangement identity, and asymptotic limit -/

/-- Uniqueness of bounded power-series coefficients on the open unit interval $|x| < 1$: if a
bounded sequence $(c_k)_{k \ge 0}$ satisfies $\sum_{k=0}^{\infty} c_k x^k = 0$ for all $|x| < 1$,
then $c_n = 0$ for every $n$. -/
private lemma eq_zero_of_tsum_pow_eq_zero_of_bdd {c : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ k : ℕ, |c k| ≤ C)
    (htsum : ∀ x : ℝ, |x| < 1 → (∑' k : ℕ, c k * x ^ k) = 0) (n : ℕ) :
    c n = 0 := by
  suffices hall : ∀ m : ℕ, ∀ k < m, c k = 0 from hall (n + 1) n (Nat.lt_succ_self n)
  intro m
  induction m with
  | zero =>
    intro k hk
    exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hk_eq
    · exact ih k hlt
    · rw [hk_eq]
      by_contra hne
      have hpos : 0 < |c m| := abs_pos.mpr hne
      have h4C : 0 < 4 * C + 1 := by linarith
      let x : ℝ := min (1 / 2) (|c m| / (4 * C + 1))
      have hx_pos : 0 < x := lt_min (by norm_num) (div_pos hpos h4C)
      have hx_half : x ≤ 1 / 2 := min_le_left _ _
      have hx_bound : x ≤ |c m| / (4 * C + 1) := min_le_right _ _
      have hx_abs : |x| < 1 := by
        rw [abs_of_pos hx_pos]
        linarith
      have hsum_x : Summable (fun j : ℕ ↦ c j * x ^ j) := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left C) fun j ↦ ?_
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hbdd j) (pow_nonneg (abs_nonneg x) j)
      have hsplit := (hsum_x.sum_add_tsum_nat_add m).symm
      rw [htsum x hx_abs] at hsplit
      have hinit : (∑ j ∈ Finset.range m, c j * x ^ j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [ih j (Finset.mem_range.mp hj), zero_mul]
      rw [hinit, zero_add] at hsplit
      have hfactor : (∑' j : ℕ, c (j + m) * x ^ (j + m)) =
          (∑' j : ℕ, c (j + m) * x ^ j) * x ^ m := by
        rw [← tsum_mul_right]
        refine tsum_congr fun j ↦ ?_
        rw [pow_add, mul_assoc]
      rw [hfactor] at hsplit
      have htail_zero : (∑' j : ℕ, c (j + m) * x ^ j) = 0 :=
        (mul_eq_zero.mp hsplit.symm).resolve_right (pow_ne_zero m hx_pos.ne')
      have hsum_shift : Summable (fun j : ℕ ↦ c (j + m) * x ^ j) := by
        refine Summable.of_norm_bounded
          ((summable_geometric_of_abs_lt_one hx_abs).mul_left C) fun j ↦ ?_
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx_pos]
        exact mul_le_mul_of_nonneg_right (hbdd (j + m)) (pow_nonneg hx_pos.le j)
      rw [hsum_shift.tsum_eq_zero_add, zero_add, pow_zero, mul_one] at htail_zero
      have hcm_eq : c m = -∑' j : ℕ, c (j + 1 + m) * x ^ (j + 1) :=
        eq_neg_of_add_eq_zero_left htail_zero
      have hterm_le : ∀ j : ℕ, ‖c (j + 1 + m) * x ^ (j + 1)‖ ≤ C * x * x ^ j := by
        intro j
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx_pos,
          pow_succ', mul_assoc C x (x ^ j)]
        exact mul_le_mul_of_nonneg_right (hbdd (j + 1 + m))
          (mul_nonneg hx_pos.le (pow_nonneg hx_pos.le j))
      have hsum_norm : Summable (fun j : ℕ ↦ ‖c (j + 1 + m) * x ^ (j + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
          ((summable_geometric_of_abs_lt_one hx_abs).mul_left (C * x))
      have hcm_le : |c m| ≤ 2 * C * x := by
        calc
          |c m| = ‖∑' j : ℕ, c (j + 1 + m) * x ^ (j + 1)‖ := by
            rw [hcm_eq, Real.norm_eq_abs, abs_neg]
          _ ≤ ∑' j : ℕ, ‖c (j + 1 + m) * x ^ (j + 1)‖ :=
            norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' j : ℕ, C * x * x ^ j :=
            hsum_norm.tsum_le_tsum hterm_le
              ((summable_geometric_of_abs_lt_one hx_abs).mul_left (C * x))
          _ = C * x * (1 - x)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hx_abs]
          _ ≤ C * x * 2 := by
            have hinv : (1 - x)⁻¹ ≤ (2 : ℝ) := by
              rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
              exact inv_anti₀ (by norm_num) (by linarith)
            exact mul_le_mul_of_nonneg_left hinv (mul_nonneg hC hx_pos.le)
          _ = 2 * C * x := by ring
      have hx_mul : x * (4 * C + 1) ≤ |c m| := (le_div_iff₀ h4C).mp hx_bound
      have h1 : |c m| * (4 * C + 1) ≤ (2 * C * x) * (4 * C + 1) :=
        mul_le_mul_of_nonneg_right hcm_le h4C.le
      have h2 : 2 * C * (x * (4 * C + 1)) ≤ 2 * C * |c m| :=
        mul_le_mul_of_nonneg_left hx_mul (by linarith)
      have h3 : |c m| * (4 * C + 1) ≤ 2 * C * |c m| := by linarith
      have h4 : 0 < (2 * C + 1) * |c m| := mul_pos (by linarith) hpos
      linarith

/-- Closed-form alternating-sum formula $R_n = 1 - \sum_{k=0}^{n} \frac{(-1)^k}{k!}$, extracted from
the Cauchy-product power series of $\mathcal{R}(x)$ on $|x| < 1$. -/
theorem randomWinProb_eq_one_sub_altSum (n : ℕ) :
    randomWinProb n = 1 - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
  let b : ℕ → ℝ := fun k ↦ 1 - ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ)
  have hexp1 : Summable (fun l : ℕ ↦ (1 : ℝ) ^ l / (l.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).summable
  have hb_bdd : ∀ k : ℕ, |b k| ≤ 1 + Real.exp 1 := by
    intro k
    have hsum_abs :
        |∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ)| ≤ Real.exp 1 := by
      calc
        |∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ)|
            ≤ ∑ l ∈ Finset.range (k + 1), |(-1 : ℝ) ^ l / (l.factorial : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l ∈ Finset.range (k + 1), (1 : ℝ) ^ l / (l.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [abs_div, abs_pow, abs_neg, abs_one, Nat.abs_cast]
        _ ≤ ∑' l : ℕ, (1 : ℝ) ^ l / (l.factorial : ℝ) :=
          hexp1.sum_le_tsum (Finset.range (k + 1)) fun l _ ↦ by positivity
        _ = Real.exp 1 := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    dsimp [b]
    calc
      |1 - ∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ)|
          ≤ |(1 : ℝ)| + |∑ l ∈ Finset.range (k + 1), (-1 : ℝ) ^ l / (l.factorial : ℝ)| :=
            abs_sub _ _
      _ ≤ 1 + Real.exp 1 := by
        rw [abs_one]
        linarith
  have hc_bdd : ∀ k : ℕ, |randomWinProb k - b k| ≤ 2 + Real.exp 1 := by
    intro k
    have hr : |randomWinProb k| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact norm_randomWinProb_le_one k
    have hb := hb_bdd k
    calc
      |randomWinProb k - b k| ≤ |randomWinProb k| + |b k| := abs_sub _ _
      _ ≤ 1 + (1 + Real.exp 1) := add_le_add hr hb
      _ = 2 + Real.exp 1 := by ring
  have hc_tsum : ∀ x : ℝ, |x| < 1 → (∑' k : ℕ, (randomWinProb k - b k) * x ^ k) = 0 := by
    intro x hx
    have ha : Summable (fun k : ℕ ↦ randomWinProb k * x ^ k) :=
      summable_randomWinProb_mul_pow hx
    have hb_sum : Summable (fun k : ℕ ↦ b k * x ^ k) := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_abs_lt_one (by rwa [abs_abs])).mul_left (1 + Real.exp 1))
        fun k ↦ ?_
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb_bdd k) (pow_nonneg (abs_nonneg x) k)
    have hdiff : (fun k : ℕ ↦ (randomWinProb k - b k) * x ^ k) =
        fun k : ℕ ↦ randomWinProb k * x ^ k - b k * x ^ k := by
      ext k
      ring
    rw [hdiff, ha.tsum_sub hb_sum, ← randomWinGenFun_def, randomWinGenFun_eq_cauchy_tsum hx,
      sub_self]
  have hC : 0 ≤ 2 + Real.exp 1 := by positivity
  exact sub_eq_zero.mp (eq_zero_of_tsum_pow_eq_zero_of_bdd hC hc_bdd hc_tsum n)

/-- Closed-form alternating-sum formula $D_n = \sum_{k=0}^{n} \frac{(-1)^k}{k!}$ for the
deterministic player's winning probability. -/
theorem deterministicWinProb_eq_altSum (n : ℕ) :
    deterministicWinProb n = ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
  rw [deterministicWinProb_eq_one_sub_randomWinProb, randomWinProb_eq_one_sub_altSum,
    sub_sub_cancel]

/-- Derangement-number formula $D_n = \frac{d_n}{n!}$ for every initial pile size $n$. -/
theorem deterministicWinProb_eq_numDerangements_div_factorial (n : ℕ) :
    deterministicWinProb n = (numDerangements n : ℝ) / (n.factorial : ℝ) := by
  rw [deterministicWinProb_eq_altSum, Nat.numDerangements_eq_factorial_mul_altSum_real,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Complementary derangement-number formula $R_n = 1 - \frac{d_n}{n!}$ for the random player's
winning probability. -/
theorem randomWinProb_eq_one_sub_numDerangements_div_factorial (n : ℕ) :
    randomWinProb n = 1 - (numDerangements n : ℝ) / (n.factorial : ℝ) := by
  linarith [deterministicWinProb_add_randomWinProb n,
    deterministicWinProb_eq_numDerangements_div_factorial n]

/-- On any finite type $\alpha$, the deterministic player's winning probability on a pile of
$|\alpha|$ elements equals the probability of selecting a fixed-point-free permutation uniformly at
random from $\mathrm{Perm}(\alpha)$. -/
theorem deterministicWinProb_card_eq_uniformMeasure_derangements {α : Type*} [Fintype α]
    [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)] :
    deterministicWinProb (Fintype.card α) =
      (Equiv.Perm.uniformMeasure α).real (derangements α) := by
  rw [deterministicWinProb_eq_numDerangements_div_factorial,
    Equiv.Perm.uniformMeasure_real_derangements]

/-- Specialization of `deterministicWinProb_card_eq_uniformMeasure_derangements` to `Fin n`: $D_n$
equals the probability of `derangements (Fin n)` under `Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem deterministicWinProb_eq_uniformMeasure_derangements_fin (n : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    deterministicWinProb n = (Equiv.Perm.uniformMeasure (Fin n)).real (derangements (Fin n)) := by
  simpa [Fintype.card_fin] using
    deterministicWinProb_card_eq_uniformMeasure_derangements (α := Fin n)

/-- Asymptotic winning probability $\lim_{n \to \infty} D_n = e^{-1}$ of the deterministic player as
the initial pile size $n$ tends to infinity. -/
theorem tendsto_deterministicWinProb_atTop :
    Filter.Tendsto deterministicWinProb Filter.atTop (𝓝 (Real.exp (-1))) := by
  have heq : deterministicWinProb = fun n : ℕ ↦ (numDerangements n : ℝ) / (n.factorial : ℝ) :=
    funext deterministicWinProb_eq_numDerangements_div_factorial
  rw [heq]
  exact numDerangements_tendsto_inv_e

/-- Asymptotic winning probability $\lim_{n \to \infty} R_n = 1 - e^{-1}$ of the random player as
the initial pile size $n$ tends to infinity. -/
theorem tendsto_randomWinProb_atTop :
    Filter.Tendsto randomWinProb Filter.atTop (𝓝 (1 - Real.exp (-1))) := by
  have heq : randomWinProb = fun n : ℕ ↦ 1 - deterministicWinProb n :=
    funext fun n ↦ eq_sub_of_add_eq' (deterministicWinProb_add_randomWinProb n)
  rw [heq]
  exact tendsto_const_nhds.sub tendsto_deterministicWinProb_atTop

/-- Divergence of the generating-function series $\sum_{n=0}^{\infty} R_n$ at the boundary point
$x = 1$, witnessing sharpness of the convergence domain $|x| < 1$. -/
theorem not_summable_randomWinProb : ¬ Summable randomWinProb := by
  intro hsum
  have hzero : 1 - Real.exp (-1) = 0 :=
    tendsto_nhds_unique tendsto_randomWinProb_atTop hsum.tendsto_atTop_zero
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end Papers.arxiv_2402_10246
