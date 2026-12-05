module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghania Guettai, Diffalah Laissaoui, and
   Mourad Rahmani, "The Hankel determinants for the generalized derangement polynomials of
   order r", arXiv:2402.16160 (v1), https://arxiv.org/abs/2402.16160. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2402_16160.Defs
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Pi
public import TauCeti.Probability.Distributions.Gamma.Sum

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Probabilistic Representation of Generalized Derangement Polynomials of Order $r$

This module formalizes Section 3 (*Probabilistic approach*) of Ghania Guettai, Diffalah Laissaoui,
and Mourad Rahmani, *The Hankel determinants for the generalized derangement polynomials of
order $r$* (`arXiv:2402.16160v1`), using Mathlib and `TauCeti`'s measure-theoretic Gamma
distribution `ProbabilityTheory.gammaMeasure` and moment-generating function
`ProbabilityTheory.mgf`:

1. **Expectation and Gamma density bridge**: We relate `ProbabilityTheory.gammaPDFReal` to the
   piecewise density formula $\beta^\alpha x^{\alpha - 1} e^{-\beta x} / \Gamma(\alpha)$ on
   $[0, \infty)$ (`ProbabilityTheory.gammaPDFReal_eq_piecewise`) and express the expectation
   $\mathbb{E}[h(X)]$ for $X \sim \Gamma(\alpha, \beta)$ as the Lebesgue integral
   $\int_{-\infty}^{\infty} h(x) f_X(x)\,dx$
   (`ProbabilityTheory.integral_comp_eq_integral_mul_gammaPDFReal`).
2. **Exponential $\Gamma(1, 1)$ moment-generating function, repaired series identities, and
   counterexamples**: For $Y \sim \Gamma(1, 1)$ (`HasLaw Y (gammaMeasure 1 1) P`), we prove
   $\phi_Y(z) = (1 - z)^{-1}$ for $z < 1$, establish both sharp $|z| < 1$ series identities
   $e^{-z} \phi_Y(z) = \sum_{n \ge 0} D_n z^n / n!$ and
   $e^z \phi_Y(z) = \sum_{n \ge 0} \mathbb{D}_n^{(1)}(1) z^n / n!$, and formalize explicit
   disproofs on `gammaMeasure 1 1` at $z = 1 / 2$ and $z = -1$.
3. **Sums of independent $\Gamma(1, 1)$ variables, rising-factorial moments, and polynomial
   representations**: For independent $X_1, \dots, X_r \sim \Gamma(1, 1)$ with
   $Y_r = \sum_{l = 1}^r X_l$, we prove $Y_r \sim \Gamma(r, 1)$ for $r \ge 1$, the raw-moment
   identity $\mathbb{E}[Y_r^k] = r^{\overline{k}}$ for all $r, k \in \mathbb{N}$, the moment
   expansions of $\mathbb{D}_n^{(r)}(x)$ and $d_n^{(r)}(x)$, the analytic generating series
   $e^z \phi_{Y_r}(x z) = \sum_{n \ge 0} \mathbb{D}_n^{(r)}(x) z^n / n!$ on $r = 0 \lor |x z| < 1$
   (with divergence witness at $r = 1, x = 1, z = 1$), and the unconditional formal power-series
   identity via `ProbabilityTheory.formalMGFSeries`.
4. **Canonical product-measure model**: We construct `ProbabilityTheory.gammaOneOnePiMeasure r` on
   `Fin r → ℝ` and verify all hypotheses and conclusions concretely at $r = 2, n = 2$.

## Main declarations

- `ProbabilityTheory.gammaPDFReal_eq_piecewise`,
  `ProbabilityTheory.integral_comp_eq_integral_mul_gammaPDFReal`: Gamma density formula and
  expectation integral transfer.
- `ProbabilityTheory.mgf_eq_inv_one_sub_of_hasLaw_gammaMeasure_one_one`,
  `ProbabilityTheory.hasSum_numDerangements_eq_exp_neg_mul_mgf`,
  `ProbabilityTheory.exp_neg_mul_mgf_eq_tsum_numDerangements`,
  `ProbabilityTheory.hasSum_genDerangementPoly_one_one_eq_exp_mul_mgf`,
  `ProbabilityTheory.exp_mul_mgf_eq_tsum_genDerangementPoly_one_one`: $\Gamma(1, 1)$ moment
  generating function and sharp $|z| < 1$ exponential generating series identities.
- `ProbabilityTheory.hasLaw_id_gammaMeasure_one_one`,
  `ProbabilityTheory.summable_and_not_hasSum_numDerangements_exp_mul_mgf_half`,
  `ProbabilityTheory.not_hasSum_numDerangements_exp_mul_mgf_id_half`,
  `ProbabilityTheory.not_summable_numDerangements_neg_one`,
  `ProbabilityTheory.not_hasSum_numDerangements_neg_one`,
  `ProbabilityTheory.not_summable_genDerangementPoly_one_one_neg_one`,
  `ProbabilityTheory.not_summable_genDerangementPoly_one_one_one`,
  `ProbabilityTheory.not_hasSum_genDerangementPoly_one_one_one`: counterexamples and domain
  sharpness witnesses on `gammaMeasure 1 1`.
- `ProbabilityTheory.hasLaw_sum_gammaMeasure_one_one`,
  `ProbabilityTheory.integral_sum_pow_eq_ascFactorial`,
  `ProbabilityTheory.eval_genDerangementPoly_eq_sum_expectation`,
  `ProbabilityTheory.eval_orderDerangementPoly_eq_sum_expectation`,
  `ProbabilityTheory.hasSum_genDerangementPoly_eq_exp_mul_mgf_sum`,
  `ProbabilityTheory.hasSum_genDerangementPoly_eq_exp_mul_mgf_sum_of_abs_lt_one`,
  `ProbabilityTheory.exp_mul_mgf_sum_eq_tsum_genDerangementPoly`,
  `ProbabilityTheory.formalMGFSeries`,
  `ProbabilityTheory.formalMGFSeries_sum_eq_invOneSubPow`,
  `ProbabilityTheory.exp_mul_rescale_formalMGFSeries_sum_eq_genDerangementEGF`: law, moments,
  polynomial representations, and analytic/formal generating-function identities for
  $Y_r = \sum_{l=1}^r X_l$.
- `ProbabilityTheory.gammaOneOnePiMeasure`,
  `ProbabilityTheory.instIsProbabilityMeasureGammaOneOnePiMeasure`,
  `ProbabilityTheory.iIndepFun_eval_gammaOneOnePiMeasure`,
  `ProbabilityTheory.hasLaw_eval_gammaOneOnePiMeasure`,
  `ProbabilityTheory.gammaOneOnePiMeasure_two_benchmark`: concrete product-space model and
  $r = 2, n = 2$ non-vacuity verification.

## Source correspondence

- `arXiv:2402.16160v1`, Section 3, lines 222–270:
  - Expectation and $\Gamma(\alpha, \beta)$ density (lines 223–233):
    `ProbabilityTheory.gammaPDFReal_eq_piecewise`,
    `ProbabilityTheory.integral_comp_eq_integral_mul_gammaPDFReal`.
  - Lemma 3.1 (lines 234–240):
    `ProbabilityTheory.mgf_eq_inv_one_sub_of_hasLaw_gammaMeasure_one_one`,
    `ProbabilityTheory.hasSum_numDerangements_eq_exp_neg_mul_mgf`,
    `ProbabilityTheory.exp_neg_mul_mgf_eq_tsum_numDerangements`,
    `ProbabilityTheory.hasSum_genDerangementPoly_one_one_eq_exp_mul_mgf`,
    `ProbabilityTheory.exp_mul_mgf_eq_tsum_genDerangementPoly_one_one`.
  - Corollary 3.2 (lines 241–249):
    `ProbabilityTheory.hasSum_genDerangementPoly_eq_exp_mul_mgf_sum`,
    `ProbabilityTheory.hasSum_genDerangementPoly_eq_exp_mul_mgf_sum_of_abs_lt_one`,
    `ProbabilityTheory.exp_mul_mgf_sum_eq_tsum_genDerangementPoly`,
    `ProbabilityTheory.exp_mul_rescale_formalMGFSeries_sum_eq_genDerangementEGF`.
  - Corollary 3.3 (lines 250–264):
    `ProbabilityTheory.eval_genDerangementPoly_eq_sum_expectation`,
    `ProbabilityTheory.eval_orderDerangementPoly_eq_sum_expectation`.
  - Corollary 3.4 (lines 265–270):
    `ProbabilityTheory.integral_sum_pow_eq_ascFactorial`.
-/

@[expose] public section

open MeasureTheory Real TauCeti.Probability
open scoped PowerSeries Polynomial Topology

namespace Papers.arxiv_2402_16160

namespace ProbabilityTheory
open _root_.ProbabilityTheory

/-! ### Expectation and Gamma density bridge -/

/-- Piecewise quotient representation of the real Gamma probability density function
$$f_{\alpha, \beta}(x) =
  \begin{cases}
    \dfrac{\beta^\alpha x^{\alpha - 1} e^{-\beta x}}{\Gamma(\alpha)} & \text{if } x \ge 0, \\
    0 & \text{otherwise.}
  \end{cases}$$ -/
theorem gammaPDFReal_eq_piecewise (α β x : ℝ) :
    gammaPDFReal α β x =
      if 0 ≤ x then β ^ α * x ^ (α - 1) * Real.exp (-β * x) / Real.Gamma α else 0 := by
  unfold gammaPDFReal
  split_ifs with hx
  · rw [neg_mul]
    ring
  · rfl

/-- Density-weighted Lebesgue integral representation of the expectation $\mathbb{E}[h(X)]$ of a
measurable function of a Gamma-distributed random variable $X \sim \Gamma(\alpha, \beta)$ with
$\alpha > 0$ and $\beta > 0$. -/
theorem integral_comp_eq_integral_mul_gammaPDFReal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hX : HasLaw X (gammaMeasure α β) P)
    {h : ℝ → ℝ} (hh : AEStronglyMeasurable h (gammaMeasure α β)) :
    (∫ ω, h (X ω) ∂P) = ∫ x, h x * gammaPDFReal α β x := by
  have hcomp := hX.integral_comp hh
  rw [Function.comp_def] at hcomp
  rw [hcomp, TauCeti.Probability.integral_gammaMeasure_eq hα hβ]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-! ### Private analytic and subfactorial helpers -/

private lemma choose_add_mul_factorial_eq_ascFactorial_prob (d k : ℕ) :
    (d + k).choose d * k.factorial = (d + 1).ascFactorial k := by
  apply Nat.mul_left_cancel d.factorial_pos
  calc d.factorial * ((d + k).choose d * k.factorial)
      = (d + k).choose d * d.factorial * (d + k - d).factorial := by
          rw [Nat.add_sub_cancel_left]
          ring
    _ = (d + k).factorial := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right d k)
    _ = d.factorial * (d + 1).ascFactorial k := (Nat.factorial_mul_ascFactorial d k).symm

private lemma hasSum_genDerangementPoly_mul_pow_div_factorial
    (r : ℕ) {x z : ℝ} (hxz : r = 0 ∨ |x * z| < 1) :
    HasSum (fun n : ℕ ↦ (Polynomial.genDerangementPoly ℝ r n).eval x * z ^ n / (n.factorial : ℝ))
      (Real.exp z * (1 - x * z) ^ (-(r : ℝ))) := by
  rcases r with _ | d
  · simp only [Polynomial.genDerangementPoly_zero_left, Polynomial.eval_one, one_mul,
      Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  · have hw_abs : |x * z| < 1 := hxz.resolve_left (Nat.succ_ne_zero d)
    have hw_norm : ‖x * z‖ < 1 := by simpa [Real.norm_eq_abs] using hw_abs
    have hw_abs_norm : ‖|x * z|‖ < 1 := by simpa [Real.norm_eq_abs, abs_abs] using hw_abs
    let f : ℕ → ℝ := fun k ↦ ((d + 1).ascFactorial k : ℝ) * (x * z) ^ k / (k.factorial : ℝ)
    let g : ℕ → ℝ := fun m ↦ z ^ m / (m.factorial : ℝ)
    have hf_eq : ∀ k : ℕ, f k = ((k + d).choose d : ℝ) * (x * z) ^ k := by
      intro k
      have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hcast : (((d + k).choose d : ℝ) * (k.factorial : ℝ)) =
          ((d + 1).ascFactorial k : ℝ) := by
        exact_mod_cast choose_add_mul_factorial_eq_ascFactorial_prob d k
      dsimp [f]
      rw [add_comm k d, ← hcast]
      field_simp [hk0]
    have hf_sum : HasSum f ((1 - x * z) ^ (-((d + 1 : ℕ) : ℝ))) := by
      have hgeom := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) d hw_norm
      have hpos : 0 < 1 - x * z := sub_pos.mpr (abs_lt.mp hw_abs).2
      have hrpow : 1 / (1 - x * z) ^ (d + 1) = (1 - x * z) ^ (-((d + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg hpos.le, Real.rpow_natCast, one_div]
      rw [hrpow] at hgeom
      exact hgeom.congr_fun fun k ↦ hf_eq k
    have hf_norm : Summable fun k ↦ ‖f k‖ := by
      have hgeom := summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) d hw_abs_norm
      refine hgeom.congr fun k ↦ ?_
      simp only [hf_eq k, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow]
    have hg_sum : HasSum g (Real.exp z) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp z
    have hg_norm : Summable fun m ↦ ‖g m‖ := by
      have hs := NormedSpace.expSeries_div_summable |z|
      refine hs.congr fun m ↦ ?_
      simp only [g, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [hf_sum.tsum_eq, hg_sum.tsum_eq, mul_comm ((1 - x * z) ^ _)] at hcauchy
    refine hcauchy.congr_fun fun n ↦ ?_
    rw [Polynomial.eval_genDerangementPoly_eq_sum, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hchoose_fac : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have hz_pow : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
    dsimp [f, g]
    rw [mul_pow]
    field_simp [hk_ne, hnk_ne, hn_ne]
    rw [← hchoose_fac, ← hz_pow]
    ring

private lemma factorial_le_three_mul_numDerangements :
    ∀ n : ℕ, 2 ≤ n → n.factorial ≤ 3 * numDerangements n
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by decide
  | 3, _ => by decide
  | n + 4, _ => by
      have ih1 := factorial_le_three_mul_numDerangements (n + 2) (by omega)
      have ih2 := factorial_le_three_mul_numDerangements (n + 3) (by omega)
      have hrec : numDerangements (n + 4) =
          (n + 3) * (numDerangements (n + 2) + numDerangements (n + 3)) :=
        numDerangements_add_two (n + 2)
      calc (n + 4).factorial
          = (n + 4) * (n + 3).factorial := Nat.factorial_succ (n + 3)
        _ = (n + 3) * (n + 3).factorial + (n + 3) * (n + 2).factorial := by
              rw [Nat.factorial_succ (n + 2)]
              ring
        _ ≤ (n + 3) * (3 * numDerangements (n + 3)) +
              (n + 3) * (3 * numDerangements (n + 2)) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ ih2) (Nat.mul_le_mul_left _ ih1)
        _ = 3 * numDerangements (n + 4) := by
              rw [hrec]
              ring

private lemma factorial_le_eval_genDerangementPoly_one_one (n : ℕ) :
    (n.factorial : ℝ) ≤ (Polynomial.genDerangementPoly ℝ 1 n).eval 1 := by
  rw [Polynomial.eval_genDerangementPoly_eq_sum]
  have hnonneg : ∀ k ∈ Finset.range (n + 1),
      (0 : ℝ) ≤ (n.choose k : ℝ) * ((1 : ℕ).ascFactorial k : ℝ) * (1 : ℝ) ^ k := by
    intro k _
    positivity
  have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range_succ_iff.mpr le_rfl
  calc (n.factorial : ℝ)
      = (n.choose n : ℝ) * ((1 : ℕ).ascFactorial n : ℝ) * (1 : ℝ) ^ n := by
          rw [Nat.choose_self, Nat.one_ascFactorial, Nat.cast_one, one_mul, one_pow, mul_one]
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * ((1 : ℕ).ascFactorial k : ℝ) * (1 : ℝ) ^ k :=
          Finset.single_le_sum hnonneg hmem

private lemma not_summable_of_norm_ge_pos {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (N : ℕ) (hge : ∀ n : ℕ, N ≤ n → c ≤ ‖f n‖) : ¬ Summable f := by
  intro hs
  have htend : Filter.Tendsto (fun n ↦ ‖f n‖) Filter.atTop (𝓝 0) := by
    simpa only [norm_zero] using hs.tendsto_atTop_zero.norm
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := htend c hc
  have hlt := hM (max N M) (le_max_right N M)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  exact not_lt_of_ge (hge (max N M) (le_max_left N M)) hlt

/-! ### Exponential $\Gamma(1, 1)$ MGF, repaired series identities, and disproofs -/

section GammaOneOne

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Y : Ω → ℝ}

/-- For any random variable $Y \sim \Gamma(1, 1)$ and real $z < 1$, the moment-generating function
evaluates to $\phi_Y(z) = (1 - z)^{-1}$. -/
theorem mgf_eq_inv_one_sub_of_hasLaw_gammaMeasure_one_one
    (hY : HasLaw Y (gammaMeasure 1 1) P) {z : ℝ} (hz : z < 1) :
    mgf Y P z = (1 - z)⁻¹ := by
  rw [← mgf_id_map hY.aemeasurable, hY.map_eq,
    TauCeti.Probability.mgf_id_gammaMeasure one_pos one_pos hz, div_one, Real.rpow_neg_one]

/-- For $Y \sim \Gamma(1, 1)$ and $|z| < 1$, the exponential generating series of the classical
derangement numbers $D_n$ converges to $e^{-z} \phi_Y(z)$. -/
theorem hasSum_numDerangements_eq_exp_neg_mul_mgf
    (hY : HasLaw Y (gammaMeasure 1 1) P) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (numDerangements n : ℝ) * z ^ n / (n.factorial : ℝ))
      (Real.exp (-z) * mgf Y P z) := by
  rw [mgf_eq_inv_one_sub_of_hasLaw_gammaMeasure_one_one hY (abs_lt.mp hz).2, ← div_eq_mul_inv]
  exact Nat.hasSum_numDerangements_mul_pow_div_factorial hz

/-- `tsum` form of the $|z| < 1$ classical derangement generating identity
$e^{-z} \phi_Y(z) = \sum_{n = 0}^\infty D_n z^n / n!$ for $Y \sim \Gamma(1, 1)$. -/
theorem exp_neg_mul_mgf_eq_tsum_numDerangements
    (hY : HasLaw Y (gammaMeasure 1 1) P) {z : ℝ} (hz : |z| < 1) :
    Real.exp (-z) * mgf Y P z =
      ∑' n : ℕ, (numDerangements n : ℝ) * z ^ n / (n.factorial : ℝ) :=
  (hasSum_numDerangements_eq_exp_neg_mul_mgf hY hz).tsum_eq.symm

/-- For $Y \sim \Gamma(1, 1)$ and $|z| < 1$, the exponential generating series of the order-$1$
generalized derangement evaluations $\mathbb{D}_n^{(1)}(1)$ converges to $e^z \phi_Y(z)$. -/
theorem hasSum_genDerangementPoly_one_one_eq_exp_mul_mgf
    (hY : HasLaw Y (gammaMeasure 1 1) P) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ (Polynomial.genDerangementPoly ℝ 1 n).eval 1 * z ^ n / (n.factorial : ℝ))
      (Real.exp z * mgf Y P z) := by
  have h := hasSum_genDerangementPoly_mul_pow_div_factorial 1
    (x := 1) (z := z) (Or.inr (by simpa using hz))
  rwa [one_mul, Nat.cast_one, Real.rpow_neg_one,
    ← mgf_eq_inv_one_sub_of_hasLaw_gammaMeasure_one_one hY (abs_lt.mp hz).2] at h

/-- `tsum` form of the $|z| < 1$ order-$1$ generalized derangement generating identity
$e^z \phi_Y(z) = \sum_{n = 0}^\infty \mathbb{D}_n^{(1)}(1) z^n / n!$ for $Y \sim \Gamma(1, 1)$. -/
theorem exp_mul_mgf_eq_tsum_genDerangementPoly_one_one
    (hY : HasLaw Y (gammaMeasure 1 1) P) {z : ℝ} (hz : |z| < 1) :
    Real.exp z * mgf Y P z =
      ∑' n : ℕ, (Polynomial.genDerangementPoly ℝ 1 n).eval 1 * z ^ n / (n.factorial : ℝ) :=
  (hasSum_genDerangementPoly_one_one_eq_exp_mul_mgf hY hz).tsum_eq.symm

/-- At $z = 1 / 2$ (where $|z| < 1$ and $\phi_Y(1 / 2) = 2$), for every $Y \sim \Gamma(1, 1)$, the
classical derangement series $\sum_{n = 0}^\infty D_n (1 / 2)^n / n!$ is summable, but does not sum
to $e^{1 / 2} \phi_Y(1 / 2)$. -/
theorem summable_and_not_hasSum_numDerangements_exp_mul_mgf_half
    (hY : HasLaw Y (gammaMeasure 1 1) P) :
    Summable (fun n : ℕ ↦ (numDerangements n : ℝ) * (1 / 2 : ℝ) ^ n / (n.factorial : ℝ)) ∧
      ¬ HasSum (fun n : ℕ ↦ (numDerangements n : ℝ) * (1 / 2 : ℝ) ^ n / (n.factorial : ℝ))
          (Real.exp (1 / 2) * mgf Y P (1 / 2)) ∧
      Real.exp (1 / 2) * mgf Y P (1 / 2) ≠
        ∑' n : ℕ, (numDerangements n : ℝ) * (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) := by
  have hhalf_abs : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hsum := hasSum_numDerangements_eq_exp_neg_mul_mgf hY hhalf_abs
  have hmgf : mgf Y P (1 / 2) = 2 := by
    rw [mgf_eq_inv_one_sub_of_hasLaw_gammaMeasure_one_one hY hhalf_lt]
    norm_num
  have hne : Real.exp (1 / 2) * mgf Y P (1 / 2) ≠ Real.exp (-(1 / 2)) * mgf Y P (1 / 2) := by
    rw [hmgf]
    have hlt : Real.exp (-(1 / 2 : ℝ)) < Real.exp (1 / 2 : ℝ) :=
      Real.exp_strictMono (by norm_num)
    linarith
  refine ⟨hsum.summable, fun hbad ↦ hne (hbad.unique hsum), ?_⟩
  rw [hsum.tsum_eq]
  exact hne

end GammaOneOne

/-- The standard exponential law `gammaMeasure 1 1` ($\Gamma(1, 1)$) is a probability measure on
$\mathbb{R}$. -/
instance instIsProbabilityMeasureGammaMeasureOneOne :
    IsProbabilityMeasure (gammaMeasure 1 1) :=
  isProbabilityMeasure_gammaMeasure one_pos one_pos

/-- The identity random variable on $(\mathbb{R}, \Gamma(1, 1))$ satisfies $Y \sim \Gamma(1, 1)$. -/
theorem hasLaw_id_gammaMeasure_one_one :
    HasLaw (id : ℝ → ℝ) (gammaMeasure 1 1) (gammaMeasure 1 1) :=
  HasLaw.id

/-- Concrete disproof on $(\mathbb{R}, \Gamma(1, 1))$ at $z = 1 / 2$: both the series
$\sum_{n = 0}^\infty D_n (1 / 2)^n / n!$ and $\phi_{\mathrm{id}}(1 / 2)$ converge, yet
$e^{1 / 2} \phi_{\mathrm{id}}(1 / 2)$ is not the sum of the series. -/
theorem not_hasSum_numDerangements_exp_mul_mgf_id_half :
    ((1 / 2 : ℝ) < 1 ∧ |(1 / 2 : ℝ)| < 1) ∧
      Summable (fun n : ℕ ↦ (numDerangements n : ℝ) * (1 / 2 : ℝ) ^ n / (n.factorial : ℝ)) ∧
      ¬ HasSum (fun n : ℕ ↦ (numDerangements n : ℝ) * (1 / 2 : ℝ) ^ n / (n.factorial : ℝ))
          (Real.exp (1 / 2) * mgf (id : ℝ → ℝ) (gammaMeasure 1 1) (1 / 2)) ∧
      Real.exp (1 / 2) * mgf (id : ℝ → ℝ) (gammaMeasure 1 1) (1 / 2) ≠
        ∑' n : ℕ, (numDerangements n : ℝ) * (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) :=
  ⟨⟨by norm_num, by norm_num⟩,
    summable_and_not_hasSum_numDerangements_exp_mul_mgf_half hasLaw_id_gammaMeasure_one_one⟩

/-- At $z = -1 < 1$, the classical derangement exponential series
$\sum_{n = 0}^\infty D_n (-1)^n / n!$ is not summable in $\mathbb{R}$. -/
theorem not_summable_numDerangements_neg_one :
    ¬ Summable (fun n : ℕ ↦ (numDerangements n : ℝ) * (-1 : ℝ) ^ n / (n.factorial : ℝ)) := by
  refine not_summable_of_norm_ge_pos (c := 1 / 3) (by norm_num) 2 fun n hn ↦ ?_
  have hle : (n.factorial : ℝ) ≤ 3 * (numDerangements n : ℝ) := by
    exact_mod_cast factorial_le_three_mul_numDerangements n hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  rw [Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, abs_pow, abs_neg, abs_one, one_pow,
    mul_one, Nat.abs_cast, div_le_div_iff₀ (by norm_num) hfac_pos]
  linarith

/-- At $z = -1 < 1$, there is no real number $S$ to which $\sum_{n = 0}^\infty D_n (-1)^n / n!$
sums. -/
theorem not_hasSum_numDerangements_neg_one (S : ℝ) :
    ¬ HasSum (fun n : ℕ ↦ (numDerangements n : ℝ) * (-1 : ℝ) ^ n / (n.factorial : ℝ)) S :=
  fun h ↦ not_summable_numDerangements_neg_one h.summable

/-- At $z = -1 < 1$, the order-$1$ generalized derangement exponential series
$\sum_{n = 0}^\infty \mathbb{D}_n^{(1)}(1) (-1)^n / n!$ is not summable in $\mathbb{R}$. -/
theorem not_summable_genDerangementPoly_one_one_neg_one :
    ¬ Summable (fun n : ℕ ↦
        (Polynomial.genDerangementPoly ℝ 1 n).eval 1 * (-1 : ℝ) ^ n / (n.factorial : ℝ)) := by
  refine not_summable_of_norm_ge_pos (c := 1) one_pos 0 fun n _ ↦ ?_
  have hle := factorial_le_eval_genDerangementPoly_one_one n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have heval_nonneg : 0 ≤ (Polynomial.genDerangementPoly ℝ 1 n).eval 1 :=
    le_trans hfac_pos.le hle
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg heval_nonneg, abs_pow, abs_neg, abs_one,
    one_pow, mul_one, Nat.abs_cast, one_le_div hfac_pos]
  exact hle

/-- At $z = -1 < 1$, there is no real number $S$ to which
$\sum_{n = 0}^\infty \mathbb{D}_n^{(1)}(1) (-1)^n / n!$ sums. -/
theorem not_hasSum_genDerangementPoly_one_one_neg_one (S : ℝ) :
    ¬ HasSum (fun n : ℕ ↦
        (Polynomial.genDerangementPoly ℝ 1 n).eval 1 * (-1 : ℝ) ^ n / (n.factorial : ℝ)) S :=
  fun h ↦ not_summable_genDerangementPoly_one_one_neg_one h.summable

/-- At $r = 1, x = 1, z = 1$ (outside $|x z| < 1$), the series
$\sum_{n = 0}^\infty \mathbb{D}_n^{(1)}(1) \cdot 1^n / n!$ is not summable in $\mathbb{R}$. -/
theorem not_summable_genDerangementPoly_one_one_one :
    ¬ Summable (fun n : ℕ ↦
        (Polynomial.genDerangementPoly ℝ 1 n).eval 1 * (1 : ℝ) ^ n / (n.factorial : ℝ)) := by
  refine not_summable_of_norm_ge_pos (c := 1) one_pos 0 fun n _ ↦ ?_
  have hle := factorial_le_eval_genDerangementPoly_one_one n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have heval_nonneg : 0 ≤ (Polynomial.genDerangementPoly ℝ 1 n).eval 1 :=
    le_trans hfac_pos.le hle
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg heval_nonneg, one_pow, abs_one, mul_one,
    Nat.abs_cast, one_le_div hfac_pos]
  exact hle

/-- At $r = 1, x = 1, z = 1$, there is no real number $S$ to which
$\sum_{n = 0}^\infty \mathbb{D}_n^{(1)}(1) \cdot 1^n / n!$ sums. -/
theorem not_hasSum_genDerangementPoly_one_one_one (S : ℝ) :
    ¬ HasSum (fun n : ℕ ↦
        (Polynomial.genDerangementPoly ℝ 1 n).eval 1 * (1 : ℝ) ^ n / (n.factorial : ℝ)) S :=
  fun h ↦ not_summable_genDerangementPoly_one_one_one h.summable

/-! ### Sums of independent $\Gamma(1, 1)$ variables, moments, and polynomial representations -/

/-- The formal moment-generating series $\sum_{k = 0}^\infty \mathbb{E}[Z^k] \frac{X^k}{k!} \in
\mathbb{R}\llbracket X \rrbracket$ of a real random variable $Z$ under a measure $P$. -/
noncomputable def formalMGFSeries {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℝ)
    (P : Measure Ω) : ℝ⟦X⟧ :=
  PowerSeries.mk fun k ↦ (∫ ω, (Z ω) ^ k ∂P) * algebraMap ℚ ℝ (1 / k.factorial)

/-- Definitional unfolding of `ProbabilityTheory.formalMGFSeries`. -/
theorem formalMGFSeries_def {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℝ) (P : Measure Ω) :
    formalMGFSeries Z P =
      PowerSeries.mk fun k ↦ (∫ ω, (Z ω) ^ k ∂P) * algebraMap ℚ ℝ (1 / k.factorial) :=
  rfl

/-- The $k$-th coefficient of `ProbabilityTheory.formalMGFSeries Z P` equals
$\mathbb{E}[Z^k] / k!$. -/
@[simp, grind =]
theorem coeff_formalMGFSeries {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → ℝ) (P : Measure Ω)
    (k : ℕ) :
    PowerSeries.coeff k (formalMGFSeries Z P) =
      (∫ ω, (Z ω) ^ k ∂P) * algebraMap ℚ ℝ (1 / k.factorial) :=
  PowerSeries.coeff_mk _ _

section SumGammaOneOne

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {r : ℕ} {X : Fin r → Ω → ℝ}

/-- For $r \ge 1$, the sum $Y_r = \sum_{l \in \mathrm{Fin}\ r} X_l$ of independent
$\Gamma(1, 1)$-distributed random variables has law $\Gamma(r, 1)$. -/
theorem hasLaw_sum_gammaMeasure_one_one (hr : 1 ≤ r) (hindep : iIndepFun X P)
    (hlaw : ∀ l : Fin r, HasLaw (X l) (gammaMeasure 1 1) P) :
    HasLaw (fun ω ↦ ∑ l : Fin r, X l ω) (gammaMeasure (r : ℝ) 1) P := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := by
    have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact Finset.univ_nonempty
  have hsum := hindep.hasLaw_sum_gammaMeasure (s := Finset.univ) (a := fun _ ↦ (1 : ℝ)) one_pos hne
    (fun _ _ ↦ one_pos) (fun l _ ↦ hlaw l)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    using hsum

private lemma gamma_add_eq_ascFactorial_mul_gamma (d k : ℕ) :
    Real.Gamma ((d + 1 : ℝ) + k) = ((d + 1).ascFactorial k : ℝ) * Real.Gamma (d + 1 : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : (d + 1 : ℝ) + k ≠ 0 := by positivity
    have harg : (d + 1 : ℝ) + ↑(k + 1) = ((d + 1 : ℝ) + k) + 1 := by
      push_cast
      ring
    rw [harg, Real.Gamma_add_one hpos, ih, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_add, Nat.cast_one]
    ring

/-- Raw moment identity for sums of independent $\Gamma(1, 1)$ random variables: for all
$r, k \in \mathbb{N}$,
$$\mathbb{E}\!\left[\left(\sum_{l = 1}^r X_l\right)^k\right] = r^{\overline{k}}.$$ -/
theorem integral_sum_pow_eq_ascFactorial (hindep : iIndepFun X P)
    (hlaw : ∀ l : Fin r, HasLaw (X l) (gammaMeasure 1 1) P) (k : ℕ) :
    (∫ ω, (∑ l : Fin r, X l ω) ^ k ∂P) = (r.ascFactorial k : ℝ) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases r with _ | d
  · rcases k with _ | k
    · simp
    · simp [Nat.zero_ascFactorial]
  · have hYr := hasLaw_sum_gammaMeasure_one_one (Nat.succ_pos d) hindep hlaw
    have hr_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hcomp := hYr.integral_comp (f := fun y : ℝ ↦ y ^ k)
      ((continuous_pow k).aestronglyMeasurable)
    rw [Function.comp_def] at hcomp
    rw [hcomp, TauCeti.Probability.integral_pow_gammaMeasure hr_pos one_pos k, one_pow, mul_one]
    have hG_ne : Real.Gamma ((d + 1 : ℕ) : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hr_pos).ne'
    have hG_eq := gamma_add_eq_ascFactorial_mul_gamma d k
    push_cast at hG_ne ⊢
    rw [hG_eq, mul_div_cancel_right₀ _ hG_ne]

/-- Expectation representation of the generalized derangement polynomials $\mathbb{D}_n^{(r)}(x)$
in terms of the raw moments of $Y_r = \sum_{l = 1}^r X_l$:
$$\mathbb{D}_n^{(r)}(x) = \sum_{k = 0}^n \binom{n}{k} x^k \mathbb{E}[Y_r^k].$$ -/
theorem eval_genDerangementPoly_eq_sum_expectation (hindep : iIndepFun X P)
    (hlaw : ∀ l : Fin r, HasLaw (X l) (gammaMeasure 1 1) P) (n : ℕ) (x : ℝ) :
    (Polynomial.genDerangementPoly ℝ r n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * x ^ k * ∫ ω, (∑ l : Fin r, X l ω) ^ k ∂P := by
  rw [Polynomial.eval_genDerangementPoly_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_sum_pow_eq_ascFactorial hindep hlaw k]
  ring

/-- Expectation representation of the order-$r$ derangement polynomials $d_n^{(r)}(x)$ in terms of
the raw moments of $Y_r = \sum_{l = 1}^r X_l$:
$$d_n^{(r)}(x) = \sum_{k = 0}^n \binom{n}{k} x^{n - k} \mathbb{E}[Y_r^k].$$ -/
theorem eval_orderDerangementPoly_eq_sum_expectation (hindep : iIndepFun X P)
    (hlaw : ∀ l : Fin r, HasLaw (X l) (gammaMeasure 1 1) P) (n : ℕ) (x : ℝ) :
    (Polynomial.orderDerangementPoly ℝ r n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * x ^ (n - k) * ∫ ω, (∑ l : Fin r, X l ω) ^ k ∂P := by
  rw [Polynomial.eval_orderDerangementPoly_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_sum_pow_eq_ascFactorial hindep hlaw k]
  ring

/-- Moment-generating function evaluation $\phi_{Y_r}(t) = (1 - t)^{-r}$ for
$Y_r = \sum_{l = 1}^r X_l$ whenever $r = 0$ or $t < 1$. -/
theorem mgf_sum_eq_rpow_of_hasLaw_gammaMeasure_one_one (hindep : iIndepFun X P)
    (hlaw : ∀ l : Fin r, HasLaw (X l) (gammaMeasure 1 1) P) {t : ℝ} (ht : r = 0 ∨ t < 1) :
    mgf (fun ω ↦ ∑ l : Fin r, X l ω) P t = (1 - t) ^ (-(r : ℝ)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases r with _ | d
  · have hzero : (fun ω : Ω ↦ ∑ l : Fin 0, X l ω) = 0 := by ext; simp
    rw [hzero, mgf_zero_fun, probReal_univ, Nat.cast_zero, neg_zero, Real.rpow_zero]
  · have ht_lt : t < 1 := ht.resolve_left (Nat.succ_ne_zero d)
    have hYr := hasLaw_sum_gammaMeasure_one_one (Nat.succ_pos d) hindep hlaw
    have hr_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    rw [← mgf_id_map hYr.aemeasurable, hYr.map_eq,
      TauCeti.Probability.mgf_id_gammaMeasure hr_pos one_pos ht_lt, div_one]

/-- Analytic exponential generating series representation of the generalized derangement
polynomials $\mathbb{D}_n^{(r)}(x)$ via the moment-generating function of
$Y_r = \sum_{l = 1}^r X_l$ on the sharp domain $r = 0 \lor |x z| < 1$:
$$\sum_{n = 0}^\infty \mathbb{D}_n^{(r)}(x) \frac{z^n}{n!} = e^z \phi_{Y_r}(x z).$$ -/
theorem hasSum_genDerangementPoly_eq_exp_mul_mgf_sum (hindep : iIndepFun X P)
    (hlaw : ∀ l : Fin r, HasLaw (X l) (gammaMeasure 1 1) P) {x z : ℝ}
    (hxz : r = 0 ∨ |x * z| < 1) :
    HasSum (fun n : ℕ ↦ (Polynomial.genDerangementPoly ℝ r n).eval x * z ^ n / (n.factorial : ℝ))
      (Real.exp z * mgf (fun ω ↦ ∑ l : Fin r, X l ω) P (x * z)) := by
  have ht : r = 0 ∨ x * z < 1 := hxz.imp id fun h ↦ (abs_lt.mp h).2
  rw [mgf_sum_eq_rpow_of_hasLaw_gammaMeasure_one_one hindep hlaw ht]
  exact hasSum_genDerangementPoly_mul_pow_div_factorial r hxz

/-- Specialization of `hasSum_genDerangementPoly_eq_exp_mul_mgf_sum` to $|x z| < 1$ uniformly for
all $r \in \mathbb{N}$. -/
theorem hasSum_genDerangementPoly_eq_exp_mul_mgf_sum_of_abs_lt_one (hindep : iIndepFun X P)
    (hlaw : ∀ l : Fin r, HasLaw (X l) (gammaMeasure 1 1) P) {x z : ℝ} (hxz : |x * z| < 1) :
    HasSum (fun n : ℕ ↦ (Polynomial.genDerangementPoly ℝ r n).eval x * z ^ n / (n.factorial : ℝ))
      (Real.exp z * mgf (fun ω ↦ ∑ l : Fin r, X l ω) P (x * z)) :=
  hasSum_genDerangementPoly_eq_exp_mul_mgf_sum hindep hlaw (Or.inr hxz)

/-- `tsum` form of $e^z \phi_{Y_r}(x z) = \sum_{n = 0}^\infty \mathbb{D}_n^{(r)}(x) z^n / n!$ on
$r = 0 \lor |x z| < 1$. -/
theorem exp_mul_mgf_sum_eq_tsum_genDerangementPoly (hindep : iIndepFun X P)
    (hlaw : ∀ l : Fin r, HasLaw (X l) (gammaMeasure 1 1) P) {x z : ℝ}
    (hxz : r = 0 ∨ |x * z| < 1) :
    Real.exp z * mgf (fun ω ↦ ∑ l : Fin r, X l ω) P (x * z) =
      ∑' n : ℕ, (Polynomial.genDerangementPoly ℝ r n).eval x * z ^ n / (n.factorial : ℝ) :=
  (hasSum_genDerangementPoly_eq_exp_mul_mgf_sum hindep hlaw hxz).tsum_eq.symm

/-- The formal moment-generating series of $Y_r = \sum_{l = 1}^r X_l$ equals $(1 - X)^{-r}$ in
$\mathbb{R}\llbracket X \rrbracket$ unconditionally for every $r \in \mathbb{N}$. -/
theorem formalMGFSeries_sum_eq_invOneSubPow (hindep : iIndepFun X P)
    (hlaw : ∀ l : Fin r, HasLaw (X l) (gammaMeasure 1 1) P) :
    formalMGFSeries (fun ω ↦ ∑ l : Fin r, X l ω) P = (PowerSeries.invOneSubPow ℝ r).val := by
  ext k
  rw [coeff_formalMGFSeries, integral_sum_pow_eq_ascFactorial hindep hlaw k]
  rcases r with _ | d
  · rw [PowerSeries.invOneSubPow_zero, Units.val_one]
    rcases k with _ | k <;> simp [Nat.zero_ascFactorial]
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hq : (((d + 1).ascFactorial k : ℚ) * (1 / (k.factorial : ℚ))) =
        ((d + k).choose d : ℚ) := by
      have hcast : ((d + k).choose d : ℚ) * (k.factorial : ℚ) =
          ((d + 1).ascFactorial k : ℚ) := by
        exact_mod_cast choose_add_mul_factorial_eq_ascFactorial_prob d k
      rw [← hcast]
      field_simp [hk0]
    simpa using (congrArg (algebraMap ℚ ℝ) hq)

/-- Unconditional formal exponential generating series identity
$$e^X \cdot \Phi_{Y_r}(x X) = \sum_{n = 0}^\infty \mathbb{D}_n^{(r)}(x) \frac{X^n}{n!}$$
in $\mathbb{R}\llbracket X \rrbracket$, valid for all $r \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem exp_mul_rescale_formalMGFSeries_sum_eq_genDerangementEGF (hindep : iIndepFun X P)
    (hlaw : ∀ l : Fin r, HasLaw (X l) (gammaMeasure 1 1) P) (x : ℝ) :
    PowerSeries.exp ℝ *
        PowerSeries.rescale x (formalMGFSeries (fun ω ↦ ∑ l : Fin r, X l ω) P) =
      PowerSeries.genDerangementEGF r x := by
  rw [formalMGFSeries_sum_eq_invOneSubPow hindep hlaw, ← PowerSeries.genDerangementEGF_def]

end SumGammaOneOne

/-! ### Canonical product-space model for independent $\Gamma(1, 1)$ variables -/

/-- Product probability measure $\bigotimes_{l \in \mathrm{Fin}\ r} \Gamma(1, 1)$ on
$\mathrm{Fin}\ r \to \mathbb{R}$ realizing $r$ independent and identically distributed
$\Gamma(1, 1)$ random variables. -/
noncomputable def gammaOneOnePiMeasure (r : ℕ) : Measure (Fin r → ℝ) :=
  Measure.pi fun _ : Fin r ↦ gammaMeasure 1 1

/-- Definitional unfolding of `ProbabilityTheory.gammaOneOnePiMeasure`. -/
theorem gammaOneOnePiMeasure_def (r : ℕ) :
    gammaOneOnePiMeasure r = Measure.pi fun _ : Fin r ↦ gammaMeasure 1 1 :=
  rfl

/-- `gammaOneOnePiMeasure r` is a probability measure on `Fin r → ℝ` for every
$r \in \mathbb{N}$. -/
instance instIsProbabilityMeasureGammaOneOnePiMeasure (r : ℕ) :
    IsProbabilityMeasure (gammaOneOnePiMeasure r) := by
  rw [gammaOneOnePiMeasure_def]
  infer_instance

/-- The coordinate projections $\omega \mapsto \omega_l$ are mutually independent under
`gammaOneOnePiMeasure r`. -/
theorem iIndepFun_eval_gammaOneOnePiMeasure (r : ℕ) :
    iIndepFun (fun (l : Fin r) (ω : Fin r → ℝ) ↦ ω l) (gammaOneOnePiMeasure r) := by
  rw [gammaOneOnePiMeasure_def]
  exact iIndepFun_pi (X := fun _ : Fin r ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

/-- Each coordinate projection $\omega \mapsto \omega_l$ has law $\Gamma(1, 1)$ under
`gammaOneOnePiMeasure r`. -/
theorem hasLaw_eval_gammaOneOnePiMeasure (r : ℕ) (l : Fin r) :
    HasLaw (fun ω : Fin r → ℝ ↦ ω l) (gammaMeasure 1 1) (gammaOneOnePiMeasure r) := by
  rw [gammaOneOnePiMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin r ↦ gammaMeasure 1 1) l).hasLaw

/-- Concrete non-vacuity and benchmark verification on `gammaOneOnePiMeasure 2` ($r = 2, n = 2$):
simultaneously verifies independence, $\Gamma(1, 1)$ marginals, $\mathbb{E}[(X_0 + X_1)^2] = 6$,
$\mathbb{D}_2^{(2)}(1) = 11$, $d_2^{(2)}(2) = 18$, $\phi_{X_0 + X_1}(1 / 2) = 4$, and convergence
of the analytic generating series at $x = 1, z = 1 / 2$. -/
theorem gammaOneOnePiMeasure_two_benchmark :
    let P2 := gammaOneOnePiMeasure 2
    let X2 : Fin 2 → (Fin 2 → ℝ) → ℝ := fun l ω ↦ ω l
    iIndepFun X2 P2 ∧
      (∀ l : Fin 2, HasLaw (X2 l) (gammaMeasure 1 1) P2) ∧
      (∫ ω, (∑ l : Fin 2, X2 l ω) ^ 2 ∂P2) = 6 ∧
      (Polynomial.genDerangementPoly ℝ 2 2).eval 1 = 11 ∧
      (Polynomial.orderDerangementPoly ℝ 2 2).eval 2 = 18 ∧
      mgf (fun ω ↦ ∑ l : Fin 2, X2 l ω) P2 (1 / 2) = 4 ∧
      HasSum
        (fun n : ℕ ↦ (Polynomial.genDerangementPoly ℝ 2 n).eval 1 * (1 / 2 : ℝ) ^ n /
          (n.factorial : ℝ))
        (Real.exp (1 / 2) * mgf (fun ω ↦ ∑ l : Fin 2, X2 l ω) P2 (1 * (1 / 2))) := by
  have hindep := iIndepFun_eval_gammaOneOnePiMeasure 2
  have hlaw := hasLaw_eval_gammaOneOnePiMeasure 2
  refine ⟨hindep, hlaw, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_sum_pow_eq_ascFactorial hindep hlaw 2]
    norm_num [Nat.ascFactorial]
  · rw [Polynomial.eval_genDerangementPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [Nat.ascFactorial, Nat.choose]
  · rw [Polynomial.eval_orderDerangementPoly_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [Nat.ascFactorial, Nat.choose]
  · rw [mgf_sum_eq_rpow_of_hasLaw_gammaMeasure_one_one hindep hlaw (Or.inr (by norm_num))]
    have hpos : (0 : ℝ) < 1 - (1 / 2 : ℝ) := by norm_num
    rw [show (-(2 : ℕ) : ℝ) = -((2 : ℕ) : ℝ) from rfl, Real.rpow_neg hpos.le, Real.rpow_natCast]
    norm_num
  · exact hasSum_genDerangementPoly_eq_exp_mul_mgf_sum_of_abs_lt_one hindep hlaw (by norm_num)

end ProbabilityTheory

end Papers.arxiv_2402_16160
