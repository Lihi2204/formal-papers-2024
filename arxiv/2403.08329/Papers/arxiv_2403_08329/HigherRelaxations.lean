module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Adrien Le Franc, Victor
   Magron, "Slow convergence of the moment-SOS hierarchy for an elementary polynomial
   optimization problem", arXiv:2403.08329 (v2), https://arxiv.org/abs/2403.08329, DOI:
   https://doi.org/10.1137/24m1645942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08329.Defs

import PaperLib.Analysis.Polynomial.UniformGridBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Polynomial

/-!
# Higher-Order Moment–SOS Relaxations and Step-Threshold Enclosures

Quantitative analysis of higher-order Lasserre moment–sum-of-squares relaxations and exactness step
thresholds $\varepsilon_{d+1}$ for the parameterized univariate parabolic POP studied in Section 3.3
of `arXiv:2403.08329v2`:

1. **Fekete–Markov–Lukács reduction (`exists_sos_decomp_iff_eval_nonneg_Icc`,
   `exists_sos_decomp_X_iff_eval_nonneg_Icc`)**: for $d \ge 1$, $\deg p \le 2d$, and
   $s \in \Sigma[X]_{2(d-1)}$, $p = q + r(1 - X^2) + s(X + (1 - \varepsilon)X^2)$ holds for some
   $q \in \Sigma[X]_{2d}$ and $r \in \Sigma[X]_{2(d-1)}$ iff
   $p(x) - s(x)(x + (1 - \varepsilon)x^2) \ge 0$ on $[-1, 1]$.
2. **Hyperbola enclosure and normalization in $S_d$ (`eval_le_inv_of_ineq`, `inv_le_eval_of_ineq`,
   `eval_zero_eq_one_of_ineq`, `inv_eps_le_eval_neg_one_of_ineq`,
   `mem_unitBoundedSOSSet_of_ineq`)**: enclosure of $s$ by $(1 + (1 - \varepsilon)x)^{-1}$ on
   $[-1, 0)$ and $(0, 1]$, forcing $s(0) = 1$, $\varepsilon^{-1} \le s(-1)$, and
   $s \in \mathrm{unitBoundedSOSSet}\,d$.
3. **Degree-$2d$ power certificates (`paulynomial_ineq_and_exact_of_bounds`,
   `paulynomial_ineq_and_isExactRelaxation`, `paulynomial_one_ineq_and_isExactRelaxation`)**:
   piecewise monotonicity of $(ax - 1)^{2d}(1 + (1 - \varepsilon)x) - 1$ for $a \in [1, 2)$ and
   explicit logarithmic exactness orders on $a \in (1, 2)$ and at $a = 1$.
4. **Uniform-grid Lagrange bound on $S_d$ (`abs_coeff_le_of_mem_unitBoundedSOSSet`,
   `eval_neg_one_le_of_mem_unitBoundedSOSSet`, `bddAbove_eval_neg_one_unitBoundedSOSSet`,
   `exists_isGreatest_eval_neg_one_unitBoundedSOSSet`,
   `sSup_eval_neg_one_unitBoundedSOSSet_le`)**: compact attainment and Sherstov bound
   $\max_{s \in S_d} s(-1) \le 1 + 2d(4e)^{2d}$.
5. **Step-threshold bounds and arbitrarily slow finite convergence
   (`stepThreshold_succ_le_inv_pow`, `stepThreshold_succ_le`, `inv_le_stepThreshold_succ`,
   `stepThreshold_succ_bounds`, `exists_arbitrarily_slow_exact_relaxation`)**:
   $(1 + 2d(4e)^{2d})^{-1} \le \varepsilon_{d+1} \le 4^{-d}$ and arbitrarily large finite
   convergence orders.

## Main declarations

- `exists_sos_decomp_iff_eval_nonneg_Icc`, `exists_sos_decomp_X_iff_eval_nonneg_Icc`.
- `eval_le_inv_of_ineq`, `inv_le_eval_of_ineq`, `eval_zero_eq_one_of_ineq`,
  `inv_eps_le_eval_neg_one_of_ineq`, `mem_unitBoundedSOSSet_of_ineq`.
- `paulynomial_ineq_and_exact_of_bounds`, `paulynomial_ineq_and_isExactRelaxation`,
  `paulynomial_one_ineq_and_isExactRelaxation`.
- `abs_coeff_le_of_mem_unitBoundedSOSSet`, `eval_neg_one_le_of_mem_unitBoundedSOSSet`,
  `bddAbove_eval_neg_one_unitBoundedSOSSet`, `exists_isGreatest_eval_neg_one_unitBoundedSOSSet`,
  `sSup_eval_neg_one_unitBoundedSOSSet_le`.
- `stepThreshold_succ_le_inv_pow`, `stepThreshold_succ_le`, `inv_le_stepThreshold_succ`,
  `stepThreshold_succ_bounds`, `exists_arbitrarily_slow_exact_relaxation`.

## Source correspondence

- `revision_slowuniv3.tex` (Section 3.3):
  - `\label{th:bounds}`: `stepThreshold_succ_le_inv_pow`, `stepThreshold_succ_le`,
    `inv_le_stepThreshold_succ`, `stepThreshold_succ_bounds`,
    `exists_arbitrarily_slow_exact_relaxation`.
  - `\label{sos0}`, `\label{ineq}`: `exists_sos_decomp_iff_eval_nonneg_Icc`,
    `exists_sos_decomp_X_iff_eval_nonneg_Icc`, `eval_le_inv_of_ineq`, `inv_le_eval_of_ineq`,
    `eval_zero_eq_one_of_ineq`, `inv_eps_le_eval_neg_one_of_ineq`.
  - `\label{prop:Paulynomial}`: `paulynomial_ineq_and_exact_of_bounds`,
    `paulynomial_ineq_and_isExactRelaxation`, `paulynomial_one_ineq_and_isExactRelaxation`.
  - `\label{as:poly_s}`, `\label{prop:max_finite}`: `mem_unitBoundedSOSSet_of_ineq`,
    `abs_coeff_le_of_mem_unitBoundedSOSSet`, `eval_neg_one_le_of_mem_unitBoundedSOSSet`,
    `bddAbove_eval_neg_one_unitBoundedSOSSet`, `exists_isGreatest_eval_neg_one_unitBoundedSOSSet`,
    `sSup_eval_neg_one_unitBoundedSOSSet_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_08329

open Polynomial Optimization.SumOfSquares

section MarkovLukacsReduction

/-- **Fekete–Markov–Lukács multiplier reduction**: for $d \ge 1$, $\varepsilon \in \mathbb{R}$,
$p \in \mathbb{R}[X]$ with $\deg p \le 2d$, and $s \in \Sigma[X]_{2(d-1)}$, there exist
$q \in \Sigma[X]_{2d}$ and $r \in \Sigma[X]_{2(d-1)}$ such that
$p = q + r(1 - X^2) + s(X + (1 - \varepsilon)X^2)$ if and only if
$p(x) - s(x)(x + (1 - \varepsilon)x^2) \ge 0$ for all $x \in [-1, 1]$. -/
theorem exists_sos_decomp_iff_eval_nonneg_Icc {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} {p s : ℝ[X]}
    (hp : p.natDegree ≤ 2 * d) (hs : IsIntBoundedSOS ((d : ℤ) - 1) s) :
    (∃ q r : ℝ[X], IsIntBoundedSOS d q ∧ IsIntBoundedSOS ((d : ℤ) - 1) r ∧
      p = q + r * (1 - X ^ 2) + s * (X + C (1 - ε) * X ^ 2)) ↔
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ p.eval x - s.eval x * (x + (1 - ε) * x ^ 2) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, r, hq, hr, rfl⟩ x ⟨hx1, hx2⟩
    have hrew : (q + r * (1 - X ^ 2) + s * (X + C (1 - ε) * X ^ 2)).eval x -
        s.eval x * (x + (1 - ε) * x ^ 2) = q.eval x + r.eval x * (1 - x ^ 2) := by
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C]; ring
    rw [hrew]
    exact add_nonneg (hq.eval_nonneg x) (mul_nonneg (hr.eval_nonneg x) (by nlinarith))
  · intro hineq
    have hs' : IsUniBoundedSOS (d - 1) s := (isIntBoundedSOS_sub_one_of_pos hd).mp hs
    set t : ℝ[X] := p - s * (X + C (1 - ε) * X ^ 2)
    have ht_deg : t.natDegree ≤ 2 * ((d - 1) + 1) := by
      have hmul_deg : (s * (X + C (1 - ε) * X ^ 2)).natDegree ≤ 2 * d := by
        have hsd := hs'.natDegree_le
        have hpd : (X + C (1 - ε) * X ^ 2).natDegree ≤ 2 := by
          rw [← parabolaConstraintPoly_def]; exact natDegree_parabolaConstraintPoly_le ε
        exact natDegree_mul_le.trans (by omega)
      have hsub_deg : t.natDegree ≤ 2 * d := (natDegree_sub_le p _).trans (max_le hp hmul_deg)
      omega
    have ht_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ t.eval x := fun x hx ↦ by
      rw [show t.eval x = p.eval x - s.eval x * (x + (1 - ε) * x ^ 2) by simp [t]]
      exact hineq x hx
    have ht_cone : t ∈ intervalSOSCone (-1) 1 (2 * ((d - 1) + 1)) :=
      (mem_intervalSOSCone_iff (by norm_num : (-1 : ℝ) < 1)).mpr ⟨ht_deg, ht_nonneg⟩
    rcases (mem_intervalSOSCone_two_mul_succ_iff (-1) 1 (d - 1) t).mp ht_cone with
      ⟨q, r, hq, hr, ht_eq⟩
    have hq_int : IsIntBoundedSOS d q :=
      (isIntBoundedSOS_natCast d q).mpr (by rwa [show d - 1 + 1 = d by omega] at hq)
    refine ⟨q, r, hq_int, (isIntBoundedSOS_sub_one_of_pos hd).mpr hr, ?_⟩
    have hfac : (X - C (-1 : ℝ)) * (C (1 : ℝ) - X) * r = r * (1 - X ^ 2) := by
      simp only [map_neg, map_one]; ring
    calc
      p = t + s * (X + C (1 - ε) * X ^ 2) := by simp [t]
      _ = q + r * (1 - X ^ 2) + s * (X + C (1 - ε) * X ^ 2) := by rw [ht_eq, hfac]

/-- **Fekete–Markov–Lukács reduction for $p = X$**: for $d \ge 1$, $\varepsilon \in \mathbb{R}$,
and $s \in \Sigma[X]_{2(d-1)}$, there exist $q \in \Sigma[X]_{2d}$ and $r \in \Sigma[X]_{2(d-1)}$
satisfying $X = q + r(1 - X^2) + s(X + (1 - \varepsilon)X^2)$ if and only if
$x - s(x)(x + (1 - \varepsilon)x^2) \ge 0$ for all $x \in [-1, 1]$. -/
theorem exists_sos_decomp_X_iff_eval_nonneg_Icc {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} {s : ℝ[X]}
    (hs : IsIntBoundedSOS ((d : ℤ) - 1) s) :
    (∃ q r : ℝ[X], IsIntBoundedSOS d q ∧ IsIntBoundedSOS ((d : ℤ) - 1) r ∧
      X = q + r * (1 - X ^ 2) + s * (X + C (1 - ε) * X ^ 2)) ↔
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ x - s.eval x * (x + (1 - ε) * x ^ 2) := by
  have hX_deg : (X : ℝ[X]).natDegree ≤ 2 * d := by rw [natDegree_X]; omega
  simpa only [eval_X] using exists_sos_decomp_iff_eval_nonneg_Icc hd hX_deg hs

end MarkovLukacsReduction

section HyperbolaEnclosure

/-- **Upper hyperbola bound on $(0, 1]$**: if $\varepsilon \in (0, 1]$ and $s \in \mathbb{R}[X]$
satisfies $x - s(x)(x + (1 - \varepsilon)x^2) \ge 0$ for all $x \in [-1, 1]$, then
$s(x) \le (1 + (1 - \varepsilon)x)^{-1}$ for all $x \in (0, 1]$. -/
theorem eval_le_inv_of_ineq {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) {s : ℝ[X]}
    (hineq : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ x - s.eval x * (x + (1 - ε) * x ^ 2)) :
    ∀ x ∈ Set.Ioc 0 1, s.eval x ≤ (1 + (1 - ε) * x)⁻¹ := by
  rintro x ⟨hx0, hx1⟩
  have h0 := hineq x ⟨by linarith, hx1⟩
  have hmul_le : s.eval x * (1 + (1 - ε) * x) ≤ 1 := by
    by_contra hlt; push Not at hlt
    have hfac : x - s.eval x * (x + (1 - ε) * x ^ 2) =
        x * (1 - s.eval x * (1 + (1 - ε) * x)) := by ring
    rw [hfac] at h0
    linarith [mul_neg_of_pos_of_neg hx0 (by linarith : 1 - s.eval x * (1 + (1 - ε) * x) < 0)]
  have hden_pos : 0 < 1 + (1 - ε) * x := by nlinarith [hε.2]
  calc
    s.eval x = s.eval x * (1 + (1 - ε) * x) * (1 + (1 - ε) * x)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hden_pos.ne', mul_one]
    _ ≤ 1 * (1 + (1 - ε) * x)⁻¹ :=
      mul_le_mul_of_nonneg_right hmul_le (inv_nonneg.mpr hden_pos.le)
    _ = (1 + (1 - ε) * x)⁻¹ := one_mul _

/-- **Lower hyperbola bound on $[-1, 0)$**: if $\varepsilon \in (0, 1]$ and $s \in \mathbb{R}[X]$
satisfies $x - s(x)(x + (1 - \varepsilon)x^2) \ge 0$ for all $x \in [-1, 1]$, then
$(1 + (1 - \varepsilon)x)^{-1} \le s(x)$ for all $x \in [-1, 0)$. -/
theorem inv_le_eval_of_ineq {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) {s : ℝ[X]}
    (hineq : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ x - s.eval x * (x + (1 - ε) * x ^ 2)) :
    ∀ x ∈ Set.Ico (-1) 0, (1 + (1 - ε) * x)⁻¹ ≤ s.eval x := by
  rintro x ⟨hx1, hx0⟩
  have h0 := hineq x ⟨hx1, by linarith⟩
  have hmul_ge : 1 ≤ s.eval x * (1 + (1 - ε) * x) := by
    by_contra hlt; push Not at hlt
    have hfac : x - s.eval x * (x + (1 - ε) * x ^ 2) =
        x * (1 - s.eval x * (1 + (1 - ε) * x)) := by ring
    rw [hfac] at h0
    linarith [mul_neg_of_neg_of_pos hx0 (by linarith : 0 < 1 - s.eval x * (1 + (1 - ε) * x))]
  have hden_pos : 0 < 1 + (1 - ε) * x := by linarith [mul_pos (neg_pos.mpr hx0) hε.1]
  calc
    (1 + (1 - ε) * x)⁻¹ = 1 * (1 + (1 - ε) * x)⁻¹ := (one_mul _).symm
    _ ≤ s.eval x * (1 + (1 - ε) * x) * (1 + (1 - ε) * x)⁻¹ :=
      mul_le_mul_of_nonneg_right hmul_ge (inv_nonneg.mpr hden_pos.le)
    _ = s.eval x := by rw [mul_assoc, mul_inv_cancel₀ hden_pos.ne', mul_one]

/-- **Origin normalization $s(0) = 1$**: if $\varepsilon \in (0, 1]$ and $s \in \mathbb{R}[X]$
satisfies $x - s(x)(x + (1 - \varepsilon)x^2) \ge 0$ for all $x \in [-1, 1]$, then $s(0) = 1$. -/
theorem eval_zero_eq_one_of_ineq {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) {s : ℝ[X]}
    (hineq : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ x - s.eval x * (x + (1 - ε) * x ^ 2)) :
    s.eval 0 = 1 := by
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    convert h1.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext n; simp only [u, Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioc (0 : ℝ) 1 := fun n ↦
    ⟨by dsimp only [u]; positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hinv_cont : ContinuousAt (fun x : ℝ ↦ (1 + (1 - ε) * x)⁻¹) 0 :=
    ContinuousAt.inv₀ (by fun_prop) (by norm_num)
  have hle : s.eval 0 ≤ (1 + (1 - ε) * 0)⁻¹ :=
    le_of_tendsto_of_tendsto (s.continuous.continuousAt.tendsto.comp hu_tendsto)
      (hinv_cont.tendsto.comp hu_tendsto)
      (Filter.Eventually.of_forall fun n ↦ eval_le_inv_of_ineq hε hineq (u n) (hu_mem n))
  have hneg_tendsto : Filter.Tendsto (fun n ↦ -u n) Filter.atTop (nhds 0) := by
    simpa using hu_tendsto.neg
  have hge : (1 + (1 - ε) * 0)⁻¹ ≤ s.eval 0 :=
    le_of_tendsto_of_tendsto (hinv_cont.tendsto.comp hneg_tendsto)
      (s.continuous.continuousAt.tendsto.comp hneg_tendsto)
      (Filter.Eventually.of_forall fun n ↦ inv_le_eval_of_ineq hε hineq (-u n)
        ⟨by linarith [(hu_mem n).2], by linarith [(hu_mem n).1]⟩)
  have hval : (1 + (1 - ε) * 0)⁻¹ = (1 : ℝ) := by norm_num
  rw [hval] at hle hge
  exact le_antisymm hle hge

/-- **Left-endpoint blowup $\varepsilon^{-1} \le s(-1)$**: if $\varepsilon \in (0, 1]$ and
$s \in \mathbb{R}[X]$ satisfies $x - s(x)(x + (1 - \varepsilon)x^2) \ge 0$ for all $x \in [-1, 1]$,
then $\varepsilon^{-1} \le s(-1)$. -/
theorem inv_eps_le_eval_neg_one_of_ineq {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) {s : ℝ[X]}
    (hineq : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ x - s.eval x * (x + (1 - ε) * x ^ 2)) :
    ε⁻¹ ≤ s.eval (-1) := by
  have h := inv_le_eval_of_ineq hε hineq (-1) ⟨le_rfl, by norm_num⟩
  rwa [show 1 + (1 - ε) * (-1 : ℝ) = ε by ring] at h

/-- **Membership in $S_d$ from the residual inequality**: if $\varepsilon \in (0, 1]$ and
`IsUniBoundedSOS d s` satisfies $x - s(x)(x + (1 - \varepsilon)x^2) \ge 0$ on $[-1, 1]$, then
$s \in \mathrm{unitBoundedSOSSet}\,d$. -/
theorem mem_unitBoundedSOSSet_of_ineq {d : ℕ} {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) {s : ℝ[X]}
    (hs : IsUniBoundedSOS d s)
    (hineq : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ x - s.eval x * (x + (1 - ε) * x ^ 2)) :
    s ∈ unitBoundedSOSSet d := by
  rw [mem_unitBoundedSOSSet_iff]
  refine ⟨hs.natDegree_le, eval_zero_eq_one_of_ineq hε hineq, ?_, hs.eval_nonneg⟩
  rintro x ⟨hx0, hx1⟩
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [eval_zero_eq_one_of_ineq hε hineq]
  · exact (eval_le_inv_of_ineq hε hineq x ⟨hx_pos, hx1⟩).trans
      (inv_le_one_of_one_le₀ (by nlinarith [hε.2]))

end HyperbolaEnclosure

section PaulynomialExactness

private def paulynomialAuxFun (a z : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  (a * x - 1) ^ (2 * d) * (1 + z * x) - 1

private lemma hasDerivAt_paulynomialAuxFun {a z : ℝ} (ha : 0 < a) (hz : 0 < z) {d : ℕ}
    (hd : 1 ≤ d) (x : ℝ) :
    let x₀ := (z - 2 * (d : ℝ) * a) / (z * a * (2 * (d : ℝ) + 1))
    HasDerivAt (paulynomialAuxFun a z d)
      ((a * x - 1) ^ (2 * d - 1) * (z * a * (2 * (d : ℝ) + 1) * (x - x₀))) x := by
  intro x₀
  have hD_pos : 0 < z * a * (2 * (d : ℝ) + 1) := by positivity
  have hlin1 : HasDerivAt (fun t : ℝ ↦ a * t - 1) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).sub_const 1
  have hlin2 : HasDerivAt (fun t : ℝ ↦ 1 + z * t) z x := by
    simpa using ((hasDerivAt_id x).const_mul z).const_add 1
  have hraw : HasDerivAt (paulynomialAuxFun a z d)
      ((((2 * d : ℕ) : ℝ) * (a * x - 1) ^ (2 * d - 1) * a) * (1 + z * x) +
        (a * x - 1) ^ (2 * d) * z) x := ((hlin1.pow (2 * d)).mul hlin2).sub_const 1
  have hpow_succ : (a * x - 1) ^ (2 * d) = (a * x - 1) ^ (2 * d - 1) * (a * x - 1) := by
    conv_lhs => rw [show 2 * d = (2 * d - 1) + 1 by omega, pow_succ]
  have hx₀_mul : z * a * (2 * (d : ℝ) + 1) * x₀ = z - 2 * (d : ℝ) * a :=
    mul_div_cancel₀ _ hD_pos.ne'
  convert hraw using 1
  rw [hpow_succ, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination (a * x - 1) ^ (2 * d - 1) * (-hx₀_mul)

private lemma odd_pow_nonpos_of_nonpos {u : ℝ} (hu : u ≤ 0) {d : ℕ} (hd : 1 ≤ d) :
    u ^ (2 * d - 1) ≤ 0 := by
  rw [show 2 * d - 1 = 2 * (d - 1) + 1 by omega, pow_succ, pow_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hu

private lemma paulynomialAuxFun_piecewise_mono {a z : ℝ} (ha : 1 ≤ a) (hz0 : 0 < z) (hz1 : z < 1)
    {d : ℕ} (hd : 1 ≤ d) :
    let x₀ := (z - 2 * (d : ℝ) * a) / (z * a * (2 * (d : ℝ) + 1))
    x₀ < 0 ∧
      MonotoneOn (paulynomialAuxFun a z d) (Set.Iic x₀) ∧
      AntitoneOn (paulynomialAuxFun a z d) (Set.Icc x₀ a⁻¹) ∧
      MonotoneOn (paulynomialAuxFun a z d) (Set.Ici a⁻¹) := by
  intro x₀
  have ha_pos : 0 < a := by linarith
  have hD_pos : 0 < z * a * (2 * (d : ℝ) + 1) := by positivity
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hx₀_neg : x₀ < 0 := div_neg_of_neg_of_pos (by nlinarith) hD_pos
  have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
  have hf := hasDerivAt_paulynomialAuxFun ha_pos hz0 hd
  refine ⟨hx₀_neg, ?_, ?_, ?_⟩
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic x₀)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ ?_
    have hx_le : x ≤ x₀ := interior_subset hx
    have hmul : a * x ≤ a * a⁻¹ :=
      mul_le_mul_of_nonneg_left (hx_le.trans (hx₀_neg.trans ha_inv_pos).le) ha_pos.le
    rw [mul_inv_cancel₀ ha_pos.ne'] at hmul
    exact mul_nonneg_of_nonpos_of_nonpos (odd_pow_nonpos_of_nonpos (by linarith) hd)
      (mul_nonpos_of_nonneg_of_nonpos hD_pos.le (sub_nonpos.mpr hx_le))
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x₀ a⁻¹)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ ?_
    rcases interior_subset hx with ⟨hx_ge, hx_le⟩
    have hmul : a * x ≤ a * a⁻¹ := mul_le_mul_of_nonneg_left hx_le ha_pos.le
    rw [mul_inv_cancel₀ ha_pos.ne'] at hmul
    exact mul_nonpos_of_nonpos_of_nonneg (odd_pow_nonpos_of_nonpos (by linarith) hd)
      (mul_nonneg hD_pos.le (sub_nonneg.mpr hx_ge))
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a⁻¹)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ ?_
    have hx_ge : a⁻¹ ≤ x := interior_subset hx
    have hmul : a * a⁻¹ ≤ a * x := mul_le_mul_of_nonneg_left hx_ge ha_pos.le
    rw [mul_inv_cancel₀ ha_pos.ne'] at hmul
    exact mul_nonneg (pow_nonneg (by linarith) _)
      (mul_nonneg hD_pos.le (sub_nonneg.mpr ((hx₀_neg.trans ha_inv_pos).le.trans hx_ge)))

private lemma isIntBoundedSOS_paulynomial (a : ℝ) (d : ℕ) :
    IsIntBoundedSOS (((d + 1 : ℕ) : ℤ) - 1) ((C a * X - 1) ^ (2 * d)) := by
  rw [show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by omega, isIntBoundedSOS_natCast, pow_mul']
  have hlin : (C a * X - 1 : ℝ[X]).natDegree ≤ 1 := by compute_degree
  exact IsUniBoundedSOS.sq (natDegree_pow_le.trans ((Nat.mul_le_mul_left d hlin).trans (by omega)))

/-- **Multiplicative-bound certificate for `(C a * X - 1) ^ (2 * d)`**: if $\varepsilon \in (0, 1]$,
$a \in [1, 2)$, $1 \le \varepsilon(1 + a)^{2d}$, and $(a - 1)^{2d}(2 - \varepsilon) \le 1$, then
$s = (aX - 1)^{2d}$ satisfies $x - s(x)(x + (1 - \varepsilon)x^2) \ge 0$ on $[-1, 1]$,
$X \in \mathcal{M}(S_\varepsilon)_{2(d+1)}$, $(aX - 1)^{2d}$ extends to a tuple in
`stepFeasibleSet (d + 1)`, and `IsExactRelaxation (d + 1) ε` holds. -/
theorem paulynomial_ineq_and_exact_of_bounds {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) {a : ℝ}
    (ha : a ∈ Set.Ico 1 2) {d : ℕ} (h1 : 1 ≤ ε * (1 + a) ^ (2 * d))
    (h2 : (a - 1) ^ (2 * d) * (2 - ε) ≤ 1) :
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ x - ((C a * X - 1) ^ (2 * d)).eval x * (x + (1 - ε) * x ^ 2)) ∧
    X ∈ truncatedQuadraticModule (univConstraintSet ε) (d + 1) ∧
    (∃ q r, (ε, q, r, (C a * X - 1) ^ (2 * d)) ∈ stepFeasibleSet (d + 1)) ∧
    IsExactRelaxation (d + 1) ε := by
  have hineq : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ x - ((C a * X - 1) ^ (2 * d)).eval x * (x + (1 - ε) * x ^ 2) := by
    rintro x ⟨hx1, hx2⟩
    rw [show ((C a * X - 1 : ℝ[X]) ^ (2 * d)).eval x = (a * x - 1) ^ (2 * d) by simp]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hε_eq : ε = 1 := by norm_num at h1; linarith [hε.2]
      subst hε_eq; norm_num
    · rcases eq_or_lt_of_le hε.2 with rfl | hε_lt
      · rw [show x - (a * x - 1) ^ (2 * d) * (x + (1 - 1) * x ^ 2) =
            -x * ((a * x - 1) ^ (2 * d) - 1) by ring]
        rcases le_total x 0 with hx0 | hx0
        · have hge1 : 1 ≤ 1 - a * x := by nlinarith [ha.1]
          have hpow : 1 ≤ (a * x - 1) ^ (2 * d) := by
            rw [show a * x - 1 = -(1 - a * x) by ring, pow_mul, neg_sq]
            exact one_le_pow₀ (by nlinarith)
          nlinarith
        · have habs : |a * x - 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
          have hpow : (a * x - 1) ^ (2 * d) ≤ 1 := by
            rw [pow_mul, ← sq_abs]
            exact pow_le_one₀ (by positivity) (by nlinarith [abs_nonneg (a * x - 1)])
          nlinarith
      · set z : ℝ := 1 - ε
        obtain ⟨hx₀_neg, hmono_left, hanti_mid, hmono_right⟩ :=
          paulynomialAuxFun_piecewise_mono ha.1 (sub_pos.mpr hε_lt) (by linarith [hε.1]) hd
        set x₀ : ℝ := (z - 2 * (d : ℝ) * a) / (z * a * (2 * (d : ℝ) + 1))
        have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr (by linarith [ha.1])
        have ha_inv_le_one : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha.1
        have hf0 : paulynomialAuxFun a z d 0 = 0 := by simp [paulynomialAuxFun, pow_mul]
        have hf_neg1 : 0 ≤ paulynomialAuxFun a z d (-1) := by
          have heq : paulynomialAuxFun a z d (-1) = ε * (1 + a) ^ (2 * d) - 1 := by
            dsimp only [paulynomialAuxFun, z]
            rw [show (a * (-1) - 1) ^ (2 * d) = (1 + a) ^ (2 * d) by
              rw [pow_mul, pow_mul]; congr 1; ring]
            ring
          linarith
        have hf1 : paulynomialAuxFun a z d 1 ≤ 0 := by
          have heq : paulynomialAuxFun a z d 1 = (a - 1) ^ (2 * d) * (2 - ε) - 1 := by
            dsimp only [paulynomialAuxFun, z]; ring
          linarith
        rw [show x - (a * x - 1) ^ (2 * d) * (x + (1 - ε) * x ^ 2) =
            -x * paulynomialAuxFun a z d x by dsimp only [paulynomialAuxFun, z]; ring]
        rcases le_total x 0 with hx0 | hx0
        · have hfx_nonneg : 0 ≤ paulynomialAuxFun a z d x := by
            rcases le_total x x₀ with hxx₀ | hx₀x
            · exact hf_neg1.trans (hmono_left (hx1.trans hxx₀) hxx₀ hx1)
            · exact hf0 ▸ hanti_mid ⟨hx₀x, hx0.trans ha_inv_pos.le⟩
                ⟨hx₀_neg.le, ha_inv_pos.le⟩ hx0
          nlinarith
        · have hfx_nonpos : paulynomialAuxFun a z d x ≤ 0 := by
            rcases le_total x a⁻¹ with hxa | hax
            · exact (hanti_mid ⟨hx₀_neg.le, ha_inv_pos.le⟩
                ⟨hx₀_neg.le.trans hx0, hxa⟩ hx0).trans_eq hf0
            · exact (hmono_right hax ha_inv_le_one hx2).trans hf1
          nlinarith
  have hs := isIntBoundedSOS_paulynomial a d
  obtain ⟨q, r, hq, hr, hEq⟩ :=
    (exists_sos_decomp_X_iff_eval_nonneg_Icc (by omega : 1 ≤ d + 1) hs).mpr hineq
  have hmem_qm : X ∈ truncatedQuadraticModule (univConstraintSet ε) (d + 1) :=
    mem_truncatedQuadraticModule_univConstraintSet_iff.mpr
      ⟨q, r, (C a * X - 1) ^ (2 * d), hq, hr, hs, hEq⟩
  have hstep : (ε, q, r, (C a * X - 1) ^ (2 * d)) ∈ stepFeasibleSet (d + 1) :=
    mem_stepFeasibleSet_iff.mpr ⟨⟨hε.1.le, hε.2⟩, hq, hr, hs, hEq⟩
  have hexact : IsExactRelaxation (d + 1) ε := by
    refine isExactRelaxation_of_mem_sosFeasibleSet (by omega : 1 ≤ d + 1)
      (q := q) (r := r) (s := (C a * X - 1) ^ (2 * d)) ?_
    rw [mem_sosFeasibleSet_iff, univOptVal_eq_zero hε.1, map_zero, sub_zero]
    exact ⟨hq, hr, hs, hEq⟩
  exact ⟨hineq, hmem_qm, ⟨q, r, hstep⟩, hexact⟩

/-- **Logarithmic degree bound for `(C a * X - 1) ^ (2 * d)` on $a \in (1, 2)$**: for
$\varepsilon \in (0, 1]$ and $a \in (1, 2)$, the integer
$d = \bigl\lceil \max\bigl(\frac{\log(\varepsilon^{-1})}{2\log(1 + a)},
\frac{\log((2 - \varepsilon)^{-1})}{2\log(a - 1)}\bigr)\bigr\rceil$ is the least natural number at
least both logarithmic ratios, $(aX - 1)^{2d}$ satisfies the univariate residual inequality on
$[-1, 1]$, and `IsExactRelaxation (d + 1) ε` holds. -/
theorem paulynomial_ineq_and_isExactRelaxation {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) {a : ℝ}
    (ha : a ∈ Set.Ioo 1 2) :
    let d := Nat.ceil (max (Real.log ε⁻¹ / (2 * Real.log (1 + a)))
      (Real.log (2 - ε)⁻¹ / (2 * Real.log (a - 1))))
    IsLeast {k : ℕ | Real.log ε⁻¹ / (2 * Real.log (1 + a)) ≤ k ∧
        Real.log (2 - ε)⁻¹ / (2 * Real.log (a - 1)) ≤ k} d ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        0 ≤ x - ((C a * X - 1) ^ (2 * d)).eval x * (x + (1 - ε) * x ^ 2)) ∧
      IsExactRelaxation (d + 1) ε := by
  intro d
  set B₁ : ℝ := Real.log ε⁻¹ / (2 * Real.log (1 + a))
  set B₂ : ℝ := Real.log (2 - ε)⁻¹ / (2 * Real.log (a - 1))
  have hlog_1a_pos : 0 < 2 * Real.log (1 + a) := mul_pos two_pos (Real.log_pos (by linarith [ha.1]))
  have ha1_pos : 0 < a - 1 := sub_pos.mpr ha.1
  have hlog_a1_neg : 2 * Real.log (a - 1) < 0 :=
    mul_neg_of_pos_of_neg two_pos (Real.log_neg ha1_pos (by linarith [ha.2]))
  have hd_mem : B₁ ≤ (d : ℝ) ∧ B₂ ≤ (d : ℝ) := max_le_iff.mp (Nat.le_ceil _)
  have hisLeast : IsLeast {k : ℕ | B₁ ≤ (k : ℝ) ∧ B₂ ≤ (k : ℝ)} d :=
    ⟨hd_mem, fun _ hk ↦ Nat.ceil_le.mpr (max_le hk.1 hk.2)⟩
  have h1 : 1 ≤ ε * (1 + a) ^ (2 * d) := by
    have hlog_le : Real.log ε⁻¹ ≤ Real.log ((1 + a) ^ (2 * d)) := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      linarith [(div_le_iff₀ hlog_1a_pos).mp hd_mem.1]
    have hinv_le : ε⁻¹ ≤ (1 + a) ^ (2 * d) :=
      (Real.log_le_log_iff (inv_pos.mpr hε.1) (pow_pos (by linarith [ha.1]) _)).mp hlog_le
    calc
      (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.1.ne').symm
      _ ≤ ε * (1 + a) ^ (2 * d) := mul_le_mul_of_nonneg_left hinv_le hε.1.le
  have h2 : (a - 1) ^ (2 * d) * (2 - ε) ≤ 1 := by
    have h2ε_pos : 0 < 2 - ε := by linarith [hε.2]
    have hlog_le : Real.log ((a - 1) ^ (2 * d)) ≤ Real.log (2 - ε)⁻¹ := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      linarith [(div_le_iff_of_neg hlog_a1_neg).mp hd_mem.2]
    have hpow_le : (a - 1) ^ (2 * d) ≤ (2 - ε)⁻¹ :=
      (Real.log_le_log_iff (pow_pos ha1_pos _) (inv_pos.mpr h2ε_pos)).mp hlog_le
    calc
      (a - 1) ^ (2 * d) * (2 - ε) ≤ (2 - ε)⁻¹ * (2 - ε) :=
        mul_le_mul_of_nonneg_right hpow_le h2ε_pos.le
      _ = 1 := inv_mul_cancel₀ h2ε_pos.ne'
  obtain ⟨hineq, _, _, hexact⟩ :=
    paulynomial_ineq_and_exact_of_bounds hε ⟨ha.1.le, ha.2⟩ h1 h2
  exact ⟨hisLeast, hineq, hexact⟩

/-- **Specialization of `(aX - 1)^{2d}` at $a = 1$**: for $\varepsilon \in (0, 1]$ and
$d = \bigl\lceil \frac{\log(\varepsilon^{-1})}{2\log 2} \bigr\rceil$, the polynomial $(X - 1)^{2d}$
satisfies $x - (x - 1)^{2d}(x + (1 - \varepsilon)x^2) \ge 0$ on $[-1, 1]$,
$X \in \mathcal{M}(S_\varepsilon)_{2(d+1)}$, and `IsExactRelaxation (d + 1) ε` holds. -/
theorem paulynomial_one_ineq_and_isExactRelaxation {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    let d := Nat.ceil (Real.log ε⁻¹ / (2 * Real.log 2))
    (∀ x ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ x - ((X - 1 : ℝ[X]) ^ (2 * d)).eval x * (x + (1 - ε) * x ^ 2)) ∧
    X ∈ truncatedQuadraticModule (univConstraintSet ε) (d + 1) ∧
    IsExactRelaxation (d + 1) ε := by
  intro d
  have hlog2_pos : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  have hd_ge : Real.log ε⁻¹ / (2 * Real.log 2) ≤ (d : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ ε * (1 + (1 : ℝ)) ^ (2 * d) := by
    have hlog_le : Real.log ε⁻¹ ≤ Real.log ((2 : ℝ) ^ (2 * d)) := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      linarith [(div_le_iff₀ hlog2_pos).mp hd_ge]
    have hinv_le : ε⁻¹ ≤ (2 : ℝ) ^ (2 * d) :=
      (Real.log_le_log_iff (inv_pos.mpr hε.1) (by positivity)).mp hlog_le
    rw [show (1 + (1 : ℝ)) = 2 by norm_num]
    calc
      (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.1.ne').symm
      _ ≤ ε * (2 : ℝ) ^ (2 * d) := mul_le_mul_of_nonneg_left hinv_le hε.1.le
  have h2 : ((1 : ℝ) - 1) ^ (2 * d) * (2 - ε) ≤ 1 := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
    · have hε1 : ε = 1 := by rw [hd0, pow_zero, mul_one] at h1; linarith [hε.2]
      rw [hd0, hε1]; norm_num
    · rw [sub_self, zero_pow (by omega), zero_mul]; norm_num
  obtain ⟨hineq, hmem_qm, _, hexact⟩ :=
    paulynomial_ineq_and_exact_of_bounds hε ⟨le_rfl, one_lt_two⟩ h1 h2
  exact ⟨by simpa only [map_one, one_mul] using hineq, hmem_qm, hexact⟩

end PaulynomialExactness

section UnitBoundedSOSMax

/-- **Individual coefficient bound on $S_d$**: every $s \in \mathrm{unitBoundedSOSSet}\,d$
satisfies $|s_k| \le (4e)^{2d}$ for all $k \in \mathbb{N}$. -/
theorem abs_coeff_le_of_mem_unitBoundedSOSSet (d : ℕ) {s : ℝ[X]} (hs : s ∈ unitBoundedSOSSet d)
    (k : ℕ) : |s.coeff k| ≤ (4 * Real.exp 1) ^ (2 * d) := by
  rcases mem_unitBoundedSOSSet_iff.mp hs with ⟨hdeg, _, hle1, hnn⟩
  have hbound := Polynomial.abs_coeff_le_of_abs_eval_Icc_zero_one_le hdeg (M := 1)
    (fun x hx ↦ abs_le.mpr ⟨by linarith [hnn x], hle1 x hx⟩) k
  rwa [mul_one] at hbound

/-- **Left-endpoint upper bound on $S_d$**: every $s \in \mathrm{unitBoundedSOSSet}\,d$ satisfies
$s(-1) \le 1 + 2d(4e)^{2d}$. -/
theorem eval_neg_one_le_of_mem_unitBoundedSOSSet (d : ℕ) {s : ℝ[X]}
    (hs : s ∈ unitBoundedSOSSet d) :
    s.eval (-1) ≤ 1 + 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d) := by
  rcases mem_unitBoundedSOSSet_iff.mp hs with ⟨hdeg, h0, _, _⟩
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (-1), Finset.sum_range_succ']
  have hc0 : s.coeff 0 * (-1 : ℝ) ^ 0 = 1 := by rw [pow_zero, mul_one, coeff_zero_eq_eval_zero, h0]
  have htail : ∑ k ∈ Finset.range (2 * d), s.coeff (k + 1) * (-1 : ℝ) ^ (k + 1) ≤
      2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d) := by
    calc
      ∑ k ∈ Finset.range (2 * d), s.coeff (k + 1) * (-1 : ℝ) ^ (k + 1)
          ≤ ∑ k ∈ Finset.range (2 * d), |s.coeff (k + 1) * (-1 : ℝ) ^ (k + 1)| :=
        Finset.sum_le_sum fun k _ ↦ le_abs_self _
      _ = ∑ k ∈ Finset.range (2 * d), |s.coeff (k + 1)| :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      _ ≤ ∑ _k ∈ Finset.range (2 * d), (4 * Real.exp 1) ^ (2 * d) :=
        Finset.sum_le_sum fun k _ ↦ abs_coeff_le_of_mem_unitBoundedSOSSet d hs (k + 1)
      _ = 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Upper boundedness of $\{s(-1) : s \in S_d\}$ in $\mathbb{R}$. -/
theorem bddAbove_eval_neg_one_unitBoundedSOSSet (d : ℕ) :
    BddAbove ((fun p : ℝ[X] ↦ p.eval (-1)) '' unitBoundedSOSSet d) :=
  ⟨1 + 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d),
    by rintro _ ⟨s, hs, rfl⟩; exact eval_neg_one_le_of_mem_unitBoundedSOSSet d hs⟩

private noncomputable def polyOfCoeffVec (d : ℕ) (c : Fin (2 * d + 1) → ℝ) : ℝ[X] :=
  ∑ k : Fin (2 * d + 1), monomial k.1 (c k)

private lemma natDegree_polyOfCoeffVec_le (d : ℕ) (c : Fin (2 * d + 1) → ℝ) :
    (polyOfCoeffVec d c).natDegree ≤ 2 * d := by
  refine (natDegree_sum_le Finset.univ fun k : Fin (2 * d + 1) ↦ monomial k.1 (c k)).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun k _ ↦ (natDegree_monomial_le (c k)).trans (Nat.le_of_lt_succ k.2)⟩

private lemma polyOfCoeffVec_coeff {d : ℕ} {s : ℝ[X]} (hs : s.natDegree ≤ 2 * d) :
    polyOfCoeffVec d (fun k : Fin (2 * d + 1) ↦ s.coeff k.1) = s := by
  rw [polyOfCoeffVec, Fin.sum_univ_eq_sum_range (fun k ↦ monomial k (s.coeff k)) (2 * d + 1)]
  exact (s.as_sum_range' (2 * d + 1) (Nat.lt_succ_of_le hs)).symm

private lemma continuous_eval_polyOfCoeffVec (d : ℕ) (x : ℝ) :
    Continuous fun c : Fin (2 * d + 1) → ℝ ↦ (polyOfCoeffVec d c).eval x := by
  have hEq : (fun c : Fin (2 * d + 1) → ℝ ↦ (polyOfCoeffVec d c).eval x) =
      fun c ↦ ∑ k : Fin (2 * d + 1), c k * x ^ k.1 := by
    ext c
    change evalRingHom x (∑ k : Fin (2 * d + 1), monomial k.1 (c k)) = _
    rw [map_sum]; simp
  rw [hEq]; fun_prop

/-- **Attainment of $\max_{s \in S_d} s(-1)$**: for every $d \in \mathbb{N}$, there exists
$s \in \mathrm{unitBoundedSOSSet}\,d$ maximizing $p \mapsto p(-1)$ over `unitBoundedSOSSet d`. -/
theorem exists_isGreatest_eval_neg_one_unitBoundedSOSSet (d : ℕ) :
    ∃ s ∈ unitBoundedSOSSet d,
      IsGreatest ((fun p : ℝ[X] ↦ p.eval (-1)) '' unitBoundedSOSSet d) (s.eval (-1)) := by
  let B : ℝ := (4 * Real.exp 1) ^ (2 * d)
  let box : Set (Fin (2 * d + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-B) B
  let C : Set (Fin (2 * d + 1) → ℝ) :=
    {c | (polyOfCoeffVec d c).eval 0 = 1} ∩
      ({c | ∀ x ∈ Set.Icc (0 : ℝ) 1, (polyOfCoeffVec d c).eval x ≤ 1} ∩
        {c | ∀ x : ℝ, 0 ≤ (polyOfCoeffVec d c).eval x})
  have hC_closed : IsClosed C := by
    refine (isClosed_eq (continuous_eval_polyOfCoeffVec d 0) continuous_const).inter ?_
    have hIcc : {c : Fin (2 * d + 1) → ℝ |
        ∀ x ∈ Set.Icc (0 : ℝ) 1, (polyOfCoeffVec d c).eval x ≤ 1} =
        ⋂ x ∈ Set.Icc (0 : ℝ) 1, {c | (polyOfCoeffVec d c).eval x ≤ 1} := by ext c; simp
    have hall : {c : Fin (2 * d + 1) → ℝ | ∀ x : ℝ, 0 ≤ (polyOfCoeffVec d c).eval x} =
        ⋂ x : ℝ, {c | 0 ≤ (polyOfCoeffVec d c).eval x} := by ext c; simp
    rw [hIcc, hall]
    exact (isClosed_biInter fun x _ ↦
        isClosed_le (continuous_eval_polyOfCoeffVec d x) continuous_const).inter
      (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_eval_polyOfCoeffVec d x))
  have hKC_compact : IsCompact (box ∩ C) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right hC_closed
  have hlift : ∀ s ∈ unitBoundedSOSSet d,
      (fun k : Fin (2 * d + 1) ↦ s.coeff k.1) ∈ box ∩ C := by
    intro s hs
    rcases mem_unitBoundedSOSSet_iff.mp hs with ⟨hdeg, h0, hle1, hnn⟩
    have hrec := polyOfCoeffVec_coeff hdeg
    refine ⟨fun k _ ↦ abs_le.mp (abs_coeff_le_of_mem_unitBoundedSOSSet d hs k.1), ?_, ?_, ?_⟩
    · change (polyOfCoeffVec d _).eval 0 = 1; rwa [hrec]
    · change ∀ x ∈ Set.Icc (0 : ℝ) 1, (polyOfCoeffVec d _).eval x ≤ 1; rwa [hrec]
    · change ∀ x : ℝ, 0 ≤ (polyOfCoeffVec d _).eval x; rwa [hrec]
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ := hKC_compact.exists_isMaxOn
    ⟨_, hlift 1 (one_mem_unitBoundedSOSSet d)⟩ (continuous_eval_polyOfCoeffVec d (-1)).continuousOn
  have hs₀_mem : polyOfCoeffVec d c₀ ∈ unitBoundedSOSSet d :=
    mem_unitBoundedSOSSet_iff.mpr
      ⟨natDegree_polyOfCoeffVec_le d c₀, hc₀_mem.2.1, hc₀_mem.2.2.1, hc₀_mem.2.2.2⟩
  refine ⟨polyOfCoeffVec d c₀, hs₀_mem, ⟨polyOfCoeffVec d c₀, hs₀_mem, rfl⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hmax_le := isMaxOn_iff.mp hc₀_max _ (hlift s hs)
  rwa [polyOfCoeffVec_coeff (mem_unitBoundedSOSSet_iff.mp hs).1] at hmax_le

/-- **Supremum form of the left-endpoint bound on $S_d$**:
$\sup_{s \in S_d} s(-1) \le 1 + 2d(4e)^{2d}$ for every $d \in \mathbb{N}$. -/
theorem sSup_eval_neg_one_unitBoundedSOSSet_le (d : ℕ) :
    sSup ((fun p : ℝ[X] ↦ p.eval (-1)) '' unitBoundedSOSSet d) ≤
      1 + 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d) :=
  csSup_le ((unitBoundedSOSSet_nonempty d).image _)
    (by rintro _ ⟨s, hs, rfl⟩; exact eval_neg_one_le_of_mem_unitBoundedSOSSet d hs)

end UnitBoundedSOSMax

section StepThresholdBoundsAndSlowConvergence

/-- **Upper bound $\varepsilon_{d+1} \le 1 / 4^d$**: for every $d \in \mathbb{N}$, the exactness
step threshold at order $d + 1$ satisfies `stepThreshold (d + 1) ≤ 1 / 4 ^ d`. -/
theorem stepThreshold_succ_le_inv_pow (d : ℕ) :
    stepThreshold (d + 1) ≤ 1 / (4 : ℝ) ^ d := by
  let ε : ℝ := 1 / (4 : ℝ) ^ d
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)) (by positivity)
  have h1 : 1 ≤ ε * (1 + (1 : ℝ)) ^ (2 * d) := by
    rw [show (1 + (1 : ℝ)) ^ (2 * d) = (4 : ℝ) ^ d by
      rw [show (1 + (1 : ℝ)) = 2 by norm_num, pow_mul]; norm_num]
    exact (one_div_mul_cancel (by positivity)).ge
  have h2 : ((1 : ℝ) - 1) ^ (2 * d) * (2 - ε) ≤ 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · norm_num [ε]
    · rw [sub_self, zero_pow (by omega), zero_mul]; norm_num
  obtain ⟨_, _, ⟨q, r, hstep⟩, _⟩ :=
    paulynomial_ineq_and_exact_of_bounds ⟨hε_pos, hε_le⟩ ⟨le_rfl, one_lt_two⟩ h1 h2
  exact stepThreshold_le_of_mem_stepFeasibleSet hstep

/-- **Upper bound $\varepsilon_{d+1} \le 4^{-d}$**: for every $d \in \mathbb{N}$,
`stepThreshold (d + 1) ≤ (4 : ℝ) ^ (-(d : ℤ))`. -/
theorem stepThreshold_succ_le (d : ℕ) :
    stepThreshold (d + 1) ≤ (4 : ℝ) ^ (-(d : ℤ)) := by
  rw [zpow_neg, zpow_natCast, ← one_div]
  exact stepThreshold_succ_le_inv_pow d

/-- **Lower bound $(1 + 2d(4e)^{2d})^{-1} \le \varepsilon_{d+1}$**: for every $d \in \mathbb{N}$,
`stepThreshold (d + 1)` is bounded below by $(1 + 2d(4e)^{2d})^{-1}$. -/
theorem inv_le_stepThreshold_succ (d : ℕ) :
    (1 + 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d))⁻¹ ≤ stepThreshold (d + 1) := by
  rw [stepThreshold_def]
  refine le_csInf ((stepFeasibleSet_nonempty (by omega : 1 ≤ d + 1)).image _) ?_
  rintro _ ⟨⟨ε, q, r, s⟩, hmem, rfl⟩
  obtain ⟨hε_Icc, ⟨⟨qTilde, rTilde, s'⟩, hred⟩⟩ :=
    (exists_mem_stepFeasibleSet_iff_reducedExactSet_nonempty (by omega : 1 ≤ d + 1)).mp
      ⟨q, r, s, hmem⟩
  obtain ⟨hε_pos, _⟩ := pos_and_eval_zero_eq_one_of_mem_reducedExactSet hred
  have hε : ε ∈ Set.Ioc 0 1 := ⟨hε_pos, hε_Icc.2⟩
  rcases mem_stepFeasibleSet_iff.mp hmem with ⟨_, hq, hr, hs, hEq⟩
  have hineq :=
    (exists_sos_decomp_X_iff_eval_nonneg_Icc (by omega : 1 ≤ d + 1) hs).mp ⟨q, r, hq, hr, hEq⟩
  have hs_uni : IsUniBoundedSOS d s := by
    have hs' := hs
    rwa [show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by omega, isIntBoundedSOS_natCast] at hs'
  have hinv_le : ε⁻¹ ≤ 1 + 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d) :=
    (inv_eps_le_eval_neg_one_of_ineq hε hineq).trans
      (eval_neg_one_le_of_mem_unitBoundedSOSSet d (mem_unitBoundedSOSSet_of_ineq hε hs_uni hineq))
  exact (inv_anti₀ (inv_pos.mpr hε_pos) hinv_le).trans_eq (inv_inv ε)

/-- **Two-sided quantitative enclosure of $\varepsilon_{d+1}$**: for every $d \in \mathbb{N}$,
$(1 + 2d(4e)^{2d})^{-1} \le \varepsilon_{d+1} \le 4^{-d}$. -/
theorem stepThreshold_succ_bounds (d : ℕ) :
    (1 + 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d))⁻¹ ≤ stepThreshold (d + 1) ∧
      stepThreshold (d + 1) ≤ (4 : ℝ) ^ (-(d : ℤ)) :=
  ⟨inv_le_stepThreshold_succ d, stepThreshold_succ_le d⟩

private lemma relaxationVal_succ_le_max {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) (d : ℕ) :
    relaxationVal (d + 1) ε ≤ max (-1 / 2) (-1 + 3 * (12 * Real.exp 1) ^ (2 * d) * ε) := by
  rw [relaxationVal_def, sosVal_def]
  refine csSup_le ((sosFeasibleSet_nonempty (by omega : 1 ≤ d + 1) ε).image _) ?_
  rintro _ ⟨⟨q, r, s, v⟩, ht, rfl⟩
  by_cases hv : v ≤ -1 / 2
  · exact hv.trans (le_max_left _ _)
  · push Not at hv
    rcases mem_sosFeasibleSet_iff.mp ht with ⟨hq, hr, hs, hEq⟩
    have hs_uni : IsUniBoundedSOS d s := by
      have hs' := hs
      rwa [show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by omega, isIntBoundedSOS_natCast] at hs'
    have hs_Icc : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, |s.eval x| ≤ 3 := by
      rintro x ⟨hx1, hx2⟩
      have hev := congr_arg (fun p : ℝ[X] ↦ p.eval x) hEq
      simp only [eval_sub, eval_X, eval_C, eval_add, eval_mul, eval_one, eval_pow] at hev
      have hprod_le : s.eval x * (x + (1 - ε) * x ^ 2) ≤ 3 / 2 := by
        nlinarith [hq.eval_nonneg x, hr.eval_nonneg x, show 0 ≤ 1 - x ^ 2 by nlinarith]
      have hs_nn := hs_uni.eval_nonneg x
      have hs_le : s.eval x ≤ 3 := by
        nlinarith [show 1 / 2 ≤ x + (1 - ε) * x ^ 2 by nlinarith [hε.2]]
      exact abs_le.mpr ⟨by linarith, hs_le⟩
    have hl1 : s.l1Norm ≤ (12 * Real.exp 1) ^ (2 * d) * 3 := by
      have hraw := Polynomial.l1Norm_le_of_abs_eval_Icc_le (by norm_num : (1 / 2 : ℝ) < 1)
        hs_uni.natDegree_le hs_Icc
      have hconst : 4 * Real.exp 1 * max 1 ((1 + |(1 / 2 : ℝ)|) / (1 - 1 / 2)) =
          12 * Real.exp 1 := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          show (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 by norm_num,
          max_eq_right (by norm_num : (1 : ℝ) ≤ 3)]
        ring
      rwa [hconst] at hraw
    have hs_neg1 : s.eval (-1) ≤ 3 * (12 * Real.exp 1) ^ (2 * d) := by
      have hnorm := s.norm_eval_le_l1Norm_mul (-1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_one, max_self, one_pow, mul_one] at hnorm
      linarith [le_abs_self (s.eval (-1))]
    have hev_neg1 := congr_arg (fun p : ℝ[X] ↦ p.eval (-1)) hEq
    simp only [eval_sub, eval_X, eval_C, eval_add, eval_mul, eval_one, eval_pow] at hev_neg1
    have hv_le : v ≤ -1 + 3 * (12 * Real.exp 1) ^ (2 * d) * ε := by
      nlinarith [hq.eval_nonneg (-1), hε.1]
    exact hv_le.trans (le_max_right _ _)

/-- **Arbitrarily slow finite convergence of the moment–SOS hierarchy**: for every relaxation
order $d + 1$ ($d \in \mathbb{N}$), there exists $\varepsilon \in (0, 1]$ such that
$\varepsilon < \varepsilon_{d+1}$, $X \notin \mathcal{M}(S_\varepsilon)_{2(d+1)}$, and the
order-$(d + 1)$ relaxation is strictly inexact (`¬ IsExactRelaxation (d + 1) ε`), while there
exists a higher finite order $N > d + 1$ with $X \in \mathcal{M}(S_\varepsilon)_{2N}$ and
`IsExactRelaxation N ε`. -/
theorem exists_arbitrarily_slow_exact_relaxation (d : ℕ) :
    ∃ ε ∈ Set.Ioc 0 1,
      ε < stepThreshold (d + 1) ∧
      X ∉ truncatedQuadraticModule (univConstraintSet ε) (d + 1) ∧
      ¬ IsExactRelaxation (d + 1) ε ∧
      ∃ N : ℕ, d + 1 < N ∧ X ∈ truncatedQuadraticModule (univConstraintSet ε) N ∧
        IsExactRelaxation N ε := by
  let B₁ : ℝ := 2 * (1 + 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d))
  let B₂ : ℝ := 6 * (12 * Real.exp 1) ^ (2 * d)
  let ε : ℝ := (max B₁ B₂)⁻¹
  have hB₁_gt1 : 1 < B₁ := by
    dsimp only [B₁]; linarith [show 0 ≤ 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d) by positivity]
  have hmax_gt1 : 1 < max B₁ B₂ := hB₁_gt1.trans_le (le_max_left B₁ B₂)
  have hmax_pos : 0 < max B₁ B₂ := zero_lt_one.trans hmax_gt1
  have hε_pos : 0 < ε := inv_pos.mpr hmax_pos
  have hε_le1 : ε ≤ 1 := inv_le_one_of_one_le₀ hmax_gt1.le
  have hε : ε ∈ Set.Ioc 0 1 := ⟨hε_pos, hε_le1⟩
  have hlt_step : ε < stepThreshold (d + 1) := by
    have hM_pos : 0 < 1 + 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d) := by positivity
    have hlt_inv : ε < (1 + 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d))⁻¹ :=
      inv_strictAnti₀ hM_pos ((by dsimp only [B₁]; linarith :
        1 + 2 * (d : ℝ) * (4 * Real.exp 1) ^ (2 * d) < B₁).trans_le (le_max_left B₁ B₂))
    exact hlt_inv.trans_le (inv_le_stepThreshold_succ d)
  have hnot_qm : X ∉ truncatedQuadraticModule (univConstraintSet ε) (d + 1) := by
    intro hmem_qm
    obtain ⟨q, r, s, hq, hr, hs, hEq⟩ :=
      mem_truncatedQuadraticModule_univConstraintSet_iff.mp hmem_qm
    linarith [stepThreshold_le_of_mem_stepFeasibleSet
      (mem_stepFeasibleSet_iff.mpr ⟨⟨hε_pos.le, hε_le1⟩, hq, hr, hs, hEq⟩)]
  have hnot_exact : ¬ IsExactRelaxation (d + 1) ε := by
    intro hexact
    have hval0 : relaxationVal (d + 1) ε = 0 := by
      rw [isExactRelaxation_iff.mp hexact, univOptVal_eq_zero hε_pos]
    have hε_B₂ : ε * B₂ ≤ 1 := by
      calc
        (max B₁ B₂)⁻¹ * B₂ ≤ (max B₁ B₂)⁻¹ * max B₁ B₂ :=
          mul_le_mul_of_nonneg_left (le_max_right B₁ B₂) hε_pos.le
        _ = 1 := inv_mul_cancel₀ hmax_pos.ne'
    have hterm_le : -1 + 3 * (12 * Real.exp 1) ^ (2 * d) * ε ≤ -1 / 2 := by
      dsimp only [B₂] at hε_B₂; linarith
    linarith [relaxationVal_succ_le_max hε d, max_le le_rfl hterm_le]
  obtain ⟨_, hqm_N, hexact_N⟩ := paulynomial_one_ineq_and_isExactRelaxation hε
  set k : ℕ := Nat.ceil (Real.log ε⁻¹ / (2 * Real.log 2))
  have hk_gt : d + 1 < k + 1 := by
    by_contra hle
    exact hnot_qm (truncatedQuadraticModule_mono (Nat.not_lt.mp hle) hqm_N)
  exact ⟨ε, hε, hlt_step, hnot_qm, hnot_exact, ⟨k + 1, hk_gt, hqm_N, hexact_N⟩⟩

end StepThresholdBoundsAndSlowConvergence

end Papers.arxiv_2403_08329
