module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Shoom, "Computation of the
   Schläfli Function", arXiv:2401.11517, https://arxiv.org/abs/2401.11517, DOI:
   https://doi.org/10.1109/tit.2024.3511134. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11517.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Chebyshev Interpolation, Clenshaw ODE Recurrence Solver, and Truncation Bounds

This module formalizes the Chebyshev spectral approximation, derivative-coefficient relation,
three-term differential-recurrence discretization, truncated Chebyshev product formulas,
Clenshaw's backward three-term ODE solver, exact polynomial differential equation satisfaction,
integral contraction estimates, and Chebyshev tail/leading-mode error propagation from
A. A. Shoom, *Computation of the Schläfli Function* (`arXiv:2401.11517`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2401_11517.chebyshev_approx_exact_at_nodes`,
  `Papers.arxiv_2401_11517.clenshawHalved_exact_at_nodes`,
  `Papers.arxiv_2401_11517.shoomShiftedApprox_eq_eval_halvedChebyshevPoly`: discrete Chebyshev
  nodal exactness at the zeros of $T_N$ and equivalence of Clenshaw evaluation with
  halved-constant Chebyshev series.
* `Papers.arxiv_2401_11517.chebyshev_deriv_coeff_recurrence`,
  `Papers.arxiv_2401_11517.chebyshev_deriv_coeff_unshifted_abs_false_at_one`: Chebyshev
  derivative-coefficient identity and concrete counterexample at $k = 1$ for the unshifted index
  $|k - 1|$.
* `Papers.arxiv_2401_11517.clenshaw_ode_coeff_recurrence_measureT`,
  `Papers.arxiv_2401_11517.clenshaw_ode_coeff_recurrence_measureT_of_contDiffOn`,
  `Papers.arxiv_2401_11517.clenshaw_ode_coeff_recurrence_poly`: continuous and polynomial
  three-term Chebyshev coefficient recurrence
  $(2k - n + 3) a_{k+2} + 4k a_{k+1} + (2k + n - 3) a_k = d_k - d_{k+2}$ for the differential
  operator $2(1 + y) Q'(y) + (n - 1) Q(y) = D(y)$.
* `Papers.arxiv_2401_11517.chebyshev_product_identity`,
  `Papers.arxiv_2401_11517.chebyshev_truncated_product_coeffs`: Chebyshev product formula and
  closed-form truncated product coefficients.
* `Papers.arxiv_2401_11517.clenshawOdeSolve_satisfies_recurrence`,
  `Papers.arxiv_2401_11517.clenshawOdeSolve_unique`,
  `Papers.arxiv_2401_11517.halvedChebyshevPoly_clenshawOdeSolve_ode`: exactness, uniqueness, and
  polynomial ODE identity for the backward recurrence solver `clenshawOdeSolve`.
* `Papers.arxiv_2401_11517.eval_halvedChebyshevPoly_clenshawOdeSolve_eq_integral`,
  `Papers.arxiv_2401_11517.abs_eval_clenshawOdeSolve_sub_integral_le`,
  `Papers.arxiv_2401_11517.abs_eval_halvedChebyshevPoly_clenshawOdeSolve_sub_le`,
  `Papers.arxiv_2401_11517.abs_eval_clenshawOdeSolve_sub_sol_le`: integral representation of the
  polynomial ODE solver and uniform $1 / (n - 1)$ contraction bounds on $[-1, 1]$.
* `Papers.arxiv_2401_11517.abs_sub_halvedChebyshevPoly_le_chebyshevTailError`,
  `Papers.arxiv_2401_11517.abs_chebyshevTruncatedMulCoeff_self_le`,
  `Papers.arxiv_2401_11517.abs_clenshawOdeSolve_self_eq`,
  `Papers.arxiv_2401_11517.abs_clenshawOdeSolve_self_le`,
  `Papers.arxiv_2401_11517.abs_shoomChebyshevCoeffs_add_two_self_le`: Chebyshev series tail
  truncation bound and top-mode stability across dimension steps.

## Source correspondence

* `main.tex` (`arXiv:2401.11517`):
  - `\label{2.6}`--`\label{2.7}` (`main.tex:192-201`) and Appendix Last step (`main.tex:320-328`):
    `chebyshev_approx_series_eval`, `chebyshev_approx_exact_at_nodes`,
    `clenshawHalved_exact_at_nodes`, `shoomShiftedApprox_eq_eval_halvedChebyshevPoly`.
  - `\label{2.13a}`--`\label{2.15}` (`main.tex:223-236`): `chebyshev_deriv_coeff_recurrence`,
    `chebyshev_deriv_coeff_unshifted_abs_false_at_one`,
    `clenshaw_ode_coeff_recurrence_measureT`,
    `clenshaw_ode_coeff_recurrence_measureT_of_contDiffOn`,
    `clenshaw_ode_coeff_recurrence_poly`.
  - `\label{2.16}`--`\label{2.20}` (`main.tex:237-263`): `chebyshev_product_identity`,
    `chebyshev_product_eval`, `chebyshev_truncated_product_coeffs`,
    `two_mul_add_sub_three_pos`, `clenshawOdeSolve_congr`,
    `clenshawOdeSolve_satisfies_recurrence`, `clenshawOdeSolve_satisfies_recurrence_trunc`,
    `clenshawOdeSolve_unique`, `halvedChebyshevPoly_clenshawOdeSolve_ode`,
    `eval_halvedChebyshevPoly_clenshawOdeSolve_eq_integral`,
    `abs_eval_clenshawOdeSolve_sub_integral_le`,
    `abs_eval_halvedChebyshevPoly_clenshawOdeSolve_sub_le`,
    `abs_eval_clenshawOdeSolve_sub_sol_le`.
  - `\label{3.1}`--`\label{3.2}` (`main.tex:284-295`):
    `abs_sub_halvedChebyshevPoly_le_chebyshevTailError`,
    `abs_sub_clenshawHalved_le_chebyshevTailError`,
    `chebyshevTruncatedMulCoeff_self`, `abs_chebyshevTruncatedMulCoeff_self_le`,
    `abs_clenshawOdeSolve_self_eq`, `div_two_mul_add_sub_three_lt_one`,
    `mul_abs_div_two_mul_add_sub_three_le`, `abs_clenshawOdeSolve_self_le`,
    `abs_shoomChebyshevCoeffs_add_two_self_le`.

## Formalization Notes

* `\label{2.14}` (`main.tex:231`): Under $1$-indexed halved-constant Chebyshev coefficients
  $P(y) = \frac{a_1}{2} + \sum_{k=2}^N a_k T_{k-1}(y)$ and
  $P'(y) = \frac{b_1}{2} + \sum_{k=2}^N b_k T_{k-1}(y)$ with $b_0 = 0$, the printed index
  $|k - 1|$ in $2(k - 1)a_k = b_{|k-1|} - b_{k+1}$ holds for all $k \ge 2$ (`|k - 1| = k - 1`)
  but fails at $k = 1$, where $P = T_2$ gives $2(1 - 1)a_1 = 0$ whereas $b_0 - b_2 = -4$
  (`chebyshev_deriv_coeff_unshifted_abs_false_at_one`). The $1$-indexed reflection formula valid
  for all $k \ge 1$ is $2(k - 1)a_k = b_{|k-2|+1} - b_{k+1}$ (`chebyshev_deriv_coeff_recurrence`),
  and the downstream three-term ODE recurrence `\label{2.15}` holds verbatim for all $k \ge 1$.
-/

public section

namespace Papers.arxiv_2401_11517

open Polynomial.Chebyshev
open scoped Polynomial

/-! ### Discrete Chebyshev interpolation and Clenshaw series evaluation -/

/-- Equivalence between Clenshaw's halved backward recurrence, polynomial evaluation of
`halvedChebyshevPoly`, and the $1$-indexed halved-constant Chebyshev series on $\mathbb{R}$ for
truncation order $N \ge 1$. -/
theorem chebyshev_approx_series_eval {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) (y : ℝ) :
    clenshawHalved N a y = (halvedChebyshevPoly N a).eval y ∧
      (halvedChebyshevPoly N a).eval y =
        a 1 / 2 + ∑ k ∈ Finset.Icc 2 N, a k * (T ℝ (k - 1)).eval y := by
  exact ⟨clenshawHalved_eq_eval_halvedChebyshevPoly hN a y, eval_halvedChebyshevPoly N a y⟩

/-- Polynomial evaluation form of `shoomShiftedApprox N n y` when $N \ge 1$. -/
theorem shoomShiftedApprox_eq_eval_halvedChebyshevPoly {N : ℕ} (hN : 1 ≤ N) (n : ℕ) (y : ℝ) :
    shoomShiftedApprox N n y = (halvedChebyshevPoly N (shoomChebyshevCoeffs N n)).eval y := by
  rw [shoomShiftedApprox_apply, clenshawHalved_eq_eval_halvedChebyshevPoly hN]

/-- The $1$-indexed Chebyshev nodes `chebyshevOneNode N k` ($1 \le k \le N$) are zeros of $T_N$,
and the discrete Chebyshev series `halvedChebyshevPoly N (chebyshevZeroCoeff N f)` reproduces
$f$ exactly at every node. -/
theorem chebyshev_approx_exact_at_nodes {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (f : ℝ → ℝ) :
    (T ℝ N).eval (chebyshevOneNode N k) = 0 ∧
      (halvedChebyshevPoly N (chebyshevZeroCoeff N f)).eval (chebyshevOneNode N k) =
        f (chebyshevOneNode N k) := by
  exact ⟨eval_T_chebyshevOneNode hk1 hkN,
    eval_halvedChebyshevPoly_chebyshevZeroCoeff hk1 hkN f⟩

/-- Exact nodal interpolation for Clenshaw evaluation of the discrete Chebyshev series at every
node `chebyshevOneNode N k` ($1 \le k \le N$). -/
theorem clenshawHalved_exact_at_nodes {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) (f : ℝ → ℝ) :
    clenshawHalved N (chebyshevZeroCoeff N f) (chebyshevOneNode N k) =
      f (chebyshevOneNode N k) := by
  exact clenshawHalved_chebyshevZeroCoeff_eq hk1 hkN f

/-! ### Chebyshev derivative identity and Clenshaw three-term ODE recurrence -/

/-- Chebyshev derivative-coefficient recurrence for $1$-indexed halved-constant Chebyshev
polynomials: $2(k - 1)a_k = b_{k-1} - b_{k+1}$ for $k \ge 2$, and reflected form
$2(k - 1)a_k = b_{|k-2|+1} - b_{k+1}$ valid for all $k \ge 1$. -/
theorem chebyshev_deriv_coeff_recurrence {N : ℕ} (hN : 1 ≤ N) {a b : ℕ → ℝ}
    (ha : ∀ k, N < k → a k = 0) (hb : ∀ k, N ≤ k → b k = 0)
    (hderiv : (halvedChebyshevPoly N a).derivative = halvedChebyshevPoly N b) :
    (∀ k : ℕ, 2 ≤ k → 2 * ((k : ℝ) - 1) * a k = b (k - 1) - b (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k →
        2 * ((k : ℝ) - 1) * a k = b (Int.natAbs ((k : ℤ) - 2) + 1) - b (k + 1)) := by
  exact two_mul_sub_one_mul_coeff_eq_sub_deriv_coeff hN ha hb hderiv

/-- Concrete counterexample showing that the unshifted $1$-indexed subscript $|k - 1|$ in the
derivative-coefficient relation fails at $k = 1$: for $P = T_2$ ($N = 3$, $a_3 = 1$, $b_2 = 4$,
and all other coefficients $0$), $(P_3(a))' = P_3(b)$ holds, yet $2(1 - 1)a_1 = 0$ whereas
$b_{|1-1|} - b_{1+1} = b_0 - b_2 = -4$. -/
theorem chebyshev_deriv_coeff_unshifted_abs_false_at_one :
    let a : ℕ → ℝ := fun k ↦ if k = 3 then 1 else 0
    let b : ℕ → ℝ := fun k ↦ if k = 2 then 4 else 0
    halvedChebyshevPoly 3 a = T ℝ 2 ∧
      (∀ k, 3 < k → a k = 0) ∧
      (∀ k, 3 ≤ k → b k = 0) ∧
      (halvedChebyshevPoly 3 a).derivative = halvedChebyshevPoly 3 b ∧
      b (Int.natAbs ((1 : ℤ) - 1)) - b (1 + 1) = -4 ∧
      2 * ((1 : ℝ) - 1) * a 1 ≠ b (Int.natAbs ((1 : ℤ) - 1)) - b (1 + 1) := by
  have hw := deriv_halvedChebyshevPoly_T_two_witness
  dsimp only at hw ⊢
  rcases hw with ⟨hpoly, ha, hb, hderiv, _, _, hdiff, hne⟩
  have h0 : Int.natAbs ((1 : ℤ) - 1) = 0 := by decide
  refine ⟨hpoly, ha, hb, hderiv, ?_, ?_⟩
  · rw [h0]; exact hdiff
  · rw [h0]; exact hne

private lemma measureTChebyshevCoeff_eq_cos_integral (f : ℝ → ℝ) (m : ℕ) :
    measureTChebyshevCoeff f m =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        f (Real.cos θ) * Real.cos (((m : ℝ) - 1) * θ) := by
  rw [measureTChebyshevCoeff_def, integral_measureT_eq_integral_cos]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [T_real_cos]
  congr 2
  push_cast
  ring

private lemma cos_mem_Ioo_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1 : Real.cos Real.pi < Real.cos θ :=
    Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hθ.1.le, hθ.2.le⟩)
      (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) hθ.2
  have h2 : Real.cos θ < Real.cos 0 :=
    Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨hθ.1.le, hθ.2.le⟩) hθ.1
  rw [Real.cos_pi] at h1
  rw [Real.cos_zero] at h2
  exact ⟨h1, h2⟩

private lemma eq_on_Icc_of_eq_on_Ioo {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc (-1 : ℝ) 1))
    (hg₂ : ContinuousOn g₂ (Set.Icc (-1 : ℝ) 1))
    (heq : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, g₁ y = g₂ y) :
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, g₁ y = g₂ y := by
  have hcl : closure (Set.Ioo (-1 : ℝ) 1) = Set.Icc (-1 : ℝ) 1 :=
    closure_Ioo (by norm_num)
  have heqOn : Set.EqOn g₁ g₂ (closure (Set.Ioo (-1 : ℝ) 1)) :=
    Set.EqOn.of_subset_closure heq (hcl.symm ▸ hg₁) (hcl.symm ▸ hg₂) subset_closure
      Set.Subset.rfl
  rw [hcl] at heqOn
  exact fun y hy ↦ heqOn hy

private lemma clenshaw_trig_kernel_identity (μ : ℝ) (k : ℕ) (θ : ℝ) :
    4 * (-Real.sin θ) * Real.sin ((k : ℝ) * θ) +
        4 * (k : ℝ) * (1 + Real.cos θ) * Real.cos ((k : ℝ) * θ) +
        μ * (Real.cos (((k : ℝ) - 1) * θ) - Real.cos (((k : ℝ) + 1) * θ)) =
      (2 * (k : ℝ) - μ + 2) * Real.cos (((k : ℝ) + 1) * θ) +
        4 * (k : ℝ) * Real.cos ((k : ℝ) * θ) +
        (2 * (k : ℝ) + μ - 2) * Real.cos (((k : ℝ) - 1) * θ) := by
  have hc_add : Real.cos (((k : ℝ) + 1) * θ) =
      Real.cos ((k : ℝ) * θ) * Real.cos θ - Real.sin ((k : ℝ) * θ) * Real.sin θ := by
    rw [show ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ by ring, Real.cos_add]
  have hc_sub : Real.cos (((k : ℝ) - 1) * θ) =
      Real.cos ((k : ℝ) * θ) * Real.cos θ + Real.sin ((k : ℝ) * θ) * Real.sin θ := by
    rw [show ((k : ℝ) - 1) * θ = (k : ℝ) * θ - θ by ring, Real.cos_sub]
  rw [hc_add, hc_sub]
  ring

private lemma cos_sub_cos_succ_pred (k : ℕ) (θ : ℝ) :
    Real.cos (((k : ℝ) - 1) * θ) - Real.cos (((k : ℝ) + 1) * θ) =
      2 * Real.sin ((k : ℝ) * θ) * Real.sin θ := by
  rw [show ((k : ℝ) - 1) * θ = (k : ℝ) * θ - θ by ring,
    show ((k : ℝ) + 1) * θ = (k : ℝ) * θ + θ by ring, Real.cos_sub, Real.cos_add]
  ring

/-- Analytic three-term Chebyshev coefficient recurrence: if $Q$ is continuous on $[-1, 1]$ with
continuous derivative $Q'$ on $(-1, 1)$ extending continuously to $[-1, 1]$, $D$ is continuous on
$[-1, 1]$, and $2(1 + y) Q'(y) + (n - 1) Q(y) = D(y)$ on $(-1, 1)$, then the continuous
$\mu_T$-Chebyshev coefficients $a = \mathrm{measureTChebyshevCoeff}(Q)$ and
$d = \mathrm{measureTChebyshevCoeff}(D)$ satisfy
$(2k - n + 3) a_{k+2} + 4k a_{k+1} + (2k + n - 3) a_k = d_k - d_{k+2}$ for all $k \in \mathbb{N}$
(in particular for every $1$-indexed mode $k \ge 1$). -/
theorem clenshaw_ode_coeff_recurrence_measureT (n : ℕ) {Q Q' D : ℝ → ℝ}
    (hQ_cont : ContinuousOn Q (Set.Icc (-1 : ℝ) 1))
    (hQ'_cont : ContinuousOn Q' (Set.Icc (-1 : ℝ) 1))
    (hD_cont : ContinuousOn D (Set.Icc (-1 : ℝ) 1))
    (hQ_deriv : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt Q (Q' y) y)
    (hode : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, 2 * (1 + y) * Q' y + ((n : ℝ) - 1) * Q y = D y)
    (k : ℕ) :
    (2 * (k : ℝ) - (n : ℝ) + 3) * measureTChebyshevCoeff Q (k + 2) +
        4 * (k : ℝ) * measureTChebyshevCoeff Q (k + 1) +
        (2 * (k : ℝ) + (n : ℝ) - 3) * measureTChebyshevCoeff Q k =
      measureTChebyshevCoeff D k - measureTChebyshevCoeff D (k + 2) := by
  have hcos_mem : ∀ θ : ℝ, Real.cos θ ∈ Set.Icc (-1 : ℝ) 1 := fun θ ↦
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hode_Icc : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      2 * (1 + y) * Q' y + ((n : ℝ) - 1) * Q y = D y :=
    eq_on_Icc_of_eq_on_Ioo
      (((continuousOn_const.mul (continuousOn_const.add continuousOn_id)).mul hQ'_cont).add
        (continuousOn_const.mul hQ_cont))
      hD_cont hode
  have hQ_cos : Continuous fun θ : ℝ ↦ Q (Real.cos θ) :=
    hQ_cont.comp_continuous Real.continuous_cos hcos_mem
  have hQ'_cos : Continuous fun θ : ℝ ↦ Q' (Real.cos θ) :=
    hQ'_cont.comp_continuous Real.continuous_cos hcos_mem
  have hD_cos : Continuous fun θ : ℝ ↦ D (Real.cos θ) :=
    hD_cont.comp_continuous Real.continuous_cos hcos_mem
  let F : ℝ → ℝ := fun θ ↦ 4 * (1 + Real.cos θ) * Real.sin ((k : ℝ) * θ) * Q (Real.cos θ)
  let f' : ℝ → ℝ := fun θ ↦
    (4 * (-Real.sin θ) * Real.sin ((k : ℝ) * θ) +
        4 * (k : ℝ) * (1 + Real.cos θ) * Real.cos ((k : ℝ) * θ)) * Q (Real.cos θ) -
      4 * (1 + Real.cos θ) * Real.sin ((k : ℝ) * θ) * Real.sin θ * Q' (Real.cos θ)
  have hF_cont : Continuous F :=
    (by fun_prop : Continuous fun θ : ℝ ↦ 4 * (1 + Real.cos θ) * Real.sin ((k : ℝ) * θ)).mul
      hQ_cos
  have hf'_cont : Continuous f' :=
    ((by fun_prop : Continuous fun θ : ℝ ↦
        4 * (-Real.sin θ) * Real.sin ((k : ℝ) * θ) +
          4 * (k : ℝ) * (1 + Real.cos θ) * Real.cos ((k : ℝ) * θ)).mul hQ_cos).sub
      ((by fun_prop : Continuous fun θ : ℝ ↦
        4 * (1 + Real.cos θ) * Real.sin ((k : ℝ) * θ) * Real.sin θ).mul hQ'_cos)
  have hF_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt F (f' θ) θ := fun θ hθ ↦ by
    have hd_cos := Real.hasDerivAt_cos θ
    have hd_one_cos := (hasDerivAt_const θ (1 : ℝ)).add hd_cos
    have hd_sin_k : HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t))
        (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
      (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
        (((hasDerivAt_id θ).const_mul (k : ℝ)).congr_deriv (mul_one (k : ℝ)))
    have hd_left := ((hd_one_cos.const_mul 4).mul hd_sin_k)
    have hd_Q := (hQ_deriv (Real.cos θ) (cos_mem_Ioo_of_mem_Ioo hθ)).comp θ hd_cos
    exact (hd_left.mul hd_Q).congr_deriv (by dsimp [f']; ring)
  have hint_zero : ∫ θ in (0 : ℝ)..Real.pi, f' θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hF_cont.continuousOn
      hF_deriv (hf'_cont.intervalIntegrable _ _)]
    have hF0 : F 0 = 0 := by simp [F]
    have hFpi : F Real.pi = 0 := by
      dsimp [F]
      rw [Real.cos_pi]
      ring
    rw [hFpi, hF0, sub_self]
  let gQ : ℝ → ℝ := fun θ ↦
    (2 * (k : ℝ) - (n : ℝ) + 3) * (Q (Real.cos θ) * Real.cos (((k : ℝ) + 1) * θ)) +
      4 * (k : ℝ) * (Q (Real.cos θ) * Real.cos ((k : ℝ) * θ)) +
      (2 * (k : ℝ) + (n : ℝ) - 3) * (Q (Real.cos θ) * Real.cos (((k : ℝ) - 1) * θ))
  let gD : ℝ → ℝ := fun θ ↦
    D (Real.cos θ) * Real.cos (((k : ℝ) - 1) * θ) -
      D (Real.cos θ) * Real.cos (((k : ℝ) + 1) * θ)
  have hf'_eq : ∀ θ : ℝ, f' θ = gQ θ - gD θ := fun θ ↦ by
    have hode_θ := hode_Icc (Real.cos θ) (hcos_mem θ)
    have htrig := clenshaw_trig_kernel_identity ((n : ℝ) - 1) k θ
    have hcs := cos_sub_cos_succ_pred k θ
    have h2 : 4 * (1 + Real.cos θ) * Real.sin ((k : ℝ) * θ) * Real.sin θ * Q' (Real.cos θ) =
        (D (Real.cos θ) - ((n : ℝ) - 1) * Q (Real.cos θ)) *
          (Real.cos (((k : ℝ) - 1) * θ) - Real.cos (((k : ℝ) + 1) * θ)) := by
      calc 4 * (1 + Real.cos θ) * Real.sin ((k : ℝ) * θ) * Real.sin θ * Q' (Real.cos θ)
          = (2 * (1 + Real.cos θ) * Q' (Real.cos θ)) *
              (2 * Real.sin ((k : ℝ) * θ) * Real.sin θ) := by ring
        _ = (D (Real.cos θ) - ((n : ℝ) - 1) * Q (Real.cos θ)) *
              (Real.cos (((k : ℝ) - 1) * θ) - Real.cos (((k : ℝ) + 1) * θ)) := by
            rw [← hcs, eq_sub_iff_add_eq.mpr hode_θ]
    dsimp [f', gQ, gD]
    rw [h2]
    linear_combination Q (Real.cos θ) * htrig
  have hc1 : Continuous fun θ : ℝ ↦ Q (Real.cos θ) * Real.cos (((k : ℝ) + 1) * θ) :=
    hQ_cos.mul (by fun_prop)
  have hc2 : Continuous fun θ : ℝ ↦ Q (Real.cos θ) * Real.cos ((k : ℝ) * θ) :=
    hQ_cos.mul (by fun_prop)
  have hc3 : Continuous fun θ : ℝ ↦ Q (Real.cos θ) * Real.cos (((k : ℝ) - 1) * θ) :=
    hQ_cos.mul (by fun_prop)
  have hd1 : Continuous fun θ : ℝ ↦ D (Real.cos θ) * Real.cos (((k : ℝ) - 1) * θ) :=
    hD_cos.mul (by fun_prop)
  have hd2 : Continuous fun θ : ℝ ↦ D (Real.cos θ) * Real.cos (((k : ℝ) + 1) * θ) :=
    hD_cos.mul (by fun_prop)
  have h12 : Continuous fun θ : ℝ ↦
      (2 * (k : ℝ) - (n : ℝ) + 3) * (Q (Real.cos θ) * Real.cos (((k : ℝ) + 1) * θ)) +
        4 * (k : ℝ) * (Q (Real.cos θ) * Real.cos ((k : ℝ) * θ)) :=
    (hc1.const_mul _).add (hc2.const_mul _)
  have hgQ_cont : Continuous gQ := h12.add (hc3.const_mul _)
  have hgD_cont : Continuous gD := hd1.sub hd2
  have hgQ_eq_gD : ∫ θ in (0 : ℝ)..Real.pi, gQ θ = ∫ θ in (0 : ℝ)..Real.pi, gD θ := by
    have hsub := intervalIntegral.integral_sub (a := (0 : ℝ)) (b := Real.pi)
      (μ := MeasureTheory.volume) (hgQ_cont.intervalIntegrable _ _)
      (hgD_cont.intervalIntegrable _ _)
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi, (gQ θ - gD θ) = ∫ θ in (0 : ℝ)..Real.pi, f' θ :=
      intervalIntegral.integral_congr fun θ _ ↦ (hf'_eq θ).symm
    linarith
  have hint_gQ :
      ∫ θ in (0 : ℝ)..Real.pi, gQ θ =
        (2 * (k : ℝ) - (n : ℝ) + 3) *
            (∫ θ in (0 : ℝ)..Real.pi, Q (Real.cos θ) * Real.cos (((k : ℝ) + 1) * θ)) +
          4 * (k : ℝ) *
            (∫ θ in (0 : ℝ)..Real.pi, Q (Real.cos θ) * Real.cos ((k : ℝ) * θ)) +
          (2 * (k : ℝ) + (n : ℝ) - 3) *
            (∫ θ in (0 : ℝ)..Real.pi, Q (Real.cos θ) * Real.cos (((k : ℝ) - 1) * θ)) := by
    dsimp [gQ]
    rw [intervalIntegral.integral_add (h12.intervalIntegrable _ _)
        ((hc3.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_add
        ((hc1.const_mul _).intervalIntegrable _ _)
        ((hc2.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hint_gD :
      ∫ θ in (0 : ℝ)..Real.pi, gD θ =
        (∫ θ in (0 : ℝ)..Real.pi, D (Real.cos θ) * Real.cos (((k : ℝ) - 1) * θ)) -
          (∫ θ in (0 : ℝ)..Real.pi, D (Real.cos θ) * Real.cos (((k : ℝ) + 1) * θ)) := by
    dsimp [gD]
    exact intervalIntegral.integral_sub (hd1.intervalIntegrable _ _) (hd2.intervalIntegrable _ _)
  rw [measureTChebyshevCoeff_eq_cos_integral Q (k + 2),
    measureTChebyshevCoeff_eq_cos_integral Q (k + 1),
    measureTChebyshevCoeff_eq_cos_integral Q k,
    measureTChebyshevCoeff_eq_cos_integral D k,
    measureTChebyshevCoeff_eq_cos_integral D (k + 2)]
  have hk2_cast : (((k + 2 : ℕ) : ℝ) - 1) = (k : ℝ) + 1 := by push_cast; ring
  have hk1_cast : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
  simp_rw [hk2_cast, hk1_cast]
  have hcomb := hint_gQ.symm.trans (hgQ_eq_gD.trans hint_gD)
  linear_combination (2 / Real.pi) * hcomb

/-- Convenience specialization of `clenshaw_ode_coeff_recurrence_measureT` for $Q$ continuously
differentiable (`ContDiffOn ℝ 1`) on $[-1, 1]$ satisfying
$2(1 + y)\,\mathrm{derivWithin}\,Q\,[-1, 1]\,y + (n - 1) Q(y) = D(y)$ on $[-1, 1]$. -/
theorem clenshaw_ode_coeff_recurrence_measureT_of_contDiffOn (n : ℕ) {Q D : ℝ → ℝ}
    (hQ : ContDiffOn ℝ 1 Q (Set.Icc (-1 : ℝ) 1))
    (hode : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      2 * (1 + y) * derivWithin Q (Set.Icc (-1 : ℝ) 1) y + ((n : ℝ) - 1) * Q y = D y)
    (k : ℕ) :
    (2 * (k : ℝ) - (n : ℝ) + 3) * measureTChebyshevCoeff Q (k + 2) +
        4 * (k : ℝ) * measureTChebyshevCoeff Q (k + 1) +
        (2 * (k : ℝ) + (n : ℝ) - 3) * measureTChebyshevCoeff Q k =
      measureTChebyshevCoeff D k - measureTChebyshevCoeff D (k + 2) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hQ_cont : ContinuousOn Q (Set.Icc (-1 : ℝ) 1) := hQ.continuousOn
  have hQ'_cont : ContinuousOn (derivWithin Q (Set.Icc (-1 : ℝ) 1)) (Set.Icc (-1 : ℝ) 1) :=
    hQ.continuousOn_derivWithin huniq le_rfl
  have hD_cont : ContinuousOn D (Set.Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.congr ?_ fun y hy ↦ (hode y hy).symm
    exact (((continuousOn_const.mul (continuousOn_const.add continuousOn_id)).mul hQ'_cont).add
      (continuousOn_const.mul hQ_cont))
  have hQ_deriv : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt Q (derivWithin Q (Set.Icc (-1 : ℝ) 1) y) y := fun y hy ↦ by
    have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hnhds : Set.Icc (-1 : ℝ) 1 ∈ nhds y := Icc_mem_nhds hy.1 hy.2
    exact ((hQ.differentiableOn one_ne_zero y hy_mem).hasDerivWithinAt).hasDerivAt hnhds
  exact clenshaw_ode_coeff_recurrence_measureT n hQ_cont hQ'_cont hD_cont hQ_deriv
    (fun y hy ↦ hode y ⟨hy.1.le, hy.2.le⟩) k

private lemma halvedChebyshevPoly_congr_of_le {N : ℕ} (hN : 1 ≤ N) {a b : ℕ → ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ N → a j = b j) :
    halvedChebyshevPoly N a = halvedChebyshevPoly N b := by
  rw [halvedChebyshevPoly_def, halvedChebyshevPoly_def, h 1 le_rfl hN]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [h k (by omega) hk.2]

private lemma halvedChebyshevPoly_eq_of_le_of_vanish {N M : ℕ} (hNM : N ≤ M)
    {a : ℕ → ℝ} (ha : ∀ j, N < j → a j = 0) :
    halvedChebyshevPoly M a = halvedChebyshevPoly N a := by
  rw [halvedChebyshevPoly_def, halvedChebyshevPoly_def]
  congr 1
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hNM) fun k hkM hkN ↦ ?_
  rw [Finset.mem_Icc] at hkM hkN
  have hgt : N < k := by omega
  rw [ha k hgt, Polynomial.C_0, zero_mul]

private lemma measureTChebyshevCoeff_eval_halvedChebyshevPoly_all {N m : ℕ}
    (hm : 1 ≤ m) {a : ℕ → ℝ} (ha : ∀ j, N < j → a j = 0) :
    measureTChebyshevCoeff (fun y ↦ (halvedChebyshevPoly N a).eval y) m = a m := by
  let M := max N m
  have hpoly : halvedChebyshevPoly N a = halvedChebyshevPoly M a :=
    (halvedChebyshevPoly_eq_of_le_of_vanish (le_max_left N m) ha).symm
  rw [hpoly, measureTChebyshevCoeff_def]
  exact integral_halvedChebyshevPoly_mul_T_measureT hm (le_max_right N m) a

private lemma clenshawDiffOp_mem_degreeLE {N : ℕ} (μ : ℝ) {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ (N - 1 : ℕ)) :
    2 * (1 + Polynomial.X) * P.derivative + Polynomial.C μ * P ∈
      Polynomial.degreeLE ℝ (N - 1 : ℕ) := by
  refine Submodule.add_mem _ ?_ ?_
  · have hmul : (1 + Polynomial.X) * P.derivative ∈ Polynomial.degreeLE ℝ (N - 1 : ℕ) := by
      rw [Polynomial.mem_degreeLE]
      by_cases hderiv : P.derivative = 0
      · simp [hderiv]
      · by_cases hN1 : N ≤ 1
        · have hsub : N - 1 = 0 := by omega
          have hdeg0 : P.natDegree = 0 :=
            Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr
              (by simpa [hsub] using Polynomial.mem_degreeLE.mp hP)
          exact absurd (Polynomial.derivative_of_natDegree_zero hdeg0) hderiv
        · have hP_nat : P.natDegree ≤ N - 1 :=
            Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP)
          have hd_nat : P.derivative.natDegree ≤ N - 2 := by
            have hd := Polynomial.natDegree_derivative_le P
            omega
          have h1X_nat : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_add_le 1 Polynomial.X).trans ?_
            simp
          have hprod_nat : ((1 + Polynomial.X) * P.derivative).natDegree ≤ N - 1 := by
            have hm := Polynomial.natDegree_mul_le (p := 1 + Polynomial.X) (q := P.derivative)
            omega
          exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hprod_nat)
    have hsmul : (2 : ℝ) • ((1 + Polynomial.X) * P.derivative) ∈
        Polynomial.degreeLE ℝ (N - 1 : ℕ) :=
      Submodule.smul_mem _ (2 : ℝ) hmul
    simpa [Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.C_ofNat, mul_assoc] using hsmul
  · have hsmul : μ • P ∈ Polynomial.degreeLE ℝ (N - 1 : ℕ) := Submodule.smul_mem _ μ hP
    simpa [Algebra.smul_def, Polynomial.algebraMap_eq] using hsmul

private lemma eq_zero_of_sub_add_two_eq_zero {N : ℕ} {e : ℕ → ℝ}
    (he_gt : ∀ j, N < j → e j = 0)
    (he_step : ∀ k, 1 ≤ k → k ≤ N → e k - e (k + 2) = 0) :
    ∀ k, 1 ≤ k → e k = 0 := by
  suffices h : ∀ m k, N + 1 - k ≤ m → 1 ≤ k → e k = 0 by
    exact fun k hk ↦ h (N + 1 - k) k le_rfl hk
  intro m
  induction m with
  | zero =>
    intro k hk0 _
    exact he_gt k (by omega)
  | succ m ih =>
    intro k hkm hk1
    by_cases hkN : k ≤ N
    · have hstep := sub_eq_zero.mp (he_step k hk1 hkN)
      rw [hstep]
      exact ih (k + 2) (by omega) (by omega)
    · exact he_gt k (by omega)

/-- Exact polynomial characterization of Clenshaw's three-term ODE recurrence: for $N \ge 1$ and
sequences $a, d : \mathbb{N} \to \mathbb{R}$ vanishing above index $N$, the polynomial
differential equation $2(1 + X) P'(X) + (n - 1) P(X) = D(X)$ for $P = P_N(\cdot; a)$ and
$D = P_N(\cdot; d)$ holds if and only if
$(2k - n + 3) a_{k+2} + 4k a_{k+1} + (2k + n - 3) a_k = d_k - d_{k+2}$ holds for every
$1 \le k \le N$. -/
theorem clenshaw_ode_coeff_recurrence_poly {N : ℕ} (hN : 1 ≤ N) (n : ℕ) {a d : ℕ → ℝ}
    (ha : ∀ j, N < j → a j = 0) (hd : ∀ j, N < j → d j = 0) :
    2 * (1 + Polynomial.X) * (halvedChebyshevPoly N a).derivative +
        Polynomial.C ((n : ℝ) - 1) * halvedChebyshevPoly N a =
      halvedChebyshevPoly N d ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ N →
        (2 * (k : ℝ) - (n : ℝ) + 3) * a (k + 2) + 4 * (k : ℝ) * a (k + 1) +
          (2 * (k : ℝ) + (n : ℝ) - 3) * a k = d k - d (k + 2) := by
  let P := halvedChebyshevPoly N a
  let L := 2 * (1 + Polynomial.X) * P.derivative + Polynomial.C ((n : ℝ) - 1) * P
  let R := halvedChebyshevPoly N d
  have hL_deg : L ∈ Polynomial.degreeLE ℝ (N - 1 : ℕ) :=
    clenshawDiffOp_mem_degreeLE ((n : ℝ) - 1) (halvedChebyshevPoly_mem_degreeLE hN a)
  let ℓ : ℕ → ℝ := fun j ↦ if j ≤ N then measureTChebyshevCoeff (fun y ↦ L.eval y) j else 0
  have hℓ_gt : ∀ j, N < j → ℓ j = 0 := fun j hj ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj)
  have hL_poly : halvedChebyshevPoly N ℓ = L := by
    have hrepro := measureTChebyshevPoly_eval_eq_self hN hL_deg
    rw [measureTChebyshevPoly_def] at hrepro
    rw [← hrepro, halvedChebyshevPoly_def, halvedChebyshevPoly_def]
    rw [show ℓ 1 = measureTChebyshevCoeff (fun y ↦ L.eval y) 1 from
      ite_eq_left_iff.mpr fun h ↦ absurd hN h]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show ℓ k = measureTChebyshevCoeff (fun y ↦ L.eval y) k from
      ite_eq_left_iff.mpr fun h ↦ absurd hk.2 h]
  have hL_rec : ∀ k : ℕ, 1 ≤ k →
      (2 * (k : ℝ) - (n : ℝ) + 3) * a (k + 2) + 4 * (k : ℝ) * a (k + 1) +
        (2 * (k : ℝ) + (n : ℝ) - 3) * a k = ℓ k - ℓ (k + 2) := fun k hk ↦ by
    have hana := clenshaw_ode_coeff_recurrence_measureT n
      P.continuous.continuousOn P.derivative.continuous.continuousOn L.continuous.continuousOn
      (fun y _ ↦ P.hasDerivAt y) (fun y _ ↦ by simp [L]) k
    rw [measureTChebyshevCoeff_eval_halvedChebyshevPoly_all (by omega) ha,
      measureTChebyshevCoeff_eval_halvedChebyshevPoly_all (by omega) ha,
      measureTChebyshevCoeff_eval_halvedChebyshevPoly_all hk ha,
      ← hL_poly,
      measureTChebyshevCoeff_eval_halvedChebyshevPoly_all hk hℓ_gt,
      measureTChebyshevCoeff_eval_halvedChebyshevPoly_all (by omega) hℓ_gt] at hana
    exact hana
  change L = R ↔ _
  constructor
  · intro hLR k hk1 _
    rw [hL_rec k hk1]
    have h1 := measureTChebyshevCoeff_eval_halvedChebyshevPoly_all hk1 hℓ_gt
    have h2 := measureTChebyshevCoeff_eval_halvedChebyshevPoly_all (m := k + 2) (by omega) hℓ_gt
    have hd1 := measureTChebyshevCoeff_eval_halvedChebyshevPoly_all hk1 hd
    have hd2 := measureTChebyshevCoeff_eval_halvedChebyshevPoly_all (m := k + 2) (by omega) hd
    rw [hL_poly, hLR] at h1 h2
    rw [← h1, ← h2, hd1, hd2]
  · intro hrec
    let e : ℕ → ℝ := fun j ↦ ℓ j - d j
    have he_gt : ∀ j, N < j → e j = 0 := fun j hj ↦ by simp [e, hℓ_gt j hj, hd j hj]
    have he_step : ∀ k, 1 ≤ k → k ≤ N → e k - e (k + 2) = 0 := fun k hk1 hkN ↦ by
      have h1 := hL_rec k hk1
      have h2 := hrec k hk1 hkN
      dsimp [e]
      linarith
    have he_zero := eq_zero_of_sub_add_two_eq_zero he_gt he_step
    rw [← hL_poly]
    exact halvedChebyshevPoly_congr_of_le hN fun k hk1 _ ↦ sub_eq_zero.mp (he_zero k hk1)

/-! ### Chebyshev product formulas, backward ODE solver, and contraction stability -/

/-- Chebyshev product identity $2 T_p T_q = T_{p+q} + T_{|p - q|}$ over any commutative ring $R$.
-/
theorem chebyshev_product_identity {R : Type*} [CommRing R] (p q : ℕ) :
    2 * T R p * T R q = T R (p + q) + T R (Int.natAbs ((p : ℤ) - (q : ℤ))) := by
  exact two_mul_T_mul_T p q

/-- Pointwise real Chebyshev product identity $2 T_p(y) T_q(y) = T_{p+q}(y) + T_{|p - q|}(y)$. -/
theorem chebyshev_product_eval (p q : ℕ) (y : ℝ) :
    2 * (T ℝ p).eval y * (T ℝ q).eval y =
      (T ℝ (p + q)).eval y + (T ℝ (Int.natAbs ((p : ℤ) - (q : ℤ)))).eval y := by
  have h := congr_arg (Polynomial.eval y) (two_mul_T_mul_T (R := ℝ) p q)
  simpa [Polynomial.eval_mul, Polynomial.eval_add, mul_assoc] using h

/-- Exact $\mu_T$-orthogonal projection and closed-form truncated Chebyshev product formulas for
$k = 1$, $k = 2$, and $3 \le k \le N$. -/
theorem chebyshev_truncated_product_coeffs (N : ℕ) (c a : ℕ → ℝ) :
    measureTChebyshevPoly N (fun y ↦ (halvedChebyshevPoly N c * halvedChebyshevPoly N a).eval y) =
        halvedChebyshevPoly N (chebyshevTruncatedMulCoeff N c a) ∧
      (∀ k, 1 ≤ k → k ≤ N →
        measureTChebyshevCoeff
            (fun y ↦ (halvedChebyshevPoly N c * halvedChebyshevPoly N a).eval y) k =
          chebyshevTruncatedMulCoeff N c a k) ∧
      chebyshevTruncatedMulCoeff N c a 1 =
        (1 / 2) * c 1 * a 1 + ∑ i ∈ Finset.Icc 2 N, c i * a i ∧
      chebyshevTruncatedMulCoeff N c a 2 =
        (1 / 2) * ∑ i ∈ Finset.Icc 2 N, (c i * a (i - 1) + c (i - 1) * a i) ∧
      (∀ k, 3 ≤ k → k ≤ N →
        chebyshevTruncatedMulCoeff N c a k =
          (1 / 2) * ∑ i ∈ Finset.Icc 2 (k - 1), c i * a (k + 1 - i) +
            (1 / 2) * ∑ i ∈ Finset.Icc k N, (c i * a (i - k + 1) + c (i - k + 1) * a i)) := by
  exact ⟨measureTChebyshevPoly_mul_halvedChebyshevPoly N c a,
    fun _ hk1 hkN ↦ measureTChebyshevCoeff_mul_halvedChebyshevPoly hk1 hkN c a,
    chebyshevTruncatedMulCoeff_one N c a,
    chebyshevTruncatedMulCoeff_two N c a,
    fun _ hk3 hkN ↦ chebyshevTruncatedMulCoeff_of_three_le hk3 hkN c a⟩

/-- Strict positivity of the backward-recurrence denominator $2k + n - 3$ whenever $k \ge 1$ and
$n \ge 2$. -/
theorem two_mul_add_sub_three_pos {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    0 < 2 * (k : ℝ) + (n : ℝ) - 3 := by
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma two_mul_add_sub_five_pos {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n) :
    0 < 2 * (N : ℝ) + (n : ℝ) - 5 := by
  have hN_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Congruence of `clenshawOdeSolve N n d` under changes to $d$ outside $1 \le j \le N$. -/
theorem clenshawOdeSolve_congr {N n : ℕ} {d₁ d₂ : ℕ → ℝ}
    (hd : ∀ j, 1 ≤ j → j ≤ N → d₁ j = d₂ j) (k : ℕ) :
    clenshawOdeSolve N n d₁ k = clenshawOdeSolve N n d₂ k := by
  suffices h : ∀ m k, N + 1 - k ≤ m → clenshawOdeSolve N n d₁ k = clenshawOdeSolve N n d₂ k by
    exact h (N + 1 - k) k le_rfl
  intro m
  induction m with
  | zero =>
    intro k hk0
    rcases eq_or_ne N 0 with rfl | hN0
    · simp
    · rw [clenshawOdeSolve_of_gt (by omega), clenshawOdeSolve_of_gt (by omega)]
  | succ m ih =>
    intro k hkm
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkgt : N < k
      · rw [clenshawOdeSolve_of_gt hkgt, clenshawOdeSolve_of_gt hkgt]
      · by_cases hkN : k = N
        · subst hkN
          have h1 : 1 ≤ k := by omega
          rw [clenshawOdeSolve_self h1, clenshawOdeSolve_self h1, hd k h1 le_rfl]
        · by_cases hkpred : k + 1 = N
          · have h2 : 2 ≤ N := by omega
            have hk_eq : k = N - 1 := by omega
            rw [hk_eq, clenshawOdeSolve_pred h2, clenshawOdeSolve_pred h2,
              hd (N - 1) (by omega) (by omega), ih N (by omega)]
          · have hk1 : 1 ≤ k := by omega
            have hk2 : k + 2 ≤ N := by omega
            rw [clenshawOdeSolve_of_add_two_le hk1 hk2, clenshawOdeSolve_of_add_two_le hk1 hk2,
              hd k hk1 (by omega), hd (k + 2) (by omega) hk2,
              ih (k + 2) (by omega), ih (k + 1) (by omega)]

/-- For $n \ge 2$ and any right-hand side $d$ vanishing above $N$, `clenshawOdeSolve` solves the
three-term recurrence $(2k - n + 3) a_{k+2} + 4k a_{k+1} + (2k + n - 3) a_k = d_k - d_{k+2}$ for
all $1 \le k \le N$. -/
theorem clenshawOdeSolve_satisfies_recurrence {N n : ℕ} (hn : 2 ≤ n) (d : ℕ → ℝ)
    (hd : ∀ j, N < j → d j = 0) :
    ∀ k, 1 ≤ k → k ≤ N →
      (2 * (k : ℝ) - (n : ℝ) + 3) * clenshawOdeSolve N n d (k + 2) +
        4 * (k : ℝ) * clenshawOdeSolve N n d (k + 1) +
        (2 * (k : ℝ) + (n : ℝ) - 3) * clenshawOdeSolve N n d k = d k - d (k + 2) := by
  intro k hk1 hkN
  by_cases hkeq : k = N
  · subst hkeq
    rw [clenshawOdeSolve_of_gt (by omega : k < k + 2),
      clenshawOdeSolve_of_gt (by omega : k < k + 1),
      clenshawOdeSolve_self hk1, hd (k + 2) (by omega)]
    have hpos : (2 * (k : ℝ) + (n : ℝ) - 3) ≠ 0 := (two_mul_add_sub_three_pos hk1 hn).ne'
    field_simp [hpos]
    ring
  · by_cases hkpred : k + 1 = N
    · have hN2 : 2 ≤ N := by omega
      have hk_eq : k = N - 1 := by omega
      rw [clenshawOdeSolve_of_gt (by omega : N < k + 2),
        show k + 1 = N from hkpred, hd (k + 2) (by omega)]
      rw [hk_eq, clenshawOdeSolve_pred hN2]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hcast]
      have hpos : (2 * (N : ℝ) + (n : ℝ) - 5) ≠ 0 := (two_mul_add_sub_five_pos hN2 hn).ne'
      have hden : 2 * ((N : ℝ) - 1) + (n : ℝ) - 3 = 2 * (N : ℝ) + (n : ℝ) - 5 := by ring
      rw [hden]
      field_simp [hpos]
      ring
    · have hk2 : k + 2 ≤ N := by omega
      rw [clenshawOdeSolve_of_add_two_le hk1 hk2]
      have hpos : (2 * (k : ℝ) + (n : ℝ) - 3) ≠ 0 := (two_mul_add_sub_three_pos hk1 hn).ne'
      field_simp [hpos]
      ring

/-- General-$d$ version of `clenshawOdeSolve_satisfies_recurrence` for arbitrary sequences
`d : ℕ → ℝ`, expressing the right-hand side via the truncated sequence
`fun j ↦ if j ≤ N then d j else 0`. -/
theorem clenshawOdeSolve_satisfies_recurrence_trunc {N n : ℕ} (hn : 2 ≤ n) (d : ℕ → ℝ) :
    let dTrunc : ℕ → ℝ := fun j ↦ if j ≤ N then d j else 0
    ∀ k, 1 ≤ k → k ≤ N →
      (2 * (k : ℝ) - (n : ℝ) + 3) * clenshawOdeSolve N n d (k + 2) +
        4 * (k : ℝ) * clenshawOdeSolve N n d (k + 1) +
        (2 * (k : ℝ) + (n : ℝ) - 3) * clenshawOdeSolve N n d k =
        dTrunc k - dTrunc (k + 2) := by
  intro dTrunc k hk1 hkN
  have hcongr : ∀ m, clenshawOdeSolve N n d m = clenshawOdeSolve N n dTrunc m :=
    clenshawOdeSolve_congr (fun j _ hjN ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hjN h).symm)
  rw [hcongr (k + 2), hcongr (k + 1), hcongr k]
  exact clenshawOdeSolve_satisfies_recurrence hn dTrunc
    (fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj)) k hk1 hkN

/-- Uniqueness of the backward three-term recurrence solution: for $n \ge 2$, any sequence $a$
vanishing above $N$ that satisfies the three-term recurrence on $1 \le k \le N$ agrees with
`clenshawOdeSolve N n d` at every index $k \ge 1$. -/
theorem clenshawOdeSolve_unique {N n : ℕ} (hn : 2 ≤ n) {a d : ℕ → ℝ}
    (ha : ∀ j, N < j → a j = 0) (hd : ∀ j, N < j → d j = 0)
    (hrec : ∀ k, 1 ≤ k → k ≤ N →
      (2 * (k : ℝ) - (n : ℝ) + 3) * a (k + 2) + 4 * (k : ℝ) * a (k + 1) +
        (2 * (k : ℝ) + (n : ℝ) - 3) * a k = d k - d (k + 2)) :
    ∀ k, 1 ≤ k → a k = clenshawOdeSolve N n d k := by
  have hsol := clenshawOdeSolve_satisfies_recurrence hn d hd
  suffices h : ∀ m k, N + 1 - k ≤ m → 1 ≤ k → a k = clenshawOdeSolve N n d k by
    exact fun k hk ↦ h (N + 1 - k) k le_rfl hk
  intro m
  induction m with
  | zero =>
    intro k hk0 _
    have hgt : N < k := by omega
    rw [ha k hgt, clenshawOdeSolve_of_gt hgt]
  | succ m ih =>
    intro k hkm hk1
    by_cases hkN : k ≤ N
    · have h1 := hrec k hk1 hkN
      have h2 := hsol k hk1 hkN
      have ih1 := ih (k + 1) (by omega) (by omega)
      have ih2 := ih (k + 2) (by omega) (by omega)
      rw [ih1, ih2] at h1
      have hdiff : (2 * (k : ℝ) + (n : ℝ) - 3) * (a k - clenshawOdeSolve N n d k) = 0 := by
        linarith
      rcases mul_eq_zero.mp hdiff with hden | heq
      · exfalso
        exact (two_mul_add_sub_three_pos hk1 hn).ne' hden
      · exact sub_eq_zero.mp heq
    · have hgt : N < k := by omega
      rw [ha k hgt, clenshawOdeSolve_of_gt hgt]

/-- Exact polynomial differential equation solved by `clenshawOdeSolve`: for all $N \ge 1$,
$n \ge 2$, and any sequence $d : \mathbb{N} \to \mathbb{R}$, the polynomial
$P = P_N(\cdot; \mathrm{clenshawOdeSolve}(N, n, d))$ satisfies
$2(1 + X) P'(X) + (n - 1) P(X) = P_N(\cdot; d)$ identically in $\mathbb{R}[X]$. -/
theorem halvedChebyshevPoly_clenshawOdeSolve_ode {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n)
    (d : ℕ → ℝ) :
    2 * (1 + Polynomial.X) * (halvedChebyshevPoly N (clenshawOdeSolve N n d)).derivative +
        Polynomial.C ((n : ℝ) - 1) * halvedChebyshevPoly N (clenshawOdeSolve N n d) =
      halvedChebyshevPoly N d := by
  let dTrunc : ℕ → ℝ := fun j ↦ if j ≤ N then d j else 0
  have hd_gt : ∀ j, N < j → dTrunc j = 0 := fun j hj ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hj)
  have hd_poly : halvedChebyshevPoly N d = halvedChebyshevPoly N dTrunc :=
    halvedChebyshevPoly_congr_of_le hN fun j _ hjN ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd hjN h).symm
  have ha_poly : halvedChebyshevPoly N (clenshawOdeSolve N n d) =
      halvedChebyshevPoly N (clenshawOdeSolve N n dTrunc) :=
    halvedChebyshevPoly_congr_of_le hN fun j _ _ ↦
      clenshawOdeSolve_congr
        (fun i _ hiN ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hiN h).symm) j
  rw [ha_poly, hd_poly]
  exact (clenshaw_ode_coeff_recurrence_poly hN n
    (fun j hj ↦ clenshawOdeSolve_of_gt hj n dTrunc) hd_gt).mpr
    (clenshawOdeSolve_satisfies_recurrence hn dTrunc hd_gt)

private lemma continuousOn_rpow_Icc_zero_one {α : ℝ} (hα : 0 ≤ α) :
    ContinuousOn (fun s : ℝ ↦ s ^ α) (Set.Icc (0 : ℝ) 1) :=
  continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα

private lemma integral_rpow_zero_one {α : ℝ} (hα : 0 ≤ α) :
    ∫ s in (0 : ℝ)..1, s ^ α = 1 / (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  let G : ℝ → ℝ := fun s ↦ s ^ (α + 1) / (α + 1)
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_rpow_Icc_zero_one hα1.le).div_const (α + 1)
  have hG_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (s ^ α) s := fun s hs ↦ by
    have hd := (Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl hs.1.ne')).div_const (α + 1)
    refine hd.congr_deriv ?_
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hα1.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont hG_deriv
    ((continuousOn_rpow_Icc_zero_one hα).intervalIntegrable_of_Icc zero_le_one)]
  simp [G, Real.zero_rpow hα1.ne', Real.one_rpow]

/-- Exact integral representation for the polynomial ODE solution produced by `clenshawOdeSolve`:
for $N \ge 1$, $n \ge 4$, $d : \mathbb{N} \to \mathbb{R}$, and $y \in \mathbb{R}$,
$P_N(y; \mathrm{clenshawOdeSolve}(N, n, d)) =
\frac{1}{2} \int_0^1 s^{(n - 3)/2} P_N(-1 + (1 + y)s; d)\,\mathrm{d}s$. -/
theorem eval_halvedChebyshevPoly_clenshawOdeSolve_eq_integral {N n : ℕ} (hN : 1 ≤ N)
    (hn : 4 ≤ n) (d : ℕ → ℝ) (y : ℝ) :
    (halvedChebyshevPoly N (clenshawOdeSolve N n d)).eval y =
      (1 / 2) * ∫ s in (0 : ℝ)..1,
        s ^ (((n : ℝ) - 3) / 2) * (halvedChebyshevPoly N d).eval (-1 + (1 + y) * s) := by
  let P := halvedChebyshevPoly N (clenshawOdeSolve N n d)
  let D := halvedChebyshevPoly N d
  have hode_poly := halvedChebyshevPoly_clenshawOdeSolve_ode hN (by omega : 2 ≤ n) d
  have hode_eval : ∀ z : ℝ,
      2 * (1 + z) * P.derivative.eval z + ((n : ℝ) - 1) * P.eval z = D.eval z := fun z ↦ by
    have h := congr_arg (Polynomial.eval z) hode_poly
    simpa [P, D, Polynomial.eval_add, Polynomial.eval_mul, mul_assoc] using h
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let α : ℝ := ((n : ℝ) - 3) / 2
  let β : ℝ := ((n : ℝ) - 1) / 2
  have hα_nonneg : 0 ≤ α := by dsimp [α]; linarith
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  let F : ℝ → ℝ := fun s ↦ s ^ β * P.eval (-1 + (1 + y) * s)
  let f' : ℝ → ℝ := fun s ↦ (1 / 2) * (s ^ α * D.eval (-1 + (1 + y) * s))
  have haff_cont : Continuous fun s : ℝ ↦ -1 + (1 + y) * s := by fun_prop
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    (continuousOn_rpow_Icc_zero_one hβ_pos.le).mul (P.continuous.comp haff_cont).continuousOn
  have hf'_cont : ContinuousOn f' (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      ((continuousOn_rpow_Icc_zero_one hα_nonneg).mul (D.continuous.comp haff_cont).continuousOn)
  have hF_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f' s) s := fun s hs ↦ by
    have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ β) (β * s ^ α) s := by
      have hd := Real.hasDerivAt_rpow_const (x := s) (p := β) (Or.inl hs.1.ne')
      exact hd.congr_deriv (by congr 2; dsimp [α, β]; ring)
    have hd_aff : HasDerivAt (fun t : ℝ ↦ -1 + (1 + y) * t) (1 + y) s := by
      simpa using ((hasDerivAt_id s).const_mul (1 + y)).const_add (-1 : ℝ)
    have hd_P := (P.hasDerivAt (-1 + (1 + y) * s)).comp s hd_aff
    refine (hd_pow.mul hd_P).congr_deriv ?_
    have hpow_add : s ^ β = s ^ α * s := by
      rw [show β = α + 1 by dsimp [α, β]; ring, Real.rpow_add_one hs.1.ne']
    have hz := hode_eval (-1 + (1 + y) * s)
    dsimp [f', β]
    rw [hpow_add]
    linear_combination (1 / 2) * s ^ α * hz
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv
    (hf'_cont.intervalIntegrable_of_Icc zero_le_one)
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow hβ_pos.ne']
  have hF1 : F 1 = P.eval y := by
    dsimp [F]
    rw [Real.one_rpow, one_mul, show -1 + (1 + y) * 1 = y by ring]
  rw [hF1, hF0, sub_zero] at hint
  dsimp [f'] at hint
  rw [intervalIntegral.integral_const_mul] at hint
  exact hint.symm

/-- Uniform $1 / (n - 1)$ contraction bound comparing the polynomial ODE solver `clenshawOdeSolve`
against the integral operator applied to any continuous right-hand side $R$ on $[-1, 1]$. -/
theorem abs_eval_clenshawOdeSolve_sub_integral_le {N n : ℕ} (hN : 1 ≤ N) (hn : 4 ≤ n)
    (d : ℕ → ℝ) {R : ℝ → ℝ} (hR : ContinuousOn R (Set.Icc (-1 : ℝ) 1)) {ε : ℝ}
    (herr : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(halvedChebyshevPoly N d).eval t - R t| ≤ ε)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |(halvedChebyshevPoly N (clenshawOdeSolve N n d)).eval y -
        (1 / 2) * ∫ s in (0 : ℝ)..1, s ^ (((n : ℝ) - 3) / 2) * R (-1 + (1 + y) * s)| ≤
      ε / ((n : ℝ) - 1) := by
  rw [eval_halvedChebyshevPoly_clenshawOdeSolve_eq_integral hN hn d y, ← mul_sub]
  let α : ℝ := ((n : ℝ) - 3) / 2
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hmap : Set.MapsTo (fun s : ℝ ↦ -1 + (1 + y) * s) (Set.Icc (0 : ℝ) 1)
      (Set.Icc (-1 : ℝ) 1) := fun s hs ↦ by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (1 + y) * s := mul_nonneg (by linarith [hy.1]) hs.1
      linarith
    · have : (1 + y) * s ≤ (1 + y) * 1 :=
        mul_le_mul_of_nonneg_left hs.2 (by linarith [hy.1])
      linarith [hy.2]
  have haff_cont : ContinuousOn (fun s : ℝ ↦ -1 + (1 + y) * s) (Set.Icc (0 : ℝ) 1) := by fun_prop
  have hD_comp : ContinuousOn (fun s : ℝ ↦ (halvedChebyshevPoly N d).eval (-1 + (1 + y) * s))
      (Set.Icc (0 : ℝ) 1) :=
    (halvedChebyshevPoly N d).continuous.comp_continuousOn haff_cont
  have hint_D : IntervalIntegrable
      (fun s : ℝ ↦ s ^ α * (halvedChebyshevPoly N d).eval (-1 + (1 + y) * s))
      MeasureTheory.volume (0 : ℝ) 1 :=
    ((continuousOn_rpow_Icc_zero_one hα).mul hD_comp).intervalIntegrable_of_Icc zero_le_one
  have hint_R : IntervalIntegrable
      (fun s : ℝ ↦ s ^ α * R (-1 + (1 + y) * s))
      MeasureTheory.volume (0 : ℝ) 1 :=
    ((continuousOn_rpow_Icc_zero_one hα).mul
      (hR.comp haff_cont hmap)).intervalIntegrable_of_Icc zero_le_one
  have hint_bound : IntervalIntegrable (fun s : ℝ ↦ ε * s ^ α) MeasureTheory.volume (0 : ℝ) 1 :=
    (continuousOn_const.mul (continuousOn_rpow_Icc_zero_one hα)).intervalIntegrable_of_Icc
      zero_le_one
  rw [← intervalIntegral.integral_sub hint_D hint_R, abs_mul,
    show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have hle : |∫ s in (0 : ℝ)..1,
      (s ^ α * (halvedChebyshevPoly N d).eval (-1 + (1 + y) * s) -
        s ^ α * R (-1 + (1 + y) * s))| ≤
      ∫ s in (0 : ℝ)..1, ε * s ^ α := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1)
      zero_le_one (g := fun s : ℝ ↦ ε * s ^ α)
      (f := fun s : ℝ ↦
        s ^ α * (halvedChebyshevPoly N d).eval (-1 + (1 + y) * s) -
          s ^ α * R (-1 + (1 + y) * s))
      ?_ hint_bound
    · simpa [Real.norm_eq_abs] using hnorm
    · filter_upwards with s hs
      have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs_Icc.1 α),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (herr _ (hmap hs_Icc)) (Real.rpow_nonneg hs_Icc.1 α)
  have hval : (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, ε * s ^ α = ε / ((n : ℝ) - 1) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow_zero_one hα]
    have hden : (n : ℝ) - 1 ≠ 0 := by linarith
    have hα1 : α + 1 = ((n : ℝ) - 1) / 2 := by dsimp [α]; ring
    rw [hα1]
    field_simp [hden]
  linarith [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Uniform $1 / (n - 1)$ polynomial stability bound for `clenshawOdeSolve` with respect to two
right-hand-side coefficient sequences $d_1, d_2$. -/
theorem abs_eval_halvedChebyshevPoly_clenshawOdeSolve_sub_le {N n : ℕ} (hN : 1 ≤ N) (hn : 4 ≤ n)
    (d₁ d₂ : ℕ → ℝ) {ε : ℝ}
    (herr : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |(halvedChebyshevPoly N d₁).eval t - (halvedChebyshevPoly N d₂).eval t| ≤ ε)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |(halvedChebyshevPoly N (clenshawOdeSolve N n d₁)).eval y -
        (halvedChebyshevPoly N (clenshawOdeSolve N n d₂)).eval y| ≤
      ε / ((n : ℝ) - 1) := by
  have h := abs_eval_clenshawOdeSolve_sub_integral_le hN hn d₁
    (halvedChebyshevPoly N d₂).continuous.continuousOn herr hy
  rwa [← eval_halvedChebyshevPoly_clenshawOdeSolve_eq_integral hN hn d₂ y] at h

/-- Uniform $1 / (n - 1)$ error bound between `halvedChebyshevPoly N (clenshawOdeSolve N n d)` and
any exact $C^1$ solution $Q$ of $2(1 + t) Q'(t) + (n - 1) Q(t) = R(t)$ on $[-1, 1]$. -/
theorem abs_eval_clenshawOdeSolve_sub_sol_le {N n : ℕ} (hN : 1 ≤ N) (hn : 4 ≤ n)
    (d : ℕ → ℝ) {Q Q' R : ℝ → ℝ}
    (hQ_cont : ContinuousOn Q (Set.Icc (-1 : ℝ) 1))
    (hQ'_cont : ContinuousOn Q' (Set.Icc (-1 : ℝ) 1))
    (hR_cont : ContinuousOn R (Set.Icc (-1 : ℝ) 1))
    (hQ_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt Q (Q' t) t)
    (hode : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 2 * (1 + t) * Q' t + ((n : ℝ) - 1) * Q t = R t)
    {ε : ℝ}
    (herr : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(halvedChebyshevPoly N d).eval t - R t| ≤ ε)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |(halvedChebyshevPoly N (clenshawOdeSolve N n d)).eval y - Q y| ≤
      ε / ((n : ℝ) - 1) := by
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hode_Icc : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      2 * (1 + t) * Q' t + ((n : ℝ) - 1) * Q t = R t :=
    eq_on_Icc_of_eq_on_Ioo
      (((continuousOn_const.mul (continuousOn_const.add continuousOn_id)).mul hQ'_cont).add
        (continuousOn_const.mul hQ_cont))
      hR_cont hode
  let α : ℝ := ((n : ℝ) - 3) / 2
  let β : ℝ := ((n : ℝ) - 1) / 2
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hQ_int : Q y = (1 / 2) * ∫ s in (0 : ℝ)..1, s ^ α * R (-1 + (1 + y) * s) := by
    rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
    · have h0 := hode_Icc (-1) (by simp)
      have hQ_neg : Q (-1) = R (-1) / ((n : ℝ) - 1) := by
        have hden : (n : ℝ) - 1 ≠ 0 := by linarith
        apply eq_div_of_mul_eq hden
        linarith
      have hsimp : ∀ s : ℝ, (-1 : ℝ) + (1 + -1) * s = -1 := fun s ↦ by ring
      simp_rw [hsimp, mul_comm _ (R (-1)), intervalIntegral.integral_const_mul,
        integral_rpow_zero_one hα, hQ_neg]
      have hden : (n : ℝ) - 1 ≠ 0 := by linarith
      have hα1 : α + 1 = ((n : ℝ) - 1) / 2 := by dsimp [α]; ring
      rw [hα1]
      field_simp [hden]
    · have hmap_Icc : Set.MapsTo (fun s : ℝ ↦ -1 + (1 + y) * s) (Set.Icc (0 : ℝ) 1)
          (Set.Icc (-1 : ℝ) 1) := fun s hs ↦
        ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2, hy.2]⟩
      have haff_cont : ContinuousOn (fun s : ℝ ↦ -1 + (1 + y) * s) (Set.Icc (0 : ℝ) 1) := by
        fun_prop
      let F : ℝ → ℝ := fun s ↦ s ^ β * Q (-1 + (1 + y) * s)
      let f' : ℝ → ℝ := fun s ↦ (1 / 2) * (s ^ α * R (-1 + (1 + y) * s))
      have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) :=
        (continuousOn_rpow_Icc_zero_one hβ.le).mul (hQ_cont.comp haff_cont hmap_Icc)
      have hf'_cont : ContinuousOn f' (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.mul
          ((continuousOn_rpow_Icc_zero_one hα).mul (hR_cont.comp haff_cont hmap_Icc))
      have hF_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (f' s) s := fun s hs ↦ by
        have ht_Ioo : -1 + (1 + y) * s ∈ Set.Ioo (-1 : ℝ) 1 := by
          refine ⟨by nlinarith [hs.1, hy_gt], ?_⟩
          have : (1 + y) * s < (1 + y) * 1 :=
            mul_lt_mul_of_pos_left hs.2 (by linarith)
          linarith [hy.2]
        have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ β) (β * s ^ α) s :=
          (Real.hasDerivAt_rpow_const (x := s) (p := β) (Or.inl hs.1.ne')).congr_deriv
            (by congr 2; dsimp [α, β]; ring)
        have hd_aff : HasDerivAt (fun t : ℝ ↦ -1 + (1 + y) * t) (1 + y) s := by
          simpa using ((hasDerivAt_id s).const_mul (1 + y)).const_add (-1 : ℝ)
        have hd_Q := (hQ_deriv _ ht_Ioo).comp s hd_aff
        refine (hd_pow.mul hd_Q).congr_deriv ?_
        have hpow_add : s ^ β = s ^ α * s := by
          rw [show β = α + 1 by dsimp [α, β]; ring, Real.rpow_add_one hs.1.ne']
        have hz := hode (-1 + (1 + y) * s) ht_Ioo
        dsimp [f', β]
        rw [hpow_add]
        linear_combination (1 / 2) * s ^ α * hz
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
        hF_deriv (hf'_cont.intervalIntegrable_of_Icc zero_le_one)
      have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow hβ.ne']
      have hF1 : F 1 = Q y := by
        dsimp [F]
        rw [Real.one_rpow, one_mul, show -1 + (1 + y) * 1 = y by ring]
      rw [hF1, hF0, sub_zero] at hint
      dsimp [f'] at hint
      rw [intervalIntegral.integral_const_mul] at hint
      exact hint.symm
  rw [hQ_int]
  exact abs_eval_clenshawOdeSolve_sub_integral_le hN hn d hR_cont herr hy

/-! ### Chebyshev tail truncation error and leading-mode propagation -/

/-- Uniform Chebyshev tail truncation bound on $[-1, 1]$: if the $1$-indexed halved-constant
Chebyshev series $\frac{a_1}{2} + \sum_{k=2}^\infty a_k T_{k-1}(y)$ is absolutely summable and
converges to $f(y)$, then $|f(y) - P_N(y; a)| \le \sum_{j=0}^\infty |a_{N+1+j}|$ for $N \ge 1$. -/
theorem abs_sub_halvedChebyshevPoly_le_chebyshevTailError {N : ℕ} (hN : 1 ≤ N) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) {a : ℕ → ℝ} (ha : Summable fun k : ℕ ↦ |a k|) (f : ℝ → ℝ)
    (hsum : HasSum
      (fun k : ℕ ↦
        if k = 0 then 0 else if k = 1 then a 1 / 2 else a k * (T ℝ (k - 1)).eval y)
      (f y)) :
    |f y - (halvedChebyshevPoly N a).eval y| ≤ chebyshevTailError N a := by
  let g : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else if k = 1 then a 1 / 2 else a k * (T ℝ (k - 1)).eval y
  have hpart : ∑ k ∈ Finset.range (N + 1), g k = (halvedChebyshevPoly N a).eval y := by
    have hrange : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hg0 : g 0 = 0 := by simp [g]
    have hg1 : g 1 = a 1 / 2 := by simp [g]
    rw [hg0, zero_add, hg1, eval_halvedChebyshevPoly]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    dsimp [g]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  have htail_sum : HasSum (fun j : ℕ ↦ g (j + (N + 1)))
      (f y - (halvedChebyshevPoly N a).eval y) := by
    rw [← hpart]
    exact (hasSum_nat_add_iff' (N + 1)).mpr hsum
  have ha_shift : Summable fun j : ℕ ↦ |a (N + 1 + j)| := by
    have hs := (summable_nat_add_iff (N + 1)).mpr ha
    exact hs.congr fun j ↦ by rw [add_comm]
  have hy_abs : |y| ≤ 1 := abs_le.mpr hy
  have hg_bound : ∀ j : ℕ, ‖g (j + (N + 1))‖ ≤ |a (N + 1 + j)| := fun j ↦ by
    have hidx : j + (N + 1) = N + 1 + j := add_comm j (N + 1)
    have hj0 : N + 1 + j ≠ 0 := by omega
    have hj1 : N + 1 + j ≠ 1 := by omega
    have hgeval : g (j + (N + 1)) = a (N + 1 + j) * (T ℝ (↑(N + 1 + j) - 1)).eval y := by
      rw [hidx]
      change (if N + 1 + j = 0 then 0 else if N + 1 + j = 1 then a 1 / 2 else _) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj1]
    rw [hgeval, Real.norm_eq_abs, abs_mul]
    calc |a (N + 1 + j)| * |(T ℝ (↑(N + 1 + j) - 1)).eval y|
        ≤ |a (N + 1 + j)| * 1 :=
          mul_le_mul_of_nonneg_left (abs_eval_T_real_le_one _ hy_abs) (abs_nonneg _)
      _ = |a (N + 1 + j)| := mul_one _
  have hg_summable : Summable fun j : ℕ ↦ ‖g (j + (N + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hg_bound ha_shift
  rw [← htail_sum.tsum_eq, chebyshevTailError_apply, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hg_summable).trans (Summable.tsum_le_tsum hg_bound hg_summable
    ha_shift)

/-- Clenshaw-evaluation form of `abs_sub_halvedChebyshevPoly_le_chebyshevTailError` on $[-1, 1]$.
-/
theorem abs_sub_clenshawHalved_le_chebyshevTailError {N : ℕ} (hN : 1 ≤ N) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) {a : ℕ → ℝ} (ha : Summable fun k : ℕ ↦ |a k|) (f : ℝ → ℝ)
    (hsum : HasSum
      (fun k : ℕ ↦
        if k = 0 then 0 else if k = 1 then a 1 / 2 else a k * (T ℝ (k - 1)).eval y)
      (f y)) :
    |f y - clenshawHalved N a y| ≤ chebyshevTailError N a := by
  rw [clenshawHalved_eq_eval_halvedChebyshevPoly hN]
  exact abs_sub_halvedChebyshevPoly_le_chebyshevTailError hN hy ha f hsum

/-- Exact top-mode formula for the $N$-th truncated Chebyshev product coefficient when $N \ge 3$.
-/
theorem chebyshevTruncatedMulCoeff_self {N : ℕ} (hN : 3 ≤ N) (c a : ℕ → ℝ) :
    chebyshevTruncatedMulCoeff N c a N =
      (1 / 2) * c 1 * a N + (1 / 2) * c N * a 1 +
        (1 / 2) * ∑ i ∈ Finset.Icc 2 (N - 1), c i * a (N + 1 - i) := by
  rw [chebyshevTruncatedMulCoeff_of_three_le hN le_rfl c a, Finset.Icc_self, Finset.sum_singleton,
    Nat.sub_self, zero_add]
  ring

/-- Triangle-inequality bound on the top truncated Chebyshev product coefficient
$|d_N| = |\mathrm{chebyshevTruncatedMulCoeff}(N, c, a, N)|$ for $N \ge 3$. -/
theorem abs_chebyshevTruncatedMulCoeff_self_le {N : ℕ} (hN : 3 ≤ N) (c a : ℕ → ℝ) :
    |chebyshevTruncatedMulCoeff N c a N| ≤
      (1 / 2) * |c 1| * |a N| + (1 / 2) * |c N| * |a 1| +
        (1 / 2) * ∑ i ∈ Finset.Icc 2 (N - 1), |c i| * |a (N + 1 - i)| := by
  rw [chebyshevTruncatedMulCoeff_self hN]
  calc |(1 / 2) * c 1 * a N + (1 / 2) * c N * a 1 +
          (1 / 2) * ∑ i ∈ Finset.Icc 2 (N - 1), c i * a (N + 1 - i)|
      ≤ |(1 / 2) * c 1 * a N + (1 / 2) * c N * a 1| +
          |(1 / 2) * ∑ i ∈ Finset.Icc 2 (N - 1), c i * a (N + 1 - i)| := abs_add_le _ _
    _ ≤ |(1 / 2) * c 1 * a N| + |(1 / 2) * c N * a 1| +
          (1 / 2) * |∑ i ∈ Finset.Icc 2 (N - 1), c i * a (N + 1 - i)| := by
        have h1 := abs_add_le ((1 / 2 : ℝ) * c 1 * a N) ((1 / 2 : ℝ) * c N * a 1)
        have h2 : |(1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 (N - 1), c i * a (N + 1 - i)| =
            (1 / 2) * |∑ i ∈ Finset.Icc 2 (N - 1), c i * a (N + 1 - i)| := by
          rw [abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        linarith
    _ ≤ (1 / 2) * |c 1| * |a N| + (1 / 2) * |c N| * |a 1| +
          (1 / 2) * ∑ i ∈ Finset.Icc 2 (N - 1), |c i| * |a (N + 1 - i)| := by
        have hsum : |∑ i ∈ Finset.Icc 2 (N - 1), c i * a (N + 1 - i)| ≤
            ∑ i ∈ Finset.Icc 2 (N - 1), |c i| * |a (N + 1 - i)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
        have hc1 : |(1 / 2 : ℝ) * c 1 * a N| = (1 / 2) * |c 1| * |a N| := by
          rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        have hcN : |(1 / 2 : ℝ) * c N * a 1| = (1 / 2) * |c N| * |a 1| := by
          rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
        linarith [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Magnitude of the top solved Chebyshev coefficient $|a_N| = |d_N| / (2N + n - 3)$ for $N \ge 1$
and $n \ge 2$. -/
theorem abs_clenshawOdeSolve_self_eq {N n : ℕ} (hN : 1 ≤ N) (hn : 2 ≤ n) (d : ℕ → ℝ) :
    |clenshawOdeSolve N n d N| = |d N| / (2 * (N : ℝ) + (n : ℝ) - 3) := by
  rw [clenshawOdeSolve_self hN, abs_div, abs_of_pos (two_mul_add_sub_three_pos hN hn)]

/-- For truncation order $N \ge 2$ and every $n \in \mathbb{N}$, the top-mode propagation ratio
$n / (2N + n - 3)$ is strictly less than $1$. -/
theorem div_two_mul_add_sub_three_lt_one {N : ℕ} (hN : 2 ≤ N) (n : ℕ) :
    (n : ℝ) / (2 * (N : ℝ) + (n : ℝ) - 3) < 1 := by
  have hN_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn_r : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : 0 < 2 * (N : ℝ) + (n : ℝ) - 3 := by linarith
  rw [div_lt_one hpos]
  linarith

/-- Non-amplification of the leading-mode ratio $n |a_N| / (2N + n - 3) \le |a_N|$ for $N \ge 2$.
-/
theorem mul_abs_div_two_mul_add_sub_three_le {N : ℕ} (hN : 2 ≤ N) (n : ℕ) (a : ℕ → ℝ) :
    (n : ℝ) * |a N| / (2 * (N : ℝ) + (n : ℝ) - 3) ≤ |a N| := by
  rw [mul_div_right_comm]
  calc ((n : ℝ) / (2 * (N : ℝ) + (n : ℝ) - 3)) * |a N|
      ≤ 1 * |a N| :=
        mul_le_mul_of_nonneg_right (div_two_mul_add_sub_three_lt_one hN n).le (abs_nonneg _)
    _ = |a N| := one_mul _

/-- Combined top-mode propagation inequality for `clenshawOdeSolve` applied to truncated Chebyshev
product coefficients when $N \ge 3$ and $n \ge 2$. -/
theorem abs_clenshawOdeSolve_self_le {N n : ℕ} (hN : 3 ≤ N) (hn : 2 ≤ n) (c a : ℕ → ℝ) :
    |clenshawOdeSolve N n (chebyshevTruncatedMulCoeff N c a) N| ≤
      ((1 / 2) * |c 1| * |a N| + (1 / 2) * |c N| * |a 1| +
          (1 / 2) * ∑ i ∈ Finset.Icc 2 (N - 1), |c i| * |a (N + 1 - i)|) /
        (2 * (N : ℝ) + (n : ℝ) - 3) := by
  rw [abs_clenshawOdeSolve_self_eq (by omega) hn]
  exact div_le_div_of_nonneg_right (abs_chebyshevTruncatedMulCoeff_self_le hN c a)
    (two_mul_add_sub_three_pos (by omega) hn).le

/-- Top-mode propagation bound for the inductive step $p \mapsto p + 2$ ($p \ge 4$) of
`shoomChebyshevCoeffs` when $N \ge 3$. -/
theorem abs_shoomChebyshevCoeffs_add_two_self_le {N p : ℕ} (hN : 3 ≤ N) (hp : 4 ≤ p) :
    let c := chebyshevZeroCoeff N (shiftedWeightFn (p + 2))
    let a := shoomChebyshevCoeffs N p
    |shoomChebyshevCoeffs N (p + 2) N| ≤
      ((1 / 2) * |c 1| * |a N| + (1 / 2) * |c N| * |a 1| +
          (1 / 2) * ∑ i ∈ Finset.Icc 2 (N - 1), |c i| * |a (N + 1 - i)|) /
        (2 * (N : ℝ) + ((p + 2 : ℕ) : ℝ) - 3) := by
  intro c a
  rw [shoomChebyshevCoeffs_add_two_of_four_le N hp]
  exact abs_clenshawOdeSolve_self_le hN (by omega) c a

end Papers.arxiv_2401_11517
