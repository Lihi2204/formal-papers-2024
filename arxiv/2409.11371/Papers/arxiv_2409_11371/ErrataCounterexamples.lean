module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11371.CesaroLogContinuity
public import Papers.arxiv_2409_11371.CesaroOperator
public import Papers.arxiv_2409_11371.DiscHolomorphic
public import Papers.arxiv_2409_11371.LogGrowthSpace

/-!
# Counterexamples for Proof-Step Discrepancies in Section 2

This module provides compiling Lean counterexamples illustrating the two proof-step discrepancies
noted at `main.tex`, Section 2 (line 327), in José Bonet's *Cesàro
operators on the space of analytic functions with logarithmic growth* (`arXiv:2409.11371`), using
standard Lean axioms:

1. **Sign in the resolvent equation**: for $\mathrm{Re}\,\lambda > 0$ with
   $\lambda \notin \{1/(n+1) : n \in \mathbb{N}\}$, the resolvent equation for
   $\lambda I - \mathsf{C}$ is $(\lambda I - \mathsf{C}) e_\lambda = 1$ (equivalently
   $(\lambda \mathsf{C} - I) e_\lambda = -1$, not $(\lambda \mathsf{C} - I) e_\lambda = 1$).
   At $\lambda = 2$, the equation $(2 \mathsf{C} - I) e = 1$ has no solution in $H(\mathbb{D})$
   or $VH(\mathbb{D})$.
2. **Half-integer boundary in $m \le \mathrm{Re}(1/\lambda) < m + 1$**: for
   $\lambda = (1 + i)^{-1}$ we have $\mathrm{Re}\,\lambda = 1/2 > 0$ and
   $\lambda \notin \{1/(n+1) : n \in \mathbb{N}\}$, while $\mathrm{Re}(1/\lambda) = 1$, so the
   strict inequality $m < \mathrm{Re}(1/\lambda) < m + 1$ fails for every $m \in \mathbb{N}$
   (the lower inequality is non-strict: $m \le \mathrm{Re}(1/\lambda) < m + 1$).

## Main declarations

* `not_exists_two_mul_cesaro_sub_eq_one`, `not_exists_two_mul_cesaroLog_sub_eq_one`:
  nonexistence of $e \in H(\mathbb{D})$ or $e \in VH(\mathbb{D})$ solving $(2\mathsf{C} - I) e = 1$.
* `one_plus_I_inv_re_pos`, `one_plus_I_inv_ne_inv_nat_succ`,
  `not_exists_nat_lt_re_inv_lt_succ_at_one_plus_I_inv`:
  witness at $\lambda = (1 + i)^{-1}$ that $\mathrm{Re}(1/\lambda) = 1$ does not satisfy
  $m < \mathrm{Re}(1/\lambda) < m + 1$ for any $m \in \mathbb{N}$.

## Source correspondence

* `main.tex`, Section 2 (line 327):
  proof of Theorem `spectrumCesaro` part `(i)` / `(ii)` for $\mathrm{Re}\,\lambda > 0$,
  $\lambda \notin \{1/(n+1) : n \in \mathbb{N}\}$.

## Formalization Notes

* `main.tex`, line 327:
  1. The equation $(\lambda \mathsf{C} - I) e_\lambda = 1$ should read
     $(\lambda I - \mathsf{C}) e_\lambda = 1$ (equivalently
     $(I - \lambda \mathsf{C}) e_\lambda = -1$ or $(\lambda \mathsf{C} - I) e_\lambda = -1$).
  2. The integer $m$ satisfies $m \le \mathrm{Re}(1/\lambda) < m + 1$ rather than
     $m < \mathrm{Re}(1/\lambda) < m + 1$.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

/-! ### Counterexample 1: Sign in $(\lambda \mathsf{C} - I) e_\lambda = 1$ at $\lambda = 2$ -/

section SignDiscrepancyCounterexample

/-- At $\lambda = 2$, there is no function $e \in H(\mathbb{D})$ satisfying
$(2 \mathsf{C} - I) e = 1$: comparing Taylor coefficients at indices $0$ and $1$ yields
$\widehat{e}(0) = 1$ and $\widehat{e}(0) = 0$. -/
theorem not_exists_two_mul_cesaro_sub_eq_one :
    ¬ ∃ e : HolomorphicOnDisc, (2 : ℂ) • cesaroHolomorphicCLM e - e = 1 := by
  rintro ⟨e, he⟩
  have h0 := congrArg (fun f ↦ taylorCoeffCLM 0 f) he
  have h1 := congrArg (fun f ↦ taylorCoeffCLM 1 f) he
  rw [map_sub, map_smul, taylorCoeffCLM_apply, taylorCoeffCLM_apply, taylorCoeffCLM_apply,
    taylorCoeff_cesaroHolomorphicCLM, Finset.range_one, Finset.sum_singleton,
    ← map_one ofPolynomial, taylorCoeff_ofPolynomial, AddMonoidAlgebra.coeff_one_zero] at h0
  rw [map_sub, map_smul, taylorCoeffCLM_apply, taylorCoeffCLM_apply, taylorCoeffCLM_apply,
    taylorCoeff_cesaroHolomorphicCLM, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, ← map_one ofPolynomial, taylorCoeff_ofPolynomial,
    Polynomial.coeff_one] at h1
  norm_num at h0 h1
  have ha0 : taylorCoeff e 0 = 1 := by linear_combination h0
  have ha0' : taylorCoeff e 0 = 0 := by linear_combination h1
  rw [ha0] at ha0'
  exact one_ne_zero ha0'

/-- Consequently, there is no $e \in VH(\mathbb{D})$ solving $(2 \mathsf{C} - I) e = 1$. -/
theorem not_exists_two_mul_cesaroLog_sub_eq_one :
    ¬ ∃ e : LogGrowthHolomorphic,
      (2 : ℂ) • cesaroLogCLM e - e = LogGrowthHolomorphic.ofPolynomial 1 := by
  rintro ⟨e, he⟩
  refine not_exists_two_mul_cesaro_sub_eq_one ⟨e.toHolomorphic, ?_⟩
  have h := congrArg LogGrowthHolomorphic.toHolomorphic he
  simpa [toHolomorphic_cesaroLogCLM] using h

end SignDiscrepancyCounterexample

/-! ### Counterexample 2: Half-integer boundary at $\lambda = (1 + i)^{-1}$ -/

section StrictInequalityBoundaryCounterexample

/-- For $\lambda = (1 + i)^{-1}$, we have $\mathrm{Re}\,\lambda = 1/2 > 0$. -/
theorem one_plus_I_inv_re_pos : 0 < ((1 + Complex.I)⁻¹).re := by
  have hre : ((1 + Complex.I)⁻¹).re = 1 / 2 := by
    rw [Complex.inv_re, Complex.normSq_apply]
    simp
    norm_num
  linarith

/-- For $\lambda = (1 + i)^{-1}$, $\lambda \neq 1/(n + 1)$ for every $n \in \mathbb{N}$. -/
theorem one_plus_I_inv_ne_inv_nat_succ (n : ℕ) :
    (1 + Complex.I)⁻¹ ≠ 1 / (((n + 1 : ℕ) : ℂ)) := by
  intro heq
  have hinv := congrArg Inv.inv heq
  rw [inv_inv, one_div, inv_inv] at hinv
  have him := congrArg Complex.im hinv
  simp at him

/-- At $\lambda = (1 + i)^{-1}$, we have $\mathrm{Re}(1/\lambda) = 1$, so there is no
$m \in \mathbb{N}$ satisfying the strict inequality $m < \mathrm{Re}(1/\lambda) < m + 1$. -/
theorem not_exists_nat_lt_re_inv_lt_succ_at_one_plus_I_inv :
    ¬ ∃ m : ℕ, (m : ℝ) < (1 / (1 + Complex.I)⁻¹).re ∧
      (1 / (1 + Complex.I)⁻¹).re < (m : ℝ) + 1 := by
  rintro ⟨m, hm1, hm2⟩
  have hre : (1 / (1 + Complex.I)⁻¹).re = 1 := by
    rw [one_div, inv_inv]
    simp
  rw [hre] at hm1 hm2
  have hm_lt : m < 1 := by exact_mod_cast hm1
  have hm_gt : 1 < m + 1 := by exact_mod_cast hm2
  omega

end StrictInequalityBoundaryCounterexample

end Papers.arxiv_2409_11371
