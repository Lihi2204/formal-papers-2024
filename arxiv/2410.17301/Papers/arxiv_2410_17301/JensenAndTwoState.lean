module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suei-Wen Chen, "A Fuzzy Decomposition
   Method to Establish Functional Inequalities", arXiv:2410.17301,
   https://arxiv.org/abs/2410.17301. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17301.FunctionalInequalities

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite Jensen Inequalities for Dirichlet Kernels and Two-State Chain Constants

Finite-sum Jensen inequalities for the three convex Dirichlet kernels from Section 3 (lines 272–278
and 318–319) and exact Poincaré, modified log-Sobolev, and log-Sobolev constants for the
symmetric two-state continuous-time Markov chain on `Fin 2` from Example 2.1 (Section 2,
lines 257–261) of Suei-Wen Chen, *A Fuzzy Decomposition Method to Establish Functional
Inequalities* (`arXiv:2410.17301`):

- Finite Jensen inequalities (`jensen_sq_sub`, `jensen_sub_mul_log_sub`, `jensen_sqrt_sub_sq`)
  for $\Psi(u, v) = (u - v)^2$, $(u - v)(\log u - \log v)$, and $(\sqrt{u} - \sqrt{v})^2$.
- Symmetric two-state generator `twoStateGen q` and uniform stationary distribution
  `uniformFinTwo` on `Fin 2`.
- Exact functional-inequality constants $\lambda(Q) = 2q$, $\alpha(Q) = 4q$, and $\rho(Q) = q$
  for `twoStateGen q` when $q \ge 0$.

## Main declarations

- `Papers.arxiv_2410_17301.jensen_sq_sub`: finite Jensen inequality for $(u - v)^2$.
- `Papers.arxiv_2410_17301.jensen_sub_mul_log_sub`: finite Jensen inequality for
  $(u - v)(\log u - \log v)$.
- `Papers.arxiv_2410_17301.jensen_sqrt_sub_sq`: finite Jensen inequality for
  $(\sqrt{u} - \sqrt{v})^2$.
- `Papers.arxiv_2410_17301.uniformFinTwo`, `Papers.arxiv_2410_17301.twoStateGen`:
  symmetric two-state Markov chain on `Fin 2`.
- `Papers.arxiv_2410_17301.poincareConstant_twoStateGen`,
  `Papers.arxiv_2410_17301.mlsiConstant_twoStateGen`,
  `Papers.arxiv_2410_17301.lsiConstant_twoStateGen`: exact constants $2q, 4q, q$.

## Source correspondence

`main.tex` (`arXiv:2410.17301`):
- Section 3 (lines 272–278, 318–319): `jensen_sq_sub`, `jensen_sub_mul_log_sub`,
  `jensen_sqrt_sub_sq`.
- Section 2, Example 2.1 (lines 257–261): `uniformFinTwo`, `twoStateGen`,
  `poincareConstant_twoStateGen`, `mlsiConstant_twoStateGen`, `lsiConstant_twoStateGen`.

## Formalization Notes

None in this module; the exact two-state constant $\rho(\hat{Q}) = \hat{Q}(0, 1)$ proved in
`lsiConstant_twoStateGen` is used in `GluedGraphBounds.lean` to establish the sharp repaired
log-Sobolev bound for Example 2.1.
-/

@[expose] public section

namespace Papers.arxiv_2410_17301

open scoped BigOperators Matrix
open Finset ProbabilityTheory

/-! ### 1. Finite Jensen Inequalities for the Three Dirichlet Kernels -/

section FiniteJensen

variable {ι : Type*} [Fintype ι]

/-- Finite Jensen inequality for $\Psi(u, v) = (u - v)^2$ (Section 3, line 319). -/
theorem jensen_sq_sub {w u v : ι → ℝ} (hw : ∀ p : ι, 0 ≤ w p) (hw1 : ∑ p : ι, w p = 1) :
    ((∑ p : ι, w p * u p) - ∑ p : ι, w p * v p) ^ 2 ≤
      ∑ p : ι, w p * (u p - v p) ^ 2 := by
  set ubar : ℝ := ∑ p : ι, w p * u p
  set vbar : ℝ := ∑ p : ι, w p * v p
  have hnonneg : 0 ≤ ∑ p : ι, w p * ((u p - v p) - (ubar - vbar)) ^ 2 :=
    sum_nonneg fun p _ ↦ mul_nonneg (hw p) (sq_nonneg _)
  have hzero : ∑ p : ι, w p * ((u p - v p) - (ubar - vbar)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
    dsimp only [ubar, vbar]
    ring
  have hexp : ∑ p : ι, w p * ((u p - v p) - (ubar - vbar)) ^ 2 =
      (∑ p : ι, w p * (u p - v p) ^ 2) -
        2 * (ubar - vbar) * (∑ p : ι, w p * ((u p - v p) - (ubar - vbar))) -
        (ubar - vbar) ^ 2 * ∑ p : ι, w p := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hzero, hw1] at hnonneg
  linarith

/-- Finite Jensen inequality for $\Psi(u, v) = (\sqrt{u} - \sqrt{v})^2$ on $[0, \infty)^2$
(Section 3, line 319). -/
theorem jensen_sqrt_sub_sq {w u v : ι → ℝ} (hw : ∀ p : ι, 0 ≤ w p) (_hw1 : ∑ p : ι, w p = 1)
    (hu : ∀ p : ι, 0 ≤ u p) (hv : ∀ p : ι, 0 ≤ v p) :
    (Real.sqrt (∑ p : ι, w p * u p) - Real.sqrt (∑ p : ι, w p * v p)) ^ 2 ≤
      ∑ p : ι, w p * (Real.sqrt (u p) - Real.sqrt (v p)) ^ 2 := by
  set ubar : ℝ := ∑ p : ι, w p * u p
  set vbar : ℝ := ∑ p : ι, w p * v p
  have hubar : 0 ≤ ubar := sum_nonneg fun p _ ↦ mul_nonneg (hw p) (hu p)
  have hvbar : 0 ≤ vbar := sum_nonneg fun p _ ↦ mul_nonneg (hw p) (hv p)
  set C : ℝ := ∑ p : ι, w p * (Real.sqrt (u p) * Real.sqrt (v p))
  have hC_nn : 0 ≤ C :=
    sum_nonneg fun p _ ↦ mul_nonneg (hw p) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hcs_sq : C ^ 2 ≤ ubar * vbar := by
    have hdiff_nn : 0 ≤ ∑ p : ι, ∑ q : ι,
        w p * w q * (Real.sqrt (u p) * Real.sqrt (v q) - Real.sqrt (u q) * Real.sqrt (v p)) ^ 2 :=
      sum_nonneg fun p _ ↦ sum_nonneg fun q _ ↦
        mul_nonneg (mul_nonneg (hw p) (hw q)) (sq_nonneg _)
    have hexp : ∑ p : ι, ∑ q : ι,
        w p * w q * (Real.sqrt (u p) * Real.sqrt (v q) - Real.sqrt (u q) * Real.sqrt (v p)) ^ 2 =
        2 * (ubar * vbar - C ^ 2) := by
      have h1 : ∑ p : ι, ∑ q : ι, w p * w q * (Real.sqrt (u p) ^ 2 * Real.sqrt (v q) ^ 2) =
          ubar * vbar := by
        simp only [ubar, vbar]
        rw [sum_mul]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [Real.sq_sqrt (hu p), Real.sq_sqrt (hv q)]; ring
      have h2 : ∑ p : ι, ∑ q : ι, w p * w q * (Real.sqrt (u q) ^ 2 * Real.sqrt (v p) ^ 2) =
          ubar * vbar := by
        rw [sum_comm]
        simp only [ubar, vbar]
        rw [sum_mul]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [Real.sq_sqrt (hu q), Real.sq_sqrt (hv p)]; ring
      have h3 : ∑ p : ι, ∑ q : ι,
          w p * w q * (Real.sqrt (u p) * Real.sqrt (v q) * (Real.sqrt (u q) * Real.sqrt (v p))) =
          C ^ 2 := by
        simp only [C, sq, sum_mul, mul_sum]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      have hsplit : ∑ p : ι, ∑ q : ι,
          w p * w q * (Real.sqrt (u p) * Real.sqrt (v q) - Real.sqrt (u q) * Real.sqrt (v p)) ^ 2 =
          (∑ p : ι, ∑ q : ι, w p * w q * (Real.sqrt (u p) ^ 2 * Real.sqrt (v q) ^ 2)) +
          (∑ p : ι, ∑ q : ι, w p * w q * (Real.sqrt (u q) ^ 2 * Real.sqrt (v p) ^ 2)) -
          2 * ∑ p : ι, ∑ q : ι,
            w p * w q *
              (Real.sqrt (u p) * Real.sqrt (v q) * (Real.sqrt (u q) * Real.sqrt (v p))) := by
        rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun _ _ ↦ ?_
        rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit, h1, h2, h3]
      ring
    linarith
  have hC_le : C ≤ Real.sqrt ubar * Real.sqrt vbar := by
    rw [← Real.sqrt_mul hubar]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hlhs : (Real.sqrt ubar - Real.sqrt vbar) ^ 2 =
      ubar + vbar - 2 * (Real.sqrt ubar * Real.sqrt vbar) := by
    calc (Real.sqrt ubar - Real.sqrt vbar) ^ 2
        = Real.sqrt ubar ^ 2 + Real.sqrt vbar ^ 2 - 2 * (Real.sqrt ubar * Real.sqrt vbar) := by ring
      _ = ubar + vbar - 2 * (Real.sqrt ubar * Real.sqrt vbar) := by
          rw [Real.sq_sqrt hubar, Real.sq_sqrt hvbar]
  have hrhs : ∑ p : ι, w p * (Real.sqrt (u p) - Real.sqrt (v p)) ^ 2 =
      ubar + vbar - 2 * C := by
    have hsq : ∀ p : ι, w p * (Real.sqrt (u p) - Real.sqrt (v p)) ^ 2 =
        w p * u p + w p * v p - 2 * (w p * (Real.sqrt (u p) * Real.sqrt (v p))) := by
      intro p
      calc w p * (Real.sqrt (u p) - Real.sqrt (v p)) ^ 2
          = w p * (Real.sqrt (u p) ^ 2 + Real.sqrt (v p) ^ 2 -
              2 * (Real.sqrt (u p) * Real.sqrt (v p))) := by ring
        _ = w p * u p + w p * v p - 2 * (w p * (Real.sqrt (u p) * Real.sqrt (v p))) := by
            rw [Real.sq_sqrt (hu p), Real.sq_sqrt (hv p)]; ring
    simp only [hsq, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rfl
  rw [hlhs, hrhs]
  linarith

/-- Two-variable tangent-plane inequality for $\Psi(x, y) = (x - y)(\log x - \log y)$ on
$(0, \infty)^2$: $\Psi(x, y) \ge \Psi(x_0, y_0) + A(x - x_0) + B(y - y_0)$ where
$A = \log x_0 - \log y_0 + 1 - y_0 / x_0$ and $B = \log y_0 - \log x_0 + 1 - x_0 / y_0$. -/
private lemma sub_mul_log_sub_tangent_le {x y x₀ y₀ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    (x₀ - y₀) * (Real.log x₀ - Real.log y₀) +
      (Real.log x₀ - Real.log y₀ + 1 - y₀ / x₀) * (x - x₀) +
      (Real.log y₀ - Real.log x₀ + 1 - x₀ / y₀) * (y - y₀) ≤
      (x - y) * (Real.log x - Real.log y) := by
  have h1 : x - y * x₀ / y₀ ≤ x * (Real.log x - Real.log x₀ + Real.log y₀ - Real.log y) := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos hy hx₀) (mul_pos hy₀ hx))
    rw [Real.log_div (mul_pos hy hx₀).ne' (mul_pos hy₀ hx).ne',
      Real.log_mul hy.ne' hx₀.ne', Real.log_mul hy₀.ne' hx.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hx.le
    have hsimp : x * ((y * x₀) / (y₀ * x) - 1) = y * x₀ / y₀ - x := by
      field_simp [hx.ne', hy₀.ne']
    rw [hsimp] at hm
    linarith
  have h2 : y - x * y₀ / x₀ ≤ y * (Real.log y - Real.log y₀ + Real.log x₀ - Real.log x) := by
    have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos hx hy₀) (mul_pos hx₀ hy))
    rw [Real.log_div (mul_pos hx hy₀).ne' (mul_pos hx₀ hy).ne',
      Real.log_mul hx.ne' hy₀.ne', Real.log_mul hx₀.ne' hy.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hy.le
    have hsimp : y * ((x * y₀) / (x₀ * y) - 1) = x * y₀ / x₀ - y := by
      field_simp [hy.ne', hx₀.ne']
    rw [hsimp] at hm
    linarith
  have hid : (x - y) * (Real.log x - Real.log y) -
      ((x₀ - y₀) * (Real.log x₀ - Real.log y₀) +
        (Real.log x₀ - Real.log y₀ + 1 - y₀ / x₀) * (x - x₀) +
        (Real.log y₀ - Real.log x₀ + 1 - x₀ / y₀) * (y - y₀)) =
      (x * (Real.log x - Real.log x₀ + Real.log y₀ - Real.log y) - (x - y * x₀ / y₀)) +
      (y * (Real.log y - Real.log y₀ + Real.log x₀ - Real.log x) - (y - x * y₀ / x₀)) := by
    field_simp [hx₀.ne', hy₀.ne']; ring
  linarith

/-- Finite Jensen inequality for $\Psi(u, v) = (u - v)(\log u - \log v)$ on $(0, \infty)^2$
(Section 3, line 319). -/
theorem jensen_sub_mul_log_sub {w u v : ι → ℝ}
    (hw : ∀ p : ι, 0 ≤ w p) (hw1 : ∑ p : ι, w p = 1)
    (hu : ∀ p : ι, 0 < u p) (hv : ∀ p : ι, 0 < v p) :
    ((∑ p : ι, w p * u p) - ∑ p : ι, w p * v p) *
      (Real.log (∑ p : ι, w p * u p) - Real.log (∑ p : ι, w p * v p)) ≤
      ∑ p : ι, w p * ((u p - v p) * (Real.log (u p) - Real.log (v p))) := by
  set ubar : ℝ := ∑ p : ι, w p * u p
  set vbar : ℝ := ∑ p : ι, w p * v p
  have hubar : 0 < ubar := by
    have hpos : 0 < ∑ p : ι, w p := by linarith
    obtain ⟨p₀, _, hwp₀⟩ := sum_pos_iff_of_nonneg (fun p _ ↦ hw p) |>.mp hpos
    exact lt_of_lt_of_le (mul_pos hwp₀ (hu p₀))
      (single_le_sum (fun p _ ↦ mul_nonneg (hw p) (hu p).le) (mem_univ p₀))
  have hvbar : 0 < vbar := by
    have hpos : 0 < ∑ p : ι, w p := by linarith
    obtain ⟨p₀, _, hwp₀⟩ := sum_pos_iff_of_nonneg (fun p _ ↦ hw p) |>.mp hpos
    exact lt_of_lt_of_le (mul_pos hwp₀ (hv p₀))
      (single_le_sum (fun p _ ↦ mul_nonneg (hw p) (hv p).le) (mem_univ p₀))
  set A : ℝ := Real.log ubar - Real.log vbar + 1 - vbar / ubar
  set B : ℝ := Real.log vbar - Real.log ubar + 1 - ubar / vbar
  have hsum_le : ∑ p : ι, w p * ((ubar - vbar) * (Real.log ubar - Real.log vbar) +
      A * (u p - ubar) + B * (v p - vbar)) ≤
      ∑ p : ι, w p * ((u p - v p) * (Real.log (u p) - Real.log (v p))) :=
    sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
      (sub_mul_log_sub_tangent_le (hu p) (hv p) hubar hvbar) (hw p)
  have hu_zero : ∑ p : ι, w p * (u p - ubar) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
    exact sub_self ubar
  have hv_zero : ∑ p : ι, w p * (v p - vbar) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
    exact sub_self vbar
  have hlin : ∑ p : ι, w p * ((ubar - vbar) * (Real.log ubar - Real.log vbar) +
      A * (u p - ubar) + B * (v p - vbar)) =
      (ubar - vbar) * (Real.log ubar - Real.log vbar) := by
    have hsplit : ∑ p : ι, w p * ((ubar - vbar) * (Real.log ubar - Real.log vbar) +
        A * (u p - ubar) + B * (v p - vbar)) =
        (∑ p : ι, w p) * ((ubar - vbar) * (Real.log ubar - Real.log vbar)) +
        A * (∑ p : ι, w p * (u p - ubar)) +
        B * (∑ p : ι, w p * (v p - vbar)) := by
      simp only [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, hw1, hu_zero, hv_zero]
    ring
  linarith

end FiniteJensen

/-! ### 2. Exact Functional-Inequality Constants of the Symmetric Two-State Chain -/

section TwoStateChain

/-- Uniform stationary distribution $(1/2, 1/2)$ on `Fin 2`. -/
noncomputable def uniformFinTwo : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional unfolding of `uniformFinTwo`. -/
lemma uniformFinTwo_apply (i : Fin 2) : uniformFinTwo i = 1 / 2 := rfl

/-- `uniformFinTwo` is a probability distribution. -/
theorem isProbDist_uniformFinTwo : IsProbDist uniformFinTwo :=
  ⟨fun _ ↦ by norm_num [uniformFinTwo], by simp [uniformFinTwo]⟩

/-- Symmetric continuous-time Markov generator on `Fin 2` with transition rate `q` between
`0` and `1`. -/
noncomputable def twoStateGen (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then -q else q

/-- Entries of `twoStateGen q`. -/
@[simp]
theorem twoStateGen_apply (q : ℝ) (i j : Fin 2) :
    twoStateGen q i j = if i = j then -q else q :=
  rfl

/-- `twoStateGen q` is a Markov generator when `0 ≤ q`. -/
theorem isMarkovGenerator_twoStateGen {q : ℝ} (hq : 0 ≤ q) :
    IsMarkovGenerator (twoStateGen q) :=
  ⟨fun i j hij ↦ by simp [hij, hq], fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two]⟩

/-- `twoStateGen q` is reversible with respect to `uniformFinTwo`. -/
theorem isReversibleMeasure_twoStateGen (q : ℝ) :
    IsReversibleMeasure (twoStateGen q) uniformFinTwo := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [uniformFinTwo]

/-- Explicit formula for `variance uniformFinTwo f`. -/
theorem variance_uniformFinTwo (f : Fin 2 → ℝ) :
    variance uniformFinTwo f = (1 / 4 : ℝ) * (f 0 - f 1) ^ 2 := by
  rw [variance_eq_half_sum isProbDist_uniformFinTwo]
  simp only [Fin.sum_univ_two, uniformFinTwo_apply]
  ring

/-- Explicit formula for `dirichletForm (twoStateGen q) uniformFinTwo f g`. -/
theorem dirichletForm_twoStateGen {q : ℝ} (hq : 0 ≤ q) (f g : Fin 2 → ℝ) :
    dirichletForm (twoStateGen q) uniformFinTwo f g =
      (q / 2) * (f 0 - f 1) * (g 0 - g 1) := by
  rw [dirichletForm_eq_half_sum (isMarkovGenerator_twoStateGen hq)
    (isReversibleMeasure_twoStateGen q)]
  simp only [Fin.sum_univ_two, uniformFinTwo_apply, twoStateGen_apply]
  norm_num
  ring

/-- Exact Poincaré constant $\lambda(Q) = 2q$ of the symmetric two-state chain on `Fin 2`. -/
theorem poincareConstant_twoStateGen {q : ℝ} (hq : 0 ≤ q) :
    poincareConstant (twoStateGen q) uniformFinTwo = 2 * q := by
  have hex : ∃ f : Fin 2 → ℝ, (∀ i, 0 < f i) ∧ 0 < variance uniformFinTwo f := by
    refine ⟨![2, 1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [variance_uniformFinTwo]
    norm_num
  apply le_antisymm
  · have hbound := poincareConstant_mul_variance_le
      (isMarkovGenerator_twoStateGen hq) (isReversibleMeasure_twoStateGen q)
      isProbDist_uniformFinTwo.nonneg (f := ![2, 1]) (fun i ↦ by fin_cases i <;> norm_num)
    rw [variance_uniformFinTwo, dirichletForm_twoStateGen hq] at hbound
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbound
    linarith
  · refine le_poincareConstant_of_exists_pos hex (by positivity) fun f _ ↦ ?_
    rw [variance_uniformFinTwo, dirichletForm_twoStateGen hq]
    linarith [sq_nonneg (f 0 - f 1)]

/-- One-variable Gross log-Sobolev inequality on `(0, ∞)`:
$(t^2 + 1) \log((t^2 + 1) / 2) - t^2 \log(t^2) + (t - 1)^2 \ge 0$ for all $t > 0$. -/
private lemma twoState_gross_one_var {t : ℝ} (ht : 0 < t) :
    0 ≤ (t ^ 2 + 1) * Real.log ((t ^ 2 + 1) / 2) - t ^ 2 * Real.log (t ^ 2) + (t - 1) ^ 2 := by
  let ψ : ℝ → ℝ := fun r ↦
    (r ^ 2 + 1) * Real.log ((r ^ 2 + 1) / 2) - r ^ 2 * Real.log (r ^ 2) + (r - 1) ^ 2
  let ψ' : ℝ → ℝ := fun r ↦
    2 * r * Real.log ((r ^ 2 + 1) / (2 * r ^ 2)) + 2 * (r - 1)
  have hd1 : ∀ r : ℝ, 0 < r → HasDerivAt ψ (ψ' r) r := by
    intro r hr
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hr21 : 0 < r ^ 2 + 1 := by linarith
    have d_r2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have d1 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) * Real.log ((s ^ 2 + 1) / 2))
        (2 * r * Real.log ((r ^ 2 + 1) / 2) + 2 * r) r := by
      have da : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * r) r := d_r2.add_const 1
      have db : HasDerivAt (fun s : ℝ ↦ Real.log ((s ^ 2 + 1) / 2))
          ((2 * r / 2) / ((r ^ 2 + 1) / 2)) r :=
        (da.div_const 2).log (div_pos hr21 (by norm_num)).ne'
      convert da.mul db using 1
      field_simp [hr21.ne']
    have d2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.log (s ^ 2))
        (2 * r * Real.log (r ^ 2) + 2 * r) r := by
      have db : HasDerivAt (fun s : ℝ ↦ Real.log (s ^ 2)) ((2 * r) / r ^ 2) r :=
        d_r2.log hr2.ne'
      convert d_r2.mul db using 1
      field_simp [hr2.ne']
    have d3 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (r - 1)) r := by
      have ds : HasDerivAt (fun s : ℝ ↦ s - 1) 1 r := (hasDerivAt_id' r).sub_const 1
      convert (ds.pow 2) using 1
      ring
    have hlog_eq : Real.log ((r ^ 2 + 1) / (2 * r ^ 2)) =
        Real.log ((r ^ 2 + 1) / 2) - Real.log (r ^ 2) := by
      rw [show (r ^ 2 + 1) / (2 * r ^ 2) = ((r ^ 2 + 1) / 2) / r ^ 2 by ring,
        Real.log_div (div_pos hr21 (by norm_num)).ne' hr2.ne']
    convert (d1.sub d2).add d3 using 1
    dsimp only [ψ']
    rw [hlog_eq]
    ring
  have hd2 : ∀ r : ℝ, 0 < r →
      HasDerivAt ψ' (2 * Real.log ((r ^ 2 + 1) / (2 * r ^ 2)) +
        (2 * r ^ 2 - 2) / (r ^ 2 + 1)) r := by
    intro r hr
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hr21 : 0 < r ^ 2 + 1 := by linarith
    have hs : 0 < (r ^ 2 + 1) / (2 * r ^ 2) := div_pos hr21 (mul_pos (by norm_num) hr2)
    have d_quot : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) / (2 * s ^ 2))
        ((2 * r * (2 * r ^ 2) - (r ^ 2 + 1) * (4 * r)) / (2 * r ^ 2) ^ 2) r := by
      have dn : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 1) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const 1
      have dd : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (2 * (2 * r)) r := by
        simpa using (hasDerivAt_pow 2 r).const_mul 2
      convert dn.div dd (mul_pos (by norm_num) hr2).ne' using 1
      ring
    have d_log : HasDerivAt (fun s : ℝ ↦ Real.log ((s ^ 2 + 1) / (2 * s ^ 2)))
        (((2 * r * (2 * r ^ 2) - (r ^ 2 + 1) * (4 * r)) / (2 * r ^ 2) ^ 2) /
          ((r ^ 2 + 1) / (2 * r ^ 2))) r :=
      d_quot.log hs.ne'
    have d1 : HasDerivAt (fun s : ℝ ↦ 2 * s * Real.log ((s ^ 2 + 1) / (2 * s ^ 2)))
        (2 * Real.log ((r ^ 2 + 1) / (2 * r ^ 2)) +
          2 * r * (((2 * r * (2 * r ^ 2) - (r ^ 2 + 1) * (4 * r)) / (2 * r ^ 2) ^ 2) /
            ((r ^ 2 + 1) / (2 * r ^ 2)))) r := by
      have d2r : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 r := by
        simpa using (hasDerivAt_id' r).const_mul 2
      exact d2r.mul d_log
    have d2 : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1)) 2 r := by
      simpa using ((hasDerivAt_id' r).sub_const 1).const_mul 2
    convert d1.add d2 using 1
    field_simp [hr.ne', hr21.ne']; ring
  have hmono_ψ' : MonotoneOn ψ' (Set.Ioi (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun r hr ↦ (hd2 r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd2 r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    have hr0 : 0 < r := interior_subset hr
    rw [(hd2 r hr0).deriv]
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
    have hr21 : 0 < r ^ 2 + 1 := by linarith
    set s : ℝ := (r ^ 2 + 1) / (2 * r ^ 2)
    have hs : 0 < s := div_pos hr21 (mul_pos (by norm_num) hr2)
    have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hs)
    rw [one_div, Real.log_inv] at hlog
    have halg : (2 * r ^ 2 - 2) / (r ^ 2 + 1) = 2 * (s⁻¹ - 1) := by
      dsimp only [s]; field_simp [hr0.ne', hr21.ne']; ring
    linarith
  have hψ1 : ψ 1 = 0 := by
    dsimp only [ψ]
    norm_num
  have hψ'1 : ψ' 1 = 0 := by
    dsimp only [ψ']
    norm_num
  rcases le_total t 1 with ht1 | ht1
  · have hanti : AntitoneOn ψ (Set.Ioc (0 : ℝ) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun r hr ↦ (hd1 r hr.1).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hd1 r (interior_subset hr).1).differentiableAt.differentiableWithinAt)
        fun r hr ↦ ?_
      have hrm := interior_subset hr
      rw [(hd1 r hrm.1).deriv]
      have hle := hmono_ψ' hrm.1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hrm.2
      linarith
    have hge := hanti ⟨ht, ht1⟩ ⟨by norm_num, le_rfl⟩ ht1
    linarith
  · have hmono : MonotoneOn ψ (Set.Ici (1 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun r hr ↦ (hd1 r (lt_of_lt_of_le zero_lt_one hr)).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hd1 r (lt_of_lt_of_le zero_lt_one
          (interior_subset hr))).differentiableAt.differentiableWithinAt)
        fun r hr ↦ ?_
      have hrm := interior_subset hr
      rw [(hd1 r (lt_of_lt_of_le zero_lt_one hrm)).deriv]
      have hge := hmono_ψ' (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
        (lt_of_lt_of_le zero_lt_one hrm) hrm
      linarith
    have hge := hmono (by norm_num : (1 : ℝ) ∈ Set.Ici 1) ht1 ht1
    linarith

/-- Two-variable Gross log-Sobolev inequality: for all $u, v > 0$,
$\frac{u \log u + v \log v}{2} - \frac{u + v}{2} \log\left(\frac{u + v}{2}\right) \le
  \frac{1}{2}(\sqrt{u} - \sqrt{v})^2$. -/
private lemma twoState_gross_two_var {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (1 / 2 : ℝ) * (u * Real.log u + v * Real.log v) -
      ((u + v) / 2) * Real.log ((u + v) / 2) ≤
      (1 / 2 : ℝ) * (Real.sqrt u - Real.sqrt v) ^ 2 := by
  set a : ℝ := Real.sqrt u
  set b : ℝ := Real.sqrt v
  have ha : 0 < a := Real.sqrt_pos.mpr hu
  have hb : 0 < b := Real.sqrt_pos.mpr hv
  have ha2 : a ^ 2 = u := Real.sq_sqrt hu.le
  have hb2 : b ^ 2 = v := Real.sq_sqrt hv.le
  set t : ℝ := a / b
  have ht : 0 < t := div_pos ha hb
  have h1 := twoState_gross_one_var ht
  have h2 := mul_le_mul_of_nonneg_left h1 hv.le
  have ht2 : v * t ^ 2 = u := by
    dsimp only [t]; rw [← hb2]; field_simp [hb.ne']; linarith [ha2]
  have hsqrt_t : b * (t - 1) = a - b := by
    dsimp only [t]; field_simp [hb.ne']
  have hterm1 : v * ((t ^ 2 + 1) * Real.log ((t ^ 2 + 1) / 2)) =
      (u + v) * (Real.log ((u + v) / 2) - Real.log v) := by
    have hq : (t ^ 2 + 1) / 2 = ((u + v) / 2) / v := by
      have : v * t ^ 2 = u := ht2
      field_simp [hv.ne']; linarith
    rw [hq, Real.log_div (div_pos (add_pos hu hv) (by norm_num)).ne' hv.ne']
    have hv_t2 : v * (t ^ 2 + 1) = u + v := by linarith
    calc v * ((t ^ 2 + 1) * (Real.log ((u + v) / 2) - Real.log v))
        = (v * (t ^ 2 + 1)) * (Real.log ((u + v) / 2) - Real.log v) := by ring
      _ = (u + v) * (Real.log ((u + v) / 2) - Real.log v) := by rw [hv_t2]
  have hterm2 : v * (t ^ 2 * Real.log (t ^ 2)) = u * (Real.log u - Real.log v) := by
    have hq : t ^ 2 = u / v := by
      rw [eq_div_iff hv.ne']; linarith [ht2]
    rw [hq, Real.log_div hu.ne' hv.ne']
    calc v * ((u / v) * (Real.log u - Real.log v))
        = (v * (u / v)) * (Real.log u - Real.log v) := by ring
      _ = u * (Real.log u - Real.log v) := by rw [mul_div_cancel₀ u hv.ne']
  have hterm3 : v * (t - 1) ^ 2 = (a - b) ^ 2 := by
    calc v * (t - 1) ^ 2 = (b * (t - 1)) ^ 2 := by rw [← hb2]; ring
      _ = (a - b) ^ 2 := by rw [hsqrt_t]
  have hexp : v * ((t ^ 2 + 1) * Real.log ((t ^ 2 + 1) / 2) -
      t ^ 2 * Real.log (t ^ 2) + (t - 1) ^ 2) =
      (u + v) * (Real.log ((u + v) / 2) - Real.log v) -
        u * (Real.log u - Real.log v) + (a - b) ^ 2 := by
    calc v * ((t ^ 2 + 1) * Real.log ((t ^ 2 + 1) / 2) -
          t ^ 2 * Real.log (t ^ 2) + (t - 1) ^ 2)
        = v * ((t ^ 2 + 1) * Real.log ((t ^ 2 + 1) / 2)) -
          v * (t ^ 2 * Real.log (t ^ 2)) + v * (t - 1) ^ 2 := by ring
      _ = _ := by rw [hterm1, hterm2, hterm3]
  rw [hexp] at h2
  linarith

/-- Positivity of `entropy uniformFinTwo ![2, 1]`. -/
private lemma entropy_uniformFinTwo_two_one_pos :
    0 < entropy uniformFinTwo ![2, 1] := by
  simp only [entropy_def, expectation_def, Fin.sum_univ_two, uniformFinTwo_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.log_one]
  have hlog_comb : 0 < Real.log (32 / 27) := Real.log_pos (by norm_num)
  have hid : Real.log (32 / 27) = 2 * Real.log 2 - 3 * Real.log (3 / 2) := by
    have h1 : (32 : ℝ) / 27 = (2 : ℝ) ^ (2 : ℕ) / (3 / 2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have hnum : (1 / 2 : ℝ) * 2 + (1 / 2 : ℝ) * 1 = 3 / 2 := by norm_num
  rw [hnum]
  linarith

/-- Exact log-Sobolev constant $\rho(Q) = q$ of the symmetric two-state chain on `Fin 2`. -/
theorem lsiConstant_twoStateGen {q : ℝ} (hq : 0 ≤ q) :
    lsiConstant (twoStateGen q) uniformFinTwo = q := by
  have hex : ∃ f : Fin 2 → ℝ, (∀ i, 0 < f i) ∧ 0 < entropy uniformFinTwo f :=
    ⟨![2, 1], fun i ↦ by fin_cases i <;> norm_num, entropy_uniformFinTwo_two_one_pos⟩
  have hge : q ≤ lsiConstant (twoStateGen q) uniformFinTwo := by
    refine le_lsiConstant_of_exists_pos hex hq fun f hf ↦ ?_
    rw [dirichletForm_twoStateGen hq]
    have hent : entropy uniformFinTwo f =
        (1 / 2 : ℝ) * (f 0 * Real.log (f 0) + f 1 * Real.log (f 1)) -
          ((f 0 + f 1) / 2) * Real.log ((f 0 + f 1) / 2) := by
      simp only [entropy_def, expectation_def, Fin.sum_univ_two, uniformFinTwo_apply]
      have havg : (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 1 = (f 0 + f 1) / 2 := by ring
      rw [havg]
      ring
    have hgross := twoState_gross_two_var (hf 0) (hf 1)
    rw [← hent] at hgross
    calc q * entropy uniformFinTwo f
        ≤ q * ((1 / 2 : ℝ) * (Real.sqrt (f 0) - Real.sqrt (f 1)) ^ 2) :=
          mul_le_mul_of_nonneg_left hgross hq
      _ = q / 2 * (Real.sqrt (f 0) - Real.sqrt (f 1)) *
            (Real.sqrt (f 0) - Real.sqrt (f 1)) := by ring
  have hle : lsiConstant (twoStateGen q) uniformFinTwo ≤ q := by
    have hex_var : ∃ f : Fin 2 → ℝ, (∀ i, 0 < f i) ∧ 0 < variance uniformFinTwo f := by
      refine ⟨![2, 1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
      rw [variance_uniformFinTwo]; norm_num
    have h1 := four_mul_lsiConstant_le_mlsiConstant
      (isMarkovGenerator_twoStateGen hq) (isReversibleMeasure_twoStateGen q)
      isProbDist_uniformFinTwo.nonneg hex
    have h2 := mlsiConstant_le_two_mul_poincareConstant
      (isMarkovGenerator_twoStateGen hq) (isReversibleMeasure_twoStateGen q)
      isProbDist_uniformFinTwo hex_var
    rw [poincareConstant_twoStateGen hq] at h2
    linarith
  exact le_antisymm hle hge

/-- Exact modified log-Sobolev constant $\alpha(Q) = 4q$ of the symmetric two-state chain on
`Fin 2`. -/
theorem mlsiConstant_twoStateGen {q : ℝ} (hq : 0 ≤ q) :
    mlsiConstant (twoStateGen q) uniformFinTwo = 4 * q := by
  have hex_ent : ∃ f : Fin 2 → ℝ, (∀ i, 0 < f i) ∧ 0 < entropy uniformFinTwo f :=
    ⟨![2, 1], fun i ↦ by fin_cases i <;> norm_num, entropy_uniformFinTwo_two_one_pos⟩
  have hex_var : ∃ f : Fin 2 → ℝ, (∀ i, 0 < f i) ∧ 0 < variance uniformFinTwo f := by
    refine ⟨![2, 1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [variance_uniformFinTwo]; norm_num
  have h1 := four_mul_lsiConstant_le_mlsiConstant
    (isMarkovGenerator_twoStateGen hq) (isReversibleMeasure_twoStateGen q)
    isProbDist_uniformFinTwo.nonneg hex_ent
  have h2 := mlsiConstant_le_two_mul_poincareConstant
    (isMarkovGenerator_twoStateGen hq) (isReversibleMeasure_twoStateGen q)
    isProbDist_uniformFinTwo hex_var
  rw [lsiConstant_twoStateGen hq] at h1
  rw [poincareConstant_twoStateGen hq] at h2
  linarith

end TwoStateChain

end Papers.arxiv_2410_17301
