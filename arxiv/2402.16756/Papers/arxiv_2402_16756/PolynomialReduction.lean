module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Daniels, Nghiem V. Nguyen, "Exact
   Jacobi elliptic solutions of the $abcd$-system", arXiv:2402.16756,
   https://arxiv.org/abs/2402.16756. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16756.Preliminaries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Polynomial Reduction of the Traveling-Wave $abcd$-ODE System

This module derives the exact algebraic polynomial expansion obtained by substituting a finite
cnoidal ansatz `cnoidalEval c n lam m` into the traveling-wave $abcd$-ODE system, in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2402_16756.quadCoeff`: coefficient of $\mathrm{cn}^q(\lambda \xi, m)$ in the
  product derivative $(\eta w)' / (-\lambda\,\mathrm{sn}\,\mathrm{dn})$.
* `Papers.arxiv_2402_16756.thirdDerivCoeff`: coefficient of $\mathrm{cn}^q(\lambda \xi, m)$ in
  $\eta''' / (-\lambda\,\mathrm{sn}\,\mathrm{dn})$.
* `Papers.arxiv_2402_16756.abcdCoeff1`, `Papers.arxiv_2402_16756.abcdCoeff2`: the polynomial
  coefficients $h_{1,q}$ and $h_{2,q}$ in the reduced algebraic system.
* `Papers.arxiv_2402_16756.isAbcdOdeSolution_cnoidalEval_iff`: equivalence between solving the
  traveling-wave $abcd$-ODE system and vanishing of all coefficients $h_{1,q} = h_{2,q} = 0$ for
  $q \le 2n$ when $n \ge 1$, $\lambda \ne 0$, and $m^2 \le 1$.
* Explicit coefficient evaluations at $n = 2$ (`abcdCoeff1_two_*`, `abcdCoeff2_two_*`) and at
  $n = 4$ (`abcdCoeff1_four_even_*`, `abcdCoeff2_four_even_*`).

## Source correspondence

* Section 3 of `abcdsystem.tex`:
  - `abcdCoeff1`, `abcdCoeff2`, `isAbcdOdeSolution_cnoidalEval_iff`: polynomial expansion
    \eqref{eqn:h-pq} and vanishing of individual coefficients.
  - `abcdCoeff1_two_*`, `abcdCoeff2_two_*`: the eight algebraic equations \eqref{coeffs 1}.
  - `abcdCoeff1_four_even_*`, `abcdCoeff2_four_even_*`: the reduced five algebraic equations
    \eqref{coeffs 2 red} for $c = 0$ and $j_1 = j_3 = k_1 = 0$.

## Formalization Notes

* In equation (3.8) of `abcdsystem.tex`, the
  last term of $\tilde{h}_{1,0}$ (coming from $w'$) is misprinted as $+\sigma k_1^2 k_2$ instead of
  $+k_1$; `abcdCoeff1` derives the exact coefficient directly from the ODE, and both expressions
  agree under the subsequent specialization $j_1 = j_3 = k_1 = 0$ in \eqref{coeffs 2 red}.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_16756

open TauCeti.Real Finset

/-! ### Polynomial coefficients of derivatives of cnoidal sums -/

/-- Coefficient of `jacobiCnExt m (lam * ξ) ^ q` in
`(cnoidalEval j n lam m * cnoidalEval k n lam m)'` divided by
`-lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)`. -/
def quadCoeff (j k : ℕ → ℝ) (n q : ℕ) : ℝ :=
  ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
    if r + s = q + 1 then ((q + 1 : ℕ) : ℝ) * j r * k s else 0

/-- Coefficient of `jacobiCnExt m (lam * ξ) ^ q` in `deriv^[3] (cnoidalEval c n lam m)` divided by
`-lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)`. -/
def thirdDerivCoeff (c : ℕ → ℝ) (n : ℕ) (lam m : ℝ) (q : ℕ) : ℝ :=
  (if 2 ≤ q ∧ q - 1 ≤ n then
      -lam ^ 2 * ((q - 1 : ℕ) : ℝ) * (q : ℝ) * ((q + 1 : ℕ) : ℝ) * m ^ 2 * c (q - 1)
    else 0) +
  (if q + 1 ≤ n then
      -lam ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 3 * (1 - 2 * m ^ 2) * c (q + 1)
    else 0) +
  (if q + 3 ≤ n then
      -lam ^ 2 * ((q + 3 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) *
        (m ^ 2 - 1) * c (q + 3)
    else 0)

/-- Coefficient `h_{1, q}` of `jacobiCnExt m (lam * ξ) ^ q` in the first equation of the reduced
traveling-wave $abcd$-ODE system after factoring out `-lam * sn * dn`. -/
def abcdCoeff1 (j k : ℕ → ℝ) (n : ℕ) (a b lam m sig : ℝ) (q : ℕ) : ℝ :=
  (if q + 1 ≤ n then -sig * ((q + 1 : ℕ) : ℝ) * j (q + 1) + ((q + 1 : ℕ) : ℝ) * k (q + 1)
    else 0) +
  quadCoeff j k n q +
  a * thirdDerivCoeff k n lam m q +
  b * sig * thirdDerivCoeff j n lam m q

/-- Coefficient `h_{2, q}` of `jacobiCnExt m (lam * ξ) ^ q` in the second equation of the reduced
traveling-wave $abcd$-ODE system after factoring out `-lam * sn * dn`. -/
def abcdCoeff2 (j k : ℕ → ℝ) (n : ℕ) (c d lam m sig : ℝ) (q : ℕ) : ℝ :=
  (if q + 1 ≤ n then -sig * ((q + 1 : ℕ) : ℝ) * k (q + 1) + ((q + 1 : ℕ) : ℝ) * j (q + 1)
    else 0) +
  (1 / 2 : ℝ) * quadCoeff k k n q +
  c * thirdDerivCoeff j n lam m q +
  d * sig * thirdDerivCoeff k n lam m q

/-- Unfolding identity for `quadCoeff`. -/
theorem quadCoeff_def (j k : ℕ → ℝ) (n q : ℕ) :
    quadCoeff j k n q =
      ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
        if r + s = q + 1 then ((q + 1 : ℕ) : ℝ) * j r * k s else 0 :=
  rfl

/-- Unfolding identity for `thirdDerivCoeff`. -/
theorem thirdDerivCoeff_def (c : ℕ → ℝ) (n : ℕ) (lam m : ℝ) (q : ℕ) :
    thirdDerivCoeff c n lam m q =
      (if 2 ≤ q ∧ q - 1 ≤ n then
          -lam ^ 2 * ((q - 1 : ℕ) : ℝ) * (q : ℝ) * ((q + 1 : ℕ) : ℝ) * m ^ 2 * c (q - 1)
        else 0) +
      (if q + 1 ≤ n then
          -lam ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 3 * (1 - 2 * m ^ 2) * c (q + 1)
        else 0) +
      (if q + 3 ≤ n then
          -lam ^ 2 * ((q + 3 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) *
            (m ^ 2 - 1) * c (q + 3)
        else 0) :=
  rfl

/-- Unfolding identity for `abcdCoeff1`. -/
theorem abcdCoeff1_def (j k : ℕ → ℝ) (n : ℕ) (a b lam m sig : ℝ) (q : ℕ) :
    abcdCoeff1 j k n a b lam m sig q =
      (if q + 1 ≤ n then -sig * ((q + 1 : ℕ) : ℝ) * j (q + 1) + ((q + 1 : ℕ) : ℝ) * k (q + 1)
        else 0) +
      quadCoeff j k n q +
      a * thirdDerivCoeff k n lam m q +
      b * sig * thirdDerivCoeff j n lam m q :=
  rfl

/-- Unfolding identity for `abcdCoeff2`. -/
theorem abcdCoeff2_def (j k : ℕ → ℝ) (n : ℕ) (c d lam m sig : ℝ) (q : ℕ) :
    abcdCoeff2 j k n c d lam m sig q =
      (if q + 1 ≤ n then -sig * ((q + 1 : ℕ) : ℝ) * k (q + 1) + ((q + 1 : ℕ) : ℝ) * j (q + 1)
        else 0) +
      (1 / 2 : ℝ) * quadCoeff k k n q +
      c * thirdDerivCoeff j n lam m q +
      d * sig * thirdDerivCoeff k n lam m q :=
  rfl

/-! ### Exact polynomial expansion of the traveling-wave ODE residuals -/

private lemma deriv_cnoidalEval_eq_sum (c : ℕ → ℝ) (n : ℕ) (lam m ξ : ℝ) :
    deriv (cnoidalEval c n lam m) ξ =
      -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
        ∑ q ∈ range (2 * n + 1),
          (if q + 1 ≤ n then ((q + 1 : ℕ) : ℝ) * c (q + 1) else 0) *
            jacobiCnExt m (lam * ξ) ^ q := by
  rw [deriv_cnoidalEval]
  set S := -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)
  set C := jacobiCnExt m (lam * ξ)
  have hL : ∑ r ∈ range (n + 1),
      c r * (-(r : ℝ) * lam * C ^ (r - 1) * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) =
      S * ∑ r ∈ range (n + 1), (r : ℝ) * c r * C ^ (r - 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    dsimp [S]
    ring
  rw [hL]
  congr 1
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hR : ∑ q ∈ range (2 * n + 1),
        (if q + 1 ≤ n then ((q + 1 : ℕ) : ℝ) * c (q + 1) else 0) * C ^ q =
        ∑ q ∈ range n, ((q + 1 : ℕ) : ℝ) * c (q + 1) * C ^ q := by
      have hsub : range n ⊆ range (2 * n + 1) := range_mono (by omega)
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun q hq ↦ ?_
        have hle : q + 1 ≤ n := by
          rw [mem_range] at hq
          omega
        simp [hle]
      · intro q _ hq
        have hnot : ¬ (q + 1 ≤ n) := by
          rw [mem_range] at hq
          omega
        simp [hnot]
    rw [hR, sum_range_succ']
    simp

private lemma deriv_prod_cnoidalEval_eq_sum (j k : ℕ → ℝ) (n : ℕ) (lam m ξ : ℝ) :
    deriv (fun u ↦ cnoidalEval j n lam m u * cnoidalEval k n lam m u) ξ =
      -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
        ∑ q ∈ range (2 * n + 1), quadCoeff j k n q * jacobiCnExt m (lam * ξ) ^ q := by
  have hj : DifferentiableAt ℝ (cnoidalEval j n lam m) ξ :=
    (contDiff_cnoidalEval j n lam m (k := 1)).differentiable (by decide) ξ
  have hk : DifferentiableAt ℝ (cnoidalEval k n lam m) ξ :=
    (contDiff_cnoidalEval k n lam m (k := 1)).differentiable (by decide) ξ
  rw [deriv_fun_mul hj hk, deriv_cnoidalEval, deriv_cnoidalEval]
  set S := -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)
  set C := jacobiCnExt m (lam * ξ)
  have h1 : (∑ r ∈ range (n + 1),
      j r * (-(r : ℝ) * lam * C ^ (r - 1) * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ))) *
      cnoidalEval k n lam m ξ +
      cnoidalEval j n lam m ξ *
      (∑ s ∈ range (n + 1),
        k s * (-(s : ℝ) * lam * C ^ (s - 1) * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ))) =
      S * ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
        ((r + s : ℕ) : ℝ) * j r * k s * C ^ (r + s - 1) := by
    have hL : (∑ r ∈ range (n + 1),
        j r * (-(r : ℝ) * lam * C ^ (r - 1) * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ))) *
        cnoidalEval k n lam m ξ =
        ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
          j r * (-(r : ℝ) * lam * C ^ (r - 1) * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) *
            (k s * C ^ s) := by
      simp only [cnoidalEval_def]
      rw [sum_mul]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [mul_sum]
    have hR : cnoidalEval j n lam m ξ *
        (∑ s ∈ range (n + 1),
          k s * (-(s : ℝ) * lam * C ^ (s - 1) *
            jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ))) =
        ∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1),
          (j r * C ^ r) * (k s * (-(s : ℝ) * lam * C ^ (s - 1) *
            jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ))) := by
      simp only [cnoidalEval_def]
      rw [sum_mul]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [mul_sum]
    rw [hL, hR, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    dsimp [S, C]
    rcases r with _ | r'
    · rcases s with _ | s'
      · simp
      · simp only [zero_add, CharP.cast_eq_zero]
        ring
    · rcases s with _ | s'
      · simp only [add_zero, CharP.cast_eq_zero]
        ring
      · simp only [Nat.add_sub_cancel]
        have hpow1 : C ^ r' * C ^ (s' + 1) = C ^ (r' + 1 + s') := by
          rw [← pow_add]
          congr 1
          omega
        have hpow2 : C ^ (r' + 1) * C ^ s' = C ^ (r' + 1 + s') := by
          rw [← pow_add]
        calc
          j (r' + 1) * (-((r' + 1 : ℕ) : ℝ) * lam * C ^ r' *
                jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)) * (k (s' + 1) * C ^ (s' + 1)) +
              j (r' + 1) * C ^ (r' + 1) * (k (s' + 1) * (-((s' + 1 : ℕ) : ℝ) * lam *
                C ^ s' * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)))
            = S * (((r' + 1 : ℕ) : ℝ) * j (r' + 1) * k (s' + 1) * (C ^ r' * C ^ (s' + 1)) +
                ((s' + 1 : ℕ) : ℝ) * j (r' + 1) * k (s' + 1) * (C ^ (r' + 1) * C ^ s')) := by
                dsimp [S]
                ring
          _ = S * ((((r' + 1 : ℕ) : ℝ) + ((s' + 1 : ℕ) : ℝ)) * j (r' + 1) * k (s' + 1) *
                C ^ (r' + 1 + s')) := by
                rw [hpow1, hpow2]
                ring
          _ = -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
                (((r' + 1 + (s' + 1) : ℕ) : ℝ) * j (r' + 1) * k (s' + 1) *
                  jacobiCnExt m (lam * ξ) ^ (r' + 1 + (s' + 1) - 1)) := by
                have hsub : r' + 1 + (s' + 1) - 1 = r' + 1 + s' := by omega
                rw [hsub]
                push_cast
                rfl
  rw [h1]
  congr 1
  simp only [quadCoeff, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r hr ↦ ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs ↦ ?_
  rcases eq_or_ne (r + s) 0 with hrs | hrs
  · simp [hrs]
  · have hlt : r + s - 1 ∈ range (2 * n + 1) := by
      rw [mem_range] at hr hs ⊢
      omega
    rw [sum_eq_single (r + s - 1)]
    · have heq : (r + s - 1) + 1 = r + s := by omega
      simp [heq]
    · intro q' _ hq'
      have hne : r + s ≠ q' + 1 := by omega
      simp [hne]
    · intro hnot
      exact False.elim (hnot hlt)

private lemma sum_range_shift_sub_one (f : ℕ → ℝ) (n : ℕ) :
    ∑ q ∈ range (2 * n + 1), (if 2 ≤ q ∧ q - 1 ≤ n then f (q - 1) else 0) =
      ∑ r ∈ range (n + 1), if 1 ≤ r then f r else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun q _ ↦ q - 1) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_range] at hq ⊢
    omega
  · intro q₁ hq₁ q₂ hq₂ h
    simp only [mem_filter, mem_range] at hq₁ hq₂
    omega
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    refine ⟨r + 1, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    omega
  · intro q _
    rfl

private lemma sum_range_shift_add (f : ℕ → ℝ) (n k : ℕ) :
    ∑ q ∈ range (2 * n + 1), (if q + k ≤ n then f (q + k) else 0) =
      ∑ r ∈ range (n + 1), if k ≤ r then f r else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun q _ ↦ q + k) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_range] at hq ⊢
    omega
  · intro q₁ _ q₂ _ h
    omega
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    refine ⟨r - k, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    omega
  · intro q _
    rfl

private lemma deriv3_cnoidalEval_eq_sum (c : ℕ → ℝ) (n : ℕ) (lam m ξ : ℝ) :
    deriv (deriv (deriv (cnoidalEval c n lam m))) ξ =
      -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
        ∑ q ∈ range (2 * n + 1), thirdDerivCoeff c n lam m q * jacobiCnExt m (lam * ξ) ^ q := by
  rw [deriv_deriv_deriv_cnoidalEval]
  set S := -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)
  set C := jacobiCnExt m (lam * ξ)
  have h1 : ∑ r ∈ range (n + 1),
      c r * ((r : ℝ) * lam ^ 3 * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
        (((r : ℝ) + 1) * ((r : ℝ) + 2) * m ^ 2 * C ^ (r + 1) +
          (r : ℝ) ^ 2 * (1 - 2 * m ^ 2) * C ^ (r - 1) +
          ((r : ℝ) - 1) * ((r : ℝ) - 2) * (m ^ 2 - 1) * C ^ (r - 3))) =
      S * ∑ r ∈ range (n + 1),
        (-lam ^ 2 * (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * m ^ 2 * c r * C ^ (r + 1) +
          -lam ^ 2 * (r : ℝ) ^ 3 * (1 - 2 * m ^ 2) * c r * C ^ (r - 1) +
          -lam ^ 2 * (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) *
            (m ^ 2 - 1) * c r * C ^ (r - 3)) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    dsimp [S]
    ring
  rw [h1]
  congr 1
  simp only [thirdDerivCoeff, add_mul, sum_add_distrib]
  have hs1 : ∑ q ∈ range (2 * n + 1),
      (if 2 ≤ q ∧ q - 1 ≤ n then
          -lam ^ 2 * ((q - 1 : ℕ) : ℝ) * (q : ℝ) * ((q + 1 : ℕ) : ℝ) * m ^ 2 * c (q - 1)
        else 0) * C ^ q =
      ∑ r ∈ range (n + 1),
        -lam ^ 2 * (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * m ^ 2 * c r * C ^ (r + 1) := by
    have hite : ∀ q : ℕ,
        (if 2 ≤ q ∧ q - 1 ≤ n then
            -lam ^ 2 * ((q - 1 : ℕ) : ℝ) * (q : ℝ) * ((q + 1 : ℕ) : ℝ) * m ^ 2 * c (q - 1)
          else 0) * C ^ q =
          if 2 ≤ q ∧ q - 1 ≤ n then
            -lam ^ 2 * ((q - 1 : ℕ) : ℝ) * (((q - 1 : ℕ) : ℝ) + 1) *
              (((q - 1 : ℕ) : ℝ) + 2) * m ^ 2 * c (q - 1) * C ^ ((q - 1) + 1)
          else 0 := by
      intro q
      split_ifs with hq
      · have hq0 : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
          have : q = (q - 1) + 1 := by omega
          exact_mod_cast this
        have hq1 : ((q + 1 : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) + 2 := by
          have : q + 1 = (q - 1) + 2 := by omega
          exact_mod_cast this
        have hq2 : q = (q - 1) + 1 := by omega
        rw [hq0, hq1, ← hq2]
      · ring
    simp_rw [hite]
    rw [sum_range_shift_sub_one
      (fun r ↦ -lam ^ 2 * (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * m ^ 2 * c r * C ^ (r + 1)) n]
    refine sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · rfl
    · have hr0 : r = 0 := by omega
      simp [hr0]
  have hs2 : ∑ q ∈ range (2 * n + 1),
      (if q + 1 ≤ n then
          -lam ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 3 * (1 - 2 * m ^ 2) * c (q + 1)
        else 0) * C ^ q =
      ∑ r ∈ range (n + 1),
        -lam ^ 2 * (r : ℝ) ^ 3 * (1 - 2 * m ^ 2) * c r * C ^ (r - 1) := by
    have hite : ∀ q : ℕ,
        (if q + 1 ≤ n then
            -lam ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 3 * (1 - 2 * m ^ 2) * c (q + 1)
          else 0) * C ^ q =
          if q + 1 ≤ n then
            -lam ^ 2 * ((q + 1 : ℕ) : ℝ) ^ 3 * (1 - 2 * m ^ 2) * c (q + 1) * C ^ (q + 1 - 1)
          else 0 := by
      intro q
      split_ifs <;> simp
    simp_rw [hite]
    rw [sum_range_shift_add
      (fun r ↦ -lam ^ 2 * (r : ℝ) ^ 3 * (1 - 2 * m ^ 2) * c r * C ^ (r - 1)) n 1]
    refine sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · rfl
    · have hr0 : r = 0 := by omega
      simp [hr0]
  have hs3 : ∑ q ∈ range (2 * n + 1),
      (if q + 3 ≤ n then
          -lam ^ 2 * ((q + 3 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) *
            (m ^ 2 - 1) * c (q + 3)
        else 0) * C ^ q =
      ∑ r ∈ range (n + 1),
        -lam ^ 2 * (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * (m ^ 2 - 1) * c r * C ^ (r - 3) := by
    have hite : ∀ q : ℕ,
        (if q + 3 ≤ n then
            -lam ^ 2 * ((q + 3 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) *
              (m ^ 2 - 1) * c (q + 3)
          else 0) * C ^ q =
          if q + 3 ≤ n then
            -lam ^ 2 * ((q + 3 : ℕ) : ℝ) * (((q + 3 : ℕ) : ℝ) - 1) *
              (((q + 3 : ℕ) : ℝ) - 2) * (m ^ 2 - 1) * c (q + 3) * C ^ (q + 3 - 3)
          else 0 := by
      intro q
      split_ifs
      · push_cast
        ring
      · ring
    simp_rw [hite]
    rw [sum_range_shift_add
      (fun r ↦ -lam ^ 2 * (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) * (m ^ 2 - 1) * c r * C ^ (r - 3))
      n 3]
    refine sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · rfl
    · have hr3 : r < 3 := by omega
      interval_cases r <;> simp
  rw [hs1, hs2, hs3]

/-- Polynomial expansion of the first traveling-wave ODE residual for cnoidal ansätze. -/
theorem odeResidual1_cnoidalEval_eq (j k : ℕ → ℝ) (n : ℕ) (a b lam m sig ξ : ℝ) :
    -sig * deriv (cnoidalEval j n lam m) ξ + deriv (cnoidalEval k n lam m) ξ +
      deriv (fun u ↦ cnoidalEval j n lam m u * cnoidalEval k n lam m u) ξ +
      a * deriv (deriv (deriv (cnoidalEval k n lam m))) ξ +
      b * sig * deriv (deriv (deriv (cnoidalEval j n lam m))) ξ =
      -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
        ∑ q ∈ range (2 * n + 1),
          abcdCoeff1 j k n a b lam m sig q * jacobiCnExt m (lam * ξ) ^ q := by
  rw [deriv_cnoidalEval_eq_sum j n lam m ξ, deriv_cnoidalEval_eq_sum k n lam m ξ,
    deriv_prod_cnoidalEval_eq_sum j k n lam m ξ, deriv3_cnoidalEval_eq_sum k n lam m ξ,
    deriv3_cnoidalEval_eq_sum j n lam m ξ]
  set S := -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)
  have h1 : -sig * (S * ∑ q ∈ range (2 * n + 1),
      (if q + 1 ≤ n then ((q + 1 : ℕ) : ℝ) * j (q + 1) else 0) * jacobiCnExt m (lam * ξ) ^ q) =
      S * ∑ q ∈ range (2 * n + 1),
        (-sig * (if q + 1 ≤ n then ((q + 1 : ℕ) : ℝ) * j (q + 1) else 0)) *
          jacobiCnExt m (lam * ξ) ^ q := by
    rw [← mul_assoc, mul_comm (-sig) S, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    ring
  have h4 : a * (S * ∑ q ∈ range (2 * n + 1),
      thirdDerivCoeff k n lam m q * jacobiCnExt m (lam * ξ) ^ q) =
      S * ∑ q ∈ range (2 * n + 1),
        (a * thirdDerivCoeff k n lam m q) * jacobiCnExt m (lam * ξ) ^ q := by
    rw [← mul_assoc, mul_comm a S, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    ring
  have h5 : b * sig * (S * ∑ q ∈ range (2 * n + 1),
      thirdDerivCoeff j n lam m q * jacobiCnExt m (lam * ξ) ^ q) =
      S * ∑ q ∈ range (2 * n + 1),
        (b * sig * thirdDerivCoeff j n lam m q) * jacobiCnExt m (lam * ξ) ^ q := by
    rw [← mul_assoc, mul_comm (b * sig) S, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    ring
  rw [h1, h4, h5]
  have hsum : (S * ∑ q ∈ range (2 * n + 1),
        (-sig * (if q + 1 ≤ n then ((q + 1 : ℕ) : ℝ) * j (q + 1) else 0)) *
          jacobiCnExt m (lam * ξ) ^ q) +
      (S * ∑ q ∈ range (2 * n + 1),
        (if q + 1 ≤ n then ((q + 1 : ℕ) : ℝ) * k (q + 1) else 0) *
          jacobiCnExt m (lam * ξ) ^ q) +
      (S * ∑ q ∈ range (2 * n + 1), quadCoeff j k n q * jacobiCnExt m (lam * ξ) ^ q) +
      (S * ∑ q ∈ range (2 * n + 1),
        (a * thirdDerivCoeff k n lam m q) * jacobiCnExt m (lam * ξ) ^ q) +
      (S * ∑ q ∈ range (2 * n + 1),
        (b * sig * thirdDerivCoeff j n lam m q) * jacobiCnExt m (lam * ξ) ^ q) =
      S * ∑ q ∈ range (2 * n + 1),
        abcdCoeff1 j k n a b lam m sig q * jacobiCnExt m (lam * ξ) ^ q := by
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun q _ ↦ ?_
    simp only [abcdCoeff1]
    by_cases hq : q + 1 ≤ n <;> simp [hq] <;> ring
  exact hsum

/-- Polynomial expansion of the second traveling-wave ODE residual for cnoidal ansätze. -/
theorem odeResidual2_cnoidalEval_eq (j k : ℕ → ℝ) (n : ℕ) (c d lam m sig ξ : ℝ) :
    -sig * deriv (cnoidalEval k n lam m) ξ + deriv (cnoidalEval j n lam m) ξ +
      cnoidalEval k n lam m ξ * deriv (cnoidalEval k n lam m) ξ +
      c * deriv (deriv (deriv (cnoidalEval j n lam m))) ξ +
      d * sig * deriv (deriv (deriv (cnoidalEval k n lam m))) ξ =
      -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ) *
        ∑ q ∈ range (2 * n + 1),
          abcdCoeff2 j k n c d lam m sig q * jacobiCnExt m (lam * ξ) ^ q := by
  have hk : DifferentiableAt ℝ (cnoidalEval k n lam m) ξ :=
    (contDiff_cnoidalEval k n lam m (k := 1)).differentiable (by decide) ξ
  have hsq : deriv (fun u ↦ cnoidalEval k n lam m u * cnoidalEval k n lam m u) ξ =
      2 * (cnoidalEval k n lam m ξ * deriv (cnoidalEval k n lam m) ξ) := by
    rw [deriv_fun_mul hk hk]
    ring
  have hprod : cnoidalEval k n lam m ξ * deriv (cnoidalEval k n lam m) ξ =
      (1 / 2 : ℝ) * deriv (fun u ↦ cnoidalEval k n lam m u * cnoidalEval k n lam m u) ξ := by
    linarith
  rw [hprod, deriv_cnoidalEval_eq_sum k n lam m ξ, deriv_cnoidalEval_eq_sum j n lam m ξ,
    deriv_prod_cnoidalEval_eq_sum k k n lam m ξ, deriv3_cnoidalEval_eq_sum j n lam m ξ,
    deriv3_cnoidalEval_eq_sum k n lam m ξ]
  set S := -lam * jacobiSnExt m (lam * ξ) * jacobiDnExt m (lam * ξ)
  have h1 : -sig * (S * ∑ q ∈ range (2 * n + 1),
      (if q + 1 ≤ n then ((q + 1 : ℕ) : ℝ) * k (q + 1) else 0) * jacobiCnExt m (lam * ξ) ^ q) =
      S * ∑ q ∈ range (2 * n + 1),
        (-sig * (if q + 1 ≤ n then ((q + 1 : ℕ) : ℝ) * k (q + 1) else 0)) *
          jacobiCnExt m (lam * ξ) ^ q := by
    rw [← mul_assoc, mul_comm (-sig) S, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    ring
  have h3 : (1 / 2 : ℝ) * (S * ∑ q ∈ range (2 * n + 1),
      quadCoeff k k n q * jacobiCnExt m (lam * ξ) ^ q) =
      S * ∑ q ∈ range (2 * n + 1),
        ((1 / 2 : ℝ) * quadCoeff k k n q) * jacobiCnExt m (lam * ξ) ^ q := by
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ) S, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    ring
  have h4 : c * (S * ∑ q ∈ range (2 * n + 1),
      thirdDerivCoeff j n lam m q * jacobiCnExt m (lam * ξ) ^ q) =
      S * ∑ q ∈ range (2 * n + 1),
        (c * thirdDerivCoeff j n lam m q) * jacobiCnExt m (lam * ξ) ^ q := by
    rw [← mul_assoc, mul_comm c S, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    ring
  have h5 : d * sig * (S * ∑ q ∈ range (2 * n + 1),
      thirdDerivCoeff k n lam m q * jacobiCnExt m (lam * ξ) ^ q) =
      S * ∑ q ∈ range (2 * n + 1),
        (d * sig * thirdDerivCoeff k n lam m q) * jacobiCnExt m (lam * ξ) ^ q := by
    rw [← mul_assoc, mul_comm (d * sig) S, mul_assoc]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    ring
  rw [h1, h3, h4, h5]
  have hsum : (S * ∑ q ∈ range (2 * n + 1),
        (-sig * (if q + 1 ≤ n then ((q + 1 : ℕ) : ℝ) * k (q + 1) else 0)) *
          jacobiCnExt m (lam * ξ) ^ q) +
      (S * ∑ q ∈ range (2 * n + 1),
        (if q + 1 ≤ n then ((q + 1 : ℕ) : ℝ) * j (q + 1) else 0) *
          jacobiCnExt m (lam * ξ) ^ q) +
      (S * ∑ q ∈ range (2 * n + 1),
        ((1 / 2 : ℝ) * quadCoeff k k n q) * jacobiCnExt m (lam * ξ) ^ q) +
      (S * ∑ q ∈ range (2 * n + 1),
        (c * thirdDerivCoeff j n lam m q) * jacobiCnExt m (lam * ξ) ^ q) +
      (S * ∑ q ∈ range (2 * n + 1),
        (d * sig * thirdDerivCoeff k n lam m q) * jacobiCnExt m (lam * ξ) ^ q) =
      S * ∑ q ∈ range (2 * n + 1),
        abcdCoeff2 j k n c d lam m sig q * jacobiCnExt m (lam * ξ) ^ q := by
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun q _ ↦ ?_
    simp only [abcdCoeff2]
    by_cases hq : q + 1 ≤ n <;> simp [hq] <;> ring
  exact hsum

/-- Equivalence between solving the traveling-wave $abcd$-ODE system with cnoidal profiles and
vanishing of all algebraic coefficients `abcdCoeff1` and `abcdCoeff2`, for `lam ≠ 0` and
`m ^ 2 ≤ 1`. -/
theorem isAbcdOdeSolution_cnoidalEval_iff {a b c d lam m sig : ℝ}
    (hlam : lam ≠ 0) (hm : m ^ 2 ≤ 1) (j k : ℕ → ℝ) (n : ℕ) :
    IsAbcdOdeSolution a b c d sig (cnoidalEval j n lam m) (cnoidalEval k n lam m) ↔
      ∀ q ≤ 2 * n, abcdCoeff1 j k n a b lam m sig q = 0 ∧ abcdCoeff2 j k n c d lam m sig q = 0 := by
  constructor
  · rintro ⟨_, _, hode⟩
    have h1 : ∀ q ≤ 2 * n, abcdCoeff1 j k n a b lam m sig q = 0 := by
      refine eq_zero_of_sn_dn_mul_sum_jacobiCnExt_pow_eq_zero hlam hm (2 * n)
        (abcdCoeff1 j k n a b lam m sig) fun ξ ↦ ?_
      rw [← odeResidual1_cnoidalEval_eq]
      exact (hode ξ).1
    have h2 : ∀ q ≤ 2 * n, abcdCoeff2 j k n c d lam m sig q = 0 := by
      refine eq_zero_of_sn_dn_mul_sum_jacobiCnExt_pow_eq_zero hlam hm (2 * n)
        (abcdCoeff2 j k n c d lam m sig) fun ξ ↦ ?_
      rw [← odeResidual2_cnoidalEval_eq]
      exact (hode ξ).2
    exact fun q hq ↦ ⟨h1 q hq, h2 q hq⟩
  · intro hcoeff
    refine ⟨contDiff_cnoidalEval j n lam m, contDiff_cnoidalEval k n lam m, fun ξ ↦ ?_⟩
    rw [odeResidual1_cnoidalEval_eq, odeResidual2_cnoidalEval_eq]
    have hs1 : ∑ q ∈ range (2 * n + 1),
        abcdCoeff1 j k n a b lam m sig q * jacobiCnExt m (lam * ξ) ^ q = 0 := by
      refine sum_eq_zero fun q hq ↦ ?_
      rw [(hcoeff q (Nat.lt_succ_iff.mp (mem_range.mp hq))).1, zero_mul]
    have hs2 : ∑ q ∈ range (2 * n + 1),
        abcdCoeff2 j k n c d lam m sig q * jacobiCnExt m (lam * ξ) ^ q = 0 := by
      refine sum_eq_zero fun q hq ↦ ?_
      rw [(hcoeff q (Nat.lt_succ_iff.mp (mem_range.mp hq))).2, zero_mul]
    simp [hs1, hs2]

/-! ### Explicit coefficient formulas at `n = 2` and `n = 4` -/

/-- Explicit expression for `h_{1, 3}` in the `n = 2` system. -/
theorem abcdCoeff1_two_three (j k : ℕ → ℝ) (a b lam m sig : ℝ) :
    abcdCoeff1 j k 2 a b lam m sig 3 =
      -24 * b * lam ^ 2 * m ^ 2 * sig * j 2 - 24 * a * lam ^ 2 * m ^ 2 * k 2 + 4 * j 2 * k 2 := by
  simp [abcdCoeff1, quadCoeff, thirdDerivCoeff, sum_range_succ]
  ring

/-- Explicit expression for `h_{1, 2}` in the `n = 2` system. -/
theorem abcdCoeff1_two_two (j k : ℕ → ℝ) (a b lam m sig : ℝ) :
    abcdCoeff1 j k 2 a b lam m sig 2 =
      -6 * b * lam ^ 2 * m ^ 2 * sig * j 1 - 6 * a * lam ^ 2 * m ^ 2 * k 1 +
        3 * j 1 * k 2 + 3 * j 2 * k 1 := by
  simp [abcdCoeff1, quadCoeff, thirdDerivCoeff, sum_range_succ]
  ring

/-- Explicit expression for `h_{1, 1}` in the `n = 2` system. -/
theorem abcdCoeff1_two_one (j k : ℕ → ℝ) (a b lam m sig : ℝ) :
    abcdCoeff1 j k 2 a b lam m sig 1 =
      16 * b * lam ^ 2 * m ^ 2 * sig * j 2 + 16 * a * lam ^ 2 * m ^ 2 * k 2 -
        8 * b * lam ^ 2 * sig * j 2 - 8 * a * lam ^ 2 * k 2 - 2 * sig * j 2 +
        2 * j 0 * k 2 + 2 * j 1 * k 1 + 2 * j 2 * k 0 + 2 * k 2 := by
  simp [abcdCoeff1, quadCoeff, thirdDerivCoeff, sum_range_succ]
  ring

/-- Explicit expression for `h_{1, 0}` in the `n = 2` system. -/
theorem abcdCoeff1_two_zero (j k : ℕ → ℝ) (a b lam m sig : ℝ) :
    abcdCoeff1 j k 2 a b lam m sig 0 =
      2 * b * lam ^ 2 * m ^ 2 * sig * j 1 + 2 * a * lam ^ 2 * m ^ 2 * k 1 -
        b * lam ^ 2 * sig * j 1 - a * lam ^ 2 * k 1 - sig * j 1 +
        j 0 * k 1 + j 1 * k 0 + k 1 := by
  simp [abcdCoeff1, quadCoeff, thirdDerivCoeff, sum_range_succ]
  ring

/-- Explicit expression for `h_{2, 3}` in the `n = 2` system. -/
theorem abcdCoeff2_two_three (j k : ℕ → ℝ) (c d lam m sig : ℝ) :
    abcdCoeff2 j k 2 c d lam m sig 3 =
      -24 * d * lam ^ 2 * m ^ 2 * sig * k 2 - 24 * c * lam ^ 2 * m ^ 2 * j 2 + 2 * k 2 ^ 2 := by
  simp [abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ]
  ring

/-- Explicit expression for `h_{2, 2}` in the `n = 2` system. -/
theorem abcdCoeff2_two_two (j k : ℕ → ℝ) (c d lam m sig : ℝ) :
    abcdCoeff2 j k 2 c d lam m sig 2 =
      -6 * d * lam ^ 2 * m ^ 2 * sig * k 1 - 6 * c * lam ^ 2 * m ^ 2 * j 1 + 3 * k 1 * k 2 := by
  simp [abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ]
  ring

/-- Explicit expression for `h_{2, 1}` in the `n = 2` system. -/
theorem abcdCoeff2_two_one (j k : ℕ → ℝ) (c d lam m sig : ℝ) :
    abcdCoeff2 j k 2 c d lam m sig 1 =
      16 * d * lam ^ 2 * m ^ 2 * sig * k 2 + 16 * c * lam ^ 2 * m ^ 2 * j 2 -
        8 * d * lam ^ 2 * sig * k 2 - 8 * c * lam ^ 2 * j 2 - 2 * sig * k 2 +
        2 * k 0 * k 2 + k 1 ^ 2 + 2 * j 2 := by
  simp [abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ]
  ring

/-- Explicit expression for `h_{2, 0}` in the `n = 2` system. -/
theorem abcdCoeff2_two_zero (j k : ℕ → ℝ) (c d lam m sig : ℝ) :
    abcdCoeff2 j k 2 c d lam m sig 0 =
      2 * d * lam ^ 2 * m ^ 2 * sig * k 1 + 2 * c * lam ^ 2 * m ^ 2 * j 1 -
        d * lam ^ 2 * sig * k 1 - c * lam ^ 2 * j 1 - sig * k 1 + k 0 * k 1 + j 1 := by
  simp [abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ]
  ring

/-- Explicit expression for `\bar{h}_{1, 5}` in the reduced `n = 4` even-power system. -/
theorem abcdCoeff1_four_even_five (j k : ℕ → ℝ)
    (hk1 : k 1 = 0) (hk3 : k 3 = 0) (hk4 : k 4 = 0) (a b lam m sig : ℝ) :
    abcdCoeff1 j k 4 a b lam m sig 5 =
      -6 * j 4 * (20 * b * lam ^ 2 * m ^ 2 * sig - k 2) := by
  simp [abcdCoeff1, quadCoeff, thirdDerivCoeff, sum_range_succ, hk1, hk3, hk4]
  ring

/-- Explicit expression for `\bar{h}_{1, 3}` in the reduced `n = 4` even-power system. -/
theorem abcdCoeff1_four_even_three (j k : ℕ → ℝ)
    (hk1 : k 1 = 0) (hk3 : k 3 = 0) (hk4 : k 4 = 0) (a b lam m sig : ℝ) :
    abcdCoeff1 j k 4 a b lam m sig 3 =
      -24 * b * lam ^ 2 * m ^ 2 * sig * j 2 + 128 * b * lam ^ 2 * m ^ 2 * sig * j 4 -
        24 * a * lam ^ 2 * m ^ 2 * k 2 - 64 * b * lam ^ 2 * sig * j 4 - 4 * sig * j 4 +
        4 * j 2 * k 2 + 4 * j 4 * k 0 := by
  simp [abcdCoeff1, quadCoeff, thirdDerivCoeff, sum_range_succ, hk1, hk3, hk4]
  ring

/-- Explicit expression for `\bar{h}_{1, 1}` in the reduced `n = 4` even-power system. -/
theorem abcdCoeff1_four_even_one (j k : ℕ → ℝ)
    (hk1 : k 1 = 0) (hk4 : k 4 = 0) (a b lam m sig : ℝ) :
    abcdCoeff1 j k 4 a b lam m sig 1 =
      16 * b * lam ^ 2 * m ^ 2 * sig * j 2 - 24 * b * lam ^ 2 * m ^ 2 * sig * j 4 +
        16 * a * lam ^ 2 * m ^ 2 * k 2 - 8 * b * lam ^ 2 * sig * j 2 +
        24 * b * lam ^ 2 * sig * j 4 - 8 * a * lam ^ 2 * k 2 - 2 * sig * j 2 +
        2 * j 0 * k 2 + 2 * j 2 * k 0 + 2 * k 2 := by
  simp [abcdCoeff1, quadCoeff, thirdDerivCoeff, sum_range_succ, hk1, hk4]
  ring

/-- Explicit expression for `\bar{h}_{2, 3}` in the reduced `n = 4` even-power system. -/
theorem abcdCoeff2_four_even_three (j k : ℕ → ℝ)
    (hk1 : k 1 = 0) (hk3 : k 3 = 0) (hk4 : k 4 = 0) (d lam m sig : ℝ) :
    abcdCoeff2 j k 4 0 d lam m sig 3 =
      -24 * d * lam ^ 2 * m ^ 2 * sig * k 2 + 2 * k 2 ^ 2 + 4 * j 4 := by
  simp [abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ, hk1, hk3, hk4]
  ring

/-- Explicit expression for `\bar{h}_{2, 1}` in the reduced `n = 4` even-power system. -/
theorem abcdCoeff2_four_even_one (j k : ℕ → ℝ)
    (hk1 : k 1 = 0) (hk4 : k 4 = 0) (d lam m sig : ℝ) :
    abcdCoeff2 j k 4 0 d lam m sig 1 =
      16 * d * lam ^ 2 * m ^ 2 * sig * k 2 - 8 * d * lam ^ 2 * sig * k 2 - 2 * sig * k 2 +
        2 * k 0 * k 2 + 2 * j 2 := by
  simp [abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ, hk1, hk4]
  ring

/-- Vanishing of the remaining coefficients `q ∈ {0, 2, 4, 6, 7, 8}` in the reduced `n = 4`
even-power system. -/
theorem abcdCoeff_four_even_other_eq_zero (j k : ℕ → ℝ) (hj1 : j 1 = 0) (hj3 : j 3 = 0)
    (hk1 : k 1 = 0) (hk3 : k 3 = 0) (hk4 : k 4 = 0) (a b d lam m sig : ℝ)
    {q : ℕ} (hq : q ≤ 8) (hq1 : q ≠ 1) (hq3 : q ≠ 3) (hq5 : q ≠ 5) :
    abcdCoeff1 j k 4 a b lam m sig q = 0 ∧ abcdCoeff2 j k 4 0 d lam m sig q = 0 := by
  interval_cases q
  · simp [abcdCoeff1, abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ, hj1, hj3, hk1, hk3]
  · exact False.elim (hq1 rfl)
  · simp [abcdCoeff1, abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ, hj1, hj3, hk1, hk3]
  · exact False.elim (hq3 rfl)
  · simp [abcdCoeff1, abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ, hj3, hk1, hk3, hk4]
  · exact False.elim (hq5 rfl)
  · simp [abcdCoeff1, abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ, hk3, hk4]
  · simp [abcdCoeff1, abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ, hk4]
  · simp [abcdCoeff1, abcdCoeff2, quadCoeff, thirdDerivCoeff, sum_range_succ, hk4]

end Papers.arxiv_2402_16756

end
