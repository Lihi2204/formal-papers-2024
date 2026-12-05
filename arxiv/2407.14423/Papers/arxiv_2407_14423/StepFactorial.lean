module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Drabek, Stephen B Robinson, Shohreh
   Gholizadeh Siahmazgi, "On the Convergence of the Variational Iteration Method for
   Klein-Gordon Problems with Variable Coefficients II", arXiv:2407.14423,
   https://arxiv.org/abs/2407.14423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavel Drábek, Stephen B. Robinson, and
Shohreh Gholizadeh Siahmazgi, "On the Convergence of the Variational Iteration Method for
Klein-Gordon Problems with Variable Coefficients II", arXiv:2407.14423 (v1),
https://arxiv.org/abs/2407.14423. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2407_14423/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Step Factorials and Comparison Series for Variational Iteration

Formalization of the step factorial $k\tilde{!}$, its comparison estimates against iterated
quadratic pair products and squared factorials, and the convergence of the associated comparison
series from Pavel Drábek, Stephen B. Robinson, and Shohreh Gholizadeh Siahmazgi, *On the
Convergence of the Variational Iteration Method for Klein-Gordon Problems with Variable
Coefficients II* (`arXiv:2407.14423v1`).

## Main declarations

- `Papers.arxiv_2407_14423.stepFactorial`: recursive step factorial $k\tilde{!}$ with step size
  $2N + 2$, together with `Papers.arxiv_2407_14423.stepFactorial_def`,
  `Papers.arxiv_2407_14423.stepFactorial_of_le`, `Papers.arxiv_2407_14423.stepFactorial_of_gt`,
  `Papers.arxiv_2407_14423.stepFactorial_zero`, `Papers.arxiv_2407_14423.stepFactorial_one`,
  `Papers.arxiv_2407_14423.stepFactorial_pos`, `Papers.arxiv_2407_14423.stepFactorial_ne_zero`,
  and `Papers.arxiv_2407_14423.cast_stepFactorial_pos`.
- `Papers.arxiv_2407_14423.stepFactorial_sub_le_mul_prod` and
  `Papers.arxiv_2407_14423.prod_pair_step_pos`: upper bound of $(m - N)\tilde{!}$ by $(N + 2)$
  times the $d$-fold quadratic pair product and strict positivity of that product.
- `Papers.arxiv_2407_14423.factorial_sq_le_stepFactorial` and
  `Papers.arxiv_2407_14423.summable_pow_div_stepFactorial`: quadratic factorial lower bound
  $(q!)^2 \le (q(2N + 2) + r)\tilde{!}$ and summability of $\sum_{k \ge 1} D^k / k\tilde{!}$ for
  every $D \in \mathbb{R}$.
- `Papers.arxiv_2407_14423.summable_rpow_div_stepFactorial_shift`,
  `Papers.arxiv_2407_14423.summable_rpow_div_stepFactorial_of_pos`, and
  `Papers.arxiv_2407_14423.summable_rpow_mul_pow_div_stepFactorial_shift`: summability of the
  shifted comparison series $\sum_{k \ge 0} C^{(k + 2N + 2)/(2N + 2)} / (k + 2N + 2 - N)\tilde{!}$
  and its compact-interval weighted companion with factor $R^{k + 2N + 2}$.

## Source correspondence

- `main.tex` (`arXiv:2407.14423v1`):
  - Equation `\eqref{FunnyFactorial}` (ll. 514–518): `Papers.arxiv_2407_14423.stepFactorial`.
  - Pair-product comparison in `\label{comp1}` (ll. 531–537):
    `Papers.arxiv_2407_14423.stepFactorial_sub_le_mul_prod`,
    `Papers.arxiv_2407_14423.prod_pair_step_pos`.
  - Auxiliary ratio comparison and series convergence in `\label{comp2}` (ll. 543–565):
    `Papers.arxiv_2407_14423.factorial_sq_le_stepFactorial`,
    `Papers.arxiv_2407_14423.summable_pow_div_stepFactorial`,
    `Papers.arxiv_2407_14423.summable_rpow_div_stepFactorial_shift`,
    `Papers.arxiv_2407_14423.summable_rpow_div_stepFactorial_of_pos`,
    `Papers.arxiv_2407_14423.summable_rpow_mul_pow_div_stepFactorial_shift`.

## Formalization Notes

Formalization notes on `arXiv:2407.14423v1` (ll. 513–565):

- In the proof of `\label{comp1}` (ll. 533–536), when $m = (2N + 2)d + \rho$ with
  $N < \rho \le 2N + 2$, the step factorial $(m - N)\tilde{!}$ exceeds the $d$-fold product
  $\prod_{j=0}^{d-1} (m - j(2N + 2) - N)(m - j(2N + 2) - N - 1)$ by the factor
  $\rho - N \le N + 2$ (for example, $N = 1$, $d = 1$, $\rho = 4$, $m = 8$ gives
  $(8 - 1)\tilde{!} = 126$ while $7 \cdot 6 = 42$). The explicit factor $N + 2$ in
  `Papers.arxiv_2407_14423.stepFactorial_sub_le_mul_prod` accounts for this bound.
- In the proof of `\label{comp2}` (ll. 557–565), the displayed ratio estimate
  $(D^{k+1}/(k+1)\tilde{!}) / (D^k/k\tilde{!}) \le D / (k + 1)$ does not hold in general for
  $N \ge 1$ (for example, $N = 1$ and $k = 6$ yield $6\tilde{!} / 7\tilde{!} = 60 / 126 > 1 / 7$).
  The stated convergence conclusion holds via
  `Papers.arxiv_2407_14423.factorial_sq_le_stepFactorial` and direct comparison with the
  exponential series.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_14423

/-- Recursive step factorial $k\tilde{!}$ with parameter $N$, returning $k$ for $k \le 2N + 2$
and $k(k - 1)(k - (2N + 2))\tilde{!}$ otherwise. -/
def stepFactorial (N : ℕ) : ℕ → ℕ
  | k =>
    if h : k ≤ 2 * N + 2 then k
    else k * (k - 1) * stepFactorial N (k - (2 * N + 2))
  termination_by k => k

/-- Defining recurrence equation for `Papers.arxiv_2407_14423.stepFactorial`. -/
theorem stepFactorial_def (N k : ℕ) :
    stepFactorial N k =
      if k ≤ 2 * N + 2 then k else k * (k - 1) * stepFactorial N (k - (2 * N + 2)) := by
  rw [stepFactorial, dite_eq_ite]

/-- Base evaluation of `Papers.arxiv_2407_14423.stepFactorial` when $k \le 2N + 2$. -/
theorem stepFactorial_of_le {N k : ℕ} (hk : k ≤ 2 * N + 2) : stepFactorial N k = k := by
  rw [stepFactorial_def]
  split_ifs
  rfl

/-- Recursive step evaluation of `Papers.arxiv_2407_14423.stepFactorial` when $2N + 2 < k$. -/
theorem stepFactorial_of_gt {N k : ℕ} (hk : 2 * N + 2 < k) :
    stepFactorial N k = k * (k - 1) * stepFactorial N (k - (2 * N + 2)) := by
  rw [stepFactorial_def]
  split_ifs
  · omega
  · rfl

/-- Value of `Papers.arxiv_2407_14423.stepFactorial` at `0`. -/
@[simp, grind =]
theorem stepFactorial_zero (N : ℕ) : stepFactorial N 0 = 0 :=
  stepFactorial_of_le (Nat.zero_le _)

/-- Value of `Papers.arxiv_2407_14423.stepFactorial` at `1`. -/
@[simp, grind =]
theorem stepFactorial_one (N : ℕ) : stepFactorial N 1 = 1 :=
  stepFactorial_of_le (by omega)

/-- Strict positivity of `Papers.arxiv_2407_14423.stepFactorial` for $k \ge 1$. -/
theorem stepFactorial_pos {N k : ℕ} (hk : 1 ≤ k) : 0 < stepFactorial N k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases le_or_gt k (2 * N + 2) with hk_le | hk_gt
    · rw [stepFactorial_of_le hk_le]
      exact hk
    · rw [stepFactorial_of_gt hk_gt]
      have hsub_lt : k - (2 * N + 2) < k := by omega
      have hsub_pos : 1 ≤ k - (2 * N + 2) := by omega
      have hk_pos : 0 < k := by omega
      have hk1_pos : 0 < k - 1 := by omega
      exact Nat.mul_pos (Nat.mul_pos hk_pos hk1_pos) (ih _ hsub_lt hsub_pos)

/-- Nonvanishing of `Papers.arxiv_2407_14423.stepFactorial` for $k \ge 1$. -/
theorem stepFactorial_ne_zero {N k : ℕ} (hk : 1 ≤ k) : stepFactorial N k ≠ 0 :=
  (stepFactorial_pos hk).ne'

/-- Positivity of the real cast of `Papers.arxiv_2407_14423.stepFactorial` for $k \ge 1$. -/
theorem cast_stepFactorial_pos {N k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < (stepFactorial N k : ℝ) :=
  Nat.cast_pos.mpr (stepFactorial_pos hk)

private lemma stepFactorial_sub_le_mul_prod_nat {N d ρ m : ℕ}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hρ₁ : 1 ≤ ρ) (hρ₂ : ρ ≤ 2 * N + 2)
    (hm : m = (2 * N + 2) * d + ρ) :
    stepFactorial N (m - N) ≤
      (N + 2) * ∏ j ∈ Finset.range d,
        ((m - j * (2 * N + 2) - N) * (m - j * (2 * N + 2) - N - 1)) := by
  induction d, hd using Nat.le_induction generalizing m with
  | base =>
    subst hm
    rw [Finset.prod_range_one, Nat.mul_one, Nat.zero_mul, Nat.sub_zero]
    rcases le_or_gt ρ N with hρN | hNρ
    · have hle : (2 * N + 2) + ρ - N ≤ 2 * N + 2 := by omega
      rw [stepFactorial_of_le hle]
      have hN2 : 1 ≤ N + 2 := Nat.le_trans hN (Nat.le_add_right N 2)
      have hm1 : 1 ≤ (2 * N + 2) + ρ - N - 1 := Nat.le_trans hρ₁ (by omega)
      have hm0 : (2 * N + 2) + ρ - N ≤
          ((2 * N + 2) + ρ - N) * ((2 * N + 2) + ρ - N - 1) :=
        Nat.le_mul_of_pos_right _ hm1
      exact hm0.trans (Nat.le_mul_of_pos_left _ hN2)
    · have hgt : 2 * N + 2 < (2 * N + 2) + ρ - N := by omega
      rw [stepFactorial_of_gt hgt]
      have hsub_le : (2 * N + 2) + ρ - N - (2 * N + 2) ≤ 2 * N + 2 := by omega
      rw [stepFactorial_of_le hsub_le]
      have hrem : (2 * N + 2) + ρ - N - (2 * N + 2) ≤ N + 2 := by omega
      rw [Nat.mul_comm (N + 2) _]
      exact Nat.mul_le_mul_left _ hrem
  | succ d hd' ih =>
    let m' : ℕ := (2 * N + 2) * d + ρ
    have hm' : m' = (2 * N + 2) * d + ρ := rfl
    have hmm' : m = (2 * N + 2) + m' := by
      rw [hm, hm', Nat.mul_succ]
      omega
    have hm'_ge : 2 * N + 2 ≤ m' := by
      rw [hm']
      exact (Nat.le_mul_of_pos_right _ hd').trans (Nat.le_add_right _ _)
    have hgt : 2 * N + 2 < m - N := by omega
    rw [stepFactorial_of_gt hgt]
    have hsub : m - N - (2 * N + 2) = m' - N := by omega
    rw [hsub, Finset.prod_range_succ']
    simp only [Nat.zero_mul, Nat.sub_zero]
    have hshift : ∀ j : ℕ, m - (j + 1) * (2 * N + 2) = m' - j * (2 * N + 2) := by
      intro j
      calc
        m - (j + 1) * (2 * N + 2)
            = (m' + (2 * N + 2)) - (j * (2 * N + 2) + (2 * N + 2)) := by
          rw [hmm', Nat.add_comm (2 * N + 2) m', Nat.add_mul, Nat.one_mul]
        _ = m' - j * (2 * N + 2) := Nat.add_sub_add_right _ _ _
    simp_rw [hshift]
    calc
      (m - N) * (m - N - 1) * stepFactorial N (m' - N)
          ≤ (m - N) * (m - N - 1) *
              ((N + 2) * ∏ j ∈ Finset.range d,
                ((m' - j * (2 * N + 2) - N) * (m' - j * (2 * N + 2) - N - 1))) :=
        Nat.mul_le_mul_left _ (ih hm')
      _ = (N + 2) * ((∏ j ∈ Finset.range d,
              ((m' - j * (2 * N + 2) - N) * (m' - j * (2 * N + 2) - N - 1))) *
            ((m - N) * (m - N - 1))) := by
        ring

/-- Upper bound comparing $(m - N)\tilde{!}$ with $(N + 2)$ times the $d$-fold quadratic pair
product when $m = (2N + 2)d + \rho$ with $1 \le N$, $1 \le d$, and $1 \le \rho \le 2N + 2$. -/
theorem stepFactorial_sub_le_mul_prod {N d ρ m : ℕ}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hρ₁ : 1 ≤ ρ) (hρ₂ : ρ ≤ 2 * N + 2)
    (hm : m = (2 * N + 2) * d + ρ) :
    (stepFactorial N (m - N) : ℝ) ≤
      ((N + 2 : ℕ) : ℝ) *
        ∏ j ∈ Finset.range d,
          (((m - j * (2 * N + 2) - N : ℕ) : ℝ) *
            ((m - j * (2 * N + 2) - N - 1 : ℕ) : ℝ)) := by
  have hnat := stepFactorial_sub_le_mul_prod_nat hN hd hρ₁ hρ₂ hm
  simpa [Nat.cast_mul, Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hnat

/-- Strict positivity of the $d$-fold quadratic pair product when $m = (2N + 2)d + \rho$ with
$1 \le N$, $1 \le d$, and $1 \le \rho \le 2N + 2$. -/
theorem prod_pair_step_pos {N d ρ m : ℕ}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hρ₁ : 1 ≤ ρ) (hρ₂ : ρ ≤ 2 * N + 2)
    (hm : m = (2 * N + 2) * d + ρ) :
    0 < ∏ j ∈ Finset.range d,
      (((m - j * (2 * N + 2) - N : ℕ) : ℝ) *
        ((m - j * (2 * N + 2) - N - 1 : ℕ) : ℝ)) := by
  have hm_ge : 2 * N + 2 + ρ ≤ m := by
    rw [hm]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hd) ρ
  have hmN : 1 ≤ m - N := by omega
  have hpos : (0 : ℝ) < (stepFactorial N (m - N) : ℝ) := cast_stepFactorial_pos hmN
  have hle := stepFactorial_sub_le_mul_prod hN hd hρ₁ hρ₂ hm
  exact pos_of_mul_pos_right (hpos.trans_le hle) (by positivity)

/-- Quadratic factorial lower bound $(q!)^2 \le (q(2N + 2) + r)\tilde{!}$ for $1 \le r \le 2N + 2$.
-/
theorem factorial_sq_le_stepFactorial (N q : ℕ) {r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r ≤ 2 * N + 2) :
    q.factorial ^ 2 ≤ stepFactorial N (q * (2 * N + 2) + r) := by
  induction q with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, stepFactorial_of_le hr₂]
    simpa using hr₁
  | succ q ih =>
    have hgt : 2 * N + 2 < (q + 1) * (2 * N + 2) + r := by
      have h1 : 2 * N + 2 ≤ (q + 1) * (2 * N + 2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
      omega
    rw [stepFactorial_of_gt hgt]
    have hsub : (q + 1) * (2 * N + 2) + r - (2 * N + 2) = q * (2 * N + 2) + r := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hsub]
    have hk1 : q + 1 ≤ (q + 1) * (2 * N + 2) + r := by
      calc
        q + 1 ≤ (q + 1) * 2 := Nat.le_mul_of_pos_right _ (by decide)
        _ ≤ (q + 1) * (2 * N + 2) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (q + 1) * (2 * N + 2) + r := Nat.le_add_right _ _
    have hk2 : q + 1 ≤ (q + 1) * (2 * N + 2) + r - 1 := by
      have h2 : (q + 1) * 2 ≤ (q + 1) * (2 * N + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
    calc
      (q + 1).factorial ^ 2 = ((q + 1) * (q + 1)) * q.factorial ^ 2 := by
        rw [Nat.factorial_succ]
        ring
      _ ≤ ((q + 1) * (2 * N + 2) + r) * ((q + 1) * (2 * N + 2) + r - 1) *
            stepFactorial N (q * (2 * N + 2) + r) :=
        Nat.mul_le_mul (Nat.mul_le_mul hk1 hk2) ih

/-- Absolute summability of $\sum_{k=0}^\infty D^{k+1} / (k+1)\tilde{!}$ for every real $D$. -/
theorem summable_pow_div_stepFactorial (N : ℕ) (D : ℝ) :
    Summable (fun k : ℕ ↦ D ^ (k + 1) / (stepFactorial N (k + 1) : ℝ)) := by
  let S : ℕ := 2 * N + 2
  have hS_ne : NeZero S := ⟨by omega⟩
  let A : ℝ := max |D| 1
  have hA1 : 1 ≤ A := le_max_right |D| 1
  have hDA : |D| ≤ A := le_max_left |D| 1
  let g : ℕ × Fin S → ℝ := fun p ↦ A ^ S * ((A ^ S) ^ p.1 / (p.1.factorial : ℝ))
  have hg_prod : Summable g := by
    refine (summable_prod_of_nonneg fun p ↦ by positivity).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    have hsum :
        (fun q : ℕ ↦ ∑' _ : Fin S, A ^ S * ((A ^ S) ^ q / (q.factorial : ℝ))) =
          fun q : ℕ ↦ (S : ℝ) * (A ^ S * ((A ^ S) ^ q / (q.factorial : ℝ))) := by
      ext q
      rw [tsum_const, Nat.card_eq_fintype_card, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    exact ((Real.summable_pow_div_factorial (A ^ S)).mul_left (A ^ S)).mul_left (S : ℝ)
  have hg_nat : Summable (g ∘ Nat.divModEquiv S) :=
    (Nat.divModEquiv S).summable_iff.mpr hg_prod
  refine Summable.of_norm_bounded hg_nat fun k ↦ ?_
  have hq : (Nat.divModEquiv S k).1 = k / S := rfl
  dsimp only [Function.comp_def, g]
  rw [hq]
  set q : ℕ := k / S
  have hr_lt : k % S < S := Nat.mod_lt k (Nat.pos_of_ne_zero hS_ne.out)
  have hk_eq : k + 1 = q * S + (k % S + 1) := by
    have hdm : q * S + k % S = k := Nat.div_add_mod' k S
    omega
  have hfac_sq : q.factorial ^ 2 ≤ stepFactorial N (k + 1) := by
    rw [hk_eq]
    exact factorial_sq_le_stepFactorial N q (Nat.succ_pos _) hr_lt
  have hfac_le : q.factorial ≤ stepFactorial N (k + 1) := by
    have h1 : q.factorial ≤ q.factorial ^ 2 := by
      rw [sq]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos q)
    exact h1.trans hfac_sq
  have hfac_real : (q.factorial : ℝ) ≤ (stepFactorial N (k + 1) : ℝ) := by
    exact_mod_cast hfac_le
  have hpos_fac : (0 : ℝ) < (q.factorial : ℝ) := by positivity
  have hpow : |D| ^ (k + 1) ≤ A ^ S * (A ^ S) ^ q := by
    have hk_le : k + 1 ≤ (q + 1) * S := by
      rw [hk_eq, Nat.add_mul, Nat.one_mul]
      omega
    calc
      |D| ^ (k + 1) ≤ A ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg D) hDA (k + 1)
      _ ≤ A ^ ((q + 1) * S) := pow_le_pow_right₀ hA1 hk_le
      _ = A ^ S * (A ^ S) ^ q := by
        rw [Nat.add_mul, Nat.one_mul, pow_add, pow_mul', mul_comm]
  calc
    ‖D ^ (k + 1) / (stepFactorial N (k + 1) : ℝ)‖
        = |D| ^ (k + 1) / (stepFactorial N (k + 1) : ℝ) := by
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    _ ≤ (A ^ S * (A ^ S) ^ q) / (q.factorial : ℝ) :=
      div_le_div₀ (by positivity) hpow hpos_fac hfac_real
    _ = A ^ S * ((A ^ S) ^ q / (q.factorial : ℝ)) := by
      rw [mul_div_assoc]

/-- Summability of the compact-interval weighted shifted comparison series
$\sum_{k=0}^\infty C^{(k + 2N + 2)/(2N + 2)} R^{k + 2N + 2} / (k + 2N + 2 - N)\tilde{!}$ for
nonnegative $C$ and $R$. -/
theorem summable_rpow_mul_pow_div_stepFactorial_shift (N : ℕ) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) :
    Summable (fun k : ℕ ↦
      C ^ (((k + (2 * N + 2) : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) * R ^ (k + (2 * N + 2)) /
        (stepFactorial N (k + (2 * N + 2) - N) : ℝ)) := by
  let S : ℕ := 2 * N + 2
  let A : ℝ := max C 1
  let B : ℝ := max R 1
  have hA1 : 1 ≤ A := le_max_right C 1
  have hCA : C ≤ A := le_max_left C 1
  have hRB : R ≤ B := le_max_left R 1
  have hsum_base : Summable (fun j : ℕ ↦ (A * B) ^ (j + 1) / (stepFactorial N (j + 1) : ℝ)) :=
    summable_pow_div_stepFactorial N (A * B)
  have hsum_shift :
      Summable (fun k : ℕ ↦
        B ^ N * ((A * B) ^ (k + N + 2) / (stepFactorial N (k + N + 2) : ℝ))) := by
    have h1 := (summable_nat_add_iff (N + 1)).mpr hsum_base
    have h2 :
        (fun k : ℕ ↦ (A * B) ^ (k + N + 2) / (stepFactorial N (k + N + 2) : ℝ)) =
          (fun k : ℕ ↦ (A * B) ^ (k + (N + 1) + 1) / (stepFactorial N (k + (N + 1) + 1) : ℝ)) := by
      ext k
      simp only [Nat.add_assoc]
    rw [← h2] at h1
    exact h1.mul_left (B ^ N)
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsum_shift
  · exact div_nonneg (mul_nonneg (Real.rpow_nonneg hC _) (pow_nonneg hR _)) (Nat.cast_nonneg _)
  · have hsub : k + S - N = k + N + 2 := by omega
    rw [hsub]
    have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
    have hexp_nonneg : 0 ≤ ((k + S : ℕ) : ℝ) / (S : ℝ) := by positivity
    have hexp_le : ((k + S : ℕ) : ℝ) / (S : ℝ) ≤ ((k + N + 2 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hS_pos]
      have hnat : k + S ≤ (k + N + 2) * S := by
        calc
          k + S ≤ (k + 1) * S := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add_right (Nat.le_mul_of_pos_right k (by omega)) S
          _ ≤ (k + N + 2) * S := Nat.mul_le_mul_right S (by omega)
      exact_mod_cast hnat
    have hC_bound : C ^ (((k + S : ℕ) : ℝ) / (S : ℝ)) ≤ A ^ (k + N + 2) := by
      calc
        C ^ (((k + S : ℕ) : ℝ) / (S : ℝ)) ≤ A ^ (((k + S : ℕ) : ℝ) / (S : ℝ)) :=
          Real.rpow_le_rpow hC hCA hexp_nonneg
        _ ≤ A ^ ((k + N + 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1 hexp_le
        _ = A ^ (k + N + 2) := Real.rpow_natCast A (k + N + 2)
    have hR_bound : R ^ (k + S) ≤ B ^ N * B ^ (k + N + 2) := by
      have hks : k + S = N + (k + N + 2) := by omega
      rw [hks, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hR hRB N) (pow_le_pow_left₀ hR hRB _)
        (pow_nonneg hR _) (by positivity)
    have hnum_le :
        C ^ (((k + S : ℕ) : ℝ) / (S : ℝ)) * R ^ (k + S) ≤ B ^ N * (A * B) ^ (k + N + 2) := by
      calc
        C ^ (((k + S : ℕ) : ℝ) / (S : ℝ)) * R ^ (k + S)
            ≤ A ^ (k + N + 2) * (B ^ N * B ^ (k + N + 2)) :=
          mul_le_mul hC_bound hR_bound (pow_nonneg hR _) (by positivity)
        _ = B ^ N * (A * B) ^ (k + N + 2) := by
          rw [mul_pow]
          ring
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum_le (Nat.cast_nonneg _)

/-- Summability of the shifted comparison series
$\sum_{k=0}^\infty C^{(k + 2N + 2)/(2N + 2)} / (k + 2N + 2 - N)\tilde{!}$ for $C \ge 0$. -/
theorem summable_rpow_div_stepFactorial_shift (N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Summable (fun k : ℕ ↦
      C ^ (((k + (2 * N + 2) : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) /
        (stepFactorial N (k + (2 * N + 2) - N) : ℝ)) := by
  simpa only [one_pow, mul_one] using
    summable_rpow_mul_pow_div_stepFactorial_shift N hC zero_le_one

/-- Summability of the shifted comparison series
$\sum_{k=0}^\infty C^{(k + 2N + 2)/(2N + 2)} / (k + 2N + 2 - N)\tilde{!}$ for $C > 0$. -/
theorem summable_rpow_div_stepFactorial_of_pos (N : ℕ) {C : ℝ} (hC : 0 < C) :
    Summable (fun k : ℕ ↦
      C ^ (((k + (2 * N + 2) : ℕ) : ℝ) / ((2 * N + 2 : ℕ) : ℝ)) /
        (stepFactorial N (k + (2 * N + 2) - N) : ℝ)) :=
  summable_rpow_div_stepFactorial_shift N hC.le

end Papers.arxiv_2407_14423
