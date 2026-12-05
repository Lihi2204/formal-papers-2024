module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "First Order Linear
   Proportional Difference Equation with Integration Factor the $(s,t)$-Pantograph Function",
   arXiv:2405.11332, https://arxiv.org/abs/2405.11332. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11332.Defs
public import Papers.arxiv_2405_11332.Preliminaries
public import Papers.arxiv_2405_11332.ChainRule

/-!
# Power Series Solutions and the Operator Method for $(s,t)$-Difference Equations

This module formalizes Sections 4.2 and 4.3 of `arXiv:2405.11332` under standard Lean axioms:

* Power series solution of $\mathbf{D}_{s,t} y(x) = \alpha (a y(x) + b y(u x)) + \beta(x)$ with
  $y(0) = a_0$ (`seriesSolCoeff`, `seriesSolCoeff_rec`, `seriesSol`, `theorem4_series_solution`),
  together with analytic and finite-support convergence criteria
  (`summable_seriesSol_inhom_of_bound`, `theorem4_series_solution_of_bound`,
  `theorem4_series_solution_of_finSupport`).
* Specializations to $\mathbf{D}_{s,t} y(x) = \alpha y(u x) + \beta(x)$ (`cor6Sol`,
  `corollary6_solution`, `corollary6_solution_of_bound`) and
  $\mathbf{D}_{s,t} y(x) = y(x) - q y(q x) + \beta(x)$ (`cor7Sol`, `corollary7_solution`,
  `corollary7_solution_of_bound`).
* Explicit affine and monomial forcing examples: a counterexample to the literal affine formula
  missing its linear term (`example7_literal_counterexample`), the repaired affine solution
  (`example7_repaired`), and the monomial forcing solution (`example8_solution`).
* Resonant pantograph forcing (`thm5Sol`, `theorem5_forcing_series`, `theorem5_series_eq`,
  `theorem5_solution`) and its specializations (`corollary8_solution`, `corollary9_solution`).
* The operator method (`operator_identity_pantograph`), a counterexample when $\beta \ne \alpha/u$
  (`theorem6_literal_counterexample`), and the repaired general solution
  (`theorem6_solution_general`, `theorem6_solution`).
-/

namespace Papers.arxiv_2405_11332

public section

open Filter Topology
open scoped BigOperators

/-! ### Private arithmetic, algebraic, and convergence helpers -/

private theorem fibConst_three_neg_two : LucasSequence.fibConst 3 (-2) = 2 := by
  have h := LucasSequence.fibConst_real_eq (show (0 : ℝ) ≤ (3 : ℝ) ^ 2 + 4 * (-2 : ℝ) by norm_num)
  rw [show (3 : ℝ) ^ 2 + 4 * (-2 : ℝ) = 1 by norm_num, Real.sqrt_one] at h
  norm_num at h
  simpa using h

private theorem fibConstConj_three_neg_two : LucasSequence.fibConstConj 3 (-2) = 1 := by
  have h :=
    LucasSequence.fibConstConj_real_eq (show (0 : ℝ) ≤ (3 : ℝ) ^ 2 + 4 * (-2 : ℝ) by norm_num)
  rw [show (3 : ℝ) ^ 2 + 4 * (-2 : ℝ) = 1 by norm_num, Real.sqrt_one] at h
  norm_num at h
  simpa using h

private theorem fibRatio_three_neg_two : LucasSequence.fibRatio 3 (-2) = 1 / 2 := by
  rw [LucasSequence.fibRatio_def, fibConst_three_neg_two, fibConstConj_three_neg_two]

private theorem three_neg_two_params :
    LucasSequence.fibConst 3 (-2) ≠ 0 ∧ (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) ≠ 0 ∧
      ‖LucasSequence.fibRatio 3 (-2)‖ < 1 ∧ 1 < ‖LucasSequence.fibConst 3 (-2)‖ ∧
      ‖(1 / 2 : ℂ)‖ < ‖LucasSequence.fibConst 3 (-2)‖ := by
  rw [fibConst_three_neg_two, fibRatio_three_neg_two]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem stFact_ne_zero_of_stNum_succ_ne_zero {s t : ℂ}
    (hnum : ∀ k : ℕ, stNum s t (k + 1) ≠ 0) (n : ℕ) : stFact s t n ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih => rw [stFact_succ]; exact mul_ne_zero ih (hnum k)

private theorem stFact_eq_prod_range (s t : ℂ) (n : ℕ) :
    stFact s t n = ∏ j ∈ Finset.range n, stNum s t (j + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [stFact_succ, Finset.prod_range_succ, ih]

private theorem two_mul_sum_Ico_id {k n : ℕ} (hkn : k ≤ n) :
    2 * ∑ j ∈ Finset.Ico (k + 1) (n + 1), j = (n - k) * (n + k + 1) := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]
    zify [hkm, Nat.le_succ_of_le hkm]
    ring

private theorem norm_stNum_succ_ge {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (j : ℕ) :
    ((1 - ‖LucasSequence.fibRatio s t‖) / ‖1 - LucasSequence.fibRatio s t‖) *
        ‖LucasSequence.fibConst s t‖ ^ j ≤
      ‖stNum s t (j + 1)‖ := by
  have hq1 : LucasSequence.fibRatio s t ≠ 1 := LucasSequence.fibRatio_ne_one hφ hdisc
  rw [stNum_succ_eq_pow_mul_qInt hφ hdisc j, QCalculus.qInt_eq_one_sub_pow_div hq1,
    norm_mul, norm_pow, norm_div]
  have hsub : 1 - ‖LucasSequence.fibRatio s t‖ ≤ ‖1 - LucasSequence.fibRatio s t ^ (j + 1)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (LucasSequence.fibRatio s t ^ (j + 1))
    rw [norm_one, norm_pow] at htri
    have hpow : ‖LucasSequence.fibRatio s t‖ ^ (j + 1) ≤ ‖LucasSequence.fibRatio s t‖ := by
      rw [pow_succ']
      calc ‖LucasSequence.fibRatio s t‖ * ‖LucasSequence.fibRatio s t‖ ^ j
          ≤ ‖LucasSequence.fibRatio s t‖ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
        _ = ‖LucasSequence.fibRatio s t‖ := mul_one _
    linarith
  rw [mul_comm]
  gcongr

private theorem summable_succ_mul_pow {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * γ ^ n := by
  have hγn : ‖γ‖ < 1 := by simpa [Real.norm_of_nonneg hγ0] using hγ1
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) * γ ^ n := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (k := 1) hγn
  exact (h1.add (summable_geometric_of_lt_one hγ0 hγ1)).congr fun n ↦ by ring

private theorem cor7_pan_term_eq {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1) (w : ℂ) (n : ℕ) :
    (LucasSequence.fibConst s t)⁻¹ ^ (n.choose 2) *
        ((1 - LucasSequence.fibRatio s t) * w) ^ n =
      stDeformedPow 1 (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) n *
        (1 * w) ^ n / stFact s t n := by
  have h1q : 1 - LucasSequence.fibRatio s t ≠ 0 :=
    sub_ne_zero.mpr (LucasSequence.fibRatio_ne_one hφ hdisc).symm
  have hpoch : TauCeti.qPochhammer (LucasSequence.fibRatio s t)
      (LucasSequence.fibRatio s t) n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  rw [one_mul, stDeformedPow_eq_qAddPow, QCalculus.qAddPow_one_neg_eq_qPochhammer,
    stFact_eq_pow_mul_qPochhammer_div hφ hdisc n, inv_pow, mul_pow]
  field_simp [hφ, h1q, hpoch]

private theorem cor7_inhom_term_eq {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (coeff : ℕ → ℂ) (w : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        LucasSequence.fibConst s t ^ (k.choose 2) /
          ((1 - LucasSequence.fibRatio s t) ^ k *
            (1 - LucasSequence.fibRatio s t ^ (k + 1))) * coeff k) *
        (1 - LucasSequence.fibRatio s t) ^ (n + 1) *
        (LucasSequence.fibConst s t)⁻¹ ^ ((n + 1).choose 2) * w ^ (n + 1) =
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * 1 ^ (n - k) /
          stDeformedPow 1 (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) (k + 1)) *
        coeff k) *
      stDeformedPow 1 (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) (n + 1) *
      w ^ (n + 1) / stFact s t (n + 1) := by
  have h1q : 1 - LucasSequence.fibRatio s t ≠ 0 :=
    sub_ne_zero.mpr (LucasSequence.fibRatio_ne_one hφ hdisc).symm
  have hinner :
      ∑ k ∈ Finset.range (n + 1),
          LucasSequence.fibConst s t ^ (k.choose 2) /
            ((1 - LucasSequence.fibRatio s t) ^ k *
              (1 - LucasSequence.fibRatio s t ^ (k + 1))) * coeff k =
        ∑ k ∈ Finset.range (n + 1),
          (stFact s t k * 1 ^ (n - k) /
            stDeformedPow 1 (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) (k + 1)) *
          coeff k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, stFact_eq_pow_mul_qPochhammer_div hφ hdisc k,
      stDeformedPow_eq_qAddPow, QCalculus.qAddPow_one_neg_eq_qPochhammer,
      TauCeti.qPochhammer_succ, ← pow_succ']
    have hpoch_k : TauCeti.qPochhammer (LucasSequence.fibRatio s t)
        (LucasSequence.fibRatio s t) k ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
    have h1qk : 1 - LucasSequence.fibRatio s t ^ (k + 1) ≠ 0 := by
      intro heq
      have h1 : ‖LucasSequence.fibRatio s t ^ (k + 1)‖ = 1 := by
        rw [← sub_eq_zero.mp heq]; simp
      rw [norm_pow] at h1
      have hlt : ‖LucasSequence.fibRatio s t‖ ^ (k + 1) < 1 :=
        pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero k)
      linarith
    field_simp [h1q, hpoch_k, h1qk]
  have hpoch_n : TauCeti.qPochhammer (LucasSequence.fibRatio s t)
      (LucasSequence.fibRatio s t) (n + 1) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)
  rw [hinner, stDeformedPow_eq_qAddPow, QCalculus.qAddPow_one_neg_eq_qPochhammer,
    stFact_eq_pow_mul_qPochhammer_div hφ hdisc (n + 1), inv_pow]
  field_simp [hφ, h1q, hpoch_n]

private theorem stFact_three_neg_two_eq_cast (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ stFact 3 (-2) n = (r : ℂ) := by
  induction n with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr, hrf⟩ := ih
    have hnum : stNum 3 (-2) (k + 1) = ((2 : ℝ) ^ (k + 1) - 1 : ℝ) := by
      rw [stNum_eq_binet (by norm_num : (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) ≠ 0) (k + 1),
        fibConst_three_neg_two, fibConstConj_three_neg_two]
      norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) - 1 := by
      have h2 : (1 : ℝ) < (2 : ℝ) ^ (k + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
      linarith
    refine ⟨r * ((2 : ℝ) ^ (k + 1) - 1), mul_pos hr hpos, ?_⟩
    rw [stFact_succ, hrf, hnum, Complex.ofReal_mul]

private theorem stDeformedPow_one_one_half_eq_cast (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ stDeformedPow 1 1 (1 / 2) n = (r : ℂ) := by
  induction n with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr, hrf⟩ := ih
    refine ⟨r * (1 + (1 / 2 : ℝ) ^ k), mul_pos hr (by positivity), ?_⟩
    rw [stDeformedPow_succ, hrf]; push_cast; ring

private theorem stPantograph_three_neg_two_one_one_two_half_ne_zero :
    stPantograph 3 (-2) 1 1 2 (1 / 2) ≠ 0 := by
  obtain ⟨hφ, hdisc, hq, hφ1, hu⟩ := three_neg_two_params
  have hsum := summable_stPantograph_term hφ hdisc hq hφ1 hu 1 1 2
  have hre_nonneg : ∀ n : ℕ, 0 ≤ (stDeformedPow 1 1 (1 / 2) n * 2 ^ n / stFact 3 (-2) n).re := by
    intro n
    obtain ⟨d, hd, hdeq⟩ := stDeformedPow_one_one_half_eq_cast n
    obtain ⟨f, hf, hfeq⟩ := stFact_three_neg_two_eq_cast n
    rw [hdeq, hfeq,
      show (d : ℂ) * (2 : ℂ) ^ n / (f : ℂ) = (((d * (2 : ℝ) ^ n / f : ℝ) : ℂ)) by
        push_cast; rfl,
      Complex.ofReal_re]
    positivity
  have hre_ge : (1 : ℝ) ≤ (stPantograph 3 (-2) 1 1 2 (1 / 2)).re := by
    rw [stPantograph_def, Complex.re_tsum hsum]
    simpa using (Complex.reCLM.summable hsum).le_tsum (0 : ℕ) (fun n _ ↦ hre_nonneg n)
  intro hzero
  rw [hzero, Complex.zero_re] at hre_ge
  linarith

/-! ### Section 4.2: Power series solution (Theorem 4) -/

/-- The power series coefficients $a_n$ in the series solution of
$\mathbf{D}_{s,t} y(x) = \alpha (a y(x) + b y(u x)) + \sum_{n=0}^\infty b_n x^n$ with
$y(0) = a_0$. -/
noncomputable def seriesSolCoeff (s t a b u α a₀ : ℂ) (coeff : ℕ → ℂ) : ℕ → ℂ
  | 0 => a₀
  | n + 1 =>
    (stDeformedPow a b u (n + 1) / stFact s t (n + 1)) *
      (α ^ (n + 1) * a₀ +
        ∑ k ∈ Finset.range (n + 1),
          (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k)

@[simp] theorem seriesSolCoeff_zero (s t a b u α a₀ : ℂ) (coeff : ℕ → ℂ) :
    seriesSolCoeff s t a b u α a₀ coeff 0 = a₀ := by rfl

theorem seriesSolCoeff_succ (s t a b u α a₀ : ℂ) (coeff : ℕ → ℂ) (n : ℕ) :
    seriesSolCoeff s t a b u α a₀ coeff (n + 1) =
      (stDeformedPow a b u (n + 1) / stFact s t (n + 1)) *
        (α ^ (n + 1) * a₀ +
          ∑ k ∈ Finset.range (n + 1),
            (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) := by rfl

/-- Recurrence relation satisfied by the power series coefficients:
$a_{n+1} = \frac{a + b u^n}{\{n+1\}_{s,t}} \alpha a_n + \frac{b_n}{\{n+1\}_{s,t}}$. -/
theorem seriesSolCoeff_rec {s t a b u : ℂ} (hdp : ∀ k : ℕ, stDeformedPow a b u (k + 1) ≠ 0)
    (hnum : ∀ k : ℕ, stNum s t (k + 1) ≠ 0) (α a₀ : ℂ) (coeff : ℕ → ℂ) (n : ℕ) :
    seriesSolCoeff s t a b u α a₀ coeff (n + 1) =
      ((a + b * u ^ n) / stNum s t (n + 1)) * α * seriesSolCoeff s t a b u α a₀ coeff n +
        coeff n / stNum s t (n + 1) := by
  have hfact : ∀ k : ℕ, stFact s t k ≠ 0 := stFact_ne_zero_of_stNum_succ_ne_zero hnum
  cases n with
  | zero =>
    rw [seriesSolCoeff_succ, seriesSolCoeff_zero, Finset.sum_range_one]
    simp only [Nat.zero_add, Nat.sub_self, pow_zero, pow_one, mul_one, stFact_zero, stFact_one,
      stNum_one, stDeformedPow_one, div_one]
    have hdp1 : a + b ≠ 0 := by simpa using hdp 0
    field_simp [hdp1]
  | succ m =>
    rw [seriesSolCoeff_succ, seriesSolCoeff_succ, Finset.sum_range_succ, Nat.sub_self, pow_zero,
      mul_one]
    have hsum_α :
        ∑ k ∈ Finset.range (m + 1),
            (stFact s t k * α ^ (m + 1 - k) / stDeformedPow a b u (k + 1)) * coeff k =
          α * ∑ k ∈ Finset.range (m + 1),
            (stFact s t k * α ^ (m - k) / stDeformedPow a b u (k + 1)) * coeff k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show m + 1 - k = m - k + 1 by omega, pow_succ]
      ring
    rw [hsum_α]
    have hdp_m2 : stDeformedPow a b u (m + 2) ≠ 0 := hdp (m + 1)
    have hfm1 : stFact s t (m + 1) ≠ 0 := hfact (m + 1)
    have hnm2 : stNum s t (m + 2) ≠ 0 := hnum (m + 1)
    set S : ℂ := ∑ k ∈ Finset.range (m + 1),
      (stFact s t k * α ^ (m - k) / stDeformedPow a b u (k + 1)) * coeff k
    calc (stDeformedPow a b u (m + 2) / stFact s t (m + 2)) *
          (α ^ (m + 2) * a₀ +
            (α * S + stFact s t (m + 1) / stDeformedPow a b u (m + 2) * coeff (m + 1)))
        = (stDeformedPow a b u (m + 2) / stFact s t (m + 2)) * (α * (α ^ (m + 1) * a₀ + S)) +
          (stDeformedPow a b u (m + 2) / stFact s t (m + 2)) *
            (stFact s t (m + 1) / stDeformedPow a b u (m + 2) * coeff (m + 1)) := by
          rw [pow_succ]; ring
      _ = ((a + b * u ^ (m + 1)) / stNum s t (m + 2)) * α *
            ((stDeformedPow a b u (m + 1) / stFact s t (m + 1)) * (α ^ (m + 1) * a₀ + S)) +
          coeff (m + 1) / stNum s t (m + 2) := by
          congr 1
          · rw [stDeformedPow_succ, stFact_succ]; field_simp [hfm1, hnm2]
          · rw [stFact_succ]; field_simp [hdp_m2, hfm1, hnm2]

/-- The power series solution
$y(x) = a_0 \mathrm{E}_{s,t}(a,b;\alpha x, u) +
\sum_{n=1}^\infty \left(\sum_{k=0}^{n-1}
\frac{\{k\}_{s,t}! \alpha^{n-k-1}}{(a \oplus b)_{1,u}^{k+1}} b_k\right)
(a \oplus b)_{1,u}^n \frac{x^n}{\{n\}_{s,t}!}$. -/
noncomputable def seriesSol (s t a b u α a₀ : ℂ) (coeff : ℕ → ℂ) (x : ℂ) : ℂ :=
  a₀ * stPantograph s t a b (α * x) u +
    ∑' n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) *
      stDeformedPow a b u (n + 1) * x ^ (n + 1) / stFact s t (n + 1)

theorem seriesSol_def (s t a b u α a₀ : ℂ) (coeff : ℕ → ℂ) (x : ℂ) :
    seriesSol s t a b u α a₀ coeff x =
      a₀ * stPantograph s t a b (α * x) u +
        ∑' n : ℕ,
          (∑ k ∈ Finset.range (n + 1),
            (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) *
          stDeformedPow a b u (n + 1) * x ^ (n + 1) / stFact s t (n + 1) := by rfl

/-- Initial condition $y(0) = a_0$ for `seriesSol`. -/
@[simp] theorem seriesSol_zero (s t a b u α a₀ : ℂ) (coeff : ℕ → ℂ) :
    seriesSol s t a b u α a₀ coeff 0 = a₀ := by
  rw [seriesSol_def, mul_zero, stPantograph_zero_arg, mul_one]
  have hzero : (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) *
      stDeformedPow a b u (n + 1) * (0 : ℂ) ^ (n + 1) / stFact s t (n + 1)) = fun _ ↦ 0 := by
    ext n; simp
  rw [hzero, tsum_zero, add_zero]

/-- Summability of the combined power series $\sum_{n=0}^\infty a_n x^n$ from summability of
its homogeneous pantograph and inhomogeneous parts. -/
theorem summable_seriesSolCoeff_of_parts {s t a b u α a₀ : ℂ} {coeff : ℕ → ℂ} {x : ℂ}
    (hs_pan : Summable fun n : ℕ ↦ stDeformedPow a b u n * (α * x) ^ n / stFact s t n)
    (hs_inhom : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) *
      stDeformedPow a b u (n + 1) * x ^ (n + 1) / stFact s t (n + 1)) :
    Summable fun n : ℕ ↦ seriesSolCoeff s t a b u α a₀ coeff n * x ^ n := by
  rw [← summable_nat_add_iff 1]
  have hpan1 := ((summable_nat_add_iff 1).mpr hs_pan).mul_left a₀
  refine (hpan1.add hs_inhom).congr fun n ↦ ?_
  rw [seriesSolCoeff_succ, mul_pow]
  ring

/-- Expansion of `seriesSol` as the single power series $\sum_{n=0}^\infty a_n x^n$. -/
theorem seriesSol_eq_tsum_seriesSolCoeff {s t a b u α a₀ : ℂ} {coeff : ℕ → ℂ} {x : ℂ}
    (hs_pan : Summable fun n : ℕ ↦ stDeformedPow a b u n * (α * x) ^ n / stFact s t n)
    (hs_inhom : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) *
      stDeformedPow a b u (n + 1) * x ^ (n + 1) / stFact s t (n + 1)) :
    seriesSol s t a b u α a₀ coeff x =
      ∑' n : ℕ, seriesSolCoeff s t a b u α a₀ coeff n * x ^ n := by
  have hcomb := summable_seriesSolCoeff_of_parts (a₀ := a₀) hs_pan hs_inhom
  have hpan1 := ((summable_nat_add_iff 1).mpr hs_pan).mul_left a₀
  rw [hcomb.tsum_eq_zero_add, seriesSolCoeff_zero, pow_zero, mul_one, seriesSol_def,
    stPantograph_def, hs_pan.tsum_eq_zero_add]
  have h0 : stDeformedPow a b u 0 * (α * x) ^ 0 / stFact s t 0 = 1 := by simp
  rw [h0, mul_add, mul_one, add_assoc, ← tsum_mul_left, ← hpan1.tsum_add hs_inhom]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [seriesSolCoeff_succ, mul_pow]
  ring

/-- Theorem 4: power series solution of
$\mathbf{D}_{s,t} y(x) = \alpha (a y(x) + b y(u x)) + \beta(x)$ for
$\beta(x) = \sum_{n=0}^\infty b_n x^n$ at $x \ne 0$ under summability. -/
theorem theorem4_series_solution {s t a b u α a₀ : ℂ} {coeff : ℕ → ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hdp : ∀ k : ℕ, stDeformedPow a b u (k + 1) ≠ 0) {x : ℂ} (hx : x ≠ 0)
    (hpan_φ : Summable fun n : ℕ ↦
      stDeformedPow a b u n * (α * (LucasSequence.fibConst s t * x)) ^ n / stFact s t n)
    (hpan_φ' : Summable fun n : ℕ ↦
      stDeformedPow a b u n * (α * (LucasSequence.fibConstConj s t * x)) ^ n / stFact s t n)
    (hpan_x : Summable fun n : ℕ ↦ stDeformedPow a b u n * (α * x) ^ n / stFact s t n)
    (hpan_ux : Summable fun n : ℕ ↦ stDeformedPow a b u n * (α * (u * x)) ^ n / stFact s t n)
    (hinhom_φ : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) *
      stDeformedPow a b u (n + 1) * (LucasSequence.fibConst s t * x) ^ (n + 1) /
      stFact s t (n + 1))
    (hinhom_φ' : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) *
      stDeformedPow a b u (n + 1) * (LucasSequence.fibConstConj s t * x) ^ (n + 1) /
      stFact s t (n + 1))
    (hinhom_x : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) *
      stDeformedPow a b u (n + 1) * x ^ (n + 1) / stFact s t (n + 1))
    (hinhom_ux : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) *
      stDeformedPow a b u (n + 1) * (u * x) ^ (n + 1) / stFact s t (n + 1))
    (hβ : Summable fun n : ℕ ↦ coeff n * x ^ n) :
    stDeriv s t (seriesSol s t a b u α a₀ coeff) x =
      α * (a * seriesSol s t a b u α a₀ coeff x + b * seriesSol s t a b u α a₀ coeff (u * x)) +
        ∑' n : ℕ, coeff n * x ^ n := by
  let A : ℕ → ℂ := seriesSolCoeff s t a b u α a₀ coeff
  have hA_φ := summable_seriesSolCoeff_of_parts (a₀ := a₀) hpan_φ hinhom_φ
  have hA_φ' := summable_seriesSolCoeff_of_parts (a₀ := a₀) hpan_φ' hinhom_φ'
  have hA_x := summable_seriesSolCoeff_of_parts (a₀ := a₀) hpan_x hinhom_x
  have hA_ux := summable_seriesSolCoeff_of_parts (a₀ := a₀) hpan_ux hinhom_ux
  have hnum : ∀ k : ℕ, stNum s t (k + 1) ≠ 0 := stNum_succ_ne_zero hφ hdisc hq
  have hderiv_eq :
      stDeriv s t (seriesSol s t a b u α a₀ coeff) x =
        stDeriv s t (fun r ↦ ∑' n : ℕ, A n * r ^ n) x := by
    rw [stDeriv_of_ne_zero hφ _ hx, stDeriv_of_ne_zero hφ _ hx,
      seriesSol_eq_tsum_seriesSolCoeff hpan_φ hinhom_φ,
      seriesSol_eq_tsum_seriesSolCoeff hpan_φ' hinhom_φ']
  rw [hderiv_eq, stDeriv_tsum hφ (fun n r ↦ A n * r ^ n) hx hA_φ hA_φ']
  have hsd : Summable fun n : ℕ ↦ stDeriv s t (fun r ↦ A n * r ^ n) x := by
    refine ((hA_φ.sub hA_φ').div_const
      ((LucasSequence.fibConst s t - LucasSequence.fibConstConj s t) * x)).congr fun n ↦ ?_
    exact (stDeriv_of_ne_zero hφ (fun r ↦ A n * r ^ n) hx).symm
  rw [hsd.tsum_eq_zero_add]
  have h0 : stDeriv s t (fun r ↦ A 0 * r ^ 0) x = 0 := by simp
  rw [h0, zero_add]
  have hterm : ∀ n : ℕ,
      stDeriv s t (fun r ↦ A (n + 1) * r ^ (n + 1)) x =
        ((α * a) * (A n * x ^ n) + (α * b) * (A n * (u * x) ^ n)) + coeff n * x ^ n := by
    intro n
    rw [stDeriv_const_mul hφ _ _ hx, stDeriv_pow hφ hdisc (n + 1) x, Nat.add_sub_cancel]
    have hrec := seriesSolCoeff_rec hdp hnum α a₀ coeff n
    have hne : stNum s t (n + 1) ≠ 0 := hnum n
    dsimp only [A]
    rw [hrec, mul_pow]
    field_simp [hne]
  simp_rw [hterm]
  have h1 := hA_x.mul_left (α * a)
  have h2 := hA_ux.mul_left (α * b)
  rw [(h1.add h2).tsum_add hβ, h1.tsum_add h2, tsum_mul_left, tsum_mul_left,
    seriesSol_eq_tsum_seriesSolCoeff hpan_x hinhom_x,
    seriesSol_eq_tsum_seriesSolCoeff hpan_ux hinhom_ux]
  ring

/-- Analytic convergence criterion for the inhomogeneous series in `seriesSol`: if
$|b_k| \le M R^k$, $|q| < 1$, $1 < |\varphi_{s,t}|$, $|u| < |\varphi_{s,t}|$, and
$R |w| < |\varphi_{s,t}|$, then the inhomogeneous series converges absolutely at $w$. -/
theorem summable_seriesSol_inhom_of_bound {s t a b u α : ℂ} {coeff : ℕ → ℂ} {M R : ℝ} {w : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖)
    (hdp : ∀ k : ℕ, stDeformedPow a b u (k + 1) ≠ 0)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hcoeff : ∀ k : ℕ, ‖coeff k‖ ≤ M * R ^ k)
    (hw : R * ‖w‖ < ‖LucasSequence.fibConst s t‖) :
    Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) *
      stDeformedPow a b u (n + 1) * w ^ (n + 1) / stFact s t (n + 1) := by
  set φ := LucasSequence.fibConst s t
  set q := LucasSequence.fibRatio s t
  set c : ℝ := (1 - ‖q‖) / ‖1 - q‖
  have hc_pos : 0 < c :=
    div_pos (sub_pos.mpr hq)
      (norm_pos_iff.mpr (sub_ne_zero.mpr (LucasSequence.fibRatio_ne_one hφ hdisc).symm))
  set Mu : ℝ := max 1 ‖u‖
  have hMu1 : 1 ≤ Mu := le_max_left _ _
  have hMu_lt : Mu < ‖φ‖ := max_lt hφ1 hu
  set r : ℝ := Mu / ‖φ‖ with hr_def
  have hr0 : 0 ≤ r := div_nonneg (by positivity) (norm_nonneg _)
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr hMu_lt
  set θ : ℝ := R * ‖w‖ / ‖φ‖ with hθ_def
  have hθ0 : 0 ≤ θ := div_nonneg (mul_nonneg hR (norm_nonneg _)) (norm_nonneg _)
  have hθ1 : θ < 1 := (div_lt_one (by positivity)).mpr hw
  set γ : ℝ := (θ + 1) / 2 with hγ_def
  have hγ0 : 0 < γ := by linarith
  have hγ1 : γ < 1 := by linarith
  have hθγ : θ ≤ γ := by linarith
  set A : ℝ := ‖α‖ * (‖a‖ + ‖b‖) / c with hA_def
  have hA0 : 0 ≤ A := by positivity
  have htend : Tendsto (fun n : ℕ ↦ A * ‖w‖ * r ^ (n / 2)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun n hn ↦ by omega⟩
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp hdiv).const_mul (A * ‖w‖)
  have hev : ∀ᶠ n : ℕ in atTop, A * ‖w‖ * r ^ (n / 2) ≤ γ :=
    (htend.eventually (gt_mem_nhds hγ0)).mono fun _ hn ↦ hn.le
  refine Summable.of_norm_bounded_eventually
    ((summable_succ_mul_pow hγ0.le hγ1).mul_left (M * ‖w‖ / c)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with n hn
  have hrewrite :
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / stDeformedPow a b u (k + 1)) * coeff k) *
        stDeformedPow a b u (n + 1) * w ^ (n + 1) / stFact s t (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        ((∏ j ∈ Finset.Ico (k + 1) (n + 1), (a + b * u ^ j)) /
          (∏ j ∈ Finset.Ico k (n + 1), stNum s t (j + 1))) *
        (α ^ (n - k) * coeff k * w ^ (n + 1)) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdp_split : stDeformedPow a b u (n + 1) =
        stDeformedPow a b u (k + 1) * ∏ j ∈ Finset.Ico (k + 1) (n + 1), (a + b * u ^ j) := by
      rw [stDeformedPow_def, stDeformedPow_def]
      exact (Finset.prod_range_mul_prod_Ico _ (by omega)).symm
    have hfact_split : stFact s t (n + 1) =
        stFact s t k * ∏ j ∈ Finset.Ico k (n + 1), stNum s t (j + 1) := by
      rw [stFact_eq_prod_range, stFact_eq_prod_range]
      exact (Finset.prod_range_mul_prod_Ico _ (by omega)).symm
    have hprod_ne : (∏ j ∈ Finset.Ico k (n + 1), stNum s t (j + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ stNum_succ_ne_zero hφ hdisc hq j
    rw [hdp_split, hfact_split]
    field_simp [hdp k, stFact_ne_zero hφ hdisc hq k, hprod_ne]
  rw [hrewrite]
  have hterm_le : ∀ k ∈ Finset.range (n + 1),
      ‖((∏ j ∈ Finset.Ico (k + 1) (n + 1), (a + b * u ^ j)) /
          (∏ j ∈ Finset.Ico k (n + 1), stNum s t (j + 1))) *
        (α ^ (n - k) * coeff k * w ^ (n + 1))‖ ≤
      (M * ‖w‖ / c) * γ ^ n := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    set S : ℕ := ∑ j ∈ Finset.Ico (k + 1) (n + 1), j
    have hnum_le : ‖∏ j ∈ Finset.Ico (k + 1) (n + 1), (a + b * u ^ j)‖ ≤
        Mu ^ S * (‖a‖ + ‖b‖) ^ (n - k) := by
      rw [norm_prod]
      calc ∏ j ∈ Finset.Ico (k + 1) (n + 1), ‖a + b * u ^ j‖
          ≤ ∏ j ∈ Finset.Ico (k + 1) (n + 1), (Mu ^ j * (‖a‖ + ‖b‖)) := by
            gcongr with j _
            have h1j : (1 : ℝ) ≤ Mu ^ j := one_le_pow₀ hMu1
            have huj : ‖u‖ ^ j ≤ Mu ^ j := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j
            calc ‖a + b * u ^ j‖
                ≤ ‖a‖ + ‖b‖ * ‖u‖ ^ j := by
                  simpa [norm_mul, norm_pow] using norm_add_le a (b * u ^ j)
              _ ≤ ‖a‖ * Mu ^ j + ‖b‖ * Mu ^ j := by
                  gcongr; exact le_mul_of_one_le_right (norm_nonneg a) h1j
              _ = Mu ^ j * (‖a‖ + ‖b‖) := by ring
        _ = Mu ^ S * (‖a‖ + ‖b‖) ^ (n - k) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
              Nat.card_Ico, show n + 1 - (k + 1) = n - k by omega]
    have hden_ge : c ^ (n - k + 1) * ‖φ‖ ^ (k + S) ≤
        ‖∏ j ∈ Finset.Ico k (n + 1), stNum s t (j + 1)‖ := by
      rw [norm_prod]
      calc c ^ (n - k + 1) * ‖φ‖ ^ (k + S)
          = ∏ j ∈ Finset.Ico k (n + 1), (c * ‖φ‖ ^ j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
              show n + 1 - k = n - k + 1 by omega, Finset.prod_pow_eq_pow_sum,
              Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        _ ≤ ∏ j ∈ Finset.Ico k (n + 1), ‖stNum s t (j + 1)‖ := by
            gcongr with j _; exact norm_stNum_succ_ge hφ hdisc hq j
    have hrS : r ^ S ≤ (r ^ (n / 2)) ^ (n - k) := by
      have h2S : 2 * S = (n - k) * (n + k + 1) := two_mul_sum_Ico_id hkn
      have hS_ge : (n - k) * (n / 2) ≤ S := by
        have hdiv2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have hmul : 2 * ((n - k) * (n / 2)) ≤ 2 * S := by
          calc 2 * ((n - k) * (n / 2)) = (n - k) * (2 * (n / 2)) := by ring
            _ ≤ (n - k) * (n + k + 1) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 * S := h2S.symm
        omega
      rw [← pow_mul, mul_comm (n / 2)]
      exact pow_le_pow_of_le_one hr0 hr1.le hS_ge
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
    have hfrac := div_le_div₀ (by positivity) hnum_le
      (show 0 < c ^ (n - k + 1) * ‖φ‖ ^ (k + S) by positivity) hden_ge
    have hcoeff_k := hcoeff k
    calc (‖∏ j ∈ Finset.Ico (k + 1) (n + 1), (a + b * u ^ j)‖ /
            ‖∏ j ∈ Finset.Ico k (n + 1), stNum s t (j + 1)‖) *
          (‖α‖ ^ (n - k) * ‖coeff k‖ * ‖w‖ ^ (n + 1))
        ≤ ((Mu ^ S * (‖a‖ + ‖b‖) ^ (n - k)) / (c ^ (n - k + 1) * ‖φ‖ ^ (k + S))) *
            (‖α‖ ^ (n - k) * (M * R ^ k) * ‖w‖ ^ (n + 1)) :=
          mul_le_mul hfrac
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcoeff_k (by positivity)) (by positivity))
            (by positivity) (by positivity)
      _ = (M * ‖w‖ / c) * θ ^ k * ((A * ‖w‖) ^ (n - k) * r ^ S) := by
          have hwpow : ‖w‖ ^ (n + 1) = ‖w‖ * ‖w‖ ^ k * ‖w‖ ^ (n - k) := by
            rw [pow_succ', mul_assoc, ← pow_add, show k + (n - k) = n by omega]
          have hφpos : ‖φ‖ ≠ 0 := norm_ne_zero_iff.mpr hφ
          have hθp : θ ^ k = R ^ k * ‖w‖ ^ k / ‖φ‖ ^ k := by rw [hθ_def, div_pow, mul_pow]
          have hAp : (A * ‖w‖) ^ (n - k) =
              ‖α‖ ^ (n - k) * (‖a‖ + ‖b‖) ^ (n - k) * ‖w‖ ^ (n - k) / c ^ (n - k) := by
            rw [mul_pow, hA_def, div_pow, mul_pow]; ring
          have hrp : r ^ S = Mu ^ S / ‖φ‖ ^ S := by rw [hr_def, div_pow]
          rw [hwpow, pow_succ, pow_add ‖φ‖ k S, hθp, hAp, hrp]
          have halg : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : ℝ,
              x3 ≠ 0 → x4 ≠ 0 → x5 ≠ 0 → x6 ≠ 0 →
              (x1 * x2) / (x4 * x3 * (x5 * x6)) * (x7 * (x8 * x9) * (x10 * x11 * x12)) =
                (x8 * x10 / x3) * (x9 * x11 / x5) * ((x7 * x2 * x12 / x4) * (x1 / x6)) := by
            intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 h3 h4 h5 h6
            field_simp [h3, h4, h5, h6]
          exact halg _ _ _ _ _ _ _ _ _ _ _ _ hc_pos.ne' (pow_ne_zero _ hc_pos.ne')
            (pow_ne_zero _ hφpos) (pow_ne_zero _ hφpos)
      _ ≤ (M * ‖w‖ / c) * γ ^ k * ((A * ‖w‖) ^ (n - k) * (r ^ (n / 2)) ^ (n - k)) := by gcongr
      _ = (M * ‖w‖ / c) * γ ^ k * (A * ‖w‖ * r ^ (n / 2)) ^ (n - k) := by rw [← mul_pow]
      _ ≤ (M * ‖w‖ / c) * γ ^ k * γ ^ (n - k) := by gcongr
      _ = (M * ‖w‖ / c) * γ ^ n := by
          rw [mul_assoc, ← pow_add, show k + (n - k) = n by omega]
  calc ‖∑ k ∈ Finset.range (n + 1),
          ((∏ j ∈ Finset.Ico (k + 1) (n + 1), (a + b * u ^ j)) /
            (∏ j ∈ Finset.Ico k (n + 1), stNum s t (j + 1))) *
          (α ^ (n - k) * coeff k * w ^ (n + 1))‖
      ≤ ∑ k ∈ Finset.range (n + 1),
          ‖((∏ j ∈ Finset.Ico (k + 1) (n + 1), (a + b * u ^ j)) /
            (∏ j ∈ Finset.Ico k (n + 1), stNum s t (j + 1))) *
          (α ^ (n - k) * coeff k * w ^ (n + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n + 1), ((M * ‖w‖ / c) * γ ^ n) := Finset.sum_le_sum hterm_le
    _ = (M * ‖w‖ / c) * (((n : ℝ) + 1) * γ ^ n) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- Analytic form of Theorem 4: if $|b_k| \le M R^k$ with $R |x| < 1$, $|q| < 1$,
$1 < |\varphi_{s,t}|$, $|u| < |\varphi_{s,t}|$, and $(a \oplus b)_{1,u}^{k+1} \ne 0$ for all $k$,
then `seriesSol` solves $\mathbf{D}_{s,t} y(x) = \alpha(a y(x) + b y(u x)) + \sum b_n x^n$. -/
theorem theorem4_series_solution_of_bound {s t a b u α a₀ : ℂ} {coeff : ℕ → ℂ} {M R : ℝ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖)
    (hdp : ∀ k : ℕ, stDeformedPow a b u (k + 1) ≠ 0)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hcoeff : ∀ k : ℕ, ‖coeff k‖ ≤ M * R ^ k)
    {x : ℂ} (hx : x ≠ 0) (hRx : R * ‖x‖ < 1) :
    stDeriv s t (seriesSol s t a b u α a₀ coeff) x =
      α * (a * seriesSol s t a b u α a₀ coeff x + b * seriesSol s t a b u α a₀ coeff (u * x)) +
        ∑' n : ℕ, coeff n * x ^ n := by
  have hφ_pos : 0 < ‖LucasSequence.fibConst s t‖ := norm_pos_iff.mpr hφ
  have hw_φ : R * ‖LucasSequence.fibConst s t * x‖ < ‖LucasSequence.fibConst s t‖ := by
    rw [norm_mul]
    calc R * (‖LucasSequence.fibConst s t‖ * ‖x‖)
        = (R * ‖x‖) * ‖LucasSequence.fibConst s t‖ := by ring
      _ < 1 * ‖LucasSequence.fibConst s t‖ := by gcongr
      _ = ‖LucasSequence.fibConst s t‖ := one_mul _
  have hw_φ' : R * ‖LucasSequence.fibConstConj s t * x‖ < ‖LucasSequence.fibConst s t‖ := by
    rw [show LucasSequence.fibConstConj s t =
        LucasSequence.fibRatio s t * LucasSequence.fibConst s t by
      rw [LucasSequence.fibRatio_def, div_mul_cancel₀ _ hφ], mul_assoc, norm_mul]
    calc R * (‖LucasSequence.fibRatio s t‖ * ‖LucasSequence.fibConst s t * x‖)
        = ‖LucasSequence.fibRatio s t‖ * (R * ‖LucasSequence.fibConst s t * x‖) := by ring
      _ ≤ 1 * (R * ‖LucasSequence.fibConst s t * x‖) := by gcongr
      _ < ‖LucasSequence.fibConst s t‖ := by simpa using hw_φ
  have hw_ux : R * ‖u * x‖ < ‖LucasSequence.fibConst s t‖ := by
    rw [norm_mul]
    calc R * (‖u‖ * ‖x‖) = (R * ‖x‖) * ‖u‖ := by ring
      _ ≤ 1 * ‖u‖ := by gcongr
      _ < ‖LucasSequence.fibConst s t‖ := by simpa using hu
  have hβ : Summable fun n : ℕ ↦ coeff n * x ^ n := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (mul_nonneg hR (norm_nonneg _)) hRx).mul_left M) fun n ↦ ?_
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcoeff n) (pow_nonneg (norm_nonneg _) n)
  exact theorem4_series_solution hφ hdisc hq hdp hx
    (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _)
    (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _)
    (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _)
    (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _)
    (summable_seriesSol_inhom_of_bound hφ hdisc hq hφ1 hu hdp hM hR hcoeff hw_φ)
    (summable_seriesSol_inhom_of_bound hφ hdisc hq hφ1 hu hdp hM hR hcoeff hw_φ')
    (summable_seriesSol_inhom_of_bound hφ hdisc hq hφ1 hu hdp hM hR hcoeff (lt_trans hRx hφ1))
    (summable_seriesSol_inhom_of_bound hφ hdisc hq hφ1 hu hdp hM hR hcoeff hw_ux)
    hβ

/-- Polynomial (finite-support) specialization of Theorem 4: holds for all $x \ne 0$. -/
theorem theorem4_series_solution_of_finSupport {s t a b u α a₀ : ℂ} {coeff : ℕ → ℂ} {N : ℕ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖)
    (hdp : ∀ k : ℕ, stDeformedPow a b u (k + 1) ≠ 0)
    (hsupp : ∀ k : ℕ, N ≤ k → coeff k = 0) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (seriesSol s t a b u α a₀ coeff) x =
      α * (a * seriesSol s t a b u α a₀ coeff x + b * seriesSol s t a b u α a₀ coeff (u * x)) +
        ∑' n : ℕ, coeff n * x ^ n := by
  let R : ℝ := 1 / (2 * (‖x‖ + 1))
  have hRpos : 0 < R := by positivity
  let M : ℝ := ∑ k ∈ Finset.range N, ‖coeff k‖ / R ^ k
  have hM : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hRpos.le k)
  have hcoeff : ∀ k : ℕ, ‖coeff k‖ ≤ M * R ^ k := by
    intro k
    by_cases hk : k < N
    · exact (div_le_iff₀ (pow_pos hRpos k)).mp <|
        Finset.single_le_sum (fun j _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg hRpos.le j))
          (Finset.mem_range.mpr hk)
    · rw [hsupp k (not_lt.mp hk), norm_zero]; exact mul_nonneg hM (pow_nonneg hRpos.le k)
  have hRx : R * ‖x‖ < 1 := by
    dsimp only [R]; rw [one_div_mul_eq_div, div_lt_one (by positivity)]; linarith [norm_nonneg x]
  exact theorem4_series_solution_of_bound hφ hdisc hq hφ1 hu hdp hM hRpos.le hcoeff hx hRx

/-! ### Corollaries 6 and 7 -/

/-- Power series solution for Corollary 6 ($\mathbf{D}_{s,t} y(x) = \alpha y(u x) + \beta(x)$). -/
noncomputable def cor6Sol (s t u α a₀ : ℂ) (coeff : ℕ → ℂ) (x : ℂ) : ℂ :=
  a₀ * stExp s t (α * x) u +
    ∑' n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / u ^ ((k + 1).choose 2)) * coeff k) *
      u ^ ((n + 1).choose 2) * x ^ (n + 1) / stFact s t (n + 1)

theorem cor6Sol_def (s t u α a₀ : ℂ) (coeff : ℕ → ℂ) (x : ℂ) :
    cor6Sol s t u α a₀ coeff x =
      a₀ * stExp s t (α * x) u +
        ∑' n : ℕ,
          (∑ k ∈ Finset.range (n + 1),
            (stFact s t k * α ^ (n - k) / u ^ ((k + 1).choose 2)) * coeff k) *
          u ^ ((n + 1).choose 2) * x ^ (n + 1) / stFact s t (n + 1) := by rfl

/-- Identification of `cor6Sol` with `seriesSol` at $(a, b) = (0, 1)$. -/
theorem cor6Sol_eq_seriesSol (s t u α a₀ : ℂ) (coeff : ℕ → ℂ) (x : ℂ) :
    cor6Sol s t u α a₀ coeff x = seriesSol s t 0 1 u α a₀ coeff x := by
  rw [cor6Sol_def, seriesSol_def, stPantograph_zero_left, one_mul]
  congr 1; exact tsum_congr fun n ↦ by simp_rw [stDeformedPow_zero_one]

@[simp] theorem cor6Sol_zero (s t u α a₀ : ℂ) (coeff : ℕ → ℂ) :
    cor6Sol s t u α a₀ coeff 0 = a₀ := by
  rw [cor6Sol_eq_seriesSol, seriesSol_zero]

/-- Corollary 6: power series solution of $\mathbf{D}_{s,t} y(x) = \alpha y(u x) + \beta(x)$
under summability. -/
theorem corollary6_solution {s t u α a₀ : ℂ} {coeff : ℕ → ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hu0 : u ≠ 0) {x : ℂ} (hx : x ≠ 0)
    (hexp_φ : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * (α * (LucasSequence.fibConst s t * x)) ^ n / stFact s t n)
    (hexp_φ' : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * (α * (LucasSequence.fibConstConj s t * x)) ^ n / stFact s t n)
    (hexp_x : Summable fun n : ℕ ↦ u ^ (n.choose 2) * (α * x) ^ n / stFact s t n)
    (hexp_ux : Summable fun n : ℕ ↦ u ^ (n.choose 2) * (α * (u * x)) ^ n / stFact s t n)
    (hinhom_φ : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / u ^ ((k + 1).choose 2)) * coeff k) *
      u ^ ((n + 1).choose 2) * (LucasSequence.fibConst s t * x) ^ (n + 1) / stFact s t (n + 1))
    (hinhom_φ' : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / u ^ ((k + 1).choose 2)) * coeff k) *
      u ^ ((n + 1).choose 2) * (LucasSequence.fibConstConj s t * x) ^ (n + 1) /
      stFact s t (n + 1))
    (hinhom_x : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / u ^ ((k + 1).choose 2)) * coeff k) *
      u ^ ((n + 1).choose 2) * x ^ (n + 1) / stFact s t (n + 1))
    (hinhom_ux : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * α ^ (n - k) / u ^ ((k + 1).choose 2)) * coeff k) *
      u ^ ((n + 1).choose 2) * (u * x) ^ (n + 1) / stFact s t (n + 1))
    (hβ : Summable fun n : ℕ ↦ coeff n * x ^ n) :
    stDeriv s t (cor6Sol s t u α a₀ coeff) x =
      α * cor6Sol s t u α a₀ coeff (u * x) + ∑' n : ℕ, coeff n * x ^ n := by
  have hfun : cor6Sol s t u α a₀ coeff = seriesSol s t 0 1 u α a₀ coeff :=
    funext fun r ↦ cor6Sol_eq_seriesSol s t u α a₀ coeff r
  have hdp : ∀ k : ℕ, stDeformedPow 0 1 u (k + 1) ≠ 0 := fun k ↦ by
    rw [stDeformedPow_zero_one]; exact pow_ne_zero _ hu0
  rw [hfun]
  simpa using theorem4_series_solution (a := 0) (b := 1) (u := u) (α := α) (a₀ := a₀)
    (coeff := coeff) hφ hdisc hq hdp hx
    (hexp_φ.congr fun n ↦ by rw [stDeformedPow_zero_one])
    (hexp_φ'.congr fun n ↦ by rw [stDeformedPow_zero_one])
    (hexp_x.congr fun n ↦ by rw [stDeformedPow_zero_one])
    (hexp_ux.congr fun n ↦ by rw [stDeformedPow_zero_one])
    (hinhom_φ.congr fun n ↦ by simp_rw [stDeformedPow_zero_one])
    (hinhom_φ'.congr fun n ↦ by simp_rw [stDeformedPow_zero_one])
    (hinhom_x.congr fun n ↦ by simp_rw [stDeformedPow_zero_one])
    (hinhom_ux.congr fun n ↦ by simp_rw [stDeformedPow_zero_one]) hβ

/-- Analytic form of Corollary 6 under $|b_k| \le M R^k$ and $R |x| < 1$. -/
theorem corollary6_solution_of_bound {s t u α a₀ : ℂ} {coeff : ℕ → ℂ} {M R : ℝ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖) (hu0 : u ≠ 0)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hcoeff : ∀ k : ℕ, ‖coeff k‖ ≤ M * R ^ k)
    {x : ℂ} (hx : x ≠ 0) (hRx : R * ‖x‖ < 1) :
    stDeriv s t (cor6Sol s t u α a₀ coeff) x =
      α * cor6Sol s t u α a₀ coeff (u * x) + ∑' n : ℕ, coeff n * x ^ n := by
  have hfun : cor6Sol s t u α a₀ coeff = seriesSol s t 0 1 u α a₀ coeff :=
    funext fun r ↦ cor6Sol_eq_seriesSol s t u α a₀ coeff r
  have hdp : ∀ k : ℕ, stDeformedPow 0 1 u (k + 1) ≠ 0 := fun k ↦ by
    rw [stDeformedPow_zero_one]; exact pow_ne_zero _ hu0
  rw [hfun]
  simpa using theorem4_series_solution_of_bound (α := α) (a₀ := a₀) hφ hdisc hq hφ1 hu hdp hM hR
    hcoeff hx hRx

/-- Power series solution for Corollary 7
($\mathbf{D}_{s,t} y(x) = y(x) - q y(q x) + \beta(x)$). -/
noncomputable def cor7Sol (s t a₀ : ℂ) (coeff : ℕ → ℂ) (x : ℂ) : ℂ :=
  let q := LucasSequence.fibRatio s t
  let φ := LucasSequence.fibConst s t
  a₀ * partialTheta ((1 - q) * x) φ⁻¹ +
    ∑' n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
        φ ^ (k.choose 2) / ((1 - q) ^ k * (1 - q ^ (k + 1))) * coeff k) *
      (1 - q) ^ (n + 1) * φ⁻¹ ^ ((n + 1).choose 2) * x ^ (n + 1)

theorem cor7Sol_def (s t a₀ : ℂ) (coeff : ℕ → ℂ) (x : ℂ) :
    cor7Sol s t a₀ coeff x =
      a₀ * partialTheta ((1 - LucasSequence.fibRatio s t) * x) (LucasSequence.fibConst s t)⁻¹ +
        ∑' n : ℕ,
          (∑ k ∈ Finset.range (n + 1),
            LucasSequence.fibConst s t ^ (k.choose 2) /
              ((1 - LucasSequence.fibRatio s t) ^ k *
                (1 - LucasSequence.fibRatio s t ^ (k + 1))) * coeff k) *
          (1 - LucasSequence.fibRatio s t) ^ (n + 1) *
          (LucasSequence.fibConst s t)⁻¹ ^ ((n + 1).choose 2) * x ^ (n + 1) := by rfl

/-- Identification of `cor7Sol` with `seriesSol` at $(\alpha, a, b, u) = (1, 1, -q, q)$. -/
theorem cor7Sol_eq_seriesSol {s t : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (a₀ : ℂ) (coeff : ℕ → ℂ) (x : ℂ) :
    cor7Sol s t a₀ coeff x =
      seriesSol s t 1 (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) 1 a₀ coeff x := by
  rw [cor7Sol_def, seriesSol_def, one_mul, stPantograph_one_neg_q hφ hdisc hq]
  congr 1
  exact tsum_congr fun n ↦ cor7_inhom_term_eq hφ hdisc hq coeff x n

@[simp] theorem cor7Sol_zero (s t a₀ : ℂ) (coeff : ℕ → ℂ) :
    cor7Sol s t a₀ coeff 0 = a₀ := by
  rw [cor7Sol_def, mul_zero, partialTheta_zero_left, mul_one]
  have hzero : (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        LucasSequence.fibConst s t ^ (k.choose 2) /
          ((1 - LucasSequence.fibRatio s t) ^ k *
            (1 - LucasSequence.fibRatio s t ^ (k + 1))) * coeff k) *
      (1 - LucasSequence.fibRatio s t) ^ (n + 1) *
      (LucasSequence.fibConst s t)⁻¹ ^ ((n + 1).choose 2) * (0 : ℂ) ^ (n + 1)) =
      fun _ ↦ 0 := by ext n; simp
  rw [hzero, tsum_zero, add_zero]

/-- Corollary 7: power series solution of
$\mathbf{D}_{s,t} y(x) = y(x) - q y(q x) + \beta(x)$ under summability. -/
theorem corollary7_solution {s t a₀ : ℂ} {coeff : ℕ → ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) {x : ℂ} (hx : x ≠ 0)
    (hpt_φ : Summable fun n : ℕ ↦
      (LucasSequence.fibConst s t)⁻¹ ^ (n.choose 2) *
        ((1 - LucasSequence.fibRatio s t) * (LucasSequence.fibConst s t * x)) ^ n)
    (hpt_φ' : Summable fun n : ℕ ↦
      (LucasSequence.fibConst s t)⁻¹ ^ (n.choose 2) *
        ((1 - LucasSequence.fibRatio s t) * (LucasSequence.fibConstConj s t * x)) ^ n)
    (hpt_x : Summable fun n : ℕ ↦
      (LucasSequence.fibConst s t)⁻¹ ^ (n.choose 2) *
        ((1 - LucasSequence.fibRatio s t) * x) ^ n)
    (hpt_qx : Summable fun n : ℕ ↦
      (LucasSequence.fibConst s t)⁻¹ ^ (n.choose 2) *
        ((1 - LucasSequence.fibRatio s t) * (LucasSequence.fibRatio s t * x)) ^ n)
    (hinhom_φ : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        LucasSequence.fibConst s t ^ (k.choose 2) /
          ((1 - LucasSequence.fibRatio s t) ^ k *
            (1 - LucasSequence.fibRatio s t ^ (k + 1))) * coeff k) *
      (1 - LucasSequence.fibRatio s t) ^ (n + 1) *
      (LucasSequence.fibConst s t)⁻¹ ^ ((n + 1).choose 2) *
      (LucasSequence.fibConst s t * x) ^ (n + 1))
    (hinhom_φ' : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        LucasSequence.fibConst s t ^ (k.choose 2) /
          ((1 - LucasSequence.fibRatio s t) ^ k *
            (1 - LucasSequence.fibRatio s t ^ (k + 1))) * coeff k) *
      (1 - LucasSequence.fibRatio s t) ^ (n + 1) *
      (LucasSequence.fibConst s t)⁻¹ ^ ((n + 1).choose 2) *
      (LucasSequence.fibConstConj s t * x) ^ (n + 1))
    (hinhom_x : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        LucasSequence.fibConst s t ^ (k.choose 2) /
          ((1 - LucasSequence.fibRatio s t) ^ k *
            (1 - LucasSequence.fibRatio s t ^ (k + 1))) * coeff k) *
      (1 - LucasSequence.fibRatio s t) ^ (n + 1) *
      (LucasSequence.fibConst s t)⁻¹ ^ ((n + 1).choose 2) * x ^ (n + 1))
    (hinhom_qx : Summable fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1),
        LucasSequence.fibConst s t ^ (k.choose 2) /
          ((1 - LucasSequence.fibRatio s t) ^ k *
            (1 - LucasSequence.fibRatio s t ^ (k + 1))) * coeff k) *
      (1 - LucasSequence.fibRatio s t) ^ (n + 1) *
      (LucasSequence.fibConst s t)⁻¹ ^ ((n + 1).choose 2) *
      (LucasSequence.fibRatio s t * x) ^ (n + 1))
    (hβ : Summable fun n : ℕ ↦ coeff n * x ^ n) :
    stDeriv s t (cor7Sol s t a₀ coeff) x =
      cor7Sol s t a₀ coeff x -
        LucasSequence.fibRatio s t * cor7Sol s t a₀ coeff (LucasSequence.fibRatio s t * x) +
        ∑' n : ℕ, coeff n * x ^ n := by
  have hdp : ∀ k : ℕ,
      stDeformedPow 1 (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) (k + 1) ≠ 0 :=
    fun k ↦ by
      rw [stDeformedPow_eq_qAddPow, QCalculus.qAddPow_one_neg_eq_qPochhammer]
      exact QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k + 1)
  have hfun : cor7Sol s t a₀ coeff =
      seriesSol s t 1 (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) 1 a₀ coeff :=
    funext fun r ↦ cor7Sol_eq_seriesSol hφ hdisc hq a₀ coeff r
  rw [hfun, theorem4_series_solution hφ hdisc hq hdp hx
    (hpt_φ.congr (cor7_pan_term_eq hφ hdisc hq _))
    (hpt_φ'.congr (cor7_pan_term_eq hφ hdisc hq _))
    (hpt_x.congr (cor7_pan_term_eq hφ hdisc hq _))
    (hpt_qx.congr (cor7_pan_term_eq hφ hdisc hq _))
    (hinhom_φ.congr (cor7_inhom_term_eq hφ hdisc hq coeff _))
    (hinhom_φ'.congr (cor7_inhom_term_eq hφ hdisc hq coeff _))
    (hinhom_x.congr (cor7_inhom_term_eq hφ hdisc hq coeff _))
    (hinhom_qx.congr (cor7_inhom_term_eq hφ hdisc hq coeff _)) hβ]
  ring

/-- Analytic form of Corollary 7 under $|b_k| \le M R^k$ and $R |x| < 1$. -/
theorem corollary7_solution_of_bound {s t a₀ : ℂ} {coeff : ℕ → ℂ} {M R : ℝ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hcoeff : ∀ k : ℕ, ‖coeff k‖ ≤ M * R ^ k)
    {x : ℂ} (hx : x ≠ 0) (hRx : R * ‖x‖ < 1) :
    stDeriv s t (cor7Sol s t a₀ coeff) x =
      cor7Sol s t a₀ coeff x -
        LucasSequence.fibRatio s t * cor7Sol s t a₀ coeff (LucasSequence.fibRatio s t * x) +
        ∑' n : ℕ, coeff n * x ^ n := by
  have hdp : ∀ k : ℕ,
      stDeformedPow 1 (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) (k + 1) ≠ 0 :=
    fun k ↦ by
      rw [stDeformedPow_eq_qAddPow, QCalculus.qAddPow_one_neg_eq_qPochhammer]
      exact QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k + 1)
  have hfun : cor7Sol s t a₀ coeff =
      seriesSol s t 1 (-LucasSequence.fibRatio s t) (LucasSequence.fibRatio s t) 1 a₀ coeff :=
    funext fun r ↦ cor7Sol_eq_seriesSol hφ hdisc hq a₀ coeff r
  rw [hfun, theorem4_series_solution_of_bound (α := 1) (a₀ := a₀) hφ hdisc hq hφ1
    (lt_trans hq hφ1) hdp hM hR hcoeff hx hRx]
  ring

/-! ### Examples 7 and 8 (including counterexample and repair for Example 7) -/

/-- The literal formula stated in Example 7 (missing the linear term
$-\frac{\varepsilon}{\alpha (a + b u)} x$). -/
noncomputable def example7LiteralSol (s t a b u α a₀ δ ε : ℂ) (x : ℂ) : ℂ :=
  (a₀ + δ / (α * stDeformedPow a b u 1) + ε / (α ^ 2 * stDeformedPow a b u 2)) *
      stPantograph s t a b (α * x) u -
    δ / (α * stDeformedPow a b u 1) -
    ε / (α ^ 2 * stDeformedPow a b u 2)

theorem example7LiteralSol_def (s t a b u α a₀ δ ε : ℂ) (x : ℂ) :
    example7LiteralSol s t a b u α a₀ δ ε x =
      (a₀ + δ / (α * stDeformedPow a b u 1) + ε / (α ^ 2 * stDeformedPow a b u 2)) *
          stPantograph s t a b (α * x) u -
        δ / (α * stDeformedPow a b u 1) -
        ε / (α ^ 2 * stDeformedPow a b u 2) := by rfl

/-- Counterexample showing the literal formula of Example 7 fails the affine difference equation
$\mathbf{D}_{s,t} y(x) = \alpha (a y(x) + b y(u x)) + \delta + \varepsilon x$ at
$(s, t, a, b, u, \alpha, a_0, \delta, \varepsilon, x) = (3, -2, 1, 0, 1/2, 1, 0, 0, 1, 2)$. -/
theorem example7_literal_counterexample :
    stDeriv 3 (-2) (example7LiteralSol 3 (-2) 1 0 (1 / 2) 1 0 0 1) 2 ≠
      1 * (1 * example7LiteralSol 3 (-2) 1 0 (1 / 2) 1 0 0 1 2 +
        0 * example7LiteralSol 3 (-2) 1 0 (1 / 2) 1 0 0 1 (1 / 2 * 2)) + 0 + 1 * 2 := by
  obtain ⟨hφ, hdisc, hq, hφ1, hu⟩ := three_neg_two_params
  have hdp2 : stDeformedPow 1 0 (1 / 2) 2 = 1 := by
    rw [stDeformedPow_succ, stDeformedPow_one]; norm_num
  have hfun : example7LiteralSol 3 (-2) 1 0 (1 / 2) 1 0 0 1 =
      fun r ↦ stPantograph 3 (-2) 1 0 (1 * r) (1 / 2) - 1 := by
    ext r; rw [example7LiteralSol_def, stDeformedPow_one, hdp2]; norm_num
  rw [hfun, stDeriv_sub hφ _ _ (by norm_num : (2 : ℂ) ≠ 0), stDeriv_const, sub_zero,
    stDeriv_stPantograph_mul_left hφ hdisc hq hφ1 hu 1 (by norm_num : (2 : ℂ) ≠ 0)]
  intro heq
  exact zero_ne_one (show (0 : ℂ) = 1 by linear_combination heq)

/-- Repaired solution for Example 7, restoring the missing linear term
$-\frac{\varepsilon}{\alpha (a + b u)} x$. -/
noncomputable def example7RepairedSol (s t a b u α a₀ δ ε : ℂ) (x : ℂ) : ℂ :=
  (a₀ + δ / (α * stDeformedPow a b u 1) + ε / (α ^ 2 * stDeformedPow a b u 2)) *
      stPantograph s t a b (α * x) u -
    δ / (α * stDeformedPow a b u 1) -
    ε / (α ^ 2 * stDeformedPow a b u 2) -
    ε / (α * (a + b * u)) * x

theorem example7RepairedSol_def (s t a b u α a₀ δ ε : ℂ) (x : ℂ) :
    example7RepairedSol s t a b u α a₀ δ ε x =
      (a₀ + δ / (α * stDeformedPow a b u 1) + ε / (α ^ 2 * stDeformedPow a b u 2)) *
          stPantograph s t a b (α * x) u -
        δ / (α * stDeformedPow a b u 1) -
        ε / (α ^ 2 * stDeformedPow a b u 2) -
        ε / (α * (a + b * u)) * x := by rfl

@[simp] theorem example7RepairedSol_zero (s t a b u α a₀ δ ε : ℂ) :
    example7RepairedSol s t a b u α a₀ δ ε 0 = a₀ := by
  rw [example7RepairedSol_def, mul_zero, stPantograph_zero_arg]; ring

/-- Repaired Example 7: `example7RepairedSol` satisfies $y(0) = a_0$ and
$\mathbf{D}_{s,t} y(x) = \alpha (a y(x) + b y(u x)) + \delta + \varepsilon x$ for $x \ne 0$. -/
theorem example7_repaired {s t a b u α a₀ δ ε : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖) (hα : α ≠ 0) (h1 : a + b ≠ 0)
    (h2 : a + b * u ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (example7RepairedSol s t a b u α a₀ δ ε) x =
      α * (a * example7RepairedSol s t a b u α a₀ δ ε x +
        b * example7RepairedSol s t a b u α a₀ δ ε (u * x)) + δ + ε * x := by
  let C : ℂ := a₀ + δ / (α * stDeformedPow a b u 1) + ε / (α ^ 2 * stDeformedPow a b u 2)
  let K : ℂ := δ / (α * stDeformedPow a b u 1) + ε / (α ^ 2 * stDeformedPow a b u 2)
  let L : ℂ := ε / (α * (a + b * u))
  have hfun : example7RepairedSol s t a b u α a₀ δ ε =
      fun r ↦ (C * stPantograph s t a b (α * r) u - K) - L * id r := by
    ext r; rw [example7RepairedSol_def]; dsimp only [C, K, L, id]; ring
  rw [hfun, stDeriv_sub hφ _ _ hx, stDeriv_sub hφ _ _ hx, stDeriv_const_mul hφ C _ hx,
    stDeriv_stPantograph_mul_left hφ hdisc hq hφ1 hu α hx, stDeriv_const, sub_zero,
    stDeriv_const_mul hφ L id hx, stDeriv_id hφ hdisc x, mul_one]
  have hdp2 : stDeformedPow a b u 2 = (a + b) * (a + b * u) := by
    rw [stDeformedPow_succ, stDeformedPow_one, pow_one]
  dsimp only [K, L, id]
  rw [show α * (u * x) = u * (α * x) by ring, stDeformedPow_one, hdp2]
  field_simp [hα, h1, h2]
  ring

/-- Solution formula for Example 8 ($\mathbf{D}_{s,t} y(x) = \alpha (a y(x) + b y(u x)) + x^m$). -/
noncomputable def example8Sol (s t a b u α a₀ : ℂ) (m : ℕ) (x : ℂ) : ℂ :=
  a₀ * stPantograph s t a b (α * x) u +
    (stFact s t m / (α ^ (m + 1) * stDeformedPow a b u (m + 1))) *
      (stPantograph s t a b (α * x) u -
        ∑ n ∈ Finset.range (m + 1), stDeformedPow a b u n / stFact s t n * (α * x) ^ n)

theorem example8Sol_def (s t a b u α a₀ : ℂ) (m : ℕ) (x : ℂ) :
    example8Sol s t a b u α a₀ m x =
      a₀ * stPantograph s t a b (α * x) u +
        (stFact s t m / (α ^ (m + 1) * stDeformedPow a b u (m + 1))) *
          (stPantograph s t a b (α * x) u -
            ∑ n ∈ Finset.range (m + 1), stDeformedPow a b u n / stFact s t n * (α * x) ^ n) := by
  rfl

@[simp] theorem example8Sol_zero (s t a b u α a₀ : ℂ) (m : ℕ) :
    example8Sol s t a b u α a₀ m 0 = a₀ := by
  rw [example8Sol_def, mul_zero, stPantograph_zero_arg, mul_one]
  have hsum :
      ∑ n ∈ Finset.range (m + 1), stDeformedPow a b u n / stFact s t n * (0 : ℂ) ^ n = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro n _ hn; simp [zero_pow hn]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
  rw [hsum, sub_self, mul_zero, add_zero]

/-- Example 8: `example8Sol` solves
$\mathbf{D}_{s,t} y(x) = \alpha (a y(x) + b y(u x)) + x^m$ with $y(0) = a_0$ for all $x \ne 0$. -/
theorem example8_solution {s t a b u α a₀ : ℂ} (m : ℕ)
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖) (hα : α ≠ 0)
    (hdp : stDeformedPow a b u (m + 1) ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (example8Sol s t a b u α a₀ m) x =
      α * (a * example8Sol s t a b u α a₀ m x + b * example8Sol s t a b u α a₀ m (u * x)) +
        x ^ m := by
  let K : ℂ := stFact s t m / (α ^ (m + 1) * stDeformedPow a b u (m + 1))
  let P : ℂ → ℂ := fun r ↦
    ∑ n ∈ Finset.range (m + 1), stDeformedPow a b u n / stFact s t n * (α * r) ^ n
  have hfun : example8Sol s t a b u α a₀ m =
      fun r ↦ a₀ * stPantograph s t a b (α * r) u + K * (stPantograph s t a b (α * r) u - P r) :=
    funext fun r ↦ example8Sol_def s t a b u α a₀ m r
  have hderivP :
      stDeriv s t P x =
        ∑ k ∈ Finset.range m,
          α * (a + b * u ^ k) * (stDeformedPow a b u k / stFact s t k) * (α * x) ^ k := by
    have hP_eq : P = fun r ↦ ∑ n ∈ Finset.range (m + 1),
        (stDeformedPow a b u n / stFact s t n * α ^ n) * r ^ n := by
      ext r; exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow]; ring
    rw [hP_eq, stDeriv_fun_sum _ hφ _ hx, Finset.sum_range_succ']
    have h0 : stDeriv s t (fun r ↦ (stDeformedPow a b u 0 / stFact s t 0 * α ^ 0) * r ^ 0) x =
        0 := by simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [stDeriv_const_mul hφ _ _ hx, stDeriv_pow hφ hdisc (k + 1) x, Nat.add_sub_cancel,
      stDeformedPow_succ, stFact_succ, mul_pow, pow_succ]
    field_simp [stNum_succ_ne_zero hφ hdisc hq k, stFact_ne_zero hφ hdisc hq k]
  have hlinP :
      α * (a * P x + b * P (u * x)) =
        ∑ k ∈ Finset.range (m + 1),
          α * (a + b * u ^ k) * (stDeformedPow a b u k / stFact s t k) * (α * x) ^ k := by
    dsimp only [P]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (α * (u * x)) ^ k = u ^ k * (α * x) ^ k by rw [← mul_pow]; congr 1; ring]
    ring
  have hdiffP :
      stDeriv s t P x - α * (a * P x + b * P (u * x)) =
        -(α ^ (m + 1) * stDeformedPow a b u (m + 1) / stFact s t m) * x ^ m := by
    rw [hderivP, hlinP, Finset.sum_range_succ, sub_add_eq_sub_sub, sub_self, zero_sub,
      stDeformedPow_succ, pow_succ, mul_pow]
    ring
  have hKmul : K * (α ^ (m + 1) * stDeformedPow a b u (m + 1) / stFact s t m) = 1 := by
    dsimp only [K]
    field_simp [stFact_ne_zero hφ hdisc hq m, pow_ne_zero (m + 1) hα, hdp]
  rw [hfun, stDeriv_add hφ _ _ hx, stDeriv_const_mul hφ a₀ _ hx, stDeriv_const_mul hφ K _ hx,
    stDeriv_sub hφ _ _ hx, stDeriv_stPantograph_mul_left hφ hdisc hq hφ1 hu α hx]
  dsimp only
  rw [show α * (u * x) = u * (α * x) by ring]
  linear_combination -K * hdiffP + x ^ m * hKmul

/-! ### Theorem 5 and Corollaries 8 and 9 -/

/-- Closed-form solution for Theorem 5:
$y(x) = c \mathrm{E}_{s,t}(a,b;\varphi'_{s,t} x, u) +
\beta x (a \mathrm{E}_{s,t}(a,b; x, u) + b \mathrm{E}_{s,t}(a,b; u x, u))$. -/
noncomputable def thm5Sol (s t a b u c β : ℂ) (x : ℂ) : ℂ :=
  c * stPantograph s t a b (LucasSequence.fibConstConj s t * x) u +
    β * x * (a * stPantograph s t a b x u + b * stPantograph s t a b (u * x) u)

theorem thm5Sol_def (s t a b u c β : ℂ) (x : ℂ) :
    thm5Sol s t a b u c β x =
      c * stPantograph s t a b (LucasSequence.fibConstConj s t * x) u +
        β * x * (a * stPantograph s t a b x u + b * stPantograph s t a b (u * x) u) := by rfl

@[simp] theorem thm5Sol_zero (s t a b u c β : ℂ) :
    thm5Sol s t a b u c β 0 = c := by
  rw [thm5Sol_def, mul_zero, stPantograph_zero_arg, mul_one, mul_zero, zero_mul, add_zero]

/-- Power series expansion of the resonant forcing term in Theorem 5:
$\beta (a \mathrm{E}_{s,t}(a,b;\varphi_{s,t} x, u) + b \mathrm{E}_{s,t}(a,b;\varphi_{s,t} u x, u))
= \sum_{k=0}^\infty \beta \frac{(a \oplus b)_{1,u}^{k+1}}{\{k\}_{s,t}!} \varphi_{s,t}^k x^k$. -/
theorem theorem5_forcing_series {s t a b u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hφ1 : 1 < ‖LucasSequence.fibConst s t‖) (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖)
    (β x : ℂ) :
    β * (a * stPantograph s t a b (LucasSequence.fibConst s t * x) u +
          b * stPantograph s t a b (LucasSequence.fibConst s t * (u * x)) u) =
      ∑' k : ℕ,
        (β * (stDeformedPow a b u (k + 1) / stFact s t k) * LucasSequence.fibConst s t ^ k) *
          x ^ k := by
  have h1 := (summable_stPantograph_term hφ hdisc hq hφ1 hu a b
    (LucasSequence.fibConst s t * x)).mul_left a
  have h2 := (summable_stPantograph_term hφ hdisc hq hφ1 hu a b
    (LucasSequence.fibConst s t * (u * x))).mul_left b
  rw [stPantograph_def, stPantograph_def, ← tsum_mul_left, ← tsum_mul_left, ← h1.tsum_add h2,
    ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [stDeformedPow_succ, mul_pow, mul_pow, mul_pow]
  ring

/-- Series-coefficient derivation of Theorem 5 via the geometric sum identity
`sum_fibConst_pow_mul_fibConstConj_pow`. -/
theorem theorem5_series_eq {s t a b u : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hφ1 : 1 < ‖LucasSequence.fibConst s t‖) (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖)
    (hdp : ∀ k : ℕ, stDeformedPow a b u (k + 1) ≠ 0) (c β x : ℂ) :
    seriesSol s t a b u (LucasSequence.fibConstConj s t) c
        (fun k ↦ β * (stDeformedPow a b u (k + 1) / stFact s t k) *
          LucasSequence.fibConst s t ^ k) x =
      thm5Sol s t a b u c β x := by
  rw [seriesSol_def, thm5Sol_def]
  congr 1
  have hterm : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
        (stFact s t k * LucasSequence.fibConstConj s t ^ (n - k) /
          stDeformedPow a b u (k + 1)) *
        (β * (stDeformedPow a b u (k + 1) / stFact s t k) * LucasSequence.fibConst s t ^ k)) *
      stDeformedPow a b u (n + 1) * x ^ (n + 1) / stFact s t (n + 1) =
      β * x * (a * (stDeformedPow a b u n * x ^ n / stFact s t n) +
        b * (stDeformedPow a b u n * (u * x) ^ n / stFact s t n)) := by
    intro n
    have hinner :
        ∑ k ∈ Finset.range (n + 1),
            (stFact s t k * LucasSequence.fibConstConj s t ^ (n - k) /
              stDeformedPow a b u (k + 1)) *
            (β * (stDeformedPow a b u (k + 1) / stFact s t k) * LucasSequence.fibConst s t ^ k) =
          β * stNum s t (n + 1) := by
      have hcongr :
          ∑ k ∈ Finset.range (n + 1),
              (stFact s t k * LucasSequence.fibConstConj s t ^ (n - k) /
                stDeformedPow a b u (k + 1)) *
              (β * (stDeformedPow a b u (k + 1) / stFact s t k) *
                LucasSequence.fibConst s t ^ k) =
            ∑ k ∈ Finset.range (n + 1),
              β * (LucasSequence.fibConst s t ^ k *
                LucasSequence.fibConstConj s t ^ (n + 1 - 1 - k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.add_sub_cancel]
        field_simp [stFact_ne_zero hφ hdisc hq k, hdp k]
      rw [hcongr, ← Finset.mul_sum, sum_fibConst_pow_mul_fibConstConj_pow hdisc (n + 1)]
    rw [hinner, stFact_succ, stDeformedPow_succ, pow_succ, mul_pow]
    field_simp [stNum_succ_ne_zero hφ hdisc hq n, stFact_ne_zero hφ hdisc hq n]
  simp_rw [hterm]
  have h1 := (summable_stPantograph_term hφ hdisc hq hφ1 hu a b x).mul_left a
  have h2 := (summable_stPantograph_term hφ hdisc hq hφ1 hu a b (u * x)).mul_left b
  rw [tsum_mul_left, h1.tsum_add h2, tsum_mul_left, tsum_mul_left, stPantograph_def,
    stPantograph_def]

/-- Theorem 5: `thm5Sol` satisfies $y(0) = c$ and
$\mathbf{D}_{s,t} y(x) = \varphi'_{s,t} (a y(x) + b y(u x)) +
\beta (a \mathrm{E}_{s,t}(a,b;\varphi_{s,t} x, u) + b \mathrm{E}_{s,t}(a,b;\varphi_{s,t} u x, u))$
for all $x \ne 0$. -/
theorem theorem5_solution {s t a b u c β : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hφ1 : 1 < ‖LucasSequence.fibConst s t‖) (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖)
    {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (thm5Sol s t a b u c β) x =
      LucasSequence.fibConstConj s t *
          (a * thm5Sol s t a b u c β x + b * thm5Sol s t a b u c β (u * x)) +
        β * (a * stPantograph s t a b (LucasSequence.fibConst s t * x) u +
          b * stPantograph s t a b (LucasSequence.fibConst s t * (u * x)) u) := by
  let φ := LucasSequence.fibConst s t
  let φ' := LucasSequence.fibConstConj s t
  let g : ℂ → ℂ := fun r ↦ a * stPantograph s t a b r u + b * stPantograph s t a b (u * r) u
  have hdg : stDeriv s t g x = a * g x + b * u * g (u * x) := by
    dsimp only [g]
    rw [stDeriv_add hφ _ _ hx, stDeriv_const_mul hφ a _ hx, stDeriv_const_mul hφ b _ hx,
      stDeriv_stPantograph hφ hdisc hq hx
        (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _)
        (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _)
        (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _)
        (summable_stPantograph_term hφ hdisc hq hφ1 hu a b _),
      stDeriv_stPantograph_mul_left hφ hdisc hq hφ1 hu u hx]
    ring
  have hfun : thm5Sol s t a b u c β =
      fun r ↦ c * stPantograph s t a b (φ' * r) u + β * (id r * g r) := by
    ext r; rw [thm5Sol_def]; dsimp only [φ', g, id]; ring
  rw [hfun, stDeriv_add hφ _ _ hx, stDeriv_const_mul hφ c _ hx,
    stDeriv_stPantograph_mul_left hφ hdisc hq hφ1 hu φ' hx,
    stDeriv_const_mul hφ β _ hx, stDeriv_mul' hφ id g hx, stDeriv_id hφ hdisc x, one_mul, hdg]
  dsimp only [φ, φ', g, id]
  rw [show LucasSequence.fibConstConj s t * (u * x) = u * (LucasSequence.fibConstConj s t * x) by
      ring,
    show u * (LucasSequence.fibConst s t * x) = LucasSequence.fibConst s t * (u * x) by ring]
  ring

/-- Solution formula for Corollary 8:
$y(x) = c \exp_{s,t}(\varphi'_{s,t} x, u) + \beta x \exp_{s,t}(u x, u)$. -/
noncomputable def cor8Sol (s t u c β : ℂ) (x : ℂ) : ℂ :=
  c * stExp s t (LucasSequence.fibConstConj s t * x) u + β * x * stExp s t (u * x) u

theorem cor8Sol_def (s t u c β : ℂ) (x : ℂ) :
    cor8Sol s t u c β x =
      c * stExp s t (LucasSequence.fibConstConj s t * x) u + β * x * stExp s t (u * x) u := by rfl

@[simp] theorem cor8Sol_zero (s t u c β : ℂ) :
    cor8Sol s t u c β 0 = c := by
  rw [cor8Sol_def, mul_zero, stExp_zero_arg, mul_one, mul_zero, zero_mul, add_zero]

/-- Corollary 8: specialization of Theorem 5 to $(a, b) = (0, 1)$. -/
theorem corollary8_solution {s t u c β : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hφ1 : 1 < ‖LucasSequence.fibConst s t‖) (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖)
    {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (cor8Sol s t u c β) x =
      LucasSequence.fibConstConj s t * cor8Sol s t u c β (u * x) +
        β * stExp s t (LucasSequence.fibConst s t * (u * x)) u := by
  have hfun : cor8Sol s t u c β = thm5Sol s t 0 1 u c β := by
    ext r
    simp only [cor8Sol_def, thm5Sol_def, stPantograph_zero_left, zero_mul, zero_add, one_mul]
  rw [hfun]
  have h := theorem5_solution (a := 0) (b := 1) (u := u) (c := c) (β := β)
    hφ hdisc hq hφ1 hu hx
  simp only [stPantograph_zero_left, zero_mul, zero_add, one_mul] at h
  exact h

/-- Solution formula for Corollary 9 in terms of Ramanujan's partial theta function. -/
noncomputable def cor9Sol (s t c β : ℂ) (x : ℂ) : ℂ :=
  let q := LucasSequence.fibRatio s t
  let φ := LucasSequence.fibConst s t
  let φ' := LucasSequence.fibConstConj s t
  c * partialTheta ((1 - q) * (φ' * x)) φ⁻¹ +
    β * x * (partialTheta ((1 - q) * x) φ⁻¹ - q * partialTheta ((1 - q) * (q * x)) φ⁻¹)

theorem cor9Sol_def (s t c β : ℂ) (x : ℂ) :
    cor9Sol s t c β x =
      c * partialTheta ((1 - LucasSequence.fibRatio s t) * (LucasSequence.fibConstConj s t * x))
          (LucasSequence.fibConst s t)⁻¹ +
        β * x *
          (partialTheta ((1 - LucasSequence.fibRatio s t) * x) (LucasSequence.fibConst s t)⁻¹ -
            LucasSequence.fibRatio s t *
              partialTheta ((1 - LucasSequence.fibRatio s t) * (LucasSequence.fibRatio s t * x))
                (LucasSequence.fibConst s t)⁻¹) := by rfl

@[simp] theorem cor9Sol_zero (s t c β : ℂ) :
    cor9Sol s t c β 0 = c := by
  rw [cor9Sol_def, mul_zero, mul_zero, partialTheta_zero_left, mul_one, mul_zero, zero_mul,
    add_zero]

/-- Corollary 9: specialization of Theorem 5 to $(a, b, u) = (1, -q, q)$. -/
theorem corollary9_solution {s t c β : ℂ} (hφ : LucasSequence.fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖LucasSequence.fibRatio s t‖ < 1)
    (hφ1 : 1 < ‖LucasSequence.fibConst s t‖) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (cor9Sol s t c β) x =
      LucasSequence.fibConstConj s t *
          (cor9Sol s t c β x -
            LucasSequence.fibRatio s t * cor9Sol s t c β (LucasSequence.fibRatio s t * x)) +
        β *
          (partialTheta ((1 - LucasSequence.fibRatio s t) * (LucasSequence.fibConst s t * x))
              (LucasSequence.fibConst s t)⁻¹ -
            LucasSequence.fibRatio s t *
              partialTheta ((1 - LucasSequence.fibRatio s t) *
                  (LucasSequence.fibConst s t * (LucasSequence.fibRatio s t * x)))
                (LucasSequence.fibConst s t)⁻¹) := by
  let q := LucasSequence.fibRatio s t
  have hfun : cor9Sol s t c β = thm5Sol s t 1 (-q) q c β := by
    ext r
    rw [cor9Sol_def, thm5Sol_def, stPantograph_one_neg_q hφ hdisc hq,
      stPantograph_one_neg_q hφ hdisc hq, stPantograph_one_neg_q hφ hdisc hq]
    ring
  rw [hfun]
  have h := theorem5_solution (a := 1) (b := -q) (u := q) (c := c) (β := β)
    hφ hdisc hq hφ1 (lt_trans hq hφ1) hx
  rw [stPantograph_one_neg_q hφ hdisc hq, stPantograph_one_neg_q hφ hdisc hq] at h
  rw [h]
  ring

/-! ### Section 4.3: Operator method (Theorem 6) -/

/-- Fundamental operator identity for the $(s,t)$-pantograph function:
$(\mathbf{D}_{s,t} - a \beta \cdot 1 - \gamma T_u) \mathrm{E}_{s,t}(a,b;\beta x, u) =
(b \beta - \gamma) \mathrm{E}_{s,t}(a,b; u \beta x, u)$. -/
theorem operator_identity_pantograph {s t a b u β γ : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (fun r ↦ stPantograph s t a b (β * r) u) x -
        a * β * stPantograph s t a b (β * x) u -
        γ * scaleOp u (fun r ↦ stPantograph s t a b (β * r) u) x =
      (b * β - γ) * stPantograph s t a b (u * (β * x)) u := by
  rw [stDeriv_stPantograph_mul_left hφ hdisc hq hφ1 hu β hx, scaleOp_apply,
    show β * (u * x) = u * (β * x) by ring]
  ring

/-- General solution formula in Theorem 6:
$y(x) = c \mathrm{E}_{s,t}(a \beta, \gamma; x, u) +
\frac{u \delta}{b \alpha - u \gamma} \mathrm{E}_{s,t}(a, b; \alpha x / u, u)$. -/
noncomputable def thm6Sol (s t a b u α β γ δ c : ℂ) (x : ℂ) : ℂ :=
  c * stPantograph s t (a * β) γ x u +
    (u * δ / (b * α - u * γ)) * stPantograph s t a b (α * x / u) u

theorem thm6Sol_def (s t a b u α β γ δ c : ℂ) (x : ℂ) :
    thm6Sol s t a b u α β γ δ c x =
      c * stPantograph s t (a * β) γ x u +
        (u * δ / (b * α - u * γ)) * stPantograph s t a b (α * x / u) u := by rfl

/-- Counterexample showing the literal statement of Theorem 6 fails when
$a (\alpha - u \beta) \ne 0$: for
$(s, t, a, b, u, \alpha, \beta, \gamma, \delta, c, x) = (3, -2, 1, 1, 1/2, 1, 0, 0, 1, 0, 1)$,
the formula gives a residual equal to $\mathrm{E}_{3,-2}(1, 1; 2, 1/2) \ne 0$. -/
theorem theorem6_literal_counterexample :
    stDeriv 3 (-2) (thm6Sol 3 (-2) 1 1 (1 / 2) 1 0 0 1 0) 1 ≠
      1 * 0 * thm6Sol 3 (-2) 1 1 (1 / 2) 1 0 0 1 0 1 +
        0 * scaleOp (1 / 2) (thm6Sol 3 (-2) 1 1 (1 / 2) 1 0 0 1 0) 1 +
        1 * stPantograph 3 (-2) 1 1 (1 * 1) (1 / 2) := by
  obtain ⟨hφ, hdisc, hq, hφ1, hu⟩ := three_neg_two_params
  have hfun : thm6Sol 3 (-2) 1 1 (1 / 2) 1 0 0 1 0 =
      fun r ↦ (1 / 2 : ℂ) * stPantograph 3 (-2) 1 1 (2 * r) (1 / 2) := by
    ext r
    rw [thm6Sol_def, zero_mul, zero_add,
      show (1 / 2 : ℂ) * 1 / (1 * 1 - (1 / 2 : ℂ) * 0) = 1 / 2 by norm_num,
      show 1 * r / (1 / 2 : ℂ) = 2 * r by ring]
  rw [hfun, stDeriv_const_mul hφ (1 / 2 : ℂ) _ (one_ne_zero : (1 : ℂ) ≠ 0),
    stDeriv_stPantograph_mul_left hφ hdisc hq hφ1 hu 2 (one_ne_zero : (1 : ℂ) ≠ 0)]
  intro heq
  rw [show (1 / 2 : ℂ) * (2 * 1) = 1 by norm_num, show (2 : ℂ) * 1 = 2 by norm_num,
    show (1 : ℂ) * 1 = 1 by norm_num] at heq
  exact stPantograph_three_neg_two_one_one_two_half_ne_zero (by linear_combination heq)

/-- Repaired Theorem 6 under the sharp compatibility condition $a (\alpha - u \beta) = 0$:
`thm6Sol` solves
$\mathbf{D}_{s,t} y(x) = a \beta y(x) + \gamma T_u y(x) + \delta \mathrm{E}_{s,t}(a,b;\alpha x, u)$
for all $x \ne 0$. -/
theorem theorem6_solution_general {s t a b u α β γ δ c : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖) (hu0 : u ≠ 0)
    (hden : b * α - u * γ ≠ 0) (hcond : a * (α - u * β) = 0) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (thm6Sol s t a b u α β γ δ c) x =
      a * β * thm6Sol s t a b u α β γ δ c x +
        γ * scaleOp u (thm6Sol s t a b u α β γ δ c) x +
        δ * stPantograph s t a b (α * x) u := by
  let K : ℂ := u * δ / (b * α - u * γ)
  have hfun : thm6Sol s t a b u α β γ δ c =
      fun r ↦ c * stPantograph s t (a * β) γ r u + K * stPantograph s t a b ((α / u) * r) u := by
    ext r; rw [thm6Sol_def, show α * r / u = α / u * r by ring]
  have hhom : stDeriv s t (fun r ↦ stPantograph s t (a * β) γ r u) x =
      a * β * stPantograph s t (a * β) γ x u + γ * stPantograph s t (a * β) γ (u * x) u :=
    stDeriv_stPantograph hφ hdisc hq hx
      (summable_stPantograph_term hφ hdisc hq hφ1 hu (a * β) γ _)
      (summable_stPantograph_term hφ hdisc hq hφ1 hu (a * β) γ _)
      (summable_stPantograph_term hφ hdisc hq hφ1 hu (a * β) γ _)
      (summable_stPantograph_term hφ hdisc hq hφ1 hu (a * β) γ _)
  have hop := operator_identity_pantograph (a := a) (b := b) (u := u) (β := α / u) (γ := γ)
    hφ hdisc hq hφ1 hu hx
  rw [scaleOp_apply, show (α / u) * (u * x) = α * x by field_simp [hu0],
    show u * ((α / u) * x) = α * x by field_simp [hu0]] at hop
  have haβ : a * (α / u) = a * β := by
    have h1 : a * α = a * u * β := by linear_combination hcond
    calc a * (α / u) = (a * α) / u := by ring
      _ = (a * u * β) / u := by rw [h1]
      _ = a * β := by field_simp [hu0]
  have hK : K * (b * (α / u) - γ) = δ := by dsimp only [K]; field_simp [hu0, hden]
  rw [hfun, stDeriv_add hφ _ _ hx, stDeriv_const_mul hφ c _ hx, stDeriv_const_mul hφ K _ hx,
    hhom, scaleOp_apply]
  dsimp only
  rw [show (α / u) * (u * x) = α * x by field_simp [hu0]]
  linear_combination K * hop + K * stPantograph s t a b (α / u * x) u * haβ +
    stPantograph s t a b (α * x) u * hK

/-- Repaired Theorem 6 under the specialization $\beta = \alpha / u$ used in the proof. -/
theorem theorem6_solution {s t a b u α β γ δ c : ℂ}
    (hφ : LucasSequence.fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖LucasSequence.fibRatio s t‖ < 1) (hφ1 : 1 < ‖LucasSequence.fibConst s t‖)
    (hu : ‖u‖ < ‖LucasSequence.fibConst s t‖) (hu0 : u ≠ 0)
    (hden : b * α - u * γ ≠ 0) (hβ : β = α / u) {x : ℂ} (hx : x ≠ 0) :
    stDeriv s t (thm6Sol s t a b u α β γ δ c) x =
      a * β * thm6Sol s t a b u α β γ δ c x +
        γ * scaleOp u (thm6Sol s t a b u α β γ δ c) x +
        δ * stPantograph s t a b (α * x) u :=
  theorem6_solution_general hφ hdisc hq hφ1 hu hu0 hden
    (by rw [hβ, mul_div_cancel₀ _ hu0, sub_self, mul_zero]) hx

end

end Papers.arxiv_2405_11332
