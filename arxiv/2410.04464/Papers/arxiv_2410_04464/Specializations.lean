module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Wang, Yuankui Ma, Taekyun Kim, Dae
   San Kim, "Probabilistic degenerate Bernstein polynomials", arXiv:2410.04464,
   https://arxiv.org/abs/2410.04464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04464.MainTheorems

/-!
# Classical Limit and Distribution Specializations (Theorems 2.8–2.11)

This module formalizes the classical limit $\lim_{\lambda \to 0} B_{k,n}^Y(x \mid \lambda) =
B_{k,n}^Y(x)$ and the specializations of probabilistic degenerate Bernstein polynomials to
Poisson, Bernoulli, and binomial random variables from Section 2 of Wang, Ma, Kim, and Kim,
*Probabilistic degenerate Bernstein polynomials* (`arXiv:2410.04464`):

- **Classical limit** (`probBernsteinPoly`, `tendsto_probDegBernsteinPoly_zero`): convergence as
  $\lambda \to 0$ to the probabilistic Bernstein polynomials $B_{k,n}^Y(x)$.
- **Theorems 2.8–2.9** (`theorem_2_8`, `theorem_2_9`): specializations to Poisson($\alpha$)
  random variables via degenerate Bell polynomials $\phi_{n-k,\lambda}(\alpha(1-x))$ and
  degenerate Stirling numbers $\genfrac{\{}{\}}{0pt}{}{n-k}{j}_\lambda$.
- **Theorem 2.10** (`theorem_2_10`): specialization to Bernoulli($p$) random variables.
- **Theorem 2.11** (`theorem_2_11`): specialization to Binomial($m, p$) random variables.
- **Joint non-vacuity** (`exists_nondegenerate_probDegBernstein_witness`): explicit verification
  that all standing and theorem hypotheses hold jointly on $Y \sim \mathrm{Poisson}(2)$.

## Main declarations

- `Papers.arxiv_2410_04464.probBernsteinPoly`
- `Papers.arxiv_2410_04464.tendsto_probDegBernsteinPoly_zero`
- `Papers.arxiv_2410_04464.theorem_2_8`
- `Papers.arxiv_2410_04464.theorem_2_9`
- `Papers.arxiv_2410_04464.theorem_2_10`
- `Papers.arxiv_2410_04464.theorem_2_11`
- `Papers.arxiv_2410_04464.exists_nondegenerate_probDegBernstein_witness`

## Source correspondence

Source file: `main.tex` (`arXiv:2410.04464`, Section 2):

- Classical limit $\lim_{\lambda \to 0} B_{k,n}^Y(x \mid \lambda) = B_{k,n}^Y(x)$ (line 217):
  `probBernsteinPoly`, `tendsto_probDegBernsteinPoly_zero`.
- Theorem 2.8 (lines 355–359): `theorem_2_8`.
- Theorem 2.9 (lines 371–375): `theorem_2_9`.
- Theorem 2.10 (lines 391–395): `theorem_2_10`.
- Theorem 2.11 (lines 412–416): `theorem_2_11`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory
open scoped MeasureTheory ProbabilityTheory NNReal

namespace Papers.arxiv_2410_04464

/-! ### Helper lemmas for binomial-factorial cancellation and continuity -/

private lemma choose_mul_inv_factorial_spec {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) * (1 / (n.factorial : ℝ)) =
      (1 / (k.factorial : ℝ)) * (1 / ((n - k).factorial : ℝ)) := by
  have hfac := Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfacr : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast hfac
  field_simp [hk0, hnk0, hn0]
  linarith

private lemma continuous_finset_sum_nat {α : Type*} [TopologicalSpace α] (s : Finset ℕ)
    (f : ℕ → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s his ihs =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ihs fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### Classical limit $\lambda \to 0$ (`arXiv:2410.04464`, line 217) -/

section ClassicalLimit

variable {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (P : Measure Ω)

/-- Probabilistic Bernstein polynomials $B_{k,n}^Y(x) = B_{k,n}^Y(x \mid 0)$
(`arXiv:2410.04464`, eq. `(17)`). -/
noncomputable def probBernsteinPoly (k n : ℕ) (x : ℝ) : ℝ :=
  probDegBernsteinPoly Y P 0 k n x

private lemma continuous_degFallingFactorial (x : ℝ) (r : ℕ) :
    Continuous (fun lam : ℝ ↦ degFallingFactorial x lam r) := by
  induction r with
  | zero => simp [continuous_const]
  | succ r ih =>
    simp only [degFallingFactorial_succ]
    fun_prop

private lemma continuous_degStirlingSecond (r j : ℕ) :
    Continuous (fun lam : ℝ ↦ degStirlingSecond r j lam) := by
  induction r generalizing j with
  | zero =>
    cases j <;> simp [continuous_const]
  | succ r ih =>
    cases j with
    | zero => simp [continuous_const]
    | succ j =>
      simp only [degStirlingSecond_succ_succ]
      have h1 := ih j
      have h2 := ih (j + 1)
      fun_prop

private lemma continuous_integral_degFallingFactorial [IsProbabilityMeasure P]
    (hY : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (r : ℕ) :
    Continuous (fun lam : ℝ ↦ ∫ ω, degFallingFactorial (Y ω) lam r ∂P) := by
  have hint : ∀ j : ℕ, Integrable (fun ω ↦ (descPochhammer ℝ j).eval (Y ω)) P := by
    intro j
    have hev : (fun ω ↦ (descPochhammer ℝ j).eval (Y ω)) =
        fun ω ↦ ∑ i ∈ Finset.range ((descPochhammer ℝ j).natDegree + 1),
          (descPochhammer ℝ j).coeff i * Y ω ^ i := by
      ext ω
      rw [Polynomial.eval_eq_sum_range]
    rw [hev]
    induction Finset.range ((descPochhammer ℝ j).natDegree + 1) using Finset.induction_on with
    | empty => simp
    | @insert i s his ihs =>
      simp only [Finset.sum_insert his]
      exact ((integrable_pow_of_zero_mem_interior_integrableExpSet hY i).const_mul _).add ihs
  have heq :
      (fun lam : ℝ ↦ ∫ ω, degFallingFactorial (Y ω) lam r ∂P) =
        fun lam : ℝ ↦ ∑ j ∈ Finset.range (r + 1),
          degStirlingSecond r j lam * ∫ ω, (descPochhammer ℝ j).eval (Y ω) ∂P := by
    ext lam
    have hfun :
        (fun ω ↦ degFallingFactorial (Y ω) lam r) =
          fun ω ↦ ∑ j ∈ Finset.range (r + 1),
            degStirlingSecond r j lam * (descPochhammer ℝ j).eval (Y ω) := by
      ext ω
      exact degFallingFactorial_eq_sum_degStirlingSecond (Y ω) lam r
    rw [hfun]
    induction Finset.range (r + 1) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ihs =>
      simp only [Finset.sum_insert hjs]
      have hint_s : Integrable (fun ω ↦ ∑ k ∈ s,
          degStirlingSecond r k lam * (descPochhammer ℝ k).eval (Y ω)) P := by
        clear ihs hjs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k t hkt iht =>
          simp only [Finset.sum_insert hkt]
          exact ((hint k).const_mul _).add iht
      rw [integral_add ((hint j).const_mul _) hint_s, integral_const_mul, ihs]
  rw [heq]
  refine continuous_finset_sum_nat _ _ fun j _ ↦ ?_
  have hc := continuous_degStirlingSecond r j
  fun_prop

private lemma continuous_coeff_degMgfSeries_sub_one_pow [IsProbabilityMeasure P]
    (hY : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (j m : ℕ) :
    Continuous (fun lam : ℝ ↦ PowerSeries.coeff m ((degMgfSeries Y P lam - 1) ^ j)) := by
  induction j generalizing m with
  | zero =>
    simp [continuous_const]
  | succ j ih =>
    have hmul :
        (fun lam : ℝ ↦ PowerSeries.coeff m ((degMgfSeries Y P lam - 1) ^ (j + 1))) =
          fun lam : ℝ ↦ ∑ i ∈ Finset.range (m + 1),
            PowerSeries.coeff i ((degMgfSeries Y P lam - 1) ^ j) *
              PowerSeries.coeff (m - i) (degMgfSeries Y P lam - 1) := by
      ext lam
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [hmul]
    refine continuous_finset_sum_nat _ _ fun i _ ↦ ?_
    have hc1 := ih i
    have hc2 :
        Continuous (fun lam : ℝ ↦ PowerSeries.coeff (m - i) (degMgfSeries Y P lam - 1)) := by
      simp only [map_sub, coeff_degMgfSeries]
      have hci := continuous_integral_degFallingFactorial Y P hY (m - i)
      fun_prop
    fun_prop

/-- **Classical limit** (`arXiv:2410.04464`, line 217): as $\lambda \to 0$,
$B_{k,n}^Y(x \mid \lambda) \to B_{k,n}^Y(x)$. -/
theorem tendsto_probDegBernsteinPoly_zero [IsProbabilityMeasure P]
    (hY : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (k n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam ↦ probDegBernsteinPoly Y P lam k n x)
      (nhds 0) (nhds (probBernsteinPoly Y P k n x)) := by
  have hcont : Continuous (fun lam : ℝ ↦ probDegBernsteinPoly Y P lam k n x) := by
    by_cases hkn : k ≤ n
    · have heq :
          (fun lam : ℝ ↦ probDegBernsteinPoly Y P lam k n x) =
            fun lam : ℝ ↦ ∑ j ∈ Finset.range (n - k + 1),
              (n.choose k : ℝ) * degFallingFactorial x lam k * Ring.choose (1 - x) j *
                (j.factorial : ℝ) * probDegStirlingSecond Y P lam (n - k) j := by
        ext lam
        exact theorem_2_1 Y P lam hkn x
      rw [heq]
      refine continuous_finset_sum_nat _ _ fun j _ ↦ ?_
      have hc1 := continuous_degFallingFactorial x k
      have hc2 : Continuous (fun lam : ℝ ↦ probDegStirlingSecond Y P lam (n - k) j) := by
        simp only [probDegStirlingSecond_def, PowerSeries.coeff_smul, smul_eq_mul]
        have hc3 := continuous_coeff_degMgfSeries_sub_one_pow Y P hY j (n - k)
        fun_prop
      fun_prop
    · have heq : (fun lam : ℝ ↦ probDegBernsteinPoly Y P lam k n x) = fun _ ↦ 0 := by
        ext lam
        simp [hkn]
      rw [heq]
      exact continuous_const
  exact hcont.tendsto 0

end ClassicalLimit

/-! ### Specializations to Poisson, Bernoulli, and binomial random variables (Theorems 2.8–2.11) -/

section DistributionSpecializations

private lemma probDegBernsteinPoly_div_factorial_of_coeff {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (P : Measure Ω) (lam : ℝ) {k n : ℕ} (hkn : k ≤ n) (x c : ℝ)
    (hcoeff :
      PowerSeries.coeff (n - k) (degMgfPowSeries Y P lam (1 - x)) =
        (1 / ((n - k).factorial : ℝ)) * c) :
    probDegBernsteinPoly Y P lam k n x / (k.factorial : ℝ) =
      (n.choose k : ℝ) * degBinomial x lam k * c := by
  have hser := congrArg (PowerSeries.coeff n) (probDegBernsteinSeries_eq Y P lam k x)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul,
    smul_eq_mul, PowerSeries.coeff_X_pow_mul', hcoeff] at hser
  simp only [hkn, ↓reduceIte] at hser
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hch := choose_mul_inv_factorial_spec hkn
  have hbin : degBinomial x lam k = (1 / (k.factorial : ℝ)) * degFallingFactorial x lam k := by
    simp [degBinomial_def]
  rw [hbin]
  have hser' :
      probDegBernsteinPoly Y P lam k n x =
        (n.factorial : ℝ) *
          (1 / (k.factorial : ℝ) *
            (degFallingFactorial x lam k * (1 / ((n - k).factorial : ℝ) * c))) := by
    field_simp [hn0] at hser ⊢
    linarith
  rw [hser']
  field_simp [hn0, hk0, hnk0] at hch ⊢
  rw [← hch]

/-- **Theorem 2.8** (`arXiv:2410.04464`): when $Y \sim \mathrm{Poisson}(\alpha)$,
$\frac{B_{k,n}^Y(x \mid \lambda)}{k!} = \binom{x}{k}_\lambda \binom{n}{k}
\phi_{n-k,\lambda}(\alpha(1-x))$. -/
theorem theorem_2_8 (α : ℝ≥0) (lam : ℝ) {k n : ℕ} (hkn : k ≤ n) (x : ℝ) :
    probDegBernsteinPoly (id : ℝ → ℝ)
        ((ProbabilityTheory.poissonMeasure α).map (Nat.cast : ℕ → ℝ)) lam k n x /
      (k.factorial : ℝ) =
      degBinomial x lam k * (n.choose k : ℝ) * degBellPoly (n - k) lam ((α : ℝ) * (1 - x)) := by
  let P : Measure ℝ := (ProbabilityTheory.poissonMeasure α).map (Nat.cast : ℕ → ℝ)
  have hW : PowerSeries.constantCoeff (PowerSeries.C (α : ℝ) * (degExpSeries 1 lam - 1)) = 0 := by
    simp
  have hsubW := hasSubst_of_constantCoeff_zero hW
  have hexp0 :
      PowerSeries.constantCoeff
          ((PowerSeries.exp ℝ).subst
            (PowerSeries.C (α : ℝ) * (degExpSeries 1 lam - 1)) - 1) = 0 := by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst' hsubW, finsum_eq_sum_of_support_subset _ (s := Finset.range 1)]
    · simp
    · intro j hj
      simp only [Function.mem_support, ne_eq] at hj
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_one_iff]
      by_contra hj0
      apply hj
      rw [coeff_pow_eq_zero_of_constantCoeff_zero hW (Nat.pos_of_ne_zero hj0), smul_zero]
  have hpow :
      degMgfPowSeries (id : ℝ → ℝ) P lam (1 - x) =
        PowerSeries.mk fun m ↦
          (1 / (m.factorial : ℝ)) * degBellPoly m lam ((α : ℝ) * (1 - x)) := by
    rw [degMgfPowSeries_def, degMgfSeries_poisson α lam, powSeriesOneAdd_eq_subst_exp_log hexp0]
    have hlog :
        (PowerSeries.log ℝ).subst
            ((PowerSeries.exp ℝ).subst (PowerSeries.C (α : ℝ) * (degExpSeries 1 lam - 1)) - 1) =
          PowerSeries.C (α : ℝ) * (degExpSeries 1 lam - 1) := by
      have hone :
          (1 : PowerSeries ℝ).subst (PowerSeries.C (α : ℝ) * (degExpSeries 1 lam - 1)) = 1 := by
        rw [← PowerSeries.coe_substAlgHom hsubW, map_one]
      have hsub1 :
          (PowerSeries.exp ℝ).subst (PowerSeries.C (α : ℝ) * (degExpSeries 1 lam - 1)) - 1 =
            (PowerSeries.exp ℝ - 1).subst (PowerSeries.C (α : ℝ) * (degExpSeries 1 lam - 1)) := by
        rw [PowerSeries.subst_sub hsubW, hone]
      rw [hsub1,
        ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.exp_sub_one (A := ℝ)) hsubW,
        PowerSeries.subst_log_exp_sub_one ℝ, PowerSeries.subst_X hsubW]
    rw [hlog, ← mul_assoc, ← map_mul, mul_comm (1 - x) (α : ℝ), ← degBellSeries_eq_subst_exp]
    ext m
    simp [one_div]
  have hcoeff_pow :
      PowerSeries.coeff (n - k) (degMgfPowSeries (id : ℝ → ℝ) P lam (1 - x)) =
        (1 / ((n - k).factorial : ℝ)) * degBellPoly (n - k) lam ((α : ℝ) * (1 - x)) := by
    rw [hpow, PowerSeries.coeff_mk]
  rw [probDegBernsteinPoly_div_factorial_of_coeff (id : ℝ → ℝ) P lam hkn x _ hcoeff_pow]
  ring

/-- **Theorem 2.9** (`arXiv:2410.04464`): when $Y \sim \mathrm{Poisson}(\alpha)$,
$\frac{B_{k,n}^Y(x \mid \lambda)}{k!} = \binom{x}{k}_\lambda \binom{n}{k}
\sum_{j=0}^{n-k} \alpha^j (1-x)^j \genfrac{\{}{\}}{0pt}{}{n-k}{j}_\lambda$. -/
theorem theorem_2_9 (α : ℝ≥0) (lam : ℝ) {k n : ℕ} (hkn : k ≤ n) (x : ℝ) :
    probDegBernsteinPoly (id : ℝ → ℝ)
        ((ProbabilityTheory.poissonMeasure α).map (Nat.cast : ℕ → ℝ)) lam k n x /
      (k.factorial : ℝ) =
      degBinomial x lam k * (n.choose k : ℝ) *
        ∑ j ∈ Finset.range (n - k + 1),
          (α : ℝ) ^ j * (1 - x) ^ j * degStirlingSecond (n - k) j lam := by
  rw [theorem_2_8 α lam hkn x, degBellPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]
  ring

/-- **Theorem 2.10** (`arXiv:2410.04464`): when $Y \sim \mathrm{Bernoulli}(p)$,
$\frac{B_{k,n}^Y(x \mid \lambda)}{k!} = \binom{n}{k} \binom{x}{k}_\lambda
\sum_{l=0}^{n-k} p^l \binom{1-x}{l} l! \genfrac{\{}{\}}{0pt}{}{n-k}{l}_\lambda$. -/
theorem theorem_2_10 (p : unitInterval) (lam : ℝ) {k n : ℕ} (hkn : k ≤ n) (x : ℝ) :
    probDegBernsteinPoly (id : ℝ → ℝ)
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) lam k n x /
      (k.factorial : ℝ) =
      (n.choose k : ℝ) * degBinomial x lam k *
        ∑ l ∈ Finset.range (n - k + 1),
          (p : ℝ) ^ l * Ring.choose (1 - x) l * (l.factorial : ℝ) *
            degStirlingSecond (n - k) l lam := by
  let P : Measure ℝ := ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p
  have hU : PowerSeries.constantCoeff (PowerSeries.C (p : ℝ) * (degExpSeries 1 lam - 1)) = 0 := by
    simp
  have hcoeff_pow :
      PowerSeries.coeff (n - k) (degMgfPowSeries (id : ℝ → ℝ) P lam (1 - x)) =
        (1 / ((n - k).factorial : ℝ)) *
          ∑ l ∈ Finset.range (n - k + 1),
            (p : ℝ) ^ l * Ring.choose (1 - x) l * (l.factorial : ℝ) *
              degStirlingSecond (n - k) l lam := by
    rw [degMgfPowSeries_def, degMgfSeries_bernoulli p lam, add_sub_cancel_left,
      coeff_powSeriesOneAdd hU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hst := congrArg (PowerSeries.coeff (n - k))
      (degStirlingSecondSeries_eq_inv_factorial_smul_pow l lam)
    rw [coeff_degStirlingSecondSeries, PowerSeries.coeff_smul, smul_eq_mul] at hst
    simp only [one_div, map_inv₀, map_natCast] at hst
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul]
    have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    field_simp [hnk0, hl0] at hst ⊢
    rw [← hst]
  exact probDegBernsteinPoly_div_factorial_of_coeff (id : ℝ → ℝ) P lam hkn x _ hcoeff_pow

/-- **Theorem 2.11** (`arXiv:2410.04464`): when $Y \sim \mathrm{Binomial}(m, p)$,
$\frac{B_{k,n}^Y(x \mid \lambda)}{k!} = \binom{n}{k} \binom{x}{k}_\lambda
\sum_{j=0}^{n-k} \binom{m(1-x)}{j} j! p^j \genfrac{\{}{\}}{0pt}{}{n-k}{j}_\lambda$. -/
theorem theorem_2_11 (m : ℕ) (p : unitInterval) (lam : ℝ) {k n : ℕ} (hkn : k ≤ n) (x : ℝ) :
    probDegBernsteinPoly (id : ℝ → ℝ)
        ((ProbabilityTheory.binomial m p).map (Nat.cast : ℕ → ℝ)) lam k n x /
      (k.factorial : ℝ) =
      (n.choose k : ℝ) * degBinomial x lam k *
        ∑ j ∈ Finset.range (n - k + 1),
          Ring.choose ((m : ℝ) * (1 - x)) j * (j.factorial : ℝ) * (p : ℝ) ^ j *
            degStirlingSecond (n - k) j lam := by
  let P : Measure ℝ := (ProbabilityTheory.binomial m p).map (Nat.cast : ℕ → ℝ)
  have hU : PowerSeries.constantCoeff (PowerSeries.C (p : ℝ) * (degExpSeries 1 lam - 1)) = 0 := by
    simp
  have hpow :
      degMgfPowSeries (id : ℝ → ℝ) P lam (1 - x) =
        powSeriesOneAdd (PowerSeries.C (p : ℝ) * (degExpSeries 1 lam - 1))
          ((m : ℝ) * (1 - x)) := by
    rw [degMgfPowSeries_def, degMgfSeries_binomial m p lam, ← powSeriesOneAdd_natCast hU m,
      powSeriesOneAdd_mul hU (m : ℝ) (1 - x)]
  have hcoeff_pow :
      PowerSeries.coeff (n - k) (degMgfPowSeries (id : ℝ → ℝ) P lam (1 - x)) =
        (1 / ((n - k).factorial : ℝ)) *
          ∑ j ∈ Finset.range (n - k + 1),
            Ring.choose ((m : ℝ) * (1 - x)) j * (j.factorial : ℝ) * (p : ℝ) ^ j *
              degStirlingSecond (n - k) j lam := by
    rw [hpow, coeff_powSeriesOneAdd hU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hst := congrArg (PowerSeries.coeff (n - k))
      (degStirlingSecondSeries_eq_inv_factorial_smul_pow j lam)
    rw [coeff_degStirlingSecondSeries, PowerSeries.coeff_smul, smul_eq_mul] at hst
    simp only [one_div, map_inv₀, map_natCast] at hst
    rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul]
    have hnk0 : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hnk0, hj0] at hst ⊢
    rw [← hst]
  exact probDegBernsteinPoly_div_factorial_of_coeff (id : ℝ → ℝ) P lam hkn x _ hcoeff_pow

/-- Non-vacuity witness confirming that the hypotheses of Theorems 2.1–2.11 are jointly
inhabited on a genuine non-degenerate random variable $Y \sim \mathrm{Poisson}(2)$, with
$(0 : \mathbb{R}) \in \mathrm{interior}(\mathrm{integrableExpSet}\, Y\, P)$,
$E[Y] = 2 \ne 0$, and $B_{1,2}^Y(1/3 \mid 1/2) \ne 0$. -/
theorem exists_nondegenerate_probDegBernstein_witness :
    ∃ (Y : ℝ → ℝ) (P : Measure ℝ),
      IsProbabilityMeasure P ∧
      (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P) ∧
      (∫ ω, Y ω ∂P ≠ 0) ∧
      probDegBernsteinPoly Y P (1 / 2) 1 2 (1 / 3) ≠ 0 := by
  let P : Measure ℝ := (ProbabilityTheory.poissonMeasure (2 : ℝ≥0)).map (Nat.cast : ℕ → ℝ)
  refine ⟨id, P, inferInstance, zero_mem_interior_integrableExpSet_poisson (2 : ℝ≥0), ?_, ?_⟩
  · have h1 := congrArg (PowerSeries.coeff 1) (mgfSeries_poisson (2 : ℝ≥0))
    rw [mgfSeries_def, PowerSeries.coeff_mk] at h1
    have hexp :
        PowerSeries.coeff 1
            ((PowerSeries.exp ℝ).subst
              (PowerSeries.C ((2 : ℝ≥0) : ℝ) * (PowerSeries.exp ℝ - 1))) = 2 := by
      have hsub :
          PowerSeries.HasSubst (PowerSeries.C ((2 : ℝ≥0) : ℝ) * (PowerSeries.exp ℝ - 1)) :=
        hasSubst_of_constantCoeff_zero (by simp)
      rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset _ (s := Finset.range 2)]
      · simp [Finset.sum_range_succ, PowerSeries.coeff_exp]
      · intro j hj
        simp only [Function.mem_support, ne_eq] at hj
        rw [Finset.mem_coe, Finset.mem_range]
        by_contra hlt
        push Not at hlt
        apply hj
        rw [coeff_pow_eq_zero_of_constantCoeff_zero (by simp) (by omega), smul_zero]
    rw [hexp, Nat.factorial_one, Nat.cast_one, div_one] at h1
    simp only [pow_one, id_eq] at h1 ⊢
    rw [h1]
    norm_num
  · have h := theorem_2_9 (2 : ℝ≥0) (1 / 2) (by decide : 1 ≤ 2) (1 / 3)
    change probDegBernsteinPoly id P (1 / 2) 1 2 (1 / 3) / (Nat.factorial 1 : ℝ) = _ at h
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    norm_num [degBinomial_def, degFallingFactorial_succ, degStirlingSecond_succ_succ] at h
    linarith

end DistributionSpecializations

end Papers.arxiv_2410_04464
