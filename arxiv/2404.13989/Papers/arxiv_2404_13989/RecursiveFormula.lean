module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, Chen Zhang, "Three
   Simple Reduction Formulas for the Denumerant Functions", arXiv:2404.13989,
   https://arxiv.org/abs/2404.13989, DOI: https://doi.org/10.1007/s11139-024-00955-x. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative

import PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic
import PaperLib.NumberTheory.BernoulliPolynomial.BernoulliBarnes
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Papers.arxiv_2404_13989.MainTheorems
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Section 3: Power-Sum Formal Logarithm and Recursive Formula

This module formalizes Section 3 of Liu–Xin–Zhang (`arXiv:2404.13989`), expressing
$p_A(n) - p_A(r)$ recursively via the formal power series logarithm $h(s)$ involving the power
sum symmetric polynomials `MvPolynomial.psum` and Bernoulli numbers `_root_.bernoulli'`.

## Main declarations

- `recLogSeries`: formal logarithmic generating series $h(s) \in \mathbb{Q}\llbracket X \rrbracket$.
- `recCoeff`, `recCoeff_zero`, `recCoeff_succ`, `recCoeff_eq_Icc`: recursive coefficients $f_i$
  extracted from $f'(s) = f(s) h'(s)$.
- `coeff_exp_subst_eq_recCoeff`: ODE coefficient extraction for $\exp(h(s))$ when
  `constantCoeff h = 0`.
- `recursiveFormula`: Section 3 Theorem expressing $p_A(n) = p_A(r) + (-1)^k q \cdot f_{k-2}$
  for $k \ge 2$ and $n = q \prod_i a_i + r$.

## Source correspondence

- `main.tex` (`arXiv:2404.13989`), Section 3 theorem (power-sum
  formal logarithm $h(s)$ and ODE recursion for $f_i$).

## Formalization Notes

None.
-/

open scoped Finset PowerSeries

namespace Papers.arxiv_2404_13989

public section

/-- Formal logarithmic generating series $h(s) \in \mathbb{Q}\llbracket X \rrbracket$ from
Section 3 of `arXiv:2404.13989`:
$$h(s) = -r s + \sum_{i \ge 1} \frac{\mathcal{B}'_i}{i! \cdot i}
\bigl((r - n)^i - p_i(a_1, \dots, a_k)\bigr) s^i,$$
where $p_i(a_1, \dots, a_k)$ is the evaluation of `MvPolynomial.psum ι ℚ i` at `fun j ↦ (a j : ℚ)`
and `_root_.bernoulli' i` satisfies `_root_.bernoulli' 1 = 1/2`. -/
noncomputable def recLogSeries {ι : Type*} [Fintype ι] (a : ι → ℕ+) (n r : ℕ) :
    PowerSeries ℚ :=
  PowerSeries.C (-(r : ℚ)) * PowerSeries.X +
    PowerSeries.mk fun i ↦
      if i = 0 then 0
      else (_root_.bernoulli' i / ((i.factorial : ℚ) * (i : ℚ))) *
        (((r : ℚ) - (n : ℚ)) ^ i -
          MvPolynomial.eval (fun j : ι ↦ ((a j : ℕ) : ℚ)) (MvPolynomial.psum ι ℚ i))

/-- Definitional formula for `recLogSeries`. -/
theorem recLogSeries_def {ι : Type*} [Fintype ι] (a : ι → ℕ+) (n r : ℕ) :
    recLogSeries a n r =
      PowerSeries.C (-(r : ℚ)) * PowerSeries.X +
        PowerSeries.mk fun i ↦
          if i = 0 then 0
          else (_root_.bernoulli' i / ((i.factorial : ℚ) * (i : ℚ))) *
            (((r : ℚ) - (n : ℚ)) ^ i -
              MvPolynomial.eval (fun j : ι ↦ ((a j : ℕ) : ℚ)) (MvPolynomial.psum ι ℚ i)) := by
  rw [recLogSeries]

/-- Constant coefficient of `recLogSeries a n r` is `0`. -/
@[simp]
theorem constantCoeff_recLogSeries {ι : Type*} [Fintype ι] (a : ι → ℕ+) (n r : ℕ) :
    PowerSeries.constantCoeff (recLogSeries a n r) = 0 := by
  rw [recLogSeries_def, map_add, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_add,
    ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
  simp

/-- Recursive sequence $f_i$ from Section 3 of `arXiv:2404.13989`, determined by $f_0 = 1$ and
$f_i = \frac{1}{i} \sum_{j = 1}^i f_{i - j} h'_{j - 1}$ for $i \ge 1$. -/
noncomputable def recCoeff (h' : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | m + 1 =>
      (1 / ((m + 1 : ℕ) : ℚ)) *
        ∑ j : Fin (m + 1), recCoeff h' (m - j.1) * h' j.1
termination_by i => i
decreasing_by
  simp_wf

/-- Base case `recCoeff h' 0 = 1`. -/
@[simp]
theorem recCoeff_zero (h' : ℕ → ℚ) : recCoeff h' 0 = 1 := by
  rw [recCoeff.eq_1]

/-- Step formula for `recCoeff h' (m + 1)`. -/
theorem recCoeff_succ (h' : ℕ → ℚ) (m : ℕ) :
    recCoeff h' (m + 1) =
      (1 / ((m + 1 : ℕ) : ℚ)) *
        ∑ j ∈ Finset.range (m + 1), recCoeff h' (m - j) * h' j := by
  rw [recCoeff.eq_2, Fin.sum_univ_eq_sum_range (fun j ↦ recCoeff h' (m - j) * h' j)]

/-- Paper-indexed recursive formula for `recCoeff h' i` when `1 ≤ i`:
$f_i = \frac{1}{i} \sum_{j = 1}^i f_{i - j} h'_{j - 1}$. -/
theorem recCoeff_eq_Icc (h' : ℕ → ℚ) {i : ℕ} (hi : 1 ≤ i) :
    recCoeff h' i =
      (1 / (i : ℚ)) *
        ∑ j ∈ Finset.Icc 1 i, recCoeff h' (i - j) * h' (j - 1) := by
  set m : ℕ := i - 1
  have hi_eq : i = m + 1 := by omega
  rw [hi_eq, recCoeff_succ]
  congr 1
  refine Finset.sum_nbij' (fun j ↦ j + 1) (fun j ↦ j - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  · intro j _
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    omega
  · intro j _
    simp [show m + 1 - (j + 1) = m - j by omega]

/-- For any formal power series $h \in \mathbb{Q}\llbracket X \rrbracket$ with zero constant term,
the coefficients of $\exp(h)$ satisfy the ODE recursion `recCoeff` driven by the coefficients of
`PowerSeries.derivative h`. -/
theorem coeff_exp_subst_eq_recCoeff {h : PowerSeries ℚ} (hh0 : PowerSeries.constantCoeff h = 0)
    (i : ℕ) :
    PowerSeries.coeff i ((PowerSeries.exp ℚ).subst h) =
      recCoeff (fun j ↦ PowerSeries.coeff j (PowerSeries.derivative h)) i := by
  let f : PowerSeries ℚ := (PowerSeries.exp ℚ).subst h
  let h' : ℕ → ℚ := fun j ↦ PowerSeries.coeff j (PowerSeries.derivative h)
  change PowerSeries.coeff i f = recCoeff h' i
  have hh_subst : PowerSeries.HasSubst h :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hh0
  have hf0 : PowerSeries.coeff 0 f = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_subst_exp hh0
  have hf_deriv : PowerSeries.derivative f = f * PowerSeries.derivative h := by
    dsimp only [f]
    rw [PowerSeries.derivative_subst hh_subst, PowerSeries.derivative_exp]
  induction i using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa using hf0
    | succ m =>
      have hcoeff_m := congr_arg (PowerSeries.coeff m) hf_deriv
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff_m
      have hm_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hcast : ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) := by push_cast; rfl
      rw [hcast] at hcoeff_m
      have hsum_eq :
          (∑ j ∈ Finset.range (m + 1), PowerSeries.coeff j f * PowerSeries.coeff (m - j)
            (PowerSeries.derivative h)) =
          ∑ j ∈ Finset.range (m + 1), recCoeff h' (m - j) * h' j := by
        rw [← Finset.sum_range_reflect
          (fun j ↦ PowerSeries.coeff j f * PowerSeries.coeff (m - j) (PowerSeries.derivative h))
          (m + 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hlt : m - j < m + 1 := by omega
        have hj' : m + 1 - 1 - j = m - j := by omega
        have hsub : m - (m - j) = j := by omega
        rw [hj', hsub, ih (m - j) hlt]
      rw [hsum_eq] at hcoeff_m
      rw [recCoeff_succ]
      exact (eq_div_iff hm_ne).mpr hcoeff_m |>.trans (by ring)

private lemma logOf_rescale_exp {r : ℚ} :
    PowerSeries.logOf (PowerSeries.rescale r (PowerSeries.exp ℚ)) =
      PowerSeries.C r * PowerSeries.X := by
  have hsub : PowerSeries.rescale r (PowerSeries.exp ℚ) =
      (PowerSeries.exp ℚ).subst (r • (PowerSeries.X : PowerSeries ℚ)) :=
    PowerSeries.rescale_eq_subst r (PowerSeries.exp ℚ)
  have hconst : PowerSeries.constantCoeff (r • (PowerSeries.X : PowerSeries ℚ)) = 0 := by
    rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_X, mul_zero]
  rw [hsub, PowerSeries.logOf_subst_exp hconst, PowerSeries.smul_eq_C_mul]

private lemma exp_subst_recLogSeries_eq_prod {ι : Type*} [Fintype ι] (a : ι → ℕ+) (n q r : ℕ)
    (hn : n = q * ∏ i : ι, (a i : ℕ) + r) :
    (PowerSeries.exp ℚ).subst (recLogSeries a n r) =
      PowerSeries.rescale (-(r : ℚ)) (PowerSeries.exp ℚ) *
        PowerSeries.rescale ((r : ℚ) - (n : ℚ)) (PaperLib.PowerSeries.dividedExp ℚ) *
        ∏ i : ι, PowerSeries.rescale ((a i : ℕ) : ℚ) (_root_.bernoulliPowerSeries ℚ) := by
  set G : PowerSeries ℚ :=
    PowerSeries.rescale (-(r : ℚ)) (PowerSeries.exp ℚ) *
      PowerSeries.rescale ((r : ℚ) - (n : ℚ)) (PaperLib.PowerSeries.dividedExp ℚ) *
      ∏ i : ι, PowerSeries.rescale ((a i : ℕ) : ℚ) (_root_.bernoulliPowerSeries ℚ)
  have hE0 : PowerSeries.constantCoeff (PaperLib.PowerSeries.dividedExp ℚ) = 1 :=
    PaperLib.PowerSeries.constantCoeff_dividedExp
  have hB0 : PowerSeries.constantCoeff (_root_.bernoulliPowerSeries ℚ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, _root_.bernoulliPowerSeries,
      PowerSeries.coeff_mk]
    simp
  have hfac1 : PowerSeries.constantCoeff (PowerSeries.rescale (-(r : ℚ)) (PowerSeries.exp ℚ)) =
      1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
  have hfac2 :
      PowerSeries.constantCoeff
          (PowerSeries.rescale ((r : ℚ) - (n : ℚ))
            (PaperLib.PowerSeries.dividedExp ℚ)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, hE0]
  have hfac3_each : ∀ i ∈ (Finset.univ : Finset ι),
      PowerSeries.constantCoeff
        (PowerSeries.rescale ((a i : ℕ) : ℚ) (_root_.bernoulliPowerSeries ℚ)) = 1 := by
    intro i _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, hB0]
  have hfac3 : PowerSeries.constantCoeff
      (∏ i : ι, PowerSeries.rescale ((a i : ℕ) : ℚ) (_root_.bernoulliPowerSeries ℚ)) = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one hfac3_each
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    dsimp only [G]
    rw [map_mul, map_mul, hfac1, hfac2, hfac3, mul_one, mul_one]
  have hlogE :
      PowerSeries.logOf (PaperLib.PowerSeries.dividedExp ℚ) =
        -PowerSeries.logOf (_root_.bernoulliPowerSeries ℚ) :=
    PowerSeries.logOf_exp_sub_one_div_X
  have hlogG : PowerSeries.logOf G = recLogSeries a n r := by
    have hmul12 : PowerSeries.constantCoeff
        (PowerSeries.rescale (-(r : ℚ)) (PowerSeries.exp ℚ) *
          PowerSeries.rescale ((r : ℚ) - (n : ℚ))
            (PaperLib.PowerSeries.dividedExp ℚ)) = 1 := by
      rw [map_mul, hfac1, hfac2, mul_one]
    dsimp only [G]
    rw [PowerSeries.logOf_mul hmul12 hfac3, PowerSeries.logOf_mul hfac1 hfac2, logOf_rescale_exp,
      PowerSeries.logOf_rescale _ hE0, hlogE,
      PowerSeries.logOf_prod_bernoulli_barnes Finset.univ _ hfac3_each, add_assoc]
    congr 1
    ext m
    rw [map_add, PowerSeries.coeff_mk]
    cases m with
    | zero =>
      simp only [↓reduceIte, map_neg, map_sum, PowerSeries.coeff_rescale, pow_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_logOf hB0, neg_zero,
        zero_add]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [PowerSeries.logOf_rescale _ hB0, ← PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff,
          PowerSeries.constantCoeff_logOf hB0]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, map_neg, PowerSeries.coeff_rescale,
        PowerSeries.logOf_bernoulliPowerSeries, PowerSeries.coeff_mk,
        Algebra.algebraMap_self, RingHom.id_apply, map_sum]
      have hsum_terms :
          (∑ i : ι, PowerSeries.coeff (k + 1)
            (PowerSeries.logOf (PowerSeries.rescale ((a i : ℕ) : ℚ)
              (_root_.bernoulliPowerSeries ℚ)))) =
          -(_root_.bernoulli' (k + 1) / (((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ))) *
            MvPolynomial.eval (fun j : ι ↦ ((a j : ℕ) : ℚ)) (MvPolynomial.psum ι ℚ (k + 1)) := by
        have heach : ∀ i : ι,
            PowerSeries.coeff (k + 1)
              (PowerSeries.logOf (PowerSeries.rescale ((a i : ℕ) : ℚ)
                (_root_.bernoulliPowerSeries ℚ))) =
            -(_root_.bernoulli' (k + 1) / (((k + 1).factorial : ℚ) * ((k + 1 : ℕ) : ℚ))) *
              ((a i : ℕ) : ℚ) ^ (k + 1) := by
          intro i
          rw [PowerSeries.logOf_rescale _ hB0, PowerSeries.coeff_rescale,
            PowerSeries.logOf_bernoulliPowerSeries, PowerSeries.coeff_mk,
            ite_eq_right (Nat.succ_ne_zero k), Algebra.algebraMap_self, RingHom.id_apply]
          ring
        simp_rw [heach, ← Finset.mul_sum, MvPolynomial.psum, map_sum, map_pow, MvPolynomial.eval_X]
      rw [hsum_terms]
      have hrn : ((r : ℚ) - (n : ℚ)) ^ (k + 1) =
          (-((q * ∏ i : ι, (a i : ℕ) : ℕ) : ℚ)) ^ (k + 1) := by
        congr 1
        rw [hn]
        push_cast
        ring
      ring
  rw [← hlogG]
  exact PowerSeries.subst_exp_logOf hG0

/-- **Section 3 Theorem (`arXiv:2404.13989`):** Let $A = \{a_1, \dots, a_k\}$ be pairwise
relatively prime positive integers with $k \ge 2$, and let $n = q \prod_i a_i + r$. Let
$h(s) = \mathrm{recLogSeries}\ a\ n\ r$, $h'_i = [s^i] h'(s)$, and
$f_i = \mathrm{recCoeff}\ h'\ i$ be the recursive coefficients determined by $f_0 = 1$ and
$f_i = \frac{1}{i} \sum_{j = 1}^i f_{i - j} h'_{j - 1}$ for $i \ge 1$. Then
$$p_A(n) = p_A(r) + (-1)^k q \cdot f_{k - 2}.$$ -/
theorem recursiveFormula {ι : Type*} [Fintype ι] (a : ι → ℕ+) (hk : 2 ≤ Fintype.card ι)
    (ha : Pairwise fun i j ↦ Nat.Coprime (a i : ℕ) (a j : ℕ))
    (n q r : ℕ) (hn : n = q * ∏ i : ι, (a i : ℕ) + r) :
    let h' : ℕ → ℚ := fun i ↦ PowerSeries.coeff i (PowerSeries.derivative (recLogSeries a n r))
    (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℚ) =
      (Nat.denumerant (fun i ↦ (a i : ℕ)) (r : ℤ) : ℚ) +
        (-1 : ℚ) ^ Fintype.card ι * (q : ℚ) * recCoeff h' (Fintype.card ι - 2) := by
  classical
  intro h'
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set P : ℕ := ∏ i : ι, (a i : ℕ)
  set k : ℕ := Fintype.card ι
  let ω : ι → ℚˣ := fun j ↦ Units.mk0 ((a j : ℕ) : ℚ) (Nat.cast_ne_zero.mpr (a j).ne_zero)
  have h1 := mainThm1 a ha n q r hn
  have hprod_sum :
      PowerSeries.coeff (k - 2)
          (PowerSeries.rescale ((r : ℚ) - (n : ℚ)) (PaperLib.PowerSeries.dividedExp ℚ) *
            PowerSeries.bernoulliBarnesSeries ω (-(r : ℚ))) =
        ∑ i ∈ Finset.range (k - 1),
          ((((r : ℚ) - (n : ℚ)) ^ i /
            (((i + 1).factorial : ℚ) * ((k - i - 2).factorial : ℚ))) *
            (Polynomial.bernoulliBarnes ω (k - i - 2)).eval (-(r : ℚ))) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hrange : (k - 2).succ = k - 1 := by omega
    rw [hrange]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [PowerSeries.coeff_rescale, PaperLib.PowerSeries.coeff_dividedExp,
      PowerSeries.coeff_bernoulliBarnesSeries, Algebra.smul_def,
      show k - 2 - i = k - i - 2 by omega]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hB_eq :
      PowerSeries.rescale ((r : ℚ) - (n : ℚ)) (PaperLib.PowerSeries.dividedExp ℚ) *
          PowerSeries.bernoulliBarnesSeries ω (-(r : ℚ)) =
        (P : ℚ)⁻¹ • (PowerSeries.exp ℚ).subst (recLogSeries a n r) := by
    rw [exp_subst_recLogSeries_eq_prod a n q r hn, PowerSeries.bernoulliBarnesSeries_def]
    have hsmul_prod :
        (∏ i : ι, ((↑(ω i)⁻¹ : ℚ) •
          PowerSeries.rescale (ω i : ℚ) (_root_.bernoulliPowerSeries ℚ))) =
          (P : ℚ)⁻¹ •
            ∏ i : ι, PowerSeries.rescale ((a i : ℕ) : ℚ) (_root_.bernoulliPowerSeries ℚ) := by
      have heach :
          (∏ i : ι, ((↑(ω i)⁻¹ : ℚ) •
            PowerSeries.rescale (ω i : ℚ) (_root_.bernoulliPowerSeries ℚ))) =
            (∏ i : ι, PowerSeries.C ((↑(ω i)⁻¹ : ℚ))) *
              ∏ i : ι, PowerSeries.rescale ((a i : ℕ) : ℚ) (_root_.bernoulliPowerSeries ℚ) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [PowerSeries.smul_eq_C_mul]
        rfl
      rw [heach, ← map_prod, ← PowerSeries.smul_eq_C_mul]
      congr 1
      simp [ω, P]
    rw [hsmul_prod, mul_smul_comm, mul_smul_comm]
    congr 1
    ring
  have hP0 : (P : ℚ) ≠ 0 := by
    have hpos : 0 < P := Finset.prod_pos fun i _ ↦ (a i).pos
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hnr : (n : ℚ) - (r : ℚ) = (q : ℚ) * (P : ℚ) := by
    rw [hn]
    push_cast
    ring
  rw [← hprod_sum, hB_eq, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_exp_subst_eq_recCoeff (constantCoeff_recLogSeries a n r), hnr] at h1
  change (Nat.denumerant (fun i ↦ (a i : ℕ)) (n : ℤ) : ℚ) =
    (Nat.denumerant (fun i ↦ (a i : ℕ)) (r : ℤ) : ℚ) +
      (-1 : ℚ) ^ k * ((q : ℚ) * (P : ℚ)) * ((P : ℚ)⁻¹ * recCoeff h' (k - 2)) at h1
  rw [h1]
  have hcancel : (P : ℚ) * (P : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hP0
  linear_combination (-1 : ℚ) ^ k * (q : ℚ) * recCoeff h' (k - 2) * hcancel

end

end Papers.arxiv_2404_13989
