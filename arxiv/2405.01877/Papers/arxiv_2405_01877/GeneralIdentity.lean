module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Archit Agarwal, Subhash Chand Bhoria, Pramod Eyyunni, and Bibekananda Maji, "A divisor generating
q-series identity and its applications to probability theory and random graphs", arXiv:2405.01877v1,
https://arxiv.org/abs/2405.01877v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.QCalculus.QGauss
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Data.Nat.Choose.Vandermonde
public import TauCeti.Analysis.Analytic.Binomial

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# General $q$-Series Identity and First Corollaries

This module formalizes the foundational general $q$-series transformation identity, its binomial
specialization, and the first family of two-variable generalizations of Gupta--Kumar and Uchimura
identities from arXiv:2405.01877.

## Main declarations

* `complexGammaChoose`, `complexGammaChoose_def`, `complexGammaChoose_natCast`,
  `complexGammaChoose_add_sub_one_right`, `ringChoose_add_sub_one_eq_multichoose`,
  `hasSum_ringChoose_mul_pow`: complex Gamma-function binomial coefficient and its bridges to
  `Ring.choose`, `Ring.multichoose`, and the complex binomial series.
* `qPochhammer_eq_sum_qBinom_mul_prod_sub`, `tsum_qPochhammer_div_mul_pow`: finite
  commutative-ring $q$-binomial expansion and convergent inner ${}_2\phi_1$ transformation.
* `tsum_general_f_identity`, `tsum_rajat_rahul_generalization`: general analytic power-series
  $q$-transformation and its complex-exponent binomial specialization.
* `tsum_two_var_rajat_rahul`, `tsum_two_var_rajat_rahul_a_zero`,
  `counterexample_two_var_rajat_rahul_without_norm_a_lt_one`: two-variable Gupta--Kumar
  specialization, its $a \to 0$ limit, and a counterexample witnessing $\lVert a \rVert < 1$.
* `tsum_gupta_kumar_extension`, `tsum_gupta_kumar_extension_gamma`, `tsum_uchimura_two_var`,
  `tsum_uchimura_two_var_gamma`: complex-exponent Gupta--Kumar and two-variable Uchimura--Dilcher
  identities.
* `sum_choose_mul_choose_eq_choose_add_sub_one`: Chu--Vandermonde identity.

## Source correspondence

* `\label{binomial coeff}` (`main.tex:300`): `complexGammaChoose`, `complexGammaChoose_def`,
  `complexGammaChoose_natCast`, `complexGammaChoose_add_sub_one_right`,
  `ringChoose_add_sub_one_eq_multichoose`, `hasSum_ringChoose_mul_pow`.
* `\label{General F function}` (`main.tex:292`): `tsum_general_f_identity`.
* `\label{Rajat Rahul Generalization}` (`main.tex:303`): `tsum_rajat_rahul_generalization`.
* `\label{2-var of RR}` (`main.tex:310`): `tsum_two_var_rajat_rahul`,
  `tsum_two_var_rajat_rahul_a_zero`,
  `counterexample_two_var_rajat_rahul_without_norm_a_lt_one`.
* `\label{Gupta Kumar Extension}` (`main.tex:317`): `tsum_gupta_kumar_extension`,
  `tsum_gupta_kumar_extension_gamma`.
* `\label{Uchimura generalization_2 variable}` (`main.tex:370`): `tsum_uchimura_two_var`,
  `tsum_uchimura_two_var_gamma`.
* `\label{Chu-Vandermonde}` (`main.tex:754`): `sum_choose_mul_choose_eq_choose_add_sub_one`.

## Formalization notes

* `\label{2-var of RR}` (`main.tex:310`) omits the convergence condition $\lVert a \rVert < 1$
  (and $a \ne 0$ for the quotient $b / a$ in the summand). At $q = 1 / 2$, $a = 3$, $b = 0$,
  $c = 0$, $\alpha = 1$, the left-hand series diverges while the right-hand side is nonzero,
  witnessed by `counterexample_two_var_rajat_rahul_without_norm_a_lt_one`.
* `\label{General F function}` (`main.tex:292`) and `\label{Rajat Rahul Generalization}`
  (`main.tex:303`) require $a \ne 0$, $b \ne 0$, and $d q^k \ne 1$ for all $k \in \mathbb{N}$;
  `\label{Gupta Kumar Extension}` (`main.tex:317`) requires $a \ne 0$ and $q \ne 0$.
-/

@[expose] public section

namespace Papers.arxiv_2405_01877

/-! ### Complex Gamma-binomial bridge -/

section GammaBinomial

/-- Complex binomial coefficient defined as a quotient of Gamma functions:
$\binom{\alpha}{\beta}_{\Gamma} = \Gamma(\alpha + 1) / (\Gamma(\beta + 1)\,\Gamma(\alpha - \beta
+ 1))$. -/
noncomputable def complexGammaChoose (α β : ℂ) : ℂ :=
  Complex.Gamma (α + 1) / (Complex.Gamma (β + 1) * Complex.Gamma (α - β + 1))

/-- Defining quotient formula for `complexGammaChoose`. -/
theorem complexGammaChoose_def (α β : ℂ) :
    complexGammaChoose α β =
      Complex.Gamma (α + 1) / (Complex.Gamma (β + 1) * Complex.Gamma (α - β + 1)) :=
  rfl

private lemma gamma_add_one_ne_zero {α : ℂ} (hα : ∀ k : ℕ, α ≠ -((k + 1 : ℕ) : ℂ)) :
    Complex.Gamma (α + 1) ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm ↦ hα m (by push_cast; linear_combination hm)

private lemma ringChoose_succ_eq (α : ℂ) (n : ℕ) :
    Ring.choose α (n + 1) = Ring.choose α n * (α - (n : ℂ)) / ((n + 1 : ℕ) : ℂ) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose α (n + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose α n
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, pow_zero, pow_one, mul_comm, h2] at h1
  simp only [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  apply eq_div_of_mul_eq hn1
  apply mul_left_cancel₀ hfac
  push_cast at hn1 ⊢
  linear_combination h1.symm

/-- For $\alpha \in \mathbb{C} \setminus \{-1, -2, \dots\}$ and $n \in \mathbb{N}$, the
Gamma-quotient binomial coefficient `complexGammaChoose α n` equals `Ring.choose α n`. -/
theorem complexGammaChoose_natCast {α : ℂ} (hα : ∀ k : ℕ, α ≠ -((k + 1 : ℕ) : ℂ)) (n : ℕ) :
    complexGammaChoose α (n : ℂ) = Ring.choose α n := by
  induction n with
  | zero =>
    rw [complexGammaChoose_def, Nat.cast_zero, zero_add, sub_zero, Complex.Gamma_one, one_mul,
      div_self (gamma_add_one_ne_zero hα), Ring.choose_zero_right]
  | succ n ih =>
    rw [ringChoose_succ_eq, ← ih, complexGammaChoose_def, complexGammaChoose_def]
    have hgn : Complex.Gamma ((n : ℂ) + 1) ≠ 0 := by
      rw [Complex.Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hgn1 : Complex.Gamma (((n + 1 : ℕ) : ℂ) + 1) =
        ((n + 1 : ℕ) : ℂ) * Complex.Gamma ((n : ℂ) + 1) := by
      rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial, Nat.factorial_succ,
        Nat.cast_mul]
    by_cases hsub : α - (n : ℂ) = 0
    · have harg : α - ((n + 1 : ℕ) : ℂ) + 1 = 0 := by
        rw [sub_eq_zero.mp hsub]; push_cast; ring
      rw [harg, Complex.Gamma_zero, mul_zero, div_zero, hsub, mul_zero, zero_div]
    · have hrec : Complex.Gamma (α - (n : ℂ) + 1) =
          (α - (n : ℂ)) * Complex.Gamma (α - ((n + 1 : ℕ) : ℂ) + 1) := by
        have harg : α - (n : ℂ) + 1 = (α - ((n + 1 : ℕ) : ℂ) + 1) + 1 := by push_cast; ring
        have hne : α - ((n + 1 : ℕ) : ℂ) + 1 ≠ 0 := fun h0 ↦
          hsub (by push_cast at h0; linear_combination h0)
        rw [harg, Complex.Gamma_add_one _ hne]
        congr 1; push_cast; ring
      by_cases hg0 : Complex.Gamma (α - ((n + 1 : ℕ) : ℂ) + 1) = 0
      · rw [hg0, mul_zero] at hrec; rw [hg0, hrec]; simp
      · rw [hgn1, hrec]; field_simp [hgn, hn1, hsub, hg0]

/-- Symmetry of the Gamma-quotient binomial coefficient in the upper argument $\alpha + n - 1$:
for $\alpha \in \mathbb{C} \setminus \{-1, -2, \dots\}$ and $1 \le n$,
`complexGammaChoose (α + n - 1) α = Ring.choose (α + n - 1) (n - 1)`. -/
theorem complexGammaChoose_add_sub_one_right {α : ℂ} (hα : ∀ k : ℕ, α ≠ -((k + 1 : ℕ) : ℂ))
    {n : ℕ} (hn : 1 ≤ n) :
    complexGammaChoose (α + (n : ℂ) - 1) α = Ring.choose (α + (n : ℂ) - 1) (n - 1) := by
  have hα' : ∀ k : ℕ, α + (n : ℂ) - 1 ≠ -((k + 1 : ℕ) : ℂ) := fun k hk ↦
    hα (k + n - 1) (by
      rw [show (k + n - 1 + 1 : ℕ) = k + n by omega]; push_cast at hk ⊢; linear_combination hk)
  rw [← complexGammaChoose_natCast hα' (n - 1), complexGammaChoose_def, complexGammaChoose_def,
    Nat.cast_sub hn, Nat.cast_one]
  congr 1; rw [mul_comm]; congr 2 <;> ring

/-- Equivalence between `Ring.choose (α + j - 1) j` and `Ring.multichoose α j` on $\mathbb{C}$. -/
theorem ringChoose_add_sub_one_eq_multichoose (α : ℂ) (j : ℕ) :
    Ring.choose (α + (j : ℂ) - 1) j = Ring.multichoose α j :=
  (Ring.multichoose_eq α j).symm

/-- Complex binomial power series in `Ring.choose` form: for $\alpha, z \in \mathbb{C}$ with
$\lVert z \rVert < 1$, $\sum_{j = 0}^\infty \binom{\alpha + j - 1}{j} z^j = (1 - z)^{-\alpha}$. -/
theorem hasSum_ringChoose_mul_pow (α : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ Ring.choose (α + (j : ℂ) - 1) j * z ^ j) (1 / (1 - z) ^ α) :=
  (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := α) hz).congr_fun
    fun j ↦ by rw [ringChoose_add_sub_one_eq_multichoose]

private lemma complexGammaChoose_add_nat_right {α : ℂ} (hα : ∀ k : ℕ, α ≠ -((k + 1 : ℕ) : ℂ))
    (n : ℕ) : complexGammaChoose (α + (n : ℂ)) α = Ring.choose (α + (n : ℂ)) n := by
  have hg := complexGammaChoose_add_sub_one_right hα (n := n + 1) (Nat.succ_pos n)
  rwa [Nat.add_sub_cancel, show α + ((n + 1 : ℕ) : ℂ) - 1 = α + (n : ℂ) by push_cast; ring] at hg

end GammaBinomial

/-! ### Finite $q$-binomial identity and inner ${}_2\phi_1$ transformation -/

section FiniteAndInnerQSeries

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

/-- Finite commutative-ring $q$-binomial expansion of $(u; q)_N$ in terms of shifted bases
$(d q^k; q)_{N - k}$:
$(u; q)_N = \sum_{k = 0}^N \binom{N}{k}_q \left(\prod_{j = 0}^{k - 1} (d q^j - u)\right)
(d q^k; q)_{N - k} q^{\binom{k}{2}}$. -/
theorem qPochhammer_eq_sum_qBinom_mul_prod_sub {R : Type*} [CommRing R] (u d q : R) (N : ℕ) :
    TauCeti.qPochhammer u q N =
      ∑ k ∈ Finset.range (N + 1),
        QAnalogue.qBinom q N k * (∏ j ∈ Finset.range k, (d * q ^ j - u)) *
          TauCeti.qPochhammer (d * q ^ k) q (N - k) * q ^ (k.choose 2) := by
  induction N generalizing d with
  | zero => simp
  | succ N ih =>
    let P : R → ℕ → R := fun w k ↦ ∏ j ∈ Finset.range k, (w * q ^ j - u)
    have hsplit :
        (∑ k ∈ Finset.range (N + 2),
            QAnalogue.qBinom q (N + 1) k * P d k *
              TauCeti.qPochhammer (d * q ^ k) q (N + 1 - k) * q ^ (k.choose 2)) =
          (TauCeti.qPochhammer d q (N + 1) +
            ∑ k ∈ Finset.range (N + 1),
              QAnalogue.qBinom q N (k + 1) * P d (k + 1) *
                TauCeti.qPochhammer (d * q ^ (k + 1)) q (N - k) * q ^ ((k + 1).choose 2)) +
          ∑ k ∈ Finset.range (N + 1),
            q ^ (N - k) * QAnalogue.qBinom q N k * P d (k + 1) *
              TauCeti.qPochhammer (d * q ^ (k + 1)) q (N - k) * q ^ ((k + 1).choose 2) := by
      rw [Finset.sum_range_succ' _ (N + 1)]
      simp only [QAnalogue.qBinom_zero_right, pow_zero, mul_one, one_mul, Nat.sub_zero,
        Nat.choose_zero_succ, Finset.prod_range_zero, P]
      rw [add_assoc, add_comm (TauCeti.qPochhammer d q (N + 1)), ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ, QAnalogue.qBinom_succ_succ']; ring
    have hfirst :
        TauCeti.qPochhammer d q (N + 1) +
          (∑ k ∈ Finset.range (N + 1),
            QAnalogue.qBinom q N (k + 1) * P d (k + 1) *
              TauCeti.qPochhammer (d * q ^ (k + 1)) q (N - k) * q ^ ((k + 1).choose 2)) =
          (1 - d * q ^ N) * TauCeti.qPochhammer u q N := by
      rw [Finset.sum_range_succ _ N, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self N),
        zero_mul, zero_mul, zero_mul, add_zero, ih d, Finset.mul_sum, Finset.sum_range_succ' _ N]
      simp only [QAnalogue.qBinom_zero_right, pow_zero, mul_one, one_mul, Nat.sub_zero,
        Nat.choose_zero_succ, Finset.prod_range_zero, P]
      rw [add_comm (TauCeti.qPochhammer d q (N + 1)), TauCeti.qPochhammer_succ d q N,
        mul_comm (TauCeti.qPochhammer d q N)]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : k + 1 ≤ N := Finset.mem_range.mp hk
      have hqN : d * q ^ (k + 1) * q ^ (N - (k + 1)) = d * q ^ N := by
        rw [mul_assoc, ← pow_add, show k + 1 + (N - (k + 1)) = N by omega]
      rw [show N - k = (N - (k + 1)) + 1 by omega, TauCeti.qPochhammer_succ, hqN]; ring
    have hsecond :
        (∑ k ∈ Finset.range (N + 1),
            q ^ (N - k) * QAnalogue.qBinom q N k * P d (k + 1) *
              TauCeti.qPochhammer (d * q ^ (k + 1)) q (N - k) * q ^ ((k + 1).choose 2)) =
          q ^ N * (d - u) * TauCeti.qPochhammer u q N := by
      rw [ih (d * q), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hP : P d (k + 1) = (d - u) * P (d * q) k := by
        dsimp only [P]
        rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
        congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ', ← mul_assoc]
      have hqexp : q ^ (N - k) * q ^ ((k + 1).choose 2) = q ^ N * q ^ (k.choose 2) := by
        rw [choose_two_succ, pow_add q (k.choose 2) k, ← mul_assoc, mul_comm (q ^ (N - k)),
          mul_assoc, ← pow_add, Nat.sub_add_cancel hkN, mul_comm]
      have hdq : d * q ^ (k + 1) = d * q * q ^ k := by rw [pow_succ', ← mul_assoc]
      calc q ^ (N - k) * QAnalogue.qBinom q N k * P d (k + 1) *
              TauCeti.qPochhammer (d * q ^ (k + 1)) q (N - k) * q ^ ((k + 1).choose 2)
          = (q ^ (N - k) * q ^ ((k + 1).choose 2)) *
              (QAnalogue.qBinom q N k * P d (k + 1) *
                TauCeti.qPochhammer (d * q ^ (k + 1)) q (N - k)) := by ring
        _ = (q ^ N * q ^ (k.choose 2)) *
              (QAnalogue.qBinom q N k * ((d - u) * P (d * q) k) *
                TauCeti.qPochhammer (d * q * q ^ k) q (N - k)) := by rw [hqexp, hP, hdq]
        _ = _ := by dsimp only [P]; ring
    rw [hsplit, hfirst, hsecond, TauCeti.qPochhammer_succ]; ring

private lemma norm_mul_pow_le {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) : ‖a * q ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)

private lemma norm_inv_qPochhammer_le {d q : ℂ} (hq : ‖q‖ < 1) (hd : ∀ k : ℕ, d * q ^ k ≠ 1)
    (n : ℕ) :
    ‖(TauCeti.qPochhammer d q n)⁻¹‖ ≤
      (1 + ‖d‖) * Real.exp (‖d‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf d q‖ := by
  have hd_inf := TauCeti.qPochhammerInf_ne_zero hq hd
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq d n
  have hinv : (TauCeti.qPochhammer d q n)⁻¹ =
      TauCeti.qPochhammerInf (d * q ^ n) q / TauCeti.qPochhammerInf d q := by
    rw [hfac]
    field_simp [left_ne_zero_of_mul (hfac ▸ hd_inf), right_ne_zero_of_mul (hfac ▸ hd_inf)]
  rw [hinv, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : ‖1 - d * q ^ n‖ ≤ 1 + ‖d‖ :=
    (norm_sub_le (1 : ℂ) (d * q ^ n)).trans (by rw [norm_one]; linarith [norm_mul_pow_le hq d n])
  have h2 : ‖q‖ * ‖d * q ^ n‖ / (1 - ‖q‖) ≤ ‖d‖ / (1 - ‖q‖) :=
    div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (norm_nonneg _) hq.le).trans (norm_mul_pow_le hq d n))
      (sub_pos.mpr hq).le
  exact (TauCeti.norm_qPochhammerInf_le hq (d * q ^ n)).trans
    (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by positivity))

private lemma q_mul_pow_ne_one {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : q * q ^ k ≠ 1 := fun h ↦ by
  have hlt : ‖q * q ^ k‖ < 1 := by
    rw [← pow_succ', norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma one_sub_pow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) : 1 - q ^ (k + 1) ≠ 0 :=
  fun h ↦ q_mul_pow_ne_one hq k (by rw [← pow_succ']; exact (sub_eq_zero.mp h).symm)

private lemma summable_norm_pow_choose_two_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖q‖ ^ (k.choose 2) * ‖z‖ ^ k := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((QCalculus.summable_norm_euler_qPochhammerInf hq z).mul_left (Real.exp (‖q‖ / (1 - ‖q‖))))
  have hne : ‖TauCeti.qPochhammer q q k‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k)
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hle := mul_le_mul_of_nonneg_right (QCalculus.norm_qPochhammer_le_exp q hq k)
    (div_nonneg (by positivity : 0 ≤ ‖q‖ ^ k.choose 2 * ‖z‖ ^ k)
      (norm_nonneg (TauCeti.qPochhammer q q k)))
  rwa [mul_div_cancel₀ _ hne] at hle

private lemma qBinom_add_eq_qPochhammer_div {q : ℂ} (hq : ‖q‖ < 1) (k m : ℕ) :
    QAnalogue.qBinom q (k + m) k =
      TauCeti.qPochhammer (q ^ (k + 1)) q m / TauCeti.qPochhammer q q m := by
  rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_right k m),
    Nat.add_sub_cancel_left, TauCeti.qPochhammer_add q q k m, ← pow_succ' q k]
  field_simp [QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k,
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m]

private lemma prod_sub_eq_neg_pow_mul_qPochhammer {u d q : ℂ} (hu : u ≠ 0) (k : ℕ) :
    (∏ j ∈ Finset.range k, (d * q ^ j - u)) = (-u) ^ k * TauCeti.qPochhammer (d / u) q k := by
  have hc : (-u) ^ k = ∏ _j ∈ Finset.range k, (-u) := by simp
  rw [TauCeti.qPochhammer_def, hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; field_simp [hu]; ring

/-- Convergent inner ${}_2\phi_1$ transformation over $\mathbb{C}$: for $\lVert q \rVert < 1$,
$\lVert x \rVert < 1$, $u \ne 0$, and $d q^k \ne 1$ for all $k \in \mathbb{N}$,
$\sum_{n = 0}^\infty \frac{(u; q)_n}{(d; q)_n} x^n =
\sum_{k = 0}^\infty \frac{(d / u; q)_k (-u x)^k q^{\binom{k}{2}}}{(d; q)_k (x; q)_{k + 1}}$. -/
theorem tsum_qPochhammer_div_mul_pow {u d q x : ℂ} (hq : ‖q‖ < 1) (hx : ‖x‖ < 1)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) (hu : u ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer u q n / TauCeti.qPochhammer d q n * x ^ n) =
      ∑' k : ℕ, TauCeti.qPochhammer (d / u) q k * (-u * x) ^ k * q ^ (k.choose 2) /
        (TauCeti.qPochhammer d q k * TauCeti.qPochhammer x q (k + 1)) := by
  let G : ℕ → ℕ → ℂ := fun n k ↦
    QAnalogue.qBinom q n k * TauCeti.qPochhammer (d / u) q k * (-u) ^ k * q ^ (k.choose 2) /
      TauCeti.qPochhammer d q k * x ^ n
  have hG_lt : ∀ {n k : ℕ}, n < k → G n k = 0 := fun h ↦ by
    simp [G, QAnalogue.qBinom_eq_zero_of_lt q h]
  have hG_add : ∀ k m : ℕ, G (m + k) k =
      (TauCeti.qPochhammer (d / u) q k * (-u * x) ^ k * q ^ (k.choose 2) /
        TauCeti.qPochhammer d q k) *
      (TauCeti.qPochhammer (q ^ (k + 1)) q m / TauCeti.qPochhammer q q m * x ^ m) := fun k m ↦ by
    dsimp only [G]; rw [add_comm m k, qBinom_add_eq_qPochhammer_div hq k m, pow_add, mul_pow]; ring
  have hG_sum : Summable (Function.uncurry G) := by
    let Cq : ℝ := Real.exp (1 / (1 - ‖q‖)) *
      ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf q q‖)
    let Cd : ℝ := Real.exp (‖d / u‖ / (1 - ‖q‖)) *
      ((1 + ‖d‖) * Real.exp (‖d‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf d q‖)
    let A : ℕ → ℝ := fun k ↦ Cd * (‖q‖ ^ (k.choose 2) * ‖-u * x‖ ^ k)
    let B : ℕ → ℝ := fun m ↦ Cq * ‖x‖ ^ m
    have hA_sum : Summable A := (summable_norm_pow_choose_two_mul_pow hq (-u * x)).mul_left Cd
    have hB_sum : Summable B := (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_left Cq
    have hterm_le : ∀ k m : ℕ, ‖G (m + k) k‖ ≤ A k * B m := fun k m ↦ by
      rw [hG_add k m, norm_mul]
      have h1 : ‖TauCeti.qPochhammer (d / u) q k * (-u * x) ^ k * q ^ (k.choose 2) /
          TauCeti.qPochhammer d q k‖ ≤ A k := by
        rw [div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
        have hdu := QCalculus.norm_qPochhammer_le_exp (d / u) hq k
        have hd_inv := norm_inv_qPochhammer_le hq hd k
        calc ‖TauCeti.qPochhammer (d / u) q k‖ * ‖-u * x‖ ^ k * ‖q‖ ^ k.choose 2 *
                ‖(TauCeti.qPochhammer d q k)⁻¹‖
            = (‖TauCeti.qPochhammer (d / u) q k‖ * ‖(TauCeti.qPochhammer d q k)⁻¹‖) *
                (‖q‖ ^ k.choose 2 * ‖-u * x‖ ^ k) := by ring
          _ ≤ Cd * (‖q‖ ^ k.choose 2 * ‖-u * x‖ ^ k) := by dsimp only [Cd]; gcongr
      have h2 : ‖TauCeti.qPochhammer (q ^ (k + 1)) q m / TauCeti.qPochhammer q q m * x ^ m‖ ≤
          B m := by
        rw [norm_mul, div_eq_mul_inv, norm_mul, norm_pow]
        have hqk : ‖TauCeti.qPochhammer (q ^ (k + 1)) q m‖ ≤ Real.exp (1 / (1 - ‖q‖)) :=
          (QCalculus.norm_qPochhammer_le_exp (q ^ (k + 1)) hq m).trans <|
            Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
              (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le) (sub_pos.mpr hq).le
        have hq_inv := norm_inv_qPochhammer_le hq (q_mul_pow_ne_one hq) m
        dsimp only [B, Cq]; gcongr
      exact mul_le_mul h1 h2 (norm_nonneg _)
        (by have hCd : 0 ≤ Cd := by positivity
            dsimp only [A]; positivity)
    have hsk_all : ∀ k : ℕ, Summable fun n ↦ ‖G n k‖ := fun k ↦ by
      rw [← summable_nat_add_iff k]
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le k) (hB_sum.mul_left (A k))
    have hswap : Summable fun p : ℕ × ℕ ↦ ‖G p.2 p.1‖ := by
      rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
      refine ⟨hsk_all, Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (hA_sum.mul_right (∑' m, B m))⟩
      have hzero : (∑ i ∈ Finset.range k, ‖G i k‖) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hG_lt (Finset.mem_range.mp hi), norm_zero]
      rw [← (hsk_all k).sum_add_tsum_nat_add k, hzero, zero_add]
      exact (((summable_nat_add_iff k).mpr (hsk_all k)).tsum_le_tsum (hterm_le k)
        (hB_sum.mul_left (A k))).trans_eq tsum_mul_left
    exact hswap.prod_symm.of_norm
  have hrow : ∀ n : ℕ, (∑' k : ℕ, G n k) =
      TauCeti.qPochhammer u q n / TauCeti.qPochhammer d q n * x ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦
      hG_lt (by rw [Finset.mem_range] at hk; omega)]
    have hdn : TauCeti.qPochhammer d q n ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hd k
    rw [qPochhammer_eq_sum_qBinom_mul_prod_sub u d q n, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hdk : TauCeti.qPochhammer d q k ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hd j
    have hadd : TauCeti.qPochhammer d q n =
        TauCeti.qPochhammer d q k * TauCeti.qPochhammer (d * q ^ k) q (n - k) := by
      rw [← TauCeti.qPochhammer_add, Nat.add_sub_cancel' hkn]
    have hdnk : TauCeti.qPochhammer (d * q ^ k) q (n - k) ≠ 0 :=
      right_ne_zero_of_mul (hadd ▸ hdn)
    dsimp only [G]; rw [prod_sub_eq_neg_pow_mul_qPochhammer hu k, hadd]; field_simp [hdk, hdnk]
  have hcol : ∀ k : ℕ, (∑' n : ℕ, G n k) =
      TauCeti.qPochhammer (d / u) q k * (-u * x) ^ k * q ^ (k.choose 2) /
        (TauCeti.qPochhammer d q k * TauCeti.qPochhammer x q (k + 1)) := fun k ↦ by
    have hsk : Summable fun n : ℕ ↦ G n k := hG_sum.prod_symm.prod_factor k
    have hzero : (∑ i ∈ Finset.range k, G i k) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hG_lt (Finset.mem_range.mp hi)
    rw [← hsk.sum_add_tsum_nat_add k, hzero, zero_add]
    simp_rw [hG_add k]
    rw [tsum_mul_left, QCalculus.tsum_qBinomial_pow (k + 1) hq hx]; ring
  rw [← tsum_congr hrow, ← hG_sum.tsum_comm, tsum_congr hcol]

end FiniteAndInnerQSeries

/-! ### General analytic $q$-series identity and binomial specialization -/

section GeneralIdentity

private lemma summable_norm_of_hasSum_disk {f : ℂ → ℂ} {lam : ℕ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun j : ℕ ↦ lam j * z ^ j) (f z))
    {c : ℂ} (hc : ‖c‖ < 1) :
    Summable fun j : ℕ ↦ ‖lam j * c ^ j‖ := by
  let r : ℝ := (‖c‖ + 1) / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg c]
  have hcr : ‖c‖ < r := by dsimp only [r]; linarith
  have hw : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; dsimp only [r]; linarith
  have hlim : Filter.Tendsto (fun j : ℕ ↦ ‖lam j * (r : ℂ) ^ j‖) Filter.atTop (nhds 0) := by
    simpa using (hf (r : ℂ) hw).summable.tendsto_atTop_zero.norm
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg c) hr_pos.le)
      ((div_lt_one hr_pos).mpr hcr)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with j hj
  rw [norm_norm, norm_mul, norm_pow, div_pow]
  have hrj : 0 < r ^ j := pow_pos hr_pos j
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hj
  calc ‖lam j‖ * ‖c‖ ^ j
      = (‖lam j‖ * r ^ j) * (‖c‖ ^ j / r ^ j) := by field_simp [hrj.ne']
    _ ≤ 1 * (‖c‖ ^ j / r ^ j) := mul_le_mul_of_nonneg_right hj.le (by positivity)
    _ = ‖c‖ ^ j / r ^ j := one_mul _

private lemma summable_norm_qPochhammer_div_mul_pow (u : ℂ) {a d q : ℂ} (hq : ‖q‖ < 1)
    (ha : ‖a‖ < 1) (hd : ∀ k : ℕ, d * q ^ k ≠ 1) :
    Summable fun n : ℕ ↦ ‖TauCeti.qPochhammer u q n * a ^ n / TauCeti.qPochhammer d q n‖ := by
  let C : ℝ := Real.exp (‖u‖ / (1 - ‖q‖)) *
    ((1 + ‖d‖) * Real.exp (‖d‖ / (1 - ‖q‖)) / ‖TauCeti.qPochhammerInf d q‖)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left C)
  rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  have h1 := QCalculus.norm_qPochhammer_le_exp u hq n
  have h2 := norm_inv_qPochhammer_le hq hd n
  calc ‖TauCeti.qPochhammer u q n‖ * ‖a‖ ^ n * ‖(TauCeti.qPochhammer d q n)⁻¹‖
      = (‖TauCeti.qPochhammer u q n‖ * ‖(TauCeti.qPochhammer d q n)⁻¹‖) * ‖a‖ ^ n := by ring
    _ ≤ C * ‖a‖ ^ n := by dsimp only [C]; gcongr

private lemma tsum_mul_f_interchange {w : ℕ → ℂ} {c q : ℂ} {f : ℂ → ℂ} {lam : ℕ → ℂ}
    (hq : ‖q‖ < 1) (hc : ‖c‖ < 1) (hw : Summable fun n ↦ ‖w n‖)
    (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun j : ℕ ↦ lam j * z ^ j) (f z)) :
    (∑' n : ℕ, w n * f (c * q ^ n)) =
      ∑' j : ℕ, lam j * c ^ j * ∑' n : ℕ, w n * (q ^ j) ^ n := by
  let K : ℕ → ℕ → ℂ := fun n j ↦ w n * (lam j * (c * q ^ n) ^ j)
  have hK_sum : Summable (Function.uncurry K) := by
    have hprod := hw.mul_of_nonneg (summable_norm_of_hasSum_disk hf hc)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm_bounded hprod fun p ↦ ?_
    dsimp only [Function.uncurry, K]
    rw [mul_pow, ← pow_mul, ← mul_assoc (lam p.2), norm_mul, norm_mul, norm_pow]
    calc ‖w p.1‖ * (‖lam p.2 * c ^ p.2‖ * ‖q‖ ^ (p.1 * p.2))
        = (‖w p.1‖ * ‖lam p.2 * c ^ p.2‖) * ‖q‖ ^ (p.1 * p.2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
  have hrow : ∀ n : ℕ, (∑' j : ℕ, K n j) = w n * f (c * q ^ n) := fun n ↦ by
    dsimp only [K]; rw [tsum_mul_left, (hf _ ((norm_mul_pow_le hq c n).trans_lt hc)).tsum_eq]
  have hcol : ∀ j : ℕ, (∑' n : ℕ, K n j) =
      lam j * c ^ j * ∑' n : ℕ, w n * (q ^ j) ^ n := fun j ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [K]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n j]; ring
  rw [← tsum_congr hrow, ← hK_sum.tsum_comm, tsum_congr hcol]

private lemma tsum_general_f_interchange {u a c d q : ℂ} {f : ℂ → ℂ} {lam : ℕ → ℂ}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hc : ‖c‖ < 1) (hd : ∀ k : ℕ, d * q ^ k ≠ 1)
    (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun j : ℕ ↦ lam j * z ^ j) (f z)) :
    (∑' n : ℕ, TauCeti.qPochhammer u q n * a ^ n / TauCeti.qPochhammer d q n * f (c * q ^ n)) =
      ∑' j : ℕ, lam j * c ^ j *
        ∑' n : ℕ, TauCeti.qPochhammer u q n / TauCeti.qPochhammer d q n * (a * q ^ j) ^ n := by
  rw [tsum_mul_f_interchange hq hc (summable_norm_qPochhammer_div_mul_pow u hq ha hd) hf]
  refine tsum_congr fun j ↦ congrArg _ (tsum_congr fun n ↦ by rw [mul_pow]; ring)

/-- General analytic $q$-series transformation identity: for $\lVert q \rVert < 1$,
$\lVert a \rVert < 1$, $a \ne 0$, $b \ne 0$, $\lVert c \rVert < 1$, $d q^k \ne 1$ for all
$k \in \mathbb{N}$, and $f(z) = \sum_{j = 0}^\infty \lambda_j z^j$ on the open unit disk
$\lVert z \rVert < 1$,
$\sum_{n = 0}^\infty \frac{(b / a; q)_n a^n}{(d; q)_n} f(c q^n) =
\sum_{j = 0}^\infty \lambda_j c^j \sum_{n = 0}^\infty
\frac{(a d / b; q)_n (-b)^n q^{\binom{n}{2} + j n}}{(d; q)_n (a q^j; q)_{n + 1}}$. -/
theorem tsum_general_f_identity {a b c d q : ℂ} {f : ℂ → ℂ} {lam : ℕ → ℂ}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc : ‖c‖ < 1)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1)
    (hf : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun j : ℕ ↦ lam j * z ^ j) (f z)) :
    (∑' n : ℕ, TauCeti.qPochhammer (b / a) q n * a ^ n / TauCeti.qPochhammer d q n *
        f (c * q ^ n)) =
      ∑' j : ℕ, lam j * c ^ j *
        ∑' n : ℕ, TauCeti.qPochhammer (a * d / b) q n * (-b) ^ n * q ^ (n.choose 2 + j * n) /
          (TauCeti.qPochhammer d q n * TauCeti.qPochhammer (a * q ^ j) q (n + 1)) := by
  rw [tsum_general_f_interchange hq ha hc hd hf]
  refine tsum_congr fun j ↦ congrArg _ ?_
  rw [tsum_qPochhammer_div_mul_pow hq ((norm_mul_pow_le hq a j).trans_lt ha) hd
    (div_ne_zero hb0 ha0)]
  refine tsum_congr fun n ↦ ?_
  rw [show d / (b / a) = a * d / b by field_simp [ha0, hb0],
    show -(b / a) * (a * q ^ j) = -b * q ^ j by field_simp [ha0],
    mul_pow, ← pow_mul, pow_add q (n.choose 2) (j * n)]
  ring

/-- Complex-exponent binomial specialization of the general $q$-series identity: for
$\lVert q \rVert < 1$, $\lVert a \rVert < 1$, $a \ne 0$, $b \ne 0$, $\lVert c \rVert < 1$,
$d q^k \ne 1$ for all $k \in \mathbb{N}$, and $\alpha \in \mathbb{C}$,
$\sum_{n = 0}^\infty \frac{(b / a; q)_n a^n}{(1 - c q^n)^\alpha (d; q)_n} =
\sum_{j = 0}^\infty c^j \binom{\alpha + j - 1}{j} \sum_{n = 0}^\infty
\frac{(a d / b; q)_n (-b)^n q^{\binom{n}{2} + j n}}{(d; q)_n (a q^j; q)_{n + 1}}$. -/
theorem tsum_rajat_rahul_generalization {a b c d q α : ℂ}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc : ‖c‖ < 1)
    (hd : ∀ k : ℕ, d * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (b / a) q n * a ^ n /
        ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer d q n)) =
      ∑' j : ℕ, c ^ j * Ring.choose (α + (j : ℂ) - 1) j *
        ∑' n : ℕ, TauCeti.qPochhammer (a * d / b) q n * (-b) ^ n * q ^ (n.choose 2 + j * n) /
          (TauCeti.qPochhammer d q n * TauCeti.qPochhammer (a * q ^ j) q (n + 1)) := by
  have h := tsum_general_f_identity (f := fun z ↦ 1 / (1 - z) ^ α)
    (lam := fun j ↦ Ring.choose (α + (j : ℂ) - 1) j) hq ha ha0 hb0 hc hd
    (fun _ hz ↦ hasSum_ringChoose_mul_pow α hz)
  have hlhs : (∑' n : ℕ, TauCeti.qPochhammer (b / a) q n * a ^ n /
        ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer d q n)) =
      ∑' n : ℕ, TauCeti.qPochhammer (b / a) q n * a ^ n / TauCeti.qPochhammer d q n *
        (1 / (1 - c * q ^ n) ^ α) := tsum_congr fun _ ↦ by ring
  rw [hlhs, h]; exact tsum_congr fun _ ↦ by ring

end GeneralIdentity

/-! ### Two-variable Gupta--Kumar and Uchimura--Dilcher corollaries -/

section Corollaries

/-- Two-variable generalization of the Gupta--Kumar identity: for $\lVert q \rVert < 1$,
$\lVert a \rVert < 1$, $a \ne 0$, $\lVert c \rVert < 1$, and $b, \alpha \in \mathbb{C}$,
$\sum_{n = 0}^\infty \frac{(b / a; q)_n a^n}{(1 - c q^n)^\alpha (q; q)_n} =
\sum_{n = 0}^\infty c^n \binom{\alpha + n - 1}{n} \frac{(b q^n; q)_\infty}{(a q^n; q)_\infty}$. -/
theorem tsum_two_var_rajat_rahul {a b c q α : ℂ}
    (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (ha0 : a ≠ 0) (hc : ‖c‖ < 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (b / a) q n * a ^ n /
        ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, c ^ n * Ring.choose (α + (n : ℂ) - 1) n *
        (TauCeti.qPochhammerInf (b * q ^ n) q / TauCeti.qPochhammerInf (a * q ^ n) q) := by
  have hlhs : (∑' n : ℕ, TauCeti.qPochhammer (b / a) q n * a ^ n /
        ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, TauCeti.qPochhammer (b / a) q n * a ^ n / TauCeti.qPochhammer q q n *
        (1 / (1 - c * q ^ n) ^ α) := tsum_congr fun _ ↦ by ring
  rw [hlhs, tsum_general_f_interchange (f := fun z ↦ 1 / (1 - z) ^ α)
    (lam := fun j ↦ Ring.choose (α + (j : ℂ) - 1) j) hq ha hc (q_mul_pow_ne_one hq)
    (fun _ hz ↦ hasSum_ringChoose_mul_pow α hz)]
  refine tsum_congr fun n ↦ ?_
  rw [QCalculus.tsum_qBinomial (b / a) hq ((norm_mul_pow_le hq a n).trans_lt ha),
    show b / a * (a * q ^ n) = b * q ^ n by field_simp [ha0]]
  ring

/-- Limiting $a \to 0$ form of the two-variable Gupta--Kumar identity: for $\lVert q \rVert < 1$,
$\lVert c \rVert < 1$, and $b, \alpha \in \mathbb{C}$,
$\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n}{2}} b^n}{(1 - c q^n)^\alpha (q; q)_n} =
\sum_{n = 0}^\infty c^n \binom{\alpha + n - 1}{n} (b q^n; q)_\infty$. -/
theorem tsum_two_var_rajat_rahul_a_zero {b c q α : ℂ} (hq : ‖q‖ < 1) (hc : ‖c‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * b ^ n /
        ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, c ^ n * Ring.choose (α + (n : ℂ) - 1) n *
        TauCeti.qPochhammerInf (b * q ^ n) q := by
  have hlhs : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * b ^ n /
        ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer q q n)) =
      ∑' n : ℕ, ((-1 : ℂ) ^ n * q ^ (n.choose 2) * b ^ n / TauCeti.qPochhammer q q n) *
        (1 / (1 - c * q ^ n) ^ α) := tsum_congr fun _ ↦ by ring
  rw [hlhs, tsum_mul_f_interchange (f := fun z ↦ 1 / (1 - z) ^ α)
    (lam := fun j ↦ Ring.choose (α + (j : ℂ) - 1) j) hq hc
    (QCalculus.summable_norm_euler_qPochhammerInf hq b)
    (fun _ hz ↦ hasSum_ringChoose_mul_pow α hz)]
  refine tsum_congr fun j ↦ ?_
  have hinner : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n.choose 2) * b ^ n /
        TauCeti.qPochhammer q q n * (q ^ j) ^ n) = TauCeti.qPochhammerInf (b * q ^ j) q := by
    rw [← QCalculus.tsum_euler_qPochhammerInf hq (b * q ^ j)]
    exact tsum_congr fun n ↦ by rw [mul_pow]; ring
  rw [hinner]; ring

/-- Counterexample showing that the hypothesis $\lVert a \rVert < 1$ cannot be omitted from the
two-variable Gupta--Kumar identity: at $q = 1 / 2$, $a = 3$, $b = 0$, $c = 0$, $\alpha = 1$,
the hypotheses $\lVert q \rVert < 1$, $\lVert c \rVert < 1$, and $a \ne 0$ all hold, yet the
left-hand series is not summable, the right-hand sum is nonzero, and the two `tsum`s disagree. -/
theorem counterexample_two_var_rajat_rahul_without_norm_a_lt_one :
    let q : ℂ := 1 / 2
    let a : ℂ := 3
    let b : ℂ := 0
    let c : ℂ := 0
    let α : ℂ := 1
    ‖q‖ < 1 ∧ ‖c‖ < 1 ∧ a ≠ 0 ∧
      (¬ Summable fun n : ℕ ↦ TauCeti.qPochhammer (b / a) q n * a ^ n /
          ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer q q n)) ∧
      (∑' n : ℕ, c ^ n * Ring.choose (α + (n : ℂ) - 1) n *
          (TauCeti.qPochhammerInf (b * q ^ n) q / TauCeti.qPochhammerInf (a * q ^ n) q)) ≠ 0 ∧
      (∑' n : ℕ, TauCeti.qPochhammer (b / a) q n * a ^ n /
          ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer q q n)) ≠
        ∑' n : ℕ, c ^ n * Ring.choose (α + (n : ℂ) - 1) n *
          (TauCeti.qPochhammerInf (b * q ^ n) q / TauCeti.qPochhammerInf (a * q ^ n) q) := by
  intro q a b c α
  have hq : ‖q‖ < 1 := by dsimp only [q]; norm_num
  have hc : ‖c‖ < 1 := by dsimp only [c]; norm_num
  have ha0 : a ≠ 0 := by dsimp only [a]; norm_num
  have hnot_sum : ¬ Summable fun n : ℕ ↦ TauCeti.qPochhammer (b / a) q n * a ^ n /
      ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer q q n) := fun hs ↦ by
    have hlim : Filter.Tendsto (fun n : ℕ ↦
        ‖TauCeti.qPochhammer (b / a) q n * a ^ n /
          ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer q q n)‖) Filter.atTop (nhds 0) := by
      simpa using hs.tendsto_atTop_zero.norm
    have hlb : ∀ n : ℕ, (Real.exp 1)⁻¹ ≤
        ‖TauCeti.qPochhammer (b / a) q n * a ^ n /
          ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer q q n)‖ := fun n ↦ by
      have hsimp : TauCeti.qPochhammer (b / a) q n * a ^ n /
          ((1 - c * q ^ n) ^ α * TauCeti.qPochhammer q q n) =
          (3 : ℂ) ^ n / TauCeti.qPochhammer (1 / 2) (1 / 2) n := by
        dsimp only [q, a, b, c, α]; simp
      rw [hsimp, norm_div, norm_pow]
      have hden_pos : 0 < ‖TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n‖ :=
        norm_pos_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n)
      have hden_le : ‖TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n‖ ≤ Real.exp 1 := by
        have h := QCalculus.norm_qPochhammer_le_exp (1 / 2 : ℂ) hq n
        have h1 : ‖(1 / 2 : ℂ)‖ / (1 - ‖(1 / 2 : ℂ)‖) = 1 := by norm_num
        rwa [h1] at h
      calc (Real.exp 1)⁻¹ = 1 / Real.exp 1 := (one_div _).symm
        _ ≤ ‖(3 : ℂ)‖ ^ n / ‖TauCeti.qPochhammer (1 / 2 : ℂ) (1 / 2) n‖ :=
            div_le_div₀ (by positivity) (one_le_pow₀ (by norm_num)) hden_pos hden_le
    exact not_lt_of_ge
      (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hlb))
      (inv_pos.mpr (Real.exp_pos 1))
  have hrhs_eq : (∑' n : ℕ, c ^ n * Ring.choose (α + (n : ℂ) - 1) n *
        (TauCeti.qPochhammerInf (b * q ^ n) q / TauCeti.qPochhammerInf (a * q ^ n) q)) =
      1 / TauCeti.qPochhammerInf a q := by
    rw [tsum_eq_single 0]
    · dsimp only [b, c, α]; simp
    · intro n hn; dsimp only [c]; rw [zero_pow hn, zero_mul, zero_mul]
  have ha_inf_ne : TauCeti.qPochhammerInf a q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ by
      have h2 : (3 : ℂ) = (2 : ℂ) ^ k := by
        dsimp only [a, q] at hk
        have h2ne : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        rw [one_div, inv_pow] at hk
        calc (3 : ℂ) = 3 * ((2 : ℂ) ^ k)⁻¹ * (2 : ℂ) ^ k := by field_simp [h2ne]
          _ = 1 * (2 : ℂ) ^ k := by rw [hk]
          _ = (2 : ℂ) ^ k := one_mul _
      have hnat : (3 : ℕ) = 2 ^ k := by exact_mod_cast h2
      rcases k with _ | _ | k
      · norm_num at hnat
      · norm_num at hnat
      · have : 4 ≤ 2 ^ (k + 2) :=
          (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        omega
  have hrhs_ne : (∑' n : ℕ, c ^ n * Ring.choose (α + (n : ℂ) - 1) n *
      (TauCeti.qPochhammerInf (b * q ^ n) q / TauCeti.qPochhammerInf (a * q ^ n) q)) ≠ 0 := by
    rw [hrhs_eq]; exact one_div_ne_zero ha_inf_ne
  refine ⟨hq, hc, ha0, hnot_sum, hrhs_ne, ?_⟩
  rw [tsum_eq_zero_of_not_summable hnot_sum]; exact hrhs_ne.symm

/-- Complex-exponent extension of the Gupta--Kumar identity: for $\lVert q \rVert < 1$, $q \ne 0$,
$\lVert a \rVert < 1$, $a \ne 0$, and $\alpha \in \mathbb{C}$,
$\sum_{n = 0}^\infty \frac{(q / a; q)_{n + 1} a^{n + 1}}{(1 - q^{n + 1})^\alpha (q; q)_{n + 1}} =
-\frac{(q; q)_\infty}{(a; q)_\infty} \sum_{n = 0}^\infty q^{n + 1} \binom{\alpha + n}{n}
\frac{(a / q; q)_{n + 1}}{(q; q)_{n + 1}}$. -/
theorem tsum_gupta_kumar_extension {a q α : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : ‖a‖ < 1) (ha0 : a ≠ 0) :
    (∑' n : ℕ, TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) /
        ((1 - q ^ (n + 1)) ^ α * TauCeti.qPochhammer q q (n + 1))) =
      -(TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q) *
        ∑' n : ℕ, q ^ (n + 1) * Ring.choose (α + (n : ℂ)) n *
          TauCeti.qPochhammer (a / q) q (n + 1) / TauCeti.qPochhammer q q (n + 1) := by
  have h := congrArg (fun s ↦ (a - q) * s)
    (tsum_two_var_rajat_rahul (a := a) (b := q ^ 2) (c := q) (q := q) (α := α + 1) hq ha ha0 hq)
  rw [← tsum_mul_left, ← tsum_mul_left] at h
  have hlhs : (∑' n : ℕ, TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) /
        ((1 - q ^ (n + 1)) ^ α * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, (a - q) * (TauCeti.qPochhammer (q ^ 2 / a) q n * a ^ n /
        ((1 - q * q ^ n) ^ (α + 1) * TauCeti.qPochhammer q q n)) := by
    refine tsum_congr fun n ↦ ?_
    have h1q : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_succ_ne_zero hq n
    rw [← pow_succ' q n, Complex.cpow_add α 1 h1q, Complex.cpow_one,
      TauCeti.qPochhammer_succ_left (q / a) q n, TauCeti.qPochhammer_succ q q n,
      ← pow_succ' q n, pow_succ' a n, show q / a * q = q ^ 2 / a by ring]
    field_simp [ha0, h1q, QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n]
  have hrhs : (∑' n : ℕ, (a - q) * (q ^ n * Ring.choose (α + 1 + (n : ℂ) - 1) n *
        (TauCeti.qPochhammerInf (q ^ 2 * q ^ n) q / TauCeti.qPochhammerInf (a * q ^ n) q))) =
      -(TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q) *
        ∑' n : ℕ, q ^ (n + 1) * Ring.choose (α + (n : ℂ)) n *
          TauCeti.qPochhammer (a / q) q (n + 1) / TauCeti.qPochhammer q q (n + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hqq := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n + 1)
    have han := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
      ((norm_mul_pow_le hq a n).trans_lt ha)
    have ha_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
    have hqinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (n + 1)
    have hainf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n
    have han_fin : TauCeti.qPochhammer a q n ≠ 0 := left_ne_zero_of_mul (hainf ▸ ha_inf)
    rw [show α + 1 + (n : ℂ) - 1 = α + (n : ℂ) by ring,
      show q ^ 2 * q ^ n = q * q ^ (n + 1) by rw [pow_succ' q n, sq]; ring,
      show TauCeti.qPochhammer (a / q) q (n + 1) = (1 - a / q) * TauCeti.qPochhammer a q n by
        rw [TauCeti.qPochhammer_succ_left, div_mul_cancel₀ a hq0],
      hqinf, hainf, pow_succ q n]
    field_simp [hq0, hqq, han, ha_inf, han_fin]; ring
  rw [hlhs, h, hrhs]

/-- Gamma-binomial form of the complex-exponent Gupta--Kumar identity for
$\alpha \in \mathbb{C} \setminus \{-1, -2, \dots\}$. -/
theorem tsum_gupta_kumar_extension_gamma {a q α : ℂ}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha : ‖a‖ < 1) (ha0 : a ≠ 0)
    (hα : ∀ k : ℕ, α ≠ -((k + 1 : ℕ) : ℂ)) :
    (∑' n : ℕ, TauCeti.qPochhammer (q / a) q (n + 1) * a ^ (n + 1) /
        ((1 - q ^ (n + 1)) ^ α * TauCeti.qPochhammer q q (n + 1))) =
      -(TauCeti.qPochhammerInf q q / TauCeti.qPochhammerInf a q) *
        ∑' n : ℕ, q ^ (n + 1) * complexGammaChoose (α + (n : ℂ)) α *
          TauCeti.qPochhammer (a / q) q (n + 1) / TauCeti.qPochhammer q q (n + 1) := by
  rw [tsum_gupta_kumar_extension hq hq0 ha ha0]
  exact congrArg _ (tsum_congr fun n ↦ by rw [complexGammaChoose_add_nat_right hα n])

/-- Two-variable Uchimura--Dilcher $q$-series identity: for $\lVert q \rVert < 1$,
$\alpha \in \mathbb{C}$, and $r \in \mathbb{N}$,
$\sum_{n = 0}^\infty \frac{(-1)^n q^{\binom{n + 1}{2} + (n + 1) r}}{(1 - q^{n + 1})^\alpha
(q; q)_{n + 1}} = \sum_{j = 0}^\infty \binom{\alpha + j}{j} q^{j + r} (q^{j + r + 1}; q)_\infty$.
-/
theorem tsum_uchimura_two_var {q α : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * r) /
        ((1 - q ^ (n + 1)) ^ α * TauCeti.qPochhammer q q (n + 1))) =
      ∑' j : ℕ, Ring.choose (α + (j : ℂ)) j * q ^ (j + r) *
        TauCeti.qPochhammerInf (q ^ (j + r + 1)) q := by
  have h := congrArg (fun s ↦ q ^ r * s)
    (tsum_two_var_rajat_rahul_a_zero (b := q ^ (r + 1)) (c := q) (q := q) (α := α + 1) hq hq)
  rw [← tsum_mul_left, ← tsum_mul_left] at h
  have hlhs : (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * r) /
        ((1 - q ^ (n + 1)) ^ α * TauCeti.qPochhammer q q (n + 1))) =
      ∑' n : ℕ, q ^ r * ((-1 : ℂ) ^ n * q ^ (n.choose 2) * (q ^ (r + 1)) ^ n /
        ((1 - q * q ^ n) ^ (α + 1) * TauCeti.qPochhammer q q n)) := by
    refine tsum_congr fun n ↦ ?_
    have h1q : 1 - q ^ (n + 1) ≠ 0 := one_sub_pow_succ_ne_zero hq n
    rw [← pow_succ' q n, Complex.cpow_add α 1 h1q, Complex.cpow_one,
      TauCeti.qPochhammer_succ q q n, ← pow_succ' q n, ← pow_mul, choose_two_succ]
    have hexp : r + (n.choose 2 + (r + 1) * n) = n.choose 2 + n + (n + 1) * r := by ring
    calc (-1 : ℂ) ^ n * q ^ (n.choose 2 + n + (n + 1) * r) /
            ((1 - q ^ (n + 1)) ^ α * (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1))))
        = (-1 : ℂ) ^ n * (q ^ r * (q ^ n.choose 2 * q ^ ((r + 1) * n))) /
            ((1 - q ^ (n + 1)) ^ α * (1 - q ^ (n + 1)) * TauCeti.qPochhammer q q n) := by
          rw [← pow_add, ← pow_add, hexp]; ring
      _ = _ := by ring
  have hrhs : (∑' j : ℕ, q ^ r * (q ^ j * Ring.choose (α + 1 + (j : ℂ) - 1) j *
        TauCeti.qPochhammerInf (q ^ (r + 1) * q ^ j) q)) =
      ∑' j : ℕ, Ring.choose (α + (j : ℂ)) j * q ^ (j + r) *
        TauCeti.qPochhammerInf (q ^ (j + r + 1)) q :=
    tsum_congr fun j ↦ by
      rw [show α + 1 + (j : ℂ) - 1 = α + (j : ℂ) by ring, ← pow_add,
        show r + 1 + j = j + r + 1 by omega, pow_add q j r]; ring
  rw [hlhs, h, hrhs]

/-- Gamma-binomial form of the two-variable Uchimura--Dilcher $q$-series identity for
$\alpha \in \mathbb{C} \setminus \{-1, -2, \dots\}$. -/
theorem tsum_uchimura_two_var_gamma {q α : ℂ} (hq : ‖q‖ < 1) (r : ℕ)
    (hα : ∀ k : ℕ, α ≠ -((k + 1 : ℕ) : ℂ)) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ ((n + 1).choose 2 + (n + 1) * r) /
        ((1 - q ^ (n + 1)) ^ α * TauCeti.qPochhammer q q (n + 1))) =
      ∑' j : ℕ, complexGammaChoose (α + (j : ℂ)) α * q ^ (j + r) *
        TauCeti.qPochhammerInf (q ^ (j + r + 1)) q := by
  rw [tsum_uchimura_two_var hq r]
  exact tsum_congr fun j ↦ by rw [complexGammaChoose_add_nat_right hα j]

end Corollaries

/-! ### Chu--Vandermonde identity -/

section ChuVandermonde

/-- Chu--Vandermonde binomial summation identity: for $1 \le k$ and $n \in \mathbb{N}$,
$\binom{k + n - 1}{k} = \sum_{r = 1}^k \binom{n}{r} \binom{k - 1}{k - r}$. -/
theorem sum_choose_mul_choose_eq_choose_add_sub_one {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (k + n - 1).choose k = ∑ r ∈ Finset.Icc 1 k, n.choose r * (k - 1).choose (k - r) := by
  rw [show k + n - 1 = n + (k - 1) by omega, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul,
    Nat.choose_eq_zero_of_lt (by omega : k - 1 < k), add_zero]
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show Order.succ k - 1 = k by simp]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [add_comm 1 r]

end ChuVandermonde

end Papers.arxiv_2405_01877
