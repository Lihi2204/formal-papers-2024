module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a Goldbach-Type
   Problem for the Liouville Function", arXiv:2404.12117, https://arxiv.org/abs/2404.12117, DOI:
   https://doi.org/10.1093/imrn/rnae149. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.TatuzawaBound
public import Papers.arxiv_2404_12117.LinnikVinogradov

import PaperLib.NumberTheory.ClassFieldHecke.BrauerSiegel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand
import Papers.arxiv_2404_12117.CharEstimates

/-!
# Prime-Power Multiplicity Bounds and Main Theorem on the Liouville Convolution Sum

This module completes the formalization of *On a Goldbach-type problem for the Liouville function*
under standard Lean axioms:

1. **Prime-power exponent bound (`cor:primPowBd`)**: combining prime-power Legendre agreement
   (`LegendreAgreement`) with the Dirichlet hyperbola bound and effective lower bound
   $L(1, \chi_p) \ge c_0 / \sqrt{p}$ (`CharEstimates`) yields explicit constants $p_3, L$ such
   that $|\mathcal{L}_\lambda(p^k)| = p^k - 1$ implies $k \le 5$ (indeed $k \le 1$) for primes
   $p \ge p_3$ and $k \le L$ for primes $p < p_3$.
2. **Prime bound via Siegel's theorem**: combining `prop:LlamBd` (`LinnikVinogradov`) with
   Siegel's lower bound on $L(1, \chi_D)$ (`PaperLib.NumberTheory.ClassFieldHecke.BrauerSiegel`)
   shows that $|\mathcal{L}_\lambda(p)| < p - 1$ for all sufficiently large primes $p$.
3. **Main theorem (`thm:main`)**: there exists $N_0 \in \mathbb{N}$ such that every $N \ge N_0$
   satisfies $|\mathcal{L}_\lambda(N)| < N - 1$.
4. **Effective Tatuzawa remark (`rem:STBd`)**: unconditional effective prime bound outside at most
   one exceptional prime using `PaperLib.NumberTheory.ClassFieldHecke.TatuzawaBound`, together
   with the pure real-analytic exponent lemma and prime counterexample documenting the exponent
   slip in the remark's intermediate display.

## Main declarations

- `Papers.arxiv_2404_12117.exists_prime_pow_exponent_bound`: effective prime-power exponent
  bound (Corollary `\label{cor:primPowBd}`).
- `Papers.arxiv_2404_12117.exists_prime_bound_of_abs_liouvilleConvSum_eq`: finiteness of primes
  $p$ attaining $|\mathcal{L}_\lambda(p)| = p - 1$ via Siegel's theorem.
- `Papers.arxiv_2404_12117.exists_abs_liouvilleConvSum_lt`: main theorem
  $\exists N_0 \in \mathbb{N},\; \forall N \ge N_0,\; |\mathcal{L}_\lambda(N)| < N - 1$
  (Theorem `\label{thm:main}`).
- `Papers.arxiv_2404_12117.lt_pow_twentyfour_of_div_rpow_le`: pure real-analytic inequality
  deducing $p < (12 C_1 / c)^{24}$ from $c / p^{1/12} \le C_1 (\log p) / p^{1/6}$.
- `Papers.arxiv_2404_12117.exists_atMostOne_exceptional_prime_lt_tatuzawa_bound`,
  `Papers.arxiv_2404_12117.exists_atMostOne_exceptional_prime_lt_of_ge`: unconditional effective
  bound outside at most one exceptional prime at $\delta = 1 / 12$ (Remark `\label{rem:STBd}`).
- `Papers.arxiv_2404_12117.exists_prime_counterexample_rem_STBd_exponent`: prime counterexample
  showing the intermediate inequality $p^{1/6} \le 20 C_1 \log p$ and bound
  $p < (120 C_1)^{12}$ in Remark `\label{rem:STBd}` do not follow from
  $\frac{1}{20 p^{1/12}} \le \frac{C_1 \log p}{p^{1/6}}$.

## Source correspondence

- `LGConjV5.tex` (`arXiv:2404.12117`):
  - Theorem: `exists_abs_liouvilleConvSum_lt`.
  - Remark: `lt_pow_twentyfour_of_div_rpow_le`,
    `exists_atMostOne_exceptional_prime_lt_tatuzawa_bound`,
    `exists_atMostOne_exceptional_prime_lt_of_ge`,
    `exists_prime_counterexample_rem_STBd_exponent`.
  - Corollary: `exists_prime_pow_exponent_bound`.

## Formalization Notes

In Remark `\label{rem:STBd}` (`LGConjV5.tex`, lines 448--453), combining Tatuzawa's lower bound
$L(1, \chi_p) \ge \frac{3\delta}{5 p^\delta}$ at $\delta = 1 / 12$ with
$L(1, \chi_p) \le C_1 (\log p) / p^{1/6}$ yields $p^{1/12} \le 20 C_1 \log p =
240 C_1 \log(p^{1/12})$ rather than $p^{1/6} \le 20 C_1 \log p = 120 C_1 \log(p^{1/6})$, so the
resulting effective range is $p < \max\{p_1, e^{12}, (240 C_1)^{24}\}$ rather than
$p < \max\{p_1, e^{12}, (120 C_1)^{12}\}$. The witness
`exists_prime_counterexample_rem_STBd_exponent` exhibits a prime $p \ge e^{12}$ and $C_1 = 1$
where the two $L$-value bounds are compatible yet both $p^{1/6} > 20 C_1 \log p$ and
$p > (120 C_1)^{12}$.
-/

public section

namespace Papers.arxiv_2404_12117

open ArithmeticFunction Complex Finset Real

/-! ### Prime-power divisor-sum count and effective exponent bound (`cor:primPowBd`) -/

private lemma sum_divisors_legendreChar_eq_liouville_ordCompl {p k n : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hEq : |liouvilleConvSum (p ^ k)| = ((p ^ k : ℕ) : ℤ) - 1)
    (hn1 : 1 ≤ n) (hn_lt : n < p ^ k) :
    ∑ d ∈ n.divisors, legendreChar p d =
      if IsSquare (n / p ^ (n.factorization p)) then (1 : ℂ) else 0 := by
  have hp : p.Prime := Fact.out
  set a : ℕ := n.factorization p
  set m : ℕ := n / p ^ a
  have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
  have hn_eq : p ^ a * m = n := Nat.mul_div_cancel' hpa_dvd
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hn_eq; omega
  have hm_le : m ≤ n := Nat.div_le_self n (p ^ a)
  have hm_lt : m < p ^ k := lt_of_le_of_lt hm_le hn_lt
  have hndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
  have hsplit :
      ∑ d ∈ n.divisors, legendreChar p d =
        ∑ d ∈ n.divisors.filter (fun d ↦ ¬ p ∣ d), legendreChar p d := by
    rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ ¬ p ∣ d)]
    have hzero : ∑ d ∈ n.divisors.filter (fun d ↦ ¬ ¬ p ∣ d), legendreChar p d = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hpd : p ∣ d := of_not_not (Finset.mem_filter.mp hd).2
      have hd0 : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
      rw [hd0, DirichletCharacter.map_zero' (legendreChar p) hp.ne_one]
    rw [hzero, add_zero]
  have hfilter : n.divisors.filter (fun d ↦ ¬ p ∣ d) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hndvd_d⟩
      have hcop : d.Coprime (p ^ a) := (hp.coprime_iff_not_dvd.mpr hndvd_d).symm.pow_right a
      have hdm : d ∣ m := hcop.dvd_of_dvd_mul_left (by rwa [hn_eq])
      exact ⟨hdm, by omega⟩
    · rintro ⟨hdm, _⟩
      have hdn : d ∣ n := dvd_trans hdm ⟨p ^ a, by rw [mul_comm, hn_eq]⟩
      have hndvd_d : ¬ p ∣ d := fun hpd ↦ hndvd_m (dvd_trans hpd hdm)
      exact ⟨⟨hdn, by omega⟩, hndvd_d⟩
  rw [hsplit, hfilter]
  have hagree : ∑ d ∈ m.divisors, legendreChar p d = ∑ d ∈ m.divisors, (liouville d : ℂ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hd_le : d ≤ m := Nat.le_of_dvd hm_pos hdm
    have hndvd_d : ¬ p ∣ d := fun hpd ↦ hndvd_m (dvd_trans hpd hdm)
    rw [legendreChar_natCast,
      ← liouville_eq_legendreSym_of_abs_liouvilleConvSum_pow_eq hk hEq
        (lt_of_le_of_lt hd_le hm_lt) hndvd_d]
  rw [hagree, ← Int.cast_sum, sum_divisors_liouville hm_pos]
  split_ifs <;> simp

private lemma sum_Icc_divisors_legendreChar_re_le {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hEq : |liouvilleConvSum (p ^ k)| = ((p ^ k : ℕ) : ℤ) - 1) :
    (∑ n ∈ Finset.Icc 1 (p ^ k - 1), ∑ d ∈ n.divisors, legendreChar p d).re ≤
      2 * Real.sqrt ((p ^ k - 1 : ℕ) : ℝ) := by
  have hp : p.Prime := Fact.out
  set X : ℕ := p ^ k - 1
  have hX_lt : ∀ n ∈ Finset.Icc 1 X, n < p ^ k := by
    intro n hn
    have hp_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    have := (Finset.mem_Icc.mp hn).2
    omega
  have hre :
      (∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, legendreChar p d).re =
        (((Finset.Icc 1 X).filter fun n ↦ IsSquare (n / p ^ (n.factorization p))).card : ℝ) := by
    rw [Complex.re_sum]
    have hterm : ∀ n ∈ Finset.Icc 1 X,
        (∑ d ∈ n.divisors, legendreChar p d).re =
          if IsSquare (n / p ^ (n.factorization p)) then (1 : ℝ) else 0 := by
      intro n hn
      rw [sum_divisors_legendreChar_eq_liouville_ordCompl hk hEq (Finset.mem_Icc.mp hn).1
        (hX_lt n hn)]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  rw [hre]
  set S₁ : Finset ℕ := (Finset.Icc 1 (Nat.sqrt X)).image (fun t ↦ t * t)
  set S₂ : Finset ℕ := (Finset.Icc 1 (Nat.sqrt X)).image (fun t ↦ p * (t * t))
  have hsub : (Finset.Icc 1 X).filter (fun n ↦ IsSquare (n / p ^ (n.factorization p))) ⊆
      S₁ ∪ S₂ := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnX⟩, ⟨r, hr⟩⟩ := hn
    set a : ℕ := n.factorization p
    have hn_eq : p ^ a * (r * r) = n := by
      rw [← hr]
      exact Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by
      rw [hr0, mul_zero, mul_zero] at hn_eq; omega
    rcases Nat.even_or_odd a with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine Finset.mem_union_left S₂
        (Finset.mem_image.mpr ⟨p ^ j * r, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.mul_pos (pow_pos hp.pos j) hr_pos
      · refine Nat.le_sqrt.mpr ?_
        have hsq : (p ^ j * r) * (p ^ j * r) = n := by
          calc
            (p ^ j * r) * (p ^ j * r) = p ^ (j + j) * (r * r) := by rw [pow_add]; ring
            _ = p ^ a * (r * r) := by rw [← hj]
            _ = n := hn_eq
        omega
      · calc
          (p ^ j * r) * (p ^ j * r) = p ^ (j + j) * (r * r) := by rw [pow_add]; ring
          _ = p ^ a * (r * r) := by rw [← hj]
          _ = n := hn_eq
    · refine Finset.mem_union_right S₁
        (Finset.mem_image.mpr ⟨p ^ j * r, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩)
      · exact Nat.mul_pos (pow_pos hp.pos j) hr_pos
      · refine Nat.le_sqrt.mpr ?_
        have hmul : p * ((p ^ j * r) * (p ^ j * r)) = n := by
          calc
            p * ((p ^ j * r) * (p ^ j * r)) = p ^ (2 * j + 1) * (r * r) := by
              rw [pow_succ, two_mul, pow_add]; ring
            _ = p ^ a * (r * r) := by rw [← hj]
            _ = n := hn_eq
        have hle : (p ^ j * r) * (p ^ j * r) ≤ p * ((p ^ j * r) * (p ^ j * r)) :=
          Nat.le_mul_of_pos_left _ hp.pos
        omega
      · calc
          p * ((p ^ j * r) * (p ^ j * r)) = p ^ (2 * j + 1) * (r * r) := by
            rw [pow_succ, two_mul, pow_add]; ring
          _ = p ^ a * (r * r) := by rw [← hj]
          _ = n := hn_eq
  have hcard :
      ((Finset.Icc 1 X).filter fun n ↦ IsSquare (n / p ^ (n.factorization p))).card ≤
        2 * Nat.sqrt X := by
    calc
      ((Finset.Icc 1 X).filter fun n ↦ IsSquare (n / p ^ (n.factorization p))).card
        ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
      _ ≤ (Finset.Icc 1 (Nat.sqrt X)).card + (Finset.Icc 1 (Nat.sqrt X)).card :=
            add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * Nat.sqrt X := by simp [Nat.card_Icc]; omega
  have hsqrt : (Nat.sqrt X : ℝ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le X
  calc
    (((Finset.Icc 1 X).filter fun n ↦ IsSquare (n / p ^ (n.factorization p))).card : ℝ)
      ≤ ((2 * Nat.sqrt X : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = 2 * (Nat.sqrt X : ℝ) := by push_cast; rfl
    _ ≤ 2 * Real.sqrt X := by linarith

private lemma one_add_log_le_five_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 5 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hlog : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
  rw [Real.log_rpow hx_pos] at hlog
  have h1 : 1 ≤ x ^ (1 / 4 : ℝ) := Real.one_le_rpow hx (by norm_num)
  linarith

private lemma odd_prime_pow_le_of_abs_liouvilleConvSum_pow_eq :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (p k : ℕ), p.Prime → p ≠ 2 → 1 ≤ k →
      |liouvilleConvSum (p ^ k)| = ((p ^ k : ℕ) : ℤ) - 1 →
        (p : ℝ) ^ k ≤ A * (p : ℝ) ^ (7 / 4 : ℝ) := by
  obtain ⟨c₀, hc₀_pos, hEff⟩ :=
    exists_effective_pos_div_sqrt_le_LFunction_one_fundamentalDiscriminantChar
  refine ⟨max 1 (360 / c₀ ^ 2), le_max_left _ _, fun p k hp hp2 hk hEq ↦ ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  set X : ℕ := p ^ k - 1
  have hpk3 : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow (by omega) p)
  have hX2 : 2 ≤ X := by omega
  have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr (by omega)
  set D_disc : ℤ := TauCeti.Multiquadratic.oddPrimeDiscriminant p
  have hD_fund : Int.IsFundamentalDiscr D_disc := isFundamentalDiscr_oddPrimeDiscriminant hp hp2
  have hD_nat : D_disc.natAbs = p := natAbs_oddPrimeDiscriminant hp hp2
  have : NeZero D_disc.natAbs := hD_fund.neZero_natAbs
  have hD_ne1 : D_disc ≠ 1 := by
    intro h1
    have : D_disc.natAbs = 1 := by simp [h1]
    exact hp.ne_one (hD_nat.symm.trans this)
  have hL_ge : c₀ / Real.sqrt p ≤ ((legendreChar p).LFunction 1).re := by
    have hlow := hEff D_disc hD_fund hD_ne1
    have hD_natR : (D_disc.natAbs : ℝ) = (p : ℝ) := by exact_mod_cast hD_nat
    rw [hD_natR] at hlow
    have heqL := legendreChar_LFunction_eq_fundamentalDiscriminantCharCast (p := p) hp2 1
    simpa [heqL] using hlow
  set B : ℝ := Real.sqrt p * (1 + Real.log p)
  have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hB_ge1 : 1 ≤ B :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hp1) (by linarith)
  have hXB_ge1 : 1 ≤ (X : ℝ) * B :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ X)) hB_ge1
  set D : ℕ := Nat.ceil (Real.sqrt ((X : ℝ) * B))
  have hsqrtXB_ge1 : 1 ≤ Real.sqrt ((X : ℝ) * B) := Real.one_le_sqrt.mpr hXB_ge1
  have hD_ge1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hle0 : Real.sqrt ((X : ℝ) * B) ≤ (D : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hle0
    linarith
  have hD_ge : Real.sqrt ((X : ℝ) * B) ≤ (D : ℝ) := Nat.le_ceil _
  have hD_le : (D : ℝ) ≤ 2 * Real.sqrt ((X : ℝ) * B) := by
    have hlt : (D : ℝ) < Real.sqrt ((X : ℝ) * B) + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hhyp := norm_sum_divisors_sub_mul_LFunction_one_le (d := p) (by omega)
    (legendreChar_isPrimitive hp2) X hD_ge1
  have hS_re : (∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, legendreChar p d).re ≤ 2 * Real.sqrt X :=
    sum_Icc_divisors_legendreChar_re_le hk hEq
  have hre_diff :
      (X : ℝ) * ((legendreChar p).LFunction 1).re -
        (∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, legendreChar p d).re ≤
        (D : ℝ) + 2 * ((X : ℝ) / D) * B := by
    have h1 :
        ((X : ℂ) * (legendreChar p).LFunction 1 -
          ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, legendreChar p d).re ≤
          ‖(X : ℂ) * (legendreChar p).LFunction 1 -
            ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, legendreChar p d‖ := Complex.re_le_norm _
    rw [norm_sub_rev] at h1
    have hre_lhs :
        ((X : ℂ) * (legendreChar p).LFunction 1 -
          ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, legendreChar p d).re =
          (X : ℝ) * ((legendreChar p).LFunction 1).re -
            (∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, legendreChar p d).re := by
      simp
    rw [hre_lhs] at h1
    exact h1.trans hhyp
  have hterm1 : 2 * Real.sqrt X ≤ 2 * Real.sqrt ((X : ℝ) * B) := by
    rw [Real.sqrt_mul hX_pos.le]
    have h1 : 1 ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB_ge1
    nlinarith [Real.sqrt_nonneg X]
  have hterm3 : 2 * ((X : ℝ) / D) * B ≤ 2 * Real.sqrt ((X : ℝ) * B) := by
    have hpos_s : 0 < Real.sqrt ((X : ℝ) * B) := by linarith
    calc
      2 * ((X : ℝ) / D) * B
        = 2 * (((X : ℝ) * B) / (D : ℝ)) := by ring
      _ ≤ 2 * (((X : ℝ) * B) / Real.sqrt ((X : ℝ) * B)) := by
            gcongr
      _ = 2 * Real.sqrt ((X : ℝ) * B) := by
            rw [Real.div_sqrt]
  have hcomb : (X : ℝ) * (c₀ / Real.sqrt p) ≤ 6 * Real.sqrt ((X : ℝ) * B) := by
    have hXL : (X : ℝ) * (c₀ / Real.sqrt p) ≤ (X : ℝ) * ((legendreChar p).LFunction 1).re :=
      mul_le_mul_of_nonneg_left hL_ge hX_pos.le
    linarith
  have hsqrtX_le : Real.sqrt X * c₀ ≤ 6 * Real.sqrt p * Real.sqrt B := by
    have hsqX : Real.sqrt X * Real.sqrt X = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
    have hsqrtX_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_pos
    have hsqrtp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    rw [Real.sqrt_mul hX_pos.le] at hcomb
    have h1 : Real.sqrt X * (Real.sqrt X * (c₀ / Real.sqrt p)) ≤
        Real.sqrt X * (6 * Real.sqrt B) := by
      have : Real.sqrt X * (Real.sqrt X * (c₀ / Real.sqrt p)) = (X : ℝ) * (c₀ / Real.sqrt p) := by
        rw [← mul_assoc, hsqX]
      rw [this]
      linarith
    have h2 : Real.sqrt X * (c₀ / Real.sqrt p) ≤ 6 * Real.sqrt B :=
      le_of_mul_le_mul_left h1 hsqrtX_pos
    have h3 : Real.sqrt X * c₀ / Real.sqrt p ≤ 6 * Real.sqrt B := by
      simpa [mul_div_assoc] using h2
    exact (div_le_iff₀ hsqrtp_pos).mp h3 |> fun h ↦ by linarith
  have hX_le : (X : ℝ) * c₀ ^ 2 ≤ 36 * (p : ℝ) * B := by
    have hsq := mul_self_le_mul_self (by positivity) hsqrtX_le
    have h1 : (Real.sqrt X * c₀) * (Real.sqrt X * c₀) = (X : ℝ) * c₀ ^ 2 := by
      calc
        (Real.sqrt X * c₀) * (Real.sqrt X * c₀)
          = (Real.sqrt X * Real.sqrt X) * c₀ ^ 2 := by ring
        _ = (X : ℝ) * c₀ ^ 2 := by rw [Real.mul_self_sqrt hX_pos.le]
    have h2 : (6 * Real.sqrt p * Real.sqrt B) * (6 * Real.sqrt p * Real.sqrt B) =
        36 * (p : ℝ) * B := by
      calc
        (6 * Real.sqrt p * Real.sqrt B) * (6 * Real.sqrt p * Real.sqrt B)
          = 36 * (Real.sqrt p * Real.sqrt p) * (Real.sqrt B * Real.sqrt B) := by ring
        _ = 36 * (p : ℝ) * B := by
            rw [Real.mul_self_sqrt hp_pos.le, Real.mul_self_sqrt (by linarith)]
    rw [h1, h2] at hsq
    exact hsq
  have hB_le : B ≤ 5 * (p : ℝ) ^ (3 / 4 : ℝ) := by
    have hrp : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ) = (p : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hp_pos]; norm_num
    calc
      B = (p : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log p) := by simp only [B, Real.sqrt_eq_rpow]
      _ ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (5 * (p : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (one_add_log_le_five_rpow_quarter hp1) (by positivity)
      _ = 5 * ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 5 * (p : ℝ) ^ (3 / 4 : ℝ) := by rw [hrp]
  have hpk_le_2X : ((p ^ k : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    exact_mod_cast (show p ^ k ≤ 2 * X by omega)
  have h74 : (p : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) = (p : ℝ) ^ (7 / 4 : ℝ) := by
    calc
      (p : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.rpow_one]
      _ = (p : ℝ) ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hp_pos]; norm_num
  have hpk_c0 : (p : ℝ) ^ k * c₀ ^ 2 ≤ 360 * (p : ℝ) ^ (7 / 4 : ℝ) := by
    have hX_bound : (X : ℝ) * c₀ ^ 2 ≤ 180 * (p : ℝ) ^ (7 / 4 : ℝ) := by
      calc
        (X : ℝ) * c₀ ^ 2 ≤ 36 * (p : ℝ) * B := hX_le
        _ ≤ 36 * (p : ℝ) * (5 * (p : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
        _ = 180 * ((p : ℝ) * (p : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ = 180 * (p : ℝ) ^ (7 / 4 : ℝ) := by rw [h74]
    calc
      (p : ℝ) ^ k * c₀ ^ 2 = ((p ^ k : ℕ) : ℝ) * c₀ ^ 2 := by push_cast; rfl
      _ ≤ (2 * (X : ℝ)) * c₀ ^ 2 := by gcongr
      _ = 2 * ((X : ℝ) * c₀ ^ 2) := by ring
      _ ≤ 2 * (180 * (p : ℝ) ^ (7 / 4 : ℝ)) := by linarith
      _ = 360 * (p : ℝ) ^ (7 / 4 : ℝ) := by ring
  have hpk_div : (p : ℝ) ^ k ≤ (360 / c₀ ^ 2) * (p : ℝ) ^ (7 / 4 : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc₀_pos)]
    exact hpk_c0
  exact hpk_div.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- **Prime-power multiplicity bound (`cor:primPowBd`)**: there exist effectively computable
constants $p_3, L \in \mathbb{N}$ such that for every prime $p$ and $k \in \mathbb{N}$ with
$|\mathcal{L}_\lambda(p^k)| = p^k - 1$, one has $k \le 5$ whenever $p \ge p_3$, and $k \le L$
whenever $p < p_3$. -/
theorem exists_prime_pow_exponent_bound :
    ∃ p₃ L : ℕ,
      (∀ (p k : ℕ), p.Prime → p₃ ≤ p →
        |liouvilleConvSum (p ^ k)| = ((p ^ k : ℕ) : ℤ) - 1 → k ≤ 5) ∧
      (∀ (p k : ℕ), p.Prime → p < p₃ →
        |liouvilleConvSum (p ^ k)| = ((p ^ k : ℕ) : ℤ) - 1 → k ≤ L) := by
  obtain ⟨A, hA1, hbound⟩ := odd_prime_pow_le_of_abs_liouvilleConvSum_pow_eq
  set p₃ : ℕ := max 3 (Nat.ceil (A ^ (4 : ℕ)) + 1)
  set L : ℕ := max 5 (Nat.ceil (A * (p₃ : ℝ) ^ (7 / 4 : ℝ)))
  refine ⟨p₃, L, ?_, ?_⟩
  · intro p k hp hpp hEq
    have hp2 : p ≠ 2 := by omega
    by_contra hk5
    push Not at hk5
    have hk2 : 2 ≤ k := by omega
    have hpk := hbound p k hp hp2 (by omega) hEq
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    have hp2_le : (p : ℝ) ^ (2 : ℕ) ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk2
    have h2le : (p : ℝ) ^ (2 : ℕ) ≤ A * (p : ℝ) ^ (7 / 4 : ℝ) := hp2_le.trans hpk
    have hquarter : (p : ℝ) ^ (1 / 4 : ℝ) ≤ A := by
      have hmul : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (7 / 4 : ℝ) = (p : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_add hp_pos]
        norm_num
      have hpos74 : 0 < (p : ℝ) ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      rw [← hmul] at h2le
      exact le_of_mul_le_mul_right h2le hpos74
    have hp_le_A4 : (p : ℝ) ≤ A ^ (4 : ℕ) := by
      have hpow := pow_le_pow_left₀ (by positivity) hquarter 4
      have h4 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (p : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        norm_num
      rwa [h4] at hpow
    have hlt_p3 : A ^ (4 : ℕ) < (p₃ : ℝ) := by
      have h1 : A ^ (4 : ℕ) ≤ (Nat.ceil (A ^ (4 : ℕ)) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (A ^ (4 : ℕ)) + 1 ≤ p₃ := le_max_right _ _
      have h2R : (Nat.ceil (A ^ (4 : ℕ)) : ℝ) + 1 ≤ (p₃ : ℝ) := by exact_mod_cast h2
      linarith
    have hppR : (p₃ : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hpp
    linarith
  · intro p k hp hpp hEq
    by_cases hp2 : p = 2
    · subst hp2
      by_contra hkL
      push Not at hkL
      have hk2 : 2 ≤ k := by omega
      have h4dvd : 4 ∣ 2 ^ k := by
        simpa using Nat.pow_dvd_pow 2 hk2
      have h4 := abs_liouvilleConvSum_dvd_eq hEq h4dvd
      simp at h4
    · rcases Nat.eq_zero_or_pos k with rfl | hk1
      · omega
      · have hpk := hbound p k hp hp2 hk1 hEq
        have hk_le_2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
        have h2k_le_pk : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) k
        have hp_le_p3 : (p : ℝ) ^ (7 / 4 : ℝ) ≤ (p₃ : ℝ) ^ (7 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg p) (Nat.cast_le.mpr hpp.le) (by norm_num)
        have hA_le_L : A * (p₃ : ℝ) ^ (7 / 4 : ℝ) ≤ (L : ℝ) := by
          have h1 : A * (p₃ : ℝ) ^ (7 / 4 : ℝ) ≤
              (Nat.ceil (A * (p₃ : ℝ) ^ (7 / 4 : ℝ)) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (A * (p₃ : ℝ) ^ (7 / 4 : ℝ)) : ℝ) ≤ (L : ℝ) :=
            Nat.cast_le.mpr (le_max_right _ _)
          exact h1.trans h2
        have hkR : (k : ℝ) ≤ (L : ℝ) := by
          calc
            (k : ℝ) ≤ (2 : ℝ) ^ k := hk_le_2k
            _ ≤ (p : ℝ) ^ k := h2k_le_pk
            _ ≤ A * (p : ℝ) ^ (7 / 4 : ℝ) := hpk
            _ ≤ A * (p₃ : ℝ) ^ (7 / 4 : ℝ) := mul_le_mul_of_nonneg_left hp_le_p3 (by linarith)
            _ ≤ (L : ℝ) := hA_le_L
        exact Nat.cast_le.mp hkR

/-! ### Prime bound via Siegel's theorem and Main Theorem (`thm:main`) -/

private lemma log_le_twentyfour_rpow {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 24 * x ^ (1 / 24 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 24 : ℝ)) ≤ x ^ (1 / 24 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

/-- **Finiteness of extremal primes via Siegel's theorem**: there exists $p_0 \in \mathbb{N}$ such
that every prime $p \ge p_0$ satisfies $|\mathcal{L}_\lambda(p)| < p - 1$. -/
theorem exists_prime_bound_of_abs_liouvilleConvSum_eq :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p → |liouvilleConvSum p| < (p : ℤ) - 1 := by
  obtain ⟨p₁, C₁, hp₁, hC₁, hLlam⟩ := exists_LFunction_one_re_le_of_abs_liouvilleConvSum_eq
  obtain ⟨Cs, hCs, hSiegel⟩ :=
    TauCeti.Multiquadratic.exists_pos_mul_rpow_le_LFunction_one_fundamentalDiscriminantChar
      (ε := (1 / 12 : ℝ)) (by norm_num)
  set B : ℝ := 24 * C₁ / Cs
  have hB_pos : 0 < B := by positivity
  set p₀ : ℕ := max p₁ (Nat.ceil (B ^ (24 : ℕ)) + 1)
  refine ⟨p₀, fun p hp hpp ↦ ?_⟩
  have hle : |liouvilleConvSum p| ≤ (p : ℤ) - 1 := abs_liouvilleConvSum_le_sub_one hp.one_lt.le
  refine lt_of_le_of_ne hle fun hEq ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  have hp1_le : p₁ ≤ p := le_trans (le_max_left _ _) hpp
  have hp2 : p ≠ 2 := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hup := hLlam p hp1_le hEq
  set D : ℤ := TauCeti.Multiquadratic.oddPrimeDiscriminant p
  have hD : Int.IsFundamentalDiscr D := isFundamentalDiscr_oddPrimeDiscriminant hp hp2
  have hnat : D.natAbs = p := natAbs_oddPrimeDiscriminant hp hp2
  have : NeZero D.natAbs := hD.neZero_natAbs
  have hD1 : D ≠ 1 := by
    intro h1
    have : D.natAbs = 1 := by simp [h1]
    exact hp.ne_one (hnat.symm.trans this)
  have hlow : Cs * (p : ℝ) ^ (-(1 / 12 : ℝ)) ≤ ((legendreChar p).LFunction 1).re := by
    have hS := hSiegel D hD hD1
    have hnatR : (D.natAbs : ℝ) = (p : ℝ) := by exact_mod_cast hnat
    rw [hnatR] at hS
    have heqL := legendreChar_LFunction_eq_fundamentalDiscriminantCharCast (p := p) hp2 1
    simpa [heqL] using hS
  have hcomb : Cs * (p : ℝ) ^ (-(1 / 12 : ℝ)) ≤ C₁ * Real.log p / (p : ℝ) ^ (1 / 6 : ℝ) :=
    hlow.trans hup
  have hp12_le : (p : ℝ) ^ (1 / 12 : ℝ) ≤ (C₁ / Cs) * Real.log p := by
    have hmul : Cs * (p : ℝ) ^ (1 / 12 : ℝ) ≤ C₁ * Real.log p := by
      have hpos6 : 0 < (p : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have h1 := (le_div_iff₀ hpos6).mp hcomb
      have hrp : (p : ℝ) ^ (-(1 / 12 : ℝ)) * (p : ℝ) ^ (1 / 6 : ℝ) = (p : ℝ) ^ (1 / 12 : ℝ) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      calc
        Cs * (p : ℝ) ^ (1 / 12 : ℝ)
          = Cs * (p : ℝ) ^ (-(1 / 12 : ℝ)) * (p : ℝ) ^ (1 / 6 : ℝ) := by rw [mul_assoc, hrp]
        _ ≤ C₁ * Real.log p := h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hCs]
    linarith
  have hp24_le : (p : ℝ) ^ (1 / 24 : ℝ) ≤ B := by
    have hlog := log_le_twentyfour_rpow hp_pos
    have h1 : (p : ℝ) ^ (1 / 12 : ℝ) ≤ B * (p : ℝ) ^ (1 / 24 : ℝ) := by
      calc
        (p : ℝ) ^ (1 / 12 : ℝ) ≤ (C₁ / Cs) * Real.log p := hp12_le
        _ ≤ (C₁ / Cs) * (24 * (p : ℝ) ^ (1 / 24 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = B * (p : ℝ) ^ (1 / 24 : ℝ) := by simp only [B]; ring
    have hrp : (p : ℝ) ^ (1 / 24 : ℝ) * (p : ℝ) ^ (1 / 24 : ℝ) = (p : ℝ) ^ (1 / 12 : ℝ) := by
      rw [← Real.rpow_add hp_pos]; norm_num
    rw [← hrp] at h1
    exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hp_pos _)
  have hp_le_B24 : (p : ℝ) ≤ B ^ (24 : ℕ) := by
    have hpow := pow_le_pow_left₀ (by positivity) hp24_le 24
    have h24 : ((p : ℝ) ^ (1 / 24 : ℝ)) ^ (24 : ℕ) = (p : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      norm_num
    rwa [h24] at hpow
  have hlt_p0 : B ^ (24 : ℕ) < (p₀ : ℝ) := by
    have h1 : B ^ (24 : ℕ) ≤ (Nat.ceil (B ^ (24 : ℕ)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (B ^ (24 : ℕ)) + 1 ≤ p₀ := le_max_right _ _
    have h2R : (Nat.ceil (B ^ (24 : ℕ)) : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast h2
    linarith
  have hppR : (p₀ : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hpp
  linarith

/-- **Main Theorem (`thm:main`)**: there exists $N_0 \in \mathbb{N}$ such that every integer
$N \ge N_0$ satisfies $|\mathcal{L}_\lambda(N)| < N - 1$. -/
theorem exists_abs_liouvilleConvSum_lt :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → |liouvilleConvSum N| < (N : ℤ) - 1 := by
  obtain ⟨p₀, hp₀⟩ := exists_prime_bound_of_abs_liouvilleConvSum_eq
  obtain ⟨p₃, L, hhi, hlo⟩ := exists_prime_pow_exponent_bound
  set K : ℕ := max 5 L
  set P : Finset ℕ := (Finset.range p₀).filter Nat.Prime
  set M : ℕ := (∏ p ∈ P, p) ^ K
  refine ⟨M + 1, fun N hN ↦ ?_⟩
  have hM_pos : 1 ≤ M :=
    Nat.one_le_pow K _ (Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp hp).2.pos)
  have hN1 : 1 ≤ N := by omega
  have hle : |liouvilleConvSum N| ≤ (N : ℤ) - 1 := abs_liouvilleConvSum_le_sub_one hN1
  refine lt_of_le_of_ne hle fun hEq ↦ ?_
  have hsub : N.primeFactors ⊆ P := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hp_eq : |liouvilleConvSum p| = (p : ℤ) - 1 := abs_liouvilleConvSum_dvd_eq hEq hp_dvd
    have hp_lt : p < p₀ := by
      by_contra hge
      push Not at hge
      exact (hp₀ p hp_prime hge).ne hp_eq
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp_prime⟩
  have hexp : ∀ p ∈ N.primeFactors, N.factorization p ≤ K := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ^ (N.factorization p) ∣ N := Nat.ordProj_dvd N p
    have hpk_eq : |liouvilleConvSum (p ^ (N.factorization p))| =
        ((p ^ (N.factorization p) : ℕ) : ℤ) - 1 := abs_liouvilleConvSum_dvd_eq hEq hdvd
    rcases le_or_gt p₃ p with hge | hlt
    · exact le_trans (hhi p (N.factorization p) hp_prime hge hpk_eq) (le_max_left 5 L)
    · exact le_trans (hlo p (N.factorization p) hp_prime hlt hpk_eq) (le_max_right 5 L)
  have hN_le : N ≤ M := by
    have hprod_eq : N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) :=
      Nat.prod_primeFactors_pow_factorization (Nat.pos_iff_ne_zero.mp hN1)
    calc
      N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) := hprod_eq
      _ ≤ ∏ p ∈ N.primeFactors, p ^ K := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hexp p hp)
      _ ≤ ∏ p ∈ P, p ^ K := by
          refine Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦ ?_
          exact Nat.one_le_pow K p (Finset.mem_filter.mp hp).2.pos
      _ = M := Finset.prod_pow P K (fun p ↦ p)
  omega

/-! ### Effective Tatuzawa remark (`rem:STBd`) and exponent-slip counterexample -/

private lemma log_lt_sqrt_self {w : ℝ} (hw : 0 < w) : Real.log w < w ^ (1 / 2 : ℝ) := by
  have hw2 : 0 < w ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hw _
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.log (w ^ (1 / 2 : ℝ) / Real.exp 1) ≤ w ^ (1 / 2 : ℝ) / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hw2 he_pos)
  rw [Real.log_div hw2.ne' he_pos.ne', Real.log_exp, Real.log_rpow hw] at h1
  have h2 : Real.log w ≤ (2 / Real.exp 1) * w ^ (1 / 2 : ℝ) := by
    have hdiv : 2 * (w ^ (1 / 2 : ℝ) / Real.exp 1) = (2 / Real.exp 1) * w ^ (1 / 2 : ℝ) := by ring
    linarith
  have h3 : 2 / Real.exp 1 < 1 := (div_lt_one he_pos).mpr (by linarith [Real.exp_one_gt_d9])
  calc
    Real.log w ≤ (2 / Real.exp 1) * w ^ (1 / 2 : ℝ) := h2
    _ < 1 * w ^ (1 / 2 : ℝ) := mul_lt_mul_of_pos_right h3 hw2
    _ = w ^ (1 / 2 : ℝ) := one_mul _

/-- Pure real-analytic step in Remark `\label{rem:STBd}` (repaired exponent): if $c, C_1, p > 0$
satisfy $c / p^{1/12} \le C_1 (\log p) / p^{1/6}$, then $p < (12 C_1 / c)^{24}$. In particular,
setting $c = 1 / 20$ yields $p < (240 C_1)^{24}$ (rather than $(120 C_1)^{12}$). -/
theorem lt_pow_twentyfour_of_div_rpow_le {c C₁ p : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁) (hp : 0 < p)
    (hineq : c / p ^ (1 / 12 : ℝ) ≤ C₁ * Real.log p / p ^ (1 / 6 : ℝ)) :
    p < (12 * C₁ / c) ^ (24 : ℕ) := by
  set w : ℝ := p ^ (1 / 12 : ℝ)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hp _
  have hw_sq : w * w = p ^ (1 / 6 : ℝ) := by
    simp only [w]
    rw [← Real.rpow_add hp]
    norm_num
  have hw_le : c * w ≤ C₁ * Real.log p := by
    have h1 : c * p ^ (1 / 6 : ℝ) ≤ C₁ * Real.log p * w := by
      have hdiv := (div_le_div_iff₀ hw_pos (Real.rpow_pos_of_pos hp _)).mp hineq
      linarith
    rw [← hw_sq] at h1
    have h2 : (c * w) * w ≤ (C₁ * Real.log p) * w := by linarith
    exact le_of_mul_le_mul_right h2 hw_pos
  have hlog_p : Real.log p = 12 * Real.log w := by
    simp only [w, Real.log_rpow hp]
    ring
  have hw_lt : c * w < 12 * C₁ * w ^ (1 / 2 : ℝ) := by
    have hlt := log_lt_sqrt_self hw_pos
    calc
      c * w ≤ C₁ * (12 * Real.log w) := by rwa [← hlog_p]
      _ = 12 * C₁ * Real.log w := by ring
      _ < 12 * C₁ * w ^ (1 / 2 : ℝ) := mul_lt_mul_of_pos_left hlt (by positivity)
  have hw_half_lt : w ^ (1 / 2 : ℝ) < 12 * C₁ / c := by
    have hsq : w ^ (1 / 2 : ℝ) * w ^ (1 / 2 : ℝ) = w := by
      rw [← Real.rpow_add hw_pos]
      norm_num
    have hlt' : c * (w ^ (1 / 2 : ℝ) * w ^ (1 / 2 : ℝ)) < (12 * C₁) * w ^ (1 / 2 : ℝ) := by
      rwa [hsq]
    have hmul_lt : c * w ^ (1 / 2 : ℝ) < 12 * C₁ := by
      have : (c * w ^ (1 / 2 : ℝ)) * w ^ (1 / 2 : ℝ) < (12 * C₁) * w ^ (1 / 2 : ℝ) := by
        linarith
      exact lt_of_mul_lt_mul_right this (Real.rpow_pos_of_pos hw_pos _).le
    exact (lt_div_iff₀ hc).mpr (by linarith)
  have hpow := pow_lt_pow_left₀ hw_half_lt (by positivity) (by norm_num : 24 ≠ 0)
  have h24 : (w ^ (1 / 2 : ℝ)) ^ (24 : ℕ) = p := by
    simp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le]
    norm_num
  rwa [h24] at hpow

/-- **Effective Tatuzawa one-exception prime bound (`rem:STBd`, unconditional)**: combining
`exists_LFunction_one_re_le_of_abs_liouvilleConvSum_eq` (`prop:LlamBd`) with the explicit
effective Tatuzawa lower bound at $\delta = 1 / 12$
(`NumberField.BrauerSiegel.exists_atMostOne_exceptional_oddPrime_LFunction_one`), there exist
effective constants $p_1 \ge 3$ and $C_1 > 0$ (witnessing Proposition `\label{prop:LlamBd}`) and
at most one exceptional prime $p_{\mathrm{exc}}$ such that every prime $p \ne p_{\mathrm{exc}}$
with $|\mathcal{L}_\lambda(p)| = p - 1$ satisfies
$p < \max\bigl\{p_1,\, e^{12},\, (12 C_1 / c_{\mathrm{Tat}}(1 / 12))^{24}\bigr\}$. -/
theorem exists_atMostOne_exceptional_prime_lt_tatuzawa_bound :
    ∃ (p_exc p₁ : ℕ) (C₁ : ℝ), 3 ≤ p₁ ∧ 0 < C₁ ∧
      (∀ (p : ℕ) [Fact p.Prime], p₁ ≤ p → |liouvilleConvSum p| = (p : ℤ) - 1 →
        ((legendreChar p).LFunction 1).re ≤ C₁ * Real.log p / (p : ℝ) ^ (1 / 6 : ℝ)) ∧
      (∀ p : ℕ, p.Prime → p ≠ p_exc → |liouvilleConvSum p| = (p : ℤ) - 1 →
        (p : ℝ) < max (max (p₁ : ℝ) (Real.exp 12))
          ((12 * C₁ / NumberField.BrauerSiegel.tatuzawaConst (1 / 12)) ^ (24 : ℕ))) := by
  obtain ⟨p₁, C₁, hp₁, hC₁, hLlam⟩ := exists_LFunction_one_re_le_of_abs_liouvilleConvSum_eq
  obtain ⟨p_exc, hTat⟩ :=
    NumberField.BrauerSiegel.exists_atMostOne_exceptional_oddPrime_LFunction_one
      (δ := (1 / 12 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨p_exc, p₁, C₁, hp₁, hC₁, hLlam, fun p hp hp_ne hEq ↦ ?_⟩
  by_cases hlt1 : (p : ℝ) < p₁
  · exact lt_of_lt_of_le hlt1 (le_trans (le_max_left _ _) (le_max_left _ _))
  push Not at hlt1
  have hp1_le : p₁ ≤ p := Nat.cast_le.mp hlt1
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hup := hLlam p hp1_le hEq
  set D : ℤ := TauCeti.Multiquadratic.oddPrimeDiscriminant p
  have hD : Int.IsFundamentalDiscr D := isFundamentalDiscr_oddPrimeDiscriminant hp hp2
  have : NeZero D.natAbs := hD.neZero_natAbs
  have hlow : NumberField.BrauerSiegel.tatuzawaConst (1 / 12) / (p : ℝ) ^ (1 / 12 : ℝ) ≤
      ((legendreChar p).LFunction 1).re := by
    have hT := hTat p hp hp2 hD hp_ne
    have heqL := legendreChar_LFunction_eq_fundamentalDiscriminantCharCast (p := p) hp2 1
    simpa [D, heqL] using hT
  have hc_pos : 0 < NumberField.BrauerSiegel.tatuzawaConst (1 / 12) :=
    NumberField.BrauerSiegel.tatuzawaConst_pos (by norm_num)
  have hp_lt := lt_pow_twentyfour_of_div_rpow_le hc_pos hC₁ hp_pos (hlow.trans hup)
  exact lt_of_lt_of_le hp_lt (le_max_right _ _)

/-- **Effective saving above the Tatuzawa threshold (`rem:STBd`)**: outside at most one
exceptional prime $p_{\mathrm{exc}}$, every prime $p \ge \max\{p_1, e^{12},
(12 C_1 / c_{\mathrm{Tat}}(1 / 12))^{24}\}$ satisfies $|\mathcal{L}_\lambda(p)| < p - 1$. -/
theorem exists_atMostOne_exceptional_prime_lt_of_ge :
    ∃ (p_exc p₁ : ℕ) (C₁ : ℝ), 3 ≤ p₁ ∧ 0 < C₁ ∧
      (∀ (p : ℕ) [Fact p.Prime], p₁ ≤ p → |liouvilleConvSum p| = (p : ℤ) - 1 →
        ((legendreChar p).LFunction 1).re ≤ C₁ * Real.log p / (p : ℝ) ^ (1 / 6 : ℝ)) ∧
      ∀ p : ℕ, p.Prime → p ≠ p_exc →
        max (max (p₁ : ℝ) (Real.exp 12))
          ((12 * C₁ / NumberField.BrauerSiegel.tatuzawaConst (1 / 12)) ^ (24 : ℕ)) ≤ (p : ℝ) →
        |liouvilleConvSum p| < (p : ℤ) - 1 := by
  obtain ⟨p_exc, p₁, C₁, hp₁, hC₁, hLlam, hbd⟩ :=
    exists_atMostOne_exceptional_prime_lt_tatuzawa_bound
  refine ⟨p_exc, p₁, C₁, hp₁, hC₁, hLlam, fun p hp hp_ne hge ↦ ?_⟩
  have hle : |liouvilleConvSum p| ≤ (p : ℤ) - 1 := abs_liouvilleConvSum_le_sub_one hp.one_lt.le
  refine lt_of_le_of_ne hle fun hEq ↦ ?_
  linarith [hbd p hp hp_ne hEq]

/-- Counterexample for the intermediate inequality and exponent in Remark `\label{rem:STBd}`
(`LGConjV5.tex`, lines 450--452): there exists a prime $p \ge e^{12}$ such that for $C_1 = 1$,
Tatuzawa's lower bound $\frac{1}{20 p^{1/12}}$ lies below the Proposition `\label{prop:LlamBd}`
upper bound $\frac{C_1 \log p}{p^{1/6}}$, yet both $p^{1/6} > 20 C_1 \log p$ and
$p > \max\{1, e^{12}, (120 C_1)^{12}\}$. -/
theorem exists_prime_counterexample_rem_STBd_exponent :
    ∃ p : ℕ, p.Prime ∧ Real.exp 12 ≤ (p : ℝ) ∧
      (1 / 20 : ℝ) / (p : ℝ) ^ (1 / 12 : ℝ) ≤ (1 : ℝ) * Real.log p / (p : ℝ) ^ (1 / 6 : ℝ) ∧
      20 * (1 : ℝ) * Real.log p < (p : ℝ) ^ (1 / 6 : ℝ) ∧
      max (max (1 : ℝ) (Real.exp 12)) ((120 * (1 : ℝ)) ^ (12 : ℕ)) < (p : ℝ) := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 84) (by norm_num)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge : ((2 : ℝ) ^ (84 : ℕ)) ≤ (p : ℝ) := by exact_mod_cast hgt.le
  have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ (85 : ℕ) := by
    have : p ≤ 2 ^ 85 := by simpa [pow_succ'] using hle
    exact_mod_cast this
  have hexp12_lt : Real.exp 12 < (2 : ℝ) ^ (84 : ℕ) := by
    have h1 : Real.exp 12 = (Real.exp 1) ^ (12 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (Real.exp 1) ^ (12 : ℕ) < (3 : ℝ) ^ (12 : ℕ) :=
      pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
    exact lt_trans h2 (by norm_num)
  have h120_lt : (120 * (1 : ℝ)) ^ (12 : ℕ) < (2 : ℝ) ^ (84 : ℕ) := by
    have h1 : (120 : ℝ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have h2 : (120 : ℝ) ^ (12 : ℕ) < ((2 : ℝ) ^ (7 : ℕ)) ^ (12 : ℕ) :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    simpa [← pow_mul] using h2
  have hlog_ge : 50 ≤ Real.log p := by
    have h1 : Real.log ((2 : ℝ) ^ (84 : ℕ)) ≤ Real.log p :=
      Real.log_le_log (by positivity) hp_ge
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_two_gt_d9]
  have hlog_le : Real.log p ≤ 60 := by
    have h1 : Real.log p ≤ Real.log ((2 : ℝ) ^ (85 : ℕ)) :=
      Real.log_le_log hp_pos hp_le
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith [Real.log_two_lt_d9]
  have hp12_le : (p : ℝ) ^ (1 / 12 : ℝ) ≤ 256 := by
    have h1 : (p : ℝ) ^ (1 / 12 : ℝ) ≤ ((2 : ℝ) ^ (96 : ℕ)) ^ (1 / 12 : ℝ) :=
      Real.rpow_le_rpow hp_pos.le (hp_le.trans (by norm_num)) (by norm_num)
    have h2 : ((2 : ℝ) ^ (96 : ℕ)) ^ (1 / 12 : ℝ) = 256 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  have hp6_ge : (16384 : ℝ) ≤ (p : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (84 : ℕ)) ^ (1 / 6 : ℝ) ≤ (p : ℝ) ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hp_ge (by norm_num)
    have h2 : ((2 : ℝ) ^ (84 : ℕ)) ^ (1 / 6 : ℝ) = 16384 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    linarith
  refine ⟨p, hp, hexp12_lt.le.trans hp_ge, ?_, by linarith, ?_⟩
  · rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp_pos _) (Real.rpow_pos_of_pos hp_pos _)]
    have hrp : (p : ℝ) ^ (1 / 12 : ℝ) * (p : ℝ) ^ (1 / 12 : ℝ) = (p : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hp_pos]; norm_num
    rw [← hrp, one_mul]
    have hpos12 : 0 < (p : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    nlinarith
  · exact max_lt (max_lt (lt_of_lt_of_le (by norm_num) hp_ge) (lt_of_lt_of_le hexp12_lt hp_ge))
      (lt_of_lt_of_le h120_lt hp_ge)

end Papers.arxiv_2404_12117
