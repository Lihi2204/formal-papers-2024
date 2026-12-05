module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "Solutions to a Romanoff type
   problem", arXiv:2403.12874, https://arxiv.org/abs/2403.12874, DOI:
   https://doi.org/10.4064/aa240319-3-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2403_12874.Defs

import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Tactic

/-!
# Primorial Blocks, Lower Bound, and the c-Condition

Formalization of the primorial-block set construction, block cardinality monotonicity, cutoff
estimates, lower bound on $\mathcal{B}(x)$, and verification of the $c$-condition from Section 3
(together with the exponent comparison from Section 1) of Yuchen Ding, *Solutions to a Romanoff
type problem* (`arXiv:2403.12874`, `main.tex`).

## Main declarations

* `Papers.arxiv_2403_12874.oneIdxPrime`, `Papers.arxiv_2403_12874.oneIdxPrimorial`: 1-indexed
  primes $p_i$ and primorials $d_t = p_1 \cdots p_t$, with divisibility, squarefreeness,
  prime-factor and divisor-count formulas, Chebyshev $\theta$-bridge
  `Papers.arxiv_2403_12874.log_oneIdxPrimorial_eq_theta`, and Prime Number Theorem asymptotics
  `Papers.arxiv_2403_12874.oneIdxPrime_isEquivalent_mul_log`,
  `Papers.arxiv_2403_12874.log_oneIdxPrimorial_isEquivalent_mul_log`,
  `Papers.arxiv_2403_12874.oneIdxPrimorial_lt_exp_two_mul_log`, and
  `Papers.arxiv_2403_12874.exp_two_thirds_mul_log_lt_oneIdxPrimorial`.
* `Papers.arxiv_2403_12874.romanoffBlock`, `Papers.arxiv_2403_12874.romanoffSet`: disjoint
  blocks $\mathcal{B}_j = \{n \in \mathbb{N} : d_j \mid n\} \cap [\exp(j^m), \exp((j+1)^m))$ and
  their union $\mathcal{B} = \bigcup_{j \ge 1} \mathcal{B}_j$, with cardinality bounds
  `Papers.arxiv_2403_12874.romanoffBlock_card_ge`,
  `Papers.arxiv_2403_12874.romanoffBlock_card_le`,
  `Papers.arxiv_2403_12874.countingFn_romanoffBlock_le`,
  `Papers.arxiv_2403_12874.romanoffBlock_ncard_le_exp_div`, and eventual strict monotonicity
  `Papers.arxiv_2403_12874.romanoffBlock_card_strictMono`.
* `Papers.arxiv_2403_12874.rpow_one_sub_lt_mul_exp_neg`,
  `Papers.arxiv_2403_12874.tendsto_floor_log_rpow_atTop`,
  `Papers.arxiv_2403_12874.log_cutoff_eventually`,
  `Papers.arxiv_2403_12874.primorial_cutoff_upper`,
  `Papers.arxiv_2403_12874.primorial_pred_cutoff_lower`: logarithmic block-index cutoff
  $\ell = \lfloor (\log x)^{1/m} \rfloor_+$ and eventual primorial bounds at $\ell$ and $\ell - 1$.
* `Papers.arxiv_2403_12874.countingFn_romanoffSet_lower_bound`,
  `Papers.arxiv_2403_12874.satisfiesCCondition_romanoffSet`: lower bound
  $\mathcal{B}(x) \ge \frac{1}{2} x \exp(-(2/m)(\log x)^{1/m}\log\log x)$ and proof that
  $\mathcal{B}$ satisfies the $c$-condition with $c = 1/2$ and $C = 1/2$.

## Source correspondence

`main.tex` (`arXiv:2403.12874`, Section 1 & Section 3):
* Post-`\label{th2}` comparison $x\exp(-(2/m)(\log x)^{1/m}\log\log x) > x^{1-\varepsilon}$
  (Section 1): `Papers.arxiv_2403_12874.rpow_one_sub_lt_mul_exp_neg`.
* 1-indexed primes $p_i$ and primorials $d_t = p_1 \cdots p_t$ (Section 3):
  `Papers.arxiv_2403_12874.oneIdxPrime`, `Papers.arxiv_2403_12874.oneIdxPrimorial`.
* Blocks $\mathcal{B}_j$ and $\mathcal{B} = \bigcup_{j=1}^{\infty} \mathcal{B}_j$ (Section 3):
  `Papers.arxiv_2403_12874.romanoffBlock`, `Papers.arxiv_2403_12874.romanoffSet`.
* `\label{new19-1}`: `Papers.arxiv_2403_12874.romanoffBlock_card_strictMono`.
* `\label{eq0}`–`\label{eq1}`: `Papers.arxiv_2403_12874.tendsto_floor_log_rpow_atTop`,
  `Papers.arxiv_2403_12874.log_cutoff_eventually`.
* `\label{eq2}`: `Papers.arxiv_2403_12874.oneIdxPrimorial_lt_exp_two_mul_log`,
  `Papers.arxiv_2403_12874.primorial_cutoff_upper`.
* `\label{new19-2}`: `Papers.arxiv_2403_12874.exp_two_thirds_mul_log_lt_oneIdxPrimorial`,
  `Papers.arxiv_2403_12874.primorial_pred_cutoff_lower`.
* `\label{eq3}` and lower bound on $\mathcal{B}(x)$:
  `Papers.arxiv_2403_12874.countingFn_romanoffSet_lower_bound`.
* Verification of the $c$-condition $\mathcal{B}(x/2) \ge \mathcal{B}(x)/2$ (Section 3):
  `Papers.arxiv_2403_12874.satisfiesCCondition_romanoffSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_12874

open Filter Finset
open scoped Asymptotics

/-! ### 1-indexed primes and primorials -/

/-- The 1-indexed $i$-th prime $p_i = \mathrm{Nat.nth\ Nat.Prime}\ (i - 1)$ for $i \ge 1$ (with
$p_1 = 2$, and totalized at $i = 0$ to $2$). -/
noncomputable def oneIdxPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i - 1)

/-- Defining equation for `oneIdxPrime`. -/
lemma oneIdxPrime_def (i : ℕ) : oneIdxPrime i = Nat.nth Nat.Prime (i - 1) := rfl

/-- The first 1-indexed prime is $2$. -/
@[simp, grind =]
lemma oneIdxPrime_one : oneIdxPrime 1 = 2 := by simp [oneIdxPrime_def]

/-- The second 1-indexed prime is $3$. -/
theorem oneIdxPrime_two : oneIdxPrime 2 = 3 := by simp [oneIdxPrime_def]

/-- Every value of `oneIdxPrime` is prime. -/
lemma oneIdxPrime_prime (i : ℕ) : (oneIdxPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i - 1)

/-- Strict monotonicity of `oneIdxPrime` on $\{i \in \mathbb{N} \mid 1 \le i\}$. -/
lemma oneIdxPrime_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    oneIdxPrime i < oneIdxPrime j :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega)

/-- Monotonicity of `oneIdxPrime` on $\{i \in \mathbb{N} \mid 1 \le i\}$. -/
lemma oneIdxPrime_mono {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    oneIdxPrime i ≤ oneIdxPrime j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (oneIdxPrime_strictMono hi hlt).le

/-- Lower bound $i + 1 \le p_i$ for all $i \ge 1$. -/
lemma add_one_le_oneIdxPrime {i : ℕ} (hi : 1 ≤ i) : i + 1 ≤ oneIdxPrime i := by
  have h := Nat.add_two_le_nth_prime (i - 1)
  rw [oneIdxPrime_def]; omega

/-- For $i \ge 1$, the prime counting function at $p_i$ equals $i$. -/
lemma primeCounting_oneIdxPrime {i : ℕ} (hi : 1 ≤ i) :
    Nat.primeCounting (oneIdxPrime i) = i := by
  have hlt : Nat.primeCounting' (oneIdxPrime i) = i - 1 := Nat.primeCounting'_nth_eq (i - 1)
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
    Nat.count_succ, ite_eq_left (oneIdxPrime_prime i), ← Nat.primeCounting', hlt]
  omega

/-- As $t \to \infty$, `oneIdxPrime t` tends to infinity. -/
lemma tendsto_oneIdxPrime_atTop :
    Tendsto (fun t : ℕ ↦ (oneIdxPrime t : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  refine fun M ↦ ⟨max 1 ⌈M⌉₊, fun t ht ↦ ?_⟩
  have hceil : M ≤ (t : ℝ) :=
    (Nat.le_ceil M).trans (by exact_mod_cast (le_max_right 1 ⌈M⌉₊).trans ht)
  exact hceil.trans (by
    exact_mod_cast (Nat.le_succ t).trans (add_one_le_oneIdxPrime ((le_max_left 1 _).trans ht)))

/-- The 1-indexed primorial $d_t = \prod_{i=1}^t p_i$ (with $d_0 = 1$). -/
noncomputable def oneIdxPrimorial (t : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 t, oneIdxPrime i

/-- Defining equation for `oneIdxPrimorial`. -/
lemma oneIdxPrimorial_def (t : ℕ) :
    oneIdxPrimorial t = ∏ i ∈ Finset.Icc 1 t, oneIdxPrime i := rfl

/-- At $t = 0$, the empty product gives $d_0 = 1$. -/
@[simp, grind =]
lemma oneIdxPrimorial_zero : oneIdxPrimorial 0 = 1 := by simp [oneIdxPrimorial_def]

/-- Recurrence $d_{t+1} = d_t \cdot p_{t+1}$. -/
lemma oneIdxPrimorial_succ (t : ℕ) :
    oneIdxPrimorial (t + 1) = oneIdxPrimorial t * oneIdxPrime (t + 1) := by
  rw [oneIdxPrimorial_def, oneIdxPrimorial_def]
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : t + 1 ∉ Finset.Icc 1 t := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.prod_insert hnot, mul_comm]

/-- Benchmark evaluation: $d_2 = p_1 p_2 = 6$. -/
theorem oneIdxPrimorial_two : oneIdxPrimorial 2 = 6 := by
  rw [oneIdxPrimorial_succ 1, oneIdxPrimorial_succ 0, oneIdxPrimorial_zero,
    one_mul, oneIdxPrime_one, oneIdxPrime_two]

/-- Every primorial $d_t$ is strictly positive. -/
lemma oneIdxPrimorial_pos (t : ℕ) : 0 < oneIdxPrimorial t :=
  Finset.prod_pos fun i _ ↦ (oneIdxPrime_prime i).pos

/-- Every primorial $d_t$ is nonzero. -/
lemma oneIdxPrimorial_ne_zero (t : ℕ) : oneIdxPrimorial t ≠ 0 :=
  (oneIdxPrimorial_pos t).ne'

/-- Divisibility monotonicity: $s \le t \implies d_s \mid d_t$. -/
lemma oneIdxPrimorial_dvd_of_le {s t : ℕ} (hst : s ≤ t) :
    oneIdxPrimorial s ∣ oneIdxPrimorial t :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hst)

/-- Order monotonicity: $s \le t \implies d_s \le d_t$. -/
lemma oneIdxPrimorial_le_of_le {s t : ℕ} (hst : s ≤ t) :
    oneIdxPrimorial s ≤ oneIdxPrimorial t :=
  Nat.le_of_dvd (oneIdxPrimorial_pos t) (oneIdxPrimorial_dvd_of_le hst)

private lemma image_oneIdxPrime_Icc {t : ℕ} (ht : 1 ≤ t) :
    (Finset.Icc 1 t).image oneIdxPrime = Nat.primesLE (oneIdxPrime t) := by
  ext p; simp only [Finset.mem_image, Finset.mem_Icc, Nat.mem_primesLE]
  constructor
  · rintro ⟨i, ⟨hi1, hit⟩, rfl⟩
    exact ⟨oneIdxPrime_mono hi1 hit, oneIdxPrime_prime i⟩
  · rintro ⟨hpt, hp⟩
    have hcount := Nat.nth_count hp
    have hle : Nat.count Nat.Prime p ≤ t - 1 :=
      (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp (hcount.symm ▸ hpt)
    exact ⟨Nat.count Nat.Prime p + 1, ⟨by omega, by omega⟩, by simpa [oneIdxPrime_def] using hcount⟩

private lemma oneIdxPrimorial_eq_primorial {t : ℕ} (ht : 1 ≤ t) :
    oneIdxPrimorial t = primorial (oneIdxPrime t) := by
  rw [oneIdxPrimorial_def, primorial_eq_prod_primesLE, ← image_oneIdxPrime_Icc ht,
    Finset.prod_image]
  intro i₁ hi₁ i₂ hi₂ h
  rw [Finset.coe_Icc, Set.mem_Icc] at hi₁ hi₂
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd h (oneIdxPrime_strictMono hi₁.1 hlt).ne
  · rfl
  · exact absurd h.symm (oneIdxPrime_strictMono hi₂.1 hgt).ne

/-- Every primorial $d_t$ is squarefree. -/
lemma squarefree_oneIdxPrimorial (t : ℕ) : Squarefree (oneIdxPrimorial t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [oneIdxPrimorial_eq_primorial ht]; exact squarefree_primorial (oneIdxPrime t)

/-- For $t \ge 1$, the prime factors of $d_t$ are precisely the primes up to $p_t$. -/
lemma primeFactors_oneIdxPrimorial {t : ℕ} (ht : 1 ≤ t) :
    (oneIdxPrimorial t).primeFactors = Nat.primesLE (oneIdxPrime t) := by
  rw [oneIdxPrimorial_eq_primorial ht]; exact primeFactors_primorial (oneIdxPrime t)

/-- Membership in `(oneIdxPrimorial t).primeFactors` for $t \ge 1$. -/
lemma mem_primeFactors_oneIdxPrimorial_iff {t q : ℕ} (ht : 1 ≤ t) :
    q ∈ (oneIdxPrimorial t).primeFactors ↔ ∃ i ∈ Finset.Icc 1 t, q = oneIdxPrime i := by
  simp only [primeFactors_oneIdxPrimorial ht, ← image_oneIdxPrime_Icc ht, Finset.mem_image, eq_comm]

/-- The number of divisors of $d_t$ is $2^t$. -/
lemma card_divisors_oneIdxPrimorial (t : ℕ) : (oneIdxPrimorial t).divisors.card = 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [oneIdxPrimorial_succ, pow_succ]
    have hcop : (oneIdxPrimorial t).Coprime (oneIdxPrime (t + 1)) := by
      refine Nat.Coprime.symm ((oneIdxPrime_prime (t + 1)).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_)
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact (oneIdxPrime_prime 1).ne_one (Nat.eq_one_of_dvd_one (oneIdxPrimorial_zero ▸ hdvd))
      · have hmem : oneIdxPrime (t + 1) ∈ (oneIdxPrimorial t).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨oneIdxPrime_prime (t + 1), hdvd, oneIdxPrimorial_ne_zero t⟩
        rw [primeFactors_oneIdxPrimorial ht, Nat.mem_primesLE] at hmem
        exact not_le_of_gt (oneIdxPrime_strictMono ht (Nat.lt_succ_self t)) hmem.1
    rw [hcop.card_divisors_mul, ih, Nat.Prime.divisors (oneIdxPrime_prime (t + 1)),
      Finset.card_pair (oneIdxPrime_prime (t + 1)).ne_one.symm]

/-- For $t \ge 1$, $\log d_t = \theta(p_t)$. -/
lemma log_oneIdxPrimorial_eq_theta {t : ℕ} (ht : 1 ≤ t) :
    Real.log (oneIdxPrimorial t : ℝ) = Chebyshev.theta (oneIdxPrime t : ℝ) := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, oneIdxPrimorial_eq_primorial ht]

/-! ### Prime Number Theorem asymptotics for $p_t$ and $\log d_t$ -/

private lemma mul_log_eventually_pos : ∀ᶠ t : ℕ in atTop, 0 < (t : ℝ) * Real.log (t : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with t ht2
  exact mul_pos (by exact_mod_cast (by omega : 0 < t))
    (Real.log_pos (by exact_mod_cast (by omega : 1 < t)))

private lemma tendsto_oneIdxPrime_ratio_one :
    Tendsto (fun t : ℕ ↦ (t : ℝ) / ((oneIdxPrime t : ℝ) / Real.log (oneIdxPrime t : ℝ)))
      atTop (nhds 1) := by
  have h_eq := (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp
    ArithmeticFunction.primeCounting_floor_isEquivalent_div_log
  · refine (h_eq.comp tendsto_oneIdxPrime_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    dsimp only [Function.comp_apply, Pi.div_apply]
    rw [Nat.floor_natCast, primeCounting_oneIdxPrime ht]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
    exact (div_pos (by linarith) (Real.log_pos hy)).ne'

private lemma tendsto_log_oneIdxPrime_div_log :
    Tendsto (fun t : ℕ ↦ Real.log (oneIdxPrime t : ℝ) / Real.log (t : ℝ)) atTop (nhds 1) := by
  have hlogp_top : Tendsto (fun t : ℕ ↦ Real.log (oneIdxPrime t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_oneIdxPrime_atTop
  have hlog_f : Tendsto (fun t : ℕ ↦
      Real.log ((t : ℝ) / ((oneIdxPrime t : ℝ) / Real.log (oneIdxPrime t : ℝ))))
      atTop (nhds 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_oneIdxPrime_ratio_one
  have hdiv1 := hlog_f.div_atTop hlogp_top
  have hlog_div : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hdiv2 := hlog_div.comp hlogp_top
  have hinv_ratio : Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / Real.log (oneIdxPrime t : ℝ))
      atTop (nhds 1) := by
    have hcomb := (tendsto_const_nhds (x := (1 : ℝ)).add hdiv1).sub hdiv2
    rw [add_zero, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with t ht2
    dsimp only [Function.comp_apply]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    have hp_pos : (0 : ℝ) < (oneIdxPrime t : ℝ) := by exact_mod_cast (oneIdxPrime_prime t).pos
    have hlogp_pos : 0 < Real.log (oneIdxPrime t : ℝ) :=
      Real.log_pos (by exact_mod_cast (oneIdxPrime_prime t).one_lt)
    rw [Real.log_div ht_pos.ne' (div_pos hp_pos hlogp_pos).ne',
      Real.log_div hp_pos.ne' hlogp_pos.ne']
    have hne := hlogp_pos.ne'
    field_simp; ring
  have hres := hinv_ratio.inv₀ one_ne_zero
  rw [inv_one] at hres
  exact hres.congr fun _ ↦ inv_div _ _

/-- The Prime Number Theorem for the 1-indexed primes: $p_t \sim t \log t$ as $t \to \infty$. -/
theorem oneIdxPrime_isEquivalent_mul_log :
    (fun t : ℕ ↦ (oneIdxPrime t : ℝ)) ~[atTop] (fun t : ℕ ↦ (t : ℝ) * Real.log (t : ℝ)) := by
  have hinv := tendsto_oneIdxPrime_ratio_one.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hmul := hinv.mul tendsto_log_oneIdxPrime_div_log
  rw [one_mul] at hmul
  rw [Asymptotics.isEquivalent_iff_tendsto_one (mul_log_eventually_pos.mono fun _ h ↦ h.ne')]
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with t ht2
  have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hlogp_ne : Real.log (oneIdxPrime t : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (oneIdxPrime_prime t).one_lt)).ne'
  have hlogt_ne : Real.log (t : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < t))).ne'
  dsimp only [Pi.div_apply]; field_simp

/-- Logarithmic primorial asymptotic $\log d_t \sim t \log t$ as $t \to \infty$. -/
theorem log_oneIdxPrimorial_isEquivalent_mul_log :
    (fun t : ℕ ↦ Real.log (oneIdxPrimorial t : ℝ)) ~[atTop]
      (fun t : ℕ ↦ (t : ℝ) * Real.log (t : ℝ)) := by
  refine ((ArithmeticFunction.theta_isEquivalent_id.comp_tendsto
    tendsto_oneIdxPrime_atTop).congr_left ?_).trans oneIdxPrime_isEquivalent_mul_log
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  exact (log_oneIdxPrimorial_eq_theta ht).symm

/-- Eventually as $t \to \infty$, $\log d_t < 2 t \log t$. -/
theorem oneIdxPrimorial_lt_exp_two_mul_log :
    ∀ᶠ t : ℕ in atTop, Real.log (oneIdxPrimorial t : ℝ) < 2 * (t : ℝ) * Real.log (t : ℝ) := by
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one
    (mul_log_eventually_pos.mono fun _ h ↦ h.ne')).mp log_oneIdxPrimorial_isEquivalent_mul_log
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    mul_log_eventually_pos] with t hlt hpos
  linarith [(div_lt_iff₀ hpos).mp hlt]

/-- Eventually as $t \to \infty$, $\frac{2}{3} (t + 1) \log (t + 1) < \log d_t$. -/
theorem exp_two_thirds_mul_log_lt_oneIdxPrimorial :
    ∀ᶠ t : ℕ in atTop,
      (2 / 3 : ℝ) * ((t + 1 : ℕ) : ℝ) * Real.log ((t + 1 : ℕ) : ℝ) <
        Real.log (oneIdxPrimorial t : ℝ) := by
  have hlim1 := (Asymptotics.isEquivalent_iff_tendsto_one
    (mul_log_eventually_pos.mono fun _ h ↦ h.ne')).mp log_oneIdxPrimorial_isEquivalent_mul_log
  have hratio_t : Tendsto (fun t : ℕ ↦ (t : ℝ) / ((t + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) - 1 / ((t + 1 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    rw [sub_zero] at h1; refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t _
    have hne : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
    push_cast; field_simp; ring
  have hratio_log : Tendsto (fun t : ℕ ↦ Real.log ((t + 1 : ℕ) : ℝ) / Real.log (t : ℝ))
      atTop (nhds 1) := by
    have htop : Tendsto (fun t : ℕ ↦ 1 + Real.log 2 / Real.log (t : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with t ht2
      exact (one_le_div (Real.log_pos (by exact_mod_cast (by omega : 1 < t)))).mpr
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < t)) (by exact_mod_cast Nat.le_succ t))
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with t ht2
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hlogt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
      have h2t : ((t + 1 : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ 2 * t)
      have hle := (Real.log_le_log (by positivity) h2t).trans_eq
        (by rw [Real.log_mul two_ne_zero ht_pos.ne', add_comm])
      have hdiv := div_le_div_of_nonneg_right hle hlogt_pos.le
      rwa [add_div, div_self hlogt_pos.ne'] at hdiv
  have hprod := (hlim1.mul hratio_t).mul (hratio_log.inv₀ one_ne_zero)
  rw [one_mul, inv_one, one_mul] at hprod
  filter_upwards [hprod.eventually (lt_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1)),
    eventually_ge_atTop (2 : ℕ)] with t hgt ht2
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have hlogt_ne : Real.log (t : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < t))).ne'
  have hlog1_pos : 0 < Real.log ((t + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < t + 1))
  dsimp only [Pi.div_apply] at hgt
  rw [inv_div, show Real.log (oneIdxPrimorial t : ℝ) / ((t : ℝ) * Real.log (t : ℝ)) *
      ((t : ℝ) / ((t + 1 : ℕ) : ℝ)) * (Real.log (t : ℝ) / Real.log ((t + 1 : ℕ) : ℝ)) =
      Real.log (oneIdxPrimorial t : ℝ) / (((t + 1 : ℕ) : ℝ) * Real.log ((t + 1 : ℕ) : ℝ)) by
    field_simp] at hgt
  linarith [(lt_div_iff₀ (mul_pos ht1_pos hlog1_pos)).mp hgt]

/-! ### Blocks $\mathcal{B}_j$ and construction of $\mathcal{B}$ -/

/-- The $j$-th primorial block $\mathcal{B}_j = \{n \in \mathbb{N} : d_j \mid n\} \cap
[\exp(j^m), \exp((j+1)^m))$. -/
def romanoffBlock (m j : ℕ) : Set ℕ :=
  {n : ℕ | oneIdxPrimorial j ∣ n ∧ Real.exp ((j : ℝ) ^ m) ≤ (n : ℝ) ∧
    (n : ℝ) < Real.exp (((j + 1 : ℕ) : ℝ) ^ m)}

/-- Defining equation for `romanoffBlock`. -/
lemma romanoffBlock_def (m j : ℕ) :
    romanoffBlock m j =
      {n : ℕ | oneIdxPrimorial j ∣ n ∧ Real.exp ((j : ℝ) ^ m) ≤ (n : ℝ) ∧
        (n : ℝ) < Real.exp (((j + 1 : ℕ) : ℝ) ^ m)} := rfl

/-- Membership characterization for `romanoffBlock`. -/
@[simp, grind =]
lemma mem_romanoffBlock_iff {m j n : ℕ} :
    n ∈ romanoffBlock m j ↔ oneIdxPrimorial j ∣ n ∧ Real.exp ((j : ℝ) ^ m) ≤ (n : ℝ) ∧
      (n : ℝ) < Real.exp (((j + 1 : ℕ) : ℝ) ^ m) := Iff.rfl

/-- The block-primorial set $\mathcal{B} = \bigcup_{j=1}^{\infty} \mathcal{B}_j$. -/
def romanoffSet (m : ℕ) : Set ℕ :=
  ⋃ j ∈ Set.Ici (1 : ℕ), romanoffBlock m j

/-- Defining equation for `romanoffSet`. -/
lemma romanoffSet_def (m : ℕ) :
    romanoffSet m = ⋃ j ∈ Set.Ici (1 : ℕ), romanoffBlock m j := rfl

/-- Membership characterization for `romanoffSet`. -/
@[simp, grind =]
lemma mem_romanoffSet_iff {m n : ℕ} :
    n ∈ romanoffSet m ↔ ∃ j : ℕ, 1 ≤ j ∧ n ∈ romanoffBlock m j := by
  simp only [romanoffSet_def, Set.mem_iUnion, Set.mem_Ici, exists_prop]

/-- Distinct blocks `romanoffBlock m j` ($j \ne k$) are disjoint. -/
lemma romanoffBlock_disjoint {m j k : ℕ} (hjk : j ≠ k) :
    Disjoint (romanoffBlock m j) (romanoffBlock m k) := by
  rw [Set.disjoint_left]
  intro n hnj hnk
  rw [mem_romanoffBlock_iff] at hnj hnk
  wlog hlt : j < k generalizing j k
  · exact this hjk.symm hnk hnj (lt_of_le_of_ne (not_lt.mp hlt) hjk.symm)
  have hpow : (((j + 1 : ℕ) : ℝ) ^ m) ≤ (k : ℝ) ^ m := by
    exact_mod_cast Nat.pow_le_pow_left hlt m
  linarith [hnj.2.2, hnk.2.1, Real.exp_le_exp.mpr hpow]

/-- Every element of `romanoffBlock m j` is at least $1$. -/
lemma one_le_of_mem_romanoffBlock {m j n : ℕ} (hn : n ∈ romanoffBlock m j) : 1 ≤ n := by
  exact_mod_cast (Real.one_le_exp (by positivity)).trans (mem_romanoffBlock_iff.mp hn).2.1

/-- Each block `romanoffBlock m j` is finite. -/
lemma romanoffBlock_finite (m j : ℕ) : (romanoffBlock m j).Finite :=
  (Set.finite_Iio ⌈Real.exp (((j + 1 : ℕ) : ℝ) ^ m)⌉₊).subset fun _ hn ↦
    Set.mem_Iio.mpr (Nat.lt_ceil.mpr (mem_romanoffBlock_iff.mp hn).2.2)

/-- When $x \ge \exp((j + 1)^m)$, the cardinality of `romanoffBlock m j` agrees with
`countingFn (romanoffBlock m j) x`. -/
lemma romanoffBlock_ncard_eq_countingFn (m j : ℕ) {x : ℝ}
    (hx : Real.exp (((j + 1 : ℕ) : ℝ) ^ m) ≤ x) :
    (romanoffBlock m j).ncard = countingFn (romanoffBlock m j) x := by
  rw [countingFn_eq_ncard]
  congr 1; ext n; simp only [Set.mem_inter_iff, Set.mem_Icc]
  exact ⟨fun hn ↦ ⟨hn, one_le_of_mem_romanoffBlock hn,
    Nat.le_floor ((mem_romanoffBlock_iff.mp hn).2.2.le.trans hx)⟩, fun h ↦ h.1⟩

private lemma card_dvd_Icc_one (d M : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 M).filter (fun n ↦ d ∣ n)).card = M / d := by
  have himg : ((Finset.Icc 1 M).filter (fun n ↦ d ∣ n)) =
      (Finset.Icc 1 (M / d)).image (fun k ↦ d * k) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn1, hnM⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd).mpr (by linarith)⟩, rfl⟩
      by_contra hk0; have hk : k = 0 := by omega
      subst hk; omega
    · rintro ⟨k, ⟨hk1, hkM⟩, rfl⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega)),
        (mul_comm d k).trans_le ((Nat.le_div_iff_mul_le hd).mp hkM)⟩, dvd_mul_right d k⟩
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Icc,
    Nat.add_sub_cancel]

private lemma floor_div_natCast (d : ℕ) (hd : 0 < d) {y : ℝ} (hy : 0 ≤ y) :
    ⌊y⌋₊ / d = ⌊y / (d : ℝ)⌋₊ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  apply le_antisymm
  · rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hd_pos]
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊y⌋₊ d) (Nat.floor_le hy)
  · rw [Nat.le_div_iff_mul_le hd, Nat.le_floor_iff hy]
    exact_mod_cast (le_div_iff₀ hd_pos).mp (Nat.floor_le (by positivity))

private lemma card_dvd_Ioc_real_le (d : ℕ) (hd : 0 < d) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) :
    (((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n ↦ d ∣ n)).card : ℝ) ≤ (B - A) / (d : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hB0 : 0 ≤ B := hA.trans hAB
  have hfloor : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_mono hAB
  have hdisj : Disjoint ((Finset.Icc 1 ⌊A⌋₊).filter (fun n ↦ d ∣ n))
      ((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n ↦ d ∣ n)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hunion : ((Finset.Icc 1 ⌊B⌋₊).filter (fun n ↦ d ∣ n)) =
      ((Finset.Icc 1 ⌊A⌋₊).filter (fun n ↦ d ∣ n)) ∪
        ((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n ↦ d ∣ n)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    by_cases hdvd : d ∣ n <;> simp [hdvd]; omega
  have hcard_eq : ((Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter (fun n ↦ d ∣ n)).card = ⌊B⌋₊ / d - ⌊A⌋₊ / d := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, card_dvd_Icc_one d ⌊B⌋₊ hd,
      card_dvd_Icc_one d ⌊A⌋₊ hd] at h
    omega
  rw [hcard_eq, floor_div_natCast d hd hB0, floor_div_natCast d hd hA,
    Nat.cast_sub (Nat.floor_mono (div_le_div_of_nonneg_right hAB hd_pos.le))]
  linarith [Nat.floor_le (div_nonneg hB0 hd_pos.le), Nat.lt_floor_add_one (A / (d : ℝ)),
    show (B - A) / (d : ℝ) = B / (d : ℝ) - A / (d : ℝ) by ring]

private lemma card_dvd_Ico_real_eq (d : ℕ) (hd : 0 < d) {A B : ℝ} (hA : 0 < A) :
    ((Finset.Icc 1 ⌊B⌋₊).filter (fun n ↦ d ∣ n ∧ A ≤ (n : ℝ) ∧ (n : ℝ) < B)).card =
      ⌈B / (d : ℝ)⌉₊ - ⌈A / (d : ℝ)⌉₊ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have himg : ((Finset.Icc 1 ⌊B⌋₊).filter (fun n ↦ d ∣ n ∧ A ≤ (n : ℝ) ∧ (n : ℝ) < B)) =
      (Finset.Ico ⌈A / (d : ℝ)⌉₊ ⌈B / (d : ℝ)⌉₊).image (fun k ↦ d * k) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨k, rfl⟩, hAn, hnB⟩
      exact ⟨k, ⟨Nat.ceil_le.mpr ((div_le_iff₀' hd_pos).mpr (by exact_mod_cast hAn)),
        Nat.lt_ceil.mpr ((lt_div_iff₀' hd_pos).mpr (by exact_mod_cast hnB))⟩, rfl⟩
    · rintro ⟨k, ⟨hkA, hkB⟩, rfl⟩
      have hAn : A ≤ ((d * k : ℕ) : ℝ) := by
        push_cast; exact (div_le_iff₀' hd_pos).mp (Nat.ceil_le.mp hkA)
      have hnB : ((d * k : ℕ) : ℝ) < B := by
        push_cast; exact (lt_div_iff₀' hd_pos).mp (Nat.lt_ceil.mp hkB)
      have hk0 : 0 < k := by
        by_contra hk0'; have hk_eq : k = 0 := by omega
        subst hk_eq; simp only [Nat.cast_zero, mul_zero] at hAn; linarith
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' hk0.ne'),
        Nat.le_floor hnB.le⟩, dvd_mul_right d k, hAn, hnB⟩
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Nat.card_Ico]

private lemma card_dvd_Ico_real_ge (d : ℕ) (hd : 0 < d) {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    (B - A) / (d : ℝ) - 1 ≤
      (((Finset.Icc 1 ⌊B⌋₊).filter (fun n ↦ d ∣ n ∧ A ≤ (n : ℝ) ∧ (n : ℝ) < B)).card : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [card_dvd_Ico_real_eq d hd hA,
    Nat.cast_sub (Nat.ceil_mono (div_le_div_of_nonneg_right hAB hd_pos.le))]
  linarith [Nat.le_ceil (B / (d : ℝ)), Nat.ceil_lt_add_one (div_nonneg hA.le hd_pos.le),
    show (B - A) / (d : ℝ) = B / (d : ℝ) - A / (d : ℝ) by ring]

private lemma countingFn_romanoffBlock_ge (m k : ℕ) {z : ℝ}
    (hlo : Real.exp ((k : ℝ) ^ m) ≤ z) (hhi : z ≤ Real.exp (((k + 1 : ℕ) : ℝ) ^ m)) :
    (z - Real.exp ((k : ℝ) ^ m)) / (oneIdxPrimorial k : ℝ) - 1 ≤
      (countingFn (romanoffBlock m k) z : ℝ) := by
  classical
  have hsub : (Finset.Icc 1 ⌊z⌋₊).filter
        (fun n ↦ oneIdxPrimorial k ∣ n ∧ Real.exp ((k : ℝ) ^ m) ≤ (n : ℝ) ∧ (n : ℝ) < z) ⊆
      (Finset.Icc 1 ⌊z⌋₊).filter (· ∈ romanoffBlock m k) := by
    intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc, mem_romanoffBlock_iff] at hn ⊢
    exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.trans_le hhi⟩
  have hcard := Finset.card_le_card hsub
  rw [← countingFn_def] at hcard
  exact (card_dvd_Ico_real_ge (oneIdxPrimorial k) (oneIdxPrimorial_pos k)
    (Real.exp_pos _) hlo).trans (by exact_mod_cast hcard)

/-- Lower bound on the cardinality of the $j$-th block $\mathcal{B}_j$. -/
theorem romanoffBlock_card_ge (m j : ℕ) :
    (Real.exp (((j + 1 : ℕ) : ℝ) ^ m) - Real.exp ((j : ℝ) ^ m)) / (oneIdxPrimorial j : ℝ) - 1 ≤
      ((romanoffBlock m j).ncard : ℝ) := by
  rw [romanoffBlock_ncard_eq_countingFn m j le_rfl]
  exact countingFn_romanoffBlock_ge m j
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ (Nat.cast_nonneg j)
      (by exact_mod_cast Nat.le_succ j) m)) le_rfl

/-- Upper bound on the cardinality of the $j$-th block $\mathcal{B}_j$. -/
theorem romanoffBlock_card_le (m j : ℕ) :
    ((romanoffBlock m j).ncard : ℝ) ≤
      (Real.exp (((j + 1 : ℕ) : ℝ) ^ m) - Real.exp ((j : ℝ) ^ m)) /
        (oneIdxPrimorial j : ℝ) + 1 := by
  set A := Real.exp ((j : ℝ) ^ m)
  set B := Real.exp (((j + 1 : ℕ) : ℝ) ^ m)
  set d := oneIdxPrimorial j
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast oneIdxPrimorial_pos j
  have hAB : A ≤ B :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast Nat.le_succ j) m)
  have hcard_eq : (romanoffBlock m j).ncard = ⌈B / (d : ℝ)⌉₊ - ⌈A / (d : ℝ)⌉₊ := by
    classical
    rw [romanoffBlock_ncard_eq_countingFn m j le_rfl, countingFn_def,
      ← card_dvd_Ico_real_eq d (oneIdxPrimorial_pos j) (Real.exp_pos _)]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ mem_romanoffBlock_iff)
  rw [hcard_eq, Nat.cast_sub (Nat.ceil_mono (div_le_div_of_nonneg_right hAB hd_pos.le))]
  linarith [Nat.ceil_lt_add_one (div_nonneg (Real.exp_pos _).le hd_pos.le : 0 ≤ B / (d : ℝ)),
    Nat.le_ceil (A / (d : ℝ)), show (B - A) / (d : ℝ) = B / (d : ℝ) - A / (d : ℝ) by ring]

/-- Upper bound $\mathcal{B}_j(x) \le x / d_j$ on the counting function of `romanoffBlock m j`
for all $x \ge 0$. -/
theorem countingFn_romanoffBlock_le (m j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (countingFn (romanoffBlock m j) x : ℝ) ≤ x / (oneIdxPrimorial j : ℝ) := by
  classical
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ romanoffBlock m j) ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ oneIdxPrimorial j ∣ n) := fun n hn ↦ by
    simp only [Finset.mem_filter, mem_romanoffBlock_iff] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
  have hcard := Finset.card_le_card hsub
  rw [← countingFn_def, card_dvd_Icc_one _ _ (oneIdxPrimorial_pos j),
    floor_div_natCast _ (oneIdxPrimorial_pos j) hx] at hcard
  exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (div_nonneg hx (Nat.cast_nonneg _)))

/-- Ratio upper bound $|\mathcal{B}_j| \le \exp((j+1)^m) / d_j$. -/
theorem romanoffBlock_ncard_le_exp_div (m j : ℕ) :
    ((romanoffBlock m j).ncard : ℝ) ≤
      Real.exp (((j + 1 : ℕ) : ℝ) ^ m) / (oneIdxPrimorial j : ℝ) := by
  rw [romanoffBlock_ncard_eq_countingFn m j le_rfl]
  exact countingFn_romanoffBlock_le m j (Real.exp_pos _).le

private lemma succ_pow_sub_pow_ge (j m : ℕ) (hm : 2 ≤ m) :
    2 * j + 3 ≤ (j + 2) ^ m - (j + 1) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h1 : (j + 1) ^ 2 ≤ (j + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    zify [h1]; ring_nf; omega
  | succ k hk ih =>
    have h1 : (j + 1) ^ k ≤ (j + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : (j + 1) ^ (k + 1) ≤ (j + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) (k + 1)
    refine ih.trans ?_; zify [h1, h2]
    have hdiff_nn : 0 ≤ (j + 2 : ℤ) ^ k - (j + 1 : ℤ) ^ k := sub_nonneg.mpr (by exact_mod_cast h1)
    have hpow_nn : (0 : ℤ) ≤ (j + 1 : ℤ) ^ k := pow_nonneg (by positivity) k
    have h_eq : ((j + 2 : ℤ) ^ (k + 1) - (j + 1 : ℤ) ^ (k + 1)) =
        ((j + 2 : ℤ) ^ k - (j + 1 : ℤ) ^ k) * ((j : ℤ) + 2) + (j + 1 : ℤ) ^ k := by ring
    nlinarith [show (0 : ℤ) ≤ (j : ℤ) from Nat.cast_nonneg j]

private lemma eventually_const_mul_primorial_le_exp_pow {m : ℕ} (hm : 2 ≤ m) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ t : ℕ in atTop, C * (oneIdxPrimorial t : ℝ) ≤ Real.exp ((t : ℝ) ^ m) := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  filter_upwards [oneIdxPrimorial_lt_exp_two_mul_log,
    (h0.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop (max 2 ⌈|Real.log C| + 1⌉₊)] with t hd hlt ht
  have ht2 : 2 ≤ t := (le_max_left 2 _).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlog_lt : Real.log (t : ℝ) < (1 / 4 : ℝ) * (t : ℝ) := (div_lt_iff₀ ht_pos).mp hlt
  have hlogC : Real.log C + 1 ≤ (t : ℝ) := by
    have hceil : |Real.log C| + 1 ≤ (t : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 2 _).trans ht))
    linarith [le_abs_self (Real.log C)]
  have hd_pos : (0 : ℝ) < (oneIdxPrimorial t : ℝ) := by exact_mod_cast oneIdxPrimorial_pos t
  rw [← Real.exp_log (mul_pos hC hd_pos)]
  refine Real.exp_le_exp.mpr ?_
  have hsq_le_m : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ m := by exact_mod_cast Nat.pow_le_pow_right (by omega) hm
  have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  rw [Real.log_mul hC.ne' hd_pos.ne']; nlinarith

private lemma strictMono_aux_bounds {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ j : ℕ in atTop,
      (oneIdxPrime (j + 1) : ℝ) + 2 ≤ Real.exp ((j : ℝ) + 2) ∧
        (2 : ℝ) * (oneIdxPrimorial (j + 1) : ℝ) ≤ Real.exp (((j + 1 : ℕ) : ℝ) ^ m) := by
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one
    (mul_log_eventually_pos.mono fun _ h ↦ h.ne')).mp oneIdxPrime_isEquivalent_mul_log
  have hp_ev := ((tendsto_add_atTop_nat 1).eventually
    (hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))).and
    ((tendsto_add_atTop_nat 1).eventually mul_log_eventually_pos)
  filter_upwards [hp_ev, (tendsto_add_atTop_nat 1).eventually
      (eventually_const_mul_primorial_le_exp_pow hm (by norm_num : (0 : ℝ) < 2)),
    eventually_ge_atTop (12 : ℕ)] with j ⟨hjp_div, hden_pos⟩ hjd hj12
  refine ⟨?_, hjd⟩
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  have hjp : (oneIdxPrime (j + 1) : ℝ) < 2 * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) := by
    linarith [(div_lt_iff₀ hden_pos).mp hjp_div]
  have hmul := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hj1_pos).trans (sub_le_self ((j + 1 : ℕ) : ℝ) zero_le_one))
    (by positivity : 0 ≤ 2 * ((j + 1 : ℕ) : ℝ))
  have hexp_cub : ((j : ℝ) + 2) ^ 3 / 6 ≤ Real.exp ((j : ℝ) + 2) := by
    simpa [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num] using
      Real.pow_div_factorial_le_exp ((j : ℝ) + 2) (by positivity) 3
  have hj_ge12 : (12 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj12
  rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring] at hjp hmul
  nlinarith

/-- For $m \ge 2$, the block cardinalities $|\mathcal{B}_j|$ are strictly increasing from some
index $j_0 \ge 1$ onward. -/
theorem romanoffBlock_card_strictMono {m : ℕ} (hm : 2 ≤ m) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      (romanoffBlock m j).ncard < (romanoffBlock m (j + 1)).ncard := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (strictMono_aux_bounds hm)
  refine ⟨max 1 j₀, le_max_left 1 j₀, fun j hj ↦ ?_⟩
  obtain ⟨hp_exp, hd_exp⟩ := hj₀ j ((le_max_right 1 j₀).trans hj)
  have hle_j := romanoffBlock_ncard_le_exp_div m j
  have hge_j1 : (Real.exp (((j + 2 : ℕ) : ℝ) ^ m) - Real.exp (((j + 1 : ℕ) : ℝ) ^ m)) /
      (oneIdxPrimorial (j + 1) : ℝ) - 1 ≤ ((romanoffBlock m (j + 1)).ncard : ℝ) := by
    simpa [Nat.add_assoc] using romanoffBlock_card_ge m (j + 1)
  have hdiff_pow : (2 * j + 3 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) ^ m - ((j + 1 : ℕ) : ℝ) ^ m := by
    have hnat : (2 * j + 3 : ℝ) ≤ (((j + 2) ^ m - (j + 1) ^ m : ℕ) : ℝ) := by
      exact_mod_cast succ_pow_sub_pow_ge j m hm
    rwa [Nat.cast_sub (Nat.pow_le_pow_left (by omega) m), Nat.cast_pow, Nat.cast_pow] at hnat
  have hexp_ratio : Real.exp ((j : ℝ) + 2) * Real.exp (((j + 1 : ℕ) : ℝ) ^ m) <
      Real.exp (((j + 2 : ℕ) : ℝ) ^ m) := by
    rw [← Real.exp_add]; exact Real.exp_lt_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hd_eq : (oneIdxPrimorial (j + 1) : ℝ) = (oneIdxPrimorial j : ℝ) * oneIdxPrime (j + 1) := by
    exact_mod_cast oneIdxPrimorial_succ j
  have hd_pos : (0 : ℝ) < (oneIdxPrimorial (j + 1) : ℝ) := by
    exact_mod_cast oneIdxPrimorial_pos (j + 1)
  have h_num : (oneIdxPrime (j + 1) : ℝ) * Real.exp (((j + 1 : ℕ) : ℝ) ^ m) +
      2 * (oneIdxPrimorial (j + 1) : ℝ) <
      Real.exp (((j + 2 : ℕ) : ℝ) ^ m) - Real.exp (((j + 1 : ℕ) : ℝ) ^ m) := by
    have h1 := mul_le_mul_of_nonneg_right hp_exp (Real.exp_pos (((j + 1 : ℕ) : ℝ) ^ m)).le
    linarith [h1.trans_lt hexp_ratio, hd_exp,
      show (oneIdxPrime (j + 1) : ℝ) * Real.exp (((j + 1 : ℕ) : ℝ) ^ m) +
          2 * Real.exp (((j + 1 : ℕ) : ℝ) ^ m) =
        ((oneIdxPrime (j + 1) : ℝ) + 2) * Real.exp (((j + 1 : ℕ) : ℝ) ^ m) by ring]
  have hlhs : Real.exp (((j + 1 : ℕ) : ℝ) ^ m) / (oneIdxPrimorial j : ℝ) + 2 =
      ((oneIdxPrime (j + 1) : ℝ) * Real.exp (((j + 1 : ℕ) : ℝ) ^ m) +
        2 * (oneIdxPrimorial (j + 1) : ℝ)) / (oneIdxPrimorial (j + 1) : ℝ) := by
    have hp_ne : (oneIdxPrime (j + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (oneIdxPrime_prime (j + 1)).ne_zero
    have hdj_ne : (oneIdxPrimorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (oneIdxPrimorial_ne_zero j)
    rw [hd_eq]; field_simp
  have hdiv' := div_lt_div_of_pos_right h_num hd_pos
  rw [← hlhs] at hdiv'
  exact_mod_cast (by linarith : ((romanoffBlock m j).ncard : ℝ) < (romanoffBlock m (j + 1)).ncard)

/-! ### Cutoff helpers, lower bound on $\mathcal{B}(x)$, and proof of the $c$-condition -/

private lemma tendsto_sub_one_atTop : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun _ ha ↦ by omega⟩

/-- For $m \ge 2$ and $\varepsilon > 0$,
$x^{1 - \varepsilon} < x \exp\bigl(-\frac{2}{m} (\log x)^{1/m} \log\log x\bigr)$
for all sufficiently large $x \in \mathbb{R}$. -/
theorem rpow_one_sub_lt_mul_exp_neg {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ (1 - ε) <
      x * Real.exp (-(2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x)) := by
  have hr_pos : 0 < 1 - 1 / (m : ℝ) := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hm2]
  have hcomp : Tendsto (fun x : ℝ ↦ (2 / (m : ℝ)) *
      (Real.log (Real.log x) / (Real.log x) ^ (1 - 1 / (m : ℝ)))) atTop (nhds 0) := by
    simpa using (((isLittleO_log_rpow_atTop hr_pos).tendsto_div_nhds_zero).comp
      Real.tendsto_log_atTop).const_mul (2 / (m : ℝ))
  filter_upwards [hcomp.eventually (gt_mem_nhds hε),
    eventually_gt_atTop (Real.exp 1)] with x hratio hx_e
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_e
  have hlogx_pos : 0 < Real.log x := by
    have hgt1 : 1 < Real.log x := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx_e
    linarith
  have hrpow_pos : 0 < (Real.log x) ^ (1 - 1 / (m : ℝ)) := Real.rpow_pos_of_pos hlogx_pos _
  have hmul_lt : (2 / (m : ℝ)) * Real.log (Real.log x) < ε * (Real.log x) ^ (1 - 1 / (m : ℝ)) :=
    (div_lt_iff₀ hrpow_pos).mp (by simpa [mul_div_assoc] using hratio)
  have hlog_prod :
      (Real.log x) ^ (1 / (m : ℝ)) * (Real.log x) ^ (1 - 1 / (m : ℝ)) = Real.log x := by
    rw [← Real.rpow_add hlogx_pos, add_sub_cancel, Real.rpow_one]
  have h1 := mul_lt_mul_of_pos_left hmul_lt (Real.rpow_pos_of_pos hlogx_pos (1 / (m : ℝ)))
  have hneg_lt : -(ε * Real.log x) <
      -(2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x) := by
    linarith [show (Real.log x) ^ (1 / (m : ℝ)) * (ε * (Real.log x) ^ (1 - 1 / (m : ℝ))) =
        ε * Real.log x by rw [← mul_left_comm, hlog_prod],
      show (2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x) =
        (Real.log x) ^ (1 / (m : ℝ)) * ((2 / (m : ℝ)) * Real.log (Real.log x)) by ring]
  rw [Real.rpow_def_of_pos hx_pos,
    show Real.log x * (1 - ε) = Real.log x + -(ε * Real.log x) by ring,
    Real.exp_add, Real.exp_log hx_pos]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hneg_lt) hx_pos

/-- For $m \ge 2$, the integer block-index cutoff $\lfloor (\log x)^{1/m} \rfloor_+$ tends to
infinity as $x \to \infty$. -/
lemma tendsto_floor_log_rpow_atTop {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun x : ℝ ↦ ⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊) atTop atTop := by
  have hm_pos : (0 : ℝ) < 1 / (m : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  have h_real : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (1 / (m : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hm_pos).comp Real.tendsto_log_atTop
  rw [tendsto_atTop_atTop]
  exact fun N ↦ let ⟨X, hX⟩ := tendsto_atTop_atTop.mp h_real (N : ℝ)
    ⟨X, fun x hx ↦ Nat.le_floor (hX x hx)⟩

/-- Eventual bracketing inequalities for the block-index cutoff
$\ell = \lfloor (\log x)^{1/m} \rfloor_+$ when $m \ge 2$: $\exp(\ell^m) \le x < \exp((\ell+1)^m)$
and $(\log x)^{1/m} - 1 < \ell \le (\log x)^{1/m}$. -/
lemma log_cutoff_eventually {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp 1 < x ∧
      3 ≤ ⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊ ∧
      Real.exp ((⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊ : ℝ) ^ m) ≤ x ∧
      x < Real.exp (((⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊ + 1 : ℕ) : ℝ) ^ m) ∧
      (Real.log x) ^ (1 / (m : ℝ)) - 1 < (⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊ : ℝ) ∧
      (⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊ : ℝ) ≤ (Real.log x) ^ (1 / (m : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  filter_upwards [eventually_gt_atTop (Real.exp 1),
    (tendsto_floor_log_rpow_atTop hm).eventually (eventually_ge_atTop (3 : ℕ))] with x hx_e hℓ3
  have hx1 : 1 < x := lt_trans (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) hx_e
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  set u := (Real.log x) ^ (1 / (m : ℝ))
  have hu_nn : 0 ≤ u := Real.rpow_nonneg hlogx_pos.le _
  have hℓ_le : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nn
  have hu_lt : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hum : u ^ m = Real.log x := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le, one_div_mul_cancel hm_ne, Real.rpow_one]
  have hpow_le : (⌊u⌋₊ : ℝ) ^ m ≤ Real.log x :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ_le m).trans_eq hum
  have hpow_lt : Real.log x < ((⌊u⌋₊ + 1 : ℕ) : ℝ) ^ m :=
    hum.symm.trans_lt (pow_lt_pow_left₀ (by push_cast; exact hu_lt) hu_nn (by omega))
  have hx_pos : 0 < x := lt_trans zero_lt_one hx1
  exact ⟨hx_e, hℓ3, (Real.exp_le_exp.mpr hpow_le).trans_eq (Real.exp_log hx_pos),
    (Real.exp_log hx_pos).symm.trans_lt (Real.exp_lt_exp.mpr hpow_lt), by linarith, hℓ_le⟩

/-- Eventual upper bound $d_\ell < \exp\bigl(\frac{2}{m} (\log x)^{1/m} \log\log x\bigr)$ for
$\ell = \lfloor (\log x)^{1/m} \rfloor_+$ and $m \ge 2$. -/
lemma primorial_cutoff_upper {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ x : ℝ in atTop,
      (oneIdxPrimorial ⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊ : ℝ) <
        Real.exp ((2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x)) := by
  filter_upwards [log_cutoff_eventually hm,
    (tendsto_floor_log_rpow_atTop hm).eventually oneIdxPrimorial_lt_exp_two_mul_log] with
    x ⟨hx_e, hℓ3, _, _, _, hℓ_le⟩ hlog_d
  set ℓ := ⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊
  have hx1 : 1 < x := lt_trans (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) hx_e
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hlog_ℓ : Real.log (ℓ : ℝ) ≤ (1 / (m : ℝ)) * Real.log (Real.log x) :=
    (Real.log_le_log hℓ_pos hℓ_le).trans_eq (Real.log_rpow hlogx_pos _)
  have hlog_ℓ_nn : 0 ≤ Real.log (ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ℓ))
  have hlog_prod : 2 * (ℓ : ℝ) * Real.log (ℓ : ℝ) ≤
      (2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x) := by
    calc 2 * (ℓ : ℝ) * Real.log (ℓ : ℝ)
        ≤ 2 * (Real.log x) ^ (1 / (m : ℝ)) * ((1 / (m : ℝ)) * Real.log (Real.log x)) := by gcongr
      _ = (2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x) := by ring
  have hd_pos : (0 : ℝ) < (oneIdxPrimorial ℓ : ℝ) := by exact_mod_cast oneIdxPrimorial_pos ℓ
  rw [← Real.exp_log hd_pos]
  exact Real.exp_lt_exp.mpr (hlog_d.trans_le hlog_prod)

/-- Eventual lower bound $\exp\bigl(\frac{1}{2m} (\log x)^{1/m} \log\log x\bigr) < d_{\ell - 1}$
for $\ell = \lfloor (\log x)^{1/m} \rfloor_+$ and $m \ge 2$. -/
lemma primorial_pred_cutoff_lower {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp ((1 / (2 * (m : ℝ))) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x)) <
        (oneIdxPrimorial (⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊ - 1) : ℝ) := by
  have hd_ev := (tendsto_sub_one_atTop.comp (tendsto_floor_log_rpow_atTop hm)).eventually
    exp_two_thirds_mul_log_lt_oneIdxPrimorial
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hu_ev : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (1 / (m : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hm_pos)).comp Real.tendsto_log_atTop
  have hbig_u := (hu_ev.eventually (eventually_ge_atTop 10)).and
    ((Real.tendsto_log_atTop.comp hu_ev).eventually
      (eventually_ge_atTop (10 * |Real.log (9 / 10 : ℝ)|)))
  filter_upwards [log_cutoff_eventually hm, hd_ev, hbig_u] with
    x ⟨hx_e, hℓ3, _, _, hu_sub_lt, _⟩ hlog_d ⟨hu10, hlog_big⟩
  set ℓ := ⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊
  set u := (Real.log x) ^ (1 / (m : ℝ))
  dsimp only [Function.comp_apply] at hlog_d hlog_big
  rw [show (ℓ - 1) + 1 = ℓ by omega] at hlog_d
  have hx1 : 1 < x := lt_trans (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]) hx_e
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hlogx_pos _
  have hℓ_ge9 : (9 / 10 : ℝ) * u ≤ (ℓ : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlog_ℓ_ge : (9 / 10 : ℝ) * Real.log u ≤ Real.log (ℓ : ℝ) := by
    have h1 := Real.log_mul (by norm_num : (9 / 10 : ℝ) ≠ 0) hu_pos.ne'
    have h2 : -|Real.log (9 / 10 : ℝ)| ≤ Real.log (9 / 10 : ℝ) := neg_abs_le _
    have h3 := Real.log_le_log (by positivity) hℓ_ge9
    linarith
  have h1 := mul_le_mul hℓ_ge9 hlog_ℓ_ge (mul_nonneg (by norm_num) hlog_nn) (by positivity)
  have h3 : (1 / (2 * (m : ℝ))) * u * Real.log (Real.log x) = (1 / 2 : ℝ) * (u * Real.log u) := by
    rw [Real.log_rpow hlogx_pos]; field_simp
  have hmain : (1 / (2 * (m : ℝ))) * u * Real.log (Real.log x) ≤
      (2 / 3 : ℝ) * (ℓ : ℝ) * Real.log (ℓ : ℝ) := by nlinarith
  have hd_pos : (0 : ℝ) < (oneIdxPrimorial (ℓ - 1) : ℝ) := by
    exact_mod_cast oneIdxPrimorial_pos (ℓ - 1)
  rw [← Real.exp_log hd_pos]
  exact Real.exp_lt_exp.mpr (hmain.trans_lt hlog_d)

private lemma exp_pred_pow_le_quarter_exp_pow {m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k) :
    Real.exp (((k - 1 : ℕ) : ℝ) ^ m) ≤ (1 / 4 : ℝ) * Real.exp ((k : ℝ) ^ m) := by
  have hnat := succ_pow_sub_pow_ge (k - 2) m hm
  rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at hnat
  have hle_pow : (k - 1) ^ m ≤ k ^ m := Nat.pow_le_pow_left (by omega) m
  have h5 : (5 : ℝ) ≤ (k : ℝ) ^ m - ((k - 1 : ℕ) : ℝ) ^ m := by
    have h5n : 5 ≤ k ^ m - (k - 1) ^ m := le_trans (by omega) hnat
    have hcast : (((k ^ m - (k - 1) ^ m : ℕ) : ℝ)) = (k : ℝ) ^ m - ((k - 1 : ℕ) : ℝ) ^ m := by
      rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow]
    exact hcast ▸ (by exact_mod_cast h5n)
  have hlog4 : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc Real.exp (((k - 1 : ℕ) : ℝ) ^ m) ≤ Real.exp ((k : ℝ) ^ m - Real.log 4) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (1 / 4 : ℝ) * Real.exp ((k : ℝ) ^ m) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num)]; ring

private lemma countingFn_romanoffSet_ge_two_blocks {m k : ℕ} (hk : 2 ≤ k) {z : ℝ}
    (hlo : Real.exp ((k : ℝ) ^ m) ≤ z) (hhi : z ≤ Real.exp (((k + 1 : ℕ) : ℝ) ^ m)) :
    (Real.exp ((k : ℝ) ^ m) - Real.exp (((k - 1 : ℕ) : ℝ) ^ m)) /
        (oneIdxPrimorial (k - 1) : ℝ) +
      (z - Real.exp ((k : ℝ) ^ m)) / (oneIdxPrimorial k : ℝ) - 2 ≤
        (countingFn (romanoffSet m) z : ℝ) := by
  have hdisj : Disjoint (romanoffBlock m (k - 1)) (romanoffBlock m k) :=
    romanoffBlock_disjoint (by omega)
  have hunion : romanoffBlock m (k - 1) ∪ romanoffBlock m k ⊆ romanoffSet m := by
    rintro n (h1 | h2) <;> rw [mem_romanoffSet_iff]
    · exact ⟨k - 1, by omega, h1⟩
    · exact ⟨k, by omega, h2⟩
  have hcount : countingFn (romanoffBlock m (k - 1)) z + countingFn (romanoffBlock m k) z ≤
      countingFn (romanoffSet m) z := by
    rw [← countingFn_disjoint_union hdisj z]; exact countingFn_subset hunion z
  have hpred_eq : (romanoffBlock m (k - 1)).ncard = countingFn (romanoffBlock m (k - 1)) z := by
    refine romanoffBlock_ncard_eq_countingFn m (k - 1) ?_
    rwa [show (k - 1) + 1 = k by omega]
  have hpred_ge : (Real.exp ((k : ℝ) ^ m) - Real.exp (((k - 1 : ℕ) : ℝ) ^ m)) /
      (oneIdxPrimorial (k - 1) : ℝ) - 1 ≤ (countingFn (romanoffBlock m (k - 1)) z : ℝ) := by
    rw [← hpred_eq]
    simpa [show (k - 1) + 1 = k by omega] using romanoffBlock_card_ge m (k - 1)
  have hk_ge := countingFn_romanoffBlock_ge m k hlo hhi
  have hcast : (countingFn (romanoffBlock m (k - 1)) z : ℝ) +
      (countingFn (romanoffBlock m k) z : ℝ) ≤ (countingFn (romanoffSet m) z : ℝ) := by
    exact_mod_cast hcount
  linarith

/-- Lower bound on the counting function $\mathcal{B}(x)$ of `romanoffSet m` for $m \ge 2$. -/
theorem countingFn_romanoffSet_lower_bound {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ x : ℝ in atTop,
      (1 / 2 : ℝ) * x *
          Real.exp (-(2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x)) ≤
        (countingFn (romanoffSet m) x : ℝ) := by
  have hrpow_ev := rpow_one_sub_lt_mul_exp_neg hm (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [log_cutoff_eventually hm, primorial_cutoff_upper hm, hrpow_ev,
    eventually_ge_atTop (64 : ℝ)] with x ⟨_, hℓ3, hexp_le, hx_lt, _, _⟩ hd_lt hrpow64 hx64
  set ℓ := ⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊
  have htwo := countingFn_romanoffSet_ge_two_blocks (by omega : 2 ≤ ℓ) hexp_le hx_lt.le
  have hdiff_nn : 0 ≤ Real.exp ((ℓ : ℝ) ^ m) - Real.exp (((ℓ - 1 : ℕ) : ℝ) ^ m) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.sub_le ℓ 1) m))
  have hdiv_mono := div_le_div_of_nonneg_left hdiff_nn
    (Nat.cast_pos.mpr (oneIdxPrimorial_pos (ℓ - 1)))
    (Nat.cast_le.mpr (oneIdxPrimorial_le_of_le (Nat.sub_le ℓ 1)))
  have hsum_ge : (x - Real.exp (((ℓ - 1 : ℕ) : ℝ) ^ m)) / (oneIdxPrimorial ℓ : ℝ) - 2 ≤
      (countingFn (romanoffSet m) x : ℝ) := by
    linarith [htwo, hdiv_mono,
      show (Real.exp ((ℓ : ℝ) ^ m) - Real.exp (((ℓ - 1 : ℕ) : ℝ) ^ m)) / (oneIdxPrimorial ℓ : ℝ) +
          (x - Real.exp ((ℓ : ℝ) ^ m)) / (oneIdxPrimorial ℓ : ℝ) =
        (x - Real.exp (((ℓ - 1 : ℕ) : ℝ) ^ m)) / (oneIdxPrimorial ℓ : ℝ) by ring]
  have hx_pred : Real.exp (((ℓ - 1 : ℕ) : ℝ) ^ m) ≤ (1 / 4 : ℝ) * x :=
    (exp_pred_pow_le_quarter_exp_pow hm hℓ3).trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  have h34 : (3 / 4 : ℝ) * (x / (oneIdxPrimorial ℓ : ℝ)) - 2 ≤
      (countingFn (romanoffSet m) x : ℝ) := by
    rw [← mul_div_assoc]
    exact (sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) 2).trans
      hsum_ge
  have hexp_inv : Real.exp (-(2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x)) <
      ((oneIdxPrimorial ℓ : ℝ))⁻¹ := by
    rw [show -(2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x) =
        -((2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) * Real.log (Real.log x)) by ring,
      Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos _) (Nat.cast_pos.mpr (oneIdxPrimorial_pos ℓ))).mpr hd_lt
  have h8_le_sqrt : (8 : ℝ) ≤ x ^ (1 - (1 / 2 : ℝ)) := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      show (8 : ℝ) = Real.sqrt 64 by norm_num]
    exact Real.sqrt_le_sqrt hx64
  have hx_exp_le : x * Real.exp (-(2 / (m : ℝ)) * (Real.log x) ^ (1 / (m : ℝ)) *
      Real.log (Real.log x)) ≤ x / (oneIdxPrimorial ℓ : ℝ) := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hexp_inv.le (by linarith)
  rw [mul_assoc]; linarith [h8_le_sqrt.trans hrpow64.le, hx_exp_le, h34]

private lemma cCondition_block_margin {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ k : ℕ in atTop,
      (4 : ℝ) ≤ Real.exp ((k : ℝ) ^ m) / (oneIdxPrimorial (k - 1) : ℝ) -
        Real.exp ((k : ℝ) ^ m) / (oneIdxPrimorial k : ℝ) -
        Real.exp (((k - 1 : ℕ) : ℝ) ^ m) / (oneIdxPrimorial (k - 1) : ℝ) := by
  filter_upwards [tendsto_sub_one_atTop.eventually
    (eventually_const_mul_primorial_le_exp_pow hm (by norm_num : (0 : ℝ) < 16)),
    eventually_ge_atTop (3 : ℕ)] with k hd16 hk3
  have hprime3 : (3 : ℝ) ≤ (oneIdxPrime k : ℝ) := by
    have h2k : oneIdxPrime 2 ≤ oneIdxPrime k := oneIdxPrime_mono (by omega) (by omega)
    exact_mod_cast oneIdxPrime_two ▸ h2k
  have hd_succ : (oneIdxPrimorial k : ℝ) =
      (oneIdxPrimorial (k - 1) : ℝ) * (oneIdxPrime k : ℝ) := by
    have hs := oneIdxPrimorial_succ (k - 1)
    rw [show (k - 1) + 1 = k by omega] at hs; exact_mod_cast hs
  have hd_pred_pos : (0 : ℝ) < (oneIdxPrimorial (k - 1) : ℝ) := by
    exact_mod_cast oneIdxPrimorial_pos (k - 1)
  have h_alg : Real.exp ((k : ℝ) ^ m) / (oneIdxPrimorial (k - 1) : ℝ) -
      Real.exp ((k : ℝ) ^ m) / (oneIdxPrimorial k : ℝ) =
      (((oneIdxPrime k : ℝ) - 1) / (oneIdxPrime k : ℝ)) *
        (Real.exp ((k : ℝ) ^ m) / (oneIdxPrimorial (k - 1) : ℝ)) := by
    have hp_ne : (oneIdxPrime k : ℝ) ≠ 0 := by linarith
    have hd_ne := hd_pred_pos.ne'
    rw [hd_succ]; field_simp
  have hratio_half : (1 / 2 : ℝ) ≤ ((oneIdxPrime k : ℝ) - 1) / (oneIdxPrime k : ℝ) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hterm1 : (1 / 2 : ℝ) * (Real.exp ((k : ℝ) ^ m) / (oneIdxPrimorial (k - 1) : ℝ)) ≤
      Real.exp ((k : ℝ) ^ m) / (oneIdxPrimorial (k - 1) : ℝ) -
        Real.exp ((k : ℝ) ^ m) / (oneIdxPrimorial k : ℝ) := by
    rw [h_alg]; exact mul_le_mul_of_nonneg_right hratio_half (by positivity)
  have hterm2 : Real.exp (((k - 1 : ℕ) : ℝ) ^ m) / (oneIdxPrimorial (k - 1) : ℝ) ≤
      (1 / 4 : ℝ) * (Real.exp ((k : ℝ) ^ m) / (oneIdxPrimorial (k - 1) : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (exp_pred_pow_le_quarter_exp_pow hm hk3) hd_pred_pos.le
  have h16_le : 16 * (oneIdxPrimorial (k - 1) : ℝ) ≤ Real.exp ((k : ℝ) ^ m) :=
    (hd16 : 16 * (oneIdxPrimorial (k - 1) : ℝ) ≤ Real.exp (((k - 1 : ℕ) : ℝ) ^ m)).trans
      (Real.exp_le_exp.mpr (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.sub_le k 1) m))
  linarith [(le_div_iff₀ hd_pred_pos).mpr h16_le]

private lemma block_idx_bounds_of_mem {m j a b n : ℕ} (hjb : n ∈ romanoffBlock m j)
    (hlo : Real.exp ((a : ℝ) ^ m) ≤ (n : ℝ))
    (hhi : (n : ℝ) < Real.exp (((b + 1 : ℕ) : ℝ) ^ m)) :
    a ≤ j ∧ j ≤ b := by
  rw [mem_romanoffBlock_iff] at hjb
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hpow : (((j + 1 : ℕ) : ℝ) ^ m) ≤ (a : ℝ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_left (not_le.mp hlt) m
    linarith [hjb.2.2, hlo, Real.exp_le_exp.mpr hpow]
  · by_contra hgt
    have hpow : (((b + 1 : ℕ) : ℝ) ^ m) ≤ (j : ℝ) ^ m := by
      exact_mod_cast Nat.pow_le_pow_left (not_le.mp hgt) m
    linarith [hjb.2.1, hhi, Real.exp_le_exp.mpr hpow]

private lemma countingFn_split_Ioc (A : Set ℕ) [DecidablePred (· ∈ A)] {y x : ℝ} (hyx : y ≤ x) :
    countingFn A x = countingFn A y + ((Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter (· ∈ A)).card := by
  rw [countingFn_def, countingFn_def]
  have hfloor : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hyx
  have hdisj : Disjoint ((Finset.Icc 1 ⌊y⌋₊).filter (· ∈ A))
      ((Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter (· ∈ A)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hunion : ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)) =
      ((Finset.Icc 1 ⌊y⌋₊).filter (· ∈ A)) ∪ ((Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter (· ∈ A)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    by_cases hnA : n ∈ A <;> simp [hnA]; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma two_block_sum_eq (m k : ℕ) (y : ℝ) :
    (Real.exp ((k : ℝ) ^ m) - Real.exp (((k - 1 : ℕ) : ℝ) ^ m)) / (oneIdxPrimorial (k - 1) : ℝ) +
        (y - Real.exp ((k : ℝ) ^ m)) / (oneIdxPrimorial k : ℝ) =
      y / (oneIdxPrimorial k : ℝ) +
        (Real.exp ((k : ℝ) ^ m) / (oneIdxPrimorial (k - 1) : ℝ) -
          Real.exp ((k : ℝ) ^ m) / (oneIdxPrimorial k : ℝ) -
          Real.exp (((k - 1 : ℕ) : ℝ) ^ m) / (oneIdxPrimorial (k - 1) : ℝ)) := by ring

private lemma romanoffSet_half_le {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ x : ℝ in atTop,
      (1 / 2 : ℝ) * (countingFn (romanoffSet m) x : ℝ) ≤
        (countingFn (romanoffSet m) ((1 / 2 : ℝ) * x) : ℝ) := by
  have hm_ev1 := (tendsto_floor_log_rpow_atTop hm).eventually (cCondition_block_margin hm)
  have hm_ev2 := (tendsto_sub_one_atTop.comp (tendsto_floor_log_rpow_atTop hm)).eventually
    (cCondition_block_margin hm)
  filter_upwards [log_cutoff_eventually hm, hm_ev1, hm_ev2, eventually_ge_atTop (4 : ℝ)] with
    x ⟨_, hℓ3, hexp_le, hx_lt, _, _⟩ hm1 hm2 hx4
  classical
  set ℓ := ⌊(Real.log x) ^ (1 / (m : ℝ))⌋₊
  set y : ℝ := (1 / 2 : ℝ) * x
  have hy_nn : 0 ≤ y := by dsimp [y]; linarith
  have hyx : y ≤ x := by dsimp [y]; linarith
  suffices htail : (((Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter (· ∈ romanoffSet m)).card : ℝ) ≤
      (countingFn (romanoffSet m) y : ℝ) by
    have hsplit_r : (countingFn (romanoffSet m) x : ℝ) =
        (countingFn (romanoffSet m) y : ℝ) +
          (((Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter (· ∈ romanoffSet m)).card : ℝ) := by
      exact_mod_cast countingFn_split_Ioc (romanoffSet m) hyx
    linarith
  have hpred_half : Real.exp (((ℓ - 1 : ℕ) : ℝ) ^ m) ≤ y :=
    (exp_pred_pow_le_quarter_exp_pow hm hℓ3).trans
      (by dsimp [y]; linarith [Real.exp_pos ((ℓ : ℝ) ^ m)])
  by_cases hcase : Real.exp ((ℓ : ℝ) ^ m) ≤ y
  · have hsub_tail : ((Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter (· ∈ romanoffSet m)) ⊆
        (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter (fun n ↦ oneIdxPrimorial ℓ ∣ n) := by
      intro n hn; rw [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢; refine ⟨hn.1, ?_⟩
      rcases mem_romanoffSet_iff.mp hn.2 with ⟨j, _, hjb⟩
      have hn_gt_y : y < (n : ℝ) := not_le.mp fun hle ↦ not_le_of_gt hn.1.1 (Nat.le_floor hle)
      have hn_le_x : (n : ℝ) ≤ x :=
        le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le (by linarith))
      have ⟨hj_lo, hj_hi⟩ := block_idx_bounds_of_mem hjb (hcase.trans hn_gt_y.le)
        (hn_le_x.trans_lt hx_lt)
      exact (by omega : j = ℓ) ▸ (mem_romanoffBlock_iff.mp hjb).1
    have htail_le : (((Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter (· ∈ romanoffSet m)).card : ℝ) ≤
        y / (oneIdxPrimorial ℓ : ℝ) + 1 := by
      have h1 := le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub_tail))
        (card_dvd_Ioc_real_le (oneIdxPrimorial ℓ) (oneIdxPrimorial_pos ℓ) hy_nn hyx)
      rwa [show (x - y) / (oneIdxPrimorial ℓ : ℝ) = y / (oneIdxPrimorial ℓ : ℝ) by
        dsimp [y]; ring] at h1
    have htwo := countingFn_romanoffSet_ge_two_blocks (by omega : 2 ≤ ℓ) hcase (hyx.trans hx_lt.le)
    linarith [htail_le, htwo, hm1, two_block_sum_eq m ℓ y]
  · push Not at hcase
    set A := Real.exp ((ℓ : ℝ) ^ m)
    have hsub_tail : ((Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter (· ∈ romanoffSet m)) ⊆
        ((Finset.Ioc ⌊y⌋₊ ⌊A⌋₊).filter (fun n ↦ oneIdxPrimorial (ℓ - 1) ∣ n)) ∪
          ((Finset.Ioc ⌊A⌋₊ ⌊x⌋₊).filter (fun n ↦ oneIdxPrimorial ℓ ∣ n)) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Ioc] at hn
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc]
      rcases mem_romanoffSet_iff.mp hn.2 with ⟨j, _, hjb⟩
      have hn_gt_y : y < (n : ℝ) := not_le.mp fun hle ↦ not_le_of_gt hn.1.1 (Nat.le_floor hle)
      have hn_le_x : (n : ℝ) ≤ x :=
        le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le (by linarith))
      have ⟨hj_lo, _⟩ := block_idx_bounds_of_mem hjb (hpred_half.trans hn_gt_y.le)
        (hn_le_x.trans_lt hx_lt)
      rcases le_or_gt n ⌊A⌋₊ with hnA | hnA
      · exact Or.inl ⟨⟨hn.1.1, hnA⟩,
          (oneIdxPrimorial_dvd_of_le hj_lo).trans (mem_romanoffBlock_iff.mp hjb).1⟩
      · have hA_lt_n : A < (n : ℝ) := not_le.mp fun hle ↦ not_le_of_gt hnA (Nat.le_floor hle)
        have ⟨hj_ℓ, h_hi⟩ := block_idx_bounds_of_mem hjb hA_lt_n.le (hn_le_x.trans_lt hx_lt)
        exact Or.inr ⟨⟨hnA, hn.1.2⟩, (by omega : j = ℓ) ▸ (mem_romanoffBlock_iff.mp hjb).1⟩
    have htail_le : (((Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter (· ∈ romanoffSet m)).card : ℝ) ≤
        y / (oneIdxPrimorial (ℓ - 1) : ℝ) + 2 := by
      have h1 : (((Finset.Ioc ⌊y⌋₊ ⌊x⌋₊).filter (· ∈ romanoffSet m)).card : ℝ) ≤
          (((Finset.Ioc ⌊y⌋₊ ⌊A⌋₊).filter (fun n ↦ oneIdxPrimorial (ℓ - 1) ∣ n)).card : ℝ) +
            (((Finset.Ioc ⌊A⌋₊ ⌊x⌋₊).filter (fun n ↦ oneIdxPrimorial ℓ ∣ n)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_tail).trans (Finset.card_union_le _ _)
      have h2 := card_dvd_Ioc_real_le (oneIdxPrimorial (ℓ - 1)) (oneIdxPrimorial_pos (ℓ - 1))
        hy_nn hcase.le
      have h3 := card_dvd_Ioc_real_le (oneIdxPrimorial ℓ) (oneIdxPrimorial_pos ℓ)
        (Real.exp_pos _).le hexp_le
      have hdiv_mono : (x - A) / (oneIdxPrimorial ℓ : ℝ) ≤
          (x - A) / (oneIdxPrimorial (ℓ - 1) : ℝ) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hexp_le)
          (by exact_mod_cast oneIdxPrimorial_pos (ℓ - 1))
          (by exact_mod_cast oneIdxPrimorial_le_of_le (by omega))
      linarith [show (A - y) / (oneIdxPrimorial (ℓ - 1) : ℝ) +
          (x - A) / (oneIdxPrimorial (ℓ - 1) : ℝ) = y / (oneIdxPrimorial (ℓ - 1) : ℝ) by
        dsimp [y]; ring]
    have htwo := countingFn_romanoffSet_ge_two_blocks (m := m) (k := ℓ - 1) (by omega) hpred_half
      (by simpa [show (ℓ - 1) + 1 = ℓ by omega] using hcase.le)
    have heq := two_block_sum_eq m (ℓ - 1) y
    have hm2' : (4 : ℝ) ≤ Real.exp (((ℓ - 1 : ℕ) : ℝ) ^ m) / (oneIdxPrimorial ((ℓ - 1) - 1) : ℝ) -
        Real.exp (((ℓ - 1 : ℕ) : ℝ) ^ m) / (oneIdxPrimorial (ℓ - 1) : ℝ) -
        Real.exp ((((ℓ - 1) - 1 : ℕ) : ℝ) ^ m) / (oneIdxPrimorial ((ℓ - 1) - 1) : ℝ) := hm2
    linarith [htail_le, htwo, hm2', heq]

/-- For every $m \ge 2$, `romanoffSet m` satisfies the $c$-condition (with $c = 1/2$, $C = 1/2$). -/
theorem satisfiesCCondition_romanoffSet {m : ℕ} (hm : 2 ≤ m) :
    SatisfiesCCondition (romanoffSet m) := by
  rw [satisfiesCCondition_iff]
  exact ⟨1 / 2, by norm_num, by norm_num, 1 / 2, by norm_num, romanoffSet_half_le hm⟩

end Papers.arxiv_2403_12874
