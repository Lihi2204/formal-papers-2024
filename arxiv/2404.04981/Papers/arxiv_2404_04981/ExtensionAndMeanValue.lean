module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen You, "On Completely multiplicative
   $\pm1$ sequences that omit many consecutive $+1$ values", arXiv:2404.04981,
   https://arxiv.org/abs/2404.04981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import «Papers».arxiv_2404_04981.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-!
# Run-Length Extension (Lemma 2.1) and Quantitative Mean-Value Asymptotics (Lemma 2.2)

Formalizes Section 2 (Lemmas 2.1 and 2.2 and the exact formula for $\delta_q(\tilde{\chi}_q, k)$)
of Yichen You, *On Completely multiplicative $\pm 1$ sequences that omit many consecutive $+1$
values* (`arXiv:2404.04981v1`, lines 225–288):

* **`lemma_2_1`**: If $I_k = \{n+1, \ldots, n+k\}$ contains $r$ integers where
  $\tilde{\chi}_q(m) = -1$ and $P_r$ is any set of $r$ distinct primes $p > k$ with $p \nmid q$,
  then $\tilde{\chi}_q \lambda_{P_r}$ attains a consecutive $+1$ run of length $k$.
* **`minModifiedPrimes_eq_half_sub_maxIntervalCharacterSum`**: Proof of the exact identity
  $\delta_q(\tilde{\chi}_q, k) = \frac{1}{2}(k - S_q(\tilde{\chi}_q, k))$, together with the upper
  bound $\delta_q(\tilde{\chi}_q, k) \le k$ and supremum monotonicity `maxModifiedPrimes_le`.
* **`lemma_2_2`**: For any non-principal Dirichlet character $\chi_q \ne 1$ modulo $q > 1$ and
  any $\pm 1$ sign assignment $\eta$ on $p \mid q$, the quantitative asymptotic
  $\frac{1}{\log Q} \sum_{n \le Q} \frac{\tilde{\chi}_q(n)}{n} =
  \frac{1}{\log Q} \prod_{p \mid q} (1 - \tilde{\chi}_q(p) p^{-1})^{-1} L(1, \chi_q) +
  O(q Q^{-1/8})$ holds uniformly for $Q \ge 2$ (`lemma_2_2`, `lemma_2_2_isBigO`), proved via
  `norm_LFunction_one_sub_sum_le` and `norm_sum_modifiedCharacter_div_sub_euler_LFunction_le`.

## Main declarations

* `lemma_2_1`, `minModifiedPrimes_eq_half_sub_maxIntervalCharacterSum`,
  `minModifiedPrimes_le_k`, `maxModifiedPrimes_le`
* `norm_sum_dirichletCharacter_le`, `norm_sum_dirichletCharacter_div_le`,
  `norm_sum_modifiedCharacter_div_le`, `norm_LFunction_one_sub_sum_le`
* `norm_sum_modifiedCharacter_div_sub_euler_LFunction_le`, `lemma_2_2`, `lemma_2_2_isBigO`,
  `tendsto_log_inv_sum_modifiedCharacter_div_zero`

## Source correspondence

* `main.tex` (Section 2, lines 225–288):
  * Lemma 2.1 (`\label{lem2.1}`, lines 225–241): `lemma_2_1`.
  * Lemma 2.2 (`\label{lem2.2}`, lines 242–280): `norm_LFunction_one_sub_sum_le`,
    `norm_sum_modifiedCharacter_div_sub_euler_LFunction_le`, `lemma_2_2`, `lemma_2_2_isBigO`,
    `norm_sum_modifiedCharacter_div_le`.
  * Identity $\delta_q(k) = \frac{1}{2}(k - S_q(k))$ (lines 283–286):
    `minModifiedPrimes_eq_half_sub_maxIntervalCharacterSum`.
-/

@[expose] public section

open Asymptotics Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2404_04981

/-! ### Lemma 2.1: Run-length extension by prime sign flips -/

section Lemma21

private lemma prime_dvd_finset_prod' {p : ℕ} (hp : p.Prime) {S : Finset ℕ} {g : ℕ → ℕ}
    (hdvd : p ∣ ∏ r ∈ S, g r) : ∃ r ∈ S, p ∣ g r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpS
    · exact ⟨a, Finset.mem_insert_self a S, hpa⟩
    · obtain ⟨r, hr, hpr⟩ := ih hpS
      exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩

/-- **Lemma 2.1**: Let $k \ge 1$, $\tilde{\chi}_q$ be a modified real character modulo $q \ge 1$,
and $I_k = \{n + 1, \ldots, n + k\}$ contain $r$ elements where $\tilde{\chi}_q(m) = -1$. For any
set $P_r$ of $r$ distinct primes $p > k$ with $p \nmid q$, the function
$f = \tilde{\chi}_q \lambda_{P_r}$ attains a consecutive $+1$ run of length $k$. -/
theorem lemma_2_1 {q k : ℕ} [NeZero q] (_hk : 1 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsQuadratic) {η : ℕ → ℂ}
    (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1)
    (n : ℕ) {P : Finset ℕ}
    (hcard : P.card =
      ((Finset.Icc 1 k).filter (fun j ↦ modifiedCharacter χ η (n + j) = -1)).card)
    (hP : IsValidModifiedPrimeSet q k P) :
    HasPlusOneRun ((modifiedCharacter χ η).pmul (primeFlip (P : Set ℕ))) k := by
  let J : Finset ℕ := (Finset.Icc 1 k).filter (fun j ↦ modifiedCharacter χ η (n + j) = -1)
  have hcard' : Fintype.card J = Fintype.card P := by
    simp [J, hcard]
  let φ : J ≃ P := Fintype.equivOfCardEq hcard'
  let Q₀ : ℕ := ∏ p ∈ q.primeFactors,
    p ^ (k + q.factorization p + (Finset.Icc 1 k).sup (fun j ↦ (n + j).factorization p))
  have hQ₀_pos : 0 < Q₀ := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hQ₀_ne0 : Q₀ ≠ 0 := hQ₀_pos.ne'
  have hqQ₀ : q ∣ Q₀ := by
    rw [← Nat.factorization_le_iff_dvd (NeZero.ne q) hQ₀_ne0]
    intro p
    by_cases hpq : p ∣ q
    · by_cases hprime : p.Prime
      · have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hpq, NeZero.ne q⟩
        have hdvd_p : p ^ (k + q.factorization p +
            (Finset.Icc 1 k).sup (fun j ↦ (n + j).factorization p)) ∣ Q₀ :=
          Finset.dvd_prod_of_mem _ hp_mem
        have hle1 : q.factorization p ≤
            k + q.factorization p + (Finset.Icc 1 k).sup (fun j ↦ (n + j).factorization p) := by
          omega
        exact (hprime.pow_dvd_iff_le_factorization hQ₀_ne0).mp
          ((Nat.pow_dvd_pow p hle1).trans hdvd_p)
      · simp [Nat.factorization_eq_zero_of_not_prime _ hprime]
    · simp [Nat.factorization_eq_zero_of_not_dvd hpq]
  have hQ₀_exp : ∀ j ∈ Finset.Icc 1 k, ∀ p : ℕ, p.Prime → p ∣ q →
      p ^ ((n + j).factorization p + q.factorization p) ∣ Q₀ := by
    intro j hj p hprime hpq
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hpq, NeZero.ne q⟩
    have hdvd_p : p ^ (k + q.factorization p +
        (Finset.Icc 1 k).sup (fun i ↦ (n + i).factorization p)) ∣ Q₀ :=
      Finset.dvd_prod_of_mem _ hp_mem
    have hsup : (n + j).factorization p ≤
        (Finset.Icc 1 k).sup (fun i ↦ (n + i).factorization p) :=
      Finset.le_sup (f := fun i ↦ (n + i).factorization p) hj
    exact (Nat.pow_dvd_pow p (by omega)).trans hdvd_p
  let ι := Unit ⊕ J
  let s : ι → ℕ := Sum.elim (fun _ ↦ Q₀) (fun a ↦ (φ a).1 ^ 2)
  let target : ι → ℕ := Sum.elim (fun _ ↦ n) (fun a ↦ (φ a).1 ^ 2 + (φ a).1 - a.1)
  have hs_ne0 : ∀ i ∈ (Finset.univ : Finset ι), s i ≠ 0 := by
    intro i _
    rcases i with _ | a
    · exact hQ₀_ne0
    · exact pow_ne_zero 2 (hP _ (φ a).2).1.ne_zero
  have hpp : Set.Pairwise (Finset.univ : Finset ι) (Function.onFun Nat.Coprime s) := by
    intro i _ j _ hij
    rcases i with _ | a <;> rcases j with _ | b
    · exact absurd rfl hij
    · simp only [Function.onFun, s, Sum.elim_inl, Sum.elim_inr]
      have hcop_q : Nat.Coprime Q₀ (φ b).1 := Nat.coprime_of_dvd fun p hp hpQ hpb ↦ by
        have hp_eq : p = (φ b).1 := (Nat.prime_dvd_prime_iff_eq hp (hP _ (φ b).2).1).mp hpb
        subst hp_eq
        obtain ⟨r, hr, hr_dvd⟩ := prime_dvd_finset_prod' (hP _ (φ b).2).1 hpQ
        have hpr : (φ b).1 = r := Nat.prime_eq_prime_of_dvd_pow (hP _ (φ b).2).1
          (Nat.prime_of_mem_primeFactors hr) hr_dvd
        exact (hP _ (φ b).2).2.2 (hpr ▸ (Nat.mem_primeFactors.mp hr).2.1)
      exact hcop_q.pow_right 2
    · simp only [Function.onFun, s, Sum.elim_inl, Sum.elim_inr]
      have hcop_q : Nat.Coprime Q₀ (φ a).1 := Nat.coprime_of_dvd fun p hp hpQ hpa ↦ by
        have hp_eq : p = (φ a).1 := (Nat.prime_dvd_prime_iff_eq hp (hP _ (φ a).2).1).mp hpa
        subst hp_eq
        obtain ⟨r, hr, hr_dvd⟩ := prime_dvd_finset_prod' (hP _ (φ a).2).1 hpQ
        have hpr : (φ a).1 = r := Nat.prime_eq_prime_of_dvd_pow (hP _ (φ a).2).1
          (Nat.prime_of_mem_primeFactors hr) hr_dvd
        exact (hP _ (φ a).2).2.2 (hpr ▸ (Nat.mem_primeFactors.mp hr).2.1)
      exact (hcop_q.pow_right 2).symm
    · simp only [Function.onFun, s, Sum.elim_inr]
      have hab : a ≠ b := fun h ↦ hij (congrArg Sum.inr h)
      have hp_ne : (φ a).1 ≠ (φ b).1 := fun h ↦ hab (φ.injective (Subtype.ext h))
      have hcop_ab : Nat.Coprime (φ a).1 (φ b).1 :=
        (Nat.coprime_primes (hP _ (φ a).2).1 (hP _ (φ b).2).1).mpr hp_ne
      exact (hcop_ab.pow_left 2).pow_right 2
  obtain ⟨n₀, hn₀⟩ := Nat.chineseRemainderOfFinset target s Finset.univ hs_ne0 hpp
  let M_prod : ℕ := ∏ i ∈ (Finset.univ : Finset ι), s i
  have hM_pos : 0 < M_prod := Finset.prod_pos fun i hi ↦ Nat.pos_of_ne_zero (hs_ne0 i hi)
  let n' : ℕ := n₀ + M_prod
  have hn'Q₀ : n' ≡ n [MOD Q₀] := by
    have hdvd : Q₀ ∣ M_prod := Finset.dvd_prod_of_mem s (Finset.mem_univ (Sum.inl ()))
    have h1 := hn₀ (Sum.inl ()) (Finset.mem_univ _)
    simp only [s, target, Sum.elim_inl] at h1
    rw [Nat.ModEq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
    exact h1
  have hn'_prime : ∀ a : J, n' + a.1 ≡ (φ a).1 [MOD (φ a).1 ^ 2] := by
    intro a
    have ha_le : a.1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp a.2).1).2
    have hp_gt : k < (φ a).1 := (hP _ (φ a).2).2.1
    have h_tq : ((φ a).1 ^ 2 + (φ a).1 - a.1) + a.1 = (φ a).1 ^ 2 + (φ a).1 := by omega
    have hdvd : (φ a).1 ^ 2 ∣ M_prod := Finset.dvd_prod_of_mem s (Finset.mem_univ (Sum.inr a))
    have h1 := hn₀ (Sum.inr a) (Finset.mem_univ _)
    simp only [s, target, Sum.elim_inr] at h1
    rw [Nat.ModEq, Nat.add_mod, show n' % ((φ a).1 ^ 2) =
        ((φ a).1 ^ 2 + (φ a).1 - a.1) % ((φ a).1 ^ 2) by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]; exact h1,
      ← Nat.add_mod, h_tq, Nat.add_mod_left]
  have hχ_mem := isPmOneCompletelyMultiplicative_modifiedCharacter hχ hη
  refine ⟨n', fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hmod_j : n' + j ≡ n + j [MOD Q₀] := hn'Q₀.add_right j
  have hχ_eq : modifiedCharacter χ η (n' + j) = modifiedCharacter χ η (n + j) :=
    modifiedCharacter_eq_of_modEq χ η (by omega) (by omega) hqQ₀ (hQ₀_exp j hj) hmod_j
  have hfac_p : ∀ p ∈ P, (n' + j).factorization p =
      if ∃ hjJ : j ∈ J, (φ ⟨j, hjJ⟩).1 = p then 1 else 0 := by
    intro p hpP
    let a : J := φ.symm ⟨p, hpP⟩
    have hpa : (φ a).1 = p := congrArg Subtype.val (φ.apply_symm_apply ⟨p, hpP⟩)
    have hp_prime : p.Prime := (hP p hpP).1
    have hp_gt : k < p := (hP p hpP).2.1
    have hmod_a : n' + a.1 ≡ p [MOD p ^ 2] := hpa ▸ hn'_prime a
    have hp_dvd_a : p ∣ n' + a.1 := by
      have h1 : (n' + a.1) % p ^ 2 = p := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by nlinarith : p < p ^ 2)] at hmod_a
        exact hmod_a
      have h2 : (n' + a.1) % (p * p) % p = p % p := by rw [← sq, h1]
      rw [Nat.mod_mul_left_mod, Nat.mod_self] at h2
      exact Nat.dvd_of_mod_eq_zero h2
    by_cases hja : j = a.1
    · have hjJ : j ∈ J := hja ▸ a.2
      have hφj : (φ ⟨j, hjJ⟩).1 = p := by
        have : (⟨j, hjJ⟩ : J) = a := Subtype.ext hja
        rw [this, hpa]
      rw [ite_eq_left ⟨hjJ, hφj⟩, hja]
      have hge1 : 1 ≤ (n' + a.1).factorization p :=
        hp_prime.factorization_pos_of_dvd (by omega) hp_dvd_a
      have hnot_p2 : ¬ p ^ 2 ∣ n' + a.1 := by
        intro hp2
        have h0 : (n' + a.1) % p ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hp2
        rw [Nat.ModEq, h0, Nat.mod_eq_of_lt (by nlinarith : p < p ^ 2)] at hmod_a
        omega
      have hlt2 : (n' + a.1).factorization p < 2 := by
        by_contra hge
        push Not at hge
        exact hnot_p2 ((hp_prime.pow_dvd_iff_le_factorization (by omega)).mpr hge)
      omega
    · have hnot_cond : ¬ ∃ hjJ : j ∈ J, (φ ⟨j, hjJ⟩).1 = p := by
        rintro ⟨hjJ, hφj⟩
        have heq_sub : (⟨j, hjJ⟩ : J) = a := φ.injective (Subtype.ext (hφj.trans hpa.symm))
        exact hja (congrArg Subtype.val heq_sub)
      rw [ite_eq_right hnot_cond]
      refine Nat.factorization_eq_zero_of_not_dvd fun hp_dvd_j ↦ ?_
      have hj_mem := Finset.mem_Icc.mp hj
      have ha_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp a.2).1
      rcases lt_trichotomy j a.1 with hlt | heq | hgt
      · have hsub : p ∣ (n' + a.1) - (n' + j) := Nat.dvd_sub hp_dvd_a hp_dvd_j
        exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)
      · exact hja heq
      · have hsub : p ∣ (n' + j) - (n' + a.1) := Nat.dvd_sub hp_dvd_j hp_dvd_a
        exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)
  rw [ArithmeticFunction.pmul_apply, hχ_eq,
    primeFlip_eq_neg_one_pow_sum_factorization (fun p hp ↦ (hP p hp).1) (by omega)]
  have hsum_eq : ∑ p ∈ P, (n' + j).factorization p = if j ∈ J then 1 else 0 := by
    rw [Finset.sum_congr rfl hfac_p]
    by_cases hjJ : j ∈ J
    · rw [ite_eq_left hjJ]
      have hsingle : ∀ p ∈ P, (if ∃ hjJ : j ∈ J, (φ ⟨j, hjJ⟩).1 = p then (1 : ℕ) else 0) =
          if p = (φ ⟨j, hjJ⟩).1 then 1 else 0 := by
        intro p _
        by_cases hp_eq : p = (φ ⟨j, hjJ⟩).1
        · rw [ite_eq_left ⟨hjJ, hp_eq.symm⟩, ite_eq_left hp_eq]
        · rw [ite_eq_right (by rintro ⟨_, h⟩; exact hp_eq h.symm), ite_eq_right hp_eq]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' P (φ ⟨j, hjJ⟩).1,
        ite_eq_left (φ ⟨j, hjJ⟩).2]
    · rw [ite_eq_right hjJ]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [ite_eq_right (by rintro ⟨h, _⟩; exact hjJ h)]
  rw [hsum_eq]
  by_cases hjJ : j ∈ J
  · have hval : modifiedCharacter χ η (n + j) = -1 := (Finset.mem_filter.mp hjJ).2
    rw [ite_eq_left hjJ, hval]
    norm_num
  · have hne_neg1 : modifiedCharacter χ η (n + j) ≠ -1 := fun h ↦
      hjJ (Finset.mem_filter.mpr ⟨hj, h⟩)
    have hval : modifiedCharacter χ η (n + j) = 1 := by
      rcases hχ_mem.2 (n + j) (by omega) with h1 | hneg1
      · exact h1
      · exact absurd hneg1 hne_neg1
    rw [ite_eq_right hjJ, hval]
    norm_num

end Lemma21

/-! ### Exact formula $\delta_q(\tilde{\chi}_q, k) = \frac{1}{2}(k - S_q(\tilde{\chi}_q, k))$ -/

section MinModifiedPrimesFormula

/-- For every `r B : ℕ`, there exists a set of `r` distinct primes all strictly greater than `B`. -/
theorem exists_distinct_primes_gt (r B : ℕ) :
    ∃ P : Finset ℕ, P.card = r ∧ ∀ p ∈ P, p.Prime ∧ B < p := by
  induction r with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨P, hcard, hP⟩ := ih
    let M := max B (P.sup id)
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (M + 1)
    have hp_not_mem : p ∉ P := by
      intro hpP
      have hle : P.sup id ≤ M := le_max_right B _
      have hxp : p ≤ P.sup id := Finset.le_sup (f := id) hpP
      omega
    refine ⟨insert p P, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hp_not_mem, hcard]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxP
      · exact ⟨hp, by omega⟩
      · exact hP x hxP

/-- **Exact identity for $\delta_q(\tilde{\chi}_q, k)$** (`main.tex` line 285): for every $k \ge 1$
and every modified real character $\tilde{\chi}_q$ modulo $q \ge 1$,
$\delta_q(\tilde{\chi}_q, k) = \frac{1}{2}(k - S_q(\tilde{\chi}_q, k))$. -/
theorem minModifiedPrimes_eq_half_sub_maxIntervalCharacterSum {q k : ℕ} [NeZero q] (hk : 1 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsQuadratic) {η : ℕ → ℂ}
    (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) :
    (minModifiedPrimes χ η k : ℝ) =
      ((k : ℝ) - maxIntervalCharacterSum χ η k) / 2 := by
  have hf := isPmOneCompletelyMultiplicative_modifiedCharacter hχ hη
  let r : ℕ → ℕ := fun n ↦
    ((Finset.Icc 1 k).filter (fun m ↦ modifiedCharacter χ η (n + m) = -1)).card
  have hr_le : ∀ n : ℕ, r n ≤ k := fun n ↦
    (Finset.card_filter_le _ _).trans (by simp)
  have hsum_re : ∀ n : ℕ,
      (∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m)).re) =
        (k : ℝ) - 2 * (r n : ℝ) := by
    intro n
    have hterm : ∀ m ∈ Finset.Icc 1 k,
        (modifiedCharacter χ η (n + m)).re =
          1 - 2 * (if modifiedCharacter χ η (n + m) = -1 then (1 : ℝ) else 0) := by
      intro m hm
      have hm_pos : 1 ≤ n + m := by
        have := (Finset.mem_Icc.mp hm).1; omega
      rcases hf.2 (n + m) hm_pos with h1 | hneg1
      · rw [h1, ite_eq_right (by norm_num)]
        norm_num
      · rw [hneg1, ite_eq_left rfl]
        norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [r, Finset.sum_boole]
  let R_set : Set ℕ := Set.range r
  have hR_ne : R_set.Nonempty := ⟨r 0, ⟨0, rfl⟩⟩
  let r_min : ℕ := sInf R_set
  have hr_min_mem : r_min ∈ R_set := Nat.sInf_mem hR_ne
  obtain ⟨n₀, hn₀⟩ := hr_min_mem
  have hr_min_le : ∀ n : ℕ, r_min ≤ r n := fun n ↦ Nat.sInf_le ⟨n, rfl⟩
  have hS_eq : maxIntervalCharacterSum χ η k = (k : ℝ) - 2 * (r_min : ℝ) := by
    rw [maxIntervalCharacterSum_def]
    apply le_antisymm
    · refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [hsum_re n]
      have hle : (r_min : ℝ) ≤ (r n : ℝ) := Nat.cast_le.mpr (hr_min_le n)
      linarith
    · refine le_csSup ?_ ⟨n₀, ?_⟩
      · refine ⟨(k : ℝ), ?_⟩
        rintro _ ⟨n, rfl⟩
        dsimp only
        rw [hsum_re n]
        have hnonneg : (0 : ℝ) ≤ (r n : ℝ) := Nat.cast_nonneg _
        linarith
      · dsimp only
        rw [hsum_re n₀, hn₀]
  have hδ_eq : minModifiedPrimes χ η k = r_min := by
    rw [minModifiedPrimes_def]
    apply le_antisymm
    · obtain ⟨P, hcardP, hP_gt⟩ := exists_distinct_primes_gt r_min (max k q)
      have hP_val : IsValidModifiedPrimeSet q k P := by
        intro p hp
        obtain ⟨hp_prime, hp_max⟩ := hP_gt p hp
        refine ⟨hp_prime, lt_of_le_of_lt (le_max_left k q) hp_max, fun hdvd ↦ ?_⟩
        have hle := Nat.le_of_dvd (NeZero.pos q) hdvd
        have hq_lt : q < p := lt_of_le_of_lt (le_max_right k q) hp_max
        omega
      have hrun := lemma_2_1 hk hχ hη n₀ (hcardP.trans hn₀.symm) hP_val
      exact Nat.sInf_le ⟨P, hcardP, hP_val, hrun⟩
    · refine le_csInf ?_ ?_
      · obtain ⟨P, hcardP, hP_gt⟩ := exists_distinct_primes_gt r_min (max k q)
        have hP_val : IsValidModifiedPrimeSet q k P := by
          intro p hp
          obtain ⟨hp_prime, hp_max⟩ := hP_gt p hp
          refine ⟨hp_prime, lt_of_le_of_lt (le_max_left k q) hp_max, fun hdvd ↦ ?_⟩
          have hle := Nat.le_of_dvd (NeZero.pos q) hdvd
          have hq_lt : q < p := lt_of_le_of_lt (le_max_right k q) hp_max
          omega
        exact ⟨r_min, P, hcardP, hP_val, lemma_2_1 hk hχ hη n₀ (hcardP.trans hn₀.symm) hP_val⟩
      · rintro c ⟨S, rfl, hS_val, ⟨n, hn_run⟩⟩
        let J_n := (Finset.Icc 1 k).filter (fun m ↦ modifiedCharacter χ η (n + m) = -1)
        have hmap : ∀ m ∈ J_n, ∃ p ∈ S, p ∣ n + m := by
          intro m hm
          by_contra hno
          push Not at hno
          have hm1 : 1 ≤ n + m := by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
          have hflip1 : primeFlip (S : Set ℕ) (n + m) = 1 :=
            primeFlip_eq_one_of_forall_not_dvd hm1 fun p hpS _ ↦ hno p hpS
          have hprod1 := hn_run m (Finset.mem_filter.mp hm).1
          rw [ArithmeticFunction.pmul_apply, (Finset.mem_filter.mp hm).2, hflip1] at hprod1
          norm_num at hprod1
        choose g hgS hgdvd using hmap
        have hinj : Set.InjOn (fun m : ℕ ↦ if hm : m ∈ J_n then g m hm else 0) (J_n : Set ℕ) := by
          intro m₁ hm₁ m₂ hm₂ heq
          dsimp only at heq
          have hm₁' : m₁ ∈ J_n := hm₁
          have hm₂' : m₂ ∈ J_n := hm₂
          simp only [hm₁', hm₂', ↓reduceDIte] at heq
          set p := g m₁ hm₁'
          have hpS : p ∈ S := hgS m₁ hm₁'
          have hp_gt : k < p := (hS_val p hpS).2.1
          have hd1 : p ∣ n + m₁ := hgdvd m₁ hm₁'
          have hd2 : p ∣ n + m₂ := heq ▸ hgdvd m₂ hm₂'
          have hm1_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁').1
          have hm2_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂').1
          rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
          · have hsub : p ∣ (n + m₂) - (n + m₁) := Nat.dvd_sub hd2 hd1
            exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)
          · rfl
          · have hsub : p ∣ (n + m₁) - (n + m₂) := Nat.dvd_sub hd1 hd2
            exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)
        have hcard_le : J_n.card ≤ S.card := by
          refine Finset.card_le_card_of_injOn
            (fun m : ℕ ↦ if hm : m ∈ J_n then g m hm else 0) ?_ hinj
          intro m hm
          dsimp only
          have hm' : m ∈ J_n := hm
          simp only [hm', ↓reduceDIte]
          exact hgS m hm'
        exact (hr_min_le n).trans hcard_le
  rw [hδ_eq, hS_eq]
  ring

/-- Every modified real character modulo $q \ge 1$ satisfies $\delta_q(\tilde{\chi}_q, k) \le k$. -/
theorem minModifiedPrimes_le_k {q k : ℕ} [NeZero q] (hk : 1 ≤ k)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsQuadratic) {η : ℕ → ℂ}
    (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) :
    minModifiedPrimes χ η k ≤ k := by
  have heq := minModifiedPrimes_eq_half_sub_maxIntervalCharacterSum hk hχ hη
  have hS_ge : -(k : ℝ) ≤ maxIntervalCharacterSum χ η k := by
    have h0_le : ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (0 + m)).re ≤
        maxIntervalCharacterSum χ η k := by
      refine le_csSup ?_ ⟨0, rfl⟩
      refine ⟨(k : ℝ), ?_⟩
      rintro _ ⟨n, rfl⟩
      dsimp only
      have hf := isPmOneCompletelyMultiplicative_modifiedCharacter hχ hη
      calc
        ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (n + m)).re
            ≤ ∑ _m ∈ Finset.Icc 1 k, (1 : ℝ) := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm1 : 1 ≤ n + m := by have := (Finset.mem_Icc.mp hm).1; omega
              rcases hf.2 (n + m) hm1 with h | h <;> simp [h]
        _ = (k : ℝ) := by simp
    have hf := isPmOneCompletelyMultiplicative_modifiedCharacter hχ hη
    have hlow : -(k : ℝ) ≤ ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (0 + m)).re := by
      calc
        -(k : ℝ) = ∑ _m ∈ Finset.Icc 1 k, (-1 : ℝ) := by simp
        _ ≤ ∑ m ∈ Finset.Icc 1 k, (modifiedCharacter χ η (0 + m)).re := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
              rw [zero_add]
              rcases hf.2 m hm1 with h | h <;> simp [h]
    linarith
  have hreal : (minModifiedPrimes χ η k : ℝ) ≤ (k : ℝ) := by linarith
  exact Nat.cast_le.mp hreal

/-- If every modified real character satisfies $\delta_q(\tilde{\chi}_q, k) \le C$, then
$\delta(k) \le C$. -/
theorem maxModifiedPrimes_le {k C : ℕ} (_hk : 1 ≤ k)
    (hbound : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ),
      χ.IsQuadratic → (∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) →
        minModifiedPrimes χ η k ≤ C) :
    maxModifiedPrimes k ≤ C := by
  rw [maxModifiedPrimes_def]
  have hne : {r : ℕ | ∃ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ),
      χ.IsQuadratic ∧ (∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) ∧
        minModifiedPrimes χ η k = r}.Nonempty := by
    refine ⟨minModifiedPrimes (1 : DirichletCharacter ℂ 1) (fun _ ↦ 1) k,
      1, ⟨by decide⟩, 1, fun _ ↦ 1, ?_, fun _ _ _ ↦ Or.inl rfl, rfl⟩
    intro a
    right; left
    exact Subsingleton.elim a 1 ▸ map_one _
  refine csSup_le hne ?_
  rintro r ⟨q, hq, χ, η, hχ, hη, rfl⟩
  exact hbound q χ η hχ hη

end MinModifiedPrimesFormula

/-! ### Lemma 2.2: Harmonic and logarithmic mean-value bounds -/

section Lemma22

/-- Orthogonality of a non-principal Dirichlet character $\chi \ne 1$ over $\mathbb{Z}/q\mathbb{Z}$
($q > 1$): $\sum_{a \in \mathbb{Z}/q\mathbb{Z}} \chi(a) = 0$. -/
theorem sum_dirichletCharacter_mod_eq_zero {q : ℕ} [NeZero q] (_hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∑ a : ZMod q, χ a = 0 := by
  have hex : ∃ u : (ZMod q)ˣ, χ u ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hχ
    ext u
    rw [hall u]
    simp
  obtain ⟨u, hu⟩ := hex
  have hshift : ∑ a : ZMod q, χ ((u : ZMod q) * a) = ∑ a : ZMod q, χ a :=
    Equiv.sum_comp (MulAction.toPerm u) (fun a : ZMod q ↦ χ a)
  have hmul : χ u * ∑ a : ZMod q, χ a = ∑ a : ZMod q, χ a := by
    rw [Finset.mul_sum]
    simpa [map_mul] using hshift
  have h0 : (χ u - 1) * ∑ a : ZMod q, χ a = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hu)

/-- Every complete residue block of length $q > 1$ sums to $0$ under a non-principal character
$\chi \ne 1$. -/
private lemma sum_dirichletCharacter_block_eq_zero {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (m : ℕ) :
    ∑ j ∈ Finset.range q, χ ((m + j : ℕ) : ZMod q) = 0 := by
  have hbij : ∑ j ∈ Finset.range q, χ ((m + j : ℕ) : ZMod q) = ∑ a : ZMod q, χ a := by
    refine Finset.sum_bij (fun (j : ℕ) (_ : j ∈ Finset.range q) ↦ ((m + j : ℕ) : ZMod q))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro j₁ hj₁ j₂ hj₂ heq
      have hj_eq : (j₁ : ZMod q) = (j₂ : ZMod q) := by simpa [Nat.cast_add] using heq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj₁),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hj₂)] using congrArg ZMod.val hj_eq
    · intro a _
      let k := (a.val + (q - m % q)) % q
      refine ⟨k, Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos q)), ?_⟩
      have hmod : m + k ≡ a.val [MOD q] := by
        have hm_lt : m % q < q := Nat.mod_lt m (NeZero.pos q)
        have hdiv_mod : q * (m / q) + m % q = m := Nat.div_add_mod m q
        have hstep1 : m + k ≡ m + (a.val + (q - m % q)) [MOD q] :=
          (Nat.mod_modEq _ q).add_left m
        have hstep2 : m + (a.val + (q - m % q)) ≡ a.val [MOD q] := by
          have hsum : m + (a.val + (q - m % q)) = a.val + (m / q + 1) * q := by
            have hmul_q : (m / q + 1) * q = q * (m / q) + q := by ring
            omega
          rw [hsum, Nat.ModEq, Nat.add_mul_mod_self_right]
        exact hstep1.trans hstep2
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod, ZMod.natCast_zmod_val]
  rw [hbij, sum_dirichletCharacter_mod_eq_zero hq hχ]

/-- Partial sums of a non-principal Dirichlet character $\chi \ne 1$ modulo $q > 1$ satisfy
$\|\sum_{n=1}^M \chi(n)\| \le q$ for all $M \in \mathbb{N}$. -/
theorem norm_sum_dirichletCharacter_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 M, χ n‖ ≤ (q : ℝ) := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hlt : M < q
    · calc ‖∑ n ∈ Finset.Icc 1 M, χ n‖
          ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ χ.norm_le_one n)
        _ = (M : ℝ) := by simp
        _ ≤ (q : ℝ) := Nat.cast_le.mpr (le_of_lt hlt)
    · push Not at hlt
      set d := M - q
      have hsplit : Finset.Icc 1 M = Finset.Icc 1 d ∪ Finset.Icc (d + 1) M := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 d) (Finset.Icc (d + 1) M) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      have hblock : ∑ n ∈ Finset.Icc (d + 1) M, χ n = 0 := by
        have hbij : ∑ n ∈ Finset.Icc (d + 1) M, χ n =
            ∑ j ∈ Finset.range q, χ (((d + 1) + j : ℕ) : ZMod q) :=
          Finset.sum_bij (fun (n : ℕ) (_ : n ∈ Finset.Icc (d + 1) M) ↦ n - (d + 1))
            (fun n hn ↦ by have := Finset.mem_Icc.mp hn; rw [Finset.mem_range]; dsimp [d]; omega)
            (fun _ hn₁ _ hn₂ heq ↦ by
              have := Finset.mem_Icc.mp hn₁; have := Finset.mem_Icc.mp hn₂; omega)
            (fun j hj ↦ ⟨(d + 1) + j, Finset.mem_Icc.mpr ⟨by omega,
              by have := Finset.mem_range.mp hj; dsimp [d]; omega⟩, by omega⟩)
            (fun n hn ↦ congrArg _ (congrArg Nat.cast
              (Nat.add_sub_cancel' (Finset.mem_Icc.mp hn).1).symm))
        rw [hbij, sum_dirichletCharacter_block_eq_zero hq hχ (d + 1)]
      rw [hsplit, Finset.sum_union hdisj, hblock, add_zero]
      exact ih d (by omega)

/-- Abel summation identity for weighted sums $\sum_{n=1}^M a(n) / n$. -/
private lemma sum_div_eq_abel {a : ℕ → ℂ} (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, a n / (n : ℂ)) =
      (if M = 0 then 0 else (∑ k ∈ Finset.Icc 1 M, a k) / (M : ℂ)) +
        ∑ m ∈ Finset.Icc 1 (M - 1),
          (∑ k ∈ Finset.Icc 1 m, a k) * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have hIcc_succ : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc_m : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_succ, Finset.sum_insert (by simp), ih, ite_eq_right hM.ne', Nat.add_sub_cancel]
      conv_rhs =>
        rw [ite_eq_right (Nat.succ_ne_zero M)]
        arg 2; rw [hIcc_m, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      conv_rhs => arg 1; rw [Finset.sum_insert (by simp)]
      ring

/-- Harmonic partial sums of a non-principal Dirichlet character $\chi \ne 1$ modulo $q > 1$
satisfy $\|\sum_{n=1}^M \chi(n) / n\| \le q$ for all $M \in \mathbb{N}$. -/
theorem norm_sum_dirichletCharacter_div_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ)‖ ≤ (q : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [sum_div_eq_abel M, ite_eq_right hM.ne']
    have h1 : ‖(∑ k ∈ Finset.Icc 1 M, χ k) / (M : ℂ)‖ ≤ (q : ℝ) / (M : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (norm_sum_dirichletCharacter_le hq hχ M) (Nat.cast_nonneg M)
    have h2 : ‖∑ m ∈ Finset.Icc 1 (M - 1),
        (∑ k ∈ Finset.Icc 1 m, χ k) * (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ))‖ ≤
        ∑ m ∈ Finset.Icc 1 (M - 1), (q : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
      have hnn : 0 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hm_pos (by exact_mod_cast Nat.le_succ m))
      have hdiff : ‖1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ)‖ =
          1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [show (1 / (m : ℂ) - 1 / ((m + 1 : ℕ) : ℂ)) =
          (((1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [norm_mul, hdiff]
      exact mul_le_mul_of_nonneg_right (norm_sum_dirichletCharacter_le hq hχ m) hnn
    have htel_unit : (1 : ℝ) / (M : ℝ) +
        ∑ m ∈ Finset.Icc 1 (M - 1), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) = 1 := by
      clear h1 h2
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ m _ _ =>
        have hIcc_m : Finset.Icc 1 (m + 1 - 1) = insert m (Finset.Icc 1 (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc_m, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; linarith
    have htel : (q : ℝ) / (M : ℝ) +
        ∑ m ∈ Finset.Icc 1 (M - 1), (q : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) = (q : ℝ) := by
      rw [← Finset.mul_sum, show (q : ℝ) / (M : ℝ) +
        (q : ℝ) * ∑ m ∈ Finset.Icc 1 (M - 1), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
        (q : ℝ) * ((1 : ℝ) / (M : ℝ) +
          ∑ m ∈ Finset.Icc 1 (M - 1), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) by ring,
        htel_unit, mul_one]
    exact (norm_add_le _ _).trans (by linarith)

/-- Splitting $\sum_{n=1}^M \tilde{\chi}_q(n) / n$ by the $q$-smooth part $d \mid q^K$ whenever
$M \le K$. -/
private lemma sum_modifiedCharacter_div_eq_sum_divisors_pow {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (η : ℕ → ℂ) {M K : ℕ} (hMK : M ≤ K) :
    ∑ n ∈ Finset.Icc 1 M, modifiedCharacter χ η n / (n : ℂ) =
      ∑ d ∈ (q ^ K).divisors,
        (modifiedCharacter χ η d / (d : ℂ)) * ∑ u ∈ Finset.Icc 1 (M / d), χ u / (u : ℂ) := by
  have hcm : (modifiedCharacter χ η).IsCompletelyMultiplicative :=
    isCompletelyMultiplicative_ofPrimeSign _
  let smoothPart : ℕ → ℕ := fun n ↦ ∏ p ∈ q.primeFactors, p ^ n.factorization p
  have hsp_dvd_n : ∀ {n : ℕ}, 1 ≤ n → smoothPart n ∣ n := fun {n} hn ↦ by
    have heq : smoothPart n = ∏ r ∈ q.primeFactors ∩ n.primeFactors, r ^ n.factorization r := by
      refine (Finset.prod_subset Finset.inter_subset_left fun r _ hnot ↦ ?_).symm
      have hr_not : r ∉ n.primeFactors := fun hmem ↦ hnot (Finset.mem_inter.mpr ⟨‹_›, hmem⟩)
      have h0 : n.factorization r = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hr_not)
      simp [h0]
    rw [heq]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right).trans
      (dvd_of_eq (Nat.prod_primeFactors_pow_factorization (by omega)).symm)
  have hsmooth_dvd_pow : ∀ n ∈ Finset.Icc 1 M, smoothPart n ∣ q ^ K := by
    intro n hn
    have hn_le : n ≤ M := (Finset.mem_Icc.mp hn).2
    have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hsp_pos : 0 < smoothPart n := Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    refine (?_ : smoothPart n ∣ q ^ M).trans (Nat.pow_dvd_pow q hMK)
    rw [← Nat.factorization_le_iff_dvd hsp_pos.ne' (pow_ne_zero M (NeZero.ne q))]
    intro p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hpq : p ∣ q
    · by_cases hprime : p.Prime
      · have hfq : 1 ≤ q.factorization p := hprime.factorization_pos_of_dvd (NeZero.ne q) hpq
        have hfn_le : n.factorization p ≤ M := by
          have h1 := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
          have h2 := le_of_lt (Nat.lt_pow_self hprime.one_lt (n := n.factorization p))
          omega
        have hfac_sp := (Nat.factorization_le_iff_dvd hsp_pos.ne' (by omega)).mpr
          (hsp_dvd_n hn_pos) p
        nlinarith
      · simp [Nat.factorization_eq_zero_of_not_prime _ hprime]
    · have h0 : (smoothPart n).factorization p = 0 := by
        by_cases hprime : p.Prime
        · refine Nat.factorization_eq_zero_of_not_dvd fun hpd ↦ ?_
          obtain ⟨r, hr, hr_dvd⟩ := prime_dvd_finset_prod' hprime hpd
          exact hpq (Nat.prime_eq_prime_of_dvd_pow hprime
            (Nat.prime_of_mem_primeFactors hr) hr_dvd ▸ (Nat.mem_primeFactors.mp hr).2.1)
        · exact Nat.factorization_eq_zero_of_not_prime _ hprime
      simp [h0]
  have hsmooth_split : ∀ n : ℕ, 1 ≤ n →
      smoothPart n ∣ n ∧ (n / smoothPart n).Coprime q ∧
        modifiedCharacter χ η n = modifiedCharacter χ η (smoothPart n) * χ (n / smoothPart n) := by
    intro n hn
    have hsp_pos : 0 < smoothPart n := Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hdvd_n := hsp_dvd_n hn
    have hcop : (n / smoothPart n).Coprime q := Nat.coprime_of_dvd fun p hp hp_div hpq ↦ by
      have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩
      have hpow_dvd : p ^ (n.factorization p + 1) ∣ n := by
        rw [pow_succ]
        have h2 := mul_dvd_mul
          (Finset.dvd_prod_of_mem (fun r : ℕ ↦ r ^ n.factorization r) hp_mem) hp_div
        rwa [Nat.mul_div_cancel' hdvd_n] at h2
      exact Nat.pow_succ_factorization_not_dvd (by omega) hp hpow_dvd
    have hmul := hcm.map_mul (smoothPart n) (n / smoothPart n)
    rw [Nat.mul_div_cancel' hdvd_n] at hmul
    rw [hmul, modifiedCharacter_eq_of_coprime χ η
      (Nat.div_pos (Nat.le_of_dvd hn hdvd_n) hsp_pos).ne' hcop]
    exact ⟨hdvd_n, hcop, rfl⟩
  rw [Finset.sum_congr rfl (fun d _ ↦ Finset.mul_sum _ _ _),
    ← Finset.sum_sigma (q ^ K).divisors (fun d ↦ Finset.Icc 1 (M / d))
      (fun du : Σ _ : ℕ, ℕ ↦ (modifiedCharacter χ η du.1 / (du.1 : ℂ)) * (χ du.2 / (du.2 : ℂ)))]
  let instDecCop : DecidablePred (fun du : Σ _ : ℕ, ℕ ↦ du.2.Coprime q) := Classical.decPred _
  let sigSet : Finset (Σ _ : ℕ, ℕ) :=
    ((q ^ K).divisors.sigma fun d ↦ Finset.Icc 1 (M / d)).filter (fun du ↦ du.2.Coprime q)
  have hzero_noncop : ∑ du ∈ (q ^ K).divisors.sigma fun d ↦ Finset.Icc 1 (M / d),
      (modifiedCharacter χ η du.1 / (du.1 : ℂ)) * (χ du.2 / (du.2 : ℂ)) =
      ∑ du ∈ sigSet, (modifiedCharacter χ η du.1 / (du.1 : ℂ)) * (χ du.2 / (du.2 : ℂ)) :=
    (Finset.sum_filter_of_ne fun du _ hne ↦ by
      by_contra hncop
      have hnu : ¬ IsUnit ((du.2 : ℕ) : ZMod q) := fun hu ↦
        hncop ((ZMod.isUnit_iff_coprime du.2 q).mp hu)
      rw [MulChar.map_nonunit χ hnu, zero_div, mul_zero] at hne; exact hne rfl).symm
  rw [hzero_noncop]
  refine Finset.sum_bij
    (fun (n : ℕ) (_ : n ∈ Finset.Icc 1 M) ↦ (⟨smoothPart n, n / smoothPart n⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hdvd, hcop, _⟩ := hsmooth_split n (Finset.mem_Icc.mp hn).1
    have hsp_pos : 0 < smoothPart n := Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    dsimp only [sigSet]
    rw [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Icc]
    exact ⟨⟨⟨hsmooth_dvd_pow n hn, pow_ne_zero K (NeZero.ne q)⟩,
      Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hdvd) hsp_pos,
      Nat.div_le_div_right (Finset.mem_Icc.mp hn).2⟩, hcop⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    obtain ⟨hd1, _, _⟩ := hsmooth_split n₁ (Finset.mem_Icc.mp hn₁).1
    obtain ⟨hd2, _, _⟩ := hsmooth_split n₂ (Finset.mem_Icc.mp hn₂).1
    have h1 : smoothPart n₁ = smoothPart n₂ := congrArg Sigma.fst heq
    have h2 : n₁ / smoothPart n₁ = n₂ / smoothPart n₂ := by simpa using congrArg Sigma.snd heq
    calc n₁ = smoothPart n₁ * (n₁ / smoothPart n₁) := (Nat.mul_div_cancel' hd1).symm
      _ = smoothPart n₂ * (n₂ / smoothPart n₂) := by congr 1
      _ = n₂ := Nat.mul_div_cancel' hd2
  · rintro ⟨d, u⟩ hdu
    dsimp only [sigSet] at hdu
    rw [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Icc] at hdu
    obtain ⟨⟨⟨hd_dvd, _⟩, hu1, hu_le⟩, hcop⟩ := hdu
    dsimp only at hu1 hu_le hcop
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (pow_pos (NeZero.pos q) K)
    have hdu_le : d * u ≤ M := (Nat.mul_le_mul_left d hu_le).trans (Nat.mul_div_le M d)
    have hsp_eq : smoothPart (d * u) = d := by
      have hfac_eq : ∀ p ∈ q.primeFactors, (d * u).factorization p = d.factorization p := by
        intro p hp
        have hpq : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
        have hprime := Nat.prime_of_mem_primeFactors hp
        rw [Nat.factorization_mul hd_pos.ne' (by omega), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd fun hpu ↦
            Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hprime, hpu, hpq⟩ hcop, add_zero]
      have hd_pf : d.primeFactors ⊆ q.primeFactors := fun p hp ↦
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow
            ((Nat.dvd_of_mem_primeFactors hp).trans hd_dvd), NeZero.ne q⟩
      rw [show smoothPart (d * u) = ∏ p ∈ q.primeFactors, p ^ d.factorization p from
        Finset.prod_congr rfl fun p hp ↦ by rw [hfac_eq p hp], ← Finset.prod_subset hd_pf]
      · exact (Nat.prod_primeFactors_pow_factorization hd_pos.ne').symm
      · intro p _ hnot
        have h0 : d.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
        simp [h0]
    refine ⟨d * u, Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hu1, hdu_le⟩, ?_⟩
    ext
    · exact hsp_eq
    · dsimp only; rw [hsp_eq, Nat.mul_div_cancel_left u hd_pos]
  · intro n hn
    obtain ⟨hdvd, _, hmul⟩ := hsmooth_split n (Finset.mem_Icc.mp hn).1
    have hn_eq : (n : ℂ) = (smoothPart n : ℂ) * ((n / smoothPart n : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    rw [hmul, hn_eq, div_mul_div_comm]

private lemma sum_divisors_pow_eq_prod_primeFactors {R : Type*} [CommSemiring R]
    {q : ℕ} [NeZero q] {K : ℕ} (hK : K ≠ 0) {f : ArithmeticFunction R}
    (hf : f.IsCompletelyMultiplicative) :
    ∑ d ∈ (q ^ K).divisors, f d =
      ∏ p ∈ q.primeFactors, ∑ e ∈ Finset.range (K * q.factorization p + 1), f p ^ e := by
  have hmul : (f * (ArithmeticFunction.zeta : ArithmeticFunction R)).IsMultiplicative :=
    hf.isMultiplicative.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hqK : q ^ K ≠ 0 := pow_ne_zero K (NeZero.ne q)
  rw [← ArithmeticFunction.coe_mul_zeta_apply,
    hmul.multiplicative_factorization _ hqK, Finsupp.prod,
    Nat.support_factorization, Nat.primeFactors_pow q hK]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, Nat.divisors_prime_pow hp_prime, Finset.sum_map]
  exact Finset.sum_congr rfl fun e _ ↦ hf.map_pow p e

/-- Harmonic partial sums of a modified non-principal character $\tilde{\chi}_q$ ($\chi_q \ne 1$,
$q > 1$) satisfy $\|\sum_{n=1}^M \tilde{\chi}_q(n) / n\| \le q^2 / \varphi(q)$ for all
$M \in \mathbb{N}$. -/
theorem norm_sum_modifiedCharacter_div_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hχ_quad : χ.IsQuadratic) {η : ℕ → ℂ}
    (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) (M : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 M, modifiedCharacter χ η n / (n : ℂ)‖ ≤
      (q : ℝ) ^ 2 / (Nat.totient q : ℝ) := by
  have hf := isPmOneCompletelyMultiplicative_modifiedCharacter hχ_quad hη
  have hreindex := sum_modifiedCharacter_div_eq_sum_divisors_pow χ η (le_rfl : M ≤ M)
  have hdiv_sum :
      ∑ d ∈ (q ^ M).divisors, (1 : ℝ) / (d : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by
    have htot_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [pow_zero, Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, div_one]
      rw [le_div_iff₀ htot_pos, one_mul]
      exact_mod_cast Nat.totient_le q
    · rw [le_div_iff₀ htot_pos]
      have htot_eq : (Nat.totient q : ℝ) =
          (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
        rw [Nat.totient_eq_div_primeFactors_mul q]
        have hprod_ne : ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ≠ 0 := by
          push_cast
          exact Finset.prod_ne_zero_iff.mpr fun p hp ↦
            Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
        rw [Nat.cast_mul, Nat.cast_div (Nat.prod_primeFactors_dvd q) hprod_ne]
        push_cast
        rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
        congr 1
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
        field_simp
      let g : ArithmeticFunction ℝ := ⟨fun n ↦ if n = 0 then 0 else (1 : ℝ) / (n : ℝ), rfl⟩
      have hg_cm : g.IsCompletelyMultiplicative := by
        refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨by simp [g], ?_⟩
        intro m n hm hn; simp [g, hm, hn]; ring
      have hg_sum : ∑ d ∈ (q ^ M).divisors, (1 : ℝ) / (d : ℝ) =
          ∑ d ∈ (q ^ M).divisors, g d := Finset.sum_congr rfl fun d hd ↦ by
        have hd0 : d ≠ 0 := Nat.ne_of_gt
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (pow_pos (NeZero.pos q) M))
        simp [g, hd0]
      have hbound_prod : (∑ d ∈ (q ^ M).divisors, (1 : ℝ) / (d : ℝ)) *
          (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) ≤ 1 := by
        rw [hg_sum, sum_divisors_pow_eq_prod_primeFactors hM.ne' hg_cm, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have h1 : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦
            pow_nonneg (by simp only [g, ArithmeticFunction.coe_mk]; split_ifs <;> positivity) _)
            (by linarith)
        · have hgp : g p = (1 : ℝ) / (p : ℝ) := by
            simp [g, (Nat.prime_of_mem_primeFactors hp).ne_zero]
          rw [hgp, geom_sum_mul_neg]
          exact sub_le_self 1 (by positivity)
      rw [htot_eq, ← mul_assoc, mul_comm _ (q : ℝ), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hbound_prod (Nat.cast_nonneg q)).trans_eq (mul_one _)
  rw [hreindex]
  calc
    ‖∑ d ∈ (q ^ M).divisors,
        (modifiedCharacter χ η d / (d : ℂ)) * ∑ u ∈ Finset.Icc 1 (M / d), χ u / (u : ℂ)‖
        ≤ ∑ d ∈ (q ^ M).divisors, ((1 : ℝ) / (d : ℝ)) * (q : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
          have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
            (pow_pos (NeZero.pos q) M)
          rw [norm_mul, norm_div, hf.norm_apply hd_pos, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (norm_sum_dirichletCharacter_div_le hq hχ (M / d))
            (by positivity)
    _ = (∑ d ∈ (q ^ M).divisors, (1 : ℝ) / (d : ℝ)) * (q : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((q : ℝ) / (Nat.totient q : ℝ)) * (q : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv_sum (Nat.cast_nonneg q)
    _ = (q : ℝ) ^ 2 / (Nat.totient q : ℝ) := by ring

private lemma norm_sum_Icc_dirichletCharacter_rpow_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (M k : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) :
    ‖∑ n ∈ Finset.Icc (M + 1) (M + k), χ n / (n : ℂ) ^ (σ : ℂ)‖ ≤
      2 * (q : ℝ) / ((M + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [add_zero, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self M), Finset.sum_empty,
      norm_zero]
    positivity
  · let a : ℕ → ℂ := fun n ↦ χ n
    let S : ℕ → ℂ := fun m ↦ ∑ j ∈ Finset.Icc 1 m, a j
    let w : ℕ → ℂ := fun n ↦ (((1 / (n : ℝ) ^ σ) : ℝ) : ℂ)
    have hS_step : ∀ m : ℕ, S (m + 1) = a (m + 1) + S m := fun m ↦ by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      dsimp only [S]; rw [hIcc, Finset.sum_insert (by simp)]
    have hterm_eq : ∀ n ∈ Finset.Icc (M + 1) (M + k),
        χ n / (n : ℂ) ^ (σ : ℂ) = a n * w n := fun n hn ↦ by
      have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hcpow : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
          ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
          ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          ← Real.rpow_def_of_pos (Nat.cast_pos.mpr hn1)]
      rw [hcpow]; dsimp only [a, w]; push_cast; rw [div_eq_mul_one_div]
    have habel : ∀ j : ℕ, 1 ≤ j →
        ∑ n ∈ Finset.Icc (M + 1) (M + j), a n * w n =
          S (M + j) * w (M + j) - S M * w (M + 1) +
            ∑ m ∈ Finset.Icc (M + 1) (M + j - 1), S m * (w m - w (m + 1)) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, add_tsub_cancel_right,
          Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self M), Finset.sum_empty, add_zero]
        rw [hS_step M]; ring
      | succ j _ ih =>
        have hI1 : Finset.Icc (M + 1) (M + (j + 1)) =
            insert (M + j + 1) (Finset.Icc (M + 1) (M + j)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hI2 : Finset.Icc (M + 1) (M + (j + 1) - 1) =
            insert (M + j) (Finset.Icc (M + 1) (M + j - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI1, Finset.sum_insert (by simp), ih, hI2,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          show M + (j + 1) = M + j + 1 by omega, hS_step (M + j)]
        ring
    have htel : ∀ j : ℕ, 1 ≤ j →
        ∑ m ∈ Finset.Icc (M + 1) (M + j - 1),
          (1 / (m : ℝ) ^ σ - 1 / ((m + 1 : ℕ) : ℝ) ^ σ) =
          1 / ((M + 1 : ℕ) : ℝ) ^ σ - 1 / ((M + j : ℕ) : ℝ) ^ σ := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => simp
      | succ j _ ih =>
        have hI2 : Finset.Icc (M + 1) (M + (j + 1) - 1) =
            insert (M + j) (Finset.Icc (M + 1) (M + j - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
          show M + (j + 1) = M + j + 1 by omega]
        ring
    rw [Finset.sum_congr rfl hterm_eq, habel k hk]
    have hnorm_w : ∀ n : ℕ, ‖w n‖ = 1 / (n : ℝ) ^ σ := fun n ↦ by
      dsimp only [w]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hb1 : ‖S (M + k) * w (M + k)‖ ≤ (q : ℝ) * (1 / ((M + k : ℕ) : ℝ) ^ σ) := by
      rw [norm_mul, hnorm_w]
      exact mul_le_mul_of_nonneg_right (norm_sum_dirichletCharacter_le hq hχ (M + k))
        (by positivity)
    have hb2 : ‖S M * w (M + 1)‖ ≤ (q : ℝ) * (1 / ((M + 1 : ℕ) : ℝ) ^ σ) := by
      rw [norm_mul, hnorm_w]
      exact mul_le_mul_of_nonneg_right (norm_sum_dirichletCharacter_le hq hχ M) (by positivity)
    have hb3 : ‖∑ m ∈ Finset.Icc (M + 1) (M + k - 1), S m * (w m - w (m + 1))‖ ≤
        (q : ℝ) * (1 / ((M + 1 : ℕ) : ℝ) ^ σ - 1 / ((M + k : ℕ) : ℝ) ^ σ) := by
      calc
        ‖∑ m ∈ Finset.Icc (M + 1) (M + k - 1), S m * (w m - w (m + 1))‖
            ≤ ∑ m ∈ Finset.Icc (M + 1) (M + k - 1),
                (q : ℝ) * (1 / (m : ℝ) ^ σ - 1 / ((m + 1 : ℕ) : ℝ) ^ σ) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
              have hm_pos : (0 : ℝ) < (m : ℝ) := by
                have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (by omega : 0 < m)
              have hle_rpow : (m : ℝ) ^ σ ≤ ((m + 1 : ℕ) : ℝ) ^ σ :=
                Real.rpow_le_rpow hm_pos.le (by exact_mod_cast Nat.le_succ m) (by linarith)
              have hdiff_nn : 0 ≤ 1 / (m : ℝ) ^ σ - 1 / ((m + 1 : ℕ) : ℝ) ^ σ :=
                sub_nonneg.mpr (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hm_pos σ) hle_rpow)
              have hw_sub : ‖w m - w (m + 1)‖ =
                  1 / (m : ℝ) ^ σ - 1 / ((m + 1 : ℕ) : ℝ) ^ σ := by
                have heq : w m - w (m + 1) =
                    (((1 / (m : ℝ) ^ σ - 1 / ((m + 1 : ℕ) : ℝ) ^ σ) : ℝ) : ℂ) := by
                  dsimp only [w]; push_cast; rfl
                rw [heq, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
              rw [norm_mul, hw_sub]
              exact mul_le_mul_of_nonneg_right (norm_sum_dirichletCharacter_le hq hχ m) hdiff_nn
        _ = (q : ℝ) * (1 / ((M + 1 : ℕ) : ℝ) ^ σ - 1 / ((M + k : ℕ) : ℝ) ^ σ) := by
              rw [← Finset.mul_sum, htel k hk]
    have htot_σ : ‖S (M + k) * w (M + k) - S M * w (M + 1) +
        ∑ m ∈ Finset.Icc (M + 1) (M + k - 1), S m * (w m - w (m + 1))‖ ≤
        2 * (q : ℝ) / ((M + 1 : ℕ) : ℝ) ^ σ := by
      have htri1 := norm_add_le (S (M + k) * w (M + k) - S M * w (M + 1))
        (∑ m ∈ Finset.Icc (M + 1) (M + k - 1), S m * (w m - w (m + 1)))
      have htri2 := norm_sub_le (S (M + k) * w (M + k)) (S M * w (M + 1))
      have heq_alg : (q : ℝ) * (1 / ((M + k : ℕ) : ℝ) ^ σ) +
          (q : ℝ) * (1 / ((M + 1 : ℕ) : ℝ) ^ σ) +
          (q : ℝ) * (1 / ((M + 1 : ℕ) : ℝ) ^ σ - 1 / ((M + k : ℕ) : ℝ) ^ σ) =
          2 * (q : ℝ) / ((M + 1 : ℕ) : ℝ) ^ σ := by ring
      linarith
    have hM1_ge1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
    have hrpow_ge : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ σ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM1_ge1 hσ
    exact htot_σ.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hrpow_ge)

/-- **Uniform Abel tail bound for $L(1, \chi)$**: for any non-principal Dirichlet character
$\chi \ne 1$ modulo $q > 1$ and every $M \in \mathbb{N}$,
$\|L(1, \chi) - \sum_{n=1}^M \chi(n) / n\| \le 2q / (M + 1)$. -/
theorem norm_LFunction_one_sub_sum_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (M : ℕ) :
    ‖DirichletCharacter.LFunction χ 1 - ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ)‖ ≤
      2 * (q : ℝ) / ((M + 1 : ℕ) : ℝ) := by
  have hgt1 : ∀ {σ : ℝ}, 1 < σ →
      ‖DirichletCharacter.LFunction χ (σ : ℂ) -
        ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ) ^ (σ : ℂ)‖ ≤
        2 * (q : ℝ) / ((M + 1 : ℕ) : ℝ) := by
    intro σ hσ
    have hs : 1 < (σ : ℂ).re := by simpa using hσ
    have hsum : HasSum (LSeries.term (χ ·) (σ : ℂ)) (DirichletCharacter.LFunction χ (σ : ℂ)) := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
      exact (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).hasSum
    have htend_full := hsum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat (M + 1))
    have hsplit_k : ∀ k : ℕ,
        (∑ n ∈ Finset.range (k + (M + 1)), LSeries.term (χ ·) (σ : ℂ) n) -
          (∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ) ^ (σ : ℂ)) =
          ∑ n ∈ Finset.Icc (M + 1) (M + k), χ n / (n : ℂ) ^ (σ : ℂ) := fun k ↦ by
      have hrange : Finset.range (k + (M + 1)) = insert 0 (Finset.Icc 1 (M + k)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hIcc : Finset.Icc 1 (M + k) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (M + k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (M + k)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      have hterms : ∀ n ∈ Finset.Icc 1 (M + k),
          LSeries.term (χ ·) (σ : ℂ) n = χ n / (n : ℂ) ^ (σ : ℂ) := fun n hn ↦
        LSeries.term_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1) (χ ·) (σ : ℂ)
      rw [hrange, Finset.sum_insert (by simp), LSeries.term_zero, zero_add,
        Finset.sum_congr rfl hterms, hIcc, Finset.sum_union hdisj, add_sub_cancel_left]
    have htend_tail : Tendsto (fun k : ℕ ↦
        ∑ n ∈ Finset.Icc (M + 1) (M + k), χ n / (n : ℂ) ^ (σ : ℂ)) atTop
        (nhds (DirichletCharacter.LFunction χ (σ : ℂ) -
          ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ) ^ (σ : ℂ))) :=
      (htend_full.sub tendsto_const_nhds).congr fun k ↦ hsplit_k k
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp htend_tail)
      (Filter.Eventually.of_forall fun k ↦
        norm_sum_Icc_dirichletCharacter_rpow_le hq hχ M k hσ.le)
  let σ_seq : ℕ → ℝ := fun m ↦ 1 + 1 / ((m : ℝ) + 1)
  have hσ_lim : Tendsto σ_seq atTop (nhds 1) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((m : ℝ) + 1)⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact h0.congr fun m ↦ by simp [σ_seq, one_div]
  have hσ_clim : Tendsto (fun m : ℕ ↦ (σ_seq m : ℂ)) atTop (nhds 1) :=
    ((Complex.continuous_ofReal.tendsto 1).comp hσ_lim).congr fun _ ↦ rfl
  have hL_lim : Tendsto (fun m : ℕ ↦ DirichletCharacter.LFunction χ (σ_seq m : ℂ))
      atTop (nhds (DirichletCharacter.LFunction χ 1)) :=
    ((DirichletCharacter.differentiable_LFunction hχ).continuous.tendsto 1).comp hσ_clim
  have hsum_lim : Tendsto
      (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ) ^ (σ_seq m : ℂ))
      atTop (nhds (∑ n ∈ Finset.Icc 1 M, χ n / (n : ℂ))) := by
    refine tendsto_finsetSum _ fun n hn ↦ ?_
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
    have hcont_pow : Continuous fun z : ℂ ↦ Complex.exp (Complex.log (n : ℂ) * z) :=
      Complex.continuous_exp.comp (continuous_const.mul continuous_id)
    have hpow_lim : Tendsto (fun m : ℕ ↦ (n : ℂ) ^ (σ_seq m : ℂ)) atTop (nhds (n : ℂ)) := by
      have h1 : Complex.exp (Complex.log (n : ℂ) * 1) = (n : ℂ) := by
        rw [mul_one, Complex.exp_log hn0]
      exact (h1 ▸ (hcont_pow.tendsto 1).comp hσ_clim).congr fun m ↦
        (Complex.cpow_def_of_ne_zero hn0 (σ_seq m : ℂ)).symm
    exact tendsto_const_nhds.div hpow_lim hn0
  refine le_of_tendsto (continuous_norm.tendsto _ |>.comp (hL_lim.sub hsum_lim))
    (Filter.Eventually.of_forall fun m ↦ hgt1 ?_)
  dsimp only [σ_seq]
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  linarith

private lemma sum_one_div_le_two_sqrt (m : ℕ) :
    ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsq_m1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hle_sq : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      conv_rhs => rw [← Real.sqrt_sq hm1_pos.le]
      exact Real.sqrt_le_sqrt hle_sq
    have hsq_m : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
      have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using Real.sq_sqrt hm1_pos.le
      have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      nlinarith
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      rw [div_le_iff₀ hm1_pos]; nlinarith
    linarith

private lemma norm_LFunction_one_sub_sum_le_six_sqrt {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (m : ℕ) :
    ‖DirichletCharacter.LFunction χ 1 - ∑ n ∈ Finset.Icc 1 m, χ n / (n : ℂ)‖ ≤
      6 * Real.sqrt q := by
  have hsqrt_q_ge1 : (1 : ℝ) ≤ Real.sqrt q :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hq.le)
  have hpart : ∀ k : ℕ, k ≤ q →
      ‖∑ n ∈ Finset.Icc 1 k, χ n / (n : ℂ)‖ ≤ 2 * Real.sqrt q := fun k hk ↦ by
    calc ‖∑ n ∈ Finset.Icc 1 k, χ n / (n : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 k, (1 : ℝ) / (n : ℝ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
            rw [norm_div, Complex.norm_natCast]
            exact div_le_div_of_nonneg_right (χ.norm_le_one n) (Nat.cast_nonneg n))
      _ ≤ 2 * Real.sqrt k := sum_one_div_le_two_sqrt k
      _ ≤ 2 * Real.sqrt q := by gcongr
  by_cases hmq : m ≤ q
  · have h1 := norm_LFunction_one_sub_sum_le hq hχ q
    have h2 : 2 * (q : ℝ) / ((q + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]; push_cast; linarith
    have htri_q : ‖DirichletCharacter.LFunction χ 1‖ ≤
        ‖DirichletCharacter.LFunction χ 1 - ∑ n ∈ Finset.Icc 1 q, χ n / (n : ℂ)‖ +
          ‖∑ n ∈ Finset.Icc 1 q, χ n / (n : ℂ)‖ := by
      simpa using norm_add_le
        (DirichletCharacter.LFunction χ 1 - ∑ n ∈ Finset.Icc 1 q, χ n / (n : ℂ))
        (∑ n ∈ Finset.Icc 1 q, χ n / (n : ℂ))
    have htri := norm_sub_le (DirichletCharacter.LFunction χ 1)
      (∑ n ∈ Finset.Icc 1 m, χ n / (n : ℂ))
    linarith [hpart q le_rfl, hpart m hmq]
  · have h1 := norm_LFunction_one_sub_sum_le hq hχ m
    have h2 : 2 * (q : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hqm : (q : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q ≤ m + 1)
      linarith
    linarith

private lemma prime_inv_one_sub_inv_sqrt_le {p : ℕ} (hp : p.Prime) :
    (1 - 1 / Real.sqrt p)⁻¹ ≤
      (if p = 2 then 3 else if p = 3 then 2 else if p = 5 then 3 / 2 else 1) *
        Real.sqrt (Real.sqrt p) := by
  set s := Real.sqrt p
  set t := Real.sqrt s
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
  have hs_sq : s ^ 2 = (p : ℝ) := Real.sq_sqrt (by linarith)
  have ht_sq : t ^ 2 = s := Real.sq_sqrt hs_pos.le
  have ht4 : t ^ 4 = (p : ℝ) := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [ht_sq]
      _ = (p : ℝ) := hs_sq
  have h1s_pos : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one hs_pos]; nlinarith
  rw [← one_div, div_le_iff₀ h1s_pos]
  by_cases hp2 : p = 2
  · subst hp2; simp only [↓reduceIte]; norm_num at hs_sq ht4
    have hs_lb : (7 / 5 : ℝ) < s := by nlinarith [show ((7 / 5 : ℝ)) ^ 2 < 2 by norm_num]
    have ht_lb : (7 / 6 : ℝ) < t := by
      nlinarith [show ((7 / 6 : ℝ)) ^ 4 < 2 by norm_num, sq_nonneg t, sq_nonneg (7 / 6 : ℝ)]
    have h1 : 1 / s < 5 / 7 := (div_lt_div_iff₀ hs_pos (by norm_num)).mpr (by linarith)
    nlinarith
  · by_cases hp3 : p = 3
    · subst hp3; simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]; norm_num at hs_sq ht4
      have hs_lb : (5 / 3 : ℝ) < s := by nlinarith [show ((5 / 3 : ℝ)) ^ 2 < 3 by norm_num]
      have ht_lb : (5 / 4 : ℝ) < t := by
        nlinarith [show ((5 / 4 : ℝ)) ^ 4 < 3 by norm_num, sq_nonneg t, sq_nonneg (5 / 4 : ℝ)]
      have h1 : 1 / s < 3 / 5 := (div_lt_div_iff₀ hs_pos (by norm_num)).mpr (by linarith)
      nlinarith
    · by_cases hp5 : p = 5
      · subst hp5
        simp only [show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 3 by decide, ↓reduceIte]
        norm_num at hs_sq ht4
        have hs_lb : (2 : ℝ) < s := by nlinarith [show (2 : ℝ) ^ 2 < 5 by norm_num]
        have ht_lb : (4 / 3 : ℝ) < t := by
          nlinarith [show ((4 / 3 : ℝ)) ^ 4 < 5 by norm_num, sq_nonneg t, sq_nonneg (4 / 3 : ℝ)]
        have h1 : 1 / s < 1 / 2 := (div_lt_div_iff₀ hs_pos (by norm_num)).mpr (by linarith)
        nlinarith
      · simp only [hp2, hp3, hp5, ↓reduceIte, one_mul]
        have hp_ge7 : 7 ≤ p := by
          by_contra hlt; interval_cases p <;>
            first | exact Nat.not_prime_zero hp | exact Nat.not_prime_one hp |
              exact hp2 rfl | exact hp3 rfl | exact hp5 rfl | exact absurd hp (by decide)
        have ht4_ge : (7 : ℝ) ≤ t ^ 4 := ht4 ▸ Nat.cast_le.mpr hp_ge7
        have ht_lb : (13 / 8 : ℝ) ≤ t := by
          by_contra hlt; push Not at hlt
          have h1 : t ^ 4 < ((13 / 8 : ℝ)) ^ 4 := pow_lt_pow_left₀ hlt ht_pos.le (by decide)
          have h2 : ((13 / 8 : ℝ)) ^ 4 < 7 := by norm_num
          linarith
        have hprod : t * (1 - 1 / s) = (t ^ 2 - 1) / t := by rw [← ht_sq]; field_simp
        rw [hprod, le_div_iff₀ ht_pos]; nlinarith

private lemma sum_divisors_one_div_sqrt_le {q : ℕ} [NeZero q] (K : ℕ) :
    ∑ d ∈ (q ^ K).divisors, (1 : ℝ) / Real.sqrt d ≤ 9 * Real.sqrt (Real.sqrt q) := by
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt q) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
    exact Real.sqrt_one ▸ Real.sqrt_le_sqrt (Real.sqrt_one ▸ Real.sqrt_le_sqrt hq1)
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [pow_zero, Nat.divisors_one, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one,
      div_self one_ne_zero]; linarith
  · let f : ArithmeticFunction ℝ := ⟨fun n ↦ if n = 0 then 0 else 1 / Real.sqrt n, rfl⟩
    have hf_cm : f.IsCompletelyMultiplicative := by
      refine ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr ⟨by simp [f], ?_⟩
      intro m n hm hn
      simp only [f, ArithmeticFunction.coe_mk, mul_eq_zero, hm, hn, or_self, ↓reduceIte,
        Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), one_div_mul_one_div]
    have hsum_eq : ∑ d ∈ (q ^ K).divisors, (1 : ℝ) / Real.sqrt d =
        ∑ d ∈ (q ^ K).divisors, f d := Finset.sum_congr rfl fun d hd ↦ by
      have hd0 : d ≠ 0 := Nat.ne_of_gt
        (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (pow_pos (NeZero.pos q) K))
      simp [f, hd0]
    let c : ℕ → ℝ := fun p ↦ if p = 2 then 3 else if p = 3 then 2 else if p = 5 then 3 / 2 else 1
    have hprod_le : ∏ p ∈ q.primeFactors,
        ∑ e ∈ Finset.range (K * q.factorization p + 1), f p ^ e ≤
        ∏ p ∈ q.primeFactors, (c p * Real.sqrt (Real.sqrt p)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        pow_nonneg (by simp only [f, ArithmeticFunction.coe_mk]; split_ifs <;> positivity) _)
        fun p hp ↦ ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      rw [show f p = 1 / Real.sqrt p by simp [f, hp_prime.ne_zero]]
      have hs_gt1 : 1 < Real.sqrt p :=
        Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hp_prime.one_lt)
      have h1s_pos : 0 < 1 - 1 / Real.sqrt p := by
        rw [sub_pos, div_lt_one (by linarith)]; exact hs_gt1
      have hgeom : ∑ e ∈ Finset.range (K * q.factorization p + 1), (1 / Real.sqrt p) ^ e ≤
          (1 - 1 / Real.sqrt p)⁻¹ := by
        rw [← one_div, le_div_iff₀ h1s_pos, geom_sum_mul_neg]
        exact sub_le_self 1 (by positivity)
      exact hgeom.trans (prime_inv_one_sub_inv_sqrt_le hp_prime)
    have hc_le : ∏ p ∈ q.primeFactors, c p ≤ 9 := by
      have hsub : ∏ p ∈ q.primeFactors, c p = ∏ p ∈ q.primeFactors ∩ {2, 3, 5}, c p := by
        refine (Finset.prod_subset Finset.inter_subset_left fun p hp hnot ↦ ?_).symm
        have hp_not : p ∉ ({2, 3, 5} : Finset ℕ) := fun h ↦ hnot (Finset.mem_inter.mpr ⟨hp, h⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp_not
        simp [c, hp_not.1, hp_not.2.1, hp_not.2.2]
      rw [hsub]
      refine (Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
        (fun _ _ ↦ by dsimp only [c]; split_ifs <;> positivity)
        (fun _ _ _ ↦ by dsimp only [c]; split_ifs <;> norm_num)).trans ?_
      norm_num [c]
    have ht_le : ∏ p ∈ q.primeFactors, Real.sqrt (Real.sqrt p) ≤ Real.sqrt (Real.sqrt q) := by
      refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) ?_
      rw [← Finset.prod_pow]
      have h4 : ∀ x : ℝ, 0 ≤ x → Real.sqrt (Real.sqrt x) ^ 4 = x := fun x hx ↦ by
        calc Real.sqrt (Real.sqrt x) ^ 4 = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by ring
          _ = Real.sqrt x ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg x)]
          _ = x := Real.sq_sqrt hx
      have hlhs : ∏ p ∈ q.primeFactors, Real.sqrt (Real.sqrt p) ^ 4 =
          ∏ p ∈ q.primeFactors, (p : ℝ) :=
        Finset.prod_congr rfl fun p _ ↦ h4 (p : ℝ) (Nat.cast_nonneg p)
      rw [hlhs, h4 (q : ℝ) (Nat.cast_nonneg q)]
      have hdvd_le : (∏ p ∈ q.primeFactors, p) ≤ q :=
        Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
      simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr hdvd_le
    rw [hsum_eq, sum_divisors_pow_eq_prod_primeFactors hK.ne' hf_cm]
    refine hprod_le.trans ?_
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul hc_le ht_le (by positivity) (by positivity)

/-- **Quantitative harmonic-sum approximation for $\tilde{\chi}_q$**: for any non-principal
Dirichlet character $\chi \ne 1$ modulo $q > 1$, any $\pm 1$ prime-factor sign assignment $\eta$
on $p \mid q$, and any real $Q > 0$,
$$\left\|\sum_{n \le Q} \frac{\tilde{\chi}_q(n)}{n}
  - \left(\prod_{p \mid q} (1 - \tilde{\chi}_q(p) p^{-1})^{-1}\right) L(1, \chi)\right\|
  \le \frac{36 q}{\sqrt{Q}}.$$ -/
theorem norm_sum_modifiedCharacter_div_sub_euler_LFunction_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {η : ℕ → ℂ}
    (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) {Q : ℝ} (hQ : 0 < Q) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊Q⌋₊, modifiedCharacter χ η n / (n : ℂ)) -
        (∏ p ∈ q.primeFactors, (1 - modifiedCharacter χ η p * (p : ℂ) ^ (-(1 : ℂ)))⁻¹) *
          DirichletCharacter.LFunction χ 1‖ ≤
      36 * (q : ℝ) / Real.sqrt Q := by
  set M := ⌊Q⌋₊
  let R : ℕ → ℝ := fun m ↦
    ‖DirichletCharacter.LFunction χ 1 - ∑ u ∈ Finset.Icc 1 m, χ u / (u : ℂ)‖
  have hfib_err : ∀ d : ℕ, 1 ≤ d →
      R (M / d) / (d : ℝ) ≤
        (4 * Real.sqrt q * Real.sqrt (Real.sqrt q) / Real.sqrt Q) * (1 / Real.sqrt d) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hQ_lt : Q < (d : ℝ) * ((M / d + 1 : ℕ) : ℝ) := by
      have h1 : Q < ((M + 1 : ℕ) : ℝ) := by simpa [M] using Nat.lt_floor_add_one Q
      have h2 : M + 1 ≤ d * (M / d + 1) := by
        linarith [Nat.div_add_mod M d, Nat.mod_lt M hd]
      exact h1.trans_le (by exact_mod_cast h2)
    have hR1 : R (M / d) ≤ 2 * (q : ℝ) * (d : ℝ) / Q := by
      refine (norm_LFunction_one_sub_sum_le hq hχ (M / d)).trans ?_
      rw [div_le_div_iff₀ (by positivity) hQ]
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith
    have hR2 : R (M / d) ≤ 6 * Real.sqrt q := norm_LFunction_one_sub_sum_le_six_sqrt hq hχ (M / d)
    set B := 4 * Real.sqrt q * Real.sqrt (Real.sqrt q) * Real.sqrt d / Real.sqrt Q
    have hB_nn : 0 ≤ B := by positivity
    have hsq : R (M / d) ^ 2 ≤ B ^ 2 := by
      have hmul : R (M / d) ^ 2 ≤ (6 * Real.sqrt q) * (2 * (q : ℝ) * (d : ℝ) / Q) := by
        simpa [sq] using mul_le_mul hR2 hR1 (norm_nonneg _) (by positivity)
      have hmul' : (6 * Real.sqrt q) * (2 * (q : ℝ) * (d : ℝ) / Q) =
          12 * ((q : ℝ) * Real.sqrt q * (d : ℝ) / Q) := by ring
      have hB2 : B ^ 2 = 16 * ((q : ℝ) * Real.sqrt q * (d : ℝ) / Q) := by
        dsimp only [B]
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q),
          Real.sq_sqrt (Real.sqrt_nonneg q), Real.sq_sqrt hd_pos.le, Real.sq_sqrt hQ.le]
        ring
      have hnn : 0 ≤ (q : ℝ) * Real.sqrt q * (d : ℝ) / Q := by positivity
      linarith
    calc R (M / d) / (d : ℝ)
        ≤ B / (d : ℝ) := div_le_div_of_nonneg_right ((abs_le_of_sq_le_sq' hsq hB_nn).2) hd_pos.le
      _ = (4 * Real.sqrt q * Real.sqrt (Real.sqrt q) / Real.sqrt Q) * (1 / Real.sqrt d) := by
            dsimp only [B]
            conv_lhs => arg 2; rw [(Real.mul_self_sqrt hd_pos.le).symm]
            have hsd_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
            field_simp
  have hnorm_mod : ∀ K d : ℕ, d ∈ (q ^ K).divisors → ‖modifiedCharacter χ η d‖ ≤ 1 := by
    intro K d hd
    obtain ⟨hd_dvd, hqK⟩ := Nat.mem_divisors.mp hd
    have hd_ne : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hqK))
    rw [modifiedCharacter_def, ofPrimeSign_apply_of_ne_zero _ hd_ne, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpq : p ∣ q := hp_prime.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hp).trans hd_dvd)
    rw [norm_pow, ite_eq_left hpq]
    rcases hη p hp_prime hpq with h1 | h1 <;> simp [h1]
  have hK_bound : ∀ K : ℕ, max 1 M ≤ K →
      ‖(∑ n ∈ Finset.Icc 1 M, modifiedCharacter χ η n / (n : ℂ)) -
        (∑ d ∈ (q ^ K).divisors, modifiedCharacter χ η d / (d : ℂ)) *
          DirichletCharacter.LFunction χ 1‖ ≤
        36 * (q : ℝ) / Real.sqrt Q := fun K hK ↦ by
    rw [sum_modifiedCharacter_div_eq_sum_divisors_pow χ η ((le_max_right 1 M).trans hK),
      Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc
      ‖∑ d ∈ (q ^ K).divisors,
          ((modifiedCharacter χ η d / (d : ℂ)) * ∑ u ∈ Finset.Icc 1 (M / d), χ u / (u : ℂ) -
            (modifiedCharacter χ η d / (d : ℂ)) * DirichletCharacter.LFunction χ 1)‖
          ≤ ∑ d ∈ (q ^ K).divisors, R (M / d) / (d : ℝ) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
            rw [← mul_sub, norm_mul, norm_div, Complex.norm_natCast, norm_sub_rev]
            calc (‖modifiedCharacter χ η d‖ / (d : ℝ)) * R (M / d)
                ≤ (1 / (d : ℝ)) * R (M / d) :=
                  mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_right (hnorm_mod K d hd) (Nat.cast_nonneg d))
                    (norm_nonneg _)
              _ = R (M / d) / (d : ℝ) := one_div_mul_eq_div _ _
      _ ≤ (4 * Real.sqrt q * Real.sqrt (Real.sqrt q) / Real.sqrt Q) *
            ∑ d ∈ (q ^ K).divisors, (1 : ℝ) / Real.sqrt d := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun d hd ↦ hfib_err d
              (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (pow_pos (NeZero.pos q) K))
      _ ≤ (4 * Real.sqrt q * Real.sqrt (Real.sqrt q) / Real.sqrt Q) *
            (9 * Real.sqrt (Real.sqrt q)) :=
            mul_le_mul_of_nonneg_left (sum_divisors_one_div_sqrt_le K) (by positivity)
      _ = 36 * (q : ℝ) / Real.sqrt Q := by
            have hs1 := Real.mul_self_sqrt (Real.sqrt_nonneg q)
            have hs2 := Real.mul_self_sqrt (Nat.cast_nonneg q)
            calc (4 * Real.sqrt q * Real.sqrt (Real.sqrt q) / Real.sqrt Q) *
                  (9 * Real.sqrt (Real.sqrt q))
                = 36 * (Real.sqrt q * (Real.sqrt (Real.sqrt q) * Real.sqrt (Real.sqrt q))) /
                    Real.sqrt Q := by ring
              _ = 36 * (q : ℝ) / Real.sqrt Q := by rw [hs1, hs2]
  let h_arith : ArithmeticFunction ℂ := ⟨fun n ↦ modifiedCharacter χ η n / (n : ℂ), by simp⟩
  have hh_cm : h_arith.IsCompletelyMultiplicative :=
    ArithmeticFunction.IsCompletelyMultiplicative.iff_ne_zero.mpr
      ⟨by simp [h_arith, modifiedCharacter_def], fun {m n} _ _ ↦ by
        simp only [h_arith, ArithmeticFunction.coe_mk, modifiedCharacter_def,
          (isCompletelyMultiplicative_ofPrimeSign _).map_mul, Nat.cast_mul, div_mul_div_comm]⟩
  have htend_euler : Tendsto
      (fun K : ℕ ↦ ∑ d ∈ (q ^ K).divisors, modifiedCharacter χ η d / (d : ℂ)) atTop
      (nhds (∏ p ∈ q.primeFactors,
        (1 - modifiedCharacter χ η p * (p : ℂ) ^ (-(1 : ℂ)))⁻¹)) := by
    have hev : (fun K : ℕ ↦ ∑ d ∈ (q ^ K).divisors, modifiedCharacter χ η d / (d : ℂ)) =ᶠ[atTop]
        fun K : ℕ ↦ ∏ p ∈ q.primeFactors,
          ∑ e ∈ Finset.range (K * q.factorization p + 1),
            (modifiedCharacter χ η p * (p : ℂ) ^ (-(1 : ℂ))) ^ e := by
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK1
      simpa only [h_arith, ArithmeticFunction.coe_mk, div_eq_mul_inv, Complex.cpow_neg_one] using
        sum_divisors_pow_eq_prod_primeFactors (by omega : K ≠ 0) hh_cm
    rw [tendsto_congr' hev]
    refine tendsto_finsetProd q.primeFactors fun p hp ↦ ?_
    set z : ℂ := modifiedCharacter χ η p * (p : ℂ) ^ (-(1 : ℂ))
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpq : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
    have hfq : 1 ≤ q.factorization p := hp_prime.factorization_pos_of_dvd (NeZero.ne q) hpq
    have hz_norm : ‖z‖ < 1 := by
      have hm1 : ‖modifiedCharacter χ η p‖ = 1 := by
        rw [modifiedCharacter_prime_of_dvd χ η hp_prime hpq]
        rcases hη p hp_prime hpq with h | h <;> simp [h]
      dsimp only [z]
      rw [norm_mul, hm1, one_mul, Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)
    have h1z_ne : 1 - z ≠ 0 := fun h ↦ by
      have : z = 1 := by linear_combination -h
      rw [this, norm_one] at hz_norm; exact lt_irrefl _ hz_norm
    have hgeom_eq : ∀ N : ℕ, ∑ e ∈ Finset.range N, z ^ e = (1 - z ^ N) * (1 - z)⁻¹ := fun N ↦
      mul_right_cancel₀ h1z_ne (by
        rw [mul_assoc, inv_mul_cancel₀ h1z_ne, mul_one, geom_sum_mul_neg])
    simp_rw [hgeom_eq]
    have hpow0 : Tendsto (fun N : ℕ ↦ z ^ N) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| by
        simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz_norm
    have hidx : Tendsto (fun K : ℕ ↦ K * q.factorization p + 1) atTop atTop :=
      Filter.tendsto_atTop_mono (fun K ↦ by dsimp only [id]; nlinarith) Filter.tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub (hpow0.comp hidx)).mul tendsto_const_nhds
  refine le_of_tendsto (continuous_norm.tendsto _ |>.comp
      (tendsto_const_nhds.sub (htend_euler.mul tendsto_const_nhds))) ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 M)] with K hK using hK_bound K hK

/-- Explicit uniform error bound for **Lemma 2.2** on $Q \ge 2$ with constant $36 / \log 2$. -/
theorem norm_log_inv_sum_modifiedCharacter_div_sub_le {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {η : ℕ → ℂ}
    (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) {Q : ℝ} (hQ : 2 ≤ Q) :
    ‖(1 / (Real.log Q : ℂ)) *
        (∑ n ∈ Finset.Icc 1 ⌊Q⌋₊, modifiedCharacter χ η n / (n : ℂ)) -
      (1 / (Real.log Q : ℂ)) *
        (∏ p ∈ q.primeFactors, (1 - modifiedCharacter χ η p * (p : ℂ) ^ (-(1 : ℂ)))⁻¹) *
        DirichletCharacter.LFunction χ 1‖ ≤
      (36 / Real.log 2) * ((q : ℝ) * Q ^ (-(1 / 8 : ℝ))) := by
  have hQ_pos : 0 < Q := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ
  have hlog_pos : 0 < Real.log Q := hlog2_pos.trans_le hlog_ge
  rw [mul_assoc (1 / (Real.log Q : ℂ)), ← mul_sub, norm_mul, norm_div, norm_one,
    Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
  have h1 := norm_sum_modifiedCharacter_div_sub_euler_LFunction_le hq hχ hη hQ_pos
  rw [div_eq_mul_inv] at h1
  have hsqrt_rpow : (Real.sqrt Q)⁻¹ ≤ Q ^ (-(1 / 8 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hQ_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc
    (1 / Real.log Q) *
        ‖(∑ n ∈ Finset.Icc 1 ⌊Q⌋₊, modifiedCharacter χ η n / (n : ℂ)) -
          (∏ p ∈ q.primeFactors, (1 - modifiedCharacter χ η p * (p : ℂ) ^ (-(1 : ℂ)))⁻¹) *
            DirichletCharacter.LFunction χ 1‖
        ≤ (1 / Real.log 2) * (36 * (q : ℝ) * (Real.sqrt Q)⁻¹) :=
          mul_le_mul (one_div_le_one_div_of_le hlog2_pos hlog_ge) h1 (norm_nonneg _)
            (by positivity)
    _ ≤ (1 / Real.log 2) * (36 * (q : ℝ) * Q ^ (-(1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_rpow (by positivity)) (by positivity)
    _ = (36 / Real.log 2) * ((q : ℝ) * Q ^ (-(1 / 8 : ℝ))) := by ring

/-- **Lemma 2.2** (`main.tex` line 245, with the local Euler factor exponent repaired as in
`Errata.lean`): there exists an absolute constant $C > 0$ such that for every modulus $q > 1$,
every non-principal Dirichlet character $\chi_q \ne 1$ modulo $q$, every $\pm 1$ prime-factor sign
assignment $\eta$ on $p \mid q$, and every $Q \ge 2$,
$$\left\|\frac{1}{\log Q} \sum_{n \le Q} \frac{\tilde{\chi}_q(n)}{n}
  - \frac{1}{\log Q} \left(\prod_{p \mid q} (1 - \tilde{\chi}_q(p) p^{-1})^{-1}\right)
      L(1, \chi_q)\right\| \le C q Q^{-1/8}.$$ -/
theorem lemma_2_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q], 1 < q →
      ∀ {χ : DirichletCharacter ℂ q}, χ ≠ 1 →
      ∀ {η : ℕ → ℂ}, (∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) →
      ∀ {Q : ℝ}, 2 ≤ Q →
        ‖(1 / (Real.log Q : ℂ)) *
            (∑ n ∈ Finset.Icc 1 ⌊Q⌋₊, modifiedCharacter χ η n / (n : ℂ)) -
          (1 / (Real.log Q : ℂ)) *
            (∏ p ∈ q.primeFactors, (1 - modifiedCharacter χ η p * (p : ℂ) ^ (-(1 : ℂ)))⁻¹) *
            DirichletCharacter.LFunction χ 1‖ ≤
          C * ((q : ℝ) * Q ^ (-(1 / 8 : ℝ))) :=
  ⟨36 / Real.log 2, div_pos (by norm_num) (Real.log_pos (by norm_num)),
    fun {_} _ hq {_} hχ {_} hη {_} hQ ↦
      norm_log_inv_sum_modifiedCharacter_div_sub_le hq hχ hη hQ⟩

/-- `=O[atTop]` formulation of **Lemma 2.2** for any non-principal Dirichlet character
$\chi_q \ne 1$ modulo $q > 1$. -/
theorem lemma_2_2_isBigO {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {η : ℕ → ℂ}
    (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) :
    (fun Q : ℝ ↦
        (1 / (Real.log Q : ℂ)) *
          (∑ n ∈ Finset.Icc 1 ⌊Q⌋₊, modifiedCharacter χ η n / (n : ℂ)) -
        (1 / (Real.log Q : ℂ)) *
          (∏ p ∈ q.primeFactors, (1 - modifiedCharacter χ η p * (p : ℂ) ^ (-(1 : ℂ)))⁻¹) *
          DirichletCharacter.LFunction χ 1) =O[atTop]
      (fun Q : ℝ ↦ (q : ℝ) * Q ^ (-(1 / 8 : ℝ))) := by
  refine IsBigO.of_bound (36 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with Q hQ
  have hpos : 0 ≤ (q : ℝ) * Q ^ (-(1 / 8 : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg q) (Real.rpow_nonneg (by linarith) _)
  simpa only [Real.norm_of_nonneg hpos] using
    norm_log_inv_sum_modifiedCharacter_div_sub_le hq hχ hη hQ

/-- Qualitative consequence of **Lemma 2.2**: for any non-principal Dirichlet character
$\chi_q \ne 1$ modulo $q > 1$, $\frac{1}{\log Q} \sum_{n \le Q} \tilde{\chi}_q(n) / n \to 0$ as
$Q \to \infty$. -/
theorem tendsto_log_inv_sum_modifiedCharacter_div_zero {q : ℕ} [NeZero q] (hq : 1 < q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {η : ℕ → ℂ}
    (hη : ∀ p : ℕ, p.Prime → p ∣ q → η p = 1 ∨ η p = -1) :
    Tendsto (fun Q : ℝ ↦
        (1 / (Real.log Q : ℂ)) *
          ∑ n ∈ Finset.Icc 1 ⌊Q⌋₊, modifiedCharacter χ η n / (n : ℂ))
      atTop (nhds 0) := by
  let E : ℂ := (∏ p ∈ q.primeFactors, (1 - modifiedCharacter χ η p * (p : ℂ) ^ (-(1 : ℂ)))⁻¹) *
    DirichletCharacter.LFunction χ 1
  have hmain : Tendsto (fun Q : ℝ ↦ (1 / (Real.log Q : ℂ)) * E) atTop (nhds 0) := by
    have hlog0 : Tendsto (fun Q : ℝ ↦ (1 / Real.log Q : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hclog0 : Tendsto (fun Q : ℝ ↦ (1 / (Real.log Q : ℂ))) atTop (nhds 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp hlog0).congr fun _ ↦ by simp
    simpa using hclog0.mul (tendsto_const_nhds (x := E))
  have herr : Tendsto (fun Q : ℝ ↦
      (1 / (Real.log Q : ℂ)) * (∑ n ∈ Finset.Icc 1 ⌊Q⌋₊, modifiedCharacter χ η n / (n : ℂ)) -
        (1 / (Real.log Q : ℂ)) * E) atTop (nhds 0) := by
    let C' : ℝ := (36 / Real.log 2) * (q : ℝ)
    have hrpow0 : Tendsto (fun Q : ℝ ↦ C' * Q ^ (-(1 / 8 : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C')).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8))
    refine squeeze_zero_norm' ?_ hrpow0
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with Q hQ
    simpa [E, C', mul_assoc] using norm_log_inv_sum_modifiedCharacter_div_sub_le hq hχ hη hQ
  simpa using herr.add hmain

end Lemma22

end Papers.arxiv_2404_04981
