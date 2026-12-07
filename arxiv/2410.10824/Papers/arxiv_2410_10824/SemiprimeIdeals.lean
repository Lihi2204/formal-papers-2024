module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Danielle Kleyn, Kerry
   Porrill, "On structures of the ring of arithmetical functions: prime ideals and beyond",
   arXiv:2410.10824, https://arxiv.org/abs/2410.10824. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Danielle Kleyn, and Kerry
Porrill, "On structures of the ring of arithmetical functions: prime ideals and beyond",
arXiv:2410.10824 (2025-05-04 staged source), https://arxiv.org/abs/2410.10824. Original paper
copyright (c) 2025 Amartya Goswami, Danielle Kleyn, and Kerry Porrill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Papers.arxiv_2410_10824.PrimeIdeals

import Papers.arxiv_2410_10824.ClassicalFunctions

/-!
# Semiprime (Radical) Non-Prime Ideals $P_{m, k}$ in $\mathcal{A}$

This module formalizes the family of semiprime (radical) ideals $P_{m, k}$ from the end of
Section 3 (lines 578–618) of Goswami, Kleyn, and Porrill, *"Some structural aspects of the ring of
arithmetical functions: prime ideals and beyond"* (`arXiv:2410.10824v2`) on the complex Dirichlet
convolution ring $\mathcal{A} = \mathrm{ArithmeticFunction}\;\mathbb{C}$:

* **Semiprime (radical) ideals $P_{m, k}$**: for $m, k \in \mathbb{N}$, the ideal
  `gcdFactorIdeal m k` of functions vanishing at all $n \ge 1$ with $\omega(\gcd(m, n)) \le k$,
  its radicality (`IsRadical`) whenever $\mu(m) \ne 0$, and the ideal-power characterization
  $J^r \le P_{m, k} \iff J \le P_{m, k}$.
* **Failure of primality and boundary cases**: non-primality of $P_{m, k}$ whenever
  $\mu(m) \ne 0$ and $1 \le k < \omega(m)$, boundary specializations $P_{m, 0} = P_m$ and
  $P_{m, k} = \bot$ ($k \ge \omega(m)$, $m \ne 0$), and a joint intended-domain benchmark at
  $m = 30 = 2 \cdot 3 \cdot 5$.

## Main declarations

* `Papers.arxiv_2410_10824.gcdFactorIdeal`,
  `Papers.arxiv_2410_10824.gcdFactorIdeal_ne_top`,
  `Papers.arxiv_2410_10824.gcdFactorIdeal_antitone_right`,
  `Papers.arxiv_2410_10824.isRadical_gcdFactorIdeal`,
  `Papers.arxiv_2410_10824.isRadical_gcdFactorIdeal_of_moebius_ne_zero`,
  `Papers.arxiv_2410_10824.pow_le_gcdFactorIdeal_iff`: definition and radicality of $P_{m, k}$
  for squarefree $m$.
* `Papers.arxiv_2410_10824.not_isPrime_gcdFactorIdeal`,
  `Papers.arxiv_2410_10824.not_isPrime_gcdFactorIdeal_of_moebius_ne_zero`,
  `Papers.arxiv_2410_10824.gcdFactorIdeal_zero_right`,
  `Papers.arxiv_2410_10824.gcdFactorIdeal_eq_bot_of_le`,
  `Papers.arxiv_2410_10824.thirty_benchmark`: non-primality of $P_{m, k}$ for
  $1 \le k < \omega(m)$, boundary cases, and concrete benchmark at $m = 30$.

## Source correspondence

* Source file: `saar.tex` (`arXiv:2410.10824v2`, Section 3, lines 578–618):
  * Proposition 3.25 (lines 578–606): `gcdFactorIdeal`, `gcdFactorIdeal_ne_top`,
    `gcdFactorIdeal_antitone_right`, `isRadical_gcdFactorIdeal`,
    `isRadical_gcdFactorIdeal_of_moebius_ne_zero`, `pow_le_gcdFactorIdeal_iff`.
  * Corollary 3.26 (lines 608–614, non-primality corollary): `not_isPrime_gcdFactorIdeal`,
    `not_isPrime_gcdFactorIdeal_of_moebius_ne_zero`.
  * Remark 3.27 (lines 616–618, boundary cases remark): `gcdFactorIdeal_zero_right`,
    `gcdFactorIdeal_eq_bot_of_le`, `thirty_benchmark`.

## Formalization Notes

* **Formalization note on $n = 0$ and $m = 0$ guards**: `gcdFactorIdeal m k` guards $n \ne 0$ in
  its carrier (matching $\mathbb{N}^+ = \mathbb{N} \setminus \{0\}$ from Section 1), and
  `gcdFactorIdeal_eq_bot_of_le` records `m ≠ 0` explicitly since `m = 0` gives
  `gcdFactorIdeal 0 0 = coprimeVanishingIdeal 0 = maximalIdeal ≠ ⊥` while `ω 0 = 0`.
-/

public section

namespace Papers.arxiv_2410_10824

open ArithmeticFunction Finset Nat
open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega

private lemma cardDistinctFactors_mono_of_dvd {a b : ℕ} (hab : a ∣ b) (hb : b ≠ 0) :
    ω a ≤ ω b := by
  rw [cardDistinctFactors_eq_card_primeFactors, cardDistinctFactors_eq_card_primeFactors]
  exact Finset.card_le_card (Nat.primeFactors_mono hab hb)

private lemma prime_dvd_finset_prod_semi {ι : Type*} {s : Finset ι} {g : ι → ℕ} {p : ℕ}
    (hp : p.Prime) : p ∣ ∏ i ∈ s, g i ↔ ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

/-- For `m, k : ℕ`, the ideal $P_{m, k} = \{f \in \mathcal{A} \mid \forall n \ne 0,\;
\omega(\gcd(m, n)) \le k \implies f(n) = 0\}$ in `ArithmeticFunction ℂ`. -/
@[expose] def gcdFactorIdeal (m k : ℕ) : Ideal (ArithmeticFunction ℂ) where
  carrier := {f | ∀ n : ℕ, n ≠ 0 → ω (m.gcd n) ≤ k → f n = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hf hg n hn hk := by simp [hf n hn hk, hg n hn hk]
  smul_mem' h f hf n hn hk := by
    rw [smul_eq_mul, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    have huv_eq : u * v = n := (Nat.mem_divisorsAntidiagonal.mp huv).1
    have hv0 : v ≠ 0 := right_ne_zero_of_mul (huv_eq.symm ▸ hn)
    have hv_dvd : v ∣ n := ⟨u, by rw [mul_comm, huv_eq]⟩
    have hgcd_ne : m.gcd n ≠ 0 := Nat.gcd_ne_zero_right hn
    have hle : ω (m.gcd v) ≤ k :=
      (cardDistinctFactors_mono_of_dvd (Nat.gcd_dvd_gcd_of_dvd_right m hv_dvd) hgcd_ne).trans hk
    simp [hf v hv0 hle]

theorem gcdFactorIdeal_def (m k : ℕ) :
    (gcdFactorIdeal m k : Set (ArithmeticFunction ℂ)) =
      {f | ∀ n : ℕ, n ≠ 0 → ω (m.gcd n) ≤ k → f n = 0} := rfl

@[simp, grind =]
theorem mem_gcdFactorIdeal_iff {m k : ℕ} {f : ArithmeticFunction ℂ} :
    f ∈ gcdFactorIdeal m k ↔ ∀ n : ℕ, n ≠ 0 → ω (m.gcd n) ≤ k → f n = 0 := Iff.rfl

/-- For all `m, k : ℕ`, `gcdFactorIdeal m k` is a proper ideal of `ArithmeticFunction ℂ`. -/
theorem gcdFactorIdeal_ne_top (m k : ℕ) : gcdFactorIdeal m k ≠ ⊤ := by
  intro htop
  have h1 : (1 : ArithmeticFunction ℂ) ∈ gcdFactorIdeal m k := htop ▸ Submodule.mem_top
  have h0 : (1 : ArithmeticFunction ℂ) 1 = 0 := h1 1 one_ne_zero (by simp [Nat.gcd_one_right])
  rw [ArithmeticFunction.one_one] at h0
  exact one_ne_zero h0

/-- For fixed `m : ℕ`, `k ↦ gcdFactorIdeal m k` is antitone. -/
theorem gcdFactorIdeal_antitone_right (m : ℕ) : Antitone (gcdFactorIdeal m) :=
  fun _ _ hk _ hf n hn hω ↦ hf n hn (hω.trans hk)

private lemma squarefree_iff_moebius_complex_ne_zero {m : ℕ} :
    Squarefree m ↔ (μ : ArithmeticFunction ℂ) m ≠ 0 := by
  rw [intCoe_apply, Ne, Int.cast_eq_zero, ← Ne, moebius_ne_zero_iff_squarefree]

private lemma gcd_pow_right_of_squarefree {m : ℕ} (hm : Squarefree m) (n : ℕ) {s : ℕ}
    (hs : s ≠ 0) : m.gcd (n ^ s) = m.gcd n := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hd₁_ne : m.gcd (n ^ s) ≠ 0 := Nat.gcd_ne_zero_left hm0
  have hd₂_ne : m.gcd n ≠ 0 := Nat.gcd_ne_zero_left hm0
  have hd₁_sq : Squarefree (m.gcd (n ^ s)) := hm.squarefree_of_dvd (Nat.gcd_dvd_left m (n ^ s))
  refine Nat.dvd_antisymm ?_ (Nat.gcd_dvd_gcd_of_dvd_right m (dvd_pow_self n hs))
  rw [← Nat.factorization_le_iff_dvd hd₁_ne hd₂_ne]
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ m.gcd (n ^ s)
    · have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_left m (n ^ s))
      have hpn : p ∣ n := hp.dvd_of_dvd_pow (hpd.trans (Nat.gcd_dvd_right m (n ^ s)))
      have hpd₂ : p ∣ m.gcd n := Nat.dvd_gcd hpm hpn
      have h1_le : 1 ≤ (m.gcd n).factorization p := (hp.dvd_iff_one_le_factorization hd₂_ne).mp hpd₂
      have hle_1 : (m.gcd (n ^ s)).factorization p ≤ 1 := by
        by_contra! hgt
        have hsq_dvd : p * p ∣ m.gcd (n ^ s) := by
          rw [← sq]
          exact (Nat.pow_dvd_pow p (by omega : 2 ≤ (m.gcd (n ^ s)).factorization p)).trans
            (Nat.ordProj_dvd _ p)
        exact hp.not_isUnit (hd₁_sq p hsq_dvd)
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd hpd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma isRadical_gcdFactorIdeal_of_squarefree {m : ℕ} (hm : Squarefree m) (k : ℕ) :
    (gcdFactorIdeal m k).IsRadical := by
  classical
  intro f ⟨r, hfr⟩
  by_contra hf_not
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [_root_.pow_zero] at hfr
    exact gcdFactorIdeal_ne_top m k (Submodule.eq_top_iff'.mpr fun g ↦ by
      simpa using (gcdFactorIdeal m k).mul_mem_left g hfr)
  have hex : ∃ x : ℕ, x ≠ 0 ∧ ω (m.gcd x) ≤ k ∧ f x ≠ 0 := by
    rw [mem_gcdFactorIdeal_iff] at hf_not
    push Not at hf_not
    exact hf_not
  let n := Nat.find hex
  obtain ⟨hn0, hn_omega, hfn⟩ : n ≠ 0 ∧ ω (m.gcd n) ≤ k ∧ f n ≠ 0 := Nat.find_spec hex
  have hn_min : ∀ j < n, j ≠ 0 → ω (m.gcd j) ≤ k → f j = 0 := fun j hj hj0 hjω ↦ by
    by_contra hfj
    exact Nat.find_min hex hj ⟨hj0, hjω, hfj⟩
  have hind : ∀ t : ℕ, (f ^ (t + 1)) (n ^ (t + 1)) ≠ 0 ∧
      ∀ N < n ^ (t + 1), N ≠ 0 → ω (m.gcd N) ≤ k → (f ^ (t + 1)) N = 0 := by
    intro t
    induction t with
    | zero => simpa using ⟨hfn, hn_min⟩
    | succ t ih =>
      rcases ih with ⟨ih_ne, ih_min⟩
      have hpow_succ : f ^ (t + 2) = f ^ (t + 1) * f := _root_.pow_succ f (t + 1)
      have hnpow_succ : n ^ (t + 2) = n ^ (t + 1) * n := _root_.pow_succ n (t + 1)
      have hnt_ne : n ^ (t + 1) ≠ 0 := pow_ne_zero (t + 1) hn0
      have hnt_pos : 0 < n ^ (t + 1) := Nat.pos_of_ne_zero hnt_ne
      refine ⟨?_, ?_⟩
      · rw [hpow_succ, hnpow_succ, ArithmeticFunction.mul_apply,
          Finset.sum_eq_single (n ^ (t + 1), n)]
        · exact mul_ne_zero ih_ne hfn
        · rintro ⟨i, j⟩ hij hne
          have hij_eq : i * j = n ^ (t + 1) * n := (Nat.mem_divisorsAntidiagonal.mp hij).1
          have hi0 : i ≠ 0 := left_ne_zero_of_mul (hij_eq.symm ▸ mul_ne_zero hnt_ne hn0)
          have hj0 : j ≠ 0 := right_ne_zero_of_mul (hij_eq.symm ▸ mul_ne_zero hnt_ne hn0)
          have hgcd_eq : m.gcd (n ^ (t + 2)) = m.gcd n :=
            gcd_pow_right_of_squarefree hm n (by omega)
          have hgcd_n_ne : m.gcd (n ^ (t + 2)) ≠ 0 :=
            Nat.gcd_ne_zero_left hm.ne_zero
          have hi_omega : ω (m.gcd i) ≤ k := by
            have hdvd : i ∣ n ^ (t + 2) := ⟨j, by rw [hnpow_succ, ← hij_eq]⟩
            exact (cardDistinctFactors_mono_of_dvd
              (Nat.gcd_dvd_gcd_of_dvd_right m hdvd) hgcd_n_ne).trans (hgcd_eq.symm ▸ hn_omega)
          have hj_omega : ω (m.gcd j) ≤ k := by
            have hdvd : j ∣ n ^ (t + 2) := ⟨i, by rw [hnpow_succ, mul_comm j i, hij_eq]⟩
            exact (cardDistinctFactors_mono_of_dvd
              (Nat.gcd_dvd_gcd_of_dvd_right m hdvd) hgcd_n_ne).trans (hgcd_eq.symm ▸ hn_omega)
          rcases lt_trichotomy i (n ^ (t + 1)) with hilt | rfl | higt
          · simp [ih_min i hilt hi0 hi_omega]
          · exfalso
            exact hne (Prod.ext rfl (mul_left_cancel₀ hnt_ne hij_eq))
          · have hjlt : j < n := by
              by_contra! hnj
              have hmul_le : (n ^ (t + 1) + 1) * n ≤ i * j := Nat.mul_le_mul higt hnj
              have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
              rw [add_mul, one_mul, hij_eq] at hmul_le
              omega
            simp [hn_min j hjlt hj0 hj_omega]
        · exact fun hnot ↦
            (hnot (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hnt_ne hn0⟩)).elim
      · intro N hN_lt hN0 hN_omega
        rw [hpow_succ, ArithmeticFunction.mul_apply]
        refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
        have hij_eq : i * j = N := (Nat.mem_divisorsAntidiagonal.mp hij).1
        have hi0 : i ≠ 0 := left_ne_zero_of_mul (hij_eq.symm ▸ hN0)
        have hj0 : j ≠ 0 := right_ne_zero_of_mul (hij_eq.symm ▸ hN0)
        have hgcd_N_ne : m.gcd N ≠ 0 := Nat.gcd_ne_zero_right hN0
        have hi_omega : ω (m.gcd i) ≤ k :=
          (cardDistinctFactors_mono_of_dvd
            (Nat.gcd_dvd_gcd_of_dvd_right m ⟨j, hij_eq.symm⟩) hgcd_N_ne).trans hN_omega
        have hj_omega : ω (m.gcd j) ≤ k :=
          (cardDistinctFactors_mono_of_dvd
            (Nat.gcd_dvd_gcd_of_dvd_right m ⟨i, by rw [mul_comm, hij_eq]⟩)
            hgcd_N_ne).trans hN_omega
        by_cases hilt : i < n ^ (t + 1)
        · simp [ih_min i hilt hi0 hi_omega]
        · have hjlt : j < n := by
            by_contra! hnj
            have hmul_le : n ^ (t + 1) * n ≤ i * j :=
              Nat.mul_le_mul (Nat.not_lt.mp hilt) hnj
            exact not_le_of_gt (hij_eq.symm ▸ hnpow_succ ▸ hN_lt) hmul_le
          simp [hn_min j hjlt hj0 hj_omega]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  have hnr_ne : n ^ (t + 1) ≠ 0 := pow_ne_zero (t + 1) hn0
  have hnr_omega : ω (m.gcd (n ^ (t + 1))) ≤ k := by
    rw [gcd_pow_right_of_squarefree hm n (Nat.succ_ne_zero t)]
    exact hn_omega
  exact (hind t).1 (hfr (n ^ (t + 1)) hnr_ne hnr_omega)

/-- Whenever `(μ : ArithmeticFunction ℂ) m ≠ 0`, `gcdFactorIdeal m k` is a radical (semiprime)
ideal of `ArithmeticFunction ℂ`. -/
theorem isRadical_gcdFactorIdeal {m k : ℕ}
    (hm : (ArithmeticFunction.moebius : ArithmeticFunction ℂ) m ≠ 0) :
    (gcdFactorIdeal m k).IsRadical :=
  isRadical_gcdFactorIdeal_of_squarefree (squarefree_iff_moebius_complex_ne_zero.mpr hm) k

/-- Sister formulation under integer-valued `μ m ≠ 0`: `gcdFactorIdeal m k` is a radical ideal. -/
theorem isRadical_gcdFactorIdeal_of_moebius_ne_zero {m k : ℕ} (hm : μ m ≠ 0) :
    (gcdFactorIdeal m k).IsRadical :=
  isRadical_gcdFactorIdeal_of_squarefree (moebius_ne_zero_iff_squarefree.mp hm) k

/-- Ideal-power semiprimality characterization: when `(μ : ArithmeticFunction ℂ) m ≠ 0` and
`r ≠ 0`, `J ^ r ≤ gcdFactorIdeal m k ↔ J ≤ gcdFactorIdeal m k` for every ideal `J`. -/
theorem pow_le_gcdFactorIdeal_iff {m k r : ℕ}
    (hm : (ArithmeticFunction.moebius : ArithmeticFunction ℂ) m ≠ 0) (hr : r ≠ 0)
    {J : Ideal (ArithmeticFunction ℂ)} :
    J ^ r ≤ gcdFactorIdeal m k ↔ J ≤ gcdFactorIdeal m k := by
  refine ⟨fun h x hx ↦ isRadical_gcdFactorIdeal hm ⟨r, h (Ideal.pow_mem_pow hx r)⟩,
    fun h ↦ (Ideal.pow_le_self hr).trans h⟩

private lemma primeFactors_prod_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS p hp).ne_zero
  ext q
  rw [Nat.mem_primeFactors]
  refine ⟨fun ⟨hq, hdvd, _⟩ ↦ ?_, fun hqS ↦ ⟨hS q hqS, Finset.dvd_prod_of_mem _ hqS, hne⟩⟩
  obtain ⟨p, hpS, hqp⟩ := (prime_dvd_finset_prod_semi hq).mp hdvd
  exact (Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hqp ▸ hpS

private lemma not_isPrime_gcdFactorIdeal_of_squarefree {m k : ℕ} (hm : Squarefree m)
    (hk1 : 1 ≤ k) (hkm : k < ω m) : ¬ (gcdFactorIdeal m k).IsPrime := by
  intro hP
  have hm0 : m ≠ 0 := hm.ne_zero
  rw [cardDistinctFactors_eq_card_primeFactors] at hkm
  obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hkm.le
  have hA_ssub : A ⊂ m.primeFactors :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, fun heq ↦ by rw [heq] at hA_card; omega⟩
  obtain ⟨q, hq_mem, hq_notA⟩ := Finset.exists_of_ssubset hA_ssub
  have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
  have hA_primes : ∀ p ∈ A, p.Prime := fun p hp ↦ (Nat.mem_primeFactors.mp (hA_sub hp)).1
  let α := ∏ p ∈ A, p
  let β := q
  have hα0 : α ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hA_primes p hp).ne_zero
  have hβ0 : β ≠ 0 := hq_prime.ne_zero
  have hα_dvd_m : α ∣ m :=
    (Finset.prod_dvd_prod_of_subset A m.primeFactors id hA_sub).trans (Nat.prod_primeFactors_dvd m)
  have hβ_dvd_m : β ∣ m := (Nat.mem_primeFactors.mp hq_mem).2.1
  have hins_sub : insert q A ⊆ m.primeFactors := Finset.insert_subset hq_mem hA_sub
  have hins_primes : ∀ p ∈ insert q A, p.Prime :=
    fun p hp ↦ (Nat.mem_primeFactors.mp (hins_sub hp)).1
  have hprod_ins : ∏ p ∈ insert q A, p = α * β := by
    rw [Finset.prod_insert hq_notA, mul_comm]
  have hαβ_dvd_m : α * β ∣ m := by
    rw [← hprod_ins]
    exact (Finset.prod_dvd_prod_of_subset _ _ id hins_sub).trans (Nat.prod_primeFactors_dvd m)
  have hω_α : ω (m.gcd α) = k := by
    rw [Nat.gcd_eq_right hα_dvd_m, cardDistinctFactors_eq_card_primeFactors,
      primeFactors_prod_of_primes hA_primes, hA_card]
  have hω_β : ω (m.gcd β) = 1 := by
    rw [Nat.gcd_eq_right hβ_dvd_m, cardDistinctFactors_apply_prime hq_prime]
  have hω_αβ : ω (m.gcd (α * β)) = k + 1 := by
    rw [Nat.gcd_eq_right hαβ_dvd_m, ← hprod_ins, cardDistinctFactors_eq_card_primeFactors,
      primeFactors_prod_of_primes hins_primes, Finset.card_insert_of_notMem hq_notA, hA_card]
  let a : ArithmeticFunction ℂ := single α 1
  let b : ArithmeticFunction ℂ := single β 1
  have hab_mem : a * b ∈ gcdFactorIdeal m k := by
    rw [single_mul_single, mem_gcdFactorIdeal_iff]
    intro n _ hn_ω
    have hn_ne : n ≠ α * β := fun heq ↦ by rw [heq, hω_αβ] at hn_ω; omega
    exact single_apply_of_ne hn_ne 1
  have ha_not : a ∉ gcdFactorIdeal m k := by
    rw [mem_gcdFactorIdeal_iff]
    intro ha
    have h0 := ha α hα0 (hω_α.le)
    rw [single_apply_self hα0] at h0
    exact one_ne_zero h0
  have hb_not : b ∉ gcdFactorIdeal m k := by
    rw [mem_gcdFactorIdeal_iff]
    intro hb
    have h0 := hb β hβ0 (hω_β ▸ hk1)
    rw [single_apply_self hβ0] at h0
    exact one_ne_zero h0
  exact (hP.mem_or_mem hab_mem).elim ha_not hb_not

/-- When `(μ : ArithmeticFunction ℂ) m ≠ 0` and `1 ≤ k < ω m`, the radical ideal
`gcdFactorIdeal m k` is not prime. -/
theorem not_isPrime_gcdFactorIdeal {m k : ℕ}
    (hm : (ArithmeticFunction.moebius : ArithmeticFunction ℂ) m ≠ 0)
    (hk1 : 1 ≤ k) (hkm : k < ω m) :
    ¬ (gcdFactorIdeal m k).IsPrime :=
  not_isPrime_gcdFactorIdeal_of_squarefree
    (squarefree_iff_moebius_complex_ne_zero.mpr hm) hk1 hkm

/-- Sister formulation under integer-valued `μ m ≠ 0`: for `1 ≤ k < ω m`, `gcdFactorIdeal m k` is
not prime. -/
theorem not_isPrime_gcdFactorIdeal_of_moebius_ne_zero {m k : ℕ} (hm : μ m ≠ 0)
    (hk1 : 1 ≤ k) (hkm : k < ω m) :
    ¬ (gcdFactorIdeal m k).IsPrime :=
  not_isPrime_gcdFactorIdeal_of_squarefree (moebius_ne_zero_iff_squarefree.mp hm) hk1 hkm

/-- At `k = 0`, `gcdFactorIdeal m 0` coincides with the prime ideal `coprimeVanishingIdeal m`. -/
@[simp]
theorem gcdFactorIdeal_zero_right (m : ℕ) :
    gcdFactorIdeal m 0 = coprimeVanishingIdeal m := by
  ext f
  rw [mem_gcdFactorIdeal_iff, mem_coprimeVanishingIdeal_iff_ne_zero]
  refine forall_congr' fun n ↦ forall_congr' fun hn0 ↦ imp_congr_left ?_
  have hgcd_pos : 0 < m.gcd n := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hn0)
  rw [Nat.le_zero, cardDistinctFactors_eq_zero]
  omega

/-- For `m ≠ 0` and `ω m ≤ k`, `gcdFactorIdeal m k` collapses to the zero ideal `⊥`. -/
theorem gcdFactorIdeal_eq_bot_of_le {m k : ℕ} (hm : m ≠ 0) (hk : ω m ≤ k) :
    gcdFactorIdeal m k = ⊥ := by
  ext f
  rw [mem_gcdFactorIdeal_iff, Submodule.mem_bot, ArithmeticFunction.ext_iff]
  refine ⟨fun h n ↦ ?_, fun h n _ _ ↦ h n⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact f.map_zero
  · exact h n hn0 ((cardDistinctFactors_mono_of_dvd (Nat.gcd_dvd_left m n) hm).trans hk)

/-! ### Concrete joint intended-domain benchmark at $m = 30 = 2 \cdot 3 \cdot 5$ -/

private lemma primeFactors_thirty : (30 : ℕ).primeFactors = {2, 3, 5} := by
  have hprod : ∏ p ∈ ({2, 3, 5} : Finset ℕ), p = 30 := by decide
  rw [← hprod]
  refine primeFactors_prod_of_primes fun p hp ↦ ?_
  rcases Finset.mem_insert.mp hp with rfl | hp35
  · exact Nat.prime_two
  rcases Finset.mem_insert.mp hp35 with rfl | hp5
  · exact Nat.prime_three
  · rw [Finset.mem_singleton.mp hp5]
    decide

private lemma primeFactors_six : (6 : ℕ).primeFactors = {2, 3} := by
  have hprod : ∏ p ∈ ({2, 3} : Finset ℕ), p = 6 := by decide
  rw [← hprod]
  refine primeFactors_prod_of_primes fun p hp ↦ ?_
  rcases Finset.mem_insert.mp hp with rfl | hp3
  · exact Nat.prime_two
  · rw [Finset.mem_singleton.mp hp3]
    exact Nat.prime_three

private lemma cardDistinctFactors_thirty : ω 30 = 3 := by
  rw [cardDistinctFactors_eq_card_primeFactors, primeFactors_thirty]
  decide

private lemma cardDistinctFactors_six : ω 6 = 2 := by
  rw [cardDistinctFactors_eq_card_primeFactors, primeFactors_six]
  decide

/-- Concrete intended-domain benchmark at $m = 30 = 2 \cdot 3 \cdot 5$ and $Q = \{7, 11\}$ in
`ArithmeticFunction ℂ`, simultaneously witnessing:
1. $\mu(30) = -1 \ne 0$ and $\omega(30) = 3$;
2. the strict prime-ideal chain $P_2 < P_{30} < J_{\{7, 11\}} < J_{\{7\}}$;
3. the boundary identifications $P_{30, 3} = \bot$ and $P_{30, 0} = P_{30}$; and
4. proper radical non-primality of $P_{30, 1}$ and $P_{30, 2}$ together with the strict filtration
   $\bot < P_{30, 2} < P_{30, 1} < P_{30}$. -/
theorem thirty_benchmark :
    (ArithmeticFunction.moebius : ArithmeticFunction ℂ) 30 = -1 ∧
      ω 30 = 3 ∧
      coprimeVanishingIdeal 2 < coprimeVanishingIdeal 30 ∧
      coprimeVanishingIdeal 30 <
        primeClosureIdeal {7, 11}
          (fun _ hr ↦ hr.elim (fun h ↦ h ▸ by decide)
            (fun h ↦ Set.mem_singleton_iff.mp h ▸ by decide)) ∧
      primeClosureIdeal {7, 11}
          (fun _ hr ↦ hr.elim (fun h ↦ h ▸ by decide)
            (fun h ↦ Set.mem_singleton_iff.mp h ▸ by decide)) <
        primeClosureIdeal {7} (fun _ hr ↦ Set.mem_singleton_iff.mp hr ▸ by decide) ∧
      gcdFactorIdeal 30 3 = ⊥ ∧
      gcdFactorIdeal 30 0 = coprimeVanishingIdeal 30 ∧
      (gcdFactorIdeal 30 1).IsRadical ∧
      gcdFactorIdeal 30 1 ≠ ⊤ ∧
      ¬ (gcdFactorIdeal 30 1).IsPrime ∧
      (gcdFactorIdeal 30 2).IsRadical ∧
      gcdFactorIdeal 30 2 ≠ ⊤ ∧
      ¬ (gcdFactorIdeal 30 2).IsPrime ∧
      ⊥ < gcdFactorIdeal 30 2 ∧
      gcdFactorIdeal 30 2 < gcdFactorIdeal 30 1 ∧
      gcdFactorIdeal 30 1 < coprimeVanishingIdeal 30 := by
  have hQ711 : ∀ r ∈ ({7, 11} : Set ℕ), r.Prime :=
    fun _ hr ↦ hr.elim (fun h ↦ h ▸ by decide)
      (fun h ↦ Set.mem_singleton_iff.mp h ▸ by decide)
  have hQ7 : ∀ r ∈ ({7} : Set ℕ), r.Prime :=
    fun _ hr ↦ Set.mem_singleton_iff.mp hr ▸ by decide
  have hsq15 : Squarefree (15 : ℕ) := by
    rw [show (15 : ℕ) = 3 * 5 by rfl, Nat.squarefree_mul_iff]
    exact ⟨by decide, Nat.prime_three.squarefree, (by decide : (5 : ℕ).Prime).squarefree⟩
  have hsq30 : Squarefree (30 : ℕ) := by
    rw [show (30 : ℕ) = 2 * 15 by rfl, Nat.squarefree_mul_iff]
    exact ⟨by decide, Nat.prime_two.squarefree, hsq15⟩
  have hμ30 : (ArithmeticFunction.moebius : ArithmeticFunction ℂ) 30 = -1 := by
    rw [moebius_complex_apply_of_squarefree hsq30, cardDistinctFactors_thirty]
    norm_num
  have hμ30_ne : (ArithmeticFunction.moebius : ArithmeticFunction ℂ) 30 ≠ 0 := by
    rw [hμ30]
    norm_num
  have hp2_30 : coprimeVanishingIdeal 2 < coprimeVanishingIdeal 30 := by
    refine lt_of_le_of_ne (coprimeVanishingIdeal_le_of_dvd (by decide : 2 ∣ 30)) fun heq ↦ ?_
    have h3 : single 3 (1 : ℂ) ∈ coprimeVanishingIdeal 30 :=
      (single_mem_coprimeVanishingIdeal_iff_of_prime Nat.prime_three).mpr (by decide)
    rw [← heq, single_mem_coprimeVanishingIdeal_iff_of_prime Nat.prime_three] at h3
    exact absurd h3 (by decide)
  have hp30_J711 : coprimeVanishingIdeal 30 < primeClosureIdeal {7, 11} hQ711 := by
    have hndvd : ∀ r ∈ ({7, 11} : Set ℕ), ¬ r ∣ 30 := by
      rintro r (rfl | hr11)
      · decide
      · rw [Set.mem_singleton_iff.mp hr11]; decide
    refine lt_of_le_of_ne (coprimeVanishingIdeal_le_primeClosureIdeal hQ711 hndvd)
      fun heq ↦ ?_
    have hp13 : (13 : ℕ).Prime := by decide
    have h13_J : single 13 (1 : ℂ) ∈ primeClosureIdeal {7, 11} hQ711 := by
      rw [mem_primeClosureIdeal_iff]
      intro n hn
      have hn13 : n ≠ 13 := by
        rintro rfl
        have hmem :=
          ((mem_primeProdSet_iff_primeFactors hQ711).mp hn).2 13 hp13 dvd_rfl
        rcases hmem with h7 | h11
        · omega
        · have := Set.mem_singleton_iff.mp h11; omega
      exact single_apply_of_ne hn13 1
    rw [← heq, single_mem_coprimeVanishingIdeal_iff_of_prime hp13] at h13_J
    exact absurd h13_J (by decide)
  have hJ711_J7 : primeClosureIdeal {7, 11} hQ711 < primeClosureIdeal {7} hQ7 := by
    have hle : primeClosureIdeal {7, 11} hQ711 ≤ primeClosureIdeal {7} hQ7 :=
      primeClosureIdeal_antitone hQ7 hQ711 (Set.singleton_subset_iff.mpr (Or.inl rfl))
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hp11 : (11 : ℕ).Prime := by decide
    have h11_J7 : single 11 (1 : ℂ) ∈ primeClosureIdeal {7} hQ7 := by
      rw [mem_primeClosureIdeal_iff]
      intro n hn
      have hn11 : n ≠ 11 := by
        rintro rfl
        have hmem := ((mem_primeProdSet_iff_primeFactors hQ7).mp hn).2 11 hp11 dvd_rfl
        have := Set.mem_singleton_iff.mp hmem
        omega
      exact single_apply_of_ne hn11 1
    rw [← heq, mem_primeClosureIdeal_iff] at h11_J7
    have h11_prod : 11 ∈ primeProdSet ({7, 11} : Set ℕ) :=
      Submonoid.subset_closure (Or.inr (Set.mem_singleton 11))
    have h0 := h11_J7 11 h11_prod
    rw [single_apply_self (by decide : (11 : ℕ) ≠ 0)] at h0
    exact one_ne_zero h0
  have hbot_P30_2 : ⊥ < gcdFactorIdeal 30 2 := by
    rw [bot_lt_iff_ne_bot]
    intro hbot
    have h30_mem : single 30 (1 : ℂ) ∈ gcdFactorIdeal 30 2 := by
      rw [mem_gcdFactorIdeal_iff]
      intro n _ hn_ω
      have hn30 : n ≠ 30 := by
        rintro rfl
        rw [Nat.gcd_self, cardDistinctFactors_thirty] at hn_ω
        omega
      exact single_apply_of_ne hn30 1
    rw [hbot, Submodule.mem_bot] at h30_mem
    have h0 := DFunLike.congr_fun h30_mem 30
    rw [single_apply_self (by decide : (30 : ℕ) ≠ 0), zero_apply] at h0
    exact one_ne_zero h0
  have hP30_2_lt_1 : gcdFactorIdeal 30 2 < gcdFactorIdeal 30 1 := by
    refine lt_of_le_of_ne (gcdFactorIdeal_antitone_right 30 (by decide : 1 ≤ 2)) fun heq ↦ ?_
    have h6_mem : single 6 (1 : ℂ) ∈ gcdFactorIdeal 30 1 := by
      rw [mem_gcdFactorIdeal_iff]
      intro n _ hn_ω
      have hn6 : n ≠ 6 := by
        rintro rfl
        rw [show (30 : ℕ).gcd 6 = 6 by decide, cardDistinctFactors_six] at hn_ω
        omega
      exact single_apply_of_ne hn6 1
    rw [← heq, mem_gcdFactorIdeal_iff] at h6_mem
    have h0 := h6_mem 6 (by decide) (by
      rw [show (30 : ℕ).gcd 6 = 6 by decide, cardDistinctFactors_six])
    rw [single_apply_self (by decide : (6 : ℕ) ≠ 0)] at h0
    exact one_ne_zero h0
  have hP30_1_lt_0 : gcdFactorIdeal 30 1 < coprimeVanishingIdeal 30 := by
    rw [← gcdFactorIdeal_zero_right 30]
    refine lt_of_le_of_ne (gcdFactorIdeal_antitone_right 30 (by decide : 0 ≤ 1)) fun heq ↦ ?_
    have h2_mem : single 2 (1 : ℂ) ∈ gcdFactorIdeal 30 0 := by
      rw [gcdFactorIdeal_zero_right, single_mem_coprimeVanishingIdeal_iff_of_prime Nat.prime_two]
      decide
    rw [← heq, mem_gcdFactorIdeal_iff] at h2_mem
    have h0 := h2_mem 2 (by decide) (by
      rw [show (30 : ℕ).gcd 2 = 2 by decide, cardDistinctFactors_apply_prime Nat.prime_two])
    rw [single_apply_self (by decide : (2 : ℕ) ≠ 0)] at h0
    exact one_ne_zero h0
  exact ⟨hμ30, cardDistinctFactors_thirty, hp2_30, hp30_J711, hJ711_J7,
    gcdFactorIdeal_eq_bot_of_le (by decide) (by rw [cardDistinctFactors_thirty]),
    gcdFactorIdeal_zero_right 30,
    isRadical_gcdFactorIdeal hμ30_ne, gcdFactorIdeal_ne_top 30 1,
    not_isPrime_gcdFactorIdeal hμ30_ne le_rfl (by rw [cardDistinctFactors_thirty]; decide),
    isRadical_gcdFactorIdeal hμ30_ne, gcdFactorIdeal_ne_top 30 2,
    not_isPrime_gcdFactorIdeal hμ30_ne (by decide) (by rw [cardDistinctFactors_thirty]; decide),
    hbot_P30_2, hP30_2_lt_1, hP30_1_lt_0⟩

end Papers.arxiv_2410_10824
