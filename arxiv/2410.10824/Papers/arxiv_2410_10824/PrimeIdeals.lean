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

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Papers.arxiv_2410_10824.CoprimeIdeals

import Mathlib.Algebra.BigOperators.Fin

/-!
# Prime-Closure Ideals $J_Q$, Inclusion Chains, and Height-One Principal Primes in $\mathcal{A}$

This module formalizes the prime-closure ideals $J_Q$, inclusion chains, radical prime-divisor
equality criteria, and minimal nonzero prime results for
$\mathcal{A} = \mathrm{ArithmeticFunction}\;\mathbb{C}$ from Section 3 (lines 271–295, 307–314,
323–325, 364–398, 501–514, 524–532) of Goswami, Kleyn, and Porrill, *"Some structural aspects of
the ring of arithmetical functions: prime ideals and beyond"* (`arXiv:2410.10824v2`):

* **Multiplicatively closed prime-product ideals $J_Q$**: for any set $Q$ of rational primes, the
  multiplicative submonoid closure $\Pi_Q$ (`primeProdSet Q`), its prime-factor characterization,
  the prime ideal `primeClosureIdeal Q hQ` of functions vanishing on $\Pi_Q$, and the boundary
  identifications $J_{\emptyset} = \mathfrak{m}$ and $J_{\mathcal{P}} = \{0\}$. When the
  complement of $Q$ in the set of primes is infinite, $J_Q$ is not finitely generated; when the
  complement is finite, $J_Q = P_m$ for the product $m$ of the complementary primes.
* **Inclusion chains and equality criteria**: inclusion chains $P_p \le P_m \le J_Q \le J_{\{q\}}$
  and the radical prime-divisor criterion $P_{m_1} = P_{m_2} \iff (\forall p\text{ prime},\;
  p \mid m_1 \iff p \mid m_2)$.
* **Principal prime ideals and minimal nonzero primes**: characterization of minimal primes of the
  integral domain $\mathcal{A}$ as `{⊥}` together with the height-one descent theorem showing that
  every prime ideal strictly contained in a principal prime ideal equals `⊥`, so every nonzero
  principal prime ideal is minimal among nonzero prime ideals.

## Main declarations

* `Papers.arxiv_2410_10824.primeProdSet`,
  `Papers.arxiv_2410_10824.mem_primeProdSet_iff_exists_fin_prod_pow`,
  `Papers.arxiv_2410_10824.mem_primeProdSet_iff_primeFactors`,
  `Papers.arxiv_2410_10824.primeClosureIdeal`,
  `Papers.arxiv_2410_10824.primeClosureIdeal_empty`,
  `Papers.arxiv_2410_10824.primeClosureIdeal_setOf_prime`,
  `Papers.arxiv_2410_10824.isPrime_primeClosureIdeal`,
  `Papers.arxiv_2410_10824.not_fg_primeClosureIdeal_of_infinite_compl`,
  `Papers.arxiv_2410_10824.primeClosureIdeal_eq_coprimeVanishingIdeal_prod`,
  `Papers.arxiv_2410_10824.exists_eq_coprimeVanishingIdeal_of_finite_compl`: prime-product sets
  $\Pi_Q$, boundary cases $J_{\emptyset} = \mathfrak{m}$ and $J_{\mathcal{P}} = \bot$, primality
  of $J_Q$, non-finite generation for infinite prime complement, and finite-complement reduction
  $J_Q = P_m$.
* `Papers.arxiv_2410_10824.coprimeVanishingIdeal_le_of_dvd`,
  `Papers.arxiv_2410_10824.coprimeVanishingIdeal_le_primeClosureIdeal`,
  `Papers.arxiv_2410_10824.primeClosureIdeal_le_singleton`,
  `Papers.arxiv_2410_10824.coprimeVanishingIdeal_le_chain`,
  `Papers.arxiv_2410_10824.coprimeVanishingIdeal_eq_iff`,
  `Papers.arxiv_2410_10824.coprimeVanishingIdeal_eq_iff_primeFactors`: prime-ideal inclusion
  chains and prime-divisor equality characterization.
* `Papers.arxiv_2410_10824.minimalPrimes_complex_eq_singleton_bot`,
  `Papers.arxiv_2410_10824.coprimeVanishingIdeal_two_notMem_minimalPrimes`,
  `Papers.arxiv_2410_10824.not_forall_mem_minimalPrimes_of_isPrincipal_isPrime`,
  `Papers.arxiv_2410_10824.eq_bot_of_isPrime_lt_of_isPrincipal`,
  `Papers.arxiv_2410_10824.minimal_isPrime_ne_bot_of_isPrincipal`,
  `Papers.arxiv_2410_10824.eq_bot_or_minimal_isPrime_ne_bot_of_isPrincipal`: minimal primes vs.
  minimal nonzero prime ideals for principal prime ideals in `ArithmeticFunction ℂ`.

## Source correspondence

* Source file: `saar.tex` (`arXiv:2410.10824v2`, Section 3):
  * Proposition 3.2 (lines 271–295, principal prime ideals and minimal nonzero primes):
    `minimalPrimes_complex_eq_singleton_bot`, `mem_minimalPrimes_complex_iff`,
    `coprimeVanishingIdeal_two_notMem_minimalPrimes`,
    `not_forall_mem_minimalPrimes_of_isPrincipal_isPrime`,
    `eq_bot_of_isPrime_lt_of_isPrincipal`, `minimal_isPrime_ne_bot_of_isPrincipal`,
    `eq_bot_or_minimal_isPrime_ne_bot_of_isPrincipal`.
  * Definition 3.5, Remark 3.6, Corollary 3.8, Proposition 3.12 (lines 307–314, 323–330, 382–398):
    `primeProdSet`, `mem_primeProdSet_iff_exists_fin_prod_pow`,
    `mem_primeProdSet_iff_primeFactors`, `dvd_mem_primeProdSet`, `mul_mem_primeProdSet`,
    `primeClosureIdeal`, `primeClosureIdeal_empty`, `primeClosureIdeal_setOf_prime`,
    `isPrime_primeClosureIdeal`.
  * Corollary 3.10 (lines 364–371):
    `primeClosureIdeal_eq_coprimeVanishingIdeal_prod`,
    `exists_eq_coprimeVanishingIdeal_of_finite_compl`.
  * Corollary 3.11 (lines 373–380):
    `coprimeVanishingIdeal_eq_iff`, `coprimeVanishingIdeal_eq_iff_primeFactors`.
  * Corollary 3.18 (lines 501–514):
    `not_fg_primeClosureIdeal_of_infinite_compl`.
  * Corollary 3.20 (lines 524–532): `coprimeVanishingIdeal_le_of_dvd`,
    `coprimeVanishingIdeal_le_primeClosureIdeal`, `primeClosureIdeal_antitone`,
    `primeClosureIdeal_le_singleton`, `coprimeVanishingIdeal_le_chain`.

## Formalization Notes

* **Statement discrepancy in Proposition 3.2 (lines 271–295, principal prime ideals vs. minimal
  primes)**: In an integral domain such as $\mathcal{A} = \mathrm{ArithmeticFunction}\;\mathbb{C}$,
  the zero ideal `{0} = ⊥` is prime and contained in every prime ideal, so
  `minimalPrimes (ArithmeticFunction ℂ) = {⊥}` (`minimalPrimes_complex_eq_singleton_bot`); hence
  nonzero principal prime ideals such as $P_2 = \langle \delta_2 \rangle$ properly contain `⊥` and
  do not belong to `minimalPrimes (ArithmeticFunction ℂ)`
  (`coprimeVanishingIdeal_two_notMem_minimalPrimes`,
  `not_forall_mem_minimalPrimes_of_isPrincipal_isPrime`). In the paper's proof (lines 275–295), the
  iterated factorization $h = g_n * f^n$ yields $\omega(h) = \omega(g_n)\,\omega(f)^n$ for every
  $h \in Q$ and $n \in \mathbb{N}$; because $\omega(f) \ge 2$, this forces $\omega(h) = 0$ (i.e.
  $h = 0$), which rules out nonzero $h \in Q$ while permitting $Q = \{0\}$. We formalize the exact
  conclusion established by this norm-divisibility descent as
  `eq_bot_of_isPrime_lt_of_isPrincipal` (any prime ideal $Q \subsetneq P$ inside a principal prime
  ideal $P$ satisfies $Q = \bot$) and `minimal_isPrime_ne_bot_of_isPrincipal` (every nonzero
  principal prime ideal is minimal among nonzero prime ideals, i.e., has height $1$).
* **Formalization note on equality criterion at $m = 0, 1$**: Because `f 0 = 0` for every
  `f : ArithmeticFunction ℂ`, `coprimeVanishingIdeal_eq_iff` holds unconditionally for all
  $m_1, m_2 \in \mathbb{N}$ (including $0$ and $1$).
-/

public section

namespace Papers.arxiv_2410_10824

open ArithmeticFunction Finset Nat

private lemma finset_sum_apply_pi {ι : Type*} (s : Finset ι)
    (F : ι → ArithmeticFunction ℂ) (n : ℕ) :
    (∑ i ∈ s, F i) n = ∑ i ∈ s, F i n := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma prime_dvd_finset_prod_iff_pi {ι : Type*} {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) : p ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

/-! ### Multiplicatively closed prime-product sets $\Pi_Q$ and prime ideals $J_Q$ -/

/-- For a subset `Q : Set ℕ`, `primeProdSet Q` is the multiplicative submonoid closure of `Q` in
`ℕ`, consisting of all finite products of powers of elements of `Q` (including the empty product
`1`). -/
@[expose] def primeProdSet (Q : Set ℕ) : Set ℕ :=
  (Submonoid.closure Q : Set ℕ)

theorem primeProdSet_def (Q : Set ℕ) : primeProdSet Q = (Submonoid.closure Q : Set ℕ) := rfl

@[simp, grind =]
theorem mem_primeProdSet_iff {Q : Set ℕ} {n : ℕ} :
    n ∈ primeProdSet Q ↔ n ∈ Submonoid.closure Q := Iff.rfl

/-- An integer `n` belongs to `primeProdSet Q` if and only if $n = \prod_{i : \mathrm{Fin}\;t}
q_i^{a_i}$ for some `t : ℕ`, `q : Fin t → ℕ` with values in `Q`, and exponents `a : Fin t → ℕ`. -/
theorem mem_primeProdSet_iff_exists_fin_prod_pow {Q : Set ℕ} {n : ℕ} :
    n ∈ primeProdSet Q ↔
      ∃ (t : ℕ) (q a : Fin t → ℕ), (∀ i, q i ∈ Q) ∧ n = ∏ i, q i ^ a i := by
  rw [mem_primeProdSet_iff]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · refine Submonoid.closure_induction
      (fun x hx ↦ ⟨1, fun _ ↦ x, fun _ ↦ 1, fun _ ↦ hx, by simp⟩)
      ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
      (fun x y _ _ ⟨t₁, q₁, a₁, hq₁, hx_eq⟩ ⟨t₂, q₂, a₂, hq₂, hy_eq⟩ ↦ ?_) hn
    refine ⟨t₁ + t₂, Fin.addCases q₁ q₂, Fin.addCases a₁ a₂,
      fun i ↦ Fin.addCases (motive := fun j ↦ Fin.addCases q₁ q₂ j ∈ Q)
        (fun j ↦ by simpa using hq₁ j) (fun j ↦ by simpa using hq₂ j) i, ?_⟩
    rw [Fin.prod_univ_add]
    simp [hx_eq, hy_eq]
  · rintro ⟨t, q, a, hq, rfl⟩
    exact Submonoid.prod_mem _ fun i _ ↦
      Submonoid.pow_mem _ (Submonoid.subset_closure (hq i)) (a i)

/-- When `Q` consists of rational primes, `n ∈ primeProdSet Q` if and only if `n ≠ 0` and every
prime divisor of `n` belongs to `Q`. -/
theorem mem_primeProdSet_iff_primeFactors {Q : Set ℕ} {n : ℕ} (hQ : ∀ q ∈ Q, q.Prime) :
    n ∈ primeProdSet Q ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ Q := by
  rw [mem_primeProdSet_iff]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · refine Submonoid.closure_induction
      (fun q hq ↦ ⟨(hQ q hq).ne_zero, fun p hp hpq ↦
        (Nat.prime_dvd_prime_iff_eq hp (hQ q hq)).mp hpq ▸ hq⟩)
      ⟨one_ne_zero, fun p hp hp1 ↦ (hp.not_dvd_one hp1).elim⟩
      (fun a b _ _ ha hb ↦ ⟨mul_ne_zero ha.1 hb.1, fun p hp hpab ↦
        (hp.dvd_mul.mp hpab).elim (ha.2 p hp) (hb.2 p hp)⟩) hn
  · induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro ⟨hn0, hdiv⟩
      rcases eq_or_ne n 1 with rfl | hn1
      · exact Submonoid.one_mem _
      · let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        have hpn : p ∣ n := Nat.minFac_dvd n
        have hpQ : p ∈ Q := hdiv p hp hpn
        have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
        have hdiv_lt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
        have hdiv_ne : n / p ≠ 0 := fun h0 ↦ hn0 (by rw [← hmul, h0, mul_zero])
        have hdiv_mem : n / p ∈ Submonoid.closure Q :=
          ih (n / p) hdiv_lt ⟨hdiv_ne, fun r hr hr_dvd ↦
            hdiv r hr (hr_dvd.trans ⟨p, by rw [mul_comm, hmul]⟩)⟩
        rw [← hmul]
        exact Submonoid.mul_mem _ (Submonoid.subset_closure hpQ) hdiv_mem

/-- When `Q` consists of primes, `primeProdSet Q` is closed under taking divisors. -/
theorem dvd_mem_primeProdSet {Q : Set ℕ} (hQ : ∀ q ∈ Q, q.Prime) {n k : ℕ}
    (hn : n ∈ primeProdSet Q) (hkn : k ∣ n) : k ∈ primeProdSet Q := by
  obtain ⟨hn0, hdiv⟩ := (mem_primeProdSet_iff_primeFactors hQ).mp hn
  refine (mem_primeProdSet_iff_primeFactors hQ).mpr
    ⟨fun hk0 ↦ hn0 (eq_zero_of_zero_dvd (hk0 ▸ hkn)), fun p hp hpk ↦ hdiv p hp (hpk.trans hkn)⟩

/-- For any `Q : Set ℕ`, `primeProdSet Q` is closed under multiplication. -/
theorem mul_mem_primeProdSet {Q : Set ℕ} {m n : ℕ}
    (hm : m ∈ primeProdSet Q) (hn : n ∈ primeProdSet Q) : m * n ∈ primeProdSet Q :=
  Submonoid.mul_mem _ hm hn

/-- For any set `Q` of rational primes, the ideal $J_Q = \{f \in \mathcal{A} \mid \forall n \in
\Pi_Q,\; f(n) = 0\}$ in `ArithmeticFunction ℂ`. -/
@[expose]
def primeClosureIdeal (Q : Set ℕ) (hQ : ∀ q ∈ Q, q.Prime) : Ideal (ArithmeticFunction ℂ) where
  carrier := {f | ∀ n ∈ primeProdSet Q, f n = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  smul_mem' h f hf n hn := by
    rw [smul_eq_mul, ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    have hv_dvd : v ∣ n := ⟨u, by rw [mul_comm, (Nat.mem_divisorsAntidiagonal.mp huv).1]⟩
    simp [hf v (dvd_mem_primeProdSet hQ hn hv_dvd)]

theorem primeClosureIdeal_def (Q : Set ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    (primeClosureIdeal Q hQ : Set (ArithmeticFunction ℂ)) =
      {f | ∀ n ∈ primeProdSet Q, f n = 0} := rfl

@[simp, grind =]
theorem mem_primeClosureIdeal_iff {Q : Set ℕ} {hQ : ∀ q ∈ Q, q.Prime}
    {f : ArithmeticFunction ℂ} :
    f ∈ primeClosureIdeal Q hQ ↔ ∀ n ∈ primeProdSet Q, f n = 0 := Iff.rfl

/-- For `Q = ∅`, `primeClosureIdeal ∅` equals the unique maximal ideal of `ArithmeticFunction ℂ`. -/
@[simp]
theorem primeClosureIdeal_empty :
    primeClosureIdeal ∅ (by simp) = IsLocalRing.maximalIdeal (ArithmeticFunction ℂ) := by
  ext f
  rw [mem_primeClosureIdeal_iff, mem_maximalIdeal_iff_apply_one_eq_zero]
  refine ⟨fun h ↦ h 1 (Submonoid.one_mem _), fun hf1 n hn ↦ ?_⟩
  obtain ⟨hn0, hdiv⟩ := (mem_primeProdSet_iff_primeFactors (Q := ∅) (by simp)).mp hn
  have hn1 : n = 1 := by
    by_contra hn1
    exact hdiv n.minFac (Nat.minFac_prime hn1) (Nat.minFac_dvd n)
  exact hn1 ▸ hf1

/-- For `Q = {p : ℕ | p.Prime}`, `primeClosureIdeal Q` equals the zero ideal `⊥`. -/
@[simp]
theorem primeClosureIdeal_setOf_prime :
    primeClosureIdeal {p : ℕ | p.Prime} (fun _ hp ↦ hp) = ⊥ := by
  ext f
  rw [mem_primeClosureIdeal_iff, Submodule.mem_bot, ArithmeticFunction.ext_iff]
  refine ⟨fun h n ↦ ?_, fun hf n _ ↦ by simp [hf]⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · exact f.map_zero
  · exact h n ((mem_primeProdSet_iff_primeFactors (Q := {p : ℕ | p.Prime})
      (fun _ hp ↦ hp)).mpr ⟨hn0, fun _ hp _ ↦ hp⟩)

private noncomputable def primeProdIndicator (Q : Set ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    ArithmeticFunction ℂ where
  toFun n := by classical exact if n ∈ primeProdSet Q then 1 else 0
  map_zero' := by
    classical
    exact ite_eq_right_iff.mpr fun h0 ↦
      (((mem_primeProdSet_iff_primeFactors hQ).mp h0).1 rfl).elim

private lemma primeProdIndicator_apply (Q : Set ℕ) (hQ : ∀ q ∈ Q, q.Prime) (n : ℕ) :
    primeProdIndicator Q hQ n = (by classical exact if n ∈ primeProdSet Q then 1 else 0) := rfl

private lemma isCompletelyMultiplicative_primeProdIndicator (Q : Set ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    (primeProdIndicator Q hQ).IsCompletelyMultiplicative := by
  classical
  refine isCompletelyMultiplicative_iff.mpr ⟨?_, fun a b ↦ ?_⟩
  · rw [primeProdIndicator_apply]
    exact ite_eq_left_iff.mpr fun h ↦ (h (Submonoid.one_mem _)).elim
  · simp only [primeProdIndicator_apply]
    by_cases ha : a ∈ primeProdSet Q <;> by_cases hb : b ∈ primeProdSet Q
    · rw [ite_eq_left_iff.mpr fun h ↦ (h (mul_mem_primeProdSet ha hb)).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ha).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hb).elim, mul_one]
    · rw [ite_eq_right_iff.mpr fun hab ↦ (hb (dvd_mem_primeProdSet hQ hab (dvd_mul_left b a))).elim,
        ite_eq_right_iff.mpr fun h ↦ (hb h).elim, mul_zero]
    · rw [ite_eq_right_iff.mpr fun hab ↦
          (ha (dvd_mem_primeProdSet hQ hab (dvd_mul_right a b))).elim,
        ite_eq_right_iff.mpr fun h ↦ (ha h).elim, zero_mul]
    · rw [ite_eq_right_iff.mpr fun hab ↦
          (ha (dvd_mem_primeProdSet hQ hab (dvd_mul_right a b))).elim,
        ite_eq_right_iff.mpr fun h ↦ (ha h).elim, zero_mul]

private lemma primeClosureIdeal_eq_ker (Q : Set ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    primeClosureIdeal Q hQ =
      RingHom.ker (IsCompletelyMultiplicative.pmulRingHom (primeProdIndicator Q hQ)
        (isCompletelyMultiplicative_primeProdIndicator Q hQ)) := by
  classical
  ext f
  rw [mem_primeClosureIdeal_iff, RingHom.mem_ker,
    IsCompletelyMultiplicative.pmulRingHom_apply, ArithmeticFunction.ext_iff]
  refine ⟨fun h n ↦ ?_, fun h n hn ↦ ?_⟩
  · rw [pmul_apply, zero_apply, primeProdIndicator_apply]
    split_ifs with hn
    · rw [one_mul, h n hn]
    · exact zero_mul (f n)
  · have hn_eq := h n
    rwa [pmul_apply, zero_apply, primeProdIndicator_apply,
      ite_eq_left_iff.mpr fun hc ↦ (hc hn).elim, one_mul] at hn_eq

/-- For every set `Q` of rational primes, `primeClosureIdeal Q hQ` is a prime ideal of
`ArithmeticFunction ℂ`. -/
theorem isPrime_primeClosureIdeal (Q : Set ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    (primeClosureIdeal Q hQ).IsPrime := by
  rw [primeClosureIdeal_eq_ker]
  exact RingHom.ker_isPrime _

/-! ### Infinite vs. finite prime complements for $J_Q$ -/

/-- If the set of primes outside `Q` is infinite, then `primeClosureIdeal Q hQ` is not finitely
generated. -/
theorem not_fg_primeClosureIdeal_of_infinite_compl {Q : Set ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hinf : ({p : ℕ | p.Prime} \ Q).Infinite) :
    ¬ (primeClosureIdeal Q hQ).FG := by
  classical
  rintro ⟨S, hS⟩
  obtain ⟨T, hT_sub, hT_card⟩ := hinf.exists_subset_card_eq (S.card + 1)
  let e := T.equivFin
  let q : Fin T.card → ℕ := fun i ↦ (e.symm i).1
  have hq_prime : ∀ i, (q i).Prime := fun i ↦ (hT_sub (e.symm i).2).1
  have hq_not_mem : ∀ i, q i ∉ Q := fun i ↦ (hT_sub (e.symm i).2).2
  have hq_inj : Function.Injective q := fun i j hij ↦ e.symm.injective (Subtype.ext hij)
  have hle := le_card_of_span_eq_of_surjective_eval_prime
    (isPrime_primeClosureIdeal Q hQ).ne_top hq_prime (fun v ↦ ?_) hS
  · omega
  · refine ⟨⟨∑ i : Fin T.card, single (q i) (v i), ?_⟩, ?_⟩
    · refine (primeClosureIdeal Q hQ).sum_mem fun i _ ↦ ?_
      rw [mem_primeClosureIdeal_iff]
      intro n hn
      have hnp : n ≠ q i := fun hnp ↦
        hq_not_mem i (((mem_primeProdSet_iff_primeFactors hQ).mp (hnp ▸ hn)).2 (q i)
          (hq_prime i) dvd_rfl)
      exact single_apply_of_ne hnp (v i)
    · ext j
      change (∑ i : Fin T.card, single (q i) (v i)) (q j) = v j
      rw [finset_sum_apply_pi, Finset.sum_eq_single j]
      · exact single_apply_self (hq_prime j).ne_zero _
      · intro i _ hij
        exact single_apply_of_ne (fun h ↦ hij (hq_inj h.symm)) _
      · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- If `{p : ℕ | p.Prime} \ Q` equals a finite set `F`, then `primeClosureIdeal Q hQ` coincides
with `coprimeVanishingIdeal (∏ q ∈ F, q)`. -/
theorem primeClosureIdeal_eq_coprimeVanishingIdeal_prod {Q : Set ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {F : Finset ℕ} (hF : (F : Set ℕ) = {p : ℕ | p.Prime} \ Q) :
    primeClosureIdeal Q hQ = coprimeVanishingIdeal (∏ q ∈ F, q) := by
  let m := ∏ q ∈ F, q
  have hF_mem : ∀ q, q ∈ F ↔ q.Prime ∧ q ∉ Q := fun q ↦ by
    rw [← Finset.mem_coe, hF, Set.mem_sdiff, Set.mem_ofPred_eq]
  have hp_dvd_m : ∀ p : ℕ, p.Prime → (p ∣ m ↔ p ∉ Q) := fun p hp ↦ by
    rw [prime_dvd_finset_prod_iff_pi hp]
    refine ⟨fun ⟨q, hqF, hpq⟩ ↦ ?_, fun hpQ ↦ ⟨p, (hF_mem p).mpr ⟨hp, hpQ⟩, dvd_rfl⟩⟩
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp ((hF_mem q).mp hqF).1).mp hpq
    exact heq ▸ ((hF_mem q).mp hqF).2
  ext f
  rw [mem_primeClosureIdeal_iff, mem_coprimeVanishingIdeal_iff_ne_zero]
  have hiff : ∀ n : ℕ, n ≠ 0 → (n ∈ primeProdSet Q ↔ m.gcd n = 1) := fun n hn0 ↦ by
    rw [mem_primeProdSet_iff_primeFactors hQ, and_iff_right hn0]
    refine ⟨fun h ↦ ?_, fun hcop p hp hpn ↦ ?_⟩
    · by_contra hne1
      let p := (m.gcd n).minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have hpd : p ∣ m.gcd n := Nat.minFac_dvd (m.gcd n)
      have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_left m n)
      have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_right m n)
      exact (hp_dvd_m p hp).mp hpm (h p hp hpn)
    · by_contra hpQ
      have hpm : p ∣ m := (hp_dvd_m p hp).mpr hpQ
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpm hpn)
  exact ⟨fun h n hn0 hcop ↦ h n ((hiff n hn0).mpr hcop),
    fun h n hn ↦ h n ((mem_primeProdSet_iff_primeFactors hQ).mp hn).1 ((hiff n
      ((mem_primeProdSet_iff_primeFactors hQ).mp hn).1).mp hn)⟩

/-- If the set of primes outside `Q` is finite, then `primeClosureIdeal Q hQ =
coprimeVanishingIdeal m` for some `m : ℕ`. -/
theorem exists_eq_coprimeVanishingIdeal_of_finite_compl {Q : Set ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hfin : ({p : ℕ | p.Prime} \ Q).Finite) :
    ∃ m : ℕ, primeClosureIdeal Q hQ = coprimeVanishingIdeal m :=
  ⟨∏ q ∈ hfin.toFinset, q,
    primeClosureIdeal_eq_coprimeVanishingIdeal_prod hQ (Set.Finite.coe_toFinset hfin)⟩

/-! ### Prime-ideal inclusion chains and equality criterion -/

/-- If `d ∣ m`, then `coprimeVanishingIdeal d ≤ coprimeVanishingIdeal m`. -/
theorem coprimeVanishingIdeal_le_of_dvd {d m : ℕ} (hdm : d ∣ m) :
    coprimeVanishingIdeal d ≤ coprimeVanishingIdeal m := fun _ hf n hcop ↦
  hf n (Nat.eq_one_of_dvd_one (hcop ▸ Nat.gcd_dvd_gcd_of_dvd_left n hdm))

/-- If no prime in `Q` divides `m`, then `coprimeVanishingIdeal m ≤ primeClosureIdeal Q hQ`. -/
theorem coprimeVanishingIdeal_le_primeClosureIdeal {m : ℕ} {Q : Set ℕ}
    (hQ : ∀ r ∈ Q, r.Prime) (hndvd : ∀ r ∈ Q, ¬ r ∣ m) :
    coprimeVanishingIdeal m ≤ primeClosureIdeal Q hQ := by
  intro f hf n hn
  obtain ⟨_, hdiv⟩ := (mem_primeProdSet_iff_primeFactors hQ).mp hn
  refine hf n ?_
  by_contra hne1
  let r := (m.gcd n).minFac
  have hr : r.Prime := Nat.minFac_prime hne1
  have hrd : r ∣ m.gcd n := Nat.minFac_dvd (m.gcd n)
  exact hndvd r (hdiv r hr (hrd.trans (Nat.gcd_dvd_right m n)))
    (hrd.trans (Nat.gcd_dvd_left m n))

/-- Larger sets of primes yield smaller ideals `primeClosureIdeal`. -/
theorem primeClosureIdeal_antitone {Q₁ Q₂ : Set ℕ} (hQ₁ : ∀ r ∈ Q₁, r.Prime)
    (hQ₂ : ∀ r ∈ Q₂, r.Prime) (hsub : Q₁ ⊆ Q₂) :
    primeClosureIdeal Q₂ hQ₂ ≤ primeClosureIdeal Q₁ hQ₁ :=
  fun _ hf n hn ↦ hf n (Submonoid.closure_mono hsub hn)

/-- For any `q ∈ Q`, `primeClosureIdeal Q hQ ≤ primeClosureIdeal {q}`. -/
theorem primeClosureIdeal_le_singleton {Q : Set ℕ} (hQ : ∀ r ∈ Q, r.Prime) {q : ℕ}
    (hqQ : q ∈ Q) :
    primeClosureIdeal Q hQ ≤ primeClosureIdeal {q} (by simpa using hQ q hqQ) :=
  primeClosureIdeal_antitone (by simpa using hQ q hqQ) hQ (Set.singleton_subset_iff.mpr hqQ)

/-- Chain of prime-ideal inclusions $P_p \le P_m \le J_Q \le J_{\{q\}}$ whenever $p \mid m$, $Q$ is
a set of primes none of which divides $m$, and $q \in Q$. -/
theorem coprimeVanishingIdeal_le_chain {m p q : ℕ} {Q : Set ℕ}
    (hQ : ∀ r ∈ Q, r.Prime) (hndvd : ∀ r ∈ Q, ¬ r ∣ m) (hpm : p ∣ m) (hqQ : q ∈ Q) :
    coprimeVanishingIdeal p ≤ coprimeVanishingIdeal m ∧
      coprimeVanishingIdeal m ≤ primeClosureIdeal Q hQ ∧
      primeClosureIdeal Q hQ ≤ primeClosureIdeal {q} (by simpa using hQ q hqQ) :=
  ⟨coprimeVanishingIdeal_le_of_dvd hpm, coprimeVanishingIdeal_le_primeClosureIdeal hQ hndvd,
    primeClosureIdeal_le_singleton hQ hqQ⟩

/-- For any `m₁, m₂ : ℕ`, `coprimeVanishingIdeal m₁ = coprimeVanishingIdeal m₂` if and only if
`m₁` and `m₂` have the exact same prime divisors. -/
theorem coprimeVanishingIdeal_eq_iff {m₁ m₂ : ℕ} :
    coprimeVanishingIdeal m₁ = coprimeVanishingIdeal m₂ ↔
      ∀ p : ℕ, p.Prime → (p ∣ m₁ ↔ p ∣ m₂) := by
  refine ⟨fun heq p hp ↦ ?_, fun hdiv ↦ ?_⟩
  · rw [← single_mem_coprimeVanishingIdeal_iff_of_prime hp, heq,
      single_mem_coprimeVanishingIdeal_iff_of_prime hp]
  · ext f
    simp only [mem_coprimeVanishingIdeal_iff_ne_zero]
    refine forall_congr' fun n ↦ forall_congr' fun _ ↦ imp_congr_left ?_
    have hnot_one : ∀ a : ℕ, a.gcd n = 1 ↔ ∀ p : ℕ, p.Prime → ¬ (p ∣ a ∧ p ∣ n) := fun a ↦ by
      refine ⟨fun hcop p hp ⟨hpa, hpn⟩ ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpn), fun h ↦ ?_⟩
      by_contra hne1
      let p := (a.gcd n).minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have hpd : p ∣ a.gcd n := Nat.minFac_dvd (a.gcd n)
      exact h p hp ⟨hpd.trans (Nat.gcd_dvd_left a n), hpd.trans (Nat.gcd_dvd_right a n)⟩
    rw [hnot_one m₁, hnot_one m₂]
    exact forall_congr' fun p ↦ imp_congr_right fun hp ↦ not_congr (and_congr_left' (hdiv p hp))

/-- For nonzero `m₁, m₂ : ℕ`, `coprimeVanishingIdeal m₁ = coprimeVanishingIdeal m₂` if and only if
`m₁.primeFactors = m₂.primeFactors`. -/
theorem coprimeVanishingIdeal_eq_iff_primeFactors {m₁ m₂ : ℕ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    coprimeVanishingIdeal m₁ = coprimeVanishingIdeal m₂ ↔ m₁.primeFactors = m₂.primeFactors := by
  rw [coprimeVanishingIdeal_eq_iff, Finset.ext_iff]
  refine ⟨fun h p ↦ ?_, fun h p hp ↦ ?_⟩
  · simp only [Nat.mem_primeFactors]
    exact ⟨fun ⟨hp, hd, _⟩ ↦ ⟨hp, (h p hp).mp hd, hm₂⟩,
      fun ⟨hp, hd, _⟩ ↦ ⟨hp, (h p hp).mpr hd, hm₁⟩⟩
  · have hp_iff := h p
    simpa [Nat.mem_primeFactors, hp, hm₁, hm₂] using hp_iff

/-! ### Principal prime ideals and minimal nonzero primes (height-one theorem) -/

/-- Because `ArithmeticFunction ℂ` is an integral domain, `{⊥}` is the set of minimal prime ideals
of `ArithmeticFunction ℂ`. -/
theorem minimalPrimes_complex_eq_singleton_bot :
    minimalPrimes (ArithmeticFunction ℂ) = {⊥} :=
  IsDomain.minimalPrimes_eq_singleton_bot (ArithmeticFunction ℂ)

/-- An ideal `P` of `ArithmeticFunction ℂ` belongs to `minimalPrimes (ArithmeticFunction ℂ)` if and
only if `P = ⊥`. -/
theorem mem_minimalPrimes_complex_iff {P : Ideal (ArithmeticFunction ℂ)} :
    P ∈ minimalPrimes (ArithmeticFunction ℂ) ↔ P = ⊥ := by
  rw [minimalPrimes_complex_eq_singleton_bot, Set.mem_singleton_iff]

/-- The ideal `coprimeVanishingIdeal 2` is a nonzero principal prime ideal of `ArithmeticFunction ℂ`
that is not a minimal prime ideal (since `⊥ < coprimeVanishingIdeal 2`). -/
theorem coprimeVanishingIdeal_two_notMem_minimalPrimes :
    (coprimeVanishingIdeal 2).IsPrincipal ∧
      (coprimeVanishingIdeal 2).IsPrime ∧
      coprimeVanishingIdeal 2 ∉ minimalPrimes (ArithmeticFunction ℂ) := by
  refine ⟨isPrincipal_coprimeVanishingIdeal_of_prime Nat.prime_two,
    isPrime_coprimeVanishingIdeal 2, ?_⟩
  rw [mem_minimalPrimes_complex_iff]
  intro hbot
  have hmem : single 2 (1 : ℂ) ∈ coprimeVanishingIdeal 2 :=
    (single_mem_coprimeVanishingIdeal_iff_of_prime Nat.prime_two).mpr dvd_rfl
  rw [hbot, Submodule.mem_bot] at hmem
  have h2 := DFunLike.congr_fun hmem 2
  rw [single_apply_self (by decide : (2 : ℕ) ≠ 0), zero_apply] at h2
  exact one_ne_zero h2

/-- Not every principal prime ideal of `ArithmeticFunction ℂ` belongs to
`minimalPrimes (ArithmeticFunction ℂ)`. -/
theorem not_forall_mem_minimalPrimes_of_isPrincipal_isPrime :
    ¬ ∀ P : Ideal (ArithmeticFunction ℂ),
      P.IsPrincipal → P.IsPrime → P ∈ minimalPrimes (ArithmeticFunction ℂ) := by
  intro h
  obtain ⟨hprin, hprime, hnot⟩ := coprimeVanishingIdeal_two_notMem_minimalPrimes
  exact hnot (h (coprimeVanishingIdeal 2) hprin hprime)

/-- Norm-divisibility height-one descent: if `P` is a principal prime ideal of
`ArithmeticFunction ℂ` and `Q < P` is a prime ideal strictly contained in `P`, then `Q = ⊥`. -/
theorem eq_bot_of_isPrime_lt_of_isPrincipal {P Q : Ideal (ArithmeticFunction ℂ)}
    (hP : P.IsPrincipal) [hPp : P.IsPrime] [hQp : Q.IsPrime] (hQP : Q < P) :
    Q = ⊥ := by
  obtain ⟨⟨f, hfP⟩⟩ := hP
  have hfQ : f ∉ Q := fun hfQ ↦
    hQP.not_ge (hfP ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfQ))
  have hf0 : f ≠ 0 := fun hf0 ↦ hfQ (hf0 ▸ Q.zero_mem)
  have hf1 : f 1 = 0 := by
    by_contra hf1
    have hfu : IsUnit f := isUnit_iff_apply_one_ne_zero.mpr hf1
    exact hPp.ne_top (hfP ▸ Ideal.span_singleton_eq_top.mpr hfu)
  have hf_min : 2 ≤ f.minSupport := two_le_minSupport_iff.mpr ⟨hf0, hf1⟩
  have hdesc : ∀ n : ℕ, ∀ h ∈ Q, ∃ g ∈ Q, h = g * f ^ n := by
    intro n
    induction n with
    | zero => exact fun h hhQ ↦ ⟨h, hhQ, by simp⟩
    | succ n ih =>
      intro h hhQ
      obtain ⟨g, hgQ, hgf⟩ := ih h hhQ
      have hgP : g ∈ Ideal.span {f} := by
        change g ∈ Submodule.span (ArithmeticFunction ℂ) {f}
        rw [← hfP]
        exact hQP.le hgQ
      obtain ⟨g', hg'⟩ := Ideal.mem_span_singleton.mp hgP
      have hg'Q : g' ∈ Q := (hQp.mem_or_mem (by rw [mul_comm]; exact hg' ▸ hgQ)).resolve_right hfQ
      exact ⟨g', hg'Q, by rw [hgf, hg', mul_comm f g', mul_assoc, ← _root_.pow_succ']⟩
  rw [Submodule.eq_bot_iff]
  intro h hhQ
  by_contra hh0
  let m := h.minSupport
  obtain ⟨g, _, hgf⟩ := hdesc m h hhQ
  have hnorm : m = g.minSupport * f.minSupport ^ m := by
    have hcongr := congrArg minSupport hgf
    rwa [minSupport_mul, minSupport_pow] at hcongr
  have hg0 : g ≠ 0 := fun hg0 ↦ hh0 (by rw [hgf, hg0, zero_mul])
  have hg_pos : 1 ≤ g.minSupport := minSupport_pos_iff.mpr hg0
  have hpow_gt : m < f.minSupport ^ m :=
    lt_of_lt_of_le m.lt_two_pow_self (Nat.pow_le_pow_left hf_min m)
  have hprod_ge : f.minSupport ^ m ≤ g.minSupport * f.minSupport ^ m :=
    Nat.le_mul_of_pos_left _ hg_pos
  omega

/-- Every nonzero principal prime ideal of `ArithmeticFunction ℂ` is minimal among nonzero prime
ideals (i.e., has height `1`). -/
theorem minimal_isPrime_ne_bot_of_isPrincipal {P : Ideal (ArithmeticFunction ℂ)}
    (hP : P.IsPrincipal) [hPp : P.IsPrime] (hP0 : P ≠ ⊥) :
    Minimal (fun Q : Ideal (ArithmeticFunction ℂ) ↦ Q.IsPrime ∧ Q ≠ ⊥) P := by
  refine ⟨⟨hPp, hP0⟩, fun Q ⟨hQp, hQ0⟩ hQP ↦ ?_⟩
  by_contra hnotle
  have : Q.IsPrime := hQp
  exact hQ0 (eq_bot_of_isPrime_lt_of_isPrincipal hP (lt_of_le_not_ge hQP hnotle))

/-- Dichotomy for principal prime ideals in `ArithmeticFunction ℂ`: either `P = ⊥` (the unique
minimal prime ideal) or `P ≠ ⊥` is minimal among nonzero prime ideals. -/
theorem eq_bot_or_minimal_isPrime_ne_bot_of_isPrincipal {P : Ideal (ArithmeticFunction ℂ)}
    (hP : P.IsPrincipal) [P.IsPrime] :
    (P = ⊥ ∧ P ∈ minimalPrimes (ArithmeticFunction ℂ)) ∨
      (P ≠ ⊥ ∧ P ∉ minimalPrimes (ArithmeticFunction ℂ) ∧
        Minimal (fun Q : Ideal (ArithmeticFunction ℂ) ↦ Q.IsPrime ∧ Q ≠ ⊥) P) := by
  rcases eq_or_ne P ⊥ with rfl | hP0
  · exact Or.inl ⟨rfl, mem_minimalPrimes_complex_iff.mpr rfl⟩
  · exact Or.inr ⟨hP0, mt mem_minimalPrimes_complex_iff.mp hP0,
      minimal_isPrime_ne_bot_of_isPrincipal hP hP0⟩

end Papers.arxiv_2410_10824
