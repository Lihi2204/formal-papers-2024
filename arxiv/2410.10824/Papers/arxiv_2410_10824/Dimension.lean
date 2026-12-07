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

public import PaperLib.RingTheory.Support.WeaklyAssociated
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.RingTheory.KrullDimension.Basic
public import Papers.arxiv_2410_10824.PrimeIdeals

import Mathlib.Data.Nat.PrimeFin

/-!
# Non-Noetherianity, Infinite Krull Dimension, and Weakly Associated Primes in $\mathcal{A}$

This module formalizes Section 3 (lines 534–562 and commented lines 568–574) of Goswami, Kleyn,
and Porrill, *"Some structural aspects of the ring of arithmetical functions: prime ideals and
beyond"* (`arXiv:2410.10824v2`) on the complex Dirichlet convolution ring
$\mathcal{A} = \mathrm{ArithmeticFunction}\;\mathbb{C}$:

* **Non-prime ascending chain $K_n$ and non-Noetherianity**: the $1$-indexed prime enumeration
  $\pi_k$ (`nthPrimeOne`), the ascending chain of non-prime ideals
  $K_n = \{f \in \mathcal{A} \mid f(1) = 0 \text{ and } \forall k \ge n,\; f(\pi_k) = 0\}$
  (`primeTailIdeal n`) for $n \ge 1$, and `¬ IsNoetherianRing (ArithmeticFunction ℂ)`.
* **Infinite Krull dimension**: strictly ascending prime ideals
  $P_1 \subsetneq P_{\pi_1} \subsetneq P_{\pi_1 \pi_2} \subsetneq \cdots$ via `primorialOne`,
  strictly descending prime ideals
  $J_{\{\pi_1\}} \supsetneq J_{\{\pi_1, \pi_2\}} \supsetneq \cdots$ via `firstPrimesSet`, and
  `ringKrullDim (ArithmeticFunction ℂ) = ⊤`.
* **Principal prime non-units and non-finitely-generated maximal ideal**: non-primality of
  $\langle f \rangle$ for units $f \in \mathcal{A}^\times$ and infinite generation of the unique
  maximal ideal $\mathfrak{m}$ (`not_fg_maximalIdeal_complex`).
* **Weakly associated primes of $\mathcal{A}$-modules**: element-annihilator characterization and
  unconditional nonemptiness `(weaklyAssociatedPrimes (ArithmeticFunction ℂ) M).Nonempty` for every
  nontrivial $\mathcal{A}$-module $M$.

## Main declarations

* `Papers.arxiv_2410_10824.nthPrimeOne`, `Papers.arxiv_2410_10824.prime_nthPrimeOne`,
  `Papers.arxiv_2410_10824.nthPrimeOne_strictMonoOn`,
  `Papers.arxiv_2410_10824.primeTailIdeal`,
  `Papers.arxiv_2410_10824.not_isPrime_primeTailIdeal`,
  `Papers.arxiv_2410_10824.primeTailIdeal_lt_of_lt`,
  `Papers.arxiv_2410_10824.not_isNoetherianRing_complex`: $1$-indexed prime sequence $\pi_k$,
  ascending non-prime ideals $K_n$, and non-Noetherianity of `ArithmeticFunction ℂ`.
* `Papers.arxiv_2410_10824.primorialOne`,
  `Papers.arxiv_2410_10824.coprimeVanishingIdeal_primorialOne_strictMono`,
  `Papers.arxiv_2410_10824.firstPrimesSet`,
  `Papers.arxiv_2410_10824.primeClosureIdeal_firstPrimesSet_strictAnti`,
  `Papers.arxiv_2410_10824.ringKrullDim_complex`: infinite ascending and descending prime-ideal
  chains and infinite Krull dimension.
* `Papers.arxiv_2410_10824.not_isPrime_span_singleton_of_isUnit`,
  `Papers.arxiv_2410_10824.not_isUnit_of_isPrime_span_singleton`,
  `Papers.arxiv_2410_10824.not_fg_maximalIdeal_complex`: unit exclusion for principal prime
  ideals and non-finite generation of the maximal ideal.
* `Papers.arxiv_2410_10824.isWeaklyAssociatedPrime_complex_iff`,
  `Papers.arxiv_2410_10824.nonempty_weaklyAssociatedPrimes_complex`: weakly associated primes of
  nontrivial modules over `ArithmeticFunction ℂ`.

## Source correspondence

* Source file: `saar.tex` (`arXiv:2410.10824v2`, Section 3, lines 534–562 and commented lines
  568–574):
  * Proposition 3.21 (lines 534–545): `nthPrimeOne`, `nthPrimeOne_one`, `prime_nthPrimeOne`,
    `nthPrimeOne_strictMonoOn`, `primeTailIdeal`, `mem_primeTailIdeal_iff_of_one_le`,
    `not_isPrime_primeTailIdeal`, `primeTailIdeal_monotone`, `primeTailIdeal_lt_of_lt`,
    `primeTailIdeal_lt_succ`, `not_isNoetherianRing_complex`.
  * Proposition 3.22 (lines 547–554, infinite Krull dimension): `primorialOne`,
    `primorialOne_ne_zero`, `coprimeVanishingIdeal_primorialOne_strictMono`, `firstPrimesSet`,
    `prime_of_mem_firstPrimesSet`, `primeClosureIdeal_firstPrimesSet_strictAnti`,
    `primeClosureIdeal_firstPrimesSet_succ_lt`, `ringKrullDim_complex`.
  * Remark 3.24 (lines 560–562, principal prime non-units and maximal ideal):
    `not_isPrime_span_singleton_of_isUnit`, `not_isUnit_of_isPrime_span_singleton`,
    `not_fg_maximalIdeal_complex`.
  * Commented-out proposition on weakly associated primes (lines 568–574):
    `isWeaklyAssociatedPrime_complex_iff`, `nonempty_weaklyAssociatedPrimes_complex`.

## Formalization Notes

* **Formalization note on $1$-indexed primes**: On line 535, $\pi_k$ denotes the $k$-th prime with
  $\pi_1 = 2$; `nthPrimeOne` guards $k = 0$ explicitly (`nthPrimeOne 0 = 0`,
  `nthPrimeOne k = Nat.nth Nat.Prime (k - 1)` for $k \ge 1$) so truncated subtraction on `ℕ` never
  conflates $k = 0$ with $k = 1$.
-/

public section

namespace Papers.arxiv_2410_10824

open ArithmeticFunction Finset Nat

/-! ### $1$-indexed prime enumeration, non-prime chain $K_n$, and non-Noetherianity -/

/-- The $1$-indexed $k$-th rational prime ($\pi_1 = 2, \pi_2 = 3, \pi_3 = 5, \dots$), returning `0`
at the unused index `k = 0` so natural subtraction is guarded. -/
@[expose] noncomputable def nthPrimeOne (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.nth Nat.Prime (k - 1)

theorem nthPrimeOne_def (k : ℕ) :
    nthPrimeOne k = if k = 0 then 0 else Nat.nth Nat.Prime (k - 1) := rfl

@[simp, grind =]
theorem nthPrimeOne_zero : nthPrimeOne 0 = 0 := rfl

/-- For `1 ≤ k`, `nthPrimeOne k` equals `Nat.nth Nat.Prime (k - 1)`. -/
theorem nthPrimeOne_of_pos {k : ℕ} (hk : 1 ≤ k) :
    nthPrimeOne k = Nat.nth Nat.Prime (k - 1) := by
  rw [nthPrimeOne_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- The first prime in `nthPrimeOne` is `2`. -/
@[simp]
theorem nthPrimeOne_one : nthPrimeOne 1 = 2 := by
  rw [nthPrimeOne_of_pos le_rfl]
  exact Nat.nth_prime_zero_eq_two

/-- For every `k ≥ 1`, `nthPrimeOne k` is prime. -/
theorem prime_nthPrimeOne {k : ℕ} (hk : 1 ≤ k) : (nthPrimeOne k).Prime := by
  rw [nthPrimeOne_of_pos hk]
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)

/-- The $1$-indexed prime sequence `nthPrimeOne` is strictly increasing on `Set.Ici 1`. -/
theorem nthPrimeOne_strictMonoOn : StrictMonoOn nthPrimeOne (Set.Ici 1) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  rw [nthPrimeOne_of_pos ha, nthPrimeOne_of_pos hb]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- For `n : ℕ`, the ideal $K_n = \{f \in \mathcal{A} \mid f(1) = 0 \text{ and } \forall k \ge
\max(1, n),\; f(\pi_k) = 0\}$ in `ArithmeticFunction ℂ`. -/
@[expose] def primeTailIdeal (n : ℕ) : Ideal (ArithmeticFunction ℂ) where
  carrier := {f | f 1 = 0 ∧ ∀ k : ℕ, 1 ≤ k → n ≤ k → f (nthPrimeOne k) = 0}
  zero_mem' := ⟨rfl, fun _ _ _ ↦ rfl⟩
  add_mem' hf hg := ⟨by simp [hf.1, hg.1],
    fun k hk1 hkn ↦ by simp [hf.2 k hk1 hkn, hg.2 k hk1 hkn]⟩
  smul_mem' h f hf := by
    refine ⟨by rw [smul_eq_mul, mul_apply_one, hf.1, mul_zero], fun k hk1 hkn ↦ ?_⟩
    have hp : (nthPrimeOne k).Prime := prime_nthPrimeOne hk1
    rw [smul_eq_mul, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal fun u v ↦ h u * f v, hp.sum_divisors,
      Nat.div_self hp.pos, Nat.div_one, hf.1, hf.2 k hk1 hkn, mul_zero, mul_zero, zero_add]

theorem primeTailIdeal_def (n : ℕ) :
    (primeTailIdeal n : Set (ArithmeticFunction ℂ)) =
      {f | f 1 = 0 ∧ ∀ k : ℕ, 1 ≤ k → n ≤ k → f (nthPrimeOne k) = 0} := rfl

@[simp, grind =]
theorem mem_primeTailIdeal_iff {n : ℕ} {f : ArithmeticFunction ℂ} :
    f ∈ primeTailIdeal n ↔
      f 1 = 0 ∧ ∀ k : ℕ, 1 ≤ k → n ≤ k → f (nthPrimeOne k) = 0 := Iff.rfl

/-- For `1 ≤ n`, `f ∈ primeTailIdeal n` if and only if `f 1 = 0` and `f (nthPrimeOne k) = 0` for
all `k ≥ n`. -/
theorem mem_primeTailIdeal_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) {f : ArithmeticFunction ℂ} :
    f ∈ primeTailIdeal n ↔ f 1 = 0 ∧ ∀ k : ℕ, n ≤ k → f (nthPrimeOne k) = 0 := by
  rw [mem_primeTailIdeal_iff]
  exact and_congr_right' (forall_congr' fun _ ↦
    ⟨fun h hnk ↦ h (hn.trans hnk) hnk, fun h _ hnk ↦ h hnk⟩)

/-- For every `n ≥ 1`, `primeTailIdeal n` is not a prime ideal of `ArithmeticFunction ℂ`. -/
theorem not_isPrime_primeTailIdeal {n : ℕ} (hn : 1 ≤ n) :
    ¬ (primeTailIdeal n).IsPrime := by
  intro hP
  let f : ArithmeticFunction ℂ := { toFun := fun m ↦ if m ≤ 1 then 0 else 1, map_zero' := rfl }
  have hf1 : f 1 = 0 := by change (if (1 : ℕ) ≤ 1 then (0 : ℂ) else 1) = 0; simp
  have hf_sq : f * f ∈ primeTailIdeal n := by
    rw [mem_primeTailIdeal_iff]
    refine ⟨by rw [mul_apply_one, hf1, mul_zero], fun k hk1 _ ↦ ?_⟩
    have hp : (nthPrimeOne k).Prime := prime_nthPrimeOne hk1
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun u v ↦ f u * f v,
      hp.sum_divisors, Nat.div_self hp.pos, Nat.div_one, hf1, mul_zero, zero_mul, add_zero]
  have hf_not : f ∉ primeTailIdeal n := by
    rw [mem_primeTailIdeal_iff]
    rintro ⟨_, htail⟩
    have hval := htail n hn le_rfl
    have h2 : 2 ≤ nthPrimeOne n := (prime_nthPrimeOne hn).two_le
    change (if nthPrimeOne n ≤ 1 then (0 : ℂ) else 1) = 0 at hval
    rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hval
    exact one_ne_zero hval
  exact (hP.mem_or_mem hf_sq).elim hf_not hf_not

/-- The family `n ↦ primeTailIdeal n` is monotone with respect to inclusion. -/
theorem primeTailIdeal_monotone : Monotone primeTailIdeal :=
  fun _ _ hmn _ hf ↦ ⟨hf.1, fun k hk1 hnk ↦ hf.2 k hk1 (hmn.trans hnk)⟩

/-- Whenever `1 ≤ m < n`, `primeTailIdeal m` is strictly contained in `primeTailIdeal n`. -/
theorem primeTailIdeal_lt_of_lt {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    primeTailIdeal m < primeTailIdeal n := by
  refine lt_of_le_of_ne (primeTailIdeal_monotone hmn.le) fun heq ↦ ?_
  have hpm : (nthPrimeOne m).Prime := prime_nthPrimeOne hm
  have hmem : single (nthPrimeOne m) (1 : ℂ) ∈ primeTailIdeal n := by
    rw [mem_primeTailIdeal_iff]
    refine ⟨single_apply_of_ne hpm.ne_one.symm 1, fun k hk1 hnk ↦ ?_⟩
    have hlt : nthPrimeOne m < nthPrimeOne k :=
      nthPrimeOne_strictMonoOn hm hk1 (lt_of_lt_of_le hmn hnk)
    exact single_apply_of_ne hlt.ne.symm 1
  rw [← heq, mem_primeTailIdeal_iff] at hmem
  have h0 := hmem.2 m hm le_rfl
  rw [single_apply_self hpm.ne_zero] at h0
  exact one_ne_zero h0

/-- For every `n ≥ 1`, `primeTailIdeal n < primeTailIdeal (n + 1)`. -/
theorem primeTailIdeal_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    primeTailIdeal n < primeTailIdeal (n + 1) :=
  primeTailIdeal_lt_of_lt hn (Nat.lt_succ_self n)

/-- The complex Dirichlet convolution ring `ArithmeticFunction ℂ` is not Noetherian. -/
theorem not_isNoetherianRing_complex : ¬ IsNoetherianRing (ArithmeticFunction ℂ) := fun hN ↦ by
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN
    ⟨fun k ↦ primeTailIdeal (k + 1), fun _ _ h ↦ primeTailIdeal_monotone (Nat.add_le_add_right h 1)⟩
  have hst : primeTailIdeal (n + 1) = primeTailIdeal (n + 2) := hn (n + 1) (Nat.le_succ n)
  exact (primeTailIdeal_lt_succ (Nat.succ_pos n)).ne hst

/-! ### Infinite prime-ideal chains and infinite Krull dimension -/

private lemma prime_dvd_finset_prod_dim {ι : Type*} {s : Finset ι} {g : ι → ℕ} {p : ℕ}
    (hp : p.Prime) : p ∣ ∏ i ∈ s, g i ↔ ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    simp

/-- The $1$-indexed primorial $\prod_{k = 1}^{n} \pi_k$ (equal to `1` at `n = 0`). -/
@[expose] noncomputable def primorialOne (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, nthPrimeOne k

theorem primorialOne_def (n : ℕ) :
    primorialOne n = ∏ k ∈ Finset.Icc 1 n, nthPrimeOne k := rfl

@[simp]
theorem primorialOne_zero : primorialOne 0 = 1 := by
  simp [primorialOne_def]

/-- For every `n : ℕ`, `primorialOne n ≠ 0`. -/
theorem primorialOne_ne_zero (n : ℕ) : primorialOne n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hk ↦ (prime_nthPrimeOne (Finset.mem_Icc.mp hk).1).ne_zero

/-- The sequence of prime ideals `n ↦ coprimeVanishingIdeal (primorialOne n)` is strictly
increasing on `ℕ`. -/
theorem coprimeVanishingIdeal_primorialOne_strictMono :
    StrictMono (fun n : ℕ ↦ coprimeVanishingIdeal (primorialOne n)) := by
  intro m n hmn
  have hdvd : primorialOne m ∣ primorialOne n :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hmn.le)
  refine lt_of_le_of_ne (coprimeVanishingIdeal_le_of_dvd hdvd) fun heq ↦ ?_
  have hn1 : 1 ≤ n := by omega
  have hp : (nthPrimeOne n).Prime := prime_nthPrimeOne hn1
  have hdvd_n : nthPrimeOne n ∣ primorialOne n :=
    Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
  have hdvd_m : nthPrimeOne n ∣ primorialOne m :=
    (coprimeVanishingIdeal_eq_iff.mp heq (nthPrimeOne n) hp).mpr hdvd_n
  obtain ⟨k, hk, hpnk⟩ := (prime_dvd_finset_prod_dim hp).mp hdvd_m
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
  have heq_p : nthPrimeOne n = nthPrimeOne k :=
    (Nat.prime_dvd_prime_iff_eq hp (prime_nthPrimeOne hk1)).mp hpnk
  exact (nthPrimeOne_strictMonoOn hk1 hn1 (lt_of_le_of_lt hkm hmn)).ne heq_p.symm

/-- The set $\{\pi_1, \dots, \pi_n\}$ of the first `n` rational primes (`∅` when `n = 0`). -/
@[expose] noncomputable def firstPrimesSet (n : ℕ) : Set ℕ :=
  nthPrimeOne '' Set.Icc 1 n

theorem firstPrimesSet_def (n : ℕ) : firstPrimesSet n = nthPrimeOne '' Set.Icc 1 n := rfl

@[simp, grind =]
theorem mem_firstPrimesSet_iff {n q : ℕ} :
    q ∈ firstPrimesSet n ↔ ∃ k ∈ Set.Icc 1 n, nthPrimeOne k = q := Iff.rfl

/-- Every element of `firstPrimesSet n` is a prime number. -/
theorem prime_of_mem_firstPrimesSet {n q : ℕ} (hq : q ∈ firstPrimesSet n) : q.Prime := by
  obtain ⟨k, hk, rfl⟩ := hq
  exact prime_nthPrimeOne hk.1

/-- The sequence of prime ideals `n ↦ primeClosureIdeal (firstPrimesSet n) _` is strictly
decreasing on `ℕ`. -/
theorem primeClosureIdeal_firstPrimesSet_strictAnti :
    StrictAnti (fun n : ℕ ↦
      primeClosureIdeal (firstPrimesSet n) (fun _ hq ↦ prime_of_mem_firstPrimesSet hq)) := by
  intro m n hmn
  have hsub : firstPrimesSet m ⊆ firstPrimesSet n :=
    Set.image_mono (Set.Icc_subset_Icc_right hmn.le)
  refine lt_of_le_of_ne (primeClosureIdeal_antitone _ _ hsub) fun heq ↦ ?_
  have hn1 : 1 ≤ n := by omega
  have hp : (nthPrimeOne n).Prime := prime_nthPrimeOne hn1
  have hmem_m : single (nthPrimeOne n) (1 : ℂ) ∈
      primeClosureIdeal (firstPrimesSet m) (fun _ hq ↦ prime_of_mem_firstPrimesSet hq) := by
    rw [mem_primeClosureIdeal_iff]
    intro r hr
    have hr_ne : r ≠ nthPrimeOne n := by
      rintro rfl
      have hp_in_m : nthPrimeOne n ∈ firstPrimesSet m :=
        ((mem_primeProdSet_iff_primeFactors (fun _ hq ↦ prime_of_mem_firstPrimesSet hq)).mp hr).2
          (nthPrimeOne n) hp dvd_rfl
      obtain ⟨k, ⟨hk1, hkm⟩, hkn⟩ := hp_in_m
      exact (nthPrimeOne_strictMonoOn hk1 hn1 (lt_of_le_of_lt hkm hmn)).ne hkn
    exact single_apply_of_ne hr_ne 1
  dsimp only at heq
  rw [← heq, mem_primeClosureIdeal_iff] at hmem_m
  have hp_in_prod : nthPrimeOne n ∈ primeProdSet (firstPrimesSet n) :=
    Submonoid.subset_closure ⟨n, ⟨hn1, le_rfl⟩, rfl⟩
  have h0 := hmem_m (nthPrimeOne n) hp_in_prod
  rw [single_apply_self hp.ne_zero] at h0
  exact one_ne_zero h0

/-- For every `n : ℕ`, `primeClosureIdeal (firstPrimesSet (n + 1)) _` is strictly contained in
`primeClosureIdeal (firstPrimesSet n) _`. -/
theorem primeClosureIdeal_firstPrimesSet_succ_lt (n : ℕ) :
    primeClosureIdeal (firstPrimesSet (n + 1)) (fun _ hq ↦ prime_of_mem_firstPrimesSet hq) <
      primeClosureIdeal (firstPrimesSet n) (fun _ hq ↦ prime_of_mem_firstPrimesSet hq) :=
  primeClosureIdeal_firstPrimesSet_strictAnti (Nat.lt_succ_self n)

/-- The Krull dimension of `ArithmeticFunction ℂ` is infinite (`⊤`). -/
theorem ringKrullDim_complex : ringKrullDim (ArithmeticFunction ℂ) = ⊤ :=
  eq_top_iff.mpr <| Order.krullDim_nat ▸
    Order.krullDim_le_of_strictMono
      (fun n : ℕ ↦ (⟨coprimeVanishingIdeal (primorialOne n),
        isPrime_coprimeVanishingIdeal (primorialOne n)⟩ : PrimeSpectrum (ArithmeticFunction ℂ)))
      (fun _ _ hmn ↦ coprimeVanishingIdeal_primorialOne_strictMono hmn)

/-! ### Principal prime non-units and non-finite generation of the maximal ideal -/

/-- If `f : ArithmeticFunction ℂ` is invertible, then the principal ideal `Ideal.span {f}` is not
prime. -/
theorem not_isPrime_span_singleton_of_isUnit {f : ArithmeticFunction ℂ} (hf : IsUnit f) :
    ¬ (Ideal.span {f}).IsPrime :=
  fun hP ↦ hP.ne_top (Ideal.span_singleton_eq_top.mpr hf)

/-- Every generator of a principal prime ideal in `ArithmeticFunction ℂ` is a non-unit. -/
theorem not_isUnit_of_isPrime_span_singleton {f : ArithmeticFunction ℂ}
    (h : (Ideal.span {f}).IsPrime) : ¬ IsUnit f :=
  fun hf ↦ not_isPrime_span_singleton_of_isUnit hf h

/-- The unique maximal ideal of `ArithmeticFunction ℂ` is not finitely generated. -/
theorem not_fg_maximalIdeal_complex :
    ¬ (IsLocalRing.maximalIdeal (ArithmeticFunction ℂ)).FG := by
  rw [← primeClosureIdeal_empty]
  exact not_fg_primeClosureIdeal_of_infinite_compl (by simp)
    (by simpa using Nat.infinite_setOfPred_prime)

/-! ### Weakly associated primes of modules over `ArithmeticFunction ℂ` -/

/-- Over `ArithmeticFunction ℂ`, an ideal `P` is weakly associated to a module `M` if and only if
`P` is minimal among prime ideals containing the element annihilator `{a | a • x = 0}` of some
`x : M`. -/
theorem isWeaklyAssociatedPrime_complex_iff {P : Ideal (ArithmeticFunction ℂ)} (M : Type*)
    [AddCommGroup M] [Module (ArithmeticFunction ℂ) M] :
    IsWeaklyAssociatedPrime P M ↔
      ∃ x : M, Minimal (fun Q : Ideal (ArithmeticFunction ℂ) ↦
        Q.IsPrime ∧ ∀ a : ArithmeticFunction ℂ, a • x = 0 → a ∈ Q) P := by
  rw [isWeaklyAssociatedPrime_iff]
  refine exists_congr fun x ↦ ?_
  have hle : ∀ Q : Ideal (ArithmeticFunction ℂ),
      Submodule.colon (⊥ : Submodule (ArithmeticFunction ℂ) M) {x} ≤ Q ↔
        ∀ a : ArithmeticFunction ℂ, a • x = 0 → a ∈ Q := fun Q ↦ by
    simp_rw [IsConcreteLE.le_iff, Submodule.mem_colon_singleton, Submodule.mem_bot]
  simp_rw [Ideal.minimalPrimes, Set.mem_ofPred_eq, Ideal.IsMinimalPrime, hle]

/-- Every nontrivial module `M` over `ArithmeticFunction ℂ` possesses at least one weakly
associated prime ideal. -/
theorem nonempty_weaklyAssociatedPrimes_complex (M : Type*) [AddCommGroup M]
    [Module (ArithmeticFunction ℂ) M] [Nontrivial M] :
    (weaklyAssociatedPrimes (ArithmeticFunction ℂ) M).Nonempty :=
  Module.nonempty_weaklyAssociatedPrimes

end Papers.arxiv_2410_10824
