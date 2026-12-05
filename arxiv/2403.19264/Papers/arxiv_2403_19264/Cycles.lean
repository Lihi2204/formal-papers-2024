module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Shirdareh Haghighi, Amir
   Mohammad Ghazanfari, Seyed Ali Reza Talebpour Shirazi Fard, "Distinguishing Polynomials of
   Graphs", arXiv:2403.19264v1, https://arxiv.org/abs/2403.19264v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19264.CycleAut
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distinguishing Polynomials of Cycles

Formalizes the remainder of Section 2 (Lemmas 2.6–2.7, Theorem 2.8, Corollary 2.9, Example 2.10)
and the Section 4 remark on the root multiplicity of $0$ for $C_{p^2}$ in Shirdareh Haghighi,
Ghazanfari, and Talebpour Shirazi Fard, *Distinguishing Polynomials of Graphs*
(`arXiv:2403.19264`):

* Prime-factorization divisor $n_{\mathcal{A}}$ and its $\gcd$ characterization.
* Inclusion-exclusion in $\mathbb{Z}$ for counting complement of a finite union.
* Lemma 2.6: $|\mathcal{N}_{n,k}| = k^n - \sum_{\mathcal{A}} (-1)^{|\mathcal{A}|}
  k^{n_{\mathcal{A}}}$.
* Lemma 2.7: $|\mathcal{M}_{n,k}| = \frac{n}{2} \sum_{\mathcal{A}} (-1)^{|\mathcal{A}|}
  (k^{\lceil (n_{\mathcal{A}}+1)/2 \rceil} + k^{\lfloor (n_{\mathcal{A}}+1)/2 \rfloor})$.
* Theorem 2.8: explicit distinguishing polynomials $\mathfrak{D}_{C_n}(X)$ for odd and even
  $n \ge 3$.
* Corollary 2.9 ($\mathfrak{D}_{C_p}$ and $\mathfrak{D}_{C_{p^2}}$ for odd prime $p$) and
  Example 2.10 ($\mathfrak{D}_{C_4}$ and $\mathfrak{D}_{C_6}$).
* Section 4 remark: $C_n$ is vertex-transitive ($1$ orbit), yet the multiplicity of $0$ as a root
  of $\mathfrak{D}_{C_{p^2}}(X)$ equals $(p + 1)/2 > 1$ and is arbitrarily large.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_19264

open Polynomial SimpleGraph

/-! ### Prime-Factorization Divisor $n_{\mathcal{A}}$ -/

/-- For a natural number `n` and a finset `A` of prime factors of `n`, the divisor
$n_{\mathcal{A}} = n / \prod_{p \in \mathcal{A}} p$. -/
def nSubsetDivisor (n : ℕ) (A : Finset ℕ) : ℕ :=
  n / A.prod id

/-- Definitional expansion of `nSubsetDivisor`. -/
lemma nSubsetDivisor_def (n : ℕ) (A : Finset ℕ) :
    nSubsetDivisor n A = n / A.prod id := by
  unfold nSubsetDivisor; rfl

@[simp] lemma nSubsetDivisor_empty (n : ℕ) : nSubsetDivisor n ∅ = n := by
  rw [nSubsetDivisor_def, Finset.prod_empty, Nat.div_one]

@[simp] lemma nSubsetDivisor_singleton (n p : ℕ) : nSubsetDivisor n {p} = n / p := by
  rw [nSubsetDivisor_def, Finset.prod_singleton, id_eq]

private lemma prod_pos_of_subset_primeFactors {n : ℕ} {A : Finset ℕ} (hA : A ⊆ n.primeFactors) :
    0 < A.prod id :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (hA hp)).pos

private lemma primePow_prod_mul_prod_eq {n : ℕ} (hn : n ≠ 0) {A : Finset ℕ}
    (hA : A ⊆ n.primeFactors) :
    (∏ p ∈ n.primeFactors \ A, p ^ n.factorization p) *
        (∏ p ∈ A, p ^ (n.factorization p - 1)) * A.prod id = n := by
  have hfac : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hsplit : (∏ p ∈ n.primeFactors \ A, p ^ n.factorization p) *
      (∏ p ∈ A, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hA, hfac]
  have hA_prod : ∏ p ∈ A, p ^ n.factorization p =
      (∏ p ∈ A, p ^ (n.factorization p - 1)) * A.prod id := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpos : 0 < n.factorization p := by
      have hmem : p ∈ n.factorization.support := by rw [Nat.support_factorization]; exact hA hp
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    rw [id_eq, ← pow_succ, Nat.sub_add_cancel hpos]
  rw [mul_assoc, ← hA_prod, hsplit]

/-- Explicit prime-power formula for $n_{\mathcal{A}}$: for `n ≠ 0` and `A ⊆ n.primeFactors`,
$n_{\mathcal{A}} = (\prod_{p \in \mathrm{pf}(n) \setminus \mathcal{A}} p^{v_p(n)})
(\prod_{p \in \mathcal{A}} p^{v_p(n) - 1})$. -/
theorem nSubsetDivisor_eq_primePow_prod {n : ℕ} (hn : n ≠ 0) {A : Finset ℕ}
    (hA : A ⊆ n.primeFactors) :
    nSubsetDivisor n A =
      (∏ p ∈ n.primeFactors \ A, p ^ (n.factorization p)) *
        (∏ p ∈ A, p ^ (n.factorization p - 1)) := by
  rw [nSubsetDivisor_def]
  conv_lhs => rw [← primePow_prod_mul_prod_eq hn hA]
  exact Nat.mul_div_cancel _ (prod_pos_of_subset_primeFactors hA)

/-- For `A ⊆ n.primeFactors`, `A.prod id` divides `n`. -/
theorem prod_dvd_of_subset_primeFactors {n : ℕ} {A : Finset ℕ} (hA : A ⊆ n.primeFactors) :
    A.prod id ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · exact ⟨_, (primePow_prod_mul_prod_eq hn hA).symm.trans (mul_comm _ _)⟩

/-- For `A ⊆ n.primeFactors`, `nSubsetDivisor n A * A.prod id = n`. -/
theorem nSubsetDivisor_mul_prod {n : ℕ} {A : Finset ℕ} (hA : A ⊆ n.primeFactors) :
    nSubsetDivisor n A * A.prod id = n := by
  rw [nSubsetDivisor_def]
  exact Nat.div_mul_cancel (prod_dvd_of_subset_primeFactors hA)

/-- For `A ⊆ n.primeFactors`, `nSubsetDivisor n A` divides `n`. -/
theorem nSubsetDivisor_dvd {n : ℕ} {A : Finset ℕ} (hA : A ⊆ n.primeFactors) :
    nSubsetDivisor n A ∣ n :=
  ⟨A.prod id, (nSubsetDivisor_mul_prod hA).symm⟩

/-- For `0 < n` and `A ⊆ n.primeFactors`, `0 < nSubsetDivisor n A`. -/
theorem nSubsetDivisor_pos {n : ℕ} (hn : 0 < n) {A : Finset ℕ} (hA : A ⊆ n.primeFactors) :
    0 < nSubsetDivisor n A :=
  Nat.pos_of_dvd_of_pos (nSubsetDivisor_dvd hA) hn

/-- If `n` is odd and `A ⊆ n.primeFactors`, then `nSubsetDivisor n A` is odd. -/
theorem odd_nSubsetDivisor {n : ℕ} (hodd : Odd n) {A : Finset ℕ} (hA : A ⊆ n.primeFactors) :
    Odd (nSubsetDivisor n A) :=
  hodd.of_dvd_nat (nSubsetDivisor_dvd hA)

/-- For `n ≠ 0` and nonempty `A ⊆ n.primeFactors`,
$n_{\mathcal{A}} = \gcd\{n / p : p \in \mathcal{A}\}$. -/
theorem nSubsetDivisor_eq_gcd {n : ℕ} (hn : n ≠ 0) {A : Finset ℕ} (hA : A ⊆ n.primeFactors)
    (hAne : A.Nonempty) :
    nSubsetDivisor n A = A.gcd (fun p ↦ n / p) := by
  apply Nat.dvd_antisymm
  · refine Finset.dvd_gcd fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hA hp)
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors (hA hp)
    have hmul : nSubsetDivisor n A * (A.erase p).prod id * p = n / p * p := by
      calc nSubsetDivisor n A * (A.erase p).prod id * p
          = nSubsetDivisor n A * (p * (A.erase p).prod id) := by ring
        _ = nSubsetDivisor n A * A.prod id := by rw [← Finset.mul_prod_erase A id hp]; rfl
        _ = n := nSubsetDivisor_mul_prod hA
        _ = n / p * p := (Nat.div_mul_cancel hp_dvd).symm
    exact ⟨(A.erase p).prod id, (Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul).symm⟩
  · set g := A.gcd (fun p ↦ n / p)
    obtain ⟨p₀, hp₀⟩ := hAne
    have hg_dvd_n : g ∣ n :=
      dvd_trans (Finset.gcd_dvd hp₀) (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors (hA hp₀)))
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_n (Nat.pos_of_ne_zero hn)
    have hp_dvd_quot : ∀ p ∈ A, id p ∣ n / g := fun p hp ↦ by
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors (hA hp)
      have hgp : g * p ∣ g * (n / g) := by
        rw [Nat.mul_div_cancel' hg_dvd_n, ← Nat.div_mul_cancel hp_dvd]
        exact mul_dvd_mul_right (Finset.gcd_dvd hp) p
      exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hgp
    have hprod_dvd : ∀ B : Finset ℕ, B ⊆ A → B.prod id ∣ n / g := by
      intro B
      induction B using Finset.induction_on with
      | empty => intro _; exact one_dvd _
      | @insert p B hpB ih =>
        intro hBA
        rw [Finset.prod_insert hpB]
        have hp_prime : p.Prime :=
          Nat.prime_of_mem_primeFactors (hA (hBA (Finset.mem_insert_self p B)))
        have hcop : Nat.Coprime p (B.prod id) :=
          Nat.Coprime.prod_right fun q hq ↦
            (Nat.coprime_primes hp_prime
              (Nat.prime_of_mem_primeFactors (hA (hBA (Finset.mem_insert_of_mem hq))))).mpr
              (fun heq ↦ hpB (heq ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd (hp_dvd_quot p (hBA (Finset.mem_insert_self p B)))
          (ih (Finset.Subset.trans (Finset.subset_insert p B) hBA))
    have hg_mul : g * A.prod id ∣ nSubsetDivisor n A * A.prod id := by
      rw [nSubsetDivisor_mul_prod hA, ← Nat.mul_div_cancel' hg_dvd_n]
      exact mul_dvd_mul_left g (hprod_dvd A (Finset.Subset.refl A))
    exact (Nat.mul_dvd_mul_iff_right (prod_pos_of_subset_primeFactors hA)).mp hg_mul

private lemma nSubsetDivisor_insert_eq_gcd {n p : ℕ} (hn : n ≠ 0) {B : Finset ℕ}
    (hB : B ⊆ n.primeFactors) (hp : p ∈ n.primeFactors) :
    nSubsetDivisor n (insert p B) = Nat.gcd (n / p) (nSubsetDivisor n B) := by
  have hins : insert p B ⊆ n.primeFactors := Finset.insert_subset_iff.mpr ⟨hp, hB⟩
  rw [nSubsetDivisor_eq_gcd hn hins (Finset.insert_nonempty p B), Finset.gcd_insert]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp only [Finset.gcd_empty, nSubsetDivisor_empty, gcd_zero_right, normalize_eq]
    exact (Nat.gcd_eq_left (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))).symm
  · rw [nSubsetDivisor_eq_gcd hn hB hBne]; rfl

/-! ### Inclusion-Exclusion Principle in $\mathbb{Z}$ -/

/-- Inclusion-exclusion principle in $\mathbb{Z}$: for a finite ambient set `U` and a finite
family `S : ι → Finset α` indexed by `I`,
$|U \setminus \bigcup_{i \in I} S_i| =
\sum_{A \subseteq I} (-1)^{|A|} |\{x \in U : \forall i \in A, x \in S_i\}|$. -/
theorem card_sdiff_biUnion_int {α ι : Type*} [DecidableEq α]
    (U : Finset α) (I : Finset ι) (S : ι → Finset α) :
    ((U \ I.biUnion S).card : ℤ) =
      ∑ A ∈ I.powerset, (-1 : ℤ) ^ A.card *
        ((U.filter fun x ↦ ∀ i ∈ A, x ∈ S i).card : ℤ) := by
  classical
  have hpoint : ∀ x : α,
      (if x ∉ I.biUnion S then (1 : ℤ) else 0) =
        ∏ i ∈ I, (1 + if x ∈ S i then (-1 : ℤ) else 0) := by
    intro x
    by_cases hx : x ∈ I.biUnion S
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd hx h]
      obtain ⟨i, hiI, hiS⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.prod_eq_zero hiI (by rw [ite_eq_left_iff.mpr fun h ↦ absurd hiS h]; ring)).symm
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      refine (Finset.prod_eq_one fun i hiI ↦ ?_).symm
      have hxi : x ∉ S i := fun h ↦ hx (Finset.mem_biUnion.mpr ⟨i, hiI, h⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxi, add_zero]
  have hsdiff : ((U \ I.biUnion S).card : ℤ) =
      ∑ x ∈ U, if x ∉ I.biUnion S then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole, Finset.sdiff_eq_filter]
  rw [hsdiff]
  simp_rw [hpoint, Finset.prod_one_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hprod : ∀ x : α,
      (∏ i ∈ A, if x ∈ S i then (-1 : ℤ) else 0) =
        if (∀ i ∈ A, x ∈ S i) then (-1 : ℤ) ^ A.card else 0 := by
    intro x
    by_cases h : ∀ i ∈ A, x ∈ S i
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
        Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (h i hi) hc,
        Finset.prod_const]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      push Not at h
      obtain ⟨i, hiA, hxi⟩ := h
      exact Finset.prod_eq_zero hiA (ite_eq_right_iff.mpr fun hc ↦ absurd hc hxi)
  simp_rw [hprod]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Segment-Generated Colorings and Lemma 2.6 -/

private lemma isGeneratedBySegment_self {n : ℕ} {C : Type*} (c : Fin n → C) :
    IsGeneratedBySegment n c :=
  isGeneratedBySegment_iff.mpr fun x y hxy ↦ by
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hxy
    exact congrArg c (Fin.ext hxy)

private lemma forall_isGeneratedBySegment_iff {n : ℕ} (hn : n ≠ 0) {C : Type*}
    {A : Finset ℕ} (hA : A ⊆ n.primeFactors) (c : Fin n → C) :
    (∀ p ∈ A, IsGeneratedBySegment (n / p) c) ↔
      IsGeneratedBySegment (nSubsetDivisor n A) c := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, nSubsetDivisor_empty,
      true_iff]
    exact isGeneratedBySegment_self c
  | @insert p B hpB ih =>
    have hp : p ∈ n.primeFactors := hA (Finset.mem_insert_self p B)
    have hB : B ⊆ n.primeFactors :=
      Finset.Subset.trans (Finset.subset_insert p B) hA
    rw [Finset.forall_mem_insert, ih hB, nSubsetDivisor_insert_eq_gcd hn hB hp]
    exact isGeneratedBySegment_gcd_iff
      (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)) (nSubsetDivisor_dvd hB)

private lemma cycleRotColorings_eq_biUnion {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    cycleRotColorings hn k = n.primeFactors.biUnion fun p ↦ segmentColorings n (n / p) k := by
  ext c
  rw [mem_cycleRotColorings_iff_exists_proper_dvd hn, Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hdn, hlt, hc⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
    set m := n / d
    have hdm : d * m = n := Nat.mul_div_cancel' hdn
    have hm1 : m ≠ 1 := fun hm ↦ by rw [hm, mul_one] at hdm; omega
    set p := m.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hm1
    have hp_dvd_m : p ∣ m := Nat.minFac_dvd m
    have hp_dvd_n : p ∣ n := dvd_trans hp_dvd_m (by rw [← hdm]; exact dvd_mul_left m d)
    have hd_dvd : d ∣ n / p := by
      obtain ⟨r, hr⟩ := hp_dvd_m
      refine ⟨r, ?_⟩
      have hmul : (n / p) * p = (d * r) * p := by
        rw [Nat.div_mul_cancel hp_dvd_n, ← hdm, hr]; ring
      exact Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_n, by omega⟩,
      mem_segmentColorings_iff.mpr (isGeneratedBySegment_of_dvd hd_dvd hc)⟩
  · rintro ⟨p, hp, hc⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    exact ⟨n / p, Nat.div_dvd_of_dvd hp_dvd,
      Nat.div_lt_self (by omega) hp_prime.one_lt, mem_segmentColorings_iff.mp hc⟩

/-- Lemma 2.6: For `3 ≤ n` and `k : ℕ`, the number of $k$-colorings of $C_n$ supporting a
non-identity rotation is
$|\mathcal{N}_{n,k}| = k^n - \sum_{\mathcal{A} \subseteq \mathrm{pf}(n)} (-1)^{|\mathcal{A}|}
k^{n_{\mathcal{A}}}$. -/
theorem card_cycleRotColorings {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    ((cycleRotColorings hn k).card : ℤ) =
      (k : ℤ) ^ n -
        ∑ A ∈ n.primeFactors.powerset, (-1 : ℤ) ^ A.card * (k : ℤ) ^ (nSubsetDivisor n A) := by
  classical
  have hie := card_sdiff_biUnion_int (Finset.univ : Finset (Fin n → Fin k)) n.primeFactors
    (fun p ↦ segmentColorings n (n / p) k)
  rw [← cycleRotColorings_eq_biUnion hn k] at hie
  have hsum :
      (∑ A ∈ n.primeFactors.powerset, (-1 : ℤ) ^ A.card *
        (((Finset.univ : Finset (Fin n → Fin k)).filter
          fun c ↦ ∀ p ∈ A, c ∈ segmentColorings n (n / p) k).card : ℤ)) =
      ∑ A ∈ n.primeFactors.powerset, (-1 : ℤ) ^ A.card * (k : ℤ) ^ (nSubsetDivisor n A) := by
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hAsub : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
    have hfilt : ((Finset.univ : Finset (Fin n → Fin k)).filter
        fun c ↦ ∀ p ∈ A, c ∈ segmentColorings n (n / p) k) =
        segmentColorings n (nSubsetDivisor n A) k := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_segmentColorings_iff]
      exact forall_isGeneratedBySegment_iff (by omega) hAsub c
    rw [hfilt, card_segmentColorings (by omega) (nSubsetDivisor_dvd hAsub), Nat.cast_pow]
  rw [hsum] at hie
  have hadd : (Finset.univ \ cycleRotColorings hn k).card + (cycleRotColorings hn k).card =
      k ^ n := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp
  have haddZ : ((Finset.univ \ cycleRotColorings hn k).card : ℤ) +
      ((cycleRotColorings hn k).card : ℤ) = (k : ℤ) ^ n := by
    exact_mod_cast hadd
  linarith

/-! ### Lemma 2.7: Counting Colorings Supporting Exactly One Reflection -/

/-- The finset of $k$-colorings of `cycleGraph n` supporting `φ` and no other reflection of
`cycleGraph n`. -/
def cycleOnlyReflColorings {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (φ : cycleGraph n ≃g cycleGraph n) :
    Finset (Fin n → Fin k) := by
  classical
  exact (Finset.univ : Finset (Fin n → Fin k)).filter fun c ↦
    SupportsAut (cycleGraph n) c φ ∧
      ∀ φ' : cycleGraph n ≃g cycleGraph n,
        IsCycleReflection hn φ' → SupportsAut (cycleGraph n) c φ' → φ' = φ

@[simp] lemma mem_cycleOnlyReflColorings_iff {n : ℕ} (hn : 3 ≤ n) {k : ℕ}
    {φ : cycleGraph n ≃g cycleGraph n} {c : Fin n → Fin k} :
    c ∈ cycleOnlyReflColorings hn k φ ↔
      SupportsAut (cycleGraph n) c φ ∧
        ∀ φ' : cycleGraph n ≃g cycleGraph n,
          IsCycleReflection hn φ' → SupportsAut (cycleGraph n) c φ' → φ' = φ := by
  unfold cycleOnlyReflColorings
  classical
  simp

private lemma cycleOnlyReflColorings_eq_sdiff {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    {φ : cycleGraph n ≃g cycleGraph n} (hφ : IsCycleReflection hn φ) :
    cycleOnlyReflColorings hn k φ =
      segmentColoringsSupporting n n k φ \
        n.primeFactors.biUnion (fun p ↦ segmentColorings n (n / p) k) := by
  ext c
  rw [mem_cycleOnlyReflColorings_iff, Finset.mem_sdiff, mem_segmentColoringsSupporting_iff,
    ← cycleRotColorings_eq_biUnion hn k]
  constructor
  · rintro ⟨hsφ, huniq⟩
    refine ⟨⟨isGeneratedBySegment_self c, hsφ⟩, fun hrot ↦ ?_⟩
    obtain ⟨ρ, hρ, hsρ⟩ := (mem_cycleRotColorings_iff hn).mp hrot
    obtain ⟨φ', hne, hφ', hsφ'⟩ :=
      cycleGraph_supports_two_reflections_of_rotation_and_reflection hn c hρ hφ hsρ hsφ
    exact hne (huniq φ' hφ' hsφ')
  · rintro ⟨⟨_, hsφ⟩, hnotrot⟩
    refine ⟨hsφ, fun φ' hφ' hsφ' ↦ ?_⟩
    by_contra hne
    obtain ⟨ρ, hρ, hsρ⟩ :=
      cycleGraph_supports_rotation_of_two_reflections hn c hφ' hφ hne hsφ' hsφ
    exact hnotrot ((mem_cycleRotColorings_iff hn).mpr ⟨ρ, hρ, hsρ⟩)

private lemma card_cycleOnlyReflColorings_eq_sum {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    {φ : cycleGraph n ≃g cycleGraph n} (hφ : IsCycleReflection hn φ) :
    ((cycleOnlyReflColorings hn k φ).card : ℤ) =
      ∑ A ∈ n.primeFactors.powerset, (-1 : ℤ) ^ A.card *
        ((segmentColoringsSupporting n (nSubsetDivisor n A) k φ).card : ℤ) := by
  classical
  rw [cycleOnlyReflColorings_eq_sdiff hn k hφ,
    card_sdiff_biUnion_int (segmentColoringsSupporting n n k φ) n.primeFactors
      (fun p ↦ segmentColorings n (n / p) k)]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAsub : A ⊆ n.primeFactors := Finset.mem_powerset.mp hA
  have hfilt : ((segmentColoringsSupporting n n k φ).filter
      fun c ↦ ∀ p ∈ A, c ∈ segmentColorings n (n / p) k) =
      segmentColoringsSupporting n (nSubsetDivisor n A) k φ := by
    ext c
    simp only [Finset.mem_filter, mem_segmentColoringsSupporting_iff, mem_segmentColorings_iff]
    rw [forall_isGeneratedBySegment_iff (by omega) hAsub c]
    exact ⟨fun ⟨⟨_, hs⟩, hg⟩ ↦ ⟨hg, hs⟩, fun ⟨hg, hs⟩ ↦ ⟨⟨isGeneratedBySegment_self c, hs⟩, hg⟩⟩
  rw [hfilt]

/-- Lemma 2.7 (vertex-reflection count): for `3 ≤ n`, `i : ZMod n`, and `k : ℕ`, the number of
$k$-colorings of $C_n$ supporting $\rho_i$ and no other reflection is
$\sum_{\mathcal{A} \subseteq \mathrm{pf}(n)} (-1)^{|\mathcal{A}|}
k^{\lfloor n_{\mathcal{A}} / 2 \rfloor + 1}$. -/
theorem card_onlyVertexReflection {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) (k : ℕ) :
    ((cycleOnlyReflColorings hn k (vertexReflection hn i)).card : ℤ) =
      ∑ A ∈ n.primeFactors.powerset,
        (-1 : ℤ) ^ A.card * (k : ℤ) ^ (nSubsetDivisor n A / 2 + 1) := by
  rw [card_cycleOnlyReflColorings_eq_sum hn k (isCycleReflection_vertexReflection hn i)]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [card_segmentColorings_vertexReflection hn (nSubsetDivisor_dvd (Finset.mem_powerset.mp hA)) i,
    Nat.cast_pow]

/-- Lemma 2.7 (edge-reflection count): for `3 ≤ n`, `i : ZMod n`, and `k : ℕ`, the number of
$k$-colorings of $C_n$ supporting $\rho_{i,i+1}$ and no other reflection is
$\sum_{\mathcal{A} \subseteq \mathrm{pf}(n)} (-1)^{|\mathcal{A}|}
k^{\lfloor (n_{\mathcal{A}} + 1) / 2 \rfloor}$. -/
theorem card_onlyEdgeReflection {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) (k : ℕ) :
    ((cycleOnlyReflColorings hn k (edgeReflection hn i)).card : ℤ) =
      ∑ A ∈ n.primeFactors.powerset,
        (-1 : ℤ) ^ A.card * (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2) := by
  rw [card_cycleOnlyReflColorings_eq_sum hn k (isCycleReflection_edgeReflection hn i)]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [card_segmentColorings_edgeReflection hn (nSubsetDivisor_dvd (Finset.mem_powerset.mp hA)) i,
    Nat.cast_pow]

private lemma card_cycleOneReflColorings_eq_sum {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    (cycleOneReflColorings hn k).card =
      ∑ φ ∈ cycleReflections hn, (cycleOnlyReflColorings hn k φ).card := by
  classical
  have hunion : cycleOneReflColorings hn k =
      (cycleReflections hn).biUnion (cycleOnlyReflColorings hn k) := by
    ext c
    rw [mem_cycleOneReflColorings_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨φ, ⟨hφ, hsφ⟩, huniq⟩
      exact ⟨φ, (mem_cycleReflections_iff hn).mpr hφ,
        (mem_cycleOnlyReflColorings_iff hn).mpr ⟨hsφ, fun φ' hφ' hsφ' ↦ huniq φ' ⟨hφ', hsφ'⟩⟩⟩
    · rintro ⟨φ, hφmem, hc⟩
      obtain ⟨hsφ, huniq⟩ := (mem_cycleOnlyReflColorings_iff hn).mp hc
      exact ⟨φ, ⟨(mem_cycleReflections_iff hn).mp hφmem, hsφ⟩,
        fun φ' ⟨hφ', hsφ'⟩ ↦ huniq φ' hφ' hsφ'⟩
  have hdisj : Set.PairwiseDisjoint (cycleReflections hn : Set (cycleGraph n ≃g cycleGraph n))
      (cycleOnlyReflColorings hn k) := fun φ₁ _ φ₂ hφ₂ hne ↦ by
    change Disjoint (cycleOnlyReflColorings hn k φ₁) (cycleOnlyReflColorings hn k φ₂)
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    have h1 := ((mem_cycleOnlyReflColorings_iff hn).mp hc₁).2 φ₂
      ((mem_cycleReflections_iff hn).mp hφ₂) ((mem_cycleOnlyReflColorings_iff hn).mp hc₂).1
    exact hne h1.symm
  rw [hunion, Finset.card_biUnion hdisj]

/-- Odd-$n$ specialization of Lemma 2.7: for odd `n ≥ 3`,
$|\mathcal{M}_{n,k}| = n \sum_{\mathcal{A} \subseteq \mathrm{pf}(n)} (-1)^{|\mathcal{A}|}
k^{(n_{\mathcal{A}} + 1) / 2}$. -/
theorem card_cycleOneReflColorings_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (k : ℕ) :
    ((cycleOneReflColorings hn k).card : ℤ) =
      (n : ℤ) * ∑ A ∈ n.primeFactors.powerset,
        (-1 : ℤ) ^ A.card * (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2) := by
  rw [card_cycleOneReflColorings_eq_sum hn k,
    ← vertexReflections_eq_cycleReflections_of_odd hn hodd, Nat.cast_sum]
  have hconst : ∀ φ ∈ vertexReflections hn,
      ((cycleOnlyReflColorings hn k φ).card : ℤ) =
        ∑ A ∈ n.primeFactors.powerset,
          (-1 : ℤ) ^ A.card * (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2) := by
    intro φ hφ
    obtain ⟨i, rfl⟩ := (mem_vertexReflections_iff hn).mp hφ
    rw [card_onlyVertexReflection hn i k]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    obtain ⟨m, hm⟩ := odd_nSubsetDivisor hodd (Finset.mem_powerset.mp hA)
    rw [hm, show (2 * m + 1) / 2 + 1 = (2 * m + 1 + 1) / 2 by omega]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_vertexReflections_of_odd hn hodd,
    nsmul_eq_mul]

/-- Even-$n$ specialization of Lemma 2.7: for even `n ≥ 3`,
$|\mathcal{M}_{n,k}| = \frac{n}{2} \sum_{\mathcal{A} \subseteq \mathrm{pf}(n)}
(-1)^{|\mathcal{A}|} (k^{\lfloor n_{\mathcal{A}}/2 \rfloor + 1} +
k^{\lfloor (n_{\mathcal{A}}+1)/2 \rfloor})$. -/
theorem card_cycleOneReflColorings_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (k : ℕ) :
    ((cycleOneReflColorings hn k).card : ℤ) =
      ((n / 2 : ℕ) : ℤ) * ∑ A ∈ n.primeFactors.powerset,
        (-1 : ℤ) ^ A.card *
          ((k : ℤ) ^ (nSubsetDivisor n A / 2 + 1) + (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2)) := by
  rw [card_cycleOneReflColorings_eq_sum hn k, cycleReflections_eq_disjUnion_of_even hn heven,
    Finset.sum_disjUnion, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hv : ∀ φ ∈ vertexReflections hn,
      ((cycleOnlyReflColorings hn k φ).card : ℤ) =
        ∑ A ∈ n.primeFactors.powerset,
          (-1 : ℤ) ^ A.card * (k : ℤ) ^ (nSubsetDivisor n A / 2 + 1) := by
    intro φ hφ
    obtain ⟨i, rfl⟩ := (mem_vertexReflections_iff hn).mp hφ
    exact card_onlyVertexReflection hn i k
  have he : ∀ φ ∈ edgeReflections hn,
      ((cycleOnlyReflColorings hn k φ).card : ℤ) =
        ∑ A ∈ n.primeFactors.powerset,
          (-1 : ℤ) ^ A.card * (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2) := by
    intro φ hφ
    obtain ⟨i, rfl⟩ := (mem_edgeReflections_iff hn).mp hφ
    exact card_onlyEdgeReflection hn i k
  rw [Finset.sum_congr rfl hv, Finset.sum_congr rfl he, Finset.sum_const, Finset.sum_const,
    card_vertexReflections_of_even hn heven, card_edgeReflections_of_even hn heven,
    nsmul_eq_mul, nsmul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun A _ ↦ by ring

/-- Lemma 2.7 (integer form): for `3 ≤ n` and `k : ℕ`,
$2 |\mathcal{M}_{n,k}| = n \sum_{\mathcal{A} \subseteq \mathrm{pf}(n)} (-1)^{|\mathcal{A}|}
(k^{\lfloor n_{\mathcal{A}}/2 \rfloor + 1} + k^{\lfloor (n_{\mathcal{A}}+1)/2 \rfloor})$. -/
theorem two_mul_card_cycleOneReflColorings {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    2 * ((cycleOneReflColorings hn k).card : ℤ) =
      (n : ℤ) * ∑ A ∈ n.primeFactors.powerset,
        (-1 : ℤ) ^ A.card *
          ((k : ℤ) ^ (nSubsetDivisor n A / 2 + 1) + (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2)) := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [card_cycleOneReflColorings_even hn heven k, ← mul_assoc]
    have h2n : (2 : ℤ) * ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by
      obtain ⟨m, rfl⟩ := heven
      exact_mod_cast (show 2 * ((m + m) / 2) = m + m by omega)
    rw [h2n]
  · rw [card_cycleOneReflColorings_odd hn hodd k]
    rw [show (2 : ℤ) * ((n : ℤ) * ∑ A ∈ n.primeFactors.powerset,
        (-1 : ℤ) ^ A.card * (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2)) =
      (n : ℤ) * ∑ A ∈ n.primeFactors.powerset,
        2 * ((-1 : ℤ) ^ A.card * (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2)) by
      rw [← Finset.mul_sum]; ring]
    congr 1
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    obtain ⟨m, hm⟩ := odd_nSubsetDivisor hodd (Finset.mem_powerset.mp hA)
    rw [hm, show (2 * m + 1) / 2 + 1 = (2 * m + 1 + 1) / 2 by omega]
    ring

/-- Lemma 2.7 (rational form): for `3 ≤ n` and `k : ℕ`,
$|\mathcal{M}_{n,k}| = \frac{n}{2} \sum_{\mathcal{A} \subseteq \mathrm{pf}(n)}
(-1)^{|\mathcal{A}|} (k^{\lceil (n_{\mathcal{A}}+1)/2 \rceil} +
k^{\lfloor (n_{\mathcal{A}}+1)/2 \rfloor})$. -/
theorem card_cycleOneReflColorings_rat {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    ((cycleOneReflColorings hn k).card : ℚ) =
      ((n : ℚ) / 2) * ∑ A ∈ n.primeFactors.powerset,
        (-1 : ℚ) ^ A.card *
          ((k : ℚ) ^ (nSubsetDivisor n A / 2 + 1) + (k : ℚ) ^ ((nSubsetDivisor n A + 1) / 2)) := by
  have hZ := congrArg (Int.cast (R := ℚ)) (two_mul_card_cycleOneReflColorings hn k)
  push_cast at hZ
  linarith

/-! ### Theorem 2.8: Distinguishing Polynomials of Cycles -/

/-- Theorem 2.8(i): For odd `n ≥ 3`,
$\mathfrak{D}_{C_n}(X) = \sum_{\mathcal{A} \subseteq \mathrm{pf}(n)} (-1)^{|\mathcal{A}|}
(X^{n_{\mathcal{A}}} - n X^{(n_{\mathcal{A}} + 1)/2})$. -/
theorem distinguishingPoly_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    distinguishingPoly (cycleGraph n) =
      ∑ A ∈ n.primeFactors.powerset,
        (-1 : ℤ) ^ A.card •
          (Polynomial.X ^ (nSubsetDivisor n A) -
            (n : ℤ) • Polynomial.X ^ ((nSubsetDivisor n A + 1) / 2)) := by
  refine (eq_distinguishingPoly_of_eval_nat (cycleGraph n) _ fun k ↦ ?_).symm
  rw [distinguishingCount_cycleGraph_eq hn k, card_cycleOneReflColorings_odd hn hodd k,
    card_cycleRotColorings hn k]
  change (Polynomial.evalRingHom (k : ℤ)) _ = _
  rw [map_sum]
  rw [show (k : ℤ) ^ n - (n : ℤ) * ∑ A ∈ n.primeFactors.powerset,
        (-1 : ℤ) ^ A.card * (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2) -
        ((k : ℤ) ^ n - ∑ A ∈ n.primeFactors.powerset,
          (-1 : ℤ) ^ A.card * (k : ℤ) ^ (nSubsetDivisor n A)) =
      (∑ A ∈ n.primeFactors.powerset, (-1 : ℤ) ^ A.card * (k : ℤ) ^ (nSubsetDivisor n A)) -
        (n : ℤ) * ∑ A ∈ n.primeFactors.powerset,
          (-1 : ℤ) ^ A.card * (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2) by ring]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_smul,
    Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, zsmul_eq_mul, zsmul_eq_mul]
  simp only [Int.cast_id]
  ring

/-- Theorem 2.8(ii): For even `n ≥ 3`,
$\mathfrak{D}_{C_n}(X) = \sum_{\mathcal{A} \subseteq \mathrm{pf}(n)} (-1)^{|\mathcal{A}|}
(X^{n_{\mathcal{A}}} - \frac{n}{2} X^{\lfloor n_{\mathcal{A}}/2 \rfloor + 1} -
\frac{n}{2} X^{\lfloor (n_{\mathcal{A}}+1)/2 \rfloor})$. -/
theorem distinguishingPoly_cycleGraph_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    distinguishingPoly (cycleGraph n) =
      ∑ A ∈ n.primeFactors.powerset,
        (-1 : ℤ) ^ A.card •
          (Polynomial.X ^ (nSubsetDivisor n A) -
            ((n / 2 : ℕ) : ℤ) • Polynomial.X ^ (nSubsetDivisor n A / 2 + 1) -
            ((n / 2 : ℕ) : ℤ) • Polynomial.X ^ ((nSubsetDivisor n A + 1) / 2)) := by
  refine (eq_distinguishingPoly_of_eval_nat (cycleGraph n) _ fun k ↦ ?_).symm
  rw [distinguishingCount_cycleGraph_eq hn k, card_cycleOneReflColorings_even hn heven k,
    card_cycleRotColorings hn k]
  change (Polynomial.evalRingHom (k : ℤ)) _ = _
  rw [map_sum]
  rw [show (k : ℤ) ^ n - ((n / 2 : ℕ) : ℤ) * ∑ A ∈ n.primeFactors.powerset,
        (-1 : ℤ) ^ A.card *
          ((k : ℤ) ^ (nSubsetDivisor n A / 2 + 1) + (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2)) -
        ((k : ℤ) ^ n - ∑ A ∈ n.primeFactors.powerset,
          (-1 : ℤ) ^ A.card * (k : ℤ) ^ (nSubsetDivisor n A)) =
      (∑ A ∈ n.primeFactors.powerset, (-1 : ℤ) ^ A.card * (k : ℤ) ^ (nSubsetDivisor n A)) -
        ((n / 2 : ℕ) : ℤ) * ∑ A ∈ n.primeFactors.powerset,
          (-1 : ℤ) ^ A.card *
            ((k : ℤ) ^ (nSubsetDivisor n A / 2 + 1) +
              (k : ℤ) ^ ((nSubsetDivisor n A + 1) / 2)) by ring]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, Polynomial.eval_sub, Polynomial.eval_sub,
    Polynomial.eval_smul, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_pow,
    Polynomial.eval_pow, Polynomial.eval_X, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
  simp only [Int.cast_id]
  ring

/-! ### Corollary 2.9 and Example 2.10 -/

private lemma three_le_of_prime_odd {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  have hne2 : p ≠ 2 := by rintro rfl; obtain ⟨m, hm⟩ := hodd; omega
  omega

/-- Corollary 2.9(a): For any odd prime $p$,
$\mathfrak{D}_{C_p}(X) = X^p - p X^{(p + 1)/2} + (p - 1) X$. -/
theorem distinguishingPoly_cycleGraph_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    distinguishingPoly (cycleGraph p) =
      Polynomial.X ^ p - (p : ℤ) • Polynomial.X ^ ((p + 1) / 2) +
        ((p : ℤ) - 1) • Polynomial.X := by
  have h3 : 3 ≤ p := three_le_of_prime_odd hp hodd
  rw [distinguishingPoly_cycleGraph_odd h3 hodd, hp.primeFactors]
  have hpow : ({p} : Finset ℕ).powerset = {∅, {p}} := by
    ext A; simp [Finset.subset_singleton_iff]
  rw [hpow, Finset.sum_pair (by simp)]
  simp only [Finset.card_empty, pow_zero, one_smul, nSubsetDivisor_empty,
    Finset.card_singleton, pow_one, neg_smul, nSubsetDivisor_singleton, Nat.div_self hp.pos,
    show (1 + 1) / 2 = 1 by norm_num, pow_one]
  simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_one]
  ring

/-- Corollary 2.9(b): For any odd prime $p$,
$\mathfrak{D}_{C_{p^2}}(X) = X^{p^2} - p^2 X^{(p^2 + 1)/2} - X^p + p^2 X^{(p + 1)/2}$. -/
theorem distinguishingPoly_cycleGraph_prime_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    distinguishingPoly (cycleGraph (p ^ 2)) =
      Polynomial.X ^ (p ^ 2) - ((p ^ 2 : ℕ) : ℤ) • Polynomial.X ^ ((p ^ 2 + 1) / 2) -
        Polynomial.X ^ p + ((p ^ 2 : ℕ) : ℤ) • Polynomial.X ^ ((p + 1) / 2) := by
  have h3 : 3 ≤ p := three_le_of_prime_odd hp hodd
  have h3sq : 3 ≤ p ^ 2 := by nlinarith
  have hoddsq : Odd (p ^ 2) := hodd.pow
  rw [distinguishingPoly_cycleGraph_odd h3sq hoddsq, Nat.primeFactors_pow p (by norm_num),
    hp.primeFactors]
  have hpow : ({p} : Finset ℕ).powerset = {∅, {p}} := by
    ext A; simp [Finset.subset_singleton_iff]
  rw [hpow, Finset.sum_pair (by simp)]
  have hdiv : p ^ 2 / p = p := by rw [sq, Nat.mul_div_cancel _ hp.pos]
  simp only [Finset.card_empty, pow_zero, one_smul, nSubsetDivisor_empty,
    Finset.card_singleton, pow_one, neg_smul, nSubsetDivisor_singleton, hdiv]
  simp only [zsmul_eq_mul]
  ring

/-- Example 2.10(a): $\mathfrak{D}_{C_4}(X) = X^4 - 2 X^3 - X^2 + 2 X$. -/
theorem distinguishingPoly_cycleGraph_four_expanded :
    distinguishingPoly (cycleGraph 4) =
      Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 - Polynomial.X ^ 2 + 2 * Polynomial.X := by
  rw [distinguishingPoly_cycleGraph_even (by norm_num) ⟨2, rfl⟩]
  have hpf : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow 2 (by norm_num),
      Nat.prime_two.primeFactors]
  have hpow : ({2} : Finset ℕ).powerset = {∅, {2}} := by
    ext A; simp [Finset.subset_singleton_iff]
  rw [hpf, hpow, Finset.sum_pair (by simp)]
  norm_num [nSubsetDivisor_empty, nSubsetDivisor_singleton, zsmul_eq_mul]
  ring

/-- Example 2.10(b): $\mathfrak{D}_{C_6}(X) = X^6 - 3 X^4 - 4 X^3 + 8 X^2 - 2 X$. -/
theorem distinguishingPoly_cycleGraph_six :
    distinguishingPoly (cycleGraph 6) =
      Polynomial.X ^ 6 - 3 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 3 +
        8 * Polynomial.X ^ 2 - 2 * Polynomial.X := by
  rw [distinguishingPoly_cycleGraph_even (by norm_num) ⟨3, rfl⟩]
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  have hpow : ({2, 3} : Finset ℕ).powerset = {∅, {2}, {3}, {2, 3}} := by
    ext A
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hA
      by_cases h2 : 2 ∈ A <;> by_cases h3 : 3 ∈ A
      · right; right; right; ext x; constructor
        · intro hx; exact hA hx
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      · right; left; ext x; constructor
        · intro hx
          have h := hA hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · rfl
          · exact absurd hx h3
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact h2
      · right; right; left; ext x; constructor
        · intro hx
          have h := hA hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · exact absurd hx h2
          · rfl
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact h3
      · left; ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        have h := hA hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> contradiction
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  rw [hpf, hpow]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h23 : nSubsetDivisor 6 {2, 3} = 1 := by
    rw [nSubsetDivisor_def, Finset.prod_pair (by norm_num)]; norm_num
  have hcard23 : ({2, 3} : Finset ℕ).card = 2 := Finset.card_pair (by norm_num)
  rw [h23, hcard23]
  norm_num [nSubsetDivisor_empty, nSubsetDivisor_singleton, zsmul_eq_mul]
  ring

/-! ### Section 4 Remark: Vertex Transitivity and Root Multiplicity of $0$ in $C_{p^2}$ -/

/-- For `3 ≤ n`, `cycleGraph n` is vertex-transitive: its automorphism group has exactly `1`
orbit on `Fin n`. -/
theorem card_orbits_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (MulAction.orbitRel.Quotient (cycleGraph n).autPermSubgroup (Fin n)) = 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (MulAction.orbitRel.Quotient (cycleGraph n).autPermSubgroup (Fin n)) :=
    ⟨Quotient.mk _ ⟨0, by omega⟩⟩
  have : Subsingleton (MulAction.orbitRel.Quotient (cycleGraph n).autPermSubgroup (Fin n)) := by
    refine ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦ Quotient.sound ?_⟩
    change MulAction.orbitRel (cycleGraph n).autPermSubgroup (Fin n) x y
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    let k : ZMod n := ZMod.finEquiv n x - ZMod.finEquiv n y
    refine ⟨(cycleGraph n).autMulEquivPermSubgroup (cycleRot n k), ?_⟩
    change ((cycleGraph n).autMulEquivPermSubgroup (cycleRot n k) : Equiv.Perm (Fin n)) y = x
    rw [SimpleGraph.autMulEquivPermSubgroup_apply, cycleRot_apply]
    simp [k]
  exact Nat.card_unique

/-- Section 4 remark: for any odd prime $p$, the multiplicity of $0$ as a root of
$\mathfrak{D}_{C_{p^2}}(X)$ equals $(p + 1) / 2$ (which strictly exceeds $1$, the number of
orbits of $C_{p^2}$). -/
theorem rootMultiplicity_zero_cycleGraph_prime_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (distinguishingPoly (cycleGraph (p ^ 2))).rootMultiplicity 0 = (p + 1) / 2 := by
  have h3 : 3 ≤ p := three_le_of_prime_odd hp hodd
  set m := (p + 1) / 2
  have hm_lt_p : m < p := by omega
  have hp_lt_mid : p < (p ^ 2 + 1) / 2 := by
    have : 2 * p + 2 ≤ p ^ 2 + 1 := by nlinarith
    omega
  have hmid_lt_sq : (p ^ 2 + 1) / 2 < p ^ 2 := by
    have : p ^ 2 + 1 < 2 * p ^ 2 := by nlinarith
    omega
  let Q : Polynomial ℤ :=
    Polynomial.X ^ (p ^ 2 - m) -
      ((p ^ 2 : ℕ) : ℤ) • Polynomial.X ^ ((p ^ 2 + 1) / 2 - m) -
      Polynomial.X ^ (p - m) +
      Polynomial.C ((p ^ 2 : ℕ) : ℤ)
  have hfactor : distinguishingPoly (cycleGraph (p ^ 2)) = Polynomial.X ^ m * Q := by
    rw [distinguishingPoly_cycleGraph_prime_sq hp hodd]
    dsimp only [Q]
    simp only [mul_add, mul_sub, mul_smul_comm, ← pow_add,
      Nat.add_sub_cancel' (by omega : m ≤ p ^ 2),
      Nat.add_sub_cancel' (by omega : m ≤ (p ^ 2 + 1) / 2),
      Nat.add_sub_cancel' (by omega : m ≤ p)]
    simp only [zsmul_eq_mul, Int.cast_natCast, map_natCast]
    dsimp only [m]
    ring
  have hQ0 : Q.eval 0 = ((p ^ 2 : ℕ) : ℤ) := by
    dsimp only [Q]
    simp [zero_pow (by omega : p ^ 2 - m ≠ 0),
      zero_pow (by omega : (p ^ 2 + 1) / 2 - m ≠ 0),
      zero_pow (by omega : p - m ≠ 0)]
  have hQ0_ne : Q.eval 0 ≠ 0 := by
    rw [hQ0]
    exact_mod_cast (show p ^ 2 ≠ 0 by positivity)
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hQ0_ne (by simp [h0])
  have hQ_mult : Q.rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr ↦ absurd hr hQ0_ne
  have hXm_ne : (Polynomial.X : Polynomial ℤ) ^ m ≠ 0 := pow_ne_zero m Polynomial.X_ne_zero
  rw [hfactor, Polynomial.rootMultiplicity_mul (mul_ne_zero hXm_ne hQ_ne), hQ_mult, add_zero]
  rw [show (Polynomial.X : Polynomial ℤ) ^ m = (Polynomial.X - Polynomial.C 0) ^ m by simp,
    Polynomial.rootMultiplicity_X_sub_C_pow]

/-- For every odd prime $p$, the zero root multiplicity of $\mathfrak{D}_{C_{p^2}}(X)$ strictly
exceeds $1$ (the number of vertex orbits of $C_{p^2}$). -/
theorem one_lt_rootMultiplicity_zero_cycleGraph_prime_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    1 < (distinguishingPoly (cycleGraph (p ^ 2))).rootMultiplicity 0 := by
  have h3 : 3 ≤ p := three_le_of_prime_odd hp hodd
  rw [rootMultiplicity_zero_cycleGraph_prime_sq hp hodd]
  omega

/-- There is no upper bound on the multiplicity of $0$ as a root of $\mathfrak{D}_{C_n}(X)$ even
among vertex-transitive cycles $C_n$ (Section 4 remark). -/
theorem exists_cycleGraph_rootMultiplicity_zero_gt (M : ℕ) :
    ∃ n : ℕ, 3 ≤ n ∧
      Nat.card (MulAction.orbitRel.Quotient (cycleGraph n).autPermSubgroup (Fin n)) = 1 ∧
      M < (distinguishingPoly (cycleGraph n)).rootMultiplicity 0 := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 3 (2 * M + 1))
  have h3 : 3 ≤ p := le_trans (le_max_left _ _) hp_ge
  have hodd : Odd p := hp_prime.odd_of_ne_two (by omega)
  refine ⟨p ^ 2, by nlinarith, card_orbits_cycleGraph (by nlinarith), ?_⟩
  rw [rootMultiplicity_zero_cycleGraph_prime_sq hp_prime hodd]
  have : 2 * M + 1 ≤ p := le_trans (le_max_right _ _) hp_ge
  omega

end Papers.arxiv_2403_19264

end
