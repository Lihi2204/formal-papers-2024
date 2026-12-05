module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bilal Ahmad Rather, "A note on the
   Independent domination polynomial of zero divisor graph of rings", arXiv:2401.02559 (v1),
   https://arxiv.org/abs/2401.02559. Original paper copyright (c) 2024 Bilal Ahmad Rather,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.IndepPolynomial
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.NumberTheory.Divisors

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proper-Divisor Strata and Independent Domination Polynomials of $\Gamma(\mathbb{Z}_n)$

This module formalizes under standard Lean axioms the proper-divisor stratum reduction and
closed-form independent domination polynomials $D_i(\Gamma(\mathbb{Z}_n), x) \in \mathbb{Z}[x]$
for integer residue rings $\mathbb{Z}_n$ (`ZMod n`) from Bilal Ahmad Rather, *"A note on the
Independent domination polynomial of zero divisor graph of rings"* (`arXiv:2401.02559v1`).

## Main declarations

- **Proper-divisor stratum quotient and Master Stratum Theorem**:
  `Papers.«arxiv-2401.02559».properDivisors`,
  `Papers.«arxiv-2401.02559».IsValidDivisorSupport`,
  `Papers.«arxiv-2401.02559».validDivisorSupports`,
  `Papers.«arxiv-2401.02559».stratumCoeff`,
  `Papers.«arxiv-2401.02559».stratumCard`,
  `Papers.«arxiv-2401.02559».divisorSupport`,
  `Papers.«arxiv-2401.02559».divisorSupport_mem_validDivisorSupports`,
  `Papers.«arxiv-2401.02559».indepDominationPolynomial_zeroDivisorGraph_zmod`.
- **Closed-form independent domination polynomials on canonical residue rings**:
  - `indepDominationPolynomial_zmod_prime`: $D_i(\Gamma(\mathbb{Z}_p), x) = 1$.
  - `indepDominationPolynomial_zmod_prime_sq` / `indepDominationPolynomial_zmod_prime_sq_totient`:
    $D_i(\Gamma(\mathbb{Z}_{p^2}), x) = (p - 1) x = \varphi(p) x$.
  - `indepDominationPolynomial_zmod_mul_primes` /
    `indepDominationPolynomial_zmod_mul_primes_totient`:
    $D_i(\Gamma(\mathbb{Z}_{pq}), x) = x^{p - 1} + x^{q - 1} = x^{\varphi(p)} + x^{\varphi(q)}$.
  - `indepDominationPolynomial_zmod_two_mul_prime`:
    $D_i(\Gamma(\mathbb{Z}_{2p}), x) = x + x^{p - 1}$ for prime $p > 2$.
  - `indepDominationPolynomial_zmod_prime_sq_mul_prime`:
    $D_i(\Gamma(\mathbb{Z}_{p^2 q}), x) = x^{\varphi(q) + \varphi(pq)}
      + \varphi(p) x^{\varphi(p^2) + 1} + x^{\varphi(p^2) + \varphi(pq)}$ for distinct primes
    $p \neq q$.
  - `indepDominationPolynomial_zmod_mul_three_primes`:
    $D_i(\Gamma(\mathbb{Z}_{pqr}), x) = x^{\varphi(pr) + \varphi(pq) + \varphi(p)}
      + x^{\varphi(qr) + \varphi(pq) + \varphi(q)} + x^{\varphi(qr) + \varphi(pr) + \varphi(r)}
      + x^{\varphi(qr) + \varphi(pr) + \varphi(pq)}$ for pairwise distinct primes $p, q, r$.
  - `indepDominationPolynomial_zmod_prime_pow_even` /
    `indepDominationPolynomial_zmod_prime_pow_even_sub`:
    $D_i(\Gamma(\mathbb{Z}_{p^{2m}}), x) = \sum_{i=1}^m \varphi(p^i)
      x^{1 + p^{2m - 1} - p^{2m - i}}$ for prime $p$ and $m \ge 1$.
  - `indepDominationPolynomial_zmod_prime_pow_odd`:
    $D_i(\Gamma(\mathbb{Z}_{p^{2m+1}}), x) = \sum_{i=1}^m \varphi(p^i)
      x^{1 + p^{2m} - p^{2m - (i - 1)}} + x^{p^{2m} - p^m}$ for prime $p$ and $m \ge 1$.
- **Concrete evaluations from Section 2**:
  `indepDominationPolynomial_zmod_15`, `indepDominationPolynomial_zmod_18`,
  `indepDominationPolynomial_zmod_75`, `indepDominationPolynomial_zmod_30`,
  `indepDominationPolynomial_zmod_42`, `indepDominationPolynomial_zmod_70`,
  `indepDominationPolynomial_zmod_105`, `indepDominationPolynomial_zmod_243`,
  `indepDominationPolynomial_zmod_729`, `coeff_216_indepDominationPolynomial_zmod_729`.

## Source correspondence

- `arXiv:2401.02559v1`, Section 2 (lines 134–142): proper-divisor gcd strata $A_{e_i}$ of size
  $\varphi(n / e_i)$, cross-stratum adjacency $n \mid e_i e_j$, and clique/independent induced
  subgraphs (`properDivisors`, `IsValidDivisorSupport`, `validDivisorSupports`, `stratumCoeff`,
  `stratumCard`, `indepDominationPolynomial_zeroDivisorGraph_zmod`).
- `arXiv:2401.02559v1`, Section 2, Proposition 2.2, Proposition 2.3, Proposition 2.4, eq. (2.3),
  and Examples 1–5 (lines 165–274): closed-form evaluations for $n \in \{p, p^2, 2p, pq, p^2 q,
  pqr\}$ and concrete moduli $15, 18, 30, 42, 70, 75, 105, 243, 729$.
- `arXiv:2401.02559v1`, Section 2, Theorem 2.6 (lines 278–290): closed-form evaluations for even
  and odd prime powers $p^{2m}$ and $p^{2m+1}$.
-/

@[expose] public section

namespace Papers.arxiv_2401_02559

open Polynomial

/-! ### 1. Proper-Divisor Strata and the Master Stratum Theorem -/

/-- Computable decidability of membership in `Ring.nonZeroZeroDivisors (ZMod n)` for all `n`. -/
instance instDecidableMemNonZeroZeroDivisorsZMod :
    ∀ (n : ℕ) (x : ZMod n), Decidable (x ∈ Ring.nonZeroZeroDivisors (ZMod n))
  | 0, _ => isFalse fun ⟨hx0, _, hy0, hxy⟩ ↦ (mul_eq_zero.mp hxy).elim hx0 hy0
  | m + 1, x =>
    decidable_of_iff' (1 < Nat.gcd x.val (m + 1) ∧ Nat.gcd x.val (m + 1) < m + 1)
      ZMod.mem_nonZeroZeroDivisors_iff_gcd

/-- Finite vertex type instance on `Ring.nonZeroZeroDivisors (ZMod n)` for every `n : ℕ`. -/
instance instFintypeNonZeroZeroDivisorsZMod :
    ∀ n : ℕ, Fintype (Ring.nonZeroZeroDivisors (ZMod n))
  | 0 => @Fintype.ofIsEmpty _ ⟨fun ⟨_, hx0, _, hy0, hxy⟩ ↦ (mul_eq_zero.mp hxy).elim hx0 hy0⟩
  | m + 1 => Subtype.fintype fun x ↦ x ∈ Ring.nonZeroZeroDivisors (ZMod (m + 1))

/-- The finite set of proper divisors of $n$, consisting of divisors $d \mid n$ with
$1 < d < n$. -/
def properDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d ↦ 1 < d ∧ d < n

/-- Definitional expansion of `properDivisors`. -/
lemma properDivisors_def (n : ℕ) :
    properDivisors n = n.divisors.filter fun d ↦ 1 < d ∧ d < n := rfl

/-- Membership characterization for `properDivisors`: $d \in \mathrm{properDivisors}(n)$ if and
only if $d \mid n$, $1 < d$, and $d < n$. -/
@[simp, grind =]
theorem mem_properDivisors {n d : ℕ} :
    d ∈ properDivisors n ↔ d ∣ n ∧ 1 < d ∧ d < n := by
  rw [properDivisors_def, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨fun ⟨⟨hd, _⟩, h1, hn⟩ ↦ ⟨hd, h1, hn⟩, fun ⟨hd, h1, hn⟩ ↦ ⟨⟨hd, by omega⟩, h1, hn⟩⟩

/-- Zero has no proper divisors. -/
@[simp] lemma properDivisors_zero : properDivisors 0 = ∅ := by ext d; simp

/-- One has no proper divisors. -/
@[simp] lemma properDivisors_one : properDivisors 1 = ∅ := by ext d; simp; omega

/-- Every prime $p$ has no proper divisors. -/
lemma properDivisors_prime {p : ℕ} (hp : p.Prime) : properDivisors p = ∅ := by
  ext d; simp only [mem_properDivisors, Finset.notMem_empty, iff_false]
  rintro ⟨hd, h1, hlt⟩
  rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega

/-- Stratum-level independent domination predicate on subsets $T \subseteq
\mathrm{properDivisors}(n)$: distinct divisors in $T$ satisfy $n \nmid d d'$, and every proper
divisor outside $T$ satisfies $n \mid d d'$ for some $d' \in T$. -/
def IsValidDivisorSupport (n : ℕ) (T : Finset ℕ) : Prop :=
  T ⊆ properDivisors n ∧
    (∀ d ∈ T, ∀ d' ∈ T, d ≠ d' → ¬ n ∣ d * d') ∧
    (∀ d ∈ properDivisors n, d ∉ T → ∃ d' ∈ T, n ∣ d * d')

/-- Definitional expansion of `IsValidDivisorSupport`. -/
lemma isValidDivisorSupport_def (n : ℕ) (T : Finset ℕ) :
    IsValidDivisorSupport n T =
      (T ⊆ properDivisors n ∧
        (∀ d ∈ T, ∀ d' ∈ T, d ≠ d' → ¬ n ∣ d * d') ∧
        (∀ d ∈ properDivisors n, d ∉ T → ∃ d' ∈ T, n ∣ d * d')) := rfl

/-- Logical characterization of `IsValidDivisorSupport`. -/
@[grind =]
lemma isValidDivisorSupport_iff {n : ℕ} {T : Finset ℕ} :
    IsValidDivisorSupport n T ↔
      T ⊆ properDivisors n ∧
        (∀ d ∈ T, ∀ d' ∈ T, d ≠ d' → ¬ n ∣ d * d') ∧
        (∀ d ∈ properDivisors n, d ∉ T → ∃ d' ∈ T, n ∣ d * d') := Iff.rfl

/-- Computable decidability of `IsValidDivisorSupport n`. -/
instance instDecidablePredIsValidDivisorSupport (n : ℕ) :
    DecidablePred (IsValidDivisorSupport n) :=
  fun _ ↦ inferInstanceAs <| Decidable (_ ∧ _ ∧ _)

/-- The finite family of all valid proper-divisor supports $T$ for independent dominating sets of
$\Gamma(\mathbb{Z}_n)$. -/
def validDivisorSupports (n : ℕ) : Finset (Finset ℕ) :=
  (properDivisors n).powerset.filter (IsValidDivisorSupport n)

/-- Definitional expansion of `validDivisorSupports`. -/
lemma validDivisorSupports_def (n : ℕ) :
    validDivisorSupports n = (properDivisors n).powerset.filter (IsValidDivisorSupport n) := rfl

/-- Membership in `validDivisorSupports n` is equivalent to `IsValidDivisorSupport n T`. -/
@[simp, grind =]
theorem mem_validDivisorSupports {n : ℕ} {T : Finset ℕ} :
    T ∈ validDivisorSupports n ↔ IsValidDivisorSupport n T := by
  rw [validDivisorSupports_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- When $n$ has no proper divisors, the empty set is the unique valid divisor support. -/
lemma validDivisorSupports_of_properDivisors_eq_empty {n : ℕ} (h : properDivisors n = ∅) :
    validDivisorSupports n = {∅} := by
  ext T
  rw [mem_validDivisorSupports, Finset.mem_singleton, isValidDivisorSupport_iff, h,
    Finset.subset_empty]
  exact ⟨fun hT ↦ hT.1, fun hT ↦ by subst hT; simp⟩

/-- Number of independent dominating sets realizing a divisor support $T$: each clique stratum
($n \mid d^2$) offers $\varphi(n / d)$ singleton choices and each independent stratum
($n \nmid d^2$) offers $1$ full-stratum choice. -/
def stratumCoeff (n : ℕ) (T : Finset ℕ) : ℕ :=
  ∏ d ∈ T, if n ∣ d ^ 2 then (n / d).totient else 1

/-- Definitional expansion of `stratumCoeff`. -/
lemma stratumCoeff_def (n : ℕ) (T : Finset ℕ) :
    stratumCoeff n T = ∏ d ∈ T, if n ∣ d ^ 2 then (n / d).totient else 1 := rfl

/-- On the empty support, `stratumCoeff` equals $1$. -/
@[simp] lemma stratumCoeff_empty (n : ℕ) : stratumCoeff n ∅ = 1 := rfl

/-- Cardinality of every independent dominating set realizing a divisor support $T$: each clique
stratum ($n \mid d^2$) contributes $1$ vertex and each independent stratum ($n \nmid d^2$)
contributes $\varphi(n / d)$ vertices. -/
def stratumCard (n : ℕ) (T : Finset ℕ) : ℕ :=
  ∑ d ∈ T, if n ∣ d ^ 2 then 1 else (n / d).totient

/-- Definitional expansion of `stratumCard`. -/
lemma stratumCard_def (n : ℕ) (T : Finset ℕ) :
    stratumCard n T = ∑ d ∈ T, if n ∣ d ^ 2 then 1 else (n / d).totient := rfl

/-- On the empty support, `stratumCard` equals $0$. -/
@[simp] lemma stratumCard_empty (n : ℕ) : stratumCard n ∅ = 0 := rfl

/-- The proper-divisor support $\{\gcd(x, n) \mid x \in S\}$ of a vertex subset $S$ in
$\Gamma(\mathbb{Z}_n)$. -/
def divisorSupport (n : ℕ)
    (S : Finset (Ring.nonZeroZeroDivisors (ZMod n))) : Finset ℕ :=
  S.image fun x ↦ Nat.gcd x.1.val n

/-- Definitional expansion of `divisorSupport`. -/
lemma divisorSupport_def (n : ℕ)
    (S : Finset (Ring.nonZeroZeroDivisors (ZMod n))) :
    divisorSupport n S = S.image fun x ↦ Nat.gcd x.1.val n := rfl

/-- Membership characterization for `divisorSupport`. -/
@[simp, grind =]
theorem mem_divisorSupport {n : ℕ}
    {S : Finset (Ring.nonZeroZeroDivisors (ZMod n))} {d : ℕ} :
    d ∈ divisorSupport n S ↔ ∃ x ∈ S, Nat.gcd x.1.val n = d := Finset.mem_image

private def stratumFinset (n d : ℕ) :
    Finset (Ring.nonZeroZeroDivisors (ZMod n)) :=
  Finset.univ.filter fun x ↦ Nat.gcd x.1.val n = d

private lemma mem_stratumFinset {n : ℕ} [NeZero n] {d : ℕ}
    {x : Ring.nonZeroZeroDivisors (ZMod n)} :
    x ∈ stratumFinset n d ↔ x ∈ ZMod.zeroDivisorStratum n d := by simp [stratumFinset]

private lemma card_stratumFinset {n d : ℕ} [NeZero n] (hd : d ∈ properDivisors n) :
    (stratumFinset n d).card = (n / d).totient := by
  obtain ⟨hd1, hd2, hd3⟩ := mem_properDivisors.mp hd
  let e : stratumFinset n d ≃ ZMod.zeroDivisorStratum n d :=
    Equiv.subtypeEquivRight fun _ ↦ mem_stratumFinset
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e,
    ZMod.card_zeroDivisorStratum hd1 hd2 hd3]

private lemma stratumFinset_nonempty {n d : ℕ} [NeZero n] (hd : d ∈ properDivisors n) :
    (stratumFinset n d).Nonempty := by
  obtain ⟨hd1, hd2, hd3⟩ := mem_properDivisors.mp hd
  exact ⟨⟨(d : ZMod n), ZMod.natCast_mem_nonZeroZeroDivisors hd1 hd2 hd3⟩,
    mem_stratumFinset.mpr (ZMod.natCast_mem_zeroDivisorStratum hd1 hd2 hd3)⟩

/-- Every independent dominating finset of $\Gamma(\mathbb{Z}_n)$ projects under `divisorSupport`
to a valid proper-divisor support. -/
theorem divisorSupport_mem_validDivisorSupports {n : ℕ} [NeZero n]
    {S : Finset (Ring.nonZeroZeroDivisors (ZMod n))}
    (hS : (SimpleGraph.zeroDivisorGraph (ZMod n)).IsIndepDominatingSet
      (S : Set (Ring.nonZeroZeroDivisors (ZMod n)))) :
    divisorSupport n S ∈ validDivisorSupports n := by
  rw [mem_validDivisorSupports, isValidDivisorSupport_iff]
  refine ⟨fun d hd ↦ ?_, ?_, ?_⟩
  · obtain ⟨x, _, rfl⟩ := mem_divisorSupport.mp hd
    exact mem_properDivisors.mpr (ZMod.mem_proper_divisors_of_zeroDivisor x)
  · intro d hd d' hd' hne hdvd
    obtain ⟨x, hxS, hxd⟩ := mem_divisorSupport.mp hd
    obtain ⟨y, hyS, hyd⟩ := mem_divisorSupport.mp hd'
    have hxy : x ≠ y := fun h ↦ hne (hxd.symm.trans (h ▸ hyd))
    exact hS.isIndepSet hxS hyS hxy
      ((ZMod.zeroDivisorGraph_adj_iff_dvd_mul hxd hyd hxy).mpr hdvd)
  · intro d hd hnot
    obtain ⟨y, hy⟩ := stratumFinset_nonempty hd
    have hyS : y ∉ S := fun hyS ↦ hnot (mem_divisorSupport.mpr ⟨y, hyS, mem_stratumFinset.mp hy⟩)
    obtain ⟨z, hzS, hadj⟩ :=
      ((SimpleGraph.zeroDivisorGraph (ZMod n)).isDominatingSet_iff _).mp hS.isDominatingSet y hyS
    exact ⟨Nat.gcd z.1.val n, mem_divisorSupport.mpr ⟨z, hzS, rfl⟩,
      (ZMod.zeroDivisorGraph_adj_iff_dvd_mul (mem_stratumFinset.mp hy) rfl hadj.ne).mp hadj⟩

private def sliceChoices (n d : ℕ) :
    Finset (Finset (Ring.nonZeroZeroDivisors (ZMod n))) :=
  if n ∣ d ^ 2 then (stratumFinset n d).map ⟨fun x ↦ {x}, Finset.singleton_injective⟩
  else {stratumFinset n d}

private lemma sliceChoices_props {n d : ℕ} [NeZero n] (hd : d ∈ properDivisors n)
    {A : Finset (Ring.nonZeroZeroDivisors (ZMod n))} (hA : A ∈ sliceChoices n d) :
    A ⊆ stratumFinset n d ∧ A.Nonempty ∧
      A.card = (if n ∣ d ^ 2 then 1 else (n / d).totient) ∧
      (SimpleGraph.zeroDivisorGraph (ZMod n)).IsIndepSet
        (A : Set (Ring.nonZeroZeroDivisors (ZMod n))) ∧
      (∀ y ∈ stratumFinset n d, y ∉ A →
        ∃ x ∈ A, (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj y x) := by
  unfold sliceChoices at hA
  split_ifs at hA with hdvd <;> simp only [hdvd, ↓reduceIte]
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hA
    dsimp only [Function.Embedding.coeFn_mk]
    refine ⟨Finset.singleton_subset_iff.mpr hx, Finset.singleton_nonempty x,
      Finset.card_singleton x, ?_, fun y hy hyA ↦ ?_⟩
    · rw [Finset.coe_singleton]; exact Set.pairwise_singleton x _
    · have hyx : y ≠ x := fun h ↦ hyA (Finset.mem_singleton.mpr h)
      exact ⟨x, Finset.mem_singleton_self x,
        (ZMod.zeroDivisorGraph_adj_iff_dvd_mul (mem_stratumFinset.mp hy)
          (mem_stratumFinset.mp hx) hyx).mpr (sq d ▸ hdvd)⟩
  · rw [Finset.mem_singleton.mp hA]
    exact ⟨Finset.Subset.refl _, stratumFinset_nonempty hd, card_stratumFinset hd,
      fun _ hx _ hy hxy ↦ ZMod.isIndepSet_zeroDivisorStratum_of_not_dvd_sq hdvd
        (mem_stratumFinset.mp hx) (mem_stratumFinset.mp hy) hxy,
      fun _ hy hyA ↦ absurd hy hyA⟩

private lemma card_sliceChoices {n d : ℕ} [NeZero n] (hd : d ∈ properDivisors n) :
    (sliceChoices n d).card = if n ∣ d ^ 2 then (n / d).totient else 1 := by
  unfold sliceChoices; split_ifs with hdvd
  · rw [Finset.card_map, card_stratumFinset hd]
  · exact Finset.card_singleton _

private lemma inter_stratumFinset_mem_sliceChoices {n : ℕ} [NeZero n]
    {S : Finset (Ring.nonZeroZeroDivisors (ZMod n))}
    (hS : (SimpleGraph.zeroDivisorGraph (ZMod n)).IsIndepDominatingSet
      (S : Set (Ring.nonZeroZeroDivisors (ZMod n))))
    {d : ℕ} (hd : d ∈ divisorSupport n S) :
    S ∩ stratumFinset n d ∈ sliceChoices n d := by
  obtain ⟨x₀, hx₀S, hx₀d⟩ := mem_divisorSupport.mp hd
  unfold sliceChoices; split_ifs with hdvd
  · rw [Finset.mem_map]
    refine ⟨x₀, mem_stratumFinset.mpr hx₀d, Finset.ext fun y ↦ ?_⟩
    simp only [Function.Embedding.coeFn_mk, Finset.mem_singleton, Finset.mem_inter]
    refine ⟨?_, fun ⟨hyS, hyd⟩ ↦ ?_⟩
    · rintro rfl; exact ⟨hx₀S, mem_stratumFinset.mpr hx₀d⟩
    · by_contra hyx
      exact hS.isIndepSet hyS hx₀S hyx
        (ZMod.isClique_zeroDivisorStratum_of_dvd_sq hdvd (mem_stratumFinset.mp hyd) hx₀d hyx)
  · rw [Finset.mem_singleton]; refine Finset.ext fun y ↦ ?_
    simp only [Finset.mem_inter, and_iff_right_iff_imp]; intro hyd; by_contra hyS
    obtain ⟨z, hzS, hadj⟩ :=
      ((SimpleGraph.zeroDivisorGraph (ZMod n)).isDominatingSet_iff _).mp hS.isDominatingSet y hyS
    have hdvd' : n ∣ d * Nat.gcd z.1.val n :=
      (ZMod.zeroDivisorGraph_adj_iff_dvd_mul (mem_stratumFinset.mp hyd) rfl hadj.ne).mp hadj
    by_cases hdz : d = Nat.gcd z.1.val n
    · exact hdvd (sq d ▸ hdz ▸ hdvd')
    · exact (mem_validDivisorSupports.mp (divisorSupport_mem_validDivisorSupports hS)).2.1
        d hd (Nat.gcd z.1.val n) (mem_divisorSupport.mpr ⟨z, hzS, rfl⟩) hdz hdvd'

private def assembleSlices {n : ℕ} (T : Finset ℕ)
    (f : T → Finset (Ring.nonZeroZeroDivisors (ZMod n))) :
    Finset (Ring.nonZeroZeroDivisors (ZMod n)) :=
  Finset.univ.biUnion f

private lemma assembleSlices_props {n : ℕ} [NeZero n] {T : Finset ℕ}
    (hT : IsValidDivisorSupport n T)
    {f : T → Finset (Ring.nonZeroZeroDivisors (ZMod n))}
    (hf : f ∈ Fintype.piFinset fun d : T ↦ sliceChoices n d.1) :
    (∀ d : T, assembleSlices T f ∩ stratumFinset n d.1 = f d) ∧
      divisorSupport n (assembleSlices T f) = T ∧
      (assembleSlices T f).card = stratumCard n T ∧
      (SimpleGraph.zeroDivisorGraph (ZMod n)).IsIndepDominatingSet
        (assembleSlices T f : Set (Ring.nonZeroZeroDivisors (ZMod n))) := by
  have hp : ∀ d : T, _ := fun d ↦ sliceChoices_props (hT.1 d.2) (Fintype.mem_piFinset.mp hf d)
  refine ⟨fun d ↦ ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [assembleSlices, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨d', hx'⟩, hxd⟩ ↦ ?_, fun hx ↦ ⟨⟨d, hx⟩, (hp d).1 hx⟩⟩
    have hd_eq : d' = d := Subtype.ext <|
      (mem_stratumFinset.mp ((hp d').1 hx')).symm.trans (mem_stratumFinset.mp hxd)
    exact hd_eq ▸ hx'
  · ext d
    simp only [mem_divisorSupport, assembleSlices, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, ⟨d', hx'⟩, hgcd⟩ ↦ ?_, fun hd ↦ ?_⟩
    · have heq : d'.1 = d := (mem_stratumFinset.mp ((hp d').1 hx')).symm.trans hgcd
      exact heq ▸ d'.2
    · obtain ⟨x, hx⟩ := (hp ⟨d, hd⟩).2.1
      exact ⟨x, ⟨⟨d, hd⟩, hx⟩, mem_stratumFinset.mp ((hp ⟨d, hd⟩).1 hx)⟩
  · have hdisj : ((Finset.univ : Finset T) : Set T).PairwiseDisjoint f := fun d₁ _ d₂ _ hne ↦
      Disjoint.mono (hp d₁).1 (hp d₂).1 <| Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Subtype.coe_ne_coe.mpr hne)
          ((mem_stratumFinset.mp h1).symm.trans (mem_stratumFinset.mp h2))
    rw [assembleSlices, Finset.card_biUnion hdisj, stratumCard_def, ← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun d _ ↦ (hp d).2.2.1
  · rw [SimpleGraph.isIndepDominatingSet_iff, SimpleGraph.isDominatingSet_iff]
    refine ⟨fun x hx y hy hxy hadj ↦ ?_, fun y hy ↦ ?_⟩
    · simp only [Finset.mem_coe, assembleSlices, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hx hy
      obtain ⟨d₁, hx₁⟩ := hx; obtain ⟨d₂, hy₂⟩ := hy
      by_cases hd : d₁ = d₂
      · subst hd; exact (hp d₁).2.2.2.1 hx₁ hy₂ hxy hadj
      · exact hT.2.1 d₁.1 d₁.2 d₂.1 d₂.2 (Subtype.coe_ne_coe.mpr hd)
          ((ZMod.zeroDivisorGraph_adj_iff_dvd_mul (mem_stratumFinset.mp ((hp d₁).1 hx₁))
            (mem_stratumFinset.mp ((hp d₂).1 hy₂)) hxy).mp hadj)
    · simp only [Finset.mem_coe] at hy
      set d := Nat.gcd y.1.val n
      have hd_prop : d ∈ properDivisors n :=
        mem_properDivisors.mpr (ZMod.mem_proper_divisors_of_zeroDivisor y)
      have hy_strat : y ∈ stratumFinset n d := mem_stratumFinset.mpr rfl
      by_cases hdT : d ∈ T
      · obtain ⟨x, hx, hadj⟩ := (hp ⟨d, hdT⟩).2.2.2.2 y hy_strat fun h ↦
          hy (Finset.mem_biUnion.mpr ⟨⟨d, hdT⟩, Finset.mem_univ _, h⟩)
        exact ⟨x, Finset.mem_biUnion.mpr ⟨⟨d, hdT⟩, Finset.mem_univ _, hx⟩, hadj⟩
      · obtain ⟨d', hd'T, hdvd⟩ := hT.2.2 d hd_prop hdT
        obtain ⟨x, hx⟩ := (hp ⟨d', hd'T⟩).2.1
        have hx_strat := (hp ⟨d', hd'T⟩).1 hx
        have hyx : y ≠ x := fun h ↦ by
          have heq : d = d' := mem_stratumFinset.mp (h ▸ hx_strat)
          exact hdT (heq.symm ▸ hd'T)
        exact ⟨x, Finset.mem_biUnion.mpr ⟨⟨d', hd'T⟩, Finset.mem_univ _, hx⟩,
          (ZMod.zeroDivisorGraph_adj_iff_dvd_mul (mem_stratumFinset.mp hy_strat)
            (mem_stratumFinset.mp hx_strat) hyx).mpr hdvd⟩

/-- **Master Stratum Theorem**: for every positive modulus $n$, the independent domination
polynomial of $\Gamma(\mathbb{Z}_n)$ expands over valid proper-divisor supports $T$ as
$\sum_{T \in \mathrm{validDivisorSupports}(n)} \mathrm{stratumCoeff}(n, T)\,
x^{\mathrm{stratumCard}(n, T)}$. -/
theorem indepDominationPolynomial_zeroDivisorGraph_zmod (n : ℕ) [NeZero n] :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).indepDominationPolynomial =
      ∑ T ∈ validDivisorSupports n,
        Polynomial.C (stratumCoeff n T : ℤ) * Polynomial.X ^ stratumCard n T := by
  rw [SimpleGraph.indepDominationPolynomial_eq_sum_indepDominatingFinsets,
    ← Finset.sum_fiberwise_of_maps_to fun S hS ↦ divisorSupport_mem_validDivisorSupports
      (((SimpleGraph.zeroDivisorGraph (ZMod n)).mem_indepDominatingFinsets S).mp hS)]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTv := mem_validDivisorSupports.mp hT
  have hfib : {S ∈ (SimpleGraph.zeroDivisorGraph (ZMod n)).indepDominatingFinsets |
      divisorSupport n S = T} =
      (Fintype.piFinset fun d : T ↦ sliceChoices n d.1).image (assembleSlices T) := by
    ext S
    simp only [Finset.mem_filter, SimpleGraph.mem_indepDominatingFinsets, Finset.mem_image]
    refine ⟨fun ⟨hS, hsupp⟩ ↦ ⟨fun d ↦ S ∩ stratumFinset n d.1,
      Fintype.mem_piFinset.mpr fun d ↦ inter_stratumFinset_mem_sliceChoices hS (hsupp ▸ d.2),
      Finset.ext fun x ↦ ?_⟩, fun ⟨f, hf, hEq⟩ ↦ ?_⟩
    · simp only [assembleSlices, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      exact ⟨fun ⟨_, hxS, _⟩ ↦ hxS, fun hxS ↦
        ⟨⟨Nat.gcd x.1.val n, hsupp ▸ mem_divisorSupport.mpr ⟨x, hxS, rfl⟩⟩, hxS,
          mem_stratumFinset.mpr rfl⟩⟩
    · subst hEq
      exact ⟨(assembleSlices_props hTv hf).2.2.2, (assembleSlices_props hTv hf).2.1⟩
  have hinj : Set.InjOn (assembleSlices (n := n) T)
      (Fintype.piFinset fun d : T ↦ sliceChoices n d.1) := fun f₁ hf₁ f₂ hf₂ heq ↦
    funext fun d ↦ by
      rw [← (assembleSlices_props hTv hf₁).1 d, ← (assembleSlices_props hTv hf₂).1 d, heq]
  rw [hfib, Finset.sum_image hinj,
    Finset.sum_congr rfl fun f hf ↦ by rw [(assembleSlices_props hTv hf).2.2.1],
    Finset.sum_const, Fintype.card_piFinset, nsmul_eq_mul, ← Polynomial.C_eq_natCast]
  congr 3
  rw [stratumCoeff_def, ← Finset.prod_coe_sort T]
  exact Finset.prod_congr rfl fun (d : T) _ ↦ card_sliceChoices (hTv.1 d.2)

/-! ### 2. Prime, Prime-Square, and Semiprime Moduli -/

/-- When $n$ has no proper divisors, $D_i(\Gamma(\mathbb{Z}_n), x) = 1$. -/
theorem indepDominationPolynomial_zmod_of_properDivisors_eq_empty {n : ℕ} [NeZero n]
    (h : properDivisors n = ∅) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).indepDominationPolynomial = 1 := by
  rw [indepDominationPolynomial_zeroDivisorGraph_zmod,
    validDivisorSupports_of_properDivisors_eq_empty h, Finset.sum_singleton,
    stratumCoeff_empty, stratumCard_empty]; simp

/-- For $n = 1$, $D_i(\Gamma(\mathbb{Z}_1), x) = 1$. -/
theorem indepDominationPolynomial_zmod_one :
    (SimpleGraph.zeroDivisorGraph (ZMod 1)).indepDominationPolynomial = 1 :=
  indepDominationPolynomial_zmod_of_properDivisors_eq_empty properDivisors_one

/-- For any prime $p$, $D_i(\Gamma(\mathbb{Z}_p), x) = 1$. -/
theorem indepDominationPolynomial_zmod_prime {p : ℕ} (hp : p.Prime) :
    (SimpleGraph.zeroDivisorGraph (ZMod p)).indepDominationPolynomial = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  exact indepDominationPolynomial_zmod_of_properDivisors_eq_empty (properDivisors_prime hp)

/-- For any prime $p$, the unique proper divisor of $p^2$ is $p$. -/
lemma properDivisors_prime_sq {p : ℕ} (hp : p.Prime) :
    properDivisors (p ^ 2) = {p} := by
  ext d
  rw [mem_properDivisors, Finset.mem_singleton]
  refine ⟨fun ⟨hd, h1, hlt⟩ ↦ ?_, fun hd ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    have hk0 : k ≠ 0 := by rintro rfl; simp at h1
    have hk2 : k ≠ 2 := by rintro rfl; exact lt_irrefl _ hlt
    rw [show k = 1 by omega, pow_one]
  · rw [hd]
    exact ⟨⟨p, sq p⟩, hp.one_lt, sq p ▸ lt_mul_of_one_lt_right hp.pos hp.one_lt⟩

/-- For any prime $p$, the unique valid divisor support of $p^2$ is $\{p\}$. -/
lemma validDivisorSupports_prime_sq {p : ℕ} (hp : p.Prime) :
    validDivisorSupports (p ^ 2) = {{p}} := by
  ext T
  rw [mem_validDivisorSupports, Finset.mem_singleton, isValidDivisorSupport_iff,
    properDivisors_prime_sq hp, Finset.subset_singleton_iff]
  refine ⟨fun ⟨hsub, _, hdom⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · rcases hsub with rfl | rfl
    · obtain ⟨_, hd, _⟩ := hdom p (Finset.mem_singleton_self p) (Finset.notMem_empty p)
      exact absurd hd (Finset.notMem_empty _)
    · rfl
  · rw [hEq]
    exact ⟨Or.inr rfl, fun d hd d' hd' hne ↦ absurd ((Finset.mem_singleton.mp hd).trans
      (Finset.mem_singleton.mp hd').symm) hne, fun _ hd hnot ↦ absurd hd hnot⟩

/-- Totient closed form of $D_i(\Gamma(\mathbb{Z}_{p^2}), x) = \varphi(p) x$ for prime $p$. -/
theorem indepDominationPolynomial_zmod_prime_sq_totient {p : ℕ} (hp : p.Prime) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).indepDominationPolynomial =
      Polynomial.C (p.totient : ℤ) * Polynomial.X := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [indepDominationPolynomial_zeroDivisorGraph_zmod, validDivisorSupports_prime_sq hp,
    Finset.sum_singleton, stratumCoeff_def, stratumCard_def, Finset.prod_singleton,
    Finset.sum_singleton]
  simp only [dvd_refl, ↓reduceIte, pow_one, sq, Nat.mul_div_right p hp.pos]

/-- Closed form $D_i(\Gamma(\mathbb{Z}_{p^2}), x) = (p - 1) x$ for prime $p$. -/
theorem indepDominationPolynomial_zmod_prime_sq {p : ℕ} (hp : p.Prime) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2))).indepDominationPolynomial =
      Polynomial.C ((p - 1 : ℕ) : ℤ) * Polynomial.X := by
  rw [indepDominationPolynomial_zmod_prime_sq_totient hp, Nat.totient_prime hp]

/-- For distinct primes $p \neq q$, $D_i(\Gamma(\mathbb{Z}_{pq}), x) = x^{p - 1} + x^{q - 1}$. -/
theorem indepDominationPolynomial_zmod_mul_primes {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial =
      Polynomial.X ^ (p - 1) + Polynomial.X ^ (q - 1) := by
  have : Nonempty (Fin (q - 1)) := ⟨⟨0, by have := hq.two_le; omega⟩⟩
  have : Nonempty (Fin (p - 1)) := ⟨⟨0, by have := hp.two_le; omega⟩⟩
  rw [(SimpleGraph.zeroDivisorGraphSemiprimeIso hp hq hpq).indepDominationPolynomial_eq,
    SimpleGraph.indepDominationPolynomial_completeBipartiteGraph, Fintype.card_fin,
    Fintype.card_fin, add_comm]

/-- Totient form $D_i(\Gamma(\mathbb{Z}_{pq}), x) = x^{\varphi(p)} + x^{\varphi(q)}$ for distinct
primes $p \neq q$. -/
theorem indepDominationPolynomial_zmod_mul_primes_totient {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q))).indepDominationPolynomial =
      Polynomial.X ^ p.totient + Polynomial.X ^ q.totient := by
  rw [indepDominationPolynomial_zmod_mul_primes hp hq hpq, Nat.totient_prime hp,
    Nat.totient_prime hq]

/-- For any odd prime $p > 2$, $D_i(\Gamma(\mathbb{Z}_{2p}), x) = x + x^{p - 1}$. -/
theorem indepDominationPolynomial_zmod_two_mul_prime {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) :
    (SimpleGraph.zeroDivisorGraph (ZMod (2 * p))).indepDominationPolynomial =
      Polynomial.X + Polynomial.X ^ (p - 1) := by
  rw [indepDominationPolynomial_zmod_mul_primes Nat.prime_two hp (by omega), pow_one]

/-! ### 3. Square-Times-Prime Moduli $n = p^2 q$ -/

private lemma prime_not_dvd_prime {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) :
    ¬ a ∣ b :=
  fun h ↦ hab ((hb.eq_one_or_self_of_dvd a h).resolve_left ha.ne_one)

/-- For distinct primes $p \neq q$, the proper divisors of $p^2 q$ are $\{p, q, p^2, p q\}$. -/
lemma properDivisors_prime_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    properDivisors (p ^ 2 * q) = {p, q, p ^ 2, p * q} := by
  ext d
  rw [mem_properDivisors]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hd, h1, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl <;>
      rcases hq.eq_one_or_self_of_dvd b hb with hb1 | hbq
    · rw [hb1] at h1; simp at h1
    · rw [hbq]; exact Or.inr (Or.inl (one_mul q))
    · rw [hb1]; exact Or.inl (by ring)
    · rw [hbq]; exact Or.inr (Or.inr (Or.inr (by ring)))
    · rw [hb1]; exact Or.inr (Or.inr (Or.inl (mul_one _)))
    · rw [hbq] at hlt; exact absurd rfl (ne_of_lt hlt)
  · have hp_sq_gt : 1 < p ^ 2 :=
      hp.one_lt.trans (sq p ▸ lt_mul_of_one_lt_right hp.pos hp.one_lt)
    have hpq_gt : 1 < p * q := hp.one_lt.trans (lt_mul_of_one_lt_right hp.pos hq.one_lt)
    rcases h with h | h | h | h <;> rw [h]
    · exact ⟨⟨p * q, by ring⟩, hp.one_lt,
        (show p ^ 2 * q = p * (p * q) by ring) ▸ lt_mul_of_one_lt_right hp.pos hpq_gt⟩
    · exact ⟨⟨p ^ 2, by ring⟩, hq.one_lt, lt_mul_of_one_lt_left hq.pos hp_sq_gt⟩
    · exact ⟨⟨q, by ring⟩, hp_sq_gt, lt_mul_of_one_lt_right (pow_pos hp.pos 2) hq.one_lt⟩
    · exact ⟨⟨p, by ring⟩, hpq_gt,
        (show p ^ 2 * q = p * (p * q) by ring) ▸
          lt_mul_of_one_lt_left (mul_pos hp.pos hq.pos) hp.one_lt⟩

private lemma prime_sq_mul_prime_facts {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p ≠ p ^ 2 ∧ p ≠ p * q ∧ q ≠ p ^ 2 ∧ q ≠ p * q ∧ p ^ 2 ≠ p * q) ∧
      ¬ p ^ 2 * q ∣ p * p ∧ ¬ p ^ 2 * q ∣ q * q ∧ ¬ p ^ 2 * q ∣ p ^ 2 * p ^ 2 ∧
      ¬ p ^ 2 * q ∣ p * q ∧ ¬ p ^ 2 * q ∣ p * p ^ 2 ∧ ¬ p ^ 2 * q ∣ q * (p * q) := by
  have hnpq := prime_not_dvd_prime hq hp hpq.symm
  have hnqp := prime_not_dvd_prime hp hq hpq
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sq p ▸ lt_mul_of_one_lt_right hp.pos hp.one_lt).ne
  · exact (lt_mul_of_one_lt_right hp.pos hq.one_lt).ne
  · exact fun h ↦ hnqp ⟨p, by rw [h, sq]⟩
  · exact (lt_mul_of_one_lt_left hq.pos hp.one_lt).ne
  · exact fun h ↦ hpq (Nat.mul_left_cancel hp.pos (sq p ▸ h))
  · exact fun h ↦ Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos 2)
      (lt_mul_of_one_lt_right (pow_pos hp.pos 2) hq.one_lt) (sq p ▸ h)
  · exact fun h ↦ hnqp ((hp.dvd_mul.mp (dvd_trans ⟨p * q, by ring⟩ h)).elim id id)
  · intro h
    have h4 : p ^ 2 * q ∣ p ^ 4 := by simpa [show p ^ 2 * p ^ 2 = p ^ 4 by ring] using h
    exact hnpq (hq.dvd_of_dvd_pow (dvd_trans ⟨p ^ 2, by ring⟩ h4))
  · exact Nat.not_dvd_of_pos_of_lt (mul_pos hp.pos hq.pos)
      ((show p ^ 2 * q = p * (p * q) by ring) ▸
        lt_mul_of_one_lt_left (mul_pos hp.pos hq.pos) hp.one_lt)
  · intro h
    have h3 : p ^ 2 * q ∣ p ^ 3 := by simpa [show p * p ^ 2 = p ^ 3 by ring] using h
    exact hnpq (hq.dvd_of_dvd_pow (dvd_trans ⟨p ^ 2, by ring⟩ h3))
  · intro h
    rw [show p ^ 2 * q = (p * q) * p by ring, show q * (p * q) = (p * q) * q by ring] at h
    exact hnqp ((Nat.mul_dvd_mul_iff_left (mul_pos hp.pos hq.pos)).mp h)

/-- For distinct primes $p \neq q$, the valid divisor supports of $p^2 q$ are precisely
$\{p, p^2\}$, $\{q, p q\}$, and $\{p, q\}$. -/
lemma validDivisorSupports_prime_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    validDivisorSupports (p ^ 2 * q) = {{p, p ^ 2}, {q, p * q}, {p, q}} := by
  obtain ⟨⟨hpp2, hppq, hqp2, hqpq, hp2pq⟩, hn_pp, hn_qq, hn_p4, hn_pq, hn_p3, hn_qpq⟩ :=
    prime_sq_mul_prime_facts hp hq hpq
  have hn_qp : ¬ p ^ 2 * q ∣ q * p := by rw [mul_comm q p]; exact hn_pq
  have hn_p2p : ¬ p ^ 2 * q ∣ p ^ 2 * p := by rw [mul_comm (p ^ 2) p]; exact hn_p3
  have hn_pqp : ¬ p ^ 2 * q ∣ (p * q) * q := by rw [mul_comm (p * q) q]; exact hn_qpq
  have hpair : ∀ {u v : ℕ}, u ∈ properDivisors (p ^ 2 * q) → v ∈ properDivisors (p ^ 2 * q) →
      ¬ p ^ 2 * q ∣ u * v → ¬ p ^ 2 * q ∣ v * u →
      (∀ d ∈ properDivisors (p ^ 2 * q), d ∉ ({u, v} : Finset ℕ) →
        ∃ d' ∈ ({u, v} : Finset ℕ), p ^ 2 * q ∣ d * d') →
      IsValidDivisorSupport (p ^ 2 * q) {u, v} := fun {u v} hu hv huv hvu hdom ↦ by
    refine ⟨fun x hx ↦ ?_, fun d hd d' hd' hne ↦ ?_, hdom⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hd hd'
      rcases hd with rfl | rfl <;> rcases hd' with rfl | rfl
      · exact absurd rfl hne
      · exact huv
      · exact hvu
      · exact absurd rfl hne
  have hprop := properDivisors_prime_sq_mul_prime hp hq
  ext T; rw [mem_validDivisorSupports]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hsub, hind, hdom⟩ ↦ ?_, fun hcases ↦ ?_⟩
  · rw [hprop] at hsub hdom
    have hmem : ∀ x ∈ T, x = p ∨ x = q ∨ x = p ^ 2 ∨ x = p * q := fun x hx ↦ by
      simpa using hsub hx
    by_cases hpqT : p * q ∈ T
    · have hp_not : p ∉ T := fun h ↦ hind p h (p * q) hpqT hppq ⟨1, by ring⟩
      have hp2_not : p ^ 2 ∉ T := fun h ↦ hind (p ^ 2) h (p * q) hpqT hp2pq ⟨p, by ring⟩
      have hqT : q ∈ T := by
        by_contra hq_not; obtain ⟨d', hd'T, hdvd⟩ := hdom q (by simp) hq_not
        rcases hmem d' hd'T with rfl | rfl | rfl | rfl <;> contradiction
      refine Or.inr (Or.inl (Finset.ext fun x ↦ ?_))
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ (hmem x hx).elim (fun h ↦ absurd (h ▸ hx) hp_not)
        (fun h ↦ h.elim Or.inl fun h2 ↦ h2.elim (fun h3 ↦ absurd (h3 ▸ hx) hp2_not) Or.inr),
        by rintro (rfl | rfl) <;> assumption⟩
    · have hpT : p ∈ T := by
        by_contra hp_not; obtain ⟨d', hd'T, hdvd⟩ := hdom p (by simp) hp_not
        rcases hmem d' hd'T with rfl | rfl | rfl | rfl <;> contradiction
      by_cases hqT : q ∈ T
      · have hp2_not : p ^ 2 ∉ T := fun hp2T ↦ hind q hqT (p ^ 2) hp2T hqp2 ⟨1, by ring⟩
        refine Or.inr (Or.inr (Finset.ext fun x ↦ ?_))
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx ↦ (hmem x hx).elim Or.inl fun h ↦ h.elim Or.inr fun h2 ↦
          h2.elim (fun h3 ↦ absurd (h3 ▸ hx) hp2_not) (fun h3 ↦ absurd (h3 ▸ hx) hpqT),
          by rintro (rfl | rfl) <;> assumption⟩
      · have hp2T : p ^ 2 ∈ T := by
          by_contra hp2_not; obtain ⟨d', hd'T, hdvd⟩ := hdom q (by simp) hqT
          rcases hmem d' hd'T with rfl | rfl | rfl | rfl <;> contradiction
        refine Or.inl (Finset.ext fun x ↦ ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx ↦ (hmem x hx).elim Or.inl fun h ↦ h.elim (fun h2 ↦ absurd (h2 ▸ hx) hqT)
          fun h2 ↦ h2.elim Or.inr (fun h3 ↦ absurd (h3 ▸ hx) hpqT),
          by rintro (rfl | rfl) <;> assumption⟩
  · rcases hcases with rfl | rfl | rfl
    · refine hpair (by rw [hprop]; simp) (by rw [hprop]; simp) hn_p3 hn_p2p fun d hd hnot ↦ ?_
      rw [hprop] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd hnot
      rcases hd with hd | hd | hd | hd <;> rw [hd] at hnot ⊢
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨p ^ 2, by simp, ⟨1, by ring⟩⟩
      · exact absurd (Or.inr rfl) hnot
      · exact ⟨p, by simp, ⟨1, by ring⟩⟩
    · refine hpair (by rw [hprop]; simp) (by rw [hprop]; simp) hn_qpq hn_pqp fun d hd hnot ↦ ?_
      rw [hprop] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd hnot
      rcases hd with hd | hd | hd | hd <;> rw [hd] at hnot ⊢
      · exact ⟨p * q, by simp, ⟨1, by ring⟩⟩
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨q, by simp, ⟨1, by ring⟩⟩
      · exact absurd (Or.inr rfl) hnot
    · refine hpair (by rw [hprop]; simp) (by rw [hprop]; simp) hn_pq hn_qp fun d hd hnot ↦ ?_
      rw [hprop] at hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd hnot
      rcases hd with hd | hd | hd | hd <;> rw [hd] at hnot ⊢
      · exact absurd (Or.inl rfl) hnot
      · exact absurd (Or.inr rfl) hnot
      · exact ⟨q, by simp, ⟨1, by ring⟩⟩
      · exact ⟨p, by simp, ⟨1, by ring⟩⟩

/-- Closed-form independent domination polynomial of $\Gamma(\mathbb{Z}_{p^2 q})$ for distinct
primes $p \neq q$:
$D_i(\Gamma(\mathbb{Z}_{p^2 q}), x) = x^{\varphi(q) + \varphi(pq)}
  + \varphi(p) x^{\varphi(p^2) + 1} + x^{\varphi(p^2) + \varphi(pq)}$. -/
theorem indepDominationPolynomial_zmod_prime_sq_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).indepDominationPolynomial =
      Polynomial.X ^ (q.totient + (p * q).totient) +
        Polynomial.C (p.totient : ℤ) * Polynomial.X ^ ((p ^ 2).totient + 1) +
        Polynomial.X ^ ((p ^ 2).totient + (p * q).totient) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨⟨hpp2, hppq, hqp2, hqpq, _⟩, hn_pp, hn_qq, hn_p4, _, _, _⟩ :=
    prime_sq_mul_prime_facts hp hq hpq
  have h12 : ({p, p ^ 2} : Finset ℕ) ≠ {q, p * q} := fun h ↦ by
    have hm : p ∈ ({q, p * q} : Finset ℕ) := h ▸ Finset.mem_insert_self p _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.elim hpq hppq
  have h13 : ({p, p ^ 2} : Finset ℕ) ≠ {p, q} := fun h ↦ by
    have hm : p ^ 2 ∈ ({p, q} : Finset ℕ) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.elim hpp2.symm hqp2.symm
  have h23 : ({q, p * q} : Finset ℕ) ≠ {p, q} := fun h ↦ by
    have hm : p * q ∈ ({p, q} : Finset ℕ) :=
      h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; exact hm.elim hppq.symm hqpq.symm
  have hdiv_p : p ^ 2 * q / p = p * q :=
    (show p ^ 2 * q = p * (p * q) by ring) ▸ Nat.mul_div_right _ hp.pos
  have hdiv_q : p ^ 2 * q / q = p ^ 2 := Nat.mul_div_left _ hq.pos
  have hdiv_p2 : p ^ 2 * q / p ^ 2 = q := Nat.mul_div_right _ (pow_pos hp.pos 2)
  have hdiv_pq : p ^ 2 * q / (p * q) = p :=
    (show p ^ 2 * q = (p * q) * p by ring) ▸ Nat.mul_div_right _ (mul_pos hp.pos hq.pos)
  have hn_sq_p : ¬ p ^ 2 * q ∣ p ^ 2 := sq p ▸ hn_pp
  have hn_sq_q : ¬ p ^ 2 * q ∣ q ^ 2 := sq q ▸ hn_qq
  have hn_sq_p2 : ¬ p ^ 2 * q ∣ (p ^ 2) ^ 2 := sq (p ^ 2) ▸ hn_p4
  have hd_sq_pq : p ^ 2 * q ∣ (p * q) ^ 2 := ⟨q, by ring⟩
  rw [indepDominationPolynomial_zeroDivisorGraph_zmod,
    validDivisorSupports_prime_sq_mul_prime hp hq hpq,
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
  have hc1 : stratumCoeff (p ^ 2 * q) {p, p ^ 2} = 1 := by
    simp [stratumCoeff_def, hpp2, hn_sq_p, hn_sq_p2]
  have hd1 : stratumCard (p ^ 2 * q) {p, p ^ 2} = q.totient + (p * q).totient := by
    rw [stratumCard_def, Finset.sum_pair hpp2]
    simp only [hn_sq_p, hn_sq_p2, ↓reduceIte, hdiv_p, hdiv_p2, add_comm]
  have hc2 : stratumCoeff (p ^ 2 * q) {q, p * q} = p.totient := by
    rw [stratumCoeff_def, Finset.prod_pair hqpq]
    simp only [hn_sq_q, hd_sq_pq, ↓reduceIte, hdiv_pq, one_mul]
  have hd2 : stratumCard (p ^ 2 * q) {q, p * q} = (p ^ 2).totient + 1 := by
    rw [stratumCard_def, Finset.sum_pair hqpq]; simp only [hn_sq_q, hd_sq_pq, ↓reduceIte, hdiv_q]
  have hc3 : stratumCoeff (p ^ 2 * q) {p, q} = 1 := by
    simp [stratumCoeff_def, hpq, hn_sq_p, hn_sq_q]
  have hd3 : stratumCard (p ^ 2 * q) {p, q} = (p ^ 2).totient + (p * q).totient := by
    rw [stratumCard_def, Finset.sum_pair hpq]
    simp only [hn_sq_p, hn_sq_q, ↓reduceIte, hdiv_p, hdiv_q, add_comm]
  rw [hc1, hd1, hc2, hd2, hc3, hd3]; simp only [Nat.cast_one, map_one, one_mul, add_assoc]

/-! ### 4. Product of Three Distinct Primes $n = p q r$ -/

private lemma dvd_mul_three_primes_iff {p q r m : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    p * q * r ∣ m ↔ p ∣ m ∧ q ∣ m ∧ r ∣ m := by
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_pqr : (p * q).Coprime r := Nat.Coprime.mul_left
    ((Nat.coprime_primes hp hr).mpr hpr) ((Nat.coprime_primes hq hr).mpr hqr)
  exact ⟨fun h ↦ ⟨dvd_trans ⟨q * r, by ring⟩ h, dvd_trans ⟨p * r, by ring⟩ h,
    dvd_trans ⟨p * q, by ring⟩ h⟩,
    fun ⟨h1, h2, h3⟩ ↦ hcop_pqr.mul_dvd_of_dvd_of_dvd (hcop_pq.mul_dvd_of_dvd_of_dvd h1 h2) h3⟩

/-- For pairwise distinct primes $p, q, r$, the proper divisors of $p q r$ are
$\{p, q, r, p q, p r, q r\}$. -/
lemma properDivisors_mul_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    properDivisors (p * q * r) = {p, q, r, p * q, p * r, q * r} := by
  ext d; rw [mem_properDivisors]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hd, h1, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ab, c, hab, hc, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hab
    rcases hp.eq_one_or_self_of_dvd a ha with ha1 | hap <;>
      rcases hq.eq_one_or_self_of_dvd b hb with hb1 | hbq <;>
      rcases hr.eq_one_or_self_of_dvd c hc with hc1 | hcr
    · rw [ha1, hb1, hc1] at h1; simp at h1
    · rw [ha1, hb1, hcr]; exact Or.inr (Or.inr (Or.inl (by ring)))
    · rw [ha1, hbq, hc1]; exact Or.inr (Or.inl (by ring))
    · rw [ha1, hbq, hcr]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ring)))))
    · rw [hap, hb1, hc1]; exact Or.inl (by ring)
    · rw [hap, hb1, hcr]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ring)))))
    · rw [hap, hbq, hc1]; exact Or.inr (Or.inr (Or.inr (Or.inl (by ring))))
    · rw [hap, hbq, hcr] at hlt; exact absurd rfl (ne_of_lt hlt)
  · have hgt : ∀ {u v : ℕ}, 1 < u → 1 < v → 1 < u * v :=
      fun {u v} hu hv ↦ hu.trans (lt_mul_of_one_lt_right (by omega) hv)
    rcases h with h | h | h | h | h | h <;> rw [h]
    · exact ⟨⟨q * r, by ring⟩, hp.one_lt, (show p * q * r = p * (q * r) by ring) ▸
        lt_mul_of_one_lt_right hp.pos (hgt hq.one_lt hr.one_lt)⟩
    · exact ⟨⟨p * r, by ring⟩, hq.one_lt, (show p * q * r = q * (p * r) by ring) ▸
        lt_mul_of_one_lt_right hq.pos (hgt hp.one_lt hr.one_lt)⟩
    · exact ⟨⟨p * q, by ring⟩, hr.one_lt, lt_mul_of_one_lt_left hr.pos (hgt hp.one_lt hq.one_lt)⟩
    · exact ⟨⟨r, by ring⟩, hgt hp.one_lt hq.one_lt,
        lt_mul_of_one_lt_right (mul_pos hp.pos hq.pos) hr.one_lt⟩
    · exact ⟨⟨q, by ring⟩, hgt hp.one_lt hr.one_lt, (show p * q * r = (p * r) * q by ring) ▸
        lt_mul_of_one_lt_right (mul_pos hp.pos hr.pos) hq.one_lt⟩
    · exact ⟨⟨p, by ring⟩, hgt hq.one_lt hr.one_lt, (show p * q * r = p * (q * r) by ring) ▸
        lt_mul_of_one_lt_left (mul_pos hq.pos hr.pos) hp.one_lt⟩

private lemma prime_not_dvd_mul_primes {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) : ¬ a ∣ b * c :=
  fun h ↦ (ha.dvd_mul.mp h).elim (prime_not_dvd_prime ha hb hab) (prime_not_dvd_prime ha hc hac)

private lemma isValid_three_primes_pair_mul {a b c : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a ≠ b) (hac : a ≠ c) :
    IsValidDivisorSupport (a * b * c) {b, c, b * c} := by
  have hna : ∀ x ∈ ({b, c, b * c} : Finset ℕ), ¬ a ∣ x := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro _ (rfl | rfl | rfl)
    · exact prime_not_dvd_prime ha hb hab
    · exact prime_not_dvd_prime ha hc hac
    · exact prime_not_dvd_mul_primes ha hb hc hab hac
  rw [isValidDivisorSupport_iff, properDivisors_mul_three_primes ha hb hc]
  refine ⟨fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hx | hx | hx <;> simp [hx],
    fun d hd d' hd' _ hdvd ↦
      (ha.dvd_mul.mp (dvd_trans ⟨b * c, by ring⟩ hdvd)).elim (hna d hd) (hna d' hd'),
    fun d hd hnot ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd hnot
  rcases hd with hd | hd | hd | hd | hd | hd <;> rw [hd] at hnot ⊢
  · exact ⟨b * c, by simp, ⟨1, by ring⟩⟩
  · exact absurd (Or.inl rfl) hnot
  · exact absurd (Or.inr (Or.inl rfl)) hnot
  · exact ⟨b * c, by simp, ⟨b, by ring⟩⟩
  · exact ⟨b * c, by simp, ⟨c, by ring⟩⟩
  · exact absurd (Or.inr (Or.inr rfl)) hnot

private lemma mem_valid_three_primes_of_mul_mem {a b c : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a ≠ b) (hac : a ≠ c) {T : Finset ℕ}
    (hT : IsValidDivisorSupport (a * b * c) T) (hbcT : b * c ∈ T) :
    T = {b, c, b * c} := by
  obtain ⟨hsub, hind, hdom⟩ := hT; rw [properDivisors_mul_three_primes ha hb hc] at hsub hdom
  have hmem : ∀ x ∈ T, x = a ∨ x = b ∨ x = c ∨ x = a * b ∨ x = a * c ∨ x = b * c :=
    fun x hx ↦ by simpa using hsub hx
  have hna_bc := prime_not_dvd_mul_primes ha hb hc hab hac
  have ha_not : a ∉ T := fun h ↦ hind a h (b * c) hbcT
    (fun heq ↦ hna_bc (heq ▸ dvd_refl a)) ⟨1, by ring⟩
  have hab_not : a * b ∉ T := fun h ↦ hind (a * b) h (b * c) hbcT
    (fun heq ↦ hna_bc (heq ▸ dvd_mul_right a b)) ⟨b, by ring⟩
  have hac_not : a * c ∉ T := fun h ↦ hind (a * c) h (b * c) hbcT
    (fun heq ↦ hna_bc (heq ▸ dvd_mul_right a c)) ⟨c, by ring⟩
  have hforce : ∀ u : ℕ, u ∈ ({a, b, c, a * b, a * c, b * c} : Finset ℕ) →
      ¬ a ∣ u → u ∈ T := fun u hu hnu ↦ by
    by_contra hu_not; obtain ⟨d', hd'T, hdvd⟩ := hdom u hu hu_not
    have ha_d' : a ∣ d' := (ha.dvd_mul.mp (dvd_trans ⟨b * c, by ring⟩ hdvd)).resolve_left hnu
    rcases hmem d' hd'T with hd' | hd' | hd' | hd' | hd' | hd' <;> rw [hd'] at ha_d' hd'T
    · exact ha_not hd'T
    · exact prime_not_dvd_prime ha hb hab ha_d'
    · exact prime_not_dvd_prime ha hc hac ha_d'
    · exact hab_not hd'T
    · exact hac_not hd'T
    · exact hna_bc ha_d'
  have hbT := hforce b (by simp) (prime_not_dvd_prime ha hb hab)
  have hcT := hforce c (by simp) (prime_not_dvd_prime ha hc hac)
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
  rcases hmem x hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

private lemma prime_mem_of_not_mul_mem {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) {T : Finset ℕ} (hT : IsValidDivisorSupport (a * b * c) T)
    (habT : a * b ∉ T) (hacT : a * c ∉ T) (hbcT : b * c ∉ T) : a ∈ T := by
  obtain ⟨hsub, _, hdom⟩ := hT; rw [properDivisors_mul_three_primes ha hb hc] at hsub hdom
  obtain ⟨d', hd'T, hdvd⟩ := hdom (b * c) (by simp) hbcT
  have ha_d' : a ∣ d' := (ha.dvd_mul.mp (dvd_trans ⟨b * c, by ring⟩ hdvd)).resolve_left
    (prime_not_dvd_mul_primes ha hb hc hab hac)
  have hnb := prime_not_dvd_prime ha hb hab; have hnc := prime_not_dvd_prime ha hc hac
  have hmem : d' = a ∨ d' = b ∨ d' = c ∨ d' = a * b ∨ d' = a * c ∨ d' = b * c := by
    simpa using hsub hd'T
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- For pairwise distinct primes $p, q, r$, the valid divisor supports of $p q r$ are
$\{q, r, q r\}$, $\{p, r, p r\}$, $\{p, q, p q\}$, and $\{p, q, r\}$. -/
lemma validDivisorSupports_mul_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    validDivisorSupports (p * q * r) =
      {{q, r, q * r}, {p, r, p * r}, {p, q, p * q}, {p, q, r}} := by
  have heq_qpr : q * p * r = p * q * r := by ring
  have heq_rpq : r * p * q = p * q * r := by ring
  ext T; rw [mem_validDivisorSupports]; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hT ↦ ?_, fun hcases ↦ ?_⟩
  · by_cases hqrT : q * r ∈ T
    · exact Or.inl (mem_valid_three_primes_of_mul_mem hp hq hr hpq hpr hT hqrT)
    · by_cases hprT : p * r ∈ T
      · exact Or.inr (Or.inl (mem_valid_three_primes_of_mul_mem hq hp hr hpq.symm hqr
          (heq_qpr.symm ▸ hT) hprT))
      · by_cases hpqT : p * q ∈ T
        · exact Or.inr (Or.inr (Or.inl (mem_valid_three_primes_of_mul_mem hr hp hq
            hpr.symm hqr.symm (heq_rpq.symm ▸ hT) hpqT)))
        · have hpT := prime_mem_of_not_mul_mem hp hq hr hpq hpr hT hpqT hprT hqrT
          have hqT := prime_mem_of_not_mul_mem hq hp hr hpq.symm hqr (heq_qpr.symm ▸ hT)
            (mul_comm q p ▸ hpqT) hqrT hprT
          have hrT := prime_mem_of_not_mul_mem hr hp hq hpr.symm hqr.symm
            (heq_rpq.symm ▸ hT) (mul_comm r p ▸ hprT) (mul_comm r q ▸ hqrT) hpqT
          have hsub := hT.1; rw [properDivisors_mul_three_primes hp hq hr] at hsub
          refine Or.inr (Or.inr (Or.inr (Finset.ext fun x ↦ ?_)))
          simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
          have hm : x = p ∨ x = q ∨ x = r ∨ x = p * q ∨ x = p * r ∨ x = q * r := by
            simpa using hsub hx
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  · rcases hcases with rfl | rfl | rfl | rfl
    · exact isValid_three_primes_pair_mul hp hq hr hpq hpr
    · exact heq_qpr ▸ isValid_three_primes_pair_mul hq hp hr hpq.symm hqr
    · exact heq_rpq ▸ isValid_three_primes_pair_mul hr hp hq hpr.symm hqr.symm
    · rw [isValidDivisorSupport_iff, properDivisors_mul_three_primes hp hq hr]
      refine ⟨fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hx | hx | hx <;> simp [hx], ?_, ?_⟩
      · intro d hd d' hd' hne hdvd
        let hn := @prime_not_dvd_mul_primes
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd hd'
        rcases hd with hd | hd | hd <;> rcases hd' with hd' | hd' | hd' <;>
          rw [hd, hd'] at hne hdvd
        · exact hne rfl
        · exact hn hr hp hq hpr.symm hqr.symm (dvd_trans ⟨p * q, by ring⟩ hdvd)
        · exact hn hq hp hr hpq.symm hqr (dvd_trans ⟨p * r, by ring⟩ hdvd)
        · exact hn hr hq hp hqr.symm hpr.symm (dvd_trans ⟨p * q, by ring⟩ hdvd)
        · exact hne rfl
        · exact hn hp hq hr hpq hpr (dvd_trans ⟨q * r, by ring⟩ hdvd)
        · exact hn hq hr hp hqr hpq.symm (dvd_trans ⟨p * r, by ring⟩ hdvd)
        · exact hn hp hr hq hpr hpq (dvd_trans ⟨q * r, by ring⟩ hdvd)
        · exact hne rfl
      · intro d hd hnot
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd hnot
        rcases hd with hd | hd | hd | hd | hd | hd <;> rw [hd] at hnot ⊢
        · exact absurd (Or.inl rfl) hnot
        · exact absurd (Or.inr (Or.inl rfl)) hnot
        · exact absurd (Or.inr (Or.inr rfl)) hnot
        · exact ⟨r, by simp, ⟨1, by ring⟩⟩
        · exact ⟨q, by simp, ⟨1, by ring⟩⟩
        · exact ⟨p, by simp, ⟨1, by ring⟩⟩

private lemma not_dvd_sq_of_properDivisors_three_primes {a b c : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (d : ℕ) (hd : d ∈ properDivisors (a * b * c)) : ¬ a * b * c ∣ d ^ 2 := by
  intro hdvd; obtain ⟨_, _, hlt⟩ := mem_properDivisors.mp hd
  rw [sq, dvd_mul_three_primes_iff ha hb hc hab hac hbc, ha.dvd_mul, hb.dvd_mul, hc.dvd_mul,
    or_self, or_self, or_self, ← dvd_mul_three_primes_iff ha hb hc hab hac hbc] at hdvd
  exact Nat.not_dvd_of_pos_of_lt (by omega) hlt hdvd

private lemma stratumCard_three_primes_pair_mul {a b c : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    stratumCard (a * b * c) {b, c, b * c} =
      (a * c).totient + (a * b).totient + a.totient := by
  have hnsq := not_dvd_sq_of_properDivisors_three_primes ha hb hc hab hac hbc
  have hnsq_b := hnsq b (by rw [properDivisors_mul_three_primes ha hb hc]; simp)
  have hnsq_c := hnsq c (by rw [properDivisors_mul_three_primes ha hb hc]; simp)
  have hnsq_bc := hnsq (b * c) (by rw [properDivisors_mul_three_primes ha hb hc]; simp)
  have hb_not : b ∉ ({c, b * c} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hbc, fun h ↦ prime_not_dvd_prime hc hb hbc.symm (h ▸ dvd_mul_left c b)⟩
  have hc_ne_bc : c ≠ b * c := fun h ↦ prime_not_dvd_prime hb hc hbc (h ▸ dvd_mul_right b c)
  have hdiv_b : a * b * c / b = a * c :=
    (show a * b * c = b * (a * c) by ring) ▸ Nat.mul_div_right _ hb.pos
  have hdiv_c : a * b * c / c = a * b := Nat.mul_div_left _ hc.pos
  have hdiv_bc : a * b * c / (b * c) = a :=
    (show a * b * c = (b * c) * a by ring) ▸ Nat.mul_div_right _ (mul_pos hb.pos hc.pos)
  rw [stratumCard_def, Finset.sum_insert hb_not, Finset.sum_pair hc_ne_bc]
  simp only [hnsq_b, hnsq_c, hnsq_bc, ↓reduceIte, hdiv_b, hdiv_c, hdiv_bc, add_assoc]

/-- Closed-form independent domination polynomial of $\Gamma(\mathbb{Z}_{pqr})$ for pairwise
distinct primes $p, q, r$:
$D_i(\Gamma(\mathbb{Z}_{pqr}), x) = x^{\varphi(pr) + \varphi(pq) + \varphi(p)}
  + x^{\varphi(qr) + \varphi(pq) + \varphi(q)} + x^{\varphi(qr) + \varphi(pr) + \varphi(r)}
  + x^{\varphi(qr) + \varphi(pr) + \varphi(pq)}$. -/
theorem indepDominationPolynomial_zmod_mul_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p * q * r))).indepDominationPolynomial =
      Polynomial.X ^ ((p * r).totient + (p * q).totient + p.totient) +
        Polynomial.X ^ ((q * r).totient + (p * q).totient + q.totient) +
        Polynomial.X ^ ((q * r).totient + (p * r).totient + r.totient) +
        Polynomial.X ^ ((q * r).totient + (p * r).totient + (p * q).totient) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero q := ⟨hq.ne_zero⟩; have : NeZero r := ⟨hr.ne_zero⟩
  have hnsq := not_dvd_sq_of_properDivisors_three_primes hp hq hr hpq hpr hqr
  let T₁ : Finset ℕ := {q, r, q * r}; let T₂ : Finset ℕ := {p, r, p * r}
  let T₃ : Finset ℕ := {p, q, p * q}; let T₄ : Finset ℕ := {p, q, r}
  have hnotMem : ∀ {a b c : ℕ}, a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c →
      a ∉ ({b, c, b * c} : Finset ℕ) := fun ha hb hc hab hac ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h)
    · exact hab h
    · exact hac h
    · exact prime_not_dvd_mul_primes ha hb hc hab hac (h ▸ dvd_refl _)
  have hp_not_1 : p ∉ T₁ := hnotMem hp hq hr hpq hpr
  have hq_not_2 : q ∉ T₂ := hnotMem hq hp hr hpq.symm hqr
  have hr_not_3 : r ∉ T₃ := hnotMem hr hp hq hpr.symm hqr.symm
  have h12 : T₁ ≠ T₂ := fun h ↦ hp_not_1 (h.symm ▸ by simp [T₂])
  have h13 : T₁ ≠ T₃ := fun h ↦ hp_not_1 (h.symm ▸ by simp [T₃])
  have h14 : T₁ ≠ T₄ := fun h ↦ hp_not_1 (h.symm ▸ by simp [T₄])
  have h23 : T₂ ≠ T₃ := fun h ↦ hq_not_2 (h.symm ▸ by simp [T₃])
  have h24 : T₂ ≠ T₄ := fun h ↦ hq_not_2 (h.symm ▸ by simp [T₄])
  have h34 : T₃ ≠ T₄ := fun h ↦ hr_not_3 (h.symm ▸ by simp [T₄])
  have hvalid := validDivisorSupports_mul_three_primes hp hq hr hpq hpr hqr
  rw [indepDominationPolynomial_zeroDivisorGraph_zmod, hvalid]
  change ∑ T ∈ ({T₁, T₂, T₃, T₄} : Finset (Finset ℕ)), _ = _
  have hcoeff : ∀ T ∈ validDivisorSupports (p * q * r), stratumCoeff (p * q * r) T = 1 :=
    fun T hT ↦ Finset.prod_eq_one fun d hd ↦ by
      simp [hnsq d ((mem_validDivisorSupports.mp hT).1 hd)]
  rw [Finset.sum_insert (by simp [h12, h13, h14]), Finset.sum_insert (by simp [h23, h24]),
    Finset.sum_insert (by simp [h34]), Finset.sum_singleton,
    hcoeff T₁ (by rw [hvalid]; simp [T₁]), hcoeff T₂ (by rw [hvalid]; simp [T₂]),
    hcoeff T₃ (by rw [hvalid]; simp [T₃]), hcoeff T₄ (by rw [hvalid]; simp [T₄])]
  have heq_qpr : q * p * r = p * q * r := by ring
  have heq_rpq : r * p * q = p * q * r := by ring
  have hd1 := stratumCard_three_primes_pair_mul hp hq hr hpq hpr hqr
  have hd2 : stratumCard (p * q * r) T₂ = (q * r).totient + (p * q).totient + q.totient := by
    have hrw := stratumCard_three_primes_pair_mul hq hp hr hpq.symm hqr hpr
    rwa [heq_qpr, mul_comm q p] at hrw
  have hd3 : stratumCard (p * q * r) T₃ = (q * r).totient + (p * r).totient + r.totient := by
    have hrw := stratumCard_three_primes_pair_mul hr hp hq hpr.symm hqr.symm hpq
    rwa [heq_rpq, mul_comm r q, mul_comm r p] at hrw
  have hd4 : stratumCard (p * q * r) T₄ =
      (q * r).totient + (p * r).totient + (p * q).totient := by
    have hnsq_p := hnsq p (by rw [properDivisors_mul_three_primes hp hq hr]; simp)
    have hnsq_q := hnsq q (by rw [properDivisors_mul_three_primes hp hq hr]; simp)
    have hnsq_r := hnsq r (by rw [properDivisors_mul_three_primes hp hq hr]; simp)
    have hdiv_p : p * q * r / p = q * r :=
      (show p * q * r = p * (q * r) by ring) ▸ Nat.mul_div_right _ hp.pos
    have hdiv_q : p * q * r / q = p * r :=
      (show p * q * r = q * (p * r) by ring) ▸ Nat.mul_div_right _ hq.pos
    have hdiv_r : p * q * r / r = p * q := Nat.mul_div_left _ hr.pos
    rw [stratumCard_def, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr]
    simp only [hnsq_p, hnsq_q, hnsq_r, ↓reduceIte, hdiv_p, hdiv_q, hdiv_r, add_assoc]
  rw [hd1, hd2, hd3, hd4]
  simp only [Nat.cast_one, map_one, one_mul, add_assoc]

/-! ### 5. Prime-Power Moduli $n = p^\alpha$ and Even-Exponent Erratum Verification -/

/-- For prime $p$ and $\alpha \ge 1$, the proper divisors of $p^\alpha$ are
$\{p^a \mid 1 \le a \le \alpha - 1\}$. -/
lemma properDivisors_prime_pow {p α : ℕ} (hp : p.Prime) :
    properDivisors (p ^ α) =
      (Finset.Icc 1 (α - 1)).map ⟨fun a ↦ p ^ a, Nat.pow_right_injective hp.two_le⟩ := by
  ext d; simp only [mem_properDivisors, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨hd, h1, hlt⟩ ↦ ?_, ?_⟩
  · obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    have ha1 : 1 ≤ a := by by_contra h; rw [show a = 0 by omega] at h1; simp at h1
    have ha2 : a < α := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    exact ⟨a, Finset.mem_Icc.mpr ⟨ha1, by omega⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    have ha_lt : a < α := by omega
    refine ⟨pow_dvd_pow p ha_lt.le, ?_, (Nat.pow_lt_pow_iff_right hp.one_lt).mpr ha_lt⟩
    calc 1 < p ^ 1 := by simp [hp.one_lt]
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha1

/-- Candidate exponent support $\{1, \dots, \alpha - 1 - k\} \cup \{k\}$ for a valid divisor
support of $p^\alpha$ with maximum exponent $k$. -/
def primePowExpSupport (α k : ℕ) : Finset ℕ := insert k (Finset.Icc 1 (α - 1 - k))

/-- Candidate proper-divisor support $\{p^a \mid a \in \mathrm{primePowExpSupport}(\alpha, k)\}$
for $p^\alpha$. -/
def primePowSupport (p α k : ℕ) (hp : p.Prime) : Finset ℕ :=
  (primePowExpSupport α k).map ⟨fun a ↦ p ^ a, Nat.pow_right_injective hp.two_le⟩

private lemma primePowSupport_injOn {p α : ℕ} (hp : p.Prime) :
    Set.InjOn (fun k ↦ primePowSupport p α k hp) (Finset.Icc (α / 2) (α - 1)) := by
  have hmax : ∀ {k : ℕ}, k ∈ Finset.Icc (α / 2) (α - 1) →
      (primePowExpSupport α k).max' (Finset.insert_nonempty _ _) = k := fun {k} hk ↦ by
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    refine le_antisymm (Finset.max'_le _ _ _ fun a ha ↦ ?_)
      (Finset.le_max' _ k (Finset.mem_insert_self _ _))
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact le_rfl
    · obtain ⟨_, hle⟩ := Finset.mem_Icc.mp ha'; omega
  intro k₁ hk₁ k₂ hk₂ heq
  have hexp : primePowExpSupport α k₁ = primePowExpSupport α k₂ := Finset.ext fun a ↦ by
    simpa [primePowSupport, (Nat.pow_right_injective hp.two_le).eq_iff] using
      Finset.ext_iff.mp heq (p ^ a)
  calc k₁ = (primePowExpSupport α k₁).max' (Finset.insert_nonempty _ _) := (hmax hk₁).symm
    _ = (primePowExpSupport α k₂).max' (Finset.insert_nonempty _ _) := by congr 1
    _ = k₂ := hmax hk₂

/-- For prime $p$ and $\alpha \ge 2$, the valid divisor supports of $p^\alpha$ are indexed
bijectively by $k \in [\lfloor \alpha / 2 \rfloor, \alpha - 1]$ via `primePowSupport`. -/
theorem validDivisorSupports_prime_pow {p α : ℕ} (hp : p.Prime) (hα : 2 ≤ α) :
    validDivisorSupports (p ^ α) =
      (Finset.Icc (α / 2) (α - 1)).image fun k ↦ primePowSupport p α k hp := by
  have hdvd : ∀ a b : ℕ, p ^ α ∣ p ^ a * p ^ b ↔ α ≤ a + b := fun a b ↦ by
    rw [← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
  ext T
  rw [mem_validDivisorSupports, isValidDivisorSupport_iff, properDivisors_prime_pow hp,
    Finset.mem_image]
  refine ⟨fun ⟨hsub, hind, hdom⟩ ↦ ?_, fun ⟨k, hk, hTk⟩ ↦ ?_⟩
  · let E : Finset ℕ := (Finset.Icc 1 (α - 1)).filter fun a ↦ p ^ a ∈ T
    have hT_eq : T = E.map ⟨fun a ↦ p ^ a, Nat.pow_right_injective hp.two_le⟩ := by
      ext d; simp only [E, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
      refine ⟨fun hd ↦ ?_, ?_⟩
      · obtain ⟨a, ha, hpow⟩ := Finset.mem_map.mp (hsub hd)
        dsimp only [Function.Embedding.coeFn_mk] at hpow
        exact ⟨a, ⟨ha, hpow.symm ▸ hd⟩, hpow⟩
      · rintro ⟨_, ⟨_, haT⟩, rfl⟩; exact haT
    have hE_ne : E.Nonempty := by
      by_contra hE_emp
      rw [Finset.not_nonempty_iff_eq_empty] at hE_emp
      have hT_emp : T = ∅ := by simp [hT_eq, hE_emp]
      obtain ⟨_, hd'T, _⟩ := hdom (p ^ 1)
        (Finset.mem_map.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩) (by simp [hT_emp])
      simp [hT_emp] at hd'T
    let k := E.max' hE_ne
    obtain ⟨hk_Icc, hk_T⟩ := Finset.mem_filter.mp (Finset.max'_mem E hE_ne)
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk_Icc
    have hk_le : ∀ b ∈ E, b ≤ k := fun b hb ↦ Finset.le_max' E b hb
    have hk_ge : α / 2 ≤ k := by
      by_contra hlt
      let c := α / 2
      have hc_Icc : c ∈ Finset.Icc 1 (α - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hc_not : p ^ c ∉ T := fun hcT ↦
        absurd (hk_le c (Finset.mem_filter.mpr ⟨hc_Icc, hcT⟩)) (by omega)
      obtain ⟨d', hd'T, hdvd'⟩ := hdom (p ^ c) (Finset.mem_map.mpr ⟨c, hc_Icc, rfl⟩) hc_not
      obtain ⟨b, hbE, rfl⟩ := Finset.mem_map.mp (hT_eq ▸ hd'T)
      have := hk_le b hbE; have := (hdvd c b).mp hdvd'; omega
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk_ge, hk2⟩, ?_⟩
    rw [hT_eq, primePowSupport]
    have hE_exp : E = primePowExpSupport α k := by
      ext a
      rw [show (a ∈ E) ↔ (1 ≤ a ∧ a ≤ α - 1) ∧ p ^ a ∈ T by
        simp [E, Finset.mem_filter, Finset.mem_Icc]]
      rw [show (a ∈ primePowExpSupport α k) ↔ a = k ∨ (1 ≤ a ∧ a ≤ α - 1 - k) by
        simp [primePowExpSupport, Finset.mem_insert, Finset.mem_Icc]]
      refine ⟨fun ⟨⟨ha1, _⟩, haT⟩ ↦ ?_, fun ha ↦ ?_⟩
      · by_cases hak : a = k
        · exact Or.inl hak
        · have hnot := hind (p ^ a) haT (p ^ k) hk_T ((Nat.pow_right_injective hp.two_le).ne hak)
          rw [hdvd] at hnot; exact Or.inr ⟨ha1, by omega⟩
      · rcases ha with rfl | ⟨ha1, ha2⟩
        · exact ⟨⟨hk1, hk2⟩, hk_T⟩
        · refine ⟨⟨ha1, by omega⟩, ?_⟩
          by_contra ha_not
          obtain ⟨d', hd'T, hdvd'⟩ := hdom (p ^ a)
            (Finset.mem_map.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha1, by omega⟩, rfl⟩) ha_not
          obtain ⟨b, hbE, rfl⟩ := Finset.mem_map.mp (hT_eq ▸ hd'T)
          have := hk_le b hbE; have := (hdvd a b).mp hdvd'; omega
    rw [hE_exp]
  · rw [← hTk]
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
      refine Finset.mem_map.mpr ⟨a, Finset.mem_Icc.mpr ?_, rfl⟩
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact ⟨by omega, hk2⟩
      · obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha'; exact ⟨ha1, by omega⟩
    · intro d hd d' hd' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hd'
      dsimp only [Function.Embedding.coeFn_mk] at hne ⊢
      have hab : a ≠ b := fun h ↦ hne (congrArg (p ^ ·) h)
      rw [hdvd]
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨_, hb2⟩ := Finset.mem_Icc.mp hb'; omega
      · obtain ⟨_, ha2⟩ := Finset.mem_Icc.mp ha'; omega
      · obtain ⟨_, ha2⟩ := Finset.mem_Icc.mp ha'
        obtain ⟨_, hb2⟩ := Finset.mem_Icc.mp hb'; omega
    · intro d hd hnot
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hd
      dsimp only [Function.Embedding.coeFn_mk] at hnot ⊢
      obtain ⟨hc1, _⟩ := Finset.mem_Icc.mp hc
      have hc_exp : c ∉ primePowExpSupport α k := fun h ↦ hnot (Finset.mem_map.mpr ⟨c, h, rfl⟩)
      simp only [primePowExpSupport, Finset.mem_insert, Finset.mem_Icc, not_or, not_and] at hc_exp
      refine ⟨p ^ k, Finset.mem_map.mpr ⟨k, Finset.mem_insert_self _ _, rfl⟩,
        (hdvd c k).mpr ?_⟩
      have := hc_exp.2 hc1; omega

/-- Telescoping totient sum $\sum_{a=1}^r \varphi(p^{\alpha - a}) = p^{\alpha - 1} -
p^{\alpha - 1 - r}$ for prime $p$ and $r < \alpha$. -/
lemma sum_Icc_totient_prime_pow_sub {p α r : ℕ} (hp : p.Prime) (hr : r < α) :
    ∑ a ∈ Finset.Icc 1 r, (p ^ (α - a)).totient = p ^ (α - 1) - p ^ (α - 1 - r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hins : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp), ih (by omega),
      show α - (r + 1) = (α - 1 - (r + 1)) + 1 by omega,
      Nat.totient_prime_pow_succ hp, Nat.mul_sub_left_distrib, mul_one, ← pow_succ,
      show (α - 1 - (r + 1)) + 1 = α - 1 - r by omega]
    have hle1 : p ^ (α - 1 - (r + 1)) ≤ p ^ (α - 1 - r) := Nat.pow_le_pow_right hp.pos (by omega)
    have hle2 : p ^ (α - 1 - r) ≤ p ^ (α - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega

private lemma primePowSupport_coeff_card_of_gt {p α k : ℕ} (hp : p.Prime)
    (hα : 1 ≤ α) (hk_lt : k ≤ α - 1) (hk_sq : α ≤ 2 * k) :
    stratumCoeff (p ^ α) (primePowSupport p α k hp) = (p ^ (α - k)).totient ∧
      stratumCard (p ^ α) (primePowSupport p α k hp) = 1 + p ^ (α - 1) - p ^ k := by
  have hk_notMem : k ∉ Finset.Icc 1 (α - 1 - k) := by simp; omega
  have hdvd_k : p ^ α ∣ (p ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, Nat.pow_dvd_pow_iff_le_right hp.one_lt]; exact hk_sq
  have hndvd_rest : ∀ a ∈ Finset.Icc 1 (α - 1 - k), ¬ p ^ α ∣ (p ^ a) ^ 2 := fun a ha ↦ by
    obtain ⟨_, ha2⟩ := Finset.mem_Icc.mp ha
    rw [← pow_mul, mul_comm a 2, Nat.pow_dvd_pow_iff_le_right hp.one_lt]; omega
  refine ⟨?_, ?_⟩
  · rw [stratumCoeff_def, primePowSupport, Finset.prod_map, primePowExpSupport,
      Finset.prod_insert hk_notMem]
    have hprod : (∏ a ∈ Finset.Icc 1 (α - 1 - k),
        if p ^ α ∣ (p ^ a) ^ 2 then (p ^ α / p ^ a).totient else 1) = 1 :=
      Finset.prod_eq_one fun a ha ↦ by simp [hndvd_rest a ha]
    simp [hdvd_k, Nat.pow_div (by omega : k ≤ α) hp.pos, hprod]
  · rw [stratumCard_def, primePowSupport, Finset.sum_map, primePowExpSupport,
      Finset.sum_insert hk_notMem]
    have hsum : (∑ a ∈ Finset.Icc 1 (α - 1 - k),
        if p ^ α ∣ (p ^ a) ^ 2 then 1 else (p ^ α / p ^ a).totient) = p ^ (α - 1) - p ^ k := by
      have hcongr : (∑ a ∈ Finset.Icc 1 (α - 1 - k),
          if p ^ α ∣ (p ^ a) ^ 2 then 1 else (p ^ α / p ^ a).totient) =
          ∑ a ∈ Finset.Icc 1 (α - 1 - k), (p ^ (α - a)).totient :=
        Finset.sum_congr rfl fun a ha ↦ by
          obtain ⟨_, ha2⟩ := Finset.mem_Icc.mp ha
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hndvd_rest a ha),
            Nat.pow_div (by omega) hp.pos]
      rw [hcongr, sum_Icc_totient_prime_pow_sub hp (by omega),
        show α - 1 - (α - 1 - k) = k by omega]
    have hle : p ^ k ≤ p ^ (α - 1) := Nat.pow_le_pow_right hp.pos hk_lt
    simp only [Function.Embedding.coeFn_mk, hdvd_k, ↓reduceIte, hsum]; omega

/-- Closed-form independent domination polynomial of $\Gamma(\mathbb{Z}_{p^{2m}})$ for prime $p$
and $m \ge 1$ (repaired even prime-power formula):
$D_i(\Gamma(\mathbb{Z}_{p^{2m}}), x) = \sum_{i=1}^m \varphi(p^i)
  x^{1 + p^{2m - 1} - p^{2m - i}}$. -/
theorem indepDominationPolynomial_zmod_prime_pow_even {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m)))).indepDominationPolynomial =
      ∑ i ∈ Finset.Icc 1 m,
        Polynomial.C ((p ^ i).totient : ℤ) *
          Polynomial.X ^ (1 + p ^ (2 * m - 1) - p ^ (2 * m - i)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hα : 2 ≤ 2 * m := Nat.mul_le_mul_left 2 hm
  rw [indepDominationPolynomial_zeroDivisorGraph_zmod, validDivisorSupports_prime_pow hp hα,
    Finset.sum_image (primePowSupport_injOn hp), Nat.mul_div_right m Nat.zero_lt_two]
  refine Finset.sum_nbij (fun k ↦ 2 * m - k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ heq; dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; omega
  · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc] at hi
    exact ⟨2 * m - i, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
  · intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hc, hd⟩ := primePowSupport_coeff_card_of_gt (α := 2 * m) hp (by omega) hk2 (by omega)
    rw [hc, hd, show 2 * m - (2 * m - k) = k by omega]

/-- Indexed-exponent variant of `indepDominationPolynomial_zmod_prime_pow_even` matching the
source notation $2m - 1 - (i - 1)$. -/
theorem indepDominationPolynomial_zmod_prime_pow_even_sub {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m)))).indepDominationPolynomial =
      ∑ i ∈ Finset.Icc 1 m,
        Polynomial.C ((p ^ i).totient : ℤ) *
          Polynomial.X ^ (1 + p ^ (2 * m - 1) - p ^ (2 * m - 1 - (i - 1))) := by
  rw [indepDominationPolynomial_zmod_prime_pow_even hp hm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; rw [show 2 * m - i = 2 * m - 1 - (i - 1) by omega]

/-- Vertex-level erratum witness for even prime powers $p^{2m}$ ($m \ge 1$): the union
$\bigcup_{a=1}^{m-1} S_{p^a}$ of the lower independent strata has cardinality $p^{2m-1} - p^m$
and is independent in $\Gamma(\mathbb{Z}_{p^{2m}})$, but is not a dominating set because it fails
to dominate the middle stratum element $p^m$. -/
theorem not_isDominatingSet_lowerPrimePowStrata_even {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    let S : Set (Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m)))) :=
      ⋃ a ∈ Finset.Icc 1 (m - 1), {x | Nat.gcd x.1.val (p ^ (2 * m)) = p ^ a}
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m)))).IsIndepSet S ∧
      ¬ (SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m)))).IsDominatingSet S := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro S; refine ⟨fun x hx y hy hxy hadj ↦ ?_, ?_⟩
  · simp only [S, Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq] at hx hy
    obtain ⟨a, ⟨_, ha2⟩, hxa⟩ := hx; obtain ⟨b, ⟨_, hb2⟩, hyb⟩ := hy
    have hdvd := (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hxa hyb hxy).mp hadj
    rw [← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hdvd; omega
  · rw [SimpleGraph.isDominatingSet_iff]; push Not
    have hd_dvd : p ^ m ∣ p ^ (2 * m) := pow_dvd_pow p (by omega)
    have hd_gt : 1 < p ^ m := by
      calc 1 < p ^ 1 := by simp [hp.one_lt]
        _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
    have hd_lt : p ^ m < p ^ (2 * m) := (Nat.pow_lt_pow_iff_right hp.one_lt).mpr (by omega)
    let v : Ring.nonZeroZeroDivisors (ZMod (p ^ (2 * m))) :=
      ⟨((p ^ m : ℕ) : ZMod (p ^ (2 * m))), ZMod.natCast_mem_nonZeroZeroDivisors hd_dvd hd_gt hd_lt⟩
    have hv_strat : v ∈ ZMod.zeroDivisorStratum (p ^ (2 * m)) (p ^ m) :=
      ZMod.natCast_mem_zeroDivisorStratum hd_dvd hd_gt hd_lt
    refine ⟨v, ?_, fun w hw hadj ↦ ?_⟩
    · simp only [S, Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, not_exists]
      rintro a ⟨_, ha2⟩ hva
      have ha_eq := Nat.pow_right_injective hp.two_le (hva.symm.trans hv_strat); omega
    · simp only [S, Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq] at hw
      obtain ⟨a, ⟨_, ha2⟩, hwa⟩ := hw
      have hdvd := (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hv_strat hwa hadj.ne).mp hadj
      rw [← pow_add, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hdvd; omega

/-- Discrepancy witness for every prime $p$ and $m \ge 1$: $D_i(\Gamma(\mathbb{Z}_{p^{2m}}), x)$
never equals the un-repaired formula with the extra $+ x^{p^{2m-1} - p^m}$ summand. -/
theorem indepDominationPolynomial_zmod_prime_pow_even_ne_unrepaired {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m)))).indepDominationPolynomial ≠
      (∑ i ∈ Finset.Icc 1 m,
        Polynomial.C ((p ^ i).totient : ℤ) *
          Polynomial.X ^ (1 + p ^ (2 * m - 1) - p ^ (2 * m - 1 - (i - 1)))) +
        Polynomial.X ^ (p ^ (2 * m - 1) - p ^ m) := by
  rw [indepDominationPolynomial_zmod_prime_pow_even_sub hp hm]; intro heq
  have hzero : (Polynomial.X : Polynomial ℤ) ^ (p ^ (2 * m - 1) - p ^ m) = 0 := by
    linear_combination heq.symm
  exact pow_ne_zero _ Polynomial.X_ne_zero hzero

/-- Closed-form independent domination polynomial of $\Gamma(\mathbb{Z}_{p^{2m+1}})$ for prime $p$
and $m \ge 1$:
$D_i(\Gamma(\mathbb{Z}_{p^{2m+1}}), x) = \sum_{i=1}^m \varphi(p^i)
  x^{1 + p^{2m} - p^{2m - (i - 1)}} + x^{p^{2m} - p^m}$. -/
theorem indepDominationPolynomial_zmod_prime_pow_odd {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m + 1)))).indepDominationPolynomial =
      (∑ i ∈ Finset.Icc 1 m,
        Polynomial.C ((p ^ i).totient : ℤ) *
          Polynomial.X ^ (1 + p ^ (2 * m) - p ^ (2 * m - (i - 1)))) +
        Polynomial.X ^ (p ^ (2 * m) - p ^ m) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hα : 2 ≤ 2 * m + 1 := Nat.succ_le_succ (Nat.mul_pos Nat.zero_lt_two hm)
  rw [indepDominationPolynomial_zeroDivisorGraph_zmod, validDivisorSupports_prime_pow hp hα,
    Finset.sum_image (primePowSupport_injOn hp), show (2 * m + 1) / 2 = m by omega,
    show 2 * m + 1 - 1 = 2 * m from rfl]
  have hins : Finset.Icc m (2 * m) = insert m (Finset.Icc (m + 1) (2 * m)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hins, Finset.sum_insert (by simp), add_comm]
  congr 1
  · refine Finset.sum_nbij (fun k ↦ 2 * m + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; omega
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc] at hi
      exact ⟨2 * m + 1 - i, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        by dsimp; omega⟩
    · intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      obtain ⟨hc, hd⟩ := primePowSupport_coeff_card_of_gt (α := 2 * m + 1) hp
        (by omega) hk2 (by omega)
      rw [hc, hd, show 2 * m - (2 * m + 1 - k - 1) = k by omega,
        show 2 * m + 1 - 1 = 2 * m from rfl]
  · have hexp_m : primePowExpSupport (2 * m + 1) m = Finset.Icc 1 m := by
      ext a; simp only [primePowExpSupport, Finset.mem_insert, Finset.mem_Icc]; omega
    have hndvd : ∀ a ∈ Finset.Icc 1 m, ¬ p ^ (2 * m + 1) ∣ (p ^ a) ^ 2 := fun a ha ↦ by
      obtain ⟨_, ha2⟩ := Finset.mem_Icc.mp ha
      rw [← pow_mul, mul_comm a 2, Nat.pow_dvd_pow_iff_le_right hp.one_lt]; omega
    have hcoeff_m : stratumCoeff (p ^ (2 * m + 1)) (primePowSupport p (2 * m + 1) m hp) = 1 := by
      rw [stratumCoeff_def, primePowSupport, hexp_m, Finset.prod_map]
      exact Finset.prod_eq_one fun a ha ↦ by simp [hndvd a ha]
    have hcard_m : stratumCard (p ^ (2 * m + 1)) (primePowSupport p (2 * m + 1) m hp) =
        p ^ (2 * m) - p ^ m := by
      rw [stratumCard_def, primePowSupport, hexp_m, Finset.sum_map]
      have hcongr : (∑ a ∈ Finset.Icc 1 m,
          if p ^ (2 * m + 1) ∣ (p ^ a) ^ 2 then 1 else (p ^ (2 * m + 1) / p ^ a).totient) =
          ∑ a ∈ Finset.Icc 1 m, (p ^ (2 * m + 1 - a)).totient :=
        Finset.sum_congr rfl fun a ha ↦ by
          obtain ⟨_, ha2⟩ := Finset.mem_Icc.mp ha
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hndvd a ha), Nat.pow_div (by omega) hp.pos]
      dsimp only [Function.Embedding.coeFn_mk]
      rw [hcongr, sum_Icc_totient_prime_pow_sub hp (by omega),
        show 2 * m + 1 - 1 - m = m by omega]; rfl
    rw [hcoeff_m, hcard_m]; simp

/-- Simplified-exponent variant of `indepDominationPolynomial_zmod_prime_pow_odd`. -/
theorem indepDominationPolynomial_zmod_prime_pow_odd_simplified {p m : ℕ}
    (hp : p.Prime) (hm : 1 ≤ m) :
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ (2 * m + 1)))).indepDominationPolynomial =
      (∑ i ∈ Finset.Icc 1 m,
        Polynomial.C ((p ^ i).totient : ℤ) *
          Polynomial.X ^ (1 + p ^ (2 * m) - p ^ (2 * m + 1 - i))) +
        Polynomial.X ^ (p ^ (2 * m) - p ^ m) := by
  rw [indepDominationPolynomial_zmod_prime_pow_odd hp hm]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hi; rw [show 2 * m - (i - 1) = 2 * m + 1 - i by omega]

/-! ### 6. Concrete Benchmark Polynomials -/

/-- For $n = 15 = 3 \cdot 5$, $D_i(\Gamma(\mathbb{Z}_{15}), x) = x^2 + x^4$. -/
theorem indepDominationPolynomial_zmod_15 :
    (SimpleGraph.zeroDivisorGraph (ZMod 15)).indepDominationPolynomial = X ^ 2 + X ^ 4 := by
  simpa using indepDominationPolynomial_zmod_mul_primes (p := 3) (q := 5)
    (by decide) (by decide) (by decide)

/-- For $n = 18 = 3^2 \cdot 2$, $D_i(\Gamma(\mathbb{Z}_{18}), x) = x^3 + 2 x^7 + x^8$. -/
theorem indepDominationPolynomial_zmod_18 :
    (SimpleGraph.zeroDivisorGraph (ZMod 18)).indepDominationPolynomial =
      X ^ 3 + 2 * X ^ 7 + X ^ 8 := by
  have h := indepDominationPolynomial_zmod_prime_sq_mul_prime (p := 3) (q := 2)
    (by decide) (by decide) (by decide)
  norm_num [show (2 : ℕ).totient = 1 by decide, show (3 : ℕ).totient = 2 by decide,
    show (3 * 2 : ℕ).totient = 2 by decide, show (3 ^ 2 : ℕ).totient = 6 by decide] at h; exact h

/-- For $n = 75 = 5^2 \cdot 3$, $D_i(\Gamma(\mathbb{Z}_{75}), x) = x^{10} + 4 x^{21} + x^{28}$. -/
theorem indepDominationPolynomial_zmod_75 :
    (SimpleGraph.zeroDivisorGraph (ZMod 75)).indepDominationPolynomial =
      X ^ 10 + 4 * X ^ 21 + X ^ 28 := by
  have h := indepDominationPolynomial_zmod_prime_sq_mul_prime (p := 5) (q := 3)
    (by decide) (by decide) (by decide)
  norm_num [show (3 : ℕ).totient = 2 by decide, show (5 : ℕ).totient = 4 by decide,
    show (5 * 3 : ℕ).totient = 8 by decide, show (5 ^ 2 : ℕ).totient = 20 by decide] at h; exact h

/-- For $n = 30 = 2 \cdot 3 \cdot 5$,
$D_i(\Gamma(\mathbb{Z}_{30}), x) = x^7 + x^{12} + x^{14} + x^{16}$. -/
theorem indepDominationPolynomial_zmod_30 :
    (SimpleGraph.zeroDivisorGraph (ZMod 30)).indepDominationPolynomial =
      X ^ 7 + X ^ 12 + X ^ 14 + X ^ 16 := by
  have h := indepDominationPolynomial_zmod_mul_three_primes (p := 2) (q := 3) (r := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [show (2 : ℕ).totient = 1 by decide, show (3 : ℕ).totient = 2 by decide,
    show (5 : ℕ).totient = 4 by decide, show (2 * 3 : ℕ).totient = 2 by decide,
    show (2 * 5 : ℕ).totient = 4 by decide, show (3 * 5 : ℕ).totient = 8 by decide] at h
  linear_combination h

/-- For $n = 42 = 2 \cdot 3 \cdot 7$,
$D_i(\Gamma(\mathbb{Z}_{42}), x) = x^9 + x^{16} + x^{20} + x^{24}$. -/
theorem indepDominationPolynomial_zmod_42 :
    (SimpleGraph.zeroDivisorGraph (ZMod 42)).indepDominationPolynomial =
      X ^ 9 + X ^ 16 + X ^ 20 + X ^ 24 := by
  have h := indepDominationPolynomial_zmod_mul_three_primes (p := 2) (q := 3) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [show (2 : ℕ).totient = 1 by decide, show (3 : ℕ).totient = 2 by decide,
    show (7 : ℕ).totient = 6 by decide, show (2 * 3 : ℕ).totient = 2 by decide,
    show (2 * 7 : ℕ).totient = 6 by decide, show (3 * 7 : ℕ).totient = 12 by decide] at h
  linear_combination h

/-- Discrepancy witness for $n = 42 = 2 \cdot 3 \cdot 7$: $D_i(\Gamma(\mathbb{Z}_{42}), x)$ has
zero degree-$14$ and degree-$22$ coefficients, hence differs from $x^9 + x^{14} + x^{20} +
x^{22}$. -/
theorem indepDominationPolynomial_zmod_42_ne_unrepaired :
    (SimpleGraph.zeroDivisorGraph (ZMod 42)).indepDominationPolynomial ≠
      X ^ 9 + X ^ 14 + X ^ 20 + X ^ 22 := by
  rw [indepDominationPolynomial_zmod_42]; intro heq
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 14) heq
  simp [Polynomial.coeff_X_pow] at hc

/-- For $n = 70 = 2 \cdot 5 \cdot 7$,
$D_i(\Gamma(\mathbb{Z}_{70}), x) = x^{11} + x^{32} + x^{34} + x^{36}$. -/
theorem indepDominationPolynomial_zmod_70 :
    (SimpleGraph.zeroDivisorGraph (ZMod 70)).indepDominationPolynomial =
      X ^ 11 + X ^ 32 + X ^ 34 + X ^ 36 := by
  have h := indepDominationPolynomial_zmod_mul_three_primes (p := 2) (q := 5) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [show (2 : ℕ).totient = 1 by decide, show (5 : ℕ).totient = 4 by decide,
    show (7 : ℕ).totient = 6 by decide, show (2 * 5 : ℕ).totient = 4 by decide,
    show (2 * 7 : ℕ).totient = 6 by decide, show (5 * 7 : ℕ).totient = 24 by decide] at h
  linear_combination h

/-- For $n = 105 = 3 \cdot 5 \cdot 7$,
$D_i(\Gamma(\mathbb{Z}_{105}), x) = x^{22} + x^{36} + x^{42} + x^{44}$. -/
theorem indepDominationPolynomial_zmod_105 :
    (SimpleGraph.zeroDivisorGraph (ZMod 105)).indepDominationPolynomial =
      X ^ 22 + X ^ 36 + X ^ 42 + X ^ 44 := by
  have h := indepDominationPolynomial_zmod_mul_three_primes (p := 3) (q := 5) (r := 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [show (3 : ℕ).totient = 2 by decide, show (5 : ℕ).totient = 4 by decide,
    show (7 : ℕ).totient = 6 by decide, show (3 * 5 : ℕ).totient = 8 by decide,
    show (3 * 7 : ℕ).totient = 12 by decide, show (5 * 7 : ℕ).totient = 24 by decide] at h
  linear_combination h

/-- For $n = 243 = 3^5$, $D_i(\Gamma(\mathbb{Z}_{243}), x) = 2 x + 6 x^{55} + x^{72}$. -/
theorem indepDominationPolynomial_zmod_243 :
    (SimpleGraph.zeroDivisorGraph (ZMod 243)).indepDominationPolynomial =
      2 * X + 6 * X ^ 55 + X ^ 72 := by
  have h := indepDominationPolynomial_zmod_prime_pow_odd (p := 3) (m := 2)
    (by decide) (by decide)
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at h
  norm_num [show (3 : ℕ).totient = 2 by decide, show (9 : ℕ).totient = 6 by decide,
    show (3 ^ 1 : ℕ).totient = 2 by decide, show (3 ^ 2 : ℕ).totient = 6 by decide] at h; exact h

/-- For $n = 729 = 3^6$, $D_i(\Gamma(\mathbb{Z}_{729}), x) = 2 x + 6 x^{163} + 18 x^{217}$
(with zero $x^{216}$ term). -/
theorem indepDominationPolynomial_zmod_729 :
    (SimpleGraph.zeroDivisorGraph (ZMod 729)).indepDominationPolynomial =
      2 * X + 6 * X ^ 163 + 18 * X ^ 217 := by
  have h := indepDominationPolynomial_zmod_prime_pow_even (p := 3) (m := 3)
    (by decide) (by decide)
  rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at h
  norm_num [show (3 : ℕ).totient = 2 by decide, show (9 : ℕ).totient = 6 by decide,
    show (27 : ℕ).totient = 18 by decide, show (3 ^ 1 : ℕ).totient = 2 by decide,
    show (3 ^ 2 : ℕ).totient = 6 by decide, show (3 ^ 3 : ℕ).totient = 18 by decide] at h
  linear_combination h

/-- The degree-$216$ coefficient of $D_i(\Gamma(\mathbb{Z}_{729}), x)$ vanishes. -/
theorem coeff_216_indepDominationPolynomial_zmod_729 :
    (SimpleGraph.zeroDivisorGraph (ZMod 729)).indepDominationPolynomial.coeff 216 = 0 := by
  rw [indepDominationPolynomial_zmod_729]; simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

end Papers.arxiv_2401_02559
