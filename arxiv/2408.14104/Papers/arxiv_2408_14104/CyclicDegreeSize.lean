module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shafiq ur Rehman, Raheela Tahir, Farhat
   Noor, "Some Properties of Order-Divisor Graphs of Finite Groups", arXiv:2408.14104v2,
   https://arxiv.org/abs/2408.14104. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2408_14104.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# The Degree and Size within $OD(\mathbb{Z}_n)$

This module formalizes Section 4.1 ("The Degree and Size within $OD(\mathbb{Z}_n)$") of Shafiq ur
Rehman, Raheela Tahir, and Farhat Noor, *"Some Properties of Order-Divisor Graphs of Finite
Groups"* (arXiv:2408.14104v2), including:

* `card_filter_addOrderOf_zmod_eq` and `sum_zmod_by_addOrderOf`: element-order counting and
  fiberwise summation in $\mathbb{Z}_n = \mathrm{ZMod}\ n$ (for every divisor $d \mid n$,
  $\mathbb{Z}_n$ has exactly $\phi(d)$ elements of additive order $d$).
* `example_19_addOrderOf_zmod_six`, `example_19_degrees_zmod_six`, and
  `example_28_card_edgeFinset_zmod_six`: Example 19 (Table 1) and Example 28 giving explicit
  orders and vertex degrees for all six vertices of $OD(\mathbb{Z}_6)$, and the graph size
  $|E(OD(\mathbb{Z}_6))| = 11$.
* `addLowerDegree_zmod`, `addUpperDegree_zmod`, `theorem_4_degree_zmod`,
  `theorem_4_degree_zmod_int`, and `theorem_4_degree_multiplicative_zmod`: Theorem 21
  giving explicit formulas for $L\mathrm{deg}(x)$, $U\mathrm{deg}(x)$, and $\mathrm{deg}(x)$ for
  any $x \in \mathbb{Z}_n$ of order $m$.
* `corollary_6_degree_zmod_prime_pow`, `corollary_6_degree_zmod_prime_pow_of_pos`, and
  `corollary_6_degree_zmod_prime_pow_zero`: Corollary 22 giving the vertex degree
  formula in $OD(\mathbb{Z}_{p^k})$ for any prime power $p^k$ and element of order $p^i$.
* `corollary_7_sum_degrees_zmod_prime_pow_mul`, `corollary_7_sum_degrees_zmod_prime_pow`,
  `corollary_9_sum_degrees_zmod_two_pow_mul`, and `corollary_9_sum_degrees_zmod_two_pow`:
  Corollary 23 and Corollary 24 giving closed forms for the sum of
  vertex degrees $\sum_{x \in \mathbb{Z}_{p^k}} \mathrm{deg}(x) = \frac{2p^{2k} - 2}{p + 1}$ and
  the special case $p = 2$.
* `corollary_10_sum_addOrderOf_zmod_prime_pow_mul`, `corollary_10_sum_addOrderOf_zmod_prime_pow`,
  `corollary_11_sum_addOrderOf_zmod_two_pow_mul`, `corollary_11_sum_addOrderOf_zmod_two_pow`, and
  `corollary_12_one_add_sum_degrees_eq_sum_addOrderOf_zmod_two_pow`: Corollary 25,
  Corollary 26, and Corollary 27 giving closed forms for the sum of
  element orders $\sum_{x \in \mathbb{Z}_{p^k}} o(x) = \frac{p^{2k+1}+1}{p+1}$, the special case
  $p = 2$, and the identity
  $1 + \sum_{x \in \mathbb{Z}_{2^k}} \mathrm{deg}(x) = \sum_{x \in \mathbb{Z}_{2^k}} o(x)$.
* `theorem_13_two_mul_card_edgeFinset_zmod`, `theorem_13_card_edgeFinset_zmod`,
  `theorem_13_two_mul_card_edgeFinset_zmod_int`, `corollary_14_card_edgeFinset_zmod_prime_pow_mul`,
  and `corollary_14_card_edgeFinset_zmod_prime_pow`: Theorem 29 and Corollary 30 giving the
  general formula for the size $|E(OD(\mathbb{Z}_n))|$ via the
  Handshaking Lemma and the prime-power closed form
  $|E(OD(\mathbb{Z}_{p^k}))| = \frac{p^{2k} - 1}{p + 1}$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2408_14104

open SimpleGraph Finset

/-- Computable formula for the additive order of an element of `ZMod n` (`n ≠ 0`). -/
def zmodAddOrderOf {n : ℕ} (x : ZMod n) : ℕ :=
  n / Nat.gcd n x.val

theorem zmodAddOrderOf_def {n : ℕ} (x : ZMod n) :
    zmodAddOrderOf x = n / Nat.gcd n x.val := by rfl

theorem addOrderOf_eq_zmodAddOrderOf {n : ℕ} [NeZero n] (x : ZMod n) :
    addOrderOf x = zmodAddOrderOf x := by
  have h := ZMod.addOrderOf_coe x.val (NeZero.ne n)
  rw [ZMod.natCast_zmod_val] at h
  exact h

instance instDecidableRelAddOrderDivisorGraphZMod {n : ℕ} [NeZero n] :
    DecidableRel (addOrderDivisorGraph (ZMod n)).Adj := fun a b ↦
  decidable_of_iff
    (zmodAddOrderOf a ≠ zmodAddOrderOf b ∧
      (zmodAddOrderOf a ∣ zmodAddOrderOf b ∨ zmodAddOrderOf b ∣ zmodAddOrderOf a))
    (by simp [addOrderDivisorGraph_adj, addOrderOf_eq_zmodAddOrderOf])

instance instDecidableRelOrderDivisorGraphMultiplicativeZMod {n : ℕ} [NeZero n] :
    DecidableRel (orderDivisorGraph (Multiplicative (ZMod n))).Adj := fun a b ↦
  decidable_of_iff
    ((addOrderDivisorGraph (ZMod n)).Adj (Multiplicative.toAdd a) (Multiplicative.toAdd b))
    (by
      have h := (addOrderDivisorGraphIso (ZMod n)).map_rel_iff
        (a := Multiplicative.toAdd a) (b := Multiplicative.toAdd b)
      simpa [addOrderDivisorGraphIso_apply, ofAdd_toAdd] using h.symm)

/-! ### Element-order counting and fiberwise summation in $\mathbb{Z}_n$ -/

/-- For every divisor `d` of `n` (`n ≠ 0`), the cyclic group `ZMod n` contains exactly `φ(d)`
elements of additive order `d`. -/
theorem card_filter_addOrderOf_zmod_eq {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    (Finset.univ.filter (fun x : ZMod n ↦ addOrderOf x = d)).card = Nat.totient d := by
  have hd' : d ∣ Fintype.card (ZMod n) := by simpa [ZMod.card] using hd
  exact IsAddCyclic.card_addOrderOf_eq_totient hd'

private theorem addOrderOf_mem_divisors_zmod {n : ℕ} [NeZero n] (x : ZMod n) :
    addOrderOf x ∈ n.divisors := by
  rw [Nat.mem_divisors]
  refine ⟨?_, NeZero.ne n⟩
  simpa [ZMod.card] using addOrderOf_dvd_card (x := x)

private theorem addOrderOf_pos_zmod {n : ℕ} [NeZero n] (x : ZMod n) :
    0 < addOrderOf x :=
  Nat.pos_of_mem_divisors (addOrderOf_mem_divisors_zmod x)

/-- Fiberwise summation over `ZMod n` grouped by additive element order `m ∈ n.divisors`. -/
theorem sum_zmod_by_addOrderOf {n : ℕ} [NeZero n] (f : ℕ → ℕ) :
    ∑ x : ZMod n, f (addOrderOf x) = ∑ m ∈ n.divisors, f m * Nat.totient m := by
  have hmaps : ∀ x ∈ (Finset.univ : Finset (ZMod n)), addOrderOf x ∈ n.divisors :=
    fun x _ ↦ addOrderOf_mem_divisors_zmod x
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hcongr :
      ∑ x ∈ Finset.univ.filter (fun x : ZMod n ↦ addOrderOf x = m), f (addOrderOf x) =
        ∑ _x ∈ Finset.univ.filter (fun x : ZMod n ↦ addOrderOf x = m), f m := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul,
    card_filter_addOrderOf_zmod_eq (Nat.dvd_of_mem_divisors hm), mul_comm]

private theorem card_filter_addOrderOf_zmod_prop {n : ℕ} [NeZero n] (P : ℕ → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun x : ZMod n ↦ P (addOrderOf x))).card =
      ∑ d ∈ n.divisors.filter P, Nat.totient d := by
  calc
    (Finset.univ.filter (fun x : ZMod n ↦ P (addOrderOf x))).card
        = ∑ x : ZMod n, if P (addOrderOf x) then 1 else 0 := by
          rw [Finset.card_filter]
    _ = ∑ d ∈ n.divisors, (if P d then 1 else 0) * Nat.totient d :=
          sum_zmod_by_addOrderOf (fun d ↦ if P d then 1 else 0)
    _ = ∑ d ∈ n.divisors, if P d then Nat.totient d else 0 := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ d ∈ n.divisors.filter P, Nat.totient d := by
          rw [Finset.sum_filter]

/-! ### Theorem 21: Lower, upper, and vertex degrees in $OD(\mathbb{Z}_n)$ -/

/-- In `addOrderDivisorGraph (ZMod n)`, the lower degree of a vertex `x` of additive order `m` is
`Ldeg(x) = m - φ(m)` (Theorem 21 proof, lines 455--456). -/
theorem addLowerDegree_zmod {n : ℕ} [NeZero n] (x : ZMod n) :
    addLowerDegree x = addOrderOf x - Nat.totient (addOrderOf x) := by
  classical
  set m := addOrderOf x
  have hmem : m ∈ n.divisors := addOrderOf_mem_divisors_zmod x
  have hmn : m ∣ n := Nat.dvd_of_mem_divisors hmem
  have hm0 : m ≠ 0 := (addOrderOf_pos_zmod x).ne'
  rw [addLowerDegree_def, addLowerNeighbors_def,
    card_filter_addOrderOf_zmod_prop (fun d ↦ d ≠ m ∧ d ∣ m)]
  have hfilter :
      n.divisors.filter (fun d ↦ d ≠ m ∧ d ∣ m) = m.divisors.erase m := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_erase, ne_eq]
    refine ⟨fun h ↦ ⟨h.2.1, h.2.2, hm0⟩, fun h ↦ ⟨⟨h.2.1.trans hmn, NeZero.ne n⟩, h.1, h.2.1⟩⟩
  rw [hfilter]
  apply Nat.eq_sub_of_add_eq
  rw [Finset.sum_erase_add _ _ (Nat.mem_divisors_self m hm0), Nat.sum_totient]

private theorem map_mul_right_divisors_div_eq_filter_dvd {n m : ℕ} (hn : n ≠ 0) (hmn : m ∣ n) :
    have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hn hmn
    ((n / m).divisors).map ⟨fun d ↦ d * m, mul_left_injective₀ hm0⟩ =
      n.divisors.filter (fun k ↦ m ∣ k) := by
  intro hm0
  have hnm0 : n / m ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hm0, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hmn⟩
  ext k
  simp only [Finset.mem_map, Nat.mem_divisors, Function.Embedding.coeFn_mk, Finset.mem_filter]
  constructor
  · rintro ⟨d, ⟨hd, _⟩, rfl⟩
    refine ⟨⟨?_, hn⟩, dvd_mul_left m d⟩
    rw [← Nat.div_mul_cancel hmn]
    exact mul_dvd_mul_right hd m
  · rintro ⟨⟨hkn, _⟩, ⟨d, rfl⟩⟩
    refine ⟨d, ⟨?_, hnm0⟩, mul_comm d m⟩
    rw [← mul_dvd_mul_iff_right hm0, Nat.div_mul_cancel hmn, mul_comm]
    exact hkn

private theorem totient_le_sum_divisors_div_totient_mul {n m : ℕ} (hn : n ≠ 0) (hmn : m ∣ n) :
    Nat.totient m ≤ ∑ d ∈ (n / m).divisors, Nat.totient (d * m) := by
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero hn hmn
  have hnm0 : n / m ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hm0, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hmn⟩
  have h1 : 1 ∈ (n / m).divisors := Nat.one_mem_divisors.mpr hnm0
  calc
    Nat.totient m = Nat.totient (1 * m) := by rw [one_mul]
    _ ≤ ∑ d ∈ (n / m).divisors, Nat.totient (d * m) :=
      Finset.single_le_sum (f := fun d ↦ Nat.totient (d * m)) (fun d _ ↦ Nat.zero_le _) h1

/-- In `addOrderDivisorGraph (ZMod n)`, the upper degree of a vertex `x` of additive order `m` is
`Udeg(x) = (∑_{λ ∣ n/m} φ(λ m)) - φ(m)` (Theorem 21 proof, lines 460--461). -/
theorem addUpperDegree_zmod {n : ℕ} [NeZero n] (x : ZMod n) :
    addUpperDegree x =
      (∑ d ∈ (n / addOrderOf x).divisors, Nat.totient (d * addOrderOf x)) -
        Nat.totient (addOrderOf x) := by
  classical
  set m := addOrderOf x
  have hn : n ≠ 0 := NeZero.ne n
  have hmem : m ∈ n.divisors := addOrderOf_mem_divisors_zmod x
  have hmn : m ∣ n := Nat.dvd_of_mem_divisors hmem
  rw [addUpperDegree_def, addUpperNeighbors_def,
    card_filter_addOrderOf_zmod_prop (fun k ↦ m ≠ k ∧ m ∣ k)]
  have hfilter :
      n.divisors.filter (fun k ↦ m ≠ k ∧ m ∣ k) =
        (n.divisors.filter (fun k ↦ m ∣ k)).erase m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]
    tauto
  have hm_mem : m ∈ n.divisors.filter (fun k ↦ m ∣ k) :=
    Finset.mem_filter.mpr ⟨hmem, dvd_rfl⟩
  rw [hfilter]
  apply Nat.eq_sub_of_add_eq
  rw [Finset.sum_erase_add _ _ hm_mem,
    ← map_mul_right_divisors_div_eq_filter_dvd hn hmn, Finset.sum_map]
  rfl

/-- **Theorem 21** in `ℕ`: For any vertex `x` of `addOrderDivisorGraph (ZMod n)` with
additive order `m = addOrderOf x`,
`deg(x) = m + (∑_{d ∣ n/m} φ(d * m)) - 2 * φ(m)`. -/
theorem theorem_4_degree_zmod {n : ℕ} [NeZero n] (x : ZMod n) {m : ℕ} (hm : addOrderOf x = m) :
    (addOrderDivisorGraph (ZMod n)).degree x =
      m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m := by
  subst hm
  have hn : n ≠ 0 := NeZero.ne n
  have hmn : addOrderOf x ∣ n := Nat.dvd_of_mem_divisors (addOrderOf_mem_divisors_zmod x)
  have hle1 : Nat.totient (addOrderOf x) ≤ addOrderOf x := Nat.totient_le (addOrderOf x)
  have hle2 :
      Nat.totient (addOrderOf x) ≤
        ∑ d ∈ (n / addOrderOf x).divisors, Nat.totient (d * addOrderOf x) :=
    totient_le_sum_divisors_div_totient_mul hn hmn
  rw [degree_addOrderDivisorGraph_eq_addLowerDegree_add_addUpperDegree,
    addLowerDegree_zmod, addUpperDegree_zmod]
  omega

/-- **Theorem 21** in `ℤ`, matching the paper's literal display term order
`deg(x) = m - 2φ(m) + ∑_{λ ∣ n/m} φ(λ m)`. -/
theorem theorem_4_degree_zmod_int {n : ℕ} [NeZero n] (x : ZMod n) {m : ℕ}
    (hm : addOrderOf x = m) :
    ((addOrderDivisorGraph (ZMod n)).degree x : ℤ) =
      (m : ℤ) - 2 * (Nat.totient m : ℤ) +
        ∑ d ∈ (n / m).divisors, (Nat.totient (d * m) : ℤ) := by
  subst hm
  have hn : n ≠ 0 := NeZero.ne n
  have hmn : addOrderOf x ∣ n := Nat.dvd_of_mem_divisors (addOrderOf_mem_divisors_zmod x)
  have hle1 : Nat.totient (addOrderOf x) ≤ addOrderOf x := Nat.totient_le (addOrderOf x)
  have hle2 :
      Nat.totient (addOrderOf x) ≤
        ∑ d ∈ (n / addOrderOf x).divisors, Nat.totient (d * addOrderOf x) :=
    totient_le_sum_divisors_div_totient_mul hn hmn
  rw [theorem_4_degree_zmod x rfl, ← Nat.cast_sum]
  omega

/-- **Theorem 21** for the multiplicative cyclic group `Multiplicative (ZMod n)`. -/
theorem theorem_4_degree_multiplicative_zmod {n : ℕ} [NeZero n]
    (x : Multiplicative (ZMod n)) {m : ℕ} (hm : orderOf x = m) :
    (orderDivisorGraph (Multiplicative (ZMod n))).degree x =
      m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m := by
  have hdeg := (addOrderDivisorGraphIso (ZMod n)).degree_eq (Multiplicative.toAdd x)
  rw [addOrderDivisorGraphIso_apply, ofAdd_toAdd] at hdeg
  have hord : addOrderOf (Multiplicative.toAdd x) = m := by
    rw [← orderOf_ofAdd_eq_addOrderOf, ofAdd_toAdd, hm]
  rw [hdeg, theorem_4_degree_zmod (Multiplicative.toAdd x) hord]

/-! ### Example 19 and Example 28: $OD(\mathbb{Z}_6)$ -/

/-- In `ZMod 6`, the additive orders of the six elements `0, 1, 2, 3, 4, 5` are `1, 6, 3, 2, 3, 6`
respectively (Table 1, lines 417--436). -/
theorem example_19_addOrderOf_zmod_six :
    addOrderOf (0 : ZMod 6) = 1 ∧
      addOrderOf (1 : ZMod 6) = 6 ∧
      addOrderOf (2 : ZMod 6) = 3 ∧
      addOrderOf (3 : ZMod 6) = 2 ∧
      addOrderOf (4 : ZMod 6) = 3 ∧
      addOrderOf (5 : ZMod 6) = 6 := by
  have h0 : addOrderOf (0 : ZMod 6) = 1 := addOrderOf_zero
  have h1 : addOrderOf (1 : ZMod 6) = 6 :=
    ZMod.addOrderOf_coe 1 (by decide : (6 : ℕ) ≠ 0)
  have h2 : addOrderOf (2 : ZMod 6) = 3 :=
    ZMod.addOrderOf_coe 2 (by decide : (6 : ℕ) ≠ 0)
  have h3 : addOrderOf (3 : ZMod 6) = 2 :=
    ZMod.addOrderOf_coe 3 (by decide : (6 : ℕ) ≠ 0)
  have h4 : addOrderOf (4 : ZMod 6) = 3 :=
    ZMod.addOrderOf_coe 4 (by decide : (6 : ℕ) ≠ 0)
  have h5 : addOrderOf (5 : ZMod 6) = 6 :=
    ZMod.addOrderOf_coe 5 (by decide : (6 : ℕ) ≠ 0)
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- In `addOrderDivisorGraph (ZMod 6)`, the vertex degrees of `0, 1, 2, 3, 4, 5` are
`5, 4, 3, 3, 3, 4` respectively (Example 19, Table 1, lines 417--436). -/
theorem example_19_degrees_zmod_six :
    (addOrderDivisorGraph (ZMod 6)).degree (0 : ZMod 6) = 5 ∧
      (addOrderDivisorGraph (ZMod 6)).degree (1 : ZMod 6) = 4 ∧
      (addOrderDivisorGraph (ZMod 6)).degree (2 : ZMod 6) = 3 ∧
      (addOrderDivisorGraph (ZMod 6)).degree (3 : ZMod 6) = 3 ∧
      (addOrderDivisorGraph (ZMod 6)).degree (4 : ZMod 6) = 3 ∧
      (addOrderDivisorGraph (ZMod 6)).degree (5 : ZMod 6) = 4 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := example_19_addOrderOf_zmod_six
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [theorem_4_degree_zmod (0 : ZMod 6) h0]; decide
  · rw [theorem_4_degree_zmod (1 : ZMod 6) h1]; decide
  · rw [theorem_4_degree_zmod (2 : ZMod 6) h2]; decide
  · rw [theorem_4_degree_zmod (3 : ZMod 6) h3]; decide
  · rw [theorem_4_degree_zmod (4 : ZMod 6) h4]; decide
  · rw [theorem_4_degree_zmod (5 : ZMod 6) h5]; decide

/-! ### Corollary 22: Vertex degrees in $OD(\mathbb{Z}_{p^k})$ -/

private theorem sum_divisors_prime_pow_totient_mul {p k i : ℕ} (hp : p.Prime) (hik : i ≤ k) :
    ∑ d ∈ (p ^ k / p ^ i).divisors, Nat.totient (d * p ^ i) =
      if i = 0 then p ^ k else p ^ k - p ^ (i - 1) := by
  rw [Nat.pow_div hik hp.pos, Nat.sum_divisors_prime_pow hp]
  have hrewrite :
      ∑ j ∈ Finset.range (k - i + 1), Nat.totient (p ^ j * p ^ i) =
        ∑ j ∈ Finset.range (k - i + 1), Nat.totient (p ^ (i + j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, ← pow_add]
  rw [hrewrite]
  have htotal : ∑ j ∈ Finset.range (k + 1), Nat.totient (p ^ j) = p ^ k := by
    rw [← Nat.sum_divisors_prime_pow hp, Nat.sum_totient]
  have hk_eq : i + (k - i + 1) = k + 1 := by omega
  have hsplit :
      (∑ j ∈ Finset.range i, Nat.totient (p ^ j)) +
          ∑ j ∈ Finset.range (k - i + 1), Nat.totient (p ^ (i + j)) =
        p ^ k := by
    rw [← Finset.sum_range_add, hk_eq, htotal]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp only [↓reduceIte, Finset.range_zero, Finset.sum_empty, zero_add] at hsplit ⊢
    exact hsplit
  · simp only [hi0, ↓reduceIte]
    have hi_eq : (i - 1) + 1 = i := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)
    have hprefix : ∑ j ∈ Finset.range i, Nat.totient (p ^ j) = p ^ (i - 1) := by
      calc
        ∑ j ∈ Finset.range i, Nat.totient (p ^ j)
            = ∑ j ∈ Finset.range ((i - 1) + 1), Nat.totient (p ^ j) := by rw [hi_eq]
        _ = ∑ d ∈ (p ^ (i - 1)).divisors, Nat.totient d :=
              (Nat.sum_divisors_prime_pow hp).symm
        _ = p ^ (i - 1) := Nat.sum_totient (p ^ (i - 1))
    omega

/-- **Corollary 22**: For a prime `p` and `x : ZMod (p ^ k)` of additive order
`p ^ i`, the degree of `x` in `addOrderDivisorGraph (ZMod (p ^ k))` is `p ^ k - 1` if `i = 0` and
`p ^ k + p ^ (i - 1) - p ^ i` if `i ≥ 1`. -/
theorem corollary_6_degree_zmod_prime_pow {p k i : ℕ} (hp : p.Prime)
    (x : ZMod (p ^ k)) (hx : addOrderOf x = p ^ i) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    (addOrderDivisorGraph (ZMod (p ^ k))).degree x =
      if i = 0 then p ^ k - 1 else p ^ k + p ^ (i - 1) - p ^ i := by
  intro
  have hdvd : p ^ i ∣ p ^ k := by
    rw [← hx]
    simpa [ZMod.card] using addOrderOf_dvd_card (x := x)
  have hik : i ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  rw [theorem_4_degree_zmod x hx, sum_divisors_prime_pow_totient_mul hp hik]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
    omega
  · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
    simp only [hi0, ↓reduceIte, Nat.totient_prime_pow hp hi_pos]
    have hpow : p ^ (i - 1) * p = p ^ i := by
      rw [← pow_succ, Nat.sub_add_cancel hi_pos]
    have hle1 : p ^ (i - 1) ≤ p ^ i :=
      Nat.pow_le_pow_right hp.pos (Nat.sub_le i 1)
    have hle2 : p ^ i ≤ p ^ k :=
      Nat.pow_le_pow_right hp.pos hik
    have htot : p ^ (i - 1) * (p - 1) = p ^ i - p ^ (i - 1) := by
      rw [Nat.mul_sub_one, hpow]
    rw [htot]
    omega

/-- **Corollary 22**, case `i ≥ 1`: If `x : ZMod (p ^ k)` has additive order `p ^ i`
with `1 ≤ i`, then `deg(x) = p ^ k + p ^ (i - 1) - p ^ i`. -/
theorem corollary_6_degree_zmod_prime_pow_of_pos {p k i : ℕ} (hp : p.Prime) (hi : 1 ≤ i)
    (x : ZMod (p ^ k)) (hx : addOrderOf x = p ^ i) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    (addOrderDivisorGraph (ZMod (p ^ k))).degree x = p ^ k + p ^ (i - 1) - p ^ i := by
  intro
  have hi0 : i ≠ 0 := by omega
  have h := corollary_6_degree_zmod_prime_pow hp x hx
  simpa [hi0] using h

/-- **Corollary 22**, case `i = 0`: If `x : ZMod (p ^ k)` has additive order `1`,
then `deg(x) = p ^ k - 1`. -/
theorem corollary_6_degree_zmod_prime_pow_zero {p k : ℕ} (hp : p.Prime)
    (x : ZMod (p ^ k)) (hx : addOrderOf x = 1) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    (addOrderDivisorGraph (ZMod (p ^ k))).degree x = p ^ k - 1 := by
  intro
  have hx' : addOrderOf x = p ^ 0 := by simpa using hx
  exact corollary_6_degree_zmod_prime_pow hp x hx'

/-! ### Corollaries 23--27 -/

private theorem sum_range_degree_prime_pow_aux {p k m : ℕ} (hp : p.Prime) (hmk : m ≤ k) :
    (∑ j ∈ Finset.range m,
        (p ^ k + p ^ j - p ^ (j + 1)) * (p ^ j * (p - 1))) +
      (∑ j ∈ Finset.range m, p ^ (2 * j)) * (p - 1) ^ 2 =
        p ^ k * (p ^ m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmk' : m ≤ k := Nat.le_of_succ_le hmk
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_mul]
    have hpow_le : p ^ (m + 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos hmk
    have hpow_m : p ^ m * p = p ^ (m + 1) := by rw [← pow_succ]
    have hpow_2m : p ^ (2 * m) * (p - 1) ^ 2 = (p ^ m * (p - 1)) * (p ^ m * (p - 1)) := by
      rw [sq, two_mul, pow_add]
      ring
    have htot_m : p ^ m + p ^ m * (p - 1) = p ^ (m + 1) := by
      have h1 : 1 ≤ p := hp.pos
      calc
        p ^ m + p ^ m * (p - 1) = p ^ m * (1 + (p - 1)) := by ring
        _ = p ^ m * p := by rw [Nat.add_sub_of_le h1]
        _ = p ^ (m + 1) := hpow_m
    have hterm :
        (p ^ k + p ^ m - p ^ (m + 1)) * (p ^ m * (p - 1)) +
            p ^ (2 * m) * (p - 1) ^ 2 =
          p ^ k * (p ^ m * (p - 1)) := by
      rw [hpow_2m, ← add_mul]
      have hsub : (p ^ k + p ^ m - p ^ (m + 1)) + p ^ m * (p - 1) = p ^ k := by
        omega
      rw [hsub]
    have hstep :
        p ^ k * (p ^ m - 1) + p ^ k * (p ^ m * (p - 1)) = p ^ k * (p ^ (m + 1) - 1) := by
      rw [← mul_add]
      congr 1
      have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p hp.pos
      omega
    linarith [ih hmk']

private theorem sum_range_even_pow_mul_sq_sub_one (p k : ℕ) (hp : 1 ≤ p) :
    (∑ j ∈ Finset.range k, p ^ (2 * j)) * (p ^ 2 - 1) = p ^ (2 * k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ p ^ 2 := by nlinarith
    have h2 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow (2 * k) p hp
    have h3 : p ^ (2 * k) * (p ^ 2 - 1) = p ^ (2 * (k + 1)) - p ^ (2 * k) := by
      rw [Nat.mul_sub_one, ← pow_add, Nat.mul_add]
    have hle : p ^ (2 * k) ≤ p ^ (2 * (k + 1)) :=
      Nat.pow_le_pow_right hp (by omega)
    omega

/-- **Corollary 23** in cleared-denominator form: For every prime `p` and `k : ℕ`,
`(∑_{x ∈ ZMod (p^k)} deg(x)) * (p + 1) = 2 * p^(2k) - 2`. -/
theorem corollary_7_sum_degrees_zmod_prime_pow_mul {p k : ℕ} (hp : p.Prime) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    (∑ x : ZMod (p ^ k), (addOrderDivisorGraph (ZMod (p ^ k))).degree x) * (p + 1) =
      2 * p ^ (2 * k) - 2 := by
  intro
  let degFn : ℕ → ℕ := fun m ↦
    m + (∑ d ∈ (p ^ k / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m
  have hsum_eq :
      ∑ x : ZMod (p ^ k), (addOrderDivisorGraph (ZMod (p ^ k))).degree x =
        ∑ m ∈ (p ^ k).divisors, degFn m * Nat.totient m := by
    calc
      ∑ x : ZMod (p ^ k), (addOrderDivisorGraph (ZMod (p ^ k))).degree x
          = ∑ x : ZMod (p ^ k), degFn (addOrderOf x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            exact theorem_4_degree_zmod x rfl
      _ = ∑ m ∈ (p ^ k).divisors, degFn m * Nat.totient m :=
            sum_zmod_by_addOrderOf degFn
  rw [hsum_eq, Nat.sum_divisors_prime_pow hp]
  have hrange :
      ∑ i ∈ Finset.range (k + 1), degFn (p ^ i) * Nat.totient (p ^ i) =
        (p ^ k - 1) +
          ∑ j ∈ Finset.range k, (p ^ k + p ^ j - p ^ (j + 1)) * (p ^ j * (p - 1)) := by
    rw [Finset.sum_range_succ']
    have h0 : degFn (p ^ 0) * Nat.totient (p ^ 0) = p ^ k - 1 := by
      have hsum0 := sum_divisors_prime_pow_totient_mul hp (Nat.zero_le k)
      change
        (p ^ 0 + (∑ d ∈ (p ^ k / p ^ 0).divisors, Nat.totient (d * p ^ 0)) -
            2 * Nat.totient (p ^ 0)) * Nat.totient (p ^ 0) = p ^ k - 1
      rw [hsum0]
      simp
      omega
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j + 1 ≤ k := Finset.mem_range.mp hj
    have hsumj := sum_divisors_prime_pow_totient_mul hp hjk
    have htot : Nat.totient (p ^ (j + 1)) = p ^ j * (p - 1) :=
      Nat.totient_prime_pow_succ hp j
    dsimp [degFn]
    rw [hsumj, htot]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpow_j : p ^ j * p = p ^ (j + 1) := by rw [← pow_succ]
    have hle1 : p ^ j ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp.pos (Nat.le_succ j)
    have hle2 : p ^ (j + 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos hjk
    have hsub : p ^ j * (p - 1) = p ^ (j + 1) - p ^ j := by
      rw [Nat.mul_sub_one, hpow_j]
    congr 1
    omega
  rw [hrange]
  have haux := sum_range_degree_prime_pow_aux hp (le_refl k)
  have hgeom := sum_range_even_pow_mul_sq_sub_one p k hp.pos
  have hp1 : 1 ≤ p := hp.pos
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hp2k1 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow (2 * k) p hp.pos
  have hpk_sq : (p ^ k - 1) + p ^ k * (p ^ k - 1) = p ^ (2 * k) - 1 := by
    have hmul : p ^ k * p ^ k = p ^ (2 * k) := by rw [two_mul, pow_add]
    have h1 : p ^ k * (p ^ k - 1) = p ^ (2 * k) - p ^ k := by
      rw [Nat.mul_sub_one, hmul]
    have hle : p ^ k ≤ p ^ (2 * k) := by
      rw [← hmul]
      exact Nat.le_mul_of_pos_left _ hpk1
    omega
  have hsq_factor : (p - 1) ^ 2 * (p + 1) = (p ^ 2 - 1) * (p - 1) := by
    have hp2_1 : 1 ≤ p ^ 2 := by nlinarith
    zify [hp1, hp2_1]
    ring
  have hgeom_mul :
      (∑ j ∈ Finset.range k, p ^ (2 * j)) * (p - 1) ^ 2 * (p + 1) =
        (p ^ (2 * k) - 1) * (p - 1) := by
    rw [mul_assoc, hsq_factor, ← mul_assoc, hgeom]
  have htotal_mul :
      ((p ^ k - 1) +
          ∑ j ∈ Finset.range k, (p ^ k + p ^ j - p ^ (j + 1)) * (p ^ j * (p - 1))) * (p + 1) +
        (p ^ (2 * k) - 1) * (p - 1) =
          (p ^ (2 * k) - 1) * (p + 1) := by
    rw [← hgeom_mul, ← add_mul, add_assoc, haux, hpk_sq]
  have hdiff :
      (p ^ (2 * k) - 1) * (p + 1) =
        (p ^ (2 * k) - 1) * (p - 1) + (2 * p ^ (2 * k) - 2) := by
    have hp_split : p + 1 = (p - 1) + 2 := by omega
    rw [hp_split, mul_add]
    omega
  omega

/-- **Corollary 23**: For every prime `p` and `k : ℕ`,
`∑_{x ∈ ZMod (p^k)} deg(x) = (2 * p^(2k) - 2) / (p + 1)`. -/
theorem corollary_7_sum_degrees_zmod_prime_pow {p k : ℕ} (hp : p.Prime) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ∑ x : ZMod (p ^ k), (addOrderDivisorGraph (ZMod (p ^ k))).degree x =
      (2 * p ^ (2 * k) - 2) / (p + 1) := by
  intro
  have h :
      (∑ x : ZMod (p ^ k), (addOrderDivisorGraph (ZMod (p ^ k))).degree x) * (p + 1) =
        2 * p ^ (2 * k) - 2 :=
    corollary_7_sum_degrees_zmod_prime_pow_mul hp
  rw [← h, Nat.mul_div_cancel _ (by omega)]

/-- **Corollary 24** in cleared-denominator form:
`(∑_{x ∈ ZMod (2^k)} deg(x)) * 3 = 2^(2k + 1) - 2`. -/
theorem corollary_9_sum_degrees_zmod_two_pow_mul (k : ℕ) :
    (∑ x : ZMod (2 ^ k), (addOrderDivisorGraph (ZMod (2 ^ k))).degree x) * 3 =
      2 ^ (2 * k + 1) - 2 := by
  have h :
      (∑ x : ZMod (2 ^ k), (addOrderDivisorGraph (ZMod (2 ^ k))).degree x) * (2 + 1) =
        2 * 2 ^ (2 * k) - 2 :=
    corollary_7_sum_degrees_zmod_prime_pow_mul (k := k) Nat.prime_two
  rwa [← pow_succ'] at h

/-- **Corollary 24**: For every `k : ℕ`,
`∑_{x ∈ ZMod (2^k)} deg(x) = (2^(2k + 1) - 2) / 3`. -/
theorem corollary_9_sum_degrees_zmod_two_pow (k : ℕ) :
    ∑ x : ZMod (2 ^ k), (addOrderDivisorGraph (ZMod (2 ^ k))).degree x =
      (2 ^ (2 * k + 1) - 2) / 3 := by
  rw [← corollary_9_sum_degrees_zmod_two_pow_mul k, Nat.mul_div_cancel _ (by decide)]

private theorem sum_range_pow_mul_totient_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), p ^ i * Nat.totient (p ^ i)) * (p + 1) =
      p ^ (2 * k + 1) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.totient_prime_pow_succ hp k]
    have hp1 : 1 ≤ p := hp.pos
    have hp2_1 : 1 ≤ p ^ 2 := by nlinarith
    have hterm :
        p ^ (k + 1) * (p ^ k * (p - 1)) * (p + 1) =
          p ^ (2 * (k + 1) + 1) - p ^ (2 * k + 1) := by
      have hfactor : (p - 1) * (p + 1) = p ^ 2 - 1 := by
        zify [hp1, hp2_1]
        ring
      calc
        p ^ (k + 1) * (p ^ k * (p - 1)) * (p + 1)
            = (p ^ (k + 1) * p ^ k) * ((p - 1) * (p + 1)) := by ring
        _ = p ^ (2 * k + 1) * (p ^ 2 - 1) := by
              rw [← pow_add, hfactor]
              ring_nf
        _ = p ^ (2 * (k + 1) + 1) - p ^ (2 * k + 1) := by
              rw [Nat.mul_sub_one, ← pow_add]
              ring_nf
    have hle : p ^ (2 * k + 1) ≤ p ^ (2 * (k + 1) + 1) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    omega

/-- **Corollary 25** in cleared-denominator form: For every prime `p` and `k : ℕ`,
`(∑_{x ∈ ZMod (p^k)} o(x)) * (p + 1) = p^(2k + 1) + 1`. -/
theorem corollary_10_sum_addOrderOf_zmod_prime_pow_mul {p k : ℕ} (hp : p.Prime) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    (∑ x : ZMod (p ^ k), addOrderOf x) * (p + 1) = p ^ (2 * k + 1) + 1 := by
  intro
  rw [sum_zmod_by_addOrderOf (fun m ↦ m), Nat.sum_divisors_prime_pow hp]
  exact sum_range_pow_mul_totient_prime_pow hp k

/-- **Corollary 25**: For every prime `p` and `k : ℕ`,
`∑_{x ∈ ZMod (p^k)} o(x) = (p^(2k + 1) + 1) / (p + 1)`. -/
theorem corollary_10_sum_addOrderOf_zmod_prime_pow {p k : ℕ} (hp : p.Prime) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ∑ x : ZMod (p ^ k), addOrderOf x = (p ^ (2 * k + 1) + 1) / (p + 1) := by
  intro
  have h : (∑ x : ZMod (p ^ k), addOrderOf x) * (p + 1) = p ^ (2 * k + 1) + 1 :=
    corollary_10_sum_addOrderOf_zmod_prime_pow_mul hp
  rw [← h, Nat.mul_div_cancel _ (by omega)]

/-- **Corollary 26** in cleared-denominator form:
`(∑_{x ∈ ZMod (2^k)} o(x)) * 3 = 2^(2k + 1) + 1`. -/
theorem corollary_11_sum_addOrderOf_zmod_two_pow_mul (k : ℕ) :
    (∑ x : ZMod (2 ^ k), addOrderOf x) * 3 = 2 ^ (2 * k + 1) + 1 :=
  corollary_10_sum_addOrderOf_zmod_prime_pow_mul (k := k) Nat.prime_two

/-- **Corollary 26**: For every `k : ℕ`,
`∑_{x ∈ ZMod (2^k)} o(x) = (2^(2k + 1) + 1) / 3`. -/
theorem corollary_11_sum_addOrderOf_zmod_two_pow (k : ℕ) :
    ∑ x : ZMod (2 ^ k), addOrderOf x = (2 ^ (2 * k + 1) + 1) / 3 := by
  rw [← corollary_11_sum_addOrderOf_zmod_two_pow_mul k, Nat.mul_div_cancel _ (by decide)]

/-- **Corollary 27**: For every `k : ℕ`,
`1 + ∑_{x ∈ ZMod (2^k)} deg(x) = ∑_{x ∈ ZMod (2^k)} o(x)`. -/
theorem corollary_12_one_add_sum_degrees_eq_sum_addOrderOf_zmod_two_pow (k : ℕ) :
    1 + ∑ x : ZMod (2 ^ k), (addOrderDivisorGraph (ZMod (2 ^ k))).degree x =
      ∑ x : ZMod (2 ^ k), addOrderOf x := by
  have h1 := corollary_9_sum_degrees_zmod_two_pow_mul k
  have h2 := corollary_11_sum_addOrderOf_zmod_two_pow_mul k
  have hge : 2 ≤ 2 ^ (2 * k + 1) := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ### Theorem 29, Example 28, and Corollary 30 -/

/-- **Theorem 29** in doubled form (Handshaking Lemma):
`2 * |E(OD(ZMod n))| = ∑_{m ∣ n} (m + (∑_{λ ∣ n/m} φ(λ m)) - 2φ(m)) φ(m)`. -/
theorem theorem_13_two_mul_card_edgeFinset_zmod (n : ℕ) [NeZero n] :
    2 * #(addOrderDivisorGraph (ZMod n)).edgeFinset =
      ∑ m ∈ n.divisors,
        (m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m) *
          Nat.totient m := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  let degFn : ℕ → ℕ := fun m ↦
    m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m
  calc
    ∑ x : ZMod n, (addOrderDivisorGraph (ZMod n)).degree x
        = ∑ x : ZMod n, degFn (addOrderOf x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          exact theorem_4_degree_zmod x rfl
    _ = ∑ m ∈ n.divisors, degFn m * Nat.totient m :=
          sum_zmod_by_addOrderOf degFn

/-- **Theorem 29**: The size of `addOrderDivisorGraph (ZMod n)` is
`|E(OD(ZMod n))| = (∑_{m ∣ n} (m + (∑_{λ ∣ n/m} φ(λ m)) - 2φ(m)) φ(m)) / 2`. -/
theorem theorem_13_card_edgeFinset_zmod (n : ℕ) [NeZero n] :
    #(addOrderDivisorGraph (ZMod n)).edgeFinset =
      (∑ m ∈ n.divisors,
        (m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m) *
          Nat.totient m) / 2 := by
  rw [← theorem_13_two_mul_card_edgeFinset_zmod n, Nat.mul_div_cancel_left _ (by decide)]

/-- **Theorem 29** in `ℤ`. -/
theorem theorem_13_two_mul_card_edgeFinset_zmod_int (n : ℕ) [NeZero n] :
    (2 * #(addOrderDivisorGraph (ZMod n)).edgeFinset : ℤ) =
      ∑ m ∈ n.divisors,
        ((m : ℤ) + (∑ d ∈ (n / m).divisors, (Nat.totient (d * m) : ℤ)) -
          2 * (Nat.totient m : ℤ)) * (Nat.totient m : ℤ) := by
  rw [← Nat.cast_two, ← Nat.cast_mul, theorem_13_two_mul_card_edgeFinset_zmod n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ∣ n := Nat.dvd_of_mem_divisors hm
  have hle1 : Nat.totient m ≤ m := Nat.totient_le m
  have hle2 : Nat.totient m ≤ ∑ d ∈ (n / m).divisors, Nat.totient (d * m) :=
    totient_le_sum_divisors_div_totient_mul (NeZero.ne n) hmn
  rw [Nat.cast_mul, ← Nat.cast_sum]
  congr 1
  omega

/-- **Example 28** (lines 544--571): The size of `addOrderDivisorGraph (ZMod 6)` is `11`
(`(5 + 4 + 3 + 3 + 3 + 4) / 2 = 11`). -/
theorem example_28_card_edgeFinset_zmod_six :
    #(addOrderDivisorGraph (ZMod 6)).edgeFinset = 11 := by
  rw [theorem_13_card_edgeFinset_zmod 6]
  decide

/-- **Corollary 30** in cleared-denominator form: For every prime `p` and `k : ℕ`,
`|E(OD(ZMod (p^k)))| * (p + 1) = p^(2k) - 1`. -/
theorem corollary_14_card_edgeFinset_zmod_prime_pow_mul {p k : ℕ} (hp : p.Prime) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    #(addOrderDivisorGraph (ZMod (p ^ k))).edgeFinset * (p + 1) = p ^ (2 * k) - 1 := by
  intro
  have hdeg :
      (∑ x : ZMod (p ^ k), (addOrderDivisorGraph (ZMod (p ^ k))).degree x) * (p + 1) =
        2 * p ^ (2 * k) - 2 :=
    corollary_7_sum_degrees_zmod_prime_pow_mul hp
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, mul_assoc] at hdeg
  omega

/-- **Corollary 30**: For every prime `p` and `k : ℕ`, the size of
`addOrderDivisorGraph (ZMod (p ^ k))` is `(p^(2k) - 1) / (p + 1)`. -/
theorem corollary_14_card_edgeFinset_zmod_prime_pow {p k : ℕ} (hp : p.Prime) :
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    #(addOrderDivisorGraph (ZMod (p ^ k))).edgeFinset = (p ^ (2 * k) - 1) / (p + 1) := by
  intro
  have h : #(addOrderDivisorGraph (ZMod (p ^ k))).edgeFinset * (p + 1) = p ^ (2 * k) - 1 :=
    corollary_14_card_edgeFinset_zmod_prime_pow_mul hp
  rw [← h, Nat.mul_div_cancel _ (by omega)]

end Papers.arxiv_2408_14104
