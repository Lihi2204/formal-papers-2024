module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrzej Kukla and Piotr Miska,
"On practical sets and $A$-practical numbers", arXiv:2405.18225 (v1),
https://arxiv.org/abs/2405.18225. Original paper copyright (c) 2024 Andrzej Kukla and Piotr Miska,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2405_18225.PracticalSets

/-!
# $A$-Practical Numbers and the Partial Order $\prec$

This module formalizes Section 3 (including Subsection 3.1) of Andrzej Kukla and Piotr Miska,
*"On practical sets and $A$-practical numbers"* (`arXiv:2405.18225v1`).

Given `A : Set ℕ+`, a positive integer `n : ℕ+` is *$A$-practical* (`IsAPractical A n`, with
`practicalOf A` denoting $\Pr(A)$) when $D(n) \cap A$ is a practical set. Subsection 3.1
studies the partial order $A \prec A'$ (`PracticalLe`, scoped infix `≺ₚ`), defined by
$A \subseteq A'$ and $\Pr(A) \subseteq \Pr(A')$, establishing minimal and maximal bounds for every
set, single-element expansion and removal criteria, step-by-step extension, and the complete
classification of $\Pr(A)$ across $\{1, 2, 3\} \prec \{2^n 3^\varepsilon\} \prec \{2^n 3^m\}$ and
its finite initial segments.

## Main declarations

- **Elementary characterizations and divisor sets (Section 3)**:
  `isAPractical_iff_inter_eq_empty_of_one_notMem`, `practicalOf_eq_of_one_notMem`,
  `isAPractical_iff_inter_eq_singleton_one`, `practicalOf_eq_of_one_mem_two_notMem`,
  `isAPractical_divisorsSet_iff_gcd`, `isAPractical_divisorsSet_comm`,
  `isAPractical_divisorsSet_tfae`, `twoPowSet`, `isAPractical_divisorsSet_two_pow`,
  `practicalOf_divisorsSet_two_pow`, `isAPractical_twoPowSet`,
  `practicalOf_twoPowSet`, `two_pow_isAPractical_divisorsSet`,
  `not_isAPractical_of_odd_prime_mem`, `isAPractical_of_prime_notMem`,
  `isAPractical_of_odd_prime_notMem`, `odd_prime_isAPractical_iff_notMem`,
  `isAPractical_iff_isPractical_of_divisorsSet_subset`,
  `isAPractical_iff_isQuasiPractical_of_properDivisorsSet_subset`.
- **Minimal and maximal elements for $\prec$ (Subsection 3.1)**:
  `practicalLe_union_singleton_one`, `IsPracticalMinimal`,
  `isPracticalMinimal_iff_divisorsSet_inter`, `isPracticalMinimal_of_subset_primes`,
  `practicalOf_eq_of_subset_submonoid_closure`,
  `practicalLe_of_subset_submonoid_closure`, `IsPracticalMaximal`,
  `practicalOf_sUnion_chain`, `exists_minimal_and_maximal_practicalLe`.
- **Expansion, coprime-quotient LCMs, and step-by-step extension**:
  `practicalLe_union_singleton_of_sigma_bound`,
  `practicalLe_union_singleton_of_int_sigma_bound`,
  `practicalLe_union_smallest_missing_two_pow`,
  `practicalLe_union_singleton_iff_mul_mem`,
  `isAPractical_mul_union_singleton_of_mem_both`,
  `practicalLe_union_singleton_of_mem_and_le_setSum`,
  `coprimeQuotientLcm`, `finsetLcm`,
  `practicalLe_union_singleton_iff_coprimeQuotientLcm`,
  `practicalLe_union_singleton_iff_finset_lcm_of_coprime`,
  `minSdiff`, `practicalLe_union_min_sdiff`.
- **The $3$-smooth hierarchy and removal theorems**:
  `oneTwoThreeSet`, `twoPowThreeEpsSet`, `twoThreeSmoothSet`,
  `nthTwoThreeSmooth`, `twoThreeSmoothPrefix`,
  `practicalOf_twoThreeSmoothSet_eq`, `practicalOf_twoPowThreeEpsSet_eq`,
  `practicalOf_twoThreeSmoothPrefix_eq`, `practicalOf_oneTwoThreeSet_eq`,
  `practicalLe_oneTwoThree_twoPowThreeEps`,
  `practicalLe_twoPowThreeEps_twoThreeSmooth`, `isPracticalMaximal_twoThreeSmoothSet`,
  `practicalOf_union_singleton_subset_of_gt_max`,
  `practicalOf_union_singleton_subset_of_forall_lt`,
  `mul_mem_practicalOf_of_sup_sdiff_le`,
  `practicalOf_union_singleton_eq_of_sup_sdiff_le`.

## Source correspondence

- `arXiv:2405.18225v1`, Section 3:
  - `\label{4: 1 and 2 characterization}`: `isAPractical_iff_inter_eq_empty_of_one_notMem`,
    `practicalOf_eq_of_one_notMem`, `isAPractical_iff_inter_eq_singleton_one`,
    `practicalOf_eq_of_one_mem_two_notMem`.
  - `\label{4: D(n) theorem}` and powers-of-two corollary: `isAPractical_divisorsSet_iff_gcd`,
    `isAPractical_divisorsSet_comm`, `isAPractical_divisorsSet_tfae`, `twoPowSet`,
    `isAPractical_divisorsSet_two_pow`, `practicalOf_divisorsSet_two_pow`,
    `isAPractical_twoPowSet`, `practicalOf_twoPowSet`,
    `two_pow_isAPractical_divisorsSet`.
  - `\label{4: prime observation}`: `not_isAPractical_of_odd_prime_mem`,
    `isAPractical_of_prime_notMem`, `isAPractical_of_odd_prime_notMem`,
    `odd_prime_isAPractical_iff_notMem`.
  - `\label{4: S(n) subset of A}`: `isAPractical_iff_isPractical_of_divisorsSet_subset`,
    `isAPractical_iff_isQuasiPractical_of_properDivisorsSet_subset`.
- `arXiv:2405.18225v1`, Subsection 3.1:
  - `\label{4: minimal maximal corrolary}`: `practicalLe_union_singleton_one`,
    `IsPracticalMinimal`, `isPracticalMinimal_iff_divisorsSet_inter`,
    `isPracticalMinimal_of_subset_primes`,
    `practicalOf_eq_of_subset_submonoid_closure`,
    `practicalLe_of_subset_submonoid_closure`.
  - `\label{4: minimal maximal theorem}`: `IsPracticalMaximal`,
    `practicalOf_sUnion_chain`, `exists_minimal_and_maximal_practicalLe`.
  - `\label{4: expand theorem}` and $2^n$ corollary:
    `practicalLe_union_singleton_of_sigma_bound`,
    `practicalLe_union_singleton_of_int_sigma_bound`,
    `practicalLe_union_smallest_missing_two_pow`.
  - `\label{4: expand theorem 2}` and remarks: `practicalLe_union_singleton_iff_mul_mem`,
    `isAPractical_mul_union_singleton_of_mem_both`,
    `practicalLe_union_singleton_of_mem_and_le_setSum`, `coprimeQuotientLcm`,
    `finsetLcm`, `practicalLe_union_singleton_iff_coprimeQuotientLcm`,
    `practicalLe_union_singleton_iff_finset_lcm_of_coprime`.
  - `\label{4: step by step theorem}`: `minSdiff`, `practicalLe_union_min_sdiff`.
  - `\label{4: 1 2 3 example}`, $3$-smooth maximality, and `\label{4: 1 2 3 example extended}`:
    `oneTwoThreeSet`, `twoPowThreeEpsSet`, `twoThreeSmoothSet`,
    `practicalOf_oneTwoThreeSet_eq`, `practicalOf_twoPowThreeEpsSet_eq`,
    `practicalOf_twoThreeSmoothSet_eq`, `practicalLe_oneTwoThree_twoPowThreeEps`,
    `practicalLe_twoPowThreeEps_twoThreeSmooth`, `isPracticalMaximal_twoThreeSmoothSet`,
    `nthTwoThreeSmooth`, `twoThreeSmoothPrefix`,
    `practicalOf_twoThreeSmoothPrefix_eq`.
  - Removal theorems: `practicalOf_union_singleton_subset_of_gt_max`,
    `practicalOf_union_singleton_subset_of_forall_lt`,
    `mul_mem_practicalOf_of_sup_sdiff_le`,
    `practicalOf_union_singleton_eq_of_sup_sdiff_le`.

## Formalization Notes

- **Chain union in `\label{4: minimal maximal theorem}`**:
  $\Pr(\bigcup_{B \in \mathcal{C}} B) = \bigcup_{B \in \mathcal{C}} \Pr(B)$ requires the
  $\prec$-chain $\mathcal{C}$ to be nonempty (`practicalOf_sUnion_chain`), since
  $\Pr(\emptyset) = \mathbb{N}^+$; in Zorn's lemma, the empty chain is bounded above by $A$.
- **First remark after `\label{4: expand theorem 2}`**: When $b n \notin \Pr(A)$, the implication
  $b n \in \Pr(A) \Rightarrow b n \in \Pr(A \cup \{n\})$ holds vacuously while
  $a b n \in \Pr(A) \Rightarrow a b n \in \Pr(A \cup \{n\})$ can fail (e.g. $A = \{1, 2, 4, 5\}$,
  $n = 15$, $b = 1$, $a = 4$: $15 \notin \Pr(A)$, yet $60 \in \Pr(A) \setminus \Pr(A \cup \{15\})$).
  Assuming both $b n \in \Pr(A)$ and $b n \in \Pr(A \cup \{n\})$
  (`isAPractical_mul_union_singleton_of_mem_both`) matches the First Extension Lemma argument.
- **Second remark after `\label{4: expand theorem 2}`**: Reducing the multiplier test to LCMs from
  $A \setminus D(n)$ requires ranging over *finite* subsets $F \subseteq A \setminus D(n)$ and
  taking $\mathrm{lcm}_{d \in F} (d / \gcd(d, n))$ (`coprimeQuotientLcm`), since $d \mid a n$
  is equivalent to $(d / \gcd(d, n)) \mid a$. For $A = \{1, 2, 4, 8, 11, 16, 32\}$ and $n = 44$,
  every subset LCM $a \in \{1, 8, 16, 32\}$ of $A \setminus D(44)$ satisfies
  $44 a \in \Pr(A) \Rightarrow 44 a \in \Pr(A \cup \{44\})$, whereas at $a = 8 / \gcd(8, 44) = 2$
  one has $88 \in \Pr(A) \setminus \Pr(A \cup \{44\})$. When every $d \in A \setminus D(n)$ is
  coprime to $n$, this specializes to $\mathrm{lcm}(F)$
  (`practicalLe_union_singleton_iff_finset_lcm_of_coprime`).
- **Redundant $n \notin A$ assumptions**: In `\label{4: expand theorem 2}`, its LCM remark, and the
  first claim of the final removal theorem, $n \notin A$ is mathematically unneeded and omitted.
-/

@[expose] public section

namespace Papers.arxiv_2405_18225

/-! ### Elementary Characterizations and Divisor Sets -/

section ElementaryAPractical

/-- If `1 ∉ A`, then `n` is `A`-practical if and only if `divisorsSet n ∩ A = ∅`. -/
theorem isAPractical_iff_inter_eq_empty_of_one_notMem {A : Set ℕ+} (h1 : (1 : ℕ+) ∉ A) (n : ℕ+) :
    IsAPractical A n ↔ divisorsSet n ∩ A = ∅ := by
  rw [isAPractical_iff]
  refine ⟨fun hp ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_,
    fun h ↦ h ▸ isPracticalSet_empty⟩
  exact h1 (hp.one_mem_of_nonempty ⟨x, hx⟩).2

/-- If `1 ∉ A`, then `practicalOf A` consists of those `n` with no divisors in `A`. -/
theorem practicalOf_eq_of_one_notMem {A : Set ℕ+} (h1 : (1 : ℕ+) ∉ A) :
    practicalOf A = {n : ℕ+ | divisorsSet n ∩ A = ∅} := by
  ext n
  rw [mem_practicalOf, Set.mem_ofPred_eq, isAPractical_iff_inter_eq_empty_of_one_notMem h1]

/-- If `1 ∈ A` and `2 ∉ A`, then `n` is `A`-practical if and only if `divisorsSet n ∩ A = {1}`. -/
theorem isAPractical_iff_inter_eq_singleton_one {A : Set ℕ+} (h1 : (1 : ℕ+) ∈ A)
    (h2 : (2 : ℕ+) ∉ A) (n : ℕ+) :
    IsAPractical A n ↔ divisorsSet n ∩ A = {1} := by
  rw [isAPractical_iff]
  have h1_mem : (1 : ℕ+) ∈ divisorsSet n ∩ A := ⟨one_mem_divisorsSet n, h1⟩
  refine ⟨fun hp ↦ Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr ?_)
    (Set.singleton_subset_iff.mpr h1_mem), fun h ↦ by rw [h, isPracticalSet_singleton_iff]⟩
  by_contra hx1
  exact h2 (hp.two_mem_of_nontrivial ⟨x, hx, 1, h1_mem, hx1⟩).2

/-- If `1 ∈ A` and `2 ∉ A`, then `practicalOf A = {n | divisorsSet n ∩ A = {1}}`. -/
theorem practicalOf_eq_of_one_mem_two_notMem {A : Set ℕ+} (h1 : (1 : ℕ+) ∈ A)
    (h2 : (2 : ℕ+) ∉ A) :
    practicalOf A = {n : ℕ+ | divisorsSet n ∩ A = {1}} := by
  ext n
  rw [mem_practicalOf, Set.mem_ofPred_eq, isAPractical_iff_inter_eq_singleton_one h1 h2]

/-- A positive integer `n` is `divisorsSet m`-practical if and only if `gcd n m` is practical. -/
theorem isAPractical_divisorsSet_iff_gcd (n m : ℕ+) :
    IsAPractical (divisorsSet m) n ↔ IsPractical (PNat.gcd n m) := by
  rw [isAPractical_iff, divisorsSet_inter_divisorsSet_eq_gcd,
    ← isPractical_iff_isPracticalSet_divisorsSet]

/-- Symmetry of mutual divisor-set practicality: `n` is `divisorsSet m`-practical if and only if
`m` is `divisorsSet n`-practical. -/
theorem isAPractical_divisorsSet_comm (n m : ℕ+) :
    IsAPractical (divisorsSet m) n ↔ IsAPractical (divisorsSet n) m := by
  rw [isAPractical_iff, isAPractical_iff, Set.inter_comm]

/-- Equivalence of `IsAPractical (divisorsSet m) n`, `IsAPractical (divisorsSet n) m`, and
`IsPractical (PNat.gcd n m)`. -/
theorem isAPractical_divisorsSet_tfae (n m : ℕ+) :
    List.TFAE [IsAPractical (divisorsSet m) n,
      IsAPractical (divisorsSet n) m,
      IsPractical (PNat.gcd n m)] := by
  have h12 := isAPractical_divisorsSet_comm n m
  have h13 := isAPractical_divisorsSet_iff_gcd n m
  have h23 :=
    (PNat.eq (by rw [PNat.gcd_coe, PNat.gcd_coe, Nat.gcd_comm]) : PNat.gcd m n = PNat.gcd n m) ▸
      isAPractical_divisorsSet_iff_gcd m n
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    iff_self, true_and, and_true]
  exact ⟨⟨h12, h13⟩, ⟨h12.symm, h23⟩, h13.symm, h23.symm⟩

/-- The infinite set $D(2^\infty) = \{2^n : n \in \mathbb{N}\}$ of powers of `2` in `ℕ+`. -/
def twoPowSet : Set ℕ+ := Set.range fun n : ℕ ↦ (2 : ℕ+) ^ n

theorem twoPowSet_def : twoPowSet = Set.range fun n : ℕ ↦ (2 : ℕ+) ^ n := rfl

@[simp, grind =]
theorem mem_twoPowSet {x : ℕ+} : x ∈ twoPowSet ↔ ∃ n : ℕ, (2 : ℕ+) ^ n = x := Set.mem_range

/-- Every positive integer `m` is `divisorsSet (2 ^ k)`-practical for every `k : ℕ`. -/
theorem isAPractical_divisorsSet_two_pow (k : ℕ) (m : ℕ+) :
    IsAPractical (divisorsSet ((2 : ℕ+) ^ k)) m := by
  rw [isAPractical_divisorsSet_iff_gcd]
  have hdvd : (PNat.gcd m ((2 : ℕ+) ^ k) : ℕ) ∣ 2 ^ k := by
    simpa only [PNat.dvd_iff, PNat.pow_coe, PNat.val_ofNat] using
      PNat.gcd_dvd_right m ((2 : ℕ+) ^ k)
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, _, hj⟩
  rw [show PNat.gcd m ((2 : ℕ+) ^ k) = (2 : ℕ+) ^ j from
    PNat.eq (by rw [hj, PNat.pow_coe, PNat.val_ofNat])]
  exact IsPractical.two_pow j

/-- Every positive integer belongs to `practicalOf (divisorsSet (2 ^ k))`. -/
@[simp]
theorem practicalOf_divisorsSet_two_pow (k : ℕ) :
    practicalOf (divisorsSet ((2 : ℕ+) ^ k)) = Set.univ :=
  Set.eq_univ_of_forall (isAPractical_divisorsSet_two_pow k)

/-- Every positive integer `m` is `twoPowSet`-practical ($D(2^\infty)$-practical). -/
theorem isAPractical_twoPowSet (m : ℕ+) : IsAPractical twoPowSet m := by
  have heq : divisorsSet m ∩ twoPowSet = divisorsSet m ∩ divisorsSet ((2 : ℕ+) ^ (m : ℕ)) := by
    ext d
    simp only [Set.mem_inter_iff, mem_divisorsSet, mem_twoPowSet]
    refine ⟨fun ⟨hdm, j, hjd⟩ ↦ ⟨hdm, PNat.dvd_iff.mpr ?_⟩, fun ⟨hdm, hd2⟩ ↦ ?_⟩
    · subst hjd
      simp only [PNat.pow_coe, PNat.val_ofNat]
      have hjm : 2 ^ j ≤ (m : ℕ) := by
        simpa only [← PNat.coe_le_coe, PNat.pow_coe, PNat.val_ofNat] using PNat.le_of_dvd hdm
      exact Nat.pow_dvd_pow 2 ((Nat.lt_two_pow_self (n := j)).le.trans hjm)
    · have hd2' : (d : ℕ) ∣ 2 ^ (m : ℕ) := by
        simpa only [PNat.dvd_iff, PNat.pow_coe, PNat.val_ofNat] using hd2
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd2' with ⟨j, _, hj⟩
      exact ⟨hdm, j, PNat.eq (by rw [hj, PNat.pow_coe, PNat.val_ofNat])⟩
  rw [isAPractical_iff, heq, ← isAPractical_iff]
  exact isAPractical_divisorsSet_two_pow (m : ℕ) m

/-- Every positive integer belongs to `practicalOf twoPowSet`. -/
@[simp]
theorem practicalOf_twoPowSet : practicalOf twoPowSet = Set.univ :=
  Set.eq_univ_of_forall isAPractical_twoPowSet

/-- Every power of two `2 ^ m` is `divisorsSet n`-practical for every `n : ℕ+`. -/
theorem two_pow_isAPractical_divisorsSet (m : ℕ) (n : ℕ+) :
    IsAPractical (divisorsSet n) ((2 : ℕ+) ^ m) :=
  (isAPractical_divisorsSet_comm _ _).mpr (isAPractical_divisorsSet_two_pow m n)

/-- An odd prime `p ≥ 3` belonging to `A` is not `A`-practical. -/
theorem not_isAPractical_of_odd_prime_mem {A : Set ℕ+} {p : ℕ+} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hmem : p ∈ A) : ¬ IsAPractical A p := by
  rw [isAPractical_iff]
  intro hprac
  have hp_in : p ∈ divisorsSet p ∩ A := ⟨self_mem_divisorsSet p, hmem⟩
  have h1_in : (1 : ℕ+) ∈ divisorsSet p ∩ A := hprac.one_mem_of_nonempty ⟨p, hp_in⟩
  have hp_ne1 : p ≠ 1 := fun h ↦ absurd (h ▸ hp3 : (3 : ℕ+) ≤ 1) (by decide)
  have h2_in : (2 : ℕ+) ∈ divisorsSet p ∩ A :=
    hprac.two_mem_of_nontrivial ⟨p, hp_in, 1, h1_in, hp_ne1⟩
  rcases (divisorsSet_prime hp ▸ h2_in.1 : (2 : ℕ+) ∈ ({1, p} : Set ℕ+)) with h21 | h2p
  · exact absurd h21 (by decide)
  · exact absurd (h2p ▸ hp3 : (3 : ℕ+) ≤ 2) (by decide)

/-- Any prime `p` not belonging to `A` is `A`-practical. -/
theorem isAPractical_of_prime_notMem {A : Set ℕ+} {p : ℕ+} (hp : p.Prime) (hnot : p ∉ A) :
    IsAPractical A p := by
  rw [isAPractical_iff, divisorsSet_prime hp]
  by_cases h1 : (1 : ℕ+) ∈ A
  · have hinter : ({1, p} : Set ℕ+) ∩ A = {1} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hxA⟩ ↦ hx.resolve_right fun hxp ↦ hnot (hxp ▸ hxA),
        fun hx ↦ ⟨Or.inl hx, hx ▸ h1⟩⟩
    rw [hinter, isPracticalSet_singleton_iff]
  · have hinter : ({1, p} : Set ℕ+) ∩ A = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [hinter]; exact isPracticalSet_empty

/-- For an odd prime `p ≥ 3`, `p` is `A`-practical if and only if `p ∉ A`. -/
theorem odd_prime_isAPractical_iff_notMem {A : Set ℕ+} {p : ℕ+} (hp : p.Prime) (hp3 : 3 ≤ p) :
    IsAPractical A p ↔ p ∉ A :=
  ⟨fun h hpA ↦ not_isAPractical_of_odd_prime_mem hp hp3 hpA h, isAPractical_of_prime_notMem hp⟩

/-- An odd prime `p ≥ 3` not belonging to `A` is `A`-practical. -/
theorem isAPractical_of_odd_prime_notMem {A : Set ℕ+} {p : ℕ+} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hnot : p ∉ A) : IsAPractical A p :=
  (odd_prime_isAPractical_iff_notMem hp hp3).mpr hnot

/-- If `divisorsSet n ⊆ A`, then `n` is `A`-practical if and only if `n` is practical. -/
theorem isAPractical_iff_isPractical_of_divisorsSet_subset {A : Set ℕ+} {n : ℕ+}
    (h : divisorsSet n ⊆ A) : IsAPractical A n ↔ IsPractical n := by
  rw [isAPractical_iff, Set.inter_eq_self_of_subset_left h,
    isPractical_iff_isPracticalSet_divisorsSet]

/-- If `properDivisorsSet n ⊆ A` and `n ∉ A`, then `n` is `A`-practical if and only if `n` is
quasi-practical. -/
theorem isAPractical_iff_isQuasiPractical_of_properDivisorsSet_subset {A : Set ℕ+} {n : ℕ+}
    (hS : properDivisorsSet n ⊆ A) (hn : n ∉ A) :
    IsAPractical A n ↔ IsQuasiPractical n := by
  have hinter : divisorsSet n ∩ A = properDivisorsSet n := by
    rw [divisorsSet_eq_properDivisorsSet_union_singleton, Set.union_inter_distrib_right,
      Set.inter_eq_self_of_subset_left hS, Set.singleton_inter_of_notMem hn, Set.union_empty]
  rw [isAPractical_iff, hinter, isQuasiPractical_iff]

end ElementaryAPractical

/-! ### Minimal and Maximal Sets for $\prec$ -/

section MinimalAndMaximal

/-- Adjoining `1` always yields an extension in the partial order `≺ₚ`. -/
theorem practicalLe_union_singleton_one (A : Set ℕ+) : A ≺ₚ (A ∪ {1}) := by
  rw [practicalLe_iff]
  refine ⟨Set.subset_union_left, fun n hn ↦ ?_⟩
  by_cases h1 : (1 : ℕ+) ∈ A
  · rwa [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h1)]
  · rw [mem_practicalOf, isAPractical_iff_inter_eq_empty_of_one_notMem h1] at hn
    rw [mem_practicalOf, isAPractical_iff, Set.inter_union_distrib_left, hn, Set.empty_union,
      Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (one_mem_divisorsSet n)),
      isPracticalSet_singleton_iff]

/-- A set `A : Set ℕ+` is *minimal* with respect to `≺ₚ` if `B ≺ₚ A` implies `B = A`. -/
def IsPracticalMinimal (A : Set ℕ+) : Prop := ∀ B : Set ℕ+, B ≺ₚ A → B = A

theorem isPracticalMinimal_def (A : Set ℕ+) :
    IsPracticalMinimal A = ∀ B : Set ℕ+, B ≺ₚ A → B = A := rfl

@[simp, grind =]
theorem isPracticalMinimal_iff {A : Set ℕ+} :
    IsPracticalMinimal A ↔ ∀ B : Set ℕ+, B ≺ₚ A → B = A := Iff.rfl

/-- No `≺ₚ`-minimal set contains `1`. -/
theorem IsPracticalMinimal.one_notMem {A : Set ℕ+} (hmin : IsPracticalMinimal A) :
    (1 : ℕ+) ∉ A := by
  intro h1
  have hprec : (A \ {1}) ≺ₚ A := by
    simpa only [Set.sdiff_union_self,
      Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr h1)] using
      practicalLe_union_singleton_one (A \ {1})
  exact ((isPracticalMinimal_iff.mp hmin (A \ {1}) hprec).symm ▸ h1).2 rfl

/-- Characterization of `≺ₚ`-minimal sets: `A` is minimal if and only if no element of `A` has a
proper divisor in `A` (`divisorsSet a ∩ A = {a}` for all `a ∈ A`) and `A ≠ {1}`. -/
theorem isPracticalMinimal_iff_divisorsSet_inter {A : Set ℕ+} :
    IsPracticalMinimal A ↔ (∀ a ∈ A, divisorsSet a ∩ A = {a}) ∧ A ≠ {1} := by
  constructor
  · intro hmin
    have h1 : (1 : ℕ+) ∉ A := hmin.one_notMem
    refine ⟨fun a ha ↦ Set.Subset.antisymm (fun b hb ↦ Set.mem_singleton_iff.mpr ?_)
      (Set.singleton_subset_iff.mpr ⟨self_mem_divisorsSet a, ha⟩),
      fun heq ↦ h1 (heq ▸ Set.mem_singleton 1)⟩
    by_contra hba
    have hprec : (A \ {a}) ≺ₚ A := by
      rw [practicalLe_iff]
      refine ⟨Set.sdiff_subset, fun m hm ↦ ?_⟩
      have h1' : (1 : ℕ+) ∉ A \ {a} := fun h ↦ h1 h.1
      rw [mem_practicalOf, isAPractical_iff_inter_eq_empty_of_one_notMem h1'] at hm
      rw [mem_practicalOf, isAPractical_iff_inter_eq_empty_of_one_notMem h1]
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      by_cases hxa : x = a
      · exact Set.eq_empty_iff_forall_notMem.mp hm b
          ⟨mem_divisorsSet.mpr (dvd_trans (mem_divisorsSet.mp hb.1)
            (hxa ▸ mem_divisorsSet.mp hx.1)), hb.2, hba⟩
      · exact Set.eq_empty_iff_forall_notMem.mp hm x ⟨hx.1, hx.2, hxa⟩
    exact ((isPracticalMinimal_iff.mp hmin (A \ {a}) hprec).symm ▸ ha).2 rfl
  · rintro ⟨hinter, hne1⟩
    have h1 : (1 : ℕ+) ∉ A := fun h1A ↦ by
      have hex : ∃ a ∈ A, a ≠ 1 := by
        by_contra hall; push Not at hall
        exact hne1 (Set.Subset.antisymm (fun a ha ↦ Set.mem_singleton_iff.mpr (hall a ha))
          (Set.singleton_subset_iff.mpr h1A))
      rcases hex with ⟨a, haA, ha1⟩
      exact ha1 (Set.mem_singleton_iff.mp (hinter a haA ▸ ⟨one_mem_divisorsSet a, h1A⟩)).symm
    rw [isPracticalMinimal_iff]
    intro B hBA
    rw [practicalLe_iff] at hBA
    refine Set.Subset.antisymm hBA.1 fun a haA ↦ ?_
    by_contra haB
    have h1B : (1 : ℕ+) ∉ B := fun h ↦ h1 (hBA.1 h)
    have ha_pracB : a ∈ practicalOf B := by
      rw [mem_practicalOf, isAPractical_iff_inter_eq_empty_of_one_notMem h1B]
      refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have hxa : x = a :=
        Set.mem_singleton_iff.mp (hinter a haA ▸ (⟨hx.1, hBA.1 hx.2⟩ : x ∈ divisorsSet a ∩ A))
      exact haB (hxa ▸ hx.2)
    have ha_pracA := hBA.2 ha_pracB
    rw [mem_practicalOf, isAPractical_iff_inter_eq_empty_of_one_notMem h1, hinter a haA] at ha_pracA
    exact Set.singleton_ne_empty a ha_pracA

/-- Any subset of the prime numbers in `ℕ+` is `≺ₚ`-minimal. -/
theorem isPracticalMinimal_of_subset_primes {A : Set ℕ+} (hA : A ⊆ {p : ℕ+ | p.Prime}) :
    IsPracticalMinimal A := by
  have h1A : (1 : ℕ+) ∉ A := fun h1 ↦ Nat.not_prime_one (hA h1)
  rw [isPracticalMinimal_iff_divisorsSet_inter]
  refine ⟨fun p hpA ↦ ?_, fun heq ↦ h1A (heq ▸ Set.mem_singleton 1)⟩
  rw [divisorsSet_prime (hA hpA)]
  ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hx, hxA⟩ ↦ hx.resolve_left fun hx1 ↦ h1A (hx1 ▸ hxA),
    fun hxp ↦ ⟨Or.inr hxp, hxp ▸ hpA⟩⟩

private lemma eq_one_or_exists_mem_dvd_of_mem_closure {A : Set ℕ+} {x : ℕ+}
    (hx : x ∈ Submonoid.closure A) : x = 1 ∨ ∃ a ∈ A, a ∣ x := by
  induction hx using Submonoid.closure_induction with
  | mem a ha => exact Or.inr ⟨a, ha, dvd_rfl⟩
  | one => exact Or.inl rfl
  | mul u v _ _ ihu ihv =>
    rcases ihu with rfl | ⟨a, haA, hau⟩
    · simpa only [one_mul] using ihv
    · exact Or.inr ⟨a, haA, dvd_mul_of_dvd_left hau v⟩

/-- If `A` is `≺ₚ`-minimal and `A ⊆ A' ⊆ Submonoid.closure A \ {1}`, then
`practicalOf A = practicalOf A'`. -/
theorem practicalOf_eq_of_subset_submonoid_closure {A A' : Set ℕ+} (hmin : IsPracticalMinimal A)
    (hAA' : A ⊆ A') (hsub : A' ⊆ (Submonoid.closure A : Set ℕ+) \ {1}) :
    practicalOf A = practicalOf A' := by
  have h1A : (1 : ℕ+) ∉ A := hmin.one_notMem
  have h1A' : (1 : ℕ+) ∉ A' := fun h1 ↦ (hsub h1).2 rfl
  rw [practicalOf_eq_of_one_notMem h1A, practicalOf_eq_of_one_notMem h1A']
  ext m
  simp only [Set.mem_ofPred_eq, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff,
    mem_divisorsSet, not_and]
  refine ⟨fun hm x hxm hxA' ↦ ?_, fun hm a ham haA ↦ hm a ham (hAA' haA)⟩
  rcases hsub hxA' with ⟨hx_cl, hx_ne1⟩
  rcases (eq_one_or_exists_mem_dvd_of_mem_closure hx_cl).resolve_left hx_ne1 with ⟨a, haA, hax⟩
  exact hm a (dvd_trans hax hxm) haA

/-- If `A` is `≺ₚ`-minimal and `A ⊆ A' ⊆ Submonoid.closure A \ {1}`, then `A ≺ₚ A'`. -/
theorem practicalLe_of_subset_submonoid_closure {A A' : Set ℕ+} (hmin : IsPracticalMinimal A)
    (hAA' : A ⊆ A') (hsub : A' ⊆ (Submonoid.closure A : Set ℕ+) \ {1}) :
    A ≺ₚ A' :=
  practicalLe_iff.mpr ⟨hAA', (practicalOf_eq_of_subset_submonoid_closure hmin hAA' hsub).subset⟩

/-- A set `A : Set ℕ+` is *maximal* with respect to `≺ₚ` if `A ≺ₚ B` implies `B = A`. -/
def IsPracticalMaximal (A : Set ℕ+) : Prop := ∀ B : Set ℕ+, A ≺ₚ B → B = A

theorem isPracticalMaximal_def (A : Set ℕ+) :
    IsPracticalMaximal A = ∀ B : Set ℕ+, A ≺ₚ B → B = A := rfl

@[simp, grind =]
theorem isPracticalMaximal_iff {A : Set ℕ+} :
    IsPracticalMaximal A ↔ ∀ B : Set ℕ+, A ≺ₚ B → B = A := Iff.rfl

private instance : Std.Refl PracticalLe := ⟨practicalLe_refl⟩

private lemma exists_mem_chain_superset_finite {C : Set (Set ℕ+)} (hne : C.Nonempty)
    (hchain : IsChain PracticalLe C) {S : Set ℕ+} (hSfin : S.Finite) (hsub : S ⊆ ⋃₀ C) :
    ∃ B ∈ C, S ⊆ B := by
  classical
  have hmain : ∀ F : Finset ℕ+, (F : Set ℕ+) ⊆ ⋃₀ C → ∃ B ∈ C, (F : Set ℕ+) ⊆ B := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _; rcases hne with ⟨B₀, hB₀⟩; exact ⟨B₀, hB₀, by simp⟩
    | @insert x s _ ih =>
      intro hF
      rcases Set.mem_sUnion.mp (hF (Finset.mem_coe.mpr (Finset.mem_insert_self x s))) with
        ⟨B₁, hB₁, hxB₁⟩
      rcases ih ((Finset.coe_subset.mpr (Finset.subset_insert x s)).trans hF) with ⟨B₂, hB₂, hsB₂⟩
      rcases hchain.total hB₁ hB₂ with h12 | h21
      · exact ⟨B₂, hB₂, Finset.coe_insert x s ▸ Set.insert_subset (h12.subset hxB₁) hsB₂⟩
      · exact ⟨B₁, hB₁, Finset.coe_insert x s ▸ Set.insert_subset hxB₁ (hsB₂.trans h21.subset)⟩
  rcases hmain hSfin.toFinset (by rwa [Set.Finite.coe_toFinset]) with ⟨B, hBC, hFB⟩
  exact ⟨B, hBC, by rwa [Set.Finite.coe_toFinset] at hFB⟩

/-- For any nonempty `≺ₚ`-chain `C`, `practicalOf (⋃₀ C) = ⋃ B ∈ C, practicalOf B`. -/
theorem practicalOf_sUnion_chain {C : Set (Set ℕ+)} (hne : C.Nonempty)
    (hchain : IsChain PracticalLe C) :
    practicalOf (⋃₀ C) = ⋃ B ∈ C, practicalOf B := by
  ext n
  rcases exists_mem_chain_superset_finite hne hchain
    ((finite_divisorsSet n).inter_of_left _) Set.inter_subset_right with ⟨B₀, hB₀C, hB₀_sup⟩
  have hinter_eq : ∀ B ∈ C, B₀ ⊆ B → divisorsSet n ∩ B = divisorsSet n ∩ B₀ := fun B hBC hsub ↦
    Set.Subset.antisymm (fun x hx ↦ ⟨hx.1, hB₀_sup ⟨hx.1, Set.mem_sUnion_of_mem hx.2 hBC⟩⟩)
      (Set.inter_subset_inter_right _ hsub)
  have hinter_sUnion : divisorsSet n ∩ ⋃₀ C = divisorsSet n ∩ B₀ :=
    Set.Subset.antisymm (fun x hx ↦ ⟨hx.1, hB₀_sup hx⟩)
      (Set.inter_subset_inter_right _ (Set.subset_sUnion_of_mem hB₀C))
  simp only [mem_practicalOf, Set.mem_iUnion, exists_prop]
  rw [isAPractical_iff, hinter_sUnion, ← isAPractical_iff]
  refine ⟨fun hn ↦ ⟨B₀, hB₀C, hn⟩, fun ⟨B, hBC, hnB⟩ ↦ ?_⟩
  rcases hchain.total hBC hB₀C with hBB₀ | hB₀B
  · exact hBB₀.practicalOf_subset hnB
  · rwa [isAPractical_iff, hinter_eq B hBC hB₀B.subset, ← isAPractical_iff] at hnB

/-- Every set `A : Set ℕ+` admits a `≺ₚ`-minimal subset `A' ⊆ A` with `A' ≺ₚ A` and a
`≺ₚ`-maximal superset `A'' ⊇ A` with `A ≺ₚ A''`. -/
theorem exists_minimal_and_maximal_practicalLe (A : Set ℕ+) :
    ∃ A' A'' : Set ℕ+,
      A' ⊆ A ∧ A ⊆ A'' ∧ (A' ≺ₚ A) ∧ (A ≺ₚ A'') ∧
        IsPracticalMinimal A' ∧ IsPracticalMaximal A'' := by
  set A' : Set ℕ+ := {a ∈ A | 1 < a ∧ divisorsSet a ∩ A ⊆ {1, a}}
  have hA'_sub : A' ⊆ A := fun _ ha ↦ ha.1
  have h1_notMem_A' : (1 : ℕ+) ∉ A' := fun h1 ↦ lt_irrefl 1 h1.2.1
  have hA'_min : IsPracticalMinimal A' := by
    rw [isPracticalMinimal_iff_divisorsSet_inter]
    refine ⟨fun a ha ↦ Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr ?_)
      (Set.singleton_subset_iff.mpr ⟨self_mem_divisorsSet a, ha⟩),
      fun heq ↦ h1_notMem_A' (heq ▸ Set.mem_singleton 1)⟩
    rcases ha.2.2 ⟨hx.1, hA'_sub hx.2⟩ with rfl | hxa
    · exact absurd hx.2 h1_notMem_A'
    · exact hxa
  have hA'_prec : A' ≺ₚ A := by
    rw [practicalLe_iff]
    refine ⟨hA'_sub, fun m hm ↦ ?_⟩
    rw [mem_practicalOf, isAPractical_iff_inter_eq_empty_of_one_notMem h1_notMem_A'] at hm
    have hsub1 : divisorsSet m ∩ A ⊆ {1} := fun x hx ↦ by
      rw [Set.mem_singleton_iff]; by_contra hx1
      set S : Set ℕ+ := {d ∈ A | 1 < d ∧ d ∣ x}
      have hSne : S.Nonempty := ⟨x, hx.2, lt_of_le_of_ne one_le (Ne.symm hx1), dvd_rfl⟩
      set a : ℕ+ := WellFounded.min (wellFounded_lt (α := ℕ+)) S hSne
      have haS : a ∈ S := WellFounded.min_mem (wellFounded_lt (α := ℕ+)) S hSne
      have haA' : a ∈ A' := ⟨haS.1, haS.2.1, fun d hd ↦ by
        rcases eq_or_lt_of_le (one_le : (1 : ℕ+) ≤ d) with rfl | hd1
        · exact Set.mem_insert 1 {a}
        · have hdS : d ∈ S := ⟨hd.2, hd1, dvd_trans (mem_divisorsSet.mp hd.1) haS.2.2⟩
          have had : a ≤ d := not_lt.mp (WellFounded.not_lt_min (wellFounded_lt (α := ℕ+)) S hdS)
          exact Or.inr (Set.mem_singleton_iff.mpr
            (le_antisymm (PNat.le_of_dvd (mem_divisorsSet.mp hd.1)) had))⟩
      exact Set.eq_empty_iff_forall_notMem.mp hm a
        ⟨mem_divisorsSet.mpr (dvd_trans haS.2.2 (mem_divisorsSet.mp hx.1)), haA'⟩
    rw [mem_practicalOf, isAPractical_iff]
    by_cases h1m : (1 : ℕ+) ∈ divisorsSet m ∩ A
    · rw [Set.Subset.antisymm hsub1 (Set.singleton_subset_iff.mpr h1m),
        isPracticalSet_singleton_iff]
    · rw [Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        h1m (Set.mem_singleton_iff.mp (hsub1 hx) ▸ hx)]
      exact isPracticalSet_empty
  let Upper : Type := {B : Set ℕ+ // A ≺ₚ B}
  have : Nonempty Upper := ⟨⟨A, practicalLe_refl A⟩⟩
  rcases exists_maximal_of_nonempty_chains_bounded (α := Upper) (r := fun u v ↦ u.1 ≺ₚ v.1)
    (fun c hc hcne ↦ by
      set C : Set (Set ℕ+) := Subtype.val '' c
      have hCchain : IsChain PracticalLe C := by
        rintro _ ⟨u, huc, rfl⟩ _ ⟨v, hvc, rfl⟩ huv
        exact hc huc hvc fun h ↦ huv (congrArg Subtype.val h)
      have hub : ∀ B ∈ C, B ≺ₚ ⋃₀ C := fun B hBC ↦ by
        rw [practicalLe_iff, practicalOf_sUnion_chain (hcne.image Subtype.val) hCchain]
        exact ⟨Set.subset_sUnion_of_mem hBC, fun x hx ↦ Set.mem_biUnion hBC hx⟩
      rcases hcne with ⟨u₀, hu₀c⟩
      exact ⟨⟨⋃₀ C, u₀.2.trans (hub u₀.1 ⟨u₀, hu₀c, rfl⟩)⟩, fun u huc ↦ hub u.1 ⟨u, huc, rfl⟩⟩)
    (fun {_ _ _} h1 h2 ↦ h1.trans h2) with ⟨⟨A'', hAA''⟩, hmax⟩
  exact ⟨A', A'', hA'_sub, hAA''.subset, hA'_prec, hAA'', hA'_min,
    isPracticalMaximal_iff.mpr fun B hA''B ↦ (hmax ⟨B, hAA''.trans hA''B⟩ hA''B).antisymm hA''B⟩

end MinimalAndMaximal

/-! ### Single-Element Expansion, Coprime-Quotient LCMs, and Step-by-Step Extension -/

section ExpansionTheorems

/-- Single-element expansion theorem (`ℕ∞` formulation): if `n` is not an odd prime,
`properDivisorsSet n ⊆ A`, `n ∉ A`, and `2 * n ≤ sigmaOne n + ⨅ x ∈ A \ divisorsSet n, x + 1` in
`ℕ∞` (where the infimum over `∅` is `⊤`), then `A ≺ₚ (A ∪ {n})`. -/
theorem practicalLe_union_singleton_of_sigma_bound {A : Set ℕ+} {n : ℕ+}
    (hnotp : ¬ (n.Prime ∧ 3 ≤ n)) (hS : properDivisorsSet n ⊆ A) (hn : n ∉ A)
    (hσ : (2 * (n : ℕ) : ℕ∞) ≤
      (sigmaOne n : ℕ∞) + (⨅ x ∈ A \ divisorsSet n, ((x : ℕ) : ℕ∞)) + 1) :
    A ≺ₚ (A ∪ {n}) := by
  rw [practicalLe_iff]
  refine ⟨Set.subset_union_left, fun m hm ↦ ?_⟩
  rw [mem_practicalOf, isAPractical_iff] at hm ⊢
  by_cases hdvd : n ∣ m
  · rw [Set.inter_union_distrib_left,
      Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (mem_divisorsSet.mpr hdvd)),
      isPracticalSet_union_singleton_iff hm]
    have hS_sub : properDivisorsSet n ⊆ divisorsSet m ∩ A :=
      Set.subset_inter ((properDivisorsSet_subset_divisorsSet n).trans
        (divisorsSet_mono_of_dvd hdvd)) hS
    have hσ_aliquot : sigmaOne n = aliquotSum n + (n : ℕ) := sigmaOne_eq_aliquotSum_add n
    by_cases hcase1 : 2 * (n : ℕ) ≤ sigmaOne n + 1
    · have hn_le : (n : ℕ) ≤ aliquotSum n + 1 := by omega
      have hal_le : ((aliquotSum n : ℕ) : ℕ∞) ≤ setSum (divisorsSet m ∩ A) :=
        setSum_properDivisorsSet n ▸ setSum_mono hS_sub
      exact (show ((n : ℕ) : ℕ∞) ≤ (aliquotSum n : ℕ∞) + 1 by exact_mod_cast hn_le).trans
        (by gcongr)
    · have hnot_prac : ¬ IsPractical n := fun hp ↦ hcase1 hp.two_mul_le_sigmaOne_add_one
      have hnot_prime : ¬ n.Prime := fun hp ↦ by
        have hn_ne2 : (n : ℕ) ≠ 2 := fun h2 ↦ by
          have hn2 : n = 2 := PNat.eq h2
          have hσ2 : sigmaOne n = 3 := by
            rw [hn2, show (2 : ℕ+) = (2 : ℕ+) ^ 1 from (pow_one 2).symm, sigmaOne_two_pow]; rfl
          omega
        exact hnotp ⟨hp, show 3 ≤ (n : ℕ) by have := hp.two_le; omega⟩
      have hnot_qp : ¬ IsPracticalSet (properDivisorsSet n) := by
        rw [← isQuasiPractical_iff, isQuasiPractical_iff_isPractical_or_prime]
        exact not_or.mpr ⟨hnot_prac, hnot_prime⟩
      have hex_d : ∃ d ∈ divisorsSet m ∩ A, d ∉ divisorsSet n := by
        by_contra hall; push Not at hall
        refine hnot_qp ((Set.Subset.antisymm (fun x hx ↦ ?_) hS_sub) ▸ hm)
        rcases (divisorsSet_eq_properDivisorsSet_union_singleton n ▸ hall x hx :
          x ∈ properDivisorsSet n ∪ {n}) with hxS | hxn
        · exact hxS
        · exact absurd (Set.mem_singleton_iff.mp hxn ▸ hx.2) hn
      rcases hex_d with ⟨d, hdmA, hdn⟩
      have hiInf_le : (⨅ x ∈ A \ divisorsSet n, ((x : ℕ) : ℕ∞)) ≤ ((d : ℕ) : ℕ∞) :=
        iInf₂_le d ⟨hdmA.2, hdn⟩
      have hbound_nat : 2 * (n : ℕ) ≤ sigmaOne n + (d : ℕ) + 1 := by
        exact_mod_cast (hσ.trans (by gcongr) :
          (2 * (n : ℕ) : ℕ∞) ≤ (sigmaOne n : ℕ∞) + ((d : ℕ) : ℕ∞) + 1)
      have hn_le_d : (n : ℕ) ≤ (d : ℕ) + aliquotSum n + 1 := by omega
      have hd_notS : d ∉ properDivisorsSet n :=
        fun hdS ↦ hdn (properDivisorsSet_subset_divisorsSet n hdS)
      have hsum_ins : (((d : ℕ) + aliquotSum n : ℕ) : ℕ∞) ≤ setSum (divisorsSet m ∩ A) := by
        rw [Nat.cast_add, ← setSum_properDivisorsSet, ← setSum_insert_of_notMem hd_notS]
        exact setSum_mono (Set.insert_subset hdmA hS_sub)
      exact (show ((n : ℕ) : ℕ∞) ≤ (((d : ℕ) + aliquotSum n : ℕ) : ℕ∞) + 1 by
        exact_mod_cast hn_le_d).trans (by gcongr)
  · rwa [Set.inter_union_distrib_left,
      Set.inter_singleton_eq_empty.mpr (mt mem_divisorsSet.mp hdvd), Set.union_empty]

/-- Integer-inequality specialization of single-element expansion when `A \ divisorsSet n` is
nonempty: if `2 * n - d₀ - 1 ≤ sigmaOne n` in `ℤ` for `d₀ = sInf ((↑) '' (A \ divisorsSet n))`,
then `A ≺ₚ (A ∪ {n})`. -/
theorem practicalLe_union_singleton_of_int_sigma_bound {A : Set ℕ+} {n : ℕ+}
    (hnotp : ¬ (n.Prime ∧ 3 ≤ n)) (hS : properDivisorsSet n ⊆ A) (hn : n ∉ A)
    (hne : (A \ divisorsSet n).Nonempty)
    (hσ : (2 * (n : ℕ) : ℤ) - ↑(sInf (((↑) : ℕ+ → ℕ) '' (A \ divisorsSet n))) - 1 ≤
      (sigmaOne n : ℤ)) :
    A ≺ₚ (A ∪ {n}) := by
  set d₀ : ℕ := sInf (((↑) : ℕ+ → ℕ) '' (A \ divisorsSet n))
  rcases Nat.sInf_mem (hne.image ((↑) : ℕ+ → ℕ)) with ⟨x₀, hx₀, hx₀_eq⟩
  have hiInf_eq : (⨅ x ∈ A \ divisorsSet n, ((x : ℕ) : ℕ∞)) = (d₀ : ℕ∞) :=
    le_antisymm ((iInf₂_le x₀ hx₀).trans_eq (congrArg Nat.cast hx₀_eq))
      (le_iInf₂ fun x hx ↦ Nat.cast_le.mpr (Nat.sInf_le ⟨x, hx, rfl⟩))
  have hσ_nat : 2 * (n : ℕ) ≤ sigmaOne n + d₀ + 1 := by omega
  refine practicalLe_union_singleton_of_sigma_bound hnotp hS hn ?_
  rw [hiInf_eq]; exact_mod_cast hσ_nat

/-- Adjoining the smallest power of `2` missing from `A` always yields a `≺ₚ`-extension. -/
theorem practicalLe_union_smallest_missing_two_pow {A : Set ℕ+} {n : ℕ}
    (hn : (2 : ℕ+) ^ n ∉ A) (hmin : ∀ k < n, (2 : ℕ+) ^ k ∈ A) :
    A ≺ₚ (A ∪ {(2 : ℕ+) ^ n}) := by
  have hnotp : ¬ (((2 : ℕ+) ^ n).Prime ∧ 3 ≤ (2 : ℕ+) ^ n) := by
    rintro ⟨hp, h3⟩
    have hp_nat : (2 ^ n).Prime := by simpa only [PNat.Prime, PNat.pow_coe, PNat.val_ofNat] using hp
    have h3_nat : 3 ≤ 2 ^ n := by
      simpa only [← PNat.coe_le_coe, PNat.pow_coe, PNat.val_ofNat] using h3
    have hn_ne0 : n ≠ 0 := by intro h0; subst h0; omega
    have h2_eq := (hp_nat.eq_one_or_self_of_dvd 2 (dvd_pow_self 2 hn_ne0)).resolve_left (by decide)
    omega
  have hS : properDivisorsSet ((2 : ℕ+) ^ n) ⊆ A := fun d hd ↦ by
    rw [mem_properDivisorsSet, PNat.dvd_iff, ← PNat.coe_lt_coe] at hd
    simp only [PNat.pow_coe, PNat.val_ofNat] at hd
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd.1 with ⟨k, _, hdk⟩
    have hkn : k < n := lt_of_not_ge fun hge ↦
      not_le_of_gt hd.2 (hdk ▸ Nat.pow_le_pow_right (by decide) hge)
    exact (PNat.eq (by rw [hdk, PNat.pow_coe, PNat.val_ofNat]) : d = (2 : ℕ+) ^ k) ▸ hmin k hkn
  refine practicalLe_union_singleton_of_sigma_bound hnotp hS hn ?_
  have hσ : sigmaOne ((2 : ℕ+) ^ n) + 1 = 2 * (((2 : ℕ+) ^ n : ℕ+) : ℕ) := by
    rw [sigmaOne_two_pow, PNat.pow_coe, PNat.val_ofNat, pow_succ']
    have : 0 < 2 ^ n := by positivity
    omega
  calc (2 * (((2 : ℕ+) ^ n : ℕ+) : ℕ) : ℕ∞)
    _ = (sigmaOne ((2 : ℕ+) ^ n) : ℕ∞) + 1 := by exact_mod_cast hσ.symm
    _ ≤ (sigmaOne ((2 : ℕ+) ^ n) : ℕ∞) +
        (⨅ x ∈ A \ divisorsSet ((2 : ℕ+) ^ n), ((x : ℕ) : ℕ∞)) + 1 := by
      rw [add_right_comm]; exact le_self_add

/-- Multiplier criterion for single-element expansion: `A ≺ₚ (A ∪ {n})` holds if and only if every
`A`-practical multiple `a * n` is also `(A ∪ {n})`-practical. -/
theorem practicalLe_union_singleton_iff_mul_mem {A : Set ℕ+} {n : ℕ+} :
    (∀ a : ℕ+, a * n ∈ practicalOf A → a * n ∈ practicalOf (A ∪ {n})) ↔ A ≺ₚ (A ∪ {n}) := by
  rw [practicalLe_iff]
  refine ⟨fun hmul ↦ ⟨Set.subset_union_left, fun m hm ↦ ?_⟩, fun h a ha ↦ h.2 ha⟩
  by_cases hdvd : n ∣ m
  · rcases hdvd with ⟨a, rfl⟩; rw [mul_comm] at hm ⊢; exact hmul a hm
  · rw [mem_practicalOf, isAPractical_iff] at hm ⊢
    rwa [Set.inter_union_distrib_left,
      Set.inter_singleton_eq_empty.mpr (mt mem_divisorsSet.mp hdvd), Set.union_empty]

/-- Upward multiplier propagation: if `b * n` belongs to both `practicalOf A` and
`practicalOf (A ∪ {n})`, then every `a * (b * n) ∈ practicalOf A` also belongs to
`practicalOf (A ∪ {n})`. -/
theorem isAPractical_mul_union_singleton_of_mem_both {A : Set ℕ+} {b n : ℕ+}
    (hbA : b * n ∈ practicalOf A) (hbAn : b * n ∈ practicalOf (A ∪ {n}))
    (a : ℕ+) (hab : a * (b * n) ∈ practicalOf A) :
    a * (b * n) ∈ practicalOf (A ∪ {n}) := by
  rw [mem_practicalOf, isAPractical_iff] at hbA hbAn hab ⊢
  rw [Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_right
    (Set.singleton_subset_iff.mpr (mem_divisorsSet.mpr (dvd_mul_left n b))),
    isPracticalSet_union_singleton_iff hbA] at hbAn
  rw [Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_right
    (Set.singleton_subset_iff.mpr
      (mem_divisorsSet.mpr (dvd_mul_of_dvd_right (dvd_mul_left n b) a))),
    isPracticalSet_union_singleton_iff hab]
  have hsub := Set.inter_subset_inter_left A (divisorsSet_mono_of_dvd (dvd_mul_left (b * n) a))
  exact hbAn.trans (by have := setSum_mono hsub; gcongr)

/-- If `n ∈ practicalOf A` and `(n : ℕ) ≤ setSum (divisorsSet n ∩ A) + 1`, then
`A ≺ₚ (A ∪ {n})`. -/
theorem practicalLe_union_singleton_of_mem_and_le_setSum {A : Set ℕ+} {n : ℕ+}
    (hn : n ∈ practicalOf A) (hle : ((n : ℕ) : ℕ∞) ≤ setSum (divisorsSet n ∩ A) + 1) :
    A ≺ₚ (A ∪ {n}) := by
  have hnAn : (1 : ℕ+) * n ∈ practicalOf (A ∪ {n}) := by
    rw [one_mul, mem_practicalOf, isAPractical_iff, Set.inter_union_distrib_left,
      Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr (self_mem_divisorsSet n)),
      isPracticalSet_union_singleton_iff (isAPractical_iff.mp (mem_practicalOf.mp hn))]
    exact hle
  have h1n : (1 : ℕ+) * n ∈ practicalOf A := by rwa [one_mul]
  refine practicalLe_union_singleton_iff_mul_mem.mp fun a ha ↦ ?_
  simpa only [one_mul] using
    isAPractical_mul_union_singleton_of_mem_both h1n hnAn a (by rwa [one_mul])

/-- The positive integer $\mathrm{lcm}_{d \in F} (d / \gcd(d, n))$ associated to `n : ℕ+` and a
finite subset `F : Finset ℕ+` (equal to `1` when `F = ∅`). -/
def coprimeQuotientLcm (n : ℕ+) (F : Finset ℕ+) : ℕ+ :=
  ⟨F.lcm fun d ↦ (d : ℕ) / Nat.gcd (d : ℕ) (n : ℕ),
    Nat.pos_of_ne_zero fun h ↦ by
      rcases Finset.lcm_eq_zero_iff.mp h with ⟨d, _, hd0⟩
      exact absurd hd0
        (Nat.div_pos (Nat.gcd_le_left (n : ℕ) d.pos) (Nat.gcd_pos_of_pos_left (n : ℕ) d.pos)).ne'⟩

theorem coprimeQuotientLcm_def (n : ℕ+) (F : Finset ℕ+) :
    coprimeQuotientLcm n F =
      ⟨F.lcm fun d ↦ (d : ℕ) / Nat.gcd (d : ℕ) (n : ℕ),
        Nat.pos_of_ne_zero fun h ↦ by
          rcases Finset.lcm_eq_zero_iff.mp h with ⟨d, _, hd0⟩
          exact absurd hd0 (Nat.div_pos (Nat.gcd_le_left (n : ℕ) d.pos)
            (Nat.gcd_pos_of_pos_left (n : ℕ) d.pos)).ne'⟩ := rfl

@[simp]
theorem coe_coprimeQuotientLcm (n : ℕ+) (F : Finset ℕ+) :
    (coprimeQuotientLcm n F : ℕ) = F.lcm fun d ↦ (d : ℕ) / Nat.gcd (d : ℕ) (n : ℕ) := rfl

@[simp]
theorem coprimeQuotientLcm_empty (n : ℕ+) : coprimeQuotientLcm n ∅ = 1 :=
  PNat.eq (by simp)

/-- The least common multiple of a finite set `F : Finset ℕ+` in `ℕ+` (equal to `1` on `∅`). -/
def finsetLcm (F : Finset ℕ+) : ℕ+ :=
  ⟨F.lcm fun d : ℕ+ ↦ (d : ℕ),
    Nat.pos_of_ne_zero fun h ↦ by
      rcases Finset.lcm_eq_zero_iff.mp h with ⟨d, _, hd0⟩
      exact d.ne_zero hd0⟩

theorem finsetLcm_def (F : Finset ℕ+) :
    finsetLcm F =
      ⟨F.lcm fun d : ℕ+ ↦ (d : ℕ),
        Nat.pos_of_ne_zero fun h ↦ by
          rcases Finset.lcm_eq_zero_iff.mp h with ⟨d, _, hd0⟩
          exact d.ne_zero hd0⟩ := rfl

@[simp]
theorem coe_finsetLcm (F : Finset ℕ+) : (finsetLcm F : ℕ) = F.lcm fun d : ℕ+ ↦ (d : ℕ) := rfl

private lemma dvd_mul_iff_div_gcd_dvd (d a n : ℕ+) :
    d ∣ a * n ↔ (d : ℕ) / Nat.gcd (d : ℕ) (n : ℕ) ∣ (a : ℕ) := by
  rw [PNat.dvd_iff, PNat.mul_coe]
  set g : ℕ := Nat.gcd (d : ℕ) (n : ℕ)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left (n : ℕ) d.pos
  have hd_eq : (d : ℕ) / g * g = (d : ℕ) := Nat.div_mul_cancel (Nat.gcd_dvd_left (d : ℕ) (n : ℕ))
  have hn_eq : (n : ℕ) / g * g = (n : ℕ) := Nat.div_mul_cancel (Nat.gcd_dvd_right (d : ℕ) (n : ℕ))
  have hcop : Nat.Coprime ((d : ℕ) / g) ((n : ℕ) / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  calc (d : ℕ) ∣ (a : ℕ) * (n : ℕ)
    _ ↔ (d : ℕ) / g * g ∣ ((a : ℕ) * ((n : ℕ) / g)) * g := by rw [hd_eq, mul_assoc, hn_eq]
    _ ↔ (d : ℕ) / g ∣ (a : ℕ) * ((n : ℕ) / g) := Nat.mul_dvd_mul_iff_right hg_pos
    _ ↔ (d : ℕ) / g ∣ (a : ℕ) := hcop.dvd_mul_right

/-- Finite coprime-quotient LCM reduction of single-element expansion: `A ≺ₚ (A ∪ {n})` holds if
and only if `coprimeQuotientLcm n F * n ∈ practicalOf A` implies
`coprimeQuotientLcm n F * n ∈ practicalOf (A ∪ {n})` for every finite `F ⊆ A \ divisorsSet n`. -/
theorem practicalLe_union_singleton_iff_coprimeQuotientLcm {A : Set ℕ+} {n : ℕ+} :
    (A ≺ₚ (A ∪ {n})) ↔
      ∀ F : Finset ℕ+, (F : Set ℕ+) ⊆ A \ divisorsSet n →
        coprimeQuotientLcm n F * n ∈ practicalOf A →
          coprimeQuotientLcm n F * n ∈ practicalOf (A ∪ {n}) := by
  rw [← practicalLe_union_singleton_iff_mul_mem]
  refine ⟨fun h F _ ↦ h (coprimeQuotientLcm n F), fun hF a haA ↦ ?_⟩
  classical
  let F : Finset ℕ+ := (divisors (a * n)).filter fun d ↦ d ∈ A \ divisorsSet n
  have hF_sub : (F : Set ℕ+) ⊆ A \ divisorsSet n := fun d hd ↦
    (Finset.mem_filter.mp (Finset.mem_coe.mp hd)).2
  set b : ℕ+ := coprimeQuotientLcm n F
  have hb_dvd_a : b ∣ a := PNat.dvd_iff.mpr <| Finset.lcm_dvd fun d hd ↦
    (dvd_mul_iff_div_gcd_dvd d a n).mp (mem_divisors.mp (Finset.mem_filter.mp hd).1)
  have hinter_eq : ∀ S : Set ℕ+, S ⊆ A ∪ {n} →
      divisorsSet (b * n) ∩ S = divisorsSet (a * n) ∩ S := fun S hS ↦ by
    refine Set.Subset.antisymm
      (Set.inter_subset_inter_left S (divisorsSet_mono_of_dvd (mul_dvd_mul_right hb_dvd_a n)))
      fun d ⟨hdan, hdS⟩ ↦ ⟨mem_divisorsSet.mpr ?_, hdS⟩
    by_cases hdn : d ∈ divisorsSet n
    · exact dvd_mul_of_dvd_right (mem_divisorsSet.mp hdn) b
    · have hdA : d ∈ A := (hS hdS).resolve_right fun h_eq ↦ hdn (h_eq ▸ self_mem_divisorsSet n)
      exact (dvd_mul_iff_div_gcd_dvd d b n).mpr (Finset.dvd_lcm
        (Finset.mem_filter.mpr ⟨mem_divisors.mpr (mem_divisorsSet.mp hdan), hdA, hdn⟩))
  have hbA : b * n ∈ practicalOf A := by
    rw [mem_practicalOf, isAPractical_iff, hinter_eq A Set.subset_union_left]
    exact isAPractical_iff.mp (mem_practicalOf.mp haA)
  have hbAn : b * n ∈ practicalOf (A ∪ {n}) := hF F hF_sub hbA
  rw [mem_practicalOf, isAPractical_iff, ← hinter_eq (A ∪ {n}) Set.Subset.rfl]
  exact isAPractical_iff.mp (mem_practicalOf.mp hbAn)

/-- When every element of `A \ divisorsSet n` is coprime to `n`, `A ≺ₚ (A ∪ {n})` is equivalent to
checking `finsetLcm F * n` over finite subsets `F ⊆ A \ divisorsSet n`. -/
theorem practicalLe_union_singleton_iff_finset_lcm_of_coprime {A : Set ℕ+} {n : ℕ+}
    (hcop : ∀ d ∈ A \ divisorsSet n, d.Coprime n) :
    (A ≺ₚ (A ∪ {n})) ↔
      ∀ F : Finset ℕ+, (F : Set ℕ+) ⊆ A \ divisorsSet n →
        finsetLcm F * n ∈ practicalOf A → finsetLcm F * n ∈ practicalOf (A ∪ {n}) := by
  rw [practicalLe_union_singleton_iff_coprimeQuotientLcm]
  refine forall_congr' fun F ↦ imp_congr_right fun hF ↦ ?_
  have heq : coprimeQuotientLcm n F = finsetLcm F := PNat.eq <|
    Finset.lcm_congr rfl fun d hd ↦ by
      rw [PNat.coprime_coe.mpr (hcop d (hF (Finset.mem_coe.mpr hd))), Nat.div_one]
  rw [heq]

/-- The least element $\min(B \setminus A)$ for a nonempty set difference `B \ A` in `ℕ+`. -/
noncomputable def minSdiff {A B : Set ℕ+} (h : (B \ A).Nonempty) : ℕ+ :=
  WellFounded.min (wellFounded_lt (α := ℕ+)) (B \ A) h

theorem minSdiff_def {A B : Set ℕ+} (h : (B \ A).Nonempty) :
    minSdiff h = WellFounded.min (wellFounded_lt (α := ℕ+)) (B \ A) h := rfl

/-- `minSdiff h` belongs to `B \ A`. -/
theorem minSdiff_mem {A B : Set ℕ+} (h : (B \ A).Nonempty) : minSdiff h ∈ B \ A :=
  WellFounded.min_mem (wellFounded_lt (α := ℕ+)) (B \ A) h

/-- Every element of `B \ A` is at least `minSdiff h`. -/
theorem minSdiff_le {A B : Set ℕ+} (h : (B \ A).Nonempty) {x : ℕ+} (hx : x ∈ B \ A) :
    minSdiff h ≤ x :=
  not_lt.mp (WellFounded.not_lt_min (wellFounded_lt (α := ℕ+)) (B \ A) hx)

/-- Step-by-step extension theorem: if `A ⊂ B` and `A ≺ₚ B`, then adjoining the minimum element
`k = min (B \ A)` satisfies `A ≺ₚ (A ∪ {k})`. -/
theorem practicalLe_union_min_sdiff {A B : Set ℕ+} (hss : A ⊂ B) (hprec : A ≺ₚ B) :
    A ≺ₚ (A ∪ {minSdiff (Set.nonempty_of_ssubset hss)}) := by
  set hne := Set.nonempty_of_ssubset hss
  set k := minSdiff hne
  have hk_mem : k ∈ B \ A := minSdiff_mem hne
  refine practicalLe_union_singleton_iff_mul_mem.mp fun a hakA ↦ ?_
  have hakB : IsPracticalSet (divisorsSet (a * k) ∩ B) :=
    isAPractical_iff.mp (mem_practicalOf.mp (hprec.practicalOf_subset hakA))
  have hle_B := hakB.le_setSum_inter_Iio_add_one ⟨mem_divisorsSet.mpr (dvd_mul_left k a), hk_mem.1⟩
  have hsub_A : (divisorsSet (a * k) ∩ B) ∩ Set.Iio k ⊆ divisorsSet (a * k) ∩ A :=
    fun x ⟨⟨hx_div, hxB⟩, hxk⟩ ↦ ⟨hx_div, by
      by_contra hxA; exact not_le_of_gt hxk (minSdiff_le hne ⟨hxB, hxA⟩)⟩
  rw [mem_practicalOf, isAPractical_iff, Set.inter_union_distrib_left,
    Set.inter_eq_self_of_subset_right
      (Set.singleton_subset_iff.mpr (mem_divisorsSet.mpr (dvd_mul_left k a))),
    isPracticalSet_union_singleton_iff (isAPractical_iff.mp (mem_practicalOf.mp hakA))]
  exact hle_B.trans (by have := setSum_mono hsub_A; gcongr)

end ExpansionTheorems

/-! ### The $3$-Smooth Hierarchy and Finite Initial Segments -/

section ThreeSmoothExamples

/-- The three-element seed set $\{1, 2, 3\}$ in `ℕ+`. -/
def oneTwoThreeSet : Set ℕ+ := {1, 2, 3}

theorem oneTwoThreeSet_def : oneTwoThreeSet = {1, 2, 3} := rfl

@[simp, grind =]
theorem mem_oneTwoThreeSet {x : ℕ+} : x ∈ oneTwoThreeSet ↔ x = 1 ∨ x = 2 ∨ x = 3 := by
  simp [oneTwoThreeSet]

/-- The set $\{2^n 3^\varepsilon : n \in \mathbb{N}, \varepsilon \in \{0, 1\}\}$ in `ℕ+`. -/
def twoPowThreeEpsSet : Set ℕ+ :=
  {x : ℕ+ | ∃ n : ℕ, ∃ ε ∈ ({0, 1} : Set ℕ), x = (2 : ℕ+) ^ n * (3 : ℕ+) ^ ε}

theorem twoPowThreeEpsSet_def :
    twoPowThreeEpsSet =
      {x : ℕ+ | ∃ n : ℕ, ∃ ε ∈ ({0, 1} : Set ℕ), x = (2 : ℕ+) ^ n * (3 : ℕ+) ^ ε} := rfl

@[simp, grind =]
theorem mem_twoPowThreeEpsSet {x : ℕ+} :
    x ∈ twoPowThreeEpsSet ↔
      ∃ n : ℕ, ∃ ε ∈ ({0, 1} : Set ℕ), x = (2 : ℕ+) ^ n * (3 : ℕ+) ^ ε := Iff.rfl

/-- The set $\{2^n 3^m : n, m \in \mathbb{N}\}$ of $3$-smooth positive integers in `ℕ+`. -/
def twoThreeSmoothSet : Set ℕ+ :=
  {x : ℕ+ | ∃ n m : ℕ, x = (2 : ℕ+) ^ n * (3 : ℕ+) ^ m}

theorem twoThreeSmoothSet_def :
    twoThreeSmoothSet = {x : ℕ+ | ∃ n m : ℕ, x = (2 : ℕ+) ^ n * (3 : ℕ+) ^ m} := rfl

@[simp, grind =]
theorem mem_twoThreeSmoothSet {x : ℕ+} :
    x ∈ twoThreeSmoothSet ↔ ∃ n m : ℕ, x = (2 : ℕ+) ^ n * (3 : ℕ+) ^ m := Iff.rfl

private lemma divisorsSet_inter_twoThreeSmoothSet (k : ℕ+) :
    divisorsSet k ∩ twoThreeSmoothSet =
      divisorsSet ((2 : ℕ+) ^ (k : ℕ).factorization 2 * (3 : ℕ+) ^ (k : ℕ).factorization 3) := by
  set r := (k : ℕ).factorization 2
  set l := (k : ℕ).factorization 3
  have hprod_dvd : 2 ^ r * 3 ^ l ∣ (k : ℕ) :=
    ((by decide : Nat.Coprime 2 3).pow r l).mul_dvd_of_dvd_of_dvd
      (Nat.ordProj_dvd (k : ℕ) 2) (Nat.ordProj_dvd (k : ℕ) 3)
  ext x
  simp only [Set.mem_inter_iff, mem_divisorsSet, mem_twoThreeSmoothSet, PNat.dvd_iff,
    PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat]
  constructor
  · rintro ⟨hxk, a, b, rfl⟩
    simp only [PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat] at hxk ⊢
    exact mul_dvd_mul
      (Nat.pow_dvd_pow 2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two k.ne_zero).mp
        (dvd_trans (dvd_mul_right (2 ^ a) (3 ^ b)) hxk)))
      (Nat.pow_dvd_pow 3 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three k.ne_zero).mp
        (dvd_trans (dvd_mul_left (3 ^ b) (2 ^ a)) hxk)))
  · intro hx_dvd
    refine ⟨dvd_trans hx_dvd hprod_dvd, ?_⟩
    rcases Nat.dvd_mul.mp hx_dvd with ⟨d₁, d₂, hd₁, hd₂, hxd⟩
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd₁ with ⟨a, _, rfl⟩
    rcases (Nat.dvd_prime_pow Nat.prime_three).mp hd₂ with ⟨b, _, rfl⟩
    exact ⟨a, b, PNat.eq (by rw [← hxd, PNat.mul_coe, PNat.pow_coe, PNat.pow_coe,
      PNat.val_ofNat, PNat.val_ofNat])⟩

private lemma isPractical_two_pow_mul_three_pow_iff (r l : ℕ) :
    IsPractical ((2 : ℕ+) ^ r * (3 : ℕ+) ^ l) ↔ ¬ (r = 0 ∧ 1 ≤ l) := by
  rw [isPractical_iff_coe, PNat.mul_coe, PNat.pow_coe, PNat.pow_coe, PNat.val_ofNat, PNat.val_ofNat]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [pow_zero, mul_one]; exact iff_of_true (PaperLib.Nat.IsPractical.two_pow r) (by simp)
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [pow_zero, one_mul]
      exact iff_of_false
        (PaperLib.Nat.not_isPractical_of_odd_of_one_lt (Nat.one_lt_pow hl.ne' (by decide))
          (Odd.pow (by decide))) (by omega)
    · refine iff_of_true (PaperLib.Nat.isPractical_iff_forall_le_sigma.mpr ⟨by positivity, ?_⟩)
        (by simp [hr.ne'])
      have hσ_ge : 3 ≤ 1 + ArithmeticFunction.sigma 1 (2 ^ r) := by
        have h2 : ArithmeticFunction.sigma 1 2 ≤ ArithmeticFunction.sigma 1 (2 ^ r) := by
          rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply]
          exact Finset.sum_le_sum_of_subset
            (Nat.divisors_subset_of_dvd (by positivity) (dvd_pow_self 2 hr.ne'))
        have : ArithmeticFunction.sigma 1 2 = 3 := by decide
        omega
      exact PaperLib.Nat.subsetSum_divisors_mul_prime_pow (by positivity)
        (PaperLib.Nat.subsetSum_divisors_two_pow r) Nat.prime_three
        (fun hd ↦ by have := Nat.prime_three.dvd_of_dvd_pow hd; omega) hσ_ge

private lemma factorization_two_zero_and_three_pos_iff_mod_six (k : ℕ+) :
    ((k : ℕ).factorization 2 = 0 ∧ 1 ≤ (k : ℕ).factorization 3) ↔ (k : ℕ) % 6 = 3 := by
  have h2_iff : (k : ℕ).factorization 2 = 0 ↔ ¬ (2 ∣ (k : ℕ)) := by
    rw [Nat.factorization_eq_zero_iff]; simp [Nat.prime_two, k.ne_zero]
  have h3_iff : 1 ≤ (k : ℕ).factorization 3 ↔ 3 ∣ (k : ℕ) :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three k.ne_zero).symm.trans (by simp)
  rw [h2_iff, h3_iff]; omega

/-- Exact characterization of $3$-smooth-practical numbers:
`practicalOf twoThreeSmoothSet = {k : ℕ+ | (k : ℕ) % 6 ≠ 3}`. -/
theorem practicalOf_twoThreeSmoothSet_eq :
    practicalOf twoThreeSmoothSet = {k : ℕ+ | (k : ℕ) % 6 ≠ 3} := by
  ext k
  rw [mem_practicalOf, isAPractical_iff, divisorsSet_inter_twoThreeSmoothSet,
    ← isPractical_iff_isPracticalSet_divisorsSet, isPractical_two_pow_mul_three_pow_iff,
    factorization_two_zero_and_three_pos_iff_mod_six, Set.mem_ofPred_eq]

/-- Exact characterization of `twoPowThreeEpsSet`-practical numbers:
`practicalOf twoPowThreeEpsSet = {k : ℕ+ | (k : ℕ) % 6 ≠ 3}`. -/
theorem practicalOf_twoPowThreeEpsSet_eq :
    practicalOf twoPowThreeEpsSet = {k : ℕ+ | (k : ℕ) % 6 ≠ 3} := by
  ext k
  set r := (k : ℕ).factorization 2
  set l := min ((k : ℕ).factorization 3) 1
  have hinter : divisorsSet k ∩ twoPowThreeEpsSet =
      divisorsSet ((2 : ℕ+) ^ r * (3 : ℕ+) ^ l) := by
    have hprod_dvd : 2 ^ r * 3 ^ l ∣ (k : ℕ) :=
      ((by decide : Nat.Coprime 2 3).pow r l).mul_dvd_of_dvd_of_dvd
        (Nat.ordProj_dvd (k : ℕ) 2)
        (dvd_trans (Nat.pow_dvd_pow 3 (min_le_left _ _)) (Nat.ordProj_dvd (k : ℕ) 3))
    ext x
    simp only [Set.mem_inter_iff, mem_divisorsSet, mem_twoPowThreeEpsSet, PNat.dvd_iff,
      PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat]
    constructor
    · rintro ⟨hxk, a, ε, hε, rfl⟩
      simp only [PNat.mul_coe, PNat.pow_coe, PNat.val_ofNat] at hxk ⊢
      have ha : a ≤ r := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two k.ne_zero).mp
        (dvd_trans (dvd_mul_right (2 ^ a) (3 ^ ε)) hxk)
      have hε_fac : ε ≤ (k : ℕ).factorization 3 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three k.ne_zero).mp
          (dvd_trans (dvd_mul_left (3 ^ ε) (2 ^ a)) hxk)
      have hε1 : ε ≤ 1 := by rcases hε with rfl | rfl <;> omega
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 ha) (Nat.pow_dvd_pow 3 (le_min hε_fac hε1))
    · intro hx_dvd
      refine ⟨dvd_trans hx_dvd hprod_dvd, ?_⟩
      rcases Nat.dvd_mul.mp hx_dvd with ⟨d₁, d₂, hd₁, hd₂, hxd⟩
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd₁ with ⟨a, _, rfl⟩
      rcases (Nat.dvd_prime_pow Nat.prime_three).mp hd₂ with ⟨ε, hεl, rfl⟩
      have hε01 : ε ∈ ({0, 1} : Set ℕ) := by
        have := hεl.trans (min_le_right _ _)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      exact ⟨a, ε, hε01, PNat.eq (by rw [← hxd, PNat.mul_coe, PNat.pow_coe, PNat.pow_coe,
        PNat.val_ofNat, PNat.val_ofNat])⟩
  rw [mem_practicalOf, isAPractical_iff, hinter, ← isPractical_iff_isPracticalSet_divisorsSet,
    isPractical_two_pow_mul_three_pow_iff, show 1 ≤ l ↔ 1 ≤ (k : ℕ).factorization 3 by simp [l],
    factorization_two_zero_and_three_pos_iff_mod_six, Set.mem_ofPred_eq]

private lemma infinite_twoThreeSmoothNat :
    {m : ℕ | ∃ a b : ℕ, m = 2 ^ a * 3 ^ b}.Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (by decide : 2 ≤ 2))
    fun a ↦ ⟨a, 0, by simp⟩

/-- The `i`-th $3$-smooth positive integer in strictly increasing order (0-indexed, starting at
`nthTwoThreeSmooth 0 = 1`). -/
noncomputable def nthTwoThreeSmooth (i : ℕ) : ℕ+ :=
  ⟨Nat.nth (fun m : ℕ ↦ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b) i, by
    rcases Nat.nth_mem_of_infinite infinite_twoThreeSmoothNat i with ⟨a, b, hab⟩
    rw [hab]; positivity⟩

theorem nthTwoThreeSmooth_def (i : ℕ) :
    nthTwoThreeSmooth i =
      ⟨Nat.nth (fun m : ℕ ↦ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b) i, by
        rcases Nat.nth_mem_of_infinite infinite_twoThreeSmoothNat i with ⟨a, b, hab⟩
        rw [hab]; positivity⟩ := rfl

@[simp]
theorem coe_nthTwoThreeSmooth (i : ℕ) :
    (nthTwoThreeSmooth i : ℕ) = Nat.nth (fun m : ℕ ↦ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b) i := rfl

/-- `nthTwoThreeSmooth` is strictly increasing. -/
theorem strictMono_nthTwoThreeSmooth : StrictMono nthTwoThreeSmooth :=
  fun _ _ hlt ↦ Nat.nth_strictMono infinite_twoThreeSmoothNat hlt

/-- Every `nthTwoThreeSmooth i` belongs to `twoThreeSmoothSet`. -/
theorem nthTwoThreeSmooth_mem_twoThreeSmoothSet (i : ℕ) :
    nthTwoThreeSmooth i ∈ twoThreeSmoothSet := by
  rcases Nat.nth_mem_of_infinite infinite_twoThreeSmoothNat i with ⟨a, b, hab⟩
  exact ⟨a, b, PNat.eq (by rw [coe_nthTwoThreeSmooth, hab, PNat.mul_coe, PNat.pow_coe,
    PNat.pow_coe, PNat.val_ofNat, PNat.val_ofNat])⟩

/-- The range of `nthTwoThreeSmooth` is `twoThreeSmoothSet`. -/
theorem range_nthTwoThreeSmooth : Set.range nthTwoThreeSmooth = twoThreeSmoothSet := by
  ext x; simp only [Set.mem_range]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ nthTwoThreeSmooth_mem_twoThreeSmoothSet i, fun ⟨a, b, h⟩ ↦ ?_⟩
  subst h
  have hmem : (((2 : ℕ+) ^ a * (3 : ℕ+) ^ b : ℕ+) : ℕ) ∈
      Set.range (Nat.nth (fun m : ℕ ↦ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b)) := by
    rw [Nat.range_nth_of_infinite infinite_twoThreeSmoothNat]
    exact ⟨a, b, by simp [PNat.mul_coe, PNat.pow_coe]⟩
  rcases hmem with ⟨i, hi⟩
  exact ⟨i, PNat.eq hi⟩

private lemma nthTwoThreeSmooth_zero : nthTwoThreeSmooth 0 = 1 := by
  apply PNat.eq; rw [coe_nthTwoThreeSmooth, PNat.one_coe]
  have hle1 : Nat.nth (fun m : ℕ ↦ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b) 0 ≤ 1 :=
    (Nat.isLeast_nth_of_infinite infinite_twoThreeSmoothNat 0).2
      ⟨⟨0, 0, by simp⟩, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  have hpos : 0 < (nthTwoThreeSmooth 0 : ℕ) := (nthTwoThreeSmooth 0).pos
  rw [coe_nthTwoThreeSmooth] at hpos; omega

private lemma nthTwoThreeSmooth_one : nthTwoThreeSmooth 1 = 2 := by
  apply PNat.eq; rw [coe_nthTwoThreeSmooth, PNat.val_ofNat]
  have h0 : Nat.nth (fun m : ℕ ↦ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b) 0 = 1 :=
    congrArg PNat.val nthTwoThreeSmooth_zero
  have hgt := Nat.nth_strictMono infinite_twoThreeSmoothNat (by decide : 0 < 1)
  have hle2 : Nat.nth (fun m : ℕ ↦ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b) 1 ≤ 2 :=
    (Nat.isLeast_nth_of_infinite infinite_twoThreeSmoothNat 1).2
      ⟨⟨1, 0, by simp⟩, fun j hj ↦ by obtain rfl : j = 0 := (by omega); omega⟩
  omega

private lemma nthTwoThreeSmooth_two : nthTwoThreeSmooth 2 = 3 := by
  apply PNat.eq; rw [coe_nthTwoThreeSmooth, PNat.val_ofNat]
  have h0 : Nat.nth (fun m : ℕ ↦ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b) 0 = 1 :=
    congrArg PNat.val nthTwoThreeSmooth_zero
  have h1 : Nat.nth (fun m : ℕ ↦ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b) 1 = 2 :=
    congrArg PNat.val nthTwoThreeSmooth_one
  have hgt := Nat.nth_strictMono infinite_twoThreeSmoothNat (by decide : 1 < 2)
  have hle3 : Nat.nth (fun m : ℕ ↦ ∃ a b : ℕ, m = 2 ^ a * 3 ^ b) 2 ≤ 3 :=
    (Nat.isLeast_nth_of_infinite infinite_twoThreeSmoothNat 2).2
      ⟨⟨0, 1, by simp⟩, fun j hj ↦ by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> omega⟩
  omega

/-- The prefix set $A_k = \{a_1, \dots, a_k\}$ of the first `k` $3$-smooth positive integers. -/
def twoThreeSmoothPrefix (k : ℕ) : Set ℕ+ := {nthTwoThreeSmooth i | i < k}

theorem twoThreeSmoothPrefix_def (k : ℕ) :
    twoThreeSmoothPrefix k = {nthTwoThreeSmooth i | i < k} := rfl

@[simp, grind =]
theorem mem_twoThreeSmoothPrefix {k : ℕ} {x : ℕ+} :
    x ∈ twoThreeSmoothPrefix k ↔ ∃ i < k, nthTwoThreeSmooth i = x := by
  simp [twoThreeSmoothPrefix]

/-- For every `k ≥ 3`, the prefix set `twoThreeSmoothPrefix k` of the first `k` $3$-smooth numbers
satisfies `practicalOf (twoThreeSmoothPrefix k) = {m : ℕ+ | (m : ℕ) % 6 ≠ 3}`. -/
theorem practicalOf_twoThreeSmoothPrefix_eq {k : ℕ} (hk : 3 ≤ k) :
    practicalOf (twoThreeSmoothPrefix k) = {m : ℕ+ | (m : ℕ) % 6 ≠ 3} := by
  set N : ℕ+ := nthTwoThreeSmooth (k - 1)
  have h3_le_N : (3 : ℕ+) ≤ N :=
    nthTwoThreeSmooth_two ▸ strictMono_nthTwoThreeSmooth.monotone (by omega : 2 ≤ k - 1)
  have hpref_eq : twoThreeSmoothPrefix k = twoThreeSmoothSet ∩ Set.Iic N := by
    ext x; simp only [mem_twoThreeSmoothPrefix, Set.mem_inter_iff, Set.mem_Iic]
    refine ⟨fun ⟨i, hik, hix⟩ ↦ hix ▸ ⟨nthTwoThreeSmooth_mem_twoThreeSmoothSet i,
      strictMono_nthTwoThreeSmooth.monotone (by omega : i ≤ k - 1)⟩, fun ⟨hx_sm, hx_le⟩ ↦ ?_⟩
    rcases range_nthTwoThreeSmooth.symm.subset hx_sm with ⟨i, rfl⟩
    have hi_le : i ≤ k - 1 := strictMono_nthTwoThreeSmooth.le_iff_le.mp hx_le
    exact ⟨i, by omega, rfl⟩
  ext m
  rw [mem_practicalOf, isAPractical_iff, hpref_eq, ← Set.inter_assoc,
    divisorsSet_inter_twoThreeSmoothSet, Set.mem_ofPred_eq]
  by_cases hmod : (m : ℕ) % 6 = 3
  · refine iff_of_false (fun hp ↦ ?_) (by simp [hmod])
    rcases (factorization_two_zero_and_three_pos_iff_mod_six m).mpr hmod with ⟨hr0, hl1⟩
    rw [hr0, pow_zero, one_mul] at hp
    have h1_in : (1 : ℕ+) ∈ divisorsSet ((3 : ℕ+) ^ (m : ℕ).factorization 3) ∩ Set.Iic N :=
      ⟨one_mem_divisorsSet _, Set.mem_Iic.mpr one_le⟩
    have h3_in : (3 : ℕ+) ∈ divisorsSet ((3 : ℕ+) ^ (m : ℕ).factorization 3) ∩ Set.Iic N :=
      ⟨mem_divisorsSet.mpr (dvd_pow_self 3 (by omega)), h3_le_N⟩
    have h2_in := hp.two_mem_of_nontrivial ⟨1, h1_in, 3, h3_in, by decide⟩
    have h2_dvd : 2 ∣ 3 ^ (m : ℕ).factorization 3 := by
      simpa only [mem_divisorsSet, PNat.dvd_iff, PNat.pow_coe, PNat.val_ofNat] using h2_in.1
    have := Nat.prime_two.dvd_of_dvd_pow h2_dvd
    omega
  · refine iff_of_true ?_ hmod
    have hm_sm : m ∈ practicalOf twoThreeSmoothSet := by
      rw [practicalOf_twoThreeSmoothSet_eq, Set.mem_ofPred_eq]; exact hmod
    rw [mem_practicalOf, isAPractical_iff, divisorsSet_inter_twoThreeSmoothSet] at hm_sm
    exact hm_sm.inter_Iic N

private lemma twoThreeSmoothPrefix_three : twoThreeSmoothPrefix 3 = oneTwoThreeSet := by
  ext x; simp only [mem_twoThreeSmoothPrefix, mem_oneTwoThreeSet]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact Or.inl nthTwoThreeSmooth_zero
    · exact Or.inr (Or.inl nthTwoThreeSmooth_one)
    · exact Or.inr (Or.inr nthTwoThreeSmooth_two)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, nthTwoThreeSmooth_zero⟩
    · exact ⟨1, by decide, nthTwoThreeSmooth_one⟩
    · exact ⟨2, by decide, nthTwoThreeSmooth_two⟩

/-- Exact characterization of `{1, 2, 3}`-practical numbers:
`practicalOf {1, 2, 3} = {k : ℕ+ | (k : ℕ) % 6 ≠ 3}`. -/
theorem practicalOf_oneTwoThreeSet_eq :
    practicalOf oneTwoThreeSet = {k : ℕ+ | (k : ℕ) % 6 ≠ 3} := by
  rw [← twoThreeSmoothPrefix_three]
  exact practicalOf_twoThreeSmoothPrefix_eq (by decide)

/-- `{1, 2, 3} ≺ₚ {2^n 3^ε : n ∈ ℕ, ε ∈ {0, 1}}`. -/
theorem practicalLe_oneTwoThree_twoPowThreeEps : oneTwoThreeSet ≺ₚ twoPowThreeEpsSet := by
  rw [practicalLe_iff, practicalOf_oneTwoThreeSet_eq, practicalOf_twoPowThreeEpsSet_eq]
  refine ⟨?_, Set.Subset.rfl⟩
  rintro x (rfl | rfl | rfl)
  · exact ⟨0, 0, Or.inl rfl, by decide⟩
  · exact ⟨1, 0, Or.inl rfl, by decide⟩
  · exact ⟨0, 1, Or.inr rfl, by decide⟩

/-- `{2^n 3^ε : n ∈ ℕ, ε ∈ {0, 1}} ≺ₚ {2^n 3^m : n, m ∈ ℕ}`. -/
theorem practicalLe_twoPowThreeEps_twoThreeSmooth : twoPowThreeEpsSet ≺ₚ twoThreeSmoothSet := by
  rw [practicalLe_iff, practicalOf_twoPowThreeEpsSet_eq, practicalOf_twoThreeSmoothSet_eq]
  exact ⟨fun _ ⟨n, ε, _, hx⟩ ↦ ⟨n, ε, hx⟩, Set.Subset.rfl⟩

private lemma two_mul_sigmaOne_three_pow (l : ℕ) :
    2 * sigmaOne ((3 : ℕ+) ^ l) + 1 = 3 ^ (l + 1) := by
  rw [sigmaOne_def, PNat.pow_coe, PNat.val_ofNat,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three, mul_comm]
  simpa using geom_sum_mul_add (2 : ℕ) (l + 1)

/-- The set `twoThreeSmoothSet = {2^n 3^m : n, m ∈ ℕ}` is `≺ₚ`-maximal. -/
theorem isPracticalMaximal_twoThreeSmoothSet : IsPracticalMaximal twoThreeSmoothSet := by
  rw [isPracticalMaximal_iff]
  intro B hprec
  by_contra hne
  have hss : twoThreeSmoothSet ⊂ B := lt_of_le_of_ne hprec.subset (Ne.symm hne)
  have hstep := practicalLe_union_min_sdiff hss hprec
  set k : ℕ+ := minSdiff (Set.nonempty_of_ssubset hss)
  have hk_not : k ∉ twoThreeSmoothSet := (minSdiff_mem (Set.nonempty_of_ssubset hss)).2
  set r : ℕ := (k : ℕ).factorization 2
  set l : ℕ := (k : ℕ).factorization 3
  have hprod_dvd : 2 ^ r * 3 ^ l ∣ (k : ℕ) :=
    ((by decide : Nat.Coprime 2 3).pow r l).mul_dvd_of_dvd_of_dvd
      (Nat.ordProj_dvd (k : ℕ) 2) (Nat.ordProj_dvd (k : ℕ) 3)
  set m : ℕ := (k : ℕ) / (2 ^ r * 3 ^ l)
  have hk_eq : 2 ^ r * 3 ^ l * m = (k : ℕ) := Nat.mul_div_cancel' hprod_dvd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ k.ne_zero (by rw [← hk_eq, hm0, mul_zero])
  have hm_ne1 : m ≠ 1 := fun hm1 ↦ hk_not ⟨r, l, PNat.eq (by
    rw [← hk_eq, hm1, mul_one, PNat.mul_coe, PNat.pow_coe, PNat.pow_coe,
      PNat.val_ofNat, PNat.val_ofNat])⟩
  have h2_ndvd_m : ¬ (2 ∣ m) := fun ⟨u, hu⟩ ↦ by
    have hpow_dvd : 2 ^ (r + 1) ∣ (k : ℕ) := ⟨3 ^ l * u, by rw [← hk_eq, hu, pow_succ]; ring⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two k.ne_zero).mp hpow_dvd; omega
  have h3_ndvd_m : ¬ (3 ∣ m) := fun ⟨u, hu⟩ ↦ by
    have hpow_dvd : 3 ^ (l + 1) ∣ (k : ℕ) := ⟨2 ^ r * u, by rw [← hk_eq, hu, pow_succ]; ring⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three k.ne_zero).mp hpow_dvd; omega
  have hm_ge5 : 5 ≤ m := by omega
  set k₀ : ℕ+ := if r = 0 then 2 * k else k
  have hk_dvd_k0 : k ∣ k₀ := by
    dsimp only [k₀]
    split_ifs
    · exact dvd_mul_left k 2
    · exact dvd_rfl
  have h2_dvd_k0 : 2 ∣ (k₀ : ℕ) := by
    dsimp only [k₀]; split_ifs with hr0
    · rw [PNat.mul_coe, PNat.val_ofNat]; exact dvd_mul_right 2 (k : ℕ)
    · exact dvd_trans (dvd_pow_self 2 hr0) (Nat.ordProj_dvd (k : ℕ) 2)
  have hk0_prac : k₀ ∈ practicalOf twoThreeSmoothSet := by
    rw [practicalOf_twoThreeSmoothSet_eq, Set.mem_ofPred_eq]; omega
  have hk0_prac_ext := hstep.practicalOf_subset hk0_prac
  rw [mem_practicalOf, isAPractical_iff, Set.inter_union_distrib_left,
    Set.inter_eq_self_of_subset_right
      (Set.singleton_subset_iff.mpr (mem_divisorsSet.mpr hk_dvd_k0)),
    isPracticalSet_union_singleton_iff (isAPractical_iff.mp (mem_practicalOf.mp hk0_prac))]
    at hk0_prac_ext
  set r' : ℕ := max 1 r
  have hk0_fac2 : (k₀ : ℕ).factorization 2 = r' := by
    dsimp only [k₀, r']; split_ifs with hr0
    · rw [PNat.mul_coe, PNat.val_ofNat, Nat.factorization_mul (by decide) k.ne_zero,
        Finsupp.add_apply, Nat.prime_two.factorization_self]
      simp [r, hr0]
    · exact (max_eq_right (Nat.one_le_iff_ne_zero.mpr hr0)).symm
  have hk0_fac3 : (k₀ : ℕ).factorization 3 = l := by
    dsimp only [k₀]; split_ifs with hr0
    · rw [PNat.mul_coe, PNat.val_ofNat, Nat.factorization_mul (by decide) k.ne_zero,
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add]
    · rfl
  rw [divisorsSet_inter_twoThreeSmoothSet, hk0_fac2, hk0_fac3, setSum_divisorsSet] at hk0_prac_ext
  have hcop_pnat : ((2 : ℕ+) ^ r').Coprime ((3 : ℕ+) ^ l) :=
    PNat.coprime_coe.mp (by simpa only [PNat.pow_coe, PNat.val_ofNat] using
      (by decide : Nat.Coprime 2 3).pow r' l)
  have hk_le_σ : (k : ℕ) ≤ (2 ^ (r' + 1) - 1) * sigmaOne ((3 : ℕ+) ^ l) + 1 := by
    rw [sigmaOne_mul_of_coprime hcop_pnat, sigmaOne_two_pow] at hk0_prac_ext
    exact_mod_cast hk0_prac_ext
  have h3_σ := two_mul_sigmaOne_three_pow l
  have h3_pos : 0 < 3 ^ l := by positivity
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hr'1 : r' = 1 := by simp [r', hr0]
    rw [hr'1] at hk_le_σ
    rw [hr0, pow_zero, one_mul] at hk_eq
    have hge : 5 * 3 ^ l ≤ (k : ℕ) := by
      rw [← hk_eq, mul_comm _ m]; exact Nat.mul_le_mul_right (3 ^ l) hm_ge5
    have : 2 * (k : ℕ) ≤ 3 * (2 * sigmaOne ((3 : ℕ+) ^ l)) + 2 := by omega
    rw [pow_succ'] at h3_σ; omega
  · have hr'_eq : r' = r := max_eq_right hr_pos
    rw [hr'_eq] at hk_le_σ
    have h2r_ge2 : 2 ≤ 2 ^ r :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hr_pos)
    have hge : 5 * (2 ^ r * 3 ^ l) ≤ (k : ℕ) := by
      rw [← hk_eq, mul_comm _ m]; exact Nat.mul_le_mul_right (2 ^ r * 3 ^ l) hm_ge5
    have h2_σ_le : 2 * ((2 ^ (r + 1) - 1) * sigmaOne ((3 : ℕ+) ^ l) + 1) =
        (2 * 2 ^ r - 1) * (3 * 3 ^ l - 1) + 2 := by
      have h1 : 2 * sigmaOne ((3 : ℕ+) ^ l) = 3 * 3 ^ l - 1 := by rw [pow_succ'] at h3_σ; omega
      rw [pow_succ']
      calc 2 * ((2 * 2 ^ r - 1) * sigmaOne ((3 : ℕ+) ^ l) + 1)
        _ = (2 * 2 ^ r - 1) * (2 * sigmaOne ((3 : ℕ+) ^ l)) + 2 := by ring
        _ = (2 * 2 ^ r - 1) * (3 * 3 ^ l - 1) + 2 := by rw [h1]
    have hle_fac : (2 * 2 ^ r - 1) * (3 * 3 ^ l - 1) ≤ 6 * (2 ^ r * 3 ^ l) :=
      (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans_eq (by ring)
    have h2r3l_ge2 : 2 ≤ 2 ^ r * 3 ^ l := le_trans h2r_ge2 (Nat.le_mul_of_pos_right _ h3_pos)
    omega

end ThreeSmoothExamples

/-! ### Removal Theorems -/

section RemovalTheorems

/-- Removing an element strictly greater than the maximum of a finite nonempty set `A` cannot lose
`A`-practical numbers: `practicalOf (A ∪ {n}) ⊆ practicalOf A`. -/
theorem practicalOf_union_singleton_subset_of_gt_max {A : Set ℕ+} {n : ℕ+}
    (hA : A.Finite) (hne : A.Nonempty)
    (hmax : hA.toFinset.max' (hA.toFinset_nonempty.mpr hne) < n) :
    practicalOf (A ∪ {n}) ⊆ practicalOf A := by
  intro m hm
  rw [mem_practicalOf, isAPractical_iff] at hm ⊢
  have hinter : divisorsSet m ∩ A = (divisorsSet m ∩ (A ∪ {n})) ∩ Set.Iio n := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_Iio]
    exact ⟨fun ⟨hxm, hxA⟩ ↦ ⟨⟨hxm, Or.inl hxA⟩,
      (Finset.le_max' hA.toFinset x (hA.mem_toFinset.mpr hxA)).trans_lt hmax⟩,
      fun ⟨⟨hxm, hxAn⟩, hxn⟩ ↦ ⟨hxm, hxAn.resolve_right hxn.ne⟩⟩
  rw [hinter]; exact hm.inter_Iio n

/-- If `A` is finite and every `a ∈ A` satisfies `a < n`, then
`practicalOf (A ∪ {n}) ⊆ practicalOf A`. -/
theorem practicalOf_union_singleton_subset_of_forall_lt {A : Set ℕ+} {n : ℕ+}
    (hA : A.Finite) (hlt : ∀ a ∈ A, a < n) :
    practicalOf (A ∪ {n}) ⊆ practicalOf A := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine practicalOf_union_singleton_subset_of_gt_max hA hne ?_
    exact (Finset.max'_lt_iff _ _).mpr fun a ha ↦ hlt a (hA.mem_toFinset.mp ha)

/-- If `A` is finite, `n` is practical, `properDivisorsSet n ⊆ A`, and
`sSup ((↑) '' (A \ properDivisorsSet n)) ≤ aliquotSum n + 1`, then `a * n ∈ practicalOf A` for
every `a : ℕ+`. -/
theorem mul_mem_practicalOf_of_sup_sdiff_le {A : Set ℕ+} {n : ℕ+}
    (hA : A.Finite) (hn_prac : IsPractical n) (hS : properDivisorsSet n ⊆ A)
    (hsup : sSup (((↑) : ℕ+ → ℕ) '' (A \ properDivisorsSet n)) ≤ aliquotSum n + 1) (a : ℕ+) :
    a * n ∈ practicalOf A := by
  rw [mem_practicalOf, isAPractical_iff]
  have hS_prac : IsPracticalSet (properDivisorsSet n) :=
    isQuasiPractical_iff.mp (isQuasiPractical_iff_isPractical_or_prime.mpr (Or.inl hn_prac))
  have hS_sub : properDivisorsSet n ⊆ divisorsSet (a * n) ∩ A :=
    Set.subset_inter ((properDivisorsSet_subset_divisorsSet n).trans
      (divisorsSet_mono_of_dvd (dvd_mul_left n a))) hS
  set B : Set ℕ+ := (divisorsSet (a * n) ∩ A) \ properDivisorsSet n
  have hbdd : BddAbove (((↑) : ℕ+ → ℕ) '' (A \ properDivisorsSet n)) :=
    (hA.sdiff.image ((↑) : ℕ+ → ℕ)).bddAbove
  rw [(Set.union_sdiff_cancel hS_sub).symm]
  refine hS_prac.union_of_forall_le_setSum_add_one ((hA.inter_of_right _).sdiff) fun b hb ↦ ?_
  rw [setSum_properDivisorsSet]
  exact_mod_cast ((le_csSup hbdd ⟨b, ⟨hb.1.2, hb.2⟩, rfl⟩).trans hsup : (b : ℕ) ≤ aliquotSum n + 1)

/-- Interior removal/invariance theorem: if `A` is finite, `n ∉ A` is practical with
`properDivisorsSet n ⊆ A`, and `sSup ((↑) '' (A \ properDivisorsSet n)) ≤ aliquotSum n + 1`, then
`practicalOf (A ∪ {n}) = practicalOf A`. -/
theorem practicalOf_union_singleton_eq_of_sup_sdiff_le {A : Set ℕ+} {n : ℕ+}
    (hA : A.Finite) (hn_prac : IsPractical n) (hS : properDivisorsSet n ⊆ A) (hn : n ∉ A)
    (hsup : sSup (((↑) : ℕ+ → ℕ) '' (A \ properDivisorsSet n)) ≤ aliquotSum n + 1) :
    practicalOf (A ∪ {n}) = practicalOf A := by
  have hnotp : ¬ (n.Prime ∧ 3 ≤ n) := by
    rintro ⟨hp, hn3⟩
    have hn_gt1 : 1 < (n : ℕ) := lt_of_lt_of_le (by decide : 1 < 3) hn3
    have h2_dvd : 2 ∣ (n : ℕ) := (isPractical_iff_coe.mp hn_prac).two_dvd_of_one_lt hn_gt1
    have := (hp.eq_one_or_self_of_dvd 2 h2_dvd).resolve_left (by decide)
    exact absurd hn3 (show ¬ (3 ≤ (n : ℕ)) by omega)
  have hσ : (2 * (n : ℕ) : ℕ∞) ≤
      (sigmaOne n : ℕ∞) + (⨅ x ∈ A \ divisorsSet n, ((x : ℕ) : ℕ∞)) + 1 := by
    calc (2 * (n : ℕ) : ℕ∞)
      _ ≤ (sigmaOne n : ℕ∞) + 1 := by exact_mod_cast hn_prac.two_mul_le_sigmaOne_add_one
      _ ≤ (sigmaOne n : ℕ∞) + (⨅ x ∈ A \ divisorsSet n, ((x : ℕ) : ℕ∞)) + 1 := by
        rw [add_right_comm]; exact le_self_add
  refine Set.Subset.antisymm (fun m hm ↦ ?_)
    (practicalLe_union_singleton_of_sigma_bound hnotp hS hn hσ).practicalOf_subset
  by_cases hdvd : n ∣ m
  · rcases hdvd with ⟨a, rfl⟩; rw [mul_comm]
    exact mul_mem_practicalOf_of_sup_sdiff_le hA hn_prac hS hsup a
  · rw [mem_practicalOf, isAPractical_iff] at hm ⊢
    rwa [Set.inter_union_distrib_left,
      Set.inter_singleton_eq_empty.mpr (mt mem_divisorsSet.mp hdvd), Set.union_empty] at hm

end RemovalTheorems

end Papers.arxiv_2405_18225
