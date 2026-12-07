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

public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2408_14104.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.OrderCount

/-!
# Degree and Size of Order-Divisor Graphs of Dihedral Groups

This module formalizes Section 4.2 of `arXiv:2408.14104v2`, establishing explicit formulas for the
lower degree, upper degree, vertex degree, and edge count (size) of the order-divisor graph
$OD(D_n)$ of the dihedral group $D_n$ (`DihedralGroup n`) for odd and even integers $n \geq 3$, as
well as the worked examples on $OD(D_4)$ and $OD(D_5)$ (Example 31, Tables 2 and 3).

## Main results

* `Papers.arxiv_2408_14104.orderOf_r_eq_addOrderOf`,
  `Papers.arxiv_2408_14104.card_rotations_orderOf_eq_totient`,
  `Papers.arxiv_2408_14104.card_reflections_orderOf_eq_two`: Element orders of rotations and
  reflections in `DihedralGroup n`.
* `Papers.arxiv_2408_14104.example_31_table_2_orderOf_d4`,
  `Papers.arxiv_2408_14104.example_31_table_2_degree_d4`,
  `Papers.arxiv_2408_14104.example_31_table_2_card_edgeFinset_d4`,
  `Papers.arxiv_2408_14104.example_31_table_3_orderOf_d5`,
  `Papers.arxiv_2408_14104.example_31_table_3_degree_d5`,
  `Papers.arxiv_2408_14104.example_31_table_3_card_edgeFinset_d5`: Direct order, vertex degree,
  and size computations for $OD(D_4)$ and $OD(D_5)$ (Example 31, Tables 2 and 3).
* `Papers.arxiv_2408_14104.theorem_5_degree_dihedralGroup_odd`,
  `Papers.arxiv_2408_14104.theorem_5_degree_dihedralGroup_odd_int`: Vertex degree formula in
  $OD(D_n)$ for odd $n \geq 3$ (Theorem 33).
* `Papers.arxiv_2408_14104.theorem_8_degree_dihedralGroup_even`,
  `Papers.arxiv_2408_14104.theorem_8_degree_dihedralGroup_even_int`: Vertex degree formula in
  $OD(D_n)$ for even $n \geq 3$ (Theorem 34).
* `Papers.arxiv_2408_14104.theorem_15_two_mul_card_edgeFinset_dihedralGroup_odd`,
  `Papers.arxiv_2408_14104.theorem_15_card_edgeFinset_dihedralGroup_odd`,
  `Papers.arxiv_2408_14104.theorem_15_card_edgeFinset_dihedralGroup_odd_int`: Graph size formula
  for $OD(D_n)$ for odd $n \geq 3$ (Theorem 35).
* `Papers.arxiv_2408_14104.theorem_16_two_mul_card_edgeFinset_dihedralGroup_even`,
  `Papers.arxiv_2408_14104.theorem_16_card_edgeFinset_dihedralGroup_even`,
  `Papers.arxiv_2408_14104.theorem_16_card_edgeFinset_dihedralGroup_even_int`: Graph size formula
  for $OD(D_n)$ for even $n \geq 3$ (Theorem 36).

## Source correspondence

* Example 31 (Tables 2 and 3, $OD(D_4)$ and $OD(D_5)$):
  `Main-ODG-2.tex`, lines 601--673.
* Theorem 33: `Main-ODG-2.tex`, lines 681--711.
* Theorem 34: `Main-ODG-2.tex`, lines 719--774.
* Theorem 35: `Main-ODG-2.tex`, lines 779--791.
* Theorem 36: `Main-ODG-2.tex`, lines 797--814.
-/

public section

namespace Papers.arxiv_2408_14104

open SimpleGraph Finset

/-! ### Element orders and counting in `DihedralGroup n` -/

/-- For `[NeZero n]`, the multiplicative order of a rotation `DihedralGroup.r i` equals the
additive order of `i : ZMod n`. -/
theorem orderOf_r_eq_addOrderOf {n : ℕ} [NeZero n] (i : ZMod n) :
    orderOf (DihedralGroup.r i) = addOrderOf i := by
  rw [DihedralGroup.orderOf_r]
  have hcoe := ZMod.addOrderOf_coe i.val (NeZero.ne n)
  rw [ZMod.natCast_zmod_val] at hcoe; exact hcoe.symm

private theorem orderOf_r_dvd {n : ℕ} [NeZero n] (i : ZMod n) :
    orderOf (DihedralGroup.r i) ∣ n := by
  rw [orderOf_r_eq_addOrderOf]; simpa [ZMod.card] using addOrderOf_dvd_card (x := i)

private theorem orderOf_dihedralGroup_dvd_or_eq_two {n : ℕ} [NeZero n] (x : DihedralGroup n) :
    orderOf x ∣ n ∨ orderOf x = 2 := by
  rcases x with i | i
  · exact Or.inl (orderOf_r_dvd i)
  · exact Or.inr (DihedralGroup.orderOf_sr i)

private theorem orderOf_dvd_of_orderOf_ne_two {n : ℕ} [NeZero n] (x : DihedralGroup n)
    (h : orderOf x ≠ 2) : orderOf x ∣ n :=
  (orderOf_dihedralGroup_dvd_or_eq_two x).resolve_right h

private theorem orderOf_dvd_of_even {n : ℕ} [NeZero n] (heven : Even n) (x : DihedralGroup n) :
    orderOf x ∣ n := by
  rcases orderOf_dihedralGroup_dvd_or_eq_two x with h | h
  · exact h
  · exact h ▸ heven.two_dvd

/-- For any divisor `m ∣ n` (`n ≠ 0`), the number of rotations `DihedralGroup.r i` (`i : ZMod n`)
of order `m` is `Nat.totient m`. -/
theorem card_rotations_orderOf_eq_totient {n : ℕ} [NeZero n] {m : ℕ} (hm : m ∣ n) :
    #{i : ZMod n | orderOf (DihedralGroup.r i) = m} = Nat.totient m := by
  simp_rw [orderOf_r_eq_addOrderOf]
  exact IsAddCyclic.card_addOrderOf_eq_totient (by simpa [ZMod.card] using hm)

/-- Every reflection `DihedralGroup.sr i` (`i : ZMod n`) has order `2`, so there are `n`
reflections of order `2`. -/
theorem card_reflections_orderOf_eq_two {n : ℕ} [NeZero n] :
    #{i : ZMod n | orderOf (DihedralGroup.sr i) = 2} = n := by
  simp [DihedralGroup.orderOf_sr, ZMod.card]

private theorem sum_dihedralGroup {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (f : DihedralGroup n → M) :
    ∑ x : DihedralGroup n, f x =
      (∑ i : ZMod n, f (DihedralGroup.r i)) + (∑ i : ZMod n, f (DihedralGroup.sr i)) := by
  rw [← Equiv.sum_comp DihedralGroup.equivSum.symm, Fintype.sum_sum_type]; rfl

private theorem card_filter_orderOf_dihedralGroup {n : ℕ} [NeZero n] (P : ℕ → Prop)
    [DecidablePred P] :
    #{x : DihedralGroup n | P (orderOf x)} =
      (∑ d ∈ n.divisors with P d, Nat.totient d) + if P 2 then n else 0 := by
  rw [Finset.card_filter, sum_dihedralGroup]
  have hr : (∑ i : ZMod n, if P (orderOf (DihedralGroup.r i)) then 1 else 0) =
      ∑ d ∈ n.divisors with P d, Nat.totient d := by
    simp_rw [orderOf_r_eq_addOrderOf, ← Finset.card_filter]
    simpa [ZMod.card] using (IsAddCyclic.card_filter_addOrderOf_eq_sum_totient (α := ZMod n) P)
  have hsr : (∑ i : ZMod n, if P (orderOf (DihedralGroup.sr i)) then 1 else 0) =
      if P 2 then n else 0 := by
    simp only [DihedralGroup.orderOf_sr]; split_ifs <;> simp [ZMod.card]
  rw [hr, hsr]

private theorem sum_totient_divisors_filter_ne_and_dvd {n m : ℕ} [NeZero n] (hmn : m ∣ n) :
    (∑ d ∈ n.divisors with d ≠ m ∧ d ∣ m, Nat.totient d) = m - Nat.totient m := by
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hmn
  have hset : {d ∈ n.divisors | d ≠ m ∧ d ∣ m} = m.divisors.erase m := by
    ext d; simp only [mem_filter, mem_erase, Nat.mem_divisors]
    exact ⟨fun ⟨_, hne, hd⟩ ↦ ⟨hne, hd, hm0⟩,
      fun ⟨hne, hd, _⟩ ↦ ⟨⟨dvd_trans hd hmn, NeZero.ne n⟩, hne, hd⟩⟩
  rw [hset]
  have hsum := Finset.sum_erase_add m.divisors Nat.totient (Nat.mem_divisors.mpr ⟨dvd_rfl, hm0⟩)
  rw [Nat.sum_totient] at hsum; omega

private theorem sum_totient_divisors_filter_dvd {n m : ℕ} [NeZero n] (hmn : m ∣ n) :
    (∑ d ∈ n.divisors with m ∣ d, Nat.totient d) =
      ∑ d ∈ (n / m).divisors, Nat.totient (d * m) := by
  have hm0 : m ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne n) hmn
  have hnm0 : n / m ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hmn).mpr ⟨NeZero.ne n, hm0⟩
  refine (Finset.sum_nbij (· * m) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro d hd
    rw [Nat.mem_divisors] at hd; rw [mem_filter, Nat.mem_divisors]
    obtain ⟨k, hk⟩ := hd.1
    exact ⟨⟨⟨k, by rw [← Nat.div_mul_cancel hmn, hk, mul_right_comm]⟩, NeZero.ne n⟩,
      dvd_mul_left m d⟩
  · intro a _ b _ hab; exact mul_right_cancel₀ hm0 hab
  · intro d hd
    rw [mem_coe, mem_filter, Nat.mem_divisors] at hd
    refine ⟨d / m, ?_, Nat.div_mul_cancel hd.2⟩
    rw [mem_coe, Nat.mem_divisors]; exact ⟨Nat.div_dvd_div hd.2 hd.1.1, hnm0⟩

private theorem sum_totient_divisors_filter_upper_add_totient {n m : ℕ} [NeZero n]
    (hmn : m ∣ n) :
    (∑ d ∈ n.divisors with m ≠ d ∧ m ∣ d, Nat.totient d) + Nat.totient m =
      ∑ d ∈ (n / m).divisors, Nat.totient (d * m) := by
  have hset : {d ∈ n.divisors | m ≠ d ∧ m ∣ d} = ({d ∈ n.divisors | m ∣ d}).erase m := by
    ext d; simp only [mem_filter, mem_erase, ne_comm]; tauto
  have hmem : m ∈ {d ∈ n.divisors | m ∣ d} := by simp [Nat.mem_divisors, hmn, NeZero.ne n]
  rw [hset, Finset.sum_erase_add _ _ hmem, sum_totient_divisors_filter_dvd hmn]

private theorem totient_le_sum_totient_div_divisors {n m : ℕ} [NeZero n] (hmn : m ∣ n) :
    Nat.totient m ≤ ∑ d ∈ (n / m).divisors, Nat.totient (d * m) := by
  have := sum_totient_divisors_filter_upper_add_totient hmn; omega

private theorem sum_totient_divisors_filter_upper {n m : ℕ} [NeZero n] (hmn : m ∣ n) :
    (∑ d ∈ n.divisors with m ≠ d ∧ m ∣ d, Nat.totient d) =
      (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - Nat.totient m := by
  have := sum_totient_divisors_filter_upper_add_totient hmn; omega

private theorem lowerDegree_dihedralGroup_eq {n : ℕ} [NeZero n] (x : DihedralGroup n)
    {m : ℕ} (hm : orderOf x = m) :
    lowerDegree x =
      (∑ d ∈ n.divisors with d ≠ m ∧ d ∣ m, Nat.totient d) +
        if 2 ≠ m ∧ 2 ∣ m then n else 0 := by
  classical
  have h : lowerDegree x = #{y : DihedralGroup n | orderOf y ≠ m ∧ orderOf y ∣ m} := by
    simp [lowerDegree_def, lowerNeighbors_def, hm]
  rw [h]; exact card_filter_orderOf_dihedralGroup (fun d ↦ d ≠ m ∧ d ∣ m)

private theorem upperDegree_dihedralGroup_eq {n : ℕ} [NeZero n] (x : DihedralGroup n)
    {m : ℕ} (hm : orderOf x = m) :
    upperDegree x =
      (∑ d ∈ n.divisors with m ≠ d ∧ m ∣ d, Nat.totient d) +
        if m ≠ 2 ∧ m ∣ 2 then n else 0 := by
  classical
  have h : upperDegree x = #{y : DihedralGroup n | m ≠ orderOf y ∧ m ∣ orderOf y} := by
    simp [upperDegree_def, upperNeighbors_def, hm]
  rw [h]; exact card_filter_orderOf_dihedralGroup (fun d ↦ m ≠ d ∧ m ∣ d)

/-- Computable formula for the order of an element of `DihedralGroup n` (`n ≠ 0`). -/
def dihedralOrderOf {n : ℕ} : DihedralGroup n → ℕ
  | DihedralGroup.r i => n / Nat.gcd n i.val
  | DihedralGroup.sr _ => 2

@[simp]
theorem dihedralOrderOf_r {n : ℕ} (i : ZMod n) :
    dihedralOrderOf (DihedralGroup.r i) = n / Nat.gcd n i.val := by rfl

@[simp]
theorem dihedralOrderOf_sr {n : ℕ} (i : ZMod n) :
    dihedralOrderOf (DihedralGroup.sr i) = 2 := by rfl

theorem orderOf_eq_dihedralOrderOf {n : ℕ} [NeZero n] (x : DihedralGroup n) :
    orderOf x = dihedralOrderOf x := by
  rcases x with i | i
  · exact DihedralGroup.orderOf_r i
  · exact DihedralGroup.orderOf_sr i

instance instDecidableRelOrderDivisorGraphDihedralGroup {n : ℕ} [NeZero n] :
    DecidableRel (orderDivisorGraph (DihedralGroup n)).Adj := fun a b ↦
  decidable_of_iff
    (dihedralOrderOf a ≠ dihedralOrderOf b ∧
      (dihedralOrderOf a ∣ dihedralOrderOf b ∨ dihedralOrderOf b ∣ dihedralOrderOf a))
    (by simp [orderDivisorGraph_adj, orderOf_eq_dihedralOrderOf])

/-! ### Identity vertex (`m = 1`) degrees in `DihedralGroup n` -/

/-- An element of `DihedralGroup n` (`n ≠ 0`) of order `1` has lower degree `0`. -/
theorem lowerDegree_dihedralGroup_of_orderOf_eq_one {n : ℕ} [NeZero n] (x : DihedralGroup n)
    (hm : orderOf x = 1) : lowerDegree x = 0 := by
  rw [lowerDegree_dihedralGroup_eq x hm, sum_totient_divisors_filter_ne_and_dvd (one_dvd n)]; rfl

/-- An element of `DihedralGroup n` (`n ≠ 0`) of order `1` has upper degree `2 * n - 1`. -/
theorem upperDegree_dihedralGroup_of_orderOf_eq_one {n : ℕ} [NeZero n] (x : DihedralGroup n)
    (hm : orderOf x = 1) : upperDegree x = 2 * n - 1 := by
  rw [upperDegree_dihedralGroup_eq x hm, sum_totient_divisors_filter_upper (one_dvd n)]
  have hsum : (∑ d ∈ (n / 1).divisors, Nat.totient (d * 1)) = n := by
    simpa using Nat.sum_totient n
  have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [hsum]; change (n - 1) + n = 2 * n - 1; omega

/-- An element of `DihedralGroup n` (`n ≠ 0`) of order `1` has degree `2 * n - 1` in
`orderDivisorGraph (DihedralGroup n)`. -/
theorem degree_dihedralGroup_of_orderOf_eq_one {n : ℕ} [NeZero n] (x : DihedralGroup n)
    (hm : orderOf x = 1) : (orderDivisorGraph (DihedralGroup n)).degree x = 2 * n - 1 := by
  rw [degree_orderDivisorGraph_eq_lowerDegree_add_upperDegree,
    lowerDegree_dihedralGroup_of_orderOf_eq_one x hm,
    upperDegree_dihedralGroup_of_orderOf_eq_one x hm, zero_add]

/-! ### Theorem 33: Vertex degree in $OD(D_n)$ for odd $n \geq 3$ -/

/-- For odd `n ≥ 3`, `x : DihedralGroup n` of order `m > 2` has lower degree `m - φ(m)`. -/
theorem lowerDegree_dihedralGroup_odd_of_two_lt {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) (hm2 : 2 < m) :
    have : NeZero n := ⟨by omega⟩
    lowerDegree x = m - Nat.totient m := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hmn : m ∣ n := hm ▸ orderOf_dvd_of_orderOf_ne_two x (by omega)
  have hnot2 : ¬ (2 ∣ m) := by
    rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr (hodd.of_dvd_nat hmn)
  rw [lowerDegree_dihedralGroup_eq x hm, sum_totient_divisors_filter_ne_and_dvd hmn,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot2 h.2)), add_zero]

/-- For `n ≥ 3`, an element `x : DihedralGroup n` of order `m > 2` has upper degree
`(∑_{d | n / m} φ(d * m)) - φ(m)`. -/
theorem upperDegree_dihedralGroup_odd_of_two_lt {n : ℕ} (hn : 3 ≤ n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) (hm2 : 2 < m) :
    have : NeZero n := ⟨by omega⟩
    upperDegree x = (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - Nat.totient m := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hmn : m ∣ n := hm ▸ orderOf_dvd_of_orderOf_ne_two x (by omega)
  have hnot2 : ¬ (m ≠ 2 ∧ m ∣ 2) := fun ⟨_, hdvd⟩ ↦ by
    have := Nat.le_of_dvd (by decide) hdvd; omega
  rw [upperDegree_dihedralGroup_eq x hm, sum_totient_divisors_filter_upper hmn,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot2 h)), add_zero]

/-- For odd `n ≥ 3`, an element `x : DihedralGroup n` of order `m > 2` has degree
`m + (∑_{d | n / m} φ(d * m)) - 2 * φ(m)` in `orderDivisorGraph (DihedralGroup n)`. -/
theorem degree_dihedralGroup_odd_of_two_lt {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) (hm2 : 2 < m) :
    have : NeZero n := ⟨by omega⟩
    (orderDivisorGraph (DihedralGroup n)).degree x =
      m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hmn : m ∣ n := hm ▸ orderOf_dvd_of_orderOf_ne_two x (by omega)
  have := Nat.totient_le m; have := totient_le_sum_totient_div_divisors hmn
  rw [degree_orderDivisorGraph_eq_lowerDegree_add_upperDegree,
    lowerDegree_dihedralGroup_odd_of_two_lt hn hodd x hm hm2,
    upperDegree_dihedralGroup_odd_of_two_lt hn x hm hm2]; omega

/-- For `n ≥ 3`, an element `x : DihedralGroup n` of order `2` has lower degree `1`. -/
theorem lowerDegree_dihedralGroup_of_orderOf_eq_two {n : ℕ} (hn : 3 ≤ n)
    (x : DihedralGroup n) (hm : orderOf x = 2) :
    have : NeZero n := ⟨by omega⟩
    lowerDegree x = 1 := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  rw [lowerDegree_dihedralGroup_eq x hm]
  have hset : {d ∈ n.divisors | d ≠ 2 ∧ d ∣ 2} = {1} := by
    ext d; simp only [mem_filter, Nat.mem_divisors, mem_singleton]
    refine ⟨fun ⟨_, hne, hd⟩ ↦ ?_, fun hd ↦ hd ▸ ⟨⟨one_dvd n, NeZero.ne n⟩, by decide, one_dvd 2⟩⟩
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact h1
    · exact False.elim (hne h2)
  rw [hset]; rfl

/-- For odd `n ≥ 3`, an element `x : DihedralGroup n` of order `2` has upper degree `0`. -/
theorem upperDegree_dihedralGroup_odd_of_orderOf_eq_two {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (x : DihedralGroup n) (hm : orderOf x = 2) :
    have : NeZero n := ⟨by omega⟩
    upperDegree x = 0 := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  rw [upperDegree_dihedralGroup_eq x hm]
  have hnot2 : ¬ (2 ∣ n) := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hodd
  have hset : {d ∈ n.divisors | 2 ≠ d ∧ 2 ∣ d} = ∅ := by
    ext d; simp only [mem_filter, Nat.mem_divisors, notMem_empty, iff_false, not_and]
    exact fun hd _ hd2 ↦ hnot2 (dvd_trans hd2 hd.1)
  rw [hset]; rfl

/-- For odd `n ≥ 3`, an element `x : DihedralGroup n` of order `2` has degree `1` in
`orderDivisorGraph (DihedralGroup n)`. -/
theorem degree_dihedralGroup_odd_of_orderOf_eq_two {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (x : DihedralGroup n) (hm : orderOf x = 2) :
    have : NeZero n := ⟨by omega⟩
    (orderDivisorGraph (DihedralGroup n)).degree x = 1 := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  rw [degree_orderDivisorGraph_eq_lowerDegree_add_upperDegree,
    lowerDegree_dihedralGroup_of_orderOf_eq_two hn x hm,
    upperDegree_dihedralGroup_odd_of_orderOf_eq_two hn hodd x hm]

/-- **Theorem 33** (in `ℕ`): For odd `n ≥ 3` and `x : DihedralGroup n` of order `m`,
the degree of `x` in `orderDivisorGraph (DihedralGroup n)` is
`m + (∑_{d | n / m} φ(d * m)) - 2 * φ(m)` if `m > 2`, `2 * n - 1` if `m = 1`, and `1` if `m = 2`. -/
theorem theorem_5_degree_dihedralGroup_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) :
    have : NeZero n := ⟨by omega⟩
    (orderDivisorGraph (DihedralGroup n)).degree x =
      if 2 < m then m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m
      else if m = 1 then 2 * n - 1 else 1 := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hmpos : 0 < m := hm ▸ orderOf_pos x
  split_ifs with h2 h1
  · exact degree_dihedralGroup_odd_of_two_lt hn hodd x hm h2
  · subst h1; exact degree_dihedralGroup_of_orderOf_eq_one x hm
  · obtain rfl : m = 2 := by omega
    exact degree_dihedralGroup_odd_of_orderOf_eq_two hn hodd x hm

/-- **Theorem 33** (in `ℤ`): Integer formulation of the vertex degree formula in
`orderDivisorGraph (DihedralGroup n)` for odd `n ≥ 3`. -/
theorem theorem_5_degree_dihedralGroup_odd_int {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) :
    have : NeZero n := ⟨by omega⟩
    ((orderDivisorGraph (DihedralGroup n)).degree x : ℤ) =
      if 2 < m then
        (m : ℤ) - 2 * (Nat.totient m : ℤ) + ∑ d ∈ (n / m).divisors, (Nat.totient (d * m) : ℤ)
      else if m = 1 then 2 * (n : ℤ) - 1 else 1 := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  rw [theorem_5_degree_dihedralGroup_odd hn hodd x hm]
  split_ifs with h2 h1
  · have hmn : m ∣ n := hm ▸ orderOf_dvd_of_orderOf_ne_two x (by omega)
    have := Nat.totient_le m; have := totient_le_sum_totient_div_divisors hmn
    rw [Nat.cast_sub (by omega)]; push_cast; omega
  · omega
  · rfl

/-! ### Theorem 34: Vertex degree in $OD(D_n)$ for even $n \geq 3$ -/

/-- For even `n ≥ 3`, `x : DihedralGroup n` of odd order `m` has lower degree `m - φ(m)`. -/
theorem lowerDegree_dihedralGroup_even_of_odd {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) (hmodd : Odd m) :
    have : NeZero n := ⟨by omega⟩
    lowerDegree x = m - Nat.totient m := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hmn : m ∣ n := hm ▸ orderOf_dvd_of_even heven x
  have hnot2 : ¬ (2 ∣ m) := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hmodd
  rw [lowerDegree_dihedralGroup_eq x hm, sum_totient_divisors_filter_ne_and_dvd hmn,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot2 h.2)), add_zero]

/-- For even `n ≥ 3`, an element `x : DihedralGroup n` of odd order `m > 1` has upper degree
`(∑_{d | n / m} φ(d * m)) - φ(m)`. -/
theorem upperDegree_dihedralGroup_even_of_odd {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) (hmodd : Odd m) (hm1 : 1 < m) :
    have : NeZero n := ⟨by omega⟩
    upperDegree x = (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - Nat.totient m := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hmn : m ∣ n := hm ▸ orderOf_dvd_of_even heven x
  have hnot2 : ¬ (m ≠ 2 ∧ m ∣ 2) := by
    rintro ⟨_, hdvd⟩; rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | rfl
    · omega
    · exact absurd hmodd (by decide)
  rw [upperDegree_dihedralGroup_eq x hm, sum_totient_divisors_filter_upper hmn,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot2 h)), add_zero]

/-- For even `n ≥ 3`, an element `x : DihedralGroup n` of odd order `m > 1` has degree
`m + (∑_{d | n / m} φ(d * m)) - 2 * φ(m)` in `orderDivisorGraph (DihedralGroup n)`. -/
theorem degree_dihedralGroup_even_of_odd {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) (hmodd : Odd m) (hm1 : 1 < m) :
    have : NeZero n := ⟨by omega⟩
    (orderDivisorGraph (DihedralGroup n)).degree x =
      m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hmn : m ∣ n := hm ▸ orderOf_dvd_of_even heven x
  have := Nat.totient_le m; have := totient_le_sum_totient_div_divisors hmn
  rw [degree_orderDivisorGraph_eq_lowerDegree_add_upperDegree,
    lowerDegree_dihedralGroup_even_of_odd hn heven x hm hmodd,
    upperDegree_dihedralGroup_even_of_odd hn heven x hm hmodd hm1]; omega

/-- For even `n ≥ 3`, an element `x : DihedralGroup n` of order `2` has upper degree
`(∑_{d | n / 2} φ(2 * d)) - 1`. -/
theorem upperDegree_dihedralGroup_even_of_orderOf_eq_two {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    (x : DihedralGroup n) (hm : orderOf x = 2) :
    have : NeZero n := ⟨by omega⟩
    upperDegree x = (∑ d ∈ (n / 2).divisors, Nat.totient (2 * d)) - 1 := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  rw [upperDegree_dihedralGroup_eq x hm, sum_totient_divisors_filter_upper heven.two_dvd]
  have hmul : (∑ d ∈ (n / 2).divisors, Nat.totient (d * 2)) =
      ∑ d ∈ (n / 2).divisors, Nat.totient (2 * d) :=
    Finset.sum_congr rfl fun d _ ↦ by rw [mul_comm]
  rw [hmul]; rfl

/-- For even `n ≥ 3`, an element `x : DihedralGroup n` of order `2` has degree
`∑_{d | n / 2} φ(2 * d)` in `orderDivisorGraph (DihedralGroup n)`. -/
theorem degree_dihedralGroup_even_of_orderOf_eq_two {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    (x : DihedralGroup n) (hm : orderOf x = 2) :
    have : NeZero n := ⟨by omega⟩
    (orderDivisorGraph (DihedralGroup n)).degree x =
      ∑ d ∈ (n / 2).divisors, Nat.totient (2 * d) := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hle : 1 ≤ ∑ d ∈ (n / 2).divisors, Nat.totient (2 * d) := by
    have h := totient_le_sum_totient_div_divisors heven.two_dvd
    have hmul : (∑ d ∈ (n / 2).divisors, Nat.totient (d * 2)) =
        ∑ d ∈ (n / 2).divisors, Nat.totient (2 * d) :=
      Finset.sum_congr rfl fun d _ ↦ by rw [mul_comm]
    simpa [hmul] using h
  rw [degree_orderDivisorGraph_eq_lowerDegree_add_upperDegree,
    lowerDegree_dihedralGroup_of_orderOf_eq_two hn x hm,
    upperDegree_dihedralGroup_even_of_orderOf_eq_two hn heven x hm]; omega

/-- For even `n ≥ 3`, an element `x : DihedralGroup n` of even order `m > 2` has lower degree
`n + m - φ(m)`. -/
theorem lowerDegree_dihedralGroup_even_of_even_two_lt {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) (hmeven : Even m) (hm2 : 2 < m) :
    have : NeZero n := ⟨by omega⟩
    lowerDegree x = n + m - Nat.totient m := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hmn : m ∣ n := hm ▸ orderOf_dvd_of_even heven x
  have := Nat.totient_le m; have hcond : 2 ≠ m ∧ 2 ∣ m := ⟨by omega, hmeven.two_dvd⟩
  rw [lowerDegree_dihedralGroup_eq x hm, sum_totient_divisors_filter_ne_and_dvd hmn,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]; omega

/-- For even `n ≥ 3`, an element `x : DihedralGroup n` of even order `m > 2` has upper degree
`(∑_{d | n / m} φ(d * m)) - φ(m)`. -/
theorem upperDegree_dihedralGroup_even_of_even_two_lt {n : ℕ} (hn : 3 ≤ n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) (hm2 : 2 < m) :
    have : NeZero n := ⟨by omega⟩
    upperDegree x = (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - Nat.totient m :=
  upperDegree_dihedralGroup_odd_of_two_lt hn x hm hm2

/-- For even `n ≥ 3`, an element `x : DihedralGroup n` of even order `m > 2` has degree
`n + m + (∑_{d | n / m} φ(d * m)) - 2 * φ(m)` in `orderDivisorGraph (DihedralGroup n)`. -/
theorem degree_dihedralGroup_even_of_even_two_lt {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) (hmeven : Even m) (hm2 : 2 < m) :
    have : NeZero n := ⟨by omega⟩
    (orderDivisorGraph (DihedralGroup n)).degree x =
      n + m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hmn : m ∣ n := hm ▸ orderOf_dvd_of_even heven x
  have := Nat.totient_le m; have := totient_le_sum_totient_div_divisors hmn
  rw [degree_orderDivisorGraph_eq_lowerDegree_add_upperDegree,
    lowerDegree_dihedralGroup_even_of_even_two_lt hn heven x hm hmeven hm2,
    upperDegree_dihedralGroup_even_of_even_two_lt hn x hm hm2]; omega

/-- **Theorem 34** (in `ℕ`): For even `n ≥ 3` and `x : DihedralGroup n` of order `m`,
the degree of `x` in `orderDivisorGraph (DihedralGroup n)` is `2 * n - 1` if `m = 1`,
`m + (∑_{d | n / m} φ(d * m)) - 2 * φ(m)` if `m > 1` is odd, `∑_{d | n / 2} φ(2 * d)` if `m = 2`,
and `n + m + (∑_{d | n / m} φ(d * m)) - 2 * φ(m)` if `m > 2` is even. -/
theorem theorem_8_degree_dihedralGroup_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) :
    have : NeZero n := ⟨by omega⟩
    (orderDivisorGraph (DihedralGroup n)).degree x =
      if m = 1 then 2 * n - 1
      else if Odd m then m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m
      else if m = 2 then ∑ d ∈ (n / 2).divisors, Nat.totient (2 * d)
      else n + m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hmpos : 0 < m := hm ▸ orderOf_pos x
  split_ifs with h1 hodd h2
  · subst h1; exact degree_dihedralGroup_of_orderOf_eq_one x hm
  · exact degree_dihedralGroup_even_of_odd hn heven x hm hodd (by omega)
  · subst h2; exact degree_dihedralGroup_even_of_orderOf_eq_two hn heven x hm
  · exact degree_dihedralGroup_even_of_even_two_lt hn heven x hm
      (Nat.not_odd_iff_even.mp hodd) (by omega)

/-- **Theorem 34** (in `ℤ`): Integer formulation of the vertex degree formula in
`orderDivisorGraph (DihedralGroup n)` for even `n ≥ 3`. -/
theorem theorem_8_degree_dihedralGroup_even_int {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    (x : DihedralGroup n) {m : ℕ} (hm : orderOf x = m) :
    have : NeZero n := ⟨by omega⟩
    ((orderDivisorGraph (DihedralGroup n)).degree x : ℤ) =
      if m = 1 then 2 * (n : ℤ) - 1
      else if Odd m then
        (m : ℤ) - 2 * (Nat.totient m : ℤ) + ∑ d ∈ (n / m).divisors, (Nat.totient (d * m) : ℤ)
      else if m = 2 then ∑ d ∈ (n / 2).divisors, (Nat.totient (2 * d) : ℤ)
      else
        (n : ℤ) + (m : ℤ) - 2 * (Nat.totient m : ℤ) +
          ∑ d ∈ (n / m).divisors, (Nat.totient (d * m) : ℤ) := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have hmn : m ∣ n := hm ▸ orderOf_dvd_of_even heven x
  have := Nat.totient_le m; have := totient_le_sum_totient_div_divisors hmn
  rw [theorem_8_degree_dihedralGroup_even hn heven x hm]
  split_ifs
  · omega
  · rw [Nat.cast_sub (by omega)]; push_cast; omega
  · push_cast; rfl
  · rw [Nat.cast_sub (by omega)]; push_cast; omega

/-! ### Theorems 35 and 36: Size of $OD(D_n)$ -/

private theorem sum_zmod_addOrderOf {n : ℕ} [NeZero n] (g : ℕ → ℕ) :
    (∑ i : ZMod n, g (addOrderOf i)) = ∑ m ∈ n.divisors, g m * Nat.totient m := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (ZMod n)), addOrderOf i ∈ n.divisors := fun i _ ↦
    Nat.mem_divisors.mpr ⟨by simpa [ZMod.card] using addOrderOf_dvd_card (x := i), NeZero.ne n⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Nat.mem_divisors] at hm
  have hcongr : (∑ i ∈ (Finset.univ : Finset (ZMod n)) with addOrderOf i = m, g (addOrderOf i)) =
      ∑ i ∈ (Finset.univ : Finset (ZMod n)) with addOrderOf i = m, g m :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul,
    IsAddCyclic.card_addOrderOf_eq_totient (by simpa [ZMod.card] using hm.1), mul_comm]

/-- **Theorem 35** (twice the edge count, in `ℕ`): For odd `n ≥ 3`, twice the size
of `orderDivisorGraph (DihedralGroup n)` is
`3 * n - 1 + ∑_{m | n, m > 1} (m + (∑_{d | n / m} φ(d * m)) - 2 * φ(m)) * φ(m)`. -/
theorem theorem_15_two_mul_card_edgeFinset_dihedralGroup_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    have : NeZero n := ⟨by omega⟩
    2 * #(orderDivisorGraph (DihedralGroup n)).edgeFinset =
      3 * n - 1 + ∑ m ∈ n.divisors.filter (1 < ·),
        (m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m) *
          Nat.totient m := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, sum_dihedralGroup]
  have hsr : (∑ i : ZMod n, (orderDivisorGraph (DihedralGroup n)).degree (DihedralGroup.sr i)) =
      n := by
    rw [Finset.sum_congr rfl fun i _ ↦ degree_dihedralGroup_odd_of_orderOf_eq_two hn hodd
      (DihedralGroup.sr i) (DihedralGroup.orderOf_sr i)]; simp [ZMod.card]
  let g : ℕ → ℕ := fun m ↦
    if 2 < m then m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m
    else if m = 1 then 2 * n - 1 else 1
  have hr : (∑ i : ZMod n, (orderDivisorGraph (DihedralGroup n)).degree (DihedralGroup.r i)) =
      ∑ m ∈ n.divisors, g m * Nat.totient m :=
    (Finset.sum_congr rfl fun i _ ↦ theorem_5_degree_dihedralGroup_odd hn hodd
      (DihedralGroup.r i) (orderOf_r_eq_addOrderOf i)).trans (sum_zmod_addOrderOf g)
  rw [hr, hsr, ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.mpr (NeZero.ne n))]
  have hg1 : g 1 * Nat.totient 1 = 2 * n - 1 := by simp [g]
  have herase : n.divisors.erase 1 = n.divisors.filter (1 < ·) := by
    ext m; simp only [mem_erase, mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨hne1, hd, hn0⟩ ↦ ⟨⟨hd, hn0⟩, ?_⟩, fun ⟨⟨hd, hn0⟩, h1lt⟩ ↦ ⟨by omega, hd, hn0⟩⟩
    have := Nat.pos_of_dvd_of_pos hd (by omega); omega
  rw [hg1, herase]
  have hsum : (∑ m ∈ n.divisors.filter (1 < ·), g m * Nat.totient m) =
      ∑ m ∈ n.divisors.filter (1 < ·),
        (m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m) *
          Nat.totient m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [mem_filter, Nat.mem_divisors] at hm
    have hmne2 : m ≠ 2 := fun h ↦ absurd (h ▸ hodd.of_dvd_nat hm.1.1) (by decide)
    have hm2 : 2 < m := by omega
    simp [g, hm2]
  rw [hsum]; omega

/-- **Theorem 35** (in `ℕ`): Size of `orderDivisorGraph (DihedralGroup n)` for odd
`n ≥ 3`. -/
theorem theorem_15_card_edgeFinset_dihedralGroup_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    have : NeZero n := ⟨by omega⟩
    #(orderDivisorGraph (DihedralGroup n)).edgeFinset =
      (3 * n - 1 + ∑ m ∈ n.divisors.filter (1 < ·),
        (m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m) *
          Nat.totient m) / 2 := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have := theorem_15_two_mul_card_edgeFinset_dihedralGroup_odd hn hodd; omega

/-- **Theorem 35** (in `ℤ`): Integer formulation of the size formula for
`orderDivisorGraph (DihedralGroup n)` for odd `n ≥ 3`. -/
theorem theorem_15_card_edgeFinset_dihedralGroup_odd_int {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    have : NeZero n := ⟨by omega⟩
    2 * (#(orderDivisorGraph (DihedralGroup n)).edgeFinset : ℤ) =
      3 * (n : ℤ) - 1 + ∑ m ∈ n.divisors.filter (1 < ·),
        ((m : ℤ) - 2 * (Nat.totient m : ℤ) +
          ∑ d ∈ (n / m).divisors, (Nat.totient (d * m) : ℤ)) * (Nat.totient m : ℤ) := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have h := congrArg (Nat.cast : ℕ → ℤ)
    (theorem_15_two_mul_card_edgeFinset_dihedralGroup_odd hn hodd)
  push_cast at h; rw [h, Nat.cast_sub (by omega)]; push_cast
  refine congrArg ((3 * (n : ℤ) - 1) + ·) (Finset.sum_congr rfl fun m hm ↦ ?_)
  rw [mem_filter, Nat.mem_divisors] at hm
  have := Nat.totient_le m; have := totient_le_sum_totient_div_divisors hm.1.1
  rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- **Theorem 36** (twice the edge count, in `ℕ`): For even `n ≥ 3`, twice the size
of `orderDivisorGraph (DihedralGroup n)` is given by summing the vertex degrees over `m = 1`,
`m = 2` (with `n + 1` elements of order `2`), odd divisors `m > 1`, and even divisors `m > 2`. -/
theorem theorem_16_two_mul_card_edgeFinset_dihedralGroup_even {n : ℕ} (hn : 3 ≤ n)
    (heven : Even n) :
    have : NeZero n := ⟨by omega⟩
    2 * #(orderDivisorGraph (DihedralGroup n)).edgeFinset =
      2 * n - 1 + (n + 1) * (∑ d ∈ (n / 2).divisors, Nat.totient (2 * d)) +
        (∑ m ∈ n.divisors.filter (fun m ↦ 1 < m ∧ Odd m),
          (m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m) *
            Nat.totient m) +
        (∑ m ∈ n.divisors.filter (fun m ↦ 2 < m ∧ Even m),
          (n + m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m) *
            Nat.totient m) := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, sum_dihedralGroup]
  have hsr : (∑ i : ZMod n, (orderDivisorGraph (DihedralGroup n)).degree (DihedralGroup.sr i)) =
      n * (∑ d ∈ (n / 2).divisors, Nat.totient (2 * d)) := by
    rw [Finset.sum_congr rfl fun i _ ↦ degree_dihedralGroup_even_of_orderOf_eq_two hn heven
      (DihedralGroup.sr i) (DihedralGroup.orderOf_sr i)]; simp [ZMod.card]
  let g : ℕ → ℕ := fun m ↦
    if m = 1 then 2 * n - 1
    else if Odd m then m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m
    else if m = 2 then ∑ d ∈ (n / 2).divisors, Nat.totient (2 * d)
    else n + m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m
  have hr : (∑ i : ZMod n, (orderDivisorGraph (DihedralGroup n)).degree (DihedralGroup.r i)) =
      ∑ m ∈ n.divisors, g m * Nat.totient m :=
    (Finset.sum_congr rfl fun i _ ↦ theorem_8_degree_dihedralGroup_even hn heven
      (DihedralGroup.r i) (orderOf_r_eq_addOrderOf i)).trans (sum_zmod_addOrderOf g)
  rw [hr, hsr, ← Finset.sum_filter_add_sum_filter_not n.divisors Odd]
  have h1 : 1 ∈ n.divisors.filter Odd :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, NeZero.ne n⟩, odd_one⟩
  have h2 : 2 ∈ n.divisors.filter (fun m ↦ ¬ Odd m) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨heven.two_dvd, NeZero.ne n⟩, by decide⟩
  rw [← Finset.add_sum_erase (n.divisors.filter Odd) _ h1,
    ← Finset.add_sum_erase (n.divisors.filter (fun m ↦ ¬ Odd m)) _ h2]
  have hg1 : g 1 * Nat.totient 1 = 2 * n - 1 := by simp [g]
  have hg2 : g 2 * Nat.totient 2 = ∑ d ∈ (n / 2).divisors, Nat.totient (2 * d) := by
    have : ¬ Odd 2 := by decide
    simp [g, this]
  have herase1 : (n.divisors.filter Odd).erase 1 = n.divisors.filter (fun m ↦ 1 < m ∧ Odd m) := by
    ext m; simp only [mem_erase, mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨hne1, ⟨hd, hn0⟩, hmodd⟩ ↦ ⟨⟨hd, hn0⟩, ?_, hmodd⟩,
      fun ⟨⟨hd, hn0⟩, h1lt, hmodd⟩ ↦ ⟨by omega, ⟨hd, hn0⟩, hmodd⟩⟩
    have := Nat.pos_of_dvd_of_pos hd (by omega); omega
  have herase2 : (n.divisors.filter (fun m ↦ ¬ Odd m)).erase 2 =
      n.divisors.filter (fun m ↦ 2 < m ∧ Even m) := by
    ext m; simp only [mem_erase, mem_filter, Nat.mem_divisors, Nat.not_odd_iff_even]
    refine ⟨fun ⟨hne2, ⟨hd, hn0⟩, hmeven⟩ ↦ ⟨⟨hd, hn0⟩, ?_, hmeven⟩,
      fun ⟨⟨hd, hn0⟩, h2lt, hmeven⟩ ↦ ⟨by omega, ⟨hd, hn0⟩, hmeven⟩⟩
    have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd (by omega)) hmeven.two_dvd; omega
  rw [hg1, hg2, herase1, herase2]
  have hsum1 : (∑ m ∈ n.divisors.filter (fun m ↦ 1 < m ∧ Odd m), g m * Nat.totient m) =
      ∑ m ∈ n.divisors.filter (fun m ↦ 1 < m ∧ Odd m),
        (m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m) *
          Nat.totient m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [mem_filter] at hm; have hmne1 : m ≠ 1 := by omega
    simp [g, hmne1, hm.2.2]
  have hsum2 : (∑ m ∈ n.divisors.filter (fun m ↦ 2 < m ∧ Even m), g m * Nat.totient m) =
      ∑ m ∈ n.divisors.filter (fun m ↦ 2 < m ∧ Even m),
        (n + m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m) *
          Nat.totient m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [mem_filter] at hm; have hmne1 : m ≠ 1 := by omega
    have hmne2 : m ≠ 2 := by omega
    simp [g, hmne1, hmne2, Nat.not_odd_iff_even.mpr hm.2.2]
  rw [hsum1, hsum2]; ring

/-- **Theorem 36** (in `ℕ`): Size of `orderDivisorGraph (DihedralGroup n)` for even
`n ≥ 3`. -/
theorem theorem_16_card_edgeFinset_dihedralGroup_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    have : NeZero n := ⟨by omega⟩
    #(orderDivisorGraph (DihedralGroup n)).edgeFinset =
      (2 * n - 1 + (n + 1) * (∑ d ∈ (n / 2).divisors, Nat.totient (2 * d)) +
        (∑ m ∈ n.divisors.filter (fun m ↦ 1 < m ∧ Odd m),
          (m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m) *
            Nat.totient m) +
        (∑ m ∈ n.divisors.filter (fun m ↦ 2 < m ∧ Even m),
          (n + m + (∑ d ∈ (n / m).divisors, Nat.totient (d * m)) - 2 * Nat.totient m) *
            Nat.totient m)) / 2 := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have := theorem_16_two_mul_card_edgeFinset_dihedralGroup_even hn heven; omega

/-- **Theorem 36** (in `ℤ`): Integer formulation of the size formula for
`orderDivisorGraph (DihedralGroup n)` for even `n ≥ 3`. -/
theorem theorem_16_card_edgeFinset_dihedralGroup_even_int {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    have : NeZero n := ⟨by omega⟩
    2 * (#(orderDivisorGraph (DihedralGroup n)).edgeFinset : ℤ) =
      2 * (n : ℤ) - 1 + ((n : ℤ) + 1) * (∑ d ∈ (n / 2).divisors, (Nat.totient (2 * d) : ℤ)) +
        (∑ m ∈ n.divisors.filter (fun m ↦ 1 < m ∧ Odd m),
          ((m : ℤ) - 2 * (Nat.totient m : ℤ) +
            ∑ d ∈ (n / m).divisors, (Nat.totient (d * m) : ℤ)) * (Nat.totient m : ℤ)) +
        (∑ m ∈ n.divisors.filter (fun m ↦ 2 < m ∧ Even m),
          ((n : ℤ) + (m : ℤ) - 2 * (Nat.totient m : ℤ) +
            ∑ d ∈ (n / m).divisors, (Nat.totient (d * m) : ℤ)) * (Nat.totient m : ℤ)) := by
  have : NeZero n := ⟨by omega⟩; dsimp only
  have h := congrArg (Nat.cast : ℕ → ℤ)
    (theorem_16_two_mul_card_edgeFinset_dihedralGroup_even hn heven)
  push_cast at h; rw [h, Nat.cast_sub (by omega)]; push_cast
  have hsum1 :
      (∑ x ∈ n.divisors with 1 < x ∧ Odd x,
        (((x + ∑ d ∈ (n / x).divisors, Nat.totient (d * x) - 2 * Nat.totient x : ℕ) : ℤ) *
          (Nat.totient x : ℤ))) =
      ∑ m ∈ n.divisors.filter (fun m ↦ 1 < m ∧ Odd m),
        ((m : ℤ) - 2 * (Nat.totient m : ℤ) +
          ∑ d ∈ (n / m).divisors, (Nat.totient (d * m) : ℤ)) * (Nat.totient m : ℤ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [mem_filter, Nat.mem_divisors] at hm
    have := Nat.totient_le m; have := totient_le_sum_totient_div_divisors hm.1.1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsum2 :
      (∑ x ∈ n.divisors with 2 < x ∧ Even x,
        (((n + x + ∑ d ∈ (n / x).divisors, Nat.totient (d * x) - 2 * Nat.totient x : ℕ) : ℤ) *
          (Nat.totient x : ℤ))) =
      ∑ m ∈ n.divisors.filter (fun m ↦ 2 < m ∧ Even m),
        ((n : ℤ) + (m : ℤ) - 2 * (Nat.totient m : ℤ) +
          ∑ d ∈ (n / m).divisors, (Nat.totient (d * m) : ℤ)) * (Nat.totient m : ℤ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [mem_filter, Nat.mem_divisors] at hm
    have := Nat.totient_le m; have := totient_le_sum_totient_div_divisors hm.1.1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsum1, hsum2]

/-! ### Example 31 (Tables 2 and 3): Orders, degrees, and sizes in $OD(D_4)$ and $OD(D_5)$ -/

/-- **Example 31, Table 2 (Orders in $D_4$)**: Element orders in `DihedralGroup 4`. -/
theorem example_31_table_2_orderOf_d4 :
    orderOf (DihedralGroup.r 0 : DihedralGroup 4) = 1 ∧
    orderOf (DihedralGroup.r 1 : DihedralGroup 4) = 4 ∧
    orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 ∧
    orderOf (DihedralGroup.r 3 : DihedralGroup 4) = 4 ∧
    (∀ i : ZMod 4, orderOf (DihedralGroup.sr i) = 2) := by
  simp only [orderOf_eq_dihedralOrderOf]; decide

/-- **Example 31, Table 2 (Degrees in $OD(D_4)$)**: Vertex degrees in
`orderDivisorGraph (DihedralGroup 4)`. -/
theorem example_31_table_2_degree_d4 :
    (orderDivisorGraph (DihedralGroup 4)).degree (DihedralGroup.r 0) = 7 ∧
    (orderDivisorGraph (DihedralGroup 4)).degree (DihedralGroup.r 1) = 6 ∧
    (orderDivisorGraph (DihedralGroup 4)).degree (DihedralGroup.r 2) = 3 ∧
    (orderDivisorGraph (DihedralGroup 4)).degree (DihedralGroup.r 3) = 6 ∧
    (∀ i : ZMod 4, (orderDivisorGraph (DihedralGroup 4)).degree (DihedralGroup.sr i) = 3) := by
  decide

/-- **Example 31, Table 2 (Size of $OD(D_4)$)**: `orderDivisorGraph (DihedralGroup 4)` has `17`
edges. -/
theorem example_31_table_2_card_edgeFinset_d4 :
    #(orderDivisorGraph (DihedralGroup 4)).edgeFinset = 17 := by decide

/-- **Example 31, Table 3 (Orders in $D_5$)**: Element orders in `DihedralGroup 5`. -/
theorem example_31_table_3_orderOf_d5 :
    orderOf (DihedralGroup.r 0 : DihedralGroup 5) = 1 ∧
    orderOf (DihedralGroup.r 1 : DihedralGroup 5) = 5 ∧
    orderOf (DihedralGroup.r 2 : DihedralGroup 5) = 5 ∧
    orderOf (DihedralGroup.r 3 : DihedralGroup 5) = 5 ∧
    orderOf (DihedralGroup.r 4 : DihedralGroup 5) = 5 ∧
    (∀ i : ZMod 5, orderOf (DihedralGroup.sr i) = 2) := by
  simp only [orderOf_eq_dihedralOrderOf]; decide

/-- **Example 31, Table 3 (Degrees in $OD(D_5)$)**: Vertex degrees in
`orderDivisorGraph (DihedralGroup 5)`. -/
theorem example_31_table_3_degree_d5 :
    (orderDivisorGraph (DihedralGroup 5)).degree (DihedralGroup.r 0) = 9 ∧
    (orderDivisorGraph (DihedralGroup 5)).degree (DihedralGroup.r 1) = 1 ∧
    (orderDivisorGraph (DihedralGroup 5)).degree (DihedralGroup.r 2) = 1 ∧
    (orderDivisorGraph (DihedralGroup 5)).degree (DihedralGroup.r 3) = 1 ∧
    (orderDivisorGraph (DihedralGroup 5)).degree (DihedralGroup.r 4) = 1 ∧
    (∀ i : ZMod 5, (orderDivisorGraph (DihedralGroup 5)).degree (DihedralGroup.sr i) = 1) := by
  decide

/-- **Example 31, Table 3 (Size of $OD(D_5)$)**: `orderDivisorGraph (DihedralGroup 5)` has `9`
edges. -/
theorem example_31_table_3_card_edgeFinset_d5 :
    #(orderDivisorGraph (DihedralGroup 5)).edgeFinset = 9 := by decide

end Papers.arxiv_2408_14104
