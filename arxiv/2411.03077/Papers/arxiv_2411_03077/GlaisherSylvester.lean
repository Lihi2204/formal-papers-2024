module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Carlson, Brian Hopkins, James A.
   Sellers, "Enumeration modulo 4 of overpartitions wherein only even parts can be overlined",
   arXiv:2411.03077, https://arxiv.org/abs/2411.03077, DOI:
   https://doi.org/10.47443/dml.2024.130. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.SelfConjugate

/-!
# Classical Partition Bijections of Glaisher and Sylvester

This module formalizes the two classical 1880s partition bijections of Glaisher and Sylvester used
in the combinatorial parity and modulo-4 arguments for even-part overpartitions, proved in Lean with
standard axioms:

1. **Glaisher's explicit odd-distinct bijection (`glaisherEquiv`)**:
   - `glaisherSplitPart`, `glaisherSplit`, and `glaisherToOdds` repeatedly split even parts into
     equal halves until only odd parts remain, satisfying step invariance under replacing `2 * a` by
     `{a, a}` (`glaisherSplit_step_two_mul`, `glaisherToOdds_eq_of_split_even`).
   - `glaisherMerge` and `glaisherToDistincts` merge repeated parts via binary expansion of
     odd-core multiplicities until all parts are distinct, satisfying step invariance under
     replacing `{a, a}` by `2 * a` (`glaisherMerge_step_two_mul`,
     `glaisherToDistincts_eq_of_merge_pair`).
   - `glaisherEquiv n : {p // p ∈ Nat.Partition.odds n} ≃ {q // q ∈ Nat.Partition.distincts n}`
     pairs odd-part and distinct-part partitions of `n`, has fixed-point set
     `Nat.Partition.oddDistincts n` (`glaisherEquiv_eq_self_iff`,
     `glaisherEquiv_symm_eq_self_iff`), yields a purely bijective proof of Euler's odd-distinct
     theorem (`card_odds_eq_card_distincts_via_glaisher`), and maps `(3, 1, 1, 1, 1, 1, 1)` to
     `(4, 3, 2)` at `n = 9` (`glaisherEquiv_nine_example`).
2. **Sylvester's main-diagonal hook bijection (`sylvesterEquiv`)**:
   - `selfConjugates n` collects all self-conjugate partitions of `n`.
   - `sylvesterEquiv n : {p // p ∈ selfConjugates n} ≃ {q // q ∈ Nat.Partition.oddDistincts n}`
     sends each self-conjugate partition `p` of `n` to the odd-distinct partition formed by the main
     diagonal hook lengths of its Ferrers/Young diagram, proving
     `(selfConjugates n).card = (Nat.Partition.oddDistincts n).card`
     (`card_selfConjugates_eq_card_oddDistincts`) and mapping `(5, 3, 3, 1, 1)` to `(9, 3, 1)` at
     `n = 13` (`sylvesterEquiv_thirteen_example`).

## Main declarations

- `Papers.arxiv_2411_03077.glaisherSplitPart`, `Papers.arxiv_2411_03077.glaisherSplit`,
  `Papers.arxiv_2411_03077.glaisherToOdds`,
  `Papers.arxiv_2411_03077.glaisherToOdds_eq_of_split_even`:
  repeated-halving reduction to odd parts and single-step halving invariance.
- `Papers.arxiv_2411_03077.glaisherMerge`, `Papers.arxiv_2411_03077.glaisherToDistincts`,
  `Papers.arxiv_2411_03077.glaisherToDistincts_eq_of_merge_pair`:
  repeated-merging reduction to distinct parts and single-step merging invariance.
- `Papers.arxiv_2411_03077.glaisherEquiv`,
  `Papers.arxiv_2411_03077.glaisherEquiv_eq_self_iff`,
  `Papers.arxiv_2411_03077.glaisherEquiv_symm_eq_self_iff`,
  `Papers.arxiv_2411_03077.card_odds_eq_card_distincts_via_glaisher`,
  `Papers.arxiv_2411_03077.glaisherEquiv_nine_example`:
  Glaisher's explicit bijection $G : P_o(n) \simeq Q(n)$, fixed-point characterization $Q_o(n)$,
  combinatorial proof of $p_o(n) = q(n)$, and worked example at $n = 9$.
- `Papers.arxiv_2411_03077.selfConjugates`, `Papers.arxiv_2411_03077.sylvesterEquiv`,
  `Papers.arxiv_2411_03077.sylvesterEquiv_apply_parts`,
  `Papers.arxiv_2411_03077.sylvesterEquiv_symm_apply_ofPartition`,
  `Papers.arxiv_2411_03077.card_selfConjugates_eq_card_oddDistincts`,
  `Papers.arxiv_2411_03077.sylvesterEquiv_thirteen_example`:
  self-conjugate partitions of `n`, Sylvester's diagonal-hook bijection
  $S : P(n \mid \text{self-conjugate}) \simeq Q_o(n)$, enumeration identity, and worked example at
  $n = 13$.

## Source correspondence

Source file: `main.tex` (arXiv:2411.03077v1):

- §2.1 (lines 169–188, Table 1 `\label{gtab}`): Glaisher's combinatorial bijection between $P_o(n)$
  and $Q(n)$ (`glaisherToOdds`, `glaisherToDistincts`, `glaisherEquiv`), Euler's identity
  $p_o(n) = q(n)$ (`card_odds_eq_card_distincts_via_glaisher`), fixed points $Q_o(n)$
  (`glaisherEquiv_eq_self_iff`, `glaisherEquiv_symm_eq_self_iff`), and the worked pairing
  $(3, 1^6) \overset{G}{\sim} (4, 3, 2)$ (`glaisherEquiv_nine_example`) alongside representative
  Table 1 pairings (`glaisherEquiv_nine_three_three_ones`, `glaisherEquiv_nine_ones`).
- §2.1 (lines 238–275, Figure 2 `\label{sex}`, Table 3 `\label{stab}`): Sylvester's diagonal-hook
  bijection between $P(n \mid \text{self-conjugate})$ and $Q_o(n)$ (`selfConjugates`,
  `sylvesterEquiv`), identity $p(n \mid \text{self-conjugate}) = q_o(n)$
  (`card_selfConjugates_eq_card_oddDistincts`), Figure 2 pairing
  $(5, 3, 3, 1, 1) \overset{S}{\sim} (9, 3, 1)$ (`sylvesterEquiv_thirteen_example`), and Table 3
  pairing $(5, 5, 4, 4, 2) \overset{S}{\sim} (9, 7, 3, 1)$ (`sylvesterEquiv_twenty_example`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2411_03077

/-! ### Private 2-Adic Decomposition and Binary-Support Helpers -/

private theorem odd_pos {m : ℕ} (hm : Odd m) : 0 < m := by
  obtain ⟨k, rfl⟩ := hm
  omega

private theorem sum_val_eq_sum_finset (S : Finset ℕ) : S.val.sum = ∑ h ∈ S, h := by
  change S.val.sum = (Multiset.map id S.val).sum
  rw [Multiset.map_id]

private def oddCore : ℕ → ℕ
  | 0 => 0
  | n + 1 => if Even (n + 1) then oddCore ((n + 1) / 2) else n + 1

private def twoExp : ℕ → ℕ
  | 0 => 0
  | n + 1 => if Even (n + 1) then twoExp ((n + 1) / 2) + 1 else 0

private theorem oddCore_two_mul {x : ℕ} (hx : 0 < x) : oddCore (2 * x) = oddCore x := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * x = n + 1 := ⟨2 * x - 1, by omega⟩
  have hev : Even (n + 1) := ⟨x, by omega⟩
  have hdiv : (n + 1) / 2 = x := by omega
  rw [hn, oddCore.eq_2]
  split_ifs
  rw [hdiv]

private theorem twoExp_two_mul {x : ℕ} (hx : 0 < x) : twoExp (2 * x) = twoExp x + 1 := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * x = n + 1 := ⟨2 * x - 1, by omega⟩
  have hev : Even (n + 1) := ⟨x, by omega⟩
  have hdiv : (n + 1) / 2 = x := by omega
  rw [hn, twoExp.eq_2]
  split_ifs
  rw [hdiv]

private theorem oddCore_of_odd {m : ℕ} (hm : Odd m) : oddCore m = m := by
  obtain ⟨k, rfl⟩ := hm
  have hne : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  change oddCore (Nat.succ (2 * k)) = 2 * k + 1
  rw [oddCore.eq_2]
  split_ifs
  rfl

private theorem twoExp_of_odd {m : ℕ} (hm : Odd m) : twoExp m = 0 := by
  obtain ⟨k, rfl⟩ := hm
  have hne : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  change twoExp (Nat.succ (2 * k)) = 0
  rw [twoExp.eq_2]
  split_ifs
  rfl

private theorem oddCore_two_pow_mul_of_odd {m : ℕ} (hm : Odd m) (k : ℕ) :
    oddCore (2 ^ k * m) = m := by
  induction k with
  | zero => simpa using oddCore_of_odd hm
  | succ k ih =>
    have hpos : 0 < 2 ^ k * m := Nat.mul_pos (Nat.two_pow_pos k) (odd_pos hm)
    rw [pow_succ', mul_assoc, oddCore_two_mul hpos, ih]

private theorem twoExp_two_pow_mul_of_odd {m : ℕ} (hm : Odd m) (k : ℕ) :
    twoExp (2 ^ k * m) = k := by
  induction k with
  | zero => simpa using twoExp_of_odd hm
  | succ k ih =>
    have hpos : 0 < 2 ^ k * m := Nat.mul_pos (Nat.two_pow_pos k) (odd_pos hm)
    rw [pow_succ', mul_assoc, twoExp_two_mul hpos, ih]

private theorem oddCore_odd_and_decomp {a : ℕ} (ha : 0 < a) :
    Odd (oddCore a) ∧ 2 ^ twoExp a * oddCore a = a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases Nat.even_or_odd a with ⟨b, hb⟩ | hodd
    · have hb_pos : 0 < b := by omega
      have hb_lt : b < a := by omega
      have ha2 : a = 2 * b := by omega
      obtain ⟨ho, hd⟩ := ih b hb_lt hb_pos
      rw [ha2, oddCore_two_mul hb_pos, twoExp_two_mul hb_pos, pow_succ', mul_assoc, hd]
      exact ⟨ho, rfl⟩
    · rw [oddCore_of_odd hodd, twoExp_of_odd hodd, pow_zero, one_mul]
      exact ⟨hodd, rfl⟩

private theorem oddCore_odd {a : ℕ} (ha : 0 < a) : Odd (oddCore a) :=
  (oddCore_odd_and_decomp ha).1

private theorem two_pow_twoExp_mul_oddCore {a : ℕ} (ha : 0 < a) :
    2 ^ twoExp a * oddCore a = a :=
  (oddCore_odd_and_decomp ha).2

private def bitSupport (c : ℕ) : Finset ℕ :=
  (Finset.range c).filter fun k ↦ c.testBit k

private theorem mem_bitSupport {c k : ℕ} : k ∈ bitSupport c ↔ c.testBit k = true := by
  rw [bitSupport, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun hk ↦ ⟨?_, hk⟩⟩
  by_contra! hle
  have hlt : c < 2 ^ k := lt_of_le_of_lt hle k.lt_two_pow_self
  rw [Nat.testBit_lt_two_pow hlt] at hk
  exact Bool.false_ne_true hk

private theorem bitSupport_erase_zero_eq_map (c : ℕ) :
    (bitSupport c).erase 0 = (bitSupport (c / 2)).map ⟨(· + 1), add_left_injective 1⟩ := by
  ext k
  cases k with
  | zero => simp
  | succ j =>
    simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk, mem_bitSupport,
      Nat.testBit_add_one]
    exact ⟨fun h ↦ ⟨j, h.2, rfl⟩, fun ⟨a, ha, haj⟩ ↦ ⟨Nat.succ_ne_zero j, Nat.succ.inj haj ▸ ha⟩⟩

private theorem sum_two_pow_bitSupport (c : ℕ) : ∑ k ∈ bitSupport c, 2 ^ k = c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [bitSupport]
    · have hq_lt : c / 2 < c := Nat.div_lt_self hc (by decide)
      have herase := bitSupport_erase_zero_eq_map c
      have hsum_erase : ∑ k ∈ (bitSupport c).erase 0, 2 ^ k = 2 * (c / 2) := by
        rw [herase, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk, pow_succ']
        rw [← Finset.mul_sum, ih (c / 2) hq_lt]
      by_cases h0 : 0 ∈ bitSupport c
      · have hmod : c % 2 = 1 := by
          rwa [mem_bitSupport, Nat.testBit_zero, decide_eq_true_iff] at h0
        rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase 0 _), pow_zero,
          hsum_erase]
        omega
      · have hmod : c % 2 ≠ 1 := by
          rwa [mem_bitSupport, Nat.testBit_zero, decide_eq_true_iff] at h0
        rw [← Finset.erase_eq_of_notMem h0, hsum_erase]
        omega

private theorem bitSupport_sum_two_pow_aux :
    ∀ N : ℕ, ∀ S : Finset ℕ, (∀ k ∈ S, k < N) → bitSupport (∑ k ∈ S, 2 ^ k) = S
  | 0, S, hS => by
    have hempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦
      absurd (hS k hk) (Nat.not_lt_zero k)
    subst hempty
    simp [bitSupport]
  | N + 1, S, hS => by
    let T : Finset ℕ := (Finset.range N).filter fun j ↦ j + 1 ∈ S
    have hT_lt : ∀ j ∈ T, j < N := fun _ hj ↦ Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have ihT : bitSupport (∑ j ∈ T, 2 ^ j) = T := bitSupport_sum_two_pow_aux N T hT_lt
    have herase : S.erase 0 = T.map ⟨(· + 1), add_left_injective 1⟩ := by
      ext k
      cases k with
      | zero => simp
      | succ j =>
        simp only [T, Finset.mem_erase, Finset.mem_map, Finset.mem_filter, Finset.mem_range,
          Function.Embedding.coeFn_mk]
        refine ⟨fun hj ↦ ⟨j, ⟨?_, hj.2⟩, rfl⟩,
          fun ⟨a, ⟨_, ha⟩, haj⟩ ↦ ⟨Nat.succ_ne_zero j, Nat.succ.inj haj ▸ ha⟩⟩
        have := hS (j + 1) hj.2
        omega
    have hsum_erase : ∑ k ∈ S.erase 0, 2 ^ k = 2 * ∑ j ∈ T, 2 ^ j := by
      rw [herase, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, pow_succ']
      rw [← Finset.mul_sum]
    let q := ∑ j ∈ T, 2 ^ j
    let c := ∑ k ∈ S, 2 ^ k
    have hc_split : (0 ∈ S → c = 1 + 2 * q) ∧ (0 ∉ S → c = 2 * q) := by
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · change ∑ k ∈ S, 2 ^ k = 1 + 2 * q
        rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase 0 _), pow_zero,
          hsum_erase]
      · change ∑ k ∈ S, 2 ^ k = 2 * q
        rw [← Finset.erase_eq_of_notMem h0, hsum_erase]
    have hc_div : c / 2 = q := by
      by_cases h0 : 0 ∈ S
      · have := hc_split.1 h0; omega
      · have := hc_split.2 h0; omega
    have hc_mod : c % 2 = 1 ↔ 0 ∈ S := by
      by_cases h0 : 0 ∈ S
      · have := hc_split.1 h0; simp [h0]; omega
      · have := hc_split.2 h0; simp [h0]; omega
    change bitSupport c = S
    ext k
    cases k with
    | zero =>
      rw [mem_bitSupport, Nat.testBit_zero, decide_eq_true_iff, hc_mod]
    | succ j =>
      rw [mem_bitSupport, Nat.testBit_add_one, ← mem_bitSupport, hc_div, ihT]
      simp only [T, Finset.mem_filter, Finset.mem_range]
      refine ⟨fun h ↦ h.2, fun hj ↦ ⟨?_, hj⟩⟩
      have := hS (j + 1) hj
      omega

private theorem bitSupport_sum_two_pow (S : Finset ℕ) : bitSupport (∑ k ∈ S, 2 ^ k) = S :=
  bitSupport_sum_two_pow_aux (S.sup id + 1) S fun _ hk ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)

/-! ### Glaisher's Repeated-Halving and Repeated-Merging Reductions -/

/-- Repeatedly splits a single positive integer into equal halves until only odd parts remain
(mapping `0` to the empty multiset `0`). -/
def glaisherSplitPart : ℕ → Multiset ℕ
  | 0 => 0
  | n + 1 =>
    if Even (n + 1) then
      glaisherSplitPart ((n + 1) / 2) + glaisherSplitPart ((n + 1) / 2)
    else
      {n + 1}

/-- Unfolding equation for `glaisherSplitPart` on `n + 1`. -/
theorem glaisherSplitPart_succ (n : ℕ) :
    glaisherSplitPart (n + 1) =
      if Even (n + 1) then
        glaisherSplitPart ((n + 1) / 2) + glaisherSplitPart ((n + 1) / 2)
      else
        {n + 1} :=
  glaisherSplitPart.eq_2 n

/-- Splitting `0` produces the empty multiset. -/
@[simp]
theorem glaisherSplitPart_zero : glaisherSplitPart 0 = 0 :=
  glaisherSplitPart.eq_1

/-- An odd integer is already odd and splits into the singleton `{m}`. -/
theorem glaisherSplitPart_of_odd {m : ℕ} (hm : Odd m) : glaisherSplitPart m = {m} := by
  obtain ⟨k, rfl⟩ := hm
  have hne : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  change glaisherSplitPart (Nat.succ (2 * k)) = {2 * k + 1}
  rw [glaisherSplitPart_succ]
  split_ifs
  rfl

/-- Halving step for `glaisherSplitPart`: for `a > 0`, `2 * a` splits into two copies of the split
of `a`. -/
theorem glaisherSplitPart_two_mul {a : ℕ} (ha : 0 < a) :
    glaisherSplitPart (2 * a) = glaisherSplitPart a + glaisherSplitPart a := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * a = n + 1 := ⟨2 * a - 1, by omega⟩
  have hev : Even (n + 1) := ⟨a, by omega⟩
  have hdiv : (n + 1) / 2 = a := by omega
  rw [hn, glaisherSplitPart_succ]
  split_ifs
  rw [hdiv]

private theorem glaisherSplitPart_eq_replicate {a : ℕ} (ha : 0 < a) :
    glaisherSplitPart a = Multiset.replicate (2 ^ twoExp a) (oddCore a) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases Nat.even_or_odd a with ⟨b, hb⟩ | hodd
    · have hb_pos : 0 < b := by omega
      have hb_lt : b < a := by omega
      have ha2 : a = 2 * b := by omega
      rw [ha2, glaisherSplitPart_two_mul hb_pos, ih b hb_lt hb_pos, oddCore_two_mul hb_pos,
        twoExp_two_mul hb_pos, ← Multiset.replicate_add, pow_succ', two_mul]
    · rw [glaisherSplitPart_of_odd hodd, oddCore_of_odd hodd, twoExp_of_odd hodd, pow_zero,
        Multiset.replicate_one]

/-- Explicit evaluation of `glaisherSplitPart` on `2 ^ k * m` when `Odd m`. -/
theorem glaisherSplitPart_two_pow_mul_of_odd {m : ℕ} (hm : Odd m) (k : ℕ) :
    glaisherSplitPart (2 ^ k * m) = Multiset.replicate (2 ^ k) m := by
  have hpos : 0 < 2 ^ k * m := Nat.mul_pos (Nat.two_pow_pos k) (odd_pos hm)
  rw [glaisherSplitPart_eq_replicate hpos, oddCore_two_pow_mul_of_odd hm,
    twoExp_two_pow_mul_of_odd hm]

/-- `glaisherSplitPart` preserves the value of any integer `a` as the sum of its resulting odd
parts. -/
@[simp]
theorem sum_glaisherSplitPart (a : ℕ) : (glaisherSplitPart a).sum = a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [glaisherSplitPart_eq_replicate ha, Multiset.sum_replicate, smul_eq_mul,
      two_pow_twoExp_mul_oddCore ha]

/-- Every element produced by `glaisherSplitPart a` is odd. -/
theorem odd_of_mem_glaisherSplitPart {a x : ℕ} (hx : x ∈ glaisherSplitPart a) : Odd x := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp at hx
  · rw [glaisherSplitPart_eq_replicate ha] at hx
    rw [Multiset.eq_of_mem_replicate hx]
    exact oddCore_odd ha

/-- Repeatedly splits all even parts in a multiset `s` into halves until only odd parts remain. -/
def glaisherSplit (s : Multiset ℕ) : Multiset ℕ :=
  s.bind glaisherSplitPart

/-- Definitional unfolding of `glaisherSplit`. -/
theorem glaisherSplit_def (s : Multiset ℕ) : glaisherSplit s = s.bind glaisherSplitPart :=
  rfl

/-- Splitting the empty multiset yields the empty multiset. -/
@[simp]
theorem glaisherSplit_zero : glaisherSplit 0 = 0 :=
  Multiset.zero_bind _

/-- `glaisherSplit` on `a ::ₘ s` prepends `glaisherSplitPart a` to `glaisherSplit s`. -/
@[simp]
theorem glaisherSplit_cons (a : ℕ) (s : Multiset ℕ) :
    glaisherSplit (a ::ₘ s) = glaisherSplitPart a + glaisherSplit s :=
  Multiset.cons_bind a s glaisherSplitPart

/-- `glaisherSplit` on a singleton `{a}` equals `glaisherSplitPart a`. -/
@[simp]
theorem glaisherSplit_singleton (a : ℕ) : glaisherSplit {a} = glaisherSplitPart a :=
  Multiset.singleton_bind a glaisherSplitPart

/-- `glaisherSplit` distributes over multiset addition. -/
@[simp]
theorem glaisherSplit_add (s t : Multiset ℕ) :
    glaisherSplit (s + t) = glaisherSplit s + glaisherSplit t :=
  Multiset.add_bind s t glaisherSplitPart

/-- Single-step halving invariance on multisets: splitting `2 * a` (`a > 0`) into `{a, a}`
preserves `glaisherSplit`. -/
theorem glaisherSplit_step_two_mul {a : ℕ} (ha : 0 < a) (s : Multiset ℕ) :
    glaisherSplit ((2 * a) ::ₘ s) = glaisherSplit (a ::ₘ a ::ₘ s) := by
  rw [glaisherSplit_cons, glaisherSplit_cons, glaisherSplit_cons, glaisherSplitPart_two_mul ha,
    add_assoc]

/-- `glaisherSplit` preserves the sum of any multiset of natural numbers. -/
@[simp]
theorem sum_glaisherSplit (s : Multiset ℕ) : (glaisherSplit s).sum = s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => rw [glaisherSplit_cons, Multiset.sum_add, sum_glaisherSplitPart, ih,
      Multiset.sum_cons]

/-- Every part in `glaisherSplit s` is odd. -/
theorem odd_of_mem_glaisherSplit {s : Multiset ℕ} {x : ℕ} (hx : x ∈ glaisherSplit s) : Odd x := by
  rw [glaisherSplit_def, Multiset.mem_bind] at hx
  obtain ⟨a, _, hax⟩ := hx
  exact odd_of_mem_glaisherSplitPart hax

/-- Every part in `glaisherSplit s` is strictly positive. -/
theorem pos_of_mem_glaisherSplit {s : Multiset ℕ} {x : ℕ} (hx : x ∈ glaisherSplit s) : 0 < x :=
  odd_pos (odd_of_mem_glaisherSplit hx)

/-- If every element of `s` is already odd, `glaisherSplit s = s`. -/
theorem glaisherSplit_of_forall_odd {s : Multiset ℕ} (hs : ∀ a ∈ s, Odd a) :
    glaisherSplit s = s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [glaisherSplit_cons, glaisherSplitPart_of_odd (hs a (Multiset.mem_cons_self a s)),
      ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb), Multiset.singleton_add]

/-- `glaisherSplit` is idempotent on every multiset. -/
@[simp]
theorem glaisherSplit_glaisherSplit (s : Multiset ℕ) :
    glaisherSplit (glaisherSplit s) = glaisherSplit s :=
  glaisherSplit_of_forall_odd fun _ hx ↦ odd_of_mem_glaisherSplit hx

private theorem count_glaisherSplit {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a) (m : ℕ) :
    (glaisherSplit s).count m = ((s.filter fun a ↦ oddCore a = m).map (2 ^ twoExp ·)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, 0 < b := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    rw [glaisherSplit_cons, Multiset.count_add, glaisherSplitPart_eq_replicate ha,
      Multiset.count_replicate, ih hs', Multiset.filter_cons]
    split_ifs with hcore
    · simp [hcore.symm]
    · simp

/-- Glaisher's repeated-halving reduction on `Nat.Partition n`, splitting every even part into
equal halves until all parts are odd. -/
def glaisherToOdds {n : ℕ} (p : Nat.Partition n) : Nat.Partition n where
  parts := glaisherSplit p.parts
  parts_pos := by exact fun hx ↦ pos_of_mem_glaisherSplit hx
  parts_sum := by exact (sum_glaisherSplit p.parts).trans p.parts_sum

/-- Definitional characterization of `glaisherToOdds`. -/
theorem glaisherToOdds_def {n : ℕ} (p : Nat.Partition n) :
    (glaisherToOdds p).parts = glaisherSplit p.parts :=
  rfl

/-- Parts of `glaisherToOdds p`. -/
@[simp, grind =]
theorem glaisherToOdds_parts {n : ℕ} (p : Nat.Partition n) :
    (glaisherToOdds p).parts = glaisherSplit p.parts :=
  rfl

/-- `glaisherToOdds p` always belongs to `Nat.Partition.odds n`. -/
theorem glaisherToOdds_mem_odds {n : ℕ} (p : Nat.Partition n) :
    glaisherToOdds p ∈ Nat.Partition.odds n := by
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and, glaisherToOdds_parts]
  exact fun x hx ↦ Nat.not_even_iff_odd.mpr (odd_of_mem_glaisherSplit hx)

/-- `glaisherToOdds` fixes every partition that already consists of odd parts. -/
@[simp]
theorem glaisherToOdds_of_mem_odds {n : ℕ} {p : Nat.Partition n} (hp : p ∈ Nat.Partition.odds n) :
    glaisherToOdds p = p := by
  apply Nat.Partition.ext
  rw [glaisherToOdds_parts]
  refine glaisherSplit_of_forall_odd fun a ha ↦ Nat.not_even_iff_odd.mp ?_
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and] at hp
  exact hp a ha

/-- `glaisherToOdds` is idempotent. -/
@[simp]
theorem glaisherToOdds_glaisherToOdds {n : ℕ} (p : Nat.Partition n) :
    glaisherToOdds (glaisherToOdds p) = glaisherToOdds p :=
  glaisherToOdds_of_mem_odds (glaisherToOdds_mem_odds p)

/-- **Repeated-halving step invariance**: if `q` is obtained from `p` by splitting an even part
`2 * a` into two equal halves `{a, a}`, then `glaisherToOdds q = glaisherToOdds p`. -/
theorem glaisherToOdds_eq_of_split_even {n a : ℕ} {p q : Nat.Partition n}
    (hmem : 2 * a ∈ p.parts) (hq : q.parts = p.parts.erase (2 * a) + {a, a}) :
    glaisherToOdds q = glaisherToOdds p := by
  have h2a_pos : 0 < 2 * a := p.parts_pos hmem
  have ha_pos : 0 < a := by omega
  apply Nat.Partition.ext
  rw [glaisherToOdds_parts, glaisherToOdds_parts, hq]
  conv_rhs => rw [← Multiset.cons_erase hmem]
  rw [glaisherSplit_step_two_mul ha_pos, add_comm, Multiset.insert_eq_cons, Multiset.cons_add,
    Multiset.singleton_add]

/-- Merges repeated parts of a multiset `s` into a finite set of distinct parts by expanding the
multiplicity `c` of each odd part `m` in `glaisherSplit s` in binary and emitting `2 ^ k * m` for
each set bit `k` of `c`. -/
def glaisherMerge (s : Multiset ℕ) : Finset ℕ :=
  (glaisherSplit s).toFinset.biUnion fun m ↦
    ((Finset.range ((glaisherSplit s).count m)).filter
      fun k ↦ ((glaisherSplit s).count m).testBit k).image (2 ^ · * m)

/-- Definitional unfolding of `glaisherMerge`. -/
theorem glaisherMerge_def (s : Multiset ℕ) :
    glaisherMerge s =
      (glaisherSplit s).toFinset.biUnion fun m ↦
        ((Finset.range ((glaisherSplit s).count m)).filter
          fun k ↦ ((glaisherSplit s).count m).testBit k).image (2 ^ · * m) :=
  rfl

private theorem glaisherMerge_eq_biUnion_bitSupport (s : Multiset ℕ) :
    glaisherMerge s =
      (glaisherSplit s).toFinset.biUnion fun m ↦
        (bitSupport ((glaisherSplit s).count m)).image (2 ^ · * m) :=
  rfl

/-- Merging the empty multiset yields the empty finset. -/
@[simp]
theorem glaisherMerge_zero : glaisherMerge 0 = ∅ := by
  simp [glaisherMerge_def]

/-- `glaisherMerge` factors through `glaisherSplit`. -/
@[simp]
theorem glaisherMerge_glaisherSplit (s : Multiset ℕ) :
    glaisherMerge (glaisherSplit s) = glaisherMerge s := by
  simp [glaisherMerge_def]

/-- Single-step merging invariance on multisets: merging two equal positive parts `{a, a}` into
`2 * a` preserves `glaisherMerge`. -/
theorem glaisherMerge_step_two_mul {a : ℕ} (ha : 0 < a) (s : Multiset ℕ) :
    glaisherMerge (a ::ₘ a ::ₘ s) = glaisherMerge ((2 * a) ::ₘ s) := by
  simp only [glaisherMerge_def, glaisherSplit_step_two_mul ha]

private theorem pos_of_mem_glaisherMerge {s : Multiset ℕ} {x : ℕ} (hx : x ∈ glaisherMerge s) :
    0 < x := by
  rw [glaisherMerge_eq_biUnion_bitSupport, Finset.mem_biUnion] at hx
  obtain ⟨m, hm, hxm⟩ := hx
  rw [Multiset.mem_toFinset] at hm
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxm
  exact Nat.mul_pos (Nat.two_pow_pos k) (pos_of_mem_glaisherSplit hm)

private theorem pairwiseDisjoint_glaisherMerge_fibers (t : Multiset ℕ)
    (ht : ∀ m ∈ t, Odd m) :
    Set.PairwiseDisjoint (t.toFinset : Set ℕ)
      (fun m ↦ (bitSupport (t.count m)).image (2 ^ · * m)) := by
  intro m₁ hm₁ m₂ hm₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨k₂, _, heq⟩ := Finset.mem_image.mp hx₂
  have hodd₁ : Odd m₁ := ht m₁ (Multiset.mem_toFinset.mp hm₁)
  have hodd₂ : Odd m₂ := ht m₂ (Multiset.mem_toFinset.mp hm₂)
  have hcore := congrArg oddCore heq
  rw [oddCore_two_pow_mul_of_odd hodd₂, oddCore_two_pow_mul_of_odd hodd₁] at hcore
  exact hne hcore.symm

private theorem two_pow_mul_inj_of_odd {m : ℕ} (hm : Odd m) :
    Function.Injective (fun k : ℕ ↦ 2 ^ k * m) := by
  intro k₁ k₂ heq
  have hexp := congrArg twoExp heq
  rwa [twoExp_two_pow_mul_of_odd hm, twoExp_two_pow_mul_of_odd hm] at hexp

private theorem sum_val_glaisherMerge (s : Multiset ℕ) :
    (glaisherMerge s).val.sum = s.sum := by
  let t := glaisherSplit s
  have ht_odd : ∀ m ∈ t, Odd m := fun _ hm ↦ odd_of_mem_glaisherSplit hm
  rw [sum_val_eq_sum_finset, glaisherMerge_eq_biUnion_bitSupport]
  change (∑ a ∈ t.toFinset.biUnion (fun m ↦ (bitSupport (t.count m)).image (2 ^ · * m)), a) =
    s.sum
  rw [Finset.sum_biUnion (pairwiseDisjoint_glaisherMerge_fibers t ht_odd)]
  have hterm : ∀ m ∈ t.toFinset,
      (∑ a ∈ (bitSupport (t.count m)).image (2 ^ · * m), a) = t.count m * m := by
    intro m hm
    have hodd : Odd m := ht_odd m (Multiset.mem_toFinset.mp hm)
    rw [Finset.sum_image (two_pow_mul_inj_of_odd hodd).injOn, ← Finset.sum_mul,
      sum_two_pow_bitSupport]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [← smul_eq_mul]
  rw [← Finset.sum_multiset_count]
  exact sum_glaisherSplit s

private theorem glaisherSplit_val_glaisherMerge (s : Multiset ℕ) :
    glaisherSplit (glaisherMerge s).val = glaisherSplit s := by
  let t := glaisherSplit s
  have hpos_merge : ∀ a ∈ (glaisherMerge s).val, 0 < a := fun _ ha ↦ pos_of_mem_glaisherMerge ha
  ext x
  by_cases hx : Odd x
  · rw [count_glaisherSplit hpos_merge x]
    have hfilter : ((glaisherMerge s).val.filter fun a ↦ oddCore a = x) =
        ((bitSupport (t.count x)).image (2 ^ · * x)).val := by
      have hfinset : (glaisherMerge s).filter (fun a ↦ oddCore a = x) =
          (bitSupport (t.count x)).image (2 ^ · * x) := by
        ext a
        simp only [glaisherMerge_eq_biUnion_bitSupport, Finset.mem_filter, Finset.mem_biUnion,
          Multiset.mem_toFinset, Finset.mem_image]
        constructor
        · rintro ⟨⟨m, hm, k, hk, rfl⟩, hcore⟩
          have hm_odd : Odd m := odd_of_mem_glaisherSplit hm
          rw [oddCore_two_pow_mul_of_odd hm_odd] at hcore
          subst hcore
          exact ⟨k, hk, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          refine ⟨⟨x, ?_, k, hk, rfl⟩, oddCore_two_pow_mul_of_odd hx k⟩
          by_contra hx_not
          have hcnt0 : t.count x = 0 := Multiset.count_eq_zero_of_notMem hx_not
          rw [hcnt0, mem_bitSupport] at hk
          simp at hk
      exact congrArg Finset.val hfinset
    rw [hfilter]
    change (∑ a ∈ (bitSupport (t.count x)).image (2 ^ · * x), 2 ^ twoExp a) = t.count x
    rw [Finset.sum_image (two_pow_mul_inj_of_odd hx).injOn]
    simp_rw [twoExp_two_pow_mul_of_odd hx]
    exact sum_two_pow_bitSupport (t.count x)
  · have h1 : x ∉ glaisherSplit (glaisherMerge s).val := fun hmem ↦
      hx (odd_of_mem_glaisherSplit hmem)
    have h2 : x ∉ t := fun hmem ↦ hx (odd_of_mem_glaisherSplit hmem)
    rw [Multiset.count_eq_zero_of_notMem h1, Multiset.count_eq_zero_of_notMem h2]

private theorem val_glaisherMerge_of_nodup {s : Multiset ℕ} (hs : ∀ a ∈ s, 0 < a)
    (hnodup : s.Nodup) :
    (glaisherMerge s).val = s := by
  refine Multiset.Nodup.ext (glaisherMerge s).nodup hnodup |>.mpr fun a ↦ ?_
  change a ∈ glaisherMerge s ↔ a ∈ s
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine ⟨fun h ↦ absurd (pos_of_mem_glaisherMerge h) (lt_irrefl 0),
      fun h ↦ absurd (hs 0 h) (lt_irrefl 0)⟩
  · let m := oddCore a
    let k := twoExp a
    have hm : Odd m := oddCore_odd ha
    have ha_eq : 2 ^ k * m = a := two_pow_twoExp_mul_oddCore ha
    let F : Finset ℕ := s.toFinset.filter fun b ↦ oddCore b = m
    have hval_s : s.toFinset.val = s := by
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    have hinj_exp : Set.InjOn twoExp (F : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ hexp
      simp only [F, Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset] at hb₁ hb₂
      rw [← two_pow_twoExp_mul_oddCore (hs b₁ hb₁.1),
        ← two_pow_twoExp_mul_oddCore (hs b₂ hb₂.1), hexp, hb₁.2, hb₂.2]
    have hcnt_eq : (glaisherSplit s).count m = ∑ j ∈ F.image twoExp, 2 ^ j := by
      rw [count_glaisherSplit hs m, ← hval_s]
      change (∑ b ∈ F, 2 ^ twoExp b) = ∑ j ∈ F.image twoExp, 2 ^ j
      rw [Finset.sum_image hinj_exp]
    have hbits : bitSupport ((glaisherSplit s).count m) = F.image twoExp := by
      rw [hcnt_eq, bitSupport_sum_two_pow]
    rw [glaisherMerge_eq_biUnion_bitSupport, Finset.mem_biUnion]
    constructor
    · rintro ⟨m', hm', ham'⟩
      obtain ⟨k', hk', heq⟩ := Finset.mem_image.mp ham'
      have hm'_odd : Odd m' := odd_of_mem_glaisherSplit (Multiset.mem_toFinset.mp hm')
      have hm_eq : m' = m := by
        have hc := congrArg oddCore heq
        rwa [oddCore_two_pow_mul_of_odd hm'_odd] at hc
      subst hm_eq
      have hk_eq : k' = k := by
        have he := congrArg twoExp heq
        rwa [twoExp_two_pow_mul_of_odd hm] at he
      subst hk_eq
      rw [hbits, Finset.mem_image] at hk'
      obtain ⟨b, hbF, hkb⟩ := hk'
      simp only [F, Finset.mem_filter, Multiset.mem_toFinset] at hbF
      have hba : b = a := by
        rw [← two_pow_twoExp_mul_oddCore (hs b hbF.1), hkb, hbF.2, ha_eq]
      exact hba ▸ hbF.1
    · intro has
      have haF : a ∈ F := by
        simp only [F, Finset.mem_filter, Multiset.mem_toFinset]
        exact ⟨has, rfl⟩
      have hk_mem : k ∈ bitSupport ((glaisherSplit s).count m) := by
        rw [hbits]
        exact Finset.mem_image.mpr ⟨a, haF, rfl⟩
      have hm_mem : m ∈ (glaisherSplit s).toFinset := by
        rw [Multiset.mem_toFinset, ← Multiset.count_pos]
        by_contra! hc0
        have hc_zero : (glaisherSplit s).count m = 0 := Nat.eq_zero_of_le_zero hc0
        rw [hc_zero, mem_bitSupport] at hk_mem
        simp at hk_mem
      exact ⟨m, hm_mem, Finset.mem_image.mpr ⟨k, hk_mem, ha_eq⟩⟩

/-- Glaisher's repeated-merging reduction on `Nat.Partition n`, merging pairs of equal parts until
all parts are distinct. -/
def glaisherToDistincts {n : ℕ} (p : Nat.Partition n) : Nat.Partition n where
  parts := (glaisherMerge p.parts).val
  parts_pos := by exact fun hx ↦ pos_of_mem_glaisherMerge hx
  parts_sum := by exact (sum_val_glaisherMerge p.parts).trans p.parts_sum

/-- Definitional characterization of `glaisherToDistincts`. -/
theorem glaisherToDistincts_def {n : ℕ} (p : Nat.Partition n) :
    (glaisherToDistincts p).parts = (glaisherMerge p.parts).val :=
  rfl

/-- Parts of `glaisherToDistincts p`. -/
@[simp, grind =]
theorem glaisherToDistincts_parts {n : ℕ} (p : Nat.Partition n) :
    (glaisherToDistincts p).parts = (glaisherMerge p.parts).val :=
  rfl

/-- On an odd-part partition `p ∈ Nat.Partition.odds n`, `glaisherToDistincts p` expands the
multiplicity of each odd part `m ∈ p.parts.toFinset` directly in binary. -/
theorem glaisherToDistincts_parts_of_mem_odds {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.odds n) :
    (glaisherToDistincts p).parts =
      (p.parts.toFinset.biUnion fun m ↦
        ((Finset.range (p.parts.count m)).filter
          fun k ↦ (p.parts.count m).testBit k).image (2 ^ · * m)).val := by
  have hodd : ∀ a ∈ p.parts, Odd a := fun a ha ↦ by
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    exact Nat.not_even_iff_odd.mp (hp a ha)
  rw [glaisherToDistincts_parts, glaisherMerge_def, glaisherSplit_of_forall_odd hodd]

/-- Part-membership characterization of `glaisherToDistincts p` when `p ∈ Nat.Partition.odds n`. -/
theorem mem_parts_glaisherToDistincts_iff_of_mem_odds {n : ℕ} {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.odds n) {a : ℕ} :
    a ∈ (glaisherToDistincts p).parts ↔
      ∃ m ∈ p.parts, ∃ k : ℕ, (p.parts.count m).testBit k = true ∧ 2 ^ k * m = a := by
  have hodd : ∀ x ∈ p.parts, Odd x := fun x hx ↦ by
    simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    exact Nat.not_even_iff_odd.mp (hp x hx)
  rw [glaisherToDistincts_parts, Finset.mem_val, glaisherMerge_eq_biUnion_bitSupport,
    glaisherSplit_of_forall_odd hodd, Finset.mem_biUnion]
  simp only [Multiset.mem_toFinset, Finset.mem_image, mem_bitSupport]

/-- `glaisherToDistincts p` always belongs to `Nat.Partition.distincts n`. -/
theorem glaisherToDistincts_mem_distincts {n : ℕ} (p : Nat.Partition n) :
    glaisherToDistincts p ∈ Nat.Partition.distincts n := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
    glaisherToDistincts_parts]
  exact (glaisherMerge p.parts).nodup

/-- `glaisherToDistincts` fixes every partition that already has distinct parts. -/
@[simp]
theorem glaisherToDistincts_of_mem_distincts {n : ℕ} {q : Nat.Partition n}
    (hq : q ∈ Nat.Partition.distincts n) :
    glaisherToDistincts q = q := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact Nat.Partition.ext (val_glaisherMerge_of_nodup (fun _ ha ↦ q.parts_pos ha) hq)

/-- `glaisherToDistincts` is idempotent. -/
@[simp]
theorem glaisherToDistincts_glaisherToDistincts {n : ℕ} (p : Nat.Partition n) :
    glaisherToDistincts (glaisherToDistincts p) = glaisherToDistincts p :=
  glaisherToDistincts_of_mem_distincts (glaisherToDistincts_mem_distincts p)

/-- Applying `glaisherToOdds` after `glaisherToDistincts` equals `glaisherToOdds`. -/
@[simp]
theorem glaisherToOdds_glaisherToDistincts {n : ℕ} (p : Nat.Partition n) :
    glaisherToOdds (glaisherToDistincts p) = glaisherToOdds p :=
  Nat.Partition.ext (glaisherSplit_val_glaisherMerge p.parts)

/-- Applying `glaisherToDistincts` after `glaisherToOdds` equals `glaisherToDistincts`. -/
@[simp]
theorem glaisherToDistincts_glaisherToOdds {n : ℕ} (p : Nat.Partition n) :
    glaisherToDistincts (glaisherToOdds p) = glaisherToDistincts p :=
  Nat.Partition.ext (congrArg Finset.val (glaisherMerge_glaisherSplit p.parts))

/-- **Repeated-merging step invariance**: if `q` is obtained from `p` by merging two equal parts
`{a, a}` into a single part `2 * a`, then `glaisherToDistincts q = glaisherToDistincts p`. -/
theorem glaisherToDistincts_eq_of_merge_pair {n a : ℕ} {p q : Nat.Partition n}
    (ha₁ : a ∈ p.parts) (ha₂ : a ∈ p.parts.erase a)
    (hq : q.parts = (p.parts.erase a).erase a + {2 * a}) :
    glaisherToDistincts q = glaisherToDistincts p := by
  have ha_pos : 0 < a := p.parts_pos ha₁
  apply Nat.Partition.ext
  rw [glaisherToDistincts_parts, glaisherToDistincts_parts]
  apply congrArg Finset.val
  rw [hq, add_comm, Multiset.singleton_add]
  conv_rhs => rw [← Multiset.cons_erase ha₁, ← Multiset.cons_erase ha₂]
  exact (glaisherMerge_step_two_mul ha_pos _).symm

/-! ### Glaisher's Explicit Bijection, Fixed Points, and Examples -/

/-- **Glaisher's explicit bijection** between odd-part partitions `Nat.Partition.odds n` and
distinct-part partitions `Nat.Partition.distincts n`, given in the forward direction by binary
merging (`glaisherToDistincts`) and in the reverse direction by repeated halving
(`glaisherToOdds`). -/
def glaisherEquiv (n : ℕ) :
    {p // p ∈ Nat.Partition.odds n} ≃ {q // q ∈ Nat.Partition.distincts n} where
  toFun p := ⟨glaisherToDistincts p.1, glaisherToDistincts_mem_distincts p.1⟩
  invFun q := ⟨glaisherToOdds q.1, glaisherToOdds_mem_odds q.1⟩
  left_inv p := Subtype.ext <| by
    dsimp only
    rw [glaisherToOdds_glaisherToDistincts, glaisherToOdds_of_mem_odds p.2]
  right_inv q := Subtype.ext <| by
    dsimp only
    rw [glaisherToDistincts_glaisherToOdds, glaisherToDistincts_of_mem_distincts q.2]

/-- Definitional characterization of `glaisherEquiv` on underlying partitions. -/
theorem glaisherEquiv_def {n : ℕ} (p : {p // p ∈ Nat.Partition.odds n}) :
    (glaisherEquiv n p).1 = glaisherToDistincts p.1 :=
  rfl

/-- Underlying partition of `glaisherEquiv n p`. -/
@[simp, grind =]
theorem glaisherEquiv_apply_coe {n : ℕ} (p : {p // p ∈ Nat.Partition.odds n}) :
    (glaisherEquiv n p).1 = glaisherToDistincts p.1 :=
  rfl

/-- Underlying partition of `(glaisherEquiv n).symm q`. -/
@[simp, grind =]
theorem glaisherEquiv_symm_apply_coe {n : ℕ} (q : {q // q ∈ Nat.Partition.distincts n}) :
    ((glaisherEquiv n).symm q).1 = glaisherToOdds q.1 :=
  rfl

/-- Part-membership characterization of `glaisherEquiv n p`. -/
theorem mem_parts_glaisherEquiv_iff {n : ℕ} (p : {p // p ∈ Nat.Partition.odds n}) {a : ℕ} :
    a ∈ (glaisherEquiv n p).1.parts ↔
      ∃ m ∈ p.1.parts, ∃ k : ℕ, (p.1.parts.count m).testBit k = true ∧ 2 ^ k * m = a :=
  mem_parts_glaisherToDistincts_iff_of_mem_odds p.2

/-- Multiplicity of an odd integer `m` in `((glaisherEquiv n).symm q).1.parts` equals the sum of
`2 ^ k` over all exponents `k` such that `2 ^ k * m` is a part of `q`. -/
theorem count_parts_glaisherEquiv_symm_of_odd {n : ℕ}
    (q : {q // q ∈ Nat.Partition.distincts n}) {m : ℕ} (hm : Odd m) :
    ((glaisherEquiv n).symm q).1.parts.count m =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ 2 ^ k * m ∈ q.1.parts), 2 ^ k := by
  have hnodup : q.1.parts.Nodup := by
    simpa [Nat.Partition.distincts] using q.2
  have hval : q.1.parts.toFinset.val = q.1.parts := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  let K := (Finset.range (n + 1)).filter fun k ↦ 2 ^ k * m ∈ q.1.parts
  change ((glaisherEquiv n).symm q).1.parts.count m = ∑ k ∈ K, 2 ^ k
  rw [glaisherEquiv_symm_apply_coe, glaisherToOdds_parts,
    count_glaisherSplit (fun _ ha ↦ q.1.parts_pos ha) m, ← hval]
  let F := q.1.parts.toFinset.filter fun a ↦ oddCore a = m
  have hbij : F = K.image (2 ^ · * m) := by
    ext a
    simp only [F, K, Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨ha, hcore⟩
      have ha_pos : 0 < a := q.1.parts_pos ha
      have ha_eq : 2 ^ twoExp a * m = a := by
        rw [← hcore, two_pow_twoExp_mul_oddCore ha_pos]
      have hk_lt : twoExp a < n + 1 := by
        have h1 : twoExp a < 2 ^ twoExp a := (twoExp a).lt_two_pow_self
        have h2 : 2 ^ twoExp a ≤ 2 ^ twoExp a * m := Nat.le_mul_of_pos_right _ (odd_pos hm)
        have h3 : a ≤ n := Nat.Partition.le_of_mem_parts ha
        omega
      exact ⟨twoExp a, ⟨hk_lt, ha_eq.symm ▸ ha⟩, ha_eq⟩
    · rintro ⟨k, ⟨_, hk_mem⟩, rfl⟩
      exact ⟨hk_mem, oddCore_two_pow_mul_of_odd hm k⟩
  change (∑ a ∈ F, 2 ^ twoExp a) = ∑ k ∈ K, 2 ^ k
  rw [hbij, Finset.sum_image (two_pow_mul_inj_of_odd hm).injOn]
  simp_rw [twoExp_two_pow_mul_of_odd hm]

/-- `glaisherEquiv n p = q` if and only if `glaisherSplit q.1.parts = p.1.parts`. -/
theorem glaisherEquiv_eq_iff_glaisherSplit_eq {n : ℕ}
    (p : {p // p ∈ Nat.Partition.odds n}) (q : {q // q ∈ Nat.Partition.distincts n}) :
    glaisherEquiv n p = q ↔ glaisherSplit q.1.parts = p.1.parts := by
  rw [← (glaisherEquiv n).eq_symm_apply, Subtype.ext_iff, glaisherEquiv_symm_apply_coe,
    Nat.Partition.ext_iff, glaisherToOdds_parts, eq_comm]

/-- **Fixed points of Glaisher's bijection** (odd-part side): `(glaisherEquiv n p).1 = p.1` holds
if and only if `p.1 ∈ Nat.Partition.oddDistincts n`. -/
theorem glaisherEquiv_eq_self_iff {n : ℕ} (p : {p // p ∈ Nat.Partition.odds n}) :
    (glaisherEquiv n p).1 = p.1 ↔ p.1 ∈ Nat.Partition.oddDistincts n := by
  rw [glaisherEquiv_apply_coe, Nat.Partition.oddDistincts, Finset.mem_inter]
  refine ⟨fun h ↦ ⟨p.2, h ▸ glaisherToDistincts_mem_distincts p.1⟩, fun h ↦ ?_⟩
  exact glaisherToDistincts_of_mem_distincts h.2

/-- **Fixed points of Glaisher's bijection** (distinct-part side):
`((glaisherEquiv n).symm q).1 = q.1` holds if and only if `q.1 ∈ Nat.Partition.oddDistincts n`. -/
theorem glaisherEquiv_symm_eq_self_iff {n : ℕ} (q : {q // q ∈ Nat.Partition.distincts n}) :
    ((glaisherEquiv n).symm q).1 = q.1 ↔ q.1 ∈ Nat.Partition.oddDistincts n := by
  rw [glaisherEquiv_symm_apply_coe, Nat.Partition.oddDistincts, Finset.mem_inter]
  refine ⟨fun h ↦ ⟨h ▸ glaisherToOdds_mem_odds q.1, q.2⟩, fun h ↦ ?_⟩
  exact glaisherToOdds_of_mem_odds h.1

/-- **Combinatorial proof of Euler's odd-distinct partition identity** via Glaisher's explicit
bijection `glaisherEquiv n`. -/
theorem card_odds_eq_card_distincts_via_glaisher (n : ℕ) :
    (Nat.Partition.odds n).card = (Nat.Partition.distincts n).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (glaisherEquiv n), Fintype.card_coe]

/-- The all-ones partition `(1^n)` consists solely of odd parts for every `n : ℕ`. -/
theorem ones_mem_odds (n : ℕ) : TauCeti.Nat.Partition.ones n ∈ Nat.Partition.odds n := by
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ,
    true_and, TauCeti.Nat.Partition.ones_parts]
  intro a ha
  rw [Multiset.eq_of_mem_replicate ha]
  exact Nat.not_even_iff_odd.mpr ⟨0, rfl⟩

private theorem parts_ofSums_eq_of_forall_ne_zero {n : ℕ} {l : Multiset ℕ} (hl : l.sum = n)
    (hne : ∀ x ∈ l, x ≠ 0) :
    (Nat.Partition.ofSums n l hl).parts = l := by
  simp only [Nat.Partition.ofSums_parts]
  exact Multiset.filter_eq_self.mpr hne

/-- Concrete evaluation of Glaisher's bijection at `n = 9`: `(3, 1, 1, 1, 1, 1, 1)` maps to
`(4, 3, 2)`. -/
theorem glaisherEquiv_nine_example :
    glaisherEquiv 9
        ⟨Nat.Partition.ofSums 9 {3, 1, 1, 1, 1, 1, 1} (by decide),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩ =
      ⟨Nat.Partition.ofSums 9 {4, 3, 2} (by decide),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩ := by
  rw [glaisherEquiv_eq_iff_glaisherSplit_eq]
  rw [parts_ofSums_eq_of_forall_ne_zero _ (by decide),
    parts_ofSums_eq_of_forall_ne_zero _ (by decide)]
  have h4 : glaisherSplitPart 4 = {1, 1, 1, 1} :=
    glaisherSplitPart_two_pow_mul_of_odd (m := 1) (k := 2) ⟨0, rfl⟩
  have h3 : glaisherSplitPart 3 = {3} := glaisherSplitPart_of_odd ⟨1, rfl⟩
  have h2 : glaisherSplitPart 2 = {1, 1} :=
    glaisherSplitPart_two_pow_mul_of_odd (m := 1) (k := 1) ⟨0, rfl⟩
  change glaisherSplit (4 ::ₘ 3 ::ₘ {2}) = 3 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ {1}
  rw [glaisherSplit_cons, glaisherSplit_cons, glaisherSplit_singleton, h4, h3, h2]
  decide

/-- Concrete evaluation of Glaisher's bijection at `n = 9`: `(3, 3, 1, 1, 1)` maps to
`(6, 2, 1)`. -/
theorem glaisherEquiv_nine_three_three_ones :
    glaisherEquiv 9
        ⟨Nat.Partition.ofSums 9 {3, 3, 1, 1, 1} (by decide),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩ =
      ⟨Nat.Partition.ofSums 9 {6, 2, 1} (by decide),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩ := by
  rw [glaisherEquiv_eq_iff_glaisherSplit_eq]
  rw [parts_ofSums_eq_of_forall_ne_zero _ (by decide),
    parts_ofSums_eq_of_forall_ne_zero _ (by decide)]
  have h6 : glaisherSplitPart 6 = {3, 3} :=
    glaisherSplitPart_two_pow_mul_of_odd (m := 3) (k := 1) ⟨1, rfl⟩
  have h2 : glaisherSplitPart 2 = {1, 1} :=
    glaisherSplitPart_two_pow_mul_of_odd (m := 1) (k := 1) ⟨0, rfl⟩
  have h1 : glaisherSplitPart 1 = {1} := glaisherSplitPart_of_odd ⟨0, rfl⟩
  change glaisherSplit (6 ::ₘ 2 ::ₘ {1}) = 3 ::ₘ 3 ::ₘ 1 ::ₘ 1 ::ₘ {1}
  rw [glaisherSplit_cons, glaisherSplit_cons, glaisherSplit_singleton, h6, h2, h1]
  decide

/-- Concrete evaluation of Glaisher's bijection at `n = 9`: `(1^9)` maps to `(8, 1)`. -/
theorem glaisherEquiv_nine_ones :
    glaisherEquiv 9 ⟨TauCeti.Nat.Partition.ones 9, ones_mem_odds 9⟩ =
      ⟨Nat.Partition.ofSums 9 {8, 1} (by decide),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩ := by
  rw [glaisherEquiv_eq_iff_glaisherSplit_eq, TauCeti.Nat.Partition.ones_parts,
    parts_ofSums_eq_of_forall_ne_zero _ (by decide)]
  have h8 : glaisherSplitPart 8 = Multiset.replicate 8 1 :=
    glaisherSplitPart_two_pow_mul_of_odd (m := 1) (k := 3) ⟨0, rfl⟩
  have h1 : glaisherSplitPart 1 = Multiset.replicate 1 1 := glaisherSplitPart_of_odd ⟨0, rfl⟩
  change glaisherSplit (8 ::ₘ {1}) = Multiset.replicate 9 1
  rw [glaisherSplit_cons, glaisherSplit_singleton, h8, h1, ← Multiset.replicate_add]

/-! ### Sylvester's Diagonal-Hook Bijection and Examples -/

/-- The finite set of self-conjugate integer partitions of `n`. -/
def selfConjugates (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter Nat.Partition.IsSelfConjugate

/-- Definitional unfolding of `selfConjugates`. -/
theorem selfConjugates_def (n : ℕ) :
    selfConjugates n = Finset.univ.filter Nat.Partition.IsSelfConjugate :=
  rfl

/-- Membership characterization for `selfConjugates n`. -/
@[simp, grind =]
theorem mem_selfConjugates {n : ℕ} {p : Nat.Partition n} :
    p ∈ selfConjugates n ↔ p.IsSelfConjugate := by
  simp [selfConjugates_def]

/-- At `n = 0`, `selfConjugates 0` consists of the unique empty partition. -/
@[simp]
theorem selfConjugates_zero : selfConjugates 0 = {default} := by
  ext p
  rw [Subsingleton.elim p default]
  simp [Subsingleton.elim (default : Nat.Partition 0).conjugate default]

/-- At `n = 1`, `selfConjugates 1` consists of the unique partition `(1)`. -/
@[simp]
theorem selfConjugates_one : selfConjugates 1 = {default} := by
  ext p
  rw [Subsingleton.elim p default]
  simp [Subsingleton.elim (default : Nat.Partition 1).conjugate default]

private theorem odd_of_mem_toFinset_oddDistincts {n : ℕ} {q : Nat.Partition n}
    (hq : q ∈ Nat.Partition.oddDistincts n) :
    ∀ h ∈ q.parts.toFinset, Odd h := by
  intro h hh
  have hodd_q : ∀ x ∈ q.parts, ¬ Even x := by
    have hmem := (Finset.mem_inter.mp hq).1
    simpa [Nat.Partition.odds, Nat.Partition.restricted] using hmem
  exact Nat.not_even_iff_odd.mp (hodd_q h (Multiset.mem_toFinset.mp hh))

private theorem card_ofMainDiagHooks_oddDistincts {n : ℕ}
    (q : {q // q ∈ Nat.Partition.oddDistincts n}) :
    (YoungDiagram.ofMainDiagHooks q.1.parts.toFinset).card = n := by
  have hodd := odd_of_mem_toFinset_oddDistincts q.2
  have hnodup : q.1.parts.Nodup := by
    have hmem := (Finset.mem_inter.mp q.2).2
    simpa [Nat.Partition.distincts] using hmem
  rw [YoungDiagram.card_ofMainDiagHooks hodd, ← sum_val_eq_sum_finset, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr hnodup, q.1.parts_sum]

/-- **Sylvester's diagonal-hook bijection** between self-conjugate partitions `selfConjugates n`
and partitions of `n` into distinct odd parts `Nat.Partition.oddDistincts n`, mapping each
self-conjugate partition `p` to the partition whose parts are the main diagonal hook lengths of
`YoungDiagram.ofPartition p`. -/
def sylvesterEquiv (n : ℕ) :
    {p // p ∈ selfConjugates n} ≃ {q // q ∈ Nat.Partition.oddDistincts n} where
  toFun p :=
    ⟨{ parts := (YoungDiagram.ofPartition p.1).mainDiagHooks.val
       parts_pos := by exact fun hh ↦ YoungDiagram.pos_of_mem_mainDiagHooks hh
       parts_sum := by
         exact (sum_val_eq_sum_finset _).trans (Nat.Partition.sum_mainDiagHooks_eq p.1) },
     by
       have hμ : (YoungDiagram.ofPartition p.1).IsSelfConjugate :=
         Nat.Partition.isSelfConjugate_iff_ofPartition.mp (mem_selfConjugates.mp p.2)
       simp only [Nat.Partition.oddDistincts, Finset.mem_inter, Nat.Partition.odds,
         Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
         true_and]
       exact ⟨fun h hh ↦ Nat.not_even_iff_odd.mpr (hμ.odd_of_mem_mainDiagHooks hh),
         (YoungDiagram.ofPartition p.1).mainDiagHooks.nodup⟩⟩
  invFun q :=
    ⟨(YoungDiagram.ofMainDiagHooks q.1.parts.toFinset).toPartition
       (by exact card_ofMainDiagHooks_oddDistincts q),
     by
       rw [mem_selfConjugates, Nat.Partition.isSelfConjugate_iff_ofPartition,
         YoungDiagram.ofPartition_toPartition]
       exact YoungDiagram.isSelfConjugate_ofMainDiagHooks q.1.parts.toFinset⟩
  left_inv p := Subtype.ext <| YoungDiagram.ofPartition_injective <| by
    have hμ : (YoungDiagram.ofPartition p.1).IsSelfConjugate :=
      Nat.Partition.isSelfConjugate_iff_ofPartition.mp (mem_selfConjugates.mp p.2)
    dsimp only
    rw [YoungDiagram.ofPartition_toPartition, Finset.val_toFinset,
      YoungDiagram.ofMainDiagHooks_mainDiagHooks hμ]
  right_inv q := Subtype.ext <| Nat.Partition.ext <| by
    have hodd := odd_of_mem_toFinset_oddDistincts q.2
    have hnodup : q.1.parts.Nodup := by
      have hmem := (Finset.mem_inter.mp q.2).2
      simpa [Nat.Partition.distincts] using hmem
    dsimp only
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.mainDiagHooks_ofMainDiagHooks hodd,
      Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]

/-- Definitional formula for the parts of `sylvesterEquiv n p`. -/
theorem sylvesterEquiv_def {n : ℕ} (p : {p // p ∈ selfConjugates n}) :
    (sylvesterEquiv n p).1.parts = (YoungDiagram.ofPartition p.1).mainDiagHooks.val :=
  rfl

/-- Parts of `sylvesterEquiv n p` equal the multiset of main diagonal hook lengths of
`YoungDiagram.ofPartition p.1`. -/
@[simp, grind =]
theorem sylvesterEquiv_apply_parts {n : ℕ} (p : {p // p ∈ selfConjugates n}) :
    (sylvesterEquiv n p).1.parts = (YoungDiagram.ofPartition p.1).mainDiagHooks.val :=
  rfl

/-- `toFinset` of the parts of `sylvesterEquiv n p` equals the main diagonal hook set of
`YoungDiagram.ofPartition p.1`. -/
theorem toFinset_parts_sylvesterEquiv {n : ℕ} (p : {p // p ∈ selfConjugates n}) :
    (sylvesterEquiv n p).1.parts.toFinset = (YoungDiagram.ofPartition p.1).mainDiagHooks := by
  simp

/-- Young diagram of `((sylvesterEquiv n).symm q).1` equals
`YoungDiagram.ofMainDiagHooks q.1.parts.toFinset`. -/
@[simp, grind =]
theorem sylvesterEquiv_symm_apply_ofPartition {n : ℕ}
    (q : {q // q ∈ Nat.Partition.oddDistincts n}) :
    YoungDiagram.ofPartition ((sylvesterEquiv n).symm q).1 =
      YoungDiagram.ofMainDiagHooks q.1.parts.toFinset := by
  exact YoungDiagram.ofPartition_toPartition (card_ofMainDiagHooks_oddDistincts q)

/-- The number of parts of `sylvesterEquiv n p` equals the Durfee square side length of `p.1`. -/
theorem card_parts_sylvesterEquiv {n : ℕ} (p : {p // p ∈ selfConjugates n}) :
    (sylvesterEquiv n p).1.parts.card = (YoungDiagram.ofPartition p.1).durfee := by
  rw [sylvesterEquiv_apply_parts]
  exact (YoungDiagram.ofPartition p.1).card_mainDiagHooks

/-- **Sylvester's partition identity**: the number of self-conjugate partitions of `n` equals the
number of partitions of `n` into distinct odd parts. -/
theorem card_selfConjugates_eq_card_oddDistincts (n : ℕ) :
    (selfConjugates n).card = (Nat.Partition.oddDistincts n).card := by
  rw [← Fintype.card_coe, Fintype.card_congr (sylvesterEquiv n), Fintype.card_coe]

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

/-- The partition `(5, 3, 3, 1, 1)` of `13` is self-conjugate. -/
theorem isSelfConjugate_five_three_three_one_one :
    (Nat.Partition.ofSums 13 {5, 3, 3, 1, 1} (by decide)).IsSelfConjugate := by
  let p := Nat.Partition.ofSums 13 {5, 3, 3, 1, 1} (by decide)
  have hparts : p.parts = ([5, 3, 3, 1, 1] : List ℕ) := by
    rw [parts_ofSums_eq_of_forall_ne_zero _ (by decide)]
    rfl
  have hsort : p.parts.sort (· ≥ ·) = [5, 3, 3, 1, 1] := by
    rw [hparts]
    exact sort_coe_of_pairwise (by decide)
  rw [Nat.Partition.isSelfConjugate_iff_ofPartition, YoungDiagram.isSelfConjugate_iff,
    YoungDiagram.ext_iff, Finset.ext_iff]
  intro ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
  dsimp only [Prod.swap]
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, hsort]
  rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | j <;> simp

/-- Concrete evaluation of Sylvester's bijection at `n = 13`: the self-conjugate partition
`(5, 3, 3, 1, 1)` maps to the odd-distinct partition `(9, 3, 1)`. -/
theorem sylvesterEquiv_thirteen_example :
    (sylvesterEquiv 13
        ⟨Nat.Partition.ofSums 13 {5, 3, 3, 1, 1} (by decide),
          mem_selfConjugates.mpr isSelfConjugate_five_three_three_one_one⟩).1 =
      Nat.Partition.ofSums 13 {9, 3, 1} (by decide) := by
  let p := Nat.Partition.ofSums 13 {5, 3, 3, 1, 1} (by decide)
  let μ := YoungDiagram.ofPartition p
  have hparts : p.parts = ([5, 3, 3, 1, 1] : List ℕ) := by
    rw [parts_ofSums_eq_of_forall_ne_zero _ (by decide)]
    rfl
  have hsort : p.parts.sort (· ≥ ·) = [5, 3, 3, 1, 1] := by
    rw [hparts]
    exact sort_coe_of_pairwise (by decide)
  have hμ : μ.IsSelfConjugate :=
    Nat.Partition.isSelfConjugate_iff_ofPartition.mp isSelfConjugate_five_three_three_one_one
  have hrow0 : μ.rowLen 0 = 5 := by simp [μ, YoungDiagram.rowLen_ofPartition, hsort]
  have hrow1 : μ.rowLen 1 = 3 := by simp [μ, YoungDiagram.rowLen_ofPartition, hsort]
  have hrow2 : μ.rowLen 2 = 3 := by simp [μ, YoungDiagram.rowLen_ofPartition, hsort]
  have hrow3 : μ.rowLen 3 = 1 := by simp [μ, YoungDiagram.rowLen_ofPartition, hsort]
  have hd_ge : 3 ≤ μ.durfee := by
    have h2 : 2 < μ.durfee :=
      YoungDiagram.lt_durfee_iff.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    omega
  have hd_le : μ.durfee ≤ 3 := by
    by_contra! hgt
    have h3 : (3, 3) ∈ μ := YoungDiagram.lt_durfee_iff.mp hgt
    rw [YoungDiagram.mem_iff_lt_rowLen] at h3
    omega
  have hd : μ.durfee = 3 := le_antisymm hd_le hd_ge
  have hh0 : μ.hookLength (0, 0) = 9 := by
    have := hμ.mainDiagHook_add_two_mul_add_one (i := 0) (by omega)
    rw [YoungDiagram.mainDiagHook_apply] at this; omega
  have hh1 : μ.hookLength (1, 1) = 3 := by
    have := hμ.mainDiagHook_add_two_mul_add_one (i := 1) (by omega)
    rw [YoungDiagram.mainDiagHook_apply] at this; omega
  have hh2 : μ.hookLength (2, 2) = 1 := by
    have := hμ.mainDiagHook_add_two_mul_add_one (i := 2) (by omega)
    rw [YoungDiagram.mainDiagHook_apply] at this; omega
  have hhooks : μ.mainDiagHooks = {9, 3, 1} := by
    rw [YoungDiagram.mainDiagHooks_def, hd]
    change (({0, 1, 2} : Finset ℕ).image μ.mainDiagHook) = {9, 3, 1}
    simp [hh0, hh1, hh2]
  apply Nat.Partition.ext
  rw [sylvesterEquiv_apply_parts, parts_ofSums_eq_of_forall_ne_zero _ (by decide)]
  change μ.mainDiagHooks.val = {9, 3, 1}
  rw [hhooks]
  simp [Finset.insert_val, Multiset.ndinsert_of_notMem, Multiset.insert_eq_cons]

/-- The partition `(5, 5, 4, 4, 2)` of `20` is self-conjugate. -/
theorem isSelfConjugate_five_five_four_four_two :
    (Nat.Partition.ofSums 20 {5, 5, 4, 4, 2} (by decide)).IsSelfConjugate := by
  let p := Nat.Partition.ofSums 20 {5, 5, 4, 4, 2} (by decide)
  have hparts : p.parts = ([5, 5, 4, 4, 2] : List ℕ) := by
    rw [parts_ofSums_eq_of_forall_ne_zero _ (by decide)]
    rfl
  have hsort : p.parts.sort (· ≥ ·) = [5, 5, 4, 4, 2] := by
    rw [hparts]
    exact sort_coe_of_pairwise (by decide)
  rw [Nat.Partition.isSelfConjugate_iff_ofPartition, YoungDiagram.isSelfConjugate_iff,
    YoungDiagram.ext_iff, Finset.ext_iff]
  intro ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
  dsimp only [Prod.swap]
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, hsort]
  rcases i with _ | _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | _ | j <;> simp

/-- Concrete evaluation of Sylvester's bijection at `n = 20`: the self-conjugate partition
`(5, 5, 4, 4, 2)` maps to the odd-distinct partition `(9, 7, 3, 1)`. -/
theorem sylvesterEquiv_twenty_example :
    (sylvesterEquiv 20
        ⟨Nat.Partition.ofSums 20 {5, 5, 4, 4, 2} (by decide),
          mem_selfConjugates.mpr isSelfConjugate_five_five_four_four_two⟩).1 =
      Nat.Partition.ofSums 20 {9, 7, 3, 1} (by decide) := by
  let p := Nat.Partition.ofSums 20 {5, 5, 4, 4, 2} (by decide)
  let μ := YoungDiagram.ofPartition p
  have hparts : p.parts = ([5, 5, 4, 4, 2] : List ℕ) := by
    rw [parts_ofSums_eq_of_forall_ne_zero _ (by decide)]
    rfl
  have hsort : p.parts.sort (· ≥ ·) = [5, 5, 4, 4, 2] := by
    rw [hparts]
    exact sort_coe_of_pairwise (by decide)
  have hμ : μ.IsSelfConjugate :=
    Nat.Partition.isSelfConjugate_iff_ofPartition.mp isSelfConjugate_five_five_four_four_two
  have hrow0 : μ.rowLen 0 = 5 := by simp [μ, YoungDiagram.rowLen_ofPartition, hsort]
  have hrow1 : μ.rowLen 1 = 5 := by simp [μ, YoungDiagram.rowLen_ofPartition, hsort]
  have hrow2 : μ.rowLen 2 = 4 := by simp [μ, YoungDiagram.rowLen_ofPartition, hsort]
  have hrow3 : μ.rowLen 3 = 4 := by simp [μ, YoungDiagram.rowLen_ofPartition, hsort]
  have hrow4 : μ.rowLen 4 = 2 := by simp [μ, YoungDiagram.rowLen_ofPartition, hsort]
  have hd_ge : 4 ≤ μ.durfee := by
    have h3 : 3 < μ.durfee :=
      YoungDiagram.lt_durfee_iff.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    omega
  have hd_le : μ.durfee ≤ 4 := by
    by_contra! hgt
    have h4 : (4, 4) ∈ μ := YoungDiagram.lt_durfee_iff.mp hgt
    rw [YoungDiagram.mem_iff_lt_rowLen] at h4
    omega
  have hd : μ.durfee = 4 := le_antisymm hd_le hd_ge
  have hh0 : μ.hookLength (0, 0) = 9 := by
    have := hμ.mainDiagHook_add_two_mul_add_one (i := 0) (by omega)
    rw [YoungDiagram.mainDiagHook_apply] at this; omega
  have hh1 : μ.hookLength (1, 1) = 7 := by
    have := hμ.mainDiagHook_add_two_mul_add_one (i := 1) (by omega)
    rw [YoungDiagram.mainDiagHook_apply] at this; omega
  have hh2 : μ.hookLength (2, 2) = 3 := by
    have := hμ.mainDiagHook_add_two_mul_add_one (i := 2) (by omega)
    rw [YoungDiagram.mainDiagHook_apply] at this; omega
  have hh3 : μ.hookLength (3, 3) = 1 := by
    have := hμ.mainDiagHook_add_two_mul_add_one (i := 3) (by omega)
    rw [YoungDiagram.mainDiagHook_apply] at this; omega
  have hhooks : μ.mainDiagHooks = {9, 7, 3, 1} := by
    rw [YoungDiagram.mainDiagHooks_def, hd]
    change (({0, 1, 2, 3} : Finset ℕ).image μ.mainDiagHook) = {9, 7, 3, 1}
    simp [hh0, hh1, hh2, hh3]
  apply Nat.Partition.ext
  rw [sylvesterEquiv_apply_parts, parts_ofSums_eq_of_forall_ne_zero _ (by decide)]
  change μ.mainDiagHooks.val = {9, 7, 3, 1}
  rw [hhooks]
  simp [Finset.insert_val, Multiset.ndinsert_of_notMem, Multiset.insert_eq_cons]

end Papers.arxiv_2411_03077
