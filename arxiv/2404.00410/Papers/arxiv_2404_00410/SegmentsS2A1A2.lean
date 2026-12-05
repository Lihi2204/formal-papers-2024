module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Kravchuk, "Constructing segments of
   quadratic length in $Spec(T_n)$ through segments of linear length", arXiv:2404.00410,
   https://arxiv.org/abs/2404.00410v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00410.Partitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Segment $S_2$ and Discrete Sets $A_1, A_2$ in the Spectrum of $T_n$

This module formalizes the membership predicates, explicit partition constructions, eigenvalue
verifications, and first-part/conjugate-first-part bounds for the middle linear segment $S_2$ and
the two discrete sets $A_1, A_2$ used to cover $[0, n]$ in the transposition graph
$T_n = \mathrm{Cay}(\mathfrak{S}_n, \{(i\; j) : i \ne j\})$:

1. **Membership predicates in $\mathbb{Z}$**:
   - `inS2 n m`: $m \in [\frac{n+7}{2}, n - 7]$ for odd $n$, and $m \in [\frac{n+4}{2}, n - 6]$
     for even $n$.
   - `inA1 n m`: $m \in \{\frac{n+1}{2}, \frac{n+3}{2}, \frac{n+5}{2}\}$ for odd $n$, and
     $m \in \{\frac{n-2}{2}, \frac{n}{2}, \frac{n+2}{2}\}$ for even $n$.
   - `inA2 n m`: $m \in \{n - 6, n - 5, \dots, n\}$.
2. **Segment $S_2$ ($n \ge 20$)**: four parity families `(Odd n / Even n) × (Odd m / Even m)` of
   $(p_l, 2 \times t_2, 1 \times t_1)$ partitions realizing every $m \in S_2$ with
   $\lambda_1(p) \le \frac{n+2}{2}$ and $\lambda_1(p') \le \frac{n+2}{2}$
   (`lemma_2_s2_with_bounds`, `lemma_2_s2`, `corollary_3_s2`).
3. **Discrete set $A_1$ ($n \ge 31$)**: six explicit $(p_l, 1 \times t_1)$ partitions realizing
   every $m \in A_1$ with $\lambda_1(p) \le \frac{n+2}{2}$ and $\lambda_1(p') \le \frac{n+2}{2}$
   (`lemma_3_a1_with_bounds`, `lemma_3_a1`, `corollary_4_a1`).
4. **Discrete set $A_2$ ($n \ge 19$)**: fourteen explicit $(p_l, 1 \times t_1)$ partitions
   realizing every $m \in A_2$ with $\lambda_1(p) \le \frac{n+3}{2}$ and
   $\lambda_1(p') \le \frac{n+3}{2}$
   (`lemma_4_a2_with_bounds`, `lemma_4_a2`, `corollary_5_a2`).

## Main declarations

- `Papers.arxiv_2404_00410.inS2`, `Papers.arxiv_2404_00410.inS2_def`,
  `Papers.arxiv_2404_00410.inS2_iff`: membership in $S_2$.
- `Papers.arxiv_2404_00410.inA1`, `Papers.arxiv_2404_00410.inA1_def`,
  `Papers.arxiv_2404_00410.inA1_iff`: membership in $A_1$.
- `Papers.arxiv_2404_00410.inA2`, `Papers.arxiv_2404_00410.inA2_def`,
  `Papers.arxiv_2404_00410.inA2_iff`: membership in $A_2$.
- `Papers.arxiv_2404_00410.lemma_2_s2_with_bounds`, `Papers.arxiv_2404_00410.lemma_2_s2`,
  `Papers.arxiv_2404_00410.corollary_3_s2`: $S_2 \subseteq \mathrm{Spec}(T_n)$ and first-part
  bounds $\le \frac{n+2}{2}$ for $n \ge 20$.
- `Papers.arxiv_2404_00410.lemma_3_a1_with_bounds`, `Papers.arxiv_2404_00410.lemma_3_a1`,
  `Papers.arxiv_2404_00410.corollary_4_a1`: $A_1 \subseteq \mathrm{Spec}(T_n)$ and first-part
  bounds $\le \frac{n+2}{2}$ for $n \ge 31$.
- `Papers.arxiv_2404_00410.lemma_4_a2_with_bounds`, `Papers.arxiv_2404_00410.lemma_4_a2`,
  `Papers.arxiv_2404_00410.corollary_5_a2`: $A_2 \subseteq \mathrm{Spec}(T_n)$ and first-part
  bounds $\le \frac{n+3}{2}$ for $n \ge 19$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.00410v1`):
- Table `\ref{split-0n}` (Section 2): `inS2`, `inA1`, `inA2`.
- Lemma  and Corollary  (Sections 2 & 4):
  `lemma_2_s2_with_bounds`, `lemma_2_s2`, `corollary_3_s2`.
- Lemma , Corollary , and Table `\ref{proof-a1}`
  (Sections 2 & 4): `lemma_3_a1_with_bounds`, `lemma_3_a1`, `corollary_4_a1`.
- Lemma , Corollary , and Table `\ref{proof-a2}`
  (Sections 2 & 4): `lemma_4_a2_with_bounds`, `lemma_4_a2`, `corollary_5_a2`.

## Formalization Notes

None (all formalized statements hold as stated; note quietly that in the compiled proof of
 in `main.tex`, the display writes
`\lambda(p_l) + f(t_1, t_2, l)` as a minor sign typo for `\lambda(p_l) - f(t_1, t_2, l)` matching
, and  writes `\ref{s_1_lemma}` in the statement text for
`\ref{lemma-s2}`).
-/

@[expose] public section

namespace Papers.arxiv_2404_00410

/-! ### Membership predicates for $S_2$, $A_1$, and $A_2$ -/

/-- Membership of an integer `m` in the segment $S_2$ for parameter `n`:
$[\frac{n+7}{2}, n - 7]$ when `n` is odd, and $[\frac{n+4}{2}, n - 6]$ when `n` is even. -/
def inS2 (n : ℕ) (m : ℤ) : Prop :=
  if Odd n then (((n : ℤ) + 7) / 2 ≤ m ∧ m ≤ (n : ℤ) - 7)
  else (((n : ℤ) + 4) / 2 ≤ m ∧ m ≤ (n : ℤ) - 6)

/-- Definitional formula for `inS2`. -/
theorem inS2_def (n : ℕ) (m : ℤ) :
    inS2 n m =
      if Odd n then (((n : ℤ) + 7) / 2 ≤ m ∧ m ≤ (n : ℤ) - 7)
      else (((n : ℤ) + 4) / 2 ≤ m ∧ m ≤ (n : ℤ) - 6) := rfl

/-- Characterization of `inS2 n m`. -/
@[simp, grind =]
theorem inS2_iff (n : ℕ) (m : ℤ) :
    inS2 n m ↔
      if Odd n then (((n : ℤ) + 7) / 2 ≤ m ∧ m ≤ (n : ℤ) - 7)
      else (((n : ℤ) + 4) / 2 ≤ m ∧ m ≤ (n : ℤ) - 6) := Iff.rfl

/-- Membership of an integer `m` in the discrete set $A_1$ for parameter `n`:
$\{\frac{n+1}{2}, \frac{n+3}{2}, \frac{n+5}{2}\}$ when `n` is odd, and
$\{\frac{n-2}{2}, \frac{n}{2}, \frac{n+2}{2}\}$ when `n` is even. -/
def inA1 (n : ℕ) (m : ℤ) : Prop :=
  if Odd n then
    (m = ((n : ℤ) + 1) / 2 ∨ m = ((n : ℤ) + 3) / 2 ∨ m = ((n : ℤ) + 5) / 2)
  else
    (m = ((n : ℤ) - 2) / 2 ∨ m = (n : ℤ) / 2 ∨ m = ((n : ℤ) + 2) / 2)

/-- Definitional formula for `inA1`. -/
theorem inA1_def (n : ℕ) (m : ℤ) :
    inA1 n m =
      if Odd n then
        (m = ((n : ℤ) + 1) / 2 ∨ m = ((n : ℤ) + 3) / 2 ∨ m = ((n : ℤ) + 5) / 2)
      else
        (m = ((n : ℤ) - 2) / 2 ∨ m = (n : ℤ) / 2 ∨ m = ((n : ℤ) + 2) / 2) := rfl

/-- Characterization of `inA1 n m`. -/
@[simp, grind =]
theorem inA1_iff (n : ℕ) (m : ℤ) :
    inA1 n m ↔
      if Odd n then
        (m = ((n : ℤ) + 1) / 2 ∨ m = ((n : ℤ) + 3) / 2 ∨ m = ((n : ℤ) + 5) / 2)
      else
        (m = ((n : ℤ) - 2) / 2 ∨ m = (n : ℤ) / 2 ∨ m = ((n : ℤ) + 2) / 2) := Iff.rfl

/-- Membership of an integer `m` in the discrete set $A_2 = \{n - 6, \dots, n\}$. -/
def inA2 (n : ℕ) (m : ℤ) : Prop :=
  (n : ℤ) - 6 ≤ m ∧ m ≤ (n : ℤ)

/-- Definitional formula for `inA2`. -/
theorem inA2_def (n : ℕ) (m : ℤ) :
    inA2 n m = ((n : ℤ) - 6 ≤ m ∧ m ≤ (n : ℤ)) := rfl

/-- Characterization of `inA2 n m`. -/
@[simp, grind =]
theorem inA2_iff (n : ℕ) (m : ℤ) :
    inA2 n m ↔ ((n : ℤ) - 6 ≤ m ∧ m ≤ (n : ℤ)) := Iff.rfl

/-! ### Private partition-family helpers -/

private lemma mem_spectrum_of_exists_totalContent {n : ℕ} {m : ℤ} {B : ℕ}
    (h : ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset := by
  obtain ⟨pi, rfl, _, _⟩ := h
  exact SimpleGraph.totalContent_mem_spectrumMultiset_transpositionGraph n pi

private lemma listEigen_two (a b : ℕ) :
    listEigen [a, b] =
      ((a : ℚ) * ((a : ℚ) - 1) + (b : ℚ) * ((b : ℚ) - 3)) / 2 := by
  rw [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_cons, doubleEigenFrom_nil]
  push_cast
  ring

private lemma listEigen_three (a b c : ℕ) :
    listEigen [a, b, c] =
      ((a : ℚ) * ((a : ℚ) - 1) + (b : ℚ) * ((b : ℚ) - 3) +
        (c : ℚ) * ((c : ℚ) - 5)) / 2 := by
  rw [listEigen_def, doubleEigenFrom_cons, doubleEigenFrom_cons, doubleEigenFrom_cons,
    doubleEigenFrom_nil]
  push_cast
  ring

private lemma listEigen_cons_eq (a : ℕ) (t : List ℕ) :
    listEigen (a :: t) =
      ((a : ℚ) * ((a : ℚ) - 1) + (doubleEigenFrom 1 t : ℚ)) / 2 := by
  rw [listEigen_def, doubleEigenFrom_cons]
  push_cast
  ring

private lemma cast_sub_nat {a b : ℕ} (h : b ≤ a) :
    ((a - b : ℕ) : ℚ) = (a : ℚ) - (b : ℚ) := by
  rw [Nat.cast_sub h]

private lemma exists_blocks_two {n : ℕ} (a b t₂ t₁ : ℕ) (m : ℤ) (B : ℕ)
    (a_q b_q t₂_q t₁_q : ℚ)
    (ha_q : (a : ℚ) = a_q) (hb_q : (b : ℚ) = b_q)
    (ht₂_q : (t₂ : ℚ) = t₂_q) (ht₁_q : (t₁ : ℚ) = t₁_q)
    (hab : b ≤ a) (hb : 2 ≤ b) (hsum : a + b + 2 * t₂ + t₁ = n)
    (heig : (a_q * (a_q - 1) + b_q * (b_q - 3)) / 2 - (t₂_q - 1) ^ 2 -
      (1 / 2 : ℚ) * (t₁_q - 1 / 2) ^ 2 - t₁_q * t₂_q - 2 * (2 * t₂_q + t₁_q) + 9 / 8 =
      (m : ℚ))
    (hhead : a ≤ B) (hlen : 2 + t₂ + t₁ ≤ B) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B := by
  refine exists_partition_of_blocks [a, b] t₂ t₁ (List.cons_ne_nil a [b]) ?_ ?_
    (by simpa [List.sum_cons, Nat.add_assoc] using hsum) m ?_ B hhead
    (by simpa [List.length_cons] using hlen)
  · rw [List.sortedGE_cons, List.sortedGE_cons]
    simp [hab, List.sortedGE_nil]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨le_trans hb hab, hb⟩
  · rw [listEigen_two, ha_q, hb_q, ht₂_q, ht₁_q]
    simp only [List.length_cons, List.length_nil]
    push_cast
    exact heig

private lemma exists_blocks_three {n : ℕ} (a b c t₂ t₁ : ℕ) (m : ℤ) (B : ℕ)
    (a_q b_q t₂_q t₁_q : ℚ)
    (ha_q : (a : ℚ) = a_q) (hb_q : (b : ℚ) = b_q)
    (ht₂_q : (t₂ : ℚ) = t₂_q) (ht₁_q : (t₁ : ℚ) = t₁_q)
    (hab : b ≤ a) (hbc : c ≤ b) (hc : 2 ≤ c) (hsum : a + b + c + 2 * t₂ + t₁ = n)
    (heig : (a_q * (a_q - 1) + b_q * (b_q - 3) + (c : ℚ) * ((c : ℚ) - 5)) / 2 -
      (t₂_q - 1) ^ 2 - (1 / 2 : ℚ) * (t₁_q - 1 / 2) ^ 2 - t₁_q * t₂_q -
      3 * (2 * t₂_q + t₁_q) + 9 / 8 = (m : ℚ))
    (hhead : a ≤ B) (hlen : 3 + t₂ + t₁ ≤ B) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B := by
  refine exists_partition_of_blocks [a, b, c] t₂ t₁ (List.cons_ne_nil a [b, c]) ?_ ?_
    (by simpa [List.sum_cons, Nat.add_assoc] using hsum) m ?_ B hhead
    (by simpa [List.length_cons] using hlen)
  · rw [List.sortedGE_cons, List.sortedGE_cons, List.sortedGE_cons]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.sortedGE_nil, and_true, forall_false, forall_const]
    exact ⟨⟨hab, le_trans hbc hab⟩, hbc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨le_trans hc (le_trans hbc hab), le_trans hc hbc, hc⟩
  · rw [listEigen_three, ha_q, hb_q, ht₂_q, ht₁_q]
    simp only [List.length_cons, List.length_nil]
    push_cast
    exact heig

private lemma exists_append_one_case {n : ℕ} (a : ℕ) (t : List ℕ) (t₁ : ℕ) (m : ℤ) (B : ℕ)
    (a_q t₁_q : ℚ) (ha_q : (a : ℚ) = a_q) (ht_q : (t₁ : ℚ) = t₁_q)
    (ha_pos : 0 < a) (ha_ge : ∀ b ∈ t, b ≤ a) (hsum : a + t.sum + t₁ = n)
    (d : ℤ) (len : ℕ)
    (heig : (a_q * (a_q - 1) + (d : ℚ)) / 2 -
      t₁_q * ((t₁_q - 1) / 2 + ((len + 1 : ℕ) : ℚ)) = (m : ℚ))
    (hhead : a ≤ B) (hlen : len + 1 + t₁ ≤ B)
    (hd : doubleEigenFrom 1 t = d := by rfl)
    (hlen_t : t.length = len := by rfl)
    (ht_sort : t.SortedGE := by decide) (ht_pos : ∀ x ∈ t, 0 < x := by decide) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ B ∧ firstPart pi.conjugate ≤ B := by
  refine exists_partition_of_append_one (a :: t) t₁ (List.cons_ne_nil a t)
    (List.sortedGE_cons.mpr ⟨ha_ge, ht_sort⟩) ?_ ?_ m ?_ B hhead ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha_pos
    · exact ht_pos x hx
  · simpa [List.sum_cons] using hsum
  · rw [listEigen_cons_eq, ha_q, ht_q, hd, List.length_cons, hlen_t]
    exact heig
  · rw [List.length_cons, hlen_t]
    exact hlen

/-! ### Segment $S_2$ ($n \ge 20$) -/

/-- For every `n ≥ 20` and every integer `m ∈ S₂`, there exists a partition `pi` of `n` with total
content `m` such that both `firstPart pi` and `firstPart pi.conjugate` are at most
`(n + 2) / 2`. -/
theorem lemma_2_s2_with_bounds {n : ℕ} (hn : 20 ≤ n) {m : ℤ} (hm : inS2 n m) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ (n + 2) / 2 ∧ firstPart pi.conjugate ≤ (n + 2) / 2 := by
  rw [inS2_iff] at hm
  split_ifs at hm with hn_odd
  · obtain ⟨k, rfl⟩ := hn_odd
    have hk : 10 ≤ k := by omega
    obtain ⟨l, hlm⟩ : ∃ l : ℕ, (l : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hl : k + 4 ≤ l ∧ l ≤ 2 * k - 6 := by omega
    rcases Nat.even_or_odd l with hl_even | hl_odd
    · obtain ⟨j, hj_eq⟩ := hl_even
      obtain rfl : l = 2 * j := by omega
      have hmq : (m : ℚ) = 2 * (j : ℚ) := by exact_mod_cast hlm.symm
      refine exists_blocks_three j (k + 2 - j) 5 (k - (j + 1)) (2 * j - (k + 4)) m
        ((2 * k + 1 + 2) / 2) (j : ℚ) ((k : ℚ) + 2 - (j : ℚ)) ((k : ℚ) - ((j : ℚ) + 1))
        (2 * (j : ℚ) - ((k : ℚ) + 4)) rfl ?_ ?_ ?_
        (by omega) (by omega) (by omega) (by omega) ?_ (by omega) (by omega)
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [hmq]; push_cast; ring
    · obtain ⟨j, rfl⟩ := hl_odd
      have hmq : (m : ℚ) = 2 * (j : ℚ) + 1 := by exact_mod_cast hlm.symm
      refine exists_blocks_three (j + 2) (k + 1 - j) 3 (k - (j + 2)) (2 * j - (k + 1)) m
        ((2 * k + 1 + 2) / 2) ((j : ℚ) + 2) ((k : ℚ) + 1 - (j : ℚ))
        ((k : ℚ) - ((j : ℚ) + 2)) (2 * (j : ℚ) - ((k : ℚ) + 1))
        (by push_cast; ring) ?_ ?_ ?_
        (by omega) (by omega) (by omega) (by omega) ?_ (by omega) (by omega)
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [hmq]; push_cast; ring
  · obtain ⟨k, hk_eq⟩ := Nat.not_odd_iff_even.mp hn_odd
    obtain rfl : n = 2 * k := by omega
    have hk : 10 ≤ k := by omega
    obtain ⟨l, hlm⟩ : ∃ l : ℕ, (l : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg (by omega)⟩
    have hl : k + 2 ≤ l ∧ l ≤ 2 * k - 6 := by omega
    rcases Nat.even_or_odd l with hl_even | hl_odd
    · obtain ⟨j, hj_eq⟩ := hl_even
      obtain rfl : l = 2 * j := by omega
      have hmq : (m : ℚ) = 2 * (j : ℚ) := by exact_mod_cast hlm.symm
      refine exists_blocks_three (j + 1) (k + 1 - j) 4 (k - (j + 2)) (2 * j - (k + 2)) m
        ((2 * k + 2) / 2) ((j : ℚ) + 1) ((k : ℚ) + 1 - (j : ℚ))
        ((k : ℚ) - ((j : ℚ) + 2)) (2 * (j : ℚ) - ((k : ℚ) + 2))
        (by push_cast; ring) ?_ ?_ ?_
        (by omega) (by omega) (by omega) (by omega) ?_ (by omega) (by omega)
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [hmq]; ring
    · obtain ⟨j, rfl⟩ := hl_odd
      have hmq : (m : ℚ) = 2 * (j : ℚ) + 1 := by exact_mod_cast hlm.symm
      refine exists_blocks_two (j + 2) (k + 1 - j) (k - (j + 1)) (2 * j - (k + 1)) m
        ((2 * k + 2) / 2) ((j : ℚ) + 2) ((k : ℚ) + 1 - (j : ℚ))
        ((k : ℚ) - ((j : ℚ) + 1)) (2 * (j : ℚ) - ((k : ℚ) + 1))
        (by push_cast; ring) ?_ ?_ ?_
        (by omega) (by omega) (by omega) ?_ (by omega) (by omega)
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [cast_sub_nat (by omega)]; push_cast; ring
      · rw [hmq]; ring

/-- For any `n ≥ 20`, every integer `m ∈ S₂` lies in the spectrum of `transpositionGraph n`. -/
theorem lemma_2_s2 {n : ℕ} (hn : 20 ≤ n) {m : ℤ} (hm : inS2 n m) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset :=
  mem_spectrum_of_exists_totalContent (lemma_2_s2_with_bounds hn hm)

/-- For any `n ≥ 20` and `m ∈ S₂`, the partition realizing `m` and its conjugate both have first
part at most `(n + 2) / 2`. -/
theorem corollary_3_s2 {n : ℕ} (hn : 20 ≤ n) {m : ℤ} (hm : inS2 n m) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ (n + 2) / 2 ∧ firstPart pi.conjugate ≤ (n + 2) / 2 :=
  lemma_2_s2_with_bounds hn hm

/-! ### Discrete set $A_1$ ($n \ge 31$) -/

private lemma lemma_3_a1_odd {k : ℕ} (hk : 15 ≤ k) {m : ℤ}
    (hm : m = (((2 * k + 1 : ℕ) : ℤ) + 1) / 2 ∨
      m = (((2 * k + 1 : ℕ) : ℤ) + 3) / 2 ∨
      m = (((2 * k + 1 : ℕ) : ℤ) + 5) / 2) :
    ∃ pi : Nat.Partition (2 * k + 1),
      pi.totalContent = m ∧
        firstPart pi ≤ (2 * k + 1 + 2) / 2 ∧
        firstPart pi.conjugate ≤ (2 * k + 1 + 2) / 2 := by
  rcases hm with hm1 | hm2 | hm3
  · have hmq : (m : ℚ) = (k : ℚ) + 1 := by exact_mod_cast (by omega : m = (k : ℤ) + 1)
    refine exists_append_one_case (k - 5) [7, 4, 3, 3] (k - 11) m ((2 * k + 1 + 2) / 2)
      ((k : ℚ) - 5) ((k : ℚ) - 11) (cast_sub_nat (by omega)) (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-6) 4 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = (k : ℚ) + 2 := by exact_mod_cast (by omega : m = (k : ℤ) + 2)
    refine exists_append_one_case k [4] (k - 3) m ((2 * k + 1 + 2) / 2)
      (k : ℚ) ((k : ℚ) - 3) rfl (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) 4 1 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = (k : ℚ) + 3 := by exact_mod_cast (by omega : m = (k : ℤ) + 3)
    refine exists_append_one_case (k - 1) [5, 2] (k - 5) m ((2 * k + 1 + 2) / 2)
      ((k : ℚ) - 1) ((k : ℚ) - 5) (cast_sub_nat (by omega)) (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) 4 2 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring

private lemma lemma_3_a1_even {k : ℕ} (hk : 16 ≤ k) {m : ℤ}
    (hm : m = (((2 * k : ℕ) : ℤ) - 2) / 2 ∨
      m = ((2 * k : ℕ) : ℤ) / 2 ∨
      m = (((2 * k : ℕ) : ℤ) + 2) / 2) :
    ∃ pi : Nat.Partition (2 * k),
      pi.totalContent = m ∧
        firstPart pi ≤ (2 * k + 2) / 2 ∧
        firstPart pi.conjugate ≤ (2 * k + 2) / 2 := by
  rcases hm with hm1 | hm2 | hm3
  · have hmq : (m : ℚ) = (k : ℚ) - 1 := by exact_mod_cast (by omega : m = (k : ℤ) - 1)
    refine exists_append_one_case (k - 8) [8, 5, 4, 3, 3] (k - 15) m ((2 * k + 2) / 2)
      ((k : ℚ) - 8) ((k : ℚ) - 15) (cast_sub_nat (by omega)) (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-14) 5 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = (k : ℚ) := by exact_mod_cast (by omega : m = (k : ℤ))
    refine exists_append_one_case (k + 1) [] (k - 1) m ((2 * k + 2) / 2)
      ((k : ℚ) + 1) ((k : ℚ) - 1) (by push_cast; ring) (cast_sub_nat (by omega))
      (by omega) (by simp) (by simp; omega) 0 0 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = (k : ℚ) + 1 := by exact_mod_cast (by omega : m = (k : ℤ) + 1)
    refine exists_append_one_case (k - 6) [8, 3, 3, 3, 2] (k - 13) m ((2 * k + 2) / 2)
      ((k : ℚ) - 6) ((k : ℚ) - 13) (cast_sub_nat (by omega)) (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-14) 5 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring

/-- For every `n ≥ 31` and every integer `m ∈ A₁`, there exists a partition `pi` of `n` with total
content `m` such that both `firstPart pi` and `firstPart pi.conjugate` are at most
`(n + 2) / 2`. -/
theorem lemma_3_a1_with_bounds {n : ℕ} (hn : 31 ≤ n) {m : ℤ} (hm : inA1 n m) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ (n + 2) / 2 ∧ firstPart pi.conjugate ≤ (n + 2) / 2 := by
  rw [inA1_iff] at hm
  split_ifs at hm with hn_odd
  · obtain ⟨k, rfl⟩ := hn_odd
    exact lemma_3_a1_odd (by omega) hm
  · obtain ⟨k, hk_eq⟩ := Nat.not_odd_iff_even.mp hn_odd
    obtain rfl : n = 2 * k := by omega
    exact lemma_3_a1_even (by omega) hm

/-- For any `n ≥ 31`, every integer `m ∈ A₁` lies in the spectrum of `transpositionGraph n`. -/
theorem lemma_3_a1 {n : ℕ} (hn : 31 ≤ n) {m : ℤ} (hm : inA1 n m) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset :=
  mem_spectrum_of_exists_totalContent (lemma_3_a1_with_bounds hn hm)

/-- For any `n ≥ 31` and `m ∈ A₁`, the partition realizing `m` and its conjugate both have first
part at most `(n + 2) / 2`. -/
theorem corollary_4_a1 {n : ℕ} (hn : 31 ≤ n) {m : ℤ} (hm : inA1 n m) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ (n + 2) / 2 ∧ firstPart pi.conjugate ≤ (n + 2) / 2 :=
  lemma_3_a1_with_bounds hn hm

/-! ### Discrete set $A_2$ ($n \ge 19$) -/

private lemma lemma_4_a2_odd {k : ℕ} (hk : 9 ≤ k) {m : ℤ}
    (hm : ((2 * k + 1 : ℕ) : ℤ) - 6 ≤ m ∧ m ≤ ((2 * k + 1 : ℕ) : ℤ)) :
    ∃ pi : Nat.Partition (2 * k + 1),
      pi.totalContent = m ∧
        firstPart pi ≤ (2 * k + 1 + 3) / 2 ∧
        firstPart pi.conjugate ≤ (2 * k + 1 + 3) / 2 := by
  have hcases : m = 2 * (k : ℤ) + 1 ∨ m = 2 * (k : ℤ) ∨ m = 2 * (k : ℤ) - 1 ∨
      m = 2 * (k : ℤ) - 2 ∨ m = 2 * (k : ℤ) - 3 ∨ m = 2 * (k : ℤ) - 4 ∨
      m = 2 * (k : ℤ) - 5 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · have hmq : (m : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast h0
    refine exists_append_one_case (k + 2) [] (k - 1) m ((2 * k + 1 + 3) / 2)
      ((k : ℚ) + 2) ((k : ℚ) - 1) (by push_cast; ring) (cast_sub_nat (by omega))
      (by omega) (by simp) (by simp; omega) 0 0 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) := by exact_mod_cast h1
    refine exists_append_one_case (k + 1) [3] (k - 3) m ((2 * k + 1 + 3) / 2)
      ((k : ℚ) + 1) ((k : ℚ) - 3) (by push_cast; ring) (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) 0 1 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) - 1 := by exact_mod_cast h2
    refine exists_append_one_case k [4, 2] (k - 5) m ((2 * k + 1 + 3) / 2)
      (k : ℚ) ((k : ℚ) - 5) rfl (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-2) 2 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) - 2 := by exact_mod_cast h3
    refine exists_append_one_case (k + 1) [2, 2] (k - 4) m ((2 * k + 1 + 3) / 2)
      ((k : ℚ) + 1) ((k : ℚ) - 4) (by push_cast; ring) (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-8) 2 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) - 3 := by exact_mod_cast h4
    refine exists_append_one_case k [3, 3] (k - 5) m ((2 * k + 1 + 3) / 2)
      (k : ℚ) ((k : ℚ) - 5) rfl (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-6) 2 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) - 4 := by exact_mod_cast h5
    refine exists_append_one_case (k - 3) [5, 5, 3] (k - 9) m ((2 * k + 1 + 3) / 2)
      ((k : ℚ) - 3) ((k : ℚ) - 9) (cast_sub_nat (by omega)) (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-2) 3 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) - 5 := by exact_mod_cast h6
    refine exists_append_one_case k [3, 2, 2] (k - 6) m ((2 * k + 1 + 3) / 2)
      (k : ℚ) ((k : ℚ) - 6) rfl (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-16) 3 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring

private lemma lemma_4_a2_even {k : ℕ} (hk : 10 ≤ k) {m : ℤ}
    (hm : ((2 * k : ℕ) : ℤ) - 6 ≤ m ∧ m ≤ ((2 * k : ℕ) : ℤ)) :
    ∃ pi : Nat.Partition (2 * k),
      pi.totalContent = m ∧
        firstPart pi ≤ (2 * k + 3) / 2 ∧
        firstPart pi.conjugate ≤ (2 * k + 3) / 2 := by
  have hcases : m = 2 * (k : ℤ) ∨ m = 2 * (k : ℤ) - 1 ∨ m = 2 * (k : ℤ) - 2 ∨
      m = 2 * (k : ℤ) - 3 ∨ m = 2 * (k : ℤ) - 4 ∨ m = 2 * (k : ℤ) - 5 ∨
      m = 2 * (k : ℤ) - 6 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · have hmq : (m : ℚ) = 2 * (k : ℚ) := by exact_mod_cast h0
    refine exists_append_one_case k [4] (k - 4) m ((2 * k + 3) / 2)
      (k : ℚ) ((k : ℚ) - 4) rfl (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) 4 1 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) - 1 := by exact_mod_cast h1
    refine exists_append_one_case (k + 1) [2] (k - 3) m ((2 * k + 3) / 2)
      ((k : ℚ) + 1) ((k : ℚ) - 3) (by push_cast; ring) (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-2) 1 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) - 2 := by exact_mod_cast h2
    refine exists_append_one_case (k - 4) [6, 5, 3] (k - 10) m ((2 * k + 3) / 2)
      ((k : ℚ) - 4) ((k : ℚ) - 10) (cast_sub_nat (by omega)) (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) 6 3 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) - 3 := by exact_mod_cast h3
    refine exists_append_one_case k [3, 2] (k - 5) m ((2 * k + 3) / 2)
      (k : ℚ) ((k : ℚ) - 5) rfl (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-6) 2 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) - 4 := by exact_mod_cast h4
    refine exists_append_one_case (k - 2) [5, 3, 2] (k - 8) m ((2 * k + 3) / 2)
      ((k : ℚ) - 2) ((k : ℚ) - 8) (cast_sub_nat (by omega)) (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-6) 3 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) - 5 := by exact_mod_cast h5
    refine exists_append_one_case (k - 1) [4, 2, 2] (k - 7) m ((2 * k + 3) / 2)
      ((k : ℚ) - 1) ((k : ℚ) - 7) (cast_sub_nat (by omega)) (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-12) 3 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring
  · have hmq : (m : ℚ) = 2 * (k : ℚ) - 6 := by exact_mod_cast h6
    refine exists_append_one_case k [2, 2, 2] (k - 6) m ((2 * k + 3) / 2)
      (k : ℚ) ((k : ℚ) - 6) rfl (cast_sub_nat (by omega))
      (by omega) (by simp; omega) (by simp; omega) (-18) 3 ?_ (by omega) (by omega)
    rw [hmq]; push_cast; ring

/-- For every `n ≥ 19` and every integer `m ∈ A₂`, there exists a partition `pi` of `n` with total
content `m` such that both `firstPart pi` and `firstPart pi.conjugate` are at most
`(n + 3) / 2`. -/
theorem lemma_4_a2_with_bounds {n : ℕ} (hn : 19 ≤ n) {m : ℤ} (hm : inA2 n m) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ (n + 3) / 2 ∧ firstPart pi.conjugate ≤ (n + 3) / 2 := by
  rw [inA2_iff] at hm
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · obtain ⟨k, hk_eq⟩ := hn_even
    obtain rfl : n = 2 * k := by omega
    exact lemma_4_a2_even (by omega) hm
  · obtain ⟨k, rfl⟩ := hn_odd
    exact lemma_4_a2_odd (by omega) hm

/-- For any `n ≥ 19`, every integer `m ∈ A₂` lies in the spectrum of `transpositionGraph n`. -/
theorem lemma_4_a2 {n : ℕ} (hn : 19 ≤ n) {m : ℤ} (hm : inA2 n m) :
    (m : ℝ) ∈ (SimpleGraph.transpositionGraph n).spectrumMultiset :=
  mem_spectrum_of_exists_totalContent (lemma_4_a2_with_bounds hn hm)

/-- For any `n ≥ 19` and `m ∈ A₂`, the partition realizing `m` and its conjugate both have first
part at most `(n + 3) / 2`. -/
theorem corollary_5_a2 {n : ℕ} (hn : 19 ≤ n) {m : ℤ} (hm : inA2 n m) :
    ∃ pi : Nat.Partition n,
      pi.totalContent = m ∧ firstPart pi ≤ (n + 3) / 2 ∧ firstPart pi.conjugate ≤ (n + 3) / 2 :=
  lemma_4_a2_with_bounds hn hm

end Papers.arxiv_2404_00410
