module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Błażej Żmija, "$M$-ary partition
   polynomials", arXiv:2403.07477, https://arxiv.org/abs/2403.07477. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07477.Defs

/-!
# $M$-ary Partition Polynomials: Canonical $M$-ary Representations

This module formalizes the $M$-ary digit functions, weighted $M$-ary representations, and
existence and uniqueness of $M$-ary expansions from Section 5 of Błażej Żmija, "$M$-ary partition
polynomials" (`arXiv:2403.07477`).

## Main declarations

- `Papers.«arxiv-2403.07477».maryDigit`: the $j$-th $M$-ary digit $a_j$ of $n$.
- `Papers.«arxiv-2403.07477».maryRepVal`: the weighted sum $\sum_{j=0}^{k} a_j M_j$.
- `Papers.«arxiv-2403.07477».maryDigits`: canonical minimal-length list of $M$-ary digits of $n$.
- `Papers.«arxiv-2403.07477».maryRep_unique_of_eq_length`,
  `Papers.«arxiv-2403.07477».maryRep_unique`, `Papers.«arxiv-2403.07477».exists_unique_maryRep`:
  uniqueness and existence-uniqueness of $M$-ary representations.

## Source correspondence

Source file: `M-ary_partition_polynomials_arxiv.tex`
(`arXiv:2403.07477`, Section `\label{SectionCertainPropertiesModulo}`):

- `\label{M-aryRepresentation}` (with the preceding digit setup): `maryDigit`,
  `maryDigit_eq_div_mod`, `sum_maryDigit_mul_prod`, `maryRepVal`, `maryDigits`,
  `maryDigit_eq_of_maryRepVal`, `maryRep_unique_of_eq_length`, `maryRep_unique`,
  `exists_unique_maryRep`.

## Formalization notes

- In the auxiliary digit-recurrence display preceding Proposition 5.2 in Section 5, the source
  writes $n_0 := \lfloor n / m_1 \rfloor$ before $n_j := \lfloor n_{j-1} / m_j \rfloor$ and
  $a_{j-1} := n_{j-1} - m_j n_j$ ($j \ge 1$), shifting the initial index by one relative to the
  immediately following expansion $n = a_0 + a_1 M_1 + \cdots + a_k M_k$ ($a_j < m_{j+1}$). The
  intended convention $n_0 := n$ is used in `maryDigit` and Proposition 5.2.
-/

public section

open scoped Finset

namespace Papers.arxiv_2403_07477

/-! ### $M$-ary Representation and Uniqueness -/

/-- The $j$-th $M$-ary digit $a_j$ of a natural number $n$, defined recursively by
$a_0 = n \bmod m_1$ and $a_{j+1}(M, n) = a_j(M', \lfloor n / m_1 \rfloor)$. -/
def maryDigit (M : MarySeq) (n : ℕ) : ℕ → ℕ
  | 0 => n % M.seq 1
  | j + 1 => maryDigit M.tail (n / M.seq 1) j

/-- Base case `maryDigit M n 0 = n % M.seq 1`. -/
@[simp, grind =]
theorem maryDigit_zero (M : MarySeq) (n : ℕ) : maryDigit M n 0 = n % M.seq 1 :=
  (rfl)

/-- Step relation `maryDigit M n (j + 1) = maryDigit M.tail (n / M.seq 1) j`. -/
@[simp, grind =]
theorem maryDigit_succ (M : MarySeq) (n j : ℕ) :
    maryDigit M n (j + 1) = maryDigit M.tail (n / M.seq 1) j :=
  (rfl)

/-- Every $M$-ary digit $a_j$ satisfies $a_j < m_{j+1}$. -/
theorem maryDigit_lt (M : MarySeq) (n j : ℕ) : maryDigit M n j < M.seq (j + 1) := by
  induction j generalizing M n with
  | zero => exact Nat.mod_lt n (M.seq_pos 1)
  | succ j ih => simpa using ih M.tail (n / M.seq 1)

/-- Explicit formula `maryDigit M n j = (n / M.prod j) % M.seq (j + 1)`. -/
theorem maryDigit_eq_div_mod (M : MarySeq) (n j : ℕ) :
    maryDigit M n j = (n / M.prod j) % M.seq (j + 1) := by
  induction j generalizing M n with
  | zero => simp [MarySeq.prod_zero]
  | succ j ih =>
    rw [maryDigit_succ, ih, M.prod_succ_eq_seq_one_mul_tail_prod, M.tail_seq_succ,
      Nat.div_div_eq_div_mul]

/-- If $n < M_{k+1}$, the first $k + 1$ $M$-ary digits reconstruct $n$:
$\sum_{j=0}^{k} a_j M_j = n$. -/
theorem sum_maryDigit_mul_prod (M : MarySeq) {n k : ℕ} (hn : n < M.prod (k + 1)) :
    ∑ j ∈ Finset.range (k + 1), maryDigit M n j * M.prod j = n := by
  induction k generalizing M n with
  | zero =>
    have h1 : n < M.seq 1 := by simpa [MarySeq.prod_one] using hn
    simp [Nat.mod_eq_of_lt h1]
  | succ k ih =>
    rw [Finset.sum_range_succ', MarySeq.prod_zero, mul_one, maryDigit_zero]
    have hlt : n / M.seq 1 < M.tail.prod (k + 1) := by
      rw [M.prod_succ_eq_seq_one_mul_tail_prod] at hn
      exact Nat.div_lt_of_lt_mul hn
    have hsum :
        ∑ i ∈ Finset.range (k + 1), maryDigit M n (i + 1) * M.prod (i + 1) =
          M.seq 1 * (n / M.seq 1) := by
      calc
        ∑ i ∈ Finset.range (k + 1), maryDigit M n (i + 1) * M.prod (i + 1)
          = ∑ i ∈ Finset.range (k + 1),
              M.seq 1 * (maryDigit M.tail (n / M.seq 1) i * M.tail.prod i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [maryDigit_succ, M.prod_succ_eq_seq_one_mul_tail_prod]
              ring
        _ = M.seq 1 * ∑ i ∈ Finset.range (k + 1),
              maryDigit M.tail (n / M.seq 1) i * M.tail.prod i := by
              rw [← Finset.mul_sum]
        _ = M.seq 1 * (n / M.seq 1) := by rw [ih M.tail hlt]
    rw [hsum, Nat.div_add_mod]

/-- The integer $a_0 + a_1 M_1 + \dots + a_k M_k$ represented by digit sequence `a` up to index
`k`. -/
def maryRepVal (M : MarySeq) (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), a j * M.prod j

/-- Definitional unfolding of `maryRepVal`. -/
theorem maryRepVal_def (M : MarySeq) (a : ℕ → ℕ) (k : ℕ) :
    maryRepVal M a k = ∑ j ∈ Finset.range (k + 1), a j * M.prod j :=
  (rfl)

/-- Base case `maryRepVal M a 0 = a 0`. -/
@[simp, grind =]
theorem maryRepVal_zero (M : MarySeq) (a : ℕ → ℕ) : maryRepVal M a 0 = a 0 := by
  simp [maryRepVal_def]

/-- Horner-step decomposition `maryRepVal M a (k + 1) = a 0 + M.seq 1 * maryRepVal M.tail ... k`.
-/
theorem maryRepVal_succ (M : MarySeq) (a : ℕ → ℕ) (k : ℕ) :
    maryRepVal M a (k + 1) =
      a 0 + M.seq 1 * maryRepVal M.tail (fun j ↦ a (j + 1)) k := by
  rw [maryRepVal_def, Finset.sum_range_succ', MarySeq.prod_zero, mul_one, add_comm (a 0),
    maryRepVal_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [M.prod_succ_eq_seq_one_mul_tail_prod]
  ring

/-- Upper bound: any valid $M$-ary representation of length `k + 1` represents an integer
strictly less than $M_{k+1}$. -/
theorem maryRepVal_lt_prod (M : MarySeq) {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j ≤ k, a j < M.seq (j + 1)) :
    maryRepVal M a k < M.prod (k + 1) := by
  induction k generalizing M a with
  | zero => simpa [MarySeq.prod_one] using ha 0 le_rfl
  | succ k ih =>
    rw [maryRepVal_succ, M.prod_succ_eq_seq_one_mul_tail_prod]
    have ha0 : a 0 < M.seq 1 := ha 0 (Nat.zero_le _)
    have htail : maryRepVal M.tail (fun j ↦ a (j + 1)) k < M.tail.prod (k + 1) :=
      ih M.tail fun j hj ↦ by simpa using ha (j + 1) (Nat.succ_le_succ hj)
    have hm1 : 0 < M.seq 1 := M.seq_pos 1
    nlinarith

/-- The canonical minimal-length list `[a_0, ..., a_k]` of $M$-ary digits of `n`, equal to `[]`
when `n = 0` and ending with a nonzero digit when `n > 0`. -/
def maryDigits (M : MarySeq) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let k := n + 1
    (k % M.seq 1) :: maryDigits M.tail (k / M.seq 1)
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by have := M.two_le_seq_one; omega)

/-- For $n = 0$, the canonical $M$-ary digit list is empty. -/
@[simp]
theorem maryDigits_zero (M : MarySeq) : maryDigits M 0 = [] := by
  rw [maryDigits]

/-- For $n > 0$, `maryDigits M n` strips the least significant digit `n % M.seq 1` and recurses on
`M.tail` and `n / M.seq 1`. -/
theorem maryDigits_of_pos (M : MarySeq) {n : ℕ} (hn : 0 < n) :
    maryDigits M n = (n % M.seq 1) :: maryDigits M.tail (n / M.seq 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [maryDigits]

/-- `maryDigits M n` is empty if and only if `n = 0`. -/
@[simp]
theorem maryDigits_eq_nil_iff (M : MarySeq) (n : ℕ) : maryDigits M n = [] ↔ n = 0 := by
  cases n with
  | zero => simp
  | succ n => simp [maryDigits_of_pos M (Nat.succ_pos n)]

/-- When `maryDigits M n` is nonempty, its last digit is nonzero. -/
theorem maryDigits_getLast_ne_zero (M : MarySeq) {n : ℕ} (h : maryDigits M n ≠ []) :
    (maryDigits M n).getLast h ≠ 0 := by
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
    have hsplit : maryDigits M n = (n % M.seq 1) :: maryDigits M.tail (n / M.seq 1) :=
      maryDigits_of_pos M hn
    by_cases hq : n / M.seq 1 = 0
    · have hlt : n < M.seq 1 := (Nat.div_eq_zero_iff_lt (M.seq_pos 1)).mp hq
      have hlist : maryDigits M n = [n] := by
        rw [hsplit, hq, maryDigits_zero, Nat.mod_eq_of_lt hlt]
      simp [hlist, hn.ne']
    · have hne : maryDigits M.tail (n / M.seq 1) ≠ [] := by
        simpa [maryDigits_eq_nil_iff] using hq
      have hlt : n / M.seq 1 < n :=
        Nat.div_lt_self hn (by have := M.two_le_seq_one; omega)
      have hlast : (maryDigits M n).getLast h =
          (maryDigits M.tail (n / M.seq 1)).getLast hne := by
        simp only [hsplit]
        exact List.getLast_cons hne
      rw [hlast]
      exact ih (n / M.seq 1) hlt M.tail hne

/-- The $i$-th entry of `maryDigits M n` coincides with `maryDigit M n i`. -/
theorem maryDigits_getElem_eq_maryDigit (M : MarySeq) (n i : ℕ)
    (hi : i < (maryDigits M n).length) :
    (maryDigits M n)[i] = maryDigit M n i := by
  induction n using Nat.strong_induction_on generalizing M i with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hi
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hsplit : maryDigits M n = (n % M.seq 1) :: maryDigits M.tail (n / M.seq 1) :=
        maryDigits_of_pos M hn
      cases i with
      | zero => simp [hsplit]
      | succ i =>
        have hi' : i < (maryDigits M.tail (n / M.seq 1)).length := by
          simp only [hsplit, List.length_cons] at hi
          omega
        have hlt : n / M.seq 1 < n :=
          Nat.div_lt_self hn (by have := M.two_le_seq_one; omega)
        simp only [hsplit, List.getElem_cons_succ, maryDigit_succ]
        exact ih (n / M.seq 1) hlt M.tail i hi'

/-- Every entry `i` of `maryDigits M n` satisfies `(maryDigits M n)[i] < M.seq (i + 1)`. -/
theorem maryDigits_getElem_lt (M : MarySeq) (n i : ℕ) (hi : i < (maryDigits M n).length) :
    (maryDigits M n)[i] < M.seq (i + 1) := by
  rw [maryDigits_getElem_eq_maryDigit M n i hi]
  exact maryDigit_lt M n i

/-- Evaluating the weighted sum of `maryDigits M n` recovers `n`. -/
theorem maryDigits_sum_eq (M : MarySeq) (n : ℕ) :
    ∑ i ∈ Finset.range (maryDigits M n).length,
      (maryDigits M n).getD i 0 * M.prod i = n := by
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hsplit : maryDigits M n = (n % M.seq 1) :: maryDigits M.tail (n / M.seq 1) :=
        maryDigits_of_pos M hn
      have hlt : n / M.seq 1 < n :=
        Nat.div_lt_self hn (by have := M.two_le_seq_one; omega)
      conv_lhs => rw [hsplit, List.length_cons]
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, MarySeq.prod_zero, mul_one]
      have htail :
          ∑ i ∈ Finset.range (maryDigits M.tail (n / M.seq 1)).length,
            (maryDigits M.tail (n / M.seq 1)).getD i 0 * M.prod (i + 1) =
              M.seq 1 * (n / M.seq 1) := by
        calc
          ∑ i ∈ Finset.range (maryDigits M.tail (n / M.seq 1)).length,
              (maryDigits M.tail (n / M.seq 1)).getD i 0 * M.prod (i + 1)
            = ∑ i ∈ Finset.range (maryDigits M.tail (n / M.seq 1)).length,
                M.seq 1 *
                  ((maryDigits M.tail (n / M.seq 1)).getD i 0 * M.tail.prod i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [M.prod_succ_eq_seq_one_mul_tail_prod]
                ring
          _ = M.seq 1 * ∑ i ∈ Finset.range (maryDigits M.tail (n / M.seq 1)).length,
                (maryDigits M.tail (n / M.seq 1)).getD i 0 * M.tail.prod i := by
                rw [← Finset.mul_sum]
          _ = M.seq 1 * (n / M.seq 1) := by rw [ih (n / M.seq 1) hlt M.tail]
      rw [htail, Nat.div_add_mod]

/-- Extracting the $j$-th $M$-ary digit of `maryRepVal M a k` recovers `a j` whenever
`a i < M.seq (i + 1)` for all $i \le k$. -/
theorem maryDigit_eq_of_maryRepVal (M : MarySeq) {k : ℕ} {a : ℕ → ℕ}
    (ha : ∀ j ≤ k, a j < M.seq (j + 1)) :
    ∀ j ≤ k, maryDigit M (maryRepVal M a k) j = a j := by
  induction k generalizing M a with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [Nat.mod_eq_of_lt (ha 0 le_rfl)]
  | succ k ih =>
    intro j hj
    have ha0 : a 0 < M.seq 1 := ha 0 (Nat.zero_le _)
    have hval := maryRepVal_succ M a k
    cases j with
    | zero =>
      rw [maryDigit_zero, hval, add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt ha0]
    | succ j =>
      rw [maryDigit_succ, hval, add_comm, Nat.mul_add_div (M.seq_pos 1),
        Nat.div_eq_of_lt ha0, add_zero]
      exact ih M.tail (fun i hi ↦ by simpa using ha (i + 1) (Nat.succ_le_succ hi)) j
        (Nat.le_of_succ_le_succ hj)

/-- Equal-length uniqueness of $M$-ary representations: if `a` and `b` satisfy the digit bounds
up to `k` and represent the same natural number, then `a j = b j` for all $j \le k$. -/
theorem maryRep_unique_of_eq_length (M : MarySeq) {k : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ j ≤ k, a j < M.seq (j + 1)) (hb : ∀ j ≤ k, b j < M.seq (j + 1))
    (heq : maryRepVal M a k = maryRepVal M b k) :
    ∀ j ≤ k, a j = b j := by
  intro j hj
  rw [← maryDigit_eq_of_maryRepVal M ha j hj, heq, maryDigit_eq_of_maryRepVal M hb j hj]

/-- Uniqueness of trimmed $M$-ary representations: two valid $M$-ary representations
$a_0 + a_1 M_1 + \dots + a_k M_k = b_0 + b_1 M_1 + \dots + b_l M_l$ with nonzero leading
digits (when positive length) must have `k = l` and `a j = b j` for all $j \le k$. -/
theorem maryRep_unique (M : MarySeq) {k l : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ j ≤ k, a j < M.seq (j + 1)) (hb : ∀ j ≤ l, b j < M.seq (j + 1))
    (hak : k = 0 ∨ a k ≠ 0) (hbl : l = 0 ∨ b l ≠ 0)
    (heq : maryRepVal M a k = maryRepVal M b l) :
    k = l ∧ ∀ j ≤ k, a j = b j := by
  have hlen_le : ∀ {p q : ℕ} {u v : ℕ → ℕ},
      (∀ j ≤ q, v j < M.seq (j + 1)) → (p = 0 ∨ u p ≠ 0) →
      maryRepVal M u p = maryRepVal M v q → p ≤ q := by
    intro p q u v hv hp hrep
    by_contra! hqp
    have hp_pos : p ≠ 0 := by omega
    have hup : 1 ≤ u p := Nat.pos_of_ne_zero (hp.resolve_left hp_pos)
    have hu_ge : M.prod p ≤ maryRepVal M u p := by
      have hmem : p ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.lt_succ_self p)
      calc
        M.prod p ≤ u p * M.prod p := Nat.le_mul_of_pos_left _ hup
        _ ≤ ∑ j ∈ Finset.range (p + 1), u j * M.prod j :=
          Finset.single_le_sum (f := fun j ↦ u j * M.prod j) (fun _ _ ↦ Nat.zero_le _) hmem
    have hv_lt : maryRepVal M v q < M.prod (q + 1) := maryRepVal_lt_prod M hv
    have hprod_le : M.prod (q + 1) ≤ M.prod p := M.prod_strictMono.monotone (by omega)
    omega
  have hkl : k = l :=
    le_antisymm (hlen_le hb hak heq) (hlen_le ha hbl heq.symm)
  subst hkl
  exact ⟨rfl, maryRep_unique_of_eq_length M ha hb heq⟩

/-- Existence and uniqueness of the canonical trimmed $M$-ary representation of every natural
number `n` as a list of digits. -/
theorem exists_unique_maryRep (M : MarySeq) (n : ℕ) :
    ∃! l : List ℕ,
      (∀ i (hi : i < l.length), l[i] < M.seq (i + 1)) ∧
      (∀ h : l ≠ [], l.getLast h ≠ 0) ∧
      (∑ i ∈ Finset.range l.length, l.getD i 0 * M.prod i) = n := by
  refine ⟨maryDigits M n, ⟨maryDigits_getElem_lt M n, fun h ↦ maryDigits_getLast_ne_zero M h,
    maryDigits_sum_eq M n⟩, ?_⟩
  rintro l ⟨hl_bound, hl_last, hl_sum⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [maryDigits_zero]
    by_contra hl_ne
    have hpos : 0 < l.length := List.length_pos_of_ne_nil hl_ne
    have hlast : l[l.length - 1] ≠ 0 := by
      rw [← List.getLast_eq_getElem hl_ne]
      exact hl_last hl_ne
    have hmem : l.length - 1 ∈ Finset.range l.length :=
      Finset.mem_range.mpr (Nat.sub_lt hpos Nat.one_pos)
    have hterm : 1 ≤ l.getD (l.length - 1) 0 * M.prod (l.length - 1) := by
      have hg : l.getD (l.length - 1) 0 = l[l.length - 1] := by
        simp [List.getD_eq_getElem?_getD, Nat.sub_lt hpos Nat.one_pos]
      rw [hg]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hlast) (M.prod_pos _)
    have hle : l.getD (l.length - 1) 0 * M.prod (l.length - 1) ≤
        ∑ i ∈ Finset.range l.length, l.getD i 0 * M.prod i :=
      Finset.single_le_sum (f := fun i ↦ l.getD i 0 * M.prod i) (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  · have hm_ne : maryDigits M n ≠ [] := by simpa [maryDigits_eq_nil_iff] using hn0
    have hl_ne : l ≠ [] := by
      intro h0
      subst h0
      simp at hl_sum
      exact hn0 hl_sum.symm
    have hl_pos : 0 < l.length := List.length_pos_of_ne_nil hl_ne
    have hm_pos : 0 < (maryDigits M n).length := List.length_pos_of_ne_nil hm_ne
    let k₁ := l.length - 1
    let k₂ := (maryDigits M n).length - 1
    let a : ℕ → ℕ := fun i ↦ l.getD i 0
    let b : ℕ → ℕ := fun i ↦ (maryDigits M n).getD i 0
    have ha : ∀ j ≤ k₁, a j < M.seq (j + 1) := fun j hj ↦ by
      have hj' : j < l.length := by omega
      simpa [a, List.getD_eq_getElem?_getD, hj'] using hl_bound j hj'
    have hb : ∀ j ≤ k₂, b j < M.seq (j + 1) := fun j hj ↦ by
      have hj' : j < (maryDigits M n).length := by omega
      simpa [b, List.getD_eq_getElem?_getD, hj'] using maryDigits_getElem_lt M n j hj'
    have hak : k₁ = 0 ∨ a k₁ ≠ 0 := by
      right
      have hlt : k₁ < l.length := Nat.sub_lt hl_pos Nat.one_pos
      simpa [a, k₁, List.getD_eq_getElem?_getD, hlt, List.getLast_eq_getElem hl_ne] using
        hl_last hl_ne
    have hbk : k₂ = 0 ∨ b k₂ ≠ 0 := by
      right
      have hlt : k₂ < (maryDigits M n).length := Nat.sub_lt hm_pos Nat.one_pos
      simpa [b, k₂, List.getD_eq_getElem?_getD, hlt, List.getLast_eq_getElem hm_ne] using
        maryDigits_getLast_ne_zero M hm_ne
    have heq : maryRepVal M a k₁ = maryRepVal M b k₂ := by
      have h1 : k₁ + 1 = l.length := Nat.sub_add_cancel hl_pos
      have h2 : k₂ + 1 = (maryDigits M n).length := Nat.sub_add_cancel hm_pos
      rw [maryRepVal_def, maryRepVal_def, h1, h2, hl_sum, maryDigits_sum_eq]
    obtain ⟨hk_eq, hdigits⟩ := maryRep_unique M ha hb hak hbk heq
    have hlen : l.length = (maryDigits M n).length := by
      have h1 : k₁ + 1 = l.length := Nat.sub_add_cancel hl_pos
      have h2 : k₂ + 1 = (maryDigits M n).length := Nat.sub_add_cancel hm_pos
      omega
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    have hi_le : i ≤ k₁ := by omega
    simpa [a, b, List.getD_eq_getElem?_getD, hi₁, hi₂] using hdigits i hi_le

/-- Concrete non-vacuity check: the canonical binary representation of $6$ is `[0, 1, 1]`. -/
theorem maryDigits_const_two_six :
    maryDigits (MarySeq.const 2 le_rfl) 6 = [0, 1, 1] := by
  rw [maryDigits_of_pos _ (by decide), MarySeq.const_seq_succ, show 6 % 2 = 0 by decide,
    show 6 / 2 = 3 by decide, MarySeq.const_tail,
    maryDigits_of_pos _ (by decide), MarySeq.const_seq_succ, show 3 % 2 = 1 by decide,
    show 3 / 2 = 1 by decide, MarySeq.const_tail,
    maryDigits_of_pos _ (by decide), MarySeq.const_seq_succ, show 1 % 2 = 1 by decide,
    show 1 / 2 = 0 by decide, maryDigits_zero]

end Papers.arxiv_2403_07477
