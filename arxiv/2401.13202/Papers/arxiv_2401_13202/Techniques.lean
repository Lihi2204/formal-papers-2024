module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, Wenyi Zhang, H. Vincent Poor,
   "PAC Learnability for Reliable Communication over Discrete Memoryless Channels",
   arXiv:2401.13202, https://arxiv.org/abs/2401.13202. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, Wenyi Zhang, and H. Vincent Poor,
"PAC Learnability for Reliable Communication over Discrete Memoryless Channels",
arXiv:2401.13202 (v1), https://arxiv.org/abs/2401.13202.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2401.13202/README.md.
-/

public import Papers.arxiv_2401_13202.Formulation

/-!
# Enumeration of Empirical Count Vectors

Formalization of the count-vector enumeration theory in Appendix C (`sections/techniques.tex`,
*Techniques for the Evaluations of the Plug-In Algorithm and Virtual Sample Algorithm*) of
Jiakun Liu, Wenyi Zhang, and H. Vincent Poor, *PAC Learnability for Reliable Communication over
Discrete Memoryless Channels* (`arXiv:2401.13202v1`).

Specifically, this module develops:
- The set `countVectorSet J n` (and finite set `countVectorFinset J n`) of $J$-tuples of
  non-negative integers summing to `n`, the base-$(n + 1)$ integer encoding `countVectorCode n c`
  and its image `countCodeSet J n`, strict monotonicity in the most significant differing digit
  `countVectorCode_lt_of_lt_highest`, and injectivity of `countVectorCode n` on bounded vectors and
  on `countVectorSet J n` (`injOn_countVectorCode_Iic`, `injOn_countVectorCode_countVectorSet`).
- The least and greatest count vectors `minCountVector J n` and `maxCountVector J n` and their
  extremal codes (`isLeast_countCodeSet`, `isGreatest_countCodeSet`), the successor count vector
  `nextCountVector` and successor code `nextCountCode`, the prefix-sum and digit-splitting bounds
  `sum_le_eq_of_mem_countVectorSet_of_eq_gt` and `sum_lt_add_sum_ge_mul_pow_le_countVectorCode`,
  and Lemma 5 (`isLeast_countCodeSet_gt_nextCountCode`, `exists_isLeast_countCodeSet_gt`).
- The constructive loop enumeration `algorithm1CountList` implementing the `while`-loop traversal
  of Algorithm 1 from `minCountVector J n` to `maxCountVector J n` via `nextCountVector`, together
  with proofs that it enumerates `countVectorSet J n` in strictly increasing order of
  `countVectorCode n` without duplicates (`algorithm1CountList_pairwise_lt`,
  `algorithm1CountList_nodup`, `mem_algorithm1CountList_iff`, `toFinset_algorithm1CountList`).

## Main declarations

- `Papers.«arxiv-2401.13202».countVectorSet`, `Papers.«arxiv-2401.13202».countVectorFinset`,
  `Papers.«arxiv-2401.13202».le_of_mem_countVectorSet`.
- `Papers.«arxiv-2401.13202».countVectorCode`, `Papers.«arxiv-2401.13202».countCodeSet`,
  `Papers.«arxiv-2401.13202».countVectorCode_lt_of_lt_highest`,
  `Papers.«arxiv-2401.13202».injOn_countVectorCode_Iic`,
  `Papers.«arxiv-2401.13202».injOn_countVectorCode_countVectorSet`.
- `Papers.«arxiv-2401.13202».minCountVector`, `Papers.«arxiv-2401.13202».isLeast_countCodeSet`,
  `Papers.«arxiv-2401.13202».maxCountVector`, `Papers.«arxiv-2401.13202».isGreatest_countCodeSet`,
  `Papers.«arxiv-2401.13202».nextCountVector`, `Papers.«arxiv-2401.13202».nextCountCode`,
  `Papers.«arxiv-2401.13202».countVectorCode_nextCountVector`,
  `Papers.«arxiv-2401.13202».nextCountVector_mem_countVectorSet`,
  `Papers.«arxiv-2401.13202».nextCountCode_mem_countCodeSet`,
  `Papers.«arxiv-2401.13202».countVectorCode_lt_nextCountCode`,
  `Papers.«arxiv-2401.13202».sum_le_eq_of_mem_countVectorSet_of_eq_gt`,
  `Papers.«arxiv-2401.13202».sum_lt_add_sum_ge_mul_pow_le_countVectorCode`,
  `Papers.«arxiv-2401.13202».nextCountCode_le_of_countVectorCode_lt`,
  `Papers.«arxiv-2401.13202».isLeast_countCodeSet_gt_nextCountCode`,
  `Papers.«arxiv-2401.13202».exists_isLeast_countCodeSet_gt`.
- `Papers.«arxiv-2401.13202».algorithm1CountList`,
  `Papers.«arxiv-2401.13202».algorithm1CountList_pairwise_lt`,
  `Papers.«arxiv-2401.13202».algorithm1CountList_nodup`,
  `Papers.«arxiv-2401.13202».mem_algorithm1CountList_iff`,
  `Papers.«arxiv-2401.13202».toFinset_algorithm1CountList`.

## Source correspondence

In `sections/techniques.tex` (`\label{s:techniques}`):
- `\label{e:techniques.alphabet}`, `\label{e:techniques.sum}`, `\label{e:techniques.number}`,
  `\label{e:techniques.generalsum}`:
  `countVectorSet`, `countVectorSet_def`, `mem_countVectorSet_iff`, `le_of_mem_countVectorSet`,
  `countVectorFinset`, `countVectorFinset_def`, `mem_countVectorFinset_iff`,
  `coe_countVectorFinset`, `countVectorCode`, `countVectorCode_def`, `countCodeSet`,
  `countCodeSet_def`, `mem_countCodeSet_iff`, `countVectorCode_lt_of_lt_highest`,
  `injOn_countVectorCode_Iic`, `injOn_countVectorCode_countVectorSet`.
- `\label{lem:techniques.enumeration}`, `\label{e:techniques.equalsums}`,
  `\label{e:techniques.numbersums}`:
  `minCountVector`, `minCountVector_def`, `minCountVector_apply`,
  `minCountVector_mem_countVectorSet`, `countVectorCode_minCountVector`, `min_le_countVectorCode`,
  `isLeast_countCodeSet`, `maxCountVector`, `maxCountVector_def`, `maxCountVector_apply`,
  `maxCountVector_mem_countVectorSet`, `countVectorCode_maxCountVector`, `countVectorCode_le_max`,
  `isGreatest_countCodeSet`, `nextCountVector`, `nextCountVector_def`, `nextCountVector_apply`,
  `nextCountCode`, `nextCountCode_def`, `countVectorCode_nextCountVector`,
  `nextCountVector_mem_countVectorSet`, `nextCountCode_mem_countCodeSet`,
  `countVectorCode_lt_nextCountCode`, `sum_le_eq_of_mem_countVectorSet_of_eq_gt`,
  `sum_lt_add_sum_ge_mul_pow_le_countVectorCode`, `nextCountCode_le_of_countVectorCode_lt`,
  `isLeast_countCodeSet_gt_nextCountCode`, `exists_isLeast_countCodeSet_gt`.
- Enumeration loop of Algorithm 1 (`\label{alg:techniques.computing}`, lines 64–88):
  `algorithm1CountList`, `algorithm1CountList_pairwise_lt`, `algorithm1CountList_nodup`,
  `mem_algorithm1CountList_iff`, `toFinset_algorithm1CountList`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Set

namespace Papers.arxiv_2401_13202

/-! ### Empirical count vectors and base-$(n + 1)$ encoding -/

section CountVectors

variable {J n : ℕ}

/-- The set $C = \{c \in \mathbb{N}^J : \sum_{j = 0}^{J - 1} c_j = n\}$ of $J$-tuples of
non-negative integers summing to `n`. -/
def countVectorSet (J n : ℕ) : Set (Fin J → ℕ) :=
  {c : Fin J → ℕ | ∑ j : Fin J, c j = n}

/-- Definitional unfolding of `countVectorSet`. -/
lemma countVectorSet_def (J n : ℕ) :
    countVectorSet J n = {c : Fin J → ℕ | ∑ j : Fin J, c j = n} := rfl

/-- Membership characterization for `countVectorSet J n`. -/
@[simp, grind =]
theorem mem_countVectorSet_iff {c : Fin J → ℕ} :
    c ∈ countVectorSet J n ↔ ∑ j : Fin J, c j = n := Iff.rfl

/-- Every coordinate of a count vector `c ∈ countVectorSet J n` is at most `n`. -/
theorem le_of_mem_countVectorSet {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n) (j : Fin J) :
    c j ≤ n := by
  rw [mem_countVectorSet_iff] at hc
  rw [← hc]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Finite set of all count vectors `c : Fin J → ℕ` summing to `n`. -/
def countVectorFinset (J n : ℕ) : Finset (Fin J → ℕ) :=
  (Fintype.piFinset fun _ : Fin J ↦ Finset.Iic n).filter fun c : Fin J → ℕ ↦ ∑ j : Fin J, c j = n

/-- Definitional unfolding of `countVectorFinset`. -/
lemma countVectorFinset_def (J n : ℕ) :
    countVectorFinset J n =
      (Fintype.piFinset fun _ : Fin J ↦ Finset.Iic n).filter
        fun c : Fin J → ℕ ↦ ∑ j : Fin J, c j = n := rfl

/-- A vector `c : Fin J → ℕ` belongs to `countVectorFinset J n` if and only if
`∑ j : Fin J, c j = n`. -/
@[simp, grind =]
theorem mem_countVectorFinset_iff {c : Fin J → ℕ} :
    c ∈ countVectorFinset J n ↔ ∑ j : Fin J, c j = n := by
  rw [countVectorFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Iic, and_iff_right_iff_imp]
  exact fun hsum j ↦ le_of_mem_countVectorSet hsum j

/-- Coercing `countVectorFinset J n` to a `Set` yields `countVectorSet J n`. -/
@[simp]
theorem coe_countVectorFinset (J n : ℕ) :
    (countVectorFinset J n : Set (Fin J → ℕ)) = countVectorSet J n := by
  ext c; simp

/-- Base-$(n + 1)$ integer code $v = \sum_{j = 0}^{J - 1} c_j (n + 1)^j$ of a count vector
`c : Fin J → ℕ`. -/
def countVectorCode (n : ℕ) {J : ℕ} (c : Fin J → ℕ) : ℕ :=
  ∑ j : Fin J, c j * (n + 1) ^ (j : ℕ)

/-- Definitional unfolding of `countVectorCode`. -/
lemma countVectorCode_def (n : ℕ) {J : ℕ} (c : Fin J → ℕ) :
    countVectorCode n c = ∑ j : Fin J, c j * (n + 1) ^ (j : ℕ) := rfl

/-- The set $V = \{\sum_{j = 0}^{J - 1} c_j (n + 1)^j : c \in C\}$ of base-$(n + 1)$ integer codes
of all count vectors in `countVectorSet J n`. -/
def countCodeSet (J n : ℕ) : Set ℕ :=
  countVectorCode n '' countVectorSet J n

/-- Definitional unfolding of `countCodeSet`. -/
lemma countCodeSet_def (J n : ℕ) :
    countCodeSet J n = countVectorCode n '' countVectorSet J n := rfl

/-- Membership characterization for `countCodeSet J n`. -/
@[simp, grind =]
theorem mem_countCodeSet_iff {v : ℕ} :
    v ∈ countCodeSet J n ↔ ∃ c ∈ countVectorSet J n, countVectorCode n c = v := Iff.rfl

private lemma sum_range_mul_pow_add_one (n k : ℕ) :
    (∑ i ∈ Finset.range k, n * (n + 1) ^ i) + 1 = (n + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ']; ring

private lemma sum_lt_mul_pow_lt (n : ℕ) {c : Fin J → ℕ} (hc : ∀ j : Fin J, c j ≤ n) (m : Fin J) :
    (∑ j : Fin J with j < m, c j * (n + 1) ^ (j : ℕ)) < (n + 1) ^ (m : ℕ) := by
  have hle1 : (∑ j : Fin J with j < m, c j * (n + 1) ^ (j : ℕ)) ≤
      ∑ j : Fin J with j < m, n * (n + 1) ^ (j : ℕ) :=
    Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (hc j)
  have hbij : (∑ j : Fin J with j < m, n * (n + 1) ^ (j : ℕ)) =
      ∑ i ∈ Finset.range (m : ℕ), n * (n + 1) ^ i := by
    refine Finset.sum_bij (fun (j : Fin J) _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) ?_ (fun _ _ ↦ rfl)
    intro i hi; rw [Finset.mem_range] at hi
    exact ⟨⟨i, hi.trans m.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  rw [← sum_range_mul_pow_add_one n (m : ℕ), ← hbij]
  exact Nat.lt_succ_of_le hle1

private lemma countVectorCode_split (n : ℕ) (c : Fin J → ℕ) (m : Fin J) :
    countVectorCode n c =
      (∑ j : Fin J with j < m, c j * (n + 1) ^ (j : ℕ)) + c m * (n + 1) ^ (m : ℕ) +
        (∑ j : Fin J with m < j, c j * (n + 1) ^ (j : ℕ)) := by
  rw [countVectorCode_def]
  have h1 : (∑ j : Fin J, c j * (n + 1) ^ (j : ℕ)) =
      (∑ j : Fin J with j ≤ m, c j * (n + 1) ^ (j : ℕ)) +
        (∑ j : Fin J with m < j, c j * (n + 1) ^ (j : ℕ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin J ↦ j ≤ m)]
    congr 1; refine Finset.sum_congr (by ext j; simp [not_le]) fun _ _ ↦ rfl
  rw [h1]; congr 1
  have h2 : (Finset.univ.filter fun j : Fin J ↦ j ≤ m) =
      insert m (Finset.univ.filter fun j : Fin J ↦ j < m) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_lt_or_eq.trans or_comm
  rw [h2, Finset.sum_insert (by simp), add_comm]

/-- **Strict monotonicity of `countVectorCode` in the most significant differing digit**:
if `c j ≤ n` for all `j : Fin J`, `c m < c'' m`, and `c'' j = c j` for all `j > m`, then
`countVectorCode n c < countVectorCode n c''`. -/
theorem countVectorCode_lt_of_lt_highest {c c'' : Fin J → ℕ}
    (hc : ∀ j : Fin J, c j ≤ n) (m : Fin J) (hm : c m < c'' m)
    (hhigh : ∀ j : Fin J, m < j → c'' j = c j) :
    countVectorCode n c < countVectorCode n c'' := by
  rw [countVectorCode_split n c m, countVectorCode_split n c'' m]
  have hhigh_sum : (∑ j : Fin J with m < j, c'' j * (n + 1) ^ (j : ℕ)) =
      ∑ j : Fin J with m < j, c j * (n + 1) ^ (j : ℕ) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hhigh j (Finset.mem_filter.mp hj).2]
  rw [hhigh_sum]
  refine Nat.add_lt_add_right ?_ _
  have hlow := sum_lt_mul_pow_lt n hc m
  calc (∑ j : Fin J with j < m, c j * (n + 1) ^ (j : ℕ)) + c m * (n + 1) ^ (m : ℕ)
      < (n + 1) ^ (m : ℕ) + c m * (n + 1) ^ (m : ℕ) := Nat.add_lt_add_right hlow _
    _ = (c m + 1) * (n + 1) ^ (m : ℕ) := by ring
    _ ≤ c'' m * (n + 1) ^ (m : ℕ) := Nat.mul_le_mul_right _ hm
    _ ≤ (∑ j : Fin J with j < m, c'' j * (n + 1) ^ (j : ℕ)) + c'' m * (n + 1) ^ (m : ℕ) :=
      Nat.le_add_left _ _

/-- `countVectorCode n` is injective on `{c : Fin J → ℕ | ∀ j : Fin J, c j ≤ n}`. -/
theorem injOn_countVectorCode_Iic (J n : ℕ) :
    Set.InjOn (countVectorCode n) {c : Fin J → ℕ | ∀ j : Fin J, c j ≤ n} := by
  intro c₁ hc₁ c₂ hc₂ hcode; by_contra hne
  have hdiff_ne : (Finset.univ.filter fun j : Fin J ↦ c₁ j ≠ c₂ j).Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j : Fin J, c₁ j ≠ c₂ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let S := Finset.univ.filter fun j : Fin J ↦ c₁ j ≠ c₂ j
  let m : Fin J := S.max' hdiff_ne
  have hm_ne : c₁ m ≠ c₂ m := (Finset.mem_filter.mp (Finset.max'_mem S hdiff_ne)).2
  have hhigh : ∀ j : Fin J, m < j → c₁ j = c₂ j := fun j hj ↦ by
    by_contra hj_ne
    exact not_le_of_gt hj (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · exact (countVectorCode_lt_of_lt_highest hc₁ m hlt fun j hj ↦ (hhigh j hj).symm).ne hcode
  · exact (countVectorCode_lt_of_lt_highest hc₂ m hgt hhigh).ne hcode.symm

/-- **One-to-one correspondence between `countVectorSet J n` and `countCodeSet J n`**:
`countVectorCode n` is injective on `countVectorSet J n`. -/
theorem injOn_countVectorCode_countVectorSet (J n : ℕ) :
    Set.InjOn (countVectorCode n) (countVectorSet J n) :=
  (injOn_countVectorCode_Iic J n).mono fun _ hc ↦ le_of_mem_countVectorSet hc

end CountVectors

/-! ### Enumeration of base-$(n + 1)$ count-vector codes (`lem:techniques.enumeration`) -/

section EnumerationLemma

variable {J n : ℕ}

/-- Initial count vector of Algorithm 1 concentrating all `n` counts on coordinate `0`. -/
def minCountVector (J n : ℕ) : Fin J → ℕ :=
  fun j : Fin J ↦ if j.val = 0 then n else 0

/-- Definitional unfolding of `minCountVector`. -/
lemma minCountVector_def (J n : ℕ) :
    minCountVector J n = fun j : Fin J ↦ if j.val = 0 then n else 0 := rfl

/-- Pointwise evaluation of `minCountVector J n` at `j : Fin J`. -/
@[simp, grind =]
theorem minCountVector_apply (J n : ℕ) (j : Fin J) :
    minCountVector J n j = if j.val = 0 then n else 0 := rfl

/-- When `0 < J`, `minCountVector J n` belongs to `countVectorSet J n`. -/
theorem minCountVector_mem_countVectorSet (hJ : 0 < J) (n : ℕ) :
    minCountVector J n ∈ countVectorSet J n := by
  rw [mem_countVectorSet_iff]
  let jMin : Fin J := ⟨0, hJ⟩
  rw [Finset.sum_eq_single jMin
    (fun j _ hj ↦ by simp [show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]) (by simp [jMin])]
  simp [jMin]

/-- When `0 < J`, the base-$(n + 1)$ code of `minCountVector J n` is `n`. -/
@[simp]
theorem countVectorCode_minCountVector (hJ : 0 < J) (n : ℕ) :
    countVectorCode n (minCountVector J n) = n := by
  rw [countVectorCode_def]
  let jMin : Fin J := ⟨0, hJ⟩
  rw [Finset.sum_eq_single jMin
    (fun j _ hj ↦ by simp [show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]) (by simp [jMin])]
  simp [jMin]

/-- For any `c ∈ countVectorSet J n`, `n ≤ countVectorCode n c`. -/
theorem min_le_countVectorCode {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n) :
    n ≤ countVectorCode n c := by
  rw [countVectorCode_def]
  calc n = ∑ j : Fin J, c j := (mem_countVectorSet_iff.mp hc).symm
    _ ≤ ∑ j : Fin J, c j * (n + 1) ^ (j : ℕ) :=
      Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_right (c j) (pow_pos (Nat.succ_pos n) _)

/-- When `0 < J`, `n` is the least element of `countCodeSet J n`. -/
theorem isLeast_countCodeSet (hJ : 0 < J) (n : ℕ) :
    IsLeast (countCodeSet J n) n := by
  refine ⟨⟨minCountVector J n, minCountVector_mem_countVectorSet hJ n,
    countVectorCode_minCountVector hJ n⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩; exact min_le_countVectorCode hc

/-- Count vector concentrating all `n` counts on the last coordinate `J - 1`. -/
def maxCountVector (J n : ℕ) : Fin J → ℕ :=
  fun j : Fin J ↦ if j.val = J - 1 then n else 0

/-- Definitional unfolding of `maxCountVector`. -/
lemma maxCountVector_def (J n : ℕ) :
    maxCountVector J n = fun j : Fin J ↦ if j.val = J - 1 then n else 0 := rfl

/-- Pointwise evaluation of `maxCountVector J n` at `j : Fin J`. -/
@[simp, grind =]
theorem maxCountVector_apply (J n : ℕ) (j : Fin J) :
    maxCountVector J n j = if j.val = J - 1 then n else 0 := rfl

/-- When `0 < J`, `maxCountVector J n` belongs to `countVectorSet J n`. -/
theorem maxCountVector_mem_countVectorSet (hJ : 0 < J) (n : ℕ) :
    maxCountVector J n ∈ countVectorSet J n := by
  rw [mem_countVectorSet_iff]
  let jMax : Fin J := ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩
  rw [Finset.sum_eq_single jMax
    (fun j _ hj ↦ by simp [show j.val ≠ J - 1 from fun h ↦ hj (Fin.ext h)]) (by simp [jMax])]
  simp [jMax]

/-- When `0 < J`, the base-$(n + 1)$ code of `maxCountVector J n` is `n * (n + 1) ^ (J - 1)`. -/
@[simp]
theorem countVectorCode_maxCountVector (hJ : 0 < J) (n : ℕ) :
    countVectorCode n (maxCountVector J n) = n * (n + 1) ^ (J - 1) := by
  rw [countVectorCode_def]
  let jMax : Fin J := ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩
  rw [Finset.sum_eq_single jMax
    (fun j _ hj ↦ by simp [show j.val ≠ J - 1 from fun h ↦ hj (Fin.ext h)]) (by simp [jMax])]
  simp [jMax]

/-- For any `c ∈ countVectorSet J n`, `countVectorCode n c ≤ n * (n + 1) ^ (J - 1)`. -/
theorem countVectorCode_le_max {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n) :
    countVectorCode n c ≤ n * (n + 1) ^ (J - 1) := by
  rw [countVectorCode_def]
  calc ∑ j : Fin J, c j * (n + 1) ^ (j : ℕ)
      ≤ ∑ j : Fin J, c j * (n + 1) ^ (J - 1) :=
        Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_sub_one_of_lt j.isLt))
    _ = (∑ j : Fin J, c j) * (n + 1) ^ (J - 1) := (Finset.sum_mul _ _ _).symm
    _ = n * (n + 1) ^ (J - 1) := by rw [mem_countVectorSet_iff.mp hc]

/-- When `0 < J`, `n * (n + 1) ^ (J - 1)` is the greatest element of `countCodeSet J n`. -/
theorem isGreatest_countCodeSet (hJ : 0 < J) (n : ℕ) :
    IsGreatest (countCodeSet J n) (n * (n + 1) ^ (J - 1)) := by
  refine ⟨⟨maxCountVector J n, maxCountVector_mem_countVectorSet hJ n,
    countVectorCode_maxCountVector hJ n⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩; exact countVectorCode_le_max hc

/-- Successor count vector constructed in lines 82–87 of Algorithm 1 and Lemma 5 from a count
vector `c : Fin J → ℕ` and the least positive-count index `l : Fin J` satisfying
`hl : l.val + 1 < J`: coordinate `0` is set to `c l - 1`, coordinates `1 ≤ j ≤ l` are `0`,
coordinate `l + 1` is set to `c (l + 1) + 1`, and coordinates `j ≥ l + 2` are unchanged. -/
def nextCountVector {J : ℕ} (c : Fin J → ℕ) (l : Fin J) (hl : l.val + 1 < J) : Fin J → ℕ :=
  fun j : Fin J ↦
    if j.val = 0 then c l - 1
    else if j.val = l.val + 1 then c ⟨l.val + 1, hl⟩ + 1
    else if l.val + 2 ≤ j.val then c j else 0

/-- Definitional unfolding of `nextCountVector`. -/
lemma nextCountVector_def {J : ℕ} (c : Fin J → ℕ) (l : Fin J) (hl : l.val + 1 < J) :
    nextCountVector c l hl = fun j : Fin J ↦
      if j.val = 0 then c l - 1
      else if j.val = l.val + 1 then c ⟨l.val + 1, hl⟩ + 1
      else if l.val + 2 ≤ j.val then c j else 0 := rfl

/-- Pointwise evaluation of `nextCountVector c l hl` at `j : Fin J`. -/
@[simp, grind =]
theorem nextCountVector_apply {J : ℕ} (c : Fin J → ℕ) (l : Fin J) (hl : l.val + 1 < J)
    (j : Fin J) :
    nextCountVector c l hl j =
      if j.val = 0 then c l - 1
      else if j.val = l.val + 1 then c ⟨l.val + 1, hl⟩ + 1
      else if l.val + 2 ≤ j.val then c j else 0 := rfl

/-- Base-$(n + 1)$ integer code
$v' = (c_l - 1) + (c_{l + 1} + 1)(n + 1)^{l + 1} + \sum_{l + 2 \le j < J} c_j (n + 1)^j$
of the successor count vector `nextCountVector c l hl`. -/
def nextCountCode (n : ℕ) {J : ℕ} (c : Fin J → ℕ) (l : Fin J) (hl : l.val + 1 < J) : ℕ :=
  (c l - 1) + (c ⟨l.val + 1, hl⟩ + 1) * (n + 1) ^ (l.val + 1) +
    ∑ j : Fin J with l.val + 2 ≤ j.val, c j * (n + 1) ^ (j : ℕ)

/-- Definitional unfolding of `nextCountCode`. -/
lemma nextCountCode_def (n : ℕ) {J : ℕ} (c : Fin J → ℕ) (l : Fin J) (hl : l.val + 1 < J) :
    nextCountCode n c l hl =
      (c l - 1) + (c ⟨l.val + 1, hl⟩ + 1) * (n + 1) ^ (l.val + 1) +
        ∑ j : Fin J with l.val + 2 ≤ j.val, c j * (n + 1) ^ (j : ℕ) := rfl

private lemma sum_nextCountVector_mul {J : ℕ} (c : Fin J → ℕ) (l : Fin J) (hl : l.val + 1 < J)
    (w : ℕ → ℕ) :
    (∑ j : Fin J, nextCountVector c l hl j * w (j : ℕ)) =
      (c l - 1) * w 0 + (c ⟨l.val + 1, hl⟩ + 1) * w (l.val + 1) +
        ∑ j : Fin J with l.val + 2 ≤ j.val, c j * w (j : ℕ) := by
  let j0 : Fin J := ⟨0, Nat.zero_lt_of_lt hl⟩
  let j1 : Fin J := ⟨l.val + 1, hl⟩
  have h1 : (∑ j : Fin J, nextCountVector c l hl j * w (j : ℕ)) =
      (∑ j : Fin J with j.val ≤ l.val + 1, nextCountVector c l hl j * w (j : ℕ)) +
        ∑ j : Fin J with l.val + 2 ≤ j.val, nextCountVector c l hl j * w (j : ℕ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin J ↦ j.val ≤ l.val + 1)]
    congr 1; refine Finset.sum_congr (by ext j; simp; omega) fun _ _ ↦ rfl
  rw [h1]
  have hhigh : (∑ j : Fin J with l.val + 2 ≤ j.val, nextCountVector c l hl j * w (j : ℕ)) =
      ∑ j : Fin J with l.val + 2 ≤ j.val, c j * w (j : ℕ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ l.val + 1 := by omega
    rw [nextCountVector_apply, ite_eq_right hj0, ite_eq_right hj1, ite_eq_left hj.2]
  rw [hhigh]; congr 1
  have hlow_set : (Finset.univ.filter fun j : Fin J ↦ j.val ≤ l.val + 1) =
      insert j0 (insert j1 (Finset.univ.filter fun j : Fin J ↦ 0 < j.val ∧ j.val ≤ l.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, j0, j1]; omega
  have hj0_not : j0 ∉ insert j1 (Finset.univ.filter fun j : Fin J ↦ 0 < j.val ∧ j.val ≤ l.val) := by
    simp [Fin.ext_iff, j0, j1]
  have hj1_not : j1 ∉ (Finset.univ.filter fun j : Fin J ↦ 0 < j.val ∧ j.val ≤ l.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, j1]; omega
  rw [hlow_set, Finset.sum_insert hj0_not, Finset.sum_insert hj1_not]
  have hmid : (∑ j : Fin J with 0 < j.val ∧ j.val ≤ l.val,
      nextCountVector c l hl j * w (j : ℕ)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hj0 : j.val ≠ 0 := by omega
    have hj1 : j.val ≠ l.val + 1 := by omega
    have hj2 : ¬ (l.val + 2 ≤ j.val) := by omega
    rw [nextCountVector_apply, ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hj2, zero_mul]
  rw [hmid, add_zero]
  have hj0_val : nextCountVector c l hl j0 * w (j0 : ℕ) = (c l - 1) * w 0 := by
    simp [nextCountVector_apply, j0]
  have hj1_val :
      nextCountVector c l hl j1 * w (j1 : ℕ) = (c ⟨l.val + 1, hl⟩ + 1) * w (l.val + 1) := by
    simp [nextCountVector_apply, j1]
  rw [hj0_val, hj1_val]

/-- The base-$(n + 1)$ integer code of `nextCountVector c l hl` equals `nextCountCode n c l hl`. -/
theorem countVectorCode_nextCountVector (n : ℕ) (c : Fin J → ℕ) (l : Fin J)
    (hl : l.val + 1 < J) :
    countVectorCode n (nextCountVector c l hl) = nextCountCode n c l hl := by
  rw [countVectorCode_def, sum_nextCountVector_mul c l hl (fun k ↦ (n + 1) ^ k), pow_zero, mul_one,
    nextCountCode_def]

/-- When `c ∈ countVectorSet J n`, `0 < c l`, and `c j = 0` for all `j < l`, the successor vector
`nextCountVector c l hl` belongs to `countVectorSet J n`. -/
theorem nextCountVector_mem_countVectorSet {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n)
    {l : Fin J} (hl : l.val + 1 < J) (hcl : 0 < c l) (hmin : ∀ j : Fin J, j < l → c j = 0) :
    nextCountVector c l hl ∈ countVectorSet J n := by
  rw [mem_countVectorSet_iff] at hc ⊢
  have hsum1 := sum_nextCountVector_mul c l hl (fun _ ↦ 1)
  simp only [mul_one] at hsum1; rw [hsum1, ← hc]
  have h1 : (∑ j : Fin J, c j) =
      (∑ j : Fin J with j.val ≤ l.val + 1, c j) + ∑ j : Fin J with l.val + 2 ≤ j.val, c j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin J ↦ j.val ≤ l.val + 1)]
    congr 1; refine Finset.sum_congr (by ext j; simp; omega) fun _ _ ↦ rfl
  rw [h1]; congr 1
  let j1 : Fin J := ⟨l.val + 1, hl⟩
  have hlow_set : (Finset.univ.filter fun j : Fin J ↦ j.val ≤ l.val + 1) =
      insert l (insert j1 (Finset.univ.filter fun j : Fin J ↦ j < l)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.lt_def, j1]; omega
  have hl_not : l ∉ insert j1 (Finset.univ.filter fun j : Fin J ↦ j < l) := by
    simp [Fin.ext_iff, j1]
  have hj1_not : j1 ∉ (Finset.univ.filter fun j : Fin J ↦ j < l) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, j1]; omega
  rw [hlow_set, Finset.sum_insert hl_not, Finset.sum_insert hj1_not,
    Finset.sum_eq_zero fun j hj ↦ hmin j (Finset.mem_filter.mp hj).2, add_zero]
  dsimp only [j1]; omega

/-- When `c ∈ countVectorSet J n`, `0 < c l`, and `c j = 0` for all `j < l`,
`nextCountCode n c l hl` belongs to `countCodeSet J n`. -/
theorem nextCountCode_mem_countCodeSet {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n)
    {l : Fin J} (hl : l.val + 1 < J) (hcl : 0 < c l) (hmin : ∀ j : Fin J, j < l → c j = 0) :
    nextCountCode n c l hl ∈ countCodeSet J n :=
  ⟨nextCountVector c l hl, nextCountVector_mem_countVectorSet hc hl hcl hmin,
    countVectorCode_nextCountVector n c l hl⟩

/-- For any `c ∈ countVectorSet J n`, `l : Fin J`, and `hl : l.val + 1 < J`,
`countVectorCode n c < nextCountCode n c l hl`. -/
theorem countVectorCode_lt_nextCountCode {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n)
    (l : Fin J) (hl : l.val + 1 < J) :
    countVectorCode n c < nextCountCode n c l hl := by
  rw [← countVectorCode_nextCountVector]
  let m : Fin J := ⟨l.val + 1, hl⟩
  refine countVectorCode_lt_of_lt_highest (le_of_mem_countVectorSet hc) m
    (by simp [nextCountVector_apply, m]) fun j hj ↦ ?_
  have hj_lt : l.val + 1 < j.val := hj
  have hj0 : j.val ≠ 0 := by omega
  have hj1 : j.val ≠ l.val + 1 := by omega
  have hj2 : l.val + 2 ≤ j.val := by omega
  rw [nextCountVector_apply, ite_eq_right hj0, ite_eq_right hj1, ite_eq_left hj2]

/-- **Prefix sum equality for count vectors agreeing above index `m`** (`e:techniques.equalsums`):
if `c, c'' ∈ countVectorSet J n` satisfy `c'' j = c j` for all `j > m`, then
`∑ j : Fin J with j ≤ m, c'' j = ∑ j : Fin J with j ≤ m, c j`. -/
theorem sum_le_eq_of_mem_countVectorSet_of_eq_gt {c c'' : Fin J → ℕ}
    (hc : c ∈ countVectorSet J n) (hc'' : c'' ∈ countVectorSet J n) (m : Fin J)
    (hhigh : ∀ j : Fin J, m < j → c'' j = c j) :
    (∑ j : Fin J with j ≤ m, c'' j) = ∑ j : Fin J with j ≤ m, c j := by
  have hsplit : ∀ f : Fin J → ℕ,
      (∑ j : Fin J, f j) = (∑ j : Fin J with j ≤ m, f j) + ∑ j : Fin J with m < j, f j := fun f ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin J ↦ j ≤ m)]
    congr 1; refine Finset.sum_congr (by ext j; simp [not_le]) fun _ _ ↦ rfl
  have hgt_eq : (∑ j : Fin J with m < j, c'' j) = ∑ j : Fin J with m < j, c j :=
    Finset.sum_congr rfl fun j hj ↦ hhigh j (Finset.mem_filter.mp hj).2
  have hsum_eq : (∑ j : Fin J, c'' j) = ∑ j : Fin J, c j := by
    rw [mem_countVectorSet_iff.mp hc'', mem_countVectorSet_iff.mp hc]
  rw [hsplit c'', hsplit c, hgt_eq] at hsum_eq
  exact Nat.add_right_cancel hsum_eq

/-- **Lower bound on `countVectorCode` by splitting at index `m`** (`e:techniques.numbersums`):
for any `c'' : Fin J → ℕ` and `m : Fin J`,
`(∑ j : Fin J with j < m, c'' j) + (∑ j : Fin J with m ≤ j, c'' j * (n + 1) ^ (j : ℕ)) ≤
countVectorCode n c''`. -/
theorem sum_lt_add_sum_ge_mul_pow_le_countVectorCode (n : ℕ) (c'' : Fin J → ℕ) (m : Fin J) :
    (∑ j : Fin J with j < m, c'' j) +
      (∑ j : Fin J with m ≤ j, c'' j * (n + 1) ^ (j : ℕ)) ≤ countVectorCode n c'' := by
  rw [countVectorCode_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin J ↦ j < m)]
  have hfilter : (Finset.univ.filter fun j : Fin J ↦ ¬ j < m) =
      Finset.univ.filter fun j : Fin J ↦ m ≤ j := by ext j; simp [not_lt]
  rw [hfilter]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
  simpa using Nat.mul_le_mul_left (c'' j) (Nat.one_le_pow (j : ℕ) (n + 1) (Nat.succ_pos n))

/-- Every `v'' ∈ countCodeSet J n` strictly greater than `countVectorCode n c` is at least
`nextCountCode n c l hl`, where `l` is the least index with `0 < c l`. -/
theorem nextCountCode_le_of_countVectorCode_lt {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n)
    {l : Fin J} (hl : l.val + 1 < J) (hcl : 0 < c l) (hmin : ∀ j : Fin J, j < l → c j = 0)
    {v'' : ℕ} (hv'' : v'' ∈ countCodeSet J n) (hlt : countVectorCode n c < v'') :
    nextCountCode n c l hl ≤ v'' := by
  rcases hv'' with ⟨c'', hc'', rfl⟩
  have hdiff_ne : (Finset.univ.filter fun j : Fin J ↦ c'' j ≠ c j).Nonempty := by
    obtain ⟨j, hj⟩ : ∃ j : Fin J, c'' j ≠ c j := by
      by_contra hall; push Not at hall
      exact hlt.ne (congrArg (countVectorCode n) (funext hall).symm)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let S := Finset.univ.filter fun j : Fin J ↦ c'' j ≠ c j
  let m : Fin J := S.max' hdiff_ne
  have hm_ne : c'' m ≠ c m := (Finset.mem_filter.mp (Finset.max'_mem S hdiff_ne)).2
  have hhigh : ∀ j : Fin J, m < j → c'' j = c j := fun j hj ↦ by
    by_contra hj_ne
    exact not_le_of_gt hj (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
  have hm_gt : c m < c'' m := by
    rcases lt_or_gt_of_ne hm_ne with hlt_m | hgt_m
    · exact False.elim ((countVectorCode_lt_of_lt_highest (le_of_mem_countVectorSet hc'') m hlt_m
        fun j hj ↦ (hhigh j hj).symm).not_gt hlt)
    · exact hgt_m
  have heq_sums := sum_le_eq_of_mem_countVectorSet_of_eq_gt hc hc'' m hhigh
  have hinsert_le : (Finset.univ.filter fun j : Fin J ↦ j ≤ m) =
      insert m (Finset.univ.filter fun j : Fin J ↦ j < m) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_lt_or_eq.trans or_comm
  have hsum_split : ∀ f : Fin J → ℕ,
      (∑ j : Fin J with j ≤ m, f j) = (∑ j : Fin J with j < m, f j) + f m := fun f ↦ by
    rw [hinsert_le, Finset.sum_insert (by simp), add_comm]
  rw [hsum_split c'', hsum_split c] at heq_sums
  have hsum_lt_pos : 0 < ∑ j : Fin J with j < m, c j := by omega
  obtain ⟨j₀, hj₀_mem, hj₀_pos⟩ := Finset.sum_pos_iff.mp hsum_lt_pos
  have hj₀_lt_m : j₀ < m := (Finset.mem_filter.mp hj₀_mem).2
  have hl_le_j₀ : l ≤ j₀ := by
    by_contra hlt_l; push Not at hlt_l; exact hj₀_pos.ne' (hmin j₀ hlt_l)
  have hl_lt_m : l < m := lt_of_le_of_lt hl_le_j₀ hj₀_lt_m
  have hl1_le_m : l.val + 1 ≤ m.val := hl_lt_m
  by_cases hcase : m.val = l.val + 1 ∧ c'' m = c m + 1
  · rcases hcase with ⟨hm_val, hcm_val⟩
    have hm_eq : m = ⟨l.val + 1, hl⟩ := Fin.ext hm_val
    have hsum_c_lt_m : (∑ j : Fin J with j < m, c j) = c l := by
      rw [Finset.sum_eq_single l]
      · intro j hj hjl
        rw [Finset.mem_filter] at hj
        have hjl_lt : j < l := by
          rw [Fin.lt_def] at hj ⊢; have : j.val ≠ l.val := fun h ↦ hjl (Fin.ext h); omega
        exact hmin j hjl_lt
      · exact fun hl_not ↦
          False.elim (hl_not (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl_lt_m⟩))
    have hsum_c''_lt_m : (∑ j : Fin J with j < m, c'' j) = c l - 1 := by
      rw [hsum_c_lt_m, hcm_val] at heq_sums; omega
    have hge_split : (Finset.univ.filter fun j : Fin J ↦ m ≤ j) =
        insert m (Finset.univ.filter fun j : Fin J ↦ l.val + 2 ≤ j.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff]; omega
    have hm_not_ge2 : m ∉ Finset.univ.filter (fun j : Fin J ↦ l.val + 2 ≤ j.val) := by
      simp [hm_val]
    have hsum_c''_ge_m : (∑ j : Fin J with m ≤ j, c'' j * (n + 1) ^ (j : ℕ)) =
        (c ⟨l.val + 1, hl⟩ + 1) * (n + 1) ^ (l.val + 1) +
          ∑ j : Fin J with l.val + 2 ≤ j.val, c j * (n + 1) ^ (j : ℕ) := by
      rw [hge_split, Finset.sum_insert hm_not_ge2]; congr 1
      · rw [hcm_val, hm_eq]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        exact congrArg (· * (n + 1) ^ (j : ℕ)) (hhigh j (by rw [Fin.lt_def]; omega))
    calc nextCountCode n c l hl
        = (∑ j : Fin J with j < m, c'' j) +
            (∑ j : Fin J with m ≤ j, c'' j * (n + 1) ^ (j : ℕ)) := by
          rw [nextCountCode_def, hsum_c''_lt_m, hsum_c''_ge_m, add_assoc]
      _ ≤ countVectorCode n c'' := sum_lt_add_sum_ge_mul_pow_le_countVectorCode n c'' m
  · rw [← countVectorCode_nextCountVector]
    let c' := nextCountVector c l hl
    have hc' : c' ∈ countVectorSet J n := nextCountVector_mem_countVectorSet hc hl hcl hmin
    refine (countVectorCode_lt_of_lt_highest (le_of_mem_countVectorSet hc') m ?_ ?_).le
    · by_cases hm_val : m.val = l.val + 1
      · have hcm_ne : c'' m ≠ c m + 1 := fun h ↦ hcase ⟨hm_val, h⟩
        have hm_eq : m = ⟨l.val + 1, hl⟩ := Fin.ext hm_val
        have hm0 : m.val ≠ 0 := by omega
        have hc'm : c' m = c m + 1 := by
          change nextCountVector c l hl m = c m + 1
          rw [nextCountVector_apply, ite_eq_right hm0, ite_eq_left hm_val, ← hm_eq]
        omega
      · have hm_ge2 : l.val + 2 ≤ m.val := by omega
        have hm0 : m.val ≠ 0 := by omega
        have hc'm : c' m = c m := by
          change nextCountVector c l hl m = c m
          rw [nextCountVector_apply, ite_eq_right hm0, ite_eq_right hm_val, ite_eq_left hm_ge2]
        omega
    · intro j hj
      have hj_lt : m.val < j.val := hj
      have hj0 : j.val ≠ 0 := by omega
      have hj1 : j.val ≠ l.val + 1 := by omega
      have hj2 : l.val + 2 ≤ j.val := by omega
      have hc'j : c' j = c j := by
        change nextCountVector c l hl j = c j
        rw [nextCountVector_apply, ite_eq_right hj0, ite_eq_right hj1, ite_eq_left hj2]
      rw [hc'j]; exact hhigh j hj

/-- **Successor code property (`lem:techniques.enumeration`)**: when `c ∈ countVectorSet J n`,
`l : Fin J` is the least index with `0 < c l`, and `hl : l.val + 1 < J`,
`nextCountCode n c l hl` is the least element of `countCodeSet J n` strictly greater than
`countVectorCode n c`. -/
theorem isLeast_countCodeSet_gt_nextCountCode {c : Fin J → ℕ} (hc : c ∈ countVectorSet J n)
    {l : Fin J} (hl : l.val + 1 < J) (hcl : 0 < c l) (hmin : ∀ j : Fin J, j < l → c j = 0) :
    IsLeast {w ∈ countCodeSet J n | countVectorCode n c < w} (nextCountCode n c l hl) :=
  ⟨⟨nextCountCode_mem_countCodeSet hc hl hcl hmin, countVectorCode_lt_nextCountCode hc l hl⟩,
    fun _ ⟨hw, hlt⟩ ↦ nextCountCode_le_of_countVectorCode_lt hc hl hcl hmin hw hlt⟩

/-- **Existence of the successor code in `countCodeSet J n` (`lem:techniques.enumeration`)**:
if `0 < n`, `c ∈ countVectorSet J n`, and `countVectorCode n c` is not the greatest element of
`countCodeSet J n`, then there exists a least index `l : Fin J` with `0 < c l`, this index
satisfies `hl : l.val + 1 < J`, and `nextCountCode n c l hl` is the least element of
`countCodeSet J n` strictly greater than `countVectorCode n c`. -/
theorem exists_isLeast_countCodeSet_gt (hn : 0 < n) {c : Fin J → ℕ}
    (hc : c ∈ countVectorSet J n)
    (hnotmax : ∃ v'' ∈ countCodeSet J n, countVectorCode n c < v'') :
    ∃ (l : Fin J) (hl : l.val + 1 < J),
      0 < c l ∧ (∀ j : Fin J, j < l → c j = 0) ∧
        IsLeast {w ∈ countCodeSet J n | countVectorCode n c < w} (nextCountCode n c l hl) := by
  have hpos_ne : (Finset.univ.filter fun j : Fin J ↦ 0 < c j).Nonempty := by
    have hsum_pos : 0 < ∑ j : Fin J, c j := by rw [mem_countVectorSet_iff.mp hc]; exact hn
    obtain ⟨j, _, hj⟩ := Finset.sum_pos_iff.mp hsum_pos
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let S := Finset.univ.filter fun j : Fin J ↦ 0 < c j
  let l : Fin J := S.min' hpos_ne
  have hcl : 0 < c l := (Finset.mem_filter.mp (Finset.min'_mem S hpos_ne)).2
  have hmin : ∀ j : Fin J, j < l → c j = 0 := fun j hj ↦ by
    by_contra hj_ne
    exact not_le_of_gt hj (Finset.min'_le S j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hj_ne⟩))
  have hJ : 0 < J := Nat.zero_lt_of_lt l.isLt
  have hl_lt : l.val + 1 < J := by
    by_contra hge
    have hl_eq : l.val = J - 1 := by have := l.isLt; omega
    have hc_eq_max : c = maxCountVector J n := by
      funext j
      by_cases hjl : j = l
      · subst hjl
        have hsum := mem_countVectorSet_iff.mp hc
        rw [Finset.sum_eq_single l] at hsum
        · simp [hl_eq, hsum]
        · intro j' _ hj'
          have : j'.val ≠ l.val := fun h ↦ hj' (Fin.ext h)
          have := j'.isLt
          exact hmin j' (by rw [Fin.lt_def]; omega)
        · exact fun hl_not ↦ False.elim (hl_not (Finset.mem_univ l))
      · have hj_lt : j < l := by
          rw [Fin.lt_def]; have : j.val ≠ l.val := fun h ↦ hjl (Fin.ext h); have := j.isLt; omega
        have hj_ne_max : j.val ≠ J - 1 := by rw [Fin.lt_def] at hj_lt; omega
        simp [hmin j hj_lt, hj_ne_max]
    rcases hnotmax with ⟨v'', hv'', hlt⟩
    rw [hc_eq_max, countVectorCode_maxCountVector hJ n] at hlt
    exact not_le_of_gt hlt ((isGreatest_countCodeSet hJ n).2 hv'')
  exact ⟨l, hl_lt, hcl, hmin, isLeast_countCodeSet_gt_nextCountCode hc hl_lt hcl hmin⟩

end EnumerationLemma

/-! ### Constructive Algorithm 1 traversal of `countVectorSet J n` -/

section Algorithm1Enumeration

variable {J n : ℕ}

private lemma eq_maxCountVector_of_last_eq (hJ : 0 < J) {c : Fin J → ℕ}
    (hc : c ∈ countVectorSet J n) (hlast : c ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩ = n) :
    c = maxCountVector J n := by
  let jMax : Fin J := ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩
  have hsum := mem_countVectorSet_iff.mp hc
  rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ jMax), hlast] at hsum
  have herase : ∑ j ∈ Finset.univ.erase jMax, c j = 0 := by omega
  have hzero : ∀ j ∈ Finset.univ.erase jMax, c j = 0 := Finset.sum_eq_zero_iff.mp herase
  funext j
  by_cases hj : j = jMax
  · subst hj; simp [maxCountVector_apply, jMax, hlast]
  · have hj_ne : j.val ≠ J - 1 := fun h ↦ hj (Fin.ext h)
    have hcj : c j = 0 := hzero j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    simp [maxCountVector_apply, hj_ne, hcj]

/-- Recursive `while`-loop enumeration of Algorithm 1 starting from an arbitrary count vector
`c ∈ countVectorSet J n`, advancing via `nextCountVector` while `c (J - 1) < n` and terminating
with `[c]` when `c (J - 1) = n`. -/
def algorithm1CountListFrom (hJ : 0 < J) (n : ℕ) (c : Fin J → ℕ)
    (hc : c ∈ countVectorSet J n) : List (Fin J → ℕ) :=
  if hlast : c ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩ < n then
    let S := Finset.univ.filter fun j : Fin J ↦ 0 < c j
    let hne : S.Nonempty := by
      have hsum_pos : 0 < ∑ j : Fin J, c j := by rw [mem_countVectorSet_iff.mp hc]; omega
      obtain ⟨j, _, hj⟩ := Finset.sum_pos_iff.mp hsum_pos
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let l : Fin J := S.min' hne
    let hl : l.val + 1 < J := by
      let jMax : Fin J := ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩
      have hsum := mem_countVectorSet_iff.mp hc
      rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ jMax)] at hsum
      have herase_pos : 0 < ∑ j ∈ Finset.univ.erase jMax, c j := by
        dsimp only [jMax] at hsum ⊢; omega
      obtain ⟨j, hj_mem, hj_pos⟩ := Finset.sum_pos_iff.mp herase_pos
      have hj_ne : j ≠ jMax := (Finset.mem_erase.mp hj_mem).1
      have hl_le : l ≤ j :=
        Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩)
      have hj_lt : j.val < J - 1 := by
        have : j.val ≠ J - 1 := fun h ↦ hj_ne (Fin.ext h)
        have := j.isLt
        omega
      have hl_le_val : l.val ≤ j.val := hl_le
      omega
    let hcl : 0 < c l := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    let hmin : ∀ j : Fin J, j < l → c j = 0 := fun j hj ↦ by
      by_contra hj_ne
      exact not_le_of_gt hj (Finset.min'_le S j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hj_ne⟩))
    let c' := nextCountVector c l hl
    let hc' : c' ∈ countVectorSet J n := nextCountVector_mem_countVectorSet hc hl hcl hmin
    c :: algorithm1CountListFrom hJ n c' hc'
  else
    [c]
termination_by n * (n + 1) ^ (J - 1) - countVectorCode n c
decreasing_by
  have hlt : countVectorCode n c < countVectorCode n (nextCountVector c l hl) := by
    rw [countVectorCode_nextCountVector]
    exact countVectorCode_lt_nextCountCode hc l hl
  have hle : countVectorCode n (nextCountVector c l hl) ≤ n * (n + 1) ^ (J - 1) :=
    countVectorCode_le_max hc'
  dsimp only [l, S] at hlt hle
  omega

/-- Constructive enumeration of all count vectors in `countVectorSet J n` produced by Algorithm 1:
starts at `minCountVector J n = (n, 0, ..., 0)` and repeatedly applies `nextCountVector` until
reaching `maxCountVector J n = (0, ..., 0, n)`. -/
def algorithm1CountList (hJ : 0 < J) (n : ℕ) : List (Fin J → ℕ) :=
  algorithm1CountListFrom hJ n (minCountVector J n) (minCountVector_mem_countVectorSet hJ n)

private lemma mem_algorithm1CountListFrom_iff (hJ : 0 < J) (n : ℕ) :
    ∀ (c : Fin J → ℕ) (hc : c ∈ countVectorSet J n) (d : Fin J → ℕ),
      d ∈ algorithm1CountListFrom hJ n c hc ↔
        d ∈ countVectorSet J n ∧ countVectorCode n c ≤ countVectorCode n d := by
  intro c hc d
  rw [algorithm1CountListFrom]
  split_ifs with hlast
  · set S := Finset.univ.filter fun j : Fin J ↦ 0 < c j
    have hne : S.Nonempty := by
      have hsum_pos : 0 < ∑ j : Fin J, c j := by rw [mem_countVectorSet_iff.mp hc]; omega
      obtain ⟨j, _, hj⟩ := Finset.sum_pos_iff.mp hsum_pos
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    set l : Fin J := S.min' hne
    have hl : l.val + 1 < J := by
      let jMax : Fin J := ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩
      have hsum := mem_countVectorSet_iff.mp hc
      rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ jMax)] at hsum
      have herase_pos : 0 < ∑ j ∈ Finset.univ.erase jMax, c j := by
        dsimp only [jMax] at hsum ⊢; omega
      obtain ⟨j, hj_mem, hj_pos⟩ := Finset.sum_pos_iff.mp herase_pos
      have hj_ne : j ≠ jMax := (Finset.mem_erase.mp hj_mem).1
      have hl_le : l ≤ j :=
        Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩)
      have hj_lt : j.val < J - 1 := by
        have : j.val ≠ J - 1 := fun h ↦ hj_ne (Fin.ext h)
        have := j.isLt
        omega
      have hl_le_val : l.val ≤ j.val := hl_le
      omega
    have hcl : 0 < c l := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have hmin : ∀ j : Fin J, j < l → c j = 0 := fun j hj ↦ by
      by_contra hj_ne
      exact not_le_of_gt hj (Finset.min'_le S j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hj_ne⟩))
    set c' := nextCountVector c l hl
    have hc' : c' ∈ countVectorSet J n := nextCountVector_mem_countVectorSet hc hl hcl hmin
    have hlt : countVectorCode n c < countVectorCode n c' := by
      rw [countVectorCode_nextCountVector]
      exact countVectorCode_lt_nextCountCode hc l hl
    have ih := mem_algorithm1CountListFrom_iff hJ n c' hc' d
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨hd, hcode⟩)
      · exact ⟨hc, le_rfl⟩
      · exact ⟨hd, hlt.le.trans hcode⟩
    · rintro ⟨hd, hcode⟩
      rcases eq_or_lt_of_le hcode with heq | hgt
      · left
        exact (injOn_countVectorCode_countVectorSet J n hc hd heq).symm
      · right
        refine ⟨hd, ?_⟩
        rw [countVectorCode_nextCountVector]
        exact nextCountCode_le_of_countVectorCode_lt hc hl hcl hmin ⟨d, hd, rfl⟩ hgt
  · have hle_last : c ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩ ≤ n := le_of_mem_countVectorSet hc _
    have hlast_eq : c ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩ = n := by omega
    have hc_max : c = maxCountVector J n := eq_maxCountVector_of_last_eq hJ hc hlast_eq
    rw [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨hc, le_rfl⟩
    · rintro ⟨hd, hcode⟩
      have hd_le : countVectorCode n d ≤ countVectorCode n c := by
        rw [hc_max, countVectorCode_maxCountVector hJ n]
        exact countVectorCode_le_max hd
      have heq : countVectorCode n c = countVectorCode n d := le_antisymm hcode hd_le
      exact (injOn_countVectorCode_countVectorSet J n hc hd heq).symm
termination_by c _ _ => n * (n + 1) ^ (J - 1) - countVectorCode n c
decreasing_by
  have hle : countVectorCode n c' ≤ n * (n + 1) ^ (J - 1) := countVectorCode_le_max hc'
  dsimp only [c', l, S] at hlt hle
  omega

private lemma algorithm1CountListFrom_pairwise_lt (hJ : 0 < J) (n : ℕ) :
    ∀ (c : Fin J → ℕ) (hc : c ∈ countVectorSet J n),
      (algorithm1CountListFrom hJ n c hc).Pairwise
        (fun c₁ c₂ ↦ countVectorCode n c₁ < countVectorCode n c₂) := by
  intro c hc
  rw [algorithm1CountListFrom]
  split_ifs with hlast
  · set S := Finset.univ.filter fun j : Fin J ↦ 0 < c j
    have hne : S.Nonempty := by
      have hsum_pos : 0 < ∑ j : Fin J, c j := by rw [mem_countVectorSet_iff.mp hc]; omega
      obtain ⟨j, _, hj⟩ := Finset.sum_pos_iff.mp hsum_pos
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    set l : Fin J := S.min' hne
    have hl : l.val + 1 < J := by
      let jMax : Fin J := ⟨J - 1, Nat.sub_lt hJ Nat.one_pos⟩
      have hsum := mem_countVectorSet_iff.mp hc
      rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ jMax)] at hsum
      have herase_pos : 0 < ∑ j ∈ Finset.univ.erase jMax, c j := by
        dsimp only [jMax] at hsum ⊢; omega
      obtain ⟨j, hj_mem, hj_pos⟩ := Finset.sum_pos_iff.mp herase_pos
      have hj_ne : j ≠ jMax := (Finset.mem_erase.mp hj_mem).1
      have hl_le : l ≤ j :=
        Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩)
      have hj_lt : j.val < J - 1 := by
        have : j.val ≠ J - 1 := fun h ↦ hj_ne (Fin.ext h)
        have := j.isLt
        omega
      have hl_le_val : l.val ≤ j.val := hl_le
      omega
    have hcl : 0 < c l := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have hmin : ∀ j : Fin J, j < l → c j = 0 := fun j hj ↦ by
      by_contra hj_ne
      exact not_le_of_gt hj (Finset.min'_le S j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hj_ne⟩))
    set c' := nextCountVector c l hl
    have hc' : c' ∈ countVectorSet J n := nextCountVector_mem_countVectorSet hc hl hcl hmin
    have hlt : countVectorCode n c < countVectorCode n c' := by
      rw [countVectorCode_nextCountVector]
      exact countVectorCode_lt_nextCountCode hc l hl
    have ih := algorithm1CountListFrom_pairwise_lt hJ n c' hc'
    rw [List.pairwise_cons]
    refine ⟨fun d hd ↦ ?_, ih⟩
    have hd_spec := (mem_algorithm1CountListFrom_iff hJ n c' hc' d).mp hd
    exact lt_of_lt_of_le hlt hd_spec.2
  · simp
termination_by c _ => n * (n + 1) ^ (J - 1) - countVectorCode n c
decreasing_by
  have hle : countVectorCode n c' ≤ n * (n + 1) ^ (J - 1) := countVectorCode_le_max hc'
  dsimp only [c', l, S] at hlt hle
  omega

/-- **Strict ordering of Algorithm 1's enumeration**: `algorithm1CountList hJ n` enumerates
count vectors in strictly increasing order of their base-$(n + 1)$ integer codes. -/
theorem algorithm1CountList_pairwise_lt (hJ : 0 < J) (n : ℕ) :
    (algorithm1CountList hJ n).Pairwise
      (fun c₁ c₂ ↦ countVectorCode n c₁ < countVectorCode n c₂) :=
  algorithm1CountListFrom_pairwise_lt hJ n (minCountVector J n)
    (minCountVector_mem_countVectorSet hJ n)

/-- **No duplicates in Algorithm 1's enumeration**: every count vector appears at most once in
`algorithm1CountList hJ n`. -/
theorem algorithm1CountList_nodup (hJ : 0 < J) (n : ℕ) :
    (algorithm1CountList hJ n).Nodup :=
  (algorithm1CountList_pairwise_lt hJ n).imp fun hlt heq ↦ by rw [heq] at hlt; exact hlt.false

/-- **Completeness of Algorithm 1's enumeration**: `algorithm1CountList hJ n` contains precisely
the elements of `countVectorSet J n`. -/
@[simp]
theorem mem_algorithm1CountList_iff (hJ : 0 < J) (n : ℕ) {c : Fin J → ℕ} :
    c ∈ algorithm1CountList hJ n ↔ c ∈ countVectorSet J n := by
  rw [algorithm1CountList, mem_algorithm1CountListFrom_iff, countVectorCode_minCountVector hJ n]
  exact ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, min_le_countVectorCode hc⟩⟩

/-- Converting `algorithm1CountList hJ n` to a `Finset` yields `countVectorFinset J n`. -/
@[simp]
theorem toFinset_algorithm1CountList (hJ : 0 < J) (n : ℕ) :
    (algorithm1CountList hJ n).toFinset = countVectorFinset J n := by
  ext c
  simp [mem_algorithm1CountList_iff]

end Algorithm1Enumeration

end Papers.arxiv_2401_13202

end
