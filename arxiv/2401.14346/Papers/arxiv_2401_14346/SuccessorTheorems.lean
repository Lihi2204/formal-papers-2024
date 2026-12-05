module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Angelini, Michael S. Branicky,
   Giovanni Resta, N. J. A. Sloane, and David W. Wilson, "The Comma Sequence: A Simple Sequence
   With Bizarre Properties", arXiv:2401.14346, https://arxiv.org/abs/2401.14346. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14346.Basic

/-!
# Successor, Branch-Point, Predecessor, Root, Infinite-Path, and Base-2 Theorems

This module formalizes the structural classification theorems for sinks (landmines), branch-points,
in-degree-`0` vertices, ancestor roots, infinite child paths, and base-`2` sequences from
Sections 4, 5, and 8 of É. Angelini, M. S. Branicky, G. Resta, N. J. A. Sloane, and D. W. Wilson,
*The Comma Sequence: A Simple Sequence With Bizarre Properties* (`arXiv:2401.14346`), under
standard Lean axioms.

## Main declarations

- `landmineValue`, `digits_landmineValue`, `commaSuccessor?_eq_none_iff_exists_landmine`,
  `commaChildren_eq_empty_iff_exists_landmine`, `commaSuccessor?_two_ne_none`,
  `card_filter_commaSuccessor?_eq_none_Icc`: complete characterization and `m`-digit count `b - 2`
  of numbers with no comma-successor (or comma-child).
- `branchTwoDigitValue`, `branchMultiDigitValue`, `digits_branchMultiDigitValue`,
  `commaChildren_branchMultiDigitValue`, `card_commaChildren_eq_two_iff`,
  `card_commaChildren_two_ne_two`: complete characterization of numbers with two comma-children.
- `forall_not_isCommaSuccessor_iff`, `forall_not_isCommaSuccessor_two_iff`,
  `card_no_successor_parent_ten_lt_ninety_nine`: classification of numbers `n ≥ b ^ 2 - 1` without
  comma-successor predecessors.
- `exists_isCommaChild_of_sq_le`, `rootSet_commaChildGraph_subset`, `commaChildRootsFinset`,
  `commaChildRootsFinset_ten_eq`, `ncard_rootSet_commaChildGraph_ten`,
  `existsUnique_root_in_wcc_commaChildGraph`, `wccEquivRootSetCommaChildGraph`,
  `card_wcc_commaChildGraph_ten`: upper bound `b ^ 2 - 1` on roots of `commaChildGraph b`, the `50`
  base-`10` roots, and the bijection between weakly connected components and roots.
- `isolated_commaSuccessorGraph_ten`, `commaSuccessorGraph_ten_sources_prefix`,
  `commaSuccessorGraph_ten_non_sources_prefix`, `commaSuccessorGraph_ten_sinks_prefix`,
  `commaSuccessorGraph_ten_non_sinks_prefix`, `commaSuccessorInt_ten_prefix`,
  `commaSeq?_ten_seven_termination`: concrete base-`10` graph classifications and sequence prefixes.
- `exists_infinitePath_commaChildGraph`: existence of an infinite directed path in
  `commaChildGraph b` for every base `b ≥ 2`.
- `commaSuccessor?_two_eq`, `commaSeq?_two_one`, `commaSeq?_two_two`,
  `disjoint_range_commaSeq?_two_one_two`, `union_range_commaSeq?_two_one_two`: complete base-`2`
  successor formula and partition of `ℕ+` into the two infinite comma sequences.

## Source correspondence

- `\label{SubSecNS}`, `\label{Eq3.3}`: `landmineValue`,
  `digits_landmineValue`, `commaSuccessor?_eq_none_iff_exists_landmine`,
  `commaChildren_eq_empty_iff_exists_landmine`, `commaSuccessor?_two_ne_none`,
  `card_filter_commaSuccessor?_eq_none_Icc`.
- `\label{SubSecTwin}`, `\label{Eq4.7}`:
  `branchTwoDigitValue`, `branchMultiDigitValue`, `digits_branchMultiDigitValue`,
  `commaChildren_branchMultiDigitValue`, `card_commaChildren_eq_two_iff`,
  `card_commaChildren_two_ne_two`, `branchPoints_base_three_eq`, `branchPoints_base_four_eq`,
  `branchPoints_base_five_eq`, `branchPoints_base_six_eq`, `branchPoints_base_ten_eq`.
- `\label{SubSecNPD}`, `\label{Eq4.6}`:
  `not_isCommaSuccessor_mul_pow`, `forall_not_isCommaSuccessor_iff`,
  `forall_not_isCommaSuccessor_two_iff`, `card_no_successor_parent_ten_lt_ninety_nine`,
  `exists_isCommaChild_of_sq_le`, `rootSet_commaChildGraph_subset`, `commaChildRootsFinset`,
  `commaChildRootsFinset_ten_eq`, `ncard_rootSet_commaChildGraph_ten`,
  `existsUnique_root_in_wcc_commaChildGraph`, `wccEquivRootSetCommaChildGraph`,
  `card_wcc_commaChildGraph_ten`.
- `\label{SecGraphs}`, `\label{Eq4.1}`–`\label{Eq4.5}`:
  `isolated_commaSuccessorGraph_ten`, `commaSuccessorGraph_ten_sources_prefix`,
  `commaSuccessorGraph_ten_non_sources_prefix`, `commaSuccessorGraph_ten_sinks_prefix`,
  `commaSuccessorGraph_ten_non_sinks_prefix`, `commaSuccessorInt_ten_prefix`,
  `commaSeq?_ten_seven_termination`.
- `\label{SubSecKon}`, `\label{ThKon}`: `commaChildReachable`,
  `exists_infinitePath_commaChildGraph`.
- `\label{SecB2}`: `commaSuccessor?_two_eq`, `commaSeq?_two_one`, `commaSeq?_two_two`,
  `disjoint_range_commaSeq?_two_one_two`, `union_range_commaSeq?_two_one_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14346

open Finset Function Relation Digraph

/-! ### Base-`b` digit-list helpers -/

private lemma ofDigits_replicate_sub_one (b i : ℕ) (hb : 1 ≤ b) :
    Nat.ofDigits b (List.replicate i (b - 1)) = b ^ i - 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih]
    have hbi : 1 ≤ b ^ i := Nat.one_le_pow i b hb
    have hble : b ≤ b * b ^ i := Nat.le_mul_of_pos_right b (Nat.pow_pos (by omega))
    calc (b - 1) + b * (b ^ i - 1) = (b - 1) + (b * b ^ i - b) := by
          rw [Nat.mul_sub_left_distrib, mul_one]
      _ = b ^ (i + 1) - 1 := by rw [pow_succ']; omega

private lemma ofDigits_append_singleton (b : ℕ) (L : List ℕ) (d : ℕ) :
    Nat.ofDigits b (L ++ [d]) = Nat.ofDigits b L + b ^ L.length * d := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons a L ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, List.length_cons, ih, pow_succ']
    ring

/-! ### Subsection 5.1: Numbers without comma-successors (landmines) -/

/-- The `i`-padded base-`b` landmine value `b ^ 2 * (b ^ i - 1) + (b - 1) * (x + 1)`, whose
base-`b` representation consists of `i` digits `b - 1` followed by `x` and `b - 1 - x`. -/
def landmineValue (b i x : ℕ) : ℕ := b ^ 2 * (b ^ i - 1) + (b - 1) * (x + 1)
theorem landmineValue_def (b i x : ℕ) :
    landmineValue b i x = b ^ 2 * (b ^ i - 1) + (b - 1) * (x + 1) := rfl

/-- Expanded power presentation `b ^ (i + 2) - b ^ 2 + (b - 1) * (x + 1)` of `landmineValue`. -/
theorem landmineValue_eq_sub_add {b : ℕ} (hb : 1 ≤ b) (i x : ℕ) :
    landmineValue b i x = b ^ (i + 2) - b ^ 2 + (b - 1) * (x + 1) := by
  have hbi : 1 ≤ b ^ i := Nat.one_le_pow i b hb
  rw [landmineValue, Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_comm 2 i]

/-- Lower bound `b ^ (i + 1) ≤ landmineValue b i x` for `b ≥ 3` and `1 ≤ x`. -/
theorem pow_le_landmineValue {b i x : ℕ} (hb : 3 ≤ b) (hx1 : 1 ≤ x) :
    b ^ (i + 1) ≤ landmineValue b i x := by
  rw [landmineValue_eq_sub_add (by omega)]
  have h1 : b ^ (i + 1) + b ^ 2 ≤ b ^ (i + 2) + 2 * (b - 1) := by
    have hp1 : b ≤ b ^ (i + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ i + 1)
    have hp2 : b ^ (i + 2) = b * b ^ (i + 1) := pow_succ' b (i + 1)
    zify [show 1 ≤ b by omega] at hp1 hp2 ⊢; nlinarith
  have h2 : 2 * (b - 1) ≤ (b - 1) * (x + 1) := by
    rw [mul_comm 2]; exact Nat.mul_le_mul_left (b - 1) (show 2 ≤ x + 1 by omega)
  omega

/-- Strict upper bound `landmineValue b i x < b ^ (i + 2)` for `b ≥ 3` and `x ≤ b - 2`. -/
theorem landmineValue_lt_pow {b i x : ℕ} (hb : 3 ≤ b) (hxb : x ≤ b - 2) :
    landmineValue b i x < b ^ (i + 2) := by
  rw [landmineValue_eq_sub_add (by omega)]
  have hp : b ^ 2 ≤ b ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : (b - 1) * (x + 1) ≤ (b - 1) * (b - 1) := Nat.mul_le_mul_left (b - 1) (by omega)
  have h2 : (b - 1) * (b - 1) < b ^ 2 := by zify [show 1 ≤ b by omega]; nlinarith
  omega

/-- Least-significant base-`b` digit `landmineValue b i x % b = b - 1 - x`. -/
theorem landmineValue_mod {b i x : ℕ} (hb : 3 ≤ b) (hxb : x ≤ b - 2) :
    landmineValue b i x % b = b - 1 - x := by
  rw [landmineValue]
  have hbi : 1 ≤ b ^ i := Nat.one_le_pow i b (by omega)
  have heq : b ^ 2 * (b ^ i - 1) + (b - 1) * (x + 1) =
      (b - 1 - x) + b * (b * (b ^ i - 1) + x) := by
    zify [show 1 ≤ b by omega, hbi, show x ≤ b - 1 by omega]; ring
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Base-`b` digit expansion of `landmineValue b i x` (least-significant digit first). -/
theorem digits_landmineValue {b i x : ℕ} (hb : 3 ≤ b) (hx1 : 1 ≤ x) (hxb : x ≤ b - 2) :
    Nat.digits b (landmineValue b i x) = (b - 1 - x) :: x :: List.replicate i (b - 1) := by
  set L := (b - 1 - x) :: x :: List.replicate i (b - 1)
  have hof : Nat.ofDigits b L = landmineValue b i x := by
    simp only [L, Nat.ofDigits_cons, ofDigits_replicate_sub_one b i (by omega), landmineValue]
    have hbi : 1 ≤ b ^ i := Nat.one_le_pow i b (by omega)
    zify [show 1 ≤ b by omega, hbi, show x ≤ b - 1 by omega]; ring
  rw [← hof]
  refine Nat.digits_ofDigits b (by omega) L (fun d hd ↦ ?_) (fun _ ↦ ?_)
  · simp only [L, List.mem_cons, List.mem_replicate] at hd
    rcases hd with rfl | rfl | ⟨_, rfl⟩ <;> omega
  · rcases i with _ | i <;> simp [L] <;> omega

/-- No landmine `landmineValue b i x` (`b ≥ 3`, `1 ≤ x ≤ b - 2`) has a comma-child in base `b`. -/
theorem not_isCommaChild_landmineValue {b i x : ℕ} (hb : 3 ≤ b) (hx1 : 1 ≤ x) (hxb : x ≤ b - 2)
    (k' : ℕ) : ¬ IsCommaChild b (landmineValue b i x) k' := by
  rintro ⟨_, hk'1, hk'eq⟩
  set k := landmineValue b i x
  set e := leadingDigit b k'
  have he1 : 1 ≤ e := one_le_leadingDigit (by omega) hk'1
  have heb : e < b := leadingDigit_lt (by omega) hk'1
  have hk_val : k = b ^ (i + 2) - b ^ 2 + (b - 1) * (x + 1) :=
    landmineValue_eq_sub_add (by omega) i x
  have hp2 : b ^ 2 ≤ b ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbi2 : b ≤ b ^ (i + 2) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ i + 2)
  have hk'_val : k' = b ^ (i + 2) - b + (b - 1 - x + e) := by
    rw [hk'eq, commaPair_def, landmineValue_mod hb hxb, hk_val]
    zify [show 1 ≤ b by omega, hp2, hbi2, show x ≤ b - 1 by omega]; ring
  rcases le_or_gt e x with hex | hxe
  · have hlo : (b - 1) * b ^ (i + 1) ≤ k' := by
      have hp1 : b ^ (i + 1) ≤ b ^ (i + 2) - (b - 1) * b ^ (i + 1) := by
        rw [pow_succ' b (i + 1), Nat.sub_mul, one_mul]
        have : b ^ (i + 1) ≤ b * b ^ (i + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hb1 : b ≤ b ^ (i + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ i + 1)
      omega
    have hhi : k' < ((b - 1) + 1) * b ^ (i + 1) := by
      rw [Nat.sub_add_cancel (by omega), ← pow_succ' b (i + 1), show i + 1 + 1 = i + 2 by ring]
      omega
    have hld : e = b - 1 := by
      simpa [e] using
        leadingDigit_eq_of_le_of_lt (k := i + 1) (by omega) (by omega) (by omega) hlo hhi
    omega
  · have hlo : 1 * b ^ (i + 2) ≤ k' := by rw [one_mul]; omega
    have hhi : k' < (1 + 1) * b ^ (i + 2) := by
      have hb2 : 2 * b ≤ b ^ 2 := by rw [pow_two]; zify [show 1 ≤ b by omega]; nlinarith
      have h2mul : (1 + 1) * b ^ (i + 2) = 2 * b ^ (i + 2) := by ring
      omega
    have hld : e = 1 := by
      simpa [e] using leadingDigit_eq_of_le_of_lt (k := i + 2) (by omega) le_rfl (by omega) hlo hhi
    omega

private lemma exists_isCommaChild_of_lt_base {b k : ℕ} (hb : 2 ≤ b) (hk1 : 1 ≤ k) (hkb : k < b) :
    ∃ k', IsCommaChild b k k' := by
  set M := k + k * b
  have hkmod : k % b = k := Nat.mod_eq_of_lt hkb
  have hbM : b ≤ M := by
    have : 1 * b ≤ k * b := Nat.mul_le_mul_right b hk1; omega
  set g := leadingDigit b M
  have hg1 : 1 ≤ g := one_le_leadingDigit hb (by omega)
  have hgb : g < b := leadingDigit_lt hb (by omega)
  obtain ⟨hMeq, hMmod⟩ : g * b ^ Nat.log b M + M % b ^ Nat.log b M = M ∧
      M % b ^ Nat.log b M < b ^ Nat.log b M := leadingDigit_mul_pow_add_mod hb
  have hMb2 : M < b ^ 2 := by
    dsimp [M]; rw [pow_two]; zify [show 1 ≤ b by omega] at hkb ⊢; nlinarith
  have hlog1 : Nat.log b M = 1 := le_antisymm
    (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr (by simpa using hMb2)))
    ((Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using hbM))
  rw [hlog1, pow_one] at hMeq hMmod
  have hg1b_mul : (g + 1) * b = g * b + b := by ring
  have hg2b_mul : (g + 1 + 1) * b = g * b + 2 * b := by ring
  rcases lt_or_ge (M % b + g) b with hsum | hsum
  · refine ⟨M + g, hk1, by omega, ?_⟩
    have hld : leadingDigit b (M + g) = g := leadingDigit_eq_of_le_of_lt (k := 1) hb hg1 hgb
      (by rw [pow_one]; omega) (by rw [pow_one]; omega)
    rw [commaPair_def, hkmod, hld]; dsimp [M]; ring
  · rcases lt_or_ge (g + 1) b with hg1b | hg1b
    · refine ⟨M + (g + 1), hk1, by omega, ?_⟩
      have hld : leadingDigit b (M + (g + 1)) = g + 1 := leadingDigit_eq_of_le_of_lt (k := 1) hb
        (by omega) hg1b (by rw [pow_one]; omega) (by rw [pow_one]; omega)
      rw [commaPair_def, hkmod, hld]; dsimp [M]; ring
    · have hg_eq : g = b - 1 := by omega
      rw [hg_eq] at hMeq
      have hk_ge : b - 1 ≤ k := by
        have hle : (b - 1) * b ≤ k + k * b := by dsimp [M] at hMeq; omega
        zify [show 1 ≤ b by omega] at hle ⊢; nlinarith
      have hMeq' : M + 1 = b ^ 2 := by
        have h1 : (b - 1) * b + b = b * b := by zify [show 1 ≤ b by omega]; ring
        dsimp [M]; rw [pow_two, show k = b - 1 by omega]; omega
      refine ⟨b ^ 2, hk1, Nat.pow_pos (by omega), ?_⟩
      rw [commaPair_def, hkmod, leadingDigit_pow hb 2]; dsimp [M] at hMeq' ⊢; omega

private lemma exists_landmine_of_two_digit {b k : ℕ} (hb : 3 ≤ b) (hbk : b ≤ k) (hkb2 : k < b ^ 2)
    (hno : ∀ k', ¬ IsCommaChild b k k') :
    ∃ x, 1 ≤ x ∧ x ≤ b - 2 ∧ k = landmineValue b 0 x := by
  set x := k / b
  set y := k % b
  have hkx : x * b + y = k := Nat.div_add_mod' k b
  have hyb : y < b := Nat.mod_lt k (by omega)
  have hx1 : 1 ≤ x := by dsimp [x]; exact Nat.div_pos hbk (by omega)
  have hxb : x < b := Nat.div_lt_of_lt_mul (by simpa [pow_two] using hkb2)
  set M := k + y * b
  have hMeq_xy : M = (x + y) * b + y := by dsimp [M]; rw [← hkx]; ring
  have hxy_ge : b - 1 ≤ x + y := by
    by_contra hlt
    have hbM : b ≤ M := by
      have : 1 * b ≤ (x + y) * b := Nat.mul_le_mul_right b (by omega); rw [hMeq_xy]; omega
    have hM_lt : M < (b - 1) * b := by
      rw [hMeq_xy]; zify [show 1 ≤ b by omega] at hlt hyb ⊢; nlinarith
    set g := leadingDigit b M
    have hg1 : 1 ≤ g := one_le_leadingDigit (by omega) (by omega)
    have hgb1 : g < b - 1 := by
      by_contra hge
      have hlog_pos : 1 ≤ Nat.log b M :=
        (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using hbM)
      have hb_le_pow : b ≤ b ^ Nat.log b M := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < b) hlog_pos
      have hmul1 : (b - 1) * b ≤ g * b ^ Nat.log b M := Nat.mul_le_mul (by omega) hb_le_pow
      obtain ⟨hMeq, _⟩ := leadingDigit_mul_pow_add_mod (b := b) (n := M) (by omega)
      change g * b ^ Nat.log b M + M % b ^ Nat.log b M = M at hMeq
      have := Nat.zero_le (M % b ^ Nat.log b M); omega
    have hMb2 : M < b ^ 2 := by
      rw [pow_two]; zify [show 1 ≤ b by omega] at hM_lt ⊢; nlinarith
    have hlog1 : Nat.log b M = 1 := le_antisymm
      (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr (by simpa using hMb2)))
      ((Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using hbM))
    obtain ⟨hMeq, hMmod⟩ := leadingDigit_mul_pow_add_mod (b := b) (n := M) (by omega)
    rw [hlog1, pow_one] at hMeq hMmod
    change g * b + M % b = M at hMeq; change M % b < b at hMmod
    have hg1b_mul : (g + 1) * b = g * b + b := by ring
    have hg2b_mul : (g + 1 + 1) * b = g * b + 2 * b := by ring
    dsimp [g] at *
    rcases lt_or_ge (M % b + leadingDigit b M) b with hsum | hsum
    · refine hno (M + leadingDigit b M) ⟨by omega, by omega, ?_⟩
      have hld : leadingDigit b (M + leadingDigit b M) = leadingDigit b M :=
        leadingDigit_eq_of_le_of_lt (k := 1) (by omega) hg1 (by omega)
          (by rw [pow_one]; omega) (by rw [pow_one]; omega)
      rw [commaPair_def, hld]; dsimp [M, y]; omega
    · refine hno (M + (leadingDigit b M + 1)) ⟨by omega, by omega, ?_⟩
      have hld : leadingDigit b (M + (leadingDigit b M + 1)) = leadingDigit b M + 1 :=
        leadingDigit_eq_of_le_of_lt (k := 1) (by omega) (by omega) (by omega)
          (by rw [pow_one]; omega) (by rw [pow_one]; omega)
      rw [commaPair_def, hld]; dsimp [M, y]; omega
  have hxy_le : x + y ≤ b - 1 := by
    by_contra hgt
    refine hno (M + 1) ⟨by omega, by omega, ?_⟩
    have hlo : 1 * b ^ 2 ≤ M + 1 := by
      rw [one_mul, pow_two, hMeq_xy]; zify [show 1 ≤ b by omega] at hgt ⊢; nlinarith
    have hhi : M + 1 < (1 + 1) * b ^ 2 := by
      rw [pow_two, hMeq_xy]; zify [show 1 ≤ b by omega] at hxb hyb ⊢; nlinarith
    have hld : leadingDigit b (M + 1) = 1 :=
      leadingDigit_eq_of_le_of_lt (k := 2) (by omega) le_rfl (by omega) hlo hhi
    rw [commaPair_def, hld]; dsimp [M, y]; omega
  have hy_val : y = b - 1 - x := by omega
  have hxb2 : x ≤ b - 2 := by
    by_contra hgt
    have hxeq : x = b - 1 := by omega
    have hyeq : y = 0 := by omega
    refine hno (M + (b - 1)) ⟨by omega, by omega, ?_⟩
    have hval : M + (b - 1) = (b - 1) * b + (b - 1) := by rw [hMeq_xy, hxeq, hyeq]; ring
    have hhi : M + (b - 1) < ((b - 1) + 1) * b ^ 1 := by
      rw [pow_one, Nat.sub_add_cancel (by omega)]; zify [show 1 ≤ b by omega] at hval ⊢; nlinarith
    have hld : leadingDigit b (M + (b - 1)) = b - 1 :=
      leadingDigit_eq_of_le_of_lt (k := 1) (by omega) (by omega) (by omega)
        (by rw [pow_one]; omega) hhi
    rw [commaPair_def, hld]; dsimp [M, y]; omega
  refine ⟨x, hx1, hxb2, ?_⟩
  rw [landmineValue, pow_zero, Nat.sub_self, mul_zero, zero_add, ← hkx, hy_val]
  zify [show 1 ≤ b by omega, show x ≤ b - 1 by omega]; ring

private lemma exists_landmine_of_tail_form {b k i x y : ℕ} (hb : 3 ≤ b) (hk1 : 1 ≤ k)
    (h1i : 1 ≤ i) (hxb : x < b) (hyb : y < b) (hk_eq : k = b ^ (i + 2) - b ^ 2 + x * b + y)
    (hy_eq : k % b = y) (hno : ∀ k', ¬ IsCommaChild b k k') :
    ∃ i' x', 1 ≤ x' ∧ x' ≤ b - 2 ∧ k = landmineValue b i' x' := by
  have hp2 : b ^ 2 ≤ b ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpi2 : 1 ≤ b ^ (i + 2) := Nat.one_le_pow _ _ (by omega)
  have hbi1 : b ^ 2 ≤ b ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpi1 : (b - 1) * b ^ (i + 1) ≤ b ^ (i + 2) - b ^ 2 := by
    rw [pow_succ' b (i + 1), Nat.sub_mul, one_mul]
    have : b ^ (i + 1) ≤ b * b ^ (i + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  set M := k + y * b
  have hxy_ge : b - 1 ≤ x + y := by
    by_contra hlt
    refine hno (M + (b - 1)) ⟨hk1, by omega, ?_⟩
    have hval : M + (b - 1) = b ^ (i + 2) - b ^ 2 + ((x + y) * b + (y + (b - 1))) := by
      dsimp [M]; rw [hk_eq]; zify [show 1 ≤ b by omega, hp2]; ring
    have hsmall : (x + y) * b + (y + (b - 1)) < b ^ 2 := by
      rw [pow_two]; zify [show 1 ≤ b by omega] at hlt hyb ⊢; nlinarith
    have hhi : M + (b - 1) < ((b - 1) + 1) * b ^ (i + 1) := by
      rw [Nat.sub_add_cancel (by omega), ← pow_succ' b (i + 1), show i + 1 + 1 = i + 2 by ring]
      omega
    have hld : leadingDigit b (M + (b - 1)) = b - 1 :=
      leadingDigit_eq_of_le_of_lt (k := i + 1) (by omega) (by omega) (by omega) (by omega) hhi
    rw [commaPair_def, hy_eq, hld]; dsimp [M]; omega
  have hxy_le : x + y ≤ b - 1 := by
    by_contra hgt
    refine hno (M + 1) ⟨hk1, by omega, ?_⟩
    have hval : M + 1 = b ^ (i + 2) - b ^ 2 + ((x + y) * b + (y + 1)) := by
      dsimp [M]; rw [hk_eq]; zify [show 1 ≤ b by omega, hp2]; ring
    have hbig : b ^ 2 < (x + y) * b + (y + 1) := by
      rw [pow_two]; zify [show 1 ≤ b by omega] at hgt ⊢; nlinarith
    have hlt2 : (x + y) * b + (y + 1) < 2 * b ^ 2 := by
      rw [pow_two]; zify [show 1 ≤ b by omega] at hxb hyb ⊢; nlinarith
    have hhi2 : M + 1 < (1 + 1) * b ^ (i + 2) := by
      have : (1 + 1) * b ^ (i + 2) = 2 * b ^ (i + 2) := by ring
      omega
    have hld : leadingDigit b (M + 1) = 1 :=
      leadingDigit_eq_of_le_of_lt (k := i + 2) (by omega) le_rfl (by omega)
        (by rw [one_mul]; omega) hhi2
    rw [commaPair_def, hy_eq, hld]; dsimp [M]; omega
  have hy_val : y = b - 1 - x := by omega
  have hx1 : 1 ≤ x := by
    by_contra hx0'
    have hxeq0 : x = 0 := by omega
    have hyeq : y = b - 1 := by omega
    refine hno (b ^ (i + 2)) ⟨hk1, hpi2, ?_⟩
    rw [commaPair_def, hy_eq, hyeq, leadingDigit_pow (by omega) (i + 2), hk_eq, hxeq0, hyeq]
    zify [show 1 ≤ b by omega, hp2]; ring
  have hxb2 : x ≤ b - 2 := by
    by_contra hgt
    have hxeq : x = b - 1 := by omega
    have hyeq : y = 0 := by omega
    refine hno (M + (b - 1)) ⟨hk1, by omega, ?_⟩
    have hval : M + (b - 1) = b ^ (i + 2) - 1 := by
      dsimp [M]; rw [hk_eq, hxeq, hyeq]; zify [show 1 ≤ b by omega, hp2, hpi2]; ring
    have hhi : M + (b - 1) < ((b - 1) + 1) * b ^ (i + 1) := by
      rw [Nat.sub_add_cancel (by omega), ← pow_succ' b (i + 1), show i + 1 + 1 = i + 2 by ring]
      omega
    have hld : leadingDigit b (M + (b - 1)) = b - 1 :=
      leadingDigit_eq_of_le_of_lt (k := i + 1) (by omega) (by omega) (by omega) (by omega) hhi
    rw [commaPair_def, hy_eq, hld]; dsimp [M]; omega
  refine ⟨i, x, hx1, hxb2, ?_⟩
  rw [landmineValue_eq_sub_add (by omega), hk_eq, hy_val]
  zify [show 1 ≤ b by omega, hp2, show x ≤ b - 1 by omega]; ring

private lemma exists_landmine_of_forall_not_isCommaChild {b k : ℕ} (hb : 3 ≤ b) (hk1 : 1 ≤ k)
    (hno : ∀ k', ¬ IsCommaChild b k k') :
    ∃ i x, 1 ≤ x ∧ x ≤ b - 2 ∧ k = landmineValue b i x := by
  rcases lt_or_ge k b with hkb | hbk
  · exact (hno _ (exists_isCommaChild_of_lt_base (by omega) hk1 hkb).choose_spec).elim
  · set L := Nat.log b k
    have hL1 : 1 ≤ L := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using hbk)
    rcases eq_or_lt_of_le hL1 with hL_eq | hL2
    · have hkb2 : k < b ^ 2 := by
        simpa [← hL_eq] using (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mp (lt_add_one L)
      obtain ⟨x, hx1, hxb, hxeq⟩ := exists_landmine_of_two_digit hb hbk hkb2 hno
      exact ⟨0, x, hx1, hxb, hxeq⟩
    · set f := leadingDigit b k
      have hf1 : 1 ≤ f := one_le_leadingDigit (by omega) hk1
      have hfb : f < b := leadingDigit_lt (by omega) hk1
      set y := k % b
      have hyb : y < b := Nat.mod_lt k (by omega)
      set M := k + y * b
      have hb2L : b ^ 2 ≤ b ^ L := Nat.pow_le_pow_right (by omega) hL2
      have hb2L1 : b ^ 2 ≤ b ^ (L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      obtain ⟨hkeq, hkmodL⟩ := leadingDigit_mul_pow_add_mod (b := b) (n := k) (by omega)
      change f * b ^ L + k % b ^ L = k at hkeq; change k % b ^ L < b ^ L at hkmodL
      have hfb1 : f = b - 1 := by
        by_contra hne
        have hf_le : f + 1 < b := by omega
        have hk_lt_f : k < (f + 1) * b ^ L := by
          have : (f + 1) * b ^ L = f * b ^ L + b ^ L := by ring
          omega
        have hM_hi : M + (f + 1) < (f + 1 + 1) * b ^ L := by
          have hyf : y * b + (f + 1) < b ^ 2 := by
            rw [pow_two]; zify [show 1 ≤ b by omega] at hyb hf_le ⊢; nlinarith
          have hmul : (f + 1 + 1) * b ^ L = (f + 1) * b ^ L + b ^ L := by ring
          dsimp [M]; omega
        rcases lt_or_ge (M + f) ((f + 1) * b ^ L) with hlo | hhi
        · refine hno (M + f) ⟨hk1, by omega, ?_⟩
          have hlo_Mf : f * b ^ L ≤ M + f := by
            dsimp [M]; have := Nat.zero_le (k % b ^ L); have := Nat.zero_le (y * b); omega
          have hld : leadingDigit b (M + f) = f :=
            leadingDigit_eq_of_le_of_lt (k := L) (by omega) hf1 hfb hlo_Mf hlo
          rw [commaPair_def, hld]; dsimp [M, y]; omega
        · refine hno (M + (f + 1)) ⟨hk1, by omega, ?_⟩
          have hld : leadingDigit b (M + (f + 1)) = f + 1 :=
            leadingDigit_eq_of_le_of_lt (k := L) (by omega) (by omega) hf_le (by omega) hM_hi
          rw [commaPair_def, hld]; dsimp [M, y]; omega
      have hk_ge : b ^ (L + 1) - b ^ 2 < k := by
        by_contra hle
        have hbound : k + b ^ 2 ≤ (f + 1) * b ^ L := by
          have : (f + 1) * b ^ L = b ^ (L + 1) := by
            rw [hfb1, Nat.sub_add_cancel (by omega), pow_succ']
          omega
        exact hno _ (commaSuccessor?_eq_some_iff.mp
          (commaSuccessor?_eq_some_of_add_sq_le (by omega) hk1 hbound)).isCommaChild
      have hk_lt : k < b ^ (L + 1) :=
        (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mp (lt_add_one L)
      obtain ⟨i, hi_eq⟩ : ∃ i, L = i + 1 := ⟨L - 1, by omega⟩
      have h1i : 1 ≤ i := by omega
      rw [hi_eq, show i + 1 + 1 = i + 2 by ring] at hk_ge hk_lt
      have hp2 : b ^ 2 ≤ b ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      set r := k - (b ^ (i + 2) - b ^ 2)
      have hrb2 : r < b ^ 2 := by dsimp [r]; omega
      have hxb : r / b < b := Nat.div_lt_of_lt_mul (by simpa [pow_two] using hrb2)
      have hy'b : r % b < b := Nat.mod_lt r (by omega)
      have hk_eq : k = b ^ (i + 2) - b ^ 2 + r / b * b + r % b := by
        have hdiv : r / b * b + r % b = r := Nat.div_add_mod' r b
        dsimp [r] at hdiv ⊢; have := Nat.zero_le (r / b * b); have := Nat.zero_le (r % b); omega
      have hy_eq : k % b = r % b := by
        have h1 : k = (b ^ (i + 2) - b ^ 2 + r / b * b) + r % b := by omega
        have hb_dvd : b ∣ b ^ (i + 2) - b ^ 2 + r / b * b :=
          dvd_add (Nat.dvd_sub (dvd_pow_self b (by omega)) (dvd_pow_self b (by omega)))
            (dvd_mul_left b (r / b))
        rw [h1, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hb_dvd, zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt hy'b]
      exact exists_landmine_of_tail_form hb hk1 h1i hxb hy'b hk_eq hy_eq hno

/-- **Theorem 5.1 (Landmine classification)**: in base `b ≥ 2`, a positive integer `k` has no
comma-successor if and only if `k = landmineValue b i x` for some `i ≥ 0` and `1 ≤ x ≤ b - 2`. -/
theorem commaSuccessor?_eq_none_iff_exists_landmine {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    commaSuccessor? b k = none ↔ ∃ i x, 1 ≤ x ∧ x ≤ b - 2 ∧ k = landmineValue b i x := by
  rw [commaSuccessor?_eq_none_iff]
  rcases eq_or_lt_of_le hb with rfl | hb3
  · constructor
    · intro hno
      refine (hno (k + ((k % 2) * 2 + 1)) ⟨hk, by omega, ?_⟩).elim
      have h1 := one_le_leadingDigit (by omega : 2 ≤ 2) (by omega : 1 ≤ k + ((k % 2) * 2 + 1))
      have h2 := leadingDigit_lt (by omega : 2 ≤ 2) (by omega : 1 ≤ k + ((k % 2) * 2 + 1))
      rw [commaPair_def]; omega
    · rintro ⟨_, x, hx1, hxb, _⟩; omega
  · exact ⟨exists_landmine_of_forall_not_isCommaChild hb3 hk,
      by rintro ⟨i, x, hx1, hxb, rfl⟩ k'; exact not_isCommaChild_landmineValue hb3 hx1 hxb k'⟩

/-- In base `b ≥ 2`, a positive integer `k` has empty comma-child set if and only if it is a
landmine `landmineValue b i x` with `1 ≤ x ≤ b - 2`. -/
theorem commaChildren_eq_empty_iff_exists_landmine {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    commaChildren b k = ∅ ↔ ∃ i x, 1 ≤ x ∧ x ≤ b - 2 ∧ k = landmineValue b i x :=
  (commaSuccessor?_eq_none_iff_commaChildren_eq_empty).symm.trans
    (commaSuccessor?_eq_none_iff_exists_landmine hb hk)

/-- Base-`2` remark to Theorem 5.1: every positive integer has a comma-successor in base `2`. -/
theorem commaSuccessor?_two_ne_none {k : ℕ} (hk : 1 ≤ k) : commaSuccessor? 2 k ≠ none := by
  rw [ne_eq, commaSuccessor?_eq_none_iff_exists_landmine le_rfl hk]
  rintro ⟨_, x, hx1, hxb, _⟩; omega

/-- In base `b ≥ 3`, there are exactly `b - 2` `m`-digit landmines (`m ≥ 2`) in the interval
`[b ^ (m - 1), b ^ m - 1]`. -/
theorem card_filter_commaSuccessor?_eq_none_Icc {b m : ℕ} (hb : 3 ≤ b) (hm : 2 ≤ m) :
    ((Finset.Icc (b ^ (m - 1)) (b ^ m - 1)).filter (fun k ↦ commaSuccessor? b k = none)).card =
      b - 2 := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 2 := ⟨m - 2, by omega⟩
  rw [show i + 2 - 1 = i + 1 by omega]
  have heq : (Finset.Icc (b ^ (i + 1)) (b ^ (i + 2) - 1)).filter
      (fun k ↦ commaSuccessor? b k = none) =
      (Finset.Icc 1 (b - 2)).image (landmineValue b i) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hnone⟩
      have hk1 : 1 ≤ k := le_trans (Nat.one_le_pow _ _ (by omega)) hlo
      obtain ⟨j, x, hx1, hxb, rfl⟩ :=
        (commaSuccessor?_eq_none_iff_exists_landmine (by omega) hk1).mp hnone
      have hj_eq : j = i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := landmineValue_lt_pow (i := j) hb hxb
          have : b ^ (j + 2) ≤ b ^ (i + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
        · have := pow_le_landmineValue (i := j) hb hx1
          have : b ^ (i + 2) ≤ b ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have : 1 ≤ b ^ (i + 2) := Nat.one_le_pow _ _ (by omega); omega
      exact ⟨x, ⟨hx1, hxb⟩, hj_eq ▸ rfl⟩
    · rintro ⟨x, ⟨hx1, hxb⟩, rfl⟩
      exact ⟨⟨pow_le_landmineValue hb hx1, by have := landmineValue_lt_pow (i := i) hb hxb; omega⟩,
        (commaSuccessor?_eq_none_iff_exists_landmine (by omega)
          (le_trans (Nat.one_le_pow _ _ (by omega)) (pow_le_landmineValue hb hx1))).mpr
          ⟨i, x, hx1, hxb, rfl⟩⟩
  rw [heq, Finset.card_image_of_injective _ fun x₁ x₂ h ↦ ?_]
  · simp [Nat.card_Icc]
  · have : (b - 1) * (x₁ + 1) = (b - 1) * (x₂ + 1) := by
      have := congrArg (· - b ^ 2 * (b ^ i - 1)) h; simpa [landmineValue] using this
    exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_left (by omega) this)

/-! ### Subsection 5.2: Numbers with two comma-children (branch-points) -/

/-- One- or two-digit base-`b` branch-point `(b - 1 - 2 * x) * b + x` (`1 ≤ x ≤ (b - 1) / 2`). -/
def branchTwoDigitValue (b x : ℕ) : ℕ := (b - 1 - 2 * x) * b + x
theorem branchTwoDigitValue_def (b x : ℕ) :
    branchTwoDigitValue b x = (b - 1 - 2 * x) * b + x := rfl

/-- Multi-digit (`i + 3` digits) base-`b` branch-point
`d * b ^ (i + 2) + (b ^ (i + 2) - b ^ 2) + d * b + (b - 1 - d)` (`1 ≤ d ≤ b - 2`). -/
def branchMultiDigitValue (b d i : ℕ) : ℕ :=
  d * b ^ (i + 2) + (b ^ (i + 2) - b ^ 2) + d * b + (b - 1 - d)
theorem branchMultiDigitValue_def (b d i : ℕ) :
    branchMultiDigitValue b d i =
      d * b ^ (i + 2) + (b ^ (i + 2) - b ^ 2) + d * b + (b - 1 - d) := rfl

/-- Base-`b` digit expansion of `branchMultiDigitValue b d i` (least-significant digit first). -/
theorem digits_branchMultiDigitValue {b d i : ℕ} (hb : 3 ≤ b) (hd1 : 1 ≤ d) (hdb : d ≤ b - 2) :
    Nat.digits b (branchMultiDigitValue b d i) =
      (b - 1 - d) :: d :: List.replicate i (b - 1) ++ [d] := by
  set P := (b - 1 - d) :: d :: List.replicate i (b - 1)
  have hof : Nat.ofDigits b (P ++ [d]) = branchMultiDigitValue b d i := by
    rw [ofDigits_append_singleton]
    have hP : Nat.ofDigits b P = landmineValue b i d := by
      simp only [P, Nat.ofDigits_cons, ofDigits_replicate_sub_one b i (by omega), landmineValue]
      have hbi : 1 ≤ b ^ i := Nat.one_le_pow i b (by omega)
      zify [show 1 ≤ b by omega, hbi, show d ≤ b - 1 by omega]; ring
    rw [hP, show P.length = i + 2 by simp [P], landmineValue_eq_sub_add (by omega),
      branchMultiDigitValue]
    have hp2 : b ^ 2 ≤ b ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    zify [show 1 ≤ b by omega, hp2, show d ≤ b - 1 by omega]; ring
  rw [← hof]
  refine Nat.digits_ofDigits b (by omega) (P ++ [d]) (fun x hx ↦ ?_) (fun _ ↦ ?_)
  · simp only [P, List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨_, rfl⟩ | rfl <;> omega
  · simp; omega

/-- The exact two comma-children of `branchMultiDigitValue b d i` in base `b ≥ 3` are
`d * b ^ (i + 2) + (b ^ (i + 2) - 1)` and `(d + 1) * b ^ (i + 2)`. -/
theorem commaChildren_branchMultiDigitValue {b d i : ℕ} (hb : 3 ≤ b) (hd1 : 1 ≤ d)
    (hdb : d ≤ b - 2) :
    commaChildren b (branchMultiDigitValue b d i) =
      {d * b ^ (i + 2) + (b ^ (i + 2) - 1), (d + 1) * b ^ (i + 2)} := by
  set k := branchMultiDigitValue b d i
  set c₁ := d * b ^ (i + 2) + (b ^ (i + 2) - 1)
  set c₂ := (d + 1) * b ^ (i + 2)
  have hp2 : b ^ 2 ≤ b ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpi : 1 ≤ b ^ (i + 2) := Nat.one_le_pow _ _ (by omega)
  have hk1 : 1 ≤ k := by dsimp [k, branchMultiDigitValue]; nlinarith
  have hk_mod : k % b = b - 1 - d := by
    have heq : k = (b - 1 - d) + b * (d * b ^ (i + 1) + (b ^ (i + 1) - b) + d) := by
      dsimp [k, branchMultiDigitValue]
      have hpb : b ≤ b ^ (i + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by omega : 1 ≤ i + 1)
      zify [show 1 ≤ b by omega, hp2, hpb, show d ≤ b - 1 by omega]
      rw [show (b : ℤ) ^ (i + 2) = (b : ℤ) * (b : ℤ) ^ (i + 1) from pow_succ' (b : ℤ) (i + 1)]
      ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hc₁_eq : k + ((k % b) * b + d) = c₁ := by
    rw [hk_mod]; dsimp [c₁, k, branchMultiDigitValue]
    zify [show 1 ≤ b by omega, hp2, hpi, show d ≤ b - 1 by omega]; ring
  have hc₂_eq : k + ((k % b) * b + (d + 1)) = c₂ := by
    rw [hk_mod]; dsimp [c₂, k, branchMultiDigitValue]
    zify [show 1 ≤ b by omega, hp2, show d ≤ b - 1 by omega]; ring
  have hc₁_mem : c₁ ∈ commaChildren b k := by
    rw [mem_commaChildren_iff]; refine ⟨hk1, by dsimp [c₁]; omega, ?_⟩
    have hld : leadingDigit b c₁ = d :=
      leadingDigit_eq_of_le_of_lt (k := i + 2) (by omega) hd1 (by omega)
        (by dsimp [c₁]; omega) (by dsimp [c₁]; rw [add_mul, one_mul]; omega)
    rw [commaPair_def, hld]; exact hc₁_eq.symm
  have hc₂_mem : c₂ ∈ commaChildren b k := by
    rw [mem_commaChildren_iff]
    refine ⟨hk1, by dsimp [c₂]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega)), ?_⟩
    rw [commaPair_def, leadingDigit_mul_pow (by omega) (by omega) (by omega)]; exact hc₂_eq.symm
  have hne : c₁ ≠ c₂ := by dsimp [c₁, c₂]; rw [add_mul, one_mul]; omega
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair hne]; exact card_commaChildren_le_two (by omega) hk1

/-- Every one- or two-digit candidate `branchTwoDigitValue b x` (`b ≥ 3`, `1 ≤ x ≤ (b - 1) / 2`)
has `2` comma-children in base `b`. -/
theorem card_commaChildren_branchTwoDigitValue {b x : ℕ} (hb : 3 ≤ b) (hx1 : 1 ≤ x)
    (hxhalf : x ≤ (b - 1) / 2) :
    (commaChildren b (branchTwoDigitValue b x)).card = 2 := by
  set k := branchTwoDigitValue b x
  have h2x : 2 * x ≤ b - 1 := by omega
  have hk1 : 1 ≤ k := by dsimp [k, branchTwoDigitValue]; omega
  have hk_mod : k % b = x := by
    dsimp [k, branchTwoDigitValue]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  set c₁ := (b - 1 - x) * b + (b - 1)
  set c₂ := (b - x) * b
  have hc₁_eq : k + ((k % b) * b + (b - 1 - x)) = c₁ := by
    rw [hk_mod]; dsimp [c₁, k, branchTwoDigitValue]
    zify [show 1 ≤ b by omega, h2x, show x ≤ b - 1 by omega]; ring
  have hc₂_eq : k + ((k % b) * b + (b - x)) = c₂ := by
    rw [hk_mod]; dsimp [c₂, k, branchTwoDigitValue]
    zify [show 1 ≤ b by omega, h2x, show x ≤ b by omega]; ring
  have hc₁_mem : c₁ ∈ commaChildren b k := by
    rw [mem_commaChildren_iff]; refine ⟨hk1, by dsimp [c₁]; omega, ?_⟩
    have hld : leadingDigit b c₁ = b - 1 - x :=
      leadingDigit_eq_of_le_of_lt (k := 1) (by omega) (by omega) (by omega)
        (by dsimp [c₁]; simp) (by dsimp [c₁]; rw [pow_one, Nat.add_mul, one_mul]; omega)
    rw [commaPair_def, hld]; exact hc₁_eq.symm
  have hc₂_mem : c₂ ∈ commaChildren b k := by
    rw [mem_commaChildren_iff]; refine ⟨hk1, Nat.mul_pos (by omega) (by omega), ?_⟩
    have hld : leadingDigit b c₂ = b - x := by
      simpa [c₂] using
        leadingDigit_mul_pow (b := b) (c := b - x) (k := 1) (by omega) (by omega) (by omega)
    rw [commaPair_def, hld]; exact hc₂_eq.symm
  have hne : c₁ ≠ c₂ := by
    dsimp [c₁, c₂]; rw [show b - x = (b - 1 - x) + 1 by omega, Nat.add_mul, one_mul]; omega
  refine le_antisymm (card_commaChildren_le_two (by omega) hk1) ?_
  calc 2 = ({c₁, c₂} : Finset ℕ).card := (Finset.card_pair hne).symm
    _ ≤ (commaChildren b k).card := Finset.card_le_card fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption

private lemma branch_two_digit_of_lt_sq {b k k₁ k₂ : ℕ} (hb : 3 ≤ b) (hk1 : 1 ≤ k)
    (hkb2 : k < b ^ 2) (hc₁ : IsCommaChild b k k₁) (hc₂ : IsCommaChild b k k₂) (hlt : k₁ < k₂) :
    ∃ x, 1 ≤ x ∧ x ≤ (b - 1) / 2 ∧ k = branchTwoDigitValue b x := by
  set e₁ := leadingDigit b k₁
  set e₂ := leadingDigit b k₂
  have he₁1 : 1 ≤ e₁ := one_le_leadingDigit (by omega) hc₁.2.1
  have he₁b : e₁ < b := leadingDigit_lt (by omega) hc₁.2.1
  have he₂1 : 1 ≤ e₂ := one_le_leadingDigit (by omega) hc₂.2.1
  have he₂b : e₂ < b := leadingDigit_lt (by omega) hc₂.2.1
  set y := k % b
  have hyb : y < b := Nat.mod_lt k (by omega)
  set M := k + y * b
  have hk₁_eq : k₁ = M + e₁ := by simpa [M, y, e₁, commaPair_def, add_assoc] using hc₁.2.2
  have hk₂_eq : k₂ = M + e₂ := by simpa [M, y, e₂, commaPair_def, add_assoc] using hc₂.2.2
  have he_lt : e₁ < e₂ := by omega
  have hb2 : b ^ 2 = b * b := pow_two b
  have hk₂_lt : k₂ < b ^ 2 := by
    by_contra hge
    have hk₂_val : k₂ = k + y * b + e₂ := hk₂_eq
    have hlt2 : k₂ < 2 * b ^ 2 := by
      zify [show 1 ≤ b by omega] at hk₂_val hkb2 hyb he₂b ⊢; nlinarith
    have hhi2 : k₂ < (1 + 1) * b ^ 2 := by
      have : (1 + 1) * b ^ 2 = 2 * b ^ 2 := by ring
      omega
    have : e₂ = 1 := by
      simpa [e₂] using
        leadingDigit_eq_of_le_of_lt (k := 2) (by omega) le_rfl (by omega)
          (by rw [one_mul]; omega) hhi2
    omega
  have hk₁_ge : b ≤ k₁ := by
    by_contra hltb
    have : e₁ = k₁ := leadingDigit_of_lt (by omega : k₁ < b)
    omega
  have hlog₁ : Nat.log b k₁ = 1 := le_antisymm
    (Nat.le_of_lt_succ
      ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr (by simpa using (lt_trans hlt hk₂_lt))))
    ((Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by simpa using hk₁_ge))
  have hlog₂ : Nat.log b k₂ = 1 := le_antisymm
    (Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr (by simpa using hk₂_lt)))
    ((Nat.le_log_iff_pow_le (by omega) (by omega)).mpr
      (by simpa using (le_of_lt (lt_of_le_of_lt hk₁_ge hlt))))
  have hk₁_bounds : e₁ * b ≤ k₁ ∧ k₁ < (e₁ + 1) * b := by
    obtain ⟨heq, hmod⟩ := leadingDigit_mul_pow_add_mod (b := b) (n := k₁) (by omega)
    rw [hlog₁, pow_one] at heq hmod
    have hmul : (e₁ + 1) * b = e₁ * b + b := by ring
    dsimp [e₁] at *; exact ⟨by omega, by omega⟩
  have hk₂_bounds : e₂ * b ≤ k₂ ∧ k₂ < (e₂ + 1) * b := by
    obtain ⟨heq, hmod⟩ := leadingDigit_mul_pow_add_mod (b := b) (n := k₂) (by omega)
    rw [hlog₂, pow_one] at heq hmod
    have hmul : (e₂ + 1) * b = e₂ * b + b := by ring
    dsimp [e₂] at *; exact ⟨by omega, by omega⟩
  have he₂_eq : e₂ = e₁ + 1 := by
    by_contra hne2
    have hmul : (e₁ + 2) * b ≤ e₂ * b := Nat.mul_le_mul_right b (by omega)
    have hmul2 : (e₁ + 2) * b = (e₁ + 1) * b + b := by ring
    omega
  have he₂_mul : e₂ * b = (e₁ + 1) * b := by rw [he₂_eq]
  have hM_eq : M + e₁ + 1 = (e₁ + 1) * b := by omega
  set w := k / b
  have hkx : w * b + y = k := Nat.div_add_mod' k b
  have hMeq' : (w + y) * b + (y + e₁ + 1) = (e₁ + 1) * b := by
    dsimp [M] at hM_eq; rw [← hkx] at hM_eq; linarith
  have hy_e : y + e₁ + 1 = b := by
    by_contra hne3
    rcases lt_or_gt_of_ne hne3 with hlt3 | hgt3
    · have hlt_w : w + y < e₁ + 1 :=
        Nat.lt_of_mul_lt_mul_right (show (w + y) * b < (e₁ + 1) * b by omega)
      have hm1 : (w + y + 1) * b ≤ (e₁ + 1) * b := Nat.mul_le_mul_right b (by omega)
      have hm2 : (w + y + 1) * b = (w + y) * b + b := by ring
      omega
    · have hm3 : (w + y + 1) * b = (w + y) * b + b := by ring
      have hlt_w : w + y + 1 < e₁ + 1 :=
        Nat.lt_of_mul_lt_mul_right (show (w + y + 1) * b < (e₁ + 1) * b by linarith)
      have hm4 : (w + y + 2) * b ≤ (e₁ + 1) * b := Nat.mul_le_mul_right b (by omega)
      have hm5 : (w + y + 2) * b = (w + y) * b + 2 * b := by ring
      omega
  have hw_mul : (w + y + 1) * b = (e₁ + 1) * b := by linarith
  have hw_cancel : w + y + 1 = e₁ + 1 := Nat.mul_right_cancel (by omega : 0 < b) hw_mul
  have hk₁_lt' : e₁ * b + (y + e₁) < e₁ * b + b := by
    have : e₁ * b + b = (e₁ + 1) * b := by ring
    dsimp [M] at hk₁_eq; linarith [hk₁_bounds.2]
  have hy_e_lt : y + e₁ < b := by omega
  dsimp [e₁, w, y] at *
  have := Nat.zero_le (k / b)
  refine ⟨k % b, by omega, by omega, ?_⟩
  rw [branchTwoDigitValue, show b - 1 - 2 * (k % b) = k / b by omega, hkx]

private lemma branch_multi_digit_bounds {b k k₁ k₂ : ℕ} (hb : 3 ≤ b) (hk1 : 1 ≤ k)
    (hL2 : 2 ≤ Nat.log b k) (hc₁ : IsCommaChild b k k₁) (hc₂ : IsCommaChild b k k₂)
    (hlt : k₁ < k₂) :
    leadingDigit b k + 1 < b ∧
      k + (k % b) * b + leadingDigit b k + 1 = (leadingDigit b k + 1) * b ^ Nat.log b k := by
  set L := Nat.log b k
  set f := leadingDigit b k
  have hf1 : 1 ≤ f := one_le_leadingDigit (by omega) hk1
  have hfb : f < b := leadingDigit_lt (by omega) hk1
  set e₁ := leadingDigit b k₁
  set e₂ := leadingDigit b k₂
  have he₁1 : 1 ≤ e₁ := one_le_leadingDigit (by omega) hc₁.2.1
  have he₂b : e₂ < b := leadingDigit_lt (by omega) hc₂.2.1
  set y := k % b
  have hyb : y < b := Nat.mod_lt k (by omega)
  set M := k + y * b
  have hk₁_eq : k₁ = M + e₁ := by simpa [M, y, e₁, commaPair_def, add_assoc] using hc₁.2.2
  have hk₂_eq : k₂ = M + e₂ := by simpa [M, y, e₂, commaPair_def, add_assoc] using hc₂.2.2
  have he_lt : e₁ < e₂ := by omega
  have hb2L : b ^ 2 ≤ b ^ L := Nat.pow_le_pow_right (by omega) hL2
  obtain ⟨hkeq, hkmodL⟩ := leadingDigit_mul_pow_add_mod (b := b) (n := k) (by omega)
  change f * b ^ L + k % b ^ L = k at hkeq; change k % b ^ L < b ^ L at hkmodL
  have hk₁_lo : f * b ^ L ≤ k₁ :=
    Nat.le_trans (Nat.le_add_right _ _) (by dsimp [M] at hk₁_eq; rw [hkeq, hk₁_eq]; omega)
  have hk₂_hi : k₂ < (f + 2) * b ^ L := by
    have hyf : y * b + e₂ < b ^ 2 := by
      rw [pow_two]; zify [show 1 ≤ b by omega] at hyb he₂b ⊢; nlinarith
    have hmul : (f + 2) * b ^ L = (f + 1) * b ^ L + b ^ L := by ring
    have hmul1 : (f + 1) * b ^ L = f * b ^ L + b ^ L := by ring
    dsimp [M, f] at hk₂_eq; omega
  have hk₁_hi : k₁ < (f + 1) * b ^ L := by
    by_contra hge
    have hge1 : (f + 1) * b ^ L ≤ k₁ := by omega
    have hge2 : (f + 1) * b ^ L ≤ k₂ := by omega
    rcases lt_or_ge (f + 1) b with hf1b | hf1b
    · have h2_hi : k₂ < (f + 1 + 1) * b ^ L := by
        have : (f + 1 + 1) * b ^ L = (f + 2) * b ^ L := by ring
        omega
      have h1 := leadingDigit_eq_of_le_of_lt (k := L) (by omega) (by omega) hf1b hge1
        (lt_trans hlt h2_hi)
      have h2 := leadingDigit_eq_of_le_of_lt (k := L) (by omega) (by omega) hf1b hge2 h2_hi
      change e₁ = f + 1 at h1; change e₂ = f + 1 at h2; omega
    · have hfeq : f + 1 = b := by omega
      have h2_lo : 1 * b ^ (L + 1) ≤ k₂ := by
        calc 1 * b ^ (L + 1) = b * b ^ L := by rw [one_mul, pow_succ']
          _ = (f + 1) * b ^ L := by rw [hfeq]
          _ ≤ k₂ := hge2
      have h2_hi : k₂ < (1 + 1) * b ^ (L + 1) := by
        have : (1 + 1) * b ^ (L + 1) = 2 * b ^ (L + 1) := by ring
        rw [pow_succ']; nlinarith
      have h2 := leadingDigit_eq_of_le_of_lt (k := L + 1) (by omega) le_rfl (by omega) h2_lo h2_hi
      change e₂ = 1 at h2; omega
  have hk₂_lo : (f + 1) * b ^ L ≤ k₂ := by
    by_contra hlt2
    have hlt2' : k₂ < (f + 1) * b ^ L := by omega
    have h1 := leadingDigit_eq_of_le_of_lt (k := L) (by omega) hf1 hfb hk₁_lo hk₁_hi
    have h2 := leadingDigit_eq_of_le_of_lt (k := L) (by omega) hf1 hfb
      (le_of_lt (lt_of_le_of_lt hk₁_lo hlt)) hlt2'
    change e₁ = f at h1; change e₂ = f at h2; omega
  have he₁_eq : e₁ = f := by
    simpa [e₁] using leadingDigit_eq_of_le_of_lt (k := L) (by omega) hf1 hfb hk₁_lo hk₁_hi
  have hfb2 : f + 1 < b := by
    by_contra hge
    have hfeq : f + 1 = b := by omega
    have h2_lo : 1 * b ^ (L + 1) ≤ k₂ := by
      calc 1 * b ^ (L + 1) = b * b ^ L := by rw [one_mul, pow_succ']
        _ = (f + 1) * b ^ L := by rw [hfeq]
        _ ≤ k₂ := hk₂_lo
    have h2_hi : k₂ < (1 + 1) * b ^ (L + 1) := by
      have : (1 + 1) * b ^ (L + 1) = 2 * b ^ (L + 1) := by ring
      rw [pow_succ']; nlinarith
    have h2 := leadingDigit_eq_of_le_of_lt (k := L + 1) (by omega) le_rfl (by omega) h2_lo h2_hi
    change e₂ = 1 at h2; omega
  have he₂_eq : e₂ = f + 1 := by
    simpa [e₂] using
      leadingDigit_eq_of_le_of_lt (k := L) (by omega) (by omega) hfb2 hk₂_lo hk₂_hi
  dsimp [M, y, f] at *; exact ⟨hfb2, by omega⟩

private lemma branch_multi_digit_of_two_le_log {b k k₁ k₂ : ℕ} (hb : 3 ≤ b) (hk1 : 1 ≤ k)
    (hL2 : 2 ≤ Nat.log b k) (hc₁ : IsCommaChild b k k₁) (hc₂ : IsCommaChild b k k₂)
    (hlt : k₁ < k₂) :
    ∃ d i, 1 ≤ d ∧ d ≤ b - 2 ∧ k = branchMultiDigitValue b d i := by
  obtain ⟨hfb2, hM_eq⟩ := branch_multi_digit_bounds hb hk1 hL2 hc₁ hc₂ hlt
  set L := Nat.log b k
  set f := leadingDigit b k
  have hf1 : 1 ≤ f := one_le_leadingDigit (by omega) hk1
  have hyb : k % b < b := Nat.mod_lt k (by omega)
  obtain ⟨hkeq, hkmodL⟩ := leadingDigit_mul_pow_add_mod (b := b) (n := k) (by omega)
  change f * b ^ L + k % b ^ L = k at hkeq; change k % b ^ L < b ^ L at hkmodL
  obtain ⟨i, hi_eq⟩ : ∃ i, L = i + 2 := ⟨L - 2, by omega⟩
  rw [hi_eq] at hM_eq hkeq hkmodL
  set r := k - f * b ^ (i + 2)
  have hrb : r < b ^ (i + 2) := by dsimp [r]; have := Nat.zero_le (k % b ^ (i + 2)); omega
  set q := r / b ^ 2
  set t := r % b ^ 2
  set x := t / b
  have ht_lt : t < b ^ 2 := Nat.mod_lt r (by positivity)
  have hxb : x < b := Nat.div_lt_of_lt_mul (by simpa [pow_two] using ht_lt)
  have hq_rem : q * b ^ 2 + t = r := Nat.div_add_mod' r (b ^ 2)
  have ht_rem : x * b + t % b = t := Nat.div_add_mod' t b
  have ht_mod : t % b = k % b := by
    have hdvd2 : b ∣ f * b ^ (i + 2) := dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) f
    have hdvdq : b ∣ q * b ^ 2 := dvd_mul_of_dvd_right (dvd_pow_self b (by omega)) q
    have hk_decomp : k = (f * b ^ (i + 2) + q * b ^ 2) + t := by
      dsimp [r] at hq_rem; have := Nat.zero_le (k % b ^ (i + 2)); omega
    rw [hk_decomp, Nat.add_mod,
      Nat.dvd_iff_mod_eq_zero.mp (dvd_add hdvd2 hdvdq), zero_add, Nat.mod_mod]
  have hk_decomp : k = f * b ^ (i + 2) + q * b ^ 2 + x * b + k % b := by
    rw [← ht_mod]; dsimp [r] at hq_rem
    have := Nat.zero_le (k % b ^ (i + 2)); have := Nat.zero_le (t % b); omega
  have hrem_eq : q * b ^ 2 + (x + k % b) * b + (k % b + f + 1) = b ^ i * b ^ 2 := by
    have hbi2 : b ^ (i + 2) = b ^ i * b ^ 2 := by rw [← pow_add, Nat.add_comm i 2]
    have hM_eq' : (f * b ^ (i + 2) + q * b ^ 2 + x * b + k % b) + (k % b) * b + f + 1 =
        (f + 1) * b ^ (i + 2) := by rw [← hk_decomp]; exact hM_eq
    rw [add_mul, one_mul, hbi2] at hM_eq'; linarith
  have hsmall : (x + k % b) * b + (k % b + f + 1) < 2 * b ^ 2 := by
    rw [pow_two]; zify [show 1 ≤ b by omega] at hxb hyb hfb2 ⊢; nlinarith
  have hq_lt1 : q * b ^ 2 < b ^ i * b ^ 2 := by omega
  have hq_lt2 : b ^ i * b ^ 2 < (q + 2) * b ^ 2 := by
    have : (q + 2) * b ^ 2 = q * b ^ 2 + 2 * b ^ 2 := by ring
    omega
  have hq1 : q < b ^ i := Nat.lt_of_mul_lt_mul_right hq_lt1
  have hq2 : b ^ i < q + 2 := Nat.lt_of_mul_lt_mul_right hq_lt2
  have hq_eq : q + 1 = b ^ i := by omega
  have htail_eq : (x + k % b) * b + (k % b + f + 1) = b * b := by
    have h1 : b ^ i * b ^ 2 = q * b ^ 2 + b ^ 2 := by rw [← hq_eq, add_mul, one_mul]
    have h2 : b ^ 2 = b * b := pow_two b
    omega
  have hxy_lt1 : x + k % b < b := Nat.lt_of_mul_lt_mul_right (show (x + k % b) * b < b * b by omega)
  have hxy_lt2 : b < x + k % b + 2 := by
    have : b * b < (x + k % b + 2) * b := by
      have : (x + k % b + 2) * b = (x + k % b) * b + 2 * b := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hxy_eq : x + k % b + 1 = b := by omega
  have hyf_eq : k % b + f + 1 = b := by
    have : b * b = ((x + k % b) + 1) * b := by rw [hxy_eq]
    have : ((x + k % b) + 1) * b = (x + k % b) * b + b := by ring
    omega
  have hy_eq : k % b = b - 1 - f := by omega
  have hx_eq : x = f := by omega
  refine ⟨f, i, hf1, by omega, ?_⟩
  rw [branchMultiDigitValue, hk_decomp, hy_eq, hx_eq]
  have hbi : 1 ≤ b ^ i := Nat.one_le_pow i b (by omega)
  rw [show q = b ^ i - 1 by omega]
  have hbi2 : b ^ (i + 2) - b ^ 2 = (b ^ i - 1) * b ^ 2 := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.add_comm i 2]
  omega

private lemma exists_branch_of_card_commaChildren_eq_two {b k : ℕ} (hb : 3 ≤ b) (hk1 : 1 ≤ k)
    (hcard : (commaChildren b k).card = 2) :
    (∃ x, 1 ≤ x ∧ x ≤ (b - 1) / 2 ∧ k = branchTwoDigitValue b x) ∨
      (∃ d i, 1 ≤ d ∧ d ≤ b - 2 ∧ k = branchMultiDigitValue b d i) := by
  have h1lt : 1 < (commaChildren b k).card := by omega
  obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp h1lt
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this k₂ hk₂ k₁ hk₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hc₁ := mem_commaChildren_iff.mp hk₁
  have hc₂ := mem_commaChildren_iff.mp hk₂
  rcases lt_or_ge (Nat.log b k) 2 with hL2 | hL2
  · have hkb2 : k < b ^ 2 := by
      simpa using (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mp hL2
    exact Or.inl (branch_two_digit_of_lt_sq hb hk1 hkb2 hc₁ hc₂ hlt)
  · exact Or.inr (branch_multi_digit_of_two_le_log hb hk1 hL2 hc₁ hc₂ hlt)

/-- **Theorem 5.2 (Branch-point classification)**: in base `b ≥ 2`, a positive integer `k` has
two comma-children if and only if either `k = branchTwoDigitValue b x` (`1 ≤ x ≤ (b - 1) / 2`) or
`k = branchMultiDigitValue b d i` (`1 ≤ d ≤ b - 2`, `i ≥ 0`). -/
theorem card_commaChildren_eq_two_iff {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    (commaChildren b k).card = 2 ↔
      (∃ x, 1 ≤ x ∧ x ≤ (b - 1) / 2 ∧ k = branchTwoDigitValue b x) ∨
        (∃ d i, 1 ≤ d ∧ d ≤ b - 2 ∧ k = branchMultiDigitValue b d i) := by
  rcases eq_or_lt_of_le hb with rfl | hb3
  · constructor
    · intro hcard
      have hinj : Set.InjOn (leadingDigit 2) (commaChildren 2 k) := fun a ha c hc h ↦
        leadingDigit_injective_on_commaChildren (mem_commaChildren_iff.mp ha)
          (mem_commaChildren_iff.mp hc) h
      have hsub : (commaChildren 2 k).image (leadingDigit 2) ⊆ {1} := by
        intro d hd; rcases Finset.mem_image.mp hd with ⟨m, hm, rfl⟩
        have hm1 := (mem_commaChildren_iff.mp hm).2.1
        have h1 := one_le_leadingDigit le_rfl hm1; have h2 := leadingDigit_lt le_rfl hm1
        simp; omega
      have hle1 : (commaChildren 2 k).card ≤ 1 := by
        rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card hsub).trans (by simp)
      omega
    · rintro (⟨x, hx1, hxhalf, _⟩ | ⟨d, _, hd1, hdb, _⟩) <;> omega
  · refine ⟨exists_branch_of_card_commaChildren_eq_two hb3 hk, ?_⟩
    rintro (⟨x, hx1, hxhalf, rfl⟩ | ⟨d, i, hd1, hdb, rfl⟩)
    · exact card_commaChildren_branchTwoDigitValue hb3 hx1 hxhalf
    · rw [commaChildren_branchMultiDigitValue hb3 hd1 hdb, Finset.card_pair]
      have hpi : 1 ≤ b ^ (i + 2) := Nat.one_le_pow _ _ (by omega)
      rw [add_mul, one_mul]; omega

/-- Base-`2` remark to Theorem 5.2: no positive integer has two comma-children in base `2`. -/
theorem card_commaChildren_two_ne_two (k : ℕ) : (commaChildren 2 k).card ≠ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ne_eq, card_commaChildren_eq_two_iff le_rfl (Nat.pos_of_ne_zero hk)]
    rintro (⟨x, hx1, hxhalf, _⟩ | ⟨d, _, hd1, hdb, _⟩) <;> omega

private lemma filter_card_commaChildren_eq_two {b N I : ℕ} (hb : 3 ≤ b) (hI : N < b ^ (I + 2))
    (S : Finset ℕ)
    (hS : (((Finset.Icc 1 ((b - 1) / 2)).image (branchTwoDigitValue b)) ∪
      ((Finset.Icc 1 (b - 2)).biUnion fun d ↦
        (Finset.range I).image (branchMultiDigitValue b d))).filter (· ≤ N) = S) :
    (Finset.Icc 1 N).filter (fun k ↦ (commaChildren b k).card = 2) = S := by
  rw [← hS]; ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
    Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨hk1, hkN⟩, hcard⟩
    refine ⟨?_, hkN⟩
    rcases (card_commaChildren_eq_two_iff (by omega) hk1).mp hcard with
      ⟨x, hx1, hxhalf, rfl⟩ | ⟨d, i, hd1, hdb, rfl⟩
    · exact Or.inl ⟨x, ⟨hx1, hxhalf⟩, rfl⟩
    · refine Or.inr ⟨d, ⟨hd1, hdb⟩, i, ?_, rfl⟩
      by_contra hi
      have hpow1 : b ^ (I + 2) ≤ b ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : b ^ 2 ≤ b ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hd_mul : b ^ (i + 2) ≤ d * b ^ (i + 2) := Nat.le_mul_of_pos_left _ (by omega)
      dsimp [branchMultiDigitValue] at hkN
      have := Nat.zero_le (d * b); have := Nat.zero_le (b - (1 + d)); omega
  · rintro ⟨⟨x, ⟨hx1, hxhalf⟩, rfl⟩ | ⟨d, ⟨hd1, hdb⟩, i, _, rfl⟩, hkN⟩
    · exact ⟨⟨by dsimp [branchTwoDigitValue]; have := Nat.zero_le ((b - 1 - 2 * x) * b); omega,
        hkN⟩, card_commaChildren_branchTwoDigitValue hb hx1 hxhalf⟩
    · have hk1 : 1 ≤ branchMultiDigitValue b d i := by
        dsimp [branchMultiDigitValue]
        have hp2 : b ^ 2 ≤ b ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h1 : 1 ≤ d * b ^ (i + 2) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega)); omega
      refine ⟨⟨hk1, hkN⟩, ?_⟩
      rw [commaChildren_branchMultiDigitValue hb hd1 hdb, Finset.card_pair]
      have hpi : 1 ≤ b ^ (i + 2) := Nat.one_le_pow _ _ (by omega); rw [add_mul, one_mul]; omega

/-- Base-`3` branch-point prefix `\eqref{Eq5.7}` (`1; 111, 1211, 12211, 122211, 1222211` in base
`3`). -/
theorem branchPoints_base_three_eq :
    (Finset.Icc 1 1500).filter (fun k ↦ (commaChildren 3 k).card = 2) =
      {1, 13, 49, 157, 481, 1453} :=
  filter_card_commaChildren_eq_two (I := 5) (by omega) (by decide) _ (by decide)

/-- Base-`4` branch-point prefix `\eqref{Eq5.7}` (`11; 112, 221, 1312, 2321, 13312, 23321` in base
`4`). -/
theorem branchPoints_base_four_eq :
    (Finset.Icc 1 800).filter (fun k ↦ (commaChildren 4 k).card = 2) =
      {5, 22, 41, 118, 185, 502, 761} :=
  filter_card_commaChildren_eq_two (I := 3) (by omega) (by decide) _ (by decide)

/-- Base-`5` branch-point prefix `\eqref{Eq5.7}` (`2, 21; 113, 222, 331, 1413, 2422, 3431` in base
`5`). -/
theorem branchPoints_base_five_eq :
    (Finset.Icc 1 500).filter (fun k ↦ (commaChildren 5 k).card = 2) =
      {2, 11, 33, 62, 91, 233, 362, 491} :=
  filter_card_commaChildren_eq_two (I := 2) (by omega) (by decide) _ (by decide)

/-- Base-`6` branch-point prefix `\eqref{Eq5.7}` (`12, 31; 114, 223, 332, 441, 1514, 2523` in base
`6`). -/
theorem branchPoints_base_six_eq :
    (Finset.Icc 1 650).filter (fun k ↦ (commaChildren 6 k).card = 2) =
      {8, 19, 46, 87, 128, 169, 406, 627} :=
  filter_card_commaChildren_eq_two (I := 2) (by omega) (by decide) _ (by decide)

/-- Base-`10` branch-point prefix `\eqref{Eq4.7}`. -/
theorem branchPoints_base_ten_eq :
    (Finset.Icc 1 4000).filter (fun k ↦ (commaChildren 10 k).card = 2) =
      {14, 33, 52, 71, 118, 227, 336, 445, 554, 663, 772, 881, 1918, 2927, 3936} :=
  filter_card_commaChildren_eq_two (I := 2) (by omega) (by decide) _ (by decide)

/-! ### Subsection 5.3: Numbers without predecessors and roots of `G_c` -/

private lemma branchMultiDigitValue_pred_eq {b c j : ℕ} (hb : 3 ≤ b) (hc2 : 2 ≤ c)
    (hcb : c ≤ b - 1) :
    branchMultiDigitValue b (c - 1) j = c * b ^ (j + 2) - b ^ 2 + c * (b - 1) := by
  dsimp [branchMultiDigitValue]
  have hp2 : b ^ 2 ≤ b ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcbp2 : b ^ 2 ≤ c * b ^ (j + 2) := le_trans hp2 (Nat.le_mul_of_pos_left _ (by omega))
  zify [show 1 ≤ b by omega, hp2, hcbp2, show 1 ≤ c by omega, show c - 1 ≤ b - 1 by omega]
  rw [pow_add, pow_two]; ring

/-- For `b ≥ 3`, `i ≥ 2`, and `2 ≤ c ≤ b - 1`, `n = c * b ^ i` is a comma-child of
`k = c * b ^ i - b ^ 2 + c * (b - 1)`. -/
theorem isCommaChild_branchMultiDigitValue_pred {b c i : ℕ} (hb : 3 ≤ b) (hi : 2 ≤ i)
    (hc2 : 2 ≤ c) (hcb : c ≤ b - 1) :
    IsCommaChild b (c * b ^ i - b ^ 2 + c * (b - 1)) (c * b ^ i) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  have h2 : ((c - 1) + 1) * b ^ (j + 2) = c * b ^ (j + 2) := by congr 1; omega
  rw [← branchMultiDigitValue_pred_eq hb hc2 hcb, ← h2]
  exact mem_commaChildren_iff.mp
    (by rw [commaChildren_branchMultiDigitValue hb (by omega) (by omega)]; simp)

/-- For `b ≥ 3`, `i ≥ 2`, and `2 ≤ c ≤ b - 1`, `c * b ^ i - 1` is also a comma-child of
`c * b ^ i - b ^ 2 + c * (b - 1)`. -/
theorem isCommaChild_branchMultiDigitValue_pred_sub_one {b c i : ℕ} (hb : 3 ≤ b) (hi : 2 ≤ i)
    (hc2 : 2 ≤ c) (hcb : c ≤ b - 1) :
    IsCommaChild b (c * b ^ i - b ^ 2 + c * (b - 1)) (c * b ^ i - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  have h2 : (c - 1) * b ^ (j + 2) + (b ^ (j + 2) - 1) = c * b ^ (j + 2) - 1 := by
    have hpi : 1 ≤ b ^ (j + 2) := Nat.one_le_pow _ _ (by omega)
    have hcpi : 1 ≤ c * b ^ (j + 2) := Nat.mul_pos (by omega) hpi
    zify [hpi, hcpi, show 1 ≤ c by omega]; rw [pow_add, pow_two]; ring
  rw [← branchMultiDigitValue_pred_eq hb hc2 hcb, ← h2]
  exact mem_commaChildren_iff.mp
    (by rw [commaChildren_branchMultiDigitValue hb (by omega) (by omega)]; simp)

/-- No number of the form `c * b ^ i` (`b ≥ 3`, `i ≥ 2`, `2 ≤ c ≤ b - 1`) is a comma-successor. -/
theorem not_isCommaSuccessor_mul_pow {b c i : ℕ} (hb : 3 ≤ b) (hi : 2 ≤ i) (hc2 : 2 ≤ c)
    (hcb : c ≤ b - 1) (k : ℕ) : ¬ IsCommaSuccessor b k (c * b ^ i) := by
  intro hsucc
  obtain rfl := isCommaChild_left_unique (by omega) hsucc.isCommaChild
    (isCommaChild_branchMultiDigitValue_pred hb hi hc2 hcb)
  have hle := hsucc.le (isCommaChild_branchMultiDigitValue_pred_sub_one hb hi hc2 hcb)
  have hpos : 1 ≤ c * b ^ i := Nat.mul_pos (by omega) (Nat.pow_pos (by omega)); omega

/-- **Theorem 5.5**: in base `b ≥ 2`, every integer `n ≥ b ^ 2` is a comma-child of some `k`. -/
theorem exists_isCommaChild_of_sq_le {b n : ℕ} (hb : 2 ≤ b) (hn : b ^ 2 ≤ n) :
    ∃ k, IsCommaChild b k n := by
  have h1 : 1 ≤ n := le_trans (Nat.pow_pos (by omega)) hn
  refine (exists_isCommaChild_iff_one_le_commaParentInt hb h1).mpr ?_
  rw [commaParentInt_eq_nat_sub]
  have hmod : (n - leadingDigit b n) % b ≤ b - 1 := by
    have := Nat.mod_lt (n - leadingDigit b n) (by omega : 0 < b); omega
  have hld : leadingDigit b n ≤ b - 1 := by have := leadingDigit_lt hb h1; omega
  have hb2 : b ^ 2 = (b - 1) * b + (b - 1) + 1 := by rw [pow_two]; zify [show 1 ≤ b by omega]; ring
  have hmul : ((n - leadingDigit b n) % b) * b ≤ (b - 1) * b := Nat.mul_le_mul_right b hmod
  omega

/-- **Theorem 5.4**: in base `b ≥ 3`, an integer `n ≥ b ^ 2 - 1` has no comma-successor predecessor
if and only if `n = c * b ^ i` for some `i ≥ 2` and `2 ≤ c ≤ b - 1`. -/
theorem forall_not_isCommaSuccessor_iff {b n : ℕ} (hb : 3 ≤ b) (hn : b ^ 2 - 1 ≤ n) :
    (∀ k, ¬ IsCommaSuccessor b k n) ↔ ∃ c i, 2 ≤ i ∧ 2 ≤ c ∧ c ≤ b - 1 ∧ n = c * b ^ i := by
  refine ⟨fun hno ↦ ?_,
    by rintro ⟨c, i, hi, hc2, hcb, rfl⟩ k; exact not_isCommaSuccessor_mul_pow hb hi hc2 hcb k⟩
  have hb2_eq : b ^ 2 = (b - 1) * b + b := by rw [pow_two]; zify [show 1 ≤ b by omega]; ring
  have hne_sub : n ≠ b ^ 2 - 1 := by
    rintro rfl
    set k := (b - 1) * b
    have hk1 : 1 ≤ k := Nat.mul_pos (by omega) (by omega)
    have hkmod : k % b = 0 := Nat.mul_mod_left (b - 1) b
    have hch : IsCommaChild b k (b ^ 2 - 1) := by
      refine ⟨hk1, by omega, ?_⟩
      have hld : leadingDigit b (b ^ 2 - 1) = b - 1 := leadingDigit_eq_of_le_of_lt (k := 1)
        (by omega) (by omega) (by omega) (by rw [pow_one]; omega)
        (by rw [pow_one, Nat.sub_add_cancel (by omega), ← pow_two]; omega)
      rw [commaPair_def, hkmod, hld]; simp only [k]; omega
    refine hno k ⟨hch, fun m hm ↦ ?_⟩
    have hm1 := hm.2.1
    have hmeq : m = k + leadingDigit b m := by simpa [commaPair_def, hkmod] using hm.2.2
    have hld_ge : b - 1 ≤ leadingDigit b m := by
      by_contra hlt
      have h1 := one_le_leadingDigit (by omega : 2 ≤ b) hm1
      have hhi_m : m < ((b - 1) + 1) * b ^ 1 := by
        have : ((b - 1) + 1) * b ^ 1 = (b - 1) * b + b := by rw [pow_one]; ring
        simp only [k] at hmeq; omega
      have hld_m : leadingDigit b m = b - 1 := leadingDigit_eq_of_le_of_lt (k := 1)
        (by omega) (by omega) (by omega) (by rw [pow_one]; omega) hhi_m
      omega
    simp only [k] at hmeq; omega
  obtain ⟨k, hkn⟩ := exists_isCommaChild_of_sq_le (by omega) (by omega : b ^ 2 ≤ n)
  have hk1 : 1 ≤ k := hkn.1
  have hnot_min : ¬ (∀ m, IsCommaChild b k m → n ≤ m) := fun hmin ↦ hno k ⟨hkn, hmin⟩
  push Not at hnot_min
  obtain ⟨m, hkm, hmn⟩ := hnot_min
  have hcard2 : (commaChildren b k).card = 2 := by
    refine le_antisymm (card_commaChildren_le_two (by omega) hk1) ?_
    calc 2 = ({m, n} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
      _ ≤ (commaChildren b k).card := Finset.card_le_card fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact mem_commaChildren_iff.mpr (by assumption)
  rcases (card_commaChildren_eq_two_iff (by omega) hk1).mp hcard2 with
    ⟨x, hx1, hxhalf, rfl⟩ | ⟨d, j, hd1, hdb, rfl⟩
  · exfalso
    have hk_mod : branchTwoDigitValue b x % b = x := by
      dsimp [branchTwoDigitValue]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hneq : n = (b - 1 - x) * b + (x + leadingDigit b n) := by
      have h1 := hkn.2.2; rw [commaPair_def, hk_mod] at h1; dsimp [branchTwoDigitValue] at h1
      zify [show 1 ≤ b by omega, show 2 * x ≤ b - 1 by omega, show x ≤ b - 1 by omega] at h1 ⊢
      linarith
    have hldn : leadingDigit b n < b := leadingDigit_lt (by omega) hkn.2.1
    have hmul : (b - 1 - x) * b ≤ (b - 2) * b := Nat.mul_le_mul_right b (by omega)
    have hb2_2 : b ^ 2 = (b - 2) * b + 2 * b := by rw [pow_two]; zify [show 2 ≤ b by omega]; ring
    omega
  · have hmem := mem_commaChildren_iff.mpr hkn
    rw [commaChildren_branchMultiDigitValue (by omega) hd1 hdb] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exfalso
      have hmem_m := mem_commaChildren_iff.mpr hkm
      rw [commaChildren_branchMultiDigitValue (by omega) hd1 hdb] at hmem_m
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_m
      have hpi : 1 ≤ b ^ (j + 2) := Nat.one_le_pow _ _ (by omega)
      rcases hmem_m with rfl | rfl
      · exact lt_irrefl _ hmn
      · rw [add_mul, one_mul] at hmn; omega
    · exact ⟨d + 1, j + 2, by omega, by omega, by omega, rfl⟩

/-- Base-`2` remark to Theorem 5.4: for `n ≥ 1`, `n` has no comma-successor predecessor if and
only if `n = 1 ∨ n = 2`. -/
theorem forall_not_isCommaSuccessor_two_iff {n : ℕ} (hn : 1 ≤ n) :
    (∀ k, ¬ IsCommaSuccessor 2 k n) ↔ n = 1 ∨ n = 2 := by
  have hld2 : ∀ z, 1 ≤ z → leadingDigit 2 z = 1 := fun z hz ↦ by
    have := one_le_leadingDigit le_rfl hz; have := leadingDigit_lt le_rfl hz; omega
  constructor
  · intro hno
    rcases le_or_gt n 2 with hle | hgt
    · omega
    · exfalso
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine hno (2 * m - 3) ⟨⟨by omega, hn, ?_⟩, fun z hz ↦ ?_⟩
        · have hmod : (2 * m - 3) % 2 = 1 := by omega
          rw [commaPair_def, hmod, hld2 _ hn]; omega
        · have hmod : (2 * m - 3) % 2 = 1 := by omega
          have hz_eq := hz.2.2; rw [commaPair_def, hmod, hld2 z hz.2.1] at hz_eq; omega
      · refine hno (2 * m) ⟨⟨by omega, hn, ?_⟩, fun z hz ↦ ?_⟩
        · have hmod : (2 * m) % 2 = 0 := by omega
          rw [commaPair_def, hmod, hld2 _ hn]; omega
        · have hmod : (2 * m) % 2 = 0 := by omega
          have hz_eq := hz.2.2; rw [commaPair_def, hmod, hld2 z hz.2.1] at hz_eq; omega
  · rintro (rfl | rfl) k hk
    · have := lt_of_isCommaChild le_rfl hk.isCommaChild; have := hk.isCommaChild.1; omega
    · have h1 := hk.isCommaChild.1; have hlt := lt_of_isCommaChild le_rfl hk.isCommaChild
      obtain rfl : k = 1 := by omega
      exact absurd hk.isCommaChild (by decide)

/-- Base-`10` remark to Theorem 5.4: there are `54` positive integers less than `99` with no
comma-successor predecessor. -/
theorem card_no_successor_parent_ten_lt_ninety_nine :
    ((Finset.Icc 1 98).filter (fun n ↦ commaSuccessorParent? 10 n = none)).card = 54 := by decide

/-- In base `b ≥ 2`, every root (in-degree-`0` vertex) of `commaChildGraph b` lies in
`[1, b ^ 2 - 1]`. -/
theorem rootSet_commaChildGraph_subset {b : ℕ} (hb : 2 ≤ b) :
    (commaChildGraph b).rootSet ⊆ {n : ℕ+ | n.val ≤ b ^ 2 - 1} := by
  rintro ⟨n, hn_pos⟩ hn; change n ≤ b ^ 2 - 1; by_contra hgt
  obtain ⟨k, hkn⟩ := exists_isCommaChild_of_sq_le hb (by omega : b ^ 2 ≤ n)
  exact hn ⟨k, hkn.1⟩ hkn

/-- Computable finite set of roots of `commaChildGraph b` in `ℕ+` (`1 ≤ n ≤ b ^ 2 - 1`). -/
def commaChildRootsFinset (b : ℕ) : Finset ℕ+ :=
  (((Finset.Icc 1 (b ^ 2 - 1)).filter (fun n ↦ commaChildParent? b n = none)).subtype
    (fun n ↦ 0 < n)).map ⟨fun x ↦ ⟨x.1, x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩
theorem commaChildRootsFinset_def (b : ℕ) :
    commaChildRootsFinset b =
      (((Finset.Icc 1 (b ^ 2 - 1)).filter (fun n ↦ commaChildParent? b n = none)).subtype
        (fun n ↦ 0 < n)).map
        ⟨fun x ↦ ⟨x.1, x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩ := rfl

/-- For `b ≥ 2`, the coercion of `commaChildRootsFinset b` equals `(commaChildGraph b).rootSet`. -/
theorem coe_commaChildRootsFinset {b : ℕ} (hb : 2 ≤ b) :
    (commaChildRootsFinset b : Set ℕ+) = (commaChildGraph b).rootSet := by
  ext n
  simp only [Finset.mem_coe, commaChildRootsFinset, Finset.mem_map, Finset.mem_subtype,
    Finset.mem_filter, Finset.mem_Icc, commaChildParent?_eq_none_iff, mem_rootSet_iff, isSource_iff,
    commaChildGraph_adj]
  refine ⟨?_, fun hsrc ↦ ?_⟩
  · rintro ⟨⟨m, hm⟩, ⟨_, hno⟩, rfl⟩ k hk; exact hno k.val hk
  · have hle : n.val ≤ b ^ 2 - 1 := rootSet_commaChildGraph_subset hb hsrc
    refine ⟨⟨n.val, n.pos⟩, ⟨⟨n.pos, hle⟩, fun k hk ↦ hsrc ⟨k, hk.1⟩ hk⟩, Subtype.ext rfl⟩

/-- Exact list `\eqref{Eq4.6}` of the `50` roots of `commaChildGraph 10`. -/
theorem commaChildRootsFinset_ten_eq :
    (commaChildRootsFinset 10).map ⟨Subtype.val, Subtype.val_injective⟩ =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 30,
       31, 32, 37, 38, 39, 40, 41, 42, 43, 49, 50, 51, 52, 53, 54, 62, 63, 64, 65, 74, 75, 76, 86,
       87, 98} := by decide

private lemma card_commaChildRootsFinset_ten : (commaChildRootsFinset 10).card = 50 :=
  (Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩).symm.trans
    (congrArg Finset.card commaChildRootsFinset_ten_eq)

/-- There are exactly `50` roots in `commaChildGraph 10`. -/
theorem ncard_rootSet_commaChildGraph_ten : (commaChildGraph 10).rootSet.ncard = 50 := by
  rw [← coe_commaChildRootsFinset (by omega), Set.ncard_coe_finset]
  exact card_commaChildRootsFinset_ten

private lemma reflTransGen_commaChildGraph_of_nat (b : ℕ) {a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (h : Relation.ReflTransGen (IsCommaChild b) a c) :
    Relation.ReflTransGen (commaChildGraph b).Adj ⟨a, ha⟩ ⟨c, hc⟩ := by
  induction h with
  | refl => exact .refl
  | @tail w z _ hwz ih => exact (ih hwz.1).tail hwz

/-- Every weakly connected component of `commaChildGraph b` contains a unique root `r` (which
reaches every vertex in that component). -/
theorem existsUnique_root_in_wcc_commaChildGraph (b : ℕ) (W : (commaChildGraph b).WCC) :
    ∃! r : ℕ+, r ∈ W.carrier ∧ (commaChildGraph b).IsSource r := by
  obtain ⟨v, hv⟩ := W.carrier_nonempty
  obtain ⟨hno, hrel⟩ := commaRootChild_spec b v.val
  set r : ℕ+ := ⟨commaRootChild b v.val, one_le_commaRootChild v.pos⟩
  have hr_src : (commaChildGraph b).IsSource r := fun k hk ↦ hno k.val hk
  have hrW : r ∈ W.carrier :=
    (toWCC_eq_of_reflTransGen (reflTransGen_commaChildGraph_of_nat b r.pos v.pos hrel)).trans hv
  refine ⟨r, ⟨hrW, hr_src⟩, fun r' ⟨hr'W, hr'⟩ ↦ ?_⟩
  exact ((isOutForest_commaChildGraph b).toWCC_eq_iff_of_mem_rootSet hr' hr_src).mp
    (hr'W.trans hrW.symm)

/-- Canonical bijection between the weakly connected components (directed rooted trees) of
`commaChildGraph b` and its root set `(commaChildGraph b).rootSet`. -/
noncomputable def wccEquivRootSetCommaChildGraph (b : ℕ) :
    (commaChildGraph b).WCC ≃ {n : ℕ+ // n ∈ (commaChildGraph b).rootSet} where
  toFun W := ⟨(existsUnique_root_in_wcc_commaChildGraph b W).choose,
    (existsUnique_root_in_wcc_commaChildGraph b W).choose_spec.1.2⟩
  invFun r := (commaChildGraph b).toWCC r.1
  left_inv W := (existsUnique_root_in_wcc_commaChildGraph b W).choose_spec.1.1
  right_inv r := Subtype.ext
    ((existsUnique_root_in_wcc_commaChildGraph b ((commaChildGraph b).toWCC r.1)).choose_spec.2
      r.1 ⟨rfl, r.2⟩).symm

/-- Fintype instance on the weakly connected components of `commaChildGraph 10`. -/
noncomputable instance instFintypeCommaChildGraphTenWCC : Fintype (commaChildGraph 10).WCC :=
  have hfin : (commaChildGraph 10).rootSet.Finite := by
    rw [← coe_commaChildRootsFinset (by omega)]; exact Finset.finite_toSet _
  @Fintype.ofEquiv _ _ hfin.fintype (wccEquivRootSetCommaChildGraph 10).symm

/-- `commaChildGraph 10` consists of `50` weakly connected components (directed rooted trees). -/
theorem card_wcc_commaChildGraph_ten : Fintype.card (commaChildGraph 10).WCC = 50 := by
  have e : (commaChildGraph 10).WCC ≃ commaChildRootsFinset 10 :=
    (wccEquivRootSetCommaChildGraph 10).trans (Equiv.subtypeEquivRight fun n ↦ by
      rw [← Finset.mem_coe, coe_commaChildRootsFinset (by omega)])
  rw [Fintype.card_congr e, Fintype.card_coe]; exact card_commaChildRootsFinset_ten

/-! ### Section 4: Base-10 graph classifications and sequence prefixes -/

private lemma isSource_and_isSink_ten_of_lt {a : ℕ} (ha : 0 < a) (ha100 : a < 100)
    (hsrc : (List.range' 1 100).all (fun m ↦ !decide (IsCommaSuccessor 10 m a)) = true)
    (hsink : (List.range' 1 200).all (fun m ↦ !decide (IsCommaSuccessor 10 a m)) = true) :
    (commaSuccessorGraph 10).IsSource ⟨a, ha⟩ ∧ (commaSuccessorGraph 10).IsSink ⟨a, ha⟩ := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hkpos := k.pos; have hlt : k.val < a := lt_of_commaSuccessorGraph_adj hk
    have h := List.all_eq_true.mp hsrc k.val (List.mem_range'.mpr ⟨k.val - 1, by omega, by omega⟩)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h hk
  · have hkpos := k.pos
    have hle := le_add_sq_sub_one_of_isCommaChild (by omega : 2 ≤ 10) hk.isCommaChild; dsimp at hle
    have h := List.all_eq_true.mp hsink k.val (List.mem_range'.mpr ⟨k.val - 1, by omega, by omega⟩)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h hk

/-- In base `10`, the isolated vertices of `commaSuccessorGraph 10` are `18, 27, 54, 63`. -/
theorem isolated_commaSuccessorGraph_ten :
    {n : ℕ+ | (commaSuccessorGraph 10).IsSource n ∧ (commaSuccessorGraph 10).IsSink n} =
      {⟨18, by decide⟩, ⟨27, by decide⟩, ⟨54, by decide⟩, ⟨63, by decide⟩} := by
  ext n; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hsrc, hsink⟩
    have hnone : commaSuccessor? 10 n.val = none := by
      rw [commaSuccessor?_eq_none_iff]; intro k' hk'
      obtain ⟨m, hm⟩ := exists_isCommaSuccessor_iff_exists_isCommaChild.mpr ⟨k', hk'⟩
      exact hsink ⟨m, hm.isCommaChild.2.1⟩ hm
    obtain ⟨i, x, hx1, hxb, hval⟩ :=
      (commaSuccessor?_eq_none_iff_exists_landmine (by omega) n.pos).mp hnone
    rcases i with _ | i
    · have hle : n.val ≤ 99 := by
        have := landmineValue_lt_pow (b := 10) (i := 0) (x := x) (by omega) hxb; omega
      have hsrc' : commaSuccessorParent? 10 n.val = none :=
        commaSuccessorParent?_eq_none_iff.mpr fun k hk ↦ hsrc ⟨k, hk.isCommaChild.1⟩ hk
      have hmem : n.val ∈ ({18, 27, 54, 63} : Finset ℕ) :=
        (by decide : (Finset.Icc 1 99).filter
          (fun m ↦ commaSuccessorParent? 10 m = none ∧ commaSuccessor? 10 m = none) =
          {18, 27, 54, 63}) ▸ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨n.pos, hle⟩, hsrc', hnone⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exact Or.inl (Subtype.ext (h.trans rfl))
      · exact Or.inr (Or.inl (Subtype.ext (h.trans rfl)))
      · exact Or.inr (Or.inr (Or.inl (Subtype.ext (h.trans rfl))))
      · exact Or.inr (Or.inr (Or.inr (Subtype.ext (h.trans rfl))))
    · exfalso
      have hge : 10 ^ 2 - 1 ≤ n.val := by
        have h1 := pow_le_landmineValue (b := 10) (i := i + 1) (x := x) (by omega) hx1
        have h2 : 10 ^ 2 ≤ 10 ^ (i + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
      obtain ⟨c, j, hj, hc2, hcb, hpow⟩ := (forall_not_isCommaSuccessor_iff (by omega) hge).mp
        (fun k hk ↦ hsrc ⟨k, hk.isCommaChild.1⟩ hk)
      have hmod1 : n.val % 10 = 9 - x := by rw [hval, landmineValue_mod (by omega) hxb]
      have hmod2 : n.val % 10 = 0 := by
        rw [hpow]; obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [pow_succ, ← mul_assoc]; exact Nat.mul_mod_left _ 10
      omega
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact isSource_and_isSink_ten_of_lt (by decide) (by decide) (by decide) (by decide)

/-- First `59` nodes of in-degree `0` in `commaSuccessorGraph 10` (`\eqref{Eq4.1}`,
OEIS A367600). -/
theorem commaSuccessorGraph_ten_sources_prefix :
    (List.range' 1 600).filter (fun n ↦ commaSuccessorParent? 10 n = none) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27,
       28, 29, 30, 31, 32, 37, 38, 39, 40, 41, 42, 43, 49, 50, 51, 52, 53, 54, 60,
       62, 63, 64, 65, 70, 74, 75, 76, 80, 86, 87, 90, 98, 200, 300, 400, 500, 600] := by decide

/-- First `19` nodes of in-degree `1` in `commaSuccessorGraph 10` (`\eqref{Eq4.2}`,
OEIS A367340). -/
theorem commaSuccessorGraph_ten_non_sources_prefix :
    (List.range' 1 59).filter (fun n ↦ (commaSuccessorParent? 10 n).isSome) =
      [11, 12, 22, 23, 24, 33, 34, 35, 36, 44, 45, 46, 47, 48, 55, 56, 57, 58, 59] := by decide

/-- First `39` landmines (nodes of out-degree `0`) in base `10` (`\eqref{Eq4.3}`, OEIS A367341). -/
theorem commaSuccessorGraph_ten_sinks_prefix :
    ((List.range 5).flatMap (fun i ↦ (List.range' 1 8).map (landmineValue 10 i))).take 39 =
      [18, 27, 36, 45, 54, 63, 72, 81, 918, 927, 936, 945, 954, 963, 972, 981, 9918, 9927,
       9936, 9945, 9954, 9963, 9972, 9981, 99918, 99927, 99936, 99945, 99954, 99963,
       99972, 99981, 999918, 999927, 999936, 999945, 999954, 999963, 999972] ∧
      ∀ n ∈ ((List.range 5).flatMap (fun i ↦ (List.range' 1 8).map (landmineValue 10 i))).take 39,
        commaSuccessor? 10 n = none := by
  refine ⟨by decide, fun n hn ↦ ?_⟩
  have hmem := List.mem_of_mem_take hn
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_range'] at hmem
  rcases hmem with ⟨i, _, x, ⟨j, hj8, rfl⟩, rfl⟩
  exact (commaSuccessor?_eq_none_iff_exists_landmine (by omega)
    (le_trans (Nat.one_le_pow _ _ (by omega)) (pow_le_landmineValue (by omega) (by omega)))).mpr
    ⟨i, 1 + 1 * j, by omega, by omega, rfl⟩

/-- First `22` nodes of out-degree `1` in `commaSuccessorGraph 10` (`\eqref{Eq4.4}`, OEIS A367615).
-/
theorem commaSuccessorGraph_ten_non_sinks_prefix :
    (List.range' 1 23).filter (fun n ↦ (commaSuccessor? 10 n).isSome) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23] := by decide

/-- First `19` values of `commaSuccessorInt 10 n` (`\eqref{Eq4.5}`, OEIS A367338). -/
theorem commaSuccessorInt_ten_prefix :
    (List.range' 1 19).map (commaSuccessorInt 10) =
      [12, 24, 36, 48, 61, 73, 85, 97, 100, 11, 23, 35, 47, 59, 72, 84, 96, -1, 110] := by decide

/-- The decimal comma sequence starting at `7` has `15` terms and terminates at `936`
(`\eqref{Eq1.2}`–`\eqref{Eq1.3}`). -/
theorem commaSeq?_ten_seven_termination :
    commaSeq? 10 7 14 = some 936 ∧ commaSeq? 10 7 15 = none := by decide

/-! ### Subsection 5.5: Infinite paths in the child graph $G_c$ -/

/-- The set of vertices in `ℕ+` reachable from `v` in `commaChildGraph b`. -/
def commaChildReachable (b : ℕ) (v : ℕ+) : Set ℕ+ :=
  {w : ℕ+ | Relation.ReflTransGen (commaChildGraph b).Adj v w}
theorem commaChildReachable_def (b : ℕ) (v : ℕ+) :
    commaChildReachable b v = {w : ℕ+ | Relation.ReflTransGen (commaChildGraph b).Adj v w} := rfl

private lemma commaChildReachable_eq_insert_biUnion (b : ℕ) (v : ℕ+) :
    commaChildReachable b v =
      insert v (⋃ u ∈ (commaChildGraph b).outNeighborSet v, commaChildReachable b u) := by
  ext w; simp only [commaChildReachable, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_iUnion,
    mem_outNeighborSet_iff, exists_prop]
  exact ⟨fun h ↦ h.cases_head.imp Eq.symm fun ⟨u, hvu, huw⟩ ↦ ⟨u, hvu, huw⟩,
    fun h ↦ h.elim (fun h ↦ h ▸ .refl) fun ⟨u, hvu, huw⟩ ↦ .head hvu huw⟩

private lemma exists_adj_infinite_of_infinite {b : ℕ} {v : ℕ+}
    (hv : (commaChildReachable b v).Infinite) :
    ∃ u : ℕ+, (commaChildGraph b).Adj v u ∧ (commaChildReachable b u).Infinite := by
  by_contra hall; push Not at hall
  have hfin : (commaChildReachable b v).Finite := by
    rw [commaChildReachable_eq_insert_biUnion]
    exact ((finite_outNeighborSet_commaChildGraph b v).biUnion hall).insert v
  exact hv hfin

/-- **Theorem 5.6 (Existence of infinite paths in $G_c$)**: for every base `b ≥ 2`, the child
digraph `commaChildGraph b` contains an infinite directed path starting at a root `≤ b ^ 2 - 1`. -/
theorem exists_infinitePath_commaChildGraph {b : ℕ} (hb : 2 ≤ b) :
    ∃ f : ℕ → ℕ+, (f 0).val ≤ b ^ 2 - 1 ∧ f 0 ∈ (commaChildGraph b).rootSet ∧
      ∀ n, (commaChildGraph b).Adj (f n) (f (n + 1)) := by
  classical
  have huniv : (Set.univ : Set ℕ+) =
      ⋃ r ∈ (commaChildRootsFinset b : Set ℕ+), commaChildReachable b r := by
    ext v; simp only [Set.mem_univ, Set.mem_iUnion, coe_commaChildRootsFinset hb,
      commaChildReachable, Set.mem_ofPred_eq, true_iff]
    obtain ⟨hno, hrel⟩ := commaRootChild_spec b v.val
    exact ⟨⟨commaRootChild b v.val, one_le_commaRootChild v.pos⟩, fun k hk ↦ hno k.val hk,
      reflTransGen_commaChildGraph_of_nat b (one_le_commaRootChild v.pos) v.pos hrel⟩
  have hex_root :
      ∃ r ∈ (commaChildRootsFinset b : Set ℕ+), (commaChildReachable b r).Infinite := by
    by_contra hall; push Not at hall
    exact Set.infinite_univ
      (by rw [huniv]; exact (commaChildRootsFinset b).finite_toSet.biUnion hall)
  let r₀ : ℕ+ := Classical.choose hex_root; have hr₀_spec := Classical.choose_spec hex_root
  have hr₀_root : r₀ ∈ (commaChildGraph b).rootSet := coe_commaChildRootsFinset hb ▸ hr₀_spec.1
  let InfNode := {v : ℕ+ // (commaChildReachable b v).Infinite}
  let g : ℕ → InfNode := Nat.rec ⟨r₀, hr₀_spec.2⟩ fun _ cur ↦
    let h := exists_adj_infinite_of_infinite cur.2
    ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  exact ⟨fun n ↦ (g n).1, rootSet_commaChildGraph_subset hb hr₀_root, hr₀_root,
    fun n ↦ (Classical.choose_spec (exists_adj_infinite_of_infinite (g n).2)).1⟩

/-! ### Section 8: Base 2 -/

/-- Exact formula for `commaSuccessor? 2 k` for all `k : ℕ`. -/
theorem commaSuccessor?_two_eq (k : ℕ) :
    commaSuccessor? 2 k =
      if k = 0 then none else if k % 2 = 0 then some (k + 1) else some (k + 3) := by
  rcases eq_or_ne k 0 with rfl | hk0; · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hld2 : ∀ z, 1 ≤ z → leadingDigit 2 z = 1 := fun z hz ↦ by
      have := one_le_leadingDigit le_rfl hz; have := leadingDigit_lt le_rfl hz; omega
    let d := if k % 2 = 0 then 1 else 3
    have hd_eq : (k % 2) * 2 + 1 = d := by
      dsimp [d]; rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
    have hsucc : commaSuccessor? 2 k = some (k + d) := by
      rw [commaSuccessor?_eq_some_iff]
      refine ⟨⟨hk1, by omega, by rw [commaPair_def, hld2 _ (by omega), hd_eq]⟩, fun m hm ↦ ?_⟩
      have hmeq := hm.2.2; rw [commaPair_def, hld2 m hm.2.1, hd_eq] at hmeq; omega
    rw [hsucc]; dsimp [d]; split_ifs <;> rfl

/-- Closed-form formula `commaSeq? 2 1 n = some (2 * n + 1 + n % 2)` for the base-`2` comma
sequence starting at `1` (`1, 4, 5, 8, 9, 12, 13, ...`, OEIS A042948). -/
theorem commaSeq?_two_one (n : ℕ) : commaSeq? 2 1 n = some (2 * n + 1 + n % 2) :=
  Nat.rec rfl (fun _ ih ↦ by
    rw [commaSeq?_succ, ih, Option.bind_some, commaSuccessor?_two_eq]
    split_ifs <;> congr 1 <;> omega) n

/-- Even-indexed terms of `commaSeq? 2 1` are `4 * m + 1`. -/
theorem commaSeq?_two_one_even (m : ℕ) : commaSeq? 2 1 (2 * m) = some (4 * m + 1) :=
  (commaSeq?_two_one _).trans (congrArg some (by omega))

/-- Odd-indexed terms of `commaSeq? 2 1` are `4 * m + 4`. -/
theorem commaSeq?_two_one_odd (m : ℕ) : commaSeq? 2 1 (2 * m + 1) = some (4 * m + 4) :=
  (commaSeq?_two_one _).trans (congrArg some (by omega))

/-- Closed-form formula `commaSeq? 2 2 n = some (2 * n + 2 - n % 2)` for the base-`2` comma
sequence starting at `2` (`2, 3, 6, 7, 10, 11, 14, ...`, OEIS A042964). -/
theorem commaSeq?_two_two (n : ℕ) : commaSeq? 2 2 n = some (2 * n + 2 - n % 2) :=
  Nat.rec rfl (fun _ ih ↦ by
    rw [commaSeq?_succ, ih, Option.bind_some, commaSuccessor?_two_eq]
    split_ifs <;> congr 1 <;> omega) n

/-- Even-indexed terms of `commaSeq? 2 2` are `4 * m + 2`. -/
theorem commaSeq?_two_two_even (m : ℕ) : commaSeq? 2 2 (2 * m) = some (4 * m + 2) :=
  (commaSeq?_two_two _).trans (congrArg some (by omega))

/-- Odd-indexed terms of `commaSeq? 2 2` are `4 * m + 3`. -/
theorem commaSeq?_two_two_odd (m : ℕ) : commaSeq? 2 2 (2 * m + 1) = some (4 * m + 3) :=
  (commaSeq?_two_two _).trans (congrArg some (by omega))

/-- The ranges in `ℕ+` of the two base-`2` comma sequences (`commaSeq? 2 1` and `commaSeq? 2 2`)
are disjoint. -/
theorem disjoint_range_commaSeq?_two_one_two :
    Disjoint (Set.range fun n : ℕ ↦ (⟨2 * n + 1 + n % 2, by omega⟩ : ℕ+))
      (Set.range fun n : ℕ ↦ (⟨2 * n + 2 - n % 2, by omega⟩ : ℕ+)) := by
  rw [Set.disjoint_left]; rintro x ⟨n₁, rfl⟩ ⟨n₂, h⟩
  have hval : 2 * n₂ + 2 - n₂ % 2 = 2 * n₁ + 1 + n₁ % 2 := congrArg PNat.val h
  rcases Nat.mod_two_eq_zero_or_one n₁ with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one n₂ with h2 | h2 <;> omega

/-- Every positive integer `x : ℕ+` belongs to the range of either `commaSeq? 2 1` or
`commaSeq? 2 2`. -/
theorem union_range_commaSeq?_two_one_two :
    (Set.range fun n : ℕ ↦ (⟨2 * n + 1 + n % 2, by omega⟩ : ℕ+)) ∪
      (Set.range fun n : ℕ ↦ (⟨2 * n + 2 - n % 2, by omega⟩ : ℕ+)) = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]; have hx := x.2
  set n := (x.val - 1) / 2
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar <;>
    rcases Nat.mod_two_eq_zero_or_one x.val with hrem | hrem
  · exact Or.inr ⟨n, Subtype.ext (by dsimp; omega)⟩
  · exact Or.inl ⟨n, Subtype.ext (by dsimp; omega)⟩
  · exact Or.inl ⟨n, Subtype.ext (by dsimp; omega)⟩
  · exact Or.inr ⟨n, Subtype.ext (by dsimp; omega)⟩

end Papers.arxiv_2401_14346
