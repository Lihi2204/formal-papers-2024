module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Ulfarsson, "BiSC: An algorithm for
   discovering generalized permutation patterns", arXiv:2411.17778,
   https://arxiv.org/abs/2411.17778v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17778.Quicksort
public import Mathlib.Computability.RegularExpressions

/-!
# Regular Expression Bijection and OEIS A034943 for `1`-Quicksortable Permutations

Formalization in Lean under standard Lean axioms of Stuart Hannah's bijection between
`1`-quicksortable permutations and words matching `(a + (ab^*)(cc^*))^*`, together with exact
enumeration by OEIS `A034943` (`bisc_subm.tex`, Section 2.2, lines 666–668).

## Main declarations & source correspondence
(`arXiv:2411.17778v1`, `bisc_subm.tex`, lines 666–668)

- **Alphabet and regex**: `QuickLetter`, `quicksortBlockRegex`, `quicksortRegex`,
  `quicksortRegex_rmatch_iff`, `validBlockTail`, `boolsToBlockTail`, `blockTailToBools`,
  `blockStarEquivBools`, `rightmostStandaloneA?`.
- **Bijection**: `IsSfpFree`, `combineSfpPerm`, `quickEncode`, `quickDecode`,
  `oneQuicksortableEquivRegex`.
- **OEIS A034943 enumeration**: `oeisA034943`, `oeisA034943_initial_values`,
  `card_oneQuicksortable_eq_oeisA034943`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17778

/-! ### 1. Alphabet, Regular Expression `(a + (ab^*)(cc^*))^*`, and Block Characterization -/

/-- Three-letter alphabet `{a, b, c}` for Hannah's regular expression `(a + (ab^*)(cc^*))^*`. -/
inductive QuickLetter : Type | a | b | c deriving DecidableEq, Repr

instance instFintypeQuickLetter : Fintype QuickLetter where
  elems := {.a, .b, .c}
  complete x := by cases x <;> simp

/-- The inner non-SFP block regular expression `(ab^*)(cc^*)`. -/
@[expose] def quicksortBlockRegex : RegularExpression QuickLetter :=
  (RegularExpression.char .a * (RegularExpression.char .b).star) *
    (RegularExpression.char .c * (RegularExpression.char .c).star)

/-- Hannah's regular expression `(a + (ab^*)(cc^*))^*` (`bisc_subm.tex`, line 668). -/
@[expose] def quicksortRegex : RegularExpression QuickLetter :=
  (RegularExpression.char QuickLetter.a + quicksortBlockRegex).star

/-- Equivalence between `rmatch` decidable execution and language membership for
`quicksortRegex`. -/
theorem quicksortRegex_rmatch_iff (w : List QuickLetter) :
    quicksortRegex.rmatch w = true ↔ w ∈ quicksortRegex.matches' :=
  RegularExpression.rmatch_iff_matches' quicksortRegex w

private lemma mem_matches'_char_star (q : QuickLetter) (u : List QuickLetter) :
    u ∈ (RegularExpression.char q).star.matches' ↔ ∃ k : ℕ, u = List.replicate k q := by
  rw [RegularExpression.matches'_star, RegularExpression.matches'_char]; refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hu; clear hu; induction S with
    | nil => exact ⟨0, rfl⟩
    | cons t _ ih =>
      obtain rfl : t = [q] := hS t List.mem_cons_self
      rcases ih (fun y hy ↦ hS y (List.mem_cons_of_mem _ hy)) with ⟨k, hk⟩
      exact ⟨k + 1, by simp [hk, List.replicate_succ]⟩
  · rintro ⟨k, rfl⟩; induction k with
    | zero => exact Language.nil_mem_kstar _
    | succ _ ih =>
      rw [List.replicate_succ, ← Language.one_add_self_mul_kstar_eq_kstar]
      exact (Language.mem_add _ _ _).mpr
        (Or.inr (Language.append_mem_mul (show [q] ∈ ({[q]} : Language QuickLetter) from rfl) ih))

/-- Characterization of words matching the block regex `(ab^*)(cc^*)`. -/
theorem mem_matches'_quicksortBlockRegex {w : List QuickLetter} :
    w ∈ quicksortBlockRegex.matches' ↔
      ∃ j k : ℕ, w = .a :: List.replicate j .b ++ .c :: List.replicate k .c := by
  simp only [quicksortBlockRegex, RegularExpression.matches'_mul, RegularExpression.matches'_char]
  constructor
  · rintro ⟨_, hp, _, hq, rfl⟩
    rcases Language.mem_mul.mp hp with ⟨s, hs, t, ht, rfl⟩
    rcases Language.mem_mul.mp hq with ⟨u, hu, v, hv, rfl⟩
    obtain rfl : s = [.a] := hs; obtain rfl : u = [.c] := hu
    rcases (mem_matches'_char_star .b t).mp ht with ⟨j, rfl⟩
    rcases (mem_matches'_char_star .c v).mp hv with ⟨k, rfl⟩; exact ⟨j, k, by simp⟩
  · rintro ⟨j, k, rfl⟩
    exact Language.append_mem_mul (Language.append_mem_mul (show [.a] ∈ ({[.a]} :
      Language QuickLetter) from rfl) ((mem_matches'_char_star .b _).mpr ⟨j, rfl⟩))
      (Language.append_mem_mul (show [.c] ∈ ({[.c]} : Language QuickLetter) from rfl)
        ((mem_matches'_char_star .c _).mpr ⟨k, rfl⟩))

/-- Check that `xs` is a valid suffix after `prev` in a nonempty `(ab^*cc^*)^+` word, meaning all
transitions avoid `(.a | .b, .a)` and `(.c, .b)` and the word ends with `.c`. -/
def validBlockTail : QuickLetter → List QuickLetter → Bool
  | .c, [] => true
  | .a, .b :: xs | .b, .b :: xs => validBlockTail .b xs
  | .a, .c :: xs | .b, .c :: xs | .c, .c :: xs => validBlockTail .c xs
  | .c, .a :: xs => validBlockTail .a xs
  | _, _ => false

private lemma validBlockTail_a_eq_b (l : List QuickLetter) :
    validBlockTail .a l = validBlockTail .b l := by
  cases l with | nil => rfl | cons x _ => cases x <;> rfl

private lemma validBlockTail_replicate_c_append {k : ℕ} {ys : List QuickLetter}
    (hy : validBlockTail .c ys = true) :
    validBlockTail .c (List.replicate k .c ++ ys) = true := by
  induction k with | zero => exact hy | succ _ ih => simp [List.replicate_succ, validBlockTail, ih]

private lemma validBlockTail_replicate_b_c {j k : ℕ} {ys : List QuickLetter}
    (hy : validBlockTail .c ys = true) :
    validBlockTail .a (List.replicate j .b ++ .c :: List.replicate k .c ++ ys) = true := by
  rw [List.append_assoc]; induction j with
  | zero => exact validBlockTail_replicate_c_append hy
  | succ _ ih =>
    rw [List.replicate_succ, List.cons_append, validBlockTail, ← validBlockTail_a_eq_b]; exact ih

private lemma validBlockTail_append_a {xs ys : List QuickLetter}
    (hx : validBlockTail .a xs = true) (hy : validBlockTail .a ys = true) :
    validBlockTail .a (xs ++ .a :: ys) = true := by
  suffices h : ∀ prev l, validBlockTail prev l = true →
      validBlockTail prev (l ++ .a :: ys) = true from h .a xs hx
  intro prev l hp; induction l generalizing prev with
  | nil => cases prev <;> first | exact absurd hp Bool.false_ne_true | exact hy
  | cons x _ ih =>
    cases prev <;> cases x <;> first | exact absurd hp Bool.false_ne_true | exact ih _ hp

private lemma span_c_of_validBlockTail (m : List QuickLetter) (hm : validBlockTail .c m = true) :
    ∃ (k : ℕ) (zs : List QuickLetter), m = List.replicate k .c ++ zs ∧
      (zs = [] ∨ ∃ zs', zs = .a :: zs' ∧ validBlockTail .a zs' = true) := by
  induction m with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons y ys ihy => cases y with
    | a => exact ⟨0, .a :: ys, rfl, Or.inr ⟨ys, rfl, hm⟩⟩
    | b => exact absurd hm Bool.false_ne_true
    | c => rcases ihy hm with ⟨k, zs, hEq, hzs⟩
           exact ⟨k + 1, zs, by rw [hEq, List.replicate_succ, List.cons_append], hzs⟩

private lemma span_b_of_validBlockTail {xs : List QuickLetter} (h : validBlockTail .a xs = true) :
    ∃ (j k : ℕ) (zs : List QuickLetter),
      xs = List.replicate j .b ++ .c :: List.replicate k .c ++ zs ∧
        (zs = [] ∨ ∃ zs', zs = .a :: zs' ∧ validBlockTail .a zs' = true) ∧
        zs.length < xs.length := by
  induction xs with
  | nil => exact absurd h Bool.false_ne_true
  | cons x rest ih => cases x with
    | a => exact absurd h Bool.false_ne_true
    | b =>
      rw [validBlockTail, ← validBlockTail_a_eq_b] at h; rcases ih h with ⟨j, k, zs, hEq, hzs, _⟩
      exact ⟨j + 1, k, zs, by simp [List.replicate_succ, hEq], hzs, by simp; omega⟩
    | c =>
      rcases span_c_of_validBlockTail rest h with ⟨k, zs, hEq, hzs⟩
      have hle : zs.length ≤ rest.length := by rw [hEq, List.length_append]; omega
      exact ⟨0, k, zs, by simp [hEq], hzs, by simp; omega⟩

/-- Exact characterization of `quicksortBlockRegex.star.matches'`: either `[]` or `.a :: xs`
with `validBlockTail .a xs = true`. -/
theorem mem_matches'_quicksortBlockRegex_star {w : List QuickLetter} :
    w ∈ quicksortBlockRegex.star.matches' ↔
      w = [] ∨ ∃ xs : List QuickLetter, w = .a :: xs ∧ validBlockTail .a xs = true := by
  rw [RegularExpression.matches'_star]; constructor
  · intro hw; obtain ⟨S, rfl, hS⟩ := Language.mem_kstar_iff_exists_nonempty.mp hw; clear hw
    induction S with
    | nil => exact Or.inl rfl
    | cons t _ ih =>
      rcases mem_matches'_quicksortBlockRegex.mp (hS t List.mem_cons_self).1 with ⟨j, k, rfl⟩
      have hh : validBlockTail .a (List.replicate j .b ++ .c :: List.replicate k .c) = true := by
        simpa using validBlockTail_replicate_b_c (j := j) (k := k) (ys := []) rfl
      rcases ih (fun y hy ↦ hS y (List.mem_cons_of_mem _ hy)) with hn | ⟨_, hE, hv⟩
      · rw [List.flatten_cons, hn, List.append_nil]; exact Or.inr ⟨_, rfl, hh⟩
      · rw [List.flatten_cons, hE]
        exact Or.inr ⟨_, by simp [List.append_assoc], validBlockTail_append_a hh hv⟩
  · rintro (rfl | ⟨xs, rfl, hval⟩)
    · exact Language.nil_mem_kstar _
    · induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
      | _ n ih =>
        rcases span_b_of_validBlockTail hval with ⟨j, k, zs, hEq, hzs, hlt⟩
        have hz : zs ∈ quicksortBlockRegex.star.matches' := by
          rw [RegularExpression.matches'_star]; rcases hzs with rfl | ⟨zs', rfl, hzs'⟩
          · exact Language.nil_mem_kstar _
          · exact ih zs'.length (by subst hlen; simp only [List.length_cons] at hlt; omega)
              zs' hzs' rfl
        rw [RegularExpression.matches'_star] at hz
        rw [show (.a :: xs) = (.a :: (List.replicate j .b ++ .c :: List.replicate k .c)) ++ zs by
          rw [hEq]; simp [List.append_assoc], ← Language.one_add_self_mul_kstar_eq_kstar]
        exact (Language.mem_add _ _ _).mpr (Or.inr (Language.append_mem_mul
          (mem_matches'_quicksortBlockRegex.mpr ⟨j, k, by simp⟩) hz))

/-- Encode a flag list `flags : List Bool` into the tail after the leading `.a` of a nonempty
`quicksortBlockRegex.star` word. -/
@[expose] def boolsToBlockTail : QuickLetter → List Bool → List QuickLetter
  | _, [] => [.c]
  | .a, false :: rest | .b, false :: rest => .b :: boolsToBlockTail .b rest
  | .c, false :: rest => .c :: boolsToBlockTail .c rest
  | .a, true :: rest | .b, true :: rest => .c :: boolsToBlockTail .c rest
  | .c, true :: rest => .a :: boolsToBlockTail .a rest

/-- Decode the tail of a nonempty `quicksortBlockRegex.star` word back to `List Bool`. -/
@[expose] def blockTailToBools : QuickLetter → List QuickLetter → List Bool
  | _, [] | _, [_] => []
  | prev, curr :: rest =>
    (match prev with | .a | .b => decide (curr = .c) | .c => decide (curr = .a)) ::
      blockTailToBools curr rest

@[simp] theorem length_boolsToBlockTail (prev : QuickLetter) (flags : List Bool) :
    (boolsToBlockTail prev flags).length = flags.length + 1 := by
  induction flags generalizing prev with
  | nil => rfl | cons f _ ih => cases prev <;> cases f <;> simp [boolsToBlockTail, ih]

theorem validBlockTail_boolsToBlockTail (prev : QuickLetter) (flags : List Bool) :
    validBlockTail prev (boolsToBlockTail prev flags) = true := by
  induction flags generalizing prev with
  | nil => cases prev <;> rfl
  | cons f _ ih => cases prev <;> cases f <;> simp [boolsToBlockTail, validBlockTail, ih]

theorem blockTailToBools_boolsToBlockTail (prev : QuickLetter) (flags : List Bool) :
    blockTailToBools prev (boolsToBlockTail prev flags) = flags := by
  induction flags generalizing prev with
  | nil => cases prev <;> rfl
  | cons f rest ih =>
    cases prev <;> cases f <;> cases rest with
    | nil => rfl
    | cons r _ =>
      cases r <;> dsimp only [boolsToBlockTail, blockTailToBools] at ih ⊢ <;>
        exact congrArg (_ :: ·) (ih _)

theorem length_blockTailToBools (prev y : QuickLetter) (ys : List QuickLetter) :
    (blockTailToBools prev (y :: ys)).length = ys.length := by
  induction ys generalizing prev y with
  | nil => rfl | cons _ _ ih => cases prev <;> simp [blockTailToBools, ih]

theorem boolsToBlockTail_blockTailToBools (prev y : QuickLetter) (ys : List QuickLetter)
    (hval : validBlockTail prev (y :: ys) = true) :
    boolsToBlockTail prev (blockTailToBools prev (y :: ys)) = y :: ys := by
  induction ys generalizing prev y with
  | nil => cases prev <;> cases y <;> simp [validBlockTail] at hval <;> rfl
  | cons z _ ih =>
    cases prev <;> cases y <;> simp only [validBlockTail] at hval <;>
      first | exact absurd hval Bool.false_ne_true |
        simp [blockTailToBools, boolsToBlockTail, ih _ z hval]

/-- Explicit equivalence between nonempty words of length `m + 2` in
`quicksortBlockRegex.star.matches'` and bitstrings `flags : List Bool` of length `m`. -/
def blockStarEquivBools (m : ℕ) :
    {w : List QuickLetter // w.length = m + 2 ∧ w ∈ quicksortBlockRegex.star.matches'} ≃
      {flags : List Bool // flags.length = m} where
  toFun w := ⟨match w.1 with | .a :: xs => blockTailToBools .a xs | _ => [], by
    rcases mem_matches'_quicksortBlockRegex_star.mp w.2.2 with _ | ⟨xs, hEq, hval⟩
    · have := w.2.1; simp_all
    · cases xs with
      | nil => simp [validBlockTail] at hval
      | cons y ys =>
        have hlen : ys.length = m := by simpa [hEq] using w.2.1
        simpa [hEq, hlen] using length_blockTailToBools .a y ys⟩
  invFun flags := ⟨.a :: boolsToBlockTail .a flags.1, by simp [flags.2],
    mem_matches'_quicksortBlockRegex_star.mpr
      (Or.inr ⟨_, rfl, validBlockTail_boolsToBlockTail .a flags.1⟩)⟩
  left_inv w := Subtype.ext <| by
    rcases mem_matches'_quicksortBlockRegex_star.mp w.2.2 with _ | ⟨xs, hEq, hval⟩
    · have := w.2.1; simp_all
    · cases xs with
      | nil => simp [validBlockTail] at hval
      | cons y ys =>
        have hw1 : (↑w : List QuickLetter) = .a :: y :: ys := hEq
        simp only [hw1, boolsToBlockTail_blockTailToBools .a y ys hval]
  right_inv flags := Subtype.ext <| blockTailToBools_boolsToBlockTail .a flags.1

/-! ### 2. Unambiguous Standalone-`a` Decomposition of `(a + (ab^*)(cc^*))^*` -/

/-- Position `i` in `w : List QuickLetter` is a standalone `a` atom when `w[i] = .a` and `i` is
either the last index of `w` or immediately followed by `.a`. -/
def isStandaloneA (w : List QuickLetter) (i : Fin w.length) : Prop :=
  w[i.val] = .a ∧ ∀ h : i.val + 1 < w.length, w[i.val + 1] = .a

theorem isStandaloneA_def (w : List QuickLetter) (i : Fin w.length) :
    isStandaloneA w i ↔ w[i.val] = .a ∧ ∀ h : i.val + 1 < w.length, w[i.val + 1] = .a := Iff.rfl

instance instDecidableIsStandaloneA (w : List QuickLetter) (i : Fin w.length) :
    Decidable (isStandaloneA w i) :=
  decidable_of_iff (w[i.val] = .a ∧ ∀ h : i.val + 1 < w.length, w[i.val + 1] = .a)
    (isStandaloneA_def w i).symm

/-- Rightmost standalone `a` index in `w`, if one exists. -/
def rightmostStandaloneA? (w : List QuickLetter) : Option (Fin w.length) :=
  ((List.finRange w.length).filter fun i ↦ decide (isStandaloneA w i)).getLast?

private lemma rightmostStandaloneA_some_spec {w : List QuickLetter} {idx : Fin w.length}
    (h : rightmostStandaloneA? w = some idx) :
    isStandaloneA w idx ∧ ∀ j : Fin w.length, idx < j → ¬ isStandaloneA w j := by
  dsimp only [rightmostStandaloneA?] at h; rcases List.getLast?_eq_some_iff.mp h with ⟨ys, hys⟩
  have hmem : idx ∈ (List.finRange w.length).filter fun i ↦ decide (isStandaloneA w i) :=
    hys ▸ by simp
  refine ⟨of_decide_eq_true (List.mem_filter.mp hmem).2, fun j hj hja ↦ ?_⟩
  have hjmem : j ∈ ys ++ [idx] :=
    hys ▸ List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hja⟩
  have hpw : (ys ++ [idx]).Pairwise (· < ·) := hys ▸ (List.pairwise_lt_finRange w.length).filter _
  rw [List.pairwise_append] at hpw; rcases List.mem_append.mp hjmem with hjys | hjlast
  · exact not_lt_of_gt hj (hpw.2.2 j hjys idx (List.mem_singleton_self idx))
  · exact hj.ne (List.mem_singleton.mp hjlast).symm

/-- `rightmostStandaloneA? w = some idx` iff `idx` is a standalone `a` and no larger index is. -/
theorem rightmostStandaloneA?_eq_some_iff {w : List QuickLetter} {idx : Fin w.length} :
    rightmostStandaloneA? w = some idx ↔
      isStandaloneA w idx ∧ ∀ j : Fin w.length, idx < j → ¬ isStandaloneA w j := by
  refine ⟨rightmostStandaloneA_some_spec, fun ⟨hsa, hmax⟩ ↦ ?_⟩
  let L := (List.finRange w.length).filter fun i ↦ decide (isStandaloneA w i)
  have hne : L ≠ [] :=
    List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange idx, decide_eq_true hsa⟩)
  have hlast :=
    List.getLast?_eq_some_iff.mpr ⟨L.dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hm := rightmostStandaloneA_some_spec hlast
  exact hlast.trans (congrArg some (le_antisymm
    (by_contra fun hlt ↦ hmax (L.getLast hne) (not_le.mp hlt) hm.1)
    (by_contra fun hlt ↦ hm.2 idx (not_le.mp hlt) hsa)))

/-- `rightmostStandaloneA? w = none` iff `w` contains no standalone `a`. -/
theorem rightmostStandaloneA?_eq_none_iff {w : List QuickLetter} :
    rightmostStandaloneA? w = none ↔ ∀ i : Fin w.length, ¬ isStandaloneA w i := by
  simp only [rightmostStandaloneA?, List.getLast?_eq_none_iff, List.eq_nil_iff_forall_not_mem,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

private lemma no_standaloneA_of_validBlockTail (prev : QuickLetter) (l : List QuickLetter)
    (h : validBlockTail prev l = true) :
    ∀ i : Fin (prev :: l).length, ¬ isStandaloneA (prev :: l) i := by
  induction l generalizing prev with
  | nil => intro i ⟨hia, _⟩; cases prev <;> simp [validBlockTail] at h; fin_cases i; simp at hia
  | cons y ys ih =>
    intro i ⟨hia, hnext⟩; cases i using Fin.cases with
    | zero =>
      have hy := hnext (by simp); simp only [List.getElem_cons_succ] at hia hy
      subst hia; subst hy; simp [validBlockTail] at h
    | succ j =>
      have hj : validBlockTail y ys = true := by
        cases prev <;> cases y <;> first | exact absurd h Bool.false_ne_true | exact h
      exact ih y hj j ⟨by simpa using hia,
        fun hlt ↦ by simpa using hnext (by simpa using Nat.succ_lt_succ hlt)⟩

/-- No word in `quicksortBlockRegex.star.matches'` contains a standalone `a`. -/
theorem no_standaloneA_of_mem_blockStar {w : List QuickLetter}
    (hw : w ∈ quicksortBlockRegex.star.matches') : ∀ i : Fin w.length, ¬ isStandaloneA w i := by
  rcases mem_matches'_quicksortBlockRegex_star.mp hw with rfl | ⟨xs, rfl, hval⟩
  · intro i; exact Fin.elim0 i
  · exact no_standaloneA_of_validBlockTail .a xs hval

/-- Any word in `quicksortBlockRegex.star.matches'` also belongs to `quicksortRegex.matches'`. -/
theorem mem_matches'_quicksortRegex_of_blockStar {w : List QuickLetter}
    (hw : w ∈ quicksortBlockRegex.star.matches') : w ∈ quicksortRegex.matches' := by
  rw [quicksortRegex, RegularExpression.matches'_star, RegularExpression.matches'_add]
  rw [RegularExpression.matches'_star] at hw
  rcases Language.mem_kstar.mp hw with ⟨S, rfl, hS⟩
  exact Language.join_mem_kstar fun t ht ↦ Or.inr (hS t ht)

/-- Concatenating `wL ∈ quicksortRegex.matches'`, `[.a]`, and
`wR ∈ quicksortBlockRegex.star.matches'` yields a word in `quicksortRegex.matches'`. -/
theorem mem_matches'_quicksortRegex_of_split {wL wR : List QuickLetter}
    (hL : wL ∈ quicksortRegex.matches') (hR : wR ∈ quicksortBlockRegex.star.matches') :
    wL ++ [.a] ++ wR ∈ quicksortRegex.matches' := by
  rw [quicksortRegex, RegularExpression.matches'_star, RegularExpression.matches'_add,
    RegularExpression.matches'_char] at hL ⊢; rw [RegularExpression.matches'_star] at hR
  rcases Language.mem_kstar.mp hL with ⟨SL, rfl, hSL⟩
  rcases Language.mem_kstar.mp hR with ⟨SR, rfl, hSR⟩
  refine Language.mem_kstar.mpr ⟨SL ++ [[QuickLetter.a]] ++ SR, by simp, fun t ht ↦ ?_⟩
  simp only [List.mem_append, List.mem_singleton] at ht
  exact ht.elim (fun h ↦ h.elim (hSL t) fun r ↦ r ▸ Or.inl rfl) fun h ↦ Or.inr (hSR t h)

/-- In `wL ++ [.a] ++ wR` with `wR ∈ quicksortBlockRegex.star.matches'`, the rightmost standalone
`a` occurs at index `wL.length`. -/
theorem rightmostStandaloneA?_append_blockStar (wL : List QuickLetter) {wR : List QuickLetter}
    (hR : wR ∈ quicksortBlockRegex.star.matches') :
    rightmostStandaloneA? (wL ++ [.a] ++ wR) = some ⟨wL.length, by simp⟩ := by
  rw [rightmostStandaloneA?_eq_some_iff]
  refine ⟨⟨by rw [List.getElem_append_left (by simp), List.getElem_append_right le_rfl]; simp,
      fun hlt ↦ ?_⟩, fun j hj ⟨hja, hjnext⟩ ↦ ?_⟩
  · rcases mem_matches'_quicksortBlockRegex_star.mp hR with rfl | ⟨_, rfl, _⟩
    · simp only [List.length_append, List.length_singleton, List.length_nil] at hlt; omega
    · rw [List.getElem_append_right (by simp)]; simp
  · have hge : wL.length + 1 ≤ j.val := Fin.lt_def.mp hj
    have hjR : j.val - (wL.length + 1) < wR.length := by
      have := j.isLt; simp only [List.length_append, List.length_singleton] at this; omega
    refine no_standaloneA_of_mem_blockStar hR ⟨j.val - (wL.length + 1), hjR⟩ ⟨(by
      rw [List.getElem_append_right (by simp; omega)]; congr 1; simp : (wL ++ [.a] ++ wR)[j.val] =
        wR[j.val - (wL.length + 1)]).symm.trans hja, fun hlt' ↦ ?_⟩
    dsimp only [Fin.val_mk] at hlt'
    have hlt_w : j.val + 1 < (wL ++ [QuickLetter.a] ++ wR).length := by simp; omega
    exact (by rw [List.getElem_append_right (by simp; omega)]; congr 1; simp; omega :
      (wL ++ [QuickLetter.a] ++ wR)[j.val + 1]'hlt_w =
        wR[j.val - (wL.length + 1) + 1]'hlt').symm.trans (hjnext hlt_w)

private lemma head_eq_a_of_mem_quickAtom {t : List QuickLetter}
    (ht : t ∈ ({[.a]} : Language QuickLetter) + quicksortBlockRegex.matches') :
    ∃ ts, t = .a :: ts := by
  rcases ht with rfl | hb
  · exact ⟨[], rfl⟩
  · rcases mem_matches'_quicksortBlockRegex.mp hb with ⟨_, _, rfl⟩; exact ⟨_, rfl⟩

private lemma split_atoms_at_idx (S : List (List QuickLetter))
    (hS : ∀ t ∈ S, t ∈ ({[.a]} : Language QuickLetter) + quicksortBlockRegex.matches' ∧ t ≠ []) :
    ∀ (idx : Fin S.flatten.length), isStandaloneA S.flatten idx →
    ∃ S₁ S₂ : List (List QuickLetter), S = S₁ ++ [[.a]] ++ S₂ ∧
      S₁.flatten = S.flatten.take idx.val ∧ S₂.flatten = S.flatten.drop (idx.val + 1) := by
  induction S with
  | nil => intro idx; exact Fin.elim0 idx
  | cons t ts ih =>
    intro idx hsa; by_cases hlt : idx.val < t.length
    · rcases (hS t List.mem_cons_self).1 with rfl | hb
      · have h0 : idx.val = 0 := Nat.lt_one_iff.mp hlt
        exact ⟨[], ts, by simp, by simp [h0], by simp [h0]⟩
      · rcases mem_matches'_quicksortBlockRegex.mp hb with ⟨j, k, rfl⟩; exfalso
        cases hidx : idx.val with
        | zero =>
          have hn : ((.a :: List.replicate j .b ++ .c :: List.replicate k .c) ++
              ts.flatten)[1]'(by simp) = .a := by simpa [hidx] using hsa.2 (by simp [hidx])
          rw [List.getElem_append_left (by simp)] at hn
          cases j <;> simp [List.replicate_succ] at hn
        | succ m =>
          have hm : m < (List.replicate j QuickLetter.b ++
              QuickLetter.c :: List.replicate k QuickLetter.c).length := by
            rw [hidx, List.cons_append, List.length_cons] at hlt; omega
          have h1 := hsa.1
          change ((.a :: List.replicate j .b ++ .c :: List.replicate k .c) ++
            ts.flatten)[idx.val]'(by simpa using idx.isLt) = .a at h1
          rw [List.getElem_append_left hlt] at h1
          simp only [hidx, List.cons_append, List.getElem_cons_succ] at h1
          exact absurd (h1 ▸ List.getElem_mem hm) (by simp)
    · have hge : t.length ≤ idx.val := Nat.le_of_not_lt hlt
      have hidx_ts : idx.val - t.length < ts.flatten.length := by
        have := idx.isLt; simp only [List.flatten_cons, List.length_append] at this; omega
      have hsa_ts : isStandaloneA ts.flatten ⟨idx.val - t.length, hidx_ts⟩ := ⟨by
        have h1 := hsa.1; change (t ++ ts.flatten)[idx.val]'(by simpa using idx.isLt) = .a at h1
        rwa [List.getElem_append_right hge] at h1, fun hlt' ↦ by
        have hf : idx.val + 1 < (t :: ts).flatten.length := by
          dsimp only at hlt'; simp only [List.flatten_cons, List.length_append]; omega
        have h2 : (t ++ ts.flatten)[idx.val + 1]'(by simpa using hf) = .a := hsa.2 hf
        rw [List.getElem_append_right (by omega)] at h2
        simpa [show idx.val + 1 - t.length = idx.val - t.length + 1 by omega] using h2⟩
      rcases ih (fun y hy ↦ hS y (List.mem_cons_of_mem _ hy)) ⟨idx.val - t.length, hidx_ts⟩
        hsa_ts with ⟨S₁, S₂, hEq, htake, hdrop⟩
      dsimp only at htake hdrop
      refine ⟨t :: S₁, S₂, by simp [hEq],
        by simp [List.take_append, List.take_of_length_le hge, htake], ?_⟩
      simp only [List.flatten_cons, List.drop_append,
        List.drop_eq_nil_of_le (by omega : t.length ≤ idx.val + 1), List.nil_append, hdrop]
      congr 1; omega

private lemma no_standaloneA_in_atoms_implies_blockStar (S : List (List QuickLetter))
    (hS : ∀ t ∈ S, t ∈ ({[.a]} : Language QuickLetter) + quicksortBlockRegex.matches' ∧ t ≠ [])
    (hno : ∀ i : Fin S.flatten.length, ¬ isStandaloneA S.flatten i) :
    S.flatten ∈ quicksortBlockRegex.star.matches' := by
  rw [RegularExpression.matches'_star]; refine Language.join_mem_kstar fun t ht ↦ ?_
  rcases (hS t ht).1 with rfl | hb
  · exfalso; rcases List.append_of_mem ht with ⟨S₁, S₂, rfl⟩
    refine hno ⟨S₁.flatten.length, by simp⟩ ⟨by simp, fun hlt ↦ ?_⟩
    cases S₂ with
    | nil => simp at hlt
    | cons t₂ _ =>
      rcases head_eq_a_of_mem_quickAtom (hS t₂ (by simp)).1 with ⟨_, rfl⟩
      simp only [List.flatten_append, List.flatten_cons, List.singleton_append] at hlt ⊢
      rw [List.getElem_append_right (by omega)]; simp
  · exact hb

/-- Structural decomposition of `w ∈ quicksortRegex.matches'` by `rightmostStandaloneA?`:
- if `none`, then `w ∈ quicksortBlockRegex.star.matches'`;
- if `some idx`, then `w[idx] = .a`, `w.take idx ∈ quicksortRegex.matches'`, and
  `w.drop (idx + 1) ∈ quicksortBlockRegex.star.matches'`. -/
theorem quicksortRegex_split_of_mem {w : List QuickLetter} (hw : w ∈ quicksortRegex.matches') :
    (rightmostStandaloneA? w = none → w ∈ quicksortBlockRegex.star.matches') ∧
      (∀ idx : Fin w.length, rightmostStandaloneA? w = some idx → w[idx.val] = .a ∧
        w.take idx.val ∈ quicksortRegex.matches' ∧
        w.drop (idx.val + 1) ∈ quicksortBlockRegex.star.matches') := by
  have hw' := hw
  rw [quicksortRegex, RegularExpression.matches'_star, RegularExpression.matches'_add,
    RegularExpression.matches'_char, Language.mem_kstar_iff_exists_nonempty] at hw'
  rcases hw' with ⟨S, rfl, hS⟩
  refine ⟨fun hnone ↦ no_standaloneA_in_atoms_implies_blockStar S hS
      (rightmostStandaloneA?_eq_none_iff.mp hnone), fun idx hsome ↦ ?_⟩
  obtain ⟨hsa, hmax⟩ := rightmostStandaloneA?_eq_some_iff.mp hsome
  rcases split_atoms_at_idx S hS idx hsa with ⟨S₁, S₂, hEq, htake, hdrop⟩
  refine ⟨hsa.1, ?_, ?_⟩
  · rw [← htake, quicksortRegex, RegularExpression.matches'_star, RegularExpression.matches'_add,
      RegularExpression.matches'_char]
    exact Language.join_mem_kstar fun t ht ↦ (hS t (by rw [hEq]; simp [ht])).1
  · rw [← hdrop]; refine no_standaloneA_in_atoms_implies_blockStar S₂
      (fun t ht ↦ hS t (by rw [hEq]; simp [ht])) fun j hj ↦ ?_
    have hl : S₂.flatten.length = S.flatten.length - (idx.val + 1) := by
      simpa [List.length_drop] using congrArg List.length hdrop
    have hj_d := j.isLt.trans_eq hl
    refine hmax ⟨idx.val + 1 + j.val, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)) ⟨?_, ?_⟩
    · have hj1 := (List.getElem_of_eq hdrop _).symm.trans hj.1; rwa [List.getElem_drop] at hj1
    · intro hlt; dsimp only [Fin.val_mk] at hlt
      have hj2 := (List.getElem_of_eq hdrop _).symm.trans (hj.2 (by omega))
      rw [List.getElem_drop] at hj2; simpa [Nat.add_assoc] using hj2

/-! ### 3. Exact Enumeration of `(a + (ab^*)(cc^*))^*` by OEIS A034943 -/

/-- OEIS `A034943`: `a(0) = 1, a(1) = 1, a(2) = 2`, and
`a(n + 3) = 3a(n + 2) - 2a(n + 1) + a(n)`. -/
@[expose] def oeisA034943 : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2
  | n + 3 => 3 * oeisA034943 (n + 2) + oeisA034943 n - 2 * oeisA034943 (n + 1)

private lemma oeisA034943_mono_and_rec (n : ℕ) :
    oeisA034943 n ≤ oeisA034943 (n + 1) ∧ oeisA034943 (n + 1) ≤ oeisA034943 (n + 2) ∧
      oeisA034943 (n + 3) + 2 * oeisA034943 (n + 1) =
        3 * oeisA034943 (n + 2) + oeisA034943 n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Nat.add_assoc, show 1 + 1 = 2 by rfl, show 1 + 2 = 3 by rfl, show 1 + 3 = 4 by rfl]
    have hrec : oeisA034943 (n + 4) =
        3 * oeisA034943 (n + 3) + oeisA034943 (n + 1) - 2 * oeisA034943 (n + 2) := rfl
    rcases ih with ⟨_, h1, h2⟩; exact ⟨h1, by omega, by rw [hrec]; omega⟩

/-- Recurrence relation satisfied by `oeisA034943` without natural-number subtraction. -/
theorem oeisA034943_rec (n : ℕ) :
    oeisA034943 (n + 3) + 2 * oeisA034943 (n + 1) = 3 * oeisA034943 (n + 2) + oeisA034943 n :=
  (oeisA034943_mono_and_rec n).2.2

/-- Initial values of `oeisA034943` for `n = 0..7`: `1, 1, 2, 5, 12, 28, 65, 151`. -/
theorem oeisA034943_initial_values :
    [0, 1, 2, 3, 4, 5, 6, 7].map oeisA034943 = [1, 1, 2, 5, 12, 28, 65, 151] := by decide

/-- Finset of all words of length `n` over `QuickLetter`. -/
def quickWordsOfLen (n : ℕ) : Finset (List QuickLetter) :=
  (Finset.univ : Finset (Fin n → QuickLetter)).image List.ofFn

@[simp] theorem mem_quickWordsOfLen {n : ℕ} {w : List QuickLetter} :
    w ∈ quickWordsOfLen n ↔ w.length = n := by
  simp only [quickWordsOfLen, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, hf⟩ ↦ hf ▸ List.length_ofFn, fun h ↦
    ⟨fun i ↦ w[i.val]'(i.isLt.trans_eq h.symm),
      List.ext_getElem (by simp [h]) fun _ _ _ ↦ by simp⟩⟩

/-- Finset of length-`n` words matching `quicksortBlockRegex.star`. -/
def blockWordsOfLen (n : ℕ) : Finset (List QuickLetter) :=
  (quickWordsOfLen n).filter (· ∈ quicksortBlockRegex.star.matches')

/-- Finset of length-`n` words matching `quicksortRegex`. -/
def regexWordsOfLen (n : ℕ) : Finset (List QuickLetter) :=
  (quickWordsOfLen n).filter (· ∈ quicksortRegex.matches')

@[simp] theorem mem_blockWordsOfLen {n : ℕ} {w : List QuickLetter} :
    w ∈ blockWordsOfLen n ↔ w.length = n ∧ w ∈ quicksortBlockRegex.star.matches' := by
  simp only [blockWordsOfLen, Finset.mem_filter, mem_quickWordsOfLen]

@[simp] theorem mem_regexWordsOfLen {n : ℕ} {w : List QuickLetter} :
    w ∈ regexWordsOfLen n ↔ w.length = n ∧ w ∈ quicksortRegex.matches' := by
  simp only [regexWordsOfLen, Finset.mem_filter, mem_quickWordsOfLen]

theorem card_blockWordsOfLen_zero : (blockWordsOfLen 0).card = 1 := by
  rw [show blockWordsOfLen 0 = {[]} by
    ext w; simp only [mem_blockWordsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨(·.1), fun h ↦ ⟨h, h ▸ mem_matches'_quicksortBlockRegex_star.mpr (Or.inl rfl)⟩⟩,
    Finset.card_singleton]

theorem card_blockWordsOfLen_one : (blockWordsOfLen 1).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro w hw; rcases mem_blockWordsOfLen.mp hw with ⟨hlen, hmem⟩
  rcases mem_matches'_quicksortBlockRegex_star.mp hmem with rfl | ⟨xs, rfl, hval⟩
  · simp at hlen
  · cases xs with | nil => simp [validBlockTail] at hval | cons _ _ => simp at hlen

theorem card_blockWordsOfLen_add_two (m : ℕ) : (blockWordsOfLen (m + 2)).card = 2 ^ m := by
  have himg : blockWordsOfLen (m + 2) = (Finset.univ : Finset (Fin m → Bool)).image
      (fun f ↦ .a :: boolsToBlockTail .a (List.ofFn f)) := by
    ext w; simp only [mem_blockWordsOfLen, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlen, hw⟩; let x := blockStarEquivBools m ⟨w, hlen, hw⟩
      refine ⟨fun i ↦ x.1[i.val]'(i.isLt.trans_eq x.2.symm), ?_⟩
      have hof : List.ofFn (fun i : Fin m ↦ x.1[i.val]'(i.isLt.trans_eq x.2.symm)) = x.1 :=
        List.ext_getElem (by simp [x.2]) fun _ _ _ ↦ by simp
      rw [hof]; exact congrArg Subtype.val ((blockStarEquivBools m).left_inv ⟨w, hlen, hw⟩)
    · rintro ⟨_, rfl⟩; exact ⟨by simp, mem_matches'_quicksortBlockRegex_star.mpr
        (Or.inr ⟨_, rfl, validBlockTail_boolsToBlockTail .a _⟩)⟩
  rw [himg, Finset.card_image_of_injective _ fun f₁ f₂ hEq ↦ ?_, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hbt := congrArg (blockTailToBools .a) (List.cons.inj hEq).2
  rw [blockTailToBools_boolsToBlockTail, blockTailToBools_boolsToBlockTail] at hbt
  funext i; simpa using congrArg (fun l : List Bool ↦ l[i.val]?) hbt

private lemma card_blockWordsOfLen_succ_eq_double (k : ℕ) (hk : 2 ≤ k) :
    (blockWordsOfLen (k + 1)).card = 2 * (blockWordsOfLen k).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 2 + 1 = (m + 1) + 2 by omega, card_blockWordsOfLen_add_two,
    card_blockWordsOfLen_add_two, pow_succ']

private def rbSum (k m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (regexWordsOfLen i).card * (blockWordsOfLen (m - i)).card

private lemma card_regexWordsOfLen_succ (n : ℕ) :
    (regexWordsOfLen (n + 1)).card = (blockWordsOfLen (n + 1)).card + rbSum (n + 1) n := by
  rw [← Finset.card_filter_add_card_filter_not (fun w ↦ rightmostStandaloneA? w = none)
    (s := regexWordsOfLen (n + 1))]
  have hnoA : ((regexWordsOfLen (n + 1)).filter (fun w ↦ rightmostStandaloneA? w = none)).card =
      (blockWordsOfLen (n + 1)).card := by
    refine Finset.card_bij (fun w _ ↦ w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ h) (fun w hw ↦ ?_)
    · obtain ⟨hwm, hn⟩ := Finset.mem_filter.mp hw; obtain ⟨hl, hr⟩ := mem_regexWordsOfLen.mp hwm
      exact mem_blockWordsOfLen.mpr ⟨hl, (quicksortRegex_split_of_mem hr).1 hn⟩
    · obtain ⟨hl, hm⟩ := mem_blockWordsOfLen.mp hw
      exact ⟨w, Finset.mem_filter.mpr ⟨mem_regexWordsOfLen.mpr ⟨hl,
        mem_matches'_quicksortRegex_of_blockStar hm⟩, rightmostStandaloneA?_eq_none_iff.mpr
        (no_standaloneA_of_mem_blockStar hm)⟩, rfl⟩
  let S : Finset (Σ i : ℕ, List QuickLetter × List QuickLetter) :=
    (Finset.range (n + 1)).sigma fun i ↦ regexWordsOfLen i ×ˢ blockWordsOfLen (n - i)
  have hhasA : ((regexWordsOfLen (n + 1)).filter
      (fun w ↦ ¬ rightmostStandaloneA? w = none)).card = S.card := by
    symm; refine Finset.card_bij (fun x _ ↦ x.2.1 ++ [.a] ++ x.2.2)
      (fun ⟨i, wL, wR⟩ hmem ↦ ?_) (fun ⟨i₁, wL₁, wR₁⟩ h₁ ⟨i₂, wL₂, wR₂⟩ h₂ hEq ↦ ?_)
      (fun w hw ↦ ?_)
    · simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_regexWordsOfLen,
        mem_blockWordsOfLen] at hmem; rcases hmem with ⟨_, ⟨hLl, hLm⟩, ⟨hRl, hRm⟩⟩
      exact Finset.mem_filter.mpr ⟨mem_regexWordsOfLen.mpr ⟨by simp [hLl, hRl]; omega,
        mem_matches'_quicksortRegex_of_split hLm hRm⟩,
        by simp [rightmostStandaloneA?_append_blockStar wL hRm]⟩
    · dsimp only at hEq; simp only [S, Finset.mem_sigma, Finset.mem_product, mem_regexWordsOfLen,
        mem_blockWordsOfLen] at h₁ h₂
      have hsa := congrArg (fun w ↦ (rightmostStandaloneA? w).map Fin.val) hEq
      rw [rightmostStandaloneA?_append_blockStar wL₁ h₁.2.2.2,
        rightmostStandaloneA?_append_blockStar wL₂ h₂.2.2.2] at hsa
      have hlen : wL₁.length = wL₂.length := Option.some.inj (by simpa using hsa)
      have hL : wL₁ = wL₂ := by
        simpa [List.append_assoc, hlen] using congrArg (List.take wL₁.length) hEq
      have hR : wR₁ = wR₂ := by simpa [hL] using hEq
      exact Sigma.ext (h₁.2.1.1.symm.trans (hlen.trans h₂.2.1.1)) (heq_of_eq (Prod.ext hL hR))
    · obtain ⟨hwm, hne⟩ := Finset.mem_filter.mp hw; obtain ⟨hl, hr⟩ := mem_regexWordsOfLen.mp hwm
      let idx := (rightmostStandaloneA? w).get (Option.isSome_iff_ne_none.mpr hne)
      rcases (quicksortRegex_split_of_mem hr).2 idx (Option.some_get _).symm with ⟨ha, ht, hd⟩
      refine ⟨⟨idx.val, (w.take idx.val, w.drop (idx.val + 1))⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (idx.isLt.trans_eq hl), Finset.mem_product.mpr
          ⟨mem_regexWordsOfLen.mpr ⟨by simp, ht⟩, mem_blockWordsOfLen.mpr ⟨by simp [hl], hd⟩⟩⟩,
        by dsimp only; rw [List.append_assoc, ← ha, List.singleton_append,
          ← List.drop_eq_getElem_cons idx.isLt, List.take_append_drop]⟩
  rw [hnoA, hhasA]; simp only [S, rbSum, Finset.card_sigma, Finset.card_product]

theorem card_regexWordsOfLen_zero : (regexWordsOfLen 0).card = 1 := by
  rw [show regexWordsOfLen 0 = {[]} by
    ext w; simp only [mem_regexWordsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨(·.1), fun h ↦ ⟨h, h ▸ by
      rw [quicksortRegex, RegularExpression.matches'_star]; exact Language.nil_mem_kstar _⟩⟩,
    Finset.card_singleton]

theorem card_regexWordsOfLen_eq_oeisA034943 (n : ℕ) :
    (regexWordsOfLen n).card = oeisA034943 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | m
    · exact card_regexWordsOfLen_zero
    · simp [card_regexWordsOfLen_succ, rbSum, card_blockWordsOfLen_one,
        card_regexWordsOfLen_zero, card_blockWordsOfLen_zero]; rfl
    · rw [card_regexWordsOfLen_succ, card_blockWordsOfLen_add_two 0, rbSum, Finset.sum_range_succ,
        Finset.sum_range_one, Nat.sub_zero, show 1 - 1 = 0 by rfl, card_regexWordsOfLen_zero,
        ih 1 (by omega), card_blockWordsOfLen_one, card_blockWordsOfLen_zero]; rfl
    · have hs1 : rbSum (m + 3) (m + 2) =
          rbSum (m + 1) (m + 2) + (regexWordsOfLen (m + 2)).card := by
        simp [rbSum, Finset.sum_range_succ, show m + 2 - (m + 1) = 1 by omega,
          card_blockWordsOfLen_one, card_blockWordsOfLen_zero]
      have hs2 : rbSum (m + 2) (m + 1) =
          rbSum (m + 1) (m + 1) + (regexWordsOfLen (m + 1)).card := by
        simp [rbSum, Finset.sum_range_succ, card_blockWordsOfLen_zero]
      have hdiff : rbSum (m + 1) (m + 2) =
          2 * rbSum (m + 1) (m + 1) + (regexWordsOfLen m).card := by
        simp only [rbSum, Finset.sum_range_succ, show m + 2 - m = 2 by omega,
          show m + 1 - m = 1 by omega, card_blockWordsOfLen_add_two 0, card_blockWordsOfLen_one]
        rw [show ∑ i ∈ Finset.range m,
              (regexWordsOfLen i).card * (blockWordsOfLen (m + 2 - i)).card =
            2 * ∑ i ∈ Finset.range m,
              (regexWordsOfLen i).card * (blockWordsOfLen (m + 1 - i)).card by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          have := Finset.mem_range.mp hi; rw [show m + 2 - i = (m + 1 - i) + 1 by omega,
            card_blockWordsOfLen_succ_eq_double (m + 1 - i) (by omega)]; ring]; ring
      have hqrec : (regexWordsOfLen (m + 3)).card + 2 * (regexWordsOfLen (m + 1)).card =
          3 * (regexWordsOfLen (m + 2)).card + (regexWordsOfLen m).card := by
        rw [card_regexWordsOfLen_succ (m + 2), hs1, card_regexWordsOfLen_succ (m + 1),
          card_blockWordsOfLen_succ_eq_double (m + 2) (by omega), hs2, hdiff]; ring
      have hoa := oeisA034943_rec m
      rw [← ih (m + 2) (by omega), ← ih (m + 1) (by omega), ← ih m (by omega)] at hoa
      change (regexWordsOfLen (m + 3)).card = oeisA034943 (m + 3); omega

/-! ### 4. Bijection Between `1`-Quicksortable Permutations and `(a + (ab^*)(cc^*))^*` -/

private def permOfWord (w : List ℕ) (hmem : ∀ x ∈ w, x < w.length) (hnd : w.Nodup) : FinPerm :=
  FinPerm.ofFinList (w.pmap (fun x (hx : x < w.length) ↦ ⟨x, hx⟩) hmem)
    (by simp) (hnd.pmap fun _ _ _ _ h ↦ congrArg Fin.val h)

private lemma len_permOfWord (w : List ℕ) (hmem : ∀ x ∈ w, x < w.length) (hnd : w.Nodup) :
    (permOfWord w hmem hnd).len = w.length := rfl

private lemma finPermWord_permOfWord (w : List ℕ) (hmem : ∀ x ∈ w, x < w.length)
    (hnd : w.Nodup) : finPermWord (permOfWord w hmem hnd) = w := by
  refine List.ext_getElem (by simp [len_permOfWord]) fun i _ hi₂ ↦ ?_
  rw [getElem_finPermWord]
  change ((w.pmap (fun x (hx : x < w.length) ↦ (⟨x, hx⟩ : Fin w.length)) hmem)[i]'(by
    rw [List.length_pmap]; exact hi₂)).val = w[i]; rw [List.getElem_pmap]

private lemma finPermWord_injective : Function.Injective finPermWord := fun _ _ h ↦ by
  refine FinPerm.eq_of_len_eq (by simpa using congrArg List.length h) fun i ↦ ?_
  have hg := List.getElem_of_eq h (show i.val < (finPermWord _).length by simp)
  rwa [getElem_finPermWord, getElem_finPermWord] at hg

/-- A permutation `π : FinPerm` is strong-fixed-point-free (`SFP`-free) when no index
`i : Fin π.len` is a strong fixed point. -/
def IsSfpFree (π : FinPerm) : Prop := ∀ i : Fin π.len, ¬ IsStrongFixedPoint π i

theorem isSfpFree_iff (π : FinPerm) :
    IsSfpFree π ↔ ∀ i : Fin π.len, ¬ IsStrongFixedPoint π i := Iff.rfl

theorem isSfpFree_iff_rightmostSfp?_none (π : FinPerm) :
    IsSfpFree π ↔ rightmostSfp? (finPermWord π) = none := by
  rw [isSfpFree_iff, rightmostSfp?_eq_none_iff]
  exact ⟨fun h i hi ↦ h (i.cast (length_finPermWord π)) ((isStrongFixedPointInWord_finPermWord_iff
      π _).mp (by simpa using hi)),
    fun h i hi ↦ h (i.cast (length_finPermWord π).symm)
      ((isStrongFixedPointInWord_finPermWord_iff π i).mpr hi)⟩

theorem len_ne_one_of_isSfpFree {π : FinPerm} (hs : IsSfpFree π) : π.len ≠ 1 := fun _ ↦
  hs ⟨0, by omega⟩ ((isStrongFixedPoint_iff π ⟨0, by omega⟩).mpr
    ⟨fun j hj ↦ by have : j.val < 0 := hj; omega, fun j _ ↦ by have := j.isLt; omega⟩)

private lemma mem_range'_one {s n m : ℕ} : m ∈ List.range' s n ↔ s ≤ m ∧ m < s + n := by
  rw [List.mem_range']; exact ⟨fun ⟨_, _, _⟩ ↦ by omega, fun _ ↦ ⟨m - s, by omega, by omega⟩⟩

private lemma pairwise_lt_range' (s n : ℕ) : (List.range' s n).Pairwise (· < ·) := by
  induction n generalizing s with
  | zero => simp
  | succ _ ih => exact List.pairwise_cons.mpr ⟨fun _ hy ↦ (mem_range'_one.mp hy).1, ih (s + 1)⟩

private lemma pairwise_lt_eq_of_mem_iff {l₁ l₂ : List ℕ} (h₁ : l₁.Pairwise (· < ·))
    (h₂ : l₂.Pairwise (· < ·)) (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁ = l₂ := by
  have : Std.Antisymm (fun a b : ℕ ↦ a < b) := ⟨fun _ _ h1 h2 ↦ absurd h1 (lt_asymm h2)⟩
  exact h₁.eq_of_mem_iff h₂ hmem

private def interleaveByFlags : List Bool → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | false :: bs, lo, hi => lo :: interleaveByFlags bs (lo + 1) hi
  | true :: bs, lo, hi => hi :: interleaveByFlags bs lo (hi + 1)

private lemma length_interleaveByFlags (bs : List Bool) (lo hi : ℕ) :
    (interleaveByFlags bs lo hi).length = bs.length := by
  induction bs generalizing lo hi with
  | nil => rfl | cons b _ ih => cases b <;> simp [interleaveByFlags, ih]

private lemma mem_interleaveByFlags {bs : List Bool} {lo hi y : ℕ} :
    y ∈ interleaveByFlags bs lo hi ↔
      (lo ≤ y ∧ y < lo + bs.count false) ∨ (hi ≤ y ∧ y < hi + bs.count true) := by
  induction bs generalizing lo hi with
  | nil => simp [interleaveByFlags]
  | cons b _ ih => cases b <;> simp [interleaveByFlags, ih] <;> omega

private lemma nodup_interleaveByFlags {bs : List Bool} {lo hi : ℕ}
    (hle : lo + bs.count false ≤ hi) : (interleaveByFlags bs lo hi).Nodup := by
  induction bs generalizing lo hi with
  | nil => exact List.nodup_nil
  | cons b _ ih =>
    cases b <;> simp at hle <;> rw [interleaveByFlags, List.nodup_cons] <;>
      exact ⟨fun hm ↦ by rcases mem_interleaveByFlags.mp hm with h | h <;> omega, ih (by omega)⟩

private lemma map_decide_interleaveByFlags {bs : List Bool} {lo hi x : ℕ}
    (hlo : lo + bs.count false ≤ x) (hhi : x < hi) :
    (interleaveByFlags bs lo hi).map (fun y ↦ decide (x < y)) = bs := by
  induction bs generalizing lo hi with
  | nil => rfl
  | cons b _ ih =>
    cases b <;> simp only [List.count_cons] at hlo <;> simp only [interleaveByFlags, List.map_cons]
    · rw [decide_eq_false (by simp at hlo; omega), ih (by simp at hlo; omega) hhi]
    · rw [decide_eq_true hhi, ih hlo (by omega)]

private lemma filter_lt_interleaveByFlags {bs : List Bool} {lo hi x : ℕ}
    (hlo : lo + bs.count false ≤ x) (hhi : x ≤ hi) :
    (interleaveByFlags bs lo hi).filter (· < x) = List.range' lo (bs.count false) := by
  induction bs generalizing lo hi with
  | nil => rfl
  | cons b _ ih => cases b with
    | false =>
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hlo
      simpa [interleaveByFlags, decide_eq_true (by omega : lo < x), List.range'_succ] using
        ih (by omega) hhi
    | true =>
      simp only [List.count_cons] at hlo
      simpa [interleaveByFlags, decide_eq_false (by omega : ¬ hi < x)] using
        ih (by omega) (by omega)

private lemma filter_not_lt_interleaveByFlags {bs : List Bool} {lo hi x : ℕ}
    (hlo : lo + bs.count false ≤ x) (hhi : x < hi) :
    (interleaveByFlags bs lo hi).filter (fun y ↦ decide (¬ y < x)) =
      List.range' hi (bs.count true) := by
  induction bs generalizing lo hi with
  | nil => rfl
  | cons b _ ih => cases b with
    | false =>
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hlo
      simp only [interleaveByFlags, List.filter_cons, decide_eq_false (by omega : ¬ ¬ lo < x),
        List.count_cons, Bool.false_eq_true, ↓reduceIte]; exact ih (by omega) hhi
    | true =>
      simp only [List.count_cons] at hlo
      simp only [interleaveByFlags, List.filter_cons, decide_eq_true (by omega : ¬ hi < x),
        List.count_cons, beq_self_eq_true, ↓reduceIte, List.range'_succ]
      exact congrArg (hi :: ·) (ih (by omega) (by omega))

private lemma getLast_interleaveByFlags_append_false (flags : List Bool) (lo hi : ℕ) :
    (interleaveByFlags (flags ++ [false]) lo hi).getLast
        (by simp [List.ne_nil_iff_length_pos, length_interleaveByFlags]) =
      lo + flags.count false := by
  induction flags generalizing lo hi with
  | nil => rfl
  | cons b _ ih =>
    cases b <;> simp only [List.cons_append, interleaveByFlags] <;>
      rw [List.getLast_cons (by simp [List.ne_nil_iff_length_pos, length_interleaveByFlags]),
        ih] <;> simp; omega

private lemma eq_interleaveByFlags {x : ℕ} (xs : List ℕ) (hx : x ∉ xs) (lo hi : ℕ)
    (hlo : xs.filter (· < x) = List.range' lo (xs.filter (· < x)).length)
    (hhi : xs.filter (x < ·) = List.range' hi (xs.filter (x < ·)).length) :
    xs = interleaveByFlags (xs.map (fun y ↦ decide (x < y))) lo hi := by
  induction xs generalizing lo hi with
  | nil => rfl
  | cons y ys ih =>
    have hys : x ∉ ys := fun hm ↦ hx (List.mem_cons_of_mem _ hm)
    rcases lt_or_gt_of_ne (fun hEq ↦ hx (List.mem_cons.mpr (Or.inl hEq.symm))) with hyx | hxy
    · have hnot : ¬ x < y := not_lt.mpr hyx.le
      simp only [List.filter_cons, decide_eq_true hyx, decide_eq_false hnot, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, List.range'_succ] at hlo hhi
      injection hlo with hyl hlo'
      simp only [List.map_cons, decide_eq_false hnot, interleaveByFlags]
      exact congrArg₂ List.cons hyl (ih hys (lo + 1) hi hlo' hhi)
    · have hnot : ¬ y < x := not_lt.mpr hxy.le
      simp only [List.filter_cons, decide_eq_false hnot, decide_eq_true hxy, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, List.range'_succ] at hlo hhi
      injection hhi with hyh hhi'
      simp only [List.map_cons, decide_eq_true hxy, interleaveByFlags]
      exact congrArg₂ List.cons hyh (ih hys lo (hi + 1) hlo hhi')

private lemma count_false_add_count_true (bs : List Bool) :
    bs.count false + bs.count true = bs.length := by
  induction bs with | nil => rfl | cons b _ ih => cases b <;> simp <;> omega

private lemma sfpFreePermOfBools_mem (flags : List Bool) :
    let bs := flags ++ [false]; let x := bs.count false
    ∀ y ∈ x :: interleaveByFlags bs 0 (x + 1),
      y < (x :: interleaveByFlags bs 0 (x + 1)).length := by
  intro bs x y hy; rw [List.length_cons, length_interleaveByFlags]
  have := count_false_add_count_true bs; have : bs.count false ≤ bs.length := List.count_le_length
  have : bs.length = flags.length + 1 := by simp [bs]
  rcases List.mem_cons.mp hy with rfl | hy' <;>
    [skip; rcases mem_interleaveByFlags.mp hy' with ⟨_, _⟩ | ⟨_, _⟩] <;> omega

private lemma sfpFreePermOfBools_nodup (flags : List Bool) :
    let bs := flags ++ [false]; let x := bs.count false
    (x :: interleaveByFlags bs 0 (x + 1)).Nodup := by
  intro bs x; rw [List.nodup_cons]; refine ⟨fun hm ↦ ?_, nodup_interleaveByFlags (by omega)⟩
  rcases mem_interleaveByFlags.mp hm with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private def sfpFreePermOfBools (flags : List Bool) : FinPerm :=
  let bs := flags ++ [false]; let x := bs.count false
  permOfWord (x :: interleaveByFlags bs 0 (x + 1))
    (sfpFreePermOfBools_mem flags) (sfpFreePermOfBools_nodup flags)

private def sfpFreeEncodeBools (π : FinPerm) : List Bool :=
  match finPermWord π with | [] => [] | x :: xs => (xs.map (fun y ↦ decide (x < y))).dropLast

private lemma len_sfpFreePermOfBools (flags : List Bool) :
    (sfpFreePermOfBools flags).len = flags.length + 2 := by
  dsimp only [sfpFreePermOfBools]; rw [len_permOfWord]; simp [length_interleaveByFlags]

private lemma finPermWord_sfpFreePermOfBools (flags : List Bool) :
    let bs := flags ++ [false]; let x := bs.count false
    finPermWord (sfpFreePermOfBools flags) = x :: interleaveByFlags bs 0 (x + 1) :=
  finPermWord_permOfWord _ (sfpFreePermOfBools_mem flags) (sfpFreePermOfBools_nodup flags)

private lemma isSfpFree_sfpFreePermOfBools (flags : List Bool) :
    IsSfpFree (sfpFreePermOfBools flags) := by
  rw [isSfpFree_iff_rightmostSfp?_none, rightmostSfp?_eq_none_iff, finPermWord_sfpFreePermOfBools]
  set bs := flags ++ [false]; set x := bs.count false; set xs := interleaveByFlags bs 0 (x + 1)
  have hxpos : 1 ≤ x := by simp [x, bs]
  have hxs_len : xs.length = flags.length + 1 := by simp [xs, length_interleaveByFlags, bs]
  have hlast : (x :: xs)[flags.length + 1]'(by simp [hxs_len]) = x - 1 := by
    have hgl := getLast_interleaveByFlags_append_false flags 0 (x + 1)
    rw [List.getLast_eq_getElem (List.ne_nil_of_length_pos
      (by simp [length_interleaveByFlags]))] at hgl
    have hxf : flags.count false = x - 1 := by simp [x, bs]
    rw [List.getElem_cons_succ]; simpa [xs, bs, length_interleaveByFlags, hxf] using hgl
  intro i hi; rcases (isStrongFixedPointInWord_def _ _).mp hi with ⟨hl, hr⟩
  have hle : i.val ≤ flags.length + 1 := Nat.le_of_lt_succ (i.isLt.trans_eq (by simp [hxs_len]))
  rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hipos
  · have h0 := hr ⟨flags.length + 1, by simp [hxs_len]⟩ (Fin.lt_def.mpr (by dsimp; omega))
    simp only [← hi0, List.getElem_cons_zero, hlast] at h0; omega
  · have hleft := hl ⟨0, Nat.succ_pos _⟩ (Fin.lt_def.mpr (by dsimp; exact hipos))
    rcases lt_or_eq_of_le hle with hilt | hilast
    · have hright := hr ⟨flags.length + 1, by simp [hxs_len]⟩ (Fin.lt_def.mpr hilt)
      rw [List.getElem_cons_zero] at hleft; rw [hlast] at hright; omega
    · simp only [hilast, List.getElem_cons_zero, hlast] at hleft; omega

private lemma isOneQuicksortable_sfpFreePermOfBools (flags : List Bool) :
    IsOneQuicksortable (sfpFreePermOfBools flags) := by
  rw [isOneQuicksortable_def]
  have hnone := (isSfpFree_iff_rightmostSfp?_none _).mp (isSfpFree_sfpFreePermOfBools flags)
  rw [finPermWord_sfpFreePermOfBools] at hnone ⊢
  set bs := flags ++ [false]; set x := bs.count false; set xs := interleaveByFlags bs 0 (x + 1)
  have hflt : xs.filter (· < x) = List.range' 0 x :=
    filter_lt_interleaveByFlags (Nat.zero_add x).le (Nat.le_succ x)
  have hfgt : xs.filter (fun y ↦ decide (¬ y < x)) = List.range' (x + 1) (bs.count true) :=
    filter_not_lt_interleaveByFlags (Nat.zero_add x).le (Nat.lt_succ_self x)
  rw [quickPass_cons_none _ _ hnone, pairwise_split_iff (fun _ hy ↦ of_decide_eq_true
    (List.mem_filter.mp hy).2) (fun y hy ↦ by rw [hfgt, mem_range'_one] at hy; omega), hflt, hfgt]
  exact ⟨pairwise_lt_range' 0 x, pairwise_lt_range' (x + 1) (bs.count true)⟩

private lemma sfpFreeEncodeBools_sfpFreePermOfBools (flags : List Bool) :
    sfpFreeEncodeBools (sfpFreePermOfBools flags) = flags := by
  dsimp only [sfpFreeEncodeBools]; rw [finPermWord_sfpFreePermOfBools]
  dsimp only; rw [map_decide_interleaveByFlags (Nat.zero_add _).le (Nat.lt_succ_self _),
    List.dropLast_concat]

private lemma count_false_map_decide {x : ℕ} (xs : List ℕ) (hx : x ∉ xs) :
    (xs.map (fun y ↦ decide (x < y))).count false = (xs.filter (· < x)).length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hys : x ∉ ys := fun h ↦ hx (List.mem_cons_of_mem _ h)
    rcases lt_or_gt_of_ne (fun h ↦ hx (List.mem_cons.mpr (Or.inl h.symm))) with hyx | hxy
    · simp [decide_eq_false (not_lt.mpr hyx.le), hyx, ih hys]
    · simp [decide_eq_true hxy, not_lt.mpr hxy.le, ih hys]

private lemma sfpFreePermOfBools_sfpFreeEncodeBools {π : FinPerm} {m : ℕ} (hlen : π.len = m + 2)
    (hq : IsOneQuicksortable π) (hs : IsSfpFree π) :
    sfpFreePermOfBools (sfpFreeEncodeBools π) = π ∧ (sfpFreeEncodeBools π).length = m := by
  have hwlen : (finPermWord π).length = m + 2 := (length_finPermWord π).trans hlen
  have hnone := (isSfpFree_iff_rightmostSfp?_none π).mp hs
  have hnd := nodup_finPermWord π; have hmem := @mem_finPermWord_iff π
  cases hw : finPermWord π with
  | nil => rw [hw] at hwlen; simp at hwlen
  | cons x xs =>
    rw [hw] at hwlen hnone hnd
    have hxs_len : xs.length = m + 1 := by simp at hwlen; omega
    have hxs_ne : xs ≠ [] := by simp [List.ne_nil_iff_length_pos, hxs_len]
    have hx_nx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hqp : (quickPass (x :: xs)).Pairwise (· < ·) := by
      simpa [isOneQuicksortable_def, hw] using hq
    rw [quickPass_cons_none x xs hnone, pairwise_split_iff
      (fun _ hy ↦ of_decide_eq_true (List.mem_filter.mp hy).2) fun y hy ↦ by
        rcases List.mem_filter.mp hy with ⟨hyxs, hny⟩
        exact lt_of_le_of_ne (le_of_not_gt (by simpa using hny)) (fun hE ↦ hx_nx (hE.symm ▸ hyxs))]
      at hqp
    have hx_lt : x < m + 2 := (hmem.mp (hw ▸ List.mem_cons_self)).trans_eq hlen
    have hmem_xs : ∀ a, a < m + 2 → a ≠ x → a ∈ xs := fun a ha hne ↦
      (List.mem_cons.mp (hw ▸ hmem.mpr (hlen ▸ ha))).resolve_left hne
    have hlt_eq : xs.filter (· < x) = List.range' 0 x :=
      pairwise_lt_eq_of_mem_iff hqp.1 (pairwise_lt_range' 0 x) fun a ↦ by
        rw [List.mem_filter, decide_eq_true_eq, mem_range'_one, Nat.zero_add]
        exact ⟨fun ⟨_, h⟩ ↦ ⟨Nat.zero_le _, h⟩, fun ⟨_, ha⟩ ↦ ⟨hmem_xs a (by omega) (by omega), ha⟩⟩
    have hgt_flt : xs.filter (fun y ↦ decide (¬ y < x)) = xs.filter (x < ·) :=
      List.filter_congr fun y hy ↦ by
        have : y ≠ x := fun hE ↦ hx_nx (hE ▸ hy)
        by_cases h : y < x <;> simp [h, show x < y ↔ ¬ y < x by omega]
    have hgt_eq : xs.filter (x < ·) = List.range' (x + 1) (m + 1 - x) :=
      pairwise_lt_eq_of_mem_iff (hgt_flt ▸ hqp.2) (pairwise_lt_range' (x + 1) (m + 1 - x))
        fun a ↦ by
          rw [List.mem_filter, decide_eq_true_eq, mem_range'_one]
          refine ⟨fun ⟨ha, hxa⟩ ↦ ⟨hxa, ?_⟩, fun ⟨hxa, _⟩ ↦ ⟨hmem_xs a (by omega) (by omega), hxa⟩⟩
          have ham : a < m + 2 := (hmem.mp (hw ▸ List.mem_cons_of_mem _ ha)).trans_eq hlen; omega
    have hlast_lt : xs.getLast hxs_ne < x := by
      by_contra hnot
      have hx_lt_last : x < xs.getLast hxs_ne := lt_of_le_of_ne (not_lt.mp hnot)
        (fun hE : x = xs.getLast hxs_ne ↦ hx_nx (hE ▸ List.getLast_mem hxs_ne))
      refine (rightmostSfp?_eq_none_iff.mp hnone) ⟨m + 1, by simp [hxs_len]⟩
        ((isStrongFixedPointInWord_def _ _).mpr ⟨fun j hj ↦ ?_, fun j hj ↦ by
          have : m + 1 < j.val := hj; have := j.isLt; simp only [List.length_cons, hxs_len] at *
          omega⟩)
      rw [show (x :: xs)[m + 1]'(by simp [hxs_len]) = xs.getLast hxs_ne by
        rw [List.getElem_cons_succ, List.getLast_eq_getElem hxs_ne]; congr 1; omega]
      cases j using Fin.cases with
      | zero => exact hx_lt_last
      | succ k =>
        have hklt : k.val < xs.dropLast.length := by
          have : k.val + 1 < m + 1 := hj; simp [hxs_len]; omega
        have hdl : xs[k.val] ∈ xs.dropLast :=
          (List.getElem_dropLast (i := k.val) hklt) ▸ List.getElem_mem hklt
        dsimp only [Fin.val_castSucc, Fin.val_succ, List.getElem_cons_succ]
        by_cases hjx : xs[k.val] < x
        · exact hjx.trans hx_lt_last
        · have hpw := hqp.2
          rw [← List.dropLast_append_getLast hxs_ne, List.filter_append, List.filter_singleton,
            decide_eq_true hnot, Bool.cond_true, List.pairwise_append] at hpw
          exact hpw.2.2 _ (List.mem_filter.mpr ⟨hdl, decide_eq_true hjx⟩) _
            (List.mem_singleton_self _)
    let bs := xs.map (fun y ↦ decide (x < y))
    have hbs_ne : bs ≠ [] := by simp [bs, hxs_ne]
    have hbs_last : bs.getLast hbs_ne = false := by
      rw [List.getLast_eq_getElem hbs_ne]; simp only [bs, List.getElem_map, List.length_map]
      rw [← List.getLast_eq_getElem hxs_ne]; exact decide_eq_false (not_lt.mpr hlast_lt.le)
    refine ⟨finPermWord_injective ?_, by dsimp only [sfpFreeEncodeBools]; rw [hw]; simp [hxs_len]⟩
    dsimp only [sfpFreeEncodeBools]; rw [hw, finPermWord_sfpFreePermOfBools,
      show bs.dropLast ++ [false] = bs by conv_rhs => rw [← List.dropLast_append_getLast hbs_ne,
        hbs_last], show bs.count false = x by rw [count_false_map_decide xs hx_nx, hlt_eq,
        List.length_range']]
    exact congrArg (x :: ·) (eq_interleaveByFlags xs hx_nx 0 (x + 1) (by simp [hlt_eq])
      (by simp [hgt_eq])).symm

private def encodeSfpFree (π : FinPerm) : List QuickLetter :=
  if π.len = 0 then [] else if π.len = 1 then [.a]
  else .a :: boolsToBlockTail .a (sfpFreeEncodeBools π)

private def decodeSfpFree : List QuickLetter → FinPerm
  | [] | [_] => epsilon | _ :: y :: ys => sfpFreePermOfBools (blockTailToBools .a (y :: ys))

private lemma finPermWord_epsilon : finPermWord epsilon = [] :=
  List.eq_nil_of_length_eq_zero ((length_finPermWord epsilon).trans len_epsilon)

private lemma encodeSfpFree_spec {π : FinPerm} (hq : IsOneQuicksortable π) (hs : IsSfpFree π) :
    (encodeSfpFree π).length = π.len ∧ encodeSfpFree π ∈ quicksortBlockRegex.star.matches' ∧
      decodeSfpFree (encodeSfpFree π) = π := by
  rcases hlen : π.len with _ | _ | m
  · obtain rfl : π = epsilon := eq_epsilon_iff_len_eq_zero.mpr hlen
    rw [mem_matches'_quicksortBlockRegex_star]; simp [encodeSfpFree, decodeSfpFree]
  · exact absurd hlen (len_ne_one_of_isSfpFree hs)
  · obtain ⟨hperm, hblen⟩ := sfpFreePermOfBools_sfpFreeEncodeBools hlen hq hs
    rw [show encodeSfpFree π = .a :: boolsToBlockTail .a (sfpFreeEncodeBools π) by
      simp [encodeSfpFree, hlen]]
    refine ⟨by simp [hblen], mem_matches'_quicksortBlockRegex_star.mpr
        (Or.inr ⟨_, rfl, validBlockTail_boolsToBlockTail .a _⟩), ?_⟩
    cases hbt : boolsToBlockTail .a (sfpFreeEncodeBools π) with
    | nil =>
      have h := length_boolsToBlockTail .a (sfpFreeEncodeBools π); rw [hbt] at h; simp at h
    | cons _ _ =>
      dsimp only [decodeSfpFree]; rw [← hbt, blockTailToBools_boolsToBlockTail, hperm]

private lemma decodeSfpFree_spec {w : List QuickLetter}
    (hw : w ∈ quicksortBlockRegex.star.matches') :
    (decodeSfpFree w).len = w.length ∧ IsOneQuicksortable (decodeSfpFree w) ∧
      IsSfpFree (decodeSfpFree w) ∧ encodeSfpFree (decodeSfpFree w) = w := by
  rcases mem_matches'_quicksortBlockRegex_star.mp hw with rfl | ⟨xs, rfl, hval⟩
  · exact ⟨rfl, by simp [decodeSfpFree, isOneQuicksortable_def, finPermWord_epsilon], by
      simp [decodeSfpFree, isSfpFree_iff_rightmostSfp?_none, finPermWord_epsilon,
        rightmostSfp?_eq_none_iff], rfl⟩
  · cases xs with
    | nil => simp [validBlockTail] at hval
    | cons y ys =>
      dsimp only [decodeSfpFree]
      have hlen : (sfpFreePermOfBools (blockTailToBools .a (y :: ys))).len = ys.length + 2 := by
        rw [len_sfpFreePermOfBools, length_blockTailToBools]
      refine ⟨hlen, isOneQuicksortable_sfpFreePermOfBools _, isSfpFree_sfpFreePermOfBools _, ?_⟩
      simp only [encodeSfpFree, hlen]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        sfpFreeEncodeBools_sfpFreePermOfBools, boolsToBlockTail_blockTailToBools .a y ys hval]

private lemma isStrongFixedPointInWord_map_add (w : List ℕ) (c : ℕ)
    (i : Fin (w.map (· + c)).length) : IsStrongFixedPointInWord (w.map (· + c)) i ↔
      IsStrongFixedPointInWord w (i.cast (List.length_map _)) := by
  simp only [isStrongFixedPointInWord_def]
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩,
    fun ⟨hl, hr⟩ ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · have h := hl (j.cast (List.length_map _).symm) (Fin.lt_def.mpr hj)
    rw [List.getElem_map, List.getElem_map] at h; exact Nat.lt_of_add_lt_add_right h
  · have h := hr (j.cast (List.length_map _).symm) (Fin.lt_def.mpr hj)
    rw [List.getElem_map, List.getElem_map] at h; exact Nat.lt_of_add_lt_add_right h
  · simpa [List.getElem_map] using hl (j.cast (List.length_map _)) (Fin.lt_def.mpr hj)
  · simpa [List.getElem_map] using hr (j.cast (List.length_map _)) (Fin.lt_def.mpr hj)

private lemma rightmostSfp?_map_add (w : List ℕ) (c : ℕ) : rightmostSfp? (w.map (· + c)) =
    (rightmostSfp? w).map (Fin.cast (List.length_map _).symm) := by
  rcases h : rightmostSfp? w with _ | idx
  · rw [Option.map_none, rightmostSfp?_eq_none_iff]; exact fun i hi ↦
      (rightmostSfp?_eq_none_iff.mp h) (i.cast (List.length_map _))
        ((isStrongFixedPointInWord_map_add w c i).mp hi)
  · rw [Option.map_some, rightmostSfp?_eq_some_iff]
    obtain ⟨hsfp, hmax⟩ := rightmostSfp?_eq_some_iff.mp h
    exact ⟨(isStrongFixedPointInWord_map_add w c _).mpr (by simpa using hsfp), fun j hj hjs ↦
      hmax (j.cast (List.length_map _)) hj ((isStrongFixedPointInWord_map_add w c j).mp hjs)⟩

private lemma quickPass_map_add (w : List ℕ) (c : ℕ) :
    quickPass (w.map (· + c)) = (quickPass w).map (· + c) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    cases w with
    | nil => simp
    | cons x xs =>
      rw [List.map_cons]; have hcons : (x + c) :: xs.map (· + c) = (x :: xs).map (· + c) := rfl
      rcases h : rightmostSfp? (x :: xs) with _ | idx
      · have hm : rightmostSfp? ((x + c) :: xs.map (· + c)) = none := by
          change rightmostSfp? ((x :: xs).map (· + c)) = none; rw [rightmostSfp?_map_add, h]; rfl
        rw [quickPass_cons_none _ _ hm, quickPass_cons_none _ _ h]
        simp [List.filter_map, List.filter_congr]
      · have hm : rightmostSfp? ((x + c) :: xs.map (· + c)) =
            some (idx.cast (List.length_map _).symm) := by
          change rightmostSfp? ((x :: xs).map (· + c)) = _
          rw [rightmostSfp?_map_add, h, Option.map_some]
        have htk := ih ((x :: xs).take idx.val).length
          (by rw [List.length_take, ← hlen]; exact (Nat.min_le_left _ _).trans_lt idx.isLt) _ rfl
        have hdr := ih ((x :: xs).drop (idx.val + 1)).length
          (by rw [List.length_drop, ← hlen]; have := idx.isLt; omega) _ rfl
        rw [List.map_take, List.map_cons] at htk; rw [List.map_drop, List.map_cons] at hdr
        rw [quickPass_cons_some _ _ hm, quickPass_cons_some _ _ h]
        simp only [List.map_append, List.map_cons, List.map_nil, Fin.val_cast, htk, hdr,
          show ((x + c) :: xs.map (· + c))[idx.val]'(by
            rw [hcons, List.length_map]; exact idx.isLt) = (x :: xs)[idx.val] + c by
          simp only [hcons, List.getElem_map]]

/-- Word-level concatenation `finPermWord πL ++ [πL.len] ++ (finPermWord πR).map (· + πL.len + 1)`
inserting a global strong fixed point separating `πL` and `πR`. -/
def combineSfpWord (πL πR : FinPerm) : List ℕ :=
  finPermWord πL ++ [πL.len] ++ (finPermWord πR).map (· + (πL.len + 1))

private lemma length_combineSfpWord (πL πR : FinPerm) :
    (combineSfpWord πL πR).length = πL.len + 1 + πR.len := by simp [combineSfpWord]; omega

private lemma combineSfpWord_getElem_left (πL πR : FinPerm) {m : ℕ}
    (hm : m < (finPermWord πL).length) (h : m < (combineSfpWord πL πR).length) :
    (combineSfpWord πL πR)[m]'h = (finPermWord πL)[m]'hm := by
  dsimp only [combineSfpWord] at h ⊢
  exact (List.getElem_append_left (by rw [List.length_append]; omega)).trans
    (List.getElem_append_left hm)

private lemma combineSfpWord_getElem_mid (πL πR : FinPerm)
    (h : πL.len < (combineSfpWord πL πR).length) : (combineSfpWord πL πR)[πL.len]'h = πL.len := by
  dsimp only [combineSfpWord] at h ⊢
  rw [List.getElem_append_left (by simp), List.getElem_append_right (length_finPermWord πL).le]
  simp [length_finPermWord]

private lemma combineSfpWord_getElem_right (πL πR : FinPerm) {m : ℕ} (hm : πL.len + 1 ≤ m)
    (h : m < (combineSfpWord πL πR).length) (hmR : m - (πL.len + 1) < (finPermWord πR).length) :
    (combineSfpWord πL πR)[m]'h = (finPermWord πR)[m - (πL.len + 1)]'hmR + (πL.len + 1) := by
  dsimp only [combineSfpWord] at h ⊢
  rw [List.getElem_append_right (by simp; omega), List.getElem_map]; congr 1; simp

private lemma mem_combineSfpWord_lt (πL πR : FinPerm) :
    ∀ x ∈ combineSfpWord πL πR, x < (combineSfpWord πL πR).length := by
  intro x hx; rw [length_combineSfpWord]
  simp only [combineSfpWord, List.mem_append, List.mem_singleton, List.mem_map] at hx
  rcases hx with (hxL | rfl) | ⟨_, hyR, rfl⟩ <;>
    first | (have := mem_finPermWord_lt hxL; omega) | omega |
      (have := mem_finPermWord_lt hyR; omega)

private lemma nodup_combineSfpWord (πL πR : FinPerm) : (combineSfpWord πL πR).Nodup := by
  dsimp only [combineSfpWord]; rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨nodup_finPermWord πL, List.nodup_singleton _, fun x hx y hy hEq ↦ ?_⟩,
    (nodup_finPermWord πR).map (fun _ _ h ↦ Nat.add_right_cancel h), fun x hx y hy hEq ↦ ?_⟩
  · simp only [List.mem_singleton] at hy; subst hEq hy; exact (mem_finPermWord_lt hx).ne rfl
  · simp only [List.mem_map, List.mem_append, List.mem_singleton] at hx hy
    rcases hy with ⟨_, _, rfl⟩; rcases hx with hxL | rfl <;>
      [have := mem_finPermWord_lt hxL; skip] <;> omega

/-- Combine two permutations `πL` and `πR` around a new separating strong fixed point at index
`πL.len`. -/
def combineSfpPerm (πL πR : FinPerm) : FinPerm :=
  permOfWord (combineSfpWord πL πR) (mem_combineSfpWord_lt πL πR) (nodup_combineSfpWord πL πR)

@[simp] theorem len_combineSfpPerm (πL πR : FinPerm) :
    (combineSfpPerm πL πR).len = πL.len + 1 + πR.len := by
  dsimp only [combineSfpPerm]; rw [len_permOfWord, length_combineSfpWord]

theorem finPermWord_combineSfpPerm (πL πR : FinPerm) :
    finPermWord (combineSfpPerm πL πR) = combineSfpWord πL πR := finPermWord_permOfWord _ _ _

private lemma rightmostSfp?_combineSfpWord (πL πR : FinPerm) (hs : IsSfpFree πR) :
    rightmostSfp? (combineSfpWord πL πR) =
      some ⟨πL.len, by rw [length_combineSfpWord]; omega⟩ := by
  have hmid := combineSfpWord_getElem_mid πL πR (by rw [length_combineSfpWord]; omega)
  have hj_R (j : Fin (combineSfpWord πL πR).length) (h : πL.len + 1 ≤ j.val) :
      j.val - (πL.len + 1) < (finPermWord πR).length := by
    have := j.isLt.trans_eq (length_combineSfpWord πL πR); rw [length_finPermWord]; omega
  rw [rightmostSfp?_eq_some_iff, isStrongFixedPointInWord_def]
  refine ⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun j hj hjs ↦ ?_⟩
  · have hjL : j.val < (finPermWord πL).length :=
      (Fin.lt_def.mp hj).trans_eq (length_finPermWord πL).symm
    rw [hmid, combineSfpWord_getElem_left πL πR hjL j.isLt]
    exact mem_finPermWord_lt (List.getElem_mem hjL)
  · rw [hmid, combineSfpWord_getElem_right πL πR (Fin.lt_def.mp hj) j.isLt
      (hj_R j (Fin.lt_def.mp hj))]; omega
  · rcases (isStrongFixedPointInWord_def _ _).mp hjs with ⟨hl, hr⟩
    have hjR := hj_R j (Fin.lt_def.mp hj)
    have hj_eq := combineSfpWord_getElem_right πL πR (Fin.lt_def.mp hj) j.isLt hjR
    let idxR (u : Fin (finPermWord πR).length) : Fin (combineSfpWord πL πR).length :=
      ⟨πL.len + 1 + u.val,
        by have := u.isLt.trans_eq (length_finPermWord πR); rw [length_combineSfpWord]; omega⟩
    have hidxR (u : Fin (finPermWord πR).length) :
        (combineSfpWord πL πR)[(idxR u).val] = (finPermWord πR)[u.val] + (πL.len + 1) := by
      simpa [idxR] using combineSfpWord_getElem_right πL πR (by dsimp [idxR]; omega)
        (idxR u).isLt (by simpa [idxR] using u.isLt)
    refine (rightmostSfp?_eq_none_iff.mp ((isSfpFree_iff_rightmostSfp?_none πR).mp hs))
      ⟨j.val - (πL.len + 1), hjR⟩ ((isStrongFixedPointInWord_def _ _).mpr ⟨fun u hu ↦ ?_,
        fun u hu ↦ ?_⟩)
    · have h1 := hl (idxR u) <| Fin.lt_def.mpr <| by
        dsimp [idxR]; have : u.val < j.val - (πL.len + 1) := hu; omega
      rw [hidxR, hj_eq] at h1; dsimp only; omega
    · have h1 := hr (idxR u) <| Fin.lt_def.mpr <| by
        dsimp [idxR]; have : j.val - (πL.len + 1) < u.val := hu; omega
      rw [hidxR, hj_eq] at h1; dsimp only; omega

private lemma quickPass_eq_of_rightmostSfp_some (w : List ℕ) (idx : Fin w.length)
    (h : rightmostSfp? w = some idx) :
    quickPass w = quickPass (w.take idx.val) ++ [w[idx.val]] ++ quickPass (w.drop (idx.val + 1)) :=
  match w with | [] => Fin.elim0 idx | x :: xs => quickPass_cons_some x xs h

private lemma isOneQuicksortable_combineSfpPerm (πL πR : FinPerm) (hs : IsSfpFree πR) :
    IsOneQuicksortable (combineSfpPerm πL πR) ↔
      IsOneQuicksortable πL ∧ IsOneQuicksortable πR := by
  simp only [isOneQuicksortable_def]; rw [finPermWord_combineSfpPerm,
    quickPass_eq_of_rightmostSfp_some _ _ (rightmostSfp?_combineSfpWord πL πR hs)]
  have htake : (combineSfpWord πL πR).take πL.len = finPermWord πL := by
    dsimp only [combineSfpWord]; rw [List.append_assoc, List.take_left' (length_finPermWord πL)]
  have hdrop : (combineSfpWord πL πR).drop (πL.len + 1) =
      (finPermWord πR).map (· + (πL.len + 1)) := by
    dsimp only [combineSfpWord]; rw [List.drop_left' (by simp [length_finPermWord])]
  dsimp only; rw [htake, combineSfpWord_getElem_mid πL πR (by rw [length_combineSfpWord]; omega),
    hdrop, quickPass_map_add, pairwise_split_iff (fun _ hx ↦ mem_finPermWord_lt
      (mem_quickPass_iff.mp hx)) (fun _ hy ↦ by
        simp only [List.mem_map] at hy; rcases hy with ⟨_, _, rfl⟩; omega)]
  refine and_congr Iff.rfl ?_; simp only [List.pairwise_map, Nat.add_lt_add_iff_right]

private lemma val_eq_idx_of_sfp (π : FinPerm) (idx : Fin (finPermWord π).length)
    (hsfp : IsStrongFixedPointInWord (finPermWord π) idx) :
    (finPermWord π)[idx.val] = idx.val := by
  rw [isStrongFixedPointInWord_def] at hsfp
  have htk : ((finPermWord π).take idx.val).length = idx.val := List.length_take_of_le idx.isLt.le
  have hss1 : ((finPermWord π).take idx.val).toFinset ⊆
      Finset.range (finPermWord π)[idx.val] := by
    intro y hy; rw [List.mem_toFinset, List.mem_iff_getElem] at hy
    rcases hy with ⟨j, hj, rfl⟩; rw [htk] at hj; rw [Finset.mem_range, List.getElem_take]
    exact hsfp.1 ⟨j, hj.trans idx.isLt⟩ (Fin.lt_def.mpr hj)
  have hss2 : Finset.range (finPermWord π)[idx.val] ⊆
      ((finPermWord π).take idx.val).toFinset := by
    intro y hy; rw [Finset.mem_range] at hy
    rcases List.mem_iff_getElem.mp (mem_finPermWord_iff.mpr
      (hy.trans (mem_finPermWord_lt (List.getElem_mem idx.isLt)))) with ⟨j, hj, hjy⟩
    have hji : j < idx.val := by_contra fun hge ↦ by
      have hgt : idx.val < j := lt_of_le_of_ne (not_lt.mp hge) (fun hE ↦ by subst hE; omega)
      have := hsfp.2 ⟨j, hj⟩ (Fin.lt_def.mpr hgt); dsimp only at this; omega
    rw [List.mem_toFinset, List.mem_iff_getElem]; exact ⟨j, htk.symm ▸ hji, by simp [hjy]⟩
  have hc := congrArg Finset.card (Finset.Subset.antisymm hss1 hss2)
  rwa [List.toFinset_card_of_nodup ((nodup_finPermWord π).sublist (List.take_sublist _ _)),
    htk, Finset.card_range, eq_comm] at hc

private lemma permOfWordPrefix_mem (π : FinPerm) (idx : Fin (finPermWord π).length)
    (hsfp : IsStrongFixedPointInWord (finPermWord π) idx) :
    ∀ x ∈ (finPermWord π).take idx.val, x < ((finPermWord π).take idx.val).length := by
  intro x hx; rw [List.length_take_of_le idx.isLt.le, ← val_eq_idx_of_sfp π idx hsfp]
  rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  rw [List.length_take_of_le idx.isLt.le] at hj; rw [List.getElem_take]
  exact ((isStrongFixedPointInWord_def _ _).mp hsfp).1 ⟨j, hj.trans idx.isLt⟩ (Fin.lt_def.mpr hj)

private lemma suffix_elem_gt {π : FinPerm} {idx : Fin (finPermWord π).length}
    (hsfp : IsStrongFixedPointInWord (finPermWord π) idx) {j : ℕ}
    (hj : j < ((finPermWord π).drop (idx.val + 1)).length) :
    idx.val < ((finPermWord π).drop (idx.val + 1))[j] := by
  rw [List.length_drop] at hj
  have h1 := ((isStrongFixedPointInWord_def _ _).mp hsfp).2 ⟨idx.val + 1 + j, by omega⟩
    (Fin.lt_def.mpr (by dsimp; omega))
  dsimp only at h1; rwa [val_eq_idx_of_sfp π idx hsfp, ← List.getElem_drop] at h1

private lemma permOfWordSuffix_mem (π : FinPerm) (idx : Fin (finPermWord π).length)
    (hsfp : IsStrongFixedPointInWord (finPermWord π) idx) :
    ∀ x ∈ ((finPermWord π).drop (idx.val + 1)).map (· - (idx.val + 1)),
      x < (((finPermWord π).drop (idx.val + 1)).map (· - (idx.val + 1))).length := by
  intro x hx
  simp only [List.mem_map, List.length_map, List.length_drop, length_finPermWord] at hx ⊢
  rcases hx with ⟨_, hy, rfl⟩; have := mem_finPermWord_lt (List.mem_of_mem_drop hy)
  rcases List.mem_iff_getElem.mp hy with ⟨_, hj, rfl⟩; have := suffix_elem_gt hsfp hj; omega

private def permOfWordPrefix (π : FinPerm) (idx : Fin (finPermWord π).length)
    (hsfp : IsStrongFixedPointInWord (finPermWord π) idx) : FinPerm :=
  permOfWord ((finPermWord π).take idx.val) (permOfWordPrefix_mem π idx hsfp)
    ((nodup_finPermWord π).sublist (List.take_sublist _ _))

private def permOfWordSuffix (π : FinPerm) (idx : Fin (finPermWord π).length)
    (hsfp : IsStrongFixedPointInWord (finPermWord π) idx) : FinPerm :=
  permOfWord (((finPermWord π).drop (idx.val + 1)).map (· - (idx.val + 1)))
    (permOfWordSuffix_mem π idx hsfp) (((nodup_finPermWord π).sublist
      (List.drop_sublist _ _)).map_on fun _ ha _ hb _ ↦ by
      rcases List.mem_iff_getElem.mp ha with ⟨_, hja, rfl⟩
      rcases List.mem_iff_getElem.mp hb with ⟨_, hjb, rfl⟩
      have := suffix_elem_gt hsfp hja; have := suffix_elem_gt hsfp hjb; omega)

private lemma len_permOfWordPrefix (π : FinPerm) (idx : Fin (finPermWord π).length)
    (hsfp : IsStrongFixedPointInWord (finPermWord π) idx) :
    (permOfWordPrefix π idx hsfp).len = idx.val := by
  dsimp only [permOfWordPrefix]; rw [len_permOfWord, List.length_take_of_le idx.isLt.le]

private lemma len_permOfWordSuffix (π : FinPerm) (idx : Fin (finPermWord π).length)
    (hsfp : IsStrongFixedPointInWord (finPermWord π) idx) :
    (permOfWordSuffix π idx hsfp).len = π.len - (idx.val + 1) := by
  dsimp only [permOfWordSuffix]; rw [len_permOfWord, List.length_map, List.length_drop]
  have := length_finPermWord π; omega

private lemma combineSfpPerm_split (π : FinPerm) (idx : Fin (finPermWord π).length)
    (hsfp : IsStrongFixedPointInWord (finPermWord π) idx) :
    combineSfpPerm (permOfWordPrefix π idx hsfp) (permOfWordSuffix π idx hsfp) = π := by
  apply finPermWord_injective; rw [finPermWord_combineSfpPerm]
  dsimp only [combineSfpWord, permOfWordPrefix, permOfWordSuffix]
  rw [finPermWord_permOfWord, finPermWord_permOfWord, len_permOfWord,
    List.length_take_of_le idx.isLt.le, List.map_map]
  have hmap : (((finPermWord π).drop (idx.val + 1)).map
      ((· + (idx.val + 1)) ∘ (· - (idx.val + 1)))) = (finPermWord π).drop (idx.val + 1) := by
    refine (List.map_congr_left fun y hy ↦ ?_).trans (List.map_id _)
    rcases List.mem_iff_getElem.mp hy with ⟨_, hj, rfl⟩
    have := suffix_elem_gt hsfp hj; dsimp only [Function.comp_apply, id_eq]; omega
  rw [hmap, show [idx.val] = [(finPermWord π)[idx.val]] from congrArg (· :: [])
    (val_eq_idx_of_sfp π idx hsfp).symm, List.append_assoc, List.singleton_append,
    ← List.drop_eq_getElem_cons idx.isLt, List.take_append_drop]

private lemma isSfpFree_permOfWordSuffix {π : FinPerm} {idx : Fin (finPermWord π).length}
    (h : rightmostSfp? (finPermWord π) = some idx) :
    IsSfpFree (permOfWordSuffix π idx (rightmostSfp?_eq_some_iff.mp h).1) := by
  rw [isSfpFree_iff_rightmostSfp?_none, rightmostSfp?_eq_none_iff]
  obtain ⟨hsfp, hmax⟩ := rightmostSfp?_eq_some_iff.mp h
  have hsfp' := (isStrongFixedPointInWord_def _ _).mp hsfp
  have hfw : finPermWord (permOfWordSuffix π idx hsfp) =
      ((finPermWord π).drop (idx.val + 1)).map (· - (idx.val + 1)) := finPermWord_permOfWord _ _ _
  have hlen_R : (finPermWord (permOfWordSuffix π idx hsfp)).length =
      (finPermWord π).length - (idx.val + 1) := by rw [hfw, List.length_map, List.length_drop]
  let uR (u : Fin (finPermWord π).length) (hu : idx < u) :
      Fin (finPermWord (permOfWordSuffix π idx hsfp)).length :=
    ⟨u.val - (idx.val + 1), by rw [hlen_R]; have := u.isLt; have : idx.val < u.val := hu; omega⟩
  have hvalR (u : Fin (finPermWord π).length) (hu : idx < u) :
      (finPermWord (permOfWordSuffix π idx hsfp))[(uR u hu).val] =
        (finPermWord π)[u.val] - (idx.val + 1) := by
    have : idx.val < u.val := hu
    simp only [uR, hfw, List.getElem_map, List.getElem_drop]; congr 2; omega
  intro j hjs; rcases (isStrongFixedPointInWord_def _ _).mp hjs with ⟨hl, hr⟩
  let jF : Fin (finPermWord π).length :=
    ⟨idx.val + 1 + j.val, by have := j.isLt.trans_eq hlen_R; omega⟩
  have hj_gt : idx < jF := Fin.lt_def.mpr (by dsimp [jF]; omega)
  have hj_eq : (finPermWord (permOfWordSuffix π idx hsfp))[j.val] =
      (finPermWord π)[jF.val] - (idx.val + 1) := by simpa [uR, jF] using hvalR jF hj_gt
  refine hmax jF hj_gt ((isStrongFixedPointInWord_def _ _).mpr ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩)
  · rcases lt_trichotomy u idx with hlt | rfl | hgt
    · exact (hsfp'.1 u hlt).trans (hsfp'.2 jF hj_gt)
    · exact hsfp'.2 jF hj_gt
    · have h1 := hl (uR u hgt) <| Fin.lt_def.mpr <| by
        dsimp [uR]; have : u.val < idx.val + 1 + j.val := hu; omega
      rw [hvalR u hgt, hj_eq] at h1; have := hsfp'.2 u hgt; omega
  · have hgt : idx < u := Fin.lt_def.mpr (by have : idx.val + 1 + j.val < u.val := hu; omega)
    have h1 := hr (uR u hgt) <| Fin.lt_def.mpr <| by
      dsimp [uR]; have : idx.val + 1 + j.val < u.val := hu; omega
    rw [hvalR u hgt, hj_eq] at h1; have := hsfp'.2 u hgt; omega

private lemma permOfWordPrefix_combineSfpPerm (πL πR : FinPerm)
    (idx : Fin (finPermWord (combineSfpPerm πL πR)).length) (hidx : idx.val = πL.len)
    (hsfp : IsStrongFixedPointInWord (finPermWord (combineSfpPerm πL πR)) idx) :
    permOfWordPrefix (combineSfpPerm πL πR) idx hsfp = πL := by
  apply finPermWord_injective; dsimp only [permOfWordPrefix, combineSfpWord]
  rw [finPermWord_permOfWord, hidx, finPermWord_combineSfpPerm, combineSfpWord, List.append_assoc,
    List.take_left' (length_finPermWord πL)]

private lemma permOfWordSuffix_combineSfpPerm (πL πR : FinPerm)
    (idx : Fin (finPermWord (combineSfpPerm πL πR)).length) (hidx : idx.val = πL.len)
    (hsfp : IsStrongFixedPointInWord (finPermWord (combineSfpPerm πL πR)) idx) :
    permOfWordSuffix (combineSfpPerm πL πR) idx hsfp = πR := by
  apply finPermWord_injective; dsimp only [permOfWordSuffix]
  rw [finPermWord_permOfWord, hidx, finPermWord_combineSfpPerm, combineSfpWord,
    List.drop_left' (by simp [length_finPermWord]), List.map_map]
  exact (List.map_congr_left fun _ _ ↦ by simp).trans (List.map_id _)

/-- Encode a permutation `π` into a word over `QuickLetter` by splitting recursively at its
rightmost strong fixed point (`bisc_subm.tex`, line 668). -/
def quickEncode (π : FinPerm) : List QuickLetter :=
  match h : rightmostSfp? (finPermWord π) with
  | none => encodeSfpFree π
  | some idx =>
    let hsfp := (rightmostSfp?_eq_some_iff.mp h).1; let πL := permOfWordPrefix π idx hsfp
    have : πL.len < π.len := by simpa [πL, len_permOfWordPrefix, length_finPermWord] using idx.isLt
    quickEncode πL ++ [.a] ++ encodeSfpFree (permOfWordSuffix π idx hsfp)
termination_by π.len

/-- Decode a word `w` over `QuickLetter` into a permutation by splitting recursively at its
rightmost standalone `.a` (`bisc_subm.tex`, line 668). -/
def quickDecode (w : List QuickLetter) : FinPerm :=
  match h : rightmostStandaloneA? w with
  | none => decodeSfpFree w
  | some idx =>
    have : (w.take idx.val).length < w.length := by
      rw [List.length_take]; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) idx.isLt
    combineSfpPerm (quickDecode (w.take idx.val)) (decodeSfpFree (w.drop (idx.val + 1)))
termination_by w.length

private lemma quickEncode_of_none {π : FinPerm} (h : rightmostSfp? (finPermWord π) = none) :
    quickEncode π = encodeSfpFree π := by
  conv_lhs => rw [quickEncode]
  split <;> [rfl; (rename_i heq; exact absurd (h.symm.trans heq) (by simp))]

private lemma quickEncode_of_some {π : FinPerm} {idx : Fin (finPermWord π).length}
    (h : rightmostSfp? (finPermWord π) = some idx) :
    quickEncode π = quickEncode (permOfWordPrefix π idx (rightmostSfp?_eq_some_iff.mp h).1) ++
      [.a] ++ encodeSfpFree (permOfWordSuffix π idx (rightmostSfp?_eq_some_iff.mp h).1) := by
  conv_lhs => rw [quickEncode]
  split
  · rename_i heq; exact absurd (h.symm.trans heq) (by simp)
  · rename_i idx' heq; obtain rfl : idx' = idx := Option.some.inj (heq.symm.trans h); rfl

private lemma quickDecode_of_none {w : List QuickLetter} (h : rightmostStandaloneA? w = none) :
    quickDecode w = decodeSfpFree w := by conv_lhs => rw [quickDecode]; dsimp only; rw [h]

private lemma quickDecode_of_some {w : List QuickLetter} {idx : Fin w.length}
    (h : rightmostStandaloneA? w = some idx) :
    quickDecode w =
      combineSfpPerm (quickDecode (w.take idx.val)) (decodeSfpFree (w.drop (idx.val + 1))) := by
  conv_lhs => rw [quickDecode]; dsimp only; rw [h]

private lemma rightmostSfp?_congr {w₁ w₂ : List ℕ} (hw : w₁ = w₂) {i : ℕ}
    (hi₁ : i < w₁.length) (hi₂ : i < w₂.length) (h : rightmostSfp? w₁ = some ⟨i, hi₁⟩) :
    rightmostSfp? w₂ = some ⟨i, hi₂⟩ := by subst hw; exact h

private lemma quickEncode_spec (n : ℕ) :
    ∀ π : FinPerm, π.len = n → IsOneQuicksortable π → (quickEncode π).length = π.len ∧
      quickEncode π ∈ quicksortRegex.matches' ∧ quickDecode (quickEncode π) = π := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro π hlen hq; rcases h : rightmostSfp? (finPermWord π) with _ | idx
    · obtain ⟨hl, hm, hd⟩ := encodeSfpFree_spec hq ((isSfpFree_iff_rightmostSfp?_none π).mpr h)
      rw [quickEncode_of_none h, quickDecode_of_none
        (rightmostStandaloneA?_eq_none_iff.mpr (no_standaloneA_of_mem_blockStar hm))]
      exact ⟨hl, mem_matches'_quicksortRegex_of_blockStar hm, hd⟩
    · have hsfp := (rightmostSfp?_eq_some_iff.mp h).1
      let πL := permOfWordPrefix π idx hsfp; let πR := permOfWordSuffix π idx hsfp
      have hsR : IsSfpFree πR := isSfpFree_permOfWordSuffix h
      have hsplit : combineSfpPerm πL πR = π := combineSfpPerm_split π idx hsfp
      have hqLR := (isOneQuicksortable_combineSfpPerm πL πR hsR).mp (hsplit ▸ hq)
      have hidx_lt : idx.val < π.len := by simpa [length_finPermWord] using idx.isLt
      have hL_len : πL.len = idx.val := len_permOfWordPrefix π idx hsfp
      have hR_len : πR.len = π.len - (idx.val + 1) := len_permOfWordSuffix π idx hsfp
      obtain ⟨hL1, hL2, hL3⟩ := ih πL.len (by omega) πL rfl hqLR.1
      obtain ⟨hR1, hR2, hR3⟩ := encodeSfpFree_spec hqLR.2 hsR
      have hlen_enc : (quickEncode πL ++ [QuickLetter.a] ++ encodeSfpFree πR).length = π.len := by
        simp [hL1, hR1, hL_len, hR_len]; omega
      rw [quickEncode_of_some h]
      refine ⟨hlen_enc, mem_matches'_quicksortRegex_of_split hL2 hR2, ?_⟩
      rw [quickDecode_of_some (rightmostStandaloneA?_append_blockStar (quickEncode πL) hR2)]
      simp [List.append_assoc, hL3, hR3, hsplit]

private lemma quickDecode_spec (n : ℕ) :
    ∀ w : List QuickLetter, w.length = n → w ∈ quicksortRegex.matches' →
      (quickDecode w).len = w.length ∧
        IsOneQuicksortable (quickDecode w) ∧ quickEncode (quickDecode w) = w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hlen hw; rcases h : rightmostStandaloneA? w with _ | idx
    · obtain ⟨hl, hq, hs, he⟩ := decodeSfpFree_spec ((quicksortRegex_split_of_mem hw).1 h)
      rw [quickDecode_of_none h, quickEncode_of_none ((isSfpFree_iff_rightmostSfp?_none _).mp hs)]
      exact ⟨hl, hq, he⟩
    · obtain ⟨ha, htake, hdrop⟩ := (quicksortRegex_split_of_mem hw).2 idx h
      have htake_len : (w.take idx.val).length = idx.val := List.length_take_of_le idx.isLt.le
      obtain ⟨hL1, hL2, hL3⟩ := ih idx.val (hlen ▸ idx.isLt) (w.take idx.val) htake_len htake
      obtain ⟨hR1, hR2, hR3, hR4⟩ := decodeSfpFree_spec hdrop
      let πL := quickDecode (w.take idx.val); let πR := decodeSfpFree (w.drop (idx.val + 1))
      rw [quickDecode_of_some h]
      refine ⟨by rw [len_combineSfpPerm, hL1, hR1, htake_len, List.length_drop]; omega,
        (isOneQuicksortable_combineSfpPerm πL πR hR3).mpr ⟨hL2, hR2⟩, ?_⟩
      have hsfp_c := rightmostSfp?_congr (finPermWord_combineSfpPerm πL πR).symm
        (by rw [length_combineSfpWord]; omega)
        (by rw [length_finPermWord, len_combineSfpPerm]; omega)
        (rightmostSfp?_combineSfpWord πL πR hR3)
      rw [quickEncode_of_some hsfp_c, permOfWordPrefix_combineSfpPerm πL πR _ rfl _,
        permOfWordSuffix_combineSfpPerm πL πR _ rfl _, hL3, hR4, ← ha]; simp

/-- Explicit length-preserving bijection between `1`-quicksortable permutations of length `n`
and words of length `n` matching `(a + (ab^*)(cc^*))^*` (`bisc_subm.tex`, line 668). -/
def oneQuicksortableEquivRegex (n : ℕ) :
    {π : FinPerm // π.len = n ∧ IsOneQuicksortable π} ≃
      {w : List QuickLetter // w.length = n ∧ w ∈ quicksortRegex.matches'} where
  toFun π :=
    let h := quickEncode_spec π.1.len π.1 rfl π.2.2; ⟨quickEncode π.1, h.1.trans π.2.1, h.2.1⟩
  invFun w :=
    let h := quickDecode_spec w.1.length w.1 rfl w.2.2; ⟨quickDecode w.1, h.1.trans w.2.1, h.2.1⟩
  left_inv π := Subtype.ext (quickEncode_spec π.1.len π.1 rfl π.2.2).2.2
  right_inv w := Subtype.ext (quickDecode_spec w.1.length w.1 rfl w.2.2).2.2

/-- Exact enumeration of `1`-quicksortable permutations of length `n` by OEIS `A034943`
(`bisc_subm.tex`, lines 666–668). -/
theorem card_oneQuicksortable_eq_oeisA034943 (n : ℕ) :
    ((permsOfLen n).filter (fun π ↦ IsOneQuicksortable π)).card = oeisA034943 n := by
  rw [← card_regexWordsOfLen_eq_oeisA034943 n]; let e := oneQuicksortableEquivRegex n
  refine Finset.card_bij
    (fun π hπ ↦ (e ⟨π, mem_permsOfLen.mp (Finset.mem_filter.mp hπ).1,
      (Finset.mem_filter.mp hπ).2⟩).1)
    (fun π hπ ↦ mem_regexWordsOfLen.mpr (e ⟨π, mem_permsOfLen.mp (Finset.mem_filter.mp hπ).1,
      (Finset.mem_filter.mp hπ).2⟩).2)
    (fun _ _ _ _ hEq ↦ congrArg Subtype.val (e.injective (Subtype.ext hEq))) fun w hw ↦ ?_
  let y := e.symm ⟨w, mem_regexWordsOfLen.mp hw⟩
  exact ⟨y.1, Finset.mem_filter.mpr ⟨mem_permsOfLen.mpr y.2.1, y.2.2⟩,
    congrArg Subtype.val (e.right_inv ⟨w, mem_regexWordsOfLen.mp hw⟩)⟩

end Papers.arxiv_2411_17778
