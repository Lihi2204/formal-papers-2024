module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.Defs
public import PaperLib.NumberTheory.MultipleZeta.HoffmanAlgebra

/-!
# Word Algebra, $\mathbf{p}$/$\mathbf{q}$ Inversion, and Shuffle Algebra

This module formalizes the three-letter word algebra $\mathfrak{A}_2^1 = \mathbb{Q}\langle
\mathtt{y}_0, \mathtt{y}_1, \mathtt{y}_{-1}\rangle$, mutual inversion between the iterated-integral
encoding $\mathbf{p}$ (`wordToIntegral`) and series encoding $\mathbf{q}$ (`wordToSeries`),
commutativity and associativity of the shuffle product `algShuffle3`, and the fundamental
word-shuffle shift identity from Section 3 of Jianqiang Zhao, *Finite and Symmetric Euler Sums and
Finite and Symmetric (Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024,
13(4), 210).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta
/-! ### Section 1: Word Algebra, $\mathbf{p}$/$\mathbf{q}$ Inversion, and Shuffle Algebra -/

section WordShuffleAlgebra

private def signedBlockLetters : SignedIndex → List Letter3
  | .pos a => List.replicate (a.1 - 1) .zero ++ [.pos]
  | .neg a => List.replicate (a.1 - 1) .zero ++ [.neg]

private lemma blockWordOfSigned_toList (x : SignedIndex) :
    (blockWordOfSigned x).toList = signedBlockLetters x := by cases x <;> rfl

@[simp] lemma wordOfSignedList_nil : wordOfSignedList [] = 1 := rfl

lemma wordOfSignedList_cons (x : SignedIndex) (s : List SignedIndex) :
    wordOfSignedList (x :: s) = blockWordOfSigned x * wordOfSignedList s := by
  apply FreeMonoid.toListEquiv.injective
  change (wordOfSignedList (x :: s)).toList = (blockWordOfSigned x * wordOfSignedList s).toList
  rw [FreeMonoid.toList_mul, blockWordOfSigned_toList]
  cases x <;> simp [wordOfSignedList_def, signedBlockLetters]

lemma wordOfSignedList_append (s₁ s₂ : List SignedIndex) :
    wordOfSignedList (s₁ ++ s₂) = wordOfSignedList s₁ * wordOfSignedList s₂ := by
  induction s₁ with
  | nil => simp
  | cons x rest ih => simp [wordOfSignedList_cons, ih, mul_assoc]

/-- Every word `wordOfSignedList s` belongs to $\mathfrak{T}_2^1$ (`IsAdmissibleTailWord`). -/
theorem isAdmissibleTailWord_wordOfSignedList (s : List SignedIndex) :
    IsAdmissibleTailWord (wordOfSignedList s) := by
  induction s using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton s x _ =>
    right
    have hne : signedBlockLetters x ≠ [] := by cases x <;> simp [signedBlockLetters]
    have hlast : (signedBlockLetters x).getLast? ≠ some .zero := by
      cases x <;> simp [signedBlockLetters]
    have hx : wordOfSignedList [x] = blockWordOfSigned x := by
      rw [wordOfSignedList_cons, wordOfSignedList_nil, mul_one]
    rw [wordOfSignedList_append, hx, FreeMonoid.toList_mul, blockWordOfSigned_toList]
    exact ⟨by rwa [List.getLast?_append_of_ne_nil _ hne],
      List.append_ne_nil_of_right_ne_nil _ hne⟩

private lemma toList_wordOfSignedList_signedListOfLetterList (l : List Letter3) (k : ℕ)
    (hne : l ≠ []) (hlast : l.getLast? ≠ some .zero) :
    (wordOfSignedList (signedListOfLetterList l k)).toList = List.replicate k .zero ++ l := by
  induction l generalizing k with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    cases c with
    | zero =>
      have hrest_ne : rest ≠ [] := by rintro rfl; exact hlast rfl
      have hrest_last : rest.getLast? ≠ some .zero := by
        rwa [List.getLast?_cons_of_ne_nil hrest_ne] at hlast
      rw [signedListOfLetterList_def]
      rw [ih (k + 1) hrest_ne hrest_last, List.replicate_succ', List.append_assoc,
        List.singleton_append]
    | pos | neg =>
      cases rest with
      | nil =>
        rw [signedListOfLetterList_def]
        dsimp only
        rw [signedListOfLetterList_def]
        simp [wordOfSignedList_def]
      | cons d ds =>
        have hrest_last : (d :: ds).getLast? ≠ some .zero := by simpa using hlast
        rw [signedListOfLetterList_def]
        simp only [wordOfSignedList_cons, FreeMonoid.toList_mul,
          blockWordOfSigned_toList, signedBlockLetters, Nat.add_sub_cancel]
        rw [ih 0 (List.cons_ne_nil d ds) hrest_last]
        simp [List.append_assoc]

/-- `wordOfSignedList` is a left inverse to `signedListOfWord` on `IsAdmissibleTailWord`. -/
@[simp, grind =]
theorem wordOfSignedList_signedListOfWord {w : Word3} (hw : IsAdmissibleTailWord w) :
    wordOfSignedList (signedListOfWord w) = w := by
  rcases hw with rfl | ⟨hlast, hne⟩
  · rfl
  · exact FreeMonoid.toListEquiv.injective
      (toList_wordOfSignedList_signedListOfLetterList w.toList 0 hne hlast)

@[simp] lemma signedListOfWord_one : signedListOfWord 1 = [] := rfl
@[simp] lemma signedListOfWord_pos_mul (w : Word3) :
    signedListOfWord (FreeMonoid.of .pos * w) = .pos 1 :: signedListOfWord w := rfl
@[simp] lemma signedListOfWord_neg_mul (w : Word3) :
    signedListOfWord (FreeMonoid.of .neg * w) = .neg 1 :: signedListOfWord w := rfl

lemma toList_of_zero_pow (k : ℕ) :
    (FreeMonoid.of Letter3.zero ^ k).toList = List.replicate k .zero := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl

lemma blockWordOfSigned_pos (a : ℕ+) :
    blockWordOfSigned (.pos a) = FreeMonoid.of .zero ^ (a.1 - 1) * FreeMonoid.of .pos := by
  apply FreeMonoid.toListEquiv.injective
  change (blockWordOfSigned (.pos a)).toList =
    (FreeMonoid.of Letter3.zero ^ (a.1 - 1) * FreeMonoid.of Letter3.pos).toList
  rw [blockWordOfSigned_toList, FreeMonoid.toList_mul, toList_of_zero_pow]; rfl

lemma blockWordOfSigned_neg (a : ℕ+) :
    blockWordOfSigned (.neg a) = FreeMonoid.of .zero ^ (a.1 - 1) * FreeMonoid.of .neg := by
  apply FreeMonoid.toListEquiv.injective
  change (blockWordOfSigned (.neg a)).toList =
    (FreeMonoid.of Letter3.zero ^ (a.1 - 1) * FreeMonoid.of Letter3.neg).toList
  rw [blockWordOfSigned_toList, FreeMonoid.toList_mul, toList_of_zero_pow]; rfl

lemma wordDepth_one : wordDepth 1 = 0 := rfl
lemma wordDepth_of (a : Letter3) :
    wordDepth (FreeMonoid.of a) = if a = .zero then 0 else 1 := by
  cases a <;> simp [wordDepth_def]
lemma wordDepth_of_mul (a : Letter3) (u : Word3) :
    wordDepth (FreeMonoid.of a * u) = (if a = .zero then 0 else 1) + wordDepth u := by
  cases a <;> simp [wordDepth_def, Nat.add_comm]
lemma wordDepth_mul (u v : Word3) : wordDepth (u * v) = wordDepth u + wordDepth v := by
  simp [wordDepth_def, FreeMonoid.toList_mul, List.countP_append]
lemma wordDepth_zero_pow (k : ℕ) : wordDepth (FreeMonoid.of Letter3.zero ^ k) = 0 := by
  simp [wordDepth_def, toList_of_zero_pow, List.countP_replicate]

lemma wordDepth_wordOfSignedList (s : List SignedIndex) :
    wordDepth (wordOfSignedList s) = s.length := by
  induction s with
  | nil => rfl
  | cons x rest ih =>
    rw [wordOfSignedList_cons, wordDepth_mul, ih]
    cases x <;>
      simp [blockWordOfSigned_pos, blockWordOfSigned_neg, wordDepth_mul,
        wordDepth_zero_pow, wordDepth_of, Nat.add_comm]

lemma wordWeight_wordOfSignedList (s : List SignedIndex) :
    wordWeight (wordOfSignedList s) = SignedIndex.weight s := by
  induction s with
  | nil => rfl
  | cons x rest ih =>
    rw [wordOfSignedList_cons, wordWeight_def, FreeMonoid.toList_mul, List.length_append,
      blockWordOfSigned_toList]
    have hlen : (signedBlockLetters x).length = x.abs := by
      cases x with
      | pos a | neg a =>
        simp only [signedBlockLetters, List.length_append, List.length_replicate,
          List.length_singleton, SignedIndex.pos_abs, SignedIndex.neg_abs]
        exact Nat.sub_add_cancel a.pos
    change (signedBlockLetters x).length + wordWeight (wordOfSignedList rest) =
      x.abs + SignedIndex.weight rest
    rw [hlen, ih]

lemma isAdmissibleTailWord_of_pos_mul {w : Word3} (hw : IsAdmissibleTailWord w) :
    IsAdmissibleTailWord (FreeMonoid.of .pos * w) := by
  right; rw [FreeMonoid.toList_of_mul]; refine ⟨?_, List.cons_ne_nil _ _⟩
  cases h : w.toList with
  | nil => simp
  | cons c cs =>
    rw [List.getLast?_cons_cons, show (c :: cs).getLast? = w.toList.getLast? by rw [h]]
    rw [IsAdmissibleTailWord_def] at hw
    rcases hw with hw1 | ⟨hul, _⟩
    · simp [hw1] at h
    · exact hul

private def signedIdxSign : SignedIndex → ℤ | .pos _ => 1 | .neg _ => -1
private def signedIdxAbs : SignedIndex → ℕ+ | .pos a => a | .neg a => a
private def mkSignedIdx (σ : ℤ) (a : ℕ+) : SignedIndex := if σ = -1 then .neg a else .pos a

private lemma signedIdxSign_sq (x : SignedIndex) : signedIdxSign x * signedIdxSign x = 1 := by
  cases x <;> rfl
private lemma signedIdxSign_mkSignedIdx {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (a : ℕ+) :
    signedIdxSign (mkSignedIdx σ a) = σ := by rcases hσ with rfl | rfl <;> rfl
private lemma signedIdxAbs_mkSignedIdx (σ : ℤ) (a : ℕ+) :
    signedIdxAbs (mkSignedIdx σ a) = a := by unfold mkSignedIdx; split_ifs <;> rfl
private lemma mkSignedIdx_signedIdxSign_abs (x : SignedIndex) :
    mkSignedIdx (signedIdxSign x) (signedIdxAbs x) = x := by cases x <;> rfl

private def signedPrefixProd (s : List SignedIndex) (m : ℕ) : ℤ :=
  (List.range m).foldl
    (fun acc i ↦ if hi : i < s.length then acc * signedIdxSign s[i] else acc) 1

private lemma signedPrefixProd_succ (s : List SignedIndex) {m : ℕ} (hm : m < s.length) :
    signedPrefixProd s (m + 1) = signedPrefixProd s m * signedIdxSign s[m] := by
  simp [signedPrefixProd, List.range_succ, hm]

private lemma signedPrefixProd_sq (s : List SignedIndex) (m : ℕ) :
    signedPrefixProd s m * signedPrefixProd s m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < s.length
    · rw [signedPrefixProd_succ s hm]
      calc (signedPrefixProd s m * signedIdxSign s[m]) *
            (signedPrefixProd s m * signedIdxSign s[m])
          = (signedPrefixProd s m * signedPrefixProd s m) *
              (signedIdxSign s[m] * signedIdxSign s[m]) := by ring
        _ = 1 := by rw [ih, signedIdxSign_sq, mul_one]
    · have heq : signedPrefixProd s (m + 1) = signedPrefixProd s m := by
        simp [signedPrefixProd, List.range_succ, hm]
      rw [heq, ih]

private lemma signedPrefixProd_one_or_neg_one (s : List SignedIndex) (m : ℕ) :
    signedPrefixProd s m = 1 ∨ signedPrefixProd s m = -1 := by
  have h := signedPrefixProd_sq s m
  rcases mul_eq_zero.mp
    (show (signedPrefixProd s m - 1) * (signedPrefixProd s m + 1) = 0 by linarith) with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

private def integralSignedList (s : List SignedIndex) : List SignedIndex :=
  List.ofFn fun j : Fin s.length ↦
    mkSignedIdx (signedPrefixProd s (j.1 + 1)) (signedIdxAbs s[j])

private lemma integralSignedList_length (s : List SignedIndex) :
    (integralSignedList s).length = s.length := List.length_ofFn

private lemma integralSignedList_getElem (s : List SignedIndex) (i : ℕ) (hi : i < s.length) :
    (integralSignedList s)[i]'(by rw [integralSignedList_length]; exact hi) =
      mkSignedIdx (signedPrefixProd s (i + 1)) (signedIdxAbs s[i]) := by
  simp [integralSignedList]

private def seriesSignedList (s : List SignedIndex) : List SignedIndex :=
  List.ofFn fun j : Fin s.length ↦
    let sgnJ := signedIdxSign s[j]
    mkSignedIdx (if hj : 0 < j.1 then sgnJ * signedIdxSign s[j.1 - 1] else sgnJ)
      (signedIdxAbs s[j])

private lemma seriesSignedList_length (s : List SignedIndex) :
    (seriesSignedList s).length = s.length := List.length_ofFn

private lemma seriesSignedList_getElem (s : List SignedIndex) (i : ℕ) (hi : i < s.length) :
    (seriesSignedList s)[i]'(by rw [seriesSignedList_length]; exact hi) =
      mkSignedIdx
        (if hi0 : 0 < i then
          signedIdxSign s[i] * signedIdxSign (s[i - 1]'(by omega))
        else signedIdxSign s[i])
        (signedIdxAbs s[i]) := by
  simp [seriesSignedList]

private lemma wordToIntegral_eq (w : Word3) :
    wordToIntegral w = wordOfSignedList (integralSignedList (signedListOfWord w)) := rfl
private lemma wordToSeries_eq (w : Word3) :
    wordToSeries w = wordOfSignedList (seriesSignedList (signedListOfWord w)) := rfl

theorem isAdmissibleTailWord_wordToSeries (w : Word3) :
    IsAdmissibleTailWord (wordToSeries w) := isAdmissibleTailWord_wordOfSignedList _

/-- $\mathbf{q}(\mathbf{p}(\mathbf{w})) = \mathbf{w}$ on $\mathfrak{T}_2^1$
(`main.tex` lines 422--427). -/
@[simp, grind =]
theorem wordToSeries_wordToIntegral {w : Word3} (hw : IsAdmissibleTailWord w) :
    wordToSeries (wordToIntegral w) = w := by
  rw [wordToSeries_eq, wordToIntegral_eq, signedListOfWord_wordOfSignedList]
  conv_rhs => rw [← wordOfSignedList_signedListOfWord hw]
  congr 1; set s := signedListOfWord w
  apply List.ext_getElem
  · rw [seriesSignedList_length, integralSignedList_length]
  · intro i _ h2
    rw [seriesSignedList_getElem _ i (by rw [integralSignedList_length]; exact h2)]
    rw [integralSignedList_getElem s i h2, signedIdxAbs_mkSignedIdx]
    by_cases hi0 : 0 < i
    · rw [dite_eq_left hi0, integralSignedList_getElem s (i - 1) (by omega),
        signedIdxSign_mkSignedIdx (signedPrefixProd_one_or_neg_one s (i + 1)),
        signedIdxSign_mkSignedIdx (signedPrefixProd_one_or_neg_one s (i - 1 + 1)),
        Nat.sub_add_cancel hi0, signedPrefixProd_succ s h2]
      have hmul : (signedPrefixProd s i * signedIdxSign s[i]) * signedPrefixProd s i =
          signedIdxSign s[i] := by
        calc (signedPrefixProd s i * signedIdxSign s[i]) * signedPrefixProd s i
            = (signedPrefixProd s i * signedPrefixProd s i) * signedIdxSign s[i] := by ring
          _ = signedIdxSign s[i] := by rw [signedPrefixProd_sq, one_mul]
      rw [hmul, mkSignedIdx_signedIdxSign_abs]
    · rw [dite_eq_right hi0]; have hi_eq : i = 0 := Nat.eq_zero_of_not_pos hi0; subst hi_eq
      have h0 : signedPrefixProd s 0 = 1 := rfl
      rw [signedIdxSign_mkSignedIdx (signedPrefixProd_one_or_neg_one s 1),
        signedPrefixProd_succ s h2, h0, one_mul, mkSignedIdx_signedIdxSign_abs]

/-- $\mathbf{p}(\mathbf{q}(\mathbf{w})) = \mathbf{w}$ on $\mathfrak{T}_2^1$
(`main.tex` lines 422--427). -/
@[simp, grind =]
theorem wordToIntegral_wordToSeries {w : Word3} (hw : IsAdmissibleTailWord w) :
    wordToIntegral (wordToSeries w) = w := by
  rw [wordToIntegral_eq, wordToSeries_eq, signedListOfWord_wordOfSignedList]
  conv_rhs => rw [← wordOfSignedList_signedListOfWord hw]
  congr 1; set s := signedListOfWord w; set t := seriesSignedList s
  have hlen_t : t.length = s.length := seriesSignedList_length s
  have hprod : ∀ m : ℕ, (hm : m ≤ s.length) →
      signedPrefixProd t m =
        if hm0 : m = 0 then 1 else signedIdxSign (s[m - 1]'(by omega)) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; have hmt : m < t.length := by rw [hlen_t]; omega
      rw [signedPrefixProd_succ t hmt, ih (by omega)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      have htm : signedIdxSign t[m] =
          if hm0 : 0 < m then signedIdxSign s[m] * signedIdxSign s[m - 1]
          else signedIdxSign s[m] := by
        rw [seriesSignedList_getElem s m (by omega)]
        split_ifs with hm0
        · apply signedIdxSign_mkSignedIdx
          cases s[m] <;> cases s[m - 1] <;> simp [signedIdxSign]
        · apply signedIdxSign_mkSignedIdx; cases s[m] <;> simp [signedIdxSign]
      rw [htm]; by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [dite_eq_right hm0, dite_eq_left (Nat.pos_of_ne_zero hm0)]
        calc signedIdxSign s[m - 1] * (signedIdxSign s[m] * signedIdxSign s[m - 1])
            = (signedIdxSign s[m - 1] * signedIdxSign s[m - 1]) * signedIdxSign s[m] := by ring
          _ = signedIdxSign s[m] := by rw [signedIdxSign_sq, one_mul]
  apply List.ext_getElem
  · rw [integralSignedList_length, hlen_t]
  · intro i _ h2
    rw [integralSignedList_getElem t i (by rw [hlen_t]; exact h2), hprod (i + 1) (by omega)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
    rw [seriesSignedList_getElem s i h2, signedIdxAbs_mkSignedIdx, mkSignedIdx_signedIdxSign_abs]

/-- Identity $\mathbf{q}(\mathtt{y}_1 \mathbf{w}) = \mathtt{y}_1 \mathbf{q}(\mathbf{w})$
(`main.tex` line 508). -/
@[simp, grind =]
theorem wordToSeries_pos_mul (w : Word3) :
    wordToSeries (FreeMonoid.of .pos * w) = FreeMonoid.of .pos * wordToSeries w := by
  rw [wordToSeries_eq, wordToSeries_eq, signedListOfWord_pos_mul]
  set s := signedListOfWord w
  have hcons : seriesSignedList (.pos 1 :: s) = .pos 1 :: seriesSignedList s := by
    apply List.ext_getElem
    · simp [seriesSignedList_length]
    · intro i h₁ h₂
      rw [seriesSignedList_length, List.length_cons] at h₁
      rw [List.length_cons, seriesSignedList_length] at h₂
      cases i with
      | zero =>
        rw [seriesSignedList_getElem (.pos 1 :: s) 0 (by simp)]
        simp [signedIdxSign, mkSignedIdx, signedIdxAbs]
      | succ i =>
        rw [seriesSignedList_getElem (.pos 1 :: s) (i + 1) (by simp; omega)]
        simp only [List.getElem_cons_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        rw [seriesSignedList_getElem s i (by omega)]
        by_cases hi0 : 0 < i
        · rw [dite_eq_left hi0]
          have hidx : (.pos 1 :: s)[i]'(by simp; omega) = s[i - 1]'(by omega) := by
            cases i with | zero => omega | succ _ => rfl
          rw [hidx]
        · have hi_eq : i = 0 := Nat.eq_zero_of_not_pos hi0; subst hi_eq; simp [signedIdxSign]
  rw [hcons, wordOfSignedList_cons]; rfl

@[simp] lemma listShuffle3_nil_left (v : List Letter3) : listShuffle3 [] v = [v] := by
  rw [listShuffle3_def]
@[simp] lemma listShuffle3_nil_right (u : List Letter3) : listShuffle3 u [] = [u] := by
  rw [listShuffle3_def]; cases u <;> rfl
@[simp] lemma listShuffle3_cons_cons (a b : Letter3) (u v : List Letter3) :
    listShuffle3 (a :: u) (b :: v) =
      (listShuffle3 u (b :: v)).map (a :: ·) ++ (listShuffle3 (a :: u) v).map (b :: ·) := by
  rw [listShuffle3_def]

@[simp] lemma wordShuffle3_one_left (v : Word3) : wordShuffle3 1 v = [v] := by
  simp [wordShuffle3_def]
@[simp] lemma wordShuffle3_one_right (u : Word3) : wordShuffle3 u 1 = [u] := by
  simp [wordShuffle3_def]

lemma wordShuffle3_of_mul (a b : Letter3) (u v : Word3) :
    wordShuffle3 (FreeMonoid.of a * u) (FreeMonoid.of b * v) =
      (wordShuffle3 u (FreeMonoid.of b * v)).map (FreeMonoid.of a * ·) ++
        (wordShuffle3 (FreeMonoid.of a * u) v).map (FreeMonoid.of b * ·) := by
  simp [wordShuffle3_def, List.map_map, Function.comp_def, FreeMonoid.ofList_cons]

private lemma listShuffle3_perm (u v : List Letter3) :
    List.Perm (listShuffle3 u v) (listShuffle3 v u) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ihu =>
    induction v with
    | nil => simp
    | cons b v ihv =>
      rw [listShuffle3_cons_cons, listShuffle3_cons_cons]
      exact (List.perm_append_comm).trans
        ((ihv.map (b :: ·)).append ((ihu (b :: v)).map (a :: ·)))

private lemma listShuffle3_ne_nil_of_cons_left (c : Letter3) (us vs : List Letter3)
    {z : List Letter3} (hz : z ∈ listShuffle3 (c :: us) vs) : z ≠ [] := by
  cases vs with
  | nil => rw [listShuffle3_nil_right, List.mem_singleton] at hz; exact hz ▸ List.cons_ne_nil _ _
  | cons d vs' =>
    simp only [listShuffle3_cons_cons, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact List.cons_ne_nil _ _

private lemma mem_listShuffle3_getLast {u v w : List Letter3} (hw : w ∈ listShuffle3 u v)
    {a : Letter3} (ha : w.getLast? = some a) : u.getLast? = some a ∨ v.getLast? = some a := by
  induction u generalizing v w with
  | nil => simp only [listShuffle3_nil_left, List.mem_singleton] at hw; exact Or.inr (hw ▸ ha)
  | cons c us ihu =>
    induction v generalizing w with
    | nil => simp only [listShuffle3_nil_right, List.mem_singleton] at hw; exact Or.inl (hw ▸ ha)
    | cons d vs ihv =>
      simp only [listShuffle3_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · have hzne : z ≠ [] := listShuffle3_ne_nil_of_cons_left d vs us
          ((listShuffle3_perm us (d :: vs)).subset hz)
        cases hz_eq : z with
        | nil => exact absurd hz_eq hzne
        | cons _ _ =>
          rcases ihu hz (by rw [hz_eq] at ha ⊢; simpa using ha) with hu_l | hv_l
          · refine Or.inl ?_; cases us with | nil => simp at hu_l | cons _ _ => simpa using hu_l
          · exact Or.inr hv_l
      · have hzne : z ≠ [] := listShuffle3_ne_nil_of_cons_left c us vs hz
        cases hz_eq : z with
        | nil => exact absurd hz_eq hzne
        | cons _ _ =>
          rcases ihv hz (by rw [hz_eq] at ha ⊢; simpa using ha) with hu_l | hv_l
          · exact Or.inl hu_l
          · refine Or.inr ?_; cases vs with | nil => simp at hv_l | cons _ _ => simpa using hv_l

lemma isAdmissibleTailWord_of_mem_wordShuffle3 {u v w : Word3}
    (hu : IsAdmissibleTailWord u) (hv : IsAdmissibleTailWord v) (hw : w ∈ wordShuffle3 u v) :
    IsAdmissibleTailWord w := by
  rcases List.mem_map.mp hw with ⟨l, hl, rfl⟩
  cases h : l with
  | nil => exact Or.inl rfl
  | cons a rest =>
    subst h; right; refine ⟨?_, List.cons_ne_nil a rest⟩; intro hzero
    rcases mem_listShuffle3_getLast hl hzero with hu_l | hv_l
    · rw [IsAdmissibleTailWord_def] at hu
      rcases hu with hu1 | ⟨hul, _⟩
      · simp [hu1] at hu_l
      · exact hul hu_l
    · rw [IsAdmissibleTailWord_def] at hv
      rcases hv with hv1 | ⟨hvl, _⟩
      · simp [hv1] at hv_l
      · exact hvl hv_l

private lemma listShuffle3_countP (p : Letter3 → Bool) (u v : List Letter3) {w : List Letter3}
    (hw : w ∈ listShuffle3 u v) : w.countP p = u.countP p + v.countP p := by
  induction u generalizing v w with
  | nil => simp only [listShuffle3_nil_left, List.mem_singleton] at hw; subst hw; simp
  | cons a us ihu =>
    induction v generalizing w with
    | nil => simp only [listShuffle3_nil_right, List.mem_singleton] at hw; subst hw; simp
    | cons b vs ihv =>
      simp only [listShuffle3_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · simp only [List.countP_cons, ihu (b :: vs) hz]; omega
      · simp only [List.countP_cons, ihv hz]; omega

lemma wordDepth_of_mem_wordShuffle3 {u v w : Word3} (hw : w ∈ wordShuffle3 u v) :
    wordDepth w = wordDepth u + wordDepth v := by
  rcases List.mem_map.mp hw with ⟨l, hl, rfl⟩
  simpa [wordDepth_def] using listShuffle3_countP (fun c ↦ decide (c ≠ .zero)) u.toList v.toList hl

private lemma list_mul_sum_alg {R : Type*} [Semiring R] (r : R) (L : List R) :
    r * L.sum = (L.map (r * ·)).sum := by
  induction L with | nil => simp | cons a as ih => simp [mul_add, ih]

private noncomputable abbrev wordAlgFinsupp (f : WordAlg3) : Word3 →₀ ℚ :=
  MonoidAlgebra.coeffAddEquiv f
private lemma wordAlgFinsupp_single (w : Word3) (c : ℚ) :
    wordAlgFinsupp (MonoidAlgebra.single w c) = Finsupp.single w c := rfl

@[simp] lemma algShuffle3_single (u v : Word3) (c d : ℚ) :
    algShuffle3 (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      ((wordShuffle3 u v).map fun w ↦ MonoidAlgebra.single w (c * d)).sum := by
  rw [algShuffle3_def]
  change (wordAlgFinsupp (MonoidAlgebra.single u c)).sum (fun u' cu ↦
    (wordAlgFinsupp (MonoidAlgebra.single v d)).sum (fun v' cv ↦
      ((wordShuffle3 u' v').map fun w ↦ MonoidAlgebra.single w (cu * cv)).sum)) = _
  rw [wordAlgFinsupp_single, wordAlgFinsupp_single,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

@[simp] lemma algShuffle3_zero_left (g : WordAlg3) : algShuffle3 0 g = 0 := by
  rw [algShuffle3_def]; simp
@[simp] lemma algShuffle3_zero_right (f : WordAlg3) : algShuffle3 f 0 = 0 := by
  rw [algShuffle3_def]; simp

lemma algShuffle3_add_left (f₁ f₂ g : WordAlg3) :
    algShuffle3 (f₁ + f₂) g = algShuffle3 f₁ g + algShuffle3 f₂ g := by
  rw [algShuffle3_def, algShuffle3_def, algShuffle3_def, map_add,
    Finsupp.sum_add_index' (by intro _; simp) (fun u b₁ b₂ ↦ ?_)]
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [add_mul, MonoidAlgebra.single_add]
  induction (wordShuffle3 u v) with | nil => simp | cons x xs ih => simp [add_assoc, add_left_comm]

lemma algShuffle3_add_right (f g₁ g₂ : WordAlg3) :
    algShuffle3 f (g₁ + g₂) = algShuffle3 f g₁ + algShuffle3 f g₂ := by
  rw [algShuffle3_def, algShuffle3_def, algShuffle3_def, ← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only
  rw [map_add, Finsupp.sum_add_index' (by intro _; simp) (fun v b₁ b₂ ↦ ?_)]
  simp only [mul_add, MonoidAlgebra.single_add]
  induction (wordShuffle3 u v) with | nil => simp | cons x xs ih => simp [add_assoc, add_left_comm]

lemma algShuffle3_smul_left (c : ℚ) (f g : WordAlg3) :
    algShuffle3 (c • f) g = c • algShuffle3 f g := by
  rw [algShuffle3_def, algShuffle3_def]
  change (c • wordAlgFinsupp f).sum _ = c • (wordAlgFinsupp f).sum _
  rw [Finsupp.sum_smul_index' (by intro _; simp), Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only
  rw [Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only
  have hmap : ((wordShuffle3 u v).map fun w ↦
      MonoidAlgebra.single w (c • wordAlgFinsupp f u * wordAlgFinsupp g v)) =
      ((wordShuffle3 u v).map fun w ↦
        c • MonoidAlgebra.single w (wordAlgFinsupp f u * wordAlgFinsupp g v)) :=
    List.map_congr_left fun w _ ↦ by
      rw [smul_eq_mul, MonoidAlgebra.smul_single, smul_eq_mul, mul_assoc]
  rw [hmap]
  induction (wordShuffle3 u v) with
  | nil => simp only [List.map_nil, List.sum_nil, smul_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]

lemma algShuffle3_smul_right (c : ℚ) (f g : WordAlg3) :
    algShuffle3 f (c • g) = c • algShuffle3 f g := by
  rw [algShuffle3_def, algShuffle3_def]
  change (wordAlgFinsupp f).sum (fun u cu ↦ (c • wordAlgFinsupp g).sum _) =
    c • (wordAlgFinsupp f).sum _
  rw [Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only
  rw [Finsupp.sum_smul_index' (by intro _; simp), Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only
  have hmap : ((wordShuffle3 u v).map fun w ↦
      MonoidAlgebra.single w (wordAlgFinsupp f u * (c • wordAlgFinsupp g v))) =
      ((wordShuffle3 u v).map fun w ↦
        c • MonoidAlgebra.single w (wordAlgFinsupp f u * wordAlgFinsupp g v)) :=
    List.map_congr_left fun w _ ↦ by
      rw [smul_eq_mul, MonoidAlgebra.smul_single, smul_eq_mul, ← mul_assoc,
        mul_comm (wordAlgFinsupp f u) c, mul_assoc]
  rw [hmap]
  induction (wordShuffle3 u v) with
  | nil => simp only [List.map_nil, List.sum_nil, smul_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]

private lemma algShuffle3_sum_left {ι : Type*} (s : Finset ι) (f : ι → WordAlg3) (g : WordAlg3) :
    algShuffle3 (∑ i ∈ s, f i) g = ∑ i ∈ s, algShuffle3 (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, algShuffle3_add_left, ih]

private lemma algShuffle3_sum_right {ι : Type*} (f : WordAlg3) (s : Finset ι) (g : ι → WordAlg3) :
    algShuffle3 f (∑ i ∈ s, g i) = ∑ i ∈ s, algShuffle3 f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, algShuffle3_add_right, ih]

@[simp] theorem algShuffle3_one_left (f : WordAlg3) : algShuffle3 1 f = f := by
  change algShuffle3 (MonoidAlgebra.single 1 1) f = f
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  simp only [Finsupp.sum, algShuffle3_sum_right, algShuffle3_single,
    one_mul, wordShuffle3_one_left, List.map_singleton, List.sum_singleton]
  exact MonoidAlgebra.sum_coeff_single f

@[simp] theorem algShuffle3_one_right (f : WordAlg3) : algShuffle3 f 1 = f := by
  change algShuffle3 f (MonoidAlgebra.single 1 1) = f
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  simp only [Finsupp.sum, algShuffle3_sum_left, algShuffle3_single,
    mul_one, wordShuffle3_one_right, List.map_singleton, List.sum_singleton]
  exact MonoidAlgebra.sum_coeff_single f

/-- Commutativity of `algShuffle3`. -/
theorem algShuffle3_comm (f g : WordAlg3) : algShuffle3 f g = algShuffle3 g f := by
  rw [algShuffle3_def, algShuffle3_def, Finsupp.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only
  have hperm := ((listShuffle3_perm u.toList v.toList).map FreeMonoid.ofList).map
    (fun w ↦ MonoidAlgebra.single w (wordAlgFinsupp f u * wordAlgFinsupp g v))
  rw [wordShuffle3_def, hperm.sum_eq]
  congr 1
  exact List.map_congr_left fun w _ ↦ by rw [mul_comm]

lemma algShuffle3_of_mul_single (a b : Letter3) (u v : Word3) :
    algShuffle3 (MonoidAlgebra.single (FreeMonoid.of a * u) 1)
        (MonoidAlgebra.single (FreeMonoid.of b * v) 1) =
      MonoidAlgebra.single (FreeMonoid.of a) 1 *
          algShuffle3 (MonoidAlgebra.single u 1)
            (MonoidAlgebra.single (FreeMonoid.of b * v) 1) +
        MonoidAlgebra.single (FreeMonoid.of b) 1 *
          algShuffle3 (MonoidAlgebra.single (FreeMonoid.of a * u) 1)
            (MonoidAlgebra.single v 1) := by
  simp only [algShuffle3_single, mul_one, wordShuffle3_of_mul, List.map_append, List.sum_append]
  congr 1 <;>
    (rw [list_mul_sum_alg, List.map_map, List.map_map]; congr 1
     exact List.map_congr_left fun w _ ↦ by simp [MonoidAlgebra.single_mul_single])

private lemma sum_single_one_wordShuffle3 (u v : Word3) :
    ((wordShuffle3 u v).map fun x ↦ MonoidAlgebra.single x (1 : ℚ)).sum =
      algShuffle3 (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) := by
  rw [algShuffle3_single, mul_one]

private lemma algShuffle3_assoc_step (a b : Letter3) (u : Word3) (L : List Word3) :
    algShuffle3 (MonoidAlgebra.single (FreeMonoid.of a) 1 *
        ((L.map fun x ↦ MonoidAlgebra.single x (1 : ℚ)).sum))
      (MonoidAlgebra.single (FreeMonoid.of b * u) 1) =
    MonoidAlgebra.single (FreeMonoid.of a) 1 *
        algShuffle3 ((L.map fun x ↦ MonoidAlgebra.single x (1 : ℚ)).sum)
          (MonoidAlgebra.single (FreeMonoid.of b * u) 1) +
      MonoidAlgebra.single (FreeMonoid.of b) 1 *
        algShuffle3 (MonoidAlgebra.single (FreeMonoid.of a) 1 *
            ((L.map fun x ↦ MonoidAlgebra.single x (1 : ℚ)).sum))
          (MonoidAlgebra.single u 1) := by
  rw [list_mul_sum_alg, List.map_map]
  simp only [Function.comp_def, MonoidAlgebra.single_mul_single, one_mul]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, algShuffle3_add_left, ih,
      algShuffle3_of_mul_single a b x u, mul_add]; abel

private lemma algShuffle3_assoc_single (u v w : Word3) :
    algShuffle3 (algShuffle3 (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1))
        (MonoidAlgebra.single w 1) =
      algShuffle3 (MonoidAlgebra.single u 1)
        (algShuffle3 (MonoidAlgebra.single v 1) (MonoidAlgebra.single w 1)) := by
  induction u using FreeMonoid.inductionOn' generalizing v w with
  | one => change algShuffle3 (algShuffle3 1 _) _ = algShuffle3 1 _; simp
  | of_mul a u ihu =>
    induction v using FreeMonoid.inductionOn' generalizing w with
    | one => change algShuffle3 (algShuffle3 _ 1) _ = algShuffle3 _ (algShuffle3 1 _); simp
    | of_mul b v ihv =>
      induction w using FreeMonoid.inductionOn' with
      | one => change algShuffle3 _ 1 = algShuffle3 _ (algShuffle3 _ 1); simp
      | of_mul c w ihw =>
        have hau := congrArg (MonoidAlgebra.single (FreeMonoid.of a) 1 * ·)
          (ihu (FreeMonoid.of b * v) (FreeMonoid.of c * w))
        conv_rhs at hau => rw [algShuffle3_of_mul_single b c v w, algShuffle3_add_right, mul_add]
        have hcw := congrArg (MonoidAlgebra.single (FreeMonoid.of c) 1 * ·) ihw
        conv_lhs at hcw => rw [algShuffle3_of_mul_single a b u v, algShuffle3_add_left, mul_add]
        have hr_ac := algShuffle3_assoc_step a c w (wordShuffle3 u (FreeMonoid.of b * v))
        have hr_bc := algShuffle3_assoc_step b c w (wordShuffle3 (FreeMonoid.of a * u) v)
        have hl_ab := algShuffle3_assoc_step b a u (wordShuffle3 v (FreeMonoid.of c * w))
        have hl_ac := algShuffle3_assoc_step c a u (wordShuffle3 (FreeMonoid.of b * v) w)
        rw [sum_single_one_wordShuffle3] at hr_ac hr_bc hl_ab hl_ac
        rw [algShuffle3_comm] at hl_ab
        rw [algShuffle3_comm _ (MonoidAlgebra.single (FreeMonoid.of a * u) 1),
          algShuffle3_comm _ (MonoidAlgebra.single u 1)] at hl_ab
        rw [algShuffle3_comm] at hl_ac
        rw [algShuffle3_comm _ (MonoidAlgebra.single (FreeMonoid.of a * u) 1),
          algShuffle3_comm _ (MonoidAlgebra.single u 1)] at hl_ac
        conv_lhs =>
          rw [algShuffle3_of_mul_single a b u v, algShuffle3_add_left, hr_ac, hr_bc, hau, ihv]
        conv_rhs =>
          rw [algShuffle3_of_mul_single b c v w, algShuffle3_add_right, hl_ab, hl_ac, ← hcw]
        abel

/-- Associativity of `algShuffle3`. -/
theorem algShuffle3_assoc (f g h : WordAlg3) :
    algShuffle3 (algShuffle3 f g) h = algShuffle3 f (algShuffle3 g h) := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g,
    ← MonoidAlgebra.sum_coeff_single h]
  simp only [Finsupp.sum, algShuffle3_sum_left, algShuffle3_sum_right]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun w _ ↦ ?_
  have h1 (x : Word3) (c : ℚ) : MonoidAlgebra.single x c = c • MonoidAlgebra.single x 1 := by
    simp [MonoidAlgebra.smul_single]
  rw [h1 w (f.coeff w), h1 v (g.coeff v), h1 u (h.coeff u)]
  simp only [algShuffle3_smul_left, algShuffle3_smul_right, smul_smul, algShuffle3_assoc_single]
  ring_nf

/-- Fundamental shuffle identity (`main.tex` line 511):
$$\mathtt{y}_1 \bigl((\mathtt{y}_0^{s-1}\mathtt{y}_1 \mathbf{u}) \shuffle \mathbf{v} -
  (-1)^s \mathbf{u} \shuffle (\mathtt{y}_0^{s-1}\mathtt{y}_1 \mathbf{v})\bigr) =
  \sum_{i=0}^{s-1} (-1)^i (\mathtt{y}_0^{s-1-i}\mathtt{y}_1 \mathbf{u}) \shuffle
  (\mathtt{y}_0^i \mathtt{y}_1 \mathbf{v}).$$ -/
theorem algShuffle3_pos_mul_block_sub_eq_sum (s : ℕ) (hs : 1 ≤ s) (u v : Word3) :
    MonoidAlgebra.single (FreeMonoid.of .pos) 1 *
        (algShuffle3 (MonoidAlgebra.single (FreeMonoid.of .zero ^ (s - 1) *
            (FreeMonoid.of .pos * u)) 1) (MonoidAlgebra.single v 1) -
          ((-1 : ℚ) ^ s) • algShuffle3 (MonoidAlgebra.single u 1)
            (MonoidAlgebra.single (FreeMonoid.of .zero ^ (s - 1) *
              (FreeMonoid.of .pos * v)) 1)) =
      ∑ i ∈ Finset.range s,
        ((-1 : ℚ) ^ i) •
          algShuffle3
            (MonoidAlgebra.single (FreeMonoid.of .zero ^ (s - 1 - i) *
              (FreeMonoid.of .pos * u)) 1)
            (MonoidAlgebra.single (FreeMonoid.of .zero ^ i * (FreeMonoid.of .pos * v)) 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  simp only [Nat.add_sub_cancel]
  set a : Word3 := FreeMonoid.of .zero; set b : Word3 := FreeMonoid.of .pos
  set A : WordAlg3 := MonoidAlgebra.single a 1; set B : WordAlg3 := MonoidAlgebra.single b 1
  cases k with
  | zero =>
    dsimp only [a, b, A, B]
    simp only [zero_add, Nat.sub_self, pow_zero, one_mul, Finset.range_one, Finset.sum_singleton,
      one_smul, pow_one, neg_one_smul, sub_neg_eq_add, mul_add]
    rw [algShuffle3_of_mul_single .pos .pos u v, add_comm]
  | succ m =>
    let mid : ℕ → WordAlg3 := fun j ↦ ((-1 : ℚ) ^ j) • (A * algShuffle3
      (MonoidAlgebra.single (a ^ (m - j) * (b * u)) 1)
      (MonoidAlgebra.single (a ^ j * (b * v)) 1))
    have hsplit : (∑ i ∈ Finset.range (m + 2),
        ((-1 : ℚ) ^ i) • algShuffle3 (MonoidAlgebra.single (a ^ (m + 1 - i) * (b * u)) 1)
          (MonoidAlgebra.single (a ^ i * (b * v)) 1)) =
      (algShuffle3 (MonoidAlgebra.single (a ^ (m + 1) * (b * u)) 1)
        (MonoidAlgebra.single (b * v) 1)) +
      ((∑ j ∈ Finset.range m, ((-1 : ℚ) ^ (j + 1)) • algShuffle3
          (MonoidAlgebra.single (a ^ (m - j) * (b * u)) 1)
          (MonoidAlgebra.single (a ^ (j + 1) * (b * v)) 1)) +
      ((-1 : ℚ) ^ (m + 1)) • algShuffle3
        (MonoidAlgebra.single (b * u) 1) (MonoidAlgebra.single (a ^ (m + 1) * (b * v)) 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, one_smul, one_mul, Nat.sub_self,
        Nat.add_sub_add_right, add_assoc, add_left_comm]
    have hzero : algShuffle3 (MonoidAlgebra.single (a ^ (m + 1) * (b * u)) 1)
        (MonoidAlgebra.single (b * v) 1) =
      mid 0 + B * algShuffle3 (MonoidAlgebra.single (a ^ (m + 1) * (b * u)) 1)
        (MonoidAlgebra.single v 1) := by
      rw [show a ^ (m + 1) * (b * u) = a * (a ^ m * (b * u)) by rw [pow_succ', mul_assoc],
        algShuffle3_of_mul_single .zero .pos (a ^ m * (b * u)) v]; simp [mid, a, b, A, B]
    have hlast : ((-1 : ℚ) ^ (m + 1)) • algShuffle3 (MonoidAlgebra.single (b * u) 1)
        (MonoidAlgebra.single (a ^ (m + 1) * (b * v)) 1) =
      ((-1 : ℚ) ^ (m + 1)) • (B * algShuffle3 (MonoidAlgebra.single u 1)
        (MonoidAlgebra.single (a ^ (m + 1) * (b * v)) 1)) - mid m := by
      rw [show a ^ (m + 1) * (b * v) = a * (a ^ m * (b * v)) by rw [pow_succ', mul_assoc],
        algShuffle3_of_mul_single .pos .zero u (a ^ m * (b * v)), smul_add, add_comm]
      have hpow : (-1 : ℚ) ^ (m + 1) = -((-1 : ℚ) ^ m) := by rw [pow_succ, mul_neg_one]
      simp only [mid, a, b, A, Nat.sub_self, pow_zero, one_mul, hpow, neg_smul]
      abel
    have hmid : (∑ j ∈ Finset.range m, ((-1 : ℚ) ^ (j + 1)) • algShuffle3
        (MonoidAlgebra.single (a ^ (m - j) * (b * u)) 1)
        (MonoidAlgebra.single (a ^ (j + 1) * (b * v)) 1)) = mid m - mid 0 := by
      rw [← Finset.sum_range_sub mid m]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt := Finset.mem_range.mp hj
      have ha1 : a * (a ^ (m - (j + 1)) * (b * u)) = a ^ (m - j) * (b * u) := by
        rw [← mul_assoc, ← pow_succ', show m - (j + 1) + 1 = m - j by omega]
      have ha2 : a * (a ^ j * (b * v)) = a ^ (j + 1) * (b * v) := by
        rw [← mul_assoc, ← pow_succ']
      conv_lhs =>
        rw [← ha1, ← ha2, algShuffle3_of_mul_single .zero .zero _ _, smul_add, ha2, ha1]
      dsimp only [mid]
      have hpow : (-1 : ℚ) ^ (j + 1) = -((-1 : ℚ) ^ j) := by rw [pow_succ, mul_neg_one]
      conv_lhs =>
        arg 2
        rw [hpow, neg_smul]
      dsimp only [a, b, A]
      abel
    rw [hsplit, hzero, hmid, hlast, mul_sub, mul_smul_comm, pow_succ (-1 : ℚ) (m + 1),
      mul_smul, neg_one_smul, smul_neg, sub_neg_eq_add]; abel

end WordShuffleAlgebra

end Papers.arxiv_2403_18075
