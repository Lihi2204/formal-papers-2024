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

public import Papers.arxiv_2403_18075.LinearShuffle
public import Papers.arxiv_2403_18075.SymmetricValues

/-!
# FMTV Sum Formula, Homogeneous Vanishing, Conjecture 3.5, and Proposition 3.6

This module formalizes Section 3 (`lines 545--598`) and Proposition 3.16 (`lines 866--875`) of
Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and Symmetric (Alternating) Multiple
$T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

1. **Theorem 3.4 (`thm:sumFMTVs`, `main.tex` lines 545--558)**:
   the repaired FMTV sum formula `sumFMTVs_repaired` for odd-length positive tuples
   $\mathbf{s} = (s_1, \dots, s_d) \in \mathbb{N}_+^d$, together with the concrete prime-$3$
   witness `sumFMTVs_literal_upper_bound_false_at_prime_three` refuting the literal inner upper
   bound $a = s_1 + 1$.
2. **Proposition 3.16 (`prop:FMTV2d=0`, `main.tex` lines 866--875)**:
   $T_{\mathcal{A}}(\{1\}^{2d}) = 0$ for all $d \ge 1$ (`finiteMultipleT_replicate_two_mul`).
3. **Conjecture 3.5 (`conj:T21_k=0`, `main.tex` lines 562--568) and Proposition 3.6 (`main.tex`
   lines 570--578)**:
   `T21Conjecture`, `finiteMultipleT_replicate_one_two_replicate_one`, and
   `finiteMultipleT_replicate_one_two_replicate_one_of_t21Conjecture`.

In Theorem 3.4 (`thm:sumFMTVs`, `main.tex` line 548, `arXiv:2403.18075v1`), the inner sum
upper bound is written $a = s_j + 1$ (which produces a zero entry $s_j + 1 - a = 0 \notin
\mathbb{N}_+$ at $a = s_j + 1$, whereas $\mathtt{y}_1 \shuffle \mathtt{y}_0^{s_j-1}\mathtt{y}_1$
has $s_j$ insertion slots $a \in \{1, \dots, s_j\}$). The corrected sum formula is proved in
`sumFMTVs_repaired` and the literal $a = s_1 + 1$ upper bound is refuted at $p = 3$ in
`sumFMTVs_literal_upper_bound_false_at_prime_three`.
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

/-! ### Section 4: FMTV Sum Formula, Vanishing, Conjecture 3.5 & Proposition 3.6 -/

section SumFormulaAndApplications

private noncomputable abbrev wordAlgFinsupp (f : WordAlg3) : Word3 →₀ ℚ :=
  MonoidAlgebra.coeffAddEquiv f

private lemma coeffAddEquiv_single (w : Word3) (c : ℚ) :
    MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single w c) = Finsupp.single w c := rfl

private noncomputable def wordAlgLin {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) (x : WordAlg3) : M :=
  (wordAlgFinsupp x).sum fun w c ↦ c • f w

private lemma wordAlgLin_single {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) (w : Word3) (c : ℚ) :
    wordAlgLin f (MonoidAlgebra.single w c) = c • f w := by
  unfold wordAlgLin
  simp only [coeffAddEquiv_single]
  exact Finsupp.sum_single_index (zero_smul _ _)

private lemma wordAlgLin_zero {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) : wordAlgLin f 0 = 0 := by
  unfold wordAlgLin; simp

private lemma wordAlgLin_add {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) (x y : WordAlg3) :
    wordAlgLin f (x + y) = wordAlgLin f x + wordAlgLin f y := by
  unfold wordAlgLin
  simp only [map_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma wordAlgLin_list_sum {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : Word3 → M) (L : List WordAlg3) :
    wordAlgLin f L.sum = (L.map (wordAlgLin f)).sum := by
  induction L with | nil => exact wordAlgLin_zero f | cons a as ih => simp [wordAlgLin_add, ih]

private lemma finiteAltMultipleTLin_eq_wordAlgLin (f : WordAlg3) :
    finiteAltMultipleTLin f = wordAlgLin finiteAltMultipleTWord f := by
  rw [finiteAltMultipleTLin_def]; rfl

private def signedBlockLetters : SignedIndex → List Letter3
  | .pos a => List.replicate (a.1 - 1) .zero ++ [.pos]
  | .neg a => List.replicate (a.1 - 1) .zero ++ [.neg]

private lemma blockWordOfSigned_toList (x : SignedIndex) :
    (blockWordOfSigned x).toList = signedBlockLetters x := by cases x <;> rfl

private def signedIdxSign : SignedIndex → ℤ | .pos _ => 1 | .neg _ => -1
private def signedIdxAbs : SignedIndex → ℕ+ | .pos a => a | .neg a => a
private def mkSignedIdx (σ : ℤ) (a : ℕ+) : SignedIndex := if σ = -1 then .neg a else .pos a

private lemma isUnsignedWord_to_posList {w : Word3} (hw : IsUnsignedWord w) :
    ∃ s : List ℕ+, w = wordOfSignedList (s.map SignedIndex.pos) := by
  refine ⟨(signedListOfWord w).map signedIdxAbs, ?_⟩
  conv_lhs => rw [← wordOfSignedList_signedListOfWord hw.1]
  congr 1
  have hpos : ∀ x ∈ signedListOfWord w, ∃ a : ℕ+, x = .pos a := by
    have hgen : ∀ (l : List Letter3) (k : ℕ), (∀ c ∈ l, c ≠ .neg) →
        ∀ x ∈ signedListOfLetterList l k, ∃ a : ℕ+, x = .pos a := by
      intro l; induction l with
      | nil => simp [signedListOfLetterList_def]
      | cons c rest ih =>
        intro k hc x hx
        cases c with
        | zero =>
          exact ih (k + 1) (fun d hd ↦ hc d (List.mem_cons_of_mem _ hd)) x hx
        | pos =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨_, rfl⟩
          · exact ih 0 (fun d hd ↦ hc d (List.mem_cons_of_mem _ hd)) x hx'
        | neg => exact absurd rfl (hc .neg (List.mem_cons_self ..))
    exact hgen w.toList 0 hw.2
  suffices h : ∀ l : List SignedIndex, (∀ x ∈ l, ∃ a : ℕ+, x = .pos a) →
      l.map (SignedIndex.pos ∘ signedIdxAbs) = l by
    rw [List.map_map]
    exact (h _ hpos).symm
  intro l hl
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := hl x (List.mem_cons.mpr (Or.inl rfl))
    subst ha
    simp [signedIdxAbs, ih (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))]

private lemma isUnsignedWord_wordOfSignedList_pos (s : List ℕ+) :
    IsUnsignedWord (wordOfSignedList (s.map SignedIndex.pos)) := by
  refine ⟨isAdmissibleTailWord_wordOfSignedList _, ?_⟩
  induction s with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, wordOfSignedList_cons, FreeMonoid.toList_mul, blockWordOfSigned_toList]
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · rcases List.mem_append.mp h1 with h0 | hpos
      · have := (List.mem_replicate.mp h0).2; simp [this]
      · simp at hpos; simp [hpos]
    · exact ih c h2

private def seriesSignedList (s : List SignedIndex) : List SignedIndex :=
  List.ofFn fun j : Fin s.length ↦
    let sgnJ := signedIdxSign s[j]
    mkSignedIdx (if hj : 0 < j.1 then sgnJ * signedIdxSign s[j.1 - 1] else sgnJ)
      (signedIdxAbs s[j])

private lemma wordToSeries_eq (w : Word3) :
    wordToSeries w = wordOfSignedList (seriesSignedList (signedListOfWord w)) := by
  rw [wordToSeries_def]; rfl

private lemma sum_map_const_range {M : Type*} [AddCommMonoid M] (n : ℕ) (a : M) :
    ((List.range n).map fun _ ↦ a).sum = n • a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, succ_nsmul]

private def posWord (s : List ℕ+) : Word3 := wordOfSignedList (s.map SignedIndex.pos)

private lemma wordToSeries_of_isUnsignedWord {w : Word3} (hw : IsUnsignedWord w) :
    wordToSeries w = w := by
  obtain ⟨s, rfl⟩ := isUnsignedWord_to_posList hw
  rw [wordToSeries_eq, signedListOfWord_wordOfSignedList]
  congr 1; apply List.ext_getElem
  · simp [seriesSignedList]
  · intro i _ h2
    simp only [seriesSignedList, List.getElem_ofFn, List.getElem_map, signedIdxAbs,
      signedIdxSign, mkSignedIdx]
    by_cases hi : 0 < i <;> simp [hi]

private lemma finiteAltMultipleTWord_posWord (s : List ℕ+) :
    finiteAltMultipleTWord (posWord s) = finiteMultipleT (s.map PNat.val) := by
  rw [finiteAltMultipleTWord_def, posWord,
    wordToSeries_of_isUnsignedWord (isUnsignedWord_wordOfSignedList_pos s),
    signedListOfWord_wordOfSignedList, finiteAltMultipleT_map_pos]

private def insertPosAt : List Letter3 → ℕ → List Letter3
  | L, 0 => .pos :: L
  | [], _ + 1 => [.pos]
  | c :: cs, k + 1 => c :: insertPosAt cs k

private lemma listShuffle3_singleton_pos (L : List Letter3) :
    listShuffle3 [.pos] L = (List.range (L.length + 1)).map (insertPosAt L) := by
  induction L with
  | nil => simp [listShuffle3_nil_right, insertPosAt]
  | cons c cs ih =>
    simp only [listShuffle3_cons_cons, listShuffle3_nil_left, ih, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, insertPosAt,
      List.map_nil, List.singleton_append]

/-- Splitting the $j$-th entry $s_j$ of a positive tuple into $(a, s_j + 1 - a)$ (clamped to
$\mathbb{N}_+$). -/
def splitIndexAt (s : List ℕ+) (j a : ℕ) : List ℕ+ :=
  s.take j ++
    [⟨max 1 a, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 a)⟩,
     ⟨max 1 ((s[j]?.getD (1 : ℕ+)).1 + 1 - a),
       Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)⟩] ++
    s.drop (j + 1)

private lemma signedList_insertPosAt_posWord (s : List ℕ+) :
    (((List.range ((posWord s).toList.length + 1)).map
      fun k ↦ signedListOfWord (FreeMonoid.ofList (insertPosAt (posWord s).toList k)))).Perm
    (((s ++ [1]).map SignedIndex.pos) ::
      (List.range s.length).flatMap fun j ↦
        ((List.range (s[j]?.getD (1 : ℕ+)).1).map (· + 1)).map fun a ↦
          (splitIndexAt s j a).map SignedIndex.pos) := by
  induction s with
  | nil => exact List.Perm.refl _
  | cons b rest ih =>
    have hb1 : 1 ≤ b.1 := b.pos
    have hL : (posWord (b :: rest)).toList =
        List.replicate (b.1 - 1) .zero ++ (.pos :: (posWord rest).toList) := by
      simp [posWord, wordOfSignedList_cons, blockWordOfSigned_toList, signedBlockLetters]
    have hlen : (posWord (b :: rest)).toList.length = b.1 + (posWord rest).toList.length := by
      rw [hL, List.length_append, List.length_replicate, List.length_cons]; omega
    have hfront : ∀ k < b.1,
        signedListOfWord (FreeMonoid.ofList (insertPosAt (posWord (b :: rest)).toList k)) =
        (splitIndexAt (b :: rest) 0 (k + 1)).map SignedIndex.pos := by
      intro k hk
      have hins : ∀ (n m : ℕ) (hm : m ≤ n),
          insertPosAt (List.replicate n .zero ++ (.pos :: (posWord rest).toList)) m =
            (List.replicate m .zero ++ [.pos]) ++
              (List.replicate (n - m) .zero ++ [.pos]) ++ (posWord rest).toList := by
        intro n m
        induction m generalizing n with
        | zero => intro _; simp [insertPosAt]
        | succ m ihm =>
          intro hm
          rcases n with _ | n
          · omega
          · rw [List.replicate_succ, List.cons_append, insertPosAt, ihm n (by omega),
              Nat.succ_sub_succ, List.replicate_succ, List.cons_append]
            simp only [List.cons_append, List.append_assoc]
      rw [hL, hins (b.1 - 1) k (by omega)]
      have hsp0 : (splitIndexAt (b :: rest) 0 (k + 1)).map SignedIndex.pos =
          .pos ⟨k + 1, Nat.succ_pos k⟩ :: .pos ⟨b.1 - k, by omega⟩ :: rest.map SignedIndex.pos := by
        simp only [splitIndexAt, List.take_zero, List.drop_succ_cons, List.drop_zero,
          List.nil_append, List.getElem?_cons_zero, Option.getD_some]
        change [SignedIndex.pos ⟨max 1 (k + 1), _⟩,
          SignedIndex.pos ⟨max 1 (b.1 + 1 - (k + 1)), _⟩] ++ rest.map SignedIndex.pos = _
        simp only [List.cons_append, List.nil_append]
        congr 3; apply PNat.eq; change max 1 (b.1 + 1 - (k + 1)) = b.1 - k; omega
      have hw1 : FreeMonoid.ofList ((List.replicate k .zero ++ [.pos]) ++
            (List.replicate (b.1 - 1 - k) .zero ++ [.pos]) ++ (posWord rest).toList) =
          wordOfSignedList ((splitIndexAt (b :: rest) 0 (k + 1)).map SignedIndex.pos) := by
        rw [hsp0]
        simp only [wordOfSignedList_cons]
        apply FreeMonoid.ext
        change (List.replicate k Letter3.zero ++ [Letter3.pos]) ++
            (List.replicate (b.1 - 1 - k) Letter3.zero ++ [Letter3.pos]) ++ (posWord rest).toList =
          (blockWordOfSigned (.pos ⟨k + 1, Nat.succ_pos k⟩) *
            (blockWordOfSigned (.pos ⟨b.1 - k, by omega⟩) * posWord rest)).toList
        simp only [FreeMonoid.toList_mul, blockWordOfSigned_toList, signedBlockLetters,
          Nat.add_sub_cancel, Nat.sub_right_comm, List.append_assoc]
      rw [hw1, signedListOfWord_wordOfSignedList]
    have hback : ∀ r (hr : r < (posWord rest).toList.length + 1),
        signedListOfWord
          (FreeMonoid.ofList (insertPosAt (posWord (b :: rest)).toList (b.1 + r))) =
        .pos b :: signedListOfWord (FreeMonoid.ofList (insertPosAt (posWord rest).toList r)) := by
      intro r hr
      have hins : insertPosAt
          (List.replicate (b.1 - 1) .zero ++ (.pos :: (posWord rest).toList)) (b.1 + r) =
          (List.replicate (b.1 - 1) .zero ++ [.pos]) ++ insertPosAt (posWord rest).toList r := by
        obtain ⟨m, hm⟩ : ∃ m, b.1 = m + 1 := ⟨b.1 - 1, (Nat.sub_add_cancel b.pos).symm⟩
        rw [hm, Nat.add_sub_cancel]
        clear hL hlen hfront ih hm hr hb1
        induction m with
        | zero => rw [Nat.add_comm 1 r]; simp [insertPosAt]
        | succ m ihm =>
          rw [Nat.succ_add, List.replicate_succ, List.cons_append, insertPosAt, ihm]; simp
      rw [hL, hins]
      have hw1 : FreeMonoid.ofList ((List.replicate (b.1 - 1) .zero ++ [.pos]) ++
            insertPosAt (posWord rest).toList r) =
          blockWordOfSigned (.pos b) * FreeMonoid.ofList (insertPosAt (posWord rest).toList r) := by
        apply FreeMonoid.ext
        change (List.replicate (b.1 - 1) .zero ++ [.pos]) ++ insertPosAt (posWord rest).toList r =
          (blockWordOfSigned (.pos b) *
            FreeMonoid.ofList (insertPosAt (posWord rest).toList r)).toList
        simp only [FreeMonoid.toList_mul, blockWordOfSigned_toList]; rfl
      rw [hw1]
      have hadm :
          IsAdmissibleTailWord (FreeMonoid.ofList (insertPosAt (posWord rest).toList r)) := by
        have hmem : FreeMonoid.ofList (insertPosAt (posWord rest).toList r) ∈
            wordShuffle3 (FreeMonoid.of .pos) (posWord rest) := by
          rw [wordShuffle3_def, FreeMonoid.toList_of, listShuffle3_singleton_pos, List.map_map]
          exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩
        exact isAdmissibleTailWord_of_mem_wordShuffle3
          (isAdmissibleTailWord_of_pos_mul (Or.inl rfl))
          (isAdmissibleTailWord_wordOfSignedList _) hmem
      conv_lhs => rw [← wordOfSignedList_signedListOfWord hadm, ← wordOfSignedList_cons,
        signedListOfWord_wordOfSignedList]
    rw [hlen, Nat.add_assoc, List.range_add, List.map_append]
    have hm1 : (List.range b.1).map (fun k ↦
          signedListOfWord (FreeMonoid.ofList (insertPosAt (posWord (b :: rest)).toList k))) =
        ((List.range b.1).map (· + 1)).map fun a ↦
          (splitIndexAt (b :: rest) 0 a).map SignedIndex.pos := by
      rw [List.map_map]
      exact List.map_congr_left fun k hk ↦ hfront k (List.mem_range.mp hk)
    have hm2 : ((List.range ((posWord rest).toList.length + 1)).map (b.1 + ·)).map (fun k ↦
          signedListOfWord (FreeMonoid.ofList (insertPosAt (posWord (b :: rest)).toList k))) =
        (((List.range ((posWord rest).toList.length + 1)).map
          fun r ↦ signedListOfWord (FreeMonoid.ofList (insertPosAt (posWord rest).toList r)))).map
          (.pos b :: ·) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun r hr ↦ hback r (List.mem_range.mp hr)
    rw [hm1, hm2]
    refine (List.Perm.append_left _ (ih.map (.pos b :: ·))).trans ?_
    simp only [List.map_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.getElem?_cons_zero, Option.getD_some, List.flatMap_map, List.map_flatMap,
      Function.comp_def, List.map_map]
    refine List.perm_middle.trans (List.Perm.cons _ (List.Perm.append ?_ ?_))
    · exact List.Perm.of_eq (by simp)
    · refine List.Perm.of_eq (List.flatMap_congr fun j _ ↦ ?_)
      exact List.map_congr_left fun a _ ↦ by simp [splitIndexAt]

/-- **Theorem 3.4 (repaired)** (`\label{thm:sumFMTVs}`, `main.tex` lines 545--558):
For any odd-length tuple $\mathbf{s} = (s_1, \dots, s_d) \in \mathbb{N}_+^d$,
$$T_{\mathcal{A}}(1, \mathbf{s}) + T_{\mathcal{A}}(\mathbf{s}, 1) +
  \sum_{j=0}^{d-1} \sum_{a=1}^{s_j}
    T_{\mathcal{A}}(s_0, \dots, s_{j-1}, a, s_j + 1 - a, s_{j+1}, \dots, s_{d-1}) = 0.$$ -/
theorem sumFMTVs_repaired (s : List ℕ+) (hs : Odd s.length) :
    finiteMultipleT ((1 :: s).map PNat.val) + finiteMultipleT ((s ++ [1]).map PNat.val) +
      ((List.range s.length).map fun j ↦
        (((List.range (s[j]?.getD (1 : ℕ+)).1).map (· + 1)).map fun a ↦
          finiteMultipleT ((splitIndexAt s j a).map PNat.val)).sum).sum = 0 := by
  have hsh := finiteAltMultipleT_shuffle_shift 1 le_rfl
    ⟨Or.inl rfl, by simp⟩ (isAdmissibleTailWord_wordOfSignedList _)
    (by
      rw [show wordDepth (1 : Word3) = 0 from rfl, zero_add,
        wordDepth_wordOfSignedList (s.map SignedIndex.pos), List.length_map]
      exact hs)
  simp only [Nat.sub_self, pow_zero, one_mul, mul_one, pow_one, neg_one_smul] at hsh
  have hone : (MonoidAlgebra.single (1 : Word3) (1 : ℚ)) = 1 := rfl
  rw [finiteAltMultipleTLin_eq_wordAlgLin, finiteAltMultipleTLin_eq_wordAlgLin,
    algShuffle3_single, one_mul, wordAlgLin_list_sum, List.map_map,
    hone, algShuffle3_one_left, wordAlgLin_single, one_smul] at hsh
  have hrhs : finiteAltMultipleTWord (FreeMonoid.of .pos * posWord s) =
      finiteMultipleT ((1 :: s).map PNat.val) := by
    have h1 : FreeMonoid.of .pos * posWord s = posWord (1 :: s) := by
      dsimp only [posWord]
      rw [List.map_cons, wordOfSignedList_cons, blockWordOfSigned_pos]
      change FreeMonoid.of .pos * wordOfSignedList (s.map SignedIndex.pos) =
        FreeMonoid.of .zero ^ (1 - 1) * FreeMonoid.of .pos *
          wordOfSignedList (s.map SignedIndex.pos)
      simp
    rw [h1, finiteAltMultipleTWord_posWord]
  have hlhs : ((wordShuffle3 (FreeMonoid.of .pos) (posWord s)).map
      (wordAlgLin finiteAltMultipleTWord ∘ (fun w ↦ MonoidAlgebra.single w (1 : ℚ)))).sum =
      finiteMultipleT ((s ++ [1]).map PNat.val) +
        ((List.range s.length).map fun j ↦
          (((List.range (s[j]?.getD (1 : ℕ+)).1).map (· + 1)).map fun a ↦
            finiteMultipleT ((splitIndexAt s j a).map PNat.val)).sum).sum := by
    have hwords : (wordShuffle3 (FreeMonoid.of .pos) (posWord s)).map
        (wordAlgLin finiteAltMultipleTWord ∘ (fun w ↦ MonoidAlgebra.single w (1 : ℚ))) =
        (((List.range ((posWord s).toList.length + 1)).map
          fun k ↦ signedListOfWord (FreeMonoid.ofList (insertPosAt (posWord s).toList k)))).map
          finiteAltMultipleT := by
      simp only [wordShuffle3_def, FreeMonoid.toList_of, listShuffle3_singleton_pos, List.map_map]
      refine List.map_congr_left fun k hk ↦ ?_
      have hk_lt : k < (posWord s).toList.length + 1 := List.mem_range.mp hk
      simp only [Function.comp_apply, wordAlgLin_single, one_smul, finiteAltMultipleTWord_def]
      have hadm :
          IsAdmissibleTailWord (FreeMonoid.ofList (insertPosAt (posWord s).toList k)) := by
        have hmem : FreeMonoid.ofList (insertPosAt (posWord s).toList k) ∈
            wordShuffle3 (FreeMonoid.of .pos) (posWord s) := by
          rw [wordShuffle3_def, FreeMonoid.toList_of, listShuffle3_singleton_pos, List.map_map]
          exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk_lt, rfl⟩
        exact isAdmissibleTailWord_of_mem_wordShuffle3
          (isAdmissibleTailWord_of_pos_mul (Or.inl rfl))
          (isAdmissibleTailWord_wordOfSignedList _) hmem
      have huns :
          IsUnsignedWord (FreeMonoid.ofList (insertPosAt (posWord s).toList k)) := by
        refine ⟨hadm, ?_⟩
        intro c hc
        rw [FreeMonoid.toList_ofList] at hc
        have hmem : c ∈ insertPosAt (posWord s).toList k := hc
        have hins_sub : ∀ (L : List Letter3) (m : ℕ),
            ∀ x ∈ insertPosAt L m, x = .pos ∨ x ∈ L := by
          intro L; induction L with
          | nil =>
            intro m x hx
            cases m with
            | zero => simp only [insertPosAt, List.mem_singleton] at hx; exact Or.inl hx
            | succ m' => simp only [insertPosAt, List.mem_singleton] at hx; exact Or.inl hx
          | cons d ds ihL =>
            intro m x hx
            cases m with
            | zero =>
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact Or.inl rfl
              · exact Or.inr hx'
            | succ m' =>
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact Or.inr (List.mem_cons_self ..)
              · rcases ihL m' x hx' with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (List.mem_cons_of_mem _ h2)
        rcases hins_sub _ k c hmem with rfl | hc'
        · exact nofun
        · exact (isUnsignedWord_wordOfSignedList_pos s).2 c hc'
      rw [wordToSeries_of_isUnsignedWord huns]
    rw [hwords, ((signedList_insertPosAt_posWord s).map finiteAltMultipleT).sum_eq,
      List.map_cons, List.sum_cons, finiteAltMultipleT_map_pos]
    congr 1
    induction (List.range s.length) with
    | nil => simp
    | cons j js ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def, finiteAltMultipleT_map_pos] at ih ⊢
      rw [ih]
  dsimp only [posWord] at hlhs hrhs
  rw [hlhs, hrhs] at hsh
  rw [add_assoc, hsh, add_neg_cancel]

/-- Formal truncated multiple $T$-value allowing zero exponents via $n^0 = 1$, witnessing why the
literal inner upper bound $a = s_j + 1$ in `main.tex` line 548 fails at $d = 1, s_1 = 1, p = 3$. -/
noncomputable def descTruncatedMultipleTZeroAllowed (K : Type*) [Field K] (M : ℕ) (s : List ℕ) :
    K :=
  ∑ n : DescBoundedTuple M s.length with IsMultipleTParity n.1,
    ∏ j : Fin s.length, ((n.1 j : K) ^ s[j])⁻¹

private lemma card_descBoundedTuple_three_two : Fintype.card (DescBoundedTuple 3 2) = 1 := by
  rw [← Fintype.card_congr (descBoundedTupleEquiv 3 2), Fintype.card_coe, Finset.card_powersetCard]
  decide

private def tupleThreeTwo : DescBoundedTuple 3 2 :=
  ⟨![2, 1], by decide, by decide⟩

private lemma univ_descBoundedTuple_three_two :
    (Finset.univ : Finset (DescBoundedTuple 3 2)) = {tupleThreeTwo} := by
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp card_descBoundedTuple_three_two
  have h1 : tupleThreeTwo = x := hx tupleThreeTwo
  ext y
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  rw [h1, hx y]

private lemma descTruncatedMultipleT_three_two (a b : ℕ) :
    descTruncatedMultipleT (ZMod 3) 3 [a, b] =
      ((2 : ZMod 3) ^ a)⁻¹ * ((1 : ZMod 3) ^ b)⁻¹ := by
  rw [descTruncatedMultipleT_def]
  change ∑ n : DescBoundedTuple 3 2 with IsMultipleTParity n.1,
    ∏ j : Fin 2, ((n.1 j : ZMod 3) ^ [a, b][j])⁻¹ = _
  rw [univ_descBoundedTuple_three_two, Finset.filter_singleton]
  have hpar : IsMultipleTParity tupleThreeTwo.1 := by decide
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar h), Finset.sum_singleton, Fin.prod_univ_two]
  rfl

private lemma descTruncatedMultipleTZeroAllowed_three_two (a b : ℕ) :
    descTruncatedMultipleTZeroAllowed (ZMod 3) 3 [a, b] =
      ((2 : ZMod 3) ^ a)⁻¹ * ((1 : ZMod 3) ^ b)⁻¹ :=
  descTruncatedMultipleT_three_two a b

/-- Concrete witness at $p = 3$ showing that extending the inner upper bound in Theorem 3.4
(`main.tex` line 548) to $a = s_1 + 1 = 2$ with $n^{-0} = 1$ yields
$T_3(1,1) + T_3(1,1) + (T_3(1,1) + T_3(2,0)) \equiv 1 \not\equiv 0 \pmod 3$. -/
theorem sumFMTVs_literal_upper_bound_false_at_prime_three :
    descTruncatedMultipleT (ZMod 3) 3 [1, 1] +
      descTruncatedMultipleT (ZMod 3) 3 [1, 1] +
      (descTruncatedMultipleTZeroAllowed (ZMod 3) 3 [1, 2 - 1] +
        descTruncatedMultipleTZeroAllowed (ZMod 3) 3 [2, 2 - 2]) ≠ 0 := by
  have h2 : ((2 : ZMod 3)⁻¹) = 2 := inv_eq_of_mul_eq_one_right (by decide)
  have h4 : ((2 * 2 : ZMod 3)⁻¹) = 1 := inv_eq_of_mul_eq_one_right (by decide)
  have h1 : ((1 : ZMod 3)⁻¹) = 1 := inv_one
  rw [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl,
    descTruncatedMultipleT_three_two 1 1,
    descTruncatedMultipleTZeroAllowed_three_two 1 1,
    descTruncatedMultipleTZeroAllowed_three_two 2 0,
    pow_one, pow_one, pow_two, pow_zero, h1, h2, h4]
  decide

/-- **Proposition 3.16** (`\label{prop:FMTV2d=0}`, `main.tex` lines 866--875):
$T_{\mathcal{A}}(\{1\}^{2d}) = 0$ for all $d \ge 1$. -/
theorem finiteMultipleT_replicate_two_mul (d : ℕ) (hd : 1 ≤ d) :
    finiteMultipleT (List.replicate (2 * d) 1) = 0 := by
  set s : List ℕ+ := List.replicate (2 * d - 1) 1
  have hodd : Odd s.length := ⟨d - 1, by simp [s]; omega⟩
  have hsum := sumFMTVs_repaired s hodd
  have h1s : (1 :: s).map PNat.val = List.replicate (2 * d) 1 := by
    simp only [s, List.map_cons, List.map_replicate, PNat.val_ofNat]
    rw [← List.replicate_succ]; congr 1; omega
  have hs1 : (s ++ [1]).map PNat.val = List.replicate (2 * d) 1 := by
    simp only [s, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
      PNat.val_ofNat]
    rw [← List.replicate_succ']; congr 1; omega
  have hinner : ((List.range s.length).map fun j ↦
      (((List.range (s[j]?.getD (1 : ℕ+)).1).map (· + 1)).map fun a ↦
        finiteMultipleT ((splitIndexAt s j a).map PNat.val)).sum).sum =
      ((2 * d - 1 : ℕ) : ℚ) • finiteMultipleT (List.replicate (2 * d) 1) := by
    have heach : ∀ j ∈ List.range s.length,
        (((List.range (s[j]?.getD (1 : ℕ+)).1).map (· + 1)).map fun a ↦
          finiteMultipleT ((splitIndexAt s j a).map PNat.val)).sum =
        finiteMultipleT (List.replicate (2 * d) 1) := by
      intro j hj
      have hjlt : j < 2 * d - 1 := by simpa [s] using List.mem_range.mp hj
      have hsj : (s[j]?.getD (1 : ℕ+)).1 = 1 := by simp [s, hjlt]; rfl
      rw [hsj]
      simp only [List.range_one, List.map_cons, List.map_nil, zero_add, List.sum_cons,
        List.sum_nil, add_zero]
      congr 1
      have hsp : (splitIndexAt s j 1).map PNat.val = List.replicate (2 * d) 1 := by
        simp only [splitIndexAt, s, List.take_replicate, List.drop_replicate, List.map_append,
          List.map_replicate, PNat.val_ofNat, hsj]
        norm_num
        rw [Nat.min_eq_left hjlt.le, ← List.replicate_succ, ← List.replicate_succ,
          ← List.replicate_add]; congr 1; omega
      rw [hsp]
    rw [List.map_congr_left heach, sum_map_const_range]
    have hlen_s : s.length = 2 * d - 1 := List.length_replicate
    rw [hlen_s, ← Nat.cast_smul_eq_nsmul ℚ]
  rw [h1s, hs1, hinner] at hsum
  have htot : ((2 * d + 1 : ℕ) : ℚ) • finiteMultipleT (List.replicate (2 * d) 1) = 0 := by
    have h1 : (1 : ℚ) • finiteMultipleT (List.replicate (2 * d) 1) +
        (1 : ℚ) • finiteMultipleT (List.replicate (2 * d) 1) +
        ((2 * d - 1 : ℕ) : ℚ) • finiteMultipleT (List.replicate (2 * d) 1) =
        ((2 * d + 1 : ℕ) : ℚ) • finiteMultipleT (List.replicate (2 * d) 1) := by
      rw [← add_smul, ← add_smul]; congr 1
      push_cast [Nat.cast_sub (show 1 ≤ 2 * d by omega)]; ring
    simp only [one_smul] at h1
    exact h1.symm.trans hsum
  have hne : ((2 * d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 := congrArg (((2 * d + 1 : ℕ) : ℚ)⁻¹ • ·) htot
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h2

/-- **Conjecture 3.5** (`\label{conj:T21_k=0}`, `main.tex` lines 562--568):
For all $k \ge 1$,
$$T_{\mathcal{A}}(2, \{1\}^k) = \frac{(-1)^k}{2^{k-1}} T_{\mathcal{A}}(1, k+1), \qquad
  T_{\shuffle}^{\mathcal{S}}(2, \{1\}^k) =
    \frac{(-1)^k}{2^{k-1}} T_{\shuffle}^{\mathcal{S}}(1, k+1).$$
(In `main.tex` line 566, the left-hand side of the symmetric equation is misprinted as
$T_{\shuffle}^{\mathcal{S}}(\{1\}^w)$ with unbound $w$, which we formalize cleanly as
$T_{\shuffle}^{\mathcal{S}}(2, \{1\}^k)$.) -/
def T21Conjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    finiteMultipleT (2 :: List.replicate k 1) =
      (((-1 : ℚ) ^ k) / ((2 : ℚ) ^ (k - 1))) • finiteMultipleT [1, k + 1] ∧
    symmetricMultipleT .shuffle (2 :: List.replicate k 1) =
      (((-1 : ℝ) ^ k) / ((2 : ℝ) ^ (k - 1))) *
        symmetricMultipleT .shuffle [1, ⟨k + 1, Nat.succ_pos k⟩]

@[simp] theorem t21Conjecture_iff :
    T21Conjecture ↔
      ∀ k : ℕ, 1 ≤ k →
        finiteMultipleT (2 :: List.replicate k 1) =
          (((-1 : ℚ) ^ k) / ((2 : ℚ) ^ (k - 1))) • finiteMultipleT [1, k + 1] ∧
        symmetricMultipleT .shuffle (2 :: List.replicate k 1) =
          (((-1 : ℝ) ^ k) / ((2 : ℝ) ^ (k - 1))) *
            symmetricMultipleT .shuffle [1, ⟨k + 1, Nat.succ_pos k⟩] :=
  Iff.rfl

private lemma finiteMultipleT_one_two_one_recurrence (k ℓ : ℕ) (hk : Odd k) (hℓ : ℓ < k) :
    ((ℓ + 2 : ℕ) : ℚ) •
        finiteMultipleT (List.replicate (ℓ + 1) 1 ++ 2 :: List.replicate (k - (ℓ + 1)) 1) +
      ((k - ℓ + 1 : ℕ) : ℚ) •
        finiteMultipleT (List.replicate ℓ 1 ++ 2 :: List.replicate (k - ℓ) 1) = 0 := by
  let twoP : ℕ+ := ⟨2, by decide⟩
  set s : List ℕ+ := List.replicate ℓ 1 ++ twoP :: List.replicate (k - 1 - ℓ) 1
  have hslen : s.length = k := by simp [s]; omega
  have hsum := sumFMTVs_repaired s (hslen ▸ hk)
  set A_next := finiteMultipleT (List.replicate (ℓ + 1) 1 ++ 2 :: List.replicate (k - (ℓ + 1)) 1)
  set A_curr := finiteMultipleT (List.replicate ℓ 1 ++ 2 :: List.replicate (k - ℓ) 1)
  have h1s : (1 :: s).map PNat.val =
      List.replicate (ℓ + 1) 1 ++ 2 :: List.replicate (k - (ℓ + 1)) 1 := by
    simp only [s, List.map_cons, List.map_append, List.map_replicate, PNat.val_ofNat]
    change 1 :: List.replicate ℓ 1 ++ 2 :: List.replicate (k - 1 - ℓ) 1 =
      List.replicate (ℓ + 1) 1 ++ 2 :: List.replicate (k - (ℓ + 1)) 1
    rw [← List.replicate_succ]; congr 3; omega
  have hs1 : (s ++ [1]).map PNat.val =
      List.replicate ℓ 1 ++ 2 :: List.replicate (k - ℓ) 1 := by
    simp only [s, List.append_assoc, List.map_append, List.map_cons, List.map_nil,
      List.map_replicate, PNat.val_ofNat]
    change List.replicate ℓ 1 ++ 2 :: (List.replicate (k - 1 - ℓ) 1 ++ [1]) =
      List.replicate ℓ 1 ++ 2 :: List.replicate (k - ℓ) 1
    rw [← List.replicate_succ']; congr 3; omega
  have hrange : List.range s.length =
      List.range ℓ ++ ℓ :: (List.range (k - 1 - ℓ)).map (ℓ + 1 + ·) := by
    conv_lhs => rw [hslen, show k = ℓ + (1 + (k - 1 - ℓ)) by omega]
    rw [List.range_add, List.range_add]
    simp only [List.range_one, List.map_cons, List.map_map,
      Function.comp_def, Nat.add_zero, Nat.add_assoc, List.singleton_append]
  have hinner : ((List.range s.length).map fun j ↦
      (((List.range (s[j]?.getD (1 : ℕ+)).1).map (· + 1)).map fun a ↦
        finiteMultipleT ((splitIndexAt s j a).map PNat.val)).sum).sum =
      ((ℓ : ℕ) : ℚ) • A_next + (A_next + A_curr) + ((k - 1 - ℓ : ℕ) : ℚ) • A_curr := by
    rw [hrange, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_assoc]
    congr 1
    · have hpref : ∀ j ∈ List.range ℓ,
            (((List.range (s[j]?.getD (1 : ℕ+)).1).map (· + 1)).map fun a ↦
              finiteMultipleT ((splitIndexAt s j a).map PNat.val)).sum = A_next := by
          intro j hj; have hjlt := List.mem_range.mp hj
          have hsj : (s[j]?.getD (1 : ℕ+)).1 = 1 := by
            have hlen_l : j < (List.replicate ℓ (1 : ℕ+)).length := by simp [hjlt]
            rw [show s[j]? = (List.replicate ℓ (1 : ℕ+))[j]? from List.getElem?_append_left hlen_l]
            simp [hjlt]; rfl
          rw [hsj]
          simp only [List.range_one, List.map_cons, List.map_nil, zero_add, List.sum_cons,
            List.sum_nil, add_zero]
          congr 1
          simp only [splitIndexAt, s, hsj, List.take_append_of_le_length
            (by simp; omega : j ≤ (List.replicate ℓ (1 : ℕ+)).length), List.take_replicate,
            Nat.min_eq_left hjlt.le, List.drop_append_of_le_length
            (by simp; omega : j + 1 ≤ (List.replicate ℓ (1 : ℕ+)).length), List.drop_replicate,
            List.map_append, List.map_cons, List.map_replicate, PNat.val_ofNat,
            ← List.append_assoc]
          norm_num
          have hlhs_eq : List.replicate j 1 ++ 1 :: 1 ::
              (List.replicate (ℓ - (j + 1)) 1 ++ (twoP : ℕ) :: List.replicate (k - 1 - ℓ) 1) =
              (List.replicate j 1 ++ 1 :: 1 :: List.replicate (ℓ - (j + 1)) 1) ++
                2 :: List.replicate (k - 1 - ℓ) 1 := by simp [twoP]
          rw [hlhs_eq, ← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add,
            show j + (ℓ - (j + 1) + 1 + 1) = ℓ + 1 by omega,
            show k - 1 - ℓ = k - (ℓ + 1) by omega]
      rw [List.map_congr_left hpref, sum_map_const_range, ← Nat.cast_smul_eq_nsmul ℚ]
    · congr 1
      · have hsl : (s[ℓ]?.getD (1 : ℕ+)).1 = 2 := by
          have hlen_l : (List.replicate ℓ (1 : ℕ+)).length ≤ ℓ := by simp
          rw [show s[ℓ]? = (twoP :: List.replicate (k - 1 - ℓ) 1)[ℓ -
              (List.replicate ℓ (1 : ℕ+)).length]? from List.getElem?_append_right hlen_l,
            List.length_replicate, Nat.sub_self]
          rfl
        have hlen_l : (List.replicate ℓ 1 : List ℕ+).length = ℓ := List.length_replicate
        have hs_eq : s = List.replicate ℓ 1 ++ twoP :: List.replicate (k - 1 - ℓ) 1 := rfl
        have htake_mid : s.take ℓ = List.replicate ℓ 1 := by
          rw [hs_eq, List.take_append, List.take_of_length_le (by omega), hlen_l, Nat.sub_self,
            List.take_zero, List.append_nil]
        have hdrop_mid : s.drop (ℓ + 1) = List.replicate (k - 1 - ℓ) 1 := by
          rw [hs_eq, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
            hlen_l, Nat.add_sub_cancel_left, List.drop_succ_cons, List.drop_zero]
        have hmid1 : (splitIndexAt s ℓ 1).map PNat.val =
            List.replicate (ℓ + 1) 1 ++ 2 :: List.replicate (k - (ℓ + 1)) 1 := by
          dsimp only [splitIndexAt, twoP]
          rw [htake_mid, hdrop_mid]
          simp only [List.map_append, List.map_replicate,
            PNat.val_ofNat, List.append_assoc, hsl]
          change List.replicate ℓ 1 ++
            (max 1 1 :: max 1 (2 + 1 - 1) :: List.replicate (k - 1 - ℓ) 1) =
            List.replicate (ℓ + 1) 1 ++ 2 :: List.replicate (k - (ℓ + 1)) 1
          norm_num
          rw [show (1 : ℕ) :: 2 :: List.replicate (k - 1 - ℓ) 1 =
              [1] ++ (2 :: List.replicate (k - 1 - ℓ) 1) from rfl,
            ← List.append_assoc, ← List.replicate_succ', show k - 1 - ℓ = k - (ℓ + 1) by omega]
        have hmid2 : (splitIndexAt s ℓ 2).map PNat.val =
            List.replicate ℓ 1 ++ 2 :: List.replicate (k - ℓ) 1 := by
          dsimp only [splitIndexAt, twoP]
          rw [htake_mid, hdrop_mid]
          simp only [List.map_append, List.map_replicate,
            PNat.val_ofNat, List.append_assoc, hsl]
          change List.replicate ℓ 1 ++
            (max 1 2 :: max 1 (2 + 1 - 2) :: List.replicate (k - 1 - ℓ) 1) =
            List.replicate ℓ 1 ++ 2 :: List.replicate (k - ℓ) 1
          norm_num
          rw [← List.replicate_succ, show k - 1 - ℓ + 1 = k - ℓ by omega]
        rw [hsl]
        simp only [List.range_succ, List.range_zero, List.map_append,
          List.map_singleton, zero_add, List.nil_append, List.sum_append, List.sum_singleton]
        rw [hmid1, hmid2]
      · have hsuff : ∀ r ∈ List.range (k - 1 - ℓ),
          (((List.range (s[ℓ + 1 + r]?.getD (1 : ℕ+)).1).map (· + 1)).map fun a ↦
            finiteMultipleT ((splitIndexAt s (ℓ + 1 + r) a).map PNat.val)).sum = A_curr := by
          intro r hr; have hrlt := List.mem_range.mp hr
          have hsj : (s[ℓ + 1 + r]?.getD (1 : ℕ+)).1 = 1 := by
            have hlen_l : (List.replicate ℓ (1 : ℕ+)).length ≤ ℓ + 1 + r := by simp; omega
            rw [show s[ℓ + 1 + r]? = (twoP :: List.replicate (k - 1 - ℓ) 1)[ℓ + 1 + r -
                (List.replicate ℓ (1 : ℕ+)).length]? from List.getElem?_append_right hlen_l,
              List.length_replicate, show ℓ + 1 + r - ℓ = r + 1 by omega]
            simp [hrlt]; rfl
          rw [hsj]
          simp only [List.range_one, List.map_cons, List.map_nil, zero_add, List.sum_cons,
            List.sum_nil, add_zero]
          congr 1
          have hlen_l : (List.replicate ℓ 1 : List ℕ+).length = ℓ := List.length_replicate
          have hs_eq : s = List.replicate ℓ 1 ++ twoP :: List.replicate (k - 1 - ℓ) 1 := rfl
          have htake_s : s.take (ℓ + 1 + r) =
              List.replicate ℓ 1 ++ twoP :: List.replicate r 1 := by
            have hle1 : (List.replicate ℓ 1 : List ℕ+).length ≤ ℓ + 1 + r := by rw [hlen_l]; omega
            rw [hs_eq, List.take_append, List.take_of_length_le hle1, hlen_l,
              show ℓ + 1 + r - ℓ = r + 1 by omega, List.take_succ_cons, List.take_replicate,
              Nat.min_eq_left hrlt.le]
          have hdrop_s : s.drop (ℓ + 1 + r + 1) = List.replicate (k - 1 - ℓ - (r + 1)) 1 := by
            have hle2 : (List.replicate ℓ 1 : List ℕ+).length ≤ ℓ + 1 + r + 1 := by
              rw [hlen_l]; omega
            rw [hs_eq, List.drop_append, List.drop_eq_nil_of_le hle2, List.nil_append, hlen_l,
              show ℓ + 1 + r + 1 - ℓ = (r + 1) + 1 by omega, List.drop_succ_cons,
              List.drop_replicate]
          dsimp only [splitIndexAt, twoP]
          rw [htake_s, hdrop_s]
          simp only [List.map_append, List.map_cons, List.map_replicate,
            PNat.val_ofNat, List.append_assoc, List.cons_append, hsj]
          change List.replicate ℓ 1 ++ 2 :: (List.replicate r 1 ++
            (max 1 1 :: max 1 (1 + 1 - 1) :: List.replicate (k - 1 - ℓ - (r + 1)) 1)) =
            List.replicate ℓ 1 ++ 2 :: List.replicate (k - ℓ) 1
          norm_num
          rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
          congr 3; omega
        have hmap_suff : ((List.range (k - 1 - ℓ)).map (ℓ + 1 + ·)).map
            (fun j ↦ (((List.range (s[j]?.getD (1 : ℕ+)).1).map (· + 1)).map fun a ↦
              finiteMultipleT ((splitIndexAt s j a).map PNat.val)).sum) =
            (List.range (k - 1 - ℓ)).map (fun _ ↦ A_curr) := by
          rw [List.map_map]
          exact List.map_congr_left fun r hr ↦ hsuff r hr
        rw [hmap_suff, sum_map_const_range, ← Nat.cast_smul_eq_nsmul ℚ]
  rw [h1s, hs1, hinner] at hsum
  have hcomb : (1 : ℚ) • A_next + (1 : ℚ) • A_curr +
      (((ℓ : ℕ) : ℚ) • A_next + (A_next + A_curr) + ((k - 1 - ℓ : ℕ) : ℚ) • A_curr) =
      ((ℓ + 2 : ℕ) : ℚ) • A_next + ((k - ℓ + 1 : ℕ) : ℚ) • A_curr := by
    have hcoeff1 : (1 : ℚ) + ((ℓ : ℕ) : ℚ) + 1 = ((ℓ + 2 : ℕ) : ℚ) := by push_cast; ring
    have hcoeff2 : (1 : ℚ) + 1 + ((k - 1 - ℓ : ℕ) : ℚ) = ((k - ℓ + 1 : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : ℓ ≤ k - 1),
        Nat.cast_sub (by omega : ℓ ≤ k)]; ring
    calc (1 : ℚ) • A_next + (1 : ℚ) • A_curr +
          (((ℓ : ℕ) : ℚ) • A_next + (A_next + A_curr) + ((k - 1 - ℓ : ℕ) : ℚ) • A_curr)
        = (1 : ℚ) • A_next + (1 : ℚ) • A_curr +
            (((ℓ : ℕ) : ℚ) • A_next + ((1 : ℚ) • A_next + (1 : ℚ) • A_curr) +
              ((k - 1 - ℓ : ℕ) : ℚ) • A_curr) := by
          simp only [one_smul]
      _ = ((1 : ℚ) + ((ℓ : ℕ) : ℚ) + 1) • A_next +
            ((1 : ℚ) + 1 + ((k - 1 - ℓ : ℕ) : ℚ)) • A_curr := by
          simp only [add_smul]; abel
      _ = ((ℓ + 2 : ℕ) : ℚ) • A_next + ((k - ℓ + 1 : ℕ) : ℚ) • A_curr := by
          rw [hcoeff1, hcoeff2]
  simp only [one_smul] at hcomb
  exact hcomb.symm.trans hsum

/-- **Proposition 3.6 (first part)** (`\eqref{equ:T121}`, `main.tex` lines 570--574):
If $k$ is odd and $\ell \le k$, then
$$T_{\mathcal{A}}(\{1\}^\ell, 2, \{1\}^{k-\ell}) =
  \frac{(-1)^\ell}{\ell + 1} \binom{k + 1}{\ell} T_{\mathcal{A}}(2, \{1\}^k).$$ -/
theorem finiteMultipleT_replicate_one_two_replicate_one (k ℓ : ℕ) (hk : Odd k) (hℓ : ℓ ≤ k) :
    finiteMultipleT (List.replicate ℓ 1 ++ 2 :: List.replicate (k - ℓ) 1) =
      ((((-1 : ℚ) ^ ℓ) / ((ℓ + 1 : ℕ) : ℚ)) * ((Nat.choose (k + 1) ℓ : ℕ) : ℚ)) •
        finiteMultipleT (2 :: List.replicate k 1) := by
  induction ℓ with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, pow_zero, Nat.zero_add,
      Nat.cast_one, div_one, Nat.choose_zero_right, mul_one, one_smul]
  | succ ℓ ih =>
    have hrec := finiteMultipleT_one_two_one_recurrence k ℓ hk (Nat.lt_of_succ_le hℓ)
    rw [ih (Nat.le_of_lt hℓ)] at hrec
    have hl2 : ((ℓ + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep := congrArg (((ℓ + 2 : ℕ) : ℚ)⁻¹ • ·) hrec
    rw [smul_add, smul_smul, inv_mul_cancel₀ hl2, one_smul, smul_smul, smul_smul, smul_zero,
      add_eq_zero_iff_eq_neg, ← neg_smul] at hstep
    rw [hstep]; congr 1
    have hbinom : ((ℓ + 1 : ℕ) : ℚ) * ((Nat.choose (k + 1) (ℓ + 1) : ℕ) : ℚ) =
        ((k - ℓ + 1 : ℕ) : ℚ) * ((Nat.choose (k + 1) ℓ : ℕ) : ℚ) := by
      have hch := Nat.choose_succ_right_eq (k + 1) ℓ
      have hsub : k + 1 - ℓ = k - ℓ + 1 := by omega
      rw [hsub] at hch
      exact_mod_cast (by linarith : (ℓ + 1) * (k + 1).choose (ℓ + 1) =
        (k - ℓ + 1) * (k + 1).choose ℓ)
    have hl1 : ((ℓ + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hl1_eq : ((ℓ + 1 + 1 : ℕ) : ℚ) = ((ℓ + 2 : ℕ) : ℚ) := by push_cast; ring
    rw [hl1_eq, pow_succ]
    apply mul_right_cancel₀ (mul_ne_zero hl1 hl2)
    have hL1 : ((ℓ + 1 : ℕ) : ℚ) * ((ℓ + 1 : ℕ) : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hl1
    have hL2 : ((ℓ + 2 : ℕ) : ℚ) * ((ℓ + 2 : ℕ) : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hl2
    simp only [div_eq_mul_inv]
    calc -(((ℓ + 2 : ℕ) : ℚ)⁻¹ * ((k - ℓ + 1 : ℕ) : ℚ) *
          (((-1 : ℚ) ^ ℓ * ((ℓ + 1 : ℕ) : ℚ)⁻¹) * ((Nat.choose (k + 1) ℓ : ℕ) : ℚ))) *
          (((ℓ + 1 : ℕ) : ℚ) * ((ℓ + 2 : ℕ) : ℚ))
      _ = -((-1 : ℚ) ^ ℓ * (((k - ℓ + 1 : ℕ) : ℚ) * ((Nat.choose (k + 1) ℓ : ℕ) : ℚ)) *
            (((ℓ + 1 : ℕ) : ℚ) * ((ℓ + 1 : ℕ) : ℚ)⁻¹) *
            (((ℓ + 2 : ℕ) : ℚ) * ((ℓ + 2 : ℕ) : ℚ)⁻¹)) := by ring
      _ = -((-1 : ℚ) ^ ℓ * (((ℓ + 1 : ℕ) : ℚ) * ((Nat.choose (k + 1) (ℓ + 1) : ℕ) : ℚ))) *
            (((ℓ + 2 : ℕ) : ℚ) * ((ℓ + 2 : ℕ) : ℚ)⁻¹) := by
            rw [hL1, hL2, ← hbinom]; ring
      _ = (-1 : ℚ) ^ ℓ * (-1) * ((ℓ + 2 : ℕ) : ℚ)⁻¹ *
            ((Nat.choose (k + 1) (ℓ + 1) : ℕ) : ℚ) *
            (((ℓ + 1 : ℕ) : ℚ) * ((ℓ + 2 : ℕ) : ℚ)) := by ring

/-- **Proposition 3.6 (second part)** (`\eqref{equ:T121withConj}`, `main.tex` lines 575--578):
Assuming Conjecture 3.5 (`T21Conjecture`), for odd $k$ and $\ell \le k$,
$$T_{\mathcal{A}}(\{1\}^\ell, 2, \{1\}^{k-\ell}) =
  \frac{(-1)^{\ell + k}}{2^{k - 1}(\ell + 1)} \binom{k + 1}{\ell} T_{\mathcal{A}}(1, k + 1).$$ -/
theorem finiteMultipleT_replicate_one_two_replicate_one_of_t21Conjecture
    (hconj : T21Conjecture) (k ℓ : ℕ) (hk : Odd k) (hℓ : ℓ ≤ k) :
    finiteMultipleT (List.replicate ℓ 1 ++ 2 :: List.replicate (k - ℓ) 1) =
      ((((-1 : ℚ) ^ (ℓ + k)) / (((2 : ℚ) ^ (k - 1)) * ((ℓ + 1 : ℕ) : ℚ))) *
        ((Nat.choose (k + 1) ℓ : ℕ) : ℚ)) •
        finiteMultipleT [1, k + 1] := by
  have hkpos : 1 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  rw [finiteMultipleT_replicate_one_two_replicate_one k ℓ hk hℓ, (hconj k hkpos).1, smul_smul]
  congr 1
  have hl1 : ((ℓ + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2k : ((2 : ℚ) ^ (k - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [pow_add]
  field_simp [hl1, h2k]

end SumFormulaAndApplications

end Papers.arxiv_2403_18075
