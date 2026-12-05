module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02727.MinimalityEncoding
import Papers.arxiv_2405_02727.Table4Certificates
import all Papers.arxiv_2405_02727.Defs
import Papers.arxiv_2405_02727.Table4OstCertificates

/-!
# Section 5.3: Table 4 Dictionary-Restricted Minimality and Table 3 Row 2 Counterexample

Formalizes the dictionary-restricted automaton minimality results of Section 5.3 (Table 4) and
the Table 3 Row 2 literal-range counterexample (`arxiv2.tex:797–799`) of Aaron Barnoff, Curtis
Bright, and Jeffrey Shallit, *"Using finite automata to compute the base-`b` representation of the
golden ratio and other quadratic irrationals"* (`arXiv:2405.02727v1`), under standard Lean axioms.

## Main declarations

* **Table 3 Row 2 Counterexample (`wal21DFAO` under literal `1 ≤ k ≤ c`)**:
  `wal21LiteralCounterexampleStep`, `wal21LiteralCounterexampleOutput`,
  `wal21LiteralCounterexampleDFAO`, `wal21LiteralCounterexampleBaseMap`,
  `wal21LiteralCounterexampleBaseRel`,
  `wal21LiteralCounterexampleDFAO_compliant_literal`,
  `not_isMinimalOstrowskiBaseDFAOLiteral_wal21DFAO`.
* **State-count monotonicity lemmas**:
  `exists_isCompliantMetallicDFAO_of_le`, `exists_isCompliantOstrowskiBaseDFAO_of_le`.
* **Table 4 dictionary-restricted minimality theorems**:
  `sd2DFAO_isMinimalMetallicDFAO`, `fd2PartialDFAO_isMinimalMetallicDFAO`,
  `wal21DFAO_isMinimalOstrowskiBaseDFAO`.
-/

public section

namespace Papers.arxiv_2405_02727

/-! ### Part 1: Fast Canonical Power-Word Verification Helpers -/

private theorem partialDFAO_eval_eq {α σ Δ : Type*} (M : PartialDFAO α σ Δ) (w : List α) :
    M.eval w = M.evalFrom (some M.start) w := rfl

private theorem matchesDictionary_canonPowerDict_of_compute_eq {α Q : Type*} {b : ℕ}
    (hb : 1 ≤ b) {M_ref : PartialDFAO α Q (Fin b)} {Q' : Type*}
    {M : PartialDFAO α Q' (Fin b)} (word : ℕ → List α) (digit : ℕ → ℕ)
    (hdig : ∀ n, digit n < b) (zero : α) (N : ℕ)
    (href : MatchesDictionary M_ref (canonPowerDict word hb digit hdig zero N))
    (h0 : M.compute [zero] = M_ref.compute [zero])
    (hpow : ∀ i < N, M.compute (word i) = M_ref.compute (word i)) :
    MatchesDictionary M (canonPowerDict word hb digit hdig zero N) := by
  intro entry hentry
  rw [canonPowerDict_def, List.mem_cons] at hentry
  rcases hentry with rfl | hentry
  · exact h0.trans (href ([zero], ⟨0, hb⟩) (by simp [canonPowerDict_def]))
  · rcases List.mem_map.mp hentry with ⟨i, hi, rfl⟩
    have hiN : i < N := List.mem_range.mp hi
    refine (hpow i hiN).trans (href (word i, ⟨digit i, hdig i⟩) ?_)
    simp only [canonPowerDict_def, List.mem_cons, List.mem_map]
    exact Or.inr ⟨i, List.mem_range.mpr hiN, rfl⟩

private theorem matchesDictionary_of_canonPowerDict_of_words {α Q : Type*} {b : ℕ}
    (hb : 1 ≤ b) {Q_ref : Type*} {M_ref : PartialDFAO α Q_ref (Fin b)}
    {M : PartialDFAO α Q (Fin b)} (word : ℕ → List α) (digit : ℕ → ℕ)
    (hdig : ∀ n, digit n < b) (zero : α) (N : ℕ)
    (href : MatchesDictionary M_ref (canonPowerDict word hb digit hdig zero N))
    (hM : MatchesDictionary M (canonPowerDict word hb digit hdig zero N))
    (words : List (List α × Fin b))
    (hlen : words.length = N + 1)
    (h0 : words[0]? = some ([zero], ⟨0, hb⟩) ∧ M_ref.compute [zero] = some ⟨0, hb⟩)
    (hstep : ∀ i : Fin N,
      words[i.val + 1]? = some (word i.val, (M_ref.compute (word i.val)).getD ⟨0, hb⟩) ∧
        (M_ref.compute (word i.val)).isSome = true) :
    MatchesDictionary M words := by
  intro entry hentry
  rcases List.getElem_of_mem hentry with ⟨idx, hidx, rfl⟩
  rcases idx with _ | i
  · have heq : words[0] = ([zero], ⟨0, hb⟩) := by
      have h' := h0.1
      rw [List.getElem?_eq_getElem hidx] at h'
      exact Option.some.inj h'
    rw [heq]
    exact hM ([zero], ⟨0, hb⟩) (by simp [canonPowerDict_def])
  · have hiN : i < N := by omega
    have hsi := hstep ⟨i, hiN⟩
    have heq : words[i + 1] = (word i, (M_ref.compute (word i)).getD ⟨0, hb⟩) := by
      have h' := hsi.1
      rw [List.getElem?_eq_getElem hidx] at h'
      exact Option.some.inj h'
    rw [heq]
    cases hmref : M_ref.compute (word i) with
    | none =>
      have hs := hsi.2
      rw [hmref] at hs; simp at hs
    | some dref =>
      have hrefi : M_ref.compute (word i) = some ⟨digit i, hdig i⟩ := by
        refine href (word i, ⟨digit i, hdig i⟩) ?_
        simp only [canonPowerDict_def, List.mem_cons, List.mem_map]
        exact Or.inr ⟨i, List.mem_range.mpr hiN, rfl⟩
      have hd : dref = ⟨digit i, hdig i⟩ := Option.some.inj (hmref.symm.trans hrefi)
      have hMi : M.compute (word i) = some ⟨digit i, hdig i⟩ := by
        refine hM (word i, ⟨digit i, hdig i⟩) ?_
        simp only [canonPowerDict_def, List.mem_cons, List.mem_map]
        exact Or.inr ⟨i, List.mem_range.mpr hiN, rfl⟩
      simpa [Option.getD_some, hd] using hMi

private def wal21EvalPair : List (Fin 3) → ℕ × ℕ × ℕ × ℕ
  | [] => (0, 0, 1, 2)
  | x :: w =>
    let (val, k, q0, q1) := wal21EvalPair w
    (val + x.val * q0, k + 1, q1, sqrtThreeSubOneDivTwoPartialQuotients (k + 2) * q1 + q0)

private theorem wal21EvalPair_spec (w : List (Fin 3)) :
    wal21EvalPair w =
      (ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients w,
        w.length,
        GenContFract.cfDen (fun j ↦ sqrtThreeSubOneDivTwoPartialQuotients (j + 1)) w.length,
        GenContFract.cfDen (fun j ↦ sqrtThreeSubOneDivTwoPartialQuotients (j + 1))
          (w.length + 1)) := by
  induction w with
  | nil =>
    have h1 : sqrtThreeSubOneDivTwoPartialQuotients 1 = 2 := rfl
    simp [wal21EvalPair, ostrowskiFinWordEval_eq, GenContFract.cfDen_zero,
      GenContFract.cfDen_one, h1]
  | cons x t ih =>
    simp only [wal21EvalPair, ih, ostrowskiFinWordEval_eq, List.map_cons, ostrowskiWordEval_cons,
      List.length_cons, List.length_map]
    refine Prod.ext (by ring) (Prod.ext rfl (Prod.ext rfl ?_))
    rw [GenContFract.cfDen_add_two]

private theorem cfDen_strictMono_of_two_le {d : ℕ → ℕ}
    (hd : ∀ i ≥ 1, 1 ≤ d i) (hd1 : 2 ≤ d 1) :
    StrictMono (GenContFract.cfDen (fun j ↦ d (j + 1))) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  cases k with
  | zero =>
    rw [GenContFract.cfDen_zero, GenContFract.cfDen_one]
    exact hd1
  | succ m =>
    rw [GenContFract.cfDen_add_two]
    have h1 : 1 ≤ d (m + 1 + 1) := hd (m + 1 + 1) (by omega)
    have h0 : 1 ≤ GenContFract.cfDen (fun j ↦ d (j + 1)) m :=
      GenContFract.one_le_cfDen (fun j ↦ hd (j + 1) (by omega)) m
    have hm : GenContFract.cfDen (fun j ↦ d (j + 1)) (m + 1) ≤
        d (m + 1 + 1) * GenContFract.cfDen (fun j ↦ d (j + 1)) (m + 1) :=
      Nat.le_mul_of_pos_left _ h1
    omega

private theorem cfDen_le_ostrowskiWordEval_of_isCanonical {d : ℕ → ℕ} {v : List ℕ}
    (hv : IsCanonicalOstrowskiWord d v) (hne : v ≠ []) :
    GenContFract.cfDen (fun j ↦ d (j + 1)) (v.length - 1) ≤ ostrowskiWordEval d v := by
  cases v with
  | nil => exact absurd rfl hne
  | cons a t =>
    have ha : a ≠ 0 := (isCanonicalOstrowskiWord_iff d (a :: t)).mp hv |>.2 (by simp)
    rw [ostrowskiWordEval_cons, List.length_cons, Nat.add_sub_cancel]
    have h1 : GenContFract.cfDen (fun j ↦ d (j + 1)) t.length ≤
        a * GenContFract.cfDen (fun j ↦ d (j + 1)) t.length :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha)
    omega

private theorem eq_wal21Word_of_canonical {w : List (Fin 3)} {n : ℕ}
    (hacc : w ∈ wal21OstBaseDFA.accepts)
    (hhead : ∀ h : w ≠ [], w.head h ≠ 0)
    (heval : (wal21EvalPair w).1 = n) :
    wal21Word n = w := by
  have hev : ostrowskiFinWordEval sqrtThreeSubOneDivTwoPartialQuotients w = n := by
    rw [wal21EvalPair_spec] at heval; exact heval
  have hval : IsValidOstrowskiWord sqrtThreeSubOneDivTwoPartialQuotients (w.map Fin.val) :=
    (isValidOstrowskiFinWord_iff _ w).mp ((wal21OstBaseDFA_accepts_iff w).mp hacc)
  have hcan1 : IsCanonicalOstrowskiWord sqrtThreeSubOneDivTwoPartialQuotients (w.map Fin.val) := by
    rw [isCanonicalOstrowskiWord_iff]
    refine ⟨hval, fun hm ↦ ?_⟩
    cases w with
    | nil => simp at hm
    | cons a t =>
      simp only [List.map_cons, List.head_cons]
      exact Fin.val_ne_zero_iff.mpr (hhead (by simp))
  have hcan2 : IsCanonicalOstrowskiWord sqrtThreeSubOneDivTwoPartialQuotients
      ((wal21Word n).map Fin.val) := isCanonicalOstrowskiWord_wal21Word n
  have hev2 : ostrowskiWordEval sqrtThreeSubOneDivTwoPartialQuotients ((wal21Word n).map Fin.val) =
      n := by
    rw [← ostrowskiFinWordEval_eq]; exact ostrowskiFinWordEval_wal21Word n
  have hev1 : ostrowskiWordEval sqrtThreeSubOneDivTwoPartialQuotients (w.map Fin.val) = n := by
    rw [← ostrowskiFinWordEval_eq]; exact hev
  have hhd : ∀ i ≥ 1, 1 ≤ sqrtThreeSubOneDivTwoPartialQuotients i := by
    intro i hi; rcases i with _ | m; · omega
    change 1 ≤ if m % 2 = 0 then 2 else 1; split_ifs <;> omega
  have hstrict := cfDen_strictMono_of_two_le hhd (by decide)
  have hlen : (w.map Fin.val).length = ((wal21Word n).map Fin.val).length := by
    rcases eq_or_ne (w.map Fin.val) [] with hw0 | hwne
    · have hw' : w = [] := List.map_eq_nil_iff.mp hw0
      subst hw'
      have hn0 : n = 0 := by simpa using hev1.symm
      subst hn0
      have h0 : wal21Word 0 = [] := by decide
      simp [h0]
    · have hn0 : 0 < n := by
        have := cfDen_le_ostrowskiWordEval_of_isCanonical hcan1 hwne
        have hpos := GenContFract.one_le_cfDen (fun j ↦ hhd (j + 1) (by omega))
          ((w.map Fin.val).length - 1)
        omega
      have hw2ne : (wal21Word n).map Fin.val ≠ [] := by
        intro h0
        rw [h0, ostrowskiWordEval_nil] at hev2
        omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := ostrowskiWordEval_lt_cfDen hval
        have h2 := cfDen_le_ostrowskiWordEval_of_isCanonical hcan2 hw2ne
        have h3 := hstrict.monotone (show (w.map Fin.val).length ≤
          ((wal21Word n).map Fin.val).length - 1 by omega)
        omega
      · have hval2 := ((isCanonicalOstrowskiWord_iff _ _).mp hcan2).1
        have h1 := ostrowskiWordEval_lt_cfDen hval2
        have h2 := cfDen_le_ostrowskiWordEval_of_isCanonical hcan1 hwne
        have h3 := hstrict.monotone (show ((wal21Word n).map Fin.val).length ≤
          (w.map Fin.val).length - 1 by omega)
        omega
  have hmap_eq : w.map Fin.val = (wal21Word n).map Fin.val := by
    have h1 := eq_ostrowskiWordAux_of_isValidOstrowskiWord hhd hval
    have h2 := eq_ostrowskiWordAux_of_isValidOstrowskiWord hhd
      ((isCanonicalOstrowskiWord_iff _ _).mp hcan2).1
    rw [hev1] at h1
    rw [hev2] at h2
    rw [h1, h2, hlen]
  exact ((List.map_injective_iff.mpr Fin.val_injective) hmap_eq).symm

private def wal21HeadNonzeroB : List (Fin 3) → Bool
  | [] => true
  | a :: _ => a != 0

private theorem wal21HeadNonzeroB_sound {w : List (Fin 3)}
    (h : wal21HeadNonzeroB w = true) : ∀ hne : w ≠ [], w.head hne ≠ 0 := by
  intro hne
  cases w with
  | nil => exact absurd rfl hne
  | cons a t => simpa [wal21HeadNonzeroB] using h

private def pellChainB : List (Fin 3) → Bool
  | [] | [_] => true
  | a :: b :: t => (a != 2 || b == 0) && pellChainB (b :: t)

private theorem pellChainB_sound {w : List (Fin 3)} (h : pellChainB w = true) :
    w.IsChain (fun a b ↦ a = 2 → b = 0) := by
  match w with
  | [] => exact List.IsChain.nil
  | [a] => exact List.IsChain.singleton a
  | a :: b :: t =>
    simp only [pellChainB, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    refine List.IsChain.cons_cons (fun ha2 ↦ h.1.resolve_left (not_not.mpr ha2))
      (pellChainB_sound h.2)

private def isCanonicalPellWordB (w : List (Fin 3)) : Bool :=
  (w.getLast? != some 2) &&
  pellChainB w &&
  match w with
  | [] => true
  | a :: _ => a != 0

private theorem isCanonicalPellWordB_sound {w : List (Fin 3)}
    (h : isCanonicalPellWordB w = true) : IsCanonicalPellWord w := by
  simp only [isCanonicalPellWordB, Bool.and_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨hlast, hchain⟩, hhead⟩
  refine ⟨⟨fun a ha h2 ↦ ?_, pellChainB_sound hchain⟩, fun hw ↦ ?_⟩
  · simp only [Option.mem_def] at ha
    rw [ha, h2] at hlast
    exact hlast rfl
  · cases w with
    | nil => exact absurd rfl hw
    | cons a t => simpa [bne_iff_ne] using hhead

private def zeckChainB : List (Fin 2) → Bool
  | [] | [_] => true
  | a :: b :: t => (!(a == 1 && b == 1)) && zeckChainB (b :: t)

private theorem zeckChainB_sound {w : List (Fin 2)} (h : zeckChainB w = true) :
    IsValidZeckWord w := by
  rw [isValidZeckWord_def]
  match w with
  | [] => exact List.IsChain.nil
  | [a] => exact List.IsChain.singleton a
  | a :: b :: t =>
    simp only [zeckChainB, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff] at h
    refine List.IsChain.cons_cons (fun ⟨ha, hb⟩ ↦ ?_) (zeckChainB_sound h.2)
    rcases h.1 with ha' | hb' <;> simp_all

private def isCanonicalZeckWordB (w : List (Fin 2)) : Bool :=
  zeckChainB w &&
  match w with
  | [] => true
  | a :: _ => a == 1

private theorem isCanonicalZeckWordB_sound {w : List (Fin 2)}
    (h : isCanonicalZeckWordB w = true) : IsCanonicalZeckWord w := by
  rw [isCanonicalZeckWord_def]
  simp only [isCanonicalZeckWordB, Bool.and_eq_true] at h
  refine ⟨zeckChainB_sound h.1, fun hw ↦ ?_⟩
  cases w with
  | nil => exact absurd rfl hw
  | cons a t => simpa [beq_iff_eq] using h.2

/-! ### Part 2: Table 3 Row 2 Counterexample (`wal21DFAO` under `1 ≤ k ≤ c`) -/

/-- Transition function of the 11-state literal-Range counterexample for `wal21`
(`arxiv2.tex:797–799`), featuring a non-start `0`-self-loop at state `5` (`B0`). -/
def wal21LiteralCounterexampleStep (q : Fin 11) (a : Fin 3) : Option (Fin 11) :=
  match q.val, a.val with
  | 0, 0 => some 0 | 0, 1 => some 2 | 0, 2 => some 3
  | 1, 0 => some 6 | 1, 1 => some 6 | 1, 2 => some 3
  | 2, 0 => some 5 | 2, 1 => some 7
  | 3, 0 => some 9
  | 4, 0 => some 8 | 4, 1 => some 7
  | 5, 0 => some 5 | 5, 1 => some 2 | 5, 2 => some 3
  | 6, 0 => some 1 | 6, 1 => some 7
  | 7, 0 => some 4
  | 8, 0 => some 10 | 8, 1 => some 10 | 8, 2 => some 3
  | 9, 0 => some 6 | 9, 1 => some 4 | 9, 2 => some 3
  | 10, 0 => some 1 | 10, 1 => some 7
  | _, _ => none

/-- Output function of `wal21LiteralCounterexampleDFAO`. -/
def wal21LiteralCounterexampleOutput (q : Fin 11) : Option (Fin 2) :=
  match q.val with
  | 0 | 2 | 3 | 6 => some 0
  | _ => some 1

/-- The 11-state DFAO satisfying `HasLeadingZeroLoop 0`, the literal printed Range of Table 3
Row 2 (`1 ≤ k ≤ c`), and all 28 entries of `wal21CanonPowerDict 27`. -/
def wal21LiteralCounterexampleDFAO : PartialDFAO (Fin 3) (Fin 11) (Fin 2) where
  step := wal21LiteralCounterexampleStep
  start := 0
  output := wal21LiteralCounterexampleOutput

/-- Base-state map `Fin 11 → Fin 6` sending state `5` (with a `0`-self-loop) to `B0 = 0`. -/
def wal21LiteralCounterexampleBaseMap : Fin 11 → Fin 6 :=
  ![0, 4, 1, 2, 5, 0, 5, 3, 4, 4, 5]

/-- State-base relation for `wal21LiteralCounterexampleDFAO`. -/
def wal21LiteralCounterexampleBaseRel (i : Fin 11) (s : Fin 6) : Prop :=
  wal21LiteralCounterexampleBaseMap i = s

private def wal21PowTwoOnlyWords : List (List (Fin 3)) := [
  [1],
  [1, 0],
  [1, 0, 1],
  [1, 0, 0, 0],
  [1, 0, 1, 1, 0],
  [1, 0, 0, 0, 1, 0],
  [1, 0, 2, 0, 0, 0, 1],
  [1, 0, 0, 1, 0, 1, 1, 0],
  [1, 0, 2, 0, 1, 1, 0, 1, 0],
  [1, 0, 0, 2, 0, 1, 0, 0, 0, 1],
  [1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0],
  [1, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 1],
  [1, 1, 0, 0, 2, 0, 2, 0, 1, 0, 2, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 1],
  [2, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0],
  [1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 1, 0, 1, 0, 0, 0],
  [2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 1, 1, 0],
  [1, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0],
  [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1],
  [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
  [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1],
  [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0],
  [2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 1, 1, 0],
  [1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 1],
  [1, 0, 0, 0, 0, 2, 0, 1, 1, 0, 1, 0, 0, 2, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 0],
  [1, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 2, 0, 1, 0, 1],
  [1, 0, 0, 1, 0, 1, 0, 2, 0, 2, 0, 1, 0, 2, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0]
]

private def checkWal21PowTwoWords : Bool :=
  (List.finRange 27).all fun i ↦
    let w := wal21PowTwoOnlyWords[i.val]!
    (wal21OstBaseDFA.eval w).any (fun s ↦ s == 0 || s == 1 || s == 5) &&
      wal21HeadNonzeroB w &&
      ((wal21EvalPair w).1 == 2 ^ i.val)

private theorem wal21PowTwoOnlyWords_eq (i : Fin 27) :
    wal21Word (2 ^ i.val) = wal21PowTwoOnlyWords[i.val]! := by
  have hchk : checkWal21PowTwoWords = true := by decide
  have hi := List.all_eq_true.mp hchk i (List.mem_finRange i)
  simp only [Bool.and_eq_true, beq_iff_eq] at hi
  rcases hi with ⟨⟨hacc, hhd⟩, hev⟩
  refine eq_wal21Word_of_canonical ?_ (wal21HeadNonzeroB_sound hhd) hev
  rw [PartialDFA.mem_accepts_iff]
  cases he : wal21OstBaseDFA.eval (wal21PowTwoOnlyWords[i.val]!) with
  | none => rw [he] at hacc; simp at hacc
  | some s =>
    rw [he] at hacc
    simp only [Option.any_some, Bool.or_eq_true, beq_iff_eq] at hacc
    exact ⟨s, (mem_accept_wal21OstBaseDFA s).mpr (by tauto), rfl⟩

private def checkOstrowskiBaseEncodingLiteral {c N M : ℕ} {Δ : Type*}
    (A : PartialDFAO (Fin (c + 1)) (Fin N) Δ)
    (B : PartialDFA (Fin (c + 1)) (Fin M))
    (bmap : Fin N → Fin M) : Bool :=
  (bmap A.start == B.start) &&
  (List.finRange N).all fun i ↦
    (List.finRange (c + 1)).all fun k ↦
      (if 1 ≤ k.val then A.step i k != some i else true) &&
      match A.step i k with
      | none => true
      | some j => B.step (bmap i) k == some (bmap j)

private theorem checkOstrowskiBaseEncodingLiteral_sound {c N M : ℕ} {Δ : Type*}
    {A : PartialDFAO (Fin (c + 1)) (Fin N) Δ}
    {B : PartialDFA (Fin (c + 1)) (Fin M)}
    {bmap : Fin N → Fin M} {bRel : Fin N → Fin M → Prop}
    (hb : ∀ i s, bRel i s ↔ bmap i = s)
    (hchk : checkOstrowskiBaseEncodingLiteral A B bmap = true) :
    SatisfiesOstrowskiBaseEncodingLiteral A B bRel := by
  rcases (Bool.and_eq_true _ _).mp hchk with ⟨hstart, hall⟩
  have hst : bmap A.start = B.start := beq_iff_eq.mp hstart
  have hcell : ∀ i k, (if 1 ≤ k.val then A.step i k != some i else true) = true ∧
      (match A.step i k with
        | none => true
        | some j => B.step (bmap i) k == some (bmap j)) = true := fun i k ↦
    (Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp (List.all_eq_true.mp hall i (List.mem_finRange i)) k
        (List.mem_finRange k))
  refine
    { no_start_nonzero_self_loop := fun k hk htrans ↦ by
        have h1 := (hcell A.start k).1
        rw [PartialDFAO.hasTrans_iff] at htrans
        simp [hk, htrans] at h1
      no_nonstart_self_loop := fun i _ k hk htrans ↦ by
        have h1 := (hcell i k).1
        rw [PartialDFAO.hasTrans_iff] at htrans
        simp [hk, htrans] at h1
      start_related := (hb A.start B.start).mpr hst
      at_most_one_base := fun i s t hne his hit ↦
        hne (((hb i s).mp his).symm.trans ((hb i t).mp hit))
      at_least_one_base := fun i ↦ ⟨bmap i, (hb i (bmap i)).mpr rfl⟩
      transition_compat := fun i j s t k hB ⟨his, hjt⟩ htrans ↦ by
        have h2 := (hcell i k).2
        rw [PartialDFAO.hasTrans_iff] at htrans
        rw [htrans] at h2
        have heq := beq_iff_eq.mp h2
        rw [(hb i s).mp his, (hb j t).mp hjt] at heq
        exact hB heq }

/-- The 11-state `wal21LiteralCounterexampleDFAO` is compliant with `wal21OstBaseDFA` and
`wal21CanonPowerDict 27` under the literal printed Range of Table 3 Row 2 (`1 ≤ k ≤ c`), and has a
non-start `0`-self-loop at state `5` mapped to `B0 = 0`. -/
theorem wal21LiteralCounterexampleDFAO_compliant_literal :
    IsCompliantOstrowskiBaseDFAOLiteral wal21LiteralCounterexampleDFAO wal21OstBaseDFA
      (wal21CanonPowerDict 27) := by
  refine ⟨by decide, ⟨wal21LiteralCounterexampleBaseRel,
    checkOstrowskiBaseEncodingLiteral_sound (fun _ _ ↦ Iff.rfl) (by decide)⟩, ?_⟩
  rw [wal21CanonPowerDict_def]
  refine matchesDictionary_canonPowerDict_of_compute_eq (by decide)
    (M_ref := wal21DFAO) (M := wal21LiteralCounterexampleDFAO)
    (fun i ↦ wal21Word (2 ^ i)) (baseBDigit 2 ((Real.sqrt 3 - 1) / 2))
    (baseBDigit_lt (by decide) ((Real.sqrt 3 - 1) / 2)) 0 27
    (by simpa [wal21CanonPowerDict_def] using (wal21DFAO_compliant_canonPowerDict 27).2.2)
    (by decide) fun i hi ↦ ?_
  have hce : (List.finRange 27).all (fun j ↦
      let w := wal21PowTwoOnlyWords[j.val]!
      wal21LiteralCounterexampleDFAO.compute w == wal21DFAO.compute w) = true := by decide
  have hmem := beq_iff_eq.mp (List.all_eq_true.mp hce ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩))
  simpa [wal21PowTwoOnlyWords_eq ⟨i, hi⟩] using hmem

/-- `wal21DFAO` is NOT minimal under the literal printed Range of Table 3 Row 2 (`1 ≤ k ≤ c`),
since the 11-state `wal21LiteralCounterexampleDFAO` is compliant for `wal21CanonPowerDict 27`. -/
theorem not_isMinimalOstrowskiBaseDFAOLiteral_wal21DFAO :
    ¬ IsMinimalOstrowskiBaseDFAOLiteral wal21DFAO wal21OstBaseDFA (wal21CanonPowerDict 27) := by
  intro ⟨_, hmin⟩
  exact hmin 11 (by simp) ⟨wal21LiteralCounterexampleDFAO,
    wal21LiteralCounterexampleDFAO_compliant_literal⟩

/-! ### Part 3: State-Count Monotonicity Lemmas -/

private def embedPartialDFAO {α Δ : Type*} {n m : ℕ} (hnm : n ≤ m)
    (M : PartialDFAO α (Fin n) Δ) : PartialDFAO α (Fin m) Δ where
  step q a :=
    if hq : q.val < n then (M.step ⟨q.val, hq⟩ a).map (Fin.castLE hnm) else none
  start := Fin.castLE hnm M.start
  output q := if hq : q.val < n then M.output ⟨q.val, hq⟩ else none

private theorem embedPartialDFAO_evalFrom {α Δ : Type*} {n m : ℕ} (hnm : n ≤ m)
    (M : PartialDFAO α (Fin n) Δ) (s0 : Option (Fin n)) (w : List α) :
    (embedPartialDFAO hnm M).evalFrom (s0.map (Fin.castLE hnm)) w =
      (M.evalFrom s0 w).map (Fin.castLE hnm) := by
  induction w generalizing s0 with
  | nil => rfl
  | cons a rest ih =>
    cases s0 with
    | none => simp [PartialDFAO.evalFrom_none]
    | some q =>
      simp only [Option.map_some, PartialDFAO.evalFrom_some_cons]
      have hstep : (embedPartialDFAO hnm M).step (Fin.castLE hnm q) a =
          (M.step q a).map (Fin.castLE hnm) := by
        simp [embedPartialDFAO, q.isLt]
      rw [hstep]
      exact ih (M.step q a)

private theorem embedPartialDFAO_compute {α Δ : Type*} {n m : ℕ} (hnm : n ≤ m)
    (M : PartialDFAO α (Fin n) Δ) (w : List α) :
    (embedPartialDFAO hnm M).compute w = M.compute w := by
  have hev : (embedPartialDFAO hnm M).eval w = (M.eval w).map (Fin.castLE hnm) := by
    rw [partialDFAO_eval_eq, partialDFAO_eval_eq]
    exact embedPartialDFAO_evalFrom hnm M (some M.start) w
  rw [PartialDFAO.compute_def, PartialDFAO.compute_def, hev]
  cases M.eval w with
  | none => rfl
  | some q => simp [embedPartialDFAO, q.isLt]

/-- State-count monotonicity for metallic-mean DFAOs: adding isolated dummy states with
`step = none` and `output = none` preserves compliance. -/
theorem exists_isCompliantMetallicDFAO_of_le {d₁ n m : ℕ} {Δ : Type*}
    {dict : List (List (Fin (d₁ + 1)) × Δ)} (hnm : n ≤ m)
    (h : ∃ M : PartialDFAO (Fin (d₁ + 1)) (Fin n) Δ, IsCompliantMetallicDFAO M dict) :
    ∃ M : PartialDFAO (Fin (d₁ + 1)) (Fin m) Δ, IsCompliantMetallicDFAO M dict := by
  rcases h with ⟨M, hloop, hsat, hdict⟩
  refine ⟨embedPartialDFAO hnm M, ?_, ?_, ?_⟩
  · rw [PartialDFAO.hasLeadingZeroLoop_iff] at hloop ⊢
    simp [embedPartialDFAO, M.start.isLt, hloop]
  · refine ⟨fun i hi ↦ ?_, fun i j k hij l hl h1 h2 ↦ ?_⟩
    · rw [PartialDFAO.hasTrans_iff] at hi
      simp only [embedPartialDFAO] at hi
      split_ifs at hi with hq
      rcases Option.map_eq_some_iff.mp hi with ⟨r, hr, hr_eq⟩
      have hri : r = ⟨i.val, hq⟩ := Fin.ext (by simpa using congrArg Fin.val hr_eq)
      exact hsat.1 r (by simpa [hri] using hr)
    · rw [PartialDFAO.hasTrans_iff] at h1 h2
      simp only [embedPartialDFAO] at h1 h2
      split_ifs at h2 with hj
      rcases Option.map_eq_some_iff.mp h2 with ⟨k', hk', _⟩
      split_ifs at h1 with hi
      rcases Option.map_eq_some_iff.mp h1 with ⟨j', hj', hj_eq⟩
      have hj_eq' : j' = ⟨j.val, hj⟩ := Fin.ext (by simpa using congrArg Fin.val hj_eq)
      have hne : (⟨i.val, hi⟩ : Fin n) ≠ j' := fun heq ↦
        hij (Fin.ext (by simpa [hj_eq'] using congrArg Fin.val heq))
      exact hsat.2 ⟨i.val, hi⟩ j' k' hne l hl hj' (hj_eq' ▸ hk')
  · intro entry hentry
    rw [embedPartialDFAO_compute hnm M entry.1]
    exact hdict entry hentry

/-- State-count monotonicity for Ostrowski-base DFAOs: adding isolated dummy states mapped to
`B.start` preserves compliance. -/
theorem exists_isCompliantOstrowskiBaseDFAO_of_le {c n m : ℕ} {S Δ : Type*}
    {B : PartialDFA (Fin (c + 1)) S} {dict : List (List (Fin (c + 1)) × Δ)} (hnm : n ≤ m)
    (h : ∃ M : PartialDFAO (Fin (c + 1)) (Fin n) Δ, IsCompliantOstrowskiBaseDFAO M B dict) :
    ∃ M : PartialDFAO (Fin (c + 1)) (Fin m) Δ, IsCompliantOstrowskiBaseDFAO M B dict := by
  rcases h with ⟨M, hloop, ⟨bRel, hb⟩, hdict⟩
  let bRel' : Fin m → S → Prop := fun q s ↦
    if hq : q.val < n then bRel ⟨q.val, hq⟩ s else s = B.start
  refine ⟨embedPartialDFAO hnm M, ?_, ⟨bRel', ?_⟩, ?_⟩
  · rw [PartialDFAO.hasLeadingZeroLoop_iff] at hloop ⊢
    simp [embedPartialDFAO, M.start.isLt, hloop]
  · refine
      { no_start_nonzero_self_loop := fun k hk htrans ↦ by
          rw [PartialDFAO.hasTrans_iff] at htrans
          simp only [embedPartialDFAO] at htrans
          split_ifs at htrans with hst
          rcases Option.map_eq_some_iff.mp htrans with ⟨r, hr, hr_eq⟩
          have hrm : r = M.start := Fin.ext (by simpa using congrArg Fin.val hr_eq)
          rw [hrm] at hr
          exact hb.no_start_nonzero_self_loop k hk (by simpa [M.start.isLt] using hr)
        no_nonstart_self_loop := fun i hi k htrans ↦ by
          rw [PartialDFAO.hasTrans_iff] at htrans
          simp only [embedPartialDFAO] at htrans
          split_ifs at htrans with hqi
          rcases Option.map_eq_some_iff.mp htrans with ⟨r, hr, hr_eq⟩
          have hri : r = ⟨i.val, hqi⟩ := Fin.ext (by simpa using congrArg Fin.val hr_eq)
          have hne : r ≠ M.start := fun heq ↦
            hi (Fin.ext (by simpa [embedPartialDFAO, hri] using congrArg Fin.val heq))
          exact hb.no_nonstart_self_loop r hne k (hri ▸ hr)
        start_related := by
          simpa [bRel', embedPartialDFAO, M.start.isLt] using hb.start_related
        at_most_one_base := fun i s t hne his hit ↦ by
          dsimp [bRel'] at his hit
          split_ifs at his hit with hqi
          · exact hb.at_most_one_base ⟨i.val, hqi⟩ s t hne his hit
          · exact hne (his.trans hit.symm)
        at_least_one_base := fun i ↦ by
          dsimp [bRel']
          split_ifs with hqi
          · exact hb.at_least_one_base ⟨i.val, hqi⟩
          · exact ⟨B.start, rfl⟩
        transition_compat := fun i j s t k hB ⟨his, hjt⟩ htrans ↦ by
          rw [PartialDFAO.hasTrans_iff] at htrans
          simp only [embedPartialDFAO] at htrans
          split_ifs at htrans with hqi
          rcases Option.map_eq_some_iff.mp htrans with ⟨r, hr, hr_eq⟩
          have hj_lt : j.val < n := by
            have := congrArg Fin.val hr_eq
            simp only [Fin.val_castLE] at this
            omega
          have hre : r = ⟨j.val, hj_lt⟩ := Fin.ext (by simpa using congrArg Fin.val hr_eq)
          dsimp [bRel'] at his hjt
          split_ifs at his hjt
          exact hb.transition_compat ⟨i.val, hqi⟩ r s t k hB ⟨his, hre ▸ hjt⟩ hr }
  · intro entry hentry
    rw [embedPartialDFAO_compute hnm M entry.1]
    exact hdict entry hentry

private theorem isMinimalMetallicDFAO_of_not_exists_pred {d₁ N : ℕ} {Q Δ : Type*} [Fintype Q]
    (hcard : Fintype.card Q = N + 1)
    {M : PartialDFAO (Fin (d₁ + 1)) Q Δ}
    {dict : List (List (Fin (d₁ + 1)) × Δ)}
    (hcomp : IsCompliantMetallicDFAO M dict)
    (hrefute : ¬ ∃ M' : PartialDFAO (Fin (d₁ + 1)) (Fin N) Δ,
      IsCompliantMetallicDFAO M' dict) :
    IsMinimalMetallicDFAO M dict := by
  refine ⟨hcomp, fun n hn hex ↦ ?_⟩
  rw [hcard] at hn
  exact hrefute (exists_isCompliantMetallicDFAO_of_le (Nat.lt_succ_iff.mp hn) hex)

private theorem isMinimalOstrowskiBaseDFAO_of_not_exists_pred {c N : ℕ} {Q S Δ : Type*}
    [Fintype Q] (hcard : Fintype.card Q = N + 1)
    {M : PartialDFAO (Fin (c + 1)) Q Δ} {B : PartialDFA (Fin (c + 1)) S}
    {dict : List (List (Fin (c + 1)) × Δ)}
    (hcomp : IsCompliantOstrowskiBaseDFAO M B dict)
    (hrefute : ¬ ∃ M' : PartialDFAO (Fin (c + 1)) (Fin N) Δ,
      IsCompliantOstrowskiBaseDFAO M' B dict) :
    IsMinimalOstrowskiBaseDFAO M B dict := by
  refine ⟨hcomp, fun n hn hex ↦ ?_⟩
  rw [hcard] at hn
  exact hrefute (exists_isCompliantOstrowskiBaseDFAO_of_le (Nat.lt_succ_iff.mp hn) hex)

/-! ### Part 5: Table 4 Dictionary-Restricted Minimality Theorems -/

/-- Table 4 Row 3 (`sd2DFAO`, 6 states): `sd2DFAO` is minimal among all compliant metallic-mean
DFAOs matching the canonical prefix dictionary `sd2CanonPowerDict 29` (`[0]` and `pellWord (2^i)`
for `0 ≤ i < 29`). -/
theorem sd2DFAO_isMinimalMetallicDFAO :
    IsMinimalMetallicDFAO sd2DFAO (sd2CanonPowerDict 29) := by
  refine isMinimalMetallicDFAO_of_not_exists_pred (N := 5) (by decide)
    (sd2DFAO_compliant_canonPowerDict 29) ?_
  rintro ⟨M, hloop, hsat, hdict⟩
  have hchk : (List.finRange 29).all (fun j ↦
      match sd2PowerWords[j.val + 1]? with
      | none => false
      | some (w, d) =>
        isCanonicalPellWordB w && (pellWordEval w == 2 ^ j.val) &&
          (sd2DFAO.compute w == some d)) = true := by decide
  have hwords : MatchesDictionary M sd2PowerWords := by
    refine matchesDictionary_of_canonPowerDict_of_words (by decide)
      (M_ref := sd2DFAO) (M := M) (fun i ↦ pellWord (2 ^ i))
      (baseBDigit 2 (Real.sqrt 2)) (baseBDigit_lt (by decide) (Real.sqrt 2)) 0 29 ?_ ?_
      sd2PowerWords (by decide) ⟨by decide, by decide⟩ fun i ↦ ?_
    · rw [← sd2CanonPowerDict_def]; exact (sd2DFAO_compliant_canonPowerDict 29).2.2
    · rw [← sd2CanonPowerDict_def]; exact hdict
    · have hi := List.all_eq_true.mp hchk i (List.mem_finRange i)
      cases hget : sd2PowerWords[i.val + 1]? with
      | none => rw [hget] at hi; simp at hi
      | some entry =>
        rcases entry with ⟨w, d⟩
        rw [hget] at hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hi
        rcases hi with ⟨⟨hcan, hev⟩, hcomp⟩
        have hw : pellWord (2 ^ i.val) = w := by
          rw [← hev]
          exact (eq_pellWord_of_isCanonicalPellWord (isCanonicalPellWordB_sound hcan)).symm
        rw [hw, hcomp]
        exact ⟨rfl, rfl⟩
  exact sd2PowerWords_not_compliant ⟨M, hloop, hsat, hwords⟩

/-- Table 4 Row 1 (`fd2PartialDFAO`, 8 states): `fd2PartialDFAO` is minimal among all compliant
metallic-mean DFAOs matching `fd2CanonPowerDict 54` (`[0]` and `zeckWord (2^i)` for
`0 ≤ i < 54`). -/
theorem fd2PartialDFAO_isMinimalMetallicDFAO :
    IsMinimalMetallicDFAO fd2PartialDFAO (fd2CanonPowerDict 54) := by
  refine isMinimalMetallicDFAO_of_not_exists_pred (N := 7) (by decide)
    (fd2PartialDFAO_compliant_canonPowerDict 54) ?_
  rintro ⟨M, hloop, hsat, hdict⟩
  have hchk : (List.finRange 54).all (fun j ↦
      match fd2PowerWords[j.val + 1]? with
      | none => false
      | some (w, d) =>
        isCanonicalZeckWordB w && (zeckWordEval w == 2 ^ j.val) &&
          (fd2PartialDFAO.compute w == some d)) = true := by decide
  have hwords : MatchesDictionary M fd2PowerWords := by
    refine matchesDictionary_of_canonPowerDict_of_words (by decide)
      (M_ref := fd2PartialDFAO) (M := M) (fun i ↦ zeckWord (2 ^ i))
      (baseBDigit 2 Real.goldenRatio) (baseBDigit_lt (by decide) Real.goldenRatio) 0 54 ?_ ?_
      fd2PowerWords (by decide) ⟨by decide, by decide⟩ fun i ↦ ?_
    · rw [← fd2CanonPowerDict_def]; exact (fd2PartialDFAO_compliant_canonPowerDict 54).2.2
    · rw [← fd2CanonPowerDict_def]; exact hdict
    · have hi := List.all_eq_true.mp hchk i (List.mem_finRange i)
      cases hget : fd2PowerWords[i.val + 1]? with
      | none => rw [hget] at hi; simp at hi
      | some entry =>
        rcases entry with ⟨w, d⟩
        rw [hget] at hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hi
        rcases hi with ⟨⟨hcan, hev⟩, hcomp⟩
        have hw : zeckWord (2 ^ i.val) = w := by
          rw [← hev]
          exact (eq_zeckWord_of_isCanonicalZeckWord (isCanonicalZeckWordB_sound hcan)).symm
        rw [hw, hcomp]
        exact ⟨rfl, rfl⟩
  exact fd2PowerWords_not_compliant ⟨M, hloop, hsat, hwords⟩

/-- Table 4 Row 6 (`wal21DFAO`, 12 states): `wal21DFAO` is minimal among all compliant
Ostrowski-base DFAOs for `wal21OstBaseDFA` matching `wal21CanonPowerDict 27` (`[0]` and
`wal21Word (2^i)` for `0 ≤ i < 27`), under the repaired Table 3 range `0 ≤ k ≤ c`. -/
theorem wal21DFAO_isMinimalOstrowskiBaseDFAO :
    IsMinimalOstrowskiBaseDFAO wal21DFAO wal21OstBaseDFA (wal21CanonPowerDict 27) := by
  refine isMinimalOstrowskiBaseDFAO_of_not_exists_pred (N := 11) (by decide)
    (wal21DFAO_compliant_canonPowerDict 27) ?_
  rintro ⟨M, hloop, hb, hdict⟩
  have hchk : (List.finRange 27).all (fun j ↦
      match wal21PowerWords[j.val + 1]?, wal21PowTwoOnlyWords[j.val]? with
      | some (w, d), some w' => (w == w') && (wal21DFAO.compute w' == some d)
      | _, _ => false) = true := by decide
  have hwords : MatchesDictionary M wal21PowerWords := by
    refine matchesDictionary_of_canonPowerDict_of_words (by decide)
      (M_ref := wal21DFAO) (M := M) (fun i ↦ wal21Word (2 ^ i))
      (baseBDigit 2 ((Real.sqrt 3 - 1) / 2))
      (baseBDigit_lt (by decide) ((Real.sqrt 3 - 1) / 2)) 0 27 ?_ ?_
      wal21PowerWords (by decide) ⟨by decide, by decide⟩ fun i ↦ ?_
    · rw [← wal21CanonPowerDict_def]; exact (wal21DFAO_compliant_canonPowerDict 27).2.2
    · rw [← wal21CanonPowerDict_def]; exact hdict
    · have hi := List.all_eq_true.mp hchk i (List.mem_finRange i)
      cases hget : wal21PowerWords[i.val + 1]? with
      | none => rw [hget] at hi; simp at hi
      | some entry =>
        rcases entry with ⟨w, d⟩
        cases hpow : wal21PowTwoOnlyWords[i.val]? with
        | none => rw [hget, hpow] at hi; simp at hi
        | some w' =>
          rw [hget, hpow] at hi
          simp only [Bool.and_eq_true, beq_iff_eq] at hi
          rcases hi with ⟨rfl, hcomp⟩
          have hw_eq : wal21Word (2 ^ i.val) = w := by
            have hbang : wal21PowTwoOnlyWords[i.val]! = w := by
              rw [List.getElem!_eq_getElem?_getD, hpow]; rfl
            exact (wal21PowTwoOnlyWords_eq i).trans hbang
          rw [hw_eq, hcomp]
          exact ⟨rfl, rfl⟩
  exact wal21PowerWords_not_compliant wal21OstBaseDFA rfl (by decide) ⟨M, hloop, hb, hwords⟩

end Papers.arxiv_2405_02727
