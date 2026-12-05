module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Schnoebelen, Isa Vialard, "On the
   piecewise complexity of words", arXiv:2412.16560, https://arxiv.org/abs/2412.16560. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16560.BinaryMaxLength
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith

/-!
# Exponential-Notation Reduction for Binary Words

Pure three-stage reduction underlying the Section 5.3 theorem of Philippe Schnoebelen and Isa
Vialard, "On the piecewise complexity of words" (`arXiv:2412.16560`).

Given a binary word in exponential notation `u = a₁^{n₁} a₂^{n₂} ⋯ a_k^{n_k}`:
1. `mergeRuns`: drop zero-length runs and merge consecutive runs with equal letters into an
   alternating positive sequence.
2. `cancelPairs`: stack-based removal of adjacent pairs of isolated letters via Lemma
   `lem-h-binary-u11v`, incrementing the minimality index counter by `1` per pair.
3. `elimInteriorOnes`: single-pass elimination of remaining interior isolated letters via Lemma
   `lem-h-binary-un1mv`, replacing each `x, 1, z` (`x, z ≥ 2`) with `x + 1, z + 1`.
4. `evalReducedRho`: closed-form evaluation via Lemma `lem-h-binary-ni>=2`.

## Main definitions

* `ExpBinaryWord`, `decodeExpBinary`, `expBinaryBitSize`: exponential notation, decoded word, and
  input bit-size `∑_{i=1}^k (1 + ⌊log₂ nᵢ⌋)`.
* `mergeRuns`, `cancelPairs`, `elimInteriorOnes`, `evalReducedRho`, `rhoFast`, `hFast`.

## Main results

* `rhoFast_eq_minimalityIndex`: `rhoFast runs = ρ(decodeExpBinary runs)`.
* `hFast_eq_piecewiseComplexity`: `hFast runs = h(decodeExpBinary runs)`.
-/

public section

namespace Papers.arxiv_2412_16560

/-- A binary word in exponential notation `a₁^{n₁} a₂^{n₂} ⋯ a_k^{n_k}` as a list of `(letter, exp)`
pairs. -/
abbrev ExpBinaryWord := List (Bool × ℕ)

/-- Decode an exponential-notation binary word into a `List Bool`. -/
@[expose] def decodeExpBinary (runs : ExpBinaryWord) : List Bool :=
  runs.flatMap fun p ↦ List.replicate p.2 p.1

theorem decodeExpBinary_nil : decodeExpBinary [] = [] := by rfl

theorem decodeExpBinary_cons (a : Bool) (n : ℕ) (rest : ExpBinaryWord) :
    decodeExpBinary ((a, n) :: rest) = List.replicate n a ++ decodeExpBinary rest := by rfl

theorem decodeExpBinary_append (r₁ r₂ : ExpBinaryWord) :
    decodeExpBinary (r₁ ++ r₂) = decodeExpBinary r₁ ++ decodeExpBinary r₂ := by
  simp [decodeExpBinary]

/-- Bit-size of an exponential-notation binary word: `∑_{i=1}^k (1 + ⌊log₂ nᵢ⌋)`. -/
def expBinaryBitSize (runs : ExpBinaryWord) : ℕ :=
  (runs.map fun p ↦ 1 + Nat.log 2 p.2).sum

theorem expBinaryBitSize_nil : expBinaryBitSize [] = 0 := by rfl

theorem expBinaryBitSize_cons (a : Bool) (n : ℕ) (rest : ExpBinaryWord) :
    expBinaryBitSize ((a, n) :: rest) = 1 + Nat.log 2 n + expBinaryBitSize rest := by
  simp [expBinaryBitSize]

theorem length_le_expBinaryBitSize (runs : ExpBinaryWord) :
    runs.length ≤ expBinaryBitSize runs := by
  induction runs with
  | nil => simp [expBinaryBitSize]
  | cons p rest ih =>
    rcases p with ⟨a, n⟩
    rw [List.length_cons, expBinaryBitSize_cons]
    omega

/-- Merge consecutive same-letter runs and drop zero-length runs, returning a normalized
alternating list of positive runs `(a, n)` (`n ≥ 1`). -/
@[expose] def mergeRuns : ExpBinaryWord → ExpBinaryWord
  | [] => []
  | (a, n) :: rest =>
    if n = 0 then mergeRuns rest
    else
      match mergeRuns rest with
      | [] => [(a, n)]
      | (b, m) :: tl =>
        if a = b then (a, n + m) :: tl
        else (a, n) :: (b, m) :: tl

theorem mergeRuns_nil : mergeRuns [] = [] := by rfl

theorem mergeRuns_cons (a : Bool) (n : ℕ) (rest : ExpBinaryWord) :
    mergeRuns ((a, n) :: rest) =
      if n = 0 then mergeRuns rest
      else
        match mergeRuns rest with
        | [] => [(a, n)]
        | (b, m) :: tl =>
          if a = b then (a, n + m) :: tl
          else (a, n) :: (b, m) :: tl := by rfl

theorem decodeExpBinary_mergeRuns (runs : ExpBinaryWord) :
    decodeExpBinary (mergeRuns runs) = decodeExpBinary runs := by
  induction runs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, n⟩
    simp only [mergeRuns]
    split_ifs with hn
    · subst hn
      rw [decodeExpBinary_cons, List.replicate_zero, List.nil_append, ih]
    · cases h : mergeRuns rest with
      | nil =>
        rw [h] at ih
        rw [decodeExpBinary_cons, decodeExpBinary_cons, ih]
      | cons q tl =>
        rcases q with ⟨b, m⟩
        rw [h] at ih
        dsimp only
        split_ifs with hab
        · subst hab
          simp only [decodeExpBinary_cons] at ih ⊢
          rw [← ih, List.replicate_add, List.append_assoc]
        · simp only [decodeExpBinary_cons] at ih ⊢
          rw [ih]

/-- Predicate: every entry in a run-length list is strictly positive (`≥ 1`). -/
@[expose] def AllPosRuns (ns : List ℕ) : Prop :=
  ∀ n ∈ ns, 1 ≤ n

/-- Predicate: a normalized alternating run list has all positive lengths and alternating letters.
-/
@[expose] def IsAltPosRuns : ExpBinaryWord → Prop
  | [] => True
  | (_, n) :: [] => 1 ≤ n
  | (a, n) :: (b, m) :: rest => 1 ≤ n ∧ a ≠ b ∧ IsAltPosRuns ((b, m) :: rest)

theorem isAltPosRuns_mergeRuns (runs : ExpBinaryWord) : IsAltPosRuns (mergeRuns runs) := by
  induction runs with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨a, n⟩
    simp only [mergeRuns]
    split_ifs with hn
    · exact ih
    · cases h : mergeRuns rest with
      | nil => simp only [IsAltPosRuns]; omega
      | cons q tl =>
        rcases q with ⟨b, m⟩
        rw [h] at ih
        dsimp only
        split_ifs with hab
        · cases tl with
          | nil => simp only [IsAltPosRuns] at ih ⊢; omega
          | cons r tl' =>
            rcases r with ⟨c, l⟩
            rcases ih with ⟨hm, hbc, htl⟩
            exact ⟨by omega, hab ▸ hbc, htl⟩
        · exact ⟨by omega, hab, ih⟩

theorem decodeExpBinary_eq_altBlocks :
    ∀ (xs : ExpBinaryWord), IsAltPosRuns xs →
      match xs with
      | [] => decodeExpBinary xs = []
      | (a, _) :: _ => decodeExpBinary xs = altBlocks a (xs.map Prod.snd) := by
  intro xs hxs
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, n⟩
    cases rest with
    | nil => simp [decodeExpBinary, altBlocks_cons, altBlocks_nil]
    | cons q tl =>
      rcases q with ⟨b, m⟩
      rcases hxs with ⟨_, hab, hrest⟩
      have hba : b = !a := by cases a <;> cases b <;> simp_all
      have ih' := ih hrest
      dsimp only at ih' ⊢
      rw [decodeExpBinary_cons, List.map_cons, altBlocks_cons, ih', hba]

theorem allPosRuns_map_snd_of_isAltPosRuns :
    ∀ {xs : ExpBinaryWord}, IsAltPosRuns xs → AllPosRuns (xs.map Prod.snd) := by
  intro xs hxs
  induction xs with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    rcases p with ⟨a, n⟩
    cases rest with
    | nil =>
      intro x hx
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx; exact hxs
    | cons q tl =>
      rcases q with ⟨b, m⟩
      rcases hxs with ⟨hn, _, hrest⟩
      intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hn
      · exact ih hrest x (by simpa using hx')

/-- Predicate: no two consecutive entries of `ns` are both `1`. -/
@[expose] def NoAdjOnesRuns : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ¬(a = 1 ∧ b = 1) ∧ NoAdjOnesRuns (b :: rest)

private theorem noAdjOnesRuns_reverse :
    ∀ {ns : List ℕ}, NoAdjOnesRuns ns → NoAdjOnesRuns ns.reverse := by
  have hcons : ∀ {l : List ℕ} {x : ℕ}, NoAdjOnesRuns l →
      (match l.getLast? with | some y => ¬(y = 1 ∧ x = 1) | none => True) →
      NoAdjOnesRuns (l ++ [x]) := by
    intro l
    induction l with
    | nil => intro _ _ _; trivial
    | cons a tl ih =>
      intro x hno hlast
      cases tl with
      | nil => exact ⟨by simpa using hlast, trivial⟩
      | cons b tl' =>
        rcases hno with ⟨hab, hrest⟩
        exact ⟨hab, ih hrest (by simpa using hlast)⟩
  intro ns hns
  induction ns with
  | nil => trivial
  | cons a tl ih =>
    cases tl with
    | nil => trivial
    | cons b tl' =>
      rcases hns with ⟨hab, hrest⟩
      rw [List.reverse_cons]
      refine hcons (ih hrest) ?_
      have hlast : (b :: tl').reverse.getLast? = some b := by simp
      rw [hlast]
      exact fun ⟨hb, ha⟩ ↦ hab ⟨ha, hb⟩

/-- Stage 1: stack-based left-to-right cancellation of adjacent `(1, 1)` pairs.
Returns `(canceledCount, remainingBlocks)`. -/
@[expose] def cancelPairsAux (stk : List ℕ) (cnt : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (cnt, stk.reverse)
  | x :: rest =>
    match stk with
    | 1 :: stk' =>
      if x = 1 then cancelPairsAux stk' (cnt + 1) rest
      else cancelPairsAux (x :: 1 :: stk') cnt rest
    | _ => cancelPairsAux (x :: stk) cnt rest

/-- Cancel all adjacent pairs of isolated letters in a positive block-length list. -/
@[expose] def cancelPairs (ns : List ℕ) : ℕ × List ℕ :=
  cancelPairsAux [] 0 ns

theorem cancelPairsAux_nil (stk : List ℕ) (cnt : ℕ) :
    cancelPairsAux stk cnt [] = (cnt, stk.reverse) := by rfl

theorem cancelPairsAux_nil_cons (cnt x : ℕ) (rest : List ℕ) :
    cancelPairsAux [] cnt (x :: rest) = cancelPairsAux [x] cnt rest := by rfl

theorem cancelPairsAux_one_cons (stk : List ℕ) (cnt x : ℕ) (rest : List ℕ) :
    cancelPairsAux (1 :: stk) cnt (x :: rest) =
      if x = 1 then cancelPairsAux stk (cnt + 1) rest
      else cancelPairsAux (x :: 1 :: stk) cnt rest := by rfl

theorem cancelPairsAux_ne_one_cons {s : ℕ} (hs : s ≠ 1) (stk : List ℕ) (cnt x : ℕ)
    (rest : List ℕ) :
    cancelPairsAux (s :: stk) cnt (x :: rest) = cancelPairsAux (x :: s :: stk) cnt rest := by
  cases s with
  | zero => rfl
  | succ s' =>
    cases s' with
    | zero => exact absurd rfl hs
    | succ s'' => rfl

private theorem getLast?_altBlocks_ne (start : Bool) (pref : List ℕ) (hpos : AllPosRuns pref) :
    (altBlocks start pref).getLast? ≠ some (xor start (pref.length % 2 == 1)) := by
  induction pref generalizing start with
  | nil => simp [altBlocks_nil]
  | cons n tl ih =>
    have hn : 1 ≤ n := hpos n (List.mem_cons_self ..)
    have htl : AllPosRuns tl := fun m hm ↦ hpos m (List.mem_cons_of_mem n hm)
    rw [altBlocks_cons]
    cases tl with
    | nil =>
      rw [altBlocks_nil, List.append_nil]
      have hlast : (List.replicate n start).getLast? = some start := by
        cases n with
        | zero => omega
        | succ n' => simp [List.replicate_succ']
      rw [hlast]
      simp only [List.length_singleton]
      cases start <;> decide
    | cons m tl' =>
      have hne : altBlocks (!start) (m :: tl') ≠ [] := by
        have hm : 1 ≤ m := htl m (List.mem_cons_self ..)
        rw [altBlocks_cons]
        cases m with
        | zero => omega
        | succ m' => simp
      rw [List.getLast?_append_of_ne_nil _ hne]
      have hih := ih (!start) htl
      have hpar : xor (!start) ((m :: tl').length % 2 == 1) =
          xor start ((n :: m :: tl').length % 2 == 1) := by
        simp only [List.length_cons]
        rw [xor_not_left]
        cases start <;> cases Nat.mod_two_eq_zero_or_one (tl'.length + 1) with
        | inl h => simp [h, Nat.add_mod]
        | inr h => simp [h, Nat.add_mod]
      rwa [← hpar]

private theorem head?_altBlocks_ne (a : Bool) (suff : List ℕ) (hpos : AllPosRuns suff) :
    (altBlocks a suff).head? ≠ some (!a) := by
  cases suff with
  | nil => simp [altBlocks_nil]
  | cons n tl =>
    have hn : 1 ≤ n := hpos n (List.mem_cons_self ..)
    rw [altBlocks_cons]
    cases n with
    | zero => omega
    | succ n' =>
      simp only [List.replicate_succ, List.cons_append, List.head?_cons]
      cases a <;> decide

private theorem minimalityIndex_altBlocks_cancel_pair (start : Bool) (pref suff : List ℕ)
    (hp : AllPosRuns pref) (hs : AllPosRuns suff) :
    minimalityIndex (altBlocks start (pref ++ 1 :: 1 :: suff)) =
      1 + minimalityIndex (altBlocks start (pref ++ suff)) := by
  let a := xor start (pref.length % 2 == 1)
  have h1 : altBlocks start (pref ++ 1 :: 1 :: suff) =
      altBlocks start pref ++ a :: (!a) :: altBlocks a suff := by
    rw [altBlocks_append, altBlocks_cons, altBlocks_cons]
    simp [a]
  have h2 : altBlocks start (pref ++ suff) = altBlocks start pref ++ altBlocks a suff :=
    altBlocks_append start pref suff
  rw [h1, h2]
  simpa [List.append_assoc] using minimalityIndex_insert_ab_bool (altBlocks start pref)
    (altBlocks a suff) a (getLast?_altBlocks_ne start pref hp) (head?_altBlocks_ne a suff hs)

theorem cancelPairsAux_spec (start : Bool) (stk rest : List ℕ) (cnt : ℕ)
    (hstk_pos : AllPosRuns stk) (hrest_pos : AllPosRuns rest) (hstk_no : NoAdjOnesRuns stk) :
    let res := cancelPairsAux stk cnt rest
    AllPosRuns res.2 ∧ NoAdjOnesRuns res.2 ∧
      cnt + minimalityIndex (altBlocks start (stk.reverse ++ rest)) =
        res.1 + minimalityIndex (altBlocks start res.2) := by
  induction rest generalizing stk cnt with
  | nil =>
    simp only [cancelPairsAux, List.append_nil]
    refine ⟨fun n hn ↦ hstk_pos n (List.mem_reverse.mp hn), noAdjOnesRuns_reverse hstk_no, trivial⟩
  | cons x tl ih =>
    have hx_pos : 1 ≤ x := hrest_pos x (List.mem_cons_self ..)
    have htl_pos : AllPosRuns tl := fun m hm ↦ hrest_pos m (List.mem_cons_of_mem x hm)
    cases stk with
    | nil =>
      simp only [cancelPairsAux]
      have h := ih [x] cnt (fun m hm ↦ by simp at hm; omega) htl_pos trivial
      simpa using h
    | cons s stk' =>
      have hs_pos : 1 ≤ s := hstk_pos s (List.mem_cons_self ..)
      have hstk'_pos : AllPosRuns stk' := fun m hm ↦ hstk_pos m (List.mem_cons_of_mem s hm)
      have hstk'_no : NoAdjOnesRuns stk' := by
        cases stk' with
        | nil => trivial
        | cons s2 stk'' => exact hstk_no.2
      by_cases hs1 : s = 1
      · subst hs1
        by_cases hx1 : x = 1
        · subst hx1
          simp only [cancelPairsAux, ↓reduceIte]
          have hih := ih stk' (cnt + 1) hstk'_pos htl_pos hstk'_no
          refine ⟨hih.1, hih.2.1, ?_⟩
          have hpair := minimalityIndex_altBlocks_cancel_pair start stk'.reverse tl
            (fun m hm ↦ hstk'_pos m (List.mem_reverse.mp hm)) htl_pos
          have heq : (1 :: stk').reverse ++ 1 :: tl = stk'.reverse ++ 1 :: 1 :: tl := by simp
          rw [heq, hpair]
          have := hih.2.2
          omega
        · simp only [cancelPairsAux, hx1, ↓reduceIte]
          have h := ih (x :: 1 :: stk') cnt
            (fun m hm ↦ by rcases List.mem_cons.mp hm with rfl | hm'
                           · exact hx_pos
                           · exact hstk_pos m hm')
            htl_pos ⟨fun ⟨h1, _⟩ ↦ hx1 h1, hstk_no⟩
          simpa [List.reverse_cons, List.append_assoc] using h
      · have hmatch : cancelPairsAux (s :: stk') cnt (x :: tl) =
            cancelPairsAux (x :: s :: stk') cnt tl := by
          cases s with
          | zero => rfl
          | succ s' =>
            cases s' with
            | zero => exact absurd rfl hs1
            | succ s'' => rfl
        rw [hmatch]
        have h := ih (x :: s :: stk') cnt
          (fun m hm ↦ by rcases List.mem_cons.mp hm with rfl | hm'
                         · exact hx_pos
                         · exact hstk_pos m hm')
          htl_pos ⟨fun ⟨_, h2⟩ ↦ hs1 h2, hstk_no⟩
        simpa [List.reverse_cons, List.append_assoc] using h

/-- Stage 2: eliminate all interior isolated `1`s via Lemma `lem-h-binary-un1mv`, replacing each
`x, 1, z` (`x, z ≥ 2`) with `x + 1, z + 1` in one left-to-right pass. -/
@[expose] def elimInteriorOnes : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | [x, y] => [x, y]
  | x :: 1 :: z :: rest => (x + 1) :: elimInteriorOnes ((z + 1) :: rest)
  | x :: y :: z :: rest => x :: elimInteriorOnes (y :: z :: rest)

theorem elimInteriorOnes_nil : elimInteriorOnes [] = [] := by simp [elimInteriorOnes]

theorem elimInteriorOnes_singleton (x : ℕ) : elimInteriorOnes [x] = [x] := by
  simp [elimInteriorOnes]

theorem elimInteriorOnes_pair (x y : ℕ) : elimInteriorOnes [x, y] = [x, y] := by
  simp [elimInteriorOnes]

theorem elimInteriorOnes_cons_one_cons (x z : ℕ) (rest : List ℕ) :
    elimInteriorOnes (x :: 1 :: z :: rest) = (x + 1) :: elimInteriorOnes ((z + 1) :: rest) := by
  simp [elimInteriorOnes]

theorem elimInteriorOnes_cons_cons_cons_of_ne {x y z : ℕ} {rest : List ℕ} (hy : y ≠ 1) :
    elimInteriorOnes (x :: y :: z :: rest) = x :: elimInteriorOnes (y :: z :: rest) := by
  cases y with
  | zero => simp [elimInteriorOnes]
  | succ y' =>
    cases y' with
    | zero => exact absurd rfl hy
    | succ y'' => simp [elimInteriorOnes]

private theorem minimalityIndex_altBlocks_elim_one (start : Bool) (pref suff : List ℕ)
    {x z : ℕ} (hx : 2 ≤ x) (hz : 2 ≤ z) :
    minimalityIndex (altBlocks start (pref ++ x :: 1 :: z :: suff)) =
      minimalityIndex (altBlocks start (pref ++ (x + 1) :: (z + 1) :: suff)) := by
  let a := xor start (pref.length % 2 == 1)
  have h1 : altBlocks start (pref ++ x :: 1 :: z :: suff) =
      (altBlocks start pref ++ List.replicate (x - 2) a) ++ [a, a, !a, a, a] ++
        (List.replicate (z - 2) a ++ altBlocks (!a) suff) := by
    rw [altBlocks_append, altBlocks_cons, altBlocks_cons, altBlocks_cons]
    have hx_eq : List.replicate x a = List.replicate (x - 2) a ++ [a, a] := by
      have : x = (x - 2) + 2 := by omega
      conv_lhs => rw [this, List.replicate_add]
      rfl
    have hz_eq : List.replicate z a = [a, a] ++ List.replicate (z - 2) a := by
      have : z = 2 + (z - 2) := by omega
      conv_lhs => rw [this, List.replicate_add]
      rfl
    simp [a, hx_eq, hz_eq, List.append_assoc]
  have h2 : altBlocks start (pref ++ (x + 1) :: (z + 1) :: suff) =
      (altBlocks start pref ++ List.replicate (x - 2) a) ++ [a, a, a, !a, !a, !a] ++
        flipWord (List.replicate (z - 2) a ++ altBlocks (!a) suff) := by
    rw [altBlocks_append, altBlocks_cons, altBlocks_cons]
    have hx_eq : List.replicate (x + 1) a = List.replicate (x - 2) a ++ [a, a, a] := by
      have : x + 1 = (x - 2) + 3 := by omega
      conv_lhs => rw [this, List.replicate_add]
      rfl
    have hz_eq : List.replicate (z + 1) (!a) = [!a, !a, !a] ++ List.replicate (z - 2) (!a) := by
      have : z + 1 = 3 + (z - 2) := by omega
      conv_lhs => rw [this, List.replicate_add]
      rfl
    have hflip : flipWord (List.replicate (z - 2) a ++ altBlocks (!a) suff) =
        List.replicate (z - 2) (!a) ++ altBlocks a suff := by
      rw [flipWord_append, flipWord_replicate, ← altBlocks_not, Bool.not_not]
    rw [hflip]
    simp [a, hx_eq, hz_eq, List.append_assoc]
  rw [h1, h2]
  exact minimalityIndex_aabaa_bool _ _ a

theorem minimalityIndex_altBlocks_elimInteriorOnes_aux (start : Bool) :
    ∀ (n : ℕ) (pref ns : List ℕ), ns.length ≤ n → AllPosRuns ns → NoAdjOnesRuns ns →
      minimalityIndex (altBlocks start (pref ++ ns)) =
        minimalityIndex (altBlocks start (pref ++ elimInteriorOnes ns)) := by
  intro n
  induction n with
  | zero =>
    intro pref ns hlen _ _
    cases ns with
    | nil => simp [elimInteriorOnes]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro pref ns hlen hpos hno
    match ns with
    | [] => simp [elimInteriorOnes]
    | [x] => simp [elimInteriorOnes]
    | [x, y] => simp [elimInteriorOnes]
    | x :: y :: z :: rest =>
      have hx_pos : 1 ≤ x := hpos x (by simp)
      have hy_pos : 1 ≤ y := hpos y (by simp)
      have hz_pos : 1 ≤ z := hpos z (by simp)
      have hrest_pos : AllPosRuns rest := fun m hm ↦ hpos m (by simp [hm])
      rcases hno with ⟨hxy, hyz, hrest_no⟩
      by_cases hy1 : y = 1
      · subst hy1
        have hx2 : 2 ≤ x := by omega
        have hz2 : 2 ≤ z := by omega
        rw [elimInteriorOnes]
        rw [minimalityIndex_altBlocks_elim_one start pref rest hx2 hz2]
        have hstep : pref ++ (x + 1) :: (z + 1) :: rest =
            (pref ++ [x + 1]) ++ (z + 1) :: rest := by simp
        rw [hstep]
        have hno' : NoAdjOnesRuns ((z + 1) :: rest) := by
          cases rest with
          | nil => trivial
          | cons w rest' => exact ⟨by omega, hrest_no.2⟩
        have hpos' : AllPosRuns ((z + 1) :: rest) := fun m hm ↦ by
          rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · exact hrest_pos m hm'
        rw [ih (pref ++ [x + 1]) ((z + 1) :: rest) (by simp at hlen ⊢; omega) hpos' hno']
        simp [List.append_assoc]
      · rw [elimInteriorOnes_cons_cons_cons_of_ne hy1]
        have hstep : pref ++ x :: y :: z :: rest = (pref ++ [x]) ++ y :: z :: rest := by simp
        rw [hstep]
        have hpos' : AllPosRuns (y :: z :: rest) := fun m hm ↦ by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hy_pos
          · rcases List.mem_cons.mp hm' with rfl | hm''
            · exact hz_pos
            · exact hrest_pos m hm''
        rw [ih (pref ++ [x]) (y :: z :: rest) (by simp at hlen ⊢; omega) hpos' ⟨hyz, hrest_no⟩]
        simp [List.append_assoc]

/-- Predicate: `ns` is positive and every interior entry (`0 < i < ns.length - 1`) is `≥ 2`. -/
@[expose] def IsInteriorGeTwoRuns (ns : List ℕ) : Prop :=
  AllPosRuns ns ∧ ∀ i : ℕ, 0 < i → (hi : i + 1 < ns.length) → 2 ≤ ns[i]'(by omega)

private theorem elimInteriorOnes_head_ge :
    ∀ (n : ℕ) (x : ℕ) (tl : List ℕ), (x :: tl).length ≤ n →
      ∃ y tl', elimInteriorOnes (x :: tl) = y :: tl' ∧ x ≤ y := by
  intro n
  induction n with
  | zero => intro _ _ h; simp at h
  | succ n _ =>
    intro x tl _
    match tl with
    | [] => exact ⟨x, [], by simp [elimInteriorOnes], le_rfl⟩
    | [y] => exact ⟨x, [y], by simp [elimInteriorOnes], le_rfl⟩
    | y :: z :: rest =>
      by_cases hy1 : y = 1
      · subst hy1
        exact ⟨x + 1, elimInteriorOnes ((z + 1) :: rest), by simp [elimInteriorOnes], Nat.le_succ x⟩
      · exact ⟨x, elimInteriorOnes (y :: z :: rest),
          elimInteriorOnes_cons_cons_cons_of_ne hy1, le_rfl⟩

theorem isInteriorGeTwoRuns_elimInteriorOnes :
    ∀ (n : ℕ) (ns : List ℕ), ns.length ≤ n → AllPosRuns ns → NoAdjOnesRuns ns →
      IsInteriorGeTwoRuns (elimInteriorOnes ns) := by
  intro n
  induction n with
  | zero =>
    intro ns hlen _ _
    cases ns with
    | nil =>
      simp only [elimInteriorOnes]
      exact ⟨(fun _ h ↦ by cases h), (fun _ _ hi ↦ by simp at hi)⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ns hlen hpos hno
    match ns with
    | [] =>
      simp only [elimInteriorOnes]
      exact ⟨(fun _ h ↦ by cases h), (fun _ _ hi ↦ by simp at hi)⟩
    | [x] =>
      simp only [elimInteriorOnes]
      exact ⟨hpos, (fun _ _ hi ↦ by simp at hi)⟩
    | [x, y] =>
      simp only [elimInteriorOnes]
      exact ⟨hpos, (fun _ h0 hi ↦ by simp at hi; omega)⟩
    | x :: y :: z :: rest =>
      have hx_pos : 1 ≤ x := hpos x (by simp)
      have hy_pos : 1 ≤ y := hpos y (by simp)
      have hz_pos : 1 ≤ z := hpos z (by simp)
      have hrest_pos : AllPosRuns rest := fun m hm ↦ hpos m (by simp [hm])
      rcases hno with ⟨hxy, hyz, hrest_no⟩
      by_cases hy1 : y = 1
      · subst hy1
        rw [elimInteriorOnes]
        have hpos' : AllPosRuns ((z + 1) :: rest) := fun m hm ↦ by
          rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · exact hrest_pos m hm'
        have hno' : NoAdjOnesRuns ((z + 1) :: rest) := by
          cases rest with
          | nil => trivial
          | cons w rest' => exact ⟨by omega, hrest_no.2⟩
        obtain ⟨hih_pos, hih_int⟩ := ih ((z + 1) :: rest) (by simp at hlen ⊢; omega) hpos' hno'
        obtain ⟨hhead, htl, heq_tl, hge⟩ :=
          elimInteriorOnes_head_ge ((z + 1) :: rest).length (z + 1) rest le_rfl
        refine ⟨fun m hm ↦ ?_, fun i hi0 hi ↦ ?_⟩
        · rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · exact hih_pos m hm'
        · cases i with
          | zero => omega
          | succ i' =>
            cases i' with
            | zero =>
              simp only [List.getElem_cons_succ, heq_tl, List.getElem_cons_zero]
              omega
            | succ i'' =>
              simp only [List.getElem_cons_succ]
              exact hih_int (i'' + 1) (by omega) (by simp at hi; omega)
      · rw [elimInteriorOnes_cons_cons_cons_of_ne hy1]
        have hpos' : AllPosRuns (y :: z :: rest) := fun m hm ↦ by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hy_pos
          · rcases List.mem_cons.mp hm' with rfl | hm''
            · exact hz_pos
            · exact hrest_pos m hm''
        obtain ⟨hih_pos, hih_int⟩ :=
          ih (y :: z :: rest) (by simp at hlen ⊢; omega) hpos' ⟨hyz, hrest_no⟩
        obtain ⟨hhead, htl, heq_tl, hge⟩ :=
          elimInteriorOnes_head_ge (y :: z :: rest).length y (z :: rest) le_rfl
        refine ⟨fun m hm ↦ ?_, fun i hi0 hi ↦ ?_⟩
        · rcases List.mem_cons.mp hm with rfl | hm'
          · exact hx_pos
          · exact hih_pos m hm'
        · cases i with
          | zero => omega
          | succ i' =>
            cases i' with
            | zero =>
              simp only [List.getElem_cons_succ, heq_tl, List.getElem_cons_zero]
              omega
            | succ i'' =>
              simp only [List.getElem_cons_succ]
              exact hih_int (i'' + 1) (by omega) (by simp at hi; omega)

/-- Stage 3: closed-form formula for `ρ(altBlocks start ms)` when all interior entries of `ms` are
`≥ 2` (using Lemma `lem-h-binary-ni>=2` for `k ≥ 2`). -/
@[expose] def evalReducedRho : List ℕ → ℕ
  | [] => 0
  | [n] => n
  | x :: y :: rest =>
    let k := rest.length + 2
    let lastVal := (y :: rest).getLast (List.cons_ne_nil y rest)
    let interior := (y :: rest).dropLast
    let maxVal := interior.foldl max (max (x + 1) (lastVal + 1))
    k + maxVal - 3

theorem evalReducedRho_nil : evalReducedRho [] = 0 := by rfl

theorem evalReducedRho_singleton (n : ℕ) : evalReducedRho [n] = n := by rfl

theorem evalReducedRho_cons_cons (x y : ℕ) (rest : List ℕ) :
    evalReducedRho (x :: y :: rest) =
      (rest.length + 2) +
        (y :: rest).dropLast.foldl max
          (max (x + 1) ((y :: rest).getLast (List.cons_ne_nil y rest) + 1)) - 3 := by rfl

theorem foldl_max_eq (init : ℕ) (xs : List ℕ) :
    xs.foldl max init = max init (xs.foldl max 0) := by
  induction xs generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, Nat.zero_max]
    rw [ih (max init a), ih a, max_assoc]

private theorem le_foldl_max_of_mem {init x : ℕ} {xs : List ℕ} (hx : x ∈ xs) :
    x ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [foldl_max_eq]
      exact (le_max_right init x).trans (le_max_left _ _)
    · exact ih hx'

private theorem foldl_max_le {init B : ℕ} {xs : List ℕ} (hinit : init ≤ B)
    (hxs : ∀ x ∈ xs, x ≤ B) : xs.foldl max init ≤ B := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    exact ih (max_le hinit (hxs a (List.mem_cons_self ..)))
      fun x hx ↦ hxs x (List.mem_cons_of_mem a hx)

theorem evalReducedRho_eq_minimalityIndex (start : Bool) (ms : List ℕ)
    (h : IsInteriorGeTwoRuns ms) :
    evalReducedRho ms = minimalityIndex (altBlocks start ms) := by
  rcases h with ⟨hpos, hint⟩
  match ms with
  | [] => simp [evalReducedRho, altBlocks_nil, minimalityIndex_nil]
  | [n] =>
    simp [evalReducedRho, altBlocks_cons, altBlocks_nil, minimalityIndex_replicate]
  | x :: y :: rest =>
    have hk : 2 ≤ (x :: y :: rest).length := by simp
    rw [minimalityIndex_altBlocks start (x :: y :: rest) hk
      (fun j hj ↦ hpos _ (List.getElem_mem hj))
      (fun i _ hi0 hi ↦ hint i hi0 (by omega))]
    dsimp only [evalReducedRho]
    have hlen : rest.length + 2 = (x :: y :: rest).length := by simp
    rw [hlen]
    congr 2
    let lastVal := (y :: rest).getLast (List.cons_ne_nil y rest)
    have hlast_eq : (x :: y :: rest)[rest.length + 2 - 1]'(by simp) = lastVal := by
      dsimp only [lastVal]
      rw [List.getLast_eq_getElem]
      simp
    apply le_antisymm
    · refine foldl_max_le ?_ ?_
      · refine max_le ?_ ?_
        · have h0 := Finset.le_sup' (f := fun i : Fin (x :: y :: rest).length ↦
            if i.1 = 0 ∨ i.1 + 1 = (x :: y :: rest).length then (x :: y :: rest)[i.1] + 1
            else (x :: y :: rest)[i.1]) (Finset.mem_univ ⟨0, by simp⟩)
          simpa using h0
        · have hL := Finset.le_sup' (f := fun i : Fin (x :: y :: rest).length ↦
            if i.1 = 0 ∨ i.1 + 1 = (x :: y :: rest).length then (x :: y :: rest)[i.1] + 1
            else (x :: y :: rest)[i.1]) (Finset.mem_univ ⟨rest.length + 1, by simp⟩)
          simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or,
            ↓reduceIte] at hL
          have : (x :: y :: rest)[rest.length + 1]'(by simp) = lastVal := by
            simpa using hlast_eq
          rwa [this] at hL
      · intro v hv
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        have hj_len : j < rest.length := by simpa using hj
        have hget : (y :: rest).dropLast[j]'hj = (x :: y :: rest)[j + 1]'(by simp; omega) := by
          rw [List.getElem_dropLast]
          simp
        rw [hget]
        have hM := Finset.le_sup' (f := fun i : Fin (x :: y :: rest).length ↦
          if i.1 = 0 ∨ i.1 + 1 = (x :: y :: rest).length then (x :: y :: rest)[i.1] + 1
          else (x :: y :: rest)[i.1]) (Finset.mem_univ ⟨j + 1, by simp; omega⟩)
        have hnot : j ≠ rest.length := by omega
        simpa [hnot] using hM
    · refine Finset.sup'_le _ _ fun ⟨i, hi⟩ _ ↦ ?_
      by_cases hi0 : i = 0
      · subst hi0
        simp only [true_or, ↓reduceIte, List.getElem_cons_zero]
        rw [foldl_max_eq]
        exact (le_max_left _ _).trans (le_max_left _ _)
      · by_cases hiL : i + 1 = (x :: y :: rest).length
        · have hi_eq : i = rest.length + 1 := by simp at hiL; omega
          subst hi_eq
          simp only [hiL, or_true, ↓reduceIte]
          have : (x :: y :: rest)[rest.length + 1]'(by simp) = lastVal := by
            simpa using hlast_eq
          rw [this, foldl_max_eq]
          exact (le_max_right _ _).trans (le_max_left _ _)
        · simp only [hi0, hiL, or_self, ↓reduceIte]
          have hi_pred : i - 1 < (y :: rest).dropLast.length := by simp at hi ⊢; omega
          have hmem : (x :: y :: rest)[i]'hi ∈ (y :: rest).dropLast := by
            have hget : (y :: rest).dropLast[i - 1]'hi_pred = (x :: y :: rest)[i]'hi := by
              rw [List.getElem_dropLast]
              cases i with
              | zero => exact absurd rfl hi0
              | succ i' => simp
            rw [← hget]
            exact List.getElem_mem hi_pred
          exact le_foldl_max_of_mem hmem

/-- Fast pure algorithm computing `ρ(u)` directly from exponential notation. -/
@[expose] def rhoFast (runs : ExpBinaryWord) : ℕ :=
  let merged := mergeRuns runs
  let (cnt, reduced1) := cancelPairs (merged.map Prod.snd)
  let reduced2 := elimInteriorOnes reduced1
  cnt + evalReducedRho reduced2

/-- Fast pure algorithm computing `h(u)` directly from exponential notation. -/
@[expose] def hFast (runs : ExpBinaryWord) : ℕ :=
  rhoFast runs + 1

/-- Semantic expansion of `rhoFast` into its three reduction stages. -/
theorem rhoFast_eq_stages (runs : ExpBinaryWord) :
    let res := cancelPairsAux [] 0 ((mergeRuns runs).map Prod.snd)
    rhoFast runs = res.1 + evalReducedRho (elimInteriorOnes res.2) := by rfl

/-- `hFast` equals `rhoFast + 1`. -/
theorem hFast_eq_rhoFast_add_one (runs : ExpBinaryWord) :
    hFast runs = rhoFast runs + 1 := by rfl

/-- Correctness of `rhoFast`: for every binary word given in exponential notation,
`rhoFast runs = ρ(u)`. -/
theorem rhoFast_eq_minimalityIndex (runs : ExpBinaryWord) :
    rhoFast runs = minimalityIndex (decodeExpBinary runs) := by
  unfold rhoFast
  rw [← decodeExpBinary_mergeRuns runs]
  have halt := isAltPosRuns_mergeRuns runs
  have hdec := decodeExpBinary_eq_altBlocks (mergeRuns runs) halt
  have hpos := allPosRuns_map_snd_of_isAltPosRuns halt
  cases hm : mergeRuns runs with
  | nil =>
    rw [hm] at hdec
    simp [hdec, cancelPairs, cancelPairsAux, elimInteriorOnes, evalReducedRho, minimalityIndex_nil]
  | cons p tl =>
    rcases p with ⟨a, n⟩
    rw [hm] at hdec hpos
    rw [hdec]
    have hcan := cancelPairsAux_spec a [] (((a, n) :: tl).map Prod.snd) 0
      (fun _ h ↦ by cases h) hpos trivial
    rcases hcan with ⟨hpos1, hno1, hrho1⟩
    simp only [List.reverse_nil, List.nil_append, zero_add] at hrho1
    dsimp only [cancelPairs]
    rw [hrho1]
    congr 1
    have helim := minimalityIndex_altBlocks_elimInteriorOnes_aux a
      (cancelPairsAux [] 0 (((a, n) :: tl).map Prod.snd)).2.length []
      (cancelPairsAux [] 0 (((a, n) :: tl).map Prod.snd)).2 le_rfl hpos1 hno1
    simp only [List.nil_append] at helim
    rw [helim]
    exact evalReducedRho_eq_minimalityIndex a _
      (isInteriorGeTwoRuns_elimInteriorOnes _ _ le_rfl hpos1 hno1)

/-- Correctness of `hFast`: for every binary word given in exponential notation,
`hFast runs = h(u)`. -/
theorem hFast_eq_piecewiseComplexity (runs : ExpBinaryWord) :
    hFast runs = piecewiseComplexity (decodeExpBinary runs) := by
  rw [hFast, rhoFast_eq_minimalityIndex, piecewiseComplexity_bool]

end Papers.arxiv_2412_16560
