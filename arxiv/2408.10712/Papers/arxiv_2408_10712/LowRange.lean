module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Prosper Kaggwa, "Perrin
   numbers that are palindromic concatenations of two repdigits", arXiv:2408.10712,
   https://arxiv.org/abs/2408.10712, DOI: https://doi.org/10.5281/zenodo.13886753. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10712.Defs

/-!
# Low-Range Verification ($n \le 700$) for `arXiv:2408.10712`

Verifies by a single-pass kernel-checked computation under standard Lean axioms that among all
Perrin numbers $P_n$ with $0 \le n \le 700$:
- $P_n$ is a palindromic concatenation of two repdigits (`IsPalindromicConcatTwoRepdigits`) if and
  only if $n = 11$ ($P_{11} = 22$);
- there are no strict three-block solutions (`IsPerrinSolution`, requiring $\ell \ge 1$ and
  $m \ge 1$).
-/

namespace Papers.arxiv_2408_10712

public section

/-! ### 1. Linear-Time Perrin Triple Generator -/

/-- Computes the consecutive Perrin triple `(P_n, P_{n+1}, P_{n+2})` in linear time. -/
def perrinTriple : ℕ → ℕ × ℕ × ℕ
  | 0 => (3, 0, 2)
  | n + 1 =>
    let (a, b, c) := perrinTriple n
    (b, c, b + a)

/-- Base value `perrinTriple 0 = (3, 0, 2)`. -/
@[simp]
theorem perrinTriple_zero : perrinTriple 0 = (3, 0, 2) := by rfl

/-- Step equation for `perrinTriple`. -/
@[simp]
theorem perrinTriple_succ (n : ℕ) :
    perrinTriple (n + 1) =
      let (a, b, c) := perrinTriple n
      (b, c, b + a) := by rfl

/-- `perrinTriple n` equals `(perrin n, perrin (n + 1), perrin (n + 2))` for all `n`. -/
theorem perrinTriple_eq (n : ℕ) :
    perrinTriple n = (perrin n, perrin (n + 1), perrin (n + 2)) := by
  induction n with
  | zero =>
    simp [perrin_zero, perrin_one, perrin_two]
  | succ n ih =>
    simp only [perrinTriple_succ, ih, perrin_add_three]

/-- Linear-time evaluator for the `n`-th Perrin number. -/
def perrinFast (n : ℕ) : ℕ :=
  (perrinTriple n).1

/-- Definitional equation for `perrinFast`. -/
theorem perrinFast_def (n : ℕ) : perrinFast n = (perrinTriple n).1 := by rfl

/-- `perrinFast` agrees with `perrin` on all natural numbers. -/
theorem perrinFast_eq (n : ℕ) : perrinFast n = perrin n := by
  rw [perrinFast_def, perrinTriple_eq]

/-! ### 2. Computable Decimal-Digits Checkers -/

private def isPalindromicConcatList (L : List ℕ) : Bool :=
  if L.length < 2 then false
  else if !(L.reverse == L) then false
  else
    let d₁ := L.headD 0
    let l := (L.takeWhile (· == d₁)).length
    if l == L.length then true
    else
      let rem := L.drop l
      let d₂ := rem.headD 0
      let m := L.length - 2 * l
      L == List.replicate l d₁ ++ List.replicate m d₂ ++ List.replicate l d₁

private def isStrictThreeBlockList (L : List ℕ) : Bool :=
  if L.length < 3 then false
  else isPalindromicConcatList L

/-- Computable base-10 digit checker for palindromic concatenations of two repdigits. -/
def isPalindromicConcatBool (N : ℕ) : Bool :=
  isPalindromicConcatList (Nat.digits 10 N)

/-- Definitional equation for `isPalindromicConcatBool`. -/
theorem isPalindromicConcatBool_def (N : ℕ) :
    isPalindromicConcatBool N =
      let L := Nat.digits 10 N
      if L.length < 2 then false
      else if !(L.reverse == L) then false
      else
        let d₁ := L.headD 0
        let l := (L.takeWhile (· == d₁)).length
        if l == L.length then true
        else
          let rem := L.drop l
          let d₂ := rem.headD 0
          let m := L.length - 2 * l
          L == List.replicate l d₁ ++ List.replicate m d₂ ++ List.replicate l d₁ := by rfl

/-- Computable base-10 digit checker for strict three-block palindromic concatenations
requiring total decimal length at least $3$. -/
def isStrictThreeBlockBool (N : ℕ) : Bool :=
  isStrictThreeBlockList (Nat.digits 10 N)

/-- Definitional equation for `isStrictThreeBlockBool`. -/
theorem isStrictThreeBlockBool_def (N : ℕ) :
    isStrictThreeBlockBool N =
      let L := Nat.digits 10 N
      if L.length < 3 then false
      else isPalindromicConcatBool N := by rfl

private theorem takeWhile_replicate_self (k d : ℕ) :
    (List.replicate k d).takeWhile (· == d) = List.replicate k d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, ih]

private theorem takeWhile_replicate_append_cons {k d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) (t : List ℕ) :
    (List.replicate k d₁ ++ d₂ :: t).takeWhile (· == d₁) = List.replicate k d₁ := by
  induction k with
  | zero =>
    have hbeq : (d₂ == d₁) = false := beq_eq_false_iff_ne.mpr hne.symm
    simp [hbeq]
  | succ k ih =>
    simp [List.replicate_succ, ih]

private theorem isPalindromicConcatList_eq_true {L : List ℕ} {d₁ d₂ l m : ℕ}
    (hl : 1 ≤ l)
    (hL : L = List.replicate l d₁ ++ List.replicate m d₂ ++ List.replicate l d₁) :
    isPalindromicConcatList L = true := by
  have hlen : L.length = 2 * l + m := by
    rw [hL]
    simp only [List.length_append, List.length_replicate]
    omega
  have hlen2 : ¬ (L.length < 2) := by omega
  have hrev : L.reverse = L := by
    rw [hL]
    simp [List.reverse_append, List.append_assoc]
  have hhead : L.headD 0 = d₁ := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨l', rfl⟩
    rw [hL]
    simp [List.replicate_succ]
  have hrev_beq : (L.reverse == L) = true := beq_iff_eq.mpr hrev
  dsimp only [isPalindromicConcatList]
  rw [ite_eq_right_iff.mpr (fun h => absurd h hlen2), hrev_beq]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hhead]
  by_cases hdm : d₁ = d₂ ∨ m = 0
  · have hrep : L = List.replicate (2 * l + m) d₁ := by
      rcases hdm with rfl | rfl
      · rw [hL]
        simp only [← List.replicate_add]
        congr 1
        omega
      · rw [hL]
        simp only [List.replicate_zero, List.append_nil, ← List.replicate_add]
        congr 1
        omega
    have htw : (L.takeWhile (· == d₁)).length = L.length := by
      rw [hrep, takeWhile_replicate_self]
    rw [htw]
    simp
  · push Not at hdm
    rcases hdm with ⟨hne, hm0⟩
    rcases Nat.exists_eq_succ_of_ne_zero hm0 with ⟨m', rfl⟩
    have hL_assoc : L = List.replicate l d₁ ++
        (d₂ :: (List.replicate m' d₂ ++ List.replicate l d₁)) := by
      rw [hL]
      simp [List.replicate_succ, List.append_assoc]
    have htw : L.takeWhile (· == d₁) = List.replicate l d₁ := by
      rw [hL_assoc]
      exact takeWhile_replicate_append_cons hne _
    have htw_len : (L.takeWhile (· == d₁)).length = l := by
      rw [htw, List.length_replicate]
    have hne_len : (l == L.length) = false := by
      rw [beq_eq_false_iff_ne]
      omega
    have hdrop : L.drop l = d₂ :: (List.replicate m' d₂ ++ List.replicate l d₁) := by
      rw [hL_assoc]
      simp
    have hrem_head : (L.drop l).headD 0 = d₂ := by
      rw [hdrop]
      rfl
    have hm_eq : L.length - 2 * l = m' + 1 := by omega
    rw [htw_len, hne_len]
    simp only [Bool.false_eq_true, ↓reduceIte, hrem_head, hm_eq]
    exact beq_iff_eq.mpr hL

/-- Every `IsPalindromicConcatTwoRepdigits` number passes `isPalindromicConcatBool`. -/
theorem isPalindromicConcatBool_true_of_isPalindromicConcatTwoRepdigits {N : ℕ}
    (h : IsPalindromicConcatTwoRepdigits N) : isPalindromicConcatBool N = true := by
  rw [isPalindromicConcatTwoRepdigits_iff] at h
  rcases h with ⟨d₁, d₂, l, m, hd₁, hd₁9, hd₂9, hl, rfl⟩
  exact isPalindromicConcatList_eq_true hl (digits_palindromicRepdigitConcat hd₁ hd₁9 hd₂9 hl)

/-- Every strict three-block palindromic concatenation ($\ell \ge 1, m \ge 1$) passes
`isStrictThreeBlockBool`. -/
theorem isStrictThreeBlockBool_true_of_strict {N d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (hN : N = palindromicRepdigitConcat d₁ d₂ l m) : isStrictThreeBlockBool N = true := by
  subst hN
  have hdig := digits_palindromicRepdigitConcat (m := m) hd₁ hd₁9 hd₂9 hl
  rw [isStrictThreeBlockBool_def]
  have hlen : ¬ ((Nat.digits 10 (palindromicRepdigitConcat d₁ d₂ l m)).length < 3) := by
    rw [hdig]
    simp only [List.length_append, List.length_replicate]
    omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h hlen)]
  exact isPalindromicConcatList_eq_true hl hdig

/-! ### 3. Fast Single-Pass Verification for $n \le 700$ -/

private def digits10Fuel : ℕ → ℕ → Option (List ℕ)
  | 0, n => if n == 0 then some [] else none
  | fuel + 1, n =>
    if n == 0 then some []
    else (digits10Fuel fuel (n / 10)).map (fun ds => (n % 10) :: ds)

private theorem digits10Fuel_eq_some {fuel n : ℕ} {L : List ℕ}
    (h : digits10Fuel fuel n = some L) : L = Nat.digits 10 n := by
  induction fuel generalizing n L with
  | zero =>
    dsimp only [digits10Fuel] at h
    split_ifs at h with hn
    have hn0 : n = 0 := beq_iff_eq.mp hn
    subst hn0
    cases h
    rfl
  | succ fuel ih =>
    dsimp only [digits10Fuel] at h
    split_ifs at h with hn
    · have hn0 : n = 0 := beq_iff_eq.mp hn
      subst hn0
      cases h
      rfl
    · have hn0 : n ≠ 0 := fun h0 => hn (beq_iff_eq.mpr h0)
      cases hd : digits10Fuel fuel (n / 10) with
      | none =>
        rw [hd] at h
        cases h
      | some ds =>
        rw [hd] at h
        cases h
        rw [ih hd, Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn0)]

private def checkStep (k a : ℕ) : Bool :=
  match digits10Fuel 100 a with
  | none => false
  | some L => (!isPalindromicConcatList L || (k == 11)) && !isStrictThreeBlockList L

private theorem checkStep_spec {k a : ℕ} (h : checkStep k a = true) :
    (isPalindromicConcatBool a = true → k = 11) ∧ isStrictThreeBlockBool a = false := by
  dsimp only [checkStep] at h
  cases hd : digits10Fuel 100 a with
  | none =>
    rw [hd] at h
    cases h
  | some L =>
    rw [hd] at h
    have hL : L = Nat.digits 10 a := digits10Fuel_eq_some hd
    subst hL
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    rcases h with ⟨hpal, hstrict⟩
    refine ⟨?_, hstrict⟩
    intro hp
    rcases hpal with hfalse | rfl
    · exact absurd hp (by simp [isPalindromicConcatBool, hfalse])
    · rfl

private def checkBlock : ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, _, a, b, c => some (a, b, c)
  | steps + 1, k, a, b, c =>
    if checkStep k a then checkBlock steps (k + 1) b c (b + a)
    else none

private def checkChunks (chunkSize : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, _, a, b, c => some (a, b, c)
  | chunks + 1, k, a, b, c =>
    match checkBlock chunkSize k a b c with
    | none => none
    | some (a', b', c') => checkChunks chunkSize chunks (k + chunkSize) a' b' c'

/-- Single-pass low-range verifier starting at index `n` with consecutive Perrin triple
`(a, b, c) = (P_n, P_{n+1}, P_{n+2})`, checking every index `k` with `n ≤ k ≤ 700` in blocks of
`50` steps while maintaining $O(1)$ additions per step. -/
private def checkLowRange (n a b c : ℕ) : Bool :=
  let total := 701 - n
  let q := total / 50
  let r := total % 50
  match checkChunks 50 q n a b c with
  | none => false
  | some (a', b', c') => (checkBlock r (n + q * 50) a' b' c').isSome

private theorem checkBlock_sound (steps : ℕ) :
    ∀ k t,
      checkBlock steps k (perrin k) (perrin (k + 1)) (perrin (k + 2)) = some t →
      t = (perrin (k + steps), perrin (k + steps + 1), perrin (k + steps + 2)) ∧
        ∀ j, k ≤ j → j < k + steps →
          (isPalindromicConcatBool (perrin j) = true → j = 11) ∧
            isStrictThreeBlockBool (perrin j) = false := by
  induction steps with
  | zero =>
    intro k t ht
    dsimp only [checkBlock] at ht
    cases ht
    refine ⟨by simp, fun j hj1 hj2 => by omega⟩
  | succ steps ih =>
    intro k t ht
    dsimp only [checkBlock] at ht
    split_ifs at ht with hstep
    have hrec : perrin (k + 1) + perrin k = perrin ((k + 1) + 2) := by
      rw [show (k + 1) + 2 = k + 3 by omega, perrin_add_three]
    rw [hrec] at ht
    have hsub := ih (k + 1) t ht
    refine ⟨?_, ?_⟩
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsub.1
    · intro j hj1 hj2
      by_cases hjk : j = k
      · subst hjk
        exact checkStep_spec hstep
      · exact hsub.2 j (by omega) (by omega)

private theorem checkChunks_sound (chunkSize chunks : ℕ) :
    ∀ k t,
      checkChunks chunkSize chunks k (perrin k) (perrin (k + 1)) (perrin (k + 2)) = some t →
      t = (perrin (k + chunks * chunkSize), perrin (k + chunks * chunkSize + 1),
          perrin (k + chunks * chunkSize + 2)) ∧
        ∀ j, k ≤ j → j < k + chunks * chunkSize →
          (isPalindromicConcatBool (perrin j) = true → j = 11) ∧
            isStrictThreeBlockBool (perrin j) = false := by
  induction chunks with
  | zero =>
    intro k t ht
    dsimp only [checkChunks] at ht
    cases ht
    refine ⟨by simp, fun j hj1 hj2 => by omega⟩
  | succ chunks ih =>
    intro k t ht
    dsimp only [checkChunks] at ht
    cases hblk : checkBlock chunkSize k (perrin k) (perrin (k + 1)) (perrin (k + 2)) with
    | none =>
      rw [hblk] at ht
      cases ht
    | some p =>
      rcases p with ⟨a', b', c'⟩
      rw [hblk] at ht
      have hblk_s := checkBlock_sound chunkSize k (a', b', c') hblk
      rcases hblk_s with ⟨hp, hblk_all⟩
      cases hp
      have hrest := ih (k + chunkSize) t ht
      have hmul : k + chunkSize + chunks * chunkSize = k + (chunks + 1) * chunkSize := by
        rw [Nat.succ_mul]
        omega
      refine ⟨?_, ?_⟩
      · simpa [hmul] using hrest.1
      · intro j hj1 hj2
        by_cases hlt : j < k + chunkSize
        · exact hblk_all j hj1 hlt
        · exact hrest.2 j (by omega) (by omega)

private theorem checkLowRange_sound {n : ℕ}
    (h : checkLowRange n (perrin n) (perrin (n + 1)) (perrin (n + 2)) = true) :
    ∀ j, n ≤ j → j ≤ 700 →
      (isPalindromicConcatBool (perrin j) = true → j = 11) ∧
        isStrictThreeBlockBool (perrin j) = false := by
  dsimp only [checkLowRange] at h
  cases hch : checkChunks 50 ((701 - n) / 50) n (perrin n) (perrin (n + 1)) (perrin (n + 2)) with
  | none =>
    rw [hch] at h
    cases h
  | some p =>
    rcases p with ⟨a', b', c'⟩
    rw [hch] at h
    have hch_s := checkChunks_sound 50 ((701 - n) / 50) n (a', b', c') hch
    rcases hch_s with ⟨hp, hch_all⟩
    cases hp
    rw [Option.isSome_iff_exists] at h
    rcases h with ⟨t, hrem⟩
    have hrem_s := checkBlock_sound ((701 - n) % 50) (n + (701 - n) / 50 * 50) t hrem
    intro j hj1 hj2
    have htot : (701 - n) / 50 * 50 + (701 - n) % 50 = 701 - n := by
      have hdm := Nat.div_add_mod (701 - n) 50
      omega
    by_cases hlt : j < n + (701 - n) / 50 * 50
    · exact hch_all j hj1 hlt
    · exact hrem_s.2 j (by omega) (by omega)

private theorem checkLowRange_zero : checkLowRange 0 3 0 2 = true := by
  decide +kernel

/-- For all $n \le 700$, `isPalindromicConcatBool (perrin n) = true` implies $n = 11$. -/
theorem isPalindromicConcatBool_perrin_low_range {n : ℕ} (hn : n ≤ 700)
    (h : isPalindromicConcatBool (perrin n) = true) : n = 11 := by
  have hmain := checkLowRange_sound (n := 0) (by simpa [perrin_zero, perrin_one, perrin_two]
    using checkLowRange_zero) n (Nat.zero_le n) hn
  exact hmain.1 h

/-- For all $n \le 700$, `isStrictThreeBlockBool (perrin n) = false`. -/
theorem isStrictThreeBlockBool_perrin_low_range {n : ℕ} (hn : n ≤ 700) :
    isStrictThreeBlockBool (perrin n) = false := by
  have hmain := checkLowRange_sound (n := 0) (by simpa [perrin_zero, perrin_one, perrin_two]
    using checkLowRange_zero) n (Nat.zero_le n) hn
  exact hmain.2

/-! ### 4. Main Low-Range Theorems -/

/-- For $n \le 700$, the Perrin number $P_n$ is a palindromic concatenation of two repdigits if
and only if $n = 11$ (giving $P_{11} = 22$). -/
theorem perrin_low_range_iff {n : ℕ} (hn : n ≤ 700) :
    IsPalindromicConcatTwoRepdigits (perrin n) ↔ n = 11 := by
  constructor
  · intro h
    exact isPalindromicConcatBool_perrin_low_range hn
      (isPalindromicConcatBool_true_of_isPalindromicConcatTwoRepdigits h)
  · rintro rfl
    rw [isPalindromicConcatTwoRepdigits_iff]
    refine ⟨2, 0, 1, 0, by decide, by decide, by decide, by decide, ?_⟩
    rw [perrin_eleven, palindromicRepdigitConcat_two_one_zero]

/-- There is no strict three-block Perrin solution (`IsPerrinSolution`, with $\ell \ge 1$ and
$m \ge 1$) for $n \le 700$. -/
theorem no_perrin_solution_le_700 {n d₁ d₂ l m : ℕ} (hn : n ≤ 700) :
    ¬ IsPerrinSolution n d₁ d₂ l m := by
  intro h
  rw [isPerrinSolution_iff] at h
  rcases h with ⟨hd₁, hd₁9, hd₂9, hl, hm, hN⟩
  have htrue : isStrictThreeBlockBool (perrin n) = true :=
    isStrictThreeBlockBool_true_of_strict hd₁ hd₁9 hd₂9 hl hm hN
  have hfalse : isStrictThreeBlockBool (perrin n) = false :=
    isStrictThreeBlockBool_perrin_low_range hn
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

end

end Papers.arxiv_2408_10712
