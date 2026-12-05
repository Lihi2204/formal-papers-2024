module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Shpilrain and Bianca Sosnovski, "Cayley hashing with cookies", arXiv:2402.04943 (v1),
https://arxiv.org/abs/2402.04943v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.FinCases

/-!
# Cayley Hashing with Cookies: Protocol, Padding, and Addition-Only Matrices

This module formalizes the core constructions and protocol properties from
Vladimir Shpilrain and Bianca Sosnovski, *"Cayley hashing with cookies"* (`arXiv:2402.04943v1`):

1. **Standard 2-Generator Cayley Hash (Sections 1–2)**:
   `standardCayleyGen` and `standardCayleyHash`, mapping a bit string `u : List Bool` to the
   product in a monoid `M` where `false` ("0") maps to `A` and `true` ("1") maps to `B`,
   together with the Section 1 example `standardCayleyHash_introExample`, the concatenation
   homomorphism `standardCayleyHash_append`, and associativity splitting
   `standardCayleyHash_append_assoc`.
2. **Cayley Hashing with Cookies (Section 3)**:
   The 3-generator alphabet `CookieGen` (`A, B, C`), the state automaton (`CookieMode`,
   `CookieState`, `cookieStep`, `cookieWordFrom`, `cookieStateAfter`, `cookieWord`, `cookieHash`)
   that inserts the third generator `C` ("cookie") on `"1"` bits once three consecutive `"1"` bits
   have appeared and reverts to normal mode after three consecutive `"0"` bits.
   Includes the explicit Section 3 example (`exampleBitString = 10011110001`),
   injectivity of `cookieWord` (`cookieWord_injective`), the all-ones power formula
   (`cookieHash_replicate_true`), the structural dichotomy (`cookieWord_dichotomy`),
   and reduction to the standard Cayley hash on bit strings without three consecutive ones
   (`cookieHash_eq_standardCayleyHash_of_not_hasThreeConsecutiveOnes`, Section 6).
3. **Padding and Homomorphic State Reset (Subsection 3.1)**:
   Appending `cookiePadding = [false, false, false]` resets any automaton state to
   `CookieState.initial` (`cookieStateAfter_cookiePadding`), yielding the padded homomorphic
   splitting theorems `cookieHash_append_cookiePadding_append` and `paddedCookieHash_append_hom`.
4. **Recommended `2 × 2` Matrices and Addition-Only Efficiency (Sections 3, 4, 7)**:
   The matrix generators `matX`, `matY`, `matA`, `matB`, `matC` and addition-only right
   multiplications `mulMatAAddOnly`, `mulMatBAddOnly`, `mulMatCAddOnly`, and
   `evalCookieWordAddOnly`.
-/

public section

namespace Papers.arxiv_2402_04943

/-! ### Section 1 & Section 2: Standard 2-Generator Cayley Hash -/

/-- In standard 2-generator Cayley hashing (Sections 1–2), bit `false` ("0") selects generator `A`
and bit `true` ("1") selects generator `B`. -/
def standardCayleyGen {M : Type*} (A B : M) (b : Bool) : M :=
  cond b B A

theorem standardCayleyGen_def {M : Type*} (A B : M) (b : Bool) :
    standardCayleyGen A B b = cond b B A := by
  rfl

@[simp]
theorem standardCayleyGen_false {M : Type*} (A B : M) :
    standardCayleyGen A B false = A := by
  rfl

@[simp]
theorem standardCayleyGen_true {M : Type*} (A B : M) :
    standardCayleyGen A B true = B := by
  rfl

/-- The standard 2-generator Cayley hash of a bit string `u : List Bool` in a monoid `M`
with generators `A` (for `false`) and `B` (for `true`). -/
def standardCayleyHash {M : Type*} [Monoid M] (A B : M) (u : List Bool) : M :=
  (u.map (standardCayleyGen A B)).prod

theorem standardCayleyHash_def {M : Type*} [Monoid M] (A B : M) (u : List Bool) :
    standardCayleyHash A B u = (u.map (standardCayleyGen A B)).prod := by
  rfl

@[simp]
theorem standardCayleyHash_nil {M : Type*} [Monoid M] (A B : M) :
    standardCayleyHash A B [] = 1 := by
  rfl

@[simp]
theorem standardCayleyHash_cons {M : Type*} [Monoid M] (A B : M) (b : Bool) (u : List Bool) :
    standardCayleyHash A B (b :: u) = standardCayleyGen A B b * standardCayleyHash A B u := by
  simp [standardCayleyHash]

/-- The standard Cayley hash of a single-bit string `[b]` is the generator
`standardCayleyGen A B b`. -/
theorem standardCayleyHash_singleton {M : Type*} [Monoid M] (A B : M) (b : Bool) :
    standardCayleyHash A B [b] = standardCayleyGen A B b := by
  simp

/-- The standard Cayley hash of the single-bit string `[false]` (`0`) is `A`. -/
theorem standardCayleyHash_singleton_false {M : Type*} [Monoid M] (A B : M) :
    standardCayleyHash A B [false] = A := by
  simp

/-- The standard Cayley hash of the single-bit string `[true]` (`1`) is `B`. -/
theorem standardCayleyHash_singleton_true {M : Type*} [Monoid M] (A B : M) :
    standardCayleyHash A B [true] = B := by
  simp

/-- In any monoid `M`, the Section 1 example bit string `1001011`
(`[true, false, false, true, false, true, true]`) hashes under `standardCayleyHash` to
`B * A * A * B * A * B * B` (Section 1, line 98). -/
theorem standardCayleyHash_introExample {M : Type*} [Monoid M] (A B : M) :
    standardCayleyHash A B [true, false, false, true, false, true, true] =
      B * A * A * B * A * B * B := by
  simp [standardCayleyHash, mul_assoc]

/-- Concatenation homomorphism for the standard Cayley hash: `H(u ++ v) = H(u) * H(v)`
(Section 1, lines 104–106). -/
@[simp]
theorem standardCayleyHash_append {M : Type*} [Monoid M] (A B : M) (u v : List Bool) :
    standardCayleyHash A B (u ++ v) =
      standardCayleyHash A B u * standardCayleyHash A B v := by
  simp [standardCayleyHash]

/-- Associativity property for the standard Cayley hash:
`H(u ++ v ++ w) = H(u ++ v) * H(w) = H(u) * H(v ++ w)` (Section 1, lines 104–106). -/
theorem standardCayleyHash_append_assoc {M : Type*} [Monoid M] (A B : M)
    (u v w : List Bool) :
    standardCayleyHash A B (u ++ v ++ w) =
        standardCayleyHash A B (u ++ v) * standardCayleyHash A B w ∧
      standardCayleyHash A B (u ++ v ++ w) =
        standardCayleyHash A B u * standardCayleyHash A B (v ++ w) := by
  simp [mul_assoc]

@[simp]
theorem standardCayleyHash_replicate_false {M : Type*} [Monoid M] (A B : M) (n : ℕ) :
    standardCayleyHash A B (List.replicate n false) = A ^ n := by
  simp [standardCayleyHash]

@[simp]
theorem standardCayleyHash_replicate_true {M : Type*} [Monoid M] (A B : M) (n : ℕ) :
    standardCayleyHash A B (List.replicate n true) = B ^ n := by
  simp [standardCayleyHash]

/-! ### Section 3: Cookie Hashing Alphabet, Automaton, and Protocol -/

/-- Formal 3-generator alphabet `{A, B, C}` for Cayley hashing with cookies (Section 3). -/
inductive CookieGen : Type
  | A : CookieGen
  | B : CookieGen
  | C : CookieGen
  deriving DecidableEq, Repr

/-- Evaluate a `CookieGen` symbol into a carrier `M` with chosen generators `A, B, C`. -/
def CookieGen.eval {M : Type*} (A B C : M) : CookieGen → M
  | .A => A
  | .B => B
  | .C => C

theorem CookieGen.eval_def {M : Type*} (A B C : M) (g : CookieGen) :
    g.eval A B C = match g with | .A => A | .B => B | .C => C := by
  rfl

@[simp]
theorem CookieGen.eval_A {M : Type*} (A B C : M) :
    CookieGen.A.eval A B C = A := by
  rfl

@[simp]
theorem CookieGen.eval_B {M : Type*} (A B C : M) :
    CookieGen.B.eval A B C = B := by
  rfl

@[simp]
theorem CookieGen.eval_C {M : Type*} (A B C : M) :
    CookieGen.C.eval A B C = C := by
  rfl

/-- Evaluate a word over `{A, B, C}` in a monoid `M`. -/
def evalCookieWord {M : Type*} [Monoid M] (A B C : M) (w : List CookieGen) : M :=
  (w.map (CookieGen.eval A B C)).prod

theorem evalCookieWord_def {M : Type*} [Monoid M] (A B C : M) (w : List CookieGen) :
    evalCookieWord A B C w = (w.map (CookieGen.eval A B C)).prod := by
  rfl

@[simp]
theorem evalCookieWord_nil {M : Type*} [Monoid M] (A B C : M) :
    evalCookieWord A B C [] = 1 := by
  rfl

@[simp]
theorem evalCookieWord_cons {M : Type*} [Monoid M] (A B C : M)
    (g : CookieGen) (w : List CookieGen) :
    evalCookieWord A B C (g :: w) = g.eval A B C * evalCookieWord A B C w := by
  simp [evalCookieWord]

/-- Evaluating a single-letter generator word `[g]` yields `g.eval A B C`. -/
theorem evalCookieWord_singleton {M : Type*} [Monoid M] (A B C : M) (g : CookieGen) :
    evalCookieWord A B C [g] = g.eval A B C := by
  simp

@[simp]
theorem evalCookieWord_append {M : Type*} [Monoid M] (A B C : M)
    (w₁ w₂ : List CookieGen) :
    evalCookieWord A B C (w₁ ++ w₂) =
      evalCookieWord A B C w₁ * evalCookieWord A B C w₂ := by
  simp [evalCookieWord]

@[simp]
theorem evalCookieWord_replicate {M : Type*} [Monoid M] (A B C : M)
    (n : ℕ) (g : CookieGen) :
    evalCookieWord A B C (List.replicate n g) = (g.eval A B C) ^ n := by
  simp [evalCookieWord]

/-- Mode of the Section 3 cookie hashing automaton:
- `normal`: bit `1` maps to `B` until three consecutive `1`s switch the mode to `cookie`.
- `cookie`: bit `1` maps to `C` ("cookie") until three consecutive `0`s switch back to `normal`. -/
inductive CookieMode : Type
  | normal : CookieMode
  | cookie : CookieMode
  deriving DecidableEq, Repr

/-- State of the Section 3 cookie hashing automaton, tracking the current mode and the current
consecutive run length (`streak`) of trigger bits (`1` in `normal` mode, `0` in `cookie` mode). -/
@[ext]
structure CookieState : Type where
  /-- Current operating mode (`normal` using `B` for `1`, or `cookie` using `C` for `1`). -/
  mode : CookieMode
  /-- Current consecutive run length of trigger bits toward a mode switch. -/
  streak : ℕ
  deriving DecidableEq, Repr

/-- The initial state `⟨.normal, 0⟩` at the start of hashing a bit string. -/
def CookieState.initial : CookieState :=
  ⟨.normal, 0⟩

theorem CookieState.initial_def : CookieState.initial = ⟨.normal, 0⟩ := by
  rfl

@[simp]
theorem CookieState.initial_mode : CookieState.initial.mode = .normal := by
  rfl

@[simp]
theorem CookieState.initial_streak : CookieState.initial.streak = 0 := by
  rfl

/-- Single-bit transition and output generator of the Section 3 cookie automaton:
- In `normal` mode, `false` ("0") resets the streak to `0` and emits `A`; `true` ("1") emits `B`
  and either increments the streak or transitions to `⟨.cookie, 0⟩` when `s.streak + 1 ≥ 3`.
- In `cookie` mode, `true` ("1") resets the `0`-streak to `0` and emits `C`; `false` ("0") emits `A`
  and either increments the `0`-streak or transitions to `⟨.normal, 0⟩` when `s.streak + 1 ≥ 3`. -/
def cookieStep (s : CookieState) (b : Bool) : CookieState × CookieGen :=
  match s.mode, b with
  | .normal, false => (⟨.normal, 0⟩, .A)
  | .normal, true =>
    if s.streak + 1 ≥ 3 then (⟨.cookie, 0⟩, .B) else (⟨.normal, s.streak + 1⟩, .B)
  | .cookie, true => (⟨.cookie, 0⟩, .C)
  | .cookie, false =>
    if s.streak + 1 ≥ 3 then (⟨.normal, 0⟩, .A) else (⟨.cookie, s.streak + 1⟩, .A)

theorem cookieStep_def (s : CookieState) (b : Bool) :
    cookieStep s b =
      match s.mode, b with
      | .normal, false => (⟨.normal, 0⟩, .A)
      | .normal, true =>
        if s.streak + 1 ≥ 3 then (⟨.cookie, 0⟩, .B) else (⟨.normal, s.streak + 1⟩, .B)
      | .cookie, true => (⟨.cookie, 0⟩, .C)
      | .cookie, false =>
        if s.streak + 1 ≥ 3 then (⟨.normal, 0⟩, .A) else (⟨.cookie, s.streak + 1⟩, .A) := by
  rfl

/-- Word in `{A, B, C}^*` emitted by running the cookie automaton from state `s` on `u`. -/
def cookieWordFrom (s : CookieState) : List Bool → List CookieGen
  | [] => []
  | b :: bs =>
    let step := cookieStep s b
    step.2 :: cookieWordFrom step.1 bs

@[simp]
theorem cookieWordFrom_nil (s : CookieState) :
    cookieWordFrom s [] = [] := by
  rfl

@[simp]
theorem cookieWordFrom_cons (s : CookieState) (b : Bool) (bs : List Bool) :
    cookieWordFrom s (b :: bs) =
      (cookieStep s b).2 :: cookieWordFrom (cookieStep s b).1 bs := by
  rfl

/-- Automaton state reached after processing bit string `u` starting from `s`. -/
def cookieStateAfter (s : CookieState) : List Bool → CookieState
  | [] => s
  | b :: bs => cookieStateAfter (cookieStep s b).1 bs

@[simp]
theorem cookieStateAfter_nil (s : CookieState) :
    cookieStateAfter s [] = s := by
  rfl

@[simp]
theorem cookieStateAfter_cons (s : CookieState) (b : Bool) (bs : List Bool) :
    cookieStateAfter s (b :: bs) = cookieStateAfter (cookieStep s b).1 bs := by
  rfl

@[simp]
theorem cookieWordFrom_append (s : CookieState) (u v : List Bool) :
    cookieWordFrom s (u ++ v) =
      cookieWordFrom s u ++ cookieWordFrom (cookieStateAfter s u) v := by
  induction u generalizing s with
  | nil => simp
  | cons b bs ih => simp [ih]

@[simp]
theorem cookieStateAfter_append (s : CookieState) (u v : List Bool) :
    cookieStateAfter s (u ++ v) =
      cookieStateAfter (cookieStateAfter s u) v := by
  induction u generalizing s with
  | nil => simp
  | cons b bs ih => simp [ih]

@[simp]
theorem cookieWordFrom_length (s : CookieState) (u : List Bool) :
    (cookieWordFrom s u).length = u.length := by
  induction u generalizing s with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- The generator word in `{A, B, C}^*` assigned to a bit string `u` by the Section 3 cookie
hashing protocol starting from `CookieState.initial`. -/
def cookieWord (u : List Bool) : List CookieGen :=
  cookieWordFrom CookieState.initial u

theorem cookieWord_def (u : List Bool) :
    cookieWord u = cookieWordFrom CookieState.initial u := by
  rfl

@[simp]
theorem cookieWord_nil : cookieWord [] = [] := by
  rfl

@[simp]
theorem cookieWord_length (u : List Bool) :
    (cookieWord u).length = u.length :=
  cookieWordFrom_length CookieState.initial u

/-- The Section 3 cookie hash of a bit string `u : List Bool` in a monoid `M` with generators
`A, B, C`. -/
def cookieHash {M : Type*} [Monoid M] (A B C : M) (u : List Bool) : M :=
  evalCookieWord A B C (cookieWord u)

theorem cookieHash_def {M : Type*} [Monoid M] (A B C : M) (u : List Bool) :
    cookieHash A B C u = evalCookieWord A B C (cookieWord u) := by
  rfl

@[simp]
theorem cookieHash_nil {M : Type*} [Monoid M] (A B C : M) :
    cookieHash A B C [] = 1 := by
  rfl

/-! ### Section 3 Explicit Example (`10011110001`) -/

/-- The explicit 11-bit example string `10011110001` from Section 3 of the paper. -/
def exampleBitString : List Bool :=
  [true, false, false, true, true, true, true, false, false, false, true]

theorem exampleBitString_def :
    exampleBitString =
      [true, false, false, true, true, true, true, false, false, false, true] := by
  rfl

/-- As stated in Section 3, the bit string `10011110001` translates under the cookie rules to
`B A A B B B C A A A B`. -/
theorem cookieWord_exampleBitString :
    cookieWord exampleBitString =
      [.B, .A, .A, .B, .B, .B, .C, .A, .A, .A, .B] := by
  rfl

/-- In any monoid `M`, the cookie hash of `10011110001` evaluates to
`B * A * A * B * B * B * C * A * A * A * B` (Section 3). -/
theorem cookieHash_exampleBitString {M : Type*} [Monoid M] (A B C : M) :
    cookieHash A B C exampleBitString =
      B * A * A * B * B * B * C * A * A * A * B := by
  simp [cookieHash, cookieWord_exampleBitString, mul_assoc]

/-! ### Bit Recovery and Injectivity of `cookieWord` -/

/-- Underlying bit of a `CookieGen` symbol: `A` comes from `false` ("0"), while `B` and `C`
both come from `true` ("1"). -/
def CookieGen.toBit : CookieGen → Bool
  | .A => false
  | .B => true
  | .C => true

@[simp]
theorem CookieGen.toBit_A : CookieGen.A.toBit = false := by
  rfl

@[simp]
theorem CookieGen.toBit_B : CookieGen.B.toBit = true := by
  rfl

@[simp]
theorem CookieGen.toBit_C : CookieGen.C.toBit = true := by
  rfl

@[simp]
theorem cookieStep_snd_toBit (s : CookieState) (b : Bool) :
    (cookieStep s b).2.toBit = b := by
  rcases s with ⟨mode, streak⟩
  cases mode <;> cases b <;> simp [cookieStep] <;> split_ifs <;> rfl

@[simp]
theorem map_toBit_cookieWordFrom (s : CookieState) (u : List Bool) :
    (cookieWordFrom s u).map CookieGen.toBit = u := by
  induction u generalizing s with
  | nil => rfl
  | cons b bs ih => simp [ih]

@[simp]
theorem map_toBit_cookieWord (u : List Bool) :
    (cookieWord u).map CookieGen.toBit = u :=
  map_toBit_cookieWordFrom CookieState.initial u

/-- Running the cookie automaton from any starting state `s` is injective on bit strings. -/
theorem cookieWordFrom_injective (s : CookieState) :
    Function.Injective (cookieWordFrom s) := by
  intro u v h
  have hmap := congrArg (List.map CookieGen.toBit) h
  simpa using hmap

/-- The map `cookieWord : List Bool → List CookieGen` is injective: distinct bit strings produce
distinct words over `{A, B, C}`. -/
theorem cookieWord_injective : Function.Injective cookieWord :=
  cookieWordFrom_injective CookieState.initial

/-! ### All-Ones Bit Strings (Section 5.1, Proposition 2) -/

@[simp]
theorem cookieWordFrom_cookie_zero_replicate_true (m : ℕ) :
    cookieWordFrom ⟨.cookie, 0⟩ (List.replicate m true) = List.replicate m .C := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [List.replicate_succ, cookieStep, ih]

/-- The cookie generator word for `0` ones is the empty word `[]`. -/
theorem cookieWord_replicate_zero_true :
    cookieWord (List.replicate 0 true) = [] := by
  rfl

/-- The cookie generator word for a single `1` bit is `[.B]`. -/
theorem cookieWord_replicate_one_true :
    cookieWord (List.replicate 1 true) = [.B] := by
  rfl

@[simp]
theorem cookieWord_replicate_two_true :
    cookieWord (List.replicate 2 true) = [.B, .B] := by
  rfl

@[simp]
theorem cookieWord_replicate_three_true :
    cookieWord (List.replicate 3 true) = [.B, .B, .B] := by
  rfl

@[simp]
theorem cookieWord_replicate_four_true :
    cookieWord (List.replicate 4 true) = [.B, .B, .B, .C] := by
  rfl

/-- For `n ≥ 3`, a run of `n` ones translates to `B B B C^{n - 3}` (Section 5.1, Proposition 2). -/
theorem cookieWord_replicate_true {n : ℕ} (hn : 3 ≤ n) :
    cookieWord (List.replicate n true) =
      [.B, .B, .B] ++ List.replicate (n - 3) .C := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left, List.replicate_add]
  change cookieWordFrom CookieState.initial
      ([true, true, true] ++ List.replicate m true) =
    [.B, .B, .B] ++ List.replicate m .C
  rw [cookieWordFrom_append]
  have h1 : cookieWordFrom CookieState.initial [true, true, true] = [.B, .B, .B] := rfl
  have h2 : cookieStateAfter CookieState.initial [true, true, true] = ⟨.cookie, 0⟩ := rfl
  rw [h1, h2, cookieWordFrom_cookie_zero_replicate_true]

/-- For `n ≥ 3`, the cookie hash of `1^n` is `B^3 * C^(n - 3)` (Section 5.1, Proposition 2). -/
theorem cookieHash_replicate_true {M : Type*} [Monoid M] (A B C : M)
    {n : ℕ} (hn : 3 ≤ n) :
    cookieHash A B C (List.replicate n true) = B ^ 3 * C ^ (n - 3) := by
  rw [cookieHash, cookieWord_replicate_true hn, evalCookieWord_append]
  have hB : evalCookieWord A B C [.B, .B, .B] = B ^ 3 := by
    simp [pow_succ, mul_assoc]
  rw [hB, evalCookieWord_replicate, CookieGen.eval_C]

/-- The cookie hash of a single `1` bit is `B`. -/
theorem cookieHash_replicate_one_true {M : Type*} [Monoid M] (A B C : M) :
    cookieHash A B C (List.replicate 1 true) = B := by
  rw [cookieHash, cookieWord_replicate_one_true]
  simp

@[simp]
theorem cookieHash_replicate_two_true {M : Type*} [Monoid M] (A B C : M) :
    cookieHash A B C (List.replicate 2 true) = B ^ 2 := by
  rw [cookieHash, cookieWord_replicate_two_true]
  simp [sq]

@[simp]
theorem cookieHash_replicate_three_true {M : Type*} [Monoid M] (A B C : M) :
    cookieHash A B C (List.replicate 3 true) = B ^ 3 := by
  simpa using cookieHash_replicate_true A B C (n := 3) (by decide)

@[simp]
theorem cookieHash_replicate_four_true {M : Type*} [Monoid M] (A B C : M) :
    cookieHash A B C (List.replicate 4 true) = B ^ 3 * C := by
  simpa using cookieHash_replicate_true A B C (n := 4) (by decide)

/-! ### Structural Dichotomy of `cookieWord` & Reduction Without Three Consecutive Ones -/

private lemma cookieWordFrom_normal_dichotomy (u : List Bool) :
    ∀ {k : ℕ}, k ≤ 2 →
      (∀ g ∈ cookieWordFrom ⟨.normal, k⟩ u, g = .A ∨ g = .B) ∨
        ∃ p sfx : List CookieGen,
          List.replicate k .B ++ cookieWordFrom ⟨.normal, k⟩ u =
            p ++ [.B, .B, .B] ++ sfx ∧
          ∀ g ∈ p, g = .A ∨ g = .B := by
  induction u with
  | nil =>
    intro k _
    left
    intro g hg
    cases hg
  | cons b bs ih =>
    intro k hk
    cases b with
    | false =>
      have hstep : cookieStep ⟨.normal, k⟩ false = (⟨.normal, 0⟩, .A) := rfl
      rcases ih (k := 0) (by decide) with hno | ⟨p, sfx, hdecomp, hp⟩
      · left
        intro g hg
        rw [cookieWordFrom_cons, hstep] at hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · left; rfl
        · exact hno g hg'
      · right
        refine ⟨List.replicate k .B ++ [.A] ++ p, sfx, ?_, ?_⟩
        · rw [cookieWordFrom_cons, hstep]
          simp only [List.replicate_zero, List.nil_append] at hdecomp
          simp [hdecomp, List.append_assoc]
        · intro g hg
          simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hg
          rcases hg with ((⟨_, rfl⟩ | rfl) | hgp)
          · right; rfl
          · left; rfl
          · exact hp g hgp
    | true =>
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · have hstep : cookieStep ⟨.normal, 0⟩ true = (⟨.normal, 1⟩, .B) := rfl
        rcases ih (k := 1) (by decide) with hno | ⟨p, sfx, hdecomp, hp⟩
        · left
          intro g hg
          rw [cookieWordFrom_cons, hstep] at hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · right; rfl
          · exact hno g hg'
        · right
          refine ⟨p, sfx, ?_, hp⟩
          rw [cookieWordFrom_cons, hstep]
          simpa using hdecomp
      · have hstep : cookieStep ⟨.normal, 1⟩ true = (⟨.normal, 2⟩, .B) := rfl
        rcases ih (k := 2) (by decide) with hno | ⟨p, sfx, hdecomp, hp⟩
        · left
          intro g hg
          rw [cookieWordFrom_cons, hstep] at hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · right; rfl
          · exact hno g hg'
        · right
          refine ⟨p, sfx, ?_, hp⟩
          rw [cookieWordFrom_cons, hstep]
          simpa [List.replicate_succ] using hdecomp
      · have hstep : cookieStep ⟨.normal, 2⟩ true = (⟨.cookie, 0⟩, .B) := rfl
        right
        refine ⟨[], cookieWordFrom ⟨.cookie, 0⟩ bs, ?_, ?_⟩
        · rw [cookieWordFrom_cons, hstep]
          rfl
        · intro g hg
          cases hg

/-- Structural dichotomy for `cookieWord u` (used in Proposition 2, Section 5.1):
for any bit string `u`, either `cookieWord u` uses only `.A` and `.B` (no cookies `.C`),
or `cookieWord u` decomposes at its first cookie transition as `p ++ [.B, .B, .B] ++ sfx`
where the prefix `p` uses only `.A` and `.B`. -/
theorem cookieWord_dichotomy (u : List Bool) :
    (∀ g ∈ cookieWord u, g = .A ∨ g = .B) ∨
      ∃ p sfx : List CookieGen,
        cookieWord u = p ++ [.B, .B, .B] ++ sfx ∧
        ∀ g ∈ p, g = .A ∨ g = .B := by
  simpa [cookieWord, CookieState.initial] using
    cookieWordFrom_normal_dichotomy u (k := 0) (by decide)

/-- If a word `w : List CookieGen` contains only `.A` and `.B`, its evaluation in `M` equals the
standard 2-generator Cayley hash of `w.map CookieGen.toBit`. -/
theorem evalCookieWord_eq_standardCayleyHash_map_toBit {M : Type*} [Monoid M] (A B C : M)
    {w : List CookieGen} (h : ∀ g ∈ w, g = .A ∨ g = .B) :
    evalCookieWord A B C w = standardCayleyHash A B (w.map CookieGen.toBit) := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    have hg : g = .A ∨ g = .B := h g (List.mem_cons_self ..)
    have hgs : ∀ x ∈ gs, x = .A ∨ x = .B := fun x hx => h x (List.mem_cons_of_mem g hx)
    rcases hg with rfl | rfl <;> simp [ih hgs]

private lemma map_cond_toBit_eq_self {w : List CookieGen}
    (h : ∀ g ∈ w, g = .A ∨ g = .B) :
    (w.map CookieGen.toBit).map (fun b => cond b CookieGen.B CookieGen.A) = w := by
  induction w with
  | nil => rfl
  | cons g gs ih =>
    have hg : g = .A ∨ g = .B := h g (List.mem_cons_self ..)
    have hgs : ∀ x ∈ gs, x = .A ∨ x = .B := fun x hx => h x (List.mem_cons_of_mem g hx)
    rcases hg with rfl | rfl
    · simp only [List.map_cons, CookieGen.toBit_A, Bool.cond_false, ih hgs]
    · simp only [List.map_cons, CookieGen.toBit_B, Bool.cond_true, ih hgs]

/-- If `cookieWord u` contains only `.A` and `.B`, then `cookieWord u` coincides with mapping
`false ↦ .A` and `true ↦ .B` directly across `u`. -/
theorem cookieWord_eq_map_of_no_C {u : List Bool}
    (h : ∀ g ∈ cookieWord u, g = .A ∨ g = .B) :
    cookieWord u = u.map (fun b => cond b CookieGen.B CookieGen.A) := by
  calc
    cookieWord u =
        ((cookieWord u).map CookieGen.toBit).map (fun b => cond b CookieGen.B CookieGen.A) :=
      (map_cond_toBit_eq_self h).symm
    _ = u.map (fun b => cond b CookieGen.B CookieGen.A) := by
      rw [map_toBit_cookieWord]

/-- If `cookieWord u` contains only `.A` and `.B` (no cookies `.C`), then `cookieHash A B C u`
coincides with the standard 2-generator Cayley hash `standardCayleyHash A B u`. -/
theorem cookieHash_eq_standardCayleyHash_of_no_C {M : Type*} [Monoid M] (A B C : M)
    {u : List Bool} (h : ∀ g ∈ cookieWord u, g = .A ∨ g = .B) :
    cookieHash A B C u = standardCayleyHash A B u := by
  rw [cookieHash, evalCookieWord_eq_standardCayleyHash_map_toBit A B C h, map_toBit_cookieWord]

/-- Predicate expressing that a bit string `u` contains three consecutive `"1"` bits
(`[true, true, true] <:+: u`). -/
def HasThreeConsecutiveOnes (u : List Bool) : Prop :=
  [true, true, true] <:+: u

theorem HasThreeConsecutiveOnes_def (u : List Bool) :
    HasThreeConsecutiveOnes u = ([true, true, true] <:+: u) := by
  rfl

/-- If `u` does not contain three consecutive `"1"` bits, then `cookieWord u` never emits `.C`. -/
theorem no_C_of_not_hasThreeConsecutiveOnes {u : List Bool}
    (h : ¬ HasThreeConsecutiveOnes u) :
    ∀ g ∈ cookieWord u, g = .A ∨ g = .B := by
  rcases cookieWord_dichotomy u with hno | ⟨p, sfx, hdecomp, _⟩
  · exact hno
  · exfalso
    apply h
    refine ⟨p.map CookieGen.toBit, sfx.map CookieGen.toBit, ?_⟩
    have hmap := congrArg (List.map CookieGen.toBit) hdecomp
    rw [map_toBit_cookieWord] at hmap
    simpa [List.append_assoc] using hmap.symm

/-- Section 6 observation (lines 315–318): on any bit string `u` without three consecutive `"1"`
bits, the cookie hash coincides with the standard 2-generator Cayley hash. -/
theorem cookieHash_eq_standardCayleyHash_of_not_hasThreeConsecutiveOnes
    {M : Type*} [Monoid M] (A B C : M) {u : List Bool}
    (h : ¬ HasThreeConsecutiveOnes u) :
    cookieHash A B C u = standardCayleyHash A B u :=
  cookieHash_eq_standardCayleyHash_of_no_C A B C (no_C_of_not_hasThreeConsecutiveOnes h)

/-- Conversely, a bit string `u` contains three consecutive `"1"` bits if and only if
`cookieWord u` decomposes as `p ++ [.B, .B, .B] ++ sfx` with `∀ g ∈ p, g = .A ∨ g = .B`. -/
theorem hasThreeConsecutiveOnes_iff_exists_B_cube_decomp (u : List Bool) :
    HasThreeConsecutiveOnes u ↔
      ∃ p sfx : List CookieGen,
        cookieWord u = p ++ [.B, .B, .B] ++ sfx ∧
        ∀ g ∈ p, g = .A ∨ g = .B := by
  constructor
  · intro h
    rcases cookieWord_dichotomy u with hno | hdecomp
    · rcases h with ⟨u₁, u₂, hu⟩
      refine ⟨u₁.map (fun b => cond b CookieGen.B CookieGen.A),
        u₂.map (fun b => cond b CookieGen.B CookieGen.A), ?_, ?_⟩
      · rw [cookieWord_eq_map_of_no_C hno, ← hu]
        simp [List.append_assoc]
      · intro g hg
        rcases List.mem_map.mp hg with ⟨b, _, rfl⟩
        cases b <;> simp
    · exact hdecomp
  · rintro ⟨p, sfx, hdecomp, _⟩
    refine ⟨p.map CookieGen.toBit, sfx.map CookieGen.toBit, ?_⟩
    have hmap := congrArg (List.map CookieGen.toBit) hdecomp
    rw [map_toBit_cookieWord] at hmap
    simpa [List.append_assoc] using hmap.symm

/-! ### Subsection 3.1: Padding and Homomorphic State Reset -/

/-- The 3-zero padding string `"000"` (`[false, false, false]`) from Subsection 3.1. -/
def cookiePadding : List Bool :=
  [false, false, false]

theorem cookiePadding_def : cookiePadding = [false, false, false] := by
  rfl

@[simp]
theorem cookiePadding_length : cookiePadding.length = 3 := by
  rfl

/-- Cookie hash of a bit string `u` padded on the right with `"000"` (`cookiePadding`). -/
def paddedCookieHash {M : Type*} [Monoid M] (A B C : M) (u : List Bool) : M :=
  cookieHash A B C (u ++ cookiePadding)

theorem paddedCookieHash_def {M : Type*} [Monoid M] (A B C : M) (u : List Bool) :
    paddedCookieHash A B C u = cookieHash A B C (u ++ cookiePadding) := by
  rfl

@[simp]
theorem cookieStep_false_snd (s : CookieState) :
    (cookieStep s false).2 = .A := by
  rcases s with ⟨mode, streak⟩
  cases mode
  · rfl
  · simp [cookieStep]; split_ifs <;> rfl

/-- Appending `"000"` (`cookiePadding`) emits `A A A` from every automaton state `s`. -/
@[simp]
theorem cookieWordFrom_cookiePadding (s : CookieState) :
    cookieWordFrom s cookiePadding = [.A, .A, .A] := by
  simp [cookiePadding]

/-- Subsection 3.1 state-reset property: appending `"000"` (`cookiePadding`) resets the cookie
automaton from any state `s` back to `CookieState.initial = ⟨.normal, 0⟩`. -/
@[simp]
theorem cookieStateAfter_cookiePadding (s : CookieState) :
    cookieStateAfter s cookiePadding = CookieState.initial := by
  rcases s with ⟨mode, streak⟩
  cases mode
  · rfl
  · rcases streak with _ | _ | streak <;> rfl

/-- Because `cookiePadding` resets the automaton state to `CookieState.initial`, any bit string
following `u ++ cookiePadding` is translated independently from the initial state
(Subsection 3.1). -/
theorem cookieWord_append_cookiePadding_append (u v : List Bool) :
    cookieWord (u ++ cookiePadding ++ v) =
      cookieWord (u ++ cookiePadding) ++ cookieWord v := by
  simp [cookieWord, List.append_assoc]

/-- Evaluating `cookieHash` on `(u ++ cookiePadding) ++ v` factors into the product of
`paddedCookieHash A B C u` and `cookieHash A B C v` (Subsection 3.1). -/
theorem cookieHash_append_cookiePadding_append {M : Type*} [Monoid M] (A B C : M)
    (u v : List Bool) :
    cookieHash A B C (u ++ cookiePadding ++ v) =
      paddedCookieHash A B C u * cookieHash A B C v := by
  rw [paddedCookieHash, cookieHash, cookieHash, cookieHash,
    cookieWord_append_cookiePadding_append, evalCookieWord_append]

/-- Homomorphic property for padded bit strings (Subsection 3.1):
if `u` and `v` are both padded with `"000"`, the cookie hash of their concatenation equals the
product of their padded cookie hashes. -/
theorem paddedCookieHash_append_hom {M : Type*} [Monoid M] (A B C : M)
    (u v : List Bool) :
    cookieHash A B C ((u ++ cookiePadding) ++ (v ++ cookiePadding)) =
      paddedCookieHash A B C u * paddedCookieHash A B C v :=
  cookieHash_append_cookiePadding_append A B C u (v ++ cookiePadding)

/-- Explicit evaluation of `paddedCookieHash` in terms of `cookieHash A B C u * A ^ 3`. -/
theorem paddedCookieHash_eq_mul_pow_three {M : Type*} [Monoid M] (A B C : M)
    (u : List Bool) :
    paddedCookieHash A B C u = cookieHash A B C u * A ^ 3 := by
  rw [paddedCookieHash, cookieHash, cookieWord, cookieWordFrom_append,
    cookieWordFrom_cookiePadding, evalCookieWord_append]
  have hA : evalCookieWord A B C [.A, .A, .A] = A ^ 3 := by
    simp [pow_succ, mul_assoc]
  rw [hA, ← cookieWord, ← cookieHash]

/-! ### Sections 3, 4, 7: Recommended `2 × 2` Matrices and Addition-Only Efficiency -/

/-- Auxiliary elementary matrix `X = [[1, 1], [0, 1]]` (Section 5.1). -/
def matX (R : Type*) [Semiring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 1], ![0, 1]]

/-- Auxiliary elementary matrix `Y = [[1, 0], [1, 1]]` (Section 5.1). -/
def matY (R : Type*) [Semiring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![1, 1]]

/-- Recommended generator matrix `A = [[1, 2], [0, 1]]` (Section 3, line 178; Section 7). -/
def matA (R : Type*) [Semiring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 2], ![0, 1]]

/-- Recommended generator matrix `B = [[1, 0], [2, 1]]` (Section 3, line 178; Section 7). -/
def matB (R : Type*) [Semiring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![1, 0], ![2, 1]]

/-- Recommended cookie matrix `C = X Y = [[2, 1], [1, 1]]` (Section 3, line 178; Section 7). -/
def matC (R : Type*) [Semiring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![2, 1], ![1, 1]]

theorem matX_def (R : Type*) [Semiring R] :
    matX R = Matrix.of ![![1, 1], ![0, 1]] := by
  rfl

theorem matY_def (R : Type*) [Semiring R] :
    matY R = Matrix.of ![![1, 0], ![1, 1]] := by
  rfl

theorem matA_def (R : Type*) [Semiring R] :
    matA R = Matrix.of ![![1, 2], ![0, 1]] := by
  rfl

theorem matB_def (R : Type*) [Semiring R] :
    matB R = Matrix.of ![![1, 0], ![2, 1]] := by
  rfl

theorem matC_def (R : Type*) [Semiring R] :
    matC R = Matrix.of ![![2, 1], ![1, 1]] := by
  rfl

/-- Addition-only right-multiplication by `A = [[1, 2], [0, 1]]` (Section 4):
uses only 4 ring additions (`(M i 0 + M i 0) + M i 1` for `i ∈ {0, 1}`) and 0 ring
multiplications. -/
def mulMatAAddOnly {R : Type*} [Add R]
    (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![M 0 0, (M 0 0 + M 0 0) + M 0 1],
              ![M 1 0, (M 1 0 + M 1 0) + M 1 1]]

/-- Addition-only right-multiplication by `B = [[1, 0], [2, 1]]` (Section 4):
uses only 4 ring additions (`(M i 1 + M i 1) + M i 0` for `i ∈ {0, 1}`) and 0 ring
multiplications. -/
def mulMatBAddOnly {R : Type*} [Add R]
    (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![(M 0 1 + M 0 1) + M 0 0, M 0 1],
              ![(M 1 1 + M 1 1) + M 1 0, M 1 1]]

/-- Addition-only right-multiplication by `C = [[2, 1], [1, 1]]` (Section 4):
reuses `s_i = M i 0 + M i 1` as `M i 0 + s_i`, requiring only 4 ring additions (at most the 5
additions cited in Section 4, line 211) and 0 ring multiplications. -/
def mulMatCAddOnly {R : Type*} [Add R]
    (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  let s0 := M 0 0 + M 0 1
  let s1 := M 1 0 + M 1 1
  Matrix.of ![![M 0 0 + s0, s0],
              ![M 1 0 + s1, s1]]

/-- Right multiplication by `matA R` coincides with the addition-only operation
`mulMatAAddOnly` (Section 4, lines 209–211). -/
theorem mul_matA_eq_mulMatAAddOnly {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M * matA R = mulMatAAddOnly M := by
  ext i j
  fin_cases j
  · fin_cases i <;> simp [matA, mulMatAAddOnly, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases i <;> simp [matA, mulMatAAddOnly, Matrix.mul_apply, Fin.sum_univ_two, mul_two]

/-- Right multiplication by `matB R` coincides with the addition-only operation
`mulMatBAddOnly` (Section 4, lines 209–211). -/
theorem mul_matB_eq_mulMatBAddOnly {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M * matB R = mulMatBAddOnly M := by
  ext i j
  fin_cases j
  · fin_cases i <;>
      simp [matB, mulMatBAddOnly, Matrix.mul_apply, Fin.sum_univ_two, mul_two, add_comm]
  · fin_cases i <;> simp [matB, mulMatBAddOnly, Matrix.mul_apply, Fin.sum_univ_two]

/-- Right multiplication by `matC R` coincides with the addition-only operation
`mulMatCAddOnly` (Section 4, lines 209–211). -/
theorem mul_matC_eq_mulMatCAddOnly {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M * matC R = mulMatCAddOnly M := by
  ext i j
  fin_cases j
  · fin_cases i <;>
      simp [matC, mulMatCAddOnly, Matrix.mul_apply, Fin.sum_univ_two, mul_two, add_assoc]
  · fin_cases i <;> simp [matC, mulMatCAddOnly, Matrix.mul_apply, Fin.sum_univ_two]

/-- Addition-only right-multiplication of a `2 × 2` matrix `M` by a generator symbol
`g : CookieGen`. -/
def mulCookieGenAddOnly {R : Type*} [Add R]
    (M : Matrix (Fin 2) (Fin 2) R) : CookieGen → Matrix (Fin 2) (Fin 2) R
  | .A => mulMatAAddOnly M
  | .B => mulMatBAddOnly M
  | .C => mulMatCAddOnly M

theorem mul_eval_eq_mulCookieGenAddOnly {R : Type*} [Semiring R]
    (M : Matrix (Fin 2) (Fin 2) R) (g : CookieGen) :
    M * g.eval (matA R) (matB R) (matC R) = mulCookieGenAddOnly M g := by
  cases g with
  | A => exact mul_matA_eq_mulMatAAddOnly M
  | B => exact mul_matB_eq_mulMatBAddOnly M
  | C => exact mul_matC_eq_mulMatCAddOnly M

/-- Fold a list of generator symbols onto an accumulator matrix `acc` using only additions. -/
def foldCookieWordAddOnly {R : Type*} [Add R]
    (acc : Matrix (Fin 2) (Fin 2) R) (gs : List CookieGen) : Matrix (Fin 2) (Fin 2) R :=
  gs.foldl mulCookieGenAddOnly acc

@[simp]
theorem foldCookieWordAddOnly_nil {R : Type*} [Add R]
    (acc : Matrix (Fin 2) (Fin 2) R) :
    foldCookieWordAddOnly acc [] = acc := by
  rfl

@[simp]
theorem foldCookieWordAddOnly_cons {R : Type*} [Add R]
    (acc : Matrix (Fin 2) (Fin 2) R) (g : CookieGen) (gs : List CookieGen) :
    foldCookieWordAddOnly acc (g :: gs) =
      foldCookieWordAddOnly (mulCookieGenAddOnly acc g) gs := by
  rfl

theorem foldCookieWordAddOnly_eq_mul_evalCookieWord {R : Type*} [Semiring R]
    (acc : Matrix (Fin 2) (Fin 2) R) (gs : List CookieGen) :
    foldCookieWordAddOnly acc gs =
      acc * evalCookieWord (matA R) (matB R) (matC R) gs := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
    rw [foldCookieWordAddOnly_cons, ih, ← mul_eval_eq_mulCookieGenAddOnly,
      evalCookieWord_cons, mul_assoc]

/-- Addition-only evaluation of a non-empty generator word `g :: gs` over `matA R, matB R, matC R`
(Section 4): initializes with the first generator matrix and performs
`gs.length = (g :: gs).length - 1` addition-only steps (`foldCookieWordAddOnly`). -/
def evalCookieWordAddOnly (R : Type*) [Semiring R]
    (g : CookieGen) (gs : List CookieGen) : Matrix (Fin 2) (Fin 2) R :=
  foldCookieWordAddOnly (g.eval (matA R) (matB R) (matC R)) gs

/-- Evaluating a non-empty generator word `g :: gs` via `evalCookieWordAddOnly` (using `n - 1`
addition-only matrix steps, 4 additions per step, and zero ring multiplications) produces the exact
matrix product `evalCookieWord (matA R) (matB R) (matC R) (g :: gs)` (Section 4). -/
theorem evalCookieWordAddOnly_eq_evalCookieWord (R : Type*) [Semiring R]
    (g : CookieGen) (gs : List CookieGen) :
    evalCookieWordAddOnly R g gs =
      evalCookieWord (matA R) (matB R) (matC R) (g :: gs) := by
  rw [evalCookieWordAddOnly, foldCookieWordAddOnly_eq_mul_evalCookieWord, evalCookieWord_cons]

/-- Addition-only evaluation of the Section 3 cookie hash on a non-empty bit string `b :: bs`
over any semiring `R` (Section 4, lines 207–211): initializes with the first generator matrix
`(cookieStep CookieState.initial b).2` and performs `bs.length = (b :: bs).length - 1`
addition-only right-multiplication steps (`4 * bs.length ≤ 5 * bs.length` ring additions and
zero ring multiplications). -/
def cookieHashAddOnly (R : Type*) [Semiring R]
    (b : Bool) (bs : List Bool) : Matrix (Fin 2) (Fin 2) R :=
  let step := cookieStep CookieState.initial b
  evalCookieWordAddOnly R step.2 (cookieWordFrom step.1 bs)

/-- For any non-empty bit string `b :: bs` of length `n = bs.length + 1`, the addition-only
evaluation `cookieHashAddOnly R b bs` (performing `n - 1` addition-only matrix steps) computes
`cookieHash (matA R) (matB R) (matC R) (b :: bs)` exactly (Section 4, lines 207–211). -/
theorem cookieHashAddOnly_eq_cookieHash (R : Type*) [Semiring R]
    (b : Bool) (bs : List Bool) :
    cookieHashAddOnly R b bs = cookieHash (matA R) (matB R) (matC R) (b :: bs) := by
  rw [cookieHashAddOnly, evalCookieWordAddOnly_eq_evalCookieWord]
  rfl

end Papers.arxiv_2402_04943

end
