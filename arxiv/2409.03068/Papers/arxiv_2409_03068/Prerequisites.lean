module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the 2-Dimensional Paperfolding Sequence", arXiv:2409.03068v1 (arXiv:2409.03068),
   https://arxiv.org/abs/2409.03068. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Alphabets, Block Substitutions, Supertiles, and Infinite Paperfolding Grids

This module formalizes the combinatorial prerequisites for the 2-dimensional paperfolding
sequence on finite rectangular grids and infinite upper-right-anchored quadrants in Lean under
standard Lean axioms:

1. The 16-letter auxiliary alphabet `LetterA` and the 4-letter coding alphabet `LetterB`, with
   explicit list-backed `Fintype` instances and equivalences to `Fin 16` and `Fin 4`.
2. Finite rectangular `m × n` patterns `Pattern α m n`, equipped with a fast kernel-reducible
   boolean `DecidableEq` instance, dimension casts, and 0-based / 1-based rectangular subpattern
   extraction.
3. The `2 × 2` block substitutions `mu` and `phi`, general block expansion `expandBlock`,
   injectivity of `mu`, the disjoint quadrant partition of `mu`, the entrywise coding relation
   between `mu` and `phi`, and single-letter `mu²` cell determination lemmas.
4. Iterated supertiles `supertile`, the paperfolding supertiles `tileT` and coded patterns
   `tileS`, the `2 × 2` quadrant block recursion of `tileT`, and verification of the initial
   `2 × 2`, `4 × 4`, and `8 × 8` patterns of `tileS`.
5. Infinite upper-right-anchored grids `InfPattern α = ℕ → {c : ℤ // c < 0} → α`, infinite
   `2 × 2` block substitution `infBlockSubst`, the explicit limit grid `infT` and its coding
   `infS`, window compatibility with `tileT` and `tileS`, and characterization of `infT` as the
   unique `mu`-fixed point with top-right corner `.N`.

## Main declarations

* `Papers.«arxiv-2409.03068».LetterA`, `Papers.«arxiv-2409.03068».LetterB`
* `Papers.«arxiv-2409.03068».Pattern`, `Papers.«arxiv-2409.03068».Pattern.subpattern`,
  `Papers.«arxiv-2409.03068».Pattern.subpattern1`
* `Papers.«arxiv-2409.03068».mu`, `Papers.«arxiv-2409.03068».phi`,
  `Papers.«arxiv-2409.03068».expandBlock`, `Papers.«arxiv-2409.03068».muSubst`,
  `Papers.«arxiv-2409.03068».phiSubst`, `Papers.«arxiv-2409.03068».mu2`
* `Papers.«arxiv-2409.03068».supertile`, `Papers.«arxiv-2409.03068».tileT`,
  `Papers.«arxiv-2409.03068».tileS`
* `Papers.«arxiv-2409.03068».NegInt`, `Papers.«arxiv-2409.03068».InfPattern`,
  `Papers.«arxiv-2409.03068».infBlockSubst`, `Papers.«arxiv-2409.03068».infT`,
  `Papers.«arxiv-2409.03068».infS`

## Source correspondence

* Section 2 (`\label{sec:prerequisites}`, `arXiv:2409.03068v1`), equations `\label{def:mu}`,
  `\label{def:phi}`, `\label{eq:DefTnBlock}`, `\label{eq:DefSnBlock}`, and Figure 4
  (`\label{fig:firstSn}`).
* Structural properties of `mu`, `phi`, and `mu²` used in Section 3 (`\label{sec:patterns}`)
  and Section 4 (`\label{sec:extensions}`).
-/

@[expose] public section

namespace Papers.arxiv_2409_03068

/-! ### 1. Alphabets `LetterA` and `LetterB` -/

/-- The 16-letter auxiliary alphabet `A` through `P` used to generate 2-dimensional paperfolding
supertiles via `2 × 2` block substitution. -/
inductive LetterA : Type
  | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P
  deriving DecidableEq, Repr

/-- Default element `.N` of `LetterA`, the seed letter for the paperfolding supertiles. -/
instance : Inhabited LetterA := ⟨.N⟩

/-- `LetterA` has at least two distinct letters. -/
instance : Nontrivial LetterA := ⟨⟨.A, .B, by decide⟩⟩

/-- Explicit list-backed `Fintype` instance on `LetterA` for fast kernel enumeration. -/
instance : Fintype LetterA where
  elems :=
    ⟨(([.A, .B, .C, .D, .E, .F, .G, .H, .I, .J, .K, .L, .M, .N, .O, .P] : List LetterA) :
      Multiset LetterA), by decide⟩
  complete x := by cases x <;> decide

/-- Maps each letter of `LetterA` to its 0-based index in `Fin 16`. -/
def LetterA.toFin16 : LetterA → Fin 16
  | .A => 0  | .B => 1  | .C => 2  | .D => 3
  | .E => 4  | .F => 5  | .G => 6  | .H => 7
  | .I => 8  | .J => 9  | .K => 10 | .L => 11
  | .M => 12 | .N => 13 | .O => 14 | .P => 15

/-- Maps each index in `Fin 16` to the corresponding letter of `LetterA`. -/
def LetterA.ofFin16 : Fin 16 → LetterA
  | ⟨0, _⟩  => .A | ⟨1, _⟩  => .B | ⟨2, _⟩  => .C | ⟨3, _⟩  => .D
  | ⟨4, _⟩  => .E | ⟨5, _⟩  => .F | ⟨6, _⟩  => .G | ⟨7, _⟩  => .H
  | ⟨8, _⟩  => .I | ⟨9, _⟩  => .J | ⟨10, _⟩ => .K | ⟨11, _⟩ => .L
  | ⟨12, _⟩ => .M | ⟨13, _⟩ => .N | ⟨14, _⟩ => .O | ⟨_, _⟩  => .P

/-- Canonical equivalence between `LetterA` and `Fin 16`. -/
def LetterA.equivFin16 : LetterA ≃ Fin 16 where
  toFun := LetterA.toFin16
  invFun := LetterA.ofFin16
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The auxiliary alphabet `LetterA` has cardinality `16`. -/
@[simp]
theorem card_letterA : Fintype.card LetterA = 16 := by decide

/-- The 4-letter coding alphabet `{b0, b1, b2, b3}` representing local paperfolding crease cells. -/
inductive LetterB : Type
  | b0 | b1 | b2 | b3
  deriving DecidableEq, Repr

/-- Default element `.b0` of `LetterB`. -/
instance : Inhabited LetterB := ⟨.b0⟩

/-- `LetterB` has at least two distinct letters. -/
instance : Nontrivial LetterB := ⟨⟨.b0, .b1, by decide⟩⟩

/-- Explicit list-backed `Fintype` instance on `LetterB` for fast kernel enumeration. -/
instance : Fintype LetterB where
  elems := ⟨(([.b0, .b1, .b2, .b3] : List LetterB) : Multiset LetterB), by decide⟩
  complete x := by cases x <;> decide

/-- Maps each letter of `LetterB` to its index in `Fin 4`. -/
def LetterB.toFin4 : LetterB → Fin 4
  | .b0 => 0 | .b1 => 1 | .b2 => 2 | .b3 => 3

/-- Maps each index in `Fin 4` to the corresponding letter of `LetterB`. -/
def LetterB.ofFin4 : Fin 4 → LetterB
  | ⟨0, _⟩ => .b0 | ⟨1, _⟩ => .b1 | ⟨2, _⟩ => .b2 | ⟨_, _⟩ => .b3

/-- Canonical equivalence between `LetterB` and `Fin 4`. -/
def LetterB.equivFin4 : LetterB ≃ Fin 4 where
  toFun := LetterB.toFin4
  invFun := LetterB.ofFin4
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The coding alphabet `LetterB` has cardinality `4`. -/
@[simp]
theorem card_letterB : Fintype.card LetterB = 4 := by decide

/-! ### 2. Finite Rectangular Patterns `Pattern α m n` -/

/-- A finite rectangular `m × n` grid (matrix without holes) over alphabet `α`, indexed by
0-based row `Fin m` and column `Fin n`. -/
structure Pattern (α : Type*) (m n : ℕ) where
  /-- Entry of the pattern at row `i : Fin m` and column `j : Fin n`. -/
  entry : Fin m → Fin n → α

/-- Coercion allowing `X i j` notation for `X.entry i j` on `X : Pattern α m n`. -/
instance {α : Type*} {m n : ℕ} : CoeFun (Pattern α m n) (fun _ ↦ Fin m → Fin n → α) :=
  ⟨Pattern.entry⟩

/-- Evaluating `Pattern.mk f` at `(i, j)` yields `f i j`. -/
@[simp]
theorem Pattern.mk_apply {α : Type*} {m n : ℕ} (f : Fin m → Fin n → α) (i : Fin m) (j : Fin n) :
    (Pattern.mk f) i j = f i j := rfl

/-- Two `m × n` patterns are equal if they agree at every row `i` and column `j`. -/
@[ext]
theorem Pattern.ext {α : Type*} {m n : ℕ} {X Y : Pattern α m n}
    (h : ∀ (i : Fin m) (j : Fin n), X i j = Y i j) : X = Y := by
  cases X
  cases Y
  simp only [mk.injEq]
  funext i j
  exact h i j

/-- Recursive short-circuiting boolean equality test on columns `< j` of row `i`. -/
def Pattern.rowEq {α : Type*} [DecidableEq α] {m n : ℕ} (X Y : Pattern α m n)
    (i : Fin m) : (j : ℕ) → j ≤ n → Bool
  | 0, _ => true
  | j + 1, hj => X i ⟨j, hj⟩ == Y i ⟨j, hj⟩ && Pattern.rowEq X Y i j (Nat.le_of_succ_le hj)

/-- Recursive short-circuiting boolean equality test on rows `< i` of `X` and `Y`. -/
def Pattern.rowsEq {α : Type*} [DecidableEq α] {m n : ℕ} (X Y : Pattern α m n) :
    (i : ℕ) → i ≤ m → Bool
  | 0, _ => true
  | i + 1, hi =>
    Pattern.rowEq X Y ⟨i, hi⟩ n (Nat.le_refl n) && Pattern.rowsEq X Y i (Nat.le_of_succ_le hi)

/-- Reflexivity of `Pattern.rowEq` on columns `< j` of row `i`. -/
theorem Pattern.rowEq_self {α : Type*} [DecidableEq α] {m n : ℕ} (X : Pattern α m n)
    (i : Fin m) : ∀ (j : ℕ) (hj : j ≤ n), Pattern.rowEq X X i j hj = true
  | 0, _ => rfl
  | j + 1, hj => by
    simp [Pattern.rowEq, Pattern.rowEq_self X i j (Nat.le_of_succ_le hj)]

/-- Reflexivity of `Pattern.rowsEq` on rows `< i`. -/
theorem Pattern.rowsEq_self {α : Type*} [DecidableEq α] {m n : ℕ} (X : Pattern α m n) :
    ∀ (i : ℕ) (hi : i ≤ m), Pattern.rowsEq X X i hi = true
  | 0, _ => rfl
  | i + 1, hi => by
    simp [Pattern.rowsEq, Pattern.rowEq_self, Pattern.rowsEq_self X i (Nat.le_of_succ_le hi)]

/-- Soundness of `Pattern.rowEq`: when true, entries at columns `< j` of row `i` agree. -/
theorem Pattern.eq_of_rowEq_eq_true {α : Type*} [DecidableEq α] {m n : ℕ}
    {X Y : Pattern α m n} {i : Fin m} :
    ∀ {j : ℕ} {hj : j ≤ n}, Pattern.rowEq X Y i j hj = true →
      ∀ (c : Fin n), c.1 < j → X i c = Y i c
  | 0, _, _, _, hc => absurd hc (Nat.not_lt_zero _)
  | j + 1, hj, h, c, hc => by
    simp only [Pattern.rowEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | heq
    · exact Pattern.eq_of_rowEq_eq_true h.2 c hlt
    · have hc_eq : c = ⟨j, hj⟩ := Fin.ext heq
      exact hc_eq ▸ h.1

/-- Soundness of `Pattern.rowsEq`: when true, all entries in rows `< i` agree. -/
theorem Pattern.eq_of_rowsEq_aux {α : Type*} [DecidableEq α] {m n : ℕ}
    {X Y : Pattern α m n} :
    ∀ {i : ℕ} {hi : i ≤ m}, Pattern.rowsEq X Y i hi = true →
      ∀ (r : Fin m), r.1 < i → ∀ (c : Fin n), X r c = Y r c
  | 0, _, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | i + 1, hi, h, r, hr, c => by
    simp only [Pattern.rowsEq, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · exact Pattern.eq_of_rowsEq_aux h.2 r hlt c
    · have hr_eq : r = ⟨i, hi⟩ := Fin.ext heq
      exact hr_eq ▸ Pattern.eq_of_rowEq_eq_true h.1 c c.2

/-- Fast kernel-reducible `DecidableEq` instance on `Pattern α m n` backed by short-circuiting
`Nat` recursion, avoiding `Quot`/`Multiset` overhead during `decide`. -/
instance Pattern.instDecidableEq {α : Type*} [DecidableEq α] {m n : ℕ} :
    DecidableEq (Pattern α m n) :=
  fun X Y ↦
    if h : Pattern.rowsEq X Y m (Nat.le_refl m) = true then
      isTrue (Pattern.ext fun r c ↦ Pattern.eq_of_rowsEq_aux h r r.2 c)
    else
      isFalse (fun hXY ↦ h (hXY ▸ Pattern.rowsEq_self X m (Nat.le_refl m)))

/-- Equivalence between `Pattern α m n` and the curried function type `Fin m → Fin n → α`. -/
def Pattern.equivFun (α : Type*) (m n : ℕ) : Pattern α m n ≃ (Fin m → Fin n → α) where
  toFun := Pattern.entry
  invFun := Pattern.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `Pattern.equivFun` evaluates the pattern entry function. -/
@[simp]
theorem Pattern.equivFun_apply {α : Type*} {m n : ℕ} (X : Pattern α m n)
    (i : Fin m) (j : Fin n) : Pattern.equivFun α m n X i j = X i j := rfl

/-- Applying `(Pattern.equivFun α m n).symm` constructs a pattern with the given entries. -/
@[simp]
theorem Pattern.equivFun_symm_apply {α : Type*} {m n : ℕ} (f : Fin m → Fin n → α)
    (i : Fin m) (j : Fin n) : (Pattern.equivFun α m n).symm f i j = f i j := rfl

/-- Finite enumeration instance on `Pattern α m n` induced by `Pattern.equivFun`. -/
instance Pattern.instFintype {α : Type*} [Fintype α] {m n : ℕ} : Fintype (Pattern α m n) :=
  Fintype.ofEquiv (Fin m → Fin n → α) (Pattern.equivFun α m n).symm

/-- The number of `m × n` patterns over a finite alphabet `α` is `|α| ^ (m * n)`. -/
@[simp]
theorem Pattern.card_eq (α : Type*) [Fintype α] (m n : ℕ) :
    Fintype.card (Pattern α m n) = Fintype.card α ^ (m * n) := by
  rw [Fintype.card_congr (Pattern.equivFun α m n), Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

/-- Constructs a `1 × 1` pattern with single entry `x`. -/
def Pattern.singleton {α : Type*} (x : α) : Pattern α 1 1 where
  entry _ _ := x

/-- Every entry of `Pattern.singleton x` equals `x`. -/
@[simp]
theorem Pattern.singleton_apply {α : Type*} (x : α) (i j : Fin 1) :
    Pattern.singleton x i j = x := rfl

/-- Constructs a `2 × 2` pattern `[[a00, a01], [a10, a11]]` by matching on `Fin 2` indices. -/
def Pattern.mk2x2 {α : Type*} (a00 a01 a10 a11 : α) : Pattern α 2 2 where
  entry i j :=
    match i.1, j.1 with
    | 0, 0 => a00
    | 0, _ => a01
    | _, 0 => a10
    | _, _ => a11

/-- Top-left entry `(0, 0)` of `Pattern.mk2x2`. -/
@[simp]
theorem Pattern.mk2x2_zero_zero {α : Type*} (a00 a01 a10 a11 : α) :
    Pattern.mk2x2 a00 a01 a10 a11 0 0 = a00 := rfl

/-- Top-right entry `(0, 1)` of `Pattern.mk2x2`. -/
@[simp]
theorem Pattern.mk2x2_zero_one {α : Type*} (a00 a01 a10 a11 : α) :
    Pattern.mk2x2 a00 a01 a10 a11 0 1 = a01 := rfl

/-- Bottom-left entry `(1, 0)` of `Pattern.mk2x2`. -/
@[simp]
theorem Pattern.mk2x2_one_zero {α : Type*} (a00 a01 a10 a11 : α) :
    Pattern.mk2x2 a00 a01 a10 a11 1 0 = a10 := rfl

/-- Bottom-right entry `(1, 1)` of `Pattern.mk2x2`. -/
@[simp]
theorem Pattern.mk2x2_one_one {α : Type*} (a00 a01 a10 a11 : α) :
    Pattern.mk2x2 a00 a01 a10 a11 1 1 = a11 := rfl

/-- Casts pattern dimensions along `m = m'` and `n = n'` via `Fin.cast` so entry lookup avoids
blocking on `Eq.rec` proofs in the kernel. -/
def Pattern.cast {α : Type*} {m m' n n' : ℕ} (hm : m = m') (hn : n = n') :
    Pattern α m n ≃ Pattern α m' n' where
  toFun X := ⟨fun i j ↦ X (i.cast hm.symm) (j.cast hn.symm)⟩
  invFun Y := ⟨fun i j ↦ Y (i.cast hm) (j.cast hn)⟩
  left_inv X := by ext i j; rfl
  right_inv Y := by ext i j; rfl

/-- Dot-notation projection `X.cast hm hn` for `Pattern.cast hm hn X`. -/
abbrev Pattern.castTo {α : Type*} {m m' n n' : ℕ} (X : Pattern α m n)
    (hm : m = m') (hn : n = n') : Pattern α m' n' :=
  Pattern.cast hm hn X

/-- Entrywise formula for `Pattern.cast`. -/
@[simp]
theorem Pattern.cast_apply {α : Type*} {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (X : Pattern α m n) (i : Fin m') (j : Fin n') :
    Pattern.cast hm hn X i j = X (i.cast hm.symm) (j.cast hn.symm) := rfl

/-- Symmetry of `Pattern.cast`. -/
@[simp]
theorem Pattern.cast_symm {α : Type*} {m m' n n' : ℕ} (hm : m = m') (hn : n = n') :
    (Pattern.cast hm hn (α := α)).symm = Pattern.cast hm.symm hn.symm := rfl

/-- Casting along `rfl` is the identity on a pattern. -/
@[simp]
theorem Pattern.cast_rfl {α : Type*} {m n : ℕ} (X : Pattern α m n) :
    Pattern.cast (rfl : m = m) (rfl : n = n) X = X := rfl

/-- Casting along `rfl` is the identity equivalence. -/
@[simp]
theorem Pattern.cast_refl {α : Type*} {m n : ℕ} :
    Pattern.cast (rfl : m = m) (rfl : n = n) (α := α) = Equiv.refl _ := rfl

/-- Composition of `Pattern.cast` equivalences. -/
@[simp]
theorem Pattern.cast_trans {α : Type*} {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (hm₁ : m₁ = m₂) (hn₁ : n₁ = n₂) (hm₂ : m₂ = m₃) (hn₂ : n₂ = n₃) :
    (Pattern.cast hm₁ hn₁ (α := α)).trans (Pattern.cast hm₂ hn₂) =
      Pattern.cast (hm₁.trans hm₂) (hn₁.trans hn₂) := rfl

/-- Iterated application of `Pattern.cast` collapses into a single cast. -/
@[simp]
theorem Pattern.cast_cast {α : Type*} {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (hm₁ : m₁ = m₂) (hn₁ : n₁ = n₂) (hm₂ : m₂ = m₃) (hn₂ : n₂ = n₃) (X : Pattern α m₁ n₁) :
    Pattern.cast hm₂ hn₂ (Pattern.cast hm₁ hn₁ X) =
      Pattern.cast (hm₁.trans hm₂) (hn₁.trans hn₂) X := rfl

/-- Extracts the 0-indexed `m × n` rectangular subpattern of `X : Pattern α R C` with top-left
corner at `(r₀, c₀)`. -/
def Pattern.subpattern {α : Type*} {R C : ℕ} (X : Pattern α R C) (r₀ c₀ m n : ℕ)
    (hr : r₀ + m ≤ R) (hc : c₀ + n ≤ C) : Pattern α m n where
  entry i j := X ⟨r₀ + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 r₀) hr⟩
    ⟨c₀ + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 c₀) hc⟩

/-- Entrywise evaluation of `Pattern.subpattern`. -/
@[simp]
theorem Pattern.subpattern_apply {α : Type*} {R C : ℕ} (X : Pattern α R C) (r₀ c₀ m n : ℕ)
    (hr : r₀ + m ≤ R) (hc : c₀ + n ≤ C) (i : Fin m) (j : Fin n) :
    X.subpattern r₀ c₀ m n hr hc i j =
      X ⟨r₀ + i.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 r₀) hr⟩
        ⟨c₀ + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 c₀) hc⟩ := rfl

/-- Taking the full `R × C` subpattern at `(0, 0)` returns `X`. -/
@[simp]
theorem Pattern.subpattern_self {α : Type*} {R C : ℕ} (X : Pattern α R C)
    (hr : 0 + R ≤ R := by omega) (hc : 0 + C ≤ C := by omega) :
    X.subpattern 0 0 R C hr hc = X := by
  ext i j
  simp only [Pattern.subpattern_apply, Nat.zero_add]

/-- Taking an `m × n` subpattern at `(0, 0)` when `m = R` and `n = C` agrees with `Pattern.cast`. -/
theorem Pattern.subpattern_zero_zero_cast {α : Type*} {R C m n : ℕ} (X : Pattern α R C)
    (hm : m = R) (hn : n = C) (hr : 0 + m ≤ R) (hc : 0 + n ≤ C) :
    X.subpattern 0 0 m n hr hc = Pattern.cast hm.symm hn.symm X := by
  ext i j
  simp only [Pattern.subpattern_apply, Pattern.cast_apply, Nat.zero_add]
  rfl

/-- Taking a subpattern of a subpattern adds the row and column offsets. -/
@[simp]
theorem Pattern.subpattern_subpattern {α : Type*} {R C : ℕ} (X : Pattern α R C)
    (r₀ c₀ m₁ n₁ : ℕ) (hr₁ : r₀ + m₁ ≤ R) (hc₁ : c₀ + n₁ ≤ C)
    (r₁ c₁ m₂ n₂ : ℕ) (hr₂ : r₁ + m₂ ≤ m₁) (hc₂ : c₁ + n₂ ≤ n₁) :
    (X.subpattern r₀ c₀ m₁ n₁ hr₁ hc₁).subpattern r₁ c₁ m₂ n₂ hr₂ hc₂ =
      X.subpattern (r₀ + r₁) (c₀ + c₁) m₂ n₂ (by omega) (by omega) := by
  ext i j
  simp only [Pattern.subpattern_apply]
  congr 1 <;> ext <;> simp [Nat.add_assoc]

/-- Extracts a subpattern across a `Pattern.cast`. -/
@[simp]
theorem Pattern.subpattern_cast {α : Type*} {R R' C C' : ℕ} (hm : R = R') (hn : C = C')
    (X : Pattern α R C) (r₀ c₀ m n : ℕ) (hr : r₀ + m ≤ R') (hc : c₀ + n ≤ C') :
    (Pattern.cast hm hn X).subpattern r₀ c₀ m n hr hc =
      X.subpattern r₀ c₀ m n (hm ▸ hr) (hn ▸ hc) := by
  ext i j
  rfl

/-- Extracts the 1-indexed `m × n` rectangular subpattern `X[r, c, m × n]` with upper-left
corner at 1-based row `r ≥ 1` and column `c ≥ 1`. -/
def Pattern.subpattern1 {α : Type*} {R C : ℕ} (X : Pattern α R C) (r c m n : ℕ)
    (hr1 : 1 ≤ r) (hc1 : 1 ≤ c) (hr : r + m ≤ R + 1) (hc : c + n ≤ C + 1) :
    Pattern α m n :=
  X.subpattern (r - 1) (c - 1) m n (by omega) (by omega)

/-- Unfolding lemma expressing `Pattern.subpattern1` in terms of 0-based `Pattern.subpattern`. -/
theorem Pattern.subpattern1_def {α : Type*} {R C : ℕ} (X : Pattern α R C) (r c m n : ℕ)
    (hr1 : 1 ≤ r) (hc1 : 1 ≤ c) (hr : r + m ≤ R + 1) (hc : c + n ≤ C + 1) :
    X.subpattern1 r c m n hr1 hc1 hr hc =
      X.subpattern (r - 1) (c - 1) m n (by omega) (by omega) := rfl

/-- Entrywise evaluation of 1-indexed `Pattern.subpattern1`. -/
@[simp]
theorem Pattern.subpattern1_apply {α : Type*} {R C : ℕ} (X : Pattern α R C) (r c m n : ℕ)
    (hr1 : 1 ≤ r) (hc1 : 1 ≤ c) (hr : r + m ≤ R + 1) (hc : c + n ≤ C + 1)
    (i : Fin m) (j : Fin n) :
    X.subpattern1 r c m n hr1 hc1 hr hc i j =
      X ⟨r - 1 + i.1, by have := i.2; omega⟩
        ⟨c - 1 + j.1, by have := j.2; omega⟩ := rfl

/-! ### 3. Block Substitutions `mu` and `phi` -/

/-- The `2 × 2` block substitution `μ` on the 16-letter alphabet `LetterA`. -/
def mu : LetterA → Pattern LetterA 2 2
  | .A => Pattern.mk2x2 .A .F .G .C
  | .B => Pattern.mk2x2 .A .F .H .D
  | .C => Pattern.mk2x2 .B .E .G .C
  | .D => Pattern.mk2x2 .B .E .H .D
  | .E => Pattern.mk2x2 .A .N .G .K
  | .F => Pattern.mk2x2 .A .N .H .L
  | .G => Pattern.mk2x2 .B .M .G .K
  | .H => Pattern.mk2x2 .B .M .H .L
  | .I => Pattern.mk2x2 .I .F .O .C
  | .J => Pattern.mk2x2 .I .F .P .D
  | .K => Pattern.mk2x2 .J .E .O .C
  | .L => Pattern.mk2x2 .J .E .P .D
  | .M => Pattern.mk2x2 .I .N .O .K
  | .N => Pattern.mk2x2 .I .N .P .L
  | .O => Pattern.mk2x2 .J .M .O .K
  | .P => Pattern.mk2x2 .J .M .P .L

/-- The `2 × 2` coding block substitution `φ` from `LetterA` to `LetterB`. -/
def phi : LetterA → Pattern LetterB 2 2
  | .A => Pattern.mk2x2 .b0 .b1 .b0 .b0
  | .B => Pattern.mk2x2 .b0 .b1 .b1 .b1
  | .C => Pattern.mk2x2 .b1 .b0 .b0 .b0
  | .D => Pattern.mk2x2 .b1 .b0 .b1 .b1
  | .E => Pattern.mk2x2 .b0 .b3 .b0 .b2
  | .F => Pattern.mk2x2 .b0 .b3 .b1 .b3
  | .G => Pattern.mk2x2 .b1 .b2 .b0 .b2
  | .H => Pattern.mk2x2 .b1 .b2 .b1 .b3
  | .I => Pattern.mk2x2 .b2 .b1 .b2 .b0
  | .J => Pattern.mk2x2 .b2 .b1 .b3 .b1
  | .K => Pattern.mk2x2 .b3 .b0 .b2 .b0
  | .L => Pattern.mk2x2 .b3 .b0 .b3 .b1
  | .M => Pattern.mk2x2 .b2 .b3 .b2 .b2
  | .N => Pattern.mk2x2 .b2 .b3 .b3 .b3
  | .O => Pattern.mk2x2 .b3 .b2 .b2 .b2
  | .P => Pattern.mk2x2 .b3 .b2 .b3 .b3

/-- Expands an `m × n` pattern over `α` into a `(2 * m) × (2 * n)` pattern over `β` by replacing
each entry `x` with its `2 × 2` block `σ x`. -/
def expandBlock {α β : Type*} (σ : α → Pattern β 2 2) {m n : ℕ}
    (X : Pattern α m n) : Pattern β (2 * m) (2 * n) where
  entry r c :=
    σ (X ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩) ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩

/-- Pattern-level `2 × 2` block substitution `μ` on `Pattern LetterA m n`. -/
abbrev muSubst {m n : ℕ} : Pattern LetterA m n → Pattern LetterA (2 * m) (2 * n) :=
  expandBlock mu

/-- Pattern-level `2 × 2` coding substitution `φ` from `Pattern LetterA m n` to `LetterB`. -/
abbrev phiSubst {m n : ℕ} : Pattern LetterA m n → Pattern LetterB (2 * m) (2 * n) :=
  expandBlock phi

/-- Entrywise evaluation of `expandBlock`. -/
@[simp]
theorem expandBlock_apply {α β : Type*} (σ : α → Pattern β 2 2) {m n : ℕ}
    (X : Pattern α m n) (r : Fin (2 * m)) (c : Fin (2 * n)) :
    expandBlock σ X r c =
      σ (X ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩)
        ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩ := rfl

/-- Expanding a `1 × 1` singleton pattern `Pattern.singleton x` yields `σ x` up to `2 * 1 = 2`. -/
@[simp]
theorem expandBlock_singleton {α β : Type*} (σ : α → Pattern β 2 2) (x : α) :
    expandBlock σ (Pattern.singleton x) =
      Pattern.cast (Nat.mul_one 2).symm (Nat.mul_one 2).symm (σ x) := by
  ext i j
  simp only [expandBlock_apply, Pattern.singleton_apply, Pattern.cast_apply]
  congr 1 <;> ext <;> simp [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2]

/-- Block expansion commutes with aligned even-offset subpattern slicing. -/
theorem expandBlock_subpattern_two_mul {α β : Type*} (σ : α → Pattern β 2 2) {R C : ℕ}
    (X : Pattern α R C) (r₀ c₀ m' n' : ℕ) (hr : r₀ + m' ≤ R) (hc : c₀ + n' ≤ C)
    (hr' : 2 * r₀ + 2 * m' ≤ 2 * R := by omega) (hc' : 2 * c₀ + 2 * n' ≤ 2 * C := by omega) :
    (expandBlock σ X).subpattern (2 * r₀) (2 * c₀) (2 * m') (2 * n') hr' hc' =
      expandBlock σ (X.subpattern r₀ c₀ m' n' hr hc) := by
  ext i j
  simp only [Pattern.subpattern_apply, expandBlock_apply]
  have hr_div : (⟨(2 * r₀ + i.1) / 2, by omega⟩ : Fin R) = ⟨r₀ + i.1 / 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hc_div : (⟨(2 * c₀ + j.1) / 2, by omega⟩ : Fin C) = ⟨c₀ + j.1 / 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hr_mod : (⟨(2 * r₀ + i.1) % 2, by omega⟩ : Fin 2) = ⟨i.1 % 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hc_mod : (⟨(2 * c₀ + j.1) % 2, by omega⟩ : Fin 2) = ⟨j.1 % 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hr_div, hc_div, hr_mod, hc_mod]

/-- If a single-letter `2 × 2` substitution `σ` is injective, then `expandBlock σ` is injective
on patterns of every dimension `m × n`. -/
theorem expandBlock_injective {α β : Type*} {σ : α → Pattern β 2 2}
    (hσ : Function.Injective σ) {m n : ℕ} :
    Function.Injective (expandBlock σ (m := m) (n := n)) := by
  intro X Y hXY
  ext i j
  apply hσ
  ext u v
  have hcell := congr_fun₂ (congr_arg Pattern.entry hXY)
    ⟨2 * i.1 + u.1, by omega⟩ ⟨2 * j.1 + v.1, by omega⟩
  simp only [expandBlock_apply] at hcell
  have hi_div : (⟨(2 * i.1 + u.1) / 2, by omega⟩ : Fin m) = i :=
    Fin.ext (by dsimp only; omega)
  have hj_div : (⟨(2 * j.1 + v.1) / 2, by omega⟩ : Fin n) = j :=
    Fin.ext (by dsimp only; omega)
  have hu_mod : (⟨(2 * i.1 + u.1) % 2, by omega⟩ : Fin 2) = u :=
    Fin.ext (by dsimp only; omega)
  have hv_mod : (⟨(2 * j.1 + v.1) % 2, by omega⟩ : Fin 2) = v :=
    Fin.ext (by dsimp only; omega)
  simpa only [hi_div, hj_div, hu_mod, hv_mod] using hcell

/-- Single-letter substitution `mu` is injective on `LetterA`. -/
theorem mu_injective : Function.Injective mu := by
  intro x y h
  cases x <;> cases y <;> first | rfl | (exfalso; revert h; decide)

/-- Pattern-level block substitution `muSubst` is injective on `Pattern LetterA m n`. -/
theorem muSubst_injective {m n : ℕ} : Function.Injective (@muSubst m n) :=
  expandBlock_injective mu_injective

/-- Top-left entry `(0, 0)` of `mu x` always belongs to `{.A, .B, .I, .J}`. -/
theorem mu_zero_zero_mem (x : LetterA) : mu x 0 0 ∈ ({.A, .B, .I, .J} : Finset LetterA) := by
  cases x <;> decide

/-- Top-right entry `(0, 1)` of `mu x` always belongs to `{.E, .F, .M, .N}`. -/
theorem mu_zero_one_mem (x : LetterA) : mu x 0 1 ∈ ({.E, .F, .M, .N} : Finset LetterA) := by
  cases x <;> decide

/-- Bottom-left entry `(1, 0)` of `mu x` always belongs to `{.G, .H, .O, .P}`. -/
theorem mu_one_zero_mem (x : LetterA) : mu x 1 0 ∈ ({.G, .H, .O, .P} : Finset LetterA) := by
  cases x <;> decide

/-- Bottom-right entry `(1, 1)` of `mu x` always belongs to `{.C, .D, .K, .L}`. -/
theorem mu_one_one_mem (x : LetterA) : mu x 1 1 ∈ ({.C, .D, .K, .L} : Finset LetterA) := by
  cases x <;> decide

private def letterAQuadrant : LetterA → Fin 2 × Fin 2
  | .A | .B | .I | .J => (0, 0)
  | .E | .F | .M | .N => (0, 1)
  | .G | .H | .O | .P => (1, 0)
  | .C | .D | .K | .L => (1, 1)

private theorem letterAQuadrant_mu (x : LetterA) (i j : Fin 2) :
    letterAQuadrant (mu x i j) = (i, j) := by
  cases x <;> fin_cases i <;> fin_cases j <;> rfl

/-- Because the four quadrant alphabets of `mu` partition `LetterA` into pairwise disjoint sets,
any equality `mu x i₁ j₁ = mu y i₂ j₂` forces `(i₁, j₁) = (i₂, j₂)`. -/
theorem eq_and_eq_of_mu_apply_eq {x y : LetterA} {i₁ j₁ i₂ j₂ : Fin 2}
    (h : mu x i₁ j₁ = mu y i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hq := congr_arg letterAQuadrant h
  rw [letterAQuadrant_mu, letterAQuadrant_mu] at hq
  exact Prod.mk.inj hq

/-- Letter-to-letter projection from `LetterA` to `LetterB` that is bijective on each of the
four `mu`-quadrant subalphabets `{A,B,I,J}`, `{E,F,M,N}`, `{G,H,O,P}`, and `{C,D,K,L}`. -/
def letterAToB : LetterA → LetterB
  | .A | .E | .G | .C => .b0
  | .B | .F | .H | .D => .b1
  | .I | .M | .O | .K => .b2
  | .J | .N | .P | .L => .b3

/-- Every cell of `phi x` is obtained by applying `letterAToB` to the corresponding cell of
`mu x`. -/
theorem letterAToB_mu_apply (x : LetterA) (i j : Fin 2) :
    letterAToB (mu x i j) = phi x i j := by
  cases x <;> fin_cases i <;> fin_cases j <;> rfl

private def letterAOfQuadrantB (i j : Fin 2) (b : LetterB) : LetterA :=
  match i.1, j.1, b with
  | 0, 0, .b0 => .A | 0, 0, .b1 => .B | 0, 0, .b2 => .I | 0, 0, .b3 => .J
  | 0, _, .b0 => .E | 0, _, .b1 => .F | 0, _, .b2 => .M | 0, _, .b3 => .N
  | _, 0, .b0 => .G | _, 0, .b1 => .H | _, 0, .b2 => .O | _, 0, .b3 => .P
  | _, _, .b0 => .C | _, _, .b1 => .D | _, _, .b2 => .K | _, _, .b3 => .L

private theorem letterAOfQuadrantB_phi (x : LetterA) (i j : Fin 2) :
    letterAOfQuadrantB i j (phi x i j) = mu x i j := by
  cases x <;> fin_cases i <;> fin_cases j <;> rfl

/-- At any fixed cell `(i, j) : Fin 2 × Fin 2`, `mu x i j = mu y i j` holds if and only if
`phi x i j = phi y i j`. -/
theorem mu_apply_eq_iff_phi_apply_eq (x y : LetterA) (i j : Fin 2) :
    mu x i j = mu y i j ↔ phi x i j = phi y i j := by
  constructor
  · intro h
    rw [← letterAToB_mu_apply x i j, ← letterAToB_mu_apply y i j, h]
  · intro h
    have hq := congr_arg (letterAOfQuadrantB i j) h
    rwa [letterAOfQuadrantB_phi, letterAOfQuadrantB_phi] at hq

/-- Single-letter `4 × 4` block `μ²(a)` obtained by applying `muSubst` to `mu a`. -/
def mu2 (a : LetterA) : Pattern LetterA 4 4 :=
  (muSubst (mu a)).castTo (by decide) (by decide)

/-- Pattern-level `4 × 4` block substitution `μ²` sending `Pattern LetterA m n` to
`Pattern LetterA (4 * m) (4 * n)`. -/
def mu2Subst {m n : ℕ} (X : Pattern LetterA m n) : Pattern LetterA (4 * m) (4 * n) :=
  (muSubst (muSubst X)).castTo (Nat.mul_assoc 2 2 m).symm (Nat.mul_assoc 2 2 n).symm

/-- Entrywise evaluation of `mu2Subst` in terms of single-letter `4 × 4` blocks `mu2`. -/
@[simp]
theorem mu2Subst_apply {m n : ℕ} (X : Pattern LetterA m n)
    (r : Fin (4 * m)) (c : Fin (4 * n)) :
    mu2Subst X r c =
      mu2 (X ⟨r.1 / 4, by omega⟩ ⟨c.1 / 4, by omega⟩)
        ⟨r.1 % 4, by omega⟩ ⟨c.1 % 4, by omega⟩ := by
  simp only [mu2Subst, mu2, Pattern.castTo, Pattern.cast_apply, expandBlock_apply, Fin.val_cast]
  have hr_div : (⟨(r.1 / 2) / 2, by omega⟩ : Fin m) = ⟨r.1 / 4, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hc_div : (⟨(c.1 / 2) / 2, by omega⟩ : Fin n) = ⟨c.1 / 4, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hr_mid : (⟨(r.1 / 2) % 2, by omega⟩ : Fin 2) = ⟨(r.1 % 4) / 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hc_mid : (⟨(c.1 / 2) % 2, by omega⟩ : Fin 2) = ⟨(c.1 % 4) / 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hr_mod : (⟨r.1 % 2, by omega⟩ : Fin 2) = ⟨(r.1 % 4) % 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hc_mod : (⟨c.1 % 2, by omega⟩ : Fin 2) = ⟨(c.1 % 4) % 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hr_div, hc_div, hr_mid, hc_mid, hr_mod, hc_mod]

/-- Cell `(0, 1)` of `mu2 a` is constant `.F` for every `a : LetterA`. -/
@[simp]
theorem mu2_zero_one (a : LetterA) : mu2 a 0 1 = .F := by
  cases a <;> rfl

/-- Cell `(2, 1)` of `mu2 a` is constant `.M` for every `a : LetterA`. -/
@[simp]
theorem mu2_two_one (a : LetterA) : mu2 a 2 1 = .M := by
  cases a <;> rfl

/-- Cell `(0, 3)` of `mu2 a` is constant `.N` for every `a : LetterA`. -/
@[simp]
theorem mu2_zero_three (a : LetterA) : mu2 a 0 3 = .N := by
  cases a <;> rfl

/-- Cell `(2, 3)` of `mu2 a` is constant `.E` for every `a : LetterA`. -/
@[simp]
theorem mu2_two_three (a : LetterA) : mu2 a 2 3 = .E := by
  cases a <;> rfl

/-- In any row `r : Fin 4` of `mu2`, column `0` uniquely determines column `1`. -/
theorem mu2_col_one_eq_of_col_zero_eq {a b : LetterA} {r : Fin 4}
    (h : mu2 a r 0 = mu2 b r 0) : mu2 a r 1 = mu2 b r 1 := by
  fin_cases r
  · simp
  · revert h; cases a <;> cases b <;> decide
  · simp
  · revert h; cases a <;> cases b <;> decide

/-- In any row `r : Fin 4` of `mu2`, column `2` uniquely determines column `3`. -/
theorem mu2_col_three_eq_of_col_two_eq {a b : LetterA} {r : Fin 4}
    (h : mu2 a r 2 = mu2 b r 2) : mu2 a r 3 = mu2 b r 3 := by
  fin_cases r
  · simp
  · revert h; cases a <;> cases b <;> decide
  · simp
  · revert h; cases a <;> cases b <;> decide

/-- In any row `r : Fin 4` of `mu2`, column `2` uniquely determines column `1`. -/
theorem mu2_col_one_eq_of_col_two_eq {a b : LetterA} {r : Fin 4}
    (h : mu2 a r 2 = mu2 b r 2) : mu2 a r 1 = mu2 b r 1 := by
  fin_cases r
  · simp
  · revert h; cases a <;> cases b <;> decide
  · simp
  · revert h; cases a <;> cases b <;> decide

/-- In any column `c : Fin 4` of `mu2`, row `1` uniquely determines row `0`. -/
theorem mu2_row_zero_eq_of_row_one_eq {a b : LetterA} {c : Fin 4}
    (h : mu2 a 1 c = mu2 b 1 c) : mu2 a 0 c = mu2 b 0 c := by
  fin_cases c
  · revert h; cases a <;> cases b <;> decide
  · simp
  · revert h; cases a <;> cases b <;> decide
  · simp

/-- In any column `c : Fin 4` of `mu2`, row `3` uniquely determines row `2`. -/
theorem mu2_row_two_eq_of_row_three_eq {a b : LetterA} {c : Fin 4}
    (h : mu2 a 3 c = mu2 b 3 c) : mu2 a 2 c = mu2 b 2 c := by
  fin_cases c
  · revert h; cases a <;> cases b <;> decide
  · simp
  · revert h; cases a <;> cases b <;> decide
  · simp

/-- In any column `c : Fin 4` of `mu2`, row `1` uniquely determines row `2`. -/
theorem mu2_row_two_eq_of_row_one_eq {a b : LetterA} {c : Fin 4}
    (h : mu2 a 1 c = mu2 b 1 c) : mu2 a 2 c = mu2 b 2 c := by
  fin_cases c
  · revert h; cases a <;> cases b <;> decide
  · simp
  · revert h; cases a <;> cases b <;> decide
  · simp

/-! ### 4. Supertiles `supertile`, `tileT`, `tileS`, and Initial Tables -/

/-- The `2^n × 2^n` supertile `μ^n(a)` generated from a single letter `a : LetterA`. -/
def supertile : (n : ℕ) → LetterA → Pattern LetterA (2 ^ n) (2 ^ n)
  | 0, a => Pattern.singleton a
  | n + 1, a =>
    (muSubst (supertile n a)).castTo
      ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm)
      ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm)

/-- Base supertile `supertile 0 a` is the `1 × 1` singleton `a`. -/
@[simp]
theorem supertile_zero (a : LetterA) : supertile 0 a = Pattern.singleton a := rfl

/-- Recursive unfolding of `supertile (n + 1) a` as `muSubst (supertile n a)` cast to `2^(n+1)`. -/
theorem supertile_succ (n : ℕ) (a : LetterA) :
    supertile (n + 1) a =
      (muSubst (supertile n a)).castTo
        ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm)
        ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm) := rfl

/-- Entrywise bottom-up recursion `μ(μ^n(a))` for `supertile (n + 1) a` via `r / 2` and `r % 2`. -/
theorem supertile_succ_apply (n : ℕ) (a : LetterA) (r c : Fin (2 ^ (n + 1))) :
    supertile (n + 1) a r c =
      mu (supertile n a ⟨r.1 / 2, by omega⟩ ⟨c.1 / 2, by omega⟩)
        ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩ := rfl

private theorem div_two_mod_eq_mod_two_mul_div_two (x k : ℕ) :
    (x / 2) % k = (x % (2 * k)) / 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hdiv := Nat.div_add_mod x (2 * k)
    have hrem : x % (2 * k) < 2 * k := Nat.mod_lt x (by omega)
    have hx : x = 2 * (k * (x / (2 * k))) + x % (2 * k) := by
      rw [← Nat.mul_assoc]
      exact hdiv.symm
    have hx2 : x / 2 = k * (x / (2 * k)) + (x % (2 * k)) / 2 := by
      conv_lhs => rw [hx]
      exact Nat.mul_add_div (by omega) (k * (x / (2 * k))) (x % (2 * k))
    rw [hx2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Dividing `x < 2 ^ (n + 1)` by `2 ^ n` yields a quotient `< 2`. -/
theorem div_two_pow_lt_two {n x : ℕ} (hx : x < 2 ^ (n + 1)) : x / 2 ^ n < 2 := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]
  rw [Nat.pow_succ] at hx
  omega

/-- Entrywise top-down quadrant recursion `μ^n(μ(a))` for `supertile (n + 1) a` via `r / 2^n`
and `r % 2^n`. -/
theorem supertile_succ_quadrant (n : ℕ) (a : LetterA) (r c : Fin (2 ^ (n + 1))) :
    supertile (n + 1) a r c =
      supertile n (mu a ⟨r.1 / 2 ^ n, div_two_pow_lt_two r.2⟩
        ⟨c.1 / 2 ^ n, div_two_pow_lt_two c.2⟩)
        ⟨r.1 % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
        ⟨c.1 % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ := by
  induction n generalizing a with
  | zero =>
    rw [supertile_succ_apply, supertile_zero, supertile_zero, Pattern.singleton_apply,
      Pattern.singleton_apply]
    have hr_fin : (⟨r.1 % 2, by omega⟩ : Fin 2) = ⟨r.1 / 2 ^ 0, div_two_pow_lt_two r.2⟩ :=
      Fin.ext (by dsimp only; omega)
    have hc_fin : (⟨c.1 % 2, by omega⟩ : Fin 2) = ⟨c.1 / 2 ^ 0, div_two_pow_lt_two c.2⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hr_fin, hc_fin]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) * 2 := Nat.pow_succ 2 (n + 1)
    have hr2 : r.1 / 2 < 2 ^ (n + 1) := by have := r.2; omega
    have hc2 : c.1 / 2 < 2 ^ (n + 1) := by have := c.2; omega
    rw [supertile_succ_apply (n + 1) a r c]
    rw [ih a ⟨r.1 / 2, hr2⟩ ⟨c.1 / 2, hc2⟩]
    rw [supertile_succ_apply n
      (mu a ⟨r.1 / 2 ^ (n + 1), div_two_pow_lt_two r.2⟩
        ⟨c.1 / 2 ^ (n + 1), div_two_pow_lt_two c.2⟩)
      ⟨r.1 % 2 ^ (n + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      ⟨c.1 % 2 ^ (n + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩]
    dsimp only
    have hr_div_val : (r.1 / 2) / 2 ^ n = r.1 / 2 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, ← hpow]
    have hc_div_val : (c.1 / 2) / 2 ^ n = c.1 / 2 ^ (n + 1) := by
      rw [Nat.div_div_eq_div_mul, ← hpow]
    have hr_mid_val : (r.1 / 2) % 2 ^ n = (r.1 % 2 ^ (n + 1)) / 2 := by
      rw [hpow, div_two_mod_eq_mod_two_mul_div_two]
    have hc_mid_val : (c.1 / 2) % 2 ^ n = (c.1 % 2 ^ (n + 1)) / 2 := by
      rw [hpow, div_two_mod_eq_mod_two_mul_div_two]
    have hr_mod_val : r.1 % 2 = (r.1 % 2 ^ (n + 1)) % 2 := by
      rw [hpow, Nat.mod_mod_of_dvd r.1 (Nat.dvd_mul_right 2 (2 ^ n))]
    have hc_mod_val : c.1 % 2 = (c.1 % 2 ^ (n + 1)) % 2 := by
      rw [hpow, Nat.mod_mod_of_dvd c.1 (Nat.dvd_mul_right 2 (2 ^ n))]
    have hr_div : (⟨(r.1 / 2) / 2 ^ n, div_two_pow_lt_two hr2⟩ : Fin 2) =
        ⟨r.1 / 2 ^ (n + 1), div_two_pow_lt_two r.2⟩ := Fin.ext hr_div_val
    have hc_div : (⟨(c.1 / 2) / 2 ^ n, div_two_pow_lt_two hc2⟩ : Fin 2) =
        ⟨c.1 / 2 ^ (n + 1), div_two_pow_lt_two c.2⟩ := Fin.ext hc_div_val
    have hr_mid : (⟨(r.1 / 2) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) =
        ⟨(r.1 % 2 ^ (n + 1)) / 2, by omega⟩ := Fin.ext hr_mid_val
    have hc_mid : (⟨(c.1 / 2) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) =
        ⟨(c.1 % 2 ^ (n + 1)) / 2, by omega⟩ := Fin.ext hc_mid_val
    have hr_mod : (⟨r.1 % 2, by omega⟩ : Fin 2) = ⟨(r.1 % 2 ^ (n + 1)) % 2, by omega⟩ :=
      Fin.ext hr_mod_val
    have hc_mod : (⟨c.1 % 2, by omega⟩ : Fin 2) = ⟨(c.1 % 2 ^ (n + 1)) % 2, by omega⟩ :=
      Fin.ext hc_mod_val
    rw [hr_div, hc_div, hr_mid, hc_mid, hr_mod, hc_mod]

/-- Top-left `2^n × 2^n` quadrant of `supertile (n + 1) a` equals `supertile n (mu a 0 0)`. -/
theorem supertile_succ_topLeft (n : ℕ) (a : LetterA) :
    (supertile (n + 1) a).subpattern 0 0 (2 ^ n) (2 ^ n)
      (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) =
      supertile n (mu a 0 0) := by
  have hpow := Nat.pow_succ 2 n
  ext i j
  rw [Pattern.subpattern_apply, supertile_succ_quadrant]
  dsimp only
  have hi_div :
      (⟨(0 + i.1) / 2 ^ n, div_two_pow_lt_two (by have := i.2; omega)⟩ : Fin 2) = 0 :=
    Fin.ext (by dsimp only; rw [Nat.zero_add]; exact Nat.div_eq_of_lt i.2)
  have hj_div :
      (⟨(0 + j.1) / 2 ^ n, div_two_pow_lt_two (by have := j.2; omega)⟩ : Fin 2) = 0 :=
    Fin.ext (by dsimp only; rw [Nat.zero_add]; exact Nat.div_eq_of_lt j.2)
  have hi_mod : (⟨(0 + i.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = i :=
    Fin.ext (by dsimp only; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt i.2)
  have hj_mod : (⟨(0 + j.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = j :=
    Fin.ext (by dsimp only; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt j.2)
  rw [hi_div, hj_div, hi_mod, hj_mod]

/-- Top-right `2^n × 2^n` quadrant of `supertile (n + 1) a` equals `supertile n (mu a 0 1)`. -/
theorem supertile_succ_topRight (n : ℕ) (a : LetterA) :
    (supertile (n + 1) a).subpattern 0 (2 ^ n) (2 ^ n) (2 ^ n)
      (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) =
      supertile n (mu a 0 1) := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hpow := Nat.pow_succ 2 n
  ext i j
  rw [Pattern.subpattern_apply, supertile_succ_quadrant]
  dsimp only
  have hi_div :
      (⟨(0 + i.1) / 2 ^ n, div_two_pow_lt_two (by have := i.2; omega)⟩ : Fin 2) = 0 :=
    Fin.ext (by dsimp only; rw [Nat.zero_add]; exact Nat.div_eq_of_lt i.2)
  have hj_div :
      (⟨(2 ^ n + j.1) / 2 ^ n, div_two_pow_lt_two (by have := j.2; omega)⟩ : Fin 2) = 1 :=
    Fin.ext (by dsimp only; rw [Nat.add_comm, Nat.add_div_right _ hpos, Nat.div_eq_of_lt j.2]; rfl)
  have hi_mod : (⟨(0 + i.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = i :=
    Fin.ext (by dsimp only; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt i.2)
  have hj_mod : (⟨(2 ^ n + j.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = j :=
    Fin.ext (by dsimp only; rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.2])
  rw [hi_div, hj_div, hi_mod, hj_mod]

/-- Bottom-left `2^n × 2^n` quadrant of `supertile (n + 1) a` equals `supertile n (mu a 1 0)`. -/
theorem supertile_succ_botLeft (n : ℕ) (a : LetterA) :
    (supertile (n + 1) a).subpattern (2 ^ n) 0 (2 ^ n) (2 ^ n)
      (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) =
      supertile n (mu a 1 0) := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hpow := Nat.pow_succ 2 n
  ext i j
  rw [Pattern.subpattern_apply, supertile_succ_quadrant]
  dsimp only
  have hi_div :
      (⟨(2 ^ n + i.1) / 2 ^ n, div_two_pow_lt_two (by have := i.2; omega)⟩ : Fin 2) = 1 :=
    Fin.ext (by dsimp only; rw [Nat.add_comm, Nat.add_div_right _ hpos, Nat.div_eq_of_lt i.2]; rfl)
  have hj_div :
      (⟨(0 + j.1) / 2 ^ n, div_two_pow_lt_two (by have := j.2; omega)⟩ : Fin 2) = 0 :=
    Fin.ext (by dsimp only; rw [Nat.zero_add]; exact Nat.div_eq_of_lt j.2)
  have hi_mod : (⟨(2 ^ n + i.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = i :=
    Fin.ext (by dsimp only; rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.2])
  have hj_mod : (⟨(0 + j.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = j :=
    Fin.ext (by dsimp only; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt j.2)
  rw [hi_div, hj_div, hi_mod, hj_mod]

/-- Bottom-right `2^n × 2^n` quadrant of `supertile (n + 1) a` equals `supertile n (mu a 1 1)`. -/
theorem supertile_succ_botRight (n : ℕ) (a : LetterA) :
    (supertile (n + 1) a).subpattern (2 ^ n) (2 ^ n) (2 ^ n) (2 ^ n)
      (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) =
      supertile n (mu a 1 1) := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hpow := Nat.pow_succ 2 n
  ext i j
  rw [Pattern.subpattern_apply, supertile_succ_quadrant]
  dsimp only
  have hi_div :
      (⟨(2 ^ n + i.1) / 2 ^ n, div_two_pow_lt_two (by have := i.2; omega)⟩ : Fin 2) = 1 :=
    Fin.ext (by dsimp only; rw [Nat.add_comm, Nat.add_div_right _ hpos, Nat.div_eq_of_lt i.2]; rfl)
  have hj_div :
      (⟨(2 ^ n + j.1) / 2 ^ n, div_two_pow_lt_two (by have := j.2; omega)⟩ : Fin 2) = 1 :=
    Fin.ext (by dsimp only; rw [Nat.add_comm, Nat.add_div_right _ hpos, Nat.div_eq_of_lt j.2]; rfl)
  have hi_mod : (⟨(2 ^ n + i.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = i :=
    Fin.ext (by dsimp only; rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.2])
  have hj_mod : (⟨(2 ^ n + j.1) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ : Fin (2 ^ n)) = j :=
    Fin.ext (by dsimp only; rw [Nat.add_mod_left, Nat.mod_eq_of_lt j.2])
  rw [hi_div, hj_div, hi_mod, hj_mod]

/-- The `2^n × 2^n` paperfolding supertile `T_n := μ^n(N)` over `LetterA`. -/
def tileT (n : ℕ) : Pattern LetterA (2 ^ n) (2 ^ n) :=
  supertile n .N

/-- Base case `tileT 0 = Pattern.singleton .N`. -/
@[simp]
theorem tileT_zero : tileT 0 = Pattern.singleton .N := rfl

/-- Top-left `2^n × 2^n` quadrant of `tileT (n + 1)` equals `supertile n .I`. -/
theorem tileT_succ_topLeft (n : ℕ) :
    (tileT (n + 1)).subpattern 0 0 (2 ^ n) (2 ^ n)
      (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) = supertile n .I :=
  supertile_succ_topLeft n .N

/-- Top-right `2^n × 2^n` quadrant of `tileT (n + 1)` equals `tileT n`. -/
theorem tileT_succ_topRight (n : ℕ) :
    (tileT (n + 1)).subpattern 0 (2 ^ n) (2 ^ n) (2 ^ n)
      (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) = tileT n :=
  supertile_succ_topRight n .N

/-- Bottom-left `2^n × 2^n` quadrant of `tileT (n + 1)` equals `supertile n .P`. -/
theorem tileT_succ_botLeft (n : ℕ) :
    (tileT (n + 1)).subpattern (2 ^ n) 0 (2 ^ n) (2 ^ n)
      (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) = supertile n .P :=
  supertile_succ_botLeft n .N

/-- Bottom-right `2^n × 2^n` quadrant of `tileT (n + 1)` equals `supertile n .L`. -/
theorem tileT_succ_botRight (n : ℕ) :
    (tileT (n + 1)).subpattern (2 ^ n) (2 ^ n) (2 ^ n) (2 ^ n)
      (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) =
      supertile n .L :=
  supertile_succ_botRight n .N

/-- The `2^n × 2^n` coded paperfolding pattern `S_n` over `LetterB`, defined by `S_{n+1} = φ(T_n)`
for `n ≥ 0` and seeded at `n = 0` by the top-right cell `.b3`. -/
def tileS : (n : ℕ) → Pattern LetterB (2 ^ n) (2 ^ n)
  | 0 => Pattern.singleton .b3
  | n + 1 =>
    (phiSubst (tileT n)).castTo
      ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm)
      ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm)

/-- Base case `tileS 0 = Pattern.singleton .b3`. -/
@[simp]
theorem tileS_zero : tileS 0 = Pattern.singleton .b3 := rfl

/-- Recursive formula `tileS (n + 1) = φ(tileT n)` cast to `2^(n+1) × 2^(n+1)`. -/
theorem tileS_succ (n : ℕ) :
    tileS (n + 1) =
      (phiSubst (tileT n)).castTo
        ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm)
        ((Nat.mul_comm 2 (2 ^ n)).trans (Nat.pow_succ 2 n).symm) := rfl

/-- For `1 ≤ n`, `tileS n` equals `φ(tileT (n - 1))` cast to `2^n × 2^n`. -/
theorem tileS_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    tileS n =
      (phiSubst (tileT (n - 1))).castTo
        (by cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm])
        (by cases n with | zero => omega | succ m => simp [Nat.pow_succ, Nat.mul_comm]) := by
  cases n with
  | zero => omega
  | succ m => rfl

/-- Every entry of `tileS n` equals `letterAToB` applied to the corresponding entry of `tileT n`. -/
theorem tileS_apply_eq_letterAToB_tileT (n : ℕ) (r c : Fin (2 ^ n)) :
    tileS n r c = letterAToB (tileT n r c) := by
  cases n with
  | zero =>
    fin_cases r
    fin_cases c
    rfl
  | succ m =>
    have hpow := Nat.pow_succ 2 m
    exact (letterAToB_mu_apply (tileT m ⟨r.1 / 2, by have := r.2; omega⟩
      ⟨c.1 / 2, by have := c.2; omega⟩)
      ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩).symm

/-- Top-right `2^n × 2^n` quadrant of `tileS (n + 1)` equals `tileS n`. -/
theorem tileS_succ_topRight (n : ℕ) :
    (tileS (n + 1)).subpattern 0 (2 ^ n) (2 ^ n) (2 ^ n)
      (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega) = tileS n := by
  ext i j
  rw [Pattern.subpattern_apply, tileS_apply_eq_letterAToB_tileT, tileS_apply_eq_letterAToB_tileT]
  congr 1
  have hT := congr_fun₂ (congr_arg Pattern.entry (tileT_succ_topRight n)) i j
  simpa only [Pattern.subpattern_apply] using hT

/-- Helper constructing a length-4 row or column lookup on `Fin 4`. -/
def mkVec4 {α : Type*} (a0 a1 a2 a3 : α) : Fin 4 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨_, _⟩ => a3

/-- Helper constructing a length-8 row or column lookup on `Fin 8`. -/
def mkVec8 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : Fin 8 → α
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5 | ⟨6, _⟩ => a6 | ⟨_, _⟩ => a7

/-- Explicit `2 × 2` table for the initial coded pattern `S_1`. -/
def fig4S1 : Pattern LetterB 2 2 :=
  Pattern.mk2x2 .b2 .b3 .b3 .b3

/-- Explicit `4 × 4` table for the second coded pattern `S_2`. -/
def fig4S2 : Pattern LetterB 4 4 where
  entry := mkVec4
    (mkVec4 .b2 .b1 .b2 .b3)
    (mkVec4 .b2 .b0 .b3 .b3)
    (mkVec4 .b3 .b2 .b3 .b0)
    (mkVec4 .b3 .b3 .b3 .b1)

/-- Explicit `8 × 8` table for the third coded pattern `S_3`. -/
def fig4S3 : Pattern LetterB 8 8 where
  entry := mkVec8
    (mkVec8 .b2 .b1 .b0 .b3 .b2 .b1 .b2 .b3)
    (mkVec8 .b2 .b0 .b1 .b3 .b2 .b0 .b3 .b3)
    (mkVec8 .b3 .b2 .b1 .b0 .b3 .b2 .b3 .b0)
    (mkVec8 .b2 .b2 .b0 .b0 .b3 .b3 .b3 .b1)
    (mkVec8 .b2 .b1 .b2 .b3 .b2 .b1 .b0 .b3)
    (mkVec8 .b3 .b1 .b2 .b2 .b3 .b1 .b0 .b2)
    (mkVec8 .b3 .b2 .b3 .b0 .b3 .b2 .b1 .b0)
    (mkVec8 .b3 .b3 .b3 .b1 .b3 .b3 .b1 .b1)

/-- Verification that `tileS 1` matches the `2 × 2` table `fig4S1`. -/
theorem tileS_one_eq_fig4S1 : tileS 1 = fig4S1 := by decide

/-- Verification that `tileS 2` matches the `4 × 4` table `fig4S2`. -/
theorem tileS_two_eq_fig4S2 : tileS 2 = fig4S2 := by decide

/-- Verification that `tileS 3` matches the `8 × 8` table `fig4S3`. -/
theorem tileS_three_eq_fig4S3 : tileS 3 = fig4S3 := by decide

/-! ### 5. Infinite Limit Grids `InfPattern`, `infT`, and `infS` -/

/-- Negative column indices `{c : ℤ // c < 0}` extending leftward from the top-right corner `-1`. -/
abbrev NegInt : Type := {c : ℤ // c < 0}

/-- An infinite 2-dimensional grid anchored at its top-right corner `(0, -1)`, indexed by
nonnegative row `r : ℕ` downward and negative column `c : NegInt` leftward. -/
abbrev InfPattern (α : Type*) : Type _ := ℕ → NegInt → α

/-- Infinite `2 × 2` block substitution on `InfPattern`, using Euclidean division and remainder
by `2` so each cell `(2 * r + u, 2 * c + v)` with `u, v ∈ {0, 1}` reads block `(r, c)`. -/
def infBlockSubst {α β : Type*} (σ : α → Pattern β 2 2) (X : InfPattern α) : InfPattern β :=
  fun r c ↦
    σ (X (r / 2) ⟨c.1 / 2, by omega⟩) ⟨r % 2, by omega⟩ ⟨(c.1 % 2).toNat, by omega⟩

/-- Pointwise evaluation of `infBlockSubst`. -/
@[simp]
theorem infBlockSubst_apply {α β : Type*} (σ : α → Pattern β 2 2) (X : InfPattern α)
    (r : ℕ) (c : NegInt) :
    infBlockSubst σ X r c =
      σ (X (r / 2) ⟨c.1 / 2, by omega⟩) ⟨r % 2, by omega⟩ ⟨(c.1 % 2).toNat, by omega⟩ := rfl

private theorem lt_two_pow_self (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    rw [Nat.pow_succ]
    omega

/-- For `c < 2 ^ n`, subtracting `2 ^ n` in `ℤ` yields a strictly negative integer. -/
theorem sub_two_pow_lt_zero {n c : ℕ} (hc : c < 2 ^ n) : (c : ℤ) - 2 ^ n < 0 := by
  have hcast : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  omega

/-- Bound `r < 2 ^ (r + (-c.1).toNat)` used to evaluate `infT` at `(r, c)`. -/
theorem infT_row_lt (r : ℕ) (c : NegInt) : r < 2 ^ (r + (-c.1).toNat) :=
  Nat.lt_of_le_of_lt (Nat.le_add_right r _) (lt_two_pow_self _)

/-- Bound `(c.1 + 2 ^ (r + (-c.1).toNat)).toNat < 2 ^ (r + (-c.1).toNat)` for `infT`. -/
theorem infT_col_lt (r : ℕ) (c : NegInt) :
    (c.1 + ((2 ^ (r + (-c.1).toNat) : ℕ) : ℤ)).toNat < 2 ^ (r + (-c.1).toNat) := by
  have hk : r + (-c.1).toNat < 2 ^ (r + (-c.1).toNat) := lt_two_pow_self _
  have hc := c.2
  omega

/-- The infinite 2-dimensional paperfolding supertile limit `T : InfPattern LetterA`, obtained
by evaluating `tileT k` on any top-right `2^k × 2^k` window covering `(r, c)`. -/
def infT : InfPattern LetterA :=
  fun r c ↦
    let k := r + (-c.1).toNat
    tileT k ⟨r, infT_row_lt r c⟩ ⟨(c.1 + ((2 ^ k : ℕ) : ℤ)).toNat, infT_col_lt r c⟩

private theorem tileT_window_succ (n r₀ : ℕ) (c₀ : NegInt)
    (hr : r₀ < 2 ^ n) (hc : 0 ≤ c₀.1 + ((2 ^ n : ℕ) : ℤ)) :
    tileT (n + 1)
      ⟨r₀, Nat.lt_trans hr (by rw [Nat.pow_succ]; omega)⟩
      ⟨(c₀.1 + ((2 ^ (n + 1) : ℕ) : ℤ)).toNat, by
        have := c₀.2; have := Nat.pow_succ 2 n; omega⟩ =
      tileT n ⟨r₀, hr⟩ ⟨(c₀.1 + ((2 ^ n : ℕ) : ℤ)).toNat, by have := c₀.2; omega⟩ := by
  have htop := congr_fun₂ (congr_arg Pattern.entry (tileT_succ_topRight n))
    ⟨r₀, hr⟩ ⟨(c₀.1 + ((2 ^ n : ℕ) : ℤ)).toNat, by have := c₀.2; omega⟩
  simp only [Pattern.subpattern_apply] at htop
  rw [← htop]
  have hr_eq : (⟨r₀, Nat.lt_trans hr (by rw [Nat.pow_succ]; omega)⟩ : Fin (2 ^ (n + 1))) =
      ⟨0 + r₀, by have := Nat.pow_succ 2 n; omega⟩ := Fin.ext (by dsimp only; omega)
  have hc_eq : (⟨(c₀.1 + ((2 ^ (n + 1) : ℕ) : ℤ)).toNat,
        by have := c₀.2; have := Nat.pow_succ 2 n; omega⟩ : Fin (2 ^ (n + 1))) =
      ⟨2 ^ n + (c₀.1 + ((2 ^ n : ℕ) : ℤ)).toNat,
        by have := c₀.2; have := Nat.pow_succ 2 n; omega⟩ :=
    Fin.ext (by dsimp only; have := Nat.pow_succ 2 n; omega)
  rw [hr_eq, hc_eq]

private theorem tileT_window_add (n d r₀ : ℕ) (c₀ : NegInt)
    (hr : r₀ < 2 ^ n) (hc : 0 ≤ c₀.1 + ((2 ^ n : ℕ) : ℤ)) :
    tileT (n + d)
      ⟨r₀, Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n d))⟩
      ⟨(c₀.1 + ((2 ^ (n + d) : ℕ) : ℤ)).toNat, by
        have := c₀.2
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right n d)
        omega⟩ =
      tileT n ⟨r₀, hr⟩ ⟨(c₀.1 + ((2 ^ n : ℕ) : ℤ)).toNat, by have := c₀.2; omega⟩ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hr_d : r₀ < 2 ^ (n + d) :=
      Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n d))
    have hc_d : 0 ≤ c₀.1 + ((2 ^ (n + d) : ℕ) : ℤ) := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_right n d)
      omega
    exact (tileT_window_succ (n + d) r₀ c₀ hr_d hc_d).trans ih

private theorem tileT_window_eq_of_le {n m : ℕ} (hnm : n ≤ m) (r₀ : ℕ) (c₀ : NegInt)
    (hr : r₀ < 2 ^ n) (hc : 0 ≤ c₀.1 + ((2 ^ n : ℕ) : ℤ)) :
    tileT m
      ⟨r₀, Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) hnm)⟩
      ⟨(c₀.1 + ((2 ^ m : ℕ) : ℤ)).toNat, by
        have := c₀.2
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hnm
        omega⟩ =
      tileT n ⟨r₀, hr⟩ ⟨(c₀.1 + ((2 ^ n : ℕ) : ℤ)).toNat, by have := c₀.2; omega⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact tileT_window_add n d r₀ c₀ hr hc

/-- Every finite supertile `tileT n` coincides with the top-right `2^n × 2^n` window
`[0, 2^n) × [-2^n, 0)` of the infinite limit `infT`. -/
theorem tileT_eq_infT_window (n : ℕ) (r c : Fin (2 ^ n)) :
    tileT n r c = infT r.1 ⟨(c.1 : ℤ) - 2 ^ n, sub_two_pow_lt_zero c.2⟩ := by
  have hcast_n : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  let c₀ : NegInt := ⟨(c.1 : ℤ) - 2 ^ n, sub_two_pow_lt_zero c.2⟩
  let k := r.1 + (-c₀.1).toNat
  have hc₀_n : 0 ≤ c₀.1 + ((2 ^ n : ℕ) : ℤ) := by dsimp [c₀]; omega
  have hc₀_k : 0 ≤ c₀.1 + ((2 ^ k : ℕ) : ℤ) := by
    have hk : k < 2 ^ k := lt_two_pow_self k
    have hc_neg := c₀.2
    omega
  have hn_max := tileT_window_eq_of_le (Nat.le_max_left n k) r.1 c₀ r.2 hc₀_n
  have hk_max := tileT_window_eq_of_le (Nat.le_max_right n k) r.1 c₀ (infT_row_lt r.1 c₀) hc₀_k
  have hc_eq : (⟨(c₀.1 + ((2 ^ n : ℕ) : ℤ)).toNat, by have := c₀.2; omega⟩ : Fin (2 ^ n)) = c :=
    Fin.ext (by dsimp [c₀]; omega)
  exact (congr_arg (tileT n r) hc_eq.symm).trans (hn_max.symm.trans hk_max)

/-- Top-right corner `(0, -1)` of `infT` equals `.N`. -/
@[simp]
theorem infT_topRight : infT 0 ⟨-1, by omega⟩ = .N := by
  have h := tileT_eq_infT_window 0 0 0
  simpa using h.symm

/-- `infT` is a fixed point of the `2 × 2` block substitution `infBlockSubst mu`. -/
@[simp]
theorem infBlockSubst_mu_infT : infBlockSubst mu infT = infT := by
  funext r c
  let n := r + (-c.1).toNat
  have hcast_n : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
  have hcast_n1 : ((2 ^ (n + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (n + 1) := by push_cast; rfl
  have hpow_nat : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hr : r < 2 ^ n := infT_row_lt r c
  have hr1 : r < 2 ^ (n + 1) := by omega
  have hc_pow : 0 ≤ c.1 + ((2 ^ n : ℕ) : ℤ) := by
    have hn : n < 2 ^ n := lt_two_pow_self n
    have := c.2
    omega
  let cNat := (c.1 + ((2 ^ (n + 1) : ℕ) : ℤ)).toNat
  have hcNat_lt : cNat < 2 ^ (n + 1) := by have := c.2; omega
  have hcNat2_lt : cNat / 2 < 2 ^ n := by omega
  have hcNat_val : (cNat : ℤ) - 2 ^ (n + 1) = c.1 := by dsimp [cNat]; omega
  have hc_sub : (⟨(cNat : ℤ) - 2 ^ (n + 1), sub_two_pow_lt_zero hcNat_lt⟩ : NegInt) = c :=
    Subtype.ext hcNat_val
  rw [← hc_sub, ← tileT_eq_infT_window (n + 1) ⟨r, hr1⟩ ⟨cNat, hcNat_lt⟩]
  rw [tileT, supertile_succ_apply]
  change _ = mu (tileT n ⟨r / 2, by omega⟩ ⟨cNat / 2, hcNat2_lt⟩)
    ⟨r % 2, by omega⟩ ⟨cNat % 2, by omega⟩
  rw [tileT_eq_infT_window n ⟨r / 2, by omega⟩ ⟨cNat / 2, hcNat2_lt⟩]
  rw [hc_sub, infBlockSubst_apply]
  dsimp only
  have hdiv_sub :
      (⟨((cNat / 2 : ℕ) : ℤ) - 2 ^ n, sub_two_pow_lt_zero hcNat2_lt⟩ : NegInt) =
        ⟨c.1 / 2, by have := c.2; omega⟩ :=
    Subtype.ext (by dsimp only; omega)
  have hmod_fin : (⟨cNat % 2, by omega⟩ : Fin 2) = ⟨(c.1 % 2).toNat, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hdiv_sub, hmod_fin]

/-- `infT` is the unique infinite grid fixed by `infBlockSubst mu` whose top-right entry
`(0, -1)` is `.N`. -/
theorem eq_infT_of_fixedPoint {X : InfPattern LetterA}
    (hfix : infBlockSubst mu X = X) (hN : X 0 ⟨-1, by omega⟩ = .N) : X = infT := by
  have hwin : ∀ (n : ℕ) (r c : Fin (2 ^ n)),
      X r.1 ⟨(c.1 : ℤ) - 2 ^ n, sub_two_pow_lt_zero c.2⟩ = tileT n r c := by
    intro n
    induction n with
    | zero =>
      intro r c
      fin_cases r
      fin_cases c
      simpa using hN
    | succ n ih =>
      intro r c
      have hcast_n : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
      have hcast_n1 : ((2 ^ (n + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (n + 1) := by push_cast; rfl
      have hpow_nat : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hr2 : r.1 / 2 < 2 ^ n := by have := r.2; omega
      have hc2 : c.1 / 2 < 2 ^ n := by have := c.2; omega
      conv_lhs => rw [← hfix]
      rw [infBlockSubst_apply]
      have hc_arg : (⟨((c.1 : ℤ) - 2 ^ (n + 1)) / 2, by have := sub_two_pow_lt_zero c.2; omega⟩ :
          NegInt) = ⟨((c.1 / 2 : ℕ) : ℤ) - 2 ^ n, sub_two_pow_lt_zero hc2⟩ :=
        Subtype.ext (by dsimp only; omega)
      have hm_arg : (⟨(((c.1 : ℤ) - 2 ^ (n + 1)) % 2).toNat, by omega⟩ : Fin 2) =
          ⟨c.1 % 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hc_arg, hm_arg, ih ⟨r.1 / 2, hr2⟩ ⟨c.1 / 2, hc2⟩]
      rfl
  funext r c
  let k := r + (-c.1).toNat
  have hcast_k : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have hr : r < 2 ^ k := infT_row_lt r c
  have hc_lt : (c.1 + ((2 ^ k : ℕ) : ℤ)).toNat < 2 ^ k := infT_col_lt r c
  have hc_pow : 0 ≤ c.1 + ((2 ^ k : ℕ) : ℤ) := by
    have hk : k < 2 ^ k := lt_two_pow_self k
    have := c.2
    omega
  let cFin : Fin (2 ^ k) := ⟨(c.1 + ((2 ^ k : ℕ) : ℤ)).toNat, hc_lt⟩
  have hc_sub : (⟨(cFin.1 : ℤ) - 2 ^ k, sub_two_pow_lt_zero cFin.2⟩ : NegInt) = c :=
    Subtype.ext (by dsimp [cFin]; omega)
  rw [← hc_sub, hwin k ⟨r, hr⟩ cFin, tileT_eq_infT_window k ⟨r, hr⟩ cFin]

/-- The infinite coded 2-dimensional paperfolding grid `S := φ(T) : InfPattern LetterB`. -/
def infS : InfPattern LetterB :=
  infBlockSubst phi infT

/-- Every entry of `infS` equals `letterAToB` applied to the corresponding entry of `infT`. -/
theorem infS_apply_eq_letterAToB_infT (r : ℕ) (c : NegInt) :
    infS r c = letterAToB (infT r c) := by
  conv_rhs => rw [← infBlockSubst_mu_infT]
  rw [infS, infBlockSubst_apply, infBlockSubst_apply, letterAToB_mu_apply]

/-- Top-right corner `(0, -1)` of `infS` equals `.b3`. -/
@[simp]
theorem infS_topRight : infS 0 ⟨-1, by omega⟩ = .b3 := by
  rw [infS_apply_eq_letterAToB_infT, infT_topRight]
  rfl

/-- For `1 ≤ n`, every finite coded pattern `tileS n` coincides with the top-right `2^n × 2^n`
window `[0, 2^n) × [-2^n, 0)` of the infinite coded grid `infS`. -/
theorem tileS_eq_infS_window {n : ℕ} (hn : 1 ≤ n) (r c : Fin (2 ^ n)) :
    tileS n r c = infS r.1 ⟨(c.1 : ℤ) - 2 ^ n, sub_two_pow_lt_zero c.2⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    have hcast_m : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ m := by push_cast; rfl
    have hcast_m1 : ((2 ^ (m + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (m + 1) := by push_cast; rfl
    have hpow_nat : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hr2 : r.1 / 2 < 2 ^ m := by have := r.2; omega
    have hc2 : c.1 / 2 < 2 ^ m := by have := c.2; omega
    change phi (tileT m ⟨r.1 / 2, hr2⟩ ⟨c.1 / 2, hc2⟩)
      ⟨r.1 % 2, by omega⟩ ⟨c.1 % 2, by omega⟩ = _
    rw [tileT_eq_infT_window m ⟨r.1 / 2, hr2⟩ ⟨c.1 / 2, hc2⟩, infS, infBlockSubst_apply]
    dsimp only
    have hdiv_sub : (⟨((c.1 / 2 : ℕ) : ℤ) - 2 ^ m, sub_two_pow_lt_zero hc2⟩ : NegInt) =
        ⟨((c.1 : ℤ) - 2 ^ (m + 1)) / 2, by have := sub_two_pow_lt_zero c.2; omega⟩ :=
      Subtype.ext (by dsimp only; omega)
    have hmod_fin : (⟨c.1 % 2, by omega⟩ : Fin 2) =
        ⟨(((c.1 : ℤ) - 2 ^ (m + 1)) % 2).toNat, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hdiv_sub, hmod_fin]

/-- Extracts the `m × n` rectangular finite pattern from an infinite grid `X : InfPattern α` with
top-left corner at `(r₀, c₀)`, provided `c₀.1 + n ≤ 0` so all `n` columns remain negative. -/
def InfPattern.subpattern {α : Type*} (X : InfPattern α) (r₀ : ℕ) (c₀ : NegInt)
    (m n : ℕ) (hc : c₀.1 + (n : ℤ) ≤ 0) : Pattern α m n where
  entry i j := X (r₀ + i.1) ⟨c₀.1 + (j.1 : ℤ), by have := j.2; have := c₀.2; omega⟩

/-- Entrywise evaluation of `InfPattern.subpattern`. -/
@[simp]
theorem InfPattern.subpattern_apply {α : Type*} (X : InfPattern α) (r₀ : ℕ) (c₀ : NegInt)
    (m n : ℕ) (hc : c₀.1 + (n : ℤ) ≤ 0) (i : Fin m) (j : Fin n) :
    X.subpattern r₀ c₀ m n hc i j =
      X (r₀ + i.1) ⟨c₀.1 + (j.1 : ℤ), by have := j.2; have := c₀.2; omega⟩ := rfl

/-- Infinite block expansion commutes with aligned even-offset subpattern extraction. -/
theorem infBlockSubst_subpattern_two_mul {α β : Type*} (σ : α → Pattern β 2 2)
    (X : InfPattern α) (r₀ : ℕ) (c₀ : NegInt) (m n : ℕ) (hc : c₀.1 + (n : ℤ) ≤ 0) :
    (infBlockSubst σ X).subpattern (2 * r₀) ⟨2 * c₀.1, by have := c₀.2; omega⟩
      (2 * m) (2 * n) (by dsimp; omega) =
      expandBlock σ (X.subpattern r₀ c₀ m n hc) := by
  ext i j
  simp only [InfPattern.subpattern_apply, infBlockSubst_apply, expandBlock_apply]
  have hr_div : (2 * r₀ + i.1) / 2 = r₀ + i.1 / 2 := by omega
  have hc_div : (⟨(2 * c₀.1 + (j.1 : ℤ)) / 2, by have := c₀.2; have := j.2; omega⟩ : NegInt) =
      ⟨c₀.1 + ((j.1 / 2 : ℕ) : ℤ), by have := c₀.2; have := j.2; omega⟩ :=
    Subtype.ext (by dsimp only; omega)
  have hr_mod : (⟨(2 * r₀ + i.1) % 2, by omega⟩ : Fin 2) = ⟨i.1 % 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hc_mod : (⟨((2 * c₀.1 + (j.1 : ℤ)) % 2).toNat, by omega⟩ : Fin 2) = ⟨j.1 % 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hr_div, hc_div, hr_mod, hc_mod]

/-- Every subpattern of `tileT k` with `c₀ < 2^k` coincides with the corresponding subpattern
of `infT` at column `c₀ - 2^k`. -/
theorem tileT_subpattern_eq_infT_subpattern (k r₀ c₀ m n : ℕ)
    (hr : r₀ + m ≤ 2 ^ k) (hc : c₀ + n ≤ 2 ^ k) (hc_lt : c₀ < 2 ^ k) :
    (tileT k).subpattern r₀ c₀ m n hr hc =
      infT.subpattern r₀ ⟨(c₀ : ℤ) - 2 ^ k, sub_two_pow_lt_zero hc_lt⟩ m n
        (by dsimp only; have : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
            omega) := by
  ext i j
  rw [Pattern.subpattern_apply, InfPattern.subpattern_apply, tileT_eq_infT_window]
  congr 1
  exact Subtype.ext (by dsimp only; omega)

/-- Every `m × n` finite window of `infT` already occurs as a subpattern of `tileT k` for
sufficiently large `k`. -/
theorem exists_tileT_subpattern_eq_infT_subpattern (r₀ : ℕ) (c₀ : NegInt) (m n : ℕ)
    (hc : c₀.1 + (n : ℤ) ≤ 0) :
    ∃ (k c₁ : ℕ) (hr₁ : r₀ + m ≤ 2 ^ k) (hc₁ : c₁ + n ≤ 2 ^ k),
      (tileT k).subpattern r₀ c₁ m n hr₁ hc₁ = infT.subpattern r₀ c₀ m n hc := by
  let k := r₀ + m + (-c₀.1).toNat
  have hk_lt : k < 2 ^ k := lt_two_pow_self k
  have hcast_k : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have hc₀_neg := c₀.2
  let c₁ := (c₀.1 + ((2 ^ k : ℕ) : ℤ)).toNat
  have hr₁ : r₀ + m ≤ 2 ^ k := by omega
  have hc₁ : c₁ + n ≤ 2 ^ k := by omega
  have hc₁_lt : c₁ < 2 ^ k := by omega
  refine ⟨k, c₁, hr₁, hc₁, ?_⟩
  rw [tileT_subpattern_eq_infT_subpattern k r₀ c₁ m n hr₁ hc₁ hc₁_lt]
  ext i j
  simp only [InfPattern.subpattern_apply]
  congr 1
  exact Subtype.ext (by dsimp [c₁]; omega)

/-- For `1 ≤ k`, every subpattern of `tileS k` with `c₀ < 2^k` coincides with the corresponding
subpattern of `infS` at column `c₀ - 2^k`. -/
theorem tileS_subpattern_eq_infS_subpattern {k : ℕ} (hk : 1 ≤ k) (r₀ c₀ m n : ℕ)
    (hr : r₀ + m ≤ 2 ^ k) (hc : c₀ + n ≤ 2 ^ k) (hc_lt : c₀ < 2 ^ k) :
    (tileS k).subpattern r₀ c₀ m n hr hc =
      infS.subpattern r₀ ⟨(c₀ : ℤ) - 2 ^ k, sub_two_pow_lt_zero hc_lt⟩ m n
        (by dsimp only; have : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
            omega) := by
  ext i j
  rw [Pattern.subpattern_apply, InfPattern.subpattern_apply, tileS_eq_infS_window hk]
  congr 1
  exact Subtype.ext (by dsimp only; omega)

/-- Every `m × n` finite window of `infS` already occurs as a subpattern of `tileS k` for some
`k ≥ 1`. -/
theorem exists_tileS_subpattern_eq_infS_subpattern (r₀ : ℕ) (c₀ : NegInt) (m n : ℕ)
    (hc : c₀.1 + (n : ℤ) ≤ 0) :
    ∃ (k c₁ : ℕ) (_ : 1 ≤ k) (hr₁ : r₀ + m ≤ 2 ^ k) (hc₁ : c₁ + n ≤ 2 ^ k),
      (tileS k).subpattern r₀ c₁ m n hr₁ hc₁ = infS.subpattern r₀ c₀ m n hc := by
  let k := r₀ + m + (-c₀.1).toNat
  have hk_lt : k < 2 ^ k := lt_two_pow_self k
  have hcast_k : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have hc₀_neg := c₀.2
  have hk_pos : 1 ≤ k := by omega
  let c₁ := (c₀.1 + ((2 ^ k : ℕ) : ℤ)).toNat
  have hr₁ : r₀ + m ≤ 2 ^ k := by omega
  have hc₁ : c₁ + n ≤ 2 ^ k := by omega
  have hc₁_lt : c₁ < 2 ^ k := by omega
  refine ⟨k, c₁, hk_pos, hr₁, hc₁, ?_⟩
  rw [tileS_subpattern_eq_infS_subpattern hk_pos r₀ c₁ m n hr₁ hc₁ hc₁_lt]
  ext i j
  simp only [InfPattern.subpattern_apply]
  congr 1
  exact Subtype.ext (by dsimp [c₁]; omega)

end Papers.arxiv_2409_03068
