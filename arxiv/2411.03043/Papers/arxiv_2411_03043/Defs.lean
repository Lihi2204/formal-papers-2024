module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Konstantin Kovalyov, "Axiomatization of Büchi arithmetic", arXiv:2411.03043,
https://arxiv.org/abs/2411.03043. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.ModelTheory.Buchi.Language

/-!
# Kovalyov's Axiomatization $\mathsf{T_{BA}}_p$ of Base-$p$ Büchi Arithmetic

This module defines the iterated base-$2$ exponential tower `iterTwo` ($2_m^k$), the explicit
first-order sentences of Kovalyov's axiomatization $\mathsf{T_{BA}}_p$ (`buchiAxioms p`) in
`FirstOrder.Language.buchi`, their `@[simp, grind =]` realization characterizations in arbitrary
`Language.buchi.Structure M` carriers, theory-membership equivalences, and positive/negative
sanity checks on `ℕ` and non-standard structures.

## Main declarations

- `Papers.arxiv_2411_03043.iterTwo`, `iterTwo_def`, `iterTwo_zero`, `iterTwo_succ`,
  `iterTwo_eq_iterate`, `iterTwo_pos`, `iterTwo_strictMono_right`, `iterTwo_mono_left`,
  `iterTwo_four_mul_le`: iterated base-$2$ exponential tower $2_m^k$ and product-absorption bound.
- `Papers.arxiv_2411_03043.buchiNumeral`, `Papers.arxiv_2411_03043.buchiNsmul`,
  `Papers.arxiv_2411_03043.conjRange`: general semantic numeral/scalar evaluation and
  computable bounded conjunction over `Language.buchi`.
- `Papers.arxiv_2411_03043.axiomS0`, `axiomS1`, `axiomS2`, `axiomA0`, `axiomA1`,
  `axiomV0`, `axiomV1`, `axiomV2`, `axiomV3Step`, `axiomV3`, `boundNum`, `axiomBound`,
  `buchiAxioms`: Kovalyov's axioms `(S0)–(S2)`, `(A0)–(A1)`, `(V0)–(V3)`, and `(Bound_φ)` schema.
- `realize_axiomS0` through `realize_axiomV3`, `realize_axiomBound`, `axiomS0_mem_buchiAxioms`
  through `axiomBound_mem_buchiAxioms`, `mem_buchiAxioms_iff`, `models_buchiAxioms_iff`:
  realization semantics and membership characterizations.
- Sanity checks: `powVal_two_zero`, `iterTwo_three_one`, `iterTwo_four_one`,
  `not_iterTwo_three_mul_le`, `buchiStructureNat_realize_core_axioms`,
  `evenStepNatStructure_not_realize_axiomS2`, `buchiStructureNat_three_not_realize_axiomV2_two`.

## Source correspondence

- `main.tex` (`arXiv:2411.03043`):
  - Introduction (`lines 80–83`): `iterTwo`, `boundNum`, `axiomBound`.
  - Section 2 (`lines 141–160`): `axiomS0` (`(S0)`), `axiomS1` (`(S1)`), `axiomS2` (`(S2)`),
    `axiomA0` (`(A0)`), `axiomA1` (`(A1)`), `axiomV0` (`(V0)`), `axiomV1` (`(V1)`),
    `axiomV2` (`(V2)`), `axiomV3` (`(V3)`), `axiomBound` (`(Bound_φ)`), and `buchiAxioms`
    ($\mathsf{T_{BA}}_p$).
-/

public section

namespace Papers.arxiv_2411_03043

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open FirstOrder.Language.BoundedFormula FirstOrder.Buchi

/-! ### 1. Iterated Exponential Tower `iterTwo` -/

/-- Iterated base-`2` exponential `2_m^k`: `iterTwo k 0 = k` and
`iterTwo k (m + 1) = 2 ^ iterTwo k m`. -/
@[expose] def iterTwo (k : ℕ) : ℕ → ℕ
  | 0 => k
  | m + 1 => 2 ^ iterTwo k m

/-- Definitional equation unfolding `iterTwo`. -/
theorem iterTwo_def (k m : ℕ) :
    iterTwo k m = match m with | 0 => k | m + 1 => 2 ^ iterTwo k m := by
  cases m <;> rfl

@[simp, grind =] theorem iterTwo_zero (k : ℕ) : iterTwo k 0 = k := rfl

@[simp, grind =] theorem iterTwo_succ (k m : ℕ) : iterTwo k (m + 1) = 2 ^ iterTwo k m := rfl

/-- Iteration characterization `iterTwo k m = (2 ^ ·)^[m] k`. -/
theorem iterTwo_eq_iterate (k m : ℕ) : iterTwo k m = (2 ^ ·)^[m] k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterTwo_succ, Function.iterate_succ_apply', ih]

/-- Positivity of `iterTwo k m` whenever `0 < k`. -/
theorem iterTwo_pos {k : ℕ} (hk : 0 < k) (m : ℕ) : 0 < iterTwo k m := by
  cases m with
  | zero => exact hk
  | succ m => exact Nat.pow_pos (by decide)

/-- Strict monotonicity of `iterTwo k` in the iteration height `m`. -/
theorem iterTwo_strictMono_right (k : ℕ) : StrictMono (iterTwo k) :=
  strictMono_nat_of_lt_succ fun m ↦ Nat.lt_pow_self (by decide)

/-- Monotonicity of `iterTwo` in the seed `k`. -/
theorem iterTwo_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m : ℕ) :
    iterTwo k₁ m ≤ iterTwo k₂ m := by
  induction m with
  | zero => exact hk
  | succ m ih => exact Nat.pow_le_pow_right (by decide) ih

private lemma sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hmul : 3 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
    have hstep : 2 * k + 1 ≤ k * k := by omega
    have hsq : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    calc
      (k + 1) * (k + 1) = k * k + (2 * k + 1) := hsq
      _ ≤ k * k + k * k := Nat.add_le_add_left hstep _
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih ih
      _ = 2 ^ (k + 1) := by rw [pow_succ', two_mul]

/-- Product absorption for the seed-`4` iterated exponential:
`iterTwo 4 a * iterTwo 4 b ≤ iterTwo 4 (a + b + 1)`. -/
theorem iterTwo_four_mul_le (a b : ℕ) :
    iterTwo 4 a * iterTwo 4 b ≤ iterTwo 4 (a + b + 1) := by
  have hmono := (iterTwo_strictMono_right 4).monotone
  have ha : iterTwo 4 a ≤ iterTwo 4 (a + b) := hmono (Nat.le_add_right a b)
  have hb : iterTwo 4 b ≤ iterTwo 4 (a + b) := hmono (Nat.le_add_left b a)
  have h4 : 4 ≤ iterTwo 4 (a + b) := by simpa using hmono (Nat.zero_le (a + b))
  calc
    iterTwo 4 a * iterTwo 4 b ≤ iterTwo 4 (a + b) * iterTwo 4 (a + b) :=
      Nat.mul_le_mul ha hb
    _ ≤ 2 ^ iterTwo 4 (a + b) := sq_le_two_pow h4
    _ = iterTwo 4 (a + b + 1) := rfl

/-! ### 2. Semantic Numeral/Scalar Evaluation and Computable Bounded Conjunction -/

section SemanticHelpers

variable (M : Type*) [Language.buchi.Structure M]

/-- Evaluation of the `n`-th numeral term `(n : Language.buchi.Term _)` in an arbitrary
`Language.buchi.Structure M`. -/
@[expose] def buchiNumeral : ℕ → M
  | 0 => buchiZero M
  | n + 1 => buchiAdd M (buchiNumeral n) (buchiSucc M (buchiZero M))

/-- Definitional equation unfolding `buchiNumeral`. -/
theorem buchiNumeral_def (n : ℕ) :
    buchiNumeral M n =
      match n with
      | 0 => buchiZero M
      | n + 1 => buchiAdd M (buchiNumeral M n) (buchiSucc M (buchiZero M)) := by
  cases n <;> rfl

@[simp, grind =] theorem buchiNumeral_zero : buchiNumeral M 0 = buchiZero M := rfl

@[simp, grind =] theorem buchiNumeral_succ (n : ℕ) :
    buchiNumeral M (n + 1) = buchiAdd M (buchiNumeral M n) (buchiSucc M (buchiZero M)) := rfl

/-- `n`-fold iterated `buchiAdd M` starting at `buchiZero M`: `buchiNsmul M 0 x = buchiZero M`
and `buchiNsmul M (n + 1) x = buchiAdd M (buchiNsmul M n x) x`. -/
@[expose] def buchiNsmul : ℕ → M → M
  | 0, _ => buchiZero M
  | n + 1, x => buchiAdd M (buchiNsmul n x) x

/-- Definitional equation unfolding `buchiNsmul`. -/
theorem buchiNsmul_def (n : ℕ) (x : M) :
    buchiNsmul M n x =
      match n with | 0 => buchiZero M | n + 1 => buchiAdd M (buchiNsmul M n x) x := by
  cases n <;> rfl

@[simp, grind =] theorem buchiNsmul_zero (x : M) : buchiNsmul M 0 x = buchiZero M := rfl

@[simp, grind =] theorem buchiNsmul_succ (n : ℕ) (x : M) :
    buchiNsmul M (n + 1) x = buchiAdd M (buchiNsmul M n x) x := rfl

variable {M}

@[grind =] theorem realize_natCast {α : Type*} (v : α → M) (n : ℕ) :
    Term.realize v (n : Language.buchi.Term α) = buchiNumeral M n := by
  induction n with
  | zero => rw [natCast_zero, realize_zero, buchiNumeral_zero]
  | succ n ih => rw [natCast_succ, realize_add, ih, realize_one, buchiNumeral_succ]

@[grind =] theorem realize_nsmul {α : Type*} (v : α → M) (n : ℕ)
    (t : Language.buchi.Term α) :
    Term.realize v (n • t) = buchiNsmul M n (Term.realize v t) := by
  induction n with
  | zero => rw [zero_nsmul, realize_zero, buchiNsmul_zero]
  | succ n ih => rw [succ_nsmul, realize_add, ih, buchiNsmul_succ]

end SemanticHelpers

@[simp] theorem buchiNumeral_buchiStructureNat (p n : ℕ) :
    @buchiNumeral ℕ (buchiStructureNat p) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] theorem buchiNsmul_buchiStructureNat (p n x : ℕ) :
    @buchiNsmul ℕ (buchiStructureNat p) n x = n * x := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.add_one_mul]

/-- Computable finite conjunction `⋀_{i = a}^{a + k - 1} f i` of bounded formulas over
`Language.buchi`. -/
@[expose] def conjRange {α : Type*} {n : ℕ} (f : ℕ → Language.buchi.BoundedFormula α n) :
    ℕ → ℕ → Language.buchi.BoundedFormula α n
  | _, 0 => ⊤
  | a, k + 1 => f a ⊓ conjRange f (a + 1) k

/-- Definitional equation unfolding `conjRange`. -/
theorem conjRange_def {α : Type*} {n : ℕ} (f : ℕ → Language.buchi.BoundedFormula α n)
    (a k : ℕ) :
    conjRange f a k =
      match k with | 0 => ⊤ | k + 1 => f a ⊓ conjRange f (a + 1) k := by
  cases k <;> rfl

@[simp, grind =] theorem conjRange_zero {α : Type*} {n : ℕ}
    (f : ℕ → Language.buchi.BoundedFormula α n) (a : ℕ) : conjRange f a 0 = ⊤ := rfl

@[simp, grind =] theorem conjRange_succ {α : Type*} {n : ℕ}
    (f : ℕ → Language.buchi.BoundedFormula α n) (a k : ℕ) :
    conjRange f a (k + 1) = f a ⊓ conjRange f (a + 1) k := rfl

@[simp, grind =] theorem realize_conjRange {M : Type*} [Language.buchi.Structure M]
    {α : Type*} {n : ℕ} (f : ℕ → Language.buchi.BoundedFormula α n) (a k : ℕ)
    (v : α → M) (xs : Fin n → M) :
    (conjRange f a k).Realize v xs ↔ ∀ i : ℕ, a ≤ i → i < a + k → (f i).Realize v xs := by
  induction k generalizing a with
  | zero =>
    simp only [conjRange_zero, realize_top, Nat.add_zero, true_iff]
    intro i hai hik
    omega
  | succ k ih =>
    simp only [conjRange_succ, realize_inf, ih]
    refine ⟨fun ⟨ha, hrest⟩ i hai hik ↦ ?_, fun h ↦ ⟨h a le_rfl (by omega), fun i hi₁ hi₂ ↦
      h i (by omega) (by omega)⟩⟩
    rcases Nat.eq_or_lt_of_le hai with rfl | hlt
    · exact ha
    · exact hrest i hlt (by omega)

@[simp, grind =] theorem realize_sentence_conjRange {M : Type*} [Language.buchi.Structure M]
    (f : ℕ → Language.buchi.Sentence) (a k : ℕ) :
    M ⊨ conjRange f a k ↔ ∀ i : ℕ, a ≤ i → i < a + k → M ⊨ f i :=
  realize_conjRange f a k default default

/-! ### 3. Explicit Sentences of Kovalyov's Axiomatization $\mathsf{T_{BA}}_p$ -/

/-- Axiom `(S0)`: injectivity of successor, `∀ x y, S(x) = S(y) → x = y`. -/
@[expose] def axiomS0 : Language.buchi.Sentence :=
  ∀' ∀' ((succTerm &0 =' succTerm &1) ⟹ (&0 =' &1))

/-- Definitional equation unfolding `axiomS0`. -/
theorem axiomS0_def :
    axiomS0 = ∀' ∀' ((succTerm &0 =' succTerm &1) ⟹ (&0 =' &1)) := rfl

/-- Axiom `(S1)`: zero is not a successor, `∀ x, 0 ≠ S(x)`. -/
@[expose] def axiomS1 : Language.buchi.Sentence :=
  ∀' (∼((0 : Language.buchi.Term _) =' succTerm &0))

/-- Definitional equation unfolding `axiomS1`. -/
theorem axiomS1_def :
    axiomS1 = ∀' (∼((0 : Language.buchi.Term _) =' succTerm &0)) := rfl

/-- Axiom `(S2)`: every nonzero element is a successor, `∀ x, x = 0 ∨ ∃ y, x = S(y)`. -/
@[expose] def axiomS2 : Language.buchi.Sentence :=
  ∀' ((&0 =' 0) ⊔ (∃' (&0 =' succTerm &1)))

/-- Definitional equation unfolding `axiomS2`. -/
theorem axiomS2_def :
    axiomS2 = ∀' ((&0 =' 0) ⊔ (∃' (&0 =' succTerm &1))) := rfl

/-- Axiom `(A0)`: right additive identity, `∀ x, x + 0 = x`. -/
@[expose] def axiomA0 : Language.buchi.Sentence :=
  ∀' ((&0 + 0) =' &0)

/-- Definitional equation unfolding `axiomA0`. -/
theorem axiomA0_def : axiomA0 = ∀' ((&0 + 0) =' &0) := rfl

/-- Axiom `(A1)`: successor recursion for addition, `∀ x y, x + S(y) = S(x + y)`. -/
@[expose] def axiomA1 : Language.buchi.Sentence :=
  ∀' ∀' ((&0 + succTerm &1) =' succTerm (&0 + &1))

/-- Definitional equation unfolding `axiomA1`. -/
theorem axiomA1_def :
    axiomA1 = ∀' ∀' ((&0 + succTerm &1) =' succTerm (&0 + &1)) := rfl

/-- Axiom `(V0)`: valuation of zero, `V_p(0) = 0`. -/
@[expose] def axiomV0 : Language.buchi.Sentence :=
  (vpTerm 0 =' 0 : Language.buchi.Sentence)

/-- Definitional equation unfolding `axiomV0`. -/
theorem axiomV0_def : axiomV0 = (vpTerm 0 =' 0 : Language.buchi.Sentence) := rfl

/-- Axiom `(V1)`: valuation of one, `V_p(1) = 1`. -/
@[expose] def axiomV1 : Language.buchi.Sentence :=
  (vpTerm 1 =' 1 : Language.buchi.Sentence)

/-- Definitional equation unfolding `axiomV1`. -/
theorem axiomV1_def : axiomV1 = (vpTerm 1 =' 1 : Language.buchi.Sentence) := rfl

/-- Axiom `(V2)`: homogeneity of `V_p` under multiplication by `p`,
`∀ x, V_p(p x) = p V_p(x)`. -/
@[expose] def axiomV2 (p : ℕ) : Language.buchi.Sentence :=
  ∀' (vpTerm (p • &0) =' (p • vpTerm &0))

/-- Definitional equation unfolding `axiomV2`. -/
theorem axiomV2_def (p : ℕ) :
    axiomV2 p = ∀' (vpTerm (p • &0) =' (p • vpTerm &0)) := rfl

/-- Single conjunct of axiom `(V3)` at remainder `i`: `∀ x, V_p(p x + i) = 1`. -/
@[expose] def axiomV3Step (p i : ℕ) : Language.buchi.Sentence :=
  ∀' (vpTerm (p • &0 + (i : Language.buchi.Term _)) =' 1)

/-- Definitional equation unfolding `axiomV3Step`. -/
theorem axiomV3Step_def (p i : ℕ) :
    axiomV3Step p i = ∀' (vpTerm (p • &0 + (i : Language.buchi.Term _)) =' 1) := rfl

/-- Axiom `(V3)`: valuation on non-multiples of `p`,
`⋀_{i = 1}^{p - 1} ∀ x, V_p(p x + i) = 1`. -/
@[expose] def axiomV3 (p : ℕ) : Language.buchi.Sentence :=
  conjRange (axiomV3Step p) 1 (p - 1)

/-- Definitional equation unfolding `axiomV3`. -/
theorem axiomV3_def (p : ℕ) : axiomV3 p = conjRange (axiomV3Step p) 1 (p - 1) := rfl

/-- Kovalyov's witness bound `n_φ = p ^ (2_{|φ|}^3)` for a one-variable Büchi formula `φ`. -/
@[expose] def boundNum (p : ℕ) (φ : Language.buchi.BoundedFormula Empty 1) : ℕ :=
  p ^ iterTwo 3 (formulaLength φ)

/-- Definitional equation unfolding `boundNum`. -/
theorem boundNum_def (p : ℕ) (φ : Language.buchi.BoundedFormula Empty 1) :
    boundNum p φ = p ^ iterTwo 3 (formulaLength φ) := rfl

/-- Bounding axiom schema instance `(Bound_φ)`:
`∃ x, φ(x) → ∃ x ≤ n_φ, φ(x)`. -/
@[expose] def axiomBound (p : ℕ) (φ : Language.buchi.BoundedFormula Empty 1) :
    Language.buchi.Sentence :=
  (∃' φ) ⟹ ∃' (leFormula (&0) (boundNum p φ : Language.buchi.Term _) ⊓ φ)

/-- Definitional equation unfolding `axiomBound`. -/
theorem axiomBound_def (p : ℕ) (φ : Language.buchi.BoundedFormula Empty 1) :
    axiomBound p φ =
      (∃' φ) ⟹ ∃' (leFormula (&0) (boundNum p φ : Language.buchi.Term _) ⊓ φ) := rfl

/-- Kovalyov's axiomatization `T_BA_p` of base-`p` Büchi arithmetic. -/
@[expose] def buchiAxioms (p : ℕ) : Language.buchi.Theory :=
  {axiomS0, axiomS1, axiomS2, axiomA0, axiomA1, axiomV0, axiomV1, axiomV2 p, axiomV3 p} ∪
    Set.range (axiomBound p)

/-- Definitional equation unfolding `buchiAxioms`. -/
theorem buchiAxioms_def (p : ℕ) :
    buchiAxioms p =
      {axiomS0, axiomS1, axiomS2, axiomA0, axiomA1, axiomV0, axiomV1, axiomV2 p, axiomV3 p} ∪
        Set.range (axiomBound p) := rfl

/-! ### 4. Realization Semantics and Membership Lemmas -/

private lemma fin_snoc_default1 {α : Type*} (x : α) :
    Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact i.elim0

private lemma fin_snoc0_zero {α : Type*} (f : Fin 0 → α) (a : α) :
    Fin.snoc (α := fun _ ↦ α) f a 0 = a := rfl

private lemma fin_snoc1_one {α : Type*} (f : Fin 1 → α) (a : α) :
    Fin.snoc (α := fun _ ↦ α) f a 1 = a := rfl

section RealizationSemantics

variable {M : Type*} [Language.buchi.Structure M]

@[simp, grind =] theorem realize_axiomS0 :
    M ⊨ axiomS0 ↔ ∀ x y : M, buchiSucc M x = buchiSucc M y → x = y := by
  rw [axiomS0_def, Sentence.Realize, Formula.Realize]
  simp [fin_snoc0_zero, fin_snoc1_one]

@[simp, grind =] theorem realize_axiomS1 :
    M ⊨ axiomS1 ↔ ∀ x : M, buchiZero M ≠ buchiSucc M x := by
  rw [axiomS1_def, Sentence.Realize, Formula.Realize]
  simp [fin_snoc0_zero]

@[simp, grind =] theorem realize_axiomS2 :
    M ⊨ axiomS2 ↔ ∀ x : M, x = buchiZero M ∨ ∃ y : M, x = buchiSucc M y := by
  rw [axiomS2_def, Sentence.Realize, Formula.Realize]
  simp [fin_snoc0_zero, fin_snoc1_one]

@[simp, grind =] theorem realize_axiomA0 :
    M ⊨ axiomA0 ↔ ∀ x : M, buchiAdd M x (buchiZero M) = x := by
  rw [axiomA0_def, Sentence.Realize, Formula.Realize]
  simp [fin_snoc0_zero]

@[simp, grind =] theorem realize_axiomA1 :
    M ⊨ axiomA1 ↔
      ∀ x y : M, buchiAdd M x (buchiSucc M y) = buchiSucc M (buchiAdd M x y) := by
  rw [axiomA1_def, Sentence.Realize, Formula.Realize]
  simp [fin_snoc0_zero, fin_snoc1_one]

@[simp, grind =] theorem realize_axiomV0 :
    M ⊨ axiomV0 ↔ buchiVp M (buchiZero M) = buchiZero M := by
  rw [axiomV0_def, Sentence.Realize, Formula.Realize]
  simp

@[simp, grind =] theorem realize_axiomV1 :
    M ⊨ axiomV1 ↔ buchiVp M (buchiSucc M (buchiZero M)) = buchiSucc M (buchiZero M) := by
  rw [axiomV1_def, Sentence.Realize, Formula.Realize]
  simp

@[simp, grind =] theorem realize_axiomV2 (p : ℕ) :
    M ⊨ axiomV2 p ↔ ∀ x : M, buchiVp M (buchiNsmul M p x) = buchiNsmul M p (buchiVp M x) := by
  rw [axiomV2_def, Sentence.Realize, Formula.Realize]
  simp [realize_nsmul, fin_snoc0_zero]

@[simp, grind =] theorem realize_axiomV3Step (p i : ℕ) :
    M ⊨ axiomV3Step p i ↔
      ∀ x : M, buchiVp M (buchiAdd M (buchiNsmul M p x) (buchiNumeral M i)) =
        buchiSucc M (buchiZero M) := by
  rw [axiomV3Step_def, Sentence.Realize, Formula.Realize]
  simp [realize_nsmul, realize_natCast, fin_snoc0_zero]

@[simp, grind =] theorem realize_axiomV3 (p : ℕ) :
    M ⊨ axiomV3 p ↔
      ∀ x : M, ∀ i : ℕ, 0 < i → i < p →
        buchiVp M (buchiAdd M (buchiNsmul M p x) (buchiNumeral M i)) =
          buchiSucc M (buchiZero M) := by
  rw [axiomV3_def, realize_sentence_conjRange]
  simp only [realize_axiomV3Step]
  exact ⟨fun h x i hi₀ hip ↦ h i hi₀ (by omega) x, fun h i hi₁ hi₂ x ↦ h x i hi₁ (by omega)⟩

@[simp, grind =] theorem realize_axiomBound (p : ℕ) (φ : Language.buchi.BoundedFormula Empty 1) :
    M ⊨ axiomBound p φ ↔
      (∃ x : M, φ.Realize Empty.elim ![x]) →
        ∃ x : M,
          (∃ z : M, buchiAdd M x z = buchiNumeral M (boundNum p φ)) ∧
            φ.Realize Empty.elim ![x] := by
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [axiomBound_def, Sentence.Realize, Formula.Realize, hemp]
  simp only [realize_imp, realize_ex, realize_inf, fin_snoc_default1, realize_leFormula,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, realize_natCast]

end RealizationSemantics

section MembershipLemmas

@[simp] theorem axiomS0_mem_buchiAxioms (p : ℕ) : axiomS0 ∈ buchiAxioms p := by
  rw [buchiAxioms_def]; left; simp

@[simp] theorem axiomS1_mem_buchiAxioms (p : ℕ) : axiomS1 ∈ buchiAxioms p := by
  rw [buchiAxioms_def]; left; simp

@[simp] theorem axiomS2_mem_buchiAxioms (p : ℕ) : axiomS2 ∈ buchiAxioms p := by
  rw [buchiAxioms_def]; left; simp

@[simp] theorem axiomA0_mem_buchiAxioms (p : ℕ) : axiomA0 ∈ buchiAxioms p := by
  rw [buchiAxioms_def]; left; simp

@[simp] theorem axiomA1_mem_buchiAxioms (p : ℕ) : axiomA1 ∈ buchiAxioms p := by
  rw [buchiAxioms_def]; left; simp

@[simp] theorem axiomV0_mem_buchiAxioms (p : ℕ) : axiomV0 ∈ buchiAxioms p := by
  rw [buchiAxioms_def]; left; simp

@[simp] theorem axiomV1_mem_buchiAxioms (p : ℕ) : axiomV1 ∈ buchiAxioms p := by
  rw [buchiAxioms_def]; left; simp

@[simp] theorem axiomV2_mem_buchiAxioms (p : ℕ) : axiomV2 p ∈ buchiAxioms p := by
  rw [buchiAxioms_def]; left; simp

@[simp] theorem axiomV3_mem_buchiAxioms (p : ℕ) : axiomV3 p ∈ buchiAxioms p := by
  rw [buchiAxioms_def]; left; simp

@[simp] theorem axiomBound_mem_buchiAxioms (p : ℕ)
    (φ : Language.buchi.BoundedFormula Empty 1) : axiomBound p φ ∈ buchiAxioms p := by
  rw [buchiAxioms_def]; right; exact ⟨φ, rfl⟩

/-- Explicit characterization of membership in `buchiAxioms p`. -/
theorem mem_buchiAxioms_iff (p : ℕ) (σ : Language.buchi.Sentence) :
    σ ∈ buchiAxioms p ↔
      σ = axiomS0 ∨ σ = axiomS1 ∨ σ = axiomS2 ∨ σ = axiomA0 ∨ σ = axiomA1 ∨
        σ = axiomV0 ∨ σ = axiomV1 ∨ σ = axiomV2 p ∨ σ = axiomV3 p ∨
        ∃ φ : Language.buchi.BoundedFormula Empty 1, axiomBound p φ = σ := by
  rw [buchiAxioms_def, Set.mem_union, Set.mem_range]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

/-- Characterization of `M ⊨ buchiAxioms p` by the realization of each axiom and schema. -/
theorem models_buchiAxioms_iff (M : Type*) [Language.buchi.Structure M] (p : ℕ) :
    M ⊨ buchiAxioms p ↔
      M ⊨ axiomS0 ∧ M ⊨ axiomS1 ∧ M ⊨ axiomS2 ∧
      M ⊨ axiomA0 ∧ M ⊨ axiomA1 ∧
      M ⊨ axiomV0 ∧ M ⊨ axiomV1 ∧ M ⊨ axiomV2 p ∧ M ⊨ axiomV3 p ∧
      ∀ φ : Language.buchi.BoundedFormula Empty 1, M ⊨ axiomBound p φ := by
  rw [Theory.model_iff]
  constructor
  · intro h
    exact ⟨h _ (axiomS0_mem_buchiAxioms p), h _ (axiomS1_mem_buchiAxioms p),
      h _ (axiomS2_mem_buchiAxioms p), h _ (axiomA0_mem_buchiAxioms p),
      h _ (axiomA1_mem_buchiAxioms p), h _ (axiomV0_mem_buchiAxioms p),
      h _ (axiomV1_mem_buchiAxioms p), h _ (axiomV2_mem_buchiAxioms p),
      h _ (axiomV3_mem_buchiAxioms p), fun φ ↦ h _ (axiomBound_mem_buchiAxioms p φ)⟩
  · rintro ⟨hs0, hs1, hs2, ha0, ha1, hv0, hv1, hv2, hv3, hb⟩ σ hσ
    rw [mem_buchiAxioms_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨φ, rfl⟩
    · exact hs0
    · exact hs1
    · exact hs2
    · exact ha0
    · exact ha1
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
    · exact hb φ

end MembershipLemmas

/-! ### 5. Positive and Negative Sanity Checks -/

section SanityChecks

/-- Positive benchmark: `Nat.powVal 2 0 = 0`. -/
theorem powVal_two_zero : Nat.powVal 2 0 = 0 := Nat.powVal_zero 2

/-- Positive benchmark: `iterTwo 3 1 = 8`. -/
theorem iterTwo_three_one : iterTwo 3 1 = 8 := rfl

/-- Positive benchmark: `iterTwo 4 1 = 16`. -/
theorem iterTwo_four_one : iterTwo 4 1 = 16 := rfl

/-- Negative benchmark showing `k = 4` is minimal in `iterTwo_four_mul_le`:
`iterTwo 3 0 * iterTwo 3 0 = 9 > 8 = iterTwo 3 (0 + 0 + 1)`. -/
theorem not_iterTwo_three_mul_le :
    ¬ (iterTwo 3 0 * iterTwo 3 0 ≤ iterTwo 3 (0 + 0 + 1)) := by decide

/-- Positive intended-domain witness: for every `p ≥ 2`, the standard structure
`buchiStructureNat p` models the algebraic core axioms `(S0)–(V3)`. -/
theorem buchiStructureNat_realize_core_axioms {p : ℕ} (hp : 2 ≤ p) :
    let _ := buchiStructureNat p
    ℕ ⊨ axiomS0 ∧ ℕ ⊨ axiomS1 ∧ ℕ ⊨ axiomS2 ∧
    ℕ ⊨ axiomA0 ∧ ℕ ⊨ axiomA1 ∧
    ℕ ⊨ axiomV0 ∧ ℕ ⊨ axiomV1 ∧ ℕ ⊨ axiomV2 p ∧ ℕ ⊨ axiomV3 p := by
  let _ := buchiStructureNat p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [realize_axiomS2]
    intro x
    rcases x with _ | x
    · exact Or.inl rfl
    · exact Or.inr ⟨x, rfl⟩
  · simp
  · simp [Nat.add_assoc]
  · simp
  · simp
  · rw [realize_axiomV2]
    intro x
    simp [Nat.powVal_mul_left hp x]
  · rw [realize_axiomV3]
    intro x i hi₀ hip
    simp [Nat.powVal_mul_add_of_lt hp x hi₀ hip]

/-- Non-standard Büchi structure on `ℕ` with successor `x ↦ x + 2`, used as a negative witness
separating `(S0)–(S1)` from `(S2)`. -/
@[expose, instance_reducible]
def evenStepNatStructure : Language.buchi.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, x => x 0 + 2
    | .add, x => x 0 + x 1
    | .vp, x => Nat.powVal 2 (x 0)

@[simp] theorem buchiZero_evenStepNatStructure : @buchiZero ℕ evenStepNatStructure = 0 := rfl

@[simp] theorem buchiSucc_evenStepNatStructure (x : ℕ) :
    @buchiSucc ℕ evenStepNatStructure x = x + 2 := rfl

@[simp] theorem buchiAdd_evenStepNatStructure (x y : ℕ) :
    @buchiAdd ℕ evenStepNatStructure x y = x + y := rfl

@[simp] theorem buchiVp_evenStepNatStructure (x : ℕ) :
    @buchiVp ℕ evenStepNatStructure x = Nat.powVal 2 x := rfl

/-- Negative witness: replacing successor by `x ↦ x + 2` preserves `(S0)` and `(S1)` yet violates
`(S2)` (`1` has no predecessor). -/
theorem evenStepNatStructure_not_realize_axiomS2 :
    let _ := evenStepNatStructure
    (ℕ ⊨ axiomS0) ∧ (ℕ ⊨ axiomS1) ∧ ¬ (ℕ ⊨ axiomS2) := by
  let _ := evenStepNatStructure
  refine ⟨by simp, by simp, ?_⟩
  rw [realize_axiomS2]
  intro h
  rcases h 1 with h0 | ⟨y, hy⟩
  · simp at h0
  · simp at hy

/-- Negative witness: `buchiStructureNat 3` models `(V0)` and `(V1)` yet violates `axiomV2 2`
(at `x = 2`, `V_3(4) = 1 ≠ 2 = 2 * V_3(2)`). -/
theorem buchiStructureNat_three_not_realize_axiomV2_two :
    let _ := buchiStructureNat 3
    (ℕ ⊨ axiomV0) ∧ (ℕ ⊨ axiomV1) ∧ ¬ (ℕ ⊨ axiomV2 2) := by
  let _ := buchiStructureNat 3
  refine ⟨by simp, by simp, ?_⟩
  rw [realize_axiomV2]
  intro h
  have h2 := h 2
  simp only [buchiVp_buchiStructureNat, buchiNsmul_buchiStructureNat] at h2
  have hv4 : Nat.powVal 3 (2 * 2) = 1 := Nat.powVal_eq_one_of_not_dvd (by decide)
  have hv2 : Nat.powVal 3 2 = 1 := Nat.powVal_eq_one_of_not_dvd (by decide)
  rw [hv4, hv2] at h2
  omega

end SanityChecks

end Papers.arxiv_2411_03043
