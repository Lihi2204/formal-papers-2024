module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.OMinimality
public import Papers.arxiv_2410_13053.RealAlgApprox

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Effective Asymptotic Sign Stabilization and Limit Shapes (Lemmas 10 and 11)

This module proves Lemmas 10 (`thm:omin-effective`) and 11 (`thm:omin-effective-2`) of Karimov
(`arXiv:2410.13053`) unconditionally under standard Lean axioms, without needing Wilkie's theorem
for `ℝ_exp`.

Given an `L_or`-formula `φ(x_0, …, x_{k-1}, n, y_0, …, y_{m-1})` and `L_or`-representations `φρ`
of positive real algebraic bases `ρ_0, …, ρ_{m-1} > 0`:
1. Applying computable quantifier elimination (`elimQuantifiers`) reduces `φ` to a quantifier-free
   Boolean combination of polynomial atoms `p(x, n, ρ_0^n, …, ρ_{m-1}^n) = 0` or `≥ 0`.
2. Each polynomial term expands into a finite sum `∑ c_r(x) · n^{d_r} · B_r^n` where
   `B_r = ∏_j ρ_j^{e_{r, j}} > 0`. Equal bases are merged and terms are sorted strictly descending
   in the lexicographic order on `(B_r, d_r)` using `decideThR0`.
3. By elementary binomial exponential-vs-polynomial dominance, the sign of every atomic polynomial
   stabilizes for large `n` to the sign of its leading nonzero coefficient `c_r(x)`. Structural
   induction over the quantifier-free formula yields:
   * **Lemma 10(a)**: `A ∪ B = Set.univ` (`omin_effective_dichotomy`),
   * **Lemma 10(b)**: computable `langOR` formulas `computeEventualTrue` and `computeEventualFalse`
     representing `A` and `B` (`computeEventualTrue_spec`, `computeEventualFalse_spec`),
   * **Lemma 10(c)**: a closed-form computable threshold `computeEventualThreshold φ φρ x : ℕ`
     for rational `x : Fin k → ℚ` (`computeEventualThreshold_spec`).
4. **Lemma 11 (`thm:omin-effective-2`)**: Applying Lemma 10 to `0 < ε ∧ d(x, Z_n) < ε` proves
   unconditional Kuratowski convergence of `Z_n` and constructs a computable `langOR` formula
   `computeLimitShape φ φρ` representing the limit shape `L` (`computeLimitShape_spec`).

## Main definitions

* `Papers.arxiv_2410_13053.evalExpArg`: packs `(x, n, ρ^n)` into `Fin (k + 1 + m) → ℝ`.
* `Papers.arxiv_2410_13053.computeEventualTrue`, `computeEventualFalse`: computable `langOR`
  formulas for `A` and `B` in Lemma 10(b).
* `Papers.arxiv_2410_13053.computeEventualThreshold`: computable `N : ℕ` for rational inputs in
  Lemma 10(c).
* `Papers.arxiv_2410_13053.computeLimitShape`: computable `langOR` representation of the limit
  shape `L` in Lemma 11.

## Main results

* `Papers.arxiv_2410_13053.omin_effective_dichotomy`: Lemma 10(a).
* `Papers.arxiv_2410_13053.computeEventualTrue_spec`, `computeEventualFalse_spec`: Lemma 10(b).
* `Papers.arxiv_2410_13053.computeEventualThreshold_spec`: Lemma 10(c).
* `Papers.arxiv_2410_13053.computeLimitShape_spec`: Lemma 11 (`thm:omin-effective-2`).
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language

public section

/-! ### Packing `(x, n, ρ^n)` and base-value comparison sentences -/

/-- Pack `(x : Fin k → ℝ, n : ℕ, (ρ_0^n, …, ρ_{m-1}^n))` into `Fin (k + 1 + m) → ℝ`. -/
@[expose] def evalExpArg {k m : ℕ} (x : Fin k → ℝ) (n : ℕ) (ρ : Fin m → ℝ) :
    Fin (k + 1 + m) → ℝ := fun i ↦
  if h1 : i.val < k then x ⟨i.val, h1⟩
  else if h2 : i.val = k then (n : ℝ)
  else ρ ⟨i.val - (k + 1), by omega⟩ ^ n

/-- Coordinate evaluation of `evalExpArg` in the `x`-block (`i.val < k`). -/
theorem evalExpArg_lt {k m : ℕ} (x : Fin k → ℝ) (n : ℕ) (ρ : Fin m → ℝ)
    {i : Fin (k + 1 + m)} (h : i.val < k) :
    evalExpArg x n ρ i = x ⟨i.val, h⟩ := by
  simp only [evalExpArg, h, ↓reduceDIte]

/-- Coordinate evaluation of `evalExpArg` at the time index (`i.val = k`). -/
theorem evalExpArg_eq {k m : ℕ} (x : Fin k → ℝ) (n : ℕ) (ρ : Fin m → ℝ)
    {i : Fin (k + 1 + m)} (h : i.val = k) :
    evalExpArg x n ρ i = (n : ℝ) := by
  simp only [evalExpArg, h, lt_irrefl, ↓reduceDIte]

/-- Coordinate evaluation of `evalExpArg` in the exponential block (`k < i.val`). -/
theorem evalExpArg_gt {k m : ℕ} (x : Fin k → ℝ) (n : ℕ) (ρ : Fin m → ℝ)
    {i : Fin (k + 1 + m)} (h : k < i.val) :
    evalExpArg x n ρ i = ρ ⟨i.val - (k + 1), by omega⟩ ^ n := by
  have h1 : ¬(i.val < k) := by omega
  have h2 : i.val ≠ k := by omega
  simp only [evalExpArg, h1, h2, ↓reduceDIte]

/-- Product base `∏ j, ρ j ^ e j` for an exponent vector `e : Fin m → ℕ`. -/
@[expose] def expBaseVal {m : ℕ} (ρ : Fin m → ℝ) (e : Fin m → ℕ) : ℝ :=
  ∏ j : Fin m, ρ j ^ e j

private theorem expBaseVal_pos {m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ j, 0 < ρ j) (e : Fin m → ℕ) :
    0 < expBaseVal ρ e :=
  Finset.prod_pos fun j _ ↦ pow_pos (hρ j) (e j)

private theorem expBaseVal_zero {m : ℕ} (ρ : Fin m → ℝ) :
    expBaseVal ρ (fun _ ↦ 0) = 1 := by
  simp [expBaseVal]

private theorem expBaseVal_add {m : ℕ} (ρ : Fin m → ℝ) (e₁ e₂ : Fin m → ℕ) :
    expBaseVal ρ (fun j ↦ e₁ j + e₂ j) = expBaseVal ρ e₁ * expBaseVal ρ e₂ := by
  simp only [expBaseVal, pow_add, Finset.prod_mul_distrib]

private def expBaseTerm {n m : ℕ} (offset : ℕ) (h : offset + m ≤ n) (e : Fin m → ℕ) :
    langOR.Term (Fin n ⊕ Fin 0) :=
  orFinProdTerm m fun j ↦ orPow (orFreeVar ⟨offset + j.val, by omega⟩) (e j)

private theorem realizeTermOR_expBaseTerm {n m : ℕ} (offset : ℕ) (h : offset + m ≤ n)
    (e : Fin m → ℕ) (v : Fin n → ℝ) :
    RealizeTermOR (expBaseTerm offset h e) (Sum.elim v default) =
      expBaseVal (fun j : Fin m ↦ v ⟨offset + j.val, by omega⟩) e := by
  simp only [expBaseTerm, realizeTermOR_orFinProdTerm, realizeTermOR_orPow,
    realizeTermOR_orFreeVar, expBaseVal]

private def expRepBody {n m : ℕ} (offset : ℕ) (h : offset + m ≤ n)
    (φρ : Fin m → langOR.Formula (Fin 1)) : langOR.Formula (Fin n) :=
  orAndList ((List.finRange m).map fun j ↦
    orRelabel (fun _ : Fin 1 ↦ (⟨offset + j.val, by omega⟩ : Fin n)) (φρ j))

private theorem realizeOR_expRepBody {n m : ℕ} (offset : ℕ) (h : offset + m ≤ n)
    {φρ : Fin m → langOR.Formula (Fin 1)} {ρ : Fin m → ℝ}
    (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (v : Fin n → ℝ) :
    RealizeOR (expRepBody offset h φρ) v ↔
      ∀ j : Fin m, v ⟨offset + j.val, by omega⟩ = ρ j := by
  simp only [expRepBody, realizeOR_orAndList, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, realizeOR_orRelabel]
  refine forall_congr' fun j ↦ ?_
  simpa [Function.comp_apply] using hρ j (v ∘ fun _ : Fin 1 ↦ ⟨offset + j.val, by omega⟩)

/-- Computable `langOR` sentence asserting `expBaseVal ρ e₁ = expBaseVal ρ e₂`. -/
def expBaseEqSentence {m : ℕ} (φρ : Fin m → langOR.Formula (Fin 1)) (e₁ e₂ : Fin m → ℕ) :
    langOR.Sentence :=
  formula0ToSentence (orExistsMany m
    (orAnd (expRepBody 0 (by omega) φρ)
      (orEq (expBaseTerm 0 (by omega) e₁) (expBaseTerm 0 (by omega) e₂))))

/-- Computable `langOR` sentence asserting `expBaseVal ρ e₁ < expBaseVal ρ e₂`. -/
def expBaseLtSentence {m : ℕ} (φρ : Fin m → langOR.Formula (Fin 1)) (e₁ e₂ : Fin m → ℕ) :
    langOR.Sentence :=
  formula0ToSentence (orExistsMany m
    (orAnd (expRepBody 0 (by omega) φρ)
      (orLt (expBaseTerm 0 (by omega) e₁) (expBaseTerm 0 (by omega) e₂))))

private theorem finAddCases_elim0 {m : ℕ} (w : Fin m → ℝ) :
    Fin.addCases (m := m) (n := 0) (motive := fun _ ↦ ℝ) w Fin.elim0 = w := by
  ext i
  change Fin.addCases (motive := fun _ ↦ ℝ) w Fin.elim0 (Fin.castAdd 0 i) = w i
  exact Fin.addCases_left (m := m) (n := 0) (motive := fun _ ↦ ℝ) i

private theorem realizeORSentence_expBaseEqSentence {m : ℕ}
    {φρ : Fin m → langOR.Formula (Fin 1)} {ρ : Fin m → ℝ}
    (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (e₁ e₂ : Fin m → ℕ) :
    RealizeORSentence (expBaseEqSentence φρ e₁ e₂) ↔ expBaseVal ρ e₁ = expBaseVal ρ e₂ := by
  simp only [expBaseEqSentence, realizeORSentence_formula0ToSentence, realizeOR_orExistsMany,
    finAddCases_elim0, realizeOR_orAnd, realizeOR_expRepBody (n := m) 0 (by omega) hρ,
    realizeOR_orEq, realizeTermOR_expBaseTerm]
  constructor
  · rintro ⟨w, hw, heq⟩
    have hwf : (fun j : Fin m ↦ w ⟨0 + j.val, by omega⟩) = ρ := funext hw
    rwa [hwf] at heq
  · intro heq
    refine ⟨ρ, fun j ↦ by simp, ?_⟩
    simpa using heq

private theorem realizeORSentence_expBaseLtSentence {m : ℕ}
    {φρ : Fin m → langOR.Formula (Fin 1)} {ρ : Fin m → ℝ}
    (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (e₁ e₂ : Fin m → ℕ) :
    RealizeORSentence (expBaseLtSentence φρ e₁ e₂) ↔ expBaseVal ρ e₁ < expBaseVal ρ e₂ := by
  simp only [expBaseLtSentence, realizeORSentence_formula0ToSentence, realizeOR_orExistsMany,
    finAddCases_elim0, realizeOR_orAnd, realizeOR_expRepBody (n := m) 0 (by omega) hρ,
    realizeOR_orLt, realizeTermOR_expBaseTerm]
  constructor
  · rintro ⟨w, hw, hlt⟩
    have hwf : (fun j : Fin m ↦ w ⟨0 + j.val, by omega⟩) = ρ := funext hw
    rwa [hwf] at hlt
  · intro hlt
    refine ⟨ρ, fun j ↦ by simp, ?_⟩
    simpa using hlt

/-- Computable 1-variable `langOR` formula representing `B(e') / (B(e₀) - B(e'))` when
`B(e') < B(e₀)`. -/
def expInvGapFormula {m : ℕ} (φρ : Fin m → langOR.Formula (Fin 1)) (e₀ e' : Fin m → ℕ) :
    langOR.Formula (Fin 1) :=
  let t₀ := expBaseTerm (n := m + 1) 0 (by omega) e₀
  let t' := expBaseTerm (n := m + 1) 0 (by omega) e'
  let xVar := orFreeVar (n := m + 1) ⟨m, by omega⟩
  orExistsMany m (orAnd (expRepBody (n := m + 1) 0 (by omega) φρ)
    (orEq (orMul xVar (orSub t₀ t')) t'))

private theorem representsRealAlg_expInvGapFormula {m : ℕ}
    {φρ : Fin m → langOR.Formula (Fin 1)} {ρ : Fin m → ℝ}
    (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) {e₀ e' : Fin m → ℕ}
    (hlt : expBaseVal ρ e' < expBaseVal ρ e₀) :
    RepresentsRealAlg (expInvGapFormula φρ e₀ e')
      (expBaseVal ρ e' / (expBaseVal ρ e₀ - expBaseVal ρ e')) := by
  intro x
  simp only [expInvGapFormula, realizeOR_orExistsMany, realizeOR_orAnd,
    realizeOR_expRepBody (n := m + 1) 0 (by omega) hρ, realizeOR_orEq, realizeTermOR_orMul,
    realizeTermOR_orSub, realizeTermOR_orFreeVar, realizeTermOR_expBaseTerm]
  have hx : ∀ w : Fin m → ℝ,
      Fin.addCases (m := m) (n := 1) (motive := fun _ ↦ ℝ) w x ⟨m, by omega⟩ = x 0 := fun w ↦ by
    have hidx : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.natAdd m (0 : Fin 1) := rfl
    rw [hidx, Fin.addCases_right]
  have hw : ∀ (w : Fin m → ℝ) (j : Fin m),
      Fin.addCases (m := m) (n := 1) (motive := fun _ ↦ ℝ) w x ⟨0 + j.val, by omega⟩ = w j :=
    fun w j ↦ by
      have hidx : (⟨0 + j.val, by omega⟩ : Fin (m + 1)) = Fin.castAdd 1 j := by
        apply Fin.ext; dsimp; omega
      rw [hidx, Fin.addCases_left]
  simp only [hx, hw]
  have hsub_ne : expBaseVal ρ e₀ - expBaseVal ρ e' ≠ 0 := sub_ne_zero.mpr hlt.ne'
  constructor
  · rintro ⟨w, hwr, heq⟩
    have hweq : w = ρ := funext hwr
    rw [hweq] at heq
    exact eq_div_iff hsub_ne |>.mpr heq
  · intro hx_eq
    refine ⟨ρ, fun _ ↦ rfl, ?_⟩
    rw [hx_eq, div_mul_cancel₀ _ hsub_ne]

/-! ### Exponential-polynomial expansion, merging, and lexicographic sorting -/

/-- A list of exponential-polynomial summands `(c(x), deg, exp)` representing
`∑ c(x) · n^deg · (∏ j, ρ_j^{exp j})^n`. -/
abbrev ExpPolyTerm (k m : ℕ) := List (langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ))

/-- Real evaluation of an `ExpPolyTerm k m` at `(x, ρ, n)`. -/
noncomputable def evalExpPoly {k m : ℕ} (L : ExpPolyTerm k m) (x : Fin k → ℝ) (ρ : Fin m → ℝ)
    (n : ℕ) : ℝ :=
  (L.map fun s ↦
    RealizeTermOR s.1 (Sum.elim x default) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n).sum

private theorem evalExpPoly_nil {k m : ℕ} (x : Fin k → ℝ) (ρ : Fin m → ℝ) (n : ℕ) :
    evalExpPoly ([] : ExpPolyTerm k m) x ρ n = 0 := by
  simp [evalExpPoly]

private theorem evalExpPoly_cons {k m : ℕ} (s : langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ))
    (L : ExpPolyTerm k m) (x : Fin k → ℝ) (ρ : Fin m → ℝ) (n : ℕ) :
    evalExpPoly (s :: L) x ρ n =
      RealizeTermOR s.1 (Sum.elim x default) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n +
        evalExpPoly L x ρ n := by
  simp [evalExpPoly]

private theorem evalExpPoly_append {k m : ℕ} (L₁ L₂ : ExpPolyTerm k m) (x : Fin k → ℝ)
    (ρ : Fin m → ℝ) (n : ℕ) :
    evalExpPoly (L₁ ++ L₂) x ρ n = evalExpPoly L₁ x ρ n + evalExpPoly L₂ x ρ n := by
  simp [evalExpPoly, List.map_append, List.sum_append]

/-- Expand a `langOR.Term (Fin (k + 1 + m) ⊕ Fin 0)` into an `ExpPolyTerm k m`. -/
def termToExpPoly {k m : ℕ} : langOR.Term (Fin (k + 1 + m) ⊕ Fin 0) → ExpPolyTerm k m
  | Term.var (Sum.inr j) => Fin.elim0 j
  | Term.var (Sum.inl i) =>
    if h1 : i.val < k then [(orFreeVar ⟨i.val, h1⟩, 0, fun _ ↦ 0)]
    else if i.val = k then [(orOne, 1, fun _ ↦ 0)]
    else [(orOne, 0, fun j : Fin m ↦ if j.val = i.val - (k + 1) then 1 else 0)]
  | Term.func f ts =>
    match f with
    | Sum.inr r => Empty.elim r
    | Sum.inl FirstOrder.ringFunc.zero => []
    | Sum.inl FirstOrder.ringFunc.one => [(orOne, 0, fun _ ↦ 0)]
    | Sum.inl FirstOrder.ringFunc.neg =>
      (termToExpPoly (ts 0)).map fun s ↦ (orNeg s.1, s.2.1, s.2.2)
    | Sum.inl FirstOrder.ringFunc.add => termToExpPoly (ts 0) ++ termToExpPoly (ts 1)
    | Sum.inl FirstOrder.ringFunc.mul =>
      (termToExpPoly (ts 0)).flatMap fun s₁ ↦
        (termToExpPoly (ts 1)).map fun s₂ ↦
          (orMul s₁.1 s₂.1, s₁.2.1 + s₂.2.1, fun j ↦ s₁.2.2 j + s₂.2.2 j)

private theorem evalExpPoly_termToExpPoly {k m : ℕ}
    (t : langOR.Term (Fin (k + 1 + m) ⊕ Fin 0)) (x : Fin k → ℝ) (ρ : Fin m → ℝ) (n : ℕ) :
    evalExpPoly (termToExpPoly t) x ρ n =
      RealizeTermOR t (Sum.elim (evalExpArg x n ρ) default) := by
  induction t with
  | var v =>
    rcases v with i | j
    · simp only [termToExpPoly, realizeTermOR_var, Sum.elim_inl, evalExpArg]
      split_ifs with h1 h2
      · simp [evalExpPoly, expBaseVal_zero]
      · simp [evalExpPoly, expBaseVal_zero]
      · simp only [evalExpPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          realizeTermOR_orOne, pow_zero, mul_one, one_mul, add_zero, expBaseVal]
        have hj_idx : (⟨i.val - (k + 1), by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) :=
          Finset.mem_univ _
        rw [Finset.prod_eq_single ⟨i.val - (k + 1), by omega⟩]
        · simp
        · intro b _ hb
          have hne : b.val ≠ i.val - (k + 1) := fun h ↦ hb (Fin.ext h)
          simp [hne]
        · intro h; exact absurd hj_idx h
    · exact Fin.elim0 j
  | func f ts ih =>
    rcases f with rf | r
    · cases rf with
      | zero => simp [termToExpPoly, evalExpPoly]
      | one => simp [termToExpPoly, evalExpPoly, expBaseVal_zero]
      | neg =>
        simp only [termToExpPoly, realizeTermOR_neg, ← ih 0]
        induction termToExpPoly (ts 0) with
        | nil => simp [evalExpPoly]
        | cons s L ihL =>
          simp only [List.map_cons, evalExpPoly_cons, realizeTermOR_orNeg, neg_mul, ihL]
          ring
      | add =>
        simp only [termToExpPoly, evalExpPoly_append, realizeTermOR_add, ih 0, ih 1]
      | mul =>
        simp only [termToExpPoly, realizeTermOR_mul, ← ih 0, ← ih 1]
        induction termToExpPoly (ts 0) with
        | nil => simp [evalExpPoly]
        | cons s₁ L₁ ihL₁ =>
          simp only [List.flatMap_cons, evalExpPoly_append, evalExpPoly_cons, ihL₁, add_mul]
          congr 1
          induction termToExpPoly (ts 1) with
          | nil => simp [evalExpPoly]
          | cons s₂ L₂ ihL₂ =>
            simp only [List.map_cons, evalExpPoly_cons, realizeTermOR_orMul, pow_add,
              expBaseVal_add, mul_pow, ihL₂, mul_add]
            ring
    · exact Empty.elim r

/-- Strict lexicographic ordering on `(expBaseVal ρ e, d)`: `s₁` dominates `s₂`. -/
private def expKeyGt {k m : ℕ} (ρ : Fin m → ℝ)
    (s₁ s₂ : langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ)) : Prop :=
  expBaseVal ρ s₂.2.2 < expBaseVal ρ s₁.2.2 ∨
    (expBaseVal ρ s₂.2.2 = expBaseVal ρ s₁.2.2 ∧ s₂.2.1 < s₁.2.1)

private theorem expKeyGt_trans {k m : ℕ} {ρ : Fin m → ℝ}
    {a b c : langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ)}
    (hab : expKeyGt ρ a b) (hbc : expKeyGt ρ b c) : expKeyGt ρ a c := by
  rcases hab with h1 | ⟨he1, hd1⟩ <;> rcases hbc with h2 | ⟨he2, hd2⟩
  · exact Or.inl (lt_trans h2 h1)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨he2.trans he1, lt_trans hd2 hd1⟩

private def expKeyEqBool {k m : ℕ} (φρ : Fin m → langOR.Formula (Fin 1))
    (s₁ s₂ : langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ)) : Bool :=
  decide (s₁.2.1 = s₂.2.1) && decideThR0 (expBaseEqSentence φρ s₁.2.2 s₂.2.2)

private def expKeyGtBool {k m : ℕ} (φρ : Fin m → langOR.Formula (Fin 1))
    (s₁ s₂ : langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ)) : Bool :=
  decideThR0 (expBaseLtSentence φρ s₂.2.2 s₁.2.2) ||
    (decideThR0 (expBaseEqSentence φρ s₁.2.2 s₂.2.2) && decide (s₂.2.1 < s₁.2.1))

private theorem expKeyEqBool_eq_true_iff {k m : ℕ} {φρ : Fin m → langOR.Formula (Fin 1)}
    {ρ : Fin m → ℝ} (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j))
    (s₁ s₂ : langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ)) :
    expKeyEqBool φρ s₁ s₂ = true ↔ s₁.2.1 = s₂.2.1 ∧ expBaseVal ρ s₁.2.2 = expBaseVal ρ s₂.2.2 := by
  simp only [expKeyEqBool, Bool.and_eq_true, decide_eq_true_eq, decideThR0_eq_true_iff,
    realizeORSentence_expBaseEqSentence hρ]

private theorem expKeyGtBool_eq_true_iff {k m : ℕ} {φρ : Fin m → langOR.Formula (Fin 1)}
    {ρ : Fin m → ℝ} (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j))
    (s₁ s₂ : langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ)) :
    expKeyGtBool φρ s₁ s₂ = true ↔ expKeyGt ρ s₁ s₂ := by
  simp only [expKeyGtBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decideThR0_eq_true_iff, realizeORSentence_expBaseLtSentence hρ,
    realizeORSentence_expBaseEqSentence hρ, expKeyGt]
  rw [eq_comm (a := expBaseVal ρ s₁.2.2)]

/-- Insert a summand into a strictly descending merged `ExpPolyTerm k m`. -/
def insertExpPoly {k m : ℕ} (φρ : Fin m → langOR.Formula (Fin 1))
    (s : langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ)) :
    ExpPolyTerm k m → ExpPolyTerm k m
  | [] => [s]
  | t :: rest =>
    if expKeyEqBool φρ s t then (orAdd s.1 t.1, t.2.1, t.2.2) :: rest
    else if expKeyGtBool φρ s t then s :: t :: rest
    else t :: insertExpPoly φρ s rest

/-- Merge equal-key summands and sort strictly descending by `(expBaseVal ρ e, d)`. -/
def groupSortExpPoly {k m : ℕ} (φρ : Fin m → langOR.Formula (Fin 1)) :
    ExpPolyTerm k m → ExpPolyTerm k m
  | [] => []
  | s :: rest => insertExpPoly φρ s (groupSortExpPoly φρ rest)

private theorem evalExpPoly_insertExpPoly {k m : ℕ} {φρ : Fin m → langOR.Formula (Fin 1)}
    {ρ : Fin m → ℝ} (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j))
    (s : langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ)) (L : ExpPolyTerm k m)
    (x : Fin k → ℝ) (n : ℕ) :
    evalExpPoly (insertExpPoly φρ s L) x ρ n = evalExpPoly (s :: L) x ρ n := by
  induction L with
  | nil => rfl
  | cons t rest ih =>
    simp only [insertExpPoly]
    split_ifs with heq hgt
    · obtain ⟨hd, hb⟩ := (expKeyEqBool_eq_true_iff hρ s t).mp heq
      simp only [evalExpPoly_cons, realizeTermOR_orAdd, hd, hb]
      ring
    · rfl
    · simp only [evalExpPoly_cons, ih]
      ring

private theorem pairwise_insertExpPoly {k m : ℕ} {φρ : Fin m → langOR.Formula (Fin 1)}
    {ρ : Fin m → ℝ} (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j))
    (s : langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ)) (L : ExpPolyTerm k m)
    (hL : L.Pairwise (expKeyGt ρ)) :
    (insertExpPoly φρ s L).Pairwise (expKeyGt ρ) := by
  induction L with
  | nil => simp [insertExpPoly]
  | cons t rest ih =>
    rw [List.pairwise_cons] at hL
    simp only [insertExpPoly]
    split_ifs with heq hgt
    · rw [List.pairwise_cons]
      exact ⟨fun u hu ↦ hL.1 u hu, hL.2⟩
    · rw [List.pairwise_cons]
      have hsgt : expKeyGt ρ s t := (expKeyGtBool_eq_true_iff hρ s t).mp hgt
      refine ⟨fun u hu ↦ ?_, List.pairwise_cons.mpr hL⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hsgt
      · exact expKeyGt_trans hsgt (hL.1 u hu')
    · rw [List.pairwise_cons]
      have hnotEq : ¬(s.2.1 = t.2.1 ∧ expBaseVal ρ s.2.2 = expBaseVal ρ t.2.2) := by
        rw [← expKeyEqBool_eq_true_iff hρ]; exact heq
      have hnotGt : ¬expKeyGt ρ s t := by
        rw [← expKeyGtBool_eq_true_iff hρ]; exact hgt
      have htgt : expKeyGt ρ t s := by
        rcases lt_trichotomy (expBaseVal ρ s.2.2) (expBaseVal ρ t.2.2) with hlt | hbe | hgt'
        · exact Or.inl hlt
        · refine Or.inr ⟨hbe, ?_⟩
          rcases lt_trichotomy s.2.1 t.2.1 with hd | hde | hdg
          · exact hd
          · exact absurd ⟨hde, hbe⟩ hnotEq
          · exact absurd (Or.inr ⟨hbe.symm, hdg⟩) hnotGt
        · exact absurd (Or.inl hgt') hnotGt
      refine ⟨fun u hu ↦ ?_, ih hL.2⟩
      have hmem_key : ∀ a ∈ insertExpPoly φρ s rest,
          (a.2.1 = s.2.1 ∧ expBaseVal ρ a.2.2 = expBaseVal ρ s.2.2) ∨ a ∈ rest := by
        clear htgt hnotEq hnotGt heq hgt ih hL t u hu
        induction rest with
        | nil =>
          intro a ha
          simp only [insertExpPoly, List.mem_singleton] at ha
          subst ha; exact Or.inl ⟨rfl, rfl⟩
        | cons r rs ihr =>
          intro a ha
          simp only [insertExpPoly] at ha
          split_ifs at ha with he2 hgt2
          · rcases List.mem_cons.mp ha with rfl | hars
            · obtain ⟨hd, hb⟩ := (expKeyEqBool_eq_true_iff hρ s r).mp he2
              exact Or.inl ⟨hd.symm, hb.symm⟩
            · exact Or.inr (List.mem_cons_of_mem r hars)
          · rcases List.mem_cons.mp ha with rfl | hars
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr hars
          · rcases List.mem_cons.mp ha with rfl | hars
            · exact Or.inr (List.mem_cons_self ..)
            · rcases ihr a hars with hk | hmem
              · exact Or.inl hk
              · exact Or.inr (List.mem_cons_of_mem r hmem)
      rcases hmem_key u hu with ⟨hd, hb⟩ | hurest
      · rcases htgt with hlt | ⟨hbe, hdl⟩
        · exact Or.inl (hb ▸ hlt)
        · exact Or.inr ⟨hb ▸ hbe, hd ▸ hdl⟩
      · exact hL.1 u hurest

private theorem evalExpPoly_groupSortExpPoly {k m : ℕ} {φρ : Fin m → langOR.Formula (Fin 1)}
    {ρ : Fin m → ℝ} (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j))
    (L : ExpPolyTerm k m) (x : Fin k → ℝ) (n : ℕ) :
    evalExpPoly (groupSortExpPoly φρ L) x ρ n = evalExpPoly L x ρ n := by
  induction L with
  | nil => rfl
  | cons s rest ih =>
    simp only [groupSortExpPoly, evalExpPoly_insertExpPoly hρ, evalExpPoly_cons, ih]

private theorem pairwise_groupSortExpPoly {k m : ℕ} {φρ : Fin m → langOR.Formula (Fin 1)}
    {ρ : Fin m → ℝ} (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j))
    (L : ExpPolyTerm k m) : (groupSortExpPoly φρ L).Pairwise (expKeyGt ρ) := by
  induction L with
  | nil => simp [groupSortExpPoly]
  | cons s rest ih =>
    exact pairwise_insertExpPoly hρ s (groupSortExpPoly φρ rest) ih

/-! ### Elementary binomial dominance for exponential-polynomial tails -/

private theorem two_pow_mul_factorial_mul_choose_ge (k : ℕ) :
    ∀ n : ℕ, 2 * k ≤ n → n ^ k ≤ 2 ^ k * Nat.factorial k * Nat.choose n k := by
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n hn
    have hprev := ih n (by omega)
    have hch : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) :=
      Nat.choose_succ_right_eq n k
    have h2 : n ≤ 2 * (n - k) := by omega
    calc n ^ (k + 1) = n ^ k * n := by rw [pow_succ]
      _ ≤ (2 ^ k * Nat.factorial k * Nat.choose n k) * (2 * (n - k)) :=
          Nat.mul_le_mul hprev h2
      _ = 2 ^ k * 2 * Nat.factorial k * (Nat.choose n k * (n - k)) := by ring
      _ = 2 ^ k * 2 * Nat.factorial k * (Nat.choose n (k + 1) * (k + 1)) := by rw [hch]
      _ = 2 ^ (k + 1) * Nat.factorial (k + 1) * Nat.choose n (k + 1) := by
          rw [pow_succ, Nat.factorial_succ]; ring

private theorem choose_mul_pow_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) (n k : ℕ) (hk : k ≤ n) :
    (Nat.choose n k : ℝ) * δ ^ k ≤ (1 + δ) ^ n := by
  rw [add_comm, add_pow]
  have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum (f := fun j ↦ δ ^ j * 1 ^ (n - j) * (Nat.choose n j : ℝ))
    (fun j _ ↦ by positivity) hmem
  simpa [mul_comm, mul_left_comm, mul_assoc] using hle

/-- Explicit polynomial-vs-exponential dominance bound: if `B' < B`, `0 < B'`, `0 < ε`,
`0 < δ ≤ B / B' - 1`, and `n ≥ max (2 * (d' + 1)) (⌈(|q'| / ε) * (2 / δ)^{d'+1} * (d'+1)!⌉ + 1)`,
then `|q'| * n^{d'} * B'^n < ε * n^{d₀} * B^n`. -/
private theorem tail_term_lt_of_exp_gap {q' ε B B' δ : ℝ} {d₀ d' n : ℕ}
    (hε : 0 < ε) (hB' : 0 < B') (hδ : 0 < δ) (hgap : δ ≤ B / B' - 1)
    (hn1 : 2 * (d' + 1) ≤ n)
    (hn2 : |q'| / ε * ((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ)) < (n : ℝ)) :
    |q'| * (n : ℝ) ^ d' * B' ^ n < ε * (n : ℝ) ^ d₀ * B ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hnd0_ge : (1 : ℝ) ≤ (n : ℝ) ^ d₀ := one_le_pow₀ (by
    have : 1 ≤ n := by omega
    exact_mod_cast this)
  have h1_le_ratio : 1 + δ ≤ B / B' := by linarith
  have hB_pos : 0 < B := by
    have : 0 < B / B' := by linarith
    exact (div_pos_iff_of_pos_right hB').mp this
  have hch_nat : (n : ℝ) ^ (d' + 1) ≤
      (2 : ℝ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ) * (Nat.choose n (d' + 1) : ℝ) := by
    exact_mod_cast two_pow_mul_factorial_mul_choose_ge (d' + 1) n hn1
  have hbinom : (Nat.choose n (d' + 1) : ℝ) * δ ^ (d' + 1) ≤ (B / B') ^ n :=
    (choose_mul_pow_le_one_add_pow hδ.le n (d' + 1) (by omega)).trans
      (pow_le_pow_left₀ (by positivity) h1_le_ratio n)
  have hfact_pos : (0 : ℝ) < (Nat.factorial (d' + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow_lb : (n : ℝ) ^ (d' + 1) ≤
      ((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ)) * (B / B') ^ n := by
    have hδp : (0 : ℝ) < δ ^ (d' + 1) := pow_pos hδ _
    calc (n : ℝ) ^ (d' + 1)
        ≤ (2 : ℝ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ) * (Nat.choose n (d' + 1) : ℝ) :=
          hch_nat
      _ = ((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ)) *
            ((Nat.choose n (d' + 1) : ℝ) * δ ^ (d' + 1)) := by
          rw [div_pow]; field_simp [hδp.ne']
      _ ≤ ((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ)) * (B / B') ^ n :=
          mul_le_mul_of_nonneg_left hbinom (by positivity)
  have hmul_q : |q'| * (n : ℝ) ^ d' < ε * (B / B') ^ n := by
    have hstep1 : |q'| * ((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ)) < ε * (n : ℝ) := by
      rwa [div_mul_eq_mul_div, div_lt_iff₀ hε, mul_comm (n : ℝ) ε] at hn2
    have hK_pos : (0 : ℝ) < (2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ) := by positivity
    have hnd_pos : (0 : ℝ) < (n : ℝ) ^ d' := pow_pos hn_pos d'
    have hstep2 : |q'| * (n : ℝ) ^ d' * ((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ)) <
        ε * (n : ℝ) ^ (d' + 1) := by
      calc |q'| * (n : ℝ) ^ d' * ((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ))
          = (|q'| * ((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ))) * (n : ℝ) ^ d' := by
            ring
        _ < (ε * (n : ℝ)) * (n : ℝ) ^ d' := mul_lt_mul_of_pos_right hstep1 hnd_pos
        _ = ε * (n : ℝ) ^ (d' + 1) := by rw [pow_succ]; ring
    have hstep3 : |q'| * (n : ℝ) ^ d' * ((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ)) <
        ε * (((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ)) * (B / B') ^ n) :=
      lt_of_lt_of_le hstep2 (mul_le_mul_of_nonneg_left hpow_lb hε.le)
    have hstep4 : (|q'| * (n : ℝ) ^ d') * ((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ)) <
        (ε * (B / B') ^ n) * ((2 / δ) ^ (d' + 1) * (Nat.factorial (d' + 1) : ℝ)) := by
      linarith
    exact lt_of_mul_lt_mul_right hstep4 hK_pos.le
  have hB'_pow_pos : 0 < B' ^ n := pow_pos hB' n
  have hmul_B' : |q'| * (n : ℝ) ^ d' * B' ^ n < ε * B ^ n := by
    calc |q'| * (n : ℝ) ^ d' * B' ^ n
        < (ε * (B / B') ^ n) * B' ^ n := mul_lt_mul_of_pos_right hmul_q hB'_pow_pos
      _ = ε * B ^ n := by
          rw [div_pow, mul_assoc, div_mul_cancel₀ _ hB'_pow_pos.ne']
  have hB_pow_pos : 0 < B ^ n := pow_pos hB_pos n
  calc |q'| * (n : ℝ) ^ d' * B' ^ n < ε * B ^ n := hmul_B'
    _ ≤ ε * (n : ℝ) ^ d₀ * B ^ n := by
        have : ε * 1 * B ^ n ≤ ε * (n : ℝ) ^ d₀ * B ^ n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnd0_ge hε.le) hB_pow_pos.le
        simpa using this

/-- Existence of a real threshold `N` where the leading term of a strictly descending
`ExpPolyTerm` strictly dominates the tail. -/
private theorem exists_tail_lt_lead {k m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ j, 0 < ρ j)
    (c₀ : langOR.Term (Fin k ⊕ Fin 0)) (d₀ : ℕ) (e₀ : Fin m → ℕ)
    (rest : ExpPolyTerm k m) (hgt : ∀ s ∈ rest, expKeyGt ρ (c₀, d₀, e₀) s)
    (x : Fin k → ℝ) (hc₀ : RealizeTermOR c₀ (Sum.elim x default) ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N,
      |evalExpPoly rest x ρ n| <
        |RealizeTermOR c₀ (Sum.elim x default)| * (n : ℝ) ^ d₀ * expBaseVal ρ e₀ ^ n := by
  let ε : ℝ := |RealizeTermOR c₀ (Sum.elim x default)| / ((rest.length : ℝ) + 1)
  have hε : 0 < ε := by
    have : 0 < |RealizeTermOR c₀ (Sum.elim x default)| := abs_pos.mpr hc₀
    positivity
  have hterm : ∀ s ∈ rest, ∃ Ns : ℕ, ∀ n ≥ Ns,
      |RealizeTermOR s.1 (Sum.elim x default)| * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n <
        ε * (n : ℝ) ^ d₀ * expBaseVal ρ e₀ ^ n := by
    intro s hs
    rcases hgt s hs with hlt | ⟨hbe, hdlt⟩
    · let δ : ℝ := expBaseVal ρ e₀ / expBaseVal ρ s.2.2 - 1
      have hB' : 0 < expBaseVal ρ s.2.2 := expBaseVal_pos hρ s.2.2
      have hδ : 0 < δ := by
        simp only [δ, sub_pos]
        exact (one_lt_div hB').mpr hlt
      let K := |RealizeTermOR s.1 (Sum.elim x default)| / ε *
        ((2 / δ) ^ (s.2.1 + 1) * (Nat.factorial (s.2.1 + 1) : ℝ))
      refine ⟨max (2 * (s.2.1 + 1)) (Nat.ceil (max 0 K) + 1), fun n hn ↦ ?_⟩
      refine tail_term_lt_of_exp_gap hε hB' hδ le_rfl (le_trans (le_max_left _ _) hn) ?_
      have h1 : K ≤ max 0 K := le_max_right _ _
      have h2 : max 0 K ≤ (Nat.ceil (max 0 K) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max 0 K) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hn
      linarith
    · let K := |RealizeTermOR s.1 (Sum.elim x default)| / ε
      refine ⟨max 1 (Nat.ceil (max 0 K) + 1), fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hB_pos : 0 < expBaseVal ρ e₀ := expBaseVal_pos hρ e₀
      have hK_lt : |RealizeTermOR s.1 (Sum.elim x default)| < ε * (n : ℝ) := by
        have h1 : K ≤ max 0 K := le_max_right _ _
        have h2 : max 0 K ≤ (Nat.ceil (max 0 K) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (max 0 K) : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) hn
        have hKn : K < (n : ℝ) := by linarith
        rwa [div_lt_iff₀ hε, mul_comm (n : ℝ) ε] at hKn
      have hpow_le : (n : ℝ) ^ (s.2.1 + 1) ≤ (n : ℝ) ^ d₀ :=
        pow_le_pow_right₀ (by exact_mod_cast hn1) hdlt
      rw [hbe]
      calc |RealizeTermOR s.1 (Sum.elim x default)| * (n : ℝ) ^ s.2.1 * expBaseVal ρ e₀ ^ n
          < (ε * (n : ℝ)) * (n : ℝ) ^ s.2.1 * expBaseVal ρ e₀ ^ n := by
            have h1 : (0 : ℝ) < (n : ℝ) ^ s.2.1 * expBaseVal ρ e₀ ^ n := by positivity
            have := mul_lt_mul_of_pos_right hK_lt h1
            linarith
        _ = ε * (n : ℝ) ^ (s.2.1 + 1) * expBaseVal ρ e₀ ^ n := by rw [pow_succ]; ring
        _ ≤ ε * (n : ℝ) ^ d₀ * expBaseVal ρ e₀ ^ n := by
            have h1 : 0 ≤ expBaseVal ρ e₀ ^ n := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hε.le) h1
  -- Take max threshold over the finite list `rest`.
  have hex_all : ∀ L : ExpPolyTerm k m,
      (∀ s ∈ L, ∃ Ns : ℕ, ∀ n ≥ Ns,
        |RealizeTermOR s.1 (Sum.elim x default)| * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n <
          ε * (n : ℝ) ^ d₀ * expBaseVal ρ e₀ ^ n) →
      ∃ N : ℕ, ∀ n ≥ N,
        |evalExpPoly L x ρ n| ≤ (L.length : ℝ) * (ε * (n : ℝ) ^ d₀ * expBaseVal ρ e₀ ^ n) := by
    intro L
    induction L with
    | nil =>
      intro _; refine ⟨0, fun n _ ↦ by simp [evalExpPoly]⟩
    | cons s L' ih =>
      intro hL
      obtain ⟨Ns, hNs⟩ := hL s (List.mem_cons_self ..)
      obtain ⟨NL, hNL⟩ := ih fun u hu ↦ hL u (List.mem_cons_of_mem s hu)
      refine ⟨max Ns NL, fun n hn ↦ ?_⟩
      rw [evalExpPoly_cons]
      have h1 : |RealizeTermOR s.1 (Sum.elim x default) * (n : ℝ) ^ s.2.1 *
          expBaseVal ρ s.2.2 ^ n| < ε * (n : ℝ) ^ d₀ * expBaseVal ρ e₀ ^ n := by
        have hnn1 : 0 ≤ (n : ℝ) ^ s.2.1 := by positivity
        have hnn2 : 0 ≤ expBaseVal ρ s.2.2 ^ n := by
          exact pow_nonneg (expBaseVal_pos hρ s.2.2).le n
        rw [abs_mul, abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
        exact hNs n (le_trans (le_max_left _ _) hn)
      have h2 := hNL n (le_trans (le_max_right _ _) hn)
      have htri := abs_add_le
        (RealizeTermOR s.1 (Sum.elim x default) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n)
        (evalExpPoly L' x ρ n)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  obtain ⟨N, hN⟩ := hex_all rest hterm
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have h1 := hN n (le_trans (le_max_right _ _) hn)
  have hlen_lt : (rest.length : ℝ) / ((rest.length : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hpos_lead : 0 < |RealizeTermOR c₀ (Sum.elim x default)| * (n : ℝ) ^ d₀ *
      expBaseVal ρ e₀ ^ n := by
    have h1n : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
      (le_trans (le_max_left _ _) hn))
    have hB0 : 0 < expBaseVal ρ e₀ := expBaseVal_pos hρ e₀
    have habs : 0 < |RealizeTermOR c₀ (Sum.elim x default)| := abs_pos.mpr hc₀
    positivity
  calc |evalExpPoly rest x ρ n|
      ≤ (rest.length : ℝ) * (ε * (n : ℝ) ^ d₀ * expBaseVal ρ e₀ ^ n) := h1
    _ = ((rest.length : ℝ) / ((rest.length : ℝ) + 1)) *
        (|RealizeTermOR c₀ (Sum.elim x default)| * (n : ℝ) ^ d₀ * expBaseVal ρ e₀ ^ n) := by
        simp only [ε]; ring
    _ < 1 * (|RealizeTermOR c₀ (Sum.elim x default)| * (n : ℝ) ^ d₀ * expBaseVal ρ e₀ ^ n) :=
        mul_lt_mul_of_pos_right hlen_lt hpos_lead
    _ = |RealizeTermOR c₀ (Sum.elim x default)| * (n : ℝ) ^ d₀ * expBaseVal ρ e₀ ^ n := one_mul _

/-! ### Eventual-truth formulas for sorted `ExpPolyTerm` and QF `langOR` formulas -/

/-- Eventual `= 0` condition for a strictly descending `ExpPolyTerm k m`. -/
def expPolyEventualZero {k m : ℕ} : ExpPolyTerm k m → langOR.Formula (Fin k)
  | [] => orTop
  | s :: rest => orAnd (orEq s.1 orZero) (expPolyEventualZero rest)

/-- Eventual `≥ 0` condition for a strictly descending `ExpPolyTerm k m`. -/
def expPolyEventualNonneg {k m : ℕ} : ExpPolyTerm k m → langOR.Formula (Fin k)
  | [] => orTop
  | s :: rest => orOr (orGt s.1 orZero) (orAnd (orEq s.1 orZero) (expPolyEventualNonneg rest))

private theorem expPolyEventualZero_spec {k m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ j, 0 < ρ j)
    (G : ExpPolyTerm k m) (hG : G.Pairwise (expKeyGt ρ)) (x : Fin k → ℝ) :
    (RealizeOR (expPolyEventualZero G) x → ∃ N : ℕ, ∀ n ≥ N, evalExpPoly G x ρ n = 0) ∧
    (¬ RealizeOR (expPolyEventualZero G) x → ∃ N : ℕ, ∀ n ≥ N, evalExpPoly G x ρ n ≠ 0) := by
  induction G with
  | nil =>
    refine ⟨fun _ ↦ ⟨0, fun _ _ ↦ evalExpPoly_nil x ρ _⟩, fun h ↦ absurd ?_ h⟩
    simp [expPolyEventualZero]
  | cons s rest ih =>
    rw [List.pairwise_cons] at hG
    simp only [expPolyEventualZero, realizeOR_orAnd, realizeOR_orEq, realizeTermOR_orZero]
    by_cases hc : RealizeTermOR s.1 (Sum.elim x default) = 0
    · have heq : ∀ n : ℕ, evalExpPoly (s :: rest) x ρ n = evalExpPoly rest x ρ n := fun n ↦ by
        rw [evalExpPoly_cons, hc, zero_mul, zero_mul, zero_add]
      have hiff : (RealizeTermOR s.1 (Sum.elim x default) = 0 ∧
          RealizeOR (expPolyEventualZero rest) x) ↔ RealizeOR (expPolyEventualZero rest) x := by
        rw [hc]; simp
      simp only [hiff, heq]
      exact ih hG.2
    · refine ⟨fun h ↦ absurd h.1 hc, fun _ ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_tail_lt_lead hρ s.1 s.2.1 s.2.2 rest hG.1 x hc
      refine ⟨max 1 N, fun n hn h0 ↦ ?_⟩
      rw [evalExpPoly_cons] at h0
      have hlt := hN n (le_trans (le_max_right _ _) hn)
      have hrest_eq : evalExpPoly rest x ρ n =
          -(RealizeTermOR s.1 (Sum.elim x default) * (n : ℝ) ^ s.2.1 *
            expBaseVal ρ s.2.2 ^ n) := by linarith
      rw [hrest_eq, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (a := (n : ℝ) ^ s.2.1) (pow_nonneg (Nat.cast_nonneg n) _),
        abs_of_nonneg (a := expBaseVal ρ s.2.2 ^ n) (pow_nonneg (expBaseVal_pos hρ s.2.2).le n)]
        at hlt
      exact lt_irrefl _ hlt

private theorem expPolyEventualNonneg_spec {k m : ℕ} {ρ : Fin m → ℝ} (hρ : ∀ j, 0 < ρ j)
    (G : ExpPolyTerm k m) (hG : G.Pairwise (expKeyGt ρ)) (x : Fin k → ℝ) :
    (RealizeOR (expPolyEventualNonneg G) x → ∃ N : ℕ, ∀ n ≥ N, 0 ≤ evalExpPoly G x ρ n) ∧
    (¬ RealizeOR (expPolyEventualNonneg G) x → ∃ N : ℕ, ∀ n ≥ N, ¬ (0 ≤ evalExpPoly G x ρ n)) := by
  induction G with
  | nil =>
    refine ⟨fun _ ↦ ⟨0, fun _ _ ↦ by simp [evalExpPoly]⟩, fun h ↦ absurd ?_ h⟩
    simp [expPolyEventualNonneg]
  | cons s rest ih =>
    rw [List.pairwise_cons] at hG
    simp only [expPolyEventualNonneg, realizeOR_orOr, realizeOR_orGt, realizeOR_orAnd,
      realizeOR_orEq, realizeTermOR_orZero]
    rcases lt_trichotomy (RealizeTermOR s.1 (Sum.elim x default)) 0 with hneg | hzero | hpos
    · have hnot : ¬ (0 < RealizeTermOR s.1 (Sum.elim x default) ∨
          RealizeTermOR s.1 (Sum.elim x default) = 0 ∧
            RealizeOR (expPolyEventualNonneg rest) x) := by
        rintro (h1 | ⟨h2, _⟩) <;> linarith
      refine ⟨fun h ↦ absurd h hnot, fun _ ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_tail_lt_lead hρ s.1 s.2.1 s.2.2 rest hG.1 x hneg.ne
      refine ⟨max 1 N, fun n hn ↦ ?_⟩
      rw [evalExpPoly_cons, not_le]
      have hlt := hN n (le_trans (le_max_right _ _) hn)
      have habs : |RealizeTermOR s.1 (Sum.elim x default)| =
          -RealizeTermOR s.1 (Sum.elim x default) := abs_of_neg hneg
      rw [habs] at hlt
      have hle := le_abs_self (evalExpPoly rest x ρ n)
      linarith
    · have heq : ∀ n : ℕ, evalExpPoly (s :: rest) x ρ n = evalExpPoly rest x ρ n := fun n ↦ by
        rw [evalExpPoly_cons, hzero, zero_mul, zero_mul, zero_add]
      have hiff : (0 < RealizeTermOR s.1 (Sum.elim x default) ∨
          RealizeTermOR s.1 (Sum.elim x default) = 0 ∧
            RealizeOR (expPolyEventualNonneg rest) x) ↔
          RealizeOR (expPolyEventualNonneg rest) x := by
        rw [hzero]; simp
      simp only [hiff, heq]
      exact ih hG.2
    · refine ⟨fun _ ↦ ?_, fun h ↦ absurd (Or.inl hpos) h⟩
      obtain ⟨N, hN⟩ := exists_tail_lt_lead hρ s.1 s.2.1 s.2.2 rest hG.1 x hpos.ne'
      refine ⟨max 1 N, fun n hn ↦ ?_⟩
      rw [evalExpPoly_cons]
      have hlt := hN n (le_trans (le_max_right _ _) hn)
      rw [abs_of_pos hpos] at hlt
      have hle := neg_abs_le (evalExpPoly rest x ρ n)
      linarith

/-- Structural eventual-truth formula on a quantifier-free `langOR.Formula (Fin (k + 1 + m))`. -/
def eventualTrueQF {k m : ℕ} (φρ : Fin m → langOR.Formula (Fin 1)) :
    langOR.Formula (Fin (k + 1 + m)) → langOR.Formula (Fin k)
  | BoundedFormula.falsum => orBot
  | BoundedFormula.equal t₁ t₂ =>
    expPolyEventualZero (groupSortExpPoly φρ (termToExpPoly (orSub t₁ t₂)))
  | BoundedFormula.rel r ts =>
    match r with
    | Sum.inl r0 => Empty.elim r0
    | Sum.inr r1 =>
      match r1 with
      | FirstOrder.Language.orderRel.le =>
        expPolyEventualNonneg (groupSortExpPoly φρ (termToExpPoly (orSub (ts 1) (ts 0))))
  | BoundedFormula.imp φ ψ => orImp (eventualTrueQF φρ φ) (eventualTrueQF φρ ψ)
  | BoundedFormula.all _ => orBot

private theorem eventualTrueQF_spec {k m : ℕ} {φρ : Fin m → langOR.Formula (Fin 1)}
    {ρ : Fin m → ℝ} (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (hρ_pos : ∀ j, 0 < ρ j) :
    ∀ {ψ : langOR.Formula (Fin (k + 1 + m))}, ψ.IsQF →
      ∀ x : Fin k → ℝ,
        (RealizeOR (eventualTrueQF φρ ψ) x →
          ∃ N : ℕ, ∀ n ≥ N, RealizeOR ψ (evalExpArg x n ρ)) ∧
        (¬ RealizeOR (eventualTrueQF φρ ψ) x →
          ∃ N : ℕ, ∀ n ≥ N, ¬ RealizeOR ψ (evalExpArg x n ρ))
  | BoundedFormula.falsum, _, x => by
    refine ⟨fun h ↦ absurd h (by simp [eventualTrueQF]), fun _ ↦ ⟨0, fun n _ ↦ ?_⟩⟩
    rw [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_falsum]
    exact id
  | BoundedFormula.equal t₁ t₂, _, x => by
    let G := groupSortExpPoly φρ (termToExpPoly (orSub t₁ t₂))
    have hG := pairwise_groupSortExpPoly hρ (termToExpPoly (orSub t₁ t₂))
    have hsp := expPolyEventualZero_spec hρ_pos G hG x
    have hev : ∀ n : ℕ, evalExpPoly G x ρ n =
        RealizeTermOR t₁ (Sum.elim (evalExpArg x n ρ) default) -
          RealizeTermOR t₂ (Sum.elim (evalExpArg x n ρ) default) := fun n ↦ by
      simp only [G, evalExpPoly_groupSortExpPoly hρ, evalExpPoly_termToExpPoly, realizeTermOR_orSub]
    simp only [eventualTrueQF]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨N, hN⟩ := hsp.1 h
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_equal]
      have := hN n hn
      rw [hev n] at this
      exact sub_eq_zero.mp this
    · obtain ⟨N, hN⟩ := hsp.2 h
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_equal]
      have := hN n hn
      rw [hev n] at this
      exact sub_ne_zero.mp this
  | BoundedFormula.rel r ts, _, x => by
    cases r with
    | inl r0 => exact Empty.elim r0
    | inr r1 =>
      cases r1 with
      | le =>
        let G := groupSortExpPoly φρ (termToExpPoly (orSub (ts 1) (ts 0)))
        have hG := pairwise_groupSortExpPoly hρ (termToExpPoly (orSub (ts 1) (ts 0)))
        have hsp := expPolyEventualNonneg_spec hρ_pos G hG x
        have hev : ∀ n : ℕ, evalExpPoly G x ρ n =
            RealizeTermOR (ts 1) (Sum.elim (evalExpArg x n ρ) default) -
              RealizeTermOR (ts 0) (Sum.elim (evalExpArg x n ρ) default) := fun n ↦ by
          simp only [G, evalExpPoly_groupSortExpPoly hρ, evalExpPoly_termToExpPoly,
            realizeTermOR_orSub]
        simp only [eventualTrueQF]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨N, hN⟩ := hsp.1 h
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_rel_le]
          have := hN n hn
          rw [hev n] at this
          linarith
        · obtain ⟨N, hN⟩ := hsp.2 h
          refine ⟨N, fun n hn ↦ ?_⟩
          rw [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_rel_le]
          have := hN n hn
          rw [hev n] at this
          linarith
  | BoundedFormula.imp ψ₁ ψ₂, hψ, x => by
    cases hψ with
    | of_isAtomic ha => cases ha
    | imp h₁ h₂ =>
      have ih₁ := eventualTrueQF_spec hρ hρ_pos h₁ x
      have ih₂ := eventualTrueQF_spec hρ hρ_pos h₂ x
      simp only [eventualTrueQF, realizeOR_orImp]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · by_cases h1 : RealizeOR (eventualTrueQF φρ ψ₁) x
        · obtain ⟨N₂, hN₂⟩ := ih₂.1 (h h1)
          refine ⟨N₂, fun n hn ↦ ?_⟩
          rw [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_imp]
          exact fun _ ↦ (realizeOR_iff_realizeBoundedOR _ _).mp (hN₂ n hn)
        · obtain ⟨N₁, hN₁⟩ := ih₁.2 h1
          refine ⟨N₁, fun n hn ↦ ?_⟩
          rw [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_imp]
          exact fun h1n ↦ absurd ((realizeOR_iff_realizeBoundedOR _ _).mpr h1n) (hN₁ n hn)
      · have h1 : RealizeOR (eventualTrueQF φρ ψ₁) x := by
          by_contra hc; exact h fun h' ↦ absurd h' hc
        have h2 : ¬ RealizeOR (eventualTrueQF φρ ψ₂) x := fun h' ↦ h fun _ ↦ h'
        obtain ⟨N₁, hN₁⟩ := ih₁.1 h1
        obtain ⟨N₂, hN₂⟩ := ih₂.2 h2
        refine ⟨max N₁ N₂, fun n hn h_imp ↦ ?_⟩
        rw [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_imp] at h_imp
        have hn1 := (realizeOR_iff_realizeBoundedOR _ _).mp (hN₁ n (le_trans (le_max_left _ _) hn))
        exact hN₂ n (le_trans (le_max_right _ _) hn)
          ((realizeOR_iff_realizeBoundedOR _ _).mpr (h_imp hn1))
  | BoundedFormula.all _, hψ, _ => by
    cases hψ with
    | of_isAtomic ha => cases ha

/-! ### Computable eventual-truth formulas (Lemma 10(a)-(b)) -/

/-- **Lemma 10(b) (`thm:omin-effective`)**: Computable `langOR` formula representing the set
`A = { x ∈ ℝ^k | ∃ N, ∀ n ≥ N, φ(x, n, ρ_1^n, …, ρ_m^n) }`. -/
def computeEventualTrue {k m : ℕ} (φ : langOR.Formula (Fin (k + 1 + m)))
    (φρ : Fin m → langOR.Formula (Fin 1)) : langOR.Formula (Fin k) :=
  eventualTrueQF φρ (elimQuantifiers φ)

/-- **Lemma 10(b) (`thm:omin-effective`)**: Computable `langOR` formula representing the set
`B = { x ∈ ℝ^k | ∃ N, ∀ n ≥ N, ¬ φ(x, n, ρ_1^n, …, ρ_m^n) }`. -/
def computeEventualFalse {k m : ℕ} (φ : langOR.Formula (Fin (k + 1 + m)))
    (φρ : Fin m → langOR.Formula (Fin 1)) : langOR.Formula (Fin k) :=
  orNot (computeEventualTrue φ φρ)

/-- **Lemma 10(a) (`thm:omin-effective`)**: For every `x ∈ ℝ^k`, `φ(x, n, ρ^n)` holds either for
all sufficiently large `n` or for no sufficiently large `n` (`A ∪ B = ℝ^k`). -/
theorem omin_effective_dichotomy {k m : ℕ} (φ : langOR.Formula (Fin (k + 1 + m)))
    {φρ : Fin m → langOR.Formula (Fin 1)} {ρ : Fin m → ℝ}
    (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (hρ_pos : ∀ j, 0 < ρ j) (x : Fin k → ℝ) :
    (∃ N : ℕ, ∀ n ≥ N, RealizeOR φ (evalExpArg x n ρ)) ∨
      (∃ N : ℕ, ∀ n ≥ N, ¬ RealizeOR φ (evalExpArg x n ρ)) := by
  have hsp := eventualTrueQF_spec hρ hρ_pos (isQF_elimQuantifiers φ) x
  by_cases h : RealizeOR (eventualTrueQF φρ (elimQuantifiers φ)) x
  · left
    obtain ⟨N, hN⟩ := hsp.1 h
    exact ⟨N, fun n hn ↦ (realizeOR_elimQuantifiers φ _).mp (hN n hn)⟩
  · right
    obtain ⟨N, hN⟩ := hsp.2 h
    exact ⟨N, fun n hn hφ ↦ hN n hn ((realizeOR_elimQuantifiers φ _).mpr hφ)⟩

/-- **Lemma 10(b) (`thm:omin-effective`, soundness of `computeEventualTrue`)**:
`computeEventualTrue φ φρ` represents `A`. -/
theorem computeEventualTrue_spec {k m : ℕ} (φ : langOR.Formula (Fin (k + 1 + m)))
    {φρ : Fin m → langOR.Formula (Fin 1)} {ρ : Fin m → ℝ}
    (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (hρ_pos : ∀ j, 0 < ρ j) (x : Fin k → ℝ) :
    RealizeOR (computeEventualTrue φ φρ) x ↔
      ∃ N : ℕ, ∀ n ≥ N, RealizeOR φ (evalExpArg x n ρ) := by
  have hsp := eventualTrueQF_spec hρ hρ_pos (isQF_elimQuantifiers φ) x
  constructor
  · intro h
    obtain ⟨N, hN⟩ := hsp.1 h
    exact ⟨N, fun n hn ↦ (realizeOR_elimQuantifiers φ _).mp (hN n hn)⟩
  · rintro ⟨N, hN⟩
    by_contra hnot
    obtain ⟨N', hN'⟩ := hsp.2 hnot
    exact hN' (max N N') (le_max_right _ _)
      ((realizeOR_elimQuantifiers φ _).mpr (hN (max N N') (le_max_left _ _)))

/-- **Lemma 10(b) (`thm:omin-effective`, soundness of `computeEventualFalse`)**:
`computeEventualFalse φ φρ` represents `B`. -/
theorem computeEventualFalse_spec {k m : ℕ} (φ : langOR.Formula (Fin (k + 1 + m)))
    {φρ : Fin m → langOR.Formula (Fin 1)} {ρ : Fin m → ℝ}
    (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (hρ_pos : ∀ j, 0 < ρ j) (x : Fin k → ℝ) :
    RealizeOR (computeEventualFalse φ φρ) x ↔
      ∃ N : ℕ, ∀ n ≥ N, ¬ RealizeOR φ (evalExpArg x n ρ) := by
  rw [computeEventualFalse, realizeOR_orNot, computeEventualTrue_spec φ hρ hρ_pos x]
  constructor
  · intro hnot
    rcases omin_effective_dichotomy φ hρ hρ_pos x with hA | hB
    · exact absurd hA hnot
    · exact hB
  · rintro ⟨N', hN'⟩ ⟨N, hN⟩
    exact hN' (max N N') (le_max_right _ _) (hN (max N N') (le_max_left _ _))

/-! ### Computable threshold `N` for rational points (Lemma 10(c)) -/

/-- Exact rational evaluation of a formula-level `langOR` term at `x : Fin k → ℚ`. -/
def evalTermRat {k : ℕ} : langOR.Term (Fin k ⊕ Fin 0) → (Fin k → ℚ) → ℚ
  | Term.var (Sum.inl i), x => x i
  | Term.var (Sum.inr j), _ => Fin.elim0 j
  | Term.func f ts, x =>
    match f with
    | Sum.inr r => Empty.elim r
    | Sum.inl FirstOrder.ringFunc.zero => 0
    | Sum.inl FirstOrder.ringFunc.one => 1
    | Sum.inl FirstOrder.ringFunc.neg => -(evalTermRat (ts 0) x)
    | Sum.inl FirstOrder.ringFunc.add => evalTermRat (ts 0) x + evalTermRat (ts 1) x
    | Sum.inl FirstOrder.ringFunc.mul => evalTermRat (ts 0) x * evalTermRat (ts 1) x

private theorem realizeTermOR_eq_evalTermRat {k : ℕ} (t : langOR.Term (Fin k ⊕ Fin 0))
    (x : Fin k → ℚ) :
    RealizeTermOR t (Sum.elim (fun i ↦ (x i : ℝ)) default) = (evalTermRat t x : ℝ) := by
  induction t with
  | var v =>
    rcases v with i | j
    · simp [evalTermRat]
    · exact Fin.elim0 j
  | func f ts ih =>
    rcases f with rf | r
    · cases rf with
      | zero => simp [evalTermRat]
      | one => simp [evalTermRat]
      | neg => rw [realizeTermOR_neg, ih 0]; simp [evalTermRat]
      | add => rw [realizeTermOR_add, ih 0, ih 1]; simp [evalTermRat]
      | mul => rw [realizeTermOR_mul, ih 0, ih 1]; simp [evalTermRat]
    · exact Empty.elim r

/-- Computable per-term dominance threshold for a single tail term `s` against `(q₀, d₀, e₀)`. -/
def expTailTermThreshold {k m : ℕ} (φρ : Fin m → langOR.Formula (Fin 1))
    (ε : ℚ) (e₀ : Fin m → ℕ)
    (s : langOR.Term (Fin k ⊕ Fin 0) × ℕ × (Fin m → ℕ)) (x : Fin k → ℚ) : ℕ :=
  let q' : ℚ := |evalTermRat s.1 x|
  if decideThR0 (expBaseLtSentence φρ s.2.2 e₀) then
    let M : ℕ := max 1 (cauchyBound (annihilatingPoly (expInvGapFormula φρ e₀ s.2.2)))
    let K : ℚ := (q' / ε) * (((2 * M : ℕ) : ℚ) ^ (s.2.1 + 1) * (Nat.factorial (s.2.1 + 1) : ℚ))
    max (2 * (s.2.1 + 1)) (Nat.ceil (max 0 K) + 1)
  else
    max 1 (Nat.ceil (max 0 (q' / ε)) + 1)

/-- Computable sign-stabilization threshold for a strictly descending `ExpPolyTerm k m` at a
rational point `x : Fin k → ℚ`. -/
def expPolyThreshold {k m : ℕ} (φρ : Fin m → langOR.Formula (Fin 1)) :
    ExpPolyTerm k m → (Fin k → ℚ) → ℕ
  | [], _ => 0
  | s :: rest, x =>
    let q₀ : ℚ := evalTermRat s.1 x
    if q₀ = 0 then expPolyThreshold φρ rest x
    else
      let ε : ℚ := |q₀| / ((rest.length : ℚ) + 1)
      rest.foldl (fun acc u ↦ max acc (expTailTermThreshold φρ ε s.2.2 u x)) 1

private theorem expPolyThreshold_spec {k m : ℕ} {φρ : Fin m → langOR.Formula (Fin 1)}
    {ρ : Fin m → ℝ} (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (hρ_pos : ∀ j, 0 < ρ j)
    (G : ExpPolyTerm k m) (hG : G.Pairwise (expKeyGt ρ)) (x : Fin k → ℚ) :
    let xr : Fin k → ℝ := fun i ↦ (x i : ℝ)
    ∀ n ≥ expPolyThreshold φρ G x,
      (evalExpPoly G xr ρ n = 0 ↔ RealizeOR (expPolyEventualZero G) xr) ∧
      (0 ≤ evalExpPoly G xr ρ n ↔ RealizeOR (expPolyEventualNonneg G) xr) := by
  intro xr
  induction G with
  | nil =>
    intro n _
    simp [evalExpPoly, expPolyEventualZero, expPolyEventualNonneg]
  | cons s rest ih =>
    rw [List.pairwise_cons] at hG
    simp only [expPolyThreshold]
    split_ifs with hq0
    · have hreal0 : RealizeTermOR s.1 (Sum.elim xr default) = 0 := by
        rw [realizeTermOR_eq_evalTermRat, hq0, Rat.cast_zero]
      intro n hn
      have hev : evalExpPoly (s :: rest) xr ρ n = evalExpPoly rest xr ρ n := by
        rw [evalExpPoly_cons, hreal0, zero_mul, zero_mul, zero_add]
      have hsub := ih hG.2 n hn
      rw [hev]
      simp only [expPolyEventualZero, expPolyEventualNonneg, realizeOR_orAnd, realizeOR_orOr,
        realizeOR_orGt, realizeOR_orEq, realizeTermOR_orZero]
      rw [hreal0]
      simpa using hsub
    · intro n hn
      let q₀ : ℚ := evalTermRat s.1 x
      let ε : ℚ := |q₀| / ((rest.length : ℚ) + 1)
      have hε_pos : 0 < (ε : ℝ) := by
        have hq0_pos : (0 : ℝ) < |(q₀ : ℝ)| := abs_pos.mpr (by exact_mod_cast hq0)
        simp only [ε, Rat.cast_div, Rat.cast_abs, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
        positivity
      have hfold_ge : ∀ (L : ExpPolyTerm k m) (init : ℕ),
          init ≤ L.foldl (fun acc u ↦ max acc (expTailTermThreshold φρ ε s.2.2 u x)) init ∧
          ∀ u ∈ L, expTailTermThreshold φρ ε s.2.2 u x ≤
            L.foldl (fun acc u ↦ max acc (expTailTermThreshold φρ ε s.2.2 u x)) init := by
        intro L
        induction L with
        | nil => intro init; exact ⟨le_rfl, fun _ h ↦ by cases h⟩
        | cons u L' ihL =>
          intro init
          have h1 := ihL (max init (expTailTermThreshold φρ ε s.2.2 u x))
          refine ⟨le_trans (le_max_left _ _) h1.1, fun v hv ↦ ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact le_trans (le_max_right _ _) h1.1
          · exact h1.2 v hv'
      have h1_le_n : 1 ≤ n := le_trans (hfold_ge rest 1).1 hn
      have hterm_lt : ∀ u ∈ rest,
          |RealizeTermOR u.1 (Sum.elim xr default)| * (n : ℝ) ^ u.2.1 * expBaseVal ρ u.2.2 ^ n <
            (ε : ℝ) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n := by
        intro u hu
        have hnu : expTailTermThreshold φρ ε s.2.2 u x ≤ n :=
          le_trans ((hfold_ge rest 1).2 u hu) hn
        have hre_u : RealizeTermOR u.1 (Sum.elim xr default) = (evalTermRat u.1 x : ℝ) :=
          realizeTermOR_eq_evalTermRat u.1 x
        rw [hre_u]
        rcases hG.1 u hu with hlt | ⟨hbe, hdlt⟩
        · have hdec : decideThR0 (expBaseLtSentence φρ u.2.2 s.2.2) = true := by
            rw [decideThR0_eq_true_iff, realizeORSentence_expBaseLtSentence hρ]; exact hlt
          simp only [expTailTermThreshold, hdec, ↓reduceIte] at hnu
          set M : ℕ := max 1 (cauchyBound (annihilatingPoly (expInvGapFormula φρ s.2.2 u.2.2)))
          have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
            (le_max_left _ _))
          let δ : ℝ := 1 / (M : ℝ)
          have hδ_pos : 0 < δ := by positivity
          have hgap : δ ≤ expBaseVal ρ s.2.2 / expBaseVal ρ u.2.2 - 1 := by
            have hrep := representsRealAlg_expInvGapFormula hρ hlt
            have hbd := abs_le_cauchyBound (annihilatingPoly_ne_zero _)
              (annihilatingPoly_eval_eq_zero hrep)
            have hB' : 0 < expBaseVal ρ u.2.2 := expBaseVal_pos hρ_pos u.2.2
            have hdiff_pos : 0 < expBaseVal ρ s.2.2 - expBaseVal ρ u.2.2 := sub_pos.mpr hlt
            have hinv_le : expBaseVal ρ u.2.2 / (expBaseVal ρ s.2.2 - expBaseVal ρ u.2.2) ≤
                (M : ℝ) := by
              have h1 := le_trans (le_abs_self _) hbd
              have h2 : (cauchyBound (annihilatingPoly (expInvGapFormula φρ s.2.2 u.2.2)) : ℝ) ≤
                  (M : ℝ) := by exact_mod_cast le_max_right 1 _
              exact h1.trans h2
            have hratio : expBaseVal ρ s.2.2 / expBaseVal ρ u.2.2 - 1 =
                (expBaseVal ρ s.2.2 - expBaseVal ρ u.2.2) / expBaseVal ρ u.2.2 := by
              field_simp [hB'.ne']
            rw [hratio, div_le_div_iff₀ hM_pos hB', one_mul, mul_comm]
            rwa [div_le_iff₀ hdiff_pos] at hinv_le
          refine tail_term_lt_of_exp_gap hε_pos (expBaseVal_pos hρ_pos u.2.2) hδ_pos hgap
            (le_trans (le_max_left _ _) hnu) ?_
          have h2δ : 2 / δ = ((2 * M : ℕ) : ℝ) := by
            simp only [δ, Nat.cast_mul, Nat.cast_ofNat]
            field_simp [hM_pos.ne']
          rw [h2δ]
          set Kq : ℚ := (|evalTermRat u.1 x| / ε) *
            (((2 * M : ℕ) : ℚ) ^ (u.2.1 + 1) * (Nat.factorial (u.2.1 + 1) : ℚ))
          have hKq_cast : (Kq : ℝ) = |(evalTermRat u.1 x : ℝ)| / (ε : ℝ) *
              (((2 * M : ℕ) : ℝ) ^ (u.2.1 + 1) * (Nat.factorial (u.2.1 + 1) : ℝ)) := by
            simp [Kq]
          rw [← hKq_cast]
          have h1 : (Kq : ℝ) ≤ (max 0 Kq : ℚ) := by exact_mod_cast le_max_right 0 Kq
          have h2 : ((max 0 Kq : ℚ) : ℝ) ≤ (Nat.ceil (max 0 Kq) : ℝ) := by
            exact_mod_cast Nat.le_ceil (max 0 Kq)
          have h3 : (Nat.ceil (max 0 Kq) : ℝ) + 1 ≤ (n : ℝ) := by
            exact_mod_cast le_trans (le_max_right _ _) hnu
          linarith
        · have hdec : decideThR0 (expBaseLtSentence φρ u.2.2 s.2.2) = false := by
            cases h : decideThR0 (expBaseLtSentence φρ u.2.2 s.2.2)
            · rfl
            · rw [decideThR0_eq_true_iff, realizeORSentence_expBaseLtSentence hρ] at h
              linarith
          simp only [expTailTermThreshold, hdec, Bool.false_eq_true, ↓reduceIte] at hnu
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hK_lt : |(evalTermRat u.1 x : ℝ)| < (ε : ℝ) * (n : ℝ) := by
            set Kq : ℚ := |evalTermRat u.1 x| / ε
            have h1 : (Kq : ℝ) ≤ (max 0 Kq : ℚ) := by exact_mod_cast le_max_right 0 Kq
            have h2 : ((max 0 Kq : ℚ) : ℝ) ≤ (Nat.ceil (max 0 Kq) : ℝ) := by
              exact_mod_cast Nat.le_ceil (max 0 Kq)
            have h3 : (Nat.ceil (max 0 Kq) : ℝ) + 1 ≤ (n : ℝ) := by
              exact_mod_cast le_trans (le_max_right _ _) hnu
            have hKn : |(evalTermRat u.1 x : ℝ)| / (ε : ℝ) < (n : ℝ) := by
              have hcast : (Kq : ℝ) = |(evalTermRat u.1 x : ℝ)| / (ε : ℝ) := by simp [Kq]
              linarith
            rwa [div_lt_iff₀ hε_pos, mul_comm (n : ℝ) (ε : ℝ)] at hKn
          have hpow_le : (n : ℝ) ^ (u.2.1 + 1) ≤ (n : ℝ) ^ s.2.1 :=
            pow_le_pow_right₀ (by exact_mod_cast h1_le_n) hdlt
          rw [hbe]
          calc |(evalTermRat u.1 x : ℝ)| * (n : ℝ) ^ u.2.1 * expBaseVal ρ s.2.2 ^ n
              < ((ε : ℝ) * (n : ℝ)) * (n : ℝ) ^ u.2.1 * expBaseVal ρ s.2.2 ^ n := by
                have h1 : (0 : ℝ) < (n : ℝ) ^ u.2.1 * expBaseVal ρ s.2.2 ^ n := by
                  have := expBaseVal_pos hρ_pos s.2.2; positivity
                have := mul_lt_mul_of_pos_right hK_lt h1
                linarith
            _ = (ε : ℝ) * (n : ℝ) ^ (u.2.1 + 1) * expBaseVal ρ s.2.2 ^ n := by rw [pow_succ]; ring
            _ ≤ (ε : ℝ) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n := by
                have h1 : 0 ≤ expBaseVal ρ s.2.2 ^ n :=
                  pow_nonneg (expBaseVal_pos hρ_pos s.2.2).le n
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hε_pos.le) h1
      -- Sum the per-term bounds over `rest`.
      have hsum_le : ∀ L : ExpPolyTerm k m,
          (∀ u ∈ L, |RealizeTermOR u.1 (Sum.elim xr default)| * (n : ℝ) ^ u.2.1 *
            expBaseVal ρ u.2.2 ^ n < (ε : ℝ) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n) →
          |evalExpPoly L xr ρ n| ≤ (L.length : ℝ) *
            ((ε : ℝ) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n) := by
        intro L
        induction L with
        | nil => intro _; simp [evalExpPoly]
        | cons u L' ihL =>
          intro hL
          rw [evalExpPoly_cons]
          have h1 : |RealizeTermOR u.1 (Sum.elim xr default) * (n : ℝ) ^ u.2.1 *
              expBaseVal ρ u.2.2 ^ n| < (ε : ℝ) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n := by
            rw [abs_mul, abs_mul,
              abs_of_nonneg (a := (n : ℝ) ^ u.2.1) (pow_nonneg (Nat.cast_nonneg n) _),
              abs_of_nonneg (a := expBaseVal ρ u.2.2 ^ n)
                (pow_nonneg (expBaseVal_pos hρ_pos u.2.2).le n)]
            exact hL u (List.mem_cons_self ..)
          have h2 := ihL fun v hv ↦ hL v (List.mem_cons_of_mem u hv)
          have htri := abs_add_le
            (RealizeTermOR u.1 (Sum.elim xr default) * (n : ℝ) ^ u.2.1 * expBaseVal ρ u.2.2 ^ n)
            (evalExpPoly L' xr ρ n)
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith
      have hreal_q0 : RealizeTermOR s.1 (Sum.elim xr default) = (q₀ : ℝ) :=
        realizeTermOR_eq_evalTermRat s.1 x
      have htail_lt : |evalExpPoly rest xr ρ n| <
          |(q₀ : ℝ)| * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n := by
        have hlen_lt : (rest.length : ℝ) / ((rest.length : ℝ) + 1) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        have hlead_pos : 0 < |(q₀ : ℝ)| * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n := by
          have hq0_pos : 0 < |(q₀ : ℝ)| := abs_pos.mpr (by exact_mod_cast hq0)
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hB0 : 0 < expBaseVal ρ s.2.2 := expBaseVal_pos hρ_pos s.2.2
          positivity
        calc |evalExpPoly rest xr ρ n|
            ≤ (rest.length : ℝ) * ((ε : ℝ) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n) :=
              hsum_le rest hterm_lt
          _ = ((rest.length : ℝ) / ((rest.length : ℝ) + 1)) *
              (|(q₀ : ℝ)| * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n) := by
              simp only [ε, Rat.cast_div, Rat.cast_abs, Rat.cast_add, Rat.cast_natCast,
                Rat.cast_one]
              ring
          _ < 1 * (|(q₀ : ℝ)| * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n) :=
              mul_lt_mul_of_pos_right hlen_lt hlead_pos
          _ = |(q₀ : ℝ)| * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n := one_mul _
      rw [evalExpPoly_cons, hreal_q0]
      simp only [expPolyEventualZero, expPolyEventualNonneg, realizeOR_orAnd, realizeOR_orOr,
        realizeOR_orGt, realizeOR_orEq, realizeTermOR_orZero, hreal_q0]
      have hq0_ne : (q₀ : ℝ) ≠ 0 := by exact_mod_cast hq0
      constructor
      · constructor
        · intro h0
          have hrest_eq : evalExpPoly rest xr ρ n =
              -((q₀ : ℝ) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n) := by linarith
          rw [hrest_eq, abs_neg, abs_mul, abs_mul,
            abs_of_nonneg (a := (n : ℝ) ^ s.2.1) (pow_nonneg (Nat.cast_nonneg n) _),
            abs_of_nonneg (a := expBaseVal ρ s.2.2 ^ n)
              (pow_nonneg (expBaseVal_pos hρ_pos s.2.2).le n)] at htail_lt
          exact absurd htail_lt (lt_irrefl _)
        · intro h; exact absurd h.1 hq0_ne
      · rcases lt_or_gt_of_ne hq0_ne with hneg | hpos
        · rw [abs_of_neg hneg] at htail_lt
          have hle := le_abs_self (evalExpPoly rest xr ρ n)
          have hval_neg : (q₀ : ℝ) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n +
              evalExpPoly rest xr ρ n < 0 := by linarith
          simp only [not_le.mpr hval_neg, false_iff, not_or]
          exact ⟨by linarith, fun h ↦ absurd h.1 hneg.ne⟩
        · rw [abs_of_pos hpos] at htail_lt
          have hle := neg_abs_le (evalExpPoly rest xr ρ n)
          have hval_pos : 0 < (q₀ : ℝ) * (n : ℝ) ^ s.2.1 * expBaseVal ρ s.2.2 ^ n +
              evalExpPoly rest xr ρ n := by linarith
          simp [hval_pos.le, hpos]

/-- Structural computable threshold on a quantifier-free `langOR.Formula (Fin (k + 1 + m))`. -/
def eventualThresholdQF {k m : ℕ} (φρ : Fin m → langOR.Formula (Fin 1)) :
    langOR.Formula (Fin (k + 1 + m)) → (Fin k → ℚ) → ℕ
  | BoundedFormula.falsum, _ => 0
  | BoundedFormula.equal t₁ t₂, x =>
    expPolyThreshold φρ (groupSortExpPoly φρ (termToExpPoly (orSub t₁ t₂))) x
  | BoundedFormula.rel r ts, x =>
    match r with
    | Sum.inl r0 => Empty.elim r0
    | Sum.inr r1 =>
      match r1 with
      | FirstOrder.Language.orderRel.le =>
        expPolyThreshold φρ (groupSortExpPoly φρ (termToExpPoly (orSub (ts 1) (ts 0)))) x
  | BoundedFormula.imp φ ψ, x => max (eventualThresholdQF φρ φ x) (eventualThresholdQF φρ ψ x)
  | BoundedFormula.all _, _ => 0

private theorem eventualThresholdQF_spec {k m : ℕ} {φρ : Fin m → langOR.Formula (Fin 1)}
    {ρ : Fin m → ℝ} (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (hρ_pos : ∀ j, 0 < ρ j) :
    ∀ {ψ : langOR.Formula (Fin (k + 1 + m))}, ψ.IsQF →
      ∀ (x : Fin k → ℚ) (n : ℕ), eventualThresholdQF φρ ψ x ≤ n →
        (RealizeOR ψ (evalExpArg (fun i ↦ (x i : ℝ)) n ρ) ↔
          RealizeOR (eventualTrueQF φρ ψ) (fun i ↦ (x i : ℝ)))
  | BoundedFormula.falsum, _, _, _, _ => by
    rw [eventualTrueQF, realizeOR_orBot, realizeOR_iff_realizeBoundedOR, realizeBoundedOR_falsum]
  | BoundedFormula.equal t₁ t₂, _, x, n, hn => by
    simp only [eventualThresholdQF] at hn
    let G := groupSortExpPoly φρ (termToExpPoly (orSub t₁ t₂))
    have hG := pairwise_groupSortExpPoly hρ (termToExpPoly (orSub t₁ t₂))
    have hsp := (expPolyThreshold_spec hρ hρ_pos G hG x n hn).1
    have hev : evalExpPoly G (fun i ↦ (x i : ℝ)) ρ n =
        RealizeTermOR t₁ (Sum.elim (evalExpArg (fun i ↦ (x i : ℝ)) n ρ) default) -
          RealizeTermOR t₂ (Sum.elim (evalExpArg (fun i ↦ (x i : ℝ)) n ρ) default) := by
      simp only [G, evalExpPoly_groupSortExpPoly hρ, evalExpPoly_termToExpPoly, realizeTermOR_orSub]
    rw [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_equal, eventualTrueQF, ← hsp, hev,
      sub_eq_zero]
  | BoundedFormula.rel r ts, _, x, n, hn => by
    cases r with
    | inl r0 => exact Empty.elim r0
    | inr r1 =>
      cases r1 with
      | le =>
        simp only [eventualThresholdQF] at hn
        let G := groupSortExpPoly φρ (termToExpPoly (orSub (ts 1) (ts 0)))
        have hG := pairwise_groupSortExpPoly hρ (termToExpPoly (orSub (ts 1) (ts 0)))
        have hsp := (expPolyThreshold_spec hρ hρ_pos G hG x n hn).2
        have hev : evalExpPoly G (fun i ↦ (x i : ℝ)) ρ n =
            RealizeTermOR (ts 1) (Sum.elim (evalExpArg (fun i ↦ (x i : ℝ)) n ρ) default) -
              RealizeTermOR (ts 0) (Sum.elim (evalExpArg (fun i ↦ (x i : ℝ)) n ρ) default) := by
          simp only [G, evalExpPoly_groupSortExpPoly hρ, evalExpPoly_termToExpPoly,
            realizeTermOR_orSub]
        rw [realizeOR_iff_realizeBoundedOR, realizeBoundedOR_rel_le, eventualTrueQF, ← hsp, hev,
          sub_nonneg]
  | BoundedFormula.imp ψ₁ ψ₂, hψ, x, n, hn => by
    cases hψ with
    | of_isAtomic ha => cases ha
    | imp h₁ h₂ =>
      simp only [eventualThresholdQF] at hn
      have ih₁ := eventualThresholdQF_spec hρ hρ_pos h₁ x n (le_trans (le_max_left _ _) hn)
      have ih₂ := eventualThresholdQF_spec hρ hρ_pos h₂ x n (le_trans (le_max_right _ _) hn)
      rw [eventualTrueQF, realizeOR_orImp, realizeOR_iff_realizeBoundedOR, realizeBoundedOR_imp,
        ← realizeOR_iff_realizeBoundedOR, ← realizeOR_iff_realizeBoundedOR, ih₁, ih₂]
  | BoundedFormula.all _, hψ, _, _, _ => by
    cases hψ with
    | of_isAtomic ha => cases ha

/-- **Lemma 10(c) (`thm:omin-effective`)**: Computable stabilization threshold `N : ℕ` for any
rational point `x : Fin k → ℚ`. -/
def computeEventualThreshold {k m : ℕ} (φ : langOR.Formula (Fin (k + 1 + m)))
    (φρ : Fin m → langOR.Formula (Fin 1)) (x : Fin k → ℚ) : ℕ :=
  eventualThresholdQF φρ (elimQuantifiers φ) x

/-- **Strong soundness of `computeEventualThreshold` (Lemma 10(c))**: For every `x : Fin k → ℚ`
and every `n ≥ computeEventualThreshold φ φρ x`, `φ(x, n, ρ^n)` agrees with its eventual truth
value. In particular, when `x ∈ B`, `¬ φ(x, n, ρ^n)` holds for all `n ≥ N`. -/
theorem computeEventualThreshold_iff {k m : ℕ} (φ : langOR.Formula (Fin (k + 1 + m)))
    {φρ : Fin m → langOR.Formula (Fin 1)} {ρ : Fin m → ℝ}
    (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (hρ_pos : ∀ j, 0 < ρ j)
    (x : Fin k → ℚ) {n : ℕ} (hn : computeEventualThreshold φ φρ x ≤ n) :
    RealizeOR φ (evalExpArg (fun i ↦ (x i : ℝ)) n ρ) ↔
      RealizeOR (computeEventualTrue φ φρ) (fun i ↦ (x i : ℝ)) := by
  rw [← realizeOR_elimQuantifiers φ]
  exact eventualThresholdQF_spec hρ hρ_pos (isQF_elimQuantifiers φ) x n hn

/-- **Lemma 10(c) (`thm:omin-effective`)**: If `x ∈ B ∩ ℚ^k`, then for all
`n ≥ computeEventualThreshold φ φρ x`, `φ(x, n, ρ^n)` does not hold. -/
theorem computeEventualThreshold_spec {k m : ℕ} (φ : langOR.Formula (Fin (k + 1 + m)))
    {φρ : Fin m → langOR.Formula (Fin 1)} {ρ : Fin m → ℝ}
    (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (hρ_pos : ∀ j, 0 < ρ j)
    {x : Fin k → ℚ}
    (hxB : ∃ N₀ : ℕ, ∀ n ≥ N₀, ¬ RealizeOR φ (evalExpArg (fun i ↦ (x i : ℝ)) n ρ)) :
    ∀ n ≥ computeEventualThreshold φ φρ x,
      ¬ RealizeOR φ (evalExpArg (fun i ↦ (x i : ℝ)) n ρ) := by
  intro n hn
  rw [computeEventualThreshold_iff φ hρ hρ_pos x hn]
  have hF : RealizeOR (computeEventualFalse φ φρ) (fun i ↦ (x i : ℝ)) :=
    (computeEventualFalse_spec φ hρ hρ_pos _).mpr hxB
  simpa [computeEventualFalse] using hF

/-! ### Lemma 11 (`thm:omin-effective-2`): Effective Kuratowski limit shapes -/

/-- Auxiliary `langOR` formula on `Fin ((d + 1) + 1 + m)` encoding
`0 < ε ∧ ∃ y ∈ ℝ^d, ‖y - x‖² < ε² ∧ φ(y, n, y_0, …, y_{m-1})`, where variable `0` is `ε`,
variables `1..d` are `x`, variable `d + 1` is `n`, and variables `d + 2..d + 1 + m` are `ρ^n`. -/
def nearExpFormula {d m : ℕ} (φ : langOR.Formula (Fin (d + 1 + m))) :
    langOR.Formula (Fin ((d + 1) + 1 + m)) :=
  let N := d + ((d + 1) + 1 + m)
  let εVar := orFreeVar (n := N) ⟨d, by omega⟩
  let xVar : Fin d → langOR.Term (Fin N ⊕ Fin 0) :=
    fun i ↦ orFreeVar (n := N) ⟨d + 1 + i.val, by omega⟩
  let yVar : Fin d → langOR.Term (Fin N ⊕ Fin 0) :=
    fun i ↦ orFreeVar (n := N) ⟨i.val, by omega⟩
  let sqDist := orFinSumTerm d fun i ↦ orPow (orSub (yVar i) (xVar i)) 2
  let embφ : Fin (d + 1 + m) → Fin N := fun idx ↦
    if h1 : idx.val < d then ⟨idx.val, by omega⟩
    else ⟨d + 1 + idx.val, by omega⟩
  orExistsMany d (orAnd (orLt orZero εVar)
    (orAnd (orLt sqDist (orPow εVar 2)) (orRelabel embφ φ)))

private theorem realizeOR_nearExpFormula {d m : ℕ} (φ : langOR.Formula (Fin (d + 1 + m)))
    (ρ : Fin m → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    RealizeOR (nearExpFormula φ) (evalExpArg (Fin.cons ε x.ofLp) n ρ) ↔
      0 < ε ∧ ∃ y : EuclideanSpace ℝ (Fin d),
        dist x y < ε ∧ RealizeOR φ (evalExpArg y.ofLp n ρ) := by
  simp only [nearExpFormula, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orLt,
    realizeTermOR_orZero, realizeTermOR_orFinSumTerm, realizeTermOR_orPow, realizeTermOR_orSub,
    realizeTermOR_orFreeVar, realizeOR_orRelabel]
  have hleft : ∀ (w : Fin d → ℝ) (i : Fin d),
      Fin.addCases (m := d) (n := (d + 1) + 1 + m) (motive := fun _ ↦ ℝ) w
        (evalExpArg (Fin.cons ε x.ofLp) n ρ) ⟨i.val, by omega⟩ = w i := fun w i ↦ by
    have hidx : (⟨i.val, by omega⟩ : Fin (d + ((d + 1) + 1 + m))) =
        Fin.castAdd ((d + 1) + 1 + m) i := rfl
    rw [hidx, Fin.addCases_left]
  have hε : ∀ (w : Fin d → ℝ),
      Fin.addCases (m := d) (n := (d + 1) + 1 + m) (motive := fun _ ↦ ℝ) w
        (evalExpArg (Fin.cons ε x.ofLp) n ρ) ⟨d, by omega⟩ = ε := fun w ↦ by
    have hidx : (⟨d, by omega⟩ : Fin (d + ((d + 1) + 1 + m))) =
        Fin.natAdd d (⟨0, by omega⟩ : Fin ((d + 1) + 1 + m)) := by
      apply Fin.ext; dsimp
    rw [hidx, Fin.addCases_right]
    simp [evalExpArg]
  have hx : ∀ (w : Fin d → ℝ) (i : Fin d),
      Fin.addCases (m := d) (n := (d + 1) + 1 + m) (motive := fun _ ↦ ℝ) w
        (evalExpArg (Fin.cons ε x.ofLp) n ρ) ⟨d + 1 + i.val, by omega⟩ = x.ofLp i := fun w i ↦ by
    have hidx : (⟨d + 1 + i.val, by omega⟩ : Fin (d + ((d + 1) + 1 + m))) =
        Fin.natAdd d (⟨1 + i.val, by omega⟩ : Fin ((d + 1) + 1 + m)) := by
      apply Fin.ext; dsimp; omega
    rw [hidx, Fin.addCases_right]
    have hlt : 1 + i.val < d + 1 := by omega
    simp only [evalExpArg, hlt, ↓reduceDIte]
    have hsucc : (⟨1 + i.val, hlt⟩ : Fin (d + 1)) = i.succ := by apply Fin.ext; dsimp; omega
    rw [hsucc, Fin.cons_succ]
  have hemb : ∀ (w : Fin d → ℝ),
      (Fin.addCases (m := d) (n := (d + 1) + 1 + m) (motive := fun _ ↦ ℝ) w
        (evalExpArg (Fin.cons ε x.ofLp) n ρ) ∘ fun idx : Fin (d + 1 + m) ↦
          if h1 : idx.val < d then (⟨idx.val, by omega⟩ : Fin (d + ((d + 1) + 1 + m)))
          else ⟨d + 1 + idx.val, by omega⟩) = evalExpArg w n ρ := fun w ↦ by
    ext idx
    simp only [Function.comp_apply]
    split_ifs with h1
    · have := hleft w ⟨idx.val, h1⟩
      simpa [evalExpArg, h1] using this
    · have hidx : (⟨d + 1 + idx.val, by omega⟩ : Fin (d + ((d + 1) + 1 + m))) =
          Fin.natAdd d (⟨1 + idx.val, by omega⟩ : Fin ((d + 1) + 1 + m)) := by
        apply Fin.ext; dsimp; omega
      rw [hidx, Fin.addCases_right]
      have hge : ¬(1 + idx.val < d + 1) := by omega
      by_cases h2 : idx.val = d
      · have h1' : ¬(d < d) := by omega
        have hge' : ¬(d + 1 < d + 1) := by omega
        have h2'' : 1 + d = d + 1 := by omega
        simp only [evalExpArg, h2, h1', h2'', hge', ↓reduceDIte]
      · have h2' : 1 + idx.val ≠ d + 1 := by omega
        have hsub : 1 + idx.val - (d + 1 + 1) = idx.val - (d + 1) := by omega
        simp only [evalExpArg, h1, h2, hge, h2', ↓reduceDIte, hsub]
  simp only [hleft, hε, hx, hemb]
  constructor
  · rintro ⟨w, hε0, hsq, hφw⟩
    refine ⟨hε0, WithLp.toLp 2 w, ?_, hφw⟩
    have heucl : dist x (WithLp.toLp 2 w) ^ 2 = ∑ i : Fin d, (w i - x.ofLp i) ^ 2 := by
      rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs]
    have hnn : 0 ≤ dist x (WithLp.toLp 2 w) := dist_nonneg
    nlinarith
  · rintro ⟨hε0, y, hdist, hφy⟩
    refine ⟨y.ofLp, hε0, ?_, hφy⟩
    have heucl : ∑ i : Fin d, (y.ofLp i - x.ofLp i) ^ 2 = dist x y ^ 2 := by
      rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs]
    have hnn : 0 ≤ dist x y := dist_nonneg
    nlinarith

/-- **Lemma 11 (`thm:omin-effective-2`)**: Computable `langOR` formula representing the Kuratowski
limit shape `L` of `Z_n = { x | φ(x, n, ρ_1^n, …, ρ_m^n) }`. -/
def computeLimitShape {d m : ℕ} (φ : langOR.Formula (Fin (d + 1 + m)))
    (φρ : Fin m → langOR.Formula (Fin 1)) : langOR.Formula (Fin d) :=
  orForall0 (orImp (orLt orZero (orFreeVar 0)) (computeEventualTrue (nearExpFormula φ) φρ))

/-- **Lemma 11 (`thm:omin-effective-2`)**: Any sequence `(Z_n)` defined by
`x ∈ Z_n ↔ φ(x, n, ρ_1^n, …, ρ_m^n)` converges in the Kuratowski sense, and
`computeLimitShape φ φρ` represents its limit shape `kuratowskiLimsup Z` (which is therefore
semialgebraic and effectively computable). -/
theorem computeLimitShape_spec {d m : ℕ} {φ : langOR.Formula (Fin (d + 1 + m))}
    {φρ : Fin m → langOR.Formula (Fin 1)} {ρ : Fin m → ℝ}
    (hρ : ∀ j, RepresentsRealAlg (φρ j) (ρ j)) (hρ_pos : ∀ j, 0 < ρ j)
    {Z : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hZ : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Z n ↔ RealizeOR φ (evalExpArg x.ofLp n ρ)) :
    IsLimitShape Z (kuratowskiLimsup Z) ∧
      RepresentsSet (computeLimitShape φ φρ) (kuratowskiLimsup Z) := by
  have hconv : KuratowskiConverges Z := by
    apply Set.Subset.antisymm
    · intro x hxLim
      rw [Set.mem_ofPred_eq, tendsto_infEDist_zero_iff]
      intro ε hε
      rcases omin_effective_dichotomy (nearExpFormula φ) hρ hρ_pos (Fin.cons ε x.ofLp) with
        ⟨N, hN⟩ | ⟨N, hN⟩
      · refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨_, y, hdist, hφy⟩ := (realizeOR_nearExpFormula φ ρ ε x n).mp (hN n hn)
        exact ⟨y, (hZ n y).mpr hφy, hdist⟩
      · exfalso
        obtain ⟨n, hn, y, hyZ, hdist⟩ := (mem_kuratowskiLimsup_iff Z x).mp hxLim ε hε N
        exact hN n hn ((realizeOR_nearExpFormula φ ρ ε x n).mpr ⟨hε, y, hdist, (hZ n y).mp hyZ⟩)
    · intro x hx
      exact tendsto_infEDist_zero_mem_kuratowskiLimsup hx
  refine ⟨⟨hconv, rfl⟩, fun x ↦ ?_⟩
  simp only [computeLimitShape, realizeOR_orForall0, realizeOR_orImp, realizeOR_orLt,
    realizeTermOR_orZero, realizeTermOR_orFreeVar, Fin.cons_zero,
    computeEventualTrue_spec (nearExpFormula φ) hρ hρ_pos]
  rw [hconv, Set.mem_ofPred_eq, tendsto_infEDist_zero_iff]
  refine forall_congr' fun ε ↦ imp_congr_right fun hε ↦ exists_congr fun N ↦
    forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
  rw [realizeOR_nearExpFormula]
  simp only [hε, true_and]
  exact exists_congr fun y ↦ by rw [← hZ n y, and_comm]

end

end Papers.arxiv_2410_13053
