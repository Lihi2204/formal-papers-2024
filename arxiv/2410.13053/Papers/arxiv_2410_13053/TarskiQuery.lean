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

public import Papers.arxiv_2410_13053.ComputablePoly
public import TauCeti.Data.List.PermanencesMinusVariations
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Moments

import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs
import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots
import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex
import TauCeti.RingTheory.Polynomial.Subresultant.Signed

/-!
# Computable Tarski Queries and Root Sign Determination

This module builds computable first-order `langOR` combinators (`orRelabel`, `orExists0`,
`orForall0`, rational comparison formulas), finite enumerators over sign/exponent vectors,
computable quantifier-free Tarski query formulas (`tarskiQueryEqFormulaDeg`) via monic
normalization and signed principal subresultant coefficients, and computable existential
root-sign formulas (`existsRootWithSignsDeg`) via `TauCeti.SignDetermination.fullInverse`.

## Main definitions

* `Papers.arxiv_2410_13053.orExists0`, `orForall0`, `orRelabel`: computable `langOR` formula
  combinators.
* `Papers.arxiv_2410_13053.tarskiQueryEqFormulaDeg`: computable quantifier-free formula
  expressing `tarskiQuery p_y q_y = z` for known exact degree `d`.
* `Papers.arxiv_2410_13053.existsRootWithSignsDeg`: computable quantifier-free formula
  expressing `∃ x, p_y(x) = 0 ∧ ∀ j, sign(Qs[j]_y(x)) = σ j` via `fullInverse`.

## Main results

* `Papers.arxiv_2410_13053.realizeOR_existsRootWithSignsDeg`: soundness and completeness of
  `existsRootWithSignsDeg`.
-/

namespace Papers.arxiv_2410_13053

open FirstOrder FirstOrder.Language Polynomial

public section

/-! ### Computable formula combinators, relabeling, and rational comparisons -/

/-- Relabel free variables of a `langOR.Formula` computably. -/
def orRelabel {α β : Type*} (f : α → β) (φ : langOR.Formula α) : langOR.Formula β :=
  Formula.relabel f φ

/-- `orRelabel` preserves `RealizeOR`. -/
@[simp]
theorem realizeOR_orRelabel {α β : Type*} (f : α → β) (φ : langOR.Formula α) (v : β → ℝ) :
    RealizeOR (orRelabel f φ) v ↔ RealizeOR φ (v ∘ f) :=
  realizeOR_relabel f φ v

/-- `orRelabel` preserves quantifier-freeness. -/
theorem isQF_orRelabel {α β : Type*} (f : α → β) {φ : langOR.Formula α} (hφ : φ.IsQF) :
    (orRelabel f φ).IsQF :=
  hφ.relabel _

/-- Relabel map lifting coordinate `0` to bound variable `0` and shifting `j + 1 ↦ j`. -/
def lift0Map (n : ℕ) : Fin (n + 1) → Fin n ⊕ Fin 1 :=
  Fin.cases (Sum.inr (0 : Fin 1)) Sum.inl

/-- Bind coordinate `0` of a `langOR.Formula (Fin (n + 1))` by an existential quantifier. -/
def orExists0 {n : ℕ} (φ : langOR.Formula (Fin (n + 1))) : langOR.Formula (Fin n) :=
  orEx (BoundedFormula.relabel (lift0Map n) φ)

/-- Bind coordinate `0` of a `langOR.Formula (Fin (n + 1))` by a universal quantifier. -/
def orForall0 {n : ℕ} (φ : langOR.Formula (Fin (n + 1))) : langOR.Formula (Fin n) :=
  orAll (BoundedFormula.relabel (lift0Map n) φ)

private theorem realizeBoundedOR_relabel_cons {n : ℕ}
    (φ : langOR.Formula (Fin (n + 1))) (v : Fin n → ℝ) (a : ℝ) :
    RealizeBoundedOR (BoundedFormula.relabel (lift0Map n) φ) v
        (Fin.snoc (default : Fin 0 → ℝ) a) ↔
      RealizeOR φ (Fin.cons a v) := by
  rw [realizeBoundedOR_relabel (g := lift0Map n), realizeOR_iff_realizeBoundedOR]
  have hv : Sum.elim v (fun i : Fin 1 ↦ Fin.snoc (α := fun _ ↦ ℝ) (default : Fin 0 → ℝ) a
      (Fin.castAdd 0 i)) ∘ lift0Map n = Fin.cons a v := by
    ext i
    cases i using Fin.cases with
    | zero => simp [lift0Map, Fin.snoc]
    | succ j => simp [lift0Map]
  have hxs : (fun i : Fin 0 ↦ Fin.snoc (α := fun _ ↦ ℝ) (default : Fin 0 → ℝ) a
      (Fin.natAdd 1 i)) = default := by
    ext i
    exact Fin.elim0 i
  rw [hv, hxs]

/-- Realization of `orExists0`. -/
@[simp]
theorem realizeOR_orExists0 {n : ℕ} (φ : langOR.Formula (Fin (n + 1))) (v : Fin n → ℝ) :
    RealizeOR (orExists0 φ) v ↔ ∃ a : ℝ, RealizeOR φ (Fin.cons a v) := by
  rw [realizeOR_iff_realizeBoundedOR, orExists0, realizeBoundedOR_orEx]
  exact exists_congr fun a ↦ realizeBoundedOR_relabel_cons φ v a

/-- Realization of `orForall0`. -/
@[simp]
theorem realizeOR_orForall0 {n : ℕ} (φ : langOR.Formula (Fin (n + 1))) (v : Fin n → ℝ) :
    RealizeOR (orForall0 φ) v ↔ ∀ a : ℝ, RealizeOR φ (Fin.cons a v) := by
  rw [realizeOR_iff_realizeBoundedOR, orForall0, realizeBoundedOR_orAll]
  exact forall_congr' fun a ↦ realizeBoundedOR_relabel_cons φ v a

/-- Convert a `langOR.Formula (Fin 0)` into a `langOR.Sentence`. -/
def formula0ToSentence (φ : langOR.Formula (Fin 0)) : langOR.Sentence :=
  orRelabel Fin.elim0 φ

/-- Convert a `langOR.Sentence` into a `langOR.Formula (Fin 0)`. -/
def sentenceToFormula0 (σ : langOR.Sentence) : langOR.Formula (Fin 0) :=
  orRelabel Empty.elim σ

@[simp]
theorem realizeORSentence_formula0ToSentence (φ : langOR.Formula (Fin 0)) :
    RealizeORSentence (formula0ToSentence φ) ↔ RealizeOR φ Fin.elim0 := by
  rw [realizeORSentence_iff_realizeOR, formula0ToSentence, realizeOR_orRelabel]
  exact iff_of_eq (congrArg (RealizeOR φ) (Subsingleton.elim _ _))

@[simp]
theorem realizeOR_sentenceToFormula0 (σ : langOR.Sentence) (v : Fin 0 → ℝ) :
    RealizeOR (sentenceToFormula0 σ) v ↔ RealizeORSentence σ := by
  rw [sentenceToFormula0, realizeOR_orRelabel, realizeORSentence_iff_realizeOR]
  exact iff_of_eq (congrArg (RealizeOR σ) (Subsingleton.elim _ _))

/-- Computable equality of a term with a rational constant `q : ℚ` (`q.den * t = q.num`). -/
def orEqRat {α : Type*} {n : ℕ} (t : langOR.Term (α ⊕ Fin n)) (q : ℚ) :
    langOR.BoundedFormula α n :=
  orEq (orMul (orNatCast q.den) t) (orIntCast q.num)

/-- Computable strict inequality `t < q` (`q.den * t < q.num`). -/
def orLtRat {α : Type*} {n : ℕ} (t : langOR.Term (α ⊕ Fin n)) (q : ℚ) :
    langOR.BoundedFormula α n :=
  orLt (orMul (orNatCast q.den) t) (orIntCast q.num)

/-- Computable non-strict inequality `t ≤ q` (`q.den * t ≤ q.num`). -/
def orLeRat {α : Type*} {n : ℕ} (t : langOR.Term (α ⊕ Fin n)) (q : ℚ) :
    langOR.BoundedFormula α n :=
  orLe (orMul (orNatCast q.den) t) (orIntCast q.num)

/-- Computable strict inequality `q < t` (`q.num < q.den * t`). -/
def orRatLt {α : Type*} {n : ℕ} (q : ℚ) (t : langOR.Term (α ⊕ Fin n)) :
    langOR.BoundedFormula α n :=
  orLt (orIntCast q.num) (orMul (orNatCast q.den) t)

/-- Computable non-strict inequality `q ≤ t` (`q.num ≤ q.den * t`). -/
def orRatLe {α : Type*} {n : ℕ} (q : ℚ) (t : langOR.Term (α ⊕ Fin n)) :
    langOR.BoundedFormula α n :=
  orLe (orIntCast q.num) (orMul (orNatCast q.den) t)

@[simp]
theorem realizeBoundedOR_orEqRat {α : Type*} {n : ℕ} (t : langOR.Term (α ⊕ Fin n)) (q : ℚ)
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orEqRat t q) v xs ↔ RealizeTermOR t (Sum.elim v xs) = (q : ℝ) := by
  simp only [orEqRat, realizeBoundedOR_orEq, realizeTermOR_orMul, realizeTermOR_orNatCast,
    realizeTermOR_orIntCast]
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [Rat.cast_def]
  constructor
  · intro h
    field_simp [hden]
    linarith
  · intro h
    rw [h]
    field_simp [hden]

@[simp]
theorem realizeBoundedOR_orLtRat {α : Type*} {n : ℕ} (t : langOR.Term (α ⊕ Fin n)) (q : ℚ)
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orLtRat t q) v xs ↔ RealizeTermOR t (Sum.elim v xs) < (q : ℝ) := by
  simp only [orLtRat, realizeBoundedOR_orLt, realizeTermOR_orMul, realizeTermOR_orNatCast,
    realizeTermOR_orIntCast]
  have hden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  rw [Rat.cast_def, lt_div_iff₀ hden, mul_comm]

@[simp]
theorem realizeBoundedOR_orLeRat {α : Type*} {n : ℕ} (t : langOR.Term (α ⊕ Fin n)) (q : ℚ)
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orLeRat t q) v xs ↔ RealizeTermOR t (Sum.elim v xs) ≤ (q : ℝ) := by
  simp only [orLeRat, realizeBoundedOR_orLe, realizeTermOR_orMul, realizeTermOR_orNatCast,
    realizeTermOR_orIntCast]
  have hden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  rw [Rat.cast_def, le_div_iff₀ hden, mul_comm]

@[simp]
theorem realizeBoundedOR_orRatLt {α : Type*} {n : ℕ} (q : ℚ) (t : langOR.Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orRatLt q t) v xs ↔ (q : ℝ) < RealizeTermOR t (Sum.elim v xs) := by
  simp only [orRatLt, realizeBoundedOR_orLt, realizeTermOR_orMul, realizeTermOR_orNatCast,
    realizeTermOR_orIntCast]
  have hden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  rw [Rat.cast_def, div_lt_iff₀ hden, mul_comm]

@[simp]
theorem realizeBoundedOR_orRatLe {α : Type*} {n : ℕ} (q : ℚ) (t : langOR.Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    RealizeBoundedOR (orRatLe q t) v xs ↔ (q : ℝ) ≤ RealizeTermOR t (Sum.elim v xs) := by
  simp only [orRatLe, realizeBoundedOR_orLe, realizeTermOR_orMul, realizeTermOR_orNatCast,
    realizeTermOR_orIntCast]
  have hden : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
  rw [Rat.cast_def, div_le_iff₀ hden, mul_comm]

@[simp]
theorem realizeOR_orLeRat {α : Type*} (t : langOR.Term (α ⊕ Fin 0)) (q : ℚ) (v : α → ℝ) :
    RealizeOR (orLeRat t q) v ↔ RealizeTermOR t (Sum.elim v default) ≤ (q : ℝ) := by
  rw [realizeOR_iff_realizeBoundedOR]
  exact realizeBoundedOR_orLeRat t q v default

@[simp]
theorem realizeOR_orLtRat {α : Type*} (t : langOR.Term (α ⊕ Fin 0)) (q : ℚ) (v : α → ℝ) :
    RealizeOR (orLtRat t q) v ↔ RealizeTermOR t (Sum.elim v default) < (q : ℝ) := by
  rw [realizeOR_iff_realizeBoundedOR]
  exact realizeBoundedOR_orLtRat t q v default

@[simp]
theorem realizeOR_orRatLt {α : Type*} (q : ℚ) (t : langOR.Term (α ⊕ Fin 0)) (v : α → ℝ) :
    RealizeOR (orRatLt q t) v ↔ (q : ℝ) < RealizeTermOR t (Sum.elim v default) := by
  rw [realizeOR_iff_realizeBoundedOR]
  exact realizeBoundedOR_orRatLt q t v default

@[simp]
theorem realizeOR_orRatLe {α : Type*} (q : ℚ) (t : langOR.Term (α ⊕ Fin 0)) (v : α → ℝ) :
    RealizeOR (orRatLe q t) v ↔ (q : ℝ) ≤ RealizeTermOR t (Sum.elim v default) := by
  rw [realizeOR_iff_realizeBoundedOR]
  exact realizeBoundedOR_orRatLe q t v default

@[simp]
theorem realizeOR_orEqRat {α : Type*} (t : langOR.Term (α ⊕ Fin 0)) (q : ℚ) (v : α → ℝ) :
    RealizeOR (orEqRat t q) v ↔ RealizeTermOR t (Sum.elim v default) = (q : ℝ) := by
  rw [realizeOR_iff_realizeBoundedOR]
  exact realizeBoundedOR_orEqRat t q v default

/-! ### Decidable equality on `IPoly`, sign formulas, and finite enumerators -/

/-- Computable decidable equality on `IPoly n`. -/
def decEqIPoly : {n : ℕ} → DecidableEq (IPoly n)
  | 0 => inferInstanceAs (DecidableEq ℤ)
  | n + 1 =>
    let _ : DecidableEq (IPoly n) := decEqIPoly (n := n)
    inferInstanceAs (DecidableEq (List (IPoly n)))

/-- Sign formula for an `IPoly n`. -/
def ipSignFormula {n : ℕ} (p : IPoly n) (s : SignType) : langOR.Formula (Fin n) :=
  orSign (ipToFormulaTerm p) s

theorem isQF_ipSignFormula {n : ℕ} (p : IPoly n) (s : SignType) :
    (ipSignFormula p s).IsQF :=
  isQF_orSign _ s

@[simp]
theorem realizeOR_ipSignFormula {n : ℕ} (p : IPoly n) (s : SignType) (v : Fin n → ℝ) :
    RealizeOR (ipSignFormula p s) v ↔ SignType.sign (ipEvalR p v) = s := by
  simp [ipSignFormula]

/-- Enumerate all sign lists of length `k`. -/
def allSignLists : ℕ → List (List SignType)
  | 0 => [ [] ]
  | k + 1 => (allSignLists k).flatMap fun l ↦
      [SignType.neg :: l, SignType.zero :: l, SignType.pos :: l]

private theorem mem_allSignLists {k : ℕ} (l : List SignType) (hl : l.length = k) :
    l ∈ allSignLists k := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp [allSignLists]
    | cons _ _ => simp at hl
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons s rest =>
      simp only [allSignLists, List.mem_flatMap]
      refine ⟨rest, ih rest (by simpa using hl), ?_⟩
      cases s <;> simp

/-- Enumerate all functions `Fin m → SignType`. -/
def allSignFuns : (m : ℕ) → List (Fin m → SignType)
  | 0 => [Fin.elim0]
  | m + 1 =>
    (allSignFuns m).flatMap fun f ↦
      [Fin.cons SignType.neg f, Fin.cons SignType.zero f, Fin.cons SignType.pos f]

/-- Every function `Fin m → SignType` belongs to `allSignFuns m`. -/
theorem mem_allSignFuns {m : ℕ} (σ : Fin m → SignType) : σ ∈ allSignFuns m := by
  induction m with
  | zero =>
    simp only [allSignFuns, List.mem_singleton]
    ext i
    exact Fin.elim0 i
  | succ m ih =>
    simp only [allSignFuns, List.mem_flatMap]
    refine ⟨σ ∘ Fin.succ, ih (σ ∘ Fin.succ), ?_⟩
    have hcons : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
      ext i
      cases i using Fin.cases <;> simp
    rw [← hcons]
    cases σ 0 <;> simp

/-- Enumerate all functions `Fin m → Fin 3` without duplicates. -/
def allExpFuns : (m : ℕ) → List (Fin m → Fin 3)
  | 0 => [Fin.elim0]
  | m + 1 =>
    (allExpFuns m).flatMap fun f ↦
      [Fin.cons 0 f, Fin.cons 1 f, Fin.cons 2 f]

private theorem mem_allExpFuns {m : ℕ} (e : Fin m → Fin 3) : e ∈ allExpFuns m := by
  induction m with
  | zero =>
    simp only [allExpFuns, List.mem_singleton]
    ext i
    exact Fin.elim0 i
  | succ m ih =>
    simp only [allExpFuns, List.mem_flatMap]
    refine ⟨e ∘ Fin.succ, ih (e ∘ Fin.succ), ?_⟩
    have hcons : Fin.cons (e 0) (e ∘ Fin.succ) = e := by
      ext i
      cases i using Fin.cases <;> simp
    rw [← hcons]
    match e 0 with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp

private theorem nodup_allExpFuns (m : ℕ) : (allExpFuns m).Nodup := by
  induction m with
  | zero => simp [allExpFuns]
  | succ m ih =>
    rw [allExpFuns, List.nodup_flatMap]
    refine ⟨fun f _ ↦ ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true]
      refine ⟨?_, ?_, by simp⟩
      · rintro (h | h) <;>
          · have h0 := congrArg (fun g : Fin (m + 1) → Fin 3 ↦ g 0) h
            simp at h0
      · intro h
        have h0 := congrArg (fun g : Fin (m + 1) → Fin 3 ↦ g 0) h
        simp at h0
    · rw [List.pairwise_iff_forall_sublist]
      intro a b hab
      have hne : a ≠ b := List.pairwise_iff_forall_sublist.mp ih hab
      intro g hg₁ hg₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
      have htail₁ : g ∘ Fin.succ = a := by
        rcases hg₁ with rfl | rfl | rfl <;> ext i <;> simp
      have htail₂ : g ∘ Fin.succ = b := by
        rcases hg₂ with rfl | rfl | rfl <;> ext i <;> simp
      exact hne (htail₁.symm.trans htail₂)

private theorem sum_map_allExpFuns {m : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin m → Fin 3) → α) :
    ((allExpFuns m).map f).sum = ∑ e : Fin m → Fin 3, f e := by
  have h1 : (allExpFuns m).toFinset = Finset.univ := by
    ext e
    simp [mem_allExpFuns]
  rw [← h1, List.sum_toFinset _ (nodup_allExpFuns m)]

/-- Computable list of all integers `z` in `[lo, hi]`. -/
def intRange (lo hi : ℤ) : List ℤ :=
  if lo ≤ hi then
    (List.range ((hi - lo).toNat + 1)).map fun k : ℕ ↦ lo + Int.ofNat k
  else
    []

private theorem mem_intRange {lo hi z : ℤ} (hlo : lo ≤ z) (hhi : z ≤ hi) :
    z ∈ intRange lo hi := by
  have hle : lo ≤ hi := hlo.trans hhi
  simp only [intRange, hle, ↓reduceIte, List.mem_map]
  refine ⟨(z - lo).toNat, ?_, ?_⟩
  · rw [List.mem_range]
    have h1 : (z - lo).toNat ≤ (hi - lo).toNat := Int.toNat_le_toNat (by omega)
    omega
  · have h2 : Int.ofNat (z - lo).toNat = z - lo := Int.toNat_of_nonneg (by omega)
    omega

/-- Enumerate all functions assigning values in `vals` on domain list `l`. -/
def allFunsOn {α : Type*} [DecidableEq α] : List α → List ℤ → List (α → ℤ)
  | [], _ => [fun _ ↦ 0]
  | a :: as, vals =>
    vals.flatMap fun v ↦ (allFunsOn as vals).map fun f x ↦ if x = a then v else f x

private theorem exists_mem_allFunsOn {α : Type*} [DecidableEq α] (l : List α) (vals : List ℤ)
    (g : α → ℤ) (hg : ∀ a ∈ l, g a ∈ vals) :
    ∃ f ∈ allFunsOn l vals, ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => exact ⟨fun _ ↦ 0, by simp [allFunsOn], by simp⟩
  | cons a as ih =>
    obtain ⟨f, hf, hfeq⟩ := ih fun b hb ↦ hg b (by simp [hb])
    refine ⟨fun x ↦ if x = a then g a else f x, ?_, ?_⟩
    · simp only [allFunsOn, List.mem_flatMap, List.mem_map]
      exact ⟨g a, hg a (by simp), f, hf, rfl⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · simp
      · by_cases hxa : x = a
        · subst hxa; simp
        · simp [hxa, hfeq x hxs]

/-- Quantifier-free formula asserting `(ps.map (ipEvalR · y)).permanencesMinusVariations = z`. -/
def pmvEqFormula {n : ℕ} (ps : List (IPoly n)) (z : ℤ) : langOR.Formula (Fin n) :=
  let valid := (allSignLists ps.length).filter fun ss ↦ decide (ss.permanencesMinusVariations = z)
  orOrList (valid.map fun ss ↦
    orAndList ((ps.zip ss).map fun (p, s) ↦ ipSignFormula p s))

private theorem isQF_pmvEqFormula {n : ℕ} (ps : List (IPoly n)) (z : ℤ) :
    (pmvEqFormula ps z).IsQF := by
  refine isQF_orOrList fun φ hφ ↦ ?_
  simp only [List.mem_map] at hφ
  obtain ⟨ss, _, rfl⟩ := hφ
  refine isQF_orAndList fun ψ hψ ↦ ?_
  simp only [List.mem_map] at hψ
  obtain ⟨⟨p, s⟩, _, rfl⟩ := hψ
  exact isQF_ipSignFormula p s

private theorem realizeOR_zip_sign {n : ℕ} (ps : List (IPoly n)) (ss : List SignType)
    (hlen : ss.length = ps.length) (y : Fin n → ℝ) :
    (∀ pair ∈ ps.zip ss, RealizeOR (ipSignFormula pair.1 pair.2) y) ↔
      (ps.map fun p ↦ SignType.sign (ipEvalR p y)) = ss := by
  induction ps generalizing ss with
  | nil =>
    cases ss with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases ss with
    | nil => simp at hlen
    | cons s ss =>
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, List.map_cons,
        List.cons.injEq]
      rw [realizeOR_ipSignFormula, ih ss (by simpa using hlen)]

private theorem realizeOR_pmvEqFormula {n : ℕ} (ps : List (IPoly n)) (z : ℤ) (y : Fin n → ℝ) :
    RealizeOR (pmvEqFormula ps z) y ↔
      (ps.map fun p ↦ ipEvalR p y).permanencesMinusVariations = z := by
  simp only [pmvEqFormula, realizeOR_orOrList, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨ss, ⟨hss_mem, hpmv⟩, rfl⟩, hconj⟩
    have hlen : ss.length = ps.length := by
      have hlen_all : ∀ k (l : List SignType), l ∈ allSignLists k → l.length = k := by
        intro k
        induction k with
        | zero => intro l hl; simp [allSignLists] at hl; simp [hl]
        | succ k ih =>
          intro l hl
          simp only [allSignLists, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
            or_false] at hl
          obtain ⟨rest, hrest, rfl | rfl | rfl⟩ := hl <;> simp [ih rest hrest]
      exact hlen_all ps.length ss hss_mem
    simp only [realizeOR_orAndList, List.mem_map] at hconj
    have hall : ∀ pair ∈ ps.zip ss, RealizeOR (ipSignFormula pair.1 pair.2) y := by
      intro pair hpair
      exact hconj _ ⟨pair, hpair, rfl⟩
    have heq : (ps.map fun p ↦ SignType.sign (ipEvalR p y)) = ss :=
      (realizeOR_zip_sign ps ss hlen y).mp hall
    rw [← List.permanencesMinusVariations_map_sign, List.map_map]
    change (ps.map fun p ↦ SignType.sign (ipEvalR p y)).permanencesMinusVariations = z
    rw [heq, hpmv]
  · intro hpmv
    set ss := ps.map fun p ↦ SignType.sign (ipEvalR p y)
    refine ⟨orAndList ((ps.zip ss).map fun (p, s) ↦ ipSignFormula p s),
      ⟨ss, ⟨mem_allSignLists ss (by simp [ss]), ?_⟩, rfl⟩, ?_⟩
    · have h1 : ss = (ps.map fun p ↦ ipEvalR p y).map SignType.sign := by
        rw [List.map_map]
        rfl
      rw [h1, List.permanencesMinusVariations_map_sign, hpmv]
    · simp only [realizeOR_orAndList, List.mem_map]
      rintro _ ⟨pair, hpair, rfl⟩
      exact (realizeOR_zip_sign ps ss (by simp [ss]) y).mpr rfl pair hpair

/-! ### Computable Tarski query formulas via monic normalization and signed PSCs -/

/-- Exact-degree stratum formula for `r : IPoly (n + 1)` known to have all coefficients `≥ d` zero,
asserting that `natDegree (r_y) = e` (`e < d`). -/
def remNatDegFormula {n : ℕ} (r : IPoly (n + 1)) (d e : ℕ) : langOR.Formula (Fin n) :=
  let hiZero := ((List.range d).filter fun k ↦ e < k).map fun k ↦
    ipSignFormula (upCoeff r k) SignType.zero
  if e = 0 then
    orAndList hiZero
  else
    orAnd (orNot (ipSignFormula (upCoeff r e) SignType.zero)) (orAndList hiZero)

private theorem isQF_remNatDegFormula {n : ℕ} (r : IPoly (n + 1)) (d e : ℕ) :
    (remNatDegFormula r d e).IsQF := by
  unfold remNatDegFormula
  split_ifs
  · refine isQF_orAndList fun φ hφ ↦ ?_
    simp only [List.mem_map] at hφ
    obtain ⟨k, _, rfl⟩ := hφ
    exact isQF_ipSignFormula _ _
  · refine isQF_orAnd (isQF_orNot (isQF_ipSignFormula _ _)) (isQF_orAndList fun φ hφ ↦ ?_)
    simp only [List.mem_map] at hφ
    obtain ⟨k, _, rfl⟩ := hφ
    exact isQF_ipSignFormula _ _

private theorem realizeOR_remNatDegFormula {n : ℕ} (r : IPoly (n + 1)) {d e : ℕ} (hed : e < d)
    (y : Fin n → ℝ)
    (hhi : ∀ k, d ≤ k → ipEvalR (upCoeff r k) y = 0) :
    RealizeOR (remNatDegFormula r d e) y ↔
      ((upToPoly r).map (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom).natDegree
        = e := by
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  have hcoeff : ∀ k, ((upToPoly r).map φ).coeff k = ipEvalR (upCoeff r k) y := fun k ↦ by
    rw [Polynomial.coeff_map, coeff_upToPoly]
    change MvPolynomial.aeval y (ipToMvPoly (upCoeff r k)) = _
    exact (ipEvalR_eq_aeval _ _).symm
  have hsign0 : ∀ t : ℝ, SignType.sign t = SignType.zero ↔ t = 0 := fun t ↦ by
    change SignType.sign t = 0 ↔ t = 0
    exact sign_eq_zero_iff
  have hall_hi : (∀ k, e < k → ipEvalR (upCoeff r k) y = 0) ↔
      (∀ k ∈ (List.range d).filter (fun k ↦ e < k),
        SignType.sign (ipEvalR (upCoeff r k) y) = SignType.zero) := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, hsign0]
    constructor
    · intro h k hk; exact h k hk.2
    · intro h k hk
      by_cases hkd : k < d
      · exact h k ⟨hkd, hk⟩
      · exact hhi k (by omega)
  unfold remNatDegFormula
  split_ifs with he0
  · subst he0
    simp only [realizeOR_orAndList, List.mem_map]
    constructor
    · intro h
      have h0 : ∀ k, 0 < k → ((upToPoly r).map φ).coeff k = 0 := by
        intro k hk
        rw [hcoeff]
        exact hall_hi.mpr (fun j hj ↦ by
          have := h _ ⟨j, hj, rfl⟩
          simpa using this) k hk
      exact Nat.eq_zero_of_le_zero (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h0)
    · intro hdeg
      rintro _ ⟨k, hk, rfl⟩
      have hk' : 0 < k := by
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
        exact hk.2
      have h0 : ((upToPoly r).map φ).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hcoeff] at h0
      simp [h0]
  · simp only [realizeOR_orAnd, realizeOR_orNot, realizeOR_orAndList, List.mem_map]
    constructor
    · rintro ⟨hne, hzero⟩
      have hne' : ((upToPoly r).map φ).coeff e ≠ 0 := by
        rw [hcoeff]
        simpa [hsign0] using hne
      have hzero' : ∀ k, e < k → ((upToPoly r).map φ).coeff k = 0 := by
        intro k hk
        rw [hcoeff]
        exact hall_hi.mpr (fun j hj ↦ by
          have := hzero _ ⟨j, hj, rfl⟩
          simpa using this) k hk
      exact le_antisymm
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hzero')
        (Polynomial.le_natDegree_of_ne_zero hne')
    · intro hdeg
      refine ⟨?_, ?_⟩
      · have hne : ((upToPoly r).map φ).coeff e ≠ 0 := by
          rw [← hdeg, ← Polynomial.leadingCoeff]
          intro h0
          have hr0 : (upToPoly r).map φ = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
          rw [hr0, Polynomial.natDegree_zero] at hdeg
          exact he0 hdeg.symm
        rw [hcoeff] at hne
        simpa [hsign0] using hne
      · rintro _ ⟨k, hk, rfl⟩
        have hk' : e < k := by
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
          exact hk.2
        have h0 : ((upToPoly r).map φ).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hcoeff] at h0
        simp [h0]

/-- Computable QF formula expressing `tarskiQuery p_y q_y = z` under the hypothesis that
`deg(p_y) = d` (with `d ≥ 1`, `ipEvalR (upCoeff p d) y ≠ 0`, and `∀ k > d, upCoeff p k = 0`). -/
def tarskiQueryEqFormulaDeg {n : ℕ} (p : IPoly (n + 1)) (d : ℕ) (q : IPoly (n + 1)) (z : ℤ) :
    langOR.Formula (Fin n) :=
  if d = 0 then
    if z = 0 then orTop else orBot
  else
    let pHat := upMonicNorm p d
    let qHat := upScaleEven q (upCoeff p d)
    let r := upModByMonic (ipMul (upDeriv pHat) qHat) pHat d
    orOrList ((List.range d).map fun e ↦
      orAnd (remNatDegFormula r d e)
        (pmvEqFormula ((List.range (d + 1)).reverse.map fun j ↦ upSignedPsc pHat r d e j) z))

/-- `tarskiQueryEqFormulaDeg` is always quantifier-free. -/
theorem isQF_tarskiQueryEqFormulaDeg {n : ℕ} (p : IPoly (n + 1)) (d : ℕ)
    (q : IPoly (n + 1)) (z : ℤ) : (tarskiQueryEqFormulaDeg p d q z).IsQF := by
  unfold tarskiQueryEqFormulaDeg
  split_ifs
  · exact isQF_orTop
  · exact isQF_orBot
  · refine isQF_orOrList fun φ hφ ↦ ?_
    simp only [List.mem_map] at hφ
    obtain ⟨e, _, rfl⟩ := hφ
    exact isQF_orAnd (isQF_remNatDegFormula _ _ _) (isQF_pmvEqFormula _ _)

private theorem tarskiQuery_eq_monicNorm_scaleEven {n : ℕ} (p q : IPoly (n + 1))
    {d : ℕ} (hd : 1 ≤ d) (y : Fin n → ℝ)
    (ha : ipEvalR (upCoeff p d) y ≠ 0)
    (hhi : ∀ k, d < k → ipEvalR (upCoeff p k) y = 0) :
    Polynomial.tarskiQuery
        ((upToPoly p).map (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom)
        ((upToPoly q).map (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom) =
      Polynomial.tarskiQuery
        ((upToPoly (upMonicNorm p d)).map
          (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom)
        ((upToPoly (upScaleEven q (upCoeff p d))).map
          (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom) := by
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  set py := (upToPoly p).map φ
  set qy := (upToPoly q).map φ
  set pHat := (upToPoly (upMonicNorm p d)).map φ
  set qHat := (upToPoly (upScaleEven q (upCoeff p d))).map φ
  set a := ipEvalR (upCoeff p d) y
  have hpy_ne : py ≠ 0 := by
    intro h0
    have hcd : py.coeff d = 0 := by simp [h0]
    rw [Polynomial.coeff_map, coeff_upToPoly] at hcd
    change MvPolynomial.aeval y (ipToMvPoly (upCoeff p d)) = 0 at hcd
    rw [← ipEvalR_eq_aeval] at hcd
    exact ha hcd
  have hpHat_monic : pHat.Monic := (monic_upMonicNorm p d).1.map φ
  have hpHat_ne : pHat ≠ 0 := hpHat_monic.ne_zero
  rw [Polynomial.tarskiQuery_eq_sum, Polynomial.tarskiQuery_eq_sum]
  refine Finset.sum_nbij (fun x ↦ a * x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hpy_ne, Polynomial.IsRoot] at hx
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hpHat_ne, Polynomial.IsRoot]
    rw [eval_map_upMonicNorm p hd y x hhi, hx, mul_zero]
  · intro x₁ _ x₂ _ h
    exact mul_left_cancel₀ ha h
  · intro w hw
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpHat_ne,
      Polynomial.IsRoot] at hw
    refine ⟨w / a, ?_, mul_div_cancel₀ w ha⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpy_ne,
      Polynomial.IsRoot]
    have hev := eval_map_upMonicNorm p hd y (w / a) hhi
    rw [mul_div_cancel₀ w ha] at hev
    have hpow : a ^ (d - 1) ≠ 0 := pow_ne_zero _ ha
    have hzero : a ^ (d - 1) * py.eval (w / a) = 0 := hev.symm.trans hw
    exact (mul_eq_zero.mp hzero).resolve_left hpow
  · intro x _
    congr 1
    rw [eval_map_upScaleEven q (upCoeff p d) y x]
    have hpos : (0 : ℝ) < (a ^ upLen q) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero _ ha)
    rw [sign_mul, sign_pos hpos, one_mul]

private theorem realizeOR_tarskiQueryEqFormulaDeg {n : ℕ} (p : IPoly (n + 1)) {d : ℕ}
    (q : IPoly (n + 1)) (z : ℤ) (y : Fin n → ℝ)
    (hd : 1 ≤ d)
    (ha : ipEvalR (upCoeff p d) y ≠ 0)
    (hhi : ∀ k, d < k → ipEvalR (upCoeff p k) y = 0) :
    RealizeOR (tarskiQueryEqFormulaDeg p d q z) y ↔
      Polynomial.tarskiQuery
        ((upToPoly p).map (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom)
        ((upToPoly q).map
          (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom) = z := by
  have hd0 : d ≠ 0 := by omega
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  set pHat := upMonicNorm p d
  set qHat := upScaleEven q (upCoeff p d)
  set r := upModByMonic (ipMul (upDeriv pHat) qHat) pHat d
  have hpHat_m : (upToPoly pHat).Monic := (monic_upMonicNorm p d).1
  have hpHat_d : (upToPoly pHat).natDegree = d := (monic_upMonicNorm p d).2
  have hpHat_y_m : ((upToPoly pHat).map φ).Monic := hpHat_m.map φ
  have hpHat_y_d : ((upToPoly pHat).map φ).natDegree = d := by
    rw [hpHat_m.natDegree_map φ, hpHat_d]
  have hr_eq : (upToPoly r).map φ =
      (derivative ((upToPoly pHat).map φ) * (upToPoly qHat).map φ) %
        ((upToPoly pHat).map φ) := by
    have hr0 := upToPoly_modByMonic (ipMul (upDeriv pHat) qHat) pHat hpHat_m hpHat_d
    change upToPoly r = upToPoly (ipMul (upDeriv pHat) qHat) %ₘ upToPoly pHat at hr0
    rw [hr0, Polynomial.map_modByMonic φ hpHat_m,
      Polynomial.modByMonic_eq_mod _ hpHat_y_m,
      upToPoly_mul, upToPoly_deriv, Polynomial.map_mul, ← Polynomial.derivative_map]
  have hr_hi : ∀ k, d ≤ k → ipEvalR (upCoeff r k) y = 0 := by
    intro k hk
    have hcoeff : ((upToPoly r).map φ).coeff k = ipEvalR (upCoeff r k) y := by
      rw [Polynomial.coeff_map, coeff_upToPoly]
      change MvPolynomial.aeval y (ipToMvPoly (upCoeff r k)) = _
      exact (ipEvalR_eq_aeval _ _).symm
    rw [← hcoeff, hr_eq]
    by_cases hrem0 :
        (derivative ((upToPoly pHat).map φ) * (upToPoly qHat).map φ) %
          ((upToPoly pHat).map φ) = 0
    · rw [hrem0, Polynomial.coeff_zero]
    · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hdeg_lt := Polynomial.degree_mod_lt
        (derivative ((upToPoly pHat).map φ) * (upToPoly qHat).map φ) hpHat_y_m.ne_zero
      rw [Polynomial.degree_eq_natDegree hrem0, Polynomial.degree_eq_natDegree hpHat_y_m.ne_zero,
        hpHat_y_d] at hdeg_lt
      have hnat : ((derivative ((upToPoly pHat).map φ) * (upToPoly qHat).map φ) %
          ((upToPoly pHat).map φ)).natDegree < d := WithBot.coe_lt_coe.mp hdeg_lt
      omega
  have hr_deg_lt : ((upToPoly r).map φ).natDegree < d := by
    rw [hr_eq]
    by_cases hrem0 :
        (derivative ((upToPoly pHat).map φ) * (upToPoly qHat).map φ) %
          ((upToPoly pHat).map φ) = 0
    · rw [hrem0, Polynomial.natDegree_zero]; omega
    · have hdeg_lt := Polynomial.degree_mod_lt
        (derivative ((upToPoly pHat).map φ) * (upToPoly qHat).map φ) hpHat_y_m.ne_zero
      rw [Polynomial.degree_eq_natDegree hrem0, Polynomial.degree_eq_natDegree hpHat_y_m.ne_zero,
        hpHat_y_d] at hdeg_lt
      exact WithBot.coe_lt_coe.mp hdeg_lt
  have hpsc_eq : ∀ e j,
      ipEvalR (upSignedPsc pHat r d e j) y =
        Polynomial.signedPsc ((upToPoly pHat).map φ) ((upToPoly r).map φ) d e j := by
    intro e j
    rw [ipEvalR_eq_aeval, ipToMvPoly_upSignedPsc]
    exact (Polynomial.signedPsc_map_map φ (upToPoly pHat) (upToPoly r) d e j).symm
  have hlist_eq : ∀ e,
      ((List.range (d + 1)).reverse.map (fun j ↦ upSignedPsc pHat r d e j)).map
        (fun a ↦ ipEvalR a y) =
      (List.range (d + 1)).reverse.map
        (Polynomial.signedPsc ((upToPoly pHat).map φ) ((upToPoly r).map φ) d e) := by
    intro e
    rw [List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    exact hpsc_eq e j
  rw [tarskiQuery_eq_monicNorm_scaleEven p q hd y ha hhi,
    Polynomial.tarskiQuery_eq_permanencesMinusVariations_signedPsc, ← hr_eq, hpHat_y_d]
  unfold tarskiQueryEqFormulaDeg
  simp only [hd0, ↓reduceIte, realizeOR_orOrList, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨e, hed, rfl⟩, hconj⟩
    simp only [realizeOR_orAnd] at hconj
    have he : ((upToPoly r).map φ).natDegree = e :=
      (realizeOR_remNatDegFormula r hed y hr_hi).mp hconj.1
    have hpmv := (realizeOR_pmvEqFormula
      ((List.range (d + 1)).reverse.map fun j ↦ upSignedPsc pHat r d e j) z y).mp hconj.2
    rw [hlist_eq e] at hpmv
    rw [he]
    exact hpmv
  · intro htq
    set e := ((upToPoly r).map φ).natDegree
    refine ⟨_, ⟨e, hr_deg_lt, rfl⟩, ?_⟩
    simp only [realizeOR_orAnd]
    refine ⟨(realizeOR_remNatDegFormula r hr_deg_lt y hr_hi).mpr rfl, ?_⟩
    rw [realizeOR_pmvEqFormula, hlist_eq e]
    exact htq

/-! ### Computable existential root-sign formula via `fullInverse` -/

/-- Compute `∏ j, (Qs[j]) ^ (e j).val` in `IPoly (n + 1)`. -/
def prodPowIPoly {n : ℕ} (Qs : List (IPoly (n + 1))) (e : Fin Qs.length → Fin 3) :
    IPoly (n + 1) :=
  (List.finRange Qs.length).foldl (fun acc j ↦ ipMul acc (ipPow (Qs.get j) (e j).val))
    (ipOne (n + 1))

private theorem upToPoly_prodPowIPoly {n : ℕ} (Qs : List (IPoly (n + 1)))
    (e : Fin Qs.length → Fin 3) :
    upToPoly (prodPowIPoly Qs e) = ∏ j : Fin Qs.length, upToPoly (Qs.get j) ^ (e j).val := by
  have hfold : ∀ (l : List (Fin Qs.length)) (init : IPoly (n + 1)),
      upToPoly (l.foldl (fun acc j ↦ ipMul acc (ipPow (Qs.get j) (e j).val)) init) =
        upToPoly init * (l.map fun j ↦ upToPoly (Qs.get j) ^ (e j).val).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons j js ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, upToPoly_mul, upToPoly_pow, mul_assoc]
  rw [prodPowIPoly, hfold, upToPoly_one, one_mul, ← Fin.prod_univ_def]

/-- Computable QF formula asserting `∃ x : ℝ, p_y(x) = 0 ∧ ∀ j, sign(Qs[j]_y(x)) = σ j`,
valid whenever `deg(p_y) = d ≥ 1` (`ipEvalR (upCoeff p d) y ≠ 0`, `∀ k > d, upCoeff p k = 0`). -/
def existsRootWithSignsDeg {n : ℕ} (p : IPoly (n + 1)) (d : ℕ)
    (Qs : List (IPoly (n + 1))) (σ : Fin Qs.length → SignType) : langOR.Formula (Fin n) :=
  if d = 0 then
    orBot
  else
    let exps := allExpFuns Qs.length
    let vals := intRange (-(d : ℤ)) (d : ℤ)
    let valid := (allFunsOn exps vals).filter fun v ↦
      decide (0 < (exps.map fun e ↦
        TauCeti.SignDetermination.fullInverse (Fin Qs.length) σ e * (v e : ℚ)).sum)
    orOrList (valid.map fun v ↦
      orAndList (exps.map fun e ↦
        tarskiQueryEqFormulaDeg p d (prodPowIPoly Qs e) (v e)))

/-- `existsRootWithSignsDeg` is always quantifier-free. -/
theorem isQF_existsRootWithSignsDeg {n : ℕ} (p : IPoly (n + 1)) (d : ℕ)
    (Qs : List (IPoly (n + 1))) (σ : Fin Qs.length → SignType) :
    (existsRootWithSignsDeg p d Qs σ).IsQF := by
  unfold existsRootWithSignsDeg
  split_ifs
  · exact isQF_orBot
  · refine isQF_orOrList fun φ hφ ↦ ?_
    simp only [List.mem_map] at hφ
    obtain ⟨v, _, rfl⟩ := hφ
    refine isQF_orAndList fun ψ hψ ↦ ?_
    simp only [List.mem_map] at hψ
    obtain ⟨e, _, rfl⟩ := hψ
    exact isQF_tarskiQueryEqFormulaDeg _ _ _ _

/-- Soundness and completeness of `existsRootWithSignsDeg`. -/
theorem realizeOR_existsRootWithSignsDeg {n : ℕ} (p : IPoly (n + 1)) {d : ℕ}
    (Qs : List (IPoly (n + 1))) (σ : Fin Qs.length → SignType) (y : Fin n → ℝ)
    (hd : 1 ≤ d)
    (ha : ipEvalR (upCoeff p d) y ≠ 0)
    (hhi : ∀ k, d < k → ipEvalR (upCoeff p k) y = 0) :
    RealizeOR (existsRootWithSignsDeg p d Qs σ) y ↔
      ∃ x : ℝ, ipEvalR p (Fin.cons x y) = 0 ∧
        ∀ j : Fin Qs.length, SignType.sign (ipEvalR (Qs.get j) (Fin.cons x y)) = σ j := by
  have hd0 : d ≠ 0 := by omega
  set φ : MvPolynomial (Fin n) ℤ →+* ℝ :=
    (MvPolynomial.aeval y : MvPolynomial (Fin n) ℤ →ₐ[ℤ] ℝ).toRingHom
  set py := (upToPoly p).map φ
  set Qy : Fin Qs.length → ℝ[X] := fun j ↦ (upToPoly (Qs.get j)).map φ
  have hpy_ne : py ≠ 0 := by
    intro h0
    have hcd : py.coeff d = 0 := by simp [h0]
    rw [Polynomial.coeff_map, coeff_upToPoly] at hcd
    change MvPolynomial.aeval y (ipToMvPoly (upCoeff p d)) = 0 at hcd
    rw [← ipEvalR_eq_aeval] at hcd
    exact ha hcd
  have hpy_deg : py.natDegree = d := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [Polynomial.coeff_map, coeff_upToPoly]
      change MvPolynomial.aeval y (ipToMvPoly (upCoeff p k)) = 0
      rw [← ipEvalR_eq_aeval]
      exact hhi k hk
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_map, coeff_upToPoly]
      change MvPolynomial.aeval y (ipToMvPoly (upCoeff p d)) ≠ 0
      rw [← ipEvalR_eq_aeval]
      exact ha
  have hmap_prod : ∀ e : Fin Qs.length → Fin 3,
      (upToPoly (prodPowIPoly Qs e)).map φ = ∏ j : Fin Qs.length, Qy j ^ (e j).val := by
    intro e
    rw [upToPoly_prodPowIPoly, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Polynomial.map_pow]
  have hinv := congrFun (Polynomial.fullInverse_mulVec_tarskiQuery py Qy) σ
  simp only [Matrix.mulVec, dotProduct] at hinv
  have hpos_iff : (0 : ℚ) < (Finset.signCount py.roots.toFinset Qy σ : ℚ) ↔
      ∃ x : ℝ, ipEvalR p (Fin.cons x y) = 0 ∧
        ∀ j : Fin Qs.length, SignType.sign (ipEvalR (Qs.get j) (Fin.cons x y)) = σ j := by
    rw [Nat.cast_pos, Polynomial.signCount_roots_pos hpy_ne Qy σ]
    refine exists_congr fun x ↦ ?_
    have hp_ev : py.eval x = ipEvalR p (Fin.cons x y) := eval_map_upToPoly p x y
    have hq_ev : ∀ j : Fin Qs.length, (Qy j).eval x = ipEvalR (Qs.get j) (Fin.cons x y) :=
      fun j ↦ eval_map_upToPoly (Qs.get j) x y
    simp only [hp_ev, hq_ev]
  rw [← hpos_iff]
  unfold existsRootWithSignsDeg
  simp only [hd0, ↓reduceIte, realizeOR_orOrList, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨v, ⟨_, hvpos⟩, rfl⟩, hconj⟩
    simp only [realizeOR_orAndList, List.mem_map] at hconj
    have hveq : ∀ e : Fin Qs.length → Fin 3,
        Polynomial.tarskiQuery py (∏ j, Qy j ^ (e j).val) = v e := by
      intro e
      have h1 := hconj _ ⟨e, mem_allExpFuns e, rfl⟩
      rw [realizeOR_tarskiQueryEqFormulaDeg p _ _ y hd ha hhi, hmap_prod e] at h1
      exact h1
    rw [← hinv]
    rw [sum_map_allExpFuns] at hvpos
    have hsum_eq : ∑ e : Fin Qs.length → Fin 3,
        TauCeti.SignDetermination.fullInverse (Fin Qs.length) σ e *
          (Polynomial.tarskiQuery py (∏ j, Qy j ^ (e j).val) : ℚ) =
        ∑ e : Fin Qs.length → Fin 3,
          TauCeti.SignDetermination.fullInverse (Fin Qs.length) σ e * (v e : ℚ) :=
      Finset.sum_congr rfl fun e _ ↦ by rw [hveq e]
    rw [hsum_eq]
    exact hvpos
  · intro hpos
    set g : (Fin Qs.length → Fin 3) → ℤ := fun e ↦
      Polynomial.tarskiQuery py (∏ j, Qy j ^ (e j).val)
    have hmem : ∀ e ∈ allExpFuns Qs.length, g e ∈ intRange (-(d : ℤ)) (d : ℤ) := by
      intro e _
      have hbd := Polynomial.tarskiQuery_mem_Icc_natDegree py (∏ j, Qy j ^ (e j).val)
      rw [hpy_deg] at hbd
      exact mem_intRange hbd.1 hbd.2
    obtain ⟨v, hv_mem, hveq⟩ := exists_mem_allFunsOn (allExpFuns Qs.length)
      (intRange (-(d : ℤ)) (d : ℤ)) g hmem
    have hveq_all : ∀ e : Fin Qs.length → Fin 3, v e = g e :=
      fun e ↦ hveq e (mem_allExpFuns e)
    refine ⟨_, ⟨v, ⟨hv_mem, ?_⟩, rfl⟩, ?_⟩
    · rw [sum_map_allExpFuns]
      have hsum_eq : ∑ e : Fin Qs.length → Fin 3,
          TauCeti.SignDetermination.fullInverse (Fin Qs.length) σ e * (v e : ℚ) =
          ∑ e : Fin Qs.length → Fin 3,
            TauCeti.SignDetermination.fullInverse (Fin Qs.length) σ e * (g e : ℚ) :=
        Finset.sum_congr rfl fun e _ ↦ by rw [hveq_all e]
      rw [hsum_eq, hinv]
      exact hpos
    · simp only [realizeOR_orAndList, List.mem_map]
      rintro _ ⟨e, _, rfl⟩
      rw [realizeOR_tarskiQueryEqFormulaDeg p _ _ y hd ha hhi, hmap_prod e]
      exact (hveq_all e).symm

end

end Papers.arxiv_2410_13053
