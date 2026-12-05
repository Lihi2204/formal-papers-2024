module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Harold Davenport, "First steps
   towards Computational Polynomials in Lean", arXiv:2408.04564,
   https://arxiv.org/abs/2408.04564. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Ring

/-!
# Computational Polynomial Representations, Sparse Addition, and Multiplication

This module formalizes the polynomial representations, total-degree-cached exponent vectors,
recursive representations, sparse addition (`addCore`), sortedness/correctness theorems
(Figures 1–3), and naive sparse multiplication from Sections 2.1, 3, 3.1, and 3.2 of
James Harold Davenport, *First steps towards Computational Polynomials in Lean*
(`arXiv:2408.04564`, `main.tex`).

## Main definitions

- `DensePoly`: dense univariate polynomial representation storing all coefficients up to a
  bound (§2.1, `main.tex:87`).
- `MvDegrees`: cached total-degree exponent tuple `(totalDeg, exps)` with graded
  lexicographic order (§3, `main.tex:106, 127`).
- `addCore`: Davenport's recursive merge-addition for descending sparse term lists with
  length-sum termination proof (Figure 1, `main.tex:129-140, 167-168`).
- `MvSparsePoly`: canonical sparse multivariate polynomial represented as a strictly
  descending list of nonzero `(monomial, coefficient)` pairs over an arbitrary
  `m : MonomialOrder σ` (Figure 2, `main.tex:172-175, 180`).
- `mulTermCore`, `mulNaiveCore`, `MvSparsePoly.mulNaive`: naive sparse multiplication (§3.2,
  `main.tex:181-182`).
- `RecursiveDensePoly`, `RecursiveSparsePoly`: dense-in-variables and sparse-in-variables
  recursive multivariate representations (§3, `main.tex:107-119`, equations (1)–(3)).

## Main results

- `densePoly_size_ge_natDegree_add_one` and `sparse_vs_dense_large_degree`: size contrast
  between sparse (`2` terms) and dense (`≥ N + 1` entries) representations of `x^N + 1`,
  including `N = 10^9` (§2.1, `main.tex:90`).
- `MvDegrees.degLexLt_iff_degLex`: exact equivalence between cached total-degree comparison on
  `MvDegrees nvars` and Mathlib's `MonomialOrder.degLex` (§3, `main.tex:106`).
- `addCore_strictDesc`, `addCore_allNonzero`, `addCore_toMvPoly`: full proof of Davenport's
  sortedness, sparsity, and semantic correctness theorems (Figure 3, `main.tex:176-180`).
- `mulNaiveCore_strictDesc`, `mulNaiveCore_allNonzero`, `mulNaiveCore_toMvPoly`, and
  `MvSparsePoly.ringEquivMvPolynomial`: `CommRing` structure and canonical ring isomorphism
  `MvSparsePoly m R ≃+* MvPolynomial σ R` (§3.1–3.2, `main.tex:180-182`).
- `recursive_eq1_denotes`, `recursive_eq2_eq3_agree`: verification of Davenport's recursive
  representation examples (equations (1)–(3), `main.tex:109, 114, 118`).
-/

public section

namespace Papers.arxiv_2408_04564

section DenseVsSparse

/-- A dense univariate polynomial representation storing all coefficients `a₀, a₁, …, aₙ`
including zeros (§2.1, `main.tex:87`). -/
@[ext]
structure DensePoly (R : Type*) where
  /-- List of coefficients indexed by degree starting from degree `0`. -/
  coeffs : List R

/-- Semantic denotation of a dense univariate polynomial in `R[X]`. -/
noncomputable def DensePoly.toPolyAux {R : Type*} [Semiring R] : List R → Polynomial R
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * DensePoly.toPolyAux as

/-- Semantic denotation of `d : DensePoly R` as a polynomial in `R[X]`. -/
noncomputable def DensePoly.toPoly {R : Type*} [Semiring R] (d : DensePoly R) : Polynomial R :=
  DensePoly.toPolyAux d.coeffs

private theorem coeff_toPolyAux {R : Type*} [Semiring R] :
    ∀ (l : List R) (k : ℕ), (DensePoly.toPolyAux l).coeff k = l.getD k 0
  | [], k => by simp [DensePoly.toPolyAux]
  | a :: as, 0 => by simp [DensePoly.toPolyAux]
  | a :: as, k + 1 => by
      simp only [DensePoly.toPolyAux, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, List.getD_cons_succ]
      exact coeff_toPolyAux as k

/-- For any dense polynomial representation `d`, its coefficient at degree `k` equals
`d.coeffs.getD k 0`. -/
theorem DensePoly.coeff_toPoly {R : Type*} [Semiring R] (d : DensePoly R) (k : ℕ) :
    d.toPoly.coeff k = d.coeffs.getD k 0 :=
  coeff_toPolyAux d.coeffs k

/-- Any dense representation of a nonzero univariate polynomial `p` stores at least
`p.natDegree + 1` entries (§2.1, `main.tex:87, 90`). -/
theorem densePoly_size_ge_natDegree_add_one {R : Type*} [Semiring R] (d : DensePoly R)
    (h : d.toPoly ≠ 0) : d.toPoly.natDegree + 1 ≤ d.coeffs.length := by
  by_contra hlt
  have hge : d.coeffs.length ≤ d.toPoly.natDegree := by omega
  have hlc : d.toPoly.coeff d.toPoly.natDegree ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr h
  rw [DensePoly.coeff_toPoly] at hlc
  have hget : d.coeffs.getD d.toPoly.natDegree 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  exact hlc hget

end DenseVsSparse

section MvDegrees

/-- Cached total-degree multivariate exponent vector storing the total degree alongside the
`nvars`-tuple of variable exponents, as used in Axiom, Maple, and Davenport's Lean prototype
(§3, `main.tex:106, 127`). -/
@[ext]
structure MvDegrees (nvars : ℕ) where
  /-- Cached total degree `∑ i, exps i`. -/
  totalDeg : ℕ
  /-- Exponent of each variable `i : Fin nvars`. -/
  exps : Fin nvars → ℕ
  /-- Consistency invariant tying `totalDeg` to the sum of exponents. -/
  totalDeg_eq : totalDeg = ∑ i : Fin nvars, exps i

/-- Construct an `MvDegrees nvars` from its exponent tuple by computing the total degree. -/
def MvDegrees.ofExps {nvars : ℕ} (exps : Fin nvars → ℕ) : MvDegrees nvars where
  totalDeg := ∑ i : Fin nvars, exps i
  exps := exps
  totalDeg_eq := rfl

/-- Zero exponent vector `(0, …, 0)` in `MvDegrees nvars`. -/
def MvDegrees.zero (nvars : ℕ) : MvDegrees nvars :=
  MvDegrees.ofExps (fun _ ↦ 0)

/-- Componentwise addition of `MvDegrees nvars`, adding cached total degrees directly. -/
def MvDegrees.add {nvars : ℕ} (a b : MvDegrees nvars) : MvDegrees nvars where
  totalDeg := a.totalDeg + b.totalDeg
  exps := fun i ↦ a.exps i + b.exps i
  totalDeg_eq := by
    rw [a.totalDeg_eq, b.totalDeg_eq, Finset.sum_add_distrib]

/-- Convert `MvDegrees nvars` to a Mathlib finitely supported exponent vector `Fin nvars →₀ ℕ`. -/
noncomputable def MvDegrees.toFinsupp {nvars : ℕ} (d : MvDegrees nvars) : Fin nvars →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm d.exps

private theorem finsupp_degree_eq_sum {nvars : ℕ} (e : Fin nvars →₀ ℕ) :
    e.degree = ∑ i : Fin nvars, e i := by
  change e.sum (fun _ n ↦ n) = ∑ i : Fin nvars, e i
  exact Finsupp.sum_fintype e (fun _ n ↦ n) (fun _ ↦ rfl)

/-- Convert a Mathlib exponent vector `Fin nvars →₀ ℕ` to `MvDegrees nvars`. -/
def MvDegrees.ofFinsupp {nvars : ℕ} (e : Fin nvars →₀ ℕ) : MvDegrees nvars where
  totalDeg := e.degree
  exps := fun i ↦ e i
  totalDeg_eq := finsupp_degree_eq_sum e

/-- `MvDegrees.toFinsupp` is a bijection with `Fin nvars →₀ ℕ`. -/
noncomputable def MvDegrees.equivFinsupp (nvars : ℕ) : MvDegrees nvars ≃ (Fin nvars →₀ ℕ) where
  toFun := MvDegrees.toFinsupp
  invFun := MvDegrees.ofFinsupp
  left_inv d := by
    ext i
    · change d.toFinsupp.degree = d.totalDeg
      rw [finsupp_degree_eq_sum, d.totalDeg_eq]
      rfl
    · rfl
  right_inv e := by
    ext i
    rfl

/-- `MvDegrees.toFinsupp` preserves cached total degree (`d.toFinsupp.degree = d.totalDeg`). -/
theorem MvDegrees.toFinsupp_degree {nvars : ℕ} (d : MvDegrees nvars) :
    d.toFinsupp.degree = d.totalDeg := by
  rw [finsupp_degree_eq_sum, d.totalDeg_eq]
  rfl

/-- `MvDegrees.toFinsupp` preserves monomial multiplication (exponent addition). -/
theorem MvDegrees.toFinsupp_add {nvars : ℕ} (a b : MvDegrees nvars) :
    (a.add b).toFinsupp = a.toFinsupp + b.toFinsupp := by
  ext i
  rfl

/-- Computable lexicographic strict comparison on `Fin nvars → ℕ` scanning variables from
index `0` upward. -/
def lexLtAux {nvars : ℕ} (f g : Fin nvars → ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 =>
      if h : nvars - (k + 1) < nvars then
        if f ⟨nvars - (k + 1), h⟩ < g ⟨nvars - (k + 1), h⟩ then true
        else if g ⟨nvars - (k + 1), h⟩ < f ⟨nvars - (k + 1), h⟩ then false
        else lexLtAux f g k
      else false

/-- Computable graded-lexicographic strict comparison on `MvDegrees nvars` comparing cached
total degree first (§3, `main.tex:106, 127`). -/
def MvDegrees.degLexLt {nvars : ℕ} (a b : MvDegrees nvars) : Bool :=
  if a.totalDeg < b.totalDeg then true
  else if b.totalDeg < a.totalDeg then false
  else lexLtAux a.exps b.exps nvars

private theorem lexLtAux_iff {nvars : ℕ} (f g : Fin nvars → ℕ) :
    ∀ k ≤ nvars,
      lexLtAux f g k = true ↔
        ∃ i : Fin nvars, nvars - k ≤ i.val ∧
          (∀ j : Fin nvars, nvars - k ≤ j.val → j < i → f j = g j) ∧ f i < g i
  | 0, _ => by
      simp only [lexLtAux, Bool.false_eq_true, false_iff, not_exists, Nat.sub_zero]
      intro i hi
      omega
  | k + 1, hk => by
      have hidx : nvars - (k + 1) < nvars := by omega
      let i₀ : Fin nvars := ⟨nvars - (k + 1), hidx⟩
      dsimp only [lexLtAux]
      simp only [hidx, ↓reduceDIte]
      change (if f i₀ < g i₀ then true else if g i₀ < f i₀ then false else lexLtAux f g k) =
        true ↔ _
      by_cases hlt : f i₀ < g i₀
      · simp only [hlt, ↓reduceIte, true_iff]
        refine ⟨i₀, le_rfl, ?_, hlt⟩
        intro j hj hji
        exact absurd hji (not_lt_of_ge hj)
      · simp only [hlt, ↓reduceIte]
        by_cases hgt : g i₀ < f i₀
        · simp only [hgt, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
          rintro i ⟨hi, hprev, hfi⟩
          by_cases heq : i = i₀
          · subst heq; omega
          · have hlt_i : i₀ < i := lt_of_le_of_ne hi (Ne.symm heq)
            have := hprev i₀ le_rfl hlt_i
            omega
        · simp only [hgt, ↓reduceIte]
          have heq0 : f i₀ = g i₀ := by omega
          rw [lexLtAux_iff f g k (by omega)]
          constructor
          · rintro ⟨i, hi, hprev, hfi⟩
            refine ⟨i, by omega, ?_, hfi⟩
            intro j hj hji
            by_cases hj0 : j.val = nvars - (k + 1)
            · have : j = i₀ := Fin.ext hj0
              rw [this, heq0]
            · exact hprev j (by omega) hji
          · rintro ⟨i, hi, hprev, hfi⟩
            have hi_ne : i ≠ i₀ := by
              intro h; subst h; omega
            have hi_gt : nvars - k ≤ i.val := by
              have : i.val ≠ nvars - (k + 1) := fun h ↦ hi_ne (Fin.ext h)
              omega
            refine ⟨i, hi_gt, ?_, hfi⟩
            intro j hj hji
            exact hprev j (by omega) hji

/-- `MvDegrees.degLexLt` coincides exactly with Mathlib's `MonomialOrder.degLex` strict
ordering on `Fin nvars →₀ ℕ` (§3, `main.tex:106, 127`). -/
theorem MvDegrees.degLexLt_iff_degLex {nvars : ℕ} (a b : MvDegrees nvars) :
    a.degLexLt b = true ↔
      (MonomialOrder.degLex (σ := Fin nvars)).toSyn a.toFinsupp <
        (MonomialOrder.degLex (σ := Fin nvars)).toSyn b.toFinsupp := by
  have hdeg : (MonomialOrder.degLex (σ := Fin nvars)).toSyn a.toFinsupp <
      (MonomialOrder.degLex (σ := Fin nvars)).toSyn b.toFinsupp ↔
      a.totalDeg < b.totalDeg ∨
        (a.totalDeg = b.totalDeg ∧ toLex a.toFinsupp < toLex b.toFinsupp) := by
    rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
    simp only [ofDegLex_toDegLex, MvDegrees.toFinsupp_degree]
  rw [hdeg, MvDegrees.degLexLt]
  by_cases h1 : a.totalDeg < b.totalDeg
  · simp [h1]
  · simp only [h1, ↓reduceIte, false_or]
    by_cases h2 : b.totalDeg < a.totalDeg
    · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
      intro heq _
      omega
    · simp only [h2, ↓reduceIte]
      have heq : a.totalDeg = b.totalDeg := by omega
      simp only [heq, true_and]
      rw [lexLtAux_iff a.exps b.exps nvars le_rfl]
      simp only [Nat.sub_self, Nat.zero_le, true_and, forall_true_left]
      have hlex : toLex a.toFinsupp < toLex b.toFinsupp ↔
          Finsupp.Lex (· < ·) (· < ·) a.toFinsupp b.toFinsupp := Iff.rfl
      rw [hlex, Finsupp.lex_def]
      constructor
      · rintro ⟨i, hprev, hlt⟩
        exact ⟨i, fun j hj ↦ hprev j hj, hlt⟩
      · rintro ⟨i, hprev, hlt⟩
        exact ⟨i, fun j hj ↦ hprev j hj, hlt⟩

end MvDegrees

section SparseCore

variable {σ R : Type*}

/-- Predicate asserting that a term list is strictly sorted in descending order with respect
to a monomial order `m` (Figure 2, `main.tex:172-175, 180`). -/
def StrictDesc (m : MonomialOrder σ) (l : List ((σ →₀ ℕ) × R)) : Prop :=
  l.Pairwise (fun t₁ t₂ ↦ m.toSyn t₂.1 < m.toSyn t₁.1)

/-- Characterization of `StrictDesc` in terms of `List.Pairwise`. -/
theorem strictDesc_iff (m : MonomialOrder σ) (l : List ((σ →₀ ℕ) × R)) :
    StrictDesc m l ↔ l.Pairwise (fun t₁ t₂ ↦ m.toSyn t₂.1 < m.toSyn t₁.1) := by
  simp [StrictDesc]

@[simp]
theorem strictDesc_nil (m : MonomialOrder σ) :
    StrictDesc m ([] : List ((σ →₀ ℕ) × R)) := by
  simp [StrictDesc]

@[simp]
theorem strictDesc_singleton (m : MonomialOrder σ) (t : (σ →₀ ℕ) × R) :
    StrictDesc m [t] := by
  simp [StrictDesc]

/-- Characterization of `StrictDesc` on a cons list. -/
theorem strictDesc_cons_iff (m : MonomialOrder σ) (t : (σ →₀ ℕ) × R)
    (l : List ((σ →₀ ℕ) × R)) :
    StrictDesc m (t :: l) ↔ (∀ u ∈ l, m.toSyn u.1 < m.toSyn t.1) ∧ StrictDesc m l := by
  simp [StrictDesc]

/-- Predicate asserting that every stored term has a nonzero coefficient (§2.1, `main.tex:88`). -/
def AllNonzero [Zero R] (l : List ((σ →₀ ℕ) × R)) : Prop :=
  ∀ t ∈ l, t.2 ≠ 0

/-- Characterization of `AllNonzero`. -/
theorem allNonzero_iff [Zero R] (l : List ((σ →₀ ℕ) × R)) :
    AllNonzero l ↔ ∀ t ∈ l, t.2 ≠ 0 := by
  simp [AllNonzero]

@[simp]
theorem allNonzero_nil [Zero R] :
    AllNonzero ([] : List ((σ →₀ ℕ) × R)) := by
  simp [AllNonzero]

/-- Characterization of `AllNonzero` on a cons list. -/
theorem allNonzero_cons_iff [Zero R] (t : (σ →₀ ℕ) × R) (l : List ((σ →₀ ℕ) × R)) :
    AllNonzero (t :: l) ↔ t.2 ≠ 0 ∧ AllNonzero l := by
  simp [AllNonzero]

/-- Semantic evaluation of a sparse term list into `MvPolynomial σ R`. -/
noncomputable def listToMvPoly [CommSemiring R] (l : List ((σ →₀ ℕ) × R)) : MvPolynomial σ R :=
  (l.map fun t ↦ MvPolynomial.monomial t.1 t.2).sum

@[simp]
theorem listToMvPoly_nil [CommSemiring R] :
    listToMvPoly ([] : List ((σ →₀ ℕ) × R)) = 0 := by
  simp [listToMvPoly]

@[simp]
theorem listToMvPoly_cons [CommSemiring R] (t : (σ →₀ ℕ) × R) (l : List ((σ →₀ ℕ) × R)) :
    listToMvPoly (t :: l) = MvPolynomial.monomial t.1 t.2 + listToMvPoly l := by
  simp [listToMvPoly]

theorem listToMvPoly_append [CommSemiring R] (l₁ l₂ : List ((σ →₀ ℕ) × R)) :
    listToMvPoly (l₁ ++ l₂) = listToMvPoly l₁ + listToMvPoly l₂ := by
  simp [listToMvPoly, List.map_append, List.sum_append]

/-- Davenport's sparse polynomial merge-addition (`addCore`) from Figure 1 (`main.tex:129-140`),
generalized to any monomial order `m : MonomialOrder σ`, with explicit length-sum termination
measure (`main.tex:167-168`). -/
def addCore (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R] :
    List ((σ →₀ ℕ) × R) → List ((σ →₀ ℕ) × R) → List ((σ →₀ ℕ) × R)
  | [], yy => yy
  | xx, [] => xx
  | xx@((i, a) :: x), yy@((j, b) :: y) =>
      if m.toSyn i < m.toSyn j then
        (j, b) :: addCore m xx y
      else if m.toSyn j < m.toSyn i then
        (i, a) :: addCore m x yy
      else
        (fun c ↦ if c = 0 then addCore m x y else (i, c) :: addCore m x y) (a + b)
termination_by xx yy => xx.length + yy.length

@[simp]
theorem addCore_nil_left (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (yy : List ((σ →₀ ℕ) × R)) : addCore m [] yy = yy := by
  simp [addCore]

@[simp]
theorem addCore_nil_right (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (xx : List ((σ →₀ ℕ) × R)) : addCore m xx [] = xx := by
  cases xx <;> simp [addCore]

/-- Equation lemma for `addCore` when the right head monomial strictly exceeds the left. -/
theorem addCore_cons_lt (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (i j : σ →₀ ℕ) (a b : R) (x y : List ((σ →₀ ℕ) × R)) (h : m.toSyn i < m.toSyn j) :
    addCore m ((i, a) :: x) ((j, b) :: y) = (j, b) :: addCore m ((i, a) :: x) y := by
  simp [addCore, h]

/-- Equation lemma for `addCore` when the left head monomial strictly exceeds the right. -/
theorem addCore_cons_gt (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (i j : σ →₀ ℕ) (a b : R) (x y : List ((σ →₀ ℕ) × R)) (h : m.toSyn j < m.toSyn i) :
    addCore m ((i, a) :: x) ((j, b) :: y) = (i, a) :: addCore m x ((j, b) :: y) := by
  have hnlt : ¬ m.toSyn i < m.toSyn j := not_lt_of_gt h
  simp [addCore, hnlt, h]

/-- Equation lemma for `addCore` when head monomials agree and coefficients cancel. -/
theorem addCore_cons_eq_zero (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (i j : σ →₀ ℕ) (a b : R) (x y : List ((σ →₀ ℕ) × R))
    (heq : m.toSyn i = m.toSyn j) (hc : a + b = 0) :
    addCore m ((i, a) :: x) ((j, b) :: y) = addCore m x y := by
  have h1 : ¬ m.toSyn i < m.toSyn j := by rw [heq]; exact lt_irrefl _
  have h2 : ¬ m.toSyn j < m.toSyn i := by rw [heq]; exact lt_irrefl _
  simp [addCore, h1, h2, hc]

/-- Equation lemma for `addCore` when head monomials agree and coefficients do not cancel. -/
theorem addCore_cons_eq_ne (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (i j : σ →₀ ℕ) (a b : R) (x y : List ((σ →₀ ℕ) × R))
    (heq : m.toSyn i = m.toSyn j) (hc : a + b ≠ 0) :
    addCore m ((i, a) :: x) ((j, b) :: y) = (i, a + b) :: addCore m x y := by
  have h1 : ¬ m.toSyn i < m.toSyn j := by rw [heq]; exact lt_irrefl _
  have h2 : ¬ m.toSyn j < m.toSyn i := by rw [heq]; exact lt_irrefl _
  simp [addCore, h1, h2, hc]

/-- Exact Figure 1 specialization of `addCore` on cached total-degree tuples
`List (MvDegrees nvars × R)` (`main.tex:129-140`). -/
def addCoreMvDegrees {nvars : ℕ} [AddZeroClass R] [DecidableEq R] :
    List (MvDegrees nvars × R) → List (MvDegrees nvars × R) → List (MvDegrees nvars × R)
  | [], yy => yy
  | xx, [] => xx
  | xx@((i, a) :: x), yy@((j, b) :: y) =>
      if i.degLexLt j then
        (j, b) :: addCoreMvDegrees xx y
      else if j.degLexLt i then
        (i, a) :: addCoreMvDegrees x yy
      else
        (fun c ↦ if c = 0 then addCoreMvDegrees x y else (i, c) :: addCoreMvDegrees x y) (a + b)
termination_by xx yy => xx.length + yy.length

/-- `addCoreMvDegrees` agrees with `addCore MonomialOrder.degLex` under `MvDegrees.toFinsupp`. -/
theorem addCoreMvDegrees_map_toFinsupp {nvars : ℕ} [AddZeroClass R] [DecidableEq R]
    (xx yy : List (MvDegrees nvars × R)) :
    (addCoreMvDegrees xx yy).map (fun t ↦ (t.1.toFinsupp, t.2)) =
      addCore (MonomialOrder.degLex (σ := Fin nvars))
        (xx.map (fun t ↦ (t.1.toFinsupp, t.2)))
        (yy.map (fun t ↦ (t.1.toFinsupp, t.2))) := by
  fun_induction addCoreMvDegrees xx yy with
  | case1 yy => simp
  | case2 xx =>
      cases xx with
      | nil => simp
      | cons t ts => simp
  | case3 i a x j b y hlt ih =>
      have hlt' : (MonomialOrder.degLex (σ := Fin nvars)).toSyn i.toFinsupp <
          (MonomialOrder.degLex (σ := Fin nvars)).toSyn j.toFinsupp :=
        (MvDegrees.degLexLt_iff_degLex i j).mp hlt
      simp only [List.map_cons, addCore, hlt', ↓reduceIte]
      exact congrArg ((j.toFinsupp, b) :: ·) ih
  | case4 i a x j b y hnlt hgt ih =>
      have hnlt' : ¬ (MonomialOrder.degLex (σ := Fin nvars)).toSyn i.toFinsupp <
          (MonomialOrder.degLex (σ := Fin nvars)).toSyn j.toFinsupp := by
        intro h; exact hnlt ((MvDegrees.degLexLt_iff_degLex i j).mpr h)
      have hgt' : (MonomialOrder.degLex (σ := Fin nvars)).toSyn j.toFinsupp <
          (MonomialOrder.degLex (σ := Fin nvars)).toSyn i.toFinsupp :=
        (MvDegrees.degLexLt_iff_degLex j i).mp hgt
      simp only [List.map_cons, addCore, hnlt', hgt', ↓reduceIte]
      exact congrArg ((i.toFinsupp, a) :: ·) ih
  | case5 i a x j b y hnlt hngt ih =>
      have hnlt' : ¬ (MonomialOrder.degLex (σ := Fin nvars)).toSyn i.toFinsupp <
          (MonomialOrder.degLex (σ := Fin nvars)).toSyn j.toFinsupp := by
        intro h; exact hnlt ((MvDegrees.degLexLt_iff_degLex i j).mpr h)
      have hngt' : ¬ (MonomialOrder.degLex (σ := Fin nvars)).toSyn j.toFinsupp <
          (MonomialOrder.degLex (σ := Fin nvars)).toSyn i.toFinsupp := by
        intro h; exact hngt ((MvDegrees.degLexLt_iff_degLex j i).mpr h)
      simp only [List.map_cons, addCore, hnlt', hngt', ↓reduceIte]
      by_cases hc : a + b = 0
      · simp only [hc, ↓reduceIte]; exact ih
      · simp only [hc, ↓reduceIte, List.map_cons]; exact congrArg ((i.toFinsupp, a + b) :: ·) ih

/-- Every monomial appearing in `addCore m xx yy` appears in either `xx` or `yy`. -/
theorem mem_addCore_fst (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R)) :
    ∀ t ∈ addCore m xx yy, t.1 ∈ xx.map Prod.fst ∨ t.1 ∈ yy.map Prod.fst := by
  fun_induction addCore m xx yy with
  | case1 yy => intro t ht; exact Or.inr (List.mem_map.mpr ⟨t, ht, rfl⟩)
  | case2 xx => intro t ht; exact Or.inl (List.mem_map.mpr ⟨t, ht, rfl⟩)
  | case3 i a x j b y hlt ih =>
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact Or.inr (by simp)
      · rcases ih t ht with hx | hy
        · exact Or.inl hx
        · exact Or.inr (List.mem_cons_of_mem _ hy)
  | case4 i a x j b y hnlt hgt ih =>
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact Or.inl (by simp)
      · rcases ih t ht with hx | hy
        · exact Or.inl (List.mem_cons_of_mem _ hx)
        · exact Or.inr hy
  | case5 i a x j b y hnlt hngt ih =>
      intro t ht
      by_cases hc : a + b = 0
      · simp only [hc, ↓reduceIte] at ht
        rcases ih t ht with hx | hy
        · exact Or.inl (List.mem_cons_of_mem _ hx)
        · exact Or.inr (List.mem_cons_of_mem _ hy)
      · simp only [hc, ↓reduceIte, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact Or.inl (by simp)
        · rcases ih t ht with hx | hy
          · exact Or.inl (List.mem_cons_of_mem _ hx)
          · exact Or.inr (List.mem_cons_of_mem _ hy)

/-- **Figure 3 theorem (`AddCoreSorted`, `main.tex:176-180`)**: merging two strictly descending
sparse term lists via `addCore` yields a strictly descending sparse term list. -/
theorem addCore_strictDesc (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R))
    (hxx : StrictDesc m xx) (hyy : StrictDesc m yy) :
    StrictDesc m (addCore m xx yy) := by
  fun_induction addCore m xx yy with
  | case1 yy => exact hyy
  | case2 xx => exact hxx
  | case3 i a x j b y hlt ih =>
      rw [StrictDesc, List.pairwise_cons] at hxx hyy ⊢
      refine ⟨?_, ih (List.pairwise_cons.mpr hxx) hyy.2⟩
      intro t ht
      rcases mem_addCore_fst m ((i, a) :: x) y t ht with hx | hy
      · simp only [List.map_cons, List.mem_cons, List.mem_map] at hx
        rcases hx with heq | ⟨u, hu, heq⟩
        · rw [heq]; exact hlt
        · rw [← heq]; exact lt_trans (hxx.1 u hu) hlt
      · rcases List.mem_map.mp hy with ⟨u, hu, heq⟩
        rw [← heq]; exact hyy.1 u hu
  | case4 i a x j b y hnlt hgt ih =>
      rw [StrictDesc, List.pairwise_cons] at hxx hyy ⊢
      refine ⟨?_, ih hxx.2 (List.pairwise_cons.mpr hyy)⟩
      intro t ht
      rcases mem_addCore_fst m x ((j, b) :: y) t ht with hx | hy
      · rcases List.mem_map.mp hx with ⟨u, hu, heq⟩
        rw [← heq]; exact hxx.1 u hu
      · simp only [List.map_cons, List.mem_cons, List.mem_map] at hy
        rcases hy with heq | ⟨u, hu, heq⟩
        · rw [heq]; exact hgt
        · rw [← heq]; exact lt_trans (hyy.1 u hu) hgt
  | case5 i a x j b y hnlt hngt ih =>
      have hij : m.toSyn i = m.toSyn j := le_antisymm (le_of_not_gt hngt) (le_of_not_gt hnlt)
      rw [StrictDesc, List.pairwise_cons] at hxx hyy
      by_cases hc : a + b = 0
      · simp only [hc, ↓reduceIte]
        exact ih hxx.2 hyy.2
      · simp only [hc, ↓reduceIte]
        rw [StrictDesc, List.pairwise_cons]
        refine ⟨?_, ih hxx.2 hyy.2⟩
        intro t ht
        rcases mem_addCore_fst m x y t ht with hx | hy
        · rcases List.mem_map.mp hx with ⟨u, hu, heq⟩
          rw [← heq]; exact hxx.1 u hu
        · rcases List.mem_map.mp hy with ⟨u, hu, heq⟩
          rw [← heq, hij]; exact hyy.1 u hu

/-- `addCore` preserves the sparsity invariant that all stored coefficients are nonzero
(§2.1, §3.1, `main.tex:88, 138-139`). -/
theorem addCore_allNonzero (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R))
    (hxx : AllNonzero xx) (hyy : AllNonzero yy) :
    AllNonzero (addCore m xx yy) := by
  fun_induction addCore m xx yy with
  | case1 yy => exact hyy
  | case2 xx => exact hxx
  | case3 i a x j b y hlt ih =>
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hyy (j, b) (by simp)
      · exact ih hxx (fun u hu ↦ hyy u (List.mem_cons_of_mem _ hu)) t ht
  | case4 i a x j b y hnlt hgt ih =>
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hxx (i, a) (by simp)
      · exact ih (fun u hu ↦ hxx u (List.mem_cons_of_mem _ hu)) hyy t ht
  | case5 i a x j b y hnlt hngt ih =>
      intro t ht
      by_cases hc : a + b = 0
      · simp only [hc, ↓reduceIte] at ht
        exact ih (fun u hu ↦ hxx u (List.mem_cons_of_mem _ hu))
          (fun u hu ↦ hyy u (List.mem_cons_of_mem _ hu)) t ht
      · simp only [hc, ↓reduceIte, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact hc
        · exact ih (fun u hu ↦ hxx u (List.mem_cons_of_mem _ hu))
            (fun u hu ↦ hyy u (List.mem_cons_of_mem _ hu)) t ht

/-- Semantic correctness of `addCore`: evaluating `addCore m xx yy` gives the sum of the
polynomials denoted by `xx` and `yy` (§3.1, `main.tex:126-140`). -/
theorem addCore_toMvPoly (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R)) :
    listToMvPoly (addCore m xx yy) = listToMvPoly xx + listToMvPoly yy := by
  fun_induction addCore m xx yy with
  | case1 yy => simp
  | case2 xx => simp
  | case3 i a x j b y hlt ih =>
      simp only [listToMvPoly_cons, ih]
      ring
  | case4 i a x j b y hnlt hgt ih =>
      simp only [listToMvPoly_cons, ih]
      ring
  | case5 i a x j b y hnlt hngt ih =>
      have hij : i = j := m.toSyn.injective (le_antisymm (le_of_not_gt hngt) (le_of_not_gt hnlt))
      subst hij
      by_cases hc : a + b = 0
      · simp only [hc, ↓reduceIte, ih, listToMvPoly_cons]
        have hmon : MvPolynomial.monomial i a + MvPolynomial.monomial i b = 0 := by
          rw [← map_add, hc, map_zero]
        calc listToMvPoly x + listToMvPoly y
            = (MvPolynomial.monomial i a + MvPolynomial.monomial i b) +
                (listToMvPoly x + listToMvPoly y) := by rw [hmon, zero_add]
          _ = MvPolynomial.monomial i a + listToMvPoly x +
                (MvPolynomial.monomial i b + listToMvPoly y) := by ring
      · simp only [hc, ↓reduceIte, listToMvPoly_cons, ih, map_add]
        ring

/-- Length bound for `addCore`: merging `xx` and `yy` produces at most `xx.length + yy.length`
terms. -/
theorem addCore_length_le (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R)) :
    (addCore m xx yy).length ≤ xx.length + yy.length := by
  fun_induction addCore m xx yy with
  | case1 yy => simp
  | case2 xx => simp
  | case3 i a x j b y hlt ih => simp only [List.length_cons] at ih ⊢; omega
  | case4 i a x j b y hnlt hgt ih => simp only [List.length_cons] at ih ⊢; omega
  | case5 i a x j b y hnlt hngt ih =>
      by_cases hc : a + b = 0 <;> simp only [hc, ↓reduceIte, List.length_cons] <;> omega

/-- Exact length equality when `xx` and `yy` have disjoint monomial supports (no combination
of terms occurs, §2.2, `main.tex:92`). -/
theorem addCore_length_eq_of_disjoint (m : MonomialOrder σ) [AddZeroClass R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R))
    (hdisj : ∀ t₁ ∈ xx, ∀ t₂ ∈ yy, t₁.1 ≠ t₂.1) :
    (addCore m xx yy).length = xx.length + yy.length := by
  fun_induction addCore m xx yy with
  | case1 yy => simp
  | case2 xx => simp
  | case3 i a x j b y hlt ih =>
      have ih' := ih (fun t₁ ht₁ t₂ ht₂ ↦ hdisj t₁ ht₁ t₂ (List.mem_cons_of_mem _ ht₂))
      simp only [List.length_cons] at ih' ⊢
      omega
  | case4 i a x j b y hnlt hgt ih =>
      have ih' := ih (fun t₁ ht₁ t₂ ht₂ ↦ hdisj t₁ (List.mem_cons_of_mem _ ht₁) t₂ ht₂)
      simp only [List.length_cons] at ih' ⊢
      omega
  | case5 i a x j b y hnlt hngt _ =>
      have hij : i = j := m.toSyn.injective (le_antisymm (le_of_not_gt hngt) (le_of_not_gt hnlt))
      exact absurd hij (hdisj (i, a) (by simp) (j, b) (by simp))

/-- Negating every coefficient in a sparse term list. -/
def negCore [Neg R] (l : List ((σ →₀ ℕ) × R)) : List ((σ →₀ ℕ) × R) :=
  l.map fun t ↦ (t.1, -t.2)

theorem negCore_strictDesc (m : MonomialOrder σ) [Neg R] {l : List ((σ →₀ ℕ) × R)}
    (hl : StrictDesc m l) : StrictDesc m (negCore l) := by
  rw [StrictDesc, negCore, List.pairwise_map]
  exact hl

theorem negCore_allNonzero [AddGroup R] {l : List ((σ →₀ ℕ) × R)}
    (hl : AllNonzero l) : AllNonzero (negCore l) := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  exact neg_ne_zero.mpr (hl u hu)

theorem negCore_toMvPoly [CommRing R] (l : List ((σ →₀ ℕ) × R)) :
    listToMvPoly (negCore l) = -listToMvPoly l := by
  induction l with
  | nil => simp [negCore]
  | cons t ts ih =>
      simp only [negCore, List.map_cons, listToMvPoly_cons] at ih ⊢
      rw [ih, map_neg, neg_add]

/-- Multiply a sparse term list by a single term `(e, c)`, dropping terms whose product
coefficient vanishes (handling zero divisors in arbitrary commutative rings, §3.2,
`main.tex:181-182`). -/
noncomputable def mulTermCore [Mul R] [Zero R] [DecidableEq R]
    (e : σ →₀ ℕ) (c : R) : List ((σ →₀ ℕ) × R) → List ((σ →₀ ℕ) × R)
  | [] => []
  | (d, a) :: xs =>
      let p := c * a
      if p = 0 then mulTermCore e c xs else (e + d, p) :: mulTermCore e c xs

private theorem mem_mulTermCore_fst [Mul R] [Zero R] [DecidableEq R]
    (e : σ →₀ ℕ) (c : R) (l : List ((σ →₀ ℕ) × R)) :
    ∀ t ∈ mulTermCore e c l, ∃ u ∈ l, t.1 = e + u.1 := by
  induction l with
  | nil => intro t ht; simp [mulTermCore] at ht
  | cons x xs ih =>
      intro t ht
      rcases x with ⟨d, a⟩
      simp only [mulTermCore] at ht
      by_cases h0 : c * a = 0
      · simp only [h0, ↓reduceIte] at ht
        rcases ih t ht with ⟨u, hu, heq⟩
        exact ⟨u, List.mem_cons_of_mem _ hu, heq⟩
      · simp only [h0, ↓reduceIte, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact ⟨(d, a), by simp, rfl⟩
        · rcases ih t ht with ⟨u, hu, heq⟩
          exact ⟨u, List.mem_cons_of_mem _ hu, heq⟩

/-- `mulTermCore` preserves strict descending order via multiplication-compatibility of the
monomial order (`x^i ≺ x^j ⇒ x^(i+k) ≺ x^(j+k)`, §3, `main.tex:104, 182`). -/
theorem mulTermCore_strictDesc (m : MonomialOrder σ) [Mul R] [Zero R] [DecidableEq R]
    (e : σ →₀ ℕ) (c : R) {l : List ((σ →₀ ℕ) × R)} (hl : StrictDesc m l) :
    StrictDesc m (mulTermCore e c l) := by
  induction l with
  | nil => simp [mulTermCore, StrictDesc]
  | cons x xs ih =>
      rcases x with ⟨d, a⟩
      rw [StrictDesc, List.pairwise_cons] at hl
      simp only [mulTermCore]
      by_cases h0 : c * a = 0
      · simp only [h0, ↓reduceIte]
        exact ih hl.2
      · simp only [h0, ↓reduceIte]
        rw [StrictDesc, List.pairwise_cons]
        refine ⟨?_, ih hl.2⟩
        intro t ht
        rcases mem_mulTermCore_fst e c xs t ht with ⟨u, hu, heq⟩
        rw [heq, map_add, map_add]
        exact add_lt_add_right (hl.1 u hu) (m.toSyn e)

theorem mulTermCore_allNonzero [Mul R] [Zero R] [DecidableEq R]
    (e : σ →₀ ℕ) (c : R) (l : List ((σ →₀ ℕ) × R)) :
    AllNonzero (mulTermCore e c l) := by
  induction l with
  | nil => intro t ht; simp [mulTermCore] at ht
  | cons x xs ih =>
      rcases x with ⟨d, a⟩
      intro t ht
      simp only [mulTermCore] at ht
      by_cases h0 : c * a = 0
      · simp only [h0, ↓reduceIte] at ht
        exact ih t ht
      · simp only [h0, ↓reduceIte, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact h0
        · exact ih t ht

theorem mulTermCore_toMvPoly [CommSemiring R] [DecidableEq R]
    (e : σ →₀ ℕ) (c : R) (l : List ((σ →₀ ℕ) × R)) :
    listToMvPoly (mulTermCore e c l) = MvPolynomial.monomial e c * listToMvPoly l := by
  induction l with
  | nil => simp [mulTermCore]
  | cons x xs ih =>
      rcases x with ⟨d, a⟩
      simp only [mulTermCore, listToMvPoly_cons, mul_add, MvPolynomial.monomial_mul_monomial]
      by_cases h0 : c * a = 0
      · simp [h0, ih]
      · simp [h0, ih]

/-- Naive sparse polynomial multiplication by folding `addCore` over term products (§3.2,
`main.tex:181-182`). -/
noncomputable def mulNaiveCore (m : MonomialOrder σ) [Mul R] [AddZeroClass R] [DecidableEq R] :
    List ((σ →₀ ℕ) × R) → List ((σ →₀ ℕ) × R) → List ((σ →₀ ℕ) × R)
  | [], _ => []
  | (e, c) :: xs, yy => addCore m (mulTermCore e c yy) (mulNaiveCore m xs yy)

/-- Naive sparse multiplication preserves strict descending order (§3.2, `main.tex:182`). -/
theorem mulNaiveCore_strictDesc (m : MonomialOrder σ) [Mul R] [AddZeroClass R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R)) (hyy : StrictDesc m yy) :
    StrictDesc m (mulNaiveCore m xx yy) := by
  induction xx with
  | nil => simp [mulNaiveCore, StrictDesc]
  | cons x xs ih =>
      rcases x with ⟨e, c⟩
      exact addCore_strictDesc m _ _ (mulTermCore_strictDesc m e c hyy) ih

/-- Naive sparse multiplication preserves the nonzero-coefficient sparsity invariant (§3.2,
`main.tex:182`). -/
theorem mulNaiveCore_allNonzero (m : MonomialOrder σ) [Mul R] [AddZeroClass R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R)) :
    AllNonzero (mulNaiveCore m xx yy) := by
  induction xx with
  | nil => intro t ht; simp [mulNaiveCore] at ht
  | cons x xs ih =>
      rcases x with ⟨e, c⟩
      exact addCore_allNonzero m _ _ (mulTermCore_allNonzero e c yy) ih

/-- Semantic correctness of naive sparse polynomial multiplication (§3.2, `main.tex:182`). -/
theorem mulNaiveCore_toMvPoly (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    (xx yy : List ((σ →₀ ℕ) × R)) :
    listToMvPoly (mulNaiveCore m xx yy) = listToMvPoly xx * listToMvPoly yy := by
  induction xx with
  | nil => simp [mulNaiveCore]
  | cons x xs ih =>
      rcases x with ⟨e, c⟩
      simp only [mulNaiveCore, listToMvPoly_cons, add_mul]
      rw [addCore_toMvPoly, mulTermCore_toMvPoly, ih]

private theorem coeff_add_apply [CommSemiring R] (p q : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

private theorem coeff_zero_apply [CommSemiring R] (d : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff d = 0 := by
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private theorem listToMvPoly_coeff_eq_zero_of_gt (m : MonomialOrder σ) [CommSemiring R]
    {l : List ((σ →₀ ℕ) × R)} {d : σ →₀ ℕ}
    (hgt : ∀ t ∈ l, m.toSyn t.1 < m.toSyn d) :
    (listToMvPoly l).coeff d = 0 := by
  classical
  induction l with
  | nil =>
      rw [listToMvPoly_nil, coeff_zero_apply]
  | cons t ts ih =>
      rw [listToMvPoly_cons, coeff_add_apply, MvPolynomial.coeff_monomial]
      have hne : t.1 ≠ d := by
        intro heq
        have hlt := hgt t (by simp)
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      simp only [hne, ↓reduceIte, zero_add]
      exact ih (fun u hu ↦ hgt u (List.mem_cons_of_mem _ hu))

/-- Two strictly descending nonzero term lists with the same `MvPolynomial` denotation are
identical: canonical uniqueness of the sparse representation. -/
theorem strictDesc_allNonzero_eq_of_toMvPoly_eq (m : MonomialOrder σ) [CommSemiring R]
    {l₁ l₂ : List ((σ →₀ ℕ) × R)}
    (hs₁ : StrictDesc m l₁) (hz₁ : AllNonzero l₁)
    (hs₂ : StrictDesc m l₂) (hz₂ : AllNonzero l₂)
    (heq : listToMvPoly l₁ = listToMvPoly l₂) : l₁ = l₂ := by
  classical
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons t₂ ts₂ =>
          exfalso
          rw [StrictDesc, List.pairwise_cons] at hs₂
          have hc := congr_arg (fun p : MvPolynomial σ R ↦ p.coeff t₂.1) heq
          rw [listToMvPoly_nil, coeff_zero_apply, listToMvPoly_cons, coeff_add_apply,
            MvPolynomial.coeff_monomial, listToMvPoly_coeff_eq_zero_of_gt m hs₂.1, add_zero] at hc
          simp only [↓reduceIte] at hc
          exact hz₂ t₂ (by simp) hc.symm
  | cons t₁ ts₁ ih =>
      cases l₂ with
      | nil =>
          exfalso
          rw [StrictDesc, List.pairwise_cons] at hs₁
          have hc := congr_arg (fun p : MvPolynomial σ R ↦ p.coeff t₁.1) heq
          rw [listToMvPoly_nil, coeff_zero_apply, listToMvPoly_cons, coeff_add_apply,
            MvPolynomial.coeff_monomial, listToMvPoly_coeff_eq_zero_of_gt m hs₁.1, add_zero] at hc
          simp only [↓reduceIte] at hc
          exact hz₁ t₁ (by simp) hc
      | cons t₂ ts₂ =>
          rw [StrictDesc, List.pairwise_cons] at hs₁ hs₂
          have hdeg : t₁.1 = t₂.1 := by
            rcases lt_trichotomy (m.toSyn t₁.1) (m.toSyn t₂.1) with hlt | heq_syn | hgt
            · exfalso
              have hc := congr_arg (fun p : MvPolynomial σ R ↦ p.coeff t₂.1) heq
              have h1 : (listToMvPoly (t₁ :: ts₁)).coeff t₂.1 = 0 := by
                apply listToMvPoly_coeff_eq_zero_of_gt m
                intro u hu
                simp only [List.mem_cons] at hu
                rcases hu with rfl | hu
                · exact hlt
                · exact lt_trans (hs₁.1 u hu) hlt
              rw [h1, listToMvPoly_cons, coeff_add_apply, MvPolynomial.coeff_monomial,
                listToMvPoly_coeff_eq_zero_of_gt m hs₂.1, add_zero] at hc
              simp only [↓reduceIte] at hc
              exact hz₂ t₂ (by simp) hc.symm
            · exact m.toSyn.injective heq_syn
            · exfalso
              have hc := congr_arg (fun p : MvPolynomial σ R ↦ p.coeff t₁.1) heq
              have h2 : (listToMvPoly (t₂ :: ts₂)).coeff t₁.1 = 0 := by
                apply listToMvPoly_coeff_eq_zero_of_gt m
                intro u hu
                simp only [List.mem_cons] at hu
                rcases hu with rfl | hu
                · exact hgt
                · exact lt_trans (hs₂.1 u hu) hgt
              rw [h2, listToMvPoly_cons, coeff_add_apply, MvPolynomial.coeff_monomial,
                listToMvPoly_coeff_eq_zero_of_gt m hs₁.1, add_zero] at hc
              simp only [↓reduceIte] at hc
              exact hz₁ t₁ (by simp) hc
          have hcoeff : t₁.2 = t₂.2 := by
            have hc := congr_arg (fun p : MvPolynomial σ R ↦ p.coeff t₁.1) heq
            rw [listToMvPoly_cons, listToMvPoly_cons, coeff_add_apply, coeff_add_apply,
              MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
              listToMvPoly_coeff_eq_zero_of_gt m hs₁.1,
              listToMvPoly_coeff_eq_zero_of_gt m (by simpa [← hdeg] using hs₂.1),
              add_zero, add_zero] at hc
            simpa [hdeg] using hc
          have ht : t₁ = t₂ := Prod.ext hdeg hcoeff
          have htail : listToMvPoly ts₁ = listToMvPoly ts₂ := by
            ext d
            by_cases hd : d = t₁.1
            · subst hd
              rw [listToMvPoly_coeff_eq_zero_of_gt m hs₁.1,
                listToMvPoly_coeff_eq_zero_of_gt m (by simpa [← hdeg] using hs₂.1)]
            · have hc := congr_arg (fun p : MvPolynomial σ R ↦ p.coeff d) heq
              rw [listToMvPoly_cons, listToMvPoly_cons, ht, coeff_add_apply, coeff_add_apply] at hc
              have hne : t₂.1 ≠ d := by rw [← hdeg]; exact Ne.symm hd
              rw [MvPolynomial.coeff_monomial] at hc
              simp only [hne, ↓reduceIte, zero_add] at hc
              exact hc
          rw [ht]
          exact congrArg (t₂ :: ·)
            (ih hs₁.2 (fun u hu ↦ hz₁ u (List.mem_cons_of_mem _ hu))
              hs₂.2 (fun u hu ↦ hz₂ u (List.mem_cons_of_mem _ hu)) htail)

end SparseCore

section MvSparsePolyStructure

variable {σ R : Type*}

/-- Canonical sparse multivariate polynomial over a monomial well-ordering `m : MonomialOrder σ`
and coefficient type `R`, storing nonzero terms in strictly descending monomial order
(Figure 2, `main.tex:172-175, 180`). -/
@[ext]
structure MvSparsePoly (m : MonomialOrder σ) (R : Type*) [Zero R] where
  /-- Strictly descending list of `(exponent, nonzero coefficient)` pairs. -/
  terms : List ((σ →₀ ℕ) × R)
  /-- Terms are strictly sorted in descending monomial order `m`. -/
  sorted : StrictDesc m terms
  /-- Every stored coefficient is nonzero. -/
  nonzero : AllNonzero terms

/-- Number of nonzero terms `#f` of a sparse polynomial (`main.tex:186`). -/
def MvSparsePoly.numTerms {m : MonomialOrder σ} [Zero R] (p : MvSparsePoly m R) : ℕ :=
  p.terms.length

/-- Semantic formula relating `numTerms` to the length of the stored term list. -/
theorem MvSparsePoly.numTerms_eq_length {m : MonomialOrder σ} [Zero R] (p : MvSparsePoly m R) :
    p.numTerms = p.terms.length := by
  simp [MvSparsePoly.numTerms]

/-- Semantic denotation of `p : MvSparsePoly m R` as an element of `MvPolynomial σ R`. -/
noncomputable def MvSparsePoly.toMvPoly {m : MonomialOrder σ} [CommSemiring R]
    (p : MvSparsePoly m R) : MvPolynomial σ R :=
  listToMvPoly p.terms

/-- Semantic relation between `p.toMvPoly` and `listToMvPoly p.terms`. -/
theorem MvSparsePoly.toMvPoly_eq_listToMvPoly {m : MonomialOrder σ} [CommSemiring R]
    (p : MvSparsePoly m R) : p.toMvPoly = listToMvPoly p.terms := by
  simp [MvSparsePoly.toMvPoly]

/-- Canonical uniqueness: `MvSparsePoly.toMvPoly` is injective. -/
theorem MvSparsePoly.toMvPoly_injective {m : MonomialOrder σ} [CommSemiring R] :
    Function.Injective (MvSparsePoly.toMvPoly (m := m) (R := R)) := by
  intro p q h
  exact MvSparsePoly.ext (strictDesc_allNonzero_eq_of_toMvPoly_eq m p.sorted p.nonzero
    q.sorted q.nonzero h)

/-- Zero sparse polynomial (`[]`). -/
def MvSparsePoly.zero (m : MonomialOrder σ) (R : Type*) [Zero R] : MvSparsePoly m R where
  terms := []
  sorted := List.Pairwise.nil
  nonzero := fun _ h ↦ nomatch h

/-- Single-term sparse polynomial `c · X^d`, collapsing to zero when `c = 0`. -/
def MvSparsePoly.single (m : MonomialOrder σ) [Zero R] [DecidableEq R]
    (d : σ →₀ ℕ) (c : R) : MvSparsePoly m R where
  terms := if c = 0 then [] else [(d, c)]
  sorted := by
    by_cases h : c = 0 <;> simp [h, StrictDesc]
  nonzero := by
    by_cases h : c = 0
    · intro t ht
      simp only [h, ↓reduceIte] at ht
      exact nomatch ht
    · intro t ht
      simp only [h, ↓reduceIte, List.mem_singleton] at ht
      subst ht
      exact h

/-- Constant sparse polynomial `C c`. -/
def MvSparsePoly.C (m : MonomialOrder σ) [Zero R] [DecidableEq R] (c : R) : MvSparsePoly m R :=
  MvSparsePoly.single m 0 c

/-- Multiplicative identity sparse polynomial `1`. -/
def MvSparsePoly.one (m : MonomialOrder σ) [Zero R] [One R] [DecidableEq R] :
    MvSparsePoly m R :=
  MvSparsePoly.C m 1

/-- Sparse polynomial addition via `addCore` (Figure 1 & Figure 3, `main.tex:129-140, 180`). -/
def MvSparsePoly.add {m : MonomialOrder σ} [AddZeroClass R] [DecidableEq R]
    (p q : MvSparsePoly m R) : MvSparsePoly m R where
  terms := addCore m p.terms q.terms
  sorted := addCore_strictDesc m p.terms q.terms p.sorted q.sorted
  nonzero := addCore_allNonzero m p.terms q.terms p.nonzero q.nonzero

/-- Sparse polynomial negation. -/
def MvSparsePoly.neg {m : MonomialOrder σ} [AddGroup R] (p : MvSparsePoly m R) :
    MvSparsePoly m R where
  terms := negCore p.terms
  sorted := negCore_strictDesc m p.sorted
  nonzero := negCore_allNonzero p.nonzero

/-- Naive sparse polynomial multiplication via `mulNaiveCore` (§3.2, `main.tex:181-182`). -/
noncomputable def MvSparsePoly.mulNaive {m : MonomialOrder σ} [Mul R] [AddZeroClass R]
    [DecidableEq R] (p q : MvSparsePoly m R) : MvSparsePoly m R where
  terms := mulNaiveCore m p.terms q.terms
  sorted := mulNaiveCore_strictDesc m p.terms q.terms q.sorted
  nonzero := mulNaiveCore_allNonzero m p.terms q.terms

@[simp]
theorem MvSparsePoly.terms_zero (m : MonomialOrder σ) (R : Type*) [Zero R] :
    (MvSparsePoly.zero m R).terms = [] := by
  simp [MvSparsePoly.zero]

@[simp]
theorem MvSparsePoly.numTerms_zero (m : MonomialOrder σ) (R : Type*) [Zero R] :
    (MvSparsePoly.zero m R).numTerms = 0 := by
  simp [MvSparsePoly.numTerms, MvSparsePoly.zero]

/-- Stored term list of `MvSparsePoly.single` for a nonzero coefficient. -/
theorem MvSparsePoly.terms_single_of_ne (m : MonomialOrder σ) [Zero R] [DecidableEq R]
    (d : σ →₀ ℕ) {c : R} (hc : c ≠ 0) :
    (MvSparsePoly.single m d c).terms = [(d, c)] := by
  simp [MvSparsePoly.single, hc]

/-- `MvSparsePoly.single` stores at most one term. -/
theorem MvSparsePoly.numTerms_single_le (m : MonomialOrder σ) [Zero R] [DecidableEq R]
    (d : σ →₀ ℕ) (c : R) :
    (MvSparsePoly.single m d c).numTerms ≤ 1 := by
  by_cases h : c = 0 <;> simp [MvSparsePoly.single, MvSparsePoly.numTerms, h]

@[simp]
theorem MvSparsePoly.toMvPoly_zero (m : MonomialOrder σ) [CommSemiring R] :
    (MvSparsePoly.zero m R).toMvPoly = 0 := by
  simp [MvSparsePoly.toMvPoly, MvSparsePoly.zero]

@[simp]
theorem MvSparsePoly.toMvPoly_single (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R]
    (d : σ →₀ ℕ) (c : R) :
    (MvSparsePoly.single m d c).toMvPoly = MvPolynomial.monomial d c := by
  by_cases h : c = 0
  · simp [MvSparsePoly.single, MvSparsePoly.toMvPoly, h]
  · simp [MvSparsePoly.single, MvSparsePoly.toMvPoly, h]

@[simp]
theorem MvSparsePoly.toMvPoly_C (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R] (c : R) :
    (MvSparsePoly.C m c).toMvPoly = MvPolynomial.C c := by
  rw [MvSparsePoly.C, MvSparsePoly.toMvPoly_single, MvPolynomial.monomial_zero']

@[simp]
theorem MvSparsePoly.toMvPoly_one (m : MonomialOrder σ) [CommSemiring R] [DecidableEq R] :
    (MvSparsePoly.one m (R := R)).toMvPoly = 1 := by
  rw [MvSparsePoly.one, MvSparsePoly.toMvPoly_C, map_one]

@[simp]
theorem MvSparsePoly.toMvPoly_add {m : MonomialOrder σ} [CommSemiring R] [DecidableEq R]
    (p q : MvSparsePoly m R) :
    (p.add q).toMvPoly = p.toMvPoly + q.toMvPoly :=
  addCore_toMvPoly m p.terms q.terms

@[simp]
theorem MvSparsePoly.toMvPoly_neg {m : MonomialOrder σ} [CommRing R] (p : MvSparsePoly m R) :
    p.neg.toMvPoly = -p.toMvPoly :=
  negCore_toMvPoly p.terms

@[simp]
theorem MvSparsePoly.toMvPoly_mulNaive {m : MonomialOrder σ} [CommSemiring R] [DecidableEq R]
    (p q : MvSparsePoly m R) :
    (p.mulNaive q).toMvPoly = p.toMvPoly * q.toMvPoly :=
  mulNaiveCore_toMvPoly m p.terms q.terms

/-- Construct the canonical `MvSparsePoly m R` representing any abstract `MvPolynomial σ R`
by sorting its finite support in descending `m`-order. -/
noncomputable def MvSparsePoly.ofMvPoly (m : MonomialOrder σ) [CommSemiring R]
    (f : MvPolynomial σ R) : MvSparsePoly m R := by
  classical
  let dualSupp : Finset (OrderDual m.syn) :=
    f.support.image (fun d ↦ OrderDual.toDual (m.toSyn d))
  let sortedDual : List (OrderDual m.syn) := dualSupp.sort (· ≤ ·)
  let supp : List (σ →₀ ℕ) := sortedDual.map (fun x ↦ m.toSyn.symm (OrderDual.ofDual x))
  refine
    { terms := supp.map fun d ↦ (d, f.coeff d)
      sorted := ?_
      nonzero := ?_ }
  · have hpw : sortedDual.Pairwise (· ≤ ·) := Finset.pairwise_sort dualSupp (· ≤ ·)
    have hnd : sortedDual.Nodup := Finset.sort_nodup dualSupp (· ≤ ·)
    rw [StrictDesc, List.pairwise_map, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_and_iff.mpr ⟨hpw, hnd⟩)
    intro x y _ _ ⟨hle, hne⟩
    simp only [AddEquiv.apply_symm_apply]
    have hle' : OrderDual.ofDual y ≤ OrderDual.ofDual x := hle
    exact lt_of_le_of_ne hle' (fun h ↦ hne (OrderDual.ofDual.injective h.symm))
  · intro t ht
    rcases List.mem_map.mp ht with ⟨d, hd, rfl⟩
    rcases List.mem_map.mp hd with ⟨x, hx, rfl⟩
    have hxmem : x ∈ dualSupp := (Finset.mem_sort (· ≤ ·)).mp hx
    rcases Finset.mem_image.mp hxmem with ⟨d₀, hd₀, rfl⟩
    simpa [OrderDual.ofDual_toDual, AddEquiv.symm_apply_apply] using
      MvPolynomial.mem_support_iff.mp hd₀

/-- Round-trip identity: `ofMvPoly` followed by `toMvPoly` recovers the original
`MvPolynomial`. -/
@[simp]
theorem MvSparsePoly.toMvPoly_ofMvPoly (m : MonomialOrder σ) [CommSemiring R]
    (f : MvPolynomial σ R) :
    (MvSparsePoly.ofMvPoly m f).toMvPoly = f := by
  classical
  let dualSupp : Finset (OrderDual m.syn) :=
    f.support.image (fun d ↦ OrderDual.toDual (m.toSyn d))
  let sortedDual : List (OrderDual m.syn) := dualSupp.sort (· ≤ ·)
  let supp : List (σ →₀ ℕ) := sortedDual.map (fun x ↦ m.toSyn.symm (OrderDual.ofDual x))
  have hnd_dual : sortedDual.Nodup := Finset.sort_nodup dualSupp (· ≤ ·)
  have hnd_supp : supp.Nodup := by
    refine List.Nodup.map ?_ hnd_dual
    intro x y h
    exact OrderDual.ofDual.injective (m.toSyn.symm.injective h)
  have htoFinset : supp.toFinset = f.support := by
    ext d
    simp only [supp, sortedDual, dualSupp, List.mem_toFinset, List.mem_map, Finset.mem_sort,
      Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨d₀, hd₀, rfl⟩, rfl⟩
      simpa using hd₀
    · intro hd
      exact ⟨OrderDual.toDual (m.toSyn d), ⟨d, hd, rfl⟩, by simp⟩
  have hsum : (MvSparsePoly.ofMvPoly m f).toMvPoly =
      ∑ d ∈ f.support, MvPolynomial.monomial d (f.coeff d) := by
    change ((supp.map fun d ↦ (d, f.coeff d)).map
      fun t ↦ MvPolynomial.monomial t.1 t.2).sum = _
    rw [List.map_map, ← htoFinset, List.sum_toFinset _ hnd_supp]
    rfl
  rw [hsum]
  exact (MvPolynomial.as_sum f).symm

/-- Round-trip identity: `toMvPoly` followed by `ofMvPoly` recovers the original
`MvSparsePoly`. -/
@[simp]
theorem MvSparsePoly.ofMvPoly_toMvPoly {m : MonomialOrder σ} [CommSemiring R]
    (p : MvSparsePoly m R) :
    MvSparsePoly.ofMvPoly m p.toMvPoly = p :=
  MvSparsePoly.toMvPoly_injective (MvSparsePoly.toMvPoly_ofMvPoly m p.toMvPoly)

/-- `Zero` instance on `MvSparsePoly m R`. -/
instance MvSparsePoly.instZero {m : MonomialOrder σ} [Zero R] : Zero (MvSparsePoly m R) :=
  ⟨MvSparsePoly.zero m R⟩

/-- `One` instance on `MvSparsePoly m R`. -/
instance MvSparsePoly.instOne {m : MonomialOrder σ} [Zero R] [One R] [DecidableEq R] :
    One (MvSparsePoly m R) :=
  ⟨MvSparsePoly.one m⟩

/-- `Add` instance on `MvSparsePoly m R` via Davenport's `addCore`. -/
instance MvSparsePoly.instAdd {m : MonomialOrder σ} [AddZeroClass R] [DecidableEq R] :
    Add (MvSparsePoly m R) :=
  ⟨MvSparsePoly.add⟩

/-- `Neg` instance on `MvSparsePoly m R`. -/
instance MvSparsePoly.instNeg {m : MonomialOrder σ} [AddGroup R] : Neg (MvSparsePoly m R) :=
  ⟨MvSparsePoly.neg⟩

/-- `Sub` instance on `MvSparsePoly m R`. -/
instance MvSparsePoly.instSub {m : MonomialOrder σ} [AddGroup R] [DecidableEq R] :
    Sub (MvSparsePoly m R) :=
  ⟨fun p q ↦ p.add q.neg⟩

/-- `Mul` instance on `MvSparsePoly m R` via `mulNaive`. -/
noncomputable instance MvSparsePoly.instMul {m : MonomialOrder σ} [Mul R] [AddZeroClass R]
    [DecidableEq R] : Mul (MvSparsePoly m R) :=
  ⟨MvSparsePoly.mulNaive⟩

/-- `CommRing` instance on `MvSparsePoly m R` backed by `addCore`, `negCore`, and
`mulNaiveCore` (§3.1–3.2, `main.tex:125-182`). -/
noncomputable instance MvSparsePoly.instCommRing {m : MonomialOrder σ} [CommRing R]
    [DecidableEq R] : CommRing (MvSparsePoly m R) where
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  sub_eq_add_neg _ _ := rfl
  add_assoc a b c := MvSparsePoly.toMvPoly_injective (by
    change ((a.add b).add c).toMvPoly = (a.add (b.add c)).toMvPoly
    simp only [MvSparsePoly.toMvPoly_add]; ring)
  zero_add a := MvSparsePoly.toMvPoly_injective (by
    change ((MvSparsePoly.zero m R).add a).toMvPoly = a.toMvPoly
    simp only [MvSparsePoly.toMvPoly_add, MvSparsePoly.toMvPoly_zero, zero_add])
  add_zero a := MvSparsePoly.toMvPoly_injective (by
    change (a.add (MvSparsePoly.zero m R)).toMvPoly = a.toMvPoly
    simp only [MvSparsePoly.toMvPoly_add, MvSparsePoly.toMvPoly_zero, add_zero])
  add_comm a b := MvSparsePoly.toMvPoly_injective (by
    change (a.add b).toMvPoly = (b.add a).toMvPoly
    simp only [MvSparsePoly.toMvPoly_add]; ring)
  neg_add_cancel a := MvSparsePoly.toMvPoly_injective (by
    change (a.neg.add a).toMvPoly = (MvSparsePoly.zero m R).toMvPoly
    simp only [MvSparsePoly.toMvPoly_add, MvSparsePoly.toMvPoly_neg, MvSparsePoly.toMvPoly_zero,
      neg_add_cancel])
  mul_assoc a b c := MvSparsePoly.toMvPoly_injective (by
    change ((a.mulNaive b).mulNaive c).toMvPoly = (a.mulNaive (b.mulNaive c)).toMvPoly
    simp only [MvSparsePoly.toMvPoly_mulNaive]; ring)
  one_mul a := MvSparsePoly.toMvPoly_injective (by
    change ((MvSparsePoly.one m).mulNaive a).toMvPoly = a.toMvPoly
    simp only [MvSparsePoly.toMvPoly_mulNaive, MvSparsePoly.toMvPoly_one, one_mul])
  mul_one a := MvSparsePoly.toMvPoly_injective (by
    change (a.mulNaive (MvSparsePoly.one m)).toMvPoly = a.toMvPoly
    simp only [MvSparsePoly.toMvPoly_mulNaive, MvSparsePoly.toMvPoly_one, mul_one])
  mul_comm a b := MvSparsePoly.toMvPoly_injective (by
    change (a.mulNaive b).toMvPoly = (b.mulNaive a).toMvPoly
    simp only [MvSparsePoly.toMvPoly_mulNaive]; ring)
  left_distrib a b c := MvSparsePoly.toMvPoly_injective (by
    change (a.mulNaive (b.add c)).toMvPoly = ((a.mulNaive b).add (a.mulNaive c)).toMvPoly
    simp only [MvSparsePoly.toMvPoly_mulNaive, MvSparsePoly.toMvPoly_add]; ring)
  right_distrib a b c := MvSparsePoly.toMvPoly_injective (by
    change ((a.add b).mulNaive c).toMvPoly = ((a.mulNaive c).add (b.mulNaive c)).toMvPoly
    simp only [MvSparsePoly.toMvPoly_mulNaive, MvSparsePoly.toMvPoly_add]; ring)
  zero_mul a := MvSparsePoly.toMvPoly_injective (by
    change ((MvSparsePoly.zero m R).mulNaive a).toMvPoly = (MvSparsePoly.zero m R).toMvPoly
    simp only [MvSparsePoly.toMvPoly_mulNaive, MvSparsePoly.toMvPoly_zero, zero_mul])
  mul_zero a := MvSparsePoly.toMvPoly_injective (by
    change (a.mulNaive (MvSparsePoly.zero m R)).toMvPoly = (MvSparsePoly.zero m R).toMvPoly
    simp only [MvSparsePoly.toMvPoly_mulNaive, MvSparsePoly.toMvPoly_zero, mul_zero])

/-- Canonical ring isomorphism `MvSparsePoly m R ≃+* MvPolynomial σ R` establishing exact
faithfulness of Davenport's computational sparse polynomial ring (§3.1–3.2,
`main.tex:125-182`). -/
noncomputable def MvSparsePoly.ringEquivMvPolynomial (m : MonomialOrder σ)
    [CommRing R] [DecidableEq R] :
    MvSparsePoly m R ≃+* MvPolynomial σ R where
  toFun := MvSparsePoly.toMvPoly
  invFun := MvSparsePoly.ofMvPoly m
  left_inv := MvSparsePoly.ofMvPoly_toMvPoly
  right_inv := MvSparsePoly.toMvPoly_ofMvPoly m
  map_mul' p q := MvSparsePoly.toMvPoly_mulNaive p q
  map_add' p q := MvSparsePoly.toMvPoly_add p q

/-- Ring homomorphism evaluation on sums of `MvSparsePoly m R`. -/
theorem MvSparsePoly.toMvPoly_finset_sum {ι : Type*} {m : MonomialOrder σ} [CommRing R]
    [DecidableEq R] (s : Finset ι) (f : ι → MvSparsePoly m R) :
    (∑ i ∈ s, f i).toMvPoly = ∑ i ∈ s, (f i).toMvPoly :=
  map_sum (MvSparsePoly.ringEquivMvPolynomial m (R := R)).toRingHom f s

/-- The number of terms `#f` of a sparse polynomial equals the cardinality of the support of
its denoted `MvPolynomial` (`main.tex:186`). -/
theorem MvSparsePoly.numTerms_eq_card_support {m : MonomialOrder σ} [CommSemiring R]
    (p : MvSparsePoly m R) :
    p.numTerms = p.toMvPoly.support.card := by
  classical
  have heq : p = MvSparsePoly.ofMvPoly m p.toMvPoly := (MvSparsePoly.ofMvPoly_toMvPoly p).symm
  conv_lhs => rw [heq]
  simp only [MvSparsePoly.numTerms, MvSparsePoly.ofMvPoly, List.length_map]
  rw [Finset.length_sort]
  exact Finset.card_image_of_injective _
    (fun a b h ↦ m.toSyn.injective (OrderDual.toDual.injective h))

/-- Sparse vs dense representation size contrast for `x^N + 1` (`N ≥ 1`) over any nontrivial
commutative ring: the canonical sparse representation has exactly `2` terms, whereas any
dense representation requires at least `N + 1` entries (§2.1, `main.tex:90`). -/
theorem sparse_vs_dense_large_degree {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R]
    (N : ℕ) (hN : 1 ≤ N) :
    let m := MonomialOrder.lex (σ := Fin 1)
    let p : MvSparsePoly m R :=
      (MvSparsePoly.single m (Finsupp.single 0 N) (1 : R)) + (MvSparsePoly.single m 0 (1 : R))
    p.numTerms = 2 ∧
    ∀ d : DensePoly R, d.toPoly = Polynomial.X ^ N + 1 → N + 1 ≤ d.coeffs.length := by
  intro m p
  have hlt : (0 : m.syn) < m.toSyn (Finsupp.single 0 N) := by
    rw [← map_zero m.toSyn]
    exact (MonomialOrder.lex_lt_iff_of_unique).mpr
      (by simpa [Finsupp.single_eq_same] using (by omega : 0 < N))
  have hnlt : ¬ m.toSyn (Finsupp.single 0 N) < (0 : m.syn) := not_lt_of_gt hlt
  have h1ne0 : (1 : R) ≠ 0 := one_ne_zero
  have hp_terms : p.terms = [(Finsupp.single 0 N, (1 : R)), (0, 1)] := by
    change addCore m (MvSparsePoly.single m (Finsupp.single 0 N) (1 : R)).terms
      (MvSparsePoly.single m 0 (1 : R)).terms = _
    simp only [MvSparsePoly.single, h1ne0, ↓reduceIte, addCore, map_zero, hnlt, hlt]
  refine ⟨by simp [MvSparsePoly.numTerms, hp_terms], ?_⟩
  intro d hd
  have hne : d.toPoly ≠ 0 := by
    intro h0
    rw [hd] at h0
    have hc := congr_arg (fun q : Polynomial R ↦ q.coeff N) h0
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      Polynomial.coeff_zero] at hc
    have hN0 : N ≠ 0 := by omega
    simp only [↓reduceIte, hN0, add_zero] at hc
    exact one_ne_zero hc
  have hdeg : d.toPoly.natDegree = N := by
    rw [hd]
    have hlt1 : (1 : Polynomial R).natDegree < (Polynomial.X ^ N : Polynomial R).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt1, Polynomial.natDegree_X_pow]
  have hle := densePoly_size_ge_natDegree_add_one d hne
  rwa [hdeg] at hle

/-- Specialization of `sparse_vs_dense_large_degree` to Davenport's `x^{1000000000} + 1`
example (§2.1, `main.tex:90`). -/
theorem sparse_vs_dense_billion {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R] :
    let m := MonomialOrder.lex (σ := Fin 1)
    let p : MvSparsePoly m R :=
      (MvSparsePoly.single m (Finsupp.single 0 1000000000) (1 : R)) +
        (MvSparsePoly.single m 0 (1 : R))
    p.numTerms = 2 ∧
    ∀ d : DensePoly R, d.toPoly = Polynomial.X ^ 1000000000 + 1 →
      1000000001 ≤ d.coeffs.length :=
  sparse_vs_dense_large_degree 1000000000 (by omega)

end MvSparsePolyStructure

section RecursiveRepresentations

/-- Dense-in-variables recursive multivariate polynomial representation over `n` variables
`R[x_{n-1}]⋯[x_0]`: ground scalars at `n = 0`, and sparse lists of `(degree, recursive coeff)`
pairs at `n + 1` (§3, `main.tex:107-116`, equations (1)–(2)). -/
@[expose]
def RecursiveDensePoly (R : Type*) : ℕ → Type _
  | 0 => R
  | n + 1 => List (ℕ × RecursiveDensePoly R n)

/-- Semantic denotation of `RecursiveDensePoly R n` into `MvPolynomial (Fin n) R`. -/
noncomputable def RecursiveDensePoly.toMvPoly {R : Type*} [CommSemiring R] :
    {n : ℕ} → RecursiveDensePoly R n → MvPolynomial (Fin n) R
  | 0, r => MvPolynomial.C r
  | n + 1, terms =>
      (terms.map fun t ↦
        MvPolynomial.rename Fin.succ (RecursiveDensePoly.toMvPoly (n := n) t.2) *
          (MvPolynomial.X 0) ^ t.1).sum

/-- Sparse-in-variables recursive multivariate polynomial representation over `Fin n`, tagging
each non-constant node with its main variable (§3, `main.tex:118-119`, equation (3)). -/
inductive RecursiveSparsePoly (n : ℕ) (R : Type*)
  /-- Ground-ring constant. -/
  | const (r : R) : RecursiveSparsePoly n R
  /-- Univariate sparse polynomial in main variable `v` with recursive coefficients. -/
  | node (v : Fin n) (terms : List (ℕ × RecursiveSparsePoly n R)) : RecursiveSparsePoly n R

/-- Well-formedness of a sparse-in-variables recursive polynomial with respect to a strict
variable hierarchy (`0 < 1 < … < n - 1`): every child node inside a polynomial of main
variable `v` must have main variable strictly greater than `v` (preventing circular nesting
of `y` inside `x` inside `y`, §3, `main.tex:119`). -/
def RecursiveSparsePoly.WellFormedBelow {n : ℕ} {R : Type*} :
    Option (Fin n) → RecursiveSparsePoly n R → Prop
  | _, .const _ => True
  | bound, .node v terms =>
      let rec wfList : List (ℕ × RecursiveSparsePoly n R) → Prop
        | [] => True
        | (_, c) :: rest =>
            RecursiveSparsePoly.WellFormedBelow (some v) c ∧ wfList rest
      (match bound with | none => True | some b => b < v) ∧
      terms.Pairwise (fun t₁ t₂ ↦ t₂.1 < t₁.1) ∧
      wfList terms

/-- Semantic denotation of `RecursiveSparsePoly n R` into `MvPolynomial (Fin n) R`. -/
noncomputable def RecursiveSparsePoly.toMvPoly {n : ℕ} {R : Type*} [CommSemiring R] :
    RecursiveSparsePoly n R → MvPolynomial (Fin n) R
  | .const r => MvPolynomial.C r
  | .node v terms =>
      let rec sumTerms : List (ℕ × RecursiveSparsePoly n R) → MvPolynomial (Fin n) R
        | [] => 0
        | (d, c) :: rest =>
            RecursiveSparsePoly.toMvPoly c * (MvPolynomial.X v) ^ d + sumTerms rest
      sumTerms terms

/-- Verification of Davenport's equation (1) (`main.tex:109`): the recursive representation of
`z^2 (y^2 + 2) + (3 y + 4) ∈ R[y][z]` (with `X 0 = z`, `X 1 = y`) denotes the exact
multivariate polynomial. -/
theorem recursive_eq1_denotes {R : Type*} [CommRing R] :
    let p : RecursiveDensePoly R 2 :=
      [(2, [(2, (1 : R)), (0, (2 : R))]), (0, [(1, (3 : R)), (0, (4 : R))])]
    RecursiveDensePoly.toMvPoly (n := 2) p =
      (MvPolynomial.X 0) ^ 2 * ((MvPolynomial.X 1) ^ 2 + MvPolynomial.C 2) +
      (MvPolynomial.C 3 * MvPolynomial.X 1 + MvPolynomial.C 4) := by
  simp only [RecursiveDensePoly.toMvPoly, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    map_add, map_mul, map_pow, map_one, MvPolynomial.rename_C, MvPolynomial.rename_X, pow_zero,
    pow_one, mul_one, one_mul, add_zero]
  change (MvPolynomial.X 1 ^ 2 + MvPolynomial.C 2) * MvPolynomial.X 0 ^ 2 +
    (MvPolynomial.C 3 * MvPolynomial.X 1 + MvPolynomial.C 4) = _
  ring

/-- Verification of Davenport's equations (2) and (3) (`main.tex:114, 118`): both the
dense-in-variables and well-formed sparse-in-variables recursive representations of
`z^2 (y^2 + 2) + (3 x + 4) ∈ R[x][y][z]` (with `X 0 = z`, `X 1 = y`, `X 2 = x`) are
well-formed and denote the identical `MvPolynomial (Fin 3) R`. -/
theorem recursive_eq2_eq3_agree {R : Type*} [CommRing R] :
    let pDense : RecursiveDensePoly R 3 :=
      [
        (2, [(2, [(0, (1 : R))]), (0, [(0, (2 : R))])]),
        (0, [(0, [(1, (3 : R)), (0, (4 : R))])])
      ]
    let pSparse : RecursiveSparsePoly 3 R :=
      .node 0 [
        (2, .node 1 [(2, .const 1), (0, .const 2)]),
        (0, .node 2 [(1, .const 3), (0, .const 4)])
      ]
    pSparse.WellFormedBelow none ∧
    RecursiveDensePoly.toMvPoly (n := 3) pDense = pSparse.toMvPoly ∧
    pSparse.toMvPoly =
      (MvPolynomial.X 0) ^ 2 * ((MvPolynomial.X 1) ^ 2 + MvPolynomial.C 2) +
      (MvPolynomial.C 3 * MvPolynomial.X 2 + MvPolynomial.C 4) := by
  intro pDense pSparse
  refine ⟨?_, ?_, ?_⟩
  · simp [pSparse, RecursiveSparsePoly.WellFormedBelow, RecursiveSparsePoly.WellFormedBelow.wfList]
  · simp only [pDense, pSparse, RecursiveDensePoly.toMvPoly, RecursiveSparsePoly.toMvPoly,
      RecursiveSparsePoly.toMvPoly.sumTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, map_add, map_mul, map_pow, map_one, MvPolynomial.rename_C,
      MvPolynomial.rename_X, pow_zero, pow_one, mul_one, one_mul, add_zero]
    rfl
  · simp only [pSparse, RecursiveSparsePoly.toMvPoly, RecursiveSparsePoly.toMvPoly.sumTerms,
      map_one, pow_zero, pow_one, mul_one, one_mul, add_zero]
    ring

end RecursiveRepresentations

end Papers.arxiv_2408_04564
