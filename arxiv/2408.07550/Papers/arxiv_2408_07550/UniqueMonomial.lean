module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawe{\l} Pielasa, Matou\v{s}
   \v{S}afr\'anek, Anatoli Shatsila, "Exact values of generic subrank", arXiv:2408.07550 (v1),
   https://arxiv.org/abs/2408.07550v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Unique Row Monomials and Generic Full Row Rank

Formalizes symbolic matrices with entries in `Option α`, the inductive variable crossing-out
procedure defining unique row monomials, the full-row-rank minor criterion over any infinite
field, and the `4 × 4` worked example from Pielasa, Šafránek, and Shatsila.

## Main declarations

- `Arxiv240807550.NoRepeatInRowCol`, `Arxiv240807550.evalMatrix`, `Arxiv240807550.polyMatrix`:
  no-repeat row/column property, valuation, and multivariate polynomial lift.
- `Arxiv240807550.crossOutStep`, `Arxiv240807550.activeState`, `Arxiv240807550.activeRows`,
  `Arxiv240807550.activeCols`, `Arxiv240807550.stepOccCount`: inductive submatrices and active
  occurrence counts along a variable ordering.
- `Arxiv240807550.HasUniqueRowMonomial`, `Arxiv240807550.CrossOutWitness`: unique row monomial
  predicate and step-by-step greedy crossing witness.
- `Arxiv240807550.exists_submatrix_det_coeff_eq_one_of_hasUniqueRowMonomial`,
  `Arxiv240807550.exists_submatrix_det_ne_zero_of_hasUniqueRowMonomial`,
  `Arxiv240807550.rank_evalMatrix_eq_of_hasUniqueRowMonomial`: unit-coefficient minor, nonzero
  minor determinant over nontrivial commutative rings, and Zariski-open full row rank locus.
- `Arxiv240807550.crossOutExampleMatrix`, `Arxiv240807550.noRepeatInRowCol_crossOutExampleMatrix`,
  `Arxiv240807550.hasUniqueRowMonomial_crossOutExampleMatrix`,
  `Arxiv240807550.rank_evalMatrix_crossOutExampleMatrix`: `4 × 4` example (`a₁² a₂ a₃`, rank `4`).

## Source correspondence

- `Example \ref{cross-out}` (`Generic_subrank.tex`, lines 300–336): `crossOutExampleMatrix` and
  its no-repeat, unique-monomial (`![2, 1, 1, 0]`), and rank-`4` theorems.
- `Definition \ref{unique}` (`Generic_subrank.tex`, lines 340–343): `NoRepeatInRowCol`,
  `crossOutStep`, `activeRows`, `activeCols`, `stepOccCount`, `HasUniqueRowMonomial`.
- `Lemma \ref{unique-enough}` (`Generic_subrank.tex`, lines 348–354):
  `exists_submatrix_det_coeff_eq_one_of_hasUniqueRowMonomial`,
  `rank_evalMatrix_eq_of_hasUniqueRowMonomial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Arxiv240807550

section SymbolicMatrix

variable {ι κ α : Type*}

/-- Predicate asserting that no variable occurs more than once in any row or in any column of a
symbolic matrix `M₀ : Matrix ι κ (Option α)` (`none` represents zero). -/
def NoRepeatInRowCol (M₀ : Matrix ι κ (Option α)) : Prop :=
  (∀ i j₁ j₂ a, M₀ i j₁ = some a → M₀ i j₂ = some a → j₁ = j₂) ∧
    (∀ i₁ i₂ j a, M₀ i₁ j = some a → M₀ i₂ j = some a → i₁ = i₂)

theorem noRepeatInRowCol_iff (M₀ : Matrix ι κ (Option α)) :
    NoRepeatInRowCol M₀ ↔
      (∀ i j₁ j₂ a, M₀ i j₁ = some a → M₀ i j₂ = some a → j₁ = j₂) ∧
      (∀ i₁ i₂ j a, M₀ i₁ j = some a → M₀ i₂ j = some a → i₁ = i₂) :=
  Iff.rfl

theorem NoRepeatInRowCol.col_eq {M₀ : Matrix ι κ (Option α)} (h : NoRepeatInRowCol M₀)
    {i : ι} {j₁ j₂ : κ} {a : α} (h₁ : M₀ i j₁ = some a) (h₂ : M₀ i j₂ = some a) : j₁ = j₂ :=
  h.1 i j₁ j₂ a h₁ h₂

theorem NoRepeatInRowCol.row_eq {M₀ : Matrix ι κ (Option α)} (h : NoRepeatInRowCol M₀)
    {i₁ i₂ : ι} {j : κ} {a : α} (h₁ : M₀ i₁ j = some a) (h₂ : M₀ i₂ j = some a) : i₁ = i₂ :=
  h.2 i₁ i₂ j a h₁ h₂

/-- Evaluates a symbolic matrix `M₀` at `val : α → K`, sending `none` to `0`. -/
def evalMatrix (K : Type*) [Zero K] (M₀ : Matrix ι κ (Option α)) (val : α → K) : Matrix ι κ K :=
  Matrix.of fun i j ↦ Option.elim (M₀ i j) 0 val

theorem evalMatrix_def (K : Type*) [Zero K] (M₀ : Matrix ι κ (Option α)) (val : α → K) :
    evalMatrix K M₀ val = Matrix.of fun i j ↦ Option.elim (M₀ i j) 0 val := rfl

@[simp, grind =]
theorem evalMatrix_apply (K : Type*) [Zero K] (M₀ : Matrix ι κ (Option α)) (val : α → K)
    (i : ι) (j : κ) : evalMatrix K M₀ val i j = Option.elim (M₀ i j) 0 val := rfl

theorem evalMatrix_eq_zero_of_eq_none (K : Type*) [Zero K] {M₀ : Matrix ι κ (Option α)}
    (val : α → K) {i : ι} {j : κ} (h : M₀ i j = none) : evalMatrix K M₀ val i j = 0 := by
  simp [h]

theorem evalMatrix_eq_val_of_eq_some (K : Type*) [Zero K] {M₀ : Matrix ι κ (Option α)}
    (val : α → K) {i : ι} {j : κ} {a : α} (h : M₀ i j = some a) :
    evalMatrix K M₀ val i j = val a := by simp [h]

/-- Lifts a symbolic matrix `M₀` to `Matrix ι κ (MvPolynomial α R)`, sending `some a` to `X a`. -/
noncomputable def polyMatrix (R : Type*) [CommSemiring R] (M₀ : Matrix ι κ (Option α)) :
    Matrix ι κ (MvPolynomial α R) :=
  evalMatrix (MvPolynomial α R) M₀ MvPolynomial.X

theorem polyMatrix_def (R : Type*) [CommSemiring R] (M₀ : Matrix ι κ (Option α)) :
    polyMatrix R M₀ = evalMatrix (MvPolynomial α R) M₀ MvPolynomial.X := rfl

@[simp, grind =]
theorem polyMatrix_apply (R : Type*) [CommSemiring R] (M₀ : Matrix ι κ (Option α))
    (i : ι) (j : κ) : polyMatrix R M₀ i j = Option.elim (M₀ i j) 0 MvPolynomial.X := rfl

theorem map_polyMatrix_eval (K : Type*) [CommSemiring K] (M₀ : Matrix ι κ (Option α))
    (val : α → K) : (polyMatrix K M₀).map (MvPolynomial.eval val) = evalMatrix K M₀ val := by
  ext i j; cases h : M₀ i j <;> simp [h]

theorem map_polyMatrix_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (M₀ : Matrix ι κ (Option α)) :
    (polyMatrix R M₀).map (MvPolynomial.map f) = polyMatrix S M₀ := by
  ext i j; cases h : M₀ i j <;> simp [h]

theorem noRepeatInRowCol_none (ι κ α : Type*) :
    NoRepeatInRowCol (Matrix.of (fun (_ : ι) (_ : κ) ↦ (none : Option α))) :=
  ⟨fun _ _ _ _ h ↦ by simp at h, fun _ _ _ _ h ↦ by simp at h⟩

theorem not_noRepeatInRowCol_const :
    ¬ NoRepeatInRowCol (Matrix.of (fun (_ : Fin 2) (_ : Fin 2) ↦ some (0 : Fin 1))) := by
  intro h; exact absurd (h.col_eq (i := 0) (j₁ := 0) (j₂ := 1) (a := 0) rfl rfl) (by decide)

end SymbolicMatrix

section CrossingOut

variable {ι κ α : Type*}

/-- One crossing-out step for variable `a`: removes all active rows and columns containing `a`
within the active submatrix `state.1 × state.2`. -/
def crossOutStep [DecidableEq α] (M₀ : Matrix ι κ (Option α))
    (state : Finset ι × Finset κ) (a : α) : Finset ι × Finset κ :=
  (state.1.filter fun i ↦ (state.2.filter fun j ↦ M₀ i j = some a).card = 0,
   state.2.filter fun j ↦ (state.1.filter fun i ↦ M₀ i j = some a).card = 0)

theorem crossOutStep_def [DecidableEq α] (M₀ : Matrix ι κ (Option α)) (state : Finset ι × Finset κ)
    (a : α) : crossOutStep M₀ state a =
      (state.1.filter fun i ↦ (state.2.filter fun j ↦ M₀ i j = some a).card = 0,
       state.2.filter fun j ↦ (state.1.filter fun i ↦ M₀ i j = some a).card = 0) := rfl

@[simp, grind =]
theorem fst_crossOutStep [DecidableEq α] (M₀ : Matrix ι κ (Option α)) (state : Finset ι × Finset κ)
    (a : α) : (crossOutStep M₀ state a).1 =
      state.1.filter fun i ↦ (state.2.filter fun j ↦ M₀ i j = some a).card = 0 := rfl

@[simp, grind =]
theorem snd_crossOutStep [DecidableEq α] (M₀ : Matrix ι κ (Option α)) (state : Finset ι × Finset κ)
    (a : α) : (crossOutStep M₀ state a).2 =
      state.2.filter fun j ↦ (state.1.filter fun i ↦ M₀ i j = some a).card = 0 := rfl

theorem mem_fst_crossOutStep_iff [DecidableEq α] (M₀ : Matrix ι κ (Option α))
    (state : Finset ι × Finset κ) (a : α) (i : ι) :
    i ∈ (crossOutStep M₀ state a).1 ↔ i ∈ state.1 ∧ ∀ j ∈ state.2, M₀ i j ≠ some a := by
  simp [crossOutStep, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem mem_snd_crossOutStep_iff [DecidableEq α] (M₀ : Matrix ι κ (Option α))
    (state : Finset ι × Finset κ) (a : α) (j : κ) :
    j ∈ (crossOutStep M₀ state a).2 ↔ j ∈ state.2 ∧ ∀ i ∈ state.1, M₀ i j ≠ some a := by
  simp [crossOutStep, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem fst_crossOutStep_subset [DecidableEq α] (M₀ : Matrix ι κ (Option α))
    (state : Finset ι × Finset κ) (a : α) : (crossOutStep M₀ state a).1 ⊆ state.1 :=
  Finset.filter_subset _ _

theorem snd_crossOutStep_subset [DecidableEq α] (M₀ : Matrix ι κ (Option α))
    (state : Finset ι × Finset κ) (a : α) : (crossOutStep M₀ state a).2 ⊆ state.2 :=
  Finset.filter_subset _ _

/-- Active `(rows, cols)` remaining after crossing out the first `k` variables of `ord`. -/
def activeState [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) (k : ℕ) : Finset ι × Finset κ :=
  (ord.take k).foldl (crossOutStep M₀) (Finset.univ, Finset.univ)

theorem activeState_def [Fintype ι] [Fintype κ] [DecidableEq α] (M₀ : Matrix ι κ (Option α))
    (ord : List α) (k : ℕ) :
    activeState M₀ ord k = (ord.take k).foldl (crossOutStep M₀) (Finset.univ, Finset.univ) := rfl

@[simp]
theorem activeState_zero [Fintype ι] [Fintype κ] [DecidableEq α] (M₀ : Matrix ι κ (Option α))
    (ord : List α) : activeState M₀ ord 0 = (Finset.univ, Finset.univ) := rfl

theorem activeState_succ [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) {k : ℕ} (hk : k < ord.length) :
    activeState M₀ ord (k + 1) = crossOutStep M₀ (activeState M₀ ord k) ord[k] := by
  simp only [activeState, List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- Active rows remaining after `k` crossing-out steps along `ord`. -/
def activeRows [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) (k : ℕ) : Finset ι := (activeState M₀ ord k).1

/-- Active columns remaining after `k` crossing-out steps along `ord`. -/
def activeCols [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) (k : ℕ) : Finset κ := (activeState M₀ ord k).2

theorem activeRows_succ [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) {k : ℕ} (hk : k < ord.length) :
    activeRows M₀ ord (k + 1) = (crossOutStep M₀ (activeState M₀ ord k) ord[k]).1 := by
  simp [activeRows, activeState_succ M₀ ord hk]

theorem activeCols_succ [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) {k : ℕ} (hk : k < ord.length) :
    activeCols M₀ ord (k + 1) = (crossOutStep M₀ (activeState M₀ ord k) ord[k]).2 := by
  simp [activeCols, activeState_succ M₀ ord hk]

theorem activeRows_antitone_le [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) {k₁ k₂ : ℕ}
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ ord.length) :
    activeRows M₀ ord k₂ ⊆ activeRows M₀ ord k₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
  induction d with
  | zero => exact Finset.Subset.rfl
  | succ d ih =>
    have hlt : k₁ + d < ord.length := by omega
    exact Finset.Subset.trans
      (by rw [← Nat.add_assoc, activeRows_succ M₀ ord hlt]; exact fst_crossOutStep_subset _ _ _)
      (ih (by omega) (by omega))

theorem activeCols_antitone_le [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) {k₁ k₂ : ℕ}
    (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ ord.length) :
    activeCols M₀ ord k₂ ⊆ activeCols M₀ ord k₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
  induction d with
  | zero => exact Finset.Subset.rfl
  | succ d ih =>
    have hlt : k₁ + d < ord.length := by omega
    exact Finset.Subset.trans
      (by rw [← Nat.add_assoc, activeCols_succ M₀ ord hlt]; exact snd_crossOutStep_subset _ _ _)
      (ih (by omega) (by omega))

/-- Set of active matrix positions `(i, j) ∈ state.1 ×ˢ state.2` containing variable `a`. -/
def occSet [DecidableEq α] (M₀ : Matrix ι κ (Option α))
    (state : Finset ι × Finset κ) (a : α) : Finset (ι × κ) :=
  (state.1 ×ˢ state.2).filter fun p ↦ M₀ p.1 p.2 = some a

/-- Number of occurrences of variable `a` in the active submatrix `state.1 × state.2`. -/
def occCount [DecidableEq α] (M₀ : Matrix ι κ (Option α))
    (state : Finset ι × Finset κ) (a : α) : ℕ :=
  (occSet M₀ state a).card

@[simp]
theorem mem_occSet_iff [DecidableEq α] (M₀ : Matrix ι κ (Option α))
    (state : Finset ι × Finset κ) (a : α) (p : ι × κ) :
    p ∈ occSet M₀ state a ↔ p.1 ∈ state.1 ∧ p.2 ∈ state.2 ∧ M₀ p.1 p.2 = some a := by
  simp [occSet, and_assoc]

/-- Number of occurrences of `ord[k]` in the active submatrix just before step `k`. -/
def stepOccCount [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) (k : ℕ) : ℕ :=
  match ord[k]? with
  | none => 0
  | some a => occCount M₀ (activeState M₀ ord k) a

theorem stepOccCount_of_lt [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) {k : ℕ} (hk : k < ord.length) :
    stepOccCount M₀ ord k = occCount M₀ (activeState M₀ ord k) ord[k] := by
  simp [stepOccCount, List.getElem?_eq_getElem hk]

/-- A monomial exponent vector `p : α → ℕ` is a unique row monomial of `M₀` if there is a
duplicate-free ordering `ord` of variables such that `∑ a, p a = Fintype.card ι`, `p` vanishes
outside `ord`, at each step `k < ord.length` variable `ord[k]` occurs `p ord[k]` times in the
remaining active submatrix, and all rows are crossed out at the end. -/
def HasUniqueRowMonomial [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (p : α → ℕ) : Prop :=
  ∃ ord : List α, ord.Nodup ∧ (∑ a : α, p a = Fintype.card ι) ∧ (∀ a ∉ ord, p a = 0) ∧
    (∀ (k : ℕ) (hk : k < ord.length), stepOccCount M₀ ord k = p ord[k]) ∧
    activeRows M₀ ord ord.length = ∅

theorem hasUniqueRowMonomial_iff [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (p : α → ℕ) :
    HasUniqueRowMonomial M₀ p ↔
      ∃ ord : List α, ord.Nodup ∧ (∑ a : α, p a = Fintype.card ι) ∧ (∀ a ∉ ord, p a = 0) ∧
        (∀ (k : ℕ) (hk : k < ord.length), stepOccCount M₀ ord k = p ord[k]) ∧
        activeRows M₀ ord ord.length = ∅ := Iff.rfl

/-- Inductive step-by-step greedy crossing predicate: starting from active submatrix `state`,
crossing out all active occurrences of each variable in `ord` in turn leaves no active rows, and
records the multiplicity function `p`. -/
inductive CrossOutWitness [DecidableEq α] (M₀ : Matrix ι κ (Option α)) :
    Finset ι × Finset κ → List α → (α → ℕ) → Prop
  | nil {C : Finset κ} : CrossOutWitness M₀ (∅, C) [] (fun _ ↦ 0)
  | cons {R : Finset ι} {C : Finset κ} {a : α} {ord : List α} {p : α → ℕ}
      (ha : a ∉ ord)
      (hrest : CrossOutWitness M₀ (crossOutStep M₀ (R, C) a) ord p) :
      CrossOutWitness M₀ (R, C) (a :: ord) (Function.update p a (occCount M₀ (R, C) a))

/-- Computes the exponent vector `a ↦ occCount` recorded when crossing out variables in `ord`
sequentially starting from `state`. -/
def crossOutExponents [DecidableEq α] (M₀ : Matrix ι κ (Option α)) :
    Finset ι × Finset κ → List α → (α → ℕ)
  | _, [] => fun _ ↦ 0
  | state, a :: ord =>
    Function.update (crossOutExponents M₀ (crossOutStep M₀ state a) ord) a
      (occCount M₀ state a)

private theorem occCount_add_card_fst_crossOutStep [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} (hM : NoRepeatInRowCol M₀)
    (state : Finset ι × Finset κ) (a : α) :
    occCount M₀ state a + (crossOutStep M₀ state a).1.card = state.1.card := by
  classical
  have hbij : occCount M₀ state a =
      (state.1.filter fun i ↦ i ∉ (crossOutStep M₀ state a).1).card := by
    refine Finset.card_bij (fun (p : ι × κ) _ ↦ p.1) ?_ ?_ ?_
    · intro p hp; simp only [mem_occSet_iff] at hp
      simp only [Finset.mem_filter, mem_fst_crossOutStep_iff, not_and, not_forall, not_not]
      exact ⟨hp.1, fun _ ↦ ⟨p.2, hp.2.1, hp.2.2⟩⟩
    · intro p₁ hp₁ p₂ hp₂ hfst; simp only [mem_occSet_iff] at hp₁ hp₂
      exact Prod.ext hfst (hM.col_eq hp₁.2.2 (hfst ▸ hp₂.2.2))
    · intro i hi
      simp only [Finset.mem_filter, mem_fst_crossOutStep_iff, not_and, not_forall, not_not] at hi
      obtain ⟨j, hj, hij⟩ := hi.2 hi.1; exact ⟨(i, j), by simp [hi.1, hj, hij], rfl⟩
  rw [hbij]
  have hpart := Finset.card_filter_add_card_filter_not (s := state.1)
    (p := fun i ↦ i ∈ (crossOutStep M₀ state a).1)
  have hce : (state.1.filter fun i ↦ i ∈ (crossOutStep M₀ state a).1).card =
      (crossOutStep M₀ state a).1.card := by
    congr 1; ext i
    exact Finset.mem_filter.trans ⟨And.right, fun hi ↦ ⟨fst_crossOutStep_subset M₀ state a hi, hi⟩⟩
  omega

private theorem crossOutWitness_props [Fintype α] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} (hM : NoRepeatInRowCol M₀)
    {state : Finset ι × Finset κ} {ord : List α} {p : α → ℕ}
    (hw : CrossOutWitness M₀ state ord p) :
    ord.Nodup ∧ (∑ a : α, p a = state.1.card) ∧ (∀ a ∉ ord, p a = 0) ∧
      (ord.foldl (crossOutStep M₀) state).1 = ∅ ∧
      (∀ (k : ℕ) (hk : k < ord.length),
        occCount M₀ ((ord.take k).foldl (crossOutStep M₀) state) ord[k] = p ord[k]) := by
  classical
  induction hw with
  | nil => simp
  | @cons R C a ord p ha hrest ih =>
    rcases ih with ⟨hnodup, hsum, hout, hempty, hsteps⟩
    refine ⟨List.nodup_cons.mpr ⟨ha, hnodup⟩, ?_, ?_, by simpa [List.foldl_cons] using hempty, ?_⟩
    · rw [← occCount_add_card_fst_crossOutStep hM (R, C) a, ← hsum,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), Function.update_self]
      congr 1
      calc
        ∑ b ∈ Finset.univ.erase a, Function.update p a (occCount M₀ (R, C) a) b
          = ∑ b ∈ Finset.univ.erase a, p b :=
            Finset.sum_congr rfl fun b hb ↦ Function.update_of_ne (Finset.ne_of_mem_erase hb) _ p
        _ = ∑ b : α, p b := by
            rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ a), hout a ha, zero_add]
    · intro b hb
      rw [Function.update_of_ne (fun h ↦ hb (by rw [h]; exact List.mem_cons_self)),
        hout b (fun h ↦ hb (List.mem_cons_of_mem a h))]
    · intro k hk; cases k with
      | zero => simp
      | succ k =>
        have hk' : k < ord.length := Nat.lt_of_succ_lt_succ hk
        have hne : ord[k] ≠ a := fun heq ↦ ha (heq ▸ List.getElem_mem hk')
        simpa [List.take_succ_cons, List.foldl_cons, Function.update_of_ne hne] using hsteps k hk'

/-- Any `CrossOutWitness` starting from the full matrix `(Finset.univ, Finset.univ)` yields a
`HasUniqueRowMonomial` witness when `M₀` has no repeated variable in any row or column. -/
theorem hasUniqueRowMonomial_of_crossOutWitness [Fintype ι] [Fintype κ]
    [Fintype α] [DecidableEq α] {M₀ : Matrix ι κ (Option α)} (hM : NoRepeatInRowCol M₀)
    {ord : List α} {p : α → ℕ}
    (hw : CrossOutWitness M₀ (Finset.univ, Finset.univ) ord p) :
    HasUniqueRowMonomial M₀ p := by
  obtain ⟨hnodup, hsum, hout, hempty, hsteps⟩ := crossOutWitness_props hM hw
  refine ⟨ord, hnodup, by simpa using hsum, hout, ?_,
    by simpa [activeRows, activeState] using hempty⟩
  intro k hk; rw [stepOccCount_of_lt M₀ ord hk]; exact hsteps k hk

/-- A duplicate-free crossing-out sequence that eliminates all rows yields a `CrossOutWitness`
with exponent tuple `crossOutExponents M₀ state ord`. -/
theorem crossOutWitness_crossOutExponents [DecidableEq α] (M₀ : Matrix ι κ (Option α))
    (state : Finset ι × Finset κ) (ord : List α) (hnodup : ord.Nodup)
    (hempty : (ord.foldl (crossOutStep M₀) state).1 = ∅) :
    CrossOutWitness M₀ state ord (crossOutExponents M₀ state ord) := by
  induction ord generalizing state with
  | nil =>
    rcases state with ⟨R, C⟩; simp only [List.foldl_nil] at hempty; subst hempty
    exact CrossOutWitness.nil
  | cons a ord ih =>
    rw [List.nodup_cons] at hnodup; simp only [List.foldl_cons] at hempty
    exact CrossOutWitness.cons hnodup.1 (ih (crossOutStep M₀ state a) hnodup.2 hempty)

/-- The all-`none` matrix on a nonempty row index type admits no unique row monomial. -/
theorem not_hasUniqueRowMonomial_none [Fintype ι] [Nonempty ι] [Fintype κ]
    [Fintype α] [DecidableEq α] (p : α → ℕ) :
    ¬ HasUniqueRowMonomial (Matrix.of (fun (_ : ι) (_ : κ) ↦ (none : Option α))) p := by
  rintro ⟨ord, _, _, _, _, hempty⟩
  let M₀ : Matrix ι κ (Option α) := Matrix.of fun _ _ ↦ none
  have hfold : ∀ (l : List α) (s : Finset ι × Finset κ), (l.foldl (crossOutStep M₀) s).1 = s.1 := by
    intro l s; induction l generalizing s with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, ih]; ext i; simp [crossOutStep, M₀]
  have hsub : Finset.univ ⊆ activeRows M₀ ord ord.length := by simp [activeRows, activeState, hfold]
  rw [hempty, Finset.subset_empty, Finset.univ_eq_empty_iff] at hsub
  exact not_isEmpty_of_nonempty ι hsub

end CrossingOut

section UniqueEnough

variable {ι κ α : Type*}

private theorem occSet_pair_disjoint_rows [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) {k : ℕ} (hk : k < ord.length) (i : ι) :
    (i ∈ activeRows M₀ ord k ∧ i ∉ activeRows M₀ ord (k + 1)) ↔
      ∃ j, (i, j) ∈ occSet M₀ (activeState M₀ ord k) ord[k] := by
  simp only [activeRows, activeState_succ M₀ ord hk, mem_fst_crossOutStep_iff, mem_occSet_iff,
    not_and, not_forall, not_not]
  exact ⟨fun ⟨hi, h⟩ ↦ let ⟨j, hj, hij⟩ := h hi; ⟨j, hi, hj, hij⟩,
    fun ⟨j, hi, hj, hij⟩ ↦ ⟨hi, fun _ ↦ ⟨j, hj, hij⟩⟩⟩

private theorem occSet_pair_disjoint_cols [Fintype ι] [Fintype κ] [DecidableEq α]
    (M₀ : Matrix ι κ (Option α)) (ord : List α) {k : ℕ} (hk : k < ord.length) (j : κ) :
    (j ∈ activeCols M₀ ord k ∧ j ∉ activeCols M₀ ord (k + 1)) ↔
      ∃ i, (i, j) ∈ occSet M₀ (activeState M₀ ord k) ord[k] := by
  simp only [activeCols, activeState_succ M₀ ord hk, mem_snd_crossOutStep_iff, mem_occSet_iff,
    not_and, not_forall, not_not]
  exact ⟨fun ⟨hj, h⟩ ↦ let ⟨i, hi, hij⟩ := h hj; ⟨i, hi, hj, hij⟩,
    fun ⟨i, hi, hj, hij⟩ ↦ ⟨hj, fun _ ↦ ⟨i, hi, hij⟩⟩⟩

private theorem exists_unique_step_of_row [Fintype ι] [Fintype κ] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} {ord : List α} (hempty : activeRows M₀ ord ord.length = ∅)
    (i : ι) :
    ∃! k : ℕ, k < ord.length ∧ i ∈ activeRows M₀ ord k ∧ i ∉ activeRows M₀ ord (k + 1) := by
  have hi0 : i ∈ activeRows M₀ ord 0 := by simp [activeRows]
  have hiN : i ∉ activeRows M₀ ord ord.length := by simp [hempty]
  have hex : ∃ k, k < ord.length ∧ i ∈ activeRows M₀ ord k ∧ i ∉ activeRows M₀ ord (k + 1) := by
    by_contra hnone; push Not at hnone
    have hall : ∀ k ≤ ord.length, i ∈ activeRows M₀ ord k := by
      intro k hk; induction k with
      | zero => exact hi0
      | succ k ih => exact hnone k (Nat.lt_of_succ_le hk) (ih (Nat.le_of_lt (Nat.lt_of_succ_le hk)))
    exact hiN (hall ord.length le_rfl)
  rcases hex with ⟨k, hk, hik1, hik2⟩
  refine ⟨k, ⟨hk, hik1, hik2⟩, ?_⟩
  rintro k' ⟨hk', hik'1, hik'2⟩
  rcases lt_trichotomy k' k with hlt | rfl | hgt
  · exact absurd (activeRows_antitone_le M₀ ord hlt hk.le hik1) hik'2
  · rfl
  · exact absurd (activeRows_antitone_le M₀ ord hgt hk'.le hik'1) hik2

private noncomputable def rowStep [Fintype ι] [Fintype κ] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} {ord : List α} (hempty : activeRows M₀ ord ord.length = ∅)
    (i : ι) : ℕ := Classical.choose (exists_unique_step_of_row hempty i)

private theorem rowStep_lt [Fintype ι] [Fintype κ] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} {ord : List α} (hempty : activeRows M₀ ord ord.length = ∅)
    (i : ι) : rowStep hempty i < ord.length :=
  (Classical.choose_spec (exists_unique_step_of_row hempty i)).1.1

private theorem mem_rowStep [Fintype ι] [Fintype κ] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} {ord : List α} (hempty : activeRows M₀ ord ord.length = ∅)
    (i : ι) :
    i ∈ activeRows M₀ ord (rowStep hempty i) ∧ i ∉ activeRows M₀ ord (rowStep hempty i + 1) :=
  (Classical.choose_spec (exists_unique_step_of_row hempty i)).1.2

private theorem rowStep_eq_iff [Fintype ι] [Fintype κ] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} {ord : List α} (hempty : activeRows M₀ ord ord.length = ∅)
    {i : ι} {k : ℕ} (hk : k < ord.length) :
    rowStep hempty i = k ↔ i ∈ activeRows M₀ ord k ∧ i ∉ activeRows M₀ ord (k + 1) :=
  ⟨fun h ↦ h ▸ mem_rowStep hempty i,
   fun hik ↦ ((Classical.choose_spec (exists_unique_step_of_row hempty i)).2 k ⟨hk, hik⟩).symm⟩

private theorem card_rowStep_eq_stepOccCount [Fintype ι] [Fintype κ] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} (hM : NoRepeatInRowCol M₀) {ord : List α}
    (hempty : activeRows M₀ ord ord.length = ∅) {k : ℕ} (hk : k < ord.length) :
    (Finset.univ.filter fun i : ι ↦ rowStep hempty i = k).card = stepOccCount M₀ ord k := by
  classical
  have hset : (Finset.univ.filter fun i : ι ↦ rowStep hempty i = k) =
      (activeRows M₀ ord k).filter fun i ↦ i ∉ activeRows M₀ ord (k + 1) := by
    ext i; simp [rowStep_eq_iff hempty hk]
  rw [hset, stepOccCount_of_lt M₀ ord hk]
  have hadd := occCount_add_card_fst_crossOutStep hM (activeState M₀ ord k) ord[k]
  change _ + (crossOutStep M₀ (activeState M₀ ord k) ord[k]).1.card =
    (activeRows M₀ ord k).card at hadd
  rw [← activeRows_succ M₀ ord hk] at hadd
  have hpart := Finset.card_filter_add_card_filter_not (s := activeRows M₀ ord k)
    (p := fun i ↦ i ∈ activeRows M₀ ord (k + 1))
  have heq : ((activeRows M₀ ord k).filter fun i ↦ i ∈ activeRows M₀ ord (k + 1)) =
      activeRows M₀ ord (k + 1) := by
    ext i
    exact Finset.mem_filter.trans
      ⟨And.right, fun hi ↦ ⟨activeRows_antitone_le M₀ ord (Nat.le_succ k) hk hi, hi⟩⟩
  rw [heq] at hpart; omega

private noncomputable def colSelOfWitness [Fintype ι] [Fintype κ] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} (hM : NoRepeatInRowCol M₀)
    {ord : List α} (hempty : activeRows M₀ ord ord.length = ∅) : ι ↪ κ :=
  let chooseCol (i : ι) := Classical.indefiniteDescription _
    ((occSet_pair_disjoint_rows M₀ ord (rowStep_lt hempty i) i).mp (mem_rowStep hempty i))
  { toFun := fun i ↦ (chooseCol i).1
    inj' := by
      intro i₁ i₂ hj; dsimp only at hj
      have h₁ := (chooseCol i₁).2; have h₂ := (chooseCol i₂).2
      have hcol₁ := (occSet_pair_disjoint_cols M₀ ord (rowStep_lt hempty i₁) _).mpr ⟨i₁, h₁⟩
      have hcol₂ := (occSet_pair_disjoint_cols M₀ ord (rowStep_lt hempty i₂) _).mpr ⟨i₂, h₂⟩
      rw [hj] at hcol₁
      have hkeq : rowStep hempty i₁ = rowStep hempty i₂ := by
        rcases lt_trichotomy (rowStep hempty i₁) (rowStep hempty i₂) with hlt | heq | hgt
        · exact absurd (activeCols_antitone_le M₀ ord hlt (rowStep_lt hempty i₂).le hcol₂.1) hcol₁.2
        · exact heq
        · exact absurd (activeCols_antitone_le M₀ ord hgt (rowStep_lt hempty i₁).le hcol₁.1) hcol₂.2
      simp only [mem_occSet_iff] at h₁ h₂
      have hord : ord[rowStep hempty i₁]'(rowStep_lt hempty i₁) =
          ord[rowStep hempty i₂]'(rowStep_lt hempty i₂) := by congr 1
      exact hM.row_eq h₁.2.2 (by simpa [hj, hord] using h₂.2.2) }

private theorem colSelOfWitness_mem_activeCols [Fintype ι] [Fintype κ] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} (hM : NoRepeatInRowCol M₀)
    {ord : List α} (hempty : activeRows M₀ ord ord.length = ∅) (i : ι) :
    colSelOfWitness hM hempty i ∈ activeCols M₀ ord (rowStep hempty i) ∧
      colSelOfWitness hM hempty i ∉ activeCols M₀ ord (rowStep hempty i + 1) :=
  (occSet_pair_disjoint_cols M₀ ord (rowStep_lt hempty i) _).mpr ⟨i,
    (Classical.indefiniteDescription _
      ((occSet_pair_disjoint_rows M₀ ord (rowStep_lt hempty i) i).mp (mem_rowStep hempty i))).2⟩

private theorem colSelOfWitness_entry [Fintype ι] [Fintype κ] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} (hM : NoRepeatInRowCol M₀)
    {ord : List α} (hempty : activeRows M₀ ord ord.length = ∅) (i : ι) :
    M₀ i (colSelOfWitness hM hempty i) =
      some (ord[rowStep hempty i]'(rowStep_lt hempty i)) :=
  ((mem_occSet_iff M₀ _ _ _).mp (Classical.indefiniteDescription _
    ((occSet_pair_disjoint_rows M₀ ord (rowStep_lt hempty i) i).mp
      (mem_rowStep hempty i))).2).2.2

private theorem perm_eq_one_of_monomial_match [Fintype ι] [Fintype κ] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} (hM : NoRepeatInRowCol M₀)
    {ord : List α} (hnodup : ord.Nodup) (hempty : activeRows M₀ ord ord.length = ∅)
    {p : α → ℕ} (hsteps : ∀ (k : ℕ) (hk : k < ord.length), stepOccCount M₀ ord k = p ord[k])
    (σ : Equiv.Perm ι) (b : ι → α)
    (hb : ∀ i : ι, M₀ (σ i) (colSelOfWitness hM hempty i) = some (b i))
    (hcnt : ∀ a : α, (Finset.univ.filter fun i : ι ↦ b i = a).card = p a) : σ = 1 := by
  classical
  let colSel := colSelOfWitness hM hempty
  have hfix : ∀ k ≤ ord.length, ∀ i : ι, rowStep hempty i < k → σ i = i := by
    intro k hk; induction k with
    | zero => exact fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      have hklt : k < ord.length := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hklt); let a := ord[k]
      have hsub : (Finset.univ.filter fun i : ι ↦ b i = a) ⊆
          (Finset.univ.filter fun i : ι ↦ rowStep hempty i = k) := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hnotlt : ¬ rowStep hempty i < k := by
          intro hlt; have h1 := hb i
          rw [ih' i hlt, colSelOfWitness_entry hM hempty i, hi] at h1
          exact absurd (hnodup.getElem_inj_iff.mp (Option.some.inj h1)) (Nat.ne_of_lt hlt)
        have hkle : k ≤ rowStep hempty i := Nat.le_of_not_lt hnotlt
        have hkσle : k ≤ rowStep hempty (σ i) := by
          by_contra hlt; have hlt' : rowStep hempty (σ i) < k := Nat.lt_of_not_le hlt
          exact hnotlt (σ.injective (ih' (σ i) hlt') ▸ hlt')
        have hocc : (σ i, colSel i) ∈ occSet M₀ (activeState M₀ ord k) a := by
          rw [mem_occSet_iff]
          exact ⟨activeRows_antitone_le M₀ ord hkσle (rowStep_lt hempty (σ i)).le
              (mem_rowStep hempty (σ i)).1,
            activeCols_antitone_le M₀ ord hkle (rowStep_lt hempty i).le
              (colSelOfWitness_mem_activeCols hM hempty i).1, by simpa [a, hi] using hb i⟩
        have hnotCkp1 : colSel i ∉ activeCols M₀ ord (k + 1) :=
          ((occSet_pair_disjoint_cols M₀ ord hklt (colSel i)).mpr ⟨σ i, hocc⟩).2
        by_contra hne
        exact hnotCkp1 (activeCols_antitone_le M₀ ord (Nat.lt_of_le_of_ne hkle (Ne.symm hne))
          (rowStep_lt hempty i).le (colSelOfWitness_mem_activeCols hM hempty i).1)
      have hsets_eq : (Finset.univ.filter fun i : ι ↦ b i = a) =
          (Finset.univ.filter fun i : ι ↦ rowStep hempty i = k) :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [hcnt a, card_rowStep_eq_stepOccCount hM hempty hklt, hsteps k hklt])
      intro i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih' i hlt
      · have hi' : i ∈ Finset.univ.filter fun j : ι ↦ b j = a := by rw [hsets_eq]; simp
        exact hM.row_eq (by simpa [(Finset.mem_filter.mp hi').2] using hb i)
          (by simpa [a] using colSelOfWitness_entry hM hempty i)
  ext i; exact hfix ord.length le_rfl i (rowStep_lt hempty i)

private theorem prod_X_eq_monomial [Fintype ι] [Finite α] [DecidableEq α] {R : Type*}
    [CommSemiring R] (f : ι → α) :
    (∏ i : ι, (MvPolynomial.X (f i) : MvPolynomial α R)) = MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun a : α ↦ (Finset.univ.filter fun i : ι ↦ f i = a).card)
      1 := by
  have hsum : (∑ i : ι, Finsupp.single (f i) 1) =
      Finsupp.equivFunOnFinite.symm fun a : α ↦ (Finset.univ.filter fun i : ι ↦ f i = a).card := by
    ext a
    rw [← Finsupp.applyAddHom_apply (M := ℕ) a, map_sum, Finsupp.coe_equivFunOnFinite_symm,
      Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Finsupp.single_apply, eq_comm]
  rw [← hsum, MvPolynomial.monomial_sum_one]; rfl

/-- Monomial minor criterion (algebraic form): if `M₀` has no repeated variable in any row or
column and admits a unique row monomial `p`, then there exists an injective column selection
`colSel : ι ↪ κ` such that the coefficient of `∏ a, X a ^ p a` (represented by
`Finsupp.equivFunOnFinite.symm p`) in `((polyMatrix ℤ M₀).submatrix id colSel).det` equals `1`. -/
theorem exists_submatrix_det_coeff_eq_one_of_hasUniqueRowMonomial
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype α] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} (hM : NoRepeatInRowCol M₀)
    {p : α → ℕ} (hp : HasUniqueRowMonomial M₀ p) :
    ∃ colSel : ι ↪ κ,
      AddMonoidAlgebra.coeff ((polyMatrix ℤ M₀).submatrix id colSel).det
        (Finsupp.equivFunOnFinite.symm p) = 1 := by
  rcases hp with ⟨ord, hnodup, _, hout, hsteps, hempty⟩
  let colSel := colSelOfWitness hM hempty; refine ⟨colSel, ?_⟩
  let m : α →₀ ℕ := Finsupp.equivFunOnFinite.symm p
  have hcount : ∀ a : α, (Finset.univ.filter fun i : ι ↦
      ord[rowStep hempty i]'(rowStep_lt hempty i) = a).card = p a := by
    intro a; by_cases ha : a ∈ ord
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      have hfilt : (Finset.univ.filter fun i : ι ↦
          ord[rowStep hempty i]'(rowStep_lt hempty i) = ord[k]) =
          Finset.univ.filter fun i : ι ↦ rowStep hempty i = k := by
        ext i; simp [hnodup.getElem_inj_iff]
      rw [hfilt, card_rowStep_eq_stepOccCount hM hempty hk, hsteps k hk]
    · have hzero : (Finset.univ.filter fun i : ι ↦
          ord[rowStep hempty i]'(rowStep_lt hempty i) = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        exact fun i _ heq ↦ ha (heq ▸ List.getElem_mem (rowStep_lt hempty i))
      rw [hzero, Finset.card_empty, hout a ha]
  rw [Matrix.det_apply, MvPolynomial.coeff_sum]
  refine (Finset.sum_eq_single (1 : Equiv.Perm ι) ?_ ?_).trans ?_
  · intro σ _ hσ; rw [MvPolynomial.coeff_smul]
    by_cases hnone : ∃ i : ι, M₀ (σ i) (colSel i) = none
    · obtain ⟨i, hi⟩ := hnone; rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]; simp
    · push Not at hnone
      choose b hb using fun i ↦ Option.ne_none_iff_exists'.mp (hnone i)
      have hprod : (∏ j : ι, (polyMatrix ℤ M₀).submatrix id colSel (σ j) j) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun a : α ↦
            (Finset.univ.filter fun i : ι ↦ b i = a).card) 1 := by
        simp_rw [show ∀ j : ι, (polyMatrix ℤ M₀).submatrix id colSel (σ j) j = MvPolynomial.X (b j)
          from fun j ↦ by simp [hb j]]
        exact prod_X_eq_monomial b
      rw [hprod, MvPolynomial.coeff_monomial]; split_ifs with heq
      · exact False.elim (hσ (perm_eq_one_of_monomial_match hM hnodup hempty hsteps σ b hb
          fun a ↦ by simpa [m] using DFunLike.congr_fun heq a))
      · simp
  · intro h1; exact absurd (Finset.mem_univ 1) h1
  · have hid : (∏ i : ι, (polyMatrix ℤ M₀).submatrix id colSel i i) =
        MvPolynomial.monomial m 1 := by
      simp_rw [show ∀ i : ι, (polyMatrix ℤ M₀).submatrix id colSel i i =
        MvPolynomial.X (ord[rowStep hempty i]'(rowStep_lt hempty i)) from fun i ↦ by
          simp [colSel, colSelOfWitness_entry hM hempty i], prod_X_eq_monomial]
      exact congrArg (fun d ↦ MvPolynomial.monomial d (1 : ℤ))
        (Finsupp.ext fun a ↦ by simpa [m] using hcount a)
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply]; rw [hid]; simp [m]

/-- Over any nontrivial commutative ring `R`, if `M₀` has no repeated variable in any row or
column and admits a unique row monomial, then there exists an injective column selection
`colSel : ι ↪ κ` such that the corresponding `ι × ι` minor of `polyMatrix R M₀` is a nonzero
polynomial. -/
theorem exists_submatrix_det_ne_zero_of_hasUniqueRowMonomial
    {R : Type*} [CommRing R] [Nontrivial R]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype α] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} (hM : NoRepeatInRowCol M₀)
    {p : α → ℕ} (hp : HasUniqueRowMonomial M₀ p) :
    ∃ colSel : ι ↪ κ, ((polyMatrix R M₀).submatrix id colSel).det ≠ 0 := by
  obtain ⟨colSel, hcoeff⟩ := exists_submatrix_det_coeff_eq_one_of_hasUniqueRowMonomial hM hp
  refine ⟨colSel, fun hdet0 ↦ one_ne_zero (?_ : (1 : R) = 0)⟩
  have hmap : MvPolynomial.map (Int.castRingHom R) ((polyMatrix ℤ M₀).submatrix id colSel).det =
      ((polyMatrix R M₀).submatrix id colSel).det := by
    rw [RingHom.map_det]; congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      polyMatrix_apply]; cases M₀ i (colSel j) <;> simp
  have h0 := congrArg (Int.castRingHom R) hcoeff
  rw [map_one, ← MvPolynomial.coeff_map, hmap, hdet0, AddMonoidAlgebra.coeff_zero] at h0
  exact h0.symm

/-- Generic full-row-rank criterion via unique row monomials: over any infinite field `K`, if `M₀`
has no repeated variable in any row or column and admits a unique row monomial `p`, then:
1. There exists a nonzero polynomial `P : MvPolynomial α K` (the determinant of a `ι × ι` minor)
   such that every valuation `val : α → K` with `MvPolynomial.eval val P ≠ 0` gives
   `(evalMatrix K M₀ val).rank = Fintype.card ι` and `(evalMatrix K M₀ val).mulVec.Surjective`.
2. The full-row-rank locus `{val : α → K | (evalMatrix K M₀ val).rank = Fintype.card ι}` contains
   a nonempty Zariski-open subset of `α → K`, and is therefore Zariski-dense and nonempty. -/
theorem rank_evalMatrix_eq_of_hasUniqueRowMonomial
    (K : Type*) [Field K] [Infinite K]
    [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq α]
    {M₀ : Matrix ι κ (Option α)} (hM : NoRepeatInRowCol M₀)
    {p : α → ℕ} (hp : HasUniqueRowMonomial M₀ p) :
    (∃ P : MvPolynomial α K, P ≠ 0 ∧
      ∀ val : α → K, MvPolynomial.eval val P ≠ 0 →
        (evalMatrix K M₀ val).rank = Fintype.card ι ∧
        (evalMatrix K M₀ val).mulVec.Surjective) ∧
    (∃ U : Set (α → K), @IsOpen (α → K) (AlgebraicGeometry.affineZariskiTopology K α) U ∧
      U.Nonempty ∧ U ⊆ {val : α → K | (evalMatrix K M₀ val).rank = Fintype.card ι}) ∧
    @Dense (α → K) (AlgebraicGeometry.affineZariskiTopology K α)
      {val : α → K | (evalMatrix K M₀ val).rank = Fintype.card ι} ∧
    {val : α → K | (evalMatrix K M₀ val).rank = Fintype.card ι}.Nonempty := by
  classical
  obtain ⟨colSel, hPne⟩ := exists_submatrix_det_ne_zero_of_hasUniqueRowMonomial (R := K) hM hp
  set P : MvPolynomial α K := ((polyMatrix K M₀).submatrix id colSel).det
  have hfull : ∀ val : α → K, MvPolynomial.eval val P ≠ 0 →
      (evalMatrix K M₀ val).rank = Fintype.card ι ∧
      (evalMatrix K M₀ val).mulVec.Surjective := by
    intro val hval
    have hevaldet : ((evalMatrix K M₀ val).submatrix id colSel).det = MvPolynomial.eval val P := by
      dsimp only [P]; rw [(MvPolynomial.eval val).map_det ((polyMatrix K M₀).submatrix id colSel)]
      congr 2; ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
        polyMatrix_apply, evalMatrix_apply]; cases M₀ i (colSel j) <;> simp
    have hrank : (evalMatrix K M₀ val).rank = Fintype.card ι :=
      le_antisymm (Matrix.rank_le_card_height _)
        ((Matrix.rank_of_det_ne_zero (hevaldet ▸ hval)) ▸
          Matrix.rank_submatrix_le (evalMatrix K M₀ val) id colSel)
    exact ⟨hrank, Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrank⟩
  have hUopen : @IsOpen (α → K) (AlgebraicGeometry.affineZariskiTopology K α)
      {val : α → K | MvPolynomial.eval val P ≠ 0} :=
    AlgebraicGeometry.isOpen_affineZariski_iff.2
      ⟨Ideal.span {P}, by ext x; simp [MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def]⟩
  have hUne : {val : α → K | MvPolynomial.eval val P ≠ 0}.Nonempty := by
    by_contra hU; rw [Set.not_nonempty_iff_eq_empty] at hU
    refine hPne (MvPolynomial.funext fun x ↦ by_contra fun hne ↦ ?_)
    have hmem : x ∈ {val : α → K | MvPolynomial.eval val P ≠ 0} := hne
    rw [hU] at hmem; exact hmem
  have hUdense : @Dense (α → K) (AlgebraicGeometry.affineZariskiTopology K α)
      {val : α → K | MvPolynomial.eval val P ≠ 0} := by
    rw [AlgebraicGeometry.dense_affineZariski_iff_vanishingIdeal_eq_bot, eq_bot_iff]
    intro Q hQ
    have hPQ : P * Q = 0 := MvPolynomial.funext fun val ↦ by
      by_cases hval : MvPolynomial.eval val P = 0
      · simp [hval]
      · have hQval : MvPolynomial.eval val Q = 0 := by
          simpa [MvPolynomial.aeval_def] using hQ val hval
        simp [hQval]
    rw [Ideal.mem_bot]
    exact (mul_eq_zero.mp hPQ).resolve_left hPne
  have hUsub : {val : α → K | MvPolynomial.eval val P ≠ 0} ⊆
      {val : α → K | (evalMatrix K M₀ val).rank = Fintype.card ι} := fun val h ↦ (hfull val h).1
  exact ⟨⟨P, hPne, hfull⟩, ⟨_, hUopen, hUne, hUsub⟩,
    @Dense.mono _ (AlgebraicGeometry.affineZariskiTopology K α) _ _ hUsub hUdense, hUne.mono hUsub⟩

end UniqueEnough

section CrossOutExample

/-- Worked `4 × 4` symbolic matrix with variables indexed by `Fin 4` (corresponding to
`a₁, a₂, a₃, a₄` via `0 ↦ a₁, 1 ↦ a₂, 2 ↦ a₃, 3 ↦ a₄`). -/
def crossOutExampleMatrix : Matrix (Fin 4) (Fin 4) (Option (Fin 4)) :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 | 1, 2 => some 0
  | 1, 1 | 3, 3 => some 1
  | 0, 2 | 2, 1 => some 2
  | 2, 3 | 3, 0 => some 3
  | _, _ => none

/-- `crossOutExampleMatrix` has no repeated variable in any row or column. -/
theorem noRepeatInRowCol_crossOutExampleMatrix : NoRepeatInRowCol crossOutExampleMatrix := by
  refine ⟨?_, ?_⟩ <;> decide

/-- `crossOutExampleMatrix` admits the unique row monomial `a₁^2 a₂ a₃` (`![2, 1, 1, 0]`). -/
theorem hasUniqueRowMonomial_crossOutExampleMatrix :
    HasUniqueRowMonomial crossOutExampleMatrix ![2, 1, 1, 0] := by
  refine ⟨([0, 1, 2] : List (Fin 4)), by decide, by decide, by decide, ?_, ?_⟩
  · intro k hk; simp only [List.length_cons, List.length_nil] at hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact (by decide : stepOccCount crossOutExampleMatrix [0, 1, 2] 0 = ![2, 1, 1, 0] 0)
    · exact (by decide : stepOccCount crossOutExampleMatrix [0, 1, 2] 1 = ![2, 1, 1, 0] 1)
    · exact (by decide : stepOccCount crossOutExampleMatrix [0, 1, 2] 2 = ![2, 1, 1, 0] 2)
  · rw [Finset.eq_empty_iff_forall_notMem]; intro i; fin_cases i <;> decide

/-- Over any infinite field `K`, evaluating `crossOutExampleMatrix` has rank `4` on a nonempty
Zariski-open, Zariski-dense subset of `Fin 4 → K`. -/
theorem rank_evalMatrix_crossOutExampleMatrix (K : Type*) [Field K] [Infinite K] :
    (∃ P : MvPolynomial (Fin 4) K, P ≠ 0 ∧ ∀ val : Fin 4 → K, MvPolynomial.eval val P ≠ 0 →
      (evalMatrix K crossOutExampleMatrix val).rank = 4 ∧
      (evalMatrix K crossOutExampleMatrix val).mulVec.Surjective) ∧
    (∃ U : Set (Fin 4 → K),
      @IsOpen (Fin 4 → K) (AlgebraicGeometry.affineZariskiTopology K (Fin 4)) U ∧ U.Nonempty ∧
      U ⊆ {val : Fin 4 → K | (evalMatrix K crossOutExampleMatrix val).rank = 4}) ∧
    @Dense (Fin 4 → K) (AlgebraicGeometry.affineZariskiTopology K (Fin 4))
      {val : Fin 4 → K | (evalMatrix K crossOutExampleMatrix val).rank = 4} ∧
    {val : Fin 4 → K | (evalMatrix K crossOutExampleMatrix val).rank = 4}.Nonempty := by
  simpa using rank_evalMatrix_eq_of_hasUniqueRowMonomial K
    noRepeatInRowCol_crossOutExampleMatrix hasUniqueRowMonomial_crossOutExampleMatrix

end CrossOutExample

end Arxiv240807550
