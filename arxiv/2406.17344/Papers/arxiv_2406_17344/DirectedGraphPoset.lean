module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Keller, Anna Muranova, "Recurrence
   and transience for non-Archimedean and directed graphs", arXiv:2406.17344,
   https://arxiv.org/abs/2406.17344, DOI: https://doi.org/10.1002/mana.70040. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Directed Graphs, Transition Matrices, and Poset of Irreducible Classes

This module formalizes the transition-matrix, directed-graph, communicating-class poset,
essential-class, closed-set, and absorbing-state foundations from Section 2.2 of
`main.tex` (`arXiv:2406.17344`).

## Mathematical overview

1. **Transition matrices and matrix powers**: row-stochastic matrices `IsTransitionMatrix π` and
   recursive `n`-step powers `transMatPow π n` satisfying row-stochasticity and the
   Chapman–Kolmogorov identity `IsTransitionMatrix.transMatPow_add`.
2. **Directed graph structure and irreducible classes**: local out-finiteness
   `IsLocallyFiniteTransMatrix`, one-step edges `AdjStep`, mutual steps `MutualStep`, finite
   directed paths `IsDirectedPath`, reachability `Reaches`, mutual reachability `Communicates`, and
   strongly connected components `irreducibleClass` / `IsIrreducibleClass`.
3. **Poset of irreducible classes and essential classes**: subset reachability `ClassReaches`,
   bundled irreducible classes `IrreducibleClass` with their partial order and quotient order
   isomorphism `quotientCommunicatesOrderIso`, and maximal (essential) classes `IsEssentialClass`.
4. **Closed state sets, absorbing states, and loop condition**: reachability-closed sets
   `IsClosedStateSet` (with vanishing exterior powers
   `IsClosedStateSet.transMatPow_eq_zero_of_notMem`), singleton closed states `IsAbsorbingState`
   (with diagonal/off-diagonal powers `IsAbsorbingState.transMatPow_eq`), and absence of
   non-absorbing self-loops `HasNoNonAbsorbingLoops`.

## Main declarations

- `Papers.arxiv_2406_17344.IsTransitionMatrix`, `Papers.arxiv_2406_17344.transMatPow`,
  `Papers.arxiv_2406_17344.IsTransitionMatrix.transMatPow_add`
- `Papers.arxiv_2406_17344.IsLocallyFiniteTransMatrix`, `Papers.arxiv_2406_17344.AdjStep`,
  `Papers.arxiv_2406_17344.MutualStep`, `Papers.arxiv_2406_17344.IsDirectedPath`,
  `Papers.arxiv_2406_17344.Reaches`, `Papers.arxiv_2406_17344.Communicates`,
  `Papers.arxiv_2406_17344.communicatesSetoid`, `Papers.arxiv_2406_17344.irreducibleClass`,
  `Papers.arxiv_2406_17344.IsIrreducibleClass`
- `Papers.arxiv_2406_17344.ClassReaches`, `Papers.arxiv_2406_17344.IrreducibleClass`,
  `Papers.arxiv_2406_17344.instPartialOrderIrreducibleClass`,
  `Papers.arxiv_2406_17344.quotientCommunicatesOrderIso`,
  `Papers.arxiv_2406_17344.IsEssentialClass`,
  `Papers.arxiv_2406_17344.isEssentialClass_irreducibleClass_iff`,
  `Papers.arxiv_2406_17344.exists_isEssentialClass_mem_iff`
- `Papers.arxiv_2406_17344.IsClosedStateSet`,
  `Papers.arxiv_2406_17344.IsClosedStateSet.transMatPow_eq_zero_of_notMem`,
  `Papers.arxiv_2406_17344.IsAbsorbingState`,
  `Papers.arxiv_2406_17344.IsAbsorbingState.transMatPow_eq`,
  `Papers.arxiv_2406_17344.HasNoNonAbsorbingLoops`

## Source correspondence

- `main.tex` (`arXiv:2406.17344`, Section 2.2, lines 344–394):
  - Definition [Transition matrix] & matrix powers (lines 344–353): `IsTransitionMatrix`,
    `transMatPow`, `IsTransitionMatrix.transMatPow_add`.
  - Directed graph, reachability, and irreducible classes (lines 357–366):
    `IsLocallyFiniteTransMatrix`, `AdjStep`, `MutualStep`, `IsDirectedPath`, `Reaches`,
    `Communicates`, `communicates_equivalence`, `irreducibleClass`, `IsIrreducibleClass`.
  - Lemma [Poset of irreducible classes] (lines 368–372; Woess 2009, Lemma 2.4): `ClassReaches`,
    `IsIrreducibleClass.classReaches_iff_forall`, `IrreducibleClass`,
    `instPartialOrderIrreducibleClass`, `quotientCommunicatesOrderIso`.
  - Definition [Essential classes] & Lemma (lines 376–386): `IsEssentialClass`,
    `isEssentialClass_irreducibleClass_iff`, `exists_isEssentialClass_mem_iff`.
  - Definition [Closed sets and absorbing states] & Assumption (lines 388–394): `IsClosedStateSet`,
    `IsAbsorbingState`, `HasNoNonAbsorbingLoops`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_17344

section TransitionMatrixAndPowers
variable {V : Type*}

/-- A *transition matrix* `π : V → V → ℝ` over a state space `V` has nonnegative entries and
summable rows with unit row sums `∑' y, π x y = 1` for every `x : V`. -/
def IsTransitionMatrix (π : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ π x y) ∧ ∀ x, Summable (π x) ∧ ∑' y, π x y = 1
theorem isTransitionMatrix_def (π : V → V → ℝ) :
    IsTransitionMatrix π = ((∀ x y, 0 ≤ π x y) ∧ ∀ x, Summable (π x) ∧ ∑' y, π x y = 1) := by rfl
@[simp, grind =] theorem isTransitionMatrix_iff {π : V → V → ℝ} :
    IsTransitionMatrix π ↔ (∀ x y, 0 ≤ π x y) ∧ ∀ x, Summable (π x) ∧ ∑' y, π x y = 1 := .rfl

/-- Every entry of a transition matrix is nonnegative. -/
theorem IsTransitionMatrix.nonneg {π : V → V → ℝ} (hπ : IsTransitionMatrix π) (x y : V) :
    0 ≤ π x y := hπ.1 x y

/-- Every row of a transition matrix is summable. -/
theorem IsTransitionMatrix.summable {π : V → V → ℝ} (hπ : IsTransitionMatrix π) (x : V) :
    Summable (π x) := (hπ.2 x).1

/-- Every row of a transition matrix sums to `1`. -/
theorem IsTransitionMatrix.tsum_eq_one {π : V → V → ℝ} (hπ : IsTransitionMatrix π) (x : V) :
    ∑' y, π x y = 1 := (hπ.2 x).2

/-- Every row of a transition matrix has unconditional sum `1`. -/
theorem IsTransitionMatrix.hasSum_one {π : V → V → ℝ} (hπ : IsTransitionMatrix π) (x : V) :
    HasSum (π x) 1 := hπ.tsum_eq_one x ▸ (hπ.summable x).hasSum

/-- Every entry of a transition matrix is at most `1`. -/
theorem IsTransitionMatrix.le_one {π : V → V → ℝ} (hπ : IsTransitionMatrix π) (x y : V) :
    π x y ≤ 1 :=
  ((hπ.summable x).le_tsum y fun z _ ↦ hπ.nonneg x z).trans_eq (hπ.tsum_eq_one x)

/-- The `n`-step transition matrix power `π^{(n)}(x, y)` over `V`, defined recursively without any
decidable-equality assumption on `V`. -/
noncomputable def transMatPow (π : V → V → ℝ) : ℕ → V → V → ℝ
  | 0, x, y => let _ := Classical.propDecidable (x = y); if x = y then 1 else 0
  | n + 1, x, y => ∑' z, π x z * transMatPow π n z y

theorem transMatPow_zero (π : V → V → ℝ) (x y : V) :
    transMatPow π 0 x y = (let _ := Classical.propDecidable (x = y); if x = y then 1 else 0) := by
  rfl
@[simp, grind =] theorem transMatPow_zero_self (π : V → V → ℝ) (x : V) :
    transMatPow π 0 x x = 1 := by rw [transMatPow_zero, ite_eq_left rfl]
theorem transMatPow_zero_of_ne (π : V → V → ℝ) {x y : V} (h : x ≠ y) :
    transMatPow π 0 x y = 0 := by rw [transMatPow_zero, ite_eq_right h]
@[grind =] theorem transMatPow_succ (π : V → V → ℝ) (n : ℕ) (x y : V) :
    transMatPow π (n + 1) x y = ∑' z, π x z * transMatPow π n z y := by rfl

@[simp, grind =] theorem transMatPow_one (π : V → V → ℝ) (x y : V) :
    transMatPow π 1 x y = π x y := by
  rw [transMatPow_succ, tsum_eq_single y]
  · simp
  · intro z hz; rw [transMatPow_zero_of_ne π hz, mul_zero]

private theorem summable_prod_mul_of_row_stochastic {f : V → ℝ} {g : V → V → ℝ}
    (hf_nn : ∀ z, 0 ≤ f z) (hf_sum : Summable f)
    (hg_nn : ∀ z y, 0 ≤ g z y) (hg_sum : ∀ z, Summable (g z))
    (hg_one : ∀ z, ∑' y, g z y = 1) :
    Summable (Function.uncurry fun z y ↦ f z * g z y) := by
  refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (hf_nn p.1) (hg_nn p.1 p.2)).mpr
    ⟨fun z ↦ (hg_sum z).mul_left (f z), ?_⟩
  have hrow : (fun z ↦ ∑' y, f z * g z y) = f := by
    funext z; rw [tsum_mul_left, hg_one z, mul_one]
  rwa [hrow]

private theorem transMatPow_props {π : V → V → ℝ} (hπ : IsTransitionMatrix π) :
    ∀ n : ℕ, (∀ x y, 0 ≤ transMatPow π n x y) ∧
      (∀ x, Summable (transMatPow π n x) ∧ ∑' y, transMatPow π n x y = 1)
  | 0 => ⟨fun x y ↦ by rw [transMatPow_zero]; split_ifs <;> norm_num, fun x ↦ by
      classical
      have hhas : HasSum (transMatPow π 0 x) 1 := by
        convert hasSum_ite_eq x (1 : ℝ) using 1
        funext y; rw [transMatPow_zero]; by_cases hxy : x = y <;> simp [hxy, eq_comm]
      exact ⟨hhas.summable, hhas.tsum_eq⟩⟩
  | n + 1 => by
      obtain ⟨hnn, hrow⟩ := transMatPow_props hπ n
      refine ⟨fun x y ↦ tsum_nonneg fun z ↦ mul_nonneg (hπ.nonneg x z) (hnn z y), fun x ↦ ?_⟩
      have hprod := summable_prod_mul_of_row_stochastic (hπ.nonneg x) (hπ.summable x) hnn
        (fun z ↦ (hrow z).1) (fun z ↦ (hrow z).2)
      have hprod_swap := hprod.comp_injective Prod.swap_injective
      refine ⟨((summable_prod_of_nonneg fun p : V × V ↦
        mul_nonneg (hπ.nonneg x p.2) (hnn p.2 p.1)).mp hprod_swap).2, ?_⟩
      calc
        ∑' y, transMatPow π (n + 1) x y
            = ∑' y, ∑' z, π x z * transMatPow π n z y := rfl
        _ = ∑' z, ∑' y, π x z * transMatPow π n z y := hprod.tsum_comm
        _ = ∑' z, π x z * ∑' y, transMatPow π n z y := tsum_congr fun z ↦ tsum_mul_left
        _ = ∑' z, π x z := tsum_congr fun z ↦ by rw [(hrow z).2, mul_one]
        _ = 1 := hπ.tsum_eq_one x

/-- All entries of `transMatPow π n` are nonnegative for a transition matrix `π`. -/
theorem IsTransitionMatrix.transMatPow_nonneg {π : V → V → ℝ} (hπ : IsTransitionMatrix π)
    (n : ℕ) (x y : V) : 0 ≤ transMatPow π n x y := (transMatPow_props hπ n).1 x y

/-- Every row `transMatPow π n x` is summable for a transition matrix `π`. -/
theorem IsTransitionMatrix.summable_transMatPow {π : V → V → ℝ} (hπ : IsTransitionMatrix π)
    (n : ℕ) (x : V) : Summable (transMatPow π n x) := ((transMatPow_props hπ n).2 x).1

/-- Every row `transMatPow π n x` sums to `1` for a transition matrix `π`. -/
theorem IsTransitionMatrix.tsum_transMatPow_eq_one {π : V → V → ℝ} (hπ : IsTransitionMatrix π)
    (n : ℕ) (x : V) : ∑' y, transMatPow π n x y = 1 := ((transMatPow_props hπ n).2 x).2

/-- Every matrix power `transMatPow π n` is itself a transition matrix. -/
theorem IsTransitionMatrix.transMatPow {π : V → V → ℝ} (hπ : IsTransitionMatrix π) (n : ℕ) :
    IsTransitionMatrix (Papers.arxiv_2406_17344.transMatPow π n) :=
  ⟨hπ.transMatPow_nonneg n, fun x ↦ ⟨hπ.summable_transMatPow n x, hπ.tsum_transMatPow_eq_one n x⟩⟩

/-- Every entry of `transMatPow π n` is bounded above by `1`. -/
theorem IsTransitionMatrix.transMatPow_le_one {π : V → V → ℝ} (hπ : IsTransitionMatrix π)
    (n : ℕ) (x y : V) : Papers.arxiv_2406_17344.transMatPow π n x y ≤ 1 :=
  (hπ.transMatPow n).le_one x y

/-- Summability of the intermediate-state Chapman–Kolmogorov series for a transition matrix `π`. -/
theorem IsTransitionMatrix.summable_transMatPow_mul {π : V → V → ℝ} (hπ : IsTransitionMatrix π)
    (m n : ℕ) (x y : V) :
    Summable (fun z ↦
      Papers.arxiv_2406_17344.transMatPow π m x z *
        Papers.arxiv_2406_17344.transMatPow π n z y) :=
  .of_nonneg_of_le
    (fun z ↦ mul_nonneg (hπ.transMatPow_nonneg m x z) (hπ.transMatPow_nonneg n z y))
    (fun z ↦ mul_le_of_le_one_right (hπ.transMatPow_nonneg m x z) (hπ.transMatPow_le_one n z y))
    (hπ.summable_transMatPow m x)

/-- Chapman–Kolmogorov identity for real transition matrix powers `π^{(m + n)}`. -/
theorem IsTransitionMatrix.transMatPow_add {π : V → V → ℝ} (hπ : IsTransitionMatrix π)
    (m n : ℕ) (x y : V) :
    Papers.arxiv_2406_17344.transMatPow π (m + n) x y =
      ∑' z, Papers.arxiv_2406_17344.transMatPow π m x z *
        Papers.arxiv_2406_17344.transMatPow π n z y := by
  induction m generalizing x with
  | zero =>
    rw [zero_add, tsum_eq_single x]
    · simp
    · intro z hz; rw [transMatPow_zero_of_ne π hz.symm, zero_mul]
  | succ m ih =>
    rw [Nat.succ_add, transMatPow_succ]
    have hdom := summable_prod_mul_of_row_stochastic (hπ.nonneg x) (hπ.summable x)
      (hπ.transMatPow_nonneg m) (hπ.summable_transMatPow m) (hπ.tsum_transMatPow_eq_one m)
    have hprod : Summable (Function.uncurry fun z w ↦
        π x z * (Papers.arxiv_2406_17344.transMatPow π m z w *
          Papers.arxiv_2406_17344.transMatPow π n w y)) :=
      .of_nonneg_of_le
        (fun p ↦ mul_nonneg (hπ.nonneg x p.1)
          (mul_nonneg (hπ.transMatPow_nonneg m p.1 p.2) (hπ.transMatPow_nonneg n p.2 y)))
        (fun p ↦ mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (hπ.transMatPow_nonneg m p.1 p.2)
            (hπ.transMatPow_le_one n p.2 y))
          (hπ.nonneg x p.1))
        hdom
    calc
      ∑' z, π x z * Papers.arxiv_2406_17344.transMatPow π (m + n) z y
          = ∑' z, π x z * ∑' w, Papers.arxiv_2406_17344.transMatPow π m z w *
              Papers.arxiv_2406_17344.transMatPow π n w y :=
            tsum_congr fun z ↦ by rw [ih z]
      _ = ∑' z, ∑' w, π x z * (Papers.arxiv_2406_17344.transMatPow π m z w *
            Papers.arxiv_2406_17344.transMatPow π n w y) :=
            tsum_congr fun z ↦ tsum_mul_left.symm
      _ = ∑' w, ∑' z, π x z * (Papers.arxiv_2406_17344.transMatPow π m z w *
            Papers.arxiv_2406_17344.transMatPow π n w y) := hprod.tsum_comm.symm
      _ = ∑' w, (∑' z, π x z * Papers.arxiv_2406_17344.transMatPow π m z w) *
            Papers.arxiv_2406_17344.transMatPow π n w y :=
            tsum_congr fun w ↦ by simp_rw [← mul_assoc]; exact tsum_mul_right
      _ = ∑' w, Papers.arxiv_2406_17344.transMatPow π (m + 1) x w *
            Papers.arxiv_2406_17344.transMatPow π n w y := rfl

end TransitionMatrixAndPowers

section DirectedGraphAndClasses
variable {V : Type*}

/-- A transition matrix `π : V → V → ℝ` is *locally finite* as a directed graph over `V` if every
vertex `x` has only finitely many outgoing edges `{y | π x y ≠ 0}`. -/
def IsLocallyFiniteTransMatrix (π : V → V → ℝ) : Prop := ∀ x, {y | π x y ≠ 0}.Finite
theorem isLocallyFiniteTransMatrix_def (π : V → V → ℝ) :
    IsLocallyFiniteTransMatrix π = ∀ x, {y | π x y ≠ 0}.Finite := by rfl
@[simp, grind =] theorem isLocallyFiniteTransMatrix_iff {π : V → V → ℝ} :
    IsLocallyFiniteTransMatrix π ↔ ∀ x, {y | π x y ≠ 0}.Finite := .rfl

/-- One-step directed edge relation `x ⇝ y` (`π x y ≠ 0`). -/
def AdjStep (π : V → V → ℝ) (x y : V) : Prop := π x y ≠ 0
theorem adjStep_def (π : V → V → ℝ) (x y : V) : AdjStep π x y = (π x y ≠ 0) := by rfl
@[simp, grind =] theorem adjStep_iff {π : V → V → ℝ} {x y : V} : AdjStep π x y ↔ π x y ≠ 0 := .rfl

/-- For a transition matrix `π`, `AdjStep π x y` is equivalent to `0 < π x y`. -/
theorem IsTransitionMatrix.adjStep_iff_pos {π : V → V → ℝ} (hπ : IsTransitionMatrix π) {x y : V} :
    AdjStep π x y ↔ 0 < π x y := ⟨fun h ↦ (hπ.nonneg x y).lt_of_ne' h, ne_of_gt⟩

/-- Bidirectional one-step relation (`AdjStep π x y ∧ AdjStep π y x`). -/
def MutualStep (π : V → V → ℝ) (x y : V) : Prop := AdjStep π x y ∧ AdjStep π y x
theorem mutualStep_def (π : V → V → ℝ) (x y : V) :
    MutualStep π x y = (AdjStep π x y ∧ AdjStep π y x) := by rfl
@[simp, grind =] theorem mutualStep_iff {π : V → V → ℝ} {x y : V} :
    MutualStep π x y ↔ AdjStep π x y ∧ AdjStep π y x := .rfl
theorem MutualStep.symm {π : V → V → ℝ} {x y : V} (h : MutualStep π x y) :
    MutualStep π y x := ⟨h.2, h.1⟩
theorem mutualStep_comm {π : V → V → ℝ} (x y : V) :
    MutualStep π x y ↔ MutualStep π y x := ⟨MutualStep.symm, MutualStep.symm⟩

/-- A finite sequence `γ : Fin (n + 1) → V` is a *directed path* for `π` if every consecutive step
satisfies `AdjStep π (γ i.castSucc) (γ i.succ)`. -/
def IsDirectedPath (π : V → V → ℝ) {n : ℕ} (γ : Fin (n + 1) → V) : Prop :=
  ∀ i : Fin n, AdjStep π (γ i.castSucc) (γ i.succ)
theorem isDirectedPath_def (π : V → V → ℝ) {n : ℕ} (γ : Fin (n + 1) → V) :
    IsDirectedPath π γ = ∀ i : Fin n, AdjStep π (γ i.castSucc) (γ i.succ) := by rfl
@[simp, grind =] theorem isDirectedPath_iff {π : V → V → ℝ} {n : ℕ} {γ : Fin (n + 1) → V} :
    IsDirectedPath π γ ↔ ∀ i : Fin n, AdjStep π (γ i.castSucc) (γ i.succ) := .rfl
theorem isDirectedPath_zero (π : V → V → ℝ) (γ : Fin 1 → V) :
    IsDirectedPath π γ := fun i ↦ Fin.elim0 i

/-- Reachability `x → y` in the directed graph of `π`: the reflexive-transitive closure of
`AdjStep π`. -/
def Reaches (π : V → V → ℝ) (x y : V) : Prop := Relation.ReflTransGen (AdjStep π) x y
theorem reaches_def (π : V → V → ℝ) (x y : V) :
    Reaches π x y = Relation.ReflTransGen (AdjStep π) x y := by rfl
theorem reaches_iff {π : V → V → ℝ} {x y : V} :
    Reaches π x y ↔ Relation.ReflTransGen (AdjStep π) x y := .rfl
@[simp, refl] theorem Reaches.refl {π : V → V → ℝ} (x : V) : Reaches π x x :=
  Relation.ReflTransGen.refl
theorem AdjStep.reaches {π : V → V → ℝ} {x y : V} (h : AdjStep π x y) : Reaches π x y := .single h
theorem Reaches.trans {π : V → V → ℝ} {x y z : V}
    (hxy : Reaches π x y) (hyz : Reaches π y z) : Reaches π x z :=
  Relation.ReflTransGen.trans hxy hyz

/-- `Reaches π x y` holds if and only if there exists a directed path `γ : Fin (n + 1) → V` from
`x` to `y`. -/
theorem reaches_iff_exists_directedPath {π : V → V → ℝ} {x y : V} :
    Reaches π x y ↔
      ∃ (n : ℕ) (γ : Fin (n + 1) → V), γ 0 = x ∧ γ (Fin.last n) = y ∧ IsDirectedPath π γ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, fun _ ↦ x, rfl, rfl, isDirectedPath_zero π _⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, γ, h0, hlast, hpath⟩ := ih
      refine ⟨n + 1, Fin.snoc γ c, ?_, by simp [Fin.snoc_last], fun i ↦ ?_⟩
      · rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc, h0]
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_castSucc, hlast, Fin.succ_last]; simpa [Fin.snoc_last] using hbc
        · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hpath j
  · rintro ⟨n, γ, rfl, rfl, hpath⟩
    induction n with
    | zero => exact Reaches.refl (γ 0)
    | succ n ih =>
      have hinit : IsDirectedPath π (fun i : Fin (n + 1) ↦ γ i.castSucc) := fun i ↦ by
        dsimp only; rw [← Fin.succ_castSucc]; exact hpath i.castSucc
      have hstep : AdjStep π (γ (Fin.last n).castSucc) (γ (Fin.last (n + 1))) := by
        simpa only [Fin.succ_last] using hpath (Fin.last n)
      exact Relation.ReflTransGen.tail (ih (fun i ↦ γ i.castSucc) hinit) hstep

/-- Positive-length path characterization of `Reaches π x y`: either `x = y` or there exists a
positive-length directed path from `x` to `y`. -/
theorem reaches_iff_eq_or_exists_directedPath {π : V → V → ℝ} {x y : V} :
    Reaches π x y ↔
      x = y ∨ ∃ (n : ℕ) (γ : Fin (n + 1) → V),
        n ≠ 0 ∧ γ 0 = x ∧ γ (Fin.last n) = y ∧ IsDirectedPath π γ := by
  rw [reaches_iff_exists_directedPath]
  refine ⟨fun ⟨n, γ, h0, hlast, hpath⟩ ↦ ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact .inl (h0.symm.trans hlast)
    · exact .inr ⟨n, γ, hn0, h0, hlast, hpath⟩
  · rintro (rfl | ⟨n, γ, _, h0, hlast, hpath⟩)
    · exact ⟨0, fun _ ↦ x, rfl, rfl, isDirectedPath_zero π _⟩
    · exact ⟨n, γ, h0, hlast, hpath⟩

/-- For a transition matrix `π`, `Reaches π x y` is equivalent to positivity of some matrix power
`0 < transMatPow π n x y`. -/
theorem IsTransitionMatrix.reaches_iff_exists_transMatPow_pos {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {x y : V} :
    Reaches π x y ↔ ∃ n : ℕ, 0 < Papers.arxiv_2406_17344.transMatPow π n x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      have hbc1 : 0 < Papers.arxiv_2406_17344.transMatPow π 1 b c := by
        rw [transMatPow_one]; exact hπ.adjStep_iff_pos.mp hbc
      refine ⟨n + 1, ?_⟩
      rw [hπ.transMatPow_add n 1 x c]
      exact (mul_pos hn hbc1).trans_le
        ((hπ.summable_transMatPow_mul n 1 x c).le_tsum b fun z _ ↦
          mul_nonneg (hπ.transMatPow_nonneg n x z) (hπ.transMatPow_nonneg 1 z c))
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      by_cases hxy : x = y
      · exact hxy ▸ Reaches.refl x
      · rw [transMatPow_zero_of_ne π hxy] at hn; exact (lt_irrefl 0 hn).elim
    | succ n ih =>
      rw [transMatPow_succ] at hn
      have hex : ∃ z, π x z * Papers.arxiv_2406_17344.transMatPow π n z y ≠ 0 := by
        by_contra hzero; push Not at hzero; simp [hzero] at hn
      obtain ⟨z, hz⟩ := hex
      exact (AdjStep.reaches (left_ne_zero_of_mul hz)).trans
        (ih ((hπ.transMatPow_nonneg n z y).lt_of_ne' (right_ne_zero_of_mul hz)))

/-- Mutual reachability `x ↔ y` (`Reaches π x y ∧ Reaches π y x`). -/
def Communicates (π : V → V → ℝ) (x y : V) : Prop := Reaches π x y ∧ Reaches π y x
theorem communicates_def (π : V → V → ℝ) (x y : V) :
    Communicates π x y = (Reaches π x y ∧ Reaches π y x) := by rfl
@[simp, grind =] theorem communicates_iff {π : V → V → ℝ} {x y : V} :
    Communicates π x y ↔ Reaches π x y ∧ Reaches π y x := .rfl
@[refl] theorem Communicates.refl {π : V → V → ℝ} (x : V) : Communicates π x x :=
  ⟨.refl x, .refl x⟩
theorem Communicates.symm {π : V → V → ℝ} {x y : V} (h : Communicates π x y) :
    Communicates π y x := ⟨h.2, h.1⟩
theorem Communicates.trans {π : V → V → ℝ} {x y z : V}
    (hxy : Communicates π x y) (hyz : Communicates π y z) : Communicates π x z :=
  ⟨hxy.1.trans hyz.1, hyz.2.trans hxy.2⟩
theorem communicates_comm {π : V → V → ℝ} (x y : V) :
    Communicates π x y ↔ Communicates π y x := ⟨Communicates.symm, Communicates.symm⟩

/-- `Communicates π` is an equivalence relation on `V`. -/
theorem communicates_equivalence (π : V → V → ℝ) : Equivalence (Communicates π) :=
  ⟨Communicates.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The `Setoid V` of mutual reachability `Communicates π`. -/
def communicatesSetoid (π : V → V → ℝ) : Setoid V := ⟨Communicates π, communicates_equivalence π⟩
@[simp] theorem communicatesSetoid_rel {π : V → V → ℝ} {x y : V} :
    (communicatesSetoid π).r x y ↔ Communicates π x y := .rfl

/-- The irreducible class (strongly connected component) of a state `x : V`. -/
def irreducibleClass (π : V → V → ℝ) (x : V) : Set V := {y | Communicates π x y}
theorem irreducibleClass_def (π : V → V → ℝ) (x : V) :
    irreducibleClass π x = {y | Communicates π x y} := by rfl
@[simp, grind =] theorem mem_irreducibleClass_iff {π : V → V → ℝ} {x y : V} :
    y ∈ irreducibleClass π x ↔ Communicates π x y := .rfl
theorem mem_irreducibleClass_self {π : V → V → ℝ} (x : V) :
    x ∈ irreducibleClass π x := Communicates.refl x
theorem irreducibleClass_nonempty (π : V → V → ℝ) (x : V) :
    (irreducibleClass π x).Nonempty := ⟨x, mem_irreducibleClass_self x⟩

/-- Two irreducible classes `irreducibleClass π x` and `irreducibleClass π y` are equal if and only
if `Communicates π x y`. -/
theorem irreducibleClass_eq_iff {π : V → V → ℝ} {x y : V} :
    irreducibleClass π x = irreducibleClass π y ↔ Communicates π x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ Set.ext fun _ ↦ ⟨fun hxz ↦ h.symm.trans hxz, h.trans⟩⟩
  have hy : y ∈ irreducibleClass π x := h ▸ mem_irreducibleClass_self y
  exact hy

/-- A subset `C : Set V` is an *irreducible class* for `π` if `C = irreducibleClass π x` for some
`x : V`. -/
def IsIrreducibleClass (π : V → V → ℝ) (C : Set V) : Prop := ∃ x, C = irreducibleClass π x
theorem isIrreducibleClass_def (π : V → V → ℝ) (C : Set V) :
    IsIrreducibleClass π C = ∃ x, C = irreducibleClass π x := by rfl
@[simp, grind =] theorem isIrreducibleClass_iff {π : V → V → ℝ} {C : Set V} :
    IsIrreducibleClass π C ↔ ∃ x, C = irreducibleClass π x := .rfl
theorem isIrreducibleClass_irreducibleClass (π : V → V → ℝ) (x : V) :
    IsIrreducibleClass π (irreducibleClass π x) := ⟨x, rfl⟩

theorem IsIrreducibleClass.nonempty {π : V → V → ℝ} {C : Set V}
    (hC : IsIrreducibleClass π C) : C.Nonempty := by
  obtain ⟨x, rfl⟩ := hC; exact irreducibleClass_nonempty π x

theorem IsIrreducibleClass.communicates {π : V → V → ℝ} {C : Set V}
    (hC : IsIrreducibleClass π C) {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    Communicates π x y := by
  obtain ⟨_, rfl⟩ := hC; exact hx.symm.trans hy

theorem IsIrreducibleClass.eq_irreducibleClass {π : V → V → ℝ} {C : Set V}
    (hC : IsIrreducibleClass π C) {x : V} (hx : x ∈ C) :
    C = irreducibleClass π x := by
  obtain ⟨_, rfl⟩ := hC; exact irreducibleClass_eq_iff.mpr hx

/-- Characterization of irreducible classes as nonempty maximal mutually-communicating sets of
states (strongly connected components). -/
theorem isIrreducibleClass_iff_maximal {π : V → V → ℝ} {C : Set V} :
    IsIrreducibleClass π C ↔
      C.Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, Communicates π x y) ∧
        ∀ D : Set V, (∀ x ∈ D, ∀ y ∈ D, Communicates π x y) → C ⊆ D → D = C := by
  refine ⟨fun hC ↦ ⟨hC.nonempty, fun _ hx _ hy ↦ hC.communicates hx hy, fun D hD hCD ↦ ?_⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := hC
    exact Set.Subset.antisymm (fun y hy ↦ hD x (hCD (mem_irreducibleClass_self x)) y hy) hCD
  · rintro ⟨⟨x, hx⟩, hcomm, hmax⟩
    exact ⟨x, (hmax (irreducibleClass π x) (fun _ ha _ hb ↦ ha.symm.trans hb)
      fun y hy ↦ hcomm x hx y hy).symm⟩

end DirectedGraphAndClasses

section ClassPosetAndEssentialClasses
variable {V : Type*}

/-- Reachability `C₁ → C₂` between subsets of states: some state of `C₁` reaches some state of
`C₂`. -/
def ClassReaches (π : V → V → ℝ) (C₁ C₂ : Set V) : Prop := ∃ x ∈ C₁, ∃ y ∈ C₂, Reaches π x y
theorem classReaches_def (π : V → V → ℝ) (C₁ C₂ : Set V) :
    ClassReaches π C₁ C₂ = (∃ x ∈ C₁, ∃ y ∈ C₂, Reaches π x y) := by rfl
@[simp, grind =] theorem classReaches_iff {π : V → V → ℝ} {C₁ C₂ : Set V} :
    ClassReaches π C₁ C₂ ↔ ∃ x ∈ C₁, ∃ y ∈ C₂, Reaches π x y := .rfl

/-- For irreducible classes `C₁` and `C₂`, existential reachability `∃ x ∈ C₁, ∃ y ∈ C₂, x → y` is
equivalent to universal reachability `∀ x ∈ C₁, ∀ y ∈ C₂, x → y`. -/
theorem IsIrreducibleClass.classReaches_iff_forall {π : V → V → ℝ} {C₁ C₂ : Set V}
    (h₁ : IsIrreducibleClass π C₁) (h₂ : IsIrreducibleClass π C₂) :
    ClassReaches π C₁ C₂ ↔ ∀ x ∈ C₁, ∀ y ∈ C₂, Reaches π x y := by
  refine ⟨fun ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ x hx y hy ↦ ?_, fun hall ↦ ?_⟩
  · exact ((h₁.communicates hx hx₀).1.trans hxy₀).trans (h₂.communicates hy₀ hy).1
  · obtain ⟨x₀, hx₀⟩ := h₁.nonempty
    obtain ⟨y₀, hy₀⟩ := h₂.nonempty
    exact ⟨x₀, hx₀, y₀, hy₀, hall x₀ hx₀ y₀ hy₀⟩

/-- Bundled carrier of irreducible classes of `π`, ordered by `ClassReaches π` without conflicting
with set-inclusion `Subtype.partialOrder`. -/
@[ext]
structure IrreducibleClass (π : V → V → ℝ) where
  /-- Underlying set of states of the irreducible class. -/
  carrier : Set V
  /-- Proof that `carrier` is an irreducible class for `π`. -/
  isIrreducibleClass : IsIrreducibleClass π carrier

/-- Construct a bundled `IrreducibleClass π` from a state `x : V`. -/
def IrreducibleClass.ofState (π : V → V → ℝ) (x : V) : IrreducibleClass π :=
  ⟨irreducibleClass π x, isIrreducibleClass_irreducibleClass π x⟩
@[simp] theorem IrreducibleClass.carrier_ofState (π : V → V → ℝ) (x : V) :
    (IrreducibleClass.ofState π x).carrier = irreducibleClass π x := by rfl

/-- Every bundled irreducible class is of the form `IrreducibleClass.ofState π x` for some `x`. -/
theorem IrreducibleClass.surjective_ofState (π : V → V → ℝ) :
    Function.Surjective (IrreducibleClass.ofState π) := fun C ↦ by
  obtain ⟨x, hx⟩ := C.isIrreducibleClass; exact ⟨x, IrreducibleClass.ext hx.symm⟩

/-- On an at most countable state space `V`, `IrreducibleClass π` is at most countable. -/
instance instCountableIrreducibleClass [Countable V] (π : V → V → ℝ) :
    Countable (IrreducibleClass π) := (IrreducibleClass.surjective_ofState π).countable

/-- On a finite state space `V`, `IrreducibleClass π` is finite. -/
instance instFiniteIrreducibleClass [Finite V] (π : V → V → ℝ) :
    Finite (IrreducibleClass π) := Finite.of_surjective _ (IrreducibleClass.surjective_ofState π)

/-- The set of all irreducible classes of `π` forms a partially ordered set under `ClassReaches π`.
-/
instance instPartialOrderIrreducibleClass (π : V → V → ℝ) :
    PartialOrder (IrreducibleClass π) where
  le C₁ C₂ := ClassReaches π C₁.carrier C₂.carrier
  le_refl C := by
    obtain ⟨x, hx⟩ := C.isIrreducibleClass.nonempty; exact ⟨x, hx, x, hx, .refl x⟩
  le_trans C₁ C₂ C₃ h₁₂ h₂₃ := by
    obtain ⟨x, hx, y₁, hy₁, hxy₁⟩ := h₁₂
    obtain ⟨y₂, hy₂, z, hz, hy₂z⟩ := h₂₃
    exact ⟨x, hx, z, hz, (hxy₁.trans (C₂.isIrreducibleClass.communicates hy₁ hy₂).1).trans hy₂z⟩
  le_antisymm C₁ C₂ h₁₂ h₂₁ := by
    apply IrreducibleClass.ext
    obtain ⟨x, hx₁⟩ := C₁.isIrreducibleClass.nonempty
    obtain ⟨y, hy₂⟩ := C₂.isIrreducibleClass.nonempty
    rw [C₁.isIrreducibleClass.eq_irreducibleClass hx₁,
      C₂.isIrreducibleClass.eq_irreducibleClass hy₂, irreducibleClass_eq_iff]
    exact ⟨(C₁.isIrreducibleClass.classReaches_iff_forall C₂.isIrreducibleClass).mp h₁₂ x hx₁ y hy₂,
      (C₂.isIrreducibleClass.classReaches_iff_forall C₁.isIrreducibleClass).mp h₂₁ y hy₂ x hx₁⟩

@[simp, grind =] theorem irreducibleClass_le_iff {π : V → V → ℝ}
    {C₁ C₂ : IrreducibleClass π} : C₁ ≤ C₂ ↔ ClassReaches π C₁.carrier C₂.carrier := by rfl

theorem IrreducibleClass.ofState_le_ofState_iff {π : V → V → ℝ} {x y : V} :
    IrreducibleClass.ofState π x ≤ IrreducibleClass.ofState π y ↔ Reaches π x y := by
  rw [irreducibleClass_le_iff, carrier_ofState, carrier_ofState,
    (isIrreducibleClass_irreducibleClass π x).classReaches_iff_forall
      (isIrreducibleClass_irreducibleClass π y)]
  exact ⟨fun h ↦ h x (mem_irreducibleClass_self x) y (mem_irreducibleClass_self y),
    fun hxy _ ha _ hb ↦ (ha.2.trans hxy).trans hb.1⟩

@[simp] theorem IrreducibleClass.ofState_eq_ofState_iff {π : V → V → ℝ} {x y : V} :
    IrreducibleClass.ofState π x = IrreducibleClass.ofState π y ↔ Communicates π x y := by
  rw [IrreducibleClass.ext_iff, carrier_ofState, carrier_ofState, irreducibleClass_eq_iff]

/-- Canonical `PartialOrder` on the quotient `Quotient (communicatesSetoid π)` induced by
`Reaches π`. -/
instance instPartialOrderQuotientCommunicates (π : V → V → ℝ) :
    PartialOrder (Quotient (communicatesSetoid π)) where
  le := Quotient.lift₂ (Reaches π) fun _ _ _ _ hx hy ↦
    have hx' := communicates_iff.mp (communicatesSetoid_rel.mp hx)
    have hy' := communicates_iff.mp (communicatesSetoid_rel.mp hy)
    propext ⟨fun h ↦ hx'.2.trans (h.trans hy'.1), fun h ↦ hx'.1.trans (h.trans hy'.2)⟩
  le_refl := Quotient.ind fun x ↦ Reaches.refl x
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ ↦
    Quotient.sound (communicatesSetoid_rel.mpr (communicates_iff.mpr ⟨h₁, h₂⟩))

@[simp] theorem quotientCommunicates_mk_eq_mk_iff {π : V → V → ℝ} {x y : V} :
    (⟦x⟧ : Quotient (communicatesSetoid π)) = ⟦y⟧ ↔ Communicates π x y := Quotient.eq
@[simp] theorem quotientCommunicates_mk_le_mk_iff {π : V → V → ℝ} {x y : V} :
    (⟦x⟧ : Quotient (communicatesSetoid π)) ≤ ⟦y⟧ ↔ Reaches π x y := by rfl

/-- Order isomorphism between `Quotient (communicatesSetoid π)` and the poset of irreducible
classes `IrreducibleClass π`. -/
noncomputable def quotientCommunicatesOrderIso (π : V → V → ℝ) :
    Quotient (communicatesSetoid π) ≃o IrreducibleClass π where
  toFun := Quotient.lift (IrreducibleClass.ofState π)
    fun _ _ h ↦ IrreducibleClass.ext (irreducibleClass_eq_iff.mpr (communicatesSetoid_rel.mp h))
  invFun C := ⟦C.isIrreducibleClass.nonempty.some⟧
  left_inv q := Quotient.inductionOn q fun x ↦ Quotient.sound <| communicatesSetoid_rel.mpr
    ((IrreducibleClass.ofState π x).isIrreducibleClass.nonempty.some_mem).symm
  right_inv C := IrreducibleClass.ext
    (C.isIrreducibleClass.eq_irreducibleClass C.isIrreducibleClass.nonempty.some_mem).symm
  map_rel_iff' {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦
    IrreducibleClass.ofState_le_ofState_iff

@[simp] theorem quotientCommunicatesOrderIso_apply_mk (π : V → V → ℝ) (x : V) :
    (quotientCommunicatesOrderIso π ⟦x⟧).carrier = irreducibleClass π x := by rfl

theorem quotientCommunicatesOrderIso_symm_eq_mk {π : V → V → ℝ}
    (C : IrreducibleClass π) {x : V} (hx : x ∈ C.carrier) :
    (quotientCommunicatesOrderIso π).symm C = ⟦x⟧ := by
  apply (quotientCommunicatesOrderIso π).injective
  rw [OrderIso.apply_symm_apply]
  exact IrreducibleClass.ext (C.isIrreducibleClass.eq_irreducibleClass hx)

@[simp] theorem quotientCommunicatesOrderIso_symm_ofState (π : V → V → ℝ) (x : V) :
    (quotientCommunicatesOrderIso π).symm (IrreducibleClass.ofState π x) = ⟦x⟧ :=
  quotientCommunicatesOrderIso_symm_eq_mk _ (mem_irreducibleClass_self x)

/-- An *essential class* (or *absorbing class*) is a maximal element in the poset of irreducible
classes with respect to `ClassReaches π`. -/
def IsEssentialClass (π : V → V → ℝ) (C : Set V) : Prop :=
  IsIrreducibleClass π C ∧ ∀ C', IsIrreducibleClass π C' → ClassReaches π C C' → C' = C
theorem isEssentialClass_def (π : V → V → ℝ) (C : Set V) :
    IsEssentialClass π C =
      (IsIrreducibleClass π C ∧ ∀ C', IsIrreducibleClass π C' → ClassReaches π C C' → C' = C) := by
  rfl
@[simp, grind =] theorem isEssentialClass_iff {π : V → V → ℝ} {C : Set V} :
    IsEssentialClass π C ↔
      IsIrreducibleClass π C ∧ ∀ C', IsIrreducibleClass π C' → ClassReaches π C C' → C' = C :=
  .rfl

/-- Every essential class is an irreducible class. -/
theorem IsEssentialClass.isIrreducibleClass {π : V → V → ℝ} {C : Set V}
    (hC : IsEssentialClass π C) : IsIrreducibleClass π C := hC.1

/-- Poset-maximality characterization of `IsEssentialClass π C` in `IrreducibleClass π`. -/
theorem isEssentialClass_iff_maximal {π : V → V → ℝ} {C : Set V} :
    IsEssentialClass π C ↔
      ∃ hC : IsIrreducibleClass π C,
        Maximal (fun _ : IrreducibleClass π ↦ True) ⟨C, hC⟩ := by
  refine ⟨fun ⟨hC, hmax⟩ ↦ ⟨hC, trivial, fun D _ hCD ↦ ?_⟩,
    fun ⟨hC, _, hmax⟩ ↦ ⟨hC, fun C' hC' h ↦ ?_⟩⟩
  · exact le_of_eq (IrreducibleClass.ext (hmax D.carrier D.isIrreducibleClass hCD))
  · let D : IrreducibleClass π := ⟨C', hC'⟩
    have hle : (⟨C, hC⟩ : IrreducibleClass π) ≤ D := h
    exact congrArg IrreducibleClass.carrier (le_antisymm hle (hmax trivial hle)).symm

/-- `irreducibleClass π x` is an essential class if and only if `Reaches π x y → Reaches π y x` for
every `y : V`. -/
theorem isEssentialClass_irreducibleClass_iff {π : V → V → ℝ} {x : V} :
    IsEssentialClass π (irreducibleClass π x) ↔ ∀ y, Reaches π x y → Reaches π y x := by
  refine ⟨fun ⟨_, hmax⟩ y hxy ↦ ?_, fun hret ↦ ⟨isIrreducibleClass_irreducibleClass π x, ?_⟩⟩
  · have heq := hmax (irreducibleClass π y) (isIrreducibleClass_irreducibleClass π y)
      ⟨x, mem_irreducibleClass_self x, y, mem_irreducibleClass_self y, hxy⟩
    have hx_mem : x ∈ irreducibleClass π y := heq.symm ▸ mem_irreducibleClass_self x
    exact hx_mem.1
  · rintro C' ⟨y, rfl⟩ hreach
    have hxy : Reaches π x y :=
      ((isIrreducibleClass_irreducibleClass π x).classReaches_iff_forall
        (isIrreducibleClass_irreducibleClass π y)).mp hreach
        x (mem_irreducibleClass_self x) y (mem_irreducibleClass_self y)
    exact (irreducibleClass_eq_iff.mpr ⟨hxy, hret y hxy⟩).symm

/-- A state `x : V` belongs to an essential class if and only if `Reaches π x y → Reaches π y x`
for every `y : V`. -/
theorem exists_isEssentialClass_mem_iff {π : V → V → ℝ} {x : V} :
    (∃ C, IsEssentialClass π C ∧ x ∈ C) ↔ ∀ y, Reaches π x y → Reaches π y x := by
  refine ⟨fun ⟨C, hC, hx⟩ ↦ ?_, fun h ↦
    ⟨irreducibleClass π x, isEssentialClass_irreducibleClass_iff.mpr h,
      mem_irreducibleClass_self x⟩⟩
  rw [hC.1.eq_irreducibleClass hx] at hC
  exact isEssentialClass_irreducibleClass_iff.mp hC

end ClassPosetAndEssentialClasses

section ClosedSetsAndAbsorbingStates
variable {V : Type*}

/-- A subset `W ⊆ V` is *closed* for `π` if no state outside `W` is reachable from any state in
`W`. -/
def IsClosedStateSet (π : V → V → ℝ) (W : Set V) : Prop := ∀ x ∈ W, ∀ y, Reaches π x y → y ∈ W
theorem isClosedStateSet_def (π : V → V → ℝ) (W : Set V) :
    IsClosedStateSet π W = ∀ x ∈ W, ∀ y, Reaches π x y → y ∈ W := by rfl
@[simp, grind =] theorem isClosedStateSet_iff {π : V → V → ℝ} {W : Set V} :
    IsClosedStateSet π W ↔ ∀ x ∈ W, ∀ y, Reaches π x y → y ∈ W := .rfl

/-- A subset `W ⊆ V` is closed under reachability if and only if it is closed under one-step edges
`AdjStep π`. -/
theorem isClosedStateSet_iff_forall_adjStep {π : V → V → ℝ} {W : Set V} :
    IsClosedStateSet π W ↔ ∀ x ∈ W, ∀ y, AdjStep π x y → y ∈ W := by
  refine ⟨fun h x hx y hxy ↦ h x hx y hxy.reaches, fun h x hx y hxy ↦ ?_⟩
  induction hxy with
  | refl => exact hx
  | tail _ hstep ih => exact h _ ih _ hstep

theorem IsClosedStateSet.mem_of_reaches {π : V → V → ℝ} {W : Set V}
    (hW : IsClosedStateSet π W) {x y : V} (hx : x ∈ W) (hxy : Reaches π x y) : y ∈ W :=
  hW x hx y hxy

theorem IsClosedStateSet.mem_of_adjStep {π : V → V → ℝ} {W : Set V}
    (hW : IsClosedStateSet π W) {x y : V} (hx : x ∈ W) (hxy : AdjStep π x y) : y ∈ W :=
  hW.mem_of_reaches hx hxy.reaches

/-- Every `n`-step matrix power vanishes from a closed state set `W` to its complement `Wᶜ`. -/
theorem IsClosedStateSet.transMatPow_eq_zero_of_notMem {π : V → V → ℝ} {W : Set V}
    (hW : IsClosedStateSet π W) {x y : V} (hx : x ∈ W) (hy : y ∉ W) (n : ℕ) :
    transMatPow π n x y = 0 := by
  induction n generalizing x with
  | zero => exact transMatPow_zero_of_ne π fun hxy ↦ hy (hxy ▸ hx)
  | succ n ih =>
    have hzero : (fun z ↦ π x z * transMatPow π n z y) = fun _ ↦ 0 := funext fun z ↦ by
      by_cases hxz : π x z = 0
      · rw [hxz, zero_mul]
      · rw [ih (isClosedStateSet_iff_forall_adjStep.mp hW x hx z hxz), mul_zero]
    rw [transMatPow_succ, hzero, tsum_zero]

/-- An irreducible class is essential if and only if it is closed as a state set. -/
theorem isEssentialClass_iff_isClosedStateSet {π : V → V → ℝ} {C : Set V} :
    IsEssentialClass π C ↔ IsIrreducibleClass π C ∧ IsClosedStateSet π C := by
  refine ⟨fun hC ↦ ⟨hC.1, fun x hx y hxy ↦ ?_⟩,
    fun ⟨hC, hclosed⟩ ↦ ⟨hC, fun C' hC' hreach ↦ ?_⟩⟩
  · have hret := (exists_isEssentialClass_mem_iff.mp ⟨C, hC, hx⟩) y hxy
    rw [hC.1.eq_irreducibleClass hx]
    exact ⟨hxy, hret⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hreach
    exact (hC'.eq_irreducibleClass hy).trans (hC.eq_irreducibleClass (hclosed x hx y hxy)).symm

/-- Every essential class is a closed state set. -/
theorem IsEssentialClass.isClosedStateSet {π : V → V → ℝ} {C : Set V}
    (hC : IsEssentialClass π C) : IsClosedStateSet π C :=
  (isEssentialClass_iff_isClosedStateSet.mp hC).2

/-- A single state `x : V` is *absorbing* if `{x}` is a closed state set. -/
def IsAbsorbingState (π : V → V → ℝ) (x : V) : Prop := IsClosedStateSet π {x}
theorem isAbsorbingState_def (π : V → V → ℝ) (x : V) :
    IsAbsorbingState π x = IsClosedStateSet π {x} := by rfl
theorem isAbsorbingState_iff {π : V → V → ℝ} {x : V} :
    IsAbsorbingState π x ↔ IsClosedStateSet π {x} := .rfl

/-- `x` is absorbing if and only if `π x y = 0` for every `y ≠ x`. -/
theorem isAbsorbingState_iff_forall_ne_eq_zero {π : V → V → ℝ} {x : V} :
    IsAbsorbingState π x ↔ ∀ y, y ≠ x → π x y = 0 := by
  classical
  rw [isAbsorbingState_def, isClosedStateSet_iff_forall_adjStep]
  simp only [Set.mem_singleton_iff, forall_eq, adjStep_iff, ne_eq]
  exact ⟨fun h y hy ↦ by_contra fun hne ↦ hy (h y hne),
    fun h y hne ↦ by_contra fun hy ↦ hne (h y hy)⟩

/-- For a transition matrix `π`, `x` is absorbing if and only if `π x x = 1`. -/
theorem IsTransitionMatrix.isAbsorbingState_iff_eq_one {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) {x : V} :
    IsAbsorbingState π x ↔ π x x = 1 := by
  rw [isAbsorbingState_iff_forall_ne_eq_zero]
  refine ⟨fun h ↦ ?_, fun hx y hyx ↦ ?_⟩
  · have htsum := hπ.tsum_eq_one x
    rwa [tsum_eq_single x (fun y hy ↦ h y hy)] at htsum
  · classical
    have hpair : ∑ z ∈ ({x, y} : Finset V), π x z ≤ ∑' z, π x z :=
      (hπ.summable x).sum_le_tsum ({x, y} : Finset V) fun z _ ↦ hπ.nonneg x z
    rw [Finset.sum_pair hyx.symm, hx, hπ.tsum_eq_one x] at hpair
    linarith [hπ.nonneg x y]

/-- At an absorbing state `x` of a transition matrix `π`, `transMatPow π n x x = 1` for all `n`. -/
theorem IsAbsorbingState.transMatPow_self {π : V → V → ℝ} (hπ : IsTransitionMatrix π)
    {x : V} (hx : IsAbsorbingState π x) (n : ℕ) : transMatPow π n x x = 1 := by
  induction n with
  | zero => exact transMatPow_zero_self π x
  | succ n ih =>
    rw [transMatPow_succ, tsum_eq_single x (fun z hzx ↦ by
      rw [isAbsorbingState_iff_forall_ne_eq_zero.mp hx z hzx, zero_mul]),
      hπ.isAbsorbingState_iff_eq_one.mp hx, ih, mul_one]

/-- From an absorbing state `x`, `transMatPow π n x y = 0` for every `y ≠ x` and `n : ℕ`. -/
theorem IsAbsorbingState.transMatPow_eq_zero_of_ne {π : V → V → ℝ} {x y : V}
    (hx : IsAbsorbingState π x) (hyx : y ≠ x) (n : ℕ) : transMatPow π n x y = 0 :=
  hx.transMatPow_eq_zero_of_notMem (Set.mem_singleton x) (by simpa using hyx) n

/-- At an absorbing state `x` of a transition matrix `π`, every `n`-step power satisfies
`transMatPow π n x x = 1` and `y ≠ x → transMatPow π n x y = 0`. -/
theorem IsAbsorbingState.transMatPow_eq {π : V → V → ℝ} (hπ : IsTransitionMatrix π)
    {x : V} (hx : IsAbsorbingState π x) (n : ℕ) (y : V) :
    transMatPow π n x x = 1 ∧ (y ≠ x → transMatPow π n x y = 0) :=
  ⟨hx.transMatPow_self hπ n, fun hyx ↦ hx.transMatPow_eq_zero_of_ne hyx n⟩

/-- Absence of non-absorbing self-loops: `0 < π x x ↔ π x x = 1` for every state `x` (self-loops
occur only at absorbing states). -/
def HasNoNonAbsorbingLoops (π : V → V → ℝ) : Prop := ∀ x, 0 < π x x ↔ π x x = 1
theorem hasNoNonAbsorbingLoops_def (π : V → V → ℝ) :
    HasNoNonAbsorbingLoops π = ∀ x, 0 < π x x ↔ π x x = 1 := by rfl
@[simp, grind =] theorem hasNoNonAbsorbingLoops_iff {π : V → V → ℝ} :
    HasNoNonAbsorbingLoops π ↔ ∀ x, 0 < π x x ↔ π x x = 1 := .rfl

/-- For a transition matrix `π`, `HasNoNonAbsorbingLoops π` holds if and only if every state with a
self-loop `AdjStep π x x` is absorbing. -/
theorem IsTransitionMatrix.hasNoNonAbsorbingLoops_iff_isAbsorbingState {π : V → V → ℝ}
    (hπ : IsTransitionMatrix π) :
    HasNoNonAbsorbingLoops π ↔ ∀ x, AdjStep π x x ↔ IsAbsorbingState π x :=
  forall_congr' fun x ↦ by rw [hπ.adjStep_iff_pos, hπ.isAbsorbingState_iff_eq_one]

end ClosedSetsAndAbsorbingStates

end Papers.arxiv_2406_17344

end
