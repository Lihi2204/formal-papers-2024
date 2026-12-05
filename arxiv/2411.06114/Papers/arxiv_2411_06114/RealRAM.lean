module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
public import Papers.arxiv_2411_06114.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-RAM Cost Model and Core Algorithmic Primitives

Defines an exact real-RAM computational model on `Cslib.FreeM` (`Cslib.Algorithms.Lean.Query.FreeM`)
counting unit-cost real arithmetic, square roots, comparisons, and control steps, together with
reusable verified subroutines built directly on `CslibFrontier`'s merge sort and binary search:

## Main definitions

- `RealRAMOp` and `RealRAMOp.honest`: primitive real-RAM operations (`add`, `sub`, `mul`, `div`,
  `sqrt`, `le`, `step`) and their exact real semantics.
- `RealRAM α`, `ramEval`, `ramSteps`: real-RAM monadic programs, exact output, and step count.
- `rMergeSort`: `O(m log m)` comparison sort via `List.mergeSortM`.
- `rMinLinearAbsSum1D`: `O(m log m)` exact global minimizer of `c₀ + c₁ t + ∑ |aᵢ t + bᵢ|` via
  `rMergeSort` and `Cslib.Query.lowerBoundBy`.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Real-RAM Cost Model on `Cslib.FreeM` -/

/-- Primitive unit-cost operations of the exact real-RAM model. -/
public inductive RealRAMOp : Type → Type
  | add : ℝ → ℝ → RealRAMOp ℝ
  | sub : ℝ → ℝ → RealRAMOp ℝ
  | mul : ℝ → ℝ → RealRAMOp ℝ
  | div : ℝ → ℝ → RealRAMOp ℝ
  | sqrt : ℝ → RealRAMOp ℝ
  | le : ℝ → ℝ → RealRAMOp Bool
  | step : RealRAMOp Unit

/-- Honest exact-real oracle for `RealRAMOp`. -/
public noncomputable def RealRAMOp.honest : {ι : Type} → RealRAMOp ι → ι
  | _, .add x y => x + y
  | _, .sub x y => x - y
  | _, .mul x y => x * y
  | _, .div x y => x / y
  | _, .sqrt x => Real.sqrt x
  | _, .le x y => by classical exact decide (x ≤ y)
  | _, .step => ()

/-- A real-RAM program returning a value of type `α`. -/
public abbrev RealRAM (α : Type) : Type 1 :=
  Cslib.FreeM RealRAMOp α

/-- Exact real-RAM evaluation under the honest oracle. -/
public noncomputable def ramEval {α : Type} (p : RealRAM α) : α :=
  p.eval RealRAMOp.honest

/-- Exact real-RAM step count (number of primitive operations executed). -/
public noncomputable def ramSteps {α : Type} (p : RealRAM α) : ℕ :=
  p.countQueries RealRAMOp.honest

@[simp] public theorem ramEval_pure {α : Type} (a : α) : ramEval (pure a) = a :=
  Cslib.FreeM.eval_pure RealRAMOp.honest a

@[simp] public theorem ramEval_bind {α β : Type} (t : RealRAM α) (f : α → RealRAM β) :
    ramEval (t >>= f) = ramEval (f (ramEval t)) :=
  Cslib.FreeM.eval_bind RealRAMOp.honest t f

@[simp] public theorem ramEval_map {α β : Type} (f : α → β) (t : RealRAM α) :
    ramEval (f <$> t) = f (ramEval t) :=
  Cslib.FreeM.eval_map RealRAMOp.honest t f

@[simp] public theorem ramSteps_pure {α : Type} (a : α) : ramSteps (pure a) = 0 :=
  Cslib.FreeM.countQueries_pure RealRAMOp.honest a

@[simp] public theorem ramSteps_bind {α β : Type} (t : RealRAM α) (f : α → RealRAM β) :
    ramSteps (t >>= f) = ramSteps t + ramSteps (f (ramEval t)) :=
  Cslib.FreeM.countQueries_bind RealRAMOp.honest t f

@[simp] public theorem ramSteps_map {α β : Type} (f : α → β) (t : RealRAM α) :
    ramSteps (f <$> t) = ramSteps t :=
  Cslib.FreeM.countQueries_map RealRAMOp.honest t f

@[simp] public theorem ramEval_ite {α : Type} (P : Prop) [Decidable P] (p q : RealRAM α) :
    ramEval (if P then p else q) = if P then ramEval p else ramEval q := by
  split_ifs <;> rfl

@[simp] public theorem ramSteps_ite {α : Type} (P : Prop) [Decidable P] (p q : RealRAM α) :
    ramSteps (if P then p else q) = if P then ramSteps p else ramSteps q := by
  split_ifs <;> rfl

/-- Real-RAM addition. -/
public def rAdd (x y : ℝ) : RealRAM ℝ := Cslib.FreeM.lift (.add x y)

/-- Real-RAM subtraction. -/
public def rSub (x y : ℝ) : RealRAM ℝ := Cslib.FreeM.lift (.sub x y)

/-- Real-RAM multiplication. -/
public def rMul (x y : ℝ) : RealRAM ℝ := Cslib.FreeM.lift (.mul x y)

/-- Real-RAM division. -/
public def rDiv (x y : ℝ) : RealRAM ℝ := Cslib.FreeM.lift (.div x y)

/-- Real-RAM square root. -/
public def rSqrt (x : ℝ) : RealRAM ℝ := Cslib.FreeM.lift (.sqrt x)

/-- Real-RAM comparison `x ≤ y`. -/
public def rLe (x y : ℝ) : RealRAM Bool := Cslib.FreeM.lift (.le x y)

/-- Real-RAM unit control/bookkeeping step. -/
public def rStep : RealRAM Unit := Cslib.FreeM.lift .step

public theorem ramEval_rAdd (x y : ℝ) : ramEval (rAdd x y) = x + y := by
  simp [ramEval, rAdd, RealRAMOp.honest]

public theorem ramEval_rSub (x y : ℝ) : ramEval (rSub x y) = x - y := by
  simp [ramEval, rSub, RealRAMOp.honest]

public theorem ramEval_rMul (x y : ℝ) : ramEval (rMul x y) = x * y := by
  simp [ramEval, rMul, RealRAMOp.honest]

public theorem ramEval_rDiv (x y : ℝ) : ramEval (rDiv x y) = x / y := by
  simp [ramEval, rDiv, RealRAMOp.honest]

public theorem ramEval_rSqrt (x : ℝ) : ramEval (rSqrt x) = Real.sqrt x := by
  simp [ramEval, rSqrt, RealRAMOp.honest]

public theorem ramEval_rLe (x y : ℝ) :
    ramEval (rLe x y) = (by classical exact decide (x ≤ y)) := by
  simp [ramEval, rLe, RealRAMOp.honest]

public theorem ramEval_rLe_eq_true (x y : ℝ) : ramEval (rLe x y) = true ↔ x ≤ y := by
  classical
  rw [ramEval_rLe]
  simp

public theorem ramEval_rLe_eq_false (x y : ℝ) : ramEval (rLe x y) = false ↔ y < x := by
  classical
  rw [ramEval_rLe]
  simp

public theorem ramEval_rStep : ramEval rStep = () := by
  simp [ramEval, rStep, RealRAMOp.honest]

public theorem ramSteps_rAdd (x y : ℝ) : ramSteps (rAdd x y) = 1 := by simp [ramSteps, rAdd]
public theorem ramSteps_rSub (x y : ℝ) : ramSteps (rSub x y) = 1 := by simp [ramSteps, rSub]
public theorem ramSteps_rMul (x y : ℝ) : ramSteps (rMul x y) = 1 := by simp [ramSteps, rMul]
public theorem ramSteps_rDiv (x y : ℝ) : ramSteps (rDiv x y) = 1 := by simp [ramSteps, rDiv]
public theorem ramSteps_rSqrt (x : ℝ) : ramSteps (rSqrt x) = 1 := by simp [ramSteps, rSqrt]
public theorem ramSteps_rLe (x y : ℝ) : ramSteps (rLe x y) = 1 := by simp [ramSteps, rLe]
public theorem ramSteps_rStep : ramSteps rStep = 1 := by simp [ramSteps, rStep]

/-- Real-RAM negation `-x`. -/
public def rNeg (x : ℝ) : RealRAM ℝ := rSub 0 x

public theorem ramEval_rNeg (x : ℝ) : ramEval (rNeg x) = -x := by
  simp [rNeg, ramEval_rSub]

public theorem ramSteps_rNeg (x : ℝ) : ramSteps (rNeg x) = 1 := by
  simp [rNeg, ramSteps_rSub]

/-- Real-RAM absolute value `|x|`. -/
public def rAbs (x : ℝ) : RealRAM ℝ := do
  let b ← rLe 0 x
  if b then pure x else rNeg x

public theorem ramEval_rAbs (x : ℝ) : ramEval (rAbs x) = |x| := by
  classical
  simp only [rAbs, ramEval_bind, ramEval_rLe]
  split_ifs with h
  · rw [ramEval_pure]
    exact (abs_of_nonneg (of_decide_eq_true h)).symm
  · rw [ramEval_rNeg]
    have hlt : x < 0 := not_le.mp (of_decide_eq_false (Bool.eq_false_iff.mpr h))
    exact (abs_of_neg hlt).symm

public theorem ramSteps_rAbs_le (x : ℝ) : ramSteps (rAbs x) ≤ 2 := by
  simp only [rAbs, ramSteps_bind, ramSteps_rLe]
  split_ifs
  · simp
  · simp [ramSteps_rNeg]

/-- Real-RAM test for equality `x = y` (`x ≤ y ∧ y ≤ x`). -/
public def rEq (x y : ℝ) : RealRAM Bool := do
  let b₁ ← rLe x y
  let b₂ ← rLe y x
  pure (b₁ && b₂)

public theorem ramEval_rEq_eq_true (x y : ℝ) : ramEval (rEq x y) = true ↔ x = y := by
  classical
  simp only [rEq, ramEval_bind, ramEval_pure, Bool.and_eq_true,
    ramEval_rLe_eq_true]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, le_of_eq h.symm⟩⟩

public theorem ramEval_rEq_eq_false (x y : ℝ) : ramEval (rEq x y) = false ↔ x ≠ y := by
  rw [Bool.eq_false_iff, ne_eq, ramEval_rEq_eq_true]

public theorem ramSteps_rEq (x y : ℝ) : ramSteps (rEq x y) = 2 := by
  simp [rEq, ramSteps_rLe]

/-! ### Tabulation, Vector Operations, and List Loops in `RealRAM` -/

/-- Build a function `Fin k → α` in `RealRAM` by evaluating `f i` for `i = 0, ..., k - 1`. -/
public def rTabulate {α : Type} : (k : ℕ) → (Fin k → RealRAM α) → RealRAM (Fin k → α)
  | 0, _ => pure Fin.elim0
  | k + 1, f => do
    let rest ← rTabulate k (fun i => f i.castSucc)
    let last ← f (Fin.last k)
    pure (Fin.snoc rest last)

public theorem ramEval_rTabulate {α : Type} :
    ∀ (k : ℕ) (f : Fin k → RealRAM α),
      ramEval (rTabulate k f) = fun i => ramEval (f i)
  | 0, _ => by
      funext i; exact Fin.elim0 i
  | k + 1, f => by
      simp only [rTabulate, ramEval_bind, ramEval_pure]
      rw [ramEval_rTabulate k (fun i => f i.castSucc)]
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp

public theorem ramSteps_rTabulate {α : Type} :
    ∀ (k : ℕ) (f : Fin k → RealRAM α),
      ramSteps (rTabulate k f) = ∑ i : Fin k, ramSteps (f i)
  | 0, _ => by simp [rTabulate]
  | k + 1, f => by
      simp only [rTabulate, ramSteps_bind, ramSteps_pure,
        add_zero]
      rw [ramSteps_rTabulate k (fun i => f i.castSucc), Fin.sum_univ_castSucc]

public theorem ramSteps_rTabulate_le {α : Type} {k c : ℕ} {f : Fin k → RealRAM α}
    (hf : ∀ i, ramSteps (f i) ≤ c) :
    ramSteps (rTabulate k f) ≤ k * c := by
  rw [ramSteps_rTabulate]
  calc
    ∑ i : Fin k, ramSteps (f i) ≤ ∑ _i : Fin k, c := Finset.sum_le_sum fun i _ => hf i
    _ = k * c := by simp

/-- Real-RAM sum of `Fin k → ℝ`. -/
public def rFinSum : (k : ℕ) → (Fin k → ℝ) → RealRAM ℝ
  | 0, _ => pure 0
  | k + 1, f => do
    let s ← rFinSum k (fun i => f i.castSucc)
    rAdd s (f (Fin.last k))

public theorem ramEval_rFinSum :
    ∀ (k : ℕ) (f : Fin k → ℝ), ramEval (rFinSum k f) = ∑ i : Fin k, f i
  | 0, _ => by simp [rFinSum]
  | k + 1, f => by
      simp only [rFinSum, ramEval_bind, ramEval_rAdd]
      rw [ramEval_rFinSum k (fun i => f i.castSucc), Fin.sum_univ_castSucc]

public theorem ramSteps_rFinSum :
    ∀ (k : ℕ) (f : Fin k → ℝ), ramSteps (rFinSum k f) = k
  | 0, _ => by simp [rFinSum]
  | k + 1, f => by
      simp only [rFinSum, ramSteps_bind, ramSteps_rAdd]
      rw [ramSteps_rFinSum k (fun i => f i.castSucc)]

/-- Real-RAM dot product `∑ i : Fin d, u i * v i`. -/
public def rDot {d : ℕ} (u v : Fin d → ℝ) : RealRAM ℝ := do
  let prods ← rTabulate d (fun i => rMul (u i) (v i))
  rFinSum d prods

public theorem ramEval_rDot {d : ℕ} (u v : Fin d → ℝ) :
    ramEval (rDot u v) = ∑ i : Fin d, u i * v i := by
  simp only [rDot, ramEval_bind, ramEval_rTabulate, ramEval_rMul, ramEval_rFinSum]

public theorem ramEval_rDot_inner {d : ℕ} (u v : Point d) :
    ramEval (rDot u v) = inner ℝ u v := by
  rw [ramEval_rDot, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [RCLike.inner_apply, conj_trivial]
  ring

public theorem ramSteps_rDot {d : ℕ} (u v : Fin d → ℝ) :
    ramSteps (rDot u v) = 2 * d := by
  simp only [rDot, ramSteps_bind, ramSteps_rTabulate, ramSteps_rMul,
    ramSteps_rFinSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- Real-RAM Euclidean norm `‖u‖ = √(∑ i, u i ^ 2)`. -/
public def rNorm {d : ℕ} (u : Fin d → ℝ) : RealRAM ℝ := do
  let sq ← rDot u u
  rSqrt sq

public theorem ramEval_rNorm {d : ℕ} (u : Point d) :
    ramEval (rNorm u) = ‖u‖ := by
  simp only [rNorm, ramEval_bind, ramEval_rDot, ramEval_rSqrt, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs, sq_abs, sq]

public theorem ramSteps_rNorm {d : ℕ} (u : Fin d → ℝ) :
    ramSteps (rNorm u) = 2 * d + 1 := by
  simp only [rNorm, ramSteps_bind, ramSteps_rDot, ramSteps_rSqrt]

/-- Monadic list map in `RealRAM`. -/
public def rMap {α β : Type} (f : α → RealRAM β) : List α → RealRAM (List β)
  | [] => pure []
  | x :: xs => do
    let y ← f x
    let ys ← rMap f xs
    pure (y :: ys)

public theorem ramEval_rMap {α β : Type} (f : α → RealRAM β) :
    ∀ xs : List α, ramEval (rMap f xs) = xs.map (fun x => ramEval (f x))
  | [] => by simp [rMap]
  | x :: xs => by
      simp only [rMap, ramEval_bind, ramEval_pure, List.map_cons]
      rw [ramEval_rMap f xs]

public theorem ramSteps_rMap_le {α β : Type} {f : α → RealRAM β} {c : ℕ}
    (hf : ∀ x, ramSteps (f x) ≤ c) :
    ∀ xs : List α, ramSteps (rMap f xs) ≤ xs.length * c
  | [] => by simp [rMap]
  | x :: xs => by
      simp only [rMap, ramSteps_bind, ramSteps_pure, add_zero,
        List.length_cons]
      have h1 := hf x
      have h2 := ramSteps_rMap_le hf xs
      calc
        ramSteps (f x) + ramSteps (rMap f xs) ≤ c + xs.length * c := Nat.add_le_add h1 h2
        _ = (xs.length + 1) * c := by ring

/-- Monadic list fold in `RealRAM`. -/
public def rFoldl {α β : Type} (f : β → α → RealRAM β) : β → List α → RealRAM β
  | acc, [] => pure acc
  | acc, x :: xs => do
    let acc' ← f acc x
    rFoldl f acc' xs

public theorem ramEval_rFoldl {α β : Type} (f : β → α → RealRAM β) :
    ∀ (acc : β) (xs : List α),
      ramEval (rFoldl f acc xs) = xs.foldl (fun b a => ramEval (f b a)) acc
  | acc, [] => by simp [rFoldl]
  | acc, x :: xs => by
      simp only [rFoldl, ramEval_bind, List.foldl_cons]
      rw [ramEval_rFoldl f _ xs]

public theorem ramSteps_rFoldl_le {α β : Type} {f : β → α → RealRAM β} {c : ℕ}
    (hf : ∀ acc x, ramSteps (f acc x) ≤ c) :
    ∀ (acc : β) (xs : List α), ramSteps (rFoldl f acc xs) ≤ xs.length * c
  | acc, [] => by simp [rFoldl]
  | acc, x :: xs => by
      simp only [rFoldl, ramSteps_bind, List.length_cons]
      have h1 := hf acc x
      have h2 := ramSteps_rFoldl_le hf (ramEval (f acc x)) xs
      calc
        ramSteps (f acc x) + ramSteps (rFoldl f (ramEval (f acc x)) xs)
            ≤ c + xs.length * c := Nat.add_le_add h1 h2
        _ = (xs.length + 1) * c := by ring

/-! ### `O(m log m)` Merge Sort via `CslibFrontier` -/

/-- Exact real-RAM merge sort by a real key, backed by `List.mergeSortM`. -/
public def rMergeSort {α : Type} (key : α → ℝ) (xs : List α) : RealRAM (List α) :=
  List.mergeSortM xs (fun a b => rLe (key a) (key b))

public theorem ramEval_rMergeSort {α : Type} (key : α → ℝ) (xs : List α) :
    ramEval (rMergeSort key xs) =
      xs.mergeSort (fun a b => by classical exact decide (key a ≤ key b)) := by
  unfold ramEval rMergeSort
  rw [Cslib.Query.eval_mergeSortM]
  congr 1

public theorem ramSteps_rMergeSort_le {α : Type} (key : α → ℝ) (xs : List α) :
    ramSteps (rMergeSort key xs) ≤ xs.length * Nat.clog 2 xs.length := by
  unfold ramSteps rMergeSort
  exact Cslib.Query.mergeSortM_countQueries_le RealRAMOp.honest xs
    (fun a b => rLe (key a) (key b)) (fun a b => by simp [rLe])

public theorem ramEval_rMergeSort_perm {α : Type} (key : α → ℝ) (xs : List α) :
    (ramEval (rMergeSort key xs)).Perm xs := by
  rw [ramEval_rMergeSort]
  exact List.mergeSort_perm xs _

public theorem ramEval_rMergeSort_pairwise {α : Type} (key : α → ℝ) (xs : List α) :
    (ramEval (rMergeSort key xs)).Pairwise (fun a b => key a ≤ key b) := by
  classical
  rw [ramEval_rMergeSort]
  have hp := List.pairwise_mergeSort (l := xs)
    (le := fun a b => decide (key a ≤ key b))
    (by
      intro a b c hab hbc
      exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (by
      intro a b
      rw [Bool.or_eq_true]
      rcases le_total (key a) (key b) with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h))
  exact hp.imp (fun h => of_decide_eq_true h)

/-! ### `O(m log m)` 1D Piecewise-Linear Convex Minimization via `rMergeSort` & `lowerBoundBy` -/

/-- Exact objective `f(t) = c₀ + c₁ t + ∑_{(a, b) ∈ terms} |a t + b|`. -/
public def linearAbsEval (c₀ c₁ : ℝ) (terms : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  c₀ + c₁ * t + (terms.map (fun ab => |ab.1 * t + ab.2|)).sum

public theorem linearAbsEval_eq (c₀ c₁ : ℝ) (terms : List (ℝ × ℝ)) (t : ℝ) :
    linearAbsEval c₀ c₁ terms t =
      c₀ + c₁ * t + (terms.map (fun ab => |ab.1 * t + ab.2|)).sum := by
  rfl

/-- Output of `rMinLinearAbsSum1D`: either an exact global minimizer `t*`, or a certificate that
`f(t) → -∞` as `t → +∞` (`unboundedPos`) or `t → -∞` (`unboundedNeg`). -/
public inductive Min1DResult : Type
  | minAt (t : ℝ)
  | unboundedPos
  | unboundedNeg

/-- Convert affine terms `(a, b)` into weighted breakpoints `(r, w)` where `w = |a| > 0` and
`r = -b / a` (filtering out constant `a = 0` terms). -/
private def rBuildBreakpoints : List (ℝ × ℝ) → RealRAM (List (ℝ × ℝ))
  | [] => pure []
  | (a, b) :: rest => do
    let isZero ← rEq a 0
    let tail ← rBuildBreakpoints rest
    if isZero then
      pure tail
    else do
      let w ← rAbs a
      let nb ← rNeg b
      let r ← rDiv nb a
      pure ((r, w) :: tail)

private lemma ramSteps_rBuildBreakpoints_le :
    ∀ terms : List (ℝ × ℝ), ramSteps (rBuildBreakpoints terms) ≤ 6 * terms.length
  | [] => by simp [rBuildBreakpoints]
  | (a, b) :: rest => by
      simp only [rBuildBreakpoints, ramSteps_bind, ramSteps_rEq, List.length_cons]
      have htail := ramSteps_rBuildBreakpoints_le rest
      split_ifs
      · simp only [ramSteps_pure, add_zero]; omega
      · simp only [ramSteps_bind, ramSteps_pure, add_zero,
          ramSteps_rNeg, ramSteps_rDiv]
        have habs := ramSteps_rAbs_le a
        omega

private lemma rBuildBreakpoints_len_le :
    ∀ terms : List (ℝ × ℝ), (ramEval (rBuildBreakpoints terms)).length ≤ terms.length
  | [] => by simp [rBuildBreakpoints]
  | (a, b) :: rest => by
      simp only [rBuildBreakpoints, ramEval_bind, List.length_cons]
      have htail := rBuildBreakpoints_len_le rest
      split_ifs
      · simp only [ramEval_pure]; omega
      · simp only [ramEval_bind, ramEval_pure, List.length_cons]; omega

private lemma rBuildBreakpoints_weights_pos :
    ∀ terms : List (ℝ × ℝ), ∀ p ∈ ramEval (rBuildBreakpoints terms), 0 < p.2
  | [], _, hp => by simp [rBuildBreakpoints] at hp
  | (a, b) :: rest, p, hp => by
      simp only [rBuildBreakpoints, ramEval_bind] at hp
      split_ifs at hp with h
      · simp only [ramEval_pure] at hp
        exact rBuildBreakpoints_weights_pos rest p hp
      · simp only [ramEval_bind, ramEval_pure, ramEval_rAbs, ramEval_rNeg,
          ramEval_rDiv, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · have hne : a ≠ 0 := (ramEval_rEq_eq_false a 0).mp (Bool.eq_false_iff.mpr h)
          exact abs_pos.mpr hne
        · exact rBuildBreakpoints_weights_pos rest p hp'

private lemma rBuildBreakpoints_sum_eq (terms : List (ℝ × ℝ)) :
    ∃ C : ℝ, ∀ t : ℝ,
      (terms.map (fun ab => |ab.1 * t + ab.2|)).sum =
        C + ((ramEval (rBuildBreakpoints terms)).map (fun rw => rw.2 * |t - rw.1|)).sum := by
  induction terms with
  | nil => exact ⟨0, fun _ => by simp [rBuildBreakpoints]⟩
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    obtain ⟨C, hC⟩ := ih
    simp only [rBuildBreakpoints, ramEval_bind]
    split_ifs with h
    · refine ⟨|b| + C, fun t => ?_⟩
      have ha0 : a = 0 := (ramEval_rEq_eq_true a 0).mp h
      simp only [ramEval_pure, List.map_cons, List.sum_cons, ha0, zero_mul, zero_add]
      linarith [hC t]
    · refine ⟨C, fun t => ?_⟩
      have ha_ne : a ≠ 0 := (ramEval_rEq_eq_false a 0).mp (Bool.eq_false_iff.mpr h)
      simp only [ramEval_bind, ramEval_pure, ramEval_rAbs, ramEval_rNeg,
        ramEval_rDiv, List.map_cons, List.sum_cons]
      have hterm : |a * t + b| = |a| * |t - -b / a| := by
        rw [← abs_mul]
        congr 1
        field_simp [ha_ne]
        ring
      linarith [hC t, hterm]

private def rPrefixWeightsAux (xs : List (ℝ × ℝ)) (acc : ℝ) (out : Array ℝ) :
    RealRAM (Array ℝ) :=
  match xs with
  | [] => pure out
  | (_, w) :: rest => do
    let acc' ← rAdd acc w
    rPrefixWeightsAux rest acc' (out.push acc')

private lemma ramSteps_rPrefixWeightsAux :
    ∀ (xs : List (ℝ × ℝ)) (acc : ℝ) (out : Array ℝ),
      ramSteps (rPrefixWeightsAux xs acc out) = xs.length
  | [], _, _ => by simp [rPrefixWeightsAux]
  | (_, w) :: rest, acc, out => by
      simp only [rPrefixWeightsAux, ramSteps_bind, ramSteps_rAdd, List.length_cons]
      rw [ramSteps_rPrefixWeightsAux rest]
      omega

private lemma rPrefixWeightsAux_toList :
    ∀ (xs : List (ℝ × ℝ)) (acc : ℝ) (out : Array ℝ),
      (ramEval (rPrefixWeightsAux xs acc out)).toList =
        out.toList ++ (xs.scanl (fun s p => s + p.2) acc).tail
  | [], acc, out => by simp [rPrefixWeightsAux]
  | (r, w) :: rest, acc, out => by
      simp only [rPrefixWeightsAux, ramEval_bind, ramEval_rAdd, List.scanl_cons,
        List.tail_cons]
      rw [rPrefixWeightsAux_toList rest (acc + w) (out.push (acc + w)), Array.toList_push,
        List.append_assoc, List.singleton_append]
      cases rest <;> simp

private lemma scanl_getElem_eq_take_sum :
    ∀ (xs : List (ℝ × ℝ)) (acc : ℝ) (j : ℕ), j ≤ xs.length →
      (xs.scanl (fun s p => s + p.2) acc).getD j 0 = acc + ((xs.take j).map Prod.snd).sum
  | [], acc, j, hj => by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; simp
  | (r, w) :: rest, acc, 0, _ => by simp
  | (r, w) :: rest, acc, j + 1, hj => by
      simp only [List.scanl_cons, List.getD_cons_succ, List.take_succ_cons, List.map_cons,
        List.sum_cons]
      rw [scanl_getElem_eq_take_sum rest (acc + w) j (Nat.le_of_succ_le_succ hj)]
      ring

/-- Exact `O(m log m)` global minimizer of `c₀ + c₁ t + ∑_{(a, b) ∈ terms} |a t + b|` using
`rMergeSort` and `Cslib.Query.lowerBoundBy`. -/
public def rMinLinearAbsSum1D (c₀ c₁ : ℝ) (terms : List (ℝ × ℝ)) : RealRAM Min1DResult := do
  let _ ← rStep
  let bps ← rBuildBreakpoints terms
  let sorted ← rMergeSort Prod.fst bps
  let prefs ← rPrefixWeightsAux sorted 0 #[0]
  let K := sorted.length
  let W := prefs.getD K 0
  let slopePos ← rAdd c₁ W
  let isUnbPos ← rLe 0 slopePos
  if !isUnbPos then
    pure .unboundedPos
  else do
    let slopeNeg ← rSub W c₁
    let isUnbNeg ← rLe 0 slopeNeg
    if !isUnbNeg then
      pure .unboundedNeg
    else if K = 0 then
      pure (.minAt (0 + 0 * c₀))
    else do
      let idx ← Cslib.Query.lowerBoundBy (fun j => do
        let pj1 := prefs.getD (j + 1) 0
        let lhs ← rMul 2 pj1
        let le ← rLe slopeNeg lhs
        pure (!le)) 0 K
      pure (.minAt (sorted.getD idx (0, 0)).1)

public theorem ramSteps_rMinLinearAbsSum1D_le (c₀ c₁ : ℝ) (terms : List (ℝ × ℝ)) :
    ramSteps (rMinLinearAbsSum1D c₀ c₁ terms) ≤
      terms.length * Nat.clog 2 terms.length + 10 * terms.length + 10 := by
  simp only [rMinLinearAbsSum1D, ramSteps_bind, ramSteps_ite, ramSteps_pure,
    ramSteps_rStep, ramSteps_rAdd, ramSteps_rSub, ramSteps_rLe]
  set bps := ramEval (rBuildBreakpoints terms)
  set sorted := ramEval (rMergeSort Prod.fst bps)
  have hbps_len : bps.length ≤ terms.length := rBuildBreakpoints_len_le terms
  have hsorted_len : sorted.length = bps.length := (ramEval_rMergeSort_perm Prod.fst bps).length_eq
  have h1 : ramSteps (rBuildBreakpoints terms) ≤ 6 * terms.length :=
    ramSteps_rBuildBreakpoints_le terms
  have h2 : ramSteps (rMergeSort Prod.fst bps) ≤ bps.length * Nat.clog 2 bps.length :=
    ramSteps_rMergeSort_le Prod.fst bps
  have h2' : bps.length * Nat.clog 2 bps.length ≤ terms.length * Nat.clog 2 terms.length :=
    Nat.mul_le_mul hbps_len (Nat.clog_mono_right 2 hbps_len)
  have h3 : ramSteps (rPrefixWeightsAux sorted 0 #[0]) = sorted.length :=
    ramSteps_rPrefixWeightsAux sorted 0 #[0]
  rw [h3]
  have hlb : ∀ slopeNeg : ℝ, ramSteps (Cslib.Query.lowerBoundBy (fun j => do
      let pj1 := (ramEval (rPrefixWeightsAux sorted 0 #[0])).getD (j + 1) 0
      let lhs ← rMul 2 pj1
      let le ← rLe slopeNeg lhs
      pure (!le)) 0 sorted.length) ≤
      2 * (Nat.log 2 (sorted.length - 0) + 1) := by
    intro slopeNeg
    unfold ramSteps
    apply Cslib.Query.countQueries_lowerBoundBy_le
    intro j _ _
    change ramSteps _ ≤ 2
    simp [ramSteps_rMul, ramSteps_rLe]
  have hlog_le : Nat.log 2 sorted.length ≤ sorted.length := Nat.log_le_self 2 sorted.length
  split_ifs
  · omega
  · omega
  · omega
  · have hlb' := hlb (ramEval (rSub ((ramEval (rPrefixWeightsAux sorted 0 #[0])).getD
      sorted.length 0) c₁))
    simp only [Nat.sub_zero] at hlb'
    omega

private lemma pairwise_getD_le {xs : List (ℝ × ℝ)}
    (hp : xs.Pairwise (fun a b => a.1 ≤ b.1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < xs.length) :
    (xs.getD i (0, 0)).1 ≤ (xs.getD j (0, 0)).1 := by
  have hi : i < xs.length := lt_of_le_of_lt hij hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt

/-- Optimality of `rMinLinearAbsSum1D`:
- `.minAt t*` is a global minimizer of `linearAbsEval c₀ c₁ terms`,
- `.unboundedPos` / `.unboundedNeg` imply `linearAbsEval c₀ c₁ terms` is unbounded below (and in
  particular takes negative values). -/
public theorem ramEval_rMinLinearAbsSum1D_spec (c₀ c₁ : ℝ) (terms : List (ℝ × ℝ)) :
    match ramEval (rMinLinearAbsSum1D c₀ c₁ terms) with
    | .minAt tStar =>
        ∀ t : ℝ, linearAbsEval c₀ c₁ terms tStar ≤ linearAbsEval c₀ c₁ terms t
    | .unboundedPos =>
        ∀ B : ℝ, ∃ t : ℝ, linearAbsEval c₀ c₁ terms t < B
    | .unboundedNeg =>
        ∀ B : ℝ, ∃ t : ℝ, linearAbsEval c₀ c₁ terms t < B := by
  classical
  obtain ⟨C, hC⟩ := rBuildBreakpoints_sum_eq terms
  set bps := ramEval (rBuildBreakpoints terms)
  set sorted := ramEval (rMergeSort Prod.fst bps)
  set prefs := ramEval (rPrefixWeightsAux sorted 0 #[0])
  have hperm : sorted.Perm bps := ramEval_rMergeSort_perm Prod.fst bps
  have hpair : sorted.Pairwise (fun a b => a.1 ≤ b.1) := ramEval_rMergeSort_pairwise Prod.fst bps
  have hw_pos : ∀ p ∈ sorted, 0 < p.2 := fun p hp =>
    rBuildBreakpoints_weights_pos terms p (hperm.subset hp)
  have hobj : ∀ t : ℝ,
      linearAbsEval c₀ c₁ terms t =
        (c₀ + C) + c₁ * t + (sorted.map (fun rw => rw.2 * |t - rw.1|)).sum := by
    intro t
    rw [linearAbsEval, hC t, (hperm.map (fun rw => rw.2 * |t - rw.1|)).sum_eq]
    ring
  have hprefs_get : ∀ j ≤ sorted.length,
      prefs.getD j 0 = ((sorted.take j).map Prod.snd).sum := by
    intro j hj
    have htoList : prefs.toList = sorted.scanl (fun s p => s + p.2) 0 := by
      have h := rPrefixWeightsAux_toList sorted 0 #[0]
      have h0 : (#[(0 : ℝ)]).toList = [0] := rfl
      rw [h0, List.singleton_append] at h
      rw [h]
      cases sorted with
      | nil => simp
      | cons hd tl => simp [List.scanl_cons]
    have hget : prefs.getD j 0 = prefs.toList.getD j 0 := by
      rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
      by_cases hlt : j < prefs.size
      · simp [hlt]
      · simp [hlt]
    rw [hget, htoList, scanl_getElem_eq_take_sum sorted 0 j hj, zero_add]
  have hW : prefs.getD sorted.length 0 = (sorted.map Prod.snd).sum := by
    rw [hprefs_get sorted.length le_rfl, List.take_length]
  have heval_main :
      ramEval (rMinLinearAbsSum1D c₀ c₁ terms) =
        if !decide (0 ≤ c₁ + prefs.getD sorted.length 0) then Min1DResult.unboundedPos
        else if !decide (0 ≤ prefs.getD sorted.length 0 - c₁) then Min1DResult.unboundedNeg
        else if sorted.length = 0 then Min1DResult.minAt (0 + 0 * c₀)
        else Min1DResult.minAt (sorted.getD
          (ramEval (Cslib.Query.lowerBoundBy (fun j => do
            let pj1 := prefs.getD (j + 1) 0
            let lhs ← rMul 2 pj1
            let le ← rLe (prefs.getD sorted.length 0 - c₁) lhs
            pure (!le)) 0 sorted.length)) (0, 0)).1 := by
    simp only [rMinLinearAbsSum1D, ramEval_bind, ramEval_ite, ramEval_pure,
      ramEval_rAdd, ramEval_rSub, ramEval_rLe]
    rfl
  rw [heval_main]
  split_ifs with h1 h2 h3
  · -- Unbounded as `t → +∞`: `c₁ + W < 0`.
    intro B
    have hlt : c₁ + (sorted.map Prod.snd).sum < 0 := by
      rw [← hW]
      simpa using h1
    have hbound : ∀ t : ℝ, 0 ≤ t →
        linearAbsEval c₀ c₁ terms t ≤
          (c₀ + C + (sorted.map (fun p => p.2 * |p.1|)).sum) +
            (c₁ + (sorted.map Prod.snd).sum) * t := by
      intro t ht
      rw [hobj t]
      have hsum_le : ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, 0 < p.2) →
          (xs.map (fun rw => rw.2 * |t - rw.1|)).sum ≤
            (xs.map (fun rw => rw.2 * |rw.1|)).sum + (xs.map Prod.snd).sum * t := by
        intro xs hpos
        induction xs with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hhd : 0 < hd.2 := hpos hd List.mem_cons_self
          have htri : |t - hd.1| ≤ t + |hd.1| := by
            calc
              |t - hd.1| ≤ |t| + |hd.1| := abs_sub t hd.1
              _ = t + |hd.1| := by rw [abs_of_nonneg ht]
          have hih := ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
          nlinarith
      linarith [hsum_le sorted hw_pos]
    set A : ℝ := c₀ + C + (sorted.map (fun p => p.2 * |p.1|)).sum
    set s : ℝ := -(c₁ + (sorted.map Prod.snd).sum)
    have hs_pos : 0 < s := by dsimp [s]; linarith
    let t : ℝ := max 0 ((A - B + 1) / s)
    refine ⟨t, ?_⟩
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : (A - B + 1) / s ≤ t := le_max_right _ _
    have hmul : A - B + 1 ≤ s * t := by
      have := (div_le_iff₀ hs_pos).mp ht1
      linarith
    have hb := hbound t ht0
    dsimp [A, s] at hmul
    linarith
  · -- Unbounded as `t → -∞`: `W - c₁ < 0`, i.e., `c₁ - W > 0`.
    intro B
    have hlt : (sorted.map Prod.snd).sum - c₁ < 0 := by
      rw [← hW]
      simpa using h2
    have hbound : ∀ t : ℝ, 0 ≤ t →
        linearAbsEval c₀ c₁ terms (-t) ≤
          (c₀ + C + (sorted.map (fun p => p.2 * |p.1|)).sum) +
            ((sorted.map Prod.snd).sum - c₁) * t := by
      intro t ht
      rw [hobj (-t)]
      have hsum_le : ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, 0 < p.2) →
          (xs.map (fun rw => rw.2 * |-t - rw.1|)).sum ≤
            (xs.map (fun rw => rw.2 * |rw.1|)).sum + (xs.map Prod.snd).sum * t := by
        intro xs hpos
        induction xs with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hhd : 0 < hd.2 := hpos hd List.mem_cons_self
          have htri : |-t - hd.1| ≤ t + |hd.1| := by
            calc
              |-t - hd.1| ≤ |-t| + |hd.1| := abs_sub (-t) hd.1
              _ = t + |hd.1| := by rw [abs_neg, abs_of_nonneg ht]
          have hih := ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
          nlinarith
      linarith [hsum_le sorted hw_pos]
    set A : ℝ := c₀ + C + (sorted.map (fun p => p.2 * |p.1|)).sum
    set s : ℝ := c₁ - (sorted.map Prod.snd).sum
    have hs_pos : 0 < s := by dsimp [s]; linarith
    let t : ℝ := max 0 ((A - B + 1) / s)
    refine ⟨-t, ?_⟩
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : (A - B + 1) / s ≤ t := le_max_right _ _
    have hmul : A - B + 1 ≤ s * t := by
      have := (div_le_iff₀ hs_pos).mp ht1
      linarith
    have hb := hbound t ht0
    dsimp [A, s] at hmul
    linarith
  · -- `sorted.length = 0`, so `W = 0` and `c₁ = 0`: constant objective.
    intro t
    have hnil : sorted = [] := List.eq_nil_of_length_eq_zero h3
    have hW0 : prefs.getD sorted.length 0 = 0 := by rw [hW, hnil]; simp
    have hc1_ge : 0 ≤ c₁ := by simpa [hW0] using h1
    have hc1_le : c₁ ≤ 0 := by
      have : 0 ≤ 0 - c₁ := by simpa [hW0] using h2
      linarith
    have hc1_zero : c₁ = 0 := le_antisymm hc1_le hc1_ge
    rw [hobj, hobj, hc1_zero, hnil]
    simp
  · -- Main case: `sorted.length > 0` and `|c₁| ≤ W`.
    intro t
    set Wval : ℝ := prefs.getD sorted.length 0
    have hW_ge1 : 0 ≤ c₁ + Wval := by simpa using h1
    have hW_ge2 : 0 ≤ Wval - c₁ := by simpa using h2
    have hK_pos : 0 < sorted.length := Nat.pos_of_ne_zero h3
    let pred : ℕ → Bool := fun j => !decide (Wval - c₁ ≤ 2 * prefs.getD (j + 1) 0)
    have hpred_eq :
        ramEval (Cslib.Query.lowerBoundBy (fun j => do
          let pj1 := prefs.getD (j + 1) 0
          let lhs ← rMul 2 pj1
          let le ← rLe (Wval - c₁) lhs
          pure (!le)) 0 sorted.length) =
        Cslib.Algorithms.Lean.lowerBound pred 0 sorted.length := by
      unfold ramEval
      rw [Cslib.Query.eval_lowerBoundBy]
      congr 1
    rw [hpred_eq]
    have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < sorted.length →
        pred m' = true → pred m = true := by
      intro m m' _ hmm' hm'K hpm'
      have hlt' : 2 * prefs.getD (m' + 1) 0 < Wval - c₁ := by
        simp only [pred, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hpm'
        exact hpm'
      have hle_pref : prefs.getD (m + 1) 0 ≤ prefs.getD (m' + 1) 0 := by
        rw [hprefs_get (m + 1) (by omega), hprefs_get (m' + 1) (by omega)]
        have hsplit : sorted.take (m' + 1) =
            sorted.take (m + 1) ++ (sorted.take (m' + 1)).drop (m + 1) := by
          have ht : (sorted.take (m' + 1)).take (m + 1) = sorted.take (m + 1) := by
            rw [List.take_take, Nat.min_eq_left (by omega)]
          rw [← ht]
          exact (List.take_append_drop (m + 1) (sorted.take (m' + 1))).symm
        rw [hsplit, List.map_append, List.sum_append]
        have hnn : 0 ≤ (((sorted.take (m' + 1)).drop (m + 1)).map Prod.snd).sum := by
          apply List.sum_nonneg
          intro w hw
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
          exact le_of_lt (hw_pos p (List.mem_of_mem_take (List.mem_of_mem_drop hp)))
        linarith
      simp only [pred, Bool.not_eq_true', decide_eq_false_iff_not, not_le]
      linarith
    obtain ⟨_, hj_le, hj_lt_true, hj_ge_false⟩ :=
      Cslib.Algorithms.Lean.lowerBound_spec pred hmono
    set jStar := Cslib.Algorithms.Lean.lowerBound pred 0 sorted.length
    have hjStar_lt : jStar < sorted.length := by
      have hmax : max 0 sorted.length = sorted.length := Nat.max_eq_right (Nat.zero_le _)
      rw [hmax] at hj_le
      by_contra hge
      have hjeq : jStar = sorted.length := le_antisymm hj_le (Nat.le_of_not_lt hge)
      have htrue := hj_lt_true (sorted.length - 1) (Nat.zero_le _) (by omega)
      have hsub1 : sorted.length - 1 + 1 = sorted.length := by omega
      simp only [pred, hsub1, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at htrue
      have hlt : 2 * Wval < Wval - c₁ := htrue
      linarith
    have hright_slope : Wval - c₁ ≤ 2 * prefs.getD (jStar + 1) 0 := by
      have hfalse := hj_ge_false jStar le_rfl hjStar_lt
      simpa [pred] using hfalse
    have hleft_slope : 2 * prefs.getD jStar 0 ≤ Wval - c₁ := by
      by_cases hj0 : jStar = 0
      · rw [hj0, hprefs_get 0 (Nat.zero_le _)]
        simp [hW_ge2]
      · have htrue := hj_lt_true (jStar - 1) (Nat.zero_le _) (by omega)
        have hsub1 : jStar - 1 + 1 = jStar := by omega
        simp only [pred, hsub1, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at htrue
        exact le_of_lt htrue
    set tStar : ℝ := (sorted.getD jStar (0, 0)).1
    rw [hobj tStar, hobj t]
    -- Split `sorted` at `jStar + 1` (if `tStar ≤ t`) or at `jStar` (if `t ≤ tStar`).
    rcases le_total tStar t with hle | hge
    · have hsplit : sorted = sorted.take (jStar + 1) ++ sorted.drop (jStar + 1) :=
        (List.take_append_drop (jStar + 1) sorted).symm
      have hL_sum : ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, p.1 ≤ tStar) → (∀ p ∈ xs, 0 < p.2) →
          (xs.map (fun rw => rw.2 * |t - rw.1|)).sum -
          (xs.map (fun rw => rw.2 * |tStar - rw.1|)).sum =
            (xs.map Prod.snd).sum * (t - tStar) := by
        intro xs hxs hpos
        induction xs with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 : hd.1 ≤ tStar := hxs hd List.mem_cons_self
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          have hih := ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
            (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
          linarith
      have hR_sum : ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, 0 < p.2) →
          -(xs.map Prod.snd).sum * (t - tStar) ≤
          (xs.map (fun rw => rw.2 * |t - rw.1|)).sum -
          (xs.map (fun rw => rw.2 * |tStar - rw.1|)).sum := by
        intro xs hpos
        induction xs with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hp : 0 < hd.2 := hpos hd List.mem_cons_self
          have htri : |tStar - hd.1| - |t - hd.1| ≤ t - tStar := by
            have hsub := abs_sub_abs_le_abs_sub (tStar - hd.1) (t - hd.1)
            have heq : (tStar - hd.1) - (t - hd.1) = -(t - tStar) := by ring
            rw [heq, abs_neg, abs_of_nonneg (sub_nonneg.mpr hle)] at hsub
            exact hsub
          have hih := ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
          nlinarith
      have htake_le : ∀ p ∈ sorted.take (jStar + 1), p.1 ≤ tStar := by
        intro p hp
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
        have hk_lt : k < jStar + 1 := lt_of_lt_of_le hk (List.length_take_le _ _)
        have hk_len : k < sorted.length := lt_of_lt_of_le hk_lt (by omega)
        have hget_eq : (sorted.take (jStar + 1))[k] = sorted.getD k (0, 0) := by
          rw [List.getElem_take, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hk_len, Option.getD_some]
        rw [hget_eq]
        exact pairwise_getD_le hpair (by omega) hjStar_lt
      have hsum_take := hL_sum (sorted.take (jStar + 1)) htake_le
        (fun p hp => hw_pos p (List.mem_of_mem_take hp))
      have hsum_drop := hR_sum (sorted.drop (jStar + 1))
        (fun p hp => hw_pos p (List.mem_of_mem_drop hp))
      have hW_split : Wval = ((sorted.take (jStar + 1)).map Prod.snd).sum +
          ((sorted.drop (jStar + 1)).map Prod.snd).sum := by
        rw [hW]
        conv_lhs => rw [hsplit, List.map_append, List.sum_append]
      have hpref_j1 : prefs.getD (jStar + 1) 0 = ((sorted.take (jStar + 1)).map Prod.snd).sum :=
        hprefs_get (jStar + 1) (by omega)
      have hfull :
          (sorted.map (fun rw => rw.2 * |t - rw.1|)).sum -
          (sorted.map (fun rw => rw.2 * |tStar - rw.1|)).sum ≥
          (((sorted.take (jStar + 1)).map Prod.snd).sum -
            ((sorted.drop (jStar + 1)).map Prod.snd).sum) * (t - tStar) := by
        conv_lhs => rw [hsplit, List.map_append, List.sum_append, List.map_append, List.sum_append]
        linarith
      nlinarith
    · have hsplit : sorted = sorted.take jStar ++ sorted.drop jStar :=
        (List.take_append_drop jStar sorted).symm
      have hR_sum : ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, tStar ≤ p.1) → (∀ p ∈ xs, 0 < p.2) →
          (xs.map (fun rw => rw.2 * |t - rw.1|)).sum -
          (xs.map (fun rw => rw.2 * |tStar - rw.1|)).sum =
            (xs.map Prod.snd).sum * (tStar - t) := by
        intro xs hxs hpos
        induction xs with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have h1 : tStar ≤ hd.1 := hxs hd List.mem_cons_self
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          have hih := ih (fun p hp => hxs p (List.mem_cons_of_mem _ hp))
            (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
          linarith
      have hL_sum : ∀ xs : List (ℝ × ℝ), (∀ p ∈ xs, 0 < p.2) →
          -(xs.map Prod.snd).sum * (tStar - t) ≤
          (xs.map (fun rw => rw.2 * |t - rw.1|)).sum -
          (xs.map (fun rw => rw.2 * |tStar - rw.1|)).sum := by
        intro xs hpos
        induction xs with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          have hp : 0 < hd.2 := hpos hd List.mem_cons_self
          have htri : |tStar - hd.1| - |t - hd.1| ≤ tStar - t := by
            have hsub := abs_sub_abs_le_abs_sub (tStar - hd.1) (t - hd.1)
            have heq : (tStar - hd.1) - (t - hd.1) = tStar - t := by ring
            rw [heq, abs_of_nonneg (sub_nonneg.mpr hge)] at hsub
            exact hsub
          have hih := ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp))
          nlinarith
      have hdrop_ge : ∀ p ∈ sorted.drop jStar, tStar ≤ p.1 := by
        intro p hp
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
        have hk_len : jStar + k < sorted.length := by
          have := List.length_drop (i := jStar) (l := sorted)
          omega
        have hget_eq : (sorted.drop jStar)[k] = sorted.getD (jStar + k) (0, 0) := by
          rw [List.getElem_drop, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hk_len, Option.getD_some]
        rw [hget_eq]
        exact pairwise_getD_le hpair (by omega) hk_len
      have hsum_drop := hR_sum (sorted.drop jStar) hdrop_ge
        (fun p hp => hw_pos p (List.mem_of_mem_drop hp))
      have hsum_take := hL_sum (sorted.take jStar)
        (fun p hp => hw_pos p (List.mem_of_mem_take hp))
      have hW_split : Wval = ((sorted.take jStar).map Prod.snd).sum +
          ((sorted.drop jStar).map Prod.snd).sum := by
        rw [hW]
        conv_lhs => rw [hsplit, List.map_append, List.sum_append]
      have hpref_j : prefs.getD jStar 0 = ((sorted.take jStar).map Prod.snd).sum :=
        hprefs_get jStar (le_of_lt hjStar_lt)
      have hfull :
          (sorted.map (fun rw => rw.2 * |t - rw.1|)).sum -
          (sorted.map (fun rw => rw.2 * |tStar - rw.1|)).sum ≥
          (((sorted.drop jStar).map Prod.snd).sum -
            ((sorted.take jStar).map Prod.snd).sum) * (tStar - t) := by
        conv_lhs => rw [hsplit, List.map_append, List.sum_append, List.map_append, List.sum_append]
        linarith
      nlinarith

/-- Specialization of `rMinLinearAbsSum1D` for `c₀ = 0, c₁ = 0`: always returns `.minAt tStar`,
which is a global minimizer of `∑_{(a, b) ∈ terms} |a t + b|`. -/
public theorem ramEval_rMinLinearAbsSum1D_zero (terms : List (ℝ × ℝ)) :
    ∃ tStar : ℝ,
      ramEval (rMinLinearAbsSum1D 0 0 terms) = .minAt tStar ∧
      ∀ t : ℝ,
        (terms.map (fun ab => |ab.1 * tStar + ab.2|)).sum ≤
        (terms.map (fun ab => |ab.1 * t + ab.2|)).sum := by
  have hspec := ramEval_rMinLinearAbsSum1D_spec 0 0 terms
  cases h : ramEval (rMinLinearAbsSum1D 0 0 terms) with
  | minAt tStar =>
    rw [h] at hspec
    refine ⟨tStar, rfl, fun t => ?_⟩
    have := hspec t
    simpa [linearAbsEval] using this
  | unboundedPos =>
    rw [h] at hspec
    obtain ⟨t, ht⟩ := hspec 0
    have hnn : 0 ≤ linearAbsEval 0 0 terms t := by
      simp only [linearAbsEval, zero_mul, add_zero, zero_add]
      exact List.sum_nonneg fun x hx => by
        obtain ⟨ab, _, rfl⟩ := List.mem_map.mp hx
        exact abs_nonneg _
    linarith
  | unboundedNeg =>
    rw [h] at hspec
    obtain ⟨t, ht⟩ := hspec 0
    have hnn : 0 ≤ linearAbsEval 0 0 terms t := by
      simp only [linearAbsEval, zero_mul, add_zero, zero_add]
      exact List.sum_nonneg fun x hx => by
        obtain ⟨ab, _, rfl⟩ := List.mem_map.mp hx
        exact abs_nonneg _
    linarith

end Papers.arxiv_2411_06114
