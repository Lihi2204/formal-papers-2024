module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.RefinementEstimates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Algorithm 2 State, Step, Quasi-Newton Convergence, and Root Tracking

Formalizes the main-loop state machine of Algorithm 2 (`\label{algo:refine}`,
`path-continuation.tex:652-669`), branch equations and representability invariants, the
quasi-Newton contraction Lemma 4.2 (`\label{lem:convergence-y}`, `path-continuation.tex:704-754`),
and the root-tracking invariant Lemma 4.3 (`\label{lem:track:y}`, `path-continuation.tex:757-772`).
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

/-! ### Algorithm 2 (`RefineState`, `refineStep`, `refineIter`) -/

section RefineAlgorithm

/-- Working state `(y, s, U, u)` of the main refinement loop in Algorithm 2 (`\label{algo:refine}`,
`path-continuation.tex:652-669`), bundling positivity `0 < s` and roundoff bounds `0 < u < 1`. -/
structure RefineState (n : ℕ) where
  /-- Current candidate box center `y ∈ ℂ^n`. -/
  y : Fin n → ℂ
  /-- Current candidate box radius `s > 0`. -/
  s : ℝ
  /-- Current approximate inverse Jacobian `U ∈ ℂ^{n×n}`. -/
  U : Matrix (Fin n) (Fin n) ℂ
  /-- Current working unit roundoff `u ∈ (0, 1)`. -/
  u : ℝ
  /-- Radius positivity invariant `0 < s`. -/
  hs_pos : 0 < s
  /-- Positive unit roundoff `0 < u`. -/
  hu_pos : 0 < u
  /-- Unit roundoff upper bound `u < 1`. -/
  hu_lt_one : u < 1

/-- Initial state `(x, r, A, u₀)` at entry to Algorithm 2 (`path-continuation.tex:652-654`). -/
@[expose]
def refineInitState {n : ℕ} (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (u₀ : ℝ)
    (hr : 0 < r) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) : RefineState n :=
  ⟨x, r, A, u₀, hr, hu₀0, hu₀1⟩

/-- Definitional expansion of `refineInitState`. -/
theorem refineInitState_def {n : ℕ} (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (u₀ : ℝ) (hr : 0 < r) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    refineInitState x r A u₀ hr hu₀0 hu₀1 = ⟨x, r, A, u₀, hr, hu₀0, hu₀1⟩ := rfl

/-- Center field of `refineInitState`. -/
@[simp]
theorem refineInitState_y {n : ℕ} (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (u₀ : ℝ)
    (hr : 0 < r) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (refineInitState x r A u₀ hr hu₀0 hu₀1).y = x := rfl

/-- Radius field of `refineInitState`. -/
@[simp]
theorem refineInitState_s {n : ℕ} (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (u₀ : ℝ)
    (hr : 0 < r) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (refineInitState x r A u₀ hr hu₀0 hu₀1).s = r := rfl

/-- Preconditioner field of `refineInitState`. -/
@[simp]
theorem refineInitState_U {n : ℕ} (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (u₀ : ℝ)
    (hr : 0 < r) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (refineInitState x r A u₀ hr hu₀0 hu₀1).U = A := rfl

/-- Roundoff field of `refineInitState`. -/
@[simp]
theorem refineInitState_u {n : ℕ} (x : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (u₀ : ℝ)
    (hr : 0 < r) (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    (refineInitState x r A u₀ hr hu₀0 hu₀1).u = u₀ := rfl

/-- Interval residual `δ = A · □f(y)` in Line 656 of Algorithm 2. -/
def refineDelta {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (A : Matrix (Fin n) (Fin n) ℂ) (st : RefineState n) : Fin n → ComplexRectInterval :=
  mInt.boxMatMulVec st.u st.hu_pos st.hu_lt_one (singletonMatBox A)
    (f.evalBox mInt st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y))

/-- Definitional expansion of `refineDelta`. -/
theorem refineDelta_def {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (A : Matrix (Fin n) (Fin n) ℂ) (st : RefineState n) :
    refineDelta f mInt A st =
      mInt.boxMatMulVec st.u st.hu_pos st.hu_lt_one (singletonMatBox A)
        (f.evalBox mInt st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)) := by
  dsimp only [refineDelta]

/-- Unchecked preconditioner update `U ← mid(□df(y))⁻¹` in Line 669. -/
def refinePrecond {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (y : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  mInt.approxMatInv u hu0 hu1 (fun i j ↦
    mInt.boxCMid u hu0 hu1 (f.evalJacBox mInt u hu0 hu1 (singletonVecBox y) i j))

/-- Definitional expansion of `refinePrecond`. -/
theorem refinePrecond_def {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (y : Fin n → ℂ) :
    refinePrecond f mInt u hu0 hu1 y =
      mInt.approxMatInv u hu0 hu1 (fun i j ↦
        mInt.boxCMid u hu0 hu1 (f.evalJacBox mInt u hu0 hu1 (singletonVecBox y) i j)) := by
  dsimp only [refinePrecond]

private structure RefineCore (n : ℕ) where
  y : Fin n → ℂ
  s : ℝ
  u : ℝ
  hs_pos : 0 < s
  hu_pos : 0 < u
  hu_lt_one : u < 1

private def refineStepCore {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n) : RefineCore n := by
  classical
  let δ := refineDelta f mInt A st
  exact if vecBoxNorm δ ≤ (1 / 64 : ℝ) * τ * st.s then
    let s' := st.s / 2; let hs' : 0 < s' := half_pos st.hs_pos
    if s' < (1 / 16 : ℝ) * τ * r then
      let u' := st.u / 4
      ⟨st.y, s', u', hs', by dsimp [u']; linarith [st.hu_pos],
        by dsimp [u']; linarith [st.hu_lt_one]⟩
    else ⟨st.y, s', st.u, hs', st.hu_pos, st.hu_lt_one⟩
  else if (1 / 40 : ℝ) * vecBoxNorm δ <
      vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y) δ) then
    let u' := st.u / 2
    ⟨st.y, st.s, u', st.hs_pos, half_pos st.hu_pos, by dsimp [u']; linarith [st.hu_lt_one]⟩
  else
    let y' := mInt.boxVecMid st.u st.hu_pos st.hu_lt_one
      (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y) δ)
    ⟨y', st.s, st.u, st.hs_pos, st.hu_pos, st.hu_lt_one⟩

/-- One body iteration of the main `while` loop of Algorithm 2 (`\label{algo:refine}`,
`path-continuation.tex:656-669`), using concrete adaptive precision updates `u / 4` in Line 661
(ensuring `u / s` halves whenever `s / 2 < (1/16) * τ * r`) and `u / 2` in Line 663, and updating
`U ← refinePrecond` at the end of every iteration per Line 668–669. -/
def refineStep {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (st : RefineState n) : RefineState n :=
  let c := refineStepCore f mInt r A τ st
  ⟨c.y, c.s, refinePrecond f mInt c.u c.hu_pos c.hu_lt_one c.y, c.u,
    c.hs_pos, c.hu_pos, c.hu_lt_one⟩

/-- Center `y` is unchanged when `refineStep` takes the radius-shrinking branch. -/
theorem refineStep_y_of_shrink {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s) :
    (refineStep f mInt r A τ st).y = st.y := by
  classical
  dsimp only [refineStep, refineStepCore]; simp only [h1, ↓reduceIte]; split_ifs <;> rfl

/-- Radius `s` halves when `refineStep` takes the radius-shrinking branch. -/
theorem refineStep_s_of_shrink {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s) :
    (refineStep f mInt r A τ st).s = st.s / 2 := by
  classical
  dsimp only [refineStep, refineStepCore]; simp only [h1, ↓reduceIte]; split_ifs <;> rfl

/-- Radius `s` is unchanged whenever `refineStep` does not take the shrinking branch. -/
theorem refineStep_s_of_not_shrink {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : ¬ vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s) :
    (refineStep f mInt r A τ st).s = st.s := by
  classical
  dsimp only [refineStep, refineStepCore]; simp only [h1, ↓reduceIte]; split_ifs <;> rfl

private lemma refineStep_mk_of_core {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n) {y' : Fin n → ℂ} {s' u' : ℝ}
    {hs' : 0 < s'} {hu'0 : 0 < u'} {hu'1 : u' < 1}
    (hc : refineStepCore f mInt r A τ st = ⟨y', s', u', hs', hu'0, hu'1⟩) :
    refineStep f mInt r A τ st =
      ⟨y', s', refinePrecond f mInt u' hu'0 hu'1 y', u', hs', hu'0, hu'1⟩ := by
  dsimp only [refineStep]
  have hwrap : ∀ c : RefineCore n, c = ⟨y', s', u', hs', hu'0, hu'1⟩ →
      (⟨c.y, c.s, refinePrecond f mInt c.u c.hu_pos c.hu_lt_one c.y, c.u,
        c.hs_pos, c.hu_pos, c.hu_lt_one⟩ : RefineState n) =
        ⟨y', s', refinePrecond f mInt u' hu'0 hu'1 y', u', hs', hu'0, hu'1⟩ := by
    rintro _ rfl; rfl
  exact hwrap _ hc

/-- Full state equation for the fast radius-shrinking branch of `refineStep`. -/
theorem refineStep_shrink_fast {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s)
    (h2 : st.s / 2 < (1 / 16 : ℝ) * τ * r) :
    refineStep f mInt r A τ st =
      ⟨st.y, st.s / 2, refinePrecond f mInt (st.u / 4) (by linarith [st.hu_pos])
        (by linarith [st.hu_lt_one]) st.y, st.u / 4, half_pos st.hs_pos,
        by linarith [st.hu_pos], by linarith [st.hu_lt_one]⟩ := by
  classical
  exact refineStep_mk_of_core f mInt r A τ st
    (by dsimp only [refineStepCore]; simp only [h1, h2, ↓reduceIte])

/-- Full state equation for the slow radius-shrinking branch of `refineStep`. -/
theorem refineStep_shrink_slow {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s)
    (h2 : ¬ st.s / 2 < (1 / 16 : ℝ) * τ * r) :
    refineStep f mInt r A τ st =
      ⟨st.y, st.s / 2, refinePrecond f mInt st.u st.hu_pos st.hu_lt_one st.y, st.u,
        half_pos st.hs_pos, st.hu_pos, st.hu_lt_one⟩ := by
  classical
  exact refineStep_mk_of_core f mInt r A τ st
    (by dsimp only [refineStepCore]; simp only [h1, h2, ↓reduceIte])

/-- Full state equation for the precision-doubling (`uprec`) branch of `refineStep`. -/
theorem refineStep_uprec {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : ¬ vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s)
    (h2 : (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A st) <
      vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)
        (refineDelta f mInt A st))) :
    refineStep f mInt r A τ st =
      ⟨st.y, st.s, refinePrecond f mInt (st.u / 2) (half_pos st.hu_pos)
        (by linarith [st.hu_lt_one]) st.y, st.u / 2, st.hs_pos, half_pos st.hu_pos,
        by linarith [st.hu_lt_one]⟩ := by
  classical
  exact refineStep_mk_of_core f mInt r A τ st
    (by dsimp only [refineStepCore]; simp only [h1, h2, ↓reduceIte])

/-- Full state equation for the quasi-Newton branch of `refineStep`. -/
theorem refineStep_qn {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : ¬ vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s)
    (h2 : ¬ (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A st) <
      vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)
        (refineDelta f mInt A st))) :
    let y' := mInt.boxVecMid st.u st.hu_pos st.hu_lt_one
      (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y) (refineDelta f mInt A st))
    refineStep f mInt r A τ st =
      ⟨y', st.s, refinePrecond f mInt st.u st.hu_pos st.hu_lt_one y', st.u,
        st.hs_pos, st.hu_pos, st.hu_lt_one⟩ := by
  classical
  intro y'
  exact refineStep_mk_of_core f mInt r A τ st
    (by dsimp only [refineStepCore]; simp only [h1, h2, ↓reduceIte]; rfl)

/-- Roundoff `u` divides by `4` in the fast radius-shrinking branch of `refineStep`. -/
theorem refineStep_u_of_shrink_fast {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s)
    (h2 : st.s / 2 < (1 / 16 : ℝ) * τ * r) :
    (refineStep f mInt r A τ st).u = st.u / 4 := by
  rw [refineStep_shrink_fast f mInt r A τ st h1 h2]

/-- Roundoff `u` is unchanged in the slow radius-shrinking branch of `refineStep`. -/
theorem refineStep_u_of_shrink_slow {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s)
    (h2 : ¬ st.s / 2 < (1 / 16 : ℝ) * τ * r) :
    (refineStep f mInt r A τ st).u = st.u := by
  rw [refineStep_shrink_slow f mInt r A τ st h1 h2]

/-- Center `y` is unchanged in the precision-doubling (`uprec`) branch of `refineStep`. -/
theorem refineStep_y_of_uprec {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : ¬ vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s)
    (h2 : (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A st) <
      vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)
        (refineDelta f mInt A st))) :
    (refineStep f mInt r A τ st).y = st.y := by
  rw [refineStep_uprec f mInt r A τ st h1 h2]

/-- Roundoff `u` halves in the precision-doubling (`uprec`) branch of `refineStep`. -/
theorem refineStep_u_of_uprec {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : ¬ vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s)
    (h2 : (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A st) <
      vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)
        (refineDelta f mInt A st))) :
    (refineStep f mInt r A τ st).u = st.u / 2 := by
  rw [refineStep_uprec f mInt r A τ st h1 h2]

/-- Center `y` updates to `mid(y - δ)` in the quasi-Newton branch of `refineStep`. -/
theorem refineStep_y_of_qn {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : ¬ vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s)
    (h2 : ¬ (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A st) <
      vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)
        (refineDelta f mInt A st))) :
    (refineStep f mInt r A τ st).y =
      mInt.boxVecMid st.u st.hu_pos st.hu_lt_one
        (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)
          (refineDelta f mInt A st)) := by
  rw [refineStep_qn f mInt r A τ st h1 h2]

/-- Roundoff `u` is unchanged in the quasi-Newton branch of `refineStep`. -/
theorem refineStep_u_of_qn {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n)
    (h1 : ¬ vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s)
    (h2 : ¬ (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A st) <
      vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)
        (refineDelta f mInt A st))) :
    (refineStep f mInt r A τ st).u = st.u := by
  rw [refineStep_qn f mInt r A τ st h1 h2]

/-- Unterminated trajectory `t ↦ st_t` iterating `refineStep` from `st₀`. -/
def refineIter {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (st₀ : RefineState n) : ℕ → RefineState n
  | 0 => st₀
  | k + 1 => refineStep f mInt r A τ (refineIter f mInt r A τ st₀ k)

/-- Base step `k = 0` of `refineIter`. -/
@[simp]
theorem refineIter_zero {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st₀ : RefineState n) :
    refineIter f mInt r A τ st₀ 0 = st₀ := by
  simp [refineIter]

/-- Step equation `k + 1` of `refineIter`. -/
@[simp]
theorem refineIter_succ {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st₀ : RefineState n) (k : ℕ) :
    refineIter f mInt r A τ st₀ (k + 1) =
      refineStep f mInt r A τ (refineIter f mInt r A τ st₀ k) := by
  simp [refineIter]

/-- Boolean predicate recording whether `refineStep` executes the quasi-Newton `else` branch. -/
def refineIsQNStep {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (st : RefineState n) : Bool := by
  classical
  let δ := refineDelta f mInt A st
  exact decide (¬ vecBoxNorm δ ≤ (1 / 64 : ℝ) * τ * st.s ∧
    vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y) δ) ≤
      (1 / 40 : ℝ) * vecBoxNorm δ)

/-- Characterization of `refineIsQNStep ... = true`. -/
theorem refineIsQNStep_eq_true_iff {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n) :
    refineIsQNStep f mInt A τ st = true ↔
      ¬ vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s ∧
        vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)
          (refineDelta f mInt A st)) ≤ (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A st) := by
  classical
  simp [refineIsQNStep]

/-- Characterization of `refineIsQNStep ... = false`. -/
theorem refineIsQNStep_eq_false_iff {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n) :
    refineIsQNStep f mInt A τ st = false ↔
      vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s ∨
        (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A st) <
          vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)
            (refineDelta f mInt A st)) := by
  classical
  simp [refineIsQNStep, imp_iff_not_or, not_le]

/-- Cumulative number of quasi-Newton steps executed in the first `t` iterations of `refineIter`. -/
def refineQNCount {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ) (st₀ : RefineState n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => refineQNCount f mInt r A τ st₀ k +
      if refineIsQNStep f mInt A τ (refineIter f mInt r A τ st₀ k) then 1 else 0

/-- Base step `k = 0` of `refineQNCount`. -/
@[simp]
theorem refineQNCount_zero {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st₀ : RefineState n) :
    refineQNCount f mInt r A τ st₀ 0 = 0 := by
  simp [refineQNCount]

/-- Step equation `k + 1` of `refineQNCount`. -/
@[simp]
theorem refineQNCount_succ {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st₀ : RefineState n) (k : ℕ) :
    refineQNCount f mInt r A τ st₀ (k + 1) =
      refineQNCount f mInt r A τ st₀ k +
        if refineIsQNStep f mInt A τ (refineIter f mInt r A τ st₀ k) then 1 else 0 := by
  simp [refineQNCount]

/-- Stopping test `algoM` evaluated on a `RefineState`. -/
@[expose]
def refineCheckM {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (τ : ℝ) (st : RefineState n) : Bool :=
  algoM mInt st.u st.hu_pos st.hu_lt_one (f.evalBox mInt st.u st.hu_pos st.hu_lt_one)
    (f.evalJacBox mInt st.u st.hu_pos st.hu_lt_one) st.y st.s st.U τ

/-- Definitional identification of `refineCheckM` with `algoM`. -/
@[simp]
theorem refineCheckM_eq_algoM {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (τ : ℝ) (st : RefineState n) :
    refineCheckM f mInt τ st = algoM mInt st.u st.hu_pos st.hu_lt_one
      (f.evalBox mInt st.u st.hu_pos st.hu_lt_one)
      (f.evalJacBox mInt st.u st.hu_pos st.hu_lt_one) st.y st.s st.U τ := rfl

/-- `refineStep` never increases `s` or `u`, and sets `U' = refinePrecond ... u' y'`. -/
theorem refineStep_monotone_and_precond {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (st : RefineState n) :
    (refineStep f mInt r A τ st).s ≤ st.s ∧ (refineStep f mInt r A τ st).u ≤ st.u ∧
      (refineStep f mInt r A τ st).U = refinePrecond f mInt (refineStep f mInt r A τ st).u
        (refineStep f mInt r A τ st).hu_pos (refineStep f mInt r A τ st).hu_lt_one
        (refineStep f mInt r A τ st).y := by
  classical
  refine ⟨by dsimp only [refineStep, refineStepCore]; split_ifs <;> linarith [st.hs_pos],
    by dsimp only [refineStep, refineStepCore]; split_ifs <;> linarith [st.hu_pos], rfl⟩

/-- `refineStep` preserves representability of `(y, s, U, u)` over `F`. -/
theorem rep_refineStep {n : ℕ} {f : ArithCircuit n n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (hf : f.HasRepConsts F) (r : ℝ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsRepComplexMatPt F A) (τ : ℝ) {st : RefineState n}
    (hy : IsRepComplexVecPt F st.y) (hs : st.s ∈ F) (hu : st.u ∈ F) :
    IsRepComplexVecPt F (refineStep f mInt r A τ st).y ∧
      (refineStep f mInt r A τ st).s ∈ F ∧
      IsRepComplexMatPt F (refineStep f mInt r A τ st).U ∧
      (refineStep f mInt r A τ st).u ∈ F := by
  classical
  have rep_pre : ∀ {u' : ℝ} (hu'0 : 0 < u') (hu'1 : u' < 1) {y' : Fin n → ℂ},
      IsRepComplexVecPt F y' → IsRepComplexMatPt F (refinePrecond f mInt u' hu'0 hu'1 y') :=
    fun hu'0 hu'1 _ hy' ↦ mInt.rep_approxMatInv hu'0 hu'1 fun i j ↦ mInt.rep_boxCMid hu'0 hu'1
      (f.rep_evalJacBox mInt hu'0 hu'1 hf (rep_singletonVecBox hy') i j)
  have hu2 : st.u / 2 ∈ F := mInt.half_mem hu
  have hu4 : st.u / 4 ∈ F := by
    rw [show st.u / 4 = (st.u / 2) / 2 by ring]; exact mInt.half_mem hu2
  have hs2 : st.s / 2 ∈ F := mInt.half_mem hs
  have hcore : IsRepComplexVecPt F (refineStepCore f mInt r A τ st).y ∧
      (refineStepCore f mInt r A τ st).s ∈ F ∧ (refineStepCore f mInt r A τ st).u ∈ F := by
    dsimp only [refineStepCore]; split_ifs
    · exact ⟨hy, hs2, hu4⟩
    · exact ⟨hy, hs2, hu⟩
    · exact ⟨hy, hs, hu2⟩
    · have hδ : IsRepComplexVec F (refineDelta f mInt A st) :=
        mInt.rep_boxMatMulVec st.hu_pos st.hu_lt_one (rep_singletonMatBox hA)
          (f.rep_evalBox mInt st.hu_pos st.hu_lt_one hf (rep_singletonVecBox hy))
      exact ⟨mInt.rep_boxVecMid st.hu_pos st.hu_lt_one
        (mInt.rep_boxVecSub st.hu_pos st.hu_lt_one (rep_singletonVecBox hy) hδ), hs, hu⟩
  exact ⟨hcore.1, hcore.2.1, rep_pre _ _ hcore.1, hcore.2.2⟩

end RefineAlgorithm

/-! ### Quasi-Newton convergence (`lem_convergence_y`) and root tracking (`lem_track_y`) -/

section ConvergenceAndTracking

private abbrev RealCoord (n : ℕ) := Fin n ⊕ Fin n → ℝ

private lemma isMooreBox_quasiNewton_step {n : ℕ} (f : ArithCircuit n n) {ρ : ℝ}
    {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) ρ x r A)
    {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x) ≤ r) (hfζ : f.eval ζ = 0)
    {y : Fin n → ℂ} (hy : realInfNorm (y - x) ≤ r) :
    realInfNorm ((y - A *ᵥ f.eval y) - ζ) ≤ ρ * realInfNorm (y - ζ) ∧
      realInfNorm ((y - A *ᵥ f.eval y) - x) ≤ ρ * r := by
  obtain ⟨hρ0, _, hr, hbox⟩ := (IsMooreBox_def _ _ _ _ _ _).mp hm
  set π := TauCeti.complexToRealPi (Fin n)
  let fR : RealCoord n → RealCoord n := fun w ↦ π (f.eval (π.symm w))
  let xR : RealCoord n := π x; let AR : RealCoord n →L[ℝ] RealCoord n := complexMatCLM A
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hfR : ContDiff ℝ 1 fR := π.toContinuousLinearMap.contDiff.comp
    (f.contDiff_real_eval.comp π.symm.toContinuousLinearMap.contDiff)
  have hfderiv : ∀ z : Fin n → ℂ,
      fderiv ℝ fR (π z) = complexMatCLM (TauCeti.jacobiMatrixAt f.toMvPolynomial z) := fun z ↦ by
    have hdiff : HasFDerivAt f.eval (fderiv ℝ f.eval (π.symm (π z))) (π.symm (π z)) :=
      (f.contDiff_real_eval.differentiable one_ne_zero _).hasFDerivAt
    have hsymm : HasFDerivAt (fun w ↦ π.symm w) π.symm.toContinuousLinearMap (π z) := by
      simpa only [ContinuousLinearEquiv.coe_coe] using π.symm.toContinuousLinearMap.hasFDerivAt
    have h1 : HasFDerivAt (fun w ↦ f.eval (π.symm w))
        ((fderiv ℝ f.eval z).comp π.symm.toContinuousLinearMap) (π z) := by
      have hc := hdiff.comp (π z) hsymm; rwa [π.symm_apply_apply] at hc
    have hcomp : HasFDerivAt fR (π.toContinuousLinearMap.comp
        ((fderiv ℝ f.eval z).comp π.symm.toContinuousLinearMap)) (π z) :=
      π.toContinuousLinearMap.hasFDerivAt.comp (π z) h1
    rw [hcomp.fderiv]; ext v k
    have happly := (complexMatCLM_apply (TauCeti.jacobiMatrixAt f.toMvPolynomial z)
      (π.symm v)).symm
    rw [π.apply_symm_apply] at happly
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      f.fderiv_real_eval_apply]
    exact congrFun happly k
  have scale_id : ∀ w : RealCoord n, ‖w‖ ≤ r →
      realInfNorm ((r⁻¹ : ℝ) • π.symm w) ≤ 1 ∧ π ((r : ℂ) • ((r⁻¹ : ℝ) • π.symm w)) = w := by
    intro w hw; refine ⟨?_, ?_⟩
    · rw [realInfNorm_smul, abs_of_pos (inv_pos.mpr hr), realInfNorm_def, π.apply_symm_apply]
      exact (inv_mul_le_one₀ hr).mpr hw
    · have hrw : (r : ℂ) • ((r⁻¹ : ℝ) • π.symm w) = π.symm w := by
        ext i; simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
        rw [← mul_assoc, mul_inv_cancel₀ hrC_ne, one_mul]
      rw [hrw, π.apply_symm_apply]
  have hmooreR : ∀ u ∈ Metric.closedBall (0 : RealCoord n) r,
      ∀ v ∈ Metric.closedBall (0 : RealCoord n) r,
        -AR (fR xR) + (ContinuousLinearMap.id ℝ (RealCoord n) -
          AR.comp (fderiv ℝ fR (xR + u))) v ∈
          Metric.closedBall (0 : RealCoord n) (ρ * r) := fun u hu v hv ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hu hv ⊢
    obtain ⟨huC, hxru⟩ := scale_id u hu; obtain ⟨hvC, hv_eq⟩ := scale_id v hv
    set uC := (r⁻¹ : ℝ) • π.symm u; set vC := (r⁻¹ : ℝ) • π.symm v
    set J_u := TauCeti.jacobiMatrixAt f.toMvPolynomial (x + (r : ℂ) • uC)
    have hid : -((A *ᵥ f.eval x)) + (1 - A * J_u) *ᵥ ((r : ℂ) • vC) =
        r • (-((r⁻¹ : ℂ) • (A *ᵥ f.eval x)) + (1 - A * J_u) *ᵥ vC) := by
      ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Complex.real_smul,
        Matrix.mulVec_smul, smul_eq_mul, mul_add, mul_neg]
      rw [← mul_assoc, mul_inv_cancel₀ hrC_ne, one_mul]
    have h1 : AR (fR xR) = π (A *ᵥ f.eval x) := by
      dsimp only [AR, fR, xR]; rw [π.symm_apply_apply, complexMatCLM_apply]
    have h2 : (ContinuousLinearMap.id ℝ (RealCoord n) - AR.comp (fderiv ℝ fR (xR + u))) v =
        π ((1 - A * J_u) *ᵥ ((r : ℂ) • vC)) := by
      rw [show xR + u = π (x + (r : ℂ) • uC) by rw [map_add, hxru], hfderiv, ← hv_eq, sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
      dsimp only [AR, J_u]
      rw [complexMatCLM_apply, complexMatCLM_apply, ← map_sub, Matrix.sub_mulVec,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, h2, ← map_neg, ← map_add, ← realInfNorm_def, hid, realInfNorm_smul, abs_of_pos hr,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hbox uC vC huC hvC) hr.le
  have hyR : π y ∈ Metric.closedBall xR r := by
    rwa [Metric.mem_closedBall, dist_eq_norm, ← map_sub, ← realInfNorm_def]
  have hζR : π ζ ∈ Metric.closedBall xR r := by
    rwa [Metric.mem_closedBall, dist_eq_norm, ← map_sub, ← realInfNorm_def]
  have hgy : mooreQuasiNewton fR AR (π y) = π (y - A *ᵥ f.eval y) := by
    rw [mooreQuasiNewton_apply]; dsimp only [AR, fR]
    rw [π.symm_apply_apply, complexMatCLM_apply, map_sub]
  have hgζ : mooreQuasiNewton fR AR (π ζ) = π ζ := by
    rw [mooreQuasiNewton_apply]; dsimp only [AR, fR]
    rw [π.symm_apply_apply, hfζ, map_zero, map_zero, sub_zero]
  refine ⟨?_, ?_⟩
  · have hd := (moore_quasiNewton_lipschitzOn (V := RealCoord n) hρ0.le hr hfR hmooreR).dist_le_mul
      (π y) hyR (π ζ) hζR
    rwa [hgy, hgζ, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, ← realInfNorm_def,
      ← realInfNorm_def] at hd
  · have hm_y := (moore_quasiNewton_mapsTo (V := RealCoord n) hfR hmooreR) hyR
    rwa [hgy, Metric.mem_closedBall, dist_eq_norm, ← map_sub, ← realInfNorm_def] at hm_y

/-- Core single-step contraction estimate for a quasi-Newton update `y' = mid(y - δ)` passing the
precision check `width(y - δ) ≤ (1/40) ‖δ‖_□` (`\label{eq:16}`,
`path-continuation.tex:711-754`). -/
theorem quasiNewton_step_contraction {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x) ≤ r) (hfζ : f.eval ζ = 0)
    {y : Fin n → ℂ} {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hy_x : realInfNorm (y - x) ≤ r) (hy_ζ : realInfNorm (y - ζ) ≤ (7 / 8 : ℝ) * r)
    (hprec : vecBoxWidth (mInt.boxVecSub u hu0 hu1 (singletonVecBox y)
      (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
        (f.evalBox mInt u hu0 hu1 (singletonVecBox y)))) ≤
      (1 / 40 : ℝ) * vecBoxNorm (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
        (f.evalBox mInt u hu0 hu1 (singletonVecBox y)))) :
    let δ := mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
      (f.evalBox mInt u hu0 hu1 (singletonVecBox y))
    let y' := mInt.boxVecMid u hu0 hu1 (mInt.boxVecSub u hu0 hu1 (singletonVecBox y) δ)
    vecBoxNorm δ ≤ (25 / 13 : ℝ) * realInfNorm (y - ζ) ∧
      realInfNorm (y' - ζ) ≤ (12 / 13 : ℝ) * realInfNorm (y - ζ) ∧
      realInfNorm (y' - x) ≤ r := by
  intro δ y'
  obtain ⟨ζ₀, hζ₀_mem, hfζ₀, huniq, _, hpt⟩ := mooreBox_criterion f hm
  cases huniq ζ hζ_mem hfζ
  have hAf_hi : realInfNorm (A *ᵥ f.eval y) ≤ (15 / 8 : ℝ) * realInfNorm (y - ζ) := by
    linarith [(hpt y hy_x).2.2.2.2.2]
  have hAf_mem : memVecBox δ (A *ᵥ f.eval y) :=
    mInt.memVecBox_boxMatMulVec hu0 hu1 ((memMatBox_singletonMatBox_iff A A).mpr rfl)
      (f.memVecBox_evalBox mInt hu0 hu1 ((memVecBox_singletonVecBox_iff y y).mpr rfl))
  have hw_δ := (vecBoxWidth_le_boxVecSub_singleton mInt hu0 hu1 y δ).trans hprec
  have hnorm_δ : vecBoxNorm δ ≤ (25 / 13 : ℝ) * realInfNorm (y - ζ) := by
    linarith [vecBoxNorm_le_realInfNorm_add_vecBoxWidth hAf_mem]
  have hy'_mem := mInt.memVecBox_boxVecMid hu0 hu1
    (mInt.boxVecSub u hu0 hu1 (singletonVecBox y) δ)
  have hgy_mem := mInt.memVecBox_boxVecSub hu0 hu1
    ((memVecBox_singletonVecBox_iff y y).mpr rfl) hAf_mem
  have hε : realInfNorm (y' - (y - A *ᵥ f.eval y)) ≤ (5 / 104 : ℝ) * realInfNorm (y - ζ) := by
    linarith [(realInfNorm_sub_le_vecBoxWidth hy'_mem hgy_mem).trans hprec]
  obtain ⟨hg_ζ, hg_x⟩ := isMooreBox_quasiNewton_step f hm hζ₀_mem hfζ₀ hy_x
  refine ⟨hnorm_δ, ?_, ?_⟩
  · rw [show y' - ζ = (y' - (y - A *ᵥ f.eval y)) + ((y - A *ᵥ f.eval y) - ζ) by abel]
    linarith [realInfNorm_add_le (y' - (y - A *ᵥ f.eval y)) ((y - A *ᵥ f.eval y) - ζ)]
  · rw [show y' - x = (y' - (y - A *ᵥ f.eval y)) + ((y - A *ᵥ f.eval y) - x) by abel]
    linarith [realInfNorm_add_le (y' - (y - A *ᵥ f.eval y)) ((y - A *ᵥ f.eval y) - x),
      (realInfNorm_nonneg _).trans hζ₀_mem]

/-- **Lemma 4.2 (`\label{lem:convergence-y}`, `path-continuation.tex:704-754`):**
Along any sequence `y : ℕ → (Fin n → ℂ)` of quasi-Newton iterates starting at `y 0 = x` at unit
roundoffs `u k ∈ (0, 1)` passing the precision check `width(y_k - δ_k) ≤ (1/40) ‖δ_k‖_□`, we have
`‖y_k - x‖ ≤ r` and `‖y_k - ζ‖ ≤ (7/8) * (12/13)^k * r` for every `k ≥ 0`. -/
theorem lem_convergence_y {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x) ≤ r) (hfζ : f.eval ζ = 0)
    (y : ℕ → Fin n → ℂ) (u : ℕ → ℝ) (hu0 : ∀ k, 0 < u k) (hu1 : ∀ k, u k < 1) (hy0 : y 0 = x)
    (hprec : ∀ k,
      let δ := mInt.boxMatMulVec (u k) (hu0 k) (hu1 k) (singletonMatBox A)
        (f.evalBox mInt (u k) (hu0 k) (hu1 k) (singletonVecBox (y k)))
      vecBoxWidth (mInt.boxVecSub (u k) (hu0 k) (hu1 k) (singletonVecBox (y k)) δ) ≤
        (1 / 40 : ℝ) * vecBoxNorm δ)
    (hstep : ∀ k,
      let δ := mInt.boxMatMulVec (u k) (hu0 k) (hu1 k) (singletonMatBox A)
        (f.evalBox mInt (u k) (hu0 k) (hu1 k) (singletonVecBox (y k)))
      y (k + 1) = mInt.boxVecMid (u k) (hu0 k) (hu1 k)
        (mInt.boxVecSub (u k) (hu0 k) (hu1 k) (singletonVecBox (y k)) δ)) :
    ∀ k : ℕ, realInfNorm (y k - x) ≤ r ∧
      realInfNorm (y k - ζ) ≤ (7 / 8 : ℝ) * (12 / 13 : ℝ) ^ k * r := by
  have hr_pos : 0 < r := ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1
  obtain ⟨ζ₀, _, _, huniq, hloc, _⟩ := mooreBox_criterion f hm
  cases huniq ζ hζ_mem hfζ
  intro k; induction k with
  | zero =>
    rw [hy0, sub_self, realInfNorm_zero, pow_zero, mul_one]; exact ⟨hr_pos.le, hloc⟩
  | succ k ih =>
    have hy_ζ : realInfNorm (y k - ζ) ≤ (7 / 8 : ℝ) * r := ih.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (by norm_num) (by norm_num))) hr_pos.le)
    obtain ⟨_, hnext_ζ, hnext_x⟩ := quasiNewton_step_contraction f mInt hm hζ_mem hfζ
      (hu0 k) (hu1 k) ih.1 hy_ζ (hprec k)
    rw [← hstep k] at hnext_ζ hnext_x
    exact ⟨hnext_x, (hnext_ζ.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))).trans_eq
      (by rw [pow_succ]; ring)⟩

/-- Trajectory form of `lem_convergence_y` along `refineIter`: after `t` iterations of `refineStep`
with `k = refineQNCount ... t` quasi-Newton updates, `‖y_t - x‖ ≤ r` and
`‖y_t - ζ‖ ≤ (7/8) * (12/13)^k * r`. -/
theorem lem_convergence_y_iter {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x) ≤ r) (hfζ : f.eval ζ = 0)
    (τ : ℝ) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
    ∀ t : ℕ,
      realInfNorm ((refineIter f mInt r A τ st₀ t).y - x) ≤ r ∧
        realInfNorm ((refineIter f mInt r A τ st₀ t).y - ζ) ≤
          (7 / 8 : ℝ) * (12 / 13 : ℝ) ^ (refineQNCount f mInt r A τ st₀ t) * r := by
  classical
  have hr_pos : 0 < r := ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1
  obtain ⟨ζ₀, _, _, huniq, hloc, _⟩ := mooreBox_criterion f hm
  cases huniq ζ hζ_mem hfζ
  intro st₀ t; induction t with
  | zero =>
    change realInfNorm (x - x) ≤ r ∧ realInfNorm (x - ζ) ≤ (7 / 8 : ℝ) * (12 / 13 : ℝ) ^ 0 * r
    rw [sub_self, realInfNorm_zero, pow_zero, mul_one]; exact ⟨hr_pos.le, hloc⟩
  | succ t ih =>
    set st := refineIter f mInt r A τ st₀ t
    change realInfNorm ((refineStep f mInt r A τ st).y - x) ≤ r ∧
      realInfNorm ((refineStep f mInt r A τ st).y - ζ) ≤ (7 / 8 : ℝ) * (12 / 13 : ℝ) ^
        (refineQNCount f mInt r A τ st₀ t + if refineIsQNStep f mInt A τ st then 1 else 0) * r
    dsimp only [refineStep, refineStepCore, refineIsQNStep]
    by_cases h1 : vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s
    · simp only [h1, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
        add_zero]; split_ifs <;> exact ih
    · by_cases h2 : (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A st) <
          vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)
            (refineDelta f mInt A st))
      · simp only [h1, h2, not_le.mpr h2, and_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, add_zero]; exact ih
      · have hprec := not_lt.mp h2
        simp only [h1, h2, not_false_eq_true, hprec, and_self, decide_true, ↓reduceIte]
        have hy_ζ : realInfNorm (st.y - ζ) ≤ (7 / 8 : ℝ) * r := ih.2.trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
            (pow_le_one₀ (by norm_num) (by norm_num))) hr_pos.le)
        obtain ⟨_, hnext_ζ, hnext_x⟩ := quasiNewton_step_contraction f mInt hm hζ_mem hfζ
          st.hu_pos st.hu_lt_one ih.1 hy_ζ hprec
        exact ⟨hnext_x, (hnext_ζ.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))).trans_eq
          (by rw [pow_succ]; ring)⟩

/-- **Lemma 4.3 (`\label{lem:track:y}`, `path-continuation.tex:757-772`):**
At every iteration `t` of `refineStep` starting from `(x, r, A, u₀)` with `τ ∈ (0, 1)`, we have
`‖y_t - ζ‖ ≤ s_t` (as well as `‖y_t - x‖ ≤ r` and `s_t ≤ r`). -/
theorem lem_track_y {n : ℕ} (f : ArithCircuit n n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {x : Fin n → ℂ} {r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox f.eval (fun z ↦ TauCeti.jacobiMatrixAt f.toMvPolynomial z) (7 / 8) x r A)
    {ζ : Fin n → ℂ} (hζ_mem : realInfNorm (ζ - x) ≤ r) (hfζ : f.eval ζ = 0)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) {u₀ : ℝ} (hu₀0 : 0 < u₀) (hu₀1 : u₀ < 1) :
    let st₀ := refineInitState x r A u₀ ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1 hu₀0 hu₀1
    ∀ t : ℕ,
      realInfNorm ((refineIter f mInt r A τ st₀ t).y - ζ) ≤ (refineIter f mInt r A τ st₀ t).s ∧
        realInfNorm ((refineIter f mInt r A τ st₀ t).y - x) ≤ r ∧
        (refineIter f mInt r A τ st₀ t).s ≤ r := by
  classical
  obtain ⟨ζ₀, _, _, huniq, hloc, hpt⟩ := mooreBox_criterion f hm
  cases huniq ζ hζ_mem hfζ
  have hr_pos : 0 < r := ((IsMooreBox_def _ _ _ _ _ _).mp hm).2.2.1
  intro st₀ t
  have hconv := lem_convergence_y_iter f mInt hm hζ_mem hfζ τ hu₀0 hu₀1
  induction t with
  | zero =>
    change realInfNorm (x - ζ) ≤ r ∧ realInfNorm (x - x) ≤ r ∧ r ≤ r
    rw [sub_self, realInfNorm_zero]; exact ⟨hloc.trans (by linarith), hr_pos.le, le_rfl⟩
  | succ t ih =>
    set st := refineIter f mInt r A τ st₀ t
    refine ⟨?_, (hconv (t + 1)).1,
      (refineStep_monotone_and_precond f mInt r A τ st).1.trans ih.2.2⟩
    change realInfNorm ((refineStep f mInt r A τ st).y - ζ) ≤ (refineStep f mInt r A τ st).s
    dsimp only [refineStep, refineStepCore]
    by_cases h1 : vecBoxNorm (refineDelta f mInt A st) ≤ (1 / 64 : ℝ) * τ * st.s
    · simp only [h1, ↓reduceIte]
      have hAf_mem := mInt.memVecBox_boxMatMulVec st.hu_pos st.hu_lt_one
        ((memMatBox_singletonMatBox_iff A A).mpr rfl)
        (f.memVecBox_evalBox mInt st.hu_pos st.hu_lt_one
          ((memVecBox_singletonVecBox_iff st.y st.y).mpr rfl))
      have hAf_le : realInfNorm (A *ᵥ f.eval st.y) ≤ (1 / 64 : ℝ) * st.s :=
        ((realInfNorm_le_vecBoxNorm hAf_mem).trans h1).trans
          (mul_le_mul_of_nonneg_right (by linarith [hτ.2]) st.hs_pos.le)
      have hy_le : realInfNorm (st.y - ζ) ≤ st.s / 2 := by
        linarith [(hpt st.y ih.2.1).2.2.2.2.1, st.hs_pos]
      split_ifs <;> exact hy_le
    · by_cases h2 : (1 / 40 : ℝ) * vecBoxNorm (refineDelta f mInt A st) <
          vecBoxWidth (mInt.boxVecSub st.u st.hu_pos st.hu_lt_one (singletonVecBox st.y)
            (refineDelta f mInt A st))
      · simp only [h1, h2, ↓reduceIte]; exact ih.1
      · simp only [h1, h2, ↓reduceIte]
        have hy_ζ : realInfNorm (st.y - ζ) ≤ (7 / 8 : ℝ) * r := (hconv t).2.trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
            (pow_le_one₀ (by norm_num) (by norm_num))) hr_pos.le)
        obtain ⟨_, hnext_ζ, _⟩ := quasiNewton_step_contraction f mInt hm hζ_mem hfζ
          st.hu_pos st.hu_lt_one ih.2.1 hy_ζ (not_lt.mp h2)
        exact hnext_ζ.trans ((mul_le_of_le_one_left (realInfNorm_nonneg _) (by norm_num)).trans
          ih.1)

end ConvergenceAndTracking

end

end Papers.arxiv_2401_17973
