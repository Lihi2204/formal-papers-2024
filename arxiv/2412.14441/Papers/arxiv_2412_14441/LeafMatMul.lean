module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14441.MeshModel
public import Papers.arxiv_2412_14441.Routing
public import Papers.arxiv_2412_14441.Sim2DTo3D
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: 2-D Wavefront Systolic and 3-D Leaf General `(⊕, ⊗)` Matrix Multiplication

This module formalizes the base-case general `(⊕, ⊗)` matrix multiplication machinery from
Section 3.1 of Quentin F. Stout, "Fine-Grained Computation in 3-Space: Matrix Multiplication and
Graph Problems" (`arXiv:2412.14441`):

1. `systolicMatMul2D`: a `3 * m`-step non-cyclic 2-D wavefront systolic algorithm on an `m × m`
   mesh computing `generalMatMulOptMat opAdd opMul A B` (hence `generalMatMulOpt` on total
   matrices, and supporting `none`-padded submatrices without assuming an identity element for
   `⊕`).
2. `simulateAlg2DOn3D`: an algebraic ghost-cell simulation preserving the black-box `(⊕, ⊗)`
   computation model with `10 * R` registers and multiplication budget `9 * opBudget`.
3. `leafMatMul3D`: combining both yields a `b^2 × b^2 × b^2` 3-D algebraic mesh multiplying
   `b^3 × b^3` matrices (possibly `none`-padded) in at most `517 * b^3` steps.

## Main definitions

* `Papers.arxiv_2412_14441.optMul`: lifted option multiplication (`none` absorbs).
* `Papers.arxiv_2412_14441.generalMatMulOptMat`: general `(⊕, ⊗)` product of `Option α`-valued
  matrices (supports identity-free `none` padding).
* `Papers.arxiv_2412_14441.systolicMatMul2D`: `3 * m`-step 2-D systolic `(⊕, ⊗)` matrix product.
* `Papers.arxiv_2412_14441.simulateAlg2DOn3D`: algebraic ghost-cell simulation of
  `AlgebraicMesh2D (b ^ 3)` on `AlgebraicMesh3D (b ^ 2)`.
* `Papers.arxiv_2412_14441.leafMatMul3D`: `O(b^3)`-step 3-D leaf `(⊕, ⊗)` matrix product.

## Main results

* `Papers.arxiv_2412_14441.run_systolicMatMul2D_opt` and
  `Papers.arxiv_2412_14441.run_systolicMatMul2D`: exactness of 2-D systolic `(⊕, ⊗)` matmul.
* `Papers.arxiv_2412_14441.steps_leafMatMul3D_le`,
  `Papers.arxiv_2412_14441.run_leafMatMul3D_opt`, and
  `Papers.arxiv_2412_14441.run_leafMatMul3D`: exactness and `≤ 517 * b^3` step bound for 3-D
  leaf general `(⊕, ⊗)` matrix multiplication.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Option-Padded General `(⊕, ⊗)` Matrix Multiplication -/

/-- Lift a binary multiplication `opMul : α → α → α` to `Option α`, with `none` acting as an
absorbing empty slot. -/
@[expose] def optMul {α : Type*} (opMul : α → α → α) : Option α → Option α → Option α
  | some x, some y => some (opMul x y)
  | _, _ => none

@[simp] theorem optMul_none_left {α : Type*} (opMul : α → α → α) (y : Option α) :
    optMul opMul none y = none := rfl

@[simp] theorem optMul_none_right {α : Type*} (opMul : α → α → α) (x : Option α) :
    optMul opMul x none = none := by cases x <;> rfl

@[simp] theorem optMul_some_some {α : Type*} (opMul : α → α → α) (x y : α) :
    optMul opMul (some x) (some y) = some (opMul x y) := rfl

/-- General `(⊕, ⊗)` matrix product of `Option α`-valued matrices (`none` entries act as absent
terms dropped by `optAdd` and absorbing under `optMul`), allowing arbitrary `n × n` matrices to be
padded to `2^h * b^3` without assuming an additive identity in `α`. -/
@[expose] def generalMatMulOptMat {m : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (A B : Matrix (Fin m) (Fin m) (Option α)) (i j : Fin m) : Option α :=
  foldOpt opAdd (fun k : Fin m => optMul opMul (A i k) (B k j))

theorem generalMatMulOptMat_apply {m : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (A B : Matrix (Fin m) (Fin m) (Option α)) (i j : Fin m) :
    generalMatMulOptMat opAdd opMul A B i j =
      foldOpt opAdd (fun k : Fin m => optMul opMul (A i k) (B k j)) := rfl

/-- On total matrices lifted via `some`, `generalMatMulOptMat` agrees identically with
`generalMatMulOpt`. -/
@[simp] theorem generalMatMulOptMat_some {m : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (A B : Matrix (Fin m) (Fin m) α) (i j : Fin m) :
    generalMatMulOptMat opAdd opMul (fun r c => some (A r c)) (fun r c => some (B r c)) i j =
      generalMatMulOpt opAdd opMul A B i j := by
  rfl

/-! ### Section 3.1: 2-D Wavefront Systolic General `(⊕, ⊗)` Matrix Multiplication -/

/-- Non-cyclic 2-D wavefront systolic program on an `m × m` mesh computing general `(⊕, ⊗)` matrix
multiplication in `3 * m` steps with 6 registers (`0`: `A`, `1`: `B`, `2`: `A`-wave, `3`: `B`-wave,
`4`: product, `5`: accumulator) and 1 multiplication per processor per step. -/
def systolicMatMul2D (m : ℕ) : AlgebraicMesh2D m 6 1 where
  steps := 3 * m
  prog := fun t p r =>
    match r with
    | ⟨0, _⟩ => if t < p.1.val then .load (.self 0) else .load (.nbr .yp 0)
    | ⟨1, _⟩ => if t < p.2.val then .load (.self 1) else .load (.nbr .xp 1)
    | ⟨2, _⟩ =>
      if p.2.val = 0 then
        if p.1.val ≤ t then .load (.self 0) else .load .none
      else .load (.nbr .ym 2)
    | ⟨3, _⟩ =>
      if p.1.val = 0 then
        if p.2.val ≤ t then .load (.self 1) else .load .none
      else .load (.nbr .xm 3)
    | ⟨4, _⟩ => .mul (.self 2) (.self 3)
    | ⟨5, _⟩ => .add (.self 5) (.self 4)
  mul_budget := fun t p => by
    have hsub : (Finset.univ.filter fun r : Fin 6 =>
        (match r with
          | ⟨0, _⟩ => if t < p.1.val then AlgOp.load (SrcLoc.self (0 : Fin 6))
            else .load (.nbr Dir2D.yp 0)
          | ⟨1, _⟩ => if t < p.2.val then .load (.self 1) else .load (.nbr Dir2D.xp 1)
          | ⟨2, _⟩ => if p.2.val = 0 then (if p.1.val ≤ t then .load (.self 0) else .load .none)
            else .load (.nbr Dir2D.ym 2)
          | ⟨3, _⟩ => if p.1.val = 0 then (if p.2.val ≤ t then .load (.self 1) else .load .none)
            else .load (.nbr Dir2D.xm 3)
          | ⟨4, _⟩ => .mul (.self 2) (.self 3)
          | ⟨5, _⟩ => .add (.self 5) (.self 4)).isMul = true) ⊆ ({4} : Finset (Fin 6)) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      fin_cases r <;> (split_ifs at hr <;> simp at hr)
      all_goals simp
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Step count of `systolicMatMul2D`. -/
@[simp] theorem steps_systolicMatMul2D (m : ℕ) : (systolicMatMul2D m).steps = 3 * m := by rfl

/-- Exactness of `systolicMatMul2D` on `Option α`-valued matrices (supporting `none` padding):
given `A(i, j)` in register `0`, `B(i, j)` in register `1`, and `none` in registers `2..5`,
after `3 * m` steps processor `(i, j)` holds `generalMatMulOptMat opAdd opMul A B i j` in
register `5`. -/
theorem run_systolicMatMul2D_opt {m : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (A B : Matrix (Fin m) (Fin m) (Option α)) (cfg : Coord2D m → Fin 6 → Option α)
    (hA : ∀ p, cfg p 0 = A p.1 p.2)
    (hB : ∀ p, cfg p 1 = B p.1 p.2)
    (h2 : ∀ p, cfg p 2 = none) (h3 : ∀ p, cfg p 3 = none)
    (h4 : ∀ p, cfg p 4 = none) (h5 : ∀ p, cfg p 5 = none)
    (p : Coord2D m) :
    ((systolicMatMul2D m).toMesh2D opAdd opMul).run cfg p 5 =
      generalMatMulOptMat opAdd opMul A B p.1 p.2 := by
  let P := (systolicMatMul2D m).toMesh2D opAdd opMul
  have ha_in : ∀ t (q : Coord2D m),
      Mesh2D.runSteps P.trans t cfg q 0 =
        if h : q.2.val + (t - q.1.val) < m then A q.1 ⟨q.2.val + (t - q.1.val), h⟩
        else none := by
    intro t
    induction t with
    | zero =>
      intro q
      simp [hA q]
    | succ t ih =>
      intro q
      rw [Mesh2D.runSteps_succ, Mesh2D.step_apply, AlgebraicMesh2D.trans_toMesh2D]
      change evalAlgOp opAdd opMul (Mesh2D.runSteps P.trans t cfg q)
        (fun d => (neighbor2D q d).map (Mesh2D.runSteps P.trans t cfg))
        (if t < q.1.val then .load (.self 0) else .load (.nbr .yp 0)) = _
      by_cases hlt : t < q.1.val
      · simp only [hlt, ite_true, evalAlgOp_load, evalSrc_self, ih q]
        have h1 : t - q.1.val = 0 := by omega
        have h2' : t + 1 - q.1.val = 0 := by omega
        simp [h1, h2']
      · simp only [hlt, ite_false, evalAlgOp_load, evalSrc_nbr, neighbor2D_yp]
        by_cases hy : q.2.val + 1 < m
        · simp only [hy, dite_true, Option.map_some, Option.bind_some, ih]
          have hsub : q.2.val + 1 + (t - q.1.val) = q.2.val + (t + 1 - q.1.val) := by omega
          by_cases hbound : q.2.val + (t + 1 - q.1.val) < m
          · have hb1 : q.2.val + 1 + (t - q.1.val) < m := by omega
            simp only [hb1, hbound, dite_true]
            congr 1
            exact Fin.ext hsub
          · have hb1 : ¬ (q.2.val + 1 + (t - q.1.val) < m) := by omega
            simp [hb1, hbound]
        · have hb : ¬ (q.2.val + (t + 1 - q.1.val) < m) := by omega
          simp [hy, hb]
  have hb_in : ∀ t (q : Coord2D m),
      Mesh2D.runSteps P.trans t cfg q 1 =
        if h : q.1.val + (t - q.2.val) < m then B ⟨q.1.val + (t - q.2.val), h⟩ q.2
        else none := by
    intro t
    induction t with
    | zero =>
      intro q
      simp [hB q]
    | succ t ih =>
      intro q
      rw [Mesh2D.runSteps_succ, Mesh2D.step_apply, AlgebraicMesh2D.trans_toMesh2D]
      change evalAlgOp opAdd opMul (Mesh2D.runSteps P.trans t cfg q)
        (fun d => (neighbor2D q d).map (Mesh2D.runSteps P.trans t cfg))
        (if t < q.2.val then .load (.self 1) else .load (.nbr .xp 1)) = _
      by_cases hlt : t < q.2.val
      · simp only [hlt, ite_true, evalAlgOp_load, evalSrc_self, ih q]
        have h1 : t - q.2.val = 0 := by omega
        have h2' : t + 1 - q.2.val = 0 := by omega
        simp [h1, h2']
      · simp only [hlt, ite_false, evalAlgOp_load, evalSrc_nbr, neighbor2D_xp]
        by_cases hx : q.1.val + 1 < m
        · simp only [hx, dite_true, Option.map_some, Option.bind_some, ih]
          have hsub : q.1.val + 1 + (t - q.2.val) = q.1.val + (t + 1 - q.2.val) := by omega
          by_cases hbound : q.1.val + (t + 1 - q.2.val) < m
          · have hb1 : q.1.val + 1 + (t - q.2.val) < m := by omega
            simp only [hb1, hbound, dite_true]
            congr 1
            exact Fin.ext hsub
          · have hb1 : ¬ (q.1.val + 1 + (t - q.2.val) < m) := by omega
            simp [hb1, hbound]
        · have hb : ¬ (q.1.val + (t + 1 - q.2.val) < m) := by omega
          simp [hx, hb]
  have ha_wave : ∀ t (q : Coord2D m),
      Mesh2D.runSteps P.trans t cfg q 2 =
        if h : q.1.val + q.2.val + 1 ≤ t ∧ t - (q.1.val + q.2.val + 1) < m then
          A q.1 ⟨t - (q.1.val + q.2.val + 1), h.2⟩
        else none := by
    intro t
    induction t with
    | zero =>
      intro q
      simp [h2 q]
    | succ t ih =>
      intro q
      rw [Mesh2D.runSteps_succ, Mesh2D.step_apply, AlgebraicMesh2D.trans_toMesh2D]
      change evalAlgOp opAdd opMul (Mesh2D.runSteps P.trans t cfg q)
        (fun d => (neighbor2D q d).map (Mesh2D.runSteps P.trans t cfg))
        (if q.2.val = 0 then (if q.1.val ≤ t then .load (.self 0) else .load .none)
         else .load (.nbr .ym 2)) = _
      by_cases hy0 : q.2.val = 0
      · simp only [hy0, ite_true]
        by_cases hle : q.1.val ≤ t
        · simp only [hle, ite_true, evalAlgOp_load, evalSrc_self, ha_in t q, hy0, zero_add]
          by_cases hbound : t - q.1.val < m
          · have hcond : q.1.val + 0 + 1 ≤ t + 1 ∧ t + 1 - (q.1.val + 0 + 1) < m := by omega
            simp only [hbound, hcond, and_self, dite_true]
            exact congrArg (A q.1) (Fin.ext (by dsimp only; omega))
          · have hcond : ¬ (q.1.val + 0 + 1 ≤ t + 1 ∧ t + 1 - (q.1.val + 0 + 1) < m) := by omega
            simp only [hbound, hcond, dite_false]
        · have hcond : ¬ (q.1.val + 0 + 1 ≤ t + 1 ∧ t + 1 - (q.1.val + 0 + 1) < m) := by omega
          simp only [hle, ite_false, evalAlgOp_load, evalSrc_none, hcond, dite_false]
      · have hypos : 0 < q.2.val := by omega
        simp only [hy0, ite_false, evalAlgOp_load, evalSrc_nbr, neighbor2D_ym, hypos, dite_true,
          Option.map_some, Option.bind_some, ih]
        by_cases hcond : q.1.val + q.2.val + 1 ≤ t + 1 ∧ t + 1 - (q.1.val + q.2.val + 1) < m
        · have hprev : q.1.val + (q.2.val - 1) + 1 ≤ t ∧ t - (q.1.val + (q.2.val - 1) + 1) < m := by
            omega
          simp only [hprev, hcond, and_self, dite_true]
          exact congrArg (A q.1) (Fin.ext (by dsimp only; omega))
        · have hprev : ¬ (q.1.val + (q.2.val - 1) + 1 ≤ t ∧
              t - (q.1.val + (q.2.val - 1) + 1) < m) := by omega
          simp only [hprev, hcond, dite_false]
  have hb_wave : ∀ t (q : Coord2D m),
      Mesh2D.runSteps P.trans t cfg q 3 =
        if h : q.1.val + q.2.val + 1 ≤ t ∧ t - (q.1.val + q.2.val + 1) < m then
          B ⟨t - (q.1.val + q.2.val + 1), h.2⟩ q.2
        else none := by
    intro t
    induction t with
    | zero =>
      intro q
      simp [h3 q]
    | succ t ih =>
      intro q
      rw [Mesh2D.runSteps_succ, Mesh2D.step_apply, AlgebraicMesh2D.trans_toMesh2D]
      change evalAlgOp opAdd opMul (Mesh2D.runSteps P.trans t cfg q)
        (fun d => (neighbor2D q d).map (Mesh2D.runSteps P.trans t cfg))
        (if q.1.val = 0 then (if q.2.val ≤ t then .load (.self 1) else .load .none)
         else .load (.nbr .xm 3)) = _
      by_cases hx0 : q.1.val = 0
      · simp only [hx0, ite_true]
        by_cases hle : q.2.val ≤ t
        · simp only [hle, ite_true, evalAlgOp_load, evalSrc_self, hb_in t q, hx0, zero_add]
          by_cases hbound : t - q.2.val < m
          · have hcond : q.2.val + 1 ≤ t + 1 ∧ t + 1 - (q.2.val + 1) < m := by omega
            simp only [hbound, hcond, dite_true]
            exact congrArg (fun idx => B idx q.2) (Fin.ext (by dsimp only; omega))
          · have hcond : ¬ (q.2.val + 1 ≤ t + 1 ∧ t + 1 - (q.2.val + 1) < m) := by omega
            simp only [hbound, hcond, dite_false]
        · have hcond : ¬ (0 + q.2.val + 1 ≤ t + 1 ∧ t + 1 - (0 + q.2.val + 1) < m) := by omega
          simp only [hle, ite_false, evalAlgOp_load, evalSrc_none, hcond, dite_false]
      · have hxpos : 0 < q.1.val := by omega
        simp only [hx0, ite_false, evalAlgOp_load, evalSrc_nbr, neighbor2D_xm, hxpos, dite_true,
          Option.map_some, Option.bind_some, ih]
        by_cases hcond : q.1.val + q.2.val + 1 ≤ t + 1 ∧ t + 1 - (q.1.val + q.2.val + 1) < m
        · have hprev : (q.1.val - 1) + q.2.val + 1 ≤ t ∧
              t - ((q.1.val - 1) + q.2.val + 1) < m := by omega
          simp only [hprev, hcond, and_self, dite_true]
          exact congrArg (fun idx => B idx q.2) (Fin.ext (by dsimp only; omega))
        · have hprev : ¬ ((q.1.val - 1) + q.2.val + 1 ≤ t ∧
              t - ((q.1.val - 1) + q.2.val + 1) < m) := by omega
          simp only [hprev, hcond, dite_false]
  have hprod : ∀ t (q : Coord2D m),
      Mesh2D.runSteps P.trans t cfg q 4 =
        if h : q.1.val + q.2.val + 2 ≤ t ∧ t - (q.1.val + q.2.val + 2) < m then
          optMul opMul (A q.1 ⟨t - (q.1.val + q.2.val + 2), h.2⟩)
            (B ⟨t - (q.1.val + q.2.val + 2), h.2⟩ q.2)
        else none := by
    intro t q
    cases t with
    | zero => simp [h4 q]
    | succ t =>
      rw [Mesh2D.runSteps_succ, Mesh2D.step_apply, AlgebraicMesh2D.trans_toMesh2D]
      change evalAlgOp opAdd opMul (Mesh2D.runSteps P.trans t cfg q)
        (fun d => (neighbor2D q d).map (Mesh2D.runSteps P.trans t cfg))
        (.mul (.self 2) (.self 3)) = _
      have heval : ∀ x y : Option α,
          (match x, y with | some a, some b => some (opMul a b) | _, _ => none) =
            optMul opMul x y := fun x y => by cases x <;> cases y <;> rfl
      simp only [evalAlgOp_mul, evalSrc_self, ha_wave t q, hb_wave t q]
      by_cases hcond : q.1.val + q.2.val + 2 ≤ t + 1 ∧ t + 1 - (q.1.val + q.2.val + 2) < m
      · have hprev : q.1.val + q.2.val + 1 ≤ t ∧ t - (q.1.val + q.2.val + 1) < m := by omega
        simp only [hprev, hcond, and_self, dite_true]
        have heq : (⟨t - (q.1.val + q.2.val + 1), hprev.2⟩ : Fin m) =
            ⟨t + 1 - (q.1.val + q.2.val + 2), hcond.2⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
        exact heval _ _
      · have hprev : ¬ (q.1.val + q.2.val + 1 ≤ t ∧ t - (q.1.val + q.2.val + 1) < m) := by omega
        simp only [hprev, hcond, dite_false]
  have hfold_congr : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → Option α) (g : Fin b → Option α),
      (∀ i : Fin a, f i = g (finCongr hab i)) → foldOpt opAdd f = foldOpt opAdd g := by
    intro a b hab
    subst hab
    intro f g hfg
    exact foldOpt_congr opAdd hfg
  have hacc : ∀ t (q : Coord2D m),
      Mesh2D.runSteps P.trans t cfg q 5 =
        foldOpt opAdd (m := min m (t - (q.1.val + q.2.val + 2)))
          (fun k => optMul opMul (A q.1 ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left _ _)⟩)
            (B ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left _ _)⟩ q.2)) := by
    intro t
    induction t with
    | zero =>
      intro q
      rw [Mesh2D.runSteps_zero, h5 q]
      have h0 : 0 = min m (0 - (q.1.val + q.2.val + 2)) := by omega
      exact hfold_congr h0 (fun k : Fin 0 => Fin.elim0 k) _ (fun k => Fin.elim0 k)
    | succ t ih =>
      intro q
      rw [Mesh2D.runSteps_succ, Mesh2D.step_apply, AlgebraicMesh2D.trans_toMesh2D]
      change evalAlgOp opAdd opMul (Mesh2D.runSteps P.trans t cfg q)
        (fun d => (neighbor2D q d).map (Mesh2D.runSteps P.trans t cfg))
        (.add (.self 5) (.self 4)) = _
      have heval : evalAlgOp opAdd opMul (Mesh2D.runSteps P.trans t cfg q)
          (fun d => (neighbor2D q d).map (Mesh2D.runSteps P.trans t cfg))
          (.add (.self 5) (.self 4)) =
          optAdd opAdd (Mesh2D.runSteps P.trans t cfg q 5) (Mesh2D.runSteps P.trans t cfg q 4) := by
        simp only [evalAlgOp_add, evalSrc_self]
        cases Mesh2D.runSteps P.trans t cfg q 5 <;>
          cases Mesh2D.runSteps P.trans t cfg q 4 <;> rfl
      rw [heval, ih q, hprod t q]
      by_cases hstep : q.1.val + q.2.val + 2 ≤ t ∧ t - (q.1.val + q.2.val + 2) < m
      · set c := t - (q.1.val + q.2.val + 2)
        have hmin1 : min m c = c := Nat.min_eq_right (by omega)
        have hmin2 : min m (t + 1 - (q.1.val + q.2.val + 2)) = c + 1 := by
          have : t + 1 - (q.1.val + q.2.val + 2) = c + 1 := by omega
          rw [this]
          exact Nat.min_eq_right (by omega)
        simp only [hstep, and_self, dite_true]
        have h1 := hfold_congr hmin1
          (fun k => optMul opMul (A q.1 ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left _ _)⟩)
            (B ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left _ _)⟩ q.2))
          (fun k : Fin c => optMul opMul (A q.1 ⟨k.val, lt_trans k.isLt hstep.2⟩)
            (B ⟨k.val, lt_trans k.isLt hstep.2⟩ q.2)) (fun _ => rfl)
        have h2 := hfold_congr hmin2
          (fun k => optMul opMul (A q.1 ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left _ _)⟩)
            (B ⟨k.val, lt_of_lt_of_le k.isLt (Nat.min_le_left _ _)⟩ q.2))
          (fun k : Fin (c + 1) => optMul opMul (A q.1 ⟨k.val, by omega⟩) (B ⟨k.val, by omega⟩ q.2))
          (fun _ => rfl)
        rw [h1, h2, foldOpt_succ]
        rfl
      · simp only [hstep, dite_false, optAdd_none_right]
        have hmineq : min m (t - (q.1.val + q.2.val + 2)) =
            min m (t + 1 - (q.1.val + q.2.val + 2)) := by omega
        exact hfold_congr hmineq _ _ (fun _ => rfl)
  rw [Mesh2D.run_eq_runSteps, AlgebraicMesh2D.steps_toMesh2D, steps_systolicMatMul2D,
    hacc (3 * m) p]
  have hmin : min m (3 * m - (p.1.val + p.2.val + 2)) = m := by
    have hp1 := p.1.isLt
    have hp2 := p.2.isLt
    omega
  exact hfold_congr hmin _ _ (fun _ => rfl)

/-- Exactness of `systolicMatMul2D` on total matrices `A B : Matrix (Fin m) (Fin m) α`. -/
theorem run_systolicMatMul2D {m : ℕ} {α : Type*} (opAdd opMul : α → α → α)
    (A B : Matrix (Fin m) (Fin m) α) (cfg : Coord2D m → Fin 6 → Option α)
    (hA : ∀ p, cfg p 0 = some (A p.1 p.2))
    (hB : ∀ p, cfg p 1 = some (B p.1 p.2))
    (h2 : ∀ p, cfg p 2 = none) (h3 : ∀ p, cfg p 3 = none)
    (h4 : ∀ p, cfg p 4 = none) (h5 : ∀ p, cfg p 5 = none)
    (p : Coord2D m) :
    ((systolicMatMul2D m).toMesh2D opAdd opMul).run cfg p 5 =
      generalMatMulOpt opAdd opMul A B p.1 p.2 :=
  run_systolicMatMul2D_opt opAdd opMul (fun i j => some (A i j)) (fun i j => some (B i j))
    cfg hA hB h2 h3 h4 h5 p

/-! ### Algebraic Ghost-Cell Simulation and `O(b^3)` 3-D Leaf Matrix Multiplication -/

/-- Bank index `0..8` for ghost slot `(dx, dy)` (`dx * 3 + dy`), plus bank `9` for scratch. -/
private def slotBank (dx dy : Fin 3) : Fin 10 :=
  ⟨dx.val * 3 + dy.val, by omega⟩

/-- Register index for ghost slot `(dx, dy)` and 2-D register `r : Fin R` inside `Fin (10 * R)`. -/
def ghostReg {R : ℕ} (dx dy : Fin 3) (r : Fin R) : Fin (10 * R) :=
  ⟨(slotBank dx dy).val * R + r.val, by
    calc (slotBank dx dy).val * R + r.val
        < (slotBank dx dy).val * R + R := by omega
      _ = ((slotBank dx dy).val + 1) * R := by ring
      _ ≤ 10 * R := Nat.mul_le_mul_right R (slotBank dx dy).isLt⟩

/-- Register index for scratch bank `9` and 2-D register `r : Fin R` inside `Fin (10 * R)`. -/
private def scratchReg {R : ℕ} (r : Fin R) : Fin (10 * R) :=
  ⟨9 * R + r.val, by omega⟩

/-- Translate a 2-D register source `SrcLoc Dir2D R` into a 3-D ghost-bank source
`SrcLoc Dir3D (10 * R)`. -/
private def translateSrc2DTo3D {s R : ℕ} (x y : Fin s) (dx dy : Fin 3) :
    SrcLoc Dir2D R → SrcLoc Dir3D (10 * R)
  | .none => .none
  | .self r => .self (ghostReg dx dy r)
  | .nbr d2 r =>
    match ghostNbrLookup x y dx dy d2 with
    | none => .none
    | some (none, slot') => .self (ghostReg slot'.1 slot'.2 r)
    | some (some d3, slot') => .nbr d3 (ghostReg slot'.1 slot'.2 r)

/-- Translate a 2-D algebraic operation into a 3-D ghost-bank operation. -/
private def translateAlgOp2DTo3D {s R : ℕ} (x y : Fin s) (dx dy : Fin 3) :
    AlgOp Dir2D R → AlgOp Dir3D (10 * R)
  | .load src => .load (translateSrc2DTo3D x y dx dy src)
  | .add s₁ s₂ => .add (translateSrc2DTo3D x y dx dy s₁) (translateSrc2DTo3D x y dx dy s₂)
  | .mul s₁ s₂ => .mul (translateSrc2DTo3D x y dx dy s₁) (translateSrc2DTo3D x y dx dy s₂)

private theorem isMul_translateAlgOp2DTo3D {s R : ℕ} (x y : Fin s) (dx dy : Fin 3)
    (op : AlgOp Dir2D R) :
    (translateAlgOp2DTo3D x y dx dy op).isMul = op.isMul := by
  cases op <;> rfl

private def leafLocalAlg3D {L R opBudget : ℕ} (f : Coord3D L → Fin R → AlgOp Dir3D R)
    (hnomul : ∀ p r, (f p r).isMul = false) : AlgebraicMesh3D L R opBudget where
  steps := 1
  prog := fun _ p r => f p r
  mul_budget := fun _ p => by
    refine (Finset.card_le_card (t := ∅) ?_).trans (Nat.zero_le _)
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnomul p r, Bool.false_eq_true] at hr

private theorem run_leafLocalAlg3D {L R opBudget : ℕ} (f : Coord3D L → Fin R → AlgOp Dir3D R)
    (hnomul : ∀ p r, (f p r).isMul = false) {α : Type*} (opAdd opMul : α → α → α)
    (cfg : Coord3D L → Fin R → Option α) (p : Coord3D L) (r : Fin R) :
    ((leafLocalAlg3D (opBudget := opBudget) f hnomul).toMesh3D opAdd opMul).run cfg p r =
      evalAlgOp opAdd opMul (cfg p) (fun d => (neighbor3D p d).map cfg) (f p r) := by
  rw [Mesh3D.run_eq_runSteps, AlgebraicMesh3D.steps_toMesh3D,
    show (leafLocalAlg3D (opBudget := opBudget) f hnomul).steps = 1 by rfl,
    Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply, AlgebraicMesh3D.trans_toMesh3D]
  rfl

/-- Refresh ghost bank `(dx, dy)` in `AlgebraicMesh3D (b ^ 2) (10 * R) (9 * opBudget)` in
`14 * b^2 + 2` steps with zero multiplications. -/
private noncomputable def refreshGhostSlotAlg3D {b R opBudget : ℕ} (hb : 0 < b) (hR : 0 < R)
    (dx dy : Fin 3) : AlgebraicMesh3D (b ^ 2) (10 * R) (9 * opBudget) :=
  let copyToScratch : AlgebraicMesh3D (b ^ 2) (10 * R) (9 * opBudget) :=
    leafLocalAlg3D
      (fun _ reg =>
        if reg.val / R = 9 then .load (.self (ghostReg 1 1 ⟨reg.val % R, Nat.mod_lt _ hR⟩))
        else .load (.self reg))
      (fun _ reg => by split_ifs <;> rfl)
  let routeScratch : AlgebraicMesh3D (b ^ 2) (10 * R) (9 * opBudget) :=
    AlgebraicMesh3D.routePermRegs (ghostPerm b hb dx dy) (fun reg => decide (reg.val / R = 9))
  let copyFromScratch : AlgebraicMesh3D (b ^ 2) (10 * R) (9 * opBudget) :=
    leafLocalAlg3D
      (fun p reg =>
        if reg.val / R = (slotBank dx dy).val then
          match ghostCoord2D b hb p dx dy with
          | some _ => .load (.self (scratchReg ⟨reg.val % R, Nat.mod_lt _ hR⟩))
          | none => .load .none
        else .load (.self reg))
      (fun p reg => by
        split_ifs
        · cases ghostCoord2D b hb p dx dy <;> rfl
        · rfl)
  (copyToScratch.seq routeScratch).seq copyFromScratch

private theorem steps_refreshGhostSlotAlg3D {b R opBudget : ℕ} (hb : 0 < b) (hR : 0 < R)
    (dx dy : Fin 3) :
    (refreshGhostSlotAlg3D (opBudget := opBudget) hb hR dx dy).steps = 14 * b ^ 2 + 2 := by
  dsimp only [refreshGhostSlotAlg3D]
  simp only [AlgebraicMesh3D.steps_seq, AlgebraicMesh3D.steps_routePermRegs]
  have h1 : ∀ f hn,
      (leafLocalAlg3D (L := b ^ 2) (R := 10 * R) (opBudget := 9 * opBudget) f hn).steps = 1 :=
    fun _ _ => rfl
  simp only [h1]
  ring

private theorem ghostReg_div_mod {R : ℕ} (hR : 0 < R) (dx dy : Fin 3) (r : Fin R) :
    (ghostReg dx dy r).val / R = (slotBank dx dy).val ∧
    (ghostReg dx dy r).val % R = r.val := by
  constructor
  · dsimp only [ghostReg]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt r.isLt, zero_add]
  · dsimp only [ghostReg]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

private theorem scratchReg_div_mod {R : ℕ} (hR : 0 < R) (r : Fin R) :
    (scratchReg r).val / R = 9 ∧ (scratchReg r).val % R = r.val := by
  constructor
  · dsimp only [scratchReg]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt r.isLt, zero_add]
  · dsimp only [scratchReg]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]

private theorem slotBank_inj {dx₁ dy₁ dx₂ dy₂ : Fin 3}
    (h : (slotBank dx₁ dy₁).val = (slotBank dx₂ dy₂).val) : dx₁ = dx₂ ∧ dy₁ = dy₂ := by
  dsimp only [slotBank] at h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem run_refreshGhostSlotAlg3D {b R opBudget : ℕ} (hb : 0 < b) (hR : 0 < R)
    (dx dy : Fin 3) {α : Type*} (opAdd opMul : α → α → α)
    (cfg : Coord3D (b ^ 2) → Fin (10 * R) → Option α)
    (p : Coord3D (b ^ 2)) (sx sy : Fin 3) (r : Fin R) :
    ((refreshGhostSlotAlg3D (opBudget := opBudget) hb hR dx dy).toMesh3D opAdd opMul).run cfg
        p (ghostReg sx sy r) =
      if (sx, sy) = (dx, dy) then
        match ghostCoord2D b hb p dx dy with
        | some c => cfg (embed2DTo3D b hb c) (ghostReg 1 1 r)
        | none => none
      else cfg p (ghostReg sx sy r) := by
  dsimp only [refreshGhostSlotAlg3D]
  simp only [AlgebraicMesh3D.toMesh3D_seq, Mesh3D.run_seq]
  have hdm := ghostReg_div_mod hR sx sy r
  have hsdm := scratchReg_div_mod hR r
  have hne9 : (slotBank sx sy).val ≠ 9 := by dsimp [slotBank]; omega
  set cfg1 := ((leafLocalAlg3D (L := b ^ 2) (R := 10 * R) (opBudget := 9 * opBudget)
    (fun _ reg =>
      if reg.val / R = 9 then .load (.self (ghostReg 1 1 ⟨reg.val % R, Nat.mod_lt _ hR⟩))
      else .load (.self reg))
    (fun _ reg => by split_ifs <;> rfl)).toMesh3D opAdd opMul).run cfg
  have hcfg1_scr : ∀ q, cfg1 q (scratchReg r) = cfg q (ghostReg 1 1 r) := by
    intro q
    dsimp only [cfg1]
    rw [run_leafLocalAlg3D]
    simp only [hsdm.1, hsdm.2, ite_true, evalAlgOp_load, evalSrc_self]
  have hcfg1_gh : ∀ q, cfg1 q (ghostReg sx sy r) = cfg q (ghostReg sx sy r) := by
    intro q
    dsimp only [cfg1]
    rw [run_leafLocalAlg3D]
    simp only [hdm.1, hne9, ite_false, evalAlgOp_load, evalSrc_self]
  set cfg2 := ((AlgebraicMesh3D.routePermRegs (opBudget := 9 * opBudget) (ghostPerm b hb dx dy)
    (fun reg => decide (reg.val / R = 9))).toMesh3D opAdd opMul).run cfg1
  have hcfg2_scr : cfg2 p (scratchReg r) =
      cfg ((ghostPerm b hb dx dy).symm p) (ghostReg 1 1 r) := by
    dsimp only [cfg2]
    rw [AlgebraicMesh3D.run_routePermRegs]
    simp only [hsdm.1, decide_true, ite_true, hcfg1_scr]
  have hcfg2_gh : cfg2 p (ghostReg sx sy r) = cfg p (ghostReg sx sy r) := by
    dsimp only [cfg2]
    rw [AlgebraicMesh3D.run_routePermRegs]
    simp only [hdm.1, hne9, decide_false, Bool.false_eq_true, ite_false, hcfg1_gh]
  rw [run_leafLocalAlg3D]
  by_cases hslot : (sx, sy) = (dx, dy)
  · rcases Prod.mk.inj hslot with ⟨rfl, rfl⟩
    simp only [hdm.1, hdm.2, ite_true]
    cases hc : ghostCoord2D b hb p sx sy with
    | none => simp
    | some c =>
      simp only [evalAlgOp_load, evalSrc_self]
      have hsr : (scratchReg ⟨r.val, r.isLt⟩) = scratchReg r := rfl
      rw [hsr, hcfg2_scr, ghostPerm_symm_apply hb sx sy p c hc]
  · have hne : (slotBank sx sy).val ≠ (slotBank dx dy).val := fun h => by
      obtain ⟨h1, h2⟩ := slotBank_inj h
      exact hslot (Prod.ext h1 h2)
    simp only [hdm.1, hne, hslot, ite_false, evalAlgOp_load, evalSrc_self, hcfg2_gh]

private def seqListAlg3D {L R opBudget : ℕ} :
    List (AlgebraicMesh3D L R opBudget) → AlgebraicMesh3D L R opBudget
  | [] => AlgebraicMesh3D.noop L R opBudget
  | P :: Ps => P.seq (seqListAlg3D Ps)

private theorem steps_seqListAlg3D {L R opBudget : ℕ} (Ps : List (AlgebraicMesh3D L R opBudget)) :
    (seqListAlg3D Ps).steps = (Ps.map AlgebraicMesh3D.steps).sum := by
  induction Ps with
  | nil => simp [seqListAlg3D]
  | cons P Ps ih => simp [seqListAlg3D, ih]

private theorem run_seqListAlg3D {L R opBudget : ℕ} (Ps : List (AlgebraicMesh3D L R opBudget))
    {α : Type*} (opAdd opMul : α → α → α) (cfg : Coord3D L → Fin R → Option α) :
    ((seqListAlg3D Ps).toMesh3D opAdd opMul).run cfg =
      Ps.foldl (fun c P => (P.toMesh3D opAdd opMul).run c) cfg := by
  induction Ps generalizing cfg with
  | nil => simp [seqListAlg3D]
  | cons P Ps ih => simp [seqListAlg3D, AlgebraicMesh3D.toMesh3D_seq, ih]

/-- Simulate `len` steps (`len ≤ b^2`) of `P : AlgebraicMesh2D (b^3) R opBudget` from offset `t0`
on `AlgebraicMesh3D (b^2) (10 * R) (9 * opBudget)`. -/
private noncomputable def simEpochAlg3D {b R opBudget : ℕ} (hb : 0 < b) (hR : 0 < R)
    (P : AlgebraicMesh2D (b ^ 3) R opBudget) (t0 len : ℕ) :
    AlgebraicMesh3D (b ^ 2) (10 * R) (9 * opBudget) :=
  let refreshAll := seqListAlg3D (ghostOffsets.map fun o => refreshGhostSlotAlg3D hb hR o.1 o.2)
  let simStepProg : ℕ → Coord3D (b ^ 2) → Fin (10 * R) → AlgOp Dir3D (10 * R) :=
    fun k p reg =>
      let bank := reg.val / R
      let r : Fin R := ⟨reg.val % R, Nat.mod_lt _ hR⟩
      if hbank : bank < 9 then
        let dx : Fin 3 := ⟨bank / 3, by omega⟩
        let dy : Fin 3 := ⟨bank % 3, by omega⟩
        match ghostCoord2D b hb p dx dy with
        | none => .load .none
        | some c => translateAlgOp2DTo3D p.1 p.2.1 dx dy (P.prog (t0 + k) c r)
      else .load (.self reg)
  let simSteps : AlgebraicMesh3D (b ^ 2) (10 * R) (9 * opBudget) :=
    { steps := len
      prog := simStepProg
      mul_budget := fun k p => by
        let S := Finset.univ.filter fun reg : Fin (10 * R) => (simStepProg k p reg).isMul = true
        let bankSet (bk : Fin 9) : Finset (Fin (10 * R)) :=
          S.filter fun reg => reg.val / R = bk.val
        have hsub : S ⊆ Finset.univ.biUnion bankSet := by
          intro reg hreg
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hreg
          have hlt9 : reg.val / R < 9 := by
            by_contra hge
            dsimp only [simStepProg] at hreg
            simp only [hge, dite_false, AlgOp.isMul_load, Bool.false_eq_true] at hreg
          exact Finset.mem_biUnion.mpr ⟨⟨reg.val / R, hlt9⟩, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreg⟩, rfl⟩⟩
        have hbank_card : ∀ bk : Fin 9, (bankSet bk).card ≤ opBudget := by
          intro bk
          let dx : Fin 3 := ⟨bk.val / 3, by omega⟩
          let dy : Fin 3 := ⟨bk.val % 3, by omega⟩
          cases hc : ghostCoord2D b hb p dx dy with
          | none =>
            refine (Finset.card_le_card (t := ∅) ?_).trans (Nat.zero_le _)
            intro reg hreg
            simp only [bankSet, S, Finset.mem_filter, Finset.mem_univ, true_and] at hreg
            rcases hreg with ⟨hmul, hbk⟩
            dsimp only [simStepProg] at hmul
            simp only [hbk, bk.isLt, dite_true] at hmul
            change (match ghostCoord2D b hb p dx dy with
              | none => AlgOp.load .none
              | some c => _).isMul = true at hmul
            rw [hc] at hmul
            simp at hmul
          | some c =>
            let T := Finset.univ.filter fun r : Fin R => (P.prog (t0 + k) c r).isMul = true
            refine (Finset.card_le_card_of_injOn (fun reg => ⟨reg.val % R, Nat.mod_lt _ hR⟩)
              ?_ ?_).trans (P.mul_budget (t0 + k) c)
            · intro reg hreg
              simp only [Finset.mem_coe, bankSet, S, Finset.mem_filter, Finset.mem_univ,
                true_and] at hreg
              rcases hreg with ⟨hmul, hbk⟩
              dsimp only [simStepProg] at hmul
              simp only [hbk, bk.isLt, dite_true] at hmul
              change (match ghostCoord2D b hb p dx dy with
                | none => AlgOp.load .none
                | some c => translateAlgOp2DTo3D p.1 p.2.1 dx dy
                    (P.prog (t0 + k) c ⟨reg.val % R, Nat.mod_lt _ hR⟩)).isMul = true at hmul
              rw [hc, isMul_translateAlgOp2DTo3D] at hmul
              simp [hmul]
            · intro r₁ hr₁ r₂ hr₂ hEq
              simp only [Finset.mem_coe, bankSet, Finset.mem_filter] at hr₁ hr₂
              have hmod : r₁.val % R = r₂.val % R := congrArg Fin.val hEq
              have hdiv : r₁.val / R = r₂.val / R := hr₁.2.trans hr₂.2.symm
              exact Fin.ext (by rw [← Nat.div_add_mod r₁.val R, ← Nat.div_add_mod r₂.val R,
                hdiv, hmod])
        calc
          S.card ≤ (Finset.univ.biUnion bankSet).card := Finset.card_le_card hsub
          _ ≤ ∑ bk : Fin 9, (bankSet bk).card := Finset.card_biUnion_le
          _ ≤ ∑ _bk : Fin 9, opBudget := Finset.sum_le_sum fun bk _ => hbank_card bk
          _ = 9 * opBudget := by simp }
  refreshAll.seq simSteps

private theorem steps_simEpochAlg3D {b R opBudget : ℕ} (hb : 0 < b) (hR : 0 < R)
    (P : AlgebraicMesh2D (b ^ 3) R opBudget) (t0 len : ℕ) :
    (simEpochAlg3D hb hR P t0 len).steps = 8 * (14 * b ^ 2 + 2) + len := by
  dsimp only [simEpochAlg3D]
  rw [AlgebraicMesh3D.steps_seq, steps_seqListAlg3D]
  simp only [ghostOffsets_eq, List.map_cons, List.map_nil, steps_refreshGhostSlotAlg3D,
    List.sum_cons, List.sum_nil]
  ring

private theorem run_simEpochAlg3D {b R opBudget : ℕ} (hb : 0 < b) (hR : 0 < R)
    (P : AlgebraicMesh2D (b ^ 3) R opBudget) (t0 len : ℕ) (hlen : len ≤ b ^ 2)
    {α : Type*} (opAdd opMul : α → α → α)
    (cfg2 : Coord2D (b ^ 3) → Fin R → Option α)
    (cfg3 : Coord3D (b ^ 2) → Fin (10 * R) → Option α)
    (hmatch : ∀ p r, cfg3 p (ghostReg 1 1 r) = cfg2 ((embed2DTo3D b hb).symm p) r) :
    ∀ p r,
      ((simEpochAlg3D hb hR P t0 len).toMesh3D opAdd opMul).run cfg3 p (ghostReg 1 1 r) =
        Mesh2D.runSteps (fun t => (P.toMesh2D opAdd opMul).trans (t0 + t)) len cfg2
          ((embed2DTo3D b hb).symm p) r := by
  dsimp only [simEpochAlg3D]
  rw [AlgebraicMesh3D.toMesh3D_seq, Mesh3D.run_seq]
  set cfgR := ((seqListAlg3D (ghostOffsets.map fun o =>
    refreshGhostSlotAlg3D (opBudget := opBudget) hb hR o.1 o.2)).toMesh3D opAdd opMul).run cfg3
  have hrefresh : ∀ (p : Coord3D (b ^ 2)) (dx dy : Fin 3) (r : Fin R),
      cfgR p (ghostReg dx dy r) =
        match ghostCoord2D b hb p dx dy with
        | some c => cfg2 c r
        | none => none := by
    have hfold : ∀ (L : List (Fin 3 × Fin 3))
        (c0 : Coord3D (b ^ 2) → Fin (10 * R) → Option α),
        (∀ p r, c0 p (ghostReg 1 1 r) = cfg2 ((embed2DTo3D b hb).symm p) r) →
        (∀ o ∈ L, o ≠ (1, 1)) →
        (∀ p r, ((seqListAlg3D (L.map fun o =>
            refreshGhostSlotAlg3D (opBudget := opBudget) hb hR o.1 o.2)).toMesh3D opAdd opMul).run
            c0 p (ghostReg 1 1 r) = cfg2 ((embed2DTo3D b hb).symm p) r) ∧
        (∀ p dx dy r, (dx, dy) ∈ L →
          ((seqListAlg3D (L.map fun o =>
            refreshGhostSlotAlg3D (opBudget := opBudget) hb hR o.1 o.2)).toMesh3D opAdd opMul).run
            c0 p (ghostReg dx dy r) =
            match ghostCoord2D b hb p dx dy with
            | some c => cfg2 c r
            | none => none) := by
      intro L
      induction L with
      | nil =>
        intro c0 hc0 _
        simp only [List.map_nil, run_seqListAlg3D, List.foldl_nil]
        exact ⟨hc0, fun _ _ _ _ h => nomatch h⟩
      | cons hd tl ih =>
        intro c0 hc0 hne
        have hhd_ne : hd ≠ (1, 1) := hne hd (List.mem_cons_self ..)
        set c1 := ((refreshGhostSlotAlg3D (opBudget := opBudget) hb hR hd.1 hd.2).toMesh3D
          opAdd opMul).run c0
        have hc1_center : ∀ p r, c1 p (ghostReg 1 1 r) = cfg2 ((embed2DTo3D b hb).symm p) r := by
          intro p r
          dsimp only [c1]
          rw [run_refreshGhostSlotAlg3D hb hR hd.1 hd.2 opAdd opMul c0 p 1 1 r]
          have h1ne : ((1, 1) : Fin 3 × Fin 3) ≠ (hd.1, hd.2) := fun h => hhd_ne h.symm
          simp [h1ne, hc0 p r]
        have hc1_hd : ∀ p r, c1 p (ghostReg hd.1 hd.2 r) =
            match ghostCoord2D b hb p hd.1 hd.2 with
            | some c => cfg2 c r
            | none => none := by
          intro p r
          dsimp only [c1]
          rw [run_refreshGhostSlotAlg3D hb hR hd.1 hd.2 opAdd opMul c0 p hd.1 hd.2 r]
          simp only [ite_true]
          cases hc : ghostCoord2D b hb p hd.1 hd.2 with
          | none => rfl
          | some c =>
            dsimp only
            rw [hc0 (embed2DTo3D b hb c) r, Equiv.symm_apply_apply]
        have ihtl := ih c1 hc1_center (fun o ho => hne o (List.mem_cons_of_mem hd ho))
        have hseq : ((seqListAlg3D ((hd :: tl).map fun o =>
            refreshGhostSlotAlg3D (opBudget := opBudget) hb hR o.1 o.2)).toMesh3D opAdd opMul).run
            c0 =
            ((seqListAlg3D (tl.map fun o =>
              refreshGhostSlotAlg3D (opBudget := opBudget) hb hR o.1 o.2)).toMesh3D opAdd opMul).run
              c1 := by
          simp only [List.map_cons, run_seqListAlg3D, List.foldl_cons, c1]
        rw [hseq]
        refine ⟨ihtl.1, fun p dx dy r hmem => ?_⟩
        rcases List.mem_cons.mp hmem with heq | htl
        · subst heq
          by_cases hdup : (dx, dy) ∈ tl
          · exact ihtl.2 p dx dy r hdup
          · have hpres : ∀ (M : List (Fin 3 × Fin 3))
                (cm : Coord3D (b ^ 2) → Fin (10 * R) → Option α),
                (dx, dy) ∉ M →
                ((seqListAlg3D (M.map fun o =>
                  refreshGhostSlotAlg3D (opBudget := opBudget) hb hR o.1 o.2)).toMesh3D
                  opAdd opMul).run cm p (ghostReg dx dy r) = cm p (ghostReg dx dy r) := by
              intro M
              induction M with
              | nil =>
                intro _ _
                simp only [List.map_nil, run_seqListAlg3D, List.foldl_nil]
              | cons a as ihas =>
                intro cm hnot
                have hne_a : (dx, dy) ≠ (a.1, a.2) := fun h =>
                  hnot (List.mem_cons.mpr (Or.inl h))
                have hnot_as : (dx, dy) ∉ as := fun h => hnot (List.mem_cons_of_mem a h)
                have hstep_seq : ((seqListAlg3D ((a :: as).map fun o =>
                    refreshGhostSlotAlg3D (opBudget := opBudget) hb hR o.1 o.2)).toMesh3D
                    opAdd opMul).run cm =
                    ((seqListAlg3D (as.map fun o =>
                      refreshGhostSlotAlg3D (opBudget := opBudget) hb hR o.1 o.2)).toMesh3D
                      opAdd opMul).run
                      (((refreshGhostSlotAlg3D (opBudget := opBudget) hb hR a.1 a.2).toMesh3D
                        opAdd opMul).run cm) := by
                  simp only [List.map_cons, run_seqListAlg3D, List.foldl_cons]
                rw [hstep_seq, ihas _ hnot_as,
                  run_refreshGhostSlotAlg3D hb hR a.1 a.2 opAdd opMul cm p dx dy r,
                  ite_eq_right_iff.mpr (fun h => False.elim (hne_a h))]
            rw [hpres tl c1 hdup]
            exact hc1_hd p r
        · exact ihtl.2 p dx dy r htl
    have hne_all : ∀ o ∈ ghostOffsets, o ≠ (1, 1) := fun o ho => (mem_ghostOffsets_iff o).mp ho
    obtain ⟨hc, hrest⟩ := hfold ghostOffsets cfg3 hmatch hne_all
    intro p dx dy r
    by_cases h11 : (dx, dy) = (1, 1)
    · cases h11
      dsimp only [cfgR]
      rw [hc p r, ghostCoord2D_center]
    · dsimp only [cfgR]
      exact hrest p dx dy r ((mem_ghostOffsets_iff (dx, dy)).mpr h11)
  set simMesh := ({ steps := len, prog := _, mul_budget := _ } :
    AlgebraicMesh3D (b ^ 2) (10 * R) (9 * opBudget)).toMesh3D opAdd opMul
  have hsim : ∀ k ≤ len, ∀ (p : Coord3D (b ^ 2)) (dx dy : Fin 3) (r : Fin R),
      slotDist1D dx p.1 ≤ len - k → slotDist1D dy p.2.1 ≤ len - k →
      Mesh3D.runSteps simMesh.trans k cfgR p (ghostReg dx dy r) =
        match ghostCoord2D b hb p dx dy with
        | some c => Mesh2D.runSteps (fun t => (P.toMesh2D opAdd opMul).trans (t0 + t)) k cfg2 c r
        | none => none := by
    intro k
    induction k with
    | zero =>
      intro _ p dx dy r _ _
      exact hrefresh p dx dy r
    | succ k ih =>
      intro hk p dx dy r hdx hdy
      have hkx : slotDist1D dx p.1 < len - k := by omega
      have hky : slotDist1D dy p.2.1 < len - k := by omega
      set prev := Mesh3D.runSteps simMesh.trans k cfgR
      have hdm := ghostReg_div_mod hR dx dy r
      have hbk9 : (slotBank dx dy).val < 9 := by dsimp [slotBank]; omega
      have hdx_val : (ghostReg dx dy r).val / R / 3 = dx.val := by
        rw [hdm.1]; dsimp [slotBank]; omega
      have hdy_val : (ghostReg dx dy r).val / R % 3 = dy.val := by
        rw [hdm.1]; dsimp [slotBank]; omega
      have hdx_eq : (⟨(ghostReg dx dy r).val / R / 3, by omega⟩ : Fin 3) = dx := Fin.ext hdx_val
      have hdy_eq : (⟨(ghostReg dx dy r).val / R % 3, by omega⟩ : Fin 3) = dy := Fin.ext hdy_val
      have hr_eq : (⟨(ghostReg dx dy r).val % R, Nat.mod_lt _ hR⟩ : Fin R) = r :=
        Fin.ext hdm.2
      rw [Mesh3D.runSteps_succ, Mesh3D.step_apply, AlgebraicMesh3D.trans_toMesh3D]
      change evalAlgOp opAdd opMul (prev p) (fun d => (neighbor3D p d).map prev)
        (if hbank : (ghostReg dx dy r).val / R < 9 then
          match ghostCoord2D b hb p ⟨(ghostReg dx dy r).val / R / 3, by omega⟩
              ⟨(ghostReg dx dy r).val / R % 3, by omega⟩ with
          | none => AlgOp.load .none
          | some c => translateAlgOp2DTo3D p.1 p.2.1
              ⟨(ghostReg dx dy r).val / R / 3, by omega⟩
              ⟨(ghostReg dx dy r).val / R % 3, by omega⟩
              (P.prog (t0 + k) c ⟨(ghostReg dx dy r).val % R, Nat.mod_lt _ hR⟩)
        else .load (.self (ghostReg dx dy r))) = _
      have h9 : (ghostReg dx dy r).val / R < 9 := by omega
      simp only [h9, dite_true, hdx_eq, hdy_eq, hr_eq]
      cases hc : ghostCoord2D b hb p dx dy with
      | none => rfl
      | some c =>
        have hsrc : ∀ src : SrcLoc Dir2D R,
            evalSrc (prev p) (fun d => (neighbor3D p d).map prev)
              (translateSrc2DTo3D p.1 p.2.1 dx dy src) =
            evalSrc (Mesh2D.runSteps (fun t => (P.toMesh2D opAdd opMul).trans (t0 + t)) k cfg2 c)
              (fun d2 => (neighbor2D c d2).map
                (Mesh2D.runSteps (fun t => (P.toMesh2D opAdd opMul).trans (t0 + t)) k cfg2))
              src := by
          intro src
          cases src with
          | none => rfl
          | self r' =>
            simp only [translateSrc2DTo3D, evalSrc_self]
            have h1 := ih (by omega) p dx dy r' (le_of_lt hkx) (le_of_lt hky)
            rw [hc] at h1
            exact h1
          | nbr d2 r' =>
            simp only [translateSrc2DTo3D]
            obtain ⟨md3, dx', dy', p', hlook, hnbr, hdx', hdy', hc'⟩ :=
              ghostNbrLookup_spec hb p dx dy (len - k) (by omega) hkx hky c hc d2
            rw [hlook]
            have hp' := ih (by omega) p' dx' dy' r' hdx' hdy'
            rw [hc'] at hp'
            have hrhs : ((neighbor2D c d2).map
                (Mesh2D.runSteps (fun t => (P.toMesh2D opAdd opMul).trans (t0 + t)) k cfg2)).bind
                (fun ns => ns r') =
                match neighbor2D c d2 with
                | some c' =>
                  Mesh2D.runSteps (fun t => (P.toMesh2D opAdd opMul).trans (t0 + t)) k cfg2 c' r'
                | none => none := by cases neighbor2D c d2 <;> rfl
            cases md3 with
            | none =>
              subst hnbr
              simp only [evalSrc_self, evalSrc_nbr, hrhs]
              exact hp'
            | some d3 =>
              simp only [evalSrc_nbr, hnbr, Option.map_some, Option.bind_some, hrhs]
              exact hp'
        dsimp only
        rw [Mesh2D.runSteps_succ, Mesh2D.step_apply, AlgebraicMesh2D.trans_toMesh2D]
        cases hop : P.prog (t0 + k) c r with
        | load s => simp only [translateAlgOp2DTo3D, evalAlgOp_load, hsrc]
        | add s₁ s₂ => simp only [translateAlgOp2DTo3D, evalAlgOp_add, hsrc]
        | mul s₁ s₂ => simp only [translateAlgOp2DTo3D, evalAlgOp_mul, hsrc]
  intro p r
  have hfinal := hsim len le_rfl p 1 1 r (by simp) (by simp)
  rw [ghostCoord2D_center] at hfinal
  rw [Mesh3D.run_eq_runSteps, AlgebraicMesh3D.steps_toMesh3D]
  exact hfinal

private noncomputable def simLoopAlg3D {b R opBudget : ℕ} (hb : 0 < b) (hR : 0 < R)
    (P : AlgebraicMesh2D (b ^ 3) R opBudget) :
    ℕ → ℕ → ℕ → AlgebraicMesh3D (b ^ 2) (10 * R) (9 * opBudget)
  | 0, t0, rem =>
    if rem = 0 then AlgebraicMesh3D.noop (b ^ 2) (10 * R) (9 * opBudget)
    else simEpochAlg3D hb hR P t0 rem
  | e + 1, t0, rem =>
    (simEpochAlg3D hb hR P t0 (b ^ 2)).seq (simLoopAlg3D hb hR P e (t0 + b ^ 2) rem)

private theorem steps_simLoopAlg3D {b R opBudget : ℕ} (hb : 0 < b) (hR : 0 < R)
    (P : AlgebraicMesh2D (b ^ 3) R opBudget) :
    ∀ e t0 rem,
      (simLoopAlg3D hb hR P e t0 rem).steps ≤ e * (113 * b ^ 2 + 16) +
        (if rem = 0 then 0 else 112 * b ^ 2 + 16 + rem)
  | 0, t0, rem => by
    dsimp only [simLoopAlg3D]
    by_cases hr0 : rem = 0
    · simp [hr0]
    · simp only [hr0, ite_false, zero_mul, zero_add]
      rw [steps_simEpochAlg3D]
      omega
  | e + 1, t0, rem => by
    dsimp only [simLoopAlg3D]
    rw [AlgebraicMesh3D.steps_seq, steps_simEpochAlg3D]
    have ih := steps_simLoopAlg3D hb hR P e (t0 + b ^ 2) rem
    have hlin : (e + 1) * (113 * b ^ 2 + 16) = (113 * b ^ 2 + 16) + e * (113 * b ^ 2 + 16) := by
      ring
    omega

private theorem run_simLoopAlg3D {b R opBudget : ℕ} (hb : 0 < b) (hR : 0 < R)
    (P : AlgebraicMesh2D (b ^ 3) R opBudget) {α : Type*} (opAdd opMul : α → α → α) :
    ∀ e t0 rem, rem ≤ b ^ 2 →
      ∀ (cfg2 : Coord2D (b ^ 3) → Fin R → Option α)
        (cfg3 : Coord3D (b ^ 2) → Fin (10 * R) → Option α),
        (∀ p r, cfg3 p (ghostReg 1 1 r) =
          Mesh2D.runSteps (P.toMesh2D opAdd opMul).trans t0 cfg2 ((embed2DTo3D b hb).symm p) r) →
        ∀ p r,
          ((simLoopAlg3D hb hR P e t0 rem).toMesh3D opAdd opMul).run cfg3 p (ghostReg 1 1 r) =
            Mesh2D.runSteps (P.toMesh2D opAdd opMul).trans (t0 + e * b ^ 2 + rem) cfg2
              ((embed2DTo3D b hb).symm p) r
  | 0, t0, rem, hrem, cfg2, cfg3, hmatch, p, r => by
    dsimp only [simLoopAlg3D]
    by_cases hr0 : rem = 0
    · subst hr0
      simp only [ite_true, AlgebraicMesh3D.run_noop, zero_mul, add_zero]
      exact hmatch p r
    · simp only [hr0, ite_false, zero_mul, add_zero]
      rw [run_simEpochAlg3D hb hR P t0 rem hrem opAdd opMul _ cfg3 hmatch p r, runSteps_shift_2D]
  | e + 1, t0, rem, hrem, cfg2, cfg3, hmatch, p, r => by
    dsimp only [simLoopAlg3D]
    rw [AlgebraicMesh3D.toMesh3D_seq, Mesh3D.run_seq]
    have hmid : ∀ q r',
        ((simEpochAlg3D hb hR P t0 (b ^ 2)).toMesh3D opAdd opMul).run cfg3 q (ghostReg 1 1 r') =
          Mesh2D.runSteps (P.toMesh2D opAdd opMul).trans (t0 + b ^ 2) cfg2
            ((embed2DTo3D b hb).symm q) r' := fun q r' => by
      rw [run_simEpochAlg3D hb hR P t0 (b ^ 2) le_rfl opAdd opMul _ cfg3 hmatch q r',
        runSteps_shift_2D]
    have hrest := run_simLoopAlg3D hb hR P opAdd opMul e (t0 + b ^ 2) rem hrem cfg2 _ hmid p r
    rw [show t0 + b ^ 2 + e * b ^ 2 + rem = t0 + (e + 1) * b ^ 2 + rem by ring] at hrest
    exact hrest

/-- Algebraic ghost-cell simulation of `P : AlgebraicMesh2D (b ^ 3) R opBudget` on a
`b^2 × b^2 × b^2` 3-D algebraic mesh with `10 * R` registers and multiplication budget
`9 * opBudget`. -/
noncomputable def simulateAlg2DOn3D {b R opBudget : ℕ} (hb : 0 < b) (hR : 0 < R)
    (P : AlgebraicMesh2D (b ^ 3) R opBudget) :
    AlgebraicMesh3D (b ^ 2) (10 * R) (9 * opBudget) :=
  simLoopAlg3D hb hR P (P.steps / b ^ 2) 0 (P.steps % b ^ 2)

/-- Step bound for `simulateAlg2DOn3D`: at most `129 * P.steps + 128 * b^2`. -/
theorem steps_simulateAlg2DOn3D_le {b R opBudget : ℕ} (hb : 0 < b) (hR : 0 < R)
    (P : AlgebraicMesh2D (b ^ 3) R opBudget) :
    (simulateAlg2DOn3D hb hR P).steps ≤ 129 * P.steps + 128 * b ^ 2 := by
  have hs : 1 ≤ b ^ 2 := by
    have : 1 ≤ b := hb
    nlinarith
  have h := steps_simLoopAlg3D hb hR P (P.steps / b ^ 2) 0 (P.steps % b ^ 2)
  have hdm : b ^ 2 * (P.steps / b ^ 2) + P.steps % b ^ 2 = P.steps :=
    Nat.div_add_mod P.steps (b ^ 2)
  have h1 : (P.steps / b ^ 2) * (113 * b ^ 2 + 16) ≤ 129 * (b ^ 2 * (P.steps / b ^ 2)) := by
    calc (P.steps / b ^ 2) * (113 * b ^ 2 + 16)
        ≤ (P.steps / b ^ 2) * (129 * b ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 129 * (b ^ 2 * (P.steps / b ^ 2)) := by ring
  by_cases hr0 : P.steps % b ^ 2 = 0
  · simp only [simulateAlg2DOn3D, hr0, ite_true, add_zero] at h ⊢
    omega
  · have hrem_pos : 1 ≤ P.steps % b ^ 2 := Nat.pos_of_ne_zero hr0
    simp only [simulateAlg2DOn3D, hr0, ite_false] at h ⊢
    omega

/-- Leaf 3-D general `(⊕, ⊗)` matrix multiplication of `b^3 × b^3` matrices on a `b^2 × b^2 × b^2`
3-D algebraic mesh (60 registers, multiplication budget 9), reading `A(i, j)` from register `0` and
`B(i, j)` from register `1` at `embed2DTo3D b hb (i, j)` and writing
`generalMatMulOptMat opAdd opMul A B i j` to register `2` in at most `517 * b^3` steps. -/
noncomputable def leafMatMul3D (b : ℕ) (hb : 0 < b) : AlgebraicMesh3D (b ^ 2) 60 9 :=
  let setup : AlgebraicMesh3D (b ^ 2) 60 9 :=
    leafLocalAlg3D
      (fun _ reg =>
        if reg = ghostReg (R := 6) 1 1 0 then .load (.self 0)
        else if reg = ghostReg (R := 6) 1 1 1 then .load (.self 1)
        else .load .none)
      (fun _ reg => by split_ifs <;> rfl)
  let body : AlgebraicMesh3D (b ^ 2) 60 9 :=
    simulateAlg2DOn3D hb (by omega : 0 < 6) (systolicMatMul2D (b ^ 3))
  let teardown : AlgebraicMesh3D (b ^ 2) 60 9 :=
    leafLocalAlg3D
      (fun _ reg =>
        if reg = 2 then .load (.self (ghostReg (R := 6) 1 1 5))
        else .load (.self reg))
      (fun _ reg => by split_ifs <;> rfl)
  (setup.seq body).seq teardown

/-- Step bound for `leafMatMul3D`: at most `517 * b^3` steps for every `b ≥ 1`. -/
theorem steps_leafMatMul3D_le (b : ℕ) (hb : 0 < b) :
    (leafMatMul3D b hb).steps ≤ 517 * b ^ 3 := by
  dsimp only [leafMatMul3D]
  simp only [AlgebraicMesh3D.steps_seq]
  have hloc : ∀ f hn, (leafLocalAlg3D (L := b ^ 2) (R := 60) (opBudget := 9) f hn).steps = 1 :=
    fun _ _ => rfl
  simp only [hloc]
  have hbody := steps_simulateAlg2DOn3D_le hb (by omega : 0 < 6) (systolicMatMul2D (b ^ 3))
  rw [steps_systolicMatMul2D] at hbody
  have h1 : b ^ 2 ≤ b ^ 3 := by
    have : 1 ≤ b := hb
    nlinarith [sq_nonneg b]
  have h2 : 1 ≤ b ^ 3 := by
    have : 1 ≤ b := hb
    nlinarith [sq_nonneg b]
  omega

/-- Exactness of `leafMatMul3D` on `Option α`-valued matrices (supporting `none` padding). -/
theorem run_leafMatMul3D_opt {b : ℕ} (hb : 0 < b) {α : Type*} (opAdd opMul : α → α → α)
    (A B : Matrix (Fin (b ^ 3)) (Fin (b ^ 3)) (Option α))
    (cfg : Coord3D (b ^ 2) → Fin 60 → Option α)
    (hA : ∀ i j, cfg (embed2DTo3D b hb (i, j)) 0 = A i j)
    (hB : ∀ i j, cfg (embed2DTo3D b hb (i, j)) 1 = B i j)
    (i j : Fin (b ^ 3)) :
    ((leafMatMul3D b hb).toMesh3D opAdd opMul).run cfg (embed2DTo3D b hb (i, j)) 2 =
      generalMatMulOptMat opAdd opMul A B i j := by
  dsimp only [leafMatMul3D]
  simp only [AlgebraicMesh3D.toMesh3D_seq, Mesh3D.run_seq]
  let cfg2 : Coord2D (b ^ 3) → Fin 6 → Option α := fun c r =>
    if r = 0 then A c.1 c.2 else if r = 1 then B c.1 c.2 else none
  set cfgSetup := ((leafLocalAlg3D (L := b ^ 2) (R := 60) (opBudget := 9)
    (fun _ reg =>
      if reg = ghostReg (R := 6) 1 1 0 then .load (.self 0)
      else if reg = ghostReg (R := 6) 1 1 1 then .load (.self 1)
      else .load .none)
    (fun _ reg => by split_ifs <;> rfl)).toMesh3D opAdd opMul).run cfg
  have hsetup : ∀ p (r : Fin 6), cfgSetup p (ghostReg (R := 6) 1 1 r) =
      cfg2 ((embed2DTo3D b hb).symm p) r := by
    intro p r
    dsimp only [cfgSetup]
    rw [run_leafLocalAlg3D]
    have hA' : cfg p 0 = A ((embed2DTo3D b hb).symm p).1 ((embed2DTo3D b hb).symm p).2 := by
      have := hA ((embed2DTo3D b hb).symm p).1 ((embed2DTo3D b hb).symm p).2
      simpa using this
    have hB' : cfg p 1 = B ((embed2DTo3D b hb).symm p).1 ((embed2DTo3D b hb).symm p).2 := by
      have := hB ((embed2DTo3D b hb).symm p).1 ((embed2DTo3D b hb).symm p).2
      simpa using this
    fin_cases r <;> simp [ghostReg, slotBank, cfg2, hA', hB']
  have hs : 0 < b ^ 2 := by positivity
  have hbody := run_simLoopAlg3D hb (by omega : 0 < 6) (systolicMatMul2D (b ^ 3)) opAdd opMul
    ((systolicMatMul2D (b ^ 3)).steps / b ^ 2) 0 ((systolicMatMul2D (b ^ 3)).steps % b ^ 2)
    (le_of_lt (Nat.mod_lt _ hs)) cfg2 cfgSetup hsetup (embed2DTo3D b hb (i, j)) 5
  have hdm : 0 + (systolicMatMul2D (b ^ 3)).steps / b ^ 2 * b ^ 2 +
      (systolicMatMul2D (b ^ 3)).steps % b ^ 2 = (systolicMatMul2D (b ^ 3)).steps := by
    rw [zero_add, Nat.mul_comm, Nat.div_add_mod]
  rw [hdm, Equiv.symm_apply_apply] at hbody
  rw [run_leafLocalAlg3D]
  simp only [ite_true, evalAlgOp_load, evalSrc_self]
  change ((simulateAlg2DOn3D hb (by omega : 0 < 6) (systolicMatMul2D (b ^ 3))).toMesh3D
    opAdd opMul).run cfgSetup (embed2DTo3D b hb (i, j)) (ghostReg (R := 6) 1 1 5) = _
  rw [show simulateAlg2DOn3D hb (by omega : 0 < 6) (systolicMatMul2D (b ^ 3)) =
    simLoopAlg3D hb (by omega : 0 < 6) (systolicMatMul2D (b ^ 3))
      ((systolicMatMul2D (b ^ 3)).steps / b ^ 2) 0 ((systolicMatMul2D (b ^ 3)).steps % b ^ 2)
    by rfl, hbody]
  rw [← AlgebraicMesh2D.steps_toMesh2D (P := systolicMatMul2D (b ^ 3)) (opAdd := opAdd)
    (opMul := opMul), ← Mesh2D.run_eq_runSteps]
  exact run_systolicMatMul2D_opt opAdd opMul A B cfg2 (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (i, j)

/-- Exactness of `leafMatMul3D` on total matrices `A B : Matrix (Fin (b ^ 3)) (Fin (b ^ 3)) α`. -/
theorem run_leafMatMul3D {b : ℕ} (hb : 0 < b) {α : Type*} (opAdd opMul : α → α → α)
    (A B : Matrix (Fin (b ^ 3)) (Fin (b ^ 3)) α)
    (cfg : Coord3D (b ^ 2) → Fin 60 → Option α)
    (hA : ∀ i j, cfg (embed2DTo3D b hb (i, j)) 0 = some (A i j))
    (hB : ∀ i j, cfg (embed2DTo3D b hb (i, j)) 1 = some (B i j))
    (i j : Fin (b ^ 3)) :
    ((leafMatMul3D b hb).toMesh3D opAdd opMul).run cfg (embed2DTo3D b hb (i, j)) 2 =
      generalMatMulOpt opAdd opMul A B i j :=
  run_leafMatMul3D_opt hb opAdd opMul (fun r c => some (A r c)) (fun r c => some (B r c))
    cfg hA hB i j

end Papers.arxiv_2412_14441
