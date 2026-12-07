module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shahabi, Reza Ghiassi, "A Numerical
   Technique for Coupling the Momentum and the Continuity Equations for Semi-Implicit 3D Ocean
   Models", arXiv:2408.00990 (v1), https://arxiv.org/abs/2408.00990v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00990.VerticalSweep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Instrumented Iterative Double-Sweep Implementation and Exact $O(n_k)$ Complexity

This module formalizes an operation-instrumented iterative implementation of the vertical
double-sweep momentum–elevation coupling algorithm of Shahabi and Ghiassi (`arXiv:2408.00990v1`,
Section 3 Steps 1–4 and Section 4.3) and formally connects its counted scalar arithmetic
operations to the mathematical recurrences and per-layer bound in
`Papers.arxiv_2408_00990.VerticalSweep`.

## Main declarations

- **Operation-counting semantics**: `Counted`, `Counted.pure`, `Counted.bind`,
  `cAdd`, `cSub`, `cMul`, `cDiv`, `cNeg`.
- **Stage-wise iterative passes**: `colCoeffsIter`, `colForwardSweepIter`,
  `colBackwardSweepIter`, `colDepthDotIter`, and end-to-end `colCouplingIter`.
- **Functional correctness**: `colCoeffsIter_val_eq`, `colForwardSweepIter_val_eq`,
  `colBackwardSweepIter_val_eq`, `colDepthDotIter_val_eq`, `colCouplingIter_val_eq`,
  `colCouplingIter_solves_colMomentumDiscretization`.
- **Exact complexity & connection to `colCouplingOpCount`**: `colCoeffsIter_ops_eq`,
  `colForwardSweepIter_ops_eq`, `colBackwardSweepIter_ops_eq`, `colDepthDotIter_ops_eq`,
  `colCouplingIter_ops_eq`, `colCouplingIter_ops_le_colCouplingOpCount`,
  `colCouplingOpCount_eq_colCouplingIter_ops_add`, `colCouplingIter_ops_isBigO`,
  `colCouplingIter_ops_isTheta`, `colCouplingIter_ops_isLittleO_sq`.

## Source correspondence

- `source.tex` (`arXiv:2408.00990v1`), Section 3 summary steps (lines 478–485) and Section 4.3
  ("Efficiency of the Method", lines 46, 552–564):
  - Step 1 (column tridiagonal coefficients $a_k, b_k, c_k, d'_k$): `colCoeffsIter`.
  - Steps 2–3 (single-pass forward sweep for $e_k, \psi_k^{(1)}, \psi_k^{(2)}$):
    `colForwardSweepIter`.
  - Step 4 (single-pass backward sweep for $\Omega_k^{(1)}, \Omega_k^{(2)}$):
    `colBackwardSweepIter`.
  - Depth-integrated flux inner products for Eq. (33): `colDepthDotIter`.
  - End-to-end linear $O(n_k)$ / $\Theta(n_k)$ complexity of the instrumented iterative coupling:
    `colCouplingIter`, `colCouplingIter_ops_eq`, `colCouplingIter_ops_le_colCouplingOpCount`,
    `colCouplingIter_ops_isTheta`, `colCouplingIter_ops_isLittleO_sq`.
-/

public section

namespace Papers.arxiv_2408_00990

open scoped Matrix

/-! ### 1. Arithmetic Operation-Counting Monad -/

section OpCounter

/-- A computed value paired with the exact count of scalar arithmetic operations
(`+`, `-`, `*`, `/`, unary `-`) executed to produce it. -/
structure Counted (α : Type*) where
  /-- The computed output value. -/
  val : α
  /-- The exact number of scalar arithmetic operations executed. -/
  ops : ℕ

/-- Pure embedding into `Counted` charging zero arithmetic operations. -/
@[expose] def Counted.pure {α : Type*} (a : α) : Counted α := ⟨a, 0⟩

/-- Sequential composition in `Counted`, summing executed arithmetic operation counts. -/
@[expose] def Counted.bind {α β : Type*} (m : Counted α) (f : α → Counted β) : Counted β :=
  let r := f m.val
  ⟨r.val, m.ops + r.ops⟩

@[simp] theorem Counted.pure_val {α : Type*} (a : α) : (Counted.pure a).val = a := rfl
@[simp] theorem Counted.pure_ops {α : Type*} (a : α) : (Counted.pure a).ops = 0 := rfl
@[simp] theorem Counted.bind_val {α β : Type*} (m : Counted α) (f : α → Counted β) :
    (Counted.bind m f).val = (f m.val).val := rfl
@[simp] theorem Counted.bind_ops {α β : Type*} (m : Counted α) (f : α → Counted β) :
    (Counted.bind m f).ops = m.ops + (f m.val).ops := rfl

private instance instMonadCounted : Monad Counted where
  pure := Counted.pure
  bind := Counted.bind

/-- Instrumented scalar addition charging `1` arithmetic operation. -/
@[expose] noncomputable def cAdd (x y : ℝ) : Counted ℝ := ⟨x + y, 1⟩
/-- Instrumented scalar subtraction charging `1` arithmetic operation. -/
@[expose] noncomputable def cSub (x y : ℝ) : Counted ℝ := ⟨x - y, 1⟩
/-- Instrumented scalar multiplication charging `1` arithmetic operation. -/
@[expose] noncomputable def cMul (x y : ℝ) : Counted ℝ := ⟨x * y, 1⟩
/-- Instrumented scalar division charging `1` arithmetic operation. -/
@[expose] noncomputable def cDiv (x y : ℝ) : Counted ℝ := ⟨x / y, 1⟩
/-- Instrumented scalar negation charging `1` arithmetic operation. -/
@[expose] noncomputable def cNeg (x : ℝ) : Counted ℝ := ⟨-x, 1⟩

@[simp] theorem cAdd_val (x y : ℝ) : (cAdd x y).val = x + y := rfl
@[simp] theorem cAdd_ops (x y : ℝ) : (cAdd x y).ops = 1 := rfl
@[simp] theorem cSub_val (x y : ℝ) : (cSub x y).val = x - y := rfl
@[simp] theorem cSub_ops (x y : ℝ) : (cSub x y).ops = 1 := rfl
@[simp] theorem cMul_val (x y : ℝ) : (cMul x y).val = x * y := rfl
@[simp] theorem cMul_ops (x y : ℝ) : (cMul x y).ops = 1 := rfl
@[simp] theorem cDiv_val (x y : ℝ) : (cDiv x y).val = x / y := rfl
@[simp] theorem cDiv_ops (x y : ℝ) : (cDiv x y).ops = 1 := rfl
@[simp] theorem cNeg_val (x : ℝ) : (cNeg x).val = -x := rfl
@[simp] theorem cNeg_ops (x : ℝ) : (cNeg x).ops = 1 := rfl

end OpCounter

/-! ### 2. Stage 1: Iterative Assembly of Column Tridiagonal Coefficients -/

section CoeffsStage

/-- Arrays `(a, c, b, dPrime)` produced by Stage 1 of the column coupling algorithm. -/
structure ColCoeffsResult (nk : ℕ) where
  /-- Lower-diagonal coefficients `a_k`. -/
  a : Fin nk → ℝ
  /-- Upper-diagonal coefficients `c_k`. -/
  c : Fin nk → ℝ
  /-- Main-diagonal coefficients `b_k`. -/
  b : Fin nk → ℝ
  /-- Explicit column right-hand side `d'_k`. -/
  dPrime : Fin nk → ℝ

private noncomputable def colLayerCoeffStep {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) (k : Fin nk) : Counted (ℝ × ℝ × ℝ × ℝ) := do
  let ak ←
    if k.1 = 0 then pure 0
    else do
      let num ← cMul (nuFace k.castSucc) dt
      let negNum ← cNeg num
      let den ← cMul (dzFace k.castSucc) (dz k)
      cDiv negNum den
  let ck ←
    if k.1 + 1 = nk then pure 0
    else do
      let num ← cMul (nuFace k.succ) dt
      let negNum ← cNeg num
      let den ← cMul (dzFace k.succ) (dz k)
      cDiv negNum den
  let sumAC ← cAdd ak ck
  let bk ← cSub 1 sumAC
  let adv ← cMul dt (explicitTerm k)
  let baseRhs ← cAdd (uCurr k) adv
  let withWind ←
    if k.1 = 0 then do
      let ws ← cMul dt tauW
      let wTerm ← cDiv ws (dz k)
      cAdd baseRhs wTerm
    else pure baseRhs
  let dpk ←
    if k.1 + 1 = nk then do
      let bs ← cMul dt tauB
      let bTerm ← cDiv bs (dz k)
      cSub withWind bTerm
    else pure withWind
  pure (ak, ck, bk, dpk)

private lemma colLayerCoeffStep_val {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) (k : Fin nk) :
    (colLayerCoeffStep dt dz dzFace nuFace uCurr explicitTerm tauW tauB k).val =
      (colSubDiag dt dz dzFace nuFace k,
       colSuperDiag dt dz dzFace nuFace k,
       colDiag (colSubDiag dt dz dzFace nuFace) (colSuperDiag dt dz dzFace nuFace) k,
       colExplicitRhs dt dz uCurr explicitTerm tauW tauB k) := by
  simp only [colLayerCoeffStep, Pure.pure, Bind.bind, Counted.pure, Counted.bind,
    cMul, cNeg, cDiv, cAdd, cSub]
  ext <;> simp only [colSubDiag_apply, colSuperDiag_apply, colDiag_apply, colExplicitRhs_apply]
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> dsimp only <;> ring

private lemma colLayerCoeffStep_ops {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) (k : Fin nk) :
    (colLayerCoeffStep dt dz dzFace nuFace uCurr explicitTerm tauW tauB k).ops =
      12 - (if k.1 = 0 then 1 else 0) - (if k.1 + 1 = nk then 1 else 0) := by
  simp only [colLayerCoeffStep, Pure.pure, Bind.bind, Counted.pure, Counted.bind,
    cMul, cNeg, cDiv, cAdd, cSub]
  split_ifs <;> rfl

private noncomputable def colCoeffsLoop {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) :
    ∀ m : ℕ, m ≤ nk → ColCoeffsResult nk → Counted (ColCoeffsResult nk)
  | 0, _, acc => pure acc
  | m + 1, hm, acc => do
    let acc' ← colCoeffsLoop dt dz dzFace nuFace uCurr explicitTerm tauW tauB m
      (Nat.le_of_succ_le hm) acc
    let k : Fin nk := ⟨m, hm⟩
    let r ← colLayerCoeffStep dt dz dzFace nuFace uCurr explicitTerm tauW tauB k
    pure
      { a := Function.update acc'.a k r.1
        c := Function.update acc'.c k r.2.1
        b := Function.update acc'.b k r.2.2.1
        dPrime := Function.update acc'.dPrime k r.2.2.2 }

/-- Iterative Stage 1 loop computing `a`, `c`, `b`, and `dPrime` across layers `0, ..., nk - 1`
with exact scalar arithmetic operation instrumentation. -/
noncomputable def colCoeffsIter {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) : Counted (ColCoeffsResult nk) :=
  colCoeffsLoop dt dz dzFace nuFace uCurr explicitTerm tauW tauB nk le_rfl
    { a := fun _ ↦ 0, c := fun _ ↦ 0, b := fun _ ↦ 0, dPrime := fun _ ↦ 0 }

private lemma colCoeffsLoop_val_lt {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) :
    ∀ (m : ℕ) (hm : m ≤ nk) (acc : ColCoeffsResult nk) (k : Fin nk), k.1 < m →
      let res := (colCoeffsLoop dt dz dzFace nuFace uCurr explicitTerm tauW tauB m hm acc).val
      res.a k = colSubDiag dt dz dzFace nuFace k ∧
      res.c k = colSuperDiag dt dz dzFace nuFace k ∧
      res.b k = colDiag (colSubDiag dt dz dzFace nuFace) (colSuperDiag dt dz dzFace nuFace) k ∧
      res.dPrime k = colExplicitRhs dt dz uCurr explicitTerm tauW tauB k
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, hm, acc, k, hk => by
    simp only [colCoeffsLoop, Pure.pure, Bind.bind, Counted.bind_val, Counted.pure_val]
    have hstep := colLayerCoeffStep_val dt dz dzFace nuFace uCurr explicitTerm tauW tauB ⟨m, hm⟩
    by_cases hkm : k = ⟨m, hm⟩
    · subst hkm
      simp only [Function.update_self]
      rw [hstep]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have hk_lt : k.1 < m := by
        have hne : k.1 ≠ m := fun h ↦ hkm (Fin.ext h)
        omega
      have ih := colCoeffsLoop_val_lt dt dz dzFace nuFace uCurr explicitTerm tauW tauB
        m (Nat.le_of_succ_le hm) acc k hk_lt
      simp only [Function.update_of_ne hkm]
      exact ih

private lemma colCoeffsLoop_ops {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) :
    ∀ (m : ℕ) (hm : m ≤ nk) (acc : ColCoeffsResult nk),
      (colCoeffsLoop dt dz dzFace nuFace uCurr explicitTerm tauW tauB m hm acc).ops =
        if m = 0 then 0 else if m = nk then 12 * m - 2 else 12 * m - 1
  | 0, _, _ => rfl
  | m + 1, hm, acc => by
    simp only [colCoeffsLoop, Pure.pure, Bind.bind, Counted.bind_ops, Counted.pure_ops, add_zero]
    rw [colCoeffsLoop_ops dt dz dzFace nuFace uCurr explicitTerm tauW tauB
      m (Nat.le_of_succ_le hm) acc, colLayerCoeffStep_ops]
    rcases m with _ | m
    · by_cases h1 : 1 = nk
      · subst h1; simp
      · simp [h1]
    · have hne : m + 1 ≠ nk := by omega
      by_cases h2 : m + 2 = nk
      · subst h2; simp; omega
      · simp [hne, h2]; omega

/-- Functional equivalence of `colCoeffsIter` with `colSubDiag`, `colSuperDiag`, `colDiag`, and
`colExplicitRhs`. -/
theorem colCoeffsIter_val_eq {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) :
    (colCoeffsIter dt dz dzFace nuFace uCurr explicitTerm tauW tauB).val.a =
        colSubDiag dt dz dzFace nuFace ∧
      (colCoeffsIter dt dz dzFace nuFace uCurr explicitTerm tauW tauB).val.c =
        colSuperDiag dt dz dzFace nuFace ∧
      (colCoeffsIter dt dz dzFace nuFace uCurr explicitTerm tauW tauB).val.b =
        colDiag (colSubDiag dt dz dzFace nuFace) (colSuperDiag dt dz dzFace nuFace) ∧
      (colCoeffsIter dt dz dzFace nuFace uCurr explicitTerm tauW tauB).val.dPrime =
        colExplicitRhs dt dz uCurr explicitTerm tauW tauB := by
  refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_, funext fun k ↦ ?_, funext fun k ↦ ?_⟩
  · exact (colCoeffsLoop_val_lt dt dz dzFace nuFace uCurr explicitTerm tauW tauB
      nk le_rfl _ k k.2).1
  · exact (colCoeffsLoop_val_lt dt dz dzFace nuFace uCurr explicitTerm tauW tauB
      nk le_rfl _ k k.2).2.1
  · exact (colCoeffsLoop_val_lt dt dz dzFace nuFace uCurr explicitTerm tauW tauB
      nk le_rfl _ k k.2).2.2.1
  · exact (colCoeffsLoop_val_lt dt dz dzFace nuFace uCurr explicitTerm tauW tauB
      nk le_rfl _ k k.2).2.2.2

/-- Exact arithmetic operation count of `colCoeffsIter`: `0` when `nk = 0`, `10` when `nk = 1`, and
`12 * nk - 2` when `2 ≤ nk`. -/
theorem colCoeffsIter_ops_eq {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) :
    (colCoeffsIter dt dz dzFace nuFace uCurr explicitTerm tauW tauB).ops =
      if nk = 0 then 0 else if nk = 1 then 10 else 12 * nk - 2 := by
  unfold colCoeffsIter
  rw [colCoeffsLoop_ops]
  rcases nk with _ | _ | n <;> simp

/-- Stage-1 operation count is bounded above by `nk * colLayerCoeffOps`. -/
theorem colCoeffsIter_ops_le {nk : ℕ} (dt : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) :
    (colCoeffsIter dt dz dzFace nuFace uCurr explicitTerm tauW tauB).ops ≤
      nk * colLayerCoeffOps := by
  have hdef : colLayerCoeffOps = 12 := rfl
  rw [colCoeffsIter_ops_eq, hdef]
  split_ifs <;> omega

end CoeffsStage

/-! ### 3. Stage 2: Single-Pass Forward Sweep -/

section ForwardSweepStage

/-- Arrays `(e, psi1, psi2)` produced by the single-pass forward sweep. -/
structure ColForwardResult (nk : ℕ) where
  /-- Forward-sweep elimination multipliers `e_k`. -/
  e : Fin nk → ℝ
  /-- Explicit-part forward-sweep coefficients `ψ_k^{(1)}`. -/
  psi1 : Fin nk → ℝ
  /-- Barotropic-gradient forward-sweep coefficients `ψ_k^{(2)}`. -/
  psi2 : Fin nk → ℝ

private structure ColForwardState (nk : ℕ) where
  ePrev : ℝ
  psi1Prev : ℝ
  psi2Prev : ℝ
  res : ColForwardResult nk

private noncomputable def colForwardLayerStep {nk : ℕ} (barotropicRhs : ℝ)
    (a b c dPrime : Fin nk → ℝ) (k : Fin nk) (st : ColForwardState nk) :
    Counted (ColForwardState nk) := do
  let piv ←
    if k.1 = 0 then pure (b k)
    else do
      let ae ← cMul (a k) st.ePrev
      cAdd ae (b k)
  let ek ←
    if k.1 + 1 = nk then pure 0
    else do
      let nc ← cNeg (c k)
      cDiv nc piv
  let p1 ←
    if k.1 = 0 then cDiv (dPrime k) piv
    else do
      let ap ← cMul (a k) st.psi1Prev
      let num ← cSub (dPrime k) ap
      cDiv num piv
  let p2 ←
    if k.1 = 0 then cDiv barotropicRhs piv
    else do
      let ap ← cMul (a k) st.psi2Prev
      let num ← cSub barotropicRhs ap
      cDiv num piv
  pure
    { ePrev := ek
      psi1Prev := p1
      psi2Prev := p2
      res :=
        { e := Function.update st.res.e k ek
          psi1 := Function.update st.res.psi1 k p1
          psi2 := Function.update st.res.psi2 k p2 } }

private lemma colForwardLayerStep_ops {nk : ℕ} (barotropicRhs : ℝ)
    (a b c dPrime : Fin nk → ℝ) (k : Fin nk) (st : ColForwardState nk) :
    (colForwardLayerStep barotropicRhs a b c dPrime k st).ops =
      10 - (if k.1 = 0 then 6 else 0) - (if k.1 + 1 = nk then 2 else 0) := by
  simp only [colForwardLayerStep, Pure.pure, Bind.bind, Counted.pure, Counted.bind,
    cAdd, cMul, cNeg, cDiv, cSub]
  split_ifs <;> rfl

private lemma colForwardLayerStep_val {nk : ℕ} (barotropicRhs : ℝ)
    (a b c dPrime : Fin nk → ℝ) (k : Fin nk) (st : ColForwardState nk) :
    let piv := if k.1 = 0 then b k else a k * st.ePrev + b k
    let ek := if k.1 + 1 = nk then 0 else -c k / piv
    let p1 := if k.1 = 0 then dPrime k / piv else (dPrime k - a k * st.psi1Prev) / piv
    let p2 := if k.1 = 0 then barotropicRhs / piv else (barotropicRhs - a k * st.psi2Prev) / piv
    (colForwardLayerStep barotropicRhs a b c dPrime k st).val =
      { ePrev := ek
        psi1Prev := p1
        psi2Prev := p2
        res :=
          { e := Function.update st.res.e k ek
            psi1 := Function.update st.res.psi1 k p1
            psi2 := Function.update st.res.psi2 k p2 } } := by
  simp only [colForwardLayerStep, Pure.pure, Bind.bind, Counted.pure, Counted.bind,
    cAdd, cMul, cNeg, cDiv, cSub]
  split_ifs <;> rfl

private noncomputable def colForwardLoop {nk : ℕ} (barotropicRhs : ℝ)
    (a b c dPrime : Fin nk → ℝ) :
    ∀ m : ℕ, m ≤ nk → ColForwardState nk → Counted (ColForwardState nk)
  | 0, _, st => pure st
  | m + 1, hm, st => do
    let st' ← colForwardLoop barotropicRhs a b c dPrime m (Nat.le_of_succ_le hm) st
    colForwardLayerStep barotropicRhs a b c dPrime ⟨m, hm⟩ st'

/-- Single-pass instrumented iterative forward sweep computing `(e, psi1, psi2)` across layers
`0, ..., nk - 1` using only O(1) state registers `(ePrev, psi1Prev, psi2Prev)` per layer. -/
noncomputable def colForwardSweepIter {nk : ℕ} (g dt dh : ℝ)
    (a b c dPrime : Fin nk → ℝ) : Counted (ColForwardResult nk) :=
  if nk = 0 then
    pure { e := fun _ ↦ 0, psi1 := fun _ ↦ 0, psi2 := fun _ ↦ 0 }
  else do
    let ratio ← cDiv dt dh
    let prod ← cMul g ratio
    let barotropicRhs ← cNeg prod
    let init : ColForwardState nk :=
      { ePrev := 0
        psi1Prev := 0
        psi2Prev := 0
        res := { e := fun _ ↦ 0, psi1 := fun _ ↦ 0, psi2 := fun _ ↦ 0 } }
    let finSt ← colForwardLoop barotropicRhs a b c dPrime nk le_rfl init
    pure finSt.res

private lemma colForwardLoop_inv {nk : ℕ} (g dt dh : ℝ)
    (a b c dPrime : Fin nk → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ nk) (st : ColForwardState nk),
      let out := (colForwardLoop (-g * (dt / dh)) a b c dPrime m hm st).val
      (∀ (i : ℕ) (hi : i < m),
        let k : Fin nk := ⟨i, hi.trans_le hm⟩
        out.res.e k = (if i + 1 = nk then 0 else colSweepE a b c k) ∧
        out.res.psi1 k = colPsi1 a b c dPrime k ∧
        out.res.psi2 k = colPsi2 g dt dh a b c k) ∧
      (∀ (hm_pos : 0 < m),
        let kLast : Fin nk := ⟨m - 1, (Nat.sub_lt hm_pos zero_lt_one).trans_le hm⟩
        out.ePrev = (if m = nk then 0 else colSweepE a b c kLast) ∧
        out.psi1Prev = colPsi1 a b c dPrime kLast ∧
        out.psi2Prev = colPsi2 g dt dh a b c kLast)
  | 0, _, _ => ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun h0 ↦ absurd h0 (Nat.lt_irrefl _)⟩
  | m + 1, hm, st => by
    simp only [colForwardLoop, Bind.bind, Counted.bind_val]
    obtain ⟨ihArr, ihPrev⟩ := colForwardLoop_inv g dt dh a b c dPrime m (Nat.le_of_succ_le hm) st
    set st' := (colForwardLoop (-g * (dt / dh)) a b c dPrime m (Nat.le_of_succ_le hm) st).val
    let k : Fin nk := ⟨m, hm⟩
    set piv := if k.1 = 0 then b k else a k * st'.ePrev + b k
    have hpiv : piv = colSweepPivot a b c k := by
      dsimp only [piv]
      by_cases hm0 : m = 0
      · have hk0 : k.1 = 0 := hm0
        simp only [hk0, ↓reduceIte]
        exact (colSweepPivot_of_val_eq_zero a b c hk0).symm
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hePrev := (ihPrev hm_pos).1
        have hlt : m ≠ nk := Nat.ne_of_lt hm
        simp only [hlt, ↓reduceIte] at hePrev
        simp only [k, hm0, ↓reduceIte]
        rw [hePrev, colSweepPivot_of_pos a b c hm_pos]
    have heVal :
        (if k.1 + 1 = nk then 0 else -c k / piv) =
          if m + 1 = nk then 0 else colSweepE a b c k := by
      change (if m + 1 = nk then 0 else -c k / piv) = _
      split_ifs with hlast
      · rfl
      · rw [hpiv, colSweepE_def]
    have hp1Val :
        (if k.1 = 0 then dPrime k / piv else (dPrime k - a k * st'.psi1Prev) / piv) =
          colPsi1 a b c dPrime k := by
      by_cases hm0 : m = 0
      · have hk0 : k.1 = 0 := hm0
        simp only [hk0, ↓reduceIte]
        rw [hpiv, colSweepPivot_of_val_eq_zero a b c hk0, colPsi1_of_val_eq_zero a b c dPrime hk0]
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hprev := (ihPrev hm_pos).2.1
        simp only [k, hm0, ↓reduceIte]
        rw [hpiv, hprev, colPsi1_of_pos a b c dPrime (k := k) hm_pos]
    have hp2Val :
        (if k.1 = 0 then (-g * (dt / dh)) / piv
         else (-g * (dt / dh) - a k * st'.psi2Prev) / piv) =
          colPsi2 g dt dh a b c k := by
      by_cases hm0 : m = 0
      · have hk0 : k.1 = 0 := hm0
        simp only [hk0, ↓reduceIte]
        rw [hpiv, colSweepPivot_of_val_eq_zero a b c hk0,
          colPsi2_of_val_eq_zero g dt dh a b c hk0]
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hprev := (ihPrev hm_pos).2.2
        simp only [k, hm0, ↓reduceIte]
        rw [hpiv, hprev, colPsi2_of_pos g dt dh a b c (k := k) hm_pos]
    have hstepVal := colForwardLayerStep_val (-g * (dt / dh)) a b c dPrime k st'
    dsimp only at hstepVal
    rw [hstepVal, heVal, hp1Val, hp2Val]
    refine ⟨fun i hi ↦ ?_, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
    by_cases him : i = m
    · have heq : (⟨i, hi.trans_le hm⟩ : Fin nk) = k := Fin.ext him
      dsimp only
      rw [heq, Function.update_self, Function.update_self, Function.update_self]
      subst him
      exact ⟨rfl, rfl, rfl⟩
    · have hi_lt : i < m := by omega
      have hne : (⟨i, hi.trans_le hm⟩ : Fin nk) ≠ k := fun h ↦ him (congrArg Fin.val h)
      simp only [Function.update_of_ne hne]
      exact ihArr i hi_lt

private lemma colForwardLoop_ops {nk : ℕ} (barotropicRhs : ℝ)
    (a b c dPrime : Fin nk → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ nk) (st : ColForwardState nk),
      (colForwardLoop barotropicRhs a b c dPrime m hm st).ops =
        if m = 0 then 0 else if m = nk then 10 * m - 8 else 10 * m - 6
  | 0, _, _ => rfl
  | m + 1, hm, st => by
    simp only [colForwardLoop, Bind.bind, Counted.bind_ops]
    rw [colForwardLoop_ops barotropicRhs a b c dPrime m (Nat.le_of_succ_le hm) st,
      colForwardLayerStep_ops]
    rcases m with _ | m
    · by_cases h1 : 1 = nk
      · subst h1; simp
      · simp [h1]
    · have hne : m + 1 ≠ nk := by omega
      by_cases h2 : m + 2 = nk
      · subst h2; simp; omega
      · simp [hne, h2]; omega

/-- Functional equivalence of `colForwardSweepIter`: `psi1` and `psi2` match `colPsi1` and
`colPsi2` everywhere, and `e k` matches `colSweepE a b c k` on all interior layers `k.1 + 1 < nk`
(and everywhere when `c` vanishes at the bottom layer). -/
theorem colForwardSweepIter_val_eq {nk : ℕ} (g dt dh : ℝ) (a b c dPrime : Fin nk → ℝ) :
    let out := (colForwardSweepIter g dt dh a b c dPrime).val
    (∀ k : Fin nk, out.e k = if k.1 + 1 = nk then 0 else colSweepE a b c k) ∧
      out.psi1 = colPsi1 a b c dPrime ∧
      out.psi2 = colPsi2 g dt dh a b c := by
  by_cases hnk : nk = 0
  · subst hnk
    refine ⟨fun k ↦ Fin.elim0 k, funext fun k ↦ Fin.elim0 k, funext fun k ↦ Fin.elim0 k⟩
  · simp only [colForwardSweepIter, hnk, ↓reduceIte, Pure.pure, Bind.bind, Counted.bind_val,
      Counted.pure_val, cDiv_val, cMul_val, cNeg_val]
    have hbar : -(g * (dt / dh)) = -g * (dt / dh) := by ring
    rw [hbar]
    have hinv := (colForwardLoop_inv g dt dh a b c dPrime nk le_rfl
      { ePrev := 0, psi1Prev := 0, psi2Prev := 0,
        res := { e := fun _ ↦ 0, psi1 := fun _ ↦ 0, psi2 := fun _ ↦ 0 } }).1
    refine ⟨fun k ↦ (hinv k.1 k.2).1, funext fun k ↦ (hinv k.1 k.2).2.1,
      funext fun k ↦ (hinv k.1 k.2).2.2⟩

/-- When `c` vanishes at the bottom layer (in particular for `colSuperDiag`),
`out.e = colSweepE a b c` across every layer `k : Fin nk`. -/
theorem colForwardSweepIter_e_eq_of_c_last {nk : ℕ} (g dt dh : ℝ)
    {a b c dPrime : Fin nk → ℝ} (hcLast : ∀ k : Fin nk, k.1 + 1 = nk → c k = 0) :
    (colForwardSweepIter g dt dh a b c dPrime).val.e = colSweepE a b c := by
  ext k
  rw [(colForwardSweepIter_val_eq g dt dh a b c dPrime).1 k]
  split_ifs with hlast
  · exact (colSweepE_eq_zero_of_c_eq_zero a b c (hcLast k hlast)).symm
  · rfl

/-- Exact arithmetic operation count of `colForwardSweepIter`: `0` when `nk = 0`, and
`10 * nk - 5` for every `1 ≤ nk`. -/
theorem colForwardSweepIter_ops_eq {nk : ℕ} (g dt dh : ℝ) (a b c dPrime : Fin nk → ℝ) :
    (colForwardSweepIter g dt dh a b c dPrime).ops =
      if nk = 0 then 0 else 10 * nk - 5 := by
  by_cases hnk : nk = 0
  · subst hnk; simp [colForwardSweepIter, Pure.pure]
  · simp only [colForwardSweepIter, hnk, ↓reduceIte, Pure.pure, Bind.bind, Counted.bind_ops,
      Counted.pure_ops, cDiv_ops, cMul_ops, cNeg_ops, colForwardLoop_ops]
    omega

/-- Stage-2 operation count is bounded above by `nk * (colLayerSweepEOps + colLayerPsiOps)`. -/
theorem colForwardSweepIter_ops_le {nk : ℕ} (g dt dh : ℝ) (a b c dPrime : Fin nk → ℝ) :
    (colForwardSweepIter g dt dh a b c dPrime).ops ≤
      nk * (colLayerSweepEOps + colLayerPsiOps) := by
  have hE : colLayerSweepEOps = 4 := rfl
  have hP : colLayerPsiOps = 6 := rfl
  rw [colForwardSweepIter_ops_eq, hE, hP]
  split_ifs <;> omega

end ForwardSweepStage

/-! ### 4. Stage 3: Single-Pass Backward Sweep -/

section BackwardSweepStage

/-- Arrays `(omega1, omega2)` produced by the single-pass backward sweep. -/
structure ColBackwardResult (nk : ℕ) where
  /-- Explicit-part backward-sweep velocity coefficients `Ω_k^{(1)}`. -/
  omega1 : Fin nk → ℝ
  /-- Barotropic-sensitivity backward-sweep coefficients `Ω_k^{(2)}`. -/
  omega2 : Fin nk → ℝ

private structure ColBackwardState (nk : ℕ) where
  omega1Next : ℝ
  omega2Next : ℝ
  res : ColBackwardResult nk

private noncomputable def colBackwardLayerStep {nk : ℕ} (e psi1 psi2 : Fin nk → ℝ)
    (k : Fin nk) (st : ColBackwardState nk) : Counted (ColBackwardState nk) := do
  let o1 ←
    if k.1 + 1 = nk then pure (psi1 k)
    else do
      let term ← cMul (e k) st.omega1Next
      cAdd (psi1 k) term
  let o2 ←
    if k.1 + 1 = nk then pure (psi2 k)
    else do
      let term ← cMul (e k) st.omega2Next
      cAdd (psi2 k) term
  pure
    { omega1Next := o1
      omega2Next := o2
      res :=
        { omega1 := Function.update st.res.omega1 k o1
          omega2 := Function.update st.res.omega2 k o2 } }

private lemma colBackwardLayerStep_ops {nk : ℕ} (e psi1 psi2 : Fin nk → ℝ)
    (k : Fin nk) (st : ColBackwardState nk) :
    (colBackwardLayerStep e psi1 psi2 k st).ops =
      if k.1 + 1 = nk then 0 else 4 := by
  simp only [colBackwardLayerStep, Pure.pure, Bind.bind, Counted.pure, Counted.bind, cMul, cAdd]
  split_ifs <;> rfl

private lemma colBackwardLayerStep_val {nk : ℕ} (e psi1 psi2 : Fin nk → ℝ)
    (k : Fin nk) (st : ColBackwardState nk) :
    let o1 := if k.1 + 1 = nk then psi1 k else psi1 k + e k * st.omega1Next
    let o2 := if k.1 + 1 = nk then psi2 k else psi2 k + e k * st.omega2Next
    (colBackwardLayerStep e psi1 psi2 k st).val =
      { omega1Next := o1
        omega2Next := o2
        res :=
          { omega1 := Function.update st.res.omega1 k o1
            omega2 := Function.update st.res.omega2 k o2 } } := by
  simp only [colBackwardLayerStep, Pure.pure, Bind.bind, Counted.pure, Counted.bind, cMul, cAdd]
  split_ifs <;> rfl

private noncomputable def colBackwardLoop {nk : ℕ} (e psi1 psi2 : Fin nk → ℝ) :
    ∀ rem : ℕ, rem ≤ nk → ColBackwardState nk → Counted (ColBackwardState nk)
  | 0, _, st => pure st
  | m + 1, hm, st => do
    let st' ← colBackwardLayerStep e psi1 psi2 ⟨m, hm⟩ st
    colBackwardLoop e psi1 psi2 m (Nat.le_of_succ_le hm) st'

/-- Single-pass instrumented iterative backward sweep computing `(omega1, omega2)` from layer
`nk - 1` down to `0` using only O(1) state registers `(omega1Next, omega2Next)` per layer. -/
noncomputable def colBackwardSweepIter {nk : ℕ} (e psi1 psi2 : Fin nk → ℝ) :
    Counted (ColBackwardResult nk) := do
  let init : ColBackwardState nk :=
    { omega1Next := 0, omega2Next := 0, res := { omega1 := fun _ ↦ 0, omega2 := fun _ ↦ 0 } }
  let finSt ← colBackwardLoop e psi1 psi2 nk le_rfl init
  pure finSt.res

private lemma colBackwardLoop_inv {nk : ℕ} (e psi1 psi2 : Fin nk → ℝ) :
    ∀ (rem : ℕ) (hrem : rem ≤ nk) (st : ColBackwardState nk),
      (∀ (i : ℕ), rem ≤ i → ∀ (hi2 : i < nk),
        st.res.omega1 ⟨i, hi2⟩ = colBackSweep e psi1 ⟨i, hi2⟩ ∧
        st.res.omega2 ⟨i, hi2⟩ = colBackSweep e psi2 ⟨i, hi2⟩) →
      (∀ (hlt : rem < nk),
        st.omega1Next = colBackSweep e psi1 ⟨rem, hlt⟩ ∧
        st.omega2Next = colBackSweep e psi2 ⟨rem, hlt⟩) →
      let out := (colBackwardLoop e psi1 psi2 rem hrem st).val
      ∀ k : Fin nk,
        out.res.omega1 k = colBackSweep e psi1 k ∧
        out.res.omega2 k = colBackSweep e psi2 k
  | 0, _, _, hArr, _, k => hArr k.1 (Nat.zero_le _) k.2
  | m + 1, hm, st, hArr, hNext, k => by
    simp only [colBackwardLoop, Bind.bind, Counted.bind_val]
    let km : Fin nk := ⟨m, hm⟩
    have ho1 :
        (if km.1 + 1 = nk then psi1 km else psi1 km + e km * st.omega1Next) =
          colBackSweep e psi1 km := by
      change (if m + 1 = nk then psi1 km else psi1 km + e km * st.omega1Next) = _
      by_cases hlast : m + 1 = nk
      · simp only [hlast, ↓reduceIte]
        exact (colBackSweep_of_last e psi1 hlast).symm
      · have hlt : m + 1 < nk := Nat.lt_of_le_of_ne hm hlast
        simp only [hlast, ↓reduceIte]
        rw [(hNext hlt).1, colBackSweep_of_lt e psi1 (k := km) hlt]
    have ho2 :
        (if km.1 + 1 = nk then psi2 km else psi2 km + e km * st.omega2Next) =
          colBackSweep e psi2 km := by
      change (if m + 1 = nk then psi2 km else psi2 km + e km * st.omega2Next) = _
      by_cases hlast : m + 1 = nk
      · simp only [hlast, ↓reduceIte]
        exact (colBackSweep_of_last e psi2 hlast).symm
      · have hlt : m + 1 < nk := Nat.lt_of_le_of_ne hm hlast
        simp only [hlast, ↓reduceIte]
        rw [(hNext hlt).2, colBackSweep_of_lt e psi2 (k := km) hlt]
    have hstepVal := colBackwardLayerStep_val e psi1 psi2 km st
    dsimp only at hstepVal
    rw [hstepVal, ho1, ho2]
    refine colBackwardLoop_inv e psi1 psi2 m (Nat.le_of_succ_le hm) _ ?_ ?_ k
    · intro i hi1 hi2
      by_cases him : i = m
      · have heq : (⟨i, hi2⟩ : Fin nk) = km := Fin.ext him
        dsimp only
        rw [heq, Function.update_self, Function.update_self]
        exact ⟨rfl, rfl⟩
      · have hi_ge : m + 1 ≤ i := by omega
        have hne : (⟨i, hi2⟩ : Fin nk) ≠ km := fun h ↦ him (congrArg Fin.val h)
        simp only [Function.update_of_ne hne]
        exact hArr i hi_ge hi2
    · intro _; exact ⟨rfl, rfl⟩

private lemma colBackwardLoop_ops {nk : ℕ} (e psi1 psi2 : Fin nk → ℝ) :
    ∀ (rem : ℕ) (hrem : rem ≤ nk) (st : ColBackwardState nk),
      (colBackwardLoop e psi1 psi2 rem hrem st).ops =
        if rem = nk then 4 * (nk - 1) else 4 * rem
  | 0, _, _ => by
    by_cases h : (0 : ℕ) = nk
    · simp [colBackwardLoop, Pure.pure, ← h]
    · simp [colBackwardLoop, Pure.pure, h]
  | m + 1, hm, st => by
    simp only [colBackwardLoop, Bind.bind, Counted.bind_ops]
    rw [colBackwardLayerStep_ops, colBackwardLoop_ops e psi1 psi2 m (Nat.le_of_succ_le hm) _]
    have hne : m ≠ nk := Nat.ne_of_lt hm
    simp only [hne, ↓reduceIte]
    split_ifs <;> omega

/-- Functional equivalence of `colBackwardSweepIter` with `colBackSweep`. -/
theorem colBackwardSweepIter_val_eq {nk : ℕ} (e psi1 psi2 : Fin nk → ℝ) :
    (colBackwardSweepIter e psi1 psi2).val.omega1 = colBackSweep e psi1 ∧
      (colBackwardSweepIter e psi1 psi2).val.omega2 = colBackSweep e psi2 := by
  simp only [colBackwardSweepIter, Pure.pure, Bind.bind, Counted.bind_val, Counted.pure_val]
  have hinv := colBackwardLoop_inv e psi1 psi2 nk le_rfl
    { omega1Next := 0, omega2Next := 0, res := { omega1 := fun _ ↦ 0, omega2 := fun _ ↦ 0 } }
    (fun _ hi1 hi2 ↦ absurd (hi1.trans_lt hi2) (Nat.lt_irrefl _))
    (fun hlt ↦ absurd hlt (Nat.lt_irrefl _))
  exact ⟨funext fun k ↦ (hinv k).1, funext fun k ↦ (hinv k).2⟩

/-- When `e'` agrees with `colSweepE a b c` on all interior layers `k.1 + 1 < nk`,
`colBackwardSweepIter e' (colPsi1 a b c dPrime) (colPsi2 g dt dh a b c)` produces `colOmega1` and
`colOmega2`. -/
theorem colBackwardSweepIter_val_eq_omega {nk : ℕ} (g dt dh : ℝ)
    (a b c dPrime e' : Fin nk → ℝ)
    (he : ∀ k : Fin nk, k.1 + 1 < nk → e' k = colSweepE a b c k) :
    (colBackwardSweepIter e' (colPsi1 a b c dPrime) (colPsi2 g dt dh a b c)).val.omega1 =
        colOmega1 a b c dPrime ∧
      (colBackwardSweepIter e' (colPsi1 a b c dPrime) (colPsi2 g dt dh a b c)).val.omega2 =
        colOmega2 g dt dh a b c := by
  obtain ⟨h1, h2⟩ := colBackwardSweepIter_val_eq e' (colPsi1 a b c dPrime) (colPsi2 g dt dh a b c)
  have hback1 : ∀ k : Fin nk,
      colBackSweep e' (colPsi1 a b c dPrime) k = colOmega1 a b c dPrime k := by
    intro k
    obtain ⟨m, hm⟩ : ∃ m : ℕ, nk - k.1 = m := ⟨_, rfl⟩
    induction m using Nat.strong_induction_on generalizing k with
    | _ m ih =>
      rw [colBackSweep_def, colOmega1_def]
      congr 1
      split_ifs with hlt
      · have hsub : nk - (k.1 + 1) < m := by omega
        rw [he k hlt, ih _ hsub ⟨k.1 + 1, hlt⟩ rfl]
      · rfl
  have hback2 : ∀ k : Fin nk,
      colBackSweep e' (colPsi2 g dt dh a b c) k = colOmega2 g dt dh a b c k := by
    intro k
    obtain ⟨m, hm⟩ : ∃ m : ℕ, nk - k.1 = m := ⟨_, rfl⟩
    induction m using Nat.strong_induction_on generalizing k with
    | _ m ih =>
      rw [colBackSweep_def, colOmega2_def]
      congr 1
      split_ifs with hlt
      · have hsub : nk - (k.1 + 1) < m := by omega
        rw [he k hlt, ih _ hsub ⟨k.1 + 1, hlt⟩ rfl]
      · rfl
  refine ⟨?_, ?_⟩
  · ext k; exact (congrFun h1 k).trans (hback1 k)
  · ext k; exact (congrFun h2 k).trans (hback2 k)

/-- Exact arithmetic operation count of `colBackwardSweepIter`: `4 * (nk - 1)`. -/
theorem colBackwardSweepIter_ops_eq {nk : ℕ} (e psi1 psi2 : Fin nk → ℝ) :
    (colBackwardSweepIter e psi1 psi2).ops = 4 * (nk - 1) := by
  simp only [colBackwardSweepIter, Pure.pure, Bind.bind, Counted.bind_ops, Counted.pure_ops,
    add_zero, colBackwardLoop_ops, ↓reduceIte]

/-- Stage-3 operation count is bounded above by `nk * colLayerOmegaOps`. -/
theorem colBackwardSweepIter_ops_le {nk : ℕ} (e psi1 psi2 : Fin nk → ℝ) :
    (colBackwardSweepIter e psi1 psi2).ops ≤ nk * colLayerOmegaOps := by
  have hO : colLayerOmegaOps = 4 := rfl
  rw [colBackwardSweepIter_ops_eq, hO]
  omega

end BackwardSweepStage

/-! ### 5. Stage 4: Iterative Depth-Integrated Flux Dot Products -/

section DepthDotStage

private noncomputable def colDepthDotLoop {nk : ℕ} (dz omega1 omega2 : Fin nk → ℝ) :
    ∀ m : ℕ, m ≤ nk → ℝ × ℝ → Counted (ℝ × ℝ)
  | 0, _, acc => pure acc
  | m + 1, hm, acc => do
    let acc' ← colDepthDotLoop dz omega1 omega2 m (Nat.le_of_succ_le hm) acc
    let k : Fin nk := ⟨m, hm⟩
    let t1 ← cMul (dz k) (omega1 k)
    let s1 ← cAdd acc'.1 t1
    let t2 ← cMul (dz k) (omega2 k)
    let s2 ← cAdd acc'.2 t2
    pure (s1, s2)

/-- Iterative Stage 4 loop accumulating `(dz ⬝ᵥ omega1, dz ⬝ᵥ omega2)` across layers
`0, ..., nk - 1`. -/
noncomputable def colDepthDotIter {nk : ℕ} (dz omega1 omega2 : Fin nk → ℝ) :
    Counted (ℝ × ℝ) :=
  colDepthDotLoop dz omega1 omega2 nk le_rfl (0, 0)

private lemma colDepthDotLoop_val {nk : ℕ} (dz omega1 omega2 : Fin nk → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ nk),
      (colDepthDotLoop dz omega1 omega2 m hm (0, 0)).val =
        (∑ i : Fin nk, (if i.1 < m then dz i * omega1 i else 0),
         ∑ i : Fin nk, (if i.1 < m then dz i * omega2 i else 0))
  | 0, _ => by simp [colDepthDotLoop, Pure.pure]
  | m + 1, hm => by
    simp only [colDepthDotLoop, Pure.pure, Bind.bind, Counted.bind_val, Counted.pure_val,
      cMul_val, cAdd_val]
    rw [colDepthDotLoop_val dz omega1 omega2 m (Nat.le_of_succ_le hm)]
    let km : Fin nk := ⟨m, hm⟩
    have hsplit : ∀ (f : Fin nk → ℝ),
        (∑ i : Fin nk, if i.1 < m + 1 then f i else 0) =
          (∑ i : Fin nk, if i.1 < m then f i else 0) + f km := by
      intro f
      have h1 : (fun i : Fin nk ↦ if i.1 < m + 1 then f i else 0) =
          fun i : Fin nk ↦
            (if i.1 < m then f i else 0) + (if i = km then f i else 0) := by
        ext i
        by_cases hik : i = km
        · subst hik; simp [km]
        · have hne : i.1 ≠ m := fun h ↦ hik (Fin.ext h)
          have hlt : i.1 < m + 1 ↔ i.1 < m := by omega
          simp [hik, hlt]
      rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    exact Prod.ext (hsplit (fun i ↦ dz i * omega1 i)).symm
      (hsplit (fun i ↦ dz i * omega2 i)).symm

private lemma colDepthDotLoop_ops {nk : ℕ} (dz omega1 omega2 : Fin nk → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ nk) (acc : ℝ × ℝ),
      (colDepthDotLoop dz omega1 omega2 m hm acc).ops = 4 * m
  | 0, _, _ => rfl
  | m + 1, hm, acc => by
    simp only [colDepthDotLoop, Pure.pure, Bind.bind, Counted.bind_ops, Counted.pure_ops,
      cMul_ops, cAdd_ops]
    rw [colDepthDotLoop_ops dz omega1 omega2 m (Nat.le_of_succ_le hm) acc]
    omega

/-- Functional equivalence of `colDepthDotIter` with `(dz ⬝ᵥ omega1, dz ⬝ᵥ omega2)`. -/
theorem colDepthDotIter_val_eq {nk : ℕ} (dz omega1 omega2 : Fin nk → ℝ) :
    (colDepthDotIter dz omega1 omega2).val = (dz ⬝ᵥ omega1, dz ⬝ᵥ omega2) := by
  unfold colDepthDotIter
  rw [colDepthDotLoop_val]
  ext <;> simp [dotProduct]

/-- Exact arithmetic operation count of `colDepthDotIter`: `4 * nk`. -/
theorem colDepthDotIter_ops_eq {nk : ℕ} (dz omega1 omega2 : Fin nk → ℝ) :
    (colDepthDotIter dz omega1 omega2).ops = nk * colLayerDepthDotOps := by
  unfold colDepthDotIter
  have hD : colLayerDepthDotOps = 4 := rfl
  rw [colDepthDotLoop_ops, hD]
  ring

end DepthDotStage

/-! ### 6. End-to-End Instrumented Double-Sweep Coupling and $O(n_k)$ Complexity -/

section EndToEndCoupling

/-- Complete output bundle produced by the instrumented iterative double-sweep column solver. -/
structure ColCouplingResult (nk : ℕ) where
  /-- Lower-diagonal coefficients `a_k`. -/
  a : Fin nk → ℝ
  /-- Main-diagonal coefficients `b_k`. -/
  b : Fin nk → ℝ
  /-- Upper-diagonal coefficients `c_k`. -/
  c : Fin nk → ℝ
  /-- Explicit column right-hand side `d'_k`. -/
  dPrime : Fin nk → ℝ
  /-- Forward-sweep elimination multipliers `e_k`. -/
  e : Fin nk → ℝ
  /-- Explicit-part forward-sweep coefficients `ψ_k^{(1)}`. -/
  psi1 : Fin nk → ℝ
  /-- Barotropic-gradient forward-sweep coefficients `ψ_k^{(2)}`. -/
  psi2 : Fin nk → ℝ
  /-- Explicit-part backward-sweep velocity coefficients `Ω_k^{(1)}`. -/
  omega1 : Fin nk → ℝ
  /-- Barotropic-sensitivity backward-sweep coefficients `Ω_k^{(2)}`. -/
  omega2 : Fin nk → ℝ
  /-- Depth-integrated explicit-part flux `dz ⬝ᵥ Ω^{(1)}`. -/
  dotOmega1 : ℝ
  /-- Depth-integrated barotropic sensitivity `dz ⬝ᵥ Ω^{(2)}`. -/
  dotOmega2 : ℝ

/-- End-to-end operation-instrumented iterative implementation of the vertical double-sweep
column coupling algorithm (Steps 1–4 of Section 3 plus the depth-integrated flux dot products for
Eq. (33) in `arXiv:2408.00990v1`). -/
noncomputable def colCouplingIter {nk : ℕ} (g dt dh : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) : Counted (ColCouplingResult nk) := do
  let coeffs ← colCoeffsIter dt dz dzFace nuFace uCurr explicitTerm tauW tauB
  let fwd ← colForwardSweepIter g dt dh coeffs.a coeffs.b coeffs.c coeffs.dPrime
  let bwd ← colBackwardSweepIter fwd.e fwd.psi1 fwd.psi2
  let dots ← colDepthDotIter dz bwd.omega1 bwd.omega2
  pure
    { a := coeffs.a
      b := coeffs.b
      c := coeffs.c
      dPrime := coeffs.dPrime
      e := fwd.e
      psi1 := fwd.psi1
      psi2 := fwd.psi2
      omega1 := bwd.omega1
      omega2 := bwd.omega2
      dotOmega1 := dots.1
      dotOmega2 := dots.2 }

/-- **End-to-End Functional Correctness**: every field of `(colCouplingIter ...).val` equals the
corresponding mathematical definition in `Papers.arxiv_2408_00990.VerticalSweep`. -/
theorem colCouplingIter_val_eq {nk : ℕ} (g dt dh : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) :
    let res := (colCouplingIter g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB).val
    let a := colSubDiag dt dz dzFace nuFace
    let c := colSuperDiag dt dz dzFace nuFace
    let b := colDiag a c
    let dPrime := colExplicitRhs dt dz uCurr explicitTerm tauW tauB
    res.a = a ∧ res.c = c ∧ res.b = b ∧ res.dPrime = dPrime ∧
      res.e = colSweepE a b c ∧
      res.psi1 = colPsi1 a b c dPrime ∧
      res.psi2 = colPsi2 g dt dh a b c ∧
      res.omega1 = colOmega1 a b c dPrime ∧
      res.omega2 = colOmega2 g dt dh a b c ∧
      res.dotOmega1 = dz ⬝ᵥ colOmega1 a b c dPrime ∧
      res.dotOmega2 = dz ⬝ᵥ colOmega2 g dt dh a b c := by
  simp only [colCouplingIter, Pure.pure, Bind.bind, Counted.bind_val, Counted.pure_val]
  obtain ⟨ha, hc, hb, hd⟩ := colCoeffsIter_val_eq dt dz dzFace nuFace uCurr explicitTerm tauW tauB
  rw [ha, hc, hb, hd]
  have he : (colForwardSweepIter g dt dh (colSubDiag dt dz dzFace nuFace)
      (colDiag (colSubDiag dt dz dzFace nuFace) (colSuperDiag dt dz dzFace nuFace))
      (colSuperDiag dt dz dzFace nuFace)
      (colExplicitRhs dt dz uCurr explicitTerm tauW tauB)).val.e =
      colSweepE (colSubDiag dt dz dzFace nuFace)
        (colDiag (colSubDiag dt dz dzFace nuFace) (colSuperDiag dt dz dzFace nuFace))
        (colSuperDiag dt dz dzFace nuFace) :=
    colForwardSweepIter_e_eq_of_c_last g dt dh
      (fun _ hk ↦ colSuperDiag_of_last dt dz dzFace nuFace hk)
  obtain ⟨_, hp1, hp2⟩ := colForwardSweepIter_val_eq g dt dh (colSubDiag dt dz dzFace nuFace)
    (colDiag (colSubDiag dt dz dzFace nuFace) (colSuperDiag dt dz dzFace nuFace))
    (colSuperDiag dt dz dzFace nuFace) (colExplicitRhs dt dz uCurr explicitTerm tauW tauB)
  rw [hp1, hp2, he]
  obtain ⟨ho1, ho2⟩ := colBackwardSweepIter_val_eq_omega g dt dh (colSubDiag dt dz dzFace nuFace)
    (colDiag (colSubDiag dt dz dzFace nuFace) (colSuperDiag dt dz dzFace nuFace))
    (colSuperDiag dt dz dzFace nuFace) (colExplicitRhs dt dz uCurr explicitTerm tauW tauB)
    (colSweepE (colSubDiag dt dz dzFace nuFace)
      (colDiag (colSubDiag dt dz dzFace nuFace) (colSuperDiag dt dz dzFace nuFace))
      (colSuperDiag dt dz dzFace nuFace))
    (fun _ _ ↦ rfl)
  rw [ho1, ho2]
  have hdots := colDepthDotIter_val_eq dz
    (colOmega1 (colSubDiag dt dz dzFace nuFace)
      (colDiag (colSubDiag dt dz dzFace nuFace) (colSuperDiag dt dz dzFace nuFace))
      (colSuperDiag dt dz dzFace nuFace) (colExplicitRhs dt dz uCurr explicitTerm tauW tauB))
    (colOmega2 g dt dh (colSubDiag dt dz dzFace nuFace)
      (colDiag (colSubDiag dt dz dzFace nuFace) (colSuperDiag dt dz dzFace nuFace))
      (colSuperDiag dt dz dzFace nuFace))
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    congrArg Prod.fst hdots, congrArg Prod.snd hdots⟩

/-- **Solver Correctness**: under physical positivity hypotheses, the velocity profile
`res.omega1 + deltaEta • res.omega2` produced by `colCouplingIter` solves the discretized column
momentum equations `colMomentumDiscretization`, and `res.dotOmega1 + res.dotOmega2 * deltaEta`
equals its depth-integrated horizontal flux. -/
theorem colCouplingIter_solves_colMomentumDiscretization {nk : ℕ} {g dt dh : ℝ}
    {dz : Fin nk → ℝ} {dzFace nuFace : Fin (nk + 1) → ℝ}
    (hdt : 0 < dt) (hdz : ∀ k, 0 < dz k) (hdzF : ∀ f, 0 < dzFace f) (hnu : ∀ f, 0 ≤ nuFace f)
    (uCurr explicitTerm : Fin nk → ℝ) (tauW tauB deltaEta : ℝ) :
    let res := (colCouplingIter g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB).val
    let uNext := res.omega1 + deltaEta • res.omega2
    colMomentumDiscretization g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB deltaEta
        uNext ∧
      dz ⬝ᵥ uNext = res.dotOmega1 + res.dotOmega2 * deltaEta := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, ho1, ho2, hd1, hd2⟩ :=
    colCouplingIter_val_eq g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB
  rw [ho1, ho2, hd1, hd2]
  exact ⟨(colMomentumDiscretization_iff_omega hdt hdz hdzF hnu uCurr explicitTerm tauW tauB
    deltaEta _).mpr rfl, dotProduct_colOmega_profile g dt dh dz _ _ _ _ deltaEta⟩

/-- **Exact Operation Count of the Instrumented Iterative Implementation**:
`(colCouplingIter ...).ops = if nk = 0 then 0 else 30 * nk - 11` for every layer count `nk`. -/
theorem colCouplingIter_ops_eq {nk : ℕ} (g dt dh : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) :
    (colCouplingIter g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB).ops =
      if nk = 0 then 0 else 30 * nk - 11 := by
  simp only [colCouplingIter, Pure.pure, Bind.bind, Counted.bind_ops, Counted.pure_ops, add_zero]
  have hD : colLayerDepthDotOps = 4 := rfl
  rw [colCoeffsIter_ops_eq, colForwardSweepIter_ops_eq, colBackwardSweepIter_ops_eq,
    colDepthDotIter_ops_eq, hD]
  rcases nk with _ | _ | n
  · simp
  · simp
  · simp; omega

/-- **Formal Connection to `colCouplingOpCount`**: the exact operation count of the instrumented
iterative solver `colCouplingIter` is bounded above by `colCouplingOpCount nk = 30 * nk`. -/
theorem colCouplingIter_ops_le_colCouplingOpCount {nk : ℕ} (g dt dh : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) :
    (colCouplingIter g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB).ops ≤
      colCouplingOpCount nk := by
  rw [colCouplingIter_ops_eq, colCouplingOpCount_eq]
  split_ifs <;> omega

/-- Exact tightness gap (`11` boundary-layer arithmetic savings) between the worst-case bound
`colCouplingOpCount nk` and the instrumented iterative solver `colCouplingIter` for `0 < nk`. -/
theorem colCouplingOpCount_eq_colCouplingIter_ops_add {nk : ℕ} (hnk : 0 < nk) (g dt dh : ℝ)
    (dz : Fin nk → ℝ) (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) :
    colCouplingOpCount nk =
      (colCouplingIter g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB).ops + 11 := by
  rw [colCouplingOpCount_eq, colCouplingIter_ops_eq]
  have hne : nk ≠ 0 := hnk.ne'
  simp only [hne, ↓reduceIte]
  omega

/-- Linear `19 * nk` lower bound and `30 * nk` upper bound on `(colCouplingIter ...).ops`. -/
theorem colCouplingIter_ops_bounds {nk : ℕ} (g dt dh : ℝ) (dz : Fin nk → ℝ)
    (dzFace nuFace : Fin (nk + 1) → ℝ) (uCurr explicitTerm : Fin nk → ℝ)
    (tauW tauB : ℝ) :
    19 * nk ≤ (colCouplingIter g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB).ops ∧
      (colCouplingIter g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB).ops ≤ 30 * nk := by
  rw [colCouplingIter_ops_eq]
  split_ifs <;> omega

/-- **Linear $O(n_k)$ Complexity of the Instrumented Iterative Solver**:
`((colCouplingIter ...).ops : ℝ) =O[Filter.atTop] nk`. -/
theorem colCouplingIter_ops_isBigO (g dt dh : ℝ)
    (dz : ∀ nk : ℕ, Fin nk → ℝ) (dzFace nuFace : ∀ nk : ℕ, Fin (nk + 1) → ℝ)
    (uCurr explicitTerm : ∀ nk : ℕ, Fin nk → ℝ) (tauW tauB : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun nk : ℕ ↦ ((colCouplingIter g dt dh (dz nk) (dzFace nk) (nuFace nk)
        (uCurr nk) (explicitTerm nk) tauW tauB).ops : ℝ))
      (fun nk : ℕ ↦ (nk : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 30 (Filter.Eventually.of_forall fun nk ↦ ?_)
  have hle : ((colCouplingIter g dt dh (dz nk) (dzFace nk) (nuFace nk)
      (uCurr nk) (explicitTerm nk) tauW tauB).ops : ℝ) ≤ 30 * (nk : ℝ) := by
    exact_mod_cast (colCouplingIter_ops_bounds g dt dh (dz nk) (dzFace nk) (nuFace nk)
      (uCurr nk) (explicitTerm nk) tauW tauB).2
  simpa [Real.norm_natCast] using hle

/-- **Sharp $\Theta(n_k)$ Linear Complexity of the Instrumented Iterative Solver** along
`Filter.atTop`. -/
theorem colCouplingIter_ops_isTheta (g dt dh : ℝ)
    (dz : ∀ nk : ℕ, Fin nk → ℝ) (dzFace nuFace : ∀ nk : ℕ, Fin (nk + 1) → ℝ)
    (uCurr explicitTerm : ∀ nk : ℕ, Fin nk → ℝ) (tauW tauB : ℝ) :
    Asymptotics.IsTheta Filter.atTop
      (fun nk : ℕ ↦ ((colCouplingIter g dt dh (dz nk) (dzFace nk) (nuFace nk)
        (uCurr nk) (explicitTerm nk) tauW tauB).ops : ℝ))
      (fun nk : ℕ ↦ (nk : ℝ)) := by
  refine ⟨colCouplingIter_ops_isBigO g dt dh dz dzFace nuFace uCurr explicitTerm tauW tauB,
    Asymptotics.IsBigO.of_bound (1 / 19 : ℝ) (Filter.Eventually.of_forall fun nk ↦ ?_)⟩
  have hge : (19 : ℝ) * (nk : ℝ) ≤ ((colCouplingIter g dt dh (dz nk) (dzFace nk) (nuFace nk)
      (uCurr nk) (explicitTerm nk) tauW tauB).ops : ℝ) := by
    exact_mod_cast (colCouplingIter_ops_bounds g dt dh (dz nk) (dzFace nk) (nuFace nk)
      (uCurr nk) (explicitTerm nk) tauW tauB).1
  simp only [Real.norm_natCast]
  linarith

/-- Strict asymptotic dominance of the instrumented iterative solver over quadratic-or-higher
matrix-inversion coupling: `((colCouplingIter ...).ops : ℝ) =o[Filter.atTop] (nk : ℝ) ^ 2`. -/
theorem colCouplingIter_ops_isLittleO_sq (g dt dh : ℝ)
    (dz : ∀ nk : ℕ, Fin nk → ℝ) (dzFace nuFace : ∀ nk : ℕ, Fin (nk + 1) → ℝ)
    (uCurr explicitTerm : ∀ nk : ℕ, Fin nk → ℝ) (tauW tauB : ℝ) :
    Asymptotics.IsLittleO Filter.atTop
      (fun nk : ℕ ↦ ((colCouplingIter g dt dh (dz nk) (dzFace nk) (nuFace nk)
        (uCurr nk) (explicitTerm nk) tauW tauB).ops : ℝ))
      (fun nk : ℕ ↦ (nk : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (30 / c)
  refine Filter.eventually_atTop.mpr ⟨N, fun nk hnk ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (nk : ℝ) :=
    (div_pos (by norm_num : (0 : ℝ) < 30) hc).trans_le (hN.le.trans (Nat.cast_le.mpr hnk))
  have h30 : (30 : ℝ) ≤ c * (nk : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hc).mp (hN.le.trans (Nat.cast_le.mpr hnk))
  have hle : ((colCouplingIter g dt dh (dz nk) (dzFace nk) (nuFace nk)
      (uCurr nk) (explicitTerm nk) tauW tauB).ops : ℝ) ≤ 30 * (nk : ℝ) := by
    exact_mod_cast (colCouplingIter_ops_bounds g dt dh (dz nk) (dzFace nk) (nuFace nk)
      (uCurr nk) (explicitTerm nk) tauW tauB).2
  simp only [Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg (nk : ℝ))]
  calc
    ((colCouplingIter g dt dh (dz nk) (dzFace nk) (nuFace nk)
        (uCurr nk) (explicitTerm nk) tauW tauB).ops : ℝ)
      ≤ 30 * (nk : ℝ) := hle
    _ ≤ (c * (nk : ℝ)) * (nk : ℝ) := mul_le_mul_of_nonneg_right h30 hN_pos.le
    _ = c * (nk : ℝ) ^ 2 := by ring

end EndToEndCoupling

end Papers.arxiv_2408_00990
