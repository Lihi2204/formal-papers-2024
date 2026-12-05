module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Jourdan, Peter Macgregor, He Sun,
   "Polynomial-Time Algorithms for Weaver's Discrepancy Problem in a Dense Regime",
   arXiv:2402.08545, https://arxiv.org/abs/2402.08545. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Matrix Operations in `Cslib.Algorithms.Lean.TimeM` (`arXiv:2402.08545`)

This module implements deterministic algebraic matrix operations inside
`Cslib.Algorithms.Lean.TimeM` (counting elementary complex arithmetic operations and comparisons)
to formalize the $O(\mathrm{poly}(m, d))$ running-time guarantees of Algorithms 1 and 2 in
`arXiv:2402.08545`:

* `detGaussTimeM`: recursive Gaussian elimination computing `Matrix.det A` in at most `4 * d ^ 3`
  operations.
* `invGaussTimeM`: recursive block-Schur elimination computing `A⁻¹` for invertible `A` in at most
  `7 * d ^ 3` operations.
* `quadFormTimeM`: quadratic form evaluation `v^* M v` in `2 * d ^ 2 + 2 * d` operations.
* `outerProdTimeM`, `matAddTimeM`, `matSubTimeM`, `smulOneSubTimeM`: elementary $O(d^2)$ matrix
  operations.
* `argmaxListTimeM` and `argminListTimeM`: deterministic linear scans over finite candidate lists.
-/

public section

open Cslib.Algorithms.Lean
open scoped Matrix

namespace Papers.arxiv_2402_08545

/-! ### Helper Pivot Search -/

/-- Find the first index `i : Fin d` with `f i ≠ 0`, charging 1 comparison per index checked. -/
noncomputable def findNonzeroFinTimeM {d : ℕ} (f : Fin d → ℂ) : TimeM ℕ (Option (Fin d)) := by
  classical
  exact (List.finRange d).foldlM (fun acc i ↦
    match acc with
    | some p => pure (some p)
    | none => do
        TimeM.tick 1
        if f i ≠ 0 then pure (some i) else pure none) none

private theorem findNonzeroFinTimeM_aux_spec {d : ℕ} (f : Fin d → ℂ) (l : List (Fin d)) :
    ∀ acc : Option (Fin d),
      (∀ p, acc = some p → f p ≠ 0) →
      (let res := (l.foldlM (fun a i ↦
        match a with
        | some p => pure (some p)
        | none => do
            TimeM.tick 1
            if f i ≠ 0 then pure (some i) else pure none) acc : TimeM ℕ (Option (Fin d)))
      (∀ p, res.ret = some p → f p ≠ 0) ∧
      (res.ret = none → acc = none ∧ ∀ i ∈ l, f i = 0) ∧
      res.time ≤ l.length) := by
  induction l with
  | nil =>
      intro acc hacc
      refine ⟨hacc, fun h ↦ ⟨h, by simp⟩, by simp [TimeM.time_pure]⟩
  | cons a tl ih =>
      intro acc hacc
      cases acc with
      | some p =>
          have hstep : ((a :: tl).foldlM (fun a' i ↦
              match a' with
              | some q => pure (some q)
              | none => do
                  TimeM.tick 1
                  if f i ≠ 0 then pure (some i) else pure none) (some p) :
              TimeM ℕ (Option (Fin d))) =
            (pure (some p) >>= fun next ↦ tl.foldlM (fun a' i ↦
              match a' with
              | some q => pure (some q)
              | none => do
                  TimeM.tick 1
                  if f i ≠ 0 then pure (some i) else pure none) next) := rfl
          rw [hstep]
          have h1 := ih (some p) hacc
          refine ⟨?_, ?_, ?_⟩
          · simpa [TimeM.ret_bind, TimeM.ret_pure] using h1.1
          · intro hnone
            rw [TimeM.ret_bind, TimeM.ret_pure] at hnone
            exact absurd (h1.2.1 hnone).1 (by simp)
          · rw [TimeM.time_bind, TimeM.time_pure, TimeM.ret_pure, zero_add]
            exact h1.2.2.trans (Nat.le_succ _)
      | none =>
          have hstep : ((a :: tl).foldlM (fun a' i ↦
              match a' with
              | some q => pure (some q)
              | none => do
                  TimeM.tick 1
                  if f i ≠ 0 then pure (some i) else pure none) none :
              TimeM ℕ (Option (Fin d))) =
            ((do TimeM.tick 1; if f a ≠ 0 then pure (some a) else pure none) >>=
              fun next ↦ tl.foldlM (fun a' i ↦
                match a' with
                | some q => pure (some q)
                | none => do
                    TimeM.tick 1
                    if f i ≠ 0 then pure (some i) else pure none) next) := rfl
          rw [hstep]
          by_cases hfa : f a ≠ 0
          · have hhead_ret :
                ((do TimeM.tick 1; if f a ≠ 0 then pure (some a) else pure none) :
                  TimeM ℕ (Option (Fin d))).ret = some a := by
              simp [hfa]
            have hhead_time :
                ((do TimeM.tick 1; if f a ≠ 0 then pure (some a) else pure none) :
                  TimeM ℕ (Option (Fin d))).time = 1 := by
              simp [TimeM.time_tick, hfa]
            have h1 := ih (some a) (fun p hp ↦ by cases hp; exact hfa)
            refine ⟨?_, ?_, ?_⟩
            · rw [TimeM.ret_bind, hhead_ret]
              exact h1.1
            · intro hnone
              rw [TimeM.ret_bind, hhead_ret] at hnone
              exact absurd (h1.2.1 hnone).1 (by simp)
            · rw [TimeM.time_bind, hhead_ret, hhead_time]
              simp only [List.length_cons]
              omega
          · push Not at hfa
            have hhead_ret :
                ((do TimeM.tick 1; if f a ≠ 0 then pure (some a) else pure none) :
                  TimeM ℕ (Option (Fin d))).ret = none := by
              simp [hfa]
            have hhead_time :
                ((do TimeM.tick 1; if f a ≠ 0 then pure (some a) else pure none) :
                  TimeM ℕ (Option (Fin d))).time = 1 := by
              simp [TimeM.time_tick, hfa]
            have h1 := ih none (fun _ hp ↦ by cases hp)
            refine ⟨?_, ?_, ?_⟩
            · rw [TimeM.ret_bind, hhead_ret]
              exact h1.1
            · intro hnone
              rw [TimeM.ret_bind, hhead_ret] at hnone
              refine ⟨rfl, fun i hi ↦ ?_⟩
              rcases List.mem_cons.mp hi with rfl | htl
              · exact hfa
              · exact (h1.2.1 hnone).2 i htl
            · rw [TimeM.time_bind, hhead_ret, hhead_time]
              simp only [List.length_cons]
              omega

theorem findNonzeroFinTimeM_some {d : ℕ} (f : Fin d → ℂ) {p : Fin d}
    (hp : (findNonzeroFinTimeM f).ret = some p) : f p ≠ 0 := by
  classical
  exact (findNonzeroFinTimeM_aux_spec f (List.finRange d) none (fun _ h ↦ by cases h)).1 p hp

theorem findNonzeroFinTimeM_none {d : ℕ} (f : Fin d → ℂ)
    (h : (findNonzeroFinTimeM f).ret = none) (i : Fin d) : f i = 0 := by
  classical
  exact ((findNonzeroFinTimeM_aux_spec f (List.finRange d) none
    (fun _ h' ↦ by cases h')).2.1 h).2 i (List.mem_finRange i)

theorem findNonzeroFinTimeM_time_le {d : ℕ} (f : Fin d → ℂ) :
    (findNonzeroFinTimeM f).time ≤ d := by
  classical
  have h := (findNonzeroFinTimeM_aux_spec f (List.finRange d) none (fun _ h ↦ by cases h)).2.2
  simpa [findNonzeroFinTimeM, List.length_finRange] using h

/-! ### Gaussian Elimination Determinant (`O(d^3)`) -/

/-- Exact determinant computation via recursive Gaussian elimination with partial pivoting,
instrumented in `TimeM ℕ`. -/
noncomputable def detGaussTimeM : {d : ℕ} → Matrix (Fin d) (Fin d) ℂ → TimeM ℕ ℂ
  | 0, _ => pure 1
  | n + 1, A => do
      let pivOpt ← findNonzeroFinTimeM (fun i ↦ A i 0)
      match pivOpt with
      | none => pure 0
      | some p =>
          TimeM.tick (n + 1)
          let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := A.submatrix (Equiv.swap 0 p) id
          let piv : ℂ := A' 0 0
          let sgn : ℂ := if p = 0 then 1 else -1
          TimeM.tick (n + 2 * n * n)
          let S : Matrix (Fin n) (Fin n) ℂ :=
            Matrix.of fun i j ↦ A' i.succ j.succ - (A' i.succ 0 / piv) * A' 0 j.succ
          let dS ← detGaussTimeM S
          TimeM.tick 2
          pure (sgn * piv * dS)

/-- Row-elimination determinant identity for the Schur complement of a nonzero `(0, 0)` pivot. -/
private theorem det_eq_pivot_mul_schur {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hpiv : A 0 0 ≠ 0) :
    A.det = A 0 0 *
      (Matrix.of fun i j : Fin n ↦ A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ).det := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i j ↦
      if i = j then 1
      else if j = 0 then -(A i 0 / A 0 0)
      else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hj0 : j ≠ 0 := by
      intro h0
      subst h0
      exact Fin.not_lt_zero i hij
    simp [L, hne, hj0]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [L]
  have hLA_zero : ∀ i : Fin n, (L * A) i.succ 0 = 0 := by
    intro i
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hrest : ∑ x : Fin n, L i.succ x.succ * A x.succ 0 = A i.succ 0 := by
      rw [Finset.sum_eq_single i]
      · simp [L]
      · intro b _ hbi
        have hne : i.succ ≠ b.succ := fun h ↦ hbi (Fin.succ_inj.mp h).symm
        simp [L, hne]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hrest]
    have h0 : L i.succ 0 = -(A i.succ 0 / A 0 0) := by
      simp [L, Fin.succ_ne_zero]
    rw [h0]
    field_simp [hpiv]
    ring
  have hLA_top : (L * A) 0 0 = A 0 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hrest : ∑ x : Fin n, L 0 x.succ * A x.succ 0 = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hne : (0 : Fin (n + 1)) ≠ x.succ := (Fin.succ_ne_zero x).symm
      simp [L, hne]
    rw [hrest, add_zero]
    simp [L]
  have hLA_sub : (L * A).submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin n ↦ A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    have hrest : ∑ x : Fin n, L i.succ x.succ * A x.succ j.succ = A i.succ j.succ := by
      rw [Finset.sum_eq_single i]
      · simp [L]
      · intro b _ hbi
        have hne : i.succ ≠ b.succ := fun h ↦ hbi (Fin.succ_inj.mp h).symm
        simp [L, hne]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hrest]
    have h0 : L i.succ 0 = -(A i.succ 0 / A 0 0) := by
      simp [L, Fin.succ_ne_zero]
    rw [h0]
    simp only [Matrix.of_apply]
    ring
  have hdetLA : (L * A).det = A.det := by
    rw [Matrix.det_mul, hL_det, one_mul]
  rw [← hdetLA, Matrix.det_succ_column_zero]
  rw [Fin.sum_univ_succ]
  have htail : ∑ i : Fin n,
      (-1 : ℂ) ^ (i.succ : ℕ) * (L * A) i.succ 0 *
        ((L * A).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hLA_zero i]
    simp
  rw [htail, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hLA_top, hLA_sub]

/-- `detGaussTimeM` computes the exact determinant `Matrix.det A`. -/
theorem detGaussTimeM_ret : ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ),
    (detGaussTimeM A).ret = A.det
  | 0, A => by
      simp [detGaussTimeM, TimeM.ret_pure, Matrix.det_fin_zero]
  | n + 1, A => by
      simp only [detGaussTimeM, TimeM.ret_bind]
      cases hopt : (findNonzeroFinTimeM fun i ↦ A i 0).ret with
      | none =>
          simp only [TimeM.ret_pure]
          have hcol : ∀ i : Fin (n + 1), A i 0 = 0 := findNonzeroFinTimeM_none _ hopt
          exact (Matrix.det_eq_zero_of_column_eq_zero 0 hcol).symm
      | some p =>
          simp only [TimeM.ret_bind, TimeM.ret_pure]
          rw [detGaussTimeM_ret]
          have hp : A p 0 ≠ 0 := findNonzeroFinTimeM_some (fun i ↦ A i 0) hopt
          set A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := A.submatrix (Equiv.swap 0 p) id
          have hp' : A' 0 0 ≠ 0 := by
            simpa [A', Matrix.submatrix_apply] using hp
          have hschur := det_eq_pivot_mul_schur A' hp'
          have hswap : A'.det = (if p = 0 then (1 : ℂ) else -1) * A.det := by
            by_cases hp0 : p = 0
            · subst hp0
              simp [A']
            · simp only [hp0, ↓reduceIte]
              have h := Matrix.det_permute (Equiv.swap (0 : Fin (n + 1)) p) A
              rw [Equiv.Perm.sign_swap (Ne.symm hp0)] at h
              simpa [A', Matrix.submatrix_id_id] using h
          have hsgn_sq : (if p = 0 then (1 : ℂ) else -1) * (if p = 0 then (1 : ℂ) else -1) = 1 := by
            split_ifs <;> norm_num
          rw [mul_assoc, ← hschur, hswap, ← mul_assoc, hsgn_sq, one_mul]

/-- `detGaussTimeM` performs at most `4 * d ^ 3` elementary operations. -/
theorem detGaussTimeM_time_le : ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ),
    (detGaussTimeM A).time ≤ 4 * d ^ 3
  | 0, A => by
      simp [detGaussTimeM, TimeM.time_pure]
  | n + 1, A => by
      simp only [detGaussTimeM, TimeM.time_bind]
      have hfind := findNonzeroFinTimeM_time_le (fun i ↦ A i 0)
      cases hopt : (findNonzeroFinTimeM fun i ↦ A i 0).ret with
      | none =>
          simp only [TimeM.time_pure, add_zero]
          have hsq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
          nlinarith
      | some p =>
          simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
          have hrec := detGaussTimeM_time_le
            (Matrix.of fun i j : Fin n ↦
              (A.submatrix (Equiv.swap 0 p) id) i.succ j.succ -
                ((A.submatrix (Equiv.swap 0 p) id) i.succ 0 /
                  (A.submatrix (Equiv.swap 0 p) id) 0 0) *
                (A.submatrix (Equiv.swap 0 p) id) 0 j.succ)
          nlinarith

/-! ### Recursive Schur-Complement Matrix Inversion (`O(d^3)`) -/

/-- Exact matrix inversion via recursive Schur complement elimination, instrumented in `TimeM ℕ`. -/
noncomputable def invGaussTimeM :
    {d : ℕ} → Matrix (Fin d) (Fin d) ℂ → TimeM ℕ (Matrix (Fin d) (Fin d) ℂ)
  | 0, _ => pure 1
  | n + 1, A => do
      let pivOpt ← findNonzeroFinTimeM (fun i ↦ A i 0)
      match pivOpt with
      | none => pure 0
      | some p =>
          TimeM.tick (n + 1)
          let A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := A.submatrix (Equiv.swap 0 p) id
          let piv : ℂ := A' 0 0
          TimeM.tick 1
          let invPiv : ℂ := piv⁻¹
          TimeM.tick (n + 2 * n * n)
          let c : Fin n → ℂ := fun i ↦ A' i.succ 0 * invPiv
          let r : Fin n → ℂ := fun j ↦ A' 0 j.succ
          let S : Matrix (Fin n) (Fin n) ℂ :=
            Matrix.of fun i j ↦ A' i.succ j.succ - c i * r j
          let Sinv ← invGaussTimeM S
          TimeM.tick (4 * n * n + 3 * n + 1 + (n + 1) * (n + 1))
          let w : Fin n → ℂ := Sinv *ᵥ c
          let u : Fin n → ℂ := invPiv • (r ᵥ* Sinv)
          let topLeft : ℂ := invPiv + u ⬝ᵥ c
          let B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
            Matrix.of fun i j ↦
              Fin.cases
                (Fin.cases topLeft (fun j' ↦ -u j') j)
                (fun i' ↦ Fin.cases (-w i') (fun j' ↦ Sinv i' j') j)
                i
          pure (B'.submatrix id (Equiv.swap 0 p))

/-- Block multiplication check for the recursive Schur-complement inverse. -/
private theorem mul_schur_block_eq_one {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hpiv : A 0 0 ≠ 0)
    (Sinv : Matrix (Fin n) (Fin n) ℂ)
    (hSinv : (Matrix.of fun i j : Fin n ↦ A i.succ j.succ - (A i.succ 0 * (A 0 0)⁻¹) * A 0 j.succ)
      * Sinv = 1) :
    let invPiv := (A 0 0)⁻¹
    let c : Fin n → ℂ := fun i ↦ A i.succ 0 * invPiv
    let r : Fin n → ℂ := fun j ↦ A 0 j.succ
    let w : Fin n → ℂ := Sinv *ᵥ c
    let u : Fin n → ℂ := invPiv • (r ᵥ* Sinv)
    let topLeft : ℂ := invPiv + u ⬝ᵥ c
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j ↦
        Fin.cases
          (Fin.cases topLeft (fun j' ↦ -u j') j)
          (fun i' ↦ Fin.cases (-w i') (fun j' ↦ Sinv i' j') j)
          i
    A * B = 1 := by
  intro invPiv c r w u topLeft B
  ext i j
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_eq]
      have hru : r ⬝ᵥ w = (r ᵥ* Sinv) ⬝ᵥ c := by
        simp [w, Matrix.dotProduct_mulVec]
      have h1 : A 0 0 * B 0 0 = 1 + (r ᵥ* Sinv) ⬝ᵥ c := by
        simp only [B, Matrix.of_apply, Fin.cases_zero, topLeft, u, smul_dotProduct, smul_eq_mul,
          invPiv]
        field_simp [hpiv]
      have h2 : ∑ x : Fin n, A 0 x.succ * B x.succ 0 = -(r ⬝ᵥ w) := by
        simp only [B, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, r, dotProduct, mul_neg,
          Finset.sum_neg_distrib]
      rw [h1, h2, hru]
      ring
    · intro j'
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
      have h1 : A 0 0 * B 0 j'.succ = -(r ᵥ* Sinv) j' := by
        simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, u, Pi.smul_apply,
          smul_eq_mul, invPiv]
        field_simp [hpiv]
      have h2 : ∑ x : Fin n, A 0 x.succ * B x.succ j'.succ = (r ᵥ* Sinv) j' := by
        simp [B, r, Matrix.vecMul, dotProduct]
      rw [h1, h2]
      ring
  · intro i'
    have hD : ∀ k : Fin n,
        ∑ x : Fin n, A i'.succ x.succ * Sinv x k =
          (if i' = k then 1 else 0) + c i' * (r ᵥ* Sinv) k := by
      intro k
      have hk := congr_fun (congr_fun hSinv i') k
      rw [Matrix.mul_apply, Matrix.one_apply] at hk
      simp only [Matrix.of_apply, sub_mul, Finset.sum_sub_distrib] at hk
      have hcr : ∑ x : Fin n, A i'.succ 0 * (A 0 0)⁻¹ * A 0 x.succ * Sinv x k =
          c i' * (r ᵥ* Sinv) k := by
        simp only [c, invPiv, r, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hcr] at hk
      linear_combination hk
    refine Fin.cases ?_ ?_ j
    · rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_ne (Fin.succ_ne_zero i')]
      have h1 : A i'.succ 0 * B 0 0 = c i' + c i' * ((r ᵥ* Sinv) ⬝ᵥ c) := by
        simp only [B, Matrix.of_apply, Fin.cases_zero, topLeft, u, smul_dotProduct, smul_eq_mul,
          c, invPiv]
        ring
      have h2 : ∑ x : Fin n, A i'.succ x.succ * B x.succ 0 =
          -(c i' + c i' * ((r ᵥ* Sinv) ⬝ᵥ c)) := by
        have hsum : ∑ x : Fin n, A i'.succ x.succ * w x =
            ∑ k : Fin n, (∑ x : Fin n, A i'.succ x.succ * Sinv x k) * c k := by
          simp only [w, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          ring
        simp only [B, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, mul_neg,
          Finset.sum_neg_distrib]
        rw [hsum]
        congr 1
        have hstep : ∑ k : Fin n, (∑ x : Fin n, A i'.succ x.succ * Sinv x k) * c k =
            ∑ k : Fin n, ((if i' = k then (1 : ℂ) else 0) * c k +
              c i' * ((r ᵥ* Sinv) k * c k)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hD k]
          ring
        rw [hstep, Finset.sum_add_distrib]
        simp [dotProduct, Finset.mul_sum]
      rw [h1, h2]
      ring
    · intro j'
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have hone : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i'.succ j'.succ =
          if i' = j' then 1 else 0 := by
        simp [Matrix.one_apply]
      rw [hone]
      have h1 : A i'.succ 0 * B 0 j'.succ = -(c i' * (r ᵥ* Sinv) j') := by
        simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, u, Pi.smul_apply,
          smul_eq_mul, c, invPiv]
        ring
      have h2 : ∑ x : Fin n, A i'.succ x.succ * B x.succ j'.succ =
          (if i' = j' then 1 else 0) + c i' * (r ᵥ* Sinv) j' := by
        simpa [B] using hD j'
      rw [h1, h2]
      ring

/-- For every invertible matrix `A`, `invGaussTimeM A` computes `A⁻¹`. -/
theorem invGaussTimeM_ret : ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ),
    IsUnit A → (invGaussTimeM A).ret = A⁻¹
  | 0, A, _ => by
      ext i
      exact Fin.elim0 i
  | n + 1, A, hA => by
      simp only [invGaussTimeM, TimeM.ret_bind]
      cases hopt : (findNonzeroFinTimeM fun i ↦ A i 0).ret with
      | none =>
          have hcol : ∀ i : Fin (n + 1), A i 0 = 0 := findNonzeroFinTimeM_none _ hopt
          have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 hcol
          have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
          rw [hdet0] at hunit
          exact absurd hunit not_isUnit_zero
      | some p =>
          simp only [TimeM.ret_bind, TimeM.ret_pure]
          have hp : A p 0 ≠ 0 := findNonzeroFinTimeM_some (fun i ↦ A i 0) hopt
          set A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := A.submatrix (Equiv.swap 0 p) id
          have hp' : A' 0 0 ≠ 0 := by
            simpa [A', Matrix.submatrix_apply] using hp
          set S : Matrix (Fin n) (Fin n) ℂ :=
            Matrix.of fun i j : Fin n ↦
              A' i.succ j.succ - A' i.succ 0 * (A' 0 0)⁻¹ * A' 0 j.succ
          have hS_eq : S = Matrix.of fun i j : Fin n ↦
              A' i.succ j.succ - (A' i.succ 0 / A' 0 0) * A' 0 j.succ := by
            ext i j; simp [S, div_eq_mul_inv]
          have hdetA' : A'.det ≠ 0 := by
            have hA'unit : IsUnit A'.det := by
              rw [show A'.det = (Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) p) : ℂ) * A.det by
                simpa [A', Matrix.submatrix_id_id] using
                  Matrix.det_permute (Equiv.swap (0 : Fin (n + 1)) p) A]
              refine IsUnit.mul ?_ ((Matrix.isUnit_iff_isUnit_det A).mp hA)
              rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) p)) with
                h | h <;> simp [h]
            exact hA'unit.ne_zero
          have hS_det : S.det ≠ 0 := by
            rw [hS_eq]
            have hschur := det_eq_pivot_mul_schur A' hp'
            intro h0
            rw [h0, mul_zero] at hschur
            exact hdetA' hschur
          have hS_unit : IsUnit S :=
            (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr hS_det)
          have hrec := invGaussTimeM_ret S hS_unit
          set Sinv := (invGaussTimeM S).ret
          have hSSinv : S * Sinv = 1 := by
            rw [hrec]
            exact Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
          set B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
            Matrix.of fun i j ↦
              Fin.cases
                (Fin.cases ((A' 0 0)⁻¹ + ((A' 0 0)⁻¹ • (fun j ↦ A' 0 j.succ) ᵥ* Sinv) ⬝ᵥ
                  fun i ↦ A' i.succ 0 * (A' 0 0)⁻¹)
                  (fun j' ↦ -((A' 0 0)⁻¹ • (fun j ↦ A' 0 j.succ) ᵥ* Sinv) j') j)
                (fun i' ↦ Fin.cases (-(Sinv *ᵥ fun i ↦ A' i.succ 0 * (A' 0 0)⁻¹) i')
                  (fun j' ↦ Sinv i' j') j)
                i
          have hAB' : A' * B' = 1 := mul_schur_block_eq_one A' hp' Sinv hSSinv
          have hAB : A * B'.submatrix id (Equiv.swap 0 p) = 1 := by
            ext i j
            rw [Matrix.mul_apply, Matrix.one_apply]
            have h1 := congr_fun (congr_fun hAB' (Equiv.swap 0 p i)) (Equiv.swap 0 p j)
            rw [Matrix.mul_apply, Matrix.one_apply] at h1
            have hswap_eq : (Equiv.swap (0 : Fin (n + 1)) p i = Equiv.swap 0 p j) ↔ i = j :=
              (Equiv.swap 0 p).injective.eq_iff
            simp only [hswap_eq] at h1
            rw [← h1]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hA'eq : A' (Equiv.swap 0 p i) k = A i k := by
              simp [A', Matrix.submatrix_apply]
            rw [hA'eq, Matrix.submatrix_apply]
            rfl
          exact (Matrix.inv_eq_right_inv hAB).symm

/-- `invGaussTimeM` performs at most `7 * d ^ 3` elementary operations. -/
theorem invGaussTimeM_time_le : ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ),
    (invGaussTimeM A).time ≤ 7 * d ^ 3
  | 0, A => by
      simp [invGaussTimeM, TimeM.time_pure]
  | n + 1, A => by
      simp only [invGaussTimeM, TimeM.time_bind]
      have hfind := findNonzeroFinTimeM_time_le (fun i ↦ A i 0)
      cases hopt : (findNonzeroFinTimeM fun i ↦ A i 0).ret with
      | none =>
          simp only [TimeM.time_pure, add_zero]
          have hsq : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)
          nlinarith
      | some p =>
          simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
          have hrec := invGaussTimeM_time_le
            (Matrix.of fun i j : Fin n ↦
              (A.submatrix (Equiv.swap 0 p) id) i.succ j.succ -
                (A.submatrix (Equiv.swap 0 p) id) i.succ 0 *
                  ((A.submatrix (Equiv.swap 0 p) id) 0 0)⁻¹ *
                (A.submatrix (Equiv.swap 0 p) id) 0 j.succ)
          nlinarith

/-! ### Elementary Matrix and Quadratic-Form Operations (`O(d^2)`) -/

/-- Compute `v v^*` in `TimeM ℕ`, charging `d^2` complex multiplications and conjugations. -/
def outerProdTimeM {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    TimeM ℕ (Matrix (Fin d) (Fin d) ℂ) := do
  TimeM.tick (d * d)
  pure (Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v)))

theorem outerProdTimeM_ret {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    (outerProdTimeM v).ret = Matrix.vecMulVec (WithLp.ofLp v) (star (WithLp.ofLp v)) := by
  simp [outerProdTimeM]

theorem outerProdTimeM_time {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    (outerProdTimeM v).time = d * d := by
  simp [outerProdTimeM, TimeM.time_tick]

/-- Compute `A + B` in `TimeM ℕ`, charging `d^2` additions. -/
def matAddTimeM {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    TimeM ℕ (Matrix (Fin d) (Fin d) ℂ) := do
  TimeM.tick (d * d)
  pure (A + B)

theorem matAddTimeM_ret {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (matAddTimeM A B).ret = A + B := by
  simp [matAddTimeM]

theorem matAddTimeM_time {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (matAddTimeM A B).time = d * d := by
  simp [matAddTimeM, TimeM.time_tick]

/-- Compute `u • 1 - A` in `TimeM ℕ`, charging `d^2` subtractions/negations. -/
def smulOneSubTimeM {d : ℕ} (u : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    TimeM ℕ (Matrix (Fin d) (Fin d) ℂ) := do
  TimeM.tick (d * d)
  pure ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)

theorem smulOneSubTimeM_ret {d : ℕ} (u : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (smulOneSubTimeM u A).ret = (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A := by
  simp [smulOneSubTimeM]

theorem smulOneSubTimeM_time {d : ℕ} (u : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (smulOneSubTimeM u A).time = d * d := by
  simp [smulOneSubTimeM, TimeM.time_tick]

/-- Compute the quadratic form `v^* M v` in `TimeM ℕ`, charging `2 * d^2 + 2 * d` operations
(matrix-vector product plus inner product). -/
def quadFormTimeM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    TimeM ℕ ℂ := do
  TimeM.tick (2 * d * d + 2 * d)
  pure (star (WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v))

theorem quadFormTimeM_ret {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    (quadFormTimeM M v).ret = star (WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v) := by
  simp [quadFormTimeM]

theorem quadFormTimeM_time {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    (quadFormTimeM M v).time = 2 * d * d + 2 * d := by
  simp [quadFormTimeM, TimeM.time_tick]

/-! ### Deterministic Argmax and Argmin over Finite Candidate Lists -/

/-- Deterministic argmax over a nonempty list of candidates `x :: xs`, evaluating `score` in
`TimeM ℕ` and charging 1 comparison per candidate. -/
noncomputable def argmaxListTimeM {α : Type} (score : α → TimeM ℕ ℝ)
    (x : α) (xs : List α) : TimeM ℕ (α × ℝ) := by
  classical
  exact do
    let sx ← score x
    xs.foldlM (fun best y ↦ do
      let sy ← score y
      TimeM.tick 1
      if best.2 < sy then pure (y, sy) else pure best) (x, sx)

private theorem argmaxListTimeM_fold_spec {α : Type} (score : α → TimeM ℕ ℝ)
    (T : ℕ) (hT : ∀ y, (score y).time ≤ T) :
    ∀ (xs : List α) (best : α × ℝ),
      best.2 = (score best.1).ret →
      (let res := (xs.foldlM (fun b y ↦ do
          let sy ← score y
          TimeM.tick 1
          if b.2 < sy then pure (y, sy) else pure b) best : TimeM ℕ (α × ℝ))
      (res.ret.1 = best.1 ∨ res.ret.1 ∈ xs) ∧
      res.ret.2 = (score res.ret.1).ret ∧
      best.2 ≤ res.ret.2 ∧
      (∀ y ∈ xs, (score y).ret ≤ res.ret.2) ∧
      res.time ≤ xs.length * (T + 1)) := by
  classical
  intro xs
  induction xs with
  | nil =>
      intro best hbest
      refine ⟨Or.inl rfl, hbest, le_rfl, by simp, by simp [TimeM.time_pure]⟩
  | cons y ys ih =>
      intro best hbest
      have hstep :
          ((y :: ys).foldlM (fun b z ↦ do
            let sz ← score z
            TimeM.tick 1
            if b.2 < sz then pure (z, sz) else pure b) best : TimeM ℕ (α × ℝ)) =
          ((do
            let sy ← score y
            TimeM.tick 1
            if best.2 < sy then pure (y, sy) else pure best) >>= fun next ↦
            ys.foldlM (fun b z ↦ do
              let sz ← score z
              TimeM.tick 1
              if b.2 < sz then pure (z, sz) else pure b) next) := rfl
      rw [hstep]
      set head : TimeM ℕ (α × ℝ) := do
        let sy ← score y
        TimeM.tick 1
        if best.2 < sy then pure (y, sy) else pure best
      have hhead_time : head.time ≤ T + 1 := by
        have h1 := hT y
        simp only [head, TimeM.time_bind, TimeM.time_tick]
        split_ifs <;> simp [TimeM.time_pure] <;> omega
      by_cases hlt : best.2 < (score y).ret
      · have hhead_ret : head.ret = (y, (score y).ret) := by
          simp [head, TimeM.ret_bind, hlt]
        have hrec := ih (y, (score y).ret) rfl
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [TimeM.ret_bind, hhead_ret]
          rcases hrec.1 with h1 | h2
          · exact Or.inr (List.mem_cons.mpr (Or.inl h1))
          · exact Or.inr (List.mem_cons.mpr (Or.inr h2))
        · simpa [TimeM.ret_bind, hhead_ret] using hrec.2.1
        · rw [TimeM.ret_bind, hhead_ret]
          exact hlt.le.trans hrec.2.2.1
        · intro z hz
          rw [TimeM.ret_bind, hhead_ret]
          rcases List.mem_cons.mp hz with rfl | hys
          · exact hrec.2.2.1
          · exact hrec.2.2.2.1 z hys
        · rw [TimeM.time_bind, hhead_ret]
          have h2 := hrec.2.2.2.2
          simp only [List.length_cons]
          nlinarith
      · have hhead_ret : head.ret = best := by
          simp [head, TimeM.ret_bind, hlt]
        have hrec := ih best hbest
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [TimeM.ret_bind, hhead_ret]
          rcases hrec.1 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons.mpr (Or.inr h2))
        · simpa [TimeM.ret_bind, hhead_ret] using hrec.2.1
        · simpa [TimeM.ret_bind, hhead_ret] using hrec.2.2.1
        · intro z hz
          rw [TimeM.ret_bind, hhead_ret]
          rcases List.mem_cons.mp hz with rfl | hys
          · exact (le_of_not_gt hlt).trans hrec.2.2.1
          · exact hrec.2.2.2.1 z hys
        · rw [TimeM.time_bind, hhead_ret]
          have h2 := hrec.2.2.2.2
          simp only [List.length_cons]
          nlinarith

theorem argmaxListTimeM_spec {α : Type} (score : α → TimeM ℕ ℝ)
    (T : ℕ) (hT : ∀ y, (score y).time ≤ T) (x : α) (xs : List α) :
    let res := argmaxListTimeM score x xs
    res.ret.1 ∈ x :: xs ∧
    res.ret.2 = (score res.ret.1).ret ∧
    (∀ y ∈ x :: xs, (score y).ret ≤ res.ret.2) ∧
    res.time ≤ (xs.length + 1) * (T + 1) := by
  classical
  have hfold := argmaxListTimeM_fold_spec score T hT xs (x, (score x).ret) rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [argmaxListTimeM, TimeM.ret_bind]
    rcases hfold.1 with h1 | h2
    · exact List.mem_cons.mpr (Or.inl h1)
    · exact List.mem_cons.mpr (Or.inr h2)
  · simpa [argmaxListTimeM, TimeM.ret_bind] using hfold.2.1
  · intro y hy
    simp only [argmaxListTimeM, TimeM.ret_bind]
    rcases List.mem_cons.mp hy with rfl | hxs
    · exact hfold.2.2.1
    · exact hfold.2.2.2.1 y hxs
  · simp only [argmaxListTimeM, TimeM.time_bind]
    have hx := hT x
    have hf := hfold.2.2.2.2
    nlinarith

/-- Deterministic argmin over a nonempty list of candidates `x :: xs`, implemented via
`argmaxListTimeM` on negated scores. -/
noncomputable def argminListTimeM {α : Type} (score : α → TimeM ℕ ℝ)
    (x : α) (xs : List α) : TimeM ℕ (α × ℝ) := do
  let res ← argmaxListTimeM (fun y ↦ do let s ← score y; pure (-s)) x xs
  pure (res.1, -res.2)

theorem argminListTimeM_spec {α : Type} (score : α → TimeM ℕ ℝ)
    (T : ℕ) (hT : ∀ y, (score y).time ≤ T) (x : α) (xs : List α) :
    let res := argminListTimeM score x xs
    res.ret.1 ∈ x :: xs ∧
    res.ret.2 = (score res.ret.1).ret ∧
    (∀ y ∈ x :: xs, res.ret.2 ≤ (score y).ret) ∧
    res.time ≤ (xs.length + 1) * (T + 1) := by
  have hT' : ∀ y, ((do let s ← score y; pure (-s)) : TimeM ℕ ℝ).time ≤ T := by
    intro y
    simpa [TimeM.time_bind, TimeM.time_pure] using hT y
  have hmax := argmaxListTimeM_spec (fun y ↦ do let s ← score y; pure (-s)) T hT' x xs
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [argminListTimeM, TimeM.ret_bind, TimeM.ret_pure] using hmax.1
  · have h2 := hmax.2.1
    simp only [TimeM.ret_bind, TimeM.ret_pure] at h2
    simp only [argminListTimeM, TimeM.ret_bind, TimeM.ret_pure]
    linarith
  · intro y hy
    have h3 := hmax.2.2.1 y hy
    simp only [TimeM.ret_bind, TimeM.ret_pure] at h3
    simp only [argminListTimeM, TimeM.ret_bind, TimeM.ret_pure]
    linarith
  · simpa [argminListTimeM, TimeM.time_bind, TimeM.time_pure] using hmax.2.2.2

end Papers.arxiv_2402_08545
