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
public import Papers.arxiv_2402_08545.ArithmeticTime
public import Papers.arxiv_2402_08545.Defs
public import Papers.arxiv_2402_08545.Preliminaries
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# The First Algorithm and Analysis (`arXiv:2402.08545`, Section 3)

This module formalizes Algorithm 1 and its complete correctness and polynomial-time complexity
analysis from Section 3 of `arXiv:2402.08545`:

* `Alg1State`, `alg1StepTimeM`, `alg1RunTimeM`, `alg1TimeM`, and `alg1` (`alg:alg1`): the
  deterministic potential-minimizing algorithm instrumented in `Cslib.Algorithms.Lean.TimeM`.
* `alg1_trace_invariant` (`eq:invariant`): `tr(u_j I - A_j) = d / 2` in every iteration.
* `potential_drop_sum_eq` (`lem:pot_drop_part1` / `eq:lowerbd1`): exact decomposition of the sum of
  potential changes over unpicked vectors.
* `trace_pow_mul_outerProd_le` (`eq:trace_ineq`) and `sum_log_one_sub_quadForm_ge`
  (`lem:aks_bound`): universal lower bound on the unpicked-vector logarithmic sum.
* `potential_drop_sum_ge` (`lem:i_minus_a_term`): Chebyshev-reduced lower bound on the sum of
  potential changes.
* `alg1_gap_and_cond_bound` (`lem:gap_bound`): inductive proof that `c_j ≥ 1 / 3` and
  `κ(u_j I - A_j) ≤ 3 / 2` for every `0 ≤ j ≤ m / 2`.
* `theorem_alg1` (`theorem:alg1`): main theorem for Algorithm 1 in the `m ≥ 221 d^2` dense regime,
  including the explicit `O(m^2 d^3)` polynomial running-time bound.
-/

public section

open Cslib.Algorithms.Lean
open scoped ComplexOrder Matrix MatrixOrder BigOperators InnerProductSpace

namespace Papers.arxiv_2402_08545

/-! ### Algorithm 1 Definition (`alg:alg1`) -/

/-- State maintained by Algorithm 1 at iteration `j`: the picked index set `picked` (`𝒜_j`),
the deterministic list of remaining unpicked indices `remaining` (`ℬ_j`), the accumulated matrix
`mat` (`A_j = ∑_{i ∈ 𝒜_j} v_i v_i^*`), and the current upper barrier `barrier` (`u_j`). -/
@[ext]
structure Alg1State (d m : ℕ) where
  /-- Picked index set `𝒜_j ⊆ Fin m`. -/
  picked : Finset (Fin m)
  /-- Remaining unpicked indices `ℬ_j` stored in deterministic list order. -/
  remaining : List (Fin m)
  /-- Accumulated matrix `A_j = ∑_{i ∈ 𝒜_j} v_i v_i^*`. -/
  mat : Matrix (Fin d) (Fin d) ℂ
  /-- Current barrier parameter `u_j`. -/
  barrier : ℝ

/-- Initial state of Algorithm 1: `A_0 = 0`, `𝒜_0 = ∅`, `ℬ_0 = [m]`, `u_0 = 1/2`. -/
noncomputable def alg1Init (d m : ℕ) : Alg1State d m where
  picked := ∅
  remaining := List.finRange m
  mat := 0
  barrier := 1 / 2

/-- Score function evaluated for each candidate `i ∈ ℬ_j` in Algorithm 1:
computes `Re(det(u' I - A - v_i v_i^*))` using Gaussian elimination in `TimeM ℕ`. -/
noncomputable def alg1CandidateScoreTimeM {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) (u' : ℝ)
    (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin m) : TimeM ℕ ℝ := do
  let vv ← outerProdTimeM (v i)
  let M1 ← smulOneSubTimeM u' A
  TimeM.tick (d * d)
  let M := M1 - vv
  let detVal ← detGaussTimeM M
  pure (RCLike.re detVal)

theorem alg1CandidateScoreTimeM_ret {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) (u' : ℝ)
    (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin m) :
    (alg1CandidateScoreTimeM v u' A i).ret =
      RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A - outerProd (v i)).det := by
  simp [alg1CandidateScoreTimeM, outerProdTimeM_ret, smulOneSubTimeM_ret, detGaussTimeM_ret,
    outerProd_eq_vecMulVec]

theorem alg1CandidateScoreTimeM_time_le {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) (u' : ℝ)
    (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin m) :
    (alg1CandidateScoreTimeM v u' A i).time ≤ 4 * d ^ 3 + 3 * d ^ 2 := by
  simp only [alg1CandidateScoreTimeM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    outerProdTimeM_time, smulOneSubTimeM_time, add_zero]
  have hdet := detGaussTimeM_time_le
    ((smulOneSubTimeM u' A).ret - (outerProdTimeM (v i)).ret)
  nlinarith

/-- One iteration of Algorithm 1 (`alg:alg1`), instrumented in `TimeM ℕ`. -/
noncomputable def alg1StepTimeM {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) (δu : ℝ)
    (st : Alg1State d m) : TimeM ℕ (Alg1State d m) := do
  TimeM.tick 1
  let u' := st.barrier + δu
  match st.remaining with
  | [] => pure { st with barrier := u' }
  | x :: xs =>
      let best ← argmaxListTimeM (alg1CandidateScoreTimeM v u' st.mat) x xs
      let iStar := best.1
      let vv ← outerProdTimeM (v iStar)
      let mat' ← matAddTimeM st.mat vv
      TimeM.tick (xs.length + 1)
      pure
        { picked := insert iStar st.picked
          remaining := (x :: xs).erase iStar
          mat := mat'
          barrier := u' }

/-- Execute `j` iterations of Algorithm 1 in `TimeM ℕ`. -/
noncomputable def alg1RunTimeM {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) (δu : ℝ) : ℕ → TimeM ℕ (Alg1State d m)
  | 0 => pure (alg1Init d m)
  | j + 1 => do
      let st ← alg1RunTimeM v δu j
      alg1StepTimeM v δu st

/-- Pure state `Alg1State` after `j` iterations of Algorithm 1 with step `δu = α / d`. -/
noncomputable def alg1State {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) (α : ℝ) (j : ℕ) : Alg1State d m :=
  (alg1RunTimeM v (α / d) j).ret

/-- Complete deterministic Algorithm 1 (`alg:alg1`) returning the partition `(𝒜_{m/2}, ℬ_{m/2})`
together with its elementary-operation count in `TimeM ℕ`. -/
noncomputable def alg1TimeM {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) (α : ℝ) :
    TimeM ℕ (Finset (Fin m) × Finset (Fin m)) := do
  let st ← alg1RunTimeM v (α / d) (m / 2)
  pure (st.picked, st.pickedᶜ)

/-- Output partition `(𝒜_{m/2}, ℬ_{m/2})` of Algorithm 1. -/
noncomputable def alg1 {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) (α : ℝ) : Finset (Fin m) × Finset (Fin m) :=
  (alg1TimeM v α).ret

/-! ### Structural and Runtime Invariants of Algorithm 1 -/

private structure Alg1Inv {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) (δu : ℝ)
    (j : ℕ) (st : Alg1State d m) : Prop where
  card_picked : st.picked.card = j
  nodup_rem : st.remaining.Nodup
  mem_rem_iff : ∀ i : Fin m, i ∈ st.remaining ↔ i ∉ st.picked
  len_rem : st.remaining.length = m - j
  mat_eq : st.mat = sumOuter v st.picked
  barrier_eq : st.barrier = 1 / 2 + (j : ℝ) * δu

private theorem alg1Inv_init {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) (δu : ℝ) :
    Alg1Inv v δu 0 (alg1Init d m) where
  card_picked := by simp [alg1Init]
  nodup_rem := List.nodup_finRange m
  mem_rem_iff := fun i ↦ by simp [alg1Init]
  len_rem := by simp [alg1Init]
  mat_eq := by simp [alg1Init]
  barrier_eq := by simp [alg1Init]

private theorem alg1Inv_step {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) (δu : ℝ)
    {j : ℕ} (hj : j < m) {st : Alg1State d m} (hinv : Alg1Inv v δu j st) :
    Alg1Inv v δu (j + 1) (alg1StepTimeM v δu st).ret ∧
    ∃ iStar : Fin m,
      iStar ∈ st.pickedᶜ ∧
      (alg1StepTimeM v δu st).ret.picked = insert iStar st.picked ∧
      (alg1StepTimeM v δu st).ret.mat = st.mat + outerProd (v iStar) ∧
      (∀ i ∈ st.pickedᶜ,
        RCLike.re (((st.barrier + δu : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          st.mat - outerProd (v i)).det ≤
        RCLike.re (((st.barrier + δu : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          (alg1StepTimeM v δu st).ret.mat).det) := by
  cases hrem : st.remaining with
  | nil =>
      have hlen := hinv.len_rem
      rw [hrem] at hlen
      simp only [List.length_nil] at hlen
      omega
  | cons x xs =>
      have hspec := argmaxListTimeM_spec (alg1CandidateScoreTimeM v (st.barrier + δu) st.mat)
        (4 * d ^ 3 + 3 * d ^ 2)
        (fun i ↦ alg1CandidateScoreTimeM_time_le v (st.barrier + δu) st.mat i) x xs
      set best := (argmaxListTimeM (alg1CandidateScoreTimeM v (st.barrier + δu) st.mat) x xs).ret
      have hmem_rem : best.1 ∈ x :: xs := hspec.1
      have hnotmem : best.1 ∉ st.picked := by
        have := (hinv.mem_rem_iff best.1).mp
        rw [hrem] at this
        exact this hmem_rem
      have hret : (alg1StepTimeM v δu st).ret =
          { picked := insert best.1 st.picked
            remaining := (x :: xs).erase best.1
            mat := st.mat + outerProd (v best.1)
            barrier := st.barrier + δu } := by
        simp [alg1StepTimeM, hrem, best, outerProdTimeM_ret, matAddTimeM_ret,
          outerProd_eq_vecMulVec]
      have hnodup : (x :: xs).Nodup := hrem ▸ hinv.nodup_rem
      have hinv' : Alg1Inv v δu (j + 1) (alg1StepTimeM v δu st).ret := by
        rw [hret]
        refine
          { card_picked := by rw [Finset.card_insert_of_notMem hnotmem, hinv.card_picked]
            nodup_rem := hnodup.erase best.1
            mem_rem_iff := fun i ↦ by
              rw [hnodup.mem_erase_iff, Finset.mem_insert, not_or]
              have hiff := hinv.mem_rem_iff i
              rw [hrem] at hiff
              rw [hiff]
            len_rem := by
              rw [List.length_erase_of_mem hmem_rem]
              have hlen := hinv.len_rem
              rw [hrem] at hlen
              omega
            mat_eq := by rw [sumOuter_insert v hnotmem, hinv.mat_eq]
            barrier_eq := by rw [hinv.barrier_eq]; push_cast; ring }
      refine ⟨hinv', best.1, Finset.mem_compl.mpr hnotmem, by rw [hret], by rw [hret], ?_⟩
      intro i hi
      rw [hret]
      have hi_rem : i ∈ x :: xs := by
        have := (hinv.mem_rem_iff i).mpr (Finset.mem_compl.mp hi)
        rwa [hrem] at this
      have hle := hspec.2.2.1 i hi_rem
      rw [hspec.2.1, alg1CandidateScoreTimeM_ret, alg1CandidateScoreTimeM_ret] at hle
      simpa [sub_sub] using hle

private theorem alg1Inv_run {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) (δu : ℝ) :
    ∀ {j : ℕ}, j ≤ m → Alg1Inv v δu j (alg1RunTimeM v δu j).ret
  | 0, _ => by simpa [alg1RunTimeM] using alg1Inv_init v δu
  | j + 1, hj => by
      have hprev := alg1Inv_run v δu (Nat.le_of_succ_le hj)
      have hstep := (alg1Inv_step v δu (Nat.lt_of_succ_le hj) hprev).1
      simpa [alg1RunTimeM, TimeM.ret_bind] using hstep

/-- Equation (2) (`eq:invariant`): Trace invariant `tr(u_j I - A_j) = d / 2` for every iteration
`0 ≤ j ≤ m` of Algorithm 1. -/
theorem alg1_trace_invariant {d m : ℕ} (hd : 0 < d)
    {v : Fin m → EuclideanSpace ℂ (Fin d)} {α : ℝ}
    (hnorm : HasEqualNormSq v α) {j : ℕ} (hj : j ≤ m) :
    RCLike.re (((alg1State v α j).barrier : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (alg1State v α j).mat).trace = (d : ℝ) / 2 := by
  have hinv := alg1Inv_run v (α / d) hj
  change RCLike.re (((alg1RunTimeM v (α / d) j).ret.barrier : ℂ) •
      (1 : Matrix (Fin d) (Fin d) ℂ) - (alg1RunTimeM v (α / d) j).ret.mat).trace = (d : ℝ) / 2
  rw [hinv.barrier_eq, hinv.mat_eq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    trace_sumOuter, map_sub]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1 : RCLike.re (((1 / 2 + (j : ℝ) * (α / d) : ℝ) : ℂ) • (Fintype.card (Fin d) : ℂ)) =
      (1 / 2 + (j : ℝ) * (α / d)) * d := by
    simp only [Fintype.card_fin, smul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  have h2 : RCLike.re (∑ i ∈ (alg1RunTimeM v (α / d) j).ret.picked, (‖v i‖ ^ 2 : ℂ)) =
      (j : ℝ) * α := by
    have hsum : ∑ i ∈ (alg1RunTimeM v (α / d) j).ret.picked, (‖v i‖ ^ 2 : ℂ) =
        (((j : ℝ) * α : ℝ) : ℂ) := by
      have hcongr : ∑ i ∈ (alg1RunTimeM v (α / d) j).ret.picked, (‖v i‖ ^ 2 : ℂ) =
          ∑ _i ∈ (alg1RunTimeM v (α / d) j).ret.picked, (α : ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.ofReal_pow, hnorm.norm_sq i]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hinv.card_picked]
      push_cast; rfl
    rw [hsum]
    exact Complex.ofReal_re _
  rw [h1, h2]
  field_simp [hd_pos.ne']
  ring

/-- Polynomial running-time bound for Algorithm 1 (`O(m^2 d^3)` elementary operations). -/
theorem alg1TimeM_time_le {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) (α : ℝ) :
    (alg1TimeM v α).time ≤ 8 * m ^ 2 * (d ^ 3 + 1) := by
  have hstep_time : ∀ (st : Alg1State d m), st.remaining.length ≤ m →
      (alg1StepTimeM v (α / d) st).time ≤ m * (4 * d ^ 3 + 3 * d ^ 2 + 2) + 2 * d ^ 2 + 1 := by
    intro st hlen
    cases hrem : st.remaining with
    | nil =>
        simp only [alg1StepTimeM, hrem, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        omega
    | cons x xs =>
        rw [hrem, List.length_cons] at hlen
        have hspec := argmaxListTimeM_spec (alg1CandidateScoreTimeM v (st.barrier + α / d) st.mat)
          (4 * d ^ 3 + 3 * d ^ 2)
          (fun i ↦ alg1CandidateScoreTimeM_time_le v (st.barrier + α / d) st.mat i) x xs
        simp only [alg1StepTimeM, hrem, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          outerProdTimeM_time, matAddTimeM_time, add_zero]
        have hmax := hspec.2.2.2
        have hmul : (xs.length + 1) * (4 * d ^ 3 + 3 * d ^ 2 + 1) ≤
            m * (4 * d ^ 3 + 3 * d ^ 2 + 1) :=
          Nat.mul_le_mul_right _ hlen
        nlinarith
  have hrun_time : ∀ j ≤ m,
      (alg1RunTimeM v (α / d) j).time ≤ j * (m * (4 * d ^ 3 + 3 * d ^ 2 + 2) + 2 * d ^ 2 + 1) := by
    intro j
    induction j with
    | zero => intro _; simp [alg1RunTimeM, TimeM.time_pure]
    | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_of_succ_le hj)
        have hinv := alg1Inv_run v (α / d) (Nat.le_of_succ_le hj)
        have hst := hstep_time (alg1RunTimeM v (α / d) j).ret (by rw [hinv.len_rem]; omega)
        simp only [alg1RunTimeM, TimeM.time_bind]
        nlinarith
  have hrun := hrun_time (m / 2) (Nat.div_le_self m 2)
  simp only [alg1TimeM, TimeM.time_bind, TimeM.time_pure, add_zero]
  by_cases hm : m = 0
  · subst hm; simp at hrun ⊢; omega
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hd_sq : d ^ 2 ≤ d ^ 3 + 1 := by
      cases d with
      | zero => norm_num
      | succ k =>
          have h1 : (k + 1) ^ 2 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos k) (by omega)
          omega
    have hstep_bound : m * (4 * d ^ 3 + 3 * d ^ 2 + 2) + 2 * d ^ 2 + 1 ≤
        16 * m * (d ^ 3 + 1) := by nlinarith
    have hmul_half : (m / 2) * (m * (4 * d ^ 3 + 3 * d ^ 2 + 2) + 2 * d ^ 2 + 1) ≤
        (m / 2) * (16 * m * (d ^ 3 + 1)) := Nat.mul_le_mul_left _ hstep_bound
    have h2 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
    have hmul2 : (2 * (m / 2)) * (8 * m * (d ^ 3 + 1)) ≤ m * (8 * m * (d ^ 3 + 1)) :=
      Nat.mul_le_mul_right _ h2
    have heq1 : (m / 2) * (16 * m * (d ^ 3 + 1)) = (2 * (m / 2)) * (8 * m * (d ^ 3 + 1)) := by ring
    have heq2 : m * (8 * m * (d ^ 3 + 1)) = 8 * m ^ 2 * (d ^ 3 + 1) := by ring
    omega

/-! ### Factored Spectral Diagonalization Helpers -/

private theorem conj_diagonal_mul_conj_diagonal {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (f g : Fin d → ℂ) :
    let U' : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ)
    (U' * Matrix.diagonal f * star U') * (U' * Matrix.diagonal g * star U') =
      U' * Matrix.diagonal (fun r ↦ f r * g r) * star U' := by
  intro U'
  have hUL : star U' * U' = 1 := Unitary.coe_star_mul_self U
  calc
    U' * Matrix.diagonal f * star U' * (U' * Matrix.diagonal g * star U')
        = U' * Matrix.diagonal f * (star U' * U') * Matrix.diagonal g * star U' := by
          simp only [mul_assoc]
    _ = U' * (Matrix.diagonal f * Matrix.diagonal g) * star U' := by
          rw [hUL, mul_one]; simp only [mul_assoc]
    _ = U' * Matrix.diagonal (fun r ↦ f r * g r) * star U' := by
          rw [Matrix.diagonal_mul_diagonal]

private theorem re_trace_conj_diagonal {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (f : Fin d → ℝ) :
    let U' : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ)
    RCLike.re (U' * Matrix.diagonal (fun r ↦ (f r : ℂ)) * star U').trace = ∑ r : Fin d, f r := by
  intro U'
  have hUL : star U' * U' = 1 := Unitary.coe_star_mul_self U
  rw [Matrix.trace_mul_cycle, hUL, one_mul, Matrix.trace_diagonal, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Complex.ofReal_re _

private theorem re_det_conj_diagonal {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (f : Fin d → ℝ) :
    let U' : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ)
    RCLike.re (U' * Matrix.diagonal (fun r ↦ (f r : ℂ)) * star U').det = ∏ r : Fin d, f r := by
  intro U'
  have hUL : star U' * U' = 1 := Unitary.coe_star_mul_self U
  have hdet : (U' * Matrix.diagonal (fun r ↦ (f r : ℂ)) * star U').det =
      ∏ r : Fin d, (f r : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ (star U').det, ← mul_assoc,
      ← Matrix.det_mul, hUL, Matrix.det_one, one_mul, Matrix.det_diagonal]
  rw [hdet, ← Complex.ofReal_prod]
  exact Complex.ofReal_re _

private theorem smul_one_sub_eq_conj_diagonal {d : ℕ} (u : ℝ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    let U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A =
      U * Matrix.diagonal (fun i : Fin d ↦ ((u - hA.eigenvalues i : ℝ) : ℂ)) * star U := by
  intro U
  have hUR : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i : Fin d ↦ (hA.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hdiag_const : Matrix.diagonal (fun _ : Fin d ↦ (u : ℂ)) =
      (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hdiag : (u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      U * Matrix.diagonal (fun _ : Fin d ↦ (u : ℂ)) * star U := by
    rw [hdiag_const, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUR]
  conv_lhs => rw [hdiag, hspec]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem inv_smul_one_sub_eq_conj_diagonal {d : ℕ} (u : ℝ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hpos : ∀ i : Fin d, 0 < u - hA.eigenvalues i) :
    let U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ =
      U * Matrix.diagonal (fun i : Fin d ↦ (((u - hA.eigenvalues i)⁻¹ : ℝ) : ℂ)) * star U := by
  intro U
  have hUR : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hmul : ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) *
      (U * Matrix.diagonal (fun i : Fin d ↦ (((u - hA.eigenvalues i)⁻¹ : ℝ) : ℂ)) * star U) =
      1 := by
    rw [smul_one_sub_eq_conj_diagonal u hA, conj_diagonal_mul_conj_diagonal]
    have hdiag1 : Matrix.diagonal (fun r : Fin d ↦ ((u - hA.eigenvalues r : ℝ) : ℂ) *
        (((u - hA.eigenvalues r)⁻¹ : ℝ) : ℂ)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ (hpos i).ne', Complex.ofReal_one]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag1, mul_one, hUR]
  exact Matrix.inv_eq_right_inv hmul

private theorem matrixLog_conj_diagonal {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    {f : Fin d → ℝ} (hf : ∀ i : Fin d, 0 < f i) :
    let U' : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ)
    matrixLog (U' * Matrix.diagonal (fun i : Fin d ↦ (f i : ℂ)) * star U') =
      U' * Matrix.diagonal (fun i : Fin d ↦ (Real.log (f i) : ℂ)) * star U' := by
  intro U'
  have hUL : star U' * U' = 1 := Unitary.coe_star_mul_self U
  have hUR : U' * star U' = 1 := Unitary.coe_mul_star_self U
  have hU_unit : IsUnit U' := ⟨⟨U', star U', hUR, hUL⟩, rfl⟩
  have hU_inv : U'⁻¹ = star U' := Matrix.inv_eq_right_inv hUR
  have hD_pd : (Matrix.diagonal (fun i : Fin d ↦ (f i : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; exact_mod_cast hf i
  rw [← hU_inv, matrixLog_conj hU_unit hD_pd, hU_inv, cfc_diagonal_ofReal]

private theorem diag_one_sub_alpha_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {u' α : ℝ} (hpos : ∀ r : Fin d, 0 < u' - hA.eigenvalues r) :
    let U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    (1 : Matrix (Fin d) (Fin d) ℂ) -
      (α : ℂ) • ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ =
      U * Matrix.diagonal (fun r : Fin d ↦ ((1 - α / (u' - hA.eigenvalues r) : ℝ) : ℂ)) *
        star U := by
  intro U
  have hUR : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hinv := inv_smul_one_sub_eq_conj_diagonal u' hA hpos
  dsimp only at hinv
  rw [hinv]
  have hsmul : (α : ℂ) • (U * Matrix.diagonal
      (fun i : Fin d ↦ (((u' - hA.eigenvalues i)⁻¹ : ℝ) : ℂ)) * star U) =
      U * Matrix.diagonal (fun i : Fin d ↦ ((α / (u' - hA.eigenvalues i) : ℝ) : ℂ)) *
      star U := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [div_eq_mul_inv]
    · simp [hij]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) = U * Matrix.diagonal (fun _ : Fin d ↦ (1 : ℂ)) *
      star U := by rw [Matrix.diagonal_one, mul_one, hUR]
  rw [hsmul]
  conv_lhs => rw [h1]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private theorem re_quadForm_conj_diagonal {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (f : Fin d → ℝ) (v : EuclideanSpace ℂ (Fin d)) :
    let U : Matrix (Fin d) (Fin d) ℂ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    RCLike.re (star (WithLp.ofLp v) ⬝ᵥ
      ((U * Matrix.diagonal (fun r : Fin d ↦ (f r : ℂ)) * star U) *ᵥ WithLp.ofLp v)) =
      ∑ r : Fin d, f r * ‖⟪hA.eigenvectorBasis r, v⟫_ℂ‖ ^ 2 := by
  intro U
  have hcoord : ∀ r : Fin d, (star U *ᵥ WithLp.ofLp v) r = ⟪hA.eigenvectorBasis r, v⟫_ℂ := by
    intro r
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hU : U k r = (hA.eigenvectorBasis r) k := hA.eigenvectorUnitary_apply k r
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, hU, Pi.star_apply,
      RCLike.star_def, mul_comm]
  have hvec : star (WithLp.ofLp v) ⬝ᵥ
      ((U * Matrix.diagonal (fun r : Fin d ↦ (f r : ℂ)) * star U) *ᵥ WithLp.ofLp v) =
      ∑ r : Fin d, ((f r * ‖⟪hA.eigenvectorBasis r, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hstarU : star (WithLp.ofLp v) ᵥ* U = star (star U *ᵥ WithLp.ofLp v) := by
      ext r
      simp only [Matrix.vecMul, dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul',
        star_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hstarU, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Pi.star_apply, Matrix.mulVec_diagonal, hcoord r]
    rw [mul_left_comm, RCLike.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; rfl
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Complex.ofReal_re _

/-! ### Lemma 3.2 (`lem:pot_drop_part1` / `eq:lowerbd1`) -/

private theorem re_quadForm_outerProd_le {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    RCLike.re (star (WithLp.ofLp u) ⬝ᵥ (outerProd v *ᵥ WithLp.ofLp u)) ≤
      ‖v‖ ^ 2 * ‖u‖ ^ 2 := by
  rw [star_dotProduct_outerProd_mulVec, ← Complex.ofReal_pow]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) u v
  have hsq : ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
  nlinarith

private theorem posDef_barrier_sub_add_outerProd {d : ℕ} (hd : 0 < d)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {u δu α : ℝ} (hc : 1 / 3 ≤ u - lambdaMax A) (hδ : 0 ≤ δu)
    (hα_le : α ≤ 1 / (221 * (d : ℝ))) {w : EuclideanSpace ℂ (Fin d)} (hw : ‖w‖ ^ 2 = α) :
    (((u + δu : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (A + outerProd w)).PosDef := by
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hα_small : α ≤ 1 / 221 :=
    hα_le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hH : (((u + δu : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (A + outerProd w)).IsHermitian :=
    isHermitian_smul_one_sub (u + δu) (hA.add (isHermitian_outerProd w))
  apply posDef_of_lambdaMin_pos hH
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMin hd hH
  let e := hH.eigenvectorBasis i
  have he : ‖e‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hqA := re_star_dotProduct_mulVec_le_lambdaMax hd hA e
  have hqw := re_quadForm_outerProd_le e w
  rw [he, one_pow, mul_one] at hqA hqw
  rw [hw] at hqw
  have heig : lambdaMin (((u + δu : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
      (A + outerProd w)) =
      (u + δu) - RCLike.re (star (WithLp.ofLp e) ⬝ᵥ (A *ᵥ WithLp.ofLp e)) -
      RCLike.re (star (WithLp.ofLp e) ⬝ᵥ (outerProd w *ᵥ WithLp.ofLp e)) := by
    rw [← hi, hH.eigenvalues_eq i]
    have hdot : star (WithLp.ofLp e) ⬝ᵥ WithLp.ofLp e = 1 := by
      have h1 : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [dotProduct_comm] using h1
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot, mul_one, map_sub,
      map_add]
    have hre : RCLike.re (((u + δu : ℝ) : ℂ)) = u + δu := Complex.ofReal_re _
    rw [hre]; ring
  linarith

/-- **Lemma 3.2 (`lem:pot_drop_part1` / `eq:lowerbd1`)**: Exact decomposition of the sum of
potential changes over all unpicked vectors `v ∈ ℬ_j`. -/
theorem potential_drop_sum_eq {d m : ℕ} (hd : 0 < d)
    {v : Fin m → EuclideanSpace ℂ (Fin d)} {α u : ℝ}
    (hnorm : HasEqualNormSq v α) (hα_pos : 0 < α) (hα_le : α ≤ 1 / (221 * (d : ℝ)))
    {S : Finset (Fin m)} {j : ℕ} (hcard : S.card = j)
    (hc : 1 / 3 ≤ u - lambdaMax (sumOuter v S)) :
    let A := sumOuter v S
    let u' := u + α / d
    ∑ i ∈ Sᶜ, (potential u A - potential u' (A + outerProd (v i))) =
      ((m - j : ℕ) : ℝ) *
        RCLike.re (matrixLog (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *
          ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A))).trace +
      ∑ i ∈ Sᶜ, Real.log (1 - RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
        (((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *ᵥ WithLp.ofLp (v i)))) := by
  intro A u'
  have hA : A.IsHermitian := isHermitian_sumOuter v S
  have hδ : 0 ≤ α / d := by positivity
  have hpd_u : ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).PosDef := by
    apply posDef_of_lambdaMin_pos (isHermitian_smul_one_sub u hA)
    rw [lambdaMin_smul_one_sub hd u hA]; linarith
  have hpd_u' : ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).PosDef := by
    apply posDef_of_lambdaMin_pos (isHermitian_smul_one_sub u' hA)
    rw [lambdaMin_smul_one_sub hd u' hA]; linarith
  have htr_prod :
      RCLike.re (matrixLog (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *
        ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A))).trace =
      Real.log (RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).det) -
      Real.log (RCLike.re ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).det) := by
    rw [trace_matrixLog_mul hpd_u.inv hpd_u', matrixLog_inv hpd_u, Matrix.trace_neg, map_add,
      map_neg, re_trace_matrixLog_eq_log_det hpd_u, re_trace_matrixLog_eq_log_det hpd_u']
    ring
  have hterm : ∀ i ∈ Sᶜ,
      potential u A - potential u' (A + outerProd (v i)) =
        RCLike.re (matrixLog (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *
          ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A))).trace +
        Real.log (1 - RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
          (((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *ᵥ WithLp.ofLp (v i)))) := by
    intro i _
    have hpd_i : ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (A + outerProd (v i))).PosDef :=
      posDef_barrier_sub_add_outerProd hd hA hc hδ hα_le (hnorm.norm_sq i)
    rw [potential_eq_neg_log_det u hpd_u, potential_eq_neg_log_det u' hpd_i, htr_prod]
    have hmdl := det_sub_outerProd hpd_u'.isUnit (v i)
    have hq_real := star_dotProduct_mulVec_self_eq_ofReal_re hpd_u'.inv.isHermitian
      (WithLp.ofLp (v i))
    have hre_det :
        RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (A + outerProd (v i))).det =
        (1 - RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
          (((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *ᵥ WithLp.ofLp (v i)))) *
        RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).det := by
      have hdet_u' := det_eq_ofReal_re_of_isHermitian hpd_u'.isHermitian
      rw [sub_add_eq_sub_sub, hmdl, hq_real, hdet_u']
      have hcast :
          (1 - (RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
            (((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *ᵥ WithLp.ofLp (v i))) : ℂ)) *
          (RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).det : ℂ) =
          (((1 - RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
            (((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *ᵥ WithLp.ofLp (v i)))) *
            RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).det : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast]
      exact Complex.ofReal_re _
    have hdet_i_pos := re_det_pos_of_posDef hpd_i
    have hdet_u'_pos := re_det_pos_of_posDef hpd_u'
    have h1mq_pos : 0 < 1 - RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
        (((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *ᵥ WithLp.ofLp (v i))) := by
      nlinarith
    rw [hre_det, Real.log_mul h1mq_pos.ne' hdet_u'_pos.ne']
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_compl, Fintype.card_fin, hcard]

/-! ### Lemma 3.3 (`lem:aks_bound`) and Rank-One Trace Power Inequality (`eq:trace_ineq`) -/

/-- Rank-one trace power inequality (`eq:trace_ineq`): for any Hermitian positive semidefinite
`X ∈ ℂ^{d × d}`, `v ∈ ℂ^d`, and `k ≥ 1`, `tr((X v v^*)^k) ≤ tr(X^k (v v^*)^k)`. -/
theorem trace_pow_mul_outerProd_le {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : X.PosSemidef) (v : EuclideanSpace ℂ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    RCLike.re ((X * outerProd v) ^ k).trace ≤
      RCLike.re (X ^ k * (outerProd v) ^ k).trace := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  by_cases hv : ‖v‖ = 0
  · have hv0 : v = 0 := norm_eq_zero.mp hv
    have hout0 : outerProd v = 0 := by ext a b; simp [outerProd_apply, hv0]
    simp [hout0]
  · have hα_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero hv
    have hmul_outer : ∀ (M : Matrix (Fin d) (Fin d) ℂ),
        M * outerProd v * (M * outerProd v) =
          (star (WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v)) • (M * outerProd v) := by
      intro M
      ext a b
      simp only [Matrix.mul_apply, outerProd_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
        Matrix.mulVec]
      have hL : ∑ x, (∑ y, M a y * (v y * star (v x))) * ∑ z, M x z * (v z * star (v b)) =
          ∑ x, ∑ z, ∑ y, star (v x) * (M x z * v z) * (M a y * (v y * star (v b))) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        calc
          ∑ y, M a y * (v y * star (v x)) * ∑ z, M x z * (v z * star (v b))
              = ∑ y, ∑ z, M a y * (v y * star (v x)) * (M x z * (v z * star (v b))) :=
                Finset.sum_congr rfl fun y _ ↦ Finset.mul_sum _ _ _
          _ = ∑ z, ∑ y, M a y * (v y * star (v x)) * (M x z * (v z * star (v b))) :=
                Finset.sum_comm
          _ = ∑ z, ∑ y, star (v x) * (M x z * v z) * (M a y * (v y * star (v b))) :=
                Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      have hR : (∑ x, star (v x) * ∑ z, M x z * v z) * ∑ y, M a y * (v y * star (v b)) =
          ∑ x, ∑ z, ∑ y, star (v x) * (M x z * v z) * (M a y * (v y * star (v b))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        conv_lhs => arg 1; rw [Finset.mul_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ Finset.mul_sum _ _ _
      exact hL.trans hR.symm
    have hpow_left : ∀ m : ℕ, (X * outerProd v) ^ (m + 1) =
        (star (WithLp.ofLp v) ⬝ᵥ (X *ᵥ WithLp.ofLp v)) ^ m • (X * outerProd v) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ, ih, Matrix.smul_mul, hmul_outer X, smul_smul, pow_succ]
    have hpow_outer : ∀ m : ℕ, (outerProd v) ^ (m + 1) = ((‖v‖ ^ 2 : ℝ) : ℂ) ^ m • outerProd v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ (outerProd v) (m + 1), ih, Matrix.smul_mul]
          have hsq : outerProd v * outerProd v = ((‖v‖ ^ 2 : ℝ) : ℂ) • outerProd v := by
            have h := hmul_outer 1
            rw [one_mul, Matrix.one_mulVec] at h
            have hdot : star (WithLp.ofLp v) ⬝ᵥ WithLp.ofLp v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
              have h1 : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
                rw [inner_self_eq_norm_sq_to_K]; simp
              rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
              simpa [dotProduct_comm] using h1
            rwa [hdot] at h
          rw [hsq, smul_smul, ← pow_succ]
    have htr_M_outer : ∀ M : Matrix (Fin d) (Fin d) ℂ,
        (M * outerProd v).trace = star (WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v) := by
      intro M
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProd_apply, dotProduct,
        Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hpow_left n, hpow_outer n, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      htr_M_outer X, htr_M_outer (X ^ (n + 1)), smul_eq_mul, smul_eq_mul, ← pow_succ]
    have hqX := star_dotProduct_mulVec_self_eq_ofReal_re hX.isHermitian (WithLp.ofLp v)
    have hXk_herm : (X ^ (n + 1)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hX.isHermitian.eq]
    have hqXk := star_dotProduct_mulVec_self_eq_ofReal_re hXk_herm (WithLp.ofLp v)
    have hre_ofReal : ∀ r : ℝ, RCLike.re (r : ℂ) = r := fun r ↦ Complex.ofReal_re r
    rw [hqX, hqXk, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      hre_ofReal, hre_ofReal]
    -- Expand `X^(n+1)` using spectral diagonalization
    have hX_pow_diag : ∀ m : ℕ, X ^ (m + 1) =
        (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun r : Fin d ↦ ((hX.isHermitian.eigenvalues r ^ (m + 1) : ℝ) : ℂ)) *
        star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
      have hspec : X = (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
          Matrix.diagonal (fun r : Fin d ↦ (hX.isHermitian.eigenvalues r : ℂ)) *
          star (hX.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
        simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using
          hX.isHermitian.spectral_theorem
      intro m
      induction m with
      | zero => simpa using hspec
      | succ m ihm =>
          rw [pow_succ, ihm]
          conv_lhs => arg 2; rw [hspec]
          rw [conj_diagonal_mul_conj_diagonal]
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [pow_succ]
          · simp [hij]
    rw [re_star_dotProduct_mulVec_eq_sum_eigenvalues hX.isHermitian v, hX_pow_diag n,
      re_quadForm_conj_diagonal hX.isHermitian]
    let w : Fin d → ℝ := fun r ↦ ‖⟪hX.isHermitian.eigenvectorBasis r, v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2
    have hw_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w r := fun r _ ↦ by positivity
    have hw_sum : ∑ r : Fin d, w r = 1 := by
      simp only [w, ← Finset.sum_div, hX.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right v]
      exact div_self hα_pos.ne'
    have hjensen := (convexOn_pow (n + 1)).map_sum_le hw_nonneg hw_sum
      (fun r _ ↦ hX.eigenvalues_nonneg r)
    simp only [smul_eq_mul] at hjensen
    have hscale : ∑ r : Fin d, w r * hX.isHermitian.eigenvalues r =
        (∑ r : Fin d, hX.isHermitian.eigenvalues r *
          ‖⟪hX.isHermitian.eigenvectorBasis r, v⟫_ℂ‖ ^ 2) / ‖v‖ ^ 2 := by
      simp only [w, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hrhs_eq : ∑ r : Fin d, w r * (hX.isHermitian.eigenvalues r) ^ (n + 1) =
        (∑ r : Fin d, (hX.isHermitian.eigenvalues r) ^ (n + 1) *
          ‖⟪hX.isHermitian.eigenvectorBasis r, v⟫_ℂ‖ ^ 2) / ‖v‖ ^ 2 := by
      simp only [w, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hscale, hrhs_eq, div_pow, div_le_div_iff₀ (pow_pos hα_pos (n + 1)) hα_pos] at hjensen
    have hcancel : (‖v‖ ^ 2) ^ (n + 1) = (‖v‖ ^ 2) ^ n * ‖v‖ ^ 2 := pow_succ (‖v‖ ^ 2) n
    rw [hcancel] at hjensen
    nlinarith

/-- **Lemma 3.3 (`lem:aks_bound`)**: Universal lower bound on the unpicked-vector logarithmic sum:
`∑_{v ∈ ℬ} log(1 - v^* (û I - A)⁻¹ v) ≥ (1 / α) tr[(I - A) log(I - α (û I - A)⁻¹)]`. -/
theorem sum_log_one_sub_quadForm_ge {d m : ℕ} (hd : 0 < d)
    {v : Fin m → EuclideanSpace ℂ (Fin d)} {α u : ℝ}
    (hiso : IsIsotropicFrame v) (hnorm : HasEqualNormSq v α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / (221 * (d : ℝ)))
    (S : Finset (Fin m)) (hc : 1 / 3 ≤ u - lambdaMax (sumOuter v S)) :
    let A := sumOuter v S
    let u' := u + α / d
    (1 / α) * RCLike.re (((1 : Matrix (Fin d) (Fin d) ℂ) - A) *
      matrixLog ((1 : Matrix (Fin d) (Fin d) ℂ) -
        (α : ℂ) • ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹)).trace ≤
    ∑ i ∈ Sᶜ, Real.log (1 - RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
      (((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *ᵥ WithLp.ofLp (v i)))) := by
  intro A u'
  have hA : A.IsHermitian := isHermitian_sumOuter v S
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hα_small : α ≤ 1 / 221 :=
    hα_le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hδ : 0 ≤ α / d := by positivity
  have hgap : ∀ r : Fin d, 1 / 3 ≤ u' - hA.eigenvalues r := fun r ↦ by
    have := eigenvalues_le_lambdaMax hA r; linarith
  have hpos_den : ∀ r : Fin d, 0 < u' - hA.eigenvalues r := fun r ↦ by linarith [hgap r]
  have hpos_arg : ∀ r : Fin d, 0 < 1 - α / (u' - hA.eigenvalues r) := fun r ↦ by
    have hle : α / (u' - hA.eigenvalues r) ≤ 3 * α := by
      rw [div_le_iff₀ (hpos_den r)]; nlinarith [hgap r]
    linarith
  have hlog_diag :
      matrixLog ((1 : Matrix (Fin d) (Fin d) ℂ) -
        (α : ℂ) • ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹) =
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun r : Fin d ↦ (Real.log (1 - α / (u' - hA.eigenvalues r)) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
    rw [diag_one_sub_alpha_inv hA hpos_den]
    exact matrixLog_conj_diagonal hA.eigenvectorUnitary hpos_arg
  have h1mA_diag : (1 : Matrix (Fin d) (Fin d) ℂ) - A =
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun r : Fin d ↦ ((1 - hA.eigenvalues r : ℝ) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
    simpa using smul_one_sub_eq_conj_diagonal 1 hA
  have htr_rhs : RCLike.re (((1 : Matrix (Fin d) (Fin d) ℂ) - A) *
      matrixLog ((1 : Matrix (Fin d) (Fin d) ℂ) -
        (α : ℂ) • ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹)).trace =
      ∑ r : Fin d, (1 - hA.eigenvalues r) * Real.log (1 - α / (u' - hA.eigenvalues r)) := by
    rw [h1mA_diag, hlog_diag, conj_diagonal_mul_conj_diagonal]
    have hcast : Matrix.diagonal (fun r : Fin d ↦ ((1 - hA.eigenvalues r : ℝ) : ℂ) *
        (Real.log (1 - α / (u' - hA.eigenvalues r)) : ℂ)) =
        Matrix.diagonal (fun r : Fin d ↦ (((1 - hA.eigenvalues r) *
          Real.log (1 - α / (u' - hA.eigenvalues r)) : ℝ) : ℂ)) := by
      congr 1; ext r; push_cast; rfl
    rw [hcast]
    exact re_trace_conj_diagonal hA.eigenvectorUnitary _
  rw [htr_rhs]
  have hquad_i : ∀ i : Fin m,
      RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
        (((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *ᵥ WithLp.ofLp (v i))) =
      ∑ r : Fin d, (u' - hA.eigenvalues r)⁻¹ * ‖⟪hA.eigenvectorBasis r, v i⟫_ℂ‖ ^ 2 := fun i ↦ by
    rw [inv_smul_one_sub_eq_conj_diagonal u' hA hpos_den]
    exact re_quadForm_conj_diagonal hA _ (v i)
  have hjensen_i : ∀ i : Fin m,
      (1 / α) * ∑ r : Fin d, ‖⟪hA.eigenvectorBasis r, v i⟫_ℂ‖ ^ 2 *
        Real.log (1 - α / (u' - hA.eigenvalues r)) ≤
      Real.log (1 - RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
        (((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *ᵥ WithLp.ofLp (v i)))) := by
    intro i
    let w : Fin d → ℝ := fun r ↦ ‖⟪hA.eigenvectorBasis r, v i⟫_ℂ‖ ^ 2 / α
    have hw_nonneg : ∀ r ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w r := fun r _ ↦ by positivity
    have hw_sum : ∑ r : Fin d, w r = 1 := by
      simp only [w, ← Finset.sum_div,
        hA.eigenvectorBasis.sum_sq_norm_inner_right (v i), hnorm.norm_sq i]
      exact div_self hα_pos.ne'
    have hconc := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw_nonneg hw_sum
      (fun r _ ↦ hpos_arg r)
    simp only [smul_eq_mul] at hconc
    have hsum_arg : ∑ r : Fin d, w r * (1 - α / (u' - hA.eigenvalues r)) =
        1 - RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
          (((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *ᵥ WithLp.ofLp (v i))) := by
      rw [hquad_i i]
      have hsplit : ∑ r : Fin d, w r * (1 - α / (u' - hA.eigenvalues r)) =
          (∑ r : Fin d, w r) - ∑ r : Fin d, w r * (α / (u' - hA.eigenvalues r)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hsplit, hw_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [w]
      field_simp [hα_pos.ne', (hpos_den r).ne']
    rw [hsum_arg] at hconc
    have hlhs : (1 / α) * ∑ r : Fin d, ‖⟪hA.eigenvectorBasis r, v i⟫_ℂ‖ ^ 2 *
        Real.log (1 - α / (u' - hA.eigenvalues r)) =
        ∑ r : Fin d, w r * Real.log (1 - α / (u' - hA.eigenvalues r)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by simp only [w]; ring
    rwa [hlhs]
  calc
    (1 / α) * ∑ r : Fin d, (1 - hA.eigenvalues r) * Real.log (1 - α / (u' - hA.eigenvalues r))
        = (1 / α) * ∑ r : Fin d, (∑ i ∈ Sᶜ, ‖⟪hA.eigenvectorBasis r, v i⟫_ℂ‖ ^ 2) *
            Real.log (1 - α / (u' - hA.eigenvalues r)) := by
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          have hq := re_star_dotProduct_sumOuter_mulVec v Sᶜ (hA.eigenvectorBasis r)
          rw [sumOuter_compl_eq_one_sub hiso S] at hq
          have he : ‖hA.eigenvectorBasis r‖ = 1 := hA.eigenvectorBasis.orthonormal.1 r
          have hdot : star (WithLp.ofLp (hA.eigenvectorBasis r)) ⬝ᵥ
              WithLp.ofLp (hA.eigenvectorBasis r) = 1 := by
            have h1 : ⟪hA.eigenvectorBasis r, hA.eigenvectorBasis r⟫_ℂ = 1 := by
              rw [inner_self_eq_norm_sq_to_K, he]; simp
            rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
            simpa [dotProduct_comm] using h1
          have h1mA : RCLike.re (star (WithLp.ofLp (hA.eigenvectorBasis r)) ⬝ᵥ
              (((1 : Matrix (Fin d) (Fin d) ℂ) - A) *ᵥ WithLp.ofLp (hA.eigenvectorBasis r))) =
              1 - hA.eigenvalues r := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hdot, map_sub]
            have hre1 : RCLike.re (1 : ℂ) = 1 := Complex.one_re
            rw [hre1, ← hA.eigenvalues_eq r]
          rw [← hq, h1mA]
    _ = ∑ i ∈ Sᶜ, (1 / α) * ∑ r : Fin d, ‖⟪hA.eigenvectorBasis r, v i⟫_ℂ‖ ^ 2 *
          Real.log (1 - α / (u' - hA.eigenvalues r)) := by
          rw [Finset.mul_sum]
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
    _ ≤ ∑ i ∈ Sᶜ, Real.log (1 - RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
          (((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *ᵥ WithLp.ofLp (v i)))) :=
          Finset.sum_le_sum fun i _ ↦ hjensen_i i

/-! ### Lemma 3.5 (`lem:i_minus_a_term`) -/

/-- **Lemma 3.5 (`lem:i_minus_a_term`)**: Combining Lemmas 3.2, 3.3, and 3.4 (Chebyshev's sum
inequality) to replace `(I - A)` by the scalar `(m - j) / m`. -/
theorem potential_drop_sum_ge {d m : ℕ} (hd : 0 < d)
    {v : Fin m → EuclideanSpace ℂ (Fin d)} {α u : ℝ}
    (hiso : IsIsotropicFrame v) (hnorm : HasEqualNormSq v α)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / (221 * (d : ℝ)))
    {S : Finset (Fin m)} {j : ℕ} (hcard : S.card = j) (hjm : j ≤ m)
    (hc : 1 / 3 ≤ u - lambdaMax (sumOuter v S)) :
    let A := sumOuter v S
    let u' := u + α / d
    ((m - j : ℕ) : ℝ) *
        RCLike.re (matrixLog (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *
          ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A))).trace +
      (1 / α) * (((m - j : ℕ) : ℝ) / m) *
        RCLike.re (matrixLog ((1 : Matrix (Fin d) (Fin d) ℂ) -
          (α : ℂ) • ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹)).trace ≤
    ∑ i ∈ Sᶜ, (potential u A - potential u' (A + outerProd (v i))) := by
  intro A u'
  have hA : A.IsHermitian := isHermitian_sumOuter v S
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmd : (m : ℝ) * α = d := card_mul_normSq_eq_dim hiso hnorm
  have hm_pos : (0 : ℝ) < m := by nlinarith
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hα_small : α ≤ 1 / 221 :=
    hα_le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hδ : 0 ≤ α / d := by positivity
  have hgap : ∀ r : Fin d, 1 / 3 ≤ u' - hA.eigenvalues r := fun r ↦ by
    have := eigenvalues_le_lambdaMax hA r; linarith
  have hpos_den : ∀ r : Fin d, 0 < u' - hA.eigenvalues r := fun r ↦ by linarith [hgap r]
  have hpos_arg : ∀ r : Fin d, 0 < 1 - α / (u' - hA.eigenvalues r) := fun r ↦ by
    have hle : α / (u' - hA.eigenvalues r) ≤ 3 * α := by
      rw [div_le_iff₀ (hpos_den r)]; nlinarith [hgap r]
    linarith
  have hdrop := potential_drop_sum_eq hd hnorm hα_pos hα_le hcard hc
  have haks := sum_log_one_sub_quadForm_ge hd hiso hnorm hα_pos hα_le S hc
  dsimp only at hdrop haks
  have hlog_diag :
      matrixLog ((1 : Matrix (Fin d) (Fin d) ℂ) -
        (α : ℂ) • ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹) =
      (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun r : Fin d ↦ (Real.log (1 - α / (u' - hA.eigenvalues r)) : ℂ)) *
      star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
    rw [diag_one_sub_alpha_inv hA hpos_den]
    exact matrixLog_conj_diagonal hA.eigenvectorUnitary hpos_arg
  have htr_log : RCLike.re (matrixLog ((1 : Matrix (Fin d) (Fin d) ℂ) -
      (α : ℂ) • ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹)).trace =
      ∑ r : Fin d, Real.log (1 - α / (u' - hA.eigenvalues r)) := by
    rw [hlog_diag]
    exact re_trace_conj_diagonal hA.eigenvectorUnitary _
  have htr_prod_log : RCLike.re (((1 : Matrix (Fin d) (Fin d) ℂ) - A) *
      matrixLog ((1 : Matrix (Fin d) (Fin d) ℂ) -
        (α : ℂ) • ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹)).trace =
      ∑ r : Fin d, (1 - hA.eigenvalues r) * Real.log (1 - α / (u' - hA.eigenvalues r)) := by
    have h1mA : (1 : Matrix (Fin d) (Fin d) ℂ) - A =
        (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun r : Fin d ↦ ((1 - hA.eigenvalues r : ℝ) : ℂ)) *
        star (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) := by
      simpa using smul_one_sub_eq_conj_diagonal 1 hA
    rw [h1mA, hlog_diag, conj_diagonal_mul_conj_diagonal]
    have hcast : Matrix.diagonal (fun r : Fin d ↦ ((1 - hA.eigenvalues r : ℝ) : ℂ) *
        (Real.log (1 - α / (u' - hA.eigenvalues r)) : ℂ)) =
        Matrix.diagonal (fun r : Fin d ↦ (((1 - hA.eigenvalues r) *
          Real.log (1 - α / (u' - hA.eigenvalues r)) : ℝ) : ℂ)) := by
      congr 1; ext r; push_cast; rfl
    rw [hcast]
    exact re_trace_conj_diagonal hA.eigenvectorUnitary _
  have hg_anti : AntitoneOn (fun x : ℝ ↦ 1 - x) (Set.Iio (u' - α)) :=
    fun _ _ _ _ hxy ↦ by linarith
  have hf_anti : AntitoneOn (fun x : ℝ ↦ Real.log (1 - α / (u' - x))) (Set.Iio (u' - α)) := by
    intro x hx y hy hxy
    have hux : α < u' - x := by linarith [Set.mem_Iio.mp hx]
    have huy : α < u' - y := by linarith [Set.mem_Iio.mp hy]
    have hpos_y : 0 < 1 - α / (u' - y) := by
      have : α / (u' - y) < 1 := (div_lt_one (by linarith)).mpr huy; linarith
    have hdiv_le : α / (u' - x) ≤ α / (u' - y) :=
      div_le_div_of_nonneg_left hα_pos.le (by linarith) (by linarith)
    exact Real.log_le_log hpos_y (by linarith)
  have hmem_I : ∀ r : Fin d, hA.eigenvalues r ∈ Set.Iio (u' - α) := fun r ↦ by
    rw [Set.mem_Iio]; linarith [hgap r, hα_small]
  have hcheb := chebyshev_sum_ineq_antitoneOn_fin hd hf_anti hg_anti hmem_I
  have hsum_1mA : (1 / (d : ℝ)) * ∑ r : Fin d, (1 - hA.eigenvalues r) =
      ((m - j : ℕ) : ℝ) / m := by
    have htrA : ∑ r : Fin d, hA.eigenvalues r = (j : ℝ) * α := by
      rw [← re_trace_eq_sum_eigenvalues hA, trace_sumOuter]
      have hcongr : ∑ i ∈ S, (‖v i‖ ^ 2 : ℂ) = ∑ _i ∈ S, (α : ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Complex.ofReal_pow, hnorm.norm_sq i]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      exact Complex.ofReal_re _
    have hsub : ∑ r : Fin d, (1 - hA.eigenvalues r) = (d : ℝ) - (j : ℝ) * α := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, htrA]
    rw [hsub, Nat.cast_sub hjm]
    field_simp [hd_pos.ne', hm_pos.ne']
    nlinarith [hmd]
  rw [hsum_1mA] at hcheb
  rw [htr_prod_log] at haks
  rw [htr_log]
  have hmul_cheb : (1 / α) * (((m - j : ℕ) : ℝ) / m) *
      ∑ r : Fin d, Real.log (1 - α / (u' - hA.eigenvalues r)) ≤
      (1 / α) * ∑ r : Fin d, (1 - hA.eigenvalues r) *
        Real.log (1 - α / (u' - hA.eigenvalues r)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcheb (by positivity)
  linarith

/-! ### Lemma 3.1 (`lem:gap_bound`) and Proof of Theorem 1 via Algorithm 1 -/

private theorem alg1_step_avg_drop_ge {d m j : ℕ} (hd : 0 < d) (hjm : j < m)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA_herm : A.IsHermitian) {u α avgDrop : ℝ}
    (hmd : (m : ℝ) * α = d) (hα_pos : 0 < α) (hα_small : α ≤ 1 / 221)
    (hc_j : 1 / 3 ≤ u - lambdaMax A)
    (hdrop_ge :
      ((m - j : ℕ) : ℝ) *
          (∑ r : Fin d, Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r))) +
        (1 / α) * (((m - j : ℕ) : ℝ) / m) *
          (∑ r : Fin d, Real.log (1 - α / (u + α / d - hA_herm.eigenvalues r))) ≤
        ((m - j : ℕ) : ℝ) * avgDrop) :
    -18 * α ^ 2 ≤ avgDrop := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ : 0 ≤ α / d := by positivity
  have hgap : ∀ r : Fin d, 1 / 3 ≤ u - hA_herm.eigenvalues r := fun r ↦ by
    have := eigenvalues_le_lambdaMax hA_herm r; linarith
  have hpos_u : ∀ r : Fin d, 0 < u - hA_herm.eigenvalues r := fun r ↦ by linarith [hgap r]
  have hpos_u' : ∀ r : Fin d, 0 < u + α / d - hA_herm.eigenvalues r := fun r ↦ by
    linarith [hgap r, hδ]
  have hc_pos : 0 < u - lambdaMax A := by linarith
  have hc_sq : (1 / 9 : ℝ) ≤ (u - lambdaMax A) ^ 2 := by nlinarith
  have hterm_ge : ∀ r : Fin d,
      Real.log (1 - α ^ 2 / (u - lambdaMax A) ^ 2) ≤
      (d : ℝ) * Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r)) +
        Real.log (1 - α / (u + α / d - hA_herm.eigenvalues r)) := by
    intro r
    have hpu : 0 < u - hA_herm.eigenvalues r := hpos_u r
    have h1pos : 0 < 1 + α / (u - hA_herm.eigenvalues r) := by positivity
    have hbern : 1 + α / (u - hA_herm.eigenvalues r) ≤
        (1 + (α / d) / (u - hA_herm.eigenvalues r)) ^ d := by
      have h := one_add_mul_le_pow (a := (α / d) / (u - hA_herm.eigenvalues r))
        (by linarith [div_nonneg hδ hpu.le]) d
      have heq : (d : ℝ) * ((α / d) / (u - hA_herm.eigenvalues r)) =
          α / (u - hA_herm.eigenvalues r) := by field_simp [hd_pos.ne', hpu.ne']
      linarith
    have hlog1 : Real.log (1 + α / (u - hA_herm.eigenvalues r)) ≤
        (d : ℝ) * Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r)) := by
      rw [← Real.log_pow]
      exact Real.log_le_log h1pos hbern
    have hpos_u_arg : 0 < 1 - α / (u - hA_herm.eigenvalues r) := by
      have hle : α / (u - hA_herm.eigenvalues r) ≤ 3 * α := by
        rw [div_le_iff₀ hpu]; nlinarith [hgap r]
      linarith
    have hlog2 : Real.log (1 - α / (u - hA_herm.eigenvalues r)) ≤
        Real.log (1 - α / (u + α / d - hA_herm.eigenvalues r)) := by
      apply Real.log_le_log hpos_u_arg
      have hle : α / (u + α / d - hA_herm.eigenvalues r) ≤ α / (u - hA_herm.eigenvalues r) :=
        div_le_div_of_nonneg_left hα_pos.le hpu (by linarith [hδ])
      linarith
    have hprod_log : Real.log (1 + α / (u - hA_herm.eigenvalues r)) +
        Real.log (1 - α / (u - hA_herm.eigenvalues r)) =
        Real.log (1 - α ^ 2 / (u - hA_herm.eigenvalues r) ^ 2) := by
      rw [← Real.log_mul h1pos.ne' hpos_u_arg.ne']
      congr 1; field_simp [hpu.ne']; ring
    have hmono_c : Real.log (1 - α ^ 2 / (u - lambdaMax A) ^ 2) ≤
        Real.log (1 - α ^ 2 / (u - hA_herm.eigenvalues r) ^ 2) := by
      have hpos_c : 0 < 1 - α ^ 2 / (u - lambdaMax A) ^ 2 := by
        have hle : α ^ 2 / (u - lambdaMax A) ^ 2 ≤ 9 * α ^ 2 := by
          rw [div_le_iff₀ (sq_pos_of_pos hc_pos)]; nlinarith [sq_nonneg α, hc_sq]
        nlinarith
      apply Real.log_le_log hpos_c
      have hle : u - lambdaMax A ≤ u - hA_herm.eigenvalues r := by
        linarith [eigenvalues_le_lambdaMax hA_herm r]
      have hsq_le : (u - lambdaMax A) ^ 2 ≤ (u - hA_herm.eigenvalues r) ^ 2 :=
        sq_le_sq' (by linarith) hle
      have hdiv : α ^ 2 / (u - hA_herm.eigenvalues r) ^ 2 ≤ α ^ 2 / (u - lambdaMax A) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg α) (sq_pos_of_pos hc_pos) hsq_le
      linarith
    linarith
  have hsum_terms : (d : ℝ) * Real.log (1 - α ^ 2 / (u - lambdaMax A) ^ 2) ≤
      (d : ℝ) * (∑ r : Fin d, Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r))) +
        ∑ r : Fin d, Real.log (1 - α / (u + α / d - hA_herm.eigenvalues r)) := by
    calc
      (d : ℝ) * Real.log (1 - α ^ 2 / (u - lambdaMax A) ^ 2)
          = ∑ _r : Fin d, Real.log (1 - α ^ 2 / (u - lambdaMax A) ^ 2) := by simp
      _ ≤ ∑ r : Fin d, ((d : ℝ) * Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r)) +
            Real.log (1 - α / (u + α / d - hA_herm.eigenvalues r))) :=
            Finset.sum_le_sum fun r _ ↦ hterm_ge r
      _ = (d : ℝ) * (∑ r : Fin d, Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r))) +
            ∑ r : Fin d, Real.log (1 - α / (u + α / d - hA_herm.eigenvalues r)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hscalar_step : -18 * α ^ 2 ≤ Real.log (1 - α ^ 2 / (u - lambdaMax A) ^ 2) := by
    set y : ℝ := α ^ 2 / (u - lambdaMax A) ^ 2
    have hy_nonneg : 0 ≤ y := by positivity
    have hy_le : y ≤ 9 * α ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hc_pos)]; nlinarith [sq_nonneg α, hc_sq]
    have hy_half : y ≤ 1 / 2 := by nlinarith
    have hlog_y := neg_div_one_sub_le_log_one_sub (by linarith : y < 1)
    have h2y : -2 * y ≤ -y / (1 - y) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hdiv_drop :
      (∑ r : Fin d, Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r))) +
        (1 / (d : ℝ)) * (∑ r : Fin d, Real.log (1 - α / (u + α / d - hA_herm.eigenvalues r))) ≤
      avgDrop := by
    set S1 := ∑ r : Fin d, Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r))
    set S2 := ∑ r : Fin d, Real.log (1 - α / (u + α / d - hA_herm.eigenvalues r))
    have h1 := mul_le_mul_of_nonneg_left hdrop_ge (one_div_nonneg.mpr hmj_pos.le)
    have hlhs_eq :
        (1 / ((m - j : ℕ) : ℝ)) *
          (((m - j : ℕ) : ℝ) * S1 + 1 / α * (((m - j : ℕ) : ℝ) / (m : ℝ)) * S2) =
        S1 + (1 / (d : ℝ)) * S2 := by
      have hc : (1 / ((m - j : ℕ) : ℝ)) * (1 / α * (((m - j : ℕ) : ℝ) / (m : ℝ))) =
          1 / (d : ℝ) := by
        rw [← hmd]; field_simp [hmj_pos.ne', hα_pos.ne', hm_pos.ne']
      calc
        (1 / ((m - j : ℕ) : ℝ)) *
            (((m - j : ℕ) : ℝ) * S1 + 1 / α * (((m - j : ℕ) : ℝ) / (m : ℝ)) * S2)
            = ((1 / ((m - j : ℕ) : ℝ)) * ((m - j : ℕ) : ℝ)) * S1 +
              ((1 / ((m - j : ℕ) : ℝ)) * (1 / α * (((m - j : ℕ) : ℝ) / (m : ℝ)))) * S2 := by ring
        _ = S1 + (1 / (d : ℝ)) * S2 := by rw [one_div_mul_cancel hmj_pos.ne', one_mul, hc]
    have hrhs_eq : (1 / ((m - j : ℕ) : ℝ)) * (((m - j : ℕ) : ℝ) * avgDrop) = avgDrop := by
      field_simp [hmj_pos.ne']
    linarith
  have havg_from_sum : Real.log (1 - α ^ 2 / (u - lambdaMax A) ^ 2) ≤
      (∑ r : Fin d, Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r))) +
        (1 / (d : ℝ)) * (∑ r : Fin d, Real.log (1 - α / (u + α / d - hA_herm.eigenvalues r))) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_terms (one_div_nonneg.mpr hd_pos.le)
    have h2 : (1 / (d : ℝ)) * ((d : ℝ) * Real.log (1 - α ^ 2 / (u - lambdaMax A) ^ 2)) =
        Real.log (1 - α ^ 2 / (u - lambdaMax A) ^ 2) := by field_simp [hd_pos.ne']
    have h3 : (1 / (d : ℝ)) * ((d : ℝ) *
        (∑ r : Fin d, Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r))) +
        ∑ r : Fin d, Real.log (1 - α / (u + α / d - hA_herm.eigenvalues r))) =
        (∑ r : Fin d, Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r))) +
        (1 / (d : ℝ)) * (∑ r : Fin d, Real.log (1 - α / (u + α / d - hA_herm.eigenvalues r))) := by
      field_simp [hd_pos.ne']
    linarith
  linarith

private theorem alg1_step_cond_and_gap {d m j : ℕ} (hd : 0 < d) (hj_succ : j + 1 ≤ m / 2)
    {A1 : Matrix (Fin d) (Fin d) ℂ} (hA1_herm : A1.IsHermitian) {u' α : ℝ}
    (hmd : (m : ℝ) * α = d) (hα_le : α ≤ 1 / (221 * (d : ℝ)))
    (hpd_A1 : ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A1).PosDef)
    (htr_j1 : RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A1).trace = (d : ℝ) / 2)
    (hdet_j1 : Real.exp (-18 * ((j + 1 : ℕ) : ℝ) * α ^ 2) * (1 / 2 : ℝ) ^ d ≤
      RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A1).det) :
    1 / 3 ≤ u' - lambdaMax A1 ∧
    condNumber ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A1) ≤ 3 / 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set M1 : Matrix (Fin d) (Fin d) ℂ := (u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A1
  have hnorm_det_ge : (24 : ℝ) / 25 ≤ ((d : ℝ) / RCLike.re M1.trace) ^ d * RCLike.re M1.det := by
    rw [htr_j1]
    have h2d : ((d : ℝ) / ((d : ℝ) / 2)) ^ d = (2 : ℝ) ^ d := by
      congr 1; field_simp [hd_pos.ne']
    rw [h2d]
    have hexp_ge : (24 : ℝ) / 25 ≤ Real.exp (-18 * ((j + 1 : ℕ) : ℝ) * α ^ 2) := by
      have hj_bound : (2 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        have : 2 * (j + 1) ≤ m := by omega
        exact_mod_cast this
      have hexp_arg : -(9 : ℝ) / 221 ≤ -18 * ((j + 1 : ℕ) : ℝ) * α ^ 2 := by
        have h1 : 18 * ((j + 1 : ℕ) : ℝ) * α ^ 2 ≤ 9 * (m : ℝ) * α ^ 2 := by
          nlinarith [sq_nonneg α]
        have h2 : 9 * (m : ℝ) * α ^ 2 = 9 * (d : ℝ) * α := by
          calc
            9 * (m : ℝ) * α ^ 2 = 9 * ((m : ℝ) * α) * α := by ring
            _ = 9 * (d : ℝ) * α := by rw [hmd]
        have h3 : 9 * (d : ℝ) * α ≤ 9 / 221 := by
          have := mul_le_mul_of_nonneg_left hα_le (show (0 : ℝ) ≤ 9 * d by positivity)
          have hrhs : 9 * (d : ℝ) * (1 / (221 * (d : ℝ))) = 9 / 221 := by
            field_simp [hd_pos.ne']
          linarith
        linarith
      exact exp_neg_nine_div_221_ge.trans (Real.exp_le_exp.mpr hexp_arg)
    have hcancel : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
    calc
      (24 : ℝ) / 25 ≤ Real.exp (-18 * ((j + 1 : ℕ) : ℝ) * α ^ 2) := hexp_ge
      _ = (2 : ℝ) ^ d * (Real.exp (-18 * ((j + 1 : ℕ) : ℝ) * α ^ 2) * (1 / 2 : ℝ) ^ d) := by
          calc
            Real.exp (-18 * ((j + 1 : ℕ) : ℝ) * α ^ 2)
                = ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) *
                    Real.exp (-18 * ((j + 1 : ℕ) : ℝ) * α ^ 2) := by rw [hcancel, one_mul]
            _ = (2 : ℝ) ^ d *
                  (Real.exp (-18 * ((j + 1 : ℕ) : ℝ) * α ^ 2) * (1 / 2 : ℝ) ^ d) := by ring
      _ ≤ (2 : ℝ) ^ d * RCLike.re M1.det := mul_le_mul_of_nonneg_left hdet_j1 (by positivity)
  have hκ_mv := condNumber_le_merikoski_virtanen hd hpd_A1
  set x1 : ℝ := Real.sqrt (1 - ((d : ℝ) / RCLike.re M1.trace) ^ d * RCLike.re M1.det)
  have hx1_le : x1 ≤ 1 / 5 := by
    have h1 : 1 - ((d : ℝ) / RCLike.re M1.trace) ^ d * RCLike.re M1.det ≤ (1 / 5 : ℝ) ^ 2 := by
      linarith
    have hsq := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 5)] at hsq
  have hκ_le : condNumber M1 ≤ 3 / 2 := by
    have hfrac : (1 + x1) / (1 - x1) ≤ 3 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    exact hκ_mv.trans hfrac
  have hmax_M1 : 1 / 2 ≤ lambdaMax M1 := by
    have h := re_trace_div_le_lambdaMax hd hpd_A1.isHermitian
    rw [htr_j1] at h
    have hhalf : ((d : ℝ) / 2) / d = 1 / 2 := by field_simp [hd_pos.ne']
    linarith
  have hmin_M1 : 1 / 3 ≤ lambdaMin M1 := by
    have hmin_pos := lambdaMin_pos_of_posDef hd hpd_A1
    have hκ' := hκ_le
    rw [condNumber_eq, div_le_iff₀ hmin_pos] at hκ'
    linarith
  have hc_j1 : 1 / 3 ≤ u' - lambdaMax A1 := by
    rwa [lambdaMin_smul_one_sub hd u' hA1_herm] at hmin_M1
  exact ⟨hc_j1, hκ_le⟩

private theorem alg1_inductive_bound {d m : ℕ} (hd : 0 < d)
    {v : Fin m → EuclideanSpace ℂ (Fin d)} {α : ℝ}
    (hiso : IsIsotropicFrame v) (hnorm : HasEqualNormSq v α)
    (hm_dense : 221 * d ^ 2 ≤ m) :
    ∀ j ≤ m / 2,
      let st := alg1State v α j
      let M := (st.barrier : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - st.mat
      1 / 3 ≤ st.barrier - lambdaMax st.mat ∧
      condNumber M ≤ 3 / 2 ∧
      Real.exp (-18 * (j : ℝ) * α ^ 2) * (1 / 2 : ℝ) ^ d ≤ RCLike.re M.det := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_ge : (221 * (d : ℝ) ^ 2) ≤ (m : ℝ) := by exact_mod_cast hm_dense
  have hm_pos : (0 : ℝ) < m := by nlinarith
  have hmd : (m : ℝ) * α = d := card_mul_normSq_eq_dim hiso hnorm
  have hα_pos : 0 < α := by nlinarith
  have hα_le : α ≤ 1 / (221 * (d : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [hmd, hm_ge]
  have hd_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hα_small : α ≤ 1 / 221 :=
    hα_le.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  intro j
  induction j with
  | zero =>
      intro _
      have hst : alg1State v α 0 = alg1Init d m := rfl
      simp only [hst, alg1Init]
      have hM : (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - 0) =
          Matrix.diagonal (fun _ : Fin d ↦ ((1 / 2 : ℝ) : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      have h0_herm : (0 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := Matrix.isHermitian_zero
      have hmax0 : lambdaMax (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
        obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMax hd h0_herm
        rw [← hi, h0_herm.eigenvalues_eq i]; simp
      have hmin0 : lambdaMin (0 : Matrix (Fin d) (Fin d) ℂ) = 0 := by
        obtain ⟨i, hi⟩ := exists_eigenvalue_eq_lambdaMin hd h0_herm
        rw [← hi, h0_herm.eigenvalues_eq i]; simp
      have hmaxM : lambdaMax (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - 0) = 1 / 2 := by
        rw [lambdaMax_smul_one_sub hd (1 / 2) h0_herm, hmin0, sub_zero]
      have hminM : lambdaMin (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - 0) = 1 / 2 := by
        rw [lambdaMin_smul_one_sub hd (1 / 2) h0_herm, hmax0, sub_zero]
      have hdetM : RCLike.re (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - 0).det =
          (1 / 2 : ℝ) ^ d := by
        rw [hM, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Complex.ofReal_pow]
        exact Complex.ofReal_re _
      refine ⟨by linarith, ?_, ?_⟩
      · rw [condNumber_eq, hmaxM, hminM]; norm_num
      · rw [hdetM]; simp
  | succ j ih =>
      intro hj_succ
      have hj_le_half : j ≤ m / 2 := Nat.le_of_succ_le hj_succ
      have hj_lt_m : j < m := by omega
      have hjm : j ≤ m := hj_lt_m.le
      have hj1_le_m : j + 1 ≤ m := by omega
      obtain ⟨hc_j, _, hdet_j⟩ := ih hj_le_half
      have hinv_j := alg1Inv_run v (α / d) hjm
      obtain ⟨hinv_j1, iStar, hiStar_mem, _, hmat_j1, hgreedy⟩ :=
        alg1Inv_step v (α / d) hj_lt_m hinv_j
      set st := alg1State v α j
      set st1 := alg1State v α (j + 1)
      set S := st.picked
      set A := st.mat
      set A1 := st1.mat
      set u := st.barrier
      set u' := u + α / d
      have hA_eq : A = sumOuter v S := hinv_j.mat_eq
      have hA_herm : A.IsHermitian := hA_eq ▸ isHermitian_sumOuter v S
      have hA1_eq : A1 = A + outerProd (v iStar) := hmat_j1
      have hA1_herm : A1.IsHermitian := hA1_eq ▸ hA_herm.add (isHermitian_outerProd (v iStar))
      have hu'_eq : st1.barrier = u' := by
        have h1 := hinv_j1.barrier_eq
        have h0 := hinv_j.barrier_eq
        change st1.barrier = 1 / 2 + ((j + 1 : ℕ) : ℝ) * (α / d) at h1
        change u = 1 / 2 + (j : ℝ) * (α / d) at h0
        push_cast at h1; linarith
      have hδ : 0 ≤ α / d := by positivity
      -- Step 1: Lower bound average potential drop via Lemma 3.5
      have hdrop_ge := potential_drop_sum_ge hd hiso hnorm hα_pos hα_le hinv_j.card_picked hjm
        (hA_eq ▸ hc_j)
      dsimp only at hdrop_ge
      change ((m - j : ℕ) : ℝ) *
          RCLike.re (matrixLog (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sumOuter v S)⁻¹ *
            ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sumOuter v S))).trace +
        (1 / α) * (((m - j : ℕ) : ℝ) / m) *
          RCLike.re (matrixLog ((1 : Matrix (Fin d) (Fin d) ℂ) -
            (α : ℂ) • ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - sumOuter v S)⁻¹)).trace ≤
        ∑ i ∈ Sᶜ, (potential u (sumOuter v S) - potential u' (sumOuter v S + outerProd (v i)))
        at hdrop_ge
      rw [← hA_eq] at hdrop_ge
      have hgap : ∀ r : Fin d, 1 / 3 ≤ u - hA_herm.eigenvalues r := fun r ↦ by
        have := eigenvalues_le_lambdaMax hA_herm r; linarith
      have hpos_u : ∀ r : Fin d, 0 < u - hA_herm.eigenvalues r := fun r ↦ by linarith [hgap r]
      have hpos_u' : ∀ r : Fin d, 0 < u' - hA_herm.eigenvalues r := fun r ↦ by
        linarith [hgap r, hδ]
      have hpos_arg : ∀ r : Fin d, 0 < 1 - α / (u' - hA_herm.eigenvalues r) := fun r ↦ by
        have hle : α / (u' - hA_herm.eigenvalues r) ≤ 3 * α := by
          rw [div_le_iff₀ (hpos_u' r)]; nlinarith [hgap r, hδ]
        linarith
      have htr1 : RCLike.re (matrixLog (((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹ *
          ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A))).trace =
          ∑ r : Fin d, Real.log (1 + (α / d) / (u - hA_herm.eigenvalues r)) := by
        have hpd_u : ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).PosDef := by
          apply posDef_of_lambdaMin_pos (isHermitian_smul_one_sub u hA_herm)
          rw [lambdaMin_smul_one_sub hd u hA_herm]; linarith
        have hpd_u' : ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).PosDef := by
          apply posDef_of_lambdaMin_pos (isHermitian_smul_one_sub u' hA_herm)
          rw [lambdaMin_smul_one_sub hd u' hA_herm]; linarith
        rw [trace_matrixLog_mul hpd_u.inv hpd_u', matrixLog_inv hpd_u, Matrix.trace_neg, map_add,
          map_neg, re_trace_matrixLog_eq_log_det hpd_u, re_trace_matrixLog_eq_log_det hpd_u',
          smul_one_sub_eq_conj_diagonal u hA_herm, smul_one_sub_eq_conj_diagonal u' hA_herm,
          re_det_conj_diagonal, re_det_conj_diagonal,
          Real.log_prod (fun r _ ↦ (hpos_u r).ne'), Real.log_prod (fun r _ ↦ (hpos_u' r).ne'),
          neg_add_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Real.log_div (hpos_u' r).ne' (hpos_u r).ne']
        congr 1; simp only [u']; field_simp [(hpos_u r).ne']; ring
      have htr2 : RCLike.re (matrixLog ((1 : Matrix (Fin d) (Fin d) ℂ) -
          (α : ℂ) • ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A)⁻¹)).trace =
          ∑ r : Fin d, Real.log (1 - α / (u' - hA_herm.eigenvalues r)) := by
        rw [diag_one_sub_alpha_inv hA_herm hpos_u',
          matrixLog_conj_diagonal hA_herm.eigenvectorUnitary hpos_arg]
        exact re_trace_conj_diagonal hA_herm.eigenvectorUnitary _
      -- Step 2: Eigenvalue-wise lower bound `-18 α^2` on the average potential drop
      have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have havg_ge : -18 * α ^ 2 ≤
          (1 / ((m - j : ℕ) : ℝ)) *
            ∑ i ∈ Sᶜ, (potential u A - potential u' (A + outerProd (v i))) := by
        rw [htr1, htr2] at hdrop_ge
        refine alg1_step_avg_drop_ge hd hj_lt_m hA_herm hmd hα_pos hα_small hc_j ?_
        have hrhs : ((m - j : ℕ) : ℝ) *
            ((1 / ((m - j : ℕ) : ℝ)) *
              ∑ i ∈ Sᶜ, (potential u A - potential u' (A + outerProd (v i)))) =
            ∑ i ∈ Sᶜ, (potential u A - potential u' (A + outerProd (v i))) := by
          field_simp [hmj_pos.ne']
        rw [hrhs]
        exact hdrop_ge
      -- Step 3: Greedy choice achieves at least the average potential drop
      have hpd_u : ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).PosDef := by
        apply posDef_of_lambdaMin_pos (isHermitian_smul_one_sub u hA_herm)
        rw [lambdaMin_smul_one_sub hd u hA_herm]; linarith
      have hpd_A1 : ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A1).PosDef := by
        rw [hA1_eq]
        exact posDef_barrier_sub_add_outerProd hd hA_herm hc_j hδ hα_le (hnorm.norm_sq iStar)
      have hgreedy_pot : ∀ i ∈ Sᶜ,
          potential u A - potential u' (A + outerProd (v i)) ≤
          potential u A - potential u' A1 := by
        intro i hi
        have hpd_i : ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - (A + outerProd (v i))).PosDef :=
          posDef_barrier_sub_add_outerProd hd hA_herm hc_j hδ hα_le (hnorm.norm_sq i)
        rw [potential_eq_neg_log_det u' hpd_i, potential_eq_neg_log_det u' hpd_A1]
        have hdet_le := hgreedy i hi
        change RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A - outerProd (v i)).det ≤
          RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A1).det at hdet_le
        rw [← sub_add_eq_sub_sub] at hdet_le
        have hlog_le := Real.log_le_log (re_det_pos_of_posDef hpd_i) hdet_le
        linarith
      have hchosen_ge : -18 * α ^ 2 ≤ potential u A - potential u' A1 := by
        have hcard_compl : Sᶜ.card = m - j := by
          rw [Finset.card_compl, Fintype.card_fin]
          exact congrArg (m - ·) hinv_j.card_picked
        have hsum_le : ∑ i ∈ Sᶜ, (potential u A - potential u' (A + outerProd (v i))) ≤
            ((m - j : ℕ) : ℝ) * (potential u A - potential u' A1) := by
          calc
            ∑ i ∈ Sᶜ, (potential u A - potential u' (A + outerProd (v i)))
                ≤ ∑ _i ∈ Sᶜ, (potential u A - potential u' A1) := Finset.sum_le_sum hgreedy_pot
            _ = ((m - j : ℕ) : ℝ) * (potential u A - potential u' A1) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hcard_compl]
        have h1 := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hmj_pos.le)
        have h2 : (1 / ((m - j : ℕ) : ℝ)) *
            (((m - j : ℕ) : ℝ) * (potential u A - potential u' A1)) =
            potential u A - potential u' A1 := by field_simp [hmj_pos.ne']
        linarith
      -- Step 4: Exponentiate to get `eq:det` and apply Lemma 2.6
      have hdet_step :
          Real.exp (-18 * α ^ 2) * RCLike.re ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).det ≤
          RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A1).det := by
        rw [potential_eq_neg_log_det u hpd_u, potential_eq_neg_log_det u' hpd_A1] at hchosen_ge
        have hlog_step :
            Real.log (Real.exp (-18 * α ^ 2) *
              RCLike.re ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).det) ≤
            Real.log (RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A1).det) := by
          rw [Real.log_mul (Real.exp_pos _).ne' (re_det_pos_of_posDef hpd_u).ne', Real.log_exp]
          linarith
        exact (Real.log_le_log_iff
          (mul_pos (Real.exp_pos _) (re_det_pos_of_posDef hpd_u))
          (re_det_pos_of_posDef hpd_A1)).mp hlog_step
      have hdet_j1 :
          Real.exp (-18 * ((j + 1 : ℕ) : ℝ) * α ^ 2) * (1 / 2 : ℝ) ^ d ≤
          RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A1).det := by
        have hexp_split :
            Real.exp (-18 * ((j + 1 : ℕ) : ℝ) * α ^ 2) =
            Real.exp (-18 * α ^ 2) * Real.exp (-18 * (j : ℝ) * α ^ 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hexp_split, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hdet_j (Real.exp_pos _).le).trans hdet_step
      have htr_j1 : RCLike.re ((u' : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A1).trace =
          (d : ℝ) / 2 := by
        rw [← hu'_eq]; exact alg1_trace_invariant hd hnorm hj1_le_m
      obtain ⟨hc_j1, hκ_le⟩ :=
        alg1_step_cond_and_gap hd hj_succ hA1_herm hmd hα_le hpd_A1 htr_j1 hdet_j1
      refine ⟨?_, ?_, ?_⟩
      · simpa [st1, hu'_eq] using hc_j1
      · simpa [st1, hu'_eq] using hκ_le
      · simpa [st1, hu'_eq] using hdet_j1

/-- **Lemma 3.1 (`lem:gap_bound`)**: In every iteration `0 ≤ j ≤ m / 2` of Algorithm 1,
`c_j = u_j - λ_max(A_j) ≥ 1 / 3` and `κ(u_j I - A_j) ≤ 3 / 2`. -/
theorem alg1_gap_and_cond_bound {d m : ℕ} (hd : 0 < d)
    {v : Fin m → EuclideanSpace ℂ (Fin d)} {α : ℝ}
    (hiso : IsIsotropicFrame v) (hnorm : HasEqualNormSq v α)
    (hm_dense : 221 * d ^ 2 ≤ m) {j : ℕ} (hj : j ≤ m / 2) :
    let st := alg1State v α j
    1 / 3 ≤ st.barrier - lambdaMax st.mat ∧
    condNumber ((st.barrier : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - st.mat) ≤ 3 / 2 := by
  obtain ⟨hc, hκ, _⟩ := alg1_inductive_bound hd hiso hnorm hm_dense j hj
  exact ⟨hc, hκ⟩

/-- **Theorem 1 (`theorem:alg1`, proved via Algorithm 1)**: Let `v_1, …, v_m ∈ ℂ^d` be an isotropic
equal-norm frame (`‖v_i‖^2 = α` for all `i`, `∑_i |⟨u, v_i⟩|^2 = 1` for every unit vector `u ∈ ℂ^d`)
with `m` even and `m ≥ 221 d^2`. Then deterministic Algorithm 1 (`alg1TimeM v α`) computes a
balanced partition `(S₁, S₂)` of `Fin m` in at most `8 m^2 (d^3 + 1)` elementary operations such
that `|S₁| = |S₂|` and `∑_{i ∈ S_j} |⟨u, v_i⟩|^2 ≤ 3/4` for every unit vector `u ∈ ℂ^d` and
`j ∈ {1, 2}`. -/
theorem theorem_alg1 {d m : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin d)} {α : ℝ}
    (hm_even : Even m) (hiso : IsIsotropicFrame v) (hnorm : HasEqualNormSq v α)
    (hm_dense : 221 * d ^ 2 ≤ m) :
    let res := alg1TimeM v α
    let S₁ := res.ret.1
    let S₂ := res.ret.2
    Disjoint S₁ S₂ ∧
    S₁ ∪ S₂ = Finset.univ ∧
    S₁.card = S₂.card ∧
    (∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 → ∑ i ∈ S₁, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4) ∧
    (∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 → ∑ i ∈ S₂, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4) ∧
    res.time ≤ 8 * m ^ 2 * (d ^ 3 + 1) := by
  have hinv := alg1Inv_run v (α / d) (Nat.div_le_self m 2)
  have hdisj : Disjoint (alg1TimeM v α).ret.1 (alg1TimeM v α).ret.2 := by
    simp [alg1TimeM, disjoint_compl_right]
  have hunion : (alg1TimeM v α).ret.1 ∪ (alg1TimeM v α).ret.2 = Finset.univ := by
    simp [alg1TimeM]
  have hcard_eq : (alg1TimeM v α).ret.1.card = (alg1TimeM v α).ret.2.card := by
    obtain ⟨k, rfl⟩ := hm_even
    have h1 : (alg1TimeM v α).ret.1.card = (k + k) / 2 := by
      simpa [alg1TimeM] using hinv.card_picked
    have h2 : (alg1TimeM v α).ret.2.card = (k + k) - (alg1TimeM v α).ret.1.card := by
      simp [alg1TimeM, Finset.card_compl, Fintype.card_fin]
    omega
  refine ⟨hdisj, hunion, hcard_eq, ?_, ?_, alg1TimeM_time_le v α⟩
  all_goals
    intro u hu
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exfalso
      have hu0 : u = 0 := Subsingleton.elim u 0
      rw [hu0, norm_zero] at hu
      norm_num at hu
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hmd : (m : ℝ) * α = d := card_mul_normSq_eq_dim hiso hnorm
      obtain ⟨k, hk⟩ := hm_even
      have hhalf_eq : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
        have h : 2 * (m / 2) = m := by omega
        have h' : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast h
        linarith
      have hu_end : (alg1State v α (m / 2)).barrier = 1 := by
        have hb := hinv.barrier_eq
        change (alg1State v α (m / 2)).barrier = 1 / 2 + ((m / 2 : ℕ) : ℝ) * (α / d) at hb
        rw [hb, hhalf_eq]
        field_simp [hd_pos.ne']
        nlinarith [hmd]
      obtain ⟨hc, hκ⟩ := alg1_gap_and_cond_bound hd hiso hnorm hm_dense le_rfl
      rw [hu_end] at hc hκ
      set A := (alg1State v α (m / 2)).mat
      have hmat_eq : A = sumOuter v (alg1TimeM v α).ret.1 := by
        simpa [A, alg1TimeM, alg1State] using hinv.mat_eq
      have hA_herm : A.IsHermitian := hmat_eq ▸ isHermitian_sumOuter v (alg1TimeM v α).ret.1
      have h1mA_pd : (((1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).PosDef := by
        apply posDef_of_lambdaMin_pos (isHermitian_smul_one_sub 1 hA_herm)
        rw [lambdaMin_smul_one_sub hd 1 hA_herm]; linarith
      have hmin_pos : 0 < lambdaMin (((1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A) :=
        lambdaMin_pos_of_posDef hd h1mA_pd
      rw [condNumber_eq, div_le_iff₀ hmin_pos] at hκ
      rw [lambdaMax_smul_one_sub hd 1 hA_herm, lambdaMin_smul_one_sub hd 1 hA_herm] at hκ
      have htrA : RCLike.re A.trace = (d : ℝ) / 2 := by
        rw [hmat_eq, trace_sumOuter]
        have hcongr : ∑ i ∈ (alg1TimeM v α).ret.1, (‖v i‖ ^ 2 : ℂ) =
            ∑ _i ∈ (alg1TimeM v α).ret.1, (α : ℂ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.ofReal_pow, hnorm.norm_sq i]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        have hc1 : (alg1TimeM v α).ret.1.card = m / 2 := by
          simpa [alg1TimeM] using hinv.card_picked
        rw [hc1, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
        simp only [RCLike.re_to_complex, Complex.ofReal_re]
        rw [hhalf_eq]
        linarith [hmd]
      have hmaxA_ge : 1 / 2 ≤ lambdaMax A := by
        have h := re_trace_div_le_lambdaMax hd hA_herm
        rw [htrA] at h
        have hhalf : ((d : ℝ) / 2) / d = 1 / 2 := by field_simp [hd_pos.ne']
        linarith
      have hmaxA_le : lambdaMax A ≤ 2 / 3 := by linarith
      have hminA_ge : 1 / 4 ≤ lambdaMin A := by linarith
      have hray_max := re_star_dotProduct_mulVec_le_lambdaMax hd hA_herm u
      have hray_min := lambdaMin_mul_norm_sq_le_re_star_dotProduct_mulVec hd hA_herm u
      rw [hmat_eq, re_star_dotProduct_sumOuter_mulVec, hu, one_pow, mul_one] at hray_max hray_min
      rw [← hmat_eq] at hray_max hray_min
      have hsum_total : ∑ i ∈ (alg1TimeM v α).ret.1, ‖⟪u, v i⟫_ℂ‖ ^ 2 +
          ∑ i ∈ (alg1TimeM v α).ret.2, ‖⟪u, v i⟫_ℂ‖ ^ 2 = 1 := by
        have h1 : (alg1TimeM v α).ret.2 = ((alg1TimeM v α).ret.1)ᶜ := by simp [alg1TimeM]
        rw [h1, Finset.sum_add_sum_compl]
        exact hiso.sum_norm_inner_sq hu
      linarith

end Papers.arxiv_2402_08545
