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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Second Algorithm, Analysis, Odd-`m` Adjustment, and Witnesses (`arXiv:2402.08545`, Section 4)

This module formalizes Algorithm 2, Lemma 4.1, the sharper `m ≥ 49 d^2` proof of Theorem 1
(Remark 1), the odd-`m` adjustment (Remark 2), and explicit non-degenerate complex DFT frame
witnesses establishing joint satisfiability of all hypotheses in `arXiv:2402.08545`:

* `Alg2State`, `alg2StepTimeM`, `alg2RunTimeM`, `alg2TimeM`, `alg2OddTimeM`, and `alg2`
  (`alg:algo2` / `alg:nobarrier`): the barrier-free deterministic algorithm instrumented in
  `Cslib.Algorithms.Lean.TimeM` with an explicit `O(m d^3 + m^2 d^2)` elementary-operation bound.
* `alg2_log_det_lower_bound` (`lem:nobarrierdet`):
  `log(det(I - A_{m/2})) ≥ -d log(2) - 2 d^2 / m`.
* `theorem_alg2` (`theorem:alg1` / Remark 1): full proof of Theorem 1 under the sharper dense
  threshold `m ≥ 49 d^2` via Algorithm 2.
* `theorem_alg2_odd` (Remark 2): odd-`m` variant for every odd `m ≥ 49 d^2`, returning a partition
  with `|S₁| ≠ |S₂|` and the same `3/4` spectral bound in polynomial time.
* `dftFrame`, `theorem_alg1_witness`, `theorem_alg2_witness`, and `theorem_alg2_odd_witness`:
  concrete complex non-degenerate isotropic equal-norm frames (`d = 2, 3`) witnessing joint
  non-vacuity of all theorem hypotheses.
-/

public section

open Cslib.Algorithms.Lean
open scoped ComplexOrder Matrix BigOperators InnerProductSpace

namespace Papers.arxiv_2402_08545

/-! ### Algorithm 2 Definition (`alg:algo2` / `alg:nobarrier`) -/

/-- State maintained by Algorithm 2 at iteration `j`: the picked index set `picked` (`𝒜_j`),
the deterministic list of remaining unpicked indices `remaining` (`ℬ_j`), and the accumulated
matrix `mat` (`A_j = ∑_{i ∈ 𝒜_j} v_i v_i^*`). -/
@[ext]
structure Alg2State (d m : ℕ) where
  /-- Picked index set `𝒜_j ⊆ Fin m`. -/
  picked : Finset (Fin m)
  /-- Remaining unpicked indices `ℬ_j` stored in deterministic list order. -/
  remaining : List (Fin m)
  /-- Accumulated matrix `A_j = ∑_{i ∈ 𝒜_j} v_i v_i^*`. -/
  mat : Matrix (Fin d) (Fin d) ℂ

/-- Initial state of Algorithm 2: `A_0 = 0`, `𝒜_0 = ∅`, `ℬ_0 = [m]`. -/
def alg2Init (d m : ℕ) : Alg2State d m where
  picked := ∅
  remaining := List.finRange m
  mat := 0

/-- One iteration of Algorithm 2 (`alg:algo2`), instrumented in `TimeM ℕ`: inverts `I - A_j` via
`invGaussTimeM` (`O(d^3)`), evaluates `v_i^* (I - A_j)⁻¹ v_i` for every remaining `i ∈ ℬ_j`
(`O(d^2)` each), and selects a minimizer deterministically. -/
noncomputable def alg2StepTimeM {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) (st : Alg2State d m) : TimeM ℕ (Alg2State d m) :=
  match st.remaining with
  | [] => pure st
  | x :: xs => do
      let M ← smulOneSubTimeM 1 st.mat
      let Minv ← invGaussTimeM M
      let best ← argminListTimeM
        (fun i ↦ do
          let q ← quadFormTimeM Minv (v i)
          pure (RCLike.re q)) x xs
      let iStar := best.1
      let vv ← outerProdTimeM (v iStar)
      let mat' ← matAddTimeM st.mat vv
      TimeM.tick (xs.length + 1)
      pure
        { picked := insert iStar st.picked
          remaining := (x :: xs).erase iStar
          mat := mat' }

/-- Execute `j` iterations of Algorithm 2 in `TimeM ℕ`. -/
noncomputable def alg2RunTimeM {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) : ℕ → TimeM ℕ (Alg2State d m)
  | 0 => pure (alg2Init d m)
  | j + 1 => do
      let st ← alg2RunTimeM v j
      alg2StepTimeM v st

/-- Pure state `Alg2State` after `j` iterations of Algorithm 2. -/
noncomputable def alg2State {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) (j : ℕ) : Alg2State d m :=
  (alg2RunTimeM v j).ret

/-- Complete deterministic Algorithm 2 (`alg:algo2`) executing `m / 2` iterations in `TimeM ℕ` and
returning the partition `(𝒜_{m/2}, ℬ_{m/2})`. -/
noncomputable def alg2TimeM {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) : TimeM ℕ (Finset (Fin m) × Finset (Fin m)) := do
  let st ← alg2RunTimeM v (m / 2)
  pure (st.picked, st.pickedᶜ)

/-- Output partition `(𝒜_{m/2}, ℬ_{m/2})` of Algorithm 2. -/
noncomputable def alg2 {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) : Finset (Fin m) × Finset (Fin m) :=
  (alg2TimeM v).ret

/-- Odd-`m` adjustment of Algorithm 2 (Remark 2): executes `(m + 1) / 2` iterations in `TimeM ℕ`
and returns `(𝒜_{(m+1)/2}, ℬ_{(m+1)/2})`. -/
noncomputable def alg2OddTimeM {d m : ℕ}
    (v : Fin m → EuclideanSpace ℂ (Fin d)) : TimeM ℕ (Finset (Fin m) × Finset (Fin m)) := do
  let st ← alg2RunTimeM v ((m + 1) / 2)
  pure (st.picked, st.pickedᶜ)

/-! ### Structural and Runtime Invariants of Algorithm 2 -/

private structure Alg2Inv {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    (j : ℕ) (st : Alg2State d m) : Prop where
  card_picked : st.picked.card = j
  nodup_rem : st.remaining.Nodup
  mem_rem_iff : ∀ i : Fin m, i ∈ st.remaining ↔ i ∉ st.picked
  len_rem : st.remaining.length = m - j
  mat_eq : st.mat = sumOuter v st.picked

private theorem alg2Inv_init {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) :
    Alg2Inv v 0 (alg2Init d m) where
  card_picked := by simp [alg2Init]
  nodup_rem := List.nodup_finRange m
  mem_rem_iff := fun i ↦ by simp [alg2Init]
  len_rem := by simp [alg2Init]
  mat_eq := by simp [alg2Init]

private theorem alg2Inv_step {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    {j : ℕ} (hj : j < m) {st : Alg2State d m} (hinv : Alg2Inv v j st)
    (hunit : IsUnit ((1 : Matrix (Fin d) (Fin d) ℂ) - st.mat)) :
    Alg2Inv v (j + 1) (alg2StepTimeM v st).ret ∧
    ∃ iStar : Fin m,
      iStar ∈ st.pickedᶜ ∧
      (alg2StepTimeM v st).ret.picked = insert iStar st.picked ∧
      (alg2StepTimeM v st).ret.mat = st.mat + outerProd (v iStar) ∧
      (∀ i ∈ st.pickedᶜ,
        RCLike.re (star (WithLp.ofLp (v iStar)) ⬝ᵥ
          (((1 : Matrix (Fin d) (Fin d) ℂ) - st.mat)⁻¹ *ᵥ WithLp.ofLp (v iStar))) ≤
        RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
          (((1 : Matrix (Fin d) (Fin d) ℂ) - st.mat)⁻¹ *ᵥ WithLp.ofLp (v i)))) := by
  cases hrem : st.remaining with
  | nil =>
      have hlen := hinv.len_rem
      rw [hrem] at hlen
      simp only [List.length_nil] at hlen
      omega
  | cons x xs =>
      have hM_ret : (smulOneSubTimeM 1 st.mat).ret = (1 : Matrix (Fin d) (Fin d) ℂ) - st.mat := by
        simp [smulOneSubTimeM_ret]
      have hMinv_ret : (invGaussTimeM (smulOneSubTimeM 1 st.mat).ret).ret =
          ((1 : Matrix (Fin d) (Fin d) ℂ) - st.mat)⁻¹ := by
        rw [hM_ret, invGaussTimeM_ret _ hunit]
      set Minv := (invGaussTimeM (smulOneSubTimeM 1 st.mat).ret).ret
      have hspec := argminListTimeM_spec
        (fun i ↦ do let q ← quadFormTimeM Minv (v i); pure (RCLike.re q))
        (2 * d * d + 2 * d)
        (fun i ↦ by simp [quadFormTimeM_time]) x xs
      set best := (argminListTimeM
        (fun i ↦ do let q ← quadFormTimeM Minv (v i); pure (RCLike.re q)) x xs).ret
      have hmem_rem : best.1 ∈ x :: xs := hspec.1
      have hnotmem : best.1 ∉ st.picked := by
        have := (hinv.mem_rem_iff best.1).mp
        rw [hrem] at this
        exact this hmem_rem
      have hret : (alg2StepTimeM v st).ret =
          { picked := insert best.1 st.picked
            remaining := (x :: xs).erase best.1
            mat := st.mat + outerProd (v best.1) } := by
        simp [alg2StepTimeM, hrem, best, Minv, outerProdTimeM_ret, matAddTimeM_ret,
          outerProd_eq_vecMulVec]
      have hnodup : (x :: xs).Nodup := hrem ▸ hinv.nodup_rem
      have hinv' : Alg2Inv v (j + 1) (alg2StepTimeM v st).ret := by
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
            mat_eq := by rw [sumOuter_insert v hnotmem, hinv.mat_eq] }
      refine ⟨hinv', best.1, Finset.mem_compl.mpr hnotmem, by rw [hret], by rw [hret], ?_⟩
      intro i hi
      have hi_rem : i ∈ x :: xs := by
        have := (hinv.mem_rem_iff i).mpr (Finset.mem_compl.mp hi)
        rwa [hrem] at this
      have hle := hspec.2.2.1 i hi_rem
      rw [hspec.2.1] at hle
      simp only [TimeM.ret_bind, TimeM.ret_pure, quadFormTimeM_ret] at hle
      change RCLike.re (star (WithLp.ofLp (v best.1)) ⬝ᵥ (Minv *ᵥ WithLp.ofLp (v best.1))) ≤
        RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ (Minv *ᵥ WithLp.ofLp (v i))) at hle
      rwa [hMinv_ret] at hle

private theorem alg2Step_len_le {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d))
    (st : Alg2State d m) :
    (alg2StepTimeM v st).ret.remaining.length ≤ st.remaining.length := by
  cases hrem : st.remaining with
  | nil => simp [alg2StepTimeM, hrem]
  | cons x xs =>
      simp only [alg2StepTimeM, hrem, TimeM.ret_bind, TimeM.ret_pure]
      exact List.length_erase_le

private theorem alg2Run_len_le {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) :
    ∀ j : ℕ, (alg2RunTimeM v j).ret.remaining.length ≤ m
  | 0 => by simp [alg2RunTimeM, alg2Init]
  | j + 1 => by
      simp only [alg2RunTimeM, TimeM.ret_bind]
      exact (alg2Step_len_le v _).trans (alg2Run_len_le v j)

/-- General runtime bound for `k` iterations of Algorithm 2:
`O(k * (d^3 + m * d^2 + m))` elementary operations. -/
theorem alg2RunTimeM_time_le {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) (k : ℕ) :
    (alg2RunTimeM v k).time ≤ k * (7 * d ^ 3 + 3 * d ^ 2 + m * (2 * d ^ 2 + 2 * d + 2)) := by
  have hstep : ∀ (st : Alg2State d m), st.remaining.length ≤ m →
      (alg2StepTimeM v st).time ≤ 7 * d ^ 3 + 3 * d ^ 2 + m * (2 * d ^ 2 + 2 * d + 2) := by
    intro st hlen
    cases hrem : st.remaining with
    | nil =>
        simp [alg2StepTimeM, hrem, TimeM.time_pure]
    | cons x xs =>
        rw [hrem, List.length_cons] at hlen
        set Minv := (invGaussTimeM (smulOneSubTimeM 1 st.mat).ret).ret
        have hspec := argminListTimeM_spec
          (fun i ↦ do let q ← quadFormTimeM Minv (v i); pure (RCLike.re q))
          (2 * d * d + 2 * d)
          (fun i ↦ by simp [quadFormTimeM_time]) x xs
        simp only [alg2StepTimeM, hrem, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
          smulOneSubTimeM_time, outerProdTimeM_time, matAddTimeM_time, add_zero]
        have hinv_t := invGaussTimeM_time_le (smulOneSubTimeM 1 st.mat).ret
        have hmin_t := hspec.2.2.2
        have hmul : (xs.length + 1) * (2 * d * d + 2 * d + 1) ≤ m * (2 * d ^ 2 + 2 * d + 1) := by
          have heq : 2 * d * d + 2 * d + 1 = 2 * d ^ 2 + 2 * d + 1 := by ring
          rw [heq]
          exact Nat.mul_le_mul_right _ hlen
        nlinarith
  induction k with
  | zero => simp [alg2RunTimeM, TimeM.time_pure]
  | succ k ih =>
      simp only [alg2RunTimeM, TimeM.time_bind]
      have hs := hstep (alg2RunTimeM v k).ret (alg2Run_len_le v k)
      nlinarith

/-- Polynomial running-time bound for Algorithm 2 (`O(m d^3 + m^2 d^2)` elementary operations). -/
theorem alg2TimeM_time_le {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) :
    (alg2TimeM v).time ≤ m * (7 * d ^ 3 + 3 * d ^ 2 + m * (2 * d ^ 2 + 2 * d + 2)) := by
  simp only [alg2TimeM, TimeM.time_bind, TimeM.time_pure, add_zero]
  exact (alg2RunTimeM_time_le v (m / 2)).trans (Nat.mul_le_mul_right _ (Nat.div_le_self m 2))

/-- Polynomial running-time bound for the odd-`m` variant of Algorithm 2. -/
theorem alg2OddTimeM_time_le {d m : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin d)) :
    (alg2OddTimeM v).time ≤ m * (7 * d ^ 3 + 3 * d ^ 2 + m * (2 * d ^ 2 + 2 * d + 2)) := by
  simp only [alg2OddTimeM, TimeM.time_bind, TimeM.time_pure, add_zero]
  by_cases hm : m = 0
  · subst hm; simp [alg2RunTimeM, TimeM.time_pure]
  · have hle : (m + 1) / 2 ≤ m := by omega
    exact (alg2RunTimeM_time_le v ((m + 1) / 2)).trans (Nat.mul_le_mul_right _ hle)

/-! ### Core Product Determinant Bound and Antiderivative Estimate (`lem:nobarrierdet`) -/

/-- Inductive product determinant lower bound for `j` steps of Algorithm 2 whenever `j + d ≤ m`:
`I - A_j` stays positive definite, `Alg2Inv v j (alg2State v j)` holds, and
`∏_{i=0}^{j-1} (1 - d / (m - i)) ≤ det(I - A_j)`. -/
private theorem alg2_det_prod_lower_bound {d m : ℕ}
    {v : Fin m → EuclideanSpace ℂ (Fin d)} (hiso : IsIsotropicFrame v) :
    ∀ j : ℕ, j + d ≤ m →
      Alg2Inv v j (alg2State v j) ∧
      ((1 : Matrix (Fin d) (Fin d) ℂ) - (alg2State v j).mat).PosDef ∧
      (∏ i ∈ Finset.range j, (1 - (d : ℝ) / ((m - i : ℕ) : ℝ))) ≤
        RCLike.re ((1 : Matrix (Fin d) (Fin d) ℂ) - (alg2State v j).mat).det := by
  intro j
  induction j with
  | zero =>
      intro _
      have hst : alg2State v 0 = alg2Init d m := rfl
      refine ⟨by simpa [hst] using alg2Inv_init v, ?_, ?_⟩
      · simpa [hst, alg2Init] using (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℂ).PosDef)
      · simp [hst, alg2Init]
  | succ j ih =>
      intro hjd
      have hj_le : j + d ≤ m := by omega
      have hj_lt : j < m := by omega
      obtain ⟨hinv_j, hpd_j, hdet_j⟩ := ih hj_le
      obtain ⟨hinv_j1, iStar, hiStar_mem, hpicked_j1, hmat_j1, hgreedy⟩ :=
        alg2Inv_step v hj_lt hinv_j hpd_j.isUnit
      set st := alg2State v j
      set st1 := alg2State v (j + 1)
      have hst1_eq : st1 = (alg2StepTimeM v st).ret := rfl
      set M := (1 : Matrix (Fin d) (Fin d) ℂ) - st.mat
      set M1 := (1 : Matrix (Fin d) (Fin d) ℂ) - st1.mat
      -- Trace identity: ∑_{i ∈ ℬ_j} v_i^* (I - A_j)⁻¹ v_i = tr((I - A_j)⁻¹ (I - A_j)) = d
      have hsum_quad :
          ∑ i ∈ st.pickedᶜ, RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ
            (M⁻¹ *ᵥ WithLp.ofLp (v i))) = (d : ℝ) := by
        have htr_outer : ∀ i : Fin m,
            star (WithLp.ofLp (v i)) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (v i)) =
            (M⁻¹ * outerProd (v i)).trace := by
          intro i
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outerProd_apply,
            dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        have hsum_c : ∑ i ∈ st.pickedᶜ,
            star (WithLp.ofLp (v i)) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (v i)) = (d : ℂ) := by
          calc
            ∑ i ∈ st.pickedᶜ, star (WithLp.ofLp (v i)) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (v i))
                = ∑ i ∈ st.pickedᶜ, (M⁻¹ * outerProd (v i)).trace :=
                  Finset.sum_congr rfl fun i _ ↦ htr_outer i
            _ = (∑ i ∈ st.pickedᶜ, M⁻¹ * outerProd (v i)).trace := (Matrix.trace_sum _ _).symm
            _ = (M⁻¹ * sumOuter v st.pickedᶜ).trace := by
                  rw [← Finset.mul_sum, ← sumOuter_eq_sum]
            _ = (M⁻¹ * M).trace := by
                  rw [sumOuter_compl_eq_one_sub hiso st.picked, ← hinv_j.mat_eq]
            _ = (1 : Matrix (Fin d) (Fin d) ℂ).trace := by
                  rw [Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hpd_j.isUnit)]
            _ = (d : ℂ) := by simp [Matrix.trace_one]
        rw [← map_sum, hsum_c]
        exact Complex.ofReal_natCast d ▸ Complex.ofReal_re (d : ℝ)
      -- Greedy choice satisfies v_{iStar}^* M⁻¹ v_{iStar} ≤ d / (m - j)
      have hcard_compl : st.pickedᶜ.card = m - j := by
        rw [Finset.card_compl, Fintype.card_fin, hinv_j.card_picked]
      have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq_le : RCLike.re (star (WithLp.ofLp (v iStar)) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (v iStar))) ≤
          (d : ℝ) / ((m - j : ℕ) : ℝ) := by
        have hsum_ge : ((m - j : ℕ) : ℝ) *
            RCLike.re (star (WithLp.ofLp (v iStar)) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (v iStar))) ≤
            (d : ℝ) := by
          rw [← hsum_quad]
          calc
            ((m - j : ℕ) : ℝ) *
                RCLike.re (star (WithLp.ofLp (v iStar)) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (v iStar)))
                = ∑ _i ∈ st.pickedᶜ,
                    RCLike.re (star (WithLp.ofLp (v iStar)) ⬝ᵥ
                      (M⁻¹ *ᵥ WithLp.ofLp (v iStar))) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hcard_compl]
            _ ≤ ∑ i ∈ st.pickedᶜ,
                  RCLike.re (star (WithLp.ofLp (v i)) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (v i))) :=
                  Finset.sum_le_sum hgreedy
        exact (le_div_iff₀' hmj_pos).mpr hsum_ge
      -- Matrix Determinant Lemma update: det(M1) = (1 - q) * det(M) ≥ (1 - d/(m - j)) * det(M)
      have hM1_eq : M1 = M - outerProd (v iStar) := by
        simp only [M1, M, st1, hst1_eq, hmat_j1]
        rw [sub_add_eq_sub_sub]
      have hmdl := det_sub_outerProd hpd_j.isUnit (v iStar)
      have hq_real : star (WithLp.ofLp (v iStar)) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (v iStar)) =
          (RCLike.re (star (WithLp.ofLp (v iStar)) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (v iStar))) : ℂ) :=
        star_dotProduct_mulVec_self_eq_ofReal_re hpd_j.inv.isHermitian (WithLp.ofLp (v iStar))
      have hre_det1 : RCLike.re M1.det =
          (1 - RCLike.re (star (WithLp.ofLp (v iStar)) ⬝ᵥ (M⁻¹ *ᵥ WithLp.ofLp (v iStar)))) *
            RCLike.re M.det := by
        rw [hM1_eq, hmdl, hq_real, det_eq_ofReal_re_of_isHermitian hpd_j.isHermitian]
        have hcast :
            (1 - (RCLike.re (star (WithLp.ofLp (v iStar)) ⬝ᵥ
              (M⁻¹ *ᵥ WithLp.ofLp (v iStar))) : ℂ)) * (RCLike.re M.det : ℂ) =
            (((1 - RCLike.re (star (WithLp.ofLp (v iStar)) ⬝ᵥ
              (M⁻¹ *ᵥ WithLp.ofLp (v iStar)))) * RCLike.re M.det : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast]
        exact Complex.ofReal_re _
      have hfac_pos : 0 < 1 - (d : ℝ) / ((m - j : ℕ) : ℝ) := by
        have hlt : (d : ℝ) < ((m - j : ℕ) : ℝ) := by exact_mod_cast (show d < m - j by omega)
        have hdiv : (d : ℝ) / ((m - j : ℕ) : ℝ) < 1 := (div_lt_one hmj_pos).mpr hlt
        linarith
      have hdetM_pos : 0 < RCLike.re M.det := re_det_pos_of_posDef hpd_j
      have hdet1_step : (1 - (d : ℝ) / ((m - j : ℕ) : ℝ)) * RCLike.re M.det ≤
          RCLike.re M1.det := by
        rw [hre_det1]
        exact mul_le_mul_of_nonneg_right (by linarith) hdetM_pos.le
      have hdet1_pos : 0 < RCLike.re M1.det := (mul_pos hfac_pos hdetM_pos).trans_le hdet1_step
      have hM1_psd : M1.PosSemidef := by
        have hcompl := sumOuter_compl_eq_one_sub hiso st1.picked
        have hM1_sum : M1 = sumOuter v st1.pickedᶜ := by
          rw [hcompl]
          simp only [M1, st1, hst1_eq, hinv_j1.mat_eq]
        rw [hM1_sum]
        exact posSemidef_sumOuter v st1.pickedᶜ
      have hM1_pd : M1.PosDef := by
        rw [hM1_psd.posDef_iff_det_ne_zero]
        intro h0
        rw [h0, map_zero] at hdet1_pos
        exact lt_irrefl 0 hdet1_pos
      have hprod_ge : (∏ i ∈ Finset.range (j + 1), (1 - (d : ℝ) / ((m - i : ℕ) : ℝ))) ≤
          RCLike.re M1.det := by
        rw [Finset.prod_range_succ, mul_comm]
        exact (mul_le_mul_of_nonneg_left hdet_j hfac_pos.le).trans hdet1_step
      exact ⟨hinv_j1, hM1_pd, hprod_ge⟩

/-- Antiderivative telescoping bound (Lines 818–827 of `main.tex`): for any `d > 0` and
`k + d < m`,
`d * log((m - k) / m) - d^2 / (m - k) ≤ ∑_{i=0}^{k-1} log(1 - d / (m - i))`. -/
private theorem sum_log_one_sub_div_ge {d m k : ℕ} (hd : 0 < d) (hk : k + d < m) :
    (d : ℝ) * Real.log (((m - k : ℕ) : ℝ) / (m : ℝ)) - (d : ℝ) ^ 2 / ((m - k : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range k, Real.log (1 - (d : ℝ) / ((m - i : ℕ) : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let F : ℝ → ℝ := fun t ↦
    ((m : ℝ) - t) * Real.log ((m : ℝ) - t) -
      ((m : ℝ) - t - (d : ℝ)) * Real.log ((m : ℝ) - t - (d : ℝ))
  let f : ℝ → ℝ := fun t ↦ Real.log (1 - (d : ℝ) / ((m : ℝ) - t))
  have hderiv : ∀ t : ℝ, t < (m : ℝ) - (d : ℝ) → HasDerivAt F (f t) t := by
    intro t ht
    have h1_pos : 0 < (m : ℝ) - t := by linarith
    have h2_pos : 0 < (m : ℝ) - t - (d : ℝ) := by linarith
    have hd_mt : HasDerivAt (fun s : ℝ ↦ (m : ℝ) - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (m : ℝ)
    have hd_mtd : HasDerivAt (fun s : ℝ ↦ (m : ℝ) - s - (d : ℝ)) (-1) t :=
      hd_mt.sub_const (d : ℝ)
    have hd_term1 : HasDerivAt (fun s : ℝ ↦ ((m : ℝ) - s) * Real.log ((m : ℝ) - s))
        ((-1) * Real.log ((m : ℝ) - t) + ((m : ℝ) - t) * ((-1) / ((m : ℝ) - t))) t := by
      exact hd_mt.mul (hd_mt.log h1_pos.ne')
    have hd_term2 : HasDerivAt
        (fun s : ℝ ↦ ((m : ℝ) - s - (d : ℝ)) * Real.log ((m : ℝ) - s - (d : ℝ)))
        ((-1) * Real.log ((m : ℝ) - t - (d : ℝ)) +
          ((m : ℝ) - t - (d : ℝ)) * ((-1) / ((m : ℝ) - t - (d : ℝ)))) t := by
      exact hd_mtd.mul (hd_mtd.log h2_pos.ne')
    have hdiff := hd_term1.sub hd_term2
    have hval :
        ((-1) * Real.log ((m : ℝ) - t) + ((m : ℝ) - t) * ((-1) / ((m : ℝ) - t))) -
        ((-1) * Real.log ((m : ℝ) - t - (d : ℝ)) +
          ((m : ℝ) - t - (d : ℝ)) * ((-1) / ((m : ℝ) - t - (d : ℝ)))) = f t := by
      have hc1 : ((m : ℝ) - t) * ((-1) / ((m : ℝ) - t)) = -1 := by field_simp [h1_pos.ne']
      have hc2 : ((m : ℝ) - t - (d : ℝ)) * ((-1) / ((m : ℝ) - t - (d : ℝ))) = -1 := by
        field_simp [h2_pos.ne']
      rw [hc1, hc2]
      have hdiv : 1 - (d : ℝ) / ((m : ℝ) - t) = ((m : ℝ) - t - (d : ℝ)) / ((m : ℝ) - t) := by
        field_simp [h1_pos.ne']
      simp only [f, hdiv, Real.log_div h2_pos.ne' h1_pos.ne']
      ring
    rwa [hval] at hdiff
  -- MVT step on each unit interval `[i, i + 1]`
  have hstep : ∀ i ∈ Finset.range k,
      F ((i + 1 : ℕ) : ℝ) - F (i : ℝ) ≤ Real.log (1 - (d : ℝ) / ((m - i : ℕ) : ℝ)) := by
    intro i hi
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hbound : ((i + 1 : ℕ) : ℝ) < (m : ℝ) - (d : ℝ) := by
      have : i + 1 + d < m := by omega
      have h' : ((i + 1 + d : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢
      linarith
    have hlt_end : (i : ℝ) < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hcont : ContinuousOn F (Set.Icc (i : ℝ) ((i + 1 : ℕ) : ℝ)) := by
      intro t ht
      exact (hderiv t (lt_of_le_of_lt ht.2 hbound)).continuousAt.continuousWithinAt
    have hdiff_on : ∀ t ∈ Set.Ioo (i : ℝ) ((i + 1 : ℕ) : ℝ), HasDerivAt F (f t) t :=
      fun t ht ↦ hderiv t (lt_trans ht.2 hbound)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope F f hlt_end hcont hdiff_on
    have hdiff_one : ((i + 1 : ℕ) : ℝ) - (i : ℝ) = 1 := by push_cast; ring
    rw [hdiff_one, div_one] at hξ_eq
    rw [← hξ_eq]
    have hξ_pos : 0 < (m : ℝ) - ξ - (d : ℝ) := by linarith [hξ_mem.2, hbound]
    have hξ_den : 0 < (m : ℝ) - ξ := by linarith
    have hi_den : 0 < (m : ℝ) - (i : ℝ) := by linarith [hξ_mem.1]
    have harg_pos : 0 < 1 - (d : ℝ) / ((m : ℝ) - ξ) := by
      have : (d : ℝ) / ((m : ℝ) - ξ) < 1 := (div_lt_one hξ_den).mpr (by linarith)
      linarith
    have hdiv_le : (d : ℝ) / ((m : ℝ) - (i : ℝ)) ≤ (d : ℝ) / ((m : ℝ) - ξ) :=
      div_le_div_of_nonneg_left hd_pos.le hξ_den (by linarith [hξ_mem.1])
    have hcast_mi : ((m - i : ℕ) : ℝ) = (m : ℝ) - (i : ℝ) := Nat.cast_sub (by omega)
    rw [hcast_mi]
    exact Real.log_le_log harg_pos (by linarith)
  -- Telescope F(k) - F(0)
  have htelescope : F (k : ℝ) - F 0 ≤
      ∑ i ∈ Finset.range k, Real.log (1 - (d : ℝ) / ((m - i : ℕ) : ℝ)) := by
    have htele := Finset.sum_range_sub (fun n : ℕ ↦ F (n : ℝ)) k
    simp only [Nat.cast_zero] at htele
    rw [← htele]
    exact Finset.sum_le_sum hstep
  -- Lower bound F(k) - F(0) using `-x / (1 - x) ≤ log(1 - x) ≤ -x`
  have hmk_gt_d : (d : ℝ) < ((m - k : ℕ) : ℝ) := by exact_mod_cast (show d < m - k by omega)
  have hm_gt_d : (d : ℝ) < (m : ℝ) := by exact_mod_cast (show d < m by omega)
  have hcast_mk : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  have hFk_rewrite : F (k : ℝ) =
      (d : ℝ) * Real.log ((m - k : ℕ) : ℝ) -
        (((m - k : ℕ) : ℝ) - (d : ℝ)) * Real.log (1 - (d : ℝ) / ((m - k : ℕ) : ℝ)) := by
    simp only [F, ← hcast_mk]
    have hdiv : 1 - (d : ℝ) / ((m - k : ℕ) : ℝ) =
        (((m - k : ℕ) : ℝ) - (d : ℝ)) / ((m - k : ℕ) : ℝ) := by
      field_simp [hmk_pos.ne']
    rw [hdiv, Real.log_div (by linarith) hmk_pos.ne']
    ring
  have hF0_rewrite : F 0 =
      (d : ℝ) * Real.log (m : ℝ) -
        ((m : ℝ) - (d : ℝ)) * Real.log (1 - (d : ℝ) / (m : ℝ)) := by
    simp only [F, sub_zero]
    have hdiv : 1 - (d : ℝ) / (m : ℝ) = ((m : ℝ) - (d : ℝ)) / (m : ℝ) := by
      field_simp [hm_pos.ne']
    rw [hdiv, Real.log_div (by linarith) hm_pos.ne']
    ring
  have hterm_k :
      (((m - k : ℕ) : ℝ) - (d : ℝ)) * ((d : ℝ) / ((m - k : ℕ) : ℝ)) ≤
      -(((m - k : ℕ) : ℝ) - (d : ℝ)) * Real.log (1 - (d : ℝ) / ((m - k : ℕ) : ℝ)) := by
    have hlog := log_one_sub_le_neg ((div_lt_one hmk_pos).mpr hmk_gt_d)
    nlinarith
  have hterm_0 :
      -(d : ℝ) ≤ ((m : ℝ) - (d : ℝ)) * Real.log (1 - (d : ℝ) / (m : ℝ)) := by
    have hlog := neg_div_one_sub_le_log_one_sub ((div_lt_one hm_pos).mpr hm_gt_d)
    have heq : -((d : ℝ) / (m : ℝ)) / (1 - (d : ℝ) / (m : ℝ)) = -(d : ℝ) / ((m : ℝ) - (d : ℝ)) := by
      field_simp [hm_pos.ne', (show (m : ℝ) - (d : ℝ) ≠ 0 by linarith)]
    rw [heq] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ (m : ℝ) - (d : ℝ) by linarith)
    have hcancel : ((m : ℝ) - (d : ℝ)) * (-(d : ℝ) / ((m : ℝ) - (d : ℝ))) = -(d : ℝ) := by
      field_simp [(show (m : ℝ) - (d : ℝ) ≠ 0 by linarith)]
    linarith
  have halg :
      (((m - k : ℕ) : ℝ) - (d : ℝ)) * ((d : ℝ) / ((m - k : ℕ) : ℝ)) - (d : ℝ) =
      -(d : ℝ) ^ 2 / ((m - k : ℕ) : ℝ) := by
    field_simp [hmk_pos.ne']
    ring
  have hlog_ratio : (d : ℝ) * Real.log ((m - k : ℕ) : ℝ) - (d : ℝ) * Real.log (m : ℝ) =
      (d : ℝ) * Real.log (((m - k : ℕ) : ℝ) / (m : ℝ)) := by
    rw [Real.log_div hmk_pos.ne' hm_pos.ne']
    ring
  have hFk_sub_F0 :
      (d : ℝ) * Real.log (((m - k : ℕ) : ℝ) / (m : ℝ)) - (d : ℝ) ^ 2 / ((m - k : ℕ) : ℝ) ≤
      F (k : ℝ) - F 0 := by
    rw [hFk_rewrite, hF0_rewrite]
    rw [neg_div] at halg
    rw [neg_mul] at hterm_k
    linarith
  exact hFk_sub_F0.trans htelescope

/-- **Lemma 4.1 (`lem:nobarrierdet`)**: Let `A_{m/2}` be the matrix constructed after `m / 2`
iterations of Algorithm 2 (for even `m > 2 d`, in particular `m ≥ 49 d^2` with `d > 0`). Then
`log(det(I - A_{m/2})) ≥ -d * log 2 - 2 d^2 / m`. -/
theorem alg2_log_det_lower_bound {d m : ℕ} (hd : 0 < d) (hm_even : Even m) (hm_gt : 2 * d < m)
    {v : Fin m → EuclideanSpace ℂ (Fin d)} (hiso : IsIsotropicFrame v) :
    -(d : ℝ) * Real.log 2 - 2 * (d : ℝ) ^ 2 / (m : ℝ) ≤
      Real.log (RCLike.re ((1 : Matrix (Fin d) (Fin d) ℂ) - (alg2State v (m / 2)).mat).det) := by
  have hk_lt : m / 2 + d < m := by omega
  obtain ⟨_, hpd, hprod⟩ := alg2_det_prod_lower_bound hiso (m / 2) hk_lt.le
  have hprod_pos : 0 < ∏ i ∈ Finset.range (m / 2), (1 - (d : ℝ) / ((m - i : ℕ) : ℝ)) := by
    refine Finset.prod_pos fun i hi ↦ ?_
    have hi_lt : i < m / 2 := Finset.mem_range.mp hi
    have hmj_pos : (0 : ℝ) < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (d : ℝ) < ((m - i : ℕ) : ℝ) := by exact_mod_cast (show d < m - i by omega)
    have : (d : ℝ) / ((m - i : ℕ) : ℝ) < 1 := (div_lt_one hmj_pos).mpr hlt
    linarith
  have hlog_ge :
      ∑ i ∈ Finset.range (m / 2), Real.log (1 - (d : ℝ) / ((m - i : ℕ) : ℝ)) ≤
      Real.log (RCLike.re ((1 : Matrix (Fin d) (Fin d) ℂ) - (alg2State v (m / 2)).mat).det) := by
    have h1 := Real.log_le_log hprod_pos hprod
    rw [Real.log_prod] at h1
    · exact h1
    · intro i hi
      have hi_lt : i < m / 2 := Finset.mem_range.mp hi
      have hmj_pos : (0 : ℝ) < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlt : (d : ℝ) < ((m - i : ℕ) : ℝ) := by exact_mod_cast (show d < m - i by omega)
      have : (d : ℝ) / ((m - i : ℕ) : ℝ) < 1 := (div_lt_one hmj_pos).mpr hlt
      linarith
  have hint := sum_log_one_sub_div_ge hd hk_lt
  obtain ⟨r, hr⟩ := hm_even
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmk_eq : ((m - m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
    have h : 2 * (m - m / 2) = m := by omega
    have h' : (2 : ℝ) * ((m - m / 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast h
    linarith
  have hratio : ((m - m / 2 : ℕ) : ℝ) / (m : ℝ) = (2 : ℝ)⁻¹ := by
    rw [hmk_eq]
    field_simp [hm_pos.ne']
  have hterm2 : (d : ℝ) ^ 2 / ((m - m / 2 : ℕ) : ℝ) = 2 * (d : ℝ) ^ 2 / (m : ℝ) := by
    rw [hmk_eq]
    field_simp [hm_pos.ne']
  rw [hratio, Real.log_inv, hterm2] at hint
  linarith

/-! ### Theorem 1 via Algorithm 2 (`m ≥ 49 d^2`, Section 4 / Remark 1) -/

/-- **Theorem 1 via Algorithm 2 (`theorem:alg1` / Remark 1, Section 4)**: Let `v_1, …, v_m ∈ ℂ^d`
be an isotropic equal-norm frame with `m` even and `m ≥ 49 d^2`. Then deterministic Algorithm 2
(`alg2TimeM v`) finds a balanced partition `(S₁, S₂)` of `Fin m` in at most
`m * (7 d^3 + 3 d^2 + m * (2 d^2 + 2 d + 2))` elementary operations such that `|S₁| = |S₂|` and
`∑_{i ∈ S_j} |⟨u, v_i⟩|^2 ≤ 3/4` for every unit vector `u ∈ ℂ^d` and `j ∈ {1, 2}`. -/
theorem theorem_alg2 {d m : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin d)} {α : ℝ}
    (hm_even : Even m) (hiso : IsIsotropicFrame v) (hnorm : HasEqualNormSq v α)
    (hm_dense : 49 * d ^ 2 ≤ m) :
    let res := alg2TimeM v
    let S₁ := res.ret.1
    let S₂ := res.ret.2
    Disjoint S₁ S₂ ∧
    S₁ ∪ S₂ = Finset.univ ∧
    S₁.card = S₂.card ∧
    (∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 → ∑ i ∈ S₁, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4) ∧
    (∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 → ∑ i ∈ S₂, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4) ∧
    res.time ≤ m * (7 * d ^ 3 + 3 * d ^ 2 + m * (2 * d ^ 2 + 2 * d + 2)) := by
  have hk_le : m / 2 + d ≤ m := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · omega
    · have h2d : 2 * d ≤ m := by nlinarith
      omega
  obtain ⟨hinv, hpd, _⟩ := alg2_det_prod_lower_bound hiso (m / 2) hk_le
  have hdisj : Disjoint (alg2TimeM v).ret.1 (alg2TimeM v).ret.2 := by
    simp [alg2TimeM, disjoint_compl_right]
  have hunion : (alg2TimeM v).ret.1 ∪ (alg2TimeM v).ret.2 = Finset.univ := by
    simp [alg2TimeM]
  have hcard_eq : (alg2TimeM v).ret.1.card = (alg2TimeM v).ret.2.card := by
    obtain ⟨k, rfl⟩ := hm_even
    have h1 : (alg2TimeM v).ret.1.card = (k + k) / 2 := by
      simpa [alg2TimeM, alg2State] using hinv.card_picked
    have h2 : (alg2TimeM v).ret.2.card = (k + k) - (alg2TimeM v).ret.1.card := by
      simp [alg2TimeM, Finset.card_compl, Fintype.card_fin]
    omega
  have hspec_both :
      ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 →
        (∑ i ∈ (alg2TimeM v).ret.1, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4) ∧
        (∑ i ∈ (alg2TimeM v).ret.2, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4) := by
    intro u hu
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exfalso
      have hu0 : u = 0 := Subsingleton.elim u 0
      rw [hu0, norm_zero] at hu
      norm_num at hu
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hm_gt : 2 * d < m := by nlinarith
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hmd : (m : ℝ) * α = d := card_mul_normSq_eq_dim hiso hnorm
      set A := (alg2State v (m / 2)).mat
      set M := (1 : Matrix (Fin d) (Fin d) ℂ) - A
      have hmat_eq : A = sumOuter v (alg2TimeM v).ret.1 := by
        simpa [A, alg2TimeM, alg2State] using hinv.mat_eq
      have hM_pd : M.PosDef := hpd
      have hhalf_eq : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
        obtain ⟨k, hk⟩ := hm_even
        have h : 2 * (m / 2) = m := by omega
        have h' : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast h
        linarith
      have htrM : RCLike.re M.trace = (d : ℝ) / 2 := by
        simp only [M, hmat_eq, Matrix.trace_sub, Matrix.trace_one, trace_sumOuter, map_sub]
        have h1 : RCLike.re (Fintype.card (Fin d) : ℂ) = (d : ℝ) := by
          simp only [Fintype.card_fin]
          exact Complex.ofReal_natCast d ▸ Complex.ofReal_re (d : ℝ)
        have h2 : RCLike.re (∑ i ∈ (alg2TimeM v).ret.1, (‖v i‖ ^ 2 : ℂ)) = (d : ℝ) / 2 := by
          have hsum : ∑ i ∈ (alg2TimeM v).ret.1, (‖v i‖ ^ 2 : ℂ) = (((d : ℝ) / 2 : ℝ) : ℂ) := by
            have hcongr : ∑ i ∈ (alg2TimeM v).ret.1, (‖v i‖ ^ 2 : ℂ) =
                ∑ _i ∈ (alg2TimeM v).ret.1, (α : ℂ) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.ofReal_pow, hnorm.norm_sq i]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            have hc1 : (alg2TimeM v).ret.1.card = m / 2 := by
              simpa [alg2TimeM, alg2State] using hinv.card_picked
            rw [hc1]
            have hreal : ((m / 2 : ℕ) : ℝ) * α = (d : ℝ) / 2 := by
              rw [hhalf_eq]; linarith [hmd]
            exact_mod_cast hreal
          rw [hsum]
          exact Complex.ofReal_re _
        rw [h1, h2]
        ring
      have hlog_det := alg2_log_det_lower_bound hd hm_even hm_gt hiso
      have hnorm_det_ge : (24 : ℝ) / 25 ≤ ((d : ℝ) / RCLike.re M.trace) ^ d * RCLike.re M.det := by
        rw [htrM]
        have h2d : ((d : ℝ) / ((d : ℝ) / 2)) ^ d = (2 : ℝ) ^ d := by
          congr 1; field_simp [hd_pos.ne']
        rw [h2d]
        have hlog_ge : Real.log ((24 : ℝ) / 25) ≤ Real.log ((2 : ℝ) ^ d * RCLike.re M.det) := by
          rw [Real.log_mul (by positivity) (re_det_pos_of_posDef hM_pd).ne', Real.log_pow]
          have h49 : -(2 : ℝ) / 49 ≤ -(2 * (d : ℝ) ^ 2 / (m : ℝ)) := by
            have hm_ge : 49 * (d : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm_dense
            have hdiv : 2 * (d : ℝ) ^ 2 / (m : ℝ) ≤ 2 / 49 := by
              rw [div_le_div_iff₀ hm_pos (by norm_num)]
              linarith
            linarith
          have hnum := log_24_div_25_le_neg_two_div_49
          linarith
        exact (Real.log_le_log_iff (by norm_num)
          (mul_pos (by positivity) (re_det_pos_of_posDef hM_pd))).mp hlog_ge
      have hκ_mv := condNumber_le_merikoski_virtanen hd hM_pd
      set x := Real.sqrt (1 - ((d : ℝ) / RCLike.re M.trace) ^ d * RCLike.re M.det)
      have hx_le : x ≤ 1 / 5 := by
        have h1 : 1 - ((d : ℝ) / RCLike.re M.trace) ^ d * RCLike.re M.det ≤ (1 / 5 : ℝ) ^ 2 := by
          linarith
        have hsq := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 5)] at hsq
      have hκ_le : condNumber M ≤ 3 / 2 := by
        have hfrac : (1 + x) / (1 - x) ≤ 3 / 2 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        exact hκ_mv.trans hfrac
      have hmin_pos : 0 < lambdaMin M := lambdaMin_pos_of_posDef hd hM_pd
      rw [condNumber_eq, div_le_iff₀ hmin_pos] at hκ_le
      have hmin_le_half : lambdaMin M ≤ 1 / 2 := by
        have h := lambdaMin_le_re_trace_div hd hM_pd.isHermitian
        rw [htrM] at h
        have hhalf : ((d : ℝ) / 2) / d = 1 / 2 := by field_simp [hd_pos.ne']
        linarith
      have hmax_ge_half : 1 / 2 ≤ lambdaMax M := by
        have h := re_trace_div_le_lambdaMax hd hM_pd.isHermitian
        rw [htrM] at h
        have hhalf : ((d : ℝ) / 2) / d = 1 / 2 := by field_simp [hd_pos.ne']
        linarith
      have hmaxM_le : lambdaMax M ≤ 3 / 4 := by linarith
      have hminM_ge : 1 / 3 ≤ lambdaMin M := by linarith
      have hsum_total : ∑ i ∈ (alg2TimeM v).ret.1, ‖⟪u, v i⟫_ℂ‖ ^ 2 +
          ∑ i ∈ (alg2TimeM v).ret.2, ‖⟪u, v i⟫_ℂ‖ ^ 2 = 1 := by
        have h1 : (alg2TimeM v).ret.2 = ((alg2TimeM v).ret.1)ᶜ := by simp [alg2TimeM]
        rw [h1, Finset.sum_add_sum_compl]
        exact hiso.sum_norm_inner_sq hu
      have hM_sum : M = sumOuter v (alg2TimeM v).ret.2 := by
        have h1 : (alg2TimeM v).ret.2 = ((alg2TimeM v).ret.1)ᶜ := by simp [alg2TimeM]
        rw [h1, sumOuter_compl_eq_one_sub hiso, ← hmat_eq]
      have hray_max := re_star_dotProduct_mulVec_le_lambdaMax hd hM_pd.isHermitian u
      have hray_min := lambdaMin_mul_norm_sq_le_re_star_dotProduct_mulVec hd hM_pd.isHermitian u
      rw [hM_sum, re_star_dotProduct_sumOuter_mulVec, hu, one_pow, mul_one] at hray_max hray_min
      rw [← hM_sum] at hray_max hray_min
      exact ⟨by linarith, by linarith⟩
  exact ⟨hdisj, hunion, hcard_eq, fun u hu ↦ (hspec_both u hu).1, fun u hu ↦ (hspec_both u hu).2,
    alg2TimeM_time_le v⟩

/-! ### Odd-`m` Adjustment (Remark 2) -/

private theorem alg2_odd_cond_and_eigs {d m : ℕ} (hd : 0 < d) (hm_ge197 : 197 ≤ m)
    (hm_dense : 49 * d ^ 2 ≤ m) {M : Matrix (Fin d) (Fin d) ℂ} (hM_pd : M.PosDef)
    (htrM : RCLike.re M.trace = (d : ℝ) * (((m : ℝ) - 1) / (2 * (m : ℝ))))
    (hP_ge_exp : Real.exp (-(2 * (d : ℝ) ^ 2 / ((m : ℝ) - 1))) ≤
      ((d : ℝ) / RCLike.re M.trace) ^ d * RCLike.re M.det) :
    lambdaMax M ≤ 3 / 4 ∧ 1 / 4 ≤ lambdaMin M := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_real : (197 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge197
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have h5m_pos : (0 : ℝ) < 5 * (m : ℝ) - 2 := by linarith
  set P := ((d : ℝ) / RCLike.re M.trace) ^ d * RCLike.re M.det
  have hexp_bound : Real.exp (2 * (d : ℝ) ^ 2 / ((m : ℝ) - 1)) ≤
      (5 * (m : ℝ) - 2) ^ 2 / (24 * (m : ℝ) * ((m : ℝ) - 1)) := by
    have hm_ge_d2 : 49 * (d : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm_dense
    have harg_le : 2 * (d : ℝ) ^ 2 / ((m : ℝ) - 1) ≤ 2 / 49 + 2 / (49 * ((m : ℝ) - 1)) := by
      have hrhs : (2 : ℝ) / 49 + 2 / (49 * ((m : ℝ) - 1)) =
          2 * (m : ℝ) / (49 * ((m : ℝ) - 1)) := by
        field_simp [hm1_pos.ne']; ring
      rw [hrhs, div_le_div_iff₀ hm1_pos (by positivity)]
      nlinarith
    set y := 2 / (49 * ((m : ℝ) - 1))
    have hy_pos : 0 < y := by positivity
    have hy_le : y ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hexp_y : Real.exp y ≤ 1 + 2 * y := by
      have h1my_pos : 0 < 1 - y := by linarith
      have hinv : Real.exp y ≤ (1 - y)⁻¹ := by
        have hle := inv_anti₀ h1my_pos (by linarith [Real.add_one_le_exp (-y)] :
          1 - y ≤ Real.exp (-y))
        simpa [Real.exp_neg] using hle
      have h2y : (1 - y)⁻¹ ≤ 1 + 2 * y := by
        rw [inv_le_iff_one_le_mul₀ h1my_pos]; nlinarith
      exact hinv.trans h2y
    have hprod_exp : Real.exp (2 * (d : ℝ) ^ 2 / ((m : ℝ) - 1)) ≤ (25 / 24 : ℝ) * (1 + 2 * y) := by
      calc
        Real.exp (2 * (d : ℝ) ^ 2 / ((m : ℝ) - 1))
            ≤ Real.exp (2 / 49 + y) := Real.exp_le_exp.mpr harg_le
        _ = Real.exp (2 / 49) * Real.exp y := Real.exp_add _ _
        _ ≤ (25 / 24 : ℝ) * (1 + 2 * y) :=
            mul_le_mul exp_two_div_49_le hexp_y (Real.exp_pos _).le (by norm_num)
    have hrat_le : (25 / 24 : ℝ) * (1 + 2 * y) ≤
        (5 * (m : ℝ) - 2) ^ 2 / (24 * (m : ℝ) * ((m : ℝ) - 1)) := by
      rw [le_div_iff₀ (by positivity)]
      have hlhs : (25 / 24 : ℝ) * (1 + 2 * y) * (24 * (m : ℝ) * ((m : ℝ) - 1)) =
          25 * (m : ℝ) * ((m : ℝ) - 1) + (100 / 49 : ℝ) * (m : ℝ) := by
        simp only [y]; field_simp [hm1_pos.ne']; ring
      rw [hlhs]; nlinarith
    exact hprod_exp.trans hrat_le
  have hP_ge_rat : 24 * (m : ℝ) * ((m : ℝ) - 1) / (5 * (m : ℝ) - 2) ^ 2 ≤ P := by
    have hinv := inv_anti₀ (Real.exp_pos _) hexp_bound
    rw [← Real.exp_neg, inv_div] at hinv
    exact hinv.trans hP_ge_exp
  set x := Real.sqrt (1 - P)
  have hx_le : x ≤ ((m : ℝ) + 2) / (5 * (m : ℝ) - 2) := by
    have h1 : 1 - P ≤ (((m : ℝ) + 2) / (5 * (m : ℝ) - 2)) ^ 2 := by
      have hid : 1 - 24 * (m : ℝ) * ((m : ℝ) - 1) / (5 * (m : ℝ) - 2) ^ 2 =
          (((m : ℝ) + 2) / (5 * (m : ℝ) - 2)) ^ 2 := by
        rw [div_pow, sub_eq_iff_eq_add, ← add_div, eq_div_iff (pow_ne_zero 2 h5m_pos.ne')]; ring
      linarith
    have hsq := Real.sqrt_le_sqrt h1
    have hnonneg : (0 : ℝ) ≤ ((m : ℝ) + 2) / (5 * (m : ℝ) - 2) :=
      div_nonneg (by linarith) h5m_pos.le
    rwa [Real.sqrt_sq hnonneg] at hsq
  have hκ_mv := condNumber_le_merikoski_virtanen hd hM_pd
  have hκ_le : condNumber M ≤ (3 / 2 : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) := by
    have hnum : 1 + ((m : ℝ) + 2) / (5 * (m : ℝ) - 2) = 6 * (m : ℝ) / (5 * (m : ℝ) - 2) := by
      rw [eq_div_iff h5m_pos.ne', add_mul, div_mul_cancel₀ _ h5m_pos.ne']; ring
    have hden : 1 - ((m : ℝ) + 2) / (5 * (m : ℝ) - 2) =
        4 * ((m : ℝ) - 1) / (5 * (m : ℝ) - 2) := by
      rw [eq_div_iff h5m_pos.ne', sub_mul, div_mul_cancel₀ _ h5m_pos.ne']; ring
    have hden_pos : 0 < 1 - ((m : ℝ) + 2) / (5 * (m : ℝ) - 2) := by rw [hden]; positivity
    have h1mx_pos : 0 < 1 - x := by linarith
    have hmono : (1 + x) / (1 - x) ≤
        (1 + ((m : ℝ) + 2) / (5 * (m : ℝ) - 2)) / (1 - ((m : ℝ) + 2) / (5 * (m : ℝ) - 2)) := by
      rw [div_le_div_iff₀ h1mx_pos hden_pos]; nlinarith
    have heval : (1 + ((m : ℝ) + 2) / (5 * (m : ℝ) - 2)) /
        (1 - ((m : ℝ) + 2) / (5 * (m : ℝ) - 2)) =
        (3 / 2 : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) := by
      rw [hnum, hden, div_div_div_cancel_right₀ h5m_pos.ne']
      field_simp [hm1_pos.ne']; ring
    exact hκ_mv.trans (hmono.trans heval.le)
  have hmin_pos : 0 < lambdaMin M := lambdaMin_pos_of_posDef hd hM_pd
  rw [condNumber_eq, div_le_iff₀ hmin_pos] at hκ_le
  have havg_eq : RCLike.re M.trace / d = ((m : ℝ) - 1) / (2 * (m : ℝ)) := by
    rw [htrM]; field_simp [hd_pos.ne']
  have hmin_le_avg : lambdaMin M ≤ ((m : ℝ) - 1) / (2 * (m : ℝ)) := by
    have h := lambdaMin_le_re_trace_div hd hM_pd.isHermitian; linarith
  have hmax_ge_avg : ((m : ℝ) - 1) / (2 * (m : ℝ)) ≤ lambdaMax M := by
    have h := re_trace_div_le_lambdaMax hd hM_pd.isHermitian; linarith
  have hmaxM_le : lambdaMax M ≤ 3 / 4 := by
    have hmul : (3 / 2 : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) * (((m : ℝ) - 1) / (2 * (m : ℝ))) =
        3 / 4 := by
      field_simp [hm_pos.ne', hm1_pos.ne']; ring
    have h1 := mul_le_mul_of_nonneg_left hmin_le_avg
      (show (0 : ℝ) ≤ (3 / 2 : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) by positivity)
    linarith
  have hminM_ge : 1 / 4 ≤ lambdaMin M := by
    have h1 : ((m : ℝ) - 1) / (2 * (m : ℝ)) ≤
        (3 / 2 : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) * lambdaMin M := hmax_ge_avg.trans hκ_le
    have hpos_coef : 0 < (3 / 2 : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) := by positivity
    have h2 := (div_le_iff₀' hpos_coef).mpr h1
    have h3 : (1 / 4 : ℝ) ≤ (((m : ℝ) - 1) / (2 * (m : ℝ))) /
        ((3 / 2 : ℝ) * ((m : ℝ) / ((m : ℝ) - 1))) := by
      rw [le_div_iff₀ hpos_coef]
      have hrhs : (1 / 4 : ℝ) * ((3 / 2 : ℝ) * ((m : ℝ) / ((m : ℝ) - 1))) =
          3 * (m : ℝ) / (8 * ((m : ℝ) - 1)) := by field_simp [hm1_pos.ne']; ring
      rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  exact ⟨hmaxM_le, hminM_ge⟩

/-- **Remark 2 (Odd `m`, Lines 304–306)**: When `m` is odd and `m ≥ 49 d^2`, running Algorithm 2
for `(m + 1) / 2` iterations (`alg2OddTimeM v`) deterministically computes a partition `(S₁, S₂)`
of `Fin m` in polynomial time such that `|S₁| ≠ |S₂|` and `∑_{i ∈ S_j} |⟨u, v_i⟩|^2 ≤ 3/4` for
every unit vector `u ∈ ℂ^d` and `j ∈ {1, 2}`. -/
theorem theorem_alg2_odd {d m : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin d)} {α : ℝ}
    (hm_odd : Odd m) (hiso : IsIsotropicFrame v) (hnorm : HasEqualNormSq v α)
    (hm_dense : 49 * d ^ 2 ≤ m) :
    let res := alg2OddTimeM v
    let S₁ := res.ret.1
    let S₂ := res.ret.2
    Disjoint S₁ S₂ ∧
    S₁ ∪ S₂ = Finset.univ ∧
    S₁.card ≠ S₂.card ∧
    (∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 → ∑ i ∈ S₁, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4) ∧
    (∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 → ∑ i ∈ S₂, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4) ∧
    res.time ≤ m * (7 * d ^ 3 + 3 * d ^ 2 + m * (2 * d ^ 2 + 2 * d + 2)) := by
  have hk_le : (m + 1) / 2 + d ≤ m := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨r, rfl⟩ := hm_odd; omega
    · have h2d : 2 * d + 1 ≤ m := by nlinarith
      omega
  obtain ⟨hinv, hpd, _⟩ := alg2_det_prod_lower_bound hiso ((m + 1) / 2) hk_le
  have hdisj : Disjoint (alg2OddTimeM v).ret.1 (alg2OddTimeM v).ret.2 := by
    simp [alg2OddTimeM, disjoint_compl_right]
  have hunion : (alg2OddTimeM v).ret.1 ∪ (alg2OddTimeM v).ret.2 = Finset.univ := by
    simp [alg2OddTimeM]
  have hcard_ne : (alg2OddTimeM v).ret.1.card ≠ (alg2OddTimeM v).ret.2.card := by
    obtain ⟨r, rfl⟩ := hm_odd
    have h1 : (alg2OddTimeM v).ret.1.card = r + 1 := by
      have hc := hinv.card_picked
      change (alg2OddTimeM v).ret.1.card = (2 * r + 1 + 1) / 2 at hc
      omega
    have h2 : (alg2OddTimeM v).ret.2.card = 2 * r + 1 - (alg2OddTimeM v).ret.1.card := by
      simp [alg2OddTimeM, Finset.card_compl, Fintype.card_fin]
    omega
  have hspec_both :
      ∀ u : EuclideanSpace ℂ (Fin d), ‖u‖ = 1 →
        (∑ i ∈ (alg2OddTimeM v).ret.1, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4) ∧
        (∑ i ∈ (alg2OddTimeM v).ret.2, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4) := by
    intro u hu
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exfalso
      have hu0 : u = 0 := Subsingleton.elim u 0
      rw [hu0, norm_zero] at hu
      norm_num at hu
    · by_cases hd1 : d = 1
      · -- For d = 1, every vector has ‖v_i‖^2 = 1/m, and |⟨u, v_i⟩|^2 ≤ ‖v_i‖^2 = 1/m
        have hmd : (m : ℝ) * α = d := card_mul_normSq_eq_dim hiso hnorm
        have hm_ge49 : 49 ≤ m := by rw [hd1] at hm_dense; linarith
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hα_eq : α = 1 / (m : ℝ) := by
          rw [hd1, Nat.cast_one] at hmd
          field_simp [hm_pos.ne']
          linarith
        have hterm_le : ∀ i : Fin m, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ α := fun i ↦ by
          have hcs := norm_inner_le_norm (𝕜 := ℂ) u (v i)
          rw [hu, one_mul] at hcs
          have hsq : ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ ‖v i‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
          rwa [hnorm.norm_sq i] at hsq
        have h1_le : ∑ i ∈ (alg2OddTimeM v).ret.1, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4 := by
          have hc1 : (alg2OddTimeM v).ret.1.card = (m + 1) / 2 := by
            simpa [alg2OddTimeM, alg2State] using hinv.card_picked
          calc
            ∑ i ∈ (alg2OddTimeM v).ret.1, ‖⟪u, v i⟫_ℂ‖ ^ 2
                ≤ ∑ _i ∈ (alg2OddTimeM v).ret.1, α := Finset.sum_le_sum fun i _ ↦ hterm_le i
            _ = (((m + 1) / 2 : ℕ) : ℝ) * (1 / (m : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hc1, hα_eq]
            _ ≤ 3 / 4 := by
                  have hle_nat : 4 * ((m + 1) / 2) ≤ 3 * m := by omega
                  have hle_real : (4 : ℝ) * (((m + 1) / 2 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
                    exact_mod_cast hle_nat
                  rw [mul_one_div, div_le_iff₀ hm_pos]
                  linarith
        have h2_le : ∑ i ∈ (alg2OddTimeM v).ret.2, ‖⟪u, v i⟫_ℂ‖ ^ 2 ≤ 3 / 4 := by
          have hc2 : (alg2OddTimeM v).ret.2.card = m - (m + 1) / 2 := by
            have hc1 : (alg2OddTimeM v).ret.1.card = (m + 1) / 2 := by
              simpa [alg2OddTimeM, alg2State] using hinv.card_picked
            have h2 : (alg2OddTimeM v).ret.2.card = m - (alg2OddTimeM v).ret.1.card := by
              simp [alg2OddTimeM, Finset.card_compl, Fintype.card_fin]
            omega
          calc
            ∑ i ∈ (alg2OddTimeM v).ret.2, ‖⟪u, v i⟫_ℂ‖ ^ 2
                ≤ ∑ _i ∈ (alg2OddTimeM v).ret.2, α := Finset.sum_le_sum fun i _ ↦ hterm_le i
            _ = ((m - (m + 1) / 2 : ℕ) : ℝ) * (1 / (m : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hc2, hα_eq]
            _ ≤ 3 / 4 := by
                  have hle_nat : 4 * (m - (m + 1) / 2) ≤ 3 * m := by omega
                  have hle_real : (4 : ℝ) * ((m - (m + 1) / 2 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
                    exact_mod_cast hle_nat
                  rw [mul_one_div, div_le_iff₀ hm_pos]
                  linarith
        exact ⟨h1_le, h2_le⟩
      · -- For d ≥ 2 and odd m ≥ 49 d^2, we have m ≥ 197 and a uniform κ₀ = (3/2) m / (m - 1) bound
        have hd_ge2 : 2 ≤ d := by omega
        obtain ⟨r, hr⟩ := hm_odd
        have h196 : 196 ≤ m := by nlinarith
        have hm_ge197 : 197 ≤ m := by omega
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hmd : (m : ℝ) * α = d := card_mul_normSq_eq_dim hiso hnorm
        set k := (m + 1) / 2
        have hk_lt : k + d < m := by
          have h2d : 2 * d + 2 ≤ m := by nlinarith
          omega
        have hmk_eq : ((m - k : ℕ) : ℝ) = ((m : ℝ) - 1) / 2 := by
          have h : 2 * (m - k) = m - 1 := by omega
          have h' : (2 : ℝ) * ((m - k : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h
          have h1m : 1 ≤ m := by omega
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub h1m, Nat.cast_one]
          linarith
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (197 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge197
          linarith
        have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := by rw [hmk_eq]; positivity
        set A := (alg2State v k).mat
        set M := (1 : Matrix (Fin d) (Fin d) ℂ) - A
        have hmat_eq : A = sumOuter v (alg2OddTimeM v).ret.1 := by
          simpa [A, k, alg2OddTimeM, alg2State] using hinv.mat_eq
        have hM_pd : M.PosDef := hpd
        -- Trace of M is d * (m - k) / m = d * (m - 1) / (2 m)
        have htrM : RCLike.re M.trace = (d : ℝ) * (((m - k : ℕ) : ℝ) / (m : ℝ)) := by
          simp only [M, hmat_eq, Matrix.trace_sub, Matrix.trace_one, trace_sumOuter, map_sub]
          have h1 : RCLike.re (Fintype.card (Fin d) : ℂ) = (d : ℝ) := by
            simp only [Fintype.card_fin]
            exact Complex.ofReal_natCast d ▸ Complex.ofReal_re (d : ℝ)
          have h2 : RCLike.re (∑ i ∈ (alg2OddTimeM v).ret.1, (‖v i‖ ^ 2 : ℂ)) = (k : ℝ) * α := by
            have hsum : ∑ i ∈ (alg2OddTimeM v).ret.1, (‖v i‖ ^ 2 : ℂ) =
                (((k : ℝ) * α : ℝ) : ℂ) := by
              have hcongr : ∑ i ∈ (alg2OddTimeM v).ret.1, (‖v i‖ ^ 2 : ℂ) =
                  ∑ _i ∈ (alg2OddTimeM v).ret.1, (α : ℂ) :=
                Finset.sum_congr rfl fun i _ ↦ by rw [← Complex.ofReal_pow, hnorm.norm_sq i]
              rw [hcongr, Finset.sum_const, nsmul_eq_mul]
              have hc1 : (alg2OddTimeM v).ret.1.card = k := by
                simpa [k, alg2OddTimeM, alg2State] using hinv.card_picked
              rw [hc1]
              push_cast; rfl
            rw [hsum]; exact Complex.ofReal_re _
          rw [h1, h2]
          have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          rw [hcast]
          field_simp [hm_pos.ne']
          nlinarith [hmd]
        -- Log-det lower bound from `alg2_det_prod_lower_bound` + `sum_log_one_sub_div_ge`
        obtain ⟨_, _, hprod⟩ := alg2_det_prod_lower_bound hiso k hk_lt.le
        have hprod_pos : 0 < ∏ i ∈ Finset.range k, (1 - (d : ℝ) / ((m - i : ℕ) : ℝ)) := by
          refine Finset.prod_pos fun i hi ↦ ?_
          have hi_lt : i < k := Finset.mem_range.mp hi
          have hmj_pos : (0 : ℝ) < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlt : (d : ℝ) < ((m - i : ℕ) : ℝ) := by exact_mod_cast (show d < m - i by omega)
          have : (d : ℝ) / ((m - i : ℕ) : ℝ) < 1 := (div_lt_one hmj_pos).mpr hlt
          linarith
        have hlog_det :
            (d : ℝ) * Real.log (((m - k : ℕ) : ℝ) / (m : ℝ)) -
              (d : ℝ) ^ 2 / ((m - k : ℕ) : ℝ) ≤ Real.log (RCLike.re M.det) := by
          have h1 := Real.log_le_log hprod_pos hprod
          rw [Real.log_prod] at h1
          · exact (sum_log_one_sub_div_ge hd hk_lt).trans h1
          · intro i hi
            have hi_lt : i < k := Finset.mem_range.mp hi
            have hmj_pos : (0 : ℝ) < ((m - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hlt : (d : ℝ) < ((m - i : ℕ) : ℝ) := by exact_mod_cast (show d < m - i by omega)
            have : (d : ℝ) / ((m - i : ℕ) : ℝ) < 1 := (div_lt_one hmj_pos).mpr hlt
            linarith
        -- Normalized determinant lower bound: (d / tr M)^d det M ≥ exp(-2 d^2 / (m - 1))
        set P := ((d : ℝ) / RCLike.re M.trace) ^ d * RCLike.re M.det
        have hP_pos : 0 < P :=
          mul_pos (pow_pos (div_pos hd_pos (by rw [htrM]; positivity)) d)
            (re_det_pos_of_posDef hM_pd)
        have hP_ge_exp : Real.exp (-(2 * (d : ℝ) ^ 2 / ((m : ℝ) - 1))) ≤ P := by
          have hratio_tr : (d : ℝ) / RCLike.re M.trace = (m : ℝ) / ((m - k : ℕ) : ℝ) := by
            rw [htrM]; field_simp [hd_pos.ne', hm_pos.ne', hmk_pos.ne']
          have hlog_P : -(2 * (d : ℝ) ^ 2 / ((m : ℝ) - 1)) ≤ Real.log P := by
            simp only [P, hratio_tr]
            rw [Real.log_mul (by positivity) (re_det_pos_of_posDef hM_pd).ne', Real.log_pow,
              Real.log_div hm_pos.ne' hmk_pos.ne']
            rw [Real.log_div hmk_pos.ne' hm_pos.ne'] at hlog_det
            have hterm : (d : ℝ) ^ 2 / ((m - k : ℕ) : ℝ) = 2 * (d : ℝ) ^ 2 / ((m : ℝ) - 1) := by
              rw [hmk_eq]; field_simp [hm1_pos.ne']
            linarith
          have h1 := Real.exp_le_exp.mpr hlog_P
          rwa [Real.exp_log hP_pos] at h1
        -- Apply the uniform odd-`m` condition-number & eigenvalue bound helper
        have htrM' : RCLike.re M.trace = (d : ℝ) * (((m : ℝ) - 1) / (2 * (m : ℝ))) := by
          rw [htrM, hmk_eq]; field_simp [hm_pos.ne']
        obtain ⟨hmaxM_le, hminM_ge⟩ :=
          alg2_odd_cond_and_eigs hd hm_ge197 hm_dense hM_pd htrM' hP_ge_exp
        have hsum_total : ∑ i ∈ (alg2OddTimeM v).ret.1, ‖⟪u, v i⟫_ℂ‖ ^ 2 +
            ∑ i ∈ (alg2OddTimeM v).ret.2, ‖⟪u, v i⟫_ℂ‖ ^ 2 = 1 := by
          have h1 : (alg2OddTimeM v).ret.2 = ((alg2OddTimeM v).ret.1)ᶜ := by simp [alg2OddTimeM]
          rw [h1, Finset.sum_add_sum_compl]
          exact hiso.sum_norm_inner_sq hu
        have hM_sum : M = sumOuter v (alg2OddTimeM v).ret.2 := by
          have h1 : (alg2OddTimeM v).ret.2 = ((alg2OddTimeM v).ret.1)ᶜ := by simp [alg2OddTimeM]
          rw [h1, sumOuter_compl_eq_one_sub hiso, ← hmat_eq]
        have hray_max := re_star_dotProduct_mulVec_le_lambdaMax hd hM_pd.isHermitian u
        have hray_min := lambdaMin_mul_norm_sq_le_re_star_dotProduct_mulVec hd hM_pd.isHermitian u
        rw [hM_sum, re_star_dotProduct_sumOuter_mulVec, hu, one_pow, mul_one] at hray_max hray_min
        rw [← hM_sum] at hray_max hray_min
        exact ⟨by linarith, by linarith⟩
  exact ⟨hdisj, hunion, hcard_ne, fun u hu ↦ (hspec_both u hu).1, fun u hu ↦ (hspec_both u hu).2,
    alg2OddTimeM_time_le v⟩

/-! ### Concrete Non-Degenerate Complex DFT Frame Witnesses (Joint Non-Vacuity) -/

/-- Scaled complex discrete Fourier transform (harmonic) frame in `ℂ^d`:
`(dftFrame d m j)_r = m^(-1/2) * exp(2π i j r / m)`. For every `0 < d ≤ m`, this is a genuine
complex isotropic equal-norm frame with `‖v_j‖^2 = d / m`. -/
noncomputable def dftFrame (d m : ℕ) (j : Fin m) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun r : Fin d ↦
    ((Real.sqrt (m : ℝ))⁻¹ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (r : ℕ) / (m : ℂ))

/-- Every vector in `dftFrame d m` has squared norm `d / m`. -/
theorem dftFrame_hasEqualNormSq {d m : ℕ} (hm : 0 < m) :
    HasEqualNormSq (dftFrame d m) ((d : ℝ) / m) := by
  rw [hasEqualNormSq_iff]
  intro j
  rw [EuclideanSpace.norm_sq_eq]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hterm : ∀ r : Fin d, ‖dftFrame d m j r‖ ^ 2 = (m : ℝ)⁻¹ := by
    intro r
    have hnorm_exp :
        ‖Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (r : ℕ) / (m : ℂ))‖ = 1 := by
      have hexp :
          2 * Real.pi * Complex.I * (j : ℕ) * (r : ℕ) / (m : ℂ) =
          (((2 * Real.pi * (j : ℕ) * (r : ℕ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I]
    simp only [dftFrame, WithLp.ofLp_toLp, norm_mul, hnorm_exp, mul_one, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hm_pos.le]
  calc
    ∑ r : Fin d, ‖dftFrame d m j r‖ ^ 2 = ∑ _r : Fin d, (m : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun r _ ↦ hterm r
    _ = (d : ℝ) / m := by simp [div_eq_mul_inv]

/-- For `d ≤ m` and `0 < m`, `dftFrame d m` is an isotropic frame (`∑_j |⟨u, v_j⟩|^2 = 1`). -/
theorem dftFrame_isIsotropicFrame {d m : ℕ} (hm : 0 < m) (hdm : d ≤ m) :
    IsIsotropicFrame (dftFrame d m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_outer : sumOuter (dftFrame d m) Finset.univ = 1 := by
    ext r s
    simp only [sumOuter_apply, dftFrame, WithLp.ofLp_toLp, Matrix.one_apply]
    have hfactor : ∀ j : Fin m,
        (((Real.sqrt (m : ℝ) : ℂ)⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (r : ℕ) / (m : ℂ))) *
        star (((Real.sqrt (m : ℝ) : ℂ)⁻¹) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (s : ℕ) / (m : ℂ))) =
        ((m : ℂ)⁻¹) *
          (Complex.exp (2 * Real.pi * Complex.I * (((r : ℕ) : ℂ) - ((s : ℕ) : ℂ)) / (m : ℂ))) ^
            (j : ℕ) := by
      intro j
      have hconj_real : star ((Real.sqrt (m : ℝ) : ℂ)⁻¹) = (Real.sqrt (m : ℝ) : ℂ)⁻¹ := by
        rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
      have hconj_exp :
          star (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (s : ℕ) / (m : ℂ))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (j : ℕ) * (s : ℕ) / (m : ℂ))) := by
        rw [RCLike.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_natCast]
        ring
      have hsq : (Real.sqrt (m : ℝ) : ℂ)⁻¹ * (Real.sqrt (m : ℝ) : ℂ)⁻¹ = (m : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hm_pos.le, Complex.ofReal_natCast]
      rw [star_mul, hconj_real, hconj_exp, ← Complex.exp_nat_mul]
      calc
        (Real.sqrt (m : ℝ) : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (r : ℕ) / (m : ℂ)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (j : ℕ) * (s : ℕ) / (m : ℂ))) *
            (Real.sqrt (m : ℝ) : ℂ)⁻¹)
            = ((Real.sqrt (m : ℝ) : ℂ)⁻¹ * (Real.sqrt (m : ℝ) : ℂ)⁻¹) *
              (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (r : ℕ) / (m : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (j : ℕ) * (s : ℕ) / (m : ℂ)))) := by ring
        _ = (m : ℂ)⁻¹ *
              Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) * (r : ℕ) / (m : ℂ) +
                -(2 * Real.pi * Complex.I * (j : ℕ) * (s : ℕ) / (m : ℂ))) := by
              rw [hsq, ← Complex.exp_add]
        _ = (m : ℂ)⁻¹ *
              Complex.exp ((j : ℕ) * (2 * Real.pi * Complex.I *
                (((r : ℕ) : ℂ) - ((s : ℕ) : ℂ)) / (m : ℂ))) := by
              congr 2; ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((r : ℕ) : ℂ) - ((s : ℕ) : ℂ)) / (m : ℂ))
    by_cases hrs : r = s
    · subst hrs
      have hζ : ζ = 1 := by simp [ζ]
      rw [hζ]
      simp [hm_ne]
    · simp only [hrs, ↓reduceIte]
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have heq_c : (((r : ℕ) : ℂ) - ((s : ℕ) : ℂ)) / (m : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ hpi
          calc
            2 * Real.pi * Complex.I * ((((r : ℕ) : ℂ) - ((s : ℕ) : ℂ)) / (m : ℂ))
                = 2 * Real.pi * Complex.I * (((r : ℕ) : ℂ) - ((s : ℕ) : ℂ)) / (m : ℂ) := by ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
        have hmul_c : ((r : ℕ) : ℂ) - ((s : ℕ) : ℂ) = (k : ℂ) * (m : ℂ) :=
          (div_eq_iff hm_ne).mp heq_c
        have hmul_z : ((r : ℕ) : ℤ) - ((s : ℕ) : ℤ) = k * (m : ℤ) := by
          exact_mod_cast hmul_c
        have hr_lt : (r : ℤ) < (m : ℤ) := by exact_mod_cast (lt_of_lt_of_le r.isLt hdm)
        have hs_lt : (s : ℤ) < (m : ℤ) := by exact_mod_cast (lt_of_lt_of_le s.isLt hdm)
        have hne_z : ((r : ℕ) : ℤ) - ((s : ℕ) : ℤ) ≠ 0 := by
          intro h0
          have : (r : ℕ) = (s : ℕ) := by omega
          exact hrs (Fin.ext this)
        have hlt_abs : |((r : ℕ) : ℤ) - ((s : ℕ) : ℤ)| < (m : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        rw [hmul_z, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (m : ℤ))] at hlt_abs
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1le : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
          nlinarith
        rw [hk0, zero_mul] at hmul_z
        exact hne_z hmul_z
      have hζ_pow : ζ ^ m = 1 := by
        rw [← Complex.exp_nat_mul]
        have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (((r : ℕ) : ℂ) - ((s : ℕ) : ℂ)) /
            (m : ℂ)) = (((((r : ℕ) : ℤ) - ((s : ℕ) : ℤ)) : ℤ) : ℂ) *
            (2 * Real.pi * Complex.I) := by
          field_simp [hm_ne]
          push_cast; ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I _
      rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]
  rw [isIsotropicFrame_iff]
  intro u hu
  have hq := re_star_dotProduct_sumOuter_mulVec (dftFrame d m) Finset.univ u
  rw [hsum_outer, Matrix.one_mulVec] at hq
  have hdot : star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp u = 1 := by
    have h1 : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
    simpa [dotProduct_comm] using h1
  rw [hdot] at hq
  have hre1 : RCLike.re (1 : ℂ) = 1 := Complex.one_re
  linarith

/-- Non-degenerate complex joint-hypothesis witness (`d = 2, m = 884`) for Theorem 1 via
Algorithm 1 (`m ≥ 221 d^2` even). -/
theorem theorem_alg1_witness :
    Even (884 : ℕ) ∧
    IsIsotropicFrame (dftFrame 2 884) ∧
    HasEqualNormSq (dftFrame 2 884) ((2 : ℝ) / 884) ∧
    221 * 2 ^ 2 ≤ 884 :=
  ⟨⟨442, rfl⟩, dftFrame_isIsotropicFrame (by norm_num) (by norm_num),
    dftFrame_hasEqualNormSq (by norm_num), by norm_num⟩

/-- Non-degenerate complex joint-hypothesis witness (`d = 2, m = 196`) for Theorem 1 via
Algorithm 2 (`m ≥ 49 d^2` even). -/
theorem theorem_alg2_witness :
    Even (196 : ℕ) ∧
    IsIsotropicFrame (dftFrame 2 196) ∧
    HasEqualNormSq (dftFrame 2 196) ((2 : ℝ) / 196) ∧
    49 * 2 ^ 2 ≤ 196 :=
  ⟨⟨98, rfl⟩, dftFrame_isIsotropicFrame (by norm_num) (by norm_num),
    dftFrame_hasEqualNormSq (by norm_num), by norm_num⟩

/-- Non-degenerate complex joint-hypothesis witness (`d = 3, m = 441`) for Remark 2
(`m ≥ 49 d^2` odd). -/
theorem theorem_alg2_odd_witness :
    Odd (441 : ℕ) ∧
    IsIsotropicFrame (dftFrame 3 441) ∧
    HasEqualNormSq (dftFrame 3 441) ((3 : ℝ) / 441) ∧
    49 * 3 ^ 2 ≤ 441 :=
  ⟨⟨220, rfl⟩, dftFrame_isIsotropicFrame (by norm_num) (by norm_num),
    dftFrame_hasEqualNormSq (by norm_num), by norm_num⟩

end Papers.arxiv_2402_08545
