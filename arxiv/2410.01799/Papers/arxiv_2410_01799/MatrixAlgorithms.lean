module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex W. Neal Riasanovsky, Sarah El Kazdadi,
   "Efficient $1$-bit tensor approximations", arXiv:2410.01799,
   https://arxiv.org/abs/2410.01799. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Papers.arxiv_2410_01799.CutNorms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Signed Cut Algorithms and SIMD Decomposition (Sections 3 & 4)

This module formalizes Algorithms 4, 5, and 6, the cached sparse update identities, the
Pythagorean residual decay and exponential convergence theorems, the normal-equation
characterization and comparison of least-squares corrections against greedy updates, and the
SIMD block isometry from Sections 3 and 4 of Alex W. Neal Riasanovsky and Sarah El Kazdadi,
*Efficient $1$-bit tensor approximations* (`arXiv:2410.01799`).

## Main definitions and results

- `greedyCutIter`, `greedyCutStopTime`, `greedySignedCut`: Algorithm 4 (Section 3.1), with
  `greedyCutVal_iter_monotone`, `exists_greedyCut_stop`, `greedySignedCut_right_optimal`,
  `greedySignedCut_prev_bimaximal`, `greedySignedCut_output_bimaximal_of_nonzero`, and
  `greedySignedCut_zero_tiebreak_not_left_optimal`.
- `cached_mulVec_update`, `cached_transpose_mulVec_update`, `signVecToReal_sub_mem`: cached
  sparse update identities and `{-2, 0, 2}` difference vectors (Section 3.1).
- `greedyResidual`, `greedyDecomp`: Algorithm 5 (Section 3.2), with `greedyStep_orthogonal`,
  `greedyStep_frobeniusNorm_sq`, `greedyDecomp_frobeniusNorm_sq`, `greedyDecomp_exp_decay`,
  `approxCut_greedyDecomp_exp_decay`, and `delayedFlush_residual_eq`.
- `matrixDesignOp`, `matrixGram`, `matrixRhs`, `leastSquaresDecomp`, `leastSquaresResidual`:
  Algorithm 6 (Section 3.3), with `leastSquares_iff_orthogonal`, `leastSquares_iff_normal_eq`,
  `exists_leastSquares_minimizer`, `leastSquares_residual_monotone`, `leastSquaresDecomp_optimal`,
  `leastSquaresDecomp_exp_decay`, `leastSquares_single_var_eq_greedy`, `leastSquares_le_greedy`,
  and `leastSquaresDecomp_eq_greedyDecomp_of_pairwise_orthogonal`.
- `simdBlockIsometry`, `simd8_dotProduct`, `compressionRate`, `mistral_two_fold_scalar_count`:
  Section 3.4 SIMD block isometry and Section 4/6.3 exact arithmetic identities.
-/

public section

namespace Papers.arxiv_2410_01799

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 3.1: Algorithm 4 (Greedy Signed Cut) and Cached Sparse Updates -/

/-- The objective value `⟨s, A t⟩` evaluated on sign bitsets `(s, t)`. -/
def greedyCutVal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : SignBitset m) (t : SignBitset n) : ℝ :=
  signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t)

/-- Evaluation formula for `greedyCutVal`. -/
theorem greedyCutVal_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s : SignBitset m) (t : SignBitset n) :
    greedyCutVal A s t = signVecToReal s ⬝ᵥ (A *ᵥ signVecToReal t) := by rfl

/-- One alternating sign-update step of Algorithm 4:
`s' := sgn(A t)`, `t' := sgn(Aᵀ s')`. -/
noncomputable def greedyCutStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t : SignBitset n) : SignBitset m × SignBitset n :=
  let s := signBitsetOfVec (A *ᵥ signVecToReal t)
  (s, signBitsetOfVec (Aᵀ *ᵥ signVecToReal s))

/-- First component of `greedyCutStep A t` is `sgn(A t)`. -/
theorem greedyCutStep_fst {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : SignBitset n) :
    (greedyCutStep A t).1 = signBitsetOfVec (A *ᵥ signVecToReal t) := by rfl

/-- Second component of `greedyCutStep A t` is `sgn(Aᵀ s')`. -/
theorem greedyCutStep_snd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t : SignBitset n) :
    (greedyCutStep A t).2 = signBitsetOfVec (Aᵀ *ᵥ signVecToReal (greedyCutStep A t).1) := by rfl

/-- The `(k + 1)`-th iterate `(s_{k+1}, t_{k+1})` of Algorithm 4 starting from `t₀`. -/
noncomputable def greedyCutIter {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ : SignBitset n) : ℕ → SignBitset m × SignBitset n
  | 0 => greedyCutStep A t₀
  | k + 1 => greedyCutStep A (greedyCutIter A t₀ k).2

/-- At every step, `t_j = sgn(Aᵀ s_j)` achieves `c_j = ‖Aᵀ s_j‖₁`. -/
theorem greedyCutVal_step_eq_l1Norm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t : SignBitset n) :
    greedyCutVal A (greedyCutStep A t).1 (greedyCutStep A t).2 =
      l1Norm (Aᵀ *ᵥ signVecToReal (greedyCutStep A t).1) := by
  rw [greedyCutVal_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  exact dotProduct_signBitsetOfVec _

/-- At every iterate `k`, `c_{k+1} = ‖Aᵀ s_{k+1}‖₁`. -/
theorem greedyCutVal_iter_eq_l1Norm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ : SignBitset n) (k : ℕ) :
    greedyCutVal A (greedyCutIter A t₀ k).1 (greedyCutIter A t₀ k).2 =
      l1Norm (Aᵀ *ᵥ signVecToReal (greedyCutIter A t₀ k).1) := by
  cases k <;> exact greedyCutVal_step_eq_l1Norm_transpose A _

/-- Every iterate of Algorithm 4 has nonnegative cut value `c_j ≥ 0`. -/
theorem greedyCutVal_iter_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ : SignBitset n) (k : ℕ) :
    0 ≤ greedyCutVal A (greedyCutIter A t₀ k).1 (greedyCutIter A t₀ k).2 := by
  rw [greedyCutVal_iter_eq_l1Norm_transpose]
  exact l1Norm_nonneg _

/-- One alternating step satisfies
`⟨s_k, A t_k⟩ ≤ ‖A t_k‖₁ = ⟨s_{k+1}, A t_k⟩ ≤ ‖Aᵀ s_{k+1}‖₁ = ⟨s_{k+1}, A t_{k+1}⟩`. -/
theorem greedyCutVal_iter_step_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ : SignBitset n) (k : ℕ) :
    greedyCutVal A (greedyCutIter A t₀ k).1 (greedyCutIter A t₀ k).2 ≤
        l1Norm (A *ᵥ signVecToReal (greedyCutIter A t₀ k).2) ∧
      l1Norm (A *ᵥ signVecToReal (greedyCutIter A t₀ k).2) ≤
        greedyCutVal A (greedyCutIter A t₀ (k + 1)).1 (greedyCutIter A t₀ (k + 1)).2 := by
  set p := greedyCutIter A t₀ k
  have h1 : greedyCutVal A p.1 p.2 ≤ l1Norm (A *ᵥ signVecToReal p.2) :=
    dotProduct_signVecToReal_le_l1Norm p.1 (A *ᵥ signVecToReal p.2)
  have h2 : l1Norm (A *ᵥ signVecToReal p.2) ≤
      greedyCutVal A (greedyCutStep A p.2).1 (greedyCutStep A p.2).2 := by
    rw [greedyCutVal_step_eq_l1Norm_transpose]
    have hs : (greedyCutStep A p.2).1 = signBitsetOfVec (A *ᵥ signVecToReal p.2) := rfl
    rw [hs]
    calc
      l1Norm (A *ᵥ signVecToReal p.2)
        = signVecToReal (signBitsetOfVec (A *ᵥ signVecToReal p.2)) ⬝ᵥ
            (A *ᵥ signVecToReal p.2) := (dotProduct_signBitsetOfVec _).symm
      _ = signVecToReal p.2 ⬝ᵥ
            (Aᵀ *ᵥ signVecToReal (signBitsetOfVec (A *ᵥ signVecToReal p.2))) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      _ ≤ l1Norm (Aᵀ *ᵥ signVecToReal (signBitsetOfVec (A *ᵥ signVecToReal p.2))) :=
          dotProduct_signVecToReal_le_l1Norm p.2 _
  exact ⟨h1, h2⟩

/-- The sequence of cut values produced by Algorithm 4 is monotonically nondecreasing. -/
theorem greedyCutVal_iter_monotone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ : SignBitset n) :
    Monotone fun k ↦ greedyCutVal A (greedyCutIter A t₀ k).1 (greedyCutIter A t₀ k).2 := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have h := greedyCutVal_iter_step_le A t₀ k
  exact le_trans h.1 h.2

/-- Algorithm 4 is guaranteed to terminate: there exists `k < 2^m` with `c_{k+1} ≤ c_k`. -/
theorem exists_greedyCut_stop {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t₀ : SignBitset n) :
    ∃ k : ℕ,
      greedyCutVal A (greedyCutIter A t₀ (k + 1)).1 (greedyCutIter A t₀ (k + 1)).2 ≤
        greedyCutVal A (greedyCutIter A t₀ k).1 (greedyCutIter A t₀ k).2 := by
  by_contra hno
  push Not at hno
  have hstrict : StrictMono fun k ↦
      greedyCutVal A (greedyCutIter A t₀ k).1 (greedyCutIter A t₀ k).2 :=
    strictMono_nat_of_lt_succ hno
  let f : Fin (2 ^ m + 1) → SignBitset m := fun j ↦ (greedyCutIter A t₀ j.1).1
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hval :
        greedyCutVal A (greedyCutIter A t₀ a.1).1 (greedyCutIter A t₀ a.1).2 =
          greedyCutVal A (greedyCutIter A t₀ b.1).1 (greedyCutIter A t₀ b.1).2 := by
      rw [greedyCutVal_iter_eq_l1Norm_transpose, greedyCutVal_iter_eq_l1Norm_transpose]
      exact congrArg (fun s ↦ l1Norm (Aᵀ *ᵥ signVecToReal s)) hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ne_of_lt (hstrict hlt) hval
    · exact ne_of_gt (hstrict hgt) hval
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, card_signBitset] at hcard
  omega

/-- The stopping step index of Algorithm 4 (the first `k` with `c_{k+1} ≤ c_k`). -/
noncomputable def greedyCutStopTime {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ : SignBitset n) : ℕ := by
  classical exact Nat.find (exists_greedyCut_stop A t₀)

/-- Upper bound `greedyCutStopTime A t₀ < 2^m` on the number of iterations of Algorithm 4. -/
theorem greedyCutStopTime_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t₀ : SignBitset n) :
    greedyCutStopTime A t₀ < 2 ^ m := by
  classical
  by_contra hge
  push Not at hge
  have hstrict : ∀ k < 2 ^ m,
      greedyCutVal A (greedyCutIter A t₀ k).1 (greedyCutIter A t₀ k).2 <
        greedyCutVal A (greedyCutIter A t₀ (k + 1)).1 (greedyCutIter A t₀ (k + 1)).2 := by
    intro k hk
    have hnot := Nat.find_min (exists_greedyCut_stop A t₀) (lt_of_lt_of_le hk hge)
    exact lt_of_not_ge hnot
  have hmono_lt : ∀ a b : Fin (2 ^ m + 1), a.1 < b.1 →
      greedyCutVal A (greedyCutIter A t₀ a.1).1 (greedyCutIter A t₀ a.1).2 <
        greedyCutVal A (greedyCutIter A t₀ b.1).1 (greedyCutIter A t₀ b.1).2 := by
    intro a b hab
    induction hdiff : b.1 - a.1 generalizing a b with
    | zero => omega
    | succ d ih =>
      by_cases hd : d = 0
      · have hb : b.1 = a.1 + 1 := by omega
        rw [hb]
        exact hstrict a.1 (by omega)
      · let mid : Fin (2 ^ m + 1) := ⟨a.1 + d, by omega⟩
        have h1 : greedyCutVal A (greedyCutIter A t₀ a.1).1 (greedyCutIter A t₀ a.1).2 <
            greedyCutVal A (greedyCutIter A t₀ mid.1).1 (greedyCutIter A t₀ mid.1).2 :=
          ih a mid (by dsimp [mid]; omega) (by dsimp [mid]; omega)
        have h2 : greedyCutVal A (greedyCutIter A t₀ mid.1).1 (greedyCutIter A t₀ mid.1).2 <
            greedyCutVal A (greedyCutIter A t₀ b.1).1 (greedyCutIter A t₀ b.1).2 := by
          have hb : b.1 = mid.1 + 1 := by dsimp [mid]; omega
          rw [hb]
          exact hstrict mid.1 (by dsimp [mid]; omega)
        exact lt_trans h1 h2
  let f : Fin (2 ^ m + 1) → SignBitset m := fun j ↦ (greedyCutIter A t₀ j.1).1
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hval :
        greedyCutVal A (greedyCutIter A t₀ a.1).1 (greedyCutIter A t₀ a.1).2 =
          greedyCutVal A (greedyCutIter A t₀ b.1).1 (greedyCutIter A t₀ b.1).2 := by
      rw [greedyCutVal_iter_eq_l1Norm_transpose, greedyCutVal_iter_eq_l1Norm_transpose]
      exact congrArg (fun s ↦ l1Norm (Aᵀ *ᵥ signVecToReal s)) hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ne_of_lt (hmono_lt a b hlt) hval
    · exact ne_of_gt (hmono_lt b a hgt) hval
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, card_signBitset] at hcard
  omega

/-- Algorithm 4 (`greedy_signed_cut`): given `A ∈ ℝ^{m × n}` and initial right sign vector
`t₀ ∈ σ(n)`, returns `(c_{j*}, s_{j*}, t_{j*})` at the first iteration where `c_{j*} ≤ c_{j*-1}`
(Section 3.1). -/
noncomputable def greedySignedCut {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ : SignBitset n) : ℝ × SignBitset m × SignBitset n :=
  let k := greedyCutStopTime A t₀
  let p := greedyCutIter A t₀ (k + 1)
  (greedyCutVal A p.1 p.2, p.1, p.2)

/-- The returned scalar of Algorithm 4 equals `⟨s, A t⟩` for the returned pair `(s, t)`. -/
theorem greedySignedCut_val_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (t₀ : SignBitset n) :
    (greedySignedCut A t₀).1 =
      greedyCutVal A (greedySignedCut A t₀).2.1 (greedySignedCut A t₀).2.2 := by rfl

/-- The returned scalar of Algorithm 4 is nonnegative. -/
theorem greedySignedCut_val_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ : SignBitset n) : 0 ≤ (greedySignedCut A t₀).1 :=
  greedyCutVal_iter_nonneg A t₀ (greedyCutStopTime A t₀ + 1)

/-- The returned pair `(s, t)` of Algorithm 4 is always optimal in `t` for fixed `s`:
`⟨s, A t⟩ = ‖Aᵀ s‖₁ = max_{t' ∈ σ(n)} ⟨s, A t'⟩`. -/
theorem greedySignedCut_right_optimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ : SignBitset n) :
    (greedySignedCut A t₀).1 = l1Norm (Aᵀ *ᵥ signVecToReal (greedySignedCut A t₀).2.1) ∧
      ∀ t' : SignBitset n,
        greedyCutVal A (greedySignedCut A t₀).2.1 t' ≤ (greedySignedCut A t₀).1 := by
  have heq : (greedySignedCut A t₀).1 =
      l1Norm (Aᵀ *ᵥ signVecToReal (greedySignedCut A t₀).2.1) :=
    greedyCutVal_iter_eq_l1Norm_transpose A t₀ (greedyCutStopTime A t₀ + 1)
  refine ⟨heq, fun t' ↦ ?_⟩
  rw [heq, greedyCutVal_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  exact dotProduct_signVecToReal_le_l1Norm t' _

/-- At the stopping step `k = greedyCutStopTime A t₀`, the pre-termination pair
`p = (s_k, t_k)` is bi-coordinatewise maximal in both `s` and `t`:
`⟨s_k, A t_k⟩ = ‖A t_k‖₁ = ‖Aᵀ s_k‖₁ = c_{k+1}`. -/
theorem greedySignedCut_prev_bimaximal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ : SignBitset n) :
    let k := greedyCutStopTime A t₀
    let p := greedyCutIter A t₀ k
    greedyCutVal A p.1 p.2 = (greedySignedCut A t₀).1 ∧
      greedyCutVal A p.1 p.2 = l1Norm (A *ᵥ signVecToReal p.2) ∧
      greedyCutVal A p.1 p.2 = l1Norm (Aᵀ *ᵥ signVecToReal p.1) := by
  classical
  intro k p
  have hstop : greedyCutVal A (greedyCutIter A t₀ (k + 1)).1 (greedyCutIter A t₀ (k + 1)).2 ≤
      greedyCutVal A p.1 p.2 :=
    Nat.find_spec (exists_greedyCut_stop A t₀)
  have hstep := greedyCutVal_iter_step_le A t₀ k
  have heq1 : greedyCutVal A p.1 p.2 =
      greedyCutVal A (greedyCutIter A t₀ (k + 1)).1 (greedyCutIter A t₀ (k + 1)).2 :=
    le_antisymm (le_trans hstep.1 hstep.2) hstop
  have heq2 : greedyCutVal A p.1 p.2 = l1Norm (A *ᵥ signVecToReal p.2) :=
    le_antisymm hstep.1 (le_trans hstep.2 hstop)
  have heq3 : greedyCutVal A p.1 p.2 = l1Norm (Aᵀ *ᵥ signVecToReal p.1) :=
    greedyCutVal_iter_eq_l1Norm_transpose A t₀ k
  exact ⟨heq1, heq2, heq3⟩

/-- If `Aᵀ s_{j*}` has no zero entries at termination, then the returned pair `(s_{j*}, t_{j*})`
of Algorithm 4 is also bi-coordinatewise maximal (optimal in both `s` and `t`). -/
theorem greedySignedCut_output_bimaximal_of_nonzero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ : SignBitset n)
    (hnz : ∀ j : Fin n, (Aᵀ *ᵥ signVecToReal (greedySignedCut A t₀).2.1) j ≠ 0) :
    (greedySignedCut A t₀).1 = l1Norm (A *ᵥ signVecToReal (greedySignedCut A t₀).2.2) ∧
      (greedySignedCut A t₀).1 = l1Norm (Aᵀ *ᵥ signVecToReal (greedySignedCut A t₀).2.1) := by
  classical
  set k := greedyCutStopTime A t₀
  set p := greedyCutIter A t₀ k
  set q := greedyCutIter A t₀ (k + 1)
  have hstop : greedyCutVal A q.1 q.2 ≤ greedyCutVal A p.1 p.2 :=
    Nat.find_spec (exists_greedyCut_stop A t₀)
  have hstep := greedyCutVal_iter_step_le A t₀ k
  have hsum_eq :
      signVecToReal p.2 ⬝ᵥ (Aᵀ *ᵥ signVecToReal q.1) = l1Norm (Aᵀ *ᵥ signVecToReal q.1) := by
    have hq_val : greedyCutVal A q.1 q.2 = l1Norm (Aᵀ *ᵥ signVecToReal q.1) :=
      greedyCutVal_iter_eq_l1Norm_transpose A t₀ (k + 1)
    have hq1 : q.1 = signBitsetOfVec (A *ᵥ signVecToReal p.2) := rfl
    have hmid : signVecToReal p.2 ⬝ᵥ (Aᵀ *ᵥ signVecToReal q.1) =
        l1Norm (A *ᵥ signVecToReal p.2) := by
      rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hq1]
      exact dotProduct_signBitsetOfVec _
    linarith [hstep.1, hstep.2, hstop, hq_val]
  have ht_eq : q.2 = p.2 := by
    ext j
    have hle_all : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        signVecToReal p.2 i * (Aᵀ *ᵥ signVecToReal q.1) i ≤ |(Aᵀ *ᵥ signVecToReal q.1) i| := by
      intro i _
      rw [signVecToReal_apply]
      exact signBitToReal_mul_le_abs (p.2 i) _
    have hterm_eq : signVecToReal p.2 j * (Aᵀ *ᵥ signVecToReal q.1) j =
        |(Aᵀ *ᵥ signVecToReal q.1) j| := by
      have hdiff_zero :
          ∑ i : Fin n, (|(Aᵀ *ᵥ signVecToReal q.1) i| -
            signVecToReal p.2 i * (Aᵀ *ᵥ signVecToReal q.1) i) = 0 := by
        rw [Finset.sum_sub_distrib, ← l1Norm_eq_sum]
        change l1Norm (Aᵀ *ᵥ signVecToReal q.1) -
          signVecToReal p.2 ⬝ᵥ (Aᵀ *ᵥ signVecToReal q.1) = 0
        linarith
      have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
        sub_nonneg.mpr (hle_all i hi)).mp hdiff_zero j (Finset.mem_univ j)
      linarith
    have hq2 : q.2 j = signBitOfReal ((Aᵀ *ᵥ signVecToReal q.1) j) :=
      signBitsetOfVec_apply (Aᵀ *ᵥ signVecToReal q.1) j
    rw [hq2]
    set v := (Aᵀ *ᵥ signVecToReal q.1) j
    have hv : v ≠ 0 := hnz j
    cases hpj : p.2 j
    · simp only [signVecToReal_apply, hpj, signBitToReal_false, one_mul] at hterm_eq
      have hv_nonneg : 0 ≤ v := by
        by_contra hlt
        push Not at hlt
        rw [abs_of_neg hlt] at hterm_eq
        linarith
      exact signBitOfReal_of_nonneg hv_nonneg
    · simp only [signVecToReal_apply, hpj, signBitToReal_true, neg_one_mul] at hterm_eq
      have hv_neg : v < 0 := by
        by_contra hge
        push Not at hge
        rw [abs_of_nonneg hge] at hterm_eq
        exact hv (by linarith)
      exact signBitOfReal_of_neg hv_neg
  have hleft : greedyCutVal A q.1 q.2 = l1Norm (A *ᵥ signVecToReal q.2) := by
    rw [ht_eq]
    have hq1 : q.1 = signBitsetOfVec (A *ᵥ signVecToReal p.2) := rfl
    rw [greedyCutVal_eq, hq1]
    exact dotProduct_signBitsetOfVec _
  exact ⟨hleft, greedyCutVal_iter_eq_l1Norm_transpose A t₀ (k + 1)⟩

/-- Boundary observation for Algorithm 4: when zero-entry tie-breaking occurs in `sgn`,
the returned iterate `(s_{j*}, t_{j*})` can fail left-optimality
(`⟨s_{j*}, A t_{j*}⟩ < ‖A t_{j*}‖₁`) even though the preceding iterate `(s_{j*-1}, t_{j*-1})`
is bi-coordinatewise maximal. Witnessed by `A = [[2, 1, -4], [1, 1, 0], [0, -2, 1]]` and
`t₀ = (-1, -1, -1)`, where `c₁ = c₂ = 6` while `‖A t₂‖₁ = 12`. -/
theorem greedySignedCut_zero_tiebreak_not_left_optimal :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => -4
        | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0
        | 2, 0 => 0 | 2, 1 => -2 | 2, 2 => 1
        | _, _ => 0
    let t₀ : SignBitset 3 := fun _ ↦ true
    (greedySignedCut A t₀).1 = 6 ∧
      l1Norm (A *ᵥ signVecToReal (greedySignedCut A t₀).2.2) = 12 := by
  intro A t₀
  have hAt0 : A *ᵥ signVecToReal t₀ = ![1, -2, 1] := by
    ext i; fin_cases i <;> simp [A, t₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hs1 : (greedyCutIter A t₀ 0).1 = ![false, true, false] := by
    change signBitsetOfVec (A *ᵥ signVecToReal t₀) = _
    rw [hAt0]
    ext i
    rw [signBitsetOfVec_apply]
    fin_cases i
    · exact signBitOfReal_of_nonneg (by norm_num)
    · exact signBitOfReal_of_neg (by norm_num)
    · exact signBitOfReal_of_nonneg (by norm_num)
  have hATs1 : Aᵀ *ᵥ signVecToReal (greedyCutIter A t₀ 0).1 = ![1, -2, -3] := by
    rw [hs1]
    ext j; fin_cases j <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have ht1 : (greedyCutIter A t₀ 0).2 = ![false, true, true] := by
    change signBitsetOfVec (Aᵀ *ᵥ signVecToReal (greedyCutIter A t₀ 0).1) = _
    rw [hATs1]
    ext j
    rw [signBitsetOfVec_apply]
    fin_cases j
    · exact signBitOfReal_of_nonneg (by norm_num)
    · exact signBitOfReal_of_neg (by norm_num)
    · exact signBitOfReal_of_neg (by norm_num)
  have hc1 : greedyCutVal A (greedyCutIter A t₀ 0).1 (greedyCutIter A t₀ 0).2 = 6 := by
    rw [greedyCutVal_iter_eq_l1Norm_transpose, hATs1, l1Norm_eq_sum]
    simp [Fin.sum_univ_three]
    norm_num
  have hAt1 : A *ᵥ signVecToReal (greedyCutIter A t₀ 0).2 = ![5, 0, 1] := by
    rw [ht1]
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hs2 : (greedyCutIter A t₀ 1).1 = ![false, false, false] := by
    change signBitsetOfVec (A *ᵥ signVecToReal (greedyCutIter A t₀ 0).2) = _
    rw [hAt1]
    ext i
    rw [signBitsetOfVec_apply]
    fin_cases i
    · exact signBitOfReal_of_nonneg (by norm_num)
    · exact signBitOfReal_of_nonneg (by norm_num)
    · exact signBitOfReal_of_nonneg (by norm_num)
  have hATs2 : Aᵀ *ᵥ signVecToReal (greedyCutIter A t₀ 1).1 = ![3, 0, -3] := by
    rw [hs2]
    ext j; fin_cases j <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have ht2 : (greedyCutIter A t₀ 1).2 = ![false, false, true] := by
    change signBitsetOfVec (Aᵀ *ᵥ signVecToReal (greedyCutIter A t₀ 1).1) = _
    rw [hATs2]
    ext j
    rw [signBitsetOfVec_apply]
    fin_cases j
    · exact signBitOfReal_of_nonneg (by norm_num)
    · exact signBitOfReal_of_nonneg (by norm_num)
    · exact signBitOfReal_of_neg (by norm_num)
  have hc2 : greedyCutVal A (greedyCutIter A t₀ 1).1 (greedyCutIter A t₀ 1).2 = 6 := by
    rw [greedyCutVal_iter_eq_l1Norm_transpose, hATs2, l1Norm_eq_sum]
    simp [Fin.sum_univ_three]
    norm_num
  have hstop0 : greedyCutStopTime A t₀ = 0 := by
    classical
    unfold greedyCutStopTime
    exact (Nat.find_eq_zero (exists_greedyCut_stop A t₀)).mpr (by linarith)
  have hAt2 : A *ᵥ signVecToReal (greedyCutIter A t₀ 1).2 = ![7, 2, -3] := by
    rw [ht2]
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  constructor
  · change greedyCutVal A (greedyCutIter A t₀ (greedyCutStopTime A t₀ + 1)).1
        (greedyCutIter A t₀ (greedyCutStopTime A t₀ + 1)).2 = 6
    rw [hstop0]
    exact hc2
  · change l1Norm (A *ᵥ signVecToReal (greedyCutIter A t₀ (greedyCutStopTime A t₀ + 1)).2) = 12
    rw [hstop0, hAt2, l1Norm_eq_sum]
    simp [Fin.sum_univ_three]
    norm_num

/-- Cached sparse update identity for `A t` (Section 3.1):
`A t₁ = A t₀ + A (t₁ - t₀)`. -/
theorem cached_mulVec_update {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (t₀ t₁ : SignBitset n) :
    A *ᵥ signVecToReal t₁ =
      A *ᵥ signVecToReal t₀ + A *ᵥ (signVecToReal t₁ - signVecToReal t₀) := by
  rw [← Matrix.mulVec_add, add_sub_cancel]

/-- Cached sparse update identity for `Aᵀ s` (Section 3.1):
`Aᵀ s₁ = Aᵀ s₀ + Aᵀ (s₁ - s₀)`. -/
theorem cached_transpose_mulVec_update {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (s₀ s₁ : SignBitset m) :
    Aᵀ *ᵥ signVecToReal s₁ =
      Aᵀ *ᵥ signVecToReal s₀ + Aᵀ *ᵥ (signVecToReal s₁ - signVecToReal s₀) := by
  rw [← Matrix.mulVec_add, add_sub_cancel]

/-- Difference vectors `s₁ - s₀` of sign bitsets are `{-2, 0, 2}`-valued (Section 3.1). -/
theorem signVecToReal_sub_mem {n : ℕ} (s₀ s₁ : SignBitset n) (i : Fin n) :
    (signVecToReal s₁ - signVecToReal s₀) i = -2 ∨
      (signVecToReal s₁ - signVecToReal s₀) i = 0 ∨
      (signVecToReal s₁ - signVecToReal s₀) i = 2 :=
  isSignVec_sub_mem (isSignVec_signVecToReal s₁) (isSignVec_signVecToReal s₀) i

/-! ### Section 3.2: Algorithm 5 (Greedy Signed Cut Decomposition) -/

/-- One rank-1 orthogonal projection step of Algorithm 5 on residual `R` with chosen sign
vectors `(s, t)`: `R' = R - (⟨s, R t⟩ / (m n)) · s tᵀ`. -/
noncomputable def greedyResidualStep {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ)
    (s : SignBitset m) (t : SignBitset n) : Matrix (Fin m) (Fin n) ℝ :=
  R - (greedyCutVal R s t / ((m : ℝ) * (n : ℝ))) •
    Matrix.vecMulVec (signVecToReal s) (signVecToReal t)

/-- Algorithm 5 caption (Section 3.2): the updated remainder `R_{k+1}` is orthogonal to the
1-dimensional subspace spanned by `s_{k+1} t_{k+1}ᵀ`. -/
theorem greedyStep_orthogonal {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (R : Matrix (Fin m) (Fin n) ℝ) (s : SignBitset m) (t : SignBitset n) :
    frobeniusInner (greedyResidualStep R s t)
        (Matrix.vecMulVec (signVecToReal s) (signVecToReal t)) = 0 ∧
      ∀ α : ℝ, frobeniusInner (greedyResidualStep R s t)
        (α • Matrix.vecMulVec (signVecToReal s) (signVecToReal t)) = 0 := by
  have hmn : (m : ℝ) * (n : ℝ) ≠ 0 := by
    have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have horth : frobeniusInner (greedyResidualStep R s t)
      (Matrix.vecMulVec (signVecToReal s) (signVecToReal t)) = 0 := by
    unfold greedyResidualStep
    rw [frobeniusInner_sub_left, frobeniusInner_smul_left, frobeniusInner_vecMulVec_right,
      ← frobeniusNorm_sq_eq_frobeniusInner, frobeniusNorm_sq_vecMulVec_sign, greedyCutVal_eq]
    field_simp [hmn]
    ring
  exact ⟨horth, fun α ↦ by rw [frobeniusInner_smul_right, horth, mul_zero]⟩

/-- Section 3.2 main residual identity:
`‖R_{k+1}‖_F² = ‖R_k‖_F² - c_{k+1}² / (m n)`. -/
theorem greedyStep_frobeniusNorm_sq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (R : Matrix (Fin m) (Fin n) ℝ) (s : SignBitset m) (t : SignBitset n) :
    ‖greedyResidualStep R s t‖ ^ 2 =
      ‖R‖ ^ 2 - (greedyCutVal R s t) ^ 2 / ((m : ℝ) * (n : ℝ)) := by
  have hmn : (m : ℝ) * (n : ℝ) ≠ 0 := by
    have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  unfold greedyResidualStep
  rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_sub_left, frobeniusInner_sub_right,
    frobeniusInner_sub_right, frobeniusInner_smul_left, frobeniusInner_smul_right,
    frobeniusInner_smul_right, frobeniusInner_smul_left, frobeniusInner_vecMulVec_left,
    frobeniusInner_vecMulVec_right, ← frobeniusNorm_sq_eq_frobeniusInner R,
    ← frobeniusNorm_sq_eq_frobeniusInner (Matrix.vecMulVec (signVecToReal s) (signVecToReal t)),
    frobeniusNorm_sq_vecMulVec_sign, greedyCutVal_eq]
  field_simp [hmn]
  ring

/-- Sequence of remainders `R_k` produced by Algorithm 5 given a sign-cut oracle (e.g.,
`fun R ↦ (greedySignedCut R t₀).2`). -/
noncomputable def greedyResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n) :
    ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => A
  | k + 1 =>
    let R := greedyResidual A oracle k
    let st := oracle R
    greedyResidualStep R st.1 st.2

/-- The width-`w` signed cut decomposition `(c_j / (mn), s_j, t_j)` produced by Algorithm 5. -/
noncomputable def greedyDecomp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n) (w : ℕ) :
    SignedCutDecomp m n w where
  coeffs j :=
    let R := greedyResidual A oracle j.1
    let st := oracle R
    greedyCutVal R st.1 st.2 / ((m : ℝ) * (n : ℝ))
  leftSigns j := (oracle (greedyResidual A oracle j.1)).1
  rightSigns j := (oracle (greedyResidual A oracle j.1)).2

/-- Algorithm 5 decomposition invariant: `A - ∑_{j < w} (c_j / (m n)) s_j t_jᵀ = R_w`. -/
theorem greedyDecomp_residual_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n) (w : ℕ) :
    (greedyDecomp A oracle w).residual A = greedyResidual A oracle w := by
  induction w with
  | zero =>
    rw [SignedCutDecomp.residual_eq_sub, SignedCutDecomp.approxMatrix_eq_sum]
    simp [greedyResidual]
  | succ k ih =>
    have hsum :
        (greedyDecomp A oracle (k + 1)).approxMatrix =
          (greedyDecomp A oracle k).approxMatrix +
            (greedyCutVal (greedyResidual A oracle k)
                (oracle (greedyResidual A oracle k)).1
                (oracle (greedyResidual A oracle k)).2 / ((m : ℝ) * (n : ℝ))) •
              Matrix.vecMulVec
                (signVecToReal (oracle (greedyResidual A oracle k)).1)
                (signVecToReal (oracle (greedyResidual A oracle k)).2) := by
      rw [SignedCutDecomp.approxMatrix_eq_sum, SignedCutDecomp.approxMatrix_eq_sum,
        Fin.sum_univ_castSucc]
      rfl
    rw [SignedCutDecomp.residual_eq_sub, hsum, sub_add_eq_sub_sub,
      ← SignedCutDecomp.residual_eq_sub, ih]
    rfl

/-- Telescoping squared Frobenius error of Algorithm 5 after `w` steps:
`‖R_w‖_F² = ‖A‖_F² - (∑_{k < w} c_{k+1}²) / (m n)`. -/
theorem greedyDecomp_frobeniusNorm_sq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n) (w : ℕ) :
    ‖greedyResidual A oracle w‖ ^ 2 =
      ‖A‖ ^ 2 -
        (∑ k : Fin w,
          (greedyCutVal (greedyResidual A oracle k.1)
            (oracle (greedyResidual A oracle k.1)).1
            (oracle (greedyResidual A oracle k.1)).2) ^ 2) / ((m : ℝ) * (n : ℝ)) := by
  induction w with
  | zero =>
    simp [greedyResidual]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, add_div]
    change ‖greedyResidualStep (greedyResidual A oracle k)
        (oracle (greedyResidual A oracle k)).1
        (oracle (greedyResidual A oracle k)).2‖ ^ 2 = _
    rw [greedyStep_frobeniusNorm_sq hm hn, ih]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

/-- Elementary geometric decay bound for nonnegative residual sequences satisfying a per-step
multiplicative contraction `f (k + 1) ≤ q * f k` and monotonicity `f (k + 1) ≤ f k`. -/
theorem geometricDecay_of_step {f : ℕ → ℝ} {w : ℕ} {q : ℝ}
    (hf_nonneg : ∀ k, 0 ≤ f k)
    (hf_mono : ∀ k < w, f (k + 1) ≤ f k)
    (hf_step : ∀ k < w, f (k + 1) ≤ q * f k) :
    f w ≤ q ^ w * f 0 := by
  by_cases h0 : f 0 = 0
  · have hzero : ∀ k ≤ w, f k = 0 := by
      intro k hk
      induction k with
      | zero => exact h0
      | succ j ih =>
        exact le_antisymm
          (le_trans (hf_mono j (Nat.lt_of_succ_le hk)) (le_of_eq (ih (Nat.le_of_succ_le hk))))
          (hf_nonneg _)
    rw [hzero w le_rfl, h0, mul_zero]
  · by_cases hw0 : w = 0
    · subst hw0; simp
    · have hf0_pos : 0 < f 0 := lt_of_le_of_ne (hf_nonneg 0) (Ne.symm h0)
      have hq_nonneg : 0 ≤ q := by
        have h1 : 0 ≤ q * f 0 := le_trans (hf_nonneg 1) (hf_step 0 (Nat.pos_of_ne_zero hw0))
        exact nonneg_of_mul_nonneg_left h1 hf0_pos
      have hind : ∀ k ≤ w, f k ≤ q ^ k * f 0 := by
        intro k hk
        induction k with
        | zero => simp
        | succ j ih =>
          calc
            f (j + 1) ≤ q * f j := hf_step j (Nat.lt_of_succ_le hk)
            _ ≤ q * (q ^ j * f 0) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hq_nonneg
            _ = q ^ (j + 1) * f 0 := by ring
      exact hind w le_rfl

/-- Section 3.2 exponential decay claim: if `|c_{k+1}| ≥ α ‖R_k‖_F` for all `k < w`, then
`‖R_w‖_F² ≤ (1 - α² / (m n))^w ‖A‖_F²`. -/
theorem greedyDecomp_exp_decay {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n)
    (w : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hprop : ∀ k < w,
      α * ‖greedyResidual A oracle k‖ ≤
        |greedyCutVal (greedyResidual A oracle k)
          (oracle (greedyResidual A oracle k)).1
          (oracle (greedyResidual A oracle k)).2|) :
    ‖greedyResidual A oracle w‖ ^ 2 ≤
      (1 - α ^ 2 / ((m : ℝ) * (n : ℝ))) ^ w * ‖A‖ ^ 2 := by
  have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := by
    have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  refine geometricDecay_of_step (f := fun k ↦ ‖greedyResidual A oracle k‖ ^ 2)
    (fun k ↦ sq_nonneg _) (fun k _ ↦ ?_) (fun k hk ↦ ?_)
  · change ‖greedyResidualStep (greedyResidual A oracle k)
        (oracle (greedyResidual A oracle k)).1
        (oracle (greedyResidual A oracle k)).2‖ ^ 2 ≤ _
    rw [greedyStep_frobeniusNorm_sq hm hn]
    have hnn : 0 ≤ (greedyCutVal (greedyResidual A oracle k)
        (oracle (greedyResidual A oracle k)).1
        (oracle (greedyResidual A oracle k)).2) ^ 2 / ((m : ℝ) * (n : ℝ)) := by positivity
    linarith
  · change ‖greedyResidualStep (greedyResidual A oracle k)
        (oracle (greedyResidual A oracle k)).1
        (oracle (greedyResidual A oracle k)).2‖ ^ 2 ≤ _
    rw [greedyStep_frobeniusNorm_sq hm hn]
    have hsq : (α * ‖greedyResidual A oracle k‖) ^ 2 ≤
        (greedyCutVal (greedyResidual A oracle k)
          (oracle (greedyResidual A oracle k)).1
          (oracle (greedyResidual A oracle k)).2) ^ 2 := by
      simpa [sq, sq_abs] using mul_self_le_mul_self (mul_nonneg hα (norm_nonneg _)) (hprop k hk)
    have hdiv : (α * ‖greedyResidual A oracle k‖) ^ 2 / ((m : ℝ) * (n : ℝ)) ≤
        (greedyCutVal (greedyResidual A oracle k)
          (oracle (greedyResidual A oracle k)).1
          (oracle (greedyResidual A oracle k)).2) ^ 2 / ((m : ℝ) * (n : ℝ)) :=
      div_le_div_of_nonneg_right hsq (le_of_lt hmn_pos)
    have hrhs : ‖greedyResidual A oracle k‖ ^ 2 -
        (α * ‖greedyResidual A oracle k‖) ^ 2 / ((m : ℝ) * (n : ℝ)) =
        (1 - α ^ 2 / ((m : ℝ) * (n : ℝ))) * ‖greedyResidual A oracle k‖ ^ 2 := by ring
    linarith


/-- Unconditional exponential decay when the oracle returns a `γ`-approximation to the
signed cut norm `‖R_k‖_■` (using `‖R_k‖_F ≤ ‖R_k‖_■`). -/
theorem approxCut_greedyDecomp_exp_decay {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n)
    (w : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (happrox : ∀ k < w,
      γ * signedCutNorm (greedyResidual A oracle k) ≤
        |greedyCutVal (greedyResidual A oracle k)
          (oracle (greedyResidual A oracle k)).1
          (oracle (greedyResidual A oracle k)).2|) :
    ‖greedyResidual A oracle w‖ ^ 2 ≤
      (1 - γ ^ 2 / ((m : ℝ) * (n : ℝ))) ^ w * ‖A‖ ^ 2 :=
  greedyDecomp_exp_decay hm hn A oracle w hγ fun k hk ↦
    le_trans (mul_le_mul_of_nonneg_left (frobeniusNorm_le_signedCutNorm _) hγ) (happrox k hk)

/-- Delayed-flush implicit residual representation (Section 3.2): storing `R_k` implicitly as
`(R', S, C, T)` with `R_k = R' + S C Tᵀ` yields the exact same matrix as subtracting a batch
of rank-1 updates from `R'`. -/
theorem delayedFlush_residual_eq {m n b : ℕ} (R' : Matrix (Fin m) (Fin n) ℝ)
    (B : SignedCutDecomp m n b) :
    R' + B.leftMatrix * B.diagMatrix * B.rightMatrixᵀ =
      R' + ∑ j : Fin b, B.coeffs j •
        Matrix.vecMulVec (signVecToReal (B.leftSigns j)) (signVecToReal (B.rightSigns j)) := by
  rw [B.matrixForm_eq_approxMatrix, SignedCutDecomp.approxMatrix_eq_sum]

/-! ### Section 3.3: Algorithm 6 (Least Squares Corrections) -/

/-- The design linear operator `X_w : ℝ^w → ℝ^{m × n}` sending the `j`-th standard basis vector
to `s_j t_jᵀ` (identified with `EuclideanSpace ℝ (Fin m × Fin n)`, Section 3.3). -/
def matrixDesignOp {m n w : ℕ} (leftSigns : Fin w → SignBitset m)
    (rightSigns : Fin w → SignBitset n) :
    EuclideanSpace ℝ (Fin w) →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun c := ∑ j : Fin w, c.ofLp j •
    toMatrixEuclidean (Matrix.vecMulVec (signVecToReal (leftSigns j))
      (signVecToReal (rightSigns j)))
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [Finset.smul_sum, mul_smul]

/-- `matrixDesignOp` agrees with `toMatrixEuclidean` of `SignedCutDecomp.approxMatrix`. -/
theorem matrixDesignOp_eq_toMatrixEuclidean {m n w : ℕ}
    (leftSigns : Fin w → SignBitset m) (rightSigns : Fin w → SignBitset n)
    (c : Fin w → ℝ) :
    matrixDesignOp leftSigns rightSigns (WithLp.toLp 2 c) =
      toMatrixEuclidean (SignedCutDecomp.mk c leftSigns rightSigns).approxMatrix := by
  change (∑ j : Fin w, c j •
    toMatrixEuclidean (Matrix.vecMulVec (signVecToReal (leftSigns j))
      (signVecToReal (rightSigns j)))) = _
  rw [SignedCutDecomp.approxMatrix_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]

/-- The `w × w` Gram matrix `X_wᵀ X_w`, with `(i, j)`-entry `⟨s_i, s_j⟩ ⟨t_i, t_j⟩`
(Section 3.3). -/
def matrixGram {m n w : ℕ} (leftSigns : Fin w → SignBitset m)
    (rightSigns : Fin w → SignBitset n) : Matrix (Fin w) (Fin w) ℝ :=
  Matrix.of fun i j ↦
    (signVecToReal (leftSigns i) ⬝ᵥ signVecToReal (leftSigns j)) *
      (signVecToReal (rightSigns i) ⬝ᵥ signVecToReal (rightSigns j))

/-- The right-hand side vector `X_wᵀ A ∈ ℝ^w`, with `j`-th entry `⟨s_j, A t_j⟩`
(Section 3.3). -/
def matrixRhs {m n w : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (leftSigns : Fin w → SignBitset m) (rightSigns : Fin w → SignBitset n) : Fin w → ℝ :=
  fun j ↦ signVecToReal (leftSigns j) ⬝ᵥ (A *ᵥ signVecToReal (rightSigns j))

/-- Normal-equation algebraic identity: for every `j`,
`((X_wᵀ X_w) c - X_wᵀ A)_j = -⟨s_j t_jᵀ, A - ∑_k c_k s_k t_kᵀ⟩_F`. -/
theorem matrixGram_mulVec_sub_rhs {m n w : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (leftSigns : Fin w → SignBitset m) (rightSigns : Fin w → SignBitset n)
    (c : Fin w → ℝ) (j : Fin w) :
    (matrixGram leftSigns rightSigns *ᵥ c) j - matrixRhs A leftSigns rightSigns j =
      -frobeniusInner
        (Matrix.vecMulVec (signVecToReal (leftSigns j)) (signVecToReal (rightSigns j)))
        ((SignedCutDecomp.mk c leftSigns rightSigns).residual A) := by
  rw [SignedCutDecomp.residual_eq_sub, SignedCutDecomp.approxMatrix_eq_sum,
    frobeniusInner_sub_right, frobeniusInner_sum_right, frobeniusInner_vecMulVec_left]
  have hsum :
      (∑ k : Fin w, frobeniusInner
        (Matrix.vecMulVec (signVecToReal (leftSigns j)) (signVecToReal (rightSigns j)))
        (c k • Matrix.vecMulVec (signVecToReal (leftSigns k))
          (signVecToReal (rightSigns k)))) =
      ∑ k : Fin w,
        (signVecToReal (leftSigns j) ⬝ᵥ signVecToReal (leftSigns k)) *
          (signVecToReal (rightSigns j) ⬝ᵥ signVecToReal (rightSigns k)) * c k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [frobeniusInner_smul_right, frobeniusInner_vecMulVec_vecMulVec]
    ring
  rw [hsum]
  have hgram :
      (matrixGram leftSigns rightSigns *ᵥ c) j =
        ∑ k : Fin w,
          (signVecToReal (leftSigns j) ⬝ᵥ signVecToReal (leftSigns k)) *
            (signVecToReal (rightSigns j) ⬝ᵥ signVecToReal (rightSigns k)) * c k := by
    rfl
  rw [hgram]
  change _ - signVecToReal (leftSigns j) ⬝ᵥ (A *ᵥ signVecToReal (rightSigns j)) = _
  ring

/-- Algorithm 6 caption (Section 3.3): `c*` minimizes `‖A - S_w diag(c) T_wᵀ‖_F` if and only if
the residual `R = A - S_w diag(c*) T_wᵀ` is orthogonal to every `s_j t_jᵀ` (equivalently to
`span {s₁ t₁ᵀ, ..., s_w t_wᵀ}`). -/
theorem leastSquares_iff_orthogonal {m n w : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (leftSigns : Fin w → SignBitset m) (rightSigns : Fin w → SignBitset n) (cOpt : Fin w → ℝ) :
    (∀ c : Fin w → ℝ,
        ‖(SignedCutDecomp.mk cOpt leftSigns rightSigns).residual A‖ ≤
          ‖(SignedCutDecomp.mk c leftSigns rightSigns).residual A‖) ↔
      (∀ j : Fin w,
        frobeniusInner
          (Matrix.vecMulVec (signVecToReal (leftSigns j)) (signVecToReal (rightSigns j)))
          ((SignedCutDecomp.mk cOpt leftSigns rightSigns).residual A) = 0) := by
  set R := (SignedCutDecomp.mk cOpt leftSigns rightSigns).residual A
  constructor
  · intro hmin j
    by_contra hne
    set U := Matrix.vecMulVec (signVecToReal (leftSigns j)) (signVecToReal (rightSigns j))
    set α := frobeniusInner U R
    have hα : α ≠ 0 := hne
    have hUpos : 0 < ‖U‖ ^ 2 := by
      have hU0 : ‖U‖ ^ 2 ≠ 0 := by
        intro hz
        have hUeq : U = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg U])
        apply hα
        dsimp only [α]
        rw [hUeq]
        simp [frobeniusInner_eq_sum]
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hU0)
    let δ : ℝ := α / ‖U‖ ^ 2
    let c' : Fin w → ℝ := Function.update cOpt j (cOpt j + δ)
    have hres' : (SignedCutDecomp.mk c' leftSigns rightSigns).residual A = R - δ • U := by
      rw [SignedCutDecomp.residual_eq_sub, SignedCutDecomp.approxMatrix_eq_sum]
      have hdiff :
          (∑ k : Fin w, c' k • Matrix.vecMulVec (signVecToReal (leftSigns k))
              (signVecToReal (rightSigns k))) -
          (∑ k : Fin w, cOpt k • Matrix.vecMulVec (signVecToReal (leftSigns k))
              (signVecToReal (rightSigns k))) = δ • U := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ k : Fin w,
            c' k • Matrix.vecMulVec (signVecToReal (leftSigns k))
                (signVecToReal (rightSigns k)) -
            cOpt k • Matrix.vecMulVec (signVecToReal (leftSigns k))
                (signVecToReal (rightSigns k)) =
            if k = j then δ • U else 0 := by
          intro k
          by_cases hk : k = j
          · subst hk
            simp [c', U, add_smul]
          · simp [c', hk]
        simp_rw [hterm]
        simp
      have hsum' :
          (∑ k : Fin w, c' k • Matrix.vecMulVec (signVecToReal (leftSigns k))
              (signVecToReal (rightSigns k))) =
          (∑ k : Fin w, cOpt k • Matrix.vecMulVec (signVecToReal (leftSigns k))
              (signVecToReal (rightSigns k))) + δ • U := by
        rw [← hdiff, add_sub_cancel]
      rw [hsum', sub_add_eq_sub_sub, ← SignedCutDecomp.approxMatrix_eq_sum
        (SignedCutDecomp.mk cOpt leftSigns rightSigns), ← SignedCutDecomp.residual_eq_sub]
    have hsq' : ‖(SignedCutDecomp.mk c' leftSigns rightSigns).residual A‖ ^ 2 =
        ‖R‖ ^ 2 - α ^ 2 / ‖U‖ ^ 2 := by
      rw [hres', frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_sub_left,
        frobeniusInner_sub_right, frobeniusInner_sub_right, frobeniusInner_smul_left,
        frobeniusInner_smul_right, frobeniusInner_smul_right, frobeniusInner_smul_left,
        frobeniusInner_comm R U, ← frobeniusNorm_sq_eq_frobeniusInner R,
        ← frobeniusNorm_sq_eq_frobeniusInner U]
      dsimp only [δ, α]
      have hneU : ‖U‖ ^ 2 ≠ 0 := ne_of_gt hUpos
      field_simp [hneU]
      ring
    have hlt : ‖(SignedCutDecomp.mk c' leftSigns rightSigns).residual A‖ ^ 2 < ‖R‖ ^ 2 := by
      rw [hsq']
      have hpos : 0 < α ^ 2 / ‖U‖ ^ 2 := div_pos (sq_pos_of_ne_zero hα) hUpos
      linarith
    have hle := hmin c'
    nlinarith [norm_nonneg R, norm_nonneg ((SignedCutDecomp.mk c' leftSigns rightSigns).residual A)]
  · intro horth c
    let diff : Matrix (Fin m) (Fin n) ℝ :=
      (SignedCutDecomp.mk cOpt leftSigns rightSigns).approxMatrix -
        (SignedCutDecomp.mk c leftSigns rightSigns).approxMatrix
    have hsplit : (SignedCutDecomp.mk c leftSigns rightSigns).residual A = R + diff := by
      rw [SignedCutDecomp.residual_eq_sub]
      dsimp only [R, diff]
      rw [SignedCutDecomp.residual_eq_sub]
      abel
    have hinner0 : frobeniusInner R diff = 0 := by
      have hdiff_eq : diff =
          ∑ j : Fin w, (cOpt j - c j) •
            Matrix.vecMulVec (signVecToReal (leftSigns j)) (signVecToReal (rightSigns j)) := by
        dsimp only [diff]
        rw [SignedCutDecomp.approxMatrix_eq_sum, SignedCutDecomp.approxMatrix_eq_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
      rw [hdiff_eq, frobeniusInner_sum_right]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [frobeniusInner_smul_right, frobeniusInner_comm, horth j, mul_zero]
    have hsq : ‖(SignedCutDecomp.mk c leftSigns rightSigns).residual A‖ ^ 2 =
        ‖R‖ ^ 2 + ‖diff‖ ^ 2 := by
      rw [hsplit, frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_add_left,
        frobeniusInner_add_right, frobeniusInner_add_right, frobeniusInner_comm diff R, hinner0,
        ← frobeniusNorm_sq_eq_frobeniusInner R, ← frobeniusNorm_sq_eq_frobeniusInner diff]
      ring
    nlinarith [norm_nonneg R, norm_nonneg ((SignedCutDecomp.mk c leftSigns rightSigns).residual A),
      sq_nonneg ‖diff‖]

/-- Section 3.3 normal equation characterization: `c*` solves the least-squares problem in
Algorithm 6 if and only if `(X_wᵀ X_w) c* = X_wᵀ A`. -/
theorem leastSquares_iff_normal_eq {m n w : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (leftSigns : Fin w → SignBitset m) (rightSigns : Fin w → SignBitset n) (cOpt : Fin w → ℝ) :
    (∀ c : Fin w → ℝ,
        ‖(SignedCutDecomp.mk cOpt leftSigns rightSigns).residual A‖ ≤
          ‖(SignedCutDecomp.mk c leftSigns rightSigns).residual A‖) ↔
      matrixGram leftSigns rightSigns *ᵥ cOpt = matrixRhs A leftSigns rightSigns := by
  rw [leastSquares_iff_orthogonal]
  constructor
  · intro horth
    ext j
    have h := matrixGram_mulVec_sub_rhs A leftSigns rightSigns cOpt j
    rw [horth j, neg_zero] at h
    linarith
  · intro hnorm j
    have h := matrixGram_mulVec_sub_rhs A leftSigns rightSigns cOpt j
    have hj : (matrixGram leftSigns rightSigns *ᵥ cOpt) j = matrixRhs A leftSigns rightSigns j :=
      congrFun hnorm j
    linarith

/-- Existence of a least-squares minimizer `c* ∈ ℝ^w` (via orthogonal projection onto the
finite-dimensional subspace `range(X_w) ⊆ ℝ^{m × n}`, Section 3.3). -/
theorem exists_leastSquares_minimizer {m n w : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (leftSigns : Fin w → SignBitset m) (rightSigns : Fin w → SignBitset n) :
    ∃ cOpt : Fin w → ℝ,
      (∀ c : Fin w → ℝ,
        ‖(SignedCutDecomp.mk cOpt leftSigns rightSigns).residual A‖ ≤
          ‖(SignedCutDecomp.mk c leftSigns rightSigns).residual A‖) ∧
      toMatrixEuclidean ((SignedCutDecomp.mk cOpt leftSigns rightSigns).residual A) =
        (LinearMap.range (matrixDesignOp leftSigns rightSigns))ᗮ.starProjection
          (toMatrixEuclidean A) := by
  set X := matrixDesignOp leftSigns rightSigns
  set K := LinearMap.range X
  have hmem : K.starProjection (toMatrixEuclidean A) ∈ K :=
    Submodule.starProjection_apply_mem K (toMatrixEuclidean A)
  obtain ⟨cVec, hcVec⟩ := LinearMap.mem_range.mp hmem
  refine ⟨cVec.ofLp, ?_, ?_⟩
  · rw [leastSquares_iff_orthogonal]
    intro j
    have horth_K :
        toMatrixEuclidean A - K.starProjection (toMatrixEuclidean A) ∈ Kᗮ :=
      Submodule.sub_starProjection_mem_orthogonal (toMatrixEuclidean A)
    have hUj : toMatrixEuclidean
        (Matrix.vecMulVec (signVecToReal (leftSigns j)) (signVecToReal (rightSigns j))) ∈ K := by
      refine ⟨WithLp.toLp 2 (Pi.single j (1 : ℝ)), ?_⟩
      change ∑ i : Fin w, (Pi.single j (1 : ℝ) : Fin w → ℝ) i • _ = _
      simp [Pi.single_apply]
    have hres_eq :
        toMatrixEuclidean ((SignedCutDecomp.mk cVec.ofLp leftSigns rightSigns).residual A) =
          toMatrixEuclidean A - K.starProjection (toMatrixEuclidean A) := by
      rw [SignedCutDecomp.residual_eq_sub, map_sub, ← matrixDesignOp_eq_toMatrixEuclidean]
      exact congrArg (toMatrixEuclidean A - ·) hcVec
    rw [frobeniusInner_eq_inner_euclidean, hres_eq]
    exact horth_K _ hUj
  · have hproj :
        toMatrixEuclidean A - K.starProjection (toMatrixEuclidean A) =
          Kᗮ.starProjection (toMatrixEuclidean A) := by
      have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := K)
        (toMatrixEuclidean A)
      exact (eq_sub_of_add_eq' hsum).symm
    rw [SignedCutDecomp.residual_eq_sub, map_sub, ← matrixDesignOp_eq_toMatrixEuclidean]
    change toMatrixEuclidean A - X cVec = _
    rw [hcVec, hproj]

/-- Monotonicity of least-squares error: appending another sign rank-1 term `(s_{w+1}, t_{w+1})`
never increases the optimal Frobenius residual norm (Section 3.3). -/
theorem leastSquares_residual_monotone {m n w : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (leftSigns : Fin (w + 1) → SignBitset m) (rightSigns : Fin (w + 1) → SignBitset n)
    (cPrev : Fin w → ℝ) (cNext : Fin (w + 1) → ℝ)
    (hmin : ∀ c : Fin (w + 1) → ℝ,
      ‖(SignedCutDecomp.mk cNext leftSigns rightSigns).residual A‖ ≤
        ‖(SignedCutDecomp.mk c leftSigns rightSigns).residual A‖) :
    ‖(SignedCutDecomp.mk cNext leftSigns rightSigns).residual A‖ ≤
      ‖(SignedCutDecomp.mk cPrev (fun j ↦ leftSigns j.castSucc)
        (fun j ↦ rightSigns j.castSucc)).residual A‖ := by
  let cPad : Fin (w + 1) → ℝ := Fin.snoc cPrev 0
  have hpad :
      (SignedCutDecomp.mk cPad leftSigns rightSigns).residual A =
        (SignedCutDecomp.mk cPrev (fun j ↦ leftSigns j.castSucc)
          (fun j ↦ rightSigns j.castSucc)).residual A := by
    rw [SignedCutDecomp.residual_eq_sub, SignedCutDecomp.residual_eq_sub,
      SignedCutDecomp.approxMatrix_eq_sum, SignedCutDecomp.approxMatrix_eq_sum,
      Fin.sum_univ_castSucc]
    simp [cPad]
  rw [← hpad]
  exact hmin cPad

/-- Section 3.3, Explanation 1: if the previous coefficients `c₁, ..., c_k` are held fixed and
only `c_{k+1}` varies, then Algorithm 6 produces the exact same update and remainder as
Algorithm 5. -/
theorem leastSquares_single_var_eq_greedy {m n k : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (prev : SignedCutDecomp m n k)
    (s : SignBitset m) (t : SignBitset n) :
    let R := prev.residual A
    let αOpt := greedyCutVal R s t / ((m : ℝ) * (n : ℝ))
    (∀ α : ℝ,
      ‖greedyResidualStep R s t‖ ≤
        ‖R - α • Matrix.vecMulVec (signVecToReal s) (signVecToReal t)‖) ∧
      R - αOpt • Matrix.vecMulVec (signVecToReal s) (signVecToReal t) =
        greedyResidualStep R s t := by
  intro R αOpt
  refine ⟨fun α ↦ ?_, rfl⟩
  have hmn : 0 < (m : ℝ) * (n : ℝ) := by
    have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hU := Matrix.vecMulVec (signVecToReal s) (signVecToReal t)
  have hsplit : R - α • Matrix.vecMulVec (signVecToReal s) (signVecToReal t) =
      greedyResidualStep R s t +
        (αOpt - α) • Matrix.vecMulVec (signVecToReal s) (signVecToReal t) := by
    unfold greedyResidualStep
    dsimp only [αOpt]
    rw [sub_smul]
    abel
  have horth := (greedyStep_orthogonal hm hn R s t).2 (αOpt - α)
  have hsq :
      ‖R - α • Matrix.vecMulVec (signVecToReal s) (signVecToReal t)‖ ^ 2 =
        ‖greedyResidualStep R s t‖ ^ 2 +
          ‖(αOpt - α) • Matrix.vecMulVec (signVecToReal s) (signVecToReal t)‖ ^ 2 := by
    rw [hsplit, frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_add_left,
      frobeniusInner_add_right, frobeniusInner_add_right,
      frobeniusInner_comm ((αOpt - α) • Matrix.vecMulVec (signVecToReal s) (signVecToReal t))
        (greedyResidualStep R s t),
      horth, ← frobeniusNorm_sq_eq_frobeniusInner, ← frobeniusNorm_sq_eq_frobeniusInner]
    ring
  nlinarith [norm_nonneg (greedyResidualStep R s t),
    norm_nonneg (R - α • Matrix.vecMulVec (signVecToReal s) (signVecToReal t)),
    sq_nonneg ‖(αOpt - α) • Matrix.vecMulVec (signVecToReal s) (signVecToReal t)‖]

/-- Algorithm 6 never has larger Frobenius error than Algorithm 5 on the same sign vectors. -/
theorem leastSquares_le_greedy {m n w : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n)
    (cOpt : Fin w → ℝ)
    (hmin : ∀ c : Fin w → ℝ,
      ‖(SignedCutDecomp.mk cOpt (greedyDecomp A oracle w).leftSigns
          (greedyDecomp A oracle w).rightSigns).residual A‖ ≤
        ‖(SignedCutDecomp.mk c (greedyDecomp A oracle w).leftSigns
          (greedyDecomp A oracle w).rightSigns).residual A‖) :
    ‖(SignedCutDecomp.mk cOpt (greedyDecomp A oracle w).leftSigns
        (greedyDecomp A oracle w).rightSigns).residual A‖ ≤
      ‖greedyResidual A oracle w‖ := by
  rw [← greedyDecomp_residual_eq A oracle w]
  exact hmin (greedyDecomp A oracle w).coeffs

/-- Section 3.3, Explanation 2: when the rank-1 sign matrices `s_j t_jᵀ` are pairwise
Frobenius-orthogonal, the Gram matrix is `(m n) I_w`, the unique least-squares coefficients
are `c*_j = ⟨s_j, A t_j⟩ / (m n)`, and Algorithm 5 produces the exact same coefficients and
residual as Algorithm 6. -/
theorem leastSquares_eq_greedy_of_pairwise_orthogonal {m n w : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n)
    (horth : ∀ i j : Fin w, i ≠ j →
      frobeniusInner
        (Matrix.vecMulVec (signVecToReal ((greedyDecomp A oracle w).leftSigns i))
          (signVecToReal ((greedyDecomp A oracle w).rightSigns i)))
        (Matrix.vecMulVec (signVecToReal ((greedyDecomp A oracle w).leftSigns j))
          (signVecToReal ((greedyDecomp A oracle w).rightSigns j))) = 0) :
    let D := greedyDecomp A oracle w
    (∀ j : Fin w, D.coeffs j =
      greedyCutVal A (D.leftSigns j) (D.rightSigns j) / ((m : ℝ) * (n : ℝ))) ∧
    (∀ c : Fin w → ℝ,
      ‖D.residual A‖ ≤ ‖(SignedCutDecomp.mk c D.leftSigns D.rightSigns).residual A‖) := by
  intro D
  have hcoeff : ∀ j : Fin w,
      D.coeffs j = greedyCutVal A (D.leftSigns j) (D.rightSigns j) / ((m : ℝ) * (n : ℝ)) := by
    intro j
    have hres_j : greedyResidual A oracle j.1 =
        A - ∑ i : Fin j.1,
          D.coeffs ⟨i.1, lt_trans i.2 j.2⟩ •
            Matrix.vecMulVec (signVecToReal (D.leftSigns ⟨i.1, lt_trans i.2 j.2⟩))
              (signVecToReal (D.rightSigns ⟨i.1, lt_trans i.2 j.2⟩)) := by
      rw [← greedyDecomp_residual_eq A oracle j.1, SignedCutDecomp.residual_eq_sub,
        SignedCutDecomp.approxMatrix_eq_sum]
      rfl
    have hval_eq :
        greedyCutVal (greedyResidual A oracle j.1) (D.leftSigns j) (D.rightSigns j) =
          greedyCutVal A (D.leftSigns j) (D.rightSigns j) := by
      rw [greedyCutVal_eq, greedyCutVal_eq, ← frobeniusInner_vecMulVec_left,
        ← frobeniusInner_vecMulVec_left, hres_j, frobeniusInner_sub_right,
        frobeniusInner_sum_right]
      have hzero :
          (∑ i : Fin j.1, frobeniusInner
            (Matrix.vecMulVec (signVecToReal (D.leftSigns j)) (signVecToReal (D.rightSigns j)))
            (D.coeffs ⟨i.1, lt_trans i.2 j.2⟩ •
              Matrix.vecMulVec (signVecToReal (D.leftSigns ⟨i.1, lt_trans i.2 j.2⟩))
                (signVecToReal (D.rightSigns ⟨i.1, lt_trans i.2 j.2⟩)))) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [frobeniusInner_smul_right]
        have hne : j ≠ ⟨i.1, lt_trans i.2 j.2⟩ := fun heq ↦
          ne_of_gt i.2 (congrArg Fin.val heq)
        rw [horth j ⟨i.1, lt_trans i.2 j.2⟩ hne, mul_zero]
      linarith
    change greedyCutVal (greedyResidual A oracle j.1) (D.leftSigns j) (D.rightSigns j) /
      ((m : ℝ) * (n : ℝ)) = _
    rw [hval_eq]
  refine ⟨hcoeff, ?_⟩
  have hDmk : D = SignedCutDecomp.mk D.coeffs D.leftSigns D.rightSigns := rfl
  rw [hDmk, leastSquares_iff_normal_eq]
  ext i
  change ∑ j : Fin w,
      (signVecToReal (D.leftSigns i) ⬝ᵥ signVecToReal (D.leftSigns j)) *
        (signVecToReal (D.rightSigns i) ⬝ᵥ signVecToReal (D.rightSigns j)) * D.coeffs j =
      signVecToReal (D.leftSigns i) ⬝ᵥ (A *ᵥ signVecToReal (D.rightSigns i))
  have hdiag : ∀ j : Fin w,
      (signVecToReal (D.leftSigns i) ⬝ᵥ signVecToReal (D.leftSigns j)) *
        (signVecToReal (D.rightSigns i) ⬝ᵥ signVecToReal (D.rightSigns j)) * D.coeffs j =
      if j = i then greedyCutVal A (D.leftSigns i) (D.rightSigns i) else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      have hmn : (m : ℝ) * (n : ℝ) ≠ 0 := by
        have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        positivity
      simp only [↓reduceIte]
      rw [dotProduct_signVecToReal_self, dotProduct_signVecToReal_self, hcoeff j]
      field_simp [hmn]
    · simp only [hji, ↓reduceIte]
      have h0 := horth i j (Ne.symm hji)
      rw [frobeniusInner_vecMulVec_vecMulVec] at h0
      rw [h0, zero_mul]
  simp_rw [hdiag]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte, greedyCutVal_eq]

/-- Full iterative Algorithm 6 (`least_squares_decomposition`, Section 3.3): starting from empty
factors at width `0`, repeatedly queries `oracle` on the current least-squares residual
`R_k = A - S_k diag(c_k) T_kᵀ`, appends `(s_{k+1}, t_{k+1})`, and updates `c_{k+1}` to a
global least-squares minimizer of `‖A - S_{k+1} diag(c) T_{k+1}ᵀ‖_F`. -/
noncomputable def leastSquaresDecomp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n) :
    (w : ℕ) → SignedCutDecomp m n w
  | 0 => ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  | k + 1 =>
    let prev := leastSquaresDecomp A oracle k
    let st := oracle (prev.residual A)
    let leftNext := Fin.snoc prev.leftSigns st.1
    let rightNext := Fin.snoc prev.rightSigns st.2
    ⟨Classical.choose (exists_leastSquares_minimizer A leftNext rightNext), leftNext, rightNext⟩

/-- The `w`-th residual matrix `R_w = A - S_w diag(c_w) T_wᵀ` produced by Algorithm 6. -/
noncomputable def leastSquaresResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n) (w : ℕ) :
    Matrix (Fin m) (Fin n) ℝ :=
  (leastSquaresDecomp A oracle w).residual A

/-- At every width `w`, Algorithm 6 produces least-squares optimal coefficients `c_w` and its
residual `R_w` is the orthogonal projection of `A` onto `range(X_w)ᗮ` (Section 3.3). -/
theorem leastSquaresDecomp_optimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n) (w : ℕ) :
    (∀ c : Fin w → ℝ,
      ‖(leastSquaresDecomp A oracle w).residual A‖ ≤
        ‖(SignedCutDecomp.mk c (leastSquaresDecomp A oracle w).leftSigns
          (leastSquaresDecomp A oracle w).rightSigns).residual A‖) ∧
    toMatrixEuclidean ((leastSquaresDecomp A oracle w).residual A) =
      (LinearMap.range (matrixDesignOp (leastSquaresDecomp A oracle w).leftSigns
        (leastSquaresDecomp A oracle w).rightSigns))ᗮ.starProjection
        (toMatrixEuclidean A) := by
  cases w with
  | zero =>
    constructor
    · intro c
      have hc : c = (leastSquaresDecomp A oracle 0).coeffs := Subsingleton.elim _ _
      rw [hc]
    · have hres0 : (leastSquaresDecomp A oracle 0).residual A = A := by
        simp [leastSquaresDecomp, SignedCutDecomp.residual_eq_sub,
          SignedCutDecomp.approxMatrix_eq_sum]
      rw [hres0]
      refine (Submodule.starProjection_eq_self_iff.mpr ?_).symm
      rintro v ⟨c, rfl⟩
      have hc : c = 0 := Subsingleton.elim _ _
      simp [hc]
  | succ k =>
    exact Classical.choose_spec
      (exists_leastSquares_minimizer A
        (Fin.snoc (leastSquaresDecomp A oracle k).leftSigns
          (oracle ((leastSquaresDecomp A oracle k).residual A)).1)
        (Fin.snoc (leastSquaresDecomp A oracle k).rightSigns
          (oracle ((leastSquaresDecomp A oracle k).residual A)).2))

/-- At every width `w`, the coefficients and residual of Algorithm 6 satisfy the normal equations
`(X_wᵀ X_w) c_w = X_wᵀ A` and orthogonality `⟨s_j t_jᵀ, R_w⟩_F = 0`. -/
theorem leastSquaresDecomp_normal_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n) (w : ℕ) :
    let D := leastSquaresDecomp A oracle w
    matrixGram D.leftSigns D.rightSigns *ᵥ D.coeffs = matrixRhs A D.leftSigns D.rightSigns ∧
      ∀ j : Fin w,
        frobeniusInner
          (Matrix.vecMulVec (signVecToReal (D.leftSigns j)) (signVecToReal (D.rightSigns j)))
          (D.residual A) = 0 := by
  intro D
  have hopt := (leastSquaresDecomp_optimal A oracle w).1
  refine ⟨?_, ?_⟩
  · exact (leastSquares_iff_normal_eq A D.leftSigns D.rightSigns D.coeffs).mp hopt
  · exact (leastSquares_iff_orthogonal A D.leftSigns D.rightSigns D.coeffs).mp hopt

/-- Monotonicity of Algorithm 6 across iterations: `‖R_{w+1}‖_F ≤ ‖R_w‖_F`. -/
theorem leastSquaresDecomp_residual_monotone {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n) (w : ℕ) :
    ‖leastSquaresResidual A oracle (w + 1)‖ ≤ ‖leastSquaresResidual A oracle w‖ := by
  unfold leastSquaresResidual
  have hmono := leastSquares_residual_monotone A
    (leastSquaresDecomp A oracle (w + 1)).leftSigns
    (leastSquaresDecomp A oracle (w + 1)).rightSigns
    (leastSquaresDecomp A oracle w).coeffs
    (leastSquaresDecomp A oracle (w + 1)).coeffs
    (leastSquaresDecomp_optimal A oracle (w + 1)).1
  have hl :
      (fun j : Fin w ↦ (leastSquaresDecomp A oracle (w + 1)).leftSigns j.castSucc) =
        (leastSquaresDecomp A oracle w).leftSigns := by
    ext j i
    simp only [leastSquaresDecomp, Fin.snoc_castSucc]
  have hr :
      (fun j : Fin w ↦ (leastSquaresDecomp A oracle (w + 1)).rightSigns j.castSucc) =
        (leastSquaresDecomp A oracle w).rightSigns := by
    ext j i
    simp only [leastSquaresDecomp, Fin.snoc_castSucc]
  rw [hl, hr] at hmono
  exact hmono

/-- At every step `k`, Algorithm 6 achieves residual norm at most one Algorithm 5 greedy step
applied to `R_k`. -/
theorem leastSquaresDecomp_step_le_greedyStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n) (k : ℕ) :
    let R := leastSquaresResidual A oracle k
    let st := oracle R
    ‖leastSquaresResidual A oracle (k + 1)‖ ≤ ‖greedyResidualStep R st.1 st.2‖ := by
  intro R st
  let prev := leastSquaresDecomp A oracle k
  let α := greedyCutVal R st.1 st.2 / ((m : ℝ) * (n : ℝ))
  let cTry : Fin (k + 1) → ℝ := Fin.snoc prev.coeffs α
  have hl : (leastSquaresDecomp A oracle (k + 1)).leftSigns =
      Fin.snoc prev.leftSigns st.1 := by
    simp only [leastSquaresDecomp, prev, st, R, leastSquaresResidual]
  have hr : (leastSquaresDecomp A oracle (k + 1)).rightSigns =
      Fin.snoc prev.rightSigns st.2 := by
    simp only [leastSquaresDecomp, prev, st, R, leastSquaresResidual]
  have htry :
      (SignedCutDecomp.mk cTry
          (leastSquaresDecomp A oracle (k + 1)).leftSigns
          (leastSquaresDecomp A oracle (k + 1)).rightSigns).residual A =
        greedyResidualStep R st.1 st.2 := by
    rw [SignedCutDecomp.residual_eq_sub, SignedCutDecomp.approxMatrix_eq_sum,
      Fin.sum_univ_castSucc]
    have hpref :
        (∑ j : Fin k,
          cTry j.castSucc •
            Matrix.vecMulVec
              (signVecToReal ((leastSquaresDecomp A oracle (k + 1)).leftSigns j.castSucc))
              (signVecToReal ((leastSquaresDecomp A oracle (k + 1)).rightSigns j.castSucc))) =
          prev.approxMatrix := by
      rw [SignedCutDecomp.approxMatrix_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [cTry]
      rw [hl, hr, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    have hlast :
        cTry (Fin.last k) •
            Matrix.vecMulVec
              (signVecToReal ((leastSquaresDecomp A oracle (k + 1)).leftSigns (Fin.last k)))
              (signVecToReal ((leastSquaresDecomp A oracle (k + 1)).rightSigns (Fin.last k))) =
          α • Matrix.vecMulVec (signVecToReal st.1) (signVecToReal st.2) := by
      dsimp only [cTry]
      rw [hl, hr, Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
    rw [hpref, hlast, ← sub_sub, ← SignedCutDecomp.residual_eq_sub]
    rfl
  rw [← htry]
  exact (leastSquaresDecomp_optimal A oracle (k + 1)).1 cTry

/-- Per-step squared Frobenius error bound for Algorithm 6:
`‖R_{k+1}‖_F² ≤ ‖R_k‖_F² - c_{k+1}² / (m n)`. -/
theorem leastSquaresDecomp_step_frobeniusNorm_sq_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n) (k : ℕ) :
    let R := leastSquaresResidual A oracle k
    let st := oracle R
    ‖leastSquaresResidual A oracle (k + 1)‖ ^ 2 ≤
      ‖R‖ ^ 2 - (greedyCutVal R st.1 st.2) ^ 2 / ((m : ℝ) * (n : ℝ)) := by
  intro R st
  have hle := leastSquaresDecomp_step_le_greedyStep A oracle k
  have hsq : ‖leastSquaresResidual A oracle (k + 1)‖ ^ 2 ≤
      ‖greedyResidualStep R st.1 st.2‖ ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hle
  rwa [greedyStep_frobeniusNorm_sq hm hn R st.1 st.2] at hsq

/-- Exponential convergence of full iterative Algorithm 6: if `|c_{k+1}| ≥ α ‖R_k‖_F` for
all `k < w`, then `‖R_w‖_F² ≤ (1 - α² / (m n))^w ‖A‖_F²`. -/
theorem leastSquaresDecomp_exp_decay {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n)
    (w : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (hprop : ∀ k < w,
      α * ‖leastSquaresResidual A oracle k‖ ≤
        |greedyCutVal (leastSquaresResidual A oracle k)
          (oracle (leastSquaresResidual A oracle k)).1
          (oracle (leastSquaresResidual A oracle k)).2|) :
    ‖leastSquaresResidual A oracle w‖ ^ 2 ≤
      (1 - α ^ 2 / ((m : ℝ) * (n : ℝ))) ^ w * ‖A‖ ^ 2 := by
  have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  have h0 : leastSquaresResidual A oracle 0 = A := by
    rw [leastSquaresResidual, leastSquaresDecomp, SignedCutDecomp.residual_eq_sub,
      SignedCutDecomp.approxMatrix_eq_sum]
    simp
  have hdecay := geometricDecay_of_step (f := fun k ↦ ‖leastSquaresResidual A oracle k‖ ^ 2)
    (w := w) (q := 1 - α ^ 2 / ((m : ℝ) * (n : ℝ)))
    (fun k ↦ sq_nonneg _)
    (fun k _ ↦ by
      simpa only [sq] using
        mul_self_le_mul_self (norm_nonneg _) (leastSquaresDecomp_residual_monotone A oracle k))
    (fun k hk ↦ by
      have hstep := leastSquaresDecomp_step_frobeniusNorm_sq_le hm hn A oracle k
      have hsq : (α * ‖leastSquaresResidual A oracle k‖) ^ 2 ≤
          (greedyCutVal (leastSquaresResidual A oracle k)
            (oracle (leastSquaresResidual A oracle k)).1
            (oracle (leastSquaresResidual A oracle k)).2) ^ 2 := by
        simpa [sq, sq_abs] using
          mul_self_le_mul_self (mul_nonneg hα (norm_nonneg _)) (hprop k hk)
      have hdiv : (α * ‖leastSquaresResidual A oracle k‖) ^ 2 / ((m : ℝ) * (n : ℝ)) ≤
          (greedyCutVal (leastSquaresResidual A oracle k)
            (oracle (leastSquaresResidual A oracle k)).1
            (oracle (leastSquaresResidual A oracle k)).2) ^ 2 / ((m : ℝ) * (n : ℝ)) :=
        div_le_div_of_nonneg_right hsq (le_of_lt hmn_pos)
      have hrhs : ‖leastSquaresResidual A oracle k‖ ^ 2 -
          (α * ‖leastSquaresResidual A oracle k‖) ^ 2 / ((m : ℝ) * (n : ℝ)) =
          (1 - α ^ 2 / ((m : ℝ) * (n : ℝ))) * ‖leastSquaresResidual A oracle k‖ ^ 2 := by ring
      dsimp only at hstep
      exact le_trans hstep (le_trans (sub_le_sub_left hdiv _) (le_of_eq hrhs)))
  rwa [h0] at hdecay

/-- Unconditional exponential convergence for full iterative Algorithm 6 under a
`γ`-approximate signed cut norm oracle. -/
theorem approxCut_leastSquaresDecomp_exp_decay {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n)
    (w : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (happrox : ∀ k < w,
      γ * signedCutNorm (leastSquaresResidual A oracle k) ≤
        |greedyCutVal (leastSquaresResidual A oracle k)
          (oracle (leastSquaresResidual A oracle k)).1
          (oracle (leastSquaresResidual A oracle k)).2|) :
    ‖leastSquaresResidual A oracle w‖ ^ 2 ≤
      (1 - γ ^ 2 / ((m : ℝ) * (n : ℝ))) ^ w * ‖A‖ ^ 2 :=
  leastSquaresDecomp_exp_decay hm hn A oracle w hγ fun k hk ↦
    le_trans (mul_le_mul_of_nonneg_left (frobeniusNorm_le_signedCutNorm _) hγ) (happrox k hk)

/-- When the rank-1 sign matrices produced by Algorithm 5 up to width `w` are pairwise
Frobenius-orthogonal, the full iterative Algorithm 6 produces the exact same sign vectors,
coefficients, and residual as Algorithm 5 at every width `k ≤ w`. -/
theorem leastSquaresDecomp_eq_greedyDecomp_of_pairwise_orthogonal {m n w : ℕ}
    (hm : 0 < m) (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ)
    (oracle : Matrix (Fin m) (Fin n) ℝ → SignBitset m × SignBitset n)
    (horth : ∀ i j : Fin w, i ≠ j →
      frobeniusInner
        (Matrix.vecMulVec (signVecToReal ((greedyDecomp A oracle w).leftSigns i))
          (signVecToReal ((greedyDecomp A oracle w).rightSigns i)))
        (Matrix.vecMulVec (signVecToReal ((greedyDecomp A oracle w).leftSigns j))
          (signVecToReal ((greedyDecomp A oracle w).rightSigns j))) = 0) :
    ∀ k ≤ w,
      leastSquaresDecomp A oracle k = greedyDecomp A oracle k ∧
        leastSquaresResidual A oracle k = greedyResidual A oracle k := by
  have hmn : (m : ℝ) * (n : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne')
  intro k hk
  induction k with
  | zero =>
    constructor
    · ext j <;> exact Fin.elim0 j
    · rw [leastSquaresResidual, leastSquaresDecomp, SignedCutDecomp.residual_eq_sub,
        SignedCutDecomp.approxMatrix_eq_sum]
      simp [greedyResidual]
  | succ k ih =>
    obtain ⟨ihD, ihR⟩ := ih (Nat.le_of_succ_le hk)
    have hleft :
        (leastSquaresDecomp A oracle (k + 1)).leftSigns =
          (greedyDecomp A oracle (k + 1)).leftSigns := by
      ext j i
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [leastSquaresDecomp, Fin.snoc_last]
        have hres :
            (leastSquaresDecomp A oracle k).residual A = leastSquaresResidual A oracle k := rfl
        rw [hres, ihR]
        rfl
      · simp only [leastSquaresDecomp, Fin.snoc_castSucc, ihD]; rfl
    have hright :
        (leastSquaresDecomp A oracle (k + 1)).rightSigns =
          (greedyDecomp A oracle (k + 1)).rightSigns := by
      ext j i
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [leastSquaresDecomp, Fin.snoc_last]
        have hres :
            (leastSquaresDecomp A oracle k).residual A = leastSquaresResidual A oracle k := rfl
        rw [hres, ihR]
        rfl
      · simp only [leastSquaresDecomp, Fin.snoc_castSucc, ihD]; rfl
    have horth_k1 : ∀ i j : Fin (k + 1), i ≠ j →
        frobeniusInner
          (Matrix.vecMulVec
            (signVecToReal ((greedyDecomp A oracle (k + 1)).leftSigns i))
            (signVecToReal ((greedyDecomp A oracle (k + 1)).rightSigns i)))
          (Matrix.vecMulVec
            (signVecToReal ((greedyDecomp A oracle (k + 1)).leftSigns j))
            (signVecToReal ((greedyDecomp A oracle (k + 1)).rightSigns j))) = 0 := by
      intro i j hij
      let i' : Fin w := ⟨i.1, lt_of_lt_of_le i.2 hk⟩
      let j' : Fin w := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
      have hij' : i' ≠ j' := fun h ↦ hij (Fin.ext (by simpa [i', j'] using congrArg Fin.val h))
      exact horth i' j' hij'
    have hnorm_ls := (leastSquaresDecomp_normal_eq A oracle (k + 1)).1
    rw [hleft, hright] at hnorm_ls
    have hnorm_gr :=
      (leastSquares_iff_normal_eq A (greedyDecomp A oracle (k + 1)).leftSigns
        (greedyDecomp A oracle (k + 1)).rightSigns
        (greedyDecomp A oracle (k + 1)).coeffs).mp
        (leastSquares_eq_greedy_of_pairwise_orthogonal hm hn A oracle horth_k1).2
    have hcoeffs :
        (leastSquaresDecomp A oracle (k + 1)).coeffs =
          (greedyDecomp A oracle (k + 1)).coeffs := by
      ext i
      have hi :
          (matrixGram (greedyDecomp A oracle (k + 1)).leftSigns
              (greedyDecomp A oracle (k + 1)).rightSigns *ᵥ
            (leastSquaresDecomp A oracle (k + 1)).coeffs) i =
          (matrixGram (greedyDecomp A oracle (k + 1)).leftSigns
              (greedyDecomp A oracle (k + 1)).rightSigns *ᵥ
            (greedyDecomp A oracle (k + 1)).coeffs) i := by
        rw [hnorm_ls, hnorm_gr]
      have hmul : ∀ c : Fin (k + 1) → ℝ,
          (matrixGram (greedyDecomp A oracle (k + 1)).leftSigns
              (greedyDecomp A oracle (k + 1)).rightSigns *ᵥ c) i =
            ((m : ℝ) * (n : ℝ)) * c i := by
        intro c
        change ∑ j : Fin (k + 1),
            (signVecToReal ((greedyDecomp A oracle (k + 1)).leftSigns i) ⬝ᵥ
                signVecToReal ((greedyDecomp A oracle (k + 1)).leftSigns j)) *
              (signVecToReal ((greedyDecomp A oracle (k + 1)).rightSigns i) ⬝ᵥ
                signVecToReal ((greedyDecomp A oracle (k + 1)).rightSigns j)) * c j = _
        have hdiag : ∀ j : Fin (k + 1),
            (signVecToReal ((greedyDecomp A oracle (k + 1)).leftSigns i) ⬝ᵥ
                signVecToReal ((greedyDecomp A oracle (k + 1)).leftSigns j)) *
              (signVecToReal ((greedyDecomp A oracle (k + 1)).rightSigns i) ⬝ᵥ
                signVecToReal ((greedyDecomp A oracle (k + 1)).rightSigns j)) * c j =
            if j = i then ((m : ℝ) * (n : ℝ)) * c i else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji
            simp [dotProduct_signVecToReal_self]
          · simp only [hji, ↓reduceIte]
            have h0 := horth_k1 i j (Ne.symm hji)
            rw [frobeniusInner_vecMulVec_vecMulVec] at h0
            rw [h0, zero_mul]
        simp_rw [hdiag]
        rw [Finset.sum_ite_eq' Finset.univ i]
        simp
      rw [hmul, hmul] at hi
      exact mul_left_cancel₀ hmn hi
    have hD_eq : leastSquaresDecomp A oracle (k + 1) = greedyDecomp A oracle (k + 1) := by
      ext j
      · exact congrFun hcoeffs j
      · exact congrFun (congrFun hleft j) _
      · exact congrFun (congrFun hright j) _
    refine ⟨hD_eq, ?_⟩
    rw [leastSquaresResidual, hD_eq, greedyDecomp_residual_eq]

/-! ### Section 3.4: SIMD Block Isometry and Bit-Flip Inner Products -/

/-- Section 3.4 isometry `ℝ^{b ℓ} ≃ₗᵢ ⊕_{j=1}^ℓ ℝ^b` (specialized at `b = 8` for SIMD lanes). -/
noncomputable def simdBlockIsometry (b ℓ : ℕ) :
    EuclideanSpace ℝ (Fin (ℓ * b)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ℓ × Fin b) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv.symm

/-- Block inner product decomposition `⟨s, x⟩ = ∑_{j=1}^ℓ ⟨s_j, x_j⟩` using pure bitset
sign-flips without arithmetic multiplication (Section 3.4). -/
theorem simdBlock_dotProduct {b ℓ : ℕ} (s : SignBitset (ℓ * b)) (x : Fin (ℓ * b) → ℝ) :
    signVecToReal s ⬝ᵥ x =
      ∑ j : Fin ℓ, ∑ r : Fin b,
        if s (finProdFinEquiv (j, r)) then
          -x (finProdFinEquiv (j, r))
        else
          x (finProdFinEquiv (j, r)) := by
  have heq :
      (∑ i : Fin (ℓ * b), signVecToReal s i * x i) =
        ∑ p : Fin ℓ × Fin b,
          signVecToReal s (finProdFinEquiv p) * x (finProdFinEquiv p) :=
    (Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin ℓ × Fin b ↦ signVecToReal s (finProdFinEquiv p) * x (finProdFinEquiv p))
      (fun i : Fin (ℓ * b) ↦ signVecToReal s i * x i)
      (fun _ ↦ rfl)).symm
  rw [dotProduct, heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [signVecToReal_apply, signBitToReal_mul_eq_ite]

/-- The 8-lane SIMD inner-product decomposition for `n = 8 ℓ` (Section 3.4):
`⟨s, x⟩ = ∑_{j=1}^ℓ ⟨s_j, x_j⟩` with `s_j ∈ σ(8)` and `x_j ∈ ℝ^8`. -/
theorem simd8_dotProduct {ℓ : ℕ} (s : SignBitset (ℓ * 8)) (x : Fin (ℓ * 8) → ℝ) :
    signVecToReal s ⬝ᵥ x =
      ∑ j : Fin ℓ,
        signVecToReal (fun r : Fin 8 ↦ s (finProdFinEquiv (j, r))) ⬝ᵥ
          (fun r : Fin 8 ↦ x (finProdFinEquiv (j, r))) := by
  rw [simdBlock_dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dotProduct, signVecToReal_apply, signBitToReal_mul_eq_ite]

/-! ### Section 4 & Section 6.3 Exact Memory-Rate Arithmetic -/

/-- Spatial compression rate `p_{m, n}(w) = w (scalarBits + m + n) / (matrixBits · m · n)`
of a width-`w` signed cut decomposition (Section 4.1 and Section 4.2.2). -/
noncomputable def compressionRate (scalarBits matrixBits m n w : ℕ) : ℝ :=
  ((w * (scalarBits + m + n) : ℕ) : ℝ) / ((matrixBits * m * n : ℕ) : ℝ)

/-- Exact total scalar count across the 226 weight matrices of Mistral-7B-v0.1 at 2-fold
compression (Section 6.3, Table 2). -/
theorem mistral_two_fold_scalar_count :
    64 * 6512 + 64 * 16320 + 64 * 25442 + 32 * 25442 + 2 * 29023 = 3961726 := by
  norm_num

end Papers.arxiv_2410_01799
